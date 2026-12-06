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

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Conic.SemidefiniteCone

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Canonical Tensor Spaces, Density Matrices, and Optimization Data Types

Canonical finite-dimensional real symmetric and complex Hermitian multipartite tensor spaces,
density matrix sets, rank-one product states, conic tensor programs, dichotomy binary trees,
McCormick interval boxes, and RLT matrix alphabets supporting *Convex semidefinite tensor
optimization and quantum entanglement* (`arXiv:2511.05258v2`).

## Main declarations

- **Multipartite spaces and product states**: `Papers.arxiv_2511_05258.ambientDim`,
  `Papers.arxiv_2511_05258.TensorIdx`, `Papers.arxiv_2511_05258.RealTensorSpace`,
  `Papers.arxiv_2511_05258.HermTensorSpace`, `Papers.arxiv_2511_05258.densitySet`,
  `Papers.arxiv_2511_05258.realProdTensor`, `Papers.arxiv_2511_05258.hermProdTensor`,
  `Papers.arxiv_2511_05258.hermDensityProd`.
- **Structural mathematical types**: `Papers.arxiv_2511_05258.ConicTensorProgram`,
  `Papers.arxiv_2511_05258.DichotomyTree`, `Papers.arxiv_2511_05258.IntervalBox`,
  `Papers.arxiv_2511_05258.BaseFactor`, `Papers.arxiv_2511_05258.ExtFactor`,
  `Papers.arxiv_2511_05258.FactorAtom`.
- **Canonical concrete objects**: `Papers.arxiv_2511_05258.maximallyMixedState`,
  `Papers.arxiv_2511_05258.bellState`, `Papers.arxiv_2511_05258.ghzState`,
  `Papers.arxiv_2511_05258.thresholdProgram`, `Papers.arxiv_2511_05258.bellThresholdProgram`,
  `Papers.arxiv_2511_05258.tripartiteDichotomyTree`, `Papers.arxiv_2511_05258.rltExampleAtoms`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v2`):
- Eq. (1), `(Threshold)`: multipartite ambient dimension,
  real/Hermitian tensor spaces, rank-one product states, density matrices, and the white-noise
  interpolation line segment.
- `(SDTO)`, Example 1: `Papers.arxiv_2511_05258.ConicTensorProgram`,
  `Papers.arxiv_2511_05258.thresholdProgram`.
- Eq. (19a–g), Eq. (18a–g): `Papers.arxiv_2511_05258.DichotomyTree`,
  `Papers.arxiv_2511_05258.DichotomyTree.leftSpine`.
- Eq. (23a–d): `Papers.arxiv_2511_05258.IntervalBox`, underestimators and overestimators.
- Section 4.1.4: `Papers.arxiv_2511_05258.BaseFactor`,
  `Papers.arxiv_2511_05258.ExtFactor`, `Papers.arxiv_2511_05258.FactorAtom`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2511_05258

/-! ### Multipartite index types and ambient tensor spaces -/

/-- Ambient subsystem dimension product $\bar{d} = \prod_{k \in [m]} d_k$. -/
def ambientDim {m : ℕ} (d : Fin m → ℕ) : ℕ := ∏ k : Fin m, d k

/-- Definitional formula for `Papers.arxiv_2511_05258.ambientDim`. -/
lemma ambientDim_def {m : ℕ} (d : Fin m → ℕ) : ambientDim d = ∏ k : Fin m, d k := by rfl

/-- Cardinality of the multipartite index type `∀ k : Fin m, Fin (d k)` equals `ambientDim d`. -/
lemma card_tensorIdx_eq {m : ℕ} (d : Fin m → ℕ) :
    Fintype.card (∀ k : Fin m, Fin (d k)) = ambientDim d := by
  simp [ambientDim_def]

/-- Ambient dimension of `m` qubits (`d k = 2`) equals `2 ^ m`. -/
@[simp] lemma ambientDim_two_const (m : ℕ) : ambientDim (fun _ : Fin m ↦ 2) = 2 ^ m := by
  simp [ambientDim_def]

/-- If every subsystem dimension `d k` is positive, then `0 < ambientDim d`. -/
theorem ambientDim_pos {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) : 0 < ambientDim d :=
  Finset.prod_pos fun k _ ↦ hd k

/-- Multipartite tuple index `∀ k : Fin m, Fin (d k)` for an `m`-mode system with local
dimensions `d`. -/
abbrev TensorIdx {m : ℕ} (d : Fin m → ℕ) : Type := ∀ k : Fin m, Fin (d k)

/-- Real Frobenius Hilbert space $\mathbb{S}^{\bar{d}}$ of symmetric order-$2m$ real tensors
reshaped as matrices indexed by `TensorIdx d`. -/
abbrev RealTensorSpace {m : ℕ} (d : Fin m → ℕ) : Type :=
  Matrix.SymmFrobenius (TensorIdx d)

/-- Real Frobenius Hilbert space $\mathbb{H}^{\bar{d}}$ of Hermitian order-$2m$ complex
tensors reshaped as matrices indexed by `TensorIdx d`. -/
abbrev HermTensorSpace {m : ℕ} (d : Fin m → ℕ) : Type :=
  Matrix.HermFrobenius (TensorIdx d)

/-- `TensorIdx d` is nonempty whenever every subsystem dimension `d k` is positive. -/
theorem nonempty_tensorIdx {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) :
    Nonempty (TensorIdx d) :=
  ⟨fun k ↦ ⟨0, hd k⟩⟩

/-! ### Density matrices and compactness -/

/-- Set of density matrices `𝒟^n = {ρ ∈ ℍ^n | ρ succeq 0 ∧ tr(ρ) = 1}` on index type `n`. -/
@[expose] def densitySet (n : Type*) [Fintype n] : Set (Matrix.HermFrobenius n) :=
  {ρ | ρ.toMatrix.PosSemidef ∧ ρ.toMatrix.trace = 1}

/-- Definitional characterization of `Papers.arxiv_2511_05258.densitySet`. -/
lemma densitySet_def (n : Type*) [Fintype n] :
    densitySet n = {ρ | ρ.toMatrix.PosSemidef ∧ ρ.toMatrix.trace = 1} := by rfl

/-- Membership in `densitySet n` means positive semidefiniteness and unit trace. -/
@[simp, grind =] lemma mem_densitySet_iff {n : Type*} [Fintype n] {ρ : Matrix.HermFrobenius n} :
    ρ ∈ densitySet n ↔ ρ.toMatrix.PosSemidef ∧ ρ.toMatrix.trace = 1 := by exact .rfl

/-- `Papers.arxiv_2511_05258.densitySet n` is convex. -/
theorem convex_densitySet (n : Type*) [Fintype n] : Convex ℝ (densitySet n) := by
  rintro ρ₁ ⟨hpsd₁, htr₁⟩ ρ₂ ⟨hpsd₂, htr₂⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa only [map_add, map_smul, Complex.coe_smul] using
      (hpsd₁.smul ha).add (hpsd₂.smul hb)
  · simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, htr₁, htr₂,
      Complex.real_smul, mul_one]
    exact_mod_cast hab

/-- `Papers.arxiv_2511_05258.densitySet n` is closed in `Matrix.HermFrobenius n`. -/
theorem isClosed_densitySet (n : Type*) [Fintype n] : IsClosed (densitySet n) := by
  have htr : Continuous fun A : Matrix n n ℂ ↦ A.trace :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_id.matrix_elem i i
  exact (isClosed_setOfPred_posSemidef.preimage Matrix.HermFrobenius.continuous_toMatrix).inter
    (isClosed_singleton.preimage (htr.comp Matrix.HermFrobenius.continuous_toMatrix))

/-- Every density matrix `ρ ∈ densitySet n` satisfies `‖ρ‖ ≤ 1` in the Frobenius norm. -/
theorem norm_le_one_of_mem_densitySet {n : Type*} [Fintype n] {ρ : Matrix.HermFrobenius n}
    (hρ : ρ ∈ densitySet n) : ‖ρ‖ ≤ 1 := by
  classical
  have hnorm_sq : ‖ρ‖ ^ 2 ≤ 1 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq, ← pow_two]
    have hHerm := hρ.1.isHermitian
    have hpow1 := hHerm.trace_pow_eq_sum_eigenvalues_pow 1
    have hpow2 := congrArg Complex.re (hHerm.trace_pow_eq_sum_eigenvalues_pow 2)
    simp only [pow_one, hρ.2] at hpow1
    have hsum : ∑ j : n, hHerm.eigenvalues j = 1 := by
      have hre := congrArg Complex.re hpow1
      simpa using hre.symm
    have heig_nn : ∀ j : n, 0 ≤ hHerm.eigenvalues j := hρ.1.eigenvalues_nonneg
    have hsq : ((ρ.toMatrix ^ 2).trace).re = ∑ j : n, hHerm.eigenvalues j ^ 2 := by
      rw [hpow2, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_pow]; exact Complex.ofReal_re _
    rw [hsq]
    calc ∑ j : n, hHerm.eigenvalues j ^ 2
        ≤ (∑ j : n, hHerm.eigenvalues j) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ heig_nn j
      _ = 1 ^ 2 := by rw [hsum]
      _ = 1 := one_pow 2
  nlinarith [norm_nonneg ρ]

/-- `Papers.arxiv_2511_05258.densitySet n` is compact in `Matrix.HermFrobenius n`. -/
theorem isCompact_densitySet (n : Type*) [Fintype n] : IsCompact (densitySet n) :=
  (isCompact_closedBall (0 : Matrix.HermFrobenius n) 1).of_isClosed_subset
    (isClosed_densitySet n) fun _ hρ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_one_of_mem_densitySet hρ

/-- Diagonal matrix `d⁻¹ • I` representing the maximally mixed (white-noise) state when
`0 < ambientDim d`. -/
@[expose] noncomputable def maximallyMixedState {m : ℕ} (d : Fin m → ℕ) : HermTensorSpace d :=
  ((ambientDim d : ℝ)⁻¹) • Matrix.HermFrobenius.ofIsHermitian
    (1 : Matrix (TensorIdx d) (TensorIdx d) ℂ) Matrix.isHermitian_one

/-- Definitional formula for `Papers.arxiv_2511_05258.maximallyMixedState`. -/
lemma maximallyMixedState_def {m : ℕ} (d : Fin m → ℕ) :
    maximallyMixedState d = ((ambientDim d : ℝ)⁻¹) • Matrix.HermFrobenius.ofIsHermitian
      (1 : Matrix (TensorIdx d) (TensorIdx d) ℂ) Matrix.isHermitian_one := by rfl

/-- Matrix representation of `Papers.arxiv_2511_05258.maximallyMixedState d`. -/
@[simp, grind =] lemma toMatrix_maximallyMixedState {m : ℕ} (d : Fin m → ℕ) :
    (maximallyMixedState d).toMatrix =
      ((ambientDim d : ℝ)⁻¹ : ℝ) • (1 : Matrix (TensorIdx d) (TensorIdx d) ℂ) := by rfl

/-- When all subsystem dimensions are positive, `maximallyMixedState d` is a density matrix. -/
theorem maximallyMixedState_mem_densitySet {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k) :
    maximallyMixedState d ∈ densitySet (TensorIdx d) := by
  have hpos : (0 : ℝ) < ambientDim d := Nat.cast_pos.mpr (ambientDim_pos hd)
  refine ⟨?_, ?_⟩
  · rw [toMatrix_maximallyMixedState]
    exact (Matrix.PosSemidef.one).smul (inv_nonneg.mpr hpos.le)
  · simp only [toMatrix_maximallyMixedState, Matrix.trace_smul, Matrix.trace_one,
      card_tensorIdx_eq, Complex.real_smul]
    norm_cast
    exact inv_mul_cancel₀ hpos.ne'

/-! ### Rank-one real and complex product tensors -/

private lemma continuous_symmFrobenius_of_entrywise {X n : Type*} [TopologicalSpace X] [Fintype n]
    (f : X → Matrix.SymmFrobenius n) (hf : ∀ i j, Continuous fun x ↦ (f x).toMatrix i j) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let g : X → ℝ := fun x ↦ ∑ i : n, ∑ j : n, ((f x).toMatrix i j - (f x₀).toMatrix i j) ^ 2
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ((hf i j).sub continuous_const).pow 2
  have hg0 : g x₀ = 0 := by simp [g]
  have hmem : g ⁻¹' Set.Iio (ε ^ 2) ∈ nhds x₀ :=
    (isOpen_Iio.preimage hg_cont).mem_nhds (by simpa [hg0] using sq_pos_of_pos hε)
  refine Filter.mem_of_superset hmem fun x hx ↦ ?_
  have hsq : dist (f x) (f x₀) ^ 2 = g x := by
    rw [dist_eq_norm, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    simp [g, map_sub]
  have hlt : dist (f x) (f x₀) ^ 2 < ε ^ 2 := by simpa [hsq] using hx
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

private lemma continuous_hermFrobenius_of_entrywise {X n : Type*} [TopologicalSpace X] [Fintype n]
    (f : X → Matrix.HermFrobenius n) (hf : ∀ i j, Continuous fun x ↦ (f x).toMatrix i j) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let g : X → ℝ := fun x ↦
    ∑ i : n, ∑ j : n, Complex.normSq ((f x).toMatrix i j - (f x₀).toMatrix i j)
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        Complex.continuous_normSq.comp ((hf i j).sub continuous_const)
  have hg0 : g x₀ = 0 := by simp [g]
  have hmem : g ⁻¹' Set.Iio (ε ^ 2) ∈ nhds x₀ :=
    (isOpen_Iio.preimage hg_cont).mem_nhds (by simpa [hg0] using sq_pos_of_pos hε)
  refine Filter.mem_of_superset hmem fun x hx ↦ ?_
  have hsq : dist (f x) (f x₀) ^ 2 = g x := by
    rw [dist_eq_norm, Matrix.HermFrobenius.norm_sq_eq_sum_normSq]
    simp [g, map_sub]
  have hlt : dist (f x) (f x₀) ^ 2 < ε ^ 2 := by simpa [hsq] using hx
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- Rank-one symmetric product tensor $\bigotimes_{k=1}^m x_k x_k^\top \in \mathbb{S}^{\bar{d}}$
for vectors `x : ∀ k, EuclideanSpace ℝ (Fin (d k))`. -/
noncomputable def realProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) : RealTensorSpace d :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.piKronecker fun k ↦ (Matrix.SymmFrobenius.outerSelf (x k)).toMatrix) <| by
      rw [← Matrix.isHermitian_iff_isSymm]
      exact Matrix.IsHermitian.piKronecker fun k ↦
        (Matrix.SymmFrobenius.outerSelf (x k)).isHermitian_toMatrix

/-- Definitional formula for `Papers.arxiv_2511_05258.realProdTensor`. -/
lemma realProdTensor_def {m : ℕ} {d : Fin m → ℕ} (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) :
    (realProdTensor x).toMatrix =
      Matrix.piKronecker fun k ↦ (Matrix.SymmFrobenius.outerSelf (x k)).toMatrix := by rfl

/-- Entrywise formula for `Papers.arxiv_2511_05258.realProdTensor`. -/
@[simp, grind =] lemma toMatrix_realProdTensor_apply {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) (σ τ : TensorIdx d) :
    (realProdTensor x).toMatrix σ τ = ∏ k : Fin m, (x k).ofLp (σ k) * (x k).ofLp (τ k) := by
  simp [realProdTensor_def]

/-- Rank-one real product tensors are positive semidefinite. -/
theorem posSemidef_toMatrix_realProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) : (realProdTensor x).toMatrix.PosSemidef := by
  rw [realProdTensor_def]
  exact Matrix.PosSemidef.piKronecker fun k ↦
    Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf (x k)

/-- Trace of a real product tensor equals `∏ k, ‖x k‖ ^ 2`. -/
@[simp] theorem trace_toMatrix_realProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) :
    (realProdTensor x).toMatrix.trace = ∏ k : Fin m, ‖x k‖ ^ 2 := by
  rw [realProdTensor_def, Matrix.trace_piKronecker]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq]

/-- Frobenius inner product of `realProdTensor x` against `realProdTensor v` factorizes as the
product of squared Euclidean inner products `∏ k, (inner ℝ (x k) (v k)) ^ 2`. -/
theorem inner_realProdTensor_realProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x v : ∀ k, EuclideanSpace ℝ (Fin (d k))) :
    inner ℝ (realProdTensor x) (realProdTensor v) =
      ∏ k : Fin m, (inner ℝ (x k) (v k)) ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, realProdTensor_def, realProdTensor_def,
    Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_outerSelf_right,
    PiLp.inner_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin (d k), (v k).ofLp i *
        ∑ j : Fin (d k), (x k).ofLp i * (x k).ofLp j * (v k).ofLp j
      = ∑ i : Fin (d k), ∑ j : Fin (d k),
          ((v k).ofLp i * (x k).ofLp i) * ((v k).ofLp j * (x k).ofLp j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin (d k), (v k).ofLp i * (x k).ofLp i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Continuity of `realProdTensor`. -/
theorem continuous_realProdTensor {m : ℕ} {d : Fin m → ℕ} :
    Continuous (realProdTensor (d := d)) := by
  refine continuous_symmFrobenius_of_entrywise _ fun σ τ ↦ ?_
  simp only [toMatrix_realProdTensor_apply]
  refine continuous_finsetProd _ fun k _ ↦ ?_
  have hcoord : ∀ idx : Fin (d k),
      Continuous fun x : ∀ j, EuclideanSpace ℝ (Fin (d j)) ↦ (x k).ofLp idx := fun idx ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (d k) ↦ ℝ) idx).comp (continuous_apply k)
  exact (hcoord (σ k)).mul (hcoord (τ k))

/-- Rank-one Hermitian product tensor $\bigotimes_{k=1}^m x_k x_k^\dagger \in \mathbb{H}^{\bar{d}}$
for vectors `x : ∀ k, EuclideanSpace ℂ (Fin (d k))`. -/
noncomputable def hermProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) : HermTensorSpace d :=
  Matrix.HermFrobenius.ofIsHermitian
    (Matrix.piKronecker fun k ↦ (Matrix.HermFrobenius.outerSelf (x k)).toMatrix)
    (Matrix.IsHermitian.piKronecker fun k ↦
      (Matrix.HermFrobenius.outerSelf (x k)).isHermitian_toMatrix)

/-- Definitional formula for `Papers.arxiv_2511_05258.hermProdTensor`. -/
lemma hermProdTensor_def {m : ℕ} {d : Fin m → ℕ} (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) :
    (hermProdTensor x).toMatrix =
      Matrix.piKronecker fun k ↦ (Matrix.HermFrobenius.outerSelf (x k)).toMatrix := by rfl

/-- Entrywise formula for `Papers.arxiv_2511_05258.hermProdTensor`. -/
@[simp, grind =] lemma toMatrix_hermProdTensor_apply {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) (σ τ : TensorIdx d) :
    (hermProdTensor x).toMatrix σ τ =
      ∏ k : Fin m, (x k).ofLp (σ k) * star ((x k).ofLp (τ k)) := by
  simp [hermProdTensor_def, Matrix.vecMulVec_apply]

/-- Rank-one complex Hermitian product tensors are positive semidefinite. -/
theorem posSemidef_toMatrix_hermProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) : (hermProdTensor x).toMatrix.PosSemidef := by
  rw [hermProdTensor_def]
  exact Matrix.PosSemidef.piKronecker fun k ↦
    Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (x k)

/-- Trace of a complex Hermitian product tensor equals `∏ k, (‖x k‖ ^ 2 : ℂ)`. -/
@[simp] theorem trace_toMatrix_hermProdTensor {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) :
    (hermProdTensor x).toMatrix.trace = ∏ k : Fin m, ((‖x k‖ ^ 2 : ℝ) : ℂ) := by
  rw [hermProdTensor_def, Matrix.trace_piKronecker]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  push_cast
  simp only [Matrix.diag_apply, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- Unit-norm product vectors produce separable density matrices in `densitySet`. -/
theorem hermProdTensor_mem_densitySet {m : ℕ} {d : Fin m → ℕ}
    {x : ∀ k, EuclideanSpace ℂ (Fin (d k))} (hx : ∀ k, ‖x k‖ = 1) :
    hermProdTensor x ∈ densitySet (TensorIdx d) := by
  refine ⟨posSemidef_toMatrix_hermProdTensor x, ?_⟩
  simp [trace_toMatrix_hermProdTensor, hx]

/-- Continuity of `hermProdTensor`. -/
theorem continuous_hermProdTensor {m : ℕ} {d : Fin m → ℕ} :
    Continuous (hermProdTensor (d := d)) := by
  refine continuous_hermFrobenius_of_entrywise _ fun σ τ ↦ ?_
  simp only [toMatrix_hermProdTensor_apply]
  refine continuous_finsetProd _ fun k _ ↦ ?_
  have hcoord : ∀ idx : Fin (d k),
      Continuous fun x : ∀ j, EuclideanSpace ℂ (Fin (d j)) ↦ (x k).ofLp idx := fun idx ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (d k) ↦ ℂ) idx).comp (continuous_apply k)
  exact (hcoord (σ k)).mul (continuous_star.comp (hcoord (τ k)))

/-- Product state $\bigotimes_{k=1}^m X_k \in \mathbb{H}^{\bar{d}}$ formed from subsystem Hermitian
matrices `X : ∀ k, Matrix.HermFrobenius (Fin (d k))`. -/
noncomputable def hermDensityProd {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) : HermTensorSpace d :=
  Matrix.HermFrobenius.ofIsHermitian
    (Matrix.piKronecker fun k ↦ (X k).toMatrix)
    (Matrix.IsHermitian.piKronecker fun k ↦ (X k).isHermitian_toMatrix)

/-- Definitional formula for `Papers.arxiv_2511_05258.hermDensityProd`. -/
lemma hermDensityProd_def {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) :
    (hermDensityProd X).toMatrix = Matrix.piKronecker fun k ↦ (X k).toMatrix := by rfl

/-- Entrywise formula for `Papers.arxiv_2511_05258.hermDensityProd`. -/
@[simp, grind =] lemma toMatrix_hermDensityProd_apply {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) (σ τ : TensorIdx d) :
    (hermDensityProd X).toMatrix σ τ = ∏ k : Fin m, (X k).toMatrix (σ k) (τ k) := by
  simp [hermDensityProd_def]

/-- If each `X k` lies in `densitySet (Fin (d k))`, then `hermDensityProd X ∈ densitySet`. -/
theorem hermDensityProd_mem_densitySet {m : ℕ} {d : Fin m → ℕ}
    {X : ∀ k, Matrix.HermFrobenius (Fin (d k))} (hX : ∀ k, X k ∈ densitySet (Fin (d k))) :
    hermDensityProd X ∈ densitySet (TensorIdx d) := by
  refine ⟨?_, ?_⟩
  · rw [hermDensityProd_def]
    exact Matrix.PosSemidef.piKronecker fun k ↦ (hX k).1
  · rw [hermDensityProd_def, Matrix.trace_piKronecker]
    exact Finset.prod_eq_one fun k _ ↦ (hX k).2

/-! ### Core optimization, tree, interval box, and RLT alphabet types -/

/-- A conic tensor optimization program `(SDTO)`:
`min { inner ℝ cost z | z ∈ coneZ, linMap z + offset ∈ coneT }`. -/
@[ext] structure ConicTensorProgram (Z H : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  /-- Tractable convex cone `𝒵 ⊆ Z`. -/
  coneZ : ProperCone ℝ Z
  /-- Target tensor cone (e.g. PSD tensor cone or a convex relaxation `𝒞`). -/
  coneT : ProperCone ℝ H
  /-- Linear constraint map `A : Z →L[ℝ] H`. -/
  linMap : Z →L[ℝ] H
  /-- Constant affine shift `a ∈ H`. -/
  offset : H
  /-- Linear cost vector `c ∈ Z`. -/
  cost : Z

/-- Binary dichotomy evaluation tree for factorizable DPS (`DDPS` and `RMMR`) relaxations over
`m` subsystems, where each leaf carries a mode `k : Fin m` and each internal node pairs left and
right subtrees. -/
inductive DichotomyTree : ℕ → Type
  /-- Leaf node corresponding to subsystem `k : Fin m`. -/
  | leaf {m : ℕ} (k : Fin m) : DichotomyTree m
  /-- Internal node pairing left and right subtree subsystems `k_A` and `k_B`. -/
  | node {m : ℕ} (left right : DichotomyTree m) : DichotomyTree m
  deriving DecidableEq

namespace DichotomyTree

/-- Local index type associated with a subtree `t : DichotomyTree m` and dimension vector `d`. -/
@[expose] def Idx {m : ℕ} (d : Fin m → ℕ) : DichotomyTree m → Type
  | .leaf k => Fin (d k)
  | .node l r => Idx d l × Idx d r

/-- Canonical finite-type instance on `DichotomyTree.Idx d t`. -/
instance instFintypeIdx {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m) : Fintype (Idx d t) :=
  match t with
  | .leaf _ => inferInstanceAs (Fintype (Fin _))
  | .node l r => @instFintypeProd _ _ (instFintypeIdx d l) (instFintypeIdx d r)

/-- Canonical decidable equality on `DichotomyTree.Idx d t`. -/
instance instDecidableEqIdx {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m) :
    DecidableEq (Idx d t) :=
  match t with
  | .leaf _ => inferInstanceAs (DecidableEq (Fin _))
  | .node l r => @instDecidableEqProd _ _ (instDecidableEqIdx d l) (instDecidableEqIdx d r)

/-- Post-order list of subsystem leaf indices occurring in `t`. -/
@[expose] def leafList {m : ℕ} : DichotomyTree m → List (Fin m)
  | .leaf k => [k]
  | .node l r => l.leafList ++ r.leafList

/-- Total number of nodes (leaves and internal nodes) in `t`. -/
@[expose] def nodeCount {m : ℕ} : DichotomyTree m → ℕ
  | .leaf _ => 1
  | .node l r => 1 + l.nodeCount + r.nodeCount

/-- Height (depth) of a dichotomy tree `t` (leaves have depth `0`). -/
@[expose] def depth {m : ℕ} : DichotomyTree m → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.depth r.depth

/-- Left-associative path dichotomy tree `((0 ⊗ 1) ⊗ 2) ... ⊗ k` on the first `k + 1` modes
(representing the recursive `RMMR` factorization order). -/
@[expose] def leftSpine {m : ℕ} : (k : ℕ) → k < m → DichotomyTree m
  | 0, hm => .leaf ⟨0, hm⟩
  | k + 1, hm => .node (leftSpine k (Nat.lt_of_succ_lt hm)) (.leaf ⟨k + 1, hm⟩)

/-- Every node count in `DichotomyTree` is strictly positive. -/
theorem nodeCount_pos {m : ℕ} (t : DichotomyTree m) : 0 < t.nodeCount := by
  cases t <;> simp [nodeCount]

/-- Leaf list of `leftSpine k hk` equals the prefix `[0, ..., k]` of `Fin m`. -/
theorem leafList_leftSpine {m : ℕ} (k : ℕ) (hk : k < m) :
    (leftSpine k hk).leafList =
      List.ofFn (fun i : Fin (k + 1) ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  induction k with
  | zero => simp [leftSpine, leafList]
  | succ k ih =>
    rw [leftSpine, leafList, ih (Nat.lt_of_succ_lt hk)]
    conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
    rfl

end DichotomyTree

/-- Real interval box `[lo, hi]` representing variable lower and upper bounds in McCormick
relaxations and spatial branch-and-bound. -/
@[ext] structure IntervalBox where
  /-- Lower bound of the variable. -/
  lo : ℝ
  /-- Upper bound of the variable. -/
  hi : ℝ

namespace IntervalBox

/-- Canonical `[0, 1]` interval for diagonal entries of density matrices. -/
@[expose] def unitBox : IntervalBox where
  lo := 0
  hi := 1

/-- Canonical `[-1, 1]` interval for off-diagonal real/imaginary entries of density matrices. -/
@[expose] def symmUnitBox : IntervalBox where
  lo := -1
  hi := 1

/-- Degenerate `[0, 0]` interval for diagonal imaginary entries of Hermitian matrices. -/
@[expose] def zeroBox : IntervalBox where
  lo := 0
  hi := 0

@[simp] lemma lo_unitBox : unitBox.lo = 0 := by rfl
@[simp] lemma hi_unitBox : unitBox.hi = 1 := by rfl
@[simp] lemma lo_symmUnitBox : symmUnitBox.lo = -1 := by rfl
@[simp] lemma hi_symmUnitBox : symmUnitBox.hi = 1 := by rfl
@[simp] lemma lo_zeroBox : zeroBox.lo = 0 := by rfl
@[simp] lemma hi_zeroBox : zeroBox.hi = 0 := by rfl

/-- Membership predicate `lo ≤ x ∧ x ≤ hi` in an `IntervalBox`. -/
@[expose] def mem (B : IntervalBox) (x : ℝ) : Prop := B.lo ≤ x ∧ x ≤ B.hi

/-- Definitional formula for `IntervalBox.mem`. -/
lemma mem_def (B : IntervalBox) (x : ℝ) : B.mem x = (B.lo ≤ x ∧ x ≤ B.hi) := by rfl

/-- Characterization of `IntervalBox.mem`. -/
@[simp, grind =] lemma mem_iff (B : IntervalBox) (x : ℝ) :
    B.mem x ↔ B.lo ≤ x ∧ x ≤ B.hi := by exact .rfl

/-- Membership in `B` implies `B.lo ≤ B.hi`. -/
theorem lo_le_hi_of_mem {B : IntervalBox} {x : ℝ} (hx : B.mem x) : B.lo ≤ B.hi :=
  hx.1.trans hx.2

/-- Splits `B` at `p` into the left sub-box `[B.lo, p]`. -/
@[expose] def splitLeft (B : IntervalBox) (p : ℝ) : IntervalBox := ⟨B.lo, p⟩

/-- Splits `B` at `p` into the right sub-box `[p, B.hi]`. -/
@[expose] def splitRight (B : IntervalBox) (p : ℝ) : IntervalBox := ⟨p, B.hi⟩

@[simp] lemma lo_splitLeft (B : IntervalBox) (p : ℝ) : (B.splitLeft p).lo = B.lo := by rfl
@[simp] lemma hi_splitLeft (B : IntervalBox) (p : ℝ) : (B.splitLeft p).hi = p := by rfl
@[simp] lemma lo_splitRight (B : IntervalBox) (p : ℝ) : (B.splitRight p).lo = p := by rfl
@[simp] lemma hi_splitRight (B : IntervalBox) (p : ℝ) : (B.splitRight p).hi = B.hi := by rfl

/-- First McCormick affine underestimator `B_2.hi * x + B_1.hi * y - B_1.hi * B_2.hi`. -/
@[expose] def underEstUpper (B₁ B₂ : IntervalBox) (x y : ℝ) : ℝ :=
  B₂.hi * x + B₁.hi * y - B₁.hi * B₂.hi

/-- Second McCormick affine underestimator `B_2.lo * x + B_1.lo * y - B_1.lo * B_2.lo`. -/
@[expose] def underEstLower (B₁ B₂ : IntervalBox) (x y : ℝ) : ℝ :=
  B₂.lo * x + B₁.lo * y - B₁.lo * B₂.lo

/-- First McCormick affine overestimator `B_2.lo * x + B_1.hi * y - B_1.hi * B_2.lo`. -/
@[expose] def overEstLeft (B₁ B₂ : IntervalBox) (x y : ℝ) : ℝ :=
  B₂.lo * x + B₁.hi * y - B₁.hi * B₂.lo

/-- Second McCormick affine overestimator `B_2.hi * x + B_1.lo * y - B_1.lo * B_2.hi`. -/
@[expose] def overEstRight (B₁ B₂ : IntervalBox) (x y : ℝ) : ℝ :=
  B₂.hi * x + B₁.lo * y - B₁.lo * B₂.hi

lemma underEstUpper_def (B₁ B₂ : IntervalBox) (x y : ℝ) :
    underEstUpper B₁ B₂ x y = B₂.hi * x + B₁.hi * y - B₁.hi * B₂.hi := by rfl

lemma underEstLower_def (B₁ B₂ : IntervalBox) (x y : ℝ) :
    underEstLower B₁ B₂ x y = B₂.lo * x + B₁.lo * y - B₁.lo * B₂.lo := by rfl

lemma overEstLeft_def (B₁ B₂ : IntervalBox) (x y : ℝ) :
    overEstLeft B₁ B₂ x y = B₂.lo * x + B₁.hi * y - B₁.hi * B₂.lo := by rfl

lemma overEstRight_def (B₁ B₂ : IntervalBox) (x y : ℝ) :
    overEstRight B₁ B₂ x y = B₂.hi * x + B₁.lo * y - B₁.lo * B₂.hi := by rfl

/-- Pair of affine underestimators for `x * y` over `B₁ × B₂`. -/
@[expose] def underPair (B₁ B₂ : IntervalBox) (x y : ℝ) : Fin 2 → ℝ
  | 0 => underEstUpper B₁ B₂ x y
  | 1 => underEstLower B₁ B₂ x y

/-- Pair of affine overestimators for `x * y` over `B₁ × B₂`. -/
@[expose] def overPair (B₁ B₂ : IntervalBox) (x y : ℝ) : Fin 2 → ℝ
  | 0 => overEstLeft B₁ B₂ x y
  | 1 => overEstRight B₁ B₂ x y

lemma underPair_apply (B₁ B₂ : IntervalBox) (x y : ℝ) (i : Fin 2) :
    underPair B₁ B₂ x y i =
      if i = 0 then underEstUpper B₁ B₂ x y else underEstLower B₁ B₂ x y := by
  fin_cases i <;> rfl

lemma overPair_apply (B₁ B₂ : IntervalBox) (x y : ℝ) (i : Fin 2) :
    overPair B₁ B₂ x y i =
      if i = 0 then overEstLeft B₁ B₂ x y else overEstRight B₁ B₂ x y := by
  fin_cases i <;> rfl

/-- Soundness of both McCormick affine underestimators on `B₁ × B₂`. -/
theorem underEst_le_mul {B₁ B₂ : IntervalBox} {x y : ℝ} (hx : B₁.mem x) (hy : B₂.mem y)
    (i : Fin 2) : underPair B₁ B₂ x y i ≤ x * y := by
  fin_cases i
  · simp only [underPair, underEstUpper]; nlinarith [hx.2, hy.2]
  · simp only [underPair, underEstLower]; nlinarith [hx.1, hy.1]

/-- Soundness of both McCormick affine overestimators on `B₁ × B₂`. -/
theorem mul_le_overEst {B₁ B₂ : IntervalBox} {x y : ℝ} (hx : B₁.mem x) (hy : B₂.mem y)
    (i : Fin 2) : x * y ≤ overPair B₁ B₂ x y i := by
  fin_cases i
  · simp only [overPair, overEstLeft]; nlinarith [hx.2, hy.1]
  · simp only [overPair, overEstRight]; nlinarith [hx.1, hy.2]

end IntervalBox

/-- Base matrix alphabet $\mathfrak{Z} = \{Z_k, I_k\}_{k \in N}$ for tensor RLT monomials. -/
inductive BaseFactor (N : Type*) : Type _
  /-- Matrix variable symbol `Z_k`. -/
  | var (k : N) : BaseFactor N
  /-- Identity matrix symbol `I_k`. -/
  | id (k : N) : BaseFactor N
  deriving DecidableEq

/-- Extended matrix alphabet
$\bar{\mathfrak{Z}} = \{Z_k, Z_k^\top, I_k, \mathrm{tr}(Z_k), \mathrm{tr}(Z_k^\top)\}_{k \in N}$
appearing after expanding products of tensor RLT constraints. -/
inductive ExtFactor (N : Type*) : Type _
  /-- Matrix variable symbol `Z_k`. -/
  | var (k : N) : ExtFactor N
  /-- Transposed matrix variable symbol `Z_k^⊤`. -/
  | transpose (k : N) : ExtFactor N
  /-- Identity matrix symbol `I_k`. -/
  | id (k : N) : ExtFactor N
  /-- Scalar trace symbol `tr(Z_k)`. -/
  | traceVar (k : N) : ExtFactor N
  /-- Scalar trace of transpose symbol `tr(Z_k^⊤)`. -/
  | traceTranspose (k : N) : ExtFactor N
  deriving DecidableEq

/-- Elementary factor constraints $\mathcal{F}$ used in Step 1 of the tensor RLT procedure. -/
inductive FactorAtom (N : Type*) : Type _
  /-- Positive semidefiniteness factor `Z_k succeq 0`. -/
  | pos (k : N) : FactorAtom N
  /-- Upper-identity factor `I_k - Z_k succeq 0`. -/
  | subFromId (k : N) : FactorAtom N
  /-- Transpose PSD factor `Z_k^⊤ succeq 0`. -/
  | transposePos (k : N) : FactorAtom N
  /-- Transpose upper-identity factor `I_k - Z_k^⊤ succeq 0`. -/
  | transposeSubFromId (k : N) : FactorAtom N
  /-- Unit-trace constraint `tr(Z_k) - 1 = 0`. -/
  | traceSubOne (k : N) : FactorAtom N
  /-- Transpose unit-trace constraint `tr(Z_k^⊤) - 1 = 0`. -/
  | traceTransposeSubOne (k : N) : FactorAtom N
  deriving DecidableEq

/-! ### White-noise interpolation and concrete intended-domain witnesses -/

/-- White-noise interpolated state $\rho(z; \phi, I) = (I / \bar{d} - \phi) z + \phi$. -/
@[expose] noncomputable def interpolatedState {m : ℕ} {d : Fin m → ℕ} (φ : HermTensorSpace d)
    (z : ℝ) : HermTensorSpace d :=
  z • (maximallyMixedState d - φ) + φ

/-- Definitional formula for `Papers.arxiv_2511_05258.interpolatedState`. -/
lemma interpolatedState_def {m : ℕ} {d : Fin m → ℕ} (φ : HermTensorSpace d) (z : ℝ) :
    interpolatedState φ z = z • (maximallyMixedState d - φ) + φ := by rfl

/-- White-noise interpolation preserves unit trace when `φ` is a density matrix and all local
dimensions are positive. -/
theorem trace_interpolatedState {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k)
    {φ : HermTensorSpace d} (hφ : φ ∈ densitySet (TensorIdx d)) (z : ℝ) :
    (interpolatedState φ z).toMatrix.trace = 1 := by
  rw [interpolatedState_def, map_add, map_smul, map_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sub, (maximallyMixedState_mem_densitySet hd).2, hφ.2, sub_self, smul_zero,
    zero_add]

/-- Conic program `(Threshold)` formulated as an `SDTO` instance over `ℝ` (`coneZ = [0, ∞)`) and
a target tensor cone `K_H` in `HermTensorSpace d`. -/
@[expose] noncomputable def thresholdProgram {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ : HermTensorSpace d) :
    ConicTensorProgram ℝ (HermTensorSpace d) where
  coneZ := ProperCone.positive ℝ ℝ
  coneT := K
  linMap := (1 : ℝ →L[ℝ] ℝ).smulRight (maximallyMixedState d - φ)
  offset := φ
  cost := 1

/-- Definitional properties of `Papers.arxiv_2511_05258.thresholdProgram`. -/
@[simp, grind =] lemma thresholdProgram_linMap_apply {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ : HermTensorSpace d) (z : ℝ) :
    (thresholdProgram K φ).linMap z = z • (maximallyMixedState d - φ) := by
  simp [thresholdProgram]

/-- Affine constraint expression `(thresholdProgram K φ).linMap z + offset` equals
`interpolatedState φ z`. -/
lemma thresholdProgram_affine_eq {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ : HermTensorSpace d) (z : ℝ) :
    (thresholdProgram K φ).linMap z + (thresholdProgram K φ).offset = interpolatedState φ z := by
  simp [thresholdProgram, interpolatedState_def]

/-- Multi-qubit GHZ vector $(|0\rangle^{\otimes m} + |1\rangle^{\otimes m}) / \sqrt{2}$ in
`EuclideanSpace ℂ (∀ _ : Fin m, Fin 2)`. -/
noncomputable def ghzVec (m : ℕ) : EuclideanSpace ℂ (TensorIdx (fun _ : Fin m ↦ 2)) :=
  WithLp.toLp 2 fun σ ↦
    if (∀ k, σ k = 0) ∨ (∀ k, σ k = 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- Definitional formula for `Papers.arxiv_2511_05258.ghzVec`. -/
lemma ghzVec_def (m : ℕ) :
    ghzVec m = WithLp.toLp 2 (fun σ : TensorIdx (fun _ : Fin m ↦ 2) ↦
      if (∀ k, σ k = 0) ∨ (∀ k, σ k = 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) := by rfl

/-- Evaluation of `(ghzVec m).ofLp σ`. -/
@[simp, grind =] lemma ghzVec_apply (m : ℕ) (σ : TensorIdx (fun _ : Fin m ↦ 2)) :
    (ghzVec m).ofLp σ =
      if (∀ k, σ k = 0) ∨ (∀ k, σ k = 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- Multi-qubit GHZ density matrix $|GHZ_m\rangle\langle GHZ_m|$ (`m ≥ 1`). -/
noncomputable def ghzState (m : ℕ) : HermTensorSpace (fun _ : Fin m ↦ 2) :=
  Matrix.HermFrobenius.outerSelf (ghzVec m)

/-- Definitional formula for `Papers.arxiv_2511_05258.ghzState`. -/
lemma ghzState_def (m : ℕ) :
    ghzState m = Matrix.HermFrobenius.outerSelf (ghzVec m) := by rfl

/-- Bipartite Bell state (`m = 2`) as the 2-qubit GHZ state. -/
noncomputable abbrev bellState : HermTensorSpace (fun _ : Fin 2 ↦ 2) := ghzState 2

/-- For every `m ≥ 1`, `ghzState m` has unit trace and belongs to `densitySet`. -/
theorem ghzState_mem_densitySet {m : ℕ} (hm : 0 < m) :
    ghzState m ∈ densitySet (TensorIdx (fun _ : Fin m ↦ 2)) := by
  classical
  refine ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (ghzVec m), ?_⟩
  let z0 : TensorIdx (fun _ : Fin m ↦ 2) := fun _ ↦ 0
  let z1 : TensorIdx (fun _ : Fin m ↦ 2) := fun _ ↦ 1
  have hz01 : z0 ≠ z1 := fun h ↦ by
    have := congrFun h ⟨0, hm⟩
    simp [z0, z1] at this
  have htr : (ghzState m).toMatrix.trace =
      ∑ σ : TensorIdx (fun _ : Fin m ↦ 2), (ghzVec m).ofLp σ * star ((ghzVec m).ofLp σ) := by
    simp [ghzState_def, Matrix.trace, Matrix.vecMulVec_apply]
  rw [htr, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ ↦ (∀ k, σ k = 0) ∨ (∀ k, σ k = 1))]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬((∀ k, σ k = 0) ∨ (∀ k, σ k = 1))),
      (ghzVec m).ofLp σ * star ((ghzVec m).ofLp σ) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      have hn := (Finset.mem_filter.mp hσ).2
      simp [hn]
  have hpair : Finset.univ.filter (fun σ ↦ (∀ k, σ k = 0) ∨ (∀ k, σ k = 1)) = {z0, z1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, funext_iff, z0, z1]
  rw [hzero, add_zero, hpair, Finset.sum_pair hz01]
  have hval0 : (ghzVec m).ofLp z0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [z0]
  have hval1 : (ghzVec m).ofLp z1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [z1]
  rw [hval0, hval1]
  simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Non-degenerate tripartite dichotomy tree `((leaf 0 ⊗ leaf 1) ⊗ leaf 2)`. -/
def tripartiteDichotomyTree : DichotomyTree 3 :=
  DichotomyTree.leftSpine 2 (by decide)

/-- Non-degenerate bipartite SDP-relaxed `Threshold` conic program instance on `bellState`
over `ProperCone.hermPsdCone`. -/
@[expose] noncomputable def bellThresholdProgram :
    ConicTensorProgram ℝ (HermTensorSpace (fun _ : Fin 2 ↦ 2)) :=
  thresholdProgram (ProperCone.hermPsdCone _) bellState

/-- Concrete factor-atom list from the paper's tensor RLT example
`(Z_1, I_2 - Z_2, tr(Z_3^⊤) - 1)`. -/
def rltExampleAtoms : List (FactorAtom (Fin 3)) :=
  [.pos 0, .subFromId 1, .traceTransposeSubOne 2]

lemma rltExampleAtoms_def :
    rltExampleAtoms = [.pos 0, .subFromId 1, .traceTransposeSubOne 2] := by rfl

/-- Intended-domain sanity check: `tripartiteDichotomyTree` has `5` nodes, depth `2`, covers all
`3` modes, `bellState ∈ densitySet`, `rltExampleAtoms.length = 3`, and `unitBox`/`symmUnitBox`
satisfy McCormick bounds. -/
theorem witness_check_defs :
    tripartiteDichotomyTree.nodeCount = 5 ∧
      tripartiteDichotomyTree.depth = 2 ∧
      tripartiteDichotomyTree.leafList = [0, 1, 2] ∧
      bellState ∈ densitySet (TensorIdx (fun _ : Fin 2 ↦ 2)) ∧
      rltExampleAtoms.length = 3 ∧
      IntervalBox.unitBox.mem (1 / 2) ∧
      IntervalBox.symmUnitBox.mem (-1 / 2) := by
  refine ⟨rfl, rfl, ?_, ghzState_mem_densitySet (by decide), rfl, ?_, ?_⟩
  · simp [tripartiteDichotomyTree, DichotomyTree.leftSpine, DichotomyTree.leafList]
  · simp only [IntervalBox.mem_iff, IntervalBox.unitBox]; norm_num
  · simp only [IntervalBox.mem_iff, IntervalBox.symmUnitBox]; norm_num

attribute [nolint defsWithUnderscore]
  ambientDim TensorIdx RealTensorSpace HermTensorSpace densitySet maximallyMixedState
  realProdTensor hermProdTensor hermDensityProd ConicTensorProgram.coneZ
  ConicTensorProgram.coneT ConicTensorProgram.linMap ConicTensorProgram.offset
  ConicTensorProgram.cost instDecidableEqDichotomyTree instDecidableEqDichotomyTree.decEq
  DichotomyTree.Idx DichotomyTree.instFintypeIdx DichotomyTree.instDecidableEqIdx
  DichotomyTree.leafList DichotomyTree.nodeCount DichotomyTree.depth DichotomyTree.leftSpine
  IntervalBox.lo IntervalBox.hi IntervalBox.unitBox IntervalBox.symmUnitBox IntervalBox.zeroBox
  IntervalBox.mem IntervalBox.splitLeft IntervalBox.splitRight IntervalBox.underEstUpper
  IntervalBox.underEstLower IntervalBox.overEstLeft IntervalBox.overEstRight IntervalBox.underPair
  IntervalBox.overPair instDecidableEqBaseFactor instDecidableEqBaseFactor.decEq
  instDecidableEqExtFactor instDecidableEqExtFactor.decEq instDecidableEqFactorAtom
  instDecidableEqFactorAtom.decEq interpolatedState thresholdProgram ghzVec ghzState bellState
  tripartiteDichotomyTree bellThresholdProgram rltExampleAtoms

end Papers.arxiv_2511_05258
