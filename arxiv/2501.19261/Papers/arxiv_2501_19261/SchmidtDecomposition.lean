module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.HaarSchurWeyl
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Amplitude Matrices, Complex SVD, Schmidt Decomposition, and Flag-Manifold Haar Integration

Formalizes bipartite pure-state amplitude matrices, reduced density identities, rectangular complex
SVD $\Psi = U_A D U_B^T$, Schmidt decomposition into local unitaries on a reference state
$|\psi^{\boldsymbol{\lambda}}\rangle$, and Appendix A's Weil quotient Haar integration over
$(\mathrm{U}(d_A) \times \mathrm{U}(d_B)) / \mathrm{U}(1)^{d_A}$ (including non-normality of
$\mathrm{U}(1)^{d_A}$ for $d_A \ge 2$).

## Main declarations

- `Papers.arxiv_2501_19261.amplitudeMatrix`,
  `Papers.arxiv_2501_19261.amplitudeMatrix_mul_conjTranspose_eq_partialTraceRight`,
  `Papers.arxiv_2501_19261.amplitudeMatrix_conjTranspose_mul_eq_partialTraceLeft`:
  bipartite amplitude matrix and reduced density matrix trace formulas.
- `Papers.arxiv_2501_19261.exists_svd_of_embedding`,
  `Papers.arxiv_2501_19261.exists_svd_fin_antitone`,
  `Papers.arxiv_2501_19261.schmidtRefVec`, `Papers.arxiv_2501_19261.schmidtRefState`,
  `Papers.arxiv_2501_19261.exists_schmidt_decomposition`,
  `Papers.arxiv_2501_19261.exists_schmidt_decomposition_bipartiteQubit`:
  rectangular complex SVD and bipartite Schmidt decomposition.
- `Papers.arxiv_2501_19261.schmidtGaugeSubgroup`,
  `Papers.arxiv_2501_19261.flagManifold_integral_eq_product_haarProb`,
  `Papers.arxiv_2501_19261.flagManifold_integral_linearEntanglementEntropy`,
  `Papers.arxiv_2501_19261.flagManifold_integral_linearStabilizerEntropy`,
  `Papers.arxiv_2501_19261.not_normal_schmidtGaugeSubgroup`:
  Schmidt gauge subgroup $\mathrm{U}(1)^{d_A}$, Weil quotient Haar lifting, and non-normality
  for $d_A \ge 2$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 4 (lines 415–438, Eq. 17) and Appendix A (lines 1190–1216).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ComplexOrder Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Amplitude Matrix and Bipartite Reduced Traces -/

/-- The bipartite amplitude matrix $\Psi_{i,j} = \psi(i, j)$ of a state vector $\psi$. -/
@[nolint defsWithUnderscore]
def amplitudeMatrix {m n : Type*} (ψ : EuclideanSpace ℂ (m × n)) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ ψ.ofLp (i, j)

/-- Definitional unfolding of `amplitudeMatrix`. -/
lemma amplitudeMatrix_def {m n : Type*} (ψ : EuclideanSpace ℂ (m × n)) :
    amplitudeMatrix ψ = Matrix.of fun i j ↦ ψ.ofLp (i, j) := by rfl

/-- Entrywise evaluation of `amplitudeMatrix`. -/
@[simp, grind =]
lemma amplitudeMatrix_apply {m n : Type*} (ψ : EuclideanSpace ℂ (m × n)) (i : m) (j : n) :
    amplitudeMatrix ψ i j = ψ.ofLp (i, j) := by rfl

/-- Tracing out the second subsystem of $|\psi\rangle\langle\psi|$ equals $\Psi \Psi^{\dagger}$. -/
theorem amplitudeMatrix_mul_conjTranspose_eq_partialTraceRight {m n : Type*} [Fintype n]
    (ψ : EuclideanSpace ℂ (m × n)) :
    (Matrix.pureStateDensity ψ).partialTraceRight = amplitudeMatrix ψ * (amplitudeMatrix ψ)ᴴ := by
  simpa [Matrix.pureStateDensity_def, amplitudeMatrix_def, Matrix.unflattenBipartite_def] using
    Matrix.partialTraceRight_pureVecDensity ψ.ofLp

/-- Tracing out the first subsystem of $|\psi\rangle\langle\psi|$ equals
$(\Psi^{\dagger} \Psi)^T$. -/
theorem amplitudeMatrix_conjTranspose_mul_eq_partialTraceLeft {m n : Type*} [Fintype m]
    (ψ : EuclideanSpace ℂ (m × n)) :
    (Matrix.pureStateDensity ψ).partialTraceLeft =
      ((amplitudeMatrix ψ)ᴴ * amplitudeMatrix ψ)ᵀ := by
  simpa [Matrix.pureStateDensity_def, amplitudeMatrix_def, Matrix.unflattenBipartite_def] using
    Matrix.partialTraceLeft_pureVecDensity ψ.ofLp

private lemma pureStateDensity_unitaryConj_eq {p : Type*} [Fintype p]
    (U : Matrix p p ℂ) (v : EuclideanSpace ℂ p) :
    U * Matrix.pureStateDensity v * Uᴴ = Matrix.pureVecDensity (U *ᵥ v.ofLp) := by
  ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.pureStateDensity_apply,
    Matrix.pureVecDensity_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma permMatrix_mem_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Matrix.of fun i j : α ↦ if i = σ j then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; simp only [Matrix.mul_apply, Matrix.one_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ⁻¹ i)
    (fun k _ hk ↦ by simp [show i ≠ σ k from fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)]) (by simp)]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma diagonal_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {θ : α → ℂ} (hθ : ∀ i, ‖θ i‖ = 1) : Matrix.diagonal θ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ i]
  · simp [hij]

/-! ### Part 2: Rectangular Complex SVD and Schmidt Decomposition -/

/-- Rectangular complex SVD along a fixed embedding $\iota : m \hookrightarrow n$:
$A_{i,j} = \sum_k (U_A)_{i,k}\,\sigma_k\,(U_B)_{j,\iota(k)}$ with $U_A \in \mathrm{U}(m)$,
$U_B \in \mathrm{U}(n)$, and $\sigma_k \ge 0$. -/
theorem exists_svd_of_embedding {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) (A : Matrix m n ℂ) :
    ∃ (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ) (σ : m → ℝ),
      (∀ i, 0 ≤ σ i) ∧ ∀ i j,
        A i j = ∑ k : m, (UA : Matrix m m ℂ) i k * (σ k : ℂ) * (UB : Matrix n n ℂ) j (ι k) := by
  have hH := Matrix.isHermitian_mul_conjTranspose_self A
  let UA := hH.eigenvectorUnitary; let lam := hH.eigenvalues
  let σ : m → ℝ := fun k ↦ Real.sqrt (lam k); let B : Matrix m n ℂ := (UA : Matrix m m ℂ)ᴴ * A
  have hσ_sq (k : m) : σ k ^ 2 = lam k :=
    Real.sq_sqrt ((Matrix.posSemidef_self_mul_conjTranspose A).eigenvalues_nonneg k)
  have hBBH : B * Bᴴ = Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
    simpa [B, UA, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hBBH_entry (k l : m) : ∑ j, star (B k j) * B l j = if l = k then (lam k : ℂ) else 0 := by
    have he := congrArg (fun M : Matrix m m ℂ ↦ M l k) hBBH
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at he
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, he]; split_ifs with h <;> simp [h]
  let v : m → EuclideanSpace ℂ n := fun k ↦ WithLp.toLp 2 fun j ↦ ((σ k)⁻¹ : ℂ) * B k j
  let w : n → EuclideanSpace ℂ n := fun l ↦ if hl : ∃ k : m, ι k = l then v hl.choose else 0
  have hw_eq (k : m) : w (ι k) = v k := by simp [w]
  have hortho : Orthonormal ℂ ((ι '' {k : m | σ k ≠ 0}).domRestrict w) := by
    rw [orthonormal_iff_ite]; rintro ⟨_, k₁, hk₁, rfl⟩ ⟨_, k₂, hk₂, rfl⟩
    simp only [Set.domRestrict_apply, hw_eq, Subtype.ext_iff,
      EuclideanSpace.inner_eq_star_dotProduct]
    rw [show (v k₂).ofLp ⬝ᵥ star (v k₁).ofLp =
        ((σ k₁ : ℂ)⁻¹ * (σ k₂ : ℂ)⁻¹) * ∑ j : n, star (B k₁ j) * B k₂ j by
      simp only [v, dotProduct, Pi.star_apply, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      hBBH_entry]
    by_cases hkl : k₁ = k₂
    · subst hkl; simp only [↓reduceIte]; rw [← hσ_sq k₁, Complex.ofReal_pow, sq]
      field_simp [Complex.ofReal_ne_zero.mpr hk₁]
    · simp [hkl, Ne.symm hkl]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := n)) hortho
  let UB : Matrix.unitaryGroup n ℂ := ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix ⇑b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ b⟩
  have hB_eq (k : m) (j : n) : B k j = (σ k : ℂ) * (UB : Matrix n n ℂ) j (ι k) := by
    by_cases hk : σ k = 0
    · have hre : ∑ j' : n, ‖B k j'‖ ^ 2 = 0 := by
        simpa [show lam k = 0 by nlinarith [hσ_sq k], Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow] using congrArg Complex.re (hBBH_entry k k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg ‖B k j'‖] at hre
      simp [norm_eq_zero.mp (sq_eq_zero_iff.mp (hre j (Finset.mem_univ j))), hk]
    · simp only [UB, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, hb (ι k) ⟨k, hk, rfl⟩, hw_eq]
      exact (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk) (B k j)).symm
  have hUA : (UA : Matrix m m ℂ) * (UA : Matrix m m ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self UA
  refine ⟨UA, UB, σ, fun k ↦ Real.sqrt_nonneg (lam k), fun i j ↦ ?_⟩
  conv_lhs => rw [← Matrix.one_mul A, ← hUA, Matrix.mul_assoc,
    show (UA : Matrix m m ℂ)ᴴ * A = B from rfl, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hB_eq, mul_assoc]

/-- Rectangular complex singular value decomposition when $|m| \le |n|$. -/
theorem exists_svd_of_card_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hcard : Fintype.card m ≤ Fintype.card n) (A : Matrix m n ℂ) :
    ∃ (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ) (ι : m ↪ n) (σ : m → ℝ),
      (∀ i, 0 ≤ σ i) ∧ ∀ i j,
        A i j = ∑ k : m, (UA : Matrix m m ℂ) i k * (σ k : ℂ) * (UB : Matrix n n ℂ) j (ι k) :=
  let ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  let ⟨UA, UB, σ, hσ, hA⟩ := exists_svd_of_embedding ι A; ⟨UA, UB, ι, σ, hσ, hA⟩

/-- Rectangular complex SVD on `Fin r` with antitone singular values $\sigma_0 \ge \cdots \ge 0$. -/
theorem exists_svd_fin_antitone {r : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : r ≤ Fintype.card n) (A : Matrix (Fin r) n ℂ) :
    ∃ (UA : Matrix.unitaryGroup (Fin r) ℂ) (UB : Matrix.unitaryGroup n ℂ)
      (ι : Fin r ↪ n) (σ : Fin r → ℝ), (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧ ∀ i j,
        A i j = ∑ k : Fin r, (UA : Matrix _ _ ℂ) i k * (σ k : ℂ) * (UB : Matrix n n ℂ) j (ι k) := by
  obtain ⟨UA, UB, ι, σ, hσ, hA⟩ := exists_svd_of_card_le (by simpa using hcard) A
  let τ : Equiv.Perm (Fin r) := Fin.revPerm.trans (Tuple.sort σ)
  refine ⟨UA * ⟨_, permMatrix_mem_unitary τ⟩, UB, τ.toEmbedding.trans ι, σ ∘ τ,
    fun k ↦ hσ (τ k), fun ⦃a b⦄ hab ↦ by
      simpa [τ, Fin.revPerm_apply] using (Tuple.monotone_sort σ) (Fin.rev_le_rev.mpr hab),
    fun i j ↦ ?_⟩
  simp_rw [show ∀ k, ((UA * ⟨_, permMatrix_mem_unitary τ⟩ :
      Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) i k =
      (UA : Matrix (Fin r) (Fin r) ℂ) i (τ k) from fun k ↦ by simp [Matrix.mul_apply],
    Function.comp_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [hA i j]; exact (Equiv.sum_comp τ _).symm

/-- Canonical Schmidt reference vector
$|\psi^{\boldsymbol{\lambda}}\rangle = \sum_i \sqrt{\lambda_i} |i, \iota(i)\rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def schmidtRefVec {m n : Type*} [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) :
    EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 fun p : m × n ↦ if p.2 = ι p.1 then (Real.sqrt (lam p.1) : ℂ) else 0

/-- Definitional unfolding of `schmidtRefVec`. -/
lemma schmidtRefVec_def {m n : Type*} [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) :
    schmidtRefVec ι lam =
      WithLp.toLp 2 fun p : m × n ↦ if p.2 = ι p.1 then (Real.sqrt (lam p.1) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `schmidtRefVec`. -/
@[simp, grind =]
lemma schmidtRefVec_apply {m n : Type*} [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) (p : m × n) :
    (schmidtRefVec ι lam).ofLp p = if p.2 = ι p.1 then (Real.sqrt (lam p.1) : ℂ) else 0 := by rfl

/-- Density matrix $|\psi^{\boldsymbol{\lambda}}\rangle\langle\psi^{\boldsymbol{\lambda}}|$
of the Schmidt reference state. -/
@[nolint defsWithUnderscore]
noncomputable def schmidtRefState {m n : Type*} [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) :
    Matrix (m × n) (m × n) ℂ :=
  Matrix.pureStateDensity (schmidtRefVec ι lam)

/-- Definitional unfolding of `schmidtRefState`. -/
lemma schmidtRefState_def {m n : Type*} [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) :
    schmidtRefState ι lam = Matrix.pureStateDensity (schmidtRefVec ι lam) := by rfl

/-- Entrywise evaluation of `schmidtRefState`. -/
@[simp, grind =]
lemma schmidtRefState_apply {m n : Type*} [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ)
    (p q : m × n) : schmidtRefState ι lam p q =
      (if p.2 = ι p.1 then (Real.sqrt (lam p.1) : ℂ) else 0) *
        (if q.2 = ι q.1 then (Real.sqrt (lam q.1) : ℂ) else 0) := by
  by_cases hp : p.2 = ι p.1 <;> by_cases hq : q.2 = ι q.1 <;>
    simp [schmidtRefState_def, Matrix.pureStateDensity_apply, hp, hq]

/-- For nonnegative weights summing to $1$, `schmidtRefVec ι lam` has unit norm. -/
theorem norm_schmidtRefVec_eq_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ι : m ↪ n) {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    ‖schmidtRefVec ι lam‖ = 1 := by
  have hsq : ‖schmidtRefVec ι lam‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have hinner (i : m) : ∑ j : n, ‖(schmidtRefVec ι lam).ofLp (i, j)‖ ^ 2 = lam i := by
      rw [Finset.sum_eq_single (ι i) (fun j _ hj ↦ by simp [schmidtRefVec_apply, hj]) (by simp)]
      simp [schmidtRefVec_apply, Real.sq_sqrt (hnonneg i)]
    simp_rw [hinner, hsum]
  nlinarith [norm_nonneg (schmidtRefVec ι lam)]

/-- For nonnegative weights summing to $1$, `schmidtRefState ι lam` satisfies
`IsPureStateMatrix`. -/
theorem isPureStateMatrix_schmidtRefState {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (ι : m ↪ n) {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    IsPureStateMatrix (schmidtRefState ι lam) :=
  schmidtRefState_def ι lam ▸ isPureStateMatrix_pureStateDensity
    (norm_schmidtRefVec_eq_one ι hnonneg hsum)

/-- Tracing out the second subsystem of `schmidtRefState ι lam` yields $\mathrm{diag}(\lambda)$. -/
theorem partialTraceRight_schmidtRefState {m n : Type*} [Fintype n] [DecidableEq m]
    [DecidableEq n] (ι : m ↪ n) {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    (schmidtRefState ι lam).partialTraceRight = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
  ext i₁ i₂
  simp only [Matrix.partialTraceRight_apply, schmidtRefState_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (ι i₁) (fun k _ hk ↦ by simp [hk]) (by simp)]
  by_cases hij : i₁ = i₂
  · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg i₁)]
  · simp [hij]

/-- Linear entanglement entropy of `schmidtRefState ι lam` equals $1 - \sum_i \lambda_i^2$. -/
theorem linearEntanglementEntropy_schmidtRefState {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (ι : m ↪ n) {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    linearEntanglementEntropy (schmidtRefState ι lam) = 1 - ∑ i, lam i ^ 2 := by
  classical
  rw [linearEntanglementEntropy_def, partialTraceRight_schmidtRefState ι hnonneg,
    Matrix.purity_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [← sq, ← Complex.ofReal_pow]

/-- Reduced-density anti-flatness of `schmidtRefState ι lam` equals
$\sum_i \lambda_i^3 - (\sum_i \lambda_i^2)^2$. -/
theorem antiFlatness_schmidtRefState {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ι : m ↪ n) {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    antiFlatness (schmidtRefState ι lam) = ∑ i, lam i ^ 3 - (∑ i, lam i ^ 2) ^ 2 := by
  rw [antiFlatness_def, partialTraceRight_schmidtRefState ι hnonneg,
    Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Schmidt Decomposition** (Section 4, Eq. 17): every pure state $\rho$ on $m \times n$
($\iota : m \hookrightarrow n$) factors as $(U_A \otimes U_B)\,\psi^{\boldsymbol{\lambda}}\,
(U_A \otimes U_B)^{\dagger}$ for local unitaries and Schmidt weights summing to $1$. -/
theorem exists_schmidt_decomposition {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    ∃ (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ) (lam : m → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        ρ = (((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * schmidtRefState ι lam *
          ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ) := by
  obtain ⟨ψ, hψ_norm, rfl⟩ := hρ.exists_pureStateDensity
  obtain ⟨UA, UB, σ, hσ_nonneg, hA⟩ := exists_svd_of_embedding ι (amplitudeMatrix ψ)
  let lam : m → ℝ := fun k ↦ σ k ^ 2; let U := (UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)
  have hvec : U *ᵥ (schmidtRefVec ι lam).ofLp = ψ.ofLp := by
    ext ⟨i, j⟩; simp only [U, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      schmidtRefVec_apply, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, lam, Real.sqrt_sq (hσ_nonneg _), mul_right_comm]
    simpa [amplitudeMatrix_apply] using (hA i j).symm
  have hdens : U * schmidtRefState ι lam * Uᴴ = Matrix.pureStateDensity ψ := by
    rw [schmidtRefState_def, pureStateDensity_unitaryConj_eq, hvec, Matrix.pureStateDensity_def]
  have hsum : ∑ k, lam k = 1 := by
    have hU' : Uᴴ * U = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      simp [← Matrix.star_eq_conjTranspose]
    have htr : ((schmidtRefState ι lam).partialTraceRight).trace = 1 := by
      rw [Matrix.trace_partialTraceRight, ← Matrix.one_mul (schmidtRefState ι lam), ← hU',
        ← Matrix.trace_mul_cycle, hdens, Matrix.trace_pureStateDensity, hψ_norm]; simp
    rw [partialTraceRight_schmidtRefState ι (fun k ↦ sq_nonneg (σ k)),
      Matrix.trace_diagonal] at htr
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re htr
  exact ⟨UA, UB, lam, fun k ↦ sq_nonneg (σ k), hsum, hdens.symm⟩

/-- Canonical zero-padding embedding `QubitIdx nA ↪ QubitIdx nB` when `nA ≤ nB`. -/
@[nolint defsWithUnderscore]
def qubitSplitInj {nA nB : ℕ} (hle : nA ≤ nB) : QubitIdx nA ↪ QubitIdx nB where
  toFun x i := if hi : i.1 < nA then x ⟨i.1, hi⟩ else 0
  inj' x y h := by funext j; simpa [j.2] using congrFun h ⟨j.1, lt_of_lt_of_le j.2 hle⟩

/-- Definitional unfolding of `qubitSplitInj`. -/
lemma qubitSplitInj_def {nA nB : ℕ} (hle : nA ≤ nB) :
    (qubitSplitInj hle : QubitIdx nA → QubitIdx nB) =
      fun x i ↦ if hi : i.1 < nA then x ⟨i.1, hi⟩ else 0 := by rfl

/-- Entrywise evaluation of `qubitSplitInj`. -/
@[simp, grind =]
lemma qubitSplitInj_apply {nA nB : ℕ} (hle : nA ≤ nB) (x : QubitIdx nA) (i : Fin nB) :
    qubitSplitInj hle x i = if hi : i.1 < nA then x ⟨i.1, hi⟩ else 0 := by rfl

/-- **Schmidt Decomposition** for $n_A \le n_B$ qubits on `QubitIdx nA × QubitIdx nB`. -/
theorem exists_schmidt_decomposition_qubit {nA nB : ℕ} (hle : nA ≤ nB)
    {ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    ∃ (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) (UB : Matrix.unitaryGroup (QubitIdx nB) ℂ)
      (lam : QubitIdx nA → ℝ), (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        ρ = (((UA : Matrix _ _ ℂ) ⊗ₖ (UB : Matrix _ _ ℂ)) *
          schmidtRefState (qubitSplitInj hle) lam *
          ((UA : Matrix _ _ ℂ) ⊗ₖ (UB : Matrix _ _ ℂ))ᴴ) :=
  exists_schmidt_decomposition (qubitSplitInj hle) hρ

/-- **Schmidt Decomposition** for an $(n_A + n_B)$-qubit pure state ($n_A \le n_B$) via
`qubitSplitEquiv nA nB`. -/
theorem exists_schmidt_decomposition_bipartiteQubit {nA nB : ℕ} (hle : nA ≤ nB)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ∃ (UA : Matrix.unitaryGroup (QubitIdx nA) ℂ) (UB : Matrix.unitaryGroup (QubitIdx nB) ℂ)
      (lam : QubitIdx nA → ℝ), (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
        ρ = Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
          (((UA : Matrix _ _ ℂ) ⊗ₖ (UB : Matrix _ _ ℂ)) *
            schmidtRefState (qubitSplitInj hle) lam *
            ((UA : Matrix _ _ ℂ) ⊗ₖ (UB : Matrix _ _ ℂ))ᴴ) := by
  let e := qubitSplitEquiv nA nB; let ρ' := Matrix.reindex e e ρ
  have hρ' : IsPureStateMatrix ρ' := ⟨hρ.1.submatrix e.symm,
    by dsimp [ρ']; rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, hρ.2.1],
    by simp only [ρ', Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
       rw [Equiv.sum_comp e.symm fun x ↦ ρ x x]; exact hρ.2.2⟩
  obtain ⟨UA, UB, lam, hnonneg, hsum, hdec⟩ := exists_schmidt_decomposition_qubit hle hρ'
  exact ⟨UA, UB, lam, hnonneg, hsum, by
    rw [show ρ = Matrix.reindex e.symm e.symm ρ' by ext x y; simp [ρ', Matrix.reindex_apply], hdec]⟩

/-! ### Part 3: Weil Quotient Haar Integration and $U(1)^{d_A}$ Flag Gauge Symmetry -/

private lemma opensMeasurableSpace_quotientGroup {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (H : Subgroup G) :
    OpensMeasurableSpace (G ⧸ H) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hs ↦
    measurableSet_quotient.mpr (hs.preimage QuotientGroup.continuous_mk).measurableSet⟩

private lemma integrable_quotientLift {G E : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (H : Subgroup G)
    (μ : Measure G) [IsFiniteMeasure μ] [NormedAddCommGroup E] (f : G → E)
    (hf : Continuous f) (hwd : ∀ g₁ g₂, QuotientGroup.leftRel H g₁ g₂ → f g₁ = f g₂) :
    Integrable (fun q : G ⧸ H ↦ Quotient.liftOn q f hwd)
      (μ.map (QuotientGroup.mk : G → G ⧸ H)) := by
  let _ := opensMeasurableSpace_quotientGroup H
  have hq : Continuous (fun q : G ⧸ H ↦ Quotient.liftOn q f hwd) :=
    (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr hf
  simpa only [integrableOn_univ] using
    hq.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ

/-- Right-coset Haar averages of a function are well-defined on `G ⧸ H`. -/
theorem quotientHaarLift_wellDefined {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [CompactSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E)
    (g₁ g₂ : G) (hrel : QuotientGroup.leftRel H g₁ g₂) :
    (∫ h : H, f (g₁ * h.1) ∂TauCeti.haarProb H) =
      ∫ h : H, f (g₂ * h.1) ∂TauCeti.haarProb H := by
  let k : H := ⟨g₁⁻¹ * g₂, (QuotientGroup.leftRel_apply).mp hrel⟩
  rw [show (fun h : H ↦ f (g₂ * h.1)) = fun h : H ↦ f (g₁ * (k * h).1) from
    funext fun h ↦ by simp [k, mul_assoc]]
  exact (integral_mul_left_eq_self (fun h : H ↦ f (g₁ * h.1)) k).symm

/-- **Weil quotient Haar integration formula** (Appendix A):
$\int_{G/H} \left(\int_H f(g h)\,d\mu_H(h)\right) d\nu(gH) = \int_G f(g)\,d\mu_G(g)$
for compact second-countable $G$, compact $H \le G$, and continuous $f : G \to E$. -/
theorem integral_quotientGroup_integral_haarProb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (H : Subgroup G) [CompactSpace H] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : G → E) (hf : Continuous f) :
    ∫ q : G ⧸ H, Quotient.liftOn q (fun g ↦ ∫ h : H, f (g * h.1) ∂TauCeti.haarProb H)
        (quotientHaarLift_wellDefined H f)
        ∂((TauCeti.haarProb G).map (QuotientGroup.mk : G → G ⧸ H)) =
      ∫ g : G, f g ∂TauCeti.haarProb G := by
  let _ := opensMeasurableSpace_quotientGroup H
  let Φ : G → E := fun g ↦ ∫ h : H, f (g * h.1) ∂TauCeti.haarProb H
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hΦ_cont : Continuous Φ := continuous_of_dominated
    (fun g ↦ (TauCeti.integrable_continuousMap H
      ⟨_, hf.comp (continuous_const.mul continuous_subtype_val)⟩).aestronglyMeasurable)
    (fun g ↦ Filter.Eventually.of_forall fun h ↦ hC (g * h.1) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun h ↦ hf.comp (continuous_id.mul continuous_const))
  have hprod : Integrable (Function.uncurry fun (g : G) (h : H) ↦ f (g * h.1))
      ((TauCeti.haarProb G).prod (TauCeti.haarProb H)) := by
    simpa only [integrableOn_univ] using (show Continuous (Function.uncurry fun (g : G) (h : H) ↦
      f (g * h.1)) from hf.comp (continuous_fst.mul
        (continuous_subtype_val.comp continuous_snd))).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ
  rw [integral_map QuotientGroup.measurable_coe.aemeasurable
    (integrable_quotientLift H (TauCeti.haarProb G) Φ hΦ_cont _).aestronglyMeasurable]
  change (∫ g : G, ∫ h : H, f (g * h.1) ∂TauCeti.haarProb H ∂TauCeti.haarProb G) = _
  rw [integral_integral_swap hprod]
  simp_rw [integral_mul_right_eq_self]
  by_cases hE : CompleteSpace E
  · rw [integral_const, probReal_univ, one_smul]
  · simp [integral_of_not_completeSpace hE]

/-- When $H$ is normal in a compact group $G$ (with Borel quotient), pushforward of
`TauCeti.haarProb G` along `QuotientGroup.mk` equals `TauCeti.haarProb (G ⧸ H)`. -/
theorem haarProb_quotientGroup_map_of_normal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [H.Normal] [BorelSpace (G ⧸ H)] :
    (TauCeti.haarProb G).map (QuotientGroup.mk : G → G ⧸ H) = TauCeti.haarProb (G ⧸ H) := by
  have _ : IsProbabilityMeasure ((TauCeti.haarProb G).map (QuotientGroup.mk : G → G ⧸ H)) :=
    ⟨by rw [Measure.map_apply QuotientGroup.continuous_mk.measurable .univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : ((TauCeti.haarProb G).map (QuotientGroup.mk : G → G ⧸ H)).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure (TauCeti.haarProb G)
      (QuotientGroup.mk' H) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ (TauCeti.haarProb (G ⧸ H))

/-- Weil quotient integration for right-$H$-invariant continuous functions on a compact group $G$
(valid without assuming normality of $H$). -/
theorem integral_quotientGroup_of_rightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) (hf : Continuous f) (hinv : ∀ (g : G) (h : H), f (g * h.1) = f g) :
    ∫ q : G ⧸ H, Quotient.liftOn q f (fun g₁ g₂ hrel ↦
        (hinv g₁ ⟨g₁⁻¹ * g₂, (QuotientGroup.leftRel_apply).mp hrel⟩).symm.trans
          (congrArg f (mul_inv_cancel_left g₁ g₂)))
        ∂((TauCeti.haarProb G).map (QuotientGroup.mk : G → G ⧸ H)) =
      ∫ g : G, f g ∂TauCeti.haarProb G := by
  let _ := opensMeasurableSpace_quotientGroup H
  exact integral_map QuotientGroup.measurable_coe.aemeasurable
    (integrable_quotientLift H (TauCeti.haarProb G) f hf _).aestronglyMeasurable

/-- Normalized Haar probability measure on a product of compact topological groups equals the
product measure. -/
theorem haarProb_prod_eq (G₁ G₂ : Type*) [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
    [MeasurableSpace G₂] [BorelSpace G₂] [SecondCountableTopologyEither G₁ G₂] :
    TauCeti.haarProb (G₁ × G₂) = (TauCeti.haarProb G₁).prod (TauCeti.haarProb G₂) :=
  (Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    ((TauCeti.haarProb G₁).prod (TauCeti.haarProb G₂)) (TauCeti.haarProb (G₁ × G₂))).symm

/-- The $U(1)^{d_A}$ diagonal Schmidt gauge subgroup
$H = \{(\mathrm{diag}(\theta), \mathrm{diag}(\theta^*_{\mathrm{ext}}))\}
\le \mathrm{U}(m) \times \mathrm{U}(n)$ stabilizing $|\psi^{\boldsymbol{\lambda}}\rangle$. -/
@[nolint defsWithUnderscore]
def schmidtGaugeSubgroup {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ι : m ↪ n) : Subgroup (Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ) where
  carrier := {p | ∃ θ : m → ℂ, (∀ i, ‖θ i‖ = 1) ∧
    (p.1 : Matrix m m ℂ) = Matrix.diagonal θ ∧
    (p.2 : Matrix n n ℂ) = Matrix.diagonal (Function.extend ι (star ∘ θ) (fun _ ↦ 1))}
  one_mem' := ⟨fun _ ↦ 1, fun _ ↦ norm_one, by simp, by
    rw [show Function.extend ι (star ∘ fun _ : m ↦ (1 : ℂ)) (fun _ ↦ 1) = fun _ ↦ 1 by
      ext j; simp [Function.extend_def], Matrix.diagonal_one]; rfl⟩
  mul_mem' {a b} := fun ⟨θ₁, hθ₁, ha₁, ha₂⟩ ⟨θ₂, hθ₂, hb₁, hb₂⟩ ↦
    ⟨fun i ↦ θ₁ i * θ₂ i, fun i ↦ by rw [norm_mul, hθ₁ i, hθ₂ i, mul_one],
      by simp [Prod.fst_mul, ha₁, hb₁], by
      simp only [Prod.snd_mul, Submonoid.coe_mul, ha₂, hb₂, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; simp only [Function.extend_def, Function.comp_apply, star_mul']
      split_ifs <;> simp⟩
  inv_mem' {a} := fun ⟨θ, hθ, ha₁, ha₂⟩ ↦ ⟨star ∘ θ, fun i ↦ by simp [hθ i], by
      simp [Prod.fst_inv, show ((a.1⁻¹ : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) =
        (a.1 : Matrix m m ℂ)ᴴ from rfl, ha₁, Matrix.diagonal_conjTranspose], by
      simp only [Prod.snd_inv, show ((a.2⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        (a.2 : Matrix n n ℂ)ᴴ from rfl, ha₂, Matrix.diagonal_conjTranspose]
      congr 1; ext j; simp only [Pi.star_apply, Function.extend_def, Function.comp_apply]
      split_ifs <;> simp⟩

/-- Membership characterization for `schmidtGaugeSubgroup`. -/
@[simp]
theorem mem_schmidtGaugeSubgroup_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n)
    (p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ) :
    p ∈ schmidtGaugeSubgroup ι ↔
      ∃ θ : m → ℂ, (∀ i, ‖θ i‖ = 1) ∧ (p.1 : Matrix m m ℂ) = Matrix.diagonal θ ∧
        (p.2 : Matrix n n ℂ) = Matrix.diagonal (Function.extend ι (star ∘ θ) (fun _ ↦ 1)) := by rfl

/-- Entrywise characterization of `schmidtGaugeSubgroup` without existential quantifiers. -/
theorem mem_schmidtGaugeSubgroup_iff_entries {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n)
    (p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ) :
    p ∈ schmidtGaugeSubgroup ι ↔
      (∀ i₁ i₂ : m, i₁ ≠ i₂ → (p.1 : Matrix m m ℂ) i₁ i₂ = 0) ∧
      (∀ j₁ j₂ : n, j₁ ≠ j₂ → (p.2 : Matrix n n ℂ) j₁ j₂ = 0) ∧
      (∀ i : m, (p.2 : Matrix n n ℂ) (ι i) (ι i) = star ((p.1 : Matrix m m ℂ) i i)) ∧
      (∀ j : n, j ∉ Set.range ι → (p.2 : Matrix n n ℂ) j j = 1) := by
  refine ⟨fun ⟨θ, _, h1, h2⟩ ↦ ⟨fun _ _ h ↦ by simp [h1, h], fun _ _ h ↦ by simp [h2, h],
    fun i ↦ by simp [h1, h2, ι.injective.extend_apply],
    fun j hj ↦ by simp [h2, Function.extend_apply' _ _ _ hj]⟩,
    fun ⟨hoff1, hoff2, hdiag, hcomp⟩ ↦ ?_⟩
  let θ : m → ℂ := fun i ↦ (p.1 : Matrix m m ℂ) i i
  refine (mem_schmidtGaugeSubgroup_iff ι p).mpr ⟨θ, fun i ↦ ?_,
    by ext i₁ i₂; by_cases hij : i₁ = i₂ <;> simp [θ, hij, hoff1], by
    ext j₁ j₂; by_cases hj : j₁ = j₂
    · subst hj; by_cases hr : j₁ ∈ Set.range ι
      · rcases hr with ⟨i, rfl⟩; simp [θ, ι.injective.extend_apply, hdiag i]
      · simp [Function.extend_apply' _ _ _ hr, hcomp j₁ hr]
    · simp [hoff2 j₁ j₂ hj, hj]⟩
  have he := congrArg (fun M : Matrix m m ℂ ↦ M i i) (Unitary.coe_star_mul_self p.1)
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, ↓reduceIte] at he
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hoff1 k i hki]) (by simp)] at he
  nlinarith [norm_nonneg (θ i), show ‖θ i‖ ^ 2 = 1 by
    simpa [θ, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using
      congrArg Complex.re he]

/-- `schmidtGaugeSubgroup ι` is closed in $\mathrm{U}(m) \times \mathrm{U}(n)$. -/
theorem isClosed_schmidtGaugeSubgroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) :
    IsClosed
      (schmidtGaugeSubgroup ι : Set (Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ)) := by
  have h1c (i₁ i₂ : m) : Continuous (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      (p.1 : Matrix m m ℂ) i₁ i₂) := (continuous_subtype_val.comp continuous_fst).matrix_elem i₁ i₂
  have h2c (j₁ j₂ : n) : Continuous (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      (p.2 : Matrix n n ℂ) j₁ j₂) := (continuous_subtype_val.comp continuous_snd).matrix_elem j₁ j₂
  rw [show (schmidtGaugeSubgroup ι : Set (Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ)) =
      (⋂ (i₁ : m) (i₂ : m) (_ : i₁ ≠ i₂), {p | (p.1 : Matrix m m ℂ) i₁ i₂ = 0}) ∩
      ((⋂ (j₁ : n) (j₂ : n) (_ : j₁ ≠ j₂), {p | (p.2 : Matrix n n ℂ) j₁ j₂ = 0}) ∩
      ((⋂ (i : m), {p | (p.2 : Matrix n n ℂ) (ι i) (ι i) = star ((p.1 : Matrix m m ℂ) i i)}) ∩
      (⋂ (j : n) (_ : j ∉ Set.range ι), {p | (p.2 : Matrix n n ℂ) j j = 1}))) from Set.ext fun p ↦
    by simpa [Set.mem_ofPred_eq] using mem_schmidtGaugeSubgroup_iff_entries ι p]
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_eq (h1c _ _) continuous_const).inter <|
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (h2c _ _) continuous_const).inter <|
    (isClosed_iInter fun i ↦ isClosed_eq (h2c (ι i) (ι i)) (h1c i i).star).inter <|
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (h2c _ _) continuous_const

/-- `schmidtGaugeSubgroup ι` is compact. -/
theorem compactSpace_schmidtGaugeSubgroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) : CompactSpace (schmidtGaugeSubgroup ι) :=
  isCompact_iff_compactSpace.mp (isClosed_schmidtGaugeSubgroup ι).isCompact

/-- Every gauge pair $(V_A, V_B) \in \mathrm{schmidtGaugeSubgroup}\,\iota$ stabilizes
`schmidtRefState ι lam`. -/
theorem schmidtGaugeSubgroup_stabilizes_schmidtRefState {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ)
    {p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ} (hp : p ∈ schmidtGaugeSubgroup ι) :
    ((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) * schmidtRefState ι lam *
      ((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ))ᴴ = schmidtRefState ι lam := by
  rcases (mem_schmidtGaugeSubgroup_iff ι p).mp hp with ⟨θ, hθ, h1, h2⟩
  suffices hvec : ((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) *ᵥ
      (schmidtRefVec ι lam).ofLp = (schmidtRefVec ι lam).ofLp by
    rw [schmidtRefState_def, pureStateDensity_unitaryConj_eq, hvec, Matrix.pureStateDensity_def]
  ext ⟨i, j⟩; simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, h1, h2,
    Matrix.diagonal_apply, schmidtRefVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp),
    Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
  by_cases hj : j = ι i
  · subst hj; simp [ι.injective.extend_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ i]
  · simp [hj]

/-- Right-invariance of the Schmidt orbit map under `schmidtGaugeSubgroup ι`. -/
theorem kronecker_unitaryConj_schmidtRefState_mul_mem {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ)
    (q : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ)
    {h : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ} (hh : h ∈ schmidtGaugeSubgroup ι) :
    ((((q * h).1 : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) ⊗ₖ
      (((q * h).2 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) * schmidtRefState ι lam *
      ((((q * h).1 : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) ⊗ₖ
      (((q * h).2 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ))ᴴ =
      ((q.1 : Matrix m m ℂ) ⊗ₖ (q.2 : Matrix n n ℂ)) * schmidtRefState ι lam *
        ((q.1 : Matrix m m ℂ) ⊗ₖ (q.2 : Matrix n n ℂ))ᴴ := by
  let Uq := (q.1 : Matrix m m ℂ) ⊗ₖ (q.2 : Matrix n n ℂ)
  rw [show ((((q * h).1 : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) ⊗ₖ
      (((q * h).2 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) = Uq *
      ((h.1 : Matrix m m ℂ) ⊗ₖ (h.2 : Matrix n n ℂ)) by simp [Uq, Matrix.mul_kronecker_mul],
    Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ Uq * M * Uqᴴ)
    (schmidtGaugeSubgroup_stabilizes_schmidtRefState ι lam hh)

/-- Coset well-definedness for functions of the Schmidt orbit
$(U_A \otimes U_B)\,\psi^{\boldsymbol{\lambda}}\,(U_A \otimes U_B)^\dagger$. -/
theorem schmidtOrbit_eq_of_leftRel {m n E : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) (F : Matrix (m × n) (m × n) ℂ → E)
    (g₁ g₂ : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ)
    (hrel : QuotientGroup.leftRel (schmidtGaugeSubgroup ι) g₁ g₂) :
    F (((g₁.1 : Matrix m m ℂ) ⊗ₖ (g₁.2 : Matrix n n ℂ)) * schmidtRefState ι lam *
      ((g₁.1 : Matrix m m ℂ) ⊗ₖ (g₁.2 : Matrix n n ℂ))ᴴ) =
    F (((g₂.1 : Matrix m m ℂ) ⊗ₖ (g₂.2 : Matrix n n ℂ)) * schmidtRefState ι lam *
      ((g₂.1 : Matrix m m ℂ) ⊗ₖ (g₂.2 : Matrix n n ℂ))ᴴ) := by
  rw [(mul_inv_cancel_left g₁ g₂).symm]
  exact (congrArg F (kronecker_unitaryConj_schmidtRefState_mul_mem ι lam g₁
    ((QuotientGroup.leftRel_apply).mp hrel))).symm

/-- **Flag-manifold Haar integration equals product Haar integration** (Eqs. 19 & A2). -/
theorem flagManifold_integral_eq_product_haarProb {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) (lam : m → ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : Matrix (m × n) (m × n) ℂ → E) (hF : Continuous F) :
    (∫ q : (Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ) ⧸ schmidtGaugeSubgroup ι,
      Quotient.liftOn q (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
        F (((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) * schmidtRefState ι lam *
          ((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ))ᴴ))
        (schmidtOrbit_eq_of_leftRel ι lam F)
      ∂(((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))).map QuotientGroup.mk)) =
      ∫ UA : Matrix.unitaryGroup m ℂ, ∫ UB : Matrix.unitaryGroup n ℂ,
        F (((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ)) * schmidtRefState ι lam *
          ((UA : Matrix m m ℂ) ⊗ₖ (UB : Matrix n n ℂ))ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup n ℂ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ) := by
  let _ : SecondCountableTopology (Matrix.unitaryGroup m ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix m m ℂ)).secondCountableTopology
  let f : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ → E := fun p ↦
    F (((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) * schmidtRefState ι lam *
      ((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ))ᴴ)
  have hK : Continuous (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      (p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).matrix_kronecker
      (continuous_subtype_val.comp continuous_snd)
  have hf_cont : Continuous f := hF.comp ((hK.mul continuous_const).mul hK.matrix_conjTranspose)
  rw [← haarProb_prod_eq (Matrix.unitaryGroup m ℂ) (Matrix.unitaryGroup n ℂ),
    integral_quotientGroup_of_rightInvariant (schmidtGaugeSubgroup ι) f hf_cont
      (fun g h ↦ congrArg F (kronecker_unitaryConj_schmidtRefState_mul_mem ι lam g h.2)),
    haarProb_prod_eq (Matrix.unitaryGroup m ℂ) (Matrix.unitaryGroup n ℂ)]
  exact integral_prod f (by simpa only [integrableOn_univ] using
    hf_cont.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)

/-- Continuity of `linearEntanglementEntropy` on `Matrix (m × n) (m × n) ℂ`. -/
theorem continuous_linearEntanglementEntropy {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (linearEntanglementEntropy (m := m) (n := n)) := by
  have hpt : Continuous (Matrix.partialTraceRight : Matrix (m × n) (m × n) ℂ → Matrix m m ℂ) :=
    continuous_matrix fun i j ↦ (continuous_finsetSum _ fun k _ ↦
      continuous_id.matrix_elem (i, k) (j, k)).congr fun ρ ↦
        (Matrix.partialTraceRight_apply ρ i j).symm
  exact (continuous_const.sub (Complex.continuous_re.comp (hpt.mul hpt).matrix_trace)).congr
    fun ρ ↦ (linearEntanglementEntropy_def ρ).symm

/-- Continuity of `linearStabilizerEntropy` on `Matrix (QubitIdx n) (QubitIdx n) ℂ`. -/
theorem continuous_linearStabilizerEntropy {n : ℕ} :
    Continuous (linearStabilizerEntropy (n := n)) := by
  have hkp : Continuous (fun ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ ↦
      ρ.kroneckerPower (Fin 4)) := continuous_matrix fun σ τ ↦ by
    simp only [Matrix.kroneckerPower_apply]
    exact continuous_finsetProd _ fun r _ ↦ continuous_id.matrix_elem (σ r) (τ r)
  exact (show Continuous fun ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ ↦
      1 - (2 : ℝ) ^ n * (pauliQ n * ρ.kroneckerPower (Fin 4)).trace.re from
    continuous_const.sub <| continuous_const.mul <|
      Complex.continuous_re.comp (continuous_const.matrix_mul hkp).matrix_trace).congr
    fun ρ ↦ by rw [linearStabilizerEntropy_def, stabilizerPurity_def]

/-- Bipartite linear stabilizer entropy on `QubitIdx nA × QubitIdx nB`. -/
@[nolint defsWithUnderscore]
noncomputable def bipartiteStabilizerEntropy (nA nB : ℕ)
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) : ℝ :=
  linearStabilizerEntropy
    (Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm ρ)

/-- Definitional unfolding of `bipartiteStabilizerEntropy`. -/
lemma bipartiteStabilizerEntropy_def (nA nB : ℕ)
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    bipartiteStabilizerEntropy nA nB ρ = linearStabilizerEntropy
      (Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm ρ) := by rfl

/-- Evaluation of `bipartiteStabilizerEntropy`. -/
@[simp]
lemma bipartiteStabilizerEntropy_apply (nA nB : ℕ)
    (ρ : Matrix (QubitIdx nA × QubitIdx nB) (QubitIdx nA × QubitIdx nB) ℂ) :
    bipartiteStabilizerEntropy nA nB ρ = linearStabilizerEntropy
      (Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm ρ) := by rfl

/-- Flag-manifold Haar average of `linearEntanglementEntropy` along the Schmidt orbit equals
$1 - \sum_i \lambda_i^2$. -/
theorem flagManifold_integral_linearEntanglementEntropy {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    (∫ q : (Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ) ⧸ schmidtGaugeSubgroup ι,
      Quotient.liftOn q (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
        linearEntanglementEntropy (((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ)) *
          schmidtRefState ι lam * ((p.1 : Matrix m m ℂ) ⊗ₖ (p.2 : Matrix n n ℂ))ᴴ))
        (schmidtOrbit_eq_of_leftRel ι lam linearEntanglementEntropy)
      ∂(((TauCeti.haarProb (Matrix.unitaryGroup m ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup n ℂ))).map QuotientGroup.mk)) =
      1 - ∑ i, lam i ^ 2 := by
  rw [flagManifold_integral_eq_product_haarProb ι lam linearEntanglementEntropy
    continuous_linearEntanglementEntropy]
  simp_rw [linearEntanglementEntropy_kronecker_unitaryConj,
    linearEntanglementEntropy_schmidtRefState ι hnonneg, integral_const, probReal_univ, one_smul]

/-- Flag-manifold Haar average of `bipartiteStabilizerEntropy` along the Schmidt orbit equals the
product Haar integral over $\mathrm{U}(2^{n_A}) \times \mathrm{U}(2^{n_B})$ (Appendix A). -/
theorem flagManifold_integral_linearStabilizerEntropy {nA nB : ℕ} (hle : nA ≤ nB)
    (lam : QubitIdx nA → ℝ) :
    (∫ q : (Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ) ⧸
        schmidtGaugeSubgroup (qubitSplitInj hle),
      Quotient.liftOn q
        (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          bipartiteStabilizerEntropy nA nB (((p.1 : Matrix _ _ ℂ) ⊗ₖ (p.2 : Matrix _ _ ℂ)) *
            schmidtRefState (qubitSplitInj hle) lam *
            ((p.1 : Matrix _ _ ℂ) ⊗ₖ (p.2 : Matrix _ _ ℂ))ᴴ))
        (schmidtOrbit_eq_of_leftRel (qubitSplitInj hle) lam (bipartiteStabilizerEntropy nA nB))
      ∂(((TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))).map QuotientGroup.mk)) =
      ∫ UA : Matrix.unitaryGroup (QubitIdx nA) ℂ,
        ∫ UB : Matrix.unitaryGroup (QubitIdx nB) ℂ,
          bipartiteStabilizerEntropy nA nB (((UA : Matrix _ _ ℂ) ⊗ₖ (UB : Matrix _ _ ℂ)) *
            schmidtRefState (qubitSplitInj hle) lam *
            ((UA : Matrix _ _ ℂ) ⊗ₖ (UB : Matrix _ _ ℂ))ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ) :=
  flagManifold_integral_eq_product_haarProb (qubitSplitInj hle) lam
    (bipartiteStabilizerEntropy nA nB) <|
    (continuous_linearStabilizerEntropy.comp <| continuous_matrix fun i j ↦
      continuous_id.matrix_elem (qubitSplitEquiv nA nB i) (qubitSplitEquiv nA nB j)).congr
      fun _ ↦ (bipartiteStabilizerEntropy_def nA nB _).symm

/-- For $d_A = |m| \ge 2$, `schmidtGaugeSubgroup ι` is not normal in
$\mathrm{U}(m) \times \mathrm{U}(n)$. -/
theorem not_normal_schmidtGaugeSubgroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ι : m ↪ n) (hm : 2 ≤ Fintype.card m) :
    ¬ (schmidtGaugeSubgroup ι).Normal := by
  intro hNorm; obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card m)
  let θ : m → ℂ := fun i ↦ if i = i₀ then (-1 : ℂ) else 1
  have hθ : ∀ i, ‖θ i‖ = 1 := fun i ↦ by dsimp [θ]; split_ifs <;> norm_num
  let θext : n → ℂ := Function.extend ι (star ∘ θ) (fun _ ↦ 1)
  have hθext : ∀ j, ‖θext j‖ = 1 := fun j ↦ by
    simp only [θext, Function.extend_def, Function.comp_apply]; split_ifs <;> simp [hθ]
  let h : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ :=
    (⟨_, diagonal_mem_unitaryGroup hθ⟩, ⟨_, diagonal_mem_unitaryGroup hθext⟩)
  let σ := Equiv.swap i₀ i₁
  let g : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ :=
    (⟨_, permMatrix_mem_unitary σ⟩, 1)
  have hmatch := ((mem_schmidtGaugeSubgroup_iff_entries ι (g * h * g⁻¹)).mp
    (hNorm.conj_mem h ((mem_schmidtGaugeSubgroup_iff ι h).mpr ⟨θ, hθ, rfl, rfl⟩) g)).2.2.1 i₁
  have hL : ((g * h * g⁻¹).2 : Matrix n n ℂ) (ι i₁) (ι i₁) = 1 := by
    simp [g, h, θext, ι.injective.extend_apply, θ, hne.symm]
  have hR : ((g * h * g⁻¹).1 : Matrix m m ℂ) i₁ i₁ = -1 := by
    simp only [Prod.fst_mul, Prod.fst_inv, Submonoid.coe_mul, show ((g.1⁻¹ :
      Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) = (g.1 : Matrix m m ℂ)ᴴ from rfl, g, h,
      Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [show i₁ ≠ σ k from fun heq ↦
      hk (σ.injective (heq.symm.trans (Equiv.swap_apply_left i₀ i₁).symm))]) (by simp),
      Finset.sum_eq_single i₀ (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp [show i₁ = σ i₀ from (Equiv.swap_apply_left i₀ i₁).symm, θ]
  rw [hL, hR] at hmatch; norm_num at hmatch

end Papers.arxiv_2501_19261
