module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09194.PartialCorrelationResiduals

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Partial Correlation Spectrum Bounds and Counterexamples

This module formalizes the support-degree, variance inflation factor, and Ostrowski--Rayleigh
spectral bounds for the precision matrix $\Sigma^{-1}$ and partial correlation matrix $\tilde{R}$
in Section 3.3 and Appendix E of Xudong Sun, Alex Markham, Pratik Misra, and Carsten Marr,
*"Addressing pitfalls in implicit unobserved confounding synthesis using explicit block
hierarchical ancestral sampling"* (`arXiv:2503.09194v2`), under standard Lean axioms.

## Main declarations

- **Support-degree and Schur-test bounds for DAG adjacency matrices**:
  `Papers.arxiv_2503_09194.rowSupportDeg`,
  `Papers.arxiv_2503_09194.maxSupportDeg`,
  `Papers.arxiv_2503_09194.IsDAGWeightMatrix.noTwoCycles`,
  `Papers.arxiv_2503_09194.IsDAGWeightMatrix.diag_eq_zero`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_add_transpose_le_maxSupportDeg_mul`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_add_transpose_le_maxSupportDeg_mul_of_noTwoCycles`,
  `Papers.arxiv_2503_09194.neg_add_transpose_rayleigh_le_maxSupportDeg_mul_of_noTwoCycles`,
  `Papers.arxiv_2503_09194.mulVec_dotProduct_self_le_maxSupportDeg_sq_of_noTwoCycles`.
- **Variance inflation factor and unconstrained partial-correlation spectrum bounds**:
  `Papers.arxiv_2503_09194.inv_diag_le_inv_apply_of_posDef`,
  `Papers.arxiv_2503_09194.one_le_inv_apply_of_posDef_corr`,
  `Papers.arxiv_2503_09194.eigenvalue_partialCorrMatrix_bounds_of_posDef`.
- **Ostrowski--Rayleigh congruence bounds and closed-form repaired SEM bounds**:
  `Papers.arxiv_2503_09194.dotProduct_congruence_mulVec`,
  `Papers.arxiv_2503_09194.rayleigh_congruence_le`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_sem_precision_le`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_sem_precision_le_of_isDAG`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_partialCorrMatrix_le_sup_diag_mul`,
  `Papers.arxiv_2503_09194.inv_sem_precision_diag_le_of_loopFree`,
  `Papers.arxiv_2503_09194.sem_cov_diag_le_two_mul_sup_diag_mul_row_sq`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_partialCorrMatrix_le_two_mul_sup_diag_mul`,
  `Papers.arxiv_2503_09194.abs_eigenvalue_partialCorrMatrix_sem_le_of_isDAG`.
- **DAG counterexamples**:
  `Papers.arxiv_2503_09194.lemma5_coro4_counterexample`,
  `Papers.arxiv_2503_09194.lemma8_thm2_step_counterexample`,
  `Papers.arxiv_2503_09194.thm_spectrum_par_corr_counterexample`.

## Source correspondence

- `previous_dgp_sem.tex` & `app_proof.tex` (`proof_inv_Sigma_spectrum.tex`,
  `lemma_diag_inv_corr.tex`): Lemma 6, Lemma 7, Corollary 4, Lemma 8, Corollary 5, Lemma 9,
  Theorem 2, and
  Remark 10.
-/

public section

namespace Papers.arxiv_2503_09194

open Matrix

/-! ### Support-degree bounds for $W + W^T$ and Schur-test bound for $W^T W$ -/

section SupportDegreeAndSchur

variable {n : Type*}

/-- The support degree of vertex $i$ in $W + W^T$, defined as the number of $j$ with
$(W + W^T)_{i,j} \neq 0$. -/
noncomputable def rowSupportDeg [Fintype n] (W : Matrix n n ℝ) (i : n) : ℕ :=
  (@Finset.filter n (fun j : n ↦ (W + Wᵀ) i j ≠ 0) (Classical.decPred _) Finset.univ).card

/-- Definitional expansion of `rowSupportDeg`. -/
theorem rowSupportDeg_def [Fintype n] (W : Matrix n n ℝ) (i : n)
    [DecidablePred fun j : n ↦ (W + Wᵀ) i j ≠ 0] :
    rowSupportDeg W i = (Finset.univ.filter fun j : n ↦ (W + Wᵀ) i j ≠ 0).card := by
  change (@Finset.filter n (fun j : n ↦ (W + Wᵀ) i j ≠ 0)
    (Classical.decPred _) Finset.univ).card = _
  congr 1; ext j; simp only [Finset.mem_filter]

/-- The maximum support degree $d_{\max}(W) = \max_i d_i(W + W^T)$ across all vertices. -/
noncomputable def maxSupportDeg [Fintype n] (W : Matrix n n ℝ) : ℕ :=
  Finset.univ.sup (rowSupportDeg W)

/-- Definitional expansion of `maxSupportDeg`. -/
theorem maxSupportDeg_def [Fintype n] (W : Matrix n n ℝ) :
    maxSupportDeg W = Finset.univ.sup (rowSupportDeg W) := by rfl

/-- Every vertex support degree is bounded by `maxSupportDeg W`. -/
theorem rowSupportDeg_le_maxSupportDeg [Fintype n] (W : Matrix n n ℝ) (i : n) :
    rowSupportDeg W i ≤ maxSupportDeg W := Finset.le_sup (Finset.mem_univ i)

/-- Every DAG edge-weight matrix has no 2-cycles: for all $i, j$, either $W_{i,j} = 0$ or
$W_{j,i} = 0$. -/
theorem IsDAGWeightMatrix.noTwoCycles {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsDAGWeightMatrix W) (i j : Fin m) : W i j = 0 ∨ W j i = 0 := by
  rw [isDAGWeightMatrix_def] at hW
  rcases hW with ⟨σ, L, hL, rfl⟩
  rw [isStrictlyLowerTriangular_def] at hL
  simp only [permMatrix_conj_apply]
  rcases le_total (σ i) (σ j) with h | h
  · exact Or.inl (hL (σ i) (σ j) h)
  · exact Or.inr (hL (σ j) (σ i) h)

/-- Every DAG edge-weight matrix is loop-free: $W_{i,i} = 0$ for all $i$. -/
theorem IsDAGWeightMatrix.diag_eq_zero {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsDAGWeightMatrix W) (i : Fin m) : W i i = 0 := by
  simpa using hW.pow_diag_zero le_rfl i

/-- Spectral radius bound for $W + W^T$: every real eigenvalue $\mu$ of `Matrix.toLin' (W + Wᵀ)`
satisfies $|\mu| \le d_{\max}(W) \max_{i,j} |(W + W^T)_{i,j}|$. -/
theorem abs_eigenvalue_add_transpose_le_maxSupportDeg_mul [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (W + Wᵀ)) μ)
    (hne : (Finset.univ : Finset (n × n)).Nonempty) :
    |μ| ≤ (maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |(W + Wᵀ) p.1 p.2| := by
  classical
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hμ
  rw [Matrix.mem_gershgorinDisc_iff, Real.norm_eq_abs] at hi
  let M : ℝ := Finset.univ.sup' hne fun p : n × n ↦ |(W + Wᵀ) p.1 p.2|
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := id hne
    exact (abs_nonneg _).trans (Finset.le_sup' (fun p : n × n ↦ |(W + Wᵀ) p.1 p.2|) hp₀)
  have htri : |μ| ≤ ∑ j : n, |(W + Wᵀ) i j| := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : n ↦ ‖(W + Wᵀ) i j‖) (Finset.mem_univ i)
    rw [← Matrix.offDiagRowSum_def] at hsplit; simp only [Real.norm_eq_abs] at hsplit
    have h1 : |μ| ≤ |μ - (W + Wᵀ) i i| + |(W + Wᵀ) i i| := by
      simpa using abs_add_le (μ - (W + Wᵀ) i i) ((W + Wᵀ) i i)
    linarith
  have hfilter : (∑ j : n, |(W + Wᵀ) i j|) =
      ∑ j ∈ Finset.univ.filter (fun j : n ↦ (W + Wᵀ) i j ≠ 0), |(W + Wᵀ) i j| := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
  have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : n ↦ (W + Wᵀ) i j ≠ 0), |(W + Wᵀ) i j|) ≤
      (rowSupportDeg W i : ℝ) * M := by
    have hle : ∀ j ∈ Finset.univ.filter (fun j : n ↦ (W + Wᵀ) i j ≠ 0), |(W + Wᵀ) i j| ≤ M :=
      fun j _ ↦ Finset.le_sup' (fun p : n × n ↦ |(W + Wᵀ) p.1 p.2|) (Finset.mem_univ (i, j))
    refine (Finset.sum_le_sum hle).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, rowSupportDeg_def]
  have hdeg : (rowSupportDeg W i : ℝ) * M ≤ (maxSupportDeg W : ℝ) * M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast rowSupportDeg_le_maxSupportDeg W i) hM_nonneg
  exact htri.trans (hfilter ▸ (hsum_le.trans hdeg))

/-- When $W$ has no 2-cycles ($\forall i, j,\ W_{i,j} = 0 \lor W_{j,i} = 0$), every real eigenvalue
$\mu$ of `Matrix.toLin' (W + Wᵀ)` satisfies $|\mu| \le d_{\max}(W) \max_{i,j} |W_{i,j}|$. -/
theorem abs_eigenvalue_add_transpose_le_maxSupportDeg_mul_of_noTwoCycles [Fintype n]
    [DecidableEq n] {W : Matrix n n ℝ} (hno2 : ∀ i j : n, W i j = 0 ∨ W j i = 0) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (W + Wᵀ)) μ)
    (hne : (Finset.univ : Finset (n × n)).Nonempty) :
    |μ| ≤ (maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2| := by
  refine (abs_eigenvalue_add_transpose_le_maxSupportDeg_mul W hμ hne).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le hne _ fun p _ ↦ ?_) (Nat.cast_nonneg _)
  rcases hno2 p.1 p.2 with h1 | h2
  · simp only [Matrix.add_apply, Matrix.transpose_apply, h1, zero_add]
    exact Finset.le_sup' (fun q : n × n ↦ |W q.1 q.2|) (Finset.mem_univ (p.2, p.1))
  · simp only [Matrix.add_apply, Matrix.transpose_apply, h2, add_zero]
    exact Finset.le_sup' (fun q : n × n ↦ |W q.1 q.2|) (Finset.mem_univ p)

/-- Rayleigh upper bound for $-(W + W^T)$ when $W$ has no 2-cycles:
$-x^T (W + W^T) x \le (d_{\max}(W) \max_{i,j} |W_{i,j}|) (x^T x)$. -/
theorem neg_add_transpose_rayleigh_le_maxSupportDeg_mul_of_noTwoCycles [Fintype n]
    {W : Matrix n n ℝ} (hno2 : ∀ i j : n, W i j = 0 ∨ W j i = 0)
    (hne : (Finset.univ : Finset (n × n)).Nonempty) (x : n → ℝ) :
    -(x ⬝ᵥ ((W + Wᵀ) *ᵥ x)) ≤
      ((maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2|) * (x ⬝ᵥ x) := by
  classical
  have hB : (W + Wᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  set R : ℝ := (maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2|
  have hlb : (-R) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W + Wᵀ) *ᵥ x) := by
    refine isHermitian_le_rayleigh_of_le_eigenvalues hB (fun i ↦ ?_) x
    exact (abs_le.mp (abs_eigenvalue_add_transpose_le_maxSupportDeg_mul_of_noTwoCycles hno2
      (hasEigenvalue_isHermitian_eigenvalues hB i) hne)).1
  linarith

private lemma row_abs_sum_le_maxSupportDeg_mul [Fintype n] {W : Matrix n n ℝ}
    (hno2 : ∀ i j : n, W i j = 0 ∨ W j i = 0)
    (hne : (Finset.univ : Finset (n × n)).Nonempty) (i : n) :
    (∑ j : n, |W i j|) ≤
      (maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2| := by
  classical
  let M : ℝ := Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2|
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := id hne
    exact (abs_nonneg _).trans (Finset.le_sup' (fun p : n × n ↦ |W p.1 p.2|) hp₀)
  have hsub : (Finset.univ.filter fun j : n ↦ W i j ≠ 0) ⊆
      (Finset.univ.filter fun j : n ↦ (W + Wᵀ) i j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hno2 i j with h1 | h2
    · exact (hj h1).elim
    · simpa [Matrix.add_apply, Matrix.transpose_apply, h2] using hj
  have hfilter : (∑ j : n, |W i j|) =
      ∑ j ∈ Finset.univ.filter (fun j : n ↦ W i j ≠ 0), |W i j| := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
  rw [hfilter]
  have hle : (∑ j ∈ Finset.univ.filter (fun j : n ↦ W i j ≠ 0), |W i j|) ≤
      ((Finset.univ.filter fun j : n ↦ W i j ≠ 0).card : ℝ) * M := by
    have hpt : ∀ j ∈ Finset.univ.filter (fun j : n ↦ W i j ≠ 0), |W i j| ≤ M :=
      fun j _ ↦ Finset.le_sup' (fun p : n × n ↦ |W p.1 p.2|) (Finset.mem_univ (i, j))
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun j : n ↦ W i j ≠ 0).card ≤ maxSupportDeg W :=
    ((Finset.card_le_card hsub).trans_eq (rowSupportDeg_def W i).symm).trans
      (rowSupportDeg_le_maxSupportDeg W i)
  exact hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM_nonneg)

private lemma maxSupportDeg_transpose [Fintype n] (W : Matrix n n ℝ) :
    maxSupportDeg Wᵀ = maxSupportDeg W := by
  classical
  rw [maxSupportDeg_def, maxSupportDeg_def]
  congr 1; funext i
  rw [rowSupportDeg_def, rowSupportDeg_def, Matrix.transpose_transpose, add_comm]

/-- Schur-test quadratic bound for $W^T W$ when $W$ has no 2-cycles:
$(W x) \cdot (W x) \le (d_{\max}(W) \max_{i,j} |W_{i,j}|)^2 (x \cdot x)$. -/
theorem mulVec_dotProduct_self_le_maxSupportDeg_sq_of_noTwoCycles [Fintype n]
    {W : Matrix n n ℝ} (hno2 : ∀ i j : n, W i j = 0 ∨ W j i = 0)
    (hne : (Finset.univ : Finset (n × n)).Nonempty) (x : n → ℝ) :
    (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤
      ((maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2|) ^ 2 *
        (x ⬝ᵥ x) := by
  set R : ℝ := (maxSupportDeg W : ℝ) * Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2|
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨p₀, hp₀⟩ := id hne
    have hM : 0 ≤ Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun p : n × n ↦ |W p.1 p.2|) hp₀)
    exact mul_nonneg (Nat.cast_nonneg _) hM
  have hcol : ∀ j : n, (∑ i : n, |W i j|) ≤ R := fun j ↦ by
    have hno2T : ∀ a b : n, Wᵀ a b = 0 ∨ Wᵀ b a = 0 := fun a b ↦ hno2 b a
    have h := row_abs_sum_le_maxSupportDeg_mul hno2T hne j
    have hsup : (Finset.univ.sup' hne fun p : n × n ↦ |Wᵀ p.1 p.2|) ≤
        Finset.univ.sup' hne fun p : n × n ↦ |W p.1 p.2| :=
      Finset.sup'_le hne _ fun p _ ↦
        Finset.le_sup' (fun q : n × n ↦ |W q.1 q.2|) (Finset.mem_univ (p.2, p.1))
    rw [maxSupportDeg_transpose] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg _))
  have hrow_sq : ∀ i : n,
      ((W *ᵥ x) i) ^ 2 ≤ R * ∑ j : n, |W i j| * (x j) ^ 2 := fun i ↦ by
    have habs : |(W *ᵥ x) i| ≤ ∑ j : n, |W i j| * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ abs_mul (W i j) (x j))
    have hsq1 : ((W *ᵥ x) i) ^ 2 ≤ (∑ j : n, |W i j| * |x j|) ^ 2 := by
      rw [← sq_abs ((W *ᵥ x) i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hrewrite : (∑ j : n, |W i j| * |x j|) =
        ∑ j : n, Real.sqrt |W i j| * (Real.sqrt |W i j| * |x j|) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun j ↦ Real.sqrt |W i j|) (fun j ↦ Real.sqrt |W i j| * |x j|)
    have h1 : (∑ j : n, (Real.sqrt |W i j|) ^ 2) = ∑ j : n, |W i j| :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
    have h2 : (∑ j : n, (Real.sqrt |W i j| * |x j|) ^ 2) = ∑ j : n, |W i j| * (x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hrewrite] at hsq1; rw [h1, h2] at hcs
    have hsum_nonneg : 0 ≤ ∑ j : n, |W i j| * (x j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right
      (row_abs_sum_le_maxSupportDeg_mul hno2 hne i) hsum_nonneg))
  calc
    (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = ∑ i : n, ((W *ᵥ x) i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : n, R * ∑ j : n, |W i j| * (x j) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_sq i
    _ = R * ∑ i : n, ∑ j : n, |W i j| * (x j) ^ 2 := by rw [← Finset.mul_sum]
    _ = R * ∑ j : n, (∑ i : n, |W i j|) * (x j) ^ 2 := by
      rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ R * ∑ j : n, R * (x j) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hR_nonneg
      exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
    _ = R ^ 2 * (x ⬝ᵥ x) := by rw [← Finset.mul_sum]; simp [dotProduct, sq]; ring

end SupportDegreeAndSchur

/-! ### Variance inflation factor lower bounds and Ostrowski--Rayleigh bounds -/

section OstrowskiRayleighBounds

variable {n : Type*}

/-- Quadratic form under matrix congruence: $x^T (B^T A B) x = (B x)^T A (B x)$. -/
theorem dotProduct_congruence_mulVec [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Bᵀ * A * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- Precision diagonal lower bound (Variance Inflation Factor inequality): for positive definite
$\Sigma \in \mathbb{R}^{n \times n}$ and $p \in n$, $\Sigma_{p,p} > 0$,
$(\Sigma^{-1})_{p,p} \ge (\Sigma_{p,p})^{-1}$, and $(\Sigma^{-1})_{p,p} > 0$. -/
theorem inv_diag_le_inv_apply_of_posDef [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S.PosDef) (p : n) : 0 < S p p ∧ (S p p)⁻¹ ≤ S⁻¹ p p ∧ 0 < S⁻¹ p p := by
  have hSymm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  have hUnit : IsUnit S := hS.isUnit
  have hdiag_pos : 0 < S p p := hS.diag_pos
  let ep : n → ℝ := Pi.single p 1
  let u : n → ℝ := fun k ↦ S⁻¹ p k
  have hSu : S *ᵥ u = ep := by
    ext k; rw [mulVec_row_inv_apply hSymm hUnit p k]
    simp [ep, Matrix.one_apply, Pi.single_apply, eq_comm]
  let w : n → ℝ := u - (S p p)⁻¹ • ep
  have hw_nonneg : 0 ≤ star w ⬝ᵥ (S *ᵥ w) := hS.posSemidef.dotProduct_mulVec_nonneg w
  have hw_eval : star w ⬝ᵥ (S *ᵥ w) = S⁻¹ p p - (S p p)⁻¹ := by
    have hstar : star w = w := rfl
    have h1 : u ⬝ᵥ ep = S⁻¹ p p := by simp [u, ep]
    have h2 : ep ⬝ᵥ ep = 1 := by simp [ep]
    have h3 : ep ⬝ᵥ (S *ᵥ ep) = S p p := by simp [ep]
    have h4 : u ⬝ᵥ (S *ᵥ ep) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← hSymm.eq, Matrix.vecMul_transpose, hSu, h2]
    rw [hstar]
    calc
      (u - (S p p)⁻¹ • ep) ⬝ᵥ (S *ᵥ (u - (S p p)⁻¹ • ep)) =
          u ⬝ᵥ (S *ᵥ u) - (S p p)⁻¹ * (u ⬝ᵥ (S *ᵥ ep)) -
            (S p p)⁻¹ * (ep ⬝ᵥ (S *ᵥ u)) + ((S p p)⁻¹) ^ 2 * (ep ⬝ᵥ (S *ᵥ ep)) := by
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      _ = S⁻¹ p p - (S p p)⁻¹ := by
        rw [hSu, h1, h2, h3, h4]; have hne : S p p ≠ 0 := hdiag_pos.ne'; field_simp [hne]; ring
  rw [hw_eval] at hw_nonneg
  have hle : (S p p)⁻¹ ≤ S⁻¹ p p := sub_nonneg.mp hw_nonneg
  exact ⟨hdiag_pos, hle, (inv_pos.mpr hdiag_pos).trans_le hle⟩

/-- Variance inflation factor lower bound for correlation matrices: for positive definite
$R \in \mathbb{R}^{n \times n}$ with $R_{i,i} = 1$, $(R^{-1})_{p,p} \ge 1$ for every $p \in n$. -/
theorem one_le_inv_apply_of_posDef_corr [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    (hR : R.PosDef) (hdiag : ∀ i : n, R i i = 1) (p : n) : 1 ≤ R⁻¹ p p := by
  simpa [hdiag p] using (inv_diag_le_inv_apply_of_posDef hR p).2.1

/-- Unconstrained spectrum range of the partial correlation matrix: for any positive definite
covariance matrix $\Sigma \in \mathbb{R}^{n \times n}$, every real eigenvalue $\mu$ of
`partialCorrMatrix S` satisfies $\mu < 0$ and $0 < |\mu| \le |V|$. -/
theorem eigenvalue_partialCorrMatrix_bounds_of_posDef [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (partialCorrMatrix S)) μ) :
    μ < 0 ∧ 0 < |μ| ∧ |μ| ≤ (Fintype.card n : ℝ) := by
  have hSinv : S⁻¹.PosDef := hS.inv
  have hSinvSymm : S⁻¹.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSinv.isHermitian
  set R : Matrix n n ℝ := corrMatrix S⁻¹
  have hRHerm : R.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact corrMatrix_isSymm hSinvSymm
  have hRPosDef : R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hRHerm fun x hx ↦ ?_
    have hDne : corrScaleDiag S⁻¹ *ᵥ x ≠ 0 := by
      intro h0; apply hx; ext i
      have hi := congr_fun h0 i
      rw [corrScaleDiag_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hSinv.diag_pos).ne')
    have hquad : star x ⬝ᵥ (R *ᵥ x) =
        star (corrScaleDiag S⁻¹ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (corrScaleDiag S⁻¹ *ᵥ x)) := by
      change x ⬝ᵥ (R *ᵥ x) = (corrScaleDiag S⁻¹ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (corrScaleDiag S⁻¹ *ᵥ x))
      simpa only [R, corrMatrix_def, corrScaleDiag_transpose] using
        dotProduct_congruence_mulVec S⁻¹ (corrScaleDiag S⁻¹) x
    rw [hquad]; exact hSinv.dotProduct_mulVec_pos hDne
  have hRdiag : ∀ i : n, R i i = 1 := fun i ↦ corrMatrix_diag hSinv.diag_pos
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_hasEigenvalue hμ
  have hRv : R *ᵥ v = (-μ) • v := by
    rw [partialCorrMatrix_eq_neg_corrMatrix_inv, Matrix.neg_mulVec] at hv_eq
    simpa [R] using congrArg Neg.neg hv_eq
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  have hquad : v ⬝ᵥ (R *ᵥ v) = (-μ) * (v ⬝ᵥ v) := by rw [hRv, dotProduct_smul, smul_eq_mul]
  have hnegμ_pos : 0 < -μ := pos_of_mul_pos_left (hquad ▸ hRPosDef.dotProduct_mulVec_pos hv_ne)
    hv_pos.le
  have hμ_neg : μ < 0 := by linarith
  have hray_le : v ⬝ᵥ (R *ᵥ v) ≤ (Fintype.card n : ℝ) * (v ⬝ᵥ v) :=
    isHermitian_rayleigh_le_of_eigenvalues_le hRPosDef.isHermitian
      (fun i ↦ (eigenvalues_mem_Icc_zero_card_of_posSemidef_corr hRPosDef.posSemidef hRdiag i).2) v
  have hnegμ_le : -μ ≤ (Fintype.card n : ℝ) := le_of_mul_le_mul_right (hquad ▸ hray_le) hv_pos
  exact ⟨hμ_neg, by rwa [abs_of_neg hμ_neg], by rwa [abs_of_neg hμ_neg]⟩

/-- Ostrowski--Rayleigh upper bound under congruence: if $y^T A y \le M (y^T y)$ ($M \ge 0$) and
$(B x)^T (B x) \le \theta (x^T x)$, then $x^T (B^T A B) x \le (\theta M) (x^T x)$. -/
theorem rayleigh_congruence_le [Fintype n] {A B : Matrix n n ℝ} {M θ : ℝ} (hM : 0 ≤ M)
    (hA : ∀ y : n → ℝ, y ⬝ᵥ (A *ᵥ y) ≤ M * (y ⬝ᵥ y))
    (hB : ∀ x : n → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ θ * (x ⬝ᵥ x)) (x : n → ℝ) :
    x ⬝ᵥ ((Bᵀ * A * B) *ᵥ x) ≤ (θ * M) * (x ⬝ᵥ x) := by
  rw [dotProduct_congruence_mulVec]
  calc
    (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) ≤ M * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) := hA (B *ᵥ x)
    _ ≤ M * (θ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hB x) hM
    _ = (θ * M) * (x ⬝ᵥ x) := by ring

/-- If $0 \le x^T M x \le B (x^T x)$ for all $x \in \mathbb{R}^n$, then every real eigenvalue
$\mu$ of `Matrix.toLin' M` satisfies $0 \le \mu \le B$ and $|\mu| \le B$. -/
theorem abs_eigenvalue_le_of_rayleigh_bounds [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    {B : ℝ} (hnonneg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x))
    (hle : ∀ x : n → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ B * (x ⬝ᵥ x)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' M) μ) : 0 ≤ μ ∧ μ ≤ B ∧ |μ| ≤ B := by
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_hasEigenvalue hμ
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  have hquad : v ⬝ᵥ (M *ᵥ v) = μ * (v ⬝ᵥ v) := by rw [hv_eq, dotProduct_smul, smul_eq_mul]
  have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg_left (hquad ▸ hnonneg v) hv_pos
  have hμB : μ ≤ B := le_of_mul_le_mul_right (hquad ▸ hle v) hv_pos
  exact ⟨hμ0, hμB, by rwa [abs_of_nonneg hμ0]⟩

private lemma transpose_one_sub_mul_one_sub [Fintype n] [DecidableEq n] (W : Matrix n n ℝ) :
    (1 - W)ᵀ * (1 - W) = 1 - (W + Wᵀ) + Wᵀ * W := by
  rw [Matrix.transpose_sub, Matrix.transpose_one]; noncomm_ring

/-- Quadratic form of $I - W$:
$((I - W) x) \cdot ((I - W) x) = x \cdot x - x \cdot ((W + W^T) x) + (W x) \cdot (W x)$. -/
theorem one_sub_mulVec_dotProduct_self [Fintype n] [DecidableEq n] (W : Matrix n n ℝ)
    (x : n → ℝ) :
    ((1 - W) *ᵥ x) ⬝ᵥ ((1 - W) *ᵥ x) =
      x ⬝ᵥ x - x ⬝ᵥ ((W + Wᵀ) *ᵥ x) + (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
  have h := dotProduct_congruence_mulVec (1 : Matrix n n ℝ) (1 - W) x
  rw [Matrix.mul_one, Matrix.one_mulVec, transpose_one_sub_mul_one_sub] at h
  rw [← h, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_sub]
  have hWTW : x ⬝ᵥ ((Wᵀ * W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
    simpa [Matrix.mul_one] using dotProduct_congruence_mulVec (1 : Matrix n n ℝ) W x
  rw [hWTW]

/-- Repaired spectral bound for $\Sigma^{-1} = (I - W)^T \Omega^{-1} (I - W)$: if
$0 \le y^T \Omega^{-1} y \le M (y^T y)$ ($M \ge 0$), $-x^T (W + W^T) x \le \rho_W (x^T x)$, and
$(W x)^T (W x) \le \sigma_W (x^T x)$, then every real eigenvalue $\mu$ of $\Sigma^{-1}$ satisfies
$|\mu| \le (1 + \rho_W + \sigma_W) M$. -/
theorem abs_eigenvalue_sem_precision_le [Fintype n] [DecidableEq n] {W Ω : Matrix n n ℝ}
    (hW : IsUnit (1 - W)) (hΩ : IsUnit Ω) {M ρW σW : ℝ} (hM : 0 ≤ M)
    (hΩ_nonneg : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (Ω⁻¹ *ᵥ y))
    (hΩ_le : ∀ y : n → ℝ, y ⬝ᵥ (Ω⁻¹ *ᵥ y) ≤ M * (y ⬝ᵥ y))
    (hWW : ∀ x : n → ℝ, -(x ⬝ᵥ ((W + Wᵀ) *ᵥ x)) ≤ ρW * (x ⬝ᵥ x))
    (hWTW : ∀ x : n → ℝ, (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ σW * (x ⬝ᵥ x)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹) μ) :
    |μ| ≤ (1 + ρW + σW) * M := by
  rw [sem_precision_eq hW hΩ] at hμ
  refine (abs_eigenvalue_le_of_rayleigh_bounds ?_ ?_ hμ).2.2
  · intro x; rw [dotProduct_congruence_mulVec]; exact hΩ_nonneg ((1 - W) *ᵥ x)
  · intro x; refine rayleigh_congruence_le hM hΩ_le (fun z ↦ ?_) x
    rw [one_sub_mulVec_dotProduct_self]; linarith [hWW z, hWTW z]

/-- Special case of the $\Sigma^{-1}$ spectral bound when $W^T W = 0$: every real eigenvalue
$\mu$ of $\Sigma^{-1} = (I - W)^T \Omega^{-1} (I - W)$ satisfies $|\mu| \le (1 + \rho_W) M$. -/
theorem abs_eigenvalue_sem_precision_le_of_transpose_mul_eq_zero [Fintype n] [DecidableEq n]
    {W Ω : Matrix n n ℝ} (hW : IsUnit (1 - W)) (hΩ : IsUnit Ω) (hWTW : Wᵀ * W = 0) {M ρW : ℝ}
    (hM : 0 ≤ M) (hΩ_nonneg : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (Ω⁻¹ *ᵥ y))
    (hΩ_le : ∀ y : n → ℝ, y ⬝ᵥ (Ω⁻¹ *ᵥ y) ≤ M * (y ⬝ᵥ y))
    (hWW : ∀ x : n → ℝ, -(x ⬝ᵥ ((W + Wᵀ) *ᵥ x)) ≤ ρW * (x ⬝ᵥ x)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹) μ) :
    |μ| ≤ (1 + ρW) * M := by
  have h0 : ∀ x : n → ℝ, (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ 0 * (x ⬝ᵥ x) := fun x ↦ by
    have h := dotProduct_congruence_mulVec (1 : Matrix n n ℝ) W x
    rw [Matrix.mul_one, Matrix.one_mulVec, hWTW, Matrix.zero_mulVec, dotProduct_zero] at h
    linarith
  simpa using abs_eigenvalue_sem_precision_le hW hΩ hM hΩ_nonneg hΩ_le hWW h0 hμ

private lemma sem_precision_rayleigh_le_of_isDAG {m : ℕ} {W Ω : Matrix (Fin m) (Fin m) ℝ}
    (hn : 0 < m) (hW : IsDAGWeightMatrix W) (hΩ : Ω.PosDef)
    (hpos : ∀ i : Fin m, 0 < Ω.rowDomMargin i) (y : Fin m → ℝ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    let M_W : ℝ := Finset.univ.sup' hne2 fun p : Fin m × Fin m ↦ |W p.1 p.2|
    y ⬝ᵥ ((implicitObsCov W Ω)⁻¹ *ᵥ y) ≤
      ((1 + (maxSupportDeg W : ℝ) * M_W + ((maxSupportDeg W : ℝ) * M_W) ^ 2) *
        (Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹)) * (y ⬝ᵥ y) := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  have hM_nonneg : 0 ≤ Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹ :=
    (inv_pos.mpr (hpos ⟨0, hn⟩)).le.trans
      (Finset.le_sup' (fun i ↦ (Ω.rowDomMargin i)⁻¹) (Finset.mem_univ ⟨0, hn⟩))
  rw [implicitObsCov_def, sem_precision_eq hW.isUnit_one_sub hΩ.isUnit]
  refine rayleigh_congruence_le hM_nonneg
    (posDef_inv_rayleigh_le_sup_inv_rowDomMargin hΩ hpos hne) (fun z ↦ ?_) y
  rw [one_sub_mulVec_dotProduct_self]
  have h1 := neg_add_transpose_rayleigh_le_maxSupportDeg_mul_of_noTwoCycles hW.noTwoCycles hne2 z
  have h2 := mulVec_dotProduct_self_le_maxSupportDeg_sq_of_noTwoCycles hW.noTwoCycles hne2 z
  linarith

/-- Closed-form repaired spectral bound for the SEM precision matrix $\Sigma^{-1}$ of a DAG
model with strictly row diagonally dominant positive definite $\Omega$: every real eigenvalue $\mu$
of `(implicitObsCov W Ω)⁻¹` satisfies
$|\mu| \le (1 + d_{\max}(W) M_W + (d_{\max}(W) M_W)^2) \max_i \Delta_i(\Omega)^{-1}$. -/
theorem abs_eigenvalue_sem_precision_le_of_isDAG {m : ℕ} {W Ω : Matrix (Fin m) (Fin m) ℝ}
    (hn : 0 < m) (hW : IsDAGWeightMatrix W) (hΩ : Ω.PosDef)
    (hpos : ∀ i : Fin m, 0 < Ω.rowDomMargin i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (implicitObsCov W Ω)⁻¹) μ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    let M_W : ℝ := Finset.univ.sup' hne2 fun p : Fin m × Fin m ↦ |W p.1 p.2|
    |μ| ≤ (1 + (maxSupportDeg W : ℝ) * M_W + ((maxSupportDeg W : ℝ) * M_W) ^ 2) *
      (Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹) := by
  dsimp only
  have hS_posDef : (implicitObsCov W Ω).PosDef := implicitObsCov_posDef hW hΩ
  exact (abs_eigenvalue_le_of_rayleigh_bounds
    hS_posDef.inv.posSemidef.dotProduct_mulVec_nonneg
    (sem_precision_rayleigh_le_of_isDAG hn hW hΩ hpos) hμ).2.2

/-- Repaired diagonal bound for $\Sigma = (I - W)^{-1} \Omega ((I - W)^{-1})^T$: if
$\forall y,\ y^T \Omega y \le M (y^T y)$, then
$\Sigma_{i,i} \le M \sum_j ((I - W)^{-1})_{i,j}^2$. -/
theorem sem_cov_diag_le_two_mul_sup_diag_mul_row_sq [Fintype n] [DecidableEq n]
    {W Ω : Matrix n n ℝ} {M : ℝ} (hΩ : ∀ y : n → ℝ, y ⬝ᵥ (Ω *ᵥ y) ≤ M * (y ⬝ᵥ y)) (i : n) :
    ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ : Matrix n n ℝ) i i ≤ M * ∑ j : n, ((1 - W)⁻¹ i j) ^ 2 := by
  let S : Matrix n n ℝ := (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ
  let ei : n → ℝ := Pi.single i 1
  have hdiag : S i i = ei ⬝ᵥ (S *ᵥ ei) := by simp [ei]
  have hcongr : ei ⬝ᵥ (S *ᵥ ei) = (((1 - W)⁻¹)ᵀ *ᵥ ei) ⬝ᵥ (Ω *ᵥ (((1 - W)⁻¹)ᵀ *ᵥ ei)) := by
    simpa [S] using dotProduct_congruence_mulVec Ω ((1 - W)⁻¹)ᵀ ei
  have hvec : ∀ j : n, (((1 - W)⁻¹)ᵀ *ᵥ ei) j = (1 - W)⁻¹ i j := fun j ↦ by simp [ei]
  have hnorm : (((1 - W)⁻¹)ᵀ *ᵥ ei) ⬝ᵥ (((1 - W)⁻¹)ᵀ *ᵥ ei) =
      ∑ j : n, ((1 - W)⁻¹ i j) ^ 2 := by simp [dotProduct, hvec, sq]
  change S i i ≤ M * ∑ j : n, ((1 - W)⁻¹ i j) ^ 2
  rw [hdiag, hcongr, ← hnorm]; exact hΩ (((1 - W)⁻¹)ᵀ *ᵥ ei)

private lemma abs_eigenvalue_partialCorrMatrix_le_of_diag_bound [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} {θ M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ i : n, 0 < S⁻¹ i i ∧ (S⁻¹ i i)⁻¹ ≤ θ)
    (hSinv_nonneg : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (S⁻¹ *ᵥ y))
    (hSinv_le : ∀ y : n → ℝ, y ⬝ᵥ (S⁻¹ *ᵥ y) ≤ M * (y ⬝ᵥ y)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (partialCorrMatrix S)) μ) :
    |μ| ≤ θ * M := by
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_hasEigenvalue hμ
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  have hD_le : ∀ x : n → ℝ,
      ((corrScaleDiag S⁻¹) *ᵥ x) ⬝ᵥ ((corrScaleDiag S⁻¹) *ᵥ x) ≤ θ * (x ⬝ᵥ x) := fun x ↦ by
    simp only [corrScaleDiag_def, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hinv_pos, hi_le⟩ := hdiag i
    have h1 : (Real.sqrt (S⁻¹ i i))⁻¹ * (Real.sqrt (S⁻¹ i i))⁻¹ = (S⁻¹ i i)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hinv_pos.le]
    have hsq : ((Real.sqrt (S⁻¹ i i))⁻¹ * x i) * ((Real.sqrt (S⁻¹ i i))⁻¹ * x i) =
        (S⁻¹ i i)⁻¹ * (x i * x i) := by linear_combination (x i * x i) * h1
    rw [hsq]; exact mul_le_mul_of_nonneg_right hi_le (mul_self_nonneg (x i))
  have hT : corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹ =
      (corrScaleDiag S⁻¹)ᵀ * S⁻¹ * corrScaleDiag S⁻¹ := by rw [corrScaleDiag_transpose]
  have hcongr_le : ∀ x : n → ℝ,
      x ⬝ᵥ ((corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹) *ᵥ x) ≤ (θ * M) * (x ⬝ᵥ x) :=
    fun x ↦ hT ▸ rayleigh_congruence_le hM hSinv_le hD_le x
  have hcongr_nonneg : ∀ x : n → ℝ,
      0 ≤ x ⬝ᵥ ((corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹) *ᵥ x) := fun x ↦ by
    rw [hT, dotProduct_congruence_mulVec]; exact hSinv_nonneg ((corrScaleDiag S⁻¹) *ᵥ x)
  have hquad : v ⬝ᵥ ((corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹) *ᵥ v) = -μ * (v ⬝ᵥ v) := by
    have hneg : (corrScaleDiag S⁻¹ * S⁻¹ * corrScaleDiag S⁻¹) *ᵥ v = (-μ) • v := by
      rw [partialCorrMatrix_def, Matrix.neg_mulVec] at hv_eq; simpa using congrArg Neg.neg hv_eq
    rw [hneg, dotProduct_smul, smul_eq_mul]
  have h0 : 0 ≤ -μ := nonneg_of_mul_nonneg_left (hquad ▸ hcongr_nonneg v) hv_pos
  have hle : -μ ≤ θ * M := le_of_mul_le_mul_right (hquad ▸ hcongr_le v) hv_pos
  rwa [← abs_neg, abs_of_nonneg h0]

/-- Repaired spectral bound for $\tilde{R}$ in terms of $\max_i \Sigma_{i,i}$: for positive
definite $\Sigma \in \mathbb{R}^{n \times n}$, if $\forall y,\ y^T \Sigma^{-1} y \le M (y^T y)$
($M \ge 0$), then every real eigenvalue $\mu$ of `partialCorrMatrix S` satisfies
$|\mu| \le (\max_i \Sigma_{i,i})\, M$. -/
theorem abs_eigenvalue_partialCorrMatrix_le_sup_diag_mul [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {M : ℝ} (hM : 0 ≤ M)
    (hSinv_le : ∀ y : n → ℝ, y ⬝ᵥ (S⁻¹ *ᵥ y) ≤ M * (y ⬝ᵥ y))
    (hne : (Finset.univ : Finset n).Nonempty) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (partialCorrMatrix S)) μ) :
    |μ| ≤ (Finset.univ.sup' hne fun i ↦ S i i) * M := by
  refine abs_eigenvalue_partialCorrMatrix_le_of_diag_bound hM (fun i ↦ ?_)
    hS.inv.posSemidef.dotProduct_mulVec_nonneg hSinv_le hμ
  obtain ⟨hdiag_pos, hinv_le, hinv_pos⟩ := inv_diag_le_inv_apply_of_posDef hS i
  have hi_inv : (S⁻¹ i i)⁻¹ ≤ S i i := by
    simpa using (inv_le_inv₀ hinv_pos (inv_pos.mpr hdiag_pos)).mpr hinv_le
  exact ⟨hinv_pos, hi_inv.trans (Finset.le_sup' (fun k ↦ S k k) (Finset.mem_univ i))⟩

/-- Direct precision diagonal lower bound for loop-free $W$: if $W_{i,i} = 0$ and
$y^T \Omega^{-1} y \ge c^{-1} (y^T y)$ ($c > 0$), then $(\Sigma^{-1})_{i,i} \ge c^{-1} > 0$ and
$((\Sigma^{-1})_{i,i})^{-1} \le c$. -/
theorem inv_sem_precision_diag_le_of_loopFree [Fintype n] [DecidableEq n] {W Ω : Matrix n n ℝ}
    (hW : IsUnit (1 - W)) (hΩ : IsUnit Ω) {c : ℝ} (hc : 0 < c)
    (hΩinv_lb : ∀ y : n → ℝ, c⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Ω⁻¹ *ᵥ y)) {i : n} (hloop : W i i = 0) :
    0 < (((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹ : Matrix n n ℝ) i i ∧
      ((((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹ : Matrix n n ℝ) i i)⁻¹ ≤ c := by
  rw [sem_precision_eq hW hΩ]
  let P : Matrix n n ℝ := (1 - W)ᵀ * Ω⁻¹ * (1 - W)
  let ei : n → ℝ := Pi.single i 1
  have hdiag : P i i = ((1 - W) *ᵥ ei) ⬝ᵥ (Ω⁻¹ *ᵥ ((1 - W) *ᵥ ei)) := by
    rw [← dotProduct_congruence_mulVec]; simp [P, ei]
  have hcoord : ((1 - W) *ᵥ ei) i = 1 := by simp [ei, hloop]
  have hnorm : 1 ≤ ((1 - W) *ᵥ ei) ⬝ᵥ ((1 - W) *ᵥ ei) := by
    have h1 : (((1 - W) *ᵥ ei) i) ^ 2 ≤ ∑ j : n, (((1 - W) *ᵥ ei) j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hcoord, one_pow] at h1; simpa [dotProduct, sq] using h1
  have hlb : c⁻¹ ≤ P i i := by
    rw [hdiag]
    calc
      c⁻¹ = c⁻¹ * 1 := (mul_one _).symm
      _ ≤ c⁻¹ * (((1 - W) *ᵥ ei) ⬝ᵥ ((1 - W) *ᵥ ei)) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hc.le)
      _ ≤ ((1 - W) *ᵥ ei) ⬝ᵥ (Ω⁻¹ *ᵥ ((1 - W) *ᵥ ei)) := hΩinv_lb ((1 - W) *ᵥ ei)
  have hpos : 0 < P i i := (inv_pos.mpr hc).trans_le hlb
  refine ⟨hpos, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hlb hc.le
  rw [mul_inv_cancel₀ hc.ne', mul_comm] at hmul
  exact (inv_le_iff_one_le_mul₀' hpos).mpr hmul

/-- Repaired spectral bound for $\tilde{R}$ via the loop-free precision diagonal bound: if
$W_{i,i} = 0$ for all $i$, $y^T \Omega^{-1} y \ge c^{-1} (y^T y)$ ($c > 0$), and
$0 \le y^T \Sigma^{-1} y \le M (y^T y)$ ($M \ge 0$), then every real eigenvalue $\mu$ of
`partialCorrMatrix S` satisfies $|\mu| \le c M$. -/
theorem abs_eigenvalue_partialCorrMatrix_le_two_mul_sup_diag_mul [Fintype n] [DecidableEq n]
    {W Ω : Matrix n n ℝ} (hW : IsUnit (1 - W)) (hΩ : IsUnit Ω) (hloop : ∀ i : n, W i i = 0)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hΩinv_lb : ∀ y : n → ℝ, c⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Ω⁻¹ *ᵥ y))
    (hSinv_nonneg : ∀ y : n → ℝ, 0 ≤ y ⬝ᵥ (((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹ *ᵥ y))
    (hSinv_le : ∀ y : n → ℝ, y ⬝ᵥ (((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ)⁻¹ *ᵥ y) ≤ M * (y ⬝ᵥ y))
    {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' (partialCorrMatrix ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ))) μ) :
    |μ| ≤ c * M :=
  abs_eigenvalue_partialCorrMatrix_le_of_diag_bound hM
    (fun i ↦ inv_sem_precision_diag_le_of_loopFree hW hΩ hc hΩinv_lb (hloop i))
    hSinv_nonneg hSinv_le hμ

/-- Closed-form repaired spectral bound for the partial correlation matrix $\tilde{R}(\Sigma)$ of
a DAG structural equation model with strictly row diagonally dominant positive definite $\Omega$:
every real eigenvalue $\mu$ of `partialCorrMatrix (implicitObsCov W Ω)` satisfies
$|\mu| \le (2 \max_i |\Omega_{i,i}|) (1 + d_{\max}(W) M_W + (d_{\max}(W) M_W)^2)
\max_i \Delta_i(\Omega)^{-1}$. -/
theorem abs_eigenvalue_partialCorrMatrix_sem_le_of_isDAG {m : ℕ}
    {W Ω : Matrix (Fin m) (Fin m) ℝ} (hn : 0 < m) (hW : IsDAGWeightMatrix W) (hΩ : Ω.PosDef)
    (hpos : ∀ i : Fin m, 0 < Ω.rowDomMargin i) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (partialCorrMatrix (implicitObsCov W Ω))) μ) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    let M_W : ℝ := Finset.univ.sup' hne2 fun p : Fin m × Fin m ↦ |W p.1 p.2|
    |μ| ≤ (2 * Finset.univ.sup' hne fun i ↦ |Ω i i|) *
      ((1 + (maxSupportDeg W : ℝ) * M_W + ((maxSupportDeg W : ℝ) * M_W) ^ 2) *
        (Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹)) := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  set M_W : ℝ := Finset.univ.sup' hne2 fun p : Fin m × Fin m ↦ |W p.1 p.2|
  have hdom : Ω.IsRowDiagDominant :=
    Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun i ↦ (hpos i).le
  have hc : 0 < 2 * Finset.univ.sup' hne fun i ↦ |Ω i i| := by
    have hdiag : 0 < |Ω ⟨0, hn⟩ ⟨0, hn⟩| := abs_pos.mpr (hΩ.diag_pos (i := ⟨0, hn⟩)).ne'
    have hsup : 0 < Finset.univ.sup' hne fun i ↦ |Ω i i| :=
      hdiag.trans_le (Finset.le_sup' (fun i ↦ |Ω i i|) (Finset.mem_univ ⟨0, hn⟩))
    positivity
  have hM_W_nonneg : 0 ≤ M_W :=
    (abs_nonneg _).trans (Finset.le_sup' (fun p : Fin m × Fin m ↦ |W p.1 p.2|)
      (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩)))
  have hsup_inv_nonneg : 0 ≤ Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹ :=
    (inv_pos.mpr (hpos ⟨0, hn⟩)).le.trans
      (Finset.le_sup' (fun i ↦ (Ω.rowDomMargin i)⁻¹) (Finset.mem_univ ⟨0, hn⟩))
  have hM_nonneg : 0 ≤ (1 + (maxSupportDeg W : ℝ) * M_W + ((maxSupportDeg W : ℝ) * M_W) ^ 2) *
      (Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹) := by positivity
  have hS_posDef : (implicitObsCov W Ω).PosDef := implicitObsCov_posDef hW hΩ
  rw [implicitObsCov_def] at hμ
  exact abs_eigenvalue_partialCorrMatrix_le_two_mul_sup_diag_mul hW.isUnit_one_sub hΩ.isUnit
    hW.diag_eq_zero hc hM_nonneg (posDef_inv_rayleigh_ge_inv_two_mul_sup_diag hΩ hdom hne)
    (fun y ↦ by
      have h : 0 ≤ y ⬝ᵥ ((implicitObsCov W Ω)⁻¹ *ᵥ y) :=
        hS_posDef.inv.posSemidef.dotProduct_mulVec_nonneg y
      rwa [implicitObsCov_def] at h)
    (fun y ↦ by
      have h := sem_precision_rayleigh_le_of_isDAG hn hW hΩ hpos y
      dsimp only at h
      rwa [implicitObsCov_def] at h)
    hμ

end OstrowskiRayleighBounds

/-! ### Counterexamples to the uncorrected DAG spectral bounds -/

section Counterexamples

private lemma offDiagRowSum_fin2_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.offDiagRowSum 0 = |A 0 1| := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖A 0 j‖) (Finset.mem_univ 0)
  rw [Fin.sum_univ_two, ← Matrix.offDiagRowSum_def] at h
  simp only [Real.norm_eq_abs] at h; linarith

private lemma offDiagRowSum_fin2_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.offDiagRowSum 1 = |A 1 0| := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 2 ↦ ‖A 1 j‖) (Finset.mem_univ 1)
  rw [Fin.sum_univ_two, ← Matrix.offDiagRowSum_def] at h
  simp only [Real.norm_eq_abs] at h; linarith

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1

/-- Counterexample to the uncorrected $W^T W = 0$ reduction and resulting precision spectral bound:
on $n = \mathrm{Fin}\ 2$, $W = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$ and
$\Omega = \begin{pmatrix} 2 & 1/10 \\ 1/10 & 2 \end{pmatrix}$ satisfy `IsDAGWeightMatrix W`,
$\Omega \in \mathcal{C}_B$, $W^2 = 0$, $d_{\max}(W) = 1$, $\max_{i,j} W_{i,j} = 2$, and
$\Delta_i(\Omega) = 19/10$, yet $W^T W \neq 0$, $((I - W)^T (I - W))_{0,0} = 5 > 3$,
$(\Sigma^{-1})_{0,0} = 1040 / 399 > 30 / 19$, and $\Sigma^{-1}$ has a real eigenvalue $\mu$ with
$30 / 19 < |\mu|$. -/
theorem lemma5_coro4_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, (1 : ℝ) / 10], ![(1 : ℝ) / 10, 2]]
    let Ωinv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(200 : ℝ) / 399, -(10 : ℝ) / 399], ![-(10 : ℝ) / 399, (200 : ℝ) / 399]]
    IsDAGWeightMatrix W ∧ Ω ∈ bidirectedPDCone 2 ∧
      W * W = 0 ∧ Wᵀ * W ≠ 0 ∧ Ω.IsSymm ∧ Ω 0 1 ≠ 0 ∧
      (∀ i : Fin 2, Ω.rowDomMargin i = 19 / 10) ∧ Ω * Ωinv = 1 ∧
      ((1 - W)ᵀ * (1 - W) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 5 ∧
      (30 : ℝ) / 19 < ((1 - W)ᵀ * Ωinv * (1 - W) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
      ∃ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (implicitObsCov W Ω)⁻¹) μ ∧
        (30 : ℝ) / 19 < |μ| := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
  set Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, (1 : ℝ) / 10], ![(1 : ℝ) / 10, 2]]
  set Ωinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(200 : ℝ) / 399, -(10 : ℝ) / 399], ![-(10 : ℝ) / 399, (200 : ℝ) / 399]]
  have hW_dag : IsDAGWeightMatrix W := by
    refine IsStrictlyLowerTriangular.isDAGWeightMatrix ?_
    rw [isStrictlyLowerTriangular_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [W]
  have hWW : W * W = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hWTW : Wᵀ * W ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0; revert h00
    simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hSymm : Ω.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hHerm : Ω.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
  have hoff : Ω 0 1 ≠ 0 := by change ((1 : ℝ) / 10) ≠ 0; norm_num
  have hmargin : ∀ i : Fin 2, Ω.rowDomMargin i = 19 / 10 := by
    refine forall_fin2 ?_ ?_
    · rw [Matrix.rowDomMargin_def, offDiagRowSum_fin2_zero, Real.norm_eq_abs]
      change |(2 : ℝ)| - |(1 : ℝ) / 10| = 19 / 10; norm_num
    · rw [Matrix.rowDomMargin_def, offDiagRowSum_fin2_one, Real.norm_eq_abs]
      change |(2 : ℝ)| - |(1 : ℝ) / 10| = 19 / 10; norm_num
  have hΩ_sdd : Ω.IsStrictlyRowDiagDominant :=
    Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
      rw [hmargin i]; norm_num
  have hΩ_pd : Ω.PosDef :=
    hHerm.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by fin_cases i <;> simp [Ω]) hΩ_sdd
  have hΩ_cone : Ω ∈ bidirectedPDCone 2 :=
    mem_bidirectedPDCone_iff.mpr
      ⟨hΩ_pd, 0, 1, by decide,
        by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm 1) 0, hoff⟩
  have hΩinv : Ω * Ωinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ω, Ωinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h1W : ((1 - W)ᵀ * (1 - W) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 5 := by
    simp [W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hSinv00 : ((1 - W)ᵀ * Ωinv * (1 - W) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1040 / 399 := by
    simp [W, Ωinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hP_eq : (implicitObsCov W Ω)⁻¹ = (1 - W)ᵀ * Ωinv * (1 - W) := by
    rw [implicitObsCov_def, sem_precision_eq hW_dag.isUnit_one_sub hΩ_pd.isUnit,
      Matrix.inv_eq_right_inv hΩinv]
  have hP_herm : (implicitObsCov W Ω)⁻¹.IsHermitian :=
    (implicitObsCov_posDef hW_dag hΩ_pd).inv.isHermitian
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [e0] at h
  obtain ⟨μ, hμ, hray⟩ := exists_hasEigenvalue_ge_rayleigh hP_herm he0_ne
  have he0_norm : e0 ⬝ᵥ e0 = 1 := by simp [e0]
  have he0_quad : e0 ⬝ᵥ ((implicitObsCov W Ω)⁻¹ *ᵥ e0) = 1040 / 399 := by
    rw [hP_eq]; simpa [e0] using hSinv00
  rw [he0_norm, he0_quad, mul_one] at hray
  refine ⟨hW_dag, hΩ_cone, hWW, hWTW, hSymm, hoff, hmargin, hΩinv, h1W, by rw [hSinv00]; norm_num,
    μ, hμ, (by linarith : (30 : ℝ) / 19 < μ).trans_le (le_abs_self μ)⟩

/-- Counterexample to the uncorrected diagonal covariance bound $\Sigma_{i,i} \le 2\max_k
|\Omega_{k,k}|$: on $n = \mathrm{Fin}\ 2$, $W = \begin{pmatrix} 0 & 0 \\ 2 & 0 \end{pmatrix}$ and
$\Omega = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ satisfy `HasUnitMarginDiagDom Ω` and
$\max_k |\Omega_{k,k}| = 2$, yet $\Sigma_{1,1} = 14 > 4 = 2 \max_k |\Omega_{k,k}|$. -/
theorem lemma8_thm2_step_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ
    HasUnitMarginDiagDom Ω ∧ (∀ k : Fin 2, |Ω k k| = 2) ∧
      S 0 0 = 2 ∧ S 1 1 = 14 ∧ 2 * (2 : ℝ) < S 1 1 := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
  set Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hunit : HasUnitMarginDiagDom Ω := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, forall_fin2 ?_ ?_⟩
    · rw [offDiagRowSum_fin2_zero]; change (2 : ℝ) = 1 + |(1 : ℝ)|; norm_num
    · rw [offDiagRowSum_fin2_one]; change (2 : ℝ) = 1 + |(1 : ℝ)|; norm_num
  have hdiag : ∀ k : Fin 2, |Ω k k| = 2 := by
    intro k; fin_cases k <;> (change |(2 : ℝ)| = 2; norm_num)
  have hinv : (1 - W)⁻¹ = 1 + W := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hS00 : ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 2 := by
    rw [hinv]; simp [W, Ω, Matrix.mul_apply, Fin.sum_univ_two]
  have hS11 : ((1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 14 := by
    rw [hinv]; simp [W, Ω, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hunit, hdiag, hS00, hS11, ?_⟩
  rw [hS11]; norm_num

/-! #### Direct counterexample to the literal partial-correlation spectral bound on `Fin 50` -/

private def idx25 : Fin 50 := ⟨25, by decide⟩
private def idx26 : Fin 50 := ⟨26, by decide⟩
private noncomputable def ceU : Fin 50 → ℝ := Pi.single idx25 1 + Pi.single idx26 1
private noncomputable def ceW : Matrix (Fin 50) (Fin 50) ℝ :=
  Matrix.of fun i j ↦ if 25 ≤ i.val ∧ j.val < 25 then (1 : ℝ) / 5 else 0
private noncomputable def ceΩ : Matrix (Fin 50) (Fin 50) ℝ :=
  1 + ((1 : ℝ) / 100) • Matrix.vecMulVec ceU ceU
private noncomputable def ceΩinv : Matrix (Fin 50) (Fin 50) ℝ :=
  1 - ((1 : ℝ) / 102) • Matrix.vecMulVec ceU ceU

private lemma fin50_card_lt25 :
    (Finset.univ.filter fun i : Fin 50 ↦ i.val < 25).card = 25 := by decide
private lemma fin50_card_ge25 :
    (Finset.univ.filter fun i : Fin 50 ↦ 25 ≤ i.val).card = 25 := by decide
private lemma ceU_dotProduct (z : Fin 50 → ℝ) : ceU ⬝ᵥ z = z idx25 + z idx26 := by
  simp [ceU, add_dotProduct]
private lemma ceU_apply (i : Fin 50) :
    ceU i = (if i = idx25 then 1 else 0) + (if i = idx26 then 1 else 0) := by
  simp [ceU, Pi.single_apply]

private lemma ceΩ_mul_ceΩinv : ceΩ * ceΩinv = 1 := by
  have hUU : Matrix.vecMulVec ceU ceU * Matrix.vecMulVec ceU ceU =
      (2 : ℝ) • Matrix.vecMulVec ceU ceU := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : (∑ k : Fin 50, ceU i * ceU k * (ceU k * ceU j)) =
        (ceU ⬝ᵥ ceU) * (ceU i * ceU j) := by
      simp only [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ceU ⬝ᵥ ceU = 2 := by
      rw [ceU_dotProduct, ceU_apply, ceU_apply]; simp [idx25, idx26]; norm_num
    rw [hsum, h2]
  simp only [ceΩ, ceΩinv, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    hUU, smul_smul]
  ext i j; simp; ring

private lemma ceΩinv_quadForm (z : Fin 50 → ℝ) :
    z ⬝ᵥ (ceΩinv *ᵥ z) = z ⬝ᵥ z - (1 : ℝ) / 102 * (z idx25 + z idx26) ^ 2 := by
  have hmv : Matrix.vecMulVec ceU ceU *ᵥ z = (ceU ⬝ᵥ z) • ceU := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ceΩinv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmv, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm z ceU,
    ceU_dotProduct]; ring

private lemma ceW_isDAG : IsDAGWeightMatrix ceW := by
  refine IsStrictlyLowerTriangular.isDAGWeightMatrix ?_
  rw [isStrictlyLowerTriangular_def]; intro i j hij
  have hle : i.val ≤ j.val := hij
  simp only [ceW, Matrix.of_apply]; split_ifs <;> first | omega | rfl

private lemma ceW_maxSupportDeg : maxSupportDeg ceW = 25 := by
  classical
  have hrow : ∀ i : Fin 50, rowSupportDeg ceW i = 25 := by
    intro i; rw [rowSupportDeg_def]
    by_cases hi : i.val < 25
    · have hfilt : (Finset.univ.filter fun j : Fin 50 ↦ (ceW + ceWᵀ) i j ≠ 0) =
          (Finset.univ.filter fun j : Fin 50 ↦ 25 ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.add_apply,
          Matrix.transpose_apply, ceW, Matrix.of_apply]
        by_cases hj : 25 ≤ j.val <;>
          simp [show ¬ (25 ≤ i.val ∧ j.val < 25) by omega, hi, hj]
      rw [hfilt, fin50_card_ge25]
    · have hfilt : (Finset.univ.filter fun j : Fin 50 ↦ (ceW + ceWᵀ) i j ≠ 0) =
          (Finset.univ.filter fun j : Fin 50 ↦ j.val < 25) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.add_apply,
          Matrix.transpose_apply, ceW, Matrix.of_apply]
        by_cases hj : j.val < 25 <;>
          simp [show ¬ (25 ≤ j.val ∧ i.val < 25) by omega, show 25 ≤ i.val by omega, hj]
      rw [hfilt, fin50_card_lt25]
  rw [maxSupportDeg_def]
  exact le_antisymm (Finset.sup_le fun i _ ↦ (hrow i).le)
    ((hrow 0).symm.trans_le (Finset.le_sup (Finset.mem_univ 0)))

private lemma ceW_sup_abs :
    Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 50 × Fin 50)).Nonempty)
      (fun p : Fin 50 × Fin 50 ↦ |ceW p.1 p.2|) = (1 : ℝ) / 5 := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
  · simp only [ceW, Matrix.of_apply]; split_ifs <;> norm_num
  · have hval : |ceW idx25 0| = (1 : ℝ) / 5 := by simp [ceW, idx25]
    exact hval ▸ Finset.le_sup' (fun p : Fin 50 × Fin 50 ↦ |ceW p.1 p.2|)
      (Finset.mem_univ (idx25, (0 : Fin 50)))

private lemma ceΩ_hasUnitMarginDiagDom : HasUnitMarginDiagDom ceΩ := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j; simp [ceΩ, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
  · rw [Matrix.offDiagRowSum_def]
    by_cases hi25 : i = idx25
    · subst hi25
      have hsum : (∑ j ∈ Finset.univ.erase idx25, ‖ceΩ idx25 j‖) = (1 : ℝ) / 100 := by
        rw [Finset.sum_eq_single idx26]
        · simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]
        · intro j hj hne26
          have hne25 : j ≠ idx25 := (Finset.mem_erase.mp hj).1
          simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, hne25, hne25.symm, hne26]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)).elim
      rw [hsum]; simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]
    · by_cases hi26 : i = idx26
      · subst hi26
        have hsum : (∑ j ∈ Finset.univ.erase idx26, ‖ceΩ idx26 j‖) = (1 : ℝ) / 100 := by
          rw [Finset.sum_eq_single idx25]
          · simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]
          · intro j hj hne25
            have hne26 : j ≠ idx26 := (Finset.mem_erase.mp hj).1
            simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, hne25, hne26, hne26.symm]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)).elim
        rw [hsum]; simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]
      · have hsum : (∑ j ∈ Finset.univ.erase i, ‖ceΩ i j‖) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, hi25, hi26, hne]
        rw [hsum]; simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, hi25, hi26]

private lemma ceΩ_sup_abs_diag :
    Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 50)).Nonempty)
      (fun i : Fin 50 ↦ |ceΩ i i|) = (101 : ℝ) / 100 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · simp only [ceΩ, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, ceU_apply]
    by_cases h1 : i = idx25
    · subst h1; simp [idx25, idx26]; norm_num
    · by_cases h2 : i = idx26
      · subst h2; simp [idx25, idx26]; norm_num
      · simp [h1, h2]; norm_num
  · have hval : |ceΩ idx25 idx25| = (101 : ℝ) / 100 := by
      simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]; norm_num
    exact hval ▸ Finset.le_sup' (fun i : Fin 50 ↦ |ceΩ i i|) (Finset.mem_univ idx25)

private lemma ceP_source_diag {j : Fin 50} (hj : j.val < 25) :
    (((1 - ceW)ᵀ * ceΩinv * (1 - ceW)) : Matrix (Fin 50) (Fin 50) ℝ) j j = (2548 : ℝ) / 1275 := by
  let ej : Fin 50 → ℝ := Pi.single j 1
  have hdiag : (((1 - ceW)ᵀ * ceΩinv * (1 - ceW)) : Matrix (Fin 50) (Fin 50) ℝ) j j =
      ((1 - ceW) *ᵥ ej) ⬝ᵥ (ceΩinv *ᵥ ((1 - ceW) *ᵥ ej)) := by
    rw [← dotProduct_congruence_mulVec]; simp [ej]
  rw [hdiag, ceΩinv_quadForm]
  let u : Fin 50 → ℝ := (1 - ceW) *ᵥ ej
  have hu : ∀ k : Fin 50, u k =
      (if k = j then (1 : ℝ) else 0) + (if 25 ≤ k.val then -(1 : ℝ) / 5 else 0) := fun k ↦ by
    have hmul : u k = ej k - ceW k j := by
      dsimp only [u]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      simp [ej, Matrix.mulVec_single]
    rw [hmul]
    simp only [ej, Pi.single_apply, ceW, Matrix.of_apply]
    by_cases hkj : k = j
    · subst hkj; have hnot : ¬ (25 ≤ k.val) := by omega
      simp [hnot]
    · by_cases hk25 : 25 ≤ k.val
      · simp [hkj, hk25, hj]; ring
      · simp [hkj, hk25]
  have h25ne : idx25 ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [idx25] at this; omega
  have h26ne : idx26 ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [idx26] at this; omega
  have hu25 : u idx25 = -(1 : ℝ) / 5 := by
    rw [hu idx25]; simp only [h25ne, ↓reduceIte, zero_add]; simp [idx25]
  have hu26 : u idx26 = -(1 : ℝ) / 5 := by
    rw [hu idx26]; simp only [h26ne, ↓reduceIte, zero_add]; simp [idx26]
  have hunorm : u ⬝ᵥ u = 2 := by
    have hsq : ∀ k : Fin 50, u k * u k =
        (if k = j then (1 : ℝ) else 0) + (if 25 ≤ k.val then (1 : ℝ) / 25 else 0) := fun k ↦ by
      rw [hu k]
      by_cases hkj : k = j
      · subst hkj
        have hnot : ¬ (25 ≤ k.val) := by omega
        simp [hnot]
      · by_cases hk25 : 25 ≤ k.val
        · simp [hkj, hk25]; norm_num
        · simp [hkj, hk25]
    change (∑ k : Fin 50, u k * u k) = 2
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, fin50_card_ge25]
    norm_num
  change u ⬝ᵥ u - (1 : ℝ) / 102 * (u idx25 + u idx26) ^ 2 = (2548 : ℝ) / 1275
  rw [hunorm, hu25, hu26]; norm_num

/-- Direct counterexample to the literal partial-correlation spectral bound: on `Fin 50`,
there exist a nonnegative DAG edge-weight matrix $W$ and a unit-margin diagonally dominant
covariance matrix $\Omega \in \mathcal{C}_B$ (so $\Omega \succ 0$ and $\Delta_i(\Omega) = 1$ for
all $i$) such that `partialCorrMatrix (implicitObsCov W Ω)` has a real eigenvalue $\mu$ strictly
exceeding the uncorrected bound
$(2 \max_i |\Omega_{i,i}|)(d_{\max}(W) \max_{i,j} |W_{i,j}| + 1) \max_i \Delta_i(\Omega)^{-1}$. -/
theorem thm_spectrum_par_corr_counterexample :
    ∃ W Ω : Matrix (Fin 50) (Fin 50) ℝ,
      IsDAGWeightMatrix W ∧ (∀ i j : Fin 50, 0 ≤ W i j) ∧
      Ω ∈ bidirectedPDCone 50 ∧ HasUnitMarginDiagDom Ω ∧ Ω.PosDef ∧
      ∃ μ : ℝ,
        Module.End.HasEigenvalue (Matrix.toLin' (partialCorrMatrix (implicitObsCov W Ω))) μ ∧
        let hne : (Finset.univ : Finset (Fin 50)).Nonempty := Finset.univ_nonempty
        let hne2 : (Finset.univ : Finset (Fin 50 × Fin 50)).Nonempty := Finset.univ_nonempty
        (2 * Finset.univ.sup' hne fun i ↦ |Ω i i|) *
          ((maxSupportDeg W : ℝ) *
            (Finset.univ.sup' hne2 fun p : Fin 50 × Fin 50 ↦ |W p.1 p.2|) + 1) *
          (Finset.univ.sup' hne fun i ↦ (Ω.rowDomMargin i)⁻¹) < |μ| := by
  have hW_nn : ∀ i j : Fin 50, 0 ≤ ceW i j := fun i j ↦ by
    simp only [ceW, Matrix.of_apply]; split_ifs <;> norm_num
  have hΩ_pd : ceΩ.PosDef := ceΩ_hasUnitMarginDiagDom.posDef
  refine ⟨ceW, ceΩ, ceW_isDAG, hW_nn, ?_, ceΩ_hasUnitMarginDiagDom, hΩ_pd, ?_⟩
  · refine mem_bidirectedPDCone_iff.mpr ⟨hΩ_pd, idx25, idx26, by decide, ?_, ?_⟩
    · simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]
    · simp [ceΩ, Matrix.vecMulVec_apply, ceU_apply, idx25, idx26]
  · set P : Matrix (Fin 50) (Fin 50) ℝ := (implicitObsCov ceW ceΩ)⁻¹
    have hP_eq : P = (1 - ceW)ᵀ * ceΩinv * (1 - ceW) := by
      simp only [P, implicitObsCov_def]
      rw [sem_precision_eq ceW_isDAG.isUnit_one_sub hΩ_pd.isUnit,
        Matrix.inv_eq_right_inv ceΩ_mul_ceΩinv]
    have hP_symm : P.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (implicitObsCov_posDef ceW_isDAG hΩ_pd).inv.isHermitian
    set A : Matrix (Fin 50) (Fin 50) ℝ := corrMatrix P
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact corrMatrix_isSymm hP_symm
    let v : Fin 50 → ℝ := fun j ↦ if j.val < 25 then 1 else 0
    have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [v] at h
    have hv_norm : v ⬝ᵥ v = 25 := by
      have hterm : ∀ j : Fin 50, v j * v j = if j.val < 25 then (1 : ℝ) else 0 := fun j ↦ by
        by_cases hj : j.val < 25 <;> simp [v, hj]
      change (∑ j : Fin 50, v j * v j) = 25
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        fin50_card_lt25]
      norm_num
    let w : Fin 50 → ℝ := (1 - ceW) *ᵥ v
    have hw : ∀ i : Fin 50, w i = if i.val < 25 then (1 : ℝ) else -5 := fun i ↦ by
      have hwi : w i = v i - ∑ j : Fin 50, ceW i j * v j := by
        simp only [w, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
      rw [hwi]
      by_cases hi : i.val < 25
      · have hzero : (∑ j : Fin 50, ceW i j * v j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hnot : ¬ (25 ≤ i.val ∧ j.val < 25) := by omega
            simp [ceW, hnot]
        rw [hzero]; simp [v, hi]
      · have hge25 : 25 ≤ i.val := by omega
        have hterm : ∀ j : Fin 50, ceW i j * v j = if j.val < 25 then (1 : ℝ) / 5 else 0 :=
          fun j ↦ by by_cases hj : j.val < 25 <;> simp [ceW, v, hge25, hj]
        have hsum : (∑ j : Fin 50, ceW i j * v j) = 5 := by
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            fin50_card_lt25]
          norm_num
        rw [hsum]; simp [v, hi]
    have hPv : v ⬝ᵥ (P *ᵥ v) = (33100 : ℝ) / 51 := by
      rw [hP_eq, dotProduct_congruence_mulVec]
      change w ⬝ᵥ (ceΩinv *ᵥ w) = (33100 : ℝ) / 51
      rw [ceΩinv_quadForm]
      have hw25 : w idx25 = -5 := by simp [hw, idx25]
      have hw26 : w idx26 = -5 := by simp [hw, idx26]
      have hwnorm : w ⬝ᵥ w = 650 := by
        have hsq : ∀ k : Fin 50, w k * w k =
            (if k.val < 25 then (1 : ℝ) else 0) + (if 25 ≤ k.val then (25 : ℝ) else 0) := fun k ↦ by
          rw [hw k]
          by_cases hk : k.val < 25
          · have hnot : ¬ (25 ≤ k.val) := by omega
            simp [hk, hnot]
          · have hge : 25 ≤ k.val := by omega
            simp [hk, hge]; norm_num
        change (∑ k : Fin 50, w k * w k) = 650
        simp_rw [hsq]
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, fin50_card_lt25, fin50_card_ge25]
        norm_num
      rw [hwnorm, hw25, hw26]; norm_num
    have hDv : corrScaleDiag P *ᵥ v = (Real.sqrt ((2548 : ℝ) / 1275))⁻¹ • v := by
      ext j
      rw [corrScaleDiag_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j.val < 25
      · have hPjj : P j j = (2548 : ℝ) / 1275 := by rw [hP_eq]; exact ceP_source_diag hj
        rw [hPjj]
      · simp [v, hj]
    have hAv : v ⬝ᵥ (A *ᵥ v) = 25 * ((33100 : ℝ) / 2548) := by
      have hcongr : v ⬝ᵥ (A *ᵥ v) = (corrScaleDiag P *ᵥ v) ⬝ᵥ (P *ᵥ (corrScaleDiag P *ᵥ v)) := by
        simpa only [A, corrMatrix_def, corrScaleDiag_transpose] using
          dotProduct_congruence_mulVec P (corrScaleDiag P) v
      rw [hcongr, hDv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, hPv, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    obtain ⟨lam, hlam, hray⟩ := exists_hasEigenvalue_ge_rayleigh hA_herm hv_ne
    rw [hAv, hv_norm] at hray
    have hlam_ge : (33100 : ℝ) / 2548 ≤ lam := by linarith
    have hneg_eig : Module.End.HasEigenvalue
        (Matrix.toLin' (partialCorrMatrix (implicitObsCov ceW ceΩ))) (-lam) := by
      obtain ⟨x, hx_ne, hx_eq⟩ := exists_eigenvector_of_hasEigenvalue hlam
      refine hasEigenvalue_of_mulVec_eq_smul hx_ne ?_
      rw [partialCorrMatrix_eq_neg_corrMatrix_inv, Matrix.neg_mulVec]
      change -(A *ᵥ x) = (-lam) • x
      rw [hx_eq, neg_smul]
    refine ⟨-lam, hneg_eig, ?_⟩
    dsimp only
    have hsup_margin :
        Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 50)).Nonempty)
          (fun i : Fin 50 ↦ (ceΩ.rowDomMargin i)⁻¹) = 1 := by
      simp [ceΩ_hasUnitMarginDiagDom.rowDomMargin_eq_one]
    rw [ceΩ_sup_abs_diag, ceW_maxSupportDeg, ceW_sup_abs, hsup_margin]
    have habs : (33100 : ℝ) / 2548 ≤ |-lam| := by
      rw [abs_neg]; exact hlam_ge.trans (le_abs_self lam)
    linarith

end Counterexamples

end Papers.arxiv_2503_09194
