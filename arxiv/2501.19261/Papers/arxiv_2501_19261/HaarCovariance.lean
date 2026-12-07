module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2501_19261.PauliTwirl

import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Bipartite Entanglement–Magic Haar Covariance and Non-Independence

Formalizes the 2-copy Lubkin–Page bipartite entanglement mean, all 11 $S_6$ conjugacy-class
partial sums from Appendix E, the repaired 6-copy expectation Eq. (1754),
Proposition 1 proving $\mathrm{Cov}(E_{\mathrm{lin}}, M_{\mathrm{lin}}) = 0$,
and the 2-qubit statistical non-independence theorem.

## Main declarations

- `Papers.arxiv_2501_19261.haarIntegral_linearEntanglementEntropy_qubit`:
  2-copy Lubkin–Page bipartite entanglement mean on $n_A + n_B$ qubits.
- `Papers.arxiv_2501_19261.bipartiteCovOp`, `Papers.arxiv_2501_19261.pauliCovSumA`,
  `Papers.arxiv_2501_19261.pauliCovSumB`, `Papers.arxiv_2501_19261.s6_pauliCov_classSum_111111`
  through `Papers.arxiv_2501_19261.s6_pauliCov_classSum_6`,
  `Papers.arxiv_2501_19261.sum_s6_pauliCov_eq`:
  all 11 Appendix E $S_6$ conjugacy-class partial sums and total $S_6$ sum.
- `Papers.arxiv_2501_19261.haarIntegral_partialTraceRight_sq_trace_mul_trace_pauliQ`,
  `Papers.arxiv_2501_19261.haarIntegral_linearEntanglementEntropy_mul_linearStabilizerEntropy`,
  `haarCovariance_linearEntanglementEntropy_linearStabilizerEntropy_eq_zero`:
  repaired 6-copy expectation Eq. (1754) and Proposition 1 ($\mathrm{Cov}(E_{\mathrm{lin}},
  M_{\mathrm{lin}}) = 0$).
- `Papers.arxiv_2501_19261.entangledMagicWitness`,
  `not_indepFun_linearEntanglementEntropy_linearStabilizerEntropy_two_qubits`:
  2-qubit witness and statistical non-independence theorem.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 3, Eq. (15) and Proposition 1 (lines 348–360);
  - Appendix E (lines 1630–1760).

## Formalization Notes

- Appendix E (line 1754): the intermediate denominator for
  $\mathbb{E}[\mathrm{Tr}(\psi_A^2)\,\mathrm{Tr}(Q \psi^{\otimes 4})]$ prints $d_A^4 d_B^3$
  instead of $d_A d_B$; the final covariance result $\mathrm{Cov}(E_{\mathrm{lin}},
  M_{\mathrm{lin}}) = 0$ is unaffected and exact.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Shared Tensor-Trace Helpers and the 2-Copy Lubkin–Page Mean -/

private lemma reindex_mul {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℂ) : (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm
private lemma trace_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (M : Matrix m m ℂ) : (M.reindex e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i ↦ M i i)
private lemma isPureStateMatrix_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) : IsPureStateMatrix (ρ.reindex e e) :=
  ⟨by ext i j; simpa using hρ.1.apply (e.symm i) (e.symm j),
   by rw [← reindex_mul, hρ.2.1], by rw [trace_reindex, hρ.2.2]⟩
private lemma cyStep {m : Type*} [Fintype m] (A B : Matrix m m ℂ) (x z : m) :
    ∑ y : m, A y x * B z y = (B * A) z x := by
  simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma cy1_mul {m : Type*} [Fintype m] (A : Matrix m m ℂ) (c : ℂ) :
    ∑ x : m, A x x * c = A.trace * c := by rw [← Finset.sum_mul]; rfl
private lemma cy2 {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    ∑ x : m, ∑ y : m, A y x * B x y = (B * A).trace := by simp_rw [cyStep]; rfl
private lemma cy2_mul {m : Type*} [Fintype m] (A B : Matrix m m ℂ) (c : ℂ) :
    ∑ x : m, ∑ y : m, A y x * (B x y * c) = (B * A).trace * c := by
  simp_rw [← mul_assoc, ← Finset.sum_mul, cy2]
private lemma cy3 {m : Type*} [Fintype m] (A B C : Matrix m m ℂ) :
    ∑ x : m, ∑ y : m, A y x * ∑ z : m, B z y * C x z = (C * (B * A)).trace := by
  simp_rw [cyStep]; simp only [Matrix.mul_assoc]; rfl
private lemma cy3_mul {m : Type*} [Fintype m] (A B C : Matrix m m ℂ) (c : ℂ) :
    ∑ x : m, ∑ y : m, A y x * ∑ z : m, B z y * (C x z * c) = (C * (B * A)).trace * c := by
  (iterate 2 simp_rw [← mul_assoc, ← Finset.sum_mul, cyStep]); simp only [Matrix.mul_assoc]; rfl
private lemma cy4_mul {m : Type*} [Fintype m] (A B C D : Matrix m m ℂ) (c : ℂ) :
    ∑ x : m, ∑ y : m, A y x * ∑ z : m, B z y * ∑ w : m, C w z * (D x w * c) =
      (D * (C * (B * A))).trace * c := by
  (iterate 3 simp_rw [← mul_assoc, ← Finset.sum_mul, cyStep]); simp only [Matrix.mul_assoc]; rfl
private lemma cy5_mul {m : Type*} [Fintype m] (A B C D E : Matrix m m ℂ) (c : ℂ) :
    ∑ x : m, ∑ y : m, A y x * ∑ z : m, B z y * ∑ w : m, C w z * ∑ u : m, D u w * (E x u * c) =
      (E * (D * (C * (B * A)))).trace * c := by
  (iterate 4 simp_rw [← mul_assoc, ← Finset.sum_mul, cyStep]); simp only [Matrix.mul_assoc]; rfl
private lemma cy6 {m : Type*} [Fintype m] (A B C D E F : Matrix m m ℂ) :
    ∑ x : m, ∑ y : m, ∑ z : m, ∑ w : m, ∑ u : m, ∑ s : m,
      A y x * (B z y * (C w z * (D u w * (E s u * F x s)))) =
      (F * (E * (D * (C * (B * A))))).trace := by
  simp_rw [← Finset.mul_sum, cyStep]; simp only [Matrix.mul_assoc]; rfl
private lemma trace_bipartiteTensor_pauli_one_mul {nA nB : ℕ} (α : PauliLabel nA)
    (M : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    (bipartiteTensor (pauliString α) (1 : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) * M).trace =
      (pauliString α * (M.reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB)).partialTraceRight).trace := by
  have hre : (bipartiteTensor (pauliString α) (1 : Matrix _ _ ℂ)).reindex
      (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB) = pauliString α ⊗ₖ 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩; rw [Matrix.reindex_apply, Matrix.submatrix_apply, bipartiteTensor_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  rw [← trace_reindex (qubitSplitEquiv nA nB), reindex_mul, hre,
    ← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_kronecker_one_mul]
private lemma trace_piKronecker_mul_kroneckerPower {m : Type*} [Fintype m]
    {k : ℕ} (A : Fin k → Matrix m m ℂ) (M : Matrix m m ℂ) :
    (Matrix.piKronecker A * M.kroneckerPower (Fin k)).trace = ∏ i : Fin k, (A i * M).trace := by
  classical
  rw [← piKronecker_const_eq_kroneckerPower, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
private lemma trace_permOp_piKronecker_bipartiteTensor {nA nB k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Fin k → Matrix (QubitIdx nA) (QubitIdx nA) ℂ)
    (B : Fin k → Matrix (QubitIdx nB) (QubitIdx nB) ℂ) :
    (permOp (QubitIdx (nA + nB)) π *
      Matrix.piKronecker (fun i ↦ bipartiteTensor (A i) (B i))).trace =
      (permOp (QubitIdx nA) π * Matrix.piKronecker A).trace *
        (permOp (QubitIdx nB) π * Matrix.piKronecker B).trace := by
  rw [← trace_permOp_mul_piKronecker_prod, trace_permOp_mul_piKronecker,
    trace_permOp_mul_piKronecker]
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) (qubitSplitEquiv nA nB)) _ _
    fun _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      simp [bipartiteTensor_apply, Matrix.kroneckerMap_apply]
private lemma trace_permOp_piKronecker_qubitTensorProd {n k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Fin k → Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (permOp (QubitIdx n) π * Matrix.piKronecker (fun i ↦ qubitTensorProd (A i))).trace =
      ∏ j : Fin n, (permOp (Fin 2) π * Matrix.piKronecker (fun i ↦ A i j)).trace := by
  simp_rw [trace_permOp_mul_piKronecker, qubitTensorProd_apply]
  rw [Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Fin 2) _ (fun w : Fin n → Fin k → Fin 2 ↦
      ∏ j : Fin n, ∏ i : Fin k, A i j (w j (π i)) (w j i)) fun _ ↦ by rw [Finset.prod_comm]; rfl]
  exact (Fintype.prod_sum fun (j : Fin n) (u : Fin k → Fin 2) ↦
    ∏ i : Fin k, A i j (u (π i)) (u i)).symm
private lemma trace_permOp_fin2_kroneckerPower {m : Type*} [Fintype m] [DecidableEq m]
    (π : Equiv.Perm (Fin 2)) (A : Matrix m m ℂ) :
    (permOp m π * A.kroneckerPower (Fin 2)).trace =
      if π = 1 then A.trace ^ 2 else (A * A).trace := by
  rw [← piKronecker_const_eq_kroneckerPower]
  by_cases h1 : π = 1
  · subst h1; simp [Matrix.trace_piKronecker]
  · have hswap : π = Equiv.swap 0 1 :=
      (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) π |>.resolve_left h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, hswap, trace_permOp_mul_piKronecker]
    let e : (Fin 2 → m) ≃ m × m := ⟨fun v ↦ (v 0, v 1), fun p i ↦ if i = 0 then p.1 else p.2,
      fun v ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e _ (fun p : m × m ↦ A p.2 p.1 * A p.1 p.2)
        fun v ↦ by simp [e, Fin.prod_univ_two], Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ cyStep A A x x
private lemma continuous_partialTraceRight_split {nA nB : ℕ}
    (ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦
      ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB)).partialTraceRight) :=
  continuous_matrix fun _ _ ↦ by
    simp only [Matrix.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact continuous_finsetSum _ fun _ _ ↦ (Matrix.continuous_unitaryGroup_conj ρ).matrix_elem _ _
private lemma continuous_linearEntanglementEntropy_split {nA nB : ℕ}
    (ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦
      linearEntanglementEntropy ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB))) := by
  simp only [linearEntanglementEntropy_def, Matrix.purity_def, Matrix.trace, Matrix.diag_apply]
  exact continuous_const.sub (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
    ((continuous_partialTraceRight_split ρ).mul
      (continuous_partialTraceRight_split ρ)).matrix_elem i i))
/-- Exact 2-copy Haar average of subsystem purity on bipartite qubits:
$\mathbb{E}_U[\mathrm{Tr}((\mathrm{Tr}_B((U \rho U^\dagger)_{\mathrm{split}}))^2)] =
\frac{2^{n_A} + 2^{n_B}}{2^{n_A + n_B} + 1}$. -/
theorem haarIntegral_partialTraceRight_sq_trace (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      (((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
      ((2 : ℂ) ^ nA + (2 : ℂ) ^ nB) / ((2 : ℂ) ^ (nA + nB) + 1) := by
  let P : Matrix (Fin 2 → QubitIdx (nA + nB)) (Fin 2 → QubitIdx (nA + nB)) ℂ :=
    ((2 : ℂ) ^ nA)⁻¹ • ∑ α : PauliLabel nA, Matrix.piKronecker fun _ : Fin 2 ↦
      bipartiteTensor (pauliString α) (1 : Matrix (QubitIdx nB) (QubitIdx nB) ℂ)
  have h2ne : (2 : ℂ) ^ nA ≠ 0 := pow_ne_zero nA (by norm_num)
  have heq : (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦ (((unitaryConj U ρ).reindex
      (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace) =
      fun U ↦ (P * (unitaryConj U ρ).kroneckerPower (Fin 2)).trace := funext fun U ↦ by
    simp only [P, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
      Matrix.trace_sum, trace_piKronecker_mul_kroneckerPower, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, trace_bipartiteTensor_pauli_one_mul]
    simp_rw [sq, sum_trace_pauliString_mul_mul]; rw [inv_mul_cancel_left₀ h2ne]
  have hpi (π : Equiv.Perm (Fin 2)) : (P * permOp (QubitIdx (nA + nB)) π).trace =
      if π = 1 then (2 : ℂ) ^ nA * ((2 : ℂ) ^ nB) ^ 2 else ((2 : ℂ) ^ nA) ^ 2 * (2 : ℂ) ^ nB := by
    simp only [P, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_comm _ (permOp _ π), trace_permOp_piKronecker_bipartiteTensor,
      piKronecker_const_eq_kroneckerPower, trace_permOp_fin2_kroneckerPower]
    by_cases h1 : π = 1
    · subst h1; simp only [ite_true, pauliString_trace, Matrix.trace_one, card_qubitIdx,
        Nat.cast_pow, Nat.cast_ofNat, mul_one, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
        ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ]; field_simp [h2ne]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1, pauliString_mul_self, mul_one,
        Matrix.trace_one, card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_const,
        Finset.card_univ, card_pauliLabel, nsmul_eq_mul]
      rw [show (4 : ℂ) ^ nA = ((2 : ℂ) ^ nA) ^ 2 by
        rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]; field_simp [h2ne]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [heq, haarIntegral_trace_mul_kroneckerPower_pureState 2 P hρ, card_qubitIdx, Nat.cast_pow,
    Nat.cast_ofNat, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
    one_mul, Nat.cast_zero, add_zero, Nat.cast_one,
    show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair hne, hpi, hpi, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), pow_add]
  have hd0 : (2 : ℂ) ^ nA * (2 : ℂ) ^ nB ≠ 0 := mul_ne_zero h2ne (pow_ne_zero _ (by norm_num))
  have hd1 : (2 : ℂ) ^ nA * (2 : ℂ) ^ nB + 1 ≠ 0 := by
    rw [← pow_add]; exact_mod_cast Nat.succ_ne_zero (2 ^ (nA + nB))
  field_simp [hd0, hd1]; ring
/-- Exact 2-copy Lubkin–Page Haar expectation of bipartite linear entanglement entropy:
$\mathbb{E}_U[E_{\mathrm{lin}}((U \rho U^\dagger)_{\mathrm{split}})] =
1 - \frac{2^{n_A} + 2^{n_B}}{2^{n_A + n_B} + 1}$. -/
theorem haarIntegral_linearEntanglementEntropy_qubit (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      linearEntanglementEntropy ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
      1 - ((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) / ((2 : ℝ) ^ (nA + nB) + 1) := by
  let μ := TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)
  let A : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ → Matrix (QubitIdx nA) (QubitIdx nA) ℂ :=
    fun U ↦ ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
      (qubitSplitEquiv nA nB)).partialTraceRight
  have hintC : Integrable (fun U ↦ (A U ^ 2).trace) μ :=
    TauCeti.integrable_continuousMap _ ⟨_, continuous_finsetSum _ fun i _ ↦
      ((continuous_partialTraceRight_split ρ).pow 2).matrix_elem i i⟩
  have hintR : Integrable (fun U ↦ (A U).purity) μ :=
    (Complex.reCLM.integrable_comp hintC).congr (Filter.Eventually.of_forall fun U ↦ by simp [sq])
  simp_rw [linearEntanglementEntropy_def]; change (∫ U, (1 - (A U).purity) ∂μ) = _
  rw [MeasureTheory.integral_sub (integrable_const _) hintR, MeasureTheory.integral_const,
    smul_eq_mul, Measure.real_def, Matrix.haarProb_unitaryGroup_univ, ENNReal.toReal_one, one_mul,
    show (∫ U, (A U).purity ∂μ) = Complex.reCLM (∫ U, (A U ^ 2).trace ∂μ) by
      rw [← Complex.reCLM.integral_comp_comm hintC]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by simp [sq]),
    show (∫ U, (A U ^ 2).trace ∂μ) = _ from haarIntegral_partialTraceRight_sq_trace nA nB hρ,
    show (((2 : ℂ) ^ nA + (2 : ℂ) ^ nB) / ((2 : ℂ) ^ (nA + nB) + 1)) =
      ((((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) / ((2 : ℝ) ^ (nA + nB) + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.reCLM_apply, Complex.ofReal_re]

/-! ### Part 2: 6-Copy $S_6$ Expansion and 15-Subset Orbit Formula (Appendix E) -/

/-- The 6-copy operator $O_{\mathrm{cov}}$ whose trace against $M^{\otimes 6}$ equals
$\mathrm{Tr}((\mathrm{Tr}_B M_{\mathrm{split}})^2)\,\mathrm{Tr}(Q M^{\otimes 4})$. -/
@[nolint defsWithUnderscore]
noncomputable def bipartiteCovOp (nA nB : ℕ) :
    Matrix (Fin 6 → QubitIdx (nA + nB)) (Fin 6 → QubitIdx (nA + nB)) ℂ :=
  ((4 : ℂ) ^ (nA + nB) * (2 : ℂ) ^ nA)⁻¹ •
    ∑ α : PauliLabel nA, ∑ α' : PauliLabel nA, ∑ β' : PauliLabel nB, Matrix.piKronecker
      fun i : Fin 6 ↦ bipartiteTensor (if i.1 < 2 then pauliString α else pauliString α')
        (if i.1 < 2 then (1 : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) else pauliString β')
/-- Definitional unfolding of `bipartiteCovOp`. -/
theorem bipartiteCovOp_def (nA nB : ℕ) :
    bipartiteCovOp nA nB = ((4 : ℂ) ^ (nA + nB) * (2 : ℂ) ^ nA)⁻¹ •
      ∑ α : PauliLabel nA, ∑ α' : PauliLabel nA, ∑ β' : PauliLabel nB, Matrix.piKronecker
        fun i : Fin 6 ↦ bipartiteTensor (if i.1 < 2 then pauliString α else pauliString α')
          (if i.1 < 2 then (1 : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) else pauliString β') := by
  rfl
/-- Single-qubit $A$-factor sum $\sum_{a,a'} \mathrm{Tr}(T_\pi (\sigma^a)^{\otimes 2} \otimes
(\sigma^{a'})^{\otimes 4})$ for $\pi \in S_6$. -/
@[nolint defsWithUnderscore]
noncomputable def pauliCovSumA (π : Equiv.Perm (Fin 6)) : ℂ :=
  ∑ a : Fin 4, ∑ a' : Fin 4, (permOp (Fin 2) π * Matrix.piKronecker
    fun i : Fin 6 ↦ if i.1 < 2 then singlePauli a else singlePauli a').trace
/-- Definitional unfolding of `pauliCovSumA`. -/
theorem pauliCovSumA_def (π : Equiv.Perm (Fin 6)) :
    pauliCovSumA π = ∑ a : Fin 4, ∑ a' : Fin 4, (permOp (Fin 2) π * Matrix.piKronecker
      fun i : Fin 6 ↦ if i.1 < 2 then singlePauli a else singlePauli a').trace := by rfl
/-- Single-qubit $B$-factor sum $\sum_{b'} \mathrm{Tr}(T_\pi I_2^{\otimes 2} \otimes
(\sigma^{b'})^{\otimes 4})$ for $\pi \in S_6$. -/
@[nolint defsWithUnderscore]
noncomputable def pauliCovSumB (π : Equiv.Perm (Fin 6)) : ℂ :=
  ∑ b' : Fin 4, (permOp (Fin 2) π * Matrix.piKronecker
    fun i : Fin 6 ↦ if i.1 < 2 then 1 else singlePauli b').trace
/-- Definitional unfolding of `pauliCovSumB`. -/
theorem pauliCovSumB_def (π : Equiv.Perm (Fin 6)) :
    pauliCovSumB π = ∑ b' : Fin 4, (permOp (Fin 2) π * Matrix.piKronecker
      fun i : Fin 6 ↦ if i.1 < 2 then 1 else singlePauli b').trace := by rfl
private lemma trace_bipartiteCovOp_mul_kroneckerPower {nA nB : ℕ}
    (M : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ) :
    (bipartiteCovOp nA nB * M.kroneckerPower (Fin 6)).trace =
      ((M.reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace *
        (pauliQ (nA + nB) * M.kroneckerPower (Fin 4)).trace := by
  rw [bipartiteCovOp_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp only [Finset.sum_mul, Matrix.trace_sum, trace_piKronecker_mul_kroneckerPower]
  have hsplit (α' : PauliLabel nA) (β' : PauliLabel nB) :
      bipartiteTensor (pauliString α') (pauliString β') =
        pauliString ((pauliLabelSplitEquiv nA nB).symm (α', β')) := by
    simpa [Equiv.apply_symm_apply] using
      (pauliString_eq_bipartiteTensor ((pauliLabelSplitEquiv nA nB).symm (α', β'))).symm
  have happly (α α' : PauliLabel nA) (β' : PauliLabel nB) :
      (∏ i : Fin 6, (bipartiteTensor (if i.1 < 2 then pauliString α else pauliString α')
          (if i.1 < 2 then 1 else pauliString β') * M).trace) =
        ((pauliString α * (M.reindex (qubitSplitEquiv nA nB)
            (qubitSplitEquiv nA nB)).partialTraceRight).trace ^ 2) *
          (pauliString ((pauliLabelSplitEquiv nA nB).symm (α', β')) * M).trace ^ 4 := by
    simp [Fin.prod_univ_six, trace_bipartiteTensor_pauli_one_mul, hsplit]; ring
  simp_rw [happly, ← Finset.mul_sum, ← Finset.sum_mul, sq, sum_trace_pauliString_mul_mul]
  rw [(Fintype.sum_prod_type' _).symm.trans (Fintype.sum_equiv (pauliLabelSplitEquiv nA nB).symm _
    (fun γ ↦ (pauliString γ * M).trace ^ 4) fun _ ↦ rfl), trace_pauliQ_mul_kroneckerPower]
  field_simp [pow_ne_zero nA (by norm_num : (2 : ℂ) ≠ 0),
    pow_ne_zero (nA + nB) (by norm_num : (4 : ℂ) ≠ 0)]
/-- Exact $S_6$ expansion (Appendix E Eq. 1658) for the 6-copy Haar expectation:
$\mathbb{E}_U[\mathrm{Tr}((\mathrm{Tr}_B((U \rho U^\dagger)_{\mathrm{split}}))^2)\,
\mathrm{Tr}(Q (U \rho U^\dagger)^{\otimes 4})] =
\frac{1}{d^2 d_A \prod_{i=0}^5 (d + i)} \sum_{\pi \in S_6}
\mathrm{pauliCovSumA}(\pi)^{n_A}\,\mathrm{pauliCovSumB}(\pi)^{n_B}$. -/
theorem haarIntegral_partialTraceRight_sq_trace_mul_trace_pauliQ_eq_sum_perm (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      (((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace *
        (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
      (((4 : ℂ) ^ (nA + nB) * (2 : ℂ) ^ nA) *
        ∏ i ∈ Finset.range 6, ((2 : ℂ) ^ (nA + nB) + i))⁻¹ *
        ∑ π : Equiv.Perm (Fin 6), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB := by
  have heq : (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦ (((unitaryConj U ρ).reindex
      (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace *
      (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace) =
      fun U ↦ (bipartiteCovOp nA nB * (unitaryConj U ρ).kroneckerPower (Fin 6)).trace :=
    funext fun U ↦ (trace_bipartiteCovOp_mul_kroneckerPower _).symm
  rw [heq, haarIntegral_trace_mul_kroneckerPower_pureState 6 (bipartiteCovOp nA nB) hρ,
    card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat]
  have hpi (π : Equiv.Perm (Fin 6)) : (bipartiteCovOp nA nB * permOp (QubitIdx (nA + nB)) π).trace
      = ((4 : ℂ) ^ (nA + nB) * (2 : ℂ) ^ nA)⁻¹ * (pauliCovSumA π ^ nA * pauliCovSumB π ^ nB) := by
    rw [bipartiteCovOp_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp only [Finset.sum_mul, Matrix.trace_sum]
    have ht (α α' : PauliLabel nA) (β' : PauliLabel nB) : (Matrix.piKronecker (fun i : Fin 6 ↦
        bipartiteTensor (if i.1 < 2 then pauliString α else pauliString α')
          (if i.1 < 2 then (1 : Matrix (QubitIdx nB) (QubitIdx nB) ℂ) else pauliString β')) *
        permOp (QubitIdx (nA + nB)) π).trace =
        (∏ j : Fin nA, (permOp (Fin 2) π * Matrix.piKronecker
          fun i : Fin 6 ↦ if i.1 < 2 then singlePauli (α j) else singlePauli (α' j)).trace) *
        (∏ j : Fin nB, (permOp (Fin 2) π * Matrix.piKronecker
          fun i : Fin 6 ↦ if i.1 < 2 then 1 else singlePauli (β' j)).trace) := by
      rw [Matrix.trace_mul_comm, trace_permOp_piKronecker_bipartiteTensor,
        show (fun i : Fin 6 ↦ if i.1 < 2 then pauliString α else pauliString α') = fun i ↦
          qubitTensorProd (fun j ↦ if i.1 < 2 then singlePauli (α j) else singlePauli (α' j))
          from funext fun i ↦ by by_cases hi : i.1 < 2 <;> simp [hi, pauliString_def],
        show (fun i : Fin 6 ↦ if i.1 < 2 then (1 : Matrix _ _ ℂ) else pauliString β') = fun i ↦
          qubitTensorProd (fun j ↦ if i.1 < 2 then 1 else singlePauli (β' j))
          from funext fun i ↦ by by_cases hi : i.1 < 2 <;> simp [hi, pauliString_def],
        trace_permOp_piKronecker_qubitTensorProd, trace_permOp_piKronecker_qubitTensorProd]
    simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul]
    let eA : (Fin nA → Fin 4 × Fin 4) ≃ PauliLabel nA × PauliLabel nA :=
      ⟨fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2), fun p j ↦ (p.1 j, p.2 j),
       fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [show ∑ α : PauliLabel nA, ∑ α' : PauliLabel nA, ∏ j : Fin nA, (permOp (Fin 2) π *
          Matrix.piKronecker fun i : Fin 6 ↦
            if i.1 < 2 then singlePauli (α j) else singlePauli (α' j)).trace =
          pauliCovSumA π ^ nA by
        conv_rhs => rw [pauliCovSumA_def, ← Fintype.sum_prod_type', Fintype.sum_pow]
        rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv eA.symm _ _ fun ⟨_, _⟩ ↦ rfl,
      show ∑ β' : PauliLabel nB, ∏ j : Fin nB, (permOp (Fin 2) π * Matrix.piKronecker
          fun i : Fin 6 ↦ if i.1 < 2 then 1 else singlePauli (β' j)).trace =
          pauliCovSumB π ^ nB by rw [pauliCovSumB_def, Fintype.sum_pow]]
  simp_rw [hpi, ← Finset.mul_sum]; ring
private noncomputable def pauliCovSumASet (π₀ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) : ℂ :=
  ∑ a : Fin 4, ∑ a' : Fin 4, (permOp (Fin 2) π₀ * Matrix.piKronecker
    fun i : Fin 6 ↦ if i ∈ S then singlePauli a else singlePauli a').trace
private noncomputable def pauliCovSumBSet (π₀ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) : ℂ :=
  ∑ b' : Fin 4, (permOp (Fin 2) π₀ * Matrix.piKronecker
    fun i : Fin 6 ↦ if i ∈ S then 1 else singlePauli b').trace
private def pre01 (g : Equiv.Perm (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun i ↦ (g i).1 < 2
private lemma pre01_mem_powersetCard (g : Equiv.Perm (Fin 6)) :
    pre01 g ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)) := by
  rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
  have heq : pre01 g = ({0, 1} : Finset (Fin 6)).map g⁻¹.toEmbedding := by
    ext i; simp only [pre01, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
    refine ⟨fun h ↦ ⟨g i, by have := (g i).2; omega, g.symm_apply_apply i⟩, fun ⟨j, hj, hji⟩ ↦ ?_⟩
    rcases hj with rfl | rfl <;> simp [← hji]
  rw [heq, Finset.card_map]; decide
private lemma card_filter_pre01_eq (S : Finset (Fin 6))
    (hS : S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6))) :
    (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ pre01 g = S).card = 48 := by
  have hconst (S₁ S₂ : Finset (Fin 6)) (h₁ : S₁ ∈ Finset.powersetCard 2 Finset.univ)
      (h₂ : S₂ ∈ Finset.powersetCard 2 Finset.univ) :
      (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ pre01 g = S₁).card =
      (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ pre01 g = S₂).card := by
    have hc₁ := (Finset.mem_powersetCard.mp h₁).2; have hc₂ := (Finset.mem_powersetCard.mp h₂).2
    obtain ⟨e₁⟩ := Fintype.card_eq.mp (show Fintype.card S₁ = Fintype.card S₂ by simp [hc₁, hc₂])
    obtain ⟨e₂⟩ := Fintype.card_eq.mp (show Fintype.card {i : Fin 6 // i ∉ S₁} =
      Fintype.card {i : Fin 6 // i ∉ S₂} by simp [Fintype.card_subtype_compl, hc₁, hc₂])
    let τ : Equiv.Perm (Fin 6) := (Equiv.sumCompl (· ∈ S₁)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
    have hτ (i : Fin 6) : τ i ∈ S₂ ↔ i ∈ S₁ := by
      by_cases hi : i ∈ S₁ <;>
        [simp [τ, Equiv.sumCompl_symm_apply_of_pos hi, (e₁ ⟨i, hi⟩).2, hi];
         simp [τ, Equiv.sumCompl_symm_apply_of_neg hi, (e₂ ⟨i, hi⟩).2, hi]]
    refine Finset.card_bij (fun g _ ↦ g * τ⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff,
        pre01] at hg ⊢
      exact fun i ↦ (hg (τ⁻¹ i)).trans ((hτ (τ⁻¹ i)).symm.trans
        (by change τ (τ.symm i) ∈ S₂ ↔ _; rw [τ.apply_symm_apply]))
    · intro g' hg'; refine ⟨g' * τ, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff, pre01] at hg' ⊢
      exact fun i ↦ (hg' (τ i)).trans (hτ i)
  have hsum : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
      (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ pre01 g = T).card = 720 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := pre01) (fun g _ ↦ pre01_mem_powersetCard g),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
  have hcon : ∑ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
      (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ pre01 g = T).card =
      15 * (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ pre01 g = S).card := by
    rw [Finset.sum_congr rfl (fun T hT ↦ hconst T S hT hS), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; norm_num [Nat.choose]
  omega
private lemma s6Orbit_eq (nA nB : ℕ) (π₀ : Equiv.Perm (Fin 6)) :
    (15 : ℂ) * ∑ π ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) ↦
        σ.partition.parts = π₀.partition.parts), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) ↦
          σ.partition.parts = π₀.partition.parts)).card : ℂ) *
        ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
          pauliCovSumASet π₀ S ^ nA * pauliCovSumBSet π₀ S ^ nB := by
  set C := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 6) ↦ σ.partition.parts = π₀.partition.parts)
  set z := (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ g * π₀ * g⁻¹ = π₀).card
  have hconj (g : Equiv.Perm (Fin 6)) : g * π₀ * g⁻¹ ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
     congrArg Nat.Partition.parts
       (Equiv.Perm.partition_eq_of_isConj.mp (isConj_iff.mpr ⟨g, rfl⟩)).symm⟩
  have hfc (π : Equiv.Perm (Fin 6)) (hπ : π ∈ C) :
      (Finset.univ.filter fun g : Equiv.Perm (Fin 6) ↦ g * π₀ * g⁻¹ = π).card = z := by
    have hcyc : π₀.cycleType = π.cycleType := by
      rw [← Equiv.Perm.filter_parts_partition_eq_cycleType,
        ← Equiv.Perm.filter_parts_partition_eq_cycleType, (Finset.mem_filter.mp hπ).2]
    obtain ⟨h, hh⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hcyc)
    refine Finset.card_bij (fun g _ ↦ h⁻¹ * g) ?_ (fun _ _ _ _ e ↦ mul_left_cancel e) ?_
    · intro g hg; rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, by
        calc (h⁻¹ * g) * π₀ * (h⁻¹ * g)⁻¹ = h⁻¹ * (g * π₀ * g⁻¹) * h := by group
          _ = π₀ := by rw [hg.2, ← hh]; group⟩
    · intro g' hg'; rw [Finset.mem_filter] at hg'
      exact ⟨h * g', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        calc (h * g') * π₀ * (h * g')⁻¹ = h * (g' * π₀ * g'⁻¹) * h⁻¹ := by group
          _ = π := by rw [hg'.2, hh]⟩, by group⟩
  have hz_mul : C.card * z = 720 := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := C)
      (f := fun g ↦ g * π₀ * g⁻¹) (fun g _ ↦ hconj g)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Finset.sum_congr rfl hfc, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.symm.trans (by norm_num [Nat.factorial])
  have hL : (z : ℂ) * ∑ π ∈ C, pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      ∑ g : Equiv.Perm (Fin 6),
        pauliCovSumA (g * π₀ * g⁻¹) ^ nA * pauliCovSumB (g * π₀ * g⁻¹) ^ nB := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := C) (g := fun g ↦ g * π₀ * g⁻¹)
      (fun g _ ↦ hconj g), Finset.mul_sum]
    exact Finset.sum_congr rfl fun π hπ ↦ by
      rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
        Finset.sum_const, nsmul_eq_mul, hfc π hπ]
  have hA (g : Equiv.Perm (Fin 6)) : pauliCovSumA (g * π₀ * g⁻¹) = pauliCovSumASet π₀ (pre01 g) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [trace_permOp_conj_mul_piKronecker]; congr 2; funext i; simp [pre01]
  have hB (g : Equiv.Perm (Fin 6)) : pauliCovSumB (g * π₀ * g⁻¹) = pauliCovSumBSet π₀ (pre01 g) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [trace_permOp_conj_mul_piKronecker]; congr 2; funext i; simp [pre01]
  have hR : ∑ g : Equiv.Perm (Fin 6),
        pauliCovSumA (g * π₀ * g⁻¹) ^ nA * pauliCovSumB (g * π₀ * g⁻¹) ^ nB =
      (48 : ℂ) * ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
        pauliCovSumASet π₀ S ^ nA * pauliCovSumBSet π₀ S ^ nB := by
    simp_rw [hA, hB]; rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)))
      (g := pre01) (fun g _ ↦ pre01_mem_powersetCard g), Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by
      rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2],
        Finset.sum_const, nsmul_eq_mul, card_filter_pre01_eq S hS]; norm_num
  have hz_pos : 0 < z := Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by group⟩⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hz_pos.ne')
  have hcz : (C.card : ℂ) * (z : ℂ) = 720 := by exact_mod_cast hz_mul
  calc (z : ℂ) * ((15 : ℂ) * ∑ π ∈ C, pauliCovSumA π ^ nA * pauliCovSumB π ^ nB)
      = (15 : ℂ) * (48 : ℂ) * ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
          pauliCovSumASet π₀ S ^ nA * pauliCovSumBSet π₀ S ^ nB := by
        rw [← mul_assoc, mul_comm (z : ℂ), mul_assoc, hL, hR]; ring
    _ = (z : ℂ) * ((C.card : ℂ) * ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
          pauliCovSumASet π₀ S ^ nA * pauliCovSumBSet π₀ S ^ nB) := by
        rw [← mul_assoc, mul_comm (z : ℂ) (C.card : ℂ), hcz]; ring
private def pauliPhaseExp6 (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with | 1, 2 | 2, 3 | 3, 1 => 1 | 2, 1 | 3, 2 | 1, 3 => 3 | _, _ => 0
private lemma singlePauli_mul_I (a b : Fin 4) :
    singlePauli a * singlePauli b =
      Complex.I ^ (pauliPhaseExp6 a b : ℕ) • singlePauli (singlePauliMulIdx a b) := by
  rw [singlePauli_mul_eq, singlePauliMulPhase_def]; congr 1
  fin_cases a <;> fin_cases b <;> norm_num [pauliPhaseExp6, pow_succ]
private def pauliListProd : List (Fin 4) → Fin 4 × Fin 4
  | [] => (0, 0)
  | a :: t => let p := pauliListProd t; (pauliPhaseExp6 a p.2 + p.1, singlePauliMulIdx a p.2)
private lemma pauliListProd_spec (l : List (Fin 4)) :
    (l.map singlePauli).prod =
      Complex.I ^ ((pauliListProd l).1 : ℕ) • singlePauli (pauliListProd l).2 := by
  induction l with
  | nil => simp [pauliListProd]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, pauliListProd, ih, Matrix.mul_smul,
      singlePauli_mul_I, smul_smul]; congr 1
    generalize pauliPhaseExp6 a (pauliListProd t).2 = e₁; generalize (pauliListProd t).1 = e₂
    rw [mul_comm]; fin_cases e₁ <;> fin_cases e₂ <;> norm_num [pow_succ]
private def ziMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def iPowInt : Fin 4 → ℤ × ℤ | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | 3 => (0, -1)
private def pauliCycleTraceInt (gs : List (Fin 4)) : ℤ × ℤ :=
  let p := pauliListProd gs; if p.2 = 0 then let z := iPowInt p.1; (2 * z.1, 2 * z.2) else (0, 0)
private def pauliCyclesTraceInt (cs : List (List (Fin 4))) : ℤ × ℤ :=
  cs.foldr (fun c acc ↦ ziMul (pauliCycleTraceInt c) acc) (1, 0)
private lemma pauliCyclesTraceInt_spec (cs : List (List (Fin 4))) :
    ((cs.map fun c ↦ (c.map singlePauli).prod.trace).prod) =
      ((pauliCyclesTraceInt cs).1 : ℂ) + ((pauliCyclesTraceInt cs).2 : ℂ) * Complex.I := by
  have hcy (gs : List (Fin 4)) : (gs.map singlePauli).prod.trace =
      ((pauliCycleTraceInt gs).1 : ℂ) + ((pauliCycleTraceInt gs).2 : ℂ) * Complex.I := by
    rw [pauliListProd_spec, Matrix.trace_smul, singlePauli_trace, smul_eq_mul]
    dsimp only [pauliCycleTraceInt]
    generalize (pauliListProd gs).1 = e₁; generalize (pauliListProd gs).2 = e₂
    by_cases h : e₂ = 0
    · simp only [h, ↓reduceIte]; fin_cases e₁ <;> simp [iPowInt, pow_succ] <;> ring
    · simp [h]
  have hzi (x y : ℤ × ℤ) : ((ziMul x y).1 : ℂ) + ((ziMul x y).2 : ℂ) * Complex.I =
      ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I) * ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I) := by
    simp only [ziMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * Complex.I_sq
  induction cs with
  | nil => simp [pauliCyclesTraceInt]
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, pauliCyclesTraceInt, List.foldr_cons, hzi, hcy]
    dsimp only [pauliCyclesTraceInt] at ih; rw [ih]
private def vec6 {m : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : m) : Fin 6 → m := fun i ↦
  match i.1 with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | _ => x₅
private lemma sum_fin6_eq {m : Type*} [Fintype m] (g : (Fin 6 → m) → ℂ) : ∑ v : Fin 6 → m, g v =
    ∑ x₀ : m, ∑ x₁ : m, ∑ x₂ : m, ∑ x₃ : m, ∑ x₄ : m, ∑ x₅ : m, g (vec6 x₀ x₁ x₂ x₃ x₄ x₅) := by
  let e : (Fin 6 → m) ≃ m × m × m × m × m × m := ⟨fun v ↦ (v 0, v 1, v 2, v 3, v 4, v 5),
    fun x ↦ vec6 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2,
    fun v ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _, _, _, _, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e _ (fun x ↦ g (vec6 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))
    (fun v ↦ congrArg g (funext fun i ↦ by fin_cases i <;> rfl))]; simp_rw [Fintype.sum_prod_type]
private def s6RepParts : Fin 11 → List ℕ
  | 0 => [1, 1, 1, 1, 1, 1] | 1 => [2, 1, 1, 1, 1] | 2 => [3, 1, 1, 1] | 3 => [4, 1, 1]
  | 4 => [2, 2, 1, 1] | 5 => [5, 1] | 6 => [3, 2, 1] | 7 => [2, 2, 2]
  | 8 => [4, 2] | 9 => [3, 3] | 10 => [6]
private def s6RepCycles : Fin 11 → List (List (Fin 6))
  | 0 => [] | 1 => [[0, 1]] | 2 => [[0, 1, 2]] | 3 => [[0, 1, 2, 3]]
  | 4 => [[0, 1], [2, 3]] | 5 => [[0, 1, 2, 3, 4]] | 6 => [[0, 1, 2], [3, 4]]
  | 7 => [[0, 1], [2, 3], [4, 5]] | 8 => [[0, 1, 2, 3], [4, 5]]
  | 9 => [[0, 1, 2], [3, 4, 5]] | 10 => [[0, 1, 2, 3, 4, 5]]
private def s6RepSize : Fin 11 → ℕ
  | 0 => 1 | 1 => 15 | 2 => 40 | 3 => 90 | 4 => 45 | 5 => 144
  | 6 => 120 | 7 => 15 | 8 => 90 | 9 => 40 | 10 => 120
private def s6Reps (t : Fin 11) : Equiv.Perm (Fin 6) := ((s6RepCycles t).map List.formPerm).prod
private lemma pairwise_disjoint_formPerm :
    ∀ L : List (List (Fin 6)), (∀ c ∈ L, c.Nodup ∧ 2 ≤ c.length) → L.flatten.Nodup →
      (L.map List.formPerm).Pairwise Equiv.Perm.Disjoint
  | [], _, _ => .nil
  | c :: cs, hok, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    refine List.pairwise_cons.mpr ⟨fun f hf ↦ ?_,
      pairwise_disjoint_formPerm cs (fun d hd ↦ hok d (by simp [hd])) hnd.2.1⟩
    rcases List.mem_map.mp hf with ⟨d, hd, rfl⟩
    have hc := hok c (by simp); have hd' := hok d (by simp [hd])
    rw [Equiv.Perm.disjoint_iff_disjoint_support,
      List.support_formPerm_of_nodup _ hc.1 (fun x hx ↦ by subst hx; simp at hc),
      List.support_formPerm_of_nodup _ hd'.1 (fun x hx ↦ by subst hx; simp at hd')]
    exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦ hnd.2.2 x (List.mem_toFinset.mp h₁) x
      (List.mem_flatten.mpr ⟨d, hd, List.mem_toFinset.mp h₂⟩) rfl
private lemma s6Reps_partition_parts (t : Fin 11) :
    (s6Reps t).partition.parts = ↑(s6RepParts t) := by
  have hpos : ∀ a ∈ s6RepParts t, 0 < a := by fin_cases t <;> decide
  have hsum : (s6RepParts t).sum = 6 := by fin_cases t <;> rfl
  have hok : ((s6RepCycles t).all fun c ↦ decide c.Nodup && decide (2 ≤ c.length)) = true ∧
      (s6RepCycles t).flatten.Nodup ∧
      (s6RepCycles t).map List.length = (s6RepParts t).filter (2 ≤ ·) := by fin_cases t <;> decide
  have hok' : ∀ c ∈ s6RepCycles t, c.Nodup ∧ 2 ≤ c.length := fun c hc ↦
    let h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hok.1 c hc)
    ⟨decide_eq_true_eq.mp h.1, decide_eq_true_eq.mp h.2⟩
  have hcyc : ∀ f ∈ (s6RepCycles t).map List.formPerm, f.IsCycle := fun f hf ↦ by
    rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
    exact List.isCycle_formPerm (hok' c hc).1 (hok' c hc).2
  have hct : (s6Reps t).cycleType = ↑((s6RepParts t).filter (2 ≤ ·)) := by
    rw [s6Reps, Equiv.Perm.cycleType_eq _ rfl hcyc
        (pairwise_disjoint_formPerm (s6RepCycles t) hok' hok.2.1), List.map_map, ← hok.2.2]
    refine congrArg Multiset.ofList (List.map_congr_left fun c hc ↦ ?_)
    have hnd := hok' c hc; simp only [Function.comp_apply]
    rw [List.support_formPerm_of_nodup _ hnd.1 (fun x hx ↦ by subst hx; simp at hnd),
      List.toFinset_card_of_nodup hnd.1]
  rw [← partitionOfList_parts 6 (s6RepParts t) hpos hsum, partition_parts_eq_iff_cycleType_eq,
    partitionOfList_parts]; exact hct
private def pauliClassCycles (f : Fin 6 → Fin 4) : Fin 11 → List (List (Fin 4))
  | 0 => [[f 0], [f 1], [f 2], [f 3], [f 4], [f 5]]
  | 1 => [[f 1, f 0], [f 2], [f 3], [f 4], [f 5]]
  | 2 => [[f 2, f 1, f 0], [f 3], [f 4], [f 5]] | 3 => [[f 3, f 2, f 1, f 0], [f 4], [f 5]]
  | 4 => [[f 1, f 0], [f 3, f 2], [f 4], [f 5]] | 5 => [[f 4, f 3, f 2, f 1, f 0], [f 5]]
  | 6 => [[f 2, f 1, f 0], [f 4, f 3], [f 5]] | 7 => [[f 1, f 0], [f 3, f 2], [f 5, f 4]]
  | 8 => [[f 3, f 2, f 1, f 0], [f 5, f 4]] | 9 => [[f 2, f 1, f 0], [f 5, f 4, f 3]]
  | 10 => [[f 5, f 4, f 3, f 2, f 1, f 0]]
private def s6Img : Fin 11 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6
  | 0 => (0,1,2,3,4,5) | 1 => (1,0,2,3,4,5) | 2 => (1,2,0,3,4,5) | 3 => (1,2,3,0,4,5)
  | 4 => (1,0,3,2,4,5) | 5 => (1,2,3,4,0,5) | 6 => (1,2,0,4,3,5) | 7 => (1,0,3,2,5,4)
  | 8 => (1,2,3,0,5,4) | 9 => (1,2,0,4,5,3) | 10 => (1,2,3,4,5,0)
private lemma s6Reps_img (t : Fin 11) : s6Reps t 0 = (s6Img t).1 ∧ s6Reps t 1 = (s6Img t).2.1 ∧
    s6Reps t 2 = (s6Img t).2.2.1 ∧ s6Reps t 3 = (s6Img t).2.2.2.1 ∧
    s6Reps t 4 = (s6Img t).2.2.2.2.1 ∧ s6Reps t 5 = (s6Img t).2.2.2.2.2 := by
  fin_cases t <;> decide
private lemma trace_s6Reps_singlePauli (t : Fin 11) (f : Fin 6 → Fin 4) :
    (permOp (Fin 2) (s6Reps t) * Matrix.piKronecker (fun i ↦ singlePauli (f i))).trace =
      ((pauliCyclesTraceInt (pauliClassCycles f t)).1 : ℂ) +
        ((pauliCyclesTraceInt (pauliClassCycles f t)).2 : ℂ) * Complex.I := by
  have hvec (x₀ x₁ x₂ x₃ x₄ x₅ : Fin 2) : vec6 x₀ x₁ x₂ x₃ x₄ x₅ 0 = x₀ ∧
      vec6 x₀ x₁ x₂ x₃ x₄ x₅ 1 = x₁ ∧ vec6 x₀ x₁ x₂ x₃ x₄ x₅ 2 = x₂ ∧
      vec6 x₀ x₁ x₂ x₃ x₄ x₅ 3 = x₃ ∧ vec6 x₀ x₁ x₂ x₃ x₄ x₅ 4 = x₄ ∧
      vec6 x₀ x₁ x₂ x₃ x₄ x₅ 5 = x₅ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← pauliCyclesTraceInt_spec, trace_permOp_mul_piKronecker, sum_fin6_eq]
  simp only [Fin.prod_univ_six, mul_assoc]; have h := s6Reps_img t
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by
    fin_cases t <;> simp
  all_goals
    dsimp only [s6Img] at h
    simp_rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hvec]
    conv_rhs => simp only [pauliClassCycles, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  · simp_rw [← Finset.mul_sum]; rw [cy1_mul, cy1_mul, cy1_mul, cy1_mul, cy1_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy2_mul, cy1_mul, cy1_mul, cy1_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy3_mul, cy1_mul, cy1_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy4_mul, cy1_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy2_mul, cy2_mul, cy1_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy5_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy3_mul, cy2_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [cy2_mul, cy2_mul, cy2]
  · simp_rw [← Finset.mul_sum]; rw [cy4_mul, cy2]
  · simp_rw [← Finset.mul_sum]; rw [cy3_mul, cy3]
  · exact cy6 _ _ _ _ _ _
private def pairs15 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
private lemma pairs15_eq_powersetCard :
    (pairs15.map fun p ↦ ({p.1, p.2} : Finset (Fin 6))).toFinset =
      Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)) ∧
    (pairs15.map fun p ↦ ({p.1, p.2} : Finset (Fin 6))).Nodup := by decide
private def sumFin4 (g : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  ([0, 1, 2, 3] : List (Fin 4)).foldr (fun x acc ↦ let z := g x; (z.1 + acc.1, z.2 + acc.2)) (0, 0)
private lemma sumFin4_spec (g : Fin 4 → ℤ × ℤ) :
    ∑ x : Fin 4, ((g x).1 + (g x).2 * Complex.I : ℂ) =
      ((sumFin4 g).1 : ℂ) + ((sumFin4 g).2 : ℂ) * Complex.I := by
  rw [Fin.sum_univ_four]; simp [sumFin4]; ring
private def pauliCovSumASetInt (t : Fin 11) (p : Fin 6 × Fin 6) : ℤ × ℤ :=
  sumFin4 fun a ↦ sumFin4 fun a' ↦ pauliCyclesTraceInt
    (pauliClassCycles (fun i : Fin 6 ↦ if i = p.1 ∨ i = p.2 then a else a') t)
private def pauliCovSumBSetInt (t : Fin 11) (p : Fin 6 × Fin 6) : ℤ × ℤ :=
  sumFin4 fun b' ↦ pauliCyclesTraceInt
    (pauliClassCycles (fun i : Fin 6 ↦ if i = p.1 ∨ i = p.2 then 0 else b') t)
private lemma pauliCovSumASet_eq_int (t : Fin 11) (p : Fin 6 × Fin 6) :
    pauliCovSumASet (s6Reps t) {p.1, p.2} =
      ((pauliCovSumASetInt t p).1 : ℂ) + ((pauliCovSumASetInt t p).2 : ℂ) * Complex.I := by
  simp only [pauliCovSumASet]
  simp_rw [show ∀ a a' : Fin 4, (fun i : Fin 6 ↦ if i ∈ ({p.1, p.2} : Finset (Fin 6)) then
      singlePauli a else singlePauli a') = fun i ↦ singlePauli (if i = p.1 ∨ i = p.2 then a else a')
    from fun a a' ↦ funext fun i ↦ by by_cases hi : i = p.1 ∨ i = p.2 <;> simp [hi],
    trace_s6Reps_singlePauli, sumFin4_spec]; rfl
private lemma pauliCovSumBSet_eq_int (t : Fin 11) (p : Fin 6 × Fin 6) :
    pauliCovSumBSet (s6Reps t) {p.1, p.2} =
      ((pauliCovSumBSetInt t p).1 : ℂ) + ((pauliCovSumBSetInt t p).2 : ℂ) * Complex.I := by
  simp only [pauliCovSumBSet]
  simp_rw [show ∀ b' : Fin 4, (fun i : Fin 6 ↦ if i ∈ ({p.1, p.2} : Finset (Fin 6)) then
      (1 : Matrix (Fin 2) (Fin 2) ℂ) else singlePauli b') =
      fun i ↦ singlePauli (if i = p.1 ∨ i = p.2 then 0 else b') from
    fun b' ↦ funext fun i ↦ by by_cases hi : i = p.1 ∨ i = p.2 <;> simp [hi],
    trace_s6Reps_singlePauli]; dsimp only [pauliCovSumBSetInt]; exact sumFin4_spec _
private def pow2Log (z : ℤ) : ℕ :=
  if z = 4 then 2 else if z = 8 then 3 else if z = 16 then 4 else
  if z = 32 then 5 else if z = 64 then 6 else if z = 128 then 7 else 0
private def s6ClassPolySpec : Fin 11 → List (ℕ × ℕ × ℕ)
  | 0 => [(1, 6, 6)] | 1 => [(1, 7, 5), (14, 5, 5)] | 2 => [(8, 6, 4), (32, 4, 4)]
  | 3 => [(6, 5, 5), (36, 5, 3), (48, 3, 3)] | 4 => [(3, 6, 6), (6, 6, 4), (36, 4, 4)]
  | 5 => [(48, 4, 4), (96, 4, 2)] | 6 => [(24, 5, 5), (32, 5, 3), (64, 3, 3)]
  | 7 => [(3, 7, 5), (12, 5, 3)] | 8 => [(30, 6, 4), (12, 4, 4), (48, 4, 2)]
  | 9 => [(24, 4, 4), (16, 4, 2)] | 10 => [(72, 5, 3), (48, 3, 3)]
private def allDistinct : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && allDistinct xs
private lemma nodup_of_allDistinct : ∀ {l : List (ℕ × ℕ)}, allDistinct l = true → l.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_allDistinct h.2⟩
private def s6CovCheckAll : Bool :=
  (List.finRange 11).all fun t ↦
    let exps := pairs15.map fun p ↦
      (pow2Log (pauliCovSumASetInt t p).1, pow2Log (pauliCovSumBSetInt t p).1)
    let keys := (s6ClassPolySpec t).map fun tr ↦ (tr.2.1, tr.2.2)
    pairs15.all (fun p ↦ let zA := pauliCovSumASetInt t p; let zB := pauliCovSumBSetInt t p
      decide (zA.2 = 0 ∧ zB.2 = 0 ∧ zA.1 = (2 : ℤ) ^ pow2Log zA.1 ∧ zB.1 = (2 : ℤ) ^ pow2Log zB.1))
    && allDistinct keys && exps.all (fun e ↦ decide (e ∈ keys))
    && (s6ClassPolySpec t).all (fun tr ↦
      decide (s6RepSize t * exps.countP (fun e ↦ decide (e = (tr.2.1, tr.2.2))) = 15 * tr.1))
private lemma s6CovCheckAll_ok : s6CovCheckAll = true := by decide
private lemma sum_map_single {β : Type*} [DecidableEq β] (keys : List β) (hnd : keys.Nodup)
    (x : β) (hx : x ∈ keys) (g : β → ℂ) :
    (keys.map fun b ↦ (if x = b then (1 : ℂ) else 0) * g b).sum = g x := by
  induction keys with
  | nil => simp at hx
  | cons b bs ihk =>
    rcases List.nodup_cons.mp hnd with ⟨hb, hnd'⟩; rcases List.mem_cons.mp hx with rfl | hx'
    · have hz : (bs.map fun c ↦ (if x = c then (1 : ℂ) else 0) * g c).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; simp [show x ≠ c from fun e ↦ hb (e ▸ hc)]
      simp only [List.map_cons, List.sum_cons, ↓reduceIte, one_mul, hz, add_zero]
    · simp only [List.map_cons, List.sum_cons, show x ≠ b from fun e ↦ hb (e ▸ hx'),
        ↓reduceIte, zero_mul, zero_add]; exact ihk hnd' hx'
private lemma sum_list_eq_keys {β : Type*} [DecidableEq β] (keys L : List β) (hnd : keys.Nodup)
    (hmem : ∀ a ∈ L, a ∈ keys) (g : β → ℂ) : (L.map g).sum =
    (keys.map fun b ↦ ((L.countP (fun a ↦ decide (a = b)) : ℕ) : ℂ) * g b).sum := by
  have hadd (u v : β → ℂ) (l : List β) :
      (l.map fun b ↦ u b + v b).sum = (l.map u).sum + (l.map v).sum := by
    induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih (fun x hx ↦ hmem x (by simp [hx])),
      ← sum_map_single keys hnd a (hmem a (by simp)) g, ← hadd]
    congr 1; refine List.map_congr_left fun b _ ↦ ?_; simp only [List.countP_cons]
    by_cases h : a = b
    · simp only [h, ↓reduceIte, one_mul, decide_true, Nat.cast_add, Nat.cast_one]; ring
    · simp [h]
private lemma s6_pauliCov_classSum_eval (nA nB : ℕ) (t : Fin 11) :
    ∑ π with π.partition.parts = ↑(s6RepParts t), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      ((s6ClassPolySpec t).map fun tr ↦
        (tr.1 : ℂ) * ((2 : ℂ) ^ nA) ^ tr.2.1 * ((2 : ℂ) ^ nB) ^ tr.2.2).sum := by
  have hok := List.all_eq_true.mp s6CovCheckAll_ok t (List.mem_finRange t)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hpow, hnd⟩, hmem⟩, hcnt⟩
  have horb := s6Orbit_eq nA nB (s6Reps t); simp only [s6Reps_partition_parts] at horb
  rw [card_filter_s6 (show (s6RepParts t, s6RepSize t) ∈ s6ClassTable by
    rw [s6ClassTable_def]; fin_cases t <;> decide)] at horb
  have hpow' (x : ℂ) (k m : ℕ) : (x ^ k) ^ m = (x ^ m) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
  have h15 : ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 6)),
      pauliCovSumASet (s6Reps t) S ^ nA * pauliCovSumBSet (s6Reps t) S ^ nB =
      (((pairs15.map fun p ↦ (pow2Log (pauliCovSumASetInt t p).1,
          pow2Log (pauliCovSumBSetInt t p).1)).map fun e ↦
          ((2 : ℂ) ^ nA) ^ e.1 * ((2 : ℂ) ^ nB) ^ e.2).sum) := by
    rw [← pairs15_eq_powersetCard.1, List.sum_toFinset _ pairs15_eq_powersetCard.2,
      List.map_map, List.map_map]; refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hp_ok := hpow p hp
    have hA : pauliCovSumASet (s6Reps t) {p.1, p.2} =
        (2 : ℂ) ^ pow2Log (pauliCovSumASetInt t p).1 := by
      conv_lhs => rw [pauliCovSumASet_eq_int, hp_ok.1, hp_ok.2.2.1]; simp [Int.cast_pow]
    have hB : pauliCovSumBSet (s6Reps t) {p.1, p.2} =
        (2 : ℂ) ^ pow2Log (pauliCovSumBSetInt t p).1 := by
      conv_lhs => rw [pauliCovSumBSet_eq_int, hp_ok.2.1, hp_ok.2.2.2]; simp [Int.cast_pow]
    dsimp only [Function.comp_apply]; rw [hA, hB, hpow' _ _ nA, hpow' _ _ nB]
  rw [h15, sum_list_eq_keys _ _ (nodup_of_allDistinct hnd) hmem, List.map_map] at horb
  have hmul (c : ℂ) (l : List ℂ) : c * l.sum = (l.map (c * ·)).sum := by
    induction l with | nil => simp | cons _ _ ih => simp [mul_add, ih]
  have hsum : (s6RepSize t : ℂ) * ((s6ClassPolySpec t).map fun tr ↦
        (((pairs15.map fun p ↦ (pow2Log (pauliCovSumASetInt t p).1,
            pow2Log (pauliCovSumBSetInt t p).1)).countP
          (fun e ↦ decide (e = (tr.2.1, tr.2.2))) : ℕ) : ℂ) *
          (((2 : ℂ) ^ nA) ^ tr.2.1 * ((2 : ℂ) ^ nB) ^ tr.2.2)).sum =
      (15 : ℂ) * ((s6ClassPolySpec t).map fun tr ↦
        (tr.1 : ℂ) * ((2 : ℂ) ^ nA) ^ tr.2.1 * ((2 : ℂ) ^ nB) ^ tr.2.2).sum := by
    rw [hmul, hmul, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun tr htr ↦ ?_)
    have hc := congrArg (Nat.cast (R := ℂ)) (hcnt tr htr)
    push_cast at hc; dsimp only [Function.comp_apply]
    linear_combination (((2 : ℂ) ^ nA) ^ tr.2.1 * ((2 : ℂ) ^ nB) ^ tr.2.2) * hc
  exact mul_left_cancel₀ (by norm_num : (15 : ℂ) ≠ 0) (horb.trans hsum)

/-! ### Part 3: All 11 $S_6$ Partial Sums, Repaired Eq. (1754), and Prop. 1 -/

/-- Appendix E (`1^6`): identity conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_111111 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([1, 1, 1, 1, 1, 1] : List ℕ),
      pauliCovSumA π ^ nA * pauliCovSumB π ^ nB = ((2 : ℂ) ^ nA) ^ 6 * ((2 : ℂ) ^ nB) ^ 6 :=
  (s6_pauliCov_classSum_eval nA nB 0).trans (by simp [s6ClassPolySpec])
/-- Appendix E (`2, 1^4`): 2-cycle conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_21111 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([2, 1, 1, 1, 1] : List ℕ), pauliCovSumA π ^ nA *
      pauliCovSumB π ^ nB = ((2 : ℂ) ^ nA) ^ 7 * ((2 : ℂ) ^ nB) ^ 5 +
      14 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 5 :=
  (s6_pauliCov_classSum_eval nA nB 1).trans (by simp [s6ClassPolySpec])
/-- Appendix E (`3, 1^3`): 3-cycle conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_3111 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([3, 1, 1, 1] : List ℕ), pauliCovSumA π ^ nA *
      pauliCovSumB π ^ nB = 8 * ((2 : ℂ) ^ nA) ^ 6 * ((2 : ℂ) ^ nB) ^ 4 +
      32 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 4 :=
  (s6_pauliCov_classSum_eval nA nB 2).trans (by simp [s6ClassPolySpec])
/-- Appendix E (`4, 1^2`): 4-cycle conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_411 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([4, 1, 1] : List ℕ), pauliCovSumA π ^ nA *
      pauliCovSumB π ^ nB = 6 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 5 +
      36 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 3 +
      48 * ((2 : ℂ) ^ nA) ^ 3 * ((2 : ℂ) ^ nB) ^ 3 :=
  (s6_pauliCov_classSum_eval nA nB 3).trans (by simp [s6ClassPolySpec]; ring)
/-- Appendix E (`2^2, 1^2`): `(ab)(cd)` conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_2211 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([2, 2, 1, 1] : List ℕ), pauliCovSumA π ^ nA *
      pauliCovSumB π ^ nB = 3 * ((2 : ℂ) ^ nA) ^ 6 * ((2 : ℂ) ^ nB) ^ 6 +
      6 * ((2 : ℂ) ^ nA) ^ 6 * ((2 : ℂ) ^ nB) ^ 4 +
      36 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 4 :=
  (s6_pauliCov_classSum_eval nA nB 4).trans (by simp [s6ClassPolySpec]; ring)
/-- Appendix E (`5, 1`): 5-cycle conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_51 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([5, 1] : List ℕ), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      48 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 4 +
      96 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 2 :=
  (s6_pauliCov_classSum_eval nA nB 5).trans (by simp [s6ClassPolySpec])
/-- Appendix E (`3, 2, 1`): `(abc)(de)` conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_321 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([3, 2, 1] : List ℕ), pauliCovSumA π ^ nA *
      pauliCovSumB π ^ nB = 24 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 5 +
      32 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 3 +
      64 * ((2 : ℂ) ^ nA) ^ 3 * ((2 : ℂ) ^ nB) ^ 3 :=
  (s6_pauliCov_classSum_eval nA nB 6).trans (by simp [s6ClassPolySpec]; ring)
/-- Appendix E (`2^3`): `(ab)(cd)(ef)` conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_222 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([2, 2, 2] : List ℕ), pauliCovSumA π ^ nA *
      pauliCovSumB π ^ nB = 3 * ((2 : ℂ) ^ nA) ^ 7 * ((2 : ℂ) ^ nB) ^ 5 +
      12 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 3 :=
  (s6_pauliCov_classSum_eval nA nB 7).trans (by simp [s6ClassPolySpec])
/-- Appendix E (`4, 2`): `(abcd)(ef)` conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_42 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([4, 2] : List ℕ), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      30 * ((2 : ℂ) ^ nA) ^ 6 * ((2 : ℂ) ^ nB) ^ 4 +
      12 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 4 +
      48 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 2 :=
  (s6_pauliCov_classSum_eval nA nB 8).trans (by simp [s6ClassPolySpec]; ring)
/-- Appendix E (`3^2`): `(abc)(def)` conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_33 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([3, 3] : List ℕ), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      24 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 4 +
      16 * ((2 : ℂ) ^ nA) ^ 4 * ((2 : ℂ) ^ nB) ^ 2 :=
  (s6_pauliCov_classSum_eval nA nB 9).trans (by simp [s6ClassPolySpec])
/-- Appendix E (`6`): 6-cycle conjugacy-class partial sum on $S_6$. -/
theorem s6_pauliCov_classSum_6 (nA nB : ℕ) :
    ∑ π with π.partition.parts = ↑([6] : List ℕ), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      72 * ((2 : ℂ) ^ nA) ^ 5 * ((2 : ℂ) ^ nB) ^ 3 +
      48 * ((2 : ℂ) ^ nA) ^ 3 * ((2 : ℂ) ^ nB) ^ 3 :=
  (s6_pauliCov_classSum_eval nA nB 10).trans (by simp [s6ClassPolySpec])
/-- Total $S_6$ sum from Appendix E:
$\sum_{\pi \in S_6} \mathrm{pauliCovSumA}(\pi)^{n_A}\,\mathrm{pauliCovSumB}(\pi)^{n_B} =
4 d_A^3 d_B^2 (d_A + d_B)(d + 2)(d + 4)(d + 5)$. -/
theorem sum_s6_pauliCov_eq (nA nB : ℕ) :
    ∑ π : Equiv.Perm (Fin 6), pauliCovSumA π ^ nA * pauliCovSumB π ^ nB =
      4 * ((2 : ℂ) ^ nA) ^ 3 * ((2 : ℂ) ^ nB) ^ 2 * ((2 : ℂ) ^ nA + (2 : ℂ) ^ nB) *
        ((2 : ℂ) ^ (nA + nB) + 2) * ((2 : ℂ) ^ (nA + nB) + 4) * ((2 : ℂ) ^ (nA + nB) + 5) := by
  rw [sum_perm_fin6_eq_table, s6ClassTable_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [s6_pauliCov_classSum_111111, s6_pauliCov_classSum_21111, s6_pauliCov_classSum_3111,
    s6_pauliCov_classSum_411, s6_pauliCov_classSum_2211, s6_pauliCov_classSum_51,
    s6_pauliCov_classSum_321, s6_pauliCov_classSum_222, s6_pauliCov_classSum_42,
    s6_pauliCov_classSum_33, s6_pauliCov_classSum_6, pow_add]; ring
/-- Repaired Eq. (1754) (complex trace form):
$\mathbb{E}_U[\mathrm{Tr}((\mathrm{Tr}_B((U \rho U^\dagger)_{\mathrm{split}}))^2)\,
\mathrm{Tr}(Q (U \rho U^\dagger)^{\otimes 4})] =
\frac{4 (d_A + d_B)}{d_A d_B (d_A d_B + 1)(d_A d_B + 3)}$. -/
theorem haarIntegral_partialTraceRight_sq_trace_mul_trace_pauliQ (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      (((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace *
        (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
      4 * ((2 : ℂ) ^ nA + (2 : ℂ) ^ nB) / ((2 : ℂ) ^ nA * (2 : ℂ) ^ nB *
        ((2 : ℂ) ^ (nA + nB) + 1) * ((2 : ℂ) ^ (nA + nB) + 3)) := by
  rw [haarIntegral_partialTraceRight_sq_trace_mul_trace_pauliQ_eq_sum_perm nA nB hρ,
    sum_s6_pauliCov_eq, inv_mul_eq_div]
  have hdA : (2 : ℂ) ^ nA ≠ 0 := pow_ne_zero nA (by norm_num)
  have hdB : (2 : ℂ) ^ nB ≠ 0 := pow_ne_zero nB (by norm_num)
  have hne (c : ℕ) : (2 : ℂ) ^ (nA + nB) + (c : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left (pow_pos (by norm_num) (nA + nB)) c).ne'
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hdA)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hdA hdB) (by simpa using hne 1))
      (by simpa using hne 3))]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
    Nat.cast_one, Nat.cast_ofNat]
  rw [show (4 : ℂ) ^ (nA + nB) = ((2 : ℂ) ^ nA) ^ 2 * ((2 : ℂ) ^ nB) ^ 2 by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul, pow_add, mul_pow],
    pow_add]; ring
private lemma continuous_trace_pauliQ_unitaryConj (n : ℕ)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
      (pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace) :=
  continuous_finsetSum _ fun σ _ ↦ (continuous_const.mul (continuous_matrix fun _ _ ↦ by
    simp only [Matrix.kroneckerPower_apply]; exact continuous_finsetProd _ fun _ _ ↦
      (Matrix.continuous_unitaryGroup_conj ρ).matrix_elem _ _)).matrix_elem σ σ
/-- Repaired Eq. (1754) (real-valued purity and trace expectation):
$\mathbb{E}_U[\mathrm{Pur}(\mathrm{Tr}_B((U \rho U^\dagger)_{\mathrm{split}}))\,
\mathrm{Re}\,\mathrm{Tr}(Q (U \rho U^\dagger)^{\otimes 4})] =
\frac{4 (d_A + d_B)}{d_A d_B (d_A d_B + 1)(d_A d_B + 3)}$. -/
theorem haarIntegral_partialTraceRight_purity_mul_trace_pauliQ (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
          (qubitSplitEquiv nA nB)).partialTraceRight.purity *
        (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace.re
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
      4 * ((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) / ((2 : ℝ) ^ nA * (2 : ℝ) ^ nB *
        ((2 : ℝ) ^ (nA + nB) + 1) * ((2 : ℝ) ^ (nA + nB) + 3)) := by
  have hint : Integrable (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦
      (((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
        (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace *
        (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) :=
    TauCeti.integrable_continuousMap _ ⟨_, Continuous.mul (continuous_finsetSum _ fun i _ ↦
      ((continuous_partialTraceRight_split ρ).pow 2).matrix_elem i i)
      (continuous_trace_pauliQ_unitaryConj (nA + nB) ρ)⟩
  have hreal (U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ) :
      ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
          (qubitSplitEquiv nA nB)).partialTraceRight.purity *
        (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace.re =
      Complex.reCLM ((((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
          (qubitSplitEquiv nA nB)).partialTraceRight ^ 2).trace *
        (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace) := by
    let A := ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
      (qubitSplitEquiv nA nB)).partialTraceRight
    have hA := (isPureStateMatrix_reindex (qubitSplitEquiv nA nB)
      (hρ.unitaryConj U)).isDensityMatrix.partialTraceRight.isHermitian
    have hsq : (A ^ 2).IsHermitian := by
      rw [sq, Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq]
    have htr : (A ^ 2).trace = (A.purity : ℂ) := Complex.ext (by simp [sq]) (by
      simpa [Complex.star_def] using Complex.conj_eq_iff_im.mp
        (by rw [← Matrix.trace_conjTranspose, hsq.eq] : star (A ^ 2).trace = (A ^ 2).trace))
    rw [htr, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  simp_rw [hreal]; rw [Complex.reCLM.integral_comp_comm hint,
    haarIntegral_partialTraceRight_sq_trace_mul_trace_pauliQ nA nB hρ,
    show (4 * ((2 : ℂ) ^ nA + (2 : ℂ) ^ nB) / ((2 : ℂ) ^ nA * (2 : ℂ) ^ nB *
        ((2 : ℂ) ^ (nA + nB) + 1) * ((2 : ℂ) ^ (nA + nB) + 3))) =
      (((4 * ((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) / ((2 : ℝ) ^ nA * (2 : ℝ) ^ nB *
        ((2 : ℝ) ^ (nA + nB) + 1) * ((2 : ℝ) ^ (nA + nB) + 3)) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.reCLM_apply, Complex.ofReal_re]
private lemma continuous_linearStabilizerEntropy_unitaryConj (n : ℕ)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
      linearStabilizerEntropy (unitaryConj U ρ)) := by
  simp only [linearStabilizerEntropy_def, stabilizerPurity_def]
  exact continuous_const.sub (continuous_const.mul
    (Complex.continuous_re.comp (continuous_trace_pauliQ_unitaryConj n ρ)))
private lemma memLp_two_of_continuous {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ] {f : G → ℝ}
    (hf : Continuous f) : MemLp f 2 μ :=
  let ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ hC x trivial)
/-- Exact joint Haar moment of linear entanglement entropy and linear stabilizer entropy
(Section 3 Eq. 15):
$\mathbb{E}_U[E_{\mathrm{lin}}(\psi_U)\,M_{\mathrm{lin}}(\psi_U)] =
\left(1 - \frac{d_A + d_B}{d + 1}\right)\left(1 - \frac{4}{d + 3}\right)$. -/
theorem haarIntegral_linearEntanglementEntropy_mul_linearStabilizerEntropy (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ,
      linearEntanglementEntropy ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
          (qubitSplitEquiv nA nB)) * linearStabilizerEntropy (unitaryConj U ρ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) =
      (1 - ((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) / ((2 : ℝ) ^ (nA + nB) + 1)) *
        (1 - 4 / ((2 : ℝ) ^ (nA + nB) + 3)) := by
  let μ := TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)
  let P : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ → ℝ := fun U ↦
    ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
      (qubitSplitEquiv nA nB)).partialTraceRight.purity
  let S : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ → ℝ := fun U ↦
    stabilizerPurity (unitaryConj U ρ)
  have hP2 : MemLp P 2 μ := memLp_two_of_continuous
    ((continuous_const.sub (continuous_linearEntanglementEntropy_split ρ)).congr fun U ↦ by
      dsimp [P]; rw [linearEntanglementEntropy_def, sub_sub_cancel])
  have hS2 : MemLp S 2 μ := memLp_two_of_continuous
    ((continuous_const.sub (continuous_linearStabilizerEntropy_unitaryConj (nA + nB) ρ)).congr
      fun U ↦ by dsimp [S]; rw [linearStabilizerEntropy_def, sub_sub_cancel])
  have hP_int := hP2.integrable (by simp); have hS_int := hS2.integrable (by simp)
  have h1P : Integrable (fun U ↦ 1 - P U) μ := (integrable_const _).sub hP_int
  have h1PS : Integrable (fun U ↦ 1 - P U - S U) μ := h1P.sub hS_int
  have hPS : Integrable (fun U ↦ P U * S U) μ := hP2.integrable_mul hS2
  have hexp (U : _) : linearEntanglementEntropy ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB)
      (qubitSplitEquiv nA nB)) * linearStabilizerEntropy (unitaryConj U ρ) =
      (1 - P U - S U) + P U * S U := by
    rw [linearEntanglementEntropy_def, linearStabilizerEntropy_def]; dsimp [P, S]; ring
  simp_rw [hexp]; rw [MeasureTheory.integral_add h1PS hPS,
    MeasureTheory.integral_sub h1P hS_int, MeasureTheory.integral_sub (integrable_const _) hP_int,
    MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, Matrix.haarProb_unitaryGroup_univ,
    ENNReal.toReal_one, one_mul]
  have hP_val : (∫ U, P U ∂μ) = ((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) / ((2 : ℝ) ^ (nA + nB) + 1) := by
    have hE := haarIntegral_linearEntanglementEntropy_qubit nA nB hρ
    simp_rw [linearEntanglementEntropy_def] at hE
    rw [MeasureTheory.integral_sub (integrable_const _) hP_int, MeasureTheory.integral_const,
      smul_eq_mul, Measure.real_def, Matrix.haarProb_unitaryGroup_univ, ENNReal.toReal_one,
      one_mul] at hE; linarith
  have h1 : (2 : ℝ) ^ (nA + nB) + 1 ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ (nA + nB) + 3 ≠ 0 := by positivity
  have hPS_val : (∫ U, P U * S U ∂μ) = 4 * ((2 : ℝ) ^ nA + (2 : ℝ) ^ nB) /
      (((2 : ℝ) ^ (nA + nB) + 1) * ((2 : ℝ) ^ (nA + nB) + 3)) := by
    rw [show (fun U ↦ P U * S U) = fun U ↦ (2 : ℝ) ^ (nA + nB) *
          (P U * (pauliQ (nA + nB) * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace.re) from
        funext fun U ↦ by simp [P, S, stabilizerPurity_def]; ring, MeasureTheory.integral_const_mul,
      haarIntegral_partialTraceRight_purity_mul_trace_pauliQ nA nB hρ, pow_add, ← mul_div_assoc]
    have hdA : (2 : ℝ) ^ nA ≠ 0 := by positivity
    have hdB : (2 : ℝ) ^ nB ≠ 0 := by positivity
    have h1' : (2 : ℝ) ^ nA * (2 : ℝ) ^ nB + 1 ≠ 0 := by positivity
    have h3' : (2 : ℝ) ^ nA * (2 : ℝ) ^ nB + 3 ≠ 0 := by positivity
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hdA hdB) h1') h3')
      (mul_ne_zero h1' h3')]; ring
  rw [hP_val, haarIntegral_stabilizerPurity_pureState (nA + nB) hρ, hPS_val]
  field_simp [h1, h3]; ring
/-- **Proposition 1:** Under normalized Haar measure on
$\mathrm{U}(2^{n_A + n_B})$, bipartite linear entanglement entropy $E_{\mathrm{lin}}$ and
linear stabilizer entropy $M_{\mathrm{lin}}$ have identically zero covariance:
$\mathrm{Cov}(E_{\mathrm{lin}}, M_{\mathrm{lin}}) = 0$. -/
theorem haarCovariance_linearEntanglementEntropy_linearStabilizerEntropy_eq_zero (nA nB : ℕ)
    {ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    ProbabilityTheory.covariance
      (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦ linearEntanglementEntropy
        ((unitaryConj U ρ).reindex (qubitSplitEquiv nA nB) (qubitSplitEquiv nA nB)))
      (fun U : Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ ↦
        linearStabilizerEntropy (unitaryConj U ρ))
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ)) = 0 := by
  have hE := memLp_two_of_continuous (continuous_linearEntanglementEntropy_split ρ)
    (μ := TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ))
  have hM := memLp_two_of_continuous (continuous_linearStabilizerEntropy_unitaryConj (nA + nB) ρ)
    (μ := TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (nA + nB)) ℂ))
  rw [ProbabilityTheory.covariance_eq_sub hE hM]; simp only [Pi.mul_apply]
  rw [haarIntegral_linearEntanglementEntropy_mul_linearStabilizerEntropy nA nB hρ,
    haarIntegral_linearEntanglementEntropy_qubit nA nB hρ,
    haarIntegral_linearStabilizerEntropy_pureState (nA + nB) hρ, sub_self]

/-! ### Part 4: Two-Qubit Magic Witness and Non-Independence -/

private lemma isPureStateMatrix_pureVecDensity {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) : IsPureStateMatrix (Matrix.pureVecDensity v) :=
  ⟨Matrix.pureVecDensity_isHermitian v, Matrix.pureVecDensity_mul_self_of_norm_eq_one hv,
    by simp [Matrix.trace_pureVecDensity, hv]⟩
private lemma isPureStateMatrix_bipartiteTensor {nA nB : ℕ}
    {ρA : Matrix (QubitIdx nA) (QubitIdx nA) ℂ} {ρB : Matrix (QubitIdx nB) (QubitIdx nB) ℂ}
    (hA : IsPureStateMatrix ρA) (hB : IsPureStateMatrix ρB) :
    IsPureStateMatrix (bipartiteTensor ρA ρB) :=
  isPureStateMatrix_reindex (qubitSplitEquiv nA nB).symm
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.1.eq, hB.1.eq],
     by rw [← Matrix.mul_kronecker_mul, hA.2.1, hB.2.1],
     by rw [Matrix.trace_kronecker, hA.2.2, hB.2.2, mul_one]⟩
/-- Two-qubit pure state $|v\rangle\langle v|$ for $v = \frac{1}{2}(1, 1, 1, i)$, attaining
linear stabilizer entropy $M_{\mathrm{lin}}(v) = 9/16 > 5/9$. -/
@[nolint defsWithUnderscore]
noncomputable def entangledMagicWitness : Matrix (QubitIdx (1 + 1)) (QubitIdx (1 + 1)) ℂ :=
  Matrix.pureVecDensity fun x ↦ if x 0 = 1 ∧ x 1 = 1 then Complex.I / 2 else 1 / 2
/-- Definitional unfolding of `entangledMagicWitness`. -/
theorem entangledMagicWitness_def : entangledMagicWitness =
    Matrix.pureVecDensity (fun x ↦ if x 0 = 1 ∧ x 1 = 1 then Complex.I / 2 else 1 / 2) := by rfl
private lemma sum_qubit2 {α : Type*} [AddCommMonoid α] (g : QubitIdx (1 + 1) → α) :
    ∑ x : QubitIdx (1 + 1), g x =
      ∑ a : Fin 2, ∑ b : Fin 2, g (fun i ↦ if i = 0 then a else b) := by
  let e : QubitIdx (1 + 1) ≃ Fin 2 × Fin 2 := ⟨fun x ↦ (x 0, x 1), fun p i ↦ if i = 0 then p.1
    else p.2, fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e _ (fun p : Fin 2 × Fin 2 ↦ g (fun i ↦ if i = 0 then p.1 else p.2))
    (fun _ ↦ congrArg g (funext fun i ↦ by fin_cases i <;> rfl)), Fintype.sum_prod_type]
/-- `entangledMagicWitness` is a pure state density matrix. -/
theorem isPureStateMatrix_entangledMagicWitness : IsPureStateMatrix entangledMagicWitness := by
  rw [entangledMagicWitness_def]; refine isPureStateMatrix_pureVecDensity ?_
  rw [sum_qubit2]; simp only [Fin.sum_univ_two, Fin.isValue]; norm_num
/-- The witness state `entangledMagicWitness` has linear stabilizer entropy $9/16$. -/
theorem linearStabilizerEntropy_entangledMagicWitness :
    linearStabilizerEntropy entangledMagicWitness = 9 / 16 := by
  rw [linearStabilizerEntropy_def, stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian
    isPureStateMatrix_entangledMagicWitness.1]
  let e2 : PauliLabel (1 + 1) ≃ Fin 4 × Fin 4 := ⟨fun α ↦ (α 0, α 1), fun p i ↦ if i = 0 then p.1
    else p.2, fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [show ∑ α : PauliLabel (1 + 1), ((pauliString α * entangledMagicWitness).trace.re) ^ 4 =
      ∑ a : Fin 4, ∑ b : Fin 4, ((pauliString (fun i : Fin (1 + 1) ↦ if i = 0 then a else b) *
        entangledMagicWitness).trace.re) ^ 4 from by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv e2 _ _ fun _ ↦ by congr 3]
  have hpow4 (a b : Fin 4) : ((pauliString (fun i : Fin (1 + 1) ↦ if i = 0 then a else b) *
        entangledMagicWitness).trace.re) ^ 4 = if a = 0 ∧ b = 0 then 1
        else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 3) then 0 else 1 / 16 := by
    rw [show (pauliString (fun i : Fin (1 + 1) ↦ if i = 0 then a else b) *
          entangledMagicWitness).trace = ∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ y₀ : Fin 2, ∑ y₁ : Fin 2,
          (singlePauli a x₀ y₀ * singlePauli b x₁ y₁) *
            ((if y₀ = 1 ∧ y₁ = 1 then Complex.I / 2 else 1 / 2) *
              (if x₀ = 1 ∧ x₁ = 1 then -Complex.I / 2 else 1 / 2)) from by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, entangledMagicWitness_def,
        Matrix.pureVecDensity_apply]
      rw [sum_qubit2]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [sum_qubit2]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [pauliString_apply, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
        Fin.succ_zero_eq_one, Fin.isValue, show (1 : Fin (1 + 1)) ≠ 0 by decide, ite_true,
        ite_false]; split_ifs <;> simp]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> norm_num
  simp_rw [hpow4, Fin.sum_univ_four]; norm_num
/-- Every 1-qubit pure state satisfies $\mathrm{SP}(\rho_1) \ge 2/3$. -/
theorem stabilizerPurity_ge_two_thirds_one_qubit
    {ρ₁ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ} (hρ₁ : IsPureStateMatrix ρ₁) :
    2 / 3 ≤ stabilizerPurity ρ₁ := by
  have hsum := hρ₁.sum_pauliTomography_eq_one
  have h0 : pauliTomography ρ₁ 0 = 1 / 2 := by
    rw [pauliTomography_def, pauliString_zero, one_mul, hρ₁.2.2, Complex.one_re]; norm_num
  let S : Finset (PauliLabel 1) := Finset.univ.erase 0
  have hS_sum : ∑ α ∈ S, pauliTomography ρ₁ α = 1 / 2 := by
    have := Finset.add_sum_erase Finset.univ (pauliTomography ρ₁) (Finset.mem_univ (0 : _))
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (pauliTomography ρ₁)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    show S.card = 3 by simp [S], hS_sum] at hcs
  have hadd := Finset.add_sum_erase Finset.univ (fun α ↦ pauliTomography ρ₁ α ^ 2)
    (Finset.mem_univ (0 : PauliLabel 1))
  rw [stabilizerPurity_eq_sum_pauliTomography_sq_of_isHermitian hρ₁.1]; norm_num
  nlinarith [show 1 / 3 ≤ ∑ α : PauliLabel 1, pauliTomography ρ₁ α ^ 2 by
    dsimp only [S] at hcs; rw [← hadd, h0]; linarith]
/-- Every separable 2-qubit pure state $\rho_A \otimes \rho_B$ satisfies
$M_{\mathrm{lin}}(\rho_A \otimes \rho_B) \le 5/9$. -/
theorem linearStabilizerEntropy_separable_two_qubits_le
    {ρA ρB : Matrix (QubitIdx 1) (QubitIdx 1) ℂ} (hA : IsPureStateMatrix ρA)
    (hB : IsPureStateMatrix ρB) : linearStabilizerEntropy (bipartiteTensor ρA ρB) ≤ 5 / 9 := by
  rw [linearStabilizerEntropy_def, stabilizerPurity_bipartiteTensor hA.1 hB.1]
  nlinarith [stabilizerPurity_ge_two_thirds_one_qubit hA,
    stabilizerPurity_ge_two_thirds_one_qubit hB]
/-- Any 2-qubit pure state with $E_{\mathrm{lin}}(\sigma_{\mathrm{split}}) < 1 / 2000000$
has linear stabilizer entropy strictly below $14/25 < 9/16$. -/
theorem linearStabilizerEntropy_lt_of_linearEntanglementEntropy_lt
    {σ : Matrix (QubitIdx (1 + 1)) (QubitIdx (1 + 1)) ℂ} (hσ : IsPureStateMatrix σ)
    (hE : linearEntanglementEntropy (σ.reindex (qubitSplitEquiv 1 1) (qubitSplitEquiv 1 1)) <
      1 / 2000000) : linearStabilizerEntropy σ < 14 / 25 := by
  obtain ⟨ψ, hψ_norm, rfl⟩ := hσ.exists_pureStateDensity
  let e := qubitSplitEquiv 1 1; let φ : QubitIdx 1 × QubitIdx 1 → ℂ := fun p ↦ ψ.ofLp (e.symm p)
  have hφ : ∑ p, ‖φ p‖ ^ 2 = 1 := by
    rw [Fintype.sum_equiv e.symm _ (fun x ↦ ‖ψ.ofLp x‖ ^ 2) fun _ ↦ rfl,
      ← EuclideanSpace.norm_sq_eq ψ, hψ_norm, one_pow]
  have hσ_eq : (Matrix.pureStateDensity ψ).reindex e e = Matrix.pureVecDensity φ := by
    ext p q; simp [φ, Matrix.reindex_apply, Matrix.pureStateDensity_apply]
  rw [hσ_eq, linearEntanglementEntropy_def] at hE
  let M := (Matrix.pureVecDensity φ).partialTraceRight
  have hMd := (Matrix.isDensityMatrix_pureVecDensity hφ).partialTraceRight
  have hM := hMd.isHermitian
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  set r : ℝ := hM.eigenvalues i₀
  have hr_ge : M.purity ≤ r := by
    rw [hM.purity_eq_sum_sq_eigenvalues]; simp_rw [sq]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ _))
      (hMd.posSemidef.eigenvalues_nonneg i)).trans_eq (by rw [← Finset.mul_sum, show ∑ i,
      hM.eigenvalues i = 1 from by simpa [hMd.trace] using
        (congrArg Complex.re hM.trace_eq_sum_eigenvalues).symm, mul_one])
  have hr_pos : 0 < r := by linarith
  let A := Matrix.unflattenBipartite φ
  let u₀ : EuclideanSpace ℂ (QubitIdx 1) := hM.eigenvectorBasis i₀
  have hu₀_norm : ∑ i, ‖u₀.ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq u₀, hM.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have hu₀_eig : (A * Aᴴ) *ᵥ u₀.ofLp = (r : ℂ) • u₀.ofLp := by
    have heig := hM.mulVec_eigenvectorBasis i₀; change M *ᵥ u₀.ofLp = r • u₀.ofLp at heig
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at heig
    rwa [show A * Aᴴ = M from (Matrix.partialTraceRight_pureVecDensity φ).symm]
  let w' : QubitIdx 1 → ℂ := Aᴴ *ᵥ u₀.ofLp
  have hw'_sum : ∑ j, w' j * star (w' j) = (r : ℂ) := by
    have hu₀_dot : star u₀.ofLp ⬝ᵥ u₀.ofLp = 1 := by
      simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_sum] using congrArg Complex.ofReal hu₀_norm
    simp_rw [mul_comm (w' _)]
    calc star w' ⬝ᵥ w' = (star u₀.ofLp ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ u₀.ofLp) := by simp [w', Matrix.star_mulVec]
      _ = star u₀.ofLp ⬝ᵥ ((A * Aᴴ) *ᵥ u₀.ofLp) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = (r : ℂ) := by rw [hu₀_eig, dotProduct_smul, smul_eq_mul, hu₀_dot, mul_one]
  let v₀ : QubitIdx 1 → ℂ := fun j ↦ ((Real.sqrt r)⁻¹ : ℂ) * star (w' j)
  have hv₀_norm : ∑ j, ‖v₀ j‖ ^ 2 = 1 := by
    have hsq (j) : ‖v₀ j‖ ^ 2 = r⁻¹ * (w' j * star (w' j)).re := by
      rw [show (w' j * star (w' j)).re = ‖w' j‖ ^ 2 by rw [mul_comm, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re], norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hr_pos), norm_star,
        mul_pow, inv_pow, Real.sq_sqrt hr_pos.le]
    simp_rw [hsq, ← Finset.mul_sum, ← Complex.re_sum, hw'_sum, Complex.ofReal_re,
      inv_mul_cancel₀ hr_pos.ne']
  let τ := bipartiteTensor (Matrix.pureVecDensity u₀.ofLp) (Matrix.pureVecDensity v₀)
  have hA := isPureStateMatrix_pureVecDensity hu₀_norm
  have hB := isPureStateMatrix_pureVecDensity hv₀_norm
  have hτ := isPureStateMatrix_bipartiteTensor hA hB
  let χ : QubitIdx 1 × QubitIdx 1 → ℂ := fun p ↦ u₀.ofLp p.1 * v₀ p.2
  have hip : ∑ p, star (χ p) * φ p = (Real.sqrt r : ℂ) := by
    have hs (j) : star (v₀ j) = ((Real.sqrt r)⁻¹ : ℂ) * w' j := by simp [v₀, star_mul]; ring
    simp_rw [χ, Fintype.sum_prod_type, star_mul', hs]
    rw [show ∑ i, ∑ j, (star (u₀.ofLp i) * (((Real.sqrt r)⁻¹ : ℂ) * w' j)) * φ (i, j) =
        ((Real.sqrt r)⁻¹ : ℂ) * ∑ j, w' j * (∑ i, φ (i, j) * star (u₀.ofLp i)) from by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    simp_rw [show ∀ j, ∑ i, φ (i, j) * star (u₀.ofLp i) = star (w' j) from fun j ↦ by
      simp [w', A, Matrix.unflattenBipartite_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_sum, star_mul']]
    rw [hw'_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal ((inv_mul_eq_iff_eq_mul₀
      (Real.sqrt_pos.mpr hr_pos).ne').mpr (Real.mul_self_sqrt hr_pos.le).symm)
  have hF0 : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ (QubitIdx (1 + 1))) (EuclideanSpace ℂ (QubitIdx (1 + 1)))
      (Matrix.toEuclideanLin (Matrix.pureStateDensity ψ - τ)) := apply_nonneg _ _
  set F := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (QubitIdx (1 + 1)))
    (EuclideanSpace ℂ (QubitIdx (1 + 1))) (Matrix.toEuclideanLin (Matrix.pureStateDensity ψ - τ))
  have hfrob : F ^ 2 = 2 - 2 * r := by
    rw [frobenius_toEuclideanLin_sq, Matrix.conjTranspose_sub, hσ.1.eq, hτ.1.eq,
      show (Matrix.pureStateDensity ψ - τ) * (Matrix.pureStateDensity ψ - τ) =
        Matrix.pureStateDensity ψ * Matrix.pureStateDensity ψ - Matrix.pureStateDensity ψ * τ -
        τ * Matrix.pureStateDensity ψ + τ * τ by noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hσ.2.1, hτ.2.1, hσ.2.2, hτ.2.2,
      Matrix.trace_mul_comm τ (Matrix.pureStateDensity ψ)]
    have hτ_eq : τ.reindex e e = Matrix.pureVecDensity χ := by
      ext ⟨_, _⟩ ⟨_, _⟩; simp only [τ, e, χ, Matrix.reindex_apply, Matrix.submatrix_apply,
        bipartiteTensor_apply, Equiv.apply_symm_apply, Matrix.pureVecDensity_apply, star_mul']; ring
    have h1 : ∑ p, φ p * star (χ p) = (Real.sqrt r : ℂ) := by simp_rw [mul_comm (φ _)]; exact hip
    have h2 : ∑ q, star (φ q) * χ q = (Real.sqrt r : ℂ) := by
      have h := congrArg star hip; simp only [star_sum, star_mul', star_star] at h
      rw [show star (Real.sqrt r : ℂ) = (Real.sqrt r : ℂ) from by
        rw [Complex.star_def, Complex.conj_ofReal]] at h
      simp_rw [mul_comm (star (φ _))]; exact h
    have htr : (Matrix.pureStateDensity ψ * τ).trace = (r : ℂ) := by
      rw [← trace_reindex e, reindex_mul e, hσ_eq, hτ_eq,
        show (Matrix.pureVecDensity φ * Matrix.pureVecDensity χ).trace =
            (∑ p, φ p * star (χ p)) * ∑ q, star (φ q) * χ q from by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.pureVecDensity_apply,
            Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        h1, h2, ← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le]
    rw [htr]; simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]; ring
  have hF_lt : F < 1 / 1000 := by
    nlinarith [show F ^ 2 < (1 / 1000 : ℝ) ^ 2 by rw [hfrob]; linarith]
  have hlip := abs_two_pow_mul_trace_pauliQ_sub_le_four hσ hτ
  rw [← show |linearStabilizerEntropy (Matrix.pureStateDensity ψ) - linearStabilizerEntropy τ| =
      (2 : ℝ) ^ (1 + 1) * |((pauliQ (1 + 1) * ((Matrix.pureStateDensity ψ).kroneckerPower (Fin 4)
        - τ.kroneckerPower (Fin 4))).trace.re)| from by
    rw [← abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (1 + 1)), ← abs_mul, Matrix.mul_sub,
      Matrix.trace_sub, Complex.sub_re, mul_sub, ← stabilizerPurity_def, ← stabilizerPurity_def,
      linearStabilizerEntropy_def, linearStabilizerEntropy_def, show (1 - stabilizerPurity
        (Matrix.pureStateDensity ψ)) - (1 - stabilizerPurity τ) =
        -(stabilizerPurity (Matrix.pureStateDensity ψ) - stabilizerPurity τ) by ring, abs_neg]]
    at hlip
  linarith [le_trans (le_abs_self _) hlip, linearStabilizerEntropy_separable_two_qubits_le hA hB]
/-- Under normalized Haar measure on $\mathrm{U}(4)$, bipartite linear entanglement entropy
$E_{\mathrm{lin}}$ and linear stabilizer entropy $M_{\mathrm{lin}}$ are **not** statistically
independent despite having zero covariance. -/
theorem not_indepFun_linearEntanglementEntropy_linearStabilizerEntropy_two_qubits :
    ¬ ProbabilityTheory.IndepFun
      (fun U : Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ ↦ linearEntanglementEntropy
        ((unitaryConj U (compBasisState 0)).reindex (qubitSplitEquiv 1 1) (qubitSplitEquiv 1 1)))
      (fun U : Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ ↦
        linearStabilizerEntropy (unitaryConj U (compBasisState 0)))
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ)) := by
  intro hIndep; let μ := TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ)
  let E : Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ → ℝ := fun U ↦ linearEntanglementEntropy
    ((unitaryConj U (compBasisState 0)).reindex (qubitSplitEquiv 1 1) (qubitSplitEquiv 1 1))
  let M : Matrix.unitaryGroup (QubitIdx (1 + 1)) ℂ → ℝ := fun U ↦
    linearStabilizerEntropy (unitaryConj U (compBasisState 0))
  have hzero : (qubitSplitEquiv 1 1).symm (0, 0) = (0 : QubitIdx (1 + 1)) := by
    ext i; fin_cases i <;> decide
  have hs_ne : (E ⁻¹' Set.Iio (1 / 2000000)).Nonempty := ⟨1, by
    have hsplit : (compBasisState (0 : QubitIdx (1 + 1))).reindex (qubitSplitEquiv 1 1)
        (qubitSplitEquiv 1 1) = compBasisState 0 ⊗ₖ compBasisState 0 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, compBasisState_apply,
        Matrix.kroneckerMap_apply, ite_mul, one_mul, zero_mul, ite_and,
        show ∀ x : QubitIdx 1 × QubitIdx 1, ((0 : QubitIdx (1 + 1)) =
            (qubitSplitEquiv 1 1).symm x) ↔ (0 = x.1 ∧ 0 = x.2) from fun x ↦ by
          rw [← hzero, (qubitSplitEquiv 1 1).symm.injective.eq_iff, Prod.ext_iff]]
      split_ifs <;> simp_all
    change linearEntanglementEntropy ((unitaryConj 1 (compBasisState _)).reindex
      (qubitSplitEquiv 1 1) (qubitSplitEquiv 1 1)) < 1 / 2000000
    rw [unitaryConj_one, hsplit, linearEntanglementEntropy_def, Matrix.partialTraceRight_kronecker,
      show (compBasisState (0 : QubitIdx 1)).trace = 1 by simp [Matrix.trace, compBasisState_apply],
      one_smul, (isPureStateMatrix_compBasisState 0).purity_eq_one, sub_self]; norm_num⟩
  obtain ⟨U₁, hU₁⟩ := exists_unitary_unitaryConj_eq
    (isPureStateMatrix_compBasisState (0 : QubitIdx (1 + 1)))
    isPureStateMatrix_entangledMagicWitness
  have ht_ne : (M ⁻¹' Set.Ioi (14 / 25)).Nonempty := ⟨U₁, by
    change (14 / 25 : ℝ) < linearStabilizerEntropy (unitaryConj U₁ (compBasisState 0))
    rw [hU₁, linearStabilizerEntropy_entangledMagicWitness]; norm_num⟩
  have hμs := (isOpen_Iio.preimage (continuous_linearEntanglementEntropy_split _)).measure_ne_zero
    μ hs_ne
  have hμt := (isOpen_Ioi.preimage
    (continuous_linearStabilizerEntropy_unitaryConj _ _)).measure_ne_zero μ ht_ne
  have hinter : E ⁻¹' Set.Iio (1 / 2000000) ∩ M ⁻¹' Set.Ioi (14 / 25) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun U ⟨hU_E, hU_M⟩ ↦ not_lt_of_gt hU_M
      (linearStabilizerEntropy_lt_of_linearEntanglementEntropy_lt
        ((isPureStateMatrix_compBasisState 0).unitaryConj U) hU_E)
  have hmul := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep)
    (Set.Iio (1 / 2000000)) (Set.Ioi (14 / 25)) measurableSet_Iio measurableSet_Ioi
  rw [hinter, measure_empty] at hmul; exact mul_ne_zero hμs hμt hmul.symm

end Papers.arxiv_2501_19261
