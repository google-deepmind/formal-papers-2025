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

public import Papers.arxiv_2501_19261.StabilizerFaithfulness
public import TauCeti.Topology.Algebra.UnitaryGroup

import TauCeti.Topology.Instances.Matrix

/-!
# Non-Stabilizing Power of Unitaries and Clifford Compactness

Defines non-stabilizing power $\mathcal{M}(U)$ (Section 4, Eq. 25), proves
$0 \le \mathcal{M}(U) < 1$ and full faithfulness $\mathcal{M}(U) = 0 \iff U \in \mathcal{C}(2^n)$,
characterizes $\mathrm{STAB}$-preserving unitaries and Section 2.2(ii) free-operation monotonicity
of $M_{\mathrm{lin}}$ and $M_2$, and proves that the $n$-qubit Clifford group $\mathcal{C}(2^n)$ is
closed and compact inside $\mathrm{U}(2^n)$.

## Main declarations

- `Papers.arxiv_2501_19261.unitary_mem_cliffordGroup_iff_stabilizerStates_invariant`,
  `Papers.arxiv_2501_19261.linearStabilizerEntropy_le_of_stabilizerStates_invariant`,
  `Papers.arxiv_2501_19261.stabilizerRenyi2_le_of_stabilizerStates_invariant`:
  $\mathrm{STAB}$-preserving free-unitary characterization and Section 2.2(ii) monotonicity.
- `Papers.arxiv_2501_19261.nonStabilizingPower`,
  `Papers.arxiv_2501_19261.nonStabilizingPower_nonneg`,
  `Papers.arxiv_2501_19261.nonStabilizingPower_lt_one`,
  `Papers.arxiv_2501_19261.nonStabilizingPower_eq_zero_iff_mem_cliffordGroup`:
  non-stabilizing power $\mathcal{M}(U)$ and its Clifford-faithfulness characterization.
- `Papers.arxiv_2501_19261.isClosed_cliffordGroup`,
  `Papers.arxiv_2501_19261.instCompactSpaceCliffordGroup`:
  closedness and compactness of $\mathcal{C}(2^n)$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 2.2(ii) (line 284): monotonicity of $M_{\mathrm{lin}}$ and $M_2$ over
    $\mathrm{STAB}$-preserving free operations.
  - Section 4, Eq. (25) (lines 485–490): `nonStabilizingPower`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2501_19261

/-- The **non-stabilizing power** of a unitary $U \in \mathrm{U}(2^n)$ (Section 4, Eq. 25):
$\mathcal{M}(U) := \frac{1}{|\mathrm{STAB}|} \sum_{\rho \in \mathrm{STAB}}
M_{\mathrm{lin}}(U \rho U^{\dagger})$. -/
@[nolint defsWithUnderscore]
noncomputable def nonStabilizingPower {n : ℕ}
    (U : Matrix.unitaryGroup (QubitIdx n) ℂ) : ℝ :=
  ((finite_stabilizerStates n).toFinset.card : ℝ)⁻¹ *
    ∑ ρ ∈ (finite_stabilizerStates n).toFinset, linearStabilizerEntropy (unitaryConj U ρ)

/-- Definitional unfolding of `nonStabilizingPower`. -/
lemma nonStabilizingPower_def {n : ℕ} (U : Matrix.unitaryGroup (QubitIdx n) ℂ) :
    nonStabilizingPower U = ((finite_stabilizerStates n).toFinset.card : ℝ)⁻¹ *
      ∑ ρ ∈ (finite_stabilizerStates n).toFinset,
        linearStabilizerEntropy (unitaryConj U ρ) := by rfl

/-- Non-stabilizing power is nonnegative for every unitary: $0 \le \mathcal{M}(U)$. -/
theorem nonStabilizingPower_nonneg {n : ℕ} (U : Matrix.unitaryGroup (QubitIdx n) ℂ) :
    0 ≤ nonStabilizingPower U := by
  rw [nonStabilizingPower_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ρ hρ ↦ ?_)
  exact ((isPureStateMatrix_of_mem_stabilizerStates
    ((finite_stabilizerStates n).mem_toFinset.mp hρ)).unitaryConj U).linearStabilizerEntropy_nonneg

/-- Non-stabilizing power is strictly less than $1$: $\mathcal{M}(U) < 1$. -/
theorem nonStabilizingPower_lt_one {n : ℕ} (U : Matrix.unitaryGroup (QubitIdx n) ℂ) :
    nonStabilizingPower U < 1 := by
  let S := (finite_stabilizerStates n).toFinset
  have hne : S.Nonempty := by
    rcases nonempty_stabilizerStates n with ⟨ρ₀, hρ₀⟩
    exact ⟨ρ₀, (finite_stabilizerStates n).mem_toFinset.mpr hρ₀⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hsum_lt : ∑ ρ ∈ S, linearStabilizerEntropy (unitaryConj U ρ) < ∑ _ρ ∈ S, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun ρ hρ ↦
      ((isPureStateMatrix_of_mem_stabilizerStates
        ((finite_stabilizerStates n).mem_toFinset.mp hρ)).unitaryConj
        U).linearStabilizerEntropy_lt_one
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
  rw [nonStabilizingPower_def, ← inv_mul_cancel₀ hcard_pos.ne']
  exact mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)

private noncomputable def hadamardTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (singlePauli 1 + singlePauli 3)

private lemma hadamardTwo_conjTranspose : hadamardTwoᴴ = hadamardTwo := by
  rw [hadamardTwo, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, singlePauli_conjTranspose,
    singlePauli_conjTranspose, star_inv₀, Complex.star_def, Complex.conj_ofReal]

private lemma mul_star_self_eq_normSq (z : ℂ) :
    z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private lemma hadamardTwo_mul_self : hadamardTwo * hadamardTwo = 1 := by
  have hXZ : singlePauli 1 * singlePauli 3 + singlePauli 3 * singlePauli 1 = 0 := by
    rw [singlePauli_mul_offDiag.2.2.1, singlePauli_mul_offDiag.2.2.2.1, neg_smul, neg_add_cancel]
  have hsq : (singlePauli 1 + singlePauli 3) * (singlePauli 1 + singlePauli 3) =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc _ = singlePauli 1 * singlePauli 1 +
              (singlePauli 1 * singlePauli 3 + singlePauli 3 * singlePauli 1) +
              singlePauli 3 * singlePauli 3 := by noncomm_ring
      _ = 1 + 0 + 1 := by rw [singlePauli_mul_self, singlePauli_mul_self, hXZ]
      _ = _ := by rw [add_zero, two_smul]
  rw [hadamardTwo, smul_mul_smul_comm, inv_sqrt_two_sq, hsq, smul_smul]; norm_num

private lemma hadamardTwo_conj_Z : hadamardTwo * singlePauli 3 * hadamardTwo = singlePauli 1 := by
  have hXZ_neg : singlePauli 1 * singlePauli 3 = -(singlePauli 3 * singlePauli 1) := by
    rw [singlePauli_mul_offDiag.2.2.1, singlePauli_mul_offDiag.2.2.2.1, neg_smul]
  have hXZX : singlePauli 1 * singlePauli 3 * singlePauli 1 = -singlePauli 3 := by
    rw [hXZ_neg, neg_mul, mul_assoc, singlePauli_mul_self, mul_one]
  have hprod : (singlePauli 1 + singlePauli 3) * singlePauli 3 * (singlePauli 1 + singlePauli 3) =
      (2 : ℂ) • singlePauli 1 := by
    calc _ = singlePauli 1 * singlePauli 3 * singlePauli 1 +
              singlePauli 1 * (singlePauli 3 * singlePauli 3) +
              (singlePauli 3 * singlePauli 3) * singlePauli 1 +
              singlePauli 3 * (singlePauli 3 * singlePauli 3) := by noncomm_ring
      _ = -singlePauli 3 + singlePauli 1 + singlePauli 1 + singlePauli 3 := by
            rw [hXZX, singlePauli_mul_self, mul_one, one_mul, mul_one]
      _ = (2 : ℂ) • singlePauli 1 := by rw [two_smul]; abel
  rw [hadamardTwo, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_sq,
    hprod, smul_smul]; norm_num

private lemma hadamardTwo_conj_singlePauli (a : Fin 4) :
    ∃ (s : ℂ) (b : Fin 4), (s = 1 ∨ s = -1) ∧
      hadamardTwo * singlePauli a * hadamardTwoᴴ = s • singlePauli b := by
  rw [hadamardTwo_conjTranspose]
  have hX : hadamardTwo * singlePauli 1 * hadamardTwo = singlePauli 3 := by
    calc _ = (hadamardTwo * hadamardTwo) * singlePauli 3 * (hadamardTwo * hadamardTwo) := by
            rw [← hadamardTwo_conj_Z]; simp only [mul_assoc]
      _ = singlePauli 3 := by rw [hadamardTwo_mul_self, one_mul, mul_one]
  rcases fin4_cases a with rfl | rfl | rfl | rfl
  · exact ⟨1, 0, Or.inl rfl, by rw [singlePauli_zero, mul_one, hadamardTwo_mul_self, one_smul]⟩
  · exact ⟨1, 3, Or.inl rfl, by rwa [one_smul]⟩
  · refine ⟨-1, 2, Or.inr rfl, ?_⟩
    have h2 : singlePauli 2 = (-Complex.I) • (singlePauli 3 * singlePauli 1) := by
      simpa [smul_smul] using (congrArg ((-Complex.I) • ·) singlePauli_mul_offDiag.2.2.2.1).symm
    have hsplit : hadamardTwo * (singlePauli 3 * singlePauli 1) * hadamardTwo =
        (hadamardTwo * singlePauli 3 * hadamardTwo) *
          (hadamardTwo * singlePauli 1 * hadamardTwo) := by
      calc _ = (hadamardTwo * singlePauli 3) * 1 * (singlePauli 1 * hadamardTwo) := by
              simp only [mul_one, mul_assoc]
        _ = _ := by rw [← hadamardTwo_mul_self]; simp only [mul_assoc]
    conv_lhs => rw [h2]
    rw [Matrix.mul_smul, Matrix.smul_mul, hsplit, hadamardTwo_conj_Z, hX,
      singlePauli_mul_offDiag.2.2.1, smul_smul]; simp
  · exact ⟨1, 1, Or.inl rfl, by rw [one_smul]; exact hadamardTwo_conj_Z⟩

/-- Tensor product of Hadamard gates on the qubits marked by `P`. -/
@[nolint defsWithUnderscore]
noncomputable def hadamardOn {n : ℕ} (P : Fin n → Bool) :
    Matrix.unitaryGroup (QubitIdx n) ℂ :=
  ⟨qubitTensorProd (fun i ↦ if P i then hadamardTwo else 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitTensorProd_conjTranspose,
      qubitTensorProd_mul]
    rw [show (fun i ↦ (if P i then hadamardTwo else 1) * (if P i then hadamardTwo else 1)ᴴ) =
      fun _ ↦ 1 from funext fun i ↦ by
        cases P i <;> simp [hadamardTwo_conjTranspose, hadamardTwo_mul_self], qubitTensorProd_one]⟩

/-- Action of `hadamardOn P` on the `|0⟩` basis column. -/
lemma hadamardOn_apply_zero {n : ℕ} (P : Fin n → Bool) (x : QubitIdx n) :
    (hadamardOn P).1 x 0 =
      ∏ i : Fin n, if P i then ((Real.sqrt 2 : ℂ))⁻¹ else (if x i = 0 then 1 else 0) := by
  change qubitTensorProd (fun i ↦ if P i then hadamardTwo else 1) x 0 = _
  rw [qubitTensorProd_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases P i
  · simp [Matrix.one_apply]
  · rcases fin2_cases (x i) with h | h <;> simp [hadamardTwo, h]

/-- Every `hadamardOn P` belongs to the Clifford group. -/
lemma hadamardOn_mem_cliffordGroup {n : ℕ} (P : Fin n → Bool) :
    hadamardOn P ∈ cliffordGroup n := by
  classical
  refine cliffordGroup_of_conj_pauliString fun α ↦ ?_
  choose s_arr b_arr hs_arr hconj_arr using fun a ↦ hadamardTwo_conj_singlePauli a
  refine ⟨∏ i : Fin n, if P i then s_arr (α i) else 1,
    fun i ↦ if P i then b_arr (α i) else α i, ?_, ?_⟩
  · rw [← Finset.prod_pow]; refine Finset.prod_eq_one fun i _ ↦ ?_
    cases P i; · simp
    · rcases hs_arr (α i) with h | h <;> norm_num [h, pow_succ]
  · change qubitTensorProd (fun i ↦ if P i then hadamardTwo else 1) * pauliString α *
        (qubitTensorProd (fun i ↦ if P i then hadamardTwo else 1))ᴴ = _
    rw [qubitTensorProd_conjTranspose, pauliString_def, qubitTensorProd_mul, qubitTensorProd_mul]
    have hsite : (fun i : Fin n ↦ (if P i then hadamardTwo else 1) * singlePauli (α i) *
          (if P i then hadamardTwo else 1)ᴴ) =
        fun i ↦ (if P i then s_arr (α i) else 1) •
          singlePauli (if P i then b_arr (α i) else α i) := funext fun i ↦ by
      cases hP : P i; · simp
      · simpa using hconj_arr (α i)
    rw [hsite, qubitTensorProd_smul]; rfl

/-- Entrywise formula for `unitaryConj U (compBasisState x)`. -/
lemma unitaryConj_compBasisState_entry {n : ℕ}
    (U : Matrix.unitaryGroup (QubitIdx n) ℂ) (x i j : QubitIdx n) :
    unitaryConj U (compBasisState x) i j = U.1 i x * star (U.1 j x) := by
  simp [unitaryConj_def, Matrix.mul_apply, compBasisState_apply, mul_ite, ite_and]

private lemma unitaryConj_compBasisState_eq_of_normSq_one {n : ℕ}
    (V : Matrix.unitaryGroup (QubitIdx n) ℂ) {x y₀ : QubitIdx n}
    (hnsq : Complex.normSq (V.1 y₀ x) = 1) :
    unitaryConj V (compBasisState x) = compBasisState y₀ := by
  have hcol_norm : ∑ y : QubitIdx n, Complex.normSq (V.1 y x) = 1 := by
    have hU : V.1ᴴ * V.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    have he := congrArg Complex.re (congrFun (congrFun hU x) x)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply, Complex.re_sum,
      re_star_mul_self_local] at he
    exact he
  have hcol_other (y : QubitIdx n) (hy : y ≠ y₀) : V.1 y x = 0 := by
    have hrest : ∑ y ∈ Finset.univ.erase y₀, Complex.normSq (V.1 y x) = 0 := by
      linarith [Finset.add_sum_erase Finset.univ (fun y ↦ Complex.normSq (V.1 y x))
        (Finset.mem_univ y₀)]
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      Complex.normSq_nonneg (V.1 z x)).mp hrest y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩))
  ext i j; rw [unitaryConj_compBasisState_entry, compBasisState_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rw [mul_star_self_eq_normSq, hnsq]; simp
  · rcases not_and_or.mp h with hi | hj <;> simp [hcol_other _ (Ne.symm ‹_›)]

private lemma unitaryConj_perm_of_stabilizerStates_inv {n : ℕ}
    {V : Matrix.unitaryGroup (QubitIdx n) ℂ}
    (hVinv : ∀ ρ ∈ stabilizerStates n, unitaryConj V ρ ∈ stabilizerStates n)
    (hV0 : unitaryConj V (compBasisState 0) = compBasisState 0) :
    ∃ π : QubitIdx n ≃ QubitIdx n,
      ∀ x : QubitIdx n, unitaryConj V (compBasisState x) = compBasisState (π x) := by
  have hV00_nsq : Complex.normSq (V.1 0 0) = 1 := by
    have he0 := congrFun (congrFun hV0 0) 0
    rw [unitaryConj_compBasisState_entry, compBasisState_apply, mul_star_self_eq_normSq] at he0
    simpa using he0
  have hV00_star_ne : star (V.1 0 0) ≠ 0 := fun h0 ↦ by
    have h1 := mul_star_self_eq_normSq (V.1 0 0)
    rw [h0, mul_zero, hV00_nsq] at h1; norm_num at h1
  have hV0_col (i : QubitIdx n) (hi : i ≠ 0) : V.1 i 0 = 0 := by
    have he := congrFun (congrFun hV0 i) 0
    rw [unitaryConj_compBasisState_entry, compBasisState_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hi] at he
    exact (mul_eq_zero.mp he).resolve_right hV00_star_ne
  have hV0_row (x : QubitIdx n) (hx : x ≠ 0) : V.1 0 x = 0 := by
    have hU : V.1ᴴ * V.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    have he := congrFun (congrFun hU 0) x
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx.symm,
      Finset.sum_eq_single 0 (fun i _ hi ↦ by
        rw [Matrix.conjTranspose_apply, hV0_col i hi, star_zero, zero_mul]) (by simp),
      Matrix.conjTranspose_apply] at he
    exact (mul_eq_zero.mp he).resolve_left hV00_star_ne
  have hV_perm_exists (x : QubitIdx n) :
      ∃ y : QubitIdx n, unitaryConj V (compBasisState x) = compBasisState y := by
    by_cases hx : x = 0
    · subst hx; exact ⟨0, hV0⟩
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀, x k₀ ≠ 0 := by by_contra! hall; exact hx (funext hall)
      let γ : PauliLabel n := fun j ↦ if x j = 0 then 0 else if j = k₀ then 2 else 1
      let ρx := unitaryConj (cliffordTransvection γ) (compBasisState 0)
      have hρx : ρx ∈ stabilizerStates n :=
        ⟨cliffordTransvection γ, cliffordTransvection_mem_cliffordGroup γ, 0, rfl⟩
      have hPγ0 (a : QubitIdx n) : pauliString γ a 0 = if a = x then Complex.I else 0 := by
        have h1 (j : Fin n) : singlePauli (γ j) (a j) 0 =
            if a j = x j then (if j = k₀ then Complex.I else 1) else 0 := by
          by_cases hjk : j = k₀
          · subst hjk; rcases fin2_cases (a j) with ha | ha <;>
              rcases fin2_cases (x j) with hxj | hxj <;>
              first | exact absurd hxj hk₀ | simp [γ, ha, hxj]
          · rcases fin2_cases (a j) with ha | ha <;> rcases fin2_cases (x j) with hxj | hxj <;>
              simp [γ, ha, hxj, hjk]
        rw [pauliString_apply]; simp only [Pi.zero_apply]; simp_rw [h1]
        split_ifs with hax
        · subst hax; simp
        · obtain ⟨r, hr⟩ : ∃ r, a r ≠ x r := by by_contra! hall; exact hax (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      have hVvec (y : QubitIdx n) : (V.1 * (cliffordTransvection γ).1) y 0 =
          ((Real.sqrt 2 : ℂ))⁻¹ * (V.1 y 0 - V.1 y x) := by
        have hcol (a : QubitIdx n) : (cliffordTransvection γ).1 a 0 = ((Real.sqrt 2 : ℂ))⁻¹ *
            ((if a = 0 then (1 : ℂ) else 0) - (if a = x then 1 else 0)) := by
          rw [coe_cliffordTransvection, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hPγ0 a]
          congr 1; by_cases ha0 : a = 0 <;> by_cases hax : a = x <;>
            simp [ha0, hax, eq_comm, sub_eq_add_neg, hx]
        rw [Matrix.mul_apply]; simp_rw [hcol, ← mul_assoc, mul_sub, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ← mul_sub]; ring
      have hτdiag (y : QubitIdx n) : unitaryConj V ρx y y =
          (2 : ℂ)⁻¹ * ((Complex.normSq (V.1 y 0 - V.1 y x) : ℝ) : ℂ) := by
        rw [show unitaryConj V ρx = unitaryConj (V * cliffordTransvection γ) (compBasisState 0)
          from (unitaryConj_mul_eq V (cliffordTransvection γ) (compBasisState 0)).symm,
          unitaryConj_compBasisState_entry]
        change (V.1 * (cliffordTransvection γ).1) y 0 *
          star ((V.1 * (cliffordTransvection γ).1) y 0) = _
        rw [hVvec y, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
          mul_mul_mul_comm, inv_sqrt_two_sq, ← Complex.star_def, mul_star_self_eq_normSq]
      have hτ0 : unitaryConj V ρx 0 0 = (2 : ℂ)⁻¹ := by
        rw [hτdiag 0, hV0_row x hx, sub_zero, hV00_nsq]; simp
      obtain ⟨H₀, _, _, _, _, hdiag⟩ := stabilizerState_diag_subgroup (hVinv ρx hρx)
      have hdiag_cases (y : QubitIdx n) :
          unitaryConj V ρx y y = (2 : ℂ)⁻¹ ∨ unitaryConj V ρx y y = 0 := by
        have h0_eq : ((2 : ℂ) ^ n)⁻¹ * (H₀.card : ℂ) = (2 : ℂ)⁻¹ := by
          have hd0 := hdiag 0; rw [hτ0] at hd0
          split_ifs at hd0
          · exact hd0.symm
          · exfalso; norm_num at hd0
        have hdy := hdiag y; split_ifs at hdy
        · left; rwa [h0_eq] at hdy
        · right; exact hdy
      have hτ_ne0_sum : ∑ y ∈ Finset.univ.filter (· ≠ 0), unitaryConj V ρx y y = (2 : ℂ)⁻¹ := by
        have htot := ((isPureStateMatrix_of_mem_stabilizerStates hρx).unitaryConj V).2.2
        simp only [Matrix.trace, Matrix.diag_apply] at htot
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = (0 : QubitIdx n)),
          show Finset.univ.filter (· = (0 : QubitIdx n)) = {0} by ext y; simp,
          Finset.sum_singleton, hτ0] at htot
        rw [eq_sub_of_add_eq' htot]; norm_num
      obtain ⟨y₀, hy₀, hτy₀⟩ : ∃ y₀ ≠ 0, unitaryConj V ρx y₀ y₀ = (2 : ℂ)⁻¹ := by
        by_contra! hall
        have h0sum : ∑ y ∈ Finset.univ.filter (· ≠ 0), unitaryConj V ρx y y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ (hdiag_cases y).resolve_left
            (hall y (Finset.mem_filter.mp hy).2)
        rw [h0sum] at hτ_ne0_sum; norm_num at hτ_ne0_sum
      rw [hτdiag y₀, hV0_col y₀ hy₀, zero_sub, Complex.normSq_neg] at hτy₀
      have hnsq1 : Complex.normSq (V.1 y₀ x) = 1 := by
        have h2m := congrArg (2 * ·) hτy₀; rw [← mul_assoc] at h2m; norm_num at h2m
        exact_mod_cast h2m
      exact ⟨y₀, unitaryConj_compBasisState_eq_of_normSq_one V hnsq1⟩
  choose π₀ hπ₀ using hV_perm_exists
  have hπ₀_inj : Function.Injective π₀ := fun x₁ x₂ heq ↦ by
    have h2 := congrArg (unitaryConj V⁻¹) ((hπ₀ x₁).trans (by rw [heq, ← hπ₀ x₂]))
    rw [unitaryConj_inv_eq, unitaryConj_inv_eq] at h2
    by_contra hne
    simpa [compBasisState_apply, Ne.symm hne] using congrFun (congrFun h2 x₁) x₁
  exact ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hπ₀_inj), hπ₀⟩

private lemma conj_Z_pauli_of_stabilizerStates_inv {n : ℕ}
    (W : Matrix.unitaryGroup (QubitIdx n) ℂ)
    (hWinv : ∀ ρ ∈ stabilizerStates n, unitaryConj W ρ ∈ stabilizerStates n) (k : Fin n) :
    isPauliGroupElem (unitaryConj W (pauliString (Function.update 0 k 3))) := by
  obtain ⟨C₁, hC₁, x₁, hW0⟩ := hWinv (compBasisState 0) (compBasisState_mem_stabilizerStates 0)
  let X₁ : Matrix.unitaryGroup (QubitIdx n) ℂ :=
    ⟨pauliString (fun i ↦ if x₁ i = 0 then 0 else 1), pauliString_mem_unitaryGroup _⟩
  have hX₁0 : unitaryConj X₁ (compBasisState 0) = compBasisState x₁ := by
    have h1 (z b : Fin 2) : singlePauli (if b = 0 then 0 else 1) z 0 = if z = b then 1 else 0 := by
      fin_cases z <;> fin_cases b <;> simp
    have hcol (z : QubitIdx n) : X₁.1 z 0 = if z = x₁ then 1 else 0 := by
      change pauliString (fun i ↦ if x₁ i = 0 then 0 else 1) z 0 = _
      rw [pauliString_apply]; simp only [Pi.zero_apply]; simp_rw [h1]
      simp [Fintype.prod_boole, ← funext_iff]
    ext i j; rw [unitaryConj_compBasisState_entry, compBasisState_apply, hcol i, hcol j]
    by_cases hi : x₁ = i <;> by_cases hj : x₁ = j <;> simp [hi, hj, eq_comm]
  let C := C₁ * X₁
  have hC : C ∈ cliffordGroup n := (cliffordGroup n).mul_mem hC₁ (pauliString_mem_cliffordGroup _)
  let V := C⁻¹ * W
  have hVinv : ∀ ρ ∈ stabilizerStates n, unitaryConj V ρ ∈ stabilizerStates n := fun ρ hρ ↦ by
    rw [unitaryConj_mul_eq]
    exact (unitaryConj_mem_stabilizerStates_iff ((cliffordGroup n).inv_mem hC) _).mpr (hWinv ρ hρ)
  have hV0 : unitaryConj V (compBasisState 0) = compBasisState 0 := by
    have hW0_C : unitaryConj W (compBasisState 0) = unitaryConj C (compBasisState 0) := by
      rw [hW0, ← unitaryConj_def C₁, ← hX₁0, ← unitaryConj_mul_eq]
    rw [unitaryConj_mul_eq, hW0_C, unitaryConj_inv_eq]
  obtain ⟨π, hπ⟩ := unitaryConj_perm_of_stabilizerStates_inv hVinv hV0
  have hV_col_zero (y a : QubitIdx n) (hy : a ≠ π.symm y) : V.1 y a = 0 := by
    have hπa : π a ≠ y := fun h ↦ hy (by rw [← h, π.symm_apply_apply])
    have he := congrFun (congrFun (hπ a) y) y
    rw [unitaryConj_compBasisState_entry, compBasisState_apply] at he
    change _ = if π a = y ∧ π a = y then (1 : ℂ) else 0 at he
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hπa, mul_star_self_eq_normSq] at he
    exact Complex.normSq_eq_zero.mp (by exact_mod_cast he)
  have hV_col_norm (y : QubitIdx n) : V.1 y (π.symm y) * star (V.1 y (π.symm y)) = 1 := by
    have he := congrFun (congrFun (hπ (π.symm y)) y) y
    simpa [unitaryConj_compBasisState_entry, compBasisState_apply, π.apply_symm_apply] using he
  have hV_conj_diag (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (y z : QubitIdx n) :
      unitaryConj V M y z =
        V.1 y (π.symm y) * M (π.symm y) (π.symm z) * star (V.1 z (π.symm z)) := by
    simp only [unitaryConj_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (π.symm z) (fun b _ hb ↦ by
          rw [hV_col_zero z b hb, star_zero, mul_zero]) (by simp),
      Finset.sum_eq_single (π.symm y) (fun a _ ha ↦ by
          rw [hV_col_zero y a ha, zero_mul]) (by simp)]
  have hV_conj_diag_yy (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) (y : QubitIdx n) :
      unitaryConj V M y y = M (π.symm y) (π.symm y) := by
    rw [hV_conj_diag, mul_assoc, mul_comm (M _ _), ← mul_assoc, hV_col_norm y, one_mul]
  let σk := unitaryConj (hadamardOn (fun i ↦ decide (i ≠ k))) (compBasisState 0)
  have hσk : σk ∈ stabilizerStates n :=
    ⟨hadamardOn (fun i ↦ decide (i ≠ k)), hadamardOn_mem_cliffordGroup _, 0, rfl⟩
  have hτk_diag (y : QubitIdx n) :
      unitaryConj V σk y y = if (π.symm y) k = 0 then ((2 : ℂ) ^ (n - 1))⁻¹ else 0 := by
    dsimp only [σk]
    rw [hV_conj_diag_yy, unitaryConj_compBasisState_entry, hadamardOn_apply_zero,
      star_prod, ← Finset.prod_mul_distrib]
    have hsite (i : Fin n) :
        (if decide (i ≠ k) then ((Real.sqrt 2 : ℂ))⁻¹
          else if π.symm y i = (0 : Fin 2) then (1 : ℂ) else 0) *
        star (if decide (i ≠ k) then ((Real.sqrt 2 : ℂ))⁻¹
          else if π.symm y i = (0 : Fin 2) then (1 : ℂ) else 0) =
        if i = k then (if π.symm y k = 0 then (1 : ℂ) else 0) else (2 : ℂ)⁻¹ := by
      by_cases hik : i = k
      · subst hik; rcases fin2_cases (π.symm y i) with h | h <;> simp [h]
      · simp [hik, star_inv₀, Complex.conj_ofReal, inv_sqrt_two_sq]
    simp_rw [hsite]
    by_cases hak : π.symm y k = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hak h,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte, hak, one_mul]
      rw [Finset.prod_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, inv_pow]
    · simp only [hak, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  obtain ⟨H₀, s₀, hH₀_spec, _, hs0, hτk_spec⟩ := stabilizerState_diag_subgroup (hVinv σk hσk)
  have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (Fin.pos k)]
  have hH₀_card : H₀.card = 2 := by
    have h0 := hτk_spec (π 0)
    rw [hτk_diag, π.symm_apply_apply, Pi.zero_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
    split_ifs at h0 with hif
    · have hm := congrArg ((2 : ℂ) ^ n * ·) h0
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul, hpow, mul_assoc,
        mul_comm (2 : ℂ), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul] at hm
      exact_mod_cast hm.symm
    · exfalso; exact inv_ne_zero (pow_ne_zero _ (by norm_num)) h0
  obtain ⟨β, hβH₀, hβ0⟩ : ∃ β ∈ H₀, β ≠ 0 := by
    by_contra! hall
    have hle : H₀.card ≤ 1 :=
      (Finset.card_le_card fun α hα ↦ Finset.mem_singleton.mpr (hall α hα)).trans (by simp)
    omega
  have hH₀_eq : H₀ = {0, β} := (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                   rcases hx with rfl | rfl <;> assumption)
    (by rw [hH₀_card, Finset.card_pair (Ne.symm hβ0)])).symm
  have hsign_eq (y : QubitIdx n) :
      (if (π.symm y) k = 0 then (1 : ℂ) else -1) = s₀ β * pauliString β y y := by
    have hif_iff : (∀ α ∈ H₀, s₀ α * pauliString α y y = 1) ↔ s₀ β * pauliString β y y = 1 := by
      rw [hH₀_eq]; simp [hs0]
    have hpm : s₀ β * pauliString β y y = 1 ∨ s₀ β * pauliString β y y = -1 := by
      have hpd := prod_pm_one fun i ↦ singlePauli_diag_pm_one ((hH₀_spec β hβH₀).1 i) (y i)
      rcases (hH₀_spec β hβH₀).2 with h1' | h1' <;> rcases hpd with h2 | h2 <;> simp [h1', h2]
    have hrhs : (2 : ℂ) ^ n * unitaryConj V σk y y - 1 = s₀ β * pauliString β y y := by
      rw [hτk_spec y]; split_ifs with hif
      · rw [hH₀_card, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul,
          hif_iff.mp hif]; norm_num
      · rw [mul_zero, zero_sub]; exact (hpm.resolve_left (mt hif_iff.mpr hif)).symm
    have hlhs : (2 : ℂ) ^ n * unitaryConj V σk y y - 1 =
        if (π.symm y) k = 0 then (1 : ℂ) else -1 := by
      rw [hτk_diag y]; split_ifs
      · rw [hpow, mul_assoc, mul_comm (2 : ℂ), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]; norm_num
      · norm_num
    rw [← hlhs, hrhs]
  have hV_Z : unitaryConj V (pauliString (Function.update 0 k 3)) = s₀ β • pauliString β := by
    ext y z; by_cases hyz : y = z
    · subst hyz
      have hZa : pauliString (Function.update 0 k 3) (π.symm y) (π.symm y) =
          if (π.symm y) k = 0 then 1 else -1 := by
        rw [pauliString_apply, Finset.prod_eq_single k (fun i _ hi ↦ by simp [hi]) (by simp),
          Function.update_self, singlePauli_diag_eq]
        rcases fin2_cases ((π.symm y) k) with h | h <;> simp [h]
      rw [hV_conj_diag_yy, Matrix.smul_apply, smul_eq_mul, hZa, hsign_eq y]
    · have hZa : ∀ i, Function.update (0 : PauliLabel n) k 3 i = 0 ∨
          Function.update (0 : PauliLabel n) k 3 i = 3 := fun i ↦ by
        by_cases hik : i = k <;> simp [hik]
      rw [hV_conj_diag, pauliString_offDiag_zero hZa (fun h ↦ hyz (π.symm.injective h)),
        mul_zero, zero_mul, Matrix.smul_apply, smul_eq_mul,
        pauliString_offDiag_zero (hH₀_spec β hβH₀).1 hyz, mul_zero]
  have hVZ_mem : isPauliGroupElem (unitaryConj V (pauliString (Function.update 0 k 3))) := by
    rw [hV_Z]; refine ⟨s₀ β, β, ?_, rfl⟩
    rcases (hH₀_spec β hβH₀).2 with h | h <;> rw [h] <;> norm_num [pow_succ]
  rw [show unitaryConj W (pauliString (Function.update 0 k 3)) =
      unitaryConj C (unitaryConj V (pauliString (Function.update 0 k 3))) by
    rw [← unitaryConj_mul_eq, show C * V = W from by simp [V, ← mul_assoc]]]
  exact (hC _).mp hVZ_mem

private lemma mem_cliffordGroup_of_stabilizerStates_invariant {n : ℕ}
    {U : Matrix.unitaryGroup (QubitIdx n) ℂ}
    (hinv : ∀ ρ ∈ stabilizerStates n, unitaryConj U ρ ∈ stabilizerStates n) :
    U ∈ cliffordGroup n := by
  have hZ := conj_Z_pauli_of_stabilizerStates_inv U hinv
  have hX (k : Fin n) : isPauliGroupElem (unitaryConj U (pauliString (Function.update 0 k 1))) := by
    let H_all : Matrix.unitaryGroup (QubitIdx n) ℂ := hadamardOn (n := n) (fun _ ↦ true)
    have hH_all : H_all ∈ cliffordGroup n := hadamardOn_mem_cliffordGroup _
    have hUH_inv : ∀ ρ ∈ stabilizerStates n, unitaryConj (U * H_all) ρ ∈ stabilizerStates n :=
      fun ρ hρ ↦ by
        rw [unitaryConj_mul_eq]
        exact hinv _ ((unitaryConj_mem_stabilizerStates_iff hH_all ρ).mpr hρ)
    have hHZ : unitaryConj H_all (pauliString (Function.update 0 k 3)) =
        pauliString (Function.update 0 k 1) := by
      simp only [unitaryConj_def, H_all, hadamardOn, qubitTensorProd_conjTranspose, pauliString_def,
        qubitTensorProd_mul]
      congr 1; funext i; by_cases hik : i = k
      · subst hik; simp only [Function.update_self, ↓reduceIte, hadamardTwo_conjTranspose]
        exact hadamardTwo_conj_Z
      · simp [hik, hadamardTwo_conjTranspose, hadamardTwo_mul_self]
    rw [← hHZ, ← unitaryConj_mul_eq]
    exact conj_Z_pauli_of_stabilizerStates_inv (U * H_all) hUH_inv k
  refine cliffordGroup_of_conj_pauliString fun α ↦ ?_
  let restrict : Finset (Fin n) → PauliLabel n := fun s i ↦ if i ∈ s then α i else 0
  have hsub (s : Finset (Fin n)) :
      isPauliGroupElem (unitaryConj U (pauliString (restrict s))) := by
    induction s using Finset.induction with
    | empty =>
      rw [show restrict ∅ = 0 from by ext i; simp [restrict], pauliString_zero, unitaryConj_def,
        show U.1 * 1 * U.1ᴴ = 1 from by
          rw [mul_one]
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2]
      exact isPauliGroupElem_one
    | @insert k s hks ih =>
      have hsplit : pauliString (restrict (insert k s)) =
          pauliString (Function.update 0 k (α k)) * pauliString (restrict s) := by
        rw [pauliString_def, pauliString_def, pauliString_def, qubitTensorProd_mul]
        congr 1; funext i; by_cases hik : i = k
        · subst hik; simp [restrict, hks]
        · by_cases his : i ∈ s <;> simp [restrict, hik, his]
      rw [hsplit, unitaryConj_mul_mat]
      have hsingle :
          isPauliGroupElem (unitaryConj U (pauliString (Function.update 0 k (α k)))) := by
        rcases fin4_cases (α k) with ha | ha | ha | ha <;> rw [ha]
        · rw [show Function.update (0 : PauliLabel n) k 0 = 0 from by
              ext i; by_cases hi : i = k <;> simp [hi], pauliString_zero, unitaryConj_def,
            show U.1 * 1 * U.1ᴴ = 1 from by
              rw [mul_one]; simpa [Matrix.star_eq_conjTranspose] using
                Matrix.mem_unitaryGroup_iff.mp U.2]
          exact isPauliGroupElem_one
        · exact hX k
        · have h2eq : pauliString (Function.update (0 : PauliLabel n) k 2) =
              Complex.I • (pauliString (Function.update (0 : PauliLabel n) k 1) *
                pauliString (Function.update (0 : PauliLabel n) k 3)) := by
            rw [pauliString_def, pauliString_def, pauliString_def, qubitTensorProd_mul]
            have hsite : (fun i : Fin n ↦ singlePauli (Function.update (0 : PauliLabel n) k 1 i) *
                  singlePauli (Function.update (0 : PauliLabel n) k 3 i)) =
                fun i ↦ (if i = k then (-Complex.I) else 1) •
                  singlePauli (Function.update (0 : PauliLabel n) k 2 i) := funext fun i ↦ by
              by_cases hi : i = k
              · subst hi; simp only [Function.update_self, ↓reduceIte]
                exact singlePauli_mul_offDiag.2.2.1
              · simp [hi]
            rw [hsite, qubitTensorProd_smul, Finset.prod_ite_eq']
            simp [smul_smul]
          rw [h2eq, unitaryConj_smul_eq, unitaryConj_mul_mat]
          exact isPauliGroupElem_smul_local (by norm_num [pow_succ])
            (isPauliGroupElem_mul (hX k) (hZ k))
        · exact hZ k
      exact isPauliGroupElem_mul hsingle ih
  simpa [restrict] using hsub Finset.univ

/-- A unitary preserves the set of pure stabilizer states $\mathrm{STAB}$ if and only if it belongs
to the Clifford group $\mathcal{C}(2^n)$ (Section 2.2):
$U \in \mathcal{C}(2^n) \iff \forall \rho \in \mathrm{STAB},\; U \rho U^\dagger \in
\mathrm{STAB}$. -/
theorem unitary_mem_cliffordGroup_iff_stabilizerStates_invariant {n : ℕ}
    (U : Matrix.unitaryGroup (QubitIdx n) ℂ) :
    U ∈ cliffordGroup n ↔
      ∀ ρ ∈ stabilizerStates n, unitaryConj U ρ ∈ stabilizerStates n :=
  ⟨fun hC ρ hρ ↦ (unitaryConj_mem_stabilizerStates_iff hC ρ).mpr hρ,
    mem_cliffordGroup_of_stabilizerStates_invariant⟩

/-- Monotonicity (non-increase) of linear stabilizer entropy under any free unitary operation
preserving $\mathrm{STAB}$ (Section 2.2(ii), line 284):
$M_{\mathrm{lin}}(U \rho U^\dagger) \le M_{\mathrm{lin}}(\rho)$. -/
theorem linearStabilizerEntropy_le_of_stabilizerStates_invariant {n : ℕ}
    {U : Matrix.unitaryGroup (QubitIdx n) ℂ}
    (hU : ∀ σ ∈ stabilizerStates n, unitaryConj U σ ∈ stabilizerStates n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    linearStabilizerEntropy (unitaryConj U ρ) ≤ linearStabilizerEntropy ρ :=
  (linearStabilizerEntropy_cliffordConj
    ((unitary_mem_cliffordGroup_iff_stabilizerStates_invariant U).mpr hU) ρ).le

/-- Monotonicity (non-increase) of 2-stabilizer Rényi entropy under any free unitary operation
preserving $\mathrm{STAB}$ (Section 2.2(ii), line 284):
$M_2(U \rho U^\dagger) \le M_2(\rho)$. -/
theorem stabilizerRenyi2_le_of_stabilizerStates_invariant {n : ℕ}
    {U : Matrix.unitaryGroup (QubitIdx n) ℂ}
    (hU : ∀ σ ∈ stabilizerStates n, unitaryConj U σ ∈ stabilizerStates n)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    stabilizerRenyi2 (unitaryConj U ρ) ≤ stabilizerRenyi2 ρ :=
  (stabilizerRenyi2_cliffordConj
    ((unitary_mem_cliffordGroup_iff_stabilizerStates_invariant U).mpr hU) ρ).le

/-- A unitary has zero non-stabilizing power if and only if it belongs to the Clifford group
(Section 4, Eq. 25): $\mathcal{M}(U) = 0 \iff U \in \mathcal{C}(2^n)$. -/
theorem nonStabilizingPower_eq_zero_iff_mem_cliffordGroup {n : ℕ}
    (U : Matrix.unitaryGroup (QubitIdx n) ℂ) :
    nonStabilizingPower U = 0 ↔ U ∈ cliffordGroup n := by
  let S := (finite_stabilizerStates n).toFinset
  have hne : S.Nonempty := by
    rcases nonempty_stabilizerStates n with ⟨ρ₀, hρ₀⟩
    exact ⟨ρ₀, (finite_stabilizerStates n).mem_toFinset.mpr hρ₀⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  constructor
  · intro h0
    rw [nonStabilizingPower_def, mul_eq_zero] at h0
    have hsum0 : ∑ ρ ∈ S, linearStabilizerEntropy (unitaryConj U ρ) = 0 :=
      h0.resolve_left (inv_ne_zero hcard_pos.ne')
    have hmem0 : ∀ ρ ∈ S, linearStabilizerEntropy (unitaryConj U ρ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ρ hρ ↦
        ((isPureStateMatrix_of_mem_stabilizerStates
          ((finite_stabilizerStates n).mem_toFinset.mp hρ)).unitaryConj
          U).linearStabilizerEntropy_nonneg).mp hsum0
    refine mem_cliffordGroup_of_stabilizerStates_invariant fun ρ hρ ↦ ?_
    exact (linearStabilizerEntropy_eq_zero_iff
      ((isPureStateMatrix_of_mem_stabilizerStates hρ).unitaryConj U)).mp
      (hmem0 ρ ((finite_stabilizerStates n).mem_toFinset.mpr hρ))
  · intro hC
    rw [nonStabilizingPower_def]
    have hsum0 : ∑ ρ ∈ S, linearStabilizerEntropy (unitaryConj U ρ) = 0 :=
      Finset.sum_eq_zero fun ρ hρ ↦
        linearStabilizerEntropy_eq_zero_of_mem_stabilizerStates
          ((unitaryConj_mem_stabilizerStates_iff hC ρ).mpr
            ((finite_stabilizerStates n).mem_toFinset.mp hρ))
    rw [hsum0, mul_zero]

/-! ### Part 4: Clifford Compactness, Anti-Flatness Identity (Eq. 45), and Reachability -/

/-- The $n$-qubit Clifford group $\mathcal{C}(2^n)$ is closed inside $\mathrm{U}(2^n)$. -/
theorem isClosed_cliffordGroup (n : ℕ) :
    IsClosed (cliffordGroup n : Set (Matrix.unitaryGroup (QubitIdx n) ℂ)) := by
  let S_fin : Finset (Matrix (QubitIdx n) (QubitIdx n) ℂ) :=
    Finset.univ.image fun p : Fin 4 × PauliLabel n ↦ (Complex.I ^ (p.1 : ℕ)) • pauliString p.2
  have hS_closed : IsClosed (S_fin : Set (Matrix (QubitIdx n) (QubitIdx n) ℂ)) :=
    S_fin.finite_toSet.isClosed
  have hmem_iff (M : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
      isPauliGroupElem M ↔ M ∈ (S_fin : Set _) := by
    constructor
    · rintro ⟨ω, α, hω, rfl⟩
      have hfac : (ω - 1) * (ω + 1) * (ω - Complex.I) * (ω + Complex.I) = 0 := by
        calc _ = (ω ^ 2 - 1) * (ω ^ 2 - Complex.I ^ 2) := by ring
          _ = ω ^ 4 - 1 := by rw [Complex.I_sq]; ring
          _ = 0 := sub_eq_zero.mpr hω
      have hcases : ω = 1 ∨ ω = -1 ∨ ω = Complex.I ∨ ω = -Complex.I := by
        rcases mul_eq_zero.mp hfac with h123 | h4
        · rcases mul_eq_zero.mp h123 with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
        · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S_fin, Prod.exists]
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨0, α, by simp⟩
      · exact ⟨2, α, by simp⟩
      · exact ⟨1, α, by simp⟩
      · exact ⟨⟨3, by decide⟩, α, by norm_num [pow_succ]⟩
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S_fin, Prod.exists]
      rintro ⟨k, α, rfl⟩
      refine ⟨Complex.I ^ (k : ℕ), α, ?_, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, show Complex.I ^ 4 = 1 by norm_num [pow_succ], one_pow]
  have heq : (cliffordGroup n : Set (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      ⋂ α : PauliLabel n, (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
        (U : Matrix (QubitIdx n) (QubitIdx n) ℂ) * pauliString α *
          (U : Matrix (QubitIdx n) (QubitIdx n) ℂ)ᴴ) ⁻¹' (S_fin : Set _) := by
    ext U; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hU α
      exact Finset.mem_coe.mp
        ((hmem_iff _).mp ((hU (pauliString α)).mp (isPauliGroupElem_pauliString α)))
    · intro hU; exact cliffordGroup_of_conj_pauliString fun α ↦ (hmem_iff _).mpr (hU α)
  rw [heq]
  exact isClosed_iInter fun α ↦ hS_closed.preimage
    ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose)

/-- The $n$-qubit Clifford group $\mathcal{C}(2^n)$ is a compact topological group. -/
instance instCompactSpaceCliffordGroup (n : ℕ) : CompactSpace (cliffordGroup n) :=
  isCompact_iff_compactSpace.mp (isClosed_cliffordGroup n).isCompact

end Papers.arxiv_2501_19261
