module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.Impossibility
public import Papers.arxiv_2509_00165.HypersurfaceRegions2

import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.FinCases

/-!
# Source Statement Discrepancies and Genuine-Carrier Counterexamples

Counterexamples on genuine Lotka–Volterra and Grassmannian carriers (satisfying every standing
assumption of `arXiv:2509.00165`, `main_update.tex`: `b_{ii} > 0`, all `a_i, b_{ij} ≠ 0`,
`det(B) > 0`, `x_* > 0`, and Hurwitz stability where applicable) for five statement discrepancies
in compiled `main_update.tex`:

1. **Example 1.1 (`ex:n2`, L200)**: writes `tr(-diag(x̃_*) B) > 0` instead of `< 0`
   (repaired by `feasibleStable_fin_two_iff` in `Basic.lean`).
2. **Equations (15)–(16) (`eq:pluckerMinorRelation`, `eq:stability_plucker_global`, L421–428)**:
   swaps `I` and `Iᶜ` in the Plücker minor identity and characteristic-polynomial expansion
   (repaired by `pluckerCoord_paramMatrix_mixedBasis` and
   `charpoly_jacobian_coeff_eq_sum_pluckerCoord` in `Grassmannian.lean`).
3. **Theorem 3.1 (`prop:toalgebraicGrassmannian`, L442–451) & Definition 3.2 (Eq. (18)
   `eq:partialsign`, L479–485)**:
   (a) omits `(-1)^(n - i)` in Item 1 and Eq. (18), making literal Items 1–2 inconsistent on the
   all-positive `n = 2` stratum; (b) Item 3 stability depends on the lifted pair `(L, a)` rather
   than on `L ∈ Gr(n, 2n)` alone (repaired by `exists_mem_feasibleStableStratum_iff_grassmannian`
   in `Grassmannian.lean`).
4. **Example 3.5 (`ex:n_3Continued`, L617 & L628)**:
   (a) L617 infers `χ_{156} = +`, `χ_{246} = -` from `χ_{456} = +`, whereas every `(a, B)`
   realizing `obligateMutualism3` with `det(B) > 0` has `p_{156} < 0` and `p_{246} > 0`;
   (b) L628 prints `b_{11} b_{22}` in the `a₃`-coefficient of the second feasibility sum instead of
   `b_{11} b_{23}` (repaired by `example3_5_feasibility_identities` in `Impossibility.lean`).
5. **Section 6, Table 1 (`table:2by 2`, L1147–1165)**:
   The `n = 2` row totals (`10, 2, 3, 3, 8, 2, 4, 3, 10, 3`, summing to `72` regions), `(F, S)`
   column (`8`), `[-,-,-,-]` (`2`), `32` non-`(F, S)` regions on realizable patterns, and
   `[+,+,+,+]` (`(1, 0, 2, 7)`) all match the arrangement `Arrangement2`, whereas five rows contain
   inner-column discrepancies—most visibly `[-,-,+,-]` / `[-,-,-,+]` (L1165), which prints
   `(0, 1, 1, 1)` even though `F₁ > 0 ∧ F₂ > 0` is algebraically empty there (`(0, 0, 1, 2)`),
   plus `(S, not F)` counts in L1151, L1153, L1161, L1163 (repaired by `table1_exact_counts2` in
   `HypersurfaceRegions2.lean`).

## Main declarations

- **Erratum 1**: `erratum_ex1_1_universal_trace_neg`, `erratum1Pattern`, `erratum1A`, `erratum1B`,
  `erratum1_mem`, `erratum1_trace_neg`, `erratum1_not_trace_pos`.
- **Erratum 2**: `literalEq15RHS`, `literalEq16RHS`, `erratum2A`, `erratum2B`, `erratum2_mem`,
  `erratum2_eq15_counterexample_empty`, `erratum2_eq15_counterexample_singleton`,
  `erratum2_eq16_counterexample_zero`, `erratum2_eq16_counterexample_one`.
- **Erratum 3**: `erratum3a_singleReplace_sign_mismatch`,
  `erratum3a_literal_item1_item2_inconsistent`, `erratum3bPattern`, `erratum3bA₁`, `erratum3bB₁`,
  `erratum3bA₂`, `erratum3bB₂`, `erratum3bA₁_ne_zero`, `erratum3bA₂_ne_zero`,
  `erratum3b_same_paramMatrix_row_scaling`, `erratum3b_same_ecologicalSubspace`,
  `erratum3b_same_oriented_plucker`, `erratum3b_first_mem`, `erratum3b_second_feasible_unstable`,
  `erratum3b_second_notMem`.
- **Erratum 4**: `erratum4A`, `erratum4B`, `erratum4a_witness`, `erratum4a_repaired_signs`,
  `erratum4b_feasibility2_literal_mismatch`.
- **Erratum 5**: `erratum5_mmpm_never_feasible`, `erratum5_mmmp_never_feasible`,
  `erratum5_mmpm_arrangement2_no_feasible`, `erratum5_pppm_notF_S_witness`,
  `erratum5_pmpm_notF_S_witness`, `erratum5_pmmp_notF_S_witness`,
  `erratum5_mmpm_notF_S_witness`, `erratum5_mmpp_two_notF_S_witnesses`.
-/

public section

namespace Papers.arxiv_2509_00165

open Matrix Polynomial

private lemma steadyState_eq_of_mulVec {n : ℕ} {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hB : IsUnit B.det) (hx : IsFeasible x) (hBx : B.mulVec x = a) :
    steadyState a B = x := by
  have h0 : lvVectorField a B x = 0 := by
    rw [lvVectorField_eq_diagonal_mulVec, hBx, sub_self, Matrix.mulVec_zero]
  exact (eq_steadyState_of_lvVectorField_eq_zero_of_isFeasible hB hx h0).symm

/-! ### 1. Erratum 1: Trace Sign in the Two-Species Criterion (`ex:n2`, L200) -/

section Erratum1

/-- Universal refutation of `tr(-diag(x̃_*) B) > 0`: every `(a, B) ∈ S_2(σ)` has
`(adjJacobian a B).trace < 0` (repaired by `feasibleStable_fin_two_iff`). -/
theorem erratum_ex1_1_universal_trace_neg {σ : EcologySignPattern 2}
    {a : Fin 2 → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hmem : (a, B) ∈ feasibleStableStratum σ) : (adjJacobian a B).trace < 0 :=
  ((mem_feasibleStableStratum_iff_hurwitzStable σ a B).mp hmem).2.2.trace_neg

/-- All-positive `n = 2` sign pattern (`a_i > 0`, `b_{ij} > 0`, in particular `b_{ii} > 0`). -/
@[expose] def erratum1Pattern : EcologySignPattern 2 := ⟨fun _ ↦ 1, fun _ _ ↦ 1⟩

/-- Growth-rate vector `a = (3, 3)` for the `n = 2` trace-sign witness. -/
@[expose] def erratum1A : Fin 2 → ℝ := ![3, 3]

/-- Interaction matrix `B = [[2, 1], [1, 2]]` (`det B = 3 > 0`, `b_{ii} = 2 > 0`). -/
@[expose] def erratum1B : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]

/-- `(erratum1A, erratum1B)` belongs to `feasibleStableStratum erratum1Pattern`. -/
theorem erratum1_mem : (erratum1A, erratum1B) ∈ feasibleStableStratum erratum1Pattern := by
  rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos,
    feasibleStable_fin_two_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [erratum1Pattern, erratum1A],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [erratum1Pattern, erratum1B]⟩,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [erratum1A, erratum1B]

/-- Explicit trace evaluation `(adjJacobian erratum1A erratum1B).trace = -12 < 0`. -/
theorem erratum1_trace_neg : (adjJacobian erratum1A erratum1B).trace = -12 := by
  have hdet : erratum1B.det = 3 := by rw [Matrix.det_fin_two]; norm_num [erratum1B]
  have hB : IsUnit erratum1B.det := by rw [hdet]; norm_num
  have hBx : erratum1B.mulVec ![1, 1] = erratum1A := by
    ext i; fin_cases i <;>
      simp [erratum1A, erratum1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hx := steadyState_eq_of_mulVec hB (fun i ↦ by fin_cases i <;> norm_num) hBx
  rw [adjJacobian_eq_det_smul_jacobian erratum1A hB, Matrix.trace_smul, smul_eq_mul, hdet, hx,
    Matrix.trace_fin_two, jacobian_apply, jacobian_apply]; norm_num [erratum1B]

/-- On `(erratum1A, erratum1B)`, `tr(-diag(x̃_*) B) > 0` fails while `det(B) > 0` holds. -/
theorem erratum1_not_trace_pos :
    ¬ (0 < (adjJacobian erratum1A erratum1B).trace) ∧ 0 < erratum1B.det :=
  ⟨by rw [erratum1_trace_neg]; norm_num, mem_feasibleStableStratum_det_pos erratum1_mem⟩

end Erratum1

/-! ### 2. Erratum 2: Complement Swap in Equations (15)–(16) (L421–428) -/

section Erratum2

/-- Swapped right-hand side `(-1)^{π(I)} (∏_{j ∈ Iᶜ} a_j) det(B_{Iᶜ})` for `p_{[Iᶜ, n + I]}`
(using `det(B_{Iᶜ})` instead of `det(B_I)`). -/
def literalEq15RHS {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (I : Finset (Fin n)) : ℝ :=
  ((Equiv.Perm.sign (shufflePerm Iᶜ) : ℤ) : ℝ) * (∏ j ∈ Iᶜ, a j) * B.principalMinor Iᶜ

/-- Swapped Plücker characteristic-polynomial sum using `p_{[Iᶜ, n + I]}` with `∏_{j ∈ I} a_j`. -/
noncomputable def literalEq16RHS {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ I ∈ Finset.univ.powersetCard i,
    ((Equiv.Perm.sign (shufflePerm Iᶜ) : ℤ) : ℝ) * (∏ j ∈ I, a j) * (∏ k ∈ Iᶜ, x k) *
      (pluckerCoord (paramMatrix a B) (mixedBasis Iᶜ) /
        pluckerCoord (paramMatrix a B) (leftBasis n))

/-- Growth-rate vector `a = (5, 4)` for the complement-swap counterexample. -/
@[expose] def erratum2A : Fin 2 → ℝ := ![5, 4]

/-- Interaction matrix `B = [[2, 1], [1, 3]]` (`det B = 5 > 0`, `b_{ii} > 0`). -/
@[expose] def erratum2B : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 3]]

/-- `(erratum2A, erratum2B)` belongs to `feasibleStableStratum erratum1Pattern`, with
`det B = 5 > 0` and `x_* = (11/5, 3/5) > 0`. -/
theorem erratum2_mem : (erratum2A, erratum2B) ∈ feasibleStableStratum erratum1Pattern := by
  rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos,
    feasibleStable_fin_two_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [erratum1Pattern, erratum2A],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [erratum1Pattern, erratum2B]⟩,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [erratum2A, erratum2B]

private lemma erratum2B_det : erratum2B.det = 5 := by rw [Matrix.det_fin_two]; norm_num [erratum2B]

private lemma erratum2_steadyState : steadyState erratum2A erratum2B = ![11 / 5, 3 / 5] := by
  have hB : IsUnit erratum2B.det := by rw [erratum2B_det]; norm_num
  have hBx : erratum2B.mulVec ![11 / 5, 3 / 5] = erratum2A := by
    ext i; fin_cases i <;>
      simp [erratum2A, erratum2B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact steadyState_eq_of_mulVec hB (fun i ↦ by fin_cases i <;> norm_num) hBx

private lemma sign_shufflePerm_empty_compl_fin2 :
    ((Equiv.Perm.sign (shufflePerm (∅ : Finset (Fin 2))ᶜ) : ℤ) : ℝ) = 1 := by
  have hbas : mixedBasis (∅ : Finset (Fin 2))ᶜ = leftBasis 2 := Subtype.ext (by decide)
  have h := pluckerCoord_paramMatrix_mixedBasis (R := ℝ) (fun _ : Fin 2 ↦ (1 : ℝ)) 1
    (∅ : Finset (Fin 2))ᶜ
  rw [hbas, pluckerCoord_paramMatrix_leftBasis, compl_compl] at h; simpa using h.symm

private lemma sign_shufflePerm_singleton_zero_compl_fin2 :
    ((Equiv.Perm.sign (shufflePerm ({0} : Finset (Fin 2))ᶜ) : ℤ) : ℝ) = -1 := by
  have hbas : mixedBasis ({0} : Finset (Fin 2))ᶜ = singleReplaceBasis (0 : Fin 2) 0 :=
    Subtype.ext (by decide)
  have h := pluckerCoord_paramMatrix_mixedBasis (R := ℝ) (fun _ : Fin 2 ↦ (1 : ℝ)) 1
    ({0} : Finset (Fin 2))ᶜ
  rw [hbas, pluckerCoord_paramMatrix_singleReplace, compl_compl] at h; simpa using h.symm

private lemma literalEq16RHS_eq_sum_principalMinor {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, a j ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : ℕ) :
    literalEq16RHS a B x i =
      ∑ I ∈ Finset.univ.powersetCard i, (∏ k ∈ Iᶜ, x k) * B.principalMinor I := by
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [pluckerCoord_paramMatrix_mixedBasis, pluckerCoord_paramMatrix_leftBasis, compl_compl]
  have hne : (∏ j : Fin n, a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha j
  have hsq : ((Equiv.Perm.sign (shufflePerm Iᶜ) : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (shufflePerm Iᶜ)) with h | h <;> simp [h]
  rw [mul_div_assoc']; refine div_eq_of_eq_mul hne ?_
  rw [← Finset.prod_mul_prod_compl I a]
  linear_combination (∏ j ∈ I, a j) * (∏ j ∈ Iᶜ, a j) * (∏ k ∈ Iᶜ, x k) *
    B.principalMinor I * hsq

/-- Counterexample to the swapped mixed-minor formula at `I = ∅` (`20 ≠ 100`, repaired by
`pluckerCoord_paramMatrix_mixedBasis`). -/
theorem erratum2_eq15_counterexample_empty :
    pluckerCoord (paramMatrix erratum2A erratum2B) (mixedBasis (∅ : Finset (Fin 2))ᶜ) ≠
      literalEq15RHS erratum2A erratum2B ∅ := by
  have hlhs : pluckerCoord (paramMatrix erratum2A erratum2B)
      (mixedBasis (∅ : Finset (Fin 2))ᶜ) = 20 := by
    rw [pluckerCoord_paramMatrix_mixedBasis, sign_shufflePerm_empty_compl_fin2, compl_compl,
      Finset.compl_empty, Matrix.principalMinor_empty, Fin.prod_univ_two]; norm_num [erratum2A]
  have hrhs : literalEq15RHS erratum2A erratum2B ∅ = 100 := by
    rw [literalEq15RHS, sign_shufflePerm_empty_compl_fin2, Finset.compl_empty,
      Matrix.principalMinor_univ, erratum2B_det, Fin.prod_univ_two]; norm_num [erratum2A]
  rw [hlhs, hrhs]; norm_num

/-- Counterexample to the swapped mixed-minor formula at `I = {0}` (`-8 ≠ -12`, repaired by
`pluckerCoord_paramMatrix_mixedBasis`). -/
theorem erratum2_eq15_counterexample_singleton :
    pluckerCoord (paramMatrix erratum2A erratum2B) (mixedBasis ({0} : Finset (Fin 2))ᶜ) ≠
      literalEq15RHS erratum2A erratum2B {0} := by
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hlhs : pluckerCoord (paramMatrix erratum2A erratum2B)
      (mixedBasis ({0} : Finset (Fin 2))ᶜ) = -8 := by
    rw [pluckerCoord_paramMatrix_mixedBasis, sign_shufflePerm_singleton_zero_compl_fin2,
      compl_compl, hc, Finset.prod_singleton, Matrix.principalMinor_singleton]
    norm_num [erratum2A, erratum2B]
  have hrhs : literalEq15RHS erratum2A erratum2B {0} = -12 := by
    rw [literalEq15RHS, sign_shufflePerm_singleton_zero_compl_fin2, hc, Finset.prod_singleton,
      Matrix.principalMinor_singleton]; norm_num [erratum2A, erratum2B]
  rw [hlhs, hrhs]; norm_num

/-- Counterexample to the swapped characteristic-polynomial Plücker formula at `i = 0`
(`33/5 ≠ 33/25`, repaired by `charpoly_jacobian_coeff_eq_sum_pluckerCoord`). -/
theorem erratum2_eq16_counterexample_zero :
    (jacobian erratum2B (steadyState erratum2A erratum2B)).charpoly.coeff 0 ≠
      literalEq16RHS erratum2A erratum2B (steadyState erratum2A erratum2B) 0 := by
  have ha : ∀ j : Fin 2, erratum2A j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [erratum2A]
  have hlhs : (jacobian erratum2B (steadyState erratum2A erratum2B)).charpoly.coeff 0 = 33 / 5 := by
    rw [charpoly_jacobian_coeff_eq_sum_principalMinor erratum2B _ (by omega),
      Finset.powersetCard_zero, Finset.sum_singleton, Finset.compl_empty,
      Matrix.principalMinor_univ, erratum2B_det, erratum2_steadyState, Fin.prod_univ_two]; norm_num
  have hrhs :
      literalEq16RHS erratum2A erratum2B (steadyState erratum2A erratum2B) 0 = 33 / 25 := by
    rw [literalEq16RHS_eq_sum_principalMinor ha, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.compl_empty, Matrix.principalMinor_empty, erratum2_steadyState, Fin.prod_univ_two]
    norm_num
  rw [hlhs, hrhs]; norm_num

/-- Counterexample to the swapped characteristic-polynomial Plücker formula at `i = 1`
(`31/5 ≠ 39/5`, repaired by `charpoly_jacobian_coeff_eq_sum_pluckerCoord`). -/
theorem erratum2_eq16_counterexample_one :
    (jacobian erratum2B (steadyState erratum2A erratum2B)).charpoly.coeff 1 ≠
      literalEq16RHS erratum2A erratum2B (steadyState erratum2A erratum2B) 1 := by
  have ha : ∀ j : Fin 2, erratum2A j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [erratum2A]
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hlhs : (jacobian erratum2B (steadyState erratum2A erratum2B)).charpoly.coeff 1 = 31 / 5 := by
    rw [charpoly_jacobian_coeff_eq_sum_principalMinor erratum2B _ (by omega), hpc,
      Finset.sum_pair (by decide), hc0, hc1, Finset.prod_singleton, Finset.prod_singleton,
      Matrix.principalMinor_singleton, Matrix.principalMinor_singleton, erratum2_steadyState]
    norm_num [erratum2B]
  have hrhs :
      literalEq16RHS erratum2A erratum2B (steadyState erratum2A erratum2B) 1 = 39 / 5 := by
    rw [literalEq16RHS_eq_sum_principalMinor ha, hpc, Finset.sum_pair (by decide), hc0, hc1,
      Finset.prod_singleton, Finset.prod_singleton, Matrix.principalMinor_singleton,
      Matrix.principalMinor_singleton, erratum2_steadyState]; norm_num [erratum2B]
  rw [hlhs, hrhs]; norm_num

end Erratum2

/-! ### 3. Erratum 3: Theorem 3.1 (`prop:toalgebraicGrassmannian`) and Eq. (18) -/

section Erratum3

/-! #### Part 3a: Missing alternating sign `(-1)^(n - i)` in Item 1 and Eq. (18) -/

/-- Sign discrepancy for the single-replacement Plücker coordinate on `erratum1Pattern`: although
`feasibleStableStratum erratum1Pattern` is nonempty (`erratum1_mem`), every `(a, B)` realizing
`erratum1Pattern` has `p_{T_0 ∪ {2}} = -a_1 b_{00} < 0`, disagreeing with the unshifted `+1`. -/
theorem erratum3a_singleReplace_sign_mismatch {a : Fin 2 → ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hsign : HasSignPattern erratum1Pattern a B) :
    pluckerCoord (paramMatrix a B) (singleReplaceBasis 0 0) < 0 ∧
      SignType.sign (pluckerCoord (paramMatrix a B) (singleReplaceBasis 0 0)) ≠
        unitToSignType (erratum1Pattern.B 0 0 *
          ∏ m ∈ Finset.univ.erase (0 : Fin 2), erratum1Pattern.a m) := by
  have hmul := (hasSignPattern_iff_mul_pos erratum1Pattern a B).mp hsign
  have ha1 : 0 < a 1 := by simpa [erratum1Pattern] using hmul.1 1
  have hb00 : 0 < B 0 0 := by simpa [erratum1Pattern] using hmul.2 0 0
  have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hneg : pluckerCoord (paramMatrix a B) (singleReplaceBasis 0 0) < 0 := by
    rw [pluckerCoord_paramMatrix_singleReplace, he, Finset.prod_singleton]
    have := mul_pos hb00 ha1; norm_num; linarith
  refine ⟨hneg, ?_⟩
  rw [sign_eq_neg_one_iff.mpr hneg, he, Finset.prod_singleton]; simp [erratum1Pattern]

/-- Joint inconsistency of the unshifted single-replacement signs with feasibility on
`erratum1Pattern`: every Plücker vector `p` with `p_{[3,4]} > 0` and all `p_{T_i ∪ {2+k}} > 0`
violates `pluckerXStar p 1 > 0`, even though `S_2(erratum1Pattern)` is nonempty (`erratum1_mem`). -/
theorem erratum3a_literal_item1_item2_inconsistent (p : PluckerBasis 2 → ℝ)
    (hright : 0 < p (rightBasis 2)) (hlit : ∀ i k : Fin 2, 0 < p (singleReplaceBasis i k)) :
    ¬ (∀ i : Fin 2, 0 < pluckerXStar p i) := by
  intro hfeas
  have h1 := hfeas 1
  rw [pluckerXStar_def] at h1
  have hf0 : feasBasis (0 : Fin 2) 1 = singleReplaceBasis 1 0 := Subtype.ext (by decide)
  have hf1 : feasBasis (1 : Fin 2) 1 = singleReplaceBasis 0 0 := Subtype.ext (by decide)
  rw [Fin.sum_univ_two, hf0, hf1] at h1
  have := div_pos (hlit 1 0) hright; have := div_pos (hlit 0 0) hright
  norm_num at h1; linarith

/-! #### Part 3b: Stability depends on the lifted pair `(L, a)`, not on `L ∈ Gr(n, 2n)` alone -/

/-- Three-species sign pattern (`b_{ii} > 0`, all entries nonzero) for the lifted-pair witnesses. -/
@[expose] def erratum3bPattern : EcologySignPattern 3 :=
  ⟨![-1, -1, 1], ![![1, -1, -1], ![-1, 1, -1], ![1, -1, 1]]⟩

/-- First growth-rate vector `a₁ = (-5, -2, 3)` (feasible and Hurwitz stable). -/
@[expose] def erratum3bA₁ : Fin 3 → ℝ := ![-5, -2, 3]

/-- First interaction matrix `B₁ = [[1, -3, -3], [-2, 1, -1], [3, -1, 1]]` (`det B₁ = 6`). -/
@[expose] def erratum3bB₁ : Matrix (Fin 3) (Fin 3) ℝ := ![![1, -3, -3], ![-2, 1, -1], ![3, -1, 1]]

/-- Second growth-rate vector `a₂ = (-5, -20, 3) = diag(1, 10, 1) a₁`. -/
@[expose] def erratum3bA₂ : Fin 3 → ℝ := ![-5, -20, 3]

/-- Second interaction matrix `B₂ = diag(1, 10, 1) B₁` (`det B₂ = 60`, `b_{ii} > 0`). -/
@[expose] def erratum3bB₂ : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, -3, -3], ![-20, 10, -10], ![3, -1, 1]]

/-- Nonvanishing of `erratum3bA₁` (initial Plücker chart membership). -/
theorem erratum3bA₁_ne_zero : ∀ i : Fin 3, erratum3bA₁ i ≠ 0 :=
  fun i ↦ by fin_cases i <;> norm_num [erratum3bA₁]

/-- Nonvanishing of `erratum3bA₂` (initial Plücker chart membership). -/
theorem erratum3bA₂_ne_zero : ∀ i : Fin 3, erratum3bA₂ i ≠ 0 :=
  fun i ↦ by fin_cases i <;> norm_num [erratum3bA₂]

/-- Left row-scaling relation `[diag(a₂) | B₂] = diag(1, 10, 1) [diag(a₁) | B₁]`. -/
theorem erratum3b_same_paramMatrix_row_scaling :
    paramMatrix erratum3bA₂ erratum3bB₂ =
      Matrix.diagonal (![1, 10, 1] : Fin 3 → ℝ) * paramMatrix erratum3bA₁ erratum3bB₁ := by
  ext i j; rw [Matrix.diagonal_mul, paramMatrix_apply, paramMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [erratum3bA₁, erratum3bB₁, erratum3bA₂, erratum3bB₂] <;> norm_num

/-- Both systems map to the same Grassmannian subspace `L ∈ Grassmannian ℝ 3 (Fin 6 → ℝ)`. -/
theorem erratum3b_same_ecologicalSubspace :
    ecologicalSubspace erratum3bB₁ erratum3bA₁_ne_zero =
      ecologicalSubspace erratum3bB₂ erratum3bA₂_ne_zero := by
  have hg : IsUnit (Matrix.diagonal (![1, 10, 1] : Fin 3 → ℝ)).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  apply Grassmannian.ext
  rw [ecologicalSubspace_coe, ecologicalSubspace_coe]
  rw [erratum3b_same_paramMatrix_row_scaling]; exact (Matrix.rowSpan_mul_eq _ hg _).symm

/-- Every Plücker coordinate scales by `10 > 0`, yielding the exact same oriented Plücker vector. -/
theorem erratum3b_same_oriented_plucker (S : PluckerBasis 3) :
    pluckerCoord (paramMatrix erratum3bA₂ erratum3bB₂) S =
      10 * pluckerCoord (paramMatrix erratum3bA₁ erratum3bB₁) S := by
  rw [erratum3b_same_paramMatrix_row_scaling, pluckerCoord_mul, Matrix.det_diagonal,
    Fin.prod_univ_three]; norm_num

/-- `(erratum3bA₁, erratum3bB₁)` belongs to `feasibleStableStratum erratum3bPattern`
(`x_* = (1, 1, 1)`, `tr = -3`, `m₂ = 5`, `det = -6`, `tr * m₂ = -15 < -6`). -/
theorem erratum3b_first_mem :
    (erratum3bA₁, erratum3bB₁) ∈ feasibleStableStratum erratum3bPattern := by
  have hB : IsUnit erratum3bB₁.det := by rw [Matrix.det_fin_three]; norm_num [erratum3bB₁]
  have hBx : erratum3bB₁.mulVec (fun _ ↦ 1) = erratum3bA₁ := by
    ext i; fin_cases i <;>
      simp [erratum3bA₁, erratum3bB₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hx := steadyState_eq_of_mulVec hB (fun _ ↦ zero_lt_one) hBx
  rw [mem_feasibleStableStratum_iff_steadyState, hasSignPattern_iff_mul_pos, hx]
  refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [erratum3bPattern, erratum3bA₁],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [erratum3bPattern, erratum3bB₁]⟩,
    hB, fun _ ↦ zero_lt_one, ?_⟩
  rw [Matrix.isHurwitzStable_fin_three_iff_minimal, Matrix.trace_fin_three,
    Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
  simp only [jacobian_apply]; norm_num [erratum3bB₁]

/-- `(erratum3bA₂, erratum3bB₂)` retains `HasSignPattern erratum3bPattern`, `det B₂ = 60 > 0`,
and `steadyState = (1, 1, 1) > 0`, yet its Jacobian charpoly has `c₁ = -40 < 0`. -/
theorem erratum3b_second_feasible_unstable :
    HasSignPattern erratum3bPattern erratum3bA₂ erratum3bB₂ ∧
      erratum3bB₂.det = 60 ∧
      steadyState erratum3bA₂ erratum3bB₂ = (fun _ ↦ 1) ∧
      (jacobian erratum3bB₂ (steadyState erratum3bA₂ erratum3bB₂)).charpoly.coeff 1 = -40 := by
  have hdetB : erratum3bB₂.det = 60 := by rw [Matrix.det_fin_three]; norm_num [erratum3bB₂]
  have hB : IsUnit erratum3bB₂.det := by rw [hdetB]; norm_num
  have hBx : erratum3bB₂.mulVec (fun _ ↦ 1) = erratum3bA₂ := by
    ext i; fin_cases i <;>
      simp [erratum3bA₂, erratum3bB₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hx := steadyState_eq_of_mulVec hB (fun _ ↦ zero_lt_one) hBx
  refine ⟨(hasSignPattern_iff_mul_pos _ _ _).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [erratum3bPattern, erratum3bA₂],
     fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [erratum3bPattern, erratum3bB₂]⟩,
    hdetB, hx, ?_⟩
  rw [hx, Matrix.charpoly_fin_three]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  rw [Matrix.principalMinorSum_two_fin_three]; simp only [jacobian_apply]; norm_num [erratum3bB₂]

/-- `(erratum3bA₂, erratum3bB₂) ∉ feasibleStableStratum erratum3bPattern` despite sharing `L`,
oriented Plücker coordinates, sign pattern, and equilibrium with `(erratum3bA₁, erratum3bB₁)`,
showing stability depends on `(L, a)` (repaired in
`exists_mem_feasibleStableStratum_iff_grassmannian`). -/
theorem erratum3b_second_notMem :
    (erratum3bA₂, erratum3bB₂) ∉ feasibleStableStratum erratum3bPattern := by
  intro hmem
  have hstab := ((mem_feasibleStableStratum_iff_steadyState _ _ _).mp hmem).2.2.2
  have hpos := charpoly_coeff_pos_of_isHurwitzStable hstab (i := 1) (by omega)
  rw [erratum3b_second_feasible_unstable.2.2.2] at hpos; norm_num at hpos

end Erratum3

/-! ### 4. Erratum 4: Example 3.5 (`ex:n_3Continued`, L617 & L628) -/

section Erratum4

/-- Concrete witness growth-rate vector `a = (-1, -1, -1)` for `obligateMutualism3`. -/
@[expose] def erratum4A : Fin 3 → ℝ := ![-1, -1, -1]

/-- Concrete M-matrix `B = [[4, -1, -1], [-1, 4, -1], [-1, -1, 4]]` realizing
`obligateMutualism3` with `det(B) = 50 > 0`. -/
@[expose] def erratum4B : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![4, -1, -1], ![-1, 4, -1], ![-1, -1, 4]]

/-- `(erratum4A, erratum4B)` satisfies `HasSignPattern obligateMutualism3` and `det(B) = 50 > 0`,
yet `p_{156} = -15 < 0` and `p_{246} = 15 > 0`, refuting `χ_{156} = +, χ_{246} = -`. -/
theorem erratum4a_witness :
    HasSignPattern obligateMutualism3 erratum4A erratum4B ∧
      erratum4B.det = 50 ∧
      pluckerCoord (paramMatrix erratum4A erratum4B) (basis3 0 4 5) = -15 ∧
      pluckerCoord (paramMatrix erratum4A erratum4B) (basis3 1 3 5) = 15 ∧
      pluckerCoord (paramMatrix erratum4A erratum4B) (basis3 2 3 4) = -15 := by
  have hp := pluckerCoord_paramMatrix_fin_three erratum4A erratum4B
  refine ⟨(hasSignPattern_iff_mul_pos _ _ _).mpr
      ⟨fun i ↦ by fin_cases i <;>
          (change ((-1 : ℤˣ) : ℝ) * _ > 0; norm_num [erratum4A]),
       fun i j ↦ by fin_cases i <;> fin_cases j <;>
          first
          | (change ((1 : ℤˣ) : ℝ) * _ > 0; norm_num [erratum4B])
          | (change ((-1 : ℤˣ) : ℝ) * _ > 0; norm_num [erratum4B])⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]; norm_num [erratum4B]
  · rw [hp.2.2.2.2.2.2.2.2.2.1, minor2_eq]
    simp only [Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceLT, ↓reduceIte]
    norm_num [erratum4A, erratum4B]
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, minor2_eq]
    simp only [Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_one_eq_two, Fin.reduceLT, ↓reduceIte]
    norm_num [erratum4A, erratum4B]
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, minor2_eq]
    simp only [Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceLT, ↓reduceIte]
    norm_num [erratum4A, erratum4B]

/-- Universal sign determination for `obligateMutualism3`: for *every* `(a, B)` realizing
`obligateMutualism3` with `det(B) > 0` (`χ_{456} = +`), the three diagonal Plücker coordinates
satisfy `p_{156} < 0`, `p_{246} > 0`, and `p_{345} < 0` (i.e., `χ_{156} = -`, `χ_{246} = +`,
`χ_{345} = -`). -/
theorem erratum4a_repaired_signs {a : Fin 3 → ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hsign : HasSignPattern obligateMutualism3 a B) (hdet : 0 < B.det) :
    pluckerCoord (paramMatrix a B) (basis3 0 4 5) < 0 ∧
      0 < pluckerCoord (paramMatrix a B) (basis3 1 3 5) ∧
      pluckerCoord (paramMatrix a B) (basis3 2 3 4) < 0 := by
  have hmul := (hasSignPattern_iff_mul_pos obligateMutualism3 a B).mp hsign
  have hneg_a : ∀ i : Fin 3, a i < 0 := fun i ↦ by
    have h := hmul.1 i
    have hs : obligateMutualism3.a i = -1 := by fin_cases i <;> rfl
    rw [hs] at h; norm_num at h; linarith
  have hpos_diag : ∀ i : Fin 3, 0 < B i i := fun i ↦ by
    have h := hmul.2 i i
    have hs : obligateMutualism3.B i i = 1 := by fin_cases i <;> rfl
    rw [hs] at h; simpa using h
  have hneg_off : ∀ i j : Fin 3, i ≠ j → B i j < 0 := fun i j hij ↦ by
    have h := hmul.2 i j
    have hs : obligateMutualism3.B i j = -1 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
    rw [hs] at h; norm_num at h; linarith
  have ha0 := hneg_a 0; have ha1 := hneg_a 1; have ha2 := hneg_a 2
  have hb00 := hpos_diag 0; have hb11 := hpos_diag 1; have hb22 := hpos_diag 2
  have hb01 := hneg_off 0 1 (by decide); have hb02 := hneg_off 0 2 (by decide)
  have hb10 := hneg_off 1 0 (by decide); have hb12 := hneg_off 1 2 (by decide)
  have hb20 := hneg_off 2 0 (by decide); have hb21 := hneg_off 2 1 (by decide)
  rw [Matrix.det_fin_three] at hdet
  have hm00 : 0 < B 1 1 * B 2 2 - B 1 2 * B 2 1 := by
    have h1 : B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) > 0 :=
      mul_pos_of_neg_of_neg hb01 (sub_neg.mpr
        (lt_trans (mul_neg_of_neg_of_pos hb10 hb22) (mul_pos_of_neg_of_neg hb12 hb20)))
    have h2 : B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) < 0 :=
      mul_neg_of_neg_of_pos hb02 (sub_pos.mpr
        (lt_trans (mul_neg_of_pos_of_neg hb11 hb20) (mul_pos_of_neg_of_neg hb10 hb21)))
    have hprod : 0 < B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) := by linarith
    exact pos_of_mul_pos_right hprod hb00.le
  have hm11 : 0 < B 0 0 * B 2 2 - B 0 2 * B 2 0 := by
    have h1 : B 1 0 * (B 0 1 * B 2 2 - B 0 2 * B 2 1) > 0 :=
      mul_pos_of_neg_of_neg hb10 (sub_neg.mpr
        (lt_trans (mul_neg_of_neg_of_pos hb01 hb22) (mul_pos_of_neg_of_neg hb02 hb21)))
    have h2 : B 1 2 * (B 0 0 * B 2 1 - B 0 1 * B 2 0) > 0 :=
      mul_pos_of_neg_of_neg hb12 (sub_neg.mpr
        (lt_trans (mul_neg_of_pos_of_neg hb00 hb21) (mul_pos_of_neg_of_neg hb01 hb20)))
    have hprod : 0 < B 1 1 * (B 0 0 * B 2 2 - B 0 2 * B 2 0) := by linarith
    exact pos_of_mul_pos_right hprod hb11.le
  have hm22 : 0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
    have h1 : B 2 0 * (B 0 1 * B 1 2 - B 0 2 * B 1 1) < 0 :=
      mul_neg_of_neg_of_pos hb20 (sub_pos.mpr
        (lt_trans (mul_neg_of_neg_of_pos hb02 hb11) (mul_pos_of_neg_of_neg hb01 hb12)))
    have h2 : B 2 1 * (B 0 0 * B 1 2 - B 0 2 * B 1 0) > 0 :=
      mul_pos_of_neg_of_neg hb21 (sub_neg.mpr
        (lt_trans (mul_neg_of_pos_of_neg hb00 hb12) (mul_pos_of_neg_of_neg hb02 hb10)))
    have hprod : 0 < B 2 2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by linarith
    exact pos_of_mul_pos_right hprod hb22.le
  have hp := pluckerCoord_paramMatrix_fin_three a B
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.2.2.2.2.2.2.2.2.2.1, minor2_eq]
    simp only [Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceLT, ↓reduceIte]
    exact mul_neg_of_neg_of_pos ha0 hm00
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, minor2_eq]
    simp only [Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.succ_one_eq_two, Fin.reduceLT, ↓reduceIte]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos ha1 hm11)
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, minor2_eq]
    simp only [Fin.succAbove, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceLT, ↓reduceIte]
    exact mul_neg_of_neg_of_pos ha2 hm22

/-- Refutation of the `b_{11} b_{22}` misprint in the second `n = 3` feasibility sum on
`(erratum4A, erratum4B)`: the misprinted LHS equals `-5`, whereas
`-p_{146} - p_{246} - p_{346} = -25`. -/
theorem erratum4b_feasibility2_literal_mismatch :
    erratum4A 0 * (erratum4B 1 2 * erratum4B 2 0 - erratum4B 1 0 * erratum4B 2 2) +
      erratum4A 1 * (-erratum4B 0 2 * erratum4B 2 0 + erratum4B 0 0 * erratum4B 2 2) +
      erratum4A 2 * (erratum4B 0 2 * erratum4B 1 0 - erratum4B 0 0 * erratum4B 1 1) ≠
    -pluckerCoord (paramMatrix erratum4A erratum4B) (basis3 0 3 5) -
      pluckerCoord (paramMatrix erratum4A erratum4B) (basis3 1 3 5) -
      pluckerCoord (paramMatrix erratum4A erratum4B) (basis3 2 3 5) := by
  rw [(example3_5_feasibility_identities erratum4A erratum4B).2.1]
  norm_num [erratum4A, erratum4B]

end Erratum4

/-! ### 5. Erratum 5: Inner-Column Counts in Section 6, Table 1 (`L1147–1165`) -/

section Erratum5

/-- Universal refutation of `F, not S = 1` in Table 1 (`L1165`) for `[-, -, +, -]`: for *every*
`(a, B)` with sign pattern `[-, -, +, -]` (`b_{ii} > 0`), `det(B) > 0` holds automatically while
`(adjSteadyState a B) 1 < 0` and `(steadyState a B) 1 < 0`, so no feasible point exists. -/
theorem erratum5_mmpm_never_feasible {a : Fin 2 → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hsign : HasSignPattern (mkUnitDiagPattern2 (-1) (-1) 1 (-1)) a B) :
    0 < B.det ∧ ¬ IsFeasible (adjSteadyState a B) ∧ ¬ IsFeasible (steadyState a B) := by
  have hmul := (hasSignPattern_iff_mul_pos (mkUnitDiagPattern2 (-1) (-1) 1 (-1)) a B).mp hsign
  have ha0 : a 0 < 0 := by
    have h := hmul.1 0
    have hs : (mkUnitDiagPattern2 (-1) (-1) 1 (-1)).a 0 = -1 := rfl
    rw [hs] at h; norm_num at h; linarith
  have ha1 : a 1 < 0 := by
    have h := hmul.1 1
    have hs : (mkUnitDiagPattern2 (-1) (-1) 1 (-1)).a 1 = -1 := rfl
    rw [hs] at h; norm_num at h; linarith
  have hb00 : 0 < B 0 0 := by
    have h := hmul.2 0 0
    have hs : (mkUnitDiagPattern2 (-1) (-1) 1 (-1)).B 0 0 = 1 := rfl
    rw [hs] at h; simpa using h
  have hb11 : 0 < B 1 1 := by
    have h := hmul.2 1 1
    have hs : (mkUnitDiagPattern2 (-1) (-1) 1 (-1)).B 1 1 = 1 := rfl
    rw [hs] at h; simpa using h
  have hb01 : 0 < B 0 1 := by
    have h := hmul.2 0 1
    have hs : (mkUnitDiagPattern2 (-1) (-1) 1 (-1)).B 0 1 = 1 := rfl
    rw [hs] at h; simpa using h
  have hb10 : B 1 0 < 0 := by
    have h := hmul.2 1 0
    have hs : (mkUnitDiagPattern2 (-1) (-1) 1 (-1)).B 1 0 = -1 := rfl
    rw [hs] at h; norm_num at h; linarith
  have hdet : 0 < B.det := by
    rw [Matrix.det_fin_two]
    nlinarith
  have hadj1 : adjSteadyState a B 1 < 0 := by
    rw [adjSteadyState_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  refine ⟨hdet, fun hf ↦ (hf 1).not_gt hadj1, fun hf ↦ ?_⟩
  have hunit : IsUnit B.det := hdet.ne'.isUnit
  have h1 := hf 1
  have hEq : adjSteadyState a B 1 = B.det * steadyState a B 1 := by
    rw [adjSteadyState_eq_det_smul_steadyState a hunit, Pi.smul_apply, smul_eq_mul]
  nlinarith

/-- Symmetric universal refutation of `F, not S = 1` in Table 1 (`L1165`) for `[-, -, -, +]`:
for *every* `(a, B)` with sign pattern `[-, -, -, +]` (`b_{ii} > 0`), `det(B) > 0` while
`(adjSteadyState a B) 0 < 0` and `(steadyState a B) 0 < 0`. -/
theorem erratum5_mmmp_never_feasible {a : Fin 2 → ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hsign : HasSignPattern (mkUnitDiagPattern2 (-1) (-1) (-1) 1) a B) :
    0 < B.det ∧ ¬ IsFeasible (adjSteadyState a B) ∧ ¬ IsFeasible (steadyState a B) := by
  have hmul := (hasSignPattern_iff_mul_pos (mkUnitDiagPattern2 (-1) (-1) (-1) 1) a B).mp hsign
  have ha0 : a 0 < 0 := by
    have h := hmul.1 0
    have hs : (mkUnitDiagPattern2 (-1) (-1) (-1) 1).a 0 = -1 := rfl
    rw [hs] at h; norm_num at h; linarith
  have ha1 : a 1 < 0 := by
    have h := hmul.1 1
    have hs : (mkUnitDiagPattern2 (-1) (-1) (-1) 1).a 1 = -1 := rfl
    rw [hs] at h; norm_num at h; linarith
  have hb00 : 0 < B 0 0 := by
    have h := hmul.2 0 0
    have hs : (mkUnitDiagPattern2 (-1) (-1) (-1) 1).B 0 0 = 1 := rfl
    rw [hs] at h; simpa using h
  have hb11 : 0 < B 1 1 := by
    have h := hmul.2 1 1
    have hs : (mkUnitDiagPattern2 (-1) (-1) (-1) 1).B 1 1 = 1 := rfl
    rw [hs] at h; simpa using h
  have hb01 : B 0 1 < 0 := by
    have h := hmul.2 0 1
    have hs : (mkUnitDiagPattern2 (-1) (-1) (-1) 1).B 0 1 = -1 := rfl
    rw [hs] at h; norm_num at h; linarith
  have hb10 : 0 < B 1 0 := by
    have h := hmul.2 1 0
    have hs : (mkUnitDiagPattern2 (-1) (-1) (-1) 1).B 1 0 = 1 := rfl
    rw [hs] at h; simpa using h
  have hdet : 0 < B.det := by
    rw [Matrix.det_fin_two]
    nlinarith
  have hadj0 : adjSteadyState a B 0 < 0 := by
    rw [adjSteadyState_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  refine ⟨hdet, fun hf ↦ (hf 0).not_gt hadj0, fun hf ↦ ?_⟩
  have hunit : IsUnit B.det := hdet.ne'.isUnit
  have h0 := hf 0
  have hEq : adjSteadyState a B 0 = B.det * steadyState a B 0 := by
    rw [adjSteadyState_eq_det_smul_steadyState a hunit, Pi.smul_apply, smul_eq_mul]
  nlinarith

/-- On `Arrangement2`, no point with sign `[-, -, +, -]` or `[-, -, -, +]` satisfies
`isFeasibleSign2`. -/
theorem erratum5_mmpm_arrangement2_no_feasible (p : Arrangement2)
    (hpat : (regionSign2 p).1 = (false, false, true, false) ∨
      (regionSign2 p).1 = (false, false, false, true)) :
    isFeasibleSign2 (regionSign2 p) = false := by
  rcases p with ⟨⟨a₁, a₂, b₁₂, b₂₁⟩, hmem⟩
  rcases hmem with ⟨ha₁0, ha₂0, hb₁₂0, hb₂₁0, hF1, hF2, _, _⟩
  rw [isFeasibleSign2_eq, regionSign2_eq]
  rcases hpat with h | h <;> rw [regionSign2_eq] at h <;> simp only [Prod.mk.injEq] at h
  · have ha₁ : a₁ < 0 := lt_of_not_ge fun hle ↦ by
      have : decide (0 < a₁) = true := decide_eq_true (lt_of_le_of_ne hle ha₁0.symm)
      simp [this] at h
    have ha₂ : a₂ < 0 := lt_of_not_ge fun hle ↦ by
      have : decide (0 < a₂) = true := decide_eq_true (lt_of_le_of_ne hle ha₂0.symm)
      simp [this] at h
    have hb₂₁ : b₂₁ < 0 := lt_of_not_ge fun hle ↦ by
      have : decide (0 < b₂₁) = true := decide_eq_true (lt_of_le_of_ne hle hb₂₁0.symm)
      simp [this] at h
    have hF2_neg : regF2 (a₁, a₂, b₁₂, b₂₁) < 0 := by rw [regF2_eq]; nlinarith
    have hsF2 : decide (0 < regF2 (a₁, a₂, b₁₂, b₂₁)) = false :=
      decide_eq_false (not_lt_of_gt hF2_neg)
    simp [hsF2]
  · have ha₁ : a₁ < 0 := lt_of_not_ge fun hle ↦ by
      have : decide (0 < a₁) = true := decide_eq_true (lt_of_le_of_ne hle ha₁0.symm)
      simp [this] at h
    have ha₂ : a₂ < 0 := lt_of_not_ge fun hle ↦ by
      have : decide (0 < a₂) = true := decide_eq_true (lt_of_le_of_ne hle ha₂0.symm)
      simp [this] at h
    have hb₁₂ : b₁₂ < 0 := lt_of_not_ge fun hle ↦ by
      have : decide (0 < b₁₂) = true := decide_eq_true (lt_of_le_of_ne hle hb₁₂0.symm)
      simp [this] at h
    have hF1_neg : regF1 (a₁, a₂, b₁₂, b₂₁) < 0 := by rw [regF1_eq]; nlinarith
    have hsF1 : decide (0 < regF1 (a₁, a₂, b₁₂, b₂₁)) = false :=
      decide_eq_false (not_lt_of_gt hF1_neg)
    simp [hsF1]

/-- Genuine `Arrangement2` witness in `[+, +, +, -]` (`L1151`) satisfying `¬F ∧ S` (refuting Table 1
`L1151`'s `S, not F = 0`; true row counts `(1, 0, 1, 1)`). -/
theorem erratum5_pppm_notF_S_witness :
    ∃ p : Arrangement2, (regionSign2 p).1 = (true, true, true, false) ∧
      isFeasibleSign2 (regionSign2 p) = false ∧
      isStablePolySign2 (regionSign2 p) = true := by
  have hmem : (1, 1 / 2, 4, -1) ∈ Arrangement2 := by
    rw [mem_arrangement2_iff, regF1_eq, regF2_eq, regT_eq, regD_eq]; norm_num
  refine ⟨⟨(1, 1 / 2, 4, -1), hmem⟩, ?_, ?_, ?_⟩ <;>
    (try rw [isFeasibleSign2_eq]) <;>
    (try rw [isStablePolySign2_eq]) <;>
    rw [regionSign2_eq, regF1_eq, regF2_eq, regT_eq, regD_eq] <;> norm_num

/-- Genuine `Arrangement2` witness in `[+, -, +, -]` (`L1153`) satisfying `¬F ∧ S` (refuting Table 1
`L1153`'s `S, not F = 0`; true row counts `(1, 0, 1, 1)`). -/
theorem erratum5_pmpm_notF_S_witness :
    ∃ p : Arrangement2, (regionSign2 p).1 = (true, false, true, false) ∧
      isFeasibleSign2 (regionSign2 p) = false ∧
      isStablePolySign2 (regionSign2 p) = true := by
  have hmem : (1, -1, 4, -1 / 2) ∈ Arrangement2 := by
    rw [mem_arrangement2_iff, regF1_eq, regF2_eq, regT_eq, regD_eq]; norm_num
  refine ⟨⟨(1, -1, 4, -1 / 2), hmem⟩, ?_, ?_, ?_⟩ <;>
    (try rw [isFeasibleSign2_eq]) <;>
    (try rw [isStablePolySign2_eq]) <;>
    rw [regionSign2_eq, regF1_eq, regF2_eq, regT_eq, regD_eq] <;> norm_num

/-- Genuine `Arrangement2` witness in `[+, -, -, +]` (`L1161`) satisfying `¬F ∧ S` (refuting Table 1
`L1161`'s `S, not F = 0`; true row counts `(0, 0, 1, 2)`). -/
theorem erratum5_pmmp_notF_S_witness :
    ∃ p : Arrangement2, (regionSign2 p).1 = (true, false, false, true) ∧
      isFeasibleSign2 (regionSign2 p) = false ∧
      isStablePolySign2 (regionSign2 p) = true := by
  have hmem : (4, -1, -1 / 2, 1 / 2) ∈ Arrangement2 := by
    rw [mem_arrangement2_iff, regF1_eq, regF2_eq, regT_eq, regD_eq]; norm_num
  refine ⟨⟨(4, -1, -1 / 2, 1 / 2), hmem⟩, ?_, ?_, ?_⟩ <;>
    (try rw [isFeasibleSign2_eq]) <;>
    (try rw [isStablePolySign2_eq]) <;>
    rw [regionSign2_eq, regF1_eq, regF2_eq, regT_eq, regD_eq] <;> norm_num

/-- Genuine `Arrangement2` witness in `[-, -, +, -]` (`L1165`) satisfying `¬F ∧ S` (witnessing
true row counts `(0, 0, 1, 2)` vs Table 1 `L1165`'s `(0, 1, 1, 1)`). -/
theorem erratum5_mmpm_notF_S_witness :
    ∃ p : Arrangement2, (regionSign2 p).1 = (false, false, true, false) ∧
      isFeasibleSign2 (regionSign2 p) = false ∧
      isStablePolySign2 (regionSign2 p) = true := by
  have hmem : (-1, -2, 2, -1 / 2) ∈ Arrangement2 := by
    rw [mem_arrangement2_iff, regF1_eq, regF2_eq, regT_eq, regD_eq]; norm_num
  refine ⟨⟨(-1, -2, 2, -1 / 2), hmem⟩, ?_, ?_, ?_⟩ <;>
    (try rw [isFeasibleSign2_eq]) <;>
    (try rw [isStablePolySign2_eq]) <;>
    rw [regionSign2_eq, regF1_eq, regF2_eq, regT_eq, regD_eq] <;> norm_num

/-- Two distinct connected-component witnesses in `[-, -, +, +]` (`L1163`) satisfying `¬F ∧ S`
(refuting Table 1 `L1163`'s `S, not F = 1`; true row counts `(0, 1, 2, 7)`). -/
theorem erratum5_mmpp_two_notF_S_witnesses :
    ∃ p₁ p₂ : Arrangement2,
      ConnectedComponents.mk p₁ ≠ ConnectedComponents.mk p₂ ∧
      (regionSign2 p₁).1 = (false, false, true, true) ∧
      (regionSign2 p₂).1 = (false, false, true, true) ∧
      isFeasibleSign2 (regionSign2 p₁) = false ∧ isStablePolySign2 (regionSign2 p₁) = true ∧
      isFeasibleSign2 (regionSign2 p₂) = false ∧ isStablePolySign2 (regionSign2 p₂) = true := by
  have h1 : (-1, -2, 2, 1 / 4) ∈ Arrangement2 := by
    rw [mem_arrangement2_iff, regF1_eq, regF2_eq, regT_eq, regD_eq]; norm_num
  have h2 : (-2, -1, 1 / 4, 2) ∈ Arrangement2 := by
    rw [mem_arrangement2_iff, regF1_eq, regF2_eq, regT_eq, regD_eq]; norm_num
  refine ⟨⟨(-1, -2, 2, 1 / 4), h1⟩, ⟨(-2, -1, 1 / 4, 2), h2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hsign : regionSign2 ⟨(-1, -2, 2, 1 / 4), h1⟩ =
        regionSign2 ⟨(-2, -1, 1 / 4, 2), h2⟩ := by
      simpa using congrArg regionSignCC2 heq
    have hF1 := congrArg (fun v ↦ v.2.1) hsign
    rw [regionSign2_eq, regionSign2_eq, regF1_eq, regF1_eq] at hF1
    norm_num at hF1
  all_goals
    (try rw [isFeasibleSign2_eq])
    (try rw [isStablePolySign2_eq])
    rw [regionSign2_eq, regF1_eq, regF2_eq, regT_eq, regD_eq]
    norm_num

end Erratum5

end Papers.arxiv_2509_00165
