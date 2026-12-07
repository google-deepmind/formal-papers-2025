module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs

import Papers.arxiv_2511_07617.CanonicalForm
import Papers.arxiv_2511_07617.Ordering
import Papers.arxiv_2511_07617.ReducedInvariants
import Papers.arxiv_2511_07617.TensorActions
import Papers.arxiv_2511_07617.TensorInvariants

/-!
# Three-Qubit SLOCC Classification and Table 1 Characterizations

Formalizes the three-qubit SLOCC classification and Table 1 characterizations from
`3qbW.tex`:
- Canonical representative evaluations (`\eqref{eq:SLOCCrepr}`) and FTS rank `ftsRank`
  (Table~\ref{tab:222classes}).
- Dür--Vidal--Cirac 7-orbit $\mathrm{LGL}$ classification (`exists_inSLOCCClass`,
  `inSLOCCClass_unique`, `existsUnique_inSLOCCClass`).
- Full Table 1 (`tab:222classes`) measure characterizations, faithful positivity equivalences, and
  product-form characterizations (`IsTriseparable`, `IsCutSeparable`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Topology
open Filter

namespace Papers.arxiv_2511_07617

/-! ### 1. Canonical Representative Evaluations and FTS Rank -/

private lemma fin3_cases_slocc (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

private lemma inv_sqrt_three_mul :
    (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (1 / 3 : ℂ) := by
  rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sum_fin3_fin2_real_slocc (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ τ : Fin 3 → Fin 2, f τ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, f (idx₃ i j k) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨fun p ↦ idx₃ p.1 p.2.1 p.2.2, fun τ ↦ (τ 0, τ 1, τ 2), fun ⟨_, _, _⟩ ↦ rfl,
      fun τ ↦ funext fun a ↦ by fin_cases a <;> rfl⟩
  rw [← Equiv.sum_comp e f]; simp only [Fintype.sum_prod_type]; rfl

private lemma ket000_eq_acinCanonical :
    ket₃ 0 0 0 = acinCanonical (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 := by
  refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ket₃_apply, acinCanonical_apply, funext_iff, Fin.forall_fin_succ]

private lemma psiGHZ_eq_acinCanonical_slocc :
    psiGHZ = acinCanonical (![1 / 2, 0, 0, 0, 1 / 2] : Fin 5 → ℝ) 0 := by
  refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiGHZ_def, ket₃_apply, acinCanonical_apply, funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_two_eq_acinCanonical_slocc :
    psiBisep 2 = acinCanonical (![1 / 2, 0, 0, 1 / 2, 0] : Fin 5 → ℝ) 0 := by
  refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiBisep_two_def, ket₃_apply, acinCanonical_apply, funext_iff, Fin.forall_fin_succ]

private lemma permAction_swap_two_psiBisep_slocc (a : Fin 3) :
    permAction (Equiv.swap a 2) (psiBisep a) = psiBisep 2 := by
  refine PiLp.ext fun σ ↦ ?_; rw [permAction_apply, idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiBisep_zero_def, psiBisep_one_def, psiBisep_two_def, ket₃_apply,
      funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_def]

private lemma psiW_apply_slocc (i j k : Fin 2) :
    psiW.ofLp (idx₃ i j k) =
      if (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1)
      then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiW_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_zero_apply_slocc (i j k : Fin 2) :
    (psiBisep 0).ofLp (idx₃ i j k) =
      if i = 0 ∧ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1)) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiBisep_zero_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_one_apply_slocc (i j k : Fin 2) :
    (psiBisep 1).ofLp (idx₃ i j k) =
      if j = 0 ∧ ((i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1)) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiBisep_one_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_two_apply_slocc (i j k : Fin 2) :
    (psiBisep 2).ofLp (idx₃ i j k) =
      if k = 0 ∧ ((i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiBisep_two_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiGHZ_apply_slocc (i j k : Fin 2) :
    psiGHZ.ofLp (idx₃ i j k) =
      if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1)
      then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiGHZ_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma sum_three_eps_slocc (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
      epsilon l l' * (epsilon m m' * (epsilon n n' * g l l' m m' n n'))) =
    (g 0 1 0 1 0 1 - g 0 1 0 1 1 0 - (g 0 1 1 0 0 1 - g 0 1 1 0 1 0)) -
      (g 1 0 0 1 0 1 - g 1 0 0 1 1 0 - (g 1 0 1 0 0 1 - g 1 0 1 0 1 0)) := by
  simp [Fin.sum_univ_two]; ring

private lemma acin_ket000_nonneg : ∀ i : Fin 5, (0 : ℝ) ≤ ![1, 0, 0, 0, 0] i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma acin_bisep_nonneg : ∀ i : Fin 5, (0 : ℝ) ≤ ![1 / 2, 0, 0, 1 / 2, 0] i := fun i ↦ by
  fin_cases i <;> norm_num

private lemma acin_ghz_nonneg : ∀ i : Fin 5, (0 : ℝ) ≤ ![1 / 2, 0, 0, 0, 1 / 2] i := fun i ↦ by
  fin_cases i <;> norm_num

/-- The null representative `(0 : ThreeQubitVec)` has norm `0`. -/
theorem norm_sloccRep_null : ‖sloccRep .null‖ = 0 := by simp

/-- All bipartite concurrences vanish on `(0 : ThreeQubitVec)`. -/
@[simp]
theorem concurrence_zero_vec (a : Fin 3) : concurrence a (0 : ThreeQubitVec) = 0 := by
  simpa using concurrence_real_smul a (le_refl (0 : ℝ)) (0 : ThreeQubitVec)

/-- The `W`-measure vanishes on `(0 : ThreeQubitVec)`. -/
@[simp]
theorem wMeasure_zero_vec : wMeasure (0 : ThreeQubitVec) = 0 := by
  simpa using wMeasure_real_smul (le_refl (0 : ℝ)) (0 : ThreeQubitVec)

/-- The three-tangle vanishes on `(0 : ThreeQubitVec)`. -/
@[simp]
theorem threeTangle_zero_vec : threeTangle (0 : ThreeQubitVec) = 0 := by
  simpa using threeTangle_real_smul (le_refl (0 : ℝ)) (0 : ThreeQubitVec)

/-- The triseparable canonical representative `ket₃ 0 0 0` is normalized. -/
theorem isNormalizedState_ket000 : QuantumInformation.IsNormalizedState (ket₃ 0 0 0) := by
  rw [ket000_eq_acinCanonical]
  exact isNormalizedState_acinCanonical acin_ket000_nonneg (by simp [Fin.sum_univ_five]) 0

/-- All bipartite concurrences vanish on `ket₃ 0 0 0`. -/
@[simp]
theorem concurrence_ket000 (a : Fin 3) : concurrence a (ket₃ 0 0 0) = 0 := by
  rw [ket000_eq_acinCanonical]
  have hsq : concurrence a (acinCanonical (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0) ^ 2 = 0 := by
    fin_cases a
    · simp [concurrence_zero_sq_acinCanonical acin_ket000_nonneg 0]
    · simp [concurrence_one_sq_acinCanonical acin_ket000_nonneg 0, acinDelta_def]
    · simp [concurrence_two_sq_acinCanonical acin_ket000_nonneg 0, acinDelta_def]
  exact sq_eq_zero_iff.mp hsq

/-- The `W`-measure vanishes on `ket₃ 0 0 0`. -/
@[simp]
theorem wMeasure_ket000 : wMeasure (ket₃ 0 0 0) = 0 := by
  rw [ket000_eq_acinCanonical]
  have hsq : wMeasure (acinCanonical (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0) ^ 2 = 0 := by
    rw [wMeasure_sq_acinCanonical acin_ket000_nonneg 0]; norm_num
  exact sq_eq_zero_iff.mp hsq

/-- The three-tangle vanishes on `ket₃ 0 0 0`. -/
@[simp]
theorem threeTangle_ket000 : threeTangle (ket₃ 0 0 0) = 0 := by
  rw [ket000_eq_acinCanonical, threeTangle_acinCanonical acin_ket000_nonneg 0]; norm_num

/-- Every biseparable canonical representative `psiBisep a` is normalized. -/
theorem isNormalizedState_psiBisep (a : Fin 3) :
    QuantumInformation.IsNormalizedState (psiBisep a) := by
  rw [QuantumInformation.isNormalizedState_iff, ← norm_permAction (Equiv.swap a 2),
    permAction_swap_two_psiBisep_slocc a, ← QuantumInformation.isNormalizedState_iff,
    psiBisep_two_eq_acinCanonical_slocc]
  exact isNormalizedState_acinCanonical acin_bisep_nonneg
    (by simp [Fin.sum_univ_five]; norm_num) 0

/-- The concurrence across the separable split `a | bc` vanishes on `psiBisep a`. -/
@[simp]
theorem concurrence_self_psiBisep (a : Fin 3) : concurrence a (psiBisep a) = 0 := by
  have hp := concurrence_permAction (Equiv.swap a 2) a (psiBisep a)
  rw [Equiv.swap_apply_left, permAction_swap_two_psiBisep_slocc a] at hp
  rw [← hp, psiBisep_two_eq_acinCanonical_slocc]
  have hsq : concurrence 2 (acinCanonical (![1 / 2, 0, 0, 1 / 2, 0] : Fin 5 → ℝ) 0) ^ 2 = 0 := by
    rw [concurrence_two_sq_acinCanonical acin_bisep_nonneg 0, acinDelta_def]; norm_num
  exact sq_eq_zero_iff.mp hsq

/-- The concurrence across any entangled split `b ≠ a` equals `1` on `psiBisep a`. -/
theorem concurrence_ne_psiBisep {a b : Fin 3} (hba : b ≠ a) :
    concurrence b (psiBisep a) = 1 := by
  have hp := concurrence_permAction (Equiv.swap a 2) b (psiBisep a)
  rw [permAction_swap_two_psiBisep_slocc a] at hp
  have hne2 : Equiv.swap a 2 b ≠ 2 := fun h ↦
    hba ((Equiv.swap a 2).injective (h.trans (Equiv.swap_apply_left a 2).symm))
  have hsq : concurrence (Equiv.swap a 2 b) (psiBisep 2) ^ 2 = 1 ^ 2 := by
    rw [psiBisep_two_eq_acinCanonical_slocc]
    rcases fin3_cases_slocc (Equiv.swap a 2 b) with h0 | h1 | h2
    · rw [h0, concurrence_zero_sq_acinCanonical acin_bisep_nonneg 0]; norm_num
    · rw [h1, concurrence_one_sq_acinCanonical acin_bisep_nonneg 0, acinDelta_def]; norm_num
    · exact absurd h2 hne2
  rw [← hp]
  exact (sq_eq_sq₀ (concurrence_nonneg _ _) zero_le_one).mp hsq

/-- The `W`-measure vanishes on `psiBisep a`. -/
@[simp]
theorem wMeasure_psiBisep (a : Fin 3) : wMeasure (psiBisep a) = 0 := by
  have hsq : wMeasure (psiBisep a) ^ 2 = 0 := by
    rw [← wMeasure_permAction (Equiv.swap a 2), permAction_swap_two_psiBisep_slocc a,
      psiBisep_two_eq_acinCanonical_slocc, wMeasure_sq_acinCanonical acin_bisep_nonneg 0]
    norm_num
  exact sq_eq_zero_iff.mp hsq

/-- The three-tangle vanishes on `psiBisep a`. -/
@[simp]
theorem threeTangle_psiBisep (a : Fin 3) : threeTangle (psiBisep a) = 0 := by
  rw [← threeTangle_permAction (Equiv.swap a 2), permAction_swap_two_psiBisep_slocc a,
    psiBisep_two_eq_acinCanonical_slocc, threeTangle_acinCanonical acin_bisep_nonneg 0]; norm_num

/-- The canonical `W` state `psiW` is normalized. -/
theorem isNormalizedState_psiW : QuantumInformation.IsNormalizedState psiW := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖psiW‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_real_slocc]
    simp only [Fin.sum_univ_two, psiW_apply_slocc]; norm_num
  nlinarith [norm_nonneg psiW]

/-- Every bipartite concurrence of `psiW` equals `Real.sqrt (8 / 9)`. -/
theorem concurrence_psiW (a : Fin 3) : concurrence a psiW = Real.sqrt (8 / 9) := by
  have hsq : concurrence a psiW ^ 2 = (Real.sqrt (8 / 9)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), concurrence_sq_eq_four_det]
    have hdet : (reduced₁ a psiW).det = (2 / 9 : ℂ) := by
      rw [Matrix.det_fin_two]
      rcases fin3_cases_slocc a with rfl | rfl | rfl
      · simp only [reduced₁_zero_apply, Fin.sum_univ_two, psiW_apply_slocc]; norm_num
        rw [inv_sqrt_three_mul]; norm_num
      · simp only [reduced₁_one_apply, Fin.sum_univ_two, psiW_apply_slocc]; norm_num
        rw [inv_sqrt_three_mul]; norm_num
      · simp only [reduced₁_two_apply, Fin.sum_univ_two, psiW_apply_slocc]; norm_num
        rw [inv_sqrt_three_mul]; norm_num
    rw [hdet, RCLike.re_to_complex]; norm_num
  exact (sq_eq_sq₀ (concurrence_nonneg a psiW) (Real.sqrt_nonneg _)).mp hsq

/-- The `W`-measure of `psiW` equals `Real.sqrt (16 / 27)`. -/
theorem wMeasure_psiW_eq_sqrt : wMeasure psiW = Real.sqrt (16 / 27) := by
  have hc000 : (cubicTensor psiW).ofLp (idx₃ 0 0 0) =
      (2 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 3 := by
    rw [cubicTensor_apply]
    simp only [Finset.sum_neg_distrib, mul_assoc, sum_three_eps_slocc, psiW_apply_slocc]
    norm_num; ring
  have hne000 : ∀ i j k : Fin 2, ¬(i = 0 ∧ j = 0 ∧ k = 0) →
      (cubicTensor psiW).ofLp (idx₃ i j k) = 0 := by
    intro i j k hijk
    rw [cubicTensor_apply]
    simp only [Finset.sum_neg_distrib, mul_assoc, sum_three_eps_slocc, psiW_apply_slocc]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hnorm_sq : ‖cubicTensor psiW‖ ^ 2 = 4 / 27 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin3_fin2_real_slocc]
    simp only [Fin.sum_univ_two, hc000,
      hne000 0 0 1 (by decide), hne000 0 1 0 (by decide), hne000 0 1 1 (by decide),
      hne000 1 0 0 (by decide), hne000 1 0 1 (by decide), hne000 1 1 0 (by decide),
      hne000 1 1 1 (by decide)]
    norm_num
    rw [abs_of_nonneg (Real.sqrt_nonneg 3), mul_pow, inv_pow, ← pow_mul,
      show 3 * 2 = 2 * 3 by ring, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq : wMeasure psiW ^ 2 = (Real.sqrt (16 / 27)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), wMeasure_def]; nlinarith [hnorm_sq]
  exact (sq_eq_sq₀ (wMeasure_nonneg psiW) (Real.sqrt_nonneg _)).mp hsq

/-- The `W`-measure of `psiW` equals `4 / (3 * Real.sqrt 3)`. -/
theorem wMeasure_psiW : wMeasure psiW = 4 / (3 * Real.sqrt 3) := by
  rw [wMeasure_psiW_eq_sqrt]
  have hsq : Real.sqrt (16 / 27) ^ 2 = (4 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq

/-- The three-tangle vanishes on `psiW`. -/
@[simp]
theorem threeTangle_psiW : threeTangle psiW = 0 := by
  rw [threeTangle_eq_four_norm_hyperdet]
  have hdet : cayleyHyperdet psiW = 0 := by
    rw [cayleyHyperdet_def]; simp only [psiW_apply_slocc]; norm_num
  rw [hdet, norm_zero, mul_zero]

/-- The canonical `GHZ` state `psiGHZ` is normalized. -/
theorem isNormalizedState_psiGHZ : QuantumInformation.IsNormalizedState psiGHZ := by
  rw [psiGHZ_eq_acinCanonical_slocc]
  exact isNormalizedState_acinCanonical acin_ghz_nonneg
    (by simp [Fin.sum_univ_five]; norm_num) 0

/-- Every bipartite concurrence of `psiGHZ` equals `1`. -/
@[simp]
theorem concurrence_psiGHZ (a : Fin 3) : concurrence a psiGHZ = 1 := by
  have hsq : concurrence a psiGHZ ^ 2 = 1 ^ 2 := by
    rw [psiGHZ_eq_acinCanonical_slocc]
    rcases fin3_cases_slocc a with rfl | rfl | rfl
    · rw [concurrence_zero_sq_acinCanonical acin_ghz_nonneg 0]; norm_num
    · rw [concurrence_one_sq_acinCanonical acin_ghz_nonneg 0, acinDelta_def]; norm_num
    · rw [concurrence_two_sq_acinCanonical acin_ghz_nonneg 0, acinDelta_def]; norm_num
  exact (sq_eq_sq₀ (concurrence_nonneg a psiGHZ) zero_le_one).mp hsq

/-- The `W`-measure of `psiGHZ` equals `1`. -/
@[simp]
theorem wMeasure_psiGHZ : wMeasure psiGHZ = 1 := by
  have hsq : wMeasure psiGHZ ^ 2 = 1 ^ 2 := by
    rw [psiGHZ_eq_acinCanonical_slocc, wMeasure_sq_acinCanonical acin_ghz_nonneg 0,
      norm_sq_acinCanonical acin_ghz_nonneg 0]
    simp [Fin.sum_univ_five]; norm_num
  exact (sq_eq_sq₀ (wMeasure_nonneg psiGHZ) zero_le_one).mp hsq

/-- The three-tangle of `psiGHZ` equals `1`. -/
@[simp]
theorem threeTangle_psiGHZ : threeTangle psiGHZ = 1 := by
  rw [psiGHZ_eq_acinCanonical_slocc, threeTangle_acinCanonical acin_ghz_nonneg 0]; norm_num

/-- Freudenthal triple system (FTS) rank of each three-qubit SLOCC class (`0, 1, 2, 3, 4`). -/
def ftsRank : SLOCCClass → ℕ
  | .null => 0 | .trisep => 1 | .bisep _ => 2 | .wClass => 3 | .ghzClass => 4

@[simp, grind =] lemma ftsRank_null : ftsRank .null = 0 := by rfl
@[simp, grind =] lemma ftsRank_trisep : ftsRank .trisep = 1 := by rfl
@[simp, grind =] lemma ftsRank_bisep (a : Fin 3) : ftsRank (.bisep a) = 2 := by rfl
@[simp, grind =] lemma ftsRank_wClass : ftsRank .wClass = 3 := by rfl
@[simp, grind =] lemma ftsRank_ghzClass : ftsRank .ghzClass = 4 := by rfl

/-! ### 2. Dür–Vidal–Cirac 7-Orbit LGL Classification -/

private def unitGL (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0) : GL (Fin 2) ℂ :=
  ⟨M, M.det⁻¹ • Matrix.adjugate M,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]⟩

private def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
private lemma pauliXMat_det : pauliXMat.det = -1 := by simp [pauliXMat, Matrix.det_fin_two]
private def lowerTriMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![z, 1]]
private lemma lowerTriMat_det (z : ℂ) : (lowerTriMat z).det = 1 := by
  simp [lowerTriMat, Matrix.det_fin_two]
private def upperTriMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, z], ![0, 1]]
private lemma upperTriMat_det (z : ℂ) : (upperTriMat z).det = 1 := by
  simp [upperTriMat, Matrix.det_fin_two]
private def diagGLMat (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![u, v]
private lemma diagGLMat_det (u v : ℂ) : (diagGLMat u v).det = u * v := by simp [diagGLMat]

private lemma lglEquiv_of_matrices {ψ φ : ThreeQubitVec}
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (hdet : ∀ a, (M a).det ≠ 0)
    (hact : localAction M ψ = φ) : LGLEquiv ψ φ := by
  refine lGLEquiv_equivalence.symm ((lGLEquiv_iff φ ψ).mpr ⟨fun a ↦ unitGL (M a) (hdet a), ?_⟩)
  rw [← hact]; rfl

private lemma localAction_pauliX_zero (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (localAction (singleLocalOp 0 pauliXMat) ψ).ofLp (idx₃ i j k) =
      ψ.ofLp (idx₃ (1 - i) j k) := by
  rw [localAction_singleLocalOp_zero, Fin.sum_univ_two]; fin_cases i <;> simp [pauliXMat]

private lemma localAction_lowerTri_zero (z : ℂ) (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (localAction (singleLocalOp 0 (lowerTriMat z)) ψ).ofLp (idx₃ i j k) =
      if i = 0 then ψ.ofLp (idx₃ 0 j k) else z * ψ.ofLp (idx₃ 0 j k) + ψ.ofLp (idx₃ 1 j k) := by
  rw [localAction_singleLocalOp_zero, Fin.sum_univ_two]; fin_cases i <;> simp [lowerTriMat]

private lemma localAction_upperTri_one (z : ℂ) (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (localAction (singleLocalOp 1 (upperTriMat z)) ψ).ofLp (idx₃ i j k) =
      if j = 0 then ψ.ofLp (idx₃ i 0 k) + z * ψ.ofLp (idx₃ i 1 k) else ψ.ofLp (idx₃ i 1 k) := by
  rw [localAction_singleLocalOp_one, Fin.sum_univ_two]; fin_cases j <;> simp [upperTriMat]

private lemma localAction_upperTri_two (z : ℂ) (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (localAction (singleLocalOp 2 (upperTriMat z)) ψ).ofLp (idx₃ i j k) =
      if k = 0 then ψ.ofLp (idx₃ i j 0) + z * ψ.ofLp (idx₃ i j 1) else ψ.ofLp (idx₃ i j 1) := by
  rw [localAction_singleLocalOp_two, Fin.sum_univ_two]; fin_cases k <;> simp [upperTriMat]

private lemma localAction_diag_all (u₀ v₀ u₁ v₁ u₂ v₂ : ℂ) (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (localAction ![diagGLMat u₀ v₀, diagGLMat u₁ v₁, diagGLMat u₂ v₂] ψ).ofLp (idx₃ i j k) =
      (if i = 0 then u₀ else v₀) * (if j = 0 then u₁ else v₁) *
        (if k = 0 then u₂ else v₂) * ψ.ofLp (idx₃ i j k) := by
  rw [localAction_idx₃]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [diagGLMat, Fin.sum_univ_two]

private lemma lglEquiv_singleLocalOp {ψ : ThreeQubitVec} (a : Fin 3)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0) :
    LGLEquiv ψ (localAction (singleLocalOp a M) ψ) :=
  lglEquiv_of_matrices (singleLocalOp a M)
    (fun b ↦ by by_cases hba : b = a <;> simp [hba, hM]) rfl

private lemma lglEquiv_diag_all {ψ : ThreeQubitVec} {u₀ v₀ u₁ v₁ u₂ v₂ : ℂ}
    (h₀ : u₀ * v₀ ≠ 0) (h₁ : u₁ * v₁ ≠ 0) (h₂ : u₂ * v₂ ≠ 0) :
    LGLEquiv ψ (localAction ![diagGLMat u₀ v₀, diagGLMat u₁ v₁, diagGLMat u₂ v₂] ψ) :=
  lglEquiv_of_matrices ![diagGLMat u₀ v₀, diagGLMat u₁ v₁, diagGLMat u₂ v₂]
    (fun a ↦ by
      rcases fin3_cases_slocc a with rfl | rfl | rfl
      · simpa only [Matrix.cons_val_zero, diagGLMat_det] using h₀
      · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, diagGLMat_det] using h₁
      · simpa only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          diagGLMat_det] using h₂) rfl

private lemma lglEquiv_slice0_det_zero_branch {φ₁ : ThreeQubitVec}
    (hs1 : ∀ j k : Fin 2, φ₁.ofLp (idx₃ 1 j k) = 0)
    (hdet : (Matrix.of ![![φ₁.ofLp (idx₃ 0 0 0), φ₁.ofLp (idx₃ 0 0 1)],
      ![φ₁.ofLp (idx₃ 0 1 0), φ₁.ofLp (idx₃ 0 1 1)]]).det = 0) :
    ∃ C : SLOCCClass, InSLOCCClass C φ₁ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![φ₁.ofLp (idx₃ 0 0 0), φ₁.ofLp (idx₃ 0 0 1)],
      ![φ₁.ofLp (idx₃ 0 1 0), φ₁.ofLp (idx₃ 0 1 1)]]
  let M2 : TwoQubitVec := WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ M p.1 p.2
  have hconc0 : twoQubitConcurrence M2 = 0 := by
    rw [twoQubitConcurrence_def, twoQubitQuadForm_def]
    have heq : Matrix.unflattenBipartite M2.ofLp = M := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [heq, hdet, mul_zero, norm_zero]
  have hprod : ∃ u v : EuclideanSpace ℂ (Fin 2), ∀ j k, M2.ofLp (j, k) = u.ofLp j * v.ofLp k := by
    by_contra hnot; have hpos := (twoQubitConcurrence_pos_iff_not_product M2).mpr hnot; linarith
  obtain ⟨u, v, huv⟩ := hprod
  have hφ₁ : ∀ j k, φ₁.ofLp (idx₃ 0 j k) = u.ofLp j * v.ofLp k := fun j k ↦ by
    have h := huv j k; fin_cases j <;> fin_cases k <;> simpa [M2, M] using h
  by_cases hu : u = 0
  · refine ⟨.null, ?_⟩
    rw [inSLOCCClass_iff, sloccRep_null]
    have hz : φ₁ = 0 := PiLp.ext fun σ ↦ by
      rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
      fin_cases i <;> simp [hφ₁, hs1, hu]
    exact hz ▸ lGLEquiv_equivalence.refl 0
  · by_cases hv : v = 0
    · refine ⟨.null, ?_⟩
      rw [inSLOCCClass_iff, sloccRep_null]
      have hz : φ₁ = 0 := PiLp.ext fun σ ↦ by
        rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
        fin_cases i <;> simp [hφ₁, hs1, hv]
      exact hz ▸ lGLEquiv_equivalence.refl 0
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, u.ofLp j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hu (PiLp.ext h)
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 2, v.ofLp k₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv (PiLp.ext h)
      let G₁ : Matrix (Fin 2) (Fin 2) ℂ :=
        if j₀ = 0 then Matrix.of ![![(u.ofLp 0)⁻¹, 0], ![-u.ofLp 1 * (u.ofLp 0)⁻¹, 1]]
        else Matrix.of ![![0, (u.ofLp 1)⁻¹], ![1, -u.ofLp 0 * (u.ofLp 1)⁻¹]]
      let G₂ : Matrix (Fin 2) (Fin 2) ℂ :=
        if k₀ = 0 then Matrix.of ![![(v.ofLp 0)⁻¹, 0], ![-v.ofLp 1 * (v.ofLp 0)⁻¹, 1]]
        else Matrix.of ![![0, (v.ofLp 1)⁻¹], ![1, -v.ofLp 0 * (v.ofLp 1)⁻¹]]
      have hG₁ : G₁.det ≠ 0 := by
        fin_cases j₀ <;> simpa [G₁, Matrix.det_fin_two] using hj₀
      have hG₂ : G₂.det ≠ 0 := by
        fin_cases k₀ <;> simpa [G₂, Matrix.det_fin_two] using hk₀
      have hG₁u : ∀ j : Fin 2, (∑ j' : Fin 2, G₁ j j' * u.ofLp j') = if j = 0 then 1 else 0 :=
        fun j ↦ by
          fin_cases j₀ <;> fin_cases j
          · simp only [Fin.mk_zero] at hj₀ ⊢; simp [G₁, Fin.sum_univ_two]; field_simp [hj₀]
          · simp only [Fin.mk_zero, Fin.mk_one] at hj₀ ⊢
            simp [G₁, Fin.sum_univ_two]; field_simp [hj₀]; ring
          · simp only [Fin.mk_zero, Fin.mk_one] at hj₀ ⊢
            simp [G₁, Fin.sum_univ_two]; field_simp [hj₀]
          · simp only [Fin.mk_one] at hj₀ ⊢; simp [G₁, Fin.sum_univ_two]; field_simp [hj₀]; ring
      have hG₂v : ∀ k : Fin 2, (∑ k' : Fin 2, G₂ k k' * v.ofLp k') = if k = 0 then 1 else 0 :=
        fun k ↦ by
          fin_cases k₀ <;> fin_cases k
          · simp only [Fin.mk_zero] at hk₀ ⊢; simp [G₂, Fin.sum_univ_two]; field_simp [hk₀]
          · simp only [Fin.mk_zero, Fin.mk_one] at hk₀ ⊢
            simp [G₂, Fin.sum_univ_two]; field_simp [hk₀]; ring
          · simp only [Fin.mk_zero, Fin.mk_one] at hk₀ ⊢
            simp [G₂, Fin.sum_univ_two]; field_simp [hk₀]
          · simp only [Fin.mk_one] at hk₀ ⊢; simp [G₂, Fin.sum_univ_two]; field_simp [hk₀]; ring
      let φ₂ := localAction ![1, G₁, G₂] φ₁
      have h2 : LGLEquiv φ₁ φ₂ := lglEquiv_of_matrices ![1, G₁, G₂]
        (fun a ↦ by fin_cases a <;> simp [hG₁, hG₂]) rfl
      have hket : φ₂ = ket₃ 0 0 0 := PiLp.ext fun σ ↦ by
        rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
        rw [localAction_idx₃]
        fin_cases i
        · simp only [Fin.mk_zero]
          have hact_eq : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
              ![(1 : Matrix (Fin 2) (Fin 2) ℂ), G₁, G₂] 0 0 a *
                ![(1 : Matrix (Fin 2) (Fin 2) ℂ), G₁, G₂] 1 j b *
                ![(1 : Matrix (Fin 2) (Fin 2) ℂ), G₁, G₂] 2 k c * φ₁.ofLp (idx₃ a b c)) =
              (∑ b : Fin 2, G₁ j b * u.ofLp b) * (∑ c : Fin 2, G₂ k c * v.ofLp c) := by
            simp [Fin.sum_univ_two, Matrix.one_apply, hφ₁]; ring
          rw [hact_eq, hG₁u j, hG₂v k]
          fin_cases j <;> fin_cases k <;> simp [ket₃_apply, funext_iff, Fin.forall_fin_succ]
        · simp [Fin.sum_univ_two, Matrix.one_apply, hs1, ket₃_apply, funext_iff,
          Fin.forall_fin_succ]
      refine ⟨.trisep, ?_⟩; rw [inSLOCCClass_iff, sloccRep_trisep, ← hket]; exact h2

private lemma lglEquiv_slice0_det_nz_branch {φ₁ : ThreeQubitVec}
    (hs1 : ∀ j k : Fin 2, φ₁.ofLp (idx₃ 1 j k) = 0)
    (hdet : (Matrix.of ![![φ₁.ofLp (idx₃ 0 0 0), φ₁.ofLp (idx₃ 0 0 1)],
      ![φ₁.ofLp (idx₃ 0 1 0), φ₁.ofLp (idx₃ 0 1 1)]]).det ≠ 0) :
    ∃ C : SLOCCClass, InSLOCCClass C φ₁ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![φ₁.ofLp (idx₃ 0 0 0), φ₁.ofLp (idx₃ 0 0 1)],
      ![φ₁.ofLp (idx₃ 0 1 0), φ₁.ofLp (idx₃ 0 1 1)]]
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹; have hs_ne : s ≠ 0 := by simp [s]
  let M_inv : Matrix (Fin 2) (Fin 2) ℂ := (M.det)⁻¹ • Matrix.adjugate M
  have hM_inv : M_inv * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hM_mul_inv : M * M_inv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hM_inv_det : M_inv.det ≠ 0 := fun h0 ↦ by
    have h1 : (M_inv * M).det = (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by rw [hM_inv]
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact one_ne_zero h1.symm
  let G₂ : Matrix (Fin 2) (Fin 2) ℂ := s • M_invᵀ
  have hG₂_det : G₂.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero 2 hs_ne) hM_inv_det
  let φ₂ := localAction ![1, 1, G₂] φ₁
  have h2 : LGLEquiv φ₁ φ₂ := lglEquiv_of_matrices ![1, 1, G₂]
    (fun a ↦ by fin_cases a <;> simp [hG₂_det]) rfl
  have hbisep : φ₂ = psiBisep 0 := PiLp.ext fun σ ↦ by
    rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
    rw [localAction_idx₃]
    have hprod : ∀ x y : Fin 2, (∑ c : Fin 2, G₂ x c * M y c) = if x = y then s else 0 := by
      intro x y
      have hsum : (∑ c : Fin 2, G₂ x c * M y c) = s * (∑ c : Fin 2, M y c * M_inv c x) := by
        simp only [G₂, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two]
        ring
      have hentry_T : (∑ c : Fin 2, M y c * M_inv c x) = (M * M_inv) y x := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hsum, hentry_T, hM_mul_inv, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    fin_cases i
    · simp only [Fin.mk_zero]
      have hact_eq : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
          ![(1 : Matrix (Fin 2) (Fin 2) ℂ), 1, G₂] 0 0 a *
            ![(1 : Matrix (Fin 2) (Fin 2) ℂ), 1, G₂] 1 j b *
            ![(1 : Matrix (Fin 2) (Fin 2) ℂ), 1, G₂] 2 k c * φ₁.ofLp (idx₃ a b c)) =
          ∑ c : Fin 2, G₂ k c * M j c := by
        simp only [Fin.sum_univ_two, M, Matrix.of_apply]; fin_cases j <;> simp
      rw [hact_eq, hprod k j]; fin_cases j <;> fin_cases k <;> simp [psiBisep_zero_apply_slocc, s]
    · simp only [Fin.mk_one]
      simp [Fin.sum_univ_two, Matrix.one_apply, hs1, psiBisep_zero_apply_slocc]
  refine ⟨.bisep 0, ?_⟩; rw [inSLOCCClass_iff, sloccRep_bisep, ← hbisep]; exact h2

private lemma lglEquiv_slice0_zero_case {φ : ThreeQubitVec}
    (h000 : φ.ofLp (idx₃ 0 0 0) = 0) (h001 : φ.ofLp (idx₃ 0 0 1) = 0)
    (h010 : φ.ofLp (idx₃ 0 1 0) = 0) (h011 : φ.ofLp (idx₃ 0 1 1) = 0) :
    ∃ C : SLOCCClass, InSLOCCClass C φ := by
  let φ₁ := localAction (singleLocalOp 0 pauliXMat) φ
  have h1 : LGLEquiv φ φ₁ := lglEquiv_singleLocalOp 0 pauliXMat (by simp [pauliXMat_det])
  have hs1 : ∀ j k : Fin 2, φ₁.ofLp (idx₃ 1 j k) = 0 := fun j k ↦ by
    rw [localAction_pauliX_zero]; fin_cases j <;> fin_cases k <;> simp [h000, h001, h010, h011]
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![φ₁.ofLp (idx₃ 0 0 0), φ₁.ofLp (idx₃ 0 0 1)],
      ![φ₁.ofLp (idx₃ 0 1 0), φ₁.ofLp (idx₃ 0 1 1)]]
  obtain ⟨C, hC⟩ : ∃ C : SLOCCClass, InSLOCCClass C φ₁ := by
    by_cases hdet : M.det = 0
    · exact lglEquiv_slice0_det_zero_branch hs1 hdet
    · exact lglEquiv_slice0_det_nz_branch hs1 hdet
  exact ⟨C, (inSLOCCClass_iff C φ).mpr
    (lGLEquiv_equivalence.trans h1 ((inSLOCCClass_iff C φ₁).mp hC))⟩

private lemma lglEquiv_acin_pos_eta4_zero {η : Fin 5 → ℝ} (hη : ∀ i, 0 ≤ η i) (θ : ℝ)
    (h0 : 0 < η 0) (h4 : η 4 = 0) : ∃ C : SLOCCClass, InSLOCCClass C (acinCanonical η θ) := by
  let s0 : ℂ := Real.sqrt (η 0)
  let s1 : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * (Real.sqrt (η 1) : ℂ)
  let s2 : ℂ := Real.sqrt (η 2); let s3 : ℂ := Real.sqrt (η 3)
  have hs0_ne : s0 ≠ 0 := by simp [s0, Real.sqrt_ne_zero'.mpr h0]
  let φ₁ := localAction (singleLocalOp 0 (lowerTriMat (-s1 / s0))) (acinCanonical η θ)
  have h1 : LGLEquiv (acinCanonical η θ) φ₁ :=
    lglEquiv_singleLocalOp 0 (lowerTriMat (-s1 / s0)) (by simp [lowerTriMat_det])
  have h100 : φ₁.ofLp (idx₃ 1 0 0) = 0 := by
    rw [localAction_lowerTri_zero]; simp [acinCanonical_apply, s0, s1]; field_simp; ring
  have hφ₁ : φ₁.ofLp (idx₃ 0 0 0) = s0 ∧ φ₁.ofLp (idx₃ 0 0 1) = 0 ∧
      φ₁.ofLp (idx₃ 0 1 0) = 0 ∧ φ₁.ofLp (idx₃ 0 1 1) = 0 ∧
      φ₁.ofLp (idx₃ 1 0 1) = s2 ∧ φ₁.ofLp (idx₃ 1 1 0) = s3 ∧ φ₁.ofLp (idx₃ 1 1 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [localAction_lowerTri_zero]; simp [acinCanonical_apply, s0, s2, s3, h4]
  by_cases h2 : η 2 = 0
  · by_cases h3 : η 3 = 0
    · let φ₂ := localAction ![diagGLMat s0⁻¹ 1, 1, 1] φ₁
      have h2gl : LGLEquiv φ₁ φ₂ := lglEquiv_of_matrices ![diagGLMat s0⁻¹ 1, 1, 1]
        (fun a ↦ by fin_cases a <;> simp [diagGLMat_det, hs0_ne]) rfl
      have hket : φ₂ = ket₃ 0 0 0 := PiLp.ext fun σ ↦ by
        rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
        rw [localAction_idx₃]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [Fin.sum_univ_two, Matrix.one_apply, diagGLMat, hφ₁.1, hφ₁.2.1, hφ₁.2.2.1,
            hφ₁.2.2.2.1, h100, hφ₁.2.2.2.2.1, hφ₁.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2,
            s2, s3, h2, h3, hs0_ne, ket₃_apply, funext_iff, Fin.forall_fin_succ]
      refine ⟨.trisep, ?_⟩; rw [inSLOCCClass_iff, sloccRep_trisep, ← hket]
      exact lGLEquiv_equivalence.trans h1 h2gl
    · have h3pos : 0 < η 3 := lt_of_le_of_ne (hη 3) (Ne.symm h3)
      have hs3_ne : s3 ≠ 0 := by simp [s3, Real.sqrt_ne_zero'.mpr h3pos]
      let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹; have hr2_ne : r2 ≠ 0 := by simp [r2]
      let φ₂ := localAction ![diagGLMat (r2 / s0) (r2 / s3), 1, 1] φ₁
      have h2gl : LGLEquiv φ₁ φ₂ :=
        lglEquiv_of_matrices ![diagGLMat (r2 / s0) (r2 / s3), 1, 1]
          (fun a ↦ by fin_cases a <;> simp [diagGLMat_det, hr2_ne, hs0_ne, hs3_ne]) rfl
      have hbisep : φ₂ = psiBisep 2 := PiLp.ext fun σ ↦ by
        rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
        rw [localAction_idx₃]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [Fin.sum_univ_two, Matrix.one_apply, diagGLMat, hφ₁.1, hφ₁.2.1, hφ₁.2.2.1,
            hφ₁.2.2.2.1, h100, hφ₁.2.2.2.2.1, hφ₁.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2,
            s2, h2, hs0_ne, hs3_ne, psiBisep_two_apply_slocc, r2]
      refine ⟨.bisep 2, ?_⟩; rw [inSLOCCClass_iff, sloccRep_bisep, ← hbisep]
      exact lGLEquiv_equivalence.trans h1 h2gl
  · have h2pos : 0 < η 2 := lt_of_le_of_ne (hη 2) (Ne.symm h2)
    have hs2_ne : s2 ≠ 0 := by simp [s2, Real.sqrt_ne_zero'.mpr h2pos]
    by_cases h3 : η 3 = 0
    · let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹; have hr2_ne : r2 ≠ 0 := by simp [r2]
      let φ₂ := localAction ![diagGLMat (r2 / s0) (r2 / s2), 1, 1] φ₁
      have h2gl : LGLEquiv φ₁ φ₂ :=
        lglEquiv_of_matrices ![diagGLMat (r2 / s0) (r2 / s2), 1, 1]
          (fun a ↦ by fin_cases a <;> simp [diagGLMat_det, hr2_ne, hs0_ne, hs2_ne]) rfl
      have hbisep : φ₂ = psiBisep 1 := PiLp.ext fun σ ↦ by
        rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
        rw [localAction_idx₃]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [Fin.sum_univ_two, Matrix.one_apply, diagGLMat, hφ₁.1, hφ₁.2.1, hφ₁.2.2.1,
            hφ₁.2.2.2.1, h100, hφ₁.2.2.2.2.1, hφ₁.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2,
            s3, h3, hs0_ne, hs2_ne, psiBisep_one_apply_slocc, r2]
      refine ⟨.bisep 1, ?_⟩; rw [inSLOCCClass_iff, sloccRep_bisep, ← hbisep]
      exact lGLEquiv_equivalence.trans h1 h2gl
    · have h3pos : 0 < η 3 := lt_of_le_of_ne (hη 3) (Ne.symm h3)
      have hs3_ne : s3 ≠ 0 := by simp [s3, Real.sqrt_ne_zero'.mpr h3pos]
      let φ₂ := localAction (singleLocalOp 0 pauliXMat) φ₁
      have h2gl : LGLEquiv φ₁ φ₂ := lglEquiv_singleLocalOp 0 pauliXMat (by simp [pauliXMat_det])
      let r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹; have hr3_ne : r3 ≠ 0 := by simp [r3]
      let φ₃ := localAction
        ![diagGLMat (r3 / s2) (r3 / s0), diagGLMat 1 (s2 / s3), diagGLMat 1 1] φ₂
      have h3gl : LGLEquiv φ₂ φ₃ :=
        lglEquiv_diag_all (mul_ne_zero (div_ne_zero hr3_ne hs2_ne) (div_ne_zero hr3_ne hs0_ne))
          (mul_ne_zero one_ne_zero (div_ne_zero hs2_ne hs3_ne))
            (mul_ne_zero one_ne_zero one_ne_zero)
      have hw : φ₃ = psiW := PiLp.ext fun σ ↦ by
        rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
        rw [localAction_diag_all]; simp only [φ₂, localAction_pauliX_zero]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [hφ₁.1, hφ₁.2.1, hφ₁.2.2.1, hφ₁.2.2.2.1, h100, hφ₁.2.2.2.2.1,
            hφ₁.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2, psiW_apply_slocc, r3] <;> field_simp
      refine ⟨.wClass, ?_⟩; rw [inSLOCCClass_iff, sloccRep_wClass, ← hw]
      exact lGLEquiv_equivalence.trans h1 (lGLEquiv_equivalence.trans h2gl h3gl)

private lemma lglEquiv_acin_pos_eta4_pos {η : Fin 5 → ℝ} (θ : ℝ) (h0 : 0 < η 0) (h4pos : 0 < η 4) :
    InSLOCCClass .ghzClass (acinCanonical η θ) := by
  let s0 : ℂ := Real.sqrt (η 0)
  let s1 : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * (Real.sqrt (η 1) : ℂ)
  let s2 : ℂ := Real.sqrt (η 2); let s3 : ℂ := Real.sqrt (η 3); let s4 : ℂ := Real.sqrt (η 4)
  have hs0_ne : s0 ≠ 0 := by simp [s0, Real.sqrt_ne_zero'.mpr h0]
  have hs4_ne : s4 ≠ 0 := by simp [s4, Real.sqrt_ne_zero'.mpr h4pos]
  let φ₁ := localAction (singleLocalOp 2 (upperTriMat (-s3 / s4))) (acinCanonical η θ)
  have h1 : LGLEquiv (acinCanonical η θ) φ₁ :=
    lglEquiv_singleLocalOp 2 (upperTriMat (-s3 / s4)) (by simp [upperTriMat_det])
  have h110 : φ₁.ofLp (idx₃ 1 1 0) = 0 := by
    rw [localAction_upperTri_two]; simp [acinCanonical_apply, s3, s4]; field_simp; ring
  have hφ₁ : φ₁.ofLp (idx₃ 0 0 0) = s0 ∧ φ₁.ofLp (idx₃ 0 0 1) = 0 ∧
      φ₁.ofLp (idx₃ 0 1 0) = 0 ∧ φ₁.ofLp (idx₃ 0 1 1) = 0 ∧
      φ₁.ofLp (idx₃ 1 0 0) = s1 + (-s3 / s4) * s2 ∧
      φ₁.ofLp (idx₃ 1 0 1) = s2 ∧ φ₁.ofLp (idx₃ 1 1 1) = s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [localAction_upperTri_two]; simp [acinCanonical_apply, s0, s1, s2, s3, s4]
  let φ₂ := localAction (singleLocalOp 1 (upperTriMat (-s2 / s4))) φ₁
  have h2 : LGLEquiv φ₁ φ₂ :=
    lglEquiv_singleLocalOp 1 (upperTriMat (-s2 / s4)) (by simp [upperTriMat_det])
  have h101 : φ₂.ofLp (idx₃ 1 0 1) = 0 := by
    rw [localAction_upperTri_one]; simp [hφ₁.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2]; field_simp; ring
  have hφ₂ : φ₂.ofLp (idx₃ 0 0 0) = s0 ∧ φ₂.ofLp (idx₃ 0 0 1) = 0 ∧
      φ₂.ofLp (idx₃ 0 1 0) = 0 ∧ φ₂.ofLp (idx₃ 0 1 1) = 0 ∧
      φ₂.ofLp (idx₃ 1 0 0) = φ₁.ofLp (idx₃ 1 0 0) ∧
      φ₂.ofLp (idx₃ 1 1 0) = 0 ∧ φ₂.ofLp (idx₃ 1 1 1) = s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [localAction_upperTri_one]; simp [hφ₁.1, hφ₁.2.1, hφ₁.2.2.1, hφ₁.2.2.2.1,
      hφ₁.2.2.2.2.1, h110, hφ₁.2.2.2.2.2.2]
  let u := φ₂.ofLp (idx₃ 1 0 0)
  let φ₃ := localAction (singleLocalOp 0 (lowerTriMat (-u / s0))) φ₂
  have h3 : LGLEquiv φ₂ φ₃ :=
    lglEquiv_singleLocalOp 0 (lowerTriMat (-u / s0)) (by simp [lowerTriMat_det])
  have h100 : φ₃.ofLp (idx₃ 1 0 0) = 0 := by
    rw [localAction_lowerTri_zero]; simp [hφ₂.1, u]; field_simp; ring
  have hφ₃ : φ₃.ofLp (idx₃ 0 0 0) = s0 ∧ φ₃.ofLp (idx₃ 0 0 1) = 0 ∧
      φ₃.ofLp (idx₃ 0 1 0) = 0 ∧ φ₃.ofLp (idx₃ 0 1 1) = 0 ∧
      φ₃.ofLp (idx₃ 1 0 1) = 0 ∧ φ₃.ofLp (idx₃ 1 1 0) = 0 ∧ φ₃.ofLp (idx₃ 1 1 1) = s4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [localAction_lowerTri_zero]; simp [hφ₂.1, hφ₂.2.1, hφ₂.2.2.1, hφ₂.2.2.2.1,
      h101, hφ₂.2.2.2.2.2.1, hφ₂.2.2.2.2.2.2]
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹; have hr2_ne : r2 ≠ 0 := by simp [r2]
  let φ₄ := localAction ![diagGLMat (r2 / s0) (r2 / s4), 1, 1] φ₃
  have h4gl : LGLEquiv φ₃ φ₄ :=
    lglEquiv_of_matrices ![diagGLMat (r2 / s0) (r2 / s4), 1, 1]
      (fun a ↦ by fin_cases a <;> simp [diagGLMat_det, hr2_ne, hs0_ne, hs4_ne]) rfl
  have hghz : φ₄ = psiGHZ := PiLp.ext fun σ ↦ by
    rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
    rw [localAction_idx₃]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, Matrix.one_apply, diagGLMat, hφ₃.1, hφ₃.2.1, hφ₃.2.2.1,
        hφ₃.2.2.2.1, h100, hφ₃.2.2.2.2.1, hφ₃.2.2.2.2.2.1, hφ₃.2.2.2.2.2.2,
        hs0_ne, hs4_ne, psiGHZ_apply_slocc, r2]
  rw [inSLOCCClass_iff, sloccRep_ghzClass, ← hghz]
  exact lGLEquiv_equivalence.trans h1
    (lGLEquiv_equivalence.trans h2 (lGLEquiv_equivalence.trans h3 h4gl))

/-- Every three-qubit vector belongs to at least one of the seven SLOCC classes (`Dür--Vidal--Cirac`
classification). -/
theorem exists_inSLOCCClass (ψ : ThreeQubitVec) : ∃ C : SLOCCClass, InSLOCCClass C ψ := by
  obtain ⟨η, θ, hη, _, _, _, hlu⟩ := exists_lu_acinCanonical ψ
  have hlgl : LGLEquiv ψ (acinCanonical η θ) := lUEquiv_implies_lGLEquiv hlu
  have hcanon : ∃ C : SLOCCClass, InSLOCCClass C (acinCanonical η θ) := by
    by_cases h0 : η 0 = 0
    · apply lglEquiv_slice0_zero_case <;> simp [acinCanonical_apply, h0]
    · have h0pos : 0 < η 0 := lt_of_le_of_ne (hη 0) (Ne.symm h0)
      by_cases h4 : η 4 = 0
      · exact lglEquiv_acin_pos_eta4_zero hη θ h0pos h4
      · exact ⟨.ghzClass, lglEquiv_acin_pos_eta4_pos θ h0pos (lt_of_le_of_ne (hη 4) (Ne.symm h4))⟩
  obtain ⟨C, hC⟩ := hcanon
  exact ⟨C, (inSLOCCClass_iff C ψ).mpr
    (lGLEquiv_equivalence.trans hlgl ((inSLOCCClass_iff C _).mp hC))⟩

private lemma lglEquiv_norm_eq_zero_iff {ψ φ : ThreeQubitVec} (h : LGLEquiv ψ φ) :
    ‖ψ‖ = 0 ↔ ‖φ‖ = 0 := by
  obtain ⟨G, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
  constructor
  · intro h0
    have hloc : localAction (fun a ↦ (G a : Matrix (Fin 2) (Fin 2) ℂ)) φ = 0 := norm_eq_zero.mp h0
    have hinv := congrArg
      (localAction (fun a ↦ (((G a)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))) hloc
    rw [← localAction_mul, show (fun a : Fin 3 ↦
        (((G a)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (G a : Matrix (Fin 2) (Fin 2) ℂ)) = fun _ ↦ 1 from funext fun a ↦ (G a).inv_mul,
      localAction_one, localAction_def, WithLp.ofLp_zero, Matrix.mulVec_zero] at hinv
    simp [hinv]
  · intro h0; have hφ : φ = 0 := norm_eq_zero.mp h0
    rw [hφ, localAction_def, WithLp.ofLp_zero, Matrix.mulVec_zero]; simp

private lemma sloccRep_norm_eq_zero_iff (C : SLOCCClass) : ‖sloccRep C‖ = 0 ↔ C = .null := by
  cases C with
  | null => simp
  | trisep => simp [(QuantumInformation.isNormalizedState_iff _).mp isNormalizedState_ket000]
  | bisep a => simp [(QuantumInformation.isNormalizedState_iff _).mp (isNormalizedState_psiBisep a)]
  | wClass => simp [(QuantumInformation.isNormalizedState_iff _).mp isNormalizedState_psiW]
  | ghzClass => simp [(QuantumInformation.isNormalizedState_iff _).mp isNormalizedState_psiGHZ]

private lemma sloccRep_threeTangle_ne_zero_iff (C : SLOCCClass) :
    threeTangle (sloccRep C) ≠ 0 ↔ C = .ghzClass := by cases C <;> simp

private lemma sloccRep_wMeasure_ne_zero_iff (C : SLOCCClass) :
    wMeasure (sloccRep C) ≠ 0 ↔ C = .wClass ∨ C = .ghzClass := by
  cases C with
  | null => simp
  | trisep => simp
  | bisep a => simp
  | wClass =>
    have hpos : 0 < wMeasure psiW := by
      rw [wMeasure_psiW_eq_sqrt]; exact Real.sqrt_pos.mpr (by norm_num)
    simp [hpos.ne']
  | ghzClass => simp

private lemma sloccRep_concurrence_eq_zero_iff (a : Fin 3) (C : SLOCCClass) :
    concurrence a (sloccRep C) = 0 ↔ C = .null ∨ C = .trisep ∨ C = .bisep a := by
  cases C with
  | null => simp
  | trisep => simp
  | bisep b =>
    by_cases hba : b = a
    · subst hba; simp
    · simp [concurrence_ne_psiBisep (Ne.symm hba), hba]
  | wClass =>
    have hpos : 0 < concurrence a psiW := by
      rw [concurrence_psiW]; exact Real.sqrt_pos.mpr (by norm_num)
    simp [hpos.ne']
  | ghzClass => simp

private lemma sloccClass_eq_of_lglEquiv_rep {C₁ C₂ : SLOCCClass}
    (hlgl : LGLEquiv (sloccRep C₁) (sloccRep C₂)) : C₁ = C₂ := by
  have hn := lglEquiv_norm_eq_zero_iff hlgl
  have ht := not_congr (threeTangle_lgl_eq_zero_iff hlgl)
  have hw := not_congr (wMeasure_lgl_eq_zero_iff hlgl)
  have hc (a : Fin 3) := concurrence_lgl_eq_zero_iff a hlgl
  rw [sloccRep_norm_eq_zero_iff, sloccRep_norm_eq_zero_iff] at hn
  simp_rw [← ne_eq] at ht hw
  rw [sloccRep_threeTangle_ne_zero_iff, sloccRep_threeTangle_ne_zero_iff] at ht
  rw [sloccRep_wMeasure_ne_zero_iff, sloccRep_wMeasure_ne_zero_iff] at hw
  simp_rw [sloccRep_concurrence_eq_zero_iff] at hc
  cases C₁ with
  | null => exact (hn.mp rfl).symm
  | trisep =>
    cases C₂ with
    | null => exact hn.mpr rfl
    | trisep => rfl
    | bisep b =>
      have hne : (otherPair b).1 ≠ b := by fin_cases b <;> simp
      rcases (hc (otherPair b).1).mp (Or.inr (Or.inl rfl)) with h | h | h
      · cases h
      · cases h
      · exact absurd (SLOCCClass.bisep.inj h).symm hne
    | wClass => rcases hw.mpr (Or.inl rfl) with h | h <;> cases h
    | ghzClass => exact ht.mpr rfl
  | bisep a =>
    cases C₂ with
    | null => exact hn.mpr rfl
    | trisep =>
      have hne : (otherPair a).1 ≠ a := by fin_cases a <;> simp
      rcases (hc (otherPair a).1).mpr (Or.inr (Or.inl rfl)) with h | h | h
      · cases h
      · cases h
      · exact absurd (SLOCCClass.bisep.inj h).symm hne
    | bisep b =>
      rcases (hc a).mp (Or.inr (Or.inr rfl)) with h | h | h
      · cases h
      · cases h
      · exact congrArg SLOCCClass.bisep (SLOCCClass.bisep.inj h).symm
    | wClass => rcases hw.mpr (Or.inl rfl) with h | h <;> cases h
    | ghzClass => exact ht.mpr rfl
  | wClass =>
    cases C₂ with
    | null => exact hn.mpr rfl
    | trisep => rcases hw.mp (Or.inl rfl) with h | h <;> cases h
    | bisep b => rcases hw.mp (Or.inl rfl) with h | h <;> cases h
    | wClass => rfl
    | ghzClass => exact ht.mpr rfl
  | ghzClass => exact (ht.mp rfl).symm

/-- The seven SLOCC classes are pairwise disjoint (`C₁ = C₂` whenever `ψ` belongs to both). -/
theorem inSLOCCClass_unique {C₁ C₂ : SLOCCClass} {ψ : ThreeQubitVec}
    (h₁ : InSLOCCClass C₁ ψ) (h₂ : InSLOCCClass C₂ ψ) : C₁ = C₂ :=
  sloccClass_eq_of_lglEquiv_rep
    (lGLEquiv_equivalence.trans (lGLEquiv_equivalence.symm ((inSLOCCClass_iff C₁ ψ).mp h₁))
      ((inSLOCCClass_iff C₂ ψ).mp h₂))

/-- Every three-qubit vector belongs to a unique SLOCC class. -/
theorem existsUnique_inSLOCCClass (ψ : ThreeQubitVec) : ∃! C : SLOCCClass, InSLOCCClass C ψ := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  exact ⟨C, hC, fun C' hC' ↦ inSLOCCClass_unique hC' hC⟩

/-! ### 3. Full Table 1 Characterizations and Product Forms -/

private lemma pos_iff_ne_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < x ↔ x ≠ 0 :=
  ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hx (Ne.symm h)⟩

/-- Table 1 row 0: `InSLOCCClass .null ψ ↔ ψ = 0`. -/
theorem inSLOCCClass_null_iff (ψ : ThreeQubitVec) : InSLOCCClass .null ψ ↔ ψ = 0 := by
  rw [inSLOCCClass_iff, sloccRep_null]
  constructor
  · intro h; exact norm_eq_zero.mp ((lglEquiv_norm_eq_zero_iff h).mpr (by simp))
  · rintro rfl; exact lGLEquiv_equivalence.refl 0

/-- Table 1 row 1: `InSLOCCClass .trisep ψ ↔ 0 < ‖ψ‖ ∧ ∀ a, concurrence a ψ = 0`. -/
theorem inSLOCCClass_trisep_iff (ψ : ThreeQubitVec) :
    InSLOCCClass .trisep ψ ↔ 0 < ‖ψ‖ ∧ ∀ a, concurrence a ψ = 0 := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
  have hn := lglEquiv_norm_eq_zero_iff hlgl
  have hc (a : Fin 3) := concurrence_lgl_eq_zero_iff a hlgl
  rw [pos_iff_ne_zero_of_nonneg (norm_nonneg ψ), ne_eq, hn, sloccRep_norm_eq_zero_iff]
  simp_rw [hc, sloccRep_concurrence_eq_zero_iff]
  constructor
  · intro htri; cases inSLOCCClass_unique htri hC
    exact ⟨by simp, fun a ↦ Or.inr (Or.inl rfl)⟩
  · rintro ⟨hnull, hall⟩
    cases C with
    | null => exact absurd rfl hnull
    | trisep => exact hC
    | bisep b =>
      rcases fin3_cases_slocc b with rfl | rfl | rfl
      · rcases hall 1 with h | h | h <;> cases h
      · rcases hall 0 with h | h | h <;> cases h
      · rcases hall 0 with h | h | h <;> cases h
    | wClass => rcases hall 0 with h | h | h <;> cases h
    | ghzClass => rcases hall 0 with h | h | h <;> cases h

/-- Table 1 rows 2--4: biseparable class `InSLOCCClass (.bisep a) ψ`. -/
theorem inSLOCCClass_bisep_iff (a : Fin 3) (ψ : ThreeQubitVec) :
    InSLOCCClass (.bisep a) ψ ↔
      0 < ‖ψ‖ ∧ concurrence a ψ = 0 ∧
        0 < concurrence (otherPair a).1 ψ ∧ 0 < concurrence (otherPair a).2 ψ := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
  have hn := lglEquiv_norm_eq_zero_iff hlgl
  have hc (x : Fin 3) := concurrence_lgl_eq_zero_iff x hlgl
  rw [pos_iff_ne_zero_of_nonneg (norm_nonneg ψ), ne_eq, hn, sloccRep_norm_eq_zero_iff,
    pos_iff_ne_zero_of_nonneg (concurrence_nonneg _ _),
    pos_iff_ne_zero_of_nonneg (concurrence_nonneg _ _), ne_eq, ne_eq]
  simp_rw [hc, sloccRep_concurrence_eq_zero_iff]
  have h1a : (otherPair a).1 ≠ a := by fin_cases a <;> simp
  have h2a : (otherPair a).2 ≠ a := by fin_cases a <;> simp
  constructor
  · intro ha; cases inSLOCCClass_unique ha hC
    refine ⟨by simp, Or.inr (Or.inr rfl), ?_, ?_⟩
    · rintro (h | h | h) <;> [cases h; cases h; exact h1a (SLOCCClass.bisep.inj h).symm]
    · rintro (h | h | h) <;> [cases h; cases h; exact h2a (SLOCCClass.bisep.inj h).symm]
  · rintro ⟨hnull, ha, hb, _⟩
    cases C with
    | null => exact absurd rfl hnull
    | trisep => exact absurd (Or.inr (Or.inl rfl)) hb
    | bisep x =>
      rcases ha with h | h | h
      · cases h
      · cases h
      · cases SLOCCClass.bisep.inj h; exact hC
    | wClass => rcases ha with h | h | h <;> cases h
    | ghzClass => rcases ha with h | h | h <;> cases h

/-- Table 1 row 5: `W`-class characterization
`InSLOCCClass .wClass ψ ↔ 0 < wMeasure ψ ∧ threeTangle ψ = 0`. -/
theorem inSLOCCClass_wClass_iff (ψ : ThreeQubitVec) :
    InSLOCCClass .wClass ψ ↔ 0 < wMeasure ψ ∧ threeTangle ψ = 0 := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
  have hw : wMeasure ψ ≠ 0 ↔ wMeasure (sloccRep C) ≠ 0 := not_congr (wMeasure_lgl_eq_zero_iff hlgl)
  have ht0 : threeTangle ψ = 0 ↔ C ≠ .ghzClass := by
    rw [threeTangle_lgl_eq_zero_iff hlgl, ← not_ne_iff, sloccRep_threeTangle_ne_zero_iff]
  rw [pos_iff_ne_zero_of_nonneg (wMeasure_nonneg ψ), hw, sloccRep_wMeasure_ne_zero_iff, ht0]
  constructor
  · intro hW; cases inSLOCCClass_unique hW hC; exact ⟨Or.inl rfl, by simp⟩
  · rintro ⟨(rfl | rfl), hghz⟩
    · exact hC
    · exact absurd rfl hghz

/-- Table 1 row 6: `GHZ`-class characterization
`InSLOCCClass .ghzClass ψ ↔ 0 < threeTangle ψ`. -/
theorem inSLOCCClass_ghzClass_iff (ψ : ThreeQubitVec) :
    InSLOCCClass .ghzClass ψ ↔ 0 < threeTangle ψ := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
  have ht : threeTangle ψ ≠ 0 ↔ threeTangle (sloccRep C) ≠ 0 :=
    not_congr (threeTangle_lgl_eq_zero_iff hlgl)
  rw [pos_iff_ne_zero_of_nonneg (threeTangle_nonneg ψ), ht, sloccRep_threeTangle_ne_zero_iff]
  constructor
  · intro hG; cases inSLOCCClass_unique hG hC; rfl
  · rintro rfl; exact hC

/-- Faithfulness of three-tangle: `0 < threeTangle ψ ↔ InSLOCCClass .ghzClass ψ`. -/
theorem threeTangle_pos_iff (ψ : ThreeQubitVec) :
    0 < threeTangle ψ ↔ InSLOCCClass .ghzClass ψ := (inSLOCCClass_ghzClass_iff ψ).symm

/-- Faithfulness of `W`-measure:
`0 < wMeasure ψ ↔ InSLOCCClass .wClass ψ ∨ InSLOCCClass .ghzClass ψ`. -/
theorem wMeasure_pos_iff (ψ : ThreeQubitVec) :
    0 < wMeasure ψ ↔ InSLOCCClass .wClass ψ ∨ InSLOCCClass .ghzClass ψ := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
  have hw : wMeasure ψ ≠ 0 ↔ wMeasure (sloccRep C) ≠ 0 := not_congr (wMeasure_lgl_eq_zero_iff hlgl)
  rw [pos_iff_ne_zero_of_nonneg (wMeasure_nonneg ψ), hw, sloccRep_wMeasure_ne_zero_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hC
    · exact Or.inr hC
  · rintro (h | h)
    · cases inSLOCCClass_unique h hC; exact Or.inl rfl
    · cases inSLOCCClass_unique h hC; exact Or.inr rfl

/-- Faithfulness of bipartite concurrence `concurrence a ψ`: positive iff `ψ` is in `bisep b`,
`bisep c`, `wClass`, or `ghzClass`. -/
theorem concurrence_pos_iff (a : Fin 3) (ψ : ThreeQubitVec) :
    0 < concurrence a ψ ↔
      InSLOCCClass (.bisep (otherPair a).1) ψ ∨
        InSLOCCClass (.bisep (otherPair a).2) ψ ∨
        InSLOCCClass .wClass ψ ∨
        InSLOCCClass .ghzClass ψ := by
  obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
  have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
  have hc : concurrence a ψ ≠ 0 ↔ concurrence a (sloccRep C) ≠ 0 :=
    not_congr (concurrence_lgl_eq_zero_iff a hlgl)
  rw [pos_iff_ne_zero_of_nonneg (concurrence_nonneg a ψ), hc, ne_eq,
    sloccRep_concurrence_eq_zero_iff]
  have hdisj : ∀ x : Fin 3, x = a ∨ x = (otherPair a).1 ∨ x = (otherPair a).2 := fun x ↦ by
    fin_cases a <;> fin_cases x <;> simp
  have h1a : (otherPair a).1 ≠ a := by fin_cases a <;> simp
  have h2a : (otherPair a).2 ≠ a := by fin_cases a <;> simp
  constructor
  · intro hnot
    cases C with
    | null => exact absurd (Or.inl rfl) hnot
    | trisep => exact absurd (Or.inr (Or.inl rfl)) hnot
    | bisep x =>
      rcases hdisj x with rfl | rfl | rfl
      · exact absurd (Or.inr (Or.inr rfl)) hnot
      · exact Or.inl hC
      · exact Or.inr (Or.inl hC)
    | wClass => exact Or.inr (Or.inr (Or.inl hC))
    | ghzClass => exact Or.inr (Or.inr (Or.inr hC))
  · rintro (h | h | h | h)
    · cases inSLOCCClass_unique h hC
      rintro (h' | h' | h') <;> [cases h'; cases h'; exact h1a (SLOCCClass.bisep.inj h')]
    · cases inSLOCCClass_unique h hC
      rintro (h' | h' | h') <;> [cases h'; cases h'; exact h2a (SLOCCClass.bisep.inj h')]
    · cases inSLOCCClass_unique h hC; rintro (h' | h' | h') <;> cases h'
    · cases inSLOCCClass_unique h hC; rintro (h' | h' | h') <;> cases h'

/-- A three-qubit vector is triseparable if it is a tensor product $v_0 \otimes v_1 \otimes v_2$ of
single-qubit vectors. -/
def IsTriseparable (ψ : ThreeQubitVec) : Prop :=
  ∃ v : Fin 3 → Fin 2 → ℂ, ∀ σ : Fin 3 → Fin 2, ψ.ofLp σ = v 0 (σ 0) * v 1 (σ 1) * v 2 (σ 2)

lemma isTriseparable_iff (ψ : ThreeQubitVec) :
    IsTriseparable ψ ↔
      ∃ v : Fin 3 → Fin 2 → ℂ, ∀ σ : Fin 3 → Fin 2, ψ.ofLp σ = v 0 (σ 0) * v 1 (σ 1) * v 2 (σ 2) :=
  Iff.rfl

/-- A three-qubit vector is cut-separable across `a | bc` if it factors as a product of a qubit-`a`
vector and a two-qubit vector on `(otherPair a).1, (otherPair a).2`. -/
def IsCutSeparable (a : Fin 3) (ψ : ThreeQubitVec) : Prop :=
  ∃ (u : Fin 2 → ℂ) (w : Fin 2 × Fin 2 → ℂ),
    ∀ σ : Fin 3 → Fin 2, ψ.ofLp σ = u (σ a) * w (σ (otherPair a).1, σ (otherPair a).2)

lemma isCutSeparable_iff (a : Fin 3) (ψ : ThreeQubitVec) :
    IsCutSeparable a ψ ↔
      ∃ (u : Fin 2 → ℂ) (w : Fin 2 × Fin 2 → ℂ),
        ∀ σ : Fin 3 → Fin 2, ψ.ofLp σ = u (σ a) * w (σ (otherPair a).1, σ (otherPair a).2) :=
  Iff.rfl

private lemma concurrence_zero_iff_minors (φ : ThreeQubitVec) :
    concurrence 0 φ = 0 ↔
      ∀ p q : Fin 2 × Fin 2,
        φ.ofLp (idx₃ 0 p.1 p.2) * φ.ofLp (idx₃ 1 q.1 q.2) =
          φ.ofLp (idx₃ 0 q.1 q.2) * φ.ofLp (idx₃ 1 p.1 p.2) := by
  rw [concurrence_eq_zero_iff, otherPair_zero]
  have hqt1 : quadTensor 1 φ = 0 ↔ ∀ j j' : Fin 2, (quadTensor 1 φ).ofLp (j, j') = 0 :=
    ⟨fun h j j' ↦ by rw [h]; simp, fun h ↦ PiLp.ext fun ⟨j, j'⟩ ↦ h j j'⟩
  have hqt2 : quadTensor 2 φ = 0 ↔ ∀ k k' : Fin 2, (quadTensor 2 φ).ofLp (k, k') = 0 :=
    ⟨fun h k k' ↦ by rw [h]; simp, fun h ↦ PiLp.ext fun ⟨k, k'⟩ ↦ h k k'⟩
  rw [hqt1, hqt2]
  constructor
  · rintro ⟨h1, h2⟩ ⟨p1, p2⟩ ⟨q1, q2⟩
    have h100 := h1 0 0; have h101 := h1 0 1; have h111 := h1 1 1
    have h200 := h2 0 0; have h201 := h2 0 1; have h211 := h2 1 1
    simp only [quadTensor_one_apply, quadTensor_two_apply, Fin.sum_univ_two,
      epsilon_zero_zero, epsilon_zero_one, epsilon_one_zero, epsilon_one_one]
      at h100 h101 h111 h200 h201 h211
    norm_num at h100 h101 h111 h200 h201 h211
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2
    all_goals first
      | rfl
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination h100 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination -h100 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination h111 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination -h111 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination h200 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination -h200 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination h211 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination -h211 / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination (h101 + h201) / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination -(h101 + h201) / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination (h101 - h201) / 2)
      | (simp only [Fin.mk_zero, Fin.mk_one]; linear_combination (h201 - h101) / 2)
  · intro hmin
    have h1 := hmin (0, 0) (0, 1); have h2 := hmin (1, 0) (1, 1)
    have h3 := hmin (0, 0) (1, 0); have h4 := hmin (0, 1) (1, 1)
    have h5 := hmin (0, 0) (1, 1); have h6 := hmin (0, 1) (1, 0)
    dsimp only at h1 h2 h3 h4 h5 h6
    constructor
    · intro j j'
      rw [quadTensor_one_apply]
      fin_cases j <;> fin_cases j' <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, epsilon_zero_zero,
          epsilon_zero_one, epsilon_one_zero, epsilon_one_one]
      · linear_combination 2 * h1
      · linear_combination h5 - h6
      · linear_combination h5 - h6
      · linear_combination 2 * h2
    · intro k k'
      rw [quadTensor_two_apply]
      fin_cases k <;> fin_cases k' <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, epsilon_zero_zero,
          epsilon_zero_one, epsilon_one_zero, epsilon_one_one]
      · linear_combination 2 * h3
      · linear_combination h5 + h6
      · linear_combination h5 + h6
      · linear_combination 2 * h4

private lemma minors_iff_isCutSeparable_zero (φ : ThreeQubitVec) :
    (∀ p q : Fin 2 × Fin 2,
      φ.ofLp (idx₃ 0 p.1 p.2) * φ.ofLp (idx₃ 1 q.1 q.2) =
        φ.ofLp (idx₃ 0 q.1 q.2) * φ.ofLp (idx₃ 1 p.1 p.2)) ↔ IsCutSeparable 0 φ := by
  constructor
  · intro hmin
    by_cases ha : ∀ p : Fin 2 × Fin 2, φ.ofLp (idx₃ 0 p.1 p.2) = 0
    · refine ⟨![0, 1], fun p ↦ φ.ofLp (idx₃ 1 p.1 p.2), fun σ ↦ ?_⟩
      rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
      fin_cases i <;> simp [ha (j, k), otherPair_zero]
    · push Not at ha; obtain ⟨p₀, hp₀⟩ := ha
      refine ⟨![1, φ.ofLp (idx₃ 1 p₀.1 p₀.2) / φ.ofLp (idx₃ 0 p₀.1 p₀.2)],
        fun p ↦ φ.ofLp (idx₃ 0 p.1 p.2), fun σ ↦ ?_⟩
      rw [idx₃_eta σ]; generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
      fin_cases i
      · simp [otherPair_zero]
      · simp only [Fin.mk_one, otherPair_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [div_mul_eq_mul_div, eq_div_iff hp₀]
        have hm := hmin p₀ (j, k); dsimp only at hm; linear_combination hm
  · rintro ⟨u, w, huw⟩ p q
    simp only [huw, otherPair_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma isCutSeparable_swap_zero (a : Fin 3) (ψ : ThreeQubitVec) :
    IsCutSeparable a ψ ↔ IsCutSeparable 0 (permAction (Equiv.swap 0 a) ψ) := by
  fin_cases a
  · dsimp only [Fin.mk_zero]
    rw [Equiv.swap_self, show Equiv.refl (Fin 3) = (1 : Equiv.Perm (Fin 3)) from rfl, permAction_id]
  · dsimp only [Fin.mk_one]
    constructor
    · rintro ⟨u, w, huw⟩
      exact ⟨u, fun p ↦ w (p.1, p.2), fun σ ↦ by
        simp [permAction_apply, huw, otherPair_zero, otherPair_one, Equiv.swap_apply_def]⟩
    · rintro ⟨u, w, huw⟩
      exact ⟨u, fun p ↦ w (p.1, p.2), fun σ ↦ by
        have h := huw (σ ∘ Equiv.swap 0 1)
        simp only [permAction_apply, otherPair_zero, Function.comp_apply,
          Equiv.swap_apply_left] at h
        have hinv : (σ ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = σ := by
          ext x; simp [Equiv.swap_apply_def]; split_ifs <;> simp_all
        rw [hinv] at h; simpa [otherPair_one, Equiv.swap_apply_def] using h⟩
  · dsimp only
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [h2]
    constructor
    · rintro ⟨u, w, huw⟩
      exact ⟨u, fun p ↦ w (p.2, p.1), fun σ ↦ by
        simp [permAction_apply, huw, otherPair_zero, otherPair_two, Equiv.swap_apply_def]⟩
    · rintro ⟨u, w, huw⟩
      exact ⟨u, fun p ↦ w (p.2, p.1), fun σ ↦ by
        have h := huw (σ ∘ Equiv.swap 0 2)
        simp only [permAction_apply, otherPair_zero, Function.comp_apply,
          Equiv.swap_apply_left] at h
        have hinv : (σ ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) ∘ ⇑(Equiv.swap (0 : Fin 3) 2) = σ := by
          ext x; simp [Equiv.swap_apply_def]; split_ifs <;> simp_all
        rw [hinv] at h; simpa [otherPair_two, Equiv.swap_apply_def] using h⟩

/-- `concurrence a ψ = 0 ↔ IsCutSeparable a ψ`. -/
theorem concurrence_eq_zero_iff_isCutSeparable (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ = 0 ↔ IsCutSeparable a ψ := by
  have hperm := concurrence_permAction (Equiv.swap 0 a) 0 (permAction (Equiv.swap 0 a) ψ)
  have hperm_inv : permAction (Equiv.swap 0 a) (permAction (Equiv.swap 0 a) ψ) = ψ := by
    rw [← permAction_mul, Equiv.swap_mul_self, permAction_id]
  rw [Equiv.swap_apply_left, hperm_inv] at hperm
  rw [hperm, concurrence_zero_iff_minors, minors_iff_isCutSeparable_zero,
    ← isCutSeparable_swap_zero]

/-- `InSLOCCClass .trisep ψ ↔ ψ ≠ 0 ∧ IsTriseparable ψ`. -/
theorem inSLOCCClass_trisep_iff_isTriseparable (ψ : ThreeQubitVec) :
    InSLOCCClass .trisep ψ ↔ ψ ≠ 0 ∧ IsTriseparable ψ := by
  rw [inSLOCCClass_trisep_iff, norm_pos_iff]
  constructor
  · rintro ⟨hψ, hall⟩
    refine ⟨hψ, ?_⟩
    obtain ⟨u, w0, hw0⟩ := (concurrence_eq_zero_iff_isCutSeparable 0 ψ).mp (hall 0)
    by_cases hu : ∀ i, u i = 0
    · refine ⟨fun _ _ ↦ 0, fun σ ↦ ?_⟩; simp [hw0 σ, hu (σ 0)]
    · push Not at hu; obtain ⟨i₀, hi₀⟩ := hu
      let W : TwoQubitVec := WithLp.toLp 2 w0
      have hW : twoQubitConcurrence W = 0 := by
        have hp := concurrence_permAction (Equiv.swap 0 1) 0 (permAction (Equiv.swap 0 1) ψ)
        have hinv : permAction (Equiv.swap 0 1) (permAction (Equiv.swap 0 1) ψ) = ψ := by
          rw [← permAction_mul, Equiv.swap_mul_self, permAction_id]
        rw [Equiv.swap_apply_left, hinv] at hp
        have hc1 := (concurrence_zero_iff_minors (permAction (Equiv.swap 0 1) ψ)).mp
          (hp ▸ hall 1) (i₀, 0) (i₀, 1)
        simp only [permAction_apply] at hc1
        rw [idx₃_comp_swap_zero_one, idx₃_comp_swap_zero_one,
          idx₃_comp_swap_zero_one, idx₃_comp_swap_zero_one] at hc1
        have h_00 := hw0 (idx₃ i₀ 0 0); have h_11 := hw0 (idx₃ i₀ 1 1)
        have h_01 := hw0 (idx₃ i₀ 0 1); have h_10 := hw0 (idx₃ i₀ 1 0)
        simp only [otherPair_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h_00 h_11 h_01 h_10
        rw [h_00, h_11, h_01, h_10] at hc1
        have hmul : u i₀ ^ 2 * (w0 (0, 0) * w0 (1, 1) - w0 (0, 1) * w0 (1, 0)) = 0 := by
          linear_combination hc1
        have hdet : w0 (0, 0) * w0 (1, 1) - w0 (0, 1) * w0 (1, 0) = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hi₀)
        rw [twoQubitConcurrence_def, twoQubitQuadForm_def, Matrix.det_fin_two]
        simp [W, Matrix.unflattenBipartite_apply, hdet]
      have hprod := not_not.mp ((not_iff_not.mpr (twoQubitConcurrence_pos_iff_not_product W)).mp
        (by linarith [twoQubitConcurrence_nonneg W]))
      obtain ⟨v₁, v₂, hv⟩ := hprod
      refine ⟨![u, v₁.ofLp, v₂.ofLp], fun σ ↦ ?_⟩
      rw [hw0 σ, otherPair_zero]
      have hw' : w0 (σ 1, σ 2) = v₁.ofLp (σ 1) * v₂.ofLp (σ 2) := by
        simpa [W] using hv (σ 1) (σ 2)
      rw [hw']; simp [mul_assoc]
  · rintro ⟨hψ, v, hv⟩
    refine ⟨hψ, fun a ↦ (concurrence_eq_zero_iff_isCutSeparable a ψ).mpr ?_⟩
    fin_cases a
    · exact ⟨v 0, fun p ↦ v 1 p.1 * v 2 p.2, fun σ ↦ by simp [hv σ, otherPair_zero, mul_assoc]⟩
    · exact ⟨v 1, fun p ↦ v 0 p.1 * v 2 p.2, fun σ ↦ by simp [hv σ, otherPair_one]; ring⟩
    · exact ⟨v 2, fun p ↦ v 0 p.1 * v 1 p.2, fun σ ↦ by simp [hv σ, otherPair_two]; ring⟩

/-- `InSLOCCClass (.bisep a) ψ ↔ IsCutSeparable a ψ ∧ ¬IsTriseparable ψ`. -/
theorem inSLOCCClass_bisep_iff_product (a : Fin 3) (ψ : ThreeQubitVec) :
    InSLOCCClass (.bisep a) ψ ↔ IsCutSeparable a ψ ∧ ¬IsTriseparable ψ := by
  constructor
  · intro ha
    have hbisep := (inSLOCCClass_bisep_iff a ψ).mp ha
    refine ⟨(concurrence_eq_zero_iff_isCutSeparable a ψ).mp hbisep.2.1, fun htri ↦ ?_⟩
    have hne : ψ ≠ 0 := norm_pos_iff.mp hbisep.1
    have htri' := (inSLOCCClass_trisep_iff_isTriseparable ψ).mpr ⟨hne, htri⟩
    have hneq : SLOCCClass.bisep a ≠ SLOCCClass.trisep := by simp
    exact hneq (inSLOCCClass_unique ha htri')
  · rintro ⟨hcut, hnot_tri⟩
    have hne : ψ ≠ 0 := by rintro rfl; exact hnot_tri ⟨fun _ _ ↦ 0, fun σ ↦ by simp⟩
    have hca : concurrence a ψ = 0 := (concurrence_eq_zero_iff_isCutSeparable a ψ).mpr hcut
    obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
    have hc := concurrence_lgl_eq_zero_iff a ((inSLOCCClass_iff C ψ).mp hC)
    rw [hca, eq_comm, sloccRep_concurrence_eq_zero_iff] at hc
    rcases hc.mp rfl with rfl | rfl | rfl
    · exact absurd ((inSLOCCClass_null_iff ψ).mp hC) hne
    · exact absurd ((inSLOCCClass_trisep_iff_isTriseparable ψ).mp hC).2 hnot_tri
    · exact hC

end Papers.arxiv_2511_07617

end

end
