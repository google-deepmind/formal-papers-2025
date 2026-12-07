module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2510_15923.Basic
public import Papers.arxiv_2510_15923.SpectralBinet
public import Papers.arxiv_2510_15923.VectorRep
public import Papers.arxiv_2510_15923.Algorithms
public import Papers.arxiv_2510_15923.AlgorithmTraces
public import Papers.arxiv_2510_15923.PLRS
public import Papers.arxiv_2510_15923.PLRSMinimality

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PLRS Bridges, Vector Summand Minimality, and Algorithm Complexity

This module bridges the `k`-bonacci numbers and vectors from `Basic.lean`, `SpectralBinet.lean`,
`VectorRep.lean`, and `Algorithms.lean` to the PLRS summand-minimality theory in `PLRS.lean` and
`PLRSMinimality.lean`, establishes vector summand minimality (Theorem 1.26), and formalizes the
Appendix A complexity analyses of the Anderson–Bicknell-Johnson (ABJ), Small Steps, and Large Steps
algorithms via explicit arithmetic operation-count models under standard Lean axioms. For bounds
on the instrumented `AlgTrace` step counts `.steps`, see `TraceComplexity.lean`.

## Source correspondence

* Remark 3.4: `kbonacci_succ_eq_plrsSeq_kbonacciSignature`,
  `kbonacciNat_succ_eq_plrsSeq_kbonacciSignature`.
* Lemma 1.24: `kbonacci_generalized_binet_exact`,
  `kbonacciNat_generalized_binet_exact`, `kbonacciNat_generalized_binet_bound`,
  `kbonacciNat_generalized_binet_isBigO`.
* Corollary 3.15: `kZeckendorf_summand_minimal`,
  `kZeckendorf_summand_minimal_ge_one`.
* Theorem 1.26: `vector_zeckendorf_summand_minimal`,
  `vector_zeckendorf_summand_minimal_of_proj_lt`, `vector_minimality_proj_wrap_example`.
* Lemma 1.11, Section 2.1, Appendix A:
  `vecL1NormNat`, `vecL1Norm`, `abjPotential`, `abjPath`, `abjDecomp`, `abjAlgSteps`,
  `abjAlgSteps_le_nonneg`, `abjAlgSteps_le`, `abj_case2_sign_check`,
  `abjPath_length_neg_single_coord`, `abjMaxSummands_gt_srSummandCount_example`,
  `abjAlgSteps_sup_isBigO_inf_mul_log_of_conjecture`, `abjAlgSteps_sup_isBigO_inf_mul_log_k3`.
* Proposition 2.5, Appendix A:
  `abs_kbonacciDot_le_vecInfNorm_mul_kbonacci`, `vecGreedyOps`, `smallStepsAlgSteps`,
  `smallStepsAlgSteps_le_mul_cube_vecInfNorm`, `smallStepsAlgSteps_sup_isBigO_id`.
* Proposition 2.8, Section 2.4, Appendix A:
  `largeStepsTableSet`, `largeStepsBoundComputeOps`, `largeStepsAlgSteps`,
  `largeStepsBoundComputeOps_sup_isBigO_log_sq_of_conjecture`,
  `largeStepsBoundComputeOps_sup_isBigO_log_sq_k3`,
  `largeStepsAlgSteps_sup_isBigO_id_of_conjecture`, `largeStepsAlgSteps_sup_isBigO_id_k3`.

## Formalization notes

* Appendix A (`arXiv:2510.15923v2`, lines 961–969) writes Case 2 of the recursive algorithm as
  `w = v + X_{-k}` before claiming `w` has strictly larger entries and `SR(v) = SR(w) + X_{-k}`;
  `abj_case2_sign_check` exhibits this sign discrepancy at `k = 3`, and `abjStep` uses the
  intended `w = v - X_{-k}` transition (`abjStep_add_eq`).
* Outside the nonnegative orthant, Case 2 adds `1` to all `k - 1` coordinates, so
  `v = (-M, 0, …, 0)` takes `(k - 1) * ‖v‖₁` recursive steps (`abjPath_length_neg_single_coord`);
  the general-orthant bound `abjAlgSteps_le` therefore carries `(k - 1)`, while
  `abjAlgSteps_le_nonneg` matches `k * (L_max + 1) * ‖v‖₁` on the nonnegative orthant.
* Intermediate path vectors can have more SR summands than `v` (`v = (5, 1)` at `k = 3`,
  `abjMaxSummands_gt_srSummandCount_example`), so the bound uses `abjMaxSummands` (`L_{v₁}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_15923

/-! ### Section 1: Remark 3.4 Bridge (`Basic.kbonacci` / `Basic.kbonacciNat` to `PLRS.plrsSeq`) -/

/-- For `k ≥ 2` and `n ≥ 1`, the shifted integer `k`-bonacci sequence `x_{n+1}` equals
`plrsSeq (kbonacciSignature k _) n`. -/
theorem kbonacci_succ_eq_plrsSeq_kbonacciSignature {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kbonacci k ((n : ℤ) + 1) = (plrsSeq (kbonacciSignature k (by omega)) n : ℤ) := by
  refine eq_plrsSeq_kbonacciSignature_of_rec (by omega) (kbonacci k)
    (fun j hj1 hj2 ↦ kbonacci_eq_zero_of_mem_Icc hj1 hj2)
    (kbonacci_def (by omega) 1).2.1 (fun m ↦ ?_) hn
  rw [kbonacci_recurrence (by omega) m,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ kbonacci k (m - ((i : ℤ) + 1)))]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [show (i : ℤ) = ((i - 1 : ℕ) : ℤ) + 1 by omega])

/-- Natural-number form of the `k`-bonacci PLRS realization: for `k ≥ 2` and `n ≥ 1`,
`kbonacciNat k (n + 1) = plrsSeq (kbonacciSignature k _) n`. -/
theorem kbonacciNat_succ_eq_plrsSeq_kbonacciSignature {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    kbonacciNat k (n + 1) = plrsSeq (kbonacciSignature k (by omega)) n := by
  rw [kbonacciNat_def, show (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 by push_cast; ring,
    kbonacci_succ_eq_plrsSeq_kbonacciSignature hk hn, Int.toNat_natCast]

/-! ### Section 2: Lemma 1.24 Bridge (Generalized Binet Formula for `Basic.kbonacciNat`) -/

private theorem kbonacciNat_cast_int {k n : ℕ} (hk : 2 ≤ k) :
    (kbonacciNat k n : ℤ) = kbonacci k n := by
  rw [kbonacciNat_def]; exact Int.toNat_of_nonneg (kbonacci_nonneg hk (by omega))

private theorem kbonacciNat_init_rec_real {k n : ℕ} (hk : 2 ≤ k) (hn1 : 1 ≤ n) (hnk : n < k) :
    (kbonacciNat k (n + 1) : ℝ) = ∑ j ∈ Finset.Icc 1 n, (kbonacciNat k (n - j + 1) : ℝ) := by
  suffices h : (kbonacciNat k (n + 1) : ℤ) =
      ∑ j ∈ Finset.Icc 1 n, (kbonacciNat k (n - j + 1) : ℤ) by exact_mod_cast h
  rw [kbonacciNat_cast_int hk, kbonacci_recurrence (by omega)]
  have hsub : ∑ i ∈ Finset.Icc 1 k, kbonacci k (((n + 1 : ℕ) : ℤ) - (i : ℤ)) =
      ∑ i ∈ Finset.Icc 1 n, kbonacci k (((n + 1 : ℕ) : ℤ) - (i : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_of_lt hnk)) fun i hik hin ↦ ?_
    rw [Finset.mem_Icc] at hik hin; exact kbonacci_eq_zero_of_mem_Icc (by omega) (by omega)
  rw [hsub]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj; rw [kbonacciNat_cast_int hk]; congr 1; omega

private theorem kbonacciNat_add_k_rec_real {k n : ℕ} (hk : 2 ≤ k) :
    (kbonacciNat k (n + k + 1) : ℝ) = ∑ j ∈ Finset.range k, (kbonacciNat k (n + j + 1) : ℝ) := by
  suffices h : (kbonacciNat k (n + k + 1) : ℤ) =
      ∑ j ∈ Finset.range k, (kbonacciNat k (n + j + 1) : ℤ) by exact_mod_cast h
  rw [kbonacciNat_cast_int hk, kbonacci_recurrence (by omega)]
  refine Finset.sum_bij (fun i _ ↦ k - i)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [kbonacciNat_cast_int hk]; congr 1; omega)

/-- Exact generalized Binet expansion for the two-sided integer `k`-bonacci sequence
`Basic.kbonacci k`. -/
theorem kbonacci_generalized_binet_exact {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    ((kbonacci k m : ℝ) : ℂ) =
      ∑ z ∈ ((kbonacciCharPoly k).aroots ℂ).toFinset,
        ((z - 1) / (((k : ℂ) + 1) * z - 2 * (k : ℂ))) * z ^ (m - 1) :=
  generalized_binet_exact_int hk (x := fun t ↦ (kbonacci k t : ℝ))
    (fun _ ht1 ht2 ↦ by exact_mod_cast kbonacci_eq_zero_of_mem_Icc ht1 ht2)
    (by exact_mod_cast (kbonacci_def (by omega) 1).2.1)
    (fun t ↦ by exact_mod_cast kbonacci_recurrence (by omega) t) m

/-- Exact generalized Binet expansion on `Basic.kbonacciNat`: for `k ≥ 2` and all `n : ℕ`,
`x_{n+1}` equals the exact root-power sum over the `k` roots of `kbonacciCharPoly k`. -/
theorem kbonacciNat_generalized_binet_exact {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((kbonacciNat k (n + 1) : ℝ) : ℂ) =
      ∑ z ∈ ((kbonacciCharPoly k).aroots ℂ).toFinset,
        ((z - 1) / (((k : ℂ) + 1) * z - 2 * (k : ℂ))) * z ^ n :=
  generalized_binet_exact_nat hk (u := fun t ↦ (kbonacciNat k (t + 1) : ℝ))
    (by simp [kbonacciNat_one (by omega : 1 ≤ k)])
    (fun _ ht1 htk ↦ kbonacciNat_init_rec_real hk ht1 htk)
    (fun _ ↦ kbonacciNat_add_k_rec_real hk) n

/-- Exponential Binet error bound on `Basic.kbonacciNat`: `|x_{n+1} - a₁ λ₁^n| ≤ C |λ₂|^n` for
all `n : ℕ`. -/
theorem kbonacciNat_generalized_binet_bound {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℂ}
    (hinj : Function.Injective lam)
    (hroots : ∀ i : Fin k, Polynomial.aeval (lam i) (kbonacciCharPoly k) = 0)
    (hord : ∀ i j : Fin k, i ≤ j → ‖lam j‖ ≤ ‖lam i‖) :
    ∃ C > 0, ∀ n : ℕ,
      |(kbonacciNat k (n + 1) : ℝ) - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ n| ≤
        C * ‖lam ⟨1, hk⟩‖ ^ n :=
  generalized_binet_bound hk hinj hroots hord (u := fun t ↦ (kbonacciNat k (t + 1) : ℝ))
    (by simp [kbonacciNat_one (by omega : 1 ≤ k)])
    (fun _ ht1 htk ↦ kbonacciNat_init_rec_real hk ht1 htk) (fun _ ↦ kbonacciNat_add_k_rec_real hk)

/-- Asymptotic generalized Binet formula on `Basic.kbonacciNat`:
`x_{n+1} = a₁ λ₁^n + O(n^{k-2} λ₂^n)`. -/
theorem kbonacciNat_generalized_binet_isBigO {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℂ}
    (hinj : Function.Injective lam)
    (hroots : ∀ i : Fin k, Polynomial.aeval (lam i) (kbonacciCharPoly k) = 0)
    (hord : ∀ i j : Fin k, i ≤ j → ‖lam j‖ ≤ ‖lam i‖) :
    (fun n : ℕ ↦ (kbonacciNat k (n + 1) : ℝ) - kbonacciBinetCoeff k * (kbonacciDomRoot k) ^ n)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℂ) ^ (k - 2) * (lam ⟨1, hk⟩) ^ n) :=
  generalized_binet_isBigO hk hinj hroots hord (u := fun t ↦ (kbonacciNat k (t + 1) : ℝ))
    (by simp [kbonacciNat_one (by omega : 1 ≤ k)])
    (fun _ ht1 htk ↦ kbonacciNat_init_rec_real hk ht1 htk) (fun _ ↦ kbonacciNat_add_k_rec_real hk)

/-! ### Section 3: Corollary 3.15 Bridge on `Basic.kZeckendorfEval` -/

private theorem kZeckendorf_to_legal_plrsWord {k : ℕ} (hk : 2 ≤ k) {c : ℕ →₀ ℕ}
    (hc : IsKZeckendorfRep k c) :
    ∃ a : List ℕ, IsLegalPLRSWord (kbonacciSignature k (by omega)) a ∧
      plrsWordVal (kbonacciSignature k (by omega)) a = kZeckendorfEval k c ∧
      a.sum = c.support.card := by
  let σ := kbonacciSignature k (by omega)
  rcases eq_or_ne c 0 with rfl | hc_ne
  · exact ⟨[], IsLegalPLRSWord.nil, by simp [kZeckendorfEval_def], by simp⟩
  · have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
    let M := c.support.max' hsupp_ne
    have hM_mem : M ∈ c.support := Finset.max'_mem c.support hsupp_ne
    have hM_ge2 : 2 ≤ M := (isKZeckendorfRep_iff.mp hc).1 M hM_mem
    have hle_M : ∀ i ∈ c.support, i ≤ M := fun i hi ↦ Finset.le_max' c.support i hi
    have hcoeff_le1 : ∀ i, c i ≤ 1 := (isKZeckendorfRep_iff.mp hc).2.1
    have hM_val : c M = 1 := by
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hM_mem); have := hcoeff_le1 M; omega
    let a : List ℕ := List.ofFn fun j : Fin (M - 1) ↦ c (M - j.1)
    have ha_len : a.length = M - 1 := List.length_ofFn
    have ha_ne : a ≠ [] := List.length_pos_iff.mp (by omega)
    have ha_leg : IsLegalPLRSWord σ a := by
      rw [isLegalPLRSWord_kbonacciSignature_iff]; right
      refine ⟨ha_ne, by simp [a, hM_val], ?_, ?_⟩
      · intro x hx; simp only [a, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩; exact hcoeff_le1 _
      · rw [hasNoKConsecOnes_iff]; intro i hi; rw [ha_len] at hi
        have hno := (isKZeckendorfRep_iff.mp hc).2.2 (M + 1 - (i + k)) (by omega)
        push Not at hno; obtain ⟨r, hrk, hcr⟩ := hno
        refine ⟨⟨k - 1 - r, by omega⟩, ?_⟩
        simp [a, show M - (i + (k - 1 - r)) = M + 1 - (i + k) + r by omega, hcr]
    have hrev_sum : ∀ f : ℕ → ℕ,
        ∑ j ∈ Finset.range (M - 1), f (M - j) = ∑ i ∈ Finset.Icc 2 M, f i := fun f ↦
      Finset.sum_bij (fun j _ ↦ M - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; exact ⟨M - i, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    have hsupp_sub : c.support ⊆ Finset.Icc 2 M :=
      fun i hi ↦ Finset.mem_Icc.mpr ⟨(isKZeckendorfRep_iff.mp hc).1 i hi, hle_M i hi⟩
    have ha_val : plrsWordVal σ a = kZeckendorfEval k c := by
      rw [plrsWordVal_eq_sum_range, kZeckendorfEval_def, ha_len]; simp_rw [← kbonacciNat_def]
      have h1 : ∑ j ∈ Finset.range (M - 1), a[j]?.getD 0 * plrsSeq σ (M - 1 - j) =
          ∑ j ∈ Finset.range (M - 1), c (M - j) * kbonacciNat k (M - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
          ← kbonacciNat_succ_eq_plrsSeq_kbonacciSignature hk (by omega)]
        simp [a, show M - 1 - j + 1 = M - j by omega]
      rw [h1, hrev_sum (fun i ↦ c i * kbonacciNat k i)]; symm
      exact Finset.sum_subset hsupp_sub fun i _ hisupp ↦ by
        rw [Finsupp.notMem_support_iff.mp hisupp, zero_mul]
    have ha_sum : a.sum = c.support.card := by
      have h1 : a.sum = ∑ j ∈ Finset.range (M - 1), c (M - j) := by
        simp only [a, List.sum_ofFn]; exact sum_fin_eq_sum_range _ _ fun _ ↦ rfl
      have h3 : ∑ i ∈ Finset.Icc 2 M, c i = ∑ i ∈ c.support, c i :=
        (Finset.sum_subset hsupp_sub fun i _ hisupp ↦ Finsupp.notMem_support_iff.mp hisupp).symm
      have h4 : ∑ i ∈ c.support, c i = c.support.card := by
        rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); have := hcoeff_le1 i; omega
      rw [h1, hrev_sum c, h3, h4]
    exact ⟨a, ha_leg, ha_val, ha_sum⟩

/-- Scalar `k`-Zeckendorf summand minimality allowing `x₁ = 1` alongside `{x_i}_{i ≥ 2}`: any
nonnegative integer combination `d` of `{x_i}_{i ≥ 1}` summing to `n` uses at least as many
summands as the unique `k`-Zeckendorf representation `c` of `n`. -/
theorem kZeckendorf_summand_minimal_ge_one {k n : ℕ} (hk : 2 ≤ k) {c d : ℕ →₀ ℕ}
    (hc : IsKZeckendorfRep k c) (hceval : kZeckendorfEval k c = n)
    (hd : ∀ i ∈ d.support, 1 ≤ i)
    (hdeval : ∑ i ∈ d.support, d i * kbonacciNat k i = n) :
    c.support.card ≤ ∑ i ∈ d.support, d i ∧
      ∑ i ∈ c.support, c i ≤ ∑ i ∈ d.support, d i := by
  have hc_sum_eq : ∑ i ∈ c.support, c i = c.support.card := by
    rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have := (isKZeckendorfRep_iff.mp hc).2.1 i; omega
  obtain ⟨a, ha_leg, ha_val, ha_sum⟩ := kZeckendorf_to_legal_plrsWord hk hc
  let d_ge2 : ℕ →₀ ℕ := d.erase 1
  let d' : ℕ →₀ ℕ := d_ge2.comapDomain (· + 1) (Set.injOn_of_injective (add_left_injective 1))
  have hd_split : d_ge2 + Finsupp.single 1 (d 1) = d := Finsupp.erase_add_single 1 d
  have hd'_mem : ∀ j, j ∈ d'.support ↔ j + 1 ∈ d_ge2.support :=
    fun j ↦ by simp [d', Finsupp.mem_support_iff]
  have hd_ge2_mem : ∀ i ∈ d_ge2.support, 2 ≤ i := fun i hi ↦ by
    have hmem : i ∈ d.support.erase 1 := Finsupp.support_erase (f := d) (a := 1) ▸ hi
    have hi_ne : i ≠ 1 := (Finset.mem_erase.mp hmem).1
    have hi1 : 1 ≤ i := hd i (Finset.mem_erase.mp hmem).2; omega
  have hd'_pos : ∀ j ∈ d'.support, 1 ≤ j :=
    fun j hj ↦ by have := hd_ge2_mem (j + 1) ((hd'_mem j).mp hj); omega
  have hshift_sum : ∀ f : ℕ → ℕ → ℕ,
      ∑ j ∈ d'.support, f (j + 1) (d' j) = ∑ i ∈ d_ge2.support, f i (d_ge2 i) := fun f ↦
    Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ (hd'_mem j).mp hj)
      (fun _ _ _ _ _ ↦ by omega) (fun i hi ↦ by
        have := hd_ge2_mem i hi
        exact ⟨i - 1, (hd'_mem (i - 1)).mpr (by rwa [show i - 1 + 1 = i by omega]), by omega⟩)
      (fun _ _ ↦ rfl)
  have hd'_sum : ∑ j ∈ d'.support, d' j = ∑ i ∈ d_ge2.support, d_ge2 i := hshift_sum (fun _ v ↦ v)
  have hd'_val : ∑ j ∈ d'.support, d' j * plrsSeq (kbonacciSignature k (by omega)) j =
      ∑ i ∈ d_ge2.support, d_ge2 i * kbonacciNat k i := by
    rw [← hshift_sum (fun i v ↦ v * kbonacciNat k i)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [← kbonacciNat_succ_eq_plrsSeq_kbonacciSignature hk (hd'_pos j hj)]
  have hsum_d : d 1 + ∑ i ∈ d_ge2.support, d_ge2 i = ∑ i ∈ d.support, d i := by
    have h1 : d.sum (fun _ v ↦ v) =
        d_ge2.sum (fun _ v ↦ v) + (Finsupp.single 1 (d 1)).sum (fun _ v ↦ v) := by
      conv_lhs => rw [← hd_split]
      exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [Finsupp.sum_single_index rfl] at h1
    change ∑ i ∈ d.support, d i = (∑ i ∈ d_ge2.support, d_ge2 i) + d 1 at h1; omega
  have hval_d : d 1 + ∑ i ∈ d_ge2.support, d_ge2 i * kbonacciNat k i =
      ∑ i ∈ d.support, d i * kbonacciNat k i := by
    have h1 : d.sum (fun i v ↦ v * kbonacciNat k i) = d_ge2.sum (fun i v ↦ v * kbonacciNat k i) +
        (Finsupp.single 1 (d 1)).sum (fun i v ↦ v * kbonacciNat k i) := by
      conv_lhs => rw [← hd_split]
      exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    rw [Finsupp.sum_single_index (by simp), kbonacciNat_one (by omega : 1 ≤ k), mul_one] at h1
    change ∑ i ∈ d.support, d i * kbonacciNat k i =
      (∑ i ∈ d_ge2.support, d_ge2 i * kbonacciNat k i) + d 1 at h1; omega
  have hmin := kbonacci_zeckendorf_summand_minimal_with_x1 hk ha_leg (d 1) d' hd'_pos
    (by rw [hd'_val, hval_d, hdeval, ← hceval, ha_val])
  rw [ha_sum, hd'_sum, hsum_d] at hmin; exact ⟨hmin, by omega⟩

/-- Scalar `k`-Zeckendorf summand minimality on `{x_i}_{i ≥ 2}`: the unique `k`-Zeckendorf
representation `c` of `n` minimizes the number of summands among all nonnegative integer
combinations of `{x_i}_{i ≥ 2}` summing to `n`. -/
theorem kZeckendorf_summand_minimal {k n : ℕ} (hk : 2 ≤ k) {c d : ℕ →₀ ℕ}
    (hc : IsKZeckendorfRep k c) (hceval : kZeckendorfEval k c = n)
    (hd : ∀ i ∈ d.support, 2 ≤ i)
    (hdeval : ∑ i ∈ d.support, d i * kbonacciNat k i = n) :
    c.support.card ≤ ∑ i ∈ d.support, d i ∧
      ∑ i ∈ c.support, c i ≤ ∑ i ∈ d.support, d i :=
  kZeckendorf_summand_minimal_ge_one hk hc hceval (fun i hi ↦ by have := hd i hi; omega) hdeval

/-! ### Section 4: Theorem 1.26 — Vector Summand Minimality -/

/-- Multidimensional vector Zeckendorf summand minimality: for every `k ≥ 2` and every
`v ∈ ℤ^{k-1}`, the unique satisfying representation `SR(v)` minimizes the number of summands
among all nonnegative integer combinations of `{X_{-i}}_{i ≥ 1}` summing to `v`. -/
theorem vector_zeckendorf_summand_minimal {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (c' : ℕ →₀ ℕ) (hc'_pos : ∀ i ∈ c'.support, 1 ≤ i) (heval : vecRepEval k c' = v) :
    srSummandCount k hk v ≤ ∑ i ∈ c'.support, c' i ∧
      ∑ i ∈ (satisfyingRep k hk v).support, satisfyingRep k hk v i ≤ ∑ i ∈ c'.support, c' i := by
  have hsum_eq_card : ∑ i ∈ (satisfyingRep k hk v).support, satisfyingRep k hk v i =
      srSummandCount k hk v := by
    rw [srSummandCount_def, Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have := (isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v)).2.1 i; omega
  suffices hmain : ∀ (S : ℕ) (d : ℕ →₀ ℕ), (∀ i ∈ d.support, 1 ≤ i) →
      (∑ i ∈ d.support, d i = S) → srSummandCount k hk (vecRepEval k d) ≤ S by
    have hle := hmain (∑ i ∈ c'.support, c' i) c' hc'_pos rfl
    rw [heval] at hle; exact ⟨hle, by omega⟩
  intro S; induction S with
  | zero =>
    intro d _ hd0
    have hd_zero : d = 0 := by
      ext i; by_contra hne
      have hi : i ∈ d.support := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < d i := Nat.pos_of_ne_zero hne
      have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi; omega
    subst hd_zero; rw [vecRepEval_zero, srSummandCount_def]
    have hsr0 : satisfyingRep k hk 0 = 0 := by
      symm; refine eq_satisfyingRep_of_isSatisfyingRepOf hk ⟨?_, vecRepEval_zero k⟩
      rw [isSatisfyingRep_iff]
      exact ⟨by simp, by simp, fun m _ h ↦ by have := h 0 (by omega); simp at this⟩
    simp [hsr0]
  | succ S ih =>
    intro d hd_pos hd_sum
    have hsupp_ne : d.support.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hd_sum; omega
    obtain ⟨p, hp_mem⟩ := hsupp_ne
    have hp1 : 1 ≤ p := hd_pos p hp_mem
    have hdp_pos : 1 ≤ d p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    let d'' : ℕ →₀ ℕ := d - Finsupp.single p 1
    have hd_eq : d = d'' + Finsupp.single p 1 := by
      ext i; by_cases hi : i = p
      · subst hi; simp [d'']; omega
      · simp [d'', hi]
    have hd''_pos : ∀ i ∈ d''.support, 1 ≤ i := fun i hi ↦ hd_pos i
      (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hi (by simp [d'', h0]))
    have hd''_sum : ∑ i ∈ d''.support, d'' i = S := by
      have h1 : d.sum (fun _ a ↦ a) =
          d''.sum (fun _ a ↦ a) + (Finsupp.single p 1).sum (fun _ a ↦ a) := by
        conv_lhs => rw [hd_eq]
        exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [Finsupp.sum_single_index rfl] at h1
      change ∑ i ∈ d.support, d i = (∑ i ∈ d''.support, d'' i) + 1 at h1; omega
    have heval_eq : vecRepEval k d = vecRepEval k d'' + kbonacciVec k (-(p : ℤ)) := by
      conv_lhs => rw [hd_eq, vecRepEval_add]
      congr 1; rw [vecRepEval_def, Finsupp.support_single p (by decide), Finset.sum_singleton]; simp
    rw [heval_eq]
    exact le_trans (srSummandCount_add_kbonacciVec_neg_le hk hp1 (vecRepEval k d''))
      (Nat.add_le_add_right (ih d'' hd''_pos hd''_sum) 1)

private def reflectFinsupp (m : ℕ) (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 2 (m + 1))
    (fun t ↦ if 2 ≤ t ∧ t ≤ m + 1 then c (m + 2 - t) else 0)
    (fun _ ha ↦ by rw [Finset.mem_Icc]; by_contra h; exact ha (ite_eq_right h))

private theorem reflectFinsupp_apply (m : ℕ) (c : ℕ →₀ ℕ) (t : ℕ) :
    reflectFinsupp m c t = if 2 ≤ t ∧ t ≤ m + 1 then c (m + 2 - t) else 0 := rfl

private theorem reflectFinsupp_spec {m : ℕ} {c : ℕ →₀ ℕ}
    (hrange : ∀ i ∈ c.support, 1 ≤ i ∧ i ≤ m) :
    (∀ t ∈ (reflectFinsupp m c).support, 2 ≤ t ∧ t ≤ m + 1) ∧
    (reflectFinsupp m c).support.card = c.support.card ∧
    (∑ t ∈ (reflectFinsupp m c).support, reflectFinsupp m c t = ∑ i ∈ c.support, c i) ∧
    (∀ w : ℕ → ℕ, ∑ t ∈ (reflectFinsupp m c).support, reflectFinsupp m c t * w t =
      ∑ i ∈ c.support, c i * w (m + 2 - i)) := by
  have hmem : ∀ t, t ∈ (reflectFinsupp m c).support ↔
      2 ≤ t ∧ t ≤ m + 1 ∧ m + 2 - t ∈ c.support := fun t ↦ by
    rw [Finsupp.mem_support_iff, reflectFinsupp_apply, Finsupp.mem_support_iff]
    by_cases ht : 2 ≤ t ∧ t ≤ m + 1
    · simp [ht]
    · simp only [ht, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_and]
      exact fun h1 h2 _ ↦ ht ⟨h1, h2⟩
  have hsum : ∀ f : ℕ → ℕ → ℕ,
      ∑ t ∈ (reflectFinsupp m c).support, f t (reflectFinsupp m c t) =
        ∑ i ∈ c.support, f (m + 2 - i) (c i) := fun f ↦
    Finset.sum_bij (fun t _ ↦ m + 2 - t) (fun t ht ↦ ((hmem t).mp ht).2.2)
      (fun t₁ ht₁ t₂ ht₂ _ ↦ by have := (hmem t₁).mp ht₁; have := (hmem t₂).mp ht₂; omega)
      (fun i hi ↦ by
        have := hrange i hi; refine ⟨m + 2 - i, (hmem _).mpr ⟨by omega, by omega, ?_⟩, by omega⟩
        rwa [show m + 2 - (m + 2 - i) = i by omega])
      (fun t ht ↦ by
        have h1 := (hmem t).mp ht
        rw [reflectFinsupp_apply, ite_eq_left ⟨h1.1, h1.2.1⟩,
          show m + 2 - (m + 2 - t) = t by omega])
  have hcard : (reflectFinsupp m c).support.card = c.support.card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]; exact hsum (fun _ _ ↦ 1)
  exact ⟨fun t ht ↦ ⟨((hmem t).mp ht).1, ((hmem t).mp ht).2.1⟩, hcard,
    hsum (fun _ a ↦ a), fun w ↦ hsum (fun t a ↦ a * w t)⟩

/-- Projection-based vector summand minimality under the non-wrapping condition on `S_{m+2}`:
when `c'` is supported on `[1, m]` with `m ≥ J(v)` and `∑ c'_i x_{m+2-i} < x_{m+2}`, applying
`S_{m+2}` reduces directly to scalar summand minimality (`kZeckendorf_summand_minimal`). -/
theorem vector_zeckendorf_summand_minimal_of_proj_lt {k m : ℕ} (hk : 2 ≤ k)
    {v : Fin (k - 1) → ℤ} (hm : maxKbonacciIndex k hk v ≤ m)
    (c' : ℕ →₀ ℕ) (hc'_range : ∀ i ∈ c'.support, 1 ≤ i ∧ i ≤ m)
    (heval : vecRepEval k c' = v)
    (hnowrap : ∑ i ∈ c'.support, c' i * kbonacciNat k (m + 2 - i) < kbonacciNat k (m + 2)) :
    srSummandCount k hk v ≤ ∑ i ∈ c'.support, c' i := by
  let c := satisfyingRep k hk v
  have hc_sr : IsSatisfyingRep k c := satisfyingRep_isSatisfyingRep hk v
  have hc_range : ∀ i ∈ c.support, 1 ≤ i ∧ i ≤ m := fun i hi ↦
    ⟨(isSatisfyingRep_iff.mp hc_sr).1 i hi, (maxKbonacciIndex_le_iff hk).mp hm i hi⟩
  obtain ⟨hdc_b, hdc_card, _, hdc_w⟩ := reflectFinsupp_spec hc_range
  obtain ⟨hdc'_b, _, hdc'_sum, hdc'_w⟩ := reflectFinsupp_spec hc'_range
  let d_c := reflectFinsupp m c
  let d_c' := reflectFinsupp m c'
  have hd_c_kz : IsKZeckendorfRep k d_c := by
    rw [isKZeckendorfRep_iff]
    refine ⟨fun t ht ↦ (hdc_b t ht).1, fun t ↦ ?_, fun r hr hconsec ↦ ?_⟩
    · rw [reflectFinsupp_apply]; split_ifs
      · exact (isSatisfyingRep_iff.mp hc_sr).2.1 _
      · exact Nat.zero_le 1
    · by_cases hbound : r + k ≤ m + 2
      · refine (isSatisfyingRep_iff.mp hc_sr).2.2 (m + 2 - (r + k - 1)) (by omega) fun j hj ↦ ?_
        have h1 := hconsec (k - 1 - j) (by omega)
        rw [reflectFinsupp_apply, ite_eq_left (by omega)] at h1
        rwa [show m + 2 - (r + (k - 1 - j)) = m + 2 - (r + k - 1) + j by omega] at h1
      · have h1 := hconsec (k - 1) (by omega)
        rw [reflectFinsupp_apply, ite_eq_right (by omega)] at h1; omega
  have hproj_eq : ∀ d : ℕ →₀ ℕ, (∀ i ∈ d.support, 1 ≤ i ∧ i ≤ m) → vecRepEval k d = v →
      ∑ i ∈ d.support, d i * kbonacciNat k (m + 2 - i) < kbonacciNat k (m + 2) →
      (kbonacciProj k ((m : ℤ) + 2) v).toNat =
        ∑ i ∈ d.support, d i * kbonacciNat k (m + 2 - i) := by
    intro d hd_r hd_ev hd_lt
    have hsum_cast : ((∑ i ∈ d.support, d i * kbonacciNat k (m + 2 - i) : ℕ) : ℤ) =
        ∑ i ∈ d.support, (d i : ℤ) * kbonacci k ((m : ℤ) + 2 - i) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := hd_r i hi; rw [Nat.cast_mul, kbonacciNat_cast_int hk]; congr 2; omega
    have hproj : kbonacciProj k ((m : ℤ) + 2) v =
        ((∑ i ∈ d.support, d i * kbonacciNat k (m + 2 - i) : ℕ) : ℤ) := by
      rw [← hd_ev, kbonacciProj_vecRepEval hk, ← hsum_cast]
      refine Int.emod_eq_of_lt (Nat.cast_nonneg _) ?_
      have hlt_int : ((∑ i ∈ d.support, d i * kbonacciNat k (m + 2 - i) : ℕ) : ℤ) <
          (kbonacciNat k (m + 2) : ℤ) := by exact_mod_cast hd_lt
      rwa [kbonacciNat_cast_int hk] at hlt_int
    rw [hproj, Int.toNat_natCast]
  have hc_lt : ∑ i ∈ c.support, c i * kbonacciNat k (m + 2 - i) < kbonacciNat k (m + 2) := by
    have h1 := kZeckendorfEval_lt_of_supp_le hk (m := m + 1) (by omega) hd_c_kz
      (fun t ht ↦ (hdc_b t ht).2)
    rw [kZeckendorfEval_def] at h1; simp_rw [← kbonacciNat_def] at h1
    rwa [hdc_w (kbonacciNat k)] at h1
  have hc_eval_eq : kZeckendorfEval k d_c = (kbonacciProj k ((m : ℤ) + 2) v).toNat := by
    rw [kZeckendorfEval_def]; simp_rw [← kbonacciNat_def]
    rw [hdc_w (kbonacciNat k), hproj_eq c hc_range (satisfyingRep_isSatisfyingRepOf hk v).2 hc_lt]
  have hc'_eval_eq : ∑ t ∈ d_c'.support, d_c' t * kbonacciNat k t =
      (kbonacciProj k ((m : ℤ) + 2) v).toNat := by
    rw [hdc'_w (kbonacciNat k), hproj_eq c' hc'_range heval hnowrap]
  have hmin := (kZeckendorf_summand_minimal hk hd_c_kz hc_eval_eq
    (fun t ht ↦ (hdc'_b t ht).1) hc'_eval_eq).1
  rw [hdc_card, hdc'_sum, ← srSummandCount_def] at hmin; exact hmin

/-- Concrete check of index-shift and modular-wrapping behavior under `S_N`: for `k = 3`,
`v = (1, 1) = X_{-2} + X_{-1}` has `J(v) = 2` yet `S_3(1, 1) = 0 ≠ x_2 + x_1 = 2`; and for
`v = (2, 0) = X_{-4}` represented as `2 X_{-1}`, `x_N ≤ 2 x_{N-1}` wraps modulo `x_N` for every
`N ≥ 4`. -/
theorem vector_minimality_proj_wrap_example :
    kbonacciProj 3 3 (![1, 1] : Fin 2 → ℤ) = 0 ∧
      kbonacciNat 3 2 + kbonacciNat 3 1 = 2 ∧
      ∀ N : ℕ, 4 ≤ N → kbonacciNat 3 N ≤ 2 * kbonacciNat 3 (N - 1) := by
  have h1 : kbonacci 3 1 = 1 := (kbonacci_def (by decide) 1).2.1
  have h2 : kbonacci 3 2 = 1 := kbonacci_two (by decide)
  have h3 : kbonacci 3 3 = 2 := by
    have := kbonacci_add_one_eq_two_pow (k := 3) (m := 2) (by decide) (by decide) (by decide)
    norm_num at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [kbonacciProj_def, kbonacciDot_def, Fin.sum_univ_two]; norm_num [h1, h2, h3]
  · rw [kbonacciNat_one (by decide : 1 ≤ 3), kbonacciNat_def]; norm_num [h2]
  · intro N hN
    suffices h : kbonacci 3 N ≤ 2 * kbonacci 3 (N - 1 : ℕ) by
      have hcast : (kbonacciNat 3 N : ℤ) ≤ 2 * (kbonacciNat 3 (N - 1) : ℤ) := by
        rw [kbonacciNat_cast_int (by decide), kbonacciNat_cast_int (by decide)]; exact_mod_cast h
      exact_mod_cast hcast
    have hrec := kbonacci_add_one_add_sub (k := 3) (by decide) ((N - 1 : ℕ) : ℤ)
    have hnn : 0 ≤ kbonacci 3 (((N - 1 : ℕ) : ℤ) - (3 : ℕ)) :=
      kbonacci_nonneg (by decide) (by omega)
    rw [show (((N - 1 : ℕ) : ℤ) + 1) = (N : ℤ) by omega] at hrec; omega

/-! ### Section 5: Vector `ℓ₁` Norm and Lemma 1.11 (Anderson–Bicknell-Johnson Complexity) -/

/-- Integer `ℓ₁` norm `∑ i, |v i|` of a vector `v : Fin m → ℤ`. -/
def vecL1NormNat {m : ℕ} (v : Fin m → ℤ) : ℕ := ∑ i : Fin m, (v i).natAbs

theorem vecL1NormNat_def {m : ℕ} (v : Fin m → ℤ) :
    vecL1NormNat v = ∑ i : Fin m, (v i).natAbs := by rfl

/-- Real `ℓ₁` norm `‖v‖₁ = ∑ i, |v i|` of a vector `v : Fin m → ℤ`. -/
def vecL1Norm {m : ℕ} (v : Fin m → ℤ) : ℝ := ∑ i : Fin m, |(v i : ℝ)|

theorem vecL1Norm_def {m : ℕ} (v : Fin m → ℤ) : vecL1Norm v = ∑ i : Fin m, |(v i : ℝ)| := by rfl

private theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem vecL1Norm_eq_natCast {m : ℕ} (v : Fin m → ℤ) :
    vecL1Norm v = (vecL1NormNat v : ℝ) := by
  rw [vecL1Norm_def, vecL1NormNat_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (natAbs_cast_real (v i)).symm

theorem vecL1Norm_nonneg {m : ℕ} (v : Fin m → ℤ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem vecL1Norm_pos_iff {m : ℕ} {v : Fin m → ℤ} : 0 < vecL1Norm v ↔ v ≠ 0 := by
  rw [vecL1Norm_eq_natCast, Nat.cast_pos, vecL1NormNat_def,
    Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨i, _, hi⟩ h0; simp [h0] at hi
  · intro hv; by_contra h; push Not at h
    exact hv (funext fun i ↦ Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h i (Finset.mem_univ i))))

theorem one_le_vecL1Norm_of_ne_zero {m : ℕ} {v : Fin m → ℤ} (hv : v ≠ 0) : 1 ≤ vecL1Norm v := by
  have hpos : 0 < vecL1NormNat v := by
    have := vecL1Norm_pos_iff.mpr hv; rwa [vecL1Norm_eq_natCast, Nat.cast_pos] at this
  rw [vecL1Norm_eq_natCast]; exact_mod_cast hpos

theorem vecInfNorm_le_vecL1Norm {m : ℕ} (v : Fin m → ℤ) : vecInfNorm v ≤ vecL1Norm v := by
  rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg v)]
  intro i; rw [Real.norm_eq_abs, vecL1Norm_def]
  exact Finset.single_le_sum (f := fun j : Fin m ↦ |(v j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

theorem vecL1Norm_le_mul_vecInfNorm {m : ℕ} (v : Fin m → ℤ) :
    vecL1Norm v ≤ (m : ℝ) * vecInfNorm v := by
  rw [vecL1Norm_def]
  simpa using
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ abs_le_vecInfNorm v i

/-- Sequence of intermediate vectors visited by the recursive Anderson–Bicknell-Johnson algorithm
on input `v` before reaching `0` (so `v` is the head when `v ≠ 0`, and its length is
`abjPotential v`). -/
def abjPath (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : List (Fin (k - 1) → ℤ) :=
  if v = 0 then [] else v :: abjPath k hk (abjStep k v).1
termination_by abjPotential v
decreasing_by have h := (abjStep_invariants hk ‹¬ v = 0›).1; omega

/-- List of negative `k`-bonacci vector indices `{1, …, k}` accumulated along `abjPath k hk v`. -/
def abjDecomp (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : List ℕ :=
  if v = 0 then [] else (abjStep k v).2 :: abjDecomp k hk (abjStep k v).1
termination_by abjPotential v
decreasing_by have h := (abjStep_invariants hk ‹¬ v = 0›).1; omega

theorem abjPath_ne_zero {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    abjPath k hk v = v :: abjPath k hk (abjStep k v).1 := by
  rw [abjPath, ite_eq_right hv]

theorem abjPath_length {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (abjPath k hk v).length = abjPotential v := by
  induction hp : abjPotential v generalizing v with
  | zero =>
    have hv0 : v = 0 := (abjPotential_eq_zero_iff v).mp hp
    subst hv0; rw [abjPath, ite_eq_left rfl, List.length_nil]
  | succ n ih =>
    have hv : v ≠ 0 := fun h0 ↦ by rw [h0, (abjPotential_eq_zero_iff 0).mpr rfl] at hp; omega
    rw [abjPath, ite_eq_right hv, List.length_cons]
    have hdrop := (abjStep_invariants hk hv).1; rw [ih (abjStep k v).1 (by omega)]

theorem sum_abjDecomp {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ((abjDecomp k hk v).map fun m : ℕ ↦ kbonacciVec k (-(m : ℤ))).sum = v := by
  induction hp : abjPotential v generalizing v with
  | zero =>
    have hv0 : v = 0 := (abjPotential_eq_zero_iff v).mp hp
    subst hv0; rw [abjDecomp, ite_eq_left rfl]; simp
  | succ n ih =>
    have hv : v ≠ 0 := fun h0 ↦ by rw [h0, (abjPotential_eq_zero_iff 0).mpr rfl] at hp; omega
    rw [abjDecomp, ite_eq_right hv, List.map_cons, List.sum_cons]
    have hdrop := (abjStep_invariants hk hv).1
    rw [ih (abjStep k v).1 (by omega), add_comm, abjStep_add_eq hk v]

theorem abjPotential_of_nonneg {m : ℕ} {v : Fin m → ℤ} (hv : ∀ i, 0 ≤ v i) :
    abjPotential v = vecL1NormNat v := by
  rw [abjPotential_def, vecL1NormNat_def, abjNegDepth_eq_zero_of_nonneg hv, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by have := hv i; omega

theorem abjPotential_le_mul_vecL1NormNat {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    abjPotential v ≤ (k - 1) * vecL1NormNat v := by
  by_cases hnn : ∀ i, 0 ≤ v i
  · rw [abjPotential_of_nonneg hnn]; exact Nat.le_mul_of_pos_left _ (by omega)
  · push Not at hnn; obtain ⟨i₀, hi₀⟩ := hnn
    obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
      (fun i : Fin (k - 1) ↦ (-v i).toNat)
    have hdm : abjNegDepth v = (-v im).toNat := by rw [abjNegDepth_def]; exact him
    have hd_pos : 1 ≤ abjNegDepth v := by
      have := Finset.le_sup (f := fun i : Fin (k - 1) ↦ (-v i).toNat) (Finset.mem_univ i₀)
      rw [← abjNegDepth_def] at this; omega
    have him_zero : (v im + (abjNegDepth v : ℤ)).toNat = 0 := by omega
    have hd_le_l1 : abjNegDepth v ≤ vecL1NormNat v := by
      rw [vecL1NormNat_def, hdm, show (-v im).toNat = (v im).natAbs by omega]
      exact Finset.single_le_sum (f := fun j : Fin (k - 1) ↦ (v j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ im)
    have hsum_erase : ∑ i : Fin (k - 1), (v i + (abjNegDepth v : ℤ)).toNat =
        ∑ i ∈ Finset.univ.erase im, (v i + (abjNegDepth v : ℤ)).toNat := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im), him_zero, zero_add]
    have hsum_bound : ∑ i ∈ Finset.univ.erase im, (v i + (abjNegDepth v : ℤ)).toNat ≤
        (∑ i ∈ Finset.univ.erase im, (v i).natAbs) + (k - 2) * abjNegDepth v := by
      calc ∑ i ∈ Finset.univ.erase im, (v i + (abjNegDepth v : ℤ)).toNat
          ≤ ∑ i ∈ Finset.univ.erase im, ((v i).natAbs + abjNegDepth v) :=
            Finset.sum_le_sum fun i _ ↦ by omega
        _ = (∑ i ∈ Finset.univ.erase im, (v i).natAbs) +
            (Finset.univ.erase im).card * abjNegDepth v := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = (∑ i ∈ Finset.univ.erase im, (v i).natAbs) + (k - 2) * abjNegDepth v := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ im), Finset.card_univ, Fintype.card_fin,
              show k - 1 - 1 = k - 2 by omega]
    have herase_add :
        (v im).natAbs + ∑ i ∈ Finset.univ.erase im, (v i).natAbs = vecL1NormNat v := by
      rw [vecL1NormNat_def]
      exact Finset.add_sum_erase Finset.univ
        (fun i : Fin (k - 1) ↦ (v i).natAbs) (Finset.mem_univ im)
    have hdm_abs : abjNegDepth v = (v im).natAbs := by omega
    have hk_eq : (k - 1) * vecL1NormNat v = vecL1NormNat v + (k - 2) * vecL1NormNat v := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; simp [Nat.succ_mul]; ring
    have hmul : (k - 2) * abjNegDepth v ≤ (k - 2) * vecL1NormNat v := Nat.mul_le_mul_left _ hd_le_l1
    rw [abjPotential_def, hsum_erase]; omega

theorem vecInfNorm_le_two_mul_of_mem_abjPath {k : ℕ} (hk : 2 ≤ k) {v w : Fin (k - 1) → ℤ}
    (hw : w ∈ abjPath k hk v) : vecInfNorm w ≤ 2 * vecInfNorm v := by
  suffices hinv : ∀ (n : ℕ) (u : Fin (k - 1) → ℤ), abjPotential u = n →
      ∀ z ∈ abjPath k hk u, abjNegDepth z ≤ abjNegDepth u ∧
        ∀ j : Fin (k - 1), z j + (abjNegDepth z : ℤ) ≤ u j + (abjNegDepth u : ℤ) by
    obtain ⟨hd_le, hc_le⟩ := hinv (abjPotential v) v rfl w hw
    rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg (by linarith [vecInfNorm_nonneg v])]
    intro j; rw [Real.norm_eq_abs]
    have hd_real : (abjNegDepth v : ℝ) ≤ vecInfNorm v := by
      rcases Nat.eq_zero_or_pos (abjNegDepth v) with hd0 | hdpos
      · rw [hd0, Nat.cast_zero]; exact vecInfNorm_nonneg v
      · obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup Finset.univ
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin (k - 1) ↦ (-v i).toNat)
        have hdm : abjNegDepth v = (-v im).toNat := by rw [abjNegDepth_def]; exact him
        have habs : (abjNegDepth v : ℝ) ≤ |(v im : ℝ)| := by
          exact_mod_cast (by rw [hdm, abs_of_nonpos (by omega)]; omega :
            (abjNegDepth v : ℤ) ≤ |v im|)
        exact le_trans habs (abs_le_vecInfNorm v im)
    have hlo' : -(abjNegDepth v : ℝ) ≤ (w j : ℝ) := by
      have := neg_le_abjNegDepth w j; exact_mod_cast (by omega : -(abjNegDepth v : ℤ) ≤ w j)
    have hhi' : (w j : ℝ) ≤ (v j : ℝ) + (abjNegDepth v : ℝ) := by
      have := hc_le j; exact_mod_cast (by omega : w j ≤ v j + (abjNegDepth v : ℤ))
    have hvj : |(v j : ℝ)| ≤ vecInfNorm v := abs_le_vecInfNorm v j
    rw [abs_le]; exact ⟨by linarith [vecInfNorm_nonneg v], by linarith [(abs_le.mp hvj).2]⟩
  intro n; induction n with
  | zero =>
    intro u hu z hz; have hu0 : u = 0 := (abjPotential_eq_zero_iff u).mp hu
    subst hu0; rw [abjPath, ite_eq_left rfl] at hz; cases hz
  | succ n ih =>
    intro u hu z hz
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, (abjPotential_eq_zero_iff 0).mpr rfl] at hu; omega
    rw [abjPath, ite_eq_right hu_ne, List.mem_cons] at hz
    rcases hz with rfl | hz_tail
    · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
    · obtain ⟨hpot, hd1, hc1⟩ := abjStep_invariants hk hu_ne
      obtain ⟨hd2, hc2⟩ := ih (abjStep k u).1 (by omega) z hz_tail
      exact ⟨le_trans hd2 hd1, fun j ↦ le_trans (hc2 j) (hc1 j)⟩

/-- Maximum SR summand count along the recursive Anderson–Bicknell-Johnson path for `v`. -/
def abjMaxSummands (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  ((abjPath k hk v).map (srSummandCount k hk)).foldr max 0

theorem abjMaxSummands_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    abjMaxSummands k hk v = ((abjPath k hk v).map (srSummandCount k hk)).foldr max 0 := by rfl

/-- Worst-case operation count of the recursive Anderson–Bicknell-Johnson algorithm (`main.tex`
Appendix A): at each visited vector `w` on the path from `v` to `0`, normalizing the NSR/almost-SR
takes `k * (L(w) + 1)` steps. -/
def abjAlgSteps (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  ((abjPath k hk v).map fun w ↦ k * (srSummandCount k hk w + 1)).sum

theorem abjAlgSteps_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    abjAlgSteps k hk v =
      ((abjPath k hk v).map fun w ↦ k * (srSummandCount k hk w + 1)).sum := by rfl

private theorem list_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem list_sum_le_length_mul_bound {α : Type*} (L : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ L, f x ≤ B) : (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := hB a (by simp); have h2 := ih fun x hx ↦ hB x (by simp [hx]); omega

/-- Nonnegative-orthant complexity bound for the recursive Anderson–Bicknell-Johnson algorithm:
when all coordinates of `v` are nonnegative, `abjAlgSteps` is at most
`k * (L_max + 1) * ‖v‖₁`. -/
theorem abjAlgSteps_le_nonneg {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : ∀ i, 0 ≤ v i) :
    (abjAlgSteps k hk v : ℝ) ≤ (k : ℝ) * ((abjMaxSummands k hk v : ℝ) + 1) * vecL1Norm v := by
  have hnat : abjAlgSteps k hk v ≤ k * (abjMaxSummands k hk v + 1) * vecL1NormNat v := by
    rw [abjAlgSteps_def, ← abjPotential_of_nonneg hv, ← abjPath_length hk v, mul_comm]
    exact list_sum_le_length_mul_bound (abjPath k hk v) _ _ fun w hw ↦
      Nat.mul_le_mul_left k (Nat.add_le_add_right
        (list_le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)) 1)
  rw [vecL1Norm_eq_natCast]; exact_mod_cast hnat

/-- General complexity bound for the recursive Anderson–Bicknell-Johnson algorithm on `ℤ^{k-1}`:
accounting for non-positive orthant steps (`v ↦ v - X_{-k}`), `abjAlgSteps` is at most
`k * (k - 1) * (L_max + 1) * ‖v‖₁` (hence `O(k · L_max · ‖v‖₁)` for fixed `k`). -/
theorem abjAlgSteps_le {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (abjAlgSteps k hk v : ℝ) ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((abjMaxSummands k hk v : ℝ) + 1) * vecL1Norm v := by
  have hnat : abjAlgSteps k hk v ≤ k * (k - 1) * (abjMaxSummands k hk v + 1) * vecL1NormNat v := by
    have h1 : abjAlgSteps k hk v ≤ abjPotential v * (k * (abjMaxSummands k hk v + 1)) := by
      rw [abjAlgSteps_def, ← abjPath_length hk v]
      exact list_sum_le_length_mul_bound (abjPath k hk v) _ _ fun w hw ↦
        Nat.mul_le_mul_left k (Nat.add_le_add_right
          (list_le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)) 1)
    exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ (abjPotential_le_mul_vecL1NormNat hk v))
      (le_of_eq (by ring)))
  rw [vecL1Norm_eq_natCast]; exact_mod_cast hnat

/-- Concrete sign check for negative-direction steps at `k = 3` and `v = (-1, 0)`: `v + X_{-3} =
(-2, -1)` has strictly smaller entries and larger `ℓ₁` norm (`3 > 1`), whereas `w = v - X_{-3} =
(0, 1)` has strictly larger entries and satisfies `w + X_{-3} = v`. -/
theorem abj_case2_sign_check :
    let v : Fin 2 → ℤ := ![-1, 0]
    v + kbonacciVec 3 (-3) = ![-2, -1] ∧ vecL1NormNat v < vecL1NormNat (v + kbonacciVec 3 (-3)) ∧
      v - kbonacciVec 3 (-3) = ![0, 1] ∧ (v - kbonacciVec 3 (-3)) + kbonacciVec 3 (-3) = v := by
  dsimp only; have h3 : kbonacciVec 3 (-3) = ![-1, -1] := kbonacciVec_three_examples.2.2.1
  refine ⟨?_, ?_, ?_, sub_add_cancel _ _⟩
  · ext i; fin_cases i <;> simp [h3]
  · rw [vecL1NormNat_def, vecL1NormNat_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp [h3]
  · ext i; fin_cases i <;> simp [h3]

/-- Outside the nonnegative orthant, the recursive path length attains `(k - 1) * ‖v‖₁`: for
`v = (-M, 0, …, 0)`, `vecL1NormNat v = M` and `(abjPath k hk v).length = (k - 1) * M`. -/
theorem abjPath_length_neg_single_coord {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    let v : Fin (k - 1) → ℤ := Pi.single ⟨0, by omega⟩ (-(M : ℤ))
    vecL1NormNat v = M ∧ (abjPath k hk v).length = (k - 1) * M := by
  dsimp only; set i₀ : Fin (k - 1) := ⟨0, by omega⟩
  set v : Fin (k - 1) → ℤ := Pi.single i₀ (-(M : ℤ))
  have hl1 : vecL1NormNat v = M := by
    rw [vecL1NormNat_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (v i).natAbs = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [v, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest, add_zero]; simp [v]
  have hd : abjNegDepth v = M := le_antisymm
    (by
      rw [abjNegDepth_def]
      exact Finset.sup_le fun i _ ↦ by by_cases hi : i = i₀ <;> simp [v, hi])
    (by
      have h := Finset.le_sup (f := fun i : Fin (k - 1) ↦ (-v i).toNat) (Finset.mem_univ i₀)
      rw [← abjNegDepth_def] at h; simpa [v] using h)
  refine ⟨hl1, ?_⟩
  rw [abjPath_length hk v, abjPotential_def, hd, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hi₀ : (v i₀ + (M : ℤ)).toNat = 0 := by simp [v]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, (v i + (M : ℤ)).toNat = (k - 2) * M := by
    rw [Finset.sum_congr rfl fun i hi ↦ show (v i + (M : ℤ)).toNat = M by
      simp [v, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, show k - 1 - 1 = k - 2 by omega]
  rw [hi₀, zero_add, hrest]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩; simp [Nat.succ_mul]; ring

/-- Along the recursive ABJ path from `v`, an intermediate vector can have strictly more SR
summands than `v`: at `k = 3`, `v = (5, 1) = X_{-7}` has `L(v) = 1`, while `(4, 1) = X_{-7} +
X_{-3} + X_{-2}` lies on `abjPath 3 _ v` and has `3` summands (`L(v) < L_max`). -/
theorem abjMaxSummands_gt_srSummandCount_example :
    let v : Fin 2 → ℤ := ![5, 1]
    let w : Fin 2 → ℤ := ![4, 1]
    srSummandCount 3 (by decide) v = 1 ∧ w ∈ abjPath 3 (by decide) v ∧
      srSummandCount 3 (by decide) w = 3 ∧
      srSummandCount 3 (by decide) v < abjMaxSummands 3 (by decide) v := by
  dsimp only; obtain ⟨_, hx2, hx3, _, _, _, hx7, _⟩ := kbonacciVec_three_examples
  have hsr_v : satisfyingRep 3 (by decide) ![5, 1] = Finsupp.single 7 1 := by
    symm; refine eq_satisfyingRep_of_isSatisfyingRepOf (by decide) ⟨?_, ?_⟩
    · rw [isSatisfyingRep_iff]
      refine ⟨fun i hi ↦ by rw [Finsupp.mem_support_iff] at hi; by_cases h : i = 7 <;> simp_all,
        fun i ↦ by rw [Finsupp.single_apply]; split_ifs <;> omega, fun m _ hall ↦ ?_⟩
      have h0 := hall 0 (by decide); have h1 := hall 1 (by decide); have h2 := hall 2 (by decide)
      simp only [add_zero, Finsupp.single_apply] at h0 h1 h2; split_ifs at h0 h1 h2; omega
    · rw [vecRepEval_def, Finsupp.support_single 7 (by decide), Finset.sum_singleton]; simp [hx7]
  have hLv : srSummandCount 3 (by decide) ![5, 1] = 1 := by
    rw [srSummandCount_def, hsr_v, Finsupp.support_single 7 (by decide), Finset.card_singleton]
  have hstep : (abjStep 3 ![5, 1]).1 = ![4, 1] := by
    rw [abjStep_def]; set S := Finset.univ.filter fun j : Fin 2 ↦ 0 < (![5, 1] : Fin 2 → ℤ) j
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num⟩⟩
    have hmin : S.min' hne = 0 :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num⟩))
        (Fin.zero_le _)
    rw [dite_eq_left hne, hmin]; ext i; fin_cases i <;> simp
  have hw_mem : (![4, 1] : Fin 2 → ℤ) ∈ abjPath 3 (by decide) ![5, 1] := by
    have hv0 : (![5, 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
    have hw0 : (![4, 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
    rw [abjPath, ite_eq_right hv0, List.mem_cons]; right
    rw [hstep, abjPath, ite_eq_right hw0, List.mem_cons]; left; rfl
  let c : ℕ →₀ ℕ := Finsupp.single 7 1 + Finsupp.single 3 1 + Finsupp.single 2 1
  have hsupp : c.support = {2, 3, 7} := by
    ext i; simp only [c, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : i = 2 <;> by_cases h3 : i = 3 <;> by_cases h7 : i = 7 <;> simp_all; omega
  have hsr_w : satisfyingRep 3 (by decide) ![4, 1] = c := by
    symm; refine eq_satisfyingRep_of_isSatisfyingRepOf (by decide) ⟨?_, ?_⟩
    · rw [isSatisfyingRep_iff]
      refine ⟨fun i hi ↦ by rw [hsupp] at hi; simp only [Finset.mem_insert,
          Finset.mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> omega,
        fun i ↦ by
          simp only [c, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> omega,
        fun m _ hall ↦ ?_⟩
      have h0 := hall 0 (by decide); have h1 := hall 1 (by decide); have h2 := hall 2 (by decide)
      simp only [c, add_zero, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0 h1 h2
      split_ifs at h0 h1 h2 <;> omega
    · rw [vecRepEval_def, hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have hc : c 2 = 1 ∧ c 3 = 1 ∧ c 7 = 1 := by simp [c]
      simp only [hc.1, hc.2.1, hc.2.2, Nat.cast_one, one_smul]; norm_num
      rw [hx2, hx3, hx7]; ext i; fin_cases i <;> norm_num
  have hLw : srSummandCount 3 (by decide) ![4, 1] = 3 := by
    rw [srSummandCount_def, hsr_w, hsupp]; decide
  have hle : srSummandCount 3 (by decide) ![4, 1] ≤ abjMaxSummands 3 (by decide) ![5, 1] := by
    rw [abjMaxSummands_def]; exact list_le_foldr_max (List.mem_map.mpr ⟨![4, 1], hw_mem, rfl⟩)
  exact ⟨hLv, hw_mem, hLw, by omega⟩

private theorem srSummandCount_le_maxKbonacciIndex {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    srSummandCount k hk v ≤ maxKbonacciIndex k hk v := by
  rw [srSummandCount_def]
  have hsub : (satisfyingRep k hk v).support ⊆ Finset.Icc 1 (maxKbonacciIndex k hk v) :=
    fun i hi ↦ Finset.mem_Icc.mpr
      ⟨(isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v)).1 i hi,
       (maxKbonacciIndex_le_iff hk).mp le_rfl i hi⟩
  simpa using Finset.card_le_card hsub

private theorem foldr_max_le_of_forall {L : List ℕ} {B : ℕ} (h : ∀ x ∈ L, x ≤ B) :
    L.foldr max 0 ≤ B := by
  induction L with
  | nil => simp
  | cons a L ih => exact max_le (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

theorem sSup_shell_isBigO {α : Type*} (f : α → ℕ) (N : α → ℝ) (P : α → Prop)
    (g : ℝ → ℝ) (hex : ∃ u₀, P u₀ ∧ N u₀ ≤ 1)
    {C x₀ : ℝ} (hC : 0 < C) (hx₀ : 1 ≤ x₀) (hg_pos : ∀ x ≥ x₀, 0 < g x)
    (hb : ∀ x ≥ x₀, ∀ u, P u → N u ≤ x → (f u : ℝ) ≤ C * g x) :
    IsBigOReal (fun x : ℝ ↦ sSup {(f u : ℝ) | u ∈ {u : α | P u ∧ N u ≤ x}}) g := by
  obtain ⟨u₀, hu₀P, hu₀N⟩ := hex
  rw [isBigOReal_def]; refine ⟨C, hC, x₀, fun x hx ↦ ?_⟩
  let S : Set ℝ := {(f u : ℝ) | u ∈ {u : α | P u ∧ N u ≤ x}}
  have hupper : ∀ y ∈ S, y ≤ C * g x := by rintro _ ⟨u, ⟨huP, hux⟩, rfl⟩; exact hb x hx u huP hux
  have hmem : (f u₀ : ℝ) ∈ S := ⟨u₀, ⟨hu₀P, by linarith⟩, rfl⟩
  have hsSup_nn : 0 ≤ sSup S := le_csSup_of_le ⟨C * g x, hupper⟩ hmem (Nat.cast_nonneg _)
  rw [abs_of_nonneg hsSup_nn, abs_of_pos (hg_pos x hx)]
  exact csSup_le ⟨_, hmem⟩ hupper

theorem unit_vec_inf_witness {k : ℕ} (hk : 2 ≤ k) :
    ∃ u₀ : Fin (k - 1) → ℤ, u₀ ≠ 0 ∧ vecInfNorm u₀ ≤ 1 := by
  refine ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp at this, ?_⟩
  rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Pi.single_apply]; split_ifs <;> simp

private theorem one_le_sqrt_sub_one {k : ℕ} (hk : 2 ≤ k) : (1 : ℝ) ≤ √((k - 1 : ℕ) : ℝ) := by
  have hm : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm

private theorem log_vecEuclidNorm_le_sqrt {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    Real.log (vecEuclidNorm v) ≤ Real.log (√((k - 1 : ℕ) : ℝ)) + Real.log (vecInfNorm v) := by
  have hsq := one_le_sqrt_sub_one hk; have hinf := one_le_vecInfNorm_of_ne_zero hv
  rw [← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log (vecEuclidNorm_pos_iff.mpr hv) (vecEuclidNorm_le_sqrt_mul_vecInfNorm v)

private theorem le_div_log2_mul_log {A x : ℝ} (hA : 0 ≤ A) (hx : 2 ≤ x) :
    A ≤ (A / Real.log 2) * Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx) hA

theorem exists_abjMaxSummands_add_one_le_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ A > 0, ∀ x : ℝ, 2 ≤ x → ∀ v : Fin (k - 1) → ℤ, vecInfNorm v ≤ x →
      (abjMaxSummands k (by omega) v : ℝ) + 1 ≤ A * Real.log x := by
  obtain ⟨c, hc, d, hd, hlog_euc⟩ := (largeStepsLogBoundConjecture_def k).mp hconj hk
  have hsq : (1 : ℝ) ≤ √((k - 1 : ℕ) : ℝ) := one_le_sqrt_sub_one (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2sq : 0 ≤ Real.log (2 * √((k - 1 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  let D : ℝ := c * Real.log (2 * √((k - 1 : ℕ) : ℝ)) + d + 1
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  refine ⟨c + D / Real.log 2, by positivity, fun x hx v hvx ↦ ?_⟩
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hnat_bound : abjMaxSummands k (by omega) v ≤ Nat.floor (c * Real.log x + D - 1) := by
    rw [abjMaxSummands_def]; refine foldr_max_le_of_forall fun y hy ↦ ?_
    rw [List.mem_map] at hy; obtain ⟨w, hw, rfl⟩ := hy
    by_cases hw0 : w = 0
    · subst hw0
      have := srSummandCount_le_maxKbonacciIndex (by omega : 2 ≤ k) (0 : Fin (k - 1) → ℤ)
      rw [maxKbonacciIndex_zero] at this; omega
    · refine Nat.le_floor ?_
      have h1 : (srSummandCount k (by omega) w : ℝ) ≤ (largeStepsBound k (by omega) w : ℝ) := by
        exact_mod_cast le_trans (srSummandCount_le_maxKbonacciIndex (by omega) w)
          (maxKbonacciIndex_le_largeStepsBound (by omega) hw0)
      have h2 := hlog_euc w hw0
      have h3 : vecEuclidNorm w ≤ 2 * √((k - 1 : ℕ) : ℝ) * x := by
        have hw_inf := vecInfNorm_le_two_mul_of_mem_abjPath (by omega) hw
        have hwe := vecEuclidNorm_le_sqrt_mul_vecInfNorm w; nlinarith
      have hlog_w : Real.log (vecEuclidNorm w) ≤
          Real.log (2 * √((k - 1 : ℕ) : ℝ)) + Real.log x := by
        rw [← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_le_log (vecEuclidNorm_pos_iff.mpr hw0) h3
      dsimp [D]; nlinarith
  have hnn : 0 ≤ c * Real.log x + D - 1 := by dsimp [D]; nlinarith
  have hcast : (abjMaxSummands k (by omega) v : ℝ) ≤ (Nat.floor (c * Real.log x + D - 1) : ℝ) :=
    by exact_mod_cast hnat_bound
  have hD_le := le_div_log2_mul_log hD_pos.le hx
  linarith [Nat.floor_le hnn]

/-- Fixed-`k` complexity of the Anderson–Bicknell-Johnson recursive algorithm: assuming
`LargeStepsLogBoundConjecture k`, `abjAlgSteps k` over `{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O(x log x)`. -/
theorem abjAlgSteps_sup_isBigO_inf_mul_log_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal
      (fun x : ℝ ↦ sSup {(abjAlgSteps k (by omega) v : ℝ) | v ∈
        {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      (fun x : ℝ ↦ x * Real.log x) := by
  obtain ⟨A, hA, hmax_le⟩ := exists_abjMaxSummands_add_one_le_of_conjecture hk hconj
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 * A
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  refine sSup_shell_isBigO (abjAlgSteps k (by omega)) vecInfNorm (· ≠ 0) (fun x ↦ x * Real.log x)
    (unit_vec_inf_witness (by omega)) (C := K) (by dsimp [K]; positivity) (by norm_num)
    (fun x hx ↦ mul_pos (by linarith) (lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hx)))
    (fun x hx v _ hvx ↦ ?_)
  have hlogx_nn : 0 ≤ Real.log x := le_trans hlog2_pos.le (Real.log_le_log (by norm_num) hx)
  have hL1 : vecL1Norm v ≤ ((k - 1 : ℕ) : ℝ) * x :=
    le_trans (vecL1Norm_le_mul_vecInfNorm v) (mul_le_mul_of_nonneg_left hvx (Nat.cast_nonneg _))
  have hstep := abjAlgSteps_le (by omega : 2 ≤ k) v
  have hprod : ((abjMaxSummands k (by omega) v : ℝ) + 1) * vecL1Norm v ≤
      (A * Real.log x) * (((k - 1 : ℕ) : ℝ) * x) :=
    mul_le_mul (hmax_le x hx v hvx) hL1 (vecL1Norm_nonneg v) (mul_nonneg hA.le hlogx_nn)
  have hmul := mul_le_mul_of_nonneg_left hprod
    (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ))
  dsimp [K]; linarith

/-- Unconditional `O(‖v‖_∞ log ‖v‖_∞)` complexity bound for the Anderson–Bicknell-Johnson
recursive algorithm at `k = 3`. -/
theorem abjAlgSteps_sup_isBigO_inf_mul_log_k3 :
    IsBigOReal
      (fun x : ℝ ↦ sSup {(abjAlgSteps 3 (by decide) v : ℝ) | v ∈
        {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}})
      (fun x : ℝ ↦ x * Real.log x) :=
  abjAlgSteps_sup_isBigO_inf_mul_log_of_conjecture (by decide) largeStepsLogBoundConjecture_three

/-! ### Section 6: Proposition 2.5 — Small Steps -/

/-- Dot-product magnitude bound: for `k ≥ 2` and `n ≥ 2`,
`|v · (x_{n-1}, …, x_{n-(k-1)})| ≤ ‖v‖_∞ · x_n`. -/
theorem abs_kbonacciDot_le_vecInfNorm_mul_kbonacci {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n)
    (v : Fin (k - 1) → ℤ) :
    |(kbonacciDot k n v : ℝ)| ≤ vecInfNorm v * (kbonacci k n : ℝ) := by
  rw [kbonacciDot_def, Int.cast_sum]
  have hterm : ∀ r : Fin (k - 1),
      |(v r : ℝ) * (kbonacci k (n - 1 - r.1) : ℝ)| ≤
        vecInfNorm v * (kbonacci k (n - 1 - r.1) : ℝ) := fun r ↦ by
    have hnn : 0 ≤ (kbonacci k (n - 1 - r.1) : ℝ) := by exact_mod_cast kbonacci_nonneg hk (by omega)
    rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_right (abs_le_vecInfNorm v r) hnn
  have hsum_k : ∑ r : Fin (k - 1), (kbonacci k (n - 1 - r.1) : ℝ) ≤ (kbonacci k n : ℝ) := by
    suffices h : ∑ r : Fin (k - 1), kbonacci k (n - 1 - r.1) ≤ kbonacci k n by exact_mod_cast h
    rw [kbonacci_recurrence (by omega) n]
    have hbij : ∑ r : Fin (k - 1), kbonacci k (n - 1 - r.1) =
        ∑ i ∈ Finset.Icc 1 (k - 1), kbonacci k (n - i) :=
      Finset.sum_bij (fun r _ ↦ r.1 + 1) (fun r _ ↦ by rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ _ ↦ Fin.ext (by omega))
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ ↦ by congr 1; omega)
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun i hi _ ↦ kbonacci_nonneg hk (by rw [Finset.mem_Icc] at hi; omega)
  calc |∑ r : Fin (k - 1), ((v r * kbonacci k (n - 1 - r.1) : ℤ) : ℝ)|
      ≤ ∑ r : Fin (k - 1), |(v r : ℝ) * (kbonacci k (n - 1 - r.1) : ℝ)| := by
        simpa only [Int.cast_mul] using Finset.abs_sum_le_sum_abs
          (fun r : Fin (k - 1) ↦ (v r : ℝ) * (kbonacci k (n - 1 - r.1) : ℝ)) Finset.univ
    _ ≤ ∑ r : Fin (k - 1), vecInfNorm v * (kbonacci k (n - 1 - r.1) : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = vecInfNorm v * ∑ r : Fin (k - 1), (kbonacci k (n - 1 - r.1) : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ vecInfNorm v * (kbonacci k n : ℝ) := mul_le_mul_of_nonneg_left hsum_k (vecInfNorm_nonneg v)

theorem natAbs_kbonacciDot_div_kbonacciNat_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (v : Fin (k - 1) → ℤ) :
    (((kbonacciDot k n v).natAbs / kbonacciNat k n : ℕ) : ℝ) ≤ vecInfNorm v := by
  have hpos : (0 : ℝ) < (kbonacciNat k n : ℝ) := by exact_mod_cast kbonacciNat_pos hk (by omega)
  have hdiv_le : (((kbonacciDot k n v).natAbs / kbonacciNat k n : ℕ) : ℝ) ≤
      ((kbonacciDot k n v).natAbs : ℝ) / (kbonacciNat k n : ℝ) := by
    rw [le_div_iff₀ hpos]; exact_mod_cast Nat.div_mul_le_self _ (kbonacciNat k n)
  have hkn : (kbonacciNat k n : ℝ) = (kbonacci k n : ℝ) := by exact_mod_cast kbonacciNat_cast_int hk
  refine le_trans hdiv_le ?_; rw [div_le_iff₀ hpos, natAbs_cast_real, hkn]
  exact abs_kbonacciDot_le_vecInfNorm_mul_kbonacci hk (by omega) v

/-- Operations in step (i) of the Small Steps algorithm: computing `j_{ssb}` (`O(k)` ops). -/
def smallStepsBoundComputeOps (k : ℕ) : ℕ := 2 * k

theorem smallStepsBoundComputeOps_def (k : ℕ) : smallStepsBoundComputeOps k = 2 * k := by rfl

/-- Operations to evaluate `S_{j+2}(v)` via dot product (`k` ops) and modular reduction
(`|dot| / x_{j+2} + 1` steps). -/
def vecGreedyProjectionOps (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) : ℕ :=
  k + (kbonacciDot k ((j : ℤ) + 2) v).natAbs / kbonacciNat k (j + 2) + 1

theorem vecGreedyProjectionOps_def (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) :
    vecGreedyProjectionOps k v j =
      k + (kbonacciDot k ((j : ℤ) + 2) v).natAbs / kbonacciNat k (j + 2) + 1 := by rfl

/-- Operations for the vector Zeckendorf greedy phase given `j ≥ J(v)`: generating `j + 2`
`k`-bonacci numbers, evaluating `S_{j+2}(v)`, and running scalar greedy (`2 * j` ops). -/
def vecGreedyOps (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) : ℕ :=
  k * (j + 2) + vecGreedyProjectionOps k v j + 2 * j

theorem vecGreedyOps_def (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) :
    vecGreedyOps k v j = k * (j + 2) + vecGreedyProjectionOps k v j + 2 * j := by rfl

theorem vecGreedyOps_le {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) (j : ℕ) :
    (vecGreedyOps k v j : ℝ) ≤ ((k : ℝ) + 2) * (j : ℝ) + 3 * (k : ℝ) + vecInfNorm v + 1 := by
  rw [vecGreedyOps_def, vecGreedyProjectionOps_def]
  have hdiv := natAbs_kbonacciDot_div_kbonacciNat_le hk (n := j + 2) (by omega) v
  rw [show (((j + 2 : ℕ) : ℤ)) = (j : ℤ) + 2 by push_cast; ring] at hdiv; push_cast; linarith

/-- Total operation count of the Small Steps algorithm. -/
def smallStepsAlgSteps (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  smallStepsBoundComputeOps k + vecGreedyOps k v (smallStepsBound k hk v)

theorem smallStepsAlgSteps_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    smallStepsAlgSteps k hk v =
      smallStepsBoundComputeOps k + vecGreedyOps k v (smallStepsBound k hk v) := by rfl

/-- Uniform cubic-in-`k`, linear-in-`‖v‖_∞` time-complexity bound for the Small Steps algorithm:
`smallStepsAlgSteps` is bounded by `C * k³ * ‖v‖_∞` for all `k ≥ 2` and nonzero `v ∈ ℤ^{k-1}`. -/
theorem smallStepsAlgSteps_le_mul_cube_vecInfNorm :
    ∃ C > 0, ∀ (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ), v ≠ 0 →
      (smallStepsAlgSteps k hk v : ℝ) ≤ C * (k : ℝ) ^ 3 * vecInfNorm v := by
  refine ⟨11, by norm_num, fun k hk v hv ↦ ?_⟩
  rw [smallStepsAlgSteps_def, smallStepsBoundComputeOps_def, Nat.cast_add]
  have hgreedy := vecGreedyOps_le hk v (smallStepsBound k hk v)
  have hj := smallStepsBound_le_mul_vecInfNorm hk v
  have hinf : 1 ≤ vecInfNorm v := one_le_vecInfNorm_of_ne_zero hv
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hterm1 : ((k : ℝ) + 2) * (smallStepsBound k hk v : ℝ) ≤ 4 * (k : ℝ) ^ 3 * vecInfNorm v := by
    have hm := mul_le_mul (by linarith : (k : ℝ) + 2 ≤ 2 * (k : ℝ)) hj
      (Nat.cast_nonneg _) (by positivity)
    linarith [show (2 * (k : ℝ)) * (2 * (k : ℝ) ^ 2 * vecInfNorm v) =
      4 * (k : ℝ) ^ 3 * vecInfNorm v by ring]
  have hk2_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk2_cu : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  push_cast; nlinarith

/-- Fixed-`k` Big-`O` time complexity of the Small Steps algorithm: worst-case
`smallStepsAlgSteps` over `{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O(x)`. -/
theorem smallStepsAlgSteps_sup_isBigO_id {k : ℕ} (hk : 2 ≤ k) :
    IsBigOReal (fun x : ℝ ↦ sSup {(smallStepsAlgSteps k hk v : ℝ) | v ∈
      {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) id := by
  obtain ⟨C, hC, hb⟩ := smallStepsAlgSteps_le_mul_cube_vecInfNorm
  refine sSup_shell_isBigO (smallStepsAlgSteps k hk) vecInfNorm (· ≠ 0) id
    (unit_vec_inf_witness hk) (C := C * (k : ℝ) ^ 3) (by positivity) le_rfl
    (fun x hx ↦ by dsimp [id]; linarith) (fun x _ v hv hvx ↦ ?_)
  exact le_trans (hb k hk v hv) (mul_le_mul_of_nonneg_left hvx (by positivity))

/-! ### Section 7: Proposition 2.8 & Section 2.4 -/

/-- Set of negative `k`-bonacci vector indices `n ≥ 1` satisfying `‖X_{-n}‖₂ ≤ 2 ‖v‖₂` in the
Large Steps precomputation table. -/
def largeStepsTableSet (k : ℕ) (v : Fin (k - 1) → ℤ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * vecEuclidNorm v}

theorem largeStepsTableSet_def (k : ℕ) (v : Fin (k - 1) → ℤ) :
    largeStepsTableSet k v =
      {n : ℕ | 1 ≤ n ∧ vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * vecEuclidNorm v} := by rfl

/-- Highest negative index `n` in `largeStepsTableSet k v` (vectors generated in step (i)). -/
def largeStepsMaxTableIndex (k : ℕ) (v : Fin (k - 1) → ℤ) : ℕ := sSup (largeStepsTableSet k v)

theorem largeStepsMaxTableIndex_def (k : ℕ) (v : Fin (k - 1) → ℤ) :
    largeStepsMaxTableIndex k v = sSup (largeStepsTableSet k v) := by rfl

/-- Cardinality of `largeStepsTableSet k v` (entries scanned per step in step (ii)(a)). -/
def largeStepsTableSize (k : ℕ) (v : Fin (k - 1) → ℤ) : ℕ := (largeStepsTableSet k v).ncard

theorem largeStepsTableSize_def (k : ℕ) (v : Fin (k - 1) → ℤ) :
    largeStepsTableSize k v = (largeStepsTableSet k v).ncard := by rfl

/-- Total number of decomposition steps in `largeStepsDecomp k hk v`. -/
def largeStepsIterCount (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  (largeStepsDecomp k hk v).length

theorem largeStepsIterCount_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    largeStepsIterCount k hk v = (largeStepsDecomp k hk v).length := by rfl

/-- Operations required to compute `j_{lsb}` in steps (i)–(ii) of Appendix A: generating the table
(`k * maxTableIndex`) plus `largeStepsIterCount` iterations scanning and updating norms. -/
def largeStepsBoundComputeOps (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  k * largeStepsMaxTableIndex k v +
    largeStepsIterCount k hk v * (k * largeStepsTableSize k v + 2 * k)

theorem largeStepsBoundComputeOps_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    largeStepsBoundComputeOps k hk v = k * largeStepsMaxTableIndex k v +
      largeStepsIterCount k hk v * (k * largeStepsTableSize k v + 2 * k) := by rfl

/-- Total operation count of the Large Steps algorithm (`main.tex` Appendix A, steps (i)–(iii)). -/
def largeStepsAlgSteps (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  largeStepsBoundComputeOps k hk v + vecGreedyOps k v (largeStepsBound k hk v)

theorem largeStepsAlgSteps_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    largeStepsAlgSteps k hk v =
      largeStepsBoundComputeOps k hk v + vecGreedyOps k v (largeStepsBound k hk v) := by rfl

private theorem largeStepsBoundComputeOps_cast_eq {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (largeStepsBoundComputeOps k hk v : ℝ) = (k : ℝ) * ((largeStepsMaxTableIndex k v : ℝ) +
      (largeStepsIterCount k hk v : ℝ) * ((largeStepsTableSize k v : ℝ) + 2)) := by
  rw [largeStepsBoundComputeOps_def]; push_cast; ring

/-- Key structural lower bound: for every `k ≥ 2` and `n ≥ 1`, `n = J(X_{-n}) ≤ j_{lsb}(X_{-n})`. -/
theorem le_largeStepsBound_kbonacciVec_neg {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n ≤ largeStepsBound k hk (kbonacciVec k (-(n : ℤ))) := by
  have hne : kbonacciVec k (-(n : ℤ)) ≠ 0 := by
    rw [← maxKbonacciIndex_pos_iff hk, maxKbonacciIndex_kbonacciVec_neg hk hn]; omega
  have hle := maxKbonacciIndex_le_largeStepsBound hk hne
  rwa [maxKbonacciIndex_kbonacciVec_neg hk hn] at hle

theorem largeStepsIterCount_le_largeStepsBound_add_one {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    largeStepsIterCount k hk v ≤ largeStepsBound k hk v + 1 := by
  rw [largeStepsIterCount_def, largeStepsBound_def]
  have h1 : (largeStepsDecomp k hk v).length - 1 ≤
      k * ((largeStepsDecomp k hk v).length - 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem exists_largeStepsBound_le_log_inf_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ c > 0, ∃ d > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      (largeStepsBound k (by omega) v : ℝ) ≤ c * Real.log (vecInfNorm v) + d := by
  obtain ⟨c, hc, d, hd, hlog⟩ := (largeStepsLogBoundConjecture_def k).mp hconj hk
  have hsq : (1 : ℝ) ≤ √((k - 1 : ℕ) : ℝ) := one_le_sqrt_sub_one (by omega)
  let d' : ℝ := c * Real.log (√((k - 1 : ℕ) : ℝ)) + d
  refine ⟨c, hc, d', by dsimp [d']; nlinarith [Real.log_nonneg hsq], fun v hv ↦ ?_⟩
  have h1 := hlog v hv; have h2 := log_vecEuclidNorm_le_sqrt (by omega : 2 ≤ k) hv
  dsimp [d']; nlinarith

/-- Under `LargeStepsLogBoundConjecture k`, every index `n` in `largeStepsTableSet k v` is
bounded logarithmically by `c * log ‖v‖_∞ + d'`, requiring zero extra norm-growth hypotheses. -/
theorem exists_largeStepsTableSet_mem_le_log_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ c > 0, ∃ d > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      ∀ n ∈ largeStepsTableSet k v, (n : ℝ) ≤ c * Real.log (vecInfNorm v) + d := by
  obtain ⟨c, hc, d, hd, hlog⟩ := (largeStepsLogBoundConjecture_def k).mp hconj hk
  have hsq : (1 : ℝ) ≤ √((k - 1 : ℕ) : ℝ) := one_le_sqrt_sub_one (by omega)
  have hlog2sq : 0 ≤ Real.log (2 * √((k - 1 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  let d' : ℝ := c * Real.log (2 * √((k - 1 : ℕ) : ℝ)) + d
  refine ⟨c, hc, d', by dsimp [d']; nlinarith, fun v hv n hn ↦ ?_⟩
  rw [largeStepsTableSet_def] at hn; obtain ⟨hn1, hnorm⟩ := hn
  have hne : kbonacciVec k (-(n : ℤ)) ≠ 0 := by
    rw [← maxKbonacciIndex_pos_iff (by omega : 2 ≤ k),
      maxKbonacciIndex_kbonacciVec_neg (by omega) hn1]; omega
  have h1 : (n : ℝ) ≤ (largeStepsBound k (by omega) (kbonacciVec k (-(n : ℤ))) : ℝ) := by
    exact_mod_cast le_largeStepsBound_kbonacciVec_neg (by omega) hn1
  have h2 := hlog (kbonacciVec k (-(n : ℤ))) hne
  have h3 : vecEuclidNorm (kbonacciVec k (-(n : ℤ))) ≤ 2 * √((k - 1 : ℕ) : ℝ) * vecInfNorm v := by
    have := vecEuclidNorm_le_sqrt_mul_vecInfNorm v; nlinarith
  have hinf_pos : 0 < vecInfNorm v := lt_of_lt_of_le zero_lt_one (one_le_vecInfNorm_of_ne_zero hv)
  have hlog_le : Real.log (vecEuclidNorm (kbonacciVec k (-(n : ℤ)))) ≤
      Real.log (2 * √((k - 1 : ℕ) : ℝ)) + Real.log (vecInfNorm v) := by
    rw [← Real.log_mul (by linarith) hinf_pos.ne']
    exact Real.log_le_log (vecEuclidNorm_pos_iff.mpr hne) h3
  dsimp [d']; nlinarith

theorem largeStepsTableSize_le_maxTableIndex {k : ℕ} {v : Fin (k - 1) → ℤ}
    (hbdd : BddAbove (largeStepsTableSet k v)) :
    largeStepsTableSize k v ≤ largeStepsMaxTableIndex k v := by
  rw [largeStepsTableSize_def, largeStepsMaxTableIndex_def]
  let M := sSup (largeStepsTableSet k v)
  have hsub : largeStepsTableSet k v ⊆ (Finset.Icc 1 M : Set ℕ) := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hn.1, le_csSup hbdd hn⟩
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
    (by rw [Set.ncard_coe_finset]; simp [M])

theorem exists_largeStepsTable_bounds_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ c > 0, ∃ d > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      (largeStepsTableSize k v : ℝ) ≤ (largeStepsMaxTableIndex k v : ℝ) ∧
      (largeStepsMaxTableIndex k v : ℝ) ≤ c * Real.log (vecInfNorm v) + d := by
  obtain ⟨c, hc, d, hd, hmem⟩ := exists_largeStepsTableSet_mem_le_log_of_conjecture hk hconj
  refine ⟨c, hc, d, hd, fun v hv ↦ ?_⟩
  have hnn : 0 ≤ c * Real.log (vecInfNorm v) + d := by
    nlinarith [Real.log_nonneg (one_le_vecInfNorm_of_ne_zero hv)]
  have hbdd : BddAbove (largeStepsTableSet k v) :=
    ⟨Nat.floor (c * Real.log (vecInfNorm v) + d), fun n hn ↦ Nat.le_floor (hmem v hv n hn)⟩
  refine ⟨by exact_mod_cast largeStepsTableSize_le_maxTableIndex hbdd, ?_⟩
  rw [largeStepsMaxTableIndex_def]
  rcases (largeStepsTableSet k v).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]; simpa using hnn
  · exact le_trans (by exact_mod_cast csSup_le hne fun n hn ↦ Nat.le_floor (hmem v hv n hn))
      (Nat.floor_le hnn)

theorem exists_largeStepsBoundComputeOps_small_bound {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ M₀ > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 → vecInfNorm v ≤ 2 →
      (largeStepsBoundComputeOps k (by omega) v : ℝ) ≤ M₀ := by
  obtain ⟨c₁, hc₁, d₁, hd₁, hjb⟩ := exists_largeStepsBound_le_log_inf_of_conjecture hk hconj
  obtain ⟨c₂, hc₂, d₂, hd₂, htab⟩ := exists_largeStepsTable_bounds_of_conjecture hk hconj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₁ : ℝ := c₁ * Real.log 2 + d₁ + 1; let B₂ : ℝ := c₂ * Real.log 2 + d₂ + 2
  have hB₁ : 0 < B₁ := by dsimp [B₁]; nlinarith
  have hB₂ : 0 < B₂ := by dsimp [B₂]; nlinarith
  refine ⟨(k : ℝ) * (B₂ + B₁ * B₂), by positivity, fun v hv hv2 ↦ ?_⟩
  have hinf_pos : 0 < vecInfNorm v := lt_of_lt_of_le zero_lt_one (one_le_vecInfNorm_of_ne_zero hv)
  have hlog_v : Real.log (vecInfNorm v) ≤ Real.log 2 := Real.log_le_log hinf_pos hv2
  have hiter : (largeStepsIterCount k (by omega) v : ℝ) ≤ B₁ := by
    have h1 : (largeStepsIterCount k (by omega) v : ℝ) ≤ (largeStepsBound k (by omega) v : ℝ) + 1 :=
      by exact_mod_cast largeStepsIterCount_le_largeStepsBound_add_one (by omega) v
    have := hjb v hv; dsimp [B₁]; nlinarith
  obtain ⟨hsz_le, hmax_le⟩ := htab v hv
  have hmax_B2 : (largeStepsMaxTableIndex k v : ℝ) + 2 ≤ B₂ := by dsimp [B₂]; nlinarith
  rw [largeStepsBoundComputeOps_cast_eq]
  have hprod := mul_le_mul hiter (by linarith : (largeStepsTableSize k v : ℝ) + 2 ≤ B₂)
    (by positivity) hB₁.le
  nlinarith

/-- Assuming `LargeStepsLogBoundConjecture k`, computing the Large Steps bound `j_{lsb}` takes
`O((log ‖v‖_∞)²)` operations. -/
theorem exists_largeStepsBoundComputeOps_le_log_sq_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ C > 0, ∀ v : Fin (k - 1) → ℤ, 2 ≤ vecInfNorm v →
      (largeStepsBoundComputeOps k (by omega) v : ℝ) ≤ C * (Real.log (vecInfNorm v)) ^ 2 := by
  obtain ⟨c₁, hc₁, d₁, hd₁, hjb⟩ := exists_largeStepsBound_le_log_inf_of_conjecture hk hconj
  obtain ⟨c₂, hc₂, d₂, hd₂, htab⟩ := exists_largeStepsTable_bounds_of_conjecture hk hconj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A₁ : ℝ := c₁ + (d₁ + 1) / Real.log 2; let A₂ : ℝ := c₂ + (d₂ + 2) / Real.log 2
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 < A₂ := by dsimp [A₂]; positivity
  let C : ℝ := (k : ℝ) * (A₂ / Real.log 2 + A₁ * A₂)
  refine ⟨C, by dsimp [C]; positivity, fun v hv2 ↦ ?_⟩
  have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv2; linarith
  have hlogv_pos : 0 < Real.log (vecInfNorm v) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hv2)
  have hiter : (largeStepsIterCount k (by omega) v : ℝ) ≤ A₁ * Real.log (vecInfNorm v) := by
    have h1 : (largeStepsIterCount k (by omega) v : ℝ) ≤ (largeStepsBound k (by omega) v : ℝ) + 1 :=
      by exact_mod_cast largeStepsIterCount_le_largeStepsBound_add_one (by omega) v
    have h2 := hjb v hv; have hd1 := le_div_log2_mul_log (by linarith : 0 ≤ d₁ + 1) hv2
    dsimp [A₁]; nlinarith
  obtain ⟨hsz_le, hmax_le⟩ := htab v hv
  have htab2 : (largeStepsMaxTableIndex k v : ℝ) + 2 ≤ A₂ * Real.log (vecInfNorm v) := by
    have hd2 := le_div_log2_mul_log (by linarith : 0 ≤ d₂ + 2) hv2; dsimp [A₂]; nlinarith
  have hmax1 : (largeStepsMaxTableIndex k v : ℝ) ≤
      (A₂ / Real.log 2) * (Real.log (vecInfNorm v)) ^ 2 := by
    have hA2 := le_div_log2_mul_log hA₂.le hv2; nlinarith
  have hprod : (largeStepsIterCount k (by omega) v : ℝ) *
      ((largeStepsTableSize k v : ℝ) + 2) ≤ A₁ * A₂ * (Real.log (vecInfNorm v)) ^ 2 := by
    have hm := mul_le_mul hiter (by linarith : (largeStepsTableSize k v : ℝ) + 2 ≤
      A₂ * Real.log (vecInfNorm v)) (by positivity) (mul_nonneg hA₁.le hlogv_pos.le)
    linarith [show (A₁ * Real.log (vecInfNorm v)) * (A₂ * Real.log (vecInfNorm v)) =
      A₁ * A₂ * (Real.log (vecInfNorm v)) ^ 2 by ring]
  rw [largeStepsBoundComputeOps_cast_eq]
  have hk_mul := mul_le_mul_of_nonneg_left
    (by linarith : (largeStepsMaxTableIndex k v : ℝ) +
      (largeStepsIterCount k (by omega) v : ℝ) * ((largeStepsTableSize k v : ℝ) + 2) ≤
      (A₂ / Real.log 2 + A₁ * A₂) * (Real.log (vecInfNorm v)) ^ 2) (Nat.cast_nonneg k)
  dsimp [C]; linarith

theorem sSup_shell_log_sq_isBigO {k : ℕ} (hk : 3 ≤ k) (f : (Fin (k - 1) → ℤ) → ℕ)
    {C M₀ : ℝ} (hC : 0 < C) (hM₀ : 0 < M₀)
    (h2 : ∀ v : Fin (k - 1) → ℤ, 2 ≤ vecInfNorm v →
      (f v : ℝ) ≤ C * (Real.log (vecInfNorm v)) ^ 2)
    (hsmall : ∀ v : Fin (k - 1) → ℤ, v ≠ 0 → vecInfNorm v ≤ 2 → (f v : ℝ) ≤ M₀) :
    IsBigOReal (fun x : ℝ ↦ sSup {(f v : ℝ) | v ∈
      {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) (fun x : ℝ ↦ (Real.log x) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine sSup_shell_isBigO f vecInfNorm (· ≠ 0) (fun x ↦ (Real.log x) ^ 2)
    (unit_vec_inf_witness (by omega)) (C := max C (M₀ / (Real.log 2) ^ 2))
    (lt_of_lt_of_le hC (le_max_left _ _)) (by norm_num : (1 : ℝ) ≤ 2)
    (fun x hx ↦ sq_pos_of_pos (lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)))
    (fun x hx v hv hvx ↦ ?_)
  by_cases hv2 : 2 ≤ vecInfNorm v
  · have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) hvx) 2
    exact le_trans (h2 v hv2) (mul_le_mul (le_max_left _ _) hsq (sq_nonneg _)
      (le_trans hC.le (le_max_left _ _)))
  · have hsq_ge := pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) hx) 2
    have hM0_le : M₀ ≤ (M₀ / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlog2)]
      exact mul_le_mul_of_nonneg_left hsq_ge hM₀.le
    exact le_trans (hsmall v hv (le_of_not_ge hv2))
      (le_trans hM0_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Assuming `LargeStepsLogBoundConjecture k`, worst-case `largeStepsBoundComputeOps` over
`{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O((log x)²)`. -/
theorem largeStepsBoundComputeOps_sup_isBigO_log_sq_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsBoundComputeOps k (by omega) v : ℝ) | v ∈
      {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) (fun x : ℝ ↦ (Real.log x) ^ 2) := by
  obtain ⟨C, hC, h2⟩ := exists_largeStepsBoundComputeOps_le_log_sq_of_conjecture hk hconj
  obtain ⟨M₀, hM₀, hsmall⟩ := exists_largeStepsBoundComputeOps_small_bound hk hconj
  exact sSup_shell_log_sq_isBigO hk _ hC hM₀ h2 hsmall

/-- Unconditional `O((log ‖v‖_∞)²)` bound on computing `j_{lsb}` for `k = 3`. -/
theorem largeStepsBoundComputeOps_sup_isBigO_log_sq_k3 :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsBoundComputeOps 3 (by decide) v : ℝ) | v ∈
      {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) (fun x : ℝ ↦ (Real.log x) ^ 2) :=
  largeStepsBoundComputeOps_sup_isBigO_log_sq_of_conjecture (by decide)
    largeStepsLogBoundConjecture_three

private theorem log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (√x) ≤ √x :=
    by linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]
  have h2 : Real.log x = 2 * Real.log (√x) := by rw [Real.log_sqrt hx_pos.le]; ring
  have h3 : (Real.log x) ^ 2 ≤ (2 * √x) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hx) (by linarith) 2
  nlinarith [Real.sq_sqrt hx_pos.le]

/-- Conditional linear time-complexity bound for the Large Steps algorithm: for any fixed `k ≥ 3`
satisfying `LargeStepsLogBoundConjecture k`, `largeStepsAlgSteps` is `O(‖v‖_∞)`. -/
theorem exists_largeStepsAlgSteps_le_vecInfNorm_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    ∃ C > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      (largeStepsAlgSteps k (by omega) v : ℝ) ≤ C * vecInfNorm v := by
  obtain ⟨C₁, hC₁, hsq⟩ := exists_largeStepsBoundComputeOps_le_log_sq_of_conjecture hk hconj
  obtain ⟨M₀, hM₀, hsmall⟩ := exists_largeStepsBoundComputeOps_small_bound hk hconj
  obtain ⟨c₁, hc₁, d₁, hd₁, hjb⟩ := exists_largeStepsBound_le_log_inf_of_conjecture hk hconj
  let C : ℝ := max (4 * C₁) M₀ + ((k : ℝ) + 2) * (c₁ + d₁) + 3 * (k : ℝ) + 2
  refine ⟨C, by dsimp [C]; positivity, fun v hv ↦ ?_⟩
  have hinf_ge1 : 1 ≤ vecInfNorm v := one_le_vecInfNorm_of_ne_zero hv
  have hcomp_le : (largeStepsBoundComputeOps k (by omega) v : ℝ) ≤
      max (4 * C₁) M₀ * vecInfNorm v := by
    by_cases hv2 : 2 ≤ vecInfNorm v
    · have := hsq v hv2; have := log_sq_le_four_mul hinf_ge1; have := le_max_left (4 * C₁) M₀
      nlinarith
    · have := hsmall v hv (le_of_not_ge hv2); have := le_max_right (4 * C₁) M₀; nlinarith
  have hj_le : (largeStepsBound k (by omega) v : ℝ) ≤ (c₁ + d₁) * vecInfNorm v := by
    have := hjb v hv; have := Real.log_le_sub_one_of_pos (by linarith : 0 < vecInfNorm v); nlinarith
  have hgreedy := vecGreedyOps_le (by omega : 2 ≤ k) v (largeStepsBound k (by omega) v)
  rw [largeStepsAlgSteps_def, Nat.cast_add]; dsimp [C]; nlinarith

/-- Conditional Big-`O` time complexity for the Large Steps algorithm: for `k ≥ 3` assuming
`LargeStepsLogBoundConjecture k`, worst-case `largeStepsAlgSteps` over `{v ≠ 0 | ‖v‖_∞ ≤ x}` is
`O(x)`. -/
theorem largeStepsAlgSteps_sup_isBigO_id_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsAlgSteps k (by omega) v : ℝ) | v ∈
      {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) id := by
  obtain ⟨C, hC, hb⟩ := exists_largeStepsAlgSteps_le_vecInfNorm_of_conjecture hk hconj
  refine sSup_shell_isBigO (largeStepsAlgSteps k (by omega)) vecInfNorm (· ≠ 0) id
    (unit_vec_inf_witness (by omega)) hC le_rfl (fun x hx ↦ by dsimp [id]; linarith)
    (fun x _ v hv hvx ↦ le_trans (hb v hv) (mul_le_mul_of_nonneg_left hvx hC.le))

/-- Unconditional pointwise linear time bound for the Large Steps algorithm at `k = 3`. -/
theorem exists_largeStepsAlgSteps_le_vecInfNorm_k3 :
    ∃ C > 0, ∀ v : Fin 2 → ℤ, v ≠ 0 →
      (largeStepsAlgSteps 3 (by decide) v : ℝ) ≤ C * vecInfNorm v :=
  exists_largeStepsAlgSteps_le_vecInfNorm_of_conjecture (by decide)
    largeStepsLogBoundConjecture_three

/-- Unconditional Big-`O` linear time complexity for the Large Steps algorithm at `k = 3`: worst-
case `largeStepsAlgSteps` over `{v ≠ 0 | ‖v‖_∞ ≤ x}` is `O(x)`. -/
theorem largeStepsAlgSteps_sup_isBigO_id_k3 :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsAlgSteps 3 (by decide) v : ℝ) | v ∈
      {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) id :=
  largeStepsAlgSteps_sup_isBigO_id_of_conjecture (by decide) largeStepsLogBoundConjecture_three

end Papers.arxiv_2510_15923

end
