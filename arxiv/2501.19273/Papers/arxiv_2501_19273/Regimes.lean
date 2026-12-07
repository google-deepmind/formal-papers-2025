module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19273.OracleAndReplacement
public import Papers.arxiv_2501_19273.UpperBounds

import Papers.arxiv_2501_19273.SequenceBounds

/-!
# Sample-Complexity Regimes for Recursive Discrete Distribution Estimation

Formalization of the asymptotic and finite-stage minimax risk regimes for recursive self-consuming
discrete distribution estimation (`self-consumption_final_arxiv.tex`):

* **Section 1**: Proposition 1 (`prop_basic_lower_bound`,
  `prop_basic_upper_bound`) in the constant-bounded mixing regime $\alpha_i \ge l > 0$.
* **Section 2**: Proposition 2 (`prop_matching_cumulErrorTerm_le`,
  `prop_matching_lower_bound`, `prop_matching_k_indep_asymptotic`) in the matching regime
  $\alpha_i = \Omega(1 / \sum_{j < i} n_j \alpha_j^2)$ and its $k$-independent asymptotic
  refinement when $1 / \sum_{j < i} n_j \alpha_j^2 = o(\alpha_i)$.
* **Section 3**: Proposition 3 and Appendix D
  (`prop_non_matching_sum_sq_le`, `prop_non_matching_cumulErrorTerm_le`,
  `prop_non_matching_lower_bound`) in the fast-decay regime $\alpha_s = O(1 / \sum_{i < s} n_i
  \alpha_i^2)$ with $n_s \alpha_s = O(\sum_{i < s} n_i \alpha_i)$.
* **Section 4**: Claims 1 and 2 and Figure 2
  (`claim_matching_bounds`, `claim_matching_bounds_of_beta_le_one`,
  `claim_matching_oracle_gap`, `claim_matching_oracle_gap_of_beta_le_one`,
  `claim_non_matching_bounds`) for polynomial schedules $n_i \approx a(i+1)^{\beta+\gamma}$,
  $\alpha_i = (i+1)^{-\gamma}$.
* **Section 5**: Table 1 boundary regimes
  (`table1_fast_real_arrival_lower_bound`, `table1_bounded_cumul_samples_bounds`).
* **Section 6**: Intended-domain joint non-vacuity witness (`joint_non_vacuity_witness`).

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Table 1 (lines 106–132): `prop_basic_lower_bound`, `prop_basic_upper_bound`,
  `prop_matching_lower_bound`, `prop_matching_k_indep_asymptotic`, `prop_non_matching_lower_bound`,
  `table1_fast_real_arrival_lower_bound`, `table1_bounded_cumul_samples_bounds`.
* Claim 1 (lines 293–322): `claim_matching_bounds`,
  `claim_matching_bounds_of_beta_le_one`, `claim_matching_oracle_gap`,
  `claim_matching_oracle_gap_of_beta_le_one`.
* Claim 2 and Figure 2 (lines 326–355):
  `claim_non_matching_bounds`.
* Proposition 1 (lines 365–373): `prop_basic_lower_bound`,
  `prop_basic_upper_bound`.
* Proposition 2 (lines 376–384): `prop_matching_cumulErrorTerm_le`,
  `prop_matching_lower_bound`, `prop_matching_k_indep_asymptotic`.
* Proposition 3 and Appendix D (lines 388–401,
  611–664): `prop_non_matching_sum_sq_le`, `prop_non_matching_cumulErrorTerm_le`,
  `prop_non_matching_lower_bound`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory

/-! ### Common Summation Helpers -/

private lemma sum_sq_le_sum_of_mem_Icc (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i ≤ t, α i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 ≤
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i := by
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsq : α i ^ 2 ≤ α i := by nlinarith [(hα i hit).1, (hα i hit).2]
  exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

private lemma mul_sum_le_sum_sq_of_ge (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (hα_ge : ∀ i ≤ t, l ≤ α i) :
    l * ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ≤
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hαi : 0 ≤ α i := hl.trans (hα_ge i hit)
  calc
    l * ((n i : ℝ) * α i) = (n i : ℝ) * (l * α i) := by ring
    _ ≤ (n i : ℝ) * (α i * α i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hα_ge i hit) hαi)
          (Nat.cast_nonneg _)
    _ = (n i : ℝ) * α i ^ 2 := by ring

private lemma cumulErrorTerm_le_sum_linear {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : 0 ≤ α 0) (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin t, StageEstimator n k r.1) (ε : ℝ) :
    cumulErrorTerm n α t hα pHat ε ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i := by
  rw [cumulErrorTerm_eq_sum_Icc]
  have hsub : Finset.Icc 1 t ⊆ Finset.range (t + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  calc
    ∑ i ∈ Finset.Icc 1 t, (n i : ℝ) * α i * stageErrorProb n α t hα pHat i ε
      ≤ ∑ i ∈ Finset.Icc 1 t, (n i : ℝ) * α i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hmem := Finset.mem_Icc.mp hi
        have hw : 0 ≤ (n i : ℝ) * α i :=
          mul_nonneg (Nat.cast_nonneg _) (hα i hmem.1 hmem.2).1
        simpa using mul_le_mul_of_nonneg_left (stageErrorProb_le_one n α t hα pHat i ε) hw
    _ ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ ?_
        rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
        · exact mul_nonneg (Nat.cast_nonneg _) hα₀
        · exact mul_nonneg (Nat.cast_nonneg _)
            (hα i hi_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1

/-! ### 1. Constant-Bounded Mixing Regime (Proposition 1) -/

/-- Proposition 1, lower bound: when `2 ≤ k`, `α 0 = 1`, `l ≤ α i ≤ 1` for
all `i ≤ t` (`0 < l`), and `k / (4 * l) ≤ ∑_{i ≤ t} n_i α_i`, the minimax $\ell_2^2$ risk is at
least `(1 / 1024) / ∑_{i ≤ t} n_i α_i`. -/
theorem prop_basic_lower_bound {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {l : ℝ} (hl : 0 < l)
    (hα_ge : ∀ i ≤ t, l ≤ α i)
    (hthresh : (k : ℝ) / (4 * l) ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) :
    (1 / 1024 : ℝ) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) ≤
      minimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hα_all : ∀ i ≤ t, α i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hit
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [hα₀]
    · exact hα i hi_pos hit
  let S₁ := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i
  let S₂ := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2
  let H := cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (by positivity) hthresh
  have hS₂_ge : l * S₁ ≤ S₂ := mul_sum_le_sum_sq_of_ge n α t hl.le hα_ge
  have hS₂_le : S₂ ≤ S₁ := sum_sq_le_sum_of_mem_Icc n α t hα_all
  have hH_le : H ≤ S₁ := cumulErrorTerm_le_sum_linear n α t (by simp [hα₀]) hα pHat _
  have hH_nonneg : 0 ≤ H := cumulErrorTerm_nonneg n α t hα pHat _
  have hthresh_quad : (k : ℝ) / 4 ≤ S₂ + H := by
    have hk4 : (k : ℝ) / 4 ≤ l * S₁ := by
      have hmul := mul_le_mul_of_nonneg_left hthresh hl.le
      have hcancel : l * ((k : ℝ) / (4 * l)) = (k : ℝ) / 4 := by field_simp [hl.ne']
      linarith
    linarith
  have hdenom_pos : 0 < S₂ + H := lt_of_lt_of_le (by positivity) hthresh_quad
  have hlb := minimaxL2SqRisk_ge hk n α t hα₀ hα pHat hthresh_quad
  have hcmp : (1 / 1024 : ℝ) / S₁ ≤ (1 / 512 : ℝ) / (S₂ + H) := by
    rw [div_le_div_iff₀ hS₁_pos hdenom_pos]
    linarith
  exact hcmp.trans hlb

/-- Proposition 1, upper bound: under Theorem 2's hypotheses (`0 < n 0`,
`α 0 = 1`, `α i ∈ [0, 1]`, and `n i * α i ≤ ∑_{j ≤ i} n j * α j ^ 2`) and `0 < l ≤ α i` for all
`i ≤ t`, the Theorem 2 estimator `linearSelfConsumingEst` satisfies
`minimaxL2SqRisk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) ≤
((1 - 1 / k) / l) / ∑_{i ≤ t} n_i α_i`. -/
theorem prop_basic_upper_bound {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2)
    {l : ℝ} (hl : 0 < l) (hα_ge : ∀ i ≤ t, l ≤ α i) :
    minimaxL2SqRisk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) ≤
      ((1 - 1 / (k : ℝ)) / l) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) := by
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hnum_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hk_ge_one)
  let S₁ := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i
  let S₂ := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2
  have hS₁_pos : 0 < S₁ := by
    have h0_mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
    have h0_pos : 0 < (n 0 : ℝ) * α 0 := by
      have : (0 : ℝ) < (n 0 : ℝ) := Nat.cast_pos.mpr hn0
      simpa [hα0]
    have hnonneg : ∀ i ∈ Finset.range (t + 1), 0 ≤ (n i : ℝ) * α i := fun i hi ↦
      mul_nonneg (Nat.cast_nonneg _)
        (hl.le.trans (hα_ge i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum hnonneg h0_mem)
  have hS₂_ge : l * S₁ ≤ S₂ := mul_sum_le_sum_sq_of_ge n α t hl.le hα_ge
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (mul_pos hl hS₁_pos) hS₂_ge
  have hub : minimaxL2SqRisk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) ≤
      (1 - 1 / (k : ℝ)) / S₂ :=
    (minimaxL2SqRisk_le_worstCaseL2SqRisk n α t hα _ (linearSelfConsumingEst n α k t)).trans
      (worstCaseL2SqRisk_linearSelfConsumingEst_le n α k t hn0 hα0 hα hsched)
  refine hub.trans ?_
  rw [div_div, div_le_div_iff₀ hS₂_pos (mul_pos hl hS₁_pos)]
  exact mul_le_mul_of_nonneg_left hS₂_ge hnum_nonneg

/-! ### 2. Matching-Bounds Regime (Proposition 2) -/

/-- Proposition 2, cumulative error bound: if stage `0..t-1` estimators
satisfy `worstCaseL2SqRisk ≤ c₀ / ∑_{j < i} n_j α_j^2` and `1 ≤ C₁ * α i * ∑_{j < i} n_j α_j^2`
for `1 ≤ i ≤ t`, then `cumulErrorTerm(1/(4k)) ≤ 16 k^2 c₀ C₁ ∑_{i ≤ t} n_i α_i^2`. -/
theorem prop_matching_cumulErrorTerm_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {c₀ C₁ : ℝ} (hc₀ : 0 ≤ c₀) (hC₁ : 0 ≤ C₁)
    (hopt : ∀ r : Fin t,
      worstCaseL2SqRisk n α r.1 (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans r.2.le))
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
      c₀ / (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2))
    (hα_lb : ∀ i, 1 ≤ i → i ≤ t →
      1 ≤ C₁ * α i * ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2) :
    cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ≤
      16 * (k : ℝ) ^ 2 * c₀ * C₁ * ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  calc
    cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))
      ≤ 16 * (k : ℝ) ^ 2 *
          ∑ r : Fin t, (n (r.1 + 1) : ℝ) * α (r.1 + 1) *
            worstCaseL2SqRisk n α r.1 (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans r.2.le))
              (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) :=
        cumulErrorTerm_one_div_four_mul_le n α t hα pHat
    _ ≤ 16 * (k : ℝ) ^ 2 *
          ∑ r : Fin t, (c₀ * C₁) * ((n (r.1 + 1) : ℝ) * α (r.1 + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
        have hi₁ : 1 ≤ r.1 + 1 := Nat.succ_pos r.1
        have hi₂ : r.1 + 1 ≤ t := r.2
        have hlb_r := hα_lb (r.1 + 1) hi₁ hi₂
        have hS_pos : 0 < ∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2 := by
          by_contra hnot
          have hS_eq : ∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2 = 0 :=
            le_antisymm (not_lt.mp hnot)
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          rw [hS_eq, mul_zero] at hlb_r
          linarith
        have hinv_le : 1 / (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2) ≤
            C₁ * α (r.1 + 1) := by
          rw [div_le_iff₀ hS_pos]
          linarith
        have hrisk_le :
            worstCaseL2SqRisk n α r.1 (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans r.2.le))
              (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
            c₀ * C₁ * α (r.1 + 1) := by
          calc
            _ ≤ c₀ / (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2) := hopt r
            _ = c₀ * (1 / (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2)) :=
                (mul_one_div _ _).symm
            _ ≤ c₀ * (C₁ * α (r.1 + 1)) := mul_le_mul_of_nonneg_left hinv_le hc₀
            _ = c₀ * C₁ * α (r.1 + 1) := by ring
        have hw_nonneg : 0 ≤ (n (r.1 + 1) : ℝ) * α (r.1 + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (hα (r.1 + 1) hi₁ hi₂).1
        calc
          (n (r.1 + 1) : ℝ) * α (r.1 + 1) * _
            ≤ (n (r.1 + 1) : ℝ) * α (r.1 + 1) * (c₀ * C₁ * α (r.1 + 1)) :=
              mul_le_mul_of_nonneg_left hrisk_le hw_nonneg
          _ = (c₀ * C₁) * ((n (r.1 + 1) : ℝ) * α (r.1 + 1) ^ 2) := by ring
    _ ≤ 16 * (k : ℝ) ^ 2 * c₀ * C₁ * ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
        rw [← Finset.mul_sum]
        have hsum_le : ∑ r : Fin t, (n (r.1 + 1) : ℝ) * α (r.1 + 1) ^ 2 ≤
            ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ (n (i + 1) : ℝ) * α (i + 1) ^ 2) t,
            Finset.sum_range_succ']
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg (α 0)))
        calc
          16 * (k : ℝ) ^ 2 * ((c₀ * C₁) * ∑ r : Fin t, (n (r.1 + 1) : ℝ) * α (r.1 + 1) ^ 2)
            = 16 * (k : ℝ) ^ 2 * c₀ * C₁ * ∑ r : Fin t, (n (r.1 + 1) : ℝ) * α (r.1 + 1) ^ 2 := by
              ring
          _ ≤ 16 * (k : ℝ) ^ 2 * c₀ * C₁ * ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Proposition 2, Part 1: when $\alpha_i = \Omega(1 / \sum_{j < i} n_j
\alpha_j^2)$, the minimax $\ell_2^2$ risk is bounded below by
`(1 / (512 * (1 + 16 * k^2 * c₀ * C₁))) / ∑_{i ≤ t} n_i α_i^2`, matching the upper bound up to a
constant independent of the stage `t`. -/
theorem prop_matching_lower_bound {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {c₀ C₁ : ℝ} (hc₀ : 0 ≤ c₀) (hC₁ : 0 ≤ C₁)
    (hthresh : (k : ℝ) / 4 ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2)
    (hopt : ∀ r : Fin t,
      worstCaseL2SqRisk n α r.1 (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans r.2.le))
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
      c₀ / (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j ^ 2))
    (hα_lb : ∀ i, 1 ≤ i → i ≤ t →
      1 ≤ C₁ * α i * ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2) :
    (1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁))) /
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) ≤
      minimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let S := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2
  let H := cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hthresh
  have hH_nonneg : 0 ≤ H := cumulErrorTerm_nonneg n α t hα pHat _
  have hH_le : H ≤ 16 * (k : ℝ) ^ 2 * c₀ * C₁ * S :=
    prop_matching_cumulErrorTerm_le n α t hα pHat hc₀ hC₁ hopt hα_lb
  have hdenom_pos : 0 < S + H := by linarith
  have hlb := minimaxL2SqRisk_ge hk n α t hα₀ hα pHat (by linarith)
  have hfac_pos : 0 < 1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁ := by positivity
  have hcmp :
      (1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁))) / S ≤ (1 / 512 : ℝ) / (S + H) := by
    rw [div_le_div_iff₀ hS_pos hdenom_pos]
    have hmul := mul_le_mul_of_nonneg_left
      (show S + H ≤ (1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁) * S by linarith)
      (by positivity : (0 : ℝ) ≤ 1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁)))
    calc
      1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁)) * (S + H)
        ≤ 1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁)) *
            ((1 + 16 * (k : ℝ) ^ 2 * c₀ * C₁) * S) := hmul
      _ = 1 / 512 * S := by field_simp [hfac_pos.ne']
  exact hcmp.trans hlb

/-- Proposition 2, Part 2: if additionally
$1 / (\alpha_i \sum_{j < i} n_j \alpha_j^2) \to 0$ as $i \to \infty$ (i.e.
$1 / \sum_{j < i} n_j \alpha_j^2 = o(\alpha_i)$) and $\sum_{i \le t} n_i \alpha_i^2 \to +\infty$,
then for every `ε > 0` there exists `t₀` such that for all `t ≥ t₀`,
`(1 / (512 * (1 + ε))) / ∑_{i ≤ t} n_i α_i^2 ≤ minimaxL2SqRisk`, with constant independent of both
`t` and `k`. -/
theorem prop_matching_k_indep_asymptotic {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : ℕ, StageEstimator n k r) {c₀ C₁ : ℝ} (hc₀ : 0 ≤ c₀) (hC₁ : 0 ≤ C₁)
    (hopt : ∀ r : ℕ,
      worstCaseL2SqRisk n α r (fun j hj₁ _ ↦ hα j hj₁) (fun j ↦ pHat j.1) (pHat r) ≤
      c₀ / (∑ j ∈ Finset.range (r + 1), (n j : ℝ) * α j ^ 2))
    (hα_lb : ∀ i, 1 ≤ i → 1 ≤ C₁ * α i * ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2)
    (hlittle_o : Filter.Tendsto
      (fun i ↦ 1 / (α i * ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2))
      Filter.atTop (nhds 0))
    (hdiv : Filter.Tendsto (fun t ↦ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2)
      Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (1 / (512 * (1 + ε))) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) ≤
        minimaxL2SqRisk n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range (m + 1), (n i : ℝ) * α i ^ 2
  have hS_nonneg : ∀ m, 0 ≤ S m := fun m ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hS_pos_of_pos : ∀ i, 1 ≤ i → 0 < S (i - 1) := by
    intro i hi
    have hlb_i := hα_lb i hi
    have heq : ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2 = S (i - 1) := by
      dsimp only [S]; congr 2; exact (Nat.sub_add_cancel hi).symm
    rw [heq] at hlb_i
    by_contra hnot
    have hzero : S (i - 1) = 0 := le_antisymm (not_lt.mp hnot) (hS_nonneg (i - 1))
    rw [hzero, mul_zero] at hlb_i
    linarith
  have hα_pos_of_pos : ∀ i, 1 ≤ i → 0 < α i := by
    intro i hi
    have hlb_i := hα_lb i hi
    by_contra hnot
    have hzero : α i = 0 := le_antisymm (not_lt.mp hnot) (hα i hi).1
    rw [hzero, mul_zero, zero_mul] at hlb_i
    linarith
  let K₀ : ℝ := 16 * (k : ℝ) ^ 2 * c₀
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have htend_scaled : Filter.Tendsto
      (fun i ↦ K₀ / (α i * ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2))
      Filter.atTop (nhds 0) := by
    have hmul := hlittle_o.const_mul K₀
    simpa [K₀, div_eq_mul_inv] using hmul
  rw [Metric.tendsto_atTop] at htend_scaled
  obtain ⟨N₁, hN₁⟩ := htend_scaled (ε / 2) (half_pos hε)
  let t₁ := max N₁ 1
  have ht₁_pos : 1 ≤ t₁ := le_max_right N₁ 1
  have htail_step : ∀ i, t₁ ≤ i →
      (n i : ℝ) * α i *
        stageErrorProb n α i (fun j hj₁ _ ↦ hα j hj₁) (fun j ↦ pHat j.1) i
          (1 / (4 * (k : ℝ))) ≤
        (ε / 2) * ((n i : ℝ) * α i ^ 2) := by
    intro i hi
    have hi_pos : 1 ≤ i := ht₁_pos.trans hi
    have hdist := hN₁ i ((le_max_left N₁ 1).trans hi)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hK₀_nonneg
      (mul_nonneg (hα i hi_pos).1 (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))] at hdist
    have hS_prev_pos : 0 < ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2 := by
      have heq : ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2 = S (i - 1) := by
        dsimp only [S]; congr 2; exact (Nat.sub_add_cancel hi_pos).symm
      rw [heq]; exact hS_pos_of_pos i hi_pos
    have hαi_pos : 0 < α i := hα_pos_of_pos i hi_pos
    have hK₀_le : K₀ / (∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2) ≤ (ε / 2) * α i := by
      rw [div_le_iff₀ hS_prev_pos]
      have hmul := (div_le_iff₀ (mul_pos hαi_pos hS_prev_pos)).mp hdist.le
      nlinarith
    have hprob := stageErrorProb_one_div_four_mul_le n α i (fun j hj₁ _ ↦ hα j hj₁)
      (fun j ↦ pHat j.1) hi_pos le_rfl
    have hrisk := hopt (i - 1)
    have hS_eq : ∑ j ∈ Finset.range (i - 1 + 1), (n j : ℝ) * α j ^ 2 =
        ∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2 := by
      congr 2; exact Nat.sub_add_cancel hi_pos
    rw [hS_eq] at hrisk
    have hprob_le : stageErrorProb n α i (fun j hj₁ _ ↦ hα j hj₁) (fun j ↦ pHat j.1) i
        (1 / (4 * (k : ℝ))) ≤ (ε / 2) * α i := by
      calc
        _ ≤ 16 * (k : ℝ) ^ 2 *
              worstCaseL2SqRisk n α (i - 1) (fun j hj₁ _ ↦ hα j hj₁)
                (fun j ↦ pHat j.1) (pHat (i - 1)) := hprob
        _ ≤ 16 * (k : ℝ) ^ 2 * (c₀ / (∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2)) :=
            mul_le_mul_of_nonneg_left hrisk (by positivity)
        _ = K₀ / (∑ j ∈ Finset.range i, (n j : ℝ) * α j ^ 2) := by
            dsimp only [K₀]; ring
        _ ≤ (ε / 2) * α i := hK₀_le
    have hw_nonneg : 0 ≤ (n i : ℝ) * α i := mul_nonneg (Nat.cast_nonneg _) hαi_pos.le
    calc
      (n i : ℝ) * α i * _ ≤ (n i : ℝ) * α i * ((ε / 2) * α i) :=
          mul_le_mul_of_nonneg_left hprob_le hw_nonneg
      _ = (ε / 2) * ((n i : ℝ) * α i ^ 2) := by ring
  let B₀ : ℝ := 16 * (k : ℝ) ^ 2 * c₀ * C₁ * S (t₁ - 1)
  have hB₀_nonneg : 0 ≤ B₀ := mul_nonneg (by positivity) (hS_nonneg (t₁ - 1))
  rw [Filter.tendsto_atTop] at hdiv
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hdiv (max ((k : ℝ) / 4) (B₀ / (ε / 2))))
  refine ⟨max t₁ N₂, fun t ht ↦ ?_⟩
  have ht_ge_t₁ : t₁ ≤ t := (le_max_left t₁ N₂).trans ht
  have ht_ge_N₂ : N₂ ≤ t := (le_max_right t₁ N₂).trans ht
  have hSt_ge := hN₂ t ht_ge_N₂
  have hthresh : (k : ℝ) / 4 ≤ S t := (le_max_left _ _).trans hSt_ge
  have hB₀_le : B₀ ≤ (ε / 2) * S t := by
    have hdiv_le : B₀ / (ε / 2) ≤ S t := (le_max_right _ _).trans hSt_ge
    rwa [div_le_iff₀ (half_pos hε), mul_comm] at hdiv_le
  have hcumul_split :
      cumulErrorTerm n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) (1 / (4 * (k : ℝ))) ≤
        ε * S t := by
    rw [cumulErrorTerm_eq_sum_Icc]
    have hIcc_split : Finset.Icc 1 t = Finset.Icc 1 (t₁ - 1) ∪ Finset.Icc t₁ t := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (t₁ - 1)) (Finset.Icc t₁ t) := by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    rw [hIcc_split, Finset.sum_union hdisj]
    have hhead_eq : ∑ i ∈ Finset.Icc 1 (t₁ - 1),
        (n i : ℝ) * α i *
          stageErrorProb n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) i
            (1 / (4 * (k : ℝ))) =
        cumulErrorTerm n α (t₁ - 1) (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1)
          (1 / (4 * (k : ℝ))) := by
      rw [cumulErrorTerm_eq_sum_Icc]
      refine Finset.sum_congr rfl fun i hi ↦ congrArg (fun z ↦ (n i : ℝ) * α i * z) ?_
      exact (stageErrorProb_prefix_eq n α (by omega : t₁ - 1 ≤ t)
        (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) (Finset.mem_Icc.mp hi).2 _).symm
    have hhead_le :
        cumulErrorTerm n α (t₁ - 1) (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1)
          (1 / (4 * (k : ℝ))) ≤ B₀ :=
      prop_matching_cumulErrorTerm_le n α (t₁ - 1)
        (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) hc₀ hC₁
        (fun r ↦ hopt r.1) (fun i hi₁ _ ↦ hα_lb i hi₁)
    have htail_le :
        ∑ i ∈ Finset.Icc t₁ t,
          (n i : ℝ) * α i *
            stageErrorProb n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) i
              (1 / (4 * (k : ℝ))) ≤
          (ε / 2) * S t := by
      have hterm_le : ∀ i ∈ Finset.Icc t₁ t,
          (n i : ℝ) * α i *
            stageErrorProb n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) i
              (1 / (4 * (k : ℝ))) ≤
            (ε / 2) * ((n i : ℝ) * α i ^ 2) := by
        intro i hi
        have hmem := Finset.mem_Icc.mp hi
        have hpref := stageErrorProb_prefix_eq n α hmem.2 (fun j hj₁ _ ↦ hα j hj₁)
          (fun j ↦ pHat j.1) le_rfl (1 / (4 * (k : ℝ)))
        rw [← hpref]
        exact htail_step i hmem.1
      have hsub : Finset.Icc t₁ t ⊆ Finset.range (t + 1) := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
      calc
        _ ≤ ∑ i ∈ Finset.Icc t₁ t, (ε / 2) * ((n i : ℝ) * α i ^ 2) := Finset.sum_le_sum hterm_le
        _ = (ε / 2) * ∑ i ∈ Finset.Icc t₁ t, (n i : ℝ) * α i ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (ε / 2) * S t := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (half_pos hε).le
    rw [hhead_eq]
    linarith
  have hSt_pos : 0 < S t := lt_of_lt_of_le (by positivity) hthresh
  have hH_nonneg := cumulErrorTerm_nonneg n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1)
    (1 / (4 * (k : ℝ)))
  have hlb := minimaxL2SqRisk_ge hk n α t hα₀ (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1)
    (by dsimp only [S] at hthresh; linarith)
  have hcmp : (1 / (512 * (1 + ε))) / S t ≤
      (1 / 512 : ℝ) / (S t +
        cumulErrorTerm n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) (1 / (4 * (k : ℝ)))) := by
    rw [div_le_div_iff₀ hSt_pos (by linarith)]
    have hmul : S t +
        cumulErrorTerm n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1) (1 / (4 * (k : ℝ))) ≤
        (1 + ε) * S t := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hmul
      (by positivity : (0 : ℝ) ≤ 1 / (512 * (1 + ε)))
    calc
      1 / (512 * (1 + ε)) *
          (S t + cumulErrorTerm n α t (fun i hi₁ _ ↦ hα i hi₁) (fun i ↦ pHat i.1)
            (1 / (4 * (k : ℝ))))
        ≤ 1 / (512 * (1 + ε)) * ((1 + ε) * S t) := hmul'
      _ = 1 / 512 * S t := by field_simp [show (0 : ℝ) < 1 + ε by linarith]
  exact hcmp.trans hlb

/-! ### 3. Non-Matching Regime (Proposition 3, Appendix D) -/

/-- Proposition 3, Part 1 (Appendix D):
for antitone $[0, 1]$-valued mixing weights $\alpha$ with $\alpha_s \sum_{i < s} n_i \alpha_i^2
\le C$ and $n_s \alpha_s \le M_1 \sum_{i < s} n_i \alpha_i$, the effective sample size satisfies
$\sum_{i=0}^t n_i \alpha_i^2 \le \sqrt{n_0 \alpha_0 + C(2 + M_1)} \sqrt{\sum_{i=0}^t n_i \alpha_i}$.
-/
theorem prop_non_matching_sum_sq_le (n : ℕ → ℕ) (α : ℕ → ℝ) {C M₁ : ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (hα_anti : Antitone α)
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ s, 1 ≤ s → α s * (∑ i ∈ Finset.range s, (n i : ℝ) * α i ^ 2) ≤ C)
    (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ s, 1 ≤ s → (n s : ℝ) * α s ≤ M₁ * ∑ i ∈ Finset.range s, (n i : ℝ) * α i)
    (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 ≤
      Real.sqrt ((n 0 : ℝ) * α 0 + C * (2 + M₁)) *
        Real.sqrt (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) :=
  sum_sq_weight_le_mul_sqrt_sum n α hα_mem hα_anti hC_nonneg hC hM₁_nonneg hM₁ t

/-- Proposition 3, Part 2 (Appendix D):
when $n_s \alpha_s \le M_1 \sum_{i < s} n_i \alpha_i$,
$\sum_{i \le t} n_i \alpha_i \to +\infty$, and stage `0..t-1` estimators achieve worst-case
$\ell_2^2$ risk at most $M / \sqrt{\sum_{j \le i} n_j \alpha_j}$, the cumulative error term
satisfies
$h_t(1/(4k)) \le 16 M k^2 (1 + \sqrt{1 + M_1}) \sqrt{\sum_{i=0}^t n_i \alpha_i}$. -/
theorem prop_non_matching_cumulErrorTerm_le {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα_mem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {M₁ M : ℝ}
    (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ s, 1 ≤ s → (n s : ℝ) * α s ≤ M₁ * ∑ i ∈ Finset.range s, (n i : ℝ) * α i)
    (htendsto : Filter.Tendsto (fun m ↦ ∑ i ∈ Finset.range (m + 1), (n i : ℝ) * α i)
      Filter.atTop Filter.atTop)
    (hM_nonneg : 0 ≤ M)
    (hest : ∀ r : Fin t,
      worstCaseL2SqRisk n α r.1 (fun j _ _ ↦ hα_mem j)
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
      M / Real.sqrt (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j)) :
    cumulErrorTerm n α t (fun i _ _ ↦ hα_mem i) pHat (1 / (4 * (k : ℝ))) ≤
      16 * M * (k : ℝ) ^ 2 * (1 + Real.sqrt (1 + M₁)) *
        Real.sqrt (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let a : ℕ → ℝ := fun i ↦ (n i : ℝ) * α i
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hα_mem i).1
  have ha₀_pos : 0 < a 0 := pos_initial_of_tendsto_of_prefix_bound ha_nonneg hM₁ htendsto
  have ha_rec_pos : ∀ s, 1 ≤ s → a s ≤ (M₁ + 1) * ∑ i ∈ Finset.range s, a i := by
    intro s hs
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range s, a i := Finset.sum_nonneg fun i _ ↦ ha_nonneg i
    have h1 := hM₁ s hs
    dsimp only [a] at h1 ⊢
    linarith
  have hsum_sqrt_le :
      ∑ i ∈ Finset.Icc 1 t, a i / Real.sqrt (∑ j ∈ Finset.range i, a j) ≤
        (1 + Real.sqrt (1 + M₁)) * Real.sqrt (∑ i ∈ Finset.range (t + 1), a i) := by
    calc
      _ ≤ recursiveSqrtConst a * Real.sqrt (∑ i ∈ Finset.range (t + 1), a i) :=
          sum_div_sqrt_prefix_le ha_nonneg ha₀_pos (by linarith) ha_rec_pos t
      _ ≤ (1 + Real.sqrt (1 + M₁)) * Real.sqrt (∑ i ∈ Finset.range (t + 1), a i) :=
          mul_le_mul_of_nonneg_right
            (recursiveSqrtConst_le ha_nonneg ha₀_pos hM₁_nonneg hM₁) (Real.sqrt_nonneg _)
  have hfin_eq_Icc :
      ∑ r : Fin t, a (r.1 + 1) / Real.sqrt (∑ j ∈ Finset.range (r.1 + 1), a j) =
        ∑ i ∈ Finset.Icc 1 t, a i / Real.sqrt (∑ j ∈ Finset.range i, a j) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ a (i + 1) / Real.sqrt (∑ j ∈ Finset.range (i + 1), a j)) t]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  calc
    cumulErrorTerm n α t (fun i _ _ ↦ hα_mem i) pHat (1 / (4 * (k : ℝ)))
      ≤ 16 * (k : ℝ) ^ 2 *
          ∑ r : Fin t, a (r.1 + 1) *
            worstCaseL2SqRisk n α r.1 (fun j _ _ ↦ hα_mem j)
              (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) :=
        cumulErrorTerm_one_div_four_mul_le n α t (fun i _ _ ↦ hα_mem i) pHat
    _ ≤ 16 * (k : ℝ) ^ 2 *
          ∑ r : Fin t, M * (a (r.1 + 1) / Real.sqrt (∑ j ∈ Finset.range (r.1 + 1), a j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
        calc
          a (r.1 + 1) * _ ≤ a (r.1 + 1) * (M / Real.sqrt (∑ j ∈ Finset.range (r.1 + 1), a j)) :=
              mul_le_mul_of_nonneg_left (hest r) (ha_nonneg (r.1 + 1))
          _ = M * (a (r.1 + 1) / Real.sqrt (∑ j ∈ Finset.range (r.1 + 1), a j)) := by ring
    _ = 16 * M * (k : ℝ) ^ 2 *
          ∑ i ∈ Finset.Icc 1 t, a i / Real.sqrt (∑ j ∈ Finset.range i, a j) := by
        rw [← Finset.mul_sum, hfin_eq_Icc]; ring
    _ ≤ 16 * M * (k : ℝ) ^ 2 *
          ((1 + Real.sqrt (1 + M₁)) * Real.sqrt (∑ i ∈ Finset.range (t + 1), a i)) :=
        mul_le_mul_of_nonneg_left hsum_sqrt_le (by positivity)
    _ = 16 * M * (k : ℝ) ^ 2 * (1 + Real.sqrt (1 + M₁)) *
          Real.sqrt (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) := by
        dsimp only [a]; ring

/-- Proposition 3: under the four structural conditions of
Proposition 3 and inductive accuracy $O(1 / \sqrt{\sum_{j \le i} n_j \alpha_j})$ at stages
`0..t-1`, the minimax $\ell_2^2$ risk at stage `t` is bounded below by
$m / \sqrt{\sum_{i=0}^t n_i \alpha_i}$ with explicit constant $m > 0$ independent of `t`. -/
theorem prop_non_matching_lower_bound {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα_mem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (hα_anti : Antitone α)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {C M₁ M : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ s, 1 ≤ s → α s * (∑ i ∈ Finset.range s, (n i : ℝ) * α i ^ 2) ≤ C)
    (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ s, 1 ≤ s → (n s : ℝ) * α s ≤ M₁ * ∑ i ∈ Finset.range s, (n i : ℝ) * α i)
    (htendsto : Filter.Tendsto (fun m ↦ ∑ i ∈ Finset.range (m + 1), (n i : ℝ) * α i)
      Filter.atTop Filter.atTop)
    (hM_nonneg : 0 ≤ M)
    (hest : ∀ r : Fin t,
      worstCaseL2SqRisk n α r.1 (fun j _ _ ↦ hα_mem j)
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
      M / Real.sqrt (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * α j)) :
    let K₁ := Real.sqrt ((n 0 : ℝ) * α 0 + C * (2 + M₁))
    let K₂ := 16 * M * (k : ℝ) ^ 2 * (1 + Real.sqrt (1 + M₁))
    min (1 / (512 * (K₁ + K₂))) (Real.sqrt ((n 0 : ℝ) * α 0) / (128 * (k : ℝ))) /
        Real.sqrt (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i) ≤
      minimaxL2SqRisk n α t (fun i _ _ ↦ hα_mem i) pHat := by
  intro K₁ K₂
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun i ↦ (n i : ℝ) * α i
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ mul_nonneg (Nat.cast_nonneg _) (hα_mem i).1
  have ha₀_pos : 0 < a 0 := pos_initial_of_tendsto_of_prefix_bound ha_nonneg hM₁ htendsto
  let S₁ := ∑ i ∈ Finset.range (t + 1), a i
  have hS₁_ge_a₀ : a 0 ≤ S₁ :=
    Finset.single_le_sum (fun i _ ↦ ha_nonneg i) (Finset.mem_range.mpr (Nat.succ_pos t))
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le ha₀_pos hS₁_ge_a₀
  have hsqrt_S₁_pos : 0 < Real.sqrt S₁ := Real.sqrt_pos.mpr hS₁_pos
  have hK₁_pos : 0 < K₁ := Real.sqrt_pos.mpr (by dsimp only [a] at ha₀_pos; positivity)
  have hK₂_nonneg : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let D := (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
    cumulErrorTerm n α t (fun i _ _ ↦ hα_mem i) pHat (1 / (4 * (k : ℝ)))
  have hD_le : D ≤ (K₁ + K₂) * Real.sqrt S₁ := by
    have h1 := prop_non_matching_sum_sq_le n α hα_mem hα_anti hC_nonneg hC hM₁_nonneg hM₁ t
    have h2 := prop_non_matching_cumulErrorTerm_le n α t hα_mem pHat hM₁_nonneg hM₁
      htendsto hM_nonneg hest
    dsimp only [D, K₁, K₂, S₁, a]
    linarith
  rcases le_total ((k : ℝ) / 4) D with hge | hle
  · have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hge
    have hlb := minimaxL2SqRisk_ge hk n α t hα₀ (fun i _ _ ↦ hα_mem i) pHat hge
    have h1 : min (1 / (512 * (K₁ + K₂))) (Real.sqrt (a 0) / (128 * (k : ℝ))) / Real.sqrt S₁ ≤
        (1 / (512 * (K₁ + K₂))) / Real.sqrt S₁ :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsqrt_S₁_pos.le
    have h2 : (1 / (512 * (K₁ + K₂))) / Real.sqrt S₁ ≤ (1 / 512 : ℝ) / D := by
      rw [div_le_div_iff₀ hsqrt_S₁_pos hD_pos]
      have hmul := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 1 / (512 * (K₁ + K₂)))
      calc
        1 / (512 * (K₁ + K₂)) * D
          ≤ 1 / (512 * (K₁ + K₂)) * ((K₁ + K₂) * Real.sqrt S₁) := hmul
        _ = 1 / 512 * Real.sqrt S₁ := by field_simp [hK₁_pos.ne', hK₂_nonneg]
    exact (h1.trans h2).trans hlb
  · have hlb := minimaxL2SqRisk_ge_of_le_quarter hk n α t hα₀ (fun i _ _ ↦ hα_mem i) pHat hle
    have h1 : min (1 / (512 * (K₁ + K₂))) (Real.sqrt (a 0) / (128 * (k : ℝ))) / Real.sqrt S₁ ≤
        (Real.sqrt (a 0) / (128 * (k : ℝ))) / Real.sqrt S₁ :=
      div_le_div_of_nonneg_right (min_le_right _ _) hsqrt_S₁_pos.le
    have h2 : (Real.sqrt (a 0) / (128 * (k : ℝ))) / Real.sqrt S₁ ≤ 1 / (128 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hsqrt_S₁_pos (by positivity)]
      have hsqrt_le : Real.sqrt (a 0) ≤ Real.sqrt S₁ := Real.sqrt_le_sqrt hS₁_ge_a₀
      calc
        Real.sqrt (a 0) / (128 * (k : ℝ)) * (128 * (k : ℝ)) = Real.sqrt (a 0) :=
          div_mul_cancel₀ _ (by positivity)
        _ ≤ 1 * Real.sqrt S₁ := by linarith
    exact (h1.trans h2).trans hlb

/-! ### 4. Polynomial-Schedule Claims (Claims 1 and 2) -/

/-- Polynomial mixing-weight schedule $\alpha_i = (i + 1)^{-\gamma}$. -/
@[expose] noncomputable def polyAlpha (γ : ℝ) (i : ℕ) : ℝ :=
  (((i : ℝ) + 1) ^ (-γ))

/-- Explicit formula for `polyAlpha`. -/
theorem polyAlpha_def (γ : ℝ) (i : ℕ) :
    polyAlpha γ i = (((i : ℝ) + 1) ^ (-γ)) := rfl

@[simp]
theorem polyAlpha_zero (γ : ℝ) : polyAlpha γ 0 = 1 := by
  simp [polyAlpha_def]

/-- Positivity of `polyAlpha`. -/
theorem polyAlpha_pos (γ : ℝ) (i : ℕ) : 0 < polyAlpha γ i := by
  rw [polyAlpha_def]; exact Real.rpow_pos_of_pos (by positivity) _

/-- For `0 ≤ γ`, `polyAlpha γ i ∈ [0, 1]`. -/
theorem polyAlpha_mem_Icc {γ : ℝ} (hγ : 0 ≤ γ) (i : ℕ) : polyAlpha γ i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(polyAlpha_pos γ i).le, ?_⟩
  rw [polyAlpha_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])
    (neg_nonpos.mpr hγ)

private lemma poly_linear_sum_bounds {a β γ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hγ : 0 < γ)
    (n : ℕ → ℕ)
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1) (t : ℕ) :
    (a / (β + 1)) * (((t : ℝ) + 1) ^ (β + 1)) ≤
        ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ∧
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ≤
        (a + 1) * (((t : ℝ) + 1) ^ (β + 1)) := by
  have hterm_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ β) ≤ (n i : ℝ) * polyAlpha γ i := by
    intro i
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    calc
      a * (((i : ℝ) + 1) ^ β) = (a * (((i : ℝ) + 1) ^ (β + γ))) * polyAlpha γ i := by
          rw [polyAlpha_def, mul_assoc, ← Real.rpow_add hi_pos, add_neg_cancel_right]
      _ ≤ (n i : ℝ) * polyAlpha γ i :=
          mul_le_mul_of_nonneg_right (hn_lo i) (polyAlpha_pos γ i).le
  have hterm_hi : ∀ i : ℕ, (n i : ℝ) * polyAlpha γ i ≤ (a + 1) * (((i : ℝ) + 1) ^ β) := by
    intro i
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi_ge_one : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hrem : polyAlpha γ i ≤ (((i : ℝ) + 1) ^ β) := by
      rw [polyAlpha_def]
      exact Real.rpow_le_rpow_of_exponent_le hi_ge_one (by linarith)
    calc
      (n i : ℝ) * polyAlpha γ i ≤ (a * (((i : ℝ) + 1) ^ (β + γ)) + 1) * polyAlpha γ i :=
          mul_le_mul_of_nonneg_right (hn_hi i) (polyAlpha_pos γ i).le
      _ = a * (((i : ℝ) + 1) ^ β) + polyAlpha γ i := by
          rw [add_mul, one_mul, polyAlpha_def, mul_assoc, ← Real.rpow_add hi_pos,
            add_neg_cancel_right]
      _ ≤ (a + 1) * (((i : ℝ) + 1) ^ β) := by linarith
  have hmax : max 1 (1 / (β + 1)) = 1 :=
    max_eq_left ((div_le_one (by linarith)).mpr (by linarith))
  refine ⟨?_, ?_⟩
  · calc
      (a / (β + 1)) * (((t : ℝ) + 1) ^ (β + 1))
        = a * ((((t : ℝ) + 1) ^ (β + 1)) / (β + 1)) := by ring
      _ ≤ a * ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left (rpow_sum_lower_bound_of_nonneg hβ.le t) ha.le
      _ = ∑ i ∈ Finset.range (t + 1), a * (((i : ℝ) + 1) ^ β) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i :=
          Finset.sum_le_sum fun i _ ↦ hterm_lo i
  · calc
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i
        ≤ ∑ i ∈ Finset.range (t + 1), (a + 1) * (((i : ℝ) + 1) ^ β) :=
          Finset.sum_le_sum fun i _ ↦ hterm_hi i
      _ = (a + 1) * ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ β) := (Finset.mul_sum _ _ _).symm
      _ ≤ (a + 1) * (max 1 (1 / (β + 1)) * (((t : ℝ) + 1) ^ (β + 1))) :=
          mul_le_mul_of_nonneg_left (rpow_sum_upper_bound (by linarith) t) (by linarith)
      _ = (a + 1) * (((t : ℝ) + 1) ^ (β + 1)) := by rw [hmax, one_mul]

private lemma poly_quad_sum_bounds {a β γ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hγ : 0 < γ)
    (hsub : -1 < β - γ) (n : ℕ → ℕ)
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1) (t : ℕ) :
    a * min (1 / (β - γ + 1)) 1 * (((t : ℝ) + 1) ^ (β - γ + 1)) ≤
        ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 ∧
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 ≤
        (a + 1) * max 1 (1 / (β - γ + 1)) * (((t : ℝ) + 1) ^ (β - γ + 1)) := by
  have hsq_eq : ∀ i : ℕ, polyAlpha γ i ^ 2 = (((i : ℝ) + 1) ^ (-2 * γ)) := fun i ↦ by
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [polyAlpha_def, sq, ← Real.rpow_add hi_pos]; ring_nf
  have hterm_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β - γ)) ≤ (n i : ℝ) * polyAlpha γ i ^ 2 := by
    intro i
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    calc
      a * (((i : ℝ) + 1) ^ (β - γ)) = (a * (((i : ℝ) + 1) ^ (β + γ))) * polyAlpha γ i ^ 2 := by
          rw [hsq_eq i, mul_assoc, ← Real.rpow_add hi_pos]; congr 2; ring
      _ ≤ (n i : ℝ) * polyAlpha γ i ^ 2 :=
          mul_le_mul_of_nonneg_right (hn_lo i) (sq_nonneg _)
  have hterm_hi : ∀ i : ℕ,
      (n i : ℝ) * polyAlpha γ i ^ 2 ≤ (a + 1) * (((i : ℝ) + 1) ^ (β - γ)) := by
    intro i
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi_ge_one : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hrem : polyAlpha γ i ^ 2 ≤ (((i : ℝ) + 1) ^ (β - γ)) := by
      rw [hsq_eq i]
      exact Real.rpow_le_rpow_of_exponent_le hi_ge_one (by linarith)
    calc
      (n i : ℝ) * polyAlpha γ i ^ 2 ≤ (a * (((i : ℝ) + 1) ^ (β + γ)) + 1) * polyAlpha γ i ^ 2 :=
          mul_le_mul_of_nonneg_right (hn_hi i) (sq_nonneg _)
      _ = a * (((i : ℝ) + 1) ^ (β - γ)) + polyAlpha γ i ^ 2 := by
          rw [add_mul, one_mul, hsq_eq i, mul_assoc, ← Real.rpow_add hi_pos]; congr 2; ring
      _ ≤ (a + 1) * (((i : ℝ) + 1) ^ (β - γ)) := by linarith
  refine ⟨?_, ?_⟩
  · calc
      a * min (1 / (β - γ + 1)) 1 * (((t : ℝ) + 1) ^ (β - γ + 1))
        = a * (min (1 / (β - γ + 1)) 1 * (((t : ℝ) + 1) ^ (β - γ + 1))) := by ring
      _ ≤ a * ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ (β - γ)) :=
          mul_le_mul_of_nonneg_left (rpow_sum_lower_bound hsub t) ha.le
      _ = ∑ i ∈ Finset.range (t + 1), a * (((i : ℝ) + 1) ^ (β - γ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm_lo i
  · calc
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2
        ≤ ∑ i ∈ Finset.range (t + 1), (a + 1) * (((i : ℝ) + 1) ^ (β - γ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm_hi i
      _ = (a + 1) * ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℝ) ^ (β - γ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (a + 1) * (max 1 (1 / (β - γ + 1)) * (((t : ℝ) + 1) ^ (β - γ + 1))) :=
          mul_le_mul_of_nonneg_left (rpow_sum_upper_bound hsub t) (by linarith)
      _ = (a + 1) * max 1 (1 / (β - γ + 1)) * (((t : ℝ) + 1) ^ (β - γ + 1)) := by ring

/-- Lower quadratic-sum constant $a \min(1 / (\beta - \gamma + 1), 1)$ in Claim 1. -/
@[expose] noncomputable def claimMatchingALo (a β γ : ℝ) : ℝ :=
  a * min (1 / (β - γ + 1)) 1

/-- Lower-bound constant $c_{\mathrm{lb}}$ in Claim 1. -/
@[expose] noncomputable def claimMatchingCLb (k : ℕ) (a β γ : ℝ) : ℝ :=
  let A_lo := claimMatchingALo a β γ
  let A_hi := (a + 1) * max 1 (1 / (β - γ + 1))
  let C₁ := (2 : ℝ) ^ γ / A_lo
  (1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * 1 * C₁))) / A_hi

/-- Claim 1 (lines 293–318): for polynomial schedules
`a * (i + 1)^(β + γ) ≤ n i ≤ a * (i + 1)^(β + γ) + 1` and `α i = (i + 1)^(-γ)` with `2 ≤ k`,
`k / 4 ≤ a`, `0 < β`, `0 < γ ≤ min 1 ((1 + β) / 2)`, and Theorem 2's schedule inequality `hsched`,
the Theorem 2 estimator sequence `linearSelfConsumingEst` achieves
`minimaxL2SqRisk = Θ((t + 1)^(-(β - γ + 1)))` and for any prior oracle stage estimators
`pHatOracle`, `oracleMinimaxL2SqRisk = Θ((t + 1)^(-(β + 1)))`. -/
theorem claim_matching_bounds {k : ℕ} (hk : 2 ≤ k) {a β γ : ℝ} (ha : 0 < a) (hβ₀ : 0 < β)
    (hγ₀ : 0 < γ) (hγ_match : γ ≤ min 1 ((1 + β) / 2))
    (ha_thresh : (k : ℝ) / 4 ≤ a) (n : ℕ → ℕ)
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1)
    (t : ℕ)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * polyAlpha γ i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * polyAlpha γ j ^ 2)
    (pHatOracle : ∀ i : Fin t, OracleStageEstimator n k i.1) :
    let pHat : ∀ i : Fin t, StageEstimator n k i.1 :=
      fun i ↦ @linearSelfConsumingEst n (polyAlpha γ) k ⟨by omega⟩ i.1
    0 < claimMatchingCLb k a β γ ∧
      claimMatchingCLb k a β γ * (((t : ℝ) + 1) ^ (-(β - γ + 1))) ≤
        minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat ∧
      minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat ≤
        ((1 - 1 / (k : ℝ)) / claimMatchingALo a β γ) * (((t : ℝ) + 1) ^ (-(β - γ + 1))) ∧
      ((1 / 512 : ℝ) / (a + 1)) * (((t : ℝ) + 1) ^ (-(β + 1))) ≤
        oracleMinimaxL2SqRisk n (polyAlpha γ) t
          (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ∧
      oracleMinimaxL2SqRisk n (polyAlpha γ) t
          (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ≤
        (2 * (β + 1) / a) * (((t : ℝ) + 1) ^ (-(β + 1))) := by
  intro pHat
  let A_lo := claimMatchingALo a β γ
  let A_hi := (a + 1) * max 1 (1 / (β - γ + 1))
  let C₁ := (2 : ℝ) ^ γ / A_lo
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hγ_le_half : γ ≤ (1 + β) / 2 := hγ_match.trans (min_le_right _ _)
  have hsub_pos : 0 < β - γ + 1 := by linarith
  have hγ_le_sub : γ ≤ β - γ + 1 := by linarith
  have hA_lo_pos : 0 < A_lo := by
    dsimp only [A_lo, claimMatchingALo]
    exact mul_pos ha (lt_min (div_pos zero_lt_one hsub_pos) zero_lt_one)
  have hA_hi_pos : 0 < A_hi := by
    dsimp only [A_hi]
    exact mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hC₁_pos : 0 < C₁ := div_pos (Real.rpow_pos_of_pos zero_lt_two γ) hA_lo_pos
  have hc_lb_pos : 0 < claimMatchingCLb k a β γ := by
    dsimp only [claimMatchingCLb, claimMatchingALo]; positivity
  have hn0 : 0 < n 0 := by
    have hn0_real : (0 : ℝ) < (n 0 : ℝ) := lt_of_lt_of_le ha (by simpa using hn_lo 0)
    exact Nat.cast_pos.mp hn0_real
  have hquad := poly_quad_sum_bounds ha hβ₀ hγ₀ (by linarith) n hn_lo hn_hi t
  have hlin := poly_linear_sum_bounds ha hβ₀ hγ₀ n hn_lo hn_hi t
  have hthresh : (k : ℝ) / 4 ≤
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 := by
    have hn0_lo : a ≤ (n 0 : ℝ) := by simpa using hn_lo 0
    have h0_mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
    calc
      (k : ℝ) / 4 ≤ a := ha_thresh
      _ ≤ (n 0 : ℝ) * polyAlpha γ 0 ^ 2 := by simp [hn0_lo]
      _ ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h0_mem
  have hthresh_oracle : (k : ℝ) / 4 ≤
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i := by
    have hn0_lo : a ≤ (n 0 : ℝ) := by simpa using hn_lo 0
    have h0_mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
    calc
      (k : ℝ) / 4 ≤ a := ha_thresh
      _ ≤ (n 0 : ℝ) * polyAlpha γ 0 := by simp [hn0_lo]
      _ ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i :=
          Finset.single_le_sum
            (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (polyAlpha_pos γ i).le) h0_mem
  have hopt_one : ∀ r : Fin t,
      worstCaseL2SqRisk n (polyAlpha γ) r.1
        (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
      1 / (∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * polyAlpha γ j ^ 2) := by
    intro r
    have hS_nonneg : 0 ≤ ∑ j ∈ Finset.range (r.1 + 1), (n j : ℝ) * polyAlpha γ j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h_ub := worstCaseL2SqRisk_linearSelfConsumingEst_le n (polyAlpha γ) k r.1 hn0
      (polyAlpha_zero γ) (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
      (fun j hj₁ hj₂ ↦ hsched j hj₁ (hj₂.trans r.2.le))
    dsimp only [pHat]
    refine h_ub.trans (div_le_div_of_nonneg_right ?_ hS_nonneg)
    linarith [show 0 ≤ 1 / (k : ℝ) by positivity]
  have hα_lb : ∀ i, 1 ≤ i → i ≤ t →
      1 ≤ C₁ * polyAlpha γ i * ∑ j ∈ Finset.range i, (n j : ℝ) * polyAlpha γ j ^ 2 := by
    intro i hi _
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    have hi_ge_one : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hprev := (poly_quad_sum_bounds ha hβ₀ hγ₀ (by linarith) n hn_lo hn_hi (i - 1)).1
    have hcast_eq : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      have : i - 1 + 1 = i := Nat.sub_add_cancel hi
      exact_mod_cast this
    have hrange_eq : Finset.range (i - 1 + 1) = Finset.range i := by
      congr 1; exact Nat.sub_add_cancel hi
    rw [hrange_eq, hcast_eq] at hprev
    have hi_rpow_le : (((i : ℝ) + 1) ^ γ) ≤ (2 : ℝ) ^ γ * ((i : ℝ) ^ (β - γ + 1)) := by
      have h2i : (i : ℝ) + 1 ≤ 2 * (i : ℝ) := by linarith
      calc
        (((i : ℝ) + 1) ^ γ) ≤ ((2 * (i : ℝ)) ^ γ) :=
            Real.rpow_le_rpow (by positivity) h2i hγ₀.le
        _ = (2 : ℝ) ^ γ * ((i : ℝ) ^ γ) := Real.mul_rpow zero_le_two hi_pos.le
        _ ≤ (2 : ℝ) ^ γ * ((i : ℝ) ^ (β - γ + 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hi_ge_one hγ_le_sub) (by positivity)
    have hprod : (((i : ℝ) + 1) ^ γ) * polyAlpha γ i = 1 := by
      rw [polyAlpha_def, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc
      (1 : ℝ) = (((i : ℝ) + 1) ^ γ) * polyAlpha γ i := hprod.symm
      _ ≤ ((2 : ℝ) ^ γ * ((i : ℝ) ^ (β - γ + 1))) * polyAlpha γ i :=
          mul_le_mul_of_nonneg_right hi_rpow_le (polyAlpha_pos γ i).le
      _ = C₁ * polyAlpha γ i * (A_lo * ((i : ℝ) ^ (β - γ + 1))) := by
          dsimp only [C₁]; field_simp [hA_lo_pos.ne']
      _ ≤ C₁ * polyAlpha γ i * ∑ j ∈ Finset.range i, (n j : ℝ) * polyAlpha γ j ^ 2 :=
          mul_le_mul_of_nonneg_left hprev
            (mul_nonneg hC₁_pos.le (polyAlpha_pos γ i).le)
  have hlb_raw := prop_matching_lower_bound hk n (polyAlpha γ) t (polyAlpha_zero γ)
    (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat zero_le_one hC₁_pos.le hthresh hopt_one hα_lb
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hneg_rpow : (((t : ℝ) + 1) ^ (-(β - γ + 1))) = 1 / (((t : ℝ) + 1) ^ (β - γ + 1)) := by
    rw [Real.rpow_neg ht1_pos.le, one_div]
  have hneg_rpow_lin : (((t : ℝ) + 1) ^ (-(β + 1))) = 1 / (((t : ℝ) + 1) ^ (β + 1)) := by
    rw [Real.rpow_neg ht1_pos.le, one_div]
  have hS_quad_pos : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 :=
    lt_of_lt_of_le (by positivity) hthresh
  have hS_lin_pos : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i :=
    lt_of_lt_of_le (by positivity) hthresh_oracle
  have hub_main : minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat ≤
      (1 - 1 / (k : ℝ)) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) := by
    dsimp only [pHat]
    exact (minimaxL2SqRisk_le_worstCaseL2SqRisk n (polyAlpha γ) t
      (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) _
      (linearSelfConsumingEst n (polyAlpha γ) k t)).trans
      (worstCaseL2SqRisk_linearSelfConsumingEst_le n (polyAlpha γ) k t hn0 (polyAlpha_zero γ)
        (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) hsched)
  have horacle_lb := oracleMinimaxL2SqRisk_ge hk n (polyAlpha γ) t (polyAlpha_zero γ)
    (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle hthresh_oracle
  have horacle_ub := oracleMinimaxL2SqRisk_le n (polyAlpha γ) t (polyAlpha_zero γ)
    (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle hS_lin_pos
  refine ⟨hc_lb_pos, ?_, ?_, ?_, ?_⟩
  · calc
      claimMatchingCLb k a β γ * (((t : ℝ) + 1) ^ (-(β - γ + 1)))
        = (1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * 1 * C₁))) /
            (A_hi * (((t : ℝ) + 1) ^ (β - γ + 1))) := by
          dsimp only [claimMatchingCLb, A_hi, C₁, A_lo]; rw [hneg_rpow]
          field_simp [hA_hi_pos.ne', hC₁_pos.ne', hk_pos.ne', ht1_pos.ne']
      _ ≤ (1 / (512 * (1 + 16 * (k : ℝ) ^ 2 * 1 * C₁))) /
            (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hS_quad_pos hquad.2
      _ ≤ minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat :=
          hlb_raw
  · have hnum_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
      sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_ge_one)
    refine hub_main.trans ?_
    calc
      (1 - 1 / (k : ℝ)) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2)
        ≤ (1 - 1 / (k : ℝ)) / (A_lo * (((t : ℝ) + 1) ^ (β - γ + 1))) :=
          div_le_div_of_nonneg_left hnum_nonneg
            (mul_pos hA_lo_pos (Real.rpow_pos_of_pos ht1_pos _)) hquad.1
      _ = ((1 - 1 / (k : ℝ)) / A_lo) * (((t : ℝ) + 1) ^ (-(β - γ + 1))) := by
          rw [hneg_rpow]; ring
  · calc
      ((1 / 512 : ℝ) / (a + 1)) * (((t : ℝ) + 1) ^ (-(β + 1)))
        = (1 / 512 : ℝ) / ((a + 1) * (((t : ℝ) + 1) ^ (β + 1))) := by
          rw [hneg_rpow_lin]; field_simp [show (0 : ℝ) < a + 1 by linarith]
      _ ≤ (1 / 512 : ℝ) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i) :=
          div_le_div_of_nonneg_left (by positivity) hS_lin_pos hlin.2
      _ ≤ oracleMinimaxL2SqRisk n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle := horacle_lb
  · refine horacle_ub.trans ?_
    have hden_pos : 0 < (a / (β + 1)) * (((t : ℝ) + 1) ^ (β + 1)) := by positivity
    calc
      2 / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i)
        ≤ 2 / ((a / (β + 1)) * (((t : ℝ) + 1) ^ (β + 1))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hlin.1
      _ = (2 * (β + 1) / a) * (((t : ℝ) + 1) ^ (-(β + 1))) := by
          rw [hneg_rpow_lin]; field_simp [ha.ne', show (0 : ℝ) < β + 1 by linarith]

/-- Specialization of `claim_matching_bounds` discharging `hsched` via
`rounded_schedule_valid_of_beta_le_one` whenever `β ≤ 1` and `a + 1 / 4 ≤ n 0`. -/
theorem claim_matching_bounds_of_beta_le_one {k : ℕ} (hk : 2 ≤ k) {a β γ : ℝ} (ha : 0 < a)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ) (hγ_match : γ ≤ min 1 ((1 + β) / 2))
    (ha_thresh : (k : ℝ) / 4 ≤ a) (n : ℕ → ℕ) (hn₀ : a + 1 / 4 ≤ (n 0 : ℝ))
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1)
    (t : ℕ) (pHatOracle : ∀ i : Fin t, OracleStageEstimator n k i.1) :
    let pHat : ∀ i : Fin t, StageEstimator n k i.1 :=
      fun i ↦ @linearSelfConsumingEst n (polyAlpha γ) k ⟨by omega⟩ i.1
    0 < claimMatchingCLb k a β γ ∧
      claimMatchingCLb k a β γ * (((t : ℝ) + 1) ^ (-(β - γ + 1))) ≤
        minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat ∧
      minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat ≤
        ((1 - 1 / (k : ℝ)) / claimMatchingALo a β γ) * (((t : ℝ) + 1) ^ (-(β - γ + 1))) ∧
      ((1 / 512 : ℝ) / (a + 1)) * (((t : ℝ) + 1) ^ (-(β + 1))) ≤
        oracleMinimaxL2SqRisk n (polyAlpha γ) t
          (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ∧
      oracleMinimaxL2SqRisk n (polyAlpha γ) t
          (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ≤
        (2 * (β + 1) / a) * (((t : ℝ) + 1) ^ (-(β + 1))) :=
  claim_matching_bounds hk ha hβ₀ hγ₀ hγ_match ha_thresh n hn_lo hn_hi t
    (fun i _ _ ↦ rounded_schedule_valid_of_beta_le_one n (polyAlpha γ) ha.le hβ₁ hγ₀.le
      (hγ_match.trans (min_le_left _ _)) (polyAlpha_def γ) hn₀ hn_lo (fun j _ ↦ hn_hi j) i)
    pHatOracle

/-- Claim 1 (eq. (8)): the ratio
between `minimaxL2SqRisk` (for Theorem 2's `linearSelfConsumingEst`) and `oracleMinimaxL2SqRisk`
grows as $\Theta((t + 1)^\gamma)$. -/
theorem claim_matching_oracle_gap {k : ℕ} (hk : 2 ≤ k) {a β γ : ℝ} (ha : 0 < a) (hβ₀ : 0 < β)
    (hγ₀ : 0 < γ) (hγ_match : γ ≤ min 1 ((1 + β) / 2))
    (ha_thresh : (k : ℝ) / 4 ≤ a) (n : ℕ → ℕ)
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1)
    (t : ℕ)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * polyAlpha γ i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * polyAlpha γ j ^ 2)
    (pHatOracle : ∀ i : Fin t, OracleStageEstimator n k i.1) :
    let pHat : ∀ i : Fin t, StageEstimator n k i.1 :=
      fun i ↦ @linearSelfConsumingEst n (polyAlpha γ) k ⟨by omega⟩ i.1
    ((claimMatchingCLb k a β γ * a) / (2 * (β + 1))) * (((t : ℝ) + 1) ^ γ) ≤
        minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat /
          oracleMinimaxL2SqRisk n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ∧
      minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat /
          oracleMinimaxL2SqRisk n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ≤
        (512 * (a + 1) * ((1 - 1 / (k : ℝ)) / claimMatchingALo a β γ)) * (((t : ℝ) + 1) ^ γ) := by
  intro pHat
  have hclaim := claim_matching_bounds hk ha hβ₀ hγ₀ hγ_match ha_thresh n hn_lo hn_hi t hsched
    pHatOracle
  obtain ⟨hc_lb_pos, hlb_base, hub_base, hlb_or, hub_or⟩ := hclaim
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hsub_pos : 0 < β - γ + 1 := by
    have := hγ_match.trans (min_le_right _ _); linarith
  have hA_lo_pos : 0 < claimMatchingALo a β γ := by
    dsimp only [claimMatchingALo]
    exact mul_pos ha (lt_min (div_pos zero_lt_one hsub_pos) zero_lt_one)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnum_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_one hk_pos).mpr (by exact_mod_cast (show 1 ≤ k by omega)))
  have hor_pos : 0 < oracleMinimaxL2SqRisk n (polyAlpha γ) t
      (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle :=
    lt_of_lt_of_le (by positivity) hlb_or
  have hbase_nonneg : 0 ≤ minimaxL2SqRisk n (polyAlpha γ) t
      (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat :=
    (mul_nonneg hc_lb_pos.le (Real.rpow_nonneg ht1_pos.le _)).trans hlb_base
  have hexp_div : (((t : ℝ) + 1) ^ (-(β - γ + 1))) / (((t : ℝ) + 1) ^ (-(β + 1))) =
      (((t : ℝ) + 1) ^ γ) := by
    rw [← Real.rpow_sub ht1_pos]; congr 1; ring
  refine ⟨?_, ?_⟩
  · calc
      ((claimMatchingCLb k a β γ * a) / (2 * (β + 1))) * (((t : ℝ) + 1) ^ γ)
        = (claimMatchingCLb k a β γ * (((t : ℝ) + 1) ^ (-(β - γ + 1)))) /
            ((2 * (β + 1) / a) * (((t : ℝ) + 1) ^ (-(β + 1)))) := by
          rw [← hexp_div]; field_simp [ha.ne', show (0 : ℝ) < β + 1 by linarith]
      _ ≤ minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat /
            oracleMinimaxL2SqRisk n (polyAlpha γ) t
              (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle :=
          div_le_div₀ hbase_nonneg hlb_base hor_pos hub_or
  · calc
      minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat /
          oracleMinimaxL2SqRisk n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle
        ≤ (((1 - 1 / (k : ℝ)) / claimMatchingALo a β γ) * (((t : ℝ) + 1) ^ (-(β - γ + 1)))) /
            (((1 / 512 : ℝ) / (a + 1)) * (((t : ℝ) + 1) ^ (-(β + 1)))) :=
          div_le_div₀ (mul_nonneg (div_nonneg hnum_nonneg hA_lo_pos.le)
            (Real.rpow_nonneg ht1_pos.le _)) hub_base (by positivity) hlb_or
      _ = (512 * (a + 1) * ((1 - 1 / (k : ℝ)) / claimMatchingALo a β γ)) *
            (((t : ℝ) + 1) ^ γ) := by
          rw [← hexp_div]; field_simp [show (0 : ℝ) < a + 1 by linarith]

/-- Specialization of `claim_matching_oracle_gap` discharging `hsched` via
`rounded_schedule_valid_of_beta_le_one` whenever `β ≤ 1` and `a + 1 / 4 ≤ n 0`. -/
theorem claim_matching_oracle_gap_of_beta_le_one {k : ℕ} (hk : 2 ≤ k) {a β γ : ℝ} (ha : 0 < a)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ) (hγ_match : γ ≤ min 1 ((1 + β) / 2))
    (ha_thresh : (k : ℝ) / 4 ≤ a) (n : ℕ → ℕ) (hn₀ : a + 1 / 4 ≤ (n 0 : ℝ))
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1)
    (t : ℕ) (pHatOracle : ∀ i : Fin t, OracleStageEstimator n k i.1) :
    let pHat : ∀ i : Fin t, StageEstimator n k i.1 :=
      fun i ↦ @linearSelfConsumingEst n (polyAlpha γ) k ⟨by omega⟩ i.1
    ((claimMatchingCLb k a β γ * a) / (2 * (β + 1))) * (((t : ℝ) + 1) ^ γ) ≤
        minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat /
          oracleMinimaxL2SqRisk n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ∧
      minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat /
          oracleMinimaxL2SqRisk n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHatOracle ≤
        (512 * (a + 1) * ((1 - 1 / (k : ℝ)) / claimMatchingALo a β γ)) * (((t : ℝ) + 1) ^ γ) :=
  claim_matching_oracle_gap hk ha hβ₀ hγ₀ hγ_match ha_thresh n hn_lo hn_hi t
    (fun i _ _ ↦ rounded_schedule_valid_of_beta_le_one n (polyAlpha γ) ha.le hβ₁ hγ₀.le
      (hγ_match.trans (min_le_left _ _)) (polyAlpha_def γ) hn₀ hn_lo (fun j _ ↦ hn_hi j) i)
    pHatOracle

/-- Claim 2 (lines 328–346) and Figure 2:
when `(1 + β) / 2 < γ < 1` and stage `0..t-1` estimators `pHat` achieve worst-case $\ell_2^2$ risk
at most $M / (i + 1)^{(\beta + 1)/2}$, the minimax $\ell_2^2$ risk at stage `t` is bounded below by
$m / (t + 1)^{(\beta + 1)/2}$ for an explicit constant $m > 0$ independent of `t`, while under
Theorem 2's schedule condition `hsched` the Theorem 2 estimator sequence `linearSelfConsumingEst`
retains the upper bound `((1 - 1 / k) / A_lo) * (t + 1)^(-(β - γ + 1))` with
`β - γ + 1 < (β + 1) / 2`. -/
theorem claim_non_matching_bounds {k : ℕ} (hk : 2 ≤ k) {a β γ M : ℝ} (ha : 0 < a) (hβ₀ : 0 < β)
    (hγ_gt : (1 + β) / 2 < γ) (hγ_lt : γ < 1) (ha_thresh : (k : ℝ) / 4 ≤ a)
    (hM_pos : 0 < M) (n : ℕ → ℕ)
    (hn_lo : ∀ i : ℕ, a * (((i : ℝ) + 1) ^ (β + γ)) ≤ (n i : ℝ))
    (hn_hi : ∀ i : ℕ, (n i : ℝ) ≤ a * (((i : ℝ) + 1) ^ (β + γ)) + 1)
    (t : ℕ) (pHat : ∀ i : Fin t, StageEstimator n k i.1)
    (hest : ∀ r : Fin t,
      worstCaseL2SqRisk n (polyAlpha γ) r.1
        (fun j _ _ ↦ polyAlpha_mem_Icc (by linarith) j)
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
      M / (((r.1 : ℝ) + 1) ^ ((β + 1) / 2)))
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * polyAlpha γ i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * polyAlpha γ j ^ 2) :
    let A_lo := a * min (1 / (β - γ + 1)) 1
    let A_hi := (a + 1) * max 1 (1 / (β - γ + 1))
    let B_err := 16 * (k : ℝ) ^ 2 * (a + 1) * (2 : ℝ) ^ β * M * (2 / (β + 1))
    let m := 1 / (512 * (A_hi + B_err))
    0 < m ∧
      β - γ + 1 < (β + 1) / 2 ∧
      m / (((t : ℝ) + 1) ^ ((β + 1) / 2)) ≤
        minimaxL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc (by linarith) i) pHat ∧
      worstCaseL2SqRisk n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc (by linarith) i)
          (fun i ↦ @linearSelfConsumingEst n (polyAlpha γ) k ⟨by omega⟩ i.1)
          (@linearSelfConsumingEst n (polyAlpha γ) k ⟨by omega⟩ t) ≤
        ((1 - 1 / (k : ℝ)) / A_lo) * (((t : ℝ) + 1) ^ (-(β - γ + 1))) := by
  intro A_lo A_hi B_err m
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hγ₀ : 0 < γ := by linarith
  have hsub_pos : 0 < β - γ + 1 := by linarith
  have hexp_lt : β - γ + 1 < (β + 1) / 2 := by linarith
  have hA_lo_pos : 0 < A_lo := by
    dsimp only [A_lo]
    exact mul_pos ha (lt_min (div_pos zero_lt_one hsub_pos) zero_lt_one)
  have hA_hi_pos : 0 < A_hi := by
    dsimp only [A_hi]
    exact mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hB_err_pos : 0 < B_err := by dsimp only [B_err]; positivity
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have ht1_ge_one : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hquad_bounds := poly_quad_sum_bounds ha hβ₀ hγ₀ (by linarith) n hn_lo hn_hi t
  have hquad_le :
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 ≤
        A_hi * (((t : ℝ) + 1) ^ ((β + 1) / 2)) := by
    calc
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2
        ≤ A_hi * (((t : ℝ) + 1) ^ (β - γ + 1)) := hquad_bounds.2
      _ ≤ A_hi * (((t : ℝ) + 1) ^ ((β + 1) / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht1_ge_one hexp_lt.le) hA_hi_pos.le
  have hcumul_le :
      cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
        (1 / (4 * (k : ℝ))) ≤ B_err * (((t : ℝ) + 1) ^ ((β + 1) / 2)) := by
    have hfin_eq :
        ∑ r : Fin t,
          (n (r.1 + 1) : ℝ) * polyAlpha γ (r.1 + 1) *
            worstCaseL2SqRisk n (polyAlpha γ) r.1
              (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
              (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
        ((a + 1) * (2 : ℝ) ^ β * M) *
          ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (((β + 1) / 2) - 1) := by
      have hbij :
          ∑ r : Fin t,
            (n (r.1 + 1) : ℝ) * polyAlpha γ (r.1 + 1) *
              worstCaseL2SqRisk n (polyAlpha γ) r.1
                (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
                (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) ≤
          ∑ i ∈ Finset.Icc 1 t,
            ((a + 1) * (2 : ℝ) ^ β * M) * ((i : ℝ) ^ (((β + 1) / 2) - 1)) := by
        have hreindex :
            ∑ r : Fin t,
              (n (r.1 + 1) : ℝ) * polyAlpha γ (r.1 + 1) *
                worstCaseL2SqRisk n (polyAlpha γ) r.1
                  (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
                  (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) =
            ∑ i ∈ Finset.Icc 1 t,
              if hb : 1 ≤ i ∧ i ≤ t then
                let fin_r : Fin t := ⟨i - 1, by omega⟩
                (n (fin_r.1 + 1) : ℝ) * polyAlpha γ (fin_r.1 + 1) *
                  worstCaseL2SqRisk n (polyAlpha γ) fin_r.1
                    (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
                    (fun j ↦ pHat (Fin.castLE fin_r.2.le j)) (pHat fin_r)
              else 0 := by
          refine Finset.sum_bij (fun (r : Fin t) _ ↦ r.1 + 1) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos r.1, r.2⟩
          · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
          · intro b hb; have hb' := Finset.mem_Icc.mp hb
            exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hb'.1⟩
          · intro r _
            rw [dite_eq_left ⟨Nat.succ_pos r.1, r.2⟩]
            rfl
        rw [hreindex]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [dite_eq_left hi']
        dsimp only
        let fin_r : Fin t := ⟨i - 1, by omega⟩
        let r : ℕ := fin_r.1
        have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hw_le : (n (r + 1) : ℝ) * polyAlpha γ (r + 1) ≤
            (a + 1) * (2 : ℝ) ^ β * (((r : ℝ) + 1) ^ β) := by
          have h1 : (n (r + 1) : ℝ) * polyAlpha γ (r + 1) ≤
              (a + 1) * ((((r + 1 : ℕ) : ℝ) + 1) ^ β) := by
            have hhi := hn_hi (r + 1)
            have hge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
            have hrem : polyAlpha γ (r + 1) ≤ (((r + 1 : ℕ) : ℝ) + 1) ^ β := by
              rw [polyAlpha_def]
              exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
            calc
              (n (r + 1) : ℝ) * polyAlpha γ (r + 1)
                ≤ (a * (((r + 1 : ℕ) : ℝ) + 1) ^ (β + γ) + 1) * polyAlpha γ (r + 1) :=
                  mul_le_mul_of_nonneg_right hhi (polyAlpha_pos γ (r + 1)).le
              _ = a * (((r + 1 : ℕ) : ℝ) + 1) ^ β + polyAlpha γ (r + 1) := by
                  rw [add_mul, one_mul, polyAlpha_def, mul_assoc,
                    ← Real.rpow_add (by positivity), add_neg_cancel_right]
              _ ≤ (a + 1) * (((r + 1 : ℕ) : ℝ) + 1) ^ β := by linarith
          have h2 : (((r + 1 : ℕ) : ℝ) + 1) ^ β ≤ (2 : ℝ) ^ β * (((r : ℝ) + 1) ^ β) := by
            have hle2 : (((r + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((r : ℝ) + 1) := by push_cast; linarith
            calc
              (((r + 1 : ℕ) : ℝ) + 1) ^ β ≤ (2 * ((r : ℝ) + 1)) ^ β :=
                  Real.rpow_le_rpow (by positivity) hle2 hβ₀.le
              _ = (2 : ℝ) ^ β * (((r : ℝ) + 1) ^ β) := Real.mul_rpow zero_le_two hr_pos.le
          calc
            (n (r + 1) : ℝ) * polyAlpha γ (r + 1)
              ≤ (a + 1) * (((r + 1 : ℕ) : ℝ) + 1) ^ β := h1
            _ ≤ (a + 1) * ((2 : ℝ) ^ β * (((r : ℝ) + 1) ^ β)) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = (a + 1) * (2 : ℝ) ^ β * (((r : ℝ) + 1) ^ β) := by ring
        have hi_eq : (i : ℝ) = (r : ℝ) + 1 := by
          dsimp only [r, fin_r]
          exact_mod_cast (Nat.sub_add_cancel hi'.1).symm
        rw [hi_eq]
        change (n (r + 1) : ℝ) * polyAlpha γ (r + 1) *
            worstCaseL2SqRisk n (polyAlpha γ) fin_r.1
              (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
              (fun j ↦ pHat (Fin.castLE fin_r.2.le j)) (pHat fin_r) ≤ _
        calc
          (n (r + 1) : ℝ) * polyAlpha γ (r + 1) *
              worstCaseL2SqRisk n (polyAlpha γ) fin_r.1
                (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
                (fun j ↦ pHat (Fin.castLE fin_r.2.le j)) (pHat fin_r)
            ≤ ((a + 1) * (2 : ℝ) ^ β * (((r : ℝ) + 1) ^ β)) *
                (M / (((r : ℝ) + 1) ^ ((β + 1) / 2))) :=
              mul_le_mul hw_le (hest fin_r)
                (worstCaseL2SqRisk_nonneg n (polyAlpha γ) fin_r.1 _ _ _) (by positivity)
          _ = ((a + 1) * (2 : ℝ) ^ β * M) *
                ((((r : ℝ) + 1) ^ β) / (((r : ℝ) + 1) ^ ((β + 1) / 2))) := by ring
          _ = ((a + 1) * (2 : ℝ) ^ β * M) * (((r : ℝ) + 1) ^ (((β + 1) / 2) - 1)) := by
              rw [← Real.rpow_sub hr_pos]
              congr 2; ring
      exact hbij.trans_eq (Finset.mul_sum _ _ _).symm
    have hrpow_sum := rpow_sub_one_Icc_sum_upper_bound (p := (β + 1) / 2) (by positivity) t
    calc
      cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
          (1 / (4 * (k : ℝ)))
        ≤ 16 * (k : ℝ) ^ 2 *
            ∑ r : Fin t,
              (n (r.1 + 1) : ℝ) * polyAlpha γ (r.1 + 1) *
                worstCaseL2SqRisk n (polyAlpha γ) r.1
                  (fun j _ _ ↦ polyAlpha_mem_Icc hγ₀.le j)
                  (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) :=
          cumulErrorTerm_one_div_four_mul_le n (polyAlpha γ) t
            (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
      _ ≤ 16 * (k : ℝ) ^ 2 *
            (((a + 1) * (2 : ℝ) ^ β * M) *
              ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (((β + 1) / 2) - 1)) :=
          mul_le_mul_of_nonneg_left hfin_eq (by positivity)
      _ ≤ 16 * (k : ℝ) ^ 2 *
            (((a + 1) * (2 : ℝ) ^ β * M) *
              ((((t : ℝ) + 1) ^ ((β + 1) / 2)) / ((β + 1) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow_sum (by positivity)) (by positivity)
      _ = B_err * (((t : ℝ) + 1) ^ ((β + 1) / 2)) := by
          dsimp only [B_err]; field_simp [show (0 : ℝ) < β + 1 by linarith]
  have hthresh : (k : ℝ) / 4 ≤
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) +
        cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
          (1 / (4 * (k : ℝ))) := by
    have hn0 : a ≤ (n 0 : ℝ) := by simpa using hn_lo 0
    have h0_mem : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
    have hH_nonneg := cumulErrorTerm_nonneg n (polyAlpha γ) t
      (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat (1 / (4 * (k : ℝ)))
    calc
      (k : ℝ) / 4 ≤ a := ha_thresh
      _ ≤ (n 0 : ℝ) * polyAlpha γ 0 ^ 2 := by simp [hn0]
      _ ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h0_mem
      _ ≤ _ := le_add_of_nonneg_right hH_nonneg
  have hlb := minimaxL2SqRisk_ge hk n (polyAlpha γ) t (polyAlpha_zero γ)
    (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat hthresh
  have hdenom_pos : 0 <
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) +
        cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
          (1 / (4 * (k : ℝ))) := lt_of_lt_of_le (by positivity) hthresh
  have hcmp : m / (((t : ℝ) + 1) ^ ((β + 1) / 2)) ≤
      (1 / 512 : ℝ) /
        ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) +
          cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
            (1 / (4 * (k : ℝ)))) := by
    dsimp only [m]
    rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) (Real.rpow_pos_of_pos ht1_pos _))
      hdenom_pos]
    have hsum_denom :
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) +
          cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
            (1 / (4 * (k : ℝ))) ≤
          (A_hi + B_err) * (((t : ℝ) + 1) ^ ((β + 1) / 2)) := by linarith
    calc
      1 *
          ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2) +
            cumulErrorTerm n (polyAlpha γ) t (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) pHat
              (1 / (4 * (k : ℝ))))
        ≤ 1 * ((A_hi + B_err) * (((t : ℝ) + 1) ^ ((β + 1) / 2))) := by linarith
      _ = 1 / 512 * (512 * (A_hi + B_err) * (((t : ℝ) + 1) ^ ((β + 1) / 2))) := by ring
  have hn0 : 0 < n 0 := Nat.cast_pos.mp (lt_of_lt_of_le ha (by simpa using hn_lo 0))
  have hub := worstCaseL2SqRisk_linearSelfConsumingEst_le n (polyAlpha γ) k t hn0
    (polyAlpha_zero γ) (fun i _ _ ↦ polyAlpha_mem_Icc hγ₀.le i) hsched
  have hnum_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_ge_one)
  have hneg_rpow : (((t : ℝ) + 1) ^ (-(β - γ + 1))) = 1 / (((t : ℝ) + 1) ^ (β - γ + 1)) := by
    rw [Real.rpow_neg ht1_pos.le, one_div]
  refine ⟨hm_pos, hexp_lt, hcmp.trans hlb, hub.trans ?_⟩
  calc
    (1 - 1 / (k : ℝ)) / (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * polyAlpha γ i ^ 2)
      ≤ (1 - 1 / (k : ℝ)) / (A_lo * (((t : ℝ) + 1) ^ (β - γ + 1))) :=
        div_le_div_of_nonneg_left hnum_nonneg
          (mul_pos hA_lo_pos (Real.rpow_pos_of_pos ht1_pos _)) hquad_bounds.1
    _ = ((1 - 1 / (k : ℝ)) / A_lo) * (((t : ℝ) + 1) ^ (-(β - γ + 1))) := by
        rw [hneg_rpow]; ring

/-! ### 5. Table 1 Boundary Regimes -/

/-- Table 1, fast real-arrival regime (`∑_{i < t} n_i α_i = o(n_t α_t)`):
when `∑_{i < t} n_i α_i ≤ C * (n_t α_t)` (`0 ≤ C`), `0 < n_t α_t`, and the Theorem 1 threshold
`k / 4 ≤ ∑_{i ≤ t} n_i α_i^2 + h_t(1/(4k))` holds (in particular whenever `k / 4 ≤ n_t α_t^2`),
the minimax $\ell_2^2$ risk is at least `(1 / 512) / ((C + 1) * (n_t α_t) + h_t(1/(4k)))`, and
whenever `h_t(1/(4k)) ≤ C' * (n_t α_t)` it is at least `(1 / (512 * (C + 1 + C'))) / (n_t α_t)`. -/
theorem table1_fast_real_arrival_lower_bound {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {C : ℝ} (hC : 0 ≤ C)
    (hnt_pos : 0 < (n t : ℝ) * α t)
    (hfast : ∑ i ∈ Finset.range t, (n i : ℝ) * α i ≤ C * ((n t : ℝ) * α t))
    (hthresh : (k : ℝ) / 4 ≤
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) :
    (1 / 512 : ℝ) /
        ((C + 1) * ((n t : ℝ) * α t) +
          cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) ≤
      minimaxL2SqRisk n α t hα pHat ∧
    ∀ {C' : ℝ}, 0 ≤ C' →
      cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ≤ C' * ((n t : ℝ) * α t) →
      (1 / (512 * (C + 1 + C'))) / ((n t : ℝ) * α t) ≤ minimaxL2SqRisk n α t hα pHat := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hα_all : ∀ i ≤ t, α i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hit
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [hα₀]
    · exact hα i hi_pos hit
  have hS₂_le :
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 ≤ (C + 1) * ((n t : ℝ) * α t) := by
    have h1 := sum_sq_le_sum_of_mem_Icc n α t hα_all
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
    rw [Finset.sum_range_succ]
    linarith
  have hH_nonneg := cumulErrorTerm_nonneg n α t hα pHat (1 / (4 * (k : ℝ)))
  have hdenom_pos : 0 <
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) := lt_of_lt_of_le (by positivity) hthresh
  have hlb := minimaxL2SqRisk_ge hk n α t hα₀ hα pHat hthresh
  have hmain :
      (1 / 512 : ℝ) /
          ((C + 1) * ((n t : ℝ) * α t) +
            cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) ≤
        minimaxL2SqRisk n α t hα pHat := by
    have hcmp :
        (1 / 512 : ℝ) /
            ((C + 1) * ((n t : ℝ) * α t) +
              cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) ≤
          (1 / 512 : ℝ) /
            ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
              cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) :=
      div_le_div_of_nonneg_left (by positivity) hdenom_pos (by linarith)
    exact hcmp.trans hlb
  refine ⟨hmain, fun {C'} hC' hH_le ↦ ?_⟩
  have hcmp2 :
      (1 / (512 * (C + 1 + C'))) / ((n t : ℝ) * α t) ≤
        (1 / 512 : ℝ) /
          ((C + 1) * ((n t : ℝ) * α t) +
            cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))) := by
    rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) hnt_pos) (by positivity)]
    have hsum : (C + 1) * ((n t : ℝ) * α t) +
        cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ≤
        (C + 1 + C') * ((n t : ℝ) * α t) := by linarith
    calc
      1 *
          ((C + 1) * ((n t : ℝ) * α t) +
            cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))))
        ≤ 1 * ((C + 1 + C') * ((n t : ℝ) * α t)) := by linarith
      _ = 1 / 512 * (512 * (C + 1 + C') * ((n t : ℝ) * α t)) := by ring
  exact hcmp2.trans hmain

/-- Table 1, bounded cumulative real-sample regime (`∑_{i ≤ t} n_i α_i =
O(1)`): when `2 ≤ k`, `α 0 = 1`, `α i ∈ [0, 1]`, and `∑_{i ≤ t} n_i α_i ≤ B`, the minimax
$\ell_2^2$ risk is bounded both below and above by positive constants independent of `t`:
`min ((1 / 512) / (2 * B)) (1 / (128 * k)) ≤ minimaxL2SqRisk ≤ 1 - 1 / k`. -/
theorem table1_bounded_cumul_samples_bounds {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα₀ : α 0 = 1) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) {B : ℝ}
    (hsum_le : ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ≤ B) :
    min ((1 / 512 : ℝ) / (2 * B)) (1 / (128 * (k : ℝ))) ≤
        minimaxL2SqRisk n α t hα pHat ∧
      minimaxL2SqRisk n α t hα pHat ≤ 1 - 1 / (k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hα_all : ∀ i ≤ t, α i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hit
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [hα₀]
    · exact hα i hi_pos hit
  let D := (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
    cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ)))
  have hD_le : D ≤ 2 * B := by
    have h1 := sum_sq_le_sum_of_mem_Icc n α t hα_all
    have h2 := cumulErrorTerm_le_sum_linear n α t (by simp [hα₀]) hα pHat (1 / (4 * (k : ℝ)))
    dsimp only [D]
    linarith
  refine ⟨?_, minimaxL2SqRisk_le_one_sub_inv n α t hα pHat⟩
  rcases le_total ((k : ℝ) / 4) D with hge | hle
  · have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hge
    have hlb := minimaxL2SqRisk_ge hk n α t hα₀ hα pHat hge
    have hcmp : (1 / 512 : ℝ) / (2 * B) ≤ (1 / 512 : ℝ) / D :=
      div_le_div_of_nonneg_left (by positivity) hD_pos hD_le
    exact (min_le_left _ _).trans (hcmp.trans hlb)
  · exact (min_le_right _ _).trans
      (minimaxL2SqRisk_ge_of_le_quarter hk n α t hα₀ hα pHat hle)

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete intended-domain joint non-vacuity witness on `k = 2`, `t = 2`, `n i = 2`,
`α i = 1 / (i + 1)` (`α 0 = 1, α 1 = 1/2, α 2 = 1/3`), and non-uniform target simplex point
`p = (3/4, 1/4)`: all schedule hypotheses, stagewise validity `n_i α_i ≤ ∑_{j ≤ i} n_j α_j^2`,
and the Theorem 1 threshold hold jointly, yielding `0 < minimaxL2SqRisk` for every sequence of
stage estimators `pHat`. -/
theorem joint_non_vacuity_witness :
    let k : ℕ := 2
    let t : ℕ := 2
    let n : ℕ → ℕ := fun _ ↦ 2
    let α : ℕ → ℝ := fun i ↦ 1 / ((i + 1 : ℕ) : ℝ)
    ∃ (p : Convexity.StdSimplex ℝ≥0 (Fin k))
      (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1),
      2 ≤ k ∧
      α 0 = 1 ∧
      (p.weights 0 : ℝ) ≠ (p.weights 1 : ℝ) ∧
      (∀ i ≤ t, (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) ∧
      ∀ pHat : ∀ i : Fin t, StageEstimator n k i.1,
        (k : ℝ) / 4 ≤
          (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
            cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ∧
        0 < minimaxL2SqRisk n α t hα pHat := by
  intro k t n α
  let p : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm ![3 / 4, 1 / 4]
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm,
          Fin.sum_univ_two]
        norm_num }
  have hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i _ _
    refine ⟨by dsimp only [α]; positivity, ?_⟩
    dsimp only [α]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left 1 i
  have hvalid : ∀ i ≤ t, (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2 := by
    intro i hit
    interval_cases i
    · norm_num [n, α]
    · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      norm_num [n, α]
    · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      norm_num [n, α]
  refine ⟨p, hα, le_rfl, by norm_num [α], ?_, hvalid, fun pHat ↦ ?_⟩
  · dsimp only [p]
    rw [Finsupp.coe_equivFunOnFinite_symm]
    norm_num
  · have hsum_val : ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 = 49 / 18 := by
      simp only [t, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      norm_num [n, α]
    have hH_nonneg := cumulErrorTerm_nonneg n α t hα pHat (1 / (4 * (k : ℝ)))
    have hthresh : (k : ℝ) / 4 ≤
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) +
          cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) := by
      rw [hsum_val]; dsimp only [k]; linarith
    have hlb := minimaxL2SqRisk_ge (k := k) le_rfl n α t (by norm_num [α]) hα pHat hthresh
    refine ⟨hthresh, lt_of_lt_of_le (by positivity) hlb⟩

end Papers.arxiv_2501_19273
