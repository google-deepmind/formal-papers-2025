module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.NullDivergence
public import Papers.arxiv_2507_15471.RecoveryRates

/-!
# Refutations of Theorem `\label{est.TW.thm}` and Corollary `\label{cor.est.TW}`

Standard-Lean-axiom refutations of the asymptotic Tracy–Widom null limit claims for estimated
communities (`\label{est.TW.thm}`, `main.tex:348-356`, and `\label{cor.est.TW}`,
`main.tex:364-371`). Both construct explicit balanced assortative SBMs with growing community
counts (`K_log n = O(log n)` and `K_pow n = O(n^(1/4 - τ))`) satisfying all standing hypotheses
(including existence of a genuine graph-only common-neighbor consistent community estimator), where
the empirical diagonal densities concentrate away from `0` and `1` with probability tending to `1`,
yet `estNullBlockStat` diverges to `-∞` in probability and fails to converge in distribution to any
probability law.

## Main results

* `Papers.arxiv_2507_15471.refutes_est_TW_thm`: refutation of Theorem `\label{est.TW.thm}`.
* `Papers.arxiv_2507_15471.refutes_cor_est_TW`: refutation of Corollary `\label{cor.est.TW}`.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Theorem `\label{est.TW.thm}` (lines 348–356) and Corollary `\label{cor.est.TW}` (lines 364–371).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

private lemma equiAssortative_commonNeighbor_isConsistent
    (K : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K n)
    (hK_rate : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))
      atTop (𝓝 0)) :
    let g : ∀ n, Fin (n + 1) → Fin (K n) := fun n ↦ modBlockPartition n (K n) (hK1 n)
    let G : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ := fun n ↦ equiAssortativeMatrix (K n)
    have hG : ∀ n, IsBlockProbMatrix (G n) :=
      fun n ↦ equiAssortativeMatrix_isBlockProbMatrix (K n)
    IsConsistentCommunityEstimator (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g
      (fun n A ↦ commonNeighborEstimator n (K n) (hK1 n) A) := by
  intro g G hG
  have hbase := commonNeighborEstimator_isConsistent K hK1
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hK_rate
  have hG' : ∀ n, IsBlockProbMatrix
      (Matrix.of fun r s : Fin (K n) ↦ if r = s then (1 / 2 : ℝ) else 1 / 4) := fun n ↦
    (isBlockProbMatrix_iff _).mpr ⟨by ext r s; simp [eq_comm], fun r s ↦ by
      simp only [Matrix.of_apply]; split_ifs <;> norm_num⟩
  have hP : ∀ n, sbmMeasure (g n) (G n) (hG n) =
      sbmMeasure (modBlockPartition n (K n) (hK1 n))
        (Matrix.of fun r s : Fin (K n) ↦ if r = s then (1 / 2 : ℝ) else 1 / 4) (hG' n) := by
    intro n
    rw [sbmMeasure_def, sbmMeasure_def]
    congr 1
    ext e
    induction e using Sym2.ind with | _ i j =>
    simp only [sbmEdgeProb_mk, G, g, equiAssortativeMatrix_apply, Matrix.of_apply]
  rw [isConsistentCommunityEstimator_iff] at hbase ⊢
  refine hbase.congr fun n ↦ ?_
  rw [hP n]

private lemma real_log_add_two_le_two_sqrt (n : ℕ) :
    Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have hsq : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hpos.le
  have hs_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr hpos
  calc Real.log ((n : ℝ) + 2)
      = Real.log (Real.sqrt ((n : ℝ) + 2) ^ 2) := by rw [hsq]
    _ = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
        rw [Real.log_pow]
        norm_num
    _ ≤ 2 * (Real.sqrt ((n : ℝ) + 2) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) (by norm_num)
    _ ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by linarith

private lemma tendsto_sqrt_atTop_real : Tendsto Real.sqrt atTop atTop := by
  rw [show Real.sqrt = fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) by ext x; exact Real.sqrt_eq_rpow x]
  exact tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)

/-- Refutation of Theorem `\label{est.TW.thm}` (`main.tex:348-356`): for `K n = O(log n)`, there
exists a balanced assortative SBM `(g, G)` with `G k k' ∈ (0, 1)` admitting a consistent estimator,
such that for every consistent community estimator `gHat`, the empirical density condition
`((n + 1) / K n)^(-2/3) ≤ p̂_{kk}` holds uniformly with probability tending to `1`, yet
`estNullBlockStat` diverges to `-∞` in probability and fails to converge in distribution to any
probability measure. -/
theorem refutes_est_TW_thm :
    ∃ (K : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K n) (g : ∀ n, Fin (n + 1) → Fin (K n))
      (G : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ) (hG : ∀ n, IsBlockProbMatrix (G n)),
      (∀ n, K n ≤ n + 1) ∧ (∀ n, 15 ≤ n → 2 ≤ K n) ∧ Tendsto K atTop atTop ∧
        (∃ C > 0, ∀ n, (K n : ℝ) ≤ C * Real.log ((n : ℝ) + 2)) ∧
        (∀ n, IsAssortative (G n)) ∧ (∀ n k k', G n k k' ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ n, IsBalancedPartition (1 / 2) 2 (g n)) ∧
        (∃ gHat, IsConsistentCommunityEstimator
          (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g gHat) ∧
        ∀ (gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin (K n)),
          IsConsistentCommunityEstimator
            (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g gHat →
          let P : ∀ n, Measure (SimpleGraph (Fin (n + 1))) :=
            fun n ↦ sbmMeasure (g n) (G n) (hG n)
          let T_est : ∀ n, SimpleGraph (Fin (n + 1)) → ℝ := fun n A ↦
            let _ := Classical.decRel A.Adj
            estNullBlockStat n (K n) A (gHat n A) ⟨0, hK1 n⟩
          (∀ t : ℝ, Tendsto (fun n ↦ (P n).real {A | T_est n A ≤ t}) atTop (𝓝 1)) ∧
            Tendsto (fun n ↦ (P n).real
              {A | let _ := Classical.decRel A.Adj
                ∀ k : Fin (K n), ((n + 1 : ℝ) / (K n : ℝ)) ^ (-(2 : ℝ) / 3) ≤
                  estBlockProbMatrix A (gHat n A) k k}) atTop (𝓝 1) ∧
            (∀ {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
              (Z : Ω' → ℝ), ¬ TendstoInDistribution T_est atTop Z P ν) := by
  let K_log : ℕ → ℕ := fun n ↦ if n < 15 then 1 else Nat.log 2 (n + 4)
  have hK1 : ∀ n, 1 ≤ K_log n := by
    intro n
    dsimp only [K_log]
    split_ifs with h
    · exact le_rfl
    · exact le_trans (by decide) (Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ n + 4))
  have hK2 : ∀ n, 15 ≤ n → 2 ≤ K_log n := by
    intro n hn
    dsimp only [K_log]
    rw [ite_eq_right (by omega)]
    exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 2 ≤ n + 4)
  have hKn : ∀ n, K_log n ≤ n + 1 := by
    intro n
    dsimp only [K_log]
    split_ifs with h
    · omega
    · have hpow : ∀ m : ℕ, 3 ≤ m → m + 4 < 2 ^ (m + 2) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          rw [pow_succ]
          omega
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (hpow n (by omega)))
  have hK_top : Tendsto K_log atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 15 (2 ^ b), fun n hn ↦ ?_⟩
    have hn15 : ¬ n < 15 := by omega
    dsimp only [K_log]
    rw [ite_eq_right hn15]
    exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ b ≤ n + 4)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 / Real.log 2
  have hC_pos : 0 < C := by positivity
  have hK_log : ∀ n, (K_log n : ℝ) ≤ C * Real.log ((n : ℝ) + 2) := by
    intro n
    have hlog2_le : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    dsimp only [K_log]
    split_ifs with h
    · have hC1 : 1 ≤ C * Real.log 2 := by
        rw [show C * Real.log 2 = 2 by dsimp only [C]; field_simp [hlog2_pos.ne']]
        norm_num
      rw [Nat.cast_one]
      exact hC1.trans (mul_le_mul_of_nonneg_left hlog2_le hC_pos.le)
    · have hpow_le : (2 : ℝ) ^ (Nat.log 2 (n + 4) : ℕ) ≤ (n : ℝ) + 4 := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_le : (Nat.log 2 (n + 4) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 4) := by
        have := Real.log_le_log (by positivity) hpow_le
        simpa [Real.log_pow] using this
      have hn4_le : Real.log ((n : ℝ) + 4) ≤ 2 * Real.log ((n : ℝ) + 2) := by
        have hle : (n : ℝ) + 4 ≤ 2 * ((n : ℝ) + 2) := by
          linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        calc Real.log ((n : ℝ) + 4) ≤ Real.log (2 * ((n : ℝ) + 2)) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log 2 + Real.log ((n : ℝ) + 2) :=
              Real.log_mul (by norm_num) (by positivity)
          _ ≤ 2 * Real.log ((n : ℝ) + 2) := by linarith
      rw [← le_div_iff₀ hlog2_pos] at hlog_le
      calc (Nat.log 2 (n + 4) : ℝ) ≤ Real.log ((n : ℝ) + 4) / Real.log 2 := hlog_le
        _ ≤ (2 * Real.log ((n : ℝ) + 2)) / Real.log 2 :=
            div_le_div_of_nonneg_right hn4_le hlog2_pos.le
        _ = C * Real.log ((n : ℝ) + 2) := by dsimp only [C]; ring
  have hK_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (K_log n : ℝ))) atTop atTop := by
    have hlow : ∀ n : ℕ, (1 / (4 * C)) * Real.sqrt ((n : ℝ) + 2) ≤ (n + 1 : ℝ) / (K_log n : ℝ) := by
      intro n
      have hK_pos : 0 < (K_log n : ℝ) := Nat.cast_pos.mpr (hK1 n)
      have hle_sqrt : (K_log n : ℝ) ≤ 2 * C * Real.sqrt ((n : ℝ) + 2) := by
        calc (K_log n : ℝ) ≤ C * Real.log ((n : ℝ) + 2) := hK_log n
          _ ≤ C * (2 * Real.sqrt ((n : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left (real_log_add_two_le_two_sqrt n) hC_pos.le
          _ = 2 * C * Real.sqrt ((n : ℝ) + 2) := by ring
      have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hs_pos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      calc (1 / (4 * C)) * Real.sqrt ((n : ℝ) + 2)
          = Real.sqrt ((n : ℝ) + 2) ^ 2 / (4 * C * Real.sqrt ((n : ℝ) + 2)) := by
              field_simp [hC_pos.ne', hs_pos.ne']
        _ = ((n : ℝ) + 2) / (4 * C * Real.sqrt ((n : ℝ) + 2)) := by
              rw [Real.sq_sqrt (by positivity)]
        _ ≤ (2 * ((n : ℝ) + 1)) / (4 * C * Real.sqrt ((n : ℝ) + 2)) :=
            div_le_div_of_nonneg_right hn2_le (by positivity)
        _ = (n + 1 : ℝ) / (2 * C * Real.sqrt ((n : ℝ) + 2)) := by ring
        _ ≤ (n + 1 : ℝ) / (K_log n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hK_pos hle_sqrt
    have hsqrt_top : Tendsto (fun n : ℕ ↦ (1 / (4 * C)) * Real.sqrt ((n : ℝ) + 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_sqrt_atTop_real.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_atTop_mono hlow hsqrt_top
  have hK_cube : Tendsto (fun n : ℕ ↦ ((K_log n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2))) atTop (𝓝 0) := by
    have hup : ∀ n : ℕ, (K_log n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2) ≤
        (32 * C ^ 3) / Real.sqrt ((n : ℝ) + 1) := by
      intro n
      have hle_sqrt : (K_log n : ℝ) ≤ 2 * C * Real.sqrt ((n : ℝ) + 2) :=
        ((hK_log n).trans (mul_le_mul_of_nonneg_left (real_log_add_two_le_two_sqrt n) hC_pos.le)
          ).trans_eq (by ring)
      have hn2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hsq_le : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
        calc Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hn2
          _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := Real.sqrt_mul (by norm_num) _
      have hsqrt2_le : Real.sqrt 2 ^ 3 ≤ 4 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hs2]
          _ ≤ 4 := by linarith
      have hs1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hpow3 : (K_log n : ℝ) ^ 3 ≤ 32 * C ^ 3 * Real.sqrt ((n : ℝ) + 1) ^ 3 := by
        calc (K_log n : ℝ) ^ 3 ≤ (2 * C * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1))) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _)
                (hle_sqrt.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))) 3
          _ = 8 * C ^ 3 * Real.sqrt 2 ^ 3 * Real.sqrt ((n : ℝ) + 1) ^ 3 := by ring
          _ ≤ 8 * C ^ 3 * 4 * Real.sqrt ((n : ℝ) + 1) ^ 3 := by gcongr
          _ = 32 * C ^ 3 * Real.sqrt ((n : ℝ) + 1) ^ 3 := by ring
      have hden_eq : ((n : ℝ) + 1) ^ 2 = Real.sqrt ((n : ℝ) + 1) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      calc (K_log n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2)
          ≤ (32 * C ^ 3 * Real.sqrt ((n : ℝ) + 1) ^ 3) / Real.sqrt ((n : ℝ) + 1) ^ 4 := by
            rw [hden_eq]
            exact div_le_div_of_nonneg_right hpow3 (by positivity)
        _ = (32 * C ^ 3) / Real.sqrt ((n : ℝ) + 1) := by
            field_simp [hs1_pos.ne']
    have hzero : Tendsto (fun n : ℕ ↦ (32 * C ^ 3) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_sqrt_atTop_real.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ by positivity) hup
  let g : ∀ n, Fin (n + 1) → Fin (K_log n) := fun n ↦ modBlockPartition n (K_log n) (hK1 n)
  let G : ∀ n, Matrix (Fin (K_log n)) (Fin (K_log n)) ℝ := fun n ↦ equiAssortativeMatrix (K_log n)
  have hG : ∀ n, IsBlockProbMatrix (G n) :=
    fun n ↦ equiAssortativeMatrix_isBlockProbMatrix (K_log n)
  have hmain := estScaledAdjMatrix_block_tendsto_atBot K_log hK1 hKn hK_ratio
  dsimp only at hmain
  refine ⟨K_log, hK1, g, G, hG, hKn, hK2, hK_top, ⟨C, hC_pos, hK_log⟩,
    hmain.1, hmain.2.1, hmain.2.2.1,
    ⟨fun n A ↦ commonNeighborEstimator n (K_log n) (hK1 n) A,
      equiAssortative_commonNeighbor_isConsistent K_log hK1
        (tendsto_log_sq_log_div hK_log)⟩,
    fun gHat hcons ↦ ?_⟩
  have hspec := hmain.2.2.2 gHat hcons
  refine ⟨hspec.1, ?_, hspec.2.2⟩
  have hIcc :=
    estBlockProbMatrix_forall_mem_Icc_tendsto_one K_log hK1 hKn hK_ratio hK_cube gHat hcons
  have h8_ev : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ (n + 1 : ℝ) / (K_log n : ℝ) :=
    hK_ratio.eventually_ge_atTop 8
  have h_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hIcc h_one ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [h8_ev] with n h8
  refine measureReal_mono (fun A hA k ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hA ⊢
  have h8_pow : ((n + 1 : ℝ) / (K_log n : ℝ)) ^ (-(2 : ℝ) / 3) ≤ 1 / 4 := by
    have h8_eq : (8 : ℝ) ^ (-(2 : ℝ) / 3) = 1 / 4 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (3 : ℝ) * (-(2 : ℝ) / 3) = -2 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    calc ((n + 1 : ℝ) / (K_log n : ℝ)) ^ (-(2 : ℝ) / 3) ≤ (8 : ℝ) ^ (-(2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h8 (by norm_num)
      _ = 1 / 4 := h8_eq
  exact h8_pow.trans (hA k).1

/-- Refutation of Corollary `\label{cor.est.TW}` (`main.tex:364-371`): for every `τ ∈ (0, 1 / 4)`,
there exists a dense balanced assortative SBM `(g, G)` with `G k k' ∈ [1 / 4, 1 / 2]` and
`K n = O(n^(1/4 - τ))` admitting a consistent community estimator, such that for every consistent
community estimator `gHat`, all empirical diagonal densities stay in `[1 / 4, 3 / 4]` with
probability tending to `1`, yet `estNullBlockStat` diverges to `-∞` in probability and fails to
converge in distribution to any probability law. -/
theorem refutes_cor_est_TW :
    ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∃ (K : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K n) (g : ∀ n, Fin (n + 1) → Fin (K n))
        (G : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ) (hG : ∀ n, IsBlockProbMatrix (G n)),
        (∀ n, K n ≤ n + 1) ∧ (∃ N₀, ∀ n, N₀ ≤ n → 2 ≤ K n) ∧ Tendsto K atTop atTop ∧
          (∃ C > 0, ∀ n, (K n : ℝ) ≤ C * ((n + 1 : ℝ)) ^ (1 / 4 - τ)) ∧
          (∀ n, IsAssortative (G n)) ∧
          (∀ n k k', G n k k' ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∧
          (∀ n, IsBalancedPartition (1 / 2) 2 (g n)) ∧
          (∃ gHat, IsConsistentCommunityEstimator
            (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g gHat) ∧
          ∀ (gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin (K n)),
            IsConsistentCommunityEstimator
              (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g gHat →
            let P : ∀ n, Measure (SimpleGraph (Fin (n + 1))) :=
              fun n ↦ sbmMeasure (g n) (G n) (hG n)
            let T_est : ∀ n, SimpleGraph (Fin (n + 1)) → ℝ := fun n A ↦
              let _ := Classical.decRel A.Adj
              estNullBlockStat n (K n) A (gHat n A) ⟨0, hK1 n⟩
            (∀ t : ℝ, Tendsto (fun n ↦ (P n).real {A | T_est n A ≤ t}) atTop (𝓝 1)) ∧
              Tendsto (fun n ↦ (P n).real
                {A | let _ := Classical.decRel A.Adj
                  ∀ k : Fin (K n), estBlockProbMatrix A (gHat n A) k k ∈
                    Set.Icc (1 / 4 : ℝ) (3 / 4)}) atTop (𝓝 1) ∧
              (∀ {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
                (Z : Ω' → ℝ), ¬ TendstoInDistribution T_est atTop Z P ν) := by
  intro τ hτ
  let α : ℝ := 1 / 4 - τ
  have hα_pos : 0 < α := sub_pos.mpr hτ.2
  have hα_lt : α < 1 / 4 := by dsimp only [α]; linarith [hτ.1]
  have hrpow_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hN_τ_ev := eventually_atTop.mp (tendsto_atTop.mp hrpow_top 4)
  obtain ⟨N_τ, hN_τ⟩ := hN_τ_ev
  have hN_τ_pos : 1 ≤ N_τ := by
    by_contra h0
    have hN0 : N_τ = 0 := by omega
    have h4 := hN_τ 0 (by omega)
    simp at h4
  let K_pow : ℕ → ℕ := fun n ↦ if n < N_τ then 1 else max 2 (Nat.floor (((n : ℝ) + 1) ^ α))
  have hK1 : ∀ n, 1 ≤ K_pow n := by
    intro n
    dsimp only [K_pow]
    split_ifs
    · exact le_rfl
    · exact le_trans (by decide) (le_max_left _ _)
  have hK2 : ∀ n, N_τ ≤ n → 2 ≤ K_pow n := by
    intro n hn
    dsimp only [K_pow]
    rw [ite_eq_right (by omega)]
    exact le_max_left _ _
  have hKn : ∀ n, K_pow n ≤ n + 1 := by
    intro n
    dsimp only [K_pow]
    split_ifs with h
    · omega
    · have hr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hpow_le : ((n : ℝ) + 1) ^ α ≤ (n : ℝ) + 1 := by
        calc ((n : ℝ) + 1) ^ α ≤ ((n : ℝ) + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          _ = (n : ℝ) + 1 := Real.rpow_one _
      have hfl : Nat.floor (((n : ℝ) + 1) ^ α) ≤ n + 1 :=
        Nat.floor_le_of_le (by exact_mod_cast hpow_le)
      exact max_le (by omega) hfl
  have hK_top : Tendsto K_pow atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hM_ev := eventually_atTop.mp (tendsto_atTop.mp hrpow_top (b : ℝ))
    obtain ⟨M, hM⟩ := hM_ev
    refine ⟨max N_τ M, fun n hn ↦ ?_⟩
    have hn_τ : ¬ n < N_τ := by omega
    dsimp only [K_pow]
    rw [ite_eq_right hn_τ]
    have hle := hM n (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_floor hle) (le_max_right _ _)
  have hK_bound : ∀ n, (K_pow n : ℝ) ≤ 2 * ((n + 1 : ℝ)) ^ α := by
    intro n
    have hr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hpow1 : 1 ≤ ((n : ℝ) + 1) ^ α := Real.one_le_rpow hr1 hα_pos.le
    dsimp only [K_pow]
    split_ifs with h
    · push_cast
      linarith
    · have h4 : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ α := hN_τ n (by omega)
      have hfl4 : 4 ≤ Nat.floor (((n : ℝ) + 1) ^ α) := Nat.le_floor h4
      rw [max_eq_right (le_trans (by decide) hfl4)]
      calc (Nat.floor (((n : ℝ) + 1) ^ α) : ℝ) ≤ ((n : ℝ) + 1) ^ α :=
            Nat.floor_le (by positivity)
        _ ≤ 2 * ((n + 1 : ℝ)) ^ α := by linarith
  have hK_ratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (K_pow n : ℝ))) atTop atTop := by
    have hlow : ∀ n : ℕ, (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 - α) ≤ (n + 1 : ℝ) / (K_pow n : ℝ) := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hK_pos : 0 < (K_pow n : ℝ) := Nat.cast_pos.mpr (hK1 n)
      have hpow_pos : 0 < ((n : ℝ) + 1) ^ α := Real.rpow_pos_of_pos hn_pos α
      calc (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 - α)
          = ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) ^ α) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]
            field_simp [hpow_pos.ne']
        _ ≤ (n + 1 : ℝ) / (K_pow n : ℝ) :=
            div_le_div_of_nonneg_left hn_pos.le hK_pos (hK_bound n)
    have h1a : 0 < 1 - α := by linarith
    have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 - α)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop h1a).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_atTop_mono hlow ht
  have hK_cube : Tendsto (fun n : ℕ ↦ ((K_pow n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2))) atTop (𝓝 0) := by
    have hup : ∀ n : ℕ, (K_pow n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2) ≤
        8 * ((n : ℝ) + 1) ^ (3 * α - 2) := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpow3 : (K_pow n : ℝ) ^ 3 ≤ 8 * ((n : ℝ) + 1) ^ (3 * α) := by
        calc (K_pow n : ℝ) ^ 3 ≤ (2 * ((n + 1 : ℝ)) ^ α) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hK_bound n) 3
          _ = 8 * (((n : ℝ) + 1) ^ α) ^ (3 : ℕ) := by ring
          _ = 8 * ((n : ℝ) + 1) ^ (3 * α) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              ring_nf
      calc (K_pow n : ℝ) ^ 3 / ((n + 1 : ℝ) ^ 2)
          ≤ (8 * ((n : ℝ) + 1) ^ (3 * α)) / ((n : ℝ) + 1) ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right hpow3 (by positivity)
        _ = 8 * (((n : ℝ) + 1) ^ (3 * α) / ((n : ℝ) + 1) ^ ((2 : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast]; ring
        _ = 8 * ((n : ℝ) + 1) ^ (3 * α - 2) := by
            rw [← Real.rpow_sub hn_pos]
            norm_num
    have hexp_neg : 0 < -(3 * α - 2) := by linarith
    have hzero : Tendsto (fun n : ℕ ↦ 8 * ((n : ℝ) + 1) ^ (3 * α - 2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(-(3 * α - 2)))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hexp_neg).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      rw [show (fun n : ℕ ↦ 8 * ((n : ℝ) + 1) ^ (3 * α - 2)) =
          fun n : ℕ ↦ (8 : ℝ) * ((n : ℝ) + 1) ^ (-(-(3 * α - 2))) by ext n; ring_nf]
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ by positivity) hup
  let g : ∀ n, Fin (n + 1) → Fin (K_pow n) := fun n ↦ modBlockPartition n (K_pow n) (hK1 n)
  let G : ∀ n, Matrix (Fin (K_pow n)) (Fin (K_pow n)) ℝ := fun n ↦ equiAssortativeMatrix (K_pow n)
  have hG : ∀ n, IsBlockProbMatrix (G n) :=
    fun n ↦ equiAssortativeMatrix_isBlockProbMatrix (K_pow n)
  have hmain := estScaledAdjMatrix_block_tendsto_atBot K_pow hK1 hKn hK_ratio
  dsimp only at hmain
  have hIcc_G : ∀ n (k k' : Fin (K_pow n)), G n k k' ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    intro n k k'
    simp only [G, equiAssortativeMatrix_apply]
    split_ifs <;> norm_num
  refine ⟨K_pow, hK1, g, G, hG, hKn, ⟨N_τ, hK2⟩, hK_top, ⟨2, by norm_num, hK_bound⟩,
    hmain.1, hIcc_G, hmain.2.2.1,
    ⟨fun n A ↦ commonNeighborEstimator n (K_pow n) (hK1 n) A,
      equiAssortative_commonNeighbor_isConsistent K_pow hK1
        (tendsto_rpow_sq_log_div hτ (fun n ↦ by simpa [α] using hK_bound n))⟩,
    fun gHat hcons ↦ ?_⟩
  have hspec := hmain.2.2.2 gHat hcons
  exact ⟨hspec.1,
    estBlockProbMatrix_forall_mem_Icc_tendsto_one K_pow hK1 hKn hK_ratio hK_cube gHat hcons,
    hspec.2.2⟩

end Papers.arxiv_2507_15471
