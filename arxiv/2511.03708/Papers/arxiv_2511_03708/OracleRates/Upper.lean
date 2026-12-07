module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.OracleRates.TwoPointTop
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Margin (`α ≤ d / β`) Oracle Minimax Upper Bound (`Proposition 2`, Appendix A.3)

Formalizes the finite-margin oracle minimax upper bound `proposition_oracle_rate_finite_upper`:
for all `2 ≤ M ≤ T`, `2 ≤ T`, and finite `α ≤ d / β`,
`oracleRegret ≤ c₂ * M * log T * T^{h_M(α)}` using `roBINPolicy`, `roBINMinCount`,
`refinePolicy`, and `lem_basedb_regret_finite`.

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.2
- Appendix A.2–A.3 (`Proposition 8` upper bound, `main.tex:2073–2084`)
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Finite-margin (`α ≤ d / β`) oracle upper bound helpers -/

private noncomputable def oracleRecN (M₁ : ℕ) (N_target : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | l + 1 =>
      if l < M₁ - 1 then
        oracleRecN M₁ N_target l * Nat.floor (N_target (l + 1) / (oracleRecN M₁ N_target l : ℝ))
      else oracleRecN M₁ N_target l

section FiniteOracleUpper

private theorem log_le_rpow_half_mul_two {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private theorem batchGamma_mem_Icc_oracle {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β)
    {α : ℝ≥0∞} (hα : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) :
    batchGamma d β α ∈ Set.Icc (gMin d β) (gMax d β) := by
  have hmem : batchGamma d β α ∈ gammaInterval d β := by
    refine batchGamma_mem_gammaInterval hd hβ0 ?_
    lift α to ℝ≥0 using hα with a
    rw [ENNReal.coe_toReal] at hα_le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hα_le
  rwa [gammaInterval_def] at hmem

private theorem geom_sum_le_two_mul_last {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hstep : ∀ i, 1 ≤ i → i < n → 2 * a i ≤ a (i + 1)) :
    ∑ i ∈ Finset.Icc 1 n, a i ≤ 2 * a n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp; linarith [ha_nn 1]
    · have ih' := ih hm_pos (fun i hi1 him ↦ hstep i hi1 (by omega))
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      linarith [hstep m hm_pos (by omega)]

private theorem nat_lt_pow_four_div_two (k : ℕ) (hk : 1 ≤ k) : k ≤ 4 ^ k / 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · decide
    · have ih' := ih hm_pos
      have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      omega

private theorem hFun_M_sub_le_one {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    hFun M γ * ((1 - γ ^ (M - 1)) / (1 - γ)) ≤ 1 := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [hFun_def]
  rw [show (1 - γ) / (1 - γ ^ M) * ((1 - γ ^ (M - 1)) / (1 - γ)) =
      (1 - γ ^ (M - 1)) / (1 - γ ^ M) by field_simp [h1γ_pos.ne']]
  refine div_le_one_of_le₀ ?_ (sub_nonneg.mpr (pow_le_one₀ hγ0.le hγ1.le))
  have : γ ^ M ≤ γ ^ (M - 1) := by
    rw [show M = (M - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hγ0.le _) hγ1.le
  linarith

private theorem isValidBatchGrid_oracle {M T : ℕ} (hM : 2 ≤ M) (Δ : ℕ → ℕ)
    (hΔ_ge1 : ∀ i, 1 ≤ Δ i) (hΔ_sum_lt : ∑ i ∈ Finset.Icc 1 (M - 1), Δ i < T) :
    IsValidBatchGrid M T
      (fun k ↦ if k = 0 then 0 else if k < M then ∑ i ∈ Finset.Icc 1 k, Δ i else T) := by
  let tGrid₁ : ℕ → ℕ :=
    fun k ↦ if k = 0 then 0 else if k < M then ∑ i ∈ Finset.Icc 1 k, Δ i else T
  change IsValidBatchGrid M T tGrid₁
  rw [isValidBatchGrid_def]
  refine ⟨rfl, by simp [tGrid₁, show M ≠ 0 by omega], fun b hb ↦ ?_⟩
  by_cases hb0 : b = 0
  · subst hb0
    have hb1 : 1 < M := by omega
    simp only [tGrid₁, Nat.one_ne_zero, hb1, ↓reduceIte, zero_add, Finset.Icc_self,
      Finset.sum_singleton]
    exact hΔ_ge1 1
  · by_cases hlast : b + 1 = M
    · rw [hlast]
      simp only [tGrid₁, hb0, ↓reduceIte, hb, lt_irrefl, show M ≠ 0 by omega]
      have hsub : Finset.Icc 1 b ⊆ Finset.Icc 1 (M - 1) := Finset.Icc_subset_Icc_right (by omega)
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) hΔ_sum_lt
    · have hb1 : b + 1 < M := by omega
      simp only [tGrid₁, hb0, hb, hb1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hins : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      linarith [hΔ_ge1 (b + 1)]

private theorem oracleRecN_invariants {M₁ : ℕ} {B γ D : ℝ} (hB_pos : 0 < B) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hD : 0 < D) (hB_pow_ge : ∀ l ≤ M₁ - 2, (4 : ℝ) ^ D ≤ B ^ (γ ^ l)) :
    let N_target : ℕ → ℝ := fun i ↦ B ^ (((1 - γ ^ i) / (1 - γ)) / D)
    let recN := oracleRecN M₁ N_target
    ∀ i ≤ M₁ - 1,
      (1 / 2 : ℝ) * N_target i ≤ (recN i : ℝ) ∧ (recN i : ℝ) ≤ N_target i ∧ 1 ≤ recN i ∧
        4 ^ i ≤ recN i := by
  intro N_target recN i hi
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hNt_pos : ∀ k, 0 < N_target k := fun k ↦ Real.rpow_pos_of_pos hB_pos _
  have hNt_zero : N_target 0 = 1 := by simp [N_target]
  have hNt_ratio : ∀ l ≤ M₁ - 2, 4 ≤ N_target (l + 1) / N_target l := fun l hl ↦ by
    have hdiff : ((1 - γ ^ (l + 1)) / (1 - γ)) / D -
        ((1 - γ ^ l) / (1 - γ)) / D = γ ^ l / D := by
      rw [pow_succ]; field_simp [h1γ_pos.ne']; ring
    have hdiv : N_target (l + 1) / N_target l = (B ^ (γ ^ l)) ^ (1 / D) := by
      dsimp [N_target]
      rw [← Real.rpow_sub hB_pos, hdiff, div_eq_mul_one_div, Real.rpow_mul hB_pos.le]
    rw [hdiv]
    have hpow := Real.rpow_le_rpow (by positivity) (hB_pow_ge l hl)
      (by positivity : (0 : ℝ) ≤ 1 / D)
    rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hD.ne', Real.rpow_one] at hpow
  induction i with
  | zero =>
    change (1 / 2 : ℝ) * N_target 0 ≤ (oracleRecN M₁ N_target 0 : ℝ) ∧
      (oracleRecN M₁ N_target 0 : ℝ) ≤ N_target 0 ∧ 1 ≤ oracleRecN M₁ N_target 0 ∧
      4 ^ 0 ≤ oracleRecN M₁ N_target 0
    rw [oracleRecN, hNt_zero]
    norm_num
  | succ l ih =>
    rcases ih (by omega) with ⟨hlo, hhi, h1, h4⟩
    have hl_lt : l < M₁ - 1 := by omega
    have hl_le : l ≤ M₁ - 2 := by omega
    have hrec_pos : (0 : ℝ) < (recN l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat_ge4 : 4 ≤ N_target (l + 1) / (recN l : ℝ) :=
      (hNt_ratio l hl_le).trans (div_le_div_of_nonneg_left (hNt_pos _).le hrec_pos hhi)
    let f := Nat.floor (N_target (l + 1) / (recN l : ℝ))
    have hf_ge4 : 4 ≤ f := Nat.le_floor hrat_ge4
    have hstep_eq : recN (l + 1) = recN l * f := by
      dsimp [recN]; rw [oracleRecN, ite_eq_left_iff.mpr fun h ↦ absurd hl_lt h]
    have hub : (recN (l + 1) : ℝ) ≤ N_target (l + 1) := by
      rw [hstep_eq, Nat.cast_mul]
      calc (recN l : ℝ) * (f : ℝ)
          ≤ (recN l : ℝ) * (N_target (l + 1) / (recN l : ℝ)) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hrec_pos.le
        _ = N_target (l + 1) := mul_div_cancel₀ _ hrec_pos.ne'
    have hlb : (1 / 2 : ℝ) * N_target (l + 1) ≤ (recN (l + 1) : ℝ) := by
      have hfl : N_target (l + 1) / (recN l : ℝ) - 1 < (f : ℝ) :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      have hmul : (recN l : ℝ) * (N_target (l + 1) / (recN l : ℝ) - 1) ≤ (recN (l + 1) : ℝ) := by
        rw [hstep_eq, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hfl.le hrec_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hrec_pos.ne', mul_one] at hmul
      have h41 : N_target l ≤ (1 / 4 : ℝ) * N_target (l + 1) := by
        have := hNt_ratio l hl_le
        rw [le_div_iff₀ (hNt_pos l)] at this
        linarith
      linarith
    refine ⟨hlb, hub, by rw [hstep_eq]; exact Nat.mul_pos h1 (by omega), ?_⟩
    rw [hstep_eq, pow_succ]
    exact Nat.mul_le_mul h4 hf_ge4

private theorem binWidth_oracle_pow_le {M₁ : ℕ} {g : ℕ → ℕ} {N_target : ℕ → ℝ} {D : ℝ}
    (_hg1 : ∀ l, 1 ≤ g l) (hD0 : 0 ≤ D)
    (hrec_eq : ∀ i, gridSideCount g i = oracleRecN M₁ N_target i)
    (hN_pos : ∀ i, 0 < N_target i)
    (hinv : ∀ i ≤ M₁ - 1, (1 / 2 : ℝ) * N_target i ≤ (oracleRecN M₁ N_target i : ℝ) ∧
      1 ≤ oracleRecN M₁ N_target i)
    {i : ℕ} (hi : i ≤ M₁ - 1) :
    (binWidth g i) ^ D ≤ (2 : ℝ) ^ D * (N_target i) ^ (-D) := by
  rcases hinv i hi with ⟨hlo, h1⟩
  have hrec_pos : (0 : ℝ) < oracleRecN M₁ N_target i := Nat.cast_pos.mpr (by omega)
  have hw_eq : binWidth g i = (oracleRecN M₁ N_target i : ℝ)⁻¹ := by
    rw [binWidth_def, hrec_eq]
  have hinv_le : (oracleRecN M₁ N_target i : ℝ)⁻¹ ≤ 2 * (N_target i)⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hrec_pos (hN_pos i)]
    linarith
  calc (binWidth g i) ^ D
      = ((oracleRecN M₁ N_target i : ℝ)⁻¹) ^ D := by rw [hw_eq]
    _ ≤ (2 * (N_target i)⁻¹) ^ D := Real.rpow_le_rpow (inv_nonneg.mpr hrec_pos.le) hinv_le hD0
    _ = (2 : ℝ) ^ D * (N_target i) ^ (-D) := by
        rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr (hN_pos i).le),
          Real.inv_rpow (hN_pos i).le, ← Real.rpow_neg (hN_pos i).le]

private theorem oracle_delta_sum_lt {M₁ T : ℕ} (hM1 : 2 ≤ M₁) {C_len U B γ D : ℝ}
    (hC_ge1 : 1 ≤ C_len) (hC_pos : 0 < C_len) (hU_ge1 : 1 ≤ U) (hU_def : U = (T : ℝ) / (4 * C_len))
    (hB_pos : 0 < B) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD_ge1 : 1 ≤ D)
    (hB_pow_ge : ∀ l ≤ M₁ - 2, (4 : ℝ) ≤ B ^ (γ ^ l))
    {g : ℕ → ℕ} {Δ : ℕ → ℕ} (hΔ_def : ∀ i, Δ i = Nat.ceil (C_len * (binWidth g i) ^ (-D)))
    (hrec_eq : ∀ i, gridSideCount g i = oracleRecN M₁ (fun k ↦ B ^ (((1 - γ ^ k) / (1 - γ)) / D)) i)
    (hinv : ∀ i ≤ M₁ - 1, (oracleRecN M₁ (fun k ↦ B ^ (((1 - γ ^ k) / (1 - γ)) / D)) i : ℝ) ≤
      B ^ (((1 - γ ^ i) / (1 - γ)) / D) ∧
      4 ^ i ≤ oracleRecN M₁ (fun k ↦ B ^ (((1 - γ ^ k) / (1 - γ)) / D)) i)
    (hlast_le : B ^ ((1 - γ ^ (M₁ - 1)) / (1 - γ)) ≤ U) :
    ∑ i ∈ Finset.Icc 1 (M₁ - 1), Δ i < T := by
  let N_target : ℕ → ℝ := fun k ↦ B ^ (((1 - γ ^ k) / (1 - γ)) / D)
  let a : ℕ → ℝ := fun k ↦ B ^ ((1 - γ ^ k) / (1 - γ))
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hT_pos : (0 : ℝ) < T := by
    have : 4 * C_len * U = T := by rw [hU_def]; field_simp [hC_pos.ne']
    nlinarith
  have ha_step : ∀ i, 1 ≤ i → i < M₁ - 1 → 2 * a i ≤ a (i + 1) := fun i _ hi ↦ by
    have hpow_ge : 4 ≤ B ^ (γ ^ i) := hB_pow_ge i (by omega)
    have hadd : (1 - γ ^ (i + 1)) / (1 - γ) = (1 - γ ^ i) / (1 - γ) + γ ^ i := by
      rw [pow_succ]; field_simp [h1γ_pos.ne']; ring
    dsimp [a]; rw [hadd, Real.rpow_add hB_pos]
    calc 2 * B ^ ((1 - γ ^ i) / (1 - γ)) ≤ 4 * B ^ ((1 - γ ^ i) / (1 - γ)) := by
          nlinarith [Real.rpow_pos_of_pos hB_pos ((1 - γ ^ i) / (1 - γ))]
      _ ≤ B ^ (γ ^ i) * B ^ ((1 - γ ^ i) / (1 - γ)) :=
          mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hB_pos.le _)
      _ = B ^ ((1 - γ ^ i) / (1 - γ)) * B ^ (γ ^ i) := mul_comm _ _
  have ha_sum := geom_sum_le_two_mul_last (by omega : 1 ≤ M₁ - 1)
    (fun _ ↦ Real.rpow_nonneg hB_pos.le _) ha_step
  have hNt_pow : ∀ i, (N_target i) ^ D = a i := fun i ↦ by
    dsimp [N_target, a]; rw [← Real.rpow_mul hB_pos.le, div_mul_cancel₀ _ hD_pos.ne']
  have hbw_le_a : ∀ i ∈ Finset.Icc 1 (M₁ - 1), (binWidth g i) ^ (-D) ≤ a i := fun i hi ↦ by
    have hinv_i := (hinv i (Finset.mem_Icc.mp hi).2).1
    rw [binWidth_def, hrec_eq, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
      inv_inv]
    calc ((oracleRecN M₁ N_target i : ℝ)) ^ D ≤ (N_target i) ^ D :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hinv_i hD_pos.le
      _ = a i := hNt_pow i
  have hsum_real : (∑ i ∈ Finset.Icc 1 (M₁ - 1), (Δ i : ℝ)) ≤ (M₁ - 1 : ℕ) + (T : ℝ) / 2 := by
    have h1 : ∀ i ∈ Finset.Icc 1 (M₁ - 1), (Δ i : ℝ) ≤ 1 + C_len * a i := fun i hi ↦ by
      have hceil : (Δ i : ℝ) ≤ 1 + C_len * (binWidth g i) ^ (-D) := by
        rw [hΔ_def]
        linarith [Nat.ceil_lt_add_one
          (mul_nonneg hC_pos.le (Real.rpow_nonneg (binWidth_nonneg g i) (-D)))]
      exact hceil.trans (by gcongr; exact hbw_le_a i hi)
    calc (∑ i ∈ Finset.Icc 1 (M₁ - 1), (Δ i : ℝ))
        ≤ ∑ i ∈ Finset.Icc 1 (M₁ - 1), (1 + C_len * a i) := Finset.sum_le_sum h1
      _ = (M₁ - 1 : ℕ) + C_len * ∑ i ∈ Finset.Icc 1 (M₁ - 1), a i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            ← Finset.mul_sum]; simp
      _ ≤ (M₁ - 1 : ℕ) + C_len * (2 * U) := by gcongr; exact ha_sum.trans (by linarith)
      _ = (M₁ - 1 : ℕ) + (T : ℝ) / 2 := by
          congr 1; rw [hU_def]; field_simp [hC_pos.ne']; ring
  have hM1_lt : ((M₁ - 1 : ℕ) : ℝ) < (T : ℝ) / 2 := by
    have h4_le : ((4 ^ (M₁ - 1) : ℕ) : ℝ) ≤ (oracleRecN M₁ N_target (M₁ - 1) : ℝ) := by
      exact_mod_cast (hinv (M₁ - 1) le_rfl).2
    have hNt_le_U : N_target (M₁ - 1) ≤ U := by
      have h1_le_4 : (1 : ℝ) ≤ (4 ^ (M₁ - 1) : ℕ) := by
        exact_mod_cast Nat.one_le_pow _ 4 (by norm_num)
      have h1_le_Nt : 1 ≤ N_target (M₁ - 1) := by
        have := h4_le.trans (hinv (M₁ - 1) le_rfl).1; linarith
      have hpow1 : N_target (M₁ - 1) ≤ (N_target (M₁ - 1)) ^ D :=
        Real.self_le_rpow_of_one_le h1_le_Nt hD_ge1
      rw [hNt_pow] at hpow1
      exact hpow1.trans hlast_le
    have hM1_pow : M₁ - 1 ≤ 4 ^ (M₁ - 1) / 2 := nat_lt_pow_four_div_two (M₁ - 1) (by omega)
    have hM1_cast : ((M₁ - 1 : ℕ) : ℝ) ≤ U / 2 := by
      have : ((M₁ - 1 : ℕ) : ℝ) ≤ ((4 ^ (M₁ - 1) : ℕ) : ℝ) / 2 := by
        have : (2 * (M₁ - 1) : ℕ) ≤ 4 ^ (M₁ - 1) := by omega
        have h2r : (2 : ℝ) * ((M₁ - 1 : ℕ) : ℝ) ≤ ((4 ^ (M₁ - 1) : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      linarith [h4_le.trans ((hinv (M₁ - 1) le_rfl).1.trans hNt_le_U)]
    have hU_lt_T : U < T := by
      rw [hU_def, div_lt_iff₀ (by positivity)]
      nlinarith [hT_pos, hC_ge1]
    linarith
  exact_mod_cast (by linarith : (∑ i ∈ Finset.Icc 1 (M₁ - 1), (Δ i : ℝ)) < T)

private theorem oracle_U_diff_le_Kdiff {M₁ M : ℕ} (hM1_2 : 2 ≤ M₁) (hM1_M : M₁ ≤ M)
    {U γ gMaxB : ℝ} (hU_ge1 : 1 ≤ U) (hγ0 : 0 < γ) (hγ_le : γ ≤ gMaxB) (hgMax_lt : gMaxB < 1)
    (hfail : M₁ < M →
      U ^ ((1 - γ) * γ ^ (M₁ - 1)) < (4 : ℝ) ^ (2 * gMaxB + 1 - 2 * gMaxB + 0) → True)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hM1_fail : M₁ < M → U ^ ((1 - γ) * γ ^ (M₁ - 1)) < (4 : ℝ) ^ D) :
    U ^ (hFun M₁ γ - hFun M γ) ≤ (4 : ℝ) ^ (D / (1 - gMaxB ^ 2) ^ 2) := by
  have _ := hfail
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_le hgMax_lt
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  have h1m2_pos : 0 < 1 - gMaxB ^ 2 := by nlinarith
  by_cases hlt : M₁ < M
  · have hexp_le : hFun M₁ γ - hFun M γ ≤ (1 - γ) * γ ^ (M₁ - 1) / (1 - gMaxB ^ 2) ^ 2 := by
      have hid : hFun M₁ γ - hFun M γ =
          (1 - γ) * (γ ^ M₁ - γ ^ M) / ((1 - γ ^ M₁) * (1 - γ ^ M)) := by
        rw [hFun_def, hFun_def]
        have hden1 : 1 - γ ^ M₁ ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ_lt1 (by omega)).ne'
        have hden2 : 1 - γ ^ M ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ_lt1 (by omega)).ne'
        field_simp [hden1, hden2]; ring
      have hnum : (1 - γ) * (γ ^ M₁ - γ ^ M) ≤ (1 - γ) * γ ^ (M₁ - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ h1γ_pos.le
        have : γ ^ M₁ ≤ γ ^ (M₁ - 1) := by
          rw [show M₁ = (M₁ - 1) + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hγ0.le _) hγ_lt1.le
        linarith [pow_nonneg hγ0.le M]
      have hden : (1 - gMaxB ^ 2) ^ 2 ≤ (1 - γ ^ M₁) * (1 - γ ^ M) := by
        have hm1 : γ ^ M₁ ≤ γ ^ 2 := pow_le_pow_of_le_one hγ0.le hγ_lt1.le hM1_2
        have hm2 : γ ^ M ≤ γ ^ 2 := pow_le_pow_of_le_one hγ0.le hγ_lt1.le (by omega)
        have hγ2 : γ ^ 2 ≤ gMaxB ^ 2 := pow_le_pow_left₀ hγ0.le hγ_le 2
        nlinarith
      rw [hid]
      exact div_le_div₀ (by positivity) hnum (pow_pos h1m2_pos 2) hden
    have hp1 := Real.rpow_le_rpow_of_exponent_le hU_ge1 hexp_le
    have hrew : U ^ ((1 - γ) * γ ^ (M₁ - 1) / (1 - gMaxB ^ 2) ^ 2) =
        (U ^ ((1 - γ) * γ ^ (M₁ - 1))) ^ (1 / (1 - gMaxB ^ 2) ^ 2) := by
      rw [← Real.rpow_mul hU_pos.le, mul_one_div]
    rw [hrew] at hp1
    have h4rew : ((4 : ℝ) ^ D) ^ (1 / (1 - gMaxB ^ 2) ^ 2) =
        (4 : ℝ) ^ (D / (1 - gMaxB ^ 2) ^ 2) := by
      rw [← Real.rpow_mul (by norm_num), mul_one_div]
    have hp2 := Real.rpow_le_rpow (by positivity) (hM1_fail hlt).le
      (by positivity : (0 : ℝ) ≤ 1 / (1 - gMaxB ^ 2) ^ 2)
    rw [h4rew] at hp2
    exact hp1.trans hp2
  · have heq : M₁ = M := le_antisymm hM1_M (not_lt.mp hlt)
    subst heq
    simp only [sub_self, Real.rpow_zero]
    exact Real.one_le_rpow (by norm_num) (div_nonneg hD0 (sq_nonneg _))

private theorem oracle_last_batch_bound {M₁ M T : ℕ} (hM1_2 : 2 ≤ M₁) (hM1_M : M₁ ≤ M)
    {C_len Clen_coef U γ D Kdiff : ℝ} (hC_pos : 0 < C_len)
    (hClen_ub : C_len ≤ Clen_coef * Real.log T)
    (hT_pos : (0 : ℝ) < T) (hU_def : U = (T : ℝ) / (4 * C_len)) (hU_ge1 : 1 ≤ U)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hD_pos : 0 < D) (hKdiff : U ^ (hFun M₁ γ - hFun M γ) ≤ Kdiff)
    (hC_ge1 : 1 ≤ C_len) {g : ℕ → ℕ} {tGrid₁ : ℕ → ℕ} (htM : tGrid₁ M₁ = T)
    (hbw_last : (binWidth g (M₁ - 1)) ^ D ≤
      (2 : ℝ) ^ D * ((U ^ hFun M₁ γ) ^ (((1 - γ ^ (M₁ - 1)) / (1 - γ)) / D)) ^ (-D)) :
    ((tGrid₁ M₁ - tGrid₁ (M₁ - 1) : ℕ) : ℝ) * (binWidth g (M₁ - 1)) ^ (γ * D) ≤
      (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef * Real.log T * (T : ℝ) ^ hFun M γ := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  set h₁ := hFun M₁ γ
  have ht_le : ((tGrid₁ M₁ - tGrid₁ (M₁ - 1) : ℕ) : ℝ) ≤ T := by
    rw [htM]; exact_mod_cast Nat.sub_le T _
  have hw_last : (binWidth g (M₁ - 1)) ^ (γ * D) ≤
      (2 : ℝ) ^ D * U ^ (-(h₁ * γ * ((1 - γ ^ (M₁ - 1)) / (1 - γ)))) := by
    have hpow_le : (binWidth g (M₁ - 1)) ^ (γ * D) ≤ ((binWidth g (M₁ - 1)) ^ D) ^ γ := by
      rw [← Real.rpow_mul (binWidth_nonneg g _), mul_comm]
    have hle2 := Real.rpow_le_rpow (Real.rpow_nonneg (binWidth_nonneg g _) _) hbw_last hγ0.le
    rw [Real.mul_rpow (by positivity)
      (Real.rpow_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hU_pos.le _) _) _)] at hle2
    have hU_rhs : ((((U ^ hFun M₁ γ) ^ (((1 - γ ^ (M₁ - 1)) / (1 - γ)) / D)) ^ (-D)) ^ γ) =
        U ^ (-(h₁ * γ * ((1 - γ ^ (M₁ - 1)) / (1 - γ)))) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg (Real.rpow_nonneg hU_pos.le _) _),
        ← Real.rpow_mul (Real.rpow_nonneg hU_pos.le _), ← Real.rpow_mul hU_pos.le]
      congr 1
      change h₁ * (((1 - γ ^ (M₁ - 1)) / (1 - γ)) / D * (-D * γ)) =
        -(h₁ * γ * ((1 - γ ^ (M₁ - 1)) / (1 - γ)))
      field_simp [hD_pos.ne']
    rw [hU_rhs] at hle2
    have h2γ : ((2 : ℝ) ^ D) ^ γ ≤ (2 : ℝ) ^ D := by
      rw [← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_of_le_one_right hD_pos.le hγ1.le)
    exact hpow_le.trans (hle2.trans (mul_le_mul_of_nonneg_right h2γ (Real.rpow_nonneg hU_pos.le _)))
  have h_ident : h₁ * γ * ((1 - γ ^ (M₁ - 1)) / (1 - γ)) = (γ - γ ^ M₁) / (1 - γ ^ M₁) := by
    dsimp [h₁]; rw [hFun_def]
    have hden : 1 - γ ^ M₁ ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)).ne'
    have hpowM : γ ^ M₁ = γ ^ (M₁ - 1) * γ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    field_simp [h1γ_pos.ne', hden]; rw [hpowM]; ring
  have h_h1 : 1 - (γ - γ ^ M₁) / (1 - γ ^ M₁) = h₁ := by
    dsimp [h₁]; rw [hFun_def]
    have hden : 1 - γ ^ M₁ ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)).ne'
    field_simp [hden]; ring
  have hexp_split : (T : ℝ) * U ^ (-(h₁ * γ * ((1 - γ ^ (M₁ - 1)) / (1 - γ)))) =
      (T : ℝ) ^ hFun M γ * U ^ (h₁ - hFun M γ) *
        (4 * C_len) ^ (h₁ - hFun M γ + (γ - γ ^ M₁) / (1 - γ ^ M₁)) := by
    rw [h_ident]
    have hU_sub : U ^ (-((γ - γ ^ M₁) / (1 - γ ^ M₁))) =
        (T : ℝ) ^ (-((γ - γ ^ M₁) / (1 - γ ^ M₁))) *
          (4 * C_len) ^ ((γ - γ ^ M₁) / (1 - γ ^ M₁)) := by
      rw [hU_def, div_eq_mul_inv, Real.mul_rpow hT_pos.le (by positivity),
        Real.inv_rpow (by positivity)]
      congr 1
      rw [Real.rpow_neg (by positivity), inv_inv]
    have hh1_pos : 0 < h₁ := by
      dsimp [h₁]; rw [hFun_def]
      exact div_pos h1γ_pos (sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)))
    have h1x_ne : (1 : ℝ) + -((γ - γ ^ M₁) / (1 - γ ^ M₁)) ≠ 0 := by linarith
    rw [hU_sub, ← mul_assoc, ← Real.rpow_one_add' hT_pos.le h1x_ne]
    rw [show (1 : ℝ) + -((γ - γ ^ M₁) / (1 - γ ^ M₁)) = h₁ by linarith]
    have hT_split : (T : ℝ) ^ h₁ = (T : ℝ) ^ hFun M γ * (T : ℝ) ^ (h₁ - hFun M γ) := by
      rw [← Real.rpow_add hT_pos, add_sub_cancel]
    have hU_mul : (T : ℝ) ^ (h₁ - hFun M γ) =
        U ^ (h₁ - hFun M γ) * (4 * C_len) ^ (h₁ - hFun M γ) := by
      rw [show (T : ℝ) = U * (4 * C_len) by rw [hU_def]; field_simp [hC_pos.ne']]
      exact Real.mul_rpow hU_pos.le (by positivity)
    rw [hT_split, hU_mul]
    calc (T : ℝ) ^ hFun M γ * (U ^ (h₁ - hFun M γ) * (4 * C_len) ^ (h₁ - hFun M γ)) *
          (4 * C_len) ^ ((γ - γ ^ M₁) / (1 - γ ^ M₁))
        = (T : ℝ) ^ hFun M γ * U ^ (h₁ - hFun M γ) *
            ((4 * C_len) ^ (h₁ - hFun M γ) * (4 * C_len) ^ ((γ - γ ^ M₁) / (1 - γ ^ M₁))) := by
          ring
      _ = _ := by rw [← Real.rpow_add (by positivity)]
  have hmagic_le : h₁ - hFun M γ + (γ - γ ^ M₁) / (1 - γ ^ M₁) ≤ 1 := by
    have h1m_le : 1 - γ ≤ hFun M γ := by
      rw [hFun_def]
      exact le_div_self h1γ_pos.le (sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)))
        (by linarith [pow_pos hγ0 M])
    have hid : h₁ - (1 - γ) + (γ - γ ^ M₁) / (1 - γ ^ M₁) = γ := by
      dsimp [h₁]; rw [hFun_def]
      have hden : 1 - γ ^ M₁ ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega)).ne'
      field_simp [hden]; ring
    linarith
  have h4C_le : (4 * C_len) ^ (h₁ - hFun M γ + (γ - γ ^ M₁) / (1 - γ ^ M₁)) ≤ 4 * C_len := by
    calc (4 * C_len) ^ (h₁ - hFun M γ + (γ - γ ^ M₁) / (1 - γ ^ M₁))
        ≤ (4 * C_len) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hmagic_le
      _ = 4 * C_len := Real.rpow_one _
  calc ((tGrid₁ M₁ - tGrid₁ (M₁ - 1) : ℕ) : ℝ) * (binWidth g (M₁ - 1)) ^ (γ * D)
      ≤ (T : ℝ) * ((2 : ℝ) ^ D * U ^ (-(h₁ * γ * ((1 - γ ^ (M₁ - 1)) / (1 - γ))))) :=
        mul_le_mul ht_le hw_last (Real.rpow_nonneg (binWidth_nonneg g _) _) hT_pos.le
    _ = (2 : ℝ) ^ D * ((T : ℝ) ^ hFun M γ * U ^ (h₁ - hFun M γ) *
          (4 * C_len) ^ (h₁ - hFun M γ + (γ - γ ^ M₁) / (1 - γ ^ M₁))) := by
        rw [← hexp_split]; ring
    _ ≤ (2 : ℝ) ^ D * ((T : ℝ) ^ hFun M γ * Kdiff * (4 * (Clen_coef * Real.log T))) := by
        have hK_nn : 0 ≤ Kdiff := (Real.rpow_nonneg hU_pos.le _).trans hKdiff
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hKdiff (Real.rpow_nonneg hT_pos.le _))
          (h4C_le.trans (mul_le_mul_of_nonneg_left hClen_ub (by norm_num)))
          (by positivity) (mul_nonneg (Real.rpow_nonneg hT_pos.le _) hK_nn)
    _ = _ := by ring

/-- **Finite-margin (`α ≤ d / β`) fixed-grid oracle policy upper bound**:
exhibits a fixed-grid `M`-batch `RoBIN` policy `pol` achieving `c₂ * M * (log T) * T^{h_M(α)}`
for ALL `2 ≤ M ≤ T`, `2 ≤ T`, and ALL `α ≤ d / β`, with `c₂ > 0` independent of `M`, `T`, and
`α`. -/
theorem proposition_oracle_rate_finite_policy {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (_hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (_hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (_hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M T : ℕ) (α : ℝ≥0∞), 2 ≤ M → M ≤ T → 2 ≤ T → α ≠ ⊤ → α.toReal ≤ (d : ℝ) / β →
        ∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ α,
            expectedRegret P pol ≤
              c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
  have hgMax_lt : gMax d β < 1 := gMax_lt_one hd hβ0
  have hgMin_pos : 0 < gMin d β := gMin_pos hd hβ0
  have h1m_pos : 0 < 1 - gMax d β := sub_pos.mpr hgMax_lt
  have hbuf_ge1 : 1 ≤ roBINBufferConst β L d := by
    rw [roBINBufferConst_def]
    have : 0 ≤ L * (d : ℝ) ^ (β / 2) := mul_nonneg hL.le (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    linarith
  let Klog : ℝ := 192 * ((3 : ℝ) ^ d / cLow)
  have hKlog_pos : 0 < Klog := by positivity
  let threshU : ℝ := max 1 ((4 : ℝ) ^ (2 * β + (d : ℝ))) ^ (1 / (1 - gMax d β))
  let T₀ : ℕ := max 2 (Nat.ceil ((4 * Klog * threshU) ^ 2))
  let Cbuf : ℝ := max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + (d : ℝ) / β)
  let Kdiff : ℝ := (4 : ℝ) ^ ((2 * β + (d : ℝ)) / (1 - gMax d β ^ 2) ^ 2)
  let Clen_coef : ℝ := 120 * ((3 : ℝ) ^ d / cLow)
  let c_big : ℝ :=
    2 * (1 / Real.log 2 + Clen_coef * Kdiff) +
    Cbuf * (2 * (2 : ℝ) ^ (2 * β + (d : ℝ)) * (1 / Real.log 2 + Clen_coef * Kdiff) +
      (2 : ℝ) ^ (2 * β + (d : ℝ)) * Kdiff * 4 * Clen_coef)
  let c₂ : ℝ := max ((T₀ : ℝ) / (2 * Real.log 2)) c_big
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₂, hc2_pos, fun M T α hM hMT hT2 hα_top hα_le ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  set γ : ℝ := batchGamma d β α
  have hγ_mem : γ ∈ Set.Icc (gMin d β) (gMax d β) := batchGamma_mem_Icc_oracle hd hβ0 hα_top hα_le
  have hγ_pos : 0 < γ := lt_of_lt_of_le hgMin_pos hγ_mem.1
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_mem.2 hgMax_lt
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt1
  have hor_eq : oracleExponent d M β α = hFun M γ := by
    rw [oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα_top]
  have hh_nonneg : 0 ≤ hFun M γ := by
    rw [hFun_def]
    exact div_nonneg h1γ_pos.le (sub_nonneg.mpr (pow_le_one₀ hγ_pos.le hγ_lt1.le))
  have hTh_ge1 : 1 ≤ (T : ℝ) ^ oracleExponent d M β α :=
    hor_eq ▸ Real.one_le_rpow hT_ge1 hh_nonneg
  by_cases hT_small : T < T₀
  · refine ⟨constFalsePolicy d M T, constFalsePolicy_isFixedGrid d M T, fun P _ ↦ ?_⟩
    have hT_lt : (T : ℝ) ≤ T₀ := by exact_mod_cast hT_small.le
    calc expectedRegret P (constFalsePolicy d M T)
        ≤ T := (expectedRegret_mem_Icc P _).2
      _ ≤ T₀ := hT_lt
      _ = ((T₀ : ℝ) / (2 * Real.log 2)) * 2 * Real.log 2 * 1 := by field_simp [hlog2_pos.ne']
      _ ≤ c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
          gcongr; exact le_max_left _ _
  · push Not at hT_small
    let D : ℝ := 2 * β + (d : ℝ)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hD_ge1 : 1 ≤ D := by dsimp [D]; linarith
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
    let C_len : ℝ := 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
    have hlog_four : 1 ≤ Real.log (4 * (T : ℝ) ^ 3) := one_le_log_four_mul_cube_of_one_le hT1
    have hC_len_ge : 1 ≤ C_len := by
      have hcL_le : (1 : ℝ) ≤ (3 : ℝ) ^ d / cLow := by
        rw [one_le_div hcLow_pos]
        exact hcLow.trans ((pow_le_one₀ (by norm_num) (by norm_num)).trans
          (one_le_pow₀ (by norm_num)))
      dsimp [C_len]; nlinarith
    have hC_len_pos : 0 < C_len := lt_of_lt_of_le zero_lt_one hC_len_ge
    have hC_len_ub : C_len ≤ Klog * (T : ℝ) ^ (1 / 2 : ℝ) := by
      have hlog_rt : Real.log (4 * (T : ℝ) ^ 3) ≤ 8 * (T : ℝ) ^ (1 / 2 : ℝ) := by
        have hlogT_rt := log_le_rpow_half_mul_two hT_pos
        have hT_rt : 1 ≤ (T : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hT_ge1 (by norm_num)
        have hlog4_le : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          push_cast; linarith
        rw [Real.log_mul (by norm_num) (pow_pos hT_pos 3).ne', Real.log_pow]
        push_cast; linarith
      dsimp [C_len, Klog]
      calc 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
          ≤ 24 * (8 * (T : ℝ) ^ (1 / 2 : ℝ)) * ((3 : ℝ) ^ d / cLow) := by gcongr
        _ = 192 * ((3 : ℝ) ^ d / cLow) * (T : ℝ) ^ (1 / 2 : ℝ) := by ring
    let U : ℝ := (T : ℝ) / (4 * C_len)
    have hU_ge_thresh : threshU ≤ U := by
      have hT_rt_ge : 4 * Klog * threshU ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (4 * Klog * threshU) ^ 2 ≤ (T : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hT_small)
        have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hnn : 0 ≤ 4 * Klog * threshU := by positivity
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hnn,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have hT_split : (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hT_pos]; norm_num
      have hT_rt_pos : 0 < (T : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT_pos _
      calc threshU = (4 * Klog * (T : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
              ((4 * Klog * threshU) * (T : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [hKlog_pos.ne', hT_rt_pos.ne']
        _ ≤ (4 * Klog * (T : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
              ((T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = (T : ℝ) / (4 * (Klog * (T : ℝ) ^ (1 / 2 : ℝ))) := by rw [← hT_split]; ring
        _ ≤ (T : ℝ) / (4 * C_len) := by gcongr
    have hU_ge1 : 1 ≤ U := (Real.one_le_rpow (le_max_left _ _) (by positivity)).trans hU_ge_thresh
    have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
    have hU_le_T : U ≤ T := div_le_self hT_pos.le (by linarith)
    have hbase_cond : (4 : ℝ) ^ D ≤ U ^ (1 - γ) := by
      have hpow1 : (4 : ℝ) ^ D ≤ threshU ^ (1 - gMax d β) := by
        dsimp [threshU, D]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m_pos.ne', Real.rpow_one]
        exact le_max_right _ _
      have hpow2 := Real.rpow_le_rpow (by positivity) hU_ge_thresh h1m_pos.le
      have hpow3 : U ^ (1 - gMax d β) ≤ U ^ (1 - γ) :=
        Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith [hγ_mem.2])
      exact hpow1.trans (hpow2.trans hpow3)
    classical
    let goodKs := (Finset.Icc 2 M).filter fun k ↦ (4 : ℝ) ^ D ≤ U ^ ((1 - γ) * γ ^ (k - 2))
    have h2_mem : 2 ∈ goodKs := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, by simpa using hbase_cond⟩
    let M₁ : ℕ := goodKs.sup id
    have hM1_mem : M₁ ∈ goodKs := by
      rcases Finset.exists_mem_eq_sup goodKs ⟨2, h2_mem⟩ id with ⟨k, hk_mem, hk_eq⟩
      change M₁ = k at hk_eq; rwa [hk_eq]
    have hM1_2 : 2 ≤ M₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM1_mem).1).1
    have hM1_M : M₁ ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM1_mem).1).2
    have hM1_cond : (4 : ℝ) ^ D ≤ U ^ ((1 - γ) * γ ^ (M₁ - 2)) := (Finset.mem_filter.mp hM1_mem).2
    have hM1_succ_fail : M₁ < M → U ^ ((1 - γ) * γ ^ (M₁ - 1)) < (4 : ℝ) ^ D := fun hlt ↦ by
      by_contra hge; push Not at hge
      have hmem' : M₁ + 1 ∈ goodKs := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hlt⟩, by simpa [Nat.add_sub_cancel] using hge⟩
      have hle := Finset.le_sup (f := id) hmem'
      change M₁ + 1 ≤ M₁ at hle; omega
    let h₁ : ℝ := hFun M₁ γ
    have hh1_ge : 1 - γ ≤ h₁ := by
      dsimp [h₁]; rw [hFun_def]
      exact le_div_self h1γ_pos.le (sub_pos.mpr (pow_lt_one₀ hγ_pos.le hγ_lt1 (by omega)))
        (by linarith [pow_pos hγ_pos M₁])
    have hh1_pos : 0 < h₁ := lt_of_lt_of_le h1γ_pos hh1_ge
    let B : ℝ := U ^ h₁
    have hB_ge1 : 1 ≤ B := Real.one_le_rpow hU_ge1 hh1_pos.le
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    have hB_pow_ge : ∀ l ≤ M₁ - 2, (4 : ℝ) ^ D ≤ B ^ (γ ^ l) := fun l hl ↦ by
      have hpow_γ : γ ^ (M₁ - 2) ≤ γ ^ l := pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le hl
      have hexp : (1 - γ) * γ ^ (M₁ - 2) ≤ h₁ * γ ^ l :=
        mul_le_mul hh1_ge hpow_γ (pow_nonneg hγ_pos.le _) hh1_pos.le
      calc (4 : ℝ) ^ D ≤ U ^ ((1 - γ) * γ ^ (M₁ - 2)) := hM1_cond
        _ ≤ U ^ (h₁ * γ ^ l) := Real.rpow_le_rpow_of_exponent_le hU_ge1 hexp
        _ = B ^ (γ ^ l) := by dsimp [B]; rw [← Real.rpow_mul hU_pos.le]
    have hB_pow_ge4 : ∀ l ≤ M₁ - 2, (4 : ℝ) ≤ B ^ (γ ^ l) := fun l hl ↦ by
      have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ D := by
        calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
          _ ≤ (4 : ℝ) ^ D := Real.rpow_le_rpow_of_exponent_le (by norm_num) hD_ge1
      exact h4_le.trans (hB_pow_ge l hl)
    let N_target : ℕ → ℝ := fun i ↦ B ^ (((1 - γ ^ i) / (1 - γ)) / D)
    have hN_pos : ∀ i, 0 < N_target i := fun i ↦ Real.rpow_pos_of_pos hB_pos _
    let recN := oracleRecN M₁ N_target
    let g : ℕ → ℕ := fun l ↦
      if l < M₁ - 1 then Nat.floor (N_target (l + 1) / (recN l : ℝ)) else 1
    have hrec_eq : ∀ i, gridSideCount g i = recN i := fun i ↦ by
      induction i with
      | zero => rw [gridSideCount_zero]; dsimp [recN]; rw [oracleRecN]
      | succ l ih =>
        rw [gridSideCount_succ, ih]; dsimp [recN, g]; rw [oracleRecN]
        split_ifs <;> [rfl; simp]
    have hinv := oracleRecN_invariants hB_pos hγ_pos hγ_lt1 hD_pos hB_pow_ge
    have hNt_pow : ∀ i, (N_target i) ^ D = B ^ ((1 - γ ^ i) / (1 - γ)) := fun i ↦ by
      dsimp [N_target]; rw [← Real.rpow_mul hB_pos.le, div_mul_cancel₀ _ hD_pos.ne']
    have hNt_neg_pow : ∀ i, (N_target i) ^ (-D) = B ^ (-((1 - γ ^ i) / (1 - γ))) := fun i ↦ by
      rw [Real.rpow_neg (hN_pos i).le, hNt_pow, ← Real.rpow_neg hB_pos.le]
    have hg_ge4 : ∀ l < M₁ - 1, 4 ≤ g l := fun l hl ↦ by
      have hrec_pos : (0 : ℝ) < (recN l : ℝ) := Nat.cast_pos.mpr (hinv l (by omega)).2.2.1
      have hhi := (hinv l (by omega)).2.1
      dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      have hdiv : 4 ≤ N_target (l + 1) / N_target l := by
        have hdiff : ((1 - γ ^ (l + 1)) / (1 - γ)) / D -
            ((1 - γ ^ l) / (1 - γ)) / D = γ ^ l / D := by
          rw [pow_succ]; field_simp [h1γ_pos.ne']; ring
        have hd1 : N_target (l + 1) / N_target l = (B ^ (γ ^ l)) ^ (1 / D) := by
          dsimp [N_target]
          rw [← Real.rpow_sub hB_pos, hdiff, div_eq_mul_one_div, Real.rpow_mul hB_pos.le]
        rw [hd1]
        have hp := Real.rpow_le_rpow (by positivity) (hB_pow_ge l (by omega))
          (by positivity : (0 : ℝ) ≤ 1 / D)
        rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hD_pos.ne', Real.rpow_one] at hp
      exact Nat.le_floor (hdiv.trans (div_le_div_of_nonneg_left (hN_pos _).le hrec_pos hhi))
    have hg1 : ∀ l, 1 ≤ g l := fun l ↦ by
      by_cases hl : l < M₁ - 1
      · exact le_trans (by norm_num) (hg_ge4 l hl)
      · dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
    have hg2 : ∀ l, l < M₁ - 1 → 2 ≤ g l := fun l hl ↦ le_trans (by norm_num) (hg_ge4 l hl)
    have hbw_bounds : ∀ i ≤ M₁ - 1, (binWidth g i) ^ D ≤ (2 : ℝ) ^ D * (N_target i) ^ (-D) :=
      fun i hi ↦ binWidth_oracle_pow_le hg1 hD_pos.le hrec_eq hN_pos
        (fun k hk ↦ ⟨(hinv k hk).1, (hinv k hk).2.2.1⟩) hi
    let Δ : ℕ → ℕ := fun i ↦ Nat.ceil (C_len * (binWidth g i) ^ (-D))
    have hΔ_ge1 : ∀ i, 1 ≤ Δ i := fun i ↦ Nat.ceil_pos.mpr
      (mul_pos hC_len_pos (Real.rpow_pos_of_pos (binWidth_pos hg1 i) _))
    let tGrid₁ : ℕ → ℕ :=
      fun k ↦ if k = 0 then 0 else if k < M₁ then ∑ i ∈ Finset.Icc 1 k, Δ i else T
    have ha_last_le : B ^ ((1 - γ ^ (M₁ - 1)) / (1 - γ)) ≤ U := by
      dsimp [B]; rw [← Real.rpow_mul hU_pos.le]
      exact (Real.rpow_le_rpow_of_exponent_le hU_ge1
        (hFun_M_sub_le_one hM1_2 hγ_pos hγ_lt1)).trans_eq (Real.rpow_one U)
    have hΔ_sum_lt : ∑ i ∈ Finset.Icc 1 (M₁ - 1), Δ i < T :=
      oracle_delta_sum_lt hM1_2 hC_len_ge hC_len_pos hU_ge1 rfl hB_pos hγ_pos hγ_lt1 hD_ge1
        hB_pow_ge4 (fun _ ↦ rfl) hrec_eq (fun k hk ↦ ⟨(hinv k hk).2.1, (hinv k hk).2.2.2⟩)
        ha_last_le
    have hv₁ : IsValidBatchGrid M₁ T tGrid₁ := isValidBatchGrid_oracle hM1_2 Δ hΔ_ge1 hΔ_sum_lt
    have htGrid₁_sub : ∀ i ∈ Finset.Icc 1 (M₁ - 1), tGrid₁ i - tGrid₁ (i - 1) = Δ i := fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiM : i < M₁ := by have := (Finset.mem_Icc.mp hi).2; omega
      rcases eq_or_lt_of_le hi1 with rfl | _
      · simp [tGrid₁, hiM]
      · simp only [tGrid₁, show i ≠ 0 by omega, show i - 1 ≠ 0 by omega, hiM,
          show i - 1 < M₁ by omega, ↓reduceIte]
        have hins : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp; omega)]; omega
    obtain ⟨tGrid₂, hv₂, hsub⟩ := exists_validBatchGrid_refinement (by omega) hM1_M hMT hv₁
    let pol₁ := roBINPolicy β L d M₁ T g hg1 tGrid₁ (roBINMinCount β T g)
    let pol := refinePolicy (M₂ := M) pol₁ tGrid₁ tGrid₂
    refine ⟨pol, isFixedGrid_refinePolicy pol₁ tGrid₁ tGrid₂, fun P hP ↦ ?_⟩
    have href : expectedRegret P pol = expectedRegret P pol₁ :=
      expectedRegret_refinePolicy P pol₁
        (roBINPolicy_nextEnd β L d M₁ T g hg1 tGrid₁ (roBINMinCount β T g)) hv₁ hv₂ hsub
    have hreg := lem_basedb_regret_finite hT1 (by omega) hP hα_top hα_le hg1 hg2 hv₁
      (fun r _ ↦ two_le_roBINMinCount β T g r) (fun b _ ↦ roBINMinCount_rate_le hT1 hg1 b)
      (fun b hb ↦ by
        rw [htGrid₁_sub b hb]
        have hmax := max_roBINMinCount_le hβ0 hT1 hg1 b
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2))
          (mul_nonneg (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) d) hcLow_pos.le)
            (Real.rpow_nonneg (binWidth_nonneg g b) (-(d : ℝ))))
        have hpow : (binWidth g b) ^ (-(2 * β)) * (binWidth g b) ^ (-(d : ℝ)) =
            (binWidth g b) ^ (-D) := by
          rw [← Real.rpow_add (binWidth_pos hg1 b)]; dsimp [D]; congr 1; ring
        have hfin : 2 * (12 * Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β))) *
            ((3 : ℝ) ^ d / cLow * (binWidth g b) ^ (-(d : ℝ))) =
            C_len * (binWidth g b) ^ (-D) := by
          dsimp [C_len]; rw [← hpow]; ring
        have hceil : C_len * (binWidth g b) ^ (-D) ≤ (Δ b : ℝ) := by
          dsimp [Δ]; exact Nat.le_ceil _
        calc 2 * max (roBINMinCount β T g b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
              ((3 : ℝ) ^ d / cLow) * (binWidth g b) ^ (-(d : ℝ))
            = 2 * max (roBINMinCount β T g b : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
                ((3 : ℝ) ^ d / cLow * (binWidth g b) ^ (-(d : ℝ))) := by ring
          _ ≤ 2 * (12 * Real.log (4 * (T : ℝ) ^ 3) * (binWidth g b) ^ (-(2 * β))) *
                ((3 : ℝ) ^ d / cLow * (binWidth g b) ^ (-(d : ℝ))) := hmul
          _ = C_len * (binWidth g b) ^ (-D) := hfin
          _ ≤ (Δ b : ℝ) := hceil)
    have hU_diff : U ^ (h₁ - hFun M γ) ≤ Kdiff :=
      oracle_U_diff_le_Kdiff hM1_2 hM1_M hU_ge1 hγ_pos hγ_mem.2 hgMax_lt (fun _ _ ↦ trivial)
        hD_pos.le hM1_succ_fail
    have hClen_log : C_len ≤ Clen_coef * Real.log T := by
      have := log_four_mul_cube_le_five_mul_log hT2
      dsimp [C_len, Clen_coef]
      calc 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow)
          ≤ 24 * (5 * Real.log T) * ((3 : ℝ) ^ d / cLow) := by gcongr
        _ = 120 * ((3 : ℝ) ^ d / cLow) * Real.log T := by ring
    have hCB_le : C_len * B ≤ Clen_coef * Kdiff * Real.log T * (T : ℝ) ^ hFun M γ := by
      have hB_le : B ≤ Kdiff * (T : ℝ) ^ hFun M γ := by
        dsimp [B]
        calc U ^ h₁ = U ^ hFun M γ * U ^ (h₁ - hFun M γ) := by
              rw [← Real.rpow_add hU_pos, add_sub_cancel]
          _ ≤ (T : ℝ) ^ hFun M γ * Kdiff :=
              mul_le_mul (Real.rpow_le_rpow hU_pos.le hU_le_T hh_nonneg) hU_diff
                (Real.rpow_nonneg hU_pos.le _) (Real.rpow_nonneg hT_pos.le _)
          _ = Kdiff * (T : ℝ) ^ hFun M γ := mul_comm _ _
      calc C_len * B ≤ (Clen_coef * Real.log T) * (Kdiff * (T : ℝ) ^ hFun M γ) :=
            mul_le_mul hClen_log hB_le hB_pos.le (by positivity)
        _ = Clen_coef * Kdiff * Real.log T * (T : ℝ) ^ hFun M γ := by ring
    have h1_le_term : 1 ≤ (1 / Real.log 2) * Real.log T * (T : ℝ) ^ hFun M γ := by
      have hlog_div : 1 ≤ (1 / Real.log 2) * Real.log T := by
        rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlogT_ge
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ((1 / Real.log 2) * Real.log T) * (T : ℝ) ^ hFun M γ :=
            mul_le_mul hlog_div (hor_eq ▸ hTh_ge1) zero_le_one (by positivity)
    have ht1_bnd : (tGrid₁ 1 : ℝ) ≤
        (1 / Real.log 2 + Clen_coef * Kdiff) * Real.log T * (T : ℝ) ^ hFun M γ := by
      rw [show (tGrid₁ 1 : ℝ) = (Δ 1 : ℝ) by simp [tGrid₁, show (1 : ℕ) < M₁ by omega]]
      have hceil : (Δ 1 : ℝ) ≤ 1 + C_len * (binWidth g 1) ^ (-D) := by
        dsimp [Δ]
        exact (Nat.ceil_lt_add_one (mul_nonneg hC_len_pos.le
          (Real.rpow_nonneg (binWidth_nonneg g 1) _))).le.trans (by linarith)
      have hbw1 : (binWidth g 1) ^ (-D) ≤ B := by
        have hinv1 := (hinv 1 (by omega)).2.1
        rw [binWidth_def, hrec_eq, Real.inv_rpow (Nat.cast_nonneg _),
          Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
        calc (recN 1 : ℝ) ^ D ≤ (N_target 1) ^ D :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hinv1 hD_pos.le
          _ = B := by rw [hNt_pow]; simp [h1γ_pos.ne']
      calc (Δ 1 : ℝ) ≤ 1 + C_len * B := hceil.trans (by gcongr)
        _ ≤ (1 / Real.log 2) * Real.log T * (T : ℝ) ^ hFun M γ +
              Clen_coef * Kdiff * Real.log T * (T : ℝ) ^ hFun M γ := add_le_add h1_le_term hCB_le
        _ = (1 / Real.log 2 + Clen_coef * Kdiff) * Real.log T * (T : ℝ) ^ hFun M γ := by ring
    have hexp_γ : β * (1 + α.toReal) = γ * D := by
      dsimp [γ, D]; rw [batchGamma_def]; field_simp [hD_pos.ne']; ring
    have hbatch_mid : ∀ i ∈ Finset.Icc 2 (M₁ - 1),
        ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) ≤
          2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) *
            Real.log T * (T : ℝ) ^ hFun M γ :=
      fun i hi ↦ by
        have hi_mem : i ∈ Finset.Icc 1 (M₁ - 1) :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩
        rw [htGrid₁_sub i hi_mem, hexp_γ]
        have hΔ_ub : (Δ i : ℝ) ≤ 1 + C_len * B ^ ((1 - γ ^ i) / (1 - γ)) := by
          have hceil : (Δ i : ℝ) ≤ 1 + C_len * (binWidth g i) ^ (-D) := by
            dsimp [Δ]
            exact (Nat.ceil_lt_add_one (mul_nonneg hC_len_pos.le
              (Real.rpow_nonneg (binWidth_nonneg g i) _))).le.trans (by linarith)
          have hbw_i : (binWidth g i) ^ (-D) ≤ B ^ ((1 - γ ^ i) / (1 - γ)) := by
            have hinv_i := (hinv i (Finset.mem_Icc.mp hi).2).2.1
            rw [binWidth_def, hrec_eq, Real.inv_rpow (Nat.cast_nonneg _),
              Real.rpow_neg (Nat.cast_nonneg _), inv_inv]
            calc (recN i : ℝ) ^ D ≤ (N_target i) ^ D :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hinv_i hD_pos.le
              _ = B ^ ((1 - γ ^ i) / (1 - γ)) := hNt_pow i
          exact hceil.trans (by gcongr)
        have h1_le_B : 1 ≤ C_len * B ^ ((1 - γ ^ i) / (1 - γ)) := by
          have hBp : 1 ≤ B ^ ((1 - γ ^ i) / (1 - γ)) := Real.one_le_rpow hB_ge1
            (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hγ_pos.le hγ_lt1.le)) h1γ_pos.le)
          exact (one_mul (1 : ℝ)).symm.trans_le
            (mul_le_mul hC_len_ge hBp zero_le_one hC_len_pos.le)
        have hw_prev : (binWidth g (i - 1)) ^ (γ * D) ≤
            (2 : ℝ) ^ D * B ^ (-(γ * ((1 - γ ^ (i - 1)) / (1 - γ)))) := by
          have hbw_i1 := hbw_bounds (i - 1) (by have := (Finset.mem_Icc.mp hi).2; omega)
          have hpow_le : (binWidth g (i - 1)) ^ (γ * D) ≤ ((binWidth g (i - 1)) ^ D) ^ γ := by
            rw [← Real.rpow_mul (binWidth_nonneg g (i - 1)), mul_comm]
          have hle2 := Real.rpow_le_rpow (Real.rpow_nonneg (binWidth_nonneg g _) _) hbw_i1 hγ_pos.le
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hN_pos _).le _),
            hNt_neg_pow, ← Real.rpow_mul hB_pos.le] at hle2
          have h2γ : ((2 : ℝ) ^ D) ^ γ ≤ (2 : ℝ) ^ D := by
            rw [← Real.rpow_mul (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_of_le_one_right hD_pos.le hγ_lt1.le)
          have hrew : -((1 - γ ^ (i - 1)) / (1 - γ)) * γ =
              -(γ * ((1 - γ ^ (i - 1)) / (1 - γ))) := by ring
          rw [hrew] at hle2
          exact hpow_le.trans
            (hle2.trans (mul_le_mul_of_nonneg_right h2γ (Real.rpow_nonneg hB_pos.le _)))
        have hprod_B : B ^ ((1 - γ ^ i) / (1 - γ)) * B ^ (-(γ * ((1 - γ ^ (i - 1)) / (1 - γ)))) =
            B := by
          rw [← Real.rpow_add hB_pos]
          have hexp : (1 - γ ^ i) / (1 - γ) + -(γ * ((1 - γ ^ (i - 1)) / (1 - γ))) = 1 := by
            have hpow_i : γ ^ i = γ ^ (i - 1) * γ := by
              rw [← pow_succ, Nat.sub_add_cancel (by have := (Finset.mem_Icc.mp hi).1; omega)]
            rw [hpow_i]
            field_simp [h1γ_pos.ne']; ring
          rw [hexp, Real.rpow_one]
        calc (Δ i : ℝ) * (binWidth g (i - 1)) ^ (γ * D)
            ≤ (2 * (C_len * B ^ ((1 - γ ^ i) / (1 - γ)))) *
                ((2 : ℝ) ^ D * B ^ (-(γ * ((1 - γ ^ (i - 1)) / (1 - γ))))) :=
              mul_le_mul (by linarith) hw_prev
                (Real.rpow_nonneg (binWidth_nonneg g _) _) (by positivity)
          _ = 2 * (2 : ℝ) ^ D * (C_len * B) := by
              calc _ = 2 * (2 : ℝ) ^ D * (C_len * (B ^ ((1 - γ ^ i) / (1 - γ)) *
                    B ^ (-(γ * ((1 - γ ^ (i - 1)) / (1 - γ)))))) := by ring
                _ = _ := by rw [hprod_B]
          _ ≤ 2 * (2 : ℝ) ^ D *
                ((1 / Real.log 2 + Clen_coef * Kdiff) * Real.log T * (T : ℝ) ^ hFun M γ) := by
              refine mul_le_mul_of_nonneg_left (hCB_le.trans ?_) (by positivity)
              have h0 : 0 ≤ (1 / Real.log 2) * Real.log T * (T : ℝ) ^ hFun M γ := by positivity
              calc Clen_coef * Kdiff * Real.log T * (T : ℝ) ^ hFun M γ
                  ≤ (1 / Real.log 2) * Real.log T * (T : ℝ) ^ hFun M γ +
                      Clen_coef * Kdiff * Real.log T * (T : ℝ) ^ hFun M γ := by linarith
                _ = (1 / Real.log 2 + Clen_coef * Kdiff) * Real.log T * (T : ℝ) ^ hFun M γ := by
                      ring
          _ = _ := by ring
    have hbatch_last : ((tGrid₁ M₁ - tGrid₁ (M₁ - 1) : ℕ) : ℝ) *
          (binWidth g (M₁ - 1)) ^ (β * (1 + α.toReal)) ≤
        (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef * Real.log T * (T : ℝ) ^ hFun M γ := by
      rw [hexp_γ]
      have hbw_last : (binWidth g (M₁ - 1)) ^ D ≤
          (2 : ℝ) ^ D * ((U ^ hFun M₁ γ) ^ (((1 - γ ^ (M₁ - 1)) / (1 - γ)) / D)) ^ (-D) := by
        dsimp only [N_target, B, h₁] at hbw_bounds
        exact hbw_bounds (M₁ - 1) le_rfl
      have hU_eq : U = (T : ℝ) / (4 * C_len) := rfl
      exact oracle_last_batch_bound hM1_2 hM1_M hC_len_pos hClen_log hT_pos hU_eq hU_ge1 hγ_pos
        hγ_lt1 hD_pos hU_diff hC_len_ge (by simp [tGrid₁, show M₁ ≠ 0 by omega]) hbw_last
    have hsum_batches : ∑ i ∈ Finset.Icc 2 M₁,
        ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) ≤
        (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) * (M : ℝ) +
          (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef) * Real.log T * (T : ℝ) ^ hFun M γ := by
      have hins : Finset.Icc 2 M₁ = insert M₁ (Finset.Icc 2 (M₁ - 1)) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp; omega)]
      have hmid : ∑ i ∈ Finset.Icc 2 (M₁ - 1),
          ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) ≤
          (M : ℝ) * (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) *
            Real.log T * (T : ℝ) ^ hFun M γ) := by
        have hcard : ((Finset.Icc 2 (M₁ - 1)).card : ℝ) ≤ M := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : M₁ - 1 + 1 - 2 ≤ M)
        calc _ ≤ ∑ _i ∈ Finset.Icc 2 (M₁ - 1),
                (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) *
                  Real.log T * (T : ℝ) ^ hFun M γ) := Finset.sum_le_sum hbatch_mid
          _ = ((Finset.Icc 2 (M₁ - 1)).card : ℝ) * _ := by simp [nsmul_eq_mul]
          _ ≤ (M : ℝ) * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hCbuf_le :
        max D₀ (δ₀ ^ (-(d : ℝ) / β)) * (roBINBufferConst β L d) ^ (1 + α.toReal) ≤ Cbuf :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbuf_ge1 (by linarith))
        (le_trans hD₀.le (le_max_left _ _))
    have hM_mul : (1 : ℝ) ≤ M := by linarith
    calc expectedRegret P pol
        = expectedRegret P pol₁ := href
      _ ≤ 2 * (tGrid₁ 1 : ℝ) + Cbuf * ∑ i ∈ Finset.Icc 2 M₁,
            ((tGrid₁ i - tGrid₁ (i - 1) : ℕ) : ℝ) * (binWidth g (i - 1)) ^ (β * (1 + α.toReal)) :=
          hreg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCbuf_le
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (binWidth_nonneg g _) _))))
      _ ≤ 2 * ((1 / Real.log 2 + Clen_coef * Kdiff) * Real.log T * (T : ℝ) ^ hFun M γ) +
            Cbuf * ((2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) *
              (M : ℝ) + (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef) *
              Real.log T * (T : ℝ) ^ hFun M γ) := by gcongr
      _ ≤ 2 * (1 / Real.log 2 + Clen_coef * Kdiff) * ((M : ℝ) * Real.log T * (T : ℝ) ^ hFun M γ) +
            Cbuf * (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) +
              (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef) *
              ((M : ℝ) * Real.log T * (T : ℝ) ^ hFun M γ) := by
          have h1 : 2 * ((1 / Real.log 2 + Clen_coef * Kdiff) * Real.log T * (T : ℝ) ^ hFun M γ) ≤
              2 * (1 / Real.log 2 + Clen_coef * Kdiff) *
                ((M : ℝ) * Real.log T * (T : ℝ) ^ hFun M γ) := by
            calc _ = 2 * (1 / Real.log 2 + Clen_coef * Kdiff) *
                    (1 * Real.log T * (T : ℝ) ^ hFun M γ) := by ring
              _ ≤ _ := by gcongr
          have h2 : (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef ≤
              (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef * (M : ℝ) :=
            le_mul_of_one_le_right (by positivity) hM_mul
          have h3 : (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) *
                (M : ℝ) + (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef) *
                Real.log T * (T : ℝ) ^ hFun M γ ≤
              (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) +
                (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef) *
                ((M : ℝ) * Real.log T * (T : ℝ) ^ hFun M γ) := by
            calc _ ≤ (2 * (2 : ℝ) ^ D * (1 / Real.log 2 + Clen_coef * Kdiff) *
                      (M : ℝ) + (2 : ℝ) ^ D * Kdiff * 4 * Clen_coef * (M : ℝ)) *
                    Real.log T * (T : ℝ) ^ hFun M γ := by gcongr
              _ = _ := by ring
          linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Cbuf)]
      _ = c_big * (M : ℝ) * Real.log T * (T : ℝ) ^ hFun M γ := by dsimp [c_big, D]; ring
      _ ≤ c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
          rw [hor_eq]; gcongr; exact le_max_right _ _

/-- **Finite-margin (`α ≤ d / β`) oracle minimax upper bound**:
`oracleRegret ≤ c₂ * M * (log T) * T^{h_M(α)}` for ALL `2 ≤ M ≤ T`, `2 ≤ T`, and ALL
`α ≤ d / β`, with `c₂ > 0` independent of `M`, `T`, and `α`. -/
theorem proposition_oracle_rate_finite_upper {d : ℕ} (hd : 1 ≤ d)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (M T : ℕ) (α : ℝ≥0∞), 2 ≤ M → M ≤ T → 2 ≤ T → α ≠ ⊤ → α.toReal ≤ (d : ℝ) / β →
        oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤
          c₂ * (M : ℝ) * Real.log T * (T : ℝ) ^ oracleExponent d M β α := by
  obtain ⟨c₂, hc₂, hpol⟩ := proposition_oracle_rate_finite_policy hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀
  refine ⟨c₂, hc₂, fun M T α hM hMT hT2 hα hα_le ↦ ?_⟩
  obtain ⟨pol, _, hreg⟩ := hpol M T α hM hMT hT2 hα hα_le
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  exact oracleRegret_le_of_policy pol
    (mul_nonneg (mul_nonneg (mul_nonneg hc₂.le (Nat.cast_nonneg M)) hlog_nn)
      (Real.rpow_nonneg (Nat.cast_nonneg T) _)) hreg

end FiniteOracleUpper

end Papers.arxiv_2511_03708
