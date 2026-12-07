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

public import PaperLib.MeasureTheory.Group.TranslationOverlap
public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import Papers.arxiv_2511_03708.CoinModel.ChiSqTV
public import Papers.arxiv_2511_03708.LowerBound.PrefixTV
public import Papers.arxiv_2511_03708.Variational.Precondition

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Hard-Instance Lower-Bound Schedule and Coin-Model Thresholds

Constructs the hard-instance schedule (`lowerCut`, `lowerTargetInvWidth`, `lowerSubdiv`,
`lowerStripeLayout`, `lowerSubsetCard`) and non-asymptotic large-horizon condition
`LowerHorizonCond`, and verifies the single-bin TV bound (`sqrt_lowerCut_mul_cellWidth_pow_le`)
and coin-model chi-square/TV thresholds (`lowerCoinSmall_le_one`, `lowerCoinTV_le`,
`lowerCoinQuad_le`).

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 5.2
- Section 5.3 Step 3 (`Lemma 2` corollary, `main.tex:1439–1442`) and Step 4 thresholds.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Data-processing and product-measure TV helpers -/

section TVHelpers

/-- Data-processing inequality for normalized total-variation distance under Markov kernels. -/
theorem probTvDist_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ ν : Measure α) :
    probTvDist (μ.bind κ) (ν.bind κ) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_bind_le κ μ ν) (by norm_num)

/-- Total variation between product measures with a shared probability left factor is bounded by
the total variation between the right factors (`[SFinite μ] [SFinite ν]` avoids Mathlib's
zero-product convention on non-`SFinite` measures). -/
theorem probTvDist_prod_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (μ ν : Measure β) [SFinite μ] [SFinite ν] :
    probTvDist (ρ.prod μ) (ρ.prod ν) ≤ probTvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · rcases hfin with ⟨_, _⟩
    let κ : Kernel β (α × β) := Kernel.const β ρ ×ₖ Kernel.id
    have hbind (η : Measure β) [IsFiniteMeasure η] : η.bind κ = ρ.prod η := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      calc (η.bind κ) (s ×ˢ t)
          = ∫⁻ b, κ b (s ×ˢ t) ∂η := Measure.bind_apply (hs.prod ht) κ.measurable.aemeasurable
        _ = ∫⁻ b, ρ s * t.indicator (1 : β → ℝ≥0∞) b ∂η := by
            refine lintegral_congr fun b ↦ ?_
            dsimp only [κ]
            rw [Kernel.prod_apply_prod, Kernel.const_apply, Kernel.id_apply,
              Measure.dirac_apply' _ ht]
        _ = ρ s * ∫⁻ b, t.indicator (1 : β → ℝ≥0∞) b ∂η :=
            lintegral_const_mul _ (Measurable.indicator measurable_const ht)
        _ = ρ s * η t := by rw [lintegral_indicator_one ht]
    rw [← hbind μ, ← hbind ν]
    exact probTvDist_bind_le κ μ ν
  · have hnot : ¬ (IsFiniteMeasure (ρ.prod μ) ∧ IsFiniteMeasure (ρ.prod ν)) := by
      rintro ⟨h1, h2⟩
      apply hfin
      refine ⟨⟨?_⟩, ⟨?_⟩⟩
      · have h := h1.measure_univ_lt_top
        rwa [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h
      · have h := h2.measure_univ_lt_top
        rwa [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h
    rw [probTvDist_def, probTvDist_def, tvDist_of_not_isFiniteMeasure hnot,
      tvDist_of_not_isFiniteMeasure hfin]

end TVHelpers

/-! ### Variational gap lower bound -/

section VariationalGap

/-- Every consecutive optimal-grid gap `u_{k+1}^\star - u_k^\star` (`k < M`) is at least
`optExpStd d M β`. -/
theorem optExpStd_le_optGridGap {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {k : ℕ} (hk : k < M) :
    optExpStd d M β ≤ optGridGap d M β k := by
  rw [optGridGap_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [uExt_zero, sub_zero, zero_add, uExt_optGridStd_one hd hM hβ0]
  · let idx : Fin M := ⟨k, hk⟩
    have hidx1 : 1 ≤ idx.val := hk1
    have hrec := uExt_optGridStd_succ_eq_eval_optGammaSeq hd hM hβ0 hidx1
    change uExt M (optGridStd d M β) (k + 1) =
      optExpStd d M β + optGammaSeq d M β idx * uExt M (optGridStd d M β) k +
        hFun M (optGammaSeq d M β idx) at hrec
    set γ : ℝ := optGammaSeq d M β idx
    have hγ_mem : γ ∈ gammaInterval d β := optGammaSeq_mem_gammaInterval hd (by omega) hβ0 idx
    have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 hγ_mem
    have h1g_pos : 0 < 1 - γ := sub_pos.mpr hγ_Ioo.2
    have hpow_lt : γ ^ M < 1 := pow_lt_one₀ hγ_Ioo.1.le hγ_Ioo.2 (by omega)
    have hden_pos : 0 < 1 - γ ^ M := sub_pos.mpr hpow_lt
    have hden_le : 1 - γ ^ M ≤ 1 := sub_le_self 1 (pow_nonneg hγ_Ioo.1.le M)
    have hh_ge : 1 - γ ≤ hFun M γ := by
      rw [hFun_def]
      calc 1 - γ = (1 - γ) / 1 := (div_one _).symm
        _ ≤ (1 - γ) / (1 - γ ^ M) := div_le_div_of_nonneg_left h1g_pos.le hden_pos hden_le
    have huk_le : uExt M (optGridStd d M β) k ≤ 1 := by
      have hk1' : k - 1 < M - 1 := by omega
      have hu_mem := (mem_uGrid_iff.mp (optGridStd_mem_uGrid hd (by omega) hβ0)).2 ⟨k - 1, hk1'⟩
      have heq : uExt M (optGridStd d M β) k = optGridStd d M β ⟨k - 1, hk1'⟩ := by
        simpa [show k - 1 + 1 = k by omega] using
          uExt_succ (optGridStd d M β) ⟨k - 1, hk1'⟩
      rw [heq]
      exact hu_mem.2
    have hmul_le : (1 - γ) * uExt M (optGridStd d M β) k ≤ 1 - γ :=
      mul_le_of_le_one_right h1g_pos.le huk_le
    linarith

end VariationalGap

/-! ### Hard-instance schedule and large-`T` threshold bounds -/

section HardInstanceSchedule

/-- Sample-size schedule `T_k = ⌈T^{u_k^\star}⌉` (`k < M`) with `T_0 = 0` and `T_k = T` for
`M ≤ k`. -/
noncomputable def lowerCut (d M T : ℕ) (β : ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k < M then Nat.ceil ((T : ℝ) ^ uExt M (optGridStd d M β) k) else T

/-- Definitional formula for `lowerCut`. -/
theorem lowerCut_def (d M T : ℕ) (β : ℝ) (k : ℕ) :
    lowerCut d M T β k =
      if k = 0 then 0
      else if k < M then Nat.ceil ((T : ℝ) ^ uExt M (optGridStd d M β) k) else T := by rfl

@[simp, grind =]
theorem lowerCut_zero (d M T : ℕ) (β : ℝ) : lowerCut d M T β 0 = 0 := by
  simp [lowerCut_def]

theorem lowerCut_of_ge {d M T : ℕ} (hM : 1 ≤ M) (β : ℝ) {k : ℕ} (hk : M ≤ k) :
    lowerCut d M T β k = T := by
  rw [lowerCut_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

@[simp, grind =]
theorem lowerCut_M {d M T : ℕ} (hM : 1 ≤ M) (β : ℝ) : lowerCut d M T β M = T :=
  lowerCut_of_ge hM β le_rfl

/-- Target inverse cell width `16 * (M^5 * T^{u_m^\star})^{1 / (2β + d)}`. -/
noncomputable def lowerTargetInvWidth (d M T : ℕ) (β : ℝ) (m : Fin M) : ℝ :=
  16 * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M (optGridStd d M β) m.val) ^ (1 / (2 * β + (d : ℝ)))

theorem lowerTargetInvWidth_def (d M T : ℕ) (β : ℝ) (m : Fin M) :
    lowerTargetInvWidth d M T β m =
      16 * ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M (optGridStd d M β) m.val) ^
        (1 / (2 * β + (d : ℝ))) := by rfl

/-- Stripe subdivision count `z_m` (`1` at `m = 0`, `⌈lowerTargetInvWidth / (2(M-1))⌉` for
`1 ≤ m`). -/
noncomputable def lowerSubdiv (d M T : ℕ) (β : ℝ) (m : Fin M) : ℕ :=
  if m.val = 0 then 1
  else max 1 (Nat.ceil (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ)))

theorem lowerSubdiv_def (d M T : ℕ) (β : ℝ) (m : Fin M) :
    lowerSubdiv d M T β m =
      if m.val = 0 then 1
      else max 1 (Nat.ceil (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ))) := by rfl

theorem one_le_lowerSubdiv (d M T : ℕ) (β : ℝ) (m : Fin M) : 1 ≤ lowerSubdiv d M T β m := by
  rw [lowerSubdiv_def]; split_ifs
  · exact le_rfl
  · exact le_max_left 1 _

/-- Split-stripe hard-instance geometry for the lower bound. -/
noncomputable def lowerStripeLayout (d M T : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ) :
    StripeLayout d M :=
  splitStripeSpec d M hd hM (lowerSubdiv d M T β) (one_le_lowerSubdiv d M T β)

theorem lowerStripeLayout_def (d M T : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ) :
    lowerStripeLayout d M T hd hM β =
      splitStripeSpec d M hd hM (lowerSubdiv d M T β) (one_le_lowerSubdiv d M T β) := by rfl

/-- Active micro-cell count `s_m` per stripe (`Z_0` at `m = 0`,
`min Z_m ⌈(2M)⁻¹ w_m^{-(d - α_m β)}⌉` for `1 ≤ m`). -/
noncomputable def lowerSubsetCard (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M) (m : Fin M) :
    ℕ :=
  if m.val = 0 then S_lay.numCells m
  else min (S_lay.numCells m)
    (Nat.ceil ((2 * (M : ℝ))⁻¹ *
      (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β m).toReal * β)))

theorem lowerSubsetCard_def (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M) (m : Fin M) :
    lowerSubsetCard d M _T β S_lay m =
      if m.val = 0 then S_lay.numCells m
      else min (S_lay.numCells m)
        (Nat.ceil ((2 * (M : ℝ))⁻¹ *
          (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β m).toReal * β))) := by rfl

theorem one_le_lowerSubsetCard (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M) (m : Fin M) :
    1 ≤ lowerSubsetCard d M _T β S_lay m := by
  rw [lowerSubsetCard_def]
  split_ifs
  · exact S_lay.numCells_pos m
  · refine le_min (S_lay.numCells_pos m) (Nat.ceil_pos.mpr ?_)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) m.isLt)
    have hw_pos : 0 < (S_lay.cellWidth m)⁻¹ := inv_pos.mpr (S_lay.cellWidth_pos m)
    exact mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hw_pos _)

theorem lowerSubsetCard_le_numCells (d M _T : ℕ) (β : ℝ) (S_lay : StripeLayout d M) (m : Fin M) :
    lowerSubsetCard d M _T β S_lay m ≤ S_lay.numCells m := by
  rw [lowerSubsetCard_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Non-asymptotic large-horizon condition `(4 M^2)^{2β + d} ≤ T^{ψ_M^\star}`. -/
def LowerHorizonCond (d M T : ℕ) (β : ℝ) : Prop :=
  ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) ≤ (T : ℝ) ^ optExpStd d M β

theorem lowerHorizonCond_def (d M T : ℕ) (β : ℝ) :
    LowerHorizonCond d M T β ↔
      ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) ≤ (T : ℝ) ^ optExpStd d M β := Iff.rfl

/-- For every `1 ≤ d`, `2 ≤ M`, and `0 < β`, `LowerHorizonCond d M T β` holds for all
sufficiently large `T`. -/
theorem exists_lowerHorizonCond (d M : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, LowerHorizonCond d M T β := by
  let ψ : ℝ := optExpStd d M β
  have hψ : 0 < ψ := optExpStd_pos hd hM hβ0
  let C : ℝ := ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ))
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Nat.ceil (C ^ (1 / ψ)), fun T hT ↦ ?_⟩
  rw [lowerHorizonCond_def]
  have hT_ge : C ^ (1 / ψ) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hT)
  calc C = (C ^ (1 / ψ)) ^ ψ := by
        rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hψ.ne', Real.rpow_one]
    _ ≤ (T : ℝ) ^ ψ := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hT_ge hψ.le

private lemma sixteen_le_rpow_optExpStd {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) :
    (16 : ℝ) ≤ (T : ℝ) ^ optExpStd d M β := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : (16 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
  have hexp : (1 : ℝ) ≤ 2 * β + (d : ℝ) := by linarith
  have h1 : (16 : ℝ) ≤ ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) := by
    calc (16 : ℝ) = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 16).symm
      _ ≤ (16 : ℝ) ^ (2 * β + (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hbase (by linarith)
  exact h1.trans hHor

private lemma optExpStd_lt_one {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    optExpStd d M β < 1 := by
  rw [← optGridStd_first_eq_optExpStd hd hM hβ0]
  exact ((mem_uGridInterior_iff.mp (optGridStd_mem_uGridInterior hd hM hβ0)).2 ⟨0, by omega⟩).2

theorem four_mul_sq_le_of_lowerHorizonCond {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) :
    4 * (M : ℝ) ^ 2 ≤ (T : ℝ) := by
  have hψ_pos := optExpStd_pos hd hM hβ0
  have hψ_lt := optExpStd_lt_one hd hM hβ0
  have h16 := sixteen_le_rpow_optExpStd hd hM hβ0 hHor
  have hT_pos : 0 < (T : ℝ) := by
    by_contra h0
    have hT0 : (T : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg T)
    rw [hT0, Real.zero_rpow hψ_pos.ne'] at h16
    linarith
  have hT_ge1 : (1 : ℝ) ≤ T := by
    by_contra hlt
    have hle1 : (T : ℝ) ≤ 1 := (not_le.mp hlt).le
    have hpow := Real.rpow_le_one hT_pos.le hle1 hψ_pos.le
    linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hexp : (1 : ℝ) ≤ 2 * β + (d : ℝ) := by linarith
  have h4M_ge1 : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
  calc 4 * (M : ℝ) ^ 2
      = ((4 : ℝ) * (M : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h4M_ge1 hexp
    _ ≤ (T : ℝ) ^ optExpStd d M β := hHor
    _ ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 hψ_lt.le
    _ = T := Real.rpow_one _

lemma M_le_T_of_lowerHorizonCond {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) :
    M ≤ T := by
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMT : (M : ℝ) ≤ T := by nlinarith
  exact_mod_cast hMT

private lemma one_le_rpow_uExt {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) {k : ℕ} (hkM : k ≤ M) :
    (1 : ℝ) ≤ (T : ℝ) ^ uExt M (optGridStd d M β) k := by
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hu0 : 0 ≤ uExt M (optGridStd d M β) k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [uExt_zero]
    · by_cases hlt : k < M
      · have hk1' : k - 1 < M - 1 := by omega
        have heq : uExt M (optGridStd d M β) k = optGridStd d M β ⟨k - 1, hk1'⟩ := by
          simpa [show k - 1 + 1 = k by omega] using
            uExt_succ (optGridStd d M β) ⟨k - 1, hk1'⟩
        rw [heq]
        exact ((mem_uGrid_iff.mp (optGridStd_mem_uGrid hd (by omega) hβ0)).2 ⟨k - 1, hk1'⟩).1
      · have hk_eq : k = M := by omega
        subst hk_eq
        rw [uExt_M (by omega)]
        exact zero_le_one
  exact Real.one_le_rpow hT1 hu0

lemma uExt_mono_le {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    uExt M (optGridStd d M β) a ≤ uExt M (optGridStd d M β) b := by
  have hstep := (mem_uGrid_iff_uExt_le (by omega : 1 ≤ M)).mp
    (optGridStd_mem_uGrid hd (by omega) hβ0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction c with
  | zero => simp
  | succ c ih => exact (ih (by omega) (by omega)).trans (hstep ⟨a + c, by omega⟩)

private lemma lowerCut_le_two_mul_rpow {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) {k : ℕ} (hk : k < M) :
    (lowerCut d M T β k : ℝ) ≤ 2 * (T : ℝ) ^ uExt M (optGridStd d M β) k := by
  rw [lowerCut_def]
  have h1 := one_le_rpow_uExt hd hM hβ0 hHor hk.le
  split_ifs with hk0
  · simp only [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (zero_le_one.trans h1)
  · have hlt := Nat.ceil_lt_add_one (a := (T : ℝ) ^ uExt M (optGridStd d M β) k) (by linarith)
    linarith

private lemma lowerCut_ge_rpow {d M T : ℕ} (hM : 2 ≤ M) (β : ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkM : k ≤ M) :
    (T : ℝ) ^ uExt M (optGridStd d M β) k ≤ (lowerCut d M T β k : ℝ) := by
  rw [lowerCut_def, ite_eq_right_iff.mpr (by omega)]
  by_cases hlt : k < M
  · rw [ite_eq_left_iff.mpr (by omega)]
    exact Nat.le_ceil _
  · have hk_eq : k = M := by omega
    subst hk_eq
    rw [ite_eq_right_iff.mpr (by omega), uExt_M (by omega), Real.rpow_one]

theorem half_rpow_le_lowerCut_sub {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) {k : ℕ} (hk : k < M) :
    (1 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) ≤
      ((lowerCut d M T β (k + 1) - lowerCut d M T β k : ℕ) : ℝ) := by
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hgap := optExpStd_le_optGridGap hd hM hβ0 hk
  rw [optGridGap_def] at hgap
  have h16_gap : (16 : ℝ) ≤
      (T : ℝ) ^ (uExt M (optGridStd d M β) (k + 1) - uExt M (optGridStd d M β) k) :=
    (sixteen_le_rpow_optExpStd hd hM hβ0 hHor).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 hgap)
  have hratio : 16 * (T : ℝ) ^ uExt M (optGridStd d M β) k ≤
      (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) := by
    calc 16 * (T : ℝ) ^ uExt M (optGridStd d M β) k
        ≤ (T : ℝ) ^ (uExt M (optGridStd d M β) (k + 1) - uExt M (optGridStd d M β) k) *
            (T : ℝ) ^ uExt M (optGridStd d M β) k :=
          mul_le_mul_of_nonneg_right h16_gap (Real.rpow_nonneg hT_pos.le _)
      _ = (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) := by
          rw [← Real.rpow_add hT_pos, sub_add_cancel]
  have hhi : (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) ≤
      (lowerCut d M T β (k + 1) : ℝ) :=
    lowerCut_ge_rpow hM β (by omega) hk
  have hlo : (lowerCut d M T β k : ℝ) ≤
      (1 / 8 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) := by
    have h2 := lowerCut_le_two_mul_rpow hd hM hβ0 hHor hk
    linarith
  have hpow_pos : 0 < (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) := Real.rpow_pos_of_pos hT_pos _
  have hlt_nat : lowerCut d M T β k ≤ lowerCut d M T β (k + 1) := by
    exact_mod_cast (by linarith : (lowerCut d M T β k : ℝ) ≤ (lowerCut d M T β (k + 1) : ℝ))
  rw [Nat.cast_sub hlt_nat]
  linarith

theorem strictMono_lowerCut_on {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) :
    ∀ a b : ℕ, a ≤ b → b ≤ M → a < b → lowerCut d M T β a < lowerCut d M T β b := by
  have hstep : ∀ k : ℕ, k < M → lowerCut d M T β k < lowerCut d M T β (k + 1) := by
    intro k hk
    have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hT1 : (1 : ℝ) ≤ T := by nlinarith
    have hsub := half_rpow_le_lowerCut_sub hd hM hβ0 hHor hk
    have hpow_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ uExt M (optGridStd d M β) (k + 1) :=
      one_le_rpow_uExt hd hM hβ0 hHor (by omega)
    have hpos : (0 : ℝ) < ((lowerCut d M T β (k + 1) - lowerCut d M T β k : ℕ) : ℝ) := by
      linarith
    have hdiff_pos : 0 < lowerCut d M T β (k + 1) - lowerCut d M T β k := by
      exact_mod_cast hpos
    omega
  intro a b _ hb hab
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  induction r with
  | zero => exact hstep a (by omega)
  | succ r ih =>
    exact lt_trans (ih (by omega) (by omega) (by omega)) (hstep (a + 1 + r) (by omega))

theorem monotone_lowerCut {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) :
    Monotone (lowerCut d M T β) := by
  intro a b hab
  have hM1 : 1 ≤ M := by omega
  by_cases hb : b ≤ M
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (strictMono_lowerCut_on hd hM hβ0 hHor a b hab hb hlt).le
  · have hb_ge : M ≤ b := le_of_not_ge hb
    rw [lowerCut_of_ge hM1 β hb_ge]
    by_cases ha : a ≤ M
    · rcases eq_or_lt_of_le ha with rfl | hlt
      · exact (lowerCut_M hM1 β).le
      · exact (strictMono_lowerCut_on hd hM hβ0 hHor a M ha le_rfl hlt).le.trans_eq
          (lowerCut_M hM1 β)
    · rw [lowerCut_of_ge hM1 β (le_of_not_ge ha)]

theorem lowerCut_le_T {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) (k : ℕ) :
    lowerCut d M T β k ≤ T := by
  by_cases hk : k ≤ M
  · simpa [lowerCut_M (by omega : 1 ≤ M) β] using monotone_lowerCut hd hM hβ0 hHor hk
  · rw [lowerCut_of_ge (by omega : 1 ≤ M) β (le_of_not_ge hk)]

private lemma sixty_four_mul_sq_le_lowerTargetInvWidth {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    {β : ℝ} (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) {m : Fin M} (hm : 1 ≤ m.val) :
    64 * (M : ℝ) ^ 2 ≤ lowerTargetInvWidth d M T β m := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM5 : (1 : ℝ) ≤ (M : ℝ) ^ 5 := one_le_pow₀ (by linarith)
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hu_ge : optExpStd d M β ≤ uExt M (optGridStd d M β) m.val := by
    rw [← uExt_optGridStd_one hd hM hβ0]
    exact uExt_mono_le hd hM hβ0 hm (by omega)
  have hbase : ((4 : ℝ) * (M : ℝ) ^ 2) ^ (2 * β + (d : ℝ)) ≤
      (M : ℝ) ^ 5 * (T : ℝ) ^ uExt M (optGridStd d M β) m.val :=
    hHor.trans ((Real.rpow_le_rpow_of_exponent_le (by nlinarith) hu_ge).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hT_pos.le _) hM5))
  have hrpow := Real.rpow_le_rpow (by positivity) hbase (one_div_nonneg.mpr hden_pos.le)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hden_pos.ne', Real.rpow_one] at hrpow
  rw [lowerTargetInvWidth_def]
  linarith

theorem lowerTargetInvWidth_le_invCellWidth {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ)
    {m : Fin M} (hm : 1 ≤ m.val) :
    lowerTargetInvWidth d M T β m ≤
      ((lowerStripeLayout d M T hd hM β).cellWidth m)⁻¹ := by
  have hm0 : m.val ≠ 0 := by omega
  have hden_pos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [lowerStripeLayout_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
    splitStripeSpec_subdiv, inv_inv, Nat.cast_mul, lowerSubdiv_def]
  simp only [hm0, ↓reduceIte, Nat.cast_max, Nat.cast_one]
  calc lowerTargetInvWidth d M T β m
      = ((2 * (M - 1) : ℕ) : ℝ) *
          (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ)) := by
        field_simp [hden_pos.ne']
    _ ≤ ((2 * (M - 1) : ℕ) : ℝ) *
          max 1 (Nat.ceil (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ) :=
        mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (le_max_right _ _)) hden_pos.le

theorem invCellWidth_le_two_mul_lowerTargetInvWidth {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    {β : ℝ} (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) {m : Fin M} (hm : 1 ≤ m.val) :
    ((lowerStripeLayout d M T hd hM β).cellWidth m)⁻¹ ≤
      2 * lowerTargetInvWidth d M T β m := by
  have hm0 : m.val ≠ 0 := by omega
  have hden_pos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
  have h64 := sixty_four_mul_sq_le_lowerTargetInvWidth hd hM hβ0 hHor hm
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hden_le : ((2 * (M - 1) : ℕ) : ℝ) ≤ lowerTargetInvWidth d M T β m := by
    have h1 : ((2 * (M - 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M)
    nlinarith
  have hx1 : 1 ≤ lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ) :=
    (one_le_div hden_pos).mpr hden_le
  have hceil_ge1 : 1 ≤ Nat.ceil (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ)) :=
    Nat.ceil_pos.mpr (by linarith)
  have hceil_lt := Nat.ceil_lt_add_one (a := lowerTargetInvWidth d M T β m /
    ((2 * (M - 1) : ℕ) : ℝ)) (by linarith)
  rw [lowerStripeLayout_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
    splitStripeSpec_subdiv, inv_inv, Nat.cast_mul, lowerSubdiv_def]
  simp only [hm0, ↓reduceIte, max_eq_right hceil_ge1]
  calc ((2 * (M - 1) : ℕ) : ℝ) *
        (Nat.ceil (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ)
      ≤ ((2 * (M - 1) : ℕ) : ℝ) *
          (2 * (lowerTargetInvWidth d M T β m / ((2 * (M - 1) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hden_pos.le
    _ = 2 * lowerTargetInvWidth d M T β m := by field_simp [hden_pos.ne']

theorem two_mul_lowerSubdiv_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) (m₁ m₂ : Fin M) (hm₁ : 1 ≤ m₁.val) (hlt : m₁.val < m₂.val) :
    2 * lowerSubdiv d M T β m₁ ≤ lowerSubdiv d M T β m₂ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hu_gap : optExpStd d M β ≤
      uExt M (optGridStd d M β) m₂.val - uExt M (optGridStd d M β) m₁.val := by
    have hg := optExpStd_le_optGridGap hd hM hβ0 m₁.isLt
    rw [optGridGap_def] at hg
    linarith [uExt_mono_le hd hM hβ0 (by omega : m₁.val + 1 ≤ m₂.val) (by omega)]
  have hrpow_T : (16 : ℝ) ^ (2 * β + (d : ℝ)) ≤
      (T : ℝ) ^ (uExt M (optGridStd d M β) m₂.val - uExt M (optGridStd d M β) m₁.val) :=
    (Real.rpow_le_rpow (by norm_num) (by nlinarith) hden_pos.le).trans
      (hHor.trans (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hu_gap))
  have hA_ratio : 16 * lowerTargetInvWidth d M T β m₁ ≤ lowerTargetInvWidth d M T β m₂ := by
    rw [lowerTargetInvWidth_def, lowerTargetInvWidth_def]
    have hpow_mul : (16 : ℝ) ^ (2 * β + (d : ℝ)) *
        ((M : ℝ) ^ 5 * (T : ℝ) ^ uExt M (optGridStd d M β) m₁.val) ≤
        (M : ℝ) ^ 5 * (T : ℝ) ^ uExt M (optGridStd d M β) m₂.val := by
      calc _ = (M : ℝ) ^ 5 * ((16 : ℝ) ^ (2 * β + (d : ℝ)) *
              (T : ℝ) ^ uExt M (optGridStd d M β) m₁.val) := by ring
        _ ≤ (M : ℝ) ^ 5 *
              ((T : ℝ) ^ (uExt M (optGridStd d M β) m₂.val - uExt M (optGridStd d M β) m₁.val) *
                (T : ℝ) ^ uExt M (optGridStd d M β) m₁.val) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow_T (Real.rpow_nonneg hT_pos.le _)) (by positivity)
        _ = _ := by rw [← Real.rpow_add hT_pos, sub_add_cancel]
    have hr := Real.rpow_le_rpow (by positivity) hpow_mul (one_div_nonneg.mpr hden_pos.le)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hden_pos.ne', Real.rpow_one] at hr
    nlinarith
  have hden2_pos : (0 : ℝ) < (2 * (M - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
  have h64 := sixty_four_mul_sq_le_lowerTargetInvWidth hd hM hβ0 hHor hm₁
  have hden2_le : ((2 * (M - 1) : ℕ) : ℝ) ≤ lowerTargetInvWidth d M T β m₁ := by
    have : ((2 * (M - 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M)
    nlinarith
  have hx1 : 1 ≤ lowerTargetInvWidth d M T β m₁ / ((2 * (M - 1) : ℕ) : ℝ) :=
    (one_le_div hden2_pos).mpr hden2_le
  have hceil_lt := Nat.ceil_lt_add_one (a := lowerTargetInvWidth d M T β m₁ /
    ((2 * (M - 1) : ℕ) : ℝ)) (by linarith)
  have hceil1_ge : 1 ≤ Nat.ceil (lowerTargetInvWidth d M T β m₁ / ((2 * (M - 1) : ℕ) : ℝ)) :=
    Nat.ceil_pos.mpr (by linarith)
  have hceil2_ge :
      2 * (Nat.ceil (lowerTargetInvWidth d M T β m₁ / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ) ≤
        (Nat.ceil (lowerTargetInvWidth d M T β m₂ / ((2 * (M - 1) : ℕ) : ℝ)) : ℝ) := by
    have hdiv : 16 * (lowerTargetInvWidth d M T β m₁ / ((2 * (M - 1) : ℕ) : ℝ)) ≤
        lowerTargetInvWidth d M T β m₂ / ((2 * (M - 1) : ℕ) : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hA_ratio hden2_pos.le
    exact le_trans (by linarith) (Nat.le_ceil _)
  rw [lowerSubdiv_def, lowerSubdiv_def, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), max_eq_right hceil1_ge]
  exact le_trans (by exact_mod_cast hceil2_ge) (le_max_right 1 _)

theorem lowerSubsetCard_eq_ceil {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {m : Fin M} (hm : 1 ≤ m.val) :
    lowerSubsetCard d M T β (lowerStripeLayout d M T hd hM β) m =
      Nat.ceil ((2 * (M : ℝ))⁻¹ *
        ((lowerStripeLayout d M T hd hM β).cellWidth m)⁻¹ ^
          ((d : ℝ) - (optAlphaSeq d M β m).toReal * β)) := by
  let S_lay := lowerStripeLayout d M T hd hM β
  change lowerSubsetCard d M T β S_lay m = _
  rw [lowerSubsetCard_def, ite_eq_right_iff.mpr (by omega)]
  refine min_eq_right (Nat.ceil_le.mpr ?_)
  have hm0 : m.val ≠ 0 := by omega
  have hinv_w : S_lay.invWidth m = 2 * (M - 1) := by
    simp [S_lay, lowerStripeLayout_def, splitStripeSpec_invWidth, hm0]
  have hw_pos := S_lay.cellWidth_pos m
  have hinv_ge1 : 1 ≤ (S_lay.cellWidth m)⁻¹ :=
    one_le_inv₀ hw_pos |>.mpr (S_lay.cellWidth_le_one m)
  have hnum_eq : (S_lay.numCells m : ℝ) =
      ((2 * (M - 1) : ℕ) : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ d := by
    have hmul := S_lay.numCells_mul_cellWidth_pow m
    rw [hinv_w] at hmul
    rw [inv_pow, ← hmul, mul_assoc, mul_inv_cancel₀ (pow_pos hw_pos d).ne', mul_one]
  have hα_nn : 0 ≤ (optAlphaSeq d M β m).toReal := ENNReal.toReal_nonneg
  have hrpow_le : (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β m).toReal * β) ≤
      (S_lay.cellWidth m)⁻¹ ^ d :=
    (Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by nlinarith)).trans_eq (Real.rpow_natCast _ d)
  have hcoeff_le : (2 * (M : ℝ))⁻¹ ≤ ((2 * (M - 1) : ℕ) : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M))
  rw [hnum_eq]
  exact mul_le_mul hcoeff_le hrpow_le (by positivity) (by positivity)

theorem lowerSubsetCard_le_formula {d M _T : ℕ} (hM : 2 ≤ M) (β : ℝ)
    (S_lay : StripeLayout d M) {m : Fin M} (hm : 1 ≤ m.val) :
    (lowerSubsetCard d M _T β S_lay m : ℝ) ≤
      (M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β m).toReal * β) +
        1 := by
  have hm0 : m.val ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hw_pos := S_lay.cellWidth_pos m
  let X : ℝ := (2 * (M : ℝ))⁻¹ *
    (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β m).toReal * β)
  have hX_pos : 0 < X := mul_pos (inv_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (inv_pos.mpr hw_pos) _)
  rw [lowerSubsetCard_def, ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
  have hmin : ((min (S_lay.numCells m) (Nat.ceil X) : ℕ) : ℝ) ≤ (Nat.ceil X : ℝ) := by
    exact_mod_cast min_le_right (S_lay.numCells m) (Nat.ceil X)
  have hceil := Nat.ceil_lt_add_one hX_pos.le
  have hhalf : (2 * (M : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) hM_pos).mpr (by linarith)
  have hX_le : X ≤ (M : ℝ)⁻¹ *
      (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (optAlphaSeq d M β m).toReal * β) :=
    mul_le_mul_of_nonneg_right hhalf (by positivity)
  change ((min (S_lay.numCells m) (Nat.ceil X) : ℕ) : ℝ) ≤ _
  linarith

private lemma cellWidth_rpow_neg_mul_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) {m : Fin M} (hm : 1 ≤ m.val) {e : ℝ}
    (he : 0 ≤ e) :
    (lowerStripeLayout d M T hd hM β).cellWidth m ^ ((2 * β + (d : ℝ)) * e) ≤
      (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) * (M : ℝ) ^ (-5 * e) *
        (T : ℝ) ^ (-uExt M (optGridStd d M β) m.val * e) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hTu_pos : 0 < (T : ℝ) ^ uExt M (optGridStd d M β) m.val :=
    Real.rpow_pos_of_pos hT_pos _
  have hA_pos : 0 < lowerTargetInvWidth d M T β m := by
    rw [lowerTargetInvWidth_def]; positivity
  have hw_pos := (lowerStripeLayout d M T hd hM β).cellWidth_pos m
  have hw_le : (lowerStripeLayout d M T hd hM β).cellWidth m ≤
      (lowerTargetInvWidth d M T β m)⁻¹ := by
    rw [← inv_inv ((lowerStripeLayout d M T hd hM β).cellWidth m)]
    exact (inv_le_inv₀ (inv_pos.mpr hw_pos) hA_pos).mpr
      (lowerTargetInvWidth_le_invCellWidth (T := T) hd hM β hm)
  have hcw : (lowerStripeLayout d M T hd hM β).cellWidth m ^ ((2 * β + (d : ℝ)) * e) ≤
      (lowerTargetInvWidth d M T β m) ^ (-((2 * β + (d : ℝ)) * e)) := by
    calc _ ≤ (lowerTargetInvWidth d M T β m)⁻¹ ^ ((2 * β + (d : ℝ)) * e) :=
          Real.rpow_le_rpow hw_pos.le hw_le (by positivity)
      _ = (lowerTargetInvWidth d M T β m ^ ((2 * β + (d : ℝ)) * e))⁻¹ :=
          Real.inv_rpow hA_pos.le _
      _ = _ := (Real.rpow_neg hA_pos.le _).symm
  refine hcw.trans_eq ?_
  rw [lowerTargetInvWidth_def, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul (by positivity),
    show (1 / (2 * β + (d : ℝ))) * -((2 * β + (d : ℝ)) * e) = -e by
      field_simp [hden_pos.ne'],
    Real.mul_rpow (by positivity) hTu_pos.le, ← Real.rpow_natCast (M : ℝ) 5,
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hT_pos.le, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg _ (by ring)))
    (congrArg _ (by ring))

theorem sqrt_lowerCut_mul_cellWidth_pow_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) (hHor : LowerHorizonCond d M T β) (k : Fin M) :
    √((lowerCut d M T β k.val : ℝ) *
        (lowerStripeLayout d M T hd hM β).cellWidth k ^ (2 * β + (d : ℝ))) ≤
      1 / (4 * (M : ℝ)) := by
  let S_lay := lowerStripeLayout d M T hd hM β
  change √((lowerCut d M T β k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + (d : ℝ))) ≤ _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
  · rw [hk0, lowerCut_zero, Nat.cast_zero, zero_mul, Real.sqrt_zero]; positivity
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
    have hT_pos : (0 : ℝ) < T := by nlinarith
    have hTu_pos : 0 < (T : ℝ) ^ uExt M (optGridStd d M β) k.val :=
      Real.rpow_pos_of_pos hT_pos _
    have hcw := cellWidth_rpow_neg_mul_le hd hM hβ0 hHor hk1 (e := 1) zero_le_one
    simp only [mul_one] at hcw
    have h16_le : (16 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤ 1 / 16 := by
      rw [show (1 / 16 : ℝ) = (16 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hT_inv : (T : ℝ) ^ uExt M (optGridStd d M β) k.val *
        (T : ℝ) ^ (-uExt M (optGridStd d M β) k.val) = 1 := by
      rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
    have hM5 : (M : ℝ) ^ (-5 : ℝ) = ((M : ℝ) ^ 5)⁻¹ := by
      rw [Real.rpow_neg hM_pos.le]; norm_cast
    have hcut_le := lowerCut_le_two_mul_rpow hd hM hβ0 hHor k.isLt
    have hprod_le : (lowerCut d M T β k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + (d : ℝ)) ≤
        (1 / (4 * (M : ℝ))) ^ 2 := by
      calc (lowerCut d M T β k.val : ℝ) * S_lay.cellWidth k ^ (2 * β + (d : ℝ))
          ≤ (2 * (T : ℝ) ^ uExt M (optGridStd d M β) k.val) *
              ((16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
                (T : ℝ) ^ (-uExt M (optGridStd d M β) k.val)) :=
            mul_le_mul hcut_le hcw (Real.rpow_nonneg (S_lay.cellWidth_pos k).le _) (by positivity)
        _ = 2 * (16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) := by
            calc _ = 2 * (16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (M : ℝ) ^ (-5 : ℝ) *
                  ((T : ℝ) ^ uExt M (optGridStd d M β) k.val *
                    (T : ℝ) ^ (-uExt M (optGridStd d M β) k.val)) := by ring
              _ = _ := by rw [hT_inv, mul_one]
        _ ≤ 2 * (1 / 16 : ℝ) * ((M : ℝ) ^ 5)⁻¹ := by
            rw [← hM5]; gcongr
        _ ≤ (1 / (4 * (M : ℝ))) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, ← div_eq_mul_inv,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hM3 : (8 : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith
            nlinarith [sq_nonneg (M : ℝ)]
    exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity))

end HardInstanceSchedule

/-! ### Coin-model threshold verification -/

section CoinThresholds

private lemma inv_numCells_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) (β : ℝ) {m : Fin M}
    (hm : 1 ≤ m.val) :
    ((lowerStripeLayout d M T hd hM β).numCells m : ℝ)⁻¹ ≤
      2 * (M : ℝ) * (lowerStripeLayout d M T hd hM β).cellWidth m ^ d := by
  let S_lay := lowerStripeLayout d M T hd hM β
  change (S_lay.numCells m : ℝ)⁻¹ ≤ 2 * (M : ℝ) * S_lay.cellWidth m ^ d
  have hz_pos : (0 : ℝ) < S_lay.numCells m := Nat.cast_pos.mpr (S_lay.numCells_pos m)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hmul := S_lay.numCells_mul_cellWidth_pow m
  have hinv_w : S_lay.invWidth m = 2 * (M - 1) := by
    simp [S_lay, lowerStripeLayout_def, splitStripeSpec_invWidth, show m.val ≠ 0 by omega]
  rw [hinv_w] at hmul
  have hinv_le : (2 * (M : ℝ))⁻¹ ≤ ((2 * (M - 1) : ℕ) : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr (by omega))).mpr
      (by exact_mod_cast (by omega : 2 * (M - 1) ≤ 2 * M))
  have hle : (2 * (M : ℝ))⁻¹ ≤ (S_lay.numCells m : ℝ) * S_lay.cellWidth m ^ d :=
    hinv_le.trans_eq hmul.symm
  rw [inv_le_iff_one_le_mul₀ hz_pos]
  calc (1 : ℝ) = (2 * (M : ℝ)) * (2 * (M : ℝ))⁻¹ := by field_simp [hM_pos.ne']
    _ ≤ (2 * (M : ℝ)) * ((S_lay.numCells m : ℝ) * S_lay.cellWidth m ^ d) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (M : ℝ) * S_lay.cellWidth m ^ d * (S_lay.numCells m : ℝ) := by ring

private lemma stripeDelta_sq_le {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ} (hL : 0 < L_lip)
    (m : Fin M) :
    S_lay.stripeDelta β L_lip m ^ 2 ≤ (1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β) := by
  have hw_pos := S_lay.cellWidth_pos m
  have hD_pos := bumpConst_pos β hL
  have hδ_pos := S_lay.stripeDelta_pos β hL m
  have hδ_le : S_lay.stripeDelta β L_lip m ≤ (1 / 4 : ℝ) * S_lay.cellWidth m ^ β := by
    rw [StripeLayout.stripeDelta_def]
    exact mul_le_mul_of_nonneg_right (bumpConst_le_quarter β L_lip)
      (Real.rpow_nonneg hw_pos.le _)
  calc S_lay.stripeDelta β L_lip m ^ 2
      ≤ ((1 / 4 : ℝ) * S_lay.cellWidth m ^ β) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
    _ = (1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β) := by
        rw [mul_pow, ← Real.rpow_natCast (S_lay.cellWidth m ^ β) 2, ← Real.rpow_mul hw_pos.le]
        norm_num [mul_comm]

theorem lowerCoinSmall_le_one {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (hHor : LowerHorizonCond d M T β) (i : Fin M)
    (hi : i.val + 1 < M) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let m : Fin M := ⟨i.val + 1, hi⟩
    let n := lowerCut d M T β i.val
    let z := S_lay.numCells m
    let δ := S_lay.stripeDelta β L_lip m
    4 * (n : ℝ) * δ ^ 2 / (z : ℝ) ≤ 1 := by
  intro S_lay m n z δ
  have hm1 : 1 ≤ m.val := by dsimp [m]; omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hw_pos := S_lay.cellWidth_pos m
  have hδ2_le := stripeDelta_sq_le (β := β) S_lay hL m
  have hsqrt := sqrt_lowerCut_mul_cellWidth_pow_le hd hM hβ0 hHor m
  have hprod_le : (lowerCut d M T β m.val : ℝ) * S_lay.cellWidth m ^ (2 * β + (d : ℝ)) ≤
      1 / (16 * (M : ℝ) ^ 2) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact hsq.trans_eq (by ring)
  have hn_le : (n : ℝ) ≤ lowerCut d M T β m.val := by
    exact_mod_cast monotone_lowerCut hd hM hβ0 hHor (show i.val ≤ m.val by dsimp [m]; omega)
  have hinv_z : (z : ℝ)⁻¹ ≤ 2 * (M : ℝ) * S_lay.cellWidth m ^ d :=
    inv_numCells_le (T := T) hd hM β hm1
  have hrpow_add : S_lay.cellWidth m ^ (2 * β) * S_lay.cellWidth m ^ d =
      S_lay.cellWidth m ^ (2 * β + (d : ℝ)) := by
    rw [← Real.rpow_natCast (S_lay.cellWidth m) d, ← Real.rpow_add hw_pos]
  calc 4 * (n : ℝ) * δ ^ 2 / (z : ℝ)
      = 4 * (n : ℝ) * δ ^ 2 * (z : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ 4 * (n : ℝ) * ((1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β)) *
          (2 * (M : ℝ) * S_lay.cellWidth m ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ2_le (by positivity)) hinv_z
          (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
    _ = ((M : ℝ) / 2) * ((n : ℝ) * S_lay.cellWidth m ^ (2 * β + (d : ℝ))) := by
        rw [← hrpow_add]; ring
    _ ≤ ((M : ℝ) / 2) * ((lowerCut d M T β m.val : ℝ) * S_lay.cellWidth m ^ (2 * β + (d : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hn_le (Real.rpow_nonneg hw_pos.le _)) (by positivity)
    _ ≤ ((M : ℝ) / 2) * (1 / (16 * (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 1 / (32 * (M : ℝ)) := by field_simp [hM_pos.ne']; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

private lemma coin_tail_rpow_bound {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    (hHor : LowerHorizonCond d M T β) {i : Fin M} (hi : i.val + 1 < M) {W c_M e : ℝ}
    (h12 : 1 / 2 ≤ (2 * β + (d : ℝ)) * e) (hcM : c_M - 5 * e ≤ -2)
    (hγe : optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2 ≤ e)
    (hW : W ^ ((2 * β + (d : ℝ)) * e) ≤
      (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) * (M : ℝ) ^ (-5 * e) *
        (T : ℝ) ^ (-uExt M (optGridStd d M β) (i.val + 1) * e)) :
    √2 * (M : ℝ) ^ c_M * (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
        W ^ ((2 * β + (d : ℝ)) * e) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
          uExt M (optGridStd d M β) (i.val + 1) *
            (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hT_pos : (0 : ℝ) < T := by nlinarith
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have h16_half : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h16_le : (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) ≤ 1 / 4 := by
    rw [← h16_half]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hM_exp : (M : ℝ) ^ c_M * (M : ℝ) ^ (-5 * e) ≤ ((M : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_add hM_pos]
    calc (M : ℝ) ^ (c_M + -5 * e)
        ≤ (M : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = ((M : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hM_pos.le, ← Real.rpow_natCast (M : ℝ) 2]; norm_num
  have hu_nn : 0 ≤ uExt M (optGridStd d M β) (i.val + 1) := by
    simpa [uExt_zero] using uExt_mono_le hd hM hβ0 (Nat.zero_le (i.val + 1)) hi.le
  have hT_exp : (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
        (T : ℝ) ^ (-uExt M (optGridStd d M β) (i.val + 1) * e) ≤
      (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
        uExt M (optGridStd d M β) (i.val + 1) * (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by
    rw [← Real.rpow_add hT_pos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith)
  have hsq2_le : √2 * (1 / 4 : ℝ) ≤ 1 / 2 := by
    have hlt : √2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  calc √2 * (M : ℝ) ^ c_M * (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
          W ^ ((2 * β + (d : ℝ)) * e)
      ≤ √2 * (M : ℝ) ^ c_M * (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
          ((16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e)) * (M : ℝ) ^ (-5 * e) *
            (T : ℝ) ^ (-uExt M (optGridStd d M β) (i.val + 1) * e)) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (√2 * (16 : ℝ) ^ (-((2 * β + (d : ℝ)) * e))) * ((M : ℝ) ^ c_M * (M : ℝ) ^ (-5 * e)) *
          ((T : ℝ) ^ uExt M (optGridStd d M β) i.val *
            (T : ℝ) ^ (-uExt M (optGridStd d M β) (i.val + 1) * e)) := by ring
    _ ≤ (√2 * (1 / 4 : ℝ)) * ((M : ℝ) ^ 2)⁻¹ *
          (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
            uExt M (optGridStd d M β) (i.val + 1) *
              (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((M : ℝ) ^ 2)⁻¹ *
          (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
            uExt M (optGridStd d M β) (i.val + 1) *
              (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by gcongr
    _ = (1 / (2 * (M : ℝ) ^ 2)) *
          (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
            uExt M (optGridStd d M β) (i.val + 1) *
              (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by ring

theorem lowerCoinTV_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) (hHor : LowerHorizonCond d M T β) (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let m : Fin M := ⟨i.val + 1, hi⟩
    let n := lowerCut d M T β i.val
    let z := S_lay.numCells m
    let s := lowerSubsetCard d M T β S_lay m
    let δ := S_lay.stripeDelta β L_lip m
    4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
          uExt M (optGridStd d M β) (i.val + 1) * (optGammaSeq d M β m + 1 / 2)) := by
  intro S_lay m n z s δ
  have hm1 : 1 ≤ m.val := by dsimp [m]; omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_pos : (0 : ℝ) < T := by nlinarith
  rcases Nat.eq_zero_or_pos i.val with hi0 | _
  · simp only [n, hi0, lowerCut_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div]; positivity
  · have hw_pos := S_lay.cellWidth_pos m
    have hw_le1 := S_lay.cellWidth_le_one m
    have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (S_lay.numCells_pos m)
    have hδ2_le := stripeDelta_sq_le (β := β) S_lay hL m
    have hinv_z32 : (z : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (2 * (M : ℝ)) ^ (3 / 2 : ℝ) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ)) := by
      have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hz_pos.le)
        (inv_numCells_le (T := T) hd hM β hm1) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (S_lay.cellWidth m) d,
        ← Real.rpow_mul hw_pos.le, mul_comm (d : ℝ) (3 / 2 : ℝ)] at h2
    have hn_le := lowerCut_le_two_mul_rpow hd hM hβ0 hHor i.isLt
    have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    let a : ℝ := (optAlphaSeq d M β m).toReal
    let γ : ℝ := optGammaSeq d M β m
    have hbg : batchGamma d β (optAlphaSeq d M β m) = γ :=
      ((optAlphaSeq_properties hd hM hβ0).2.2.1 m hm1).2
    have hγ_mem : γ ∈ gammaInterval d β := optGammaSeq_mem_gammaInterval hd (by omega) hβ0 m
    have hγ_Ioo := gammaInterval_subset_Ioo hd hβ0 hγ_mem
    have hγ_le_gMax : γ ≤ gMax d β := by rw [gammaInterval_def] at hγ_mem; exact hγ_mem.2
    have hγ_exp : (2 * β + (d : ℝ)) * (γ + 1 / 2) = a * β + 2 * β + (d : ℝ) / 2 := by
      have hbg' := hbg
      rw [batchGamma_def] at hbg'
      have hden_ne : (2 * β + (d : ℝ)) ≠ 0 := by positivity
      calc (2 * β + (d : ℝ)) * (γ + 1 / 2)
          = (2 * β + (d : ℝ)) * (β * (a + 1) / (2 * β + (d : ℝ))) +
              (2 * β + (d : ℝ)) / 2 := by rw [← hbg']; ring
        _ = a * β + 2 * β + (d : ℝ) / 2 := by rw [mul_div_cancel₀ _ hden_ne]; ring
    let X : ℝ := (2 * (M : ℝ))⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - a * β)
    have hX_pos : 0 < X := mul_pos (inv_pos.mpr (by positivity))
      (Real.rpow_pos_of_pos (inv_pos.mpr hw_pos) _)
    have hs_eq : s = Nat.ceil X := lowerSubsetCard_eq_ceil hd hM hβ0 hm1
    by_cases hX1 : 1 ≤ X
    · have hs_le : (s : ℝ) ≤ (M : ℝ)⁻¹ * S_lay.cellWidth m ^ (a * β - (d : ℝ)) := by
        have hceil := Nat.ceil_lt_add_one hX_pos.le
        have h2X : (s : ℝ) ≤ 2 * X := by rw [hs_eq]; linarith
        refine h2X.trans_eq ?_
        dsimp [X]
        rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, neg_sub]
        field_simp [hM_pos.ne']
      have hM_mul : (M : ℝ)⁻¹ * (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hM_pos]; congr 1; norm_num
      have hw_comb : S_lay.cellWidth m ^ (a * β - (d : ℝ)) * S_lay.cellWidth m ^ (2 * β) *
            S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ)) =
          S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * (γ + 1 / 2)) := by
        rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos, hγ_exp]; congr 1; ring
      have htarg := cellWidth_rpow_neg_mul_le hd hM hβ0 hHor hm1
        (show 0 ≤ γ + 1 / 2 by linarith [hγ_Ioo.1])
      calc 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)
          = 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 * (z : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hz_pos.le]
        _ ≤ 4 * (2 * (T : ℝ) ^ uExt M (optGridStd d M β) i.val) *
              ((M : ℝ)⁻¹ * S_lay.cellWidth m ^ (a * β - (d : ℝ))) *
              ((1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β)) *
              ((2 * (M : ℝ)) ^ (3 / 2 : ℝ) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ))) := by
            gcongr
        _ = √2 * (M : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
              S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * (γ + 1 / 2)) := by
            rw [← hw_comb, ← hM_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg M), h232]; ring
        _ ≤ _ := coin_tail_rpow_bound hd hM hβ0 hHor hi
              (by nlinarith [hγ_Ioo.1]) (by linarith [hγ_Ioo.1]) le_rfl htarg
    · push Not at hX1
      have hs1 : (s : ℝ) = 1 := by
        have hs_nat : s = 1 := le_antisymm
          (by rw [hs_eq]; exact Nat.ceil_le.mpr (by exact_mod_cast hX1.le))
          (one_le_lowerSubsetCard d M T β S_lay m)
        rw [hs_nat, Nat.cast_one]
      let e : ℝ := max (γ + 1 / 2) (7 / 10)
      have he7 : 7 / 10 ≤ e := le_max_right _ _
      have he_bd : (2 * β + (d : ℝ)) * e ≤ 2 * β + (3 / 2 : ℝ) * (d : ℝ) := by
        have hden_pos : 0 < 2 * β + (d : ℝ) := by positivity
        rcases le_total (γ + 1 / 2) (7 / 10) with hmax | hmax
        · simp only [e, max_eq_right hmax]; linarith
        · simp only [e, max_eq_left hmax]
          have h1 : (2 * β + (d : ℝ)) * γ ≤ (d : ℝ) + β := by
            have hm := mul_le_mul_of_nonneg_left hγ_le_gMax hden_pos.le
            rwa [gMax_def, mul_div_cancel₀ _ hden_pos.ne'] at hm
          linarith
      have hw_step : S_lay.cellWidth m ^ (2 * β + (3 / 2 : ℝ) * (d : ℝ)) ≤
          S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * e) :=
        Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le1 he_bd
      have hw_comb : S_lay.cellWidth m ^ (2 * β) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ)) =
          S_lay.cellWidth m ^ (2 * β + (3 / 2 : ℝ) * (d : ℝ)) := (Real.rpow_add hw_pos _ _).symm
      have htarg := cellWidth_rpow_neg_mul_le hd hM hβ0 hHor hm1 (by positivity : 0 ≤ e)
      calc 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)
          = 4 * (n : ℝ) * 1 * δ ^ 2 * (z : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [hs1, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le]
        _ ≤ 4 * (2 * (T : ℝ) ^ uExt M (optGridStd d M β) i.val) * 1 *
              ((1 / 16 : ℝ) * S_lay.cellWidth m ^ (2 * β)) *
              ((2 * (M : ℝ)) ^ (3 / 2 : ℝ) * S_lay.cellWidth m ^ ((3 / 2 : ℝ) * (d : ℝ))) := by
            gcongr
        _ = √2 * (M : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
              S_lay.cellWidth m ^ (2 * β + (3 / 2 : ℝ) * (d : ℝ)) := by
            rw [← hw_comb, Real.mul_rpow (by norm_num) (Nat.cast_nonneg M), h232]; ring
        _ ≤ √2 * (M : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ) ^ uExt M (optGridStd d M β) i.val *
              S_lay.cellWidth m ^ ((2 * β + (d : ℝ)) * e) :=
            mul_le_mul_of_nonneg_left hw_step (by positivity)
        _ ≤ _ := coin_tail_rpow_bound hd hM hβ0 hHor hi
              (by nlinarith) (by linarith) (le_max_left _ _) htarg

theorem lowerCoinQuad_le {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 < L_lip) (hHor : LowerHorizonCond d M T β) (i : Fin M)
    (hi : i.val + 1 < M) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let m : Fin M := ⟨i.val + 1, hi⟩
    let n := lowerCut d M T β i.val
    let z := S_lay.numCells m
    let s := lowerSubsetCard d M T β S_lay m
    let δ := S_lay.stripeDelta β L_lip m
    (n : ℝ) ^ 2 * (s : ℝ) ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 ≤ 1 / 32 := by
  intro S_lay m n z s δ
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (S_lay.numCells_pos m)
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  let B : ℝ := 4 * (n : ℝ) * (s : ℝ) * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hB_le : B ≤ 1 / 8 := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | _
    · simp only [B, n, hi0, lowerCut_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div]; norm_num
    · have hM3 : 3 ≤ M := by omega
      have hpre := lemma_precondition hd hM3 hβ0 hβ1 (i := i.val + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hpre
      have hT_le : (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
          uExt M (optGridStd d M β) (i.val + 1) * (optGammaSeq d M β m + 1 / 2)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)).trans_eq (Real.rpow_zero _)
      have hM_inv : 1 / (2 * (M : ℝ) ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have htv := lowerCoinTV_le hd hM hβ0 hL hHor i hi
      calc B ≤ (1 / (2 * (M : ℝ) ^ 2)) * 1 :=
            htv.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
        _ ≤ 1 / 8 := by linarith
  have hz32 : ((z : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (z : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((z : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hz_pos.le]
    norm_num
  have hLHS : (n : ℝ) ^ 2 * (s : ℝ) ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 = B ^ 2 / 16 := by
    dsimp [B]; rw [div_pow, hz32]; ring
  rw [hLHS]
  linarith [pow_le_pow_left₀ hB0 hB_le 2]

end CoinThresholds


end Papers.arxiv_2511_03708
