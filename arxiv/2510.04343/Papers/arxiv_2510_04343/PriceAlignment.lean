module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Optimality of Bundling Goods Beyond Finite Variance",
   arXiv:2510.04343 (v2), https://arxiv.org/abs/2510.04343v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04343.MaximinBundling
public import Papers.arxiv_2510_04343.AppendixTwoPointMinimax

import Mathlib.Algebra.Ring.GeomSum

/-!
# Price Alignment Across Expected Revenue, Competitive Ratio, and Absolute Regret

This module formalizes the distributionally robust competitive ratio and absolute regret
objectives under deterministic grand bundling, the full-information benchmark remarks, the
asymptotic optimality of `optPriceStar` for both objectives, and the unified bundling price
theorem from Section 3.2 and Section 6 of van Eck, Kleer, and van Leeuwaarden
(`arXiv:2510.04343v2`).

## Main declarations & source correspondence (`Main.tex`, `arXiv:2510.04343v2`)

- Section 3.2 (`\eqref{eq:robust_ratio_revenue}`, `\eqref{eq:robust_regret_revenue}`,
  Theorem ): `Papers.arxiv_2510_04343.maximinRatio`,
  `Papers.arxiv_2510_04343.iidTwoPointMaximinRatio`,
  `Papers.arxiv_2510_04343.minimaxRegret`, `Papers.arxiv_2510_04343.sup_truthfulRatio_eq_one`,
  `Papers.arxiv_2510_04343.inf_truthfulRegret_eq_zero`,
  `Papers.arxiv_2510_04343.unified_bundling_price_asymptotic`.
- Section 6.1 (Proposition , `\eqref{eq:ratio_m}`):
  `Papers.arxiv_2510_04343.maximinRatio_le_iidTwoPointMaximinRatio`,
  `Papers.arxiv_2510_04343.inf_ratio_optPriceStar_ge`,
  `Papers.arxiv_2510_04343.iidTwoPointMaximinRatio_limsup_le`,
  `Papers.arxiv_2510_04343.tendsto_inf_ratio_optPriceStar`,
  `Papers.arxiv_2510_04343.tendsto_maximinRatio`.
- Section 6.2 (Proposition , `\eqref{eq:regret_m}`):
  `Papers.arxiv_2510_04343.sup_regret_optPriceStar_le`,
  `Papers.arxiv_2510_04343.minimaxRegret_liminf_ge`,
  `Papers.arxiv_2510_04343.tendsto_sup_regret_optPriceStar`,
  `Papers.arxiv_2510_04343.tendsto_minimaxRegret`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_04343

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

/-! ### Competitive Ratio and Absolute Regret Objectives -/

section RatioAndRegretDefs

/-- Robust maximin competitive ratio under deterministic grand bundling:
`sup_{p ≥ 0} inf_{P ∈ meanMadProdSet m μ d} bundlingRevenue m p P / optRevenue m P`. -/
noncomputable def maximinRatio (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨆ p : {p : ℝ // 0 ≤ p},
    ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1

/-- Unfolding formula for `Papers.arxiv_2510_04343.maximinRatio`. -/
theorem maximinRatio_def (m : ℕ) (μ d : ℝ) :
    maximinRatio m μ d =
      ⨆ p : {p : ℝ // 0 ≤ p},
        ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1 := by
  rfl

/-- Robust maximin competitive ratio restricted to i.i.d. two-point mean–MAD product laws:
`sup_{p ≥ 0} inf_{P ∈ iidTwoPointProdSet m μ d} bundlingRevenue m p P / optRevenue m P`. -/
noncomputable def iidTwoPointMaximinRatio (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨆ p : {p : ℝ // 0 ≤ p},
    ⨅ P : iidTwoPointProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1

/-- Unfolding formula for `Papers.arxiv_2510_04343.iidTwoPointMaximinRatio`. -/
theorem iidTwoPointMaximinRatio_def (m : ℕ) (μ d : ℝ) :
    iidTwoPointMaximinRatio m μ d =
      ⨆ p : {p : ℝ // 0 ≤ p},
        ⨅ P : iidTwoPointProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1 := by
  rfl

/-- Robust minimax normalized absolute regret under deterministic grand bundling:
`inf_{p ≥ 0} sup_{P ∈ meanMadProdSet m μ d} (optRevenue m P - bundlingRevenue m p P) / m`. -/
noncomputable def minimaxRegret (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨅ p : {p : ℝ // 0 ≤ p},
    ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.minimaxRegret`. -/
theorem minimaxRegret_def (m : ℕ) (μ d : ℝ) :
    minimaxRegret m μ d =
      ⨅ p : {p : ℝ // 0 ≤ p},
        ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m := by
  rfl

end RatioAndRegretDefs

/-! ### Full-Information Benchmark Identities for General Truthful Mechanisms -/

section FullInformationBenchmarks

/-- For any `P ∈ meanMadProdSet m μ d` with `1 ≤ m` and `0 ≤ d < 2 * μ`, the supremum of
competitive ratios over all truthful direct mechanisms equals `1`. -/
theorem sup_truthfulRatio_eq_one {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    (⨆ A : truthfulSet m, expectedRevenue A.1 P / optRevenue m P) = 1 := by
  have hopt_pos : 0 < optRevenue m P := (optRevenue_pos_of_mem_meanMadProd hm hd hd_lt hP).2
  have : Nonempty (truthfulSet m) :=
    ⟨⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0⟩⟩
  have hle : ∀ A : truthfulSet m, expectedRevenue A.1 P / optRevenue m P ≤ 1 := fun A ↦
    (div_le_one hopt_pos).mpr (le_optRevenue_of_isTruthful A.2 hP)
  refine le_antisymm (ciSup_le hle) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hlt : (1 - ε) * optRevenue m P < optRevenue m P := by nlinarith
  have hne : {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P}.Nonempty :=
    ⟨_, bundlingMechanism m 0, bundlingMechanism_isTruthful m 0, rfl⟩
  rw [optRevenue_def] at hlt
  obtain ⟨r, ⟨A, hA, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
  have hdiv : 1 - ε ≤ expectedRevenue A P / optRevenue m P := (le_div_iff₀ hopt_pos).mpr hr.le
  linarith [hdiv.trans (le_ciSup ⟨1, Set.forall_mem_range.mpr hle⟩ ⟨A, hA⟩)]

/-- For any `P ∈ meanMadProdSet m μ d` with `1 ≤ m` and `0 ≤ d < 2 * μ`, the infimum of
normalized absolute regrets over all truthful direct mechanisms equals `0`. -/
theorem inf_truthfulRegret_eq_zero {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    (⨅ A : truthfulSet m, (optRevenue m P - expectedRevenue A.1 P) / m) = 0 := by
  have hopt_pos : 0 < optRevenue m P := (optRevenue_pos_of_mem_meanMadProd hm hd hd_lt hP).2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (truthfulSet m) :=
    ⟨⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0⟩⟩
  have hge : ∀ A : truthfulSet m, 0 ≤ (optRevenue m P - expectedRevenue A.1 P) / m := fun A ↦
    div_nonneg (sub_nonneg.mpr (le_optRevenue_of_isTruthful A.2 hP)) hm_pos.le
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf hge)
  have hlt : optRevenue m P - ε * m < optRevenue m P := by nlinarith
  have hne : {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P}.Nonempty :=
    ⟨_, bundlingMechanism m 0, bundlingMechanism_isTruthful m 0, rfl⟩
  rw [optRevenue_def] at hlt
  obtain ⟨r, ⟨A, hA, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
  rw [← optRevenue_def] at hr
  have hdiv : (optRevenue m P - expectedRevenue A P) / m ≤ ε := by
    rw [div_le_iff₀ hm_pos]; linarith
  linarith [(ciInf_le ⟨0, Set.forall_mem_range.mpr hge⟩ ⟨A, hA⟩).trans hdiv, hopt_pos]

end FullInformationBenchmarks

/-! ### Shared Two-Point and Bound Helpers -/

section SharedHelpers

private lemma optRevenue_nonneg_of_mem_meanMadProd {m : ℕ} {μ d : ℝ}
    {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) : 0 ≤ optRevenue m P :=
  (expectedRevenue_nonneg_of_mem_meanMadProd hP).trans
    (le_optRevenue_of_isTruthful (bundlingMechanism_isTruthful m 0) hP)

private lemma ratio_nonneg_of_mem_meanMadProd {m : ℕ} {μ d : ℝ}
    {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) (p : {p : ℝ // 0 ≤ p}) :
    0 ≤ bundlingRevenue m p.1 P / optRevenue m P :=
  div_nonneg (bundlingRevenue_nonneg m p.2 P) (optRevenue_nonneg_of_mem_meanMadProd hP)

private lemma ratio_le_one_of_mem_meanMadProd {m : ℕ} {μ d : ℝ}
    {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) (p : {p : ℝ // 0 ≤ p}) :
    bundlingRevenue m p.1 P / optRevenue m P ≤ 1 := by
  rcases eq_or_lt_of_le (optRevenue_nonneg_of_mem_meanMadProd hP) with h0 | hpos
  · simp [← h0]
  · refine (div_le_one hpos).mpr ?_
    rw [bundlingRevenue_eq_expectedRevenue m p.2 P]
    exact le_optRevenue_of_isTruthful (bundlingMechanism_isTruthful m p.1) hP

private lemma bddBelow_ratio_meanMad (m : ℕ) (μ d : ℝ) (p : {p : ℝ // 0 ≤ p}) :
    BddBelow (Set.range fun P : meanMadProdSet m μ d ↦
      bundlingRevenue m p.1 P.1 / optRevenue m P.1) :=
  ⟨0, Set.forall_mem_range.mpr fun P ↦ ratio_nonneg_of_mem_meanMadProd P.2 p⟩

private lemma bddBelow_ratio_iid (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (p : {p : ℝ // 0 ≤ p}) :
    BddBelow (Set.range fun P : iidTwoPointProdSet m μ d ↦
      bundlingRevenue m p.1 P.1 / optRevenue m P.1) :=
  ⟨0, Set.forall_mem_range.mpr fun P ↦
    ratio_nonneg_of_mem_meanMadProd (iidTwoPointProdSet_subset_meanMadProdSet m hμ hd P.2) p⟩

private lemma bddAbove_ratio_meanMad {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    BddAbove (Set.range fun p : {p : ℝ // 0 ≤ p} ↦
      ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1) := by
  obtain ⟨P₀, hP₀⟩ := (nonempty_meanMadProdSet_iff hm (by linarith)).mpr ⟨hd, hd_lt⟩
  exact ⟨1, Set.forall_mem_range.mpr fun p ↦
    (ciInf_le (bddBelow_ratio_meanMad m μ d p) ⟨P₀, hP₀⟩).trans
      (ratio_le_one_of_mem_meanMadProd hP₀ p)⟩

private lemma bddAbove_ratio_iid (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    BddAbove (Set.range fun p : {p : ℝ // 0 ≤ p} ↦
      ⨅ P : iidTwoPointProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1) := by
  obtain ⟨P₀, hP₀⟩ := (nonempty_iidTwoPointProdSet_iff m hμ).mpr hd_lt
  exact ⟨1, Set.forall_mem_range.mpr fun p ↦
    (ciInf_le (bddBelow_ratio_iid m hμ hd p) ⟨P₀, hP₀⟩).trans
      (ratio_le_one_of_mem_meanMadProd (iidTwoPointProdSet_subset_meanMadProdSet m hμ hd hP₀) p)⟩

private lemma iidTwoPointProd_measureReal_sum_ne_low {m : ℕ} {μ d α : ℝ}
    (hd_pos : 0 < d) (hα_pos : 0 < α) (hα_lt : α < 1) :
    (Measure.pi (iidTwoPointProd m μ d α)).real
      {v : Fin m → ℝ | ∑ i, v i = (m : ℝ) * (μ - d / (2 * α))}ᶜ = 1 - α ^ m := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hne : μ - d / (2 * α) ≠ μ + d / (2 * (1 - α)) := by
    linarith [div_pos hd_pos (by positivity : 0 < 2 * α),
      div_pos hd_pos (by positivity : 0 < 2 * (1 - α))]
  have hmeas : MeasurableSet {v : Fin m → ℝ | ∑ i, v i = (m : ℝ) * (μ - d / (2 * α))} :=
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      measurable_const
  have hbin : (Measure.pi (iidTwoPointProd m μ d α)).real
      {v : Fin m → ℝ | ∑ i, v i = (m : ℝ) * (μ - d / (2 * α))} = α ^ m := by
    simpa using iidTwoPointProd_sum_eq_binomial (Nat.zero_le m) hα_pos.le hα_lt.le hne
  rw [measureReal_compl hmeas, probReal_univ, hbin]

private lemma iidTwoPointProd_bundlingRevenue_le {m : ℕ} {μ d α : ℝ} (hd_pos : 0 < d)
    (hα_pos : 0 < α) (hα_lt : α < 1) {p : ℝ} (hp₀ : 0 ≤ p)
    (hp_ge : (m : ℝ) * (μ - d / 2) ≤ p) :
    bundlingRevenue m p (iidTwoPointProd m μ d α) ≤ p * (1 - α ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, sub_self, mul_zero]
    rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · simp [bundlingRevenue_def]
    · have hempty : {v : Fin 0 → ℝ | p ≤ ∑ i, v i} = ∅ := by ext v; simp [hp_pos]
      rw [bundlingRevenue_def, hempty, measureReal_empty, mul_zero]
  · have hx₀_lt : μ - d / (2 * α) < μ - d / 2 := by
      have hdiv : d / 2 < d / (2 * α) :=
        div_lt_div_of_pos_left hd_pos (by positivity) (by linarith)
      linarith
    have hmx₀_lt : (m : ℝ) * (μ - d / (2 * α)) < p :=
      (mul_lt_mul_of_pos_left hx₀_lt (Nat.cast_pos.mpr hm)).trans_le hp_ge
    have hsub : {v : Fin m → ℝ | p ≤ ∑ i, v i} ⊆
        {v : Fin m → ℝ | ∑ i, v i = (m : ℝ) * (μ - d / (2 * α))}ᶜ := fun v hv ↦ by
      change p ≤ ∑ i, v i at hv; change ∑ i, v i ≠ _; linarith
    rw [bundlingRevenue_def]
    exact mul_le_mul_of_nonneg_left
      ((measureReal_mono hsub).trans_eq
        (iidTwoPointProd_measureReal_sum_ne_low hd_pos hα_pos hα_lt))
      hp₀

private lemma iidTwoPointProd_chebyshev_optRevenue_ge {m : ℕ} (hm : 1 ≤ m) {μ d γ : ℝ}
    (hd_pos : 0 < d) (hd_lt : d < 2 * μ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    let α₀ := d / (2 * μ)
    let σsq := Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d α₀]
    (1 - γ) * (m : ℝ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) ≤
      optRevenue m (iidTwoPointProd m μ d α₀) := by
  intro α₀ σsq
  have hμ : 0 < μ := by linarith
  have hα₀_pos : 0 < α₀ := div_pos hd_pos (by positivity)
  have hα₀_lt : α₀ < 1 := (div_lt_one (by positivity)).mpr hd_lt
  have h1α₀_pos : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt
  let P₀ := iidTwoPointProd m μ d α₀
  have hP₀_mem : P₀ ∈ meanMadProdSet m μ d :=
    iidTwoPointProd_mem_meanMadProdSet m hd_pos.le le_rfl hα₀_lt hμ
  have hσ_sq : (Real.sqrt σsq) ^ 2 = σsq :=
    Real.sq_sqrt (variance_nonneg id (ProbabilityTheory.twoPointMeanMadMeasure μ d α₀))
  have hmean : ∀ i : Fin m, μ ≤ ∫ x, x ∂(P₀ i) := fun _ ↦ by
    dsimp [P₀]
    rw [ProbabilityTheory.integral_twoPointMeanMadMeasure hα₀_pos.le hα₀_lt.le (fun x : ℝ ↦ x)]
    simp only [smul_eq_mul]
    exact (by field_simp [hα₀_pos.ne', h1α₀_pos.ne']; ring :
      α₀ * (μ - d / (2 * α₀)) + (1 - α₀) * (μ + d / (2 * (1 - α₀))) = μ).ge
  have hvar : ∀ i : Fin m, Var[id; P₀ i] ≤ (Real.sqrt σsq) ^ 2 := fun _ ↦ by
    dsimp [P₀]; rw [hσ_sq]
  have hprob := ProbabilityTheory.measureReal_sum_ge_ratio_pi hm
    (fun _ ↦ ProbabilityTheory.memLp_id_twoPointMeanMadMeasure μ d α₀)
    hmean hvar hμ (Real.sqrt_nonneg σsq) hγ₀
  have hprice_nn : 0 ≤ (1 - γ) * (m : ℝ) * μ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁.le) (Nat.cast_nonneg m)) hμ.le
  calc (1 - γ) * (m : ℝ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2))
      ≤ bundlingRevenue m ((1 - γ) * (m : ℝ) * μ) P₀ := by
        rw [bundlingRevenue_def, ← hσ_sq]; exact mul_le_mul_of_nonneg_left hprob hprice_nn
    _ ≤ optRevenue m P₀ := by
        rw [bundlingRevenue_eq_expectedRevenue m hprice_nn P₀]
        exact le_optRevenue_of_isTruthful (bundlingMechanism_isTruthful m _) hP₀_mem

private lemma tendsto_one_sub_var_div {μ γ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ) (σsq : ℝ) :
    Tendsto (fun m : ℕ ↦ 1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) atTop (nhds 1) := by
  have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * γ ^ 2 * μ ^ 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).atTop_mul_const (by positivity)
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hmul)

end SharedHelpers

/-! ### Competitive Ratio Under Deterministic Bundling (Section 6.1) -/

section CompetitiveRatio

/-- Restricting the worst-case distribution in the competitive ratio problem from `meanMadProdSet`
to `iidTwoPointProdSet` only increases the value. -/
theorem maximinRatio_le_iidTwoPointMaximinRatio (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    maximinRatio m μ d ≤ iidTwoPointMaximinRatio m μ d := by
  by_cases hd_lt : d < 2 * μ
  · obtain ⟨P₀, hP₀⟩ := (nonempty_iidTwoPointProdSet_iff m hμ).mpr hd_lt
    have : Nonempty (iidTwoPointProdSet m μ d) := ⟨⟨P₀, hP₀⟩⟩
    have : Nonempty (meanMadProdSet m μ d) :=
      ⟨⟨P₀, iidTwoPointProdSet_subset_meanMadProdSet m hμ hd hP₀⟩⟩
    rw [maximinRatio_def, iidTwoPointMaximinRatio_def]
    refine ciSup_le fun p ↦ ?_
    have hinf_le : (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1) ≤
        ⨅ P : iidTwoPointProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1 :=
      le_ciInf fun P ↦ ciInf_le (bddBelow_ratio_meanMad m μ d p)
        ⟨P.1, iidTwoPointProdSet_subset_meanMadProdSet m hμ hd P.2⟩
    exact hinf_le.trans (le_ciSup (bddAbove_ratio_iid m hμ hd hd_lt) p)
  · have hemp2 : IsEmpty (iidTwoPointProdSet m μ d) :=
      ⟨fun P ↦ hd_lt ((nonempty_iidTwoPointProdSet_iff m hμ).mp ⟨P.1, P.2⟩)⟩
    rw [show iidTwoPointMaximinRatio m μ d = 0 by rw [iidTwoPointMaximinRatio_def]; simp,
      maximinRatio_def]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hzero : ∀ (p : {p : ℝ // 0 ≤ p}) (P : meanMadProdSet 0 μ d),
          bundlingRevenue 0 p.1 P.1 / optRevenue 0 P.1 = 0 := fun p P ↦ by
        simp [le_antisymm (by simpa using optRevenue_le_mul_mean P.2)
          (optRevenue_nonneg_of_mem_meanMadProd P.2)]
      simp [hzero]
    · have hemp1 : IsEmpty (meanMadProdSet m μ d) :=
        ⟨fun P ↦ hd_lt ((nonempty_meanMadProdSet_iff hm hμ).mp ⟨P.1, P.2⟩).2⟩
      simp

/-- Finite-`m` worst-case competitive ratio lower bound along the explicit price sequence
`optPriceStar m μ d` for `1 ≤ m` and `0 ≤ d < 2 * μ`. -/
theorem inf_ratio_optPriceStar_ge {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    (optPriceStar m μ d / ((m : ℝ) * μ)) *
        (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4)) ≤
      ⨅ P : meanMadProdSet m μ d,
        bundlingRevenue m (optPriceStar m μ d) P.1 / optRevenue m P.1 := by
  have hμ : 0 < μ := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (meanMadProdSet m μ d) :=
    ((nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩).to_subtype
  have hp_pos : 0 < optPriceStar m μ d := optPriceStar_pos hm hμ hd hd_lt
  refine le_ciInf fun P ↦ ?_
  have htail := bundling_tail_prob_ge hm hμ hd hd_lt
    (epsStar_pos hm hμ hd_lt) (epsStar_le_half_one_sub m hμ hd_lt) P.2
  rw [← optPriceStar_def m μ d] at htail
  have hmul : (optPriceStar m μ d / ((m : ℝ) * μ)) *
      (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4)) ≤
      bundlingRevenue m (optPriceStar m μ d) P.1 / ((m : ℝ) * μ) := by
    have h1 := mul_le_mul_of_nonneg_left htail (div_nonneg hp_pos.le (mul_nonneg hm_pos.le hμ.le))
    rwa [show (optPriceStar m μ d / ((m : ℝ) * μ)) *
        (Measure.pi P.1).real {v | optPriceStar m μ d ≤ ∑ i, v i} =
        bundlingRevenue m (optPriceStar m μ d) P.1 / ((m : ℝ) * μ) by
      rw [bundlingRevenue_def]; ring] at h1
  exact hmul.trans (div_le_div_of_nonneg_left (bundlingRevenue_nonneg m hp_pos.le P.1)
    (optRevenue_pos_of_mem_meanMadProd hm hd hd_lt P.2).2 (optRevenue_le_mul_mean P.2))

private lemma iidTwoPointMaximinRatio_nonneg_and_le_one (m : ℕ) {μ d : ℝ} (hμ : 0 < μ)
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    0 ≤ iidTwoPointMaximinRatio m μ d ∧ iidTwoPointMaximinRatio m μ d ≤ 1 := by
  obtain ⟨P₀, hP₀⟩ := (nonempty_iidTwoPointProdSet_iff m hμ).mpr hd_lt
  have hP₀_mem := iidTwoPointProdSet_subset_meanMadProdSet m hμ hd hP₀
  refine ⟨?_, ciSup_le fun p ↦ (ciInf_le (bddBelow_ratio_iid m hμ hd p) ⟨P₀, hP₀⟩).trans
    (ratio_le_one_of_mem_meanMadProd hP₀_mem p)⟩
  have h0 : (⨅ P : iidTwoPointProdSet m μ d,
      bundlingRevenue m (0 : ℝ) P.1 / optRevenue m P.1) = 0 := by simp [bundlingRevenue_def]
  exact h0.symm.le.trans (le_ciSup (bddAbove_ratio_iid m hμ hd hd_lt) ⟨0, le_rfl⟩)

private lemma iidTwoPointMaximinRatio_isBoundedUnder_le {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ iidTwoPointMaximinRatio m μ d) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦
    (iidTwoPointMaximinRatio_nonneg_and_le_one m (by linarith) hd hd_lt).2)⟩

private lemma iidTwoPointMaximinRatio_le_chebyshev_bound {m : ℕ} (hm : 1 ≤ m) {μ d γ : ℝ}
    (hd_pos : 0 < d) (hd_lt : d < 2 * μ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hden_pos :
      0 < 1 - Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * μ))] /
        ((m : ℝ) * γ ^ 2 * μ ^ 2)) :
    iidTwoPointMaximinRatio m μ d ≤
      ((1 - d / (2 * μ)) / (1 - γ)) /
        (1 - Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * μ))] /
          ((m : ℝ) * γ ^ 2 * μ ^ 2)) := by
  have hμ : 0 < μ := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hratio_lt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
  set RHS := ((1 - d / (2 * μ)) / (1 - γ)) /
    (1 - Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * μ))] /
      ((m : ℝ) * γ ^ 2 * μ ^ 2))
  have hRHS_nn : 0 ≤ RHS := div_nonneg (div_nonneg (sub_nonneg.mpr hratio_lt.le) h1γ_pos.le)
    hden_pos.le
  rw [iidTwoPointMaximinRatio_def]
  refine ciSup_le fun p ↦ ?_
  rcases lt_or_ge p.1 ((m : ℝ) * (μ - d / 2)) with hp_lt | hp_ge
  · set α₀ := d / (2 * μ)
    set σsq := Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d α₀]
    set P₀ := iidTwoPointProd m μ d α₀
    have hP₀_mem : P₀ ∈ iidTwoPointProdSet m μ d :=
      iidTwoPointProd_mem_iidTwoPointProdSet m le_rfl hratio_lt
    have hprob_i : ∀ i, IsProbabilityMeasure (P₀ i) :=
      isProbabilityMeasure_of_mem_meanMadProdSet
        (iidTwoPointProdSet_subset_meanMadProdSet m hμ hd_pos.le hP₀_mem)
    have hopt_ge := iidTwoPointProd_chebyshev_optRevenue_ge hm hd_pos hd_lt hγ₀ hγ₁
    have hlow_pos : 0 < (1 - γ) * (m : ℝ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) :=
      mul_pos (mul_pos (mul_pos h1γ_pos hm_pos) hμ) hden_pos
    calc (⨅ P : iidTwoPointProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1)
        ≤ bundlingRevenue m p.1 P₀ / optRevenue m P₀ :=
          ciInf_le (bddBelow_ratio_iid m hμ hd_pos.le p) ⟨P₀, hP₀_mem⟩
      _ ≤ ((m : ℝ) * (μ - d / 2)) / optRevenue m P₀ :=
          div_le_div_of_nonneg_right ((bundlingRevenue_le_self m p.2 P₀).trans hp_lt.le)
            (hlow_pos.trans_le hopt_ge).le
      _ ≤ ((m : ℝ) * (μ - d / 2)) /
            ((1 - γ) * (m : ℝ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2))) :=
          div_le_div_of_nonneg_left (mul_nonneg hm_pos.le (by linarith)) hlow_pos hopt_ge
      _ = RHS := by dsimp [RHS, σsq, α₀]; field_simp [hm_pos.ne', hμ.ne', h1γ_pos.ne', hden_pos.ne']
  · refine le_trans ?_ hRHS_nn
    let L := ⨅ P : iidTwoPointProdSet m μ d, bundlingRevenue m p.1 P.1 / optRevenue m P.1
    let g := (m : ℝ) * μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2
    have hg_pos : 0 < g := by
      have hlt : Real.sqrt (d / (2 * μ)) < 1 := by
        rw [Real.sqrt_lt' one_pos]; simpa using hratio_lt
      have hsub := sub_pos.mpr hlt; dsimp [g]; positivity
    have hle : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1), L ≤ (p.1 / g) * (1 - α ^ m) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hratio_lt),
        eventually_mem_nhdsWithin] with α hα_gt hα_lt
      have hα_pos : 0 < α := lt_of_le_of_lt (div_nonneg hd_pos.le (by positivity)) hα_gt
      have hPα_mem : iidTwoPointProd m μ d α ∈ iidTwoPointProdSet m μ d :=
        iidTwoPointProd_mem_iidTwoPointProdSet m hα_gt.le hα_lt
      have hopt_ge := (optRevenue_pos_of_mem_meanMadProd hm hd_pos.le hd_lt
        (iidTwoPointProdSet_subset_meanMadProdSet m hμ hd_pos.le hPα_mem)).1
      calc L ≤ bundlingRevenue m p.1 (iidTwoPointProd m μ d α) /
              optRevenue m (iidTwoPointProd m μ d α) :=
            ciInf_le (bddBelow_ratio_iid m hμ hd_pos.le p) ⟨iidTwoPointProd m μ d α, hPα_mem⟩
        _ ≤ bundlingRevenue m p.1 (iidTwoPointProd m μ d α) / g :=
            div_le_div_of_nonneg_left (bundlingRevenue_nonneg m p.2 _) hg_pos hopt_ge
        _ ≤ (p.1 * (1 - α ^ m)) / g := div_le_div_of_nonneg_right
            (iidTwoPointProd_bundlingRevenue_le hd_pos hα_pos hα_lt p.2 hp_ge) hg_pos.le
        _ = (p.1 / g) * (1 - α ^ m) := by ring
    have htend : Tendsto (fun α : ℝ ↦ (p.1 / g) * (1 - α ^ m))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
      have hcont : Continuous (fun α : ℝ ↦ (p.1 / g) * (1 - α ^ m)) := by fun_prop
      convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds; simp
    have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hle

/-- Asymptotic `limsup` upper bound on the i.i.d. two-point maximin competitive ratio for
`0 ≤ d < 2 * μ`. -/
theorem iidTwoPointMaximinRatio_limsup_le {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Filter.limsup (fun m : ℕ ↦ iidTwoPointMaximinRatio m μ d) atTop ≤ 1 - d / (2 * μ) := by
  have hμ : 0 < μ := by linarith
  have hcobb : atTop.IsCoboundedUnder (· ≤ ·) (fun m : ℕ ↦ iidTwoPointMaximinRatio m μ d) :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun m ↦
      (iidTwoPointMaximinRatio_nonneg_and_le_one m hμ hd hd_lt).1)).isCoboundedUnder_le
  rcases hd.eq_or_lt with rfl | hd_pos
  · rw [zero_div, sub_zero]
    exact limsup_le_of_le hcobb (Eventually.of_forall fun m ↦
      (iidTwoPointMaximinRatio_nonneg_and_le_one m hμ le_rfl hd_lt).2)
  · have hbound_γ : ∀ γ : ℝ, 0 < γ → γ < 1 →
        Filter.limsup (fun m : ℕ ↦ iidTwoPointMaximinRatio m μ d) atTop ≤
          (1 - d / (2 * μ)) / (1 - γ) := by
      intro γ hγ₀ hγ₁
      set σsq := Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d (d / (2 * μ))]
      have hden_tend := tendsto_one_sub_var_div hμ hγ₀ σsq
      have hrhs_tend : Tendsto (fun m : ℕ ↦ ((1 - d / (2 * μ)) / (1 - γ)) /
            (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)))
          atTop (nhds ((1 - d / (2 * μ)) / (1 - γ))) := by
        simpa only [div_eq_mul_inv, inv_one, mul_one] using
          (hden_tend.inv₀ one_ne_zero).const_mul ((1 - d / (2 * μ)) / (1 - γ))
      have hev_le : ∀ᶠ m : ℕ in atTop, iidTwoPointMaximinRatio m μ d ≤
          ((1 - d / (2 * μ)) / (1 - γ)) / (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) := by
        filter_upwards [eventually_ge_atTop 1,
          hden_tend.eventually (Ioi_mem_nhds zero_lt_one)] with m hm hpos
        exact iidTwoPointMaximinRatio_le_chebyshev_bound hm hd_pos hd_lt hγ₀ hγ₁ hpos
      exact (limsup_le_limsup hev_le hcobb hrhs_tend.isBoundedUnder_le).trans_eq
        hrhs_tend.limsup_eq
    have hk : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1k : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hk
    have hseq_tend : Tendsto (fun k : ℕ ↦ (1 - d / (2 * μ)) / (1 - 1 / ((k : ℝ) + 2)))
        atTop (nhds (1 - d / (2 * μ))) := by
      simpa only [div_eq_mul_inv, inv_one, mul_one] using
        (h1k.inv₀ one_ne_zero).const_mul (1 - d / (2 * μ))
    exact ge_of_tendsto hseq_tend (Eventually.of_forall fun k ↦
      hbound_γ _ (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)))

private lemma tendsto_mul_epsStar_pow_four_atTop {μ d : ℝ} (hμ : 0 < μ) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * epsStar m μ d ^ 4) atTop atTop := by
  let c := (1 / 2) * (1 - d / (2 * μ))
  have hc_pos : 0 < c :=
    mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (by positivity)).mpr hd_lt))
  refine (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (show 0 < c ^ 4 by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrpow_mul : ((m : ℝ) ^ (-(1 : ℝ) / 5)) ^ 4 = (m : ℝ) ^ (-(4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 5)) 4, ← Real.rpow_mul hm_pos.le]; norm_num
  have hrpow_add : (m : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 5) = (m : ℝ) ^ ((1 : ℝ) / 5) := by
    conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add hm_pos]; norm_num
  rw [Function.comp_apply, ← hrpow_add, ← hrpow_mul, epsStar_def]; ring

private lemma tendsto_of_ratio_bounds {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) {w : ℕ → ℝ}
    (hw_low : ∀ᶠ m : ℕ in atTop,
      (optPriceStar m μ d / ((m : ℝ) * μ)) *
        (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4)) ≤ w m)
    (hw_mem : ∀ᶠ m : ℕ in atTop, w m ∈ Set.Icc (0 : ℝ) 1)
    (hw_iid : ∀ᶠ m : ℕ in atTop, w m ≤ iidTwoPointMaximinRatio m μ d) :
    Tendsto w atTop (nhds (1 - d / (2 * μ))) := by
  have hμ : 0 < μ := by linarith
  have hprob : Tendsto
      (fun m : ℕ ↦ 1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_mul_epsStar_pow_four_atTop hμ hd_lt))
  have hdivμ : Tendsto (fun m : ℕ ↦ optPriceStar m μ d / ((m : ℝ) * μ))
      atTop (nhds (1 - d / (2 * μ))) := by
    rw [← (by field_simp [hμ.ne'] : (μ - d / 2) / μ = 1 - d / (2 * μ))]
    exact ((tendsto_optPriceStar_div μ d).div_const μ).congr fun m ↦ by ring
  have hlow_tend : Tendsto (fun m ↦ (optPriceStar m μ d / ((m : ℝ) * μ)) *
      (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4)))
      atTop (nhds (1 - d / (2 * μ))) := by simpa using hdivμ.mul hprob
  have hw_le := isBoundedUnder_of_eventually_le (hw_mem.mono fun _ hx ↦ hx.2)
  have hw_ge := isBoundedUnder_of_eventually_ge (hw_mem.mono fun _ hx ↦ hx.1)
  exact tendsto_of_le_liminf_of_limsup_le
    (hlow_tend.liminf_eq.ge.trans
      (liminf_le_liminf hw_low hlow_tend.isBoundedUnder_ge hw_le.isCoboundedUnder_ge))
    ((limsup_le_limsup hw_iid hw_ge.isCoboundedUnder_le
      (iidTwoPointMaximinRatio_isBoundedUnder_le hd hd_lt)).trans
      (iidTwoPointMaximinRatio_limsup_le hd hd_lt))
    hw_le hw_ge

/-- As `m → ∞`, the worst-case competitive ratio along `optPriceStar m μ d` converges to
`1 - d / (2 * μ)`. -/
theorem tendsto_inf_ratio_optPriceStar {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ ⨅ P : meanMadProdSet m μ d,
      bundlingRevenue m (optPriceStar m μ d) P.1 / optRevenue m P.1)
      atTop (nhds (1 - d / (2 * μ))) := by
  have hμ : 0 < μ := by linarith
  refine tendsto_of_ratio_bounds hd hd_lt
    (eventually_ge_atTop 1 |>.mono fun m hm ↦ inf_ratio_optPriceStar_ge hm hd hd_lt) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨P₀, hP₀⟩ := (nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩
    have : Nonempty (meanMadProdSet m μ d) := ⟨⟨P₀, hP₀⟩⟩
    let p : {p : ℝ // 0 ≤ p} := ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩
    exact ⟨le_ciInf fun P ↦ ratio_nonneg_of_mem_meanMadProd P.2 p,
      (ciInf_le (bddBelow_ratio_meanMad m μ d p) ⟨P₀, hP₀⟩).trans
        (ratio_le_one_of_mem_meanMadProd hP₀ p)⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (le_ciSup (bddAbove_ratio_meanMad hm hd hd_lt)
      ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩).trans
      (maximinRatio_le_iidTwoPointMaximinRatio m hμ hd)

/-- As `m → ∞`, the maximin competitive ratio `maximinRatio m μ d` converges to `1 - d / (2 * μ)`.
-/
theorem tendsto_maximinRatio {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ maximinRatio m μ d) atTop (nhds (1 - d / (2 * μ))) := by
  have hμ : 0 < μ := by linarith
  refine tendsto_of_ratio_bounds hd hd_lt ?_ ?_
    (Eventually.of_forall fun m ↦ maximinRatio_le_iidTwoPointMaximinRatio m hμ hd)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (inf_ratio_optPriceStar_ge hm hd hd_lt).trans (le_ciSup
      (bddAbove_ratio_meanMad hm hd hd_lt)
      ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have : Nonempty (meanMadProdSet m μ d) :=
      ((nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩).to_subtype
    let p : {p : ℝ // 0 ≤ p} := ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩
    exact ⟨(le_ciInf fun P ↦ ratio_nonneg_of_mem_meanMadProd P.2 p).trans
        (le_ciSup (bddAbove_ratio_meanMad hm hd hd_lt) p),
      (maximinRatio_le_iidTwoPointMaximinRatio m hμ hd).trans
        (iidTwoPointMaximinRatio_nonneg_and_le_one m hμ hd hd_lt).2⟩

end CompetitiveRatio

/-! ### Absolute Regret Under Deterministic Bundling (Section 6.2) -/

section AbsoluteRegret

private lemma regret_sup_bddAbove {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (p : {p : ℝ // 0 ≤ p}) :
    BddAbove (Set.range fun P : meanMadProdSet m μ d ↦
      (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m) :=
  ⟨μ, Set.forall_mem_range.mpr fun P ↦ by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    linarith [optRevenue_le_mul_mean P.2, bundlingRevenue_nonneg m p.2 P.1]⟩

private lemma regret_sup_le_mu {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (p : {p : ℝ // 0 ≤ p}) :
    (⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m) ≤ μ := by
  have : Nonempty (meanMadProdSet m μ d) :=
    ((nonempty_meanMadProdSet_iff hm (by linarith)).mpr ⟨hd, hd_lt⟩).to_subtype
  exact ciSup_le fun P ↦ by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
    linarith [optRevenue_le_mul_mean P.2, bundlingRevenue_nonneg m p.2 P.1]

private lemma regret_sup_nonneg {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ)
    (p : {p : ℝ // 0 ≤ p}) :
    0 ≤ ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m := by
  obtain ⟨P₀, hP₀⟩ := (nonempty_meanMadProdSet_iff hm (by linarith)).mpr ⟨hd, hd_lt⟩
  have h0 : 0 ≤ (optRevenue m P₀ - bundlingRevenue m p.1 P₀) / m := by
    refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg m)
    rw [bundlingRevenue_eq_expectedRevenue m p.2 P₀]
    exact le_optRevenue_of_isTruthful (bundlingMechanism_isTruthful m p.1) hP₀
  exact h0.trans (le_ciSup (regret_sup_bddAbove hm p) ⟨P₀, hP₀⟩)

private lemma minimaxRegret_le_sup_regret {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) (p : {p : ℝ // 0 ≤ p}) :
    minimaxRegret m μ d ≤
      ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m := by
  have hBdd_inf : BddBelow (Set.range fun p' : {p : ℝ // 0 ≤ p} ↦
      ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p'.1 P.1) / m) :=
    ⟨0, Set.forall_mem_range.mpr (regret_sup_nonneg hm hd hd_lt)⟩
  rw [minimaxRegret_def]; exact ciInf_le hBdd_inf p

private lemma eventually_minimaxRegret_mem_Icc {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    ∀ᶠ m : ℕ in atTop, minimaxRegret m μ d ∈ Set.Icc (0 : ℝ) μ := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact ⟨by rw [minimaxRegret_def]; exact le_ciInf (regret_sup_nonneg hm hd hd_lt),
    (minimaxRegret_le_sup_regret hm hd hd_lt ⟨0, le_rfl⟩).trans
      (regret_sup_le_mu hm hd hd_lt ⟨0, le_rfl⟩)⟩

/-- Finite-`m` upper bound on the worst-case normalized absolute regret along `optPriceStar m μ d`:
`sup_P (optRevenue m P - bundlingRevenue m (optPriceStar m μ d) P) / m ≤
  μ - inf_P bundlingRevenue m (optPriceStar m μ d) P / m`. -/
theorem sup_regret_optPriceStar_le {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    (⨆ P : meanMadProdSet m μ d,
        (optRevenue m P.1 - bundlingRevenue m (optPriceStar m μ d) P.1) / m) ≤
      μ - ⨅ P : meanMadProdSet m μ d, bundlingRevenue m (optPriceStar m μ d) P.1 / m := by
  have hμ : 0 < μ := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (meanMadProdSet m μ d) :=
    ((nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩).to_subtype
  have hBdd_inf : BddBelow (Set.range fun P : meanMadProdSet m μ d ↦
      bundlingRevenue m (optPriceStar m μ d) P.1 / m) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦
      div_nonneg (bundlingRevenue_nonneg m (optPriceStar_pos hm hμ hd hd_lt).le P.1) hm_pos.le⟩
  refine ciSup_le fun P ↦ ?_
  have hopt_le : optRevenue m P.1 / m ≤ μ :=
    (div_le_iff₀ hm_pos).mpr ((optRevenue_le_mul_mean P.2).trans_eq (mul_comm _ _))
  have hbund_ge := ciInf_le hBdd_inf P
  rw [sub_div]; linarith

private lemma iidTwoPointProd_measureReal_sum_ge_one_high {m : ℕ} (hm : 1 ≤ m) {μ d α : ℝ}
    (hd_pos : 0 < d) (hα_pos : 0 < α) (hα_lt : α < 1) :
    1 - α ^ m ≤
      (Measure.pi (iidTwoPointProd m μ d α)).real
        {v | ((m - 1 : ℕ) : ℝ) * (μ - d / (2 * α)) + (μ + d / (2 * (1 - α))) ≤ ∑ i, v i} := by
  classical
  let x₀ := μ - d / (2 * α); let x₁ := μ + d / (2 * (1 - α))
  let P := iidTwoPointProd m μ d α
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hx₀₁ : x₀ < x₁ := by
    linarith [div_pos hd_pos (by positivity : 0 < 2 * α),
      div_pos hd_pos (by positivity : 0 < 2 * (1 - α))]
  let S₀ : Set (Fin m → ℝ) := {v | ∑ i, v i = (m : ℝ) * x₀}
  let q := ((m - 1 : ℕ) : ℝ) * x₀ + x₁
  let S_ge : Set (Fin m → ℝ) := {v | q ≤ ∑ i, v i}
  let E : Set (Fin m → ℝ) := {v | ∀ i, v i ∈ ({x₀, x₁} : Set ℝ)}
  have hS : MeasurableSet ({x₀, x₁} : Set ℝ) := (measurableSet_singleton x₁).insert x₀
  have hE_compl : Measure.pi P Eᶜ = 0 := by
    have hsub : Eᶜ ⊆ ⋃ i : Fin m, (fun v : Fin m → ℝ ↦ v i) ⁻¹' ({x₀, x₁} : Set ℝ)ᶜ := by
      intro v hv
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
        Set.mem_preimage, E] at hv ⊢
      exact hv
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    rw [(measurePreserving_eval P i).measure_preimage hS.compl.nullMeasurableSet]
    have hcr : (ProbabilityTheory.twoPointMeanMadMeasure μ d α).real ({x₀, x₁} : Set ℝ)ᶜ = 0 := by
      rw [ProbabilityTheory.twoPointMeanMadMeasure_real_apply hα_pos.le hα_lt.le hS.compl,
        Set.indicator_of_notMem (by dsimp [x₀, x₁]; simp),
        Set.indicator_of_notMem (by dsimp [x₀, x₁]; simp)]
      ring
    by_contra h0
    exact (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne' hcr
  have hsub_compl : S₀ᶜ ⊆ S_ge ∪ Eᶜ := fun v hvS₀ ↦ by
    by_cases hvE : v ∈ E
    · left
      let s := Finset.univ.filter (fun i ↦ v i = x₁)
      have hcomp : ∀ i ∈ Finset.univ \ s, v i = x₀ := fun i hi ↦
        (hvE i).resolve_right fun h1 ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      have hcard_pos : 1 ≤ s.card := Finset.one_le_card.mpr <| Finset.nonempty_iff_ne_empty.mpr
        fun hs ↦ hvS₀ <| by
          change ∑ i, v i = (m : ℝ) * x₀
          have hall : ∀ i, v i = x₀ := fun i ↦ hcomp i (by simp [hs])
          simp [Finset.sum_congr rfl fun i _ ↦ hall i]
      have hcard_le : s.card ≤ m := by simpa using s.card_le_univ
      have hsplit : ∑ i : Fin m, v i = ((m - s.card : ℕ) : ℝ) * x₀ + (s.card : ℝ) * x₁ := by
        rw [← Finset.sum_sdiff (Finset.subset_univ s) (f := v), add_comm,
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
          Finset.sum_congr rfl hcomp, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
          nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
        ring
      change q ≤ ∑ i, v i; rw [hsplit]; dsimp [q]
      rw [Nat.cast_sub hcard_le, Nat.cast_sub hm, Nat.cast_one]
      have hcard_ge : (1 : ℝ) ≤ s.card := by exact_mod_cast hcard_pos
      linarith [mul_nonneg (sub_nonneg.mpr hcard_ge) (sub_pos.mpr hx₀₁).le]
    · exact Or.inr hvE
  calc 1 - α ^ m
      = (Measure.pi P).real S₀ᶜ := (iidTwoPointProd_measureReal_sum_ne_low hd_pos hα_pos hα_lt).symm
    _ ≤ (Measure.pi P).real (S_ge ∪ Eᶜ) := measureReal_mono hsub_compl
    _ ≤ (Measure.pi P).real S_ge + (Measure.pi P).real Eᶜ := measureReal_union_le _ _
    _ = (Measure.pi P).real S_ge := by simp [Measure.real, hE_compl]

private lemma regret_ge_of_ge {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd_pos : 0 < d) (hd_lt : d < 2 * μ)
    (p : {p : ℝ // 0 ≤ p}) (hp_ge : (m : ℝ) * (μ - d / 2) ≤ p.1) :
    d / 2 ≤ ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m := by
  have hμ : 0 < μ := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  let U := ⨆ P : meanMadProdSet m μ d, (optRevenue m P.1 - bundlingRevenue m p.1 P.1) / m
  have hratio_lt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
  let F : ℝ → ℝ := fun α ↦
    (μ - (((m : ℝ) - 1) / m) * (d / (2 * α))) * (1 - α ^ m) +
      (d / (2 * m)) * ∑ k ∈ Finset.range m, α ^ k - (p.1 / m) * (1 - α ^ m)
  have hle : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1), F α ≤ U := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hratio_lt),
      eventually_mem_nhdsWithin] with α hα_gt hα_lt
    have hα_pos : 0 < α := lt_of_le_of_lt (div_nonneg hd_pos.le (by positivity)) hα_gt
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    let Pα := iidTwoPointProd m μ d α
    have hPα : Pα ∈ meanMadProdSet m μ d :=
      iidTwoPointProd_mem_meanMadProdSet m hd_pos.le hα_gt.le hα_lt hμ
    let x₀ := μ - d / (2 * α); let x₁ := μ + d / (2 * (1 - α))
    have hx₀_nn : 0 ≤ x₀ := by
      have h := (div_le_iff₀ (by positivity : 0 < 2 * μ)).mp hα_gt.le
      dsimp [x₀]; rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
    let q := ((m - 1 : ℕ) : ℝ) * x₀ + x₁
    have hq_nn : 0 ≤ q :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hx₀_nn) (by dsimp [x₁]; positivity)
    have hopt_q : (q / m) * (1 - α ^ m) ≤ optRevenue m Pα / m := by
      have h1 : (q / m) * (1 - α ^ m) ≤ bundlingRevenue m q Pα / m := by
        rw [bundlingRevenue_def, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left
          (iidTwoPointProd_measureReal_sum_ge_one_high hm hd_pos hα_pos hα_lt)
          (div_nonneg hq_nn hm_pos.le)
      refine h1.trans (div_le_div_of_nonneg_right ?_ hm_pos.le)
      rw [bundlingRevenue_eq_expectedRevenue m hq_nn Pα]
      exact le_optRevenue_of_isTruthful (bundlingMechanism_isTruthful m q) hPα
    have hbund_p : bundlingRevenue m p.1 Pα / m ≤ (p.1 / m) * (1 - α ^ m) :=
      (div_le_div_of_nonneg_right
        (iidTwoPointProd_bundlingRevenue_le hd_pos hα_pos hα_lt p.2 hp_ge) hm_pos.le).trans_eq
        (by ring)
    have hgeom : (1 - α ^ m) / (1 - α) = ∑ k ∈ Finset.range m, α ^ k := by
      have h := geom_sum_eq hα_lt.ne m; rw [← neg_div_neg_eq, neg_sub, neg_sub] at h; exact h.symm
    have hF_eq : (q / m) * (1 - α ^ m) - (p.1 / m) * (1 - α ^ m) = F α := by
      have hq_eq : q / m =
          μ - (((m : ℝ) - 1) / m) * (d / (2 * α)) + (d / (2 * m)) / (1 - α) := by
        dsimp [q, x₀, x₁]; rw [Nat.cast_sub hm]; field_simp [hm0, hα_pos.ne', h1α_pos.ne']; ring
      have hpart : ((d / (2 * m)) / (1 - α)) * (1 - α ^ m) =
          (d / (2 * m)) * ∑ k ∈ Finset.range m, α ^ k := by
        rw [div_mul_eq_mul_div, mul_div_assoc, hgeom]
      dsimp [F]; rw [hq_eq, add_mul, hpart]
    have hciSup := le_ciSup (regret_sup_bddAbove hm p) ⟨Pα, hPα⟩
    rw [sub_div] at hciSup; linarith
  have ht_F : Tendsto F (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (d / 2)) := by
    have hcont : ContinuousAt F 1 := by dsimp [F]; fun_prop (disch := norm_num)
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds
    dsimp [F]; simp; field_simp [hm0]
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact le_of_tendsto_of_tendsto ht_F tendsto_const_nhds hle

/-- Asymptotic `liminf` lower bound on the minimax normalized absolute regret under deterministic
bundling for `0 ≤ d < 2 * μ`. -/
theorem minimaxRegret_liminf_ge {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    d / 2 ≤ Filter.liminf (fun m : ℕ ↦ minimaxRegret m μ d) atTop := by
  have hμ : 0 < μ := by linarith
  have hmem := eventually_minimaxRegret_mem_Icc hd hd_lt
  have hcobb : atTop.IsCoboundedUnder (· ≥ ·) (fun m : ℕ ↦ minimaxRegret m μ d) :=
    (isBoundedUnder_of_eventually_le (hmem.mono fun _ hx ↦ hx.2)).isCoboundedUnder_ge
  rcases hd.eq_or_lt with rfl | hd_pos
  · rw [zero_div]; exact le_liminf_of_le hcobb (hmem.mono fun _ hx ↦ hx.1)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set γ := min (1 / 2 : ℝ) (ε / (2 * μ))
    have hγ₀ : 0 < γ := lt_min (by norm_num) (by positivity)
    have hγ₁ : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hγε : γ * μ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le).trans_eq (by field_simp [hμ.ne'])
    set α₀ := d / (2 * μ)
    set σsq := Var[id; ProbabilityTheory.twoPointMeanMadMeasure μ d α₀]
    let low : ℕ → ℝ := fun m ↦
      min ((1 - γ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) - (μ - d / 2)) (d / 2)
    have hlow_ev : ∀ᶠ m : ℕ in atTop, low m ≤ minimaxRegret m μ d := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [minimaxRegret_def]; refine le_ciInf fun p ↦ ?_
      rcases lt_or_ge p.1 ((m : ℝ) * (μ - d / 2)) with hp_lt | hp_ge
      · refine (min_le_left _ _).trans ?_
        have hP₀_mem : iidTwoPointProd m μ d α₀ ∈ meanMadProdSet m μ d :=
          iidTwoPointProd_mem_meanMadProdSet m hd_pos.le le_rfl
            ((div_lt_one (by positivity)).mpr hd_lt) hμ
        have hprob_i : ∀ i, IsProbabilityMeasure (iidTwoPointProd m μ d α₀ i) :=
          isProbabilityMeasure_of_mem_meanMadProdSet hP₀_mem
        have hopt_div : (1 - γ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) ≤
            optRevenue m (iidTwoPointProd m μ d α₀) / m := by
          have hdiv := div_le_div_of_nonneg_right
            (iidTwoPointProd_chebyshev_optRevenue_ge hm hd_pos hd_lt hγ₀ hγ₁) hm_pos.le
          rwa [show ((1 - γ) * (m : ℝ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2))) / m =
            (1 - γ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) by field_simp [hm_pos.ne']]
            at hdiv
        have hbund_le : bundlingRevenue m p.1 (iidTwoPointProd m μ d α₀) / m ≤ μ - d / 2 :=
          ((div_le_div_of_nonneg_right (bundlingRevenue_le_self m p.2 _) hm_pos.le).trans
            (div_le_div_of_nonneg_right hp_lt.le hm_pos.le)).trans_eq (by field_simp [hm_pos.ne'])
        have hciSup := le_ciSup (regret_sup_bddAbove hm p) ⟨iidTwoPointProd m μ d α₀, hP₀_mem⟩
        rw [sub_div] at hciSup; linarith
      · exact (min_le_right _ _).trans (regret_ge_of_ge hm hd_pos hd_lt p hp_ge)
    have hlow_tend : Tendsto low atTop (nhds (d / 2 - γ * μ)) := by
      have hleft : Tendsto (fun m : ℕ ↦
          (1 - γ) * μ * (1 - σsq / ((m : ℝ) * γ ^ 2 * μ ^ 2)) - (μ - d / 2))
          atTop (nhds ((1 - γ) * μ * 1 - (μ - d / 2))) :=
        (tendsto_const_nhds.mul (tendsto_one_sub_var_div hμ hγ₀ σsq)).sub tendsto_const_nhds
      have hmin := hleft.min (tendsto_const_nhds (x := d / 2))
      rwa [show min ((1 - γ) * μ * 1 - (μ - d / 2)) (d / 2) = d / 2 - γ * μ by
        rw [min_eq_left (by nlinarith [mul_pos hγ₀ hμ])]; ring] at hmin
    linarith [hlow_tend.liminf_eq.ge.trans
      (liminf_le_liminf hlow_ev hlow_tend.isBoundedUnder_ge hcobb)]

private lemma tendsto_of_sandwiched_Icc {a b L : ℝ} {f g h : ℕ → ℝ}
    (hf_mem : ∀ᶠ m in atTop, f m ∈ Set.Icc a b) (hfg : ∀ᶠ m in atTop, f m ≤ g m)
    (hgh : ∀ᶠ m in atTop, g m ≤ h m) (hg_le : ∀ᶠ m in atTop, g m ≤ b)
    (hliminf : L ≤ Filter.liminf f atTop) (hh : Tendsto h atTop (nhds L)) :
    Tendsto g atTop (nhds L) := by
  have hg_mem : ∀ᶠ m in atTop, g m ∈ Set.Icc a b := by
    filter_upwards [hf_mem, hfg, hg_le] with m hm_f hm_fg hm_b
    exact ⟨hm_f.1.trans hm_fg, hm_b⟩
  have hb_le := isBoundedUnder_of_eventually_le (hg_mem.mono fun _ hx ↦ hx.2)
  have hb_ge := isBoundedUnder_of_eventually_ge (hg_mem.mono fun _ hx ↦ hx.1)
  exact tendsto_of_le_liminf_of_limsup_le
    (hliminf.trans (liminf_le_liminf hfg
      (isBoundedUnder_of_eventually_ge (hf_mem.mono fun _ hx ↦ hx.1))
      hb_le.isCoboundedUnder_ge))
    ((limsup_le_limsup hgh hb_ge.isCoboundedUnder_le hh.isBoundedUnder_le).trans_eq hh.limsup_eq)
    hb_le hb_ge

/-- As `m → ∞`, the worst-case normalized absolute regret along `optPriceStar m μ d` converges
to `d / 2`. -/
theorem tendsto_sup_regret_optPriceStar {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ ⨆ P : meanMadProdSet m μ d,
      (optRevenue m P.1 - bundlingRevenue m (optPriceStar m μ d) P.1) / m)
      atTop (nhds (d / 2)) := by
  have hμ : 0 < μ := by linarith
  have hhigh : Tendsto (fun m : ℕ ↦
      μ - ⨅ P : meanMadProdSet m μ d, bundlingRevenue m (optPriceStar m μ d) P.1 / m)
      atTop (nhds (d / 2)) := by
    have h := (tendsto_const_nhds (x := μ)).sub
      (tendsto_inf_bundlingRevenue_optPriceStar_div hd hd_lt)
    rwa [show μ - (μ - d / 2) = d / 2 by ring] at h
  exact tendsto_of_sandwiched_Icc (eventually_minimaxRegret_mem_Icc hd hd_lt)
    (eventually_ge_atTop 1 |>.mono fun m hm ↦ minimaxRegret_le_sup_regret hm hd hd_lt
      ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩)
    (eventually_ge_atTop 1 |>.mono fun m hm ↦ sup_regret_optPriceStar_le hm hd hd_lt)
    (eventually_ge_atTop 1 |>.mono fun m hm ↦ regret_sup_le_mu hm hd hd_lt
      ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩)
    (minimaxRegret_liminf_ge hd hd_lt) hhigh

/-- As `m → ∞`, the minimax normalized absolute regret `minimaxRegret m μ d` converges to
`d / 2`. -/
theorem tendsto_minimaxRegret {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ minimaxRegret m μ d) atTop (nhds (d / 2)) := by
  have hμ : 0 < μ := by linarith
  have hv_mem := eventually_minimaxRegret_mem_Icc hd hd_lt
  exact tendsto_of_sandwiched_Icc hv_mem (Eventually.of_forall fun _ ↦ le_rfl)
    (eventually_ge_atTop 1 |>.mono fun m hm ↦ minimaxRegret_le_sup_regret hm hd hd_lt
      ⟨optPriceStar m μ d, (optPriceStar_pos hm hμ hd hd_lt).le⟩)
    (hv_mem.mono fun _ hx ↦ hx.2)
    (minimaxRegret_liminf_ge hd hd_lt) (tendsto_sup_regret_optPriceStar hd hd_lt)

end AbsoluteRegret

/-! ### Unified Bundling Price Theorem (Section 3.2) -/

section UnifiedBundlingPrice

/-- Unified bundling price theorem (`Theorem `): for `0 ≤ d < 2 * μ`, the
single explicit deterministic bundling price sequence `optPriceStar m μ d` asymptotically achieves
the optimal deterministic bundling guarantees simultaneously for expected revenue (`μ - d / 2`),
competitive ratio (`1 - d / (2 * μ)`), and absolute regret (`d / 2`). -/
theorem unified_bundling_price_asymptotic {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ ⨅ P : meanMadProdSet m μ d, bundlingRevenue m (optPriceStar m μ d) P.1 / m)
        atTop (nhds (μ - d / 2)) ∧
      Tendsto (fun m : ℕ ↦ maximinBundlingRevenue m μ d) atTop (nhds (μ - d / 2)) ∧
      Tendsto (fun m : ℕ ↦ ⨅ P : meanMadProdSet m μ d,
        bundlingRevenue m (optPriceStar m μ d) P.1 / optRevenue m P.1)
        atTop (nhds (1 - d / (2 * μ))) ∧
      Tendsto (fun m : ℕ ↦ maximinRatio m μ d) atTop (nhds (1 - d / (2 * μ))) ∧
      Tendsto (fun m : ℕ ↦ ⨆ P : meanMadProdSet m μ d,
        (optRevenue m P.1 - bundlingRevenue m (optPriceStar m μ d) P.1) / m)
        atTop (nhds (d / 2)) ∧
      Tendsto (fun m : ℕ ↦ minimaxRegret m μ d) atTop (nhds (d / 2)) :=
  ⟨tendsto_inf_bundlingRevenue_optPriceStar_div hd hd_lt, tendsto_maximinBundlingRevenue hd hd_lt,
    tendsto_inf_ratio_optPriceStar hd hd_lt, tendsto_maximinRatio hd hd_lt,
    tendsto_sup_regret_optPriceStar hd hd_lt, tendsto_minimaxRegret hd hd_lt⟩

end UnifiedBundlingPrice

end Papers.arxiv_2510_04343
