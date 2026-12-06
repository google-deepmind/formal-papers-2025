module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shital Saha, Suchandan Kayal, "Multivariate
   R\'enyi inaccuracy measures based on copulas: properties and application", arXiv:2502.17215v1,
   https://arxiv.org/abs/2502.17215. Original paper copyright (c) 2025 Shital Saha, Suchandan
   Kayal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17215.Basic
public import Papers.arxiv_2502_17215.TrivariateCopulas

import Papers.arxiv_2502_17215.Cumulative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Semiparametric MCCRI Estimation and Real Data Model Selection

This module formalizes Sections 6 and 7 of Saha and Kayal, *Multivariate Rényi inaccuracy
measures based on copulas: properties and application* (arXiv:2502.17215v1):

1. **Semiparametric MCCRI estimator (`eq6.1`) and consistency (Section 6)**: `semiparametricCcri`
   and consistency theorems `semiparametricCcri_tendsto_of_one_lt`,
   `semiparametricCcri_tendsto_of_dominated`, `semiparametricCcri_joe_gumbel_tendsto_of_one_lt`,
   and `semiparametricCcri_joe_gumbel_tendsto_of_lt_one`.
2. **Real data copula models (Section 7)**: the fitted Pima Indians Diabetes trivariate copulas
   `pimaFrank`, `pimaGumbel`, `pimaJoe`, `pimaProduct`, positivity `pima_semiparametricCcri_pos`,
   and dominance orderings `semiparametricCcri_joe_le_indep` and
   `semiparametricCcri_gumbel_le_indep`.

## Main declarations

* `Papers.«arxiv-2502.17215».semiparametricCcri`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_def`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_tendsto_of_one_lt`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_tendsto_of_dominated`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_joe_gumbel_tendsto_of_one_lt`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_joe_gumbel_tendsto_of_lt_one`.
* `Papers.«arxiv-2502.17215».pimaFrank`, `Papers.«arxiv-2502.17215».pimaGumbel`,
  `Papers.«arxiv-2502.17215».pimaJoe`, `Papers.«arxiv-2502.17215».pimaProduct`,
  `Papers.«arxiv-2502.17215».pima_semiparametricCcri_pos`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_joe_le_indep`,
  `Papers.«arxiv-2502.17215».semiparametricCcri_gumbel_le_indep`,
  `Papers.«arxiv-2502.17215».pima_joe_le_product`.

## Source correspondence

* Section 6 (`eq6.1` and semiparametric Monte Carlo study): `semiparametricCcri`,
  `semiparametricCcri_tendsto_of_one_lt`, `semiparametricCcri_tendsto_of_dominated`,
  `semiparametricCcri_joe_gumbel_tendsto_of_one_lt`,
  `semiparametricCcri_joe_gumbel_tendsto_of_lt_one`.
* Section 7 (`Table 2`, `Table 3` models): `pimaFrank`, `pimaGumbel`, `pimaJoe`, `pimaProduct`,
  `pima_semiparametricCcri_pos`, `semiparametricCcri_joe_le_indep`,
  `semiparametricCcri_gumbel_le_indep`, `pima_joe_le_product`.

## Formalization notes

* In Section 7 (`Table 3`), under the copula-only integrand (`eq6.1` / `eq2.2`) at `γ = 3` and
  the Table 2 parameters (`Frank(1.3776)`, `Gumbel(1.1542)`, `Joe(1.1977)`, `Product`),
  `Joe(1.1977)` pointwise dominates `Product` (`joeCopula3_ge_indep`), forcing
  `CCRI_3(Joe(1.1977), Frank(1.3776)) ≤ CCRI_3(Product, Frank(1.3776))` (`pima_joe_le_product`),
  whereas `Table 3` prints `4.328715 > 2.767670` (Section 7 does not state whether distinct
  marginal transformations were applied).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2502_17215

/-! ### 1. Semiparametric MCCRI Estimator and Consistency (Section 6) -/

/-- Semiparametric copula Rényi inaccuracy functional
`ψ(γ) log ∫_{[0, 1]^d} C₁(u) {C₂(u)}^{γ - 1} du` between `d`-copulas `C₁` and `C₂`. -/
@[nolint defsWithUnderscore]
def semiparametricCcri {d : ℕ} (γ : ℝ) (C₁ C₂ : MultivariateCopula d) : ℝ :=
  cubeRenyiInaccuracy γ C₁ C₂

theorem semiparametricCcri_def {d : ℕ} (γ : ℝ) (C₁ C₂ : MultivariateCopula d) :
    semiparametricCcri γ C₁ C₂ = cubeRenyiInaccuracy γ C₁ C₂ := (rfl)

private lemma copula_cubeRenyiIntegral_pos {d : ℕ} [NeZero d] (γ : ℝ)
    (C₁ C₂ : MultivariateCopula d)
    (hint : Integrable (fun u : Fin d → unitInterval ↦ C₁ u * C₂ u ^ (γ - 1)) volume) :
    0 < cubeRenyiIntegral γ C₁ C₂ := by
  let a : ℝ := 1 - 1 / (2 * (d : ℝ))
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have ha0 : 0 ≤ a := by
    simp only [a, sub_nonneg, div_le_one (by linarith : (0 : ℝ) < 2 * d)]; linarith
  have ha1 : a < 1 := by simp only [a, sub_lt_self_iff]; positivity
  refine cubeRenyiIntegral_pos_of_mem_set γ hint (ae_of_all _ fun u ↦ C₁.nonneg u)
    (ae_of_all _ fun u ↦ C₂.nonneg u) (pos_volume_pi_Icc_of_lt ha0 ha1 le_rfl)
    fun u hu ↦ ?_
  have hu' : ∀ i, a ≤ (u i : ℝ) := fun i ↦ (hu i trivial).1
  have hsum : (d : ℝ) - 1 / 2 ≤ ∑ i : Fin d, (u i : ℝ) := by
    calc (d : ℝ) - 1 / 2 = ∑ _i : Fin d, (1 - 1 / (2 * (d : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hd.ne']
      _ ≤ ∑ i : Fin d, (u i : ℝ) := Finset.sum_le_sum fun i _ ↦ hu' i
  have hfl : 0 < frechetLowerFun d u := by
    rw [frechetLowerFun_def, lt_max_iff]; left; linarith
  exact ⟨hfl.trans_le (C₁.frechetLowerFun_le u), hfl.trans_le (C₂.frechetLowerFun_le u)⟩

/-- **Consistency for `γ > 1`**: if copula estimators `C_n → C` and `D_n → D` pointwise a.e. on
`[0, 1]^d` (`d ≥ 1`), then `semiparametricCcri γ (C_n n) (D_n n) → semiparametricCcri γ C D`. -/
theorem semiparametricCcri_tendsto_of_one_lt {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 1 < γ)
    (Cₙ Dₙ : ℕ → MultivariateCopula d) (C D : MultivariateCopula d)
    (hC : ∀ᵐ u : Fin d → unitInterval ∂volume, Tendsto (fun n ↦ (Cₙ n u : ℝ)) atTop (𝓝 (C u : ℝ)))
    (hD : ∀ᵐ u : Fin d → unitInterval ∂volume, Tendsto (fun n ↦ (Dₙ n u : ℝ)) atTop (𝓝 (D u : ℝ))) :
    Tendsto (fun n ↦ semiparametricCcri γ (Cₙ n) (Dₙ n)) atTop
      (𝓝 (semiparametricCcri γ C D)) := by
  have hint_lim : Integrable (fun u : Fin d → unitInterval ↦ C u * D u ^ (γ - 1)) volume :=
    integrable_mul_rpow_of_one_lt hγ C.continuous.aemeasurable D.continuous.aemeasurable
      (ae_of_all _ fun u ↦ ⟨C.nonneg u, C.le_one u⟩)
      (ae_of_all _ fun u ↦ ⟨D.nonneg u, D.le_one u⟩)
  have hpos_lim : 0 < cubeRenyiIntegral γ C D :=
    copula_cubeRenyiIntegral_pos γ C D hint_lim
  have h_int : Tendsto (fun n ↦ cubeRenyiIntegral γ (Cₙ n) (Dₙ n)) atTop
      (𝓝 (cubeRenyiIntegral γ C D)) := by
    simp_rw [cubeRenyiIntegral_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ?_) ?_
    · exact ((Cₙ n).continuous.aemeasurable.mul
        (((Dₙ n).continuous.aemeasurable).pow_const _)).aestronglyMeasurable
    · filter_upwards with u
      have h0 : 0 ≤ (Cₙ n u : ℝ) * (Dₙ n u : ℝ) ^ (γ - 1) :=
        mul_nonneg ((Cₙ n).nonneg u) (Real.rpow_nonneg ((Dₙ n).nonneg u) _)
      have h1 : (Cₙ n u : ℝ) * (Dₙ n u : ℝ) ^ (γ - 1) ≤ 1 :=
        (mul_le_of_le_one_left (Real.rpow_nonneg ((Dₙ n).nonneg u) _) ((Cₙ n).le_one u)).trans
          (Real.rpow_le_one ((Dₙ n).nonneg u) ((Dₙ n).le_one u) (sub_nonneg.mpr hγ.le))
      rw [Real.norm_of_nonneg h0]; exact h1
    · filter_upwards [hC, hD] with u huC huD
      exact huC.mul (huD.rpow_const (Or.inr (sub_nonneg.mpr hγ.le)))
  simp_rw [semiparametricCcri_def, cubeRenyiInaccuracy_def]
  exact tendsto_const_nhds.mul (h_int.log hpos_lim.ne')

/-- **Consistency under dominated convergence** (used for `0 < γ < 1`): if `C_n → C` and `D_n → D`
pointwise a.e. on `(0, 1)^d` with `D u > 0` a.e. and an integrable dominating envelope
`(D_n n u)^{γ - 1} ≤ B u`, then
`semiparametricCcri γ (C_n n) (D_n n) → semiparametricCcri γ C D`. -/
theorem semiparametricCcri_tendsto_of_dominated {d : ℕ} [NeZero d] {γ : ℝ}
    (Cₙ Dₙ : ℕ → MultivariateCopula d) (C D : MultivariateCopula d)
    (B : (Fin d → unitInterval) → ℝ) (hB : Integrable B volume)
    (hbound : ∀ n, ∀ᵐ u : Fin d → unitInterval ∂volume, (Dₙ n u : ℝ) ^ (γ - 1) ≤ B u)
    (hC : ∀ᵐ u : Fin d → unitInterval ∂volume, Tendsto (fun n ↦ (Cₙ n u : ℝ)) atTop (𝓝 (C u : ℝ)))
    (hD : ∀ᵐ u : Fin d → unitInterval ∂volume, Tendsto (fun n ↦ (Dₙ n u : ℝ)) atTop (𝓝 (D u : ℝ)))
    (hD_pos : ∀ᵐ u : Fin d → unitInterval ∂volume, 0 < (D u : ℝ))
    (hint_lim : Integrable (fun u : Fin d → unitInterval ↦ C u * D u ^ (γ - 1)) volume) :
    Tendsto (fun n ↦ semiparametricCcri γ (Cₙ n) (Dₙ n)) atTop
      (𝓝 (semiparametricCcri γ C D)) := by
  have hpos_lim : 0 < cubeRenyiIntegral γ C D :=
    copula_cubeRenyiIntegral_pos γ C D hint_lim
  have h_int : Tendsto (fun n ↦ cubeRenyiIntegral γ (Cₙ n) (Dₙ n)) atTop
      (𝓝 (cubeRenyiIntegral γ C D)) := by
    simp_rw [cubeRenyiIntegral_def]
    refine tendsto_integral_of_dominated_convergence B (fun n ↦ ?_) hB (fun n ↦ ?_) ?_
    · exact ((Cₙ n).continuous.aemeasurable.mul
        (((Dₙ n).continuous.aemeasurable).pow_const _)).aestronglyMeasurable
    · filter_upwards [hbound n] with u huB
      have h0 : 0 ≤ (Cₙ n u : ℝ) * (Dₙ n u : ℝ) ^ (γ - 1) :=
        mul_nonneg ((Cₙ n).nonneg u) (Real.rpow_nonneg ((Dₙ n).nonneg u) _)
      rw [Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg ((Dₙ n).nonneg u) _)
        ((Cₙ n).le_one u)).trans huB
    · filter_upwards [hC, hD, hD_pos] with u huC huD huDpos
      exact huC.mul (huD.rpow_const (Or.inl huDpos.ne'))
  simp_rw [semiparametricCcri_def, cubeRenyiInaccuracy_def]
  exact tendsto_const_nhds.mul (h_int.log hpos_lim.ne')

private lemma joeCopula3_tendsto {θₙ : ℕ → ℝ} (hθₙ : ∀ n, 1 ≤ θₙ n) {θ : ℝ} (hθ : 1 ≤ θ)
    (htend : Tendsto θₙ atTop (𝓝 θ)) (u : Fin 3 → unitInterval) :
    Tendsto (fun n ↦ (joeCopula3 (θₙ n) (hθₙ n) u : ℝ)) atTop (𝓝 (joeCopula3 θ hθ u : ℝ)) := by
  simp only [joeCopula3_apply, joe3Fun_def]
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hq (t : unitInterval) :
      Tendsto (fun n ↦ 1 - (1 - (t : ℝ)) ^ (θₙ n)) atTop (𝓝 (1 - (1 - (t : ℝ)) ^ θ)) := by
    refine tendsto_const_nhds.sub ?_
    rcases eq_or_lt_of_le (sub_nonneg.mpr t.2.2) with h0 | hpos
    · have hid : (fun n ↦ (1 - (t : ℝ)) ^ (θₙ n)) = fun _ ↦ 0 := by
        ext n; rw [← h0, Real.zero_rpow (lt_of_lt_of_le zero_lt_one (hθₙ n)).ne']
      rw [hid, ← h0, Real.zero_rpow hθ_pos.ne']; exact tendsto_const_nhds
    · exact tendsto_const_nhds.rpow htend (Or.inl hpos.ne')
  have hW : Tendsto (fun n ↦
      (1 - (1 - (u 0 : ℝ)) ^ (θₙ n)) * (1 - (1 - (u 1 : ℝ)) ^ (θₙ n)) *
        (1 - (1 - (u 2 : ℝ)) ^ (θₙ n))) atTop
      (𝓝 ((1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) *
        (1 - (1 - (u 2 : ℝ)) ^ θ))) :=
    ((hq (u 0)).mul (hq (u 1))).mul (hq (u 2))
  have hinv : Tendsto (fun n ↦ 1 / θₙ n) atTop (𝓝 (1 / θ)) :=
    tendsto_const_nhds.div htend hθ_pos.ne'
  refine tendsto_const_nhds.sub ?_
  have hS : Tendsto (fun n ↦ 1 - (1 - (1 - (u 0 : ℝ)) ^ (θₙ n)) *
      (1 - (1 - (u 1 : ℝ)) ^ (θₙ n)) * (1 - (1 - (u 2 : ℝ)) ^ (θₙ n))) atTop
      (𝓝 (1 - (1 - (1 - (u 0 : ℝ)) ^ θ) * (1 - (1 - (u 1 : ℝ)) ^ θ) *
        (1 - (1 - (u 2 : ℝ)) ^ θ))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hW
  exact hS.rpow hinv (Or.inr (one_div_pos.mpr hθ_pos))

private lemma gumbelCopula3_tendsto {φₙ : ℕ → ℝ} (hφₙ : ∀ n, 1 ≤ φₙ n) {φ : ℝ} (hφ : 1 ≤ φ)
    (htend : Tendsto φₙ atTop (𝓝 φ)) (u : Fin 3 → unitInterval) :
    Tendsto (fun n ↦ (gumbelCopula3 (φₙ n) (hφₙ n) u : ℝ)) atTop
      (𝓝 (gumbelCopula3 φ hφ u : ℝ)) := by
  simp only [gumbelCopula3_apply, gumbel3Fun_def]
  split_ifs with h0
  · exact tendsto_const_nhds
  · have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one hφ
    have hq (t : unitInterval) :
        Tendsto (fun n ↦ (-Real.log (t : ℝ)) ^ (φₙ n)) atTop (𝓝 ((-Real.log (t : ℝ)) ^ φ)) := by
      rcases eq_or_lt_of_le (neg_nonneg.mpr (Real.log_nonpos t.2.1 t.2.2)) with hl0 | hl_pos
      · have hid : (fun n ↦ (-Real.log (t : ℝ)) ^ (φₙ n)) = fun _ ↦ 0 := by
          ext n; rw [← hl0, Real.zero_rpow (lt_of_lt_of_le zero_lt_one (hφₙ n)).ne']
        rw [hid, ← hl0, Real.zero_rpow hφ_pos.ne']; exact tendsto_const_nhds
      · exact tendsto_const_nhds.rpow htend (Or.inl hl_pos.ne')
    have hS := ((hq (u 0)).add (hq (u 1))).add (hq (u 2))
    have hinv : Tendsto (fun n ↦ 1 / φₙ n) atTop (𝓝 (1 / φ)) :=
      tendsto_const_nhds.div htend hφ_pos.ne'
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (hS.rpow hinv (Or.inr (one_div_pos.mpr hφ_pos))).neg

private lemma prod_rpow_three_integrable {p : ℝ} (hp : -1 < p) :
    Integrable (fun u : Fin 3 → unitInterval ↦
      (u 0 : ℝ) ^ p * (u 1 : ℝ) ^ p * (u 2 : ℝ) ^ p) volume := by
  have h0 : Integrable (fun q : unitInterval ↦ (q : ℝ) ^ p) volume := by
    rw [integrable_unitInterval_iff_integrableOn_Ioc (f := fun t : ℝ ↦ t ^ p),
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hp
  have h2 : Integrable (fun v : Fin 2 → unitInterval ↦ (v 0 : ℝ) ^ p * (v 1 : ℝ) ^ p) volume := by
    have hprod := h0.mul_prod h0
    have hmp := (volume_preserving_finTwoArrow unitInterval).symm
    have heq : (fun q : unitInterval × unitInterval ↦ (q.1 : ℝ) ^ p * (q.2 : ℝ) ^ p) =
        (fun v : Fin 2 → unitInterval ↦ (v 0 : ℝ) ^ p * (v 1 : ℝ) ^ p) ∘
          ⇑(MeasurableEquiv.finTwoArrow (α := unitInterval)).symm := by
      ext q; simp [MeasurableEquiv.finTwoArrow]
    rw [heq] at hprod
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.finTwoArrow (α := unitInterval)).symm.measurableEmbedding).mp hprod
  have h3 := h0.mul_prod h2
  have hmp3 := (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin 3 ↦ unitInterval) 0).symm
  have heq3 : (fun q : unitInterval × (Fin 2 → unitInterval) ↦
      (q.1 : ℝ) ^ p * ((q.2 0 : ℝ) ^ p * (q.2 1 : ℝ) ^ p)) =
      (fun u : Fin 3 → unitInterval ↦ (u 0 : ℝ) ^ p * ((u 1 : ℝ) ^ p * (u 2 : ℝ) ^ p)) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ unitInterval) 0).symm := by
    ext q
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_apply]
    rfl
  rw [heq3] at h3
  refine ((hmp3.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin 3 ↦ unitInterval) 0).symm.measurableEmbedding).mp h3).congr ?_
  exact ae_of_all _ fun u ↦ by ring

/-- **Joe–Gumbel semiparametric consistency (`γ > 1`)**:
for parameter estimators `θ_n → θ ≥ 1` and `φ_n → φ ≥ 1`,
`semiparametricCcri γ (joeCopula3 (θ_n n)) (gumbelCopula3 (φ_n n)) →
 semiparametricCcri γ (joeCopula3 θ) (gumbelCopula3 φ)`. -/
theorem semiparametricCcri_joe_gumbel_tendsto_of_one_lt {γ θ φ : ℝ} (hγ : 1 < γ)
    {θₙ φₙ : ℕ → ℝ} (hθₙ : ∀ n, 1 ≤ θₙ n) (hφₙ : ∀ n, 1 ≤ φₙ n) (hθ : 1 ≤ θ) (hφ : 1 ≤ φ)
    (hθ_tend : Tendsto θₙ atTop (𝓝 θ)) (hφ_tend : Tendsto φₙ atTop (𝓝 φ)) :
    Tendsto (fun n ↦ semiparametricCcri γ (joeCopula3 (θₙ n) (hθₙ n))
        (gumbelCopula3 (φₙ n) (hφₙ n)))
      atTop (𝓝 (semiparametricCcri γ (joeCopula3 θ hθ) (gumbelCopula3 φ hφ))) :=
  semiparametricCcri_tendsto_of_one_lt hγ _ _ _ _
    (ae_of_all _ fun u ↦ joeCopula3_tendsto hθₙ hθ hθ_tend u)
    (ae_of_all _ fun u ↦ gumbelCopula3_tendsto hφₙ hφ hφ_tend u)

/-- **Joe–Gumbel semiparametric consistency (`0 < γ < 1`)**:
unconditional consistency using `indep 3 ≤ gumbelCopula3 φ`. -/
theorem semiparametricCcri_joe_gumbel_tendsto_of_lt_one {γ θ φ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {θₙ φₙ : ℕ → ℝ} (hθₙ : ∀ n, 1 ≤ θₙ n) (hφₙ : ∀ n, 1 ≤ φₙ n)
    (hθ : 1 ≤ θ) (hφ : 1 ≤ φ) (hθ_tend : Tendsto θₙ atTop (𝓝 θ))
    (hφ_tend : Tendsto φₙ atTop (𝓝 φ)) :
    Tendsto (fun n ↦ semiparametricCcri γ (joeCopula3 (θₙ n) (hθₙ n))
        (gumbelCopula3 (φₙ n) (hφₙ n)))
      atTop (𝓝 (semiparametricCcri γ (joeCopula3 θ hθ) (gumbelCopula3 φ hφ))) := by
  let B : (Fin 3 → unitInterval) → ℝ := fun u ↦
    (u 0 : ℝ) ^ (γ - 1) * (u 1 : ℝ) ^ (γ - 1) * (u 2 : ℝ) ^ (γ - 1)
  have hB : Integrable B volume := prod_rpow_three_integrable (by linarith)
  have hbound_of {ψ : ℝ} (hψ : 1 ≤ ψ) :
      ∀ᵐ u : Fin 3 → unitInterval ∂volume, (gumbelCopula3 ψ hψ u : ℝ) ^ (γ - 1) ≤ B u := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 3)] with u hu
    have hprod_pos : 0 < (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ) :=
      mul_pos (mul_pos (hu 0).1 (hu 1).1) (hu 2).1
    have hge : (u 0 : ℝ) * (u 1 : ℝ) * (u 2 : ℝ) ≤ gumbelCopula3 ψ hψ u := by
      simpa [MultivariateCopula.indep_apply, Fin.prod_univ_three] using gumbelCopula3_ge_indep hψ u
    have hr := Real.rpow_le_rpow_of_nonpos hprod_pos hge (sub_nonpos.mpr hγ1.le)
    rwa [Real.mul_rpow (mul_pos (hu 0).1 (hu 1).1).le (hu 2).1.le,
      Real.mul_rpow (hu 0).1.le (hu 1).1.le] at hr
  have hint_lim : Integrable (fun u : Fin 3 → unitInterval ↦
      joeCopula3 θ hθ u * gumbelCopula3 φ hφ u ^ (γ - 1)) volume := by
    refine hB.mono' ((joeCopula3 θ hθ).continuous.aemeasurable.mul
      ((gumbelCopula3 φ hφ).continuous.aemeasurable.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [hbound_of hφ] with u huB
    have h0 : 0 ≤ (joeCopula3 θ hθ u : ℝ) * (gumbelCopula3 φ hφ u : ℝ) ^ (γ - 1) :=
      mul_nonneg ((joeCopula3 θ hθ).nonneg u) (Real.rpow_nonneg ((gumbelCopula3 φ hφ).nonneg u) _)
    rw [Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg ((gumbelCopula3 φ hφ).nonneg u) _)
      ((joeCopula3 θ hθ).le_one u)).trans huB
  have hD_pos : ∀ᵐ u : Fin 3 → unitInterval ∂volume, 0 < (gumbelCopula3 φ hφ u : ℝ) := by
    filter_upwards [ae_mem_Ioo_pi_unitInterval (d := 3)] with u hu
    have hge := gumbelCopula3_ge_indep hφ u
    rw [MultivariateCopula.indep_apply, Fin.prod_univ_three] at hge
    exact (mul_pos (mul_pos (hu 0).1 (hu 1).1) (hu 2).1).trans_le hge
  exact semiparametricCcri_tendsto_of_dominated _ _ _ _ B hB
    (fun n ↦ hbound_of (hφₙ n))
    (ae_of_all _ fun u ↦ joeCopula3_tendsto hθₙ hθ hθ_tend u)
    (ae_of_all _ fun u ↦ gumbelCopula3_tendsto hφₙ hφ hφ_tend u)
    hD_pos hint_lim

/-! ### 2. Section 7 Real Data Models and Model Ordering -/

/-- Fitted trivariate Frank copula (`θ = 1.3776`) on the Pima Indians Diabetes data. -/
@[nolint defsWithUnderscore]
def pimaFrank : MultivariateCopula 3 := frankCopula3 (1.3776 : ℝ) (by norm_num)

/-- Fitted trivariate Gumbel-Hougaard copula (`φ = 1.1542`) on the Pima Indians Diabetes data. -/
@[nolint defsWithUnderscore]
def pimaGumbel : MultivariateCopula 3 := gumbelCopula3 (1.1542 : ℝ) (by norm_num)

/-- Fitted trivariate Joe copula (`θ = 1.1977`) on the Pima Indians Diabetes data. -/
@[nolint defsWithUnderscore]
def pimaJoe : MultivariateCopula 3 := joeCopula3 (1.1977 : ℝ) (by norm_num)

/-- Fitted trivariate Product (independence) copula on the Pima Indians Diabetes data. -/
@[nolint defsWithUnderscore] def pimaProduct : MultivariateCopula 3 := MultivariateCopula.indep 3

/-- Nonnegativity of `semiparametricCcri` when `γ > 1` for any pair of `MultivariateCopula d`
(`d ≥ 1`). -/
theorem copula_semiparametricCcri_nonneg_of_one_lt {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 1 < γ)
    (C₁ C₂ : MultivariateCopula d) : 0 ≤ semiparametricCcri γ C₁ C₂ := by
  have hint : Integrable (fun u : Fin d → unitInterval ↦ C₁ u * C₂ u ^ (γ - 1)) volume :=
    integrable_mul_rpow_of_one_lt hγ C₁.continuous.aemeasurable C₂.continuous.aemeasurable
      (ae_of_all _ fun u ↦ ⟨C₁.nonneg u, C₁.le_one u⟩)
      (ae_of_all _ fun u ↦ ⟨C₂.nonneg u, C₂.le_one u⟩)
  have hpos := copula_cubeRenyiIntegral_pos γ C₁ C₂ hint
  have hle : cubeRenyiIntegral γ C₁ C₂ ≤ 1 := by
    rw [cubeRenyiIntegral_def]
    calc ∫ u : Fin d → unitInterval, (C₁ u : ℝ) * (C₂ u : ℝ) ^ (γ - 1)
        ≤ ∫ _ : Fin d → unitInterval, (1 : ℝ) := by
          refine integral_mono hint (integrable_const 1) fun u ↦ ?_
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (C₂.nonneg u) _) (C₁.le_one u)).trans
            (Real.rpow_le_one (C₂.nonneg u) (C₂.le_one u) (sub_nonneg.mpr hγ.le))
      _ = 1 := by simp
  rw [semiparametricCcri_def, cubeRenyiInaccuracy_def]
  exact mul_nonneg_of_nonpos_of_nonpos (renyiFactor_neg_of_one_lt hγ).le
    (Real.log_nonpos hpos.le hle)

/-- All three fitted Pima Indians Diabetes copula comparisons (`Gumbel`, `Joe`, `Product` against
`Frank` at `γ = 3`) yield nonnegative semiparametric `CCRI_3`. -/
theorem pima_semiparametricCcri_pos :
    0 ≤ semiparametricCcri 3 pimaGumbel pimaFrank ∧
      0 ≤ semiparametricCcri 3 pimaJoe pimaFrank ∧
      0 ≤ semiparametricCcri 3 pimaProduct pimaFrank :=
  ⟨copula_semiparametricCcri_nonneg_of_one_lt (by norm_num) pimaGumbel pimaFrank,
    copula_semiparametricCcri_nonneg_of_one_lt (by norm_num) pimaJoe pimaFrank,
    copula_semiparametricCcri_nonneg_of_one_lt (by norm_num) pimaProduct pimaFrank⟩

/-- Dominance comparison for `semiparametricCcri` when `γ > 1`:
for any `θ ≥ 1` and any target trivariate copula `C`,
`semiparametricCcri γ (joeCopula3 θ hθ) C ≤ semiparametricCcri γ (indep 3) C`. -/
theorem semiparametricCcri_joe_le_indep {γ θ : ℝ} (hγ : 1 < γ) (hθ : 1 ≤ θ)
    (C : MultivariateCopula 3) :
    semiparametricCcri γ (joeCopula3 θ hθ) C ≤
      semiparametricCcri γ (MultivariateCopula.indep 3) C := by
  have hint_J : Integrable (fun u : Fin 3 → unitInterval ↦
      joeCopula3 θ hθ u * C u ^ (γ - 1)) volume :=
    integrable_mul_rpow_of_one_lt hγ (joeCopula3 θ hθ).continuous.aemeasurable
      C.continuous.aemeasurable
      (ae_of_all _ fun u ↦ ⟨(joeCopula3 θ hθ).nonneg u, (joeCopula3 θ hθ).le_one u⟩)
      (ae_of_all _ fun u ↦ ⟨C.nonneg u, C.le_one u⟩)
  have hint_P : Integrable (fun u : Fin 3 → unitInterval ↦
      MultivariateCopula.indep 3 u * C u ^ (γ - 1)) volume :=
    integrable_mul_rpow_of_one_lt hγ (MultivariateCopula.indep 3).continuous.aemeasurable
      C.continuous.aemeasurable
      (ae_of_all _ fun u ↦ ⟨(MultivariateCopula.indep 3).nonneg u,
        (MultivariateCopula.indep 3).le_one u⟩)
      (ae_of_all _ fun u ↦ ⟨C.nonneg u, C.le_one u⟩)
  have hpos_P : 0 < cubeRenyiIntegral γ (MultivariateCopula.indep 3) C :=
    copula_cubeRenyiIntegral_pos γ (MultivariateCopula.indep 3) C hint_P
  exact cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hint_P hint_J hpos_P
    (ae_of_all _ fun u ↦ C.nonneg u) (ae_of_all _ fun u ↦ joeCopula3_ge_indep hθ u)

/-- Dominance comparison for `semiparametricCcri` when `γ > 1`:
for any `φ ≥ 1` and any target trivariate copula `C`,
`semiparametricCcri γ (gumbelCopula3 φ hφ) C ≤ semiparametricCcri γ (indep 3) C`. -/
theorem semiparametricCcri_gumbel_le_indep {γ φ : ℝ} (hγ : 1 < γ) (hφ : 1 ≤ φ)
    (C : MultivariateCopula 3) :
    semiparametricCcri γ (gumbelCopula3 φ hφ) C ≤
      semiparametricCcri γ (MultivariateCopula.indep 3) C := by
  have hint_G : Integrable (fun u : Fin 3 → unitInterval ↦
      gumbelCopula3 φ hφ u * C u ^ (γ - 1)) volume :=
    integrable_mul_rpow_of_one_lt hγ (gumbelCopula3 φ hφ).continuous.aemeasurable
      C.continuous.aemeasurable
      (ae_of_all _ fun u ↦ ⟨(gumbelCopula3 φ hφ).nonneg u, (gumbelCopula3 φ hφ).le_one u⟩)
      (ae_of_all _ fun u ↦ ⟨C.nonneg u, C.le_one u⟩)
  have hint_P : Integrable (fun u : Fin 3 → unitInterval ↦
      MultivariateCopula.indep 3 u * C u ^ (γ - 1)) volume :=
    integrable_mul_rpow_of_one_lt hγ (MultivariateCopula.indep 3).continuous.aemeasurable
      C.continuous.aemeasurable
      (ae_of_all _ fun u ↦ ⟨(MultivariateCopula.indep 3).nonneg u,
        (MultivariateCopula.indep 3).le_one u⟩)
      (ae_of_all _ fun u ↦ ⟨C.nonneg u, C.le_one u⟩)
  have hpos_P : 0 < cubeRenyiIntegral γ (MultivariateCopula.indep 3) C :=
    copula_cubeRenyiIntegral_pos γ (MultivariateCopula.indep 3) C hint_P
  exact cubeRenyiInaccuracy_le_of_left_le_of_one_lt hγ hint_P hint_G hpos_P
    (ae_of_all _ fun u ↦ C.nonneg u) (ae_of_all _ fun u ↦ gumbelCopula3_ge_indep hφ u)

/-- At `γ = 3`, both `pimaJoe` and `pimaGumbel` have smaller or equal semiparametric
`CCRI_3(·, pimaFrank)` than `pimaProduct`. -/
theorem pima_joe_le_product :
    semiparametricCcri 3 pimaJoe pimaFrank ≤ semiparametricCcri 3 pimaProduct pimaFrank ∧
      semiparametricCcri 3 pimaGumbel pimaFrank ≤ semiparametricCcri 3 pimaProduct pimaFrank :=
  ⟨semiparametricCcri_joe_le_indep (by norm_num) (by norm_num) pimaFrank,
    semiparametricCcri_gumbel_le_indep (by norm_num) (by norm_num) pimaFrank⟩

end Papers.arxiv_2502_17215
