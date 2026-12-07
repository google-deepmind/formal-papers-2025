module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments",
   arXiv:2501.10974 (v3), https://arxiv.org/abs/2501.10974v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2501_10974.Defs

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Kaufmann–Koolen Mixture Martingale and Time-Uniform KL Concentration

This module formalizes Lemma 3 (`\eqref{eq:mix_martin_include-1}`, Kaufmann and Koolen 2021,
Lemma 13) and Lemma 2 (`\label{lem:mix_martin}`, `\eqref{eq:mix_mart}`) from `arXiv:2501.10974v3`
under standard Lean axioms: geometric-grid tilts `kkGridEta` and Basel weights `kkGridWeight` with
`∑_{m=0}^∞ 2 w_m = 1`, bounds `10 / 3 < kkMixConst ≤ 11 / 2`, the infinite-series mixture
supermartingale `kkMixtureSupermartingale`, the normalized MGF mixture martingale
`kkMixtureMartingale`, Lemma 3 (`kaufmann_koolen_lemma13`), and Lemma 2 (`mix_martin_bound`,
`mix_martin_bound_gt`, `mix_martin_bound_shift`).

## Main declarations

- `Papers.arxiv_2501_10974.kkMixConst`, `Papers.arxiv_2501_10974.kkMixConst_gt_ten_thirds`,
  `Papers.arxiv_2501_10974.kkMixConst_le_eleven_halves`: mixture constant `c` and bounds.
- `Papers.arxiv_2501_10974.kkGridEta`, `Papers.arxiv_2501_10974.kkGridWeight`,
  `Papers.arxiv_2501_10974.hasSum_two_mul_kkGridWeight`: geometric-grid tilts and Basel weights.
- `Papers.arxiv_2501_10974.kkMixtureSupermartingale`,
  `Papers.arxiv_2501_10974.supermartingale_kkMixtureSupermartingale`: infinite-series mixture
  supermartingale.
- `Papers.arxiv_2501_10974.kkMixtureMartingale`,
  `Papers.arxiv_2501_10974.kkMixtureMartingale_zero`,
  `Papers.arxiv_2501_10974.kkMixtureMartingale_nonneg`,
  `Papers.arxiv_2501_10974.martingale_kkMixtureMartingale`,
  `Papers.arxiv_2501_10974.kkMixtureSupermartingale_le_kkMixtureMartingale`: normalized MGF
  mixture martingale and pointwise domination over `kkMixtureSupermartingale`.
- `Papers.arxiv_2501_10974.kaufmann_koolen_lemma13`: Lemma 3 (`\eqref{eq:mix_martin_include-1}`)
  producing a nonnegative martingale with respect to `ProbabilityTheory.prefixFiltration`.
- `Papers.arxiv_2501_10974.mix_martin_bound`, `Papers.arxiv_2501_10974.mix_martin_bound_gt`,
  `Papers.arxiv_2501_10974.mix_martin_bound_shift`: Lemma 2.

## Source correspondence

From `arxiv.tex` (`arXiv:2501.10974v3`): Appendix A, Lemma 2 (`\label{lem:mix_martin}`,
`\eqref{eq:mix_mart}`) and Lemma 3
(`\eqref{eq:mix_martin_include-1}`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_10974

/-! ### Geometric-grid constants, tilts, and weights -/

/-- Geometric-grid peeling constant `c = (5 / 4) * log ((π ^ 2 / 3) / (log (5 / 4)) ^ 2)`. -/
noncomputable def kkMixConst : ℝ :=
  (5 / 4 : ℝ) * Real.log ((π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2)

/-- Definitional expansion of `kkMixConst`. -/
lemma kkMixConst_def :
    kkMixConst = (5 / 4 : ℝ) * Real.log ((π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2) := by rfl

/-- Lower bound `10 / 3 < kkMixConst`. -/
lemma kkMixConst_gt_ten_thirds : (10 / 3 : ℝ) < kkMixConst := by
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hlog54_le : Real.log (5 / 4) ≤ 1 / 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have hratio_gt : (48 : ℝ) < (π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hlog54_pos)]; nlinarith [Real.pi_gt_three]
  have h1 : (2 / 3 : ℝ) ≤ (Real.exp (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hexp_third_le : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [(le_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 3) (Real.exp_pos _)).mp h1]
  have hexp3_lt : Real.exp 3 < 48 := by
    have hpow : Real.exp 3 = Real.exp (1 / 3 : ℝ) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    have h9 : Real.exp (1 / 3 : ℝ) ^ 9 ≤ (3 / 2 : ℝ) ^ 9 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_third_le 9
    rw [hpow]; linarith [show (3 / 2 : ℝ) ^ 9 < 48 by norm_num]
  have hlog_gt : 3 < Real.log ((π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2) :=
    (Real.log_exp 3).symm.trans_lt (Real.log_lt_log (Real.exp_pos 3) (hexp3_lt.trans hratio_gt))
  rw [kkMixConst_def]; linarith

/-- Upper bound `kkMixConst ≤ 11 / 2`. -/
lemma kkMixConst_le_eleven_halves : kkMixConst ≤ 11 / 2 := by
  have h1 : (179 / 200 : ℝ) ≤ (Real.exp (21 / 200 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(21 / 200 : ℝ))]
  have hexp_half_le : Real.exp (21 / 200 : ℝ) ≤ 200 / 179 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 179)]
    linarith [(le_inv_comm₀ (by norm_num : (0 : ℝ) < 179 / 200) (Real.exp_pos _)).mp h1]
  have hexp_le : Real.exp (21 / 100 : ℝ) ≤ 5 / 4 := by
    have hsq : Real.exp (21 / 100 : ℝ) = Real.exp (21 / 200 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith [sq_le_sq' (by linarith [Real.exp_pos (21 / 200 : ℝ)]) hexp_half_le]
  have hlog54_ge : 21 / 100 ≤ Real.log (5 / 4) :=
    (Real.log_exp (21 / 100 : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_le)
  have hratio_le : (π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2 ≤ 80 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log (5 / 4)))]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hexp_ge : (80 : ℝ) ≤ Real.exp (22 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (x := (22 / 5 : ℝ)) (by norm_num) 10
    have hsum : (∑ i ∈ Finset.range 10, (22 / 5 : ℝ) ^ i / (Nat.factorial i : ℝ)) =
        (444286969979 : ℝ) / 5537109375 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  have hlog_le : Real.log ((π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2) ≤ 22 / 5 :=
    (Real.log_le_log (by positivity) (hratio_le.trans hexp_ge)).trans_eq (Real.log_exp _)
  rw [kkMixConst_def]; linarith

/-- Grid tilt `η_m = (1 / σ) * √(2 * (x + c + 3 log (1 + log ((5/4)^m))) / (5/4)^m)` for the
geometric peeling grid `[(5/4)^m, (5/4)^(m+1)]`. -/
noncomputable def kkGridEta (σ x : ℝ) (m : ℕ) : ℝ :=
  (1 / σ) * Real.sqrt
    (2 * (x + kkMixConst + 3 * Real.log (1 + Real.log ((5 / 4 : ℝ) ^ m))) / (5 / 4 : ℝ) ^ m)

/-- Definitional expansion of `kkGridEta`. -/
lemma kkGridEta_def (σ x : ℝ) (m : ℕ) :
    kkGridEta σ x m = (1 / σ) * Real.sqrt
      (2 * (x + kkMixConst + 3 * Real.log (1 + Real.log ((5 / 4 : ℝ) ^ m))) /
        (5 / 4 : ℝ) ^ m) := by rfl

/-- Probability weight `w_m = 3 / (π ^ 2 * (m + 1) ^ 2)` satisfying `∑_{m=0}^∞ 2 w_m = 1`. -/
noncomputable def kkGridWeight (m : ℕ) : ℝ := 3 / (π ^ 2 * ((m + 1 : ℝ)) ^ 2)

/-- Definitional expansion of `kkGridWeight`. -/
lemma kkGridWeight_def (m : ℕ) : kkGridWeight m = 3 / (π ^ 2 * ((m + 1 : ℝ)) ^ 2) := by rfl

private lemma kkGridWeight_pos (m : ℕ) : 0 < kkGridWeight m := by
  rw [kkGridWeight_def]; have := Real.pi_pos; positivity

/-- The doubled Basel weights `2 * kkGridWeight m` sum to `1`. -/
theorem hasSum_two_mul_kkGridWeight : HasSum (fun m : ℕ ↦ 2 * kkGridWeight m) 1 := by
  have h1 := (hasSum_nat_add_iff 1).mpr (by simpa using hasSum_zeta_two :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
      ((π ^ 2 / 6) + ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2))
  have hmul := h1.mul_left (6 / π ^ 2)
  have hpi : 0 < π := Real.pi_pos
  have hval : (6 / π ^ 2) * (π ^ 2 / 6) = (1 : ℝ) := by field_simp
  have hfun : (fun m : ℕ ↦ (6 / π ^ 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)) =
      fun m : ℕ ↦ 2 * kkGridWeight m := by
    ext m; rw [kkGridWeight_def]; push_cast; field_simp; ring
  rwa [hval, hfun] at hmul

/-! ### Infinite-series Kaufmann–Koolen mixture supermartingale -/

/-- Infinite-series Kaufmann–Koolen geometric-grid exponential mixture process. -/
noncomputable def kkMixtureSupermartingale {Ω : Type*} (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑' m : ℕ, kkGridWeight m *
    (subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) n ω +
      subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) n ω)

/-- Definitional expansion of `kkMixtureSupermartingale`. -/
lemma kkMixtureSupermartingale_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ) (ω : Ω) :
    kkMixtureSupermartingale Y σ x n ω = ∑' m : ℕ, kkGridWeight m *
      (subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) n ω +
        subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) n ω) := by rfl

private noncomputable def kkEtaMax (σ x : ℝ) : ℝ := (1 / σ) * Real.sqrt (2 * (x + kkMixConst) + 6)

private lemma kkGridEta_bounds {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) (m : ℕ) :
    0 ≤ kkGridEta σ x m ∧ kkGridEta σ x m ≤ kkEtaMax σ x := by
  refine ⟨by rw [kkGridEta_def]; positivity, ?_⟩
  set p : ℝ := (5 / 4 : ℝ) ^ m
  have hp_ge1 : 1 ≤ p := one_le_pow₀ (by norm_num)
  have hp_pos : 0 < p := by positivity
  have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg hp_ge1
  have hlog2_le : Real.log (1 + Real.log p) ≤ p := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log p),
      Real.log_le_sub_one_of_pos hp_pos]
  have hc_pos : 0 < kkMixConst := lt_trans (by norm_num) kkMixConst_gt_ten_thirds
  have hdiv_le :
      2 * (x + kkMixConst + 3 * Real.log (1 + Real.log p)) / p ≤ 2 * (x + kkMixConst) + 6 := by
    rw [div_le_iff₀ hp_pos]; nlinarith
  rw [kkGridEta_def]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (by positivity)

private lemma exp_add_neg_le_envelope {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) (m : ℕ)
    {a b S : ℝ} (ha : a ≤ Real.exp (kkGridEta σ x m * S))
    (hb : b ≤ Real.exp (-kkGridEta σ x m * S)) :
    kkGridWeight m * (a + b) ≤
      (Real.exp (kkEtaMax σ x * S) + Real.exp (-kkEtaMax σ x * S)) * (2 * kkGridWeight m) := by
  obtain ⟨hη_nn, hη_le⟩ := kkGridEta_bounds hσ hx m
  have hexp_abs : Real.exp (kkEtaMax σ x * |S|) ≤
      Real.exp (kkEtaMax σ x * S) + Real.exp (-kkEtaMax σ x * S) := by
    rcases le_total 0 S with hS | hS
    · rw [abs_of_nonneg hS]; linarith [Real.exp_pos (-kkEtaMax σ x * S)]
    · rw [abs_of_nonpos hS, show kkEtaMax σ x * -S = -kkEtaMax σ x * S by ring]
      linarith [Real.exp_pos (kkEtaMax σ x * S)]
  have ha' := ha.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self S)
    hη_nn).trans (mul_le_mul_of_nonneg_right hη_le (abs_nonneg S))))
  have hb' : b ≤ Real.exp (kkEtaMax σ x * |S|) := hb.trans (Real.exp_le_exp.mpr (by
    nlinarith [neg_le_abs S, mul_le_mul_of_nonneg_right hη_le (abs_nonneg S)]))
  nlinarith [kkGridWeight_pos m]

private lemma subgaussianExpProcess_le_exp_sum {Ω : Type*} (Y : ℕ → Ω → ℝ) {σ η : ℝ} (n : ℕ)
    (ω : Ω) :
    subgaussianExpProcess Y (σ ^ 2) η n ω ≤ Real.exp (η * ∑ j ∈ Finset.range n, Y j ω) := by
  rw [subgaussianExpProcess_def]; exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

private lemma kkSeries_summable {Ω : Type*} (Y : ℕ → Ω → ℝ) {σ x : ℝ} (hσ : 0 < σ)
    (hx : 0 < x) {Ppos Pneg : ℕ → ℕ → Ω → ℝ}
    (hnn : ∀ m n ω, 0 ≤ Ppos m n ω ∧ 0 ≤ Pneg m n ω)
    (hle : ∀ m n ω, Ppos m n ω ≤ Real.exp (kkGridEta σ x m * ∑ j ∈ Finset.range n, Y j ω) ∧
      Pneg m n ω ≤ Real.exp (-kkGridEta σ x m * ∑ j ∈ Finset.range n, Y j ω))
    (n : ℕ) (ω : Ω) :
    Summable fun m : ℕ ↦ kkGridWeight m * (Ppos m n ω + Pneg m n ω) :=
  Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (kkGridWeight_pos m).le (add_nonneg (hnn m n ω).1 (hnn m n ω).2))
    (fun m ↦ exp_add_neg_le_envelope hσ hx m (hle m n ω).1 (hle m n ω).2)
    (hasSum_two_mul_kkGridWeight.summable.mul_left _)

private lemma summable_kkMixtureTerm {Ω : Type*} (Y : ℕ → Ω → ℝ) {σ x : ℝ}
    (hσ : 0 < σ) (hx : 0 < x) (n : ℕ) (ω : Ω) :
    Summable fun m : ℕ ↦ kkGridWeight m *
      (subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) n ω +
        subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) n ω) :=
  kkSeries_summable Y hσ hx (fun _ _ _ ↦ ⟨subgaussianExpProcess_nonneg _ _ _ _ _,
      subgaussianExpProcess_nonneg _ _ _ _ _⟩)
    (fun _ _ _ ↦ ⟨subgaussianExpProcess_le_exp_sum Y _ _,
      subgaussianExpProcess_le_exp_sum Y _ _⟩) n ω

/-- At time `0`, `kkMixtureSupermartingale Y σ x 0 ω = 1`. -/
@[simp, grind =]
theorem kkMixtureSupermartingale_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) (σ x : ℝ) (ω : Ω) :
    kkMixtureSupermartingale Y σ x 0 ω = 1 := by
  rw [kkMixtureSupermartingale_def, show (fun m : ℕ ↦ kkGridWeight m *
      (subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) 0 ω +
        subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) 0 ω)) =
      fun m : ℕ ↦ 2 * kkGridWeight m from by
    ext m; simp only [subgaussianExpProcess_zero, Pi.one_apply]; ring]
  exact hasSum_two_mul_kkGridWeight.tsum_eq

/-- Nonnegativity of `kkMixtureSupermartingale` everywhere. -/
theorem kkMixtureSupermartingale_nonneg {Ω : Type*} (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ kkMixtureSupermartingale Y σ x n ω := by
  rw [kkMixtureSupermartingale_def]
  exact tsum_nonneg fun m ↦ mul_nonneg (kkGridWeight_pos m).le
    (add_nonneg (subgaussianExpProcess_nonneg _ _ _ _ _)
      (subgaussianExpProcess_nonneg _ _ _ _ _))

/-! ### Prefix filtration conditional expectations and series bridge -/

private lemma condExp_comp_prefixFiltration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hindep : iIndepFun Y P) (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    P[fun ω ↦ f (Y n ω) | prefixFiltration Y hY n] =ᵐ[P] fun _ ↦ ∫ ω, f (Y n ω) ∂P := by
  have hbase := (hindep.indep_prefixFiltration hY n).symm
  have hm : MeasurableSpace.comap (fun ω ↦ f (Y n ω)) inferInstance ≤
      MeasurableSpace.comap (Y n) inferInstance := by
    rw [show (fun ω ↦ f (Y n ω)) = f ∘ Y n from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  have hind : Indep (MeasurableSpace.comap (fun ω ↦ f (Y n ω)) inferInstance)
      (prefixFiltration Y hY n) P :=
    (Indep_iff _ _ _).mpr fun t1 t2 ht1 ht2 ↦ (Indep_iff _ _ _).mp hbase t1 t2 (hm _ ht1) ht2
  exact condExp_indep_eq (hf.comp (hY n)).comap_le ((prefixFiltration Y hY).le n)
    (comap_measurable (fun ω ↦ f (Y n ω))).stronglyMeasurable hind

private lemma kkSeries_adapted_integrable_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hindep : iIndepFun Y P) {σ x : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) (hx : 0 < x)
    {Ppos Pneg : ℕ → ℕ → Ω → ℝ}
    (hnn : ∀ m n ω, 0 ≤ Ppos m n ω ∧ 0 ≤ Pneg m n ω)
    (hle : ∀ m n ω, Ppos m n ω ≤ Real.exp (kkGridEta σ x m * ∑ j ∈ Finset.range n, Y j ω) ∧
      Pneg m n ω ≤ Real.exp (-kkGridEta σ x m * ∑ j ∈ Finset.range n, Y j ω))
    (hadpN : ∀ N n, StronglyMeasurable[prefixFiltration Y hY n]
      fun ω ↦ ∑ m ∈ Finset.range N, kkGridWeight m * (Ppos m n ω + Pneg m n ω))
    (hintN : ∀ N n, Integrable
      (fun ω ↦ ∑ m ∈ Finset.range N, kkGridWeight m * (Ppos m n ω + Pneg m n ω)) P) :
    StronglyAdapted (prefixFiltration Y hY)
      (fun n ω ↦ ∑' m : ℕ, kkGridWeight m * (Ppos m n ω + Pneg m n ω)) ∧
    (∀ n, Integrable (fun ω ↦ ∑' m : ℕ, kkGridWeight m * (Ppos m n ω + Pneg m n ω)) P) ∧
    ∀ k s, Tendsto (fun N ↦ ∫ ω in s,
        ∑ m ∈ Finset.range N, kkGridWeight m * (Ppos m k ω + Pneg m k ω) ∂P)
      atTop (𝓝 (∫ ω in s, ∑' m : ℕ, kkGridWeight m * (Ppos m k ω + Pneg m k ω) ∂P)) := by
  let ℱ := prefixFiltration Y hY
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ∑' m : ℕ, kkGridWeight m * (Ppos m n ω + Pneg m n ω)
  let ZN : ℕ → ℕ → Ω → ℝ := fun N n ω ↦
    ∑ m ∈ Finset.range N, kkGridWeight m * (Ppos m n ω + Pneg m n ω)
  have htend : ∀ n ω, Tendsto (fun N ↦ ZN N n ω) atTop (𝓝 (Z n ω)) := fun n ω ↦
    (kkSeries_summable Y hσ hx hnn hle n ω).hasSum.tendsto_sum_nat
  have hadp : StronglyAdapted ℱ Z := fun n ↦
    stronglyMeasurable_of_tendsto atTop (fun N ↦ hadpN N n)
      (tendsto_pi_nhds.mpr fun ω ↦ htend n ω)
  have hint : ∀ n, Integrable (Z n) P := fun n ↦ by
    have hS_subG := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.range n)
      (fun j _ ↦ hsubG j)
    refine ((hS_subG.integrable_exp_mul (kkEtaMax σ x)).add
      (hS_subG.integrable_exp_mul (-kkEtaMax σ x))).mono'
      ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hZ_nn : 0 ≤ Z n ω := tsum_nonneg fun m ↦
      mul_nonneg (kkGridWeight_pos m).le (add_nonneg (hnn m n ω).1 (hnn m n ω).2)
    rw [Real.norm_of_nonneg hZ_nn]
    set C : ℝ := Real.exp (kkEtaMax σ x * ∑ j ∈ Finset.range n, Y j ω) +
      Real.exp (-kkEtaMax σ x * ∑ j ∈ Finset.range n, Y j ω)
    have hhas : HasSum (fun m : ℕ ↦ C * (2 * kkGridWeight m)) (C * 1) :=
      hasSum_two_mul_kkGridWeight.mul_left C
    exact (((kkSeries_summable Y hσ hx hnn hle n ω).tsum_le_tsum
      (fun m ↦ exp_add_neg_le_envelope hσ hx m (hle m n ω).1 (hle m n ω).2)
      hhas.summable).trans (by rw [hhas.tsum_eq, mul_one])).trans_eq
      (by simp only [C, Pi.add_apply])
  have hmono : ∀ k ω, Monotone (fun N ↦ ZN N k ω) := fun k ω N₁ N₂ hN ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun m _ _ ↦
      mul_nonneg (kkGridWeight_pos m).le (add_nonneg (hnn m k ω).1 (hnn m k ω).2)
  refine ⟨hadp, hint, fun k s ↦ MeasureTheory.integral_tendsto_of_tendsto_of_monotone
    (fun N ↦ (hintN N k).integrableOn) (hint k).integrableOn
    (Filter.Eventually.of_forall fun ω ↦ hmono k ω)
    (Filter.Eventually.of_forall fun ω ↦ htend k ω)⟩

private lemma supermartingale_subgaussianExpProcess_of_iIndepFun {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j)) (hindep : iIndepFun Y P)
    {σ : ℝ} (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) (η : ℝ) :
    Supermartingale (subgaussianExpProcess Y (σ ^ 2) η) (prefixFiltration Y hY) P := by
  refine (isTestSupermartingale_subgaussianExpProcess
    (fun k ↦ (measurable_prefixFiltration_succ Y hY k).stronglyMeasurable)
    (fun n ↦ (hsubG n).integrable_exp_mul η) fun n ↦ ?_).supermartingale
  have hce := condExp_comp_prefixFiltration hY hindep (fun z ↦ Real.exp (η * z)) (by fun_prop) n
  filter_upwards [hce] with ω hω
  rw [hω]; have hmgf := (hsubG n).mgf_le η; rwa [mgf, coe_gaussianVariance] at hmgf

/-- The infinite-series mixture process `kkMixtureSupermartingale Y σ x` is a `Supermartingale`
with respect to `prefixFiltration Y hY` for independent `σ ^ 2`-sub-Gaussian `Y`. -/
theorem supermartingale_kkMixtureSupermartingale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hindep : iIndepFun Y P)
    {σ : ℝ} (hσ : 0 < σ) (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P)
    {x : ℝ} (hx : 0 < x) :
    Supermartingale (kkMixtureSupermartingale Y σ x) (prefixFiltration Y hY) P := by
  set T : ℕ → ℕ → Ω → ℝ := fun m n ω ↦ kkGridWeight m *
    (subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) n ω +
      subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) n ω)
  have hterm (m : ℕ) : Supermartingale (T m) (prefixFiltration Y hY) P :=
    ((supermartingale_subgaussianExpProcess_of_iIndepFun hY hindep hsubG (kkGridEta σ x m)).add
      (supermartingale_subgaussianExpProcess_of_iIndepFun hY hindep hsubG
        (-kkGridEta σ x m))).smul_nonneg (kkGridWeight_pos m).le
  have hsmN (N : ℕ) : Supermartingale (fun n ω ↦ ∑ m ∈ Finset.range N, T m n ω)
      (prefixFiltration Y hY) P := by
    induction N with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (martingale_const (prefixFiltration Y hY) P (0 : ℝ)).supermartingale
    | succ N ih =>
      have heq : (fun n ω ↦ ∑ m ∈ Finset.range (N + 1), T m n ω) =
          (fun n ω ↦ ∑ m ∈ Finset.range N, T m n ω) + T N := by
        ext n ω; simp [Finset.sum_range_succ, Pi.add_apply]
      exact heq ▸ ih.add (hterm N)
  obtain ⟨hadp, hint, hlim⟩ := kkSeries_adapted_integrable_tendsto hY hindep hσ hsubG hx
    (Ppos := fun m ↦ subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m))
    (Pneg := fun m ↦ subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m))
    (fun _ _ _ ↦ ⟨subgaussianExpProcess_nonneg _ _ _ _ _,
      subgaussianExpProcess_nonneg _ _ _ _ _⟩)
    (fun _ _ _ ↦ ⟨subgaussianExpProcess_le_exp_sum Y _ _,
      subgaussianExpProcess_le_exp_sum Y _ _⟩)
    (fun N n ↦ (hsmN N).1 n) (fun N n ↦ (hsmN N).integrable n)
  exact MeasureTheory.supermartingale_of_setIntegral_succ_le hadp hint fun i s hs ↦
    le_of_tendsto_of_tendsto (hlim (i + 1) s) (hlim i s)
      (Filter.Eventually.of_forall fun N ↦ (hsmN N).setIntegral_le (Nat.le_succ i) hs)

/-! ### Normalized MGF mixture martingale -/

private noncomputable def mgfNormExpProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (η : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.range n, (Real.exp (η * Y j ω) / ∫ ω', Real.exp (η * Y j ω') ∂P)

/-- Infinite-series normalized MGF Kaufmann–Koolen mixture martingale process. -/
noncomputable def kkMixtureMartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑' m : ℕ, kkGridWeight m *
    (mgfNormExpProcess P Y (kkGridEta σ x m) n ω +
      mgfNormExpProcess P Y (-kkGridEta σ x m) n ω)

/-- Definitional expansion of `kkMixtureMartingale`. -/
lemma kkMixtureMartingale_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ) (ω : Ω) :
    kkMixtureMartingale P Y σ x n ω = ∑' m : ℕ, kkGridWeight m *
      (∏ j ∈ Finset.range n,
          (Real.exp (kkGridEta σ x m * Y j ω) /
            ∫ ω', Real.exp (kkGridEta σ x m * Y j ω') ∂P) +
        ∏ j ∈ Finset.range n,
          (Real.exp (-kkGridEta σ x m * Y j ω) /
            ∫ ω', Real.exp (-kkGridEta σ x m * Y j ω') ∂P)) := by rfl

private lemma kkMixtureMartingale_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ) (ω : Ω) :
    kkMixtureMartingale P Y σ x n ω = ∑' m : ℕ, kkGridWeight m *
      (mgfNormExpProcess P Y (kkGridEta σ x m) n ω +
        mgfNormExpProcess P Y (-kkGridEta σ x m) n ω) := rfl

private lemma mgfNormExpProcess_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (η : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ mgfNormExpProcess P Y η n ω :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- At time `0`, `kkMixtureMartingale P Y σ x 0 ω = 1`. -/
@[simp, grind =]
theorem kkMixtureMartingale_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (σ x : ℝ) (ω : Ω) :
    kkMixtureMartingale P Y σ x 0 ω = 1 := by
  rw [kkMixtureMartingale_eq_tsum, show (fun m : ℕ ↦ kkGridWeight m *
      (mgfNormExpProcess P Y (kkGridEta σ x m) 0 ω +
        mgfNormExpProcess P Y (-kkGridEta σ x m) 0 ω)) = fun m : ℕ ↦ 2 * kkGridWeight m from by
    ext m; simp only [mgfNormExpProcess, Finset.range_zero, Finset.prod_empty]; ring]
  exact hasSum_two_mul_kkGridWeight.tsum_eq

/-- Nonnegativity of `kkMixtureMartingale` everywhere. -/
theorem kkMixtureMartingale_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (σ x : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ kkMixtureMartingale P Y σ x n ω := by
  rw [kkMixtureMartingale_eq_tsum]
  exact tsum_nonneg fun m ↦ mul_nonneg (kkGridWeight_pos m).le
    (add_nonneg (mgfNormExpProcess_nonneg P Y _ n ω) (mgfNormExpProcess_nonneg P Y _ n ω))

private lemma one_le_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {c : ℝ≥0} (hsubG : HasSubgaussianMGF Z c P)
    (η : ℝ) : 1 ≤ ∫ ω, Real.exp (η * Z ω) ∂P := by
  have hlin_val : ∫ ω, (1 + η * Z ω) ∂P = 1 := by
    rw [integral_add (integrable_const 1) (hsubG.integrable.const_mul η), integral_const,
      probReal_univ, one_smul, integral_const_mul, hsubG.integral_eq_zero, mul_zero, add_zero]
  exact hlin_val.symm.trans_le (integral_mono ((integrable_const 1).add
    (hsubG.integrable.const_mul η)) (hsubG.integrable_exp_mul η) fun ω ↦ by
    linarith [Real.add_one_le_exp (η * Z ω)])

private lemma subgaussianExpProcess_le_mgfNormExpProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {σ : ℝ}
    (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) (η : ℝ) (n : ℕ) (ω : Ω) :
    subgaussianExpProcess Y (σ ^ 2) η n ω ≤ mgfNormExpProcess P Y η n ω := by
  have hprod_eq : subgaussianExpProcess Y (σ ^ 2) η n ω =
      ∏ j ∈ Finset.range n, (Real.exp (η * Y j ω) / Real.exp (σ ^ 2 * η ^ 2 / 2)) := by
    rw [subgaussianExpProcess_def, Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum,
      Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; ring
  rw [hprod_eq, mgfNormExpProcess]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  have hge1 := one_le_integral_exp_mul (hsubG j) η
  have hle := (hsubG j).mgf_le η
  rw [mgf, coe_gaussianVariance] at hle
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hle

private lemma mgfNormExpProcess_le_exp_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {σ : ℝ}
    (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) (η : ℝ) (n : ℕ) (ω : Ω) :
    mgfNormExpProcess P Y η n ω ≤ Real.exp (η * ∑ j ∈ Finset.range n, Y j ω) := by
  rw [mgfNormExpProcess, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) fun j _ ↦ ?_
  exact div_le_self (Real.exp_pos _).le (one_le_integral_exp_mul (hsubG j) η)

private lemma martingale_mgfNormExpProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hindep : iIndepFun Y P) {σ : ℝ}
    (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) (η : ℝ) :
    Martingale (mgfNormExpProcess P Y η) (prefixFiltration Y hY) P := by
  let R : ℕ → Ω → ℝ := fun j ω ↦ Real.exp (η * Y j ω) / ∫ ω', Real.exp (η * Y j ω') ∂P
  have heq : mgfNormExpProcess P Y η = bettingWealthProcess R 1 1 := by
    ext n ω; rw [bettingWealthProcess_eq_prod, mgfNormExpProcess]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [R]
  rw [heq]
  refine (isTestMartingale_bettingWealthProcess (ℱ := prefixFiltration Y hY) (P := P)
    (X := R) (lam := 1) (μ₀ := 1)
    (fun j ↦ ((Real.continuous_exp.comp_stronglyMeasurable
      ((measurable_prefixFiltration_succ Y hY j).stronglyMeasurable.const_mul
        η)).measurable.div_const _).stronglyMeasurable)
    (fun j ↦ ((hsubG j).integrable_exp_mul η).div_const _)
    (fun _ ↦ stronglyMeasurable_const)
    (fun j ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.one_apply, one_mul, add_sub_cancel]
      exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    fun j ↦ ?_).martingale
  have hce := condExp_comp_prefixFiltration hY hindep
    (fun z ↦ Real.exp (η * z) / ∫ ω', Real.exp (η * Y j ω') ∂P) (by fun_prop) j
  have hint_R : ∫ ω', R j ω' ∂P = 1 := by
    rw [integral_div, div_self (by linarith [one_le_integral_exp_mul (hsubG j) η])]
  filter_upwards [hce] with ω hω
  simpa [R, hint_R] using hω

/-- Pointwise domination of `kkMixtureSupermartingale` by `kkMixtureMartingale`. -/
theorem kkMixtureSupermartingale_le_kkMixtureMartingale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) {σ x : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) (hx : 0 < x)
    (n : ℕ) (ω : Ω) :
    kkMixtureSupermartingale Y σ x n ω ≤ kkMixtureMartingale P Y σ x n ω := by
  rw [kkMixtureSupermartingale_def, kkMixtureMartingale_eq_tsum]
  refine (summable_kkMixtureTerm Y hσ hx n ω).tsum_le_tsum
    (fun m ↦ mul_le_mul_of_nonneg_left
      (add_le_add (subgaussianExpProcess_le_mgfNormExpProcess hsubG _ n ω)
        (subgaussianExpProcess_le_mgfNormExpProcess hsubG _ n ω)) (kkGridWeight_pos m).le) ?_
  exact kkSeries_summable Y hσ hx
    (fun _ _ _ ↦ ⟨mgfNormExpProcess_nonneg P Y _ _ _, mgfNormExpProcess_nonneg P Y _ _ _⟩)
    (fun _ _ _ ↦ ⟨mgfNormExpProcess_le_exp_sum hsubG _ _ _,
      mgfNormExpProcess_le_exp_sum hsubG _ _ _⟩) n ω

/-- The infinite-series normalized MGF mixture process `kkMixtureMartingale P Y σ x` is a
`Martingale` with respect to `prefixFiltration Y hY` for independent `σ ^ 2`-sub-Gaussian `Y`. -/
theorem martingale_kkMixtureMartingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hindep : iIndepFun Y P) {σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ j, HasSubgaussianMGF (Y j) (gaussianVariance σ) P) {x : ℝ} (hx : 0 < x) :
    Martingale (kkMixtureMartingale P Y σ x) (prefixFiltration Y hY) P := by
  let ℱ := prefixFiltration Y hY
  set T : ℕ → ℕ → Ω → ℝ := fun m n ω ↦ kkGridWeight m *
    (mgfNormExpProcess P Y (kkGridEta σ x m) n ω +
      mgfNormExpProcess P Y (-kkGridEta σ x m) n ω)
  have hterm (m : ℕ) : Martingale (T m) ℱ P :=
    ((martingale_mgfNormExpProcess hY hindep hsubG (kkGridEta σ x m)).add
      (martingale_mgfNormExpProcess hY hindep hsubG (-kkGridEta σ x m))).smul (kkGridWeight m)
  have hmN (N : ℕ) : Martingale (fun n ω ↦ ∑ m ∈ Finset.range N, T m n ω) ℱ P := by
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using martingale_const ℱ P (0 : ℝ)
    | succ N ih =>
      have heq : (fun n ω ↦ ∑ m ∈ Finset.range (N + 1), T m n ω) =
          (fun n ω ↦ ∑ m ∈ Finset.range N, T m n ω) + T N := by
        ext n ω; simp [Finset.sum_range_succ, Pi.add_apply]
      exact heq ▸ ih.add (hterm N)
  obtain ⟨hadp, hint, hlim⟩ := kkSeries_adapted_integrable_tendsto hY hindep hσ hsubG hx
    (Ppos := fun m ↦ mgfNormExpProcess P Y (kkGridEta σ x m))
    (Pneg := fun m ↦ mgfNormExpProcess P Y (-kkGridEta σ x m))
    (fun _ _ _ ↦ ⟨mgfNormExpProcess_nonneg P Y _ _ _, mgfNormExpProcess_nonneg P Y _ _ _⟩)
    (fun _ _ _ ↦ ⟨mgfNormExpProcess_le_exp_sum hsubG _ _ _,
      mgfNormExpProcess_le_exp_sum hsubG _ _ _⟩)
    (fun N n ↦ (hmN N).stronglyAdapted n) (fun N n ↦ (hmN N).integrable n)
  refine MeasureTheory.martingale_of_setIntegral_eq_succ hadp hint fun i s hs ↦ ?_
  exact le_antisymm
    (le_of_tendsto_of_tendsto (hlim i s) (hlim (i + 1) s)
      (Filter.Eventually.of_forall fun N ↦ ((hmN N).setIntegral_eq (Nat.le_succ i) hs).le))
    (le_of_tendsto_of_tendsto (hlim (i + 1) s) (hlim i s)
      (Filter.Eventually.of_forall fun N ↦ ((hmN N).setIntegral_eq (Nat.le_succ i) hs).symm.le))

/-! ### Grid-inclusion algebra and Lemma 3 -/

private lemma exists_geometric_grid_bucket {n : ℕ} (hn1 : 1 ≤ n) :
    ∃ m : ℕ, (5 / 4 : ℝ) ^ m ≤ (n : ℝ) ∧ (n : ℝ) ≤ (5 / 4 : ℝ) ^ (m + 1) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (n : ℝ) (by norm_num : (1 : ℝ) < 5 / 4)
  have hex : ∃ K : ℕ, (n : ℝ) < (5 / 4 : ℝ) ^ (K + 1) :=
    ⟨N, hN.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N))⟩
  classical
  refine ⟨Nat.find hex, ?_, (Nat.find_spec hex).le⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; exact Nat.one_le_cast.mpr hn1
  · have hnot := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hpos] at hnot
    exact le_of_not_gt hnot

private lemma nineteen_twentieths_le_two_sqrt_sub {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 5 / 4) :
    (19 / 20 : ℝ) ≤ 2 * Real.sqrt r - r := by
  have hsq : (r + 19 / 20) ^ 2 ≤ (2 * Real.sqrt r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [Real.sqrt_nonneg r]

private lemma exp_le_kkGridWeight_of_pow_le {n m : ℕ} (hn1 : 1 ≤ n)
    (hm_lo : (5 / 4 : ℝ) ^ m ≤ (n : ℝ)) :
    Real.exp (-(4 / 5 : ℝ) * kkMixConst - 2 * Real.log (1 + Real.log n)) ≤ kkGridWeight m := by
  have h54_pos : (0 : ℝ) < 5 / 4 := by norm_num
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hlog54_le1 : Real.log (5 / 4) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos h54_pos]
  have hm_le_log : (m : ℝ) * Real.log (5 / 4) ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos h54_pos m) hm_lo
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hm1_sq : ((m + 1 : ℝ)) ^ 2 * (Real.log (5 / 4)) ^ 2 ≤ (1 + Real.log n) ^ 2 := by
    have h1 : (((m + 1 : ℝ)) * Real.log (5 / 4)) ^ 2 ≤ (1 + Real.log n) ^ 2 :=
      sq_le_sq' (by nlinarith) (by nlinarith)
    nlinarith [mul_pow ((m + 1 : ℝ)) (Real.log (5 / 4)) 2]
  have hpi_pos : 0 < π := Real.pi_pos
  have hexp_c : Real.exp (-(4 / 5 : ℝ) * kkMixConst) = (Real.log (5 / 4)) ^ 2 / (π ^ 2 / 3) := by
    rw [kkMixConst_def, show -(4 / 5 : ℝ) *
        ((5 / 4 : ℝ) * Real.log ((π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2)) =
        -Real.log ((π ^ 2 / 3) / (Real.log (5 / 4)) ^ 2) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hexp_2 : Real.exp (-(2 * Real.log (1 + Real.log n))) = 1 / (1 + Real.log n) ^ 2 := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log (1 + Real.log n) =
        ((2 : ℕ) : ℝ) * Real.log (1 + Real.log n) by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity), one_div]
  rw [sub_eq_add_neg, Real.exp_add, hexp_c, hexp_2, kkGridWeight_def, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma kkMixtureSupermartingale_grid_inclusion {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn1 : 1 ≤ n) (ω : Ω)
    (hY : (n : ℝ) * gaussianKL σ (empMean X 1 n ω) μ₀ -
      3 * Real.log (1 + Real.log n) - kkMixConst ≥ x) :
    Real.exp (4 * x / 5) ≤
      kkMixtureSupermartingale (fun j ω' ↦ X (j + 1) ω' - μ₀) σ x n ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h54_pos : (0 : ℝ) < 5 / 4 := by norm_num
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_geometric_grid_bucket hn1
  set Y : ℕ → Ω → ℝ := fun j ω' ↦ X (j + 1) ω' - μ₀
  set S : ℝ := ∑ j ∈ Finset.range n, Y j ω
  have hS_eq : S = (n : ℝ) * (empMean X 1 n ω - μ₀) := by
    have hsum : ∑ j ∈ Finset.range n, X (j + 1) ω = ∑ i ∈ Finset.Icc 1 n, X i ω :=
      Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun _ _ ↦ rfl)
    have hn_card : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by congr 1; omega
    simp only [S, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hsum, empMean_def, hn_card]; field_simp [hn_pos.ne']
  set A : ℝ := 1 + Real.log ((5 / 4 : ℝ) ^ m)
  have hA_ge1 : 1 ≤ A := by
    have hpow : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    dsimp only [A]; linarith [Real.log_nonneg hpow]
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_ge1
  set u : ℝ := x + kkMixConst + 3 * Real.log A
  have hu_pos : 0 < u := by dsimp only [u]; linarith [kkMixConst_gt_ten_thirds]
  have hS_sq_ge : 2 * σ ^ 2 * (n : ℝ) * u ≤ S ^ 2 := by
    have hkl : (n : ℝ) * gaussianKL σ (empMean X 1 n ω) μ₀ = S ^ 2 / (2 * σ ^ 2 * (n : ℝ)) := by
      rw [hS_eq, gaussianKL_def]; field_simp [hn_pos.ne', hσ.ne']
    have hlogA_le : Real.log A ≤ Real.log (1 + Real.log n) := Real.log_le_log (by linarith)
      (by dsimp only [A]; linarith [Real.log_le_log (pow_pos h54_pos m) hm_lo])
    have hu_le : u ≤ S ^ 2 / (2 * σ ^ 2 * (n : ℝ)) := by rw [← hkl]; dsimp only [u]; linarith
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * σ ^ 2 * (n : ℝ))).mp hu_le,
      show 2 * σ ^ 2 * (n : ℝ) * u = u * (2 * σ ^ 2 * (n : ℝ)) by ring]
  set r : ℝ := (n : ℝ) / (5 / 4 : ℝ) ^ m
  have hr_ge1 : 1 ≤ r := (one_le_div (pow_pos h54_pos m)).mpr hm_lo
  have hr_le : r ≤ 5 / 4 := (div_le_iff₀ (pow_pos h54_pos m)).mpr
    (by linarith [hm_hi, show (5 / 4 : ℝ) ^ (m + 1) = (5 / 4 : ℝ) * (5 / 4 : ℝ) ^ m by ring])
  have hquad_ge : (19 / 20 : ℝ) * u ≤
      kkGridEta σ x m * |S| - σ ^ 2 * (kkGridEta σ x m) ^ 2 * (n : ℝ) / 2 := by
    have heta_sq : σ ^ 2 * (kkGridEta σ x m) ^ 2 * (n : ℝ) / 2 = u * r := by
      rw [kkGridEta_def, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [r, u, A]; field_simp [hσ.ne', (pow_pos h54_pos m).ne']
    have heta_abs : u * (2 * Real.sqrt r) ≤ kkGridEta σ x m * |S| := by
      have hsq_le : (u * (2 * Real.sqrt r)) ^ 2 ≤ (kkGridEta σ x m * |S|) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, kkGridEta_def, mul_pow,
          Real.sq_sqrt (by positivity), sq_abs]
        have h1 : u ^ 2 * (2 ^ 2 * r) =
            ((1 / σ) ^ 2 * (2 * u / (5 / 4 : ℝ) ^ m)) * (2 * σ ^ 2 * (n : ℝ) * u) := by
          dsimp only [r, u, A]; field_simp [hσ.ne', (pow_pos h54_pos m).ne']
        exact h1 ▸ mul_le_mul_of_nonneg_left hS_sq_ge (by positivity)
      exact le_of_pow_le_pow_left₀ (by norm_num)
        (mul_nonneg (kkGridEta_bounds hσ hx m).1 (abs_nonneg S)) hsq_le
    rw [heta_sq]; nlinarith [nineteen_twentieths_le_two_sqrt_sub hr_ge1 hr_le]
  have hexp_sum : Real.exp ((19 / 20 : ℝ) * u) ≤
      subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) n ω +
        subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) n ω := by
    rw [subgaussianExpProcess_def, subgaussianExpProcess_def]
    rcases le_total 0 S with hS0 | hS0
    · rw [abs_of_nonneg hS0] at hquad_ge
      linarith [Real.exp_le_exp.mpr hquad_ge, Real.exp_pos (-kkGridEta σ x m * S -
        σ ^ 2 * (-kkGridEta σ x m) ^ 2 * (n : ℝ) / 2)]
    · rw [abs_of_nonpos hS0] at hquad_ge
      have hneg : (19 / 20 : ℝ) * u ≤ -kkGridEta σ x m * S -
          σ ^ 2 * (-kkGridEta σ x m) ^ 2 * (n : ℝ) / 2 := by
        linarith [show -kkGridEta σ x m * S - σ ^ 2 * (-kkGridEta σ x m) ^ 2 * (n : ℝ) / 2 =
          kkGridEta σ x m * -S - σ ^ 2 * (kkGridEta σ x m) ^ 2 * (n : ℝ) / 2 by ring]
      linarith [Real.exp_le_exp.mpr hneg, Real.exp_pos (kkGridEta σ x m * S -
        σ ^ 2 * (kkGridEta σ x m) ^ 2 * (n : ℝ) / 2)]
  have hexp_ineq : 4 * x / 5 ≤
      (-(4 / 5 : ℝ) * kkMixConst - 2 * Real.log (1 + Real.log n)) + (19 / 20 : ℝ) * u := by
    have hlog54_le : Real.log (5 / 4) ≤ 1 / 4 := by linarith [Real.log_le_sub_one_of_pos h54_pos]
    have hlogn_le : Real.log n ≤ Real.log ((5 / 4 : ℝ) ^ m) + Real.log (5 / 4) :=
      (Real.log_le_log hn_pos hm_hi).trans_eq
        (by rw [pow_succ, Real.log_mul (pow_pos h54_pos m).ne' h54_pos.ne'])
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    have hlog_1logn_le : Real.log (1 + Real.log n) ≤ Real.log A + 1 / 4 := by
      have h1 : Real.log (1 + Real.log n) ≤ Real.log ((5 / 4 : ℝ) * A) :=
        Real.log_le_log (by linarith) (by dsimp only [A]; linarith)
      rw [Real.log_mul h54_pos.ne' (by linarith)] at h1; linarith
    dsimp only [u]; linarith [kkMixConst_gt_ten_thirds]
  have hsingle : Real.exp (4 * x / 5) ≤ kkGridWeight m *
      (subgaussianExpProcess Y (σ ^ 2) (kkGridEta σ x m) n ω +
        subgaussianExpProcess Y (σ ^ 2) (-kkGridEta σ x m) n ω) := by
    refine (Real.exp_le_exp.mpr hexp_ineq).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul (exp_le_kkGridWeight_of_pow_le hn1 hm_lo) hexp_sum
      (Real.exp_nonneg _) (kkGridWeight_pos m).le
  rw [kkMixtureSupermartingale_def]
  exact hsingle.trans ((summable_kkMixtureTerm Y hσ hx n ω).le_tsum m fun j _ ↦
    mul_nonneg (kkGridWeight_pos j).le
      (add_nonneg (subgaussianExpProcess_nonneg _ _ _ _ _)
        (subgaussianExpProcess_nonneg _ _ _ _ _)))

/-- Kaufmann–Koolen mixture martingale inclusion: for an independent `σ ^ 2`-sub-Gaussian
sequence with mean `μ₀` and any `x > 0`, there exists a nonnegative martingale `Z` adapted to
`prefixFiltration (fun j ω ↦ X (j + 1) ω - μ₀) _` with `Z 0 = 1` and
`{n * kl(μ̂_{1:n}; μ₀) - 3 log (1 + log n) - kkMixConst ≥ x} ⊆ {Z n ≥ exp (4 * x / 5)}`. -/
theorem kaufmann_koolen_lemma13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ₀ σ : ℝ} (hseq : IsPreChangeSeq P X μ₀ σ) {x : ℝ} (hx : 0 < x) :
    ∃ Z : ℕ → Ω → ℝ,
      Martingale Z
        (prefixFiltration (fun j ω ↦ X (j + 1) ω - μ₀)
          (fun j ↦ ((isPreChangeSeq_iff.mp hseq).2.2.1 (j + 1)).sub measurable_const)) P ∧
      (∀ ω, Z 0 ω = 1) ∧ (∀ n ω, 0 ≤ Z n ω) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ω,
        (n : ℝ) * gaussianKL σ (empMean X 1 n ω) μ₀ -
          3 * Real.log (1 + Real.log n) - kkMixConst ≥ x →
        Real.exp (4 * x / 5) ≤ Z n ω := by
  rcases isPreChangeSeq_iff.mp hseq with ⟨hP, hσ, hX_meas, hindep, hsubG⟩
  set Y : ℕ → Ω → ℝ := fun j ω ↦ X (j + 1) ω - μ₀
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hX_meas (j + 1)).sub measurable_const
  have hY_indep : iIndepFun Y P :=
    (hindep.precomp (fun a b (h : a + 1 = b + 1) ↦ by omega)).comp
      (fun _ z ↦ z - μ₀) (fun _ ↦ measurable_id.sub measurable_const)
  exact ⟨kkMixtureMartingale P Y σ x,
    martingale_kkMixtureMartingale hY_meas hY_indep hσ (fun j ↦ hsubG (j + 1) (by omega)) hx,
    kkMixtureMartingale_zero P Y σ x, kkMixtureMartingale_nonneg P Y σ x,
    fun n hn1 ω hY ↦ (kkMixtureSupermartingale_grid_inclusion X μ₀ hσ hx hn1 ω hY).trans
      (kkMixtureSupermartingale_le_kkMixtureMartingale Y hσ
        (fun j ↦ hsubG (j + 1) (by omega)) hx n ω)⟩

/-! ### Time-uniform KL concentration bound -/

/-- Time-uniform KL concentration inequality (non-strict threshold): for an independent
`σ ^ 2`-sub-Gaussian sequence with mean `μ₀` and any `δ ∈ (0, 1)`,
`P.real {ω | ∃ n ≥ 1, n * kl(μ̂_{1:n}; μ₀) - 3 log (1 + log n) ≥ (5/4) log (1/δ) + 11/2} ≤ δ`. -/
theorem mix_martin_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {μ₀ σ δ : ℝ} (hseq : IsPreChangeSeq P X μ₀ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      (n : ℝ) * gaussianKL σ (empMean X 1 n ω) μ₀ - 3 * Real.log (1 + Real.log n) ≥
        (5 / 4 : ℝ) * Real.log (1 / δ) + (11 / 2 : ℝ)} ≤ δ := by
  have hP : IsProbabilityMeasure P := (isPreChangeSeq_iff.mp hseq).1
  set y : ℝ := (5 / 4 : ℝ) * Real.log (1 / δ) + (11 / 2 : ℝ)
  set x : ℝ := y - kkMixConst
  have hx : 0 < x := by
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    dsimp only [x, y]; linarith [kkMixConst_le_eleven_halves]
  obtain ⟨Z, hsm, hZ0, hZnn, hincl⟩ := kaufmann_koolen_lemma13 hseq hx
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧
        (n : ℝ) * gaussianKL σ (empMean X 1 n ω) μ₀ - 3 * Real.log (1 + Real.log n) ≥ y} ⊆
      {ω | ∃ n : ℕ, Real.exp (4 * x / 5) ≤ Z n ω} := by
    rintro ω ⟨n, hn1, hyn⟩; exact ⟨n, hincl n hn1 ω (by dsimp only [x]; linarith)⟩
  have hville := hsm.supermartingale.measureReal_exists_ge_le_div
    (fun n ↦ Filter.Eventually.of_forall (hZnn n)) (Real.exp_pos (4 * x / 5))
  have hint0 : ∫ ω, Z 0 ω ∂P = 1 := by
    rw [show Z 0 = fun _ ↦ (1 : ℝ) from funext hZ0, integral_const, probReal_univ, one_smul]
  have hden_ge : 1 / δ ≤ Real.exp (4 * x / 5) :=
    (Real.exp_log (one_div_pos.mpr hδ0)).symm.trans_le
      (Real.exp_le_exp.mpr (by dsimp only [x, y]; linarith [kkMixConst_le_eleven_halves]))
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hville.trans ?_)
  rw [hint0]
  exact (one_div_le_one_div_of_le (one_div_pos.mpr hδ0) hden_ge).trans_eq (one_div_one_div δ)

/-- Strict-threshold time-uniform KL concentration inequality: for an independent
`σ ^ 2`-sub-Gaussian sequence with mean `μ₀` and any `δ ∈ (0, 1)`,
`P.real {ω | ∃ n ≥ 1, n * kl(μ̂_{1:n}; μ₀) - 3 log (1 + log n) > (5/4) log (1/δ) + 11/2} ≤ δ`. -/
theorem mix_martin_bound_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {μ₀ σ δ : ℝ} (hseq : IsPreChangeSeq P X μ₀ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      (n : ℝ) * gaussianKL σ (empMean X 1 n ω) μ₀ - 3 * Real.log (1 + Real.log n) >
        (5 / 4 : ℝ) * Real.log (1 / δ) + (11 / 2 : ℝ)} ≤ δ := by
  have hP : IsProbabilityMeasure P := (isPreChangeSeq_iff.mp hseq).1
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (mix_martin_bound hseq hδ0 hδ1)
  rintro ω ⟨n, hn1, hgt⟩; exact ⟨n, hn1, le_of_lt hgt⟩

/-- Shifted-index time-uniform KL concentration inequality starting at any index `k ≥ 1`. -/
theorem mix_martin_bound_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {μ₀ σ δ : ℝ} (hseq : IsPreChangeSeq P X μ₀ σ) {k : ℕ} (hk : 1 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∃ r : ℕ, 1 ≤ r ∧
      (r : ℝ) * gaussianKL σ (empMean X k (k + r - 1) ω) μ₀ - 3 * Real.log (1 + Real.log r) ≥
        (5 / 4 : ℝ) * Real.log (1 / δ) + (11 / 2 : ℝ)} ≤ δ := by
  rcases isPreChangeSeq_iff.mp hseq with ⟨hP, hσ, hX_meas, hindep, hsubG⟩
  let X' : ℕ → Ω → ℝ := fun j ω ↦ X (k + j - 1) ω
  have hseq' : IsPreChangeSeq P X' μ₀ σ := isPreChangeSeq_iff.mpr
    ⟨hP, hσ, fun _ ↦ hX_meas _,
      hindep.precomp (fun a b (h : k + a - 1 = k + b - 1) ↦ by omega),
      fun j hj ↦ hsubG _ (by omega)⟩
  have hemp : ∀ r : ℕ, 1 ≤ r → ∀ ω, empMean X k (k + r - 1) ω = empMean X' 1 r ω := by
    intro r hr ω
    have hsum : ∑ i ∈ Finset.Icc k (k + r - 1), X i ω = ∑ j ∈ Finset.Icc 1 r, X' j ω :=
      Finset.sum_bij (fun i _ ↦ i + 1 - k)
        (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega))
        (fun _ hi₁ _ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨k + j - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi; dsimp only [X']; congr 1; omega)
    have hden : ((k + r - 1 - k + 1 : ℕ) : ℝ) = ((r - 1 + 1 : ℕ) : ℝ) := by congr 1; omega
    rw [empMean_def, empMean_def, hsum, hden]
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (mix_martin_bound hseq' hδ0 hδ1)
  rintro ω ⟨r, hr, h⟩; exact ⟨r, hr, by rwa [← hemp r hr ω]⟩

end Papers.arxiv_2501_10974
