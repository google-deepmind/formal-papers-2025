module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02037.Defs
public import Papers.arxiv_2509_02037.LorentzInvariance
public import Papers.arxiv_2509_02037.BesselMoments

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import TauCeti.Analysis.SpecialFunctions.BesselI
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root Lemma for `Z - Σ` and Feasible Domain `D_β`

This module formalizes the strict Minkowski Cauchy–Schwarz lower bound on `Z`, the root
existence-uniqueness lemma for `Z - Σ` (Lemma 3.1, L381–411, with `\eqref{limits}`), and the
connected-interval and constant-sign structure of `D_β` (Proposition 3.2 part (i)) in
`arXiv:2509.02037v1`, Section 3, verified under standard Lean axioms.

## Main declarations

* `mul_mul_c_sq_le_lorentzInner_fourMom`, `mul_sq_c_sq_lt_lorentzInner_fourMom`,
  `sum_mul_nu_reducedDensity_lt_zInvariant`: Minkowski Cauchy–Schwarz inequality and strict lower
  bound `c ∑ m_i ν_i ∫ f_i / p_i⁰ < Z`.
* `contDiffOn_sigmaFun`, `deriv_sigmaFun_neg`, `strictAntiOn_sigmaFun`,
  `strictMonoOn_zInvariant_sub_sigmaFun`, `existsUnique_betaSharp`, `betaSharp`,
  `zInvariant_sub_sigmaFun_pos_iff`: smoothness, monotonicity, limits, and unique root `β#` of
  `Z - Σ`.
* `kAuxFun`, `kAuxFun_pos`, `hasDerivAt_zSubSigma_div_xiFun`, `cInfinity`,
  `tendsto_abs_zSubSigma_div_xiFun_nhdsGT_zero`, `tendsto_zSubSigma_div_xiFun_atTop`,
  `tendsto_abs_zSubSigma_div_xiFun_atTop_of_massDefect_zero`, `isOpen_feasibleBetaDomain`,
  `feasibleBetaDomain_bddBelow_pos`, `feasibleBetaDomain_eq_interval`,
  `xiFun_const_sign_on_feasibleBetaDomain`: structure of `D_β` (Proposition 3.2 part (i)).

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`:
  Lemma 3.1 (`\eqref{limits}`, `\eqref{limits1}`, L381–411); Proposition 3.2 part (i)
  (`\label{JF2}`, `\eqref{limits2}`, `\eqref{monotone}`, L466–509).

## Formalization Notes

* Line 469 describes `C_∞` as a positive constant for `Δm ≠ 0` and L504–507 sets `Δm > 0` without
  loss of generality on `I = (β_l, ∞)`. When `Δm < 0`, `C_∞ < 0` and `(Z - Σ) / ξ` strictly
  decreases on `(β_l, ∞)` from `min(ν_3 ∫ f_3 / p_3⁰, ν_4 ∫ f_4 / p_4⁰)` to `C_∞`; both signs of
  `Δm` are proved explicitly here, and `D_β` remains a single open interval on which `ξ` has
  constant sign.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology InnerProductSpace ContDiff

namespace Papers.arxiv_2509_02037

/-! ### Private integrability, positivity, and Lorentz-bilinear moment helpers -/

private lemma integrable_div_energy {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf : Integrable f) : Integrable (fun p : Mom3 ↦ f p / energy c m p) := by
  have hae : AEStronglyMeasurable (fun p : Mom3 ↦ f p / energy c m p) volume :=
    (hf.aestronglyMeasurable.mul
      ((continuous_energy c m).inv₀ fun p ↦ (energy_pos hc hm p).ne').aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ (div_eq_mul_inv (f p) (energy c m p)).symm)
  refine (hf.norm.const_mul (c * m)⁻¹).mono' hae (Eventually.of_forall fun p ↦ ?_)
  have hE : 0 < energy c m p := energy_pos hc hm p
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hE, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ hE (mul_pos hc hm)).mpr (mul_le_energy hc.le hm.le p)) (abs_nonneg _)

private lemma reducedDensity_pos {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c) (hm : 0 < m)
    (hf_nonneg : ∀ p, 0 ≤ f p) (hf_int : Integrable f) (hf_ne : ¬ f =ᵐ[volume] 0) :
    0 < ∫ p : Mom3, f p / energy c m p := by
  have hnn : 0 ≤ fun p : Mom3 ↦ f p / energy c m p := fun p ↦
    div_nonneg (hf_nonneg p) (energy_nonneg c m p)
  by_contra hle; push Not at hle
  have hae := (integral_eq_zero_iff_of_nonneg hnn (integrable_div_energy hc hm hf_int)).mp
    (le_antisymm hle (integral_nonneg hnn))
  refine hf_ne ?_; filter_upwards [hae] with p hp
  exact (div_eq_zero_iff.mp hp).resolve_right (energy_pos hc hm p).ne'

private lemma integrable_smul_fourMom_div_energy {c m : ℝ} {f : Mom3 → ℝ} (hc : 0 < c)
    (hm : 0 < m) (hf : Integrable f) :
    Integrable (fun p : Mom3 ↦ (f p / energy c m p) • fourMom c m p) := by
  have hfour : Continuous (fun p : Mom3 ↦ fourMom c m p) := by
    rw [show fourMom c m = fun p ↦ (energy c m p, p) from funext (fourMom_def c m)]
    exact (continuous_energy c m).prodMk continuous_id
  have hinvE : Continuous (fun p : Mom3 ↦ (energy c m p)⁻¹) :=
    (continuous_energy c m).inv₀ fun p ↦ (energy_pos hc hm p).ne'
  have hae : AEStronglyMeasurable
      (fun p : Mom3 ↦ (f p / energy c m p) • fourMom c m p) volume := by
    rw [show (fun p : Mom3 ↦ (f p / energy c m p) • fourMom c m p) =
        fun p ↦ f p • ((energy c m p)⁻¹ • fourMom c m p) from funext fun p ↦ by
      rw [div_eq_mul_inv, mul_smul]]
    exact hf.aestronglyMeasurable.smul (hinvE.smul hfour).aestronglyMeasurable
  refine hf.norm.mono' hae (Eventually.of_forall fun p ↦ ?_)
  have hE : 0 < energy c m p := energy_pos hc hm p
  have hnorm_four : ‖fourMom c m p‖ = energy c m p := by
    rw [fourMom_def, Prod.norm_mk, Real.norm_of_nonneg hE.le]
    exact max_eq_left (norm_lt_energy hc hm p).le
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hE, hnorm_four,
    div_mul_cancel₀ _ hE.ne']; rfl

private lemma integrable_coord_prod {φ ψ : Mom3 → FourVec} (hφ : Integrable φ)
    (hψ : Integrable ψ) (μ : Fin 4) :
    Integrable (fun x : Mom3 × Mom3 ↦ fourVecCoord (φ x.1) μ * fourVecCoord (ψ x.2) μ) := by
  have h1 := ((fourVecCoordCLM μ).integrable_comp hφ).congr
    (Eventually.of_forall fun p ↦ fourVecCoordCLM_apply μ (φ p))
  have h2 := ((fourVecCoordCLM μ).integrable_comp hψ).congr
    (Eventually.of_forall fun q ↦ fourVecCoordCLM_apply μ (ψ q))
  rw [Measure.volume_eq_prod Mom3 Mom3]; exact h1.mul_prod h2

private lemma lorentzInner_integral_eq {φ ψ : Mom3 → FourVec} (hφ : Integrable φ)
    (hψ : Integrable ψ) :
    lorentzInner (∫ p : Mom3, φ p) (∫ q : Mom3, ψ q) =
      ∫ x : Mom3 × Mom3, lorentzInner (φ x.1) (ψ x.2) := by
  have hcoord : ∀ {χ : Mom3 → FourVec}, Integrable χ → ∀ μ : Fin 4,
      fourVecCoord (∫ p : Mom3, χ p) μ = ∫ p : Mom3, fourVecCoord (χ p) μ := fun hχ μ ↦ by
    rw [← fourVecCoordCLM_apply, ← (fourVecCoordCLM μ).integral_comp_comm hχ]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ fourVecCoordCLM_apply μ _)
  have hint := fun μ ↦ integrable_coord_prod hφ hψ μ
  have hprod : ∀ μ : Fin 4, fourVecCoord (∫ p : Mom3, φ p) μ * fourVecCoord (∫ q : Mom3, ψ q) μ =
      ∫ x : Mom3 × Mom3, fourVecCoord (φ x.1) μ * fourVecCoord (ψ x.2) μ := fun μ ↦ by
    rw [hcoord hφ μ, hcoord hψ μ, ← integral_prod_mul, ← Measure.volume_eq_prod Mom3 Mom3]
  have h01 := integral_add (hint (Fin.succ 0)) (hint (Fin.succ 1))
  have h012 := integral_add ((hint (Fin.succ 0)).add (hint (Fin.succ 1))) (hint (Fin.succ 2))
  have hall := integral_sub (hint 0)
    (((hint (Fin.succ 0)).add (hint (Fin.succ 1))).add (hint (Fin.succ 2)))
  dsimp only [Pi.add_apply, Pi.sub_apply] at h01 h012 hall
  rw [lorentzInner_eq_coord, Fin.sum_univ_three]
  simp_rw [← fourVecCoord_zero, ← fourVecCoord_succ, hprod]; rw [← h01, ← h012, ← hall]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [lorentzInner_eq_coord, Fin.sum_univ_three]
  simp only [fourVecCoord_zero, fourVecCoord_succ]

private lemma integrable_lorentzInner_prod {φ ψ : Mom3 → FourVec} (hφ : Integrable φ)
    (hψ : Integrable ψ) :
    Integrable (fun x : Mom3 × Mom3 ↦ lorentzInner (φ x.1) (ψ x.2)) := by
  have h := integrable_coord_prod hφ hψ
  refine ((h 0).sub (((h (Fin.succ 0)).add (h (Fin.succ 1))).add (h (Fin.succ 2)))).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [lorentzInner_eq_coord, Fin.sum_univ_three]; simp only [fourVecCoord_zero, fourVecCoord_succ]

private lemma lorentzInner_partialParticleFourFlow {c : ℝ} {m : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hf : ∀ i, Integrable (f i)) (i j : Fin 4) :
    lorentzInner (partialParticleFourFlow c (m i) (f i))
        (partialParticleFourFlow c (m j) (f j)) =
      c ^ 2 * ∫ x : Mom3 × Mom3,
        (f i x.1 / energy c (m i) x.1) * (f j x.2 / energy c (m j) x.2) *
          lorentzInner (fourMom c (m i) x.1) (fourMom c (m j) x.2) := by
  rw [partialParticleFourFlow_def, partialParticleFourFlow_def,
    lorentzInner_smul_left, lorentzInner_smul_right,
    lorentzInner_integral_eq (integrable_smul_fourMom_div_energy hc (hm i) (hf i))
      (integrable_smul_fourMom_div_energy hc (hm j) (hf j)), ← mul_assoc, ← sq]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [lorentzInner_smul_left, lorentzInner_smul_right]; ring

/-! ### Minkowski Cauchy–Schwarz and strict lower bound on `Z` -/

/-- Minkowski Cauchy–Schwarz inequality for on-shell 4-momenta: `c² m₁ m₂ ≤ p₁^μ p₂_μ`. -/
theorem mul_mul_c_sq_le_lorentzInner_fourMom {c m1 m2 : ℝ} (hc : 0 ≤ c) (hm1 : 0 ≤ m1)
    (hm2 : 0 ≤ m2) (p q : Mom3) :
    c ^ 2 * m1 * m2 ≤ lorentzInner (fourMom c m1 p) (fourMom c m2 q) := by
  rw [lorentzInner_apply, fourMom_fst, fourMom_snd, fourMom_fst, fourMom_snd]
  by_cases hpq : ⟪p, q⟫_ℝ ≤ 0
  · have h1 := mul_le_mul (mul_le_energy hc hm1 p) (mul_le_energy hc hm2 q)
      (mul_nonneg hc hm2) (energy_nonneg c m1 p)
    linarith
  · push Not at hpq
    have hnsq : ‖m2 • p - m1 • q‖ ^ 2 =
        m2 ^ 2 * ‖p‖ ^ 2 - 2 * m1 * m2 * ⟪p, q⟫_ℝ + m1 ^ 2 * ‖q‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
    have hdiff : (energy c m1 p * energy c m2 q) ^ 2 - (⟪p, q⟫_ℝ + c ^ 2 * m1 * m2) ^ 2 =
        c ^ 2 * ‖m2 • p - m1 • q‖ ^ 2 + (‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2) := by
      linear_combination (energy c m2 q ^ 2) * (energy_sq c m1 p) +
        ((c * m1) ^ 2 + ‖p‖ ^ 2) * (energy_sq c m2 q) - c ^ 2 * hnsq
    have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
      simpa [sq, sq_abs, mul_mul_mul_comm] using
        mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm p q)
    have hprod : 0 ≤ (energy c m1 p * energy c m2 q - (⟪p, q⟫_ℝ + c ^ 2 * m1 * m2)) *
        (energy c m1 p * energy c m2 q + (⟪p, q⟫_ℝ + c ^ 2 * m1 * m2)) := by
      have h1 : 0 ≤ c ^ 2 * ‖m2 • p - m1 • q‖ ^ 2 := by positivity
      linarith
    have hsum_pos : 0 < energy c m1 p * energy c m2 q + (⟪p, q⟫_ℝ + c ^ 2 * m1 * m2) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (energy_nonneg c m1 p) (energy_nonneg c m2 q))
        (by positivity)
    linarith [nonneg_of_mul_nonneg_left hprod hsum_pos]

/-- Strict Minkowski Cauchy–Schwarz inequality for equal positive mass and distinct 3-momenta:
`c² m² < p^μ q_μ` whenever `0 < c`, `0 < m`, and `p ≠ q`. -/
theorem mul_sq_c_sq_lt_lorentzInner_fourMom {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {p q : Mom3}
    (hpq : p ≠ q) :
    c ^ 2 * m ^ 2 < lorentzInner (fourMom c m p) (fourMom c m q) := by
  rw [lorentzInner_apply, fourMom_fst, fourMom_snd, fourMom_fst, fourMom_snd]
  by_cases hneg : ⟪p, q⟫_ℝ + c ^ 2 * m ^ 2 ≤ 0
  · linarith [mul_pos (energy_pos hc hm p) (energy_pos hc hm q)]
  · push Not at hneg
    have hdiff : (energy c m p * energy c m q) ^ 2 - (⟪p, q⟫_ℝ + c ^ 2 * m ^ 2) ^ 2 =
        (c * m) ^ 2 * ‖p - q‖ ^ 2 + (‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2) := by
      linear_combination (energy c m q ^ 2) * (energy_sq c m p) +
        ((c * m) ^ 2 + ‖p‖ ^ 2) * (energy_sq c m q) - (c * m) ^ 2 * (norm_sub_sq_real p q)
    have hcs : ⟪p, q⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
      simpa [sq, sq_abs, mul_mul_mul_comm] using
        mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm p q)
    have hnorm : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hpos : 0 < (c * m) ^ 2 * ‖p - q‖ ^ 2 := by positivity
    have hprod : 0 < (energy c m p * energy c m q - (⟪p, q⟫_ℝ + c ^ 2 * m ^ 2)) *
        (energy c m p * energy c m q + (⟪p, q⟫_ℝ + c ^ 2 * m ^ 2)) := by linarith
    have hsum_pos : 0 < energy c m p * energy c m q + (⟪p, q⟫_ℝ + c ^ 2 * m ^ 2) :=
      add_pos (mul_pos (energy_pos hc hm p) (energy_pos hc hm q)) hneg
    linarith [pos_of_mul_pos_left hprod hsum_pos.le]

private lemma integrable_lorentzExcess {c : ℝ} {m : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hf : ∀ i, Integrable (f i)) (i j : Fin 4) :
    Integrable (fun x : Mom3 × Mom3 ↦
      (f i x.1 / energy c (m i) x.1) * (f j x.2 / energy c (m j) x.2) *
        (lorentzInner (fourMom c (m i) x.1) (fourMom c (m j) x.2) - c ^ 2 * m i * m j)) := by
  have hlor := integrable_lorentzInner_prod
    (integrable_smul_fourMom_div_energy hc (hm i) (hf i))
    (integrable_smul_fourMom_div_energy hc (hm j) (hf j))
  have hconst : Integrable (fun x : Mom3 × Mom3 ↦
      (f i x.1 / energy c (m i) x.1) * (f j x.2 / energy c (m j) x.2) * (c ^ 2 * m i * m j)) := by
    rw [Measure.volume_eq_prod Mom3 Mom3]
    exact ((integrable_div_energy hc (hm i) (hf i)).mul_prod
      (integrable_div_energy hc (hm j) (hf j))).mul_const _
  refine (hlor.sub hconst).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]; rw [lorentzInner_smul_left, lorentzInner_smul_right]; ring

private lemma integral_diag_excess_pos {c m0 : ℝ} {f0 : Mom3 → ℝ} (hc : 0 < c) (hm0 : 0 < m0)
    (hf0_nn : ∀ p, 0 ≤ f0 p) (hf0_int : Integrable f0) (hf0_ne : ¬ f0 =ᵐ[volume] 0)
    (hint : Integrable (fun x : Mom3 × Mom3 ↦
      (f0 x.1 / energy c m0 x.1) * (f0 x.2 / energy c m0 x.2) *
        (lorentzInner (fourMom c m0 x.1) (fourMom c m0 x.2) - c ^ 2 * m0 * m0))) :
    0 < ∫ x : Mom3 × Mom3,
      (f0 x.1 / energy c m0 x.1) * (f0 x.2 / energy c m0 x.2) *
        (lorentzInner (fourMom c m0 x.1) (fourMom c m0 x.2) - c ^ 2 * m0 * m0) := by
  let h : Mom3 → ℝ := fun p ↦ max (hf0_int.aestronglyMeasurable.mk f0 p) 0
  have hh_ae : f0 =ᵐ[volume] h := by
    filter_upwards [hf0_int.aestronglyMeasurable.ae_eq_mk] with p hp
    exact hp.trans (max_eq_left (hp ▸ hf0_nn p)).symm
  have hh_nn : ∀ p, 0 ≤ h p := fun p ↦ le_max_right _ _
  let Δh : Mom3 × Mom3 → ℝ := fun x ↦
    (h x.1 / energy c m0 x.1) * (h x.2 / energy c m0 x.2) *
      (lorentzInner (fourMom c m0 x.1) (fourMom c m0 x.2) - c ^ 2 * m0 * m0)
  have hcongr : (fun x : Mom3 × Mom3 ↦
      (f0 x.1 / energy c m0 x.1) * (f0 x.2 / energy c m0 x.2) *
        (lorentzInner (fourMom c m0 x.1) (fourMom c m0 x.2) - c ^ 2 * m0 * m0)) =ᵐ[volume]
      Δh := by
    rw [Measure.volume_eq_prod Mom3 Mom3]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh_ae,
      Measure.quasiMeasurePreserving_snd.ae hh_ae] with x hx1 hx2
    dsimp only [Δh]; rw [hx1, hx2]
  rw [integral_congr_ae hcongr]
  have hΔ_nn : 0 ≤ᵐ[volume] Δh := Eventually.of_forall fun x ↦ mul_nonneg
    (mul_nonneg (div_nonneg (hh_nn x.1) (energy_nonneg c m0 x.1))
      (div_nonneg (hh_nn x.2) (energy_nonneg c m0 x.2)))
    (sub_nonneg.mpr (mul_mul_c_sq_le_lorentzInner_fourMom hc.le hm0.le hm0.le x.1 x.2))
  rw [integral_pos_iff_support_of_nonneg_ae hΔ_nn (hint.congr hcongr)]
  let S : Set Mom3 := {p : Mom3 | 0 < h p}
  have hS_pos : 0 < (volume : Measure Mom3) S := by
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hS_eq : S = {p : Mom3 | ¬ h p = 0} := by ext p; simp [S, (hh_nn p).lt_iff_ne, eq_comm]
    exact hf0_ne (hh_ae.trans (ae_iff.mpr (hS_eq ▸ h0)))
  have hSS_pos : 0 < (volume : Measure (Mom3 × Mom3)) (S ×ˢ S) := by
    rw [Measure.volume_eq_prod Mom3 Mom3, Measure.prod_prod]
    exact ENNReal.mul_pos hS_pos.ne' hS_pos.ne'
  let diag : Set (Mom3 × Mom3) := {x : Mom3 × Mom3 | x.1 = x.2}
  have hdiag_meas : MeasurableSet diag :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag_null : (volume : Measure (Mom3 × Mom3)) diag = 0 := by
    rw [Measure.volume_eq_prod Mom3 Mom3, Measure.prod_apply hdiag_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag_meas)).mpr
      (Eventually.of_forall fun p ↦ ?_)
    have hpre : Prod.mk p ⁻¹' diag = {p} := by ext q; simp [diag, eq_comm]
    dsimp only; rw [hpre, measure_singleton]; rfl
  refine lt_of_lt_of_le (by rwa [measure_sdiff_null hdiag_null] :
      0 < (volume : Measure (Mom3 × Mom3)) ((S ×ˢ S) \ diag)) (measure_mono ?_)
  rintro ⟨p, q⟩ ⟨⟨hpS, hqS⟩, hpq⟩
  have hex_pos : 0 < lorentzInner (fourMom c m0 p) (fourMom c m0 q) - c ^ 2 * m0 * m0 := by
    have hlt := mul_sq_c_sq_lt_lorentzInner_fourMom hc hm0 hpq; rw [sq] at hlt; linarith
  exact (mul_pos (mul_pos (div_pos hpS (energy_pos hc hm0 p))
    (div_pos hqS (energy_pos hc hm0 q))) hex_pos).ne'

/-- Strict lower bound `c * ∑ i, m_i * ν_i * ∫ f_i / p_i⁰ < Z` on `zInvariant`. -/
theorem sum_mul_nu_reducedDensity_lt_zInvariant {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    c * ∑ i : Fin 4, m i * nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p) <
      zInvariant c m τ f := by
  let R : Fin 4 → ℝ := fun i ↦ ∫ p : Mom3, f i p / energy c (m i) p
  let S : ℝ := ∑ i : Fin 4, m i * nu c m τ i * R i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (hm i).le (nu_pos hc hm hτ i).le)
    (integral_nonneg fun p ↦ div_nonneg (hf_nonneg i p) (energy_nonneg c (m i) p))
  let V : FourVec := ∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i)
  have hV_norm : TauCeti.minkowskiNormSq V = ∑ i : Fin 4, ∑ j : Fin 4, nu c m τ i * nu c m τ j *
      lorentzInner (partialParticleFourFlow c (m i) (f i))
        (partialParticleFourFlow c (m j) (f j)) := by
    rw [← lorentzInner_self]; dsimp only [V]
    simp_rw [Fin.sum_univ_four, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_add_right, lorentzInner_smul_right]; ring
  let E_int : Fin 4 → Fin 4 → ℝ := fun i j ↦
    ∫ x : Mom3 × Mom3, (f i x.1 / energy c (m i) x.1) * (f j x.2 / energy c (m j) x.2) *
      (lorentzInner (fourMom c (m i) x.1) (fourMom c (m j) x.2) - c ^ 2 * m i * m j)
  have hE_nonneg : ∀ i j, 0 ≤ E_int i j := fun i j ↦ integral_nonneg fun x ↦ mul_nonneg
    (mul_nonneg (div_nonneg (hf_nonneg i x.1) (energy_nonneg c (m i) x.1))
      (div_nonneg (hf_nonneg j x.2) (energy_nonneg c (m j) x.2)))
    (sub_nonneg.mpr (mul_mul_c_sq_le_lorentzInner_fourMom hc.le (hm i).le (hm j).le x.1 x.2))
  have hE00_pos : 0 < E_int 0 0 := integral_diag_excess_pos hc (hm 0) (hf_nonneg 0)
    (hf_int 0) (hf_ne 0) (integrable_lorentzExcess hc hm hf_int 0 0)
  have hterm_eq : ∀ i j, lorentzInner (partialParticleFourFlow c (m i) (f i))
        (partialParticleFourFlow c (m j) (f j)) =
      c ^ 2 * (E_int i j + c ^ 2 * (m i * R i) * (m j * R j)) := fun i j ↦ by
    rw [lorentzInner_partialParticleFourFlow hc hm hf_int i j]; congr 1
    have hconst_int : Integrable (fun x : Mom3 × Mom3 ↦ (f i x.1 / energy c (m i) x.1) *
        (f j x.2 / energy c (m j) x.2) * (c ^ 2 * m i * m j)) := by
      rw [Measure.volume_eq_prod Mom3 Mom3]
      exact ((integrable_div_energy hc (hm i) (hf_int i)).mul_prod
        (integrable_div_energy hc (hm j) (hf_int j))).mul_const _
    have hR_prod : ∫ x : Mom3 × Mom3, (f i x.1 / energy c (m i) x.1) *
        (f j x.2 / energy c (m j) x.2) * (c ^ 2 * m i * m j) =
        c ^ 2 * (m i * R i) * (m j * R j) := by
      rw [integral_mul_const, show c ^ 2 * (m i * R i) * (m j * R j) =
        (R i * R j) * (c ^ 2 * m i * m j) by dsimp [R]; ring, ← integral_prod_mul,
        ← Measure.volume_eq_prod Mom3 Mom3]
    rw [← hR_prod, ← integral_add (integrable_lorentzExcess hc hm hf_int i j) hconst_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hSsq : (c * (c * S)) ^ 2 = c ^ 2 * ∑ i : Fin 4, ∑ j : Fin 4,
      nu c m τ i * nu c m τ j * (c ^ 2 * (m i * R i) * (m j * R j)) := by
    rw [show (c * (c * S)) ^ 2 = c ^ 2 * (c ^ 2 * (S * S)) by ring, Finset.sum_mul_sum,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hV_split : TauCeti.minkowskiNormSq V =
      c ^ 2 * (∑ i : Fin 4, ∑ j : Fin 4, nu c m τ i * nu c m τ j * E_int i j) +
        (c * (c * S)) ^ 2 := by
    rw [hV_norm, hSsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm_eq]; ring
  have hsum_pos : 0 < ∑ i : Fin 4, ∑ j : Fin 4, nu c m τ i * nu c m τ j * E_int i j :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (nu_pos hc hm hτ i).le (nu_pos hc hm hτ j).le) (hE_nonneg i j))
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun j _ ↦ mul_nonneg
        (mul_nonneg (nu_pos hc hm hτ 0).le (nu_pos hc hm hτ j).le) (hE_nonneg 0 j))
        ⟨0, Finset.mem_univ 0,
          mul_pos (mul_pos (nu_pos hc hm hτ 0) (nu_pos hc hm hτ 0)) hE00_pos⟩⟩
  have hsqrt_lt : c * (c * S) < √(TauCeti.minkowskiNormSq V) := by
    rw [← Real.sqrt_sq (mul_nonneg hc.le (mul_nonneg hc.le hS_nonneg))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos (sq_pos_of_pos hc) hsum_pos])
  rw [zInvariant_def]; exact (lt_div_iff₀ hc).mpr (by simpa [S, R, mul_comm] using hsqrt_lt)

/-! ### Lemma 3.1: smoothness, monotonicity, limits, and unique root of `Z - Σ` -/

/-- `sigmaFun c m τ f` is `C^∞` on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_sigmaFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) : ContDiffOn ℝ ∞ (sigmaFun c m τ f) (Ioi 0) := by
  have hfun : sigmaFun c m τ f = fun β ↦
      ∑ i : Fin 4, mRatio c (m i) β * (nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p) := by
    ext β; rw [sigmaFun_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]; exact ContDiffOn.sum fun i _ ↦ (contDiffOn_mRatio hc (hm i)).mul contDiffOn_const

/-- `sigmaFun c m τ f` is continuous on `(0, ∞)`. -/
theorem continuousOn_sigmaFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) : ContinuousOn (sigmaFun c m τ f) (Ioi 0) :=
  (contDiffOn_sigmaFun hc hm).continuousOn

private lemma hasDerivAt_sigmaFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (sigmaFun c m τ f)
      (∑ i : Fin 4, deriv (mRatio c (m i)) β * nu c m τ i *
        (∫ p : Mom3, f i p / energy c (m i) p)) β := by
  have hfun : sigmaFun c m τ f = fun x ↦
      ∑ i : Fin 4, mRatio c (m i) x * (nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p) := by
    ext x; rw [sigmaFun_def]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  refine (HasDerivAt.fun_sum fun i _ ↦ (((differentiableOn_mRatio hc (hm i)).differentiableAt
    (Ioi_mem_nhds hβ)).hasDerivAt).mul_const _).congr_deriv ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Strict negativity of `(Σ)'(β̃)` on `(0, ∞)`. -/
theorem deriv_sigmaFun_neg {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    {β : ℝ} (hβ : 0 < β) : deriv (sigmaFun c m τ f) β < 0 := by
  rw [(hasDerivAt_sigmaFun hc hm hβ).deriv]
  exact Finset.sum_neg (fun i _ ↦ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (deriv_mRatio_neg hc (hm i) hβ) (nu_pos hc hm hτ i))
    (reducedDensity_pos hc (hm i) (hf_nonneg i) (hf_int i) (hf_ne i))) Finset.univ_nonempty

/-- `sigmaFun c m τ f` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_sigmaFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    StrictAntiOn (sigmaFun c m τ f) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_sigmaFun hc hm) fun _ hx ↦
    deriv_sigmaFun_neg hc hm hτ hf_nonneg hf_int hf_ne (interior_subset hx)

/-- `β ↦ Z - Σ(β)` is strictly monotone on `(0, ∞)`. -/
theorem strictMonoOn_zInvariant_sub_sigmaFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    StrictMonoOn (fun β ↦ zInvariant c m τ f - sigmaFun c m τ f β) (Ioi 0) :=
  fun _ hx _ hy hxy ↦ sub_lt_sub_left
    (strictAntiOn_sigmaFun hc hm hτ hf_nonneg hf_int hf_ne hx hy hxy) _

/-- `Z - Σ(β) → -∞` as `β → 0⁺`. -/
theorem tendsto_zInvariant_sub_sigmaFun_nhdsGT_zero {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    Tendsto (fun β ↦ zInvariant c m τ f - sigmaFun c m τ f β) (𝓝[>] 0) atBot := by
  have ht0 : Tendsto (fun β ↦ mRatio c (m 0) β * nu c m τ 0 *
      ∫ p : Mom3, f 0 p / energy c (m 0) p) (𝓝[>] 0) atTop :=
    ((tendsto_mRatio_nhdsGT_zero hc (hm 0)).atTop_mul_const (nu_pos hc hm hτ 0)).atTop_mul_const
      (reducedDensity_pos hc (hm 0) (hf_nonneg 0) (hf_int 0) (hf_ne 0))
  have hsum : Tendsto (sigmaFun c m τ f) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [ht0.eventually (eventually_ge_atTop B), self_mem_nhdsWithin] with β hB
      (hβ : 0 < β)
    rw [sigmaFun_def]
    refine hB.trans (Finset.single_le_sum (f := fun i : Fin 4 ↦
      mRatio c (m i) β * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p) (fun i _ ↦
        mul_nonneg (mul_nonneg (mRatio_pos hc (hm i) hβ).le (nu_pos hc hm hτ i).le)
          (reducedDensity_pos hc (hm i) (hf_nonneg i) (hf_int i) (hf_ne i)).le)
      (Finset.mem_univ 0))
  simpa only [sub_eq_add_neg, Function.comp_def] using
    tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsum)

/-- Large-`β` limit of `Z - Σ(β)` as `β → ∞`. -/
theorem tendsto_zInvariant_sub_sigmaFun_atTop {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    Tendsto (fun β ↦ zInvariant c m τ f - sigmaFun c m τ f β) atTop
      (𝓝 (zInvariant c m τ f -
        c * ∑ i : Fin 4, m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p)) := by
  have hterm : ∀ i : Fin 4,
      Tendsto (fun β ↦ mRatio c (m i) β * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p)
        atTop (𝓝 (c * m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p)) := fun i ↦
    ((tendsto_mRatio_atTop hc (hm i)).mul_const (nu c m τ i)).mul_const _
  have hsum : Tendsto (sigmaFun c m τ f) atTop
      (𝓝 (c * ∑ i : Fin 4, m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p)) := by
    have heq : (∑ i : Fin 4, c * m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p) =
        c * ∑ i : Fin 4, m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← heq, show sigmaFun c m τ f = fun β ↦
      ∑ i : Fin 4, mRatio c (m i) β * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p
      from funext (sigmaFun_def c m τ f)]
    simp_rw [Fin.sum_univ_four]; exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
  exact tendsto_const_nhds.sub hsum

/-- Existence and uniqueness of the root `β# > 0` of `Z - Σ(β̃) = 0` on `(0, ∞)`. -/
theorem existsUnique_betaSharp {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    ∃! β : ℝ, 0 < β ∧ zInvariant c m τ f - sigmaFun c m τ f β = 0 := by
  let g : ℝ → ℝ := fun β ↦ zInvariant c m τ f - sigmaFun c m τ f β
  obtain ⟨a, ha_neg, ha_pos⟩ :=
    (((tendsto_zInvariant_sub_sigmaFun_nhdsGT_zero hc hm hτ hf_nonneg hf_int hf_ne).eventually
      (eventually_lt_atBot 0)).and self_mem_nhdsWithin).exists
  have hlim_pos : 0 < zInvariant c m τ f -
      c * ∑ i : Fin 4, m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p :=
    sub_pos.mpr (sum_mul_nu_reducedDensity_lt_zInvariant hc hm hτ hf_nonneg hf_int hf_ne)
  obtain ⟨b, hb_pos, hb_gt⟩ :=
    (((tendsto_zInvariant_sub_sigmaFun_atTop hc hm).eventually (Ioi_mem_nhds hlim_pos)).and
      (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn g (Icc a b) :=
    (continuousOn_const.sub (continuousOn_sigmaFun hc hm)).mono fun x hx ↦
      mem_Ioi.mpr ((mem_Ioi.mp ha_pos).trans_le hx.1)
  obtain ⟨β, hβ_mem, hβ_root⟩ := intermediate_value_Icc hb_gt.le hcont
    ⟨(ha_neg : g a < 0).le, (hb_pos : 0 < g b).le⟩
  refine ⟨β, ⟨(mem_Ioi.mp ha_pos).trans_le hβ_mem.1, hβ_root⟩, fun β' ⟨hβ'_pos, hβ'_root⟩ ↦ ?_⟩
  exact (strictMonoOn_zInvariant_sub_sigmaFun hc hm hτ hf_nonneg hf_int hf_ne).injOn hβ'_pos
    ((mem_Ioi.mp ha_pos).trans_le hβ_mem.1) (hβ'_root.trans hβ_root.symm)

/-- Unique root `β# ∈ (0, ∞)` of `Z - Σ(β̃) = 0`. -/
def betaSharp (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  Classical.epsilon fun β : ℝ ↦ 0 < β ∧ zInvariant c m τ f - sigmaFun c m τ f β = 0

/-- Unfolding formula for `betaSharp`. -/
theorem betaSharp_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) :
    betaSharp c m τ f =
      Classical.epsilon fun β : ℝ ↦ 0 < β ∧ zInvariant c m τ f - sigmaFun c m τ f β = 0 := by
  rfl

/-- Strict positivity `0 < betaSharp c m τ f`. -/
theorem betaSharp_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    0 < betaSharp c m τ f :=
  (Classical.epsilon_spec (existsUnique_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).exists).1

/-- Root property `Z - Σ(β#) = 0`. -/
theorem zInvariant_sub_sigmaFun_betaSharp {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    zInvariant c m τ f - sigmaFun c m τ f (betaSharp c m τ f) = 0 :=
  (Classical.epsilon_spec (existsUnique_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).exists).2

/-- Uniqueness characterization of `betaSharp`: on `(0, ∞)`, `Z - Σ(β) = 0 ↔ β = β#`. -/
theorem zInvariant_sub_sigmaFun_eq_zero_iff {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    {β : ℝ} (hβ : 0 < β) :
    zInvariant c m τ f - sigmaFun c m τ f β = 0 ↔ β = betaSharp c m τ f :=
  ⟨fun h0 ↦ (existsUnique_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).unique ⟨hβ, h0⟩
    ⟨betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne,
      zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne⟩,
    fun h ↦ h ▸ zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne⟩

/-- Sign characterization on `(0, ∞)`: `0 < Z - Σ(β) ↔ β# < β`. -/
theorem zInvariant_sub_sigmaFun_pos_iff {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    {β : ℝ} (hβ : 0 < β) :
    0 < zInvariant c m τ f - sigmaFun c m τ f β ↔ betaSharp c m τ f < β := by
  have h := (strictMonoOn_zInvariant_sub_sigmaFun hc hm hτ hf_nonneg hf_int hf_ne).lt_iff_lt
    (betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne) hβ
  rwa [zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne] at h

/-! ### Private small-`β` and large-`β` nonvanishing of `xiFun` -/

private lemma multiset_eq_of_sum_and_sum_mul_log_eq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d)
    (hlog : a * Real.log a + b * Real.log b = c * Real.log c + d * Real.log d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let S : ℝ := a + b; have hS : 0 < S := add_pos ha hb
  let φ : ℝ → ℝ := fun x ↦ x * Real.log x + (S - x) * Real.log (S - x)
  have hanti : StrictAntiOn φ (Ioc 0 (S / 2)) := by
    have hcont : ContinuousOn φ (Ioc 0 (S / 2)) :=
      ((continuousOn_id : ContinuousOn id (Ioc 0 (S / 2))).mul
        (ContinuousOn.log continuousOn_id fun x hx ↦ hx.1.ne')).add
        ((continuousOn_const.sub continuousOn_id).mul
          (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx ↦
            by linarith [hx.2, hS]))
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (S / 2)) hcont fun x hx ↦ ?_
    rw [interior_Ioc] at hx; have hSx : 0 < S - x := by linarith [hx.2, hS]
    have hsub : HasDerivAt (fun t ↦ S - t) (-1) x := by
      simpa using (hasDerivAt_const x S).fun_sub (hasDerivAt_id x)
    have hder : HasDerivAt φ (Real.log x - Real.log (S - x)) x := by
      refine (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.1.ne')).add
        (hsub.mul ((Real.hasDerivAt_log hSx.ne').comp x hsub))).congr_deriv ?_
      dsimp only [Function.comp_apply, id_eq]; field_simp [hx.1.ne', hSx.ne']; ring
    rw [hder.deriv]; exact sub_neg.mpr (Real.log_lt_log hx.1 (by linarith [hx.2]))
  let u : ℝ := min a b; let v : ℝ := min c d
  have hu_mem : u ∈ Ioc 0 (S / 2) :=
    ⟨lt_min ha hb, by dsimp [u, S]; linarith [min_le_left a b, min_le_right a b]⟩
  have hv_mem : v ∈ Ioc 0 (S / 2) :=
    ⟨lt_min hc hd, by dsimp [v, S]; linarith [min_le_left c d, min_le_right c d]⟩
  have hφu : φ u = a * Real.log a + b * Real.log b := by
    dsimp [φ, u, S]; rcases le_total a b with h | h <;> simp [h, add_comm]
  have hφv : φ v = c * Real.log c + d * Real.log d := by
    dsimp [φ, v, S]; rw [hsum]; rcases le_total c d with h | h <;> simp [h, add_comm]
  have huv : u = v := hanti.injOn hu_mem hv_mem (by linarith [hφu, hφv, hlog])
  rcases min_cases a b with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases min_cases c d with ⟨_, _⟩ | ⟨_, _⟩ <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩

private lemma multiset_eq_of_sum_and_sum_inv_eq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hsum : a + b = c + d)
    (hinv : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : (a + b) / (a * b) = (c + d) / (c * d) := by
    calc (a + b) / (a * b) = a⁻¹ + b⁻¹ := by field_simp [ha.ne', hb.ne']; ring
      _ = c⁻¹ + d⁻¹ := hinv
      _ = (c + d) / (c * d) := by field_simp [hc.ne', hd.ne']; ring
  have hmul : a * b = c * d := by
    rw [← hsum] at h1
    exact inv_injective (by simpa [div_eq_mul_inv] using mul_left_cancel₀ (add_pos ha hb).ne' h1)
  rcases mul_eq_zero.mp (by linear_combination a * hsum - hmul : (a - c) * (a - d) = 0) with
    hac | had
  · exact Or.inl ⟨sub_eq_zero.mp hac, by linarith⟩
  · exact Or.inr ⟨sub_eq_zero.mp had, by linarith⟩

private lemma xiFun_eq_zero_of_masses_eq {c : ℝ} {m : Fin 4 → ℝ} (β : ℝ)
    (h : (m 0 = m 2 ∧ m 1 = m 3) ∨ (m 0 = m 3 ∧ m 1 = m 2)) : xiFun c m β = 0 := by
  rw [xiFun_def]; (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [h1, h2] <;> ring

private lemma tendsto_besselI_one_div_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.besselI 1 x / x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero 1
  rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two, inv_one] at h
  refine (h.div_const 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.rpow_neg (half_pos hx).le, Real.rpow_one, inv_div]; ring

private lemma tendsto_besselI_zero_sub_one_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ (Real.besselI 0 x - 1) / x) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (Real.besselI 0) 0 0 := by
    simpa [Real.besselI_zero] using Real.hasDerivAt_besselI_int 0 0
  have ht := hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi 0) ↦ ne_of_gt hx)
  simpa [Real.besselI_zero, div_eq_inv_mul] using ht

private lemma hasDerivAt_besselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK 0) (-Real.besselK 1 x) x := by
  refine (Real.hasDerivAt_besselK 0 hx).congr_deriv ?_
  rw [zero_sub, zero_add, Real.besselK_neg_left 1 x]; ring

private lemma tendsto_besselK_zero_div_mul_one_add_log_nhdsGT_zero :
    ∃ L₀ : ℝ, Tendsto (fun x : ℝ ↦ Real.besselK 0 x / (x * Real.besselK 1 x) + Real.log x)
      (𝓝[>] 0) (𝓝 L₀) := by
  have hk1 : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h := Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos; norm_num at h; exact h
  have hk0 : Tendsto (fun x : ℝ ↦ Real.besselI 1 x * Real.besselK 0 x) (𝓝[>] 0) (𝓝 0) := by
    have hraw := tendsto_besselI_one_div_self_nhdsGT_zero.mul
      (hk1.mul tendsto_besselK_zero_div_one_nhdsGT_zero)
    rw [mul_zero, mul_zero] at hraw; refine hraw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    field_simp [hx.ne', (Real.besselK_pos 1 hx).ne']
  let h : ℝ → ℝ := fun t ↦ if 0 < t then
    (Real.besselI 0 t - 1) / t * (t * Real.besselK 1 t) + Real.besselI 1 t * Real.besselK 0 t
    else 0
  have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hraw := (tendsto_besselI_zero_sub_one_div_nhdsGT_zero.mul hk1).add hk0
    rw [zero_mul, zero_add] at hraw; refine hraw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [h, ht]
  have hh_cont : ContinuousOn h (Icc 0 1) := by
    intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hici : Tendsto h (𝓝[Ici 0] 0) (𝓝 0) := by
        rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 by ext x; simp [le_iff_lt_or_eq, eq_comm, or_comm],
          nhdsWithin_union, nhdsWithin_singleton]
        exact (by simpa [h] using tendsto_pure_nhds h 0 : Tendsto h (pure 0) (𝓝 0)).sup hh_lim
      rw [ContinuousWithinAt, show h 0 = 0 by simp [h]]
      exact hici.mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)
    · have hev : (fun s : ℝ ↦ (Real.besselI 0 s - 1) / s * (s * Real.besselK 1 s) +
          Real.besselI 1 s * Real.besselK 0 s) =ᶠ[𝓝 t] h := by
        filter_upwards [eventually_gt_nhds ht_pos] with s hs; simp [h, hs]
      refine (ContinuousAt.congr ?_ hev).continuousWithinAt
      have hi0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
      have hi1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
      exact (((hi0.continuousAt.sub continuousAt_const).div continuousAt_id ht_pos.ne').mul
        (continuousAt_id.mul ((Real.contDiffOn_besselK_Ioi 1).continuousOn.continuousAt
          (Ioi_mem_nhds ht_pos)))).add (hi1.continuousAt.mul
        ((Real.contDiffOn_besselK_Ioi 0).continuousOn.continuousAt (Ioi_mem_nhds ht_pos)))
  have hh_int01 : IntervalIntegrable h volume 0 1 :=
    (hh_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hh_eq : ∀ {t : ℝ}, 0 < t → h t = -Real.besselK 1 t + t⁻¹ := fun {t} ht ↦ by
    simp only [h, ht, ↓reduceIte]
    have hw := Real.besselI_mul_besselK_add_one_add 0 ht; rw [zero_add, one_div] at hw
    rw [show (Real.besselI 0 t - 1) / t * (t * Real.besselK 1 t) =
      (Real.besselI 0 t - 1) * Real.besselK 1 t from by field_simp [ht.ne']]
    linear_combination hw
  have hadd_log : Tendsto (fun x : ℝ ↦ Real.besselK 0 x + Real.log x) (𝓝[>] 0)
      (𝓝 (Real.besselK 0 1 - ∫ t in (0 : ℝ)..1, h t)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hh_cont.abs
    have ht0 : Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, h t) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa only [mul_zero] using
          ((tendsto_id (α := ℝ)).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).const_mul M))
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      simpa [abs_of_pos hx.1] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := x) (f := h) (C := M) fun t ht ↦ by
          rw [uIoc_of_le hx.1.le] at ht; exact hM ⟨t, ⟨ht.1.le, ht.2.trans hx.2.le⟩, rfl⟩
    have ht1 := tendsto_const_nhds (x := Real.besselK 0 1 - ∫ t in (0 : ℝ)..1, h t) |>.add ht0
    rw [add_zero] at ht1; refine ht1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hderiv : ∀ t ∈ uIcc x 1,
        HasDerivAt (fun s ↦ Real.besselK 0 s + Real.log s) (h t) t := fun t ht ↦ by
      rw [uIcc_of_le hx.2.le] at ht; have ht_pos : 0 < t := hx.1.trans_le ht.1
      rw [hh_eq ht_pos]
      exact (hasDerivAt_besselK_zero ht_pos).add (Real.hasDerivAt_log ht_pos.ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hh_int01.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.2.le]; exact Icc_subset_Icc hx.1.le le_rfl))
    rw [Real.log_one, add_zero] at hftc
    have hsplit : ∫ t in x..1, h t = (∫ t in (0 : ℝ)..1, h t) - ∫ t in (0 : ℝ)..x, h t :=
      (intervalIntegral.integral_interval_sub_left hh_int01 (hh_int01.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1.le]
        exact Icc_subset_Icc le_rfl hx.2.le))).symm
    linarith
  have hmul_log : Tendsto (fun x : ℝ ↦ (x * Real.besselK 1 x - 1) * Real.log x) (𝓝[>] 0)
      (𝓝 0) := by
    have hxlog : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hraw := hh_lim.neg.mul hxlog; rw [neg_zero, zero_mul] at hraw
    refine hraw.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [show x * Real.besselK 1 x - 1 = -h x * x by rw [hh_eq hx]; field_simp [hx.ne']; ring]
    ring
  refine ⟨Real.besselK 0 1 - ∫ t in (0 : ℝ)..1, h t, ?_⟩
  have hraw := (hadd_log.add hmul_log).div hk1 one_ne_zero; rw [add_zero, div_one] at hraw
  refine hraw.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Pi.div_apply]; field_simp [hx.ne', (Real.besselK_pos 1 hx).ne']; ring

private lemma eventually_xiFun_ne_zero_nhdsGT_zero {c β₀ : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hξ : xiFun c m β₀ ≠ 0) :
    ∀ᶠ β in 𝓝[>] 0, xiFun c m β ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := tendsto_besselK_zero_div_mul_one_add_log_nhdsGT_zero
  let qK : ℝ → ℝ := fun x ↦ Real.besselK 0 x / (x * Real.besselK 1 x) + Real.log x
  have hqK_i : ∀ i : Fin 4, Tendsto (fun β : ℝ ↦ qK (m i * c ^ 2 * β)) (𝓝[>] 0) (𝓝 L₀) :=
    fun i ↦ hL₀.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa only [mul_zero, id_eq] using ((tendsto_id (α := ℝ)).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)))).const_mul (m i * c ^ 2))
      (eventually_nhdsWithin_of_forall fun _ (hβ : _ ∈ Ioi 0) ↦
        mul_pos (mul_pos (hm i) (sq_pos_of_pos hc)) hβ))
  let A : ℝ := m 0 ^ 2 + m 1 ^ 2 - m 2 ^ 2 - m 3 ^ 2
  let R : ℝ → ℝ := fun β ↦ m 0 ^ 2 * (qK (m 0 * c ^ 2 * β) - Real.log (m 0 * c ^ 2)) +
      m 1 ^ 2 * (qK (m 1 * c ^ 2 * β) - Real.log (m 1 * c ^ 2)) -
      m 2 ^ 2 * (qK (m 2 * c ^ 2 * β) - Real.log (m 2 * c ^ 2)) -
      m 3 ^ 2 * (qK (m 3 * c ^ 2 * β) - Real.log (m 3 * c ^ 2))
  let Rlim : ℝ := m 0 ^ 2 * (L₀ - Real.log (m 0 * c ^ 2)) +
    m 1 ^ 2 * (L₀ - Real.log (m 1 * c ^ 2)) - m 2 ^ 2 * (L₀ - Real.log (m 2 * c ^ 2)) -
    m 3 ^ 2 * (L₀ - Real.log (m 3 * c ^ 2))
  have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 Rlim) :=
    ((((hqK_i 0).sub tendsto_const_nhds).const_mul (m 0 ^ 2)).add
      (((hqK_i 1).sub tendsto_const_nhds).const_mul (m 1 ^ 2))).sub
      (((hqK_i 2).sub tendsto_const_nhds).const_mul (m 2 ^ 2)) |>.sub
      (((hqK_i 3).sub tendsto_const_nhds).const_mul (m 3 ^ 2))
  have hxi_id : ∀ {β : ℝ}, 0 < β → xiFun c m β = c ^ 3 * β * (A * (-Real.log β) + R β) :=
    fun {β} hβ ↦ by
      rw [xiFun_eq_besselK hc hm hβ]
      have hterm : ∀ i : Fin 4,
          m i * c * (Real.besselK 0 (m i * c ^ 2 * β) / Real.besselK 1 (m i * c ^ 2 * β)) =
            c ^ 3 * β * (m i ^ 2 * (-Real.log β + (qK (m i * c ^ 2 * β) -
              Real.log (m i * c ^ 2)))) := fun i ↦ by
        have hmi : 0 < m i := hm i; have hx : 0 < m i * c ^ 2 * β := by positivity
        dsimp only [qK]; rw [Real.log_mul (by positivity) hβ.ne']
        field_simp [hc.ne', hmi.ne', hβ.ne', (Real.besselK_pos 1 hx).ne']; ring
      rw [hterm 0, hterm 1, hterm 2, hterm 3]; dsimp only [A, R]; ring
  by_cases hA : A ≠ 0
  · have hq_lim : Tendsto (fun β : ℝ ↦ A + R β * (-Real.log β)⁻¹) (𝓝[>] 0) (𝓝 A) := by
      simpa using tendsto_const_nhds.add (hR_lim.mul (tendsto_inv_atTop_zero.comp
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)))
    have hlt1 : ∀ᶠ β : ℝ in 𝓝[>] 0, β < 1 := (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).eventually (eventually_lt_nhds (one_pos : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, hq_lim.eventually (isOpen_ne.mem_nhds hA), hlt1]
      with β (hβ : 0 < β) hq hβ1
    have hlog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ hβ1)
    rw [hxi_id hβ, show A * (-Real.log β) + R β = (-Real.log β) * (A + R β * (-Real.log β)⁻¹) by
      field_simp [neg_ne_zero.mp hlog_pos.ne']; ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc.ne') hβ.ne') (mul_ne_zero hlog_pos.ne' hq)
  · push Not at hA
    have hRlim_ne : Rlim ≠ 0 := by
      intro hR0
      have hlog_eq : m 0 ^ 2 * Real.log (m 0 ^ 2) + m 1 ^ 2 * Real.log (m 1 ^ 2) =
          m 2 ^ 2 * Real.log (m 2 ^ 2) + m 3 ^ 2 * Real.log (m 3 ^ 2) := by
        have hlog_split : ∀ i : Fin 4,
            Real.log (m i * c ^ 2) = (1 / 2 : ℝ) * Real.log (m i ^ 2) + Real.log (c ^ 2) :=
          fun i ↦ by
            rw [Real.log_mul (hm i).ne' (sq_pos_of_pos hc).ne', Real.log_pow]; norm_num; ring
        have hrel : Rlim = A * (L₀ - Real.log (c ^ 2)) - (1 / 2 : ℝ) *
            (m 0 ^ 2 * Real.log (m 0 ^ 2) + m 1 ^ 2 * Real.log (m 1 ^ 2) -
              m 2 ^ 2 * Real.log (m 2 ^ 2) - m 3 ^ 2 * Real.log (m 3 ^ 2)) := by
          dsimp only [Rlim, A]; rw [hlog_split 0, hlog_split 1, hlog_split 2, hlog_split 3]; ring
        rw [hrel, hA, zero_mul, zero_sub] at hR0; linarith
      rcases multiset_eq_of_sum_and_sum_mul_log_eq (sq_pos_of_pos (hm 0)) (sq_pos_of_pos (hm 1))
          (sq_pos_of_pos (hm 2)) (sq_pos_of_pos (hm 3)) (by linarith [hA]) hlog_eq with
        ⟨h02, h13⟩ | ⟨h03, h12⟩
      · exact hξ (xiFun_eq_zero_of_masses_eq β₀ (Or.inl
          ⟨(sq_eq_sq₀ (hm 0).le (hm 2).le).mp h02, (sq_eq_sq₀ (hm 1).le (hm 3).le).mp h13⟩))
      · exact hξ (xiFun_eq_zero_of_masses_eq β₀ (Or.inr
          ⟨(sq_eq_sq₀ (hm 0).le (hm 3).le).mp h03, (sq_eq_sq₀ (hm 1).le (hm 2).le).mp h12⟩))
    filter_upwards [self_mem_nhdsWithin, hR_lim.eventually (isOpen_ne.mem_nhds hRlim_ne)]
      with β (hβ : 0 < β) hR
    rw [hxi_id hβ, hA, zero_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc.ne') hβ.ne') hR

private lemma hasDerivAt_besselK_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK 1) (-Real.besselK 0 x - (1 / x) * Real.besselK 1 x) x := by
  refine (Real.hasDerivAt_besselK 1 hx).congr_deriv ?_
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hx
  norm_num at hrec ⊢; rw [div_eq_mul_inv] at hrec; linarith

private lemma tendsto_sq_mul_besselK_ratio_sub_atTop :
    Tendsto (fun x : ℝ ↦ x ^ 2 * (Real.besselK 0 x / Real.besselK 1 x - 1 + 1 / (2 * x)))
      atTop (𝓝 (3 / 8)) := by
  let u : ℝ → ℝ := fun x ↦ Real.besselK 0 x / Real.besselK 1 x
  let z : ℝ → ℝ := fun x ↦ u x - 1 + 1 / (2 * x)
  let g : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) + (x * (u x - 1)) ^ 2 + x * (u x - 1)
  have hu_lim : Tendsto u atTop (𝓝 1) := tendsto_besselK_zero_div_one_atTop
  have hxu_lim : Tendsto (fun x : ℝ ↦ x * (u x - 1)) atTop (𝓝 (-1 / 2)) := by
    have ht := hu_lim.neg.mul (Real.tendsto_mul_neg_deriv_div_besselK_sub_one 0)
    rw [show (-1 : ℝ) * (1 / 2) = -1 / 2 by ring] at ht; refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [(hasDerivAt_besselK_zero hx).deriv]; dsimp only [u]
    field_simp [(Real.besselK_pos 0 hx).ne', (Real.besselK_pos 1 hx).ne']; ring
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    have hz := (hu_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
      (tendsto_inv_atTop_zero.const_mul (2 : ℝ)⁻¹)
    rw [mul_zero, sub_self, zero_add] at hz; refine hz.congr fun x ↦ ?_; dsimp only [z]; ring
  have hg_lim : Tendsto g atTop (𝓝 (-3 / 4)) := by
    have h := ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).add (hxu_lim.pow 2)).add hxu_lim
    rwa [show -(1 / 2 : ℝ) + (-1 / 2) ^ 2 + -1 / 2 = -3 / 4 by ring] at h
  have hu_cont : ContinuousOn u (Ioi 0) := (Real.contDiffOn_besselK_Ioi 0).continuousOn.div
    (Real.contDiffOn_besselK_Ioi 1).continuousOn fun t ht ↦ (Real.besselK_pos 1 ht).ne'
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_const.add ((continuousOn_id.mul (hu_cont.sub continuousOn_const)).pow 2)).add
      (continuousOn_id.mul (hu_cont.sub continuousOn_const))
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp (hg_lim.eventually (Metric.ball_mem_nhds _ one_pos))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hg_cont.abs.mono fun x (hx : x ∈ Icc 1 (max R0 1)) ↦ mem_Ioi.mpr (zero_lt_one.trans_le hx.1))
  let C : ℝ := max M 2 + 1
  have hC : ∀ x : ℝ, 1 ≤ x → |g x| ≤ C := fun x hx ↦ by
    by_cases hxR : x ≤ max R0 1
    · exact (hM ⟨x, ⟨hx, hxR⟩, rfl⟩).trans
        ((le_max_left M 2).trans (le_add_of_nonneg_right zero_le_one))
    · have hball := Real.dist_eq (g x) (-3 / 4) ▸
        hR0 x ((le_max_left R0 1).trans (le_of_not_ge hxR))
      rw [abs_sub_lt_iff] at hball
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        ((le_max_right M 2).trans (le_add_of_nonneg_right zero_le_one))
  have hderiv_ez : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun s ↦ Real.exp (-2 * s) * z s) (Real.exp (-2 * t) * g t / t ^ 2) t :=
    fun {t} ht ↦ by
      have hk1_ne : Real.besselK 1 t ≠ 0 := (Real.besselK_pos 1 ht).ne'
      have hderiv_u : HasDerivAt u (u t ^ 2 - 1 + u t / t) t := by
        refine ((hasDerivAt_besselK_zero ht).div
          (hasDerivAt_besselK_one ht) hk1_ne).congr_deriv ?_
        dsimp only [u]; field_simp [ht.ne', hk1_ne]; ring
      have hz : HasDerivAt z (u t ^ 2 - 1 + u t / t - 1 / (2 * t ^ 2)) t := by
        have hinv : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * s⁻¹) (-1 / (2 * t ^ 2)) t :=
          ((hasDerivAt_inv ht.ne').const_mul (2 : ℝ)⁻¹).congr_deriv (by ring)
        exact (((hderiv_u.sub_const 1).add hinv).congr_of_eventuallyEq (Eventually.of_forall
          fun s ↦ by dsimp only [z, Pi.add_apply]; ring)).congr_deriv (by ring)
      have he : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
        ((hasDerivAt_id' t).const_mul (-2)).exp.congr_deriv (by ring)
      refine (he.mul hz).congr_deriv ?_; dsimp only [z, g]; field_simp [ht.ne']; ring
  have hshift : ∀ {x : ℝ}, 1 ≤ x →
      x ^ 2 * z x = -∫ s in Ioi (0 : ℝ), Real.exp (-2 * s) * (x / (x + s)) ^ 2 * g (x + s) :=
    fun {x} hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hint_on : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) * g t / t ^ 2) (Ioi x) := by
        have hae : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-2 * t) * g t / t ^ 2)
            (volume.restrict (Ioi x)) :=
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (hg_cont.mono (Ioi_subset_Ioi (zero_le_one.trans hx)))).div
            (continuousOn_id.pow 2) fun t ht ↦
              pow_ne_zero 2 (zero_lt_one.trans_le (hx.trans ht.le)).ne').aestronglyMeasurable
            measurableSet_Ioi
        refine ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) x).const_mul C).mono'
          hae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (zero_lt_one.trans_le (one_le_pow₀ (hx.trans ht.le)))]
        calc Real.exp (-2 * t) * |g t| / t ^ 2 ≤ Real.exp (-2 * t) * C / 1 := by
              gcongr; exacts [hC t (hx.trans ht.le), one_le_pow₀ (hx.trans ht.le)]
          _ = C * Real.exp (-2 * t) := by ring
      have htop : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t) * z t) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).mul hz_lim
      have h1 : Real.exp (-2 * x) * z x = -∫ t in Ioi x, Real.exp (-2 * t) * g t / t ^ 2 := by
        have hi := integral_Ioi_of_hasDerivAt_of_tendsto'
          (fun t ht ↦ hderiv_ez (zero_lt_one.trans_le (hx.trans ht))) hint_on htop
        rw [zero_sub] at hi; linarith only [hi]
      have hshift_int : (∫ t in Ioi x, Real.exp (-2 * t) * g t / t ^ 2) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-2 * (x + s)) * g (x + s) / (x + s) ^ 2 := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_left_eq_self _ x]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ by
          simp [Set.indicator_apply, lt_add_iff_pos_right])
      rw [hshift_int] at h1
      have hexp : ∀ s : ℝ, Real.exp (2 * x) * Real.exp (-2 * (x + s)) = Real.exp (-2 * s) :=
        fun s ↦ by rw [← Real.exp_add]; congr 1; ring
      have h0 : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by rw [← Real.exp_add]; simp
      have heq : x ^ 2 * z x = -(x ^ 2 * Real.exp (2 * x) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-2 * (x + s)) * g (x + s) / (x + s) ^ 2) := by
        calc x ^ 2 * z x = x ^ 2 * (Real.exp (2 * x) * Real.exp (-2 * x)) * z x := by
              rw [h0, mul_one]
          _ = x ^ 2 * Real.exp (2 * x) * (Real.exp (-2 * x) * z x) := by ring
          _ = _ := by rw [h1]; ring
      rw [heq, ← integral_const_mul]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [← hexp s]; field_simp [(add_pos hx0 hs).ne']
  have hdct : Tendsto (fun x : ℝ ↦
      ∫ s in Ioi (0 : ℝ), Real.exp (-2 * s) * (x / (x + s)) ^ 2 * g (x + s))
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-2 * s) * 1 * (-3 / 4))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ C * Real.exp (-2 * s))
      ?_ ?_ ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul C) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((continuousOn_const.div (continuousOn_const.add continuousOn_id) fun s (hs : 0 < s) ↦
          (add_pos hx0 hs).ne').pow 2)).mul
        (hg_cont.comp (continuousOn_const.add continuousOn_id)
          fun s (hs : s ∈ Ioi 0) ↦ mem_Ioi.mpr (add_pos hx0 hs))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx : 1 ≤ x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hxs1 : 1 ≤ x + s := by linarith only [hx, hs]
      have hsq : (x / (x + s)) ^ 2 ≤ 1 := by
        have hrat := (div_le_one (zero_lt_one.trans_le hxs1)).mpr (le_add_of_nonneg_right hs.le)
        nlinarith only [div_nonneg (zero_le_one.trans hx) (zero_le_one.trans hxs1), hrat]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg _), mul_comm C]
      exact mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le hsq)
        (hC (x + s) hxs1) (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hrat : Tendsto (fun x : ℝ ↦ (x / (x + s)) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun x : ℝ ↦ (1 + s * x⁻¹)⁻¹) atTop (𝓝 (1 + s * 0)⁻¹) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).inv₀
            (by norm_num)
        rw [mul_zero, add_zero, inv_one] at h1
        have h2 := h1.pow 2; rw [one_pow] at h2; refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 (-s))] with x hx
        congr 1; field_simp [(lt_of_le_of_lt (le_max_left _ _) hx).ne',
          (by linarith only [le_max_right (0 : ℝ) (-s), hx] : x + s ≠ 0)]
      exact (tendsto_const_nhds.mul hrat).mul
        (hg_lim.comp (tendsto_id.atTop_add tendsto_const_nhds))
  have heval : (∫ s in Ioi (0 : ℝ), Real.exp (-2 * s) * 1 * (-3 / 4)) = -3 / 8 := by
    rw [show (fun s : ℝ ↦ Real.exp (-2 * s) * 1 * (-3 / 4)) =
      fun s : ℝ ↦ (-3 / 4 : ℝ) * Real.exp (-2 * s) by ext s; ring,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
  rw [heval] at hdct; have hneg := hdct.neg; norm_num at hneg; refine hneg.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; simpa [z, u] using (hshift hx).symm

private lemma eventually_xiFun_ne_zero_atTop_of_massDefect_zero {c β₀ : ℝ} {m : Fin 4 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hΔ : massDefect m = 0) (hξ : xiFun c m β₀ ≠ 0) :
    ∀ᶠ β in atTop, xiFun c m β ≠ 0 := by
  let z : ℝ → ℝ := fun x ↦ Real.besselK 0 x / Real.besselK 1 x - 1 + 1 / (2 * x)
  have hz_i : ∀ i : Fin 4,
      Tendsto (fun β : ℝ ↦ β ^ 2 * (m i * c * z (m i * c ^ 2 * β))) atTop
        (𝓝 (3 / (8 * c ^ 3) * (m i)⁻¹)) := fun i ↦ by
    have hmi : 0 < m i := hm i
    have ht := (tendsto_sq_mul_besselK_ratio_sub_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < m i * c ^ 2))).const_mul
      ((3 / (8 * c ^ 3) * (m i)⁻¹) / (3 / 8))
    rw [show (3 / (8 * c ^ 3) * (m i)⁻¹) / (3 / 8) * (3 / 8) =
      3 / (8 * c ^ 3) * (m i)⁻¹ by ring] at ht
    refine ht.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    dsimp only [z, Function.comp_apply, id_eq]; field_simp [hc.ne', hmi.ne', hβ.ne']
  let L : ℝ := 3 / (8 * c ^ 3) * ((m 0)⁻¹ + (m 1)⁻¹ - (m 2)⁻¹ - (m 3)⁻¹)
  have hL_ne : L ≠ 0 := by
    intro hL0
    have hinv_eq : (m 0)⁻¹ + (m 1)⁻¹ = (m 2)⁻¹ + (m 3)⁻¹ := by
      linarith [(mul_eq_zero.mp hL0).resolve_left (by positivity : 3 / (8 * c ^ 3) ≠ 0)]
    have hsum_eq : m 0 + m 1 = m 2 + m 3 := by rw [massDefect_def] at hΔ; linarith
    exact hξ (xiFun_eq_zero_of_masses_eq β₀
      (multiset_eq_of_sum_and_sum_inv_eq (hm 0) (hm 1) (hm 2) (hm 3) hsum_eq hinv_eq))
  have hlim_sum : Tendsto (fun β : ℝ ↦ β ^ 2 * xiFun c m β) atTop (𝓝 L) := by
    have hcomb := (((hz_i 0).add (hz_i 1)).sub (hz_i 2)).sub (hz_i 3)
    rw [show 3 / (8 * c ^ 3) * (m 0)⁻¹ + 3 / (8 * c ^ 3) * (m 1)⁻¹ -
      3 / (8 * c ^ 3) * (m 2)⁻¹ - 3 / (8 * c ^ 3) * (m 3)⁻¹ = L by dsimp [L]; ring] at hcomb
    refine hcomb.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [xiFun_eq_besselK hc hm hβ]
    have hterm : ∀ i : Fin 4,
        m i * c * (Real.besselK 0 (m i * c ^ 2 * β) / Real.besselK 1 (m i * c ^ 2 * β)) =
          m i * c - 1 / (2 * c * β) + m i * c * z (m i * c ^ 2 * β) := fun i ↦ by
      dsimp only [z]; field_simp [hc.ne', (hm i).ne', hβ.ne']; ring
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
    have hsum_m : m 0 * c + m 1 * c - m 2 * c - m 3 * c = 0 := by
      rw [massDefect_def] at hΔ; linear_combination c * hΔ
    linear_combination -β ^ 2 * hsum_m
  filter_upwards [hlim_sum.eventually (isOpen_ne.mem_nhds hL_ne)] with β hprod
  exact right_ne_zero_of_mul hprod

/-! ### Proposition 3.2 part (i): derivative of `(Z - Σ) / ξ` and structure of `D_β` -/

/-- Numerator factor `K(β̃)` of the derivative of `(Z - Σ(β̃)) / ξ(β̃)`:
`-(M₀/M̃₀)'(ν₀∫f₀/p₀⁰ + (Z-Σ)/ξ) - (M₁/M̃₁)'(ν₁∫f₁/p₁⁰ + (Z-Σ)/ξ)`
`- (M₂/M̃₂)'(ν₂∫f₂/p₂⁰ - (Z-Σ)/ξ) - (M₃/M̃₃)'(ν₃∫f₃/p₃⁰ - (Z-Σ)/ξ)`. -/
def kAuxFun (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) : ℝ :=
  -deriv (mRatio c (m 0)) β *
      (nu c m τ 0 * (∫ p : Mom3, f 0 p / energy c (m 0) p) +
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) -
    deriv (mRatio c (m 1)) β *
      (nu c m τ 1 * (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) -
    deriv (mRatio c (m 2)) β *
      (nu c m τ 2 * (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) -
    deriv (mRatio c (m 3)) β *
      (nu c m τ 3 * (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)

/-- Unfolding formula for `kAuxFun`. -/
theorem kAuxFun_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    kAuxFun c m τ f β =
      -deriv (mRatio c (m 0)) β *
          (nu c m τ 0 * (∫ p : Mom3, f 0 p / energy c (m 0) p) +
            (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) -
        deriv (mRatio c (m 1)) β *
          (nu c m τ 1 * (∫ p : Mom3, f 1 p / energy c (m 1) p) +
            (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) -
        deriv (mRatio c (m 2)) β *
          (nu c m τ 2 * (∫ p : Mom3, f 2 p / energy c (m 2) p) -
            (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) -
        deriv (mRatio c (m 3)) β *
          (nu c m τ 3 * (∫ p : Mom3, f 3 p / energy c (m 3) p) -
            (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) := by
  rfl

/-- Strict positivity of `kAuxFun c m τ f β` on `feasibleBetaDomain c m τ f`. -/
theorem kAuxFun_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {β : ℝ} (hβ : β ∈ feasibleBetaDomain c m τ f) :
    0 < kAuxFun c m τ f β := by
  rcases (mem_feasibleBetaDomain c m τ f β).mp hβ with ⟨hβ_pos, _, hlow, hhigh⟩
  have hd := fun i ↦ neg_pos.mpr (deriv_mRatio_neg hc (hm i) hβ_pos)
  let r : Fin 4 → ℝ := fun i ↦ nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p
  let q : ℝ := (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β
  have h0 : 0 < r 0 + q := by linarith [(le_max_left _ _).trans_lt hlow]
  have h1 : 0 < r 1 + q := by linarith [(le_max_right _ _).trans_lt hlow]
  rw [kAuxFun_def]
  linarith [mul_pos (hd 0) h0, mul_pos (hd 1) h1,
    mul_pos (hd 2) (sub_pos.mpr (hhigh.trans_le (min_le_left _ _))),
    mul_pos (hd 3) (sub_pos.mpr (hhigh.trans_le (min_le_right _ _)))]

/-- Quotient derivative identity
`d/dβ ((Z - Σ(β)) / ξ(β)) = K(β) / ξ(β)` for `0 < β` with `ξ(β) ≠ 0`. -/
theorem hasDerivAt_zSubSigma_div_xiFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {β : ℝ} (hβ : 0 < β) (hξ : xiFun c m β ≠ 0) :
    HasDerivAt (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x)
      (kAuxFun c m τ f β / xiFun c m β) β := by
  have hnum := (hasDerivAt_sigmaFun (τ := τ) (f := f) hc hm hβ).const_sub (zInvariant c m τ f)
  have hmr : ∀ i : Fin 4, HasDerivAt (mRatio c (m i)) (deriv (mRatio c (m i)) β) β := fun i ↦
    ((differentiableOn_mRatio hc (hm i)).differentiableAt (Ioi_mem_nhds hβ)).hasDerivAt
  have hden : HasDerivAt (xiFun c m) (deriv (mRatio c (m 0)) β + deriv (mRatio c (m 1)) β -
      deriv (mRatio c (m 2)) β - deriv (mRatio c (m 3)) β) β := by
    rw [show xiFun c m = fun x ↦
      mRatio c (m 0) x + mRatio c (m 1) x - mRatio c (m 2) x - mRatio c (m 3) x from
      funext (xiFun_def c m)]
    exact (((hmr 0).add (hmr 1)).sub (hmr 2)).sub (hmr 3)
  refine (hnum.div hden hξ).congr_deriv ?_
  rw [kAuxFun_def, Fin.sum_univ_four]; field_simp [hξ]; ring

/-- `betaSharp` belongs to `feasibleBetaDomain` whenever `xiFun c m (betaSharp c m τ f) ≠ 0`. -/
theorem betaSharp_mem_feasibleBetaDomain {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    betaSharp c m τ f ∈ feasibleBetaDomain c m τ f := by
  have hr : ∀ i : Fin 4, 0 < nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p) := fun i ↦
    mul_pos (nu_pos hc hm hτ i) (reducedDensity_pos hc (hm i) (hf_nonneg i) (hf_int i) (hf_ne i))
  have h0 := zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne
  refine (mem_feasibleBetaDomain c m τ f _).mpr ⟨betaSharp_pos hc hm hτ hf_nonneg hf_int hf_ne,
    hξ, ?_, ?_⟩ <;> simp only [h0, zero_div]
  exacts [max_lt (neg_lt_zero.mpr (hr 0)) (neg_lt_zero.mpr (hr 1)), lt_min (hr 2) (hr 3)]

/-- Small-`β` divergence `|(Z - Σ(β)) / ξ(β)| → +∞` as `β → 0⁺`. -/
theorem tendsto_abs_zSubSigma_div_xiFun_nhdsGT_zero {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    Tendsto (fun β ↦ |((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)|)
      (𝓝[>] 0) atTop := by
  have hnum := tendsto_abs_atBot_atTop.comp
    (tendsto_zInvariant_sub_sigmaFun_nhdsGT_zero hc hm hτ hf_nonneg hf_int hf_ne)
  have hden : Tendsto (fun β ↦ |xiFun c m β|) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_xiFun_nhdsGT_zero hc hm).abs)
      (by filter_upwards [eventually_xiFun_ne_zero_nhdsGT_zero hc hm hξ] with β hβ;
          exact abs_pos.mpr hβ)
  refine (hnum.atTop_mul_atTop₀ (tendsto_inv_nhdsGT_zero.comp hden)).congr fun β ↦ ?_
  simp only [Function.comp_apply, div_eq_mul_inv, abs_mul, abs_inv]

/-- Large-`β` limit constant `C_∞` of `(Z - Σ(β)) / ξ(β)` when `Δm ≠ 0`. -/
def cInfinity (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  (zInvariant c m τ f -
      c * ∑ i : Fin 4, m i * nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p)) /
    (c * massDefect m)

/-- Unfolding formula for `cInfinity`. -/
theorem cInfinity_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) :
    cInfinity c m τ f =
      (zInvariant c m τ f -
          c * ∑ i : Fin 4, m i * nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p)) /
        (c * massDefect m) := by
  rfl

/-- Large-`β` convergence `(Z - Σ(β)) / ξ(β) → C_∞` when `massDefect m ≠ 0`. -/
theorem tendsto_zSubSigma_div_xiFun_atTop {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hΔ : massDefect m ≠ 0) :
    Tendsto (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)
      atTop (𝓝 (cInfinity c m τ f)) :=
  (tendsto_zInvariant_sub_sigmaFun_atTop hc hm).div (tendsto_xiFun_atTop hc hm)
    (mul_ne_zero hc.ne' hΔ)

/-- Large-`β` divergence `|(Z - Σ(β)) / ξ(β)| → +∞` when `massDefect m = 0`. -/
theorem tendsto_abs_zSubSigma_div_xiFun_atTop_of_massDefect_zero {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hΔ : massDefect m = 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    Tendsto (fun β ↦ |((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)|)
      atTop atTop := by
  have hL : 0 < zInvariant c m τ f -
      c * ∑ i : Fin 4, m i * nu c m τ i * ∫ p : Mom3, f i p / energy c (m i) p :=
    sub_pos.mpr (sum_mul_nu_reducedDensity_lt_zInvariant hc hm hτ hf_nonneg hf_int hf_ne)
  have hden : Tendsto (fun β ↦ |xiFun c m β|) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hΔ] using (tendsto_xiFun_atTop hc hm).abs)
      (by filter_upwards [eventually_xiFun_ne_zero_atTop_of_massDefect_zero hc hm hΔ hξ]
          with β hβ; exact abs_pos.mpr hβ)
  refine ((tendsto_zInvariant_sub_sigmaFun_atTop hc hm).abs.pos_mul_atTop (abs_pos.mpr hL.ne')
    (tendsto_inv_nhdsGT_zero.comp hden)).congr fun β ↦ ?_
  simp only [Function.comp_apply, div_eq_mul_inv, abs_mul, abs_inv]

private def feeLo (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  max (-(nu c m τ 0 * ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (-(nu c m τ 1 * ∫ p : Mom3, f 1 p / energy c (m 1) p))

private def feeHi (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  min (nu c m τ 2 * ∫ p : Mom3, f 2 p / energy c (m 2) p)
    (nu c m τ 3 * ∫ p : Mom3, f 3 p / energy c (m 3) p)

private lemma abs_q_lt_of_mem {c β : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hβ : β ∈ feasibleBetaDomain c m τ f) :
    |(zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β| <
      max (-feeLo c m τ f) (feeHi c m τ f) + 1 := by
  have h := (mem_feasibleBetaDomain c m τ f β).mp hβ
  have hL := le_max_left (-feeLo c m τ f) (feeHi c m τ f)
  have hR := le_max_right (-feeLo c m τ f) (feeHi c m τ f)
  dsimp only [feeLo, feeHi] at hL hR ⊢
  exact abs_lt.mpr ⟨by linarith [hL, h.2.2.1], by linarith [hR, h.2.2.2]⟩

/-- `feasibleBetaDomain c m τ f` is an open subset of `ℝ`. -/
theorem isOpen_feasibleBetaDomain {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) : IsOpen (feasibleBetaDomain c m τ f) := by
  let U : Set ℝ := {β : ℝ | 0 < β ∧ xiFun c m β ≠ 0}
  have hU_open : IsOpen U :=
    (continuousOn_xiFun hc hm).isOpen_inter_preimage isOpen_Ioi (isOpen_ne (x := (0 : ℝ)))
  let q : ℝ → ℝ := fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β
  have hq_cont : ContinuousOn q U :=
    ((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).mono
      fun _ (h : _ ∈ U) ↦ h.1).div ((continuousOn_xiFun hc hm).mono fun _ (h : _ ∈ U) ↦ h.1)
      fun _ h ↦ h.2
  rw [show feasibleBetaDomain c m τ f = U ∩ q ⁻¹' Ioo (feeLo c m τ f) (feeHi c m τ f) by
    ext β; simp [mem_feasibleBetaDomain, U, q, feeLo, feeHi, and_assoc]]
  exact hq_cont.isOpen_inter_preimage hU_open isOpen_Ioo

/-- `feasibleBetaDomain c m τ f` is bounded away from `0` by some `δ > 0`. -/
theorem feasibleBetaDomain_bddBelow_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    ∃ δ > 0, ∀ β ∈ feasibleBetaDomain c m τ f, δ ≤ β := by
  let M : ℝ := max (-feeLo c m τ f) (feeHi c m τ f) + 1
  have hM : 0 < M := by
    have hU : 0 < feeHi c m τ f := lt_min
      (mul_pos (nu_pos hc hm hτ 2) (reducedDensity_pos hc (hm 2) (hf_nonneg 2) (hf_int 2)
        (hf_ne 2)))
      (mul_pos (nu_pos hc hm hτ 3) (reducedDensity_pos hc (hm 3) (hf_nonneg 3) (hf_int 3)
        (hf_ne 3)))
    linarith [le_max_right (-feeLo c m τ f) (feeHi c m τ f)]
  have hnum : ∀ᶠ β in 𝓝[>] 0, M < |zInvariant c m τ f - sigmaFun c m τ f β| :=
    (tendsto_abs_atBot_atTop.comp (tendsto_zInvariant_sub_sigmaFun_nhdsGT_zero hc hm hτ
      hf_nonneg hf_int hf_ne)).eventually (eventually_gt_atTop M)
  have hden : ∀ᶠ β in 𝓝[>] 0, |xiFun c m β| < 1 :=
    (tendsto_xiFun_nhdsGT_zero hc hm).abs.eventually (by simpa using eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hnum.and hden)
  refine ⟨δ, hδ_pos, fun β hβ ↦ by_contra fun hlt ↦ ?_⟩; push Not at hlt
  have hD := (mem_feasibleBetaDomain c m τ f β).mp hβ
  obtain ⟨hnum_lt, hden_lt⟩ := hδ ⟨hD.1, hlt⟩
  have hq_gt : M < |(zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β| := by
    rw [abs_div]; exact (lt_div_iff₀ (abs_pos.mpr hD.2.1)).mpr (by nlinarith)
  linarith [abs_q_lt_of_mem hβ]

private lemma xiFun_const_sign_on_interval {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {I : Set ℝ} (hI_sub : I ⊆ feasibleBetaDomain c m τ f)
    (hI_conv : Convex ℝ I) {β₀ : ℝ} (hβ₀ : β₀ ∈ I) :
    (∀ β ∈ I, 0 < xiFun c m β) ∨ (∀ β ∈ I, xiFun c m β < 0) := by
  have hne : ∀ β ∈ I, xiFun c m β ≠ 0 := fun β hβ ↦
    ((mem_feasibleBetaDomain c m τ f β).mp (hI_sub hβ)).2.1
  have hcont : ∀ β ∈ I, ContinuousOn (xiFun c m) (uIcc β₀ β) := fun β hβ ↦
    (continuousOn_xiFun hc hm).mono fun x hx ↦ mem_Ioi.mpr
      ((mem_feasibleBetaDomain c m τ f x).mp
        (hI_sub (hI_conv.ordConnected.uIcc_subset hβ₀ hβ hx))).1
  rcases lt_or_gt_of_ne (hne β₀ hβ₀) with hneg | hpos
  · right; intro β hβ; by_contra hle; push Not at hle
    obtain ⟨γ, hγ_mem, hγ0⟩ := intermediate_value_uIcc (hcont β hβ)
      ⟨min_le_iff.mpr (Or.inl hneg.le), le_max_iff.mpr (Or.inr hle)⟩
    exact hne γ (hI_conv.ordConnected.uIcc_subset hβ₀ hβ hγ_mem) hγ0
  · left; intro β hβ; by_contra hle; push Not at hle
    obtain ⟨γ, hγ_mem, hγ0⟩ := intermediate_value_uIcc (hcont β hβ)
      ⟨min_le_iff.mpr (Or.inr hle), le_max_iff.mpr (Or.inl hpos.le)⟩
    exact hne γ (hI_conv.ordConnected.uIcc_subset hβ₀ hβ hγ_mem) hγ0

private lemma xiFun_ne_zero_at_boundary {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) {b : ℝ} (hb_pos : 0 < b)
    {s : Set ℝ} (hs_sub : s ⊆ feasibleBetaDomain c m τ f)
    {l : Filter ℝ} [l.NeBot] (hl_le : l ≤ 𝓝 b) (hl_mem : s ∈ l) : xiFun c m b ≠ 0 := by
  intro hb0
  have hnum_ne : zInvariant c m τ f - sigmaFun c m τ f b ≠ 0 := fun h0 ↦ hξ <|
    ((zInvariant_sub_sigmaFun_eq_zero_iff hc hm hτ hf_nonneg hf_int hf_ne hb_pos).mp h0) ▸ hb0
  let M : ℝ := max (-feeLo c m τ f) (feeHi c m τ f) + 1
  have hnum_lim : Tendsto (fun x ↦ |zInvariant c m τ f - sigmaFun c m τ f x|) l
      (𝓝 |zInvariant c m τ f - sigmaFun c m τ f b|) :=
    (((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).continuousAt
      (Ioi_mem_nhds hb_pos)).abs.tendsto).mono_left hl_le
  have hxi_gt : Tendsto (fun x ↦ |xiFun c m x|) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hb0] using (((continuousOn_xiFun hc hm).continuousAt
        (Ioi_mem_nhds hb_pos)).abs.tendsto).mono_left hl_le)
      (by filter_upwards [hl_mem] with x hx
          exact abs_pos.mpr ((mem_feasibleBetaDomain c m τ f x).mp (hs_sub hx)).2.1)
  have hq_lim : Tendsto (fun x ↦ |(zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x|)
      l atTop :=
    ((hnum_lim.pos_mul_atTop (abs_pos.mpr hnum_ne)
      (tendsto_inv_nhdsGT_zero.comp hxi_gt)).congr fun x ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv, abs_mul, abs_inv])
  obtain ⟨x, hqx, hx_s⟩ := ((hq_lim.eventually (eventually_gt_atTop M)).and hl_mem).exists
  exact absurd (abs_q_lt_of_mem (hs_sub hx_s)) (not_lt.mpr hqx.le)

private lemma continuousOn_q_Icc {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {a b : ℝ} (ha : 0 < a)
    (hxi : ∀ x ∈ Icc a b, xiFun c m x ≠ 0) :
    ContinuousOn (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) (Icc a b) :=
  ((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).mono
    fun _ (hx : _ ∈ Icc a b) ↦ mem_Ioi.mpr (ha.trans_le hx.1)).div
    ((continuousOn_xiFun hc hm).mono fun _ (hx : _ ∈ Icc a b) ↦ mem_Ioi.mpr (ha.trans_le hx.1))
    hxi

private lemma monotoneOn_q_Icc {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {a b : ℝ} (ha : 0 < a)
    (hIoo : Ioo a b ⊆ feasibleBetaDomain c m τ f)
    (hq_cont : ContinuousOn (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)
      (Icc a b)) (hpos : ∀ x ∈ Ioo a b, 0 < xiFun c m x) :
    MonotoneOn (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hq_cont
    (fun x hx ↦ by rw [interior_Icc] at hx; exact (hasDerivAt_zSubSigma_div_xiFun hc hm
      (ha.trans hx.1) (hpos x hx).ne').differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_zSubSigma_div_xiFun hc hm (ha.trans hx.1) (hpos x hx).ne').deriv]
      exact (div_pos (kAuxFun_pos hc hm (hIoo hx)) (hpos x hx)).le

private lemma antitoneOn_q_Icc {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {a b : ℝ} (ha : 0 < a)
    (hIoo : Ioo a b ⊆ feasibleBetaDomain c m τ f)
    (hq_cont : ContinuousOn (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)
      (Icc a b)) (hneg : ∀ x ∈ Ioo a b, xiFun c m x < 0) :
    AntitoneOn (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hq_cont
    (fun x hx ↦ by rw [interior_Icc] at hx; exact (hasDerivAt_zSubSigma_div_xiFun hc hm
      (ha.trans hx.1) (hneg x hx).ne).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hasDerivAt_zSubSigma_div_xiFun hc hm (ha.trans hx.1) (hneg x hx).ne).deriv]
      exact (div_neg_of_pos_of_neg (kAuxFun_pos hc hm (hIoo hx)) (hneg x hx)).le

private lemma betaSharp_mem_maximal_interval {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ feasibleBetaDomain c m τ f) :
    let A_left : Set ℝ := {x : ℝ | x ≤ β₀ ∧ Icc x β₀ ⊆ feasibleBetaDomain c m τ f}
    let A_right : Set ℝ := {y : ℝ | β₀ ≤ y ∧ Icc β₀ y ⊆ feasibleBetaDomain c m τ f}
    let βl : ℝ := sInf A_left
    0 < βl ∧ βl < β₀ ∧ βl ∉ feasibleBetaDomain c m τ f ∧
      ((BddAbove A_right ∧ let βr : ℝ := sSup A_right
          β₀ < βr ∧ βr ∉ feasibleBetaDomain c m τ f ∧
          Ioo βl βr ⊆ feasibleBetaDomain c m τ f ∧ betaSharp c m τ f ∈ Ioo βl βr) ∨
        (¬ BddAbove A_right ∧ Ioi βl ⊆ feasibleBetaDomain c m τ f ∧
          betaSharp c m τ f ∈ Ioi βl ∧ massDefect m ≠ 0)) := by
  intro A_left A_right βl
  obtain ⟨δ, hδ_pos, hδ⟩ := feasibleBetaDomain_bddBelow_pos hc hm hτ hf_nonneg hf_int hf_ne
  have hD_open : IsOpen (feasibleBetaDomain c m τ f) := isOpen_feasibleBetaDomain hc hm
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hD_open β₀ hβ₀
  have hball_sub : Icc (β₀ - ε / 2) (β₀ + ε / 2) ⊆ feasibleBetaDomain c m τ f := fun x hx ↦
    hε (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hAl_ne : A_left.Nonempty := ⟨β₀, le_rfl, by simpa only [Icc_self, singleton_subset_iff]⟩
  have hAl_bdd : BddBelow A_left := ⟨δ, fun x hx ↦ hδ x (hx.2 ⟨le_rfl, hx.1⟩)⟩
  have hβl_pos : 0 < βl := hδ_pos.trans_le (le_csInf hAl_ne fun x hx ↦ hδ x (hx.2 ⟨le_rfl, hx.1⟩))
  have hβl_lt : βl < β₀ := (csInf_le hAl_bdd ⟨by linarith,
    fun x hx ↦ hball_sub ⟨hx.1, hx.2.trans (by linarith)⟩⟩).trans_lt (by linarith)
  have hIoc_sub : Ioc βl β₀ ⊆ feasibleBetaDomain c m τ f := fun x hx ↦ by
    obtain ⟨y, hyA, hylt⟩ := exists_lt_of_csInf_lt hAl_ne hx.1; exact hyA.2 ⟨hylt.le, hx.2⟩
  have hβl_not : βl ∉ feasibleBetaDomain c m τ f := by
    intro hmem; obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp hD_open βl hmem
    have hsub : Icc (βl - η / 2) β₀ ⊆ feasibleBetaDomain c m τ f := fun x hx ↦
      (le_or_gt x βl).elim (fun hle ↦ hη (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hle]⟩)))
        fun hgt ↦ hIoc_sub ⟨hgt, hx.2⟩
    linarith [csInf_le hAl_bdd ⟨by linarith [hβl_lt], hsub⟩]
  refine ⟨hβl_pos, hβl_lt, hβl_not, ?_⟩
  let q : ℝ → ℝ := fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β
  have hLU : feeLo c m τ f < 0 ∧ 0 < feeHi c m τ f := by
    have hr : ∀ i : Fin 4, 0 < nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p) := fun i ↦
      mul_pos (nu_pos hc hm hτ i) (reducedDensity_pos hc (hm i) (hf_nonneg i) (hf_int i)
        (hf_ne i))
    exact ⟨max_lt (neg_lt_zero.mpr (hr 0)) (neg_lt_zero.mpr (hr 1)), lt_min (hr 2) (hr 3)⟩
  have hβ₀D := (mem_feasibleBetaDomain c m τ f β₀).mp hβ₀
  have hroot_of : ∀ {β₁ : ℝ}, β₀ < β₁ → Ioo βl β₁ ⊆ feasibleBetaDomain c m τ f →
      xiFun c m βl ≠ 0 → ContinuousOn q (Icc βl β₁) →
      ((∀ x ∈ Ioo βl β₁, 0 < xiFun c m x) → 0 < q β₁ → betaSharp c m τ f ∈ Ioo βl β₁) ∧
      ((∀ x ∈ Ioo βl β₁, xiFun c m x < 0) → q β₁ < 0 → betaSharp c m τ f ∈ Ioo βl β₁) := by
    intro β₁ hβ₀_lt hIoo hξl hq_cont; refine ⟨fun hpos hq1 ↦ ?_, fun hneg hq1 ↦ ?_⟩
    · have hmono := monotoneOn_q_Icc hc hm hβl_pos hIoo hq_cont hpos
      have hql : q βl ≤ feeLo c m τ f := by_contra fun hgt ↦
        hβl_not ((mem_feasibleBetaDomain c m τ f βl).mpr ⟨hβl_pos, hξl, not_le.mp hgt,
          (hmono ⟨le_rfl, (hβl_lt.trans hβ₀_lt).le⟩ ⟨hβl_lt.le, hβ₀_lt.le⟩ hβl_lt.le).trans_lt
            hβ₀D.2.2.2⟩)
      obtain ⟨βs, hβs_mem, hβs0⟩ := intermediate_value_Icc (hβl_lt.trans hβ₀_lt).le hq_cont
        ⟨hql.trans hLU.1.le, hq1.le⟩
      have hβs_ioo : βs ∈ Ioo βl β₁ :=
        ⟨lt_of_le_of_ne hβs_mem.1 (by rintro rfl; linarith [hql, hLU.1, hβs0]),
          lt_of_le_of_ne hβs_mem.2 (by rintro rfl; linarith [hq1, hβs0])⟩
      rwa [← (zInvariant_sub_sigmaFun_eq_zero_iff hc hm hτ hf_nonneg hf_int hf_ne
        (hβl_pos.trans hβs_ioo.1)).mp
        ((div_eq_zero_iff.mp hβs0).resolve_right (hpos βs hβs_ioo).ne')]
    · have hanti := antitoneOn_q_Icc hc hm hβl_pos hIoo hq_cont hneg
      have hql : feeHi c m τ f ≤ q βl := by_contra fun hlt ↦
        hβl_not ((mem_feasibleBetaDomain c m τ f βl).mpr ⟨hβl_pos, hξl,
          hβ₀D.2.2.1.trans_le (hanti ⟨le_rfl, (hβl_lt.trans hβ₀_lt).le⟩ ⟨hβl_lt.le, hβ₀_lt.le⟩
            hβl_lt.le), not_le.mp hlt⟩)
      obtain ⟨βs, hβs_mem, hβs0⟩ := intermediate_value_Icc' (hβl_lt.trans hβ₀_lt).le hq_cont
        ⟨hq1.le, hLU.2.le.trans hql⟩
      have hβs_ioo : βs ∈ Ioo βl β₁ :=
        ⟨lt_of_le_of_ne hβs_mem.1 (by rintro rfl; linarith [hql, hLU.2, hβs0]),
          lt_of_le_of_ne hβs_mem.2 (by rintro rfl; linarith [hq1, hβs0])⟩
      rwa [← (zInvariant_sub_sigmaFun_eq_zero_iff hc hm hτ hf_nonneg hf_int hf_ne
        (hβl_pos.trans hβs_ioo.1)).mp
        ((div_eq_zero_iff.mp hβs0).resolve_right (hneg βs hβs_ioo).ne)]
  by_cases hAr : BddAbove A_right
  · left; let βr : ℝ := sSup A_right
    have hAr_ne : A_right.Nonempty := ⟨β₀, le_rfl, by simpa only [Icc_self, singleton_subset_iff]⟩
    have hβr_gt : β₀ < βr := (by linarith : β₀ < β₀ + ε / 2).trans_le (le_csSup hAr
      ⟨by linarith, fun x hx ↦ hball_sub ⟨(by linarith : β₀ - ε / 2 ≤ β₀).trans hx.1, hx.2⟩⟩)
    have hIco_sub : Ico β₀ βr ⊆ feasibleBetaDomain c m τ f := fun x hx ↦ by
      obtain ⟨y, hyA, hylt⟩ := exists_lt_of_lt_csSup hAr_ne hx.2; exact hyA.2 ⟨hx.1, hylt.le⟩
    have hβr_not : βr ∉ feasibleBetaDomain c m τ f := by
      intro hmem; obtain ⟨η, hη_pos, hη⟩ := Metric.isOpen_iff.mp hD_open βr hmem
      have hsub : Icc β₀ (βr + η / 2) ⊆ feasibleBetaDomain c m τ f := fun x hx ↦
        (lt_or_ge x βr).elim (fun hlt ↦ hIco_sub ⟨hx.1, hlt⟩) fun hge ↦ hη (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hge], by linarith [hx.2]⟩))
      linarith [le_csSup hAr ⟨by linarith [hβr_gt], hsub⟩]
    have hIoo_sub : Ioo βl βr ⊆ feasibleBetaDomain c m τ f := fun x hx ↦
      (le_or_gt x β₀).elim (fun hle ↦ hIoc_sub ⟨hx.1, hle⟩) fun hgt ↦ hIco_sub ⟨hgt.le, hx.2⟩
    have hβl_lt_r : βl < βr := hβl_lt.trans hβr_gt
    have hβr_pos : 0 < βr := hβl_pos.trans hβl_lt_r
    have hξl_ne : xiFun c m βl ≠ 0 := xiFun_ne_zero_at_boundary hc hm hτ hf_nonneg hf_int hf_ne
      hξ hβl_pos hIoo_sub nhdsWithin_le_nhds (Ioo_mem_nhdsGT hβl_lt_r)
    have hξr_ne : xiFun c m βr ≠ 0 := xiFun_ne_zero_at_boundary hc hm hτ hf_nonneg hf_int hf_ne
      hξ hβr_pos hIoo_sub nhdsWithin_le_nhds (Ioo_mem_nhdsLT hβl_lt_r)
    have hq_cont : ContinuousOn q (Icc βl βr) := continuousOn_q_Icc hc hm hβl_pos fun x hx ↦
      (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hξl_ne) fun h1 ↦
        (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hξr_ne) fun h2 ↦
          ((mem_feasibleBetaDomain c m τ f x).mp (hIoo_sub ⟨h1, h2⟩)).2.1
    refine ⟨hAr, hβr_gt, hβr_not, hIoo_sub, ?_⟩
    rcases xiFun_const_sign_on_interval hc hm hIoo_sub (convex_Ioo βl βr) ⟨hβl_lt, hβr_gt⟩ with
      hpos | hneg
    · have hmono := monotoneOn_q_Icc hc hm hβl_pos hIoo_sub hq_cont hpos
      have hqr : feeHi c m τ f ≤ q βr := by_contra fun hlt ↦
        hβr_not ((mem_feasibleBetaDomain c m τ f βr).mpr ⟨hβr_pos, hξr_ne,
          hβ₀D.2.2.1.trans_le (hmono ⟨hβl_lt.le, hβr_gt.le⟩ ⟨hβl_lt_r.le, le_rfl⟩ hβr_gt.le),
          not_le.mp hlt⟩)
      exact (hroot_of hβr_gt hIoo_sub hξl_ne hq_cont).1 hpos (hLU.2.trans_le hqr)
    · have hanti := antitoneOn_q_Icc hc hm hβl_pos hIoo_sub hq_cont hneg
      have hqr : q βr ≤ feeLo c m τ f := by_contra fun hgt ↦
        hβr_not ((mem_feasibleBetaDomain c m τ f βr).mpr ⟨hβr_pos, hξr_ne, not_le.mp hgt,
          (hanti ⟨hβl_lt.le, hβr_gt.le⟩ ⟨hβl_lt_r.le, le_rfl⟩ hβr_gt.le).trans_lt hβ₀D.2.2.2⟩)
      exact (hroot_of hβr_gt hIoo_sub hξl_ne hq_cont).2 hneg (hqr.trans_lt hLU.1)
  · right
    have hIci_sub : Ici β₀ ⊆ feasibleBetaDomain c m τ f := fun x hx ↦ by
      rw [not_bddAbove_iff] at hAr; obtain ⟨y, hyA, hxy⟩ := hAr x; exact hyA.2 ⟨hx, hxy.le⟩
    have hIoi_sub : Ioi βl ⊆ feasibleBetaDomain c m τ f := fun x hx ↦
      (le_or_gt x β₀).elim (fun hle ↦ hIoc_sub ⟨hx, hle⟩) fun hgt ↦ hIci_sub hgt.le
    have hξl_ne : xiFun c m βl ≠ 0 := xiFun_ne_zero_at_boundary hc hm hτ hf_nonneg hf_int hf_ne
      hξ hβl_pos (Ioo_subset_Ioi_self.trans hIoi_sub) nhdsWithin_le_nhds
      (Ioo_mem_nhdsGT (by linarith : βl < β₀ + 1))
    have hΔ : massDefect m ≠ 0 := by
      intro hΔ0; let M : ℝ := max (-feeLo c m τ f) (feeHi c m τ f) + 1
      obtain ⟨x, hxM, hxgt⟩ :=
        (((tendsto_abs_zSubSigma_div_xiFun_atTop_of_massDefect_zero hc hm hτ hf_nonneg hf_int
          hf_ne hΔ0 hξ).eventually (eventually_gt_atTop M)).and (eventually_gt_atTop βl)).exists
      exact absurd (abs_q_lt_of_mem (hIoi_sub hxgt)) (not_lt.mpr hxM.le)
    refine ⟨hAr, hIoi_sub, ?_, hΔ⟩
    rcases xiFun_const_sign_on_interval hc hm hIoi_sub (convex_Ioi βl) hβl_lt with hpos | hneg
    · have hΔpos : 0 < massDefect m :=
        lt_of_le_of_ne (nonneg_of_mul_nonneg_right (ge_of_tendsto (tendsto_xiFun_atTop hc hm)
          (eventually_atTop.mpr ⟨βl + 1, fun x hx ↦
            (hpos x (mem_Ioi.mpr (by linarith))).le⟩)) hc) hΔ.symm
      have hCpos : 0 < cInfinity c m τ f := div_pos
        (sub_pos.mpr (sum_mul_nu_reducedDensity_lt_zInvariant hc hm hτ hf_nonneg hf_int hf_ne))
        (mul_pos hc hΔpos)
      obtain ⟨β₁, hβ₁_pos, hβ₁_gt⟩ := (((tendsto_zSubSigma_div_xiFun_atTop hc hm hΔ).eventually
        (Ioi_mem_nhds (half_lt_self hCpos))).and (eventually_gt_atTop β₀)).exists
      have hq_cont : ContinuousOn q (Icc βl β₁) := continuousOn_q_Icc hc hm hβl_pos fun x hx ↦
        (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hξl_ne) fun h1 ↦ (hpos x h1).ne'
      exact Ioo_subset_Ioi_self ((hroot_of hβ₁_gt (Ioo_subset_Ioi_self.trans hIoi_sub)
        hξl_ne hq_cont).1 (fun x hx ↦ hpos x hx.1) (by linarith))
    · have hΔneg : massDefect m < 0 := by
        have hnp := le_of_tendsto (tendsto_xiFun_atTop hc hm)
          (eventually_atTop.mpr ⟨βl + 1, fun x hx ↦
            (hneg x (mem_Ioi.mpr (by linarith))).le⟩)
        exact lt_of_le_of_ne (by by_contra hp; push Not at hp; linarith [mul_pos hc hp]) hΔ
      have hCneg : cInfinity c m τ f < 0 := div_neg_of_pos_of_neg
        (sub_pos.mpr (sum_mul_nu_reducedDensity_lt_zInvariant hc hm hτ hf_nonneg hf_int hf_ne))
        (mul_neg_of_pos_of_neg hc hΔneg)
      obtain ⟨β₁, hβ₁_neg, hβ₁_gt⟩ := (((tendsto_zSubSigma_div_xiFun_atTop hc hm hΔ).eventually
        (Iio_mem_nhds (by linarith : cInfinity c m τ f < cInfinity c m τ f / 2))).and
        (eventually_gt_atTop β₀)).exists
      have hq_cont : ContinuousOn q (Icc βl β₁) := continuousOn_q_Icc hc hm hβl_pos fun x hx ↦
        (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hξl_ne) fun h1 ↦ (hneg x h1).ne
      exact Ioo_subset_Ioi_self ((hroot_of hβ₁_gt (Ioo_subset_Ioi_self.trans hIoi_sub)
        hξl_ne hq_cont).2 (fun x hx ↦ hneg x hx.1) (by linarith))

/-- Connected open-interval structure of `feasibleBetaDomain c m τ f`: it is a single open
interval in `(0, ∞)` containing `betaSharp c m τ f`, either bounded `(sInf D_β, sSup D_β)` with
`0 < sInf D_β < β# < sSup D_β`, or unbounded `(sInf D_β, ∞)` with `0 < sInf D_β < β#` and
`massDefect m ≠ 0`. -/
theorem feasibleBetaDomain_eq_interval {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    (BddAbove (feasibleBetaDomain c m τ f) ∧
        feasibleBetaDomain c m τ f =
          Ioo (sInf (feasibleBetaDomain c m τ f)) (sSup (feasibleBetaDomain c m τ f)) ∧
        0 < sInf (feasibleBetaDomain c m τ f) ∧
        sInf (feasibleBetaDomain c m τ f) < betaSharp c m τ f ∧
        betaSharp c m τ f < sSup (feasibleBetaDomain c m τ f)) ∨
      (¬ BddAbove (feasibleBetaDomain c m τ f) ∧
        feasibleBetaDomain c m τ f = Ioi (sInf (feasibleBetaDomain c m τ f)) ∧
        0 < sInf (feasibleBetaDomain c m τ f) ∧
        sInf (feasibleBetaDomain c m τ f) < betaSharp c m τ f ∧
        massDefect m ≠ 0) := by
  let D : Set ℝ := feasibleBetaDomain c m τ f; let βs : ℝ := betaSharp c m τ f
  obtain ⟨hβl_pos, hβl_lt, hβl_not, hcases⟩ := betaSharp_mem_maximal_interval hc hm hτ hf_nonneg
    hf_int hf_ne hξ (betaSharp_mem_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ)
  let βl : ℝ := sInf {x : ℝ | x ≤ βs ∧ Icc x βs ⊆ D}
  have hlt_impl_bs : ∀ β' ∈ D, ¬ β' < βl := fun β' hβ' hlt ↦ by
    obtain ⟨_, hβl'_lt, _, hcases'⟩ :=
      betaSharp_mem_maximal_interval hc hm hτ hf_nonneg hf_int hf_ne hξ hβ'
    rcases hcases' with ⟨_, _, _, _, hβs_mem'⟩ | ⟨_, hIoi', _, _⟩
    · have hle_βl : sSup {y : ℝ | β' ≤ y ∧ Icc β' y ⊆ D} ≤ βl := csSup_le
        ⟨β', le_rfl, by simpa only [Icc_self, singleton_subset_iff]⟩ fun y hy ↦ by
          by_contra hy_gt; push Not at hy_gt; exact hβl_not (hy.2 ⟨hlt.le, hy_gt.le⟩)
      linarith [hβs_mem'.2]
    · exact hβl_not (hIoi' (hβl'_lt.trans hlt))
  rcases hcases with ⟨_, hβr_gt, hβr_not, hIoo_sub, _⟩ | ⟨_, hIoi_sub, _, hΔ⟩
  · left; let βr : ℝ := sSup {y : ℝ | βs ≤ y ∧ Icc βs y ⊆ D}
    have hD_eq : feasibleBetaDomain c m τ f = Ioo βl βr := by
      refine Subset.antisymm (fun β' hβ' ↦ ⟨?_, ?_⟩) hIoo_sub
      · rcases lt_trichotomy β' βl with h1 | rfl | h3
        exacts [absurd h1 (hlt_impl_bs β' hβ'), absurd hβ' hβl_not, h3]
      · rcases lt_trichotomy β' βr with h1 | rfl | h3
        exacts [h1, absurd hβ' hβr_not, by
          obtain ⟨_, _, _, hcases'⟩ :=
            betaSharp_mem_maximal_interval hc hm hτ hf_nonneg hf_int hf_ne hξ hβ'
          have hge_βr : βr ≤ sInf {x : ℝ | x ≤ β' ∧ Icc x β' ⊆ D} := le_csInf
            ⟨β', le_rfl, by simpa only [Icc_self, singleton_subset_iff]⟩ fun x hx ↦ by
              by_contra hx_lt; push Not at hx_lt; exact hβr_not (hx.2 ⟨hx_lt.le, h3.le⟩)
          rcases hcases' with ⟨_, _, _, _, hβs_mem'⟩ | ⟨_, _, hβs_mem', _⟩
          · linarith [hβs_mem'.1, hβr_gt]
          · linarith [mem_Ioi.mp hβs_mem', hβr_gt]]
    have hβlr : βl < βr := hβl_lt.trans hβr_gt
    rw [hD_eq, csInf_Ioo hβlr, csSup_Ioo hβlr]
    exact ⟨bddAbove_Ioo, rfl, hβl_pos, hβl_lt, hβr_gt⟩
  · right
    have hD_eq : feasibleBetaDomain c m τ f = Ioi βl := by
      refine Subset.antisymm (fun β' hβ' ↦ ?_) hIoi_sub
      rcases lt_trichotomy β' βl with h1 | rfl | h3
      exacts [absurd h1 (hlt_impl_bs β' hβ'), absurd hβ' hβl_not, h3]
    rw [hD_eq, csInf_Ioi]; exact ⟨not_bddAbove_Ioi βl, rfl, hβl_pos, hβl_lt, hΔ⟩

/-- `xiFun c m` has constant strict sign throughout `feasibleBetaDomain c m τ f`. -/
theorem xiFun_const_sign_on_feasibleBetaDomain {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    (∀ β ∈ feasibleBetaDomain c m τ f, 0 < xiFun c m β) ∨
      (∀ β ∈ feasibleBetaDomain c m τ f, xiFun c m β < 0) := by
  have hconv : Convex ℝ (feasibleBetaDomain c m τ f) := by
    rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
      ⟨_, heq, _⟩ | ⟨_, heq, _⟩
    · rw [heq]; exact convex_Ioo _ _
    · rw [heq]; exact convex_Ioi _
  exact xiFun_const_sign_on_interval hc hm Subset.rfl hconv
    (betaSharp_mem_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ)

end Papers.arxiv_2509_02037

end
