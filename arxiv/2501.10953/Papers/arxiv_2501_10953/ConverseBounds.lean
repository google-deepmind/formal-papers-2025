/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v3,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.MetaConverse
public import Papers.arxiv_2501_10953.Preliminaries

/-!
# Converse Bounds: PPV Meta-Converse, Cost Partition, and Typical-Set Tail Bounds

Lean 4 formalization under standard Lean axioms of the finite-blocklength converse tools from
Section IV of `main.tex` (`arXiv:2501.10953`): Lemma 8
(`\label{mostgenconv}`, `(\ref{qandp})`, Remark, and `(\ref{qandp22})`), the input cost partition
and Lemma 9 (`\label{pn3}`), and the uniform Chebyshev and Berry–Esseen information-density tail
bounds on $\mathcal{P}_{n,1}$ and $\mathcal{P}_{n,2}$ (`(\ref{kof})`–`(\ref{pq})`).

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `metaConverseSupInf`, `sInf_metaConverseInnerSet_le_awgnInfoDensity`,
  `metaConverseSupInf_le_of_withDensity`, `metaConverseSupInf_le_of_forall_awgnInfoDensity`,
  `sub_measureReal_awgnVectorKernel_le_mul_minTypeIIError`, `sub_supInf_le_mul_minTypeIIError`,
  `mostgenconv_mul`, `mostgenconv_msgCount_mul`, `mostgenconv`, `mostgenconv_msgCount`.
* `typicalInputLowSet`, `typicalInputMidSet`, `typicalInputHighSet`,
  `measureReal_typicalInputHighSet_le`, `ae_blockCost_le_of_variance_zero`.
* `tauBeta`, `psiBeta`, `phiBeta`, `tauBeta_eq`, `sub_div_sqrt_psiBeta_antitone`,
  `measureReal_awgnVectorKernel_typicalInputLowSet_le`,
  `exists_berryEsseen_const_typicalInputMidSet`, `compProd_awgnVectorKernel_tail_le_integral_cdf`.

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Lemma 8 (`\label{mostgenconv}`, `(\ref{qandp})`), Remark (lines 1030–1035), and `(\ref{qandp22})`:
  `metaConverseSupInf`,
  `sub_measureReal_awgnVectorKernel_le_mul_minTypeIIError`, `sub_supInf_le_mul_minTypeIIError`,
  `mostgenconv_mul`, `mostgenconv_msgCount_mul`, `mostgenconv`, `mostgenconv_msgCount`.
* Input cost partition and Lemma 9 (`\label{pn3}`):
  `typicalInputLowSet`, `typicalInputMidSet`, `typicalInputHighSet`,
  `measureReal_typicalInputHighSet_le`, `ae_blockCost_le_of_variance_zero`.
* Tail bounds on $\mathcal{P}_{n,1}, \mathcal{P}_{n,2}$ and `(\ref{pq})`:
  `tauBeta`, `psiBeta`, `phiBeta`, `measureReal_awgnVectorKernel_typicalInputLowSet_le`,
  `exists_berryEsseen_const_typicalInputMidSet`, `compProd_awgnVectorKernel_tail_le_integral_cdf`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### 1. Lemma 8 (`\label{mostgenconv}`), Remark, and `(\ref{qandp22})` -/

section MetaConverseLemma

/-- Minimax information-spectrum tail term
`sup_{Pbar ∈ P_{Γ,V}} inf_q (Pbar ⊗ₘ W){ ofReal ρ * q.rnDeriv volume p.2 < ofReal (W(p.1,p.2)) }`.
-/
def metaConverseSupInf (n : ℕ) (N Γ V ρ : ℝ) : ℝ :=
  sSup { sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
      { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
          ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
      (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } |
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsMVCostInputDist n Γ V Pbar) }

lemma metaConverseSupInf_def (n : ℕ) (N Γ V ρ : ℝ) :
    metaConverseSupInf n N Γ V ρ =
      sSup { sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
          { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
              ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
          (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } |
        (Pbar : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsMVCostInputDist n Γ V Pbar) } :=
  rfl

/-- Nonemptiness of the inner `sInf` set in `metaConverseSupInf`. -/
theorem nonempty_metaConverseInnerSet (n : ℕ) (N ρ : ℝ)
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) :
    { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) }.Nonempty :=
  ⟨_, Measure.dirac 0, inferInstance, rfl⟩

/-- Lower boundedness of the inner `sInf` set in `metaConverseSupInf`. -/
theorem bddBelow_metaConverseInnerSet (n : ℕ) (N ρ : ℝ)
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) :
    BddBelow { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact measureReal_nonneg⟩

/-- The inner `sInf` in `metaConverseSupInf` is nonnegative. -/
theorem sInf_metaConverseInnerSet_nonneg (n : ℕ) (N ρ : ℝ)
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ measureReal_nonneg

/-- For a probability measure `Pbar`, the inner `sInf` in `metaConverseSupInf` is at most `1`. -/
theorem sInf_metaConverseInnerSet_le_one (n : ℕ) (N ρ : ℝ)
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Pbar] :
    sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } ≤ 1 := by
  refine (csInf_le (bddBelow_metaConverseInnerSet n N ρ Pbar)
    ⟨Measure.dirac 0, inferInstance, rfl⟩).trans ?_
  exact measureReal_le_one

/-- When `0 ≤ Γ` and `0 ≤ V`, the outer `sSup` set in `metaConverseSupInf` is nonempty. -/
theorem nonempty_metaConverseSupInfSet (n : ℕ) (N : ℝ) {Γ V : ℝ} (hΓ : 0 ≤ Γ) (hV : 0 ≤ V)
    (ρ : ℝ) :
    { sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } |
      (Pbar : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsMVCostInputDist n Γ V Pbar) }.Nonempty :=
  ⟨_, Measure.dirac 0, isMVCostInputDist_dirac_zero hΓ hV, rfl⟩

/-- The outer `sSup` set in `metaConverseSupInf` is bounded above by `1`. -/
theorem bddAbove_metaConverseSupInfSet (n : ℕ) (N Γ V ρ : ℝ) :
    BddAbove { sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } |
      (Pbar : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsMVCostInputDist n Γ V Pbar) } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Pbar, hPbar, rfl⟩
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  exact sInf_metaConverseInnerSet_le_one n N ρ Pbar

/-- `metaConverseSupInf n N Γ V ρ` is nonnegative. -/
theorem metaConverseSupInf_nonneg (n : ℕ) (N Γ V ρ : ℝ) : 0 ≤ metaConverseSupInf n N Γ V ρ := by
  rw [metaConverseSupInf_def]
  exact Real.sSup_nonneg fun _ ⟨Pbar, _, h⟩ ↦ h ▸ sInf_metaConverseInnerSet_nonneg n N ρ Pbar

/-- `metaConverseSupInf n N Γ V ρ` is at most `1`. -/
theorem metaConverseSupInf_le_one (n : ℕ) (N Γ V ρ : ℝ) : metaConverseSupInf n N Γ V ρ ≤ 1 := by
  rw [metaConverseSupInf_def]
  by_cases hne : { sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } |
      (Pbar : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsMVCostInputDist n Γ V Pbar) }.Nonempty
  · exact csSup_le hne fun _ ⟨Pbar, hPbar, h⟩ ↦
      have hprob : IsProbabilityMeasure Pbar := hPbar.1
      h ▸ sInf_metaConverseInnerSet_le_one n N ρ Pbar
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact zero_le_one

private lemma sInf_metaConverseInnerSet_le_metaConverseSupInf (n : ℕ) (N Γ V ρ : ℝ)
    {Pbar : Measure (EuclideanSpace ℝ (Fin n))} (hPbar : IsMVCostInputDist n Γ V Pbar) :
    sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } ≤
      metaConverseSupInf n N Γ V ρ := by
  rw [metaConverseSupInf_def]
  exact le_csSup (bddAbove_metaConverseSupInfSet n N Γ V ρ) ⟨Pbar, hPbar, rfl⟩

/-- Choosing `q = multivariateGaussian 0 (((Γ + N).toNNReal : ℝ) • 1)` bounds the inner `sInf`
in `metaConverseSupInf` by
`(Pbar ⊗ₘ awgnVectorKernel n N).real { p | Real.log ρ < awgnInfoDensity n N Γ p.1 p.2 }`. -/
theorem sInf_metaConverseInnerSet_le_awgnInfoDensity (n : ℕ) {N Γ ρ : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hρ : 0 < ρ) (Pbar : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Pbar] :
    sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } ≤
      (Pbar ⊗ₘ awgnVectorKernel n N).real { p | Real.log ρ < awgnInfoDensity n N Γ p.1 p.2 } := by
  have hGN : 0 < Γ + N := add_pos_of_nonneg_of_pos hΓ hN
  let S : Matrix (Fin n) (Fin n) ℝ := ((Γ + N).toNNReal : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS_eq : S = (Γ + N) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [S, Real.coe_toNNReal (Γ + N) hGN.le]
  have hS : S.PosDef := by rw [hS_eq]; exact Matrix.PosDef.one.smul hGN
  let q : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 S
  let q_pdf : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (2 * π * (Γ + N)) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N)))
  have hq_pos : ∀ y, 0 < q_pdf y := fun y ↦ by dsimp only [q_pdf]; positivity
  have hq_meas : Measurable q_pdf := by
    change Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      (2 * π * (Γ + N)) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N)))
    fun_prop
  have hpdf_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal 0 S y = q_pdf y := fun y ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [q_pdf]
    have hSinv : S⁻¹ = (Γ + N)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hS_eq]
      have hmul : ((Γ + N) • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((Γ + N)⁻¹ • 1) = 1 := by
        rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hGN.ne', one_smul]
      exact Matrix.inv_eq_right_inv hmul
    have hdet : S.det = (Γ + N) ^ n := by
      rw [hS_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have hlin : S⁻¹.toEuclideanLin (y - 0) = (Γ + N)⁻¹ • y := by
      rw [hSinv, sub_zero, map_smul]; ext i; simp
    have hinner : ⟪y - 0, S⁻¹.toEuclideanLin (y - 0)⟫ = ‖y‖ ^ 2 / (Γ + N) := by
      rw [hlin, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
    have hpref : (2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (S.det) ^ (-(1 : ℝ) / 2) =
        (2 * π * (Γ + N)) ^ (-(n : ℝ) / 2) := by
      rw [hdet, Fintype.card_fin, ← Real.rpow_natCast (Γ + N) n, ← Real.rpow_mul hGN.le,
        show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring,
        ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) hGN.le]
    rw [hinner, mul_assoc, ← mul_assoc _ (S.det ^ (-(1 : ℝ) / 2)), hpref]
    congr 2; field_simp [hGN.ne']
  have hq_rn : q.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (q_pdf y) := by
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS 0] with y hy
    simpa [TauCeti.Probability.multivariateGaussianPDF_def, hpdf_eq y] using hy
  have hPW_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂(Pbar ⊗ₘ awgnVectorKernel n N), q.rnDeriv volume p.2 = ENNReal.ofReal (q_pdf p.2) := by
    rw [Measure.ae_compProd_iff]
    · refine ae_of_all Pbar fun x ↦ ?_
      rw [awgnVectorKernel_eq_withDensity_awgnChannelPDF n hN x]
      exact (withDensity_absolutelyContinuous _ _).ae_le hq_rn
    · exact (measurableSet_eq_fun (Measure.measurable_rnDeriv q volume)
        hq_meas.ennreal_ofReal).preimage measurable_snd
  have hcongr : (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } =
      (Pbar ⊗ₘ awgnVectorKernel n N).real { p | Real.log ρ < awgnInfoDensity n N Γ p.1 p.2 } := by
    refine measureReal_congr ?_
    filter_upwards [hPW_ae] with ⟨x, y⟩ hy
    dsimp only at hy ⊢
    rw [hy, ← ENNReal.ofReal_mul hρ.le,
      ENNReal.ofReal_lt_ofReal_iff (awgnChannelPDF_pos hN x y),
      ← lt_div_iff₀ (hq_pos y),
      ← Real.log_lt_log_iff hρ (div_pos (awgnChannelPDF_pos hN x y) (hq_pos y)),
      awgnInfoDensity_eq_log_div hN hΓ x y, awgnChannelPDF_def]
  rw [← hcongr]
  exact csInf_le (bddBelow_metaConverseInnerSet n N ρ Pbar) ⟨q, inferInstance, rfl⟩

/-- Choosing `q = multivariateGaussian 0 (((Γ + N).toNNReal : ℝ) • 1)` bounds
`metaConverseSupInf n N Γ V ρ` above by the supremum over `Pbar ∈ IsMVCostInputDist n Γ V` of
`(Pbar ⊗ₘ awgnVectorKernel n N).real { p | Real.log ρ < awgnInfoDensity n N Γ p.1 p.2 }`. -/
theorem metaConverseSupInf_le_of_withDensity (n : ℕ) {N Γ V ρ : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hρ : 0 < ρ) :
    metaConverseSupInf n N Γ V ρ ≤
      sSup { (Pbar ⊗ₘ awgnVectorKernel n N).real
          { p | Real.log ρ < awgnInfoDensity n N Γ p.1 p.2 } |
        (Pbar : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsMVCostInputDist n Γ V Pbar) } := by
  rw [metaConverseSupInf_def]
  refine csSup_le (nonempty_metaConverseSupInfSet n N hΓ hV ρ) ?_
  rintro _ ⟨Pbar, hPbar, rfl⟩
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  exact (sInf_metaConverseInnerSet_le_awgnInfoDensity n hN hΓ hρ Pbar).trans
    (le_csSup ⟨1, by rintro _ ⟨P', hP', rfl⟩; have hprob' := hP'.1; exact measureReal_le_one⟩
      ⟨Pbar, hPbar, rfl⟩)

/-- Uniform upper bound on `(Pbar ⊗ₘ awgnVectorKernel n N).real { Real.log ρ < awgnInfoDensity }`
over all `IsMVCostInputDist n Γ V Pbar` yields `metaConverseSupInf n N Γ V ρ ≤ b`. -/
theorem metaConverseSupInf_le_of_forall_awgnInfoDensity {n : ℕ} {N Γ V ρ b : ℝ}
    (hN : 0 < N) (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hb : ∀ Pbar : Measure (EuclideanSpace ℝ (Fin n)), IsMVCostInputDist n Γ V Pbar →
      (Pbar ⊗ₘ awgnVectorKernel n N).real { p | Real.log ρ < awgnInfoDensity n N Γ p.1 p.2 } ≤ b) :
    metaConverseSupInf n N Γ V ρ ≤ b := by
  refine (metaConverseSupInf_le_of_withDensity n hN hΓ hV hρ).trans ?_
  exact csSup_le ⟨_, Measure.dirac 0, isMVCostInputDist_dirac_zero hΓ hV, rfl⟩
    fun _ ⟨Pbar, hPbar, h⟩ ↦ h ▸ hb Pbar hPbar

private lemma compProd_awgnVectorKernel_eq_withDensity (n : ℕ) {N : ℝ} (hN : 0 < N)
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) [SFinite Pbar] :
    Pbar ⊗ₘ awgnVectorKernel n N =
      (Pbar.prod volume).withDensity (fun p ↦ ENNReal.ofReal (awgnChannelPDF n N p.1 p.2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hinner : ∀ x : E,
      awgnVectorKernel n N x (Prod.mk x ⁻¹' s) =
        ∫⁻ y : E, s.indicator (fun p : E × E ↦ ENNReal.ofReal (awgnChannelPDF n N p.1 p.2))
          (x, y) ∂volume := fun x ↦ by
    rw [awgnVectorKernel_eq_withDensity_awgnChannelPDF n hN x,
      withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : (x, y) ∈ s <;> simp [hy]
  simp_rw [hinner]
  have hm_ind : Measurable
      (s.indicator fun p : E × E ↦ ENNReal.ofReal (awgnChannelPDF n N p.1 p.2)) :=
    (measurable_awgnChannelPDF n N).ennreal_ofReal.indicator hs
  rw [← lintegral_prod _ hm_ind.aemeasurable]

private lemma rnDeriv_prod_right_ae {n : ℕ}
    (Pbar q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Pbar]
    [IsProbabilityMeasure q] :
    (Pbar.prod q).rnDeriv (Pbar.prod volume) =ᵐ[Pbar.prod volume]
      fun p ↦ q.rnDeriv volume p.2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let qSing : Measure E := q.singularPart volume
  let qAc : Measure E := volume.withDensity (q.rnDeriv volume)
  have hq_decomp : q = qSing + qAc := (Measure.singularPart_add_rnDeriv q volume).symm
  have hqSing_le : qSing ≤ q := by rw [hq_decomp]; exact Measure.le_add_right le_rfl
  have hfin_sing : IsFiniteMeasure qSing := isFiniteMeasure_of_le q hqSing_le
  have hfin_ac : IsFiniteMeasure qAc :=
    isFiniteMeasure_of_le q (Measure.withDensity_rnDeriv_le q volume)
  have hprod_decomp : Pbar.prod q = Pbar.prod qSing + Pbar.prod qAc := by
    ext s hs
    simp_rw [add_apply, Measure.prod_apply hs, hq_decomp, add_apply]
    exact lintegral_add_left' (measurable_measure_prodMk_left hs).aemeasurable _
  have hqAc_eq : Pbar.prod qAc =
      (Pbar.prod volume).withDensity (fun p : E × E ↦ q.rnDeriv volume p.2) := by
    ext s hs
    rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs]
    have hinner : ∀ x : E,
        qAc (Prod.mk x ⁻¹' s) =
          ∫⁻ y : E, s.indicator (fun p : E × E ↦ q.rnDeriv volume p.2) (x, y) ∂volume :=
      fun x ↦ by
        rw [show qAc = volume.withDensity (q.rnDeriv volume) from rfl,
          withDensity_apply _ (measurable_prodMk_left hs),
          ← lintegral_indicator (measurable_prodMk_left hs)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : (x, y) ∈ s <;> simp [hy]
    simp_rw [hinner]
    have hm_ind : Measurable (s.indicator fun p : E × E ↦ q.rnDeriv volume p.2) :=
      ((Measure.measurable_rnDeriv q volume).comp measurable_snd).indicator hs
    rw [← lintegral_prod _ hm_ind.aemeasurable]
  have hsing : Pbar.prod qSing ⟂ₘ Pbar.prod volume := by
    obtain ⟨A, hAm, hqA, hvolA⟩ := Measure.mutuallySingular_singularPart q volume
    refine ⟨univ ×ˢ A, MeasurableSet.univ.prod hAm, ?_, ?_⟩
    · rw [Measure.prod_prod, hqA, mul_zero]
    · rw [show (univ ×ˢ A)ᶜ = univ ×ˢ Aᶜ from by ext p; simp, Measure.prod_prod, hvolA, mul_zero]
  have hrn_add : (Pbar.prod q).rnDeriv (Pbar.prod volume) =ᵐ[Pbar.prod volume]
      (Pbar.prod qSing).rnDeriv (Pbar.prod volume) +
        (Pbar.prod qAc).rnDeriv (Pbar.prod volume) := by
    rw [hprod_decomp]; exact Measure.rnDeriv_add' _ _ _
  have hrn_sing : (Pbar.prod qSing).rnDeriv (Pbar.prod volume) =ᵐ[Pbar.prod volume] 0 :=
    hsing.rnDeriv_ae_eq_zero
  have hrn_ac : (Pbar.prod qAc).rnDeriv (Pbar.prod volume) =ᵐ[Pbar.prod volume]
      fun p : E × E ↦ q.rnDeriv volume p.2 := by
    rw [hqAc_eq]
    exact Measure.rnDeriv_withDensity (Pbar.prod volume)
      ((Measure.measurable_rnDeriv q volume).comp measurable_snd)
  filter_upwards [hrn_add, hrn_sing, hrn_ac] with p h1 h2 h3
  have h1' : (Pbar.prod q).rnDeriv (Pbar.prod volume) p =
      (Pbar.prod qSing).rnDeriv (Pbar.prod volume) p +
        (Pbar.prod qAc).rnDeriv (Pbar.prod volume) p := h1
  have h2' : (Pbar.prod qSing).rnDeriv (Pbar.prod volume) p = 0 := h2
  have h3' : (Pbar.prod qAc).rnDeriv (Pbar.prod volume) p = q.rnDeriv volume p.2 := h3
  rw [h1', h2', h3', zero_add]

/-- Pointwise Neyman–Pearson likelihood-ratio threshold inequality for `awgnVectorKernel n N`:
`(α - (Pbar ⊗ₘ awgnVectorKernel n N){ ρ q < W })⁺ ≤
  ρ * minTypeIIError (Pbar ⊗ₘ awgnVectorKernel n N) (Pbar.prod q) α`. -/
theorem sub_measureReal_awgnVectorKernel_le_mul_minTypeIIError (n : ℕ) {N ρ α : ℝ} (hN : 0 < N)
    (hρ : 0 < ρ) (hα : α ≤ 1) (Pbar q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Pbar] [IsProbabilityMeasure q] :
    max 0 (α - (Pbar ⊗ₘ awgnVectorKernel n N).real
        { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
            ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) }) ≤
      ρ * minTypeIIError (Pbar ⊗ₘ awgnVectorKernel n N) (Pbar.prod q) α := by
  let P := Pbar ⊗ₘ awgnVectorKernel n N
  let μ := Pbar.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hP_eq := compProd_awgnVectorKernel_eq_withDensity n hN Pbar
  have hP_ac : P ≪ μ := by rw [show P = _ from hP_eq]; exact withDensity_absolutelyContinuous _ _
  have hP_rn : P.rnDeriv μ =ᵐ[P] fun p ↦ ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) := by
    refine hP_ac.ae_le ?_
    rw [show P = _ from hP_eq]
    exact Measure.rnDeriv_withDensity μ (measurable_awgnChannelPDF n N).ennreal_ofReal
  have hQ_rn : (Pbar.prod q).rnDeriv μ =ᵐ[P] fun p ↦ q.rnDeriv volume p.2 :=
    hP_ac.ae_le (rnDeriv_prod_right_ae Pbar q)
  have hbound := sub_measureReal_le_mul_minTypeIIError_rnDeriv P (Pbar.prod q) hP_ac hα hρ
  have hcongr : P.real { p | ENNReal.ofReal ρ * (Pbar.prod q).rnDeriv μ p < P.rnDeriv μ p } =
      P.real { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
        ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } := by
    refine measureReal_congr ?_
    filter_upwards [hP_rn, hQ_rn] with p hp hq
    simp only [hp, hq]
  rwa [hcongr] at hbound

/-- **Minimax Neyman–Pearson threshold bound**: for `0 < N`, `0 < ρ`, `0 ≤ ε`, and any
`IsMVCostInputDist n Γ V Pbar`, `(1 - ε - metaConverseSupInf n N Γ V ρ)⁺` is bounded above by
`ρ * sSup { minTypeIIError (Pbar ⊗ₘ awgnVectorKernel n N) (Pbar.prod q) (1 - ε) | q }`. -/
theorem sub_supInf_le_mul_minTypeIIError (n : ℕ) {N Γ V ρ ε : ℝ} (hN : 0 < N) (hρ : 0 < ρ)
    (hε : 0 ≤ ε) {Pbar : Measure (EuclideanSpace ℝ (Fin n))}
    (hPbar : IsMVCostInputDist n Γ V Pbar) :
    max 0 (1 - ε - metaConverseSupInf n N Γ V ρ) ≤
      ρ * sSup { minTypeIIError (Pbar ⊗ₘ awgnVectorKernel n N) (Pbar.prod q) (1 - ε) |
        (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } := by
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  let B : Set ℝ := { minTypeIIError (Pbar ⊗ₘ awgnVectorKernel n N) (Pbar.prod q) (1 - ε) |
    (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) }
  have hB_ne : B.Nonempty := ⟨_, Measure.dirac 0, inferInstance, rfl⟩
  have hB_bdd : BddAbove B := ⟨1, by rintro _ ⟨q, _, rfl⟩; exact minTypeIIError_le_one _ _ _⟩
  have hB_nn : 0 ≤ sSup B := Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ minTypeIIError_nonneg _ _ _
  refine max_le (mul_nonneg hρ.le hB_nn) ?_
  have hinf_le : 1 - ε - ρ * sSup B ≤
      sInf { (Pbar ⊗ₘ awgnVectorKernel n N).real
          { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
              ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
          (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } := by
    refine le_csInf (nonempty_metaConverseInnerSet n N ρ Pbar) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hpt := (le_max_right 0 _).trans
      (sub_measureReal_awgnVectorKernel_le_mul_minTypeIIError n hN hρ (sub_le_self 1 hε) Pbar q)
    have hq_le : minTypeIIError (Pbar ⊗ₘ awgnVectorKernel n N) (Pbar.prod q) (1 - ε) ≤ sSup B :=
      le_csSup hB_bdd ⟨q, hq, rfl⟩
    nlinarith
  linarith [sInf_metaConverseInnerSet_le_metaConverseSupInf n N Γ V ρ hPbar]

private lemma mostgenconv_mul_aux {n M₀ : ℕ} (hM : 0 < M₀) {N Γ V ρ ε : ℝ} (hN : 0 < N)
    (hρ : 0 < ρ)
    (hex : ∀ δ > 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (c : RandomCode (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Ω M₀),
      IsMVCostCode Γ V c ∧ c.avgErrorProb (awgnVectorKernel n N) < ε + δ) :
    max 0 (1 - ε - metaConverseSupInf n N Γ V ρ) ≤ ρ / (M₀ : ℝ) := by
  refine max_le (div_nonneg hρ.le (Nat.cast_nonneg M₀)) ?_
  suffices h : ∀ δ > 0, 1 - (ε + δ) - metaConverseSupInf n N Γ V ρ ≤ ρ / (M₀ : ℝ) by
    by_contra! hgt
    obtain ⟨δ, hδ0, hδ_lt⟩ := exists_between (sub_pos.mpr hgt)
    linarith [h δ hδ0]
  intro δ hδ
  obtain ⟨Ω, _, c, hc, hc_err⟩ := hex δ hδ
  have hseed : IsProbabilityMeasure c.seedMeasure := hc.1
  have henc : IsMarkovKernel c.enc := hc.2.1
  have hdec : IsMarkovKernel c.dec := hc.2.2.1
  have hPbar : IsMVCostInputDist n Γ V c.inputDist := hc.2.2.2
  have hprob : IsProbabilityMeasure c.inputDist := hPbar.1
  have hinf_le : 1 - (ε + δ) - ρ / (M₀ : ℝ) ≤
      sInf { (c.inputDist ⊗ₘ awgnVectorKernel n N).real
          { p | ENNReal.ofReal ρ * q.rnDeriv volume p.2 <
              ENNReal.ofReal (awgnChannelPDF n N p.1 p.2) } |
          (q : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsProbabilityMeasure q) } := by
    refine le_csInf (nonempty_metaConverseInnerSet n N ρ c.inputDist) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hmc := c.one_sub_avgErrorProb_le hM (measurable_awgnChannelPDF n N)
      (fun x ↦ awgnVectorKernel_eq_withDensity_awgnChannelPDF n hN x) q hρ
    have hmc' := (le_max_right 0 _).trans hmc
    linarith
  linarith [sInf_metaConverseInnerSet_le_metaConverseSupInf n N Γ V ρ hPbar]

/-- **Minimax meta-converse for `maxCodeSize` (multiplicative form)**:
`max 0 (1 - ε - metaConverseSupInf n N Γ V ρ) ≤ ρ / maxCodeSize n ε Γ V N`. -/
theorem mostgenconv_mul {n : ℕ} (hn : 1 ≤ n) {N Γ V ρ ε : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    max 0 (1 - ε - metaConverseSupInf n N Γ V ρ) ≤ ρ / (maxCodeSize n ε Γ V N : ℝ) :=
  mostgenconv_mul_aux (one_le_maxCodeSize hn hN hΓ hV hε0 hε1) hN hρ
    fun _ hδ ↦ exists_randomCode_of_maxCodeSize hn hN hΓ hV hε0 hε1 hδ

/-- **Multiplicative minimax meta-converse for `msgCount n R`**. -/
theorem mostgenconv_msgCount_mul (n : ℕ) {N Γ V ρ R ε : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hρ : 0 < ρ) (hinf : infAvgErrorProb n R Γ V N ≤ ε) :
    max 0 (1 - ε - metaConverseSupInf n N Γ V ρ) ≤ ρ / (msgCount n R : ℝ) :=
  mostgenconv_mul_aux (msgCount_pos n R) hN hρ fun _ hδ ↦
    exists_randomCode_of_infAvgErrorProb_lt hΓ hV (hinf.trans_lt (lt_add_of_pos_right ε hδ))

private lemma log_le_log_sub_log_of_mul_le {M : ℕ} (hM : 0 < M) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) (hle : max 0 t ≤ ρ / (M : ℝ)) :
    Real.log (M : ℝ) ≤ Real.log ρ - Real.log (max 0 t) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmax_eq : max 0 t = t := max_eq_right ht.le
  rw [hmax_eq] at hle ⊢
  have hM_le : (M : ℝ) ≤ ρ / t := by
    rw [le_div_iff₀ ht, mul_comm]; exact (le_div_iff₀ hM_pos).mp hle
  calc Real.log (M : ℝ) ≤ Real.log (ρ / t) := Real.log_le_log hM_pos hM_le
    _ = Real.log ρ - Real.log t := Real.log_div hρ.ne' ht.ne'

/-- **Minimax meta-converse for `maxCodeSize` (logarithmic form)**: guarded with
`hpos : 0 < 1 - ε - metaConverseSupInf n N Γ V ρ` to avoid the `Real.log 0 = 0` junk value. -/
theorem mostgenconv {n : ℕ} (hn : 1 ≤ n) {N Γ V ρ ε : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hρ : 0 < ρ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hpos : 0 < 1 - ε - metaConverseSupInf n N Γ V ρ) :
    Real.log (maxCodeSize n ε Γ V N : ℝ) ≤
      Real.log ρ - Real.log (max 0 (1 - ε - metaConverseSupInf n N Γ V ρ)) :=
  log_le_log_sub_log_of_mul_le (one_le_maxCodeSize hn hN hΓ hV hε0 hε1) hρ hpos
    (mostgenconv_mul hn hN hΓ hV hρ hε0 hε1)

/-- **Logarithmic minimax meta-converse for `msgCount n R`**, guarded with
`hpos : 0 < 1 - ε - metaConverseSupInf n N Γ V ρ`. -/
theorem mostgenconv_msgCount (n : ℕ) {N Γ V ρ R ε : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (hV : 0 ≤ V) (hρ : 0 < ρ) (hinf : infAvgErrorProb n R Γ V N ≤ ε)
    (hpos : 0 < 1 - ε - metaConverseSupInf n N Γ V ρ) :
    Real.log (msgCount n R : ℝ) ≤
      Real.log ρ - Real.log (max 0 (1 - ε - metaConverseSupInf n N Γ V ρ)) :=
  log_le_log_sub_log_of_mul_le (msgCount_pos n R) hρ hpos
    (mostgenconv_msgCount_mul n hN hΓ hV hρ hinf)

end MetaConverseLemma

/-! ### 2. Input cost partition and Lemma 9 (`\label{pn3}`) -/

section InputPartition

/-- Low-cost input set $\mathcal{P}_{n,1} = \{ \mathbf{x} : c(\mathbf{x}) \le \Gamma - \beta \}$. -/
def typicalInputLowSet (n : ℕ) (Γ β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | blockCost n x ≤ Γ - β }

lemma typicalInputLowSet_def (n : ℕ) (Γ β : ℝ) :
    typicalInputLowSet n Γ β = { x | blockCost n x ≤ Γ - β } := rfl

@[simp, grind =]
lemma mem_typicalInputLowSet_iff {n : ℕ} {Γ β : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typicalInputLowSet n Γ β ↔ blockCost n x ≤ Γ - β := Iff.rfl

/-- Borel measurability of `typicalInputLowSet n Γ β`. -/
lemma measurableSet_typicalInputLowSet (n : ℕ) (Γ β : ℝ) :
    MeasurableSet (typicalInputLowSet n Γ β) :=
  measurableSet_le (measurable_blockCost n) measurable_const

/-- Typical-cost input set
$\mathcal{P}_{n,2} = \{ \mathbf{x} : \Gamma - \beta < c(\mathbf{x}) \le \Gamma + \beta \}$. -/
def typicalInputMidSet (n : ℕ) (Γ β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | Γ - β < blockCost n x ∧ blockCost n x ≤ Γ + β }

lemma typicalInputMidSet_def (n : ℕ) (Γ β : ℝ) :
    typicalInputMidSet n Γ β = { x | Γ - β < blockCost n x ∧ blockCost n x ≤ Γ + β } := rfl

@[simp, grind =]
lemma mem_typicalInputMidSet_iff {n : ℕ} {Γ β : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typicalInputMidSet n Γ β ↔ Γ - β < blockCost n x ∧ blockCost n x ≤ Γ + β := Iff.rfl

/-- Borel measurability of `typicalInputMidSet n Γ β`. -/
lemma measurableSet_typicalInputMidSet (n : ℕ) (Γ β : ℝ) :
    MeasurableSet (typicalInputMidSet n Γ β) :=
  (measurableSet_lt measurable_const (measurable_blockCost n)).inter
    (measurableSet_le (measurable_blockCost n) measurable_const)

/-- High-cost atypical input set
$\mathcal{P}_{n,3} = \{ \mathbf{x} : \Gamma + \beta < c(\mathbf{x}) \}$. -/
def typicalInputHighSet (n : ℕ) (Γ β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | Γ + β < blockCost n x }

lemma typicalInputHighSet_def (n : ℕ) (Γ β : ℝ) :
    typicalInputHighSet n Γ β = { x | Γ + β < blockCost n x } := rfl

@[simp, grind =]
lemma mem_typicalInputHighSet_iff {n : ℕ} {Γ β : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ typicalInputHighSet n Γ β ↔ Γ + β < blockCost n x := Iff.rfl

/-- Borel measurability of `typicalInputHighSet n Γ β`. -/
lemma measurableSet_typicalInputHighSet (n : ℕ) (Γ β : ℝ) :
    MeasurableSet (typicalInputHighSet n Γ β) :=
  measurableSet_lt measurable_const (measurable_blockCost n)

/-- Partition identity: the three input cost regions cover `EuclideanSpace ℝ (Fin n)`. -/
lemma typicalInput_union_eq_univ (n : ℕ) (Γ β : ℝ) :
    typicalInputLowSet n Γ β ∪ typicalInputMidSet n Γ β ∪ typicalInputHighSet n Γ β = univ := by
  ext x
  simp only [mem_union, mem_typicalInputLowSet_iff, mem_typicalInputMidSet_iff,
    mem_typicalInputHighSet_iff, mem_univ, iff_true]
  rcases le_or_gt (blockCost n x) (Γ - β) with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases le_or_gt (blockCost n x) (Γ + β) with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr h2

/-- Disjointness of `typicalInputLowSet n Γ β` and `typicalInputMidSet n Γ β`. -/
lemma disjoint_typicalInputLow_mid (n : ℕ) (Γ β : ℝ) :
    Disjoint (typicalInputLowSet n Γ β) (typicalInputMidSet n Γ β) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rw [mem_typicalInputLowSet_iff] at h1
  rw [mem_typicalInputMidSet_iff] at h2
  linarith

/-- Disjointness of `typicalInputLowSet n Γ β ∪ typicalInputMidSet n Γ β` and
`typicalInputHighSet n Γ β`. -/
lemma disjoint_typicalInputLowUnionMid_high (n : ℕ) (Γ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Disjoint (typicalInputLowSet n Γ β ∪ typicalInputMidSet n Γ β)
      (typicalInputHighSet n Γ β) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rw [mem_typicalInputHighSet_iff] at h2
  rcases h1 with h1 | h1
  · rw [mem_typicalInputLowSet_iff] at h1; linarith
  · rw [mem_typicalInputMidSet_iff] at h1; linarith

/-- **Chebyshev bound on high-cost inputs**: under `IsMVCostInputDist n Γ V Pbar` with `1 ≤ n`
and `0 < β`, `Pbar.real (typicalInputHighSet n Γ β) ≤ V / (n * β ^ 2)`. -/
theorem measureReal_typicalInputHighSet_le {n : ℕ} (hn : 1 ≤ n) {Γ V β : ℝ} (hβ : 0 < β)
    {Pbar : Measure (EuclideanSpace ℝ (Fin n))} (hPbar : IsMVCostInputDist n Γ V Pbar) :
    Pbar.real (typicalInputHighSet n Γ β) ≤ V / ((n : ℝ) * β ^ 2) := by
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLp : MemLp (blockCost n) 2 Pbar := hPbar.2.1
  have hmean : ∫ x, blockCost n x ∂Pbar ≤ Γ := hPbar.2.2.1
  have hvar : Var[blockCost n; Pbar] ≤ V / (n : ℝ) := hPbar.2.2.2
  have hV_nn : 0 ≤ V := by
    have h1 := (variance_nonneg (blockCost n) Pbar).trans hvar
    exact (div_nonneg_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
  let μ : ℝ := ∫ x, blockCost n x ∂Pbar
  have hsub : typicalInputHighSet n Γ β ⊆ { x | β ≤ |blockCost n x - μ| } := by
    intro x hx
    rw [mem_typicalInputHighSet_iff] at hx
    rw [Set.mem_ofPred_eq]
    have hgt : β < blockCost n x - μ := by linarith
    exact hgt.le.trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hLp hβ
  have hmono : Pbar (typicalInputHighSet n Γ β) ≤
      ENNReal.ofReal (V / ((n : ℝ) * β ^ 2)) := by
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    exact (div_le_div_of_nonneg_right hvar (sq_nonneg β)).trans_eq (div_div V (n : ℝ) (β ^ 2))
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmono

/-- When `V = 0` and `IsMVCostInputDist n Γ 0 Pbar`, `blockCost n x ≤ Γ` almost everywhere under
`Pbar`. -/
theorem ae_blockCost_le_of_variance_zero {n : ℕ} {Γ : ℝ}
    {Pbar : Measure (EuclideanSpace ℝ (Fin n))} (hPbar : IsMVCostInputDist n Γ 0 Pbar) :
    ∀ᵐ x ∂Pbar, blockCost n x ≤ Γ := by
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  have hvar0 : Var[blockCost n; Pbar] = 0 := by
    have h1 := hPbar.2.2.2
    rw [zero_div] at h1
    exact le_antisymm h1 (variance_nonneg _ _)
  filter_upwards [ae_eq_integral_of_variance_eq_zero hPbar.2.1 hvar0] with x hx
  exact hx.le.trans hPbar.2.2.1

end InputPartition

/-! ### 3. Tail bounds on $\mathcal{P}_{n,1}, \mathcal{P}_{n,2}$ and `(\ref{pq})` -/

section TailBounds

/-- Maximum variance deviation `τ_β` of the single-letter information variance over the typical
cost band `(Γ - β, Γ + β]`. -/
def tauBeta (N Γ β : ℝ) : ℝ :=
  sSup { |(Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) - awgnDispersion N Γ| |
    t ∈ Ioc (Γ - β) (Γ + β) }

lemma tauBeta_def (N Γ β : ℝ) :
    tauBeta N Γ β =
      sSup { |(Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) - awgnDispersion N Γ| |
        t ∈ Ioc (Γ - β) (Γ + β) } := rfl

/-- Nonnegativity of `tauBeta N Γ β`. -/
lemma tauBeta_nonneg (N Γ β : ℝ) : 0 ≤ tauBeta N Γ β := by
  rw [tauBeta_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Exact closed form `tauBeta N Γ β = N * β / (N + Γ) ^ 2` for `0 < N`, `0 ≤ Γ`, `0 ≤ β`. -/
theorem tauBeta_eq {N Γ β : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β) :
    tauBeta N Γ β = N * β / (N + Γ) ^ 2 := by
  have hGN : 0 < N + Γ := add_pos_of_pos_of_nonneg hN hΓ
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simp [tauBeta_def]
  have hdiff : ∀ t : ℝ,
      (Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) - awgnDispersion N Γ =
        N * (t - Γ) / (N + Γ) ^ 2 := fun t ↦ by
    rw [awgnDispersion_eq hN hΓ]; field_simp [hGN.ne']; ring
  have hmem : N * β / (N + Γ) ^ 2 ∈
      { |(Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) - awgnDispersion N Γ| |
        t ∈ Ioc (Γ - β) (Γ + β) } := by
    refine ⟨Γ + β, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [hdiff, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hN, abs_of_pos hβ_pos,
      abs_of_pos (sq_pos_of_pos hGN)]
  rw [tauBeta_def]
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup ⟨N * β / (N + Γ) ^ 2, ?_⟩ hmem)
  · rintro _ ⟨t, ht, rfl⟩
    rw [hdiff, abs_div, abs_mul, abs_of_pos hN, abs_of_pos (sq_pos_of_pos hGN)]
    have htabs : |t - Γ| ≤ β := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    gcongr
  · rintro _ ⟨t, ht, rfl⟩
    rw [hdiff, abs_div, abs_mul, abs_of_pos hN, abs_of_pos (sq_pos_of_pos hGN)]
    have htabs : |t - Γ| ≤ β := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    gcongr

/-- Uniform deviation bound on single-letter information variance over `(Γ - β, Γ + β]`. -/
lemma tauBeta_abs_le {N Γ β t : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β)
    (ht : t ∈ Ioc (Γ - β) (Γ + β)) :
    |(Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) - awgnDispersion N Γ| ≤ tauBeta N Γ β := by
  have hGN : 0 < N + Γ := add_pos_of_pos_of_nonneg hN hΓ
  rw [tauBeta_eq hN hΓ hβ, awgnDispersion_eq hN hΓ,
    show (Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) -
        (Γ ^ 2 + 2 * Γ * N) / (2 * (N + Γ) ^ 2) =
      N * (t - Γ) / (N + Γ) ^ 2 by field_simp [hGN.ne']; ring,
    abs_div, abs_mul, abs_of_pos hN, abs_of_pos (sq_pos_of_pos hGN)]
  have ht_abs : |t - Γ| ≤ β := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  gcongr

/-- Piecewise-constant variance envelope `ψ_β(t)` around `awgnDispersion N Γ`. -/
def psiBeta (N Γ β t : ℝ) : ℝ :=
  if t ≤ Γ then awgnDispersion N Γ + tauBeta N Γ β else awgnDispersion N Γ - tauBeta N Γ β

lemma psiBeta_def (N Γ β t : ℝ) :
    psiBeta N Γ β t =
      if t ≤ Γ then awgnDispersion N Γ + tauBeta N Γ β
      else awgnDispersion N Γ - tauBeta N Γ β := rfl

/-- Borel measurability of `psiBeta N Γ β`. -/
lemma measurable_psiBeta (N Γ β : ℝ) : Measurable (psiBeta N Γ β) := by
  change Measurable fun t : ℝ ↦
    if t ≤ Γ then awgnDispersion N Γ + tauBeta N Γ β else awgnDispersion N Γ - tauBeta N Γ β
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const

/-- Strict positivity of `psiBeta N Γ β t` when `tauBeta N Γ β < awgnDispersion N Γ`. -/
lemma psiBeta_pos {N Γ β : ℝ} (hτ : tauBeta N Γ β < awgnDispersion N Γ) (t : ℝ) :
    0 < psiBeta N Γ β t := by
  rw [psiBeta_def]; split_ifs <;> linarith [tauBeta_nonneg N Γ β]

/-- Lower bound `awgnDispersion N Γ - tauBeta N Γ β ≤ psiBeta N Γ β t`. -/
lemma sub_le_psiBeta {N Γ β : ℝ} (t : ℝ) :
    awgnDispersion N Γ - tauBeta N Γ β ≤ psiBeta N Γ β t := by
  rw [psiBeta_def]; split_ifs <;> linarith [tauBeta_nonneg N Γ β]

/-- Upper bound `psiBeta N Γ β t ≤ awgnDispersion N Γ + tauBeta N Γ β`. -/
lemma psiBeta_le_add {N Γ β : ℝ} (t : ℝ) :
    psiBeta N Γ β t ≤ awgnDispersion N Γ + tauBeta N Γ β := by
  rw [psiBeta_def]; split_ifs <;> linarith [tauBeta_nonneg N Γ β]

/-- Monotone nonincreasing property of `t ↦ (Γ - t) / √(psiBeta N Γ β t)`. -/
theorem sub_div_sqrt_psiBeta_antitone {N Γ β : ℝ} (hτ : tauBeta N Γ β < awgnDispersion N Γ) :
    Antitone (fun t : ℝ ↦ (Γ - t) / √(psiBeta N Γ β t)) := by
  intro t₁ t₂ hle
  dsimp only
  have h1 := psiBeta_pos hτ t₁
  have h2 := psiBeta_pos hτ t₂
  by_cases ht2 : t₂ ≤ Γ
  · have ht1 : t₁ ≤ Γ := hle.trans ht2
    rw [psiBeta_def, psiBeta_def, ite_eq_left ht1, ite_eq_left ht2]
    gcongr
  · by_cases ht1 : t₁ ≤ Γ
    · have hpos : 0 ≤ (Γ - t₁) / √(psiBeta N Γ β t₁) :=
        div_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hneg : (Γ - t₂) / √(psiBeta N Γ β t₂) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
      exact hneg.trans hpos
    · rw [psiBeta_def, psiBeta_def, ite_eq_right ht1, ite_eq_right ht2]
      gcongr

/-- Piecewise-constant variance envelope `φ(r)` switching across `r = 0`. -/
def phiBeta (N Γ β r : ℝ) : ℝ :=
  if r ≤ 0 then awgnDispersion N Γ - tauBeta N Γ β else awgnDispersion N Γ + tauBeta N Γ β

lemma phiBeta_def (N Γ β r : ℝ) :
    phiBeta N Γ β r =
      if r ≤ 0 then awgnDispersion N Γ - tauBeta N Γ β
      else awgnDispersion N Γ + tauBeta N Γ β := rfl

/-- Strict positivity of `phiBeta N Γ β r` when `tauBeta N Γ β < awgnDispersion N Γ`. -/
lemma phiBeta_pos {N Γ β : ℝ} (hτ : tauBeta N Γ β < awgnDispersion N Γ) (r : ℝ) :
    0 < phiBeta N Γ β r := by
  rw [phiBeta_def]; split_ifs <;> linarith [tauBeta_nonneg N Γ β]

private lemma sub_div_sqrt_psiBeta_le {N Γ β t : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β)
    (hτ : tauBeta N Γ β < awgnDispersion N Γ) (ht : t ∈ Ioc (Γ - β) (Γ + β)) (ht0 : 0 ≤ t) :
    (Γ - t) / √(psiBeta N Γ β t) ≤ (Γ - t) / √(awgnInfoVarianceAt N Γ (√t)) := by
  have hvar_eq : awgnInfoVarianceAt N Γ (√t) = (Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) := by
    rw [awgnInfoVarianceAt_eq hN hΓ, Real.sq_sqrt ht0]; ring
  have hbd := abs_le.mp (tauBeta_abs_le hN hΓ hβ ht)
  rw [← hvar_eq] at hbd
  have hvar_pos : 0 < awgnInfoVarianceAt N Γ (√t) := by linarith [hbd.1, sub_pos.mpr hτ]
  have hpsi_pos : 0 < psiBeta N Γ β t := psiBeta_pos hτ t
  by_cases hle : t ≤ Γ
  · have hle_var : awgnInfoVarianceAt N Γ (√t) ≤ psiBeta N Γ β t := by
      rw [psiBeta_def, ite_eq_left hle]; linarith [hbd.2]
    exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hvar_pos)
      (Real.sqrt_le_sqrt hle_var)
  · have hge_var : psiBeta N Γ β t ≤ awgnInfoVarianceAt N Γ (√t) := by
      rw [psiBeta_def, ite_eq_right hle]; linarith [hbd.1]
    rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
    exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hpsi_pos)
      (Real.sqrt_le_sqrt hge_var)

private lemma div_sqrt_phiBeta_le {N Γ β t r : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β)
    (hτ : tauBeta N Γ β < awgnDispersion N Γ) (ht : t ∈ Ioc (Γ - β) (Γ + β)) (ht0 : 0 ≤ t) :
    r / √(phiBeta N Γ β r) ≤ r / √(awgnInfoVarianceAt N Γ (√t)) := by
  have hvar_eq : awgnInfoVarianceAt N Γ (√t) = (Γ ^ 2 + 2 * N * t) / (2 * (N + Γ) ^ 2) := by
    rw [awgnInfoVarianceAt_eq hN hΓ, Real.sq_sqrt ht0]; ring
  have hbd := abs_le.mp (tauBeta_abs_le hN hΓ hβ ht)
  rw [← hvar_eq] at hbd
  have hvar_pos : 0 < awgnInfoVarianceAt N Γ (√t) := by linarith [hbd.1, sub_pos.mpr hτ]
  have hphi_pos : 0 < phiBeta N Γ β r := phiBeta_pos hτ r
  by_cases hr : r ≤ 0
  · have hle_var : phiBeta N Γ β r ≤ awgnInfoVarianceAt N Γ (√t) := by
      rw [phiBeta_def, ite_eq_left hr]; linarith [hbd.1]
    rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
    exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hphi_pos)
      (Real.sqrt_le_sqrt hle_var)
  · have hge_var : awgnInfoVarianceAt N Γ (√t) ≤ phiBeta N Γ β r := by
      rw [phiBeta_def, ite_eq_right hr]; linarith [hbd.2]
    exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hvar_pos)
      (Real.sqrt_le_sqrt hge_var)

private lemma memLp_two_centeredInfoDensityOne {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (u : ℝ) :
    MemLp (centeredInfoDensityOne N Γ u) 2 (awgnKernelOne N u) := by
  refine (memLp_two_iff_integrable_sq
    (measurable_centeredInfoDensityOne_right N Γ u).aestronglyMeasurable).mpr ?_
  refine ((integrable_const (1 : ℝ)).add
    (integrable_abs_cube_centeredInfoDensityOne hN hΓ u)).mono'
    ((measurable_centeredInfoDensityOne_right N Γ u).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |centeredInfoDensityOne N Γ u y| 1 with hle | hgt
  · have hsq : |centeredInfoDensityOne N Γ u y| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (centeredInfoDensityOne N Γ u y)]
    linarith [pow_nonneg (abs_nonneg (centeredInfoDensityOne N Γ u y)) 3]
  · have hcube : |centeredInfoDensityOne N Γ u y| ^ 2 ≤ |centeredInfoDensityOne N Γ u y| ^ 3 := by
      nlinarith [sq_nonneg (centeredInfoDensityOne N Γ u y)]
    linarith

private lemma memLp_two_centeredInfoSum (n : ℕ) {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    MemLp (centeredInfoSum n N Γ x) 2 (awgnVectorKernel n N x) := by
  rw [awgnVectorKernel_eq_map_pi, memLp_map_measure_iff
    (measurable_centeredInfoSum_right n N Γ x).aestronglyMeasurable
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable]
  have hcomp : centeredInfoSum n N Γ x ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ) =
      ∑ i : Fin n, fun z : Fin n → ℝ ↦ centeredInfoDensityOne N Γ (x i) (z i) := by
    funext z; simp [centeredInfoSum_def]
  rw [hcomp]
  refine Finset.sum_induction (fun i : Fin n ↦ fun z : Fin n → ℝ ↦
      centeredInfoDensityOne N Γ (x i) (z i))
    (fun f ↦ MemLp f 2 (Measure.pi fun j : Fin n ↦ awgnKernelOne N (x j)))
    (fun _ _ hf hg ↦ hf.add hg) (MemLp.zero) fun i _ ↦ ?_
  have hmp := measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i
  refine (memLp_map_measure_iff
    (measurable_centeredInfoDensityOne_right N Γ (x i)).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp ?_
  rw [hmp.map_eq]
  exact memLp_two_centeredInfoDensityOne hN hΓ (x i)

private lemma integral_centeredInfoSum (n : ℕ) {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, centeredInfoSum n N Γ x y ∂(awgnVectorKernel n N x) = 0 := by
  rw [awgnVectorKernel_eq_map_pi,
    integral_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable
      (measurable_centeredInfoSum_right n N Γ x).aestronglyMeasurable]
  have hcomp : (fun z : Fin n → ℝ ↦
        centeredInfoSum n N Γ x (MeasurableEquiv.toLp 2 (Fin n → ℝ) z)) =
      fun z ↦ ∑ i : Fin n, centeredInfoDensityOne N Γ (x i) (z i) := by
    funext z; simp [centeredInfoSum_def]
  rw [hcomp, integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i
    have hi := (integral_map (μ := Measure.pi fun j : Fin n ↦ awgnKernelOne N (x j))
      (φ := Function.eval i) (measurable_pi_apply i).aemeasurable
      (measurable_centeredInfoDensityOne_right N Γ (x i)).aestronglyMeasurable).symm
    rw [hi, hmp.map_eq]
    exact integral_centeredInfoDensityOne hN hΓ (x i)
  · intro i _
    exact ((measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i).integrable_comp
      (measurable_centeredInfoDensityOne_right N Γ (x i)).aestronglyMeasurable).mpr
      ((memLp_two_centeredInfoDensityOne hN hΓ (x i)).integrable one_le_two)

/-- **Uniform Chebyshev tail bound on `typicalInputLowSet n Γ β`**. -/
theorem measureReal_awgnVectorKernel_typicalInputLowSet_le {n : ℕ} (hn : 1 ≤ n) {N Γ β r : ℝ}
    (hN : 0 < N) (hΓ : 0 < Γ) (hβ : 0 < β)
    (hn_r : 2 * |r| / (awgnCapacityCostDeriv N Γ * β) ≤ √(n : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ typicalInputLowSet n Γ β) :
    (awgnVectorKernel n N x).real
        { y | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ x y } ≤
      (4 / ((n : ℝ) * awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2)) * awgnDispersion N Γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC'_pos : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hx_le : blockCost n x ≤ Γ - β := hx
  let c₁ : ℝ := (n : ℝ) * awgnCapacityCostDeriv N Γ * β / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hr_bd : √(n : ℝ) * |r| ≤ (n : ℝ) * awgnCapacityCostDeriv N Γ * β / 2 := by
    have h1 := (div_le_iff₀ (mul_pos hC'_pos hβ)).mp hn_r
    have h2 := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
    rw [← mul_assoc, show √(n : ℝ) * 2 * |r| = 2 * (√(n : ℝ) * |r|) by ring,
      show √(n : ℝ) * (√(n : ℝ) * (awgnCapacityCostDeriv N Γ * β)) =
        (√(n : ℝ) * √(n : ℝ)) * (awgnCapacityCostDeriv N Γ * β) by ring,
      Real.mul_self_sqrt hn_pos.le] at h2
    linarith
  have hc₁_le : c₁ ≤ (n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) + √(n : ℝ) * r := by
    have hr_neg : -(√(n : ℝ) * |r|) ≤ √(n : ℝ) * r := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le r) hsqrt_pos.le
    have hβ_le : β ≤ Γ - blockCost n x := by linarith
    have hmul : (n : ℝ) * awgnCapacityCostDeriv N Γ * β ≤
        (n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) :=
      mul_le_mul_of_nonneg_left hβ_le (mul_nonneg hn_pos.le hC'_pos.le)
    dsimp only [c₁]; linarith
  have hsub : { y | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ x y } ⊆
      { y | c₁ ≤ |centeredInfoSum n N Γ x y -
        ∫ y', centeredInfoSum n N Γ x y' ∂(awgnVectorKernel n N x)| } := by
    intro y hy
    rw [Set.mem_ofPred_eq] at hy ⊢
    rw [integral_centeredInfoSum n hN hΓ.le x, sub_zero]
    have hsum : (n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) + √(n : ℝ) * r <
        centeredInfoSum n N Γ x y := by
      rw [centeredInfoSum_eq_sub hn N Γ x y]; linarith
    exact (hc₁_le.trans_lt hsum).le.trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq (memLp_two_centeredInfoSum n hN hΓ.le x) hc₁_pos
  have hvar_eq := variance_centeredInfoSum_awgnVectorKernel hN hΓ.le x
  have hvar_le :
      Var[centeredInfoSum n N Γ x; awgnVectorKernel n N x] ≤ (n : ℝ) * awgnDispersion N Γ := by
    rw [hvar_eq, awgnDispersion_eq hN hΓ.le]
    have hxΓ : blockCost n x ≤ Γ := by linarith
    have hGN : 0 < Γ + N := add_pos hΓ hN
    calc ((n : ℝ) * Γ ^ 2 + 2 * N * (n : ℝ) * blockCost n x) / (2 * (Γ + N) ^ 2)
        ≤ ((n : ℝ) * Γ ^ 2 + 2 * N * (n : ℝ) * Γ) / (2 * (Γ + N) ^ 2) := by gcongr
      _ = (n : ℝ) * ((Γ ^ 2 + 2 * Γ * N) / (2 * (N + Γ) ^ 2)) := by field_simp [hGN.ne']; ring
  have hmono : (awgnVectorKernel n N x)
      { y | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ x y } ≤
      ENNReal.ofReal ((4 / ((n : ℝ) * awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2)) *
        awgnDispersion N Γ) := by
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    refine (div_le_div_of_nonneg_right hvar_le (sq_nonneg c₁)).trans_eq ?_
    dsimp only [c₁]; field_simp [hn_pos.ne', hC'_pos.ne', hβ.ne']; ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hVΓ_pos.le) hmono

/-- **Uniform Berry–Esseen tail bound on `typicalInputMidSet n Γ β`**. -/
theorem exists_berryEsseen_const_typicalInputMidSet {N Γ β : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (hβ : 0 < β) (hτ : tauBeta N Γ β < awgnDispersion N Γ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ typicalInputMidSet n Γ β →
        (awgnVectorKernel n N x).real
            { y | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ x y } ≤
          1 - cdf (gaussianReal 0 1)
            (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
                √(psiBeta N Γ β (blockCost n x)) +
              r / √(phiBeta N Γ β r)) + κ / √(n : ℝ) := by
  obtain ⟨C₃, hC₃_nn, hC₃⟩ :=
    exists_abs_cube_centeredInfoDensityOne_le hN hΓ (add_nonneg hΓ.le hβ.le)
  let v_low : ℝ := awgnDispersion N Γ - tauBeta N Γ β
  have hv_low_pos : 0 < v_low := sub_pos.mpr hτ
  let κ : ℝ := 27 * C₃ / (√v_low) ^ 3
  have hκ_nn : 0 ≤ κ := by positivity
  refine ⟨κ, hκ_nn, fun n hn r x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hx0 : 0 ≤ blockCost n x := blockCost_nonneg n x
  have hmid : blockCost n x ∈ Ioc (Γ - β) (Γ + β) := hx
  let a : ℝ := √(blockCost n x)
  have ha_sq : a ^ 2 = blockCost n x := Real.sq_sqrt hx0
  have ha_le : a ^ 2 ≤ Γ + β := ha_sq ▸ hmid.2
  have hvar_ge : v_low ≤ awgnInfoVarianceAt N Γ a := by
    have hbd := abs_le.mp (tauBeta_abs_le hN hΓ.le hβ.le hmid)
    rw [awgnInfoVarianceAt_eq hN hΓ.le a, ha_sq]
    linarith [show (Γ ^ 2 + 2 * blockCost n x * N) / (2 * (N + Γ) ^ 2) =
      (Γ ^ 2 + 2 * N * blockCost n x) / (2 * (N + Γ) ^ 2) by ring]
  let σ : ℝ := √(awgnInfoVarianceAt N Γ a)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (awgnInfoVarianceAt_pos hN hΓ a)
  have hbe := sSup_abs_measureReal_centeredInfoSum_awgnVectorKernel_sub_cdf_le hn hN hΓ x
  have hκ_bound : 27 * (∫ y, |centeredInfoDensityOne N Γ a y| ^ 3 ∂awgnKernelOne N a) /
      (σ ^ 3 * √(n : ℝ)) ≤ κ / √(n : ℝ) := by
    dsimp only [κ]
    have hden_le : (√v_low) ^ 3 * √(n : ℝ) ≤ σ ^ 3 * √(n : ℝ) := by
      gcongr; exact Real.sqrt_le_sqrt hvar_ge
    calc 27 * (∫ y, |centeredInfoDensityOne N Γ a y| ^ 3 ∂awgnKernelOne N a) /
          (σ ^ 3 * √(n : ℝ))
        ≤ 27 * C₃ / (σ ^ 3 * √(n : ℝ)) := by gcongr; exact hC₃ a ha_le
      _ ≤ 27 * C₃ / ((√v_low) ^ 3 * √(n : ℝ)) := by gcongr
      _ = (27 * C₃ / (√v_low) ^ 3) / √(n : ℝ) := by ring
  let t : ℝ := √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) / σ + r / σ
  have hbe_bdd : BddAbove (Set.range fun u : ℝ ↦
      |(awgnVectorKernel n N x).real { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ u } -
        cdf (gaussianReal 0 1) u|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    rw [abs_le]
    have hm_nn : 0 ≤ (awgnVectorKernel n N x).real
        { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ u } := measureReal_nonneg
    have hm_le : (awgnVectorKernel n N x).real
        { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ u } ≤ 1 := measureReal_le_one
    exact ⟨by linarith [cdf_le_one (gaussianReal 0 1) u],
      by linarith [cdf_nonneg (gaussianReal 0 1) u]⟩
  have hbe_t : |(awgnVectorKernel n N x).real
        { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ t } - cdf (gaussianReal 0 1) t| ≤
      κ / √(n : ℝ) :=
    (le_csSup hbe_bdd ⟨t, rfl⟩).trans (hbe.trans hκ_bound)
  have hevent_compl :
      { y | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ x y } =
        { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ t }ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [centeredInfoSum_eq_sub hn N Γ x y]
    have hpos_den : 0 < σ * √(n : ℝ) := mul_pos hσ_pos hsqrt_n_pos
    rw [lt_inv_mul_iff₀ hpos_den]
    have ht_mul : σ * √(n : ℝ) * t =
        (n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) + √(n : ℝ) * r := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc σ * √(n : ℝ) * t
          = √(n : ℝ) * (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) + r) := by
              dsimp only [t]; field_simp [hσ_pos.ne']
        _ = (n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) + √(n : ℝ) * r := by
              rw [mul_add, ← mul_assoc √(n : ℝ), ← mul_assoc √(n : ℝ), hsq]
    rw [ht_mul]; constructor <;> intro h <;> linarith
  have hmeas_le : MeasurableSet { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ t } :=
    measurableSet_le (measurable_const.mul (measurable_centeredInfoSum_right n N Γ x))
      measurable_const
  have hprob_eq : (awgnVectorKernel n N x).real
        { y | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ x y } =
      1 - (awgnVectorKernel n N x).real
        { y | (σ * √(n : ℝ))⁻¹ * centeredInfoSum n N Γ x y ≤ t } := by
    rw [hevent_compl, probReal_compl_eq_one_sub hmeas_le]
  have harg_le : √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
        √(psiBeta N Γ β (blockCost n x)) + r / √(phiBeta N Γ β r) ≤ t := by
    dsimp only [t]
    have h1 := sub_div_sqrt_psiBeta_le hN hΓ.le hβ.le hτ hmid hx0
    have h2 := div_sqrt_phiBeta_le hN hΓ.le hβ.le hτ hmid hx0 (r := r)
    have hC'_nn : 0 ≤ √(n : ℝ) * awgnCapacityCostDeriv N Γ :=
      mul_nonneg hsqrt_n_pos.le (awgnCapacityCostDeriv_pos (add_pos hΓ hN)).le
    have h1' : √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
          √(psiBeta N Γ β (blockCost n x)) ≤
        √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) / σ := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 hC'_nn
    exact add_le_add h1' h2
  have hcdf_mono : (cdf (gaussianReal 0 1))
        (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
          √(psiBeta N Γ β (blockCost n x)) + r / √(phiBeta N Γ β r)) ≤
      (cdf (gaussianReal 0 1)) t := monotone_cdf _ harg_le
  have hbe1 := (abs_le.mp hbe_t).1
  rw [hprob_eq]
  linarith

private lemma compProd_awgnVectorKernel_real_eq_integral (n : ℕ) (N : ℝ)
    (Pbar : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Pbar]
    {A : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    (Pbar ⊗ₘ awgnVectorKernel n N).real A =
      ∫ x, (awgnVectorKernel n N x).real (Prod.mk x ⁻¹' A) ∂Pbar := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (awgnVectorKernel n N x).real (Prod.mk x ⁻¹' A)
  have hf_meas : Measurable f := (Kernel.measurable_kernel_prodMk_left hA).ennreal_toReal
  have hf_int : Integrable f Pbar :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have h_enn : ENNReal.ofReal (∫ x, f x ∂Pbar) = (Pbar ⊗ₘ awgnVectorKernel n N) A := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ measureReal_nonneg),
      Measure.compProd_apply hA]
    refine lintegral_congr fun x ↦ ?_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h_real := congrArg ENNReal.toReal h_enn
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)] at h_real
  exact h_real.symm

/-- Combined joint-measure tail upper bound over $\mathcal{P}_{n,1}$,
$\mathcal{P}_{n,2}$, and $\mathcal{P}_{n,3}$. -/
theorem compProd_awgnVectorKernel_tail_le_integral_cdf {N Γ V β : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (hβ : 0 < β) (hτ : tauBeta N Γ β < awgnDispersion N Γ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℝ),
      2 * |r| / (awgnCapacityCostDeriv N Γ * β) ≤ √(n : ℝ) →
      ∀ Pbar : Measure (EuclideanSpace ℝ (Fin n)), IsMVCostInputDist n Γ V Pbar →
        (Pbar ⊗ₘ awgnVectorKernel n N).real
            { p | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r <
              awgnInfoDensity n N Γ p.1 p.2 } ≤
          1 + (4 * awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2) + V / β ^ 2) /
              (n : ℝ) + κ / √(n : ℝ) -
            ∫ x, cdf (gaussianReal 0 1)
              (√(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
                  √(psiBeta N Γ β (blockCost n x)) +
                r / √(phiBeta N Γ β r)) ∂Pbar := by
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  obtain ⟨κ, hκ_nn, hκ⟩ := exists_berryEsseen_const_typicalInputMidSet hN hΓ hβ hτ
  refine ⟨κ, hκ_nn, fun n hn r hn_r Pbar hPbar ↦ ?_⟩
  have hprob : IsProbabilityMeasure Pbar := hPbar.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set (E × E) :=
    { p | (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * r < awgnInfoDensity n N Γ p.1 p.2 }
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_awgnInfoDensity n N Γ)
  let f : E → ℝ := fun x ↦ (awgnVectorKernel n N x).real (Prod.mk x ⁻¹' A)
  have hf_meas : Measurable f := (Kernel.measurable_kernel_prodMk_left hA_meas).ennreal_toReal
  have hf_int : Integrable f Pbar :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  let u : E → ℝ := fun x ↦
    √(n : ℝ) * awgnCapacityCostDeriv N Γ * (Γ - blockCost n x) /
        √(psiBeta N Γ β (blockCost n x)) +
      r / √(phiBeta N Γ β r)
  have hu_meas : Measurable u :=
    ((measurable_const.mul (measurable_const.sub (measurable_blockCost n))).div
      (((measurable_psiBeta N Γ β).comp (measurable_blockCost n)).sqrt)).add measurable_const
  have hcdf_meas : Measurable (fun x : E ↦ (cdf (gaussianReal 0 1)) (u x)) :=
    (monotone_cdf (gaussianReal 0 1)).measurable.comp hu_meas
  have hcdf_int : Integrable (fun x : E ↦ (cdf (gaussianReal 0 1)) (u x)) Pbar :=
    Integrable.of_mem_Icc 0 1 hcdf_meas.aemeasurable
      (ae_of_all _ fun x ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  let g : E → ℝ := fun x ↦ 1 - (cdf (gaussianReal 0 1)) (u x)
  have hg_int : Integrable g Pbar := (integrable_const (1 : ℝ)).sub hcdf_int
  let P₁ := typicalInputLowSet n Γ β
  let P₂ := typicalInputMidSet n Γ β
  let P₃ := typicalInputHighSet n Γ β
  have hm1 := measurableSet_typicalInputLowSet n Γ β
  have hm2 := measurableSet_typicalInputMidSet n Γ β
  have hm3 := measurableSet_typicalInputHighSet n Γ β
  have hsplit : ∫ x, f x ∂Pbar =
      (∫ x in P₁, f x ∂Pbar) + (∫ x in P₂, f x ∂Pbar) + (∫ x in P₃, f x ∂Pbar) := by
    rw [← setIntegral_univ, ← typicalInput_union_eq_univ n Γ β,
      setIntegral_union (disjoint_typicalInputLowUnionMid_high n Γ hβ.le) hm3
        hf_int.integrableOn hf_int.integrableOn,
      setIntegral_union (disjoint_typicalInputLow_mid n Γ β) hm2
        hf_int.integrableOn hf_int.integrableOn]
  have hI1 : ∫ x in P₁, f x ∂Pbar ≤
      (4 * awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2)) / (n : ℝ) := by
    let c₁ := (4 / ((n : ℝ) * awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2)) * awgnDispersion N Γ
    have hc₁_nn : 0 ≤ c₁ := mul_nonneg (by positivity) hVΓ_pos.le
    calc ∫ x in P₁, f x ∂Pbar
        ≤ ∫ _ in P₁, c₁ ∂Pbar :=
          setIntegral_mono_on hf_int.integrableOn (integrable_const c₁).integrableOn hm1
            fun x hx ↦ measureReal_awgnVectorKernel_typicalInputLowSet_le hn hN hΓ hβ hn_r hx
      _ = Pbar.real P₁ * c₁ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * c₁ := mul_le_mul_of_nonneg_right measureReal_le_one hc₁_nn
      _ = (4 * awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2)) / (n : ℝ) := by
          dsimp only [c₁]; ring
  have hI3 : ∫ x in P₃, f x ∂Pbar ≤ (V / β ^ 2) / (n : ℝ) := by
    calc ∫ x in P₃, f x ∂Pbar
        ≤ ∫ _ in P₃, (1 : ℝ) ∂Pbar :=
          setIntegral_mono_on hf_int.integrableOn (integrable_const (1 : ℝ)).integrableOn hm3
            fun _ _ ↦ measureReal_le_one
      _ = Pbar.real P₃ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ V / ((n : ℝ) * β ^ 2) := measureReal_typicalInputHighSet_le hn hβ hPbar
      _ = (V / β ^ 2) / (n : ℝ) := by ring
  have hI2 : ∫ x in P₂, f x ∂Pbar ≤
      1 - (∫ x, (cdf (gaussianReal 0 1)) (u x) ∂Pbar) + κ / √(n : ℝ) := by
    have hpt : ∫ x in P₂, f x ∂Pbar ≤ ∫ x in P₂, (g x + κ / √(n : ℝ)) ∂Pbar :=
      setIntegral_mono_on hf_int.integrableOn (hg_int.add (integrable_const _)).integrableOn hm2
        fun x hx ↦ hκ n hn r x hx
    have hadd : ∫ x in P₂, (g x + κ / √(n : ℝ)) ∂Pbar =
        (∫ x in P₂, g x ∂Pbar) + Pbar.real P₂ * (κ / √(n : ℝ)) := by
      rw [integral_add hg_int.integrableOn (integrable_const _).integrableOn,
        setIntegral_const, smul_eq_mul]
    have hg_le : ∫ x in P₂, g x ∂Pbar ≤ ∫ x, g x ∂Pbar :=
      setIntegral_le_integral hg_int (ae_of_all Pbar fun x ↦ sub_nonneg.mpr (cdf_le_one _ _))
    have hg_eq : ∫ x, g x ∂Pbar = 1 - ∫ x, (cdf (gaussianReal 0 1)) (u x) ∂Pbar := by
      dsimp only [g]
      rw [integral_sub (integrable_const _) hcdf_int, integral_const, probReal_univ, one_smul]
    have hκ_term : Pbar.real P₂ * (κ / √(n : ℝ)) ≤ κ / √(n : ℝ) :=
      mul_le_of_le_one_left (div_nonneg hκ_nn (Real.sqrt_nonneg _)) measureReal_le_one
    linarith
  rw [compProd_awgnVectorKernel_real_eq_integral n N Pbar hA_meas, hsplit]
  have hsum : (4 * awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2)) / (n : ℝ) +
      (V / β ^ 2) / (n : ℝ) =
      (4 * awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * β ^ 2) + V / β ^ 2) / (n : ℝ) := by
    ring
  linarith

end TailBounds

end Papers.arxiv_2501_10953
