/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.OscillationIntegral

/-!
# Proposition 3.1: Intrinsic Oscillation Dichotomy (`\label{pr3.1}`)

This module completes Section 3.8 (`\label{eq3.27}`--`\label{eq3.28}` and Proposition 3.1
`\label{pr3.1}`, `\label{eq3.2}`--`\label{eq3.3}`) of Savchenko--Skrypnik--Yevgenieva
(`arXiv:2505.03381`), combining `essSupOn_shiftedInvW1p_half_le` (`\label{eq3.25}`) and
`integral_shiftedInvW1p_le_theta` (`\label{eq3.26}`) with the measure dichotomy
`unitCube_measure_dichotomy` (`\label{eq3.8}`--`\label{eq3.9}`).

## Main declarations

* `oscillationDichotomy` (`\label{pr3.1}`, `\label{eq3.2}`--`\label{eq3.3}`).

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.8 (`\label{pr3.1}`, `\label{eq3.2}`--`\label{eq3.3}`,
    `\label{eq3.27}`--`\label{eq3.28}`): `oscillationDichotomy`.

## Formalization notes

See `Papers/arxiv-2505.03381/Errata.lean`: Proposition 3.1 does not require the standing bound
`ω < 2 M` (for `ω > max 1 (4 * M)`, `essOscOn V u ≤ 2 M < ω / 2 ≤ β ω` holds unconditionally),
which enables the Section 4 iteration when `ω_n` may exceed `2 M`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Section 3.8: Proof of Proposition 3.1 -/

section Proposition31

private lemma ae_nonneg_anisotropicRescaleMinus_of_le (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {u : W1p (volume : Measure E) Ω 1} {M : ℝ}
    (hM : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value u y| ≤ M) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) x := by
  have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hM
  have hup : ∃ b : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      W1p.value u y ≤ b := ⟨M, hMV.mono fun _ hy ↦ (abs_le.1 hy).2⟩
  have hlo : ∃ a : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      a ≤ W1p.value u y := ⟨-M, hMV.mono fun _ hy ↦ (abs_le.1 hy).1⟩
  have hsub := ae_comp_anisotropicRescaleMap hN p hω x₀ hρ (ae_mem_Icc_essInf_essSup hup hlo)
  filter_upwards [value_anisotropicRescaleMinus_ae hN p ω hω x₀ ρ hρ hVΩ u, hsub] with x hx hmem
  rw [hx]
  exact div_nonneg (sub_nonneg.2 hmem.1) hω.le

private lemma ae_nonneg_anisotropicRescalePlus_of_le (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {u : W1p (volume : Measure E) Ω 1} {M : ℝ}
    (hM : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value u y| ≤ M) :
    ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) x := by
  have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hM
  have hup : ∃ b : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      W1p.value u y ≤ b := ⟨M, hMV.mono fun _ hy ↦ (abs_le.1 hy).2⟩
  have hlo : ∃ a : ℝ, ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ ρ : Set E),
      a ≤ W1p.value u y := ⟨-M, hMV.mono fun _ hy ↦ (abs_le.1 hy).1⟩
  have hsub := ae_comp_anisotropicRescaleMap hN p hω x₀ hρ (ae_mem_Icc_essInf_essSup hup hlo)
  filter_upwards [value_anisotropicRescalePlus_ae hN p ω hω x₀ ρ hρ hVΩ u, hsub] with x hx hmem
  rw [hx]
  exact div_nonneg (sub_nonneg.2 hmem.2) hω.le

private lemma essSupOn_shiftedInv_le_oscConstC (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ M : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : MemAnisotropicW1p Ω p u) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {s : ℝ} (hs : s = 1 ∨ s = -1) (μ : ℝ)
    (hw_sol : IsWeakSolution (openCube (0 : Fin N → ℝ) 1)
      (anisotropicRescaleCoeff hN a p ω x₀ ρ s) p
      (anisotropicRescaleSource hN p ω x₀ ρ s f)
      (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u))
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) x)
    (hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) x ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ 1) (hρω : ρ ≤ ω) (hθω : θ ≤ ω)
    (hωM : ω ≤ max 1 (4 * M))
    (hzero : (1 / 2 : ℝ≥0∞) * volume (openCube (0 : Fin N → ℝ) 1 : Set E) ≤
      volume {x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) |
        W1p.value (shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg) x = 0})
    (hθ_eq : θ = anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ)
    (htop_pow : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤) :
    essSupOn (openCube (0 : Fin N → ℝ) (1 / 2) : Set E)
        (W1p.value (shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg)) ≤
      oscConstC hN p K₁ K₂ M := by
  have hp := ha.exponents
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  have hN2 : 2 ≤ N := hp.two_le_dim
  have hlam := oscLam_pos hN hp
  have hdec_pos := kmDecayExp_pos hN hp hlam.le
  have htop_wolff : supCubeWolffPotential Ω f (2 * ρ) < ⊤ := by
    refine lt_of_le_of_lt ?_ htop_pow.lt_top
    rw [anisotropicThetaPow_def]; exact le_add_self.trans le_self_add
  let lam := oscLam hN p
  let γ := kmConst hN p K₁ K₂ M lam
  let c₀ := kmStepRatio hN p lam
  let γ₁ := kmGamma1 hN p lam
  let γ₀ := oscGamma0 hN p
  let v := shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg
  have hsup := essSupOn_shiftedInvW1p_half_le hN ha hf hω x₀ hρ hVΩ hs μ hw_sol hw_nonneg
    hw_le_one hθ hθ_le hρω hθω hωM htop_wolff
  have hint := integral_shiftedInvW1p_le_theta hN hp M hu hω x₀ hρ hVΩ hs μ hw_nonneg hθ
    hθ_le hρω hθω hωM hzero htop_pow
  rw [← hθ_eq] at hint
  have hγ₀_ge1 : γ₁ + (1 + lam) * (pMax hN p - 1) + (N : ℝ) / pMin hN p ≤ γ₀ := by
    dsimp only [γ₀, lam, γ₁]
    rw [oscGamma0_def]
    exact le_max_left _ _
  have hγ₀_ge2 : (γ₁ + (N : ℝ)) / ((N : ℝ) - 1) ≤ γ₀ := by
    dsimp only [γ₀, lam, γ₁]
    rw [oscGamma0_def]
    exact le_max_right _ _
  have hγ₀_ne : γ₀ ≠ 0 := (one_pos.trans (one_lt_oscGamma0 hN hp)).ne'
  have hI_comb : θ ^ (-γ₁) * ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
        W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) ≤
      oscIntegralConst hN p M := by
    have hmul := mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hθ.le (-γ₁))
    have hθ_pow : θ ^ (-γ₁) * (oscIntegralConst hN p M *
          θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) * θ ^ γ₀) =
        oscIntegralConst hN p M *
          θ ^ (γ₀ - (γ₁ + (1 + lam) * (pMax hN p - 1) + (N : ℝ) / pMin hN p)) := by
      rw [show oscIntegralConst hN p M *
            θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) * θ ^ γ₀ =
          oscIntegralConst hN p M *
            (θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) * θ ^ γ₀) by ring,
        mul_left_comm, ← Real.rpow_add hθ, ← Real.rpow_add hθ]
      congr 2; ring
    have hθ_sub_le : θ ^ (γ₀ - (γ₁ + (1 + lam) * (pMax hN p - 1) + (N : ℝ) / pMin hN p)) ≤ 1 :=
      Real.rpow_le_one hθ.le hθ_le (sub_nonneg.2 hγ₀_ge1)
    calc θ ^ (-γ₁) * ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
          W1p.value v x ^ ((1 + lam) * (pMax hN p - 1))
        ≤ θ ^ (-γ₁) * (oscIntegralConst hN p M *
            θ ^ (-(1 + lam) * (pMax hN p - 1) - (N : ℝ) / pMin hN p) * θ ^ γ₀) := hmul
      _ = oscIntegralConst hN p M *
            θ ^ (γ₀ - (γ₁ + (1 + lam) * (pMax hN p - 1) + (N : ℝ) / pMin hN p)) := hθ_pow
      _ ≤ oscIntegralConst hN p M * 1 :=
          mul_le_mul_of_nonneg_left hθ_sub_le (oscIntegralConst_nonneg hN p M)
      _ = oscIntegralConst hN p M := mul_one _
  have hI_nonneg : 0 ≤ θ ^ (-γ₁) * ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) := by
    have hv_nn : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
        0 ≤ W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) := by
      filter_upwards [value_shiftedInvW1p_ae (div_pos hθ (hθ.trans_le hθω)) hw_nonneg] with x hx
      rw [hx]; exact Real.rpow_nonneg (shiftedInvVal_nonneg _ _) _
    exact mul_nonneg (Real.rpow_nonneg hθ.le _) (integral_nonneg_of_ae hv_nn)
  have hI_rpow : (θ ^ (-γ₁) * ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
        W1p.value v x ^ ((1 + lam) * (pMax hN p - 1))) ^ (1 / kmDecayExp hN p lam) ≤
      oscIntegralConst hN p M ^ (1 / kmDecayExp hN p lam) :=
    Real.rpow_le_rpow hI_nonneg hI_comb (one_div_nonneg.2 hdec_pos.le)
  have hwolf_le : (supCubeWolffPotential Ω f (2 * ρ)).toReal ≤ θ ^ γ₀ := by
    rw [hθ_eq]; exact toReal_supCubeWolffPotential_le_anisotropicTheta_rpow hγ₀_ne x₀ htop_pow
  have hW_term : oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) *
        (supCubeWolffPotential Ω f (2 * ρ)).toReal ≤ oscSupWolffConst hN p K₁ K₂ M := by
    have h1 := mul_le_mul_of_nonneg_left hwolf_le
      (mul_nonneg (oscSupWolffConst_nonneg hN p K₁ K₂ M)
        (Real.rpow_nonneg hθ.le (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1))))
    have hpow : θ ^ (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) * θ ^ γ₀ =
        θ ^ (γ₀ - (γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) := by
      rw [← Real.rpow_add hθ]; congr 1; ring
    have hle1 : θ ^ (γ₀ - (γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) ≤ 1 :=
      Real.rpow_le_one hθ.le hθ_le (sub_nonneg.2 hγ₀_ge2)
    calc oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) *
          (supCubeWolffPotential Ω f (2 * ρ)).toReal
        ≤ oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) * θ ^ γ₀ := h1
      _ = oscSupWolffConst hN p K₁ K₂ M * (θ ^ (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) * θ ^ γ₀) := by
          ring
      _ = oscSupWolffConst hN p K₁ K₂ M * θ ^ (γ₀ - (γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) := by
          rw [hpow]
      _ ≤ oscSupWolffConst hN p K₁ K₂ M * 1 :=
          mul_le_mul_of_nonneg_left hle1 (oscSupWolffConst_nonneg hN p K₁ K₂ M)
      _ = oscSupWolffConst hN p K₁ K₂ M := mul_one _
  have hs1_nn : 0 ≤ oscSupPrefac hN p K₁ K₂ M := (oscSupPrefac_pos hN hp hK₁ hK₂ M).le
  have hcomb : 1 + 2 * c₀ + 2 * γ + oscSupPrefac hN p K₁ K₂ M *
        (θ ^ (-γ₁) * ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
          W1p.value v x ^ ((1 + lam) * (pMax hN p - 1))) ^ (1 / kmDecayExp hN p lam) +
      oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(γ₁ + (N : ℝ)) / ((N : ℝ) - 1)) *
        (supCubeWolffPotential Ω f (2 * ρ)).toReal ≤ oscConstC hN p K₁ K₂ M := by
    rw [oscConstC_def]
    gcongr
  exact hsup.trans hcomb

private lemma anisotropicBox_half_subset_rescaleMap_half (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) ⊆
      anisotropicRescaleMap hN p ω x₀ ρ '' (openCube (0 : Fin N → ℝ) (1 / 2) : Set E) := by
  intro y hy
  refine ⟨anisotropicRescaleInv hN p ω x₀ ρ y, ?_,
    anisotropicRescaleMap_comp_inv hN p hω x₀ hρ y⟩
  refine (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).2 fun i ↦ ?_
  have hyi := (mem_anisotropicBox_iff hN).1 hy i
  have hdi_pos := anisotropicBoxHalfSide_pos hN p hω hρ i
  have hexp_ge1 : 1 ≤ pMax hN p / p i :=
    (one_le_div (hp.pos i)).2 (le_pMax hN hp.monotone i)
  have hpow2 : (2 : ℝ) ^ (pMax hN p / p i) ≥ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge1
  have hbox_half : (ρ / 2) ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i) ≤
      (1 / 2 : ℝ) * anisotropicBoxHalfSide hN p ω ρ i := by
    rw [anisotropicBoxHalfSide_def, Real.div_rpow hρ.le zero_le_two]
    calc ρ ^ (pMax hN p / p i) / (2 : ℝ) ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)
        ≤ ρ ^ (pMax hN p / p i) / 2 / ω ^ ((pMax hN p - p i) / p i) := by
          gcongr
      _ = (1 / 2 : ℝ) * (ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)) := by ring
  change |anisotropicRescaleInv hN p ω x₀ ρ y i - 0| < 1 / 2
  rw [sub_zero, anisotropicRescaleInv_apply, abs_mul, abs_of_pos (inv_pos.2 hdi_pos),
    ← div_eq_inv_mul, div_lt_iff₀ hdi_pos]
  exact hyi.trans_le (hbox_half.trans_eq (mul_comm _ _).symm |>.trans_eq (mul_comm _ _))

private lemma ae_comp_rescaleMap_half (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) {Q : E → Prop}
    (hQ : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) (1 / 2) : Set E), Q x) :
    ∀ᵐ y ∂(volume : Measure E).restrict (anisotropicBox hN p ω x₀ (ρ / 2) : Set E),
      Q (anisotropicRescaleInv hN p ω x₀ ρ y) := by
  have hc : 0 < ∏ i : Fin N, (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.2 (anisotropicBoxHalfSide_pos hN p hω hρ i)
  have hmaps : MapsTo (anisotropicRescaleInv hN p ω x₀ ρ)
      (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) (openCube (0 : Fin N → ℝ) (1 / 2) : Set E) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := anisotropicBox_half_subset_rescaleMap_half hN hp hω x₀ hρ hy
    rwa [← hxy, anisotropicRescaleInv_comp_map hN p hω x₀ hρ]
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
    (anisotropicBox hN p ω x₀ (ρ / 2)).isOpen
    (fun y _ ↦
      (hasFDerivAt_anisotropicRescaleInv hN p ω x₀ ρ y).differentiableAt.differentiableWithinAt)
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.injective.injOn
    hmaps hc fun y _ ↦ by
      change ∏ i, (anisotropicBoxHalfSide hN p ω ρ i)⁻¹ ≤
        |(fderiv ℝ (anisotropicRescaleInv hN p ω x₀ ρ) y).det|
      rw [fderiv_anisotropicRescaleInv, det_diagScale, abs_of_pos hc]
  exact ae_comp_of_map_absolutelyContinuous
    (anisotropicRescaleHomeomorph hN p hω x₀ hρ).symm.continuous.aemeasurable
    (Measure.absolutelyContinuous_of_le_smul hmap) hQ

private lemma shiftedInv_le_const_imp {α C x : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hv : shiftedInvVal α x ≤ C) : (1 : ℝ) / (C + 4) - α ≤ x := by
  rw [shiftedInvVal_def] at hv
  have h1 : (x + α)⁻¹ - 4 ≤ C := (le_max_left _ _).trans hv
  have hpos : 0 < x + α := by linarith
  have hC4 : 0 < C + 4 := by linarith
  have h2 : (x + α)⁻¹ ≤ C + 4 := by linarith
  have h3 : (C + 4)⁻¹ ≤ x + α := (inv_le_comm₀ hpos hC4).1 h2
  linarith [one_div (C + 4)]

private lemma essOscOn_half_le_of_minus (hN : 1 ≤ N) {Ω : Opens E} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {K₁ K₂ M : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {u : W1p (volume : Measure E) Ω 1} {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {θ : ℝ} (hθ : 0 < θ) (hθω : θ ≤ ω)
    (hM : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value u y| ≤ M)
    (hCstar : oscConstStar hN p K₁ K₂ M * θ ≤ ω)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) x)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω)
    (hsup : essSupOn (openCube (0 : Fin N → ℝ) (1 / 2) : Set E)
        (W1p.value (shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg)) ≤
      oscConstC hN p K₁ K₂ M) :
    essOscOn (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) (W1p.value u) ≤
      oscBeta hN p K₁ K₂ M * ω := by
  let V := (anisotropicBox hN p ω x₀ ρ : Set E)
  let V2 := (anisotropicBox hN p ω x₀ (ρ / 2) : Set E)
  let B_half : Set E := openCube (0 : Fin N → ℝ) (1 / 2)
  let B₁ : Set E := openCube (0 : Fin N → ℝ) 1
  let α : ℝ := θ / ω
  have hα_pos : 0 < α := div_pos hθ (hθ.trans_le hθω)
  let C := oscConstC hN p K₁ K₂ M
  have hC_pos : 0 < C := oscConstC_pos hN hp hK₁ hK₂ M
  let w := anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u
  let v := shiftedInvW1p hα_pos hw_nonneg
  have hBh_sub_B1 : B_half ⊆ B₁ := by
    dsimp only [B_half, B₁]
    rw [openCube_def, openCube_def]; exact preimage_mono (Metric.ball_subset_ball (by norm_num))
  have hv_le_C : ∀ᵐ x ∂(volume : Measure E).restrict B_half, W1p.value v x ≤ C := by
    have hlow : ∃ a : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict B_half, a ≤ W1p.value v x := by
      refine ⟨0, ae_restrict_of_ae_restrict_of_subset hBh_sub_B1 ?_⟩
      filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg] with x hx
      rw [hx]; exact shiftedInvVal_nonneg _ _
    have hup : ∃ b : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict B_half, W1p.value v x ≤ b := by
      refine ⟨α⁻¹, ae_restrict_of_ae_restrict_of_subset hBh_sub_B1 ?_⟩
      filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg, hw_nonneg] with x hx hwn
      rw [hx]; exact shiftedInvVal_le hα_pos hwn
    have hae := ae_mem_Icc_essInf_essSup hup hlow
    exact hae.mono fun x hx ↦ hx.2.trans hsup
  have hw_low : ∀ᵐ x ∂(volume : Measure E).restrict B_half, 1 / (C + 4) - α ≤ W1p.value w x := by
    filter_upwards [hv_le_C, ae_restrict_of_ae_restrict_of_subset hBh_sub_B1
        (value_shiftedInvW1p_ae hα_pos hw_nonneg),
      ae_restrict_of_ae_restrict_of_subset hBh_sub_B1 hw_nonneg] with x hvc hveq hwn
    rw [hveq] at hvc
    exact shiftedInv_le_const_imp hα_pos hC_pos.le hwn hvc
  have hu_comp : ∀ᵐ y ∂(volume : Measure E).restrict V2,
      W1p.value w (anisotropicRescaleInv hN p ω x₀ ρ y) =
        (W1p.value u y - essInfOn V (W1p.value u)) / ω := by
    have hval := ae_comp_rescaleMap_half hN hp hω x₀ hρ
      (ae_restrict_of_ae_restrict_of_subset hBh_sub_B1
        (value_anisotropicRescaleMinus_ae hN p ω hω x₀ ρ hρ hVΩ u))
    refine hval.mono fun y hy ↦ ?_
    dsimp only at hy
    rw [hy, anisotropicRescaleMap_comp_inv hN p hω x₀ hρ y]
  have hV2_sub_V : V2 ⊆ V :=
    anisotropicBox_mono_radius hN hp hω.le x₀ (half_pos hρ).le (by linarith)
  have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hM
  have hu_bdd_V : ∀ᵐ y ∂(volume : Measure E).restrict V,
      W1p.value u y ∈ Set.Icc (essInfOn V (W1p.value u)) (essSupOn V (W1p.value u)) :=
    ae_mem_Icc_essInf_essSup ⟨M, hMV.mono fun _ hy ↦ (abs_le.1 hy).2⟩
      ⟨-M, hMV.mono fun _ hy ↦ (abs_le.1 hy).1⟩
  have hV2_ne : volume V2 ≠ 0 := (volume_anisotropicBox_pos hN p hω x₀ (half_pos hρ)).ne'
  have htheta_le : θ ≤ ω / (2 * (C + 4)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [oscConstStar_def] at hCstar
    dsimp only [C]
    linarith
  have hα_le : α ≤ 1 / (2 * (C + 4)) := by
    dsimp only [α]
    rw [div_le_iff₀ hω]
    exact htheta_le.trans_eq (by ring)
  have hgap : (1 : ℝ) / (2 * (C + 4)) * ω ≤ (1 / (C + 4) - α) * ω := by
    have h1 : (1 : ℝ) / (2 * (C + 4)) ≤ 1 / (C + 4) - α := by
      have he : (1 : ℝ) / (C + 4) - 1 / (2 * (C + 4)) = 1 / (2 * (C + 4)) := by
        have hC4 : C + 4 ≠ 0 := by linarith
        field_simp [hC4]; ring
      linarith
    exact mul_le_mul_of_nonneg_right h1 hω.le
  have hmem_Icc : ∀ᵐ y ∂(volume : Measure E).restrict V2,
      W1p.value u y ∈ Set.Icc (essInfOn V (W1p.value u) + (1 / (2 * (C + 4))) * ω)
        (essSupOn V (W1p.value u)) := by
    filter_upwards [ae_comp_rescaleMap_half hN hp hω x₀ hρ hw_low, hu_comp,
      ae_restrict_of_ae_restrict_of_subset hV2_sub_V hu_bdd_V] with y h1 h2 h3
    rw [h2, le_div_iff₀ hω] at h1
    exact ⟨by linarith, h3.2⟩
  refine (essOscOn_le_of_ae_mem_Icc hV2_ne hmem_Icc).trans ?_
  have hosc' : essSupOn V (W1p.value u) - essInfOn V (W1p.value u) ≤ ω := by
    rwa [← essOscOn_def]
  have hbeta : 1 - 1 / (2 * (C + 4)) = oscBeta hN p K₁ K₂ M := (oscBeta_def hN p K₁ K₂ M).symm
  calc essSupOn V (W1p.value u) - (essInfOn V (W1p.value u) + 1 / (2 * (C + 4)) * ω)
      = (essSupOn V (W1p.value u) - essInfOn V (W1p.value u)) - 1 / (2 * (C + 4)) * ω := by ring
    _ ≤ ω - 1 / (2 * (C + 4)) * ω := by linarith
    _ = (1 - 1 / (2 * (C + 4))) * ω := by ring
    _ = oscBeta hN p K₁ K₂ M * ω := by rw [hbeta]

private lemma essOscOn_half_le_of_plus (hN : 1 ≤ N) {Ω : Opens E} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {K₁ K₂ M : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    {u : W1p (volume : Measure E) Ω 1} {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {θ : ℝ} (hθ : 0 < θ) (hθω : θ ≤ ω)
    (hM : ∀ᵐ y ∂(volume : Measure E).restrict (Ω : Set E), |W1p.value u y| ≤ M)
    (hCstar : oscConstStar hN p K₁ K₂ M * θ ≤ ω)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) x)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω)
    (hsup : essSupOn (openCube (0 : Fin N → ℝ) (1 / 2) : Set E)
        (W1p.value (shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg)) ≤
      oscConstC hN p K₁ K₂ M) :
    essOscOn (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) (W1p.value u) ≤
      oscBeta hN p K₁ K₂ M * ω := by
  let V := (anisotropicBox hN p ω x₀ ρ : Set E)
  let V2 := (anisotropicBox hN p ω x₀ (ρ / 2) : Set E)
  let B_half : Set E := openCube (0 : Fin N → ℝ) (1 / 2)
  let B₁ : Set E := openCube (0 : Fin N → ℝ) 1
  let α : ℝ := θ / ω
  have hα_pos : 0 < α := div_pos hθ (hθ.trans_le hθω)
  let C := oscConstC hN p K₁ K₂ M
  have hC_pos : 0 < C := oscConstC_pos hN hp hK₁ hK₂ M
  let w := anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u
  let v := shiftedInvW1p hα_pos hw_nonneg
  have hBh_sub_B1 : B_half ⊆ B₁ := by
    dsimp only [B_half, B₁]
    rw [openCube_def, openCube_def]; exact preimage_mono (Metric.ball_subset_ball (by norm_num))
  have hv_le_C : ∀ᵐ x ∂(volume : Measure E).restrict B_half, W1p.value v x ≤ C := by
    have hlow : ∃ a : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict B_half, a ≤ W1p.value v x := by
      refine ⟨0, ae_restrict_of_ae_restrict_of_subset hBh_sub_B1 ?_⟩
      filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg] with x hx
      rw [hx]; exact shiftedInvVal_nonneg _ _
    have hup : ∃ b : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict B_half, W1p.value v x ≤ b := by
      refine ⟨α⁻¹, ae_restrict_of_ae_restrict_of_subset hBh_sub_B1 ?_⟩
      filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg, hw_nonneg] with x hx hwn
      rw [hx]; exact shiftedInvVal_le hα_pos hwn
    have hae := ae_mem_Icc_essInf_essSup hup hlow
    exact hae.mono fun x hx ↦ hx.2.trans hsup
  have hw_low : ∀ᵐ x ∂(volume : Measure E).restrict B_half, 1 / (C + 4) - α ≤ W1p.value w x := by
    filter_upwards [hv_le_C, ae_restrict_of_ae_restrict_of_subset hBh_sub_B1
        (value_shiftedInvW1p_ae hα_pos hw_nonneg),
      ae_restrict_of_ae_restrict_of_subset hBh_sub_B1 hw_nonneg] with x hvc hveq hwn
    rw [hveq] at hvc
    exact shiftedInv_le_const_imp hα_pos hC_pos.le hwn hvc
  have hu_comp : ∀ᵐ y ∂(volume : Measure E).restrict V2,
      W1p.value w (anisotropicRescaleInv hN p ω x₀ ρ y) =
        (essSupOn V (W1p.value u) - W1p.value u y) / ω := by
    have hval := ae_comp_rescaleMap_half hN hp hω x₀ hρ
      (ae_restrict_of_ae_restrict_of_subset hBh_sub_B1
        (value_anisotropicRescalePlus_ae hN p ω hω x₀ ρ hρ hVΩ u))
    refine hval.mono fun y hy ↦ ?_
    dsimp only at hy
    rw [hy, anisotropicRescaleMap_comp_inv hN p hω x₀ hρ y]
  have hV2_sub_V : V2 ⊆ V :=
    anisotropicBox_mono_radius hN hp hω.le x₀ (half_pos hρ).le (by linarith)
  have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hM
  have hu_bdd_V : ∀ᵐ y ∂(volume : Measure E).restrict V,
      W1p.value u y ∈ Set.Icc (essInfOn V (W1p.value u)) (essSupOn V (W1p.value u)) :=
    ae_mem_Icc_essInf_essSup ⟨M, hMV.mono fun _ hy ↦ (abs_le.1 hy).2⟩
      ⟨-M, hMV.mono fun _ hy ↦ (abs_le.1 hy).1⟩
  have hV2_ne : volume V2 ≠ 0 := (volume_anisotropicBox_pos hN p hω x₀ (half_pos hρ)).ne'
  have htheta_le : θ ≤ ω / (2 * (C + 4)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [oscConstStar_def] at hCstar
    dsimp only [C]
    linarith
  have hα_le : α ≤ 1 / (2 * (C + 4)) := by
    dsimp only [α]
    rw [div_le_iff₀ hω]
    exact htheta_le.trans_eq (by ring)
  have hgap : (1 : ℝ) / (2 * (C + 4)) * ω ≤ (1 / (C + 4) - α) * ω := by
    have h1 : (1 : ℝ) / (2 * (C + 4)) ≤ 1 / (C + 4) - α := by
      have he : (1 : ℝ) / (C + 4) - 1 / (2 * (C + 4)) = 1 / (2 * (C + 4)) := by
        have hC4 : C + 4 ≠ 0 := by linarith
        field_simp [hC4]; ring
      linarith
    exact mul_le_mul_of_nonneg_right h1 hω.le
  have hmem_Icc : ∀ᵐ y ∂(volume : Measure E).restrict V2,
      W1p.value u y ∈ Set.Icc (essInfOn V (W1p.value u))
        (essSupOn V (W1p.value u) - (1 / (2 * (C + 4))) * ω) := by
    filter_upwards [ae_comp_rescaleMap_half hN hp hω x₀ hρ hw_low, hu_comp,
      ae_restrict_of_ae_restrict_of_subset hV2_sub_V hu_bdd_V] with y h1 h2 h3
    rw [h2, le_div_iff₀ hω] at h1
    exact ⟨h3.1, by linarith⟩
  refine (essOscOn_le_of_ae_mem_Icc hV2_ne hmem_Icc).trans ?_
  have hosc' : essSupOn V (W1p.value u) - essInfOn V (W1p.value u) ≤ ω := by
    rwa [← essOscOn_def]
  have hbeta : 1 - 1 / (2 * (C + 4)) = oscBeta hN p K₁ K₂ M := (oscBeta_def hN p K₁ K₂ M).symm
  calc essSupOn V (W1p.value u) - 1 / (2 * (C + 4)) * ω - essInfOn V (W1p.value u)
      = (essSupOn V (W1p.value u) - essInfOn V (W1p.value u)) - 1 / (2 * (C + 4)) * ω := by ring
    _ ≤ ω - 1 / (2 * (C + 4)) * ω := by linarith
    _ = (1 - 1 / (2 * (C + 4))) * ω := by ring
    _ = oscBeta hN p K₁ K₂ M * ω := by rw [hbeta]

/-- **Proposition 3.1 (`\label{pr3.1}`, `\label{eq3.2}`--`\label{eq3.3}`).**
For any bounded weak solution `hu : IsBoundedWeakSolution Ω a p M f u` (`ha`, `hf`), point
`x₀ : E`, radius `ρ > 0`, and scale `ω > 0` satisfying `anisotropicBox hN p ω x₀ ρ ≤ Ω`,
`anisotropicThetaPow Ω f p u x₀ ρ ≤ 1`, and `essOscOn (anisotropicBox hN p ω x₀ ρ) u ≤ ω`:
either `ω ≤ oscConstStar ... * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ` (`\label{eq3.2}`),
or `essOscOn (anisotropicBox hN p ω x₀ (ρ / 2)) u ≤ oscBeta ... * ω` (`\label{eq3.3}`). -/
theorem oscillationDichotomy (hN : 1 ≤ N) {Ω : Opens E} {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {K₁ K₂ M : ℝ} (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) (x₀ : E) {ρ ω : ℝ} (hρ : 0 < ρ) (hω : 0 < ω)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    (htheta : anisotropicThetaPow Ω f p u x₀ ρ ≤ 1)
    (hosc : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω) :
    ω ≤ oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ ∨
      essOscOn (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) (W1p.value u) ≤
        oscBeta hN p K₁ K₂ M * ω := by
  have hp := ha.exponents
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  let β := oscBeta hN p K₁ K₂ M
  let Cstar := oscConstStar hN p K₁ K₂ M
  let γ₀ := oscGamma0 hN p
  let θ := anisotropicTheta Ω f p u γ₀ x₀ ρ
  by_cases hCstar : ω ≤ Cstar * θ
  · exact Or.inl hCstar
  · right
    push Not at hCstar
    have hV2_sub : (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) ⊆
        (anisotropicBox hN p ω x₀ ρ : Set E) :=
      anisotropicBox_mono_radius hN hp hω.le x₀ (half_pos hρ).le (by linarith)
    have hV2_ne : volume (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) ≠ 0 :=
      (volume_anisotropicBox_pos hN p hω x₀ (half_pos hρ)).ne'
    have hosc_half : essOscOn (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) (W1p.value u) ≤
        essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) :=
      essOscOn_mono_of_abs_le hV2_sub hV2_ne
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hu.ae_abs_le)
    by_cases hωM : ω ≤ max (1 : ℝ) (4 * M)
    · have htop_pow : anisotropicThetaPow Ω f p u x₀ ρ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top htheta
      have hθ_pos : 0 < θ := anisotropicTheta_pos γ₀ x₀ hρ htop_pow
      have hθ_le : θ ≤ 1 :=
        anisotropicTheta_le_one (zero_lt_one.trans (one_lt_oscGamma0 hN hp)).le x₀ htheta
      have hρω : ρ ≤ ω := by
        have h1 : ρ ≤ θ :=
          rho_le_anisotropicTheta (one_lt_oscGamma0 hN hp).le x₀ htheta
        have hC1 := one_lt_oscConstStar hN hp hK₁ hK₂ M
        have h2 : θ ≤ Cstar * θ := le_mul_of_one_le_left hθ_pos.le hC1.le
        exact h1.trans (h2.trans hCstar.le)
      have hθω : θ ≤ ω := by
        have hC1 := one_lt_oscConstStar hN hp hK₁ hK₂ M
        exact (le_mul_of_one_le_left hθ_pos.le hC1.le).trans hCstar.le
      rcases unitCube_measure_dichotomy hN p hω x₀ hρ hVΩ with hhalf | hminus | hplus
      · exact hosc_half.trans ((hhalf.trans_eq (div_eq_mul_inv ω 2)).trans
          ((mul_comm ω (2 : ℝ)⁻¹).le.trans_eq (by ring) |>.trans
            (mul_le_mul_of_nonneg_right (half_le_oscBeta hN hp hK₁ hK₂ M) hω.le)))
      · have hw_nonneg := ae_nonneg_anisotropicRescaleMinus_of_le hN p hω x₀ hρ hVΩ hu.ae_abs_le
        have hsol_b := isBoundedWeakSolution_anisotropicRescaleMinus hN hu hω x₀ hρ hVΩ hosc
        have hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
            W1p.value (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) x ≤ 1 :=
          hsol_b.ae_abs_le.mono fun _ hx ↦ (abs_le.1 hx).2
        have hzero := zero_set_measure_of_quarter_measure (div_pos hθ_pos (hθ_pos.trans_le hθω))
          hw_nonneg hminus
        have hsup := essSupOn_shiftedInv_le_oscConstC hN ha hf hu.memAnisotropicW1p hω x₀ hρ hVΩ
          (Or.inl rfl) _ hsol_b.isWeakSolution hw_nonneg hw_le_one hθ_pos hθ_le hρω hθω hωM
          hzero rfl htop_pow
        exact essOscOn_half_le_of_minus hN hp hK₁ hK₂ hω x₀ hρ hVΩ hθ_pos hθω hu.ae_abs_le
          hCstar.le hw_nonneg hosc hsup
      · have hw_nonneg := ae_nonneg_anisotropicRescalePlus_of_le hN p hω x₀ hρ hVΩ hu.ae_abs_le
        have hsol_b := isBoundedWeakSolution_anisotropicRescalePlus hN hu hω x₀ hρ hVΩ hosc
        have hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
            W1p.value (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) x ≤ 1 :=
          hsol_b.ae_abs_le.mono fun _ hx ↦ (abs_le.1 hx).2
        have hzero := zero_set_measure_of_quarter_measure (div_pos hθ_pos (hθ_pos.trans_le hθω))
          hw_nonneg hplus
        have hsup := essSupOn_shiftedInv_le_oscConstC hN ha hf hu.memAnisotropicW1p hω x₀ hρ hVΩ
          (Or.inr rfl) _ hsol_b.isWeakSolution hw_nonneg hw_le_one hθ_pos hθ_le hρω hθω hωM
          hzero rfl htop_pow
        exact essOscOn_half_le_of_plus hN hp hK₁ hK₂ hω x₀ hρ hVΩ hθ_pos hθω hu.ae_abs_le
          hCstar.le hw_nonneg hosc hsup
    · push Not at hωM
      have hMV := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hu.ae_abs_le
      have hV_ne : volume (anisotropicBox hN p ω x₀ ρ : Set E) ≠ 0 :=
        (volume_anisotropicBox_pos hN p hω x₀ hρ).ne'
      have h2M : essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ 2 * M := by
        refine (essOscOn_le_of_ae_mem_Icc hV_ne
          (hMV.mono fun _ hx ↦ abs_le.1 hx)).trans_eq (by ring)
      have h4M_lt : 4 * M < ω := (le_max_right (1 : ℝ) (4 * M)).trans_lt hωM
      have hhalf_lt : essOscOn (anisotropicBox hN p ω x₀ (ρ / 2) : Set E) (W1p.value u) ≤
          (1 / 2 : ℝ) * ω := by
        linarith
      exact hhalf_lt.trans (mul_le_mul_of_nonneg_right (half_le_oscBeta hN hp hK₁ hK₂ M) hω.le)

end Proposition31

end Papers.arxiv_2505_03381

end
