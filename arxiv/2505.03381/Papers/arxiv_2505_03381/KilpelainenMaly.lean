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

public import Papers.arxiv_2505_03381.LocalEnergy
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.TroisiEmbedding

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kilpeläinen--Malý Sequences and Auxiliary Integral (`\label{eq3.11}`--`\label{eq3.20}`)

This module formalizes Section 3.4 (`\label{eq3.11}`--`\label{eq3.15}`) and the auxiliary integral
`W(σ)` (`\label{eq3.20}`) of Savchenko--Skrypnik--Yevgenieva (`arXiv:2505.03381`), constructing the
inductive level and step sequences `k_j`, `δ_j` via parametric integral continuity and the
intermediate value theorem, together with `kmAuxW` and its `C¹` extension `kmSmoothW`.

## Main declarations

* `pMin_le_natCast`, `kmDecayExp`, `kmExponentQ`, `natCast_lt_kmExponentQ`, `kmCutoffPowerM`,
  `kmGamma1`, `kmRadius`, `kmStepRatio`.
* `kmLevelIntegral`, `kmInitI`, `kmLevel`, `kmDelta`, `kmDelta_zero_le`, `kmDelta_succ_le`,
  `kmLevelIntegral_le_kappa`, `kmLevelIntegral_eq_kappa_of_gt`.
* `kmAuxW`, `kmAuxW_eq_intervalIntegral`, `kmAuxW_le`, `kmAuxW_ge_of_le`, `kmSmoothW`,
  `contDiff_kmSmoothW`, `deriv_kmSmoothW_nnnorm_le`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.4 (`\label{eq3.11}`--`\label{eq3.15}`): `kmLevelIntegral`, `kmInitI`, `kmLevel`,
    `kmDelta`, `kmDelta_zero_le`, `kmDelta_succ_le`, `kmLevelIntegral_le_kappa`,
    `kmLevelIntegral_eq_kappa_of_gt`.
  * Section 3.5 (`\label{eq3.20}`): `kmAuxW`, `kmAuxW_eq_intervalIntegral`, `kmAuxW_le`,
    `kmAuxW_ge_of_le`, `kmSmoothW`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Explicit Data-Only Parameters -/

section Parameters

/-- Under `IsAnisotropicExponents p`, the smallest exponent satisfies `pMin hN p ≤ (N : ℝ)`. -/
theorem pMin_le_natCast (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    pMin hN p ≤ (N : ℝ) := by
  have hpmin : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hsum : 1 ≤ (N : ℝ) * (pMin hN p)⁻¹ := by
    calc (1 : ℝ) = ∑ i : Fin N, (p i)⁻¹ := hp.sum_inv_eq_one.symm
      _ ≤ ∑ _i : Fin N, (pMin hN p)⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ inv_anti₀ hpmin (pMin_le hN hp.monotone i)
      _ = (N : ℝ) * (pMin hN p)⁻¹ := by simp
  calc pMin hN p = 1 * pMin hN p := (one_mul _).symm
    _ ≤ (N : ℝ) * (pMin hN p)⁻¹ * pMin hN p := by gcongr
    _ = (N : ℝ) := by field_simp

/-- Decay exponent `(N : ℝ) - 1 + lam * (pMax hN p - 1)` in `\mathcal{I}` and `c_0`. -/
def kmDecayExp (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  (N : ℝ) - 1 + lam * (pMax hN p - 1)

/-- Definitional formula for `kmDecayExp`. -/
theorem kmDecayExp_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) :
    kmDecayExp hN p lam = (N : ℝ) - 1 + lam * (pMax hN p - 1) := by rfl

/-- Positivity of `kmDecayExp` under `IsAnisotropicExponents p` and `0 ≤ lam`. -/
theorem kmDecayExp_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 < kmDecayExp hN p lam := by
  rw [kmDecayExp_def]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hp.two_le_dim
  nlinarith [one_lt_pMax hN hp]

/-- Troisi exponent `q = p_1 (p_N - 1) (1 + λ) / (p_1 - 1 - λ)` in Section 3.5. -/
def kmExponentQ (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  pMin hN p * (pMax hN p - 1) * (1 + lam) / (pMin hN p - 1 - lam)

/-- Definitional formula for `kmExponentQ`. -/
theorem kmExponentQ_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) :
    kmExponentQ hN p lam =
      pMin hN p * (pMax hN p - 1) * (1 + lam) / (pMin hN p - 1 - lam) := by rfl

/-- For every `0 < lam < pMin hN p - 1` under `IsAnisotropicExponents p`, `(N : ℝ) < q`. -/
theorem natCast_lt_kmExponentQ (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) :
    (N : ℝ) < kmExponentQ hN p lam := by
  rw [kmExponentQ_def, lt_div_iff₀ (by linarith)]
  have hid : pMin hN p * (pMax hN p - 1) * (1 + lam) - (N : ℝ) * (pMin hN p - 1 - lam) =
      pMin hN p * (pMax hN p - (N : ℝ)) + ((N : ℝ) - pMin hN p) +
        lam * (pMin hN p * (pMax hN p - 1) + (N : ℝ)) := by ring
  have h1 := mul_nonneg (zero_lt_one.trans (one_lt_pMin hN hp)).le
    (sub_nonneg.2 (natCast_le_pMax hN hp))
  have h2 := sub_nonneg.2 (pMin_le_natCast hN hp)
  have h3 := mul_pos hlam (add_pos (mul_pos (zero_lt_one.trans (one_lt_pMin hN hp))
    (sub_pos.2 (one_lt_pMax hN hp))) (Nat.cast_pos.2 hN))
  linarith

/-- Under `IsAnisotropicExponents p` and `0 < lam < pMin hN p - 1`, `2 < kmExponentQ hN p lam`. -/
theorem two_lt_kmExponentQ (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) : 2 < kmExponentQ hN p lam :=
  lt_of_le_of_lt (by exact_mod_cast hp.two_le_dim) (natCast_lt_kmExponentQ hN hp hlam hlam_lt)

/-- Positivity of `kmExponentQ` for `0 < lam < pMin hN p - 1`. -/
theorem kmExponentQ_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) : 0 < kmExponentQ hN p lam :=
  (by norm_num : (0 : ℝ) < 2).trans (two_lt_kmExponentQ hN hp hlam hlam_lt)

/-- Cutoff power `m = p_N + q (p_N + 1) / p_1` satisfying `(m - p_N) p_1 / q - p_N = 1`. -/
def kmCutoffPowerM (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  pMax hN p + kmExponentQ hN p lam * (pMax hN p + 1) / pMin hN p

/-- Definitional formula for `kmCutoffPowerM`. -/
theorem kmCutoffPowerM_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) :
    kmCutoffPowerM hN p lam =
      pMax hN p + kmExponentQ hN p lam * (pMax hN p + 1) / pMin hN p := by rfl

/-- Ratio `(kmCutoffPowerM hN p lam - pMax hN p) / kmExponentQ hN p lam = (pMax hN p + 1) / pMin`.
-/
theorem kmCutoffPowerM_sub_pMax_div_q (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) :
    (kmCutoffPowerM hN p lam - pMax hN p) / kmExponentQ hN p lam =
      (pMax hN p + 1) / pMin hN p := by
  have hq := (kmExponentQ_pos hN hp hlam hlam_lt).ne'
  have hp1 := (zero_lt_one.trans (one_lt_pMin hN hp)).ne'
  rw [kmCutoffPowerM_def, add_sub_cancel_left]; field_simp [hq, hp1]

/-- Strict inequality `pMax hN p < kmCutoffPowerM hN p lam` for `0 < lam < pMin hN p - 1`. -/
theorem pMax_lt_kmCutoffPowerM (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) :
    pMax hN p < kmCutoffPowerM hN p lam := by
  rw [kmCutoffPowerM_def]
  linarith [div_pos (mul_pos (kmExponentQ_pos hN hp hlam hlam_lt)
    (by linarith [one_lt_pMax hN hp] : 0 < pMax hN p + 1)) (zero_lt_one.trans (one_lt_pMin hN hp))]

/-- Non-strict inequality `pMax hN p ≤ kmCutoffPowerM hN p lam`. -/
theorem pMax_le_kmCutoffPowerM (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) :
    pMax hN p ≤ kmCutoffPowerM hN p lam := (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt).le

/-- Exact calibration `(m - p_N) * p_1 / q - p_N = 1` from line 510 of `main.tex`. -/
theorem kmCutoffPowerM_calibration (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) :
    (kmCutoffPowerM hN p lam - pMax hN p) * pMin hN p / kmExponentQ hN p lam - pMax hN p = 1 := by
  have hp1 := (zero_lt_one.trans (one_lt_pMin hN hp)).ne'
  rw [mul_div_right_comm, kmCutoffPowerM_sub_pMax_div_q hN hp hlam hlam_lt, div_mul_cancel₀ _ hp1]
  ring

/-- Coordinatewise exponent lower bound `1 ≤ (m - p_N) * p i / q - p i` for every `i : Fin N`. -/
theorem one_le_kmCutoffDerivExp (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) (i : Fin N) :
    1 ≤ (kmCutoffPowerM hN p lam - pMax hN p) * p i / kmExponentQ hN p lam - p i := by
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  rw [mul_div_right_comm, kmCutoffPowerM_sub_pMax_div_q hN hp hlam hlam_lt,
    show (pMax hN p + 1) / pMin hN p * p i - p i =
      p i * (pMax hN p + 1 - pMin hN p) / pMin hN p by field_simp [hp1_pos.ne'],
    one_le_div hp1_pos]
  nlinarith [pMin_le hN hp.monotone i, pMin_le_pMax hN hp.monotone]

/-- Scaling exponent `γ₁ = 2 (p_N - 1) q / (q - N)` in `\label{eq3.11}` and line 511. -/
def kmGamma1 (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  2 * (pMax hN p - 1) * kmExponentQ hN p lam / (kmExponentQ hN p lam - (N : ℝ))

/-- Definitional formula for `kmGamma1`. -/
theorem kmGamma1_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) :
    kmGamma1 hN p lam =
      2 * (pMax hN p - 1) * kmExponentQ hN p lam / (kmExponentQ hN p lam - (N : ℝ)) := by rfl

/-- Positivity of `kmGamma1` for `0 < lam < pMin hN p - 1`. -/
theorem kmGamma1_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) : 0 < kmGamma1 hN p lam := by
  rw [kmGamma1_def]
  exact div_pos (mul_pos (mul_pos two_pos (sub_pos.2 (one_lt_pMax hN hp)))
    (kmExponentQ_pos hN hp hlam hlam_lt)) (sub_pos.2 (natCast_lt_kmExponentQ hN hp hlam hlam_lt))

/-- Calibration identity `(N / q) * γ₁ + 2 * (p_N - 1) = γ₁` from line 511 of `main.tex`. -/
theorem kmGamma1_calibration (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) :
    ((N : ℝ) / kmExponentQ hN p lam) * kmGamma1 hN p lam + 2 * (pMax hN p - 1) =
      kmGamma1 hN p lam := by
  have hq := (kmExponentQ_pos hN hp hlam hlam_lt).ne'
  have hqN := (sub_pos.2 (natCast_lt_kmExponentQ hN hp hlam hlam_lt)).ne'
  rw [kmGamma1_def]; field_simp [hq, hqN]; ring

/-- Dyadic radius sequence `r_j = (1 / 2) ^ (j + 1)` in Section 3.4. -/
def kmRadius (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

/-- Definitional formula for `kmRadius`. -/
theorem kmRadius_def (j : ℕ) : kmRadius j = (1 / 2 : ℝ) ^ (j + 1) := by rfl

/-- Initial radius `kmRadius 0 = 1 / 2`. -/
@[simp, grind =]
theorem kmRadius_zero : kmRadius 0 = 1 / 2 := by simp [kmRadius_def]

/-- Recurrence `kmRadius (j + 1) = kmRadius j / 2`. -/
theorem kmRadius_succ (j : ℕ) : kmRadius (j + 1) = kmRadius j / 2 := by
  rw [kmRadius_def, kmRadius_def, pow_succ]; ring

/-- Positivity `0 < kmRadius j`. -/
theorem kmRadius_pos (j : ℕ) : 0 < kmRadius j := by rw [kmRadius_def]; positivity

/-- Upper bound `kmRadius j ≤ 1 / 2`. -/
theorem kmRadius_le_half (j : ℕ) : kmRadius j ≤ 1 / 2 := by
  rw [kmRadius_def, pow_succ']
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

/-- Step ratio `c_0 = 2 ^ ((p_N + 1) / (N - 1 + λ (p_N - 1)))` in `\label{eq3.12}`. -/
def kmStepRatio (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  (2 : ℝ) ^ ((pMax hN p + 1) / kmDecayExp hN p lam)

/-- Definitional formula for `kmStepRatio`. -/
theorem kmStepRatio_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) :
    kmStepRatio hN p lam = (2 : ℝ) ^ ((pMax hN p + 1) / kmDecayExp hN p lam) := by rfl

/-- Strict inequality `1 < kmStepRatio hN p lam` under `IsAnisotropicExponents p` and `0 ≤ lam`. -/
theorem one_lt_kmStepRatio (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) : 1 < kmStepRatio hN p lam := by
  rw [kmStepRatio_def]
  exact Real.one_lt_rpow one_lt_two
    (div_pos (by linarith [one_lt_pMax hN hp]) (kmDecayExp_pos hN hp hlam))

/-- Calibration `2 ^ p_N * c_0 ^ (-(N - 1 + λ (p_N - 1))) = 1 / 2` from lines 393 and 420. -/
theorem two_rpow_mul_kmStepRatio_rpow_neg (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (hlam : 0 ≤ lam) :
    (2 : ℝ) ^ pMax hN p * (kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam) = 1 / 2 := by
  have hd := (kmDecayExp_pos hN hp hlam).ne'
  rw [kmStepRatio_def, ← Real.rpow_mul zero_le_two,
    show (pMax hN p + 1) / kmDecayExp hN p lam * -kmDecayExp hN p lam = -(pMax hN p + 1) by
      field_simp [hd],
    ← Real.rpow_add two_pos, show pMax hN p + -(pMax hN p + 1) = -1 by ring]
  norm_num

end Parameters

/-! ### Level Integral `A_j(k)` and Inductive Sequences `k_j`, `δ_j` -/

section Sequences

/-- Level integral `A_j(k)` (`\label{eq3.11}`) at step `j`, base level `kj`, and level `k`. -/
def kmLevelIntegral (hN : 1 ≤ N) (p : Fin N → ℝ) (lam θ : ℝ) (v : E → ℝ) (y : E)
    (j : ℕ) (kj k : ℝ) : ℝ :=
  θ ^ (-kmGamma1 hN p lam) * ((k - kj) ^ (pMax hN p - (N : ℝ)) / kmRadius j ^ pMax hN p) *
    ∫ x in (anisotropicBox hN p (k - kj) y (kmRadius j) : Set E),
      max ((v x - kj) / (k - kj)) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
        anisotropicBoxCutoffFun hN p (k - kj) y (kmRadius j) x ^
          (kmCutoffPowerM hN p lam - pMax hN p)

/-- Definitional formula for `kmLevelIntegral`. -/
theorem kmLevelIntegral_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam θ : ℝ) (v : E → ℝ) (y : E)
    (j : ℕ) (kj k : ℝ) :
    kmLevelIntegral hN p lam θ v y j kj k =
      θ ^ (-kmGamma1 hN p lam) * ((k - kj) ^ (pMax hN p - (N : ℝ)) / kmRadius j ^ pMax hN p) *
        ∫ x in (anisotropicBox hN p (k - kj) y (kmRadius j) : Set E),
          max ((v x - kj) / (k - kj)) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
            anisotropicBoxCutoffFun hN p (k - kj) y (kmRadius j) x ^
              (kmCutoffPowerM hN p lam - pMax hN p) := by rfl

/-- Initial integral quantity `\mathcal{I}` in Section 3.4.1 (line 368). -/
def kmInitI (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) : ℝ :=
  (θ ^ (-kmGamma1 hN p lam) / κ *
    ∫ x in (openCube y.ofLp (1 / 2) : Set E),
      max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1))) ^ (1 / kmDecayExp hN p lam)

/-- Definitional formula for `kmInitI`. -/
theorem kmInitI_def (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) :
    kmInitI hN p lam κ θ v y =
      (θ ^ (-kmGamma1 hN p lam) / κ *
        ∫ x in (openCube y.ofLp (1 / 2) : Set E),
          max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1))) ^ (1 / kmDecayExp hN p lam) := by rfl

/-- Nonnegativity of `kmInitI` for `0 ≤ θ` and `0 < κ`. -/
theorem kmInitI_nonneg (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) {κ θ : ℝ} (hκ : 0 < κ)
    (hθ : 0 ≤ θ) (v : E → ℝ) (y : E) : 0 ≤ kmInitI hN p lam κ θ v y := by
  rw [kmInitI_def]
  exact Real.rpow_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hθ _) hκ.le)
    (setIntegral_nonneg (openCube y.ofLp (1 / 2)).isOpen.measurableSet fun _ _ ↦
      Real.rpow_nonneg (le_max_right _ _) _)) _

private def kmNextStep (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E)
    (j : ℕ) (kj prevDelta : ℝ) : ℝ := by
  classical
  exact if kmLevelIntegral hN p lam θ v y j kj (kj + prevDelta / 2) ≤ κ then prevDelta / 2
    else if h : ∃ d ∈ Set.Icc (prevDelta / 2) (kmStepRatio hN p lam * prevDelta),
        kmLevelIntegral hN p lam θ v y j kj (kj + d) = κ then Classical.choose h
    else prevDelta / 2

private def kmState (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) :
    ℕ → ℝ × ℝ
  | 0 => (max (kmInitI hN p lam κ θ v y) 1, max (kmInitI hN p lam κ θ v y) 1)
  | j + 1 =>
    let st := kmState hN p lam κ θ v y j
    let dj := kmNextStep hN p lam κ θ v y j st.1 st.2
    (st.1 + dj, dj)

/-- Inductive Kilpeläinen--Malý level sequence `k_j` (`j ≥ 0`) from Section 3.4. -/
def kmLevel (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) : ℝ :=
  (kmState hN p lam κ θ v y j).1

/-- Inductive Kilpeläinen--Malý step sequence `δ_j = k_{j+1} - k_j` (`j ≥ 0`) from Section 3.4. -/
def kmDelta (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) : ℝ :=
  kmNextStep hN p lam κ θ v y j (kmState hN p lam κ θ v y j).1 (kmState hN p lam κ θ v y j).2

/-- Initial level `k_0 = max (kmInitI ...) 1`. -/
@[simp, grind =]
theorem kmLevel_zero (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) :
    kmLevel hN p lam κ θ v y 0 = max (kmInitI hN p lam κ θ v y) 1 := by rfl

/-- Step recurrence `k_{j+1} = k_j + δ_j`. -/
@[simp, grind =]
theorem kmLevel_succ (hN : 1 ≤ N) (p : Fin N → ℝ) (lam κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) :
    kmLevel hN p lam κ θ v y (j + 1) =
      kmLevel hN p lam κ θ v y j + kmDelta hN p lam κ θ v y j := by rfl

private lemma kmNextStep_mem_Icc (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) (kj : ℝ) {prev : ℝ}
    (hprev : 0 < prev) :
    kmNextStep hN p lam κ θ v y j kj prev ∈
      Set.Icc (prev / 2) (kmStepRatio hN p lam * prev) := by
  classical
  have hc0 : 1 < kmStepRatio hN p lam := one_lt_kmStepRatio hN hp hlam
  have hle : prev / 2 ≤ kmStepRatio hN p lam * prev := by nlinarith
  dsimp only [kmNextStep]
  by_cases h1 : kmLevelIntegral hN p lam θ v y j kj (kj + prev / 2) ≤ κ
  · simp only [h1, ↓reduceIte]; exact ⟨le_rfl, hle⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ∃ d ∈ Set.Icc (prev / 2) (kmStepRatio hN p lam * prev),
        kmLevelIntegral hN p lam θ v y j kj (kj + d) = κ
    · simp only [h2, ↓reduceDIte]; exact (Classical.choose_spec h2).1
    · simp only [h2, ↓reduceDIte]; exact ⟨le_rfl, hle⟩

/-- Lower bound `(1 / 2) * k_0 ≤ δ_0` at `j = 0` (`δ_{-1} = k_0`). -/
theorem half_mul_kmLevel_zero_le_kmDelta_zero (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) :
    (1 / 2 : ℝ) * kmLevel hN p lam κ θ v y 0 ≤ kmDelta hN p lam κ θ v y 0 := by
  have hk0 : 0 < kmLevel hN p lam κ θ v y 0 :=
    zero_lt_one.trans_le (by rw [kmLevel_zero]; exact le_max_right _ _)
  have h1 : kmLevel hN p lam κ θ v y 0 / 2 ≤ kmDelta hN p lam κ θ v y 0 :=
    (kmNextStep_mem_Icc hN hp hlam κ θ v y 0 (kmLevel hN p lam κ θ v y 0) hk0).1
  linarith

/-- Claim `\label{eq3.12}`: `δ_0 ≤ c_0 * δ_{-1}` (`δ_{-1} = k_0`). -/
theorem kmDelta_zero_le (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) :
    kmDelta hN p lam κ θ v y 0 ≤ kmStepRatio hN p lam * kmLevel hN p lam κ θ v y 0 := by
  have hk0 : 0 < kmLevel hN p lam κ θ v y 0 :=
    zero_lt_one.trans_le (by rw [kmLevel_zero]; exact le_max_right _ _)
  exact (kmNextStep_mem_Icc hN hp hlam κ θ v y 0 (kmLevel hN p lam κ θ v y 0) hk0).2

/-- Lower bound `kmRadius j ≤ kmDelta hN p lam κ θ v y j` for all `j : ℕ`. -/
theorem kmRadius_le_kmDelta (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) :
    kmRadius j ≤ kmDelta hN p lam κ θ v y j := by
  induction j with
  | zero =>
    have hk0 : 1 ≤ kmLevel hN p lam κ θ v y 0 := by rw [kmLevel_zero]; exact le_max_right _ _
    rw [kmRadius_zero]; linarith [half_mul_kmLevel_zero_le_kmDelta_zero hN hp hlam κ θ v y]
  | succ j ih =>
    have h1 : kmDelta hN p lam κ θ v y j / 2 ≤ kmDelta hN p lam κ θ v y (j + 1) :=
      (kmNextStep_mem_Icc hN hp hlam κ θ v y (j + 1)
        (kmLevel hN p lam κ θ v y (j + 1)) ((kmRadius_pos j).trans_le ih)).1
    rw [kmRadius_succ]; linarith

/-- Strict positivity `0 < kmDelta hN p lam κ θ v y j` for all `j : ℕ`. -/
theorem kmDelta_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) :
    0 < kmDelta hN p lam κ θ v y j :=
  (kmRadius_pos j).trans_le (kmRadius_le_kmDelta hN hp hlam κ θ v y j)

/-- Lower step ratio `(1 / 2) * δ_j ≤ δ_{j + 1}` for all `j : ℕ`. -/
theorem half_mul_kmDelta_le (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) :
    (1 / 2 : ℝ) * kmDelta hN p lam κ θ v y j ≤ kmDelta hN p lam κ θ v y (j + 1) := by
  have h1 : kmDelta hN p lam κ θ v y j / 2 ≤ kmDelta hN p lam κ θ v y (j + 1) :=
    (kmNextStep_mem_Icc hN hp hlam κ θ v y (j + 1)
      (kmLevel hN p lam κ θ v y (j + 1)) (kmDelta_pos hN hp hlam κ θ v y j)).1
  linarith

/-- Upper step ratio `\label{eq3.15}`: `δ_{j + 1} ≤ c_0 * δ_j` for all `j : ℕ`. -/
theorem kmDelta_succ_le (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) :
    kmDelta hN p lam κ θ v y (j + 1) ≤ kmStepRatio hN p lam * kmDelta hN p lam κ θ v y j :=
  (kmNextStep_mem_Icc hN hp hlam κ θ v y (j + 1)
    (kmLevel hN p lam κ θ v y (j + 1)) (kmDelta_pos hN hp hlam κ θ v y j)).2

/-- Strict monotonicity of `kmLevel`. -/
theorem kmLevel_strictMono (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) :
    StrictMono (kmLevel hN p lam κ θ v y) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [kmLevel_succ]; linarith [kmDelta_pos hN hp hlam κ θ v y j]

/-- Uniform lower bound `1 ≤ kmLevel hN p lam κ θ v y j` for all `j : ℕ`. -/
theorem one_le_kmLevel (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) (κ θ : ℝ) (v : E → ℝ) (y : E) (j : ℕ) :
    1 ≤ kmLevel hN p lam κ θ v y j := by
  have hk0 : 1 ≤ kmLevel hN p lam κ θ v y 0 := by rw [kmLevel_zero]; exact le_max_right _ _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hk0
  · exact hk0.trans (kmLevel_strictMono hN hp hlam κ θ v y hj).le

/-- Whenever `(1 / 2) * δ_{j - 1} < δ_j` (`j ≥ 1`), `A_j(k_{j + 1}) = κ`. -/
theorem kmLevelIntegral_eq_kappa_of_gt (hN : 1 ≤ N) {p : Fin N → ℝ} {lam κ θ : ℝ} {v : E → ℝ}
    {y : E} {j : ℕ} (hj : 1 ≤ j)
    (hgt : (1 / 2 : ℝ) * kmDelta hN p lam κ θ v y (j - 1) < kmDelta hN p lam κ θ v y j) :
    kmLevelIntegral hN p lam θ v y j (kmLevel hN p lam κ θ v y j)
      (kmLevel hN p lam κ θ v y (j + 1)) = κ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel] at hgt
  rw [kmLevel_succ hN p lam κ θ v y (m + 1)]
  have hdef : kmDelta hN p lam κ θ v y (m + 1) =
      kmNextStep hN p lam κ θ v y (m + 1) (kmLevel hN p lam κ θ v y (m + 1))
        (kmDelta hN p lam κ θ v y m) := rfl
  rw [hdef] at hgt ⊢
  dsimp only [kmNextStep] at hgt ⊢
  by_cases h1 : kmLevelIntegral hN p lam θ v y (m + 1) (kmLevel hN p lam κ θ v y (m + 1))
      (kmLevel hN p lam κ θ v y (m + 1) + kmDelta hN p lam κ θ v y m / 2) ≤ κ
  · simp only [h1, ↓reduceIte] at hgt; linarith
  · simp only [h1, ↓reduceIte] at hgt ⊢
    by_cases h2 : ∃ d ∈ Set.Icc (kmDelta hN p lam κ θ v y m / 2)
        (kmStepRatio hN p lam * kmDelta hN p lam κ θ v y m),
        kmLevelIntegral hN p lam θ v y (m + 1) (kmLevel hN p lam κ θ v y (m + 1))
          (kmLevel hN p lam κ θ v y (m + 1) + d) = κ
    · simp only [h2, ↓reduceDIte]; exact (Classical.choose_spec h2).2
    · simp only [h2, ↓reduceDIte] at hgt; linarith

private lemma openCube_sub_unitCube {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    (openCube y.ofLp r : Set E) ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) := fun x hx ↦ by
  have hx' := (mem_openCube_iff_forall hr0).1 hx
  have hy' := (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).1 hy
  refine (mem_openCube_iff_forall one_pos).2 fun i ↦ ?_
  have h1 := abs_sub_lt_iff.1 (hx' i)
  have h2 := abs_lt.1 (by simpa using hy' i)
  simpa using abs_lt.2 ⟨by linarith, by linarith⟩

private lemma anisotropicBox_kmRadius_sub_unitCube (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2))
    (j : ℕ) {d : ℝ} (hd : kmRadius j ≤ d) :
    (anisotropicBox hN p d y (kmRadius j) : Set E) ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) :=
  (SetLike.coe_subset_coe.2 (anisotropicBox_subset_openCube hN hp y (kmRadius_pos j) hd)).trans
    (openCube_sub_unitCube hy (kmRadius_pos j) (kmRadius_le_half j))

private lemma halfSide_kmRadius_succ_le_half (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (j : ℕ) {prev d : ℝ} (hprev : 0 < prev) (hd : prev / 2 ≤ d)
    (i : Fin N) :
    anisotropicBoxHalfSide hN p d (kmRadius (j + 1)) i ≤
      anisotropicBoxHalfSide hN p prev (kmRadius j) i / 2 := by
  have hpi : 0 < p i := hp.pos i
  have hrj : 0 < kmRadius j := kmRadius_pos j
  have hd_pow : (prev / 2) ^ ((pMax hN p - p i) / p i) ≤ d ^ ((pMax hN p - p i) / p i) :=
    Real.rpow_le_rpow (half_pos hprev).le hd
      (div_nonneg (sub_nonneg.2 (le_pMax hN hp.monotone i)) hpi.le)
  rw [anisotropicBoxHalfSide_def, anisotropicBoxHalfSide_def, kmRadius_succ]
  calc (kmRadius j / 2) ^ (pMax hN p / p i) / d ^ ((pMax hN p - p i) / p i)
      ≤ (kmRadius j / 2) ^ (pMax hN p / p i) / (prev / 2) ^ ((pMax hN p - p i) / p i) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (half_pos hrj).le _)
          (Real.rpow_pos_of_pos (half_pos hprev) _) hd_pow
    _ = ((1 / 2 : ℝ) ^ (pMax hN p / p i) / (1 / 2 : ℝ) ^ ((pMax hN p - p i) / p i)) *
          (kmRadius j ^ (pMax hN p / p i) / prev ^ ((pMax hN p - p i) / p i)) := by
        rw [show kmRadius j / 2 = (1 / 2 : ℝ) * kmRadius j by ring,
          show prev / 2 = (1 / 2 : ℝ) * prev by ring,
          Real.mul_rpow (by norm_num) hrj.le, Real.mul_rpow (by norm_num) hprev.le]; ring
    _ = kmRadius j ^ (pMax hN p / p i) / prev ^ ((pMax hN p - p i) / p i) / 2 := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2),
          show pMax hN p / p i - (pMax hN p - p i) / p i = 1 by field_simp [hpi.ne']; ring,
          Real.rpow_one]; ring

private lemma box_succ_subset_and_cutoff_eq_one (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) (y : E) (j : ℕ) {prev d : ℝ} (hprev : 0 < prev)
    (hd : prev / 2 ≤ d) :
    (anisotropicBox hN p d y (kmRadius (j + 1)) : Set E) ⊆
        (anisotropicBox hN p prev y (kmRadius j) : Set E) ∧
      ∀ x ∈ (anisotropicBox hN p d y (kmRadius (j + 1)) : Set E),
        anisotropicBoxCutoffFun hN p prev y (kmRadius j) x = 1 := by
  have hhalf := halfSide_kmRadius_succ_le_half hN hp j hprev hd
  have hprev_side_pos := anisotropicBoxHalfSide_pos hN p hprev (kmRadius_pos j)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [SetLike.mem_coe, anisotropicBox_eq_openBox_halfSide, mem_openBox_iff] at hx ⊢
    exact fun i ↦ (hx i).trans_le ((hhalf i).trans (by linarith [hprev_side_pos i]))
  · rw [SetLike.mem_coe, anisotropicBox_eq_openBox_halfSide, mem_openBox_iff] at hx
    exact boxCutoffFun_eq_one_of_forall_abs_le y hprev_side_pos fun i ↦ (hx i).le.trans (hhalf i)

private lemma max_div_zero_eq (t : ℝ) {d : ℝ} (hd : 0 < d) : max (t / d) 0 = max t 0 / d := by
  calc max (t / d) 0 = max (t * d⁻¹) (0 * d⁻¹) := by simp [div_eq_mul_inv]
    _ = max t 0 * d⁻¹ := (max_mul_of_nonneg t 0 (inv_nonneg.2 hd.le)).symm
    _ = max t 0 / d := by simp [div_eq_mul_inv]

private def kmUnitIntegrand (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) (v : E → ℝ) (y : E)
    (j : ℕ) (kj d : ℝ) (x : E) : ℝ :=
  d ^ (-kmDecayExp hN p lam) * max (v x - kj) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
    anisotropicBoxCutoffFun hN p d y (kmRadius j) x ^ (kmCutoffPowerM hN p lam - pMax hN p)

private lemma kmUnitIntegrand_nonneg_and_le (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1)
    (v : E → ℝ) (y : E) (j : ℕ) {kj kj' d : ℝ} (hkj : kj' ≤ kj) (hd : 0 < d) (x : E) :
    0 ≤ kmUnitIntegrand hN p lam v y j kj d x ∧
      kmUnitIntegrand hN p lam v y j kj d x ≤
        d ^ (-kmDecayExp hN p lam) * max (v x - kj') 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
  have hm_sub := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  have hexp_pos := zero_lt_one.trans (one_lt_mul_pMax_sub_one hp.two_le_dim hp hlam)
  have hnn1 : 0 ≤ d ^ (-kmDecayExp hN p lam) := Real.rpow_nonneg hd.le _
  have hnn2 : 0 ≤ max (v x - kj) 0 ^ ((1 + lam) * (pMax hN p - 1)) :=
    Real.rpow_nonneg (le_max_right _ _) _
  have hnn3 := Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p d y (kmRadius j) x)
    (kmCutoffPowerM hN p lam - pMax hN p)
  refine ⟨mul_nonneg (mul_nonneg hnn1 hnn2) hnn3, ?_⟩
  have hv_le := Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max_right (0 : ℝ) (by linarith : v x - kj ≤ v x - kj')) hexp_pos.le
  have hζ_le := Real.rpow_le_one (anisotropicBoxCutoffFun_nonneg hN p d y (kmRadius j) x)
    (anisotropicBoxCutoffFun_le_one hN p d y (kmRadius j) x) hm_sub.le
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hv_le hnn1) hζ_le hnn3
    (mul_nonneg hnn1 (Real.rpow_nonneg (le_max_right _ _) _))).trans_eq (mul_one _)

private lemma kmLevelIntegral_eq_unitCube_integral (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (θ : ℝ) (hlam : 0 < lam)
    (hlam_lt : lam < pMin hN p - 1) (v : E → ℝ) {y : E}
    (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (j : ℕ) (kj : ℝ) {d : ℝ} (hd : kmRadius j ≤ d) :
    kmLevelIntegral hN p lam θ v y j kj (kj + d) =
      (θ ^ (-kmGamma1 hN p lam) / kmRadius j ^ pMax hN p) *
        ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
          kmUnitIntegrand hN p lam v y j kj d x := by
  have hd_pos : 0 < d := (kmRadius_pos j).trans_le hd
  have hm_sub := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  set B := (anisotropicBox hN p d y (kmRadius j) : Set E)
  set B₁ := (openCube (0 : Fin N → ℝ) 1 : Set E)
  have hBB₁ : B ⊆ B₁ := anisotropicBox_kmRadius_sub_unitCube hN hp hy j hd
  rw [kmLevelIntegral_def, add_sub_cancel_left]
  have hpt : ∀ x, d ^ (pMax hN p - (N : ℝ)) *
      (max ((v x - kj) / d) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
        anisotropicBoxCutoffFun hN p d y (kmRadius j) x ^ (kmCutoffPowerM hN p lam - pMax hN p)) =
      kmUnitIntegrand hN p lam v y j kj d x := fun x ↦ by
    dsimp only [kmUnitIntegrand]
    rw [max_div_zero_eq _ hd_pos, Real.div_rpow (le_max_right _ _) hd_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hd_pos.le]
    have hd_comb : d ^ (pMax hN p - (N : ℝ)) * d ^ (-((1 + lam) * (pMax hN p - 1))) =
        d ^ (-kmDecayExp hN p lam) := by
      rw [← Real.rpow_add hd_pos, kmDecayExp_def]; congr 1; ring
    rw [← hd_comb]; ring
  have hG_zero : ∀ x ∉ B, kmUnitIntegrand hN p lam v y j kj d x = 0 := fun x hxB ↦ by
    have hxts : x ∉ tsupport (anisotropicBoxCutoffFun hN p d y (kmRadius j)) :=
      fun h ↦ hxB (tsupport_anisotropicBoxCutoffFun_subset hN p hd_pos y (kmRadius_pos j) h)
    dsimp only [kmUnitIntegrand]
    rw [image_eq_zero_of_notMem_tsupport hxts, Real.zero_rpow hm_sub.ne', mul_zero]
  have hint_eq : ∫ x in B, kmUnitIntegrand hN p lam v y j kj d x =
      ∫ x in B₁, kmUnitIntegrand hN p lam v y j kj d x := by
    have h1 : ∫ x in B₁, kmUnitIntegrand hN p lam v y j kj d x =
        ∫ x in B₁, B.indicator (kmUnitIntegrand hN p lam v y j kj d) x :=
      setIntegral_congr_fun (openCube (0 : Fin N → ℝ) 1).isOpen.measurableSet fun x _ ↦ by
        by_cases hx : x ∈ B <;> simp [hx, hG_zero x]
    rw [h1, setIntegral_indicator (anisotropicBox hN p d y (kmRadius j)).isOpen.measurableSet,
      inter_eq_self_of_subset_right hBB₁]
  calc θ ^ (-kmGamma1 hN p lam) * (d ^ (pMax hN p - (N : ℝ)) / kmRadius j ^ pMax hN p) *
        ∫ x in B, max ((v x - kj) / d) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
          anisotropicBoxCutoffFun hN p d y (kmRadius j) x ^ (kmCutoffPowerM hN p lam - pMax hN p)
      = (θ ^ (-kmGamma1 hN p lam) / kmRadius j ^ pMax hN p) *
          (d ^ (pMax hN p - (N : ℝ)) *
            ∫ x in B, max ((v x - kj) / d) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
              anisotropicBoxCutoffFun hN p d y (kmRadius j) x ^
                (kmCutoffPowerM hN p lam - pMax hN p)) := by ring
    _ = (θ ^ (-kmGamma1 hN p lam) / kmRadius j ^ pMax hN p) *
          ∫ x in B, kmUnitIntegrand hN p lam v y j kj d x := by
        rw [← integral_const_mul]; simp_rw [hpt]
    _ = _ := by rw [hint_eq]

private lemma continuousOn_finsetProd_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun d ↦ ∏ i ∈ s, f i d) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_kmUnitIntegrand (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1)
    {v : E → ℝ} (hv_meas : AEStronglyMeasurable v
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)))
    (hv_int : IntegrableOn (fun x ↦ max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    (y : E) (j : ℕ) {kj d : ℝ} (hkj : 0 ≤ kj) (hd : 0 < d) :
    IntegrableOn (kmUnitIntegrand hN p lam v y j kj d)
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume := by
  have hm_sub := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  have hexp_pos : 0 < (1 + lam) * (pMax hN p - 1) :=
    zero_lt_one.trans (one_lt_mul_pMax_sub_one hp.two_le_dim hp hlam)
  have h1 : AEStronglyMeasurable (fun x : E ↦ max (v x - kj) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)) :=
    ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr hexp_pos.le).comp_aestronglyMeasurable (hv_meas.sub aestronglyMeasurable_const)
  have h2 : Continuous fun x : E ↦
      anisotropicBoxCutoffFun hN p d y (kmRadius j) x ^ (kmCutoffPowerM hN p lam - pMax hN p) := by
    have heq : (fun x : E ↦
        anisotropicBoxCutoffFun hN p d y (kmRadius j) x ^ (kmCutoffPowerM hN p lam - pMax hN p)) =
        fun x ↦ |anisotropicBoxCutoffFun hN p d y (kmRadius j) x| ^
          (kmCutoffPowerM hN p lam - pMax hN p) :=
      funext fun x ↦ by rw [abs_of_nonneg (anisotropicBoxCutoffFun_nonneg hN p d y (kmRadius j) x)]
    rw [heq]
    exact (contDiff_anisotropicBoxCutoffFun hN p d y (kmRadius j)).continuous.abs.rpow_const
      fun _ ↦ Or.inr hm_sub.le
  refine Integrable.mono' (hv_int.const_mul (d ^ (-kmDecayExp hN p lam)))
    ((h1.const_mul _).mul h2.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hnn, hle⟩ := kmUnitIntegrand_nonneg_and_le hN hp hlam hlam_lt v y j hkj hd x
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  simpa only [sub_zero] using hle

private lemma continuousOn_kmLevelIntegral (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (θ : ℝ) (hlam : 0 < lam)
    (hlam_lt : lam < pMin hN p - 1) {v : E → ℝ}
    (hv_meas : AEStronglyMeasurable v
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)))
    (hv_int : IntegrableOn (fun x ↦ max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (j : ℕ) {kj : ℝ} (hkj : 0 ≤ kj) :
    ContinuousOn (fun d ↦ kmLevelIntegral hN p lam θ v y j kj (kj + d))
      (Set.Ici (kmRadius j)) := by
  set rj := kmRadius j
  have hrj_pos : 0 < rj := kmRadius_pos j
  set μ := (volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)
  have hm_sub := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  have hdec_pos := kmDecayExp_pos hN hp hlam.le
  have hF_meas : ∀ d ∈ Set.Ici rj,
      AEStronglyMeasurable (kmUnitIntegrand hN p lam v y j kj d) μ := fun d hd ↦
    (integrable_kmUnitIntegrand hN hp hlam hlam_lt hv_meas hv_int y j hkj
      (hrj_pos.trans_le hd)).aestronglyMeasurable
  have hF_bound : ∀ d ∈ Set.Ici rj, ∀ᵐ x ∂μ,
      ‖kmUnitIntegrand hN p lam v y j kj d x‖ ≤
        rj ^ (-kmDecayExp hN p lam) * max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)) := fun d hd ↦
    Filter.Eventually.of_forall fun x ↦ by
      have hd_ge : rj ≤ d := hd
      obtain ⟨hnn, hle⟩ := kmUnitIntegrand_nonneg_and_le hN hp hlam hlam_lt v y j hkj
        (hrj_pos.trans_le hd_ge) x
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; rw [sub_zero] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hrj_pos hd_ge (neg_nonpos.2 hdec_pos.le))
        (Real.rpow_nonneg (le_max_right _ _) _))
  have hF_cont : ∀ᵐ x ∂μ,
      ContinuousOn (fun d ↦ kmUnitIntegrand hN p lam v y j kj d x) (Set.Ici rj) :=
    Filter.Eventually.of_forall fun x ↦ by
      have hc_pow : ContinuousOn (fun d : ℝ ↦ d ^ (-kmDecayExp hN p lam)) (Set.Ici rj) :=
        continuousOn_id.rpow_const fun d hd ↦ Or.inl (hrj_pos.trans_le hd).ne'
      have hc_cut : ContinuousOn (fun d : ℝ ↦ anisotropicBoxCutoffFun hN p d y rj x)
          (Set.Ici rj) := by
        have heq : (fun d : ℝ ↦ anisotropicBoxCutoffFun hN p d y rj x) = fun d ↦
            ∏ i : Fin N, hermiteCutoff1D
              ((x.ofLp i - y.ofLp i) / (rj ^ (pMax hN p / p i) / d ^ ((pMax hN p - p i) / p i))) :=
          funext fun _ ↦ by
            rw [anisotropicBoxCutoffFun_def, boxCutoffFun_def]; simp [anisotropicBoxHalfSide_def]
        rw [heq]
        refine continuousOn_finsetProd_real Finset.univ fun i _ ↦
          contDiff_hermiteCutoff1D.continuous.comp_continuousOn ?_
        refine continuousOn_const.div ?_ fun d hd ↦
          (div_pos (Real.rpow_pos_of_pos hrj_pos _)
            (Real.rpow_pos_of_pos (hrj_pos.trans_le hd) _)).ne'
        exact continuousOn_const.div
          (continuousOn_id.rpow_const fun d hd ↦ Or.inl (hrj_pos.trans_le hd).ne')
          fun d hd ↦ (Real.rpow_pos_of_pos (hrj_pos.trans_le hd) _).ne'
      have hc_cut_pow : ContinuousOn
          (fun d : ℝ ↦ anisotropicBoxCutoffFun hN p d y rj x ^
            (kmCutoffPowerM hN p lam - pMax hN p)) (Set.Ici rj) :=
        (hc_cut.abs.rpow_const fun _ _ ↦ Or.inr hm_sub.le).congr fun d _ ↦ by
          dsimp only; rw [abs_of_nonneg (anisotropicBoxCutoffFun_nonneg hN p d y rj x)]
      exact (hc_pow.mul continuousOn_const).mul hc_cut_pow
  exact (continuousOn_const.mul
    (MeasureTheory.continuousOn_of_dominated hF_meas hF_bound (hv_int.const_mul _) hF_cont)).congr
      fun d hd ↦ kmLevelIntegral_eq_unitCube_integral hN hp θ hlam hlam_lt v hy j kj hd

private lemma kmLevelIntegral_zero_step_le_half_kappa (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam κ θ : ℝ} (hlam : 0 < lam)
    (hlam_lt : lam < pMin hN p - 1) (hκ : 0 < κ) (hθ : 0 < θ)
    {v : E → ℝ} (hv_meas : AEStronglyMeasurable v
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)))
    (hv_int : IntegrableOn (fun x ↦ max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) :
    let k0 := kmLevel hN p lam κ θ v y 0
    kmLevelIntegral hN p lam θ v y 0 k0 (k0 + kmStepRatio hN p lam * k0) ≤ κ / 2 := by
  intro k0
  have hk0_ge1 : 1 ≤ k0 := by dsimp [k0]; rw [kmLevel_zero]; exact le_max_right _ _
  have hk0_geI : kmInitI hN p lam κ θ v y ≤ k0 := by
    dsimp [k0]; rw [kmLevel_zero]; exact le_max_left _ _
  have hc0 : 1 < kmStepRatio hN p lam := one_lt_kmStepRatio hN hp hlam.le
  set d := kmStepRatio hN p lam * k0
  have hd_ge1 : 1 < d := by dsimp [d]; nlinarith
  have hd_pos : 0 < d := zero_lt_one.trans hd_ge1
  have hr0_le_d : kmRadius 0 ≤ d := by rw [kmRadius_zero]; linarith
  have hm_sub := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  have hdec_pos := kmDecayExp_pos hN hp hlam.le
  set B₁ := (openCube (0 : Fin N → ℝ) 1 : Set E)
  set Qhalf := (openCube y.ofLp (1 / 2) : Set E)
  have hB0_sub : (anisotropicBox hN p d y (kmRadius 0) : Set E) ⊆ Qhalf := by
    simpa [Qhalf, kmRadius_zero] using
      SetLike.coe_subset_coe.2 (anisotropicBox_subset_openCube hN hp y (by norm_num)
        (by linarith : (1 / 2 : ℝ) ≤ d))
  have hQhalf_sub : Qhalf ⊆ B₁ := openCube_sub_unitCube hy (by norm_num) le_rfl
  have hQhalf_meas : MeasurableSet Qhalf := (openCube y.ofLp (1 / 2)).isOpen.measurableSet
  rw [kmLevelIntegral_eq_unitCube_integral hN hp θ hlam hlam_lt v hy 0 k0 hr0_le_d]
  have hlhs_int := integrable_kmUnitIntegrand hN hp hlam hlam_lt hv_meas hv_int y 0
    (zero_le_one.trans hk0_ge1) hd_pos
  have hint_le : ∫ x in B₁, kmUnitIntegrand hN p lam v y 0 k0 d x ≤
      d ^ (-kmDecayExp hN p lam) *
        ∫ x in Qhalf, max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
    calc _ ≤ ∫ x in B₁, d ^ (-kmDecayExp hN p lam) *
            Qhalf.indicator (fun z ↦ max (v z) 0 ^ ((1 + lam) * (pMax hN p - 1))) x := by
          refine integral_mono hlhs_int ((hv_int.indicator hQhalf_meas).const_mul _) fun x ↦ ?_
          by_cases hxQ : x ∈ Qhalf
          · rw [indicator_of_mem hxQ]
            simpa only [sub_zero] using (kmUnitIntegrand_nonneg_and_le hN hp hlam hlam_lt v y 0
              (zero_le_one.trans hk0_ge1) hd_pos x).2
          · have hxts : x ∉ tsupport (anisotropicBoxCutoffFun hN p d y (kmRadius 0)) :=
              fun h ↦ hxQ (hB0_sub (tsupport_anisotropicBoxCutoffFun_subset hN p hd_pos y
                (kmRadius_pos 0) h))
            rw [indicator_of_notMem hxQ, mul_zero]; dsimp only [kmUnitIntegrand]
            rw [image_eq_zero_of_notMem_tsupport hxts, Real.zero_rpow hm_sub.ne', mul_zero]
      _ = _ := by
          rw [integral_const_mul, setIntegral_indicator hQhalf_meas,
            inter_eq_self_of_subset_right hQhalf_sub]
  set J := ∫ x in Qhalf, max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1))
  have hJ_nn : 0 ≤ J := setIntegral_nonneg hQhalf_meas fun _ _ ↦
    Real.rpow_nonneg (le_max_right _ _) _
  have hI_pow : (θ ^ (-kmGamma1 hN p lam) * J) / κ ≤ k0 ^ kmDecayExp hN p lam := by
    have h1 := Real.rpow_le_rpow (kmInitI_nonneg hN p lam hκ hθ.le v y) hk0_geI hdec_pos.le
    rwa [kmInitI_def, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hdec_pos.ne', Real.rpow_one, div_mul_eq_mul_div] at h1
  have hk0_neg_bound : k0 ^ (-kmDecayExp hN p lam) * (θ ^ (-kmGamma1 hN p lam) * J) ≤ κ := by
    rw [Real.rpow_neg (zero_le_one.trans hk0_ge1),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hk0_ge1) _)]
    linarith [(div_le_iff₀ hκ).1 hI_pow]
  have hr0_inv : (kmRadius 0 ^ pMax hN p)⁻¹ = (2 : ℝ) ^ pMax hN p := by
    rw [kmRadius_zero, one_div, Real.inv_rpow zero_le_two, inv_inv]
  have hd_split : d ^ (-kmDecayExp hN p lam) =
      (kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam) * k0 ^ (-kmDecayExp hN p lam) :=
    Real.mul_rpow (zero_lt_one.trans hc0).le (zero_le_one.trans hk0_ge1)
  have hpre_nn := div_nonneg (Real.rpow_nonneg hθ.le (-kmGamma1 hN p lam))
    (Real.rpow_nonneg (kmRadius_pos 0).le (pMax hN p))
  calc (θ ^ (-kmGamma1 hN p lam) / kmRadius 0 ^ pMax hN p) *
        ∫ x in B₁, kmUnitIntegrand hN p lam v y 0 k0 d x
      ≤ (θ ^ (-kmGamma1 hN p lam) / kmRadius 0 ^ pMax hN p) * (d ^ (-kmDecayExp hN p lam) * J) :=
        mul_le_mul_of_nonneg_left hint_le hpre_nn
    _ = ((2 : ℝ) ^ pMax hN p * (kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam)) *
          (k0 ^ (-kmDecayExp hN p lam) * (θ ^ (-kmGamma1 hN p lam) * J)) := by
        rw [div_eq_mul_inv, hr0_inv, hd_split]; ring
    _ ≤ (1 / 2 : ℝ) * κ := by rw [two_rpow_mul_kmStepRatio_rpow_neg hN hp hlam.le]; linarith
    _ = κ / 2 := by ring

private lemma kmLevelIntegral_succ_step_le_half_kappa (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam κ θ : ℝ} (hlam : 0 < lam)
    (hlam_lt : lam < pMin hN p - 1) (hθ : 0 < θ)
    {v : E → ℝ} (hv_meas : AEStronglyMeasurable v
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)))
    (hv_int : IntegrableOn (fun x ↦ max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (j : ℕ) {kj prev : ℝ}
    (hkj : 0 ≤ kj) (hprev_r : kmRadius j ≤ prev)
    (hih : kmLevelIntegral hN p lam θ v y j kj (kj + prev) ≤ κ) :
    kmLevelIntegral hN p lam θ v y (j + 1) (kj + prev)
      (kj + prev + kmStepRatio hN p lam * prev) ≤ κ / 2 := by
  have hprev_pos : 0 < prev := (kmRadius_pos j).trans_le hprev_r
  have hc0 : 1 < kmStepRatio hN p lam := one_lt_kmStepRatio hN hp hlam.le
  set d := kmStepRatio hN p lam * prev
  have hd_ge_half : prev / 2 ≤ d := by dsimp [d]; nlinarith
  have hr_succ_le_d : kmRadius (j + 1) ≤ d := by rw [kmRadius_succ]; linarith
  have hd_pos : 0 < d := (kmRadius_pos (j + 1)).trans_le hr_succ_le_d
  have hm_sub := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  obtain ⟨_, hcut1⟩ := box_succ_subset_and_cutoff_eq_one hN hp y j hprev_pos hd_ge_half
  let B₁ := (openCube (0 : Fin N → ℝ) 1 : Set E)
  rw [kmLevelIntegral_eq_unitCube_integral hN hp θ hlam hlam_lt v hy (j + 1) (kj + prev)
    hr_succ_le_d]
  have hlhs_int := integrable_kmUnitIntegrand hN hp hlam hlam_lt hv_meas hv_int y (j + 1)
    (add_nonneg hkj hprev_pos.le) hd_pos
  have hrhs_int := integrable_kmUnitIntegrand hN hp hlam hlam_lt hv_meas hv_int y j hkj hprev_pos
  have hd_split : d ^ (-kmDecayExp hN p lam) =
      (kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam) * prev ^ (-kmDecayExp hN p lam) :=
    Real.mul_rpow (zero_lt_one.trans hc0).le hprev_pos.le
  have hint_le : ∫ x in B₁, kmUnitIntegrand hN p lam v y (j + 1) (kj + prev) d x ≤
      (kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam) *
        ∫ x in B₁, kmUnitIntegrand hN p lam v y j kj prev x := by
    rw [← integral_const_mul]
    refine integral_mono hlhs_int (hrhs_int.const_mul _) fun x ↦ ?_
    by_cases hx : x ∈ (anisotropicBox hN p d y (kmRadius (j + 1)) : Set E)
    · obtain ⟨_, hbound⟩ := kmUnitIntegrand_nonneg_and_le hN hp hlam hlam_lt v y (j + 1)
        (le_add_of_nonneg_right hprev_pos.le : kj ≤ kj + prev) hd_pos x
      have h1 : kmUnitIntegrand hN p lam v y j kj prev x =
          prev ^ (-kmDecayExp hN p lam) * max (v x - kj) 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
        simp [kmUnitIntegrand, hcut1 x hx]
      rw [h1]; exact hbound.trans_eq (by rw [hd_split]; ring)
    · have hxts : x ∉ tsupport (anisotropicBoxCutoffFun hN p d y (kmRadius (j + 1))) :=
        fun h ↦ hx (tsupport_anisotropicBoxCutoffFun_subset hN p hd_pos y
          (kmRadius_pos (j + 1)) h)
      have h0 : kmUnitIntegrand hN p lam v y (j + 1) (kj + prev) d x = 0 := by
        dsimp only [kmUnitIntegrand]
        rw [image_eq_zero_of_notMem_tsupport hxts, Real.zero_rpow hm_sub.ne', mul_zero]
      rw [h0]
      exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hc0).le _)
        (kmUnitIntegrand_nonneg_and_le hN hp hlam hlam_lt v y j le_rfl hprev_pos x).1
  have hr_pow : kmRadius (j + 1) ^ pMax hN p = kmRadius j ^ pMax hN p / (2 : ℝ) ^ pMax hN p := by
    rw [kmRadius_succ, Real.div_rpow (kmRadius_pos j).le zero_le_two]
  have hprev_eq := kmLevelIntegral_eq_unitCube_integral hN hp θ hlam hlam_lt v hy j kj hprev_r
  have hpre_nn := div_nonneg (Real.rpow_nonneg hθ.le (-kmGamma1 hN p lam))
    (Real.rpow_nonneg (kmRadius_pos (j + 1)).le (pMax hN p))
  calc (θ ^ (-kmGamma1 hN p lam) / kmRadius (j + 1) ^ pMax hN p) *
        ∫ x in B₁, kmUnitIntegrand hN p lam v y (j + 1) (kj + prev) d x
      ≤ (θ ^ (-kmGamma1 hN p lam) / kmRadius (j + 1) ^ pMax hN p) *
          ((kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam) *
            ∫ x in B₁, kmUnitIntegrand hN p lam v y j kj prev x) :=
        mul_le_mul_of_nonneg_left hint_le hpre_nn
    _ = ((2 : ℝ) ^ pMax hN p * (kmStepRatio hN p lam) ^ (-kmDecayExp hN p lam)) *
          kmLevelIntegral hN p lam θ v y j kj (kj + prev) := by
        rw [hprev_eq, hr_pow]
        have hrj_ne := (Real.rpow_pos_of_pos (kmRadius_pos j) (pMax hN p)).ne'
        have h2_ne := (Real.rpow_pos_of_pos two_pos (pMax hN p)).ne'
        field_simp [hrj_ne, h2_ne]; rfl
    _ ≤ (1 / 2 : ℝ) * κ := by rw [two_rpow_mul_kmStepRatio_rpow_neg hN hp hlam.le]; linarith
    _ = κ / 2 := by ring

private lemma kmNextStep_levelIntegral_le_kappa (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam κ θ : ℝ} (hlam : 0 < lam)
    (hlam_lt : lam < pMin hN p - 1) (hκ : 0 < κ)
    {v : E → ℝ} (hv_meas : AEStronglyMeasurable v
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)))
    (hv_int : IntegrableOn (fun x ↦ max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (j : ℕ) {kj prev : ℝ}
    (hkj : 0 ≤ kj) (hrj : kmRadius j ≤ prev / 2)
    (hright : kmLevelIntegral hN p lam θ v y j kj (kj + kmStepRatio hN p lam * prev) ≤ κ / 2) :
    kmLevelIntegral hN p lam θ v y j kj (kj + kmNextStep hN p lam κ θ v y j kj prev) ≤ κ := by
  classical
  have hprev : 0 < prev := by linarith [kmRadius_pos j]
  have hc0 : 1 < kmStepRatio hN p lam := one_lt_kmStepRatio hN hp hlam.le
  have hab : prev / 2 ≤ kmStepRatio hN p lam * prev := by nlinarith
  dsimp only [kmNextStep]
  by_cases h1 : kmLevelIntegral hN p lam θ v y j kj (kj + prev / 2) ≤ κ
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have hcont : ContinuousOn (fun d ↦ kmLevelIntegral hN p lam θ v y j kj (kj + d))
        (Set.Icc (prev / 2) (kmStepRatio hN p lam * prev)) :=
      (continuousOn_kmLevelIntegral hN hp θ hlam hlam_lt hv_meas hv_int hy j hkj).mono
        fun _ hd ↦ hrj.trans hd.1
    obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc' hab hcont ⟨by linarith, le_of_not_ge h1⟩
    have hexists : ∃ d ∈ Set.Icc (prev / 2) (kmStepRatio hN p lam * prev),
        kmLevelIntegral hN p lam θ v y j kj (kj + d) = κ := ⟨d, hd_mem, hd_eq⟩
    simp only [hexists, ↓reduceDIte]
    exact (Classical.choose_spec hexists).2.le

/-- Inductive level-integral bound `\label{eq3.14}`: `A_j(k_{j + 1}) ≤ κ` for every `j : ℕ`. -/
theorem kmLevelIntegral_le_kappa (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam κ θ : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) (hκ : 0 < κ) (hθ : 0 < θ)
    {v : E → ℝ} (hv_meas : AEStronglyMeasurable v
      ((volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E)))
    (hv_int : IntegrableOn (fun x ↦ max (v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
      (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (j : ℕ) :
    kmLevelIntegral hN p lam θ v y j (kmLevel hN p lam κ θ v y j)
      (kmLevel hN p lam κ θ v y (j + 1)) ≤ κ := by
  induction j with
  | zero =>
    rw [kmLevel_succ]
    change kmLevelIntegral hN p lam θ v y 0 (kmLevel hN p lam κ θ v y 0)
      (kmLevel hN p lam κ θ v y 0 + kmNextStep hN p lam κ θ v y 0
        (kmLevel hN p lam κ θ v y 0) (kmLevel hN p lam κ θ v y 0)) ≤ κ
    have hk0_ge1 := one_le_kmLevel hN hp hlam.le κ θ v y 0
    exact kmNextStep_levelIntegral_le_kappa hN hp hlam hlam_lt hκ hv_meas hv_int hy 0
      (zero_le_one.trans hk0_ge1) (by rw [kmRadius_zero]; linarith)
      (kmLevelIntegral_zero_step_le_half_kappa hN hp hlam hlam_lt hκ hθ hv_meas hv_int hy)
  | succ j ih =>
    rw [kmLevel_succ] at ih; rw [kmLevel_succ hN p lam κ θ v y (j + 1)]
    change kmLevelIntegral hN p lam θ v y (j + 1) (kmLevel hN p lam κ θ v y (j + 1))
      (kmLevel hN p lam κ θ v y (j + 1) + kmNextStep hN p lam κ θ v y (j + 1)
        (kmLevel hN p lam κ θ v y (j + 1)) (kmDelta hN p lam κ θ v y j)) ≤ κ
    have hrj := kmRadius_le_kmDelta hN hp hlam.le κ θ v y j
    have hright := kmLevelIntegral_succ_step_le_half_kappa hN hp hlam hlam_lt hθ hv_meas hv_int
      hy j (zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ v y j)) hrj ih
    exact kmNextStep_levelIntegral_le_kappa hN hp hlam hlam_lt hκ hv_meas hv_int hy (j + 1)
      (zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ v y (j + 1)))
      (by rw [kmRadius_succ]; linarith) (by simpa only [kmLevel_succ] using hright)

end Sequences

/-! ### Auxiliary Function `W(σ)` (`\label{eq3.20}`) -/

section AuxW

/-- Auxiliary function `W(σ) = (p_1 / (p_1 - 1 - λ)) * ((1 + max σ 0) ^ ((p_1 - 1 - λ) / p_1) - 1)`
from Section 3.5 (`\label{eq3.20}`). -/
def kmAuxW (p1 lam σ : ℝ) : ℝ :=
  (p1 / (p1 - 1 - lam)) * ((1 + max σ 0) ^ ((p1 - 1 - lam) / p1) - 1)

/-- Definitional formula for `kmAuxW`. -/
theorem kmAuxW_def (p1 lam σ : ℝ) :
    kmAuxW p1 lam σ = (p1 / (p1 - 1 - lam)) * ((1 + max σ 0) ^ ((p1 - 1 - lam) / p1) - 1) := by
  rfl

/-- `kmAuxW p1 lam 0 = 0`. -/
@[simp, grind =]
theorem kmAuxW_zero (p1 lam : ℝ) : kmAuxW p1 lam 0 = 0 := by simp [kmAuxW_def]

/-- Nonnegativity of `kmAuxW` when `0 < p1` and `lam < p1 - 1`. -/
theorem kmAuxW_nonneg {p1 lam : ℝ} (hp1 : 0 < p1) (hlam_lt : lam < p1 - 1) (σ : ℝ) :
    0 ≤ kmAuxW p1 lam σ := by
  rw [kmAuxW_def]
  exact mul_nonneg (div_nonneg hp1.le (by linarith)) (sub_nonneg.2
    (Real.one_le_rpow (le_add_of_nonneg_right (le_max_right _ _))
      (div_nonneg (by linarith) hp1.le)))

private lemma hasDerivAt_kmAuxW_pos {p1 lam s : ℝ} (hp1 : 0 < p1) (hlam_lt : lam < p1 - 1)
    (hs : -1 < s) :
    HasDerivAt (fun u : ℝ ↦ (p1 / (p1 - 1 - lam)) * ((1 + u) ^ ((p1 - 1 - lam) / p1) - 1))
      ((1 + s) ^ (-(1 + lam) / p1)) s := by
  have hsub : p1 - 1 - lam ≠ 0 := (by linarith : 0 < p1 - 1 - lam).ne'
  have hpos : 0 < 1 + s := by linarith
  have hd := (((hasDerivAt_id s).const_add 1).rpow_const
    (p := (p1 - 1 - lam) / p1) (Or.inl hpos.ne')).sub_const 1
  refine (hd.const_mul (p1 / (p1 - 1 - lam))).congr_deriv ?_
  simp only [id_eq]
  have hexp : (p1 - 1 - lam) / p1 - 1 = -(1 + lam) / p1 := by field_simp [hp1.ne']; ring
  rw [hexp]; field_simp [hp1.ne', hsub]

/-- Integral representation `W(σ) = ∫ s in 0..σ, (1 + s) ^ (-(1 + λ) / p_1)` for `0 ≤ σ`. -/
theorem kmAuxW_eq_intervalIntegral {p1 lam σ : ℝ} (hp1 : 0 < p1) (hlam_lt : lam < p1 - 1)
    (hσ : 0 ≤ σ) :
    kmAuxW p1 lam σ = ∫ s in (0 : ℝ)..σ, (1 + s) ^ (-(1 + lam) / p1) := by
  have hderiv : ∀ s ∈ Set.uIcc 0 σ,
      HasDerivAt (fun u : ℝ ↦ (p1 / (p1 - 1 - lam)) * ((1 + u) ^ ((p1 - 1 - lam) / p1) - 1))
        ((1 + s) ^ (-(1 + lam) / p1)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hσ] at hs
    exact hasDerivAt_kmAuxW_pos hp1 hlam_lt (by linarith [hs.1])
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-(1 + lam) / p1)) (Set.uIcc 0 σ) := by
    rw [Set.uIcc_of_le hσ]
    exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by linarith [hs.1] : 1 + s ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    kmAuxW_def, max_eq_left hσ]
  simp

/-- Upper bound in `\label{eq3.20}`:
`W(σ) ≤ (p_1 / (p_1 - 1 - λ)) * (1 + σ) ^ ((p_1 - 1 - λ) / p_1)` for `0 ≤ σ`. -/
theorem kmAuxW_le {p1 lam σ : ℝ} (hp1 : 0 < p1) (hlam_lt : lam < p1 - 1) (hσ : 0 ≤ σ) :
    kmAuxW p1 lam σ ≤ (p1 / (p1 - 1 - lam)) * (1 + σ) ^ ((p1 - 1 - lam) / p1) := by
  rw [kmAuxW_def, max_eq_left hσ]
  nlinarith [div_pos hp1 (by linarith : 0 < p1 - 1 - lam)]

/-- Lower bound in `\label{eq3.20}`: for `0 < ε ≤ σ`,
`(ε / (1 + ε)) ^ ((1 + λ) / p_1) * σ ^ ((p_1 - 1 - λ) / p_1) ≤ W(σ)`. -/
theorem kmAuxW_ge_of_le {p1 lam ε σ : ℝ} (hp1 : 0 < p1) (hlam : 0 < lam)
    (hlam_lt : lam < p1 - 1) (hε : 0 < ε) (hσ : ε ≤ σ) :
    (ε / (1 + ε)) ^ ((1 + lam) / p1) * σ ^ ((p1 - 1 - lam) / p1) ≤ kmAuxW p1 lam σ := by
  have hσ0 : 0 ≤ σ := hε.le.trans hσ
  have hσ_pos : 0 < σ := hε.trans_le hσ
  rw [kmAuxW_eq_intervalIntegral hp1 hlam_lt hσ0]
  set c : ℝ := ((1 + ε) / ε * σ) ^ (-(1 + lam) / p1)
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-(1 + lam) / p1)) (Set.Icc 0 σ) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by linarith [hs.1] : 1 + s ≠ 0)
  have hmono : ∫ _s in (0 : ℝ)..σ, c ≤ ∫ s in (0 : ℝ)..σ, (1 + s) ^ (-(1 + lam) / p1) := by
    refine intervalIntegral.integral_mono_on hσ0 (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable_of_Icc hσ0) fun s hs ↦ ?_
    have hle_base : 1 + s ≤ (1 + ε) / ε * σ := by
      have hdiv : 1 ≤ σ / ε := (one_le_div hε).2 hσ
      have hcalc : (1 + ε) / ε * σ = σ / ε + σ := by field_simp [hε.ne']
      linarith [hs.2]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) hle_base
      (by rw [neg_div]; exact neg_nonpos.2 (div_nonneg (by linarith) hp1.le))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  refine le_trans ?_ hmono
  dsimp only [c]
  have hσ_comb : σ * σ ^ (-(1 + lam) / p1) = σ ^ ((p1 - 1 - lam) / p1) := by
    calc σ * σ ^ (-(1 + lam) / p1)
        = σ ^ (1 : ℝ) * σ ^ (-(1 + lam) / p1) := by rw [Real.rpow_one]
      _ = σ ^ ((p1 - 1 - lam) / p1) := by
          rw [← Real.rpow_add hσ_pos]; congr 1; field_simp [hp1.ne']; ring
  rw [Real.mul_rpow (by positivity) hσ0,
    show ((1 + ε) / ε) ^ (-(1 + lam) / p1) = (ε / (1 + ε)) ^ ((1 + lam) / p1) by
      rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]]
  exact (by rw [← hσ_comb]; ring :
    (ε / (1 + ε)) ^ ((1 + lam) / p1) * σ ^ ((p1 - 1 - lam) / p1) =
      σ * ((ε / (1 + ε)) ^ ((1 + lam) / p1) * σ ^ (-(1 + lam) / p1))).le

/-- Globally `C¹` extension of `kmAuxW` agreeing with `kmAuxW p1 lam t` for `0 ≤ t` and equal to
`t` for `t ≤ 0` (so `deriv = 1` on `(-∞, 0]`, globally `1`-Lipschitz). -/
def kmSmoothW (p1 lam t : ℝ) : ℝ := by
  classical exact if 0 < t then kmAuxW p1 lam t else t

/-- `kmSmoothW p1 lam 0 = 0`. -/
@[simp, grind =]
theorem kmSmoothW_zero (p1 lam : ℝ) : kmSmoothW p1 lam 0 = 0 := by simp [kmSmoothW]

/-- Agreement of `kmSmoothW` with `kmAuxW` on `[0, ∞)`. -/
theorem kmSmoothW_of_nonneg {p1 lam t : ℝ} (ht : 0 ≤ t) :
    kmSmoothW p1 lam t = kmAuxW p1 lam t := by
  rcases eq_or_lt_of_le ht with rfl | hpos <;> simp [kmSmoothW, *]

/-- Derivative formula for `kmSmoothW`. -/
theorem hasDerivAt_kmSmoothW {p1 lam : ℝ} (hp1 : 0 < p1) (hlam_lt : lam < p1 - 1)
    (t : ℝ) : HasDerivAt (kmSmoothW p1 lam) ((1 + max t 0) ^ (-(1 + lam) / p1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, add_zero, Real.one_rpow]
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [kmSmoothW, not_lt.2 (Set.mem_Iio.1 hs).le]
  · rw [max_self, add_zero, Real.one_rpow]
    have hleft : HasDerivWithinAt (kmSmoothW p1 lam) 1 (Iic 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp [kmSmoothW, not_lt.2 (Set.mem_Iic.1 hs)]) (by simp [kmSmoothW])
    have hright : HasDerivWithinAt (kmSmoothW p1 lam) 1 (Ici 0) 0 := by
      have hr0 := hasDerivAt_kmAuxW_pos hp1 hlam_lt (s := 0) (by norm_num)
      rw [add_zero, Real.one_rpow] at hr0
      exact hr0.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          rw [kmSmoothW_of_nonneg (Set.mem_Ici.1 hs), kmAuxW_def, max_eq_left (Set.mem_Ici.1 hs)])
        (by simp [kmSmoothW])
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [max_eq_left ht.le]
    refine (hasDerivAt_kmAuxW_pos hp1 hlam_lt (by linarith : -1 < t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : 0 ≤ s := (Set.mem_Ioi.1 hs).le
    rw [kmSmoothW_of_nonneg hs0, kmAuxW_def, max_eq_left hs0]

/-- `kmSmoothW p1 lam` is `C¹` on `ℝ`. -/
theorem contDiff_kmSmoothW {p1 lam : ℝ} (hp1 : 0 < p1) (hlam_lt : lam < p1 - 1) :
    ContDiff ℝ 1 (kmSmoothW p1 lam) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_kmSmoothW hp1 hlam_lt t).differentiableAt, ?_⟩
  rw [show deriv (kmSmoothW p1 lam) = fun t : ℝ ↦ (1 + max t 0) ^ (-(1 + lam) / p1) from
    funext fun t ↦ (hasDerivAt_kmSmoothW hp1 hlam_lt t).deriv]
  exact Continuous.rpow_const (continuous_const.add (continuous_id.max continuous_const))
    fun t ↦ Or.inl (by linarith [le_max_right t 0] : 1 + max t 0 ≠ 0)

/-- Uniform `1`-Lipschitz derivative bound `‖deriv (kmSmoothW p1 lam) t‖₊ ≤ 1`. -/
theorem deriv_kmSmoothW_nnnorm_le {p1 lam : ℝ} (hp1 : 0 < p1) (hlam : 0 < lam)
    (hlam_lt : lam < p1 - 1) (t : ℝ) : ‖deriv (kmSmoothW p1 lam) t‖₊ ≤ 1 := by
  rw [(hasDerivAt_kmSmoothW hp1 hlam_lt t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [le_max_right t 0]) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (le_max_right t 0))
    (by rw [neg_div]; exact neg_nonpos.2 (div_nonneg (by linarith) hp1.le))

end AuxW

end Papers.arxiv_2505_03381

end
