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

public import Papers.arxiv_2505_03381.Oscillation
public import Papers.arxiv_2505_03381.Errata

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuity of Bounded Weak Solutions, Proof of Theorem 1.1 (`\label{th1.1}`)

This module formalizes Section 4 (`\label{eq4.1}`--`\label{eq4.6}`), Theorem 1.1 (`\label{th1.1}`),
its isotropic `$N$`-Laplacian specialization (`main.tex:178--180`), and a joint intended-domain
non-vacuity witness built on `sec3Sol` from `Errata.lean`.

Note: although `main.tex:98` introduces `Ω` as an open bounded set, the Section 4 oscillation decay
argument is purely local on open cubes `openCube x₀.ofLp R ⊆ Ω`, so Theorem 1.1
(`continuous_preciseRepresentative_of_isBoundedWeakSolution`) holds for arbitrary open sets `Ω`.

## Main declarations

* `oscEta`, `oscEta_pos`, `oscEta_le_half`, `anisotropicBox_eta_subset_half`.
* `oscIterRadius`, `oscIterOmega`, `oscIterShiftedBound`, `oscIterOmega_le_nu0`,
  `oscIterQuantitativeDecay` (`\label{eq4.3}`--`\label{eq4.6}`).
* `tendsto_essOscOn_ball_zero_of_isBoundedWeakSolution`.
* `continuous_preciseRepresentative_of_isBoundedWeakSolution` (`\label{th1.1}`).
* `continuous_preciseRepresentative_isotropicNLaplacian` (isotropic remark, `main.tex:178--180`).
* `isWolffPotentialVanishing_sec3Source`, `theorem1_1_intended_domain_nonvacuous`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 4 (`\label{eq4.1}`--`\label{eq4.6}`): `oscEta`, `oscIterRadius`, `oscIterOmega`,
    `oscIterShiftedBound`, `oscIterOmega_le_nu0`, `oscIterQuantitativeDecay`,
    `tendsto_essOscOn_ball_zero_of_isBoundedWeakSolution`.
  * Theorem 1.1 (`\label{th1.1}`): `continuous_preciseRepresentative_of_isBoundedWeakSolution`.
  * Section 1 Remark (`main.tex:178--180`): `continuous_preciseRepresentative_isotropicNLaplacian`.

## Formalization notes

See `Papers/arxiv-2505.03381/Errata.lean`: in Section 4 (`main.tex:679--687`), the printed dyadic
factors `2^{-j}`, `2^{-m}` reflect `r_j = η^j ρ_0` with step ratio `η ∈ (0, 1 / 2]` (`oscEta`),
and line 683 drops `C_*` before `θ(ρ_j) ∑ β^i`; both are stated cleanly with exact `η` and
`C_* / (1 - β)` in `oscIterShiftedBound` and `oscIterQuantitativeDecay`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Section 4: Iteration Constants, Inductive Oscillation Bounds, and Decay -/

section Section4Iteration

/-- Radius contraction factor `η = (1 / 2) * β ^ ((p_N - p_1) / p_N) ∈ (0, 1 / 2]` (`main.tex:657`).
-/
def oscEta (hN : 1 ≤ N) (p : Fin N → ℝ) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * β ^ ((pMax hN p - pMin hN p) / pMax hN p)

/-- Definitional formula for `oscEta`. -/
theorem oscEta_def (hN : 1 ≤ N) (p : Fin N → ℝ) (β : ℝ) :
    oscEta hN p β = (1 / 2 : ℝ) * β ^ ((pMax hN p - pMin hN p) / pMax hN p) := by rfl

/-- Positivity `0 < oscEta hN p β` for `0 < β`. -/
theorem oscEta_pos (hN : 1 ≤ N) (p : Fin N → ℝ) {β : ℝ} (hβ : 0 < β) : 0 < oscEta hN p β :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos hβ _)

/-- Upper bound `oscEta hN p β ≤ 1 / 2` for `0 < β < 1` under `IsAnisotropicExponents p`. -/
theorem oscEta_le_half (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) : oscEta hN p β ≤ 1 / 2 := by
  have hpmax : 0 < pMax hN p := zero_lt_one.trans (one_lt_pMax hN hp)
  have hexp : 0 ≤ (pMax hN p - pMin hN p) / pMax hN p :=
    div_nonneg (sub_nonneg.2 (pMin_le_pMax hN hp.monotone)) hpmax.le
  rw [oscEta_def]
  exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one hβ0.le hβ1.le hexp)

/-- Strict upper bound `oscEta hN p β < 1` for `0 < β < 1` under `IsAnisotropicExponents p`. -/
theorem oscEta_lt_one (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) : oscEta hN p β < 1 :=
  (oscEta_le_half hN hp hβ0 hβ1).trans_lt (by norm_num)

/-- Key half-box inclusion (`main.tex:656--661`): if `β * ω₀ ≤ ω₁` (`0 < ω₀`, `0 < β < 1`) and
`ρ > 0`, then `anisotropicBox hN p ω₁ x₀ (oscEta hN p β * ρ) ≤ anisotropicBox hN p ω₀ x₀ (ρ / 2)`.
-/
theorem anisotropicBox_eta_subset_half (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {β ω₀ ω₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hω₀ : 0 < ω₀) (hω₁ : β * ω₀ ≤ ω₁) (x₀ : E)
    {ρ : ℝ} (hρ : 0 < ρ) :
    anisotropicBox hN p ω₁ x₀ (oscEta hN p β * ρ) ≤ anisotropicBox hN p ω₀ x₀ (ρ / 2) := by
  have hω₁_pos : 0 < ω₁ := (mul_pos hβ0 hω₀).trans_le hω₁
  have hmono_ω := anisotropicBox_antitone_omega hN hp (mul_pos hβ0 hω₀) hω₁ x₀
    (mul_pos (oscEta_pos hN p hβ0) hρ).le
  refine hmono_ω.trans ?_
  rw [anisotropicBox_def, anisotropicBox_def]
  refine openBox_mono fun i ↦ ?_
  have hpi : 0 < p i := hp.pos i
  have hpmax : 0 < pMax hN p := zero_lt_one.trans (one_lt_pMax hN hp)
  have h_eta_ratio : oscEta hN p β ^ (pMax hN p / p i) / β ^ ((pMax hN p - p i) / p i) ≤
      (1 / 2 : ℝ) ^ (pMax hN p / p i) := by
    rw [oscEta_def, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hβ0.le _),
      ← Real.rpow_mul hβ0.le, mul_div_assoc, ← Real.rpow_sub hβ0]
    have hexp_eq : (pMax hN p - pMin hN p) / pMax hN p * (pMax hN p / p i) -
        (pMax hN p - p i) / p i = (p i - pMin hN p) / p i := by
      field_simp [hpmax.ne', hpi.ne']; ring
    rw [hexp_eq]
    have hpow_le : β ^ ((p i - pMin hN p) / p i) ≤ 1 :=
      Real.rpow_le_one hβ0.le hβ1.le (div_nonneg (sub_nonneg.2 (pMin_le hN hp.monotone i)) hpi.le)
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num) _) hpow_le
  have h1 : (oscEta hN p β * ρ) ^ (pMax hN p / p i) / (β * ω₀) ^ ((pMax hN p - p i) / p i) =
      (oscEta hN p β ^ (pMax hN p / p i) / β ^ ((pMax hN p - p i) / p i)) *
        (ρ ^ (pMax hN p / p i) / ω₀ ^ ((pMax hN p - p i) / p i)) := by
    rw [Real.mul_rpow (oscEta_pos hN p hβ0).le hρ.le, Real.mul_rpow hβ0.le hω₀.le]
    ring
  have h2 : (ρ / 2) ^ (pMax hN p / p i) / ω₀ ^ ((pMax hN p - p i) / p i) =
      (1 / 2 : ℝ) ^ (pMax hN p / p i) *
        (ρ ^ (pMax hN p / p i) / ω₀ ^ ((pMax hN p - p i) / p i)) := by
    rw [show ρ / 2 = (1 / 2 : ℝ) * ρ by ring, Real.mul_rpow (by norm_num) hρ.le]
    ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right h_eta_ratio
    (div_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hω₀.le _))

/-- Section 4 radius sequence `ρ_n = η ^ n * ρ₀` (`\label{eq4.3}`). -/
def oscIterRadius (hN : 1 ≤ N) (p : Fin N → ℝ) (β ρ₀ : ℝ) (n : ℕ) : ℝ :=
  oscEta hN p β ^ n * ρ₀

/-- Definitional formula for `oscIterRadius`. -/
theorem oscIterRadius_def (hN : 1 ≤ N) (p : Fin N → ℝ) (β ρ₀ : ℝ) (n : ℕ) :
    oscIterRadius hN p β ρ₀ n = oscEta hN p β ^ n * ρ₀ := by rfl

/-- Initial radius `oscIterRadius ... 0 = ρ₀`. -/
@[simp]
theorem oscIterRadius_zero (hN : 1 ≤ N) (p : Fin N → ℝ) (β ρ₀ : ℝ) :
    oscIterRadius hN p β ρ₀ 0 = ρ₀ := by
  simp [oscIterRadius_def]

/-- Recursive step `oscIterRadius ... (n + 1) = oscEta * oscIterRadius ... n`. -/
theorem oscIterRadius_succ (hN : 1 ≤ N) (p : Fin N → ℝ) (β ρ₀ : ℝ) (n : ℕ) :
    oscIterRadius hN p β ρ₀ (n + 1) = oscEta hN p β * oscIterRadius hN p β ρ₀ n := by
  rw [oscIterRadius_def, oscIterRadius_def, pow_succ']; ring

/-- Positivity `0 < oscIterRadius hN p β ρ₀ n`. -/
theorem oscIterRadius_pos (hN : 1 ≤ N) (p : Fin N → ℝ) {β ρ₀ : ℝ} (hβ : 0 < β) (hρ₀ : 0 < ρ₀)
    (n : ℕ) : 0 < oscIterRadius hN p β ρ₀ n := by
  rw [oscIterRadius_def]
  exact mul_pos (pow_pos (oscEta_pos hN p hβ) n) hρ₀

/-- Antitonicity `m ≤ n → oscIterRadius ... n ≤ oscIterRadius ... m`. -/
theorem oscIterRadius_anti (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {β ρ₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ₀ : 0 < ρ₀) {m n : ℕ} (hmn : m ≤ n) :
    oscIterRadius hN p β ρ₀ n ≤ oscIterRadius hN p β ρ₀ m := by
  rw [oscIterRadius_def, oscIterRadius_def]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (oscEta_pos hN p hβ0).le (oscEta_lt_one hN hp hβ0 hβ1).le hmn) hρ₀.le

/-- Upper bound `oscIterRadius ... n ≤ ρ₀`. -/
theorem oscIterRadius_le (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {β ρ₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ₀ : 0 < ρ₀) (n : ℕ) :
    oscIterRadius hN p β ρ₀ n ≤ ρ₀ := by
  simpa using oscIterRadius_anti hN hp hβ0 hβ1 hρ₀ (Nat.zero_le n)

/-- Section 4 oscillation sequence `ω_n` (`\label{eq4.3}`):
`ω_0 = osc₀` and `ω_{n+1} = max (β * ω_n) (C_* * θ(ρ_n))`. -/
noncomputable def oscIterOmega (hN : 1 ≤ N) (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (K₁ K₂ M : ℝ) (x₀ : E) (ρ₀ ω₀ : ℝ) : ℕ → ℝ
  | 0 => ω₀
  | n + 1 =>
      let β := oscBeta hN p K₁ K₂ M
      max (β * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n)
        (oscConstStar hN p K₁ K₂ M *
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (oscIterRadius hN p β ρ₀ n))

@[simp]
private lemma oscIterOmega_zero (hN : 1 ≤ N) (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (K₁ K₂ M : ℝ) (x₀ : E) (ρ₀ ω₀ : ℝ) :
    oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ 0 = ω₀ := rfl

private lemma oscIterOmega_succ (hN : 1 ≤ N) (Ω : Opens E) (f : E → ℝ) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) (K₁ K₂ M : ℝ) (x₀ : E) (ρ₀ ω₀ : ℝ) (n : ℕ) :
    oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (n + 1) =
      max (oscBeta hN p K₁ K₂ M * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n)
        (oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
          (oscIterRadius hN p (oscBeta hN p K₁ K₂ M) ρ₀ n)) := rfl

private lemma oscIter_inductive_step (hN : 1 ≤ N) {Ω : Opens E} {a : Fin N → E → E → ℝ}
    {p : Fin N → ℝ} {K₁ K₂ M : ℝ} (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) (x₀ : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ₀ : openCube x₀.ofLp ρ₀ ≤ Ω) (htheta0 : anisotropicThetaPow Ω f p u x₀ ρ₀ ≤ 1)
    (hosc0 : ρ₀ ≤ essOscOn (openCube x₀.ofLp ρ₀ : Set E) (W1p.value u)) :
    let β := oscBeta hN p K₁ K₂ M
    let ω₀ := essOscOn (openCube x₀.ofLp ρ₀ : Set E) (W1p.value u)
    ∀ n : ℕ,
      0 < oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n ∧
      anisotropicBox hN p (oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n) x₀
          (oscIterRadius hN p β ρ₀ n) ≤
        openCube x₀.ofLp ρ₀ ∧
      essOscOn
          (anisotropicBox hN p (oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n) x₀
            (oscIterRadius hN p β ρ₀ n) : Set E)
          (W1p.value u) ≤
        oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n := by
  intro β ω₀ n
  have hp := ha.exponents
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  have hβ0 : 0 < β := oscBeta_pos hN hp hK₁ hK₂ M
  have hβ1 : β < 1 := oscBeta_lt_one hN hp hK₁ hK₂ M
  induction n with
  | zero =>
    have hω0_pos : 0 < ω₀ := hρ₀.trans_le hosc0
    have hbox0 : anisotropicBox hN p ω₀ x₀ (oscIterRadius hN p β ρ₀ 0) ≤ openCube x₀.ofLp ρ₀ := by
      rw [oscIterRadius_zero]
      exact anisotropicBox_subset_openCube hN hp x₀ hρ₀ hosc0
    have hV0_ne : volume (anisotropicBox hN p ω₀ x₀ (oscIterRadius hN p β ρ₀ 0) : Set E) ≠ 0 :=
      (volume_anisotropicBox_pos hN p hω0_pos x₀
        (oscIterRadius_pos hN p hβ0 hρ₀ 0)).ne'
    have hosc_le : essOscOn
        (anisotropicBox hN p ω₀ x₀ (oscIterRadius hN p β ρ₀ 0) : Set E) (W1p.value u) ≤ ω₀ :=
      essOscOn_mono_of_abs_le (SetLike.coe_subset_coe.2 hbox0) hV0_ne
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hQ₀) hu.ae_abs_le)
    exact ⟨hω0_pos, hbox0, hosc_le⟩
  | succ n ih =>
    obtain ⟨hωn_pos, hVn_sub, hVn_osc⟩ := ih
    let ρn := oscIterRadius hN p β ρ₀ n
    let ωn := oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n
    let ωn1 := oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (n + 1)
    have hρn_pos : 0 < ρn := oscIterRadius_pos hN p hβ0 hρ₀ n
    have hωn1_pos : 0 < ωn1 := lt_of_lt_of_le (mul_pos hβ0 hωn_pos) (le_max_left _ _)
    have hVnΩ : anisotropicBox hN p ωn x₀ ρn ≤ Ω := hVn_sub.trans hQ₀
    have htheta_n : anisotropicThetaPow Ω f p u x₀ ρn ≤ 1 :=
      (anisotropicThetaPow_mono Ω f p u x₀
        (oscIterRadius_le hN hp hβ0 hβ1 hρ₀ n)).trans htheta0
    have hdich := oscillationDichotomy hN ha hf hu x₀ hρn_pos hωn_pos hVnΩ htheta_n hVn_osc
    have hosc_half : essOscOn (anisotropicBox hN p ωn x₀ (ρn / 2) : Set E) (W1p.value u) ≤ ωn1 := by
      rcases hdich with h1 | h2
      · have hsub : (anisotropicBox hN p ωn x₀ (ρn / 2) : Set E) ⊆
            (anisotropicBox hN p ωn x₀ ρn : Set E) :=
          anisotropicBox_mono_radius hN hp hωn_pos.le x₀ (half_pos hρn_pos).le (by linarith)
        have hVhalf_ne : volume (anisotropicBox hN p ωn x₀ (ρn / 2) : Set E) ≠ 0 :=
          (volume_anisotropicBox_pos hN p hωn_pos x₀ (half_pos hρn_pos)).ne'
        have hmono := essOscOn_mono_of_abs_le hsub hVhalf_ne
          (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVnΩ) hu.ae_abs_le)
        exact hmono.trans (hVn_osc.trans (h1.trans (le_max_right _ _)))
      · exact h2.trans (le_max_left _ _)
    have hbox_sub : anisotropicBox hN p ωn1 x₀ (oscEta hN p β * ρn) ≤
        anisotropicBox hN p ωn x₀ (ρn / 2) :=
      anisotropicBox_eta_subset_half hN hp hβ0 hβ1 hωn_pos (le_max_left _ _) x₀ hρn_pos
    have hbox_sub_n : anisotropicBox hN p ωn1 x₀ (oscEta hN p β * ρn) ≤
        anisotropicBox hN p ωn x₀ ρn :=
      hbox_sub.trans (anisotropicBox_mono_radius hN hp hωn_pos.le x₀ (half_pos hρn_pos).le
        (by linarith))
    have hVn1_ne : volume (anisotropicBox hN p ωn1 x₀ (oscEta hN p β * ρn) : Set E) ≠ 0 :=
      (volume_anisotropicBox_pos hN p hωn1_pos x₀
        (mul_pos (oscEta_pos hN p hβ0) hρn_pos)).ne'
    have hosc_n1 : essOscOn
        (anisotropicBox hN p ωn1 x₀ (oscEta hN p β * ρn) : Set E) (W1p.value u) ≤ ωn1 :=
      (essOscOn_mono_of_abs_le (SetLike.coe_subset_coe.2 hbox_sub) hVn1_ne
        (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.2 ((anisotropicBox_mono_radius hN hp hωn_pos.le x₀
            (half_pos hρn_pos).le (by linarith)).trans hVnΩ)) hu.ae_abs_le)).trans hosc_half
    refine ⟨hωn1_pos, ?_, ?_⟩
    · rw [oscIterRadius_succ]; exact hbox_sub_n.trans hVn_sub
    · rw [oscIterRadius_succ]; exact hosc_n1

private lemma oscIterOmega_le_sum (hN : 1 ≤ N) {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {u : W1p (volume : Measure E) Ω 1} {K₁ K₂ M : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (x₀ : E) (ρ₀ : ℝ) {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀)
    (j m : ℕ) :
    let β := oscBeta hN p K₁ K₂ M
    oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j) ≤
      β ^ m * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j +
        oscConstStar hN p K₁ K₂ M * ∑ i ∈ Finset.range m,
          β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
            (oscIterRadius hN p β ρ₀ (j + i)) := by
  intro β
  have hβ0 : 0 ≤ β := (oscBeta_pos hN hp hK₁ hK₂ M).le
  have hCstar : 0 ≤ oscConstStar hN p K₁ K₂ M :=
    (zero_lt_one.trans (one_lt_oscConstStar hN hp hK₁ hK₂ M)).le
  induction m with
  | zero =>
    simp only [zero_add, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero, le_rfl]
  | succ m ih =>
    have hm1 : m + 1 + j = (m + j) + 1 := by omega
    rw [hm1, oscIterOmega_succ]
    have hθ_nn : 0 ≤ oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
        (oscIterRadius hN p β ρ₀ (m + j)) :=
      mul_nonneg hCstar (anisotropicTheta_nonneg _ _ _ _ _ _ _)
    have hsum_nn : 0 ≤ oscConstStar hN p K₁ K₂ M * ∑ i ∈ Finset.range m,
        β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
          (oscIterRadius hN p β ρ₀ (j + i)) :=
      mul_nonneg hCstar (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg hβ0 _) (anisotropicTheta_nonneg _ _ _ _ _ _ _))
    have hω_nn : ∀ k : ℕ, 0 ≤ oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ k := fun k ↦ by
      induction k with
      | zero => exact hω₀
      | succ k ihk =>
        rw [oscIterOmega_succ]
        exact le_max_of_le_left (mul_nonneg hβ0 ihk)
    have hle1 : β * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j) ≤
        β * (β ^ m * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j +
          oscConstStar hN p K₁ K₂ M * ∑ i ∈ Finset.range m,
            β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
              (oscIterRadius hN p β ρ₀ (j + i))) :=
      mul_le_mul_of_nonneg_left ih hβ0
    have hr_split : Finset.sum (Finset.range (m + 1)) (fun i ↦
          β ^ (m + 1 - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
            (oscIterRadius hN p β ρ₀ (j + i))) =
        (∑ i ∈ Finset.range m, β * (β ^ (m - 1 - i) *
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (oscIterRadius hN p β ρ₀ (j + i)))) +
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
            (oscIterRadius hN p β ρ₀ (m + j)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.1 hi
        have hexp : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
      · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_comm j m]
    have hle2 : β ^ (m + 1) * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j +
        oscConstStar hN p K₁ K₂ M * ∑ i ∈ Finset.range (m + 1),
          β ^ (m + 1 - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
            (oscIterRadius hN p β ρ₀ (j + i)) =
        β * (β ^ m * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j +
          oscConstStar hN p K₁ K₂ M * ∑ i ∈ Finset.range m,
            β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
              (oscIterRadius hN p β ρ₀ (j + i))) +
        oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
          (oscIterRadius hN p β ρ₀ (m + j)) := by
      rw [hr_split, ← Finset.mul_sum, pow_succ']
      ring
    rw [hle2]
    refine max_le (hle1.trans (le_add_of_nonneg_right hθ_nn))
      (le_add_of_nonneg_left (mul_nonneg hβ0 (add_nonneg (mul_nonneg (pow_nonneg hβ0 m)
        (hω_nn j)) hsum_nn)))

private lemma sum_pow_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, β ^ i ≤ (1 - β)⁻¹ := by
  have h1 : (1 - β) * ∑ i ∈ Finset.range m, β ^ i = 1 - β ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hpow_nn : 0 ≤ β ^ m := pow_nonneg hβ0 m
  have hpos : 0 < 1 - β := sub_pos.2 hβ1
  calc ∑ i ∈ Finset.range m, β ^ i = (1 - β ^ m) / (1 - β) := by
        rw [eq_div_iff hpos.ne', mul_comm]; exact h1
    _ ≤ 1 / (1 - β) := div_le_div_of_nonneg_right (by linarith) hpos.le
    _ = (1 - β)⁻¹ := one_div (1 - β)

/-- Uniform upper bound (`\label{eq4.4}`) and shifted bound (`\label{eq4.5}`):
`ω_{m+j} ≤ β^m * ω_j + (C_* / (1 - β)) * θ(ρ_j)`. -/
theorem oscIterShiftedBound (hN : 1 ≤ N) {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {u : W1p (volume : Measure E) Ω 1} {K₁ K₂ M : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (x₀ : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀)
    (htheta0 : anisotropicThetaPow Ω f p u x₀ ρ₀ ≤ 1) (j m : ℕ) :
    let β := oscBeta hN p K₁ K₂ M
    oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j) ≤
      β ^ m * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j +
        (oscConstStar hN p K₁ K₂ M / (1 - β)) *
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (oscIterRadius hN p β ρ₀ j) := by
  intro β
  have hβ0 : 0 < β := oscBeta_pos hN hp hK₁ hK₂ M
  have hβ1 : β < 1 := oscBeta_lt_one hN hp hK₁ hK₂ M
  have hCstar : 0 ≤ oscConstStar hN p K₁ K₂ M :=
    (zero_lt_one.trans (one_lt_oscConstStar hN hp hK₁ hK₂ M)).le
  have htop0 : anisotropicThetaPow Ω f p u x₀ ρ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top htheta0
  have hγ₀_nn : 0 ≤ oscGamma0 hN p := (zero_lt_one.trans (one_lt_oscGamma0 hN hp)).le
  have hle := oscIterOmega_le_sum hN (Ω := Ω) (f := f) hp (u := u) (M := M) hK₁ hK₂ x₀ ρ₀ hω₀ j m
  have hsum : ∑ i ∈ Finset.range m,
        β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
          (oscIterRadius hN p β ρ₀ (j + i)) ≤
      (1 - β)⁻¹ * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (oscIterRadius hN p β ρ₀ j) := by
    have hθ_mono : ∀ i ∈ Finset.range m,
        β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
          (oscIterRadius hN p β ρ₀ (j + i)) ≤
        β ^ (m - 1 - i) * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀
          (oscIterRadius hN p β ρ₀ j) := by
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0.le _)
      have htop_j : anisotropicThetaPow Ω f p u x₀ (oscIterRadius hN p β ρ₀ j) ≠ ⊤ := by
        refine ne_top_of_le_ne_top htop0 ?_
        exact anisotropicThetaPow_mono Ω f p u x₀ (oscIterRadius_le hN hp hβ0 hβ1 hρ₀ j)
      exact anisotropicTheta_mono hγ₀_nn x₀
        (oscIterRadius_anti hN hp hβ0 hβ1 hρ₀ (Nat.le_add_right j i)) htop_j
    have h1 := (Finset.sum_le_sum hθ_mono).trans_eq (Finset.sum_mul _ _ _).symm
    have h2 : ∑ i ∈ Finset.range m, β ^ (m - 1 - i) ≤ (1 - β)⁻¹ := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
      · simp [sub_nonneg.2 hβ1.le]
      · have hbij : ∑ i ∈ Finset.range m, β ^ (m - 1 - i) = ∑ k ∈ Finset.range m, β ^ k := by
          refine Finset.sum_bij (fun i _ ↦ m - 1 - i) ?_ ?_ ?_ fun _ _ ↦ rfl
          · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
          · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
          · intro b hb; rw [Finset.mem_range] at hb
            refine ⟨m - 1 - b, Finset.mem_range.2 (by omega), by omega⟩
        rw [hbij]
        exact sum_pow_le_inv_one_sub hβ0.le hβ1 m
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (anisotropicTheta_nonneg _ _ _ _ _ _ _))
  refine hle.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hsum hCstar
  rw [← mul_assoc, ← div_eq_mul_inv] at hmul
  exact add_le_add le_rfl hmul

/-- Uniform upper bound `ω_n ≤ (ω_0 + C_* * θ(ρ_0)) / (1 - β) = ν₀` (`\label{eq4.4}`). -/
theorem oscIterOmega_le_nu0 (hN : 1 ≤ N) {Ω : Opens E} {f : E → ℝ} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {K₁ K₂ M : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (u : W1p (volume : Measure E) Ω 1) (x₀ : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀)
    (htheta0 : anisotropicThetaPow Ω f p u x₀ ρ₀ ≤ 1) (n : ℕ) :
    let β := oscBeta hN p K₁ K₂ M
    oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ n ≤
      (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) /
        (1 - β) := by
  intro β
  have hβ0 : 0 < β := oscBeta_pos hN hp hK₁ hK₂ M
  have hβ1 : β < 1 := oscBeta_lt_one hN hp hK₁ hK₂ M
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have h := oscIterShiftedBound hN hp (u := u) (M := M) hK₁ hK₂ x₀ hρ₀ hω₀ htheta0 0 n
  simp only [add_zero, oscIterOmega_zero, oscIterRadius_zero] at h
  have hβn : β ^ n ≤ 1 / (1 - β) := by
    calc β ^ n ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
      _ ≤ 1 / (1 - β) := (le_div_iff₀ h1β).2 (by linarith)
  have hmul : β ^ n * ω₀ ≤ ω₀ / (1 - β) := by
    calc β ^ n * ω₀ ≤ (1 / (1 - β)) * ω₀ := mul_le_mul_of_nonneg_right hβn hω₀
      _ = ω₀ / (1 - β) := by ring
  have heq : (ω₀ + oscConstStar hN p K₁ K₂ M *
      anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) / (1 - β) =
      ω₀ / (1 - β) + (oscConstStar hN p K₁ K₂ M / (1 - β)) *
        anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀ := by ring
  rw [heq]
  exact h.trans (add_le_add hmul le_rfl)

private lemma exists_eta_adic_index {η ρ₀ r : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hρ₀ : 0 < ρ₀)
    (hr : 0 < r) (hrρ : r < ρ₀) :
    ∃ k : ℕ, η ^ (k + 1) * ρ₀ ≤ r ∧ r ≤ η ^ k * ρ₀ := by
  have hdiv_pos : 0 < r / ρ₀ := div_pos hr hρ₀
  have hdiv_lt : r / ρ₀ < 1 := (div_lt_one hρ₀).2 hrρ
  have hlog_neg : Real.log η < 0 := Real.log_neg hη0 hη1
  have hratio_nn : 0 ≤ Real.log (r / ρ₀) / Real.log η :=
    div_nonneg_of_nonpos (Real.log_nonpos hdiv_pos.le hdiv_lt.le) hlog_neg.le
  let k : ℕ := Nat.floor (Real.log (r / ρ₀) / Real.log η)
  have hk_le : (k : ℝ) ≤ Real.log (r / ρ₀) / Real.log η := Nat.floor_le hratio_nn
  have hk_gt : Real.log (r / ρ₀) / Real.log η < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : Real.log (r / ρ₀) ≤ (k : ℝ) * Real.log η := by
    rwa [le_div_iff_of_neg hlog_neg] at hk_le
  have h2 : ((k : ℝ) + 1) * Real.log η < Real.log (r / ρ₀) := by
    rwa [div_lt_iff_of_neg hlog_neg] at hk_gt
  have hpow1 : r / ρ₀ ≤ η ^ k := by
    rw [← Real.exp_log hdiv_pos, ← Real.rpow_natCast η k, Real.rpow_def_of_pos hη0, mul_comm]
    exact Real.exp_le_exp.2 h1
  have hpow2 : η ^ (k + 1) ≤ r / ρ₀ := by
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← Real.exp_log hdiv_pos, ← Real.rpow_natCast η (k + 1), Real.rpow_def_of_pos hη0,
      hk1_cast, mul_comm]
    exact (Real.exp_lt_exp.2 h2).le
  exact ⟨k, (le_div_iff₀ hρ₀).1 hpow2, (div_le_iff₀ hρ₀).1 hpow1⟩

/-- Quantitative `η`-adic oscillation decay on `B^{(ν_0)}_r(x₀)` (`\label{eq4.6}`):
for `0 < r < ρ_0` and `μ ∈ (0, 1)`, with `α = Real.log β / Real.log η > 0`,
`essOscOn (anisotropicBox hN p ν₀ x₀ r) u` is bounded by the `α * (1 - μ)` power term plus
`oscConstStar / (1 - β) * θ(r ^ μ * ρ₀ ^ (1 - μ))`. -/
theorem oscIterQuantitativeDecay (hN : 1 ≤ N) {Ω : Opens E} {a : Fin N → E → E → ℝ}
    {p : Fin N → ℝ} {K₁ K₂ M : ℝ} (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) (x₀ : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ₀ : openCube x₀.ofLp ρ₀ ≤ Ω) (htheta0 : anisotropicThetaPow Ω f p u x₀ ρ₀ ≤ 1)
    (hosc0 : ρ₀ ≤ essOscOn (openCube x₀.ofLp ρ₀ : Set E) (W1p.value u)) {μ r : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hr0 : 0 < r) (hrρ : r < ρ₀) :
    let β := oscBeta hN p K₁ K₂ M
    let η := oscEta hN p β
    let α := Real.log β / Real.log η
    let ω₀ := essOscOn (openCube x₀.ofLp ρ₀ : Set E) (W1p.value u)
    let ν₀ := (ω₀ + oscConstStar hN p K₁ K₂ M *
      anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) / (1 - β)
    essOscOn (anisotropicBox hN p ν₀ x₀ r : Set E) (W1p.value u) ≤
      ((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ)) *
          (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) +
        (oscConstStar hN p K₁ K₂ M / (1 - β)) *
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (r ^ μ * ρ₀ ^ (1 - μ)) := by
  intro β η α ω₀ ν₀
  have hp := ha.exponents
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  have hβ0 : 0 < β := oscBeta_pos hN hp hK₁ hK₂ M
  have hβ1 : β < 1 := oscBeta_lt_one hN hp hK₁ hK₂ M
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have hη0 : 0 < η := oscEta_pos hN p hβ0
  have hη_half : η ≤ 1 / 2 := oscEta_le_half hN hp hβ0 hβ1
  have hη1 : η < 1 := hη_half.trans_lt (by norm_num)
  have hω0_pos : 0 < ω₀ := hρ₀.trans_le hosc0
  have hCstar : 0 ≤ oscConstStar hN p K₁ K₂ M :=
    (zero_lt_one.trans (one_lt_oscConstStar hN hp hK₁ hK₂ M)).le
  have hν₀_pos : 0 < ν₀ := by
    have hθ_nn : 0 ≤ anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀ :=
      anisotropicTheta_nonneg _ _ _ _ _ _ _
    exact div_pos (add_pos_of_pos_of_nonneg hω0_pos (mul_nonneg hCstar hθ_nn)) h1β
  let rbar : ℝ := r ^ μ * ρ₀ ^ (1 - μ)
  have hrbar_pos : 0 < rbar := mul_pos (Real.rpow_pos_of_pos hr0 _) (Real.rpow_pos_of_pos hρ₀ _)
  have hdiv_lt1 : r / ρ₀ < 1 := (div_lt_one hρ₀).2 hrρ
  have hdiv_pos : 0 < r / ρ₀ := div_pos hr0 hρ₀
  have hlog_r_eq : r / rbar = (r / ρ₀) ^ (1 - μ) := by
    dsimp only [rbar]
    rw [Real.div_rpow hr0.le hρ₀.le, Real.rpow_sub hρ₀, Real.rpow_one]
    have he1 : r / (r ^ μ * (ρ₀ / ρ₀ ^ μ)) = (r / r ^ μ) / (ρ₀ / ρ₀ ^ μ) := by ring
    have he2 : r / r ^ μ = r ^ (1 - μ) := by rw [Real.rpow_sub hr0, Real.rpow_one]
    have he3 : ρ₀ / ρ₀ ^ μ = ρ₀ ^ (1 - μ) := by rw [Real.rpow_sub hρ₀, Real.rpow_one]
    rw [he1, he2, he3, ← Real.div_rpow hr0.le hρ₀.le]
  have hr_lt_rbar : r < rbar := by
    have hrbar_eq : rbar = ρ₀ * (r / ρ₀) ^ μ := by
      dsimp only [rbar]
      rw [Real.div_rpow hr0.le hρ₀.le, Real.rpow_sub hρ₀, Real.rpow_one]
      ring
    have hr_eq : r = ρ₀ * (r / ρ₀) := by field_simp [hρ₀.ne']
    rw [hr_eq, hrbar_eq]
    have hrpow_lt : r / ρ₀ < (r / ρ₀) ^ μ := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hdiv_pos hdiv_lt1 hμ1
    exact mul_lt_mul_of_pos_left hrpow_lt hρ₀
  have hrbar_lt_ρ₀ : rbar < ρ₀ := by
    have hrbar_eq : rbar = ρ₀ * (r / ρ₀) ^ μ := by
      dsimp only [rbar]
      rw [Real.div_rpow hr0.le hρ₀.le, Real.rpow_sub hρ₀, Real.rpow_one]
      ring
    rw [hrbar_eq]
    exact mul_lt_of_lt_one_right hρ₀ (Real.rpow_lt_one hdiv_pos.le hdiv_lt1 hμ0)
  have hCstar_nn : 0 ≤ oscConstStar hN p K₁ K₂ M / (1 - β) := div_nonneg hCstar h1β.le
  have hlog_η_neg : Real.log η < 0 := Real.log_neg hη0 hη1
  have hlog_β_neg : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hα_pos : 0 < α := div_pos_of_neg_of_neg hlog_β_neg hlog_η_neg
  have hpow_of_eta_le : ∀ {k : ℕ}, η ^ k ≤ r / rbar →
      β ^ k ≤ (r / ρ₀) ^ (α * (1 - μ)) := by
    intro k hk
    have hlog_k : (k : ℝ) * Real.log η ≤ Real.log (r / rbar) := by
      have hk_eq : η ^ k = Real.exp ((k : ℝ) * Real.log η) := by
        rw [← Real.rpow_natCast η k, Real.rpow_def_of_pos hη0, mul_comm]
      have h3 := Real.log_le_log (pow_pos hη0 _) hk
      rwa [hk_eq, Real.log_exp] at h3
    have h_m1 : (k : ℝ) * Real.log β ≤ α * Real.log (r / rbar) := by
      have h4 : α * ((k : ℝ) * Real.log η) = (k : ℝ) * Real.log β := by
        dsimp only [α]
        rw [← mul_assoc, mul_comm (Real.log β / Real.log η) (k : ℝ), mul_assoc,
          div_mul_cancel₀ _ hlog_η_neg.ne]
      rw [← h4]
      exact mul_le_mul_of_nonneg_left hlog_k hα_pos.le
    have hk_eq : β ^ k = Real.exp ((k : ℝ) * Real.log β) := by
      rw [← Real.rpow_natCast β k, Real.rpow_def_of_pos hβ0, mul_comm]
    have hrrbar : (r / rbar) ^ α = (r / ρ₀) ^ (α * (1 - μ)) := by
      rw [hlog_r_eq, ← Real.rpow_mul hdiv_pos.le, mul_comm]
    rw [← hrrbar, Real.rpow_def_of_pos (div_pos hr0 hrbar_pos), mul_comm (Real.log (r / rbar)) α,
      hk_eq]
    exact Real.exp_le_exp.2 h_m1
  by_cases hr_ge : η * rbar ≤ r
  · have hstep0 := oscIter_inductive_step hN ha hf hu x₀ hρ₀ hQ₀ htheta0 hosc0 0
    have hω0_le_ν0 : ω₀ ≤ ν₀ := by
      have h := oscIterOmega_le_nu0 hN hp (M := M) hK₁ hK₂ u x₀ hρ₀ hω0_pos.le htheta0 0
      simpa only [oscIterOmega_zero] using h
    have hbox0 : (anisotropicBox hN p ν₀ x₀ r : Set E) ⊆
        (anisotropicBox hN p ω₀ x₀ ρ₀ : Set E) := by
      have h1 := anisotropicBox_antitone_omega hN hp hω0_pos hω0_le_ν0 x₀ hr0.le
      have h2 := anisotropicBox_mono_radius hN hp hω0_pos.le x₀ hr0.le hrρ.le
      exact SetLike.coe_subset_coe.2 (h1.trans h2)
    have hV_ne : volume (anisotropicBox hN p ν₀ x₀ r : Set E) ≠ 0 :=
      (volume_anisotropicBox_pos hN p hν₀_pos x₀ hr0).ne'
    have hstep0_Ω : anisotropicBox hN p ω₀ x₀ ρ₀ ≤ Ω := by
      simpa only [oscIterOmega_zero, oscIterRadius_zero] using (hstep0.2.1.trans hQ₀)
    have hosc_le : essOscOn (anisotropicBox hN p ν₀ x₀ r : Set E) (W1p.value u) ≤ ω₀ := by
      have h := essOscOn_mono_of_abs_le hbox0 hV_ne
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hstep0_Ω) hu.ae_abs_le)
      exact h.trans (by simpa only [oscIterOmega_zero, oscIterRadius_zero] using hstep0.2.2)
    have hβ_le : β ≤ (r / ρ₀) ^ (α * (1 - μ)) := by
      have h := hpow_of_eta_le (k := 1)
        (by simpa only [pow_one] using (le_div_iff₀ hrbar_pos).2 hr_ge)
      simpa only [pow_one] using h
    have hfac1 : 1 ≤ ((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ)) := by
      have h1 : 1 ≤ β⁻¹ := (one_le_inv₀ hβ0).2 hβ1.le
      have h2 : β⁻¹ ≤ (β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ)) := by
        calc β⁻¹ = (β ^ 2)⁻¹ * β := by field_simp [hβ0.ne']
          _ ≤ (β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ)) :=
              mul_le_mul_of_nonneg_left hβ_le (inv_nonneg.2 (sq_nonneg β))
      have h3 : 1 ≤ (β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ)) := h1.trans h2
      have h4 : (β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ)) ≤
          ((β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ))) / (1 - β) :=
        le_div_self (by positivity) h1β (sub_le_self 1 hβ0.le)
      have h5 : ((β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ))) / (1 - β) =
          ((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ)) := by ring
      exact (h3.trans h4).trans_eq h5
    have hω_le : ω₀ ≤ ω₀ + oscConstStar hN p K₁ K₂ M *
        anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀ :=
      le_add_of_nonneg_right (mul_nonneg hCstar (anisotropicTheta_nonneg _ _ _ _ _ _ _))
    have hterm1 : ω₀ ≤ ((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ)) *
        (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) := by
      calc ω₀ = 1 * ω₀ := (one_mul _).symm
        _ ≤ (((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ))) * ω₀ :=
            mul_le_mul_of_nonneg_right hfac1 hω0_pos.le
        _ ≤ (((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ))) *
            (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) :=
            mul_le_mul_of_nonneg_left hω_le (by positivity)
    exact (hosc_le.trans hterm1).trans
      (le_add_of_nonneg_right (mul_nonneg hCstar_nn (anisotropicTheta_nonneg _ _ _ _ _ _ _)))
  · push Not at hr_ge
    obtain ⟨j, hj_lo, hj_hi⟩ := exists_eta_adic_index hη0 hη1 hρ₀ hrbar_pos hrbar_lt_ρ₀
    let j₁ : ℕ := j + 1
    have hρ_j1_le : oscIterRadius hN p β ρ₀ j₁ ≤ rbar := by
      rw [oscIterRadius_def]; exact hj_lo
    have hη_rbar_le : η * rbar ≤ oscIterRadius hN p β ρ₀ j₁ := by
      rw [oscIterRadius_def, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hj_hi hη0.le
    have hr_lt_ρj1 : r < oscIterRadius hN p β ρ₀ j₁ := hr_ge.trans_le hη_rbar_le
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_eta_adic_index hη0 hη1
      (oscIterRadius_pos hN p hβ0 hρ₀ j₁) hr0 hr_lt_ρj1
    have hρ_mj1 : r ≤ oscIterRadius hN p β ρ₀ (m + j₁) := by
      rw [oscIterRadius_def, pow_add, mul_assoc]
      exact hm_hi.trans_eq (by rw [oscIterRadius_def])
    have hstep := oscIter_inductive_step hN ha hf hu x₀ hρ₀ hQ₀ htheta0 hosc0 (m + j₁)
    have hω_mj1_pos : 0 < oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j₁) := hstep.1
    have hω_mj1_le : oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j₁) ≤ ν₀ :=
      oscIterOmega_le_nu0 hN hp hK₁ hK₂ u x₀ hρ₀ hω0_pos.le htheta0 (m + j₁)
    have hbox_sub : (anisotropicBox hN p ν₀ x₀ r : Set E) ⊆
        (anisotropicBox hN p (oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j₁)) x₀
          (oscIterRadius hN p β ρ₀ (m + j₁)) : Set E) := by
      have h1 := anisotropicBox_antitone_omega hN hp hω_mj1_pos hω_mj1_le x₀ hr0.le
      have h2 := anisotropicBox_mono_radius hN hp hω_mj1_pos.le x₀ hr0.le hρ_mj1
      exact SetLike.coe_subset_coe.2 (h1.trans h2)
    have hV_ne : volume (anisotropicBox hN p ν₀ x₀ r : Set E) ≠ 0 :=
      (volume_anisotropicBox_pos hN p hν₀_pos x₀ hr0).ne'
    have hosc_nu : essOscOn (anisotropicBox hN p ν₀ x₀ r : Set E) (W1p.value u) ≤
        oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ (m + j₁) :=
      (essOscOn_mono_of_abs_le hbox_sub hV_ne
        (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.2 (hstep.2.1.trans hQ₀)) hu.ae_abs_le)).trans hstep.2.2
    have hshift := oscIterShiftedBound hN hp (u := u) (M := M) hK₁ hK₂ x₀ hρ₀ hω0_pos.le
      htheta0 j₁ m
    have hη_m2_le : η ^ (m + 2) ≤ r / rbar := by
      rw [le_div_iff₀ hrbar_pos, show m + 2 = (m + 1) + 1 by ring, pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hη_rbar_le (pow_nonneg hη0.le _)).trans hm_lo
    have hβ_pow : β ^ m ≤ (β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ)) := by
      have h_exp := hpow_of_eta_le hη_m2_le
      rw [pow_add] at h_exp
      have h1 := mul_le_mul_of_nonneg_left h_exp (inv_pos.2 (pow_pos hβ0 2)).le
      rwa [← mul_assoc, mul_comm ((β ^ 2)⁻¹) (β ^ m), mul_assoc, inv_mul_cancel₀
        (pow_pos hβ0 2).ne', mul_one] at h1
    have hωj1_le : oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j₁ ≤ ν₀ :=
      oscIterOmega_le_nu0 hN hp hK₁ hK₂ u x₀ hρ₀ hω0_pos.le htheta0 j₁
    have hstep_j1 := oscIter_inductive_step hN ha hf hu x₀ hρ₀ hQ₀ htheta0 hosc0 j₁
    have hωj1_nn : 0 ≤ oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j₁ := hstep_j1.1.le
    have hθ_j1_le : anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (oscIterRadius hN p β ρ₀ j₁) ≤
        anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ rbar := by
      have htop_rbar : anisotropicThetaPow Ω f p u x₀ rbar ≠ ⊤ :=
        ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top htheta0)
          (anisotropicThetaPow_mono Ω f p u x₀ hrbar_lt_ρ₀.le)
      exact anisotropicTheta_mono (zero_lt_one.trans (one_lt_oscGamma0 hN hp)).le x₀
        hρ_j1_le htop_rbar
    have hterm1 : β ^ m * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j₁ ≤
        ((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ)) *
          (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) := by
      calc β ^ m * oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ j₁
          ≤ ((β ^ 2)⁻¹ * (r / ρ₀) ^ (α * (1 - μ))) * ν₀ :=
            mul_le_mul hβ_pow hωj1_le hωj1_nn (mul_nonneg (inv_nonneg.2 (sq_nonneg β))
              (Real.rpow_nonneg hdiv_pos.le _))
        _ = ((β ^ 2)⁻¹ / (1 - β)) * (r / ρ₀) ^ (α * (1 - μ)) *
            (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ ρ₀) := by
            dsimp only [ν₀]; ring
    have hterm2 : (oscConstStar hN p K₁ K₂ M / (1 - β)) *
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ (oscIterRadius hN p β ρ₀ j₁) ≤
        (oscConstStar hN p K₁ K₂ M / (1 - β)) *
          anisotropicTheta Ω f p u (oscGamma0 hN p) x₀ rbar :=
      mul_le_mul_of_nonneg_left hθ_j1_le hCstar_nn
    exact hosc_nu.trans (hshift.trans (add_le_add hterm1 hterm2))

/-- Pointwise vanishing of `essOscOn (Metric.ball x₀ δ) u` as `δ → 0⁺` for every bounded weak
solution `u` under `IsWolffPotentialVanishing Ω f` (`\label{eq4.1}`--`\label{eq4.6}`). -/
theorem tendsto_essOscOn_ball_zero_of_isBoundedWeakSolution {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ M : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) (hW : IsWolffPotentialVanishing Ω f)
    {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) :
    Tendsto (fun δ : ℝ ↦ essOscOn (Metric.ball x₀ δ) (W1p.value u)) (𝓝[>] 0) (𝓝 0) := by
  have hp := ha.exponents
  have hN2 : 2 ≤ N := hp.two_le_dim
  have hN : 1 ≤ N := Nat.le_of_succ_le hN2
  have _ : NeZero N := ⟨by omega⟩
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  obtain ⟨R₀, hR₀_pos, hB_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  have hne_R : 0 < R₀ / (Real.sqrt N + 1) := by positivity
  have hQ_sub : openCube x₀.ofLp (R₀ / (Real.sqrt N + 1)) ≤ Ω := by
    intro y hy
    refine hB_sub ?_
    have hyb := openCube_subset_ball x₀.ofLp (R₀ / (Real.sqrt N + 1)) hy
    have hle : Real.sqrt N * (R₀ / (Real.sqrt N + 1)) < R₀ := by
      have h1 : Real.sqrt N < Real.sqrt N + 1 := by linarith
      calc Real.sqrt N * (R₀ / (Real.sqrt N + 1)) =
            (Real.sqrt N / (Real.sqrt N + 1)) * R₀ := by ring
        _ < 1 * R₀ := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 h1) hR₀_pos
        _ = R₀ := one_mul R₀
    exact Metric.ball_subset_ball hle.le (by simpa only [WithLp.toLp_ofLp] using hyb)
  have hev_theta := eventually_anisotropicThetaPow_le_one hN2 hu.memAnisotropicW1p hW x₀
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 hev_theta)
  let R : ℝ := min (R₀ / (Real.sqrt N + 1)) (δ₁ / 2)
  have hR_pos : 0 < R := lt_min hne_R (half_pos hδ₁)
  have hQR : openCube x₀.ofLp R ≤ Ω := by
    rw [← openBox_eq_openCube x₀.ofLp hR_pos]
    exact (openBox_mono fun _ ↦ min_le_left _ _).trans
      ((openBox_eq_openCube x₀.ofLp hne_R).symm ▸ hQ_sub)
  have htheta_R : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ R → anisotropicThetaPow Ω f p u x₀ ρ ≤ 1 := by
    intro ρ hρ hρR
    refine hδ₁_sub ?_ hρ
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
    exact hρR.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
  by_cases hcase1 : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      essOscOn (openCube x₀.ofLp ρ : Set E) (W1p.value u) ≤ ρ
  · have hosc_ball_le : ∀ δ : ℝ, 0 < δ → δ ≤ R →
        0 ≤ essOscOn (Metric.ball x₀ δ) (W1p.value u) ∧
        essOscOn (Metric.ball x₀ δ) (W1p.value u) ≤ δ := by
      intro δ hδ hδR
      have hb_sub_Q : Metric.ball x₀ δ ⊆ (openCube x₀.ofLp δ : Set E) :=
        ball_subset_openCube_ofLp x₀ δ
      have hQδR : openCube x₀.ofLp δ ≤ openCube x₀.ofLp R := by
        rw [← openBox_eq_openCube x₀.ofLp hδ, ← openBox_eq_openCube x₀.ofLp hR_pos]
        exact openBox_mono fun _ ↦ hδR
      have hb_sub_Ω : Metric.ball x₀ δ ⊆ (Ω : Set E) := hb_sub_Q.trans (hQδR.trans hQR)
      have hb_ne : volume (Metric.ball x₀ δ) ≠ 0 := (measure_ball_pos volume x₀ hδ).ne'
      have hM_b := ae_restrict_of_ae_restrict_of_subset hb_sub_Ω hu.ae_abs_le
      have hnn := essOscOn_nonneg hb_ne ⟨M, hM_b.mono fun _ h ↦ (abs_le.1 h).2⟩
        ⟨-M, hM_b.mono fun _ h ↦ (abs_le.1 h).1⟩
      have hle := essOscOn_mono_of_abs_le hb_sub_Q hb_ne
        (ae_restrict_of_ae_restrict_of_subset (hQδR.trans hQR) hu.ae_abs_le)
      exact ⟨hnn, hle.trans (hcase1 δ hδ hδR)⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min R ε, lt_min hR_pos hε, fun δ hδ hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hdist
    obtain ⟨hnn, hle⟩ := hosc_ball_le δ hδ (hdist.le.trans (min_le_left R ε))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hle.trans_lt (hdist.trans_le (min_le_right R ε))
  · push Not at hcase1
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, hosc_gt⟩ := hcase1
    have hQ₀ : openCube x₀.ofLp ρ₀ ≤ Ω := by
      rw [← openBox_eq_openCube x₀.ofLp hρ₀_pos]
      exact (openBox_mono fun _ ↦ hρ₀_le).trans
        ((openBox_eq_openCube x₀.ofLp hR_pos).symm ▸ hQR)
    have htheta0 : anisotropicThetaPow Ω f p u x₀ ρ₀ ≤ 1 := htheta_R hρ₀_pos hρ₀_le
    let β := oscBeta hN p K₁ K₂ M
    let η := oscEta hN p β
    let α := Real.log β / Real.log η
    let ω₀ := essOscOn (openCube x₀.ofLp ρ₀ : Set E) (W1p.value u)
    let γ₀ := oscGamma0 hN p
    let ν₀ := (ω₀ + oscConstStar hN p K₁ K₂ M * anisotropicTheta Ω f p u γ₀ x₀ ρ₀) / (1 - β)
    have hβ0 : 0 < β := oscBeta_pos hN hp hK₁ hK₂ M
    have hβ1 : β < 1 := oscBeta_lt_one hN hp hK₁ hK₂ M
    have h1β : 0 < 1 - β := sub_pos.2 hβ1
    have hη0 : 0 < η := oscEta_pos hN p hβ0
    have hη1 : η < 1 := oscEta_lt_one hN hp hβ0 hβ1
    have hα_pos : 0 < α := div_pos_of_neg_of_neg (Real.log_neg hβ0 hβ1) (Real.log_neg hη0 hη1)
    have hω0_pos : 0 < ω₀ := hρ₀_pos.trans hosc_gt
    have hν₀_pos : 0 < ν₀ := by
      have hθ_nn : 0 ≤ anisotropicTheta Ω f p u γ₀ x₀ ρ₀ :=
        anisotropicTheta_nonneg _ _ _ _ _ _ _
      have hCstar : 0 ≤ oscConstStar hN p K₁ K₂ M :=
        (zero_lt_one.trans (one_lt_oscConstStar hN hp hK₁ hK₂ M)).le
      exact div_pos (add_pos_of_pos_of_nonneg hω0_pos (mul_nonneg hCstar hθ_nn)) h1β
    let cν : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin N ↦ (ν₀ ^ ((pMax hN p - p i) / p i))⁻¹
    have hcν_pos : 0 < cν := by
      rw [Finset.lt_inf'_iff]
      intro i _; exact inv_pos.2 (Real.rpow_pos_of_pos hν₀_pos _)
    let q_exp : ℝ := pMax hN p / pMin hN p
    have hq_pos : 0 < q_exp := div_pos (zero_lt_one.trans (one_lt_pMax hN hp))
      (zero_lt_one.trans (one_lt_pMin hN hp))
    let r_of : ℝ → ℝ := fun δ ↦ (δ / cν) ^ (q_exp⁻¹)
    have hr_of_pos : ∀ {δ : ℝ}, 0 < δ → 0 < r_of δ := fun {δ} hδ ↦
      Real.rpow_pos_of_pos (div_pos hδ hcν_pos) _
    have hr_of_tendsto : Tendsto r_of (𝓝[>] 0) (𝓝 0) := by
      have h0 : r_of 0 = 0 := by
        dsimp only [r_of]; rw [zero_div, Real.zero_rpow (inv_pos.2 hq_pos).ne']
      have hc : Continuous r_of :=
        ((continuous_id.div_const cν).rpow_const fun _ ↦ Or.inr (inv_pos.2 hq_pos).le)
      exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hball_sub_box : ∀ {δ : ℝ}, 0 < δ → r_of δ ≤ 1 →
        Metric.ball x₀ δ ⊆ (anisotropicBox hN p ν₀ x₀ (r_of δ) : Set E) := by
      intro δ hδ hr1
      refine ball_subset_anisotropicBox hN fun i ↦ ?_
      have hpi : 0 < p i := hp.pos i
      have hpow_le : pMax hN p / p i ≤ q_exp :=
        div_le_div_of_nonneg_left (zero_lt_one.trans (one_lt_pMax hN hp)).le
          (zero_lt_one.trans (one_lt_pMin hN hp)) (pMin_le hN hp.monotone i)
      have hr_pow : r_of δ ^ q_exp ≤ r_of δ ^ (pMax hN p / p i) :=
        Real.rpow_le_rpow_of_exponent_ge (hr_of_pos hδ) hr1 hpow_le
      have hr_eq : r_of δ ^ q_exp = δ / cν := by
        dsimp only [r_of]
        rw [← Real.rpow_mul (div_pos hδ hcν_pos).le, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
      have hc_le : cν ≤ (ν₀ ^ ((pMax hN p - p i) / p i))⁻¹ := Finset.inf'_le _ (Finset.mem_univ i)
      calc δ = (δ / cν) * cν := by field_simp [hcν_pos.ne']
        _ ≤ r_of δ ^ (pMax hN p / p i) * (ν₀ ^ ((pMax hN p - p i) / p i))⁻¹ := by
            rw [← hr_eq]
            exact mul_le_mul hr_pow hc_le hcν_pos.le (Real.rpow_nonneg (hr_of_pos hδ).le _)
        _ = r_of δ ^ (pMax hN p / p i) / ν₀ ^ ((pMax hN p - p i) / p i) := div_eq_mul_inv _ _
    let C_d : ℝ := ((β ^ 2)⁻¹ / (1 - β)) * (ω₀ + oscConstStar hN p K₁ K₂ M *
      anisotropicTheta Ω f p u γ₀ x₀ ρ₀)
    let C_w : ℝ := oscConstStar hN p K₁ K₂ M / (1 - β)
    have hbound_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 ≤ essOscOn (Metric.ball x₀ δ) (W1p.value u) ∧
        essOscOn (Metric.ball x₀ δ) (W1p.value u) ≤
          C_d * (r_of δ / ρ₀) ^ (α * (1 / 2 : ℝ)) +
            C_w * anisotropicTheta Ω f p u γ₀ x₀
              (r_of δ ^ (1 / 2 : ℝ) * ρ₀ ^ (1 - (1 / 2 : ℝ))) := by
      have hr_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), r_of δ < min 1 ρ₀ :=
        hr_of_tendsto.eventually (Iio_mem_nhds (lt_min one_pos hρ₀_pos))
      filter_upwards [self_mem_nhdsWithin, hr_small] with δ (hδ : 0 < δ) hr_lt
      have hr1 : r_of δ ≤ 1 := (hr_lt.trans_le (min_le_left _ _)).le
      have hrρ : r_of δ < ρ₀ := hr_lt.trans_le (min_le_right _ _)
      have hdecay := oscIterQuantitativeDecay hN ha hf hu x₀ hρ₀_pos hQ₀ htheta0 hosc_gt.le
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (hr_of_pos hδ) hrρ
      have hbox_Ω : (anisotropicBox hN p ν₀ x₀ (r_of δ) : Set E) ⊆ (Ω : Set E) := by
        have hstep := oscIter_inductive_step hN ha hf hu x₀ hρ₀_pos hQ₀ htheta0 hosc_gt.le 0
        have hbox_le := anisotropicBox_antitone_omega hN hp hstep.1
          (oscIterOmega_le_nu0 hN hp hK₁ hK₂ u x₀ hρ₀_pos hω0_pos.le htheta0 0) x₀ (hr_of_pos hδ).le
        have hbox_r := anisotropicBox_mono_radius hN hp hstep.1.le x₀ (hr_of_pos hδ).le hrρ.le
        have hstep_sub : anisotropicBox hN p
            (oscIterOmega hN Ω f p u K₁ K₂ M x₀ ρ₀ ω₀ 0) x₀ ρ₀ ≤ Ω := by
          simpa only [oscIterRadius_zero] using (hstep.2.1.trans hQ₀)
        exact SetLike.coe_subset_coe.2 ((hbox_le.trans hbox_r).trans hstep_sub)
      have hb_sub := hball_sub_box hδ hr1
      have hb_Ω : Metric.ball x₀ δ ⊆ (Ω : Set E) := hb_sub.trans hbox_Ω
      have hb_ne : volume (Metric.ball x₀ δ) ≠ 0 := (measure_ball_pos volume x₀ hδ).ne'
      have hM_b := ae_restrict_of_ae_restrict_of_subset hb_Ω hu.ae_abs_le
      have hnn := essOscOn_nonneg hb_ne ⟨M, hM_b.mono fun _ h ↦ (abs_le.1 h).2⟩
        ⟨-M, hM_b.mono fun _ h ↦ (abs_le.1 h).1⟩
      have hmono := essOscOn_mono_of_abs_le hb_sub hb_ne
        (ae_restrict_of_ae_restrict_of_subset hbox_Ω hu.ae_abs_le)
      refine ⟨hnn, hmono.trans (hdecay.trans_eq ?_)⟩
      dsimp only [C_d, C_w, β, η, α, ω₀, γ₀, ν₀]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring
    have hr_div_tendsto : Tendsto (fun δ : ℝ ↦ (r_of δ / ρ₀) ^ (α * (1 / 2 : ℝ))) (𝓝[>] 0)
        (𝓝 0) := by
      have ht1 : Tendsto (fun δ : ℝ ↦ r_of δ / ρ₀) (𝓝[>] 0) (𝓝 0) := by
        simpa using hr_of_tendsto.div_const ρ₀
      have hpos_e : 0 < α * (1 / 2 : ℝ) := mul_pos hα_pos (by norm_num)
      have h0 : (0 : ℝ) ^ (α * (1 / 2 : ℝ)) = 0 := Real.zero_rpow hpos_e.ne'
      have ht2 := (Real.continuous_rpow_const hpos_e.le).continuousAt.tendsto.comp ht1
      simpa only [Function.comp_def, h0] using ht2
    have hθ_arg_tendsto : Tendsto
        (fun δ : ℝ ↦ r_of δ ^ (1 / 2 : ℝ) * ρ₀ ^ (1 - (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝[>] 0) := by
      have ht1 : Tendsto (fun δ : ℝ ↦ r_of δ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
        have ht' := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
          |>.tendsto.comp hr_of_tendsto
        simpa only [Function.comp_def, h0] using ht'
      have ht2 : Tendsto (fun δ : ℝ ↦ r_of δ ^ (1 / 2 : ℝ) * ρ₀ ^ (1 - (1 / 2 : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using ht1.mul_const (ρ₀ ^ (1 - (1 / 2 : ℝ)))
      refine tendsto_nhdsWithin_iff.2 ⟨ht2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact mul_pos (Real.rpow_pos_of_pos (hr_of_pos hδ) _) (Real.rpow_pos_of_pos hρ₀_pos _)
    have hθ_tendsto : Tendsto
        (fun δ : ℝ ↦ anisotropicTheta Ω f p u γ₀ x₀ (r_of δ ^ (1 / 2 : ℝ) * ρ₀ ^ (1 - (1 / 2 : ℝ))))
        (𝓝[>] 0) (𝓝 0) :=
      (tendsto_anisotropicTheta_zero hN2 hu.memAnisotropicW1p hW
        (one_pos.trans (one_lt_oscGamma0 hN hp)) x₀).comp hθ_arg_tendsto
    have hrhs_tendsto : Tendsto (fun δ : ℝ ↦ C_d * (r_of δ / ρ₀) ^ (α * (1 / 2 : ℝ)) +
        C_w * anisotropicTheta Ω f p u γ₀ x₀ (r_of δ ^ (1 / 2 : ℝ) * ρ₀ ^ (1 - (1 / 2 : ℝ))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hr_div_tendsto).add (tendsto_const_nhds.mul hθ_tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
      (hbound_ev.mono fun _ h ↦ h.1) (hbound_ev.mono fun _ h ↦ h.2)

end Section4Iteration

/-! ### Theorem 1.1 and Isotropic Specialization -/

section MainTheorem

/-- **Theorem 1.1 (`\label{th1.1}`, Savchenko--Skrypnik--Yevgenieva).**
Let `u ∈ W^{1,p}(Ω) ∩ L^∞(Ω)` be a bounded weak solution of `-div a(x, ∇u) = f` on an open set
`Ω ⊆ ℝ^N` (`2 ≤ N`) under critical anisotropic ellipticity `IsAnisotropicEllipticCoeff Ω a p K₁ K₂`,
with `f ∈ L^1(Ω)` satisfying the uniform truncated Wolff potential vanishing condition
`IsWolffPotentialVanishing Ω f` (`\label{eq1.7}`). Then `TauCeti.MeasureTheory.preciseRepresentative
volume (W1p.value u)` is continuous on `Ω` and agrees almost everywhere with `W1p.value u` on `Ω`.
-/
theorem continuous_preciseRepresentative_of_isBoundedWeakSolution {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ M : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) (hW : IsWolffPotentialVanishing Ω f) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) (Ω : Set E) ∧
      (∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x = W1p.value u x) := by
  have hint : IntegrableOn (W1p.value u) (Ω : Set E) volume :=
    memLp_one_iff_integrable.1 (Lp.memLp (W1p.value u))
  have hloc : LocallyIntegrableOn (W1p.value u) (Ω : Set E) volume := hint.locallyIntegrableOn
  have hcont : ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u))
      (Ω : Set E) := by
    refine continuousOn_preciseRepresentative_of_essOscOn_ball hloc fun x₀ hx₀ ε hε ↦ ?_
    obtain ⟨R, hR, hB_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
    have ht := tendsto_essOscOn_ball_zero_of_isBoundedWeakSolution ha hf hu hW hx₀
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (ht.eventually (Iio_mem_nhds hε)))
    let r : ℝ := min (R / 2) (δ / 2)
    have hr : 0 < r := lt_min (half_pos hR) (half_pos hδ)
    have hr_sub : Metric.ball x₀ r ⊆ (Ω : Set E) :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hR.le))).trans hB_sub
    have hMr := ae_restrict_of_ae_restrict_of_subset hr_sub hu.ae_abs_le
    have hosc_lt : essOscOn (Metric.ball x₀ r) (W1p.value u) < ε := by
      refine hδ_le ?_ hr
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    exact ⟨r, hr, ⟨M, hMr.mono fun _ h ↦ (abs_le.1 h).2⟩,
      ⟨-M, hMr.mono fun _ h ↦ (abs_le.1 h).1⟩, hosc_lt.le⟩
  have hae : ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x = W1p.value u x :=
    (TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative Ω.isOpen hloc).symm
  exact ⟨hcont, hae⟩

/-- Existential continuous-representative form of Theorem 1.1 (`u ∈ C(Ω)`). -/
theorem exists_continuousOn_ae_eq_of_isBoundedWeakSolution {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ M : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a p M f u) (hW : IsWolffPotentialVanishing Ω f) :
    ∃ u_cont : E → ℝ, ContinuousOn u_cont (Ω : Set E) ∧
      ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E), u_cont x = W1p.value u x :=
  ⟨TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u),
    continuous_preciseRepresentative_of_isBoundedWeakSolution ha hf hu hW⟩

/-- **Remark (`main.tex:178--180`): Isotropic $N$-Laplacian Specialization.**
In the isotropic borderline case `p = fun _ : Fin N ↦ (N : ℝ)` (`2 ≤ N`), Theorem 1.1 recovers
continuity for bounded weak solutions to `-div a(x, ∇u) = f` with `IsWolffPotentialVanishing Ω f`
(including `f = 0` and `f ≠ 0`). -/
theorem continuous_preciseRepresentative_isotropicNLaplacian (hN : 2 ≤ N)
    {Ω : Opens E} {a : Fin N → E → E → ℝ} {K₁ K₂ M : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hmeas : ∀ i : Fin N, Measurable fun q : E × E ↦ (Ω : Set E).indicator (fun x ↦ a i x q.2) q.1)
    (hcoerc : ∀ x ∈ (Ω : Set E), ∀ ξ : E,
      K₁ * ∑ i : Fin N, |ξ i| ^ (N : ℝ) ≤ ∑ i : Fin N, a i x ξ * ξ i)
    (hgrowth : ∀ x ∈ (Ω : Set E), ∀ ξ : E, ∀ i : Fin N,
      |a i x ξ| ≤ K₂ * (∑ j : Fin N, |ξ j| ^ (N : ℝ)) ^ (1 - (N : ℝ)⁻¹))
    {f : E → ℝ} (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    (hu : IsBoundedWeakSolution Ω a (fun _ ↦ (N : ℝ)) M f u)
    (hW : IsWolffPotentialVanishing Ω f) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) (Ω : Set E) ∧
      (∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x = W1p.value u x) := by
  have hp_iso : IsAnisotropicExponents (fun _ : Fin N ↦ (N : ℝ)) := by
    have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    refine ⟨fun _ ↦ h1N, monotone_const, ?_⟩
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hN_ne]
  have ha : IsAnisotropicEllipticCoeff Ω a (fun _ ↦ (N : ℝ)) K₁ K₂ :=
    ⟨hmeas, hK₁, hK₂, hp_iso, hcoerc, hgrowth⟩
  exact continuous_preciseRepresentative_of_isBoundedWeakSolution ha hf hu hW

end MainTheorem

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Integrability of `sec3Source` on `sec3Domain`. -/
theorem integrableOn_sec3Source : IntegrableOn sec3Source (sec3Domain : Set E₂) volume :=
  integrableOn_const (hs := (isBounded_openCube (0 : Fin 2 → ℝ) 4).measure_lt_top.ne)

/-- Uniform Wolff potential vanishing `IsWolffPotentialVanishing sec3Domain sec3Source`. -/
theorem isWolffPotentialVanishing_sec3Source :
    IsWolffPotentialVanishing sec3Domain sec3Source := by
  rw [isWolffPotentialVanishing_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hbound : ∀ ρ : ℝ, 0 < ρ → supWolffPotential sec3Domain sec3Source ρ ≤
      ENNReal.ofReal (Real.pi * Real.sqrt (3 / 100) * ρ ^ 2) := by
    intro ρ hρ
    rw [supWolffPotential_def]
    refine iSup₂_le fun x _ ↦ ?_
    rw [truncatedWolffPotential_def]
    have hpt : ∀ r ∈ Ioc (0 : ℝ) ρ,
        wolffIntegrand (zeroExtAbsMeasure sec3Domain sec3Source) 1 2 2 x r ≤
          ENNReal.ofReal (Real.pi * Real.sqrt (3 / 100) * ρ) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      rw [wolffIntegrand_def]
      have hexp1 : (1 : ℝ) * 2 - 2 = 0 := by norm_num
      have hexp2 : 1 / ((2 : ℝ) - 1) = 1 := by norm_num
      rw [hexp1, hexp2, Real.rpow_zero, ENNReal.ofReal_one, mul_one, ENNReal.rpow_one]
      have hμ_le : zeroExtAbsMeasure sec3Domain sec3Source (Metric.ball x r) ≤
          ENNReal.ofReal (Real.pi * Real.sqrt (3 / 100) * r ^ 2) := by
        rw [zeroExtAbsMeasure_apply_eq_ofReal measurableSet_ball
          (integrableOn_sec3Source.mono_set inter_subset_right)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hint_ball : ∫ y in Metric.ball x r ∩ (sec3Domain : Set E₂), |sec3Source y| ∂volume ≤
            ∫ _y in Metric.ball x r, Real.sqrt (3 / 100) ∂volume := by
          have hint_b : IntegrableOn (fun _ : E₂ ↦ Real.sqrt (3 / 100))
              (Metric.ball x r) volume :=
            integrableOn_const (hs := measure_ball_lt_top.ne)
          have heq : ∫ y in Metric.ball x r ∩ (sec3Domain : Set E₂), |sec3Source y| ∂volume =
              ∫ _y in Metric.ball x r ∩ (sec3Domain : Set E₂), Real.sqrt (3 / 100) ∂volume := by
            refine setIntegral_congr_fun (measurableSet_ball.inter sec3Domain.isOpen.measurableSet)
              fun _ _ ↦ ?_
            rw [sec3Source_def, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [heq]
          exact setIntegral_mono_set hint_b (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
            (Eventually.of_forall inter_subset_left)
        have hvol_ball : ∫ _y in Metric.ball x r, Real.sqrt (3 / 100) ∂volume =
            Real.pi * Real.sqrt (3 / 100) * r ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def,
            EuclideanSpace.volume_ball_fin_two x r, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0.le,
            ENNReal.toReal_ofReal Real.pi_pos.le]
          ring
        exact hint_ball.trans_eq hvol_ball
      have hdiv := ENNReal.div_le_div_right hμ_le (ENNReal.ofReal r)
      rw [← ENNReal.ofReal_div_of_pos hr0, show Real.pi * Real.sqrt (3 / 100) * r ^ 2 / r =
        Real.pi * Real.sqrt (3 / 100) * r by field_simp [hr0.ne']] at hdiv
      refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
    have hconst := setLIntegral_mono_ae' (μ := volume) measurableSet_Ioc (Eventually.of_forall hpt)
    have hint_c : ∫⁻ _r in Ioc (0 : ℝ) ρ, ENNReal.ofReal (Real.pi * Real.sqrt (3 / 100) * ρ) =
        ENNReal.ofReal (Real.pi * Real.sqrt (3 / 100) * ρ ^ 2) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    exact hconst.trans_eq hint_c
  rcases eq_or_lt_of_le (le_top : ε ≤ ⊤) with rfl | hε_top
  · refine eventually_nhdsWithin_of_forall fun ρ hρ ↦ ?_
    exact (hbound ρ hρ).trans_lt ENNReal.ofReal_lt_top |>.le
  · let εr : ℝ := ε.toReal
    have hεr : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top.ne
    let c : ℝ := Real.pi * Real.sqrt (3 / 100) + 1
    have hc : 0 < c := by positivity
    refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2
      ⟨min 1 (εr / (2 * c)), by positivity, fun ρ hρ hρ_pos ↦ ?_⟩)
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos] at hρ
    refine (hbound ρ hρ_pos).trans ?_
    rw [← ENNReal.ofReal_toReal hε_top.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ1 : ρ ≤ 1 := (hρ.trans_le (min_le_left _ _)).le
    have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith [(Set.mem_Ioi.1 hρ_pos).le]
    have h1 : Real.pi * Real.sqrt (3 / 100) * ρ ^ 2 ≤ c * (εr / (2 * c)) :=
      mul_le_mul (by linarith) (hρ2.trans (hρ.trans_le (min_le_right _ _)).le)
        (sq_nonneg ρ) hc.le
    calc Real.pi * Real.sqrt (3 / 100) * ρ ^ 2 ≤ c * (εr / (2 * c)) := h1
      _ = εr / 2 := by field_simp [hc.ne']
      _ ≤ εr := by linarith

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 1.1.**
Exhibits `N = 2`, strictly anisotropic exponents `sec3Exponents = ![3 / 2, 3]` (`p 0 ≠ p 1`),
elliptic coefficients `sec3Coeff`, strictly nonzero source `sec3Source` (`∫_Ω |f| > 0`), and
strictly non-constant bounded weak solution `sec3Sol` (`u(x) = (x₀ + 5)³ / 100`) jointly satisfying
every hypothesis of Theorem 1.1 and yielding its continuous `preciseRepresentative` on `sec3Domain`.
-/
theorem theorem1_1_intended_domain_nonvacuous :
    sec3Exponents 0 ≠ sec3Exponents 1 ∧
    IsAnisotropicEllipticCoeff sec3Domain sec3Coeff sec3Exponents 1 1 ∧
    IntegrableOn sec3Source (sec3Domain : Set E₂) volume ∧
    0 < ∫ x in (sec3Domain : Set E₂), |sec3Source x| ∂volume ∧
    IsBoundedWeakSolution sec3Domain sec3Coeff sec3Exponents 8 sec3Source sec3Sol ∧
    IsWolffPotentialVanishing sec3Domain sec3Source ∧
    (¬ ∃ c : ℝ, (W1p.value sec3Sol : E₂ → ℝ) =ᵐ[(volume : Measure E₂).restrict
        (sec3Domain : Set E₂)] Function.const E₂ c) ∧
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value sec3Sol))
      (sec3Domain : Set E₂) ∧
    (∀ᵐ x ∂(volume : Measure E₂).restrict (sec3Domain : Set E₂),
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value sec3Sol) x =
        W1p.value sec3Sol x) := by
  have hpne : sec3Exponents 0 ≠ sec3Exponents 1 := by
    rw [sec3Exponents_def]; norm_num
  have hf_pos : 0 < ∫ x in (sec3Domain : Set E₂), |sec3Source x| ∂volume := by
    have hrt : 0 < Real.sqrt (3 / 100) := Real.sqrt_pos.2 (by norm_num)
    have heq : ∫ x in (sec3Domain : Set E₂), |sec3Source x| ∂volume =
        64 * Real.sqrt (3 / 100) := by
      simp_rw [sec3Source_def]
      rw [setIntegral_const, smul_eq_mul, measureReal_def, sec3Domain_def,
        volume_openCube (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 4),
        ENNReal.toReal_ofReal (by norm_num), abs_neg, abs_of_nonneg hrt.le]
      ring
    linarith
  have hnot_const : ¬ ∃ c : ℝ, (W1p.value sec3Sol : E₂ → ℝ) =ᵐ[
      (volume : Measure E₂).restrict (sec3Domain : Set E₂)] Function.const E₂ c := by
    rintro ⟨c, hc⟩
    have hae : (fun x : E₂ ↦ sec3SolFun x) =ᵐ[(volume : Measure E₂).restrict (sec3Domain : Set E₂)]
        Function.const E₂ c := value_sec3Sol_ae.symm.trans hc
    have hcont_sol : ContinuousOn sec3SolFun (sec3Domain : Set E₂) := by
      have hc' : Continuous (fun x : E₂ ↦ (1 / 100 : ℝ) * (x 0 + 5) ^ 3) :=
        continuous_const.mul ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).add
          continuous_const).pow 3)
      simpa only [← sec3SolFun_def] using hc'.continuousOn
    have hpt : Set.EqOn sec3SolFun (Function.const E₂ c) (sec3Domain : Set E₂) :=
      Measure.eqOn_of_ae_eq hae hcont_sol continuousOn_const
        (fun x hx ↦ subset_closure (by rwa [sec3Domain.isOpen.interior_eq]))
    have hx1 : WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ) ∈ (sec3Domain : Set E₂) :=
      (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 4)).2 fun i ↦ by fin_cases i <;> norm_num
    have hx2 : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∈ (sec3Domain : Set E₂) :=
      (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 4)).2 fun i ↦ by fin_cases i <;> norm_num
    have h1 := hpt hx1
    have h2 := hpt hx2
    simp only [sec3SolFun_def, Function.const_apply, Matrix.cons_val_zero] at h1 h2
    linarith
  obtain ⟨hcont, hae⟩ := continuous_preciseRepresentative_of_isBoundedWeakSolution
    isAnisotropicEllipticCoeff_sec3 integrableOn_sec3Source isBoundedWeakSolution_sec3
    isWolffPotentialVanishing_sec3Source
  exact ⟨hpne, isAnisotropicEllipticCoeff_sec3, integrableOn_sec3Source, hf_pos,
    isBoundedWeakSolution_sec3, isWolffPotentialVanishing_sec3Source, hnot_const, hcont, hae⟩

end NonVacuityWitness

end Papers.arxiv_2505_03381

end
