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

public import Papers.arxiv_2505_03381.KilpelainenMalyBounds

/-!
# Kilpeläinen--Malý Iteration Step Lemma (`\label{lem3.2}`, `\label{eq3.16}`)

This module completes Section 3.5 (`\label{lem3.2}` and `\label{eq3.16}`) of
Savchenko--Skrypnik--Yevgenieva (`arXiv:2505.03381`), defining the calibrated threshold `kmKappa`
and iteration constant `kmConst` and proving the recursive step inequality `kilpelainenMalyLemma`.

## Main declarations

* `kmKappa`, `kmKappa_pos`, `kmKappa_lt_one`, `kmConst`, `one_le_kmConst`, `kmConst_pos`.
* `kilpelainenMalyLemma` (`\label{lem3.2}` / `\label{eq3.16}`).

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.5 (`\label{lem3.2}`, `\label{eq3.16}`--`\label{eq3.23}`): `kmKappa`,
    `kmConst`, `kilpelainenMalyLemma`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Calibrated Threshold `κ` and Constant `γ` -/

section Constants

private def kmConstDeriv (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  (N : ℝ) * (2 : ℝ) ^ (2 * pMax hN p) *
    ((pMin hN p / (pMin hN p - 1 - lam)) * ((pMax hN p + 1) / pMin hN p)) ^ pMax hN p

private lemma kmConstDeriv_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam_lt : lam < pMin hN p - 1) : 0 < kmConstDeriv hN p lam := by
  have hp1 : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hpN : 0 < pMax hN p + 1 := by linarith [one_lt_pMax hN hp]
  have hsub : 0 < pMin hN p - 1 - lam := by linarith
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  dsimp only [kmConstDeriv]
  positivity

private def kmConstEnergy (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) : ℝ :=
  localEnergyConst hN p K₁ K₂ (2 * M) lam (pMax hN p + 1)

private lemma kmConstEnergy_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hlam : 0 < lam) (M : ℝ) :
    0 < kmConstEnergy hN p K₁ K₂ M lam :=
  localEnergyConst_pos hN hp hK₁ hK₂ hlam (by linarith [one_lt_pMax hN hp]) (2 * M)

private def kmConstKappaCoeff (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) : ℝ :=
  (kmConstEnergy hN p K₁ K₂ M lam +
    kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1))) *
    kmConst220 hN p lam

private def kmConstHigh (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) : ℝ :=
  let q := kmExponentQ hN p lam
  kmConstTroisiPrefac hN p lam * (2 : ℝ) ^ (q / (N : ℝ)) *
    (max (kmConstKappaCoeff hN p K₁ K₂ M lam) (kmConstEnergy hN p K₁ K₂ M lam)) ^ (q / (N : ℝ))

private lemma kmConstHigh_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hlam : 0 < lam) (M : ℝ) :
    0 < kmConstHigh hN p K₁ K₂ M lam := by
  have hE := kmConstEnergy_pos hN hp hK₁ hK₂ hlam M
  have hm : 0 < max (kmConstKappaCoeff hN p K₁ K₂ M lam) (kmConstEnergy hN p K₁ K₂ M lam) :=
    hE.trans_le (le_max_right _ _)
  have hP := kmConstTroisiPrefac_pos hN hp hlam
  dsimp only [kmConstHigh]
  positivity

/-- Calibrated threshold `κ ∈ (0, 1)` in Section 3.4.1 and line 541 depending only on
`(N, p, K₁, K₂, M, λ)`. -/
def kmKappa (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) : ℝ :=
  min (1 / 2) ((4 * kmConstHigh hN p K₁ K₂ M lam) ^ (-1 / (kmExponentQ hN p lam / (N : ℝ) - 1)))

/-- Strict positivity `0 < kmKappa` under `IsAnisotropicExponents p`, `0 < K₁, K₂`, `0 < λ`. -/
theorem kmKappa_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hlam : 0 < lam) (M : ℝ) :
    0 < kmKappa hN p K₁ K₂ M lam := by
  dsimp only [kmKappa]
  exact lt_min (by norm_num)
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (kmConstHigh_pos hN hp hK₁ hK₂ hlam M)) _)

/-- Upper bound `kmKappa < 1` (`kmKappa ≤ 1 / 2`). -/
theorem kmKappa_lt_one (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) :
    kmKappa hN p K₁ K₂ M lam < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

/-- Explicit data-only constant `γ ≥ 1` in Lemma 3.2 (`\label{eq3.16}`). -/
def kmConst (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) : ℝ :=
  let q := kmExponentQ hN p lam
  let κ := kmKappa hN p K₁ K₂ M lam
  max 1 (((2 * kmConstHigh hN p K₁ K₂ M lam / κ) ^ ((N : ℝ) / q)) ^ (1 / ((N : ℝ) - 1)))

/-- Lower bound `1 ≤ kmConst`. -/
theorem one_le_kmConst (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) :
    1 ≤ kmConst hN p K₁ K₂ M lam := le_max_left _ _

/-- Strict positivity `0 < kmConst`. -/
theorem kmConst_pos (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M lam : ℝ) :
    0 < kmConst hN p K₁ K₂ M lam := zero_lt_one.trans_le (one_le_kmConst hN p K₁ K₂ M lam)

end Constants

/-! ### Abstract Algebraic Step Closer for Lemma 3.2 -/

section Lemma32

private lemma km_algebra_finish {N_r q H κ dj Z_f Fint θ γ₁ : ℝ} (hN_pos : 0 < N_r)
    (hN1 : 0 < N_r - 1) (hq_gt : N_r < q) (hH : 0 < H) (hκ_pos : 0 < κ)
    (hκ_le : κ ≤ (4 * H) ^ (-1 / (q / N_r - 1))) (hθ : 0 < θ) (hZ_nn : 0 ≤ Z_f)
    (hI_nn : 0 ≤ Fint) (hdj_pos : 0 < dj) (hZ_eq : Z_f = θ ^ (-γ₁) * dj ^ (1 - N_r) * Fint)
    (hsum_k : κ ≤ (1 / 4 : ℝ) * κ + H * (κ ^ (q / N_r) + Z_f ^ (q / N_r))) :
    dj ≤ ((2 * H / κ) ^ (N_r / q)) ^ (1 / (N_r - 1)) * (θ ^ (-γ₁) * Fint) ^ (1 / (N_r - 1)) := by
  have hq_pos : 0 < q := hN_pos.trans hq_gt
  have hsub_pos : 0 < q / N_r - 1 := sub_pos.2 ((one_lt_div hN_pos).2 hq_gt)
  have hpow_le : κ ^ (q / N_r - 1) ≤ (4 * H)⁻¹ := by
    have h1 := Real.rpow_le_rpow hκ_pos.le hκ_le hsub_pos.le
    rw [← Real.rpow_mul (by positivity),
      show -1 / (q / N_r - 1) * (q / N_r - 1) = -1 by field_simp [hsub_pos.ne'],
      Real.rpow_neg_one] at h1
    exact h1
  have hκ_absorb : H * κ ^ (q / N_r) ≤ (1 / 4 : ℝ) * κ := by
    calc H * κ ^ (q / N_r) = (H * κ ^ (q / N_r - 1)) * κ := by
          rw [mul_assoc]; congr 1
          conv_rhs => rhs; rw [← Real.rpow_one κ]
          rw [← Real.rpow_add hκ_pos, sub_add_cancel]
      _ ≤ (H * (4 * H)⁻¹) * κ := by gcongr
      _ = (1 / 4 : ℝ) * κ := by field_simp [hH.ne']
  have hZ_lower : κ / (2 * H) ≤ Z_f ^ (q / N_r) := by
    rw [div_le_iff₀ (mul_pos two_pos hH)]
    linarith
  have hZ_lower3 : (κ / (2 * H)) ^ (N_r / q) ≤ Z_f := by
    have h1 := Real.rpow_le_rpow (by positivity) hZ_lower (div_pos hN_pos hq_pos).le
    rwa [← Real.rpow_mul hZ_nn,
      show q / N_r * (N_r / q) = 1 by field_simp [hq_pos.ne', hN_pos.ne'], Real.rpow_one] at h1
  have hZ_eq_mul : Z_f = dj ^ (-(N_r - 1)) * (θ ^ (-γ₁) * Fint) := by
    rw [hZ_eq, show (1 : ℝ) - N_r = -(N_r - 1) by ring]; ring
  have hneg_pos : 0 < (κ / (2 * H)) ^ (N_r / q) := by positivity
  rw [hZ_eq_mul, Real.rpow_neg hdj_pos.le] at hZ_lower3
  have hmul := mul_le_mul_of_nonneg_left hZ_lower3
    (Real.rpow_pos_of_pos hdj_pos (N_r - 1)).le
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hdj_pos (N_r - 1)).ne', one_mul] at hmul
  have hinv : dj ^ (N_r - 1) ≤ (θ ^ (-γ₁) * Fint) / (κ / (2 * H)) ^ (N_r / q) :=
    (le_div_iff₀ hneg_pos).2 hmul
  have hdiv_inv : ((κ / (2 * H)) ^ (N_r / q))⁻¹ = (2 * H / κ) ^ (N_r / q) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hd_N1_le : dj ^ (N_r - 1) ≤ ((2 * H / κ) ^ (N_r / q)) * (θ ^ (-γ₁) * Fint) :=
    hinv.trans_eq (by rw [div_eq_mul_inv, hdiv_inv, mul_comm])
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hdj_pos.le _) hd_N1_le (div_pos one_pos hN1).le
  rwa [← Real.rpow_mul hdj_pos.le, mul_one_div_cancel hN1.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (Real.rpow_nonneg hθ.le _) hI_nn)] at h1

/-- **Kilpeläinen--Malý Iteration Step Lemma (`\label{lem3.2}`, `\label{eq3.16}`).**
For any `0 < λ < p₁ - 1`, nonnegative bounded weak solution `w` (`0 ≤ w ≤ 1` a.e. on `B₁`),
`y ∈ openCube 0 (1 / 2)`, `0 < θ ≤ ω ≤ max 1 (4 * M)`, and `j ≥ 1`, the step sizes `δ_j` of
`kmDelta` (calibrated with `κ = kmKappa hN p K₁ K₂ M lam`) satisfy
`δ_j ≤ (1 / 2) * δ_{j - 1} + γ * r_j + γ * (θ ^ (-γ₁) * ∫ |f̃|) ^ (1 / (N - 1))`. -/
theorem kilpelainenMalyLemma (hN : 1 ≤ N) {a : Fin N → E → E → ℝ} {p : Fin N → ℝ}
    {K₁ K₂ : ℝ} (ha : IsAnisotropicEllipticCoeff (openCube (0 : Fin N → ℝ) 1) a p K₁ K₂)
    {f : E → ℝ} (hf : IntegrableOn f (openCube (0 : Fin N → ℝ) 1 : Set E) volume)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw_sol : IsWeakSolution (openCube (0 : Fin N → ℝ) 1) a p f w)
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x)
    (hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value w x ≤ 1)
    {lam θ ω M : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1)
    (hθ : 0 < θ) (hθω : θ ≤ ω) (hωM : ω ≤ max 1 (4 * M))
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) {j : ℕ} (hj : 1 ≤ j) :
    let κ := kmKappa hN p K₁ K₂ M lam
    let v := shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg
    let δ := kmDelta hN p lam κ θ (W1p.value v) y
    let γ := kmConst hN p K₁ K₂ M lam
    δ j ≤ (1 / 2 : ℝ) * δ (j - 1) + γ * kmRadius j +
      γ * (θ ^ (-kmGamma1 hN p lam) *
        ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
          |f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) := by
  dsimp only
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
  have hp := ha.exponents
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hN2 : 2 ≤ N := hp.two_le_dim
  have hN1 : 0 < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  let κ : ℝ := kmKappa hN p K₁ K₂ M lam
  have hκ_pos : 0 < κ := kmKappa_pos hN hp hK₁ hK₂ hlam M
  let γ : ℝ := kmConst hN p K₁ K₂ M lam
  have hγ_ge1 : 1 ≤ γ := one_le_kmConst hN p K₁ K₂ M lam
  let α : ℝ := θ / ω
  have hα_pos : 0 < α := div_pos hθ (hθ.trans_le hθω)
  let v := shiftedInvW1p hα_pos hw_nonneg
  have hv_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p v :=
    memAnisotropicW1p_shiftedInvW1p hα_pos hw_sol.memAnisotropicW1p hw_nonneg
  have hv_bdd_alpha : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      |W1p.value v x| ≤ α⁻¹ := by
    filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg, hw_nonneg] with x h1 h2
    rw [h1, abs_of_nonneg (shiftedInvVal_nonneg _ _)]
    exact shiftedInvVal_le hα_pos h2
  set kl := kmLevel hN p lam κ θ (W1p.value v) y l
  set kj := kmLevel hN p lam κ θ (W1p.value v) y (l + 1)
  set dl := kmDelta hN p lam κ θ (W1p.value v) y l
  set dj := kmDelta hN p lam κ θ (W1p.value v) y (l + 1)
  set rj := kmRadius (l + 1)
  set rl := kmRadius l
  have hrj_pos : 0 < rj := kmRadius_pos (l + 1)
  have hrl_pos : 0 < rl := kmRadius_pos l
  have hdj_pos : 0 < dj := kmDelta_pos hN hp hlam.le κ θ (W1p.value v) y (l + 1)
  have hdl_pos : 0 < dl := kmDelta_pos hN hp hlam.le κ θ (W1p.value v) y l
  by_cases hcase : dj ≤ (1 / 2 : ℝ) * dl + rj
  · have hr_le : rj ≤ γ * rj := le_mul_of_one_le_left hrj_pos.le hγ_ge1
    have hf_nn : 0 ≤ γ * (θ ^ (-kmGamma1 hN p lam) *
        ∫ x in (openCube y.ofLp rl : Set E), |f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) :=
      mul_nonneg (zero_le_one.trans hγ_ge1) (Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg hθ.le _) (setIntegral_nonneg
          (openCube y.ofLp rl).isOpen.measurableSet fun _ _ ↦ abs_nonneg _)) _)
    linarith
  · push Not at hcase
    have hdl_half_lt : (1 / 2 : ℝ) * dl < dj := by linarith
    have hrj_le_dj : rj ≤ dj := kmRadius_le_kmDelta hN hp hlam.le κ θ (W1p.value v) y (l + 1)
    have hkj_pos : 0 < kj := zero_lt_one.trans_le
      (one_le_kmLevel hN hp hlam.le κ θ (W1p.value v) y (l + 1))
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
    have hv_meas : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
    have hv_int_max : IntegrableOn
        (fun x ↦ max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1)))
        (openCube (0 : Fin N → ℝ) 1 : Set E) volume := by
      have hexp_pos : 0 < (1 + lam) * (pMax hN p - 1) :=
        zero_lt_one.trans (one_lt_mul_pMax_sub_one hN2 hp hlam)
      have hB1_fin : volume (openCube (0 : Fin N → ℝ) 1 : Set E) < ⊤ :=
        (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top
      refine (integrableOn_const (C := α⁻¹ ^ ((1 + lam) * (pMax hN p - 1)))
        hB1_fin.ne).mono'
        (((hv_meas.max measurable_const).pow_const _).aestronglyMeasurable) ?_
      filter_upwards [hv_bdd_alpha] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      have hmax : max (W1p.value v x) 0 ≤ α⁻¹ := max_le (abs_le.1 hx).2 (inv_nonneg.2 hα_pos.le)
      exact Real.rpow_le_rpow (le_max_right _ _) hmax hexp_pos.le
    have hAl_le_kappa : kmLevelIntegral hN p lam θ (W1p.value v) y l kl kj ≤ κ :=
      kmLevelIntegral_le_kappa hN hp hlam hlam_lt hκ_pos hθ hv_meas.aestronglyMeasurable
        hv_int_max hy l
    have hAj_eq_kappa : kmLevelIntegral hN p lam θ (W1p.value v) y (l + 1) kj
        (kmLevel hN p lam κ θ (W1p.value v) y (l + 2)) = κ :=
      kmLevelIntegral_eq_kappa_of_gt hN (by omega)
        (by simpa only [Nat.add_sub_cancel] using hdl_half_lt)
    let Bj : Opens E := anisotropicBox hN p dj y rj
    let ζj : E → ℝ := anisotropicBoxCutoffFun hN p dj y rj
    let q : ℝ := kmExponentQ hN p lam
    let m : ℝ := kmCutoffPowerM hN p lam
    let ε : ℝ := kmEps hN p lam
    have hq_gt_N : (N : ℝ) < q := natCast_lt_kmExponentQ hN hp hlam hlam_lt
    have hq_pos : 0 < q := hN_pos.trans hq_gt_N
    have hm_sub : 0 < m - pMax hN p := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
    have hBj_Qrl_B1 := box_succ_inclusions hN hp hy l hdl_pos
      (by linarith : dl / 2 ≤ dj) hrj_le_dj
    have hBj_sub_Qrl : (Bj : Set E) ⊆ (openCube y.ofLp rl : Set E) := hBj_Qrl_B1.2.2.1
    have hQrl_sub_B1 : (openCube y.ofLp rl : Set E) ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) :=
      hBj_Qrl_B1.2.2.2
    have hBj_sub_B1 : Bj ≤ openCube (0 : Fin N → ℝ) 1 := fun x hx ↦ hQrl_sub_B1 (hBj_sub_Qrl hx)
    have h319_3220 := bound_eq3_19_and_eq3_220 hN hp hlam hlam_lt hθ hv_meas
      ⟨α⁻¹, hv_bdd_alpha⟩ hy l hAl_le_kappa
    have htroisi := troisi_psi_bound hN hp hlam hlam_lt hv_w1p ⟨α⁻¹, hv_bdd_alpha⟩
      hkj_pos hdj_pos hrj_pos hBj_sub_B1
    have hBj_meas : MeasurableSet (Bj : Set E) := Bj.isOpen.measurableSet
    have hSj_meas : MeasurableSet ((Bj : Set E) ∩ {x | kj < W1p.value v x}) :=
      hBj_meas.inter (hv_meas measurableSet_Ioi)
    have hE_meas : MeasurableSet {x ∈ (Bj : Set E) |
        kj < W1p.value v x ∧ ε < (W1p.value v x - kj) / dj} :=
      hBj_meas.inter ((hv_meas measurableSet_Ioi).inter
        (((hv_meas.sub measurable_const).div_const dj) measurableSet_Ioi))
    let S_j : Set E := (Bj : Set E) ∩ {x | kj < W1p.value v x}
    let Lset : Set E := {x ∈ (Bj : Set E) | kj < W1p.value v x ∧ (W1p.value v x - kj) / dj ≤ ε}
    let Eset : Set E := {x ∈ (Bj : Set E) | kj < W1p.value v x ∧ ε < (W1p.value v x - kj) / dj}
    let gA : E → ℝ := fun x ↦
      ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p)
    have hL_bound : θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
        ∫ x in Lset, gA x ≤ (1 / 4 : ℝ) * κ := h319_3220.1
    have h220_bound : θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
        ∫ x in S_j, (1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ≤
        kmConst220 hN p lam * κ := h319_3220.2
    have hgA_int_Sj : IntegrableOn gA S_j volume := by
      have hexp_pos : 0 < (1 + lam) * (pMax hN p - 1) :=
        zero_lt_one.trans (one_lt_mul_pMax_sub_one hN2 hp hlam)
      have hSj_fin : volume S_j < ⊤ :=
        (measure_mono inter_subset_left).trans_lt
          (isBounded_anisotropicBox hN p dj y rj).measure_lt_top
      have hmeas : AEStronglyMeasurable gA (volume.restrict S_j) :=
        ((((hv_meas.sub measurable_const).div_const dj).pow_const _).mul
          ((contDiff_anisotropicBoxCutoffFun hN p dj y rj).continuous.measurable.pow_const
            _)).aestronglyMeasurable
      refine (integrableOn_const (C := ((|α⁻¹| + |kj|) / dj) ^ ((1 + lam) * (pMax hN p - 1)))
        hSj_fin.ne).mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left.trans (SetLike.coe_subset_coe.2 hBj_sub_B1)) hv_bdd_alpha,
        ae_restrict_mem hSj_meas] with x hxCv hxS
      have hpos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxS.2) hdj_pos
      have hζ_nn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
      have hζ_le := Real.rpow_le_one hζ_nn (anisotropicBoxCutoffFun_le_one hN p dj y rj x) hm_sub.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hζ_nn _))]
      have hle : (W1p.value v x - kj) / dj ≤ (|α⁻¹| + |kj|) / dj :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.1 hxCv).2, le_abs_self α⁻¹, neg_abs_le kj])
          hdj_pos.le
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) hζ_le).trans
        (Real.rpow_le_rpow hpos.le hle hexp_pos.le)
    have hSj_eq_union : S_j = Lset ∪ Eset := by
      ext x; simp only [S_j, Lset, Eset, mem_inter_iff, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hxB, hxk⟩
        rcases le_or_gt ((W1p.value v x - kj) / dj) ε with h | h
        · exact Or.inl ⟨hxB, hxk, h⟩
        · exact Or.inr ⟨hxB, hxk, h⟩
      · rintro (⟨hxB, hxk, _⟩ | ⟨hxB, hxk, _⟩) <;> exact ⟨hxB, hxk⟩
    have hLE_disj : Disjoint Lset Eset := Set.disjoint_left.2 fun x h1 h2 ↦ h1.2.2.not_gt h2.2.2
    have hAj_split : θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
        ∫ x in S_j, gA x =
        θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          (∫ x in Lset, gA x) +
        θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          (∫ x in Eset, gA x) := by
      have hu := setIntegral_union hLE_disj hE_meas (hgA_int_Sj.mono_set (by
        rw [hSj_eq_union]; exact subset_union_left)) (hgA_int_Sj.mono_set (by
        rw [hSj_eq_union]; exact subset_union_right))
      rw [hSj_eq_union, hu]
      ring
    have hAj_eq_Sj : kmLevelIntegral hN p lam θ (W1p.value v) y (l + 1) kj
        (kmLevel hN p lam κ θ (W1p.value v) y (l + 2)) =
        θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          ∫ x in S_j, gA x := by
      rw [kmLevelIntegral_def, kmLevel_succ hN p lam κ θ (W1p.value v) y (l + 1),
        add_sub_cancel_left]
      change θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
        ∫ x in (Bj : Set E), max ((W1p.value v x - kj) / dj) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
          ζj x ^ (m - pMax hN p) = _
      have hae_ind : (fun x ↦ max ((W1p.value v x - kj) / dj) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
          ζj x ^ (m - pMax hN p)) =
          {x | kj < W1p.value v x}.indicator gA := by
        ext x; by_cases hx : kj < W1p.value v x
        · rw [indicator_of_mem hx]; dsimp only [gA]
          rw [max_eq_left (div_pos (sub_pos.2 hx) hdj_pos).le]
        · rw [indicator_of_notMem hx,
            max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hx)) hdj_pos.le),
            Real.zero_rpow (zero_lt_one.trans (one_lt_mul_pMax_sub_one hN2 hp hlam)).ne', zero_mul]
      have hind_pre : {x | kj < W1p.value v x}.indicator gA =
          (W1p.value v ⁻¹' Set.Ioi kj).indicator gA := rfl
      have h_int_eq : ∫ x in (Bj : Set E), max ((W1p.value v x - kj) / dj) 0 ^
            ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) =
          ∫ x in S_j, gA x := by
        calc ∫ x in (Bj : Set E), max ((W1p.value v x - kj) / dj) 0 ^
              ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p)
            = ∫ x in (Bj : Set E), {x | kj < W1p.value v x}.indicator gA x :=
                setIntegral_congr_fun hBj_meas fun x _ ↦ congr_fun hae_ind x
          _ = ∫ x in S_j, gA x := by
                rw [hind_pre, setIntegral_indicator (hv_meas measurableSet_Ioi)]; rfl
      rw [h_int_eq]
    have hζj_cd : ContDiff ℝ 1 ζj := contDiff_anisotropicBoxCutoffFun hN p dj y rj
    have hζj_cpt : HasCompactSupport ζj :=
      hasCompactSupport_anisotropicBoxCutoffFun hN p hdj_pos y hrj_pos
    have hζj_supp : tsupport ζj ⊆ (Bj : Set E) :=
      tsupport_anisotropicBoxCutoffFun_subset hN p hdj_pos y hrj_pos
    have hζj_range : ∀ x, ζj x ∈ Set.Icc 0 1 := fun x ↦
      ⟨anisotropicBoxCutoffFun_nonneg hN p dj y rj x, anisotropicBoxCutoffFun_le_one hN p dj y rj x⟩
    have hζj_grad : ∀ x (i : Fin N),
        |∇ ζj x i| ≤ 2 ^ (pMax hN p / p i + 1) * dj ^ ((pMax hN p - p i) / p i) /
          rj ^ (pMax hN p / p i) := fun x i ↦ by
      simpa only [anisotropicBoxHalfSide_def] using
        abs_gradient_anisotropicBoxCutoffFun_apply_le hp hdj_pos y hrj_pos x i
    have hωM_eff : ω ≤ max 1 (2 * (2 * M)) := by
      simpa only [show (2 : ℝ) * (2 * M) = 4 * M by ring] using hωM
    have hloc := localEnergyEstimate hN ha hf hw_sol hw_nonneg hw_le_one hlam
      (by linarith : pMax hN p ≤ pMax hN p + 1) hkj_pos hdj_pos
      hrj_pos hθ hθω hωM_eff hBj_sub_B1 hζj_cd hζj_cpt hζj_supp hζj_range hζj_grad
    let Y1 : Fin N → ℝ := fun i ↦
      dj ^ p i * ∫ x in S_j,
        |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
          ζj x ^ (pMax hN p + 1) / dj ^ p i
    let Y2 : Fin N → ℝ := fun i ↦
      dj ^ p i * ∫ x in S_j,
        (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
          (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)
    let rhsTerm : Fin N → E → ℝ := fun i x ↦
      |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
        ζj x ^ (pMax hN p + 1) / dj ^ p i +
        (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
          (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)
    have hY_sum_le : ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x =
        ∑ i : Fin N, Y1 i + ∑ i : Fin N, Y2 i := by
      have h_each : ∀ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x = Y1 i + Y2 i := fun i ↦ by
        let g1 : E → ℝ := fun x ↦
          |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
            ζj x ^ (pMax hN p + 1) / dj ^ p i
        let g2 : E → ℝ := fun x ↦
          (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
            (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)
        have ht1 : IntegrableOn g1 S_j volume :=
          integrableOn_kmEnergyTerm hN hp hlam hv_w1p hdj_pos hBj_sub_B1 i
        have ht2 : IntegrableOn g2 S_j volume :=
          integrableOn_kmDerivTerm hN hp hlam_lt hv_bdd_alpha hdj_pos hrj_pos hBj_sub_B1 i
        have hadd : ∫ x in S_j, rhsTerm i x = (∫ x in S_j, g1 x) + ∫ x in S_j, g2 x :=
          integral_add ht1 ht2
        calc dj ^ p i * ∫ x in S_j, rhsTerm i x
            = dj ^ p i * ((∫ x in S_j, g1 x) + ∫ x in S_j, g2 x) := by rw [hadd]
          _ = Y1 i + Y2 i := by simp only [Y1, Y2, g1, g2, mul_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ h_each i
    have hY1_eq : ∑ i : Fin N, Y1 i =
        ∑ i : Fin N, ∫ x in S_j,
          |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
            ζj x ^ (pMax hN p + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Y1]; rw [← integral_const_mul]
      refine setIntegral_congr_fun hSj_meas fun x _ ↦ ?_
      have hd0 : dj ^ p i ≠ 0 := (Real.rpow_pos_of_pos hdj_pos _).ne'
      field_simp [hd0]
    have hY1_le : ∑ i : Fin N, Y1 i ≤
        kmConstEnergy hN p K₁ K₂ M lam *
          ((dj / rj) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) *
            (∫ x in S_j,
              (1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) +
            dj * θ ^ (-(2 * (pMax hN p - 1))) *
              ∫ x in (Bj : Set E), |f x| * ζj x ^ (pMax hN p + 1)) := by
      rw [hY1_eq]
      have hloc' := hloc
      simp_rw [add_sub_cancel_left, Real.rpow_one] at hloc'
      exact hloc'
    set I_S : ℝ := ∫ x in S_j,
      (1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x
    have hI_S_nn : 0 ≤ I_S := setIntegral_nonneg hSj_meas fun x hxS ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [div_pos (sub_pos.2 hxS.2) hdj_pos]) _)
        (hζj_range x).1
    have hY2_le : ∑ i : Fin N, Y2 i ≤
        kmConstDeriv hN p lam * ((dj / rj) ^ pMax hN p * I_S) := by
      have hI_S_int : IntegrableOn (fun x ↦
          (1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) S_j volume := by
        have hSj_fin : volume S_j < ⊤ :=
          (measure_mono inter_subset_left).trans_lt
            (isBounded_anisotropicBox hN p dj y rj).measure_lt_top
        have hmeas : AEStronglyMeasurable (fun x ↦
            (1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x)
            (volume.restrict S_j) :=
          (((measurable_const.add ((hv_meas.sub measurable_const).div_const dj)).pow_const _).mul
            hζj_cd.continuous.measurable).aestronglyMeasurable
        refine (integrableOn_const (C := (1 + (|α⁻¹| + |kj|) / dj) ^ ((1 + lam) * (pMax hN p - 1)))
          hSj_fin.ne).mono' hmeas ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left.trans (SetLike.coe_subset_coe.2 hBj_sub_B1)) hv_bdd_alpha,
          ae_restrict_mem hSj_meas] with x hxCv hxS
        have hσ_pos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxS.2) hdj_pos
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (hζj_range x).1)]
        have hle : 1 + (W1p.value v x - kj) / dj ≤ 1 + (|α⁻¹| + |kj|) / dj := by
          gcongr; linarith [(abs_le.1 hxCv).2, le_abs_self α⁻¹, neg_abs_le kj]
        have hexp_nn : 0 ≤ (1 + lam) * (pMax hN p - 1) :=
          (zero_lt_one.trans (one_lt_mul_pMax_sub_one hN2 hp hlam)).le
        exact (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) (hζj_range x).2).trans
          (Real.rpow_le_rpow (by linarith) hle hexp_nn)
      have hY2_i : ∀ i : Fin N, Y2 i ≤
          (2 : ℝ) ^ (2 * pMax hN p) *
            ((pMin hN p / (pMin hN p - 1 - lam)) * ((pMax hN p + 1) / pMin hN p)) ^ pMax hN p *
            ((dj / rj) ^ pMax hN p * I_S) := fun i ↦ by
        have hpi_le := le_pMax hN hp.monotone i
        have hrat_ge1 : 1 ≤ (pMax hN p + 1) / pMin hN p :=
          (one_le_div hp1_pos).2 (by linarith [pMin_le_pMax hN hp.monotone])
        have hrat_pow : ((pMax hN p + 1) / pMin hN p) ^ p i ≤
            ((pMax hN p + 1) / pMin hN p) ^ pMax hN p :=
          Real.rpow_le_rpow_of_exponent_le hrat_ge1 hpi_le
        let C_i : ℝ := (2 : ℝ) ^ (2 * pMax hN p) *
          ((pMin hN p / (pMin hN p - 1 - lam)) * ((pMax hN p + 1) / pMin hN p)) ^ pMax hN p *
          (dj / rj) ^ pMax hN p
        have hint_i : IntegrableOn (fun x ↦ dj ^ p i *
            ((kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
              (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x))) S_j volume :=
          (integrableOn_kmDerivTerm hN hp hlam_lt hv_bdd_alpha (kj := kj) hdj_pos hrj_pos
            hBj_sub_B1 i).const_mul (dj ^ p i)
        have hmono_i : ∫ x in S_j, dj ^ p i *
              ((kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
                (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)) ≤
            ∫ x in S_j, C_i *
              ((1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) := by
          refine setIntegral_mono_on hint_i (hI_S_int.const_mul C_i) hSj_meas fun x hxS ↦ ?_
          have hσ_pos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxS.2) hdj_pos
          have hW_p := kmAuxW_p_le_two_rpow hN hp hlam hlam_lt hσ_pos.le i
          have hgrad_dx := cutoff_grad_mul_dx_le hN hp hdj_pos hrj_pos y x i
          have hrpow_mul : ((pMin hN p / (pMin hN p - 1 - lam)) * ((pMax hN p + 1) / pMin hN p)) ^
                pMax hN p =
              (pMin hN p / (pMin hN p - 1 - lam)) ^ pMax hN p *
                ((pMax hN p + 1) / pMin hN p) ^ pMax hN p :=
            Real.mul_rpow (by positivity) (by positivity)
          have hsub_pos : 0 < pMin hN p - 1 - lam := by linarith
          have hpN1_pos : 0 < (pMax hN p + 1) / pMin hN p := by
            exact div_pos (by linarith [one_lt_pMax hN hp]) hp1_pos
          have hW_nn := kmAuxW_nonneg hp1_pos hlam_lt ((W1p.value v x - kj) / dj)
          have hI_pt_nn : 0 ≤ 1 + (W1p.value v x - kj) / dj := by linarith
          calc dj ^ p i * ((kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
                (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x))
              = (dj ^ p i * |∇ ζj x i| ^ p i) *
                  (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
                  ((pMax hN p + 1) / pMin hN p) ^ p i * ζj x := by ring
            _ ≤ ((2 : ℝ) ^ (2 * pMax hN p) * (dj ^ pMax hN p / rj ^ pMax hN p)) *
                  ((pMin hN p / (pMin hN p - 1 - lam)) ^ pMax hN p *
                    (1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1))) *
                  ((pMax hN p + 1) / pMin hN p) ^ pMax hN p * ζj x := by
                  refine mul_le_mul_of_nonneg_right ?_ (hζj_range x).1
                  refine mul_le_mul (mul_le_mul hgrad_dx hW_p (Real.rpow_nonneg hW_nn _)
                    (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                      (div_nonneg (Real.rpow_nonneg hdj_pos.le _) (Real.rpow_nonneg hrj_pos.le _))))
                    hrat_pow (Real.rpow_nonneg hpN1_pos.le _)
                    (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                      (div_nonneg (Real.rpow_nonneg hdj_pos.le _) (Real.rpow_nonneg hrj_pos.le _)))
                      (mul_nonneg (Real.rpow_nonneg (div_pos hp1_pos hsub_pos).le _)
                        (Real.rpow_nonneg hI_pt_nn _)))
            _ = C_i * ((1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) := by
                  dsimp only [C_i]; rw [hrpow_mul, Real.div_rpow hdj_pos.le hrj_pos.le]; ring
        have hY2_eq : Y2 i = ∫ x in S_j, dj ^ p i *
            ((kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
              (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)) := by
          dsimp only [Y2]; rw [← integral_const_mul]
        have hRHS_eq : ∫ x in S_j, C_i *
              ((1 + (W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) =
            C_i * I_S := by
          rw [integral_const_mul]
        have hC_assoc : C_i * I_S =
            (2 : ℝ) ^ (2 * pMax hN p) *
              ((pMin hN p / (pMin hN p - 1 - lam)) * ((pMax hN p + 1) / pMin hN p)) ^ pMax hN p *
              ((dj / rj) ^ pMax hN p * I_S) := by
          dsimp only [C_i]; ring
        exact (hY2_eq.trans_le (hmono_i.trans_eq hRHS_eq)).trans_eq hC_assoc
      calc ∑ i : Fin N, Y2 i
          ≤ ∑ _i : Fin N, (2 : ℝ) ^ (2 * pMax hN p) *
              ((pMin hN p / (pMin hN p - 1 - lam)) * ((pMax hN p + 1) / pMin hN p)) ^ pMax hN p *
              ((dj / rj) ^ pMax hN p * I_S) := Finset.sum_le_sum fun i _ ↦ hY2_i i
        _ = kmConstDeriv hN p lam * ((dj / rj) ^ pMax hN p * I_S) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [kmConstDeriv]; ring
    have h1_le_theta_neg : 1 ≤ (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) *
        θ ^ (-(2 * (pMax hN p - 1))) := by
      have hθM : θ / max (1 : ℝ) (4 * M) ≤ 1 :=
        (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2 (hθω.trans hωM)
      have hθM_pos : 0 < θ / max (1 : ℝ) (4 * M) :=
        div_pos hθ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hpow1 : (θ / max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) ≤ 1 :=
        Real.rpow_le_one hθM_pos.le hθM (by linarith [one_lt_pMax hN hp])
      have heq : (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) * θ ^ (-(2 * (pMax hN p - 1))) =
          ((θ / max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)))⁻¹ := by
        rw [Real.div_rpow hθ.le (zero_le_one.trans (le_max_left _ _)),
          Real.rpow_neg hθ.le, inv_div, ← div_eq_mul_inv]
      rw [heq]; exact (one_le_inv₀ (Real.rpow_pos_of_pos hθM_pos _)).2 hpow1
    set I_f : ℝ := ∫ x in (Bj : Set E), |f x| * ζj x ^ (pMax hN p + 1)
    have hI_f_le : I_f ≤ ∫ x in (openCube y.ofLp rl : Set E), |f x| ∂volume := by
      have hf_Qrl : IntegrableOn (fun x ↦ |f x|) (openCube y.ofLp rl : Set E) volume :=
        (hf.mono_set hQrl_sub_B1).abs
      have hpN1_nn : 0 ≤ pMax hN p + 1 := by linarith [one_lt_pMax hN hp]
      have h1 : I_f ≤ ∫ x in (Bj : Set E), |f x| ∂volume := by
        refine setIntegral_mono_on ?_ (hf_Qrl.mono_set hBj_sub_Qrl) hBj_meas fun x _ ↦ ?_
        · have hζ_cont : Continuous fun x ↦ ζj x ^ (pMax hN p + 1) := by
            have hcont_abs : Continuous fun x ↦ |ζj x| ^ (pMax hN p + 1) :=
              hζj_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hpN1_nn
            refine hcont_abs.congr fun x ↦ ?_
            rw [abs_of_nonneg (hζj_range x).1]
          refine (hf_Qrl.mono_set hBj_sub_Qrl).mono'
            ((hf_Qrl.mono_set hBj_sub_Qrl).aestronglyMeasurable.mul hζ_cont.aestronglyMeasurable) ?_
          filter_upwards with z
          have hζ_nn := Real.rpow_nonneg (hζj_range z).1 (pMax hN p + 1)
          have hζ_le := Real.rpow_le_one (hζj_range z).1 (hζj_range z).2 hpN1_nn
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hζ_nn)]
          exact mul_le_of_le_one_right (abs_nonneg _) hζ_le
        · have hζ_le := Real.rpow_le_one (hζj_range x).1 (hζj_range x).2 hpN1_nn
          exact mul_le_of_le_one_right (abs_nonneg _) hζ_le
      exact h1.trans (setIntegral_mono_set hf_Qrl (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hBj_sub_Qrl))
    set Fint : ℝ := ∫ x in (openCube y.ofLp rl : Set E), |f x| ∂volume
    have hFint_nn : 0 ≤ Fint := setIntegral_nonneg (openCube y.ofLp rl).isOpen.measurableSet
      fun _ _ ↦ abs_nonneg _
    let Z_f : ℝ := θ ^ (-kmGamma1 hN p lam) * dj ^ (1 - (N : ℝ)) * Fint
    have hZ_f_nn : 0 ≤ Z_f := mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.le _)
      (Real.rpow_nonneg hdj_pos.le _)) hFint_nn
    have hθ_split : θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * θ ^ (-(2 * (pMax hN p - 1))) =
        θ ^ (-kmGamma1 hN p lam) := by
      have hcal := kmGamma1_calibration hN hp hlam hlam_lt
      rw [← Real.rpow_add hθ]; congr 1; linarith
    have hθ_qN : (θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam))) ^ (q / (N : ℝ)) =
        θ ^ (-kmGamma1 hN p lam) := by
      rw [← Real.rpow_mul hθ.le,
        show -((N : ℝ) / q * kmGamma1 hN p lam) * (q / (N : ℝ)) = -kmGamma1 hN p lam by
          field_simp [hq_pos.ne', hN_pos.ne']]
    have hd_N_rpow : dj ^ (-(N : ℝ)) * dj = dj ^ (1 - (N : ℝ)) := by
      conv_rhs => rw [show (1 : ℝ) - N = -N + 1 by ring]
      rw [Real.rpow_add hdj_pos, Real.rpow_one]
    let C_coeff := max (kmConstKappaCoeff hN p K₁ K₂ M lam) (kmConstEnergy hN p K₁ K₂ M lam)
    have hC_coeff_pos : 0 < C_coeff :=
      (kmConstEnergy_pos hN hp hK₁ hK₂ hlam M).trans_le (le_max_right _ _)
    have hscaled_sum : θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
        ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x ≤ C_coeff * (κ + Z_f) := by
      have hED_nn : 0 ≤ kmConstEnergy hN p K₁ K₂ M lam +
          kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) :=
        (add_pos (kmConstEnergy_pos hN hp hK₁ hK₂ hlam M) (mul_pos (kmConstDeriv_pos hN hp hlam_lt)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _))).le
      have hIS_coeff : kmConstKappaCoeff hN p K₁ K₂ M lam * κ ≤ C_coeff * κ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hκ_pos.le
      have hsum_le : ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x ≤
          (kmConstEnergy hN p K₁ K₂ M lam +
            kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1))) *
            ((dj / rj) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S) +
          kmConstEnergy hN p K₁ K₂ M lam * (dj * θ ^ (-(2 * (pMax hN p - 1))) * I_f) := by
        rw [hY_sum_le]
        have hY2' : ∑ i : Fin N, Y2 i ≤
            kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) *
              ((dj / rj) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S) := by
          refine hY2_le.trans ?_
          have heq : kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) *
              ((dj / rj) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S) =
              kmConstDeriv hN p lam * ((dj / rj) ^ pMax hN p * I_S) *
                ((max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1)) *
                  θ ^ (-(2 * (pMax hN p - 1)))) := by
            ring
          rw [heq]
          exact le_mul_of_one_le_right
            (mul_nonneg (kmConstDeriv_pos hN hp hlam_lt).le
              (mul_nonneg (Real.rpow_nonneg (div_pos hdj_pos hrj_pos).le _) hI_S_nn))
            h1_le_theta_neg
        linarith
      have hpre_nn : 0 ≤ θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg hθ.le _) (Real.rpow_nonneg hdj_pos.le _)
      calc θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
            ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x
          ≤ θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
              ((kmConstEnergy hN p K₁ K₂ M lam +
                kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1))) *
                ((dj / rj) ^ pMax hN p * θ ^ (-(2 * (pMax hN p - 1))) * I_S) +
              kmConstEnergy hN p K₁ K₂ M lam * (dj * θ ^ (-(2 * (pMax hN p - 1))) * I_f)) :=
            mul_le_mul_of_nonneg_left hsum_le hpre_nn
        _ = (kmConstEnergy hN p K₁ K₂ M lam +
              kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1))) *
              (θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) * I_S) +
            kmConstEnergy hN p K₁ K₂ M lam *
              (θ ^ (-kmGamma1 hN p lam) * dj ^ (1 - (N : ℝ)) * I_f) := by
            have hd_pow : dj ^ (-(N : ℝ)) * (dj / rj) ^ pMax hN p =
                dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p := by
              rw [Real.div_rpow hdj_pos.le hrj_pos.le, ← mul_div_assoc, mul_comm (dj ^ (-(N : ℝ))),
                ← Real.rpow_add hdj_pos, sub_eq_add_neg]
            calc _ = (kmConstEnergy hN p K₁ K₂ M lam +
                  kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1))) *
                  ((θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * θ ^ (-(2 * (pMax hN p - 1)))) *
                    (dj ^ (-(N : ℝ)) * (dj / rj) ^ pMax hN p) * I_S) +
                kmConstEnergy hN p K₁ K₂ M lam *
                  ((θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * θ ^ (-(2 * (pMax hN p - 1)))) *
                    (dj ^ (-(N : ℝ)) * dj) * I_f) := by ring
              _ = _ := by rw [hd_pow, hθ_split, hd_N_rpow]
        _ ≤ (kmConstEnergy hN p K₁ K₂ M lam +
              kmConstDeriv hN p lam * (max (1 : ℝ) (4 * M)) ^ (2 * (pMax hN p - 1))) *
              (kmConst220 hN p lam * κ) +
            kmConstEnergy hN p K₁ K₂ M lam * Z_f :=
            add_le_add (mul_le_mul_of_nonneg_left h220_bound hED_nn)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_f_le
                (mul_nonneg (Real.rpow_nonneg hθ.le _) (Real.rpow_nonneg hdj_pos.le _)))
                (kmConstEnergy_pos hN hp hK₁ hK₂ hlam M).le)
        _ = kmConstKappaCoeff hN p K₁ K₂ M lam * κ + kmConstEnergy hN p K₁ K₂ M lam * Z_f := by
            dsimp only [kmConstKappaCoeff]; ring
        _ ≤ C_coeff * κ + C_coeff * Z_f :=
            add_le_add hIS_coeff (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ_f_nn)
        _ = C_coeff * (κ + Z_f) := by ring
    have hsum_rhs_nn : 0 ≤ ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg hdj_pos.le _)
        (setIntegral_nonneg hSj_meas fun x hxS ↦ by
          have hσ_pos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxS.2) hdj_pos
          have hW_nn := kmAuxW_nonneg hp1_pos hlam_lt ((W1p.value v x - kj) / dj)
          have hc_rat_nn : 0 ≤ ((pMax hN p + 1) / pMin hN p) ^ p i :=
            Real.rpow_nonneg (div_nonneg (by linarith [one_lt_pMax hN hp]) hp1_pos.le) _
          exact add_nonneg (div_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (by positivity)) (Real.rpow_nonneg (hζj_range x).1 _)) (Real.rpow_nonneg hdj_pos.le _))
            (mul_nonneg (Real.rpow_nonneg hW_nn _)
              (mul_nonneg (mul_nonneg hc_rat_nn (Real.rpow_nonneg (abs_nonneg _) _))
                (hζj_range x).1)))
    have hE_final : θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
        ∫ x in Eset, gA x ≤
        kmConstHigh hN p K₁ K₂ M lam * (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ))) := by
      have h_factor_eq : θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          ∫ x in Eset, gA x ≤
          kmConstTroisiPrefac hN p lam *
            (θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
              ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x) ^ (q / (N : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left htroisi
          (Real.rpow_nonneg hθ.le (-kmGamma1 hN p lam))
        calc θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
              ∫ x in Eset, gA x
            = θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p *
                ∫ x in Eset, gA x) := mul_assoc _ _ _
          _ ≤ θ ^ (-kmGamma1 hN p lam) * (kmConstTroisiPrefac hN p lam * dj ^ (-q) *
                (∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x) ^ (q / (N : ℝ))) := hmul
          _ = kmConstTroisiPrefac hN p lam *
                (θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
                  ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x) ^ (q / (N : ℝ)) := by
              rw [Real.mul_rpow
                  (mul_nonneg (Real.rpow_nonneg hθ.le _) (Real.rpow_nonneg hdj_pos.le _))
                  hsum_rhs_nn,
                Real.mul_rpow (Real.rpow_nonneg hθ.le _) (Real.rpow_nonneg hdj_pos.le _), hθ_qN,
                ← Real.rpow_mul hdj_pos.le,
                show -(N : ℝ) * (q / (N : ℝ)) = -q by field_simp [hN_pos.ne']]
              ring
      have h_pow_mono : (θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
          ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x) ^ (q / (N : ℝ)) ≤
          C_coeff ^ (q / (N : ℝ)) * (2 : ℝ) ^ (q / (N : ℝ)) *
            (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ))) := by
        have hnn : 0 ≤ θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
            ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.le _) (Real.rpow_nonneg hdj_pos.le _))
            hsum_rhs_nn
        have h1 : (θ ^ (-((N : ℝ) / q * kmGamma1 hN p lam)) * dj ^ (-(N : ℝ)) *
            ∑ i : Fin N, dj ^ p i * ∫ x in S_j, rhsTerm i x) ^ (q / (N : ℝ)) ≤
            (C_coeff * (κ + Z_f)) ^ (q / (N : ℝ)) :=
          Real.rpow_le_rpow hnn hscaled_sum (div_pos hq_pos hN_pos).le
        have h2 : (C_coeff * (κ + Z_f)) ^ (q / (N : ℝ)) =
            C_coeff ^ (q / (N : ℝ)) * (κ + Z_f) ^ (q / (N : ℝ)) :=
          Real.mul_rpow hC_coeff_pos.le (add_nonneg hκ_pos.le hZ_f_nn)
        have h3 : C_coeff ^ (q / (N : ℝ)) * (κ + Z_f) ^ (q / (N : ℝ)) ≤
            C_coeff ^ (q / (N : ℝ)) * ((2 : ℝ) ^ (q / (N : ℝ)) *
              (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow_mul hκ_pos.le hZ_f_nn
            (div_pos hq_pos hN_pos).le) (Real.rpow_nonneg hC_coeff_pos.le _)
        linarith
      calc θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
            ∫ x in Eset, gA x
          ≤ kmConstTroisiPrefac hN p lam * (C_coeff ^ (q / (N : ℝ)) * (2 : ℝ) ^ (q / (N : ℝ)) *
              (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ)))) :=
            h_factor_eq.trans (mul_le_mul_of_nonneg_left h_pow_mono
              (kmConstTroisiPrefac_pos hN hp hlam).le)
        _ = kmConstHigh hN p K₁ K₂ M lam * (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ))) := by
            dsimp only [kmConstHigh, C_coeff, q]; ring
    have hsum_k : κ ≤ (1 / 4 : ℝ) * κ +
        kmConstHigh hN p K₁ K₂ M lam * (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ))) := by
      have hadd := add_le_add hL_bound hE_final
      calc κ = kmLevelIntegral hN p lam θ (W1p.value v) y (l + 1) kj
              (kmLevel hN p lam κ θ (W1p.value v) y (l + 2)) := hAj_eq_kappa.symm
        _ = θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
              (∫ x in Lset, gA x) +
            θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
              (∫ x in Eset, gA x) := by rw [hAj_eq_Sj, hAj_split]
        _ ≤ (1 / 4 : ℝ) * κ +
              kmConstHigh hN p K₁ K₂ M lam * (κ ^ (q / (N : ℝ)) + Z_f ^ (q / (N : ℝ))) := hadd
    have hd_le_final := km_algebra_finish hN_pos hN1 hq_gt_N (kmConstHigh_pos hN hp hK₁ hK₂ hlam M)
      hκ_pos (min_le_right _ _) hθ hZ_f_nn hFint_nn hdj_pos rfl hsum_k
    have hc_le_gamma : ((2 * kmConstHigh hN p K₁ K₂ M lam / κ) ^ ((N : ℝ) / q)) ^
        (1 / ((N : ℝ) - 1)) ≤ γ := le_max_right _ _
    have hf_rpow_nn : 0 ≤ (θ ^ (-kmGamma1 hN p lam) * Fint) ^ (1 / ((N : ℝ) - 1)) :=
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hθ.le _) hFint_nn) _
    have hd_le_gamma := hd_le_final.trans (mul_le_mul_of_nonneg_right hc_le_gamma hf_rpow_nn)
    have hr_nn : 0 ≤ (1 / 2 : ℝ) * dl + γ * rj := by positivity
    linarith

end Lemma32

end Papers.arxiv_2505_03381

end
