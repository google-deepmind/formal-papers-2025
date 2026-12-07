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

public import Papers.arxiv_2505_03381.KilpelainenMaly

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytical Bounds for Lemma 3.2 (`\label{eq3.19}`--`\label{eq3.23}`)

This module establishes the analytical intermediate estimates used in the proof of the
Kilpeläinen--Malý iteration step lemma (`\label{lem3.2}` of `arXiv:2505.03381`):

1. **Box inclusions (`box_succ_inclusions`)**:
   Nested inclusions `anisotropicBox (l + 1) ⊆ anisotropicBox l` together with `ζ_l = 1` on
   `B_{l+1}` and `B_{l+1} ⊆ openCube y r_l ⊆ openCube 0 1`.
2. **Low-excess and gradient-level estimates (`bound_eq3_19_and_eq3_220`)**:
   Establishes `\label{eq3.19}` and the `\label{eq3.20}`-weighted upper bound from `A_l ≤ κ`.
3. **Troisi--Sobolev estimate (`troisi_psi_bound`)**:
   Applies `Sobolev.MemAnisotropicW1p0.memLp_and_eLpNorm_le` to `ψ = W((v - k_j)_+ / d_j) ζ_j^α`
   for `\label{eq3.21}`--`\label{eq3.23}`, plus `kmAuxW_p_le_two_rpow` and `cutoff_grad_mul_dx_le`.

## Main declarations

* `kmEps`, `kmEps_pos`, `kmConst220`, `kmConst220_pos`, `kmConstTroisiPrefac`,
  `kmConstTroisiPrefac_pos`.
* `box_succ_inclusions`, `bound_eq3_19_and_eq3_220`, `troisi_psi_bound`,
  `kmAuxW_p_le_two_rpow`, `cutoff_grad_mul_dx_le`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.5 (`\label{eq3.19}`--`\label{eq3.23}`): `kmEps`, `bound_eq3_19_and_eq3_220`,
    `troisi_psi_bound`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Threshold `ε` and Intermediate Prefactors -/

section IntermediateConstants

private def kmConstL (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  (2 : ℝ) ^ pMax hN p * (kmStepRatio hN p lam) ^ (pMax hN p - (N : ℝ))

private lemma kmConstL_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 < kmConstL hN p lam :=
  mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_kmStepRatio hN hp hlam)) _)

/-- Small threshold parameter `ε > 0` in Section 3.5 (`\label{eq3.19}` and line 541) calibrated so
`kmConstL * ε ^ ((1 + λ)(p_N - 1)) = 1 / 4`. -/
def kmEps (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  (4 * kmConstL hN p lam) ^ (-1 / ((1 + lam) * (pMax hN p - 1)))

/-- Strict positivity `0 < kmEps hN p lam`. -/
theorem kmEps_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 < kmEps hN p lam :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) (kmConstL_pos hN hp hlam)) _

private lemma kmConstL_mul_kmEps_rpow (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) :
    kmConstL hN p lam * (kmEps hN p lam) ^ ((1 + lam) * (pMax hN p - 1)) = 1 / 4 := by
  have hcL : 0 < kmConstL hN p lam := kmConstL_pos hN hp hlam.le
  have hexp : 0 < (1 + lam) * (pMax hN p - 1) :=
    zero_lt_one.trans (one_lt_mul_pMax_sub_one hp.two_le_dim hp hlam)
  dsimp only [kmEps]
  rw [← Real.rpow_mul (mul_pos (by norm_num) hcL).le, div_mul_cancel₀ (-1 : ℝ) hexp.ne',
    Real.rpow_neg_one]
  field_simp [hcL.ne']

/-- Intermediate constant for the `L`-level integral bound from `A_l ≤ κ`. -/
def kmConst220 (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  kmConstL hN p lam * (3 : ℝ) ^ ((1 + lam) * (pMax hN p - 1))

/-- Positivity `0 < kmConst220`. -/
theorem kmConst220_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 ≤ lam) : 0 < kmConst220 hN p lam :=
  mul_pos (kmConstL_pos hN hp hlam) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Intermediate prefactor in the Troisi Sobolev estimate for `ψ`. -/
def kmConstTroisiPrefac (hN : 1 ≤ N) (p : Fin N → ℝ) (lam : ℝ) : ℝ :=
  let q := kmExponentQ hN p lam
  let ε := kmEps hN p lam
  ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) *
    (troisiConst N p q) ^ q * (2 : ℝ) ^ ((N : ℝ) + pMax hN p * q / (N : ℝ))

/-- Positivity `0 < kmConstTroisiPrefac`. -/
theorem kmConstTroisiPrefac_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) : 0 < kmConstTroisiPrefac hN p lam := by
  have hε : 0 < kmEps hN p lam := kmEps_pos hN hp hlam.le
  have ht : 0 < troisiConst N p (kmExponentQ hN p lam) := troisiConst_pos hp.two_le_dim hp.one_lt _
  dsimp only [kmConstTroisiPrefac]
  positivity

end IntermediateConstants

/-! ### Analytic Helpers and Box Inclusions -/

section Bounds

private def posPowFun (α t : ℝ) : ℝ := if 0 < t then t ^ α else 0

private lemma posPowFun_of_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : posPowFun α t = t ^ α := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [posPowFun, Real.zero_rpow hα.ne']
  · simp [posPowFun, hpos]

private lemma hasDerivAt_posPowFun {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (posPowFun α) (if 0 < t then α * t ^ (α - 1) else 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hzero : (if 0 < t then α * t ^ (α - 1) else 0) = 0 := by simp [not_lt.2 ht.le]
    rw [hzero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs; simp [posPowFun, not_lt.2 (Set.mem_Iio.1 hs).le]
  · have hzero : (if 0 < (0 : ℝ) then α * (0 : ℝ) ^ (α - 1) else 0) = 0 := by simp
    rw [hzero, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous fun s : ℝ ↦ |s| ^ (α - 1) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hα.le)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have ht0 := hcont.tendsto 0
      rw [abs_zero, Real.zero_rpow (sub_pos.2 hα).ne'] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, show posPowFun α 0 = 0 by simp [posPowFun], sub_zero, sub_zero]
      dsimp only [posPowFun]; split_ifs with hs
      · exact div_nonneg (Real.rpow_nonneg hs.le _) hs.le
      · simp
    · filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, show posPowFun α 0 = 0 by simp [posPowFun], sub_zero, sub_zero]
      dsimp only [posPowFun]; split_ifs with hs
      · rw [abs_of_pos hs, Real.rpow_sub hs, Real.rpow_one]
      · rw [zero_div]; exact Real.rpow_nonneg (abs_nonneg s) _
  · have hpos : (if 0 < t then α * t ^ (α - 1) else 0) = α * t ^ (α - 1) := by simp [ht]
    rw [hpos]
    refine (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; simp [posPowFun, Set.mem_Ioi.1 hs]

private lemma contDiff_posPowFun {α : ℝ} (hα : 1 < α) : ContDiff ℝ 1 (posPowFun α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPowFun hα t).differentiableAt, ?_⟩
  rw [show deriv (posPowFun α) = fun t ↦ if 0 < t then α * t ^ (α - 1) else 0 from
    funext fun t ↦ (hasDerivAt_posPowFun hα t).deriv]
  have heq : (fun t : ℝ ↦ if 0 < t then α * t ^ (α - 1) else 0) =
      fun t : ℝ ↦ α * (max t 0) ^ (α - 1) := by
    ext t; split_ifs with ht
    · rw [max_eq_left ht.le]
    · rw [max_eq_right (le_of_not_gt ht), Real.zero_rpow (sub_pos.2 hα).ne', mul_zero]
  rw [heq]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hα.le))

private lemma gradient_posPowFun_comp {α : ℝ} (hα : 1 < α) {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζ_nn : ∀ x, 0 ≤ ζ x) (x : E) (i : Fin N) :
    ∇ (fun z ↦ posPowFun α (ζ z)) x i = α * ζ x ^ (α - 1) * ∇ ζ x i := by
  have hd1 : HasFDerivAt ζ (fderiv ℝ ζ x) x := (hζ.differentiable one_ne_zero x).hasFDerivAt
  have hd2 := hasDerivAt_posPowFun hα (ζ x)
  have hcomp := hd2.comp_hasFDerivAt x hd1
  have hcomp_eq : posPowFun α ∘ ζ = fun z ↦ posPowFun α (ζ z) := rfl
  have hderiv_val : (if 0 < ζ x then α * ζ x ^ (α - 1) else 0) = α * ζ x ^ (α - 1) := by
    rcases eq_or_lt_of_le (hζ_nn x) with h0 | hpos
    · rw [← h0]; simp [Real.zero_rpow (sub_pos.2 hα).ne']
    · simp [hpos]
  have hcoord : ∀ f : E → ℝ, ∇ f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := fun f ↦ by
    rw [← inner_gradient_left (f := f) (x := x), EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, EuclideanSpace.single]
  rw [hcoord, hcoord ζ, ← hcomp_eq, hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, hderiv_val]

/-- Power-of-sum inequality `(a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r)` for `0 ≤ a, b, r`. -/
theorem add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax_nn : 0 ≤ max a b := ha.trans (le_max_left a b)
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) hm hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two hmax_nn
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rcases max_choice a b with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)

/-- Nested inclusions and cutoff `= 1` property for successive Kilpeläinen--Malý boxes. -/
theorem box_succ_inclusions (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (l : ℕ) {prev d : ℝ}
    (hprev : 0 < prev) (hd_half : prev / 2 ≤ d) (hd_r : kmRadius (l + 1) ≤ d) :
    (anisotropicBox hN p d y (kmRadius (l + 1)) : Set E) ⊆
        (anisotropicBox hN p prev y (kmRadius l) : Set E) ∧
      (∀ x ∈ (anisotropicBox hN p d y (kmRadius (l + 1)) : Set E),
        anisotropicBoxCutoffFun hN p prev y (kmRadius l) x = 1) ∧
      (anisotropicBox hN p d y (kmRadius (l + 1)) : Set E) ⊆
        (openCube y.ofLp (kmRadius l) : Set E) ∧
      (openCube y.ofLp (kmRadius l) : Set E) ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) := by
  have hpi_pos : ∀ i, 0 < p i := hp.pos
  have hhalf : ∀ i : Fin N,
      anisotropicBoxHalfSide hN p d (kmRadius (l + 1)) i ≤
        anisotropicBoxHalfSide hN p prev (kmRadius l) i / 2 := fun i ↦ by
    have hr_pos := kmRadius_pos l
    have hd_pow : (prev / 2) ^ ((pMax hN p - p i) / p i) ≤ d ^ ((pMax hN p - p i) / p i) :=
      Real.rpow_le_rpow (half_pos hprev).le hd_half
        (div_nonneg (sub_nonneg.2 (le_pMax hN hp.monotone i)) (hpi_pos i).le)
    rw [anisotropicBoxHalfSide_def, anisotropicBoxHalfSide_def, kmRadius_succ]
    calc (kmRadius l / 2) ^ (pMax hN p / p i) / d ^ ((pMax hN p - p i) / p i)
        ≤ (kmRadius l / 2) ^ (pMax hN p / p i) / (prev / 2) ^ ((pMax hN p - p i) / p i) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (half_pos hr_pos).le _)
            (Real.rpow_pos_of_pos (half_pos hprev) _) hd_pow
      _ = ((1 / 2 : ℝ) ^ (pMax hN p / p i) / (1 / 2 : ℝ) ^ ((pMax hN p - p i) / p i)) *
            (kmRadius l ^ (pMax hN p / p i) / prev ^ ((pMax hN p - p i) / p i)) := by
          rw [show kmRadius l / 2 = (1 / 2 : ℝ) * kmRadius l by ring,
            show prev / 2 = (1 / 2 : ℝ) * prev by ring,
            Real.mul_rpow (by norm_num) hr_pos.le, Real.mul_rpow (by norm_num) hprev.le]; ring
      _ = kmRadius l ^ (pMax hN p / p i) / prev ^ ((pMax hN p - p i) / p i) / 2 := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2),
            show pMax hN p / p i - (pMax hN p - p i) / p i = 1 by
              field_simp [(hpi_pos i).ne']; ring,
            Real.rpow_one]; ring
  have hprev_side_pos := anisotropicBoxHalfSide_pos hN p hprev (kmRadius_pos l)
  have hsub1 : (anisotropicBox hN p d y (kmRadius (l + 1)) : Set E) ⊆
      (anisotropicBox hN p prev y (kmRadius l) : Set E) := fun x hx ↦ by
    rw [SetLike.mem_coe, anisotropicBox_eq_openBox_halfSide, mem_openBox_iff] at hx ⊢
    exact fun i ↦ (hx i).trans_le ((hhalf i).trans (by linarith [hprev_side_pos i]))
  have hcut1 : ∀ x ∈ (anisotropicBox hN p d y (kmRadius (l + 1)) : Set E),
      anisotropicBoxCutoffFun hN p prev y (kmRadius l) x = 1 := fun x hx ↦ by
    rw [SetLike.mem_coe, anisotropicBox_eq_openBox_halfSide, mem_openBox_iff] at hx
    exact boxCutoffFun_eq_one_of_forall_abs_le y hprev_side_pos fun i ↦ (hx i).le.trans (hhalf i)
  have hcube_sub : (anisotropicBox hN p d y (kmRadius (l + 1)) : Set E) ⊆
      (openCube y.ofLp (kmRadius l) : Set E) := by
    refine (SetLike.coe_subset_coe.2
      (anisotropicBox_subset_openCube hN hp y (kmRadius_pos (l + 1)) hd_r)).trans ?_
    rw [openCube_def, openCube_def]
    refine preimage_mono (Metric.ball_subset_ball ?_)
    rw [kmRadius_succ]; linarith [kmRadius_pos l]
  have hQ_B1 : (openCube y.ofLp (kmRadius l) : Set E) ⊆
      (openCube (0 : Fin N → ℝ) 1 : Set E) := fun x hx ↦ by
    have hx' := (mem_openCube_iff_forall (kmRadius_pos l)).1 hx
    have hy' := (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).1 hy
    refine (mem_openCube_iff_forall one_pos).2 fun i ↦ ?_
    have h1 := abs_sub_lt_iff.1 (hx' i)
    have h2 := abs_lt.1 (by simpa using hy' i)
    have hr_le := kmRadius_le_half l
    simpa using abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨hsub1, hcut1, hcube_sub, hQ_B1⟩

/-- Low-excess integral bound `\label{eq3.19}` and `W`-weighted level bound from `A_l ≤ κ`. -/
theorem bound_eq3_19_and_eq3_220 (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam κ θ : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) (hθ : 0 < θ)
    {v : E → ℝ} (hv_meas : Measurable v)
    (hv_bdd : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      |v x| ≤ C)
    {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (l : ℕ)
    (hprev_le : kmLevelIntegral hN p lam θ v y l (kmLevel hN p lam κ θ v y l)
      (kmLevel hN p lam κ θ v y (l + 1)) ≤ κ) :
    let kj := kmLevel hN p lam κ θ v y (l + 1)
    let dj := kmDelta hN p lam κ θ v y (l + 1)
    let rj := kmRadius (l + 1)
    let Bj := (anisotropicBox hN p dj y rj : Set E)
    let ζj := anisotropicBoxCutoffFun hN p dj y rj
    let m := kmCutoffPowerM hN p lam
    let ε := kmEps hN p lam
    let Lset := {x ∈ Bj | kj < v x ∧ (v x - kj) / dj ≤ ε}
    (θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
      ∫ x in Lset, ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) ≤
        (1 / 4 : ℝ) * κ) ∧
    (θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
      ∫ x in Bj ∩ {x | kj < v x},
        (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ≤
        kmConst220 hN p lam * κ) := by
  dsimp only
  set _kl := kmLevel hN p lam κ θ v y l
  set kj := kmLevel hN p lam κ θ v y (l + 1)
  set _dl := kmDelta hN p lam κ θ v y l
  set dj := kmDelta hN p lam κ θ v y (l + 1)
  set rl := kmRadius l
  set rj := kmRadius (l + 1)
  set Bl := (anisotropicBox hN p _dl y rl : Set E)
  set Bj := (anisotropicBox hN p dj y rj : Set E)
  set ζl := anisotropicBoxCutoffFun hN p _dl y rl
  set ζj := anisotropicBoxCutoffFun hN p dj y rj
  set m := kmCutoffPowerM hN p lam
  set ε := kmEps hN p lam
  have hdl : 0 < _dl := kmDelta_pos hN hp hlam.le κ θ v y l
  have hdj : 0 < dj := kmDelta_pos hN hp hlam.le κ θ v y (l + 1)
  have hrl : 0 < rl := kmRadius_pos l
  have hrj : 0 < rj := kmRadius_pos (l + 1)
  have hkj_eq : kj = _kl + _dl := kmLevel_succ hN p lam κ θ v y l
  have hdj_half : _dl / 2 ≤ dj := by
    linarith [half_mul_kmDelta_le hN hp hlam.le κ θ v y l]
  have hdj_c0 : dj ≤ kmStepRatio hN p lam * _dl := kmDelta_succ_le hN hp hlam.le κ θ v y l
  have hdj_r : rj ≤ dj := kmRadius_le_kmDelta hN hp hlam.le κ θ v y (l + 1)
  obtain ⟨hBj_Bl, hζl_one, hBj_Ql, hQl_B1⟩ := box_succ_inclusions hN hp hy l hdl hdj_half hdj_r
  have hBl_B1 : Bl ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) := by
    refine (SetLike.coe_subset_coe.2 (anisotropicBox_subset_openCube hN hp y hrl
      (kmRadius_le_kmDelta hN hp hlam.le κ θ v y l))).trans hQl_B1
  have hpN_ge_N : 0 ≤ pMax hN p - (N : ℝ) := sub_nonneg.2 (natCast_le_pMax hN hp)
  have hexp_pos : 0 < (1 + lam) * (pMax hN p - 1) :=
    zero_lt_one.trans (one_lt_mul_pMax_sub_one hp.two_le_dim hp hlam)
  have hm_sub : 0 < m - pMax hN p := sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
  have hprefac : dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p ≤
      kmConstL hN p lam * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p) := by
    have hd_le : dj ^ (pMax hN p - (N : ℝ)) ≤
        (kmStepRatio hN p lam) ^ (pMax hN p - (N : ℝ)) * _dl ^ (pMax hN p - (N : ℝ)) := by
      rw [← Real.mul_rpow (zero_lt_one.trans (one_lt_kmStepRatio hN hp hlam.le)).le hdl.le]
      exact Real.rpow_le_rpow hdj.le hdj_c0 hpN_ge_N
    have hr_eq : rj ^ pMax hN p = rl ^ pMax hN p / (2 : ℝ) ^ pMax hN p := by
      dsimp only [rj, rl]; rw [kmRadius_succ, Real.div_rpow hrl.le zero_le_two]
    rw [hr_eq, div_div_eq_mul_div]
    calc dj ^ (pMax hN p - (N : ℝ)) * (2 : ℝ) ^ pMax hN p / rl ^ pMax hN p
        ≤ ((kmStepRatio hN p lam) ^ (pMax hN p - (N : ℝ)) * _dl ^ (pMax hN p - (N : ℝ))) *
            (2 : ℝ) ^ pMax hN p / rl ^ pMax hN p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le
            (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg hrl.le _)
      _ = kmConstL hN p lam * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p) := by
          dsimp only [kmConstL]; ring
  obtain ⟨Cv, hCv_ae⟩ := hv_bdd
  let M_Bl : ℝ := ((|Cv| + |_kl|) / _dl) ^ ((1 + lam) * (pMax hN p - 1))
  have hBl_fin : volume Bl < ⊤ := (isBounded_anisotropicBox hN p _dl y rl).measure_lt_top
  have hAl_int : IntegrableOn (fun x ↦
      max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) * ζl x ^ (m - pMax hN p))
      Bl volume := by
    have hmeas1 : Measurable fun x ↦ max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) :=
      (((hv_meas.sub measurable_const).div_const _dl).max measurable_const).pow_const _
    have hmeas2 : Measurable fun x ↦ ζl x ^ (m - pMax hN p) :=
      (contDiff_anisotropicBoxCutoffFun hN p _dl y rl).continuous.measurable.pow_const _
    refine (integrableOn_const (C := M_Bl) hBl_fin.ne).mono'
      (hmeas1.mul hmeas2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBl_B1 hCv_ae,
      ae_restrict_mem (anisotropicBox hN p _dl y rl).isOpen.measurableSet] with x hxCv _
    have hnn1 : 0 ≤ max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) :=
      Real.rpow_nonneg (le_max_right _ _) _
    have hnn2 : 0 ≤ ζl x ^ (m - pMax hN p) :=
      Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p _dl y rl x) _
    have hζ_le : ζl x ^ (m - pMax hN p) ≤ 1 :=
      Real.rpow_le_one (anisotropicBoxCutoffFun_nonneg hN p _dl y rl x)
        (anisotropicBoxCutoffFun_le_one hN p _dl y rl x) hm_sub.le
    have hv_le : max ((v x - _kl) / _dl) 0 ≤ (|Cv| + |_kl|) / _dl := by
      refine max_le (div_le_div_of_nonneg_right ?_ hdl.le) (by positivity)
      have hvx := (abs_le.1 hxCv).2
      linarith [le_abs_self Cv, neg_abs_le _kl]
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact (mul_le_of_le_one_right hnn1 hζ_le).trans
      (Real.rpow_le_rpow (le_max_right _ _) hv_le hexp_pos.le)
  have hAl_eq : θ ^ (-kmGamma1 hN p lam) * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p) *
      ∫ x in Bl, max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
        ζl x ^ (m - pMax hN p) = kmLevelIntegral hN p lam θ v y l _kl kj := by
    rw [kmLevelIntegral_def, show kj - _kl = _dl by linarith [hkj_eq]]
  set Lset := {x ∈ Bj | kj < v x ∧ (v x - kj) / dj ≤ ε}
  set S_j := Bj ∩ {x | kj < v x}
  have hBj_meas : MeasurableSet Bj := (anisotropicBox hN p dj y rj).isOpen.measurableSet
  have hSj_meas : MeasurableSet S_j := hBj_meas.inter (hv_meas measurableSet_Ioi)
  have hL_meas : MeasurableSet Lset :=
    hBj_meas.inter ((hv_meas measurableSet_Ioi).inter
      (((hv_meas.sub measurable_const).div_const dj) measurableSet_Iic))
  have hL_sub_Bl : Lset ⊆ Bl := fun x hx ↦ hBj_Bl hx.1
  have hSj_sub_Bl : S_j ⊆ Bl := fun x hx ↦ hBj_Bl hx.1
  refine ⟨?_, ?_⟩
  · have hL_int : IntegrableOn (fun x ↦
        ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p)) Lset
        volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦
          ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p))
          (volume.restrict Lset) :=
        ((((hv_meas.sub measurable_const).div_const dj).pow_const _).mul
          ((contDiff_anisotropicBoxCutoffFun hN p dj y rj).continuous.measurable.pow_const
            _)).aestronglyMeasurable
      refine (integrableOn_const (C := ε ^ ((1 + lam) * (pMax hN p - 1)))
        ((measure_mono hL_sub_Bl).trans_lt hBl_fin).ne).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hL_meas] with x hxL
      have hpos : 0 < (v x - kj) / dj := div_pos (sub_pos.2 hxL.2.1) hdj
      have hζ_nn := Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p dj y rj x)
        (m - pMax hN p)
      have hζ_le := Real.rpow_le_one (anisotropicBoxCutoffFun_nonneg hN p dj y rj x)
        (anisotropicBoxCutoffFun_le_one hN p dj y rj x) hm_sub.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) hζ_nn)]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) hζ_le).trans
        (Real.rpow_le_rpow hpos.le hxL.2.2 hexp_pos.le)
    have hint_L : ∫ x in Lset,
        ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) ≤
        ε ^ ((1 + lam) * (pMax hN p - 1)) *
          ∫ x in Bl, max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
            ζl x ^ (m - pMax hN p) := by
      have h1 : ∫ x in Lset,
          ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) ≤
          ∫ x in Lset, ε ^ ((1 + lam) * (pMax hN p - 1)) *
            (max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
              ζl x ^ (m - pMax hN p)) := by
        refine setIntegral_mono_on hL_int ((hAl_int.mono_set hL_sub_Bl).const_mul _) hL_meas
          fun x hxL ↦ ?_
        have hpos : 0 < (v x - kj) / dj := div_pos (sub_pos.2 hxL.2.1) hdj
        have h1_le : 1 ≤ max ((v x - _kl) / _dl) 0 :=
          le_trans (by rw [one_le_div hdl]; linarith [hxL.2.1, hkj_eq]) (le_max_left _ _)
        have hrhs_ge1 : 1 ≤ max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
            ζl x ^ (m - pMax hN p) := by
          rw [show ζl x = anisotropicBoxCutoffFun hN p _dl y rl x from rfl, hζl_one x hxL.1,
            Real.one_rpow, mul_one]
          exact Real.one_le_rpow h1_le hexp_pos.le
        have hζ_le := Real.rpow_le_one (anisotropicBoxCutoffFun_nonneg hN p dj y rj x)
          (anisotropicBoxCutoffFun_le_one hN p dj y rj x) hm_sub.le
        calc ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p)
            ≤ ε ^ ((1 + lam) * (pMax hN p - 1)) * 1 :=
              mul_le_mul (Real.rpow_le_rpow hpos.le hxL.2.2 hexp_pos.le) hζ_le
                (Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p dj y rj x) _)
                (Real.rpow_nonneg (kmEps_pos hN hp hlam.le).le _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hrhs_ge1
                (Real.rpow_nonneg (kmEps_pos hN hp hlam.le).le _)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (kmEps_pos hN hp hlam.le).le _))
      exact setIntegral_mono_set hAl_int
        (Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
          (Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p _dl y rl x) _))
        (Eventually.of_forall hL_sub_Bl)
    have hint_nn : 0 ≤ ∫ x in Lset,
        ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) :=
      setIntegral_nonneg hL_meas fun x hxL ↦
        mul_nonneg (Real.rpow_nonneg (div_pos (sub_pos.2 hxL.2.1) hdj).le _)
          (Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p dj y rj x) _)
    have hpre_nn : 0 ≤ θ ^ (-kmGamma1 hN p lam) *
        (kmConstL hN p lam * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p)) :=
      mul_nonneg (Real.rpow_nonneg hθ.le _) (mul_nonneg (kmConstL_pos hN hp hlam.le).le
        (div_nonneg (Real.rpow_nonneg hdl.le _) (Real.rpow_nonneg hrl.le _)))
    calc θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          ∫ x in Lset, ((v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p)
        ≤ θ ^ (-kmGamma1 hN p lam) *
            (kmConstL hN p lam * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p)) *
            (ε ^ ((1 + lam) * (pMax hN p - 1)) *
              ∫ x in Bl, max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                ζl x ^ (m - pMax hN p)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hprefac (Real.rpow_nonneg hθ.le _))
            hint_L hint_nn hpre_nn
      _ = (kmConstL hN p lam * ε ^ ((1 + lam) * (pMax hN p - 1))) *
            (θ ^ (-kmGamma1 hN p lam) * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p) *
              ∫ x in Bl, max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                ζl x ^ (m - pMax hN p)) := by ring
      _ = (1 / 4 : ℝ) * kmLevelIntegral hN p lam θ v y l _kl kj := by
          rw [kmConstL_mul_kmEps_rpow hN hp hlam, hAl_eq]
      _ ≤ (1 / 4 : ℝ) * κ := mul_le_mul_of_nonneg_left hprev_le (by norm_num)
  · have hSj_int : IntegrableOn (fun x ↦
        (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) S_j volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦
          (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x) (volume.restrict S_j) :=
        (((measurable_const.add ((hv_meas.sub measurable_const).div_const dj)).pow_const _).mul
          (contDiff_anisotropicBoxCutoffFun hN p dj
            y rj).continuous.measurable).aestronglyMeasurable
      refine ((hAl_int.mono_set hSj_sub_Bl).const_mul
        ((3 : ℝ) ^ ((1 + lam) * (pMax hN p - 1)))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hSj_meas] with x hxS
      have hpos_j : 0 < v x - kj := sub_pos.2 hxS.2
      have h1_dl : 1 < (v x - _kl) / _dl := by rw [one_lt_div hdl]; linarith [hpos_j, hkj_eq]
      have hstep_le : (v x - kj) / dj ≤ 2 * ((v x - _kl) / _dl) := by
        calc (v x - kj) / dj ≤ (v x - _kl) / (_dl / 2) :=
              div_le_div₀ (by linarith) (by linarith) (half_pos hdl) hdj_half
          _ = 2 * ((v x - _kl) / _dl) := by ring
      have h3_le : 1 + (v x - kj) / dj ≤ 3 * max ((v x - _kl) / _dl) 0 := by
        calc 1 + (v x - kj) / dj ≤ 3 * ((v x - _kl) / _dl) := by linarith
          _ ≤ 3 * max ((v x - _kl) / _dl) 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      have hnn1 : 0 ≤ (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) :=
        Real.rpow_nonneg (by linarith [div_pos hpos_j hdj]) _
      have hζj_nn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
      have hζj_le := anisotropicBoxCutoffFun_le_one hN p dj y rj x
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hζj_nn),
        show ζl x = anisotropicBoxCutoffFun hN p _dl y rl x from rfl, hζl_one x hxS.1,
        Real.one_rpow, mul_one]
      calc (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x
          ≤ (3 * max ((v x - _kl) / _dl) 0) ^ ((1 + lam) * (pMax hN p - 1)) * 1 :=
            mul_le_mul (Real.rpow_le_rpow (by linarith [div_pos hpos_j hdj]) h3_le hexp_pos.le)
              hζj_le hζj_nn (Real.rpow_nonneg (by positivity) _)
        _ = (3 : ℝ) ^ ((1 + lam) * (pMax hN p - 1)) *
              max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
            rw [mul_one, Real.mul_rpow (by norm_num) (le_max_right _ _)]
    have hint_220 : ∫ x in S_j, (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ≤
        (3 : ℝ) ^ ((1 + lam) * (pMax hN p - 1)) *
          ∫ x in Bl, max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
            ζl x ^ (m - pMax hN p) := by
      have h1 : ∫ x in S_j, (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ≤
          ∫ x in S_j, (3 : ℝ) ^ ((1 + lam) * (pMax hN p - 1)) *
            (max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
              ζl x ^ (m - pMax hN p)) := by
        refine setIntegral_mono_on hSj_int ((hAl_int.mono_set hSj_sub_Bl).const_mul _) hSj_meas
          fun x hxS ↦ ?_
        have hpos_j : 0 < v x - kj := sub_pos.2 hxS.2
        have h1_dl : 1 < (v x - _kl) / _dl := by rw [one_lt_div hdl]; linarith [hpos_j, hkj_eq]
        have hstep_le : (v x - kj) / dj ≤ 2 * ((v x - _kl) / _dl) := by
          calc (v x - kj) / dj ≤ (v x - _kl) / (_dl / 2) :=
                div_le_div₀ (by linarith) (by linarith) (half_pos hdl) hdj_half
            _ = 2 * ((v x - _kl) / _dl) := by ring
        have h3_le : 1 + (v x - kj) / dj ≤ 3 * max ((v x - _kl) / _dl) 0 := by
          calc 1 + (v x - kj) / dj ≤ 3 * ((v x - _kl) / _dl) := by linarith
            _ ≤ 3 * max ((v x - _kl) / _dl) 0 :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
        rw [show ζl x = anisotropicBoxCutoffFun hN p _dl y rl x from rfl, hζl_one x hxS.1,
          Real.one_rpow, mul_one, ← Real.mul_rpow (by norm_num) (le_max_right _ _)]
        exact (mul_le_of_le_one_right
          (Real.rpow_nonneg (by linarith [div_pos hpos_j hdj]) _)
          (anisotropicBoxCutoffFun_le_one hN p dj y rj x)).trans
            (Real.rpow_le_rpow (by linarith [div_pos hpos_j hdj]) h3_le hexp_pos.le)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _))
      exact setIntegral_mono_set hAl_int
        (Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
          (Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p _dl y rl x) _))
        (Eventually.of_forall hSj_sub_Bl)
    have hSj_nn : 0 ≤ ∫ x in S_j, (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x :=
      setIntegral_nonneg hSj_meas fun x hxS ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [div_pos (sub_pos.2 hxS.2) hdj]) _)
          (anisotropicBoxCutoffFun_nonneg hN p dj y rj x)
    have hpre_nn : 0 ≤ θ ^ (-kmGamma1 hN p lam) *
        (kmConstL hN p lam * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p)) :=
      mul_nonneg (Real.rpow_nonneg hθ.le _) (mul_nonneg (kmConstL_pos hN hp hlam.le).le
        (div_nonneg (Real.rpow_nonneg hdl.le _) (Real.rpow_nonneg hrl.le _)))
    calc θ ^ (-kmGamma1 hN p lam) * (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          ∫ x in S_j, (1 + (v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x
        ≤ θ ^ (-kmGamma1 hN p lam) *
            (kmConstL hN p lam * (_dl ^ (pMax hN p - (N : ℝ)) / rl ^ pMax hN p)) *
            ((3 : ℝ) ^ ((1 + lam) * (pMax hN p - 1)) *
              ∫ x in Bl, max ((v x - _kl) / _dl) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                ζl x ^ (m - pMax hN p)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprefac (Real.rpow_nonneg hθ.le _))
            hint_220 hSj_nn hpre_nn
      _ = kmConst220 hN p lam * kmLevelIntegral hN p lam θ v y l _kl kj := by
          rw [← hAl_eq]; dsimp only [kmConst220]; ring
      _ ≤ kmConst220 hN p lam * κ :=
          mul_le_mul_of_nonneg_left hprev_le (kmConst220_pos hN hp hlam.le).le

/-- Integrability of the gradient energy integrand on `Bj ∩ {kj < v}`. -/
theorem integrableOn_kmEnergyTerm (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam)
    {v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hv_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p v)
    {y : E} {kj dj rj : ℝ} (hdj : 0 < dj)
    (hBj_sub : anisotropicBox hN p dj y rj ≤ openCube (0 : Fin N → ℝ) 1) (i : Fin N) :
    let Bj := (anisotropicBox hN p dj y rj : Set E)
    let ζj := anisotropicBoxCutoffFun hN p dj y rj
    IntegrableOn (fun x ↦
      |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
        ζj x ^ (pMax hN p + 1) / dj ^ p i) (Bj ∩ {x | kj < W1p.value v x}) volume := by
  dsimp only
  set Bj := (anisotropicBox hN p dj y rj : Set E)
  set ζj := anisotropicBoxCutoffFun hN p dj y rj
  set S_j := Bj ∩ {x | kj < W1p.value v x}
  have hpi := hp.pos i
  have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hSj_meas : MeasurableSet S_j :=
    (anisotropicBox hN p dj y rj).isOpen.measurableSet.inter (hmeas_v measurableSet_Ioi)
  have hv_pd_int : IntegrableOn (fun x ↦ |partialDeriv i v x| ^ p i) S_j volume := by
    have h := (integrable_norm_rpow_iff (hv_w1p.memLp_partialDeriv i).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hpi).ne' ENNReal.ofReal_ne_top).2 (hv_w1p.memLp_partialDeriv i)
    have hB1 : IntegrableOn (fun x ↦ |partialDeriv i v x| ^ p i)
        (openCube (0 : Fin N → ℝ) 1 : Set E) volume := by
      simpa only [IntegrableOn, ENNReal.toReal_ofReal hpi.le, Real.norm_eq_abs] using h
    exact hB1.mono_set (inter_subset_left.trans (SetLike.coe_subset_coe.2 hBj_sub))
  have hmeas_pd : Measurable (partialDeriv i v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  refine (hv_pd_int.div_const (dj ^ p i)).mono'
    (((((hmeas_pd.norm.pow_const _).div ((measurable_const.add
      ((hmeas_v.sub measurable_const).div_const dj)).pow_const _)).mul
        ((contDiff_anisotropicBoxCutoffFun hN p dj y rj).continuous.measurable.pow_const
          _)).div_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hSj_meas] with x hxS
  have hD1 : 1 ≤ 1 + (W1p.value v x - kj) / dj :=
    le_add_of_nonneg_right (div_nonneg (sub_pos.2 hxS.2).le hdj.le)
  have hD_ge1 : 1 ≤ (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) :=
    Real.one_le_rpow hD1 (by linarith)
  have hD_pos : 0 < (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) := by positivity
  have hζ_nn := Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p dj y rj x) (pMax hN p + 1)
  have hζ_le : ζj x ^ (pMax hN p + 1) ≤ 1 :=
    Real.rpow_le_one (anisotropicBoxCutoffFun_nonneg hN p dj y rj x)
      (anisotropicBoxCutoffFun_le_one hN p dj y rj x) (by linarith [one_lt_pMax hN hp])
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (div_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) hD_pos.le) hζ_nn) (Real.rpow_nonneg hdj.le _))]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hdj.le _)
  calc |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
        ζj x ^ (pMax hN p + 1)
      ≤ |partialDeriv i v x| ^ p i * 1 :=
        mul_le_mul (div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hD_ge1) hζ_le hζ_nn
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = |partialDeriv i v x| ^ p i := by ring

/-- Integrability of the cutoff-gradient auxiliary term on `Bj ∩ {kj < v}`. -/
theorem integrableOn_kmDerivTerm (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam_lt : lam < pMin hN p - 1)
    {v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    {Cv : ℝ} (hCv : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      |W1p.value v x| ≤ Cv)
    {y : E} {kj dj rj : ℝ} (hdj : 0 < dj) (hrj : 0 < rj)
    (hBj_sub : anisotropicBox hN p dj y rj ≤ openCube (0 : Fin N → ℝ) 1) (i : Fin N) :
    let Bj := (anisotropicBox hN p dj y rj : Set E)
    let ζj := anisotropicBoxCutoffFun hN p dj y rj
    IntegrableOn (fun x ↦
      (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
        (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x))
      (Bj ∩ {x | kj < W1p.value v x}) volume := by
  dsimp only
  set Bj := (anisotropicBox hN p dj y rj : Set E)
  set ζj := anisotropicBoxCutoffFun hN p dj y rj
  set S_j := Bj ∩ {x | kj < W1p.value v x}
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hpi := hp.pos i
  have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hSj_meas : MeasurableSet S_j :=
    (anisotropicBox hN p dj y rj).isOpen.measurableSet.inter (hmeas_v measurableSet_Ioi)
  have hgrad_cont : Continuous fun x ↦ ∇ ζj x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).continuous.comp
      (ContDiff.continuous_gradient (contDiff_anisotropicBoxCutoffFun hN p dj y rj) one_ne_zero)
  have hmeas_W : Measurable fun x ↦ kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj) := by
    simp only [kmAuxW_def]
    exact measurable_const.mul (((measurable_const.add
      (((hmeas_v.sub measurable_const).div_const dj).max measurable_const)).pow_const _).sub
        measurable_const)
  let C2 : ℝ := (kmAuxW (pMin hN p) lam ((|Cv| + |kj|) / dj)) ^ p i *
    (((pMax hN p + 1) / pMin hN p) ^ p i * (4 / anisotropicBoxHalfSide hN p dj rj i) ^ p i)
  have hSj_lt_top : volume S_j < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (isBounded_anisotropicBox hN p dj y rj).measure_lt_top
  refine (integrableOn_const (C := C2) hSj_lt_top.ne).mono'
    (((hmeas_W.pow_const _).mul ((measurable_const.mul (hgrad_cont.abs.measurable.pow_const _)).mul
      (contDiff_anisotropicBoxCutoffFun hN p dj y rj).continuous.measurable)).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left.trans (SetLike.coe_subset_coe.2 hBj_sub)) hCv,
    ae_restrict_mem hSj_meas] with x hxCv hxS
  have hσ_pos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxS.2) hdj
  have hW_nn := kmAuxW_nonneg hp1_pos hlam_lt ((W1p.value v x - kj) / dj)
  have hW_le : kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj) ≤
      kmAuxW (pMin hN p) lam ((|Cv| + |kj|) / dj) := by
    rw [kmAuxW_def, kmAuxW_def, max_eq_left hσ_pos.le, max_eq_left (by positivity)]
    have hle : (W1p.value v x - kj) / dj ≤ (|Cv| + |kj|) / dj :=
      div_le_div_of_nonneg_right
        (by linarith [(abs_le.1 hxCv).2, le_abs_self Cv, neg_abs_le kj]) hdj.le
    have hsub_nn : 0 ≤ (pMin hN p - 1 - lam) / pMin hN p :=
      div_nonneg (sub_nonneg.2 hlam_lt.le) hp1_pos.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.rpow_le_rpow (by linarith) (add_le_add_right hle 1) hsub_nn) 1)
      (div_nonneg hp1_pos.le (sub_nonneg.2 hlam_lt.le))
  have hζ_nn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
  have hζ_le := anisotropicBoxCutoffFun_le_one hN p dj y rj x
  have hg_le := abs_gradient_boxCutoffFun_apply_le y (anisotropicBoxHalfSide_pos hN p hdj hrj) x i
  have hc_rat_nn : 0 ≤ ((pMax hN p + 1) / pMin hN p) ^ p i :=
    Real.rpow_nonneg (div_nonneg (by linarith [one_lt_pMax hN hp]) hp1_pos.le) _
  have hfac1_nn : 0 ≤ ((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i :=
    mul_nonneg hc_rat_nn (Real.rpow_nonneg (abs_nonneg _) _)
  have hfac2_nn : 0 ≤ ((pMax hN p + 1) / pMin hN p) ^ p i *
      (4 / anisotropicBoxHalfSide hN p dj rj i) ^ p i :=
    mul_nonneg hc_rat_nn
      (Real.rpow_nonneg (div_nonneg (by norm_num) (anisotropicBoxHalfSide_pos hN p hdj hrj i).le) _)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hW_nn _) (mul_nonneg hfac1_nn hζ_nn))]
  calc (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
        (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)
      ≤ (kmAuxW (pMin hN p) lam ((|Cv| + |kj|) / dj)) ^ p i *
          (((pMax hN p + 1) / pMin hN p) ^ p i *
            (4 / anisotropicBoxHalfSide hN p dj rj i) ^ p i * 1) :=
        mul_le_mul (Real.rpow_le_rpow hW_nn hW_le hpi.le)
          (mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hg_le hpi.le) hc_rat_nn) hζ_le hζ_nn hfac2_nn)
          (mul_nonneg hfac1_nn hζ_nn)
          (Real.rpow_nonneg (kmAuxW_nonneg hp1_pos hlam_lt _) _)
    _ = C2 := by ring

private lemma troisi_psi_partialDeriv_int_le (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1)
    {v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hv_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p v)
    {Cv : ℝ} (hCv : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      |W1p.value v x| ≤ Cv)
    {y : E} {kj dj rj : ℝ} (hkj : 0 < kj) (hdj : 0 < dj) (hrj : 0 < rj)
    (hBj_sub : anisotropicBox hN p dj y rj ≤ openCube (0 : Fin N → ℝ) 1)
    {M_ψ : ℝ} (hM_ψ : 0 ≤ M_ψ)
    {ψ_cut : E → ℝ} (hψ_cd : ContDiff ℝ 1 ψ_cut)
    (hψ_eq : ∀ x, ψ_cut x = posPowFun ((kmCutoffPowerM hN p lam - pMax hN p) /
      kmExponentQ hN p lam) (anisotropicBoxCutoffFun hN p dj y rj x))
    (hψ_bd : ∀ x ∈ anisotropicBox hN p dj y rj, |ψ_cut x| ≤ M_ψ)
    (hgradψ_bd : ∀ x ∈ anisotropicBox hN p dj y rj, ‖∇ ψ_cut x‖ ≤ M_ψ)
    (hψ_cpt : HasCompactSupport ψ_cut)
    (hψ_ts : tsupport ψ_cut ⊆ (anisotropicBox hN p dj y rj : Set E)) (i : Fin N) :
    let Bj := anisotropicBox hN p dj y rj
    let ζj := anisotropicBoxCutoffFun hN p dj y rj
    let vj : W1p (volume : Measure E) Bj 1 := W1p.restrictL hBj_sub v
    let uσ : W1p (volume : Measure E) Bj 1 := dj⁻¹ • W1p.posPartAbove ENNReal.one_ne_top hkj.le vj
    let wW : W1p (volume : Measure E) Bj 1 := W1p.contDiffComp ENNReal.one_ne_top
      (contDiff_kmSmoothW (zero_lt_one.trans (one_lt_pMin hN hp)) hlam_lt)
      (deriv_kmSmoothW_nnnorm_le (zero_lt_one.trans (one_lt_pMin hN hp)) hlam hlam_lt)
      (kmSmoothW_zero (pMin hN p) lam) uσ
    let ψ : W1p (volume : Measure E) Bj 1 := contDiffOneSMul ψ_cut hψ_cd hM_ψ hψ_bd hgradψ_bd wW
    ∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i ≤
      (2 : ℝ) ^ pMax hN p * ∫ x in (Bj : Set E) ∩ {x | kj < W1p.value v x},
        |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
          ζj x ^ (pMax hN p + 1) / dj ^ p i +
          (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
            (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x) := by
  dsimp only
  let Bj := anisotropicBox hN p dj y rj
  let ζj := anisotropicBoxCutoffFun hN p dj y rj
  let q := kmExponentQ hN p lam
  let m := kmCutoffPowerM hN p lam
  let α_cut := (m - pMax hN p) / q
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hα_cut_eq : α_cut = (pMax hN p + 1) / pMin hN p :=
    kmCutoffPowerM_sub_pMax_div_q hN hp hlam hlam_lt
  have hα_cut_gt1 : 1 < α_cut := by
    rw [hα_cut_eq, one_lt_div hp1_pos]; linarith [pMin_le_pMax hN hp.monotone]
  have hα_cut_pos : 0 < α_cut := zero_lt_one.trans hα_cut_gt1
  let vj : W1p (volume : Measure E) Bj 1 := W1p.restrictL hBj_sub v
  have hvj_w1p : MemAnisotropicW1p Bj p vj := hv_w1p.restrictL hBj_sub
  let uσ : W1p (volume : Measure E) Bj 1 := dj⁻¹ • W1p.posPartAbove ENNReal.one_ne_top hkj.le vj
  have hW_cd := contDiff_kmSmoothW hp1_pos hlam_lt
  have hW_lip := deriv_kmSmoothW_nnnorm_le hp1_pos hlam hlam_lt
  have hW0 := kmSmoothW_zero (pMin hN p) lam
  let wW : W1p (volume : Measure E) Bj 1 :=
    W1p.contDiffComp ENNReal.one_ne_top hW_cd hW_lip hW0 uσ
  have hwW_w1p : MemAnisotropicW1p Bj p wW :=
    ((hvj_w1p.posPartAbove hkj.le).smul dj⁻¹).contDiffComp hW_cd hW_lip hW0
  have hvj_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj, W1p.value vj x = W1p.value v x :=
    W1p.value_restrictL_ae hBj_sub v
  have huσ_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      W1p.value uσ x = max ((W1p.value v x - kj) / dj) 0 := by
    filter_upwards [W1p.value_smul_ae dj⁻¹ (W1p.posPartAbove ENNReal.one_ne_top hkj.le vj),
      W1p.value_posPartAbove_ae ENNReal.one_ne_top hkj.le vj, hvj_val] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_eq_mul_inv, mul_comm dj⁻¹ _,
      max_mul_of_nonneg _ _ (inv_nonneg.2 hdj.le), zero_mul]
  have hwW_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      W1p.value wW x = kmAuxW (pMin hN p) lam (max ((W1p.value v x - kj) / dj) 0) := by
    filter_upwards [W1p.value_contDiffComp_ae ENNReal.one_ne_top hW_cd hW_lip hW0 uσ, huσ_val]
      with x h1 h2
    rw [h1, h2, kmSmoothW_of_nonneg (le_max_right _ _)]
  have hwW_bdd : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      |W1p.value wW x| ≤ kmAuxW (pMin hN p) lam ((|Cv| + |kj|) / dj) := by
    filter_upwards [hwW_val,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hBj_sub) hCv] with x h1 h2
    rw [h1, abs_of_nonneg (kmAuxW_nonneg hp1_pos hlam_lt _), kmAuxW_def, kmAuxW_def]
    have hnn_rhs : 0 ≤ (|Cv| + |kj|) / dj := by positivity
    have hle : max ((W1p.value v x - kj) / dj) 0 ≤ (|Cv| + |kj|) / dj := by
      refine max_le (div_le_div_of_nonneg_right ?_ hdj.le) hnn_rhs
      linarith [(abs_le.1 h2).2, le_abs_self Cv, neg_abs_le kj]
    rw [max_eq_left (le_max_right _ _), max_eq_left hnn_rhs]
    have hsub_nn : 0 ≤ (pMin hN p - 1 - lam) / pMin hN p :=
      div_nonneg (sub_nonneg.2 hlam_lt.le) hp1_pos.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.rpow_le_rpow (by linarith [le_max_right ((W1p.value v x - kj) / dj) 0])
        (add_le_add_right hle 1) hsub_nn) 1) (div_nonneg hp1_pos.le (sub_nonneg.2 hlam_lt.le))
  have hwW_ts_lp : ∀ k : Fin N, MemLp (W1p.value wW) (ENNReal.ofReal (p k))
      ((volume : Measure E).restrict (tsupport ψ_cut)) := fun k ↦
    memLp_of_ae_abs_le_on_tsupport ψ_cut hψ_cpt hψ_ts hwW_bdd _
  let ψ : W1p (volume : Measure E) Bj 1 :=
    contDiffOneSMul ψ_cut hψ_cd hM_ψ hψ_bd hgradψ_bd wW
  have hψ_w1p0 : MemAnisotropicW1p0 Bj p ψ :=
    MemAnisotropicW1p0.contDiffOneSMul_of_bounded hψ_cd hM_ψ hψ_bd hgradψ_bd hψ_cpt hψ_ts
      hwW_w1p hwW_ts_lp
  have hpi := hp.pos i
  have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  let S_j : Set E := (Bj : Set E) ∩ {x | kj < W1p.value v x}
  have hSj_meas : MeasurableSet S_j := Bj.isOpen.measurableSet.inter (hmeas_v measurableSet_Ioi)
  let rhsTerm : E → ℝ := fun x ↦
    |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
      ζj x ^ (pMax hN p + 1) / dj ^ p i +
      (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
        (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)
  have hψ_pd_int : IntegrableOn (fun x ↦ |partialDeriv i ψ x| ^ p i) (Bj : Set E) volume := by
    have h := (integrable_norm_rpow_iff (hψ_w1p0.memLp_partialDeriv i).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hpi).ne' ENNReal.ofReal_ne_top).2 (hψ_w1p0.memLp_partialDeriv i)
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hpi.le, Real.norm_eq_abs] using h
  have hrhs_int : IntegrableOn rhsTerm S_j volume :=
    (integrableOn_kmEnergyTerm hN hp hlam hv_w1p hdj hBj_sub i).add
      (integrableOn_kmDerivTerm hN hp hlam_lt hCv hdj hrj hBj_sub i)
  have huσ_pd : (partialDeriv i uσ : E → ℝ) =ᵐ[(volume : Measure E).restrict Bj]
      {z | kj < W1p.value v z}.indicator fun z ↦ dj⁻¹ * partialDeriv i v z := by
    have hsm1 : partialDeriv i (dj⁻¹ • W1p.posPartAbove ENNReal.one_ne_top hkj.le vj) =
        dj⁻¹ • partialDeriv i (W1p.posPartAbove ENNReal.one_ne_top hkj.le vj) :=
      partialDeriv_smul i dj⁻¹ (W1p.posPartAbove ENNReal.one_ne_top hkj.le vj)
    have hsm : (partialDeriv i uσ : E → ℝ) =ᵐ[volume.restrict Bj]
        fun z ↦ dj⁻¹ * partialDeriv i (W1p.posPartAbove ENNReal.one_ne_top hkj.le vj) z := by
      change (partialDeriv i (dj⁻¹ • W1p.posPartAbove ENNReal.one_ne_top hkj.le vj) : E → ℝ) =ᵐ[_] _
      rw [hsm1]
      exact Lp.coeFn_smul dj⁻¹ _
    filter_upwards [hsm, partialDeriv_posPartAbove_ae ENNReal.one_ne_top hkj.le i vj,
      partialDeriv_restrictL_ae hBj_sub i v, hvj_val] with z h1 h2 h3 h4
    rw [h1, h2]
    by_cases hz : kj < W1p.value v z
    · have hzv : kj < W1p.value vj z := h4.symm ▸ hz
      rw [indicator_of_mem hzv, indicator_of_mem hz, h3]
    · have hzv : ¬ kj < W1p.value vj z := fun h ↦ hz (h4 ▸ h)
      rw [indicator_of_notMem hzv, indicator_of_notMem hz, mul_zero]
  have hae_bound : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      |partialDeriv i ψ x| ^ p i ≤ (2 : ℝ) ^ pMax hN p * S_j.indicator rhsTerm x := by
    filter_upwards [partialDeriv_contDiffOneSMul_ae hψ_cd hM_ψ hψ_bd hgradψ_bd i wW,
      partialDeriv_contDiffComp_ae ENNReal.one_ne_top hW_cd hW_lip hW0 i uσ,
      huσ_pd, huσ_val, hwW_val, ae_restrict_mem Bj.isOpen.measurableSet]
      with x hpd1 hpd2 hpd3 hu_v hw_v hxBj
    have hgrad_ψ : ∇ ψ_cut x i = α_cut * ζj x ^ (α_cut - 1) * ∇ ζj x i := by
      rw [show ψ_cut = fun z ↦ posPowFun α_cut (ζj z) from funext hψ_eq]
      exact gradient_posPowFun_comp hα_cut_gt1 (contDiff_anisotropicBoxCutoffFun hN p dj y rj)
        (anisotropicBoxCutoffFun_nonneg hN p dj y rj) x i
    rw [hpd1, hpd2, hu_v, hw_v, (hasDerivAt_kmSmoothW hp1_pos hlam_lt _).deriv, hpd3, hgrad_ψ]
    by_cases hxk : kj < W1p.value v x
    · have hxSj : x ∈ S_j := ⟨hxBj, hxk⟩
      have hσ_pos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxk) hdj
      have hζ_nn : 0 ≤ ζj x := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
      have hζ_le : ζj x ≤ 1 := anisotropicBoxCutoffFun_le_one hN p dj y rj x
      rw [indicator_of_mem hxk, indicator_of_mem hxSj, hψ_eq x,
        posPowFun_of_nonneg hα_cut_pos hζ_nn]
      simp_rw [max_eq_left hσ_pos.le]
      set A : ℝ := ζj x ^ α_cut * ((1 + (W1p.value v x - kj) / dj) ^ (-(1 + lam) / pMin hN p) *
        (dj⁻¹ * partialDeriv i v x))
      set B : ℝ := kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj) *
        (α_cut * ζj x ^ (α_cut - 1) * ∇ ζj x i)
      have hsum_pow : |A + B| ^ p i ≤ (2 : ℝ) ^ pMax hN p * (|A| ^ p i + |B| ^ p i) := by
        calc |A + B| ^ p i ≤ (|A| + |B|) ^ p i :=
              Real.rpow_le_rpow (abs_nonneg _) (abs_add_le A B) hpi.le
          _ ≤ (2 : ℝ) ^ p i * (|A| ^ p i + |B| ^ p i) :=
              add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hpi.le
          _ ≤ (2 : ℝ) ^ pMax hN p * (|A| ^ p i + |B| ^ p i) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two (le_pMax hN hp.monotone i))
                (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                  (Real.rpow_nonneg (abs_nonneg _) _))
      change |A + B| ^ p i ≤ (2 : ℝ) ^ pMax hN p * rhsTerm x
      refine hsum_pow.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
      · have hA_eq : |A| ^ p i = ζj x ^ (α_cut * p i) *
            (1 + (W1p.value v x - kj) / dj) ^ (-(1 + lam) * (p i / pMin hN p)) *
            (|partialDeriv i v x| ^ p i / dj ^ p i) := by
          dsimp only [A]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hζ_nn _),
            abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos (inv_pos.2 hdj),
            Real.mul_rpow (Real.rpow_nonneg hζ_nn _) (by positivity),
            Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (by positivity),
            Real.mul_rpow (inv_pos.2 hdj).le (abs_nonneg _), Real.inv_rpow hdj.le,
            ← Real.rpow_mul hζ_nn, ← Real.rpow_mul (by linarith)]
          have hexp : -(1 + lam) / pMin hN p * p i = -(1 + lam) * (p i / pMin hN p) := by ring
          rw [hexp, div_eq_mul_inv]; ring
        have hζ_exp : pMax hN p + 1 ≤ α_cut * p i := by
          rw [hα_cut_eq, div_mul_eq_mul_div, le_div_iff₀ hp1_pos]
          exact mul_le_mul_of_nonneg_left (pMin_le hN hp.monotone i)
            (by linarith [one_lt_pMax hN hp])
        have hζ_pow_le : ζj x ^ (α_cut * p i) ≤ ζj x ^ (pMax hN p + 1) := by
          rcases eq_or_lt_of_le hζ_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith [one_lt_pMax hN hp]),
              Real.zero_rpow (by linarith [one_lt_pMax hN hp])]
          · exact Real.rpow_le_rpow_of_exponent_ge hpos hζ_le hζ_exp
        have hD1 : 1 ≤ 1 + (W1p.value v x - kj) / dj := le_add_of_nonneg_right hσ_pos.le
        have hD_pow_le : (1 + (W1p.value v x - kj) / dj) ^ (-(1 + lam) * (p i / pMin hN p)) ≤
            ((1 + (W1p.value v x - kj) / dj) ^ (1 + lam))⁻¹ := by
          rw [← Real.rpow_neg (by linarith)]
          refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
          have hrat : 1 ≤ p i / pMin hN p := (one_le_div hp1_pos).2 (pMin_le hN hp.monotone i)
          nlinarith
        rw [hA_eq]
        calc ζj x ^ (α_cut * p i) *
              (1 + (W1p.value v x - kj) / dj) ^ (-(1 + lam) * (p i / pMin hN p)) *
              (|partialDeriv i v x| ^ p i / dj ^ p i)
            ≤ ζj x ^ (pMax hN p + 1) * ((1 + (W1p.value v x - kj) / dj) ^ (1 + lam))⁻¹ *
                (|partialDeriv i v x| ^ p i / dj ^ p i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hζ_pow_le hD_pow_le
                (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hζ_nn _)) (by positivity)
          _ = _ := by rw [div_eq_mul_inv]; ring
      · have hB_eq : |B| ^ p i =
            (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
              (α_cut ^ p i * |∇ ζj x i| ^ p i * ζj x ^ ((α_cut - 1) * p i)) := by
          dsimp only [B]
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (kmAuxW_nonneg hp1_pos hlam_lt _),
            abs_of_pos hα_cut_pos, abs_of_nonneg (Real.rpow_nonneg hζ_nn _),
            Real.mul_rpow (kmAuxW_nonneg hp1_pos hlam_lt _) (by positivity),
            Real.mul_rpow (mul_nonneg hα_cut_pos.le (Real.rpow_nonneg hζ_nn _)) (abs_nonneg _),
            Real.mul_rpow hα_cut_pos.le (Real.rpow_nonneg hζ_nn _), ← Real.rpow_mul hζ_nn]
          ring
        have hderiv_exp : 1 ≤ (α_cut - 1) * p i := by
          have h1 := one_le_kmCutoffDerivExp hN hp hlam hlam_lt i
          rwa [show α_cut = (m - pMax hN p) / q from rfl, sub_mul, one_mul, div_mul_eq_mul_div]
        have hζ_d_le : ζj x ^ ((α_cut - 1) * p i) ≤ ζj x := by
          rcases eq_or_lt_of_le hζ_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]
          · simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hpos hζ_le hderiv_exp
        have hc_pow_nn : 0 ≤ α_cut ^ p i * |∇ ζj x i| ^ p i :=
          mul_nonneg (Real.rpow_nonneg hα_cut_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
        have hsub_le : (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
              (α_cut ^ p i * |∇ ζj x i| ^ p i * ζj x ^ ((α_cut - 1) * p i)) ≤
            (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
              (α_cut ^ p i * |∇ ζj x i| ^ p i * ζj x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hζ_d_le hc_pow_nn)
            (Real.rpow_nonneg (kmAuxW_nonneg hp1_pos hlam_lt _) _)
        rw [hB_eq]; simpa only [hα_cut_eq] using hsub_le
    · have hxSj : x ∉ S_j := fun h ↦ hxk h.2
      rw [indicator_of_notMem hxk, indicator_of_notMem hxSj,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hxk)) hdj.le),
        kmAuxW_zero]
      simp only [mul_zero, zero_mul, add_zero, abs_zero, Real.zero_rpow hpi.ne']
      positivity
  have hint_rhs : IntegrableOn (S_j.indicator rhsTerm) (Bj : Set E) volume :=
    (hrhs_int.integrable_indicator hSj_meas).mono_measure Measure.restrict_le_self
  have hint_mono := integral_mono_ae hψ_pd_int (hint_rhs.const_mul _) hae_bound
  rwa [integral_const_mul, setIntegral_indicator hSj_meas,
    inter_eq_self_of_subset_right inter_subset_left] at hint_mono

/-- Troisi--Sobolev estimate `\label{eq3.21}`--`\label{eq3.23}` on
`ψ = W((v - k_j)_+/d_j) ζ_j^α`. -/
theorem troisi_psi_bound (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1)
    {v : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hv_w1p : MemAnisotropicW1p (openCube (0 : Fin N → ℝ) 1) p v)
    (hv_bdd : ∃ Cv : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      |W1p.value v x| ≤ Cv)
    {y : E} {kj dj rj : ℝ} (hkj : 0 < kj) (hdj : 0 < dj) (hrj : 0 < rj)
    (hBj_sub : anisotropicBox hN p dj y rj ≤ openCube (0 : Fin N → ℝ) 1) :
    let Bj := anisotropicBox hN p dj y rj
    let ζj := anisotropicBoxCutoffFun hN p dj y rj
    let q := kmExponentQ hN p lam
    let m := kmCutoffPowerM hN p lam
    let ε := kmEps hN p lam
    let Eset := {x ∈ (Bj : Set E) | kj < W1p.value v x ∧ ε < (W1p.value v x - kj) / dj}
    (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
      (∫ x in Eset, ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) *
        ζj x ^ (m - pMax hN p)) ≤
      kmConstTroisiPrefac hN p lam * dj ^ (-q) *
        (∑ i : Fin N, (dj ^ p i * ∫ x in (Bj : Set E) ∩ {x | kj < W1p.value v x},
          (|partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
            ζj x ^ (pMax hN p + 1) / dj ^ p i +
            (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
              (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)))) ^
          (q / (N : ℝ)) := by
  dsimp only
  let Bj : Opens E := anisotropicBox hN p dj y rj
  let ζj : E → ℝ := anisotropicBoxCutoffFun hN p dj y rj
  let q : ℝ := kmExponentQ hN p lam
  let m : ℝ := kmCutoffPowerM hN p lam
  let ε : ℝ := kmEps hN p lam
  let α_cut : ℝ := (m - pMax hN p) / q
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hq_gt_N : (N : ℝ) < q := natCast_lt_kmExponentQ hN hp hlam hlam_lt
  have hq_ge1 : 1 ≤ q := by linarith [two_lt_kmExponentQ hN hp hlam hlam_lt]
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hα_cut_eq : α_cut = (pMax hN p + 1) / pMin hN p :=
    kmCutoffPowerM_sub_pMax_div_q hN hp hlam hlam_lt
  have hα_cut_gt1 : 1 < α_cut := by
    rw [hα_cut_eq, one_lt_div hp1_pos]; linarith [pMin_le_pMax hN hp.monotone]
  have hα_cut_pos : 0 < α_cut := zero_lt_one.trans hα_cut_gt1
  let vj : W1p (volume : Measure E) Bj 1 := W1p.restrictL hBj_sub v
  have hvj_w1p : MemAnisotropicW1p Bj p vj := hv_w1p.restrictL hBj_sub
  let uσ : W1p (volume : Measure E) Bj 1 :=
    dj⁻¹ • W1p.posPartAbove ENNReal.one_ne_top hkj.le vj
  have huσ_w1p : MemAnisotropicW1p Bj p uσ := (hvj_w1p.posPartAbove hkj.le).smul dj⁻¹
  have hW_cd := contDiff_kmSmoothW hp1_pos hlam_lt
  have hW_lip := deriv_kmSmoothW_nnnorm_le hp1_pos hlam hlam_lt
  have hW0 := kmSmoothW_zero (pMin hN p) lam
  let wW : W1p (volume : Measure E) Bj 1 :=
    W1p.contDiffComp ENNReal.one_ne_top hW_cd hW_lip hW0 uσ
  have hwW_w1p : MemAnisotropicW1p Bj p wW := huσ_w1p.contDiffComp hW_cd hW_lip hW0
  let ψ_cut : E → ℝ := fun x ↦ posPowFun α_cut (ζj x)
  have hψ_cd : ContDiff ℝ 1 ψ_cut :=
    (contDiff_posPowFun hα_cut_gt1).comp (contDiff_anisotropicBoxCutoffFun hN p dj y rj)
  have hζj_cpt := hasCompactSupport_anisotropicBoxCutoffFun hN p hdj y hrj
  have hψ_supp_sub : tsupport ψ_cut ⊆ tsupport ζj :=
    closure_minimal ((show Function.support ψ_cut ⊆ Function.support ζj from fun x hx hz0 ↦
      hx (by simp [ψ_cut, posPowFun, hz0])).trans subset_closure) hζj_cpt.isClosed
  have hψ_cpt : HasCompactSupport ψ_cut :=
    HasCompactSupport.of_support_subset_isCompact hζj_cpt.isCompact
      (subset_closure.trans hψ_supp_sub)
  have hψ_ts : tsupport ψ_cut ⊆ (Bj : Set E) :=
    hψ_supp_sub.trans (tsupport_anisotropicBoxCutoffFun_subset hN p hdj y hrj)
  let G_bd : ℝ := ∑ i : Fin N, 4 / anisotropicBoxHalfSide hN p dj rj i
  let M_ψ : ℝ := max 1 (α_cut * G_bd)
  have hM_ψ : 0 ≤ M_ψ := zero_le_one.trans (le_max_left _ _)
  have hψ_bd : ∀ x ∈ Bj, |ψ_cut x| ≤ M_ψ := fun x _ ↦ by
    have hnn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
    have hle1 := anisotropicBoxCutoffFun_le_one hN p dj y rj x
    rw [show ψ_cut x = ζj x ^ α_cut from posPowFun_of_nonneg hα_cut_pos hnn,
      abs_of_nonneg (Real.rpow_nonneg hnn _)]
    exact (Real.rpow_le_one hnn hle1 hα_cut_pos.le).trans (le_max_left _ _)
  have hgradψ_bd : ∀ x ∈ Bj, ‖∇ ψ_cut x‖ ≤ M_ψ := fun x _ ↦ by
    have hnorm : ‖∇ ψ_cut x‖ ≤ ∑ i : Fin N, |∇ ψ_cut x i| := by
      have hvec : ∇ ψ_cut x = ∑ i : Fin N, ∇ ψ_cut x i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      calc ‖∇ ψ_cut x‖ = ‖∑ i : Fin N, ∇ ψ_cut x i • EuclideanSpace.single i (1 : ℝ)‖ := by
            rw [← hvec]
        _ ≤ ∑ i : Fin N, ‖∇ ψ_cut x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, |∇ ψ_cut x i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    have hterm : ∀ i : Fin N, |∇ ψ_cut x i| ≤
        α_cut * (4 / anisotropicBoxHalfSide hN p dj rj i) := fun i ↦ by
      have hnn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
      have hle1 := anisotropicBoxCutoffFun_le_one hN p dj y rj x
      rw [gradient_posPowFun_comp hα_cut_gt1 (contDiff_anisotropicBoxCutoffFun hN p dj y rj)
        (anisotropicBoxCutoffFun_nonneg hN p dj y rj) x i, abs_mul, abs_mul,
        abs_of_pos hα_cut_pos, abs_of_nonneg (Real.rpow_nonneg hnn _)]
      have hpow1 : ζj x ^ (α_cut - 1) ≤ 1 := Real.rpow_le_one hnn hle1 (sub_nonneg.2 hα_cut_gt1.le)
      have hg := abs_gradient_boxCutoffFun_apply_le y (anisotropicBoxHalfSide_pos hN p hdj hrj) x i
      calc α_cut * ζj x ^ (α_cut - 1) * |∇ ζj x i|
          ≤ α_cut * 1 * (4 / anisotropicBoxHalfSide hN p dj rj i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hα_cut_pos.le) hg (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    exact (hnorm.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (Finset.mul_sum _ _ _).symm)).trans (le_max_right _ _)
  obtain ⟨Cv, hCv_ae⟩ := hv_bdd
  have hvj_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj, W1p.value vj x = W1p.value v x :=
    W1p.value_restrictL_ae hBj_sub v
  have huσ_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      W1p.value uσ x = max ((W1p.value v x - kj) / dj) 0 := by
    filter_upwards [W1p.value_smul_ae dj⁻¹ (W1p.posPartAbove ENNReal.one_ne_top hkj.le vj),
      W1p.value_posPartAbove_ae ENNReal.one_ne_top hkj.le vj, hvj_val] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, div_eq_mul_inv, mul_comm dj⁻¹ _,
      max_mul_of_nonneg _ _ (inv_nonneg.2 hdj.le), zero_mul]
  have hwW_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      W1p.value wW x = kmAuxW (pMin hN p) lam (max ((W1p.value v x - kj) / dj) 0) := by
    filter_upwards [W1p.value_contDiffComp_ae ENNReal.one_ne_top hW_cd hW_lip hW0 uσ, huσ_val]
      with x h1 h2
    rw [h1, h2, kmSmoothW_of_nonneg (le_max_right _ _)]
  have hwW_bdd : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      |W1p.value wW x| ≤ kmAuxW (pMin hN p) lam ((|Cv| + |kj|) / dj) := by
    filter_upwards [hwW_val,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hBj_sub) hCv_ae] with x h1 h2
    rw [h1, abs_of_nonneg (kmAuxW_nonneg hp1_pos hlam_lt _), kmAuxW_def, kmAuxW_def]
    have hnn_rhs : 0 ≤ (|Cv| + |kj|) / dj := by positivity
    have hle : max ((W1p.value v x - kj) / dj) 0 ≤ (|Cv| + |kj|) / dj := by
      refine max_le (div_le_div_of_nonneg_right ?_ hdj.le) hnn_rhs
      linarith [(abs_le.1 h2).2, le_abs_self Cv, neg_abs_le kj]
    rw [max_eq_left (le_max_right _ _), max_eq_left hnn_rhs]
    have hsub_nn : 0 ≤ (pMin hN p - 1 - lam) / pMin hN p :=
      div_nonneg (sub_nonneg.2 hlam_lt.le) hp1_pos.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.rpow_le_rpow (by linarith [le_max_right ((W1p.value v x - kj) / dj) 0])
        (add_le_add_right hle 1) hsub_nn) 1) (div_nonneg hp1_pos.le (sub_nonneg.2 hlam_lt.le))
  have hwW_ts_lp : ∀ i : Fin N, MemLp (W1p.value wW) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (tsupport ψ_cut)) := fun i ↦
    memLp_of_ae_abs_le_on_tsupport ψ_cut hψ_cpt hψ_ts hwW_bdd _
  let ψ : W1p (volume : Measure E) Bj 1 :=
    contDiffOneSMul ψ_cut hψ_cd hM_ψ hψ_bd hgradψ_bd wW
  have hψ_w1p0 : MemAnisotropicW1p0 Bj p ψ :=
    MemAnisotropicW1p0.contDiffOneSMul_of_bounded hψ_cd hM_ψ hψ_bd hgradψ_bd hψ_cpt hψ_ts
      hwW_w1p hwW_ts_lp
  obtain ⟨hψ_memLp, hψ_troisi⟩ := hψ_w1p0.memLp_and_eLpNorm_le hp.two_le_dim
    (isBounded_anisotropicBox hN p dj y rj) hp.one_lt hp.sum_inv_eq_one hq_ge1
  have hψ_val : ∀ᵐ x ∂(volume : Measure E).restrict Bj,
      W1p.value ψ x = ζj x ^ α_cut *
        kmAuxW (pMin hN p) lam (max ((W1p.value v x - kj) / dj) 0) := by
    filter_upwards [value_contDiffOneSMul_ae hψ_cd hM_ψ hψ_bd hgradψ_bd wW, hwW_val] with x h1 h2
    rw [h1, h2, show ψ_cut x = posPowFun α_cut (ζj x) from rfl,
      posPowFun_of_nonneg hα_cut_pos (anisotropicBoxCutoffFun_nonneg hN p dj y rj x)]
  let Eset : Set E := {x ∈ (Bj : Set E) | kj < W1p.value v x ∧ ε < (W1p.value v x - kj) / dj}
  have hmeas_v : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hE_meas : MeasurableSet Eset :=
    Bj.isOpen.measurableSet.inter ((hmeas_v measurableSet_Ioi).inter
      (((hmeas_v.sub measurable_const).div_const dj) measurableSet_Ioi))
  have hE_sub : Eset ⊆ (Bj : Set E) := fun _ hx ↦ hx.1
  have hψ_q_int : IntegrableOn (fun x ↦ |W1p.value ψ x| ^ q) (Bj : Set E) volume := by
    have h := (integrable_norm_rpow_iff hψ_memLp.aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top).2 hψ_memLp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using h
  have hε_pos : 0 < ε := kmEps_pos hN hp hlam.le
  have hE_pt : ∀ᵐ x ∂volume.restrict Eset,
      ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) ≤
        ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) * |W1p.value ψ x| ^ q := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hE_sub hψ_val, ae_restrict_mem hE_meas]
      with x hxψ hxE
    have hσ_pos : 0 < (W1p.value v x - kj) / dj := hε_pos.trans hxE.2.2
    have hζ_nn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
    have hlow := kmAuxW_ge_of_le hp1_pos hlam hlam_lt hε_pos hxE.2.2.le
    have hpow_q := Real.rpow_le_rpow (by positivity) hlow hq_pos.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hσ_pos.le _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hσ_pos.le,
      show (pMin hN p - 1 - lam) / pMin hN p * q = (1 + lam) * (pMax hN p - 1) by
        dsimp only [q]; rw [kmExponentQ_def]
        have hsub : pMin hN p - 1 - lam ≠ 0 := (by linarith : 0 < pMin hN p - 1 - lam).ne'
        field_simp [hp1_pos.ne', hsub]] at hpow_q
    have hc_inv : ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) *
        (ε / (1 + ε)) ^ ((1 + lam) / pMin hN p * q) = 1 := by
      rw [show (1 + lam) / pMin hN p * q = (1 + lam) * q / pMin hN p by ring,
        ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hε_pos.ne',
        div_self (by positivity), Real.one_rpow]
    have hζ_pow_eq : (ζj x ^ α_cut) ^ q = ζj x ^ (m - pMax hN p) := by
      rw [← Real.rpow_mul hζ_nn, show α_cut * q = m - pMax hN p by
        dsimp only [α_cut]; exact div_mul_cancel₀ _ hq_pos.ne']
    rw [hxψ, max_eq_left hσ_pos.le,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hζ_nn _) (kmAuxW_nonneg hp1_pos hlam_lt _)),
      Real.mul_rpow (Real.rpow_nonneg hζ_nn _) (kmAuxW_nonneg hp1_pos hlam_lt _), hζ_pow_eq]
    calc ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p)
        = ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) *
            ((ε / (1 + ε)) ^ ((1 + lam) / pMin hN p * q) *
              ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1))) *
            ζj x ^ (m - pMax hN p) := by rw [← mul_assoc, hc_inv, one_mul]
      _ ≤ ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) *
            (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ q *
            ζj x ^ (m - pMax hN p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_q (by positivity))
            (Real.rpow_nonneg hζ_nn _)
      _ = _ := by ring
  have hE_int : IntegrableOn (fun x ↦
      ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) *
        ζj x ^ (m - pMax hN p)) Eset volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦
        ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p))
        (volume.restrict Eset) :=
      ((((hmeas_v.sub measurable_const).div_const dj).pow_const _).mul
        ((contDiff_anisotropicBoxCutoffFun hN p dj y rj).continuous.measurable.pow_const
          _)).aestronglyMeasurable
    refine ((hψ_q_int.mono_set hE_sub).const_mul
      (((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p))).mono' hmeas ?_
    filter_upwards [hE_pt, ae_restrict_mem hE_meas] with x hxpt hxE
    have hσ_pos : 0 < (W1p.value v x - kj) / dj := hε_pos.trans hxE.2.2
    have hnn1 : 0 ≤ ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) :=
      Real.rpow_nonneg hσ_pos.le _
    have hnn2 : 0 ≤ ζj x ^ (m - pMax hN p) :=
      Real.rpow_nonneg (anisotropicBoxCutoffFun_nonneg hN p dj y rj x) _
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact hxpt
  have hint_E_le : ∫ x in Eset,
      ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) * ζj x ^ (m - pMax hN p) ≤
      ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) * ∫ x in (Bj : Set E), |W1p.value ψ x| ^ q := by
    have h1 := integral_mono_ae hE_int ((hψ_q_int.mono_set hE_sub).const_mul _) hE_pt
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hψ_q_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall hE_sub)) (Real.rpow_nonneg (by positivity) _))
  have hψ_int_eq : ∫ x in (Bj : Set E), |W1p.value ψ x| ^ q =
      (eLpNorm (W1p.value ψ) (ENNReal.ofReal q) (volume.restrict Bj)).toReal ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top hψ_memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le,
      one_div, ← ENNReal.toReal_rpow,
      ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    have hlin : ∫⁻ x in (Bj : Set E), ‖W1p.value ψ x‖ₑ ^ q =
        ENNReal.ofReal (∫ x in (Bj : Set E), |W1p.value ψ x| ^ q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψ_q_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le, Real.eNorm_eq_ofReal_abs]
    rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have hvol_Bj := volume_anisotropicBox hN hp hdj y hrj
  have hvol_ne_top : volume (Bj : Set E) ≠ ⊤ :=
    (isBounded_anisotropicBox hN p dj y rj).measure_lt_top.ne
  have hrhs_ne_top : ENNReal.ofReal (troisiConst N p q) *
      volume (Bj : Set E) ^ (1 / q) *
        ∏ i : Fin N, eLpNorm (partialDeriv i ψ) (ENNReal.ofReal (p i))
          (volume.restrict Bj) ^ ((N : ℝ)⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_ne_top)) ?_
    exact ENNReal.prod_ne_top fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (hψ_w1p0.memLp_partialDeriv i).eLpNorm_lt_top.ne
  have htroisi_real : ∫ x in (Bj : Set E), |W1p.value ψ x| ^ q ≤
      (troisiConst N p q) ^ q * ((2 : ℝ) ^ N * rj ^ pMax hN p / dj ^ (pMax hN p - (N : ℝ))) *
        (∏ i : Fin N, (∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) ^ ((p i)⁻¹)) ^
          (q / (N : ℝ)) := by
    rw [hψ_int_eq]
    have hto := Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hrhs_ne_top hψ_troisi) hq_pos.le
    refine hto.trans_eq ?_
    have htc := troisiConst_pos hp.two_le_dim hp.one_lt q
    have hvol_nonneg : 0 ≤ (2 : ℝ) ^ N * rj ^ pMax hN p / dj ^ (pMax hN p - (N : ℝ)) :=
      div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hrj.le _))
        (Real.rpow_nonneg hdj.le _)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal htc.le,
      ← ENNReal.toReal_rpow, hvol_Bj, ENNReal.toReal_ofReal hvol_nonneg,
      ENNReal.toReal_prod, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow htc.le (Real.rpow_nonneg hvol_nonneg _),
      ← Real.rpow_mul hvol_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    congr 1
    have hterm : ∀ i : Fin N, (eLpNorm (partialDeriv i ψ) (ENNReal.ofReal (p i))
          (volume.restrict Bj) ^ ((N : ℝ)⁻¹)).toReal =
        ((∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) ^ ((p i)⁻¹)) ^ ((N : ℝ)⁻¹) := fun i ↦ by
      have hpi := hp.pos i
      have hmem_i := hψ_w1p0.memLp_partialDeriv i
      rw [← ENNReal.toReal_rpow]
      congr 1
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hpi).ne'
        ENNReal.ofReal_ne_top hmem_i.aestronglyMeasurable, ENNReal.toReal_ofReal hpi.le,
        one_div, ← ENNReal.toReal_rpow]
      have h_int_i : Integrable (fun x ↦ |partialDeriv i ψ x| ^ p i) (volume.restrict Bj) := by
        have h := (integrable_norm_rpow_iff hmem_i.aestronglyMeasurable
          (ENNReal.ofReal_pos.2 hpi).ne' ENNReal.ofReal_ne_top).2 hmem_i
        simpa only [ENNReal.toReal_ofReal hpi.le, Real.norm_eq_abs] using h
      have hlin_eq : ∫⁻ x in (Bj : Set E), ‖partialDeriv i ψ x‖ₑ ^ p i =
          ENNReal.ofReal (∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) := by
        rw [ofReal_integral_eq_lintegral_ofReal h_int_i
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpi.le, Real.eNorm_eq_ofReal_abs]
      rw [hlin_eq,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [hterm]
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
      ← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _), inv_mul_eq_div]
  let S_j : Set E := (Bj : Set E) ∩ {x | kj < W1p.value v x}
  have hSj_meas : MeasurableSet S_j := Bj.isOpen.measurableSet.inter (hmeas_v measurableSet_Ioi)
  let rhsTerm : Fin N → E → ℝ := fun i x ↦
    |partialDeriv i v x| ^ p i / (1 + (W1p.value v x - kj) / dj) ^ (1 + lam) *
      ζj x ^ (pMax hN p + 1) / dj ^ p i +
      (kmAuxW (pMin hN p) lam ((W1p.value v x - kj) / dj)) ^ p i *
        (((pMax hN p + 1) / pMin hN p) ^ p i * |∇ ζj x i| ^ p i * ζj x)
  have hpd_ψ_int_le : ∀ i : Fin N, ∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i ≤
      (2 : ℝ) ^ pMax hN p * ∫ x in S_j, rhsTerm i x := fun i ↦
    troisi_psi_partialDeriv_int_le hN hp hlam hlam_lt hv_w1p hCv_ae hkj hdj hrj hBj_sub hM_ψ
      hψ_cd (fun _ ↦ rfl) hψ_bd hgradψ_bd hψ_cpt hψ_ts i
  set Y : Fin N → ℝ := fun i ↦ dj ^ p i * ∫ x in S_j, rhsTerm i x
  have hY_nn : ∀ i, 0 ≤ Y i := fun i ↦ mul_nonneg (Real.rpow_nonneg hdj.le _)
    (setIntegral_nonneg hSj_meas fun x hxS ↦ by
      have hσ_pos : 0 < (W1p.value v x - kj) / dj := div_pos (sub_pos.2 hxS.2) hdj
      have hζ_nn := anisotropicBoxCutoffFun_nonneg hN p dj y rj x
      have hW_nn := kmAuxW_nonneg hp1_pos hlam_lt ((W1p.value v x - kj) / dj)
      have hc_rat_nn : 0 ≤ ((pMax hN p + 1) / pMin hN p) ^ p i :=
        Real.rpow_nonneg (div_nonneg (by linarith [one_lt_pMax hN hp]) hp1_pos.le) _
      exact add_nonneg
        (div_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (by linarith) _))
          (Real.rpow_nonneg hζ_nn _)) (Real.rpow_nonneg hdj.le _))
        (mul_nonneg (Real.rpow_nonneg hW_nn _)
          (mul_nonneg (mul_nonneg hc_rat_nn (Real.rpow_nonneg (abs_nonneg _) _)) hζ_nn)))
  have hprod_le_sum : ∏ i : Fin N, (∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) ^ ((p i)⁻¹) ≤
      (2 : ℝ) ^ pMax hN p * dj ^ (-(N : ℝ)) * ∑ i : Fin N, Y i := by
    have hstep1 : ∏ i : Fin N, (∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) ^ ((p i)⁻¹) ≤
        ∏ i : Fin N, ((2 : ℝ) ^ pMax hN p * dj ^ (-p i) * Y i) ^ ((p i)⁻¹) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) fun i _ ↦ ?_
      refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
        (hp.inv_pos i).le
      have hcalc : (2 : ℝ) ^ pMax hN p * dj ^ (-p i) * Y i =
          (2 : ℝ) ^ pMax hN p * ∫ x in S_j, rhsTerm i x := by
        dsimp only [Y]; rw [← mul_assoc, mul_assoc _ (dj ^ (-p i)), ← Real.rpow_add hdj,
          neg_add_cancel, Real.rpow_zero, mul_one]
      rw [hcalc]; exact hpd_ψ_int_le i
    have hstep2 : ∏ i : Fin N, ((2 : ℝ) ^ pMax hN p * dj ^ (-p i) * Y i) ^ ((p i)⁻¹) =
        (2 : ℝ) ^ pMax hN p * dj ^ (-(N : ℝ)) * ∏ i : Fin N, Y i ^ ((p i)⁻¹) := by
      have hfac : ∀ i : Fin N, ((2 : ℝ) ^ pMax hN p * dj ^ (-p i) * Y i) ^ ((p i)⁻¹) =
          ((2 : ℝ) ^ pMax hN p) ^ ((p i)⁻¹) * dj ^ (-1 : ℝ) * Y i ^ ((p i)⁻¹) := fun i ↦ by
        have hpi := (hp.pos i).ne'
        rw [Real.mul_rpow (by positivity) (hY_nn i), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hdj.le, show -p i * (p i)⁻¹ = -1 by field_simp [hpi]]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const]
      have h2sum : ∏ i : Fin N, ((2 : ℝ) ^ pMax hN p) ^ ((p i)⁻¹) = (2 : ℝ) ^ pMax hN p := by
        have h1 : ∀ i : Fin N, ((2 : ℝ) ^ pMax hN p) ^ ((p i)⁻¹) =
            (2 : ℝ) ^ (pMax hN p * (p i)⁻¹) := fun i ↦ (Real.rpow_mul zero_le_two _ _).symm
        simp_rw [h1]
        rw [← Real.rpow_sum_of_pos two_pos, ← Finset.mul_sum, hp.sum_inv_eq_one, mul_one]
      have hd_prod : (dj ^ (-1 : ℝ)) ^ (Finset.univ : Finset (Fin N)).card =
          dj ^ (-(N : ℝ)) := by
        rw [Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hdj.le,
          show (-1 : ℝ) * (N : ℝ) = -(N : ℝ) by ring]
      rw [h2sum, hd_prod]
    have hweighted : ∏ i : Fin N, Y i ^ ((p i)⁻¹) ≤ ∑ i : Fin N, Y i := by
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i : Fin N ↦ (p i)⁻¹) Y
        (fun i _ ↦ (hp.inv_pos i).le) hp.sum_inv_eq_one (fun i _ ↦ hY_nn i)
      exact hgm.trans (Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_left (hY_nn i) (inv_le_one_of_one_le₀ (hp.one_lt i).le))
    exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_left hweighted (by positivity)))
  have hprod_q : (∏ i : Fin N, (∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) ^ ((p i)⁻¹)) ^
      (q / (N : ℝ)) ≤
      (2 : ℝ) ^ (pMax hN p * q / (N : ℝ)) * dj ^ (-q) * (∑ i : Fin N, Y i) ^ (q / (N : ℝ)) := by
    have hbase_nn : 0 ≤
        ∏ i : Fin N, (∫ x in (Bj : Set E), |partialDeriv i ψ x| ^ p i) ^ ((p i)⁻¹) :=
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hpow := Real.rpow_le_rpow hbase_nn hprod_le_sum (div_pos hq_pos hN_pos).le
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hY_nn i),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hdj.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hdj.le,
      show pMax hN p * (q / (N : ℝ)) = pMax hN p * q / (N : ℝ) by ring,
      show -(N : ℝ) * (q / (N : ℝ)) = -q by field_simp [hN_pos.ne']]
  have hprefac_nn : 0 ≤ ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) := by positivity
  have hdj_fac_nn : 0 ≤ dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p :=
    div_nonneg (Real.rpow_nonneg hdj.le _) (Real.rpow_nonneg hrj.le _)
  have hψ_q_le : ∫ x in (Bj : Set E), |W1p.value ψ x| ^ q ≤
      (troisiConst N p q) ^ q * ((2 : ℝ) ^ N * rj ^ pMax hN p / dj ^ (pMax hN p - (N : ℝ))) *
        ((2 : ℝ) ^ (pMax hN p * q / (N : ℝ)) * dj ^ (-q) * (∑ i : Fin N, Y i) ^ (q / (N : ℝ))) :=
    htroisi_real.trans (mul_le_mul_of_nonneg_left hprod_q
      (mul_nonneg (Real.rpow_nonneg (troisiConst_pos hp.two_le_dim hp.one_lt q).le _)
        (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hrj.le _))
          (Real.rpow_nonneg hdj.le _))))
  have hd_cancel : (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
      ((2 : ℝ) ^ N * rj ^ pMax hN p / dj ^ (pMax hN p - (N : ℝ))) = (2 : ℝ) ^ (N : ℝ) := by
    have hd0 := (Real.rpow_pos_of_pos hdj (pMax hN p - (N : ℝ))).ne'
    have hr0 := (Real.rpow_pos_of_pos hrj (pMax hN p)).ne'
    rw [Real.rpow_natCast]; field_simp [hd0, hr0]
  calc (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
        (∫ x in Eset, ((W1p.value v x - kj) / dj) ^ ((1 + lam) * (pMax hN p - 1)) *
          ζj x ^ (m - pMax hN p))
      ≤ (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          (((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) *
            ∫ x in (Bj : Set E), |W1p.value ψ x| ^ q) :=
        mul_le_mul_of_nonneg_left hint_E_le hdj_fac_nn
    _ ≤ (dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
          (((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) *
            ((troisiConst N p q) ^ q * ((2 : ℝ) ^ N * rj ^ pMax hN p / dj ^ (pMax hN p - (N : ℝ))) *
              ((2 : ℝ) ^ (pMax hN p * q / (N : ℝ)) * dj ^ (-q) *
                (∑ i : Fin N, Y i) ^ (q / (N : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_q_le hprefac_nn) hdj_fac_nn
    _ = ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) * (troisiConst N p q) ^ q *
          ((2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (pMax hN p * q / (N : ℝ))) * dj ^ (-q) *
          (∑ i : Fin N, Y i) ^ (q / (N : ℝ)) := by
        calc _ = ((1 + ε) / ε) ^ ((1 + lam) * q / pMin hN p) * (troisiConst N p q) ^ q *
              ((dj ^ (pMax hN p - (N : ℝ)) / rj ^ pMax hN p) *
                ((2 : ℝ) ^ N * rj ^ pMax hN p / dj ^ (pMax hN p - (N : ℝ)))) *
              (2 : ℝ) ^ (pMax hN p * q / (N : ℝ)) * dj ^ (-q) *
              (∑ i : Fin N, Y i) ^ (q / (N : ℝ)) := by ring
          _ = _ := by rw [hd_cancel]; ring
    _ = kmConstTroisiPrefac hN p lam * dj ^ (-q) * (∑ i : Fin N, Y i) ^ (q / (N : ℝ)) := by
        rw [← Real.rpow_add two_pos]; rfl

/-- Pointwise bound on `kmAuxW p1 lam σ ^ p i` in terms of `(1 + σ) ^ ((1 + λ)(p_N - 1))`. -/
theorem kmAuxW_p_le_two_rpow (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {lam σ : ℝ} (hlam : 0 < lam) (hlam_lt : lam < pMin hN p - 1) (hσ : 0 ≤ σ) (i : Fin N) :
    (kmAuxW (pMin hN p) lam σ) ^ p i ≤
      (pMin hN p / (pMin hN p - 1 - lam)) ^ pMax hN p *
        (1 + σ) ^ ((1 + lam) * (pMax hN p - 1)) := by
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hp1_le_i : pMin hN p ≤ p i := pMin_le hN hp.monotone i
  have hpi_le_N : p i ≤ pMax hN p := le_pMax hN hp.monotone i
  have hpi_pos : 0 < p i := hp.pos i
  have hW_nn := kmAuxW_nonneg hp1_pos hlam_lt σ
  have hW_le := kmAuxW_le hp1_pos hlam_lt hσ
  have hpow := Real.rpow_le_rpow hW_nn hW_le hpi_pos.le
  have hc_ge1 : 1 ≤ pMin hN p / (pMin hN p - 1 - lam) :=
    (one_le_div (sub_pos.2 hlam_lt)).2 (by linarith)
  have hσ_ge1 : 1 ≤ 1 + σ := le_add_of_nonneg_right hσ
  have hexp_le : (pMin hN p - 1 - lam) / pMin hN p * p i ≤ (1 + lam) * (pMax hN p - 1) := by
    have h1 : (pMin hN p - 1 - lam) / pMin hN p * p i ≤ (pMin hN p - 1) / pMin hN p * p i :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hp1_pos.le) hpi_pos.le
    have h2 : (pMin hN p - 1) / pMin hN p * p i = p i - p i / pMin hN p := by
      field_simp [hp1_pos.ne']
    have h3 : 1 ≤ p i / pMin hN p := (one_le_div hp1_pos).2 hp1_le_i
    have h4 : pMax hN p - 1 ≤ (1 + lam) * (pMax hN p - 1) :=
      le_mul_of_one_le_left (sub_nonneg.2 (one_lt_pMax hN hp).le) (by linarith)
    linarith
  rw [Real.mul_rpow (div_nonneg hp1_pos.le (sub_nonneg.2 hlam_lt.le))
      (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)] at hpow
  exact hpow.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hc_ge1 hpi_le_N)
    (Real.rpow_le_rpow_of_exponent_le hσ_ge1 hexp_le)
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))

/-- Cutoff gradient scaling bound `d_j ^ p_i * |∇ ζ_j x i| ^ p_i ≤ 2^(2 p_N) (d_j / r_j) ^ p_N`. -/
theorem cutoff_grad_mul_dx_le (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {dj rj : ℝ} (hdj : 0 < dj) (hrj : 0 < rj) (y x : E) (i : Fin N) :
    dj ^ p i * |∇ (anisotropicBoxCutoffFun hN p dj y rj) x i| ^ p i ≤
      (2 : ℝ) ^ (2 * pMax hN p) * (dj ^ pMax hN p / rj ^ pMax hN p) := by
  have hpi_pos : 0 < p i := hp.pos i
  have hgrad := abs_gradient_anisotropicBoxCutoffFun_apply_le (hN := hN) hp hdj y hrj x i
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hgrad hpi_pos.le
  have he1 : (pMax hN p / p i + 1) * p i = pMax hN p + p i := by field_simp [hpi_pos.ne']
  have he2 : (pMax hN p - p i) / p i * p i = pMax hN p - p i := by field_simp [hpi_pos.ne']
  have he3 : pMax hN p / p i * p i = pMax hN p := by field_simp [hpi_pos.ne']
  rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hrj.le _),
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hdj.le _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hdj.le, ← Real.rpow_mul hrj.le,
    he1, he2, he3] at hpow
  have hd_comb : dj ^ p i * dj ^ (pMax hN p - p i) = dj ^ pMax hN p := by
    rw [← Real.rpow_add hdj]; congr 1; ring
  have h2_le : (2 : ℝ) ^ (pMax hN p + p i) ≤ (2 : ℝ) ^ (2 * pMax hN p) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_pMax hN hp.monotone i])
  calc dj ^ p i * |∇ (anisotropicBoxCutoffFun hN p dj y rj) x i| ^ p i
      ≤ dj ^ p i * ((2 : ℝ) ^ (pMax hN p + p i) * dj ^ (pMax hN p - p i) / rj ^ pMax hN p) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hdj.le _)
    _ = (2 : ℝ) ^ (pMax hN p + p i) * (dj ^ pMax hN p / rj ^ pMax hN p) := by
        rw [← hd_comb]; ring
    _ ≤ (2 : ℝ) ^ (2 * pMax hN p) * (dj ^ pMax hN p / rj ^ pMax hN p) :=
        mul_le_mul_of_nonneg_right h2_le (div_nonneg (Real.rpow_nonneg hdj.le _)
          (Real.rpow_nonneg hrj.le _))

end Bounds

end Papers.arxiv_2505_03381

end

