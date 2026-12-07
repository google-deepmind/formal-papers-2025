module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Function.Campanato

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Geometric Convergence and Campanato--Hölder Decay Bridges

Purely real-analytic and measure-theoretic dyadic iteration bridges supporting the interior
Hölder regularity results in Section 3 of `ASTU4-FINAL.tex`
(`arXiv:2508.14736v1`):

1. **Geometric convergence** (`norm_sub_le_of_norm_succ_sub_le`,
   `cauchySeq_of_norm_succ_sub_le`, `exists_limit_of_norm_succ_sub_le`,
   `cauchySeq_of_norm_succ_sub_le_rpow`, `norm_sub_limit_le_of_norm_succ_sub_le_rpow`).
2. **Campanato $L^2$-to-Hölder decay bridges**
   (`setAverage_norm_sub_setAverage_le_of_setAverage_sq_le`,
   `holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay`,
   `holderOnWith_preciseRepresentative_of_dyadic_l2_integral_decay`).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.14736».norm_sub_le_of_norm_succ_sub_le`,
  `Papers.«arxiv-2508.14736».cauchySeq_of_norm_succ_sub_le`,
  `Papers.«arxiv-2508.14736».exists_limit_of_norm_succ_sub_le`,
  `Papers.«arxiv-2508.14736».cauchySeq_of_norm_succ_sub_le_rpow`,
  `Papers.«arxiv-2508.14736».norm_sub_limit_le_of_norm_succ_sub_le_rpow`: geometric step-increment
  convergence and power-rate limits.
- `Papers.«arxiv-2508.14736».setAverage_norm_sub_setAverage_le_of_setAverage_sq_le`,
  `Papers.«arxiv-2508.14736».holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay`,
  `Papers.«arxiv-2508.14736».holderOnWith_preciseRepresentative_of_dyadic_l2_integral_decay`:
  dyadic $L^2$ decay to `HolderOnWith` via Campanato's theorem.

## Source correspondence

- `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
  - Section 3 (`\label{interior holder regularity}`):
    `cauchySeq_of_norm_succ_sub_le_rpow`, `norm_sub_limit_le_of_norm_succ_sub_le_rpow`,
    `holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay`,
    `holderOnWith_preciseRepresentative_of_dyadic_l2_integral_decay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Module Set Topology TauCeti.MeasureTheory
open scoped NNReal

/-! ### 1. Dyadic Bracket Helpers -/

section Helpers

private lemma exists_dyadic_le_lt {r t : ℝ} (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ k : ℕ, r ^ (k + 1) ≤ t ∧ t < r ^ k := by
  let P : ℕ → Prop := fun n ↦ r ^ n ≤ t
  have hP : ∃ n : ℕ, P n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht0 hr1; exact ⟨n, hn.le⟩
  classical
  have hm0 : Nat.find hP ≠ 0 := fun hm ↦ by
    have hs := Nat.find_spec hP; simp only [P] at hs; rw [hm, pow_zero] at hs; linarith
  obtain ⟨k, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨k, ?_, ?_⟩
  · have hs : r ^ (Nat.find hP) ≤ t := Nat.find_spec hP
    rwa [hkm] at hs
  · have hmin : ¬ P k := Nat.find_min hP (hkm ▸ Nat.lt_succ_self k)
    exact not_le.1 hmin

private lemma exists_dyadic_le_le {r t : ℝ} (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, r ^ (k + 1) ≤ t ∧ t ≤ r ^ k := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · exact ⟨0, by simpa using hr1.le, by simp⟩
  · obtain ⟨k, h1, h2⟩ := exists_dyadic_le_lt hr1 ht0 hlt; exact ⟨k, h1, h2.le⟩

end Helpers

/-! ### 2. Geometric Convergence and Campanato $L^2$ Decay Bridges -/

section HolderDecay

/-- Finite telescoping sum bound from geometric step increments `‖a (k + 1) - a k‖ ≤ C * r ^ k`:
for `k ≤ m`, `‖a m - a k‖ ≤ C * r ^ k / (1 - r)`. -/
theorem norm_sub_le_of_norm_succ_sub_le {F : Type*} [NormedAddCommGroup F]
    {a : ℕ → F} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ ≤ C * r ^ k) {k m : ℕ} (hkm : k ≤ m) :
    ‖a m - a k‖ ≤ C * r ^ k / (1 - r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hsum : ‖a (k + d) - a k‖ ≤ ∑ i ∈ Finset.range d, C * r ^ (k + i) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      calc ‖a (k + d + 1) - a k‖
          = ‖(a (k + d + 1) - a (k + d)) + (a (k + d) - a k)‖ := by abel_nf
        _ ≤ ‖a (k + d + 1) - a (k + d)‖ + ‖a (k + d) - a k‖ := norm_add_le _ _
        _ ≤ C * r ^ (k + d) + ∑ i ∈ Finset.range d, C * r ^ (k + i) :=
          add_le_add (hstep (k + d)) ih
        _ = ∑ i ∈ Finset.range d, C * r ^ (k + i) + C * r ^ (k + d) := add_comm _ _
  refine hsum.trans ?_
  calc ∑ i ∈ Finset.range d, C * r ^ (k + i)
      = (C * r ^ k) * ∑ i ∈ Finset.range d, r ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_assoc]
    _ = (C * r ^ k) * ((r ^ d - 1) / (r - 1)) := by rw [geom_sum_eq hr1.ne]
    _ = (C * r ^ k) * ((1 - r ^ d) / (1 - r)) := by
        congr 1; have h1 : r - 1 ≠ 0 := sub_ne_zero.2 hr1.ne
        have h2 : 1 - r ≠ 0 := sub_ne_zero.2 hr1.ne'; field_simp; ring
    _ ≤ (C * r ^ k) * (1 / (1 - r)) := by gcongr; linarith [pow_nonneg hr0 d]
    _ = C * r ^ k / (1 - r) := by ring

/-- Geometric step increments `‖a (k + 1) - a k‖ ≤ C * r ^ k` with `r < 1` yield a Cauchy
sequence. -/
theorem cauchySeq_of_norm_succ_sub_le {F : Type*} [NormedAddCommGroup F]
    {a : ℕ → F} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ ≤ C * r ^ k) : CauchySeq a := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have htend : Tendsto (fun k : ℕ ↦ C * r ^ k / (1 - r)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C).div_const (1 - r)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_of_norm_succ_sub_le hr0 hr1 hC hstep hmn).trans_lt <|
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hm) hC) h1r.le).trans_lt hN
  · rw [dist_eq_norm]
    exact (norm_sub_le_of_norm_succ_sub_le hr0 hr1 hC hstep hnm).trans_lt <|
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hn) hC) h1r.le).trans_lt hN

/-- In a complete normed group, geometric step increments `‖a (k + 1) - a k‖ ≤ C * r ^ k`
imply convergence to a limit `a_lim` with rate `‖a k - a_lim‖ ≤ C * r ^ k / (1 - r)`. -/
theorem exists_limit_of_norm_succ_sub_le {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {a : ℕ → F} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ ≤ C * r ^ k) :
    ∃ a_lim : F, Tendsto a atTop (𝓝 a_lim) ∧ ∀ k : ℕ, ‖a k - a_lim‖ ≤ C * r ^ k / (1 - r) := by
  obtain ⟨a_lim, ha_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_norm_succ_sub_le hr0 hr1 hC hstep)
  refine ⟨a_lim, ha_lim, fun k ↦ ?_⟩
  have hle : ‖a_lim - a k‖ ≤ C * r ^ k / (1 - r) :=
    le_of_tendsto (ha_lim.sub tendsto_const_nhds).norm
      (eventually_atTop.2
        ⟨k, fun _ hm ↦ norm_sub_le_of_norm_succ_sub_le hr0 hr1 hC hstep hm⟩)
  rwa [norm_sub_rev] at hle

/-- Specialization of `cauchySeq_of_norm_succ_sub_le` for Hölder increments
`‖a (k + 1) - a k‖ ≤ C * r ^ (α * k)`. -/
theorem cauchySeq_of_norm_succ_sub_le_rpow {F : Type*} [NormedAddCommGroup F]
    {a : ℕ → F} {C r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα : 0 < α) (hC : 0 ≤ C)
    (hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ ≤ C * r ^ (α * k)) : CauchySeq a :=
  cauchySeq_of_norm_succ_sub_le (by positivity) (Real.rpow_lt_one hr0.le hr1 hα) hC fun k ↦
    (hstep k).trans_eq <| by rw [← Real.rpow_natCast (r ^ α) k, ← Real.rpow_mul hr0.le]

/-- Specialization of `exists_limit_of_norm_succ_sub_le` for Hölder increments
`‖a (k + 1) - a k‖ ≤ C * r ^ (α * k)`. -/
theorem norm_sub_limit_le_of_norm_succ_sub_le_rpow {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {a : ℕ → F} {C r α : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hα : 0 < α)
    (hC : 0 ≤ C) (hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ ≤ C * r ^ (α * k)) :
    ∃ a_lim : F, Tendsto a atTop (𝓝 a_lim) ∧
      ∀ k : ℕ, ‖a k - a_lim‖ ≤ C * r ^ (α * k) / (1 - r ^ α) := by
  obtain ⟨a_lim, ha_lim, hrate⟩ := exists_limit_of_norm_succ_sub_le (by positivity)
    (Real.rpow_lt_one hr0.le hr1 hα) hC fun k ↦ (hstep k).trans_eq <| by
      rw [← Real.rpow_natCast (r ^ α) k, ← Real.rpow_mul hr0.le]
  refine ⟨a_lim, ha_lim, fun k ↦ (hrate k).trans_eq ?_⟩
  rw [← Real.rpow_natCast (r ^ α) k, ← Real.rpow_mul hr0.le]

/-- Mean oscillation on `s ⊆ t` controlled by the $L^2$ average around a constant `a` on `t`. -/
theorem setAverage_norm_sub_setAverage_le_of_setAverage_sq_le
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : X → F} {s t : Set X}
    (hst : s ⊆ t) (hs0 : μ s ≠ 0) (ht : μ t ≠ ⊤)
    (hu : MemLp u 2 (μ.restrict t)) {a : F} {C : ℝ} (hC : 0 ≤ C)
    (hL2 : ⨍ y in t, ‖u y - a‖ ^ 2 ∂μ ≤ C ^ 2) :
    ⨍ y in s, ‖u y - ⨍ z in s, u z ∂μ‖ ∂μ ≤ 2 * (μ.real t / μ.real s) * C := by
  have hs : μ s ≠ ⊤ := ne_top_of_le_ne_top ht (measure_mono hst)
  have hms_pos : 0 < μ.real s := ENNReal.toReal_pos hs0 hs
  have hmt_pos : 0 < μ.real t := ENNReal.toReal_pos (fun h ↦ hs0 (measure_mono_null hst h)) ht
  have hratio_ge1 : 1 ≤ μ.real t / μ.real s := (one_le_div hms_pos).2 (measureReal_mono hst ht)
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hus : IntegrableOn u s μ := hu.integrableOn_of_subset one_le_two hst hs
  let f : X → F := fun y ↦ u y - ⨍ z in s, u z ∂μ
  have hfs_mem : MemLp f 2 (μ.restrict s) :=
    (hu.mono_measure (Measure.restrict_mono hst le_rfl)).sub (memLp_const _)
  have hua2_t := hu.integrableOn_norm_sub_sq_of_subset subset_rfl ht a
  have hsq_mean := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq hs0 hs
    (hfs_mem.integrable one_le_two) (hfs_mem.integrable_norm_pow two_ne_zero)
  have hosc_sq := TauCeti.setIntegral_norm_sub_setAverage_sq_le hs hus (hua2_t.mono_set hst)
  have havg_mono :
      ⨍ y in s, ‖u y - a‖ ^ 2 ∂μ ≤ (μ.real t / μ.real s) * ⨍ y in t, ‖u y - a‖ ^ 2 ∂μ := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    calc (μ.real s)⁻¹ * ∫ y in s, ‖u y - a‖ ^ 2 ∂μ
        ≤ (μ.real s)⁻¹ * ∫ y in t, ‖u y - a‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hua2_t (ae_of_all _ fun _ ↦ by positivity) hst.eventuallySubset)
          (by positivity)
      _ = (μ.real t / μ.real s) * ((μ.real t)⁻¹ * ∫ y in t, ‖u y - a‖ ^ 2 ∂μ) := by field_simp
  have havg_sq : ⨍ y in s, ‖f y‖ ^ 2 ∂μ ≤ 4 * (μ.real t / μ.real s) * C ^ 2 := by
    calc ⨍ y in s, ‖f y‖ ^ 2 ∂μ
        = (μ.real s)⁻¹ * ∫ y in s, ‖f y‖ ^ 2 ∂μ := by rw [setAverage_eq, smul_eq_mul]
      _ ≤ (μ.real s)⁻¹ * (4 * ∫ y in s, ‖u y - a‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hosc_sq (by positivity)
      _ = 4 * ⨍ y in s, ‖u y - a‖ ^ 2 ∂μ := by rw [setAverage_eq, smul_eq_mul]; ring
      _ ≤ 4 * ((μ.real t / μ.real s) * C ^ 2) :=
          mul_le_mul_of_nonneg_left
            (havg_mono.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))) (by norm_num)
      _ = 4 * (μ.real t / μ.real s) * C ^ 2 := by ring
  have hsq_final : (⨍ y in s, ‖f y‖ ∂μ) ^ 2 ≤ (2 * (μ.real t / μ.real s) * C) ^ 2 := by
    have hD : μ.real t / μ.real s ≤ (μ.real t / μ.real s) ^ 2 := by nlinarith
    calc (⨍ y in s, ‖f y‖ ∂μ) ^ 2 ≤ ⨍ y in s, ‖f y‖ ^ 2 ∂μ := hsq_mean
      _ ≤ 4 * (μ.real t / μ.real s) * C ^ 2 := havg_sq
      _ ≤ 4 * (μ.real t / μ.real s) ^ 2 * C ^ 2 := by gcongr
      _ = (2 * (μ.real t / μ.real s) * C) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_final

/-- **Campanato--Hölder bridge from dyadic $L^2$ averages**:
if `u` has $L^2$ decay `⨍_{B_{R₀ r^k}(x)} ‖u - a_k‖² ≤ (M r^{α k})²` around every `x ∈ S`, then
its precise representative is `α`-Hölder continuous on `S`. -/
theorem holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {S : Set E} {r R₀ M B : ℝ} {α : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀) (hα : 0 < α) (hM : 0 ≤ M)
    (hu : ∀ x ∈ S, MemLp u 2 (μ.restrict (closedBall x R₀)))
    (havg : ∀ x ∈ S, ‖⨍ y in closedBall x R₀, u y ∂μ‖ ≤ B)
    (hdecay : ∀ x ∈ S, ∀ k : ℕ, ∃ a : F,
      ⨍ y in ball x (R₀ * r ^ k), ‖u y - a‖ ^ 2 ∂μ ≤ (M * (r ^ k) ^ (α : ℝ)) ^ 2) :
    HolderOnWith (Real.toNNReal (2 * 2 ^ (α : ℝ) *
      (2 ^ finrank ℝ E / (1 - 2 ^ (-(α : ℝ))) *
        (2 * (r⁻¹) ^ finrank ℝ E * (r⁻¹) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * M) +
        B * R₀ ^ (-(α : ℝ))))) α
      (preciseRepresentative μ u) S := by
  have hα' : (0 : ℝ) < α := hα
  refine holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    hα hR₀ (fun x hx ↦
      have : IsFiniteMeasure (μ.restrict (closedBall x R₀)) :=
        isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
      (hu x hx).integrable one_le_two) ?_ havg
  intro x hx ρ hρ hρR₀
  obtain ⟨k, hkm1, hkm2⟩ := exists_dyadic_le_le hr1 (div_pos hρ hR₀) ((div_le_one hR₀).2 hρR₀)
  let rk : ℝ := R₀ * r ^ k
  have hrk_pos : 0 < rk := mul_pos hR₀ (pow_pos hr0 k)
  have hρ_le_rk : ρ ≤ rk := by
    have h := (div_le_iff₀ hR₀).1 hkm2; rwa [mul_comm] at h
  have hrk_le_R₀ : rk ≤ R₀ := mul_le_of_le_one_right hR₀.le (pow_le_one₀ hr0.le hr1.le)
  have h1 : R₀ * r ^ (k + 1) ≤ ρ := by
    have h := (le_div_iff₀ hR₀).1 hkm1; rwa [mul_comm] at h
  have hrk_le_inv_ρ : rk ≤ r⁻¹ * ρ := by
    calc rk = r⁻¹ * (R₀ * r ^ (k + 1)) := by dsimp only [rk]; rw [pow_succ]; field_simp
      _ ≤ r⁻¹ * ρ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨a, ha⟩ := hdecay x hx k
  have ha_closed : ⨍ y in closedBall x rk, ‖u y - a‖ ^ 2 ∂μ ≤ (M * (r ^ k) ^ (α : ℝ)) ^ 2 := by
    rwa [Measure.restrict_congr_set
      (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x rk hrk_pos.ne')]
  have h_mean := setAverage_norm_sub_setAverage_le_of_setAverage_sq_le
    (closedBall_subset_closedBall hρ_le_rk) (measure_closedBall_pos μ x hρ).ne'
    measure_closedBall_lt_top.ne
    ((hu x hx).mono_measure
      (Measure.restrict_mono (closedBall_subset_closedBall hrk_le_R₀) le_rfl))
    (mul_nonneg hM (Real.rpow_nonneg (by positivity) _)) ha_closed
  have hvol_div := μ.addHaar_real_closedBall_div_le x x hρ hrk_pos.le hrk_le_inv_ρ
  have hrk_pow_le : (r ^ k) ^ (α : ℝ) ≤ (r⁻¹) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * ρ ^ (α : ℝ) := by
    have hbase : r ^ k ≤ r⁻¹ * R₀⁻¹ * ρ := by
      calc r ^ k = r⁻¹ * R₀⁻¹ * (R₀ * r ^ (k + 1)) := by rw [pow_succ]; field_simp
        _ ≤ r⁻¹ * R₀⁻¹ * ρ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (r ^ k) ^ (α : ℝ) ≤ (r⁻¹ * R₀⁻¹ * ρ) ^ (α : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase hα'.le
      _ = (r⁻¹) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * ρ ^ (α : ℝ) := by
          rw [Real.mul_rpow (by positivity) hρ.le, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hR₀.le, Real.rpow_neg hR₀.le]
  calc ⨍ y in closedBall x ρ, ‖u y - ⨍ z in closedBall x ρ, u z ∂μ‖ ∂μ
      ≤ 2 * (μ.real (closedBall x rk) / μ.real (closedBall x ρ)) * (M * (r ^ k) ^ (α : ℝ)) :=
        h_mean
    _ ≤ 2 * (r⁻¹) ^ finrank ℝ E * (M * ((r⁻¹) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * ρ ^ (α : ℝ))) := by
        gcongr
    _ = 2 * (r⁻¹) ^ finrank ℝ E * (r⁻¹) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * M * ρ ^ (α : ℝ) := by
        ring

/-- Integral-decay form of `holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay`. -/
theorem holderOnWith_preciseRepresentative_of_dyadic_l2_integral_decay
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {S : Set E} {r R₀ M B : ℝ} {α : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀) (hα : 0 < α) (hM : 0 ≤ M)
    (hu : ∀ x ∈ S, MemLp u 2 (μ.restrict (closedBall x R₀)))
    (havg : ∀ x ∈ S, ‖⨍ y in closedBall x R₀, u y ∂μ‖ ≤ B)
    (hdecay : ∀ x ∈ S, ∀ k : ℕ, ∃ a : F,
      ∫ y in ball x (R₀ * r ^ k), ‖u y - a‖ ^ 2 ∂μ ≤
        M ^ 2 * μ.real (ball (0 : E) 1) * (R₀ * r ^ k) ^ (finrank ℝ E + 2 * (α : ℝ))) :
    HolderOnWith (Real.toNNReal (2 * 2 ^ (α : ℝ) *
      (2 ^ finrank ℝ E / (1 - 2 ^ (-(α : ℝ))) *
        (2 * (r⁻¹) ^ finrank ℝ E * (r⁻¹) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) *
          (M * R₀ ^ (α : ℝ))) +
        B * R₀ ^ (-(α : ℝ))))) α
      (preciseRepresentative μ u) S := by
  refine holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay
    hr0 hr1 hR₀ hα (mul_nonneg hM (Real.rpow_nonneg hR₀.le _)) hu havg fun x hx k ↦ ?_
  obtain ⟨a, ha⟩ := hdecay x hx k
  refine ⟨a, ?_⟩
  let rk : ℝ := R₀ * r ^ k
  have hrk_pos : 0 < rk := mul_pos hR₀ (pow_pos hr0 k)
  have hvol_ball : μ.real (ball x rk) = rk ^ finrank ℝ E * μ.real (ball (0 : E) 1) :=
    μ.addHaar_real_ball_of_pos x hrk_pos
  have hvol_pos : 0 < μ.real (ball x rk) := Metric.measureReal_ball_pos μ x hrk_pos
  have hsplit : rk ^ (finrank ℝ E + 2 * (α : ℝ)) =
      rk ^ finrank ℝ E * (R₀ ^ (α : ℝ) * (r ^ k) ^ (α : ℝ)) ^ 2 := by
    rw [Real.rpow_add hrk_pos, Real.rpow_natCast, mul_comm (2 : ℝ),
      Real.rpow_mul hrk_pos.le, Real.rpow_two, Real.mul_rpow hR₀.le (by positivity)]
  rw [setAverage_eq, smul_eq_mul]
  calc (μ.real (ball x rk))⁻¹ * ∫ y in ball x rk, ‖u y - a‖ ^ 2 ∂μ
      ≤ (μ.real (ball x rk))⁻¹ * (M ^ 2 * μ.real (ball (0 : E) 1) *
          rk ^ (finrank ℝ E + 2 * (α : ℝ))) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = (μ.real (ball x rk))⁻¹ * (μ.real (ball x rk) *
          (M * R₀ ^ (α : ℝ) * (r ^ k) ^ (α : ℝ)) ^ 2) := by rw [hsplit, hvol_ball]; ring
    _ = (M * R₀ ^ (α : ℝ) * (r ^ k) ^ (α : ℝ)) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]

end HolderDecay

end Papers.arxiv_2508_14736

end
