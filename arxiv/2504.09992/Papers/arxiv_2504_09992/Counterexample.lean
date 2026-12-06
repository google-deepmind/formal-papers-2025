module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09992.Defs

import Papers.arxiv_2504_09992.Sufficiency
import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry

/-!
# Counterexample Showing Section 2.1 Requires Doubling

Constructs an explicit disk weight $\omega$ on $\mathbb{D} = \mathrm{ball}(0, 1)$ at
$p = p' = 2$, $\alpha = 1$ demonstrating that without a doubling hypothesis on $\omega$, the
unconditional shifted-box Carleson bound from `Necessity.lean` does not imply finiteness of the
same-box characteristic $[\omega]_{2,1}$ (`hardyKernelWeightChar 2 2 1 ω < ∞`).

## Main declarations

* `exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top` (in
  `Papers.arxiv_2504_09992`): constructs $\omega$ with `IsDiskWeight ω` and
  `IsDiskWeight (dualDiskWeight 2 ω)` such that for every integer shift $d \ge 3$ and threshold
  $\theta_0 \in (0, 1 / (2d)]$, the shifted-box supremum
  $\sup_{a, 0 < |I| \le \theta_0} |Q_{I + d|I|}|_\omega |Q_I|_{\omega^{-1}} / |Q_I|$ is finite,
  yet $[\omega]_{2,1} = \infty$.

## Source correspondence

* Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy
  kernels*, `arXiv:2504.09992v1`: Section 2.1 (`main.tex`, lines 389–393). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09992

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

private noncomputable def ceBoxLen (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (4 * k + 12)
private noncomputable def ceBoxStart (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
private noncomputable def ceSquare (k : ℕ) : Set ℂ :=
  carlesonSquare (ceBoxStart k) (ceBoxLen k)
private noncomputable def ceTopSet (k : ℕ) : Set ℂ :=
  carlesonTopHalf (1 / 2) (ceBoxStart k) (ceBoxLen k)
private noncomputable def ceBotSet (k : ℕ) : Set ℂ :=
  carlesonBottomHalf (ceBoxStart k) (ceBoxLen k)

private lemma ceBoxLen_pos (k : ℕ) : 0 < ceBoxLen k := by dsimp [ceBoxLen]; positivity
private lemma ceBoxLen_le_one (k : ℕ) : ceBoxLen k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
private lemma ceBoxLen_le_quarter (k : ℕ) : ceBoxLen k ≤ 1 / 4 := by
  dsimp [ceBoxLen]
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ 4 * k + 12)).trans_eq
    (by norm_num)
private lemma measurableSet_ceTopSet (k : ℕ) : MeasurableSet (ceTopSet k) :=
  measurableSet_carlesonTopHalf
private lemma measurableSet_ceBotSet (k : ℕ) : MeasurableSet (ceBotSet k) :=
  measurableSet_carlesonBottomHalf
private lemma ceTopSet_subset_ceSquare (k : ℕ) : ceTopSet k ⊆ ceSquare k :=
  carlesonTopHalf_subset_carlesonSquare
private lemma ceBotSet_subset_ceSquare (k : ℕ) : ceBotSet k ⊆ ceSquare k :=
  carlesonBottomHalf_subset_carlesonSquare
private lemma disjoint_ceBotSet_ceTopSet (k : ℕ) : Disjoint (ceBotSet k) (ceTopSet k) :=
  disjoint_carlesonBottomHalf_carlesonTopHalf_half (ceBoxStart k) (ceBoxLen k)

private lemma ceBoxLen_rpow_half_le_sq_start (k : ℕ) :
    (ceBoxLen k) ^ (1 / 2 : ℝ) ≤ (ceBoxStart k) ^ 2 := by
  have hle4 : ceBoxLen k ≤ (ceBoxStart k) ^ 4 := by
    dsimp [ceBoxLen, ceBoxStart]; rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  calc (ceBoxLen k) ^ (1 / 2 : ℝ)
      ≤ ((ceBoxStart k) ^ 4) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (ceBoxLen_pos k).le hle4 (by norm_num)
    _ = (ceBoxStart k) ^ 2 := by
        rw [← Real.rpow_natCast (ceBoxStart k) 4, ← Real.rpow_natCast (ceBoxStart k) 2,
          ← Real.rpow_mul (by dsimp [ceBoxStart]; positivity)]
        congr 1; norm_num

private lemma ceBoxStart_gap {i j : ℕ} (hij : i < j) :
    ceBoxStart j + ceBoxLen j + (1 / 4) * ceBoxStart i ≤ ceBoxStart i := by
  dsimp [ceBoxStart, ceBoxLen]
  have hj1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ (i + 2) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hj3 : (2 : ℝ)⁻¹ ^ (4 * j + 12) ≤ (2 : ℝ)⁻¹ ^ (i + 3) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h2 : (2 : ℝ)⁻¹ ^ (i + 2) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (i + 1) := by
    rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]; ring
  have h3 : (2 : ℝ)⁻¹ ^ (i + 3) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (i + 1) := by
    rw [show i + 3 = (i + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

private lemma ceBoxStart_bounds (k : ℕ) :
    0 < ceBoxStart k ∧ ceBoxStart k + ceBoxLen k < 3 / 4 := by
  refine ⟨by dsimp [ceBoxStart]; positivity, ?_⟩
  dsimp [ceBoxStart, ceBoxLen]
  have h1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ (1 : ℕ) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h2 : (2 : ℝ)⁻¹ ^ (4 * k + 12) ≤ (2 : ℝ)⁻¹ ^ (12 : ℕ) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  norm_num at h1 h2; linarith

private lemma ceSquare_arc_sep {k m : ℕ} (hkm : k ≠ m) {z w : ℂ}
    (hz : z ∈ ceSquare k) (hw : w ∈ ceSquare m) :
    ∃ (sz sw : ℝ), 0 < sz ∧ sz < 3 / 4 ∧ 0 < sw ∧ sw < 3 / 4 ∧
      argProj z = Complex.exp (2 * Real.pi * I * sz) ∧
      argProj w = Complex.exp (2 * Real.pi * I * sw) ∧
      (1 / 4) * ceBoxStart (min k m) ≤ |sz - sw| := by
  obtain ⟨sz, hsz, hze⟩ := mem_circleArc_iff.mp hz.2.1
  obtain ⟨sw, hsw, hwe⟩ := mem_circleArc_iff.mp hw.2.1
  refine ⟨sz, sw, lt_of_lt_of_le (ceBoxStart_bounds k).1 hsz.1,
    lt_trans hsz.2 (ceBoxStart_bounds k).2,
    lt_of_lt_of_le (ceBoxStart_bounds m).1 hsw.1,
    lt_trans hsw.2 (ceBoxStart_bounds m).2, hze, hwe, ?_⟩
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hpos : 0 < ceBoxStart k := by dsimp [ceBoxStart]; positivity
    have hgap := ceBoxStart_gap hlt
    rw [Nat.min_eq_left hlt.le, abs_of_pos (by linarith [hsz.1, hsw.2])]
    linarith [hsz.1, hsw.2]
  · have hpos : 0 < ceBoxStart m := by dsimp [ceBoxStart]; positivity
    have hgap := ceBoxStart_gap hgt
    rw [Nat.min_eq_right hgt.le, abs_of_neg (by linarith [hsw.1, hsz.2])]
    linarith [hsw.1, hsz.2]

private lemma pairwiseDisjoint_ceSquare : Pairwise (Function.onFun Disjoint ceSquare) := by
  refine fun k m hkm ↦ Set.disjoint_left.mpr fun z hzk hzm ↦ ?_
  obtain ⟨sz, sw, hsz0, hsz1, hsw0, hsw1, hze, hwe, hsep⟩ := ceSquare_arc_sep hkm hzk hzm
  obtain ⟨n, hn⟩ := exp_two_pi_I_eq_iff.mp (hze.symm.trans hwe)
  have hpos : 0 < (1 / 4) * ceBoxStart (min k m) := by dsimp [ceBoxStart]; positivity
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos_n
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      linarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hpos_n
      linarith
  rw [hn0, Int.cast_zero, add_zero] at hn
  subst hn; simp at hsep; linarith

private lemma pairwiseDisjoint_ceTopSet : Pairwise (Function.onFun Disjoint ceTopSet) :=
  fun _ _ hkm ↦ (pairwiseDisjoint_ceSquare hkm).mono
    (ceTopSet_subset_ceSquare _) (ceTopSet_subset_ceSquare _)

private lemma pairwiseDisjoint_ceBotSet : Pairwise (Function.onFun Disjoint ceBotSet) :=
  fun _ _ hkm ↦ (pairwiseDisjoint_ceSquare hkm).mono
    (ceBotSet_subset_ceSquare _) (ceBotSet_subset_ceSquare _)

private noncomputable def ceWeight (z : ℂ) : ℝ :=
  1 + ∑' k : ℕ,
    ((ceTopSet k).indicator (fun _ ↦ (ceBoxLen k) ^ (-(3 / 2 : ℝ)) - 1) z +
     (ceBotSet k).indicator (fun _ ↦ (ceBoxLen k) ^ (3 / 2 : ℝ) - 1) z)

private lemma ceWeight_eq_of_mem_top {k : ℕ} {z : ℂ} (hz : z ∈ ceTopSet k) :
    ceWeight z = (ceBoxLen k) ^ (-(3 / 2 : ℝ)) := by
  dsimp [ceWeight]
  rw [tsum_eq_single k (fun m hmk ↦ by
    have h1 : z ∉ ceTopSet m := Set.disjoint_left.mp (pairwiseDisjoint_ceTopSet hmk.symm) hz
    have h2 : z ∉ ceBotSet m := Set.disjoint_left.mp
      ((pairwiseDisjoint_ceSquare hmk.symm).mono (ceTopSet_subset_ceSquare k)
        (ceBotSet_subset_ceSquare m)) hz
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2])]
  have hnb : z ∉ ceBotSet k :=
    Set.disjoint_left.mp (disjoint_ceBotSet_ceTopSet k).symm hz
  rw [Set.indicator_of_mem hz, Set.indicator_of_notMem hnb]; ring

private lemma ceWeight_eq_of_mem_bot {k : ℕ} {z : ℂ} (hz : z ∈ ceBotSet k) :
    ceWeight z = (ceBoxLen k) ^ (3 / 2 : ℝ) := by
  dsimp [ceWeight]
  rw [tsum_eq_single k (fun m hmk ↦ by
    have h1 : z ∉ ceTopSet m := Set.disjoint_left.mp
      ((pairwiseDisjoint_ceSquare hmk.symm).mono (ceBotSet_subset_ceSquare k)
        (ceTopSet_subset_ceSquare m)) hz
    have h2 : z ∉ ceBotSet m := Set.disjoint_left.mp (pairwiseDisjoint_ceBotSet hmk.symm) hz
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2])]
  have hnt : z ∉ ceTopSet k :=
    Set.disjoint_left.mp (disjoint_ceBotSet_ceTopSet k) hz
  rw [Set.indicator_of_notMem hnt, Set.indicator_of_mem hz]; ring

private lemma ceWeight_eq_one_of_notMem {z : ℂ}
    (hnt : ∀ k : ℕ, z ∉ ceTopSet k) (hnb : ∀ k : ℕ, z ∉ ceBotSet k) :
    ceWeight z = 1 := by
  dsimp [ceWeight]
  simp [Set.indicator_of_notMem (hnt _), Set.indicator_of_notMem (hnb _)]

private lemma ceWeight_pos (z : ℂ) : 0 < ceWeight z := by
  by_cases ht : ∃ k : ℕ, z ∈ ceTopSet k
  · obtain ⟨k, hk⟩ := ht; rw [ceWeight_eq_of_mem_top hk]
    exact Real.rpow_pos_of_pos (ceBoxLen_pos k) _
  · by_cases hb : ∃ k : ℕ, z ∈ ceBotSet k
    · obtain ⟨k, hk⟩ := hb; rw [ceWeight_eq_of_mem_bot hk]
      exact Real.rpow_pos_of_pos (ceBoxLen_pos k) _
    · push Not at ht hb; rw [ceWeight_eq_one_of_notMem ht hb]; exact zero_lt_one

private lemma measurable_ceWeight : Measurable ceWeight := by
  let S : ℕ → ℂ → ℝ := fun N z ↦ 1 + ∑ k ∈ Finset.range N,
    ((ceTopSet k).indicator (fun _ ↦ (ceBoxLen k) ^ (-(3 / 2 : ℝ)) - 1) z +
     (ceBotSet k).indicator (fun _ ↦ (ceBoxLen k) ^ (3 / 2 : ℝ) - 1) z)
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator (measurableSet_ceTopSet k)).add
        (measurable_const.indicator (measurableSet_ceBotSet k)))
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun z ↦ ?_)
  by_cases ht : ∃ k : ℕ, z ∈ ceTopSet k
  · obtain ⟨k, hk⟩ := ht
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
    dsimp [S]; rw [ceWeight_eq_of_mem_top hk, Finset.sum_eq_single k]
    · have hnb : z ∉ ceBotSet k := Set.disjoint_left.mp (disjoint_ceBotSet_ceTopSet k).symm hk
      simp [hk, hnb]
    · intro m _ hmk
      have h1 : z ∉ ceTopSet m := Set.disjoint_left.mp (pairwiseDisjoint_ceTopSet hmk.symm) hk
      have h2 : z ∉ ceBotSet m := Set.disjoint_left.mp
        ((pairwiseDisjoint_ceSquare hmk.symm).mono (ceTopSet_subset_ceSquare k)
          (ceBotSet_subset_ceSquare m)) hk
      simp [h1, h2]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · by_cases hb : ∃ k : ℕ, z ∈ ceBotSet k
    · obtain ⟨k, hk⟩ := hb
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
      dsimp [S]; rw [ceWeight_eq_of_mem_bot hk, Finset.sum_eq_single k]
      · have hnt : z ∉ ceTopSet k := Set.disjoint_left.mp (disjoint_ceBotSet_ceTopSet k) hk
        simp [hk, hnt]
      · intro m _ hmk
        have h1 : z ∉ ceTopSet m := Set.disjoint_left.mp
          ((pairwiseDisjoint_ceSquare hmk.symm).mono (ceBotSet_subset_ceSquare k)
            (ceTopSet_subset_ceSquare m)) hk
        have h2 : z ∉ ceBotSet m := Set.disjoint_left.mp (pairwiseDisjoint_ceBotSet hmk.symm) hk
        simp [h1, h2]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · push Not at ht hb
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      dsimp [S]; rw [ceWeight_eq_one_of_notMem ht hb]; simp [ht _, hb _]

private lemma lintegral_ceIndicator_lt_top (E : ℕ → Set ℂ) (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_sub : ∀ k, E k ⊆ ceSquare k) :
    ∫⁻ z, (1 + ∑' k : ℕ, (E k).indicator
      (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z) ∂diskArea < ∞ := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k ↦ (measurable_const.indicator (hE_meas k)).aemeasurable]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
  have hterm : ∀ k : ℕ,
      (∫⁻ z, (E k).indicator
        (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z ∂diskArea) ≤
      ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ (2 : ℝ)) ^ (k + 3)) := fun k ↦ by
    rw [lintegral_indicator_const (hE_meas k)]
    have hE_le : diskArea (E k) ≤ ENNReal.ofReal (2 * (ceBoxLen k) ^ 2) := by
      obtain ⟨_, hhi⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le
        (a := ceBoxStart k) (ceBoxLen_pos k).le (ceBoxLen_le_one k)
      refine (measure_mono (hE_sub k)).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea _)]
      exact ENNReal.ofReal_le_ofReal hhi
    calc ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))) * diskArea (E k)
        ≤ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))) *
            ENNReal.ofReal (2 * (ceBoxLen k) ^ 2) := mul_le_mul_right hE_le _
      _ = ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ (2 : ℝ)) ^ (k + 3)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ceBoxLen_pos k).le _)]
            congr 1; dsimp [ceBoxLen]
            rw [← Real.rpow_natCast (2 : ℝ)⁻¹ (4 * k + 12), ← Real.rpow_natCast _ 2,
              ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (2 : ℝ)) (k + 3),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity),
              ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.rpow_add (by positivity)]
            congr 2; push_cast; ring
  refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)]
  · exact ENNReal.ofReal_lt_top
  · exact ((summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num))).comp_injective
      (add_left_injective 3)).mul_left 2

private lemma isDiskWeight_ceWeight : IsDiskWeight ceWeight := by
  have hdom : ∀ z : ℂ, ENNReal.ofReal (ceWeight z) ≤
      1 + ∑' k : ℕ, (ceTopSet k).indicator
        (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z := fun z ↦ by
    by_cases ht : ∃ k : ℕ, z ∈ ceTopSet k
    · obtain ⟨k, hk⟩ := ht; rw [ceWeight_eq_of_mem_top hk]
      refine le_add_of_le_right ?_
      rw [← Set.indicator_of_mem hk (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))))]
      exact le_tsum (f := fun m ↦ (ceTopSet m).indicator
        (fun _ ↦ ENNReal.ofReal ((ceBoxLen m) ^ (-(3 / 2 : ℝ)))) z) k
    · by_cases hb : ∃ k : ℕ, z ∈ ceBotSet k
      · obtain ⟨k, hk⟩ := hb; rw [ceWeight_eq_of_mem_bot hk]
        exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (ceBoxLen_pos k).le
          (ceBoxLen_le_one k) (by positivity))).trans (ENNReal.ofReal_one ▸ le_self_add)
      · push Not at ht hb; rw [ceWeight_eq_one_of_notMem ht hb, ENNReal.ofReal_one]
        exact le_self_add
  exact isDiskWeight_iff.mpr ⟨measurable_ceWeight, fun z _ ↦ ceWeight_pos z,
    ⟨measurable_ceWeight.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun z ↦ (ceWeight_pos z).le)).mpr
      ((lintegral_mono hdom).trans_lt (lintegral_ceIndicator_lt_top ceTopSet
        measurableSet_ceTopSet ceTopSet_subset_ceSquare))⟩⟩

private lemma dualDiskWeight_two_ceWeight_eq (z : ℂ) :
    dualDiskWeight 2 ceWeight z = (ceWeight z)⁻¹ := by
  rw [dualDiskWeight_def, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma integrable_dualDiskWeight_two_ceWeight :
    Integrable (dualDiskWeight 2 ceWeight) diskArea := by
  have hmeas : Measurable (dualDiskWeight 2 ceWeight) :=
    measurable_dualDiskWeight measurable_ceWeight
  have hdom : ∀ z : ℂ, ENNReal.ofReal (dualDiskWeight 2 ceWeight z) ≤
      1 + ∑' k : ℕ, (ceBotSet k).indicator
        (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z := fun z ↦ by
    rw [dualDiskWeight_two_ceWeight_eq]
    by_cases hb : ∃ k : ℕ, z ∈ ceBotSet k
    · obtain ⟨k, hk⟩ := hb
      rw [ceWeight_eq_of_mem_bot hk, ← Real.rpow_neg (ceBoxLen_pos k).le]
      refine le_add_of_le_right ?_
      rw [← Set.indicator_of_mem hk (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))))]
      exact le_tsum (f := fun m ↦ (ceBotSet m).indicator
        (fun _ ↦ ENNReal.ofReal ((ceBoxLen m) ^ (-(3 / 2 : ℝ)))) z) k
    · by_cases ht : ∃ k : ℕ, z ∈ ceTopSet k
      · obtain ⟨k, hk⟩ := ht
        rw [ceWeight_eq_of_mem_top hk, ← Real.rpow_neg (ceBoxLen_pos k).le, neg_neg]
        exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (ceBoxLen_pos k).le
          (ceBoxLen_le_one k) (by positivity))).trans (ENNReal.ofReal_one ▸ le_self_add)
      · push Not at ht hb; rw [ceWeight_eq_one_of_notMem ht hb, inv_one, ENNReal.ofReal_one]
        exact le_self_add
  exact ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun z ↦ by
      rw [dualDiskWeight_two_ceWeight_eq]; exact inv_nonneg.mpr (ceWeight_pos z).le)).mpr
    ((lintegral_mono hdom).trans_lt (lintegral_ceIndicator_lt_top ceBotSet
      measurableSet_ceBotSet ceBotSet_subset_ceSquare))⟩

private lemma shiftedBox_not_same_ceSquare {d : ℕ} (hd : 3 ≤ d) {a len : ℝ}
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / (2 * (d : ℝ))) {k : ℕ}
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ carlesonSquare (a + (d : ℝ) * len) len)
    (hz₂ : z₂ ∈ carlesonSquare a len) (hz₁_top : z₁ ∈ ceTopSet k) :
    z₂ ∉ ceSquare k := by
  intro hz₂_sq
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlen_sixth : len ≤ 1 / 6 := hlen_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hlk_lt : ceBoxLen k < 2 * len := by
    have h1 := hz₁.2.2; have h2 := hz₁_top.2.2.1; linarith
  obtain ⟨t₁, ht₁, hz₁_exp⟩ := mem_circleArc_iff.mp hz₁.2.1
  obtain ⟨t₂, ht₂, hz₂_exp⟩ := mem_circleArc_iff.mp hz₂.2.1
  obtain ⟨s₁, hs₁, hs₁_exp⟩ := mem_circleArc_iff.mp (ceTopSet_subset_ceSquare k hz₁_top).2.1
  obtain ⟨s₂, hs₂, hs₂_exp⟩ := mem_circleArc_iff.mp hz₂_sq.2.1
  have hexp : Complex.exp (2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    rw [show 2 * (Real.pi : ℂ) * I * ((s₁ - s₂ : ℝ) : ℂ) =
        2 * Real.pi * I * s₁ - 2 * Real.pi * I * s₂ by push_cast; ring,
      show 2 * (Real.pi : ℂ) * I * ((t₁ - t₂ : ℝ) : ℂ) =
        2 * Real.pi * I * t₁ - 2 * Real.pi * I * t₂ by push_cast; ring,
      Complex.exp_sub, Complex.exp_sub, ← hs₁_exp, ← hs₂_exp, hz₁_exp, hz₂_exp]
  obtain ⟨m, hm⟩ := exp_two_pi_I_eq_iff.mp hexp
  have hdiff_lo : 2 * len < t₁ - t₂ := by nlinarith [ht₁.1, ht₂.2]
  have hdiff_hi : t₁ - t₂ < 3 / 4 := by
    have hdl : (d : ℝ) * len ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hlen_hi
      linarith
    linarith [ht₁.2, ht₂.1]
  have hs_diff : |s₁ - s₂| ≤ ceBoxLen k := abs_le.mpr ⟨by linarith [hs₁.1, hs₂.2],
    by linarith [hs₁.2, hs₂.1]⟩
  rcases le_or_gt 0 m with hm0 | hm_neg
  · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have : 2 * len < s₁ - s₂ := by linarith
    linarith [le_abs_self (s₁ - s₂)]
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
    have : s₁ - s₂ < -(1 / 4) := by linarith
    have : 1 / 4 < |s₁ - s₂| := by linarith [neg_le_abs (s₁ - s₂)]
    linarith [ceBoxLen_le_quarter k]

private lemma shiftedBox_ceStart_le {d : ℕ} (hd : 3 ≤ d) {a len : ℝ}
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / (2 * (d : ℝ))) {k m : ℕ} (hkm : k ≠ m)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ carlesonSquare (a + (d : ℝ) * len) len)
    (hz₂ : z₂ ∈ carlesonSquare a len) (hz₁_sq : z₁ ∈ ceSquare k) (hz₂_sq : z₂ ∈ ceSquare m) :
    ceBoxStart (min k m) ≤ 4 * ((d : ℝ) + 1) * len := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨t₁, ht₁, hz₁_exp⟩ := mem_circleArc_iff.mp hz₁.2.1
  obtain ⟨t₂, ht₂, hz₂_exp⟩ := mem_circleArc_iff.mp hz₂.2.1
  obtain ⟨s₁, s₂, hs₁0, hs₁1, hs₂0, hs₂1, hs₁_exp, hs₂_exp, hsep⟩ :=
    ceSquare_arc_sep hkm hz₁_sq hz₂_sq
  have hexp : Complex.exp (2 * Real.pi * I * ((s₁ - s₂ : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    rw [show 2 * (Real.pi : ℂ) * I * ((s₁ - s₂ : ℝ) : ℂ) =
        2 * Real.pi * I * s₁ - 2 * Real.pi * I * s₂ by push_cast; ring,
      show 2 * (Real.pi : ℂ) * I * ((t₁ - t₂ : ℝ) : ℂ) =
        2 * Real.pi * I * t₁ - 2 * Real.pi * I * t₂ by push_cast; ring,
      Complex.exp_sub, Complex.exp_sub, ← hs₁_exp, ← hs₂_exp, hz₁_exp, hz₂_exp]
  obtain ⟨n, hn⟩ := exp_two_pi_I_eq_iff.mp hexp
  have htdiff_pos : 0 < t₁ - t₂ := by nlinarith [ht₁.1, ht₂.2]
  have htdiff_le : t₁ - t₂ ≤ ((d : ℝ) + 1) * len := by nlinarith [ht₁.2, ht₂.1]
  have hsdiff_lt : s₁ - s₂ < 3 / 4 := by linarith
  have hsdiff_gt : -(3 / 4) < s₁ - s₂ := by linarith
  have hdl1 : ((d : ℝ) + 1) * len ≤ 3 / 4 := by
    have hdl := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hlen_hi
    nlinarith
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hn_neg) with hn_m1 | hn_le_m2
    · rw [hn_m1] at hn; push_cast at hn
      have h14 : 1 / 4 < t₁ - t₂ := by linarith
      have hst : (1 / 4) * ceBoxStart (min k m) ≤ 1 / 4 := by
        have : ceBoxStart (min k m) ≤ 1 / 2 := by
          dsimp [ceBoxStart]
          exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
            (by omega : 1 ≤ min k m + 1)).trans_eq (by norm_num)
        linarith
      linarith
    · have : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
      linarith
  · rw [Int.cast_zero, add_zero] at hn
    rw [hn, abs_of_pos htdiff_pos] at hsep
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hn_pos
    linarith

private lemma tsum_ceBoxStart_sq_le (R : ℝ) (hR : 0 < R) :
    (∑' k : ℕ, if ceBoxStart k ≤ R then ENNReal.ofReal (2 * (ceBoxStart k) ^ 2) else 0) ≤
      ENNReal.ofReal (3 * R ^ 2) := by
  by_cases hex : ∃ k : ℕ, ceBoxStart k ≤ R
  · classical
    obtain ⟨k₀, hk₀, hlt_k₀⟩ : ∃ k₀, ceBoxStart k₀ ≤ R ∧ ∀ k < k₀, ¬ ceBoxStart k ≤ R :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
    have hshift : (∑' k : ℕ,
        if ceBoxStart k ≤ R then ENNReal.ofReal (2 * (ceBoxStart k) ^ 2) else 0) =
        ∑' m : ℕ, if ceBoxStart (k₀ + m) ≤ R then
          ENNReal.ofReal (2 * (ceBoxStart (k₀ + m)) ^ 2) else 0 := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ k₀ + m.1)
        (fun a b h ↦ Subtype.ext (add_left_cancel h)) (fun k hk ↦ ?_) (fun _ ↦ rfl)
      have hge : k₀ ≤ k := not_lt.mp fun hlt ↦
        hk (ite_eq_right_iff.mpr fun hle ↦ (hlt_k₀ k hlt hle).elim)
      refine ⟨⟨k - k₀, fun h0 ↦ hk ?_⟩, Nat.add_sub_of_le hge⟩
      dsimp only at h0 ⊢; rwa [Nat.add_sub_of_le hge] at h0
    rw [hshift]
    have hterm : ∀ m : ℕ,
        (if ceBoxStart (k₀ + m) ≤ R then ENNReal.ofReal (2 * (ceBoxStart (k₀ + m)) ^ 2) else 0) ≤
        ENNReal.ofReal (2 * R ^ 2 * ((1 / 4 : ℝ) ^ m)) := fun m ↦ by
      split_ifs with hm
      · refine ENNReal.ofReal_le_ofReal ?_
        have hstart_le : ceBoxStart (k₀ + m) ≤ (2 : ℝ)⁻¹ ^ m * R := by
          have heq : ceBoxStart (k₀ + m) = (2 : ℝ)⁻¹ ^ m * ceBoxStart k₀ := by
            dsimp [ceBoxStart]; rw [show k₀ + m + 1 = m + (k₀ + 1) by omega, pow_add]
          rw [heq]; exact mul_le_mul_of_nonneg_left hk₀ (by positivity)
        have hsq : (ceBoxStart (k₀ + m)) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ m * R) ^ 2 :=
          (sq_le_sq₀ (by dsimp [ceBoxStart]; positivity) (by positivity)).mpr hstart_le
        have hpow : ((2 : ℝ)⁻¹ ^ m * R) ^ 2 = R ^ 2 * ((1 / 4 : ℝ) ^ m) := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, mul_comm]; norm_num
        nlinarith
      · exact zero_le
    refine (tsum_le_tsum hterm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num; nlinarith [sq_nonneg R]
  · have hzero : (∑' k : ℕ,
        if ceBoxStart k ≤ R then ENNReal.ofReal (2 * (ceBoxStart k) ^ 2) else 0) = 0 := by
      rw [tsum_eq_single 0 (fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ (hex ⟨k, hk⟩).elim),
        ite_eq_right_iff.mpr fun hk ↦ (hex ⟨0, hk⟩).elim]
    rw [hzero]; exact zero_le

/-- **Counterexample showing Section 2.1 requires doubling**: for `p = p' = 2` and `α = 1`, there
exists a disk weight `ω` (`IsDiskWeight ω` and `IsDiskWeight (dualDiskWeight 2 ω)`) such that
1. for every integer shift `d ≥ 3` and threshold `θ₀ ∈ (0, 1 / (2d)]`, the shifted-box supremum
   `sup_{a, 0 < len ≤ θ₀} |Q_{a + d·len, len}|_ω · |Q_{a, len}|_σ / |Q_{a, len}|` is finite, yet
2. `hardyKernelWeightChar 2 2 1 ω = ∞`. -/
theorem exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top :
    ∃ ω : ℂ → ℝ, IsDiskWeight ω ∧ IsDiskWeight (dualDiskWeight 2 ω) ∧
      (∀ (d : ℕ) (θ₀ : ℝ), 3 ≤ d → 0 < θ₀ → θ₀ ≤ 1 / (2 * (d : ℝ)) →
        ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
          weightedDiskMeasure ω (carlesonSquare (a + (d : ℝ) * len) len) *
            (weightedDiskMeasure (dualDiskWeight 2 ω) (carlesonSquare a len)) ^ ((2 : ℝ) - 1) ≤
              ENNReal.ofReal C₂ * (diskArea (carlesonSquare a len)) ^ ((2 : ℝ) * 1 / 2)) ∧
      hardyKernelWeightChar 2 2 1 ω = ∞ := by
  have hω : IsDiskWeight ceWeight := isDiskWeight_ceWeight
  have hσ : IsDiskWeight (dualDiskWeight 2 ceWeight) :=
    hω.dualDiskWeight integrable_dualDiskWeight_two_ceWeight
  have _ : IsFiniteMeasure (weightedDiskMeasure ceWeight) := isFiniteMeasure_weightedDiskMeasure hω
  have _ : IsFiniteMeasure (weightedDiskMeasure (dualDiskWeight 2 ceWeight)) :=
    isFiniteMeasure_weightedDiskMeasure hσ
  refine ⟨ceWeight, hω, hσ, fun d θ₀ hd hθ₀_pos hθ₀_le ↦ ?_, ?_⟩
  · set W : ℝ := (weightedDiskMeasure ceWeight (ball (0 : ℂ) 1)).toReal
    set S : ℝ := (weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ball (0 : ℂ) 1)).toReal
    have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    set C₂ : ℝ := max (max W S) ((2 + 48 * ((d : ℝ) + 1) ^ 2) * S)
    refine ⟨C₂, le_max_of_le_left (le_max_of_le_left hW0), fun a len hlen0 hlen_hi ↦ ?_⟩
    have hlen_small : len ≤ 1 / (2 * (d : ℝ)) := hlen_hi.trans hθ₀_le
    have hlen1 : len ≤ 1 := hlen_small.trans (by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_one (by positivity)]; linarith)
    set QI : Set ℂ := carlesonSquare a len
    set QJ : Set ℂ := carlesonSquare (a + (d : ℝ) * len) len
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
      show (2 : ℝ) * 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have hω_ball : weightedDiskMeasure ceWeight QJ ≤ ENNReal.ofReal W :=
      (measure_mono carlesonSquare_subset_ball).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hσ_ball : weightedDiskMeasure (dualDiskWeight 2 ceWeight) QI ≤ ENNReal.ofReal S :=
      (measure_mono carlesonSquare_subset_ball).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have harea_eq : diskArea QJ = diskArea QI := by
      dsimp [QJ, QI]
      rw [diskArea_carlesonSquare hlen0.le hlen1, diskArea_carlesonSquare hlen0.le hlen1]
    by_cases hJ_top : ∀ k : ℕ, Disjoint QJ (ceTopSet k)
    · have hω_le : weightedDiskMeasure ceWeight QJ ≤ diskArea QI := by
        rw [← harea_eq, weightedDiskMeasure_apply _ measurableSet_carlesonSquare,
          ← setLIntegral_one QJ]
        refine setLIntegral_mono_ae aemeasurable_const (Filter.Eventually.of_forall fun z hz ↦ ?_)
        have hnt : ∀ k : ℕ, z ∉ ceTopSet k := fun k hzk ↦ Set.disjoint_left.mp (hJ_top k) hz hzk
        by_cases hb : ∃ k : ℕ, z ∈ ceBotSet k
        · obtain ⟨k, hk⟩ := hb; rw [ceWeight_eq_of_mem_bot hk]
          exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (ceBoxLen_pos k).le
            (ceBoxLen_le_one k) (by positivity))).trans_eq ENNReal.ofReal_one
        · push Not at hb; rw [ceWeight_eq_one_of_notMem hnt hb, ENNReal.ofReal_one]
      calc weightedDiskMeasure ceWeight QJ * weightedDiskMeasure (dualDiskWeight 2 ceWeight) QI
          ≤ diskArea QI * ENNReal.ofReal S := mul_le_mul' hω_le hσ_ball
        _ = ENNReal.ofReal S * diskArea QI := mul_comm _ _
        _ ≤ ENNReal.ofReal C₂ * diskArea QI := mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_of_le_right le_rfl))) zero_le
    · by_cases hI_bot : ∀ k : ℕ, Disjoint QI (ceBotSet k)
      · have hσ_le : weightedDiskMeasure (dualDiskWeight 2 ceWeight) QI ≤ diskArea QI := by
          rw [weightedDiskMeasure_apply _ measurableSet_carlesonSquare, ← setLIntegral_one QI]
          refine setLIntegral_mono_ae aemeasurable_const (Filter.Eventually.of_forall fun z hz ↦ ?_)
          have hnb : ∀ k : ℕ, z ∉ ceBotSet k := fun k hzk ↦ Set.disjoint_left.mp (hI_bot k) hz hzk
          rw [dualDiskWeight_two_ceWeight_eq]
          by_cases ht : ∃ k : ℕ, z ∈ ceTopSet k
          · obtain ⟨k, hk⟩ := ht
            rw [ceWeight_eq_of_mem_top hk, ← Real.rpow_neg (ceBoxLen_pos k).le, neg_neg]
            exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (ceBoxLen_pos k).le
              (ceBoxLen_le_one k) (by positivity))).trans_eq ENNReal.ofReal_one
          · push Not at ht; rw [ceWeight_eq_one_of_notMem ht hnb, inv_one, ENNReal.ofReal_one]
        calc weightedDiskMeasure ceWeight QJ * weightedDiskMeasure (dualDiskWeight 2 ceWeight) QI
            ≤ ENNReal.ofReal W * diskArea QI := mul_le_mul' hω_ball hσ_le
          _ ≤ ENNReal.ofReal C₂ * diskArea QI := mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_of_le_left le_rfl))) zero_le
      · push Not at hI_bot
        obtain ⟨k₂, hk₂⟩ := hI_bot
        rw [Set.not_disjoint_iff] at hk₂
        obtain ⟨z₂, hz₂_I, hz₂_bot⟩ := hk₂
        set R : ℝ := 4 * ((d : ℝ) + 1) * len
        have hR_pos : 0 < R := by dsimp [R]; positivity
        have hdom_J : ∀ z ∈ QJ, ENNReal.ofReal (ceWeight z) ≤
            1 + ∑' k : ℕ, if ceBoxStart k ≤ R then
              (ceTopSet k).indicator (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z
            else 0 := fun z hz ↦ by
          by_cases ht : ∃ k : ℕ, z ∈ ceTopSet k
          · obtain ⟨k, hk⟩ := ht
            have hne : k ≠ k₂ := fun hkk₂ ↦
              shiftedBox_not_same_ceSquare hd hlen0 hlen_small hz hz₂_I
                (hkk₂ ▸ hk) (ceBotSet_subset_ceSquare k₂ hz₂_bot)
            have hstart_le : ceBoxStart k ≤ R := by
              have hmin : ceBoxStart k ≤ ceBoxStart (min k k₂) := by
                dsimp [ceBoxStart]
                exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
              exact hmin.trans (shiftedBox_ceStart_le hd hlen0 hlen_small hne hz hz₂_I
                (ceTopSet_subset_ceSquare k hk) (ceBotSet_subset_ceSquare k₂ hz₂_bot))
            rw [ceWeight_eq_of_mem_top hk]
            refine le_add_of_le_right ?_
            have hterm_eq : (if ceBoxStart k ≤ R then
                (ceTopSet k).indicator (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z
              else 0) = ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))) := by
              rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hstart_le).elim), Set.indicator_of_mem hk]
            rw [← hterm_eq]
            exact le_tsum (f := fun m ↦ if ceBoxStart m ≤ R then
              (ceTopSet m).indicator (fun _ ↦ ENNReal.ofReal ((ceBoxLen m) ^ (-(3 / 2 : ℝ)))) z
            else 0) k
          · by_cases hb : ∃ k : ℕ, z ∈ ceBotSet k
            · obtain ⟨k, hk⟩ := hb; rw [ceWeight_eq_of_mem_bot hk]
              exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (ceBoxLen_pos k).le
                (ceBoxLen_le_one k) (by positivity))).trans (ENNReal.ofReal_one ▸ le_self_add)
            · push Not at ht hb; rw [ceWeight_eq_one_of_notMem ht hb, ENNReal.ofReal_one]
              exact le_self_add
        have hωJ_le : weightedDiskMeasure ceWeight QJ ≤
            ENNReal.ofReal ((2 + 48 * ((d : ℝ) + 1) ^ 2) * len ^ 2) := by
          rw [weightedDiskMeasure_apply _ measurableSet_carlesonSquare]
          have h1 : (∫⁻ z in QJ, ENNReal.ofReal (ceWeight z) ∂diskArea) ≤
              ∫⁻ z in QJ, (1 + ∑' k : ℕ, if ceBoxStart k ≤ R then
                (ceTopSet k).indicator (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z
              else 0) ∂diskArea :=
            setLIntegral_mono' measurableSet_carlesonSquare hdom_J
          have h2 : (∫⁻ z in QJ, (1 + ∑' k : ℕ, if ceBoxStart k ≤ R then
                (ceTopSet k).indicator (fun _ ↦ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ)))) z
              else 0) ∂diskArea) ≤
              diskArea QJ + ∑' k : ℕ, if ceBoxStart k ≤ R then
                ENNReal.ofReal (2 * (ceBoxStart k) ^ 2) else 0 := by
            rw [lintegral_add_left measurable_const, setLIntegral_one,
              lintegral_tsum fun k ↦ by
                split_ifs
                · exact (measurable_const.indicator (measurableSet_ceTopSet k)).aemeasurable
                · exact aemeasurable_const]
            gcongr with k
            split_ifs with hk
            · refine (setLIntegral_le_lintegral _ _).trans ?_
              rw [lintegral_indicator_const (measurableSet_ceTopSet k)]
              have htop_le : diskArea (ceTopSet k) ≤ ENNReal.ofReal (2 * (ceBoxLen k) ^ 2) := by
                obtain ⟨_, hhi⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le
                  (a := ceBoxStart k) (ceBoxLen_pos k).le (ceBoxLen_le_one k)
                refine (measure_mono (ceTopSet_subset_ceSquare k)).trans ?_
                rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea _)]
                exact ENNReal.ofReal_le_ofReal hhi
              calc ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))) * diskArea (ceTopSet k)
                  ≤ ENNReal.ofReal ((ceBoxLen k) ^ (-(3 / 2 : ℝ))) *
                      ENNReal.ofReal (2 * (ceBoxLen k) ^ 2) := mul_le_mul_right htop_le _
                _ = ENNReal.ofReal (2 * (ceBoxLen k) ^ (1 / 2 : ℝ)) := by
                      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (ceBoxLen_pos k).le _)]; congr 1
                      rw [← Real.rpow_natCast (ceBoxLen k) 2, ← mul_assoc,
                        mul_comm _ (2 : ℝ), mul_assoc, ← Real.rpow_add (ceBoxLen_pos k),
                        show -(3 / 2 : ℝ) + (2 : ℕ) = 1 / 2 by norm_num]
                _ ≤ ENNReal.ofReal (2 * (ceBoxStart k) ^ 2) :=
                      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                        (ceBoxLen_rpow_half_le_sq_start k) (by norm_num))
            · simp
          have hQJ_le : diskArea QJ ≤ ENNReal.ofReal (2 * len ^ 2) := by
            obtain ⟨_, hhi⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le
              (a := a + (d : ℝ) * len) hlen0.le hlen1
            rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea _)]
            exact ENNReal.ofReal_le_ofReal hhi
          refine (h1.trans h2).trans ?_
          refine (add_le_add hQJ_le (tsum_ceBoxStart_sq_le R hR_pos)).trans ?_
          rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * len ^ 2)
            (by positivity : 0 ≤ 3 * R ^ 2)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [R]; ring_nf; exact le_rfl
        have hQI_ge : ENNReal.ofReal (len ^ 2) ≤ diskArea QI := by
          obtain ⟨hlo, _⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le
            (a := a) hlen0.le hlen1
          rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea _)]
          exact ENNReal.ofReal_le_ofReal hlo
        calc weightedDiskMeasure ceWeight QJ * weightedDiskMeasure (dualDiskWeight 2 ceWeight) QI
            ≤ ENNReal.ofReal ((2 + 48 * ((d : ℝ) + 1) ^ 2) * len ^ 2) * ENNReal.ofReal S :=
              mul_le_mul' hωJ_le hσ_ball
          _ = ENNReal.ofReal ((2 + 48 * ((d : ℝ) + 1) ^ 2) * S) * ENNReal.ofReal (len ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal C₂ * diskArea QI :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_of_le_right le_rfl)) hQI_ge
  · rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (16 * c.toReal) (by norm_num : (1 : ℝ) < 2)
    set ak : ℝ := ceBoxStart k; set lk : ℝ := ceBoxLen k
    have hlk0 : 0 < lk := ceBoxLen_pos k; have hlk1 : lk ≤ 1 := ceBoxLen_le_one k
    have hω_top : ENNReal.ofReal ((1 / 4) * lk ^ (1 / 2 : ℝ)) ≤
        weightedDiskMeasure ceWeight (ceSquare k) := by
      have htop_meas : weightedDiskMeasure ceWeight (ceTopSet k) =
          ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))) * diskArea (ceTopSet k) := by
        rw [weightedDiskMeasure_apply _ (measurableSet_ceTopSet k),
          ← setLIntegral_const (ceTopSet k) (ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))))]
        refine setLIntegral_congr_fun (measurableSet_ceTopSet k) fun z hz ↦ ?_
        rw [ceWeight_eq_of_mem_top hz]
      have htop_lo : ENNReal.ofReal ((1 / 4) * lk ^ 2) ≤ diskArea (ceTopSet k) := by
        dsimp [ceTopSet]; rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlk0.le hlk1]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg lk])
      calc ENNReal.ofReal ((1 / 4) * lk ^ (1 / 2 : ℝ))
          = ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal ((1 / 4) * lk ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
              rw [← Real.rpow_natCast lk 2, ← mul_assoc, mul_comm _ (1 / 4 : ℝ), mul_assoc,
                ← Real.rpow_add hlk0, show -(3 / 2 : ℝ) + (2 : ℕ) = 1 / 2 by norm_num]
        _ ≤ ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))) * diskArea (ceTopSet k) :=
              mul_le_mul_right htop_lo _
        _ = weightedDiskMeasure ceWeight (ceTopSet k) := htop_meas.symm
        _ ≤ weightedDiskMeasure ceWeight (ceSquare k) :=
              measure_mono (ceTopSet_subset_ceSquare k)
    have hσ_bot : ENNReal.ofReal ((1 / 2) * lk ^ (1 / 2 : ℝ)) ≤
        (weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ceSquare k)) ^ ((2 : ℝ) - 1) := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
      have hbot_meas : weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ceBotSet k) =
          ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))) * diskArea (ceBotSet k) := by
        rw [weightedDiskMeasure_apply _ (measurableSet_ceBotSet k),
          ← setLIntegral_const (ceBotSet k) (ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))))]
        refine setLIntegral_congr_fun (measurableSet_ceBotSet k) fun z hz ↦ ?_
        rw [dualDiskWeight_two_ceWeight_eq, ceWeight_eq_of_mem_bot hz, ← Real.rpow_neg hlk0.le]
      have hbot_lo : ENNReal.ofReal ((1 / 2) * lk ^ 2) ≤ diskArea (ceBotSet k) := by
        have hd_eq : diskArea (ceSquare k) =
            diskArea (ceBotSet k) + diskArea (ceTopSet k) := by
          have h := weightedDiskMeasure_carlesonSquare_eq_bottom_add_top (fun _ ↦ 1) ak lk
          simpa [weightedDiskMeasure_def, ceSquare, ceBotSet, ceTopSet] using h
        have htop_area : diskArea (ceTopSet k) = ENNReal.ofReal (lk ^ 2 * (1 - 3 / 4 * lk)) := by
          dsimp [ceTopSet]; rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlk0.le hlk1]
          congr 1; ring
        have hsq_area : diskArea (ceSquare k) = ENNReal.ofReal (lk ^ 2 * (2 - lk)) := by
          dsimp [ceSquare]; rw [diskArea_carlesonSquare hlk0.le hlk1]; congr 1; ring
        have hsub : diskArea (ceSquare k) - diskArea (ceTopSet k) = diskArea (ceBotSet k) :=
          ENNReal.sub_eq_of_eq_add_rev (measure_ne_top diskArea _) (hd_eq.trans (add_comm _ _))
        rw [← hsub, hsq_area, htop_area, ← ENNReal.ofReal_sub _ (by nlinarith [sq_nonneg lk])]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg lk])
      calc ENNReal.ofReal ((1 / 2) * lk ^ (1 / 2 : ℝ))
          = ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal ((1 / 2) * lk ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
              rw [← Real.rpow_natCast lk 2, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc,
                ← Real.rpow_add hlk0, show -(3 / 2 : ℝ) + (2 : ℕ) = 1 / 2 by norm_num]
        _ ≤ ENNReal.ofReal (lk ^ (-(3 / 2 : ℝ))) * diskArea (ceBotSet k) :=
              mul_le_mul_right hbot_lo _
        _ = weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ceBotSet k) := hbot_meas.symm
        _ ≤ weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ceSquare k) :=
              measure_mono (ceBotSet_subset_ceSquare k)
    have hden_le : (diskArea (ceSquare k)) ^ ((2 : ℝ) * 1 / 2) ≤ ENNReal.ofReal (2 * lk ^ 2) := by
      rw [show (2 : ℝ) * 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      obtain ⟨_, hhi⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := ak) hlk0.le hlk1
      rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea _)]
      exact ENNReal.ofReal_le_ofReal hhi
    have harea_sq_pos : 0 < (diskArea (ceSquare k)) ^ ((2 : ℝ) * 1 / 2) :=
      ENNReal.rpow_pos (diskArea_carlesonSquare_pos hlk0 hlk1) (measure_ne_top _ _)
    have harea_sq_ne_top : (diskArea (ceSquare k)) ^ ((2 : ℝ) * 1 / 2) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_ne_zero (diskArea_carlesonSquare_pos hlk0 hlk1).ne'
        (measure_ne_top _ _)
    have hratio_ge : ENNReal.ofReal ((1 / 16) * lk ^ (-1 : ℝ)) ≤
        weightedDiskMeasure ceWeight (ceSquare k) *
          (weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ceSquare k)) ^ ((2 : ℝ) - 1) /
          (diskArea (ceSquare k)) ^ ((2 : ℝ) * 1 / 2) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl harea_sq_pos.ne') (Or.inl harea_sq_ne_top)]
      calc ENNReal.ofReal ((1 / 16) * lk ^ (-1 : ℝ)) * (diskArea (ceSquare k)) ^ ((2 : ℝ) * 1 / 2)
          ≤ ENNReal.ofReal ((1 / 16) * lk ^ (-1 : ℝ)) * ENNReal.ofReal (2 * lk ^ 2) :=
              mul_le_mul_right hden_le _
        _ = ENNReal.ofReal ((1 / 4) * lk ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ((1 / 2) * lk ^ (1 / 2 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [← Real.rpow_natCast lk 2]
              calc (1 / 16) * lk ^ (-1 : ℝ) * (2 * lk ^ (2 : ℝ))
                  = (1 / 8) * (lk ^ (-1 : ℝ) * lk ^ (2 : ℝ)) := by ring
                _ = (1 / 8) * (lk ^ (1 / 2 : ℝ) * lk ^ (1 / 2 : ℝ)) := by
                      rw [← Real.rpow_add hlk0, ← Real.rpow_add hlk0]; congr 2; norm_num
                _ = (1 / 4) * lk ^ (1 / 2 : ℝ) * ((1 / 2) * lk ^ (1 / 2 : ℝ)) := by ring
        _ ≤ weightedDiskMeasure ceWeight (ceSquare k) *
              (weightedDiskMeasure (dualDiskWeight 2 ceWeight) (ceSquare k)) ^ ((2 : ℝ) - 1) :=
              mul_le_mul' hω_top hσ_bot
    have hc_lt : (c : ℝ≥0∞) < ENNReal.ofReal ((1 / 16) * lk ^ (-1 : ℝ)) := by
      rw [← ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have hpow_gt : 16 * c.toReal < lk ^ (-1 : ℝ) := by
        dsimp [lk, ceBoxLen]; rw [Real.rpow_neg_one, inv_pow, inv_inv]
        have h2le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (4 * k + 12) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact hk.trans_le h2le
      linarith
    refine hc_lt.trans_le (hratio_ge.trans ?_)
    rw [hardyKernelWeightChar_def]
    exact le_iSup₂_of_le ak lk (le_iSup₂_of_le hlk0 hlk1 le_rfl)

end Papers.arxiv_2504_09992
