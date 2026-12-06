/-
Copyright (c) 2026 Marcio Diaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Zandieh, Majid Daliri, Majid Hadian,
   Vahab Mirrokni, "TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate",
   arXiv:2504.19874 (v1), https://arxiv.org/abs/2504.19874. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2504_19874.SphereCoord

import Papers.arxiv_2504_19874.PanterDite
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.Moments.SphericalKhinchin.IsotropicGaussian
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Optimal 1D Scalar Quantization and Non-Asymptotic Panter–Dite Bounds

Formalizes Equation (4) (`eq:continuous_k_means`) of `arXiv:2504.19874v1` and establishes an
exact, non-asymptotic proof of the scalar MSE upper bound
`d * C(f_X, b) ≤ (√3 * π / 2) / 4^b` for every dimension `d ≥ 2` and every bit-width `b ≥ 0`.

For `d ≥ 3`, `f_X` is log-concave on `(-1, 1)`. Via the companding coordinate
`s(x) = ∫ f_X(t)^{1/3} dt`, we prove the elementary local log-concave variance inequality
`∫_a^b (x - μ)^2 p(x) dx ≤ (1/12) (∫_a^b p(x)^{1/3} dx)^3`, partition `[-1, 1]` into `2^b`
equal-`f_X^{1/3}`-mass cells, evaluate the Beta integral in closed form, and bound the Gamma ratio
sharply by `√3 * π / 2` using Wendel's inequalities. For `d = 2` (arcsine law), equal-angle
quantization yields `2 * C(f_X, b) ≤ π^2 / (6 * 4^b) ≤ (√3 * π / 2) / 4^b`.

## Main declarations

- `codebookDist`, `nearestCentroidIdx`, `voronoiBound`, `scalarQuantCost`, `admissibleCodebooks`,
  `optimalScalarCost`, `optimalCodebook`: continuous 1D k-means objective (Equation (4)), Voronoi
  decomposition, and compactness-guaranteed optimal codebook.
- `optimalScalarCost_zero`, `d_mul_optimalScalarCost_one_le`: exact `b = 0` value and sharp
  `b = 1` bound `d * C(f_X, 1) ≤ 1 - 2 / π`.
- `d_mul_optimalScalarCost_le`: non-asymptotic universal upper bound
  `d * C(f_X, b) ≤ (√3 * π / 2) / 4^b` for all `d ≥ 2` and `b ≥ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2504_19874

/-! ### Section 1: Continuous 1D k-means objective and optimal codebook (Equation (4)) -/

/-- Squared Euclidean distance from `x ∈ ℝ` to the nearest centroid in a nonempty codebook `c`. -/
def codebookDist {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ (x - c i) ^ 2

theorem codebookDist_eq {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) :
    codebookDist c x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ (x - c i) ^ 2 := by
  rfl

theorem codebookDist_le {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) (i : Fin k) :
    codebookDist c x ≤ (x - c i) ^ 2 :=
  Finset.inf'_le (fun j ↦ (x - c j) ^ 2) (Finset.mem_univ i)

theorem codebookDist_nonneg {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) :
    0 ≤ codebookDist c x :=
  Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ sq_nonneg _

@[fun_prop]
theorem continuous_codebookDist {k : ℕ} [NeZero k] (c : Fin k → ℝ) :
    Continuous (codebookDist c) := by
  unfold codebookDist
  have h : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
      Continuous (fun x : ℝ ↦ s.inf' hs fun i ↦ (x - c i) ^ 2) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.inf'_singleton]
      fun_prop
    | cons a s ha hs ih =>
      simp only [Finset.inf'_cons hs]
      exact Continuous.min (by fun_prop) ih
  exact h Finset.univ Finset.univ_nonempty

/-- Index of the smallest-index nearest centroid in `c` to `x ∈ ℝ` (line 6 of Algorithm 1). -/
def nearestCentroidIdx {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) : Fin k :=
  (Finset.univ.filter fun i ↦ (x - c i) ^ 2 = codebookDist c x).min' (by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin k ↦ (x - c i) ^ 2)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)

theorem sq_sub_nearestCentroid_eq_codebookDist {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) :
    (x - c (nearestCentroidIdx c x)) ^ 2 = codebookDist c x := by
  unfold nearestCentroidIdx
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun i ↦ (x - c i) ^ 2 = codebookDist c x) _)).2

theorem nearestCentroidIdx_spec {k : ℕ} [NeZero k] (c : Fin k → ℝ) (x : ℝ) (j : Fin k) :
    (x - c (nearestCentroidIdx c x)) ^ 2 ≤ (x - c j) ^ 2 := by
  rw [sq_sub_nearestCentroid_eq_codebookDist]
  exact codebookDist_le c x j

@[fun_prop]
theorem measurable_nearestCentroidIdx {k : ℕ} [NeZero k] (c : Fin k → ℝ) :
    Measurable (nearestCentroidIdx c) := by
  intro s _
  have hsing : ∀ i : Fin k, MeasurableSet (nearestCentroidIdx c ⁻¹' {i}) := by
    intro i
    have hpre : nearestCentroidIdx c ⁻¹' {i} =
        {x : ℝ | (x - c i) ^ 2 = codebookDist c x} ∩
          ⋂ (j : Fin k) (_ : j < i), {x : ℝ | codebookDist c x < (x - c j) ^ 2} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h
        refine ⟨h ▸ sq_sub_nearestCentroid_eq_codebookDist c x, fun j hj ↦ ?_⟩
        refine lt_of_le_of_ne (codebookDist_le c x j) fun heq ↦ ?_
        have hmem : j ∈ Finset.univ.filter fun m ↦ (x - c m) ^ 2 = codebookDist c x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩
        have hle : nearestCentroidIdx c x ≤ j := Finset.min'_le _ j hmem
        rw [h] at hle
        exact hj.not_ge hle
      · rintro ⟨hi, hlt⟩
        have hmem : i ∈ Finset.univ.filter fun m ↦ (x - c m) ^ 2 = codebookDist c x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        apply le_antisymm (Finset.min'_le _ i hmem)
        by_contra hnot
        push Not at hnot
        have hmin_eq := sq_sub_nearestCentroid_eq_codebookDist c x
        exact (hlt _ hnot).ne hmin_eq.symm
    rw [hpre]
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun (by fun_prop) (continuous_codebookDist c).measurable
    · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_codebookDist c).measurable (by fun_prop)
  have hdecomp : nearestCentroidIdx c ⁻¹' s = ⋃ i ∈ s, nearestCentroidIdx c ⁻¹' {i} := by
    ext x; simp
  rw [hdecomp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦ hsing i

/-- Voronoi interval endpoints on `[-1, 1]` for a sorted codebook `c : Fin k → ℝ`:
`b_0 = -1`, `b_k = 1`, and `b_i = (c_{i-1} + c_i) / 2` for `0 < i < k`. -/
def voronoiBound {k : ℕ} (c : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  if h0 : i.val = 0 then
    -1
  else if hk : i.val = k then
    1
  else
    (c ⟨i.val - 1, by omega⟩ + c ⟨i.val, by omega⟩) / 2

theorem voronoiBound_mono {k : ℕ} {c : Fin k → ℝ} (hc_mono : Monotone c)
    (hc_mem : ∀ i, c i ∈ Icc (-1 : ℝ) 1) : Monotone (voronoiBound c) := by
  intro i j hij
  unfold voronoiBound
  split_ifs with hi0 hj0 hjk hik hj0' hjk'
  · exact le_rfl
  · norm_num
  · linarith [(hc_mem ⟨j.val - 1, by omega⟩).1, (hc_mem ⟨j.val, by omega⟩).1]
  · omega
  · exact le_rfl
  · omega
  · omega
  · linarith [(hc_mem ⟨i.val - 1, by omega⟩).2, (hc_mem ⟨i.val, by omega⟩).2]
  · have h1 : c ⟨i.val - 1, by omega⟩ ≤ c ⟨j.val - 1, by omega⟩ :=
      hc_mono (Fin.mk_le_mk.mpr (by omega))
    have h2 : c ⟨i.val, by omega⟩ ≤ c ⟨j.val, by omega⟩ :=
      hc_mono (Fin.mk_le_mk.mpr hij)
    linarith

/-- Continuous 1D scalar quantization MSE cost `∫ codebookDist c x * f_X(x) dx` for a `2^b`-level
codebook `c : Fin (2 ^ b) → ℝ`. -/
def scalarQuantCost (d b : ℕ) (c : Fin (2 ^ b) → ℝ) : ℝ :=
  ∫ x, codebookDist c x * sphereCoordPDF d x

theorem scalarQuantCost_eq (d b : ℕ) (c : Fin (2 ^ b) → ℝ) :
    scalarQuantCost d b c = ∫ x, codebookDist c x * sphereCoordPDF d x := by
  rfl

/-- Admissible sorted `2^b`-level codebooks in `[-1, 1]`:
`-1 ≤ c_0 ≤ c_1 ≤ ... ≤ c_{2^b - 1} ≤ 1` (domain of Equation (4)). -/
def admissibleCodebooks (b : ℕ) : Set (Fin (2 ^ b) → ℝ) :=
  {c | Monotone c ∧ ∀ i, c i ∈ Icc (-1 : ℝ) 1}

theorem mem_admissibleCodebooks_iff {b : ℕ} {c : Fin (2 ^ b) → ℝ} :
    c ∈ admissibleCodebooks b ↔ Monotone c ∧ ∀ i, c i ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

theorem admissibleCodebooks_nonempty (b : ℕ) : (admissibleCodebooks b).Nonempty :=
  ⟨fun _ ↦ 0, monotone_const, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

theorem isCompact_admissibleCodebooks (b : ℕ) : IsCompact (admissibleCodebooks b) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (2 ^ b) ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : admissibleCodebooks b ⊆ Set.pi Set.univ fun _ : Fin (2 ^ b) ↦ Icc (-1 : ℝ) 1 := by
    intro c hc i _; exact hc.2 i
  have hclosed : IsClosed (admissibleCodebooks b) := by
    have heq : admissibleCodebooks b =
        (⋂ (i : Fin (2 ^ b)) (j : Fin (2 ^ b)) (_ : i ≤ j), {c | c i ≤ c j}) ∩
        (Set.pi Set.univ fun _ : Fin (2 ^ b) ↦ Icc (-1 : ℝ) 1) := by
      ext c
      simp only [admissibleCodebooks, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_univ_pi]
      exact ⟨fun ⟨hm, hb⟩ ↦ ⟨fun i j hij ↦ hm hij, hb⟩,
        fun ⟨hm, hb⟩ ↦ ⟨fun i j hij ↦ hm i j hij, hb⟩⟩
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_apply i) (continuous_apply j)
  exact hbox.of_isClosed_subset hclosed hsub

theorem integrable_codebookDist_mul_sphereCoordPDF {d : ℕ} (hd : 2 ≤ d) {k : ℕ} [NeZero k]
    (c : Fin k → ℝ) :
    Integrable (fun x ↦ codebookDist c x * sphereCoordPDF d x) volume := by
  let M : ℝ := (1 + |c 0|) ^ 2
  refine ((integrable_sphereCoordPDF hd).const_mul M).mono'
    (((continuous_codebookDist c).measurable.mul
      (measurable_sphereCoordPDF d)).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x ↦ ?_
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have hnn : 0 ≤ codebookDist c x * sphereCoordPDF d x :=
      mul_nonneg (codebookDist_nonneg c x) (sphereCoordPDF_nonneg hd x)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : codebookDist c x ≤ M := by
      refine (codebookDist_le c x 0).trans ?_
      have habs : |x - c 0| ≤ 1 + |c 0| := by
        calc
          |x - c 0| ≤ |x| + |c 0| := abs_sub x (c 0)
          _ ≤ 1 + |c 0| := by
              have : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
              linarith
      have hsq : (x - c 0) ^ 2 = |x - c 0| ^ 2 := (sq_abs _).symm
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hle (sphereCoordPDF_nonneg hd x)
  · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero, norm_zero, mul_zero]

/-- **Equation (4) (`eq:continuous_k_means`) Voronoi equivalence**:
For any sorted codebook `c ∈ admissibleCodebooks b` and `d ≥ 2`,
`scalarQuantCost d b c = ∑ i, ∫_{b_i}^{b_{i+1}} (x - c_i)^2 * f_X(x) dx`. -/
theorem scalarQuantCost_eq_sum_voronoi {d : ℕ} (hd : 2 ≤ d) (b : ℕ)
    {c : Fin (2 ^ b) → ℝ} (hc : c ∈ admissibleCodebooks b) :
    scalarQuantCost d b c =
      ∑ i : Fin (2 ^ b),
        ∫ x in voronoiBound c i.castSucc..voronoiBound c i.succ,
          (x - c i) ^ 2 * sphereCoordPDF d x := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  have hsplit : scalarQuantCost d b c =
      ∫ x in (-1 : ℝ)..1, codebookDist c x * sphereCoordPDF d x := by
    unfold scalarQuantCost
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero]
  rw [hsplit]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ codebookDist c x * sphereCoordPDF d x) (μ := volume)
    (a := fun k : ℕ ↦ if hk : k ≤ 2 ^ b then voronoiBound c ⟨k, by omega⟩ else 1)
    (n := 2 ^ b)
    (fun k hk ↦ by
      simp only [show k ≤ 2 ^ b by omega, show k + 1 ≤ 2 ^ b by omega, dite_true]
      exact (integrable_codebookDist_mul_sphereCoordPDF hd c).intervalIntegrable)
  have h0 : (if h : 0 ≤ 2 ^ b then voronoiBound c ⟨0, by omega⟩ else 1) = -1 := by
    simp [voronoiBound]
  have hN : (if h : 2 ^ b ≤ 2 ^ b then voronoiBound c ⟨2 ^ b, by omega⟩ else 1) = 1 := by
    simp [voronoiBound]
  rw [h0, hN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [show i.val ≤ 2 ^ b by omega, show i.val + 1 ≤ 2 ^ b by omega, dite_true]
  have hle : voronoiBound c i.castSucc ≤ voronoiBound c i.succ :=
    voronoiBound_mono hc.1 hc.2 (Fin.castSucc_le_succ i)
  change ∫ x in voronoiBound c i.castSucc..voronoiBound c i.succ,
      codebookDist c x * sphereCoordPDF d x = _
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  congr 1
  unfold codebookDist
  apply le_antisymm
  · exact Finset.inf'_le (fun j ↦ (x - c j) ^ 2) (Finset.mem_univ i)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hi0 : i.val ≠ 0 := by omega
      have hbi : voronoiBound c i.castSucc =
          (c ⟨i.val - 1, by omega⟩ + c i) / 2 := by
        unfold voronoiBound
        simp [hi0, show i.val ≠ 2 ^ b by omega]
      have hcji : c j ≤ c ⟨i.val - 1, by omega⟩ := hc.1 (Fin.mk_le_mk.mpr (by omega))
      have hci : c j ≤ c i := hc.1 hji.le
      have hx_gt : (c j + c i) / 2 < x := by linarith [hx.1, hbi]
      nlinarith
    · exact le_rfl
    · have hisucc_ne : i.val + 1 ≠ 2 ^ b := by omega
      have hbi : voronoiBound c i.succ = (c i + c ⟨i.val + 1, by omega⟩) / 2 := by
        unfold voronoiBound
        simp [hisucc_ne]
      have hcij : c ⟨i.val + 1, by omega⟩ ≤ c j := hc.1 (Fin.mk_le_mk.mpr (by omega))
      have hci : c i ≤ c j := hc.1 hij.le
      have hx_lt : x < (c i + c j) / 2 := by linarith [hx.2, hbi]
      nlinarith

/-- Continuity of `scalarQuantCost d b` on `admissibleCodebooks b` (via 4-Lipschitz bound). -/
theorem continuousOn_scalarQuantCost {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    ContinuousOn (scalarQuantCost d b) (admissibleCodebooks b) := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  rw [Metric.continuousOn_iff]
  intro c hc ε hε
  refine ⟨ε / 5, by linarith, fun c' hc' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  unfold scalarQuantCost
  have hsub := integral_sub (integrable_codebookDist_mul_sphereCoordPDF hd c')
    (integrable_codebookDist_mul_sphereCoordPDF hd c)
  rw [← hsub]
  have hlip : ∀ x ∈ Ioo (-1 : ℝ) 1,
      |codebookDist c' x - codebookDist c x| ≤ 4 * dist c' c := by
    intro x hx
    have hpt : ∀ i : Fin (2 ^ b), |(x - c' i) ^ 2 - (x - c i) ^ 2| ≤ 4 * dist c' c := by
      intro i
      have hdi : |c' i - c i| ≤ dist c' c := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist c' c i
      have hsum : |(x - c' i) + (x - c i)| ≤ 4 := by
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        have hc1 : |c i| ≤ 1 := abs_le.mpr (hc.2 i)
        have hc'1 : |c' i| ≤ 1 := abs_le.mpr (hc'.2 i)
        calc
          |(x - c' i) + (x - c i)| ≤ |x - c' i| + |x - c i| := abs_add_le _ _
          _ ≤ (|x| + |c' i|) + (|x| + |c i|) := add_le_add (abs_sub _ _) (abs_sub _ _)
          _ ≤ 4 := by linarith
      have hfac : (x - c' i) ^ 2 - (x - c i) ^ 2 = ((x - c' i) + (x - c i)) * (c i - c' i) := by
        ring
      rw [hfac, abs_mul, abs_sub_comm]
      exact mul_le_mul hsum hdi (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor
    · have hle : codebookDist c x ≤ codebookDist c' x + 4 * dist c' c := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin (2 ^ b) ↦ (x - c' i) ^ 2)
        have hci := codebookDist_le c x i
        have hpi := (abs_le.mp (hpt i)).1
        unfold codebookDist at hi hci ⊢
        linarith
      linarith
    · have hle : codebookDist c' x ≤ codebookDist c x + 4 * dist c' c := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin (2 ^ b) ↦ (x - c i) ^ 2)
        have hci := codebookDist_le c' x i
        have hpi := (abs_le.mp (hpt i)).2
        unfold codebookDist at hi hci ⊢
        linarith
      linarith
  have hbound :
      |∫ x, (codebookDist c' x * sphereCoordPDF d x - codebookDist c x * sphereCoordPDF d x)| ≤
        ∫ x, (4 * dist c' c) * sphereCoordPDF d x := by
    calc
      |∫ x, (codebookDist c' x * sphereCoordPDF d x - codebookDist c x * sphereCoordPDF d x)|
        ≤ ∫ x, |codebookDist c' x * sphereCoordPDF d x - codebookDist c x * sphereCoordPDF d x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (4 * dist c' c) * sphereCoordPDF d x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((integrable_sphereCoordPDF hd).const_mul _) (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          by_cases hx : x ∈ Ioo (-1 : ℝ) 1
          · rw [← sub_mul, abs_mul, abs_of_nonneg (sphereCoordPDF_nonneg hd x)]
            exact mul_le_mul_of_nonneg_right (hlip x hx) (sphereCoordPDF_nonneg hd x)
          · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero, mul_zero, mul_zero, sub_zero,
              abs_zero]
  rw [integral_const_mul, integral_sphereCoordPDF hd, mul_one] at hbound
  linarith

/-- Optimal `b`-bit scalar quantization MSE cost `𝒞(f_X, b)` (Equation (4) of
`arXiv:2504.19874v1`). -/
def optimalScalarCost (d b : ℕ) : ℝ :=
  sInf (scalarQuantCost d b '' admissibleCodebooks b)

/-- Existence of an optimal `2^b`-level sorted codebook minimizing Equation (4). -/
theorem exists_optimalCodebook {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    ∃ c ∈ admissibleCodebooks b, scalarQuantCost d b c = optimalScalarCost d b := by
  obtain ⟨c, hc, hmin⟩ := (isCompact_admissibleCodebooks b).exists_isMinOn
    (admissibleCodebooks_nonempty b) (continuousOn_scalarQuantCost hd b)
  refine ⟨c, hc, ?_⟩
  unfold optimalScalarCost
  apply le_antisymm
  · exact le_csInf ⟨scalarQuantCost d b c, c, hc, rfl⟩ fun y ⟨c', hc', hy⟩ ↦ hy ▸ hmin hc'
  · exact csInf_le ⟨0, fun y ⟨c', _, hy⟩ ↦ by
      rw [← hy]
      exact integral_nonneg fun x ↦ mul_nonneg (codebookDist_nonneg c' x)
        (sphereCoordPDF_nonneg hd x)⟩ ⟨c, hc, rfl⟩

/-- Chosen optimal sorted `2^b`-level codebook for `f_X` (Algorithm 1, line 3). -/
def optimalCodebook (d b : ℕ) : Fin (2 ^ b) → ℝ :=
  if hd : 2 ≤ d then
    (exists_optimalCodebook hd b).choose
  else
    fun _ ↦ 0

theorem optimalCodebook_mem {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    optimalCodebook d b ∈ admissibleCodebooks b := by
  unfold optimalCodebook
  simp only [hd, ↓reduceDIte]
  exact (exists_optimalCodebook hd b).choose_spec.1

theorem scalarQuantCost_optimalCodebook {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    scalarQuantCost d b (optimalCodebook d b) = optimalScalarCost d b := by
  unfold optimalCodebook
  simp only [hd, ↓reduceDIte]
  exact (exists_optimalCodebook hd b).choose_spec.2

theorem optimalScalarCost_le {d : ℕ} (hd : 2 ≤ d) (b : ℕ) {c : Fin (2 ^ b) → ℝ}
    (hc : c ∈ admissibleCodebooks b) :
    optimalScalarCost d b ≤ scalarQuantCost d b c := by
  unfold optimalScalarCost
  exact csInf_le ⟨0, fun y ⟨c', _, hy⟩ ↦ by
    rw [← hy]
    exact integral_nonneg fun x ↦ mul_nonneg (codebookDist_nonneg c' x)
      (sphereCoordPDF_nonneg hd x)⟩ ⟨c, hc, rfl⟩

theorem optimalScalarCost_nonneg {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    0 ≤ optimalScalarCost d b := by
  rw [← scalarQuantCost_optimalCodebook hd b]
  exact integral_nonneg fun x ↦ mul_nonneg (codebookDist_nonneg _ x) (sphereCoordPDF_nonneg hd x)

/-! ### Section 2: Exact `b = 0` cost and sharp `b = 1` bound -/

/-- At `b = 0` (1 centroid), `𝒞(f_X, 0) = 1 / d`, attained by the zero centroid. -/
theorem optimalScalarCost_zero {d : ℕ} (hd : 2 ≤ d) :
    optimalScalarCost d 0 = 1 / (d : ℝ) := by
  apply le_antisymm
  · have hmem : (fun _ : Fin (2 ^ 0) ↦ (0 : ℝ)) ∈ admissibleCodebooks 0 :=
      ⟨monotone_const, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
    refine (optimalScalarCost_le hd 0 hmem).trans_eq ?_
    unfold scalarQuantCost codebookDist
    have hinf : ∀ x : ℝ, (Finset.univ.inf' Finset.univ_nonempty
        fun _ : Fin (2 ^ 0) ↦ (x - 0) ^ 2) = x ^ 2 := fun x ↦ by
      simp
    simp_rw [hinf]
    exact integral_sq_mul_sphereCoordPDF hd
  · rw [← scalarQuantCost_optimalCodebook hd 0]
    let c0 : ℝ := optimalCodebook d 0 0
    have hcost : scalarQuantCost d 0 (optimalCodebook d 0) =
        ∫ x, (x - c0) ^ 2 * sphereCoordPDF d x := by
      unfold scalarQuantCost codebookDist
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [c0]
    rw [hcost]
    have hexp : ∀ x : ℝ, (x - c0) ^ 2 * sphereCoordPDF d x =
        x ^ 2 * sphereCoordPDF d x - (2 * c0) * (x * sphereCoordPDF d x) +
          c0 ^ 2 * sphereCoordPDF d x := fun x ↦ by ring
    simp_rw [hexp]
    have hint_x2 : Integrable (fun x ↦ x ^ 2 * sphereCoordPDF d x) volume := by
      refine (integrable_sphereCoordPDF hd).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (sphereCoordPDF_nonneg hd x))]
        have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith [sphereCoordPDF_nonneg hd x]
      · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero, norm_zero]
    have hint_x : Integrable (fun x ↦ x * sphereCoordPDF d x) volume := by
      refine (integrable_sphereCoordPDF hd).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphereCoordPDF_nonneg hd x)]
        have : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        nlinarith [sphereCoordPDF_nonneg hd x]
      · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero, norm_zero]
    have hodd : ∫ x, x * sphereCoordPDF d x = 0 := by
      have hneg := Measure.integral_comp_mul_left (fun x ↦ x * sphereCoordPDF d x) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
      have heq : (fun x ↦ (-x) * sphereCoordPDF d (-x)) =
          fun x ↦ -(x * sphereCoordPDF d x) := by
        ext x; rw [sphereCoordPDF_even]; ring
      rw [heq, integral_neg] at hneg
      linarith
    have hint_sub : Integrable
        (fun x ↦ x ^ 2 * sphereCoordPDF d x - (2 * c0) * (x * sphereCoordPDF d x)) volume :=
      hint_x2.sub (hint_x.const_mul (2 * c0))
    rw [integral_add hint_sub ((integrable_sphereCoordPDF hd).const_mul (c0 ^ 2)),
      integral_sub hint_x2 (hint_x.const_mul (2 * c0)), integral_const_mul, integral_const_mul,
      integral_sq_mul_sphereCoordPDF hd, hodd, integral_sphereCoordPDF hd]
    nlinarith [sq_nonneg c0]

/-- Symmetric 1-bit optimal centroid `c_d = E[|X_1|] = 2 * sphereCoordConst d / (d - 1)`. -/
def oneBitCentroid (d : ℕ) : ℝ :=
  2 * sphereCoordConst d / ((d : ℝ) - 1)

theorem oneBitCentroid_eq (d : ℕ) :
    oneBitCentroid d = 2 * sphereCoordConst d / ((d : ℝ) - 1) := by
  rfl

theorem oneBitCentroid_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ oneBitCentroid d := by
  unfold oneBitCentroid
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact div_nonneg (mul_nonneg (by norm_num) (sphereCoordConst_pos hd).le) hd1.le

theorem oneBitCentroid_le_one {d : ℕ} (hd : 2 ≤ d) : oneBitCentroid d ≤ 1 := by
  have heq : oneBitCentroid d = ∫ x, |x| * sphereCoordPDF d x :=
    (integral_abs_mul_sphereCoordPDF hd).symm
  rw [heq, ← integral_sphereCoordPDF hd]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
      mul_nonneg (abs_nonneg x) (sphereCoordPDF_nonneg hd x))
    (integrable_sphereCoordPDF hd) (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    nlinarith [sphereCoordPDF_nonneg hd x]
  · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero]

/-- Sharp lower bound `d * (oneBitCentroid d)^2 ≥ 2 / π` for every `d ≥ 2` via Wendel's Gamma
inequality. -/
theorem two_div_pi_le_d_mul_oneBitCentroid_sq {d : ℕ} (hd : 2 ≤ d) :
    2 / Real.pi ≤ (d : ℝ) * oneBitCentroid d ^ 2 := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hlo := Real.Gamma_add_one_le_rpow_mul_Gamma_add hx (s := 1 / 2) (by norm_num) (by norm_num)
  have hsh : ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 := by ring
  have h1s : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsh, h1s, Real.Gamma_add_one hx.ne', ← Real.sqrt_eq_rpow] at hlo
  have hG1 : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hx
  have hG2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsq : (((d : ℝ) - 1) / 2 * Real.Gamma (((d : ℝ) - 1) / 2)) ^ 2 ≤
      (Real.sqrt ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlo 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  unfold oneBitCentroid
  rw [sphereCoordConst_eq]
  have hd1_ne : ((d : ℝ) - 1) ≠ 0 := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsp_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
  rw [div_pow, mul_pow, div_pow, mul_pow, hsp_sq]
  have hden_pos : 0 < Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) ^ 2 * ((d : ℝ) - 1) ^ 2 := by
    positivity
  have hrew : (d : ℝ) * (2 ^ 2 * (Real.Gamma ((d : ℝ) / 2) ^ 2 /
      (Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) ^ 2)) / ((d : ℝ) - 1) ^ 2) =
      (4 * (d : ℝ) * Real.Gamma ((d : ℝ) / 2) ^ 2) /
        (Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) ^ 2 * ((d : ℝ) - 1) ^ 2) := by
    field_simp [hpi_pos.ne', hG1.ne', hd1_ne]
    norm_num
  rw [hrew, div_le_div_iff₀ hpi_pos hden_pos]
  nlinarith

/-- Symmetric 1-bit codebook `![-oneBitCentroid d, oneBitCentroid d]`. -/
def oneBitCodebook (d : ℕ) : Fin (2 ^ 1) → ℝ :=
  fun i ↦ if i.val = 0 then -oneBitCentroid d else oneBitCentroid d

theorem oneBitCodebook_apply (d : ℕ) (i : Fin (2 ^ 1)) :
    oneBitCodebook d i = if i.val = 0 then -oneBitCentroid d else oneBitCentroid d := by
  rfl

theorem oneBitCodebook_mem {d : ℕ} (hd : 2 ≤ d) :
    oneBitCodebook d ∈ admissibleCodebooks 1 := by
  have hc0 := oneBitCentroid_nonneg hd
  have hc1 := oneBitCentroid_le_one hd
  refine ⟨?_, ?_⟩
  · intro i j hij
    unfold oneBitCodebook
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    unfold oneBitCodebook
    fin_cases i <;> simp <;> constructor <;> linarith

/-- Exact MSE of the symmetric 1-bit codebook: `1/d - (oneBitCentroid d)^2`. -/
theorem scalarQuantCost_oneBitCodebook {d : ℕ} (hd : 2 ≤ d) :
    scalarQuantCost d 1 (oneBitCodebook d) = 1 / (d : ℝ) - oneBitCentroid d ^ 2 := by
  have hc0 := oneBitCentroid_nonneg hd
  have hpw : ∀ x : ℝ, codebookDist (oneBitCodebook d) x = (|x| - oneBitCentroid d) ^ 2 := by
    intro x
    unfold codebookDist
    have huniv : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (2 ^ 1) ↦
        (x - oneBitCodebook d i) ^ 2) =
        min ((x + oneBitCentroid d) ^ 2) ((x - oneBitCentroid d) ^ 2) := by
      have h1 : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (2 ^ 1) ↦
          (x - oneBitCodebook d i) ^ 2) =
          ({0, 1} : Finset (Fin (2 ^ 1))).inf' (by simp) fun i ↦
            (x - oneBitCodebook d i) ^ 2 := by
        congr 1
      rw [h1, Finset.inf'_insert (by simp), Finset.inf'_singleton]
      simp [oneBitCodebook, sub_neg_eq_add]
    rw [hinf]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact min_eq_right (by nlinarith)
    · rw [abs_of_nonpos hx]
      have : (x + oneBitCentroid d) ^ 2 = (-x - oneBitCentroid d) ^ 2 := by ring
      rw [this]
      exact min_eq_left (by nlinarith)
  unfold scalarQuantCost
  simp_rw [hpw]
  have hexp : ∀ x : ℝ, (|x| - oneBitCentroid d) ^ 2 * sphereCoordPDF d x =
      x ^ 2 * sphereCoordPDF d x - (2 * oneBitCentroid d) * (|x| * sphereCoordPDF d x) +
        oneBitCentroid d ^ 2 * sphereCoordPDF d x := fun x ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hexp]
  have hint_x2 : Integrable (fun x ↦ x ^ 2 * sphereCoordPDF d x) volume := by
    refine (integrable_sphereCoordPDF hd).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (sphereCoordPDF_nonneg hd x))]
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [sphereCoordPDF_nonneg hd x]
    · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero, norm_zero]
  have hint_abs : Integrable (fun x ↦ |x| * sphereCoordPDF d x) volume := by
    refine (integrable_sphereCoordPDF hd).mono'
      (continuous_abs.measurable.mul (measurable_sphereCoordPDF d)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
        (sphereCoordPDF_nonneg hd x))]
      have : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      nlinarith [sphereCoordPDF_nonneg hd x]
    · rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero, norm_zero]
  have hint_sub : Integrable
      (fun x ↦ x ^ 2 * sphereCoordPDF d x - (2 * oneBitCentroid d) * (|x| * sphereCoordPDF d x))
      volume :=
    hint_x2.sub (hint_abs.const_mul (2 * oneBitCentroid d))
  rw [integral_add hint_sub ((integrable_sphereCoordPDF hd).const_mul (oneBitCentroid d ^ 2)),
    integral_sub hint_x2 (hint_abs.const_mul (2 * oneBitCentroid d)),
    integral_const_mul, integral_const_mul,
    integral_sq_mul_sphereCoordPDF hd, integral_abs_mul_sphereCoordPDF hd,
    integral_sphereCoordPDF hd]
  change 1 / (d : ℝ) - 2 * oneBitCentroid d * oneBitCentroid d + oneBitCentroid d ^ 2 * 1 = _
  ring

/-- Refined `b = 1` MSE upper bound for all `d ≥ 2`:
`d * 𝒞(f_X, 1) ≤ 1 - 2 / π` (`≈ 0.3634`, matching Theorem 1's refined `b = 1` bound). -/
theorem d_mul_optimalScalarCost_one_le {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) * optimalScalarCost d 1 ≤ 1 - 2 / Real.pi := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 := optimalScalarCost_le hd 1 (oneBitCodebook_mem hd)
  rw [scalarQuantCost_oneBitCodebook hd] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
  rw [mul_sub, mul_one_div_cancel hd_pos.ne'] at h2
  linarith [two_div_pi_le_d_mul_oneBitCentroid_sq hd]

/-! ### Section 3: Non-asymptotic bound in dimension `d = 2` (arcsine density) -/

/-- For `d = 2`, equal-angle centroids `-cos((k + 1/2) π / 2^b)` yield
`2 * 𝒞(f_X, b) ≤ π^2 / (6 * 4^b) ≤ (√3 * π / 2) / 4^b` for every `b : ℕ`. -/
theorem two_mul_optimalScalarCost_two_le (b : ℕ) :
    (2 : ℝ) * optimalScalarCost 2 b ≤ (Real.sqrt 3 * Real.pi / 2) / (4 : ℝ) ^ b := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  let N : ℕ := 2 ^ b
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let c : Fin (2 ^ b) → ℝ := fun k ↦
    -Real.cos (((k.val : ℝ) + 1 / 2) * Real.pi / (N : ℝ))
  have hc_mem : c ∈ admissibleCodebooks b := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only [c]
      rw [neg_le_neg_iff]
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · have hlt : (j.val : ℝ) + 1 / 2 ≤ (N : ℝ) := by
          have : j.val + 1 ≤ N := j.isLt
          have : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        exact (div_le_iff₀ hN_pos).mpr (by nlinarith [Real.pi_pos])
      · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le) hN_pos.le
        have : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
        linarith
    · intro i
      dsimp only [c]
      exact ⟨by linarith [Real.cos_le_one (((i.val : ℝ) + 1 / 2) * Real.pi / (N : ℝ))],
        by linarith [Real.neg_one_le_cos (((i.val : ℝ) + 1 / 2) * Real.pi / (N : ℝ))]⟩
  have hC2 : sphereCoordConst 2 = 1 / Real.pi := by
    rw [sphereCoordConst_eq]
    have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    have h2 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
    rw [h1, h2, Real.Gamma_one, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  have hcost_eq : scalarQuantCost 2 b c =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, codebookDist c (-Real.cos θ) := by
    unfold scalarQuantCost
    have hsplit : ∫ x, codebookDist c x * sphereCoordPDF 2 x =
        ∫ x in Ioo (-1 : ℝ) 1, codebookDist c x * sphereCoordPDF 2 x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero]
    rw [hsplit]
    -- Change of variables `x = -cos θ` for `θ ∈ (0, π)`.
    have hbij : Set.InjOn (fun θ ↦ -Real.cos θ) (Ioo 0 Real.pi) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hcos : Real.cos θ₁ = Real.cos θ₂ := by linarith
      exact Real.injOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ hcos
    have himg : (fun θ ↦ -Real.cos θ) '' (Ioo 0 Real.pi) = Ioo (-1 : ℝ) 1 := by
      ext x
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
        have hlt1 : Real.cos θ < 1 := by
          have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
            ⟨h0.le, hpi.le⟩ h0
          simpa using h
        have hgt1 : -1 < Real.cos θ := by
          have h := Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩
            (right_mem_Icc.mpr Real.pi_pos.le) hpi
          simpa using h
        exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩
        refine ⟨Real.arccos (-x), ⟨?_, ?_⟩, ?_⟩
        · exact Real.arccos_pos.mpr (by linarith)
        · exact Real.arccos_lt_pi.mpr (by linarith)
        · rw [Real.cos_arccos (by linarith) (by linarith), neg_neg]
    have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        HasDerivWithinAt (fun t ↦ -Real.cos t) (Real.sin θ) (Ioo 0 Real.pi) θ := fun θ _ ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin θ) θ := by
        convert (Real.hasDerivAt_cos θ).const_mul (-1 : ℝ) using 1
        · ext t; ring
        · ring
      exact h.hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hderiv hbij (fun x ↦ codebookDist c x * sphereCoordPDF 2 x)
    rw [himg] at hsub
    rw [hsub, intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hmem : -Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
      rw [← himg]; exact ⟨θ, hθ, rfl⟩
    rw [sphereCoordPDF_of_mem hmem, hC2, smul_eq_mul, abs_of_pos hsin]
    have htrig : 1 - (-Real.cos θ) ^ 2 = Real.sin θ ^ 2 := by
      rw [neg_sq]; linarith [Real.sin_sq_add_cos_sq θ]
    have hexp : (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) := by norm_num
    rw [htrig, hexp, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hsin.le]
    field_simp [hsin.ne', Real.pi_pos.ne']
  have hpi_bound : ∫ θ in (0 : ℝ)..Real.pi, codebookDist c (-Real.cos θ) ≤
      Real.pi ^ 3 / (12 * (4 : ℝ) ^ b) := by
    have hcont : Continuous (fun θ : ℝ ↦ codebookDist c (-Real.cos θ)) :=
      (continuous_codebookDist c).comp Real.continuous_cos.neg
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun θ ↦ codebookDist c (-Real.cos θ)) (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) * Real.pi / (N : ℝ)) (n := N)
      (fun k _ ↦ hcont.intervalIntegrable _ _)
    have h0 : (0 : ℕ) * Real.pi / (N : ℝ) = 0 := by simp
    have hN : (N : ℝ) * Real.pi / (N : ℝ) = Real.pi := by
      rw [mul_div_cancel_left₀ _ hN_pos.ne']
    rw [h0, hN] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    have hcell : ∀ k : Fin N,
        ∫ θ in ((k.val : ℝ) * Real.pi / (N : ℝ))..(((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)),
          codebookDist c (-Real.cos θ) ≤ Real.pi ^ 3 / (12 * (N : ℝ) ^ 3) := by
      intro k
      let a : ℝ := (k.val : ℝ) * Real.pi / (N : ℝ)
      let b' : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)
      let m : ℝ := ((k.val : ℝ) + 1 / 2) * Real.pi / (N : ℝ)
      have hab : a ≤ b' := by
        dsimp only [a, b']
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le) hN_pos.le
        exact_mod_cast Nat.le_succ k.val
      have hpw : ∀ θ ∈ uIcc a b', codebookDist c (-Real.cos θ) ≤ (θ - m) ^ 2 := by
        intro θ _
        refine (codebookDist_le c (-Real.cos θ) k).trans ?_
        have hlip : |-Real.cos θ - c k| ≤ |θ - m| := by
          dsimp only [c, m]
          rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
          exact Real.abs_cos_sub_cos_le θ _
        have h1 : (-Real.cos θ - c k) ^ 2 = |-Real.cos θ - c k| ^ 2 := (sq_abs _).symm
        have h2 : (θ - m) ^ 2 = |θ - m| ^ 2 := (sq_abs _).symm
        rw [h1, h2]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (g := fun θ ↦ (θ - m) ^ 2) hab (hcont.intervalIntegrable a b')
        ((by fun_prop : Continuous fun θ : ℝ ↦ (θ - m) ^ 2).intervalIntegrable a b')
        (fun θ hθ ↦ hpw θ (uIcc_of_le hab ▸ hθ))
      refine hmono.trans_eq ?_
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ (θ - m) ^ 3 / 3) (f' := fun θ ↦ (θ - m) ^ 2) (a := a) (b := b')
        (fun θ _ ↦ by
          have h1 : HasDerivAt (fun t ↦ t - m) 1 θ := (hasDerivAt_id θ).sub_const m
          have h2 := (h1.pow 3).div_const 3
          convert h2 using 1; ring)
        (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b')
      rw [hftc]
      have hbm : b' - m = Real.pi / (2 * (N : ℝ)) := by
        dsimp only [b', m]; push_cast; ring
      have ham : a - m = -(Real.pi / (2 * (N : ℝ))) := by
        dsimp only [a, m]; ring
      rw [hbm, ham]
      ring
    calc
      ∑ k : Fin N, ∫ θ in ((k.val : ℝ) * Real.pi / (N : ℝ))..
            (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)),
          codebookDist c (-Real.cos θ)
        ≤ ∑ _k : Fin N, Real.pi ^ 3 / (12 * (N : ℝ) ^ 3) :=
          Finset.sum_le_sum fun k _ ↦ hcell k
      _ = (N : ℝ) * (Real.pi ^ 3 / (12 * (N : ℝ) ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.pi ^ 3 / (12 * (4 : ℝ) ^ b) := by
          have hN2 : (N : ℝ) ^ 2 = (4 : ℝ) ^ b := by
            dsimp only [N]
            push_cast
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
          have h40 : (4 : ℝ) ^ b ≠ 0 := by positivity
          field_simp [hN0, h40]
          nlinarith [hN2]
  have hmain : (2 : ℝ) * optimalScalarCost 2 b ≤ Real.pi ^ 2 / (6 * (4 : ℝ) ^ b) := by
    have h1 := optimalScalarCost_le (d := 2) (by norm_num) b hc_mem
    rw [hcost_eq] at h1
    have h2 : (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, codebookDist c (-Real.cos θ) ≤
        (1 / Real.pi) * (Real.pi ^ 3 / (12 * (4 : ℝ) ^ b)) :=
      mul_le_mul_of_nonneg_left hpi_bound (by positivity)
    have h3 : (2 : ℝ) * ((1 / Real.pi) * (Real.pi ^ 3 / (12 * (4 : ℝ) ^ b))) =
        Real.pi ^ 2 / (6 * (4 : ℝ) ^ b) := by
      field_simp [Real.pi_pos.ne']
      ring
    linarith [h1, h2, h3]
  refine hmain.trans ?_
  have hpi_lt : Real.pi ≤ 3 * Real.sqrt 3 := by
    have hlt4 : Real.pi < 4 := Real.pi_lt_four
    have h4lt : (4 : ℝ) < 3 * Real.sqrt 3 := by
      have : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ b := by positivity
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac_pos : 0 < Real.pi * (2 * (4 : ℝ) ^ b) := by positivity
  nlinarith [hpi_lt, hfac_pos]

/-! ### Section 4: Non-asymptotic Panter–Dite Bound for `d ≥ 3` -/

/-- Smooth continuous version of `sphereCoordPDF d` on `[-1, 1]` for `d ≥ 3`. -/
private def sphereCoordSmooth (d : ℕ) (x : ℝ) : ℝ :=
  sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)

private lemma sphereCoordSmooth_eq_pdf {d : ℕ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    sphereCoordSmooth d x = sphereCoordPDF d x := by
  unfold sphereCoordSmooth
  rw [sphereCoordPDF_of_mem hx]

private lemma continuousOn_sphereCoordSmooth {d : ℕ} (hd : 3 ≤ d) :
    ContinuousOn (sphereCoordSmooth d) (Icc (-1 : ℝ) 1) := by
  unfold sphereCoordSmooth
  refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun x _ ↦ Or.inr ?_)
  have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Local Panter–Dite inequality extended to ANY subinterval `[a, b] ⊆ [-1, 1]` for `d ≥ 3`. -/
private lemma local_panterDite_sphereCoord {d : ℕ} (hd : 3 ≤ d) {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ c ∈ Icc a b,
      ∫ x in a..b, (x - c) ^ 2 * sphereCoordSmooth d x ≤
        (1 / 12 : ℝ) * (∫ x in a..b, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3 := by
  have hd2 : 2 ≤ d := by omega
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_cont_full : ContinuousOn (sphereCoordSmooth d) (Icc (-1 : ℝ) 1) :=
    continuousOn_sphereCoordSmooth hd
  have hp13_cont_full :
      ContinuousOn (fun x ↦ sphereCoordSmooth d x ^ (1 / 3 : ℝ)) (Icc (-1 : ℝ) 1) :=
    hp_cont_full.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hp_pos_Ioo : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < sphereCoordSmooth d x := fun x hx ↦ by
    rw [sphereCoordSmooth_eq_pdf hx]; exact sphereCoordPDF_pos hd2 hx
  have hp_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (sphereCoordSmooth d)
        (-(((d : ℝ) - 3) * x) * sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 5) / 2)) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
      have h := (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
      convert h using 1; ring
    have hrpow := hinner.rpow_const (p := ((d : ℝ) - 3) / 2) (Or.inl h1x.ne')
    have hmul := hrpow.const_mul (sphereCoordConst d)
    unfold sphereCoordSmooth
    convert hmul using 1
    have hexp : ((d : ℝ) - 3) / 2 - 1 = ((d : ℝ) - 5) / 2 := by ring
    rw [hexp]; ring
  have hlog_anti : AntitoneOn
      (fun x ↦ (-(((d : ℝ) - 3) * x) * sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 5) / 2)) /
        sphereCoordSmooth d x) (Ioo (-1 : ℝ) 1) := by
    have hsimp : ∀ x ∈ Ioo (-1 : ℝ) 1,
        (-(((d : ℝ) - 3) * x) * sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 5) / 2)) /
          sphereCoordSmooth d x = -(((d : ℝ) - 3) * x / (1 - x ^ 2)) := by
      intro x hx
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hC : sphereCoordConst d ≠ 0 := (sphereCoordConst_pos hd2).ne'
      unfold sphereCoordSmooth
      have hpow : (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) =
          (1 - x ^ 2) * (1 - x ^ 2) ^ (((d : ℝ) - 5) / 2) := by
        conv_lhs => rw [show ((d : ℝ) - 3) / 2 = 1 + ((d : ℝ) - 5) / 2 by ring]
        rw [Real.rpow_add h1x, Real.rpow_one]
      have hne : (1 - x ^ 2) ^ (((d : ℝ) - 5) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
      rw [hpow]
      field_simp [hC, hne, h1x.ne']
    intro x hx y hy hxy
    dsimp only
    rw [hsimp x hx, hsimp y hy, neg_le_neg_iff]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    rw [div_le_div_iff₀ hx1 hy1]
    have hdiff : ((d : ℝ) - 3) * y * (1 - x ^ 2) - ((d : ℝ) - 3) * x * (1 - y ^ 2) =
        ((d : ℝ) - 3) * (y - x) * (1 + x * y) := by ring
    have h1xy : 0 ≤ 1 + x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hprod : 0 ≤ ((d : ℝ) - 3) * (y - x) * (1 + x * y) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h1xy
    linarith
  -- Choose `μ = (∫_a^b x f dx) / (∫_a^b f dx)` and approximate `[a, b]` from the interior!
  let Z : ℝ := ∫ x in a..b, sphereCoordSmooth d x
  have hZ_pos : 0 < Z := by
    refine intervalIntegral.integral_pos hab
      (hp_cont_full.mono (Icc_subset_Icc ha hb))
      (fun x hx ↦ by
        rcases eq_or_lt_of_le (ha.trans hx.1.le) with h1 | h1
        · subst h1; unfold sphereCoordSmooth
          have : (1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
          rw [this]; exact mul_nonneg (sphereCoordConst_pos hd2).le (Real.rpow_nonneg le_rfl _)
        · rcases eq_or_lt_of_le (hx.2.trans hb) with h2 | h2
          · subst h2; unfold sphereCoordSmooth
            have : (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
            rw [this]; exact mul_nonneg (sphereCoordConst_pos hd2).le (Real.rpow_nonneg le_rfl _)
          · exact (hp_pos_Ioo x ⟨h1, h2⟩).le)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
        hp_pos_Ioo _ ⟨by linarith, by linarith⟩⟩
  let μ : ℝ := (∫ x in a..b, x * sphereCoordSmooth d x) / Z
  have hμ_mem : μ ∈ Icc a b := by
    have hnn : ∀ x ∈ Icc a b, 0 ≤ sphereCoordSmooth d x := fun x hx ↦ by
      unfold sphereCoordSmooth
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [ha.trans hx.1, hx.2.trans hb]
      exact mul_nonneg (sphereCoordConst_pos hd2).le (Real.rpow_nonneg h1x _)
    constructor
    · rw [le_div_iff₀ hZ_pos]
      rw [show a * Z = ∫ x in a..b, a * sphereCoordSmooth d x from
        (intervalIntegral.integral_const_mul a _).symm]
      have hsub := hp_cont_full.mono (Icc_subset_Icc ha hb)
      exact intervalIntegral.integral_mono_on hab.le
        ((continuousOn_const.mul hsub).intervalIntegrable_of_Icc hab.le)
        ((continuousOn_id.mul hsub).intervalIntegrable_of_Icc hab.le)
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.1 (hnn x hx)
    · rw [div_le_iff₀ hZ_pos]
      rw [show b * Z = ∫ x in a..b, b * sphereCoordSmooth d x from
        (intervalIntegral.integral_const_mul b _).symm]
      have hsub := hp_cont_full.mono (Icc_subset_Icc ha hb)
      exact intervalIntegral.integral_mono_on hab.le
        ((continuousOn_id.mul hsub).intervalIntegrable_of_Icc hab.le)
        ((continuousOn_const.mul hsub).intervalIntegrable_of_Icc hab.le)
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (hnn x hx)
  refine ⟨μ, hμ_mem, ?_⟩
  -- Shrinking sequence `[a_n, b_n] ⊂ (-1, 1)` converging to `[a, b]`:
  -- `a_n = a + δ_n`, `b_n = b - δ_n` with `δ_n = (b - a) / (4 * (n + 1))`.
  let δ : ℕ → ℝ := fun n ↦ (b - a) / (4 * ((n : ℝ) + 1))
  let aN : ℕ → ℝ := fun n ↦ a + δ n
  let bN : ℕ → ℝ := fun n ↦ b - δ n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos (sub_pos.mpr hab) (by positivity)
  have hδ_lt : ∀ n, δ n < (b - a) / 2 := fun n ↦ by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have haN_lt_bN : ∀ n, aN n < bN n := fun n ↦ by dsimp only [aN, bN]; linarith [hδ_lt n]
  have hsub_Ioo : ∀ n, Icc (aN n) (bN n) ⊆ Ioo (-1 : ℝ) 1 := fun n x hx ↦ by
    dsimp only [aN, bN] at hx
    exact ⟨by linarith [ha, hδ_pos n, hx.1], by linarith [hb, hδ_pos n, hx.2]⟩
  have hle_n : ∀ n : ℕ,
      let Zn := ∫ x in aN n..bN n, sphereCoordSmooth d x
      let μn := (∫ x in aN n..bN n, x * sphereCoordSmooth d x) / Zn
      ∫ x in aN n..bN n, (x - μn) ^ 2 * sphereCoordSmooth d x ≤
        (1 / 12 : ℝ) * (∫ x in aN n..bN n, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3 := by
    intro n
    have hloc := local_logConcave_variance_le_cube_third (haN_lt_bN n)
      (hp_cont_full.mono fun x hx ↦ ⟨(hsub_Ioo n hx).1.le, (hsub_Ioo n hx).2.le⟩)
      (fun x hx ↦ hp_pos_Ioo x (hsub_Ioo n hx))
      (fun x hx ↦ hp_deriv x (hsub_Ioo n ⟨hx.1.le, hx.2.le⟩))
      (hlog_anti.mono fun x hx ↦ hsub_Ioo n ⟨hx.1.le, hx.2.le⟩)
    exact hloc.2
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    dsimp only [δ]
    have h1 : Tendsto (fun n : ℕ ↦ (4 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := b - a)).mul h1
  have haN_lim : Tendsto aN atTop (𝓝 a) := by
    simpa [aN] using (tendsto_const_nhds (x := a)).add hδ_lim
  have hbN_lim : Tendsto bN atTop (𝓝 b) := by
    simpa [bN] using (tendsto_const_nhds (x := b)).sub hδ_lim
  -- Helper: continuity of `∫_{aN n}^{bN n} h` for any `h` continuous on `[-1, 1]`.
  have hint_lim : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc (-1 : ℝ) 1) →
      Tendsto (fun n ↦ ∫ x in aN n..bN n, h x) atTop (𝓝 (∫ x in a..b, h x)) := by
    intro h hh
    have hi : IntervalIntegrable h volume (-1 : ℝ) 1 := hh.intervalIntegrable_of_Icc (by norm_num)
    have hiOn : IntegrableOn h (uIcc (-1 : ℝ) 1) volume := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact hh.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hiOn
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hprim
    have hmem_ab : ∀ n, aN n ∈ Icc (-1 : ℝ) 1 ∧ bN n ∈ Icc (-1 : ℝ) 1 := fun n ↦
      ⟨⟨(hsub_Ioo n (left_mem_Icc.mpr (haN_lt_bN n).le)).1.le,
        (hsub_Ioo n (left_mem_Icc.mpr (haN_lt_bN n).le)).2.le⟩,
       ⟨(hsub_Ioo n (right_mem_Icc.mpr (haN_lt_bN n).le)).1.le,
        (hsub_Ioo n (right_mem_Icc.mpr (haN_lt_bN n).le)).2.le⟩⟩
    have ha_mem : a ∈ Icc (-1 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have hb_mem : b ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    have hlim_a : Tendsto (fun n ↦ ∫ x in (-1 : ℝ)..aN n, h x) atTop
        (𝓝 (∫ x in (-1 : ℝ)..a, h x)) :=
      (hprim a ha_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        haN_lim (Eventually.of_forall fun n ↦ (hmem_ab n).1))
    have hlim_b : Tendsto (fun n ↦ ∫ x in (-1 : ℝ)..bN n, h x) atTop
        (𝓝 (∫ x in (-1 : ℝ)..b, h x)) :=
      (hprim b hb_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hbN_lim (Eventually.of_forall fun n ↦ (hmem_ab n).2))
    have hsub_lim := hlim_b.sub hlim_a
    have htarget : (∫ x in (-1 : ℝ)..b, h x) - (∫ x in (-1 : ℝ)..a, h x) = ∫ x in a..b, h x := by
      have hu : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le (by norm_num)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (hu ▸ ha_mem)))
        (hi.mono_set (uIcc_subset_uIcc (hu ▸ ha_mem) (hu ▸ hb_mem)))
      linarith
    rw [htarget] at hsub_lim
    refine hsub_lim.congr fun n ↦ ?_
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
        (by rw [uIcc_of_le (by norm_num)]; exact (hmem_ab n).1)))
      (hi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact (hmem_ab n).1)
        (by rw [uIcc_of_le (by norm_num)]; exact (hmem_ab n).2)))
    linarith
  have hZ_lim := hint_lim hp_cont_full
  have hX_lim :=
    hint_lim (h := fun x ↦ x * sphereCoordSmooth d x) (continuousOn_id.mul hp_cont_full)
  have hX2_lim := hint_lim (h := fun x ↦ x ^ 2 * sphereCoordSmooth d x)
    ((continuousOn_id.pow 2).mul hp_cont_full)
  have hL_lim := hint_lim hp13_cont_full
  have hμ_lim : Tendsto (fun n ↦ (∫ x in aN n..bN n, x * sphereCoordSmooth d x) /
      (∫ x in aN n..bN n, sphereCoordSmooth d x)) atTop (𝓝 μ) :=
    hX_lim.div hZ_lim hZ_pos.ne'
  have hlhs_lim : Tendsto (fun n ↦
      let μn := (∫ x in aN n..bN n, x * sphereCoordSmooth d x) /
        (∫ x in aN n..bN n, sphereCoordSmooth d x)
      ∫ x in aN n..bN n, (x - μn) ^ 2 * sphereCoordSmooth d x)
      atTop (𝓝 (∫ x in a..b, (x - μ) ^ 2 * sphereCoordSmooth d x)) := by
    have hexp_lim :
        Tendsto (fun n ↦
          let μn := (∫ x in aN n..bN n, x * sphereCoordSmooth d x) /
            (∫ x in aN n..bN n, sphereCoordSmooth d x)
          (∫ x in aN n..bN n, x ^ 2 * sphereCoordSmooth d x) -
            2 * μn * (∫ x in aN n..bN n, x * sphereCoordSmooth d x) +
            μn ^ 2 * (∫ x in aN n..bN n, sphereCoordSmooth d x))
        atTop
        (𝓝 ((∫ x in a..b, x ^ 2 * sphereCoordSmooth d x) -
          2 * μ * (∫ x in a..b, x * sphereCoordSmooth d x) + μ ^ 2 * Z)) :=
      (hX2_lim.sub (((tendsto_const_nhds.mul hμ_lim).mul hX_lim))).add ((hμ_lim.pow 2).mul hZ_lim)
    have htarget :
        (∫ x in a..b, x ^ 2 * sphereCoordSmooth d x) -
            2 * μ * (∫ x in a..b, x * sphereCoordSmooth d x) + μ ^ 2 * Z =
          ∫ x in a..b, (x - μ) ^ 2 * sphereCoordSmooth d x := by
      have hp_ab := hp_cont_full.mono (Icc_subset_Icc ha hb)
      have hi0 : IntervalIntegrable (sphereCoordSmooth d) volume a b :=
        hp_ab.intervalIntegrable_of_Icc hab.le
      have hi1 : IntervalIntegrable (fun x ↦ x * sphereCoordSmooth d x) volume a b :=
        (continuousOn_id.mul hp_ab).intervalIntegrable_of_Icc hab.le
      have hi2 : IntervalIntegrable (fun x ↦ x ^ 2 * sphereCoordSmooth d x) volume a b :=
        ((continuousOn_id.pow 2).mul hp_ab).intervalIntegrable_of_Icc hab.le
      have hpw : ∀ x, (x - μ) ^ 2 * sphereCoordSmooth d x =
          x ^ 2 * sphereCoordSmooth d x - (2 * μ) * (x * sphereCoordSmooth d x) +
            μ ^ 2 * sphereCoordSmooth d x := fun x ↦ by ring
      simp_rw [hpw]
      rw [intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * μ))) (hi0.const_mul (μ ^ 2)),
        intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [htarget] at hexp_lim
    refine hexp_lim.congr fun n ↦ ?_
    have hp_n := hp_cont_full.mono fun x hx ↦ ⟨(hsub_Ioo n hx).1.le, (hsub_Ioo n hx).2.le⟩
    have hi0 : IntervalIntegrable (sphereCoordSmooth d) volume (aN n) (bN n) :=
      hp_n.intervalIntegrable_of_Icc (haN_lt_bN n).le
    have hi1 : IntervalIntegrable (fun x ↦ x * sphereCoordSmooth d x) volume (aN n) (bN n) :=
      (continuousOn_id.mul hp_n).intervalIntegrable_of_Icc (haN_lt_bN n).le
    have hi2 : IntervalIntegrable (fun x ↦ x ^ 2 * sphereCoordSmooth d x) volume (aN n) (bN n) :=
      ((continuousOn_id.pow 2).mul hp_n).intervalIntegrable_of_Icc (haN_lt_bN n).le
    dsimp only
    set μn := (∫ x in aN n..bN n, x * sphereCoordSmooth d x) /
      (∫ x in aN n..bN n, sphereCoordSmooth d x)
    have hpw : ∀ x, (x - μn) ^ 2 * sphereCoordSmooth d x =
        x ^ 2 * sphereCoordSmooth d x - (2 * μn) * (x * sphereCoordSmooth d x) +
          μn ^ 2 * sphereCoordSmooth d x := fun x ↦ by ring
    simp_rw [hpw]
    rw [intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * μn))) (hi0.const_mul (μn ^ 2)),
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μn)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hrhs_lim : Tendsto
      (fun n ↦ (1 / 12 : ℝ) * (∫ x in aN n..bN n, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3)
      atTop (𝓝 ((1 / 12 : ℝ) * (∫ x in a..b, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3)) :=
    tendsto_const_nhds.mul (hL_lim.pow 3)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hle_n)

/-- **Non-asymptotic Panter–Dite upper bound for `d ≥ 3` and every `b : ℕ`**:
`𝒞(f_X, b) ≤ (1 / 12) * (∫_{-1}^1 f_X(x)^{1/3} dx)^3 / 4^b`. -/
private lemma optimalScalarCost_le_panterDite {d : ℕ} (hd : 3 ≤ d) (b : ℕ) :
    optimalScalarCost d b ≤
      (1 / 12 : ℝ) * (∫ x in (-1 : ℝ)..1, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3 /
        (4 : ℝ) ^ b := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  have hd2 : 2 ≤ d := by omega
  let N : ℕ := 2 ^ b
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let hp13_cont : ContinuousOn (fun x ↦ sphereCoordSmooth d x ^ (1 / 3 : ℝ)) (Icc (-1 : ℝ) 1) :=
    (continuousOn_sphereCoordSmooth hd).rpow_const fun _ _ ↦ Or.inr (by norm_num)
  let G : ℝ → ℝ := fun x ↦ ∫ t in (-1 : ℝ)..x, sphereCoordSmooth d t ^ (1 / 3 : ℝ)
  let I : ℝ := G 1
  have hG_cont : ContinuousOn G (Icc (-1 : ℝ) 1) := by
    have hiOn : IntegrableOn (fun x ↦ sphereCoordSmooth d x ^ (1 / 3 : ℝ))
        (uIcc (-1 : ℝ) 1) volume := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact hp13_cont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hiOn
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h
  have hG_strict : StrictMonoOn G (Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    have hsub : G y - G x = ∫ t in x..y, sphereCoordSmooth d t ^ (1 / 3 : ℝ) := by
      have hi : IntervalIntegrable (fun t ↦ sphereCoordSmooth d t ^ (1 / 3 : ℝ))
          volume (-1 : ℝ) 1 :=
        hp13_cont.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by norm_num)]; exact hx)))
        (hi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact hx)
          (by rw [uIcc_of_le (by norm_num)]; exact hy)))
      dsimp only [G]; linarith
    have hpos : 0 < ∫ t in x..y, sphereCoordSmooth d t ^ (1 / 3 : ℝ) := by
      refine intervalIntegral.integral_pos hxy (hp13_cont.mono (Icc_subset_Icc hx.1 hy.2))
        (fun t ht ↦ Real.rpow_nonneg (by
          unfold sphereCoordSmooth
          have : 0 ≤ 1 - t ^ 2 := by nlinarith [hx.1.trans ht.1.le, ht.2.trans hy.2]
          exact mul_nonneg (sphereCoordConst_pos hd2).le (Real.rpow_nonneg this _)) _)
        ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, by
          refine Real.rpow_pos_of_pos ?_ _
          rw [sphereCoordSmooth_eq_pdf ⟨by linarith [hx.1], by linarith [hy.2]⟩]
          exact sphereCoordPDF_pos hd2 ⟨by linarith [hx.1], by linarith [hy.2]⟩⟩
    linarith
  have hG_neg1 : G (-1) = 0 := intervalIntegral.integral_same
  have hI_pos : 0 < I := by
    dsimp only [I]; rw [← hG_neg1]
    exact hG_strict (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  -- Partition `[-1, 1]` into `N = 2^b` equal-`G`-step subintervals `t_0 < t_1 < ... < t_N`.
  have hex_t : ∀ k : ℕ, k ≤ N → ∃ t ∈ Icc (-1 : ℝ) 1, G t = (k : ℝ) * I / (N : ℝ) := by
    intro k hk
    have hval : (k : ℝ) * I / (N : ℝ) ∈ Icc (G (-1)) (G 1) := by
      rw [hG_neg1]
      refine ⟨by positivity, ?_⟩
      dsimp only [I]
      rw [div_le_iff₀ hN_pos]
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hG_cont hval
  let t : ℕ → ℝ := fun k ↦ if hk : k ≤ N then (hex_t k hk).choose else 1
  have ht_mem : ∀ k ≤ N, t k ∈ Icc (-1 : ℝ) 1 := fun k hk ↦ by
    dsimp only [t]; simp only [hk, ↓reduceDIte]; exact (hex_t k hk).choose_spec.1
  have ht_G : ∀ k ≤ N, G (t k) = (k : ℝ) * I / (N : ℝ) := fun k hk ↦ by
    dsimp only [t]; simp only [hk, ↓reduceDIte]; exact (hex_t k hk).choose_spec.2
  have ht_0 : t 0 = -1 := by
    apply hG_strict.injOn (ht_mem 0 (Nat.zero_le N)) (left_mem_Icc.mpr (by norm_num))
    rw [ht_G 0 (Nat.zero_le N), hG_neg1]; simp
  have ht_N : t N = 1 := by
    apply hG_strict.injOn (ht_mem N le_rfl) (right_mem_Icc.mpr (by norm_num))
    rw [ht_G N le_rfl, mul_div_cancel_left₀ _ hN_pos.ne']
  have ht_strict : ∀ k < N, t k < t (k + 1) := by
    intro k hk
    by_contra hge; push Not at hge
    have hle := hG_strict.monotoneOn (ht_mem (k + 1) (by omega)) (ht_mem k (by omega)) hge
    rw [ht_G (k + 1) (by omega), ht_G k (by omega)] at hle
    have hgt : (k : ℝ) * I / (N : ℝ) < ((k + 1 : ℕ) : ℝ) * I / (N : ℝ) := by
      refine div_lt_div_of_pos_right ?_ hN_pos
      push_cast; nlinarith
    linarith
  have ht_step : ∀ k < N, ∫ x in t k..t (k + 1), sphereCoordSmooth d x ^ (1 / 3 : ℝ) =
      I / (N : ℝ) := by
    intro k hk
    have hi : IntervalIntegrable (fun x ↦ sphereCoordSmooth d x ^ (1 / 3 : ℝ))
        volume (-1 : ℝ) 1 :=
      hp13_cont.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (by norm_num)]; exact ht_mem k (by omega))))
      (hi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ht_mem k (by omega))
        (by rw [uIcc_of_le (by norm_num)]; exact ht_mem (k + 1) (by omega))))
    have hGt1 : G (t k) = ∫ x in (-1 : ℝ)..t k, sphereCoordSmooth d x ^ (1 / 3 : ℝ) := rfl
    have hGt2 :
        G (t (k + 1)) = ∫ x in (-1 : ℝ)..t (k + 1), sphereCoordSmooth d x ^ (1 / 3 : ℝ) := rfl
    rw [← hGt1, ← hGt2, ht_G k (by omega), ht_G (k + 1) (by omega)] at h1
    push_cast at h1
    have hdiff : ((k : ℝ) + 1) * I / (N : ℝ) - (k : ℝ) * I / (N : ℝ) = I / (N : ℝ) := by ring
    linarith
  -- Choose the local mean centroid `c_k ∈ [t_k, t_{k+1}]` on each cell.
  have hcell : ∀ k : Fin N, ∃ ck ∈ Icc (t k.val) (t (k.val + 1)),
      ∫ x in t k.val..t (k.val + 1), (x - ck) ^ 2 * sphereCoordSmooth d x ≤
        (1 / 12 : ℝ) * (I / (N : ℝ)) ^ 3 := by
    intro k
    have hloc := local_panterDite_sphereCoord hd (ht_mem k.val (by omega)).1
      (ht_mem (k.val + 1) (by omega)).2 (ht_strict k.val k.isLt)
    rwa [ht_step k.val k.isLt] at hloc
  let c : Fin (2 ^ b) → ℝ := fun k ↦ (hcell k).choose
  have hc_mem : c ∈ admissibleCodebooks b := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hi_le : c i ≤ t (i.val + 1) := (hcell i).choose_spec.1.2
        have hj_ge : t j.val ≤ c j := (hcell j).choose_spec.1.1
        have ht_mono : ∀ m n : ℕ, m ≤ n → n ≤ N → t m ≤ t n := by
          intro m n hmn hn
          induction n with
          | zero => simp [Nat.le_zero.mp hmn]
          | succ n ih =>
            rcases hmn.eq_or_lt with rfl | hlt'
            · exact le_rfl
            · exact (ih (by omega) (by omega)).trans (ht_strict n (by omega)).le
        exact hi_le.trans ((ht_mono (i.val + 1) j.val (by omega) (by omega)).trans hj_ge)
    · intro k
      have hk := (hcell k).choose_spec.1
      exact ⟨(ht_mem k.val (by omega)).1.trans hk.1, hk.2.trans (ht_mem (k.val + 1) (by omega)).2⟩
  refine (optimalScalarCost_le hd2 b hc_mem).trans ?_
  -- Upper bound `scalarQuantCost d b c` by summing cell costs over `[t_k, t_{k+1}]`.
  have hcost_eq : scalarQuantCost d b c =
      ∫ x in (-1 : ℝ)..1, codebookDist c x * sphereCoordSmooth d x := by
    unfold scalarQuantCost
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h1 : ∫ x, codebookDist c x * sphereCoordPDF d x =
        ∫ x in Ioo (-1 : ℝ) 1, codebookDist c x * sphereCoordPDF d x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero]
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [sphereCoordSmooth_eq_pdf hx]
  rw [hcost_eq]
  have hcont_cd :
      ContinuousOn (fun x ↦ codebookDist c x * sphereCoordSmooth d x) (Icc (-1 : ℝ) 1) :=
    (continuous_codebookDist c).continuousOn.mul (continuousOn_sphereCoordSmooth hd)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x ↦ codebookDist c x * sphereCoordSmooth d x) (μ := volume) (a := t) (n := N)
    (fun k hk ↦ (hcont_cd.mono (Icc_subset_Icc (ht_mem k (by omega)).1
      (ht_mem (k + 1) (by omega)).2)).intervalIntegrable_of_Icc (ht_strict k hk).le)
  rw [ht_0, ht_N] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  calc
    ∑ k : Fin N, ∫ x in t k.val..t (k.val + 1), codebookDist c x * sphereCoordSmooth d x
      ≤ ∑ k : Fin N, ∫ x in t k.val..t (k.val + 1), (x - c k) ^ 2 * sphereCoordSmooth d x := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have htk := ht_strict k.val k.isLt
        have hsub_k := Icc_subset_Icc (ht_mem k.val (by omega)).1 (ht_mem (k.val + 1) (by omega)).2
        refine intervalIntegral.integral_mono_on htk.le
          ((hcont_cd.mono hsub_k).intervalIntegrable_of_Icc htk.le)
          ((((continuousOn_id.sub continuousOn_const).pow 2).mul
            ((continuousOn_sphereCoordSmooth hd).mono hsub_k)).intervalIntegrable_of_Icc htk.le)
          fun x hx ↦ mul_le_mul_of_nonneg_right (codebookDist_le c x k) ?_
        unfold sphereCoordSmooth
        have hxI := hsub_k hx
        have : 0 ≤ 1 - x ^ 2 := by nlinarith [hxI.1, hxI.2]
        exact mul_nonneg (sphereCoordConst_pos hd2).le (Real.rpow_nonneg this _)
    _ ≤ ∑ _k : Fin N, (1 / 12 : ℝ) * (I / (N : ℝ)) ^ 3 :=
        Finset.sum_le_sum fun k _ ↦ (hcell k).choose_spec.2
    _ = (N : ℝ) * ((1 / 12 : ℝ) * (I / (N : ℝ)) ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (1 / 12 : ℝ) * I ^ 3 / (4 : ℝ) ^ b := by
        have hN2 : (N : ℝ) ^ 2 = (4 : ℝ) ^ b := by
          dsimp only [N]; push_cast
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
        have h40 : (4 : ℝ) ^ b ≠ 0 := by positivity
        field_simp [hN0, h40]
        nlinarith [hN2]

/-! ### Section 5: Exact Beta/Gamma Integral and Master Theorem 1 Bound -/

/-- Closed-form Beta evaluation:
`∫_{-1}^1 (1 - x^2)^((d - 3)/6) dx = √π * Γ((d + 3)/6) / Γ((d + 6)/6)` for `d ≥ 3`. -/
private lemma integral_one_sub_sq_rpow_sixth {d : ℕ} (hd : 3 ≤ d) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (((d : ℝ) - 3) / 6) =
      Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 3) / 6) / Real.Gamma (((d : ℝ) + 6) / 6) := by
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let p : ℝ := ((d : ℝ) + 3) / 6
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  -- Connect to `beta p p = ∫_0^1 t^(p-1) (1 - t)^(p-1) dt`.
  have hbeta_int : ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (p - 1) =
      ProbabilityTheory.beta p p := by
    have h1 := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hp_pos hp_pos
      (fun _ : ℝ ↦ (1 : ℝ))
    have hprob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure p p) :=
      ProbabilityTheory.isProbabilityMeasureBeta hp_pos hp_pos
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have hb_pos := ProbabilityTheory.beta_pos hp_pos hp_pos
    symm at h1
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hb_pos.ne', mul_one] at h1
    exact h1
  -- Change of variables `x = -1 + 2t` (`t ∈ (0, 1)` ↔ `x ∈ (-1, 1)`).
  have hsub : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (((d : ℝ) - 3) / 6) =
      2 * (4 : ℝ) ^ (((d : ℝ) - 3) / 6) *
        ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (p - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hbij : Set.InjOn (fun t : ℝ ↦ -1 + 2 * t) (Ioo 0 1) := fun t₁ _ t₂ _ h ↦ by linarith
    have himg : (fun t : ℝ ↦ -1 + 2 * t) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext x; simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ ↦ -1 + 2 * u) 2 (Ioo 0 1) t := fun t _ ↦ by
      have h := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (-1 : ℝ)
      simpa using h.hasDerivWithinAt
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hderiv hbij (fun x : ℝ ↦ (1 - x ^ 2) ^ (((d : ℝ) - 3) / 6))
    rw [himg] at hchg
    rw [hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul]
    have h1x : 1 - (-1 + 2 * t) ^ 2 = 4 * (t * (1 - t)) := by ring
    have hexp : p - 1 = ((d : ℝ) - 3) / 6 := by dsimp only [p]; ring
    rw [h1x, Real.mul_rpow (by norm_num) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)),
      Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le), hexp]
    ring
  rw [hsub, hbeta_int]
  unfold ProbabilityTheory.beta
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hp_pos
  have h2p : p + p = 2 * p := by ring
  have hp_half : p + 1 / 2 = ((d : ℝ) + 6) / 6 := by dsimp only [p]; ring
  rw [h2p]
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
  have hGph : Real.Gamma (p + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2p : Real.Gamma (2 * p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4pow : 2 * (4 : ℝ) ^ (((d : ℝ) - 3) / 6) = (2 : ℝ) ^ (2 * p - 1) := by
    calc
      (2 : ℝ) * (4 : ℝ) ^ (((d : ℝ) - 3) / 6)
        = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (2 : ℝ)) ^ (((d : ℝ) - 3) / 6) := by norm_num
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * (((d : ℝ) - 3) / 6)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (1 + 2 * (((d : ℝ) - 3) / 6)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (2 * p - 1) := by congr 1; dsimp only [p]; ring
  have h2mul : (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (1 - 2 * p) = 1 := by
    rw [← Real.rpow_add (by norm_num), show 2 * p - 1 + (1 - 2 * p) = 0 by ring, Real.rpow_zero]
  rw [h4pow, ← hp_half]
  have hG2p_eq : Real.Gamma (2 * p) =
      Real.Gamma p * Real.Gamma (p + 1 / 2) / ((2 : ℝ) ^ (1 - 2 * p) * Real.sqrt Real.pi) := by
    have h2ne : (2 : ℝ) ^ (1 - 2 * p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [eq_div_iff (mul_ne_zero h2ne hsp)]
    linarith
  rw [hG2p_eq]
  have h2ne : (2 : ℝ) ^ (1 - 2 * p) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hGp, hGph, hsp, h2ne]
  change (2 : ℝ) ^ (2 * p - 1) * Real.Gamma p * (2 : ℝ) ^ (1 - 2 * p) = Real.Gamma p
  calc
    (2 : ℝ) ^ (2 * p - 1) * Real.Gamma p * (2 : ℝ) ^ (1 - 2 * p)
      = ((2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) ^ (1 - 2 * p)) * Real.Gamma p := by ring
    _ = 1 * Real.Gamma p := by rw [h2mul]
    _ = Real.Gamma p := one_mul _

/-- Sharp Gamma-ratio bound for all `d ≥ 3`:
`(d / 12) * (∫_{-1}^1 f_X(x)^{1/3} dx)^3 ≤ √3 * π / 2`. -/
private lemma panterDite_const_le {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) / 12) * (∫ x in (-1 : ℝ)..1, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3 ≤
      Real.sqrt 3 * Real.pi / 2 := by
  have hd2 : 2 ≤ d := by omega
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hfactor :
      (∫ x in (-1 : ℝ)..1, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3 =
        sphereCoordConst d * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (((d : ℝ) - 3) / 6)) ^ 3 := by
    have hpw : ∀ x ∈ uIcc (-1 : ℝ) 1,
        sphereCoordSmooth d x ^ (1 / 3 : ℝ) =
          sphereCoordConst d ^ (1 / 3 : ℝ) * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 6) := by
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      unfold sphereCoordSmooth
      rw [Real.mul_rpow (sphereCoordConst_pos hd2).le (Real.rpow_nonneg h1x _),
        ← Real.rpow_mul h1x]
      congr 2; ring
    rw [intervalIntegral.integral_congr hpw, intervalIntegral.integral_const_mul, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (sphereCoordConst_pos hd2).le]
    norm_num
  rw [hfactor, integral_one_sub_sq_rpow_sixth hd]
  -- Apply Wendel's inequalities to both Gamma ratios.
  have hx1 : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hW1 := Real.Gamma_add_le_rpow_mul_Gamma hx1 (s := 1 / 2) (by norm_num) (by norm_num)
  rw [show ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 by ring, ← Real.sqrt_eq_rpow] at hW1
  have hG1_pos : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hx1
  have hratio1 : Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) ≤
      Real.sqrt (((d : ℝ) - 1) / 2) := (div_le_iff₀ hG1_pos).mpr hW1
  have hx2 : (0 : ℝ) < ((d : ℝ) + 3) / 6 := by linarith
  have hW2 := Real.Gamma_add_one_le_rpow_mul_Gamma_add hx2 (s := 1 / 2) (by norm_num) (by norm_num)
  rw [show ((d : ℝ) + 3) / 6 + 1 / 2 = ((d : ℝ) + 6) / 6 by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_add_one hx2.ne',
    ← Real.sqrt_eq_rpow] at hW2
  have hG2_pos : 0 < Real.Gamma (((d : ℝ) + 6) / 6) := Real.Gamma_pos_of_pos (by linarith)
  have hratio2 : Real.Gamma (((d : ℝ) + 3) / 6) / Real.Gamma (((d : ℝ) + 6) / 6) ≤
      Real.sqrt (((d : ℝ) + 6) / 6) / (((d : ℝ) + 3) / 6) := by
    rw [div_le_div_iff₀ hG2_pos hx2]
    linarith
  have hC_le : sphereCoordConst d ≤ Real.sqrt (((d : ℝ) - 1) / 2) / Real.sqrt Real.pi := by
    rw [sphereCoordConst_eq, div_mul_eq_div_div, div_right_comm]
    exact div_le_div_of_nonneg_right hratio1 (Real.sqrt_nonneg _)
  have hI_le :
      Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 3) / 6) / Real.Gamma (((d : ℝ) + 6) / 6) ≤
        Real.sqrt Real.pi * (Real.sqrt (((d : ℝ) + 6) / 6) / (((d : ℝ) + 3) / 6)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio2 (Real.sqrt_nonneg _)
  have hstep1 :
      ((d : ℝ) / 12) * (sphereCoordConst d *
          (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 3) / 6) /
            Real.Gamma (((d : ℝ) + 6) / 6)) ^ 3) ≤
        ((d : ℝ) / 12) * ((Real.sqrt (((d : ℝ) - 1) / 2) / Real.sqrt Real.pi) *
          (Real.sqrt Real.pi * (Real.sqrt (((d : ℝ) + 6) / 6) / (((d : ℝ) + 3) / 6))) ^ 3) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul hC_le (pow_le_pow_left₀ (by positivity) hI_le 3) (by positivity)
      (by positivity)
  refine hstep1.trans ?_
  -- Simplify RHS to `(√3 * π / 2) * (d * √(d - 1) * (d + 6)^{3/2} / (d + 3)^3)`.
  have hsp_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_simp :
      ((d : ℝ) / 12) * ((Real.sqrt (((d : ℝ) - 1) / 2) / Real.sqrt Real.pi) *
          (Real.sqrt Real.pi * (Real.sqrt (((d : ℝ) + 6) / 6) / (((d : ℝ) + 3) / 6))) ^ 3) =
        (Real.sqrt 3 * Real.pi / 2) *
          ((d : ℝ) * Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) + 6) ^ 3 /
            ((d : ℝ) + 3) ^ 3) := by
    rw [Real.sqrt_div (by linarith), Real.sqrt_div (by linarith),
      show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hd3_ne : (d : ℝ) + 3 ≠ 0 := by linarith
    have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
    have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
    field_simp [hsp_ne, hs2_ne, hs3_ne, hd3_ne]
    rw [hsp_sq, hs2_4, hs3_4]
    ring
  rw [hsqrt_simp]
  have hfrac_le :
      (d : ℝ) * Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) + 6) ^ 3 / ((d : ℝ) + 3) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsq_le : ((d : ℝ) * Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) + 6) ^ 3) ^ 2 ≤
        (((d : ℝ) + 3) ^ 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm 3 2, pow_mul,
        Real.sq_sqrt (by linarith)]
      have hpoly : (((d : ℝ) + 3) ^ 3) ^ 2 - (d : ℝ) ^ 2 * ((d : ℝ) - 1) * ((d : ℝ) + 6) ^ 3 =
          (d : ℝ) ^ 5 + 45 * (d : ℝ) ^ 4 + 432 * (d : ℝ) ^ 3 + 1431 * (d : ℝ) ^ 2 +
            1458 * (d : ℝ) + 729 := by ring
      have hpos : 0 ≤ (d : ℝ) ^ 5 + 45 * (d : ℝ) ^ 4 + 432 * (d : ℝ) ^ 3 + 1431 * (d : ℝ) ^ 2 +
          1458 * (d : ℝ) + 729 := by positivity
      linarith
    have hnn1 : 0 ≤ (d : ℝ) * Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) + 6) ^ 3 := by
      positivity
    have hnn2 : 0 ≤ ((d : ℝ) + 3) ^ 3 := by positivity
    nlinarith [sq_nonneg (((d : ℝ) + 3) ^ 3 -
      (d : ℝ) * Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) + 6) ^ 3)]
  have hconst_nn : 0 ≤ Real.sqrt 3 * Real.pi / 2 := by positivity
  nlinarith

/-- **Master Non-Asymptotic Scalar Quantization Bound**:
For EVERY dimension `d ≥ 2` and EVERY bit-width `b : ℕ`,
`d * 𝒞(f_X, b) ≤ (√3 * π / 2) / 4^b`. -/
theorem d_mul_optimalScalarCost_le {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    (d : ℝ) * optimalScalarCost d b ≤ (Real.sqrt 3 * Real.pi / 2) / (4 : ℝ) ^ b := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · exact two_mul_optimalScalarCost_two_le b
  · have hd3 : 3 ≤ d := by omega
    have hpd := optimalScalarCost_le_panterDite hd3 b
    have hconst := panterDite_const_le hd3
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ b := by positivity
    calc
      (d : ℝ) * optimalScalarCost d b
        ≤ (d : ℝ) * ((1 / 12 : ℝ) *
            (∫ x in (-1 : ℝ)..1, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3 / (4 : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_left hpd hd_nn
      _ = (((d : ℝ) / 12) * (∫ x in (-1 : ℝ)..1, sphereCoordSmooth d x ^ (1 / 3 : ℝ)) ^ 3) /
            (4 : ℝ) ^ b := by ring
      _ ≤ (Real.sqrt 3 * Real.pi / 2) / (4 : ℝ) ^ b :=
          div_le_div_of_nonneg_right hconst h4_pos.le

end Papers.arxiv_2504_19874
