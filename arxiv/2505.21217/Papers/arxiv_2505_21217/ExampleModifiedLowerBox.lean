module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Papers.arxiv_2505_21217.BoxCounting
public import Papers.arxiv_2505_21217.UpperCorrelation

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Separation of Modified Lower Box and Upper Correlation Dimensions

Formalization of Proposition 3.2 and the reverse separation witness between the lower Minkowski
dimension and upper correlation dimension of a probability measure from Falconer and Zhang,
*Frostman and Fourier characterisations of fractal dimensions*.

For any $0 < t < s < 1$ and ambient dimension $d \ge 1$, we construct a compact dyadic Cantor
set $E \subseteq \mathbb{R}^d$ alternating between single-child (Method 1) and full-branching
(Method 2) stages, together with the natural branching product probability measure $\mu$ on $E$,
satisfying $\underline{\dim}_{\mathrm{MB}} E = \underline{\dim}_{\mathrm{B}} E = t$,
$\overline{\dim}_{\mathrm{C}} E = \dim_{\mathrm{P}} E = s$, and
$\underline{\dim}_{\mathrm{M}} \mu \le t < s = \overline{\dim}_{\mathrm{C}} \mu$.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `exists_compact_and_measure_modifiedLowerBoxDim_and_upperCorrelationDim_euclideanOne`:
  1D compact set $E \subseteq \mathbb{R}^1$ and probability measure $\mu \in \mathcal{P}(E)$
  witnessing Proposition 3.2 together with $\underline{\dim}_{\mathrm{M}} \mu \le t$ and
  $\overline{\dim}_{\mathrm{C}} \mu = s$.
- `exists_compact_modifiedLowerBoxDim_eq_lowerBoxDim_and_upperCorrelationDimSet_eq_packingDim`:
  Proposition 3.2 lifted to $\mathbb{R}^d$ for every $d \ge 1$.
- `exists_lowerMinkowskiDimMeasure_lt_upperCorrelationDim_euclideanOne`:
  reverse separation witness $\underline{\dim}_{\mathrm{M}} \mu < \overline{\dim}_{\mathrm{C}} \mu$
  for the Section 2.1 remark on the incomparability of the two measure dimensions.
-/

public section

namespace Papers.arxiv_2505_21217

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Recursive Stage Sequence and Method-2 Counts -/

section StageSequence

private noncomputable def stageEps (t : ℝ) (k : ℕ) : ℝ := t / ((k : ℝ) + 2)

private lemma stageEps_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < stageEps t k := by
  unfold stageEps; positivity

private lemma stageEps_lt {t : ℝ} (ht : 0 < t) (k : ℕ) : stageEps t k < t := by
  unfold stageEps
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith

private lemma tendsto_stageEps (t : ℝ) : Tendsto (stageEps t) atTop (𝓝 0) := by
  unfold stageEps
  simpa using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_two_rpow_atTop : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atTop atTop := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (fun x : ℝ ↦ (2 : ℝ) ^ x) = fun x : ℝ ↦ Real.exp (Real.log 2 * x) := by
    ext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [heq]
  exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlog)

/-- Recursive triple `(n_{2k}, n_{2k+1}, S_{k+1})` initialized with $n_0 = 0$ and
$n_1 = \lceil 1 / (s - t) \rceil + 1$ so strict monotonicity holds from $k = 0$. -/
private noncomputable def stageBlock (t s : ℝ) : ℕ → ℕ × ℕ × ℕ
  | 0 => let n₁ : ℕ := ⌈(1 : ℝ) / (s - t)⌉₊ + 1; (0, n₁, n₁)
  | k + 1 =>
    let S := (stageBlock t s k).2.2
    let a := ⌊(S : ℝ) / (t - stageEps t (k + 1))⌋₊ + 1
    let b := ⌊((a : ℝ) - (S : ℝ)) / (1 - s)⌋₊
    (a, b, S + (b - a))

private noncomputable def stageA (t s : ℝ) (k : ℕ) : ℕ := (stageBlock t s k).1
private noncomputable def stageB (t s : ℝ) (k : ℕ) : ℕ := (stageBlock t s k).2.1
private noncomputable def stageS (t s : ℝ) (k : ℕ) : ℕ := (stageBlock t s k).2.2

private lemma stageA_succ_bounds {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    (stageA t s (k + 1) : ℝ) * (t - stageEps t (k + 1)) - 1 < (stageS t s k : ℝ) ∧
      (stageS t s k : ℝ) < (stageA t s (k + 1) : ℝ) * (t - stageEps t (k + 1)) := by
  have hte : 0 < t - stageEps t (k + 1) := sub_pos.mpr (stageEps_lt ht (k + 1))
  have hte1 : t - stageEps t (k + 1) < 1 := by linarith [stageEps_pos ht (k + 1)]
  have hq : 0 ≤ (stageS t s k : ℝ) / (t - stageEps t (k + 1)) := by positivity
  change ((⌊(stageS t s k : ℝ) / (t - stageEps t (k + 1))⌋₊ + 1 : ℕ) : ℝ) *
      (t - stageEps t (k + 1)) - 1 < (stageS t s k : ℝ) ∧
    (stageS t s k : ℝ) < ((⌊(stageS t s k : ℝ) / (t - stageEps t (k + 1))⌋₊ + 1 : ℕ) : ℝ) *
      (t - stageEps t (k + 1))
  rw [Nat.cast_add, Nat.cast_one]
  have h1 := (le_div_iff₀ hte).mp (Nat.floor_le hq)
  have h2 := (div_lt_iff₀ hte).mp (Nat.lt_floor_add_one ((stageS t s k : ℝ) / _))
  exact ⟨by nlinarith, h2⟩

private lemma stageBlock_spec {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∀ k : ℕ, stageA t s k < stageB t s k ∧
      ⌈(1 : ℝ) / (s - t)⌉₊ + 1 ≤ stageB t s k ∧
      (stageB t s k : ℝ) * s - 1 < (stageS t s k : ℝ) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by change 0 < ⌈(1 : ℝ) / (s - t)⌉₊ + 1; omega, le_rfl, ?_⟩
    change ((⌈(1 : ℝ) / (s - t)⌉₊ + 1 : ℕ) : ℝ) * s - 1 < ((⌈(1 : ℝ) / (s - t)⌉₊ + 1 : ℕ) : ℝ)
    have hpos : (0 : ℝ) < (⌈(1 : ℝ) / (s - t)⌉₊ + 1 : ℕ) := by positivity
    nlinarith
  | succ k ih =>
    obtain ⟨_, hB_ge, hS_gt⟩ := ih
    have hst : 0 < s - t := sub_pos.mpr hts
    have h1s : 0 < 1 - s := sub_pos.mpr hs
    have hte : 0 < t - stageEps t (k + 1) := sub_pos.mpr (stageEps_lt ht (k + 1))
    have hB_pos : (0 : ℝ) < (stageB t s k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_mul : (1 : ℝ) ≤ (stageB t s k : ℝ) * (s - t) :=
      (div_le_iff₀ hst).mp <| (Nat.le_ceil _).trans <|
        (by push_cast; linarith : (⌈(1 : ℝ) / (s - t)⌉₊ : ℝ) ≤ (⌈(1 : ℝ) / (s - t)⌉₊ + 1 : ℕ)).trans
          (by exact_mod_cast hB_ge)
    have hA_hi := (stageA_succ_bounds ht hts hs k).2
    have hB_lt_A : stageB t s k < stageA t s (k + 1) := by
      have h1 : (stageB t s k : ℝ) * (t - stageEps t (k + 1)) < (stageB t s k : ℝ) * t :=
        mul_lt_mul_of_pos_left (sub_lt_self t (stageEps_pos ht (k + 1))) hB_pos
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (stageB t s k : ℝ) * _ <
        (stageA t s (k + 1) : ℝ) * _) hte.le
    have hA_pos : (0 : ℝ) < (stageA t s (k + 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_mul : (1 : ℝ) ≤ (stageA t s (k + 1) : ℝ) * (s - t) := by
      have hle : (stageB t s k : ℝ) ≤ (stageA t s (k + 1) : ℝ) := by exact_mod_cast hB_lt_A.le
      nlinarith
    have hS_lt_At : (stageS t s k : ℝ) < (stageA t s (k + 1) : ℝ) * t :=
      hA_hi.trans (mul_lt_mul_of_pos_left (sub_lt_self t (stageEps_pos ht (k + 1))) hA_pos)
    have hA_lt_B : stageA t s (k + 1) < stageB t s (k + 1) := by
      change stageA t s (k + 1) < ⌊((stageA t s (k + 1) : ℝ) - (stageS t s k : ℝ)) / (1 - s)⌋₊
      exact Nat.lt_of_succ_le (Nat.le_floor <| by
        rw [Nat.cast_succ, le_div_iff₀ h1s]; nlinarith)
    have hS_gt_succ : (stageB t s (k + 1) : ℝ) * s - 1 < (stageS t s (k + 1) : ℝ) := by
      have h1 : (stageA t s (k + 1) : ℝ) - (stageS t s k : ℝ) <
          ((stageB t s (k + 1) : ℝ) + 1) * (1 - s) :=
        (div_lt_iff₀ h1s).mp (Nat.lt_floor_add_one _)
      change _ < ((stageS t s k + (stageB t s (k + 1) - stageA t s (k + 1)) : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_sub hA_lt_B.le]; nlinarith
    exact ⟨hA_lt_B, hB_ge.trans (hB_lt_A.le.trans hA_lt_B.le), hS_gt_succ⟩

private lemma stageA_lt_stageB {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    stageA t s k < stageB t s k := (stageBlock_spec ht hts hs k).1

private lemma stageB_lt_stageA_succ {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    stageB t s k < stageA t s (k + 1) := by
  obtain ⟨_, hB_ge, hS_gt⟩ := stageBlock_spec ht hts hs k
  have hst : 0 < s - t := sub_pos.mpr hts
  have hte : 0 < t - stageEps t (k + 1) := sub_pos.mpr (stageEps_lt ht (k + 1))
  have hB_pos : (0 : ℝ) < (stageB t s k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_mul : (1 : ℝ) ≤ (stageB t s k : ℝ) * (s - t) :=
    (div_le_iff₀ hst).mp <| (Nat.le_ceil _).trans <|
      (by push_cast; linarith : (⌈(1 : ℝ) / (s - t)⌉₊ : ℝ) ≤ (⌈(1 : ℝ) / (s - t)⌉₊ + 1 : ℕ)).trans
        (by exact_mod_cast hB_ge)
  have h1 : (stageB t s k : ℝ) * (t - stageEps t (k + 1)) < (stageB t s k : ℝ) * t :=
    mul_lt_mul_of_pos_left (sub_lt_self t (stageEps_pos ht (k + 1))) hB_pos
  have hA_hi := (stageA_succ_bounds ht hts hs k).2
  exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (stageB t s k : ℝ) * _ <
    (stageA t s (k + 1) : ℝ) * _) hte.le

private lemma stageS_succ_le_mul_s {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) (k : ℕ) :
    (stageS t s (k + 1) : ℝ) ≤ (stageB t s (k + 1) : ℝ) * s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hA_lt_B := stageA_lt_stageB ht hts hs (k + 1)
  have hS_le_A : (stageS t s k : ℝ) ≤ (stageA t s (k + 1) : ℝ) := by
    have h := (stageA_succ_bounds ht hts hs k).2
    have hte1 : t - stageEps t (k + 1) < 1 := by linarith [stageEps_pos ht (k + 1)]
    nlinarith
  have h1 : (stageB t s (k + 1) : ℝ) * (1 - s) ≤
      (stageA t s (k + 1) : ℝ) - (stageS t s k : ℝ) :=
    (le_div_iff₀ h1s).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hS_le_A) h1s.le))
  change ((stageS t s k + (stageB t s (k + 1) - stageA t s (k + 1)) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Nat.cast_sub hA_lt_B.le]; linarith

private lemma stageA_strictMono {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    StrictMono (stageA t s) :=
  strictMono_nat_of_lt_succ fun k ↦
    (stageA_lt_stageB ht hts hs k).trans (stageB_lt_stageA_succ ht hts hs k)

private lemma stageB_strictMono {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    StrictMono (stageB t s) :=
  strictMono_nat_of_lt_succ fun k ↦
    (stageB_lt_stageA_succ ht hts hs k).trans (stageA_lt_stageB ht hts hs (k + 1))

private noncomputable def isMethod2 (t s : ℝ) (i : ℕ) : Bool :=
  decide (∃ k < i + 1, stageA t s k ≤ i ∧ i < stageB t s k)

private noncomputable def countMethod2 (t s : ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i ↦ isMethod2 t s i = true)).card

private lemma isMethod2_eq_true {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k i : ℕ} (h1 : stageA t s k ≤ i) (h2 : i < stageB t s k) : isMethod2 t s i = true := by
  unfold isMethod2
  exact decide_eq_true ⟨k, Nat.lt_succ_of_le ((stageA_strictMono ht hts hs).id_le k |>.trans h1),
    h1, h2⟩

private lemma isMethod2_eq_false {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {k i : ℕ} (h1 : stageB t s k ≤ i) (h2 : i < stageA t s (k + 1)) : isMethod2 t s i = false := by
  rw [Bool.eq_false_iff]; intro htrue
  unfold isMethod2 at htrue
  rcases of_decide_eq_true htrue with ⟨j, _, hj1, hj2⟩
  rcases le_or_gt j k with hjk | hkj
  · have := (stageB_strictMono ht hts hs).monotone hjk; omega
  · have := (stageA_strictMono ht hts hs).monotone (show k + 1 ≤ j by omega); omega

private lemma countMethod2_add_of_true {t s : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hall : ∀ i, m ≤ i → i < n → isMethod2 t s i = true) :
    countMethod2 t s n = countMethod2 t s m + (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : countMethod2 t s (m + d + 1) = countMethod2 t s (m + d) + 1 := by
      unfold countMethod2
      rw [Finset.range_add_one, Finset.filter_insert,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hall (m + d) (by omega) (by omega)) h),
        Finset.card_insert_of_notMem (by simp)]
    have ih' := ih (by omega) (fun i hi1 hi2 ↦ hall i hi1 (by omega))
    rw [← Nat.add_assoc, hstep, ih']; omega

private lemma countMethod2_eq_of_false {t s : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hnone : ∀ i, m ≤ i → i < n → isMethod2 t s i = false) :
    countMethod2 t s n = countMethod2 t s m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : countMethod2 t s (m + d + 1) = countMethod2 t s (m + d) := by
      unfold countMethod2
      rw [Finset.range_add_one, Finset.filter_insert,
        ite_eq_right_iff.mpr (fun h ↦ by rw [hnone (m + d) (by omega) (by omega)] at h; cases h)]
    rw [← Nat.add_assoc, hstep]
    exact ih (by omega) (fun i hi1 hi2 ↦ hnone i hi1 (by omega))

private lemma countMethod2_stageB_and_stageA_succ {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) :
    ∀ k : ℕ, countMethod2 t s (stageB t s k) = stageS t s k ∧
      countMethod2 t s (stageA t s (k + 1)) = stageS t s k := by
  intro k
  induction k with
  | zero =>
    have hB : countMethod2 t s (stageB t s 0) = stageS t s 0 := by
      have h0 : countMethod2 t s (stageA t s 0) = 0 := by
        change countMethod2 t s 0 = 0; simp [countMethod2]
      have h1 := countMethod2_add_of_true (stageA_lt_stageB ht hts hs 0).le
        (fun i hi1 hi2 ↦ isMethod2_eq_true ht hts hs hi1 hi2)
      rw [h0, zero_add] at h1
      simpa [stageA, stageB, stageS, stageBlock] using h1
    exact ⟨hB, (countMethod2_eq_of_false (stageB_lt_stageA_succ ht hts hs 0).le
      (fun i hi1 hi2 ↦ isMethod2_eq_false ht hts hs hi1 hi2)).trans hB⟩
  | succ k ih =>
    have hB : countMethod2 t s (stageB t s (k + 1)) = stageS t s (k + 1) := by
      have h1 := countMethod2_add_of_true (stageA_lt_stageB ht hts hs (k + 1)).le
        (fun i hi1 hi2 ↦ isMethod2_eq_true ht hts hs hi1 hi2)
      rw [ih.2] at h1; exact h1
    exact ⟨hB, (countMethod2_eq_of_false (stageB_lt_stageA_succ ht hts hs (k + 1)).le
      (fun i hi1 hi2 ↦ isMethod2_eq_false ht hts hs hi1 hi2)).trans hB⟩

private lemma countMethod2_le_const_add_mul_s {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (m : ℕ) : (countMethod2 t s m : ℝ) ≤ (stageA t s 1 : ℝ) + (m : ℝ) * s := by
  by_cases hm : m < stageA t s 1
  · have hle : countMethod2 t s m ≤ m := (Finset.card_filter_le _ _).trans (by simp)
    have h1 : (countMethod2 t s m : ℝ) ≤ (stageA t s 1 : ℝ) := by exact_mod_cast hle.trans hm.le
    have hs0 : (0 : ℝ) ≤ (m : ℝ) * s := mul_nonneg (Nat.cast_nonneg m) (ht.le.trans hts.le)
    linarith
  · push Not at hm
    have hmono := stageA_strictMono ht hts hs
    have hex : ∃ n : ℕ, m < stageA t s n :=
      ⟨m + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hmono.id_le _)⟩
    let n := Nat.find hex
    have hn_gt : m < stageA t s n := Nat.find_spec hex
    have hn_ge : 2 ≤ n := by
      by_contra hlt
      have : n ≤ 1 := by omega
      have := hmono.monotone this; omega
    obtain ⟨j, hj⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hkm1 : stageA t s (j + 1) ≤ m := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex (by omega : j + 1 < n) hlt
    have hkm2 : m < stageA t s (j + 2) := hj ▸ hn_gt
    have hS_le := stageS_succ_le_mul_s ht hts hs j
    have hcm_le : (countMethod2 t s m : ℝ) ≤ (m : ℝ) * s := by
      rcases le_or_gt m (stageB t s (j + 1)) with hmb | hbm
      · have h2 := countMethod2_add_of_true hmb
          (fun i hi1 hi2 ↦ isMethod2_eq_true ht hts hs (hkm1.trans hi1) hi2)
        rw [(countMethod2_stageB_and_stageA_succ ht hts hs (j + 1)).1] at h2
        have hcast : (countMethod2 t s m : ℝ) + ((stageB t s (j + 1) : ℝ) - (m : ℝ)) =
            (stageS t s (j + 1) : ℝ) := by
          rw [← Nat.cast_sub hmb, ← Nat.cast_add]; exact_mod_cast h2.symm
        have hbm_cast : (m : ℝ) ≤ (stageB t s (j + 1) : ℝ) := by exact_mod_cast hmb
        nlinarith
      · have h1 := countMethod2_eq_of_false hbm.le
          (fun i hi1 hi2 ↦ isMethod2_eq_false ht hts hs hi1 (hi2.trans hkm2))
        rw [h1, (countMethod2_stageB_and_stageA_succ ht hts hs (j + 1)).1]
        have hbm_cast : (stageB t s (j + 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbm.le
        nlinarith
    have ha0 : (0 : ℝ) ≤ (stageA t s 1 : ℝ) := Nat.cast_nonneg _
    linarith

private lemma countMethod2_ge_eventually {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (m : ℝ) * (t - ε') - 1 < (countMethod2 t s m : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_stageEps t).eventually (gt_mem_nhds hε'))
  refine ⟨stageB t s K, fun m hm ↦ ?_⟩
  have hmonoB := stageB_strictMono ht hts hs
  have hex : ∃ n : ℕ, m < stageB t s n :=
    ⟨m + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hmonoB.id_le _)⟩
  let n := Nat.find hex
  have hn_gt : m < stageB t s n := Nat.find_spec hex
  have hn_ge : K + 1 ≤ n := by
    by_contra hlt
    have := hmonoB.monotone (show n ≤ K by omega); omega
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hm_ge : stageB t s j ≤ m := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (by omega : j < n) hlt
  have hεn : stageEps t (j + 1) < ε' := hK (j + 1) (by omega)
  have hA_lo := (stageA_succ_bounds ht hts hs j).1
  have hte_pos : 0 < t - stageEps t (j + 1) := sub_pos.mpr (stageEps_lt ht (j + 1))
  have hte_lt1 : t - stageEps t (j + 1) < 1 := by linarith [stageEps_pos ht (j + 1)]
  rcases le_or_gt m (stageA t s (j + 1)) with hma | ham
  · have hcm := (countMethod2_eq_of_false hm_ge
      (fun i hi1 hi2 ↦ isMethod2_eq_false ht hts hs hi1 (hi2.trans_le hma))).trans
      (countMethod2_stageB_and_stageA_succ ht hts hs j).1
    rw [hcm]
    have hma_cast : (m : ℝ) ≤ (stageA t s (j + 1) : ℝ) := by exact_mod_cast hma
    nlinarith
  · have hcm := countMethod2_add_of_true ham.le
      (fun i hi1 hi2 ↦ isMethod2_eq_true ht hts hs hi1 (hi2.trans (hj ▸ hn_gt)))
    rw [(countMethod2_stageB_and_stageA_succ ht hts hs j).2] at hcm
    rw [hcm, Nat.cast_add, Nat.cast_sub ham.le]
    have ham_cast : (stageA t s (j + 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham.le
    nlinarith

end StageSequence

/-! ### 2. Binary Cantor Set and Product Measure on `EuclideanSpace ℝ (Fin 1)` -/

section CantorConstruction

private def toEucOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

private lemma isometry_toEucOne : Isometry toEucOne :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp [toEucOne, Real.dist_eq, Real.sqrt_sq_eq_abs]

private noncomputable def binVal (ω : ℕ → Bool) : ℝ :=
  ∑' i : ℕ, if ω i then (2 : ℝ)⁻¹ ^ (i + 1) else 0

private def prefixNat (ω : ℕ → Bool) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if ω i then 2 ^ (m - 1 - i) else 0

private noncomputable def prefixVal (ω : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, if ω i then (2 : ℝ)⁻¹ ^ (i + 1) else 0

private lemma summable_inv_two_pow_succ : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
    (add_left_injective 1)

private lemma tsum_inv_two_pow_add (m : ℕ) :
    (∑' r : ℕ, (2 : ℝ)⁻¹ ^ (m + r + 1)) = (2 : ℝ)⁻¹ ^ m := by
  have heq : (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + r + 1)) =
      fun r : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1)) * (2 : ℝ)⁻¹ ^ r := by
    ext r; rw [← pow_add]; congr 1; omega
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1),
    pow_succ]
  ring

private lemma summable_binTerm (ω : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if ω i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_inv_two_pow_succ

private lemma continuous_binVal : Continuous binVal :=
  continuous_tsum (fun i ↦ Continuous.comp
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (2 : ℝ)⁻¹ ^ (i + 1) else 0))
    (continuous_apply i)) summable_inv_two_pow_succ fun _ _ ↦ by
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity

private lemma prefixVal_eq_prefixNat_mul (ω : ℕ → Bool) (m : ℕ) :
    prefixVal ω m = (prefixNat ω m : ℝ) * (2 : ℝ)⁻¹ ^ m := by
  unfold prefixVal prefixNat
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  split_ifs
  · push_cast
    conv_rhs =>
      rw [inv_pow, show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1 - i) * (2 : ℝ) ^ (i + 1) by
        rw [← pow_add]; congr 1; omega, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, ← inv_pow]
  · simp

private def validSeq (t s : ℝ) : Set (ℕ → Bool) :=
  {ω | ∀ i : ℕ, isMethod2 t s i = false → ω i = false}

private lemma isClosed_validSeq (t s : ℝ) : IsClosed (validSeq t s) := by
  have heq : validSeq t s = ⋂ i : ℕ, (fun ω : ℕ → Bool ↦ ω i) ⁻¹'
      {b : Bool | isMethod2 t s i = false → b = false} := by ext ω; simp [validSeq]
  rw [heq]; exact isClosed_iInter fun i ↦ (isClosed_discrete _).preimage (continuous_apply i)

private lemma binVal_mem_Ico {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {ω : ℕ → Bool} (hω : ω ∈ validSeq t s) (m : ℕ) :
    prefixVal ω m ≤ binVal ω ∧ binVal ω < prefixVal ω m + (2 : ℝ)⁻¹ ^ m := by
  have hsplit : binVal ω = prefixVal ω m +
      ∑' r : ℕ, if ω (r + m) then (2 : ℝ)⁻¹ ^ (r + m + 1) else 0 :=
    ((summable_binTerm ω).sum_add_tsum_nat_add m).symm
  have htail_nonneg : 0 ≤ ∑' r : ℕ, if ω (r + m) then (2 : ℝ)⁻¹ ^ (r + m + 1) else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  refine ⟨by linarith, ?_⟩
  let r₀ : ℕ := stageB t s m - m
  have hr₀_eq : r₀ + m = stageB t s m :=
    Nat.sub_add_cancel ((stageB_strictMono ht hts hs).id_le m)
  have hω0 : ω (r₀ + m) = false := hω (r₀ + m) <| by
    rw [hr₀_eq]; exact isMethod2_eq_false ht hts hs le_rfl (stageB_lt_stageA_succ ht hts hs m)
  have hsum_tail : Summable (fun r : ℕ ↦ if ω (r + m) then (2 : ℝ)⁻¹ ^ (r + m + 1) else 0) :=
    (summable_binTerm ω).comp_injective (add_left_injective m)
  have hsum_geom : Summable (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (r + m + 1)) :=
    summable_inv_two_pow_succ.comp_injective (add_left_injective m)
  have hsum_ind : Summable (fun r : ℕ ↦ if r = r₀ then (2 : ℝ)⁻¹ ^ (r₀ + m + 1) else 0) :=
    summable_of_ne_finset_zero (s := {r₀}) fun r hr ↦ by simp_all
  have h_ite : (∑' r : ℕ, if r = r₀ then (2 : ℝ)⁻¹ ^ (r₀ + m + 1) else 0) =
      (2 : ℝ)⁻¹ ^ (r₀ + m + 1) := tsum_ite_eq _ _
  have hgeom_eq : (∑' r : ℕ, (2 : ℝ)⁻¹ ^ (r + m + 1)) = (2 : ℝ)⁻¹ ^ m := by
    simpa [Nat.add_comm] using tsum_inv_two_pow_add m
  have hle : (∑' r : ℕ, if ω (r + m) then (2 : ℝ)⁻¹ ^ (r + m + 1) else 0) +
      (2 : ℝ)⁻¹ ^ (r₀ + m + 1) ≤ (2 : ℝ)⁻¹ ^ m := by
    rw [← hgeom_eq, ← h_ite, ← hsum_tail.tsum_add hsum_ind]
    refine Summable.tsum_le_tsum (fun r ↦ ?_) (hsum_tail.add hsum_ind) hsum_geom
    by_cases hr : r = r₀
    · subst hr; simp [hω0]
    · simp only [hr, ite_false, add_zero]; split_ifs <;> [exact le_rfl; positivity]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (r₀ + m + 1) := by positivity
  linarith

private lemma binVal_injOn_validSeq {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    Set.InjOn binVal (validSeq t s) := by
  intro ω₁ hω₁ ω₂ hω₂ heq
  by_contra hne
  classical
  have hex : ∃ i, ω₁ i ≠ ω₂ i := Function.ne_iff.mp hne
  let i₀ := Nat.find hex
  have hi₀ : ω₁ i₀ ≠ ω₂ i₀ := Nat.find_spec hex
  have hlt_eq : ∀ j < i₀, ω₁ j = ω₂ j := fun j hj ↦ by
    by_contra hneq; exact Nat.find_min hex hj hneq
  have hlt_case : ∀ u v : ℕ → Bool, u ∈ validSeq t s → v ∈ validSeq t s →
      (∀ j < i₀, u j = v j) → u i₀ = false → v i₀ = true → binVal u < binVal v := by
    intro u v hu hv hpre hu0 hv0
    have hbu := (binVal_mem_Ico ht hts hs hu (i₀ + 1)).2
    have hbv := (binVal_mem_Ico ht hts hs hv (i₀ + 1)).1
    have hrel : prefixVal u (i₀ + 1) + (2 : ℝ)⁻¹ ^ (i₀ + 1) = prefixVal v (i₀ + 1) := by
      unfold prefixVal
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hu0, hv0]
      simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]]
    linarith
  cases h1 : ω₁ i₀ <;> cases h2 : ω₂ i₀
  · exact hi₀ (h1.trans h2.symm)
  · exact absurd heq (hlt_case ω₁ ω₂ hω₁ hω₂ hlt_eq h1 h2).ne
  · exact absurd heq.symm
      (hlt_case ω₂ ω₁ hω₂ hω₁ (fun j hj ↦ (hlt_eq j hj).symm) h2 h1).ne
  · exact hi₀ (h1.trans h2.symm)

private def padPrefix {m : ℕ} (p : Fin m → Bool) : ℕ → Bool :=
  fun i ↦ if h : i < m then p ⟨i, h⟩ else false

private lemma binVal_padPrefix {m : ℕ} (p : Fin m → Bool) :
    binVal (padPrefix p) = prefixVal (padPrefix p) m := by
  have h := (summable_binTerm (padPrefix p)).sum_add_tsum_nat_add m
  have hzero : (∑' r : ℕ, if padPrefix p (r + m) then (2 : ℝ)⁻¹ ^ (r + m + 1) else 0) = 0 := by
    convert tsum_zero with r
    have : ¬ (r + m < m) := by omega
    simp [padPrefix, this]
  change (prefixVal (padPrefix p) m) +
      (∑' r : ℕ, if padPrefix p (r + m) then (2 : ℝ)⁻¹ ^ (r + m + 1) else 0) =
      binVal (padPrefix p) at h
  rw [hzero, add_zero] at h
  exact h.symm

private lemma eq_on_lt_of_prefixNat_eq {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    {ω₁ ω₂ : ℕ → Bool} (hω₁ : ω₁ ∈ validSeq t s) (hω₂ : ω₂ ∈ validSeq t s) {m : ℕ}
    (heq : prefixNat ω₁ m = prefixNat ω₂ m) : ∀ i < m, ω₁ i = ω₂ i := by
  let u₁ := padPrefix (fun i : Fin m ↦ ω₁ i.1)
  let u₂ := padPrefix (fun i : Fin m ↦ ω₂ i.1)
  have hu₁ : u₁ ∈ validSeq t s := fun i hi ↦ by
    unfold u₁ padPrefix; split_ifs with h
    · exact hω₁ i hi
    · rfl
  have hu₂ : u₂ ∈ validSeq t s := fun i hi ↦ by
    unfold u₂ padPrefix; split_ifs with h
    · exact hω₂ i hi
    · rfl
  have hbin : binVal u₁ = binVal u₂ := by
    rw [binVal_padPrefix, binVal_padPrefix, prefixVal_eq_prefixNat_mul,
      prefixVal_eq_prefixNat_mul]
    have h1 : prefixNat u₁ m = prefixNat ω₁ m :=
      Finset.sum_congr rfl fun i hi ↦ by simp [u₁, padPrefix, Finset.mem_range.mp hi]
    have h2 : prefixNat u₂ m = prefixNat ω₂ m :=
      Finset.sum_congr rfl fun i hi ↦ by simp [u₂, padPrefix, Finset.mem_range.mp hi]
    rw [h1, h2, heq]
  have hu_eq := binVal_injOn_validSeq ht hts hs hu₁ hu₂ hbin
  intro i hi
  have := congrFun hu_eq i
  simpa [u₁, u₂, padPrefix, hi] using this

private noncomputable def cantorSet1 (t s : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  (toEucOne ∘ binVal) '' validSeq t s

private lemma isCompact_cantorSet1 (t s : ℝ) : IsCompact (cantorSet1 t s) :=
  (isClosed_validSeq t s).isCompact.image (isometry_toEucOne.continuous.comp continuous_binVal)

private noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def coordMeasure (t s : ℝ) (i : ℕ) : Measure Bool :=
  if isMethod2 t s i then fairCoin else Measure.dirac false

private lemma isProbabilityMeasure_coordMeasure (t s : ℝ) (i : ℕ) :
    IsProbabilityMeasure (coordMeasure t s i) := by
  unfold coordMeasure; split_ifs
  · exact isProbabilityMeasure_fairCoin
  · infer_instance

private noncomputable def prodMeasure (t s : ℝ) : Measure (ℕ → Bool) :=
  let _ : ∀ i : ℕ, IsProbabilityMeasure (coordMeasure t s i) :=
    isProbabilityMeasure_coordMeasure t s
  Measure.infinitePi (coordMeasure t s)

private lemma isProbabilityMeasure_prodMeasure (t s : ℝ) :
    IsProbabilityMeasure (prodMeasure t s) := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (coordMeasure t s i) :=
    isProbabilityMeasure_coordMeasure t s
  unfold prodMeasure; infer_instance

private noncomputable def cantorMeasure1 (t s : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (prodMeasure t s).map (toEucOne ∘ binVal)

private lemma measurable_toEucOne_binVal : Measurable (toEucOne ∘ binVal) :=
  (isometry_toEucOne.continuous.comp continuous_binVal).measurable

private lemma isProbabilityMeasure_cantorMeasure1 (t s : ℝ) :
    IsProbabilityMeasure (cantorMeasure1 t s) := by
  let _ := isProbabilityMeasure_prodMeasure t s
  exact ⟨by rw [cantorMeasure1, Measure.map_apply measurable_toEucOne_binVal MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma prodMeasure_validSeq (t s : ℝ) : prodMeasure t s (validSeq t s) = 1 := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (coordMeasure t s i) :=
    isProbabilityMeasure_coordMeasure t s
  have heq : validSeq t s =
      Set.univ.pi (fun i : ℕ ↦ if isMethod2 t s i then Set.univ else {false}) := by
    ext ω
    simp only [validSeq, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i; split_ifs with hi
      · trivial
      · exact h i (Bool.eq_false_iff.mpr hi)
    · intro h i hi; have := h i; simpa [hi] using this
  rw [heq, prodMeasure,
    Measure.infinitePi_pi_univ (μ := coordMeasure t s) (fun _ ↦ by split_ifs <;> simp)]
  have h1 : ∀ i : ℕ, coordMeasure t s i (if isMethod2 t s i then Set.univ else {false}) = 1 := by
    intro i; unfold coordMeasure; split_ifs
    · exact isProbabilityMeasure_fairCoin.measure_univ
    · simp
  simp only [h1, tprod_one]

private lemma prodMeasure_validSeq_compl (t s : ℝ) : prodMeasure t s (validSeq t s)ᶜ = 0 := by
  let _ := isProbabilityMeasure_prodMeasure t s
  rw [measure_compl (isClosed_validSeq t s).measurableSet (measure_ne_top _ _),
    measure_univ, prodMeasure_validSeq, tsub_self]

private lemma cantorMeasure1_mem_probMeasuresOn (t s : ℝ) :
    cantorMeasure1 t s ∈ probMeasuresOn (cantorSet1 t s) := by
  let _ := isProbabilityMeasure_cantorMeasure1 t s
  rw [mem_probMeasuresOn_iff_measure_eq_one (isCompact_cantorSet1 t s).isClosed.measurableSet]
  refine ⟨inferInstance, le_antisymm prob_le_one ?_⟩
  rw [cantorMeasure1, Measure.map_apply measurable_toEucOne_binVal
    (isCompact_cantorSet1 t s).isClosed.measurableSet]
  calc (1 : ℝ≥0∞) = prodMeasure t s (validSeq t s) := (prodMeasure_validSeq t s).symm
    _ ≤ prodMeasure t s ((toEucOne ∘ binVal) ⁻¹' cantorSet1 t s) :=
      measure_mono (Set.subset_preimage_image _ _)

private lemma prodMeasure_prefix_eq {t s : ℝ} {ω : ℕ → Bool} (hω : ω ∈ validSeq t s) (m : ℕ) :
    prodMeasure t s {ω' : ℕ → Bool | ∀ i < m, ω' i = ω i} =
      (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (coordMeasure t s i) :=
    isProbabilityMeasure_coordMeasure t s
  have heq : {ω' : ℕ → Bool | ∀ i < m, ω' i = ω i} =
      Set.pi (Finset.range m : Set ℕ) (fun i ↦ {ω i}) := by ext ω'; simp
  rw [heq, prodMeasure,
    Measure.infinitePi_pi (μ := coordMeasure t s) (s := Finset.range m) (fun _ _ ↦ by simp)]
  have hterm : ∀ i ∈ Finset.range m,
      coordMeasure t s i {ω i} = if isMethod2 t s i = true then (2⁻¹ : ℝ≥0∞) else 1 := by
    intro i _; unfold coordMeasure; split_ifs with hi
    · cases ω i <;> simp [fairCoin]
    · rw [hω i (Bool.eq_false_iff.mpr hi)]; simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]; rfl

private lemma cantorMeasure1_singleton_eq_zero {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (x : EuclideanSpace ℝ (Fin 1)) : cantorMeasure1 t s {x} = 0 := by
  rw [cantorMeasure1, Measure.map_apply measurable_toEucOne_binVal (measurableSet_singleton x)]
  have hsub : (toEucOne ∘ binVal) ⁻¹' {x} ⊆
      ((toEucOne ∘ binVal) ⁻¹' {x} ∩ validSeq t s) ∪ (validSeq t s)ᶜ := by
    intro ω hω; by_cases hv : ω ∈ validSeq t s
    · exact Or.inl ⟨hω, hv⟩
    · exact Or.inr hv
  have hsubsing : ((toEucOne ∘ binVal) ⁻¹' {x} ∩ validSeq t s).Subsingleton := fun ω₁ ⟨h1, hv1⟩ ω₂
    ⟨h2, hv2⟩ ↦ binVal_injOn_validSeq ht hts hs hv1 hv2
      (isometry_toEucOne.injective ((Set.mem_singleton_iff.mp h1).trans
        (Set.mem_singleton_iff.mp h2).symm))
  have h0 : prodMeasure t s ((toEucOne ∘ binVal) ⁻¹' {x} ∩ validSeq t s) = 0 := by
    rcases hsubsing.eq_empty_or_singleton with he | ⟨ω₀, hω₀⟩
    · rw [he, measure_empty]
    · rw [hω₀]
      have hω₀v : ω₀ ∈ validSeq t s := ((Set.ext_iff.mp hω₀ ω₀).mpr (Set.mem_singleton ω₀)).2
      refine le_antisymm (ge_of_tendsto'
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0∞)) (by norm_num))
          fun k ↦ ?_) zero_le
      have hS_ge : k ≤ countMethod2 t s (stageB t s k) := by
        rw [(countMethod2_stageB_and_stageA_succ ht hts hs k).1]
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          change k + 1 ≤ stageS t s k + (stageB t s (k + 1) - stageA t s (k + 1))
          have := stageA_lt_stageB ht hts hs (k + 1); omega
      calc prodMeasure t s {ω₀}
          ≤ prodMeasure t s {ω' | ∀ i < stageB t s k, ω' i = ω₀ i} :=
            measure_mono fun ω' h' ↦ by rw [Set.mem_singleton_iff.mp h']; exact fun _ _ ↦ rfl
        _ = (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s (stageB t s k)) := prodMeasure_prefix_eq hω₀v _
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := pow_le_pow_right_of_le_one' (by norm_num) hS_ge
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (by rw [h0, prodMeasure_validSeq_compl, add_zero]))) zero_le

private lemma cantorMeasure1_closedBall_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : r < (2 : ℝ)⁻¹ ^ (m + 1)) :
    cantorMeasure1 t s (Metric.closedBall x r) ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
  have hcube : ∀ j : Fin 1 → ℤ,
      cantorMeasure1 t s (euclideanDyadicCube m j) ≤ (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
    intro j
    rw [cantorMeasure1, Measure.map_apply measurable_toEucOne_binVal
      (measurableSet_euclideanDyadicCube m j)]
    let A : Set (ℕ → Bool) := {ω ∈ validSeq t s | (prefixNat ω m : ℤ) = j 0}
    let pt : EuclideanSpace ℝ (Fin 1) := toEucOne (((j 0 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)
    have hsub : (toEucOne ∘ binVal) ⁻¹' euclideanDyadicCube m j ⊆
        A ∪ ((toEucOne ∘ binVal) ⁻¹' {pt} ∪ (validSeq t s)ᶜ) := fun ω hω ↦ by
      by_cases hv : ω ∈ validSeq t s
      · have hmem : binVal ω ∈
            Set.Ioc ((j 0 : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j 0 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) := by
          simpa [mem_euclideanDyadicCube_iff, toEucOne] using hω 0
        have hbr := binVal_mem_Ico ht hts hs hv m
        rw [prefixVal_eq_prefixNat_mul] at hbr
        have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
        rcases lt_trichotomy (prefixNat ω m : ℤ) (j 0) with hlt | heq | hgt
        · have : (prefixNat ω m : ℝ) + 1 ≤ (j 0 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
          nlinarith [hmem.1]
        · exact Or.inl ⟨hv, heq⟩
        · have : (j 0 : ℝ) + 1 ≤ (prefixNat ω m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          have hbeq : binVal ω = ((j 0 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m :=
            le_antisymm hmem.2 (by nlinarith)
          exact Or.inr (Or.inl (by simp [pt, hbeq]))
      · exact Or.inr (Or.inr hv)
    have hpt0 : prodMeasure t s ((toEucOne ∘ binVal) ⁻¹' {pt}) = 0 := by
      have := cantorMeasure1_singleton_eq_zero ht hts hs pt
      rwa [cantorMeasure1, Measure.map_apply measurable_toEucOne_binVal
        (measurableSet_singleton pt)] at this
    have hA_le : prodMeasure t s A ≤ (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
      by_cases hne : A.Nonempty
      · obtain ⟨ω₁, hω₁v, hω₁j⟩ := hne
        have hA_sub : A ⊆ {ω' : ℕ → Bool | ∀ i < m, ω' i = ω₁ i} := fun ω' ⟨hω'v, hω'j⟩ ↦
          eq_on_lt_of_prefixNat_eq ht hts hs hω'v hω₁v (by exact_mod_cast hω'j.trans hω₁j.symm)
        exact (measure_mono hA_sub).trans_eq (prodMeasure_prefix_eq hω₁v m)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
    calc prodMeasure t s ((toEucOne ∘ binVal) ⁻¹' euclideanDyadicCube m j)
        ≤ prodMeasure t s (A ∪ ((toEucOne ∘ binVal) ⁻¹' {pt} ∪ (validSeq t s)ᶜ)) :=
          measure_mono hsub
      _ ≤ prodMeasure t s A +
          (prodMeasure t s ((toEucOne ∘ binVal) ⁻¹' {pt}) + prodMeasure t s (validSeq t s)ᶜ) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ = prodMeasure t s A := by rw [hpt0, prodMeasure_validSeq_compl, add_zero, add_zero]
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := hA_le
  calc cantorMeasure1 t s (Metric.closedBall x r)
      ≤ cantorMeasure1 t s (⋃ j ∈ adjacentDyadicIndices m x, euclideanDyadicCube m j) :=
        measure_mono ((closedBall_subset_interior_biUnion_adjacentDyadicIndices hr).trans
          interior_subset)
    _ ≤ ∑ j ∈ adjacentDyadicIndices m x, cantorMeasure1 t s (euclideanDyadicCube m j) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ adjacentDyadicIndices m x, (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) :=
        Finset.sum_le_sum fun j _ ↦ hcube j
    _ = 2 * (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
        rw [Finset.sum_const, card_adjacentDyadicIndices]; simp

private lemma le_cantorMeasure1_closedBall {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (m : ℕ) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ cantorSet1 t s) :
    (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) ≤
      cantorMeasure1 t s (Metric.closedBall x ((2 : ℝ)⁻¹ ^ m)) := by
  obtain ⟨ω, hωv, rfl⟩ := hx
  rw [cantorMeasure1, Measure.map_apply measurable_toEucOne_binVal
    Metric.isClosed_closedBall.measurableSet]
  let cyl : Set (ℕ → Bool) := {ω' : ℕ → Bool | ∀ i < m, ω' i = ω i}
  have hsub : cyl ∩ validSeq t s ⊆
      (toEucOne ∘ binVal) ⁻¹' Metric.closedBall (toEucOne (binVal ω)) ((2 : ℝ)⁻¹ ^ m) := by
    intro ω' ⟨hpre, hω'v⟩
    change dist (toEucOne (binVal ω')) (toEucOne (binVal ω)) ≤ (2 : ℝ)⁻¹ ^ m
    rw [isometry_toEucOne.dist_eq, Real.dist_eq]
    have h1 := binVal_mem_Ico ht hts hs hωv m
    have h2 := binVal_mem_Ico ht hts hs hω'v m
    rw [show prefixVal ω' m = prefixVal ω m from
      Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcyl : prodMeasure t s cyl ≤ prodMeasure t s (cyl ∩ validSeq t s) := by
    have hsub' : cyl ⊆ (cyl ∩ validSeq t s) ∪ (validSeq t s)ᶜ := by
      intro ω' h'; by_cases hv : ω' ∈ validSeq t s
      · exact Or.inl ⟨h', hv⟩
      · exact Or.inr hv
    exact (measure_mono hsub').trans <|
      (measure_union_le _ _).trans_eq (by rw [prodMeasure_validSeq_compl, add_zero])
  exact (prodMeasure_prefix_eq hωv m).symm.le.trans (hcyl.trans (measure_mono hsub))

end CantorConstruction

/-! ### 3. Box-Counting, Modified Lower Box, Packing, and Correlation Dimensions -/

section DimensionBounds

private noncomputable def validPrefixes (t s : ℝ) (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun p : Fin m → Bool ↦
    ∀ i : Fin m, isMethod2 t s i.1 = false → p i = false

private lemma padPrefix_mem_validSeq {t s : ℝ} {m : ℕ} {p : Fin m → Bool}
    (hp : p ∈ validPrefixes t s m) : padPrefix p ∈ validSeq t s := fun i hi ↦ by
  unfold padPrefix; split_ifs with h
  · exact (Finset.mem_filter.mp hp).2 ⟨i, h⟩ hi
  · rfl

private lemma card_validExtensions {t s : ℝ} {ω₀ : ℕ → Bool} (hω₀ : ω₀ ∈ validSeq t s)
    {n m : ℕ} (hnm : n ≤ m) :
    ((validPrefixes t s m).filter
      (fun p ↦ ∀ i : Fin n, p ⟨i.1, i.2.trans_le hnm⟩ = ω₀ i.1)).card =
      2 ^ (countMethod2 t s m - countMethod2 t s n) := by
  let S : (i : Fin m) → Finset Bool := fun i ↦
    if i.1 < n then {ω₀ i.1} else if isMethod2 t s i.1 then Finset.univ else {false}
  have heq : (validPrefixes t s m).filter
      (fun p ↦ ∀ i : Fin n, p ⟨i.1, i.2.trans_le hnm⟩ = ω₀ i.1) = Fintype.piFinset S := by
    ext p
    simp only [validPrefixes, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨hpv, hpeq⟩ i; split_ifs with h1 h2
      · exact Finset.mem_singleton.mpr (hpeq ⟨i.1, h1⟩)
      · exact Finset.mem_univ _
      · exact Finset.mem_singleton.mpr (hpv i (Bool.eq_false_iff.mpr h2))
    · intro h; refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
      · have hpi := h i; by_cases h1 : i.1 < n
        · simp only [h1, ite_true, Finset.mem_singleton] at hpi; exact hpi.trans (hω₀ i.1 hi)
        · simp only [h1, hi, ite_false, Bool.false_eq_true, Finset.mem_singleton] at hpi; exact hpi
      · have hpi := h ⟨i.1, i.2.trans_le hnm⟩
        simp only [i.2, ite_true, Finset.mem_singleton] at hpi; exact hpi
  rw [heq, Fintype.card_piFinset]
  have hprod : (∏ i : Fin m, (S i).card) =
      ∏ i ∈ Finset.range m, (if n ≤ i ∧ isMethod2 t s i = true then 2 else 1) := by
    rw [← Fin.prod_univ_eq_prod_range _ m]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [S]
    by_cases h1 : i.1 < n
    · have : ¬ n ≤ i.1 := by omega
      simp [h1, this]
    · have : n ≤ i.1 := by omega
      simp only [h1, ite_false, this, true_and]; split_ifs <;> simp
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have hsub : (Finset.range n).filter (fun i ↦ isMethod2 t s i = true) ⊆
      (Finset.range m).filter (fun i ↦ isMethod2 t s i = true) :=
    Finset.filter_subset_filter _ (Finset.range_mono hnm)
  have hsdiff : (Finset.range m).filter (fun i ↦ n ≤ i ∧ isMethod2 t s i = true) =
      (Finset.range m).filter (fun i ↦ isMethod2 t s i = true) \
        (Finset.range n).filter (fun i ↦ isMethod2 t s i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    by_cases hi : isMethod2 t s i = true <;> simp [hi]
  rw [hsdiff, Finset.card_sdiff_of_subset hsub]; rfl

private lemma coveringNumber_cantorSet1_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1)
    (m : ℕ) :
    Metric.coveringNumber ⟨(2 : ℝ)⁻¹ ^ m, by positivity⟩ (cantorSet1 t s) ≤
      ((2 ^ (countMethod2 t s m) : ℕ) : ℕ∞) := by
  let f : (Fin m → Bool) → EuclideanSpace ℝ (Fin 1) := fun p ↦ toEucOne (binVal (padPrefix p))
  let C : Finset (EuclideanSpace ℝ (Fin 1)) := (validPrefixes t s m).image f
  have hC_sub : (C : Set (EuclideanSpace ℝ (Fin 1))) ⊆ cantorSet1 t s := by
    intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨p, hp, rfl⟩; exact ⟨padPrefix p, padPrefix_mem_validSeq hp, rfl⟩
  have hC_cov : Metric.IsCover ⟨(2 : ℝ)⁻¹ ^ m, by positivity⟩ (cantorSet1 t s)
      (C : Set (EuclideanSpace ℝ (Fin 1))) := by
    rintro _ ⟨ω, hωv, rfl⟩
    let p : Fin m → Bool := fun i ↦ ω i.1
    have hp : p ∈ validPrefixes t s m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ hωv i.1 hi⟩
    refine ⟨f p, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hp), ?_⟩
    let r₀ : ℝ≥0 := ⟨(2 : ℝ)⁻¹ ^ m, by positivity⟩
    change edist (toEucOne (binVal ω)) (f p) ≤ (r₀ : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist (toEucOne (binVal ω)) (toEucOne (binVal (padPrefix p))) ≤ (2 : ℝ)⁻¹ ^ m
    rw [isometry_toEucOne.dist_eq, Real.dist_eq, binVal_padPrefix]
    have hbr := binVal_mem_Ico ht hts hs hωv m
    rw [show prefixVal (padPrefix p) m = prefixVal ω m from
      Finset.sum_congr rfl fun i hi ↦ by simp [padPrefix, p, Finset.mem_range.mp hi]]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard : (validPrefixes t s m).card = 2 ^ (countMethod2 t s m) := by
    have h := card_validExtensions (t := t) (s := s) (ω₀ := fun _ ↦ false) (fun _ _ ↦ rfl)
      (Nat.zero_le m)
    have h0 : countMethod2 t s 0 = 0 := by simp [countMethod2]
    have hf : (validPrefixes t s m).filter
        (fun p ↦ ∀ i : Fin 0, p ⟨i.1, i.2.trans_le (Nat.zero_le m)⟩ = false) =
        validPrefixes t s m := by ext p; simp
    simpa [h0, hf] using h
  calc Metric.coveringNumber ⟨(2 : ℝ)⁻¹ ^ m, by positivity⟩ (cantorSet1 t s)
      ≤ (C : Set (EuclideanSpace ℝ (Fin 1))).encard := hC_cov.coveringNumber_le_encard hC_sub
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
    _ ≤ ((validPrefixes t s m).card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = ((2 ^ (countMethod2 t s m) : ℕ) : ℕ∞) := by rw [hcard]

private lemma lowerBoxDim_cantorSet1_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    lowerBoxDim (cantorSet1 t s) ≤ ENNReal.ofReal t := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let u : ℝ≥0 := ⟨t + (ε : ℝ), by positivity⟩
  have hscaling : HasLowerBoxScaling 1 u (cantorSet1 t s) := by
    rw [hasLowerBoxScaling_iff]
    refine ⟨(isCompact_cantorSet1 t s).isBounded, fun δ hδ ↦ ?_⟩
    have hpow_tend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (stageA t s (k + 1))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((stageA_strictMono ht hts hs).tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    obtain ⟨k, hk⟩ := (hpow_tend.eventually (gt_mem_nhds (show (0 : ℝ) < (δ : ℝ) from hδ))).exists
    let m := stageA t s (k + 1)
    let r : ℝ≥0 := ⟨(2 : ℝ)⁻¹ ^ m, by positivity⟩
    refine ⟨r, by change (0 : ℝ) < (2 : ℝ)⁻¹ ^ m; positivity, by exact_mod_cast hk.le, ?_⟩
    have hexp : (countMethod2 t s m : ℝ) ≤ (m : ℝ) * (u : ℝ) := by
      dsimp only [m]
      rw [(countMethod2_stageB_and_stageA_succ ht hts hs k).2]
      have h1 := (stageA_succ_bounds ht hts hs k).2
      have h2 : t - stageEps t (k + 1) ≤ (u : ℝ) := by
        change t - stageEps t (k + 1) ≤ t + (ε : ℝ)
        linarith [stageEps_pos ht (k + 1), NNReal.coe_nonneg ε]
      have hm0 : (0 : ℝ) ≤ (stageA t s (k + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_le : ((2 ^ (countMethod2 t s m) : ℕ) : ℝ) ≤ ((1 * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ) := by
      have hr_inv : ((r⁻¹ : ℝ≥0) : ℝ) = (2 : ℝ) ^ m := by
        rw [NNReal.coe_inv]; change ((2 : ℝ)⁻¹ ^ m)⁻¹ = _; rw [inv_pow, inv_inv]
      rw [one_mul, NNReal.coe_rpow, hr_inv, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    calc (Metric.coveringNumber r (cantorSet1 t s) : ℝ≥0∞)
        ≤ ((2 ^ (countMethod2 t s m) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast coveringNumber_cantorSet1_le ht hts hs m
      _ = ENNReal.ofReal ((2 ^ (countMethod2 t s m) : ℕ) : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((1 * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ) := ENNReal.ofReal_le_ofReal hpow_le
      _ = ((1 * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  calc lowerBoxDim (cantorSet1 t s) ≤ (u : ℝ≥0∞) := lowerBoxDim_le_of_hasLowerBoxScaling hscaling
    _ = ENNReal.ofReal (t + (ε : ℝ)) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
    _ = ENNReal.ofReal t + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add ht.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

private lemma upperBoxDim_cantorSet1_le {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    upperBoxDim (cantorSet1 t s) ≤ ENNReal.ofReal s := by
  have hs0 : 0 ≤ s := ht.le.trans hts.le
  let C : ℝ≥0 := ⟨(2 : ℝ) ^ (stageA t s 1) * (2 : ℝ) ^ s, by positivity⟩
  let sNN : ℝ≥0 := ⟨s, hs0⟩
  have hscaling : HasBoxScaling C sNN (cantorSet1 t s) := by
    rw [hasBoxScaling_iff]
    refine ⟨(isCompact_cantorSet1 t s).isBounded, fun r hr0 hr1 ↦ ?_⟩
    have hr0' : (0 : ℝ) < (r : ℝ) := hr0
    let m : ℕ := Nat.clog 2 ⌈(r : ℝ)⁻¹⌉₊
    have hm_le_r : (2 : ℝ)⁻¹ ^ m ≤ (r : ℝ) := by
      have h1 : (r : ℝ)⁻¹ ≤ (2 : ℝ) ^ m := (Nat.le_ceil _).trans <| by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈(r : ℝ)⁻¹⌉₊
      rw [inv_pow]
      exact (inv_le_comm₀ (by positivity) hr0').mpr h1
    have hpow_le : (2 : ℝ) ^ m ≤ 2 * (r : ℝ)⁻¹ := by
      by_cases hm0 : m = 0
      · rw [hm0, pow_zero]; linarith [(one_le_inv₀ hr0').mpr (show (r : ℝ) ≤ 1 from hr1)]
      · have hgt1 : 1 < ⌈(r : ℝ)⁻¹⌉₊ := by
          by_contra hle
          have hmle : m ≤ 0 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by omega)
          omega
        have hlt_n : 2 ^ (m - 1) < ⌈(r : ℝ)⁻¹⌉₊ := by
          by_contra! hle
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
          omega
        have hlt_c : ((⌈(r : ℝ)⁻¹⌉₊ - 1 : ℕ) : ℝ) < (r : ℝ)⁻¹ :=
          (Nat.lt_ceil (a := (r : ℝ)⁻¹) (n := ⌈(r : ℝ)⁻¹⌉₊ - 1)).mp (by omega)
        have hpow_lt : (2 : ℝ) ^ (m - 1) ≤ (r : ℝ)⁻¹ :=
          (by exact_mod_cast (by omega : 2 ^ (m - 1) ≤ ⌈(r : ℝ)⁻¹⌉₊ - 1) :
            ((2 : ℕ) ^ (m - 1) : ℝ) ≤ ((⌈(r : ℝ)⁻¹⌉₊ - 1 : ℕ) : ℝ)).trans hlt_c.le
        rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]]
        linarith
    have hreal_le : ((2 ^ (countMethod2 t s m) : ℕ) : ℝ) ≤
        ((C * r⁻¹ ^ (sNN : ℝ) : ℝ≥0) : ℝ) := by
      calc ((2 ^ (countMethod2 t s m) : ℕ) : ℝ)
          = (2 : ℝ) ^ (countMethod2 t s m : ℝ) := by rw [Real.rpow_natCast]; norm_cast
        _ ≤ (2 : ℝ) ^ ((stageA t s 1 : ℝ) + (m : ℝ) * s) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (countMethod2_le_const_add_mul_s ht hts hs m)
        _ = (2 : ℝ) ^ (stageA t s 1) * ((2 : ℝ) ^ m) ^ s := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (stageA t s 1) * (2 * (r : ℝ)⁻¹) ^ s := by gcongr
        _ = ((C * r⁻¹ ^ (sNN : ℝ) : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv]
            change _ = ((2 : ℝ) ^ stageA t s 1 * (2 : ℝ) ^ s) * (r : ℝ)⁻¹ ^ s
            rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    calc (Metric.coveringNumber r (cantorSet1 t s) : ℝ≥0∞)
        ≤ ((2 ^ (countMethod2 t s m) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (Metric.coveringNumber_anti (by exact_mod_cast hm_le_r)).trans
            (coveringNumber_cantorSet1_le ht hts hs m)
      _ = ENNReal.ofReal ((2 ^ (countMethod2 t s m) : ℕ) : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((C * r⁻¹ ^ (sNN : ℝ) : ℝ≥0) : ℝ) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ((C * r⁻¹ ^ (sNN : ℝ) : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  calc upperBoxDim (cantorSet1 t s) ≤ (sNN : ℝ≥0∞) := upperBoxDim_le_of_hasBoxScaling hscaling
    _ = ENNReal.ofReal s := by rw [← ENNReal.ofReal_coe_nnreal]; rfl

private lemma ofReal_le_modifiedLowerBoxDim_cantorSet1 {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) : ENNReal.ofReal t ≤ modifiedLowerBoxDim (cantorSet1 t s) := by
  rw [modifiedLowerBoxDim_def]
  refine le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun hEK ↦ ?_
  let E := cantorSet1 t s
  have : CompleteSpace ↥E := (isCompact_cantorSet1 t s).isClosed.completeSpace_coe
  have : Nonempty ↥E := ⟨⟨toEucOne (binVal fun _ ↦ false), fun _ ↦ false, fun _ _ ↦ rfl, rfl⟩⟩
  let F : ℕ → Set ↥E := fun i ↦ ((↑) : ↥E → EuclideanSpace ℝ (Fin 1)) ⁻¹' K i
  obtain ⟨i, ⟨⟨x₀, hx₀E⟩, hx₀_int⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i ↦ (hK i).isClosed.preimage continuous_subtype_val) (by
      ext ⟨x, hx⟩; simpa [F, Set.mem_iUnion] using hEK hx)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨ω₀, hω₀v, rfl⟩ := hx₀E
  have hpow_tend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn_lt⟩ := (hpow_tend.eventually (gt_mem_nhds hδ_pos)).exists
  have hsub_Ki : ∀ (m : ℕ) (hnm : n ≤ m) (p : Fin m → Bool),
      p ∈ (validPrefixes t s m).filter
        (fun p ↦ ∀ j : Fin n, p ⟨j.1, j.2.trans_le hnm⟩ = ω₀ j.1) →
      toEucOne (binVal (padPrefix p)) ∈ K i := by
    intro m hnm p hp
    obtain ⟨hpv, hpeq⟩ := Finset.mem_filter.mp hp
    have hmemE : toEucOne (binVal (padPrefix p)) ∈ E :=
      ⟨padPrefix p, padPrefix_mem_validSeq hpv, rfl⟩
    refine hδ_sub (show dist (⟨toEucOne (binVal (padPrefix p)), hmemE⟩ : ↥E) _ < δ from ?_)
    change dist (toEucOne (binVal (padPrefix p))) (toEucOne (binVal ω₀)) < δ
    rw [isometry_toEucOne.dist_eq, Real.dist_eq]
    have h1 := binVal_mem_Ico ht hts hs (padPrefix_mem_validSeq hpv) n
    have h2 := binVal_mem_Ico ht hts hs hω₀v n
    rw [show prefixVal (padPrefix p) n = prefixVal ω₀ n from Finset.sum_congr rfl fun j hj ↦ by
      have hjn := Finset.mem_range.mp hj
      simp only [padPrefix, hjn.trans_le hnm, dite_true]; rw [hpeq ⟨j, hjn⟩]] at h1
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hn_lt
  refine le_trans ?_ (le_iSup (fun j ↦ lowerBoxDim (K j)) i)
  by_contra hlt; push Not at hlt
  obtain ⟨u, hu_lt, C, hscaling⟩ := exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt
  have hu_lt_t : (u : ℝ) < t :=
    (ENNReal.ofReal_lt_ofReal_iff ht).mp (by rwa [ENNReal.ofReal_coe_nnreal])
  let ε' : ℝ := (t - (u : ℝ)) / 2
  have hε' : 0 < ε' := by positivity
  obtain ⟨M₁, hM₁⟩ := countMethod2_ge_eventually ht hts hs hε'
  let B : ℝ := ((C : ℝ) + 1) * (2 : ℝ) ^ (2 * (u : ℝ) + 1 + (countMethod2 t s n : ℝ))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp <|
    (tendsto_two_rpow_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hε')).eventually
      (eventually_gt_atTop B)
  let M : ℕ := max (max n M₁) M₂
  obtain ⟨r, hr_pos, hr_le, hcov_le⟩ := (hasLowerBoxScaling_iff.mp hscaling).2
    (show (0 : ℝ≥0) < ⟨(2 : ℝ)⁻¹ ^ (M + 2), by positivity⟩ from by
      change (0 : ℝ) < (2 : ℝ)⁻¹ ^ (M + 2); positivity)
  have hr_pos' : (0 : ℝ) < (r : ℝ) := hr_pos
  have hr_le' : (r : ℝ) ≤ (2 : ℝ)⁻¹ ^ (M + 2) := hr_le
  let k_ceil : ℕ := Nat.clog 2 ⌈(r : ℝ)⁻¹⌉₊
  have hceil_ge : 2 ^ (M + 2) ≤ ⌈(r : ℝ)⁻¹⌉₊ := by
    have h1 : (2 : ℝ) ^ (M + 2) ≤ (r : ℝ)⁻¹ := by
      rw [inv_pow] at hr_le'; exact (le_inv_comm₀ hr_pos' (by positivity)).mp hr_le'
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hk_ge : M + 2 ≤ k_ceil := by
    have h1 : M + 2 = Nat.clog 2 (2 ^ (M + 2)) := (Nat.clog_pow 2 (M + 2) (by norm_num)).symm
    exact h1 ▸ Nat.clog_mono_right 2 hceil_ge
  let m : ℕ := k_ceil - 2
  have hm_ge_M : M ≤ m := by omega
  have hm_ge_n : n ≤ m := (le_max_left n M₁).trans ((le_max_left _ M₂).trans hm_ge_M)
  have hm_ge_M1 : M₁ ≤ m := (le_max_right n M₁).trans ((le_max_left _ M₂).trans hm_ge_M)
  have hm_ge_M2 : M₂ ≤ m := (le_max_right _ M₂).trans hm_ge_M
  have htwo_r_lt : 2 * (r : ℝ) < (2 : ℝ)⁻¹ ^ m := by
    have hgt1 : 1 < ⌈(r : ℝ)⁻¹⌉₊ := by
      have : 4 ≤ 2 ^ (M + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlt_n : 2 ^ (k_ceil - 1) < ⌈(r : ℝ)⁻¹⌉₊ := by
      have hk_pos : 0 < k_ceil := Nat.clog_pos (by norm_num : 1 < 2) hgt1
      by_contra! hle
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hlt_c : ((⌈(r : ℝ)⁻¹⌉₊ - 1 : ℕ) : ℝ) < (r : ℝ)⁻¹ :=
      (Nat.lt_ceil (a := (r : ℝ)⁻¹) (n := ⌈(r : ℝ)⁻¹⌉₊ - 1)).mp (by omega)
    have hstr : (2 : ℝ) ^ (m + 1) < (r : ℝ)⁻¹ := by
      rw [show m + 1 = k_ceil - 1 by omega]
      exact (by exact_mod_cast (by omega : 2 ^ (k_ceil - 1) ≤ ⌈(r : ℝ)⁻¹⌉₊ - 1) :
        ((2 : ℕ) ^ (k_ceil - 1) : ℝ) ≤ ((⌈(r : ℝ)⁻¹⌉₊ - 1 : ℕ) : ℝ)).trans_lt hlt_c
    have hr_lt : (r : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by
      rw [inv_pow]; exact (lt_inv_comm₀ (by positivity) hr_pos').mp hstr
    rw [pow_succ'] at hr_lt; linarith
  have hinv_le : (r : ℝ)⁻¹ ≤ (2 : ℝ) ^ (m + 2) := by
    rw [show m + 2 = k_ceil by omega]
    exact (Nat.le_ceil _).trans <| by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈(r : ℝ)⁻¹⌉₊
  have hcov_ne_top : Metric.coveringNumber r (K i) ≠ ⊤ := fun htop ↦
    absurd (htop ▸ hcov_le) (not_le_of_gt ENNReal.coe_lt_top)
  obtain ⟨D, _, _, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  let S_ext : Finset (Fin m → Bool) := (validPrefixes t s m).filter
    (fun p ↦ ∀ j : Fin n, p ⟨j.1, j.2.trans_le hm_ge_n⟩ = ω₀ j.1)
  have hS_le_D : (S_ext.card : ℕ∞) ≤ Metric.coveringNumber r (K i) := by
    classical
    rw [← hD_card, ← Set.encard_coe_eq_coe_finsetCard]
    let f : (Fin m → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ if hp : p ∈ S_ext then (hD_cov (hsub_Ki m hm_ge_n p hp)).choose else 0
    have hf_val : ∀ p (hp : p ∈ S_ext), f p = (hD_cov (hsub_Ki m hm_ge_n p hp)).choose := by
      intro p hp; dsimp only [f]; split_ifs; rfl
    refine Set.encard_le_encard_of_injOn (f := f)
      (fun p hp ↦ by
        have hp' : p ∈ S_ext := Finset.mem_coe.mp hp
        rw [hf_val p hp']; exact (hD_cov (hsub_Ki m hm_ge_n p hp')).choose_spec.1) ?_
    intro p₁ hp₁ p₂ hp₂ he
    have hp₁' : p₁ ∈ S_ext := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ S_ext := Finset.mem_coe.mp hp₂
    let center := f p₂
    have hdist_of : ∀ p (hp : p ∈ S_ext), f p = center →
        dist (toEucOne (binVal (padPrefix p))) center ≤ (r : ℝ) := by
      intro p hp hfp
      have h : edist (toEucOne (binVal (padPrefix p))) (f p) ≤ (r : ℝ≥0∞) := by
        rw [hf_val p hp]; exact (hD_cov (hsub_Ki m hm_ge_n p hp)).choose_spec.2
      rw [hfp, edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg r)).mp h
    have hd1 := hdist_of p₁ hp₁' he
    have hd2 := hdist_of p₂ hp₂' rfl
    have htri : dist (toEucOne (binVal (padPrefix p₁))) (toEucOne (binVal (padPrefix p₂))) <
        (2 : ℝ)⁻¹ ^ m := (dist_triangle_right _ _ center).trans_lt (by linarith)
    rw [isometry_toEucOne.dist_eq, Real.dist_eq, binVal_padPrefix, binVal_padPrefix,
      prefixVal_eq_prefixNat_mul, prefixVal_eq_prefixNat_mul, ← sub_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)] at htri
    have habs : |(prefixNat (padPrefix p₁) m : ℝ) - (prefixNat (padPrefix p₂) m : ℝ)| < 1 :=
      (mul_lt_iff_lt_one_left (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)).mp htri
    have hnat : prefixNat (padPrefix p₁) m = prefixNat (padPrefix p₂) m := by
      by_contra hneq; rcases lt_or_gt_of_ne hneq with h1 | h2
      · have : (prefixNat (padPrefix p₁) m : ℝ) + 1 ≤ (prefixNat (padPrefix p₂) m : ℝ) := by
          exact_mod_cast h1
        linarith [(abs_lt.mp habs).1]
      · have : (prefixNat (padPrefix p₂) m : ℝ) + 1 ≤ (prefixNat (padPrefix p₁) m : ℝ) := by
          exact_mod_cast h2
        linarith [(abs_lt.mp habs).2]
    have hall := eq_on_lt_of_prefixNat_eq ht hts hs
      (padPrefix_mem_validSeq (Finset.mem_filter.mp hp₁').1)
      (padPrefix_mem_validSeq (Finset.mem_filter.mp hp₂').1) hnat
    ext j; simpa [padPrefix, j.2] using hall j.1 j.2
  have hchain : ((2 ^ (countMethod2 t s m - countMethod2 t s n) : ℕ) : ℝ) ≤
      ((C * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ) := by
    have h1 : ENNReal.ofReal ((2 ^ (countMethod2 t s m - countMethod2 t s n) : ℕ) : ℝ) ≤
        ENNReal.ofReal ((C * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
      calc ENNReal.ofReal ((2 ^ (countMethod2 t s m - countMethod2 t s n) : ℕ) : ℝ)
          = (S_ext.card : ℝ≥0∞) := by rw [card_validExtensions hω₀v hm_ge_n]; simp
        _ ≤ (Metric.coveringNumber r (K i) : ℝ≥0∞) := by exact_mod_cast hS_le_D
        _ ≤ ((C * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ≥0∞) := hcov_le
    exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)).mp h1
  have hcm_mono : countMethod2 t s n ≤ countMethod2 t s m :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm_ge_n))
  have hlo : (2 : ℝ) ^ ((m : ℝ) * (t - ε') - 1 - (countMethod2 t s n : ℝ)) <
      ((2 ^ (countMethod2 t s m - countMethod2 t s n) : ℕ) : ℝ) := by
    rw [show ((2 ^ (countMethod2 t s m - countMethod2 t s n) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((countMethod2 t s m : ℝ) - (countMethod2 t s n : ℝ)) by
      rw [← Nat.cast_sub hcm_mono, Real.rpow_natCast]; norm_cast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hM₁ m hm_ge_M1])
  have hhi : ((C * r⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ) ≤
      ((C : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ)) := by
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv]
    have hpow : ((r : ℝ)⁻¹) ^ (u : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ)) :=
      (Real.rpow_le_rpow (by positivity) hinv_le (NNReal.coe_nonneg u)).trans_eq <| by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
        congr 1; simp only [Nat.cast_add, Nat.cast_ofNat]; ring
    exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
  have hcontra : ((C : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ)) <
      (2 : ℝ) ^ ((m : ℝ) * (t - ε') - 1 - (countMethod2 t s n : ℝ)) := by
    have hexp_eq : (m : ℝ) * (t - ε') - 1 - (countMethod2 t s n : ℝ) =
        ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ)) + ((m : ℝ) * ε' -
          (2 * (u : ℝ) + 1 + (countMethod2 t s n : ℝ))) := by unfold ε'; ring
    conv_rhs => rw [hexp_eq, Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num)]
    have hmul : (C : ℝ) + 1 < (2 : ℝ) ^ ((m : ℝ) * ε') /
        (2 : ℝ) ^ (2 * (u : ℝ) + 1 + (countMethod2 t s n : ℝ)) :=
      (lt_div_iff₀ (by positivity)).mpr (hM₂ m hm_ge_M2)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ)) := by positivity
    calc ((C : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ))
        < _ * (2 : ℝ) ^ ((m : ℝ) * (u : ℝ) + 2 * (u : ℝ)) := mul_lt_mul_of_pos_right hmul h2
      _ = _ := by ring
  linarith

private lemma upperCorrelationDimSet_le_upperBoxDim {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (E : Set X) :
    upperCorrelationDimSet E ≤ upperBoxDim E := by
  rw [upperBoxDim_eq_limsup_iInf_ballCorrelation E, upperCorrelationDimSet_def]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [upperCorrelationDim_def]
  refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  exact scaleLogRatio_anti_left (iInf_le_of_le μ (iInf_le _ hμ)) hr0 hr1

private lemma cantorMeasure1_closedBall_eventually_le {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) {t' : ℝ} (ht' : t' < s) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : EuclideanSpace ℝ (Fin 1),
      cantorMeasure1 t s (Metric.closedBall x ((2 : ℝ)⁻¹ ^ (stageB t s (k + 1) + 2))) ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (stageB t s (k + 1) + 2)) ^ t') := by
  have hst' : 0 < s - t' := sub_pos.mpr ht'
  let B : ℝ := 4 * (2 : ℝ) ^ (2 * |t'|)
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ((stageB t s (k + 1) : ℝ) * (s - t')))
      atTop atTop :=
    tendsto_two_rpow_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp
        ((stageB_strictMono ht hts hs).tendsto_atTop.comp
          (tendsto_add_atTop_nat 1))).atTop_mul_const hst')
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (eventually_gt_atTop B))
  refine ⟨K, fun k hk x ↦ ?_⟩
  let m := stageB t s (k + 1)
  have hr_lt : (2 : ℝ)⁻¹ ^ (m + 2) < (2 : ℝ)⁻¹ ^ (m + 1) := by
    rw [pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    nlinarith
  have hS_gt : (m : ℝ) * s - 1 < (countMethod2 t s m : ℝ) := by
    dsimp only [m]
    rw [(countMethod2_stageB_and_stageA_succ ht hts hs (k + 1)).1]
    exact (stageBlock_spec ht hts hs (k + 1)).2.2
  have hpow_le : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (countMethod2 t s m) ≤ ((2 : ℝ)⁻¹ ^ (m + 2)) ^ t' := by
    have h1 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (countMethod2 t s m) ≤ 4 * (2 : ℝ) ^ (-(m : ℝ) * s) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      have hle : (2 : ℝ) ^ (-(countMethod2 t s m : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) + (-(m : ℝ) * s)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_add (by norm_num), Real.rpow_one] at hle
      linarith
    have hr_pow : ((2 : ℝ)⁻¹ ^ (m + 2)) ^ t' = (2 : ℝ) ^ (-(m : ℝ) * t' - 2 * t') := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    have h4_le : 4 * (2 : ℝ) ^ (2 * t') ≤ (2 : ℝ) ^ ((m : ℝ) * (s - t')) := by
      have h2t' : (2 : ℝ) ^ (2 * t') ≤ (2 : ℝ) ^ (2 * |t'|) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_abs_self t'])
      have hK_lt : 4 * (2 : ℝ) ^ (2 * |t'|) < (2 : ℝ) ^ ((m : ℝ) * (s - t')) := hK k hk
      linarith
    have hdiv : 4 ≤ (2 : ℝ) ^ ((m : ℝ) * (s - t') - 2 * t') := by
      rw [Real.rpow_sub (by norm_num)]; exact (le_div_iff₀ (by positivity)).mpr h4_le
    rw [hr_pow]
    calc (2 : ℝ) * (2 : ℝ)⁻¹ ^ (countMethod2 t s m)
        ≤ 4 * (2 : ℝ) ^ (-(m : ℝ) * s) := h1
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * (s - t') - 2 * t') * (2 : ℝ) ^ (-(m : ℝ) * s) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (2 : ℝ) ^ (-(m : ℝ) * t' - 2 * t') := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hcoe : 2 * (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) =
      ENNReal.ofReal ((2 : ℝ) * (2 : ℝ)⁻¹ ^ (countMethod2 t s m)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  exact (cantorMeasure1_closedBall_le ht hts hs m x hr_lt).trans
    (hcoe ▸ ENNReal.ofReal_le_ofReal hpow_le)

private lemma ofReal_le_upperPointwiseDim_cantorMeasure1 {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) (x : EuclideanSpace ℝ (Fin 1)) :
    ENNReal.ofReal s ≤ upperPointwiseDim (cantorMeasure1 t s) x := by
  let _ := isProbabilityMeasure_cantorMeasure1 t s
  rw [ofReal_le_upperPointwiseDim_iff ⟨1, one_pos, measure_lt_top _ _⟩]
  intro t' ht'
  obtain ⟨K, hK⟩ := cantorMeasure1_closedBall_eventually_le ht hts hs ht'
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (stageB t s (k + 1) + 2)
  have hr_tend : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((tendsto_add_atTop_nat 2).comp
          ((stageB_strictMono ht hts hs).tendsto_atTop.comp (tendsto_add_atTop_nat 1))))
      (Eventually.of_forall fun _ ↦ by change (0 : ℝ) < (2 : ℝ)⁻¹ ^ _; positivity)
  exact hr_tend.frequently <| Filter.frequently_atTop.mpr fun N ↦
    ⟨max N K, le_max_left _ _,
      (measure_mono Metric.ball_subset_closedBall).trans (hK (max N K) (le_max_right _ _) x)⟩

private lemma ofReal_le_upperCorrelationDim_cantorMeasure1 {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) : ENNReal.ofReal s ≤ upperCorrelationDim (cantorMeasure1 t s) := by
  let _ := isProbabilityMeasure_cantorMeasure1 t s
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hεs : s ≤ (ε : ℝ)
  · calc ENNReal.ofReal s ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hεs
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ upperCorrelationDim (cantorMeasure1 t s) + (ε : ℝ≥0∞) := le_add_self
  · push Not at hεs
    let t' : ℝ := s - (ε : ℝ)
    obtain ⟨K, hK⟩ := cantorMeasure1_closedBall_eventually_le ht hts hs
      (show t' < s from sub_lt_self s (show (0 : ℝ) < (ε : ℝ) from hε))
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (stageB t s (k + 1) + 2)
    have hr_tend : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          ((tendsto_add_atTop_nat 2).comp
            ((stageB_strictMono ht hts hs).tendsto_atTop.comp (tendsto_add_atTop_nat 1))))
        (Eventually.of_forall fun _ ↦ by change (0 : ℝ) < (2 : ℝ)⁻¹ ^ _; positivity)
    have hfreq : ∃ᶠ ρ : ℝ in 𝓝[>] 0,
        ENNReal.ofReal t' ≤ scaleLogRatio (ballCorrelation (cantorMeasure1 t s) ρ) ρ := by
      refine hr_tend.frequently (Filter.frequently_atTop.mpr fun N ↦ ?_)
      let k := max N K
      refine ⟨k, le_max_left _ _, ?_⟩
      have hcorr : ballCorrelation (cantorMeasure1 t s) (r k) ≤ ENNReal.ofReal ((r k) ^ t') := by
        rw [ballCorrelation_def]
        exact (lintegral_mono (hK k (le_max_right _ _))).trans_eq (by simp [r])
      exact ofReal_le_scaleLogRatio_of_le_rpow (by change (0 : ℝ) < (2 : ℝ)⁻¹ ^ _; positivity)
        (by change (2 : ℝ)⁻¹ ^ (stageB t s (k + 1) + 2) < 1
            exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) hcorr
    have hle_ucd : ENNReal.ofReal t' ≤ upperCorrelationDim (cantorMeasure1 t s) := by
      rw [upperCorrelationDim_def]
      exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
    calc ENNReal.ofReal s = ENNReal.ofReal (t' + (ε : ℝ)) := by congr 1; unfold t'; ring
      _ = ENNReal.ofReal t' + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
      _ ≤ upperCorrelationDim (cantorMeasure1 t s) + (ε : ℝ≥0∞) := by gcongr

private lemma lowerMinkowskiDimMeasure_cantorMeasure1_le {t s : ℝ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) : lowerMinkowskiDimMeasure (cantorMeasure1 t s) ≤ ENNReal.ofReal t := by
  let _ := isProbabilityMeasure_cantorMeasure1 t s
  have hsupp : (cantorMeasure1 t s).support ⊆ cantorSet1 t s :=
    ((mem_probMeasuresOn_iff_support_subset (isCompact_cantorSet1 t s).isClosed).mp
      (cantorMeasure1_mem_probMeasuresOn t s)).2
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (stageA t s (k + 1))
  have hr_tend : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((stageA_strictMono ht hts hs).tendsto_atTop.comp (tendsto_add_atTop_nat 1)))
      (Eventually.of_forall fun _ ↦ by change (0 : ℝ) < (2 : ℝ)⁻¹ ^ _; positivity)
  have hfreq : ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      (⨆ x ∈ (cantorMeasure1 t s).support,
        scaleLogRatio (cantorMeasure1 t s (Metric.closedBall x ρ)) ρ) ≤ ENNReal.ofReal t := by
    refine hr_tend.frequently (Filter.frequently_atTop.mpr fun N ↦ ⟨N, le_rfl, ?_⟩)
    let m := stageA t s (N + 1)
    have hm_pos : 0 < m :=
      (stageA_lt_stageB ht hts hs 0).trans_le
        ((stageB_lt_stageA_succ ht hts hs 0).le.trans
          ((stageA_strictMono ht hts hs).monotone (Nat.succ_le_succ (Nat.zero_le N))))
    refine iSup₂_le fun x hx ↦ ?_
    have hcm_lt : (countMethod2 t s m : ℝ) ≤ (m : ℝ) * t := by
      rw [(countMethod2_stageB_and_stageA_succ ht hts hs N).2]
      have h1 := (stageA_succ_bounds ht hts hs N).2
      have h2 : t - stageEps t (N + 1) ≤ t := sub_le_self t (stageEps_pos ht (N + 1)).le
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_le : ENNReal.ofReal ((r N) ^ t) ≤ (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
      have hreal : (r N) ^ t ≤ (2 : ℝ)⁻¹ ^ (countMethod2 t s m) := by
        change ((2 : ℝ)⁻¹ ^ m) ^ t ≤ _
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_mul (by norm_num), inv_pow, ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc ENNReal.ofReal ((r N) ^ t)
          ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (countMethod2 t s m)) := ENNReal.ofReal_le_ofReal hreal
        _ = (2⁻¹ : ℝ≥0∞) ^ (countMethod2 t s m) := by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
              ENNReal.ofReal_ofNat]
    exact scaleLogRatio_le_ofReal_of_rpow_le (by change (0 : ℝ) < (2 : ℝ)⁻¹ ^ m; positivity)
      (by change (2 : ℝ)⁻¹ ^ m < 1; exact pow_lt_one₀ (by norm_num) (by norm_num) hm_pos.ne')
      (hrpow_le.trans (le_cantorMeasure1_closedBall ht hts hs m (hsupp hx)))
  rw [lowerMinkowskiDimMeasure_def]
  exact Filter.liminf_le_of_frequently_le' hfreq

end DimensionBounds

/-! ### 4. Main Theorems -/

section MainResults

/-- One-dimensional construction separating modified lower box dimension from upper correlation
dimension: for any $0 < t < s < 1$, there exist a compact set $E \subseteq \mathbb{R}^1$ and a
probability measure $\mu \in \mathcal{P}(E)$ such that
$\underline{\dim}_{\mathrm{MB}} E = \underline{\dim}_{\mathrm{B}} E = t$,
$\overline{\dim}_{\mathrm{C}} E = \dim_{\mathrm{P}} E = s$,
$\underline{\dim}_{\mathrm{M}} \mu \le t$, and $\overline{\dim}_{\mathrm{C}} \mu = s$. -/
theorem exists_compact_and_measure_modifiedLowerBoxDim_and_upperCorrelationDim_euclideanOne
    {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 1))) (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      IsCompact E ∧ μ ∈ probMeasuresOn E ∧
      modifiedLowerBoxDim E = ENNReal.ofReal t ∧
      lowerBoxDim E = ENNReal.ofReal t ∧
      upperCorrelationDimSet E = ENNReal.ofReal s ∧
      Metric.packingDim E = ENNReal.ofReal s ∧
      lowerMinkowskiDimMeasure μ ≤ ENNReal.ofReal t ∧
      upperCorrelationDim μ = ENNReal.ofReal s := by
  let E := cantorSet1 t s
  let μ := cantorMeasure1 t s
  have hE_comp : IsCompact E := isCompact_cantorSet1 t s
  have hμ_mem : μ ∈ probMeasuresOn E := cantorMeasure1_mem_probMeasuresOn t s
  let _ : IsProbabilityMeasure μ := hμ_mem.1
  have hmlb_ge := ofReal_le_modifiedLowerBoxDim_cantorSet1 ht hts hs
  have hlb_le := lowerBoxDim_cantorSet1_le ht hts hs
  have hub_le := upperBoxDim_cantorSet1_le ht hts hs
  have hucm_ge := ofReal_le_upperCorrelationDim_cantorMeasure1 ht hts hs
  have hucm_le_set : upperCorrelationDim μ ≤ upperCorrelationDimSet E := by
    rw [upperCorrelationDimSet_def]; exact le_iSup₂_of_le μ hμ_mem le_rfl
  have hucs_le_ub : upperCorrelationDimSet E ≤ upperBoxDim E :=
    upperCorrelationDimSet_le_upperBoxDim E
  have hμE_pos : 0 < μ E := by
    rw [measure_eq_one_of_mem_probMeasuresOn hμ_mem]; exact zero_lt_one
  have hpk_ge : ENNReal.ofReal s ≤ Metric.packingDim E :=
    MeasureTheory.ofReal_le_packingDim_of_forall_le_upperPointwiseDim hμE_pos fun x _ ↦
      ofReal_le_upperPointwiseDim_cantorMeasure1 ht hts hs x
  exact ⟨E, μ, hE_comp, hμ_mem,
    le_antisymm ((modifiedLowerBoxDim_le_lowerBoxDim E).trans hlb_le) hmlb_ge,
    le_antisymm hlb_le (hmlb_ge.trans (modifiedLowerBoxDim_le_lowerBoxDim E)),
    le_antisymm (hucs_le_ub.trans hub_le) (hucm_ge.trans hucm_le_set),
    le_antisymm ((Metric.packingDim_le_upperBoxDim E).trans hub_le) hpk_ge,
    lowerMinkowskiDimMeasure_cantorMeasure1_le ht hts hs,
    le_antisymm (hucm_le_set.trans (hucs_le_ub.trans hub_le)) hucm_ge⟩

/-- For any ambient dimension $d \ge 1$ and reals $0 < t < s < 1$, there exists a compact set
$E \subseteq \mathbb{R}^d$ such that $\underline{\dim}_{\mathrm{MB}} E =
\underline{\dim}_{\mathrm{B}} E = t$ and $\overline{\dim}_{\mathrm{C}} E = \dim_{\mathrm{P}} E =
s$. -/
theorem exists_compact_modifiedLowerBoxDim_eq_lowerBoxDim_and_upperCorrelationDimSet_eq_packingDim
    {d : ℕ} (hd : 1 ≤ d) {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧
      modifiedLowerBoxDim E = ENNReal.ofReal t ∧
      lowerBoxDim E = ENNReal.ofReal t ∧
      upperCorrelationDimSet E = ENNReal.ofReal s ∧
      Metric.packingDim E = ENNReal.ofReal s := by
  obtain ⟨E₁, _, hE₁_comp, _, hmlb, hlb, hucs, hpk, _, _⟩ :=
    exists_compact_and_measure_modifiedLowerBoxDim_and_upperCorrelationDim_euclideanOne ht hts hs
  let emb : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then x 0 else 0)
  have hemb_iso : Isometry emb := Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_one]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [emb]
    · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [emb, hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hemb_meas : MeasurableEmbedding emb := hemb_iso.isClosedEmbedding.measurableEmbedding
  refine ⟨emb '' E₁, hE₁_comp.image hemb_iso.continuous, ?_, ?_, ?_, ?_⟩
  · rw [modifiedLowerBoxDim_image_of_isometry hemb_iso E₁, hmlb]
  · rw [(hemb_iso.biLipschitzOnWith (s := E₁)).lowerBoxDim_image, hlb]
  · rw [upperCorrelationDimSet_image_of_isometry hemb_iso hemb_meas E₁, hucs]
  · rw [hemb_iso.packingDim_image E₁, hpk]

/-- Reverse separation witness on `EuclideanSpace ℝ (Fin 1)` for the incomparability of
$\overline{\dim}_{\mathrm{C}} \mu$ and $\underline{\dim}_{\mathrm{M}} \mu$: there exists a Borel
probability measure $\mu$ on $\mathbb{R}^1$ satisfying
$\underline{\dim}_{\mathrm{M}} \mu < \overline{\dim}_{\mathrm{C}} \mu$. -/
theorem exists_lowerMinkowskiDimMeasure_lt_upperCorrelationDim_euclideanOne :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure μ ∧
      lowerMinkowskiDimMeasure μ < upperCorrelationDim μ := by
  obtain ⟨_, μ, _, hμ_mem, _, _, _, _, hlmd, hucm⟩ :=
    exists_compact_and_measure_modifiedLowerBoxDim_and_upperCorrelationDim_euclideanOne
      (t := (1 / 4 : ℝ)) (s := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, hμ_mem.1, ?_⟩
  calc lowerMinkowskiDimMeasure μ ≤ ENNReal.ofReal (1 / 4 : ℝ) := hlmd
    _ < ENNReal.ofReal (3 / 4 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ = upperCorrelationDim μ := hucm.symm

end MainResults

end Papers.arxiv_2505_21217

end
