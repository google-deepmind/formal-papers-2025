module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Imanzadeh Fard, M. R. Azimi, I.
   Akbarbaglu, "$J$-class weighted translations on locally compact groups", arXiv:2506.04730
   (v2), https://arxiv.org/abs/2506.04730. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.JClass
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2506_04730.Examples

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Papers.arxiv_2506_04730.AperiodicCriteria
import Papers.arxiv_2506_04730.AperiodicSufficiency
import Papers.arxiv_2506_04730.WeightedTranslation

/-!
# Example 2.10: Nonzero $J$-Vector for a Non-Hypercyclic Sawtooth Weighted Translation

This module formalizes Example 2.10 and Figure 1 (`a.pdf`) of Imanzadeh Fard,
Azimi, and Akbarbaglu, *"$J$-class weighted translations on locally compact groups"*,
`arXiv:2506.04730v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.04730».sawtoothWeight`: the continuous piecewise-linear $2$-periodic
  sawtooth weight $\omega : \mathbb{R} \to [1/4, 2]$ from Example 2.10 and Figure 1.
- `Papers.«arxiv-2506.04730».sawtoothWeight_le_neg_one`,
  `Papers.«arxiv-2506.04730».sawtoothWeight_Ioc_neg_one_zero`,
  `Papers.«arxiv-2506.04730».sawtoothWeight_Ioc_zero_one`,
  `Papers.«arxiv-2506.04730».sawtoothWeight_Ioc_odd`,
  `Papers.«arxiv-2506.04730».sawtoothWeight_Ioc_even`, and
  `Papers.«arxiv-2506.04730».sawtoothWeight_period_two`: verification of all piecewise branches
  and the $2$-periodicity law $\omega(x) = \omega(x - 2)$ for $x > 1$.
- `Papers.«arxiv-2506.04730».example28_isJVector_indicator` and
  `Papers.«arxiv-2506.04730».example28_isJClass`: proof via Theorem 2.3 that
  $\chi_{[0, 1/4]}$ is a nonzero $J$-vector for $T_{2, \omega}$ on $L^p(\mathbb{R})$
  ($1 \le p < \infty$), so $T_{2, \omega}$ is $J$-class.
- `Papers.«arxiv-2506.04730».example28_not_isHypercyclic`: proof that $T_{2, \omega}$ is not
  hypercyclic on $L^p(\mathbb{R})$.

## Source correspondence

- `sawtoothWeight` and branch identities: Section 2, Example 2.10 and Figure 1
  (`jvectoronLCG-77-arxiv.tex`).
- `example28_isJVector_indicator`, `example28_isJClass`, and `example28_not_isHypercyclic`:
  Section 2, Example 2.10, and Section 3 (`jvectoronLCG-77-arxiv.tex`).
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2506_04730

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc
    (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ i ∈ s, f i := prod_le_prod_nonneg s (fun _ _ ↦ zero_le_one) hf

/-! ### Sawtooth weight function of Example 2.8 and Figure 1 -/

section SawtoothWeight

private noncomputable def sawtoothBase (t : ℝ) : ℝ :=
  (7 / 4 : ℝ) * |t - 2 * (⌊(t + 1) / 2⌋ : ℝ)| + 1 / 4

/-- The sawtooth weight function $\omega : (\mathbb{R}, +) \to (0, \infty)$ of Example 2.10 and
Figure 1: $\omega(x) = 2$ for $x \le -1$,
$\omega(x) = -\frac{7}{4}x + \frac{1}{4}$ on $(-1, 0]$,
$\omega(x) = \frac{7}{4}x + \frac{1}{4}$ on $(0, 1]$, and $\omega(x) = \omega(x - 2)$
for $x > 1$. -/
noncomputable def sawtoothWeight (x : Multiplicative ℝ) : ℝ :=
  if Multiplicative.toAdd x ≤ -1 then 2 else sawtoothBase (Multiplicative.toAdd x)

private lemma sawtoothBase_eq_on_Icc (k : ℤ) {t : ℝ}
    (ht1 : 2 * (k : ℝ) - 1 ≤ t) (ht2 : t ≤ 2 * (k : ℝ) + 1) :
    sawtoothBase t = (7 / 4 : ℝ) * |t - 2 * (k : ℝ)| + 1 / 4 := by
  unfold sawtoothBase
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · have hfloor : ⌊(2 * (k : ℝ) + 1 + 1) / 2⌋ = k + 1 := by
      have heq : (2 * (k : ℝ) + 1 + 1) / 2 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq, Int.floor_intCast]
    rw [hfloor]
    push_cast
    have habs1 : |2 * (k : ℝ) + 1 - 2 * ((k : ℝ) + 1)| = 1 := by
      have : 2 * (k : ℝ) + 1 - 2 * ((k : ℝ) + 1) = -1 := by ring
      rw [this, abs_neg, abs_one]
    have habs2 : |2 * (k : ℝ) + 1 - 2 * (k : ℝ)| = 1 := by
      have : 2 * (k : ℝ) + 1 - 2 * (k : ℝ) = 1 := by ring
      rw [this, abs_one]
    rw [habs1, habs2]
  · have hfloor : ⌊(t + 1) / 2⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [hfloor]

private lemma continuous_sawtoothBase : Continuous sawtoothBase := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let k : ℤ := ⌊(t₀ + 1) / 2⌋
  have hk_le : (k : ℝ) ≤ (t₀ + 1) / 2 := Int.floor_le _
  have hk_gt : (t₀ + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : 2 * (k : ℝ) - 1 ≤ t₀ := by linarith
  have h2 : t₀ < 2 * (k : ℝ) + 1 := by linarith
  rcases eq_or_lt_of_le h1 with h1_eq | h1_lt
  · rw [← h1_eq]
    have hcover : Set.Icc (2 * ((k - 1 : ℤ) : ℝ) - 1) (2 * ((k - 1 : ℤ) : ℝ) + 1) ∪
        Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) ∈ nhds (2 * (k : ℝ) - 1) := by
      have hsub : Set.Ioo (2 * (k : ℝ) - 2) (2 * (k : ℝ)) ⊆
          Set.Icc (2 * ((k - 1 : ℤ) : ℝ) - 1) (2 * ((k - 1 : ℤ) : ℝ) + 1) ∪
            Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) := by
        intro t ht
        rcases le_or_gt t (2 * (k : ℝ) - 1) with hle | hgt
        · left
          push_cast
          exact ⟨by linarith [ht.1], by linarith⟩
        · right
          exact ⟨hgt.le, by linarith [ht.2]⟩
      exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hsub
    have hc1 : ContinuousOn sawtoothBase
        (Set.Icc (2 * ((k - 1 : ℤ) : ℝ) - 1) (2 * ((k - 1 : ℤ) : ℝ) + 1)) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (7 / 4 : ℝ) * |t - 2 * ((k - 1 : ℤ) : ℝ)| + 1 / 4).continuousOn.congr
        fun _ ht ↦ sawtoothBase_eq_on_Icc (k - 1) ht.1 ht.2
    have hc2 : ContinuousOn sawtoothBase (Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (7 / 4 : ℝ) * |t - 2 * (k : ℝ)| + 1 / 4).continuousOn.congr
        fun _ ht ↦ sawtoothBase_eq_on_Icc k ht.1 ht.2
    have hmem1 : 2 * (k : ℝ) - 1 ∈
        Set.Icc (2 * ((k - 1 : ℤ) : ℝ) - 1) (2 * ((k - 1 : ℤ) : ℝ) + 1) := by
      push_cast; exact ⟨by linarith, by linarith⟩
    have hmem2 : 2 * (k : ℝ) - 1 ∈ Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) :=
      ⟨le_rfl, by linarith⟩
    exact ((hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).continuousWithinAt
      (Or.inl hmem1)).continuousAt hcover
  · have hcont_on : ContinuousOn sawtoothBase (Set.Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (7 / 4 : ℝ) * |t - 2 * (k : ℝ)| + 1 / 4).continuousOn.congr
        fun _ ht ↦ sawtoothBase_eq_on_Icc k ht.1 ht.2
    exact hcont_on.continuousAt (Icc_mem_nhds h1_lt h2)

/-- Continuity of `sawtoothWeight`. -/
theorem sawtoothWeight_continuous : Continuous sawtoothWeight := by
  have h_eq : sawtoothWeight =
      fun x : Multiplicative ℝ ↦
        if Multiplicative.toAdd x ≤ -1 then (2 : ℝ)
        else sawtoothBase (Multiplicative.toAdd x) := rfl
  rw [h_eq]
  refine Continuous.if_le continuous_const (continuous_sawtoothBase.comp continuous_toAdd)
    continuous_toAdd continuous_const fun x hx ↦ ?_
  have h1 : sawtoothBase (-1) = 2 := by
    rw [sawtoothBase_eq_on_Icc 0 (by norm_num) (by norm_num)]
    norm_num
  rw [hx, h1]

theorem sawtoothWeight_le_neg_one {x : Multiplicative ℝ} (hx : Multiplicative.toAdd x ≤ -1) :
    sawtoothWeight x = 2 := by
  unfold sawtoothWeight
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot]

theorem sawtoothWeight_Ioc_neg_one_zero {x : Multiplicative ℝ} (hx1 : -1 < Multiplicative.toAdd x)
    (hx2 : Multiplicative.toAdd x ≤ 0) :
    sawtoothWeight x = -(7 / 4 : ℝ) * Multiplicative.toAdd x + 1 / 4 := by
  unfold sawtoothWeight
  rw [ite_eq_right_iff.mpr fun hle ↦ absurd hx1 (not_lt.mpr hle),
    sawtoothBase_eq_on_Icc 0 (by simp; linarith) (by simp; linarith)]
  simp only [Int.cast_zero, mul_zero, sub_zero, abs_of_nonpos hx2]
  ring

theorem sawtoothWeight_Ioc_zero_one {x : Multiplicative ℝ} (hx1 : 0 < Multiplicative.toAdd x)
    (hx2 : Multiplicative.toAdd x ≤ 1) :
    sawtoothWeight x = (7 / 4 : ℝ) * Multiplicative.toAdd x + 1 / 4 := by
  unfold sawtoothWeight
  rw [ite_eq_right_iff.mpr fun hle ↦ by linarith,
    sawtoothBase_eq_on_Icc 0 (by simp; linarith) (by simp; linarith)]
  simp only [Int.cast_zero, mul_zero, sub_zero, abs_of_nonneg hx1.le]

theorem sawtoothWeight_Ioc_odd {m : ℕ} (hm : Odd m) {x : Multiplicative ℝ}
    (hx1 : (m : ℝ) < Multiplicative.toAdd x) (hx2 : Multiplicative.toAdd x ≤ (m : ℝ) + 1) :
    sawtoothWeight x = -(7 / 4 : ℝ) * (Multiplicative.toAdd x - 1 - (m : ℝ)) + 1 / 4 := by
  obtain ⟨j, rfl⟩ := hm
  unfold sawtoothWeight
  have hm_nonneg : (0 : ℝ) ≤ (2 * j + 1 : ℕ) := Nat.cast_nonneg _
  rw [ite_eq_right_iff.mpr fun hle ↦ by linarith]
  have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * ((j + 1 : ℤ) : ℝ) - 1 := by push_cast; ring
  rw [sawtoothBase_eq_on_Icc (j + 1) (by linarith) (by linarith)]
  have hnonpos : Multiplicative.toAdd x - 2 * ((j + 1 : ℤ) : ℝ) ≤ 0 := by
    push_cast at *
    linarith
  rw [abs_of_nonpos hnonpos]
  push_cast
  ring

theorem sawtoothWeight_Ioc_even {m : ℕ} (hm : Even m) (hm_pos : 0 < m) {x : Multiplicative ℝ}
    (hx1 : (m : ℝ) < Multiplicative.toAdd x) (hx2 : Multiplicative.toAdd x ≤ (m : ℝ) + 1) :
    sawtoothWeight x = (7 / 4 : ℝ) * (Multiplicative.toAdd x - (m : ℝ)) + 1 / 4 := by
  obtain ⟨j, rfl⟩ := hm
  unfold sawtoothWeight
  have hm_pos' : (0 : ℝ) < (j + j : ℕ) := Nat.cast_pos.mpr hm_pos
  rw [ite_eq_right_iff.mpr fun hle ↦ by linarith]
  have hcast : ((j + j : ℕ) : ℝ) = 2 * ((j : ℤ) : ℝ) := by push_cast; ring
  rw [sawtoothBase_eq_on_Icc j (by linarith) (by linarith)]
  have hnonneg : 0 ≤ Multiplicative.toAdd x - 2 * ((j : ℤ) : ℝ) := by linarith
  rw [abs_of_nonneg hnonneg, hcast]

theorem sawtoothWeight_period_two {x : Multiplicative ℝ} (hx : 1 < Multiplicative.toAdd x) :
    sawtoothWeight x = sawtoothWeight (x * Multiplicative.ofAdd (-2)) := by
  unfold sawtoothWeight
  have hx_shift : Multiplicative.toAdd (x * Multiplicative.ofAdd (-2)) =
      Multiplicative.toAdd x - 2 := by
    simp [sub_eq_add_neg]
  rw [ite_eq_right_iff.mpr fun hle ↦ by linarith, hx_shift,
    ite_eq_right_iff.mpr fun hle ↦ by linarith]
  unfold sawtoothBase
  have hfloor : ⌊(Multiplicative.toAdd x - 2 + 1) / 2⌋ =
      ⌊(Multiplicative.toAdd x + 1) / 2⌋ - 1 := by
    have heq : (Multiplicative.toAdd x - 2 + 1) / 2 =
        (Multiplicative.toAdd x + 1) / 2 - 1 := by ring
    rw [heq, Int.floor_sub_one]
  rw [hfloor]
  push_cast
  congr 1; congr 1; congr 1
  ring

theorem sawtoothWeight_ge_quarter (x : Multiplicative ℝ) : 1 / 4 ≤ sawtoothWeight x := by
  unfold sawtoothWeight
  split_ifs
  · norm_num
  · unfold sawtoothBase
    have : 0 ≤ (7 / 4 : ℝ) *
        |Multiplicative.toAdd x - 2 * (⌊(Multiplicative.toAdd x + 1) / 2⌋ : ℝ)| := by
      positivity
    linarith

theorem sawtoothWeight_pos (x : Multiplicative ℝ) : 0 < sawtoothWeight x :=
  (by norm_num : (0 : ℝ) < 1 / 4).trans_le (sawtoothWeight_ge_quarter x)

theorem sawtoothWeight_le_two (x : Multiplicative ℝ) : sawtoothWeight x ≤ 2 := by
  unfold sawtoothWeight
  split_ifs with hx
  · exact le_rfl
  · push Not at hx
    let k : ℤ := ⌊(Multiplicative.toAdd x + 1) / 2⌋
    have hk_le : (k : ℝ) ≤ (Multiplicative.toAdd x + 1) / 2 := Int.floor_le _
    have hk_gt : (Multiplicative.toAdd x + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [sawtoothBase_eq_on_Icc k (by linarith) (by linarith)]
    have habs : |Multiplicative.toAdd x - 2 * (k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

theorem sawtoothWeight_bddAbove : BddAbove (Set.range sawtoothWeight) :=
  ⟨2, by rintro _ ⟨x, rfl⟩; exact sawtoothWeight_le_two x⟩

theorem sawtoothWeight_memLp : MemLp sawtoothWeight ∞ lebesgueAddMult :=
  memLp_top_of_bound sawtoothWeight_continuous.measurable.aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sawtoothWeight_pos x).le]
      exact sawtoothWeight_le_two x)

end SawtoothWeight

/-! ### Example 2.10: $J$-vector $\chi_{[0, 1/4]}$ and non-hypercyclicity of $T_{2, \omega}$ -/

section Example28

/-- Borel measurable space structure on `Multiplicative ℝ`. -/
local instance instMeasurableSpaceMultRealSawtooth : MeasurableSpace (Multiplicative ℝ) :=
  borel (Multiplicative ℝ)

/-- Borel space instance on `Multiplicative ℝ`. -/
local instance instBorelSpaceMultRealSawtooth : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩

/-- **Example 2.10 (part 1)** (`jvectoronLCG-77-arxiv.tex`, Section 2):
On $G = (\mathbb{R}, +)$ with Lebesgue measure, $a = 2$, and the sawtooth weight $\omega$, the
indicator $\chi_{[0, 1/4]} \in L^p(\mathbb{R})$ ($1 \le p < \infty$) is a $J$-vector for
$T_{2, \omega}$, so $T_{2, \omega}$ is $J$-class. -/
theorem example28_isJVector_indicator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    let a : Multiplicative ℝ := Multiplicative.ofAdd 2
    let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) (1 / 4)
    have hK : IsCompact K := isCompact_Icc.image continuous_ofAdd
    Dynamics.IsJVector
        (weightedTranslation lebesgueAddMult (p := p) a sawtoothWeight
          sawtoothWeight_continuous.measurable sawtoothWeight_pos sawtoothWeight_memLp)
        (MeasureTheory.indicatorConstLp p hK.measurableSet
          (IsCompact.measure_lt_top hK).ne (1 : ℂ)) ∧
      Dynamics.IsJClass
        (weightedTranslation lebesgueAddMult (p := p) a sawtoothWeight
          sawtoothWeight_continuous.measurable sawtoothWeight_pos sawtoothWeight_memLp) := by
  intro a K hK
  have : lebesgueAddMult.IsMulRightInvariant := lebesgueAddMult_isMulRightInvariant
  have : IsFiniteMeasureOnCompacts lebesgueAddMult := lebesgueAddMult_isFiniteMeasureOnCompacts
  have : lebesgueAddMult.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_of_secondCountable lebesgueAddMult
  have hK_pos : 0 < lebesgueAddMult K := by
    rw [lebesgueAddMult_def, Measure.map_apply continuous_ofAdd.measurable hK.measurableSet]
    have hpre : Multiplicative.ofAdd ⁻¹' K = Set.Icc (0 : ℝ) (1 / 4) := by
      ext t; simp [K]
    rw [hpre, Real.volume_Icc]
    norm_num
  have hi : ∀ Δ : Set (Multiplicative ℝ), IsCompact Δ → 0 < lebesgueAddMult Δ →
      ∃ (E : ℕ → Set (Multiplicative ℝ)) (n : ℕ → ℕ),
        StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
        Filter.Tendsto (fun k ↦ lebesgueAddMult (E k)) Filter.atTop (nhds (lebesgueAddMult Δ)) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a sawtoothWeight (n k) x))
            (lebesgueAddMult.restrict (E k)))
          Filter.atTop (nhds 0) := by
    intro Δ hΔ _
    refine ⟨fun _ ↦ Δ, fun k ↦ k, strictMono_id, fun _ ↦ Subset.rfl, fun _ ↦ hΔ.measurableSet,
      tendsto_const_nhds, ?_⟩
    rcases Δ.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      simp
    obtain ⟨R, hR⟩ := hΔ.isBounded.subset_closedBall (1 : Multiplicative ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt ((R + 1) / 2)
    have h_large : ∀ (i : ℕ) (x : Multiplicative ℝ), N ≤ i → x ∈ Δ →
        sawtoothWeight (x * a ^ (-(i : ℤ))) = 2 := by
      intro i x hi hx
      have hxR : |Multiplicative.toAdd x| ≤ R := by
        have h1 : dist (Multiplicative.toAdd x)
            (Multiplicative.toAdd (1 : Multiplicative ℝ)) ≤ R := Metric.mem_closedBall.mp (hR hx)
        rwa [Real.dist_eq, toAdd_one, sub_zero] at h1
      have hshift : Multiplicative.toAdd (x * a ^ (-(i : ℤ))) =
          Multiplicative.toAdd x - 2 * (i : ℝ) := by
        simp [a, sub_eq_add_neg]; ring
      have hi_gt : R + 1 < 2 * (i : ℝ) := by
        have h1 : (R + 1) / 2 < (i : ℝ) := hN.trans_le (Nat.cast_le.mpr hi)
        linarith
      have hle_neg1 : Multiplicative.toAdd (x * a ^ (-(i : ℤ))) ≤ -1 := by
        rw [hshift]
        have := (abs_le.mp hxR).2
        linarith
      exact sawtoothWeight_le_neg_one hle_neg1
    have h_bound : ∀ (k : ℕ) (x : Multiplicative ℝ), x ∈ Δ →
        invBackwardWeightProd a sawtoothWeight k x ≤ (8 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k := by
      intro k x hx
      rw [invBackwardWeightProd_apply, inv_le_iff_one_le_mul₀'
        (Finset.prod_pos fun _ _ ↦ sawtoothWeight_pos _)]
      by_cases hkN : k ≤ N
      · have hprod : ((4 : ℝ)⁻¹) ^ k ≤
            ∏ i ∈ Finset.range k, sawtoothWeight (x * a ^ (-(i : ℤ))) := by
          calc
            ((4 : ℝ)⁻¹) ^ k = ∏ _i ∈ Finset.range k, (1 / 4 : ℝ) := by simp
            _ ≤ ∏ i ∈ Finset.range k, sawtoothWeight (x * a ^ (-(i : ℤ))) :=
              prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i _ ↦ sawtoothWeight_ge_quarter _
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hkN
        have h4k : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hkN
        have h8 : (2 : ℝ) ^ N * (4 : ℝ) ^ N = (8 : ℝ) ^ N := by
          rw [← mul_pow]; norm_num
        calc
          1 = ((4 : ℝ)⁻¹) ^ k * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k) * (4 : ℝ) ^ k := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
          _ ≤ (∏ i ∈ Finset.range k, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
              ((2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k) * (4 : ℝ) ^ N := by
            have h_sub : ((4 : ℝ)⁻¹) ^ k * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k) ≤
                (∏ i ∈ Finset.range k, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
                  ((2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k) := by
              have h2k' : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k ≤ (2 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k :=
                mul_le_mul_of_nonneg_right h2k (pow_nonneg (by norm_num) k)
              exact mul_le_mul hprod h2k'
                (mul_nonneg (pow_nonneg (by norm_num) k) (pow_nonneg (by norm_num) k))
                (Finset.prod_nonneg fun _ _ ↦ (sawtoothWeight_pos _).le)
            exact mul_le_mul h_sub h4k (pow_nonneg (by norm_num) k)
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (sawtoothWeight_pos _).le)
                (mul_nonneg (pow_nonneg (by norm_num) N) (pow_nonneg (by norm_num) k)))
          _ = (∏ i ∈ Finset.range k, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
              ((8 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k) := by
            rw [← h8]; ring
      · push Not at hkN
        have hsplit : Finset.range k = Finset.Ico 0 N ∪ Finset.Ico N k := by
          rw [Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hkN.le).symm
        rw [hsplit, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 0 N k)]
        have h1 : ((4 : ℝ)⁻¹) ^ N ≤
            ∏ i ∈ Finset.Ico 0 N, sawtoothWeight (x * a ^ (-(i : ℤ))) := by
          calc
            ((4 : ℝ)⁻¹) ^ N = ∏ _i ∈ Finset.Ico 0 N, (1 / 4 : ℝ) := by simp
            _ ≤ ∏ i ∈ Finset.Ico 0 N, sawtoothWeight (x * a ^ (-(i : ℤ))) :=
              prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i _ ↦ sawtoothWeight_ge_quarter _
        have h2 : (2 : ℝ) ^ (k - N) ≤
            ∏ i ∈ Finset.Ico N k, sawtoothWeight (x * a ^ (-(i : ℤ))) := by
          calc
            (2 : ℝ) ^ (k - N) = ∏ _i ∈ Finset.Ico N k, (2 : ℝ) := by
              simp [Finset.prod_const, Nat.card_Ico]
            _ ≤ ∏ i ∈ Finset.Ico N k, sawtoothWeight (x * a ^ (-(i : ℤ))) :=
              prod_le_prod_nonneg _ (fun _ _ ↦ by norm_num) fun i hi ↦
                (h_large i x (Finset.mem_Ico.mp hi).1 hx).ge
        have hpow_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ N * (2 : ℝ) ^ (k - N) := by
          rw [← pow_add, Nat.add_sub_of_le hkN.le]
        calc
          1 = ((4 : ℝ) ^ N * ((4 : ℝ)⁻¹) ^ N) * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ k) := by
            rw [← mul_pow, ← mul_pow]; norm_num
          _ = ((4 : ℝ) ^ N * (2 : ℝ) ^ N * ((4 : ℝ)⁻¹) ^ N) *
                ((2 : ℝ) ^ (k - N) * ((2 : ℝ)⁻¹) ^ k) := by
            rw [hpow_eq]; ring
          _ ≤ ((8 : ℝ) ^ N *
                (∏ i ∈ Finset.Ico 0 N, sawtoothWeight (x * a ^ (-(i : ℤ))))) *
              ((∏ i ∈ Finset.Ico N k, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
                ((2 : ℝ)⁻¹) ^ k) := by
            have h42_eq : (4 : ℝ) ^ N * (2 : ℝ) ^ N = (8 : ℝ) ^ N := by
              rw [← mul_pow]; norm_num
            rw [h42_eq]
            have hleft : (8 : ℝ) ^ N * ((4 : ℝ)⁻¹) ^ N ≤
                (8 : ℝ) ^ N * ∏ i ∈ Finset.Ico 0 N, sawtoothWeight (x * a ^ (-(i : ℤ))) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) N)
            have hright : (2 : ℝ) ^ (k - N) * ((2 : ℝ)⁻¹) ^ k ≤
                (∏ i ∈ Finset.Ico N k, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
                  ((2 : ℝ)⁻¹) ^ k :=
              mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) k)
            exact mul_le_mul hleft hright
              (mul_nonneg (pow_nonneg (by norm_num) (k - N)) (pow_nonneg (by norm_num) k))
              (mul_nonneg (pow_nonneg (by norm_num) N)
                (Finset.prod_nonneg fun _ _ ↦ (sawtoothWeight_pos _).le))
          _ = (∏ i ∈ Finset.Ico 0 N, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
              (∏ i ∈ Finset.Ico N k, sawtoothWeight (x * a ^ (-(i : ℤ)))) *
              ((8 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k) := by ring
    have hb_tendsto : Filter.Tendsto (fun k : ℕ ↦ (8 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    have hofReal : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((8 : ℝ) ^ N * ((2 : ℝ)⁻¹) ^ k))
        Filter.atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
      fun k ↦ essSup_ofReal_restrict_le lebesgueAddMult hΔ.measurableSet fun x hx ↦ h_bound k x hx
  have hii : Filter.Tendsto
      (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a sawtoothWeight k x))
        (lebesgueAddMult.restrict K))
      Filter.atTop (nhds 0) := by
    have h_K_step : ∀ (i : ℕ) (x : Multiplicative ℝ), x ∈ K →
        sawtoothWeight (x * a ^ (i + 1)) ≤ 11 / 16 := by
      intro i x hx
      rcases hx with ⟨t, ⟨ht0, ht14⟩, rfl⟩
      have hshift : Multiplicative.toAdd (Multiplicative.ofAdd t * a ^ (i + 1)) =
          t + 2 * ((i + 1 : ℕ) : ℝ) := by
        simp [a, nsmul_eq_mul]; ring
      have h_periodic : ∀ (m : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 / 4 →
          sawtoothWeight (Multiplicative.ofAdd (s + 2 * (m : ℝ))) =
            sawtoothWeight (Multiplicative.ofAdd s) := by
        intro m
        induction m with
        | zero => intro s _ _; simp
        | succ m ih =>
          intro s hs0 hs14
          have hgt1 : 1 < Multiplicative.toAdd
              (Multiplicative.ofAdd (s + 2 * ((m + 1 : ℕ) : ℝ))) := by
            simp; linarith
          rw [sawtoothWeight_period_two hgt1]
          have hsub : Multiplicative.ofAdd (s + 2 * ((m + 1 : ℕ) : ℝ)) *
              Multiplicative.ofAdd (-2) =
              Multiplicative.ofAdd (s + 2 * (m : ℝ)) := by
            ext; simp; ring
          rw [hsub]
          exact ih s hs0 hs14
      have heq_arg : Multiplicative.ofAdd t * a ^ (i + 1) =
          Multiplicative.ofAdd (t + 2 * ((i + 1 : ℕ) : ℝ)) := by
        ext; exact hshift
      rw [heq_arg, h_periodic (i + 1) t ht0 ht14]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · rw [sawtoothWeight_Ioc_neg_one_zero (by simp) (by simp)]
        simp
        norm_num
      · rw [sawtoothWeight_Ioc_zero_one (by simpa using ht_pos) (by simp; linarith)]
        simp only [toAdd_ofAdd]
        linarith
    have h_K_bound : ∀ (k : ℕ) (x : Multiplicative ℝ), x ∈ K →
        forwardWeightProd a sawtoothWeight k x ≤ (11 / 16 : ℝ) ^ k := by
      intro k x hx
      rw [forwardWeightProd_apply]
      calc
        ∏ i ∈ Finset.range k, sawtoothWeight (x * a ^ (i + 1)) ≤
            ∏ _i ∈ Finset.range k, (11 / 16 : ℝ) :=
          prod_le_prod_nonneg _ (fun _ _ ↦ (sawtoothWeight_pos _).le) fun i _ ↦ h_K_step i x hx
        _ = (11 / 16 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]
    have hb_tendsto : Filter.Tendsto (fun k : ℕ ↦ (11 / 16 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hofReal : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((11 / 16 : ℝ) ^ k))
        Filter.atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
      fun k ↦ essSup_ofReal_restrict_le lebesgueAddMult hK.measurableSet
        fun x hx ↦ h_K_bound k x hx
  have hJvec := isJVector_indicator_of_weight_conditions lebesgueAddMult hp_top a
    (passesThroughCompacts_real_of_ne_zero (by norm_num)) sawtoothWeight
    sawtoothWeight_continuous.measurable sawtoothWeight_pos sawtoothWeight_memLp hK hK_pos
    hi hii
  refine ⟨hJvec, hJvec.isJClass (fun h0 ↦ ?_)⟩
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out (p := 1 ≤ p))).ne'
  have hnorm : ‖(MeasureTheory.indicatorConstLp p hK.measurableSet
      (IsCompact.measure_lt_top (μ := lebesgueAddMult) hK).ne (1 : ℂ) :
      Lp ℂ p lebesgueAddMult)‖ = 0 := by
    rw [h0, norm_zero]
  rw [norm_indicatorConstLp hp_ne_zero hp_top, norm_one, one_mul] at hnorm
  have hpos : 0 < (lebesgueAddMult.real K) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hK_pos.ne' (IsCompact.measure_lt_top hK).ne) _
  linarith

/-- **Example 2.10 (part 2)** (`jvectoronLCG-77-arxiv.tex`, Section 2):
The sawtooth weighted translation $T_{2, \omega}$ is not hypercyclic on $L^p(\mathbb{R})$. -/
theorem example28_not_isHypercyclic {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    let a : Multiplicative ℝ := Multiplicative.ofAdd 2
    ¬ Dynamics.IsHypercyclic
        (weightedTranslation lebesgueAddMult (p := p) a sawtoothWeight
          sawtoothWeight_continuous.measurable sawtoothWeight_pos sawtoothWeight_memLp) := by
  intro a
  have : lebesgueAddMult.IsMulRightInvariant := lebesgueAddMult_isMulRightInvariant
  let T := weightedTranslation lebesgueAddMult (p := p) a sawtoothWeight
    sawtoothWeight_continuous.measurable sawtoothWeight_pos sawtoothWeight_memLp
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  let S : Set (Multiplicative ℝ) :=
    ⋃ k : ℤ, Multiplicative.ofAdd '' Set.Icc (2 * (k : ℝ) + 1 / 2) (2 * (k : ℝ) + 1)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun _ ↦ (isCompact_Icc.image continuous_ofAdd).measurableSet
  have hS_weight : ∀ z ∈ S, 1 ≤ sawtoothWeight z := by
    intro z hz
    obtain ⟨k, t, ⟨ht1, ht2⟩, rfl⟩ := Set.mem_iUnion.mp hz
    rcases lt_or_ge k 0 with hk_neg | hk_nonneg
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hle_neg1 : Multiplicative.toAdd (Multiplicative.ofAdd t) ≤ -1 := by simp; linarith
      rw [sawtoothWeight_le_neg_one hle_neg1]
      norm_num
    · have h_shift : ∀ (m : ℕ) (s : ℝ), 1 / 2 ≤ s → s ≤ 1 →
          sawtoothWeight (Multiplicative.ofAdd (s + 2 * (m : ℝ))) =
            sawtoothWeight (Multiplicative.ofAdd s) := by
        intro m
        induction m with
        | zero => intro s _ _; simp
        | succ m ih =>
          intro s hs1 hs2
          have hgt1 : 1 < Multiplicative.toAdd
              (Multiplicative.ofAdd (s + 2 * ((m + 1 : ℕ) : ℝ))) := by
            simp; linarith
          rw [sawtoothWeight_period_two hgt1]
          have hsub : Multiplicative.ofAdd (s + 2 * ((m + 1 : ℕ) : ℝ)) *
              Multiplicative.ofAdd (-2) =
              Multiplicative.ofAdd (s + 2 * (m : ℝ)) := by
            ext; simp; ring
          rw [hsub]
          exact ih s hs1 hs2
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
      let s : ℝ := t - 2 * (m : ℝ)
      have hs1 : 1 / 2 ≤ s := by dsimp [s]; push_cast at ht1; linarith
      have hs2 : s ≤ 1 := by dsimp [s]; push_cast at ht2; linarith
      have ht_eq : Multiplicative.ofAdd t =
          Multiplicative.ofAdd (s + 2 * (m : ℝ)) := by
        ext; dsimp [s]; simp
      rw [ht_eq, h_shift m s hs1 hs2,
        sawtoothWeight_Ioc_zero_one (by simp; linarith) (by simp; linarith)]
      simp only [toAdd_ofAdd]
      linarith
  have hS_inv : ∀ (n : ℕ) (z : Multiplicative ℝ), z ∈ S ↔ z * a ^ (-(n : ℤ)) ∈ S := by
    intro n z
    simp only [S, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨k, t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨k - (n : ℤ), t - 2 * (n : ℝ), ⟨?_, ?_⟩, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · ext; simp [a, sub_eq_add_neg]; ring
    · rintro ⟨k, t, ⟨ht1, ht2⟩, heq⟩
      refine ⟨k + (n : ℤ), t + 2 * (n : ℝ), ⟨?_, ?_⟩, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · have hz_eq : z = Multiplicative.ofAdd t * a ^ n := by
          calc
            z = z * a ^ (-(n : ℤ)) * a ^ n := by
              rw [mul_assoc, ← zpow_natCast a n, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
            _ = Multiplicative.ofAdd t * a ^ n := by rw [heq]
        rw [hz_eq]
        ext; simp [a, nsmul_eq_mul]; ring
  rw [Dynamics.isHypercyclic_iff]
  rintro ⟨f, hf⟩
  rw [Dynamics.isHypercyclicVector_iff] at hf
  by_cases hfS : eLpNorm (S.indicator (f : Multiplicative ℝ → ℂ)) p lebesgueAddMult = 0
  · let K₀ : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (1 / 2 : ℝ) 1
    have hK₀ : IsCompact K₀ := isCompact_Icc.image continuous_ofAdd
    have hK₀_sub : K₀ ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩
      refine Set.mem_iUnion.mpr ⟨0, t, ?_, rfl⟩
      simpa using ht
    let g₀ : Lp ℂ p lebesgueAddMult :=
      indicatorConstLp p hK₀.measurableSet (IsCompact.measure_lt_top hK₀).ne (1 : ℂ)
    have hg₀_pos : 0 < ‖g₀‖ := by
      rw [norm_indicatorConstLp hp_ne_zero hp_top]
      have hμK₀ : 0 < lebesgueAddMult K₀ := by
        rw [lebesgueAddMult_def, Measure.map_apply continuous_ofAdd.measurable hK₀.measurableSet]
        have hpre : Multiplicative.ofAdd ⁻¹' K₀ = Set.Icc (1 / 2 : ℝ) 1 := by
          ext t; simp [K₀]
        rw [hpre, Real.volume_Icc]
        norm_num
      have htoReal_pos : 0 < (lebesgueAddMult.real K₀) :=
        ENNReal.toReal_pos hμK₀.ne' (IsCompact.measure_lt_top hK₀).ne
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos htoReal_pos _)
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      hf.inter_open_nonempty (Metric.ball g₀ (‖g₀‖ / 2)) Metric.isOpen_ball
        ⟨g₀, Metric.mem_ball_self (half_pos hg₀_pos)⟩
    have hf_ae_zero : ∀ᵐ z ∂lebesgueAddMult, z ∈ S → f z = 0 := by
      have hae0 := (eLpNorm_eq_zero_iff hp_ne_zero).mp hfS
      filter_upwards [hae0] with z hz hzS
      simpa [Set.indicator_of_mem hzS] using hz
    have hTn_ae_zero : ∀ᵐ x ∂lebesgueAddMult, x ∈ S → ((T ^ n) f) x = 0 := by
      have hmp := measurePreserving_mul_zpow_neg lebesgueAddMult a n
      have hshift_ae : ∀ᵐ x ∂lebesgueAddMult, x * a ^ (-(n : ℤ)) ∈ S → f (x * a ^ (-(n : ℤ))) = 0 :=
        hmp.quasiMeasurePreserving.ae hf_ae_zero
      filter_upwards [weightedTranslation_pow_ae lebesgueAddMult (p := p) a sawtoothWeight
        sawtoothWeight_continuous.measurable sawtoothWeight_pos sawtoothWeight_memLp n f,
        hshift_ae] with x hxT hxS hx_in_S
      rw [hxT, hxS ((hS_inv n x).mp hx_in_S), mul_zero]
    have hnorm_ge : ‖g₀‖ ≤ ‖(T ^ n) f - g₀‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      have hae_g₀ : (g₀ : Multiplicative ℝ → ℂ) =ᵐ[lebesgueAddMult] K₀.indicator fun _ ↦ (1 : ℂ) :=
        indicatorConstLp_coeFn
      rw [eLpNorm_congr_ae hae_g₀]
      refine eLpNorm_mono_ae
        ((measurable_const.indicator hK₀.measurableSet).aestronglyMeasurable) ?_
      filter_upwards [Lp.coeFn_sub ((T ^ n) f) g₀, hae_g₀, hTn_ae_zero] with x hsub hg0 hxT
      rw [hsub, Pi.sub_apply, hg0]
      by_cases hxK₀ : x ∈ K₀
      · rw [hxT (hK₀_sub hxK₀), zero_sub, norm_neg]
      · simp [Set.indicator_of_notMem hxK₀]
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    linarith
  · have hfin_eLp : eLpNorm (S.indicator (f : Multiplicative ℝ → ℂ)) p lebesgueAddMult ≠ ∞ :=
      ne_top_of_le_ne_top (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_eNorm ((Lp.aestronglyMeasurable f).indicator hS_meas) fun x ↦ by
          by_cases hx : x ∈ S
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx])
    let c : ℝ := (eLpNorm (S.indicator (f : Multiplicative ℝ → ℂ)) p lebesgueAddMult).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hfS hfin_eLp
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      hf.inter_open_nonempty (Metric.ball (0 : Lp ℂ p lebesgueAddMult) (c / 2)) Metric.isOpen_ball
        ⟨0, by simp only [Metric.mem_ball, dist_self]; exact half_pos hc_pos⟩
    have hnorm_ge : c ≤ ‖(T ^ n) f‖ := by
      rw [Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_weightedTranslation_pow]
      refine eLpNorm_mono_eNorm ((Lp.aestronglyMeasurable f).indicator hS_meas) fun x ↦ ?_
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, eNorm_mul]
        have hfw_ge : 1 ≤ forwardWeightProd a sawtoothWeight n x := by
          rw [forwardWeightProd_apply]
          refine one_le_prod_of_one_le _ fun i _ ↦ hS_weight _ ?_
          have h_pos_mem : ∀ (m : ℕ) (z : Multiplicative ℝ), z ∈ S → z * a ^ m ∈ S := by
            intro m z hz
            have h1 : (z * a ^ m) * a ^ (-(m : ℤ)) = z := by
              rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
            exact (hS_inv m (z * a ^ m)).mpr (h1.symm ▸ hz)
          exact h_pos_mem (i + 1) x hxS
        have hw_ge : (1 : ℝ≥0∞) ≤ ‖(forwardWeightProd a sawtoothWeight n x : ℂ)‖ₑ := by
          have h1 : (1 : ℝ) ≤ ‖(forwardWeightProd a sawtoothWeight n x : ℂ)‖ := by
            rw [Complex.norm_real,
              Real.norm_of_nonneg (forwardWeightProd_pos a sawtoothWeight_pos n x).le]
            exact hfw_ge
          exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp h1)
        calc
          ‖f x‖ₑ = 1 * ‖f x‖ₑ := (one_mul _).symm
          _ ≤ ‖(forwardWeightProd a sawtoothWeight n x : ℂ)‖ₑ * ‖f x‖ₑ :=
            mul_le_mul_of_nonneg_right hw_ge zero_le
      · simp [Set.indicator_of_notMem hxS]
    rw [Metric.mem_ball, dist_zero_right] at hy_ball
    linarith

end Example28

end Papers.arxiv_2506_04730
