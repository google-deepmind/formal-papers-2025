module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Papers.arxiv_2507_04780.IntervalMaps

/-!
# Complex Quadratic Map, Backward Preimage Equidistribution, and Worked Examples

Formalization of the complex quadratic (Julia/Mandelbrot) map preimages, invariant measures and
backward preimage equidistribution laws, and concrete worked examples (logistic $x_0 = 0.35, n = 3$
and Appendix A tent $x_0 = 0.68, n = 7$) from Section III, Section V.A, and Appendix A of
Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic Systems:
An Algorithmic Information Theory Approach*, `arXiv:2507.04780v2`
(`main_PhysD_revision.tex`).

## Main declarations

* Complex quadratic map (`Complex.quadraticMap`):
  `Papers.arxiv_2507_04780.quadraticInvPlus`,
  `Papers.arxiv_2507_04780.quadraticInvMinus`,
  `Papers.arxiv_2507_04780.preimage_quadraticMap_eq`,
  `Papers.arxiv_2507_04780.ncard_preimage_quadraticMap_of_ne`,
  `Papers.arxiv_2507_04780.ncard_preimage_quadraticMap_self`,
  `Papers.arxiv_2507_04780.finite_preimage_iterate_quadraticMap`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_quadraticMap`.
* Invariant measures and backward preimage equidistribution:
  `Papers.arxiv_2507_04780.measurePreserving_fullLogisticMap_arcsineMeasure`,
  `Papers.arxiv_2507_04780.measurePreserving_betaMap_two_restrict_Ico`,
  `Papers.arxiv_2507_04780.tendsto_bernoulliPreimage_average`,
  `Papers.arxiv_2507_04780.tendsto_tentPreimage_average`,
  `Papers.arxiv_2507_04780.tendsto_logisticFourPreimage_average_arcsine`,
  `Papers.arxiv_2507_04780.tendsto_logisticFourPreimage_average_tauCeti`,
  `Papers.arxiv_2507_04780.tendsto_logisticFourPreimage_average_beta`,
  `Papers.arxiv_2507_04780.tendsto_logisticFourPreimage_average_density`.
* Concrete worked examples:
  `Papers.arxiv_2507_04780.iterate_three_fullLogisticMap_seven_twentieths`,
  `Papers.arxiv_2507_04780.ncard_preimage_logistic_example`,
  `Papers.arxiv_2507_04780.not_irrational_iff_of_mem_preimage_logistic_example`,
  `Papers.arxiv_2507_04780.ncard_rational_preimage_logistic_example`,
  `Papers.arxiv_2507_04780.ncard_irrational_preimage_logistic_example`,
  `Papers.arxiv_2507_04780.iterate_seven_tentMap_seventeen_twentyfifths`,
  `Papers.arxiv_2507_04780.ncard_preimage_tent_example`,
  `Papers.arxiv_2507_04780.exists_nat_div_ten_pow_six_of_mem_preimage_tent_example`,
  `Papers.arxiv_2507_04780.two_decimal_preimage_tent_example_eq`,
  `Papers.arxiv_2507_04780.ncard_two_decimal_preimage_tent_example`.

## Source correspondence

Corresponds to `main_PhysD_revision.tex` (`arXiv:2507.04780v2`):
* Section III.A (lines 287–293), Eq. (8): complex quadratic map $f(z) = z^2 + c$, inverse branches
  $\pm\sqrt{z - c}$, $2^n$ preimages off the postcritical set, Beta$(1/2, 1/2)$ arcsine law for
  logistic $\mu = 4$, and uniform $[0, 1]$ backward equidistribution for tent and Bernoulli maps.
* Section III.A (lines 296–301) & Section V.A (lines 511–528): logistic $x_0 = 0.35$, $n = 3$
  forward orbit, $8$-element preimage set, and rational-vs-irrational dichotomy (`0.35` and `0.65`
  rational, the remaining $6$ irrational).
* Appendix A (lines 1317–1373): tent $x_0 = 0.68$, $n = 7$ forward iterate $0.96$,
  $128$-element preimage set, $6$-digit terminating-decimal rationality of every candidate,
  and exact $8$-element characterization of the $2$-decimal-place candidates (`0.07, 0.18, 0.32,
  0.43, 0.57, 0.68, 0.82, 0.93`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

open Filter Function MeasureTheory Set
open Dynamics
open scoped Topology

/-! ### Section 1: Complex Quadratic Map Preimages Off the Postcritical Set -/

section ComplexQuadraticPreimages

/-- Principal square-root inverse branch $(w - c)^{1/2}$ of `Complex.quadraticMap c`. -/
@[nolint defsWithUnderscore] noncomputable def quadraticInvPlus (c w : ℂ) : ℂ :=
  (w - c) ^ (2⁻¹ : ℂ)

/-- Definitional unfolding of `quadraticInvPlus`. -/
theorem quadraticInvPlus_def (c : ℂ) :
    quadraticInvPlus c = fun w ↦ (w - c) ^ (2⁻¹ : ℂ) := by rfl

@[simp, grind =]
theorem quadraticInvPlus_apply (c w : ℂ) :
    quadraticInvPlus c w = (w - c) ^ (2⁻¹ : ℂ) := by rfl

/-- Opposite square-root inverse branch $-(w - c)^{1/2}$ of `Complex.quadraticMap c`. -/
@[nolint defsWithUnderscore] noncomputable def quadraticInvMinus (c w : ℂ) : ℂ :=
  -((w - c) ^ (2⁻¹ : ℂ))

/-- Definitional unfolding of `quadraticInvMinus`. -/
theorem quadraticInvMinus_def (c : ℂ) :
    quadraticInvMinus c = fun w ↦ -((w - c) ^ (2⁻¹ : ℂ)) := by rfl

@[simp, grind =]
theorem quadraticInvMinus_apply (c w : ℂ) :
    quadraticInvMinus c w = -((w - c) ^ (2⁻¹ : ℂ)) := by rfl

private lemma quadraticInvPlus_sq (c w : ℂ) :
    quadraticInvPlus c w ^ 2 = w - c := by
  rw [quadraticInvPlus_apply]
  simp

/-- Exact one-step preimage set for `Complex.quadraticMap c` at any target $w \in \mathbb{C}$. -/
theorem preimage_quadraticMap_eq (c w : ℂ) :
    {z : ℂ | Complex.quadraticMap c z = w} = {quadraticInvPlus c w, quadraticInvMinus c w} := by
  ext z
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Complex.quadraticMap_def,
    quadraticInvMinus_apply, ← quadraticInvPlus_apply]
  have hiff : z ^ 2 + c = w ↔ z ^ 2 = quadraticInvPlus c w ^ 2 := by
    rw [quadraticInvPlus_sq]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  exact hiff.trans sq_eq_sq_iff_eq_or_eq_neg

/-- Finiteness of the one-step preimage under `Complex.quadraticMap c`. -/
theorem finite_preimage_quadraticMap (c w : ℂ) :
    ({z : ℂ | Complex.quadraticMap c z = w}).Finite := by
  rw [preimage_quadraticMap_eq]
  exact Set.toFinite _

/-- For every non-critical target $w \ne c$, `Complex.quadraticMap c` has exactly $2$ preimages
in $\mathbb{C}$. -/
theorem ncard_preimage_quadraticMap_of_ne {c w : ℂ} (hw : w ≠ c) :
    Set.ncard {z : ℂ | Complex.quadraticMap c z = w} = 2 := by
  rw [preimage_quadraticMap_eq]
  refine Set.ncard_pair fun h ↦ ?_
  have h0 : quadraticInvPlus c w = 0 := by
    rw [quadraticInvMinus_apply, ← quadraticInvPlus_apply] at h
    exact CharZero.eq_neg_self_iff.mp h
  have hsq : w - c = 0 := by
    have hq := (quadraticInvPlus_sq c w).symm
    rw [h0, sq, mul_zero] at hq
    exact hq
  exact hw (sub_eq_zero.mp hsq)

/-- At the critical value $w = c$, the preimage of `Complex.quadraticMap c` is `{0}`. -/
theorem preimage_quadraticMap_self (c : ℂ) :
    {z : ℂ | Complex.quadraticMap c z = c} = {0} := by
  ext z
  simp [Complex.quadraticMap_def]

/-- At the critical value $w = c$, `Complex.quadraticMap c` has preimage cardinality $1$. -/
theorem ncard_preimage_quadraticMap_self (c : ℂ) :
    Set.ncard {z : ℂ | Complex.quadraticMap c z = c} = 1 := by
  rw [preimage_quadraticMap_self, Set.ncard_singleton]

/-- Off the first $n$ postcritical points $q_c(0), \dots, q_c^{[n]}(0)$, the $n$-th iterate
preimage of $w$ under `Complex.quadraticMap c` is finite of cardinality $2^n$. -/
theorem finite_and_ncard_preimage_iterate_quadraticMap :
    ∀ (n : ℕ) {c w : ℂ},
      (∀ j : Fin n, (Complex.quadraticMap c)^[j.val + 1] 0 ≠ w) →
      ({z : ℂ | (Complex.quadraticMap c)^[n] z = w}).Finite ∧
        Set.ncard {z : ℂ | (Complex.quadraticMap c)^[n] z = w} = 2 ^ n
  | 0, c, w, _ => by
    have hset : {z : ℂ | (Complex.quadraticMap c)^[0] z = w} = {w} := by
      ext z
      simp
    rw [hset]
    exact ⟨Set.finite_singleton w, by simp⟩
  | n + 1, c, w, hw => by
    have hwc : w ≠ c := by
      have h0 := hw ⟨0, Nat.succ_pos n⟩
      simpa using h0.symm
    have hne : quadraticInvPlus c w ≠ quadraticInvMinus c w := by
      intro h
      have h0 : quadraticInvPlus c w = 0 := by
        rw [quadraticInvMinus_apply, ← quadraticInvPlus_apply] at h
        exact CharZero.eq_neg_self_iff.mp h
      have hsq : w - c = 0 := by
        have hq := (quadraticInvPlus_sq c w).symm
        rw [h0, sq, mul_zero] at hq
        exact hq
      exact hwc (sub_eq_zero.mp hsq)
    have hmem : ∀ u, Complex.quadraticMap c u = w →
        ∀ j : Fin n, (Complex.quadraticMap c)^[j.val + 1] 0 ≠ u := by
      intro u hu j hj
      have hj' := hw ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      apply hj'
      change (Complex.quadraticMap c)^[j.val + 2] 0 = w
      rw [Function.iterate_succ_apply', hj, hu]
    have hu₁ : Complex.quadraticMap c (quadraticInvPlus c w) = w := by
      rw [Complex.quadraticMap_def, quadraticInvPlus_sq, sub_add_cancel]
    have hu₂ : Complex.quadraticMap c (quadraticInvMinus c w) = w := by
      rw [Complex.quadraticMap_def, quadraticInvMinus_apply, neg_sq,
        ← quadraticInvPlus_apply, quadraticInvPlus_sq, sub_add_cancel]
    obtain ⟨hfin₁, hcard₁⟩ :=
      finite_and_ncard_preimage_iterate_quadraticMap n (hmem _ hu₁)
    obtain ⟨hfin₂, hcard₂⟩ :=
      finite_and_ncard_preimage_iterate_quadraticMap n (hmem _ hu₂)
    have hdecomp : {z : ℂ | (Complex.quadraticMap c)^[n + 1] z = w} =
        {z : ℂ | (Complex.quadraticMap c)^[n] z = quadraticInvPlus c w} ∪
          {z : ℂ | (Complex.quadraticMap c)^[n] z = quadraticInvMinus c w} := by
      ext z
      simp only [mem_ofPred_eq, mem_union, Function.iterate_succ_apply']
      have hpre := Set.ext_iff.mp (preimage_quadraticMap_eq c w) ((Complex.quadraticMap c)^[n] z)
      simpa using hpre
    have hdisj : Disjoint
        {z : ℂ | (Complex.quadraticMap c)^[n] z = quadraticInvPlus c w}
        {z : ℂ | (Complex.quadraticMap c)^[n] z = quadraticInvMinus c w} := by
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      exact hne (hz₁.symm.trans hz₂)
    rw [hdecomp]
    refine ⟨hfin₁.union hfin₂, ?_⟩
    rw [Set.ncard_union_eq hdisj hfin₁ hfin₂, hcard₁, hcard₂, pow_succ']
    ring

/-- Finiteness of the $n$-th iterate preimage under `Complex.quadraticMap c` off the
postcritical set. -/
theorem finite_preimage_iterate_quadraticMap (n : ℕ) {c w : ℂ}
    (hw : ∀ j : Fin n, (Complex.quadraticMap c)^[j.val + 1] 0 ≠ w) :
    ({z : ℂ | (Complex.quadraticMap c)^[n] z = w}).Finite :=
  (finite_and_ncard_preimage_iterate_quadraticMap n hw).1

/-- Exact $2^n$ cardinality of the $n$-th iterate preimage under `Complex.quadraticMap c` off the
postcritical set. -/
theorem ncard_preimage_iterate_quadraticMap (n : ℕ) {c w : ℂ}
    (hw : ∀ j : Fin n, (Complex.quadraticMap c)^[j.val + 1] 0 ≠ w) :
    Set.ncard {z : ℂ | (Complex.quadraticMap c)^[n] z = w} = 2 ^ n :=
  (finite_and_ncard_preimage_iterate_quadraticMap n hw).2

end ComplexQuadraticPreimages

/-! ### Section 2: Invariant Measures and Backward Preimage Equidistribution -/

section InvariantMeasuresAndEquidistribution

/-- `Dynamics.fullLogisticMap` preserves the arcsine probability measure
`Dynamics.arcsineMeasure`. -/
theorem measurePreserving_fullLogisticMap_arcsineMeasure :
    MeasurePreserving fullLogisticMap arcsineMeasure arcsineMeasure := by
  simpa only [fullLogisticMap_def] using measurePreserving_logisticFour_arcsineMeasure

/-- The Bernoulli doubling map `Dynamics.betaMap 2` preserves Lebesgue measure restricted to
$[0, 1)$. -/
theorem measurePreserving_betaMap_two_restrict_Ico :
    MeasurePreserving (betaMap 2) (volume.restrict (Ico (0 : ℝ) 1))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hmp := measurePreserving_betaMap_parryMeasure (by norm_num : (1 : ℝ) < 2)
  rwa [← h2, parryMeasure_natCast (by norm_num : 2 ≤ 2)] at hmp

/-- Integral bridge identifying `Dynamics.arcsineMeasure` integrals with the explicit
Beta$(1/2, 1/2)$ density $(\pi \sqrt{x(1 - x)})^{-1}$ on $(0, 1)$. -/
theorem integral_arcsineMeasure_eq_withDensity (φ : ℝ → ℝ) :
    ∫ x, φ x ∂arcsineMeasure =
      ∫ x in Ioo (0 : ℝ) 1, (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ * φ x := by
  rw [arcsineMeasure_eq_withDensity]
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * Real.sqrt (x * (1 - x)))⁻¹) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_id.mul (measurable_const.sub measurable_id)).sqrt).inv)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hpos : 0 ≤ (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]

private lemma dyadic_cell_subset_Icc (n : ℕ) (k : Fin (2 ^ n)) :
    Icc ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n) ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_le : (k.val : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast k.isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hpow_pos.le).trans hx.1,
    hx.2.trans ((div_le_one hpow_pos).mpr hk_le)⟩

private lemma tendsto_dyadic_riemann_sum
    (xSeq : (n : ℕ) → Fin (2 ^ n) → ℝ)
    (hxSeq : ∀ n (k : Fin (2 ^ n)),
      xSeq n k ∈ Icc ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (xSeq n k))
      atTop (nhds (∫ x in Icc (0 : ℝ) 1, φ x)) := by
  have hint_eq : ∫ x in Icc (0 : ℝ) 1, φ x = ∫ x in (0 : ℝ)..1, φ x := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [hint_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hφ)
      (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_lt : ((2 : ℝ) ^ n)⁻¹ < δ := by
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have heq : ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]
    linarith [hpow_le, hN]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (2 : ℝ) ^ n
  have ha0 : a 0 = 0 := by simp [a]
  have ha2n : a (2 ^ n) = 1 := by
    dsimp [a]
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpow_pos.ne']
  have hint_cell : ∀ k < 2 ^ n, IntervalIntegrable φ volume (a k) (a (k + 1)) := fun k hk ↦ by
    have hak_le : a k ≤ a (k + 1) := by
      dsimp [a]
      apply div_le_div_of_nonneg_right _ hpow_pos.le
      push_cast
      linarith
    have hsub : uIcc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le hak_le]
      dsimp [a]
      push_cast
      exact dyadic_cell_subset_Icc n ⟨k, hk⟩
    exact (hφ.mono hsub).intervalIntegrable
  have hsum_int : ∑ k ∈ Finset.range (2 ^ n), ∫ x in a k..a (k + 1), φ x =
      ∫ x in (0 : ℝ)..1, φ x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint_cell, ha0, ha2n]
  have hfin_int : ∑ k : Fin (2 ^ n), ∫ x in a k.val..a (k.val + 1), φ x =
      ∫ x in (0 : ℝ)..1, φ x := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), φ x)]
    exact hsum_int
  have hconst_int : ∀ k : Fin (2 ^ n),
      ((2 : ℝ) ^ n)⁻¹ * φ (xSeq n k) = ∫ _ in a k.val..a (k.val + 1), φ (xSeq n k) := fun k ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show a (k.val + 1) - a k.val = ((2 : ℝ) ^ n)⁻¹ by
        dsimp [a]
        push_cast
        ring,
      mul_comm]
  have hdiff : ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (xSeq n k) - ∫ x in (0 : ℝ)..1, φ x =
      ∑ k : Fin (2 ^ n), ∫ x in a k.val..a (k.val + 1), (φ (xSeq n k) - φ x) := by
    rw [Finset.mul_sum, ← hfin_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hconst_int k]
    exact (intervalIntegral.integral_sub intervalIntegrable_const (hint_cell k.val k.isLt)).symm
  rw [Real.dist_eq, hdiff]
  have hle_sum : |∑ k : Fin (2 ^ n), ∫ x in a k.val..a (k.val + 1), (φ (xSeq n k) - φ x)| ≤
      ∑ k : Fin (2 ^ n), |∫ x in a k.val..a (k.val + 1), (φ (xSeq n k) - φ x)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ k : Fin (2 ^ n),
      |∫ x in a k.val..a (k.val + 1), (φ (xSeq n k) - φ x)| ≤
        (ε / 2) * ((2 : ℝ) ^ n)⁻¹ := fun k ↦ by
    have hak_le : a k.val ≤ a (k.val + 1) := by
      dsimp [a]
      apply div_le_div_of_nonneg_right _ hpow_pos.le
      push_cast
      linarith
    have hbound : ∀ x ∈ uIoc (a k.val) (a (k.val + 1)), ‖φ (xSeq n k) - φ x‖ ≤ ε / 2 := by
      intro x hx
      rw [uIoc_of_le hak_le] at hx
      have hx_Icc : x ∈ Icc ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n) := by
        dsimp [a] at hx
        push_cast at hx
        exact ⟨hx.1.le, hx.2⟩
      have hxk_Icc :
          xSeq n k ∈ Icc ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n) :=
        hxSeq n k
      have hx_01 : x ∈ Icc (0 : ℝ) 1 := dyadic_cell_subset_Icc n k hx_Icc
      have hxk_01 : xSeq n k ∈ Icc (0 : ℝ) 1 := dyadic_cell_subset_Icc n k hxk_Icc
      have hdist_x : dist (xSeq n k) x < δ := by
        rw [Real.dist_eq]
        have hdiff_len :
            |xSeq n k - x| ≤ ((k.val : ℝ) + 1) / (2 : ℝ) ^ n - (k.val : ℝ) / (2 : ℝ) ^ n :=
          abs_sub_le_iff.mpr ⟨by linarith [hxk_Icc.2, hx_Icc.1],
            by linarith [hx_Icc.2, hxk_Icc.1]⟩
        have hlen : ((k.val : ℝ) + 1) / (2 : ℝ) ^ n - (k.val : ℝ) / (2 : ℝ) ^ n =
            ((2 : ℝ) ^ n)⁻¹ := by ring
        linarith
      exact (hδ (xSeq n k) hxk_01 x hx_01 hdist_x).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hnorm
    have hlen : |a (k.val + 1) - a k.val| = ((2 : ℝ) ^ n)⁻¹ := by
      rw [show a (k.val + 1) - a k.val = ((2 : ℝ) ^ n)⁻¹ by
        dsimp [a]
        push_cast
        ring, abs_of_pos (inv_pos.mpr hpow_pos)]
    rwa [hlen] at hnorm
  have hsum_le : ∑ k : Fin (2 ^ n), |∫ x in a k.val..a (k.val + 1), (φ (xSeq n k) - φ x)| ≤
      ∑ _k : Fin (2 ^ n), (ε / 2) * ((2 : ℝ) ^ n)⁻¹ :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hconst_sum : (∑ _k : Fin (2 ^ n), (ε / 2) * ((2 : ℝ) ^ n)⁻¹) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow_pos.ne']
  linarith

/-- **Bernoulli backward uniform equidistribution**: for every $y \in [0, 1)$ and every continuous
observable $\varphi$ on $[0, 1]$, the uniform average over the $2^n$ preimages of $y$ under
`Dynamics.betaMap 2` converges to $\int_{[0, 1]} \varphi(x)\,dx$. -/
theorem tendsto_bernoulliPreimage_average {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (bernoulliPreimage n y k))
      atTop (nhds (∫ x in Icc (0 : ℝ) 1, φ x)) :=
  tendsto_dyadic_riemann_sum (fun n k ↦ bernoulliPreimage n y k)
    (fun n k ↦ Ico_subset_Icc_self (bernoulliPreimage_mem_dyadic_Ico n hy k)) hφ

/-- **Tent backward uniform equidistribution**: for every $y \in [0, 1]$ and every continuous
observable $\varphi$ on $[0, 1]$, the uniform average over the $2^n$ indexed preimages of $y$
under `Dynamics.tentMap` converges to $\int_{[0, 1]} \varphi(x)\,dx$. -/
theorem tendsto_tentPreimage_average {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (tentPreimage n y k))
      atTop (nhds (∫ x in Icc (0 : ℝ) 1, φ x)) :=
  tendsto_dyadic_riemann_sum (fun n k ↦ tentPreimage n y k)
    (fun n k ↦ tentPreimage_mem_dyadic_Icc n hy k) hφ

private lemma integral_ulamVonNeumannMap_eq_arcsineMeasure {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    ∫ t in Icc (0 : ℝ) 1, φ (ulamVonNeumannMap t) = ∫ x, φ x ∂arcsineMeasure := by
  have hcompl : arcsineMeasure (Icc (0 : ℝ) 1)ᶜ = 0 := by
    have hpre : ulamVonNeumannMap ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext t
      simp only [mem_preimage, mem_compl_iff, not_not, mem_empty_iff_false, iff_false]
      exact ulamVonNeumannMap_mem_unitInterval t
    rw [arcsineMeasure_def,
      Measure.map_apply continuous_ulamVonNeumannMap.measurable measurableSet_Icc.compl, hpre,
      measure_empty]
  have hres : arcsineMeasure.restrict (Icc (0 : ℝ) 1) = arcsineMeasure :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)
  have h_aesm : AEStronglyMeasurable φ arcsineMeasure := by
    rw [← hres]
    exact hφ.aestronglyMeasurable measurableSet_Icc
  rw [arcsineMeasure_def,
    integral_map continuous_ulamVonNeumannMap.measurable.aemeasurable h_aesm]

/-- **Full logistic backward arcsine equidistribution**: for every $y \in [0, 1]$ and every
continuous observable $\varphi$ on $[0, 1]$, the uniform average over the $2^n$ indexed preimages
of $y$ under `Dynamics.fullLogisticMap` converges to the `Dynamics.arcsineMeasure` expectation. -/
theorem tendsto_logisticFourPreimage_average_arcsine {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (logisticFourPreimage n y k))
      atTop (nhds (∫ x, φ x ∂arcsineMeasure)) := by
  have hcomp : ContinuousOn (fun t : ℝ ↦ φ (ulamVonNeumannMap t)) (Icc (0 : ℝ) 1) :=
    hφ.comp continuous_ulamVonNeumannMap.continuousOn mapsTo_ulamVonNeumannMap_unitInterval
  have ht := tendsto_tentPreimage_average (mapsTo_ulamInvMap_Icc hy) hcomp
  simpa only [logisticFourPreimage_apply, integral_ulamVonNeumannMap_eq_arcsineMeasure hφ] using ht

/-- **Full logistic backward $\mathrm{Beta}(1/2, 1/2)$ equidistribution** in terms of
`TauCeti.Probability.arcsineMeasure`. -/
theorem tendsto_logisticFourPreimage_average_tauCeti {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (logisticFourPreimage n y k))
      atTop (nhds (∫ x, φ x ∂TauCeti.Probability.arcsineMeasure)) := by
  rw [← arcsineMeasure_eq_tauCeti]
  exact tendsto_logisticFourPreimage_average_arcsine hy hφ

/-- **Full logistic backward $\mathrm{Beta}(1/2, 1/2)$ equidistribution** in terms of
`ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)`. -/
theorem tendsto_logisticFourPreimage_average_beta {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (logisticFourPreimage n y k))
      atTop (nhds (∫ x, φ x ∂ProbabilityTheory.betaMeasure (1 / 2) (1 / 2))) := by
  rw [← TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  exact tendsto_logisticFourPreimage_average_tauCeti hy hφ

/-- **Full logistic backward equidistribution** against the explicit Lebesgue arcsine density
$(\pi \sqrt{x(1 - x)})^{-1}$ on $(0, 1)$. -/
theorem tendsto_logisticFourPreimage_average_density {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ k : Fin (2 ^ n), φ (logisticFourPreimage n y k))
      atTop (nhds (∫ x in Ioo (0 : ℝ) 1, (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ * φ x)) := by
  rw [← integral_arcsineMeasure_eq_withDensity φ]
  exact tendsto_logisticFourPreimage_average_arcsine hy hφ

end InvariantMeasuresAndEquidistribution

/-! ### Section 3: Concrete Worked Examples -/

section WorkedExamples

/-- First forward iterate of $x_0 = 0.35 = 7/20$ under `Dynamics.fullLogisticMap`:
$L_4(7/20) = 91/100 = 0.91$. -/
theorem fullLogisticMap_seven_twentieths : fullLogisticMap (7 / 20) = 91 / 100 := by
  rw [fullLogisticMap_apply]
  norm_num

/-- Second forward iterate of $x_0 = 0.35 = 7/20$ under `Dynamics.fullLogisticMap`:
$L_4^{[2]}(7/20) = 819/2500 = 0.3276$. -/
theorem iterate_two_fullLogisticMap_seven_twentieths :
    (fullLogisticMap^[2]) (7 / 20) = 819 / 2500 := by
  change fullLogisticMap (fullLogisticMap (7 / 20)) = 819 / 2500
  rw [fullLogisticMap_seven_twentieths, fullLogisticMap_apply]
  norm_num

/-- Third forward iterate of $x_0 = 0.35 = 7/20$ under `Dynamics.fullLogisticMap`:
$L_4^{[3]}(7/20) = 1376739/1562500 = 0.88111296$. -/
theorem iterate_three_fullLogisticMap_seven_twentieths :
    (fullLogisticMap^[3]) (7 / 20) = 1376739 / 1562500 := by
  change fullLogisticMap ((fullLogisticMap^[2]) (7 / 20)) = 1376739 / 1562500
  rw [iterate_two_fullLogisticMap_seven_twentieths, fullLogisticMap_apply]
  norm_num

/-- Finiteness of the $8$-element preimage of $0.88111296 = 1376739 / 1562500$ under $L_4^{[3]}$
in $[0, 1]$. -/
theorem finite_preimage_logistic_example :
    ({x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500}).Finite :=
  finite_preimage_iterate_fullLogisticMap 3 (by constructor <;> norm_num)

/-- The $3$-step preimage of $0.88111296 = 1376739 / 1562500$ under `Dynamics.fullLogisticMap` in
$[0, 1]$ has exact cardinality $8$. -/
theorem ncard_preimage_logistic_example :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500} = 8 := by
  simpa using ncard_preimage_iterate_fullLogisticMap 3
    (show (1376739 / 1562500 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)

private lemma not_rat_sq_eq_91 (r : ℚ) : r ^ 2 ≠ 91 := by
  intro hr
  have hirr : Irrational (Real.sqrt 91) := by
    rw [show (91 : ℝ) = ((91 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
    rintro ⟨m, hm⟩
    have hm_le : m ≤ 9 := by nlinarith
    have hm_ge : 10 ≤ m := by nlinarith
    omega
  apply hirr
  refine ⟨|r|, ?_⟩
  have hsq : ((|r| : ℚ) : ℝ) ^ 2 = (91 : ℝ) := by
    rw [Rat.cast_abs, sq_abs, ← Rat.cast_pow, hr]
    norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

private lemma quadratic_four_eq_branches {u y : ℝ} (h : fullLogisticMap u = y) :
    4 * (u - 1 / 2) ^ 2 = 1 - y := by
  rw [fullLogisticMap_apply] at h
  linarith

/-- **Exact rational/irrational dichotomy** for the logistic worked example: among the $8$
candidates in $[0, 1]$ mapping to $0.88111296 = 1376739 / 1562500$ under $L_4^{[3]}$, a candidate
is rational if and only if it is $0.35 = 7/20$ or $0.65 = 13/20$; the remaining $6$ candidates are
irrational. -/
theorem not_irrational_iff_of_mem_preimage_logistic_example {x : ℝ}
    (hx : x ∈ {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500}) :
    ¬ Irrational x ↔ x = 7 / 20 ∨ x = 13 / 20 := by
  refine ⟨fun hrat ↦ ?_, fun hx_eq ↦ ?_⟩
  · obtain ⟨q, hqx⟩ := exists_rat_of_not_irrational hrat
    have hqx' : (q : ℝ) = x := hqx.symm
    have hfx : (fullLogisticMap^[3]) x = 1376739 / 1562500 := hx.2
    change fullLogisticMap ((fullLogisticMap^[2]) x) = 1376739 / 1562500 at hfx
    have h2 : (2500 * ((fullLogisticMap^[2]) x) - 1250) ^ 2 = 431 ^ 2 := by
      have hq2 := quadratic_four_eq_branches hfx
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hy2 | hy2
    · have h1 : fullLogisticMap (fullLogisticMap x) = 1681 / 2500 := by
        change (fullLogisticMap^[2]) x = 1681 / 2500
        linarith
      have hq1 : ((100 * (4 * q * (1 - q)) - 50) / 3) ^ 2 = 91 := by
        have hreal : (((100 * (4 * q * (1 - q)) - 50) / 3 : ℚ) : ℝ) ^ 2 = (91 : ℚ) := by
          have hu : fullLogisticMap x = 4 * (q : ℝ) * (1 - (q : ℝ)) := by
            rw [← hqx', fullLogisticMap_apply]
          have hqb := quadratic_four_eq_branches h1
          rw [hu] at hqb
          push_cast
          linarith
        exact_mod_cast hreal
      exact (not_rat_sq_eq_91 _ hq1).elim
    · have h1 : fullLogisticMap (fullLogisticMap x) = 819 / 2500 := by
        change (fullLogisticMap^[2]) x = 819 / 2500
        linarith
      have h1sq : (100 * fullLogisticMap x - 50) ^ 2 = 41 ^ 2 := by
        have hqb := quadratic_four_eq_branches h1
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1sq with hu | hu
      · have h0 : fullLogisticMap x = 91 / 100 := by linarith
        have h0sq : (20 * x - 10) ^ 2 = 3 ^ 2 := by
          have hqb := quadratic_four_eq_branches h0
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0sq with hx1 | hx1
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · have h0 : fullLogisticMap x = 9 / 100 := by linarith
        have hq0 : (20 * q - 10) ^ 2 = 91 := by
          have hreal : ((20 * q - 10 : ℚ) : ℝ) ^ 2 = (91 : ℚ) := by
            have hqb := quadratic_four_eq_branches h0
            rw [← hqx'] at hqb
            push_cast
            linarith
          exact_mod_cast hreal
        exact (not_rat_sq_eq_91 _ hq0).elim
  · rcases hx_eq with rfl | rfl
    · simpa using Rat.not_irrational (7 / 20)
    · simpa using Rat.not_irrational (13 / 20)

/-- Exactly $2$ of the $8$ preimage candidates in the logistic worked example are rational. -/
theorem ncard_rational_preimage_logistic_example :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500 ∧ ¬ Irrational x} =
      2 := by
  have hset :
      {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500 ∧ ¬ Irrational x} =
        {7 / 20, 13 / 20} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxI, hfx, hrat⟩
      exact (not_irrational_iff_of_mem_preimage_logistic_example ⟨hxI, hfx⟩).mp hrat
    · rintro (rfl | rfl)
      · refine ⟨⟨by norm_num, by norm_num⟩, iterate_three_fullLogisticMap_seven_twentieths, ?_⟩
        simpa using Rat.not_irrational (7 / 20)
      · have h13 : (fullLogisticMap^[3]) (13 / 20) = 1376739 / 1562500 := by
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one]
          have hsym : fullLogisticMap (13 / 20) = fullLogisticMap (7 / 20) := by
            rw [← fullLogisticMap_one_sub (7 / 20)]
            norm_num
          rw [hsym]
          exact iterate_three_fullLogisticMap_seven_twentieths
        refine ⟨⟨by norm_num, by norm_num⟩, h13, ?_⟩
        simpa using Rat.not_irrational (13 / 20)
  rw [hset]
  exact Set.ncard_pair (by norm_num)

/-- Exactly $6$ of the $8$ preimage candidates in the logistic worked example are irrational. -/
theorem ncard_irrational_preimage_logistic_example :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500 ∧ Irrational x} =
      6 := by
  let S : Set ℝ :=
    {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500}
  let R : Set ℝ :=
    {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500 ∧ ¬ Irrational x}
  let I : Set ℝ :=
    {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[3]) x = 1376739 / 1562500 ∧ Irrational x}
  have hS_fin : S.Finite := finite_preimage_logistic_example
  have hR_fin : R.Finite := hS_fin.subset fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have hI_fin : I.Finite := hS_fin.subset fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have hunion : R ∪ I = S := by
    ext x
    simp only [R, I, S, mem_union, mem_ofPred_eq]
    tauto
  have hdisj : Disjoint R I := by
    rw [Set.disjoint_left]
    intro x hxR hxI
    exact hxR.2.2 hxI.2.2
  have hadd : Set.ncard R + Set.ncard I = Set.ncard S := by
    rw [← Set.ncard_union_eq hdisj hR_fin hI_fin, hunion]
  have hS8 : Set.ncard S = 8 := ncard_preimage_logistic_example
  have hR2 : Set.ncard R = 2 := ncard_rational_preimage_logistic_example
  change Set.ncard I = 6
  omega

/-- $7$-th forward iterate of $x_0 = 0.68 = 17/25$ under `Dynamics.tentMap`:
$T^{[7]}(17/25) = 24/25 = 0.96$. -/
theorem iterate_seven_tentMap_seventeen_twentyfifths :
    (tentMap^[7]) (17 / 25) = 24 / 25 := by
  have h1 : tentMap (17 / 25) = 16 / 25 := by rw [tentMap_of_half_le (by norm_num)]; norm_num
  have h2 : tentMap (16 / 25) = 18 / 25 := by rw [tentMap_of_half_le (by norm_num)]; norm_num
  have h3 : tentMap (18 / 25) = 14 / 25 := by rw [tentMap_of_half_le (by norm_num)]; norm_num
  have h4 : tentMap (14 / 25) = 22 / 25 := by rw [tentMap_of_half_le (by norm_num)]; norm_num
  have h5 : tentMap (22 / 25) = 6 / 25 := by rw [tentMap_of_half_le (by norm_num)]; norm_num
  have h6 : tentMap (6 / 25) = 12 / 25 := by rw [tentMap_of_le_half (by norm_num)]; norm_num
  have h7 : tentMap (12 / 25) = 24 / 25 := by rw [tentMap_of_le_half (by norm_num)]; norm_num
  change tentMap (tentMap (tentMap (tentMap (tentMap (tentMap (tentMap (17 / 25))))))) = 24 / 25
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- The starting point $0.68 = 17/25$ belongs to the $7$-step tent preimage of $0.96 = 24/25$. -/
theorem mem_preimage_tent_example :
    (17 / 25 : ℝ) ∈ {x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25} :=
  ⟨⟨by norm_num, by norm_num⟩, iterate_seven_tentMap_seventeen_twentyfifths⟩

/-- Finiteness of the $128$-element candidate set in the Appendix A tent worked example. -/
theorem finite_preimage_tent_example :
    ({x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25}).Finite :=
  finite_preimage_iterate_tentMap 7 (by constructor <;> norm_num)

/-- The $7$-step preimage of $0.96 = 24/25$ under `Dynamics.tentMap` in $[0, 1]$ has exact
cardinality $128$. -/
theorem ncard_preimage_tent_example :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25} = 128 := by
  simpa using ncard_preimage_iterate_tentMap 7
    (show (24 / 25 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)

/-- Every one of the $128$ preimage candidates of $0.96 = 24/25$ under $T^{[7]}$ is a $6$-digit
terminating decimal rational $m / 10^6$ ($m \in \mathbb{N}$). -/
theorem exists_nat_div_ten_pow_six_of_mem_preimage_tent_example {x : ℝ}
    (hx : x ∈ {x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25}) :
    ∃ m : ℕ, x = (m : ℝ) / 10 ^ 6 := by
  have hx_range : x ∈ Set.range (tentPreimage 7 (24 / 25)) := by
    rwa [range_tentPreimage_eq 7 (by constructor <;> norm_num)]
  rcases hx_range with ⟨k, rfl⟩
  rw [tentPreimage_apply]
  by_cases hke : Even k.val
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim]
    obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hke
    refine ⟨625 * (25 * j + 12), ?_⟩
    have hkj : (k.val : ℝ) = 2 * (j : ℝ) := by exact_mod_cast hj
    rw [hkj]
    push_cast
    norm_num
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hke h).elim]
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
    refine ⟨625 * (25 * j + 13), ?_⟩
    have hkj : (k.val : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj
    rw [hkj]
    push_cast
    norm_num
    ring

/-- Every candidate in the $128$-element tent-map preimage set is rational (contrasting with the
$6$ irrational candidates in the logistic example). -/
theorem not_irrational_of_mem_preimage_tent_example {x : ℝ}
    (hx : x ∈ {x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25}) :
    ¬ Irrational x := by
  obtain ⟨m, hm⟩ := exists_nat_div_ten_pow_six_of_mem_preimage_tent_example hx
  have hq : ((m : ℝ) / 10 ^ 6) = (((m : ℚ) / 10 ^ 6 : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hm, hq]
  exact Rat.not_irrational _

/-- Exact characterization of the $8$ two-decimal-place candidates (`0.07, 0.18, 0.32, 0.43,
0.57, 0.68, 0.82, 0.93`) among all $128$ preimages in the Appendix A tent worked example. -/
theorem two_decimal_preimage_tent_example_eq :
    {x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25 ∧ ∃ m : ℕ, x = (m : ℝ) / 100} =
      {7 / 100, 18 / 100, 32 / 100, 43 / 100, 57 / 100, 68 / 100, 82 / 100, 93 / 100} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxI, hfx, m, rfl⟩
    have hx_range : ((m : ℝ) / 100) ∈ Set.range (tentPreimage 7 (24 / 25)) := by
      rw [range_tentPreimage_eq 7 (by constructor <;> norm_num)]
      exact ⟨hxI, hfx⟩
    rcases hx_range with ⟨k, hk⟩
    rw [tentPreimage_apply] at hk
    by_cases hke : Even k.val
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim] at hk
      obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hke
      have hj_lt : j < 64 := by have := k.isLt; omega
      have hkj : (k.val : ℝ) = 2 * (j : ℝ) := by exact_mod_cast hj
      rw [hkj] at hk
      have hnat : 25 * j + 12 = 16 * m := by
        have hreal : ((25 * j + 12 : ℕ) : ℝ) = ((16 * m : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hreal
      have hj_cases : j = 4 ∨ j = 20 ∨ j = 36 ∨ j = 52 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl <;>
        [exact Or.inl (by linarith);
         exact Or.inr (Or.inr (Or.inl (by linarith)));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hke h).elim] at hk
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
      have hj_lt : j < 64 := by have := k.isLt; omega
      have hkj : (k.val : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj
      rw [hkj] at hk
      have hnat : 25 * j + 13 = 16 * m := by
        have hreal : ((25 * j + 13 : ℕ) : ℝ) = ((16 * m : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hreal
      have hj_cases : j = 11 ∨ j = 27 ∨ j = 43 ∨ j = 59 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl <;>
        [exact Or.inr (Or.inl (by linarith));
         exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))))]
  · have hmem : ∀ (j : Fin 128) (m : ℕ),
        tentPreimage 7 (24 / 25) j = (m : ℝ) / 100 →
        (m : ℝ) / 100 ∈ Icc (0 : ℝ) 1 ∧ (tentMap^[7]) ((m : ℝ) / 100) = 24 / 25 ∧
          ∃ k : ℕ, (m : ℝ) / 100 = (k : ℝ) / 100 := fun j m hj ↦
      ⟨hj ▸ tentPreimage_mem_Icc 7 (by constructor <;> norm_num) j,
        hj ▸ iterate_tentMap_tentPreimage 7 (by constructor <;> norm_num) j, m, rfl⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hmem ⟨8, by norm_num⟩ 7 (by
        simp only [tentPreimage_apply, (by decide : Even 8), ↓reduceIte]; norm_num)
    · exact hmem ⟨23, by norm_num⟩ 18 (by
        simp only [tentPreimage_apply, (by decide : ¬ Even 23), ↓reduceIte]; norm_num)
    · exact hmem ⟨40, by norm_num⟩ 32 (by
        simp only [tentPreimage_apply, (by decide : Even 40), ↓reduceIte]; norm_num)
    · exact hmem ⟨55, by norm_num⟩ 43 (by
        simp only [tentPreimage_apply, (by decide : ¬ Even 55), ↓reduceIte]; norm_num)
    · exact hmem ⟨72, by norm_num⟩ 57 (by
        simp only [tentPreimage_apply, (by decide : Even 72), ↓reduceIte]; norm_num)
    · exact hmem ⟨87, by norm_num⟩ 68 (by
        simp only [tentPreimage_apply, (by decide : ¬ Even 87), ↓reduceIte]; norm_num)
    · exact hmem ⟨104, by norm_num⟩ 82 (by
        simp only [tentPreimage_apply, (by decide : Even 104), ↓reduceIte]; norm_num)
    · exact hmem ⟨119, by norm_num⟩ 93 (by
        simp only [tentPreimage_apply, (by decide : ¬ Even 119), ↓reduceIte]; norm_num)

/-- There are precisely $8$ two-decimal-place candidates among the $128$ preimages in the
Appendix A tent worked example. -/
theorem ncard_two_decimal_preimage_tent_example :
    Set.ncard
      {x ∈ Icc (0 : ℝ) 1 | (tentMap^[7]) x = 24 / 25 ∧ ∃ m : ℕ, x = (m : ℝ) / 100} = 8 := by
  rw [two_decimal_preimage_tent_example_eq]
  repeat rw [Set.ncard_insert_of_notMem (by norm_num)]
  rw [Set.ncard_singleton]

end WorkedExamples

end Papers.arxiv_2507_04780
