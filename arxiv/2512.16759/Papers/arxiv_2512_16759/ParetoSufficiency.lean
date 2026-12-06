module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16759.Defs
public import Mathlib.Probability.Distributions.Pareto

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Pareto Sample Model and Sufficiency of Order-Statistic Pair

This module formalizes the two-parameter Pareto i.i.d. model and sufficiency reduction in
Appendix B.3 (`sec:pareto-grow`, `main.tex:370-375`) of `arXiv:2512.16759v2`:

- **Model and statistics**: parameter space `ParetoParam = (0, ∞) × (0, ∞)`, i.i.d. product
  measure `paretoSampleMeasure n m α`, sample minimum `sampleMin`, and log-spacing sum
  `paretoLogSpacing`.
- **Joint density factorization (`main.tex:373`)**: `prod_paretoPDFReal_eq` establishes the exact
  factorization `∏ᵢ p_{m,α}(xᵢ) = αⁿ m^{nα} x_{(1)}^{-n(α+1)} exp(-(α+1) ∑ᵢ log(xᵢ / x_{(1)}))`
  on `{x | ∀ i, m ≤ x i}`, and `pareto_density_unscaled_formula_ne` exhibits a concrete
  counterexample to the unscaled formula in `main.tex:373` that omitted `x_{(1)}^{-n(α+1)}`.
- **Sufficiency (`main.tex:375`)**: `isSufficientStatistic_pareto` proves that
  `x ↦ (sampleMin x, paretoLogSpacing x)` is a sufficient statistic for the full two-parameter
  Pareto family `{Pareto(m, α)⊗ⁿ : m > 0, α > 0}` when `n ≥ 2` (in fact for any `n ≥ 1`).

## Main declarations

- `Papers.arxiv_2512_16759.ParetoParam`,
  `Papers.arxiv_2512_16759.paretoSampleMeasure`,
  `Papers.arxiv_2512_16759.sampleMin`,
  `Papers.arxiv_2512_16759.paretoLogSpacing`.
- `Papers.arxiv_2512_16759.prod_paretoPDFReal_eq`,
  `Papers.arxiv_2512_16759.pareto_density_unscaled_formula_ne`.
- `Papers.arxiv_2512_16759.isSufficientStatistic_pareto`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):

- Appendix B.3 (`main.tex:370-375`): i.i.d. `Pareto(m, α)` joint density factorization and
  sufficiency of `(X_{(1)}, ∑ᵢ log(Xᵢ / X_{(1)}))` for `(m, α)`.

## Formalization Notes

In `main.tex:373`, the joint density factorization omits the factor `x_{(1)}^{-n(α + 1)}` on the
right-hand side; `pareto_density_unscaled_formula_ne` witnesses this discrepancy at `n = 2`,
`m = 1`, `α = 1`, `x = (2, 2)`, and `prod_paretoPDFReal_eq` proves the sharp corrected
factorization preserving Neyman factorization. See `README.md#formalization-notes`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Pareto product model and sufficient statistic -/

section ParetoModel

/-- Parameter space `(m, α) ∈ (0, ∞) × (0, ∞)` for the two-parameter Pareto family
`Pareto(m, α)` (`main.tex:371`). -/
@[nolint defsWithUnderscore]
abbrev ParetoParam : Type := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}

/-- Joint law of `n` i.i.d. `Pareto(m, α)` random variables on `Fin n → ℝ` (`main.tex:371`). -/
@[nolint defsWithUnderscore]
noncomputable def paretoSampleMeasure (n : ℕ) (m α : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ paretoMeasure m α

lemma paretoSampleMeasure_def (n : ℕ) (m α : ℝ) :
    paretoSampleMeasure n m α = Measure.pi fun _ : Fin n ↦ paretoMeasure m α := by
  unfold paretoSampleMeasure; rfl

lemma isProbabilityMeasure_paretoSampleMeasure {n : ℕ} {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsProbabilityMeasure (paretoSampleMeasure n m α) := by
  have : IsProbabilityMeasure (paretoMeasure m α) := isProbabilityMeasure_paretoMeasure hm hα
  rw [paretoSampleMeasure_def]
  infer_instance

/-- Sample minimum `X_{(1)} = min(X₁, ..., Xₙ)` on `Fin n → ℝ`, defaulting to `0` when `n = 0`
(`main.tex:375`). -/
@[nolint defsWithUnderscore]
noncomputable def sampleMin {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : 0 < n then (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ x else 0

lemma sampleMin_eq_inf' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleMin x = (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  unfold sampleMin
  exact dite_eq_left hn

@[fun_prop]
lemma measurable_sampleMin {n : ℕ} : Measurable (sampleMin (n := n)) := by
  unfold sampleMin
  split_ifs with h
  · have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact Measurable.iInf fun i ↦ measurable_pi_apply i
  · exact measurable_const

lemma sampleMin_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : sampleMin x ≤ x i := by
  have hn : 0 < n := i.pos
  rw [sampleMin_eq_inf' hn]
  exact Finset.inf'_le x (Finset.mem_univ i)

lemma le_sampleMin_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {m : ℝ} :
    m ≤ sampleMin x ↔ ∀ i : Fin n, m ≤ x i := by
  rw [sampleMin_eq_inf' hn]
  exact ⟨fun h i ↦ h.trans (Finset.inf'_le x (Finset.mem_univ i)),
    fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

lemma lt_sampleMin_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {m : ℝ} :
    m < sampleMin x ↔ ∀ i : Fin n, m < x i := by
  rw [sampleMin_eq_inf' hn]
  refine ⟨fun h i ↦ h.trans_le (Finset.inf'_le x (Finset.mem_univ i)), fun h ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' _ x
  exact hi ▸ h i

/-- Log-spacing sum `∑ᵢ log(Xᵢ / X_{(1)})` on `Fin n → ℝ` (`main.tex:373`). -/
@[nolint defsWithUnderscore]
noncomputable def paretoLogSpacing {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (x i / sampleMin x)

lemma paretoLogSpacing_def {n : ℕ} (x : Fin n → ℝ) :
    paretoLogSpacing x = ∑ i : Fin n, Real.log (x i / sampleMin x) := by
  unfold paretoLogSpacing; rfl

@[fun_prop]
lemma measurable_paretoLogSpacing {n : ℕ} : Measurable (paretoLogSpacing (n := n)) := by
  unfold paretoLogSpacing
  fun_prop

lemma paretoLogSpacing_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 < x i) :
    0 ≤ paretoLogSpacing x := by
  by_cases hn : 0 < n
  · have hmin_pos : 0 < sampleMin x := (lt_sampleMin_iff hn).mpr hx
    rw [paretoLogSpacing_def]
    refine Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_
    exact (one_le_div hmin_pos).mpr (sampleMin_le x i)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp [paretoLogSpacing_def]

/-- Joint density factorization for `n` i.i.d. `Pareto(m, α)` observations on `{x | ∀ i, m ≤ x i}`
(`main.tex:373`). -/
theorem prod_paretoPDFReal_eq {n : ℕ} (hn : 0 < n) {m α : ℝ} (hm : 0 < m)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, m ≤ x i) :
    ∏ i : Fin n, paretoPDFReal m α (x i) =
      α ^ n * m ^ ((n : ℝ) * α) * (sampleMin x) ^ (-((n : ℝ) * (α + 1))) *
        Real.exp (-(α + 1) * paretoLogSpacing x) := by
  have hmin_ge : m ≤ sampleMin x := (le_sampleMin_iff hn).mpr hx
  have hmin_pos : 0 < sampleMin x := lt_of_lt_of_le hm hmin_ge
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ lt_of_lt_of_le hm (hx i)
  have hterm : ∀ i : Fin n, paretoPDFReal m α (x i) =
      α * m ^ α * (sampleMin x) ^ (-(α + 1)) *
        Real.exp (-(α + 1) * Real.log (x i / sampleMin x)) := by
    intro i
    rw [paretoPDFReal, ite_eq_left (hx i), Real.log_div (hx_pos i).ne' hmin_pos.ne',
      show -(α + 1) * (Real.log (x i) - Real.log (sampleMin x)) =
        Real.log (x i) * -(α + 1) + Real.log (sampleMin x) * (α + 1) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos (hx_pos i), ← Real.rpow_def_of_pos hmin_pos]
    have hpow : (sampleMin x) ^ (-(α + 1)) * (sampleMin x) ^ (α + 1) = 1 := by
      rw [← Real.rpow_add hmin_pos, neg_add_cancel, Real.rpow_zero]
    calc
      α * m ^ α * (x i) ^ (-(α + 1))
        = α * m ^ α * ((sampleMin x) ^ (-(α + 1)) * (sampleMin x) ^ (α + 1)) *
            (x i) ^ (-(α + 1)) := by rw [hpow, mul_one]
      _ = α * m ^ α * (sampleMin x) ^ (-(α + 1)) *
            ((x i) ^ (-(α + 1)) * (sampleMin x) ^ (α + 1)) := by ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, ← paretoLogSpacing_def]
  have hm_pow : (m ^ α) ^ n = m ^ ((n : ℝ) * α) := by
    rw [← Real.rpow_natCast (m ^ α) n, ← Real.rpow_mul hm.le, mul_comm]
  have hmin_pow : ((sampleMin x) ^ (-(α + 1))) ^ n =
      (sampleMin x) ^ (-((n : ℝ) * (α + 1))) := by
    rw [← Real.rpow_natCast ((sampleMin x) ^ (-(α + 1))) n, ← Real.rpow_mul hmin_pos.le]
    congr 1; ring
  rw [hm_pow, hmin_pow]

/-- Counterexample showing that the unscaled formula in `main.tex:373` (which omits the factor
`x_{(1)}^{-n(α + 1)}`) fails even for `n = 2`, `m = 1`, `α = 1`, `x = (2, 2)`. -/
theorem pareto_density_unscaled_formula_ne :
    let n : ℕ := 2
    let m : ℝ := 1
    let α : ℝ := 1
    let x : Fin 2 → ℝ := fun _ ↦ 2
    (∀ i, m ≤ x i) ∧
      ∏ i : Fin n, paretoPDFReal m α (x i) ≠
        α ^ n * m ^ ((n : ℝ) * α) * Real.exp (-(α + 1) * paretoLogSpacing x) := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  have hmin : sampleMin (fun _ : Fin 2 ↦ (2 : ℝ)) = 2 := by
    rw [sampleMin_eq_inf' (by omega)]
    exact Finset.inf'_const _ (2 : ℝ)
  have hsp : paretoLogSpacing (fun _ : Fin 2 ↦ (2 : ℝ)) = 0 := by
    simp [paretoLogSpacing_def, hmin]
  rw [hsp, Fin.prod_univ_two, paretoPDFReal, ite_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

private noncomputable def paretoStatDensity (n : ℕ) (m α : ℝ) (s : ℝ × ℝ) : ℝ :=
  if m ≤ s.1 then
    α ^ n * m ^ ((n : ℝ) * α) * s.1 ^ (-((n : ℝ) * (α + 1))) * Real.exp (-(α + 1) * s.2)
  else 0

private lemma measurable_paretoStatDensity (n : ℕ) (m α : ℝ) :
    Measurable (paretoStatDensity n m α) := by
  unfold paretoStatDensity
  exact Measurable.ite (measurableSet_Ici.preimage measurable_fst) (by fun_prop) measurable_const

private lemma prod_paretoPDF_eq_ofReal_statDensity {n : ℕ} (hn : 0 < n) {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (x : Fin n → ℝ) :
    ∏ i : Fin n, paretoPDF m α (x i) =
      ENNReal.ofReal (paretoStatDensity n m α (sampleMin x, paretoLogSpacing x)) := by
  have hprod : ∏ i : Fin n, paretoPDF m α (x i) =
      ENNReal.ofReal (∏ i : Fin n, paretoPDFReal m α (x i)) := by
    simp only [paretoPDF]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ paretoPDFReal_nonneg hm.le hα.le (x i)).symm
  rw [hprod]
  congr 1
  unfold paretoStatDensity
  by_cases hmin : m ≤ sampleMin x
  · rw [ite_eq_left hmin]
    exact prod_paretoPDFReal_eq hn hm ((le_sampleMin_iff hn).mp hmin)
  · rw [ite_eq_right hmin]
    have hnot : ¬ ∀ i : Fin n, m ≤ x i := fun h ↦ hmin ((le_sampleMin_iff hn).mpr h)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [paretoPDFReal, ite_eq_right (not_le.mpr hi)]

private lemma paretoSampleMeasure_eq_withDensity {n : ℕ} (hn : 0 < n) {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) :
    paretoSampleMeasure n m α = (volume : Measure (Fin n → ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (paretoStatDensity n m α (sampleMin x, paretoLogSpacing x)) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (paretoMeasure m α) :=
    fun _ ↦ isProbabilityMeasure_paretoMeasure hm hα
  rw [paretoSampleMeasure_def]
  simp_rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ ↦ (measurable_paretoPDFReal m α).ennreal_ofReal)]
  congr 1
  ext x
  exact prod_paretoPDF_eq_ofReal_statDensity hn hm hα x

private noncomputable def paretoRefStatPDF (n : ℕ) (s : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) *
    ENNReal.ofReal (paretoStatDensity n (1 / ((k : ℝ) + 1)) 1 s)

private lemma measurable_paretoRefStatPDF (n : ℕ) : Measurable (paretoRefStatPDF n) := by
  unfold paretoRefStatPDF
  exact Measurable.tsum fun k ↦
    ((measurable_paretoStatDensity n _ 1).ennreal_ofReal).const_mul _

private lemma paretoRefStatPDF_pos_of_pos {n : ℕ} {s : ℝ × ℝ} (hs1 : 0 < s.1) :
    0 < paretoRefStatPDF n s := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hs1
  have hle : 1 / ((k : ℝ) + 1) ≤ s.1 := hk.le
  have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hdens : 0 < paretoStatDensity n (1 / ((k : ℝ) + 1)) 1 s := by
    unfold paretoStatDensity
    rw [ite_eq_left hle]
    positivity
  have hterm : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) *
      ENNReal.ofReal (paretoStatDensity n (1 / ((k : ℝ) + 1)) 1 s) :=
    ENNReal.mul_pos (pow_ne_zero _ (by norm_num)) (ENNReal.ofReal_pos.mpr hdens).ne'
  exact lt_of_lt_of_le hterm (le_tsum (fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (j + 1)) *
    ENNReal.ofReal (paretoStatDensity n (1 / ((j : ℝ) + 1)) 1 s)) k)

private lemma tsum_inv_two_pow_succ : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  simp_rw [pow_succ']
  have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.add_sub_cancel_left (by norm_num)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hhalf, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma paretoRefStatPDF_ne_top (n : ℕ) (s : ℝ × ℝ) : paretoRefStatPDF n s ≠ ⊤ := by
  unfold paretoRefStatPDF
  by_cases hs1 : 0 < s.1
  · set C : ℝ := s.1 ^ (-((n : ℝ) * 2)) * Real.exp (-2 * s.2)
    have hle : ∀ k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) *
        ENNReal.ofReal (paretoStatDensity n (1 / ((k : ℝ) + 1)) 1 s) ≤
        ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) * ENNReal.ofReal C := by
      intro k
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      unfold paretoStatDensity
      split_ifs with hm
      · have h1 : (1 : ℝ) ^ n = 1 := one_pow n
        have h2 : (1 / ((k : ℝ) + 1)) ^ ((n : ℝ) * 1) ≤ 1 :=
          Real.rpow_le_one (by positivity) (div_le_self zero_le_one (by linarith)) (by positivity)
        have h3 : -((n : ℝ) * (1 + 1)) = -((n : ℝ) * 2) := by ring
        have h4 : -(1 + 1) * s.2 = -2 * s.2 := by ring
        rw [h1, one_mul, h3, h4]
        calc
          (1 / ((k : ℝ) + 1)) ^ ((n : ℝ) * 1) * s.1 ^ (-((n : ℝ) * 2)) * Real.exp (-2 * s.2)
            ≤ 1 * s.1 ^ (-((n : ℝ) * 2)) * Real.exp (-2 * s.2) := by gcongr
          _ = C := by ring
      · positivity
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_right, tsum_inv_two_pow_succ]
    exact ENNReal.mul_ne_top ENNReal.one_ne_top ENNReal.ofReal_ne_top
  · have hzero : ∀ k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) *
        ENNReal.ofReal (paretoStatDensity n (1 / ((k : ℝ) + 1)) 1 s) = 0 := by
      intro k
      have hnot : ¬ (1 / ((k : ℝ) + 1) ≤ s.1) := by
        have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      unfold paretoStatDensity
      rw [ite_eq_right hnot]
      simp
    simp_rw [hzero]
    simp

private noncomputable def paretoRefMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).withDensity
    fun x ↦ paretoRefStatPDF n (sampleMin x, paretoLogSpacing x)

private lemma paretoRefMeasure_eq_sum {n : ℕ} (hn : 0 < n) :
    paretoRefMeasure n = Measure.sum fun k : ℕ ↦
      ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • paretoSampleMeasure n (1 / ((k : ℝ) + 1)) 1 := by
  ext A hA
  rw [paretoRefMeasure, withDensity_apply _ hA, Measure.sum_apply _ hA]
  dsimp only [paretoRefStatPDF]
  have hmeas_k : ∀ k : ℕ, Measurable fun a : Fin n → ℝ ↦
      ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) *
        ENNReal.ofReal (paretoStatDensity n (1 / ((k : ℝ) + 1)) 1
          (sampleMin a, paretoLogSpacing a)) := fun k ↦
    ((measurable_paretoStatDensity n _ 1).comp
      (measurable_sampleMin.prodMk measurable_paretoLogSpacing)).ennreal_ofReal.const_mul _
  rw [lintegral_tsum fun k ↦ (hmeas_k k).aemeasurable]
  congr 1
  ext k
  have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hk_meas : Measurable fun x : Fin n → ℝ ↦
      ENNReal.ofReal (paretoStatDensity n (1 / ((k : ℝ) + 1)) 1
        (sampleMin x, paretoLogSpacing x)) :=
    ((measurable_paretoStatDensity n _ 1).comp
      (measurable_sampleMin.prodMk measurable_paretoLogSpacing)).ennreal_ofReal
  rw [smul_apply, smul_eq_mul,
    paretoSampleMeasure_eq_withDensity hn hkpos zero_lt_one,
    withDensity_apply _ hA, lintegral_const_mul _ hk_meas]

private lemma isProbabilityMeasure_paretoRefMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (paretoRefMeasure n) where
  measure_univ := by
    rw [paretoRefMeasure_eq_sum hn, Measure.sum_apply _ MeasurableSet.univ]
    have hprob : ∀ k : ℕ, paretoSampleMeasure n (1 / ((k : ℝ) + 1)) 1 univ = 1 := fun k ↦ by
      have : IsProbabilityMeasure (paretoSampleMeasure n (1 / ((k : ℝ) + 1)) 1) :=
        isProbabilityMeasure_paretoSampleMeasure (by positivity) zero_lt_one
      exact measure_univ
    simp_rw [smul_apply, smul_eq_mul, hprob, mul_one]
    exact tsum_inv_two_pow_succ

private noncomputable def paretoRelStatPDF (n : ℕ) (m α : ℝ) (s : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (paretoStatDensity n m α s) / paretoRefStatPDF n s

private lemma paretoSampleMeasure_eq_withDensity_ref {n : ℕ} (hn : 0 < n) {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) :
    paretoSampleMeasure n m α = (paretoRefMeasure n).withDensity
      fun x ↦ paretoRelStatPDF n m α (sampleMin x, paretoLogSpacing x) := by
  have href_meas : Measurable fun x : Fin n → ℝ ↦
      paretoRefStatPDF n (sampleMin x, paretoLogSpacing x) :=
    (measurable_paretoRefStatPDF n).comp
      (measurable_sampleMin.prodMk measurable_paretoLogSpacing)
  have hrel_meas : Measurable fun x : Fin n → ℝ ↦
      paretoRelStatPDF n m α (sampleMin x, paretoLogSpacing x) :=
    ((measurable_paretoStatDensity n m α).ennreal_ofReal.div
      (measurable_paretoRefStatPDF n)).comp
      (measurable_sampleMin.prodMk measurable_paretoLogSpacing)
  rw [paretoSampleMeasure_eq_withDensity hn hm hα, paretoRefMeasure,
    ← withDensity_mul (μ := (volume : Measure (Fin n → ℝ))) href_meas hrel_meas]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  set s := (sampleMin x, paretoLogSpacing x)
  unfold paretoRelStatPDF
  by_cases hs : m ≤ s.1
  · have hpos : paretoRefStatPDF n s ≠ 0 := (paretoRefStatPDF_pos_of_pos (lt_of_lt_of_le hm hs)).ne'
    exact (ENNReal.mul_div_cancel hpos (paretoRefStatPDF_ne_top n s)).symm
  · have hzero : paretoStatDensity n m α s = 0 := by
      unfold paretoStatDensity
      exact ite_eq_right hs
    simp [hzero]

private lemma nonnegCondExp_withDensity_comap {Ω 𝒮 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒮] {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {S : Ω → 𝒮}
    (hS : Measurable S) {ρ : 𝒮 → ℝ≥0∞} (hρ : Measurable ρ)
    (hprob : IsProbabilityMeasure (P₀.withDensity (fun ω ↦ ρ (S ω))))
    (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    ∀ᵐ ω ∂(P₀.withDensity (fun ω ↦ ρ (S ω))),
      nonnegCondExp (MeasurableSpace.comap S ‹MeasurableSpace 𝒮›) P₀ X ω =
        nonnegCondExp (MeasurableSpace.comap S ‹MeasurableSpace 𝒮›)
          (P₀.withDensity (fun ω ↦ ρ (S ω))) X ω := by
  have hm : MeasurableSpace.comap S ‹MeasurableSpace 𝒮› ≤ mΩ := hS.comap_le
  set P₁ := P₀.withDensity (fun ω ↦ ρ (S ω))
  have hρ_comp_meas : Measurable[mΩ] (fun ω ↦ ρ (S ω)) := hρ.comp hS
  have hstep : ∀ k : ℕ,
      P₀[fun ω ↦ (min (X ω) (k : ℝ≥0∞)).toReal |
          MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] =ᵐ[P₁]
        P₁[fun ω ↦ (min (X ω) (k : ℝ≥0∞)).toReal |
          MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] := by
    intro k
    set fk : Ω → ℝ := fun ω ↦ (min (X ω) (k : ℝ≥0∞)).toReal
    have hfk_meas : Measurable[mΩ] fk := (hX.min measurable_const).ennreal_toReal
    have hfk_bdd : ∀ ω, ‖fk ω‖ ≤ (k : ℝ) := fun ω ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (min_le_right _ _)
    have hfk_int₀ : Integrable fk P₀ := Integrable.of_bound hfk_meas.aestronglyMeasurable k
      (ae_of_all _ hfk_bdd)
    have hfk_int₁ : Integrable fk P₁ := Integrable.of_bound hfk_meas.aestronglyMeasurable k
      (ae_of_all _ hfk_bdd)
    have hce₀_bdd : ∀ᵐ ω ∂P₀,
        ‖(P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›]) ω‖ ≤ (k : ℝ) := by
      have hnn : 0 ≤ᵐ[P₀] P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      have hle : P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] ≤ᵐ[P₀]
          P₀[fun _ ↦ (k : ℝ) | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] :=
        condExp_mono hfk_int₀ (integrable_const _) (ae_of_all _ fun ω ↦
          ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (min_le_right _ _))
      rw [condExp_const hm] at hle
      filter_upwards [hnn, hle] with ω h1 h2
      rw [Real.norm_of_nonneg h1]
      exact h2
    have hce₀_int₁ : Integrable (P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›]) P₁ := by
      refine Integrable.of_bound
        ((stronglyMeasurable_condExp (μ := P₀)
          (m := MeasurableSpace.comap S ‹MeasurableSpace 𝒮›) (f := fk)).mono
          hm).aestronglyMeasurable k ?_
      exact (withDensity_absolutelyContinuous P₀ _).ae_le hce₀_bdd
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hfk_int₁
      (fun s _ _ ↦ hce₀_int₁.integrableOn) (fun s hs _ ↦ ?_)
      (stronglyMeasurable_condExp (μ := P₀)
        (m := MeasurableSpace.comap S ‹MeasurableSpace 𝒮›) (f := fk)).aestronglyMeasurable
    rcases hs with ⟨B, hB, rfl⟩
    have hB_meas : MeasurableSet[mΩ] (S ⁻¹' B) := hS hB
    have hρ_fin : ∫⁻ ω, ρ (S ω) ∂P₀ < ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
      exact measure_lt_top P₁ univ
    have hρ_top : ∀ᵐ ω ∂P₀, ρ (S ω) < ∞ := ae_lt_top hρ_comp_meas hρ_fin.ne
    set r : Ω → ℝ := fun ω ↦ (ρ (S ω)).toReal
    have hr_meas_m : StronglyMeasurable[MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] r :=
      ((hρ.ennreal_toReal).comp measurable_id').stronglyMeasurable.comp_measurable
        (comap_measurable S)
    have hr_int₀ : Integrable r P₀ :=
      integrable_toReal_of_lintegral_ne_top hρ_comp_meas.aemeasurable hρ_fin.ne
    have hmul_int_fk : Integrable (r * fk) P₀ := by
      refine Integrable.mono' (hr_int₀.mul_const (k : ℝ))
        ((hr_meas_m.mono hm).aestronglyMeasurable.mul hfk_meas.aestronglyMeasurable) ?_
      filter_upwards with ω
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hfk_bdd ω) ENNReal.toReal_nonneg
    have hmul_int_ce :
        Integrable (r * P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›]) P₀ := by
      refine Integrable.mono' (hr_int₀.mul_const (k : ℝ))
        ((hr_meas_m.mono hm).aestronglyMeasurable.mul
          ((stronglyMeasurable_condExp (μ := P₀)
            (m := MeasurableSpace.comap S ‹MeasurableSpace 𝒮›) (f := fk)).mono
            hm).aestronglyMeasurable) ?_
      filter_upwards [hce₀_bdd] with ω hω
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left hω ENNReal.toReal_nonneg
    have h1 : ∫ ω in S ⁻¹' B, P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›] ω ∂P₁ =
        ∫ ω in S ⁻¹' B, (r * P₀[fk | MeasurableSpace.comap S ‹MeasurableSpace 𝒮›]) ω ∂P₀ := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_comp_meas
        (ae_restrict_of_ae hρ_top) _ hB_meas]
      rfl
    have h2 : ∫ ω in S ⁻¹' B, fk ω ∂P₁ = ∫ ω in S ⁻¹' B, (r * fk) ω ∂P₀ := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_comp_meas
        (ae_restrict_of_ae hρ_top) _ hB_meas]
      rfl
    rw [h1, h2, ← setIntegral_condExp hm hmul_int_ce ⟨B, hB, rfl⟩,
      ← setIntegral_condExp hm hmul_int_fk ⟨B, hB, rfl⟩]
    refine setIntegral_congr_ae hB_meas ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hr_meas_m hmul_int_fk hfk_int₀]
      with ω hω _
    rw [hω, Pi.mul_apply,
      condExp_of_stronglyMeasurable hm (hr_meas_m.mul stronglyMeasurable_condExp) hmul_int_ce]
    rfl
  have hall : ∀ᵐ ω ∂P₁, ∀ k : ℕ,
      (P₀[fun ω ↦ (min (X ω) (k : ℝ≥0∞)).toReal |
          MeasurableSpace.comap S ‹MeasurableSpace 𝒮›]) ω =
        (P₁[fun ω ↦ (min (X ω) (k : ℝ≥0∞)).toReal |
          MeasurableSpace.comap S ‹MeasurableSpace 𝒮›]) ω :=
    ae_all_iff.mpr hstep
  filter_upwards [hall] with ω hω
  simp_rw [nonnegCondExp_def, nonnegCondExpStep_def, nonnegCondExpTrunc_def]
  refine iSup_congr fun n ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  exact congrArg ENNReal.ofReal (hω k)

/-- Sufficiency of `(X_{(1)}, ∑ᵢ log(Xᵢ / X_{(1)}))` for the two-parameter Pareto family
`{Pareto(m, α)⊗ⁿ : m > 0, α > 0}` (`main.tex:375`). -/
theorem isSufficientStatistic_pareto {n : ℕ} (hn : 0 < n) :
    IsSufficientStatistic (fun p : ParetoParam ↦ paretoSampleMeasure n p.1.1 p.1.2)
      Set.univ (fun x : Fin n → ℝ ↦ (sampleMin x, paretoLogSpacing x)) := by
  have : IsProbabilityMeasure (paretoRefMeasure n) := isProbabilityMeasure_paretoRefMeasure hn
  set S : (Fin n → ℝ) → ℝ × ℝ := fun x ↦ (sampleMin x, paretoLogSpacing x)
  have hS : Measurable S := measurable_sampleMin.prodMk measurable_paretoLogSpacing
  rw [isSufficientStatistic_def, isSufficientSigmaField_def]
  refine ⟨hS, hS.comap_le, fun X hX ↦ ?_⟩
  refine ⟨nonnegCondExp (MeasurableSpace.comap S inferInstance) (paretoRefMeasure n) X, ?_, ?_⟩
  · rw [funext (nonnegCondExp_def _ _ X)]
    refine Measurable.iSup fun k ↦ ?_
    rw [funext (nonnegCondExpStep_def _ _ X k)]
    refine Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦ ?_
    rw [funext (nonnegCondExpTrunc_def _ _ X j)]
    exact (stronglyMeasurable_condExp (μ := paretoRefMeasure n)
      (m := MeasurableSpace.comap S inferInstance)
      (f := fun ω ↦ (min (X ω) (j : ℝ≥0∞)).toReal)).measurable.ennreal_ofReal
  · intro p _
    have hprob : IsProbabilityMeasure (paretoSampleMeasure n p.1.1 p.1.2) :=
      isProbabilityMeasure_paretoSampleMeasure p.2.1 p.2.2
    have hdens := paretoSampleMeasure_eq_withDensity_ref hn p.2.1 p.2.2
    have hprob' : IsProbabilityMeasure
        ((paretoRefMeasure n).withDensity fun x ↦ paretoRelStatPDF n p.1.1 p.1.2 (S x)) := by
      rw [← hdens]; exact hprob
    have hae := nonnegCondExp_withDensity_comap hS
      (ρ := paretoRelStatPDF n p.1.1 p.1.2)
      ((measurable_paretoStatDensity n p.1.1 p.1.2).ennreal_ofReal.div
        (measurable_paretoRefStatPDF n)) hprob' X hX
    rw [← hdens] at hae
    exact ae_iff.mp hae

end ParetoModel

end Papers.arxiv_2512_16759
