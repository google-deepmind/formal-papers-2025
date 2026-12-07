module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2502_06711.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Optimality of Moment and Dimension-Ratio Hypotheses for a Single Random Matrix

This module establishes the necessity of the two hypotheses in the single-matrix law of large
numbers in probability (`tendsto_one_matrix_linfty_opNorm_inProb` in
`Papers/arxiv-2502.06711/ProductMoments.lean`) for the $\ell^\infty \to \ell^\infty$ operator
norm of an $m_k \times n_k$ random matrix $A$ with i.i.d. entries:

1. **Necessity of the moment hypothesis**: for every $\varepsilon \in (0, 1]$, we construct a
   probability space $(\Omega, P)$ and an i.i.d. array $A = (A_{ij})$ with symmetric Pareto
   entries of tail index $\beta = 2 - \frac{3}{2}\varepsilon > 0$ (having finite moment of
   order $2 - 2\varepsilon$, and integrable with mean zero when $\varepsilon < \frac{2}{3}$) such
   that for every pair of sequences $m_k, n_k \to \infty$ satisfying $n_k = O(m_k)$, some entry
   of the $m_k \times n_k$ submatrix exceeds $n_k^{2/(2-\varepsilon)}$ with probability tending
   to $1$, and consequently $n_k^{-1} \|A_{m_k \times n_k}\|_{\ell^\infty \to \ell^\infty}$
   diverges to $+\infty$ in probability and fails to converge in measure to any constant.
2. **Necessity of the dimension ratio $m_k = O(n_k)$**: for every $\alpha > 1$, we construct a
   probability space $(\Omega, P)$, an i.i.d. centered array $A = (A_{ij})$ with finite moment
   of order $2\alpha$, and sequences $m_k, n_k \to \infty$ (with $m_k \ne O(n_k)$) such that
   $n_k^{-1} \|A_{m_k \times n_k}\|_{\ell^\infty \to \ell^\infty}$ diverges to $+\infty$ in
   probability and fails to converge in measure to $\mathbb{E}[|A_{00}|]$.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `exists_iid_pareto_moment_sub_two_mul_norm_tendsto_zero`: necessity of the $2\alpha$-moment
  assumption ($\alpha > 1$) via a symmetric Pareto entry distribution of order $2 - 2\varepsilon$
  for $\varepsilon \in (0, 1]$.
* `exists_iid_pareto_moment_sub_two_mul_not_tendstoInMeasure`: `TendstoInMeasure` negation
  corollary for the $(2 - 2\varepsilon)$-moment counterexample.
* `exists_iid_centered_matrices_not_bigO_norm_div_tendsto_zero`: necessity of the dimension
  ratio $m_k = O(n_k)$ for centered i.i.d. entries with finite moment of order $2\alpha$
  ($\alpha > 1$).

## Source correspondence

Formalizes the optimality remark following Proposition `\label{p.one.matrix}` in Section 1 of
Jean-Christophe Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random
matrices with iid entries* (`arXiv:2502.06711`), `matrix_norms.tex` lines 240--244.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology Asymptotics

namespace Papers.arxiv_2502_06711

open scoped Matrix.Norms.Operator

/-! ### Symmetric Pareto Entry Distribution -/

section SymPareto

private def symPareto (β : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • paretoMeasure 1 β + (2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 β).map Neg.neg

private lemma isProbabilityMeasure_symPareto {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (symPareto β) := by
  have hν : IsProbabilityMeasure (paretoMeasure 1 β) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  constructor
  simp only [symPareto, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ, mul_one,
    ENNReal.inv_two_add_inv_two]

private lemma integrable_id_symPareto {β : ℝ} (hβ : 1 < β) :
    Integrable id (symPareto β) := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hint : Integrable id (paretoMeasure 1 β) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one hβ₀).mpr hβ
  have hint_neg : Integrable id ((paretoMeasure 1 β).map Neg.neg) := by
    rw [integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact hint.neg
  exact (hint.smul_measure (by simp)).add_measure (hint_neg.smul_measure (by simp))

private lemma integral_id_symPareto {β : ℝ} (hβ : 1 < β) :
    ∫ x, x ∂symPareto β = 0 := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hint : Integrable id (paretoMeasure 1 β) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one hβ₀).mpr hβ
  have hint_neg : Integrable id ((paretoMeasure 1 β).map Neg.neg) := by
    rw [integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact hint.neg
  have h1 : Integrable id ((2⁻¹ : ℝ≥0∞) • paretoMeasure 1 β) :=
    hint.smul_measure (by simp)
  have h2 : Integrable id ((2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 β).map Neg.neg) :=
    hint_neg.smul_measure (by simp)
  change ∫ x, id x ∂symPareto β = 0
  rw [symPareto, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
  simp only [id_eq, smul_eq_mul]
  rw [integral_neg]
  ring

private lemma memLp_id_symPareto {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : p < β) :
    MemLp id (ENNReal.ofReal p) (symPareto β) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · rw [ENNReal.ofReal_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
    have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hp_ne_zero hp_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]
    have hint_rpow : Integrable (fun x : ℝ ↦ x ^ p) (paretoMeasure 1 β) :=
      (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hβ p).mpr hpβ
    have hint_norm : Integrable (fun x : ℝ ↦ ‖id x‖ ^ p) (paretoMeasure 1 β) := by
      refine hint_rpow.congr ?_
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 β] with x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      simp [Real.norm_eq_abs, abs_of_nonneg hx0]
    have hint_neg : Integrable (fun x : ℝ ↦ ‖id x‖ ^ p) ((paretoMeasure 1 β).map Neg.neg) := by
      rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
      simpa [Function.comp_def, norm_neg] using hint_norm
    exact (hint_norm.smul_measure (by simp)).add_measure (hint_neg.smul_measure (by simp))

private lemma symPareto_abs_lt {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) :
    symPareto β {t : ℝ | |t| < x} = ENNReal.ofReal (1 - x ^ (-β)) := by
  have hν : IsProbabilityMeasure (paretoMeasure 1 β) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  have hmeas : MeasurableSet {t : ℝ | |t| < x} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hmap : ((paretoMeasure 1 β).map Neg.neg) {t : ℝ | |t| < x} =
      paretoMeasure 1 β {t : ℝ | |t| < x} := by
    rw [Measure.map_apply measurable_neg hmeas]
    congr 1 with t
    simp [abs_neg]
  have hsym : symPareto β {t : ℝ | |t| < x} = paretoMeasure 1 β {t : ℝ | |t| < x} := by
    simp only [symPareto, add_apply, smul_apply, smul_eq_mul, hmap]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hsing : paretoMeasure 1 β {x} = 0 :=
    withDensity_absolutelyContinuous volume (paretoPDF 1 β) Real.volume_singleton
  have hae_ne : ∀ᵐ t ∂paretoMeasure 1 β, t ≠ x := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using hsing
  have hcongr : paretoMeasure 1 β {t : ℝ | |t| < x} = paretoMeasure 1 β (Iic x) := by
    refine measure_congr ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 β, hae_ne] with t ht1 htx
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    rw [← eq_iff_iff]
    simp only [mem_Iic, abs_of_nonneg ht0]
    exact propext ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle htx⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpow : (1 / x) ^ β = x ^ (-β) := by
    rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
  rw [hsym, hcongr, ← ENNReal.ofReal_toReal (measure_ne_top (paretoMeasure 1 β) (Iic x)),
    ← measureReal_def, ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hβ x,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx)), hpow]

end SymPareto

/-! ### Rectangular Maximum Entry Tail Bound and Divergence Helpers -/

section RectEntryBounds

private def paretoArrayMeasure (β : ℝ) : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦ symPareto β

private lemma isProbabilityMeasure_paretoArrayMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (paretoArrayMeasure β) := by
  have _ : IsProbabilityMeasure (symPareto β) := isProbabilityMeasure_symPareto hβ
  dsimp [paretoArrayMeasure]
  infer_instance

private lemma hasLaw_paretoArrayMeasure_eval {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    HasLaw (fun ω : ℕ × ℕ → ℝ ↦ ω (i, j)) (symPareto β) (paretoArrayMeasure β) := by
  have _ : IsProbabilityMeasure (symPareto β) := isProbabilityMeasure_symPareto hβ
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ symPareto β) (i, j)).hasLaw

private lemma iIndepFun_paretoArrayMeasure {β : ℝ} (hβ : 0 < β) :
    iIndepFun (Function.uncurry fun i j (ω : ℕ × ℕ → ℝ) ↦ ω (i, j)) (paretoArrayMeasure β) := by
  have _ : IsProbabilityMeasure (symPareto β) := isProbabilityMeasure_symPareto hβ
  change iIndepFun (fun (ij : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) ↦ ω ij) (paretoArrayMeasure β)
  exact iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ symPareto β) (X := fun _ x ↦ x)
    fun _ ↦ measurable_id

private lemma identDistrib_paretoArrayMeasure {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    IdentDistrib (fun ω : ℕ × ℕ → ℝ ↦ ω (i, j)) (fun ω : ℕ × ℕ → ℝ ↦ ω (0, 0))
      (paretoArrayMeasure β) (paretoArrayMeasure β) :=
  ⟨(hasLaw_paretoArrayMeasure_eval hβ i j).aemeasurable,
    (hasLaw_paretoArrayMeasure_eval hβ 0 0).aemeasurable,
    (hasLaw_paretoArrayMeasure_eval hβ i j).map_eq.trans
      (hasLaw_paretoArrayMeasure_eval hβ 0 0).map_eq.symm⟩

private def smallRectEntriesEvent (m n : ℕ) (R : ℝ) : Set (ℕ × ℕ → ℝ) :=
  {ω | ∀ (i : Fin m) (j : Fin n), |ω (i.1, j.1)| < R}

private lemma smallRectEntriesEvent_eq_pi (m n : ℕ) (R : ℝ) :
    smallRectEntriesEvent m n R =
      ((Finset.range m ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).pi
        (fun _ ↦ {t : ℝ | |t| < R}) := by
  ext ω
  simp only [smallRectEntriesEvent, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range, Prod.forall]
  constructor
  · exact fun h i j hij ↦ h ⟨i, hij.1⟩ ⟨j, hij.2⟩
  · exact fun h i j ↦ h i.1 j.1 ⟨i.2, j.2⟩

private lemma measurableSet_smallRectEntriesEvent (m n : ℕ) (R : ℝ) :
    MeasurableSet (smallRectEntriesEvent m n R) := by
  rw [smallRectEntriesEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    (isOpen_lt continuous_abs continuous_const).measurableSet

private lemma paretoArrayMeasure_smallRectEntriesEvent_le {β : ℝ} (hβ : 0 < β) (m n : ℕ) {R : ℝ}
    (hR : 1 ≤ R) :
    paretoArrayMeasure β (smallRectEntriesEvent m n R) ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) * (n : ℝ) * R ^ (-β)))) := by
  have _ : IsProbabilityMeasure (symPareto β) := isProbabilityMeasure_symPareto hβ
  rw [paretoArrayMeasure, smallRectEntriesEvent_eq_pi,
    Measure.infinitePi_pi _ fun _ _ ↦ (isOpen_lt continuous_abs continuous_const).measurableSet]
  simp only [Finset.prod_const, Finset.card_product, Finset.card_range,
    symPareto_abs_lt hβ hR]
  have hu_le_one : R ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hβ.le)
  have hu_nonneg : 0 ≤ 1 - R ^ (-β) := sub_nonneg.mpr hu_le_one
  rw [← ENNReal.ofReal_pow hu_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp1 : 1 - R ^ (-β) ≤ Real.exp (-R ^ (-β)) := by
    linarith [Real.add_one_le_exp (-R ^ (-β))]
  calc
    (1 - R ^ (-β)) ^ (m * n)
      ≤ (Real.exp (-R ^ (-β))) ^ (m * n) := pow_le_pow_left₀ hu_nonneg hexp1 (m * n)
    _ = Real.exp (↑(m * n) * (-R ^ (-β))) := (Real.exp_nat_mul _ (m * n)).symm
    _ = Real.exp (-((m : ℝ) * (n : ℝ) * R ^ (-β))) := by
        congr 1
        push_cast
        ring

private lemma paretoArrayMeasure_real_smallRectEntriesEvent_le {β : ℝ} (hβ : 0 < β) (m n : ℕ)
    {R : ℝ} (hR : 1 ≤ R) :
    (paretoArrayMeasure β).real (smallRectEntriesEvent m n R) ≤
      Real.exp (-((m : ℝ) * (n : ℝ) * R ^ (-β))) := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
    (paretoArrayMeasure_smallRectEntriesEvent_le hβ m n hR)

private lemma not_tendstoInMeasure_const_of_forall_le_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hlim : ∀ M : ℝ, Filter.Tendsto (fun k ↦ P.real {ω | f k ω ≤ M}) Filter.atTop (nhds 0))
    (c : ℝ) :
    ¬ TendstoInMeasure P f Filter.atTop (fun _ ↦ c) := by
  intro htm
  rw [tendstoInMeasure_iff_measureReal_dist] at htm
  have h1 := htm 1 zero_lt_one
  have h2 := hlim (|c| + 1)
  have hsum : Filter.Tendsto
      (fun k ↦ P.real {ω | f k ω ≤ |c| + 1} + P.real {ω | 1 ≤ dist (f k ω) c})
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using h2.add h1
  have hge : ∀ k, (1 : ℝ) ≤
      P.real {ω | f k ω ≤ |c| + 1} + P.real {ω | 1 ≤ dist (f k ω) c} := by
    intro k
    have huniv : (Set.univ : Set Ω) ⊆ {ω | f k ω ≤ |c| + 1} ∪ {ω | 1 ≤ dist (f k ω) c} := by
      intro ω _
      by_cases hle : f k ω ≤ |c| + 1
      · exact Or.inl hle
      · refine Or.inr ?_
        have hlt : |c| + 1 < f k ω := not_le.mp hle
        simp only [Set.mem_ofPred_eq, Real.dist_eq]
        have hsub : 1 < f k ω - c := by linarith [le_abs_self c]
        exact hsub.le.trans (le_abs_self _)
    calc
      (1 : ℝ) = P.real (Set.univ : Set Ω) := probReal_univ.symm
      _ ≤ P.real ({ω | f k ω ≤ |c| + 1} ∪ {ω | 1 ≤ dist (f k ω) c}) := measureReal_mono huniv
      _ ≤ P.real {ω | f k ω ≤ |c| + 1} + P.real {ω | 1 ≤ dist (f k ω) c} :=
          measureReal_union_le _ _
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall hge)
  linarith

private lemma abs_submatrixFin_le_linfty_opNorm (A : ℕ → ℕ → ℝ) {m n : ℕ}
    (i : Fin m) (j : Fin n) :
    |A i.1 j.1| ≤ ‖submatrixFin A m n‖ := by
  calc
    |A i.1 j.1| = |submatrixFin A m n i j| := by rw [submatrixFin_apply]
    _ ≤ ∑ j' : Fin n, |submatrixFin A m n i j'| :=
        Finset.single_le_sum (f := fun j' ↦ |submatrixFin A m n i j'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ‖submatrixFin A m n‖ := sum_abs_le_linfty_opNorm _ i

end RectEntryBounds

/-! ### Optimality of the Moment and Dimension-Ratio Hypotheses -/

section OptimalityTheorems

/-- Necessity of the $2\alpha$-moment hypothesis ($\alpha > 1$) in
`tendsto_one_matrix_linfty_opNorm_inProb`: for every $\varepsilon \in (0, 1]$, there exist a
probability space `(Ω, P)` and an i.i.d. array `A : ℕ → ℕ → Ω → ℝ` such that `A 0 0` has finite
moment of order `2 - 2 * ε` (and is integrable with mean `0` whenever `ε < 2 / 3`), and for any
dimension sequences `m, n : ℕ → ℕ` tending to infinity with `n = O(m)`, an entry of the
`m k × n k` top-left submatrix exceeds `(n k) ^ (2 / (2 - ε))` with probability tending to `1`,
so `(n k)⁻¹ * ‖A_{m_k × n_k}‖` diverges to `+∞` in probability. -/
theorem exists_iid_pareto_moment_sub_two_mul_norm_tendsto_zero :
    ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A : ℕ → ℕ → Ω → ℝ),
        iIndepFun (Function.uncurry A) P ∧
        (∀ i j, IdentDistrib (A i j) (A 0 0) P P) ∧
        MemLp (A 0 0) (ENNReal.ofReal (2 - 2 * ε)) P ∧
        (ε < 2 / 3 → Integrable (A 0 0) P ∧ ∫ ω, A 0 0 ω ∂P = 0) ∧
        ∀ {m n : ℕ → ℕ},
          Filter.Tendsto m Filter.atTop Filter.atTop →
          Filter.Tendsto n Filter.atTop Filter.atTop →
          (fun k ↦ (n k : ℝ)) =O[Filter.atTop] (fun k ↦ (m k : ℝ)) →
          Filter.Tendsto
            (fun k ↦ P.real {ω | ∃ (i : Fin (m k)) (j : Fin (n k)),
              (n k : ℝ) ^ (2 / (2 - ε)) ≤ |A i.1 j.1 ω|})
            Filter.atTop (nhds 1) ∧
          Filter.Tendsto
            (fun k ↦ P.real {ω |
              (n k : ℝ) ^ (2 / (2 - ε)) ≤ ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖})
            Filter.atTop (nhds 1) ∧
          (∀ M : ℝ, Filter.Tendsto
            (fun k ↦ P.real {ω |
              (n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ ≤ M})
            Filter.atTop (nhds 0)) := by
  intro ε hε
  rcases hε with ⟨hε_pos, hε_le⟩
  let β : ℝ := 2 - 3 / 2 * ε
  have hβ : 0 < β := by
    dsimp [β]
    linarith
  let Ω : Type := ℕ × ℕ → ℝ
  let P : Measure Ω := paretoArrayMeasure β
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_paretoArrayMeasure hβ
  let A : ℕ → ℕ → Ω → ℝ := fun i j ω ↦ ω (i, j)
  refine ⟨Ω, inferInstance, P, inferInstance, A, ?_⟩
  have hA_law := hasLaw_paretoArrayMeasure_eval hβ 0 0
  have hmemLp_A : MemLp (A 0 0) (ENNReal.ofReal (2 - 2 * ε)) P :=
    hA_law.memLp (memLp_id_symPareto hβ (by linarith) (by dsimp [β]; linarith))
  have hcentered_A : ε < 2 / 3 → Integrable (A 0 0) P ∧ ∫ ω, A 0 0 ω ∂P = 0 := by
    intro hε23
    have hβ1 : 1 < β := by
      dsimp [β]
      linarith
    refine ⟨hA_law.integrable_comp (integrable_id_symPareto hβ1),
      hA_law.integral_eq.trans (integral_id_symPareto hβ1)⟩
  refine ⟨iIndepFun_paretoArrayMeasure hβ, identDistrib_paretoArrayMeasure hβ, hmemLp_A,
    hcentered_A, ?_⟩
  intro m n hm_top hn_top hnO
  have h2ε_pos : 0 < 2 - ε := by linarith
  have hexp_pos : 0 < 2 / (2 - ε) := div_pos zero_lt_two h2ε_pos
  have hgap_pos : 0 < ε / (2 - ε) := div_pos hε_pos h2ε_pos
  obtain ⟨C, hC_pos, hC⟩ := hnO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hsmall_zero : Filter.Tendsto
      (fun k ↦ P.real (smallRectEntriesEvent (m k) (n k) ((n k : ℝ) ^ (2 / (2 - ε)))))
      Filter.atTop (nhds 0) := by
    have hrpow_top : Filter.Tendsto (fun k : ℕ ↦ C⁻¹ * (n k : ℝ) ^ (ε / (2 - ε)))
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hgap_pos).comp
        (tendsto_natCast_atTop_atTop.comp hn_top)).const_mul_atTop (inv_pos.mpr hC_pos)
    have hexp_zero : Filter.Tendsto
        (fun k : ℕ ↦ Real.exp (-(C⁻¹ * (n k : ℝ) ^ (ε / (2 - ε)))))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hrpow_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_top.eventually_ge_atTop 1, hn_top.eventually_ge_atTop 1, hC]
      with k hmk hnk hmnk
    have hnk1 : (1 : ℝ) ≤ (n k : ℝ) := Nat.one_le_cast.mpr hnk
    have hnk0 : 0 < (n k : ℝ) := zero_lt_one.trans_le hnk1
    have hR1 : 1 ≤ (n k : ℝ) ^ (2 / (2 - ε)) := Real.one_le_rpow hnk1 hexp_pos.le
    have hle_exp := paretoArrayMeasure_real_smallRectEntriesEvent_le hβ (m k) (n k) hR1
    have hnm_le : (n k : ℝ) ≤ C * (m k : ℝ) := by
      simpa only [Real.norm_natCast] using hmnk
    have hCm : C⁻¹ * (n k : ℝ) ≤ (m k : ℝ) := by
      rw [inv_mul_le_iff₀ hC_pos]
      exact hnm_le
    have hpow_mul : ((n k : ℝ) ^ (2 / (2 - ε))) ^ (-β) =
        (n k : ℝ) ^ (-(2 * β / (2 - ε))) := by
      rw [← Real.rpow_mul hnk0.le]
      congr 1
      ring
    have hexp_id : (2 : ℝ) - 2 * β / (2 - ε) = ε / (2 - ε) := by
      dsimp [β]
      field_simp [h2ε_pos.ne']
      ring
    have hlower : C⁻¹ * (n k : ℝ) ^ (ε / (2 - ε)) ≤
        (m k : ℝ) * (n k : ℝ) * ((n k : ℝ) ^ (2 / (2 - ε))) ^ (-β) := by
      have hrpow_nn : 0 ≤ ((n k : ℝ) ^ (2 / (2 - ε))) ^ (-β) :=
        Real.rpow_nonneg (Real.rpow_nonneg hnk0.le _) _
      calc
        C⁻¹ * (n k : ℝ) ^ (ε / (2 - ε))
          = C⁻¹ * (n k : ℝ) ^ ((2 : ℝ) - 2 * β / (2 - ε)) := by rw [hexp_id]
        _ = C⁻¹ * ((n k : ℝ) ^ (2 : ℝ) * (n k : ℝ) ^ (-(2 * β / (2 - ε)))) := by
            rw [sub_eq_add_neg, Real.rpow_add hnk0]
        _ = (C⁻¹ * (n k : ℝ)) * (n k : ℝ) * ((n k : ℝ) ^ (2 / (2 - ε))) ^ (-β) := by
            rw [hpow_mul, Real.rpow_two]
            ring
        _ ≤ (m k : ℝ) * (n k : ℝ) * ((n k : ℝ) ^ (2 / (2 - ε))) ^ (-β) := by
            refine mul_le_mul_of_nonneg_right ?_ hrpow_nn
            exact mul_le_mul_of_nonneg_right hCm hnk0.le
    exact hle_exp.trans (Real.exp_le_exp.mpr (neg_le_neg hlower))
  have hE1 : Filter.Tendsto
      (fun k ↦ P.real {ω | ∃ (i : Fin (m k)) (j : Fin (n k)),
        (n k : ℝ) ^ (2 / (2 - ε)) ≤ |A i.1 j.1 ω|})
      Filter.atTop (nhds 1) := by
    have hcompl_eq : ∀ k,
        {ω : Ω | ∃ (i : Fin (m k)) (j : Fin (n k)),
          (n k : ℝ) ^ (2 / (2 - ε)) ≤ |A i.1 j.1 ω|} =
          (smallRectEntriesEvent (m k) (n k) ((n k : ℝ) ^ (2 / (2 - ε))))ᶜ := by
      intro k
      ext ω
      simp only [Set.mem_ofPred_eq, smallRectEntriesEvent, Set.mem_compl_iff, A]
      constructor <;> intro h <;> contrapose! h <;> exact h
    have hprob : ∀ k,
        P.real {ω | ∃ (i : Fin (m k)) (j : Fin (n k)),
          (n k : ℝ) ^ (2 / (2 - ε)) ≤ |A i.1 j.1 ω|} =
          1 - P.real (smallRectEntriesEvent (m k) (n k) ((n k : ℝ) ^ (2 / (2 - ε)))) := by
      intro k
      rw [hcompl_eq k,
        measureReal_compl (measurableSet_smallRectEntriesEvent (m k) (n k) _), probReal_univ]
    simp_rw [hprob]
    simpa only [sub_zero] using tendsto_const_nhds.sub hsmall_zero
  have hE2 : Filter.Tendsto
      (fun k ↦ P.real {ω |
        (n k : ℝ) ^ (2 / (2 - ε)) ≤ ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖})
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE1 tendsto_const_nhds ?_ ?_
    · refine Eventually.of_forall fun k ↦ measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      obtain ⟨i, j, hij⟩ := hω
      exact hij.trans (abs_submatrixFin_le_linfty_opNorm (fun a b ↦ A a b ω) i j)
    · exact Eventually.of_forall fun k ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  refine ⟨hE1, hE2, fun M ↦ ?_⟩
  have hM : ∀ᶠ k : ℕ in Filter.atTop, M < (n k : ℝ) ^ (ε / (2 - ε)) :=
    ((tendsto_rpow_atTop hgap_pos).comp
      (tendsto_natCast_atTop_atTop.comp hn_top)).eventually_gt_atTop M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_top.eventually_ge_atTop 1, hM] with k hnk hMk
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, smallRectEntriesEvent] at hω ⊢
  have hnk0 : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_lt : ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ <
      (n k : ℝ) ^ (2 / (2 - ε)) := by
    have h1 : ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ ≤ M * (n k : ℝ) := by
      rwa [inv_mul_le_iff₀ hnk0, mul_comm] at hω
    have h2 : M * (n k : ℝ) < (n k : ℝ) ^ (ε / (2 - ε)) * (n k : ℝ) :=
      mul_lt_mul_of_pos_right hMk hnk0
    have h3 : (n k : ℝ) ^ (ε / (2 - ε)) * (n k : ℝ) = (n k : ℝ) ^ (2 / (2 - ε)) := by
      rw [← Real.rpow_add_one hnk0.ne']
      congr 1
      field_simp [h2ε_pos.ne']
      ring
    exact h1.trans_lt (h2.trans_eq h3)
  intro i j
  exact (abs_submatrixFin_le_linfty_opNorm (fun a b ↦ A a b ω) i j).trans_lt hnorm_lt

/-- `TendstoInMeasure` negation corollary of
`exists_iid_pareto_moment_sub_two_mul_norm_tendsto_zero`: for every $\varepsilon \in (0, 1]$,
the constructed i.i.d. array fails to converge in measure after $n_k^{-1}$ normalization to any
constant (and in particular to $\mathbb{E}[|A_{00}|]$ when $\varepsilon < 2 / 3$) whenever
$m_k, n_k \to \infty$ with $n_k = O(m_k)$. -/
theorem exists_iid_pareto_moment_sub_two_mul_not_tendstoInMeasure :
    ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A : ℕ → ℕ → Ω → ℝ),
        iIndepFun (Function.uncurry A) P ∧
        (∀ i j, IdentDistrib (A i j) (A 0 0) P P) ∧
        MemLp (A 0 0) (ENNReal.ofReal (2 - 2 * ε)) P ∧
        (ε < 2 / 3 → Integrable (A 0 0) P ∧ ∫ ω, A 0 0 ω ∂P = 0) ∧
        ∀ {m n : ℕ → ℕ},
          Filter.Tendsto m Filter.atTop Filter.atTop →
          Filter.Tendsto n Filter.atTop Filter.atTop →
          (fun k ↦ (n k : ℝ)) =O[Filter.atTop] (fun k ↦ (m k : ℝ)) →
          ∀ c : ℝ, ¬ TendstoInMeasure P
            (fun k ω ↦ (n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖)
            Filter.atTop (fun _ ↦ c) := by
  intro ε hε
  obtain ⟨Ω, mΩ, P, hP, A, hind, hiid, hmom, hcent, hlim⟩ :=
    exists_iid_pareto_moment_sub_two_mul_norm_tendsto_zero ε hε
  refine ⟨Ω, mΩ, P, hP, A, hind, hiid, hmom, hcent, fun hm hn hO c ↦ ?_⟩
  exact not_tendstoInMeasure_const_of_forall_le_tendsto_zero (hlim hm hn hO).2.2 c

/-- Necessity of the dimension ratio $m_k = O(n_k)$ in `tendsto_one_matrix_linfty_opNorm_inProb`:
for every $\alpha > 1$, there exist a probability space `(Ω, P)`, an i.i.d. centered array
`A : ℕ → ℕ → Ω → ℝ` with finite moment of order `2 * α`, and sequences `m, n : ℕ → ℕ` diverging
to infinity (violating `m = O(n)`) such that `(n k)⁻¹ * ‖A_{m_k × n_k}‖` diverges to `+∞` in
probability and fails to converge in measure to `∫ ω, |A 0 0 ω| ∂P`. -/
theorem exists_iid_centered_matrices_not_bigO_norm_div_tendsto_zero :
    ∀ α : ℝ, 1 < α →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A : ℕ → ℕ → Ω → ℝ) (m n : ℕ → ℕ),
        iIndepFun (Function.uncurry A) P ∧
        (∀ i j, IdentDistrib (A i j) (A 0 0) P P) ∧
        Integrable (A 0 0) P ∧
        ∫ ω, A 0 0 ω ∂P = 0 ∧
        MemLp (A 0 0) (ENNReal.ofReal (2 * α)) P ∧
        Filter.Tendsto m Filter.atTop Filter.atTop ∧
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ¬ (fun k ↦ (m k : ℝ)) =O[Filter.atTop] (fun k ↦ (n k : ℝ)) ∧
        (∀ M : ℝ, Filter.Tendsto
          (fun k ↦ P.real {ω |
            (n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ ≤ M})
          Filter.atTop (nhds 0)) ∧
        ¬ TendstoInMeasure P
          (fun k ω ↦ (n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖)
          Filter.atTop (fun _ ↦ ∫ ω, |A 0 0 ω| ∂P) := by
  intro α hα
  let β : ℝ := 2 * α + 1
  have hβ : 1 < β := by
    dsimp [β]
    linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let Ω : Type := ℕ × ℕ → ℝ
  let P : Measure Ω := paretoArrayMeasure β
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_paretoArrayMeasure hβ0
  let A : ℕ → ℕ → Ω → ℝ := fun i j ω ↦ ω (i, j)
  let d : ℕ := Nat.ceil (2 * α) + 2
  let m : ℕ → ℕ := fun k ↦ k ^ d
  let n : ℕ → ℕ := fun k ↦ k
  refine ⟨Ω, inferInstance, P, inferInstance, A, m, n, ?_⟩
  have hA_law := hasLaw_paretoArrayMeasure_eval hβ0 0 0
  have hint_A : Integrable (A 0 0) P := hA_law.integrable_comp (integrable_id_symPareto hβ)
  have hmean_A : ∫ ω, A 0 0 ω ∂P = 0 := hA_law.integral_eq.trans (integral_id_symPareto hβ)
  have hmemLp_A : MemLp (A 0 0) (ENNReal.ofReal (2 * α)) P :=
    hA_law.memLp (memLp_id_symPareto hβ0 (by linarith) (by dsimp [β]; linarith))
  have hiIndep_A := iIndepFun_paretoArrayMeasure hβ0
  have hident_A := identDistrib_paretoArrayMeasure hβ0
  have hm_top : Filter.Tendsto m Filter.atTop Filter.atTop :=
    tendsto_pow_atTop (by dsimp [d]; omega)
  have hn_top : Filter.Tendsto n Filter.atTop Filter.atTop := tendsto_id
  have hnotO : ¬ (fun k ↦ (m k : ℝ)) =O[Filter.atTop] (fun k ↦ (n k : ℝ)) := by
    intro hO
    obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hC
    let k : ℕ := max K (Nat.ceil C + 1)
    have hCk : C < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil C) (by
      exact_mod_cast (le_max_right K (Nat.ceil C + 1) : Nat.ceil C + 1 ≤ k))
    have hk_le : (m k : ℝ) ≤ C * (n k : ℝ) := by
      simpa only [Real.norm_natCast] using hK k (le_max_left _ _)
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have hk_ge : 1 ≤ k := (Nat.succ_pos _).trans_le (le_max_right K (Nat.ceil C + 1))
      exact Nat.one_le_cast.mpr hk_ge
    have hk_sq : (k : ℝ) * (k : ℝ) ≤ (m k : ℝ) := by
      dsimp [m]
      rw [Nat.cast_pow, ← sq]
      exact pow_le_pow_right₀ hk1 hd2
    have hmul_lt : C * (k : ℝ) < (k : ℝ) * (k : ℝ) :=
      mul_lt_mul_of_pos_right hCk (zero_lt_one.trans_le hk1)
    dsimp [n] at hk_le
    linarith
  let θ : ℝ := 1 / (2 * β)
  have hθ_pos : 0 < θ := by positivity
  have hγ_pos : 0 < (d : ℝ) + 1 - (1 + θ) * β := by
    have hceil : 2 * α ≤ (Nat.ceil (2 * α) : ℝ) := Nat.le_ceil (2 * α)
    have hd_ge : 2 * α + 2 ≤ (d : ℝ) := by
      dsimp [d]
      push_cast
      linarith
    have hprod : (1 + θ) * β = 2 * α + 3 / 2 := by
      dsimp [θ, β]
      field_simp [hβ0.ne']
      ring
    linarith
  have hsmall_zero : Filter.Tendsto
      (fun k ↦ P.real (smallRectEntriesEvent (m k) (n k) ((k : ℝ) ^ (1 + θ))))
      Filter.atTop (nhds 0) := by
    have hrpow_top : Filter.Tendsto
        (fun k : ℕ ↦ (k : ℝ) ^ ((d : ℝ) + 1 - (1 + θ) * β))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
    have hexp_zero : Filter.Tendsto
        (fun k : ℕ ↦ Real.exp (-((k : ℝ) ^ ((d : ℝ) + 1 - (1 + θ) * β))))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hrpow_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hk1
    have hR1 : 1 ≤ (k : ℝ) ^ (1 + θ) := Real.one_le_rpow hk1 (by positivity)
    have hle_exp := paretoArrayMeasure_real_smallRectEntriesEvent_le hβ0 (m k) (n k) hR1
    have heq : (m k : ℝ) * (n k : ℝ) * ((k : ℝ) ^ (1 + θ)) ^ (-β) =
        (k : ℝ) ^ ((d : ℝ) + 1 - (1 + θ) * β) := by
      calc
        (m k : ℝ) * (n k : ℝ) * ((k : ℝ) ^ (1 + θ)) ^ (-β)
          = (k : ℝ) ^ (d : ℝ) * (k : ℝ) * (k : ℝ) ^ (-((1 + θ) * β)) := by
              dsimp [m, n]
              rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) d, ← Real.rpow_mul hk0.le, mul_neg]
        _ = (k : ℝ) ^ ((d : ℝ) + 1) * (k : ℝ) ^ (-((1 + θ) * β)) := by
              rw [← Real.rpow_add_one hk0.ne']
        _ = (k : ℝ) ^ ((d : ℝ) + 1 - (1 + θ) * β) := by
              rw [← Real.rpow_add hk0, sub_eq_add_neg]
    rwa [heq] at hle_exp
  have hlim_le : ∀ M : ℝ, Filter.Tendsto
      (fun k ↦ P.real {ω |
        (n k : ℝ)⁻¹ * ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ ≤ M})
      Filter.atTop (nhds 0) := by
    intro M
    have hM : ∀ᶠ k : ℕ in Filter.atTop, M < (k : ℝ) ^ θ :=
      ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hM] with k hk hMk
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, smallRectEntriesEvent] at hω ⊢
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnorm_lt : ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ < (k : ℝ) ^ (1 + θ) := by
      have h1 : ‖submatrixFin (fun i j ↦ A i j ω) (m k) (n k)‖ ≤ M * (k : ℝ) := by
        dsimp [n] at hω
        rwa [inv_mul_le_iff₀ hk0, mul_comm] at hω
      have h2 : M * (k : ℝ) < (k : ℝ) ^ θ * (k : ℝ) := mul_lt_mul_of_pos_right hMk hk0
      have h3 : (k : ℝ) ^ θ * (k : ℝ) = (k : ℝ) ^ (1 + θ) := by
        rw [← Real.rpow_add_one hk0.ne', add_comm]
      exact h1.trans_lt (h2.trans_eq h3)
    intro i j
    exact (abs_submatrixFin_le_linfty_opNorm (fun a b ↦ A a b ω) i j).trans_lt hnorm_lt
  exact ⟨hiIndep_A, hident_A, hint_A, hmean_A, hmemLp_A, hm_top, hn_top, hnotO, hlim_le,
    not_tendstoInMeasure_const_of_forall_le_tendsto_zero hlim_le _⟩

end OptimalityTheorems

end Papers.arxiv_2502_06711
