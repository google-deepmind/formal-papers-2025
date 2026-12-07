module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2506_06263.LevyLipschitz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile


/-!
# Radial Weak Convergence and Lévy–Prokhorov Approximation Bounds

Establishes the radial empirical weak-convergence theorem and finite-cloud Lévy–Prokhorov
perturbation estimates used in the proof of Theorem 4.1 Part 1 from
`Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`, lines 850–986).

## Main declarations

- `Papers.arxiv_2506_06263.radialApproxMeasure`: the radial empirical probability measure
  $\frac{1}{n - \ell} \sum_{j=1}^{n - \ell} \delta_{\frac{j-1}{j-1 + nt} r_{j+\ell}^{(n)}}$.
- `Papers.arxiv_2506_06263.derivativeRootEmpiricalMeasure`: the complex root empirical
  probability measure of $P_{n, m}^{(\lfloor n m t \rfloor)}$.
- `Papers.arxiv_2506_06263.continuous_polarProductMeasure`: continuity of
  $\nu \mapsto \nu \otimes \mathrm{unif}$ in the topology of weak convergence.
- `Papers.arxiv_2506_06263.quantile_empiricalMeasureOfFintype_posOrderedTuple`,
  `Papers.arxiv_2506_06263.radialStepMap`,
  `Papers.arxiv_2506_06263.tendsto_radialApproxMeasure_limitingRadialLaw`:
  weak convergence of `radialApproxMeasure` to $\nu_t$.
- `Papers.arxiv_2506_06263.levyProkhorovDist_empiricalMeasureOfFintype_le`,
  `Papers.arxiv_2506_06263.levyProkhorovDist_drop_zero_roots_le`,
  `Papers.arxiv_2506_06263.levyProkhorovDist_polarDiscrete_polarProduct_le`:
  Lévy–Prokhorov bounds for bounded perturbations, dropping zero roots, and angular discretization.

## Source correspondence

- `Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`, lines 850–986).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_06263

/-! ### Radial approximation measures, derivative root measures, and polar continuity -/

section DefinitionsAndContinuity

/-- The radial empirical probability measure
$\frac{1}{n - \ell} \sum_{j=1}^{n - \ell} \delta_{\frac{j-1}{j-1 + nt} r_{j+\ell}^{(n)}}$
(in 1-indexed notation; `j.val` in 0-indexed Lean). -/
def radialApproxMeasure {n : ℕ} (r : PosOrderedTuple n) (l : ℕ) (hln : l < n) (t : ℝ) :
    ProbabilityMeasure ℝ :=
  let _ : Nonempty (Fin (n - l)) := ⟨⟨0, by omega⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype (fun j : Fin (n - l) ↦
    ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩)

/-- Definitional unfolding of `radialApproxMeasure`. -/
theorem radialApproxMeasure_def {n : ℕ} (r : PosOrderedTuple n) (l : ℕ) (hln : l < n) (t : ℝ) :
    radialApproxMeasure r l hln t =
      let _ : Nonempty (Fin (n - l)) := ⟨⟨0, by omega⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype (fun j : Fin (n - l) ↦
        ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨j.val + l, by omega⟩) := (rfl)

/-- For `1 ≤ n`, `1 ≤ m`, and `0 ≤ t < 1`, the `⌊n * m * t⌋`-th derivative of `radialPoly n m r.1`
has strictly positive degree. -/
theorem natDegree_iterate_derivative_radialPoly_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (r : PosOrderedTuple n) :
    0 < ((derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)]) (radialPoly n m r.1)).natDegree := by
  have hm_pos : 0 < m := by omega
  have hdeg0 : (radialPoly n m r.1).natDegree = n * m := natDegree_radialPoly n hm_pos r.1
  let k : ℕ := Nat.floor ((n : ℝ) * (m : ℝ) * t)
  have hk_lt_real : (k : ℝ) < (n * m : ℕ) := by
    have hfl : (k : ℝ) ≤ (n : ℝ) * (m : ℝ) * t := Nat.floor_le (by positivity)
    have hlt := mul_lt_mul_of_pos_left ht1 (by positivity : (0 : ℝ) < (n : ℝ) * (m : ℝ))
    rw [Nat.cast_mul]; linarith
  have hk_lt : k < n * m := Nat.cast_lt.mp hk_lt_real
  have hcoeff : ((derivative^[k]) (radialPoly n m r.1)).coeff (n * m - k) ≠ 0 := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk_lt.le, ← hdeg0,
      (monic_radialPoly n hm_pos r.1).coeff_natDegree, hdeg0, nsmul_eq_mul, mul_one,
      Nat.cast_ne_zero]
    exact (Nat.descFactorial_pos.mpr hk_lt.le).ne'
  exact lt_of_lt_of_le (by omega) (le_natDegree_of_ne_zero hcoeff)

/-- Complex root empirical probability measure of
$P_{n, m}^{(\lfloor n m t \rfloor)}$ (defaulting to $\delta_0$ in degenerate zero-degree cases). -/
def derivativeRootEmpiricalMeasure (n : ℕ) (r : PosOrderedTuple n) (m : ℕ) (t : ℝ) :
    ProbabilityMeasure ℂ :=
  let p := (derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)]) (radialPoly n m r.1)
  if h : 0 < p.natDegree then complexRootEmpiricalMeasure p p.natDegree h rfl
  else ⟨Measure.dirac 0, inferInstance⟩

/-- Identification of `derivativeRootEmpiricalMeasure` with `complexRootEmpiricalMeasure`
whenever the differentiated polynomial has positive degree `d`. -/
theorem derivativeRootEmpiricalMeasure_eq_of_pos {n : ℕ} {r : PosOrderedTuple n} {m : ℕ}
    {t : ℝ} {d : ℕ} (hd : 0 < d)
    (hdeg : ((derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)])
      (radialPoly n m r.1)).natDegree = d) :
    derivativeRootEmpiricalMeasure n r m t =
      complexRootEmpiricalMeasure
        ((derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)]) (radialPoly n m r.1)) d hd hdeg := by
  have hp : 0 < ((derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)])
      (radialPoly n m r.1)).natDegree := hdeg.symm ▸ hd
  dsimp only [derivativeRootEmpiricalMeasure]
  simp only [hp, ↓reduceDIte]; subst hdeg; rfl

/-- For `1 ≤ n`, `1 ≤ m`, and `0 ≤ t < 1`, `derivativeRootEmpiricalMeasure n r m t` equals
`complexRootEmpiricalMeasure` directly. -/
theorem derivativeRootEmpiricalMeasure_eq_complexRootEmpiricalMeasure {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (r : PosOrderedTuple n) :
    derivativeRootEmpiricalMeasure n r m t =
      complexRootEmpiricalMeasure
        ((derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)]) (radialPoly n m r.1))
        ((derivative^[Nat.floor ((n : ℝ) * (m : ℝ) * t)]) (radialPoly n m r.1)).natDegree
        (natDegree_iterate_derivative_radialPoly_pos hn hm ht0 ht1 r) rfl :=
  derivativeRootEmpiricalMeasure_eq_of_pos
    (natDegree_iterate_derivative_radialPoly_pos hn hm ht0 ht1 r) rfl

/-- The polar product map `ν ↦ polarProductMeasure ν` is continuous in the topology of weak
convergence on `ProbabilityMeasure`. -/
theorem continuous_polarProductMeasure : Continuous polarProductMeasure := by
  have hprod : Continuous (fun ν : ProbabilityMeasure ℝ ↦ ν.prod unifAngle) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  have heq : polarProductMeasure =
      fun ν : ProbabilityMeasure ℝ ↦ (ν.prod unifAngle).map polarCoords :=
    funext polarProductMeasure_def
  rw [heq]; exact (ProbabilityMeasure.continuous_map continuous_polarCoords).comp hprod

/-- Weak convergence of radial laws implies weak convergence of their polar product laws. -/
theorem tendsto_polarProductMeasure {ι : Type*} {F : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : Tendsto νs F (𝓝 ν)) :
    Tendsto (fun i ↦ polarProductMeasure (νs i)) F (𝓝 (polarProductMeasure ν)) :=
  (continuous_polarProductMeasure.tendsto ν).comp h

end DefinitionsAndContinuity

/-! ### Empirical quantile identity and radial weak convergence (lines 898–986) -/

section RadialWeakConvergence

private lemma coe_unifInterval {t : ℝ} (ht1 : t < 1) :
    (unifInterval ht1 : Measure ℝ) = TauCeti.Probability.uniformMeasure t 1 :=
  unifInterval_def ht1 ▸ rfl

/-- Explicit card/total formula for the CDF of an empirical probability measure on `ℝ`. -/
theorem cdf_empiricalMeasureOfFintype_eq_card_div
    {m : ℕ} [Nonempty (Fin m)] (y : Fin m → ℝ) (x : ℝ) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) x =
      ((Finset.univ.filter (fun i : Fin m ↦ y i ≤ x)).card : ℝ) / (m : ℝ) := by
  rw [cdf_eq_real, Measure.real_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic]
  simp only [Fintype.card_fin, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  have hsum : (∑ i : Fin m, if y i ≤ x then (1 : ℝ≥0∞) else 0) =
      ((Finset.univ.filter (fun i : Fin m ↦ y i ≤ x)).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  rw [hsum, ENNReal.toReal_natCast]

/-- Upper bound `F(x) ≤ k / m` when `x < r.1 k` for a positive ordered tuple `r`. -/
theorem cdf_empiricalMeasureOfFintype_le_of_lt
    {m : ℕ} [Nonempty (Fin m)] (r : PosOrderedTuple m) (k : Fin m) {x : ℝ}
    (hx : x < r.1 k) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ) x ≤
      (k.val : ℝ) / (m : ℝ) := by
  rw [cdf_empiricalMeasureOfFintype_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _); norm_cast
  have hsub : Finset.univ.filter (fun i : Fin m ↦ r.1 i ≤ x) ⊆ Finset.Iio k := fun i hi ↦ by
    rw [Finset.mem_Iio]; by_contra! hki; linarith [(Finset.mem_filter.mp hi).2, r.2.1 hki]
  exact (Finset.card_le_card hsub).trans (by rw [Fin.card_Iio])

/-- Lower bound `(k + 1) / m ≤ F(x)` when `r.1 k ≤ x` for a positive ordered tuple `r`. -/
theorem le_cdf_empiricalMeasureOfFintype_of_le
    {m : ℕ} [Nonempty (Fin m)] (r : PosOrderedTuple m) (k : Fin m) {x : ℝ}
    (hx : r.1 k ≤ x) :
    ((k.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      cdf (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ) x := by
  rw [cdf_empiricalMeasureOfFintype_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _); norm_cast
  have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun i : Fin m ↦ r.1 i ≤ x) := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (r.2.1 (Finset.mem_Iic.mp hi)).trans hx⟩
  exact (Fin.card_Iic k).symm.trans_le (Finset.card_le_card hsub)

/-- Exact quantile evaluation on the empirical measure of a positive ordered tuple:
$q_{\nu^{(n)}}((k + 1) / n) = r_{k + 1}^{(n)}$ (line 904 of `Dynamicsofrootsets.tex`). -/
theorem quantile_empiricalMeasureOfFintype_posOrderedTuple
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (r : PosOrderedTuple n) (k : Fin n) :
    (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ).quantile
      (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) = r.1 k := by
  rw [Measure.quantile_def]
  have hset : {x : ℝ | (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
      cdf (TauCeti.Probability.empiricalMeasureOfFintype r.1 : Measure ℝ) x} =
      Set.Ici (r.1 k) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun hle ↦ ?_, le_cdf_empiricalMeasureOfFintype_of_le r k⟩
    by_contra! hlt
    have hhi := cdf_empiricalMeasureOfFintype_le_of_lt r k hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt_frac : (k.val : ℝ) / (n : ℝ) < ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hn_pos]; exact_mod_cast (by omega : k.val < k.val + 1)
    linarith
  rw [hset, csInf_Ici]

/-- Piecewise-constant quantile-index transport map on `[0, 1]` representing
`radialApproxMeasure` as a pushforward of `unifInterval (0 < 1)`. -/
def radialStepMap {n : ℕ} (r : PosOrderedTuple n) (l : ℕ) (hln : l < n) (t : ℝ)
    (u : ℝ) : ℝ :=
  let m' : ℕ := n - l
  let j : ℕ := min (m' - 1) (Nat.floor ((m' : ℝ) * u))
  ((j : ℝ) / ((j : ℝ) + (n : ℝ) * t)) * r.1 ⟨j + l, by omega⟩

/-- Definitional unfolding of `radialStepMap`. -/
theorem radialStepMap_def {n : ℕ} (r : PosOrderedTuple n) (l : ℕ) (hln : l < n) (t u : ℝ) :
    radialStepMap r l hln t u =
      let m' : ℕ := n - l
      let j : ℕ := min (m' - 1) (Nat.floor ((m' : ℝ) * u))
      ((j : ℝ) / ((j : ℝ) + (n : ℝ) * t)) * r.1 ⟨j + l, by omega⟩ := (rfl)

/-- Measurability of `radialStepMap`. -/
@[fun_prop]
theorem measurable_radialStepMap {n : ℕ} (r : PosOrderedTuple n) (l : ℕ) (hln : l < n)
    (t : ℝ) : Measurable (radialStepMap r l hln t) := by
  have hfl : Measurable (fun u : ℝ ↦ Nat.floor (((n - l : ℕ) : ℝ) * u)) :=
    Monotone.measurable fun _ _ hab ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))
  have hg : Measurable (fun j : ℕ ↦
      let k : ℕ := min (n - l - 1) j
      ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t)) * r.1 ⟨k + l, by omega⟩) := Measurable.of_discrete
  rw [funext (radialStepMap_def r l hln t)]
  exact hg.comp hfl

/-- Representation of `radialApproxMeasure` as the pushforward of `unifInterval (0 < 1)` under
$u \mapsto \frac{\lfloor (n - \ell) u \rfloor}{\lfloor (n - \ell) u \rfloor + nt}
r_{\ell + 1 + \lfloor (n - \ell) u \rfloor}^{(n)}$ (lines 901–907 of `Dynamicsofrootsets.tex`). -/
theorem radialApproxMeasure_eq_map_unifInterval {n : ℕ} (r : PosOrderedTuple n) (l : ℕ)
    (hln : l < n) (t : ℝ) :
    radialApproxMeasure r l hln t =
      (unifInterval (by norm_num : (0 : ℝ) < 1)).map (radialStepMap r l hln t) := by
  let _ : Nonempty (Fin (n - l)) := ⟨⟨0, by omega⟩⟩
  let m' : ℕ := n - l
  have hm'_pos : 0 < m' := by omega
  have hm'_real_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
  let g : Fin m' → ℝ := fun k ↦
    ((k.val : ℝ) / ((k.val : ℝ) + (n : ℝ) * t)) * r.1 ⟨k.val + l, by omega⟩
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro S hS
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_radialStepMap r l hln t) hS,
    radialApproxMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hS,
    Fintype.card_fin]
  have hunif_eq : (unifInterval (by norm_num : (0 : ℝ) < 1) : Measure ℝ) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [coe_unifInterval, TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    norm_num
  rw [hunif_eq, Measure.restrict_apply (measurable_radialStepMap r l hln t hS)]
  let I : Fin m' → Set ℝ := fun k ↦
    Set.Ioo (0 : ℝ) 1 ∩ Set.Ico ((k.val : ℝ) / (m' : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (m' : ℝ))
  have hI_meas : ∀ k : Fin m', MeasurableSet (I k) := fun _ ↦
    measurableSet_Ioo.inter measurableSet_Ico
  have hI_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro u hu1 hu2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((k₁.val + 1 : ℕ) : ℝ) / (m' : ℝ) ≤ (k₂.val : ℝ) / (m' : ℝ) := by
        rw [div_le_div_iff_of_pos_right hm'_real_pos]
        exact_mod_cast (by omega : k₁.val + 1 ≤ k₂.val)
      linarith [hu1.2.2, hu2.2.1]
    · have hle : ((k₂.val + 1 : ℕ) : ℝ) / (m' : ℝ) ≤ (k₁.val : ℝ) / (m' : ℝ) := by
        rw [div_le_div_iff_of_pos_right hm'_real_pos]
        exact_mod_cast (by omega : k₂.val + 1 ≤ k₁.val)
      linarith [hu2.2.2, hu1.2.1]
  have hI_union : (⋃ k : Fin m', I k) = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_iUnion, I, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
    refine ⟨fun ⟨_, hu, _⟩ ↦ hu, fun ⟨hu0, hu1⟩ ↦ ?_⟩
    have hprod_nonneg : 0 ≤ (m' : ℝ) * u := by positivity
    have hfl_lt : Nat.floor ((m' : ℝ) * u) < m' :=
      (Nat.floor_lt hprod_nonneg).mpr (by nlinarith)
    refine ⟨⟨Nat.floor ((m' : ℝ) * u), hfl_lt⟩, ⟨hu0, hu1⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hm'_real_pos]; exact (Nat.floor_le hprod_nonneg).trans_eq (mul_comm _ _)
    · rw [lt_div_iff₀ hm'_real_pos]
      have hlt1 := Nat.lt_floor_add_one ((m' : ℝ) * u); push_cast; linarith
  have hI_val : ∀ (k : Fin m') {u : ℝ}, u ∈ I k → radialStepMap r l hln t u = g k := by
    intro k u hu
    have hfl_ge : k.val ≤ Nat.floor ((m' : ℝ) * u) :=
      Nat.le_floor (by have := (div_le_iff₀ hm'_real_pos).mp hu.2.1; linarith)
    have hfl_lt : Nat.floor ((m' : ℝ) * u) < k.val + 1 := by
      rw [Nat.floor_lt (by have := hu.1.1; positivity), Nat.cast_add, Nat.cast_one]
      have hmul := (lt_div_iff₀ hm'_real_pos).mp hu.2.2; push_cast at hmul; linarith
    have hmin_eq : min (n - l - 1) (Nat.floor (((n - l : ℕ) : ℝ) * u)) = k.val := by
      dsimp only [m'] at hfl_ge hfl_lt; have := k.isLt; omega
    simp only [radialStepMap_def, g, hmin_eq]
  have hI_vol : ∀ k : Fin m', volume (I k) = ((m' : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    have ha0 : (0 : ℝ) ≤ (k.val : ℝ) / (m' : ℝ) := by positivity
    have hle_end : ((k.val + 1 : ℕ) : ℝ) / (m' : ℝ) ≤ 1 := by
      rw [div_le_one hm'_real_pos]; exact_mod_cast (by have := k.isLt; omega : k.val + 1 ≤ m')
    let I₀ : Set ℝ := Set.Ico ((k.val : ℝ) / (m' : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (m' : ℝ))
    have hdiff_sub : I₀ \ I k ⊆ {0} := fun u hu ↦ by
      simp only [Set.mem_sdiff, I, I₀, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico, not_and] at hu
      by_contra hu0
      exact hu.2 ⟨lt_of_le_of_ne (ha0.trans hu.1.1) (Ne.symm hu0),
        lt_of_lt_of_le hu.1.2 hle_end⟩ hu.1.1 hu.1.2
    have hvol_eq : volume (I k) = volume I₀ := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      have hsub_u : I₀ ⊆ I k ∪ (I₀ \ I k) :=
        fun x hx ↦ if h : x ∈ I k then Or.inl h else Or.inr ⟨hx, h⟩
      calc volume I₀ ≤ volume (I k ∪ (I₀ \ I k)) := measure_mono hsub_u
        _ ≤ volume (I k) + volume ({0} : Set ℝ) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_mono hdiff_sub))
        _ = volume (I k) := by simp
    rw [hvol_eq, Real.volume_Ico]
    have hsub_val : ((k.val + 1 : ℕ) : ℝ) / (m' : ℝ) - (k.val : ℝ) / (m' : ℝ) = ((m' : ℝ))⁻¹ := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]
    rw [hsub_val, ENNReal.ofReal_inv_of_pos hm'_real_pos, ENNReal.ofReal_natCast]
  have hpre_union : radialStepMap r l hln t ⁻¹' S ∩ Set.Ioo (0 : ℝ) 1 =
      ⋃ k : Fin m', (I k ∩ radialStepMap r l hln t ⁻¹' S) := by
    rw [← hI_union, Set.inter_iUnion]; exact Set.iUnion_congr fun _ ↦ Set.inter_comm _ _
  rw [hpre_union, measure_iUnion (fun _ _ hij ↦ (hI_disj hij).mono Set.inter_subset_left
      Set.inter_subset_left)
    (fun k ↦ (hI_meas k).inter (measurable_radialStepMap r l hln t hS)),
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hgk : g k ∈ S
  · have hsub_k : I k ⊆ radialStepMap r l hln t ⁻¹' S := fun u hu ↦ by
      rw [Set.mem_preimage, hI_val k hu]; exact hgk
    rw [Set.inter_eq_left.mpr hsub_k, hI_vol k, Set.indicator_of_mem hgk, Pi.one_apply, mul_one]
  · have hdisj_k : Disjoint (I k) (radialStepMap r l hln t ⁻¹' S) :=
      Set.disjoint_left.mpr fun u hu hmem ↦ by
        rw [Set.mem_preimage, hI_val k hu] at hmem; exact hgk hmem
    rw [hdisj_k.inter_eq, measure_empty, Set.indicator_of_notMem hgk, mul_zero]

private lemma index_ratio_bounds_of_mem_Ioo {n l : ℕ} {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : 0 < u) (hu1 : u < 1) (hl_lo : (n : ℝ) * t - 1 ≤ (l : ℝ))
    (hl_hi : (l : ℝ) ≤ (n : ℝ) * t + 1) (hln : l + 1 ≤ n) (hn_gt : 3 / t < (n : ℝ)) :
    0 < t + (1 - t) * u - 3 / (n : ℝ) ∧
      t + (1 - t) * u - 3 / (n : ℝ) ≤
        ((l + 1 + Nat.floor (((n - l : ℕ) : ℝ) * u) : ℕ) : ℝ) / (n : ℝ) ∧
      ((l + 1 + Nat.floor (((n - l : ℕ) : ℝ) * u) : ℕ) : ℝ) / (n : ℝ) ≤
        min 1 (t + (1 - t) * u + 3 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt
  have h3n_lt_t : 3 / (n : ℝ) < t := (div_lt_comm₀ hn_pos ht0).mpr hn_gt
  have h1t : 0 < 1 - t := sub_pos.mpr ht1; have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hpos_lo : 0 < t + (1 - t) * u - 3 / (n : ℝ) := by
    have : 0 < (1 - t) * u := mul_pos h1t hu0; linarith
  let m' : ℕ := n - l; let j : ℕ := Nat.floor ((m' : ℝ) * u)
  have hm'_cast : (m' : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub (by omega)
  have hj_le : (j : ℝ) ≤ (m' : ℝ) * u := Nat.floor_le (by positivity)
  have hj_gt : (m' : ℝ) * u - 1 < (j : ℝ) := by
    have := Nat.lt_floor_add_one ((m' : ℝ) * u); linarith
  have hj_lt_m' : j < m' := by
    rw [Nat.floor_lt (by positivity)]
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
  have hnum_cast : ((l + 1 + j : ℕ) : ℝ) = (l : ℝ) + 1 + (j : ℝ) := by push_cast; ring
  have hlow : t + (1 - t) * u - 3 / (n : ℝ) ≤ ((l + 1 + j : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, hnum_cast]
    have h1 : ((n : ℝ) * t - 1) * (1 - u) ≤ (l : ℝ) * (1 - u) :=
      mul_le_mul_of_nonneg_right hl_lo h1u.le
    rw [sub_mul, div_mul_cancel₀ 3 hn_pos.ne', hm'_cast] at *; nlinarith
  have hhigh_le1 : ((l + 1 + j : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast (by omega : l + 1 + j ≤ n)
  have hhigh_add : ((l + 1 + j : ℕ) : ℝ) / (n : ℝ) ≤ t + (1 - t) * u + 3 / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos, hnum_cast]
    have h1 : (l : ℝ) * (1 - u) ≤ ((n : ℝ) * t + 1) * (1 - u) :=
      mul_le_mul_of_nonneg_right hl_hi h1u.le
    rw [add_mul, div_mul_cancel₀ 3 hn_pos.ne', hm'_cast] at *; nlinarith
  exact ⟨hpos_lo, hlow, le_min hhigh_le1 hhigh_add⟩

private lemma quantile_sub_le_quantile_add_of_levyDist_lt
    {μ ν : Measure ℝ}
    {δ α : ℝ} (hdist : levyDist μ ν < δ) (hα_lo : 0 < α - δ) (hα_hi : α < 1) :
    μ.quantile (α - δ) ≤ ν.quantile α + δ := by
  rw [Measure.quantile_le_iff μ hα_lo (by linarith [lt_of_le_of_lt (levyDist_nonneg μ ν) hdist])]
  linarith [Measure.le_cdf_quantile ν hα_hi, (forall_cdf_of_levyDist_lt hdist (ν.quantile α)).2]

private lemma quantile_le_quantile_add_of_levyDist_lt
    {μ ν : Measure ℝ}
    {δ α : ℝ} (hdist : levyDist μ ν < δ) (hα_lo : 0 < α) (hα_hi : α + δ < 1) :
    ν.quantile α ≤ μ.quantile (α + δ) + δ := by
  have hsymm : levyDist ν μ < δ := by rwa [levyDist_symm]
  have h := quantile_sub_le_quantile_add_of_levyDist_lt hsymm (α := α + δ) (by linarith) hα_hi
  rwa [add_sub_cancel_right] at h

/-- Weak convergence of `radialApproxMeasure` to `limitingRadialLaw ν₀ ht1` in
`ProbabilityMeasure ℝ` (lines 898–986 of `Dynamicsofrootsets.tex`). -/
theorem tendsto_radialApproxMeasure_limitingRadialLaw
    {ν₀ : ProbabilityMeasure ℝ} {r : ∀ n, PosOrderedTuple n}
    (hr : Tendsto (fun n : ℕ ↦ TauCeti.Probability.empiricalMeasureOfFintype (r (n + 1)).1)
      atTop (𝓝 ν₀))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {l : ℕ → ℕ}
    (hl_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) * t - 1 ≤ (l n : ℝ))
    (hl_hi : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ (n : ℝ) * t + 1)
    (hln : ∀ᶠ n : ℕ in atTop, l n + 1 ≤ n) :
    Tendsto (fun n : ℕ ↦ if h : l n < n then radialApproxMeasure (r n) (l n) h t else ν₀)
      atTop (𝓝 (limitingRadialLaw ν₀ ht1)) := by
  let U : ProbabilityMeasure ℝ := unifInterval (by norm_num : (0 : ℝ) < 1)
  have hU_meas : (U : Measure ℝ) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    dsimp [U]; rw [coe_unifInterval, TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; norm_num
  let f : ℕ → ℝ → ℝ := fun n u ↦
    if h : l n < n then radialStepMap (r n) (l n) h t u else (ν₀ : Measure ℝ).quantile u
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦ by
    dsimp [f]; split_ifs with h
    · exact measurable_radialStepMap (r n) (l n) h t
    · exact Measure.measurable_quantile (ν₀ : Measure ℝ)
  let f₀ : ℝ → ℝ := fun u ↦
    (1 - t / (t + (1 - t) * u)) * (ν₀ : Measure ℝ).quantile (t + (1 - t) * u)
  have hf₀_meas : Measurable f₀ :=
    (measurable_const.sub (measurable_const.div (measurable_const.add
      (measurable_const.mul measurable_id)))).mul
      ((Measure.measurable_quantile (ν₀ : Measure ℝ)).comp
        (measurable_const.add (measurable_const.mul measurable_id)))
  have hlim_eq : limitingRadialLaw ν₀ ht1 = U.map f₀ := by
    apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq; intro S _
    rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    dsimp [U]; rw [coe_unifInterval, coe_unifInterval,
      ← TauCeti.Probability.map_uniformMeasure_affine (by linarith : t < 1),
      Measure.map_map (measurable_limitingRadialMap ν₀ t) (by fun_prop)]; rfl
  let empR : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if h : 0 < n then
      let _ : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype (r n).1
    else ν₀
  have hempR_tendsto : Tendsto empR atTop (𝓝 ν₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hr.congr fun n ↦ by simp only [empR, Nat.succ_pos, ↓reduceDIte]
  have hlevy_shift : Tendsto
      (fun n : ℕ ↦ levyDist (empR n : Measure ℝ) (ν₀ : Measure ℝ)) atTop (𝓝 0) :=
    (tendsto_probabilityMeasure_iff_tendsto_levyDist empR ν₀).mp hempR_tendsto
  let D : Set ℝ :=
    {v ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt (ν₀ : Measure ℝ).quantile (Set.Ioo 0 1) v}
  have hD_count : D.Countable :=
    (Measure.monotoneOn_quantile (ν₀ : Measure ℝ)).countable_not_continuousWithinAt
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let E : Set ℝ := (fun v : ℝ ↦ (v - t) / (1 - t)) '' D
  have hE_null : (U : Measure ℝ) E = 0 := by
    rw [hU_meas, Measure.restrict_apply' measurableSet_Ioo]
    exact measure_mono_null Set.inter_subset_left ((hD_count.image _).measure_zero volume)
  have hIoo_null : (U : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [hU_meas, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self,
      measure_empty]
  have hae_conv : ∀ᵐ u ∂(U : Measure ℝ), Tendsto (fun n ↦ f n u) atTop (𝓝 (f₀ u)) := by
    have hcompl : ∀ᵐ u ∂(U : Measure ℝ), u ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∉ E := by
      rw [ae_iff]
      have hsub : {u : ℝ | ¬ (u ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∉ E)} ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ ∪ E := by
        intro u hu; simp only [not_and, not_not, Set.mem_ofPred_eq] at hu
        by_cases h01 : u ∈ Set.Ioo (0 : ℝ) 1
        · exact Or.inr (hu h01)
        · exact Or.inl h01
      exact measure_mono_null hsub (measure_union_null hIoo_null hE_null)
    filter_upwards [hcompl] with u ⟨⟨hu0, hu1⟩, huE⟩
    let v : ℝ := t + (1 - t) * u
    have hv0 : 0 < v := by dsimp [v]; positivity
    have hv1 : v < 1 := by dsimp [v]; nlinarith
    have hv_cont : ContinuousWithinAt (ν₀ : Measure ℝ).quantile (Set.Ioo 0 1) v := by
      by_contra hnc
      exact huE ⟨v, ⟨⟨hv0, hv1⟩, hnc⟩, by dsimp [v]; field_simp [h1t.ne']; ring⟩
    have hq_tendsto : Tendsto
        (fun n : ℕ ↦
          if h : l n < n then
            (r n).1 ⟨min (n - l n - 1) (Nat.floor (((n - l n : ℕ) : ℝ) * u)) + l n, by omega⟩
          else 0)
        atTop (𝓝 ((ν₀ : Measure ℝ).quantile v)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      rw [Metric.continuousWithinAt_iff] at hv_cont
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hv_cont (η / 2) (half_pos hη)
      set ε : ℝ := min (δ₁ / 2) (min (η / 2) (min (v / 2) ((1 - v) / 2)))
      have hε_pos : 0 < ε := lt_min (half_pos hδ₁_pos)
        (lt_min (half_pos hη) (lt_min (half_pos hv0) (half_pos (by linarith))))
      have hε_lt_δ₁ : ε < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
      have hε_le_η : ε / 2 ≤ η / 2 := by
        have : ε ≤ η / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
      have hε_le_v : ε ≤ v / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hε_le_1v : ε ≤ (1 - v) / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hv_sub_mem : v - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hv_add_mem : v + ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hq_lo_bound :
          (ν₀ : Measure ℝ).quantile v - η / 2 < (ν₀ : Measure ℝ).quantile (v - ε) := by
        have hd_in : dist (v - ε) v < δ₁ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]; exact hε_lt_δ₁
        have hd_out := hδ₁ hv_sub_mem hd_in
        rw [Real.dist_eq, abs_lt] at hd_out; linarith [hd_out.1]
      have hq_hi_bound :
          (ν₀ : Measure ℝ).quantile (v + ε) < (ν₀ : Measure ℝ).quantile v + η / 2 := by
        have hd_in : dist (v + ε) v < δ₁ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]; exact hε_lt_δ₁
        have hd_out := hδ₁ hv_add_mem hd_in
        rw [Real.dist_eq, abs_lt] at hd_out; linarith [hd_out.2]
      have hev_n : ∀ᶠ n : ℕ in atTop,
          (3 : ℝ) / t < (n : ℝ) ∧ 3 / (n : ℝ) ≤ ε / 2 ∧
            levyDist (empR n : Measure ℝ) (ν₀ : Measure ℝ) < ε / 2 := by
        filter_upwards [eventually_gt_atTop (Nat.ceil (3 / t) + Nat.ceil (6 / ε) + 3),
          hlevy_shift.eventually (Metric.ball_mem_nhds 0 (half_pos hε_pos))] with n hn_gt hn_levy
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hgt1 : (3 : ℝ) / t < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (3 / t))
          (by exact_mod_cast (by omega : Nat.ceil (3 / t) < n))
        have hgt2 : 3 / (n : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hn_pos]
          have hceil : 6 / ε < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (6 / ε))
            (by exact_mod_cast (by omega : Nat.ceil (6 / ε) < n))
          have h6 : 6 < ε * (n : ℝ) := (div_lt_iff₀' hε_pos).mp hceil; linarith
        have hlevy_lt : levyDist (empR n : Measure ℝ) (ν₀ : Measure ℝ) < ε / 2 := by
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (levyDist_nonneg _ _)] at hn_levy
        exact ⟨hgt1, hgt2, hlevy_lt⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hl_lo.and (hl_hi.and (hln.and hev_n)))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN n hn
      have hln_lt : l n < n := by omega
      split_ifs
      have hn_pos : 0 < n := by omega
      let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have hempR_eq : (empR n : Measure ℝ) =
          (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ) := by
        dsimp [empR]; split_ifs; rfl
      rw [hempR_eq] at h6
      let m' : ℕ := n - l n
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_lt : Nat.floor ((m' : ℝ) * u) < m' := by
        rw [Nat.floor_lt (by positivity)]; nlinarith
      have hmin_eq : min (m' - 1) (Nat.floor ((m' : ℝ) * u)) = Nat.floor ((m' : ℝ) * u) := by omega
      let k : Fin n := ⟨min (m' - 1) (Nat.floor ((m' : ℝ) * u)) + l n, by omega⟩
      have hk_val : k.val + 1 = l n + 1 + Nat.floor ((m' : ℝ) * u) := by dsimp [k]; omega
      have hq_eq : (r n).1 k =
          (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ).quantile
            (((l n + 1 + Nat.floor ((m' : ℝ) * u) : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← hk_val]
        exact (quantile_empiricalMeasureOfFintype_posOrderedTuple hn_pos (r n) k).symm
      obtain ⟨hidx_pos, hidx_lo, hidx_hi⟩ :=
        index_ratio_bounds_of_mem_Ioo ht0 ht1 hu0 hu1 h1 h2 h3 h4
      rw [min_eq_right (by linarith)] at hidx_hi
      let αₙ : ℝ := ((l n + 1 + Nat.floor ((m' : ℝ) * u) : ℕ) : ℝ) / (n : ℝ)
      have hαₙ_lo : 0 < αₙ := lt_of_lt_of_le hidx_pos hidx_lo
      have hαₙ_hi : αₙ < 1 := lt_of_le_of_lt hidx_hi (by linarith)
      have hmono_lo : (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ).quantile
          (v - ε / 2) ≤
          (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ).quantile αₙ :=
        Measure.monotoneOn_quantile _ ⟨by linarith, by linarith⟩ ⟨hαₙ_lo, hαₙ_hi⟩ (by linarith)
      have hmono_hi : (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ).quantile
          αₙ ≤ (TauCeti.Probability.empiricalMeasureOfFintype (r n).1 : Measure ℝ).quantile
            (v + ε / 2) :=
        Measure.monotoneOn_quantile _ ⟨hαₙ_lo, hαₙ_hi⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hlevy_lo := quantile_le_quantile_add_of_levyDist_lt h6
        (α := v - ε) (δ := ε / 2) (by linarith) (by linarith)
      have hlevy_hi := quantile_sub_le_quantile_add_of_levyDist_lt h6
        (α := v + ε) (δ := ε / 2) (by linarith) (by linarith)
      have hsub_add : v - ε + ε / 2 = v - ε / 2 := by ring
      have hadd_sub : v + ε - ε / 2 = v + ε / 2 := by ring
      rw [hsub_add] at hlevy_lo; rw [hadd_sub] at hlevy_hi
      change dist ((r n).1 k) ((ν₀ : Measure ℝ).quantile v) < η
      rw [hq_eq, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hcoeff_tendsto : Tendsto (fun n : ℕ ↦
        let m' : ℕ := n - l n; let j : ℕ := min (m' - 1) (Nat.floor ((m' : ℝ) * u))
        (j : ℝ) / ((j : ℝ) + (n : ℝ) * t)) atTop (𝓝 (1 - t / v)) := by
      have hj_div_n : Tendsto (fun n : ℕ ↦
          let m' : ℕ := n - l n; let j : ℕ := min (m' - 1) (Nat.floor ((m' : ℝ) * u))
          (j : ℝ) / (n : ℝ)) atTop (𝓝 ((1 - t) * u)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hl_lo.and (hl_hi.and hln))
        refine ⟨max N (Nat.ceil (3 / ε) + 3), fun n hn ↦ ?_⟩
        obtain ⟨h1, h2, h3⟩ := hN n (le_of_max_le_left hn)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr
          (lt_of_lt_of_le (by omega : 0 < Nat.ceil (3 / ε) + 3) (le_of_max_le_right hn))
        let m' : ℕ := n - l n
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
        have hj_lt : Nat.floor ((m' : ℝ) * u) < m' := by
          rw [Nat.floor_lt (by positivity)]; nlinarith
        have hmin_eq : min (m' - 1) (Nat.floor ((m' : ℝ) * u)) = Nat.floor ((m' : ℝ) * u) := by
          omega
        dsimp only; rw [hmin_eq]
        have hj_le : (Nat.floor (((n - l n : ℕ) : ℝ) * u) : ℝ) ≤ ((n - l n : ℕ) : ℝ) * u :=
          Nat.floor_le (by positivity)
        have hj_gt : ((n - l n : ℕ) : ℝ) * u - 1 < (Nat.floor (((n - l n : ℕ) : ℝ) * u) : ℝ) := by
          have := Nat.lt_floor_add_one (((n - l n : ℕ) : ℝ) * u); linarith
        have h3_lt : 3 < ε * (n : ℝ) := by
          have hceil : 3 / ε < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (3 / ε))
            (by exact_mod_cast lt_of_lt_of_le (by omega) (le_of_max_le_right hn))
          exact (div_lt_iff₀' hε).mp hceil
        have hsub_cast : (((n - l n : ℕ) : ℝ)) = (n : ℝ) - (l n : ℝ) := Nat.cast_sub (by omega)
        rw [hsub_cast] at hj_le hj_gt
        have hfl_eq : (Nat.floor ((m' : ℝ) * u) : ℝ) =
            (Nat.floor (((n - l n : ℕ) : ℝ) * u) : ℝ) := rfl
        have hlu_hi : (l n : ℝ) * u ≤ (n : ℝ) * t * u + 1 := by
          have hmul := mul_le_mul_of_nonneg_right h2 hu0.le
          linarith [show ((n : ℝ) * t + 1) * u = (n : ℝ) * t * u + u by ring]
        have hlu_lo : (n : ℝ) * t * u - 1 ≤ (l n : ℝ) * u := by
          have hmul := mul_le_mul_of_nonneg_right h1 hu0.le
          linarith [show ((n : ℝ) * t - 1) * u = (n : ℝ) * t * u - u by ring]
        have hexp1 : ((n : ℝ) - (l n : ℝ)) * u = (n : ℝ) * u - (l n : ℝ) * u := by ring
        have hexp2 : (-ε + (1 - t) * u) * (n : ℝ) =
            (n : ℝ) * u - (n : ℝ) * t * u - ε * (n : ℝ) := by ring
        have hexp3 : (ε + (1 - t) * u) * (n : ℝ) =
            (n : ℝ) * u - (n : ℝ) * t * u + ε * (n : ℝ) := by ring
        rw [hfl_eq, hsub_cast, Real.dist_eq, abs_lt]; constructor
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn_pos]; linarith
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]; linarith
      have hden_tendsto : Tendsto (fun n : ℕ ↦
          (let m' : ℕ := n - l n; let j : ℕ := min (m' - 1) (Nat.floor ((m' : ℝ) * u))
           (j : ℝ) / (n : ℝ)) + t) atTop (𝓝 v) := by
        have hv_eq : (1 - t) * u + t = v := by dsimp [v]; ring
        rw [← hv_eq]; exact hj_div_n.add tendsto_const_nhds
      have hquot := hj_div_n.div hden_tendsto hv0.ne'
      have hlim_val : ((1 - t) * u) / v = 1 - t / v := by dsimp [v]; field_simp [hv0.ne']; ring
      rw [hlim_val] at hquot; refine hquot.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn0
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      set j : ℕ := min (n - l n - 1) (Nat.floor (((n - l n : ℕ) : ℝ) * u))
      have hden_ne : (j : ℝ) + (n : ℝ) * t ≠ 0 := by positivity
      have hden_div_ne : (j : ℝ) / (n : ℝ) + t ≠ 0 := by positivity
      change ((j : ℝ) / (n : ℝ)) / ((j : ℝ) / (n : ℝ) + t) = (j : ℝ) / ((j : ℝ) + (n : ℝ) * t)
      field_simp [hn_ne, hden_ne, hden_div_ne]
    refine (hcoeff_tendsto.mul hq_tendsto).congr' ?_
    filter_upwards [hln] with n hn_ln; have hln_lt : l n < n := by omega
    dsimp [f]; split_ifs; rw [radialStepMap_def]
  have hmap_tendsto : Tendsto (fun n : ℕ ↦ U.map (f n)) atTop (𝓝 (U.map f₀)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    have hint_n : ∀ n : ℕ, ∫ x, g x ∂((U.map (f n)) : Measure ℝ) =
        ∫ u, g (f n u) ∂(U : Measure ℝ) := fun n ↦ by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map (hf_meas n).aemeasurable g.continuous.aestronglyMeasurable
    have hint_0 : ∫ x, g x ∂((U.map f₀) : Measure ℝ) = ∫ u, g (f₀ u) ∂(U : Measure ℝ) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map hf₀_meas.aemeasurable g.continuous.aestronglyMeasurable
    simp_rw [hint_n, hint_0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
      (fun n ↦ (g.continuous.measurable.comp (hf_meas n)).aestronglyMeasurable)
      (integrable_const ‖g‖)
      (fun n ↦ Filter.Eventually.of_forall fun u ↦ g.norm_coe_le_norm (f n u)) ?_
    filter_upwards [hae_conv] with u hu; exact (g.continuous.tendsto (f₀ u)).comp hu
  rw [hlim_eq]; refine hmap_tendsto.congr' ?_
  filter_upwards [hln] with n hn_ln
  have hln_lt : l n < n := by omega
  have hfn_eq : f n = radialStepMap (r n) (l n) hln_lt t := by
    funext u; dsimp [f]; split_ifs; rfl
  rw [hfn_eq]; split_ifs
  exact (radialApproxMeasure_eq_map_unifInterval (r n) (l n) hln_lt t).symm

end RadialWeakConvergence

/-! ### Lévy–Prokhorov perturbation bounds and angular discretization (lines 851–900) -/

section LevyProkhorovApproximation

/-- Finite-family Lévy–Prokhorov perturbation bound: if two finite point clouds `x, y : κ → Ω`
satisfy `dist (x i) (y i) ≤ δ` outside a bad set of proportion `≤ η`, then
`levyProkhorovDist (empiricalMeasureOfFintype x) (empiricalMeasureOfFintype y) ≤ max δ η`. -/
theorem levyProkhorovDist_empiricalMeasureOfFintype_le
    {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {κ : Type*} [Fintype κ] [Nonempty κ] (x y : κ → Ω) {δ η : ℝ}
    (hδ : 0 ≤ δ)
    (hbad : (((Finset.univ.filter (fun i : κ ↦ δ < dist (x i) (y i))).card : ℝ) /
      (Fintype.card κ : ℝ)) ≤ η) :
    levyProkhorovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure Ω)
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure Ω) ≤ max δ η := by
  have hd0 : 0 ≤ max δ η := le_max_of_le_left hδ
  refine levyProkhorovDist_le_of_forall_le _ _ hd0 fun ε B hε hB ↦ ?_
  have hδε : δ < ε := lt_of_le_of_lt (le_max_left δ η) hε
  have hηε : η < ε := lt_of_le_of_lt (le_max_right δ η) hε
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hB,
    TauCeti.Probability.empiricalMeasureOfFintype_apply Metric.isOpen_thickening.measurableSet]
  let N : ℕ := Fintype.card κ
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let bad : Finset κ := Finset.univ.filter (fun i : κ ↦ δ < dist (x i) (y i))
  have hsum_card : ∀ (z : κ → Ω) (S : Set Ω) [DecidablePred (· ∈ S)],
      (∑ i : κ, S.indicator (1 : Ω → ℝ≥0∞) (z i)) =
        ((Finset.univ.filter (fun i : κ ↦ z i ∈ S)).card : ℝ≥0∞) := by
    intro z S _; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hp : z i ∈ S <;> simp [hp]
  classical
  have hsub : Finset.univ.filter (fun i : κ ↦ x i ∈ B) ⊆
      Finset.univ.filter (fun i : κ ↦ y i ∈ Metric.thickening ε B) ∪ bad := by
    intro i hi; rw [Finset.mem_union]
    by_cases hdist : δ < dist (x i) (y i)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdist⟩)
    · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        Metric.mem_thickening_iff.mpr ⟨x i, (Finset.mem_filter.mp hi).2, ?_⟩⟩
      rw [dist_comm]; exact lt_of_le_of_lt (not_lt.mp hdist) hδε
  have hcard_le : (Finset.univ.filter (fun i : κ ↦ x i ∈ B)).card ≤
      (Finset.univ.filter (fun i : κ ↦ y i ∈ Metric.thickening ε B)).card + bad.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hbad_le : ((N : ℕ) : ℝ≥0∞)⁻¹ * (bad.card : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hN_real_pos, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (hbad.trans hηε.le)
  rw [hsum_card x B, hsum_card y (Metric.thickening ε B)]
  calc ((N : ℕ) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (fun i : κ ↦ x i ∈ B)).card : ℝ≥0∞)
      ≤ ((N : ℕ) : ℝ≥0∞)⁻¹ * (((Finset.univ.filter
          (fun i : κ ↦ y i ∈ Metric.thickening ε B)).card + bad.card : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((N : ℕ) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter
          (fun i : κ ↦ y i ∈ Metric.thickening ε B)).card : ℝ≥0∞) +
        ((N : ℕ) : ℝ≥0∞)⁻¹ * (bad.card : ℝ≥0∞) := by rw [Nat.cast_add, mul_add]
    _ ≤ ((N : ℕ) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter
          (fun i : κ ↦ y i ∈ Metric.thickening ε B)).card : ℝ≥0∞) + ENNReal.ofReal ε := by gcongr

/-- Dropping the `q` zero roots from `Sum.elim (fun _ : Fin q ↦ 0) f` moves the empirical
measure by at most `q / (q + Fintype.card κ)` in `levyProkhorovDist`
(lines 892–900 of `Dynamicsofrootsets.tex`). -/
theorem levyProkhorovDist_drop_zero_roots_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (q : ℕ) (f : κ → ℂ) :
    levyProkhorovDist
      (TauCeti.Probability.empiricalMeasureOfFintype
        (Sum.elim (fun _ : Fin q ↦ (0 : ℂ)) f) : Measure ℂ)
      (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℂ) ≤
      (q : ℝ) / ((q + Fintype.card κ : ℕ) : ℝ) := by
  classical
  let M : ℕ := Fintype.card κ; let δ : ℝ := (q : ℝ) / ((q + M : ℕ) : ℝ)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqM_real_pos : (0 : ℝ) < ((q + M : ℕ) : ℝ) := by positivity
  have hδ_nonneg : 0 ≤ δ := by positivity
  refine levyProkhorovDist_le_of_forall_le _ _ hδ_nonneg fun ε B hε hB ↦ ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hB,
    TauCeti.Probability.empiricalMeasureOfFintype_apply Metric.isOpen_thickening.measurableSet,
    Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type]
  let S : ℕ := (Finset.univ.filter (fun p : κ ↦ f p ∈ B)).card
  have hS_le_M : S ≤ M := (Finset.card_filter_le _ _).trans (by simp [M])
  have hS_eq : (∑ p : κ, B.indicator (1 : ℂ → ℝ≥0∞) (f p)) = (S : ℝ≥0∞) := by
    dsimp [S]; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; by_cases hp : f p ∈ B <;> simp [hp]
  have hS_le_thick :
      (S : ℝ≥0∞) ≤ ∑ p : κ, (Metric.thickening ε B).indicator (1 : ℂ → ℝ≥0∞) (f p) := by
    rw [← hS_eq]; refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp : f p ∈ B
    · simp [hp, Metric.self_subset_thickening (lt_of_le_of_lt hδ_nonneg hε) B hp]
    · simp [hp]
  have h0_le : (∑ _ : Fin q, B.indicator (1 : ℂ → ℝ≥0∞) 0) ≤ (q : ℝ≥0∞) := by
    refine (Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le'
      (f := (1 : ℂ → ℝ≥0∞)) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)).trans_eq ?_
    simp
  have hreal_ineq : ((q + S : ℕ) : ℝ) / ((q + M : ℕ) : ℝ) ≤ (S : ℝ) / (M : ℝ) + ε := by
    have hdiff : ((q + S : ℕ) : ℝ) / ((q + M : ℕ) : ℝ) - (S : ℝ) / (M : ℝ) ≤ δ := by
      dsimp [δ]; rw [div_sub_div _ _ hqM_real_pos.ne' hM_real_pos.ne',
        div_le_div_iff₀ (mul_pos hqM_real_pos hM_real_pos) hqM_real_pos]
      have hS_real : (S : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hS_le_M
      have hqM_nn : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) + (M : ℝ)) := by positivity
      push_cast; nlinarith
    linarith
  have henn_ineq : ((q + M : ℕ) : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) + (S : ℝ≥0∞)) ≤
      ((M : ℕ) : ℝ≥0∞)⁻¹ * (S : ℝ≥0∞) + ENNReal.ofReal ε := by
    rw [← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hqM_real_pos, ← ENNReal.ofReal_inv_of_pos hM_real_pos,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (lt_of_le_of_lt hδ_nonneg hε).le,
      inv_mul_eq_div, inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal hreal_ineq
  calc ((q + M : ℕ) : ℝ≥0∞)⁻¹ *
          ((∑ _ : Fin q, B.indicator (1 : ℂ → ℝ≥0∞) 0) +
            ∑ p : κ, B.indicator (1 : ℂ → ℝ≥0∞) (f p))
      ≤ ((q + M : ℕ) : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) + (S : ℝ≥0∞)) := by rw [hS_eq]; gcongr
    _ ≤ ((M : ℕ) : ℝ≥0∞)⁻¹ * (S : ℝ≥0∞) + ENNReal.ofReal ε := henn_ineq
    _ ≤ ((M : ℕ) : ℝ≥0∞)⁻¹ *
          (∑ p : κ, (Metric.thickening ε B).indicator (1 : ℂ → ℝ≥0∞) (f p)) +
          ENNReal.ofReal ε := by gcongr

private lemma norm_polarCoords_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (θ₁ θ₂ : ℝ) :
    ‖polarCoords (ρ, θ₁) - polarCoords (ρ, θ₂)‖ ≤ ρ * |θ₁ - θ₂| := by
  rw [polarCoords_def, polarCoords_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hρ]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have hfactor : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfactor, norm_mul, show ‖Complex.exp ((θ₂ : ℂ) * Complex.I)‖ = 1 by simp [mul_comm], mul_one]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₁ - θ₂))

/-- Angular discretization bound in `levyProkhorovDist`: replacing continuous uniform angles
`unifAngle` on `(0, 2π]` with the discrete uniform `m`-th roots of unity moves a radial
empirical measure by at most `max (2 * Real.pi * B_rad / m) η_tail`
(lines 882–891 of `Dynamicsofrootsets.tex`). -/
theorem levyProkhorovDist_polarDiscrete_polarProduct_le
    {N m : ℕ} [Nonempty (Fin N)] [Nonempty (Fin m)] (hm : 1 ≤ m)
    {sHat : Fin N → ℝ} (hs_nonneg : ∀ j : Fin N, 0 ≤ sHat j)
    {B_rad η_tail : ℝ} (hB_pos : 0 < B_rad)
    (htail :
      (((Finset.univ.filter (fun j : Fin N ↦ B_rad < sHat j)).card : ℝ) / (N : ℝ)) ≤ η_tail) :
    levyProkhorovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun p : Fin N × Fin m ↦
        (sHat p.1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m : ℂ))) : Measure ℂ)
      (polarProductMeasure (TauCeti.Probability.empiricalMeasureOfFintype sHat) : Measure ℂ) ≤
      max (2 * Real.pi * B_rad / (m : ℝ)) η_tail := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hN_pos : 0 < N := Fin.pos (Classical.arbitrary (Fin N))
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ_ang : ℝ := 2 * Real.pi * B_rad / (m : ℝ)
  have hδ_nonneg : 0 ≤ δ_ang := by positivity
  let d₀ : ℝ := max δ_ang η_tail
  have hd₀_nonneg : 0 ≤ d₀ := le_max_of_le_left hδ_nonneg
  let disc : Fin N × Fin m → ℂ := fun p ↦
    (sHat p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m : ℂ))
  have hdisc_polar : ∀ p : Fin N × Fin m,
      disc p = polarCoords (sHat p.1, 2 * Real.pi * (p.2.val : ℝ) / (m : ℝ)) := fun p ↦ by
    dsimp [disc]; rw [polarCoords_def]; congr 2; push_cast; ring
  let J : Fin m → Set ℝ := fun k ↦
    Set.Ioc (2 * Real.pi * (k.val : ℝ) / (m : ℝ)) (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (m : ℝ))
  have hJ_meas : ∀ k : Fin m, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioc
  have hJ_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (J k₁) (J k₂)) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro θ h1 h2
    have hstep : ∀ {a b : Fin m}, a.val + 1 ≤ b.val →
        2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 2 * Real.pi * (b.val : ℝ) / (m : ℝ) := by
      intro a b hab; rw [div_le_div_iff_of_pos_right hm_real_pos]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) Real.two_pi_pos.le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [h1.2, h2.1, hstep (by omega : k₁.val + 1 ≤ k₂.val)]
    · linarith [h2.2, h1.1, hstep (by omega : k₂.val + 1 ≤ k₁.val)]
  have hJ_union : (⋃ k : Fin m, J k) = Set.Ioc 0 (2 * Real.pi) := by
    ext θ; simp only [Set.mem_iUnion, J, Set.mem_Ioc]
    refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨lt_of_le_of_lt (by positivity) h1, ?_⟩, fun ⟨h0, h2pi⟩ ↦ ?_⟩
    · rw [le_div_iff₀ hm_real_pos] at h2
      have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by have := k.isLt; omega : k.val + 1 ≤ m)
      nlinarith [Real.two_pi_pos]
    · let q_val : ℝ := θ * (m : ℝ) / (2 * Real.pi)
      have hq_pos : 0 < q_val := div_pos (mul_pos h0 hm_real_pos) Real.two_pi_pos
      have hq_le : q_val ≤ (m : ℝ) := by
        dsimp [q_val]; rw [div_le_iff₀ Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
      let c : ℕ := Nat.ceil q_val
      have hc_pos : 0 < c := Nat.ceil_pos.mpr hq_pos; have hc_le : c ≤ m := Nat.ceil_le.mpr hq_le
      refine ⟨⟨c - 1, by omega⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ hm_real_pos, Nat.cast_sub (by omega), Nat.cast_one]
        have hceil_lt : (c : ℝ) - 1 < q_val := by
          have := Nat.ceil_lt_add_one hq_pos.le; dsimp [c]; linarith
        dsimp [q_val] at hceil_lt; linarith [(lt_div_iff₀ Real.two_pi_pos).mp hceil_lt]
      · rw [le_div_iff₀ hm_real_pos, show ((c - 1 + 1 : ℕ) : ℝ) = (c : ℝ) by congr 1; omega]
        have hceil_ge : q_val ≤ (c : ℝ) := Nat.le_ceil q_val
        dsimp [q_val] at hceil_ge; linarith [(div_le_iff₀ Real.two_pi_pos).mp hceil_ge]
  have hJ_unif : ∀ k : Fin m,
      TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) (J k) = ((m : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k; rw [TauCeti.Probability.uniformMeasure_apply, sub_zero,
      Set.inter_eq_left.mpr (by rw [← hJ_union]; exact Set.subset_iUnion J k), Real.volume_Ioc]
    have hlen : 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (m : ℝ) -
        2 * Real.pi * (k.val : ℝ) / (m : ℝ) = 2 * Real.pi / (m : ℝ) := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one]; ring
    rw [hlen, ENNReal.ofReal_div_of_pos hm_real_pos, ENNReal.ofReal_natCast, div_eq_mul_inv,
      ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hpolar_expand : ∀ (S : Set ℂ) (hS : MeasurableSet S),
      (polarProductMeasure (TauCeti.Probability.empiricalMeasureOfFintype sHat) : Measure ℂ) S =
        ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin N, ∑ k : Fin m,
          TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
            (J k ∩ (fun θ : ℝ ↦ polarCoords (sHat j, θ)) ⁻¹' S) := by
    intro S hS
    have hunif_coe : (unifAngle : Measure ℝ) =
        TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := unifAngle_def ▸ rfl
    rw [polarProductMeasure_def, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod, hunif_coe,
      Measure.map_apply continuous_polarCoords.measurable hS,
      Measure.prod_apply (continuous_polarCoords.measurable hS),
      TauCeti.Probability.lintegral_empiricalMeasureOfFintype
        (measurable_measure_prodMk_left (continuous_polarCoords.measurable hS)), Fintype.card_fin]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hunif_restrict : TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) =
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).restrict
          (Set.Ioc 0 (2 * Real.pi)) := by
      rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_smul,
        Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
    have hpre_meas : MeasurableSet (Prod.mk (sHat j) ⁻¹' polarCoords ⁻¹' S) :=
      (continuous_polarCoords.comp (continuous_const.prodMk continuous_id)).measurable hS
    conv_lhs =>
      rw [hunif_restrict, Measure.restrict_apply hpre_meas, ← hJ_union, Set.inter_iUnion]
    rw [measure_iUnion (fun _ _ hab ↦ (hJ_disj hab).mono Set.inter_subset_right
      Set.inter_subset_right) (fun k ↦ hpre_meas.inter (hJ_meas k)), tsum_fintype]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Set.inter_comm]; rfl
  have hdist_Jk : ∀ (j : Fin N) (k : Fin m) {θ : ℝ}, θ ∈ J k →
      dist (polarCoords (sHat j, θ)) (disc (j, k)) ≤ sHat j * (2 * Real.pi / (m : ℝ)) := by
    intro j k θ hθ; rw [hdisc_polar (j, k), dist_eq_norm]
    refine (norm_polarCoords_sub_le (hs_nonneg j) θ _).trans
      (mul_le_mul_of_nonneg_left ?_ (hs_nonneg j))
    rw [abs_le]
    have hstep : 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (m : ℝ) -
        2 * Real.pi * (k.val : ℝ) / (m : ℝ) = 2 * Real.pi / (m : ℝ) := by
      rw [← sub_div, Nat.cast_add, Nat.cast_one]; ring
    constructor <;> linarith [hθ.1, hθ.2, show 0 ≤ 2 * Real.pi / (m : ℝ) by positivity]
  let badJ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ B_rad < sHat j)
  change levyProkhorovDist _ _ ≤ d₀
  refine levyProkhorovDist_le_of_forall_le _ _ hd₀_nonneg fun ε B hε hB ↦ ?_
  have hδε : δ_ang < ε := lt_of_le_of_lt (le_max_left _ _) hε
  have hηε : η_tail < ε := lt_of_le_of_lt (le_max_right _ _) hε
  have hbad_enn : ((N : ℕ) : ℝ≥0∞)⁻¹ * (badJ.card : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hN_real_pos, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (htail.trans hηε.le)
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hB,
    hpolar_expand (Metric.thickening ε B) Metric.isOpen_thickening.measurableSet,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hN_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top N)),
    Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  let termPol : Fin N → ℝ≥0∞ := fun j ↦ ∑ k : Fin m,
    TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
      (J k ∩ (fun θ : ℝ ↦ polarCoords (sHat j, θ)) ⁻¹' Metric.thickening ε B)
  have hrow_le : ∑ j : Fin N,
      ((m : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin m, B.indicator (1 : ℂ → ℝ≥0∞) (disc (j, k)) ≤
      (badJ.card : ℝ≥0∞) + ∑ j : Fin N, termPol j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ B_rad < sHat j)]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
      have hsum1 : (∑ k : Fin m, B.indicator (1 : ℂ → ℝ≥0∞) (disc (j, k))) ≤ (m : ℝ≥0∞) := by
        refine (Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le'
          (f := (1 : ℂ → ℝ≥0∞)) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)).trans_eq ?_
        simp
      calc ((m : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin m, B.indicator (1 : ℂ → ℝ≥0∞) (disc (j, k))
          ≤ ((m : ℕ) : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞) := mul_le_mul_of_nonneg_left hsum1 zero_le
        _ = 1 := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m)
    · refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ zero_le))
      have hj_le : sHat j ≤ B_rad := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hdisc_mem : disc (j, k) ∈ B
      · rw [Set.indicator_of_mem hdisc_mem, Pi.one_apply, mul_one]
        have hJk_sub : J k ⊆ (fun θ : ℝ ↦ polarCoords (sHat j, θ)) ⁻¹' Metric.thickening ε B := by
          intro θ hθ; refine Metric.mem_thickening_iff.mpr ⟨disc (j, k), hdisc_mem, ?_⟩
          have hd := (hdist_Jk j k hθ).trans (mul_le_mul_of_nonneg_right hj_le (by positivity))
          have hd_eq : B_rad * (2 * Real.pi / (m : ℝ)) = δ_ang := by dsimp [δ_ang]; ring
          linarith
        rw [Set.inter_eq_left.mpr hJk_sub, hJ_unif k]
      · rw [Set.indicator_of_notMem hdisc_mem, mul_zero]; exact zero_le
  calc ((N : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j : Fin N, ((m : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin m, B.indicator (1 : ℂ → ℝ≥0∞) (disc (j, k))
      ≤ ((N : ℕ) : ℝ≥0∞)⁻¹ * ((badJ.card : ℝ≥0∞) + ∑ j : Fin N, termPol j) := by gcongr
    _ = ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin N, termPol j +
          ((N : ℕ) : ℝ≥0∞)⁻¹ * (badJ.card : ℝ≥0∞) := by rw [mul_add, add_comm]
    _ ≤ ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin N, termPol j + ENNReal.ofReal ε := by gcongr

end LevyProkhorovApproximation

end Papers.arxiv_2506_06263
