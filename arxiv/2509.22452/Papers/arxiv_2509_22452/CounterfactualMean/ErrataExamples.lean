module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.CounterfactualMean.StrictOverlapModel

/-!
# Compiling Counterexamples for Compiled-Source Typographical Discrepancies

This module constructs an explicit probability law `cfErratumMeasure ∈ cfStrictOverlapModel` and
proves formal counterexamples refuting two minor typographical discrepancies in the compiled
source (`augmented_note_v6.tex`, `arXiv:2509.22452v2`).

## Main declarations

- `Papers.arxiv_2509_22452.cfErratumWeight`, `Papers.arxiv_2509_22452.cfErratumMeasure`:
  explicit probability law in `cfStrictOverlapModel` over `Bool × Bool × ℝ`.
- `Papers.arxiv_2509_22452.erratum1_integral_m₁_nuisanceB_ne_counterfactualMeanParam`: disproof of
  the Section 2, item 1, line 140 formula `E_P{m_1(O, b_P)} + E_P(S_0)` (`2 ≠ 5 / 4`).
- `Papers.arxiv_2509_22452.erratum2_wrong_nuisanceB_depends_on_outcome`,
  `Papers.arxiv_2509_22452.erratum2_integral_wrong_nuisanceB_ne_counterfactualMeanParam`:
  disproofs of the Section 3, line 220 formula `b_P(Z) = A Y / P(A = 1 | L)` (`0 ≠ 2` across
  shared `Z` and `9 / 4 ≠ 5 / 4` upon integration in `m_2`).

## Source correspondence & notes

Source: `augmented_note_v6.tex`, Section 2 (line 140) and
Section 3 (line 220); see `Papers/arxiv_2509_22452/README.md` (`## Formalization Notes`).

- Section 2, item 1, line 140 (`arXiv:2509.22452v2`): writes `E_P{m_1(O, b_P)} + E_P(S_0)` instead
  of `E_P{m_1(O, a_P)} + E_P(S_0)`. Refuted in
  `erratum1_integral_m₁_nuisanceB_ne_counterfactualMeanParam`.
- Section 3, line 220 (`arXiv:2509.22452v2`): writes `b_P(Z) = A Y / P(A = 1 | L)` instead of
  `b_P(Z) = A / P(A = 1 | L)`. Refuted in `erratum2_wrong_nuisanceB_depends_on_outcome` and
  `erratum2_integral_wrong_nuisanceB_ne_counterfactualMeanParam`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2509_22452

section ErrataCounterexamples

/-- Atom weights defining `cfErratumMeasure` on `cfRefAtoms`. -/
noncomputable def cfErratumWeight (x : Bool × Bool × ℝ) : ℝ :=
  if x.2.1 then (if x.2.2 = 2 then 1 / 8 else 1 / 16)
  else (if x.2.2 = 0 then 1 / 8 else 1 / 16)

private lemma cfErratumWeight_pos (x : Bool × Bool × ℝ) : 0 < cfErratumWeight x := by
  dsimp [cfErratumWeight]; split_ifs <;> norm_num

private lemma sum_cfRefAtoms (f : Bool × Bool × ℝ → ℝ) :
    ∑ x ∈ cfRefAtoms, f x =
      (f (true, true, 0) + f (true, true, 1) + f (true, true, 2)) +
      (f (true, false, 0) + f (true, false, 1) + f (true, false, 2)) +
      (f (false, true, 0) + f (false, true, 1) + f (false, true, 2)) +
      (f (false, false, 0) + f (false, false, 1) + f (false, false, 2)) := by
  have htf : (true : Bool) ≠ false := by decide
  rw [cfRefAtoms_def, Finset.sum_product, Finset.sum_pair htf]
  simp only [Finset.sum_product, Finset.sum_pair htf,
    Finset.sum_insert (by norm_num : (0 : ℝ) ∉ ({1, 2} : Finset ℝ)),
    Finset.sum_insert (by norm_num : (1 : ℝ) ∉ ({2} : Finset ℝ)), Finset.sum_singleton]
  ring

/-- Explicit probability measure in `cfStrictOverlapModel` witnessing both compiled-source
typographical errata in Sections 2 and 3. -/
noncomputable def cfErratumMeasure : Measure (Bool × Bool × ℝ) :=
  ∑ x ∈ cfRefAtoms, ENNReal.ofReal (cfErratumWeight x) • Measure.dirac x

private lemma cfErratumMeasure_real_singleton {x : Bool × Bool × ℝ} (hx : x ∈ cfRefAtoms) :
    cfErratumMeasure.real {x} = cfErratumWeight x := by
  classical
  rw [measureReal_def, cfErratumMeasure, finset_sum_measure_apply]
  have hsum : ∑ y ∈ cfRefAtoms, (ENNReal.ofReal (cfErratumWeight y) • Measure.dirac y) {x} =
      ∑ y ∈ cfRefAtoms, if y = x then ENNReal.ofReal (cfErratumWeight x) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y (measurableSet_singleton x),
      Set.indicator_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hne : y ∉ ({x} : Set (Bool × Bool × ℝ)) := hxy
      simp [hne, hxy]
  rw [hsum, Finset.sum_ite_eq' cfRefAtoms x]
  simp [hx, ENNReal.toReal_ofReal (cfErratumWeight_pos x).le]

private lemma cfErratumMeasure_mem_cfStrictOverlapModel :
    cfErratumMeasure ∈ cfStrictOverlapModel := by
  have huniv : cfErratumMeasure Set.univ = 1 := by
    rw [cfErratumMeasure, finset_sum_measure_apply]
    have hsum : ∑ x ∈ cfRefAtoms, (ENNReal.ofReal (cfErratumWeight x) • Measure.dirac x) Set.univ =
        ∑ x ∈ cfRefAtoms, ENNReal.ofReal (cfErratumWeight x) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (cfErratumWeight_pos x).le, sum_cfRefAtoms]
    norm_num [cfErratumWeight]
  have hprob : IsProbabilityMeasure cfErratumMeasure := ⟨huniv⟩
  have hac_ref : cfErratumMeasure ≪ cfRefMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [cfErratumMeasure, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx_dirac : Measure.dirac x s = 0 := by
      by_contra hne
      have hxs : x ∈ s := by
        by_contra hnot
        rw [Measure.dirac_apply' x hs, Set.indicator_of_notMem hnot] at hne; exact hne rfl
      have hle : cfRefMeasure {x} ≤ cfRefMeasure s :=
        measure_mono (Set.singleton_subset_iff.mpr hxs)
      rw [cfRefMeasure_singleton_of_mem hx, h0] at hle; exact not_le_of_gt zero_lt_one hle
    simp [hx_dirac]
  have href_ac : cfRefMeasure ≪ cfErratumMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [cfRefMeasure_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_contra hne
    have hxs : x ∈ s := by
      by_contra hnot
      rw [Measure.dirac_apply' x hs, Set.indicator_of_notMem hnot] at hne; exact hne rfl
    have hle := measure_mono (μ := cfErratumMeasure) (Set.singleton_subset_iff.mpr hxs)
    rw [h0, nonpos_iff_eq_zero] at hle
    have hreal : cfErratumMeasure.real {x} = 0 := by simp [measureReal_def, hle]
    rw [cfErratumMeasure_real_singleton hx] at hreal
    linarith [cfErratumWeight_pos x]
  refine ⟨hprob, hac_ref, href_ac, 1 / 4, by norm_num, fun l a ↦ ?_⟩
  have hs : MeasurableSet {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a} :=
    (measurable_fst (measurableSet_singleton l)).inter
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
  have hreal_str : cfErratumMeasure.real {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a} =
      ∫ o, ({o' : Bool × Bool × ℝ | o'.1 = l ∧ o'.2.1 = a}).indicator (fun _ ↦ (1 : ℝ)) o
        ∂cfErratumMeasure := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [hreal_str, integral_eq_sum_cfRefAtoms hac_ref]
  have hsimp : ∑ x ∈ cfRefAtoms, cfErratumMeasure.real {x} *
      ({o' : Bool × Bool × ℝ | o'.1 = l ∧ o'.2.1 = a}).indicator (fun _ ↦ (1 : ℝ)) x =
      ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = a then cfErratumWeight x else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [cfErratumMeasure_real_singleton hx]
      by_cases hcond : x.1 = l ∧ x.2.1 = a <;> simp [hcond]
  rw [hsimp, sum_cfRefAtoms]
  cases l <;> cases a <;> norm_num [cfErratumWeight]

private lemma cfPropensity_cfErratumMeasure (l : Bool) :
    cfPropensity cfErratumMeasure l = 1 / 2 := by
  have hmem := cfErratumMeasure_mem_cfStrictOverlapModel
  have : IsProbabilityMeasure cfErratumMeasure := hmem.1
  rw [cfPropensity_eq_atom_ratio hmem.2.1 hmem.2.2.1 l]
  have hnum : (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then cfErratumMeasure.real {x} else 0) =
      ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then cfErratumWeight x else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by split_ifs <;> simp [cfErratumMeasure_real_singleton hx]
  have hden : (∑ x ∈ cfRefAtoms, if x.1 = l then cfErratumMeasure.real {x} else 0) =
      ∑ x ∈ cfRefAtoms, if x.1 = l then cfErratumWeight x else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by split_ifs <;> simp [cfErratumMeasure_real_singleton hx]
  rw [hnum, hden, sum_cfRefAtoms, sum_cfRefAtoms]
  cases l <;> norm_num [cfErratumWeight]

private lemma counterfactualMeanParam_cfErratumMeasure :
    counterfactualMeanParam cfErratumMeasure = 5 / 4 := by
  have hmem := cfErratumMeasure_mem_cfStrictOverlapModel
  have : IsProbabilityMeasure cfErratumMeasure := hmem.1
  rw [counterfactualMeanParam_eq_atom_sum hmem.2.1 hmem.2.2.1, Fintype.sum_bool]
  have h1 : ∀ l : Bool,
      (∑ x ∈ cfRefAtoms, if x.1 = l then cfErratumMeasure.real {x} else 0) =
      ∑ x ∈ cfRefAtoms, if x.1 = l then cfErratumWeight x else 0 := fun l ↦
    Finset.sum_congr rfl fun x hx ↦ by split_ifs <;> simp [cfErratumMeasure_real_singleton hx]
  have h2 : ∀ l : Bool,
      (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then cfErratumMeasure.real {x} * x.2.2 else 0) =
      ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then cfErratumWeight x * x.2.2 else 0 := fun l ↦
    Finset.sum_congr rfl fun x hx ↦ by split_ifs <;> simp [cfErratumMeasure_real_singleton hx]
  have h3 : ∀ l : Bool,
      (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then cfErratumMeasure.real {x} else 0) =
      ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then cfErratumWeight x else 0 := fun l ↦
    Finset.sum_congr rfl fun x hx ↦ by split_ifs <;> simp [cfErratumMeasure_real_singleton hx]
  simp only [h1, h2, h3, sum_cfRefAtoms]; norm_num [cfErratumWeight]

/-- Disproof of the Section 2, item 1, line 140 typographical slip (`E_P{m_1(O, b_P)} + E_P(S_0)`):
on `cfErratumMeasure ∈ cfStrictOverlapModel`, `∫ m₁(O, b_P) dP = 2 ≠ 5 / 4 = χ(P)`. -/
theorem erratum1_integral_m₁_nuisanceB_ne_counterfactualMeanParam :
    cfErratumMeasure ∈ cfStrictOverlapModel ∧
      ∫ o, cfM₁ Bool (cfNuisanceB cfErratumMeasure) o ∂cfErratumMeasure ≠
        counterfactualMeanParam cfErratumMeasure := by
  have hmem := cfErratumMeasure_mem_cfStrictOverlapModel
  have : IsProbabilityMeasure cfErratumMeasure := hmem.1
  refine ⟨hmem, ?_⟩
  have h_const : (fun o : Bool × Bool × ℝ ↦ cfM₁ Bool (cfNuisanceB cfErratumMeasure) o) =
      fun _ ↦ (2 : ℝ) := by
    ext o; simp only [cfM₁_apply, cfNuisanceB_apply, ↓reduceIte, cfPropensity_cfErratumMeasure]
    norm_num
  rw [h_const, integral_const, probReal_univ, one_smul, counterfactualMeanParam_cfErratumMeasure]
  norm_num

/-- Disproof of the Section 3, line 220 typographical slip (`b_P(Z) = A Y / P(A = 1 | L)`):
on `cfErratumMeasure ∈ cfStrictOverlapModel`, the right-hand side takes distinct values (`0 ≠ 2`)
at two observations sharing the same covariate-treatment subvector `Z = (true, true)`. -/
theorem erratum2_wrong_nuisanceB_depends_on_outcome :
    cfErratumMeasure ∈ cfStrictOverlapModel ∧
      cfSubvector ((true, true, (0 : ℝ)) : Bool × Bool × ℝ) =
        cfSubvector ((true, true, (1 : ℝ)) : Bool × Bool × ℝ) ∧
      (if ((true, true, (0 : ℝ)) : Bool × Bool × ℝ).2.1 then (1 : ℝ) else 0) *
          ((true, true, (0 : ℝ)) : Bool × Bool × ℝ).2.2 /
          cfPropensity cfErratumMeasure ((true, true, (0 : ℝ)) : Bool × Bool × ℝ).1 ≠
        (if ((true, true, (1 : ℝ)) : Bool × Bool × ℝ).2.1 then (1 : ℝ) else 0) *
          ((true, true, (1 : ℝ)) : Bool × Bool × ℝ).2.2 /
          cfPropensity cfErratumMeasure ((true, true, (1 : ℝ)) : Bool × Bool × ℝ).1 := by
  refine ⟨cfErratumMeasure_mem_cfStrictOverlapModel, rfl, ?_⟩
  simp only [↓reduceIte, cfPropensity_cfErratumMeasure]; norm_num

/-- Substituting the Section 3, line 220 formula `A Y / P(A = 1 | L)` into `m₂(O, b) = b(Z) Y`
yields `9 / 4 ≠ 5 / 4 = χ(P)` on `cfErratumMeasure ∈ cfStrictOverlapModel`. -/
theorem erratum2_integral_wrong_nuisanceB_ne_counterfactualMeanParam :
    cfErratumMeasure ∈ cfStrictOverlapModel ∧
      ∫ o, ((if o.2.1 then (1 : ℝ) else 0) * o.2.2 /
          cfPropensity cfErratumMeasure o.1) * o.2.2 ∂cfErratumMeasure ≠
        counterfactualMeanParam cfErratumMeasure := by
  have hmem := cfErratumMeasure_mem_cfStrictOverlapModel
  have : IsProbabilityMeasure cfErratumMeasure := hmem.1
  refine ⟨hmem, ?_⟩
  rw [integral_eq_sum_cfRefAtoms hmem.2.1, counterfactualMeanParam_cfErratumMeasure]
  have hsimp : ∑ x ∈ cfRefAtoms, cfErratumMeasure.real {x} *
      (((if x.2.1 then (1 : ℝ) else 0) * x.2.2 / cfPropensity cfErratumMeasure x.1) * x.2.2) =
      ∑ x ∈ cfRefAtoms, cfErratumWeight x *
        (((if x.2.1 then (1 : ℝ) else 0) * x.2.2 / (1 / 2)) * x.2.2) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [cfErratumMeasure_real_singleton hx, cfPropensity_cfErratumMeasure]
  rw [hsimp, sum_cfRefAtoms]; norm_num [cfErratumWeight]

end ErrataCounterexamples

end Papers.arxiv_2509_22452
