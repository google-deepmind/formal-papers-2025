module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Optimality of Bundling Goods Beyond Finite Variance",
   arXiv:2510.04343 (v2), https://arxiv.org/abs/2510.04343v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04343.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Separate Posted-Pricing Lower Bounds, Binomial Sum Law, and Optimal Bundling Price

This module formalizes the separate posted-pricing lower bound and strict positivity of `OPT`,
the exact binomial distribution of the sum of i.i.d. two-point mean–MAD valuations
(`\eqref{eq:sum_Xi}`), and the asymptotically optimal bundling price sequence `p_m^*`
(`\eqref{def:price}`) from Section 2.2, Section 3.1, and Section 6.1 of van Eck, Kleer, and
van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.expectedRevenue_separatePostedMechanism_ge`: separate posted-pricing
  lower bound `m * p * (1 - d / (2 * (μ - p)))` for `0 < p < μ`.
- `Papers.arxiv_2510_04343.optRevenue_pos_of_mem_meanMadProd`: uniform positive lower bound
  `m * μ * (1 - √(d / (2 * μ))) ^ 2 ≤ optRevenue m P` for `P ∈ meanMadProdSet m μ d`.
- `Papers.arxiv_2510_04343.iidTwoPointProd_sum_eq_binomial`: exact binomial distribution
  `α ^ (m - k) * (1 - α) ^ k * choose m k` (`\eqref{eq:sum_Xi}`) for `∑ i, v i` under
  `iidTwoPointProd m μ d α`.
- `Papers.arxiv_2510_04343.epsStar`,
  `Papers.arxiv_2510_04343.optPriceStar`,
  `Papers.arxiv_2510_04343.epsStar_pos`,
  `Papers.arxiv_2510_04343.epsStar_le_half_one_sub`,
  `Papers.arxiv_2510_04343.epsStar_lt_one`,
  `Papers.arxiv_2510_04343.tendsto_epsStar`,
  `Papers.arxiv_2510_04343.optPriceStar_pos`,
  `Papers.arxiv_2510_04343.optPriceStar_lt`,
  `Papers.arxiv_2510_04343.tendsto_optPriceStar_div`: asymptotic bundling price sequence `p_m^*`
  and its regularity and convergence properties.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 2.2 (`\eqref{eq:sum_Xi}`): `iidTwoPointProd_sum_eq_binomial`.
  - Section 3.1: `epsStar`, `optPriceStar`.
  - Section 6.1: `expectedRevenue_separatePostedMechanism_ge`,
    `optRevenue_pos_of_mem_meanMadProd`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### Separate Posted-Pricing Benchmark and Binomial Sum Law -/

section BenchmarkAndBinomial

private lemma one_sub_hinge_le_indicator_Ici {μ p : ℝ} (hpμ : p < μ) (x : ℝ) :
    1 - ((μ - x) + |x - μ|) / (2 * (μ - p)) ≤
      Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x := by
  have hμp : 0 < μ - p := sub_pos.mpr hpμ
  by_cases hx : p ≤ x
  · rw [Set.indicator_of_mem hx, sub_le_self_iff]
    refine div_nonneg ?_ (by positivity)
    rcases le_total x μ with hxm | hmx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxm)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hmx)]
      linarith
  · push Not at hx
    rw [Set.indicator_of_notMem hx.not_ge]
    have hxμ : x - μ < 0 := sub_neg.mpr (hx.trans hpμ)
    rw [abs_of_neg hxμ, sub_nonpos, le_div_iff₀ (by positivity)]
    linarith

private lemma measureReal_Ici_ge_of_mem_meanMad {P : Measure ℝ} {μ d p : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d) (hpμ : p < μ) :
    1 - d / (2 * (μ - p)) ≤ P.real (Set.Ici p) := by
  rcases hP with ⟨hprob, hInt, _, hmean, hmad⟩
  have hint_sub : Integrable (fun x : ℝ ↦ μ - x) P := (integrable_const μ).sub hInt
  have hint_abs : Integrable (fun x : ℝ ↦ |x - μ|) P := (hInt.sub (integrable_const μ)).abs
  have hint_num : Integrable (fun x : ℝ ↦ (μ - x) + |x - μ|) P := hint_sub.add hint_abs
  have hint_lhs : Integrable (fun x : ℝ ↦ 1 - ((μ - x) + |x - μ|) / (2 * (μ - p))) P :=
    (integrable_const (1 : ℝ)).sub (hint_num.div_const _)
  have hint_rhs : Integrable (Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hint_num_val : ∫ x, ((μ - x) + |x - μ|) ∂P = d := by
    rw [integral_add hint_sub hint_abs,
      integral_sub (f := fun _ : ℝ ↦ μ) (g := fun x : ℝ ↦ x) (integrable_const μ) hInt,
      integral_const, probReal_univ, one_smul, hmean, sub_self, zero_add, hmad]
  rw [← integral_indicator_one measurableSet_Ici]
  calc
    1 - d / (2 * (μ - p))
        = (∫ _x, (1 : ℝ) ∂P) - (∫ x, ((μ - x) + |x - μ|) ∂P) / (2 * (μ - p)) := by
          rw [integral_const, probReal_univ, one_smul, hint_num_val]
    _ = ∫ x, (1 - ((μ - x) + |x - μ|) / (2 * (μ - p))) ∂P := by
          rw [integral_sub (f := fun _ : ℝ ↦ (1 : ℝ))
            (g := fun x : ℝ ↦ ((μ - x) + |x - μ|) / (2 * (μ - p)))
            (integrable_const (1 : ℝ)) (hint_num.div_const _), integral_div]
    _ ≤ ∫ x, Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) x ∂P :=
          integral_mono hint_lhs hint_rhs (one_sub_hinge_le_indicator_Ici hpμ)

private lemma expectedRevenue_separatePostedMechanism_eq {m : ℕ} {p : ℝ} (hp₀ : 0 ≤ p)
    (P : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    expectedRevenue (separatePostedMechanism m p) P =
      ∑ i : Fin m, p * (P i).real (Set.Ici p) := by
  classical
  have hpay : (fun v : Fin m → ℝ ↦ (separatePostedMechanism m p).pay v) =
      fun v : Fin m → ℝ ↦ ∑ i : Fin m, p * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) (v i) := by
    ext v
    rw [separatePostedMechanism_pay, max_eq_left hp₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hv : p ≤ v i <;> simp [hv]
  have hint : ∀ i : Fin m,
      Integrable (fun v : Fin m → ℝ ↦ p * Set.indicator (Set.Ici p) (fun _ ↦ (1 : ℝ)) (v i))
        (Measure.pi P) :=
    fun i ↦ (integrable_eval_pi i
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)).const_mul p
  rw [expectedRevenue_def, hpay, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul,
    integral_eval_pi i ((integrable_const (1 : ℝ)).indicator measurableSet_Ici),
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]

/-- Separate posted-pricing lower bound: for `0 < p < μ` and `P ∈ meanMadProdSet m μ d`,
`m * p * (1 - d / (2 * (μ - p))) ≤ expectedRevenue (separatePostedMechanism m p) P`. -/
theorem expectedRevenue_separatePostedMechanism_ge {m : ℕ} {μ d p : ℝ} (hp₀ : 0 < p)
    (hpμ : p < μ) {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    (m : ℝ) * p * (1 - d / (2 * (μ - p))) ≤ expectedRevenue (separatePostedMechanism m p) P := by
  have hprob : ∀ i, IsProbabilityMeasure (P i) := isProbabilityMeasure_of_mem_meanMadProdSet hP
  rw [expectedRevenue_separatePostedMechanism_eq hp₀.le P]
  calc
    (m : ℝ) * p * (1 - d / (2 * (μ - p)))
        = ∑ _i : Fin m, p * (1 - d / (2 * (μ - p))) := by
          simp [mul_assoc]
    _ ≤ ∑ i : Fin m, p * (P i).real (Set.Ici p) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (measureReal_Ici_ge_of_mem_meanMad (hP i) hpμ) hp₀.le

/-- For `1 ≤ m`, `0 ≤ d`, and `d < 2 * μ`, every product law `P ∈ meanMadProdSet m μ d` admits a
truthful mechanism with expected revenue at least `m * μ * (1 - √(d / (2 * μ))) ^ 2 > 0`, so
`optRevenue m P` satisfies this lower bound and is strictly positive. -/
theorem optRevenue_pos_of_mem_meanMadProd {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    (m : ℝ) * μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 ≤ optRevenue m P ∧ 0 < optRevenue m P := by
  have hμ : 0 < μ := by linarith
  have hratio_lt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
  have hsqrt_lt : Real.sqrt (d / (2 * μ)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hratio_lt
  have hone_sub_pos : 0 < 1 - Real.sqrt (d / (2 * μ)) := sub_pos.mpr hsqrt_lt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlow_pos : 0 < (m : ℝ) * μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 := by positivity
  have hlow_le : (m : ℝ) * μ * (1 - Real.sqrt (d / (2 * μ))) ^ 2 ≤ optRevenue m P := by
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp only [zero_div, Real.sqrt_zero, sub_zero, one_pow, mul_one]
      have hprob : ∀ i, IsProbabilityMeasure (P i) := isProbabilityMeasure_of_mem_meanMadProdSet hP
      have hdirac : ∀ i : Fin m, P i = Measure.dirac μ :=
        fun i ↦ ProbabilityTheory.eq_dirac_of_mem_meanMad_zero (hP i)
      have hrev : expectedRevenue (separatePostedMechanism m μ) P = (m : ℝ) * μ := by
        rw [expectedRevenue_separatePostedMechanism_eq hμ.le P]
        have hterm : ∀ i : Fin m, (P i).real (Set.Ici μ) = 1 := by
          intro i
          rw [hdirac i, Measure.real, Measure.dirac_apply' μ measurableSet_Ici]
          simp
        simp [hterm]
      exact hrev ▸ le_optRevenue_of_isTruthful (separatePostedMechanism_isTruthful m μ) hP
    · set s : ℝ := Real.sqrt (d / (2 * μ))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hd_pos (by positivity))
      set p : ℝ := μ * (1 - s)
      have hp₀ : 0 < p := mul_pos hμ hone_sub_pos
      have hpμ : p < μ := by
        dsimp [p]
        nlinarith
      have hge := expectedRevenue_separatePostedMechanism_ge hp₀ hpμ hP
      have halg : (m : ℝ) * p * (1 - d / (2 * (μ - p))) = (m : ℝ) * μ * (1 - s) ^ 2 := by
        have hs_sq : s ^ 2 = d / (2 * μ) := Real.sq_sqrt (div_nonneg hd (by positivity))
        have hd_eq : d = 2 * μ * s ^ 2 := by
          field_simp [hμ.ne'] at hs_sq ⊢
          linarith
        have hμp_eq : μ - p = μ * s := by
          dsimp [p]
          ring
        rw [hμp_eq, hd_eq]
        have hne0 : 2 * (μ * s) ≠ 0 := by positivity
        dsimp [p]
        field_simp [hne0]
      rw [halg] at hge
      exact hge.trans (le_optRevenue_of_isTruthful (separatePostedMechanism_isTruthful m p) hP)
  exact ⟨hlow_le, hlow_pos.trans_le hlow_le⟩

private lemma twoPoint_compl_measure_zero {μ d α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ProbabilityTheory.twoPointMeanMadMeasure μ d α
      ({μ - d / (2 * α), μ + d / (2 * (1 - α))} : Set ℝ)ᶜ = 0 := by
  let x₀ : ℝ := μ - d / (2 * α)
  let x₁ : ℝ := μ + d / (2 * (1 - α))
  let Q := ProbabilityTheory.twoPointMeanMadMeasure μ d α
  have hS : MeasurableSet ({x₀, x₁} : Set ℝ) := (measurableSet_singleton x₁).insert x₀
  have hreal : Q.real ({x₀, x₁} : Set ℝ) = 1 := by
    rw [ProbabilityTheory.twoPointMeanMadMeasure_real_apply hα₀ hα₁ hS]
    have hx₀ : x₀ ∈ ({x₀, x₁} : Set ℝ) := Set.mem_insert x₀ {x₁}
    have hx₁ : x₁ ∈ ({x₀, x₁} : Set ℝ) := Set.mem_insert_of_mem x₀ rfl
    rw [Set.indicator_of_mem hx₀, Set.indicator_of_mem hx₁]
    ring
  have hcompl_real : Q.real ({x₀, x₁} : Set ℝ)ᶜ = 0 := by
    rw [measureReal_compl hS, probReal_univ, hreal, sub_self]
  by_contra h0
  exact (ENNReal.toReal_pos h0 (measure_ne_top Q _)).ne' hcompl_real

/-- Exact binomial distribution (`\eqref{eq:sum_Xi}`) for the coordinate sum `∑ i, v i` under the
i.i.d. two-point mean–MAD product law `iidTwoPointProd m μ d α`. -/
theorem iidTwoPointProd_sum_eq_binomial {m k : ℕ} (hk : k ≤ m) {μ d α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hne : μ - d / (2 * α) ≠ μ + d / (2 * (1 - α))) :
    (Measure.pi (iidTwoPointProd m μ d α)).real
        {v | ∑ i, v i = ((m - k : ℕ) : ℝ) * (μ - d / (2 * α)) +
          (k : ℝ) * (μ + d / (2 * (1 - α)))} =
      α ^ (m - k) * (1 - α) ^ k * (m.choose k : ℝ) := by
  classical
  let x₀ : ℝ := μ - d / (2 * α)
  let x₁ : ℝ := μ + d / (2 * (1 - α))
  let P : Fin m → Measure ℝ := iidTwoPointProd m μ d α
  let S : Set (Fin m → ℝ) :=
    {v | ∑ i, v i = ((m - k : ℕ) : ℝ) * x₀ + (k : ℝ) * x₁}
  let pt : Finset (Fin m) → (Fin m → ℝ) := fun s i ↦ if i ∈ s then x₁ else x₀
  have hpt_inj : Function.Injective pt := by
    intro s t hst
    ext i
    have hi := congr_fun hst i
    dsimp [pt] at hi
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp only [hs, ht, ↓reduceIte] at hi
    · simp [hs, ht]
    · exact absurd hi hne.symm
    · exact absurd hi hne
    · simp [hs, ht]
  have hpt_sum : ∀ s : Finset (Fin m),
      ∑ i : Fin m, pt s i = ((m - s.card : ℕ) : ℝ) * x₀ + (s.card : ℝ) * x₁ := by
    intro s
    have hs_diff : (Finset.univ \ s).card = m - s.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    have hsplit : (∑ i : Fin m, if i ∈ s then x₁ else x₀) =
        (∑ _i ∈ s, x₁) + ∑ _i ∈ Finset.univ \ s, x₀ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ s)
        (f := fun i : Fin m ↦ if i ∈ s then x₁ else x₀), add_comm]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i hi ↦ by simp [hi])
        (Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2])
    calc
      ∑ i : Fin m, pt s i = (∑ _i ∈ s, x₁) + ∑ _i ∈ Finset.univ \ s, x₀ := hsplit
      _ = (s.card : ℝ) * x₁ + ((Finset.univ \ s).card : ℝ) * x₀ := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ = ((m - s.card : ℕ) : ℝ) * x₀ + (s.card : ℝ) * x₁ := by
            rw [hs_diff, add_comm]
  have hpt_mem : ∀ s : Finset (Fin m), pt s ∈ S ↔ s.card = k := by
    intro s
    change ∑ i : Fin m, pt s i = ((m - k : ℕ) : ℝ) * x₀ + (k : ℝ) * x₁ ↔ s.card = k
    rw [hpt_sum s]
    have hc : s.card ≤ m := by simpa using s.card_le_univ
    rw [Nat.cast_sub hc, Nat.cast_sub hk]
    have hne_sub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
    constructor
    · intro heq
      have hmul : ((s.card : ℝ) - (k : ℝ)) * (x₁ - x₀) = 0 := by linear_combination heq
      have hcast : (s.card : ℝ) = (k : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne_sub)
      exact Nat.cast_inj.mp hcast
    · rintro rfl
      rfl
  have hnull_range : Measure.pi P (Set.range pt)ᶜ = 0 := by
    have hsub : (Set.range pt)ᶜ ⊆
        ⋃ i : Fin m, (fun v : Fin m → ℝ ↦ v i) ⁻¹' ({x₀, x₁} : Set ℝ)ᶜ := by
      intro v hv
      simp only [Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv ⊢
      by_contra h_all
      push Not at h_all
      let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ v i = x₁)
      refine hv s ?_
      ext i
      dsimp [pt]
      by_cases hi1 : v i = x₁
      · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
        simp [his, hi1]
      · have hins : i ∉ s := fun h ↦ hi1 (Finset.mem_filter.mp h).2
        have hi0 : v i = x₀ := by
          by_contra h0
          exact hi1 (h_all i h0)
        simp [hins, hi0]
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hmp : MeasurePreserving (fun v : Fin m → ℝ ↦ v i) (Measure.pi P) (P i) :=
      measurePreserving_eval P i
    have hSc : MeasurableSet ({x₀, x₁} : Set ℝ)ᶜ :=
      ((measurableSet_singleton x₁).insert x₀).compl
    rw [hmp.measure_preimage hSc.nullMeasurableSet]
    exact twoPoint_compl_measure_zero hα₀ hα₁
  have hS_inter_eq :
      S ∩ Set.range pt = ⋃ s ∈ Finset.univ.powersetCard k, ({pt s} : Set (Fin m → ℝ)) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hvS, s, rfl⟩
      exact ⟨s, (hpt_mem s).mp hvS, rfl⟩
    · rintro ⟨s, hcard, rfl⟩
      exact ⟨(hpt_mem s).mpr hcard, s, rfl⟩
  have hS_real_eq : (Measure.pi P).real S = (Measure.pi P).real (S ∩ Set.range pt) := by
    have hsub_union : S ⊆ (S ∩ Set.range pt) ∪ (Set.range pt)ᶜ := by
      intro v hv
      by_cases hvr : v ∈ Set.range pt
      · exact Or.inl ⟨hv, hvr⟩
      · exact Or.inr hvr
    have hle : (Measure.pi P).real S ≤ (Measure.pi P).real (S ∩ Set.range pt) := by
      calc
        (Measure.pi P).real S
            ≤ (Measure.pi P).real ((S ∩ Set.range pt) ∪ (Set.range pt)ᶜ) :=
              measureReal_mono hsub_union
        _ ≤ (Measure.pi P).real (S ∩ Set.range pt) + (Measure.pi P).real (Set.range pt)ᶜ :=
              measureReal_union_le _ _
        _ = (Measure.pi P).real (S ∩ Set.range pt) := by
              simp [Measure.real, hnull_range]
    exact le_antisymm hle (measureReal_mono Set.inter_subset_left)
  have hpt_prob : ∀ s : Finset (Fin m),
      (Measure.pi P).real {pt s} = α ^ (m - s.card) * (1 - α) ^ s.card := by
    intro s
    have hset_pi : ({pt s} : Set (Fin m → ℝ)) =
        Set.pi (Set.univ : Set (Fin m)) (fun i ↦ {pt s i}) := by
      ext v
      simp [Set.mem_pi, funext_iff]
    have hmeas_pi : Measure.pi P {pt s} = ∏ i : Fin m, P i {pt s i} := by
      rw [hset_pi, Measure.pi_pi]
    have hreal_pi : (Measure.pi P).real {pt s} = ∏ i : Fin m, (P i).real {pt s i} := by
      simp [Measure.real, hmeas_pi, ENNReal.toReal_prod]
    rw [hreal_pi]
    have hcoord : ∀ i : Fin m, (P i).real {pt s i} = if i ∈ s then 1 - α else α := by
      intro i
      dsimp [P, pt]
      rw [ProbabilityTheory.twoPointMeanMadMeasure_real_apply hα₀ hα₁ (measurableSet_singleton _)]
      by_cases hi : i ∈ s
      · simp [hi, x₀, x₁, hne]
      · simp [hi, x₀, x₁, hne.symm]
    have hprod_split : (∏ i : Fin m, if i ∈ s then 1 - α else α) =
        (∏ _i ∈ s, (1 - α)) * ∏ _i ∈ Finset.univ \ s, α := by
      rw [← Finset.prod_sdiff (Finset.subset_univ s)
        (f := fun i : Fin m ↦ if i ∈ s then 1 - α else α), mul_comm]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i hi ↦ by simp [hi])
        (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2])
    rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, hprod_split,
      Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    ring
  rw [hS_real_eq, hS_inter_eq, measureReal_biUnion_finset]
  · calc
      ∑ s ∈ Finset.univ.powersetCard k, (Measure.pi P).real {pt s}
          = ∑ _s ∈ Finset.univ.powersetCard k, α ^ (m - k) * (1 - α) ^ k := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [hpt_prob s, (Finset.mem_powersetCard.mp hs).2]
      _ = ((Finset.univ.powersetCard k).card : ℝ) * (α ^ (m - k) * (1 - α) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = α ^ (m - k) * (1 - α) ^ k * (m.choose k : ℝ) := by
            rw [Finset.card_powersetCard, Finset.card_fin]
            ring
  · intro s _ t _ hst
    exact Set.disjoint_singleton.mpr (hpt_inj.ne hst)
  · intro s _
    exact measurableSet_singleton (pt s)

end BenchmarkAndBinomial

/-! ### Optimal Bundling Price Sequence -/

section OptimalBundlingPrice

/-- Auxiliary rate sequence `ε_m = (1 / 2) * (1 - d / (2 * μ)) * m ^ (-1 / 5)` used in the
asymptotically optimal deterministic bundling price (`\eqref{def:price}`). -/
noncomputable def epsStar (m : ℕ) (μ d : ℝ) : ℝ :=
  (1 / 2) * (1 - d / (2 * μ)) * (m : ℝ) ^ (-(1 : ℝ) / 5)

/-- Unfolding formula for `epsStar`. -/
lemma epsStar_def (m : ℕ) (μ d : ℝ) :
    epsStar m μ d = (1 / 2) * (1 - d / (2 * μ)) * (m : ℝ) ^ (-(1 : ℝ) / 5) :=
  rfl

/-- Asymptotically optimal deterministic bundling price sequence
`p_m^* = (1 - ε_m)^2 * m * (μ - d / (2 * (1 - ε_m)))` (`\eqref{def:price}`). -/
noncomputable def optPriceStar (m : ℕ) (μ d : ℝ) : ℝ :=
  (1 - epsStar m μ d) ^ 2 * (m : ℝ) * (μ - d / (2 * (1 - epsStar m μ d)))

/-- Unfolding formula for `optPriceStar`. -/
lemma optPriceStar_def (m : ℕ) (μ d : ℝ) :
    optPriceStar m μ d =
      (1 - epsStar m μ d) ^ 2 * (m : ℝ) * (μ - d / (2 * (1 - epsStar m μ d))) :=
  rfl

/-- For `1 ≤ m`, `0 < μ`, and `d < 2 * μ`, `0 < epsStar m μ d`. -/
theorem epsStar_pos {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hμ : 0 < μ) (hd_lt : d < 2 * μ) :
    0 < epsStar m μ d := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 < 1 - d / (2 * μ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hd_lt)
  have hrpow : 0 < (m : ℝ) ^ (-(1 : ℝ) / 5) := Real.rpow_pos_of_pos hm_pos _
  rw [epsStar_def]
  positivity

/-- For `0 < μ` and `d < 2 * μ`, `epsStar m μ d ≤ (1 / 2) * (1 - d / (2 * μ))`. -/
theorem epsStar_le_half_one_sub (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd_lt : d < 2 * μ) :
    epsStar m μ d ≤ (1 / 2) * (1 - d / (2 * μ)) := by
  have hcoeff : 0 ≤ (1 / 2) * (1 - d / (2 * μ)) := by
    have h1 : 0 < 1 - d / (2 * μ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hd_lt)
    positivity
  have hrpow : (m : ℝ) ^ (-(1 : ℝ) / 5) ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 5) ≠ 0)]
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)
  rw [epsStar_def]
  calc
    (1 / 2) * (1 - d / (2 * μ)) * (m : ℝ) ^ (-(1 : ℝ) / 5)
        ≤ (1 / 2) * (1 - d / (2 * μ)) * 1 := mul_le_mul_of_nonneg_left hrpow hcoeff
    _ = (1 / 2) * (1 - d / (2 * μ)) := mul_one _

/-- For `0 < μ`, `0 ≤ d`, and `d < 2 * μ`, `epsStar m μ d < 1`. -/
theorem epsStar_lt_one (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    epsStar m μ d < 1 := by
  have hle := epsStar_le_half_one_sub m hμ hd_lt
  have hnonneg : 0 ≤ d / (2 * μ) := div_nonneg hd (by positivity)
  linarith

/-- As `m → ∞`, `epsStar m μ d → 0`. -/
theorem tendsto_epsStar (μ d : ℝ) :
    Tendsto (fun m : ℕ ↦ epsStar m μ d) atTop (nhds 0) := by
  have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
    have hneg : (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) := by ring
    simp_rw [hneg]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun m : ℕ ↦ (1 / 2) * (1 - d / (2 * μ)) * (m : ℝ) ^ (-(1 : ℝ) / 5))
      atTop (nhds ((1 / 2) * (1 - d / (2 * μ)) * 0)) :=
    hrpow.const_mul _
  simpa [epsStar_def] using hmul

/-- For `1 ≤ m`, `0 < μ`, `0 ≤ d`, and `d < 2 * μ`, `0 < optPriceStar m μ d`. -/
theorem optPriceStar_pos {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    0 < optPriceStar m μ d := by
  set ε : ℝ := epsStar m μ d
  have hε_lt : ε < 1 := epsStar_lt_one m hμ hd hd_lt
  have hε_le : ε ≤ (1 / 2) * (1 - d / (2 * μ)) := epsStar_le_half_one_sub m hμ hd_lt
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2μ_prod : d < 2 * μ * (1 - ε) := by
    have hbound : μ + d / 2 ≤ 2 * μ * (1 - ε) := by
      have h2ε : 2 * ε ≤ 1 - d / (2 * μ) := by linarith
      calc
        μ + d / 2 = 2 * μ * (1 - (1 / 2) * (1 - d / (2 * μ))) := by
          field_simp [hμ.ne']
          ring
        _ ≤ 2 * μ * (1 - ε) := by nlinarith
    linarith
  have hdiff : 0 < μ - d / (2 * (1 - ε)) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  rw [optPriceStar_def]
  change 0 < (1 - ε) ^ 2 * (m : ℝ) * (μ - d / (2 * (1 - ε)))
  positivity

/-- For `1 ≤ m`, `0 < μ`, `0 ≤ d`, and `d < 2 * μ`, `optPriceStar m μ d < m * (μ - d / 2)`. -/
theorem optPriceStar_lt {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    optPriceStar m μ d < (m : ℝ) * (μ - d / 2) := by
  set ε : ℝ := epsStar m μ d
  have hε_pos : 0 < ε := epsStar_pos hm hμ hd_lt
  have hε_lt : ε < 1 := epsStar_lt_one m hμ hd hd_lt
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hunit : (1 - ε) ^ 2 * (μ - d / (2 * (1 - ε))) < μ - d / 2 := by
    have hrew : (1 - ε) ^ 2 * (μ - d / (2 * (1 - ε))) = (1 - ε) ^ 2 * μ - (1 - ε) * (d / 2) := by
      field_simp [h1ε.ne']
    have hdiff : (μ - d / 2) - ((1 - ε) ^ 2 * μ - (1 - ε) * (d / 2)) =
        ε * ((2 - ε) * μ - d / 2) := by
      ring
    have hpos_factor : 0 < (2 - ε) * μ - d / 2 := by
      have h2ε : 1 < 2 - ε := by linarith
      nlinarith
    linarith [mul_pos hε_pos hpos_factor]
  rw [optPriceStar_def]
  change (1 - ε) ^ 2 * (m : ℝ) * (μ - d / (2 * (1 - ε))) < (m : ℝ) * (μ - d / 2)
  calc
    (1 - ε) ^ 2 * (m : ℝ) * (μ - d / (2 * (1 - ε)))
        = (m : ℝ) * ((1 - ε) ^ 2 * (μ - d / (2 * (1 - ε)))) := by ring
    _ < (m : ℝ) * (μ - d / 2) := mul_lt_mul_of_pos_left hunit hm_pos

/-- As `m → ∞`, the normalized optimal bundling price `optPriceStar m μ d / m` converges to
`μ - d / 2`. -/
theorem tendsto_optPriceStar_div (μ d : ℝ) :
    Tendsto (fun m : ℕ ↦ optPriceStar m μ d / m) atTop (nhds (μ - d / 2)) := by
  have hε : Tendsto (fun m : ℕ ↦ epsStar m μ d) atTop (nhds 0) := tendsto_epsStar μ d
  have h1ε : Tendsto (fun m : ℕ ↦ 1 - epsStar m μ d) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hε
  rw [sub_zero] at h1ε
  have hsq : Tendsto (fun m : ℕ ↦ (1 - epsStar m μ d) ^ 2) atTop (nhds ((1 : ℝ) ^ 2)) :=
    h1ε.pow 2
  have hden : Tendsto (fun m : ℕ ↦ 2 * (1 - epsStar m μ d)) atTop (nhds (2 * (1 : ℝ))) :=
    h1ε.const_mul 2
  have hdiv : Tendsto (fun m : ℕ ↦ d / (2 * (1 - epsStar m μ d))) atTop
      (nhds (d / (2 * (1 : ℝ)))) :=
    tendsto_const_nhds.div hden (by norm_num)
  have hterm : Tendsto (fun m : ℕ ↦ μ - d / (2 * (1 - epsStar m μ d))) atTop
      (nhds (μ - d / (2 * (1 : ℝ)))) :=
    tendsto_const_nhds.sub hdiv
  have hprod : Tendsto
      (fun m : ℕ ↦ (1 - epsStar m μ d) ^ 2 * (μ - d / (2 * (1 - epsStar m μ d))))
      atTop (nhds ((1 : ℝ) ^ 2 * (μ - d / (2 * (1 : ℝ))))) :=
    hsq.mul hterm
  have hlim : (1 : ℝ) ^ 2 * (μ - d / (2 * (1 : ℝ))) = μ - d / 2 := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [optPriceStar_def]
  field_simp [hm0]

end OptimalBundlingPrice

end Papers.arxiv_2510_04343
