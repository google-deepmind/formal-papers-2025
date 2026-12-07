module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A LYM
   Inequality For Product Measures", arXiv:2509.01160 (v1), https://arxiv.org/abs/2509.01160v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral
public import Papers.arxiv_2509_01160.ChainCoupling

import PaperLib.Probability.AntiConcentration.PoissonBinomial

/-!
# Product-Measure LYM, Sperner, and Anti-Concentration Inequalities

This file proves the Lubell–Yamamoto–Meshalkin (LYM) inequality and Sperner's theorem for general
non-trivial product probability measures on the Boolean hypercube `Fin n → Bool`, deduces the
classical uniform LYM and Sperner theorems on `BooleanFunction.uniformCubeMeasure (Fin n)`
(`p ≡ 1 / 2`), establishes Fourier anti-concentration bounds for the Hamming weight (both
non-asymptotic and asymptotically sharp `1 / √(2π) + ε`), combines Sperner's theorem with
anti-concentration for general antichains, and records a domain-authentic joint non-vacuity
witness.

## Main declarations

- **Product-measure LYM inequality**:
  - `Papers.arxiv_2509_01160.product_measure_lym_inequality_finset`,
    `Papers.arxiv_2509_01160.product_measure_lym_inequality`.
- **Product-measure Sperner theorem**:
  - `Papers.arxiv_2509_01160.product_measure_sperner`,
    `Papers.arxiv_2509_01160.product_measure_sperner_finset`.
- **Classical uniform recovery (`BooleanFunction.uniformCubeMeasure`, `p ≡ 1 / 2`)**:
  - `Papers.arxiv_2509_01160.uniformCubeMeasure_eq_pi_boolBernoulliMeasure`,
    `Papers.arxiv_2509_01160.iIndepFun_eval_uniformCubeMeasure`,
    `Papers.arxiv_2509_01160.prodMarginalProb_uniformCubeMeasure`,
    `Papers.arxiv_2509_01160.isNontrivialProductMeasure_uniformCubeMeasure`,
    `Papers.arxiv_2509_01160.prodOdds_uniformCubeMeasure`,
    `Papers.arxiv_2509_01160.esymm_map_prodOdds_uniformCubeMeasure`,
    `Papers.arxiv_2509_01160.uniformCubeMeasure_real_singleton`,
    `Papers.arxiv_2509_01160.uniformCubeMeasure_real_cubeWeight_eq`,
    `Papers.arxiv_2509_01160.levelDist_uniformCubeMeasure_real_singleton`,
    `Papers.arxiv_2509_01160.levelDist_uniformCubeMeasure_real_finset`,
    `Papers.arxiv_2509_01160.sup'_range_uniformCubeMeasure_cubeWeight`,
    `Papers.arxiv_2509_01160.classical_lym_of_product_measure`,
    `Papers.arxiv_2509_01160.classical_sperner_real_of_product_measure`,
    `Papers.arxiv_2509_01160.classical_sperner_of_product_measure`.
- **Anti-concentration and combined Sperner–anti-concentration**:
  - `Papers.arxiv_2509_01160.product_measure_anticoncentration_mul`,
    `Papers.arxiv_2509_01160.product_measure_anticoncentration`,
    `Papers.arxiv_2509_01160.product_measure_anticoncentration_exists`,
    `Papers.arxiv_2509_01160.product_measure_anticoncentration_of_nontrivial`,
    `Papers.arxiv_2509_01160.product_measure_sperner_anticoncentration_mul`,
    `Papers.arxiv_2509_01160.product_measure_sperner_anticoncentration`.
- **Asymptotic sharpness (`Remark`)**:
  - `Papers.arxiv_2509_01160.product_measure_anticoncentration_asymptotic_mul`,
    `Papers.arxiv_2509_01160.product_measure_anticoncentration_asymptotic`.
- **Joint non-vacuity and sharpness witness**:
  - `Papers.arxiv_2509_01160.spernerLYM_fin3_joint_witness`.

## Source correspondence

- `main.tex`:
  - Section 1 (`125-128`, `166-173`): classical uniform LYM and Sperner recovery
    (`uniformCubeMeasure_eq_pi_boolBernoulliMeasure`, `classical_lym_of_product_measure`,
    `classical_sperner_real_of_product_measure`, `classical_sperner_of_product_measure`).
  - `\label{thm:sperner}` (`152-160`, `345-351`): `product_measure_sperner`,
    `product_measure_sperner_finset`.
  - `\label{thm:LYM}` (`176-182`, `326-341`): `product_measure_lym_inequality_finset`,
    `product_measure_lym_inequality`.
  - Section 1 (`139-149`, `204-208`): combined antichain bound
    `product_measure_sperner_anticoncentration`.
  - `\label{thm:anticon}` (`211-219`, `363-395`): `product_measure_anticoncentration_mul`,
    `product_measure_anticoncentration`, `product_measure_anticoncentration_exists`,
    `product_measure_anticoncentration_of_nontrivial`.
  - `Remark` (`397-400`): `product_measure_anticoncentration_asymptotic_mul`,
    `product_measure_anticoncentration_asymptotic`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_01160

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory Papers.arxiv_2509_01160

/-! ### Product-measure LYM inequality -/

section ProductLYM

private lemma measureReal_eq_sum_ite_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α)
    [DecidablePred (· ∈ S)] :
    μ.real S = ∑ x : α, if x ∈ S then μ.real {x} else 0 := by
  let T : Finset α := Finset.univ.filter (· ∈ S)
  have hS : S = ⋃ x ∈ T, ({x} : Set α) := by
    ext x
    simp [T]
  have hdisj : (T : Set α).PairwiseDisjoint fun x ↦ ({x} : Set α) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hmeas : ∀ x ∈ T, MeasurableSet ({x} : Set α) :=
    fun x _ ↦ measurableSet_singleton x
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset hdisj hmeas, Finset.sum_filter]

/-- **Product-measure LYM inequality (`thm:LYM`, Finset form)**: for every non-trivial product
probability distribution `P` on `Fin n → Bool` and every `(· ⊆ ·)`-antichain `𝒜` in
`Finset (Fin n)`, the conditioned level measures sum to at most `1`. -/
theorem product_measure_lym_inequality_finset {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsAntichain (· ⊆ ·) 𝒜) :
    ∑ ℓ ∈ Finset.range (n + 1), (levelDist P ℓ).real 𝒜 ≤ 1 := by
  classical
  let μ : Measure (Fin (n + 1) → Finset (Fin n)) := chainDist P
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_chainDist P hP hindep
  have hterm : ∀ i : Fin (n + 1),
      (levelDist P i.1).real 𝒜 = μ.real {c : Fin (n + 1) → Finset (Fin n) | c i ∈ 𝒜} := by
    intro i
    rw [← chainDist_map_eval P hP hindep i,
      map_measureReal_apply (μ := μ) Measurable.of_discrete MeasurableSet.of_discrete]
    rfl
  have hsum_range :
      ∑ ℓ ∈ Finset.range (n + 1), (levelDist P ℓ).real 𝒜 =
        ∑ i : Fin (n + 1), μ.real {c : Fin (n + 1) → Finset (Fin n) | c i ∈ 𝒜} := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hswap :
      ∑ i : Fin (n + 1), μ.real {c : Fin (n + 1) → Finset (Fin n) | c i ∈ 𝒜} =
        ∑ c : Fin (n + 1) → Finset (Fin n),
          μ.real {c} * ∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0 := by
    calc ∑ i : Fin (n + 1), μ.real {c : Fin (n + 1) → Finset (Fin n) | c i ∈ 𝒜}
        = ∑ i : Fin (n + 1), ∑ c : Fin (n + 1) → Finset (Fin n),
            if c i ∈ 𝒜 then μ.real {c} else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact measureReal_eq_sum_ite_singleton μ _
      _ = ∑ c : Fin (n + 1) → Finset (Fin n), ∑ i : Fin (n + 1),
            if c i ∈ 𝒜 then μ.real {c} else 0 := Finset.sum_comm
      _ = ∑ c : Fin (n + 1) → Finset (Fin n),
            μ.real {c} * ∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
  have hchain_le : ∀ c : Fin (n + 1) → Finset (Fin n),
      μ.real {c} * (∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0) ≤ μ.real {c} := by
    intro c
    by_cases hc : μ {c} = 0
    · have hrc : μ.real {c} = 0 := by simp [measureReal_def, hc]
      rw [hrc, zero_mul]
    · have hmono : StrictMono c := (chainDist_singleton_ne_zero_spec hc).1
      have hcard_le : (Finset.univ.filter fun i : Fin (n + 1) ↦ c i ∈ 𝒜).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
        have hm₁ : c i₁ ∈ 𝒜 := (Finset.mem_filter.mp hi₁).2
        have hm₂ : c i₂ ∈ 𝒜 := (Finset.mem_filter.mp hi₂).2
        rcases lt_trichotomy i₁ i₂ with hij | rfl | hji
        · exact False.elim (h𝒜 hm₁ hm₂ (hmono hij).ne (hmono hij).le)
        · rfl
        · exact False.elim (h𝒜 hm₂ hm₁ (hmono hji).ne (hmono hji).le)
      have hsum_le : (∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0) ≤ 1 := by
        have hcard_eq : (∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun i : Fin (n + 1) ↦ c i ∈ 𝒜).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
          simp
        rw [hcard_eq]
        exact_mod_cast hcard_le
      calc μ.real {c} * (∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0)
          ≤ μ.real {c} * 1 := mul_le_mul_of_nonneg_left hsum_le measureReal_nonneg
        _ = μ.real {c} := mul_one _
  have hsum_univ : ∑ c : Fin (n + 1) → Finset (Fin n), μ.real {c} = 1 := by
    have h1 := measureReal_eq_sum_ite_singleton μ (Set.univ : Set (Fin (n + 1) → Finset (Fin n)))
    simp only [Set.mem_univ, ↓reduceIte, probReal_univ] at h1
    exact h1.symm
  calc ∑ ℓ ∈ Finset.range (n + 1), (levelDist P ℓ).real 𝒜
      = ∑ c : Fin (n + 1) → Finset (Fin n),
          μ.real {c} * ∑ i : Fin (n + 1), if c i ∈ 𝒜 then (1 : ℝ) else 0 :=
        hsum_range.trans hswap
    _ ≤ ∑ c : Fin (n + 1) → Finset (Fin n), μ.real {c} :=
        Finset.sum_le_sum fun c _ ↦ hchain_le c
    _ = 1 := hsum_univ

/-- **Product-measure LYM inequality (`thm:LYM`, Boolean cube form)**: for every non-trivial
product probability distribution `P` on `Fin n → Bool` and every `(· ≤ ·)`-antichain `A` in
`Fin n → Bool`, the conditional level probabilities `P[z ∈ A | |z| = ℓ]` sum to at most `1`. -/
theorem product_measure_lym_inequality {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {A : Set (Fin n → Bool)} (hA : IsAntichain (· ≤ ·) A) :
    ∑ ℓ ∈ Finset.range (n + 1), (P[|{z | cubeWeight z = ℓ}]).real A ≤ 1 := by
  simp_rw [← levelDist_real_image_boolSupport P _ A]
  exact product_measure_lym_inequality_finset hP hindep
    ((isAntichain_le_iff_image_boolSupport A).mp hA)

end ProductLYM

/-! ### Product-measure Sperner theorem -/

section ProductSperner

/-- **Product-measure Sperner theorem (`thm:sperner`, Boolean cube form)**: for every non-trivial
product probability distribution `P` on `Fin n → Bool` and every `(· ≤ ·)`-antichain `A` in
`Fin n → Bool`, `P.real A ≤ max_{ℓ ∈ {0,…,n}} P.real {z | cubeWeight z = ℓ}`. -/
theorem product_measure_sperner {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {A : Set (Fin n → Bool)} (hA : IsAntichain (· ≤ ·) A) :
    P.real A ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun ℓ ↦ P.real {z | cubeWeight z = ℓ} := by
  let M : ℝ :=
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun ℓ ↦ P.real {z | cubeWeight z = ℓ}
  have hM_nonneg : 0 ≤ M :=
    le_trans measureReal_nonneg
      (Finset.le_sup' (fun ℓ ↦ P.real {z | cubeWeight z = ℓ})
        (Finset.mem_range.mpr (Nat.succ_pos n)))
  calc P.real A
      = ∑ ℓ ∈ Finset.range (n + 1),
          P.real {z | cubeWeight z = ℓ} * (P[|{z | cubeWeight z = ℓ}]).real A :=
        measureReal_eq_sum_cubeWeight_mul_cond P A
    _ ≤ ∑ ℓ ∈ Finset.range (n + 1), M * (P[|{z | cubeWeight z = ℓ}]).real A := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) hℓ) measureReal_nonneg
    _ = M * ∑ ℓ ∈ Finset.range (n + 1), (P[|{z | cubeWeight z = ℓ}]).real A :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ M * 1 :=
        mul_le_mul_of_nonneg_left (product_measure_lym_inequality hP hindep hA) hM_nonneg
    _ = M := mul_one M

/-- **Product-measure Sperner theorem (`thm:sperner`, Finset form)**: for every non-trivial
product probability distribution `P` on `Fin n → Bool` and every `(· ⊆ ·)`-antichain `𝒜` in
`Finset (Fin n)`,
`P.real ((BooleanFunction.boolSupportOrderIso (Fin n)).symm '' 𝒜)` is at most
`max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ}`.
-/
theorem product_measure_sperner_finset {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {𝒜 : Set (Finset (Fin n))} (h𝒜 : IsAntichain (· ⊆ ·) 𝒜) :
    P.real ((BooleanFunction.boolSupportOrderIso (Fin n)).symm '' 𝒜) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun ℓ ↦ P.real {z | cubeWeight z = ℓ} := by
  have hA : IsAntichain (· ≤ ·) ((BooleanFunction.boolSupportOrderIso (Fin n)).symm '' 𝒜) := by
    rw [isAntichain_le_iff_image_boolSupport, Set.image_image]
    simpa [boolSupport_symm_boolSupportOrderIso] using h𝒜
  exact product_measure_sperner hP hindep hA

end ProductSperner

/-! ### Classical uniform LYM and Sperner recovery -/

section ClassicalUniform

/-- `BooleanFunction.uniformCubeMeasure (Fin n)` coincides with the `1 / 2`-Bernoulli product
measure on `Fin n → Bool`. -/
theorem uniformCubeMeasure_eq_pi_boolBernoulliMeasure (n : ℕ) :
    BooleanFunction.uniformCubeMeasure (Fin n) =
      Measure.pi fun _ : Fin n ↦ Ber(true, false, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  let p₀ : Fin n → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
  let P₀ : Measure (Fin n → Bool) := Measure.pi fun j ↦ Ber(true, false, p₀ j)
  change BooleanFunction.uniformCubeMeasure (Fin n) {z} = P₀ {z}
  rw [← ENNReal.ofReal_toReal (measure_ne_top (BooleanFunction.uniformCubeMeasure (Fin n)) {z}),
    ← ENNReal.ofReal_toReal (measure_ne_top P₀ {z}), ← measureReal_def, ← measureReal_def]
  congr 1
  have hlhs : (BooleanFunction.uniformCubeMeasure (Fin n)).real {z} = 1 / (2 : ℝ) ^ n := by
    rw [measureReal_def, BooleanFunction.uniformCubeMeasure_singleton, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
  have hrhs : P₀.real {z} = 1 / (2 : ℝ) ^ n := by
    rw [measureReal_singleton_eq_prod (iIndepFun_eval_pi_boolBernoulliMeasure p₀) z]
    have hp₀ : ∀ j : Fin n, (prodMarginalProb P₀ j : ℝ) = 1 / 2 := fun j ↦ by
      simp [P₀, p₀]
    have hfac : ∀ j : Fin n,
        (if z j then (prodMarginalProb P₀ j : ℝ) else 1 - (prodMarginalProb P₀ j : ℝ)) =
          1 / 2 := fun j ↦ by
      rw [hp₀ j]
      cases z j <;> norm_num
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_div, inv_pow, ← one_div]
  rw [hlhs, hrhs]

/-- Coordinate evaluations are mutually independent under
`BooleanFunction.uniformCubeMeasure (Fin n)`. -/
theorem iIndepFun_eval_uniformCubeMeasure (n : ℕ) :
    iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j)
      (BooleanFunction.uniformCubeMeasure (Fin n)) := by
  rw [uniformCubeMeasure_eq_pi_boolBernoulliMeasure]
  exact iIndepFun_eval_pi_boolBernoulliMeasure _

/-- Every coordinate marginal of `BooleanFunction.uniformCubeMeasure (Fin n)` equals `1 / 2`. -/
theorem prodMarginalProb_uniformCubeMeasure (n : ℕ) (j : Fin n) :
    (prodMarginalProb (BooleanFunction.uniformCubeMeasure (Fin n)) j : ℝ) = 1 / 2 := by
  rw [prodMarginalProb_coe, uniformCubeMeasure_eq_pi_boolBernoulliMeasure]
  exact congrArg (fun x : unitInterval ↦ (x : ℝ))
    (prodMarginalProb_pi_boolBernoulliMeasure
      (fun _ : Fin n ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) j)

/-- `BooleanFunction.uniformCubeMeasure (Fin n)` satisfies `IsNontrivialProductMeasure`. -/
theorem isNontrivialProductMeasure_uniformCubeMeasure (n : ℕ) :
    IsNontrivialProductMeasure (BooleanFunction.uniformCubeMeasure (Fin n)) := by
  rw [isNontrivialProductMeasure_iff]
  intro j
  rw [prodMarginalProb_uniformCubeMeasure]
  norm_num

/-- Every coordinate odds of `BooleanFunction.uniformCubeMeasure (Fin n)` equals `1`. -/
@[simp]
theorem prodOdds_uniformCubeMeasure (n : ℕ) (j : Fin n) :
    prodOdds (BooleanFunction.uniformCubeMeasure (Fin n)) j = 1 := by
  rw [prodOdds_def, prodMarginalProb_uniformCubeMeasure]
  norm_num

/-- The `ℓ`-th elementary symmetric polynomial in the odds of
`BooleanFunction.uniformCubeMeasure (Fin n)` equals `n.choose ℓ`. -/
theorem esymm_map_prodOdds_uniformCubeMeasure (n ℓ : ℕ) :
    ((Finset.univ : Finset (Fin n)).val.map
        (prodOdds (BooleanFunction.uniformCubeMeasure (Fin n)))).esymm ℓ =
      (n.choose ℓ : ℝ) := by
  rw [Finset.esymm_map_val]
  have hprod : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ,
      ∏ j ∈ t, prodOdds (BooleanFunction.uniformCubeMeasure (Fin n)) j = (1 : ℝ) := fun t _ ↦
    Finset.prod_eq_one fun j _ ↦ prodOdds_uniformCubeMeasure n j
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Under `BooleanFunction.uniformCubeMeasure (Fin n)`, every vertex `{z}` has probability
`1 / 2 ^ n`. -/
theorem uniformCubeMeasure_real_singleton (n : ℕ) (z : Fin n → Bool) :
    (BooleanFunction.uniformCubeMeasure (Fin n)).real {z} = 1 / (2 : ℝ) ^ n := by
  rw [measureReal_def, BooleanFunction.uniformCubeMeasure_singleton, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]

/-- Under `BooleanFunction.uniformCubeMeasure (Fin n)`, the Hamming-weight level
`{z | cubeWeight z = ℓ}` has probability `(n.choose ℓ : ℝ) / 2 ^ n`. -/
theorem uniformCubeMeasure_real_cubeWeight_eq (n ℓ : ℕ) :
    (BooleanFunction.uniformCubeMeasure (Fin n)).real {z | cubeWeight z = ℓ} =
      (n.choose ℓ : ℝ) / (2 : ℝ) ^ n := by
  rw [measureReal_cubeWeight_eq_prod_one_sub_mul_esymm
    (isNontrivialProductMeasure_uniformCubeMeasure n) (iIndepFun_eval_uniformCubeMeasure n) ℓ]
  have hfac : ∀ j : Fin n,
      (1 - (prodMarginalProb (BooleanFunction.uniformCubeMeasure (Fin n)) j : ℝ)) = 1 / 2 := by
    intro j
    rw [prodMarginalProb_uniformCubeMeasure]
    norm_num
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    esymm_map_prodOdds_uniformCubeMeasure]
  simp only [one_div, inv_pow]
  ring

/-- Under `BooleanFunction.uniformCubeMeasure (Fin n)`, the conditioned level measure
`levelDist (BooleanFunction.uniformCubeMeasure (Fin n)) ℓ` assigns probability `1 / n.choose ℓ`
to every subset `s` of size `ℓ` and `0` otherwise. -/
theorem levelDist_uniformCubeMeasure_real_singleton (n ℓ : ℕ) (s : Finset (Fin n)) :
    (levelDist (BooleanFunction.uniformCubeMeasure (Fin n)) ℓ).real {s} =
      if s.card = ℓ then 1 / (n.choose ℓ : ℝ) else 0 := by
  rw [levelDist_real_singleton_eq_div_esymm
    (isNontrivialProductMeasure_uniformCubeMeasure n) (iIndepFun_eval_uniformCubeMeasure n) ℓ s,
    esymm_map_prodOdds_uniformCubeMeasure]
  simp only [prodOdds_uniformCubeMeasure, Finset.prod_const_one]

/-- Under `BooleanFunction.uniformCubeMeasure (Fin n)`, the conditioned level measure of a finite
family `𝒜 : Finset (Finset (Fin n))` equals `#(𝒜.filter (·.card = ℓ)) / n.choose ℓ`. -/
theorem levelDist_uniformCubeMeasure_real_finset (n ℓ : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    (levelDist (BooleanFunction.uniformCubeMeasure (Fin n)) ℓ).real (𝒜 : Set (Finset (Fin n))) =
      (#(𝒜.filter (·.card = ℓ)) : ℝ) / (n.choose ℓ : ℝ) := by
  rw [levelDist_real_finset]
  simp_rw [levelDist_uniformCubeMeasure_real_singleton]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- The maximum level probability under `BooleanFunction.uniformCubeMeasure (Fin n)` equals
`(n.choose (n / 2)) / 2 ^ n`. -/
theorem sup'_range_uniformCubeMeasure_cubeWeight (n : ℕ) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun ℓ ↦ (BooleanFunction.uniformCubeMeasure (Fin n)).real {z | cubeWeight z = ℓ}) =
      (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
  simp_rw [uniformCubeMeasure_real_cubeWeight_eq]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ℓ _ ↦ ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_middle ℓ n)) (by positivity)
  · exact Finset.le_sup' (fun ℓ ↦ (n.choose ℓ : ℝ) / (2 : ℝ) ^ n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n 2)))

/-- **Classical LYM inequality**, deduced directly by specializing
`Papers.arxiv_2509_01160.product_measure_lym_inequality_finset` to
`BooleanFunction.uniformCubeMeasure (Fin n)`. -/
theorem classical_lym_of_product_measure {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    ∑ ℓ ∈ Finset.range (n + 1), (#(𝒜.filter (·.card = ℓ)) : ℝ) / (n.choose ℓ : ℝ) ≤ 1 := by
  simp_rw [← levelDist_uniformCubeMeasure_real_finset n _ 𝒜]
  exact product_measure_lym_inequality_finset
    (isNontrivialProductMeasure_uniformCubeMeasure n)
    (iIndepFun_eval_uniformCubeMeasure n) h𝒜

/-- **Classical Sperner's theorem (real form)**, deduced directly from
`Papers.arxiv_2509_01160.product_measure_sperner` at
`BooleanFunction.uniformCubeMeasure (Fin n)` and `Nat.choose_le_middle`. -/
theorem classical_sperner_real_of_product_measure {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    (#𝒜 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
  let ψ : Finset (Fin n) → Fin n → Bool := (BooleanFunction.boolSupportOrderIso (Fin n)).symm
  let A : Set (Fin n → Bool) := ψ '' (𝒜 : Set (Finset (Fin n)))
  have hA_anti : IsAntichain (· ≤ ·) A := by
    rw [isAntichain_le_iff_image_boolSupport]
    simpa [A, Set.image_image, ψ, boolSupport_symm_boolSupportOrderIso] using h𝒜
  have hsperner := product_measure_sperner
    (isNontrivialProductMeasure_uniformCubeMeasure n)
    (iIndepFun_eval_uniformCubeMeasure n) hA_anti
  have hA_eq : A = ((𝒜.image ψ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
    simp [A]
  have hA_meas : (BooleanFunction.uniformCubeMeasure (Fin n)).real A = (#𝒜 : ℝ) / (2 : ℝ) ^ n := by
    classical
    rw [hA_eq, measureReal_eq_sum_ite_singleton]
    have hsum :
        ∑ z : Fin n → Bool,
            (if z ∈ ((𝒜.image ψ : Finset (Fin n → Bool)) : Set (Fin n → Bool)) then
              (BooleanFunction.uniformCubeMeasure (Fin n)).real {z} else 0) =
          ∑ z ∈ 𝒜.image ψ, (1 / (2 : ℝ) ^ n) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun z _ ↦ uniformCubeMeasure_real_singleton n z
      ext z
      simp
    rw [hsum, Finset.sum_const,
      Finset.card_image_of_injective 𝒜
        (BooleanFunction.boolSupportOrderIso (Fin n)).symm.injective,
      nsmul_eq_mul, mul_one_div]
  rw [hA_meas, sup'_range_uniformCubeMeasure_cubeWeight] at hsperner
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hsperner

/-- **Classical Sperner's theorem (`ℕ` form)**, deduced from
`Papers.arxiv_2509_01160.product_measure_sperner` at
`BooleanFunction.uniformCubeMeasure (Fin n)` and `Nat.choose_le_middle`. -/
theorem classical_sperner_of_product_measure {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    #𝒜 ≤ n.choose (n / 2) :=
  Nat.cast_le.mp (classical_sperner_real_of_product_measure h𝒜)

end ClassicalUniform

/-! ### Anti-concentration for product measures and combined antichain bounds -/

section AntiConcentration

private lemma prodCubeStdDev_eq_poissonBinomialStdDev {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] :
    prodCubeStdDev P = poissonBinomialStdDev (prodMarginalProb P) := by
  rw [prodCubeStdDev_def, prodCubeVar_def, poissonBinomialStdDev_def, poissonBinomialVar_def]

/-- **Product-measure anti-concentration (unguarded multiplicative form)**: for every `n : ℕ`
and every product probability measure `P` on `Fin n → Bool` (including degenerate `σ_P = 0`),
`prodCubeStdDev P * max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ} ≤ √π / (2 √2)`. -/
theorem product_measure_anticoncentration_mul {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    prodCubeStdDev P *
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
      Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
  rcases eq_or_lt_of_le (prodCubeStdDev_nonneg P) with hσ0 | hσ
  · rw [← hσ0, zero_mul]
    positivity
  · have hσ_pb : 0 < poissonBinomialStdDev (prodMarginalProb P) := by
      rwa [← prodCubeStdDev_eq_poissonBinomialStdDev]
    have hsup :
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
          (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / prodCubeStdDev P := by
      refine Finset.sup'_le _ _ fun ℓ _ ↦ ?_
      rw [measureReal_cubeWeight_eq hindep ℓ, prodCubeStdDev_eq_poissonBinomialStdDev]
      exact poissonBinomialMeasure_real_singleton_le_div_stdDev hσ_pb ℓ
    rw [mul_comm]
    exact (le_div_iff₀ hσ).mp hsup

/-- **Product-measure anti-concentration (division form)**: for every product probability measure
`P` on `Fin n → Bool` with `0 < prodCubeStdDev P`,
`max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ} ≤ (√π / (2 √2)) / prodCubeStdDev P`. -/
theorem product_measure_anticoncentration {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (hσ : 0 < prodCubeStdDev P) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / prodCubeStdDev P :=
  (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact product_measure_anticoncentration_mul hindep)

/-- **Product-measure anti-concentration (`\label{thm:anticon}`, existential constant form)**:
there exists a universal constant `C₁ > 0` such that every product distribution `P` on
`Fin n → Bool` with `0 < prodCubeStdDev P` satisfies
`max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ} ≤ C₁ / prodCubeStdDev P`. -/
theorem product_measure_anticoncentration_exists :
    ∃ C₁ > (0 : ℝ), ∀ (n : ℕ) (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P],
      iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P →
      0 < prodCubeStdDev P →
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
        C₁ / prodCubeStdDev P :=
  ⟨Real.sqrt Real.pi / (2 * Real.sqrt 2), by positivity,
    fun _ _ _ hindep hσ ↦ product_measure_anticoncentration hindep hσ⟩

/-- **Product-measure anti-concentration for non-trivial measures (`n > 0`)**: for every
non-trivial product probability measure `P` on `Fin n → Bool` with `0 < n`,
`max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ} ≤ (√π / (2 √2)) / prodCubeStdDev P`. -/
theorem product_measure_anticoncentration_of_nontrivial {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) (hn : 0 < n)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / prodCubeStdDev P :=
  product_measure_anticoncentration hindep (hP.prodCubeStdDev_pos hn)

/-- **Combined Sperner and anti-concentration antichain bound (multiplicative form)**: for every
non-trivial product probability measure `P` on `Fin n → Bool` and every `(· ≤ ·)`-antichain `A`,
`prodCubeStdDev P * P.real A ≤ √π / (2 √2)`. -/
theorem product_measure_sperner_anticoncentration_mul {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {A : Set (Fin n → Bool)} (hA : IsAntichain (· ≤ ·) A) :
    prodCubeStdDev P * P.real A ≤ Real.sqrt Real.pi / (2 * Real.sqrt 2) :=
  (mul_le_mul_of_nonneg_left (product_measure_sperner hP hindep hA)
    (prodCubeStdDev_nonneg P)).trans (product_measure_anticoncentration_mul hindep)

/-- **Combined Sperner and anti-concentration antichain bound**: for every non-trivial product
probability measure `P` on `Fin n → Bool` with `0 < n` and every `(· ≤ ·)`-antichain `A`,
`P.real A ≤ (√π / (2 √2)) / prodCubeStdDev P`. -/
theorem product_measure_sperner_anticoncentration {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) (hn : 0 < n)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {A : Set (Fin n → Bool)} (hA : IsAntichain (· ≤ ·) A) :
    P.real A ≤ (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / prodCubeStdDev P :=
  (product_measure_sperner hP hindep hA).trans
    (product_measure_anticoncentration_of_nontrivial hP hn hindep)

end AntiConcentration

/-! ### Asymptotically sharp `1 / √(2π) + ε` anti-concentration -/

section AsymptoticAntiConcentration

/-- **Asymptotically sharp product-measure anti-concentration (division form, `Remark`)**:
for every `ε > 0`, there exists a uniform threshold `σ₀ > 0` such that every product probability
measure `P` on `Fin n → Bool` with `σ₀ ≤ prodCubeStdDev P` satisfies
`max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ} ≤ (1 / √(2π) + ε) / prodCubeStdDev P`. -/
theorem product_measure_anticoncentration_asymptotic :
    ∀ ε > (0 : ℝ), ∃ σ₀ > (0 : ℝ), ∀ (n : ℕ) (P : Measure (Fin n → Bool))
      [IsProbabilityMeasure P],
      iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P →
      σ₀ ≤ prodCubeStdDev P →
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
        (1 / Real.sqrt (2 * Real.pi) + ε) / prodCubeStdDev P := by
  intro ε hε
  obtain ⟨σ₀, hσ₀_pos, hbound⟩ :=
    exists_stdDev_ge_poissonBinomialMeasure_real_singleton_le.{0} ε hε
  refine ⟨σ₀, hσ₀_pos, fun n P _ hindep hσ_ge ↦ ?_⟩
  refine Finset.sup'_le _ _ fun ℓ _ ↦ ?_
  rw [measureReal_cubeWeight_eq hindep ℓ, prodCubeStdDev_eq_poissonBinomialStdDev]
  exact hbound (prodMarginalProb P) ℓ
    (by rwa [← prodCubeStdDev_eq_poissonBinomialStdDev])

/-- **Asymptotically sharp product-measure anti-concentration (multiplicative form, `Remark`)**:
for every `ε > 0`, there exists a uniform threshold `σ₀ > 0` such that every product probability
measure `P` on `Fin n → Bool` with `σ₀ ≤ prodCubeStdDev P` satisfies
`prodCubeStdDev P * max_{ℓ ≤ n} P.real {z | cubeWeight z = ℓ} ≤ 1 / √(2π) + ε`. -/
theorem product_measure_anticoncentration_asymptotic_mul :
    ∀ ε > (0 : ℝ), ∃ σ₀ > (0 : ℝ), ∀ (n : ℕ) (P : Measure (Fin n → Bool))
      [IsProbabilityMeasure P],
      iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P →
      σ₀ ≤ prodCubeStdDev P →
      prodCubeStdDev P *
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ≤
        1 / Real.sqrt (2 * Real.pi) + ε := by
  intro ε hε
  obtain ⟨σ₀, hσ₀_pos, hbound⟩ := product_measure_anticoncentration_asymptotic ε hε
  refine ⟨σ₀, hσ₀_pos, fun n P _ hindep hσ_ge ↦ ?_⟩
  have hσ : 0 < prodCubeStdDev P := hσ₀_pos.trans_le hσ_ge
  rw [mul_comm]
  exact (le_div_iff₀ hσ).mp (hbound n P hindep hσ_ge)

end AsymptoticAntiConcentration

/-! ### Domain-authentic joint non-vacuity and sharpness witness -/

section Witnesses

/-- Domain-authentic joint non-vacuity witness on `Fin 3 → Bool` with asymmetric marginals
`p = ![1/2, 1/3, 1/4]` and non-uniform-weight antichain
`A = {(boolSupportOrderIso (Fin 3)).symm {0}, (boolSupportOrderIso (Fin 3)).symm {1, 2}}`: verifies
joint satisfiability of `iIndepFun`, `IsNontrivialProductMeasure`, `0 < prodCubeStdDev P`,
`IsAntichain (· ≤ ·) A`, distinct vertex weights `1` and `2`, `0 < P.real A = 7 / 24`, the strict
LYM sum `47 / 66 < 1`, the maximum level mass `11 / 24`, and simultaneous applicability of
`product_measure_lym_inequality`, `product_measure_sperner`, and
`product_measure_sperner_anticoncentration`. -/
theorem spernerLYM_fin3_joint_witness :
    let p : Fin 3 → unitInterval :=
      ![⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 3, by norm_num, by norm_num⟩,
        ⟨1 / 4, by norm_num, by norm_num⟩]
    let P : Measure (Fin 3 → Bool) := Measure.pi fun j ↦ Ber(true, false, p j)
    let ψ : Finset (Fin 3) → Fin 3 → Bool := (BooleanFunction.boolSupportOrderIso (Fin 3)).symm
    let A : Set (Fin 3 → Bool) := {ψ {0}, ψ {1, 2}}
    ∃ (hP : IsNontrivialProductMeasure P)
      (hindep : iIndepFun (fun (j : Fin 3) (z : Fin 3 → Bool) ↦ z j) P),
      0 < prodCubeStdDev P ∧
      IsAntichain (· ≤ ·) A ∧
      cubeWeight (ψ ({0} : Finset (Fin 3))) = 1 ∧
      cubeWeight (ψ ({1, 2} : Finset (Fin 3))) = 2 ∧
      0 < P.real A ∧
      P.real A = 7 / 24 ∧
      (∑ ℓ ∈ Finset.range 4, (P[|{z | cubeWeight z = ℓ}]).real A) = 47 / 66 ∧
      (∑ ℓ ∈ Finset.range 4, (P[|{z | cubeWeight z = ℓ}]).real A) < 1 ∧
      ((Finset.range 4).sup' Finset.nonempty_range_add_one
        fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) = 11 / 24 ∧
      (∑ ℓ ∈ Finset.range 4, (P[|{z | cubeWeight z = ℓ}]).real A) ≤ 1 ∧
      P.real A ≤ ((Finset.range 4).sup' Finset.nonempty_range_add_one
        fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) ∧
      P.real A ≤ (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / prodCubeStdDev P := by
  intro p P ψ A
  have hindep : iIndepFun (fun (j : Fin 3) (z : Fin 3 → Bool) ↦ z j) P :=
    iIndepFun_eval_pi_boolBernoulliMeasure p
  have hp0 : (prodMarginalProb P 0 : ℝ) = 1 / 2 := by simp [P, p]
  have hp1 : (prodMarginalProb P 1 : ℝ) = 1 / 3 := by simp [P, p]
  have hp2 : (prodMarginalProb P 2 : ℝ) = 1 / 4 := by simp [P, p]
  have hP : IsNontrivialProductMeasure P := by
    rw [isNontrivialProductMeasure_iff]
    intro j
    have hpj : (prodMarginalProb P j : ℝ) = (p j : ℝ) := by simp [P]
    rw [hpj]
    fin_cases j <;> norm_num [p]
  have hσ : 0 < prodCubeStdDev P := hP.prodCubeStdDev_pos (by positivity)
  have hA_img :
      BooleanFunction.boolSupport '' A =
        ({({0} : Finset (Fin 3)), {1, 2}} : Set (Finset (Fin 3))) := by
    ext s
    simp [A, ψ]
  have hA_fin : IsAntichain (· ⊆ ·) ({({0} : Finset (Fin 3)), {1, 2}} : Set (Finset (Fin 3))) := by
    intro s hs t ht hne hsub
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))) (by decide)
    · exact hne rfl
  have hA : IsAntichain (· ≤ ·) A := by
    rw [isAntichain_le_iff_image_boolSupport, hA_img]
    exact hA_fin
  have hw0 : cubeWeight (ψ ({0} : Finset (Fin 3))) = 1 := by
    rw [cubeWeight_symm_boolSupportOrderIso]
    decide
  have hw12 : cubeWeight (ψ ({1, 2} : Finset (Fin 3))) = 2 := by
    rw [cubeWeight_symm_boolSupportOrderIso]
    decide
  have hq0 : prodOdds P 0 = 1 := by rw [prodOdds_def, hp0]; norm_num
  have hq1 : prodOdds P 1 = 1 / 2 := by rw [prodOdds_def, hp1]; norm_num
  have hq2 : prodOdds P 2 = 1 / 3 := by rw [prodOdds_def, hp2]; norm_num
  have hprod_one_sub : ∏ j : Fin 3, (1 - (prodMarginalProb P j : ℝ)) = 1 / 4 := by
    rw [Fin.prod_univ_three, hp0, hp1, hp2]
    norm_num
  have hg1 : ((Finset.univ : Finset (Fin 3)).val.map (prodOdds P)).esymm 1 = 11 / 6 := by
    rw [esymm_map_prodOdds_one, Fin.sum_univ_three, hq0, hq1, hq2]
    norm_num
  have hg2 : ((Finset.univ : Finset (Fin 3)).val.map (prodOdds P)).esymm 2 = 1 := by
    rw [Finset.esymm_map_val,
      (by decide : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}}),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      hq0, hq1, hq2]
    norm_num
  have hg3 : ((Finset.univ : Finset (Fin 3)).val.map (prodOdds P)).esymm 3 = 1 / 6 := by
    rw [esymm_map_prodOdds_self, Fin.prod_univ_three, hq0, hq1, hq2]
    norm_num
  have hPA : P.real A = 7 / 24 := by
    have hdisj : Disjoint ({ψ ({0} : Finset (Fin 3))} : Set (Fin 3 → Bool))
        {ψ ({1, 2} : Finset (Fin 3))} :=
      Set.disjoint_singleton.mpr
        ((BooleanFunction.boolSupportOrderIso (Fin 3)).symm.injective.ne (by decide))
    have hU : A = ({ψ ({0} : Finset (Fin 3))} : Set (Fin 3 → Bool)) ∪
        {ψ ({1, 2} : Finset (Fin 3))} := rfl
    rw [hU, measureReal_union hdisj MeasurableSet.of_discrete,
      measureReal_singleton_eq_prod_one_sub_mul_prod_odds hP hindep {0},
      measureReal_singleton_eq_prod_one_sub_mul_prod_odds hP hindep {1, 2},
      hprod_one_sub, Finset.prod_singleton, Finset.prod_pair (by decide), hq0, hq1, hq2]
    norm_num
  have hcond_eq : ∀ ℓ : ℕ, (P[|{z | cubeWeight z = ℓ}]).real A =
      (levelDist P ℓ).real {({0} : Finset (Fin 3))} +
        (levelDist P ℓ).real {({1, 2} : Finset (Fin 3))} := by
    intro ℓ
    rw [← levelDist_real_image_boolSupport P ℓ A, hA_img]
    have hset : ({({0} : Finset (Fin 3)), {1, 2}} : Set (Finset (Fin 3))) =
        (({({0} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))) :
          Set (Finset (Fin 3))) := by
      simp
    rw [hset, levelDist_real_finset, Finset.sum_pair (by decide)]
  have hcond1 : (P[|{z | cubeWeight z = 1}]).real A = 6 / 11 := by
    rw [hcond_eq 1, levelDist_real_singleton_eq_div_esymm hP hindep 1 {0},
      levelDist_real_singleton_eq_div_esymm hP hindep 1 {1, 2},
      ite_eq_left (by decide : ({0} : Finset (Fin 3)).card = 1),
      ite_eq_right (by decide : ({1, 2} : Finset (Fin 3)).card ≠ 1),
      Finset.prod_singleton, hq0, hg1]
    norm_num
  have hcond2 : (P[|{z | cubeWeight z = 2}]).real A = 1 / 6 := by
    rw [hcond_eq 2, levelDist_real_singleton_eq_div_esymm hP hindep 2 {0},
      levelDist_real_singleton_eq_div_esymm hP hindep 2 {1, 2},
      ite_eq_right (by decide : ({0} : Finset (Fin 3)).card ≠ 2),
      ite_eq_left (by decide : ({1, 2} : Finset (Fin 3)).card = 2),
      Finset.prod_pair (by decide), hq1, hq2, hg2]
    norm_num
  have hcond0 : (P[|{z | cubeWeight z = 0}]).real A = 0 := by
    rw [hcond_eq 0, levelDist_real_singleton_eq_div_esymm hP hindep 0 {0},
      levelDist_real_singleton_eq_div_esymm hP hindep 0 {1, 2},
      ite_eq_right (by decide : ({0} : Finset (Fin 3)).card ≠ 0),
      ite_eq_right (by decide : ({1, 2} : Finset (Fin 3)).card ≠ 0), zero_add]
  have hcond3 : (P[|{z | cubeWeight z = 3}]).real A = 0 := by
    rw [hcond_eq 3, levelDist_real_singleton_eq_div_esymm hP hindep 3 {0},
      levelDist_real_singleton_eq_div_esymm hP hindep 3 {1, 2},
      ite_eq_right (by decide : ({0} : Finset (Fin 3)).card ≠ 3),
      ite_eq_right (by decide : ({1, 2} : Finset (Fin 3)).card ≠ 3), zero_add]
  have hLYM_val : (∑ ℓ ∈ Finset.range 4, (P[|{z | cubeWeight z = ℓ}]).real A) = 47 / 66 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hcond0, hcond1, hcond2, hcond3]
    norm_num
  have hL0 : P.real {z | cubeWeight z = 0} = 1 / 4 := by
    rw [measureReal_cubeWeight_eq_prod_one_sub_mul_esymm hP hindep 0,
      hprod_one_sub, Multiset.esymm_zero, mul_one]
  have hL1 : P.real {z | cubeWeight z = 1} = 11 / 24 := by
    rw [measureReal_cubeWeight_eq_prod_one_sub_mul_esymm hP hindep 1,
      hprod_one_sub, hg1]
    norm_num
  have hL2 : P.real {z | cubeWeight z = 2} = 1 / 4 := by
    rw [measureReal_cubeWeight_eq_prod_one_sub_mul_esymm hP hindep 2,
      hprod_one_sub, hg2, mul_one]
  have hL3 : P.real {z | cubeWeight z = 3} = 1 / 24 := by
    rw [measureReal_cubeWeight_eq_prod_one_sub_mul_esymm hP hindep 3,
      hprod_one_sub, hg3]
    norm_num
  have hsup : ((Finset.range 4).sup' Finset.nonempty_range_add_one
      fun ℓ ↦ P.real {z | cubeWeight z = ℓ}) = 11 / 24 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range] at hℓ
      interval_cases ℓ
      · rw [hL0]; norm_num
      · rw [hL1]
      · rw [hL2]; norm_num
      · rw [hL3]; norm_num
    · rw [← hL1]
      exact Finset.le_sup' (fun ℓ ↦ P.real {z | cubeWeight z = ℓ})
        (Finset.mem_range.mpr (by decide))
  refine ⟨hP, hindep, hσ, hA, hw0, hw12, by rw [hPA]; positivity, hPA, hLYM_val,
    by rw [hLYM_val]; norm_num, hsup,
    product_measure_lym_inequality hP hindep hA,
    product_measure_sperner hP hindep hA,
    product_measure_sperner_anticoncentration hP (by positivity) hindep hA⟩

end Witnesses

end Papers.arxiv_2509_01160
