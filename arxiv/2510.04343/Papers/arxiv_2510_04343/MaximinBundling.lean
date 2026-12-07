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

public import Papers.arxiv_2510_04343.BenchmarkAndBinomial

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Maximin Bundling Theorem and Mean–MAD Sum Concentration

This module formalizes the maximin deterministic grand-bundling revenue problem, the one-sided
Chebyshev inequality, the upper-tail partial expectation over mean–MAD ambiguity sets, the
one-sided concentration lower bound for sums of independent mean–MAD random variables, the sharp
upper bound `μ - d / 2` via two-point extremal product laws, asymptotic convergence of the
normalized maximin bundling value along `optPriceStar`, and weak duality bounds from Section 3.1
and Section 5 of van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.maximinBundlingRevenue`,
  `Papers.arxiv_2510_04343.minimaxBundlingRevenue`,
  `Papers.arxiv_2510_04343.maximinRevenue`: normalized maximin deterministic bundling revenue,
  minimax deterministic bundling revenue, and general maximin truthful mechanism revenue.
- `Papers.arxiv_2510_04343.chebyshev_sum_le`: one-sided Chebyshev upper bound for sums of
  pairwise independent square-integrable random variables (`Lemma `).
- `Papers.arxiv_2510_04343.sup_tail_expectation_eq`,
  `Papers.arxiv_2510_04343.sup_tail_expectation_eq_of_ge_tau2`,
  `Papers.arxiv_2510_04343.erratum_prop_tails`,
  `Papers.arxiv_2510_04343.erratum_prop_tails_at_witness`: exact supremum
  `min μ (d / (2 * (t - μ)) * μ + d / 2)` of upper-tail partial expectation over
  `ProbabilityTheory.meanMadAmbiguitySet μ d`, sharp equality above `μ + d * μ / (2 * μ - d)`, and
  counterexample on `[μ + d / 2, μ + d * μ / (2 * μ - d))` (`Lemma `).
- `Papers.arxiv_2510_04343.bundling_tail_prob_ge`,
  `Papers.arxiv_2510_04343.inf_bundling_tail_prob_ge`: pointwise and worst-case one-sided
  polynomial tail concentration lower bound `1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4)`
  for independent mean–MAD product laws (`Proposition `).
- `Papers.arxiv_2510_04343.inf_bundlingRevenue_optPriceStar_div_ge`: worst-case normalized
  bundling revenue lower bound along the price sequence `optPriceStar m μ d`.
- `Papers.arxiv_2510_04343.inf_bundlingRevenue_div_le`,
  `Papers.arxiv_2510_04343.maximinBundlingRevenue_le`: finite-`m` upper bound `μ - d / 2` on
  normalized worst-case bundling revenue for every nonnegative bundle price and on the maximin
  bundling value.
- `Papers.arxiv_2510_04343.tendsto_inf_bundlingRevenue_optPriceStar_div`,
  `Papers.arxiv_2510_04343.tendsto_maximinBundlingRevenue`,
  `Papers.arxiv_2510_04343.maximinBundlingRevenue_liminf_ge`: asymptotic convergence of both the
  `optPriceStar` guarantee and `maximinBundlingRevenue` to `μ - d / 2` as `m → ∞`, and the
  corresponding `liminf` lower bound.
- `Papers.arxiv_2510_04343.maximinBundlingRevenue_le_maximinRevenue`,
  `Papers.arxiv_2510_04343.maximinBundlingRevenue_le_minimaxBundlingRevenue`: weak duality
  inequalities relating maximin bundling, general maximin truthful revenue, and minimax bundling.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 2.2 (`\eqref{eq:maxmin_intro}`, `\eqref{eq:minmax_intro}`) & Section 3.1:
    `maximinBundlingRevenue`, `minimaxBundlingRevenue`, `maximinRevenue`.
  - Section 5.1 (, Lemma ,
    Proposition , Lemma ): `chebyshev_sum_le`,
    `sup_tail_expectation_eq`, `sup_tail_expectation_eq_of_ge_tau2`, `bundling_tail_prob_ge`,
    `inf_bundling_tail_prob_ge`.
  - Section 5.2 (, `\eqref{eq:lower_maximin}`, `\eqref{eq:upper_maximin}`) &
    Section 3.1 (Theorem ): `inf_bundlingRevenue_optPriceStar_div_ge`,
    `inf_bundlingRevenue_div_le`, `maximinBundlingRevenue_le`,
    `tendsto_inf_bundlingRevenue_optPriceStar_div`, `tendsto_maximinBundlingRevenue`,
    `maximinBundlingRevenue_liminf_ge`, `maximinBundlingRevenue_le_maximinRevenue`,
    `maximinBundlingRevenue_le_minimaxBundlingRevenue`.

## Formalization Notes

- In `arXiv:2510.04343v2`, Lemma  (`Main.tex`, lines 556–563) states that for
  `t ≥ μ + d / 2`, `sup_{P ∈ 𝒫(μ, d)} E_P[X · 1_{≥ t}(X)] = d / (2 * (t - μ)) * μ + d / 2`. When
  `0 < d < 2 * μ` and `μ + d / 2 ≤ t < μ + d * μ / (2 * μ - d)`, the candidate two-point mass
  `1 - α = d / (2 * (t - μ))` gives `α < d / (2 * μ)` so `x(α) < 0` violates nonnegativity, and
  the true supremum is `μ < d / (2 * (t - μ)) * μ + d / 2` (`sup_tail_expectation_eq`,
  `erratum_prop_tails`, `erratum_prop_tails_at_witness`). Because Proposition
   uses Lemma  only as an upper bound (and evaluates it
  at `t = μ + d / (2 * ε) > μ + d * μ / (2 * μ - d)` where `sup_tail_expectation_eq_of_ge_tau2`
  holds with equality), Proposition  and Theorem  are
  unaffected.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### Maximin and Minimax Normalized Revenue Objectives -/

section RobustObjectives

/-- Normalized maximin deterministic grand-bundling expected revenue
`sup_{p ≥ 0} inf_{P ∈ meanMadProdSet m μ d} bundlingRevenue m p P / m`. -/
noncomputable def maximinBundlingRevenue (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨆ p : {p : ℝ // 0 ≤ p}, ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.maximinBundlingRevenue`. -/
lemma maximinBundlingRevenue_def (m : ℕ) (μ d : ℝ) :
    maximinBundlingRevenue m μ d =
      ⨆ p : {p : ℝ // 0 ≤ p}, ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m :=
  rfl

/-- Normalized minimax deterministic grand-bundling expected revenue
`inf_{P ∈ meanMadProdSet m μ d} sup_{p ≥ 0} bundlingRevenue m p P / m`. -/
noncomputable def minimaxBundlingRevenue (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨅ P : meanMadProdSet m μ d, ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.minimaxBundlingRevenue`. -/
lemma minimaxBundlingRevenue_def (m : ℕ) (μ d : ℝ) :
    minimaxBundlingRevenue m μ d =
      ⨅ P : meanMadProdSet m μ d, ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P.1 / m :=
  rfl

/-- Normalized maximin expected revenue over all truthful direct mechanisms
`sup_{A ∈ truthfulSet m} inf_{P ∈ meanMadProdSet m μ d} expectedRevenue A P / m`. -/
noncomputable def maximinRevenue (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨆ A : truthfulSet m, ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.maximinRevenue`. -/
lemma maximinRevenue_def (m : ℕ) (μ d : ℝ) :
    maximinRevenue m μ d =
      ⨆ A : truthfulSet m, ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m :=
  rfl

end RobustObjectives

/-! ### One-Sided Tail Concentration and `optPriceStar` Lower Bound -/

section TailConcentration

/-- One-sided Chebyshev upper bound (`Lemma `): for `1 ≤ m`, `0 < μ`, `0 < γ`,
and pairwise independent square-integrable random variables `X : Fin m → Ω → ℝ` on a probability
space `(Ω, P)` with `∫ ω, X i ω ∂P = μ` and `Var[X i; P] ≤ σ ^ 2` for all `i`,
`P.real {ω | ∑ i, X i ω ≤ (1 - γ) * m * μ} ≤ σ ^ 2 / ((γ * μ) ^ 2 * m)`. -/
theorem chebyshev_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hLp : ∀ i, MemLp (X i) 2 P) {μ σ γ : ℝ} (hμ : 0 < μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ) (hvar : ∀ i, Var[X i; P] ≤ σ ^ 2)
    (hγ : 0 < γ) :
    P.real {ω | ∑ i, X i ω ≤ (1 - γ) * m * μ} ≤ σ ^ 2 / ((γ * μ) ^ 2 * m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S : Ω → ℝ := ∑ i, X i
  have hS_Lp : MemLp S 2 P := memLp_finsetSum' Finset.univ fun i _ ↦ hLp i
  have hS_mean : P[S] = (m : ℝ) * μ := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hLp i).integrable one_le_two]
    simp [hmean]
  have hV_le : Var[S; P] ≤ (m : ℝ) * σ ^ 2 := by
    rw [IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hLp i)
      (fun i _ j _ hij ↦ hindep hij)]
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hvar i
  set a : ℝ := γ * (m : ℝ) * μ
  have ha_pos : 0 < a := mul_pos (mul_pos hγ hm_pos) hμ
  have hcant := ProbabilityTheory.measureReal_le_integral_sub_le_variance_div hS_Lp ha_pos
  have hset : {ω | ∑ i, X i ω ≤ (1 - γ) * m * μ} = {ω | S ω ≤ P[S] - a} := by
    rw [hS_mean]
    ext ω
    simp only [Set.mem_ofPred_eq, S, Finset.sum_apply, a]
    constructor <;> intro h <;> linarith
  rw [hset]
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
  have h1 : Var[S; P] / (Var[S; P] + a ^ 2) ≤ Var[S; P] / a ^ 2 :=
    div_le_div_of_nonneg_left (variance_nonneg S P) ha2_pos (by linarith [variance_nonneg S P])
  have h2 : Var[S; P] / a ^ 2 ≤ ((m : ℝ) * σ ^ 2) / a ^ 2 :=
    div_le_div_of_nonneg_right hV_le ha2_pos.le
  have h3 : ((m : ℝ) * σ ^ 2) / a ^ 2 = σ ^ 2 / ((γ * μ) ^ 2 * m) := by
    dsimp [a]
    field_simp [hm_pos.ne', hγ.ne', hμ.ne']
  exact hcant.trans ((h1.trans h2).trans_eq h3)

private lemma integral_mul_indicator_le_mean {P : Measure ℝ} {μ d : ℝ}
    (hP : P ∈ ProbabilityTheory.meanMadAmbiguitySet μ d) (t : ℝ) :
    ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P ≤ μ := by
  have : IsProbabilityMeasure P := hP.1
  rcases hP with ⟨_, hInt, hae_nn, hmean, _⟩
  have hint_ind : Integrable (fun x : ℝ ↦ x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x) P := by
    have heq : (fun x : ℝ ↦ x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x) =
        Set.indicator (Set.Ici t) id := by
      ext x
      by_cases hx : x ∈ Set.Ici t <;> simp [hx]
    rw [heq]
    exact hInt.indicator measurableSet_Ici
  rw [← hmean]
  refine integral_mono_ae hint_ind hInt (hae_nn.mono fun x hx ↦ ?_)
  by_cases hxt : x ∈ Set.Ici t <;> simp [hxt, hx]

private lemma bddAbove_tail_expectation (μ d t : ℝ) :
    BddAbove (Set.range fun P : ProbabilityTheory.meanMadAmbiguitySet μ d ↦
      ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P.1) :=
  ⟨max 0 μ, Set.forall_mem_range.mpr fun P ↦
    (integral_mul_indicator_le_mean P.2 t).trans (le_max_right 0 μ)⟩

/-- Exact supremum of the upper-tail partial expectation over
`ProbabilityTheory.meanMadAmbiguitySet μ d` (`Lemma `): for `0 < μ`,
`0 ≤ d < 2 * μ`, and `μ < t`,
`⨆ P : meanMadAmbiguitySet μ d, ∫ x, x * 1_{≥ t}(x) ∂P = min μ (d / (2 * (t - μ)) * μ + d / 2)`. -/
theorem sup_tail_expectation_eq {μ d t : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) (ht : μ < t) :
    (⨆ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P.1) =
      min μ (d / (2 * (t - μ)) * μ + d / 2) := by
  have : Nonempty (ProbabilityTheory.meanMadAmbiguitySet μ d) :=
    ((ProbabilityTheory.nonempty_meanMadAmbiguitySet_iff hμ).mpr ⟨hd, hd_lt⟩).to_subtype
  refine le_antisymm (ciSup_le fun P ↦ le_min (integral_mul_indicator_le_mean P.2 t)
    (ProbabilityTheory.integral_mul_indicator_Ici_le_of_mem_meanMadUpper
      (ProbabilityTheory.meanMadAmbiguitySet_subset_meanMadUpperAmbiguitySet μ d P.2) ht)) ?_
  rcases le_or_gt (μ + d / (2 * (1 - d / (2 * μ)))) t with hge | hlt
  · obtain ⟨P₀, hP₀, heq₀⟩ :=
      ProbabilityTheory.exists_twoPointMeanMadMeasure_setIntegral_id_Ici_eq hμ hd hd_lt ht hge
    have hind_eq : ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P₀ =
        ∫ x in Set.Ici t, x ∂P₀ := by
      have hf : (fun x : ℝ ↦ x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x) =
          Set.indicator (Set.Ici t) id := by
        ext x
        by_cases hx : x ∈ Set.Ici t <;> simp [hx]
      rw [hf, integral_indicator measurableSet_Ici]
      rfl
    exact (min_le_right _ _).trans
      ((heq₀.symm.trans hind_eq.symm).le.trans
        (le_ciSup (bddAbove_tail_expectation μ d t) ⟨P₀, hP₀⟩))
  · have hd_pos : 0 < d := by
      rcases eq_or_lt_of_le hd with rfl | hpos
      · simp at hlt
        linarith
      · exact hpos
    let α : ℝ := d / (2 * μ)
    have hα_nn : 0 ≤ α := by positivity
    have hα_lt : α < 1 := (div_lt_one (by positivity)).mpr hd_lt
    let P₀ : Measure ℝ := ProbabilityTheory.twoPointMeanMadMeasure μ d α
    have hP₀ : P₀ ∈ ProbabilityTheory.meanMadAmbiguitySet μ d :=
      ProbabilityTheory.twoPointMeanMadMeasure_mem_meanMadAmbiguitySet hd le_rfl hα_lt hμ
    have hx₀ : μ - d / (2 * α) = 0 := by
      dsimp [α]
      field_simp [hμ.ne', hd_pos.ne']
      ring
    have hy_mem : μ + d / (2 * (1 - α)) ∈ Set.Ici t := hlt.le
    have hval : ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P₀ = μ := by
      rw [ProbabilityTheory.integral_twoPointMeanMadMeasure hα_nn hα_lt.le]
      rw [hx₀, smul_eq_mul, smul_eq_mul, zero_mul, mul_zero, zero_add,
        Set.indicator_of_mem hy_mem, mul_one]
      have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
      dsimp [α] at h1α ⊢
      field_simp [hμ.ne', h1α]
      ring
    exact (min_le_left _ _).trans
      (hval.symm.le.trans (le_ciSup (bddAbove_tail_expectation μ d t) ⟨P₀, hP₀⟩))

/-- Repaired equality for `Lemma ` above the feasibility threshold
`τ₂ = μ + d * μ / (2 * μ - d)`: for `0 < μ`, `0 ≤ d < 2 * μ`, `μ < t`, and
`μ + d * μ / (2 * μ - d) ≤ t`,
`⨆ P : meanMadAmbiguitySet μ d, ∫ x, x * 1_{≥ t}(x) ∂P = d / (2 * (t - μ)) * μ + d / 2`. -/
theorem sup_tail_expectation_eq_of_ge_tau2 {μ d t : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) (ht_gt : μ < t) (ht : μ + d * μ / (2 * μ - d) ≤ t) :
    (⨆ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P.1) =
      d / (2 * (t - μ)) * μ + d / 2 := by
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd_lt
  have htμ : 0 < t - μ := sub_pos.mpr ht_gt
  rw [sup_tail_expectation_eq hμ hd hd_lt ht_gt, min_eq_right]
  have hmul : d * μ ≤ (t - μ) * (2 * μ - d) := (div_le_iff₀ h2μd).mp (by linarith)
  have hdiv : d * μ / (2 * (t - μ)) ≤ μ - d / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith [show d / (2 * (t - μ)) * μ = d * μ / (2 * (t - μ)) by ring]

/-- On the nonempty interval `μ + d / 2 ≤ t < μ + d * μ / (2 * μ - d)` (`0 < d < 2 * μ`), the
printed formula `d / (2 * (t - μ)) * μ + d / 2` in `Lemma ` strictly exceeds the
true supremum `μ`. -/
theorem erratum_prop_tails {μ d t : ℝ} (hd_pos : 0 < d) (hd_lt : d < 2 * μ)
    (ht_low : μ + d / 2 ≤ t) (ht_high : t < μ + d * μ / (2 * μ - d)) :
    (⨆ P : ProbabilityTheory.meanMadAmbiguitySet μ d,
        ∫ x, x * Set.indicator (Set.Ici t) (fun _ ↦ (1 : ℝ)) x ∂P.1) = μ ∧
      μ < d / (2 * (t - μ)) * μ + d / 2 := by
  have hμ : 0 < μ := by linarith
  have ht_gt : μ < t := by linarith
  have h2μd : 0 < 2 * μ - d := sub_pos.mpr hd_lt
  have htμ : 0 < t - μ := sub_pos.mpr ht_gt
  have hmul : (t - μ) * (2 * μ - d) < d * μ := (lt_div_iff₀ h2μd).mp (by linarith)
  have hgt : μ < d / (2 * (t - μ)) * μ + d / 2 := by
    have hdiv : μ - d / 2 < d * μ / (2 * (t - μ)) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show d / (2 * (t - μ)) * μ = d * μ / (2 * (t - μ)) by ring]
  rw [sup_tail_expectation_eq hμ hd_pos.le hd_lt ht_gt, min_eq_left hgt.le]
  exact ⟨rfl, hgt⟩

/-- Concrete interior counterexample at `(μ, d, t) = (1, 1, 7 / 4)` refuting
`Lemma ` as printed for `t ≥ μ + d / 2`: here `0 < μ`, `0 < d < 2 * μ`, and
`μ + d / 2 = 3 / 2 < 7 / 4 = t`, yet the true supremum over `meanMadAmbiguitySet 1 1` is `1` while
`d / (2 * (t - μ)) * μ + d / 2 = 7 / 6`. -/
theorem erratum_prop_tails_at_witness :
    (⨆ P : ProbabilityTheory.meanMadAmbiguitySet 1 1,
        ∫ x, x * Set.indicator (Set.Ici (7 / 4)) (fun _ ↦ (1 : ℝ)) x ∂P.1) = 1 ∧
      (1 : ℝ) / (2 * (7 / 4 - 1)) * 1 + 1 / 2 = 7 / 6 ∧
      (⨆ P : ProbabilityTheory.meanMadAmbiguitySet 1 1,
          ∫ x, x * Set.indicator (Set.Ici (7 / 4)) (fun _ ↦ (1 : ℝ)) x ∂P.1) ≠
        (1 : ℝ) / (2 * (7 / 4 - 1)) * 1 + 1 / 2 := by
  have herr := erratum_prop_tails (μ := 1) (d := 1) (t := 7 / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num)
  refine ⟨herr.1, by norm_num, ?_⟩
  rw [herr.1]
  norm_num

/-- One-sided tail concentration lower bound for sums of independent nonnegative random variables
with mean `μ` and mean absolute deviation `d`. -/
theorem bundling_tail_prob_ge {m : ℕ} (hm : 1 ≤ m) {μ d ε : ℝ} (hμ : 0 < μ)
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hε0 : 0 < ε)
    (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4) ≤
      (Measure.pi P).real {v | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, v i} :=
  ProbabilityTheory.measureReal_sum_ge_of_mem_meanMad hm
    ((mem_meanMadProdSet_iff).mp hP) hμ hd hd_lt hε0 hε1

/-- Worst-case one-sided concentration bound (`Proposition `,
`\eqref{eq:concentration}`): for `1 ≤ m`, `0 < μ`, `0 ≤ d < 2 * μ`, and
`0 < ε ≤ (1 / 2) * (1 - d / (2 * μ))`, the infimum over `meanMadProdSet m μ d` of the lower-tail
sum probability is at least `1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4)`. -/
theorem inf_bundling_tail_prob_ge {m : ℕ} (hm : 1 ≤ m) {μ d ε : ℝ} (hμ : 0 < μ)
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hε0 : 0 < ε)
    (hε1 : ε ≤ (1 / 2) * (1 - d / (2 * μ))) :
    1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * ε ^ 4) ≤
      ⨅ P : meanMadProdSet m μ d,
        (Measure.pi P.1).real {v | (1 - ε) ^ 2 * m * (μ - d / (2 * (1 - ε))) ≤ ∑ i, v i} := by
  have : Nonempty (meanMadProdSet m μ d) :=
    ((nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩).to_subtype
  exact le_ciInf fun P ↦ bundling_tail_prob_ge hm hμ hd hd_lt hε0 hε1 P.2

/-- Worst-case normalized bundling revenue lower bound at the price sequence `optPriceStar m μ d`
for `1 ≤ m` and `0 ≤ d < 2 * μ`. -/
theorem inf_bundlingRevenue_optPriceStar_div_ge {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    (optPriceStar m μ d / m) *
        (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * epsStar m μ d ^ 4)) ≤
      ⨅ P : meanMadProdSet m μ d, bundlingRevenue m (optPriceStar m μ d) P.1 / m := by
  have hμ : 0 < μ := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (meanMadProdSet m μ d) :=
    ((nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩).to_subtype
  have hp_pos : 0 < optPriceStar m μ d := optPriceStar_pos hm hμ hd hd_lt
  have hε0 : 0 < epsStar m μ d := epsStar_pos hm hμ hd_lt
  have hε1 : epsStar m μ d ≤ (1 / 2) * (1 - d / (2 * μ)) :=
    epsStar_le_half_one_sub m hμ hd_lt
  refine le_ciInf fun P ↦ ?_
  have htail := bundling_tail_prob_ge hm hμ hd hd_lt hε0 hε1 P.2
  rw [← optPriceStar_def m μ d] at htail
  have hmul : (optPriceStar m μ d / m) *
      (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / (m * epsStar m μ d ^ 4)) ≤
      (optPriceStar m μ d / m) *
        (Measure.pi P.1).real {v | optPriceStar m μ d ≤ ∑ i, v i} :=
    mul_le_mul_of_nonneg_left htail (div_nonneg hp_pos.le hm_pos.le)
  have hrev : (optPriceStar m μ d / m) *
      (Measure.pi P.1).real {v | optPriceStar m μ d ≤ ∑ i, v i} =
      bundlingRevenue m (optPriceStar m μ d) P.1 / m := by
    rw [bundlingRevenue_def]
    ring
  exact hmul.trans_eq hrev

end TailConcentration

/-! ### Sharp Upper Bound `μ - d / 2` for Deterministic Bundling -/

section MaximinUpperBound

private lemma inf_bundlingRevenue_div_le_of_lt {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ}
    (hμ : 0 < μ) (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (p : {p : ℝ // 0 ≤ p})
    (hp : p.1 < (m : ℝ) * (μ - d / 2)) :
    (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) ≤ μ - d / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨P₀, hP₀⟩ := (nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩
  have hBdd : BddBelow (Set.range fun P : meanMadProdSet m μ d ↦ bundlingRevenue m p.1 P.1 / m) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦ div_nonneg (bundlingRevenue_nonneg m p.2 P.1) hm_pos.le⟩
  have hciInf : (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) ≤
      bundlingRevenue m p.1 P₀ / m :=
    ciInf_le hBdd ⟨P₀, hP₀⟩
  have : ∀ i, IsProbabilityMeasure (P₀ i) := isProbabilityMeasure_of_mem_meanMadProdSet hP₀
  have hself : bundlingRevenue m p.1 P₀ ≤ p.1 := bundlingRevenue_le_self m p.2 P₀
  calc
    (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m)
        ≤ bundlingRevenue m p.1 P₀ / m := hciInf
    _ ≤ p.1 / m := div_le_div_of_nonneg_right hself hm_pos.le
    _ ≤ ((m : ℝ) * (μ - d / 2)) / m := div_le_div_of_nonneg_right hp.le hm_pos.le
    _ = μ - d / 2 := by field_simp [hm_pos.ne']

private lemma inf_bundlingRevenue_div_le_of_zero_mad {m : ℕ} (hm : 1 ≤ m) {μ : ℝ}
    (hμ : 0 < μ) (p : {p : ℝ // 0 ≤ p}) :
    (⨅ P : meanMadProdSet m μ 0, bundlingRevenue m p.1 P.1 / m) ≤ μ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let P₀ : Fin m → Measure ℝ := fun _ ↦ Measure.dirac μ
  have hP₀ : P₀ ∈ meanMadProdSet m μ 0 :=
    fun _ ↦ ProbabilityTheory.dirac_mem_meanMadAmbiguitySet hμ.le
  have hBdd : BddBelow (Set.range fun P : meanMadProdSet m μ 0 ↦ bundlingRevenue m p.1 P.1 / m) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦ div_nonneg (bundlingRevenue_nonneg m p.2 P.1) hm_pos.le⟩
  have hciInf : (⨅ P : meanMadProdSet m μ 0, bundlingRevenue m p.1 P.1 / m) ≤
      bundlingRevenue m p.1 P₀ / m :=
    ciInf_le hBdd ⟨P₀, hP₀⟩
  refine hciInf.trans ?_
  rcases le_or_gt p.1 ((m : ℝ) * μ) with hp_le | hp_gt
  · have : ∀ i, IsProbabilityMeasure (P₀ i) := fun _ ↦ Measure.dirac.isProbabilityMeasure
    calc
      bundlingRevenue m p.1 P₀ / m
          ≤ p.1 / m := div_le_div_of_nonneg_right (bundlingRevenue_le_self m p.2 P₀) hm_pos.le
      _ ≤ ((m : ℝ) * μ) / m := div_le_div_of_nonneg_right hp_le hm_pos.le
      _ = μ := by field_simp [hm_pos.ne']
  · have hae_coord : ∀ i : Fin m, ∀ᵐ v ∂(Measure.pi P₀), v i = μ := fun i ↦ by
      have hev := measurePreserving_eval P₀ i
      have hpre : (Measure.pi P₀) {v : Fin m → ℝ | v i ≠ μ} = 0 := by
        rw [show {v : Fin m → ℝ | v i ≠ μ} =
            (fun v : Fin m → ℝ ↦ v i) ⁻¹' ({μ}ᶜ : Set ℝ) from rfl]
        exact (hev.measure_preimage
          (measurableSet_singleton μ).compl.nullMeasurableSet).trans (by simp [P₀])
      exact ae_iff.mpr (by simpa using hpre)
    have hae_not : ∀ᵐ v ∂(Measure.pi P₀), ¬ (p.1 ≤ ∑ i, v i) := by
      filter_upwards [ae_all_iff.2 hae_coord] with v hv
      have hsum : ∑ i : Fin m, v i = (m : ℝ) * μ := by
        simp [Finset.sum_congr rfl fun i _ ↦ hv i]
      linarith
    have hnull : (Measure.pi P₀) {v : Fin m → ℝ | p.1 ≤ ∑ i, v i} = 0 := by
      simpa only [not_not] using ae_iff.mp hae_not
    have hreal0 : (Measure.pi P₀).real {v : Fin m → ℝ | p.1 ≤ ∑ i, v i} = 0 := by
      simp [Measure.real, hnull]
    rw [bundlingRevenue_def, hreal0, mul_zero, zero_div]
    exact hμ.le

private lemma inf_bundlingRevenue_div_le_of_pos_mad_ge {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ}
    (hμ : 0 < μ) (hd_pos : 0 < d) (hd_lt : d < 2 * μ) (p : {p : ℝ // 0 ≤ p})
    (hp : (m : ℝ) * (μ - d / 2) ≤ p.1) :
    (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) ≤ μ - d / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let L : ℝ := ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m
  have hBdd : BddBelow (Set.range fun P : meanMadProdSet m μ d ↦ bundlingRevenue m p.1 P.1 / m) :=
    ⟨0, Set.forall_mem_range.mpr fun P ↦ div_nonneg (bundlingRevenue_nonneg m p.2 P.1) hm_pos.le⟩
  have hratio_lt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
  have h1 : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1), d / (2 * μ) < α :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hratio_lt)
  have h2 : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1), α < 1 :=
    eventually_mem_nhdsWithin
  have hle : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1), L ≤ (p.1 / m) * (1 - α ^ m) := by
    filter_upwards [h1, h2] with α hα_gt hα_lt
    have hα_pos : 0 < α := lt_of_le_of_lt (div_nonneg hd_pos.le (by positivity)) hα_gt
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    have hPα : iidTwoPointProd m μ d α ∈ meanMadProdSet m μ d :=
      iidTwoPointProd_mem_meanMadProdSet m hd_pos.le hα_gt.le hα_lt hμ
    have hciInf : L ≤ bundlingRevenue m p.1 (iidTwoPointProd m μ d α) / m :=
      ciInf_le hBdd ⟨iidTwoPointProd m μ d α, hPα⟩
    let x₀ : ℝ := μ - d / (2 * α)
    let x₁ : ℝ := μ + d / (2 * (1 - α))
    have hne : x₀ ≠ x₁ := by
      have hdx₀ : 0 < d / (2 * α) := div_pos hd_pos (by positivity)
      have hdx₁ : 0 < d / (2 * (1 - α)) := div_pos hd_pos (by positivity)
      linarith
    have hx₀_lt : x₀ < μ - d / 2 := by
      have h2α : 2 * α < 2 := by linarith
      have hdiv : d / 2 < d / (2 * α) :=
        div_lt_div_of_pos_left hd_pos (by positivity : 0 < 2 * α) h2α
      dsimp [x₀]
      linarith
    have hmx₀_lt : (m : ℝ) * x₀ < p.1 := by
      have hmul := mul_lt_mul_of_pos_left hx₀_lt hm_pos
      linarith
    let S₀ : Set (Fin m → ℝ) := {v | ∑ i, v i = (m : ℝ) * x₀}
    let S₁ : Set (Fin m → ℝ) := {v | p.1 ≤ ∑ i, v i}
    have hsub : S₁ ⊆ S₀ᶜ := by
      intro v hv
      change p.1 ≤ ∑ i, v i at hv
      change ∑ i, v i ≠ (m : ℝ) * x₀
      linarith
    have hS₀_meas : MeasurableSet S₀ :=
      measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        measurable_const
    have hbin : (Measure.pi (iidTwoPointProd m μ d α)).real S₀ = α ^ m := by
      have h := iidTwoPointProd_sum_eq_binomial (Nat.zero_le m) hα_pos.le hα_lt.le hne
      simpa [S₀, x₀, x₁] using h
    have hprob_le : (Measure.pi (iidTwoPointProd m μ d α)).real S₁ ≤ 1 - α ^ m := by
      calc
        (Measure.pi (iidTwoPointProd m μ d α)).real S₁
            ≤ (Measure.pi (iidTwoPointProd m μ d α)).real S₀ᶜ := measureReal_mono hsub
        _ = 1 - (Measure.pi (iidTwoPointProd m μ d α)).real S₀ := by
              rw [measureReal_compl hS₀_meas, probReal_univ]
        _ = 1 - α ^ m := by rw [hbin]
    have hrev_le : bundlingRevenue m p.1 (iidTwoPointProd m μ d α) / m ≤
        (p.1 / m) * (1 - α ^ m) := by
      rw [bundlingRevenue_def, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hprob_le (div_nonneg p.2 hm_pos.le)
    exact hciInf.trans hrev_le
  have hcont : Continuous (fun α : ℝ ↦ (p.1 / m) * (1 - α ^ m)) := by fun_prop
  have htend : Tendsto (fun α : ℝ ↦ (p.1 / m) * (1 - α ^ m))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsWithin_Iio_neBot (le_refl (1 : ℝ))
  have hL_le : L ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hle
  have hμd_nonneg : 0 ≤ μ - d / 2 := by linarith
  exact hL_le.trans hμd_nonneg

/-- For every `1 ≤ m`, `0 ≤ d < 2 * μ`, and nonnegative bundle price `p`, the worst-case
normalized deterministic bundling revenue is at most `μ - d / 2`. -/
theorem inf_bundlingRevenue_div_le {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (p : {p : ℝ // 0 ≤ p}) :
    (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) ≤ μ - d / 2 := by
  have hμ : 0 < μ := by linarith
  rcases lt_or_ge p.1 ((m : ℝ) * (μ - d / 2)) with hp_lt | hp_ge
  · exact inf_bundlingRevenue_div_le_of_lt hm hμ hd hd_lt p hp_lt
  · rcases hd.eq_or_lt with rfl | hd_pos
    · simpa using inf_bundlingRevenue_div_le_of_zero_mad hm hμ p
    · exact inf_bundlingRevenue_div_le_of_pos_mad_ge hm hμ hd_pos hd_lt p hp_ge

/-- Finite-`m` upper bound on the maximin deterministic bundling revenue:
`maximinBundlingRevenue m μ d ≤ μ - d / 2` for `1 ≤ m` and `0 ≤ d < 2 * μ`. -/
theorem maximinBundlingRevenue_le {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    maximinBundlingRevenue m μ d ≤ μ - d / 2 :=
  ciSup_le fun p ↦ inf_bundlingRevenue_div_le hm hd hd_lt p

end MaximinUpperBound

/-! ### Asymptotic Convergence and Maximin Bundling Theorem -/

section MaximinBundlingConvergence

private lemma tendsto_mul_epsStar_pow_four_atTop {μ d : ℝ} (hμ : 0 < μ) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * epsStar m μ d ^ 4) atTop atTop := by
  let c : ℝ := (1 / 2) * (1 - d / (2 * μ))
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - d / (2 * μ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hd_lt)
    positivity
  have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun m : ℕ ↦ c ^ 4 * (m : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    hrpow.const_mul_atTop (by positivity)
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrpow_mul : ((m : ℝ) ^ (-(1 : ℝ) / 5)) ^ 4 = (m : ℝ) ^ (-(4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (-(1 : ℝ) / 5)) 4, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hrpow_add : (m : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 5) = (m : ℝ) ^ ((1 : ℝ) / 5) := by
    conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add hm_pos]
    norm_num
  calc
    c ^ 4 * (m : ℝ) ^ ((1 : ℝ) / 5)
        = c ^ 4 * ((m : ℝ) * (m : ℝ) ^ (-(4 : ℝ) / 5)) := by rw [hrpow_add]
    _ = c ^ 4 * ((m : ℝ) * ((m : ℝ) ^ (-(1 : ℝ) / 5)) ^ 4) := by rw [hrpow_mul]
    _ = (m : ℝ) * (c * (m : ℝ) ^ (-(1 : ℝ) / 5)) ^ 4 := by ring
    _ = (m : ℝ) * epsStar m μ d ^ 4 := by rw [epsStar_def]

/-- As `m → ∞`, the worst-case normalized bundling revenue along the explicit price sequence
`optPriceStar m μ d` converges to `μ - d / 2`. -/
theorem tendsto_inf_bundlingRevenue_optPriceStar_div {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    Tendsto
      (fun m : ℕ ↦ ⨅ P : meanMadProdSet m μ d, bundlingRevenue m (optPriceStar m μ d) P.1 / m)
      atTop (nhds (μ - d / 2)) := by
  have hμ : 0 < μ := by linarith
  have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) * epsStar m μ d ^ 4) atTop atTop :=
    tendsto_mul_epsStar_pow_four_atTop hμ hd_lt
  have herr : Tendsto
      (fun m : ℕ ↦ ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hprob : Tendsto
      (fun m : ℕ ↦ 1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4))
      atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub herr
  rw [sub_zero] at hprob
  have hlow : Tendsto
      (fun m : ℕ ↦ (optPriceStar m μ d / m) *
        (1 - ((2 * μ + d) / (2 * μ - d)) ^ 2 / ((m : ℝ) * epsStar m μ d ^ 4)))
      atTop (nhds ((μ - d / 2) * 1)) :=
    (tendsto_optPriceStar_div μ d).mul hprob
  rw [mul_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact inf_bundlingRevenue_optPriceStar_div_ge hm hd hd_lt
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hp_nn : 0 ≤ optPriceStar m μ d := (optPriceStar_pos hm hμ hd hd_lt).le
    exact inf_bundlingRevenue_div_le hm hd hd_lt ⟨optPriceStar m μ d, hp_nn⟩

/-- As `m → ∞`, the maximin deterministic bundling revenue `maximinBundlingRevenue m μ d`
converges to `μ - d / 2`. -/
theorem tendsto_maximinBundlingRevenue {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ maximinBundlingRevenue m μ d) atTop (nhds (μ - d / 2)) := by
  have hμ : 0 < μ := by linarith
  have hlow := tendsto_inf_bundlingRevenue_optPriceStar_div hd hd_lt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hp_nn : 0 ≤ optPriceStar m μ d := (optPriceStar_pos hm hμ hd hd_lt).le
    have hBdd : BddAbove
        (Set.range fun p : {p : ℝ // 0 ≤ p} ↦
          ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) :=
      ⟨μ - d / 2, Set.forall_mem_range.mpr (inf_bundlingRevenue_div_le hm hd hd_lt)⟩
    exact le_ciSup hBdd ⟨optPriceStar m μ d, hp_nn⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact maximinBundlingRevenue_le hm hd hd_lt

/-- Asymptotic `liminf` lower bound for the maximin deterministic bundling revenue:
`μ - d / 2 ≤ Filter.liminf (fun m : ℕ ↦ maximinBundlingRevenue m μ d) atTop`. -/
theorem maximinBundlingRevenue_liminf_ge {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    μ - d / 2 ≤ Filter.liminf (fun m : ℕ ↦ maximinBundlingRevenue m μ d) atTop :=
  (tendsto_maximinBundlingRevenue hd hd_lt).liminf_eq.ge

end MaximinBundlingConvergence

/-! ### Weak Duality Bounds -/

section WeakDuality

private lemma bddAbove_maximinRevenue_range (m : ℕ) (μ d : ℝ) :
    BddAbove
      (Set.range fun A : truthfulSet m ↦
        ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m) := by
  by_cases hne : (meanMadProdSet m μ d).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    refine ⟨(m : ℝ) * μ / m, Set.forall_mem_range.mpr fun A ↦ ?_⟩
    have hBdd : BddBelow
        (Set.range fun P : meanMadProdSet m μ d ↦ expectedRevenue A.1 P.1 / m) :=
      ⟨0, Set.forall_mem_range.mpr fun P ↦
        div_nonneg (expectedRevenue_nonneg_of_mem_meanMadProd P.2) (Nat.cast_nonneg m)⟩
    have hciInf : (⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m) ≤
        expectedRevenue A.1 P₀ / m :=
      ciInf_le hBdd ⟨P₀, hP₀⟩
    exact hciInf.trans
      (div_le_div_of_nonneg_right (expectedRevenue_le_mul_mean A.2 hP₀) (Nat.cast_nonneg m))
  · have hemp : IsEmpty (meanMadProdSet m μ d) :=
      ⟨fun P ↦ hne ⟨P.1, P.2⟩⟩
    refine ⟨0, Set.forall_mem_range.mpr fun A ↦ ?_⟩
    simp

/-- Weak dominance of deterministic grand bundling over general truthful mechanisms in the
maximin problem: `maximinBundlingRevenue m μ d ≤ maximinRevenue m μ d`. -/
theorem maximinBundlingRevenue_le_maximinRevenue (m : ℕ) (μ d : ℝ) :
    maximinBundlingRevenue m μ d ≤ maximinRevenue m μ d := by
  refine ciSup_le fun p ↦ ?_
  let A : truthfulSet m := ⟨bundlingMechanism m p.1, bundlingMechanism_isTruthful m p.1⟩
  have heq : (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) =
      ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m := by
    refine iInf_congr fun P ↦ ?_
    rw [bundlingRevenue_eq_expectedRevenue m p.2 P.1]
  rw [heq, maximinRevenue_def]
  exact le_ciSup (bddAbove_maximinRevenue_range m μ d) A

/-- Weak duality (max–min inequality) between maximin and minimax deterministic grand-bundling
revenue: `maximinBundlingRevenue m μ d ≤ minimaxBundlingRevenue m μ d`. -/
theorem maximinBundlingRevenue_le_minimaxBundlingRevenue (m : ℕ) (μ d : ℝ) :
    maximinBundlingRevenue m μ d ≤ minimaxBundlingRevenue m μ d := by
  by_cases hne : (meanMadProdSet m μ d).Nonempty
  · have : Nonempty (meanMadProdSet m μ d) := hne.to_subtype
    refine le_ciInf fun P ↦ ciSup_le fun p ↦ ?_
    have hBdd_inf : BddBelow
        (Set.range fun P' : meanMadProdSet m μ d ↦ bundlingRevenue m p.1 P'.1 / m) :=
      ⟨0, Set.forall_mem_range.mpr fun P' ↦
        div_nonneg (bundlingRevenue_nonneg m p.2 P'.1) (Nat.cast_nonneg m)⟩
    have hBdd_sup : BddAbove
        (Set.range fun p' : {p : ℝ // 0 ≤ p} ↦ bundlingRevenue m p'.1 P.1 / m) := by
      refine ⟨(m : ℝ) * μ / m, Set.forall_mem_range.mpr fun p' ↦ ?_⟩
      rw [bundlingRevenue_eq_expectedRevenue m p'.2 P.1]
      exact div_le_div_of_nonneg_right
        (expectedRevenue_le_mul_mean (bundlingMechanism_isTruthful m p'.1) P.2)
        (Nat.cast_nonneg m)
    exact (ciInf_le hBdd_inf P).trans (le_ciSup hBdd_sup p)
  · have hemp : IsEmpty (meanMadProdSet m μ d) :=
      ⟨fun P ↦ hne ⟨P.1, P.2⟩⟩
    rw [maximinBundlingRevenue_def, minimaxBundlingRevenue_def]
    simp

end WeakDuality

end Papers.arxiv_2510_04343
