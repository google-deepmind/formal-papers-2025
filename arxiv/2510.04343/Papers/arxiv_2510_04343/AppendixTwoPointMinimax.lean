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

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Minimax Analysis for i.i.d. Two-Point Mean–MAD Distributions

This module formalizes Appendix A of van Eck, Kleer, and
van Leeuwaarden (`arXiv:2510.04343v2`), establishing the strict asymptotic minimax gap
`μ - d / 2 + ξ` over i.i.d. two-point mean–MAD product distributions when `0 < μ < d < 2 * μ`
(Proposition ) and proving that the strict positive slack `ξ > 0`
fails at the boundary `d = μ` for every `μ > 0`.

## Main declarations

- `Papers.arxiv_2510_04343.iidTwoPointProdSet`, `iidTwoPointProdSet_def`,
  `mem_iidTwoPointProdSet_iff`, `iidTwoPointProd_mem_iidTwoPointProdSet`,
  `iidTwoPointProdSet_subset_meanMadProdSet`, `nonempty_iidTwoPointProdSet_iff`: the i.i.d.
  two-point mean–MAD product ambiguity set `\mathcal{P}_2(μ, d)^m` for `α ∈ [d / (2 * μ), 1)`.
- `Papers.arxiv_2510_04343.iidTwoPointMinimaxBundling`, `iidTwoPointMinimaxBundling_def`,
  `iidTwoPointMinimaxDet`, `iidTwoPointMinimaxDet_def`,
  `iidTwoPointMinimaxBundling_le_iidTwoPointMinimaxDet`: normalized minimax values over
  `iidTwoPointProdSet m μ d` and deterministic-mechanism dominance.
- `Papers.arxiv_2510_04343.exists_gap_iidTwoPointMinimaxBundling`,
  `Papers.arxiv_2510_04343.exists_gap_iidTwoPointMinimaxDet`: strict asymptotic gap
  `∃ ξ > 0, μ - d / 2 + ξ ≤ Filter.liminf ... atTop` for `0 < μ < d < 2 * μ`.
- `Papers.arxiv_2510_04343.tendsto_sup_bundlingRevenue_counterexample_at_eq`,
  `Papers.arxiv_2510_04343.erratum_cor_asymptotic_minmax_at_eq`,
  `Papers.arxiv_2510_04343.erratum_cor_asymptotic_minmax_at_one`: boundary counterexample at
  `d = μ` via `α(m) = 1 - m⁻²`.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`), Appendix A
  (, Proposition ).

## Formalization Notes

- In `arXiv:2510.04343v2`, Proposition  is stated for
  `μ ≤ d < 2 * μ`. At `d = μ`, the strict gap `ξ > 0` fails: along `α(m) = 1 - m⁻²`, the
  supremum of normalized bundling revenue converges to `μ / 2 = μ - d / 2` as `m → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### i.i.d. Two-Point Product Ambiguity Set and Minimax Objectives -/

section TwoPointProductMinimax

/-- Product ambiguity set `𝒫_2(μ, d)^m` of `m`-tuples of i.i.d. two-point mean–MAD Borel
probability measures `iidTwoPointProd m μ d α` parameterized by `α ∈ [d / (2 * μ), 1)`. -/
def iidTwoPointProdSet (m : ℕ) (μ d : ℝ) : Set (Fin m → Measure ℝ) :=
  {P | ∃ α : ℝ, d / (2 * μ) ≤ α ∧ α < 1 ∧ P = iidTwoPointProd m μ d α}

/-- Unfolding formula for `Papers.arxiv_2510_04343.iidTwoPointProdSet`. -/
lemma iidTwoPointProdSet_def (m : ℕ) (μ d : ℝ) :
    iidTwoPointProdSet m μ d =
      {P | ∃ α : ℝ, d / (2 * μ) ≤ α ∧ α < 1 ∧ P = iidTwoPointProd m μ d α} := rfl

/-- Membership characterization for `Papers.arxiv_2510_04343.iidTwoPointProdSet`. -/
@[simp, grind =]
theorem mem_iidTwoPointProdSet_iff {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ} :
    P ∈ iidTwoPointProdSet m μ d ↔
      ∃ α : ℝ, d / (2 * μ) ≤ α ∧ α < 1 ∧ P = iidTwoPointProd m μ d α := Iff.rfl

/-- For `d / (2 * μ) ≤ α < 1`, `iidTwoPointProd m μ d α` belongs to `iidTwoPointProdSet m μ d`. -/
theorem iidTwoPointProd_mem_iidTwoPointProdSet (m : ℕ) {μ d α : ℝ}
    (hα_low : d / (2 * μ) ≤ α) (hα_high : α < 1) :
    iidTwoPointProd m μ d α ∈ iidTwoPointProdSet m μ d := ⟨α, hα_low, hα_high, rfl⟩

/-- For `0 < μ` and `0 ≤ d`, every distribution in `iidTwoPointProdSet m μ d` belongs to
`meanMadProdSet m μ d`. -/
theorem iidTwoPointProdSet_subset_meanMadProdSet (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    iidTwoPointProdSet m μ d ⊆ meanMadProdSet m μ d := by
  rintro P ⟨α, hα_low, hα_high, rfl⟩
  exact iidTwoPointProd_mem_meanMadProdSet m hd hα_low hα_high hμ

/-- Feasibility characterization for `iidTwoPointProdSet m μ d` when `0 < μ`:
`iidTwoPointProdSet m μ d` is nonempty if and only if `d < 2 * μ`. -/
theorem nonempty_iidTwoPointProdSet_iff (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) :
    (iidTwoPointProdSet m μ d).Nonempty ↔ d < 2 * μ := by
  constructor
  · rintro ⟨_, α, hα_low, hα_high, rfl⟩
    exact (div_lt_one (by positivity)).mp (hα_low.trans_lt hα_high)
  · intro hd_lt
    exact ⟨iidTwoPointProd m μ d (d / (2 * μ)),
      iidTwoPointProd_mem_iidTwoPointProdSet m le_rfl ((div_lt_one (by positivity)).mpr hd_lt)⟩

/-- Normalized minimax deterministic grand-bundling expected revenue over `iidTwoPointProdSet`:
`inf_{P ∈ iidTwoPointProdSet m μ d} sup_{p ≥ 0} bundlingRevenue m p P / m`. -/
noncomputable def iidTwoPointMinimaxBundling (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨅ P : iidTwoPointProdSet m μ d, ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.iidTwoPointMinimaxBundling`. -/
lemma iidTwoPointMinimaxBundling_def (m : ℕ) (μ d : ℝ) :
    iidTwoPointMinimaxBundling m μ d =
      ⨅ P : iidTwoPointProdSet m μ d, ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P.1 / m := rfl

/-- Normalized minimax expected revenue over deterministic truthful mechanisms and
`iidTwoPointProdSet`: `inf_{P ∈ iidTwoPointProdSet m μ d} sup_{D ∈ 𝒟_m} expectedRevenue D P / m`.
-/
noncomputable def iidTwoPointMinimaxDet (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨅ P : iidTwoPointProdSet m μ d, ⨆ D : deterministicTruthfulSet m,
    expectedRevenue D.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.iidTwoPointMinimaxDet`. -/
lemma iidTwoPointMinimaxDet_def (m : ℕ) (μ d : ℝ) :
    iidTwoPointMinimaxDet m μ d =
      ⨅ P : iidTwoPointProdSet m μ d, ⨆ D : deterministicTruthfulSet m,
        expectedRevenue D.1 P.1 / m := rfl

private lemma bddAbove_bundlingRevenue_div {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    BddAbove (Set.range fun p : {p : ℝ // 0 ≤ p} ↦ bundlingRevenue m p.1 P / m) := by
  refine ⟨(m : ℝ) * μ / m, ?_⟩; rintro _ ⟨p, rfl⟩; dsimp only
  rw [bundlingRevenue_eq_expectedRevenue m p.2 P]
  exact div_le_div_of_nonneg_right
    (expectedRevenue_le_mul_mean (bundlingMechanism_isTruthful m p.1) hP) (Nat.cast_nonneg m)

private lemma bddAbove_detRevenue_div {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    BddAbove (Set.range fun D : deterministicTruthfulSet m ↦ expectedRevenue D.1 P / m) := by
  refine ⟨(m : ℝ) * μ / m, ?_⟩; rintro _ ⟨D, rfl⟩
  exact div_le_div_of_nonneg_right (expectedRevenue_le_mul_mean D.2.1 hP) (Nat.cast_nonneg m)

private lemma iSup_bundlingRevenue_div_nonneg {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    0 ≤ ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P / m :=
  (by simp [bundlingRevenue_def] : 0 ≤ bundlingRevenue m (0 : ℝ) P / m).trans
    (le_ciSup (bddAbove_bundlingRevenue_div hP) ⟨0, le_rfl⟩)

private lemma iidTwoPointMinimaxBundling_nonneg (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    0 ≤ iidTwoPointMinimaxBundling m μ d :=
  Real.iInf_nonneg fun P ↦
    iSup_bundlingRevenue_div_nonneg (iidTwoPointProdSet_subset_meanMadProdSet m hμ hd P.2)

private lemma bddBelow_iidTwoPointMinimaxBundling (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hd : 0 ≤ d) :
    BddBelow (Set.range fun P : iidTwoPointProdSet m μ d ↦
      ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P.1 / m) :=
  ⟨0, Set.forall_mem_range.mpr fun P ↦
    iSup_bundlingRevenue_div_nonneg (iidTwoPointProdSet_subset_meanMadProdSet m hμ hd P.2)⟩

private lemma iidTwoPointMinimaxDet_le_mean {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hμ : 0 < μ)
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) : iidTwoPointMinimaxDet m μ d ≤ μ := by
  obtain ⟨P₀, hP₀⟩ := (nonempty_iidTwoPointProdSet_iff m hμ).mpr hd_lt
  have hP₀_mem := iidTwoPointProdSet_subset_meanMadProdSet m hμ hd hP₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let D₀ : deterministicTruthfulSet m :=
    ⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0, bundlingMechanism_isDeterministic m 0⟩
  have : Nonempty (deterministicTruthfulSet m) := ⟨D₀⟩
  have hsup_le : (⨆ D : deterministicTruthfulSet m, expectedRevenue D.1 P₀ / m) ≤ μ :=
    ciSup_le fun D ↦ (div_le_iff₀ hm_pos).mpr
      ((expectedRevenue_le_mul_mean D.2.1 hP₀_mem).trans_eq (mul_comm _ _))
  have hBdd : BddBelow (Set.range fun P : iidTwoPointProdSet m μ d ↦
      ⨆ D : deterministicTruthfulSet m, expectedRevenue D.1 P.1 / m) := by
    refine ⟨0, Set.forall_mem_range.mpr fun P ↦ ?_⟩
    have hPm := iidTwoPointProdSet_subset_meanMadProdSet m hμ hd P.2
    exact (div_nonneg (expectedRevenue_nonneg_of_mem_meanMadProd hPm) hm_pos.le).trans
      (le_ciSup (bddAbove_detRevenue_div hPm) D₀)
  exact (ciInf_le hBdd ⟨P₀, hP₀⟩).trans hsup_le

/-- Dominance of deterministic truthful mechanisms over deterministic grand bundling in the i.i.d.
two-point minimax problem: `iidTwoPointMinimaxBundling m μ d ≤ iidTwoPointMinimaxDet m μ d`. -/
theorem iidTwoPointMinimaxBundling_le_iidTwoPointMinimaxDet (m : ℕ) {μ d : ℝ}
    (hμ : 0 < μ) (hd : 0 ≤ d) :
    iidTwoPointMinimaxBundling m μ d ≤ iidTwoPointMinimaxDet m μ d := by
  by_cases hne : (iidTwoPointProdSet m μ d).Nonempty
  · have : Nonempty (iidTwoPointProdSet m μ d) := hne.to_subtype
    refine le_ciInf fun P ↦
      (ciInf_le (bddBelow_iidTwoPointMinimaxBundling m hμ hd) P).trans (ciSup_le fun p ↦ ?_)
    have hPm := iidTwoPointProdSet_subset_meanMadProdSet m hμ hd P.2
    rw [bundlingRevenue_eq_expectedRevenue m p.2 P.1]
    exact le_ciSup (bddAbove_detRevenue_div hPm)
      ⟨bundlingMechanism m p.1, bundlingMechanism_isTruthful m p.1,
        bundlingMechanism_isDeterministic m p.1⟩
  · have : IsEmpty (iidTwoPointProdSet m μ d) := ⟨fun P ↦ hne ⟨P.1, P.2⟩⟩
    rw [iidTwoPointMinimaxBundling_def, iidTwoPointMinimaxDet_def]; simp

end TwoPointProductMinimax

/-! ### Exact Upper-Tail Binomial Sum Representation for i.i.d. Two-Point Product Laws -/

section TwoPointTailSum

private lemma twoPoint_atoms_lt {μ d α : ℝ} (hd : 0 < d) (hα₀ : 0 < α) (hα₁ : α < 1) :
    μ - d / (2 * α) < μ + d / (2 * (1 - α)) := by
  have h1 : 0 < d / (2 * α) := div_pos hd (by positivity)
  have h2 : 0 < d / (2 * (1 - α)) := div_pos hd (mul_pos two_pos (sub_pos.mpr hα₁))
  linarith

private lemma twoPoint_binomial_sum_eq_one (m : ℕ) (α : ℝ) :
    (∑ r ∈ Finset.range (m + 1), α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)) = 1 := by
  have hsum : (∑ r ∈ Finset.range (m + 1), α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)) =
      ∑ r ∈ Finset.range (m + 1), (1 - α) ^ r * α ^ (m - r) * (m.choose r : ℝ) :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum, ← add_pow (1 - α) α m]; simp

private lemma iidTwoPointProd_measureReal_sum_ge (m : ℕ) {μ d α : ℝ} (hd : 0 < d)
    (hα₀ : 0 < α) (hα₁ : α < 1) (p : ℝ) :
    (Measure.pi (iidTwoPointProd m μ d α)).real {v | p ≤ ∑ i, v i} =
      ∑ r ∈ (Finset.range (m + 1)).filter
        (fun r ↦ p ≤ ((m - r : ℕ) : ℝ) * (μ - d / (2 * α)) +
          (r : ℝ) * (μ + d / (2 * (1 - α)))),
        α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ) := by
  let x₀ : ℝ := μ - d / (2 * α); let x₁ : ℝ := μ + d / (2 * (1 - α))
  let P : Fin m → Measure ℝ := iidTwoPointProd m μ d α
  have hx₀₁ : x₀ < x₁ := twoPoint_atoms_lt hd hα₀ hα₁
  let S : ℕ → Set (Fin m → ℝ) := fun r ↦ {v | ∑ i, v i = ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * x₁}
  have hS_meas : ∀ r, MeasurableSet (S r) := fun r ↦ measurableSet_eq_fun
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hdisj : ∀ r₁ ∈ Finset.range (m + 1), ∀ r₂ ∈ Finset.range (m + 1),
      r₁ ≠ r₂ → Disjoint (S r₁) (S r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne; rw [Set.disjoint_left]; intro v hv₁ hv₂
    have heq : ((m - r₁ : ℕ) : ℝ) * x₀ + (r₁ : ℝ) * x₁ =
        ((m - r₂ : ℕ) : ℝ) * x₀ + (r₂ : ℝ) * x₁ := hv₁.symm.trans hv₂
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)),
      Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂))] at heq
    have hmul : ((r₁ : ℝ) - r₂) * (x₁ - x₀) = 0 := by linear_combination heq
    exact hne (Nat.cast_inj.mp (sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx₀₁.ne'))))
  let U : Set (Fin m → ℝ) := ⋃ r ∈ Finset.range (m + 1), S r
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion (Finset.range (m + 1)) fun r _ ↦ hS_meas r
  have hUc : (Measure.pi P).real Uᶜ = 0 := by
    rw [measureReal_compl hU_meas, probReal_univ, measureReal_biUnion_finset hdisj
      (fun r _ ↦ hS_meas r)]
    have h1 : (∑ r ∈ Finset.range (m + 1), (Measure.pi P).real (S r)) = 1 :=
      (Finset.sum_congr rfl fun r hr ↦ iidTwoPointProd_sum_eq_binomial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hα₀.le hα₁.le hx₀₁.ne).trans
        (twoPoint_binomial_sum_eq_one m α)
    linarith
  let A : Set (Fin m → ℝ) := {v | p ≤ ∑ i, v i}
  let F : Finset ℕ := (Finset.range (m + 1)).filter
    (fun r ↦ p ≤ ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * x₁)
  have hA_eq : (Measure.pi P).real A = (Measure.pi P).real (A ∩ U) := by
    refine le_antisymm ?_ (measureReal_mono Set.inter_subset_left)
    calc (Measure.pi P).real A
        ≤ (Measure.pi P).real ((A ∩ U) ∪ Uᶜ) :=
          measureReal_mono fun v hv ↦ by by_cases h : v ∈ U <;> simp [hv, h]
      _ ≤ (Measure.pi P).real (A ∩ U) + (Measure.pi P).real Uᶜ := measureReal_union_le _ _
      _ = (Measure.pi P).real (A ∩ U) := by rw [hUc, add_zero]
  have hAU : A ∩ U = ⋃ r ∈ F, S r := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq, A, U, F]
    exact ⟨fun ⟨hvA, r, hr, hvS⟩ ↦ ⟨r, ⟨hr, hvS ▸ hvA⟩, hvS⟩,
      fun ⟨r, ⟨hr, hp⟩, hvS⟩ ↦ ⟨hvS ▸ hp, r, hr, hvS⟩⟩
  rw [hA_eq, hAU, measureReal_biUnion_finset
    (fun r₁ hr₁ r₂ hr₂ ↦ hdisj r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1)
    (fun r _ ↦ hS_meas r)]
  exact Finset.sum_congr rfl fun r hr ↦ iidTwoPointProd_sum_eq_binomial
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))
    hα₀.le hα₁.le hx₀₁.ne

private lemma iidTwoPointProd_measureReal_sum_ge_one_high {m : ℕ} (hm : 1 ≤ m) {μ d α : ℝ}
    (hd : 0 < d) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (Measure.pi (iidTwoPointProd m μ d α)).real
        {v | ((m - 1 : ℕ) : ℝ) * (μ - d / (2 * α)) + (μ + d / (2 * (1 - α))) ≤ ∑ i, v i} =
      1 - α ^ m := by
  let x₀ : ℝ := μ - d / (2 * α); let x₁ : ℝ := μ + d / (2 * (1 - α))
  let p : ℝ := ((m - 1 : ℕ) : ℝ) * x₀ + x₁
  have hx₀₁ : x₀ < x₁ := twoPoint_atoms_lt hd hα₀ hα₁
  rw [iidTwoPointProd_measureReal_sum_ge m hd hα₀ hα₁ p]
  have hp_eq : p = (m : ℝ) * x₀ + (x₁ - x₀) := by dsimp [p]; rw [Nat.cast_sub hm]; ring
  have hF : (Finset.range (m + 1)).filter
      (fun r ↦ p ≤ ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * x₁) = (Finset.range (m + 1)).erase 0 := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hp_le⟩; refine ⟨?_, hr⟩; rintro rfl
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hp_le; linarith
    · rintro ⟨hr0, hr⟩
      have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr0
      refine ⟨hr, ?_⟩; rw [Nat.cast_sub (Nat.lt_succ_iff.mp hr)]; nlinarith
  let f : ℕ → ℝ := fun r ↦ α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)
  have hadd := Finset.add_sum_erase (Finset.range (m + 1)) f (Finset.mem_range.mpr (Nat.succ_pos m))
  have htot : (∑ r ∈ Finset.range (m + 1), f r) = 1 := twoPoint_binomial_sum_eq_one m α
  have hf0 : f 0 = α ^ m := by simp [f]
  rw [hF]; change (∑ r ∈ (Finset.range (m + 1)).erase 0, f r) = 1 - α ^ m; linarith

private lemma iidTwoPointProd_measureReal_sum_ge_le_Icc {m j : ℕ} (hjm : j ≤ m + 1)
    {μ d α : ℝ} (hd : 0 < d) (hα₀ : 0 < α) (hα₁ : α < 1) {p : ℝ}
    (hp : ((m - (j - 1) : ℕ) : ℝ) * (μ - d / (2 * α)) +
      ((j - 1 : ℕ) : ℝ) * (μ + d / (2 * (1 - α))) < p) :
    (Measure.pi (iidTwoPointProd m μ d α)).real {v | p ≤ ∑ i, v i} ≤
      ∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ) := by
  let x₀ : ℝ := μ - d / (2 * α); let x₁ : ℝ := μ + d / (2 * (1 - α))
  have hx₀₁ : x₀ < x₁ := twoPoint_atoms_lt hd hα₀ hα₁
  rw [iidTwoPointProd_measureReal_sum_ge m hd hα₀ hα₁ p]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦ by positivity
  intro r hr; rcases Finset.mem_filter.mp hr with ⟨hr_range, hp_le⟩
  have hm_r : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range)
  refine Finset.mem_Icc.mpr ⟨?_, hm_r⟩
  by_contra hr_lt; push Not at hr_lt
  have hle : ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * x₁ ≤
      ((m - (j - 1) : ℕ) : ℝ) * x₀ + ((j - 1 : ℕ) : ℝ) * x₁ := by
    rw [Nat.cast_sub hm_r, Nat.cast_sub (by omega : j - 1 ≤ m)]
    have hcast : (r : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hr_lt
    nlinarith
  exact not_le_of_gt (hle.trans_lt hp) hp_le

end TwoPointTailSum

/-! ### Strict Asymptotic Gap for `μ < d < 2 * μ` -/

section AsymptoticMinimaxGap

private lemma one_sub_pow_le_quad {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ 1 - (n : ℝ) * u + (n : ℝ) ^ 2 * u ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (1 - u) ^ (n + 1)
        = (1 - u) ^ n * (1 - u) := pow_succ (1 - u) n
      _ ≤ (1 - (n : ℝ) * u + (n : ℝ) ^ 2 * u ^ 2 / 2) * (1 - u) :=
          mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu₁)
      _ = 1 - ((n + 1 : ℕ) : ℝ) * u + ((n + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 / 2 -
            (u ^ 2 / 2 + (n : ℝ) ^ 2 * u ^ 3 / 2) := by push_cast; ring
      _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * u + ((n + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 / 2 := by
          linarith [show 0 ≤ u ^ 2 / 2 + (n : ℝ) ^ 2 * u ^ 3 / 2 by positivity]

private lemma tendsto_one_sub_inv_div_of_div_atTop {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j)
    {Q : ℕ → ℝ} (hQ2 : ∀ j, 2 < Q j) (hdiv : Tendsto (fun j ↦ Q j / (m j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ (1 - 1 / Q j) ^ (m j)) atTop (nhds 1) ∧
      Tendsto (fun j ↦ (1 - (1 - 1 / Q j) ^ (m j)) / ((m j : ℝ) / Q j)) atTop (nhds 1) := by
  have hmQ : Tendsto (fun j ↦ (m j : ℝ) / Q j) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hdiv).congr fun j ↦ by simp
  have hratio : Tendsto (fun j ↦ (1 - (1 - 1 / Q j) ^ (m j)) / ((m j : ℝ) / Q j))
      atTop (nhds 1) := by
    have hlow : Tendsto (fun j ↦ 1 - ((m j : ℝ) / Q j) / 2) atTop (nhds (1 - 0 / 2)) :=
      tendsto_const_nhds.sub (hmQ.div_const 2)
    rw [zero_div, sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards with j
      have hm_pos : (0 : ℝ) < m j := Nat.cast_pos.mpr (hm j)
      have hQ_pos : 0 < Q j := by linarith [hQ2 j]
      have hu₁ : 1 / Q j ≤ 1 := div_le_one_of_le₀ (by linarith [hQ2 j]) hQ_pos.le
      rw [le_div_iff₀ (div_pos hm_pos hQ_pos)]
      calc (1 - (m j : ℝ) / Q j / 2) * ((m j : ℝ) / Q j)
          = (m j : ℝ) * (1 / Q j) - (m j : ℝ) ^ 2 * (1 / Q j) ^ 2 / 2 := by ring
        _ ≤ 1 - (1 - 1 / Q j) ^ (m j) := by
            linarith [one_sub_pow_le_quad (by positivity) hu₁ (m j)]
    · filter_upwards with j
      have hm_pos : (0 : ℝ) < m j := Nat.cast_pos.mpr (hm j)
      have hQ_pos : 0 < Q j := by linarith [hQ2 j]
      have hu₁ : 1 / Q j ≤ 1 := div_le_one_of_le₀ (by linarith [hQ2 j]) hQ_pos.le
      have hbern := one_add_mul_le_pow (a := -(1 / Q j)) (by linarith) (m j)
      rw [show (1 + -(1 / Q j) : ℝ) = 1 - 1 / Q j by ring,
        show (m j : ℝ) * -(1 / Q j) = -((m j : ℝ) / Q j) by ring] at hbern
      rw [div_le_one (div_pos hm_pos hQ_pos)]; linarith
  have h1sub : Tendsto (fun j ↦ 1 - (1 - 1 / Q j) ^ (m j)) atTop (nhds 0) := by
    have hprod : Tendsto (fun j ↦
        ((1 - (1 - 1 / Q j) ^ (m j)) / ((m j : ℝ) / Q j)) * ((m j : ℝ) / Q j))
        atTop (nhds (1 * 0)) := hratio.mul hmQ
    rw [mul_zero] at hprod
    exact hprod.congr fun j ↦ div_mul_cancel₀ _
      (div_pos (Nat.cast_pos.mpr (hm j)) (by linarith [hQ2 j])).ne'
  have hpow : Tendsto (fun j ↦ (1 - 1 / Q j) ^ (m j)) atTop (nhds 1) := by
    have hres : Tendsto (fun j ↦ 1 - (1 - (1 - 1 / Q j) ^ (m j))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h1sub
    rw [sub_zero] at hres; exact hres.congr fun j ↦ sub_sub_cancel 1 _
  exact ⟨hpow, hratio⟩

private lemma tendsto_one_sub_inv_pow_exp {m : ℕ → ℕ} (hm : StrictMono m)
    {Q : ℕ → ℝ} {l : ℝ} (hl : 0 < l) (hQ : Tendsto (fun j ↦ Q j / (m j : ℝ)) atTop (nhds l)) :
    Tendsto (fun j ↦ (1 - 1 / Q j) ^ (m j)) atTop (nhds (Real.exp (-1 / l))) := by
  classical
  let G : ℕ → ℝ := fun n ↦ if h : ∃ j, m j = n then -1 / Q h.choose else (-1 / l) / n
  have hmQ_neg : Tendsto (fun j ↦ -((m j : ℝ) / Q j)) atTop (nhds (-1 / l)) := by
    rw [show (-1 / l : ℝ) = -l⁻¹ by ring]
    exact (hQ.inv₀ hl.ne').neg.congr' (Eventually.of_forall fun j ↦ by field_simp)
  have hG : Tendsto (fun n : ℕ ↦ (n : ℝ) * G n) atTop (nhds (-1 / l)) := by
    rw [tendsto_atTop_nhds]; intro U haU hU
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hmQ_neg.eventually (hU.mem_nhds haU))
    refine ⟨m J + 1, fun n hn ↦ ?_⟩; dsimp [G]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      have hj_eq : (⟨j, rfl⟩ : ∃ k, m k = m j).choose = j :=
        hm.injective (@Exists.choose_spec ℕ (fun k ↦ m k = m j) ⟨j, rfl⟩)
      have hj_gt : J < j := hm.lt_iff_lt.mp (by omega)
      rw [hj_eq, show (m j : ℝ) * (-1 / Q j) = -((m j : ℝ) / Q j) by ring]
      exact hJ j hj_gt.le
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (n : ℝ) * ((-1 / l) / n) = -1 / l := by field_simp [hn0]
      rwa [heq]
  refine ((Real.tendsto_one_add_pow_exp_of_tendsto hG).comp hm.tendsto_atTop).congr fun j ↦ ?_
  dsimp [Function.comp_def, G]; split_ifs with h
  · rw [hm.injective h.choose_spec]; ring_nf
  · exact absurd ⟨j, rfl⟩ h

private lemma exp_limit_function_ge {μ d τ₀ l : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hτ₀ : 0 < τ₀) (hl : τ₀ ≤ l) :
    μ - d / 2 + Real.exp (-1 / τ₀) * (d - μ) ≤
      (1 - Real.exp (-1 / l)) * (μ + (l - 1) * (d / 2)) := by
  set c : ℝ := 1 / l
  have hc_pos : 0 < c := div_pos one_pos (hτ₀.trans_le hl)
  have hc_le : c ≤ 1 / τ₀ := one_div_le_one_div_of_le hτ₀ hl
  have hadd : c + 1 ≤ Real.exp c := Real.add_one_le_exp c
  have hd_pos : 0 < d := hμ.trans hμd
  have hnum : 2 * c * (d - μ) ≤ d * (Real.exp c - 1) - c * (2 * μ - d) := by
    have hmul : d * c ≤ d * (Real.exp c - 1) := mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    linarith
  have hexp_inv : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_mul : Real.exp (-c) * (d * (Real.exp c - 1) - c * (2 * μ - d)) =
      d * (1 - Real.exp (-c)) - Real.exp (-c) * c * (2 * μ - d) := by
    calc Real.exp (-c) * (d * (Real.exp c - 1) - c * (2 * μ - d))
        = d * (Real.exp (-c) * Real.exp c - Real.exp (-c)) -
            Real.exp (-c) * c * (2 * μ - d) := by ring
      _ = d * (1 - Real.exp (-c)) - Real.exp (-c) * c * (2 * μ - d) := by rw [hexp_inv]
  have hid : (1 - Real.exp (-c)) * (μ + (1 / c - 1) * (d / 2)) - (μ - d / 2) =
      Real.exp (-c) * (d * (Real.exp c - 1) - c * (2 * μ - d)) / (2 * c) := by
    rw [hexp_mul]; field_simp [hc_pos.ne']; ring
  have hge1 : Real.exp (-c) * (d - μ) ≤
      Real.exp (-c) * (d * (Real.exp c - 1) - c * (2 * μ - d)) / (2 * c) := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (Real.exp_pos (-c)).le) (by positivity : (0 : ℝ) ≤ 2 * c)
    have heq : Real.exp (-c) * (2 * c * (d - μ)) / (2 * c) = Real.exp (-c) * (d - μ) := by
      field_simp [hc_pos.ne']
    linarith
  have hge2 : Real.exp (-1 / τ₀) * (d - μ) ≤ Real.exp (-c) * (d - μ) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hc_le))
      (sub_nonneg.mpr hμd.le)
  have hl_eq : 1 / c = l := one_div_one_div l
  have hc_neg : -c = -1 / l := by dsimp [c]; ring
  rw [hl_eq, hc_neg] at hid; rw [hc_neg] at hge1 hge2; linarith

private lemma bundling_high_atom_identity {m : ℕ} (hm : 1 ≤ m) {μ d β : ℝ} (hμ : 0 < μ)
    (hμd : μ < d) (hβ_low : d / (2 * μ) ≤ β) (hβ_high : β < 1) :
    let Q : ℝ := 1 / (1 - β)
    let p : ℝ := ((m - 1 : ℕ) : ℝ) * (μ - d / (2 * β)) + (μ + d / (2 * (1 - β)))
    0 < p ∧ bundlingRevenue m p (iidTwoPointProd m μ d β) / m =
      (1 - β ^ m) * (μ - (((m : ℝ) - 1) / m) * (Q / (Q - 1)) * (d / 2) + (Q / m) * (d / 2)) := by
  intro Q p
  have hd_pos : 0 < d := hμ.trans hμd
  have hβ_half : 1 / 2 < β :=
    ((div_lt_div_iff₀ two_pos (by positivity)).mpr (by linarith)).trans_le hβ_low
  have hβ_pos : 0 < β := by linarith
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_high
  have hx₀_nn : 0 ≤ μ - d / (2 * β) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by linarith [(div_le_iff₀ (by positivity)).mp hβ_low]))
  have hp_pos : 0 < p := by
    have h1 : 0 ≤ ((m - 1 : ℕ) : ℝ) * (μ - d / (2 * β)) := mul_nonneg (Nat.cast_nonneg _) hx₀_nn
    have h2 : 0 < μ + d / (2 * (1 - β)) := by positivity
    dsimp [p]; linarith
  refine ⟨hp_pos, ?_⟩
  rw [bundlingRevenue_def, iidTwoPointProd_measureReal_sum_ge_one_high hm hd_pos hβ_pos hβ_high]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hQ_gt : 2 < Q := by dsimp [Q]; rw [lt_div_iff₀ h1β_pos]; linarith
  have hβ_eq : β = (Q - 1) / Q := by dsimp [Q]; field_simp [h1β_pos.ne']; ring
  have hp_div : p / m =
      μ - (((m : ℝ) - 1) / m) * (Q / (Q - 1)) * (d / 2) + (Q / m) * (d / 2) := by
    dsimp [p]; rw [Nat.cast_sub hm, hβ_eq]
    field_simp [hm_pos.ne', (by linarith : Q ≠ 0), (by linarith : Q - 1 ≠ 0)]; ring
  rw [← hp_div]; ring

private lemma bundling_chebyshev_lower_bound {m : ℕ} (hm : 1 ≤ m) {μ d γ β : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hβ_low : d / (2 * μ) ≤ β) (hβ_high : β < 1) :
    let Q : ℝ := 1 / (1 - β)
    (1 - γ) * μ * (1 - (d / (2 * γ * μ)) ^ 2 * (2 / (m : ℝ) + Q / (m : ℝ))) ≤
      bundlingRevenue m ((1 - γ) * m * μ) (iidTwoPointProd m μ d β) / m := by
  intro Q
  have hd_pos : 0 < d := hμ.trans hμd
  have hβ_half : 1 / 2 < β :=
    ((div_lt_div_iff₀ two_pos (by positivity)).mpr (by linarith)).trans_le hβ_low
  have hβ_pos : 0 < β := by linarith
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_high
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let σ : ℝ := Real.sqrt ((d ^ 2 / 4) * (2 + Q))
  have hσ_sq : σ ^ 2 = (d ^ 2 / 4) * (2 + Q) := Real.sq_sqrt (by positivity)
  have hmean : ∀ i : Fin m, μ ≤ ∫ x, x ∂(iidTwoPointProd m μ d β i) := fun _ ↦ by
    rw [iidTwoPointProd_apply,
      ProbabilityTheory.integral_twoPointMeanMadMeasure hβ_pos.le hβ_high.le (fun x : ℝ ↦ x)]
    simp only [smul_eq_mul]
    exact (by field_simp [hβ_pos.ne', h1β_pos.ne']; ring :
      β * (μ - d / (2 * β)) + (1 - β) * (μ + d / (2 * (1 - β))) = μ).ge
  have hvar : ∀ i : Fin m, Var[id; iidTwoPointProd m μ d β i] ≤ σ ^ 2 := fun _ ↦ by
    have hvar_eq : d ^ 2 / (4 * β) + d ^ 2 / (4 * (1 - β)) = (d ^ 2 / 4) * (1 / β + Q) := by
      dsimp [Q]; field_simp [hβ_pos.ne', h1β_pos.ne']
    rw [iidTwoPointProd_apply,
      ProbabilityTheory.variance_id_twoPointMeanMadMeasure hβ_pos hβ_high, hσ_sq, hvar_eq]
    have hβ_inv : 1 / β ≤ 2 := (div_le_iff₀ hβ_pos).mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprob := ProbabilityTheory.measureReal_sum_ge_ratio_pi hm
    (fun _ ↦ ProbabilityTheory.memLp_id_twoPointMeanMadMeasure μ d β)
    hmean hvar hμ (Real.sqrt_nonneg _) hγ₀
  have hmul := mul_le_mul_of_nonneg_left hprob (mul_pos (sub_pos.mpr hγ₁) hμ).le
  have hrev_eq : ((1 - γ) * μ) *
      (Measure.pi (iidTwoPointProd m μ d β)).real {x | (1 - γ) * m * μ ≤ ∑ i, x i} =
      bundlingRevenue m ((1 - γ) * m * μ) (iidTwoPointProd m μ d β) / m := by
    rw [bundlingRevenue_def]; field_simp [hm_pos.ne']
  have hlow_eq : ((1 - γ) * μ) * (1 - σ ^ 2 / (m * γ ^ 2 * μ ^ 2)) =
      (1 - γ) * μ * (1 - (d / (2 * γ * μ)) ^ 2 * (2 / (m : ℝ) + Q / (m : ℝ))) := by
    rw [hσ_sq]; field_simp [hm_pos.ne', hγ₀.ne', hμ.ne']; ring
  calc (1 - γ) * μ * (1 - (d / (2 * γ * μ)) ^ 2 * (2 / (m : ℝ) + Q / (m : ℝ)))
      = (1 - γ) * μ * (1 - σ ^ 2 / (m * γ ^ 2 * μ ^ 2)) := hlow_eq.symm
    _ ≤ (1 - γ) * μ * (Measure.pi (iidTwoPointProd m μ d β)).real
          {x | (1 - γ) * m * μ ≤ ∑ i, x i} := hmul
    _ = bundlingRevenue m ((1 - γ) * m * μ) (iidTwoPointProd m μ d β) / m := hrev_eq

private lemma contra_of_div_atTop {μ d b : ℝ} (hμ : 0 < μ) (hμd : μ < d) (hb : b < d / 2)
    {m : ℕ → ℕ} (hm_ge1 : ∀ j, 1 ≤ m j) {β : ℕ → ℝ}
    (hβ_low : ∀ j, d / (2 * μ) ≤ β j) (hβ_high : ∀ j, β j < 1)
    (hrev_lt : ∀ j (p : ℝ), 0 ≤ p →
      bundlingRevenue (m j) p (iidTwoPointProd (m j) μ d (β j)) / (m j : ℝ) < b)
    (hdiv : Tendsto (fun j ↦ (1 / (1 - β j)) / (m j : ℝ)) atTop atTop) : False := by
  have hd_pos : 0 < d := hμ.trans hμd
  let Q : ℕ → ℝ := fun j ↦ 1 / (1 - β j)
  have hQ_gt2 : ∀ j, 2 < Q j := fun j ↦ by
    have hβ_half : 1 / 2 < β j :=
      ((div_lt_div_iff₀ two_pos (by positivity)).mpr (by linarith)).trans_le (hβ_low j)
    dsimp [Q]; rw [lt_div_iff₀ (sub_pos.mpr (hβ_high j))]; linarith
  obtain ⟨hpow_tend, hrat_tend⟩ := tendsto_one_sub_inv_div_of_div_atTop hm_ge1 hQ_gt2 hdiv
  let p : ℕ → ℝ := fun j ↦
    ((m j - 1 : ℕ) : ℝ) * (μ - d / (2 * β j)) + (μ + d / (2 * (1 - β j)))
  have hp_pos : ∀ j, 0 < p j := fun j ↦
    (bundling_high_atom_identity (hm_ge1 j) hμ hμd (hβ_low j) (hβ_high j)).1
  have h1β_eq : ∀ j, β j = 1 - 1 / Q j := fun j ↦ by
    dsimp [Q]; field_simp [(sub_pos.mpr (hβ_high j)).ne']; ring
  have hrev_eq : ∀ j,
      bundlingRevenue (m j) (p j) (iidTwoPointProd (m j) μ d (β j)) / (m j : ℝ) =
        (μ - (((m j : ℝ) - 1) / (m j : ℝ)) * (Q j / (Q j - 1)) * (d / 2)) *
          (1 - β j ^ (m j)) +
        ((1 - β j ^ (m j)) / ((m j : ℝ) / Q j)) * (d / 2) := fun j ↦ by
    dsimp [p]; rw [(bundling_high_atom_identity (hm_ge1 j) hμ hμd (hβ_low j) (hβ_high j)).2]
    dsimp [Q]; field_simp [(Nat.cast_pos.mpr (hm_ge1 j)).ne', (sub_pos.mpr (hβ_high j)).ne']
  have hterm1 : Tendsto (fun j ↦
      (μ - (((m j : ℝ) - 1) / (m j : ℝ)) * (Q j / (Q j - 1)) * (d / 2)) *
        (1 - β j ^ (m j))) atTop (nhds 0) := by
    have h1sub : Tendsto (fun j ↦ 1 - β j ^ (m j)) atTop (nhds 0) := by
      have h0 : Tendsto (fun j ↦ (1 : ℝ) - (1 - 1 / Q j) ^ (m j)) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub hpow_tend
      rw [sub_self] at h0; exact h0.congr fun j ↦ by rw [← h1β_eq j]
    have hbd : ∀ j,
        ‖μ - (((m j : ℝ) - 1) / (m j : ℝ)) * (Q j / (Q j - 1)) * (d / 2)‖ ≤ μ + d := by
      intro j; have hm_pos : (0 : ℝ) < m j := Nat.cast_pos.mpr (hm_ge1 j)
      have hQ1 : 0 < Q j - 1 := by linarith [hQ_gt2 j]
      have h1 : 0 ≤ ((m j : ℝ) - 1) / (m j : ℝ) :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm_ge1 j)) hm_pos.le
      have h2 : ((m j : ℝ) - 1) / (m j : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
      have h3 : 0 ≤ Q j / (Q j - 1) := div_nonneg (by linarith [hQ_gt2 j]) hQ1.le
      have h4 : Q j / (Q j - 1) ≤ 2 := (div_le_iff₀ hQ1).mpr (by linarith [hQ_gt2 j])
      have hnn : 0 ≤ (((m j : ℝ) - 1) / (m j : ℝ)) * (Q j / (Q j - 1)) * (d / 2) :=
        mul_nonneg (mul_nonneg h1 h3) (by positivity)
      have hle : (((m j : ℝ) - 1) / (m j : ℝ)) * (Q j / (Q j - 1)) * (d / 2) ≤ 1 * 2 * (d / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2 h4 h3 zero_le_one) (by positivity)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    exact Filter.isBoundedUnder_le_mul_tendsto_zero
      ⟨μ + d, eventually_atTop.mpr ⟨0, fun j _ ↦ hbd j⟩⟩ h1sub
  have hterm2 : Tendsto (fun j ↦ ((1 - β j ^ (m j)) / ((m j : ℝ) / Q j)) * (d / 2))
      atTop (nhds (1 * (d / 2))) :=
    (hrat_tend.congr fun j ↦ by rw [← h1β_eq j]).mul_const (d / 2)
  have htot : Tendsto (fun j ↦
      bundlingRevenue (m j) (p j) (iidTwoPointProd (m j) μ d (β j)) / (m j : ℝ))
      atTop (nhds (d / 2)) := by
    have hadd := hterm1.add hterm2; rw [zero_add, one_mul] at hadd
    exact hadd.congr fun j ↦ (hrev_eq j).symm
  linarith [le_of_tendsto htot (Eventually.of_forall fun j ↦ (hrev_lt j (p j) (hp_pos j).le).le)]

private lemma contra_of_div_tendsto_gt {μ d τ₀ ξ₁ b : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hτ₀ : 0 < τ₀) (hξ₁ : ξ₁ = (Real.exp (-1 / τ₀) * (d - μ)) / 2)
    (hb : b < μ - d / 2 + 2 * ξ₁)
    {m : ℕ → ℕ} (hm_mono : StrictMono m) (hm_ge1 : ∀ j, 1 ≤ m j) {β : ℕ → ℝ}
    (hβ_low : ∀ j, d / (2 * μ) ≤ β j) (hβ_high : ∀ j, β j < 1)
    (hrev_lt : ∀ j (p : ℝ), 0 ≤ p →
      bundlingRevenue (m j) p (iidTwoPointProd (m j) μ d (β j)) / (m j : ℝ) < b)
    {l : ℝ} (hl_gt : τ₀ < l)
    (htan : Tendsto (fun j ↦ (1 / (1 - β j)) / (m j : ℝ)) atTop (nhds l)) : False := by
  let Q : ℕ → ℝ := fun j ↦ 1 / (1 - β j)
  have hl_pos : 0 < l := hτ₀.trans hl_gt
  have hQ_gt2 : ∀ j, 2 < Q j := fun j ↦ by
    have hβ_half : 1 / 2 < β j :=
      ((div_lt_div_iff₀ two_pos (by positivity)).mpr (by linarith)).trans_le (hβ_low j)
    dsimp [Q]; rw [lt_div_iff₀ (sub_pos.mpr (hβ_high j))]; linarith
  have hexp_tend := tendsto_one_sub_inv_pow_exp hm_mono hl_pos htan
  have h1β_eq : ∀ j, β j = 1 - 1 / Q j := fun j ↦ by
    dsimp [Q]; field_simp [(sub_pos.mpr (hβ_high j)).ne']; ring
  have h1sub_tend : Tendsto (fun j ↦ 1 - β j ^ (m j)) atTop (nhds (1 - Real.exp (-1 / l))) :=
    (tendsto_const_nhds.sub hexp_tend).congr fun j ↦ by rw [← h1β_eq j]
  have hm_atTop : Tendsto (fun j ↦ (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_mono.tendsto_atTop
  have hQ_atTop : Tendsto Q atTop atTop :=
    (Tendsto.pos_mul_atTop hl_pos htan hm_atTop).congr fun j ↦
      div_mul_cancel₀ _ (Nat.cast_pos.mpr (hm_ge1 j)).ne'
  have hm_ratio : Tendsto (fun j ↦ ((m j : ℝ) - 1) / (m j : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun j ↦ 1 - (1 : ℝ) / (m j : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hm_atTop)
    rw [sub_zero] at h1; exact h1.congr fun j ↦ by field_simp [(Nat.cast_pos.mpr (hm_ge1 j)).ne']
  have hQ_ratio : Tendsto (fun j ↦ Q j / (Q j - 1)) atTop (nhds 1) := by
    have h1 : Tendsto (fun j ↦ (1 - 1 / Q j)⁻¹) atTop (nhds (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hQ_atTop)).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at h1
    exact h1.congr fun j ↦ by
      field_simp [(by linarith [hQ_gt2 j] : Q j ≠ 0), (by linarith [hQ_gt2 j] : Q j - 1 ≠ 0)]
  let p : ℕ → ℝ := fun j ↦
    ((m j - 1 : ℕ) : ℝ) * (μ - d / (2 * β j)) + (μ + d / (2 * (1 - β j)))
  have hp_pos : ∀ j, 0 < p j := fun j ↦
    (bundling_high_atom_identity (hm_ge1 j) hμ hμd (hβ_low j) (hβ_high j)).1
  have hp_tend : Tendsto (fun j ↦
      μ - (((m j : ℝ) - 1) / (m j : ℝ)) * (Q j / (Q j - 1)) * (d / 2) +
        (Q j / (m j : ℝ)) * (d / 2))
      atTop (nhds (μ - 1 * 1 * (d / 2) + l * (d / 2))) :=
    (tendsto_const_nhds.sub ((hm_ratio.mul hQ_ratio).mul_const (d / 2))).add
      (htan.mul_const (d / 2))
  have htot : Tendsto (fun j ↦
      bundlingRevenue (m j) (p j) (iidTwoPointProd (m j) μ d (β j)) / (m j : ℝ))
      atTop (nhds ((1 - Real.exp (-1 / l)) * (μ + (l - 1) * (d / 2)))) := by
    have hlim_eq : (1 - Real.exp (-1 / l)) * (μ - 1 * 1 * (d / 2) + l * (d / 2)) =
        (1 - Real.exp (-1 / l)) * (μ + (l - 1) * (d / 2)) := by ring
    rw [← hlim_eq]
    exact (h1sub_tend.mul hp_tend).congr fun j ↦
      (bundling_high_atom_identity (hm_ge1 j) hμ hμd (hβ_low j) (hβ_high j)).2.symm
  have hlim_ge := exp_limit_function_ge hμ hμd hτ₀ hl_gt.le
  linarith [le_of_tendsto htot (Eventually.of_forall fun j ↦ (hrev_lt j (p j) (hp_pos j).le).le)]

private lemma eventually_ge_of_lt_asymptotic_gap {μ d : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hd : d < 2 * μ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ b : ℝ, b < μ - d / 2 + ξ →
      ∀ᶠ m : ℕ in atTop, b ≤ iidTwoPointMinimaxBundling m μ d := by
  have hd_pos : 0 < d := hμ.trans hμd
  let ξ₀ : ℝ := (d - μ) / 2; have hξ₀_pos : 0 < ξ₀ := by dsimp [ξ₀]; linarith
  let r : ℝ := d / (2 * μ)
  have hr_pos : 0 < r := div_pos hd_pos (by positivity)
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hd
  let c₀ : ℝ := (1 + r) / 2; have hc₀_lt : c₀ < 1 := by dsimp [c₀]; linarith
  let γ : ℝ := (1 - r) / 4
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  have hc₀_prod : d / 2 < c₀ * (1 - γ) * μ := by
    have hid : c₀ * (1 - γ) * μ - d / 2 = μ * ((1 - r) * (3 - r) / 8) := by
      dsimp [c₀, γ, r]; field_simp [hμ.ne']; ring
    linarith [mul_pos hμ (by nlinarith : 0 < (1 - r) * (3 - r) / 8)]
  let K : ℝ := (d / (2 * γ * μ)) ^ 2; have hK_pos : 0 < K := by dsimp [K]; positivity
  let τ₀ : ℝ := (1 - c₀) / K; have hτ₀_pos : 0 < τ₀ := div_pos (sub_pos.mpr hc₀_lt) hK_pos
  have hτ₀_eq : 1 - K * τ₀ = c₀ := by dsimp [τ₀]; field_simp [hK_pos.ne']; ring
  let ξ₁ : ℝ := (Real.exp (-1 / τ₀) * (d - μ)) / 2
  have hξ₁_pos : 0 < ξ₁ := mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hμd)) (by norm_num)
  have hξ₁_eq : 2 * ξ₁ = Real.exp (-1 / τ₀) * (d - μ) := by dsimp [ξ₁]; ring
  let ξ : ℝ := min ξ₀ ξ₁
  refine ⟨ξ, lt_min hξ₀_pos hξ₁_pos, fun b hb ↦ ?_⟩
  by_cases hb0 : b ≤ 0
  · exact Eventually.of_forall fun m ↦ hb0.trans (iidTwoPointMinimaxBundling_nonneg m hμ hd_pos.le)
  · push Not at hb0; by_contra hnot
    have hfreq : ∃ᶠ m : ℕ in atTop, iidTwoPointMinimaxBundling m μ d < b := by
      simpa only [Filter.not_eventually, not_le] using hnot
    obtain ⟨φ, hφ_mono, hφ_lt⟩ :=
      extraction_of_frequently_atTop (hfreq.and_eventually (eventually_ge_atTop 1))
    have hP_choice : ∀ k : ℕ, ∃ α : ℝ,
        d / (2 * μ) ≤ α ∧ α < 1 ∧
          (⨆ p : {p : ℝ // 0 ≤ p},
            bundlingRevenue (φ k) p.1 (iidTwoPointProd (φ k) μ d α) / (φ k : ℝ)) < b := by
      intro k
      have : Nonempty (iidTwoPointProdSet (φ k) μ d) :=
        ((nonempty_iidTwoPointProdSet_iff (φ k) hμ).mpr hd).to_subtype
      obtain ⟨P, hP_lt⟩ := exists_lt_of_ciInf_lt (hφ_lt k).1
      rcases P.2 with ⟨α, hα_low, hα_high, hP_eq⟩
      exact ⟨α, hα_low, hα_high, hP_eq ▸ hP_lt⟩
    choose α hα_low hα_high hα_sup using hP_choice
    let q : ℕ → ℝ := fun k ↦ 1 / (1 - α k)
    have hq_nonneg : ∀ k, 0 ≤ q k / (φ k : ℝ) := fun k ↦
      div_nonneg (div_nonneg zero_le_one (sub_pos.mpr (hα_high k)).le) (Nat.cast_nonneg _)
    obtain ⟨θ, hθ_mem, ψ, hψ_mono, hθ_tend⟩ := isCompact_Icc.tendsto_subseq
      (fun k ↦ ⟨Real.arctan_nonneg.mpr (hq_nonneg k),
        (Real.arctan_lt_pi_div_two (q k / (φ k : ℝ))).le⟩)
    let m : ℕ → ℕ := φ ∘ ψ; let β : ℕ → ℝ := α ∘ ψ; let Q : ℕ → ℝ := q ∘ ψ
    have hm_mono : StrictMono m := hφ_mono.comp hψ_mono
    have hm_ge1 : ∀ j, 1 ≤ m j := fun j ↦ (hφ_lt (ψ j)).2
    have hrev_lt : ∀ j (p : ℝ), 0 ≤ p →
        bundlingRevenue (m j) p (iidTwoPointProd (m j) μ d (β j)) / (m j : ℝ) < b := by
      intro j p hp
      have hPm := iidTwoPointProd_mem_meanMadProdSet (m j) hd_pos.le
        (hα_low (ψ j)) (hα_high (ψ j)) hμ
      exact (le_ciSup (bddAbove_bundlingRevenue_div hPm) ⟨p, hp⟩).trans_lt (hα_sup (ψ j))
    have hb_d2 : b < d / 2 := by have h1 : ξ ≤ ξ₀ := min_le_left _ _; dsimp [ξ₀] at h1; linarith
    rcases eq_or_lt_of_le hθ_mem.2 with rfl | hθ_lt
    · have hdiv_atTop : Tendsto (fun j ↦ Q j / (m j : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro M
        obtain ⟨J, hJ⟩ := eventually_atTop.mp
          (hθ_tend.eventually (Ioi_mem_nhds (Real.arctan_lt_pi_div_two M)))
        exact ⟨J, fun j hj ↦ (Real.arctan_lt_arctan_iff.mp (hJ j hj)).le⟩
      exact contra_of_div_atTop hμ hμd hb_d2 hm_ge1 (fun j ↦ hα_low (ψ j))
        (fun j ↦ hα_high (ψ j)) hrev_lt hdiv_atTop
    · have hθ_Ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_lt⟩
      have htan_tend : Tendsto (fun j ↦ Q j / (m j : ℝ)) atTop (nhds (Real.tan θ)) :=
        ((Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hθ_Ioo).ne').tendsto.comp
          hθ_tend).congr fun j ↦ Real.tan_arctan _
      rcases le_or_gt (Real.tan θ) τ₀ with hl_le | hl_gt
      · let p : ℕ → ℝ := fun j ↦ (1 - γ) * (m j : ℝ) * μ
        have hp_pos : ∀ j, 0 < p j := fun j ↦
          mul_pos (mul_pos (sub_pos.mpr hγ_lt) (Nat.cast_pos.mpr (hm_ge1 j))) hμ
        have hm_inv : Tendsto (fun j ↦ (2 : ℝ) / (m j : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp hm_mono.tendsto_atTop)
        have hsum_tend : Tendsto (fun j ↦ (2 : ℝ) / (m j : ℝ) + Q j / (m j : ℝ))
            atTop (nhds (0 + Real.tan θ)) := hm_inv.add htan_tend
        rw [zero_add] at hsum_tend
        have hlow_tend : Tendsto (fun j ↦
            (1 - γ) * μ * (1 - K * ((2 : ℝ) / (m j : ℝ) + Q j / (m j : ℝ))))
            atTop (nhds ((1 - γ) * μ * (1 - K * Real.tan θ))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum_tend))
        have hlim_ge : d / 2 < (1 - γ) * μ * (1 - K * Real.tan θ) := by
          have h1 : c₀ ≤ 1 - K * Real.tan θ := by
            linarith [mul_le_mul_of_nonneg_left hl_le hK_pos.le, hτ₀_eq]
          have h2 : c₀ * (1 - γ) * μ ≤ (1 - γ) * μ * (1 - K * Real.tan θ) := by
            have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos (sub_pos.mpr hγ_lt) hμ).le
            linarith [show c₀ * ((1 - γ) * μ) = c₀ * (1 - γ) * μ by ring,
              show (1 - K * Real.tan θ) * ((1 - γ) * μ) =
                (1 - γ) * μ * (1 - K * Real.tan θ) by ring]
          linarith
        have hle_b := le_of_tendsto hlow_tend (Eventually.of_forall fun j ↦
          (bundling_chebyshev_lower_bound (hm_ge1 j) hμ hμd hγ_pos hγ_lt
            (hα_low (ψ j)) (hα_high (ψ j))).trans (hrev_lt j (p j) (hp_pos j).le).le)
        linarith
      · exact contra_of_div_tendsto_gt hμ hμd hτ₀_pos rfl
          (by linarith [min_le_right ξ₀ ξ₁, hξ₁_eq]) hm_mono hm_ge1
          (fun j ↦ hα_low (ψ j)) (fun j ↦ hα_high (ψ j)) hrev_lt hl_gt htan_tend

/-- Strict asymptotic minimax gap (`Proposition `) for deterministic
bundling over i.i.d. two-point mean–MAD product distributions when `0 < μ < d < 2 * μ`. -/
theorem exists_gap_iidTwoPointMinimaxBundling {μ d : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hd : d < 2 * μ) :
    ∃ ξ : ℝ, 0 < ξ ∧
      μ - d / 2 + ξ ≤ Filter.liminf (fun m : ℕ ↦ iidTwoPointMinimaxBundling m μ d) atTop := by
  obtain ⟨ξ, hξ_pos, hbound⟩ := eventually_ge_of_lt_asymptotic_gap hμ hμd hd
  refine ⟨ξ, hξ_pos, ?_⟩
  have hd_pos : 0 < d := hμ.trans hμd
  have hu_cob : atTop.IsCoboundedUnder (· ≥ ·) (fun m : ℕ ↦ iidTwoPointMinimaxBundling m μ d) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨μ, eventually_atTop.mpr ⟨1, fun m hm ↦
      (iidTwoPointMinimaxBundling_le_iidTwoPointMinimaxDet m hμ hd_pos.le).trans
        (iidTwoPointMinimaxDet_le_mean hm hμ hd_pos.le hd)⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  linarith [le_liminf_of_le hu_cob (hbound (μ - d / 2 + ξ - ε) (by linarith))]

/-- Strict asymptotic minimax gap (`Proposition `) for deterministic
truthful mechanisms over i.i.d. two-point mean–MAD product distributions when `0 < μ < d < 2 * μ`.
-/
theorem exists_gap_iidTwoPointMinimaxDet {μ d : ℝ} (hμ : 0 < μ) (hμd : μ < d)
    (hd : d < 2 * μ) :
    ∃ ξ : ℝ, 0 < ξ ∧
      μ - d / 2 + ξ ≤ Filter.liminf (fun m : ℕ ↦ iidTwoPointMinimaxDet m μ d) atTop := by
  obtain ⟨ξ, hξ_pos, hgap⟩ := exists_gap_iidTwoPointMinimaxBundling hμ hμd hd
  refine ⟨ξ, hξ_pos, hgap.trans ?_⟩
  have hd_pos : 0 < d := hμ.trans hμd
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ ↦ iidTwoPointMinimaxBundling m μ d) :=
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun m ↦ iidTwoPointMinimaxBundling_nonneg m hμ hd_pos.le)⟩
  have hv_cob : atTop.IsCoboundedUnder (· ≥ ·) (fun m : ℕ ↦ iidTwoPointMinimaxDet m μ d) :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨μ, eventually_atTop.mpr ⟨1, fun m hm ↦ iidTwoPointMinimaxDet_le_mean hm hμ hd_pos.le hd⟩⟩
  exact liminf_le_liminf
    (Eventually.of_forall fun (m : ℕ) ↦
      iidTwoPointMinimaxBundling_le_iidTwoPointMinimaxDet m hμ hd_pos.le)
    hu_ge hv_cob

end AsymptoticMinimaxGap

/-! ### Exact `d = μ` Boundary Counterexample -/

section EqualMeanMadCounterexample

private lemma two_pow_pred_le_factorial {r : ℕ} (hr : 1 ≤ r) : 2 ^ (r - 1) ≤ Nat.factorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr with h1 | hr2
    · cases h1; norm_num
    · calc 2 ^ ((r + 1) - 1)
          = 2 * 2 ^ (r - 1) := by rw [show (r + 1) - 1 = (r - 1) + 1 by omega, pow_succ']
        _ ≤ (r + 1) * Nat.factorial r := Nat.mul_le_mul hr2 (ih (Nat.lt_succ_iff.mp hr2))
        _ = Nat.factorial (r + 1) := (Nat.factorial_succ r).symm

private lemma le_two_pow_pred {j : ℕ} (hj : 2 ≤ j) : j ≤ 2 ^ (j - 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj with h2 | hj3
    · cases h2; norm_num
    · calc j + 1
          ≤ j + j := Nat.add_le_add_left (by omega) j
        _ = 2 * j := (two_mul j).symm
        _ ≤ 2 * 2 ^ (j - 1) := Nat.mul_le_mul_left 2 (ih (Nat.lt_succ_iff.mp hj3))
        _ = 2 ^ ((j + 1) - 1) := by rw [show (j + 1) - 1 = (j - 1) + 1 by omega, pow_succ']

private lemma sum_geom_quarter_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hmul : (∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k + 1)) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    linarith

private lemma weighted_tail_binomial_sum_le {m j : ℕ} (hm : 2 ≤ m) (hj : 2 ≤ j) (hjm : j ≤ m) :
    let α : ℝ := 1 - (m : ℝ)⁻¹ ^ 2
    (j : ℝ) * (∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)) ≤
      4 / (3 * (m : ℝ) ^ 2) := by
  intro α
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1α_eq : 1 - α = 1 / (m : ℝ) ^ 2 := by dsimp [α]; ring
  have hα_nn : 0 ≤ α := by
    have hinv : 1 / (m : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hα_le : α ≤ 1 := sub_le_self 1 (by positivity)
  have hterm : ∀ r ∈ Finset.Icc j m,
      α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ) ≤
        (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) * (1 / 4 : ℝ) ^ (r - j) := by
    intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hjr, _⟩
    have hr1 : 1 ≤ r := (by omega : 1 ≤ 2).trans (hj.trans hjr)
    have hpow_α : α ^ (m - r) ≤ 1 := pow_le_one₀ hα_nn hα_le
    have hpow_1α : (1 - α) ^ r = 1 / (m : ℝ) ^ (2 * r) := by
      rw [h1α_eq, one_div_pow, ← pow_mul]
    have h2pow : (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (r - j) ≤ (Nat.factorial r : ℝ) := by
      rw [← pow_add, show (j - 1) + (r - j) = r - 1 by omega]
      exact_mod_cast two_pow_pred_le_factorial hr1
    have hmpow : (m : ℝ) ^ j * (2 : ℝ) ^ (r - j) ≤ (m : ℝ) ^ r := by
      calc (m : ℝ) ^ j * (2 : ℝ) ^ (r - j)
          ≤ (m : ℝ) ^ j * (m : ℝ) ^ (r - j) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hm2 _) (by positivity)
        _ = (m : ℝ) ^ r := by rw [← pow_add, show j + (r - j) = r by omega]
    have hden_ge : (2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j * (4 : ℝ) ^ (r - j) ≤
        (Nat.factorial r : ℝ) * (m : ℝ) ^ r := by
      calc (2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j * (4 : ℝ) ^ (r - j)
          = ((2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (r - j)) * ((m : ℝ) ^ j * (2 : ℝ) ^ (r - j)) := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
        _ ≤ (Nat.factorial r : ℝ) * (m : ℝ) ^ r :=
            mul_le_mul h2pow hmpow (by positivity) (by positivity)
    calc α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)
        ≤ 1 * (1 / (m : ℝ) ^ (2 * r)) * ((m : ℝ) ^ r / (Nat.factorial r : ℝ)) := by
          have h1α_nn : 0 ≤ 1 - α := by positivity
          exact mul_le_mul (mul_le_mul hpow_α hpow_1α.le (by positivity) zero_le_one)
            (Nat.choose_le_pow_div r m) (by positivity) (by positivity)
      _ = 1 / ((Nat.factorial r : ℝ) * (m : ℝ) ^ r) := by
          rw [show 2 * r = r + r by ring, pow_add]; field_simp [hm_pos.ne']
      _ ≤ 1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j * (4 : ℝ) ^ (r - j)) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) * (1 / 4 : ℝ) ^ (r - j) := by
          rw [one_div_pow]; ring
  have hsub : Finset.Icc j m ⊆ (Finset.range (m + 1 - j)).image (fun k ↦ j + k) := fun r hr ↦ by
    rcases Finset.mem_Icc.mp hr with ⟨hjr, hrm⟩
    exact Finset.mem_image.mpr ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le : (∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)) ≤
      (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) * (4 / 3) := by
    calc ∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)
        ≤ ∑ r ∈ Finset.Icc j m,
            (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) * (1 / 4 : ℝ) ^ (r - j) :=
          Finset.sum_le_sum hterm
      _ = (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) *
            ∑ r ∈ Finset.Icc j m, (1 / 4 : ℝ) ^ (r - j) := (Finset.mul_sum ..).symm
      _ ≤ (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) *
            ∑ r ∈ (Finset.range (m + 1 - j)).image (fun k ↦ j + k), (1 / 4 : ℝ) ^ (r - j) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
      _ = (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) *
            ∑ k ∈ Finset.range (m + 1 - j), (1 / 4 : ℝ) ^ k := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]; simp [add_tsub_cancel_left]
      _ ≤ (1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (sum_geom_quarter_le _) (by positivity)
  have hj_div : (j : ℝ) / (2 : ℝ) ^ (j - 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast le_two_pow_pred hj)
  have hm_inv : 1 / (m : ℝ) ^ j ≤ 1 / (m : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hj)
  calc (j : ℝ) * (∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ))
      ≤ (j : ℝ) * ((1 / ((2 : ℝ) ^ (j - 1) * (m : ℝ) ^ j)) * (4 / 3)) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg j)
    _ = ((j : ℝ) / (2 : ℝ) ^ (j - 1)) * (1 / (m : ℝ) ^ j) * (4 / 3) := by ring
    _ ≤ 1 * (1 / (m : ℝ) ^ 2) * (4 / 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hj_div hm_inv (by positivity) zero_le_one) (by norm_num)
    _ = 4 / (3 * (m : ℝ) ^ 2) := by ring

private lemma bundlingRevenue_counterexample_div_le {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : 2 ≤ m)
    (p : {p : ℝ // 0 ≤ p}) :
    bundlingRevenue m p.1 (iidTwoPointProd m μ μ (1 - (m : ℝ)⁻¹ ^ 2)) / m ≤
      μ / 2 + 2 * μ / m := by
  let α : ℝ := 1 - (m : ℝ)⁻¹ ^ 2; let P : Fin m → Measure ℝ := iidTwoPointProd m μ μ α
  let x₀ : ℝ := μ - μ / (2 * α); let x₁ : ℝ := μ + μ / (2 * (1 - α))
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1α_eq : 1 - α = 1 / (m : ℝ) ^ 2 := by dsimp [α]; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
  have hα_ge : 3 / 4 ≤ α := by
    have hinv : 1 / (m : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt : α < 1 := sub_lt_self 1 (by positivity : 0 < (m : ℝ)⁻¹ ^ 2)
  have hx₀_lt : x₀ < μ / 2 := by
    have hdiv : μ / 2 < μ / (2 * α) := div_lt_div_of_pos_left hμ (by positivity) (by linarith)
    dsimp [x₀]; linarith
  have hx₁_eq : x₁ = μ + μ * (m : ℝ) ^ 2 / 2 := by
    dsimp [x₁]; rw [h1α_eq]; field_simp [hm_pos.ne']
  let g : ℕ → ℝ := fun r ↦ ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * x₁
  rcases le_or_gt p.1 (g 0) with hp_low | hp_gt0
  · have : ∀ i, IsProbabilityMeasure (P i) := instIsProbabilityMeasureIidTwoPointProd m μ μ α
    calc bundlingRevenue m p.1 P / m
        ≤ p.1 / m := div_le_div_of_nonneg_right (bundlingRevenue_le_self m p.2 P) hm_pos.le
      _ ≤ g 0 / m := div_le_div_of_nonneg_right hp_low hm_pos.le
      _ = x₀ := by dsimp [g]; simp [hm_pos.ne']
      _ ≤ μ / 2 + 2 * μ / m := by linarith [show 0 ≤ 2 * μ / m by positivity]
  · rcases lt_or_ge (g m) p.1 with hp_high | hp_le_m
    · have hle : ((m - (m + 1 - 1) : ℕ) : ℝ) * x₀ + ((m + 1 - 1 : ℕ) : ℝ) * x₁ < p.1 := by
        dsimp [g] at hp_high; simpa using hp_high
      have hprob0 : (Measure.pi P).real {v | p.1 ≤ ∑ i, v i} ≤ 0 := by
        simpa [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self m)] using
          iidTwoPointProd_measureReal_sum_ge_le_Icc le_rfl hμ hα_pos hα_lt hle
      rw [bundlingRevenue_def, le_antisymm hprob0 measureReal_nonneg, mul_zero, zero_div]
      positivity
    · let S_idx : Finset ℕ := (Finset.Icc 1 m).filter (fun r ↦ p.1 ≤ g r)
      have hm_mem : m ∈ S_idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hp_le_m⟩
      let j : ℕ := S_idx.min' ⟨m, hm_mem⟩
      have hj_mem : j ∈ S_idx := Finset.min'_mem S_idx ⟨m, hm_mem⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1 with ⟨hj₁, hjm⟩
      have hp_le_gj : p.1 ≤ g j := (Finset.mem_filter.mp hj_mem).2
      have hgj_pred_lt : g (j - 1) < p.1 := by
        rcases eq_or_lt_of_le hj₁ with h1 | hj2
        · rw [← h1, Nat.sub_self]; exact hp_gt0
        · have hj_pred_not : j - 1 ∉ S_idx := fun hmem ↦
            not_lt_of_ge (Finset.min'_le S_idx (j - 1) hmem) (Nat.sub_lt (by omega) one_pos)
          by_contra hle
          exact hj_pred_not (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hle⟩)
      have hprob_le := iidTwoPointProd_measureReal_sum_ge_le_Icc
        (hjm.trans (Nat.le_succ m)) hμ hα_pos hα_lt hgj_pred_lt
      rw [bundlingRevenue_def, mul_div_right_comm]
      have hrev_le : (p.1 / m) * (Measure.pi P).real {v | p.1 ≤ ∑ i, v i} ≤
          (g j / m) * ∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hp_le_gj hm_pos.le) hprob_le
          measureReal_nonneg (div_nonneg (p.2.trans hp_le_gj) hm_pos.le)
      refine hrev_le.trans ?_
      rcases eq_or_lt_of_le hj₁ with hj_eq | hj2
      · rw [← hj_eq]
        let f : ℕ → ℝ := fun r ↦ α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)
        have hIcc_eq : Finset.Icc 1 m = (Finset.range (m + 1)).erase 0 := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
        have hsum_eq : (∑ r ∈ Finset.Icc 1 m, f r) = 1 - α ^ m := by
          have hadd := Finset.add_sum_erase (Finset.range (m + 1)) f
            (Finset.mem_range.mpr (Nat.succ_pos m))
          have htot : (∑ r ∈ Finset.range (m + 1), f r) = 1 := twoPoint_binomial_sum_eq_one m α
          have hf0 : f 0 = α ^ m := by simp [f]
          rw [hIcc_eq]; linarith
        have hbern : 1 - α ^ m ≤ 1 / (m : ℝ) := by
          have h1 := one_add_mul_le_pow (a := -(1 - α)) (by linarith) m
          have ha : 1 + (m : ℝ) * -(1 - α) = 1 - (m : ℝ) * (1 - α) := by ring
          have hb : (1 + -(1 - α)) ^ m = α ^ m := by ring
          have h3 : (m : ℝ) * (1 - α) = 1 / (m : ℝ) := by rw [h1α_eq]; field_simp [hm_pos.ne']
          linarith
        have hg1_le : g 1 / m ≤ μ * (m : ℝ) / 2 + μ / 2 + μ / (2 * (m : ℝ)) := by
          have hmul : ((m : ℝ) - 1) * x₀ ≤ ((m : ℝ) - 1) * (μ / 2) :=
            mul_le_mul_of_nonneg_left hx₀_lt.le (by linarith)
          calc g 1 / m
              = (((m : ℝ) - 1) * x₀ + (μ + μ * (m : ℝ) ^ 2 / 2)) / m := by
                dsimp [g]; rw [Nat.cast_sub (by omega : 1 ≤ m), hx₁_eq]; simp
            _ ≤ (((m : ℝ) - 1) * (μ / 2) + (μ + μ * (m : ℝ) ^ 2 / 2)) / m := by gcongr
            _ = μ * (m : ℝ) / 2 + μ / 2 + μ / (2 * (m : ℝ)) := by
                field_simp [hm_pos.ne']; ring
        have hinv1 : μ / (2 * (m : ℝ)) ≤ μ / m :=
          div_le_div_of_nonneg_left hμ.le hm_pos (by linarith)
        have hinv2 : μ / (2 * (m : ℝ) ^ 2) ≤ μ / m :=
          div_le_div_of_nonneg_left hμ.le hm_pos (by nlinarith)
        calc (g 1 / m) * (∑ r ∈ Finset.Icc 1 m, f r)
            = (g 1 / m) * (1 - α ^ m) := by rw [hsum_eq]
          _ ≤ (μ * (m : ℝ) / 2 + μ / 2 + μ / (2 * (m : ℝ))) * (1 / (m : ℝ)) :=
              mul_le_mul hg1_le hbern (sub_nonneg.mpr (pow_le_one₀ hα_pos.le hα_lt.le))
                (by positivity)
          _ = μ / 2 + μ / (2 * (m : ℝ)) + μ / (2 * (m : ℝ) ^ 2) := by
              field_simp [hm_pos.ne']
          _ ≤ μ / 2 + 2 * μ / m := by linarith [show 2 * μ / m = μ / m + μ / m by ring]
      · have hgj_le : g j / m ≤ (j : ℝ) * μ * (m : ℝ) := by
          have hj2_real : (2 : ℝ) ≤ j := by exact_mod_cast hj2
          have hjm_ge : (4 : ℝ) ≤ (j : ℝ) * (m : ℝ) := by nlinarith
          have hμ_le : μ ≤ (j : ℝ) * μ * (m : ℝ) / 2 := by nlinarith
          have hx₀_le : x₀ ≤ μ := by linarith [hx₀_lt]
          have hmj_nn : (0 : ℝ) ≤ (m : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hjm)
          calc g j / m
              = (((m : ℝ) - j) * x₀ + (j : ℝ) * (μ + μ * (m : ℝ) ^ 2 / 2)) / m := by
                dsimp [g]; rw [Nat.cast_sub hjm, hx₁_eq]
            _ ≤ (((m : ℝ) - j) * μ + (j : ℝ) * (μ + μ * (m : ℝ) ^ 2 / 2)) / m := by gcongr
            _ = μ + (j : ℝ) * μ * (m : ℝ) / 2 := by field_simp [hm_pos.ne']; ring
            _ ≤ (j : ℝ) * μ * (m : ℝ) := by linarith
        have hsum_nn :
            0 ≤ ∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ) :=
          Finset.sum_nonneg fun r _ ↦ by positivity
        calc (g j / m) * (∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ))
            ≤ ((j : ℝ) * μ * (m : ℝ)) *
                (∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)) :=
              mul_le_mul_of_nonneg_right hgj_le hsum_nn
          _ = μ * (m : ℝ) * ((j : ℝ) *
                ∑ r ∈ Finset.Icc j m, α ^ (m - r) * (1 - α) ^ r * (m.choose r : ℝ)) := by ring
          _ ≤ μ * (m : ℝ) * (4 / (3 * (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (weighted_tail_binomial_sum_le hm hj2 hjm) (by positivity)
          _ = (4 / 3) * μ / m := by field_simp [hm_pos.ne']
          _ ≤ μ / 2 + 2 * μ / m := by
              linarith [div_le_div_of_nonneg_right (by linarith : (4 / 3 : ℝ) * μ ≤ 2 * μ)
                hm_pos.le, show 0 ≤ μ / 2 by positivity]

/-- Boundary counterexample sequence at `d = μ`: for `0 < μ` and `m ≥ 2`, the i.i.d. two-point
product law with `α(m) = 1 - m⁻²` lies in `iidTwoPointProdSet m μ μ`, and the supremum of
normalized deterministic bundling revenue under this law converges to `μ / 2` as `m → ∞`. -/
theorem tendsto_sup_bundlingRevenue_counterexample_at_eq {μ : ℝ} (hμ : 0 < μ) :
    (∀ m : ℕ, 2 ≤ m →
      iidTwoPointProd m μ μ (1 - (m : ℝ)⁻¹ ^ 2) ∈ iidTwoPointProdSet m μ μ) ∧
    Tendsto
      (fun m : ℕ ↦ ⨆ p : {p : ℝ // 0 ≤ p},
        bundlingRevenue m p.1 (iidTwoPointProd m μ μ (1 - (m : ℝ)⁻¹ ^ 2)) / m)
      atTop (nhds (μ / 2)) := by
  have hmem : ∀ m : ℕ, 2 ≤ m →
      iidTwoPointProd m μ μ (1 - (m : ℝ)⁻¹ ^ 2) ∈ iidTwoPointProdSet m μ μ := by
    intro m hm; have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hinv_le : (m : ℝ)⁻¹ ^ 2 ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hlow : μ / (2 * μ) ≤ 1 - (m : ℝ)⁻¹ ^ 2 := by
      have heq : μ / (2 * μ) = 1 / 2 := by field_simp [hμ.ne']
      linarith
    exact iidTwoPointProd_mem_iidTwoPointProdSet m hlow (sub_lt_self 1 (by positivity))
  refine ⟨hmem, ?_⟩
  have hinv_sq : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ ^ 2) atTop (nhds (0 ^ 2)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2
  rw [zero_pow (by norm_num)] at hinv_sq
  have hα_tend : Tendsto (fun m : ℕ ↦ 1 - (m : ℝ)⁻¹ ^ 2) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv_sq
  have hlow_tend : Tendsto (fun m : ℕ ↦ μ - μ / (2 * (1 - (m : ℝ)⁻¹ ^ 2)))
      atTop (nhds (μ - μ / (2 * 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div (hα_tend.const_mul 2) (by norm_num))
  rw [show μ - μ / (2 * (1 : ℝ)) = μ / 2 by ring] at hlow_tend
  have hhigh_tend : Tendsto (fun m : ℕ ↦ μ / 2 + 2 * μ / (m : ℝ)) atTop (nhds (μ / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hhigh_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    let α : ℝ := 1 - (m : ℝ)⁻¹ ^ 2; let P : Fin m → Measure ℝ := iidTwoPointProd m μ μ α
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hinv_le : (m : ℝ)⁻¹ ^ 2 ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_lt : α < 1 := sub_lt_self 1 (by positivity : 0 < (m : ℝ)⁻¹ ^ 2)
    let x₀ : ℝ := μ - μ / (2 * α)
    have hx₀_pos : 0 < x₀ := by
      have hdiv : μ / (2 * α) < μ := (div_lt_iff₀ (by positivity)).mpr (by dsimp [α]; nlinarith)
      dsimp [x₀]; linarith
    let p₀ : {p : ℝ // 0 ≤ p} := ⟨(m : ℝ) * x₀, mul_nonneg hm_pos.le hx₀_pos.le⟩
    have hPm : P ∈ meanMadProdSet m μ μ :=
      iidTwoPointProdSet_subset_meanMadProdSet m hμ hμ.le (hmem m hm)
    have hprob1 : (Measure.pi P).real {v | p₀.1 ≤ ∑ i, v i} = 1 := by
      rw [iidTwoPointProd_measureReal_sum_ge m hμ hα_pos hα_lt p₀.1]
      have hF : (Finset.range (m + 1)).filter
          (fun r ↦ p₀.1 ≤ ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * (μ + μ / (2 * (1 - α)))) =
          Finset.range (m + 1) := by
        rw [Finset.filter_eq_self]; intro r hr
        have hx₀₁ : x₀ ≤ μ + μ / (2 * (1 - α)) := (twoPoint_atoms_lt hμ hα_pos hα_lt).le
        have hmul : (r : ℝ) * x₀ ≤ (r : ℝ) * (μ + μ / (2 * (1 - α))) :=
          mul_le_mul_of_nonneg_left hx₀₁ (Nat.cast_nonneg r)
        have heq : ((m - r : ℕ) : ℝ) * x₀ + (r : ℝ) * x₀ = p₀.1 := by
          dsimp [p₀]; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]; ring
        linarith
      rw [hF]; exact twoPoint_binomial_sum_eq_one m α
    have hrev_eq : bundlingRevenue m p₀.1 P / m = μ - μ / (2 * (1 - (m : ℝ)⁻¹ ^ 2)) := by
      rw [bundlingRevenue_def, hprob1, mul_one]; dsimp [p₀, x₀, α]; field_simp [hm_pos.ne']
    exact hrev_eq.symm.trans_le (le_ciSup (bddAbove_bundlingRevenue_div hPm) p₀)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact ciSup_le (bundlingRevenue_counterexample_div_le hμ hm)

/-- Counterexample refuting `Proposition ` at the boundary `d = μ`:
for every `μ > 0`, there is no `ξ > 0` such that
`μ - μ / 2 + ξ ≤ Filter.liminf (fun m : ℕ ↦ iidTwoPointMinimaxBundling m μ μ) atTop`. -/
theorem erratum_cor_asymptotic_minmax_at_eq {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ ξ : ℝ, 0 < ξ ∧
      μ - μ / 2 + ξ ≤ Filter.liminf (fun m : ℕ ↦ iidTwoPointMinimaxBundling m μ μ) atTop := by
  rintro ⟨ξ, hξ_pos, hlim_ge⟩
  obtain ⟨hmem, htend⟩ := tendsto_sup_bundlingRevenue_counterexample_at_eq hμ
  let u : ℕ → ℝ := fun m ↦ iidTwoPointMinimaxBundling m μ μ
  let v : ℕ → ℝ := fun m ↦ ⨆ p : {p : ℝ // 0 ≤ p},
    bundlingRevenue m p.1 (iidTwoPointProd m μ μ (1 - (m : ℝ)⁻¹ ^ 2)) / m
  have hle_sup : ∀ m : ℕ, 2 ≤ m → u m ≤ v m := fun m hm ↦
    ciInf_le (bddBelow_iidTwoPointMinimaxBundling m hμ hμ.le)
      ⟨iidTwoPointProd m μ μ (1 - (m : ℝ)⁻¹ ^ 2), hmem m hm⟩
  have hu_ge : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun m ↦ iidTwoPointMinimaxBundling_nonneg m hμ hμ.le)⟩
  have hv_cob : atTop.IsCoboundedUnder (· ≥ ·) v :=
    htend.isBoundedUnder_le.isCoboundedUnder_ge
  have hlim_le : Filter.liminf u atTop ≤ μ / 2 := by
    have h1 := liminf_le_liminf (eventually_atTop.mpr ⟨2, hle_sup⟩) hu_ge hv_cob
    rwa [htend.liminf_eq] at h1
  linarith

/-- Concrete boundary counterexample at `μ = 1, d = 1` showing that no positive gap `ξ > 0` holds
in `Proposition ` when `d = μ`. -/
theorem erratum_cor_asymptotic_minmax_at_one :
    ¬ ∃ ξ : ℝ, 0 < ξ ∧
      (1 : ℝ) - 1 / 2 + ξ ≤ Filter.liminf (fun m : ℕ ↦ iidTwoPointMinimaxBundling m 1 1) atTop :=
  erratum_cor_asymptotic_minmax_at_eq one_pos

end EqualMeanMadCounterexample

end Papers.arxiv_2510_04343
