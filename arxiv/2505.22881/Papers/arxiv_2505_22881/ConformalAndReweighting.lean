module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungki Im, Wyame Benslimane, Paul Grigas,
   "Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust
   Constraints", arXiv:2505.22881 (v1), https://arxiv.org/abs/2505.22881v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.ConditionalProbability

/-!
# Split Conformal Prediction, Truncated Distributions, and Importance Reweighting

This module formalizes Section 3 and Appendix A.2 of Hyungki Im, Wyame Benslimane, and Paul Grigas,
*Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust Constraints*
(`arXiv:2505.22881v1`), under standard Lean axioms.

Specifically, we formalize:
1. **Split conformal prediction** (Section 3.1): the $\ell_2$ non-conformity score
   $s(\mathbf{x}, \mathbf{a}) = \|\mathbf{a} - \hat{g}(\mathbf{x})\|_2$, tie-safe empirical
   order statistics and quantile threshold $Q^{1-\alpha}$ at rank
   $k = \lceil (n_c + 1)(1 - \alpha) \rceil$, the conformal uncertainty ball
   $\mathcal{U}(\mathbf{x}) = \{\tilde{\mathbf{a}} : \|\tilde{\mathbf{a}} - \hat{g}(\mathbf{x})\|_2
   \le Q^{1-\alpha}\}$, the deterministic leave-one-out rank inequality, and the marginal coverage
   guarantee $\mathbb{P}(\mathbf{a}_{\mathrm{test}} \in \mathcal{U}(\mathbf{x}_{\mathrm{test}}))
   \ge 1 - \alpha$ under i.i.d. sampling.
2. **Data truncation and conditional independence** (Section 3.2 and Appendix A.2): invariance of
   the conditional cost distribution $\mathbb{P}_{\tilde{\mathcal{D}}}(\mathbf{c} \mid \mathbf{x})
   = \mathbb{P}_{\mathcal{D}}(\mathbf{c} \mid \mathbf{x})$ when $(\mathbf{c}, \mathbf{a})$ are
   conditionally independent given $\mathbf{x}$ and truncation depends only on
   $\mathbf{a} \in \mathcal{U}(\mathbf{x})$, together with the covariate-shift importance
   reweighting identity
   $\mathbb{E}_{\tilde{\mathcal{D}}_{\mathbf{x},\mathbf{c}}}[\beta(\mathbf{x})\,\ell(\mathbf{x},
   \mathbf{c})] = \mathbb{E}_{\mathcal{D}_{\mathbf{x},\mathbf{c}}}[\ell(\mathbf{x}, \mathbf{c})]$.
3. **Kernel Mean Matching (KMM) and reweighted truncated empirical risk** (Section 3.2): the KMM
   kernel matrix $\mathbf{K}$, cross-similarity vector $\boldsymbol{\kappa}$, quadratic objective
   $\frac{1}{2}\boldsymbol{\beta}^\top \mathbf{K}\boldsymbol{\beta} -
   \boldsymbol{\kappa}^\top \boldsymbol{\beta}$, feasible polytope
   $\{\boldsymbol{\beta} \in [0, B]^{n_s} : |\sum_i \beta_i - n_s| \le n_s \epsilon\}$,
   nonemptiness, convexity, compactness, existence of optimal KMM weights
   $\hat{\boldsymbol{\beta}}$, and the reweighted truncated empirical objective of the SPO-RC+
   learning algorithm.

## Main declarations

- `Papers.arxiv_2505_22881.conformalScore`: $\ell_2$ non-conformity score
  $\|\mathbf{a} - \hat{g}(\mathbf{x})\|_2$.
- `Papers.arxiv_2505_22881.conformalRank`: conformal order-statistic rank
  $\lceil (n_c + 1)(1 - \alpha) \rceil$.
- `Papers.arxiv_2505_22881.qualifyingIndices`: indices $j$ whose value upper-bounds at least $k$
  entries of a sample tuple.
- `Papers.arxiv_2505_22881.empiricalOrderStat`: the $k$-th smallest order statistic of a finite
  real sample tuple.
- `Papers.arxiv_2505_22881.conformalQuantile`: the split conformal threshold $Q^{1-\alpha}$.
- `Papers.arxiv_2505_22881.conformalUncertaintySet`: the split conformal prediction ball
  $\mathcal{U}(\mathbf{x})$.
- `Papers.arxiv_2505_22881.split_conformal_marginal_coverage`: finite-sample marginal coverage
  $\mathbb{P}(\mathbf{a}_{\mathrm{test}} \in \mathcal{U}(\mathbf{x}_{\mathrm{test}})) \ge
  1 - \alpha$.
- `Papers.arxiv_2505_22881.truncated_cond_cost_marginal_eq`: invariance of the conditional cost
  distribution under truncation on $\mathbf{a} \in \mathcal{U}(\mathbf{x})$.
- `Papers.arxiv_2505_22881.covariate_shift_reweighting_integral_eq`: covariate-shift importance
  reweighting identity across contexts and costs.
- `Papers.arxiv_2505_22881.kmmKernelMatrix`, `Papers.arxiv_2505_22881.kmmKappaVector`,
  `Papers.arxiv_2505_22881.kmmObjective`, `Papers.arxiv_2505_22881.kmmFeasibleSet`: Kernel
  Mean Matching optimization problem and `exists_isMinOn_kmmObjective`.
- `Papers.arxiv_2505_22881.truncatedIndexFinset`,
  `Papers.arxiv_2505_22881.reweightedTruncatedEmpiricalObj`: truncated sample index set
  $\mathcal{I}$ and reweighted truncated empirical objective.

## Source correspondence

- Section 3.1 (`arXiv-conformal-prediction.tex`, lines 1–16), Proposition 3.1 $\leftrightarrow$
  `conformalScore`, `conformalRank`,
  `empiricalOrderStat`, `conformalQuantile`, `conformalUncertaintySet`,
  `split_conformal_marginal_coverage_rank`, `split_conformal_marginal_coverage`.
- Section 3.2 (`arXiv-importance-sampling.tex`, lines 6–24) and Appendix A.2 (`arXiv-supp.tex`,
  lines 36–57), Assumption 3.2 and Lemma 3.3
  $\leftrightarrow$ `truncated_cond_cost_marginal_eq`, `integral_truncated_cond_cost_eq`,
  `importanceWeight`, `truncatedContextMeasure`, `covariate_shift_reweighting_integral_eq`.
- Section 3.2 (`arXiv-importance-sampling.tex`, lines 26–46), Equation and
  Algorithm 1 $\leftrightarrow$ `kmmKernelMatrix`, `kmmKappaVector`,
  `kmmObjective`, `kmmFeasibleSet`, `ones_mem_kmmFeasibleSet`, `convex_kmmFeasibleSet`,
  `isCompact_kmmFeasibleSet`, `exists_isMinOn_kmmObjective`, `truncatedIndexFinset`,
  `reweightedTruncatedEmpiricalObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_22881

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Section 3.1: Split Conformal Prediction -/

/-- The $\ell_2$ non-conformity score
$s(\mathbf{x}, \mathbf{a}) = \|\mathbf{a} - \hat{g}(\mathbf{x})\|_2$ measuring the discrepancy
between the observed constraint parameter $\mathbf{a} \in \mathbb{R}^m$ and the point prediction
$\hat{g}(\mathbf{x}) \in \mathbb{R}^m$. -/
@[expose] noncomputable def conformalScore {p m : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖a - gHat x‖

/-- Definitional unfolding of `conformalScore`. -/
theorem conformalScore_def {p m : ℕ} (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) :
    conformalScore gHat x a = ‖a - gHat x‖ := rfl

/-- Evaluation of `conformalScore`. -/
@[simp, grind =]
theorem conformalScore_apply {p m : ℕ} (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) :
    conformalScore gHat x a = ‖a - gHat x‖ := rfl

/-- The non-conformity score is always nonnegative. -/
theorem conformalScore_nonneg {p m : ℕ} (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) :
    0 ≤ conformalScore gHat x a :=
  norm_nonneg (a - gHat x)

/-- The non-conformity score vanishes if and only if $\mathbf{a} = \hat{g}(\mathbf{x})$. -/
theorem conformalScore_eq_zero_iff {p m : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) :
    conformalScore gHat x a = 0 ↔ a = gHat x := by
  rw [conformalScore_def, norm_eq_zero, sub_eq_zero]

/-- The non-conformity score equals the Euclidean distance between $\mathbf{a}$ and
$\hat{g}(\mathbf{x})$. -/
theorem conformalScore_eq_dist {p m : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) :
    conformalScore gHat x a = dist a (gHat x) := by
  rw [conformalScore_def, dist_eq_norm]

/-- The target order-statistic rank $k = \lceil (n_c + 1)(1 - \alpha) \rceil$ in split conformal
prediction with $n_c$ calibration samples and miscoverage level $\alpha$. -/
@[expose] noncomputable def conformalRank (n_c : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil (((n_c + 1 : ℕ) : ℝ) * (1 - α))

/-- Definitional unfolding of `conformalRank`. -/
theorem conformalRank_def (n_c : ℕ) (α : ℝ) :
    conformalRank n_c α = Nat.ceil (((n_c + 1 : ℕ) : ℝ) * (1 - α)) := rfl

/-- The real value $(n_c + 1)(1 - \alpha)$ is bounded above by `conformalRank n_c α`. -/
theorem le_cast_conformalRank (n_c : ℕ) (α : ℝ) :
    ((n_c + 1 : ℕ) : ℝ) * (1 - α) ≤ (conformalRank n_c α : ℝ) :=
  Nat.le_ceil (((n_c + 1 : ℕ) : ℝ) * (1 - α))

/-- Dividing `conformalRank n_c α` by $n_c + 1$ yields at least $1 - \alpha$. -/
theorem one_sub_le_conformalRank_div (n_c : ℕ) (α : ℝ) :
    1 - α ≤ (conformalRank n_c α : ℝ) / ((n_c + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((n_c + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀' hpos]
  exact le_cast_conformalRank n_c α

/-- When $\alpha < 1$, the conformal rank is at least $1$. -/
theorem one_le_conformalRank (n_c : ℕ) {α : ℝ} (hα : α < 1) : 1 ≤ conformalRank n_c α := by
  rw [conformalRank_def, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  have h1 : (0 : ℝ) < ((n_c + 1 : ℕ) : ℝ) := by positivity
  exact mul_pos h1 (sub_pos.mpr hα)

/-- When $(n_c + 1)^{-1} \le \alpha$, the conformal rank is at most $n_c$. -/
theorem conformalRank_le (n_c : ℕ) {α : ℝ} (hα : (((n_c + 1 : ℕ) : ℝ))⁻¹ ≤ α) :
    conformalRank n_c α ≤ n_c := by
  rw [conformalRank_def, Nat.ceil_le]
  have hpos : (0 : ℝ) < ((n_c + 1 : ℕ) : ℝ) := by positivity
  have hmul : 1 ≤ ((n_c + 1 : ℕ) : ℝ) * α := by
    have := mul_le_mul_of_nonneg_left hα (le_of_lt hpos)
    rwa [mul_inv_cancel₀ (ne_of_gt hpos)] at this
  push_cast at hmul ⊢
  linarith

/-- The finset of sample indices $j \in \mathrm{Fin}\,n_c$ for which at least $k$ sample values
satisfy $s_i \le s_j$. -/
@[expose]
noncomputable def qualifyingIndices {n_c : ℕ} (s : Fin n_c → ℝ) (k : ℕ) : Finset (Fin n_c) :=
  Finset.univ.filter fun j : Fin n_c ↦
    k ≤ (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ s j).card

/-- Definitional unfolding of `qualifyingIndices`. -/
theorem qualifyingIndices_def {n_c : ℕ} (s : Fin n_c → ℝ) (k : ℕ) :
    qualifyingIndices s k = Finset.univ.filter fun j : Fin n_c ↦
      k ≤ (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ s j).card := rfl

/-- Characterization of membership in `qualifyingIndices`. -/
@[simp, grind =]
theorem mem_qualifyingIndices_iff {n_c : ℕ} (s : Fin n_c → ℝ) (k : ℕ) (j : Fin n_c) :
    j ∈ qualifyingIndices s k ↔
      k ≤ (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ s j).card := by
  simp [qualifyingIndices_def]

/-- When $1 \le k \le n_c$, the set of qualifying indices is nonempty because the maximum of $s$
on $\mathrm{Fin}\,n_c$ upper-bounds all $n_c \ge k$ entries. -/
theorem qualifyingIndices_nonempty {n_c : ℕ} (s : Fin n_c → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n_c) : (qualifyingIndices s k).Nonempty := by
  have hpos : 0 < n_c := lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkn)
  have huniv : (Finset.univ : Finset (Fin n_c)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ s huniv
  refine ⟨j, (mem_qualifyingIndices_iff s k j).mpr ?_⟩
  have hfilter : (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ s j) = Finset.univ := by
    ext i; simp [hj i (Finset.mem_univ i)]
  rw [hfilter, Finset.card_univ, Fintype.card_fin]
  exact hkn

/-- The $k$-th smallest empirical order statistic of a sample tuple
$s : \mathrm{Fin}\,n_c \to \mathbb{R}$, defined as the minimum of $s_j$ over
`qualifyingIndices s k` when nonempty and $0$ otherwise. -/
@[expose] noncomputable def empiricalOrderStat {n_c : ℕ} (s : Fin n_c → ℝ) (k : ℕ) : ℝ :=
  if h : (qualifyingIndices s k).Nonempty then
    ((qualifyingIndices s k).image s).min' (h.image s)
  else 0

/-- Definitional unfolding of `empiricalOrderStat`. -/
theorem empiricalOrderStat_def {n_c : ℕ} (s : Fin n_c → ℝ) (k : ℕ) :
    empiricalOrderStat s k =
      if h : (qualifyingIndices s k).Nonempty then
        ((qualifyingIndices s k).image s).min' (h.image s)
      else 0 := rfl

/-- When `qualifyingIndices s k` is nonempty, `empiricalOrderStat s k` is attained at some
qualifying index $j \in \mathrm{qualifyingIndices}\,s\,k$. -/
theorem exists_mem_qualifyingIndices_eq_empiricalOrderStat {n_c : ℕ} (s : Fin n_c → ℝ) {k : ℕ}
    (h : (qualifyingIndices s k).Nonempty) :
    ∃ j ∈ qualifyingIndices s k, s j = empiricalOrderStat s k := by
  have hmin : ((qualifyingIndices s k).image s).min' (h.image s) ∈
      (qualifyingIndices s k).image s := Finset.min'_mem _ (h.image s)
  rcases Finset.mem_image.mp hmin with ⟨j, hj, hsj⟩
  refine ⟨j, hj, ?_⟩
  rw [empiricalOrderStat_def]; split_ifs; exact hsj

/-- For every qualifying index $j \in \mathrm{qualifyingIndices}\,s\,k$, we have
$\mathrm{empiricalOrderStat}\,s\,k \le s_j$. -/
theorem empiricalOrderStat_le_of_mem_qualifyingIndices {n_c : ℕ} (s : Fin n_c → ℝ) {k : ℕ}
    {j : Fin n_c} (hj : j ∈ qualifyingIndices s k) : empiricalOrderStat s k ≤ s j := by
  have hne : (qualifyingIndices s k).Nonempty := ⟨j, hj⟩
  rw [empiricalOrderStat_def]; split_ifs
  exact Finset.min'_le _ (s j) (Finset.mem_image_of_mem s hj)

/-- When $1 \le k \le n_c$, at least $k$ entries of $s$ are at most `empiricalOrderStat s k`. -/
theorem card_le_empiricalOrderStat {n_c : ℕ} (s : Fin n_c → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n_c) :
    k ≤ (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ empiricalOrderStat s k).card := by
  obtain ⟨j, hj, hsj⟩ :=
    exists_mem_qualifyingIndices_eq_empiricalOrderStat s (qualifyingIndices_nonempty s hk1 hkn)
  rw [← hsj]
  exact (mem_qualifyingIndices_iff s k j).mp hj

/-- When $1 \le k \le n_c$, $\mathrm{empiricalOrderStat}\,s\,k \le t$ holds if and only if at
least $k$ entries of $s$ satisfy $s_i \le t$. -/
theorem empiricalOrderStat_le_iff {n_c : ℕ} (s : Fin n_c → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n_c) (t : ℝ) :
    empiricalOrderStat s k ≤ t ↔
      k ≤ (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ t).card := by
  constructor
  · intro hle
    refine le_trans (card_le_empiricalOrderStat s hk1 hkn) (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans hi hle
  · intro hcard
    have hne : (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ t).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hcard))
    obtain ⟨j, hjmem, hjmax⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ t) s hne
    have hjt : s j ≤ t := (Finset.mem_filter.mp hjmem).2
    have hjqual : j ∈ qualifyingIndices s k := by
      rw [mem_qualifyingIndices_iff]
      refine le_trans hcard (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hjmax i hi
    exact le_trans (empiricalOrderStat_le_of_mem_qualifyingIndices s hjqual) hjt

/-- When $1 \le k \le n_c$, a real threshold $t$ satisfies $t \le \mathrm{empiricalOrderStat}\,s\,k$
if and only if strictly fewer than $k$ entries of $s$ satisfy $s_i < t$. -/
theorem le_empiricalOrderStat_iff {n_c : ℕ} (s : Fin n_c → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n_c) (t : ℝ) :
    t ≤ empiricalOrderStat s k ↔
      (Finset.univ.filter fun i : Fin n_c ↦ s i < t).card < k := by
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ.filter fun i : Fin n_c ↦ s i < t).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hnot))
    obtain ⟨j, hjmem, hjmax⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i : Fin n_c ↦ s i < t) s hne
    have hjt : s j < t := (Finset.mem_filter.mp hjmem).2
    have hjqual : j ∈ qualifyingIndices s k := by
      rw [mem_qualifyingIndices_iff]
      refine le_trans hnot (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hjmax i hi
    have hord := empiricalOrderStat_le_of_mem_qualifyingIndices s hjqual
    linarith
  · intro hlt
    obtain ⟨j, hjqual, hsj⟩ :=
      exists_mem_qualifyingIndices_eq_empiricalOrderStat s (qualifyingIndices_nonempty s hk1 hkn)
    rw [← hsj]
    by_contra hnot
    push Not at hnot
    have hcard := (mem_qualifyingIndices_iff s k j).mp hjqual
    have hsub : (Finset.univ.filter fun i : Fin n_c ↦ s i ≤ s j).card ≤
        (Finset.univ.filter fun i : Fin n_c ↦ s i < t).card := by
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt hi hnot
    exact Nat.lt_irrefl k (lt_of_le_of_lt (le_trans hcard hsub) hlt)

/-- If all entries of $s$ are nonnegative, then `empiricalOrderStat s k` is nonnegative. -/
theorem empiricalOrderStat_nonneg {n_c : ℕ} {s : Fin n_c → ℝ} (hs : ∀ i, 0 ≤ s i) (k : ℕ) :
    0 ≤ empiricalOrderStat s k := by
  by_cases h : (qualifyingIndices s k).Nonempty
  · obtain ⟨j, _, hsj⟩ := exists_mem_qualifyingIndices_eq_empiricalOrderStat s h
    rw [← hsj]; exact hs j
  · rw [empiricalOrderStat_def]; split_ifs; rfl

/-- The split conformal quantile threshold $Q^{1-\alpha}$, defined as the
$\lceil (n_c + 1)(1 - \alpha) \rceil$-th smallest calibration non-conformity score. -/
@[expose] noncomputable def conformalQuantile {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (α : ℝ) : ℝ :=
  empiricalOrderStat (fun i : Fin n_c ↦ conformalScore gHat (cal i).1 (cal i).2)
    (conformalRank n_c α)

/-- Definitional unfolding of `conformalQuantile`. -/
theorem conformalQuantile_def {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    conformalQuantile gHat cal α =
      empiricalOrderStat (fun i : Fin n_c ↦ conformalScore gHat (cal i).1 (cal i).2)
        (conformalRank n_c α) := rfl

/-- The split conformal quantile threshold $Q^{1-\alpha}$ is always nonnegative. -/
theorem conformalQuantile_nonneg {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    0 ≤ conformalQuantile gHat cal α :=
  empiricalOrderStat_nonneg (fun i ↦ conformalScore_nonneg gHat (cal i).1 (cal i).2)
    (conformalRank n_c α)

/-- The split conformal uncertainty set
$\mathcal{U}(\mathbf{x}) = \{\tilde{\mathbf{a}} \in \mathbb{R}^m :
\|\tilde{\mathbf{a}} - \hat{g}(\mathbf{x})\|_2 \le Q^{1-\alpha}\}$. -/
@[expose] noncomputable def conformalUncertaintySet {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {a : EuclideanSpace ℝ (Fin m) | ‖a - gHat x‖ ≤ conformalQuantile gHat cal α}

/-- Definitional unfolding of `conformalUncertaintySet`. -/
theorem conformalUncertaintySet_def {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    conformalUncertaintySet gHat cal α x =
      {a : EuclideanSpace ℝ (Fin m) | ‖a - gHat x‖ ≤ conformalQuantile gHat cal α} := rfl

/-- Membership characterization for `conformalUncertaintySet`. -/
@[simp, grind =]
theorem mem_conformalUncertaintySet_iff {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) (a : EuclideanSpace ℝ (Fin m)) :
    a ∈ conformalUncertaintySet gHat cal α x ↔
      ‖a - gHat x‖ ≤ conformalQuantile gHat cal α := Iff.rfl

/-- The split conformal uncertainty set $\mathcal{U}(\mathbf{x})$ is the closed Euclidean ball
centered at $\hat{g}(\mathbf{x})$ with radius $Q^{1-\alpha}$. -/
theorem conformalUncertaintySet_eq_closedBall {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    conformalUncertaintySet gHat cal α x =
      Metric.closedBall (gHat x) (conformalQuantile gHat cal α) := by
  ext a; simp [conformalUncertaintySet_def, Metric.mem_closedBall, dist_eq_norm]

/-- The point prediction $\hat{g}(\mathbf{x})$ always lies in the split conformal uncertainty set
$\mathcal{U}(\mathbf{x})$. -/
theorem gHat_mem_conformalUncertaintySet {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    gHat x ∈ conformalUncertaintySet gHat cal α x := by
  rw [mem_conformalUncertaintySet_iff, sub_self, norm_zero]
  exact conformalQuantile_nonneg gHat cal α

/-- The split conformal uncertainty set $\mathcal{U}(\mathbf{x})$ is convex. -/
theorem convex_conformalUncertaintySet {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (conformalUncertaintySet gHat cal α x) := by
  rw [conformalUncertaintySet_eq_closedBall]
  exact convex_closedBall (gHat x) (conformalQuantile gHat cal α)

/-- The split conformal uncertainty set $\mathcal{U}(\mathbf{x})$ is compact. -/
theorem isCompact_conformalUncertaintySet {p m n_c : ℕ}
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))
    (cal : Fin n_c → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    IsCompact (conformalUncertaintySet gHat cal α x) := by
  rw [conformalUncertaintySet_eq_closedBall]
  exact isCompact_closedBall (gHat x) (conformalQuantile gHat cal α)

/-- The leave-one-out subtuple obtained by omitting entry $j$ from an $(n_c + 1)$-tuple $S$. -/
@[expose]
def leaveOut {n_c : ℕ} {α : Type*} (S : Fin (n_c + 1) → α) (j : Fin (n_c + 1)) : Fin n_c → α :=
  fun i : Fin n_c ↦ S (j.succAbove i)

/-- Definitional unfolding of `leaveOut`. -/
theorem leaveOut_def {n_c : ℕ} {α : Type*} (S : Fin (n_c + 1) → α) (j : Fin (n_c + 1)) :
    leaveOut S j = fun i : Fin n_c ↦ S (j.succAbove i) := rfl

/-- Evaluation of `leaveOut`. -/
@[simp, grind =]
theorem leaveOut_apply {n_c : ℕ} {α : Type*} (S : Fin (n_c + 1) → α) (j : Fin (n_c + 1))
    (i : Fin n_c) : leaveOut S j i = S (j.succAbove i) := rfl

/-- Leaving out the last coordinate `Fin.last n_c` restricts $S$ to the first $n_c$ coordinates
via `Fin.castSucc`. -/
@[simp]
theorem leaveOut_last {n_c : ℕ} {α : Type*} (S : Fin (n_c + 1) → α) :
    leaveOut S (Fin.last n_c) = fun i : Fin n_c ↦ S i.castSucc := by
  ext i; simp

/-- The number of indices $i \in \mathrm{Fin}\,n_c$ with $S(j.\mathrm{succAbove}\,i) < S_j$ equals
the number of indices $r \in \mathrm{Fin}\,(n_c + 1)$ with $S_r < S_j$. -/
private theorem card_filter_leaveOut_lt_eq {n_c : ℕ} (S : Fin (n_c + 1) → ℝ)
    (j : Fin (n_c + 1)) :
    (Finset.univ.filter fun i : Fin n_c ↦ S (j.succAbove i) < S j).card =
      (Finset.univ.filter fun r : Fin (n_c + 1) ↦ S r < S j).card := by
  rw [← Finset.card_map j.succAboveEmb]
  congr 1; ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveEmb_apply]
  refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hr ↦ ?_⟩
  have hne : r ≠ j := fun hEq ↦ lt_irrefl (S j) (hEq ▸ hr)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
  exact ⟨i, hr, rfl⟩

/-- When $1 \le k \le n_c$, the $j$-th entry $S_j$ is at most the $k$-th order statistic of the
remaining $n_c$ entries `leaveOut S j` if and only if strictly fewer than $k$ entries of the full
tuple $S$ are strictly less than $S_j$. -/
theorem leaveOut_score_le_empiricalOrderStat_iff {n_c : ℕ} (S : Fin (n_c + 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n_c) (j : Fin (n_c + 1)) :
    S j ≤ empiricalOrderStat (leaveOut S j) k ↔
      (Finset.univ.filter fun r : Fin (n_c + 1) ↦ S r < S j).card < k := by
  rw [le_empiricalOrderStat_iff (leaveOut S j) hk1 hkn (S j)]
  change (Finset.univ.filter fun i : Fin n_c ↦ S (j.succAbove i) < S j).card < k ↔ _
  rw [card_filter_leaveOut_lt_eq]

/-- For any tuple $S : \mathrm{Fin}\,(n_c + 1) \to \mathbb{R}$ and $k \le n_c + 1$, at least $k$
indices $j \in \mathrm{Fin}\,(n_c + 1)$ have strictly fewer than $k$ entries $S_r < S_j$. -/
theorem le_card_filter_lt_card_lt {n_c : ℕ} (S : Fin (n_c + 1) → ℝ) {k : ℕ} (hk : k ≤ n_c + 1) :
    k ≤ (Finset.univ.filter fun j : Fin (n_c + 1) ↦
      (Finset.univ.filter fun r : Fin (n_c + 1) ↦ S r < S j).card < k).card := by
  set B := Finset.univ.filter fun j : Fin (n_c + 1) ↦
    (Finset.univ.filter fun r : Fin (n_c + 1) ↦ S r < S j).card < k
  by_contra hlt
  push Not at hlt
  have hcompl_card : 0 < (Finset.univ \ B).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j₀, hj₀mem, hj₀min⟩ :=
    Finset.exists_min_image (Finset.univ \ B) S (Finset.card_pos.mp hcompl_card)
  have hj₀notB : j₀ ∉ B := (Finset.mem_sdiff.mp hj₀mem).2
  have hsub : (Finset.univ.filter fun r : Fin (n_c + 1) ↦ S r < S j₀) ⊆ B := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_contra hrnotB
    exact not_lt_of_ge (hj₀min r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrnotB⟩)) hr
  have hj₀inB : j₀ ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt
  exact hj₀notB hj₀inB

/-- Deterministic leave-one-out coverage bound: for any score tuple
$S : \mathrm{Fin}\,(n_c + 1) \to \mathbb{R}$ and $1 \le k \le n_c$, at least $k$ of the $n_c + 1$
coordinates satisfy $S_j \le \mathrm{empiricalOrderStat}\,(\mathrm{leaveOut}\,S\,j)\,k$. -/
theorem le_card_leaveOut_coverage {n_c : ℕ} (S : Fin (n_c + 1) → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n_c) :
    k ≤ (Finset.univ.filter fun j : Fin (n_c + 1) ↦
      S j ≤ empiricalOrderStat (leaveOut S j) k).card := by
  have hEq : (Finset.univ.filter fun j : Fin (n_c + 1) ↦
        S j ≤ empiricalOrderStat (leaveOut S j) k) =
      (Finset.univ.filter fun j : Fin (n_c + 1) ↦
        (Finset.univ.filter fun r : Fin (n_c + 1) ↦ S r < S j).card < k) := by
    ext j; simp [leaveOut_score_le_empiricalOrderStat_iff S hk1 hkn j]
  rw [hEq]
  exact le_card_filter_lt_card_lt S (le_trans hkn (Nat.le_succ n_c))

/-- The coordinate permutation on $\mathrm{Fin}\,(n_c + 1)$ mapping `Fin.last n_c` to $j$ and
`i.castSucc` to `j.succAbove i`. -/
private noncomputable def leaveOutEquiv {n_c : ℕ} (j : Fin (n_c + 1)) :
    Fin (n_c + 1) ≃ Fin (n_c + 1) := by
  refine Equiv.ofBijective (Fin.lastCases j j.succAbove) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro a b hab
  dsimp only at hab
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast i' =>
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact False.elim (Fin.succAbove_ne j i' hab.symm)
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_castSucc, Fin.lastCases_last] at hab
      exact False.elim (Fin.succAbove_ne j i hab)
    | cast i' =>
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hab
      exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab)

@[simp]
private theorem leaveOutEquiv_last {n_c : ℕ} (j : Fin (n_c + 1)) :
    leaveOutEquiv j (Fin.last n_c) = j := by
  change Fin.lastCases j j.succAbove (Fin.last n_c) = j
  exact Fin.lastCases_last

@[simp]
private theorem leaveOutEquiv_castSucc {n_c : ℕ} (j : Fin (n_c + 1)) (i : Fin n_c) :
    leaveOutEquiv j i.castSucc = j.succAbove i := by
  change Fin.lastCases j j.succAbove i.castSucc = j.succAbove i
  exact Fin.lastCases_castSucc i

/-- The $j$-th leave-one-out conformal coverage event is measurable whenever the point predictor
$\hat{g}$ is measurable and $1 \le \mathrm{conformalRank}\,n_c\,\alpha \le n_c$. -/
private theorem measurableSet_leaveOut_coverage {p m n_c : ℕ}
    {gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} (hg : Measurable gHat)
    {α : ℝ} (hk1 : 1 ≤ conformalRank n_c α) (hkn : conformalRank n_c α ≤ n_c)
    (j : Fin (n_c + 1)) :
    MeasurableSet
      {z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) |
        (z j).2 ∈ conformalUncertaintySet gHat (leaveOut z j) α (z j).1} := by
  have hscore : ∀ r : Fin (n_c + 1),
      Measurable fun z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
        conformalScore gHat (z r).1 (z r).2 := by
    intro r
    have hzr : Measurable fun z :
        Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦ z r :=
      measurable_pi_apply r
    exact ((hzr.snd).sub (hg.comp hzr.fst)).norm
  have hEq :
      {z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) |
        (z j).2 ∈ conformalUncertaintySet gHat (leaveOut z j) α (z j).1} =
      (fun z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
        (Finset.univ.filter fun r : Fin (n_c + 1) ↦
          conformalScore gHat (z r).1 (z r).2 <
            conformalScore gHat (z j).1 (z j).2).card) ⁻¹'
        Set.Iio (conformalRank n_c α) := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_conformalUncertaintySet_iff, conformalQuantile_def,
      Set.mem_preimage, Set.mem_Iio]
    exact leaveOut_score_le_empiricalOrderStat_iff
      (fun r : Fin (n_c + 1) ↦ conformalScore gHat (z r).1 (z r).2) hk1 hkn j
  rw [hEq]
  have hcard_meas :
      Measurable fun z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
        (Finset.univ.filter fun r : Fin (n_c + 1) ↦
          conformalScore gHat (z r).1 (z r).2 <
            conformalScore gHat (z j).1 (z j).2).card := by
    have hsum :
        (fun z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
          (Finset.univ.filter fun r : Fin (n_c + 1) ↦
            conformalScore gHat (z r).1 (z r).2 <
              conformalScore gHat (z j).1 (z j).2).card) =
        fun z ↦ ∑ r : Fin (n_c + 1),
          if conformalScore gHat (z r).1 (z r).2 <
              conformalScore gHat (z j).1 (z j).2 then (1 : ℕ) else 0 := by
      ext z; rw [Finset.card_filter]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    exact Measurable.ite (measurableSet_lt (hscore r) (hscore j))
      measurable_const measurable_const
  exact hcard_meas trivial

/-- Exact rank-fraction lower bound for split conformal prediction: under $(n_c + 1)$-fold i.i.d.
product sampling from $P$, the probability that the test sample $(\mathbf{x}_{\mathrm{test}},
\mathbf{a}_{\mathrm{test}}) = z(\mathrm{last})$ falls in the conformal uncertainty set calibrated
on the first $n_c$ samples is at least $\mathrm{conformalRank}(n_c, \alpha) / (n_c + 1)$. -/
theorem split_conformal_marginal_coverage_rank {p m n_c : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) (hg : Measurable gHat)
    (α : ℝ) (hk1 : 1 ≤ conformalRank n_c α) (hkn : conformalRank n_c α ≤ n_c) :
    (conformalRank n_c α : ℝ) / ((n_c + 1 : ℕ) : ℝ) ≤
      (Measure.pi fun _ : Fin (n_c + 1) ↦ P).real
        {z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) |
          (z (Fin.last n_c)).2 ∈
            conformalUncertaintySet gHat (fun i : Fin n_c ↦ z i.castSucc) α
              (z (Fin.last n_c)).1} := by
  let Ω := Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)
  let μ : Measure Ω := Measure.pi fun _ : Fin (n_c + 1) ↦ P
  let E : Fin (n_c + 1) → Set Ω := fun j ↦
    {z : Ω | (z j).2 ∈ conformalUncertaintySet gHat (leaveOut z j) α (z j).1}
  have hElast : E (Fin.last n_c) =
      {z : Ω | (z (Fin.last n_c)).2 ∈
        conformalUncertaintySet gHat (fun i : Fin n_c ↦ z i.castSucc) α
          (z (Fin.last n_c)).1} := by
    ext z; simp [E, leaveOut_last]
  rw [← hElast]
  have hEmeas : ∀ j : Fin (n_c + 1), MeasurableSet (E j) :=
    fun j ↦ measurableSet_leaveOut_coverage hg hk1 hkn j
  have hEeq : ∀ j : Fin (n_c + 1), μ.real (E j) = μ.real (E (Fin.last n_c)) := by
    intro j
    let e := leaveOutEquiv j
    let Φ : Ω ≃ᵐ Ω :=
      MeasurableEquiv.piCongrLeft
        (fun _ : Fin (n_c + 1) ↦ EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) e.symm
    have hmp : MeasurePreserving Φ μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin (n_c + 1) ↦ P) e.symm
    have hpre : Φ ⁻¹' E (Fin.last n_c) = E j := by
      ext z
      have hΦapply : ∀ r : Fin (n_c + 1), Φ z r = z (e r) := by
        intro r
        change (Equiv.piCongrLeft
          (fun _ : Fin (n_c + 1) ↦ EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))
          e.symm) z r = z (e r)
        simp [Equiv.piCongrLeft_apply]
      have hlast : Φ z (Fin.last n_c) = z j := by rw [hΦapply, leaveOutEquiv_last]
      have hleave : leaveOut (Φ z) (Fin.last n_c) = leaveOut z j := by
        funext i
        rw [leaveOut_apply, leaveOut_apply, Fin.succAbove_last, hΦapply, leaveOutEquiv_castSucc]
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hlast, hleave]
    rw [← hpre, Measure.real, Measure.real,
      hmp.measure_preimage (hEmeas (Fin.last n_c)).nullMeasurableSet]
  have hsum_prob :
      ∑ j : Fin (n_c + 1), μ.real (E j) =
        ((n_c + 1 : ℕ) : ℝ) * μ.real (E (Fin.last n_c)) := by
    simp only [hEeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_int :
      ∑ j : Fin (n_c + 1), μ.real (E j) =
        ∫ z, (∑ j : Fin (n_c + 1), (E j).indicator (fun _ : Ω ↦ (1 : ℝ)) z) ∂μ := by
    rw [integral_finsetSum Finset.univ (fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hEmeas j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ) (hEmeas j), smul_eq_mul, mul_one]
  have hpointwise : ∀ z : Ω,
      (conformalRank n_c α : ℝ) ≤
        ∑ j : Fin (n_c + 1), (E j).indicator (fun _ : Ω ↦ (1 : ℝ)) z := by
    intro z
    have hcard := le_card_leaveOut_coverage
      (fun r : Fin (n_c + 1) ↦ conformalScore gHat (z r).1 (z r).2) hk1 hkn
    have hind :
        ∑ j : Fin (n_c + 1), (E j).indicator (fun _ : Ω ↦ (1 : ℝ)) z =
          ((Finset.univ.filter fun j : Fin (n_c + 1) ↦
            conformalScore gHat (z j).1 (z j).2 ≤
              empiricalOrderStat
                (leaveOut (fun r : Fin (n_c + 1) ↦ conformalScore gHat (z r).1 (z r).2) j)
                (conformalRank n_c α)).card : ℝ) := by
      classical
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_apply]
      change (if z ∈ E j then (1 : ℝ) else 0) = ↑(if z ∈ E j then (1 : ℕ) else 0)
      split_ifs <;> simp
    rw [hind]
    exact Nat.cast_le.mpr hcard
  have hint_le :
      (conformalRank n_c α : ℝ) ≤
        ∫ z, (∑ j : Fin (n_c + 1), (E j).indicator (fun _ : Ω ↦ (1 : ℝ)) z) ∂μ := by
    have hconst : ∫ _ : Ω, (conformalRank n_c α : ℝ) ∂μ = (conformalRank n_c α : ℝ) := by simp
    rw [← hconst]
    refine integral_mono (integrable_const _) ?_ hpointwise
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hEmeas j)
  have hpos : (0 : ℝ) < ((n_c + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀' hpos, ← hsum_prob, hsum_int]
  exact hint_le

/-- Split conformal marginal coverage guarantee: under $(n_c + 1)$-fold i.i.d. product sampling
from $P$, the probability that the test sample $(\mathbf{x}_{\mathrm{test}},
\mathbf{a}_{\mathrm{test}})$ lies in the split conformal uncertainty set
$\mathcal{U}(\mathbf{x}_{\mathrm{test}})$ calibrated on the first $n_c$ samples is at least
$1 - \alpha$. -/
theorem split_conformal_marginal_coverage {p m n_c : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (gHat : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) (hg : Measurable gHat)
    (α : ℝ) (hk1 : 1 ≤ conformalRank n_c α) (hkn : conformalRank n_c α ≤ n_c) :
    1 - α ≤
      (Measure.pi fun _ : Fin (n_c + 1) ↦ P).real
        {z : Fin (n_c + 1) → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) |
          (z (Fin.last n_c)).2 ∈
            conformalUncertaintySet gHat (fun i : Fin n_c ↦ z i.castSucc) α
              (z (Fin.last n_c)).1} :=
  le_trans (one_sub_le_conformalRank_div n_c α)
    (split_conformal_marginal_coverage_rank P gHat hg α hk1 hkn)

/-! ### Section 3.2 and Appendix A.2: Data Truncation, Conditional Independence, and Reweighting -/

/-- Under conditional independence of $(\mathbf{c}, \mathbf{a})$ given $\mathbf{x}$ (modeled at
context $\mathbf{x}$ by the product measure
$(\kappa_c\,\mathbf{x}).\mathrm{prod}(\kappa_a\,\mathbf{x})$), conditioning
$(\mathbf{c}, \mathbf{a})$ on the truncation event
$\{(\mathbf{c}, \mathbf{a}) : \mathbf{a} \in \mathcal{U}(\mathbf{x})\} = \mathrm{univ} \times
\mathcal{U}(\mathbf{x})$ leaves the $\mathbf{c}$-marginal unchanged:
$\mathbb{P}_{\tilde{\mathcal{D}}}(\mathbf{c} \mid \mathbf{x}) =
\mathbb{P}_{\mathcal{D}}(\mathbf{c} \mid \mathbf{x})$. -/
theorem truncated_cond_cost_marginal_eq {p d m : ℕ}
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) [IsProbabilityMeasure (κc x)] [IsProbabilityMeasure (κa x)]
    (hU_meas : MeasurableSet (U x)) (hU_pos : κa x (U x) ≠ 0) :
    Measure.map Prod.fst
      (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x)) = κc x := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    ProbabilityTheory.cond_apply (MeasurableSet.univ.prod hU_meas),
    Measure.prod_prod, measure_univ, one_mul, ← Set.prod_univ,
    Set.prod_inter_prod, Set.univ_inter, Set.inter_univ,
    Measure.prod_prod, mul_comm (κc x A) (κa x (U x)), ← mul_assoc,
    ENNReal.inv_mul_cancel hU_pos (measure_ne_top (κa x) (U x)), one_mul]

/-- Integrating any cost loss $\ell(\mathbf{x}, \mathbf{c})$ against the $\mathbf{c}$-marginal of
the truncated conditional distribution at context $\mathbf{x}$ yields the same expectation as
integrating against the original conditional cost distribution $\kappa_c(\mathbf{x})$. -/
theorem integral_truncated_cond_cost_eq {p d m : ℕ}
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (loss : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) [IsProbabilityMeasure (κc x)] [IsProbabilityMeasure (κa x)]
    (hU_meas : MeasurableSet (U x)) (hU_pos : κa x (U x) ≠ 0) :
    (∫ c, loss x c ∂Measure.map Prod.fst
      (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x))) =
      ∫ c, loss x c ∂(κc x) := by
  rw [truncated_cond_cost_marginal_eq κc κa U x hU_meas hU_pos]

/-- The context-dependent acceptance probability
$p_{\mathcal{U}}(\mathbf{x}) = \mathbb{P}(\mathbf{a} \in \mathcal{U}(\mathbf{x}) \mid \mathbf{x})$
under the conditional parameter distribution $\kappa_a(\mathbf{x})$. -/
@[expose] noncomputable def truncationAcceptanceProb {p m : ℕ}
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (κa x).real (U x)

/-- Definitional unfolding of `truncationAcceptanceProb`. -/
theorem truncationAcceptanceProb_def {p m : ℕ}
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) :
    truncationAcceptanceProb κa U x = (κa x).real (U x) := rfl

/-- Evaluation of `truncationAcceptanceProb`. -/
@[simp, grind =]
theorem truncationAcceptanceProb_apply {p m : ℕ}
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) :
    truncationAcceptanceProb κa U x = (κa x).real (U x) := rfl

/-- The truncated context marginal $\tilde{\mathcal{D}}_{\mathbf{x}}$, obtained by reweighting the
context measure $\mu_x$ by the normalized acceptance density
$p_{\mathcal{U}}(\mathbf{x}) / \int p_{\mathcal{U}}\,\mathrm{d}\mu_x$. -/
@[expose] noncomputable def truncatedContextMeasure {p m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  μx.withDensity fun x ↦
    ENNReal.ofReal (truncationAcceptanceProb κa U x / ∫ x', truncationAcceptanceProb κa U x' ∂μx)

/-- Definitional unfolding of `truncatedContextMeasure`. -/
theorem truncatedContextMeasure_def {p m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) :
    truncatedContextMeasure μx κa U =
      μx.withDensity fun x ↦
        ENNReal.ofReal
          (truncationAcceptanceProb κa U x / ∫ x', truncationAcceptanceProb κa U x' ∂μx) := rfl

/-- The covariate-shift importance weight
$\beta(\mathbf{x}) =
\frac{\mathbb{P}_{\mathcal{D}}(\mathbf{x})}{\mathbb{P}_{\tilde{\mathcal{D}}}(\mathbf{x})}$,
equal to $\left(\int p_{\mathcal{U}}(\mathbf{x}')\,\mathrm{d}\mu_x(\mathbf{x}')\right) /
p_{\mathcal{U}}(\mathbf{x})$. -/
@[expose] noncomputable def importanceWeight {p m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∫ x', truncationAcceptanceProb κa U x' ∂μx) / truncationAcceptanceProb κa U x

/-- Definitional unfolding of `importanceWeight`. -/
theorem importanceWeight_def {p m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) :
    importanceWeight μx κa U x =
      (∫ x', truncationAcceptanceProb κa U x' ∂μx) / truncationAcceptanceProb κa U x := rfl

/-- Evaluation of `importanceWeight`. -/
@[simp, grind =]
theorem importanceWeight_apply {p m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p)) :
    importanceWeight μx κa U x =
      (∫ x', truncationAcceptanceProb κa U x' ∂μx) / truncationAcceptanceProb κa U x := rfl

/-- Pointwise cancellation between the truncated context density and the importance weight
$\beta(\mathbf{x})$ whenever $p_{\mathcal{U}}(\mathbf{x}) > 0$ and the total acceptance mass
$Z = \int p_{\mathcal{U}}\,\mathrm{d}\mu_x$ is positive. -/
theorem density_mul_importanceWeight_eq_one {p m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin p))
    (hx : 0 < truncationAcceptanceProb κa U x)
    (hZ : 0 < ∫ x', truncationAcceptanceProb κa U x' ∂μx) :
    (truncationAcceptanceProb κa U x / ∫ x', truncationAcceptanceProb κa U x' ∂μx) *
      importanceWeight μx κa U x = 1 := by
  rw [importanceWeight_def]
  have h1 : truncationAcceptanceProb κa U x ≠ 0 := ne_of_gt hx
  have h2 : (∫ x', truncationAcceptanceProb κa U x' ∂μx) ≠ 0 := ne_of_gt hZ
  field_simp

/-- Covariate-shift importance reweighting identity: under conditional independence of
$(\mathbf{c}, \mathbf{a})$ given $\mathbf{x}$ and positive acceptance probability
$\mathbb{P}(\mathbf{a} \in \mathcal{U}(\mathbf{x}) \mid \mathbf{x}) > 0$, weighting the truncated
risk by $\beta(\mathbf{x})$ under the truncated context distribution recovers the true population
risk under $(\mu_x, \kappa_c)$. -/
theorem covariate_shift_reweighting_integral_eq {p d m : ℕ}
    (μx : Measure (EuclideanSpace ℝ (Fin p)))
    (κc : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin d)))
    (κa : EuclideanSpace ℝ (Fin p) → Measure (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (loss : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
    [∀ x, IsProbabilityMeasure (κc x)] [∀ x, IsProbabilityMeasure (κa x)]
    (hU_meas : ∀ x, MeasurableSet (U x))
    (h_acc_meas : Measurable (truncationAcceptanceProb κa U))
    (h_acc_pos : ∀ x, 0 < truncationAcceptanceProb κa U x)
    (hZ_pos : 0 < ∫ x', truncationAcceptanceProb κa U x' ∂μx) :
    (∫ x, importanceWeight μx κa U x *
        (∫ c, loss x c ∂Measure.map Prod.fst
          (ProbabilityTheory.cond ((κc x).prod (κa x)) (Set.univ ×ˢ U x)))
      ∂truncatedContextMeasure μx κa U) =
      ∫ x, (∫ c, loss x c ∂(κc x)) ∂μx := by
  have hd_meas :
      Measurable fun x ↦
        ENNReal.ofReal
          (truncationAcceptanceProb κa U x / ∫ x', truncationAcceptanceProb κa U x' ∂μx) :=
    ENNReal.measurable_ofReal.comp (h_acc_meas.div_const _)
  have hd_lt_top : ∀ᵐ x ∂μx,
      ENNReal.ofReal
        (truncationAcceptanceProb κa U x / ∫ x', truncationAcceptanceProb κa U x' ∂μx) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [truncatedContextMeasure_def, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt_top]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hx_pos : 0 < truncationAcceptanceProb κa U x := h_acc_pos x
  have hU_ne : κa x (U x) ≠ 0 := by
    intro hzero
    have : truncationAcceptanceProb κa U x = 0 := by simp [Measure.real, hzero]
    linarith
  have hd_nonneg :
      0 ≤ truncationAcceptanceProb κa U x / ∫ x', truncationAcceptanceProb κa U x' ∂μx :=
    div_nonneg (le_of_lt hx_pos) (le_of_lt hZ_pos)
  rw [ENNReal.toReal_ofReal hd_nonneg,
    integral_truncated_cond_cost_eq κc κa U loss x (hU_meas x) hU_ne,
    smul_eq_mul, ← mul_assoc,
    density_mul_importanceWeight_eq_one μx κa U x hx_pos hZ_pos, one_mul]

/-! ### Section 3.2: Kernel Mean Matching (KMM) and Algorithm 1 -/

/-- The Kernel Mean Matching (KMM) source kernel matrix $\mathbf{K} \in \mathbb{R}^{n_s \times n_s}$
with entries $\mathbf{K}_{ij} = k(\tilde{\mathbf{x}}_i, \tilde{\mathbf{x}}_j)$. -/
@[expose] def kmmKernelMatrix {p n_s : ℕ}
    (k : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ)
    (xSource : Fin n_s → EuclideanSpace ℝ (Fin p)) : Matrix (Fin n_s) (Fin n_s) ℝ :=
  Matrix.of fun i j ↦ k (xSource i) (xSource j)

/-- Definitional unfolding of `kmmKernelMatrix`. -/
theorem kmmKernelMatrix_def {p n_s : ℕ}
    (k : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ)
    (xSource : Fin n_s → EuclideanSpace ℝ (Fin p)) :
    kmmKernelMatrix k xSource = Matrix.of fun i j ↦ k (xSource i) (xSource j) := rfl

/-- Entrywise evaluation of `kmmKernelMatrix`. -/
@[simp, grind =]
theorem kmmKernelMatrix_apply {p n_s : ℕ}
    (k : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ)
    (xSource : Fin n_s → EuclideanSpace ℝ (Fin p)) (i j : Fin n_s) :
    kmmKernelMatrix k xSource i j = k (xSource i) (xSource j) := rfl

/-- The Kernel Mean Matching (KMM) cross-similarity vector
$\boldsymbol{\kappa} \in \mathbb{R}^{n_s}$ with entries
$\kappa_i = \frac{n_s}{n_t} \sum_{j=1}^{n_t} k(\tilde{\mathbf{x}}_i, \mathbf{x}_j)$. -/
@[expose] noncomputable def kmmKappaVector {p n_s n_t : ℕ}
    (k : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ)
    (xSource : Fin n_s → EuclideanSpace ℝ (Fin p))
    (xTarget : Fin n_t → EuclideanSpace ℝ (Fin p)) : Fin n_s → ℝ :=
  fun i ↦ ((n_s : ℝ) / (n_t : ℝ)) * ∑ j : Fin n_t, k (xSource i) (xTarget j)

/-- Definitional unfolding of `kmmKappaVector`. -/
theorem kmmKappaVector_def {p n_s n_t : ℕ}
    (k : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ)
    (xSource : Fin n_s → EuclideanSpace ℝ (Fin p))
    (xTarget : Fin n_t → EuclideanSpace ℝ (Fin p)) :
    kmmKappaVector k xSource xTarget =
      fun i ↦ ((n_s : ℝ) / (n_t : ℝ)) * ∑ j : Fin n_t, k (xSource i) (xTarget j) := rfl

/-- Componentwise evaluation of `kmmKappaVector`. -/
@[simp, grind =]
theorem kmmKappaVector_apply {p n_s n_t : ℕ}
    (k : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ)
    (xSource : Fin n_s → EuclideanSpace ℝ (Fin p))
    (xTarget : Fin n_t → EuclideanSpace ℝ (Fin p)) (i : Fin n_s) :
    kmmKappaVector k xSource xTarget i =
      ((n_s : ℝ) / (n_t : ℝ)) * ∑ j : Fin n_t, k (xSource i) (xTarget j) := rfl

/-- The Kernel Mean Matching (KMM) quadratic objective
$\frac{1}{2}\boldsymbol{\beta}^\top \mathbf{K}\boldsymbol{\beta} -
\boldsymbol{\kappa}^\top \boldsymbol{\beta}$. -/
@[expose] noncomputable def kmmObjective {n_s : ℕ}
    (K : Matrix (Fin n_s) (Fin n_s) ℝ) (κ : Fin n_s → ℝ) (β : Fin n_s → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin n_s, ∑ j : Fin n_s, β i * K i j * β j) -
    ∑ i : Fin n_s, κ i * β i

/-- Definitional unfolding of `kmmObjective`. -/
theorem kmmObjective_def {n_s : ℕ}
    (K : Matrix (Fin n_s) (Fin n_s) ℝ) (κ : Fin n_s → ℝ) (β : Fin n_s → ℝ) :
    kmmObjective K κ β =
      (1 / 2 : ℝ) * (∑ i : Fin n_s, ∑ j : Fin n_s, β i * K i j * β j) -
        ∑ i : Fin n_s, κ i * β i := rfl

/-- Evaluation of `kmmObjective`. -/
@[simp, grind =]
theorem kmmObjective_apply {n_s : ℕ}
    (K : Matrix (Fin n_s) (Fin n_s) ℝ) (κ : Fin n_s → ℝ) (β : Fin n_s → ℝ) :
    kmmObjective K κ β =
      (1 / 2 : ℝ) * (∑ i : Fin n_s, ∑ j : Fin n_s, β i * K i j * β j) -
        ∑ i : Fin n_s, κ i * β i := rfl

/-- The KMM quadratic objective is continuous on $\mathbb{R}^{n_s}$. -/
theorem continuous_kmmObjective {n_s : ℕ}
    (K : Matrix (Fin n_s) (Fin n_s) ℝ) (κ : Fin n_s → ℝ) :
    Continuous (kmmObjective K κ) := by
  unfold kmmObjective; fun_prop

/-- The Kernel Mean Matching (KMM) feasible region
$\{\boldsymbol{\beta} \in \mathbb{R}^{n_s} :
|\sum_{i=1}^{n_s} \beta_i - n_s| \le n_s \epsilon \text{ and }
0 \le \beta_i \le B \;\forall i\}$. -/
@[expose] def kmmFeasibleSet (n_s : ℕ) (B ε : ℝ) : Set (Fin n_s → ℝ) :=
  {β : Fin n_s → ℝ |
    |∑ i : Fin n_s, β i - (n_s : ℝ)| ≤ (n_s : ℝ) * ε ∧ ∀ i : Fin n_s, β i ∈ Set.Icc 0 B}

/-- Definitional unfolding of `kmmFeasibleSet`. -/
theorem kmmFeasibleSet_def (n_s : ℕ) (B ε : ℝ) :
    kmmFeasibleSet n_s B ε =
      {β : Fin n_s → ℝ |
        |∑ i : Fin n_s, β i - (n_s : ℝ)| ≤ (n_s : ℝ) * ε ∧
          ∀ i : Fin n_s, β i ∈ Set.Icc 0 B} := rfl

/-- Membership characterization for `kmmFeasibleSet`. -/
@[simp, grind =]
theorem mem_kmmFeasibleSet_iff (n_s : ℕ) (B ε : ℝ) (β : Fin n_s → ℝ) :
    β ∈ kmmFeasibleSet n_s B ε ↔
      |∑ i : Fin n_s, β i - (n_s : ℝ)| ≤ (n_s : ℝ) * ε ∧
        ∀ i : Fin n_s, β i ∈ Set.Icc 0 B := Iff.rfl

/-- The uniform weight vector $\boldsymbol{\beta} = \mathbf{1}$ belongs to `kmmFeasibleSet n_s B ε`
whenever $1 \le B$ and $0 \le \epsilon$. -/
theorem ones_mem_kmmFeasibleSet (n_s : ℕ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    (fun _ : Fin n_s ↦ (1 : ℝ)) ∈ kmmFeasibleSet n_s B ε := by
  rw [mem_kmmFeasibleSet_iff]
  refine ⟨?_, fun _ ↦ ⟨zero_le_one, hB⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sub_self, abs_zero]
  positivity

/-- The KMM feasible set is nonempty whenever $1 \le B$ and $0 \le \epsilon$. -/
theorem kmmFeasibleSet_nonempty (n_s : ℕ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    (kmmFeasibleSet n_s B ε).Nonempty :=
  ⟨fun _ ↦ 1, ones_mem_kmmFeasibleSet n_s hB hε⟩

/-- The KMM feasible set is convex. -/
theorem convex_kmmFeasibleSet (n_s : ℕ) (B ε : ℝ) : Convex ℝ (kmmFeasibleSet n_s B ε) := by
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab
  rw [mem_kmmFeasibleSet_iff] at hβ₁ hβ₂ ⊢
  refine ⟨?_, fun i ↦ convex_Icc (0 : ℝ) B (hβ₁.2 i) (hβ₂.2 i) ha hb hab⟩
  have hsum :
      (∑ i : Fin n_s, (a • β₁ + b • β₂) i) - (n_s : ℝ) =
        a * ((∑ i : Fin n_s, β₁ i) - (n_s : ℝ)) +
          b * ((∑ i : Fin n_s, β₂ i) - (n_s : ℝ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      a * (∑ i : Fin n_s, β₁ i) + b * (∑ i : Fin n_s, β₂ i) - (n_s : ℝ)
        = a * (∑ i : Fin n_s, β₁ i) + b * (∑ i : Fin n_s, β₂ i) - (a + b) * (n_s : ℝ) := by
          rw [hab, one_mul]
      _ = a * ((∑ i : Fin n_s, β₁ i) - (n_s : ℝ)) +
            b * ((∑ i : Fin n_s, β₂ i) - (n_s : ℝ)) := by ring
  rw [hsum]
  calc
    |a * ((∑ i : Fin n_s, β₁ i) - (n_s : ℝ)) + b * ((∑ i : Fin n_s, β₂ i) - (n_s : ℝ))|
      ≤ |a * ((∑ i : Fin n_s, β₁ i) - (n_s : ℝ))| +
          |b * ((∑ i : Fin n_s, β₂ i) - (n_s : ℝ))| := abs_add_le _ _
    _ = a * |(∑ i : Fin n_s, β₁ i) - (n_s : ℝ)| +
          b * |(∑ i : Fin n_s, β₂ i) - (n_s : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ((n_s : ℝ) * ε) + b * ((n_s : ℝ) * ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hβ₁.1 ha) (mul_le_mul_of_nonneg_left hβ₂.1 hb)
    _ = (a + b) * ((n_s : ℝ) * ε) := by ring
    _ = (n_s : ℝ) * ε := by rw [hab, one_mul]

/-- The KMM feasible set is compact. -/
theorem isCompact_kmmFeasibleSet (n_s : ℕ) (B ε : ℝ) : IsCompact (kmmFeasibleSet n_s B ε) := by
  have hEq :
      kmmFeasibleSet n_s B ε =
        (Set.univ.pi fun _ : Fin n_s ↦ Set.Icc (0 : ℝ) B) ∩
          {β : Fin n_s → ℝ | |∑ i : Fin n_s, β i - (n_s : ℝ)| ≤ (n_s : ℝ) * ε} := by
    ext β
    simp only [kmmFeasibleSet_def, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq, and_comm]
  rw [hEq]
  have hBox : IsCompact (Set.univ.pi fun _ : Fin n_s ↦ Set.Icc (0 : ℝ) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hClosed :
      IsClosed {β : Fin n_s → ℝ | |∑ i : Fin n_s, β i - (n_s : ℝ)| ≤ (n_s : ℝ) * ε} := by
    have hcont : Continuous fun β : Fin n_s → ℝ ↦ |∑ i : Fin n_s, β i - (n_s : ℝ)| := by fun_prop
    exact isClosed_le hcont continuous_const
  exact hBox.inter_right hClosed

/-- Existence of an optimal importance weight vector $\hat{\boldsymbol{\beta}}$ minimizing the KMM
quadratic objective over `kmmFeasibleSet n_s B ε` whenever $1 \le B$ and $0 \le \epsilon$. -/
theorem exists_isMinOn_kmmObjective {n_s : ℕ}
    (K : Matrix (Fin n_s) (Fin n_s) ℝ) (κ : Fin n_s → ℝ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    ∃ βHat ∈ kmmFeasibleSet n_s B ε,
      IsMinOn (kmmObjective K κ) (kmmFeasibleSet n_s B ε) βHat :=
  (isCompact_kmmFeasibleSet n_s B ε).exists_isMinOn
    (kmmFeasibleSet_nonempty n_s hB hε) (continuous_kmmObjective K κ).continuousOn

/-- The truncated sample index set
$\mathcal{I} = \{i \in \mathrm{Fin}\,n_1 : \mathbf{a}_i^1 \in \mathcal{U}(\mathbf{x}_i^1)\}$
constructed in the data-truncation step of the SPO-RC+ learning algorithm. -/
@[expose] noncomputable def truncatedIndexFinset {p m n₁ : ℕ}
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (aSample : Fin n₁ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    Finset (Fin n₁) := by
  classical
  exact Finset.univ.filter fun i : Fin n₁ ↦ (aSample i).2 ∈ U (aSample i).1

/-- Definitional unfolding of `truncatedIndexFinset`. -/
theorem truncatedIndexFinset_def {p m n₁ : ℕ}
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (aSample : Fin n₁ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) :
    truncatedIndexFinset U aSample =
      by classical exact Finset.univ.filter fun i : Fin n₁ ↦ (aSample i).2 ∈ U (aSample i).1 := rfl

/-- Membership characterization for `truncatedIndexFinset`. -/
@[simp, grind =]
theorem mem_truncatedIndexFinset_iff {p m n₁ : ℕ}
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (aSample : Fin n₁ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (i : Fin n₁) :
    i ∈ truncatedIndexFinset U aSample ↔ (aSample i).2 ∈ U (aSample i).1 := by
  classical
  simp [truncatedIndexFinset_def]

/-- The importance-reweighted truncated empirical objective
$\frac{1}{|\mathcal{I}|} \sum_{i \in \mathcal{I}} \hat{\beta}_i L_i$ minimized in the SPO-RC+
learning algorithm. -/
@[expose] noncomputable def reweightedTruncatedEmpiricalObj {n₁ : ℕ}
    (I : Finset (Fin n₁)) (βHat : Fin n₁ → ℝ) (L : Fin n₁ → ℝ) : ℝ :=
  (I.card : ℝ)⁻¹ * ∑ i ∈ I, βHat i * L i

/-- Definitional unfolding of `reweightedTruncatedEmpiricalObj`. -/
theorem reweightedTruncatedEmpiricalObj_def {n₁ : ℕ}
    (I : Finset (Fin n₁)) (βHat : Fin n₁ → ℝ) (L : Fin n₁ → ℝ) :
    reweightedTruncatedEmpiricalObj I βHat L = (I.card : ℝ)⁻¹ * ∑ i ∈ I, βHat i * L i := rfl

/-- Evaluation of `reweightedTruncatedEmpiricalObj`. -/
@[simp, grind =]
theorem reweightedTruncatedEmpiricalObj_apply {n₁ : ℕ}
    (I : Finset (Fin n₁)) (βHat : Fin n₁ → ℝ) (L : Fin n₁ → ℝ) :
    reweightedTruncatedEmpiricalObj I βHat L = (I.card : ℝ)⁻¹ * ∑ i ∈ I, βHat i * L i := rfl

/-- The reweighted truncated empirical objective is nonnegative when the weights $\hat{\beta}_i$
and sample losses $L_i$ are nonnegative on $\mathcal{I}$. -/
theorem reweightedTruncatedEmpiricalObj_nonneg {n₁ : ℕ}
    (I : Finset (Fin n₁)) {βHat L : Fin n₁ → ℝ}
    (hβ : ∀ i ∈ I, 0 ≤ βHat i) (hL : ∀ i ∈ I, 0 ≤ L i) :
    0 ≤ reweightedTruncatedEmpiricalObj I βHat L := by
  rw [reweightedTruncatedEmpiricalObj_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg I.card)) ?_
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hβ i hi) (hL i hi)

/-- With unit importance weights $\hat{\beta}_i = 1$, the reweighted truncated empirical objective
reduces to the unweighted empirical average over $\mathcal{I}$. -/
theorem reweightedTruncatedEmpiricalObj_ones {n₁ : ℕ}
    (I : Finset (Fin n₁)) (L : Fin n₁ → ℝ) :
    reweightedTruncatedEmpiricalObj I (fun _ ↦ 1) L = (I.card : ℝ)⁻¹ * ∑ i ∈ I, L i := by
  simp

end Papers.arxiv_2505_22881
