module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Meyer, "Sign and signed rank tests
   for paired functions", arXiv:2509.24170 (v2), https://arxiv.org/abs/2509.24170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import PaperLib.Statistics.Nonparametric.SignedRank
public import PaperLib.Statistics.Sufficiency.Factorization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Functional Sign Tests for Paired Functions

This module formalizes Sections 2 and 3 of Mark J. Meyer, *Sign and signed rank tests for paired
functions* (`arXiv:2509.24170v2`, `signed_drt.tex`, lines 76–177):

1. **Paired functions and discrete grids (Section 2)**: pointwise difference curves
   $D_i(s) = X_{i1}(s) - X_{i0}(s)$ (`pairedDiff`), discrete grid evaluation (`evalOnGrid`,
   `pairedGridDiff`), and condition-swap antisymmetry (`pairedGridDiff_swap`).
2. **Sign process and generalized Rademacher model (Section 3, Proposition 3.1)**: difference signs
   $G_i(s) = \mathrm{sign}[D_i(s)]$ (`diffSign`), the generalized Rademacher law
   `genRademacherMeasure` on $\{-1, 1\}$ (specializing at $p = 1/2$ to
   `TauCeti.Probability.rademacherMeasure`), the grid sign sum $t_r[g_i(\mathcal{S})]$
   (`rademacherSignStat`), sufficiency and Blackwell sufficiency (`prop_suffRad`,
   `prop_suffRad_unitInterval`, `prop_suffRad_blackwell`), and the affine bijection with
   $\{0, 1\}$-Bernoulli variables (`rademacher_bernoulli_affine_bijection`).
3. **Categorical sign model and weighted statistics (Section 3, Proposition 3.2, Remark 3.1)**:
   three-category sign encoding (`signValue`, `iversonSignVec`), category-count vector
   (`signCountVec`), weighted sign sum $t_c[g_i(\mathcal{S})]$ (`weightedSignStat`), sufficiency
   of `signCountVec` (`prop_suffCat_vector`), injectivity characterization on the interior simplex
   (`prop_suffCat_iff`, `prop_suffCat_base_weights`), the conditional-probability separation and
   non-sufficiency counterexample at $\mathbf{w} = (-1, 0, 1)'$, $S = 2$
   (`prop_suffCat_cond_prob_witness`, `prop_suffCat_counterexample`), and $t_c = t_r$ at
   $\mathbf{w} = (-1, 0, 1)'$ (`remark_sign`).
4. **Functional sign tests $U_r^+$ and $U_n^+$ (Section 3)**: $\mathrm{Bin}(n, 1/2)$ null law of
   $U_r^+$ (`fstSuffStat`) for odd $S$ (`fstSuffStat_hasLaw_binomial_of_odd`), exact general-grid
   law $\mathrm{Bin}(n, p_S)$ (`evenGridPosProb`, `fstSuffStat_hasLaw_binomial_general`) and
   even-grid counterexample (`fstSuffStat_not_binomial_half_even_counterexample`), integral and
   trapezoidal scores $t_n[d_i]$ (`integralDiffStat`, `trapezoidalDiffStat`,
   `trapezoidalDiffStat_uniformGrid_eq`), and $\mathrm{Bin}(n, 1/2)$ null law of $U_n^+$
   (`fstIntStat`, `fstIntStat_hasLaw_binomial`, `fstIntStat_trapezoidal_hasLaw_binomial`).

## Main declarations

- **Paired functions (Section 2)**: `pairedDiff`, `pairedDiff_swap`, `evalOnGrid`, `pairedGridDiff`,
  `pairedGridDiff_eq_evalOnGrid`, `pairedGridDiff_swap`.
- **Sign process & Rademacher sufficiency (Section 3, Proposition 3.1)**: `diffSign`,
  `diffSign_pairedGridDiff`, `genRademacherMeasure`, `isProbabilityMeasure_genRademacherMeasure`,
  `genRademacherMeasure_singleton`, `genRademacherMeasure_singleton_one`,
  `genRademacherMeasure_singleton_neg_one`, `genRademacherMeasure_singleton_of_ne`,
  `genRademacherMeasure_half_eq_rademacherMeasure`, `rademacherSignStat`,
  `measurable_rademacherSignStat`, `prop_suffRad`, `prop_suffRad_unitInterval`,
  `prop_suffRad_blackwell`, `rademacher_bernoulli_affine_bijection`.
- **Categorical sign model & weighted statistics (Section 3, Proposition 3.2, Remark 3.1)**:
  `signValue`, `signValue_injective`, `iversonSignVec`, `weightedSignStat`,
  `measurable_weightedSignStat`, `signCountVec`, `measurable_signCountVec`,
  `weightedSignStat_eq_sum_signCountVec`, `prop_suffCat_cond_prob_witness`,
  `prop_suffCat_counterexample`, `prop_suffCat_vector`, `prop_suffCat_iff`,
  `prop_suffCat_base_weights`, `prop_suffCat_base_weights_interior`, `remark_sign`.
- **Functional sign test statistics $U_r^+$ and $U_n^+$ (Section 3)**: `fstSuffStat`,
  `fstSuffStat_eq_signTestPlus`, `measurable_fstSuffStat`, `fstSuffStat_hasLaw_binomial_of_odd`,
  `evenGridPosProb`, `evenGridPosProb_nonneg_and_le_one`, `fstSuffStat_hasLaw_binomial_general`,
  `fstSuffStat_not_binomial_half_even_counterexample`, `integralDiffStat`, `trapezoidalDiffStat`,
  `measurable_trapezoidalDiffStat`, `trapezoidalDiffStat_uniformGrid_eq`, `fstIntStat`,
  `fstIntStat_eq_signTestPlus`, `measurable_fstIntStat`, `fstIntStat_hasLaw_binomial`,
  `fstIntStat_trapezoidal_hasLaw_binomial`, `exists_trapezoidal_fstIntStat_witness`.

## Source correspondence

From `signed_drt.tex` (`arXiv:2509.24170v2`, lines 76–177):

- Section 2 (`\label{s:paired}`, lines 76–100): `pairedDiff`, `evalOnGrid`, `pairedGridDiff`,
  `pairedGridDiff_swap`.
- Section 3 (`\label{s:sign}`, lines 101–118): `diffSign`, `genRademacherMeasure`,
  `rademacherSignStat`.
- Proposition 3.1 (`\label{prop:suffRad}`, lines 119–125): `prop_suffRad`,
  `prop_suffRad_unitInterval`, `prop_suffRad_blackwell`,
  `rademacher_bernoulli_affine_bijection`.
- Categorical model and $t_c[g_i(\mathcal{S})]$ (lines 127–145): `signValue`, `iversonSignVec`,
  `weightedSignStat`, `signCountVec`.
- Proposition 3.2 (`\label{prop:suffCat}`, lines 147–153): `prop_suffCat_cond_prob_witness`,
  `prop_suffCat_counterexample`, `prop_suffCat_vector`, `prop_suffCat_iff`,
  `prop_suffCat_base_weights`.
- Remark 3.1 (`\label{rm:sign}`, lines 156–160): `remark_sign`.
- Functional sign test $U_r^+$ (lines 162–166): `fstSuffStat`,
  `fstSuffStat_hasLaw_binomial_of_odd`, `evenGridPosProb`, `fstSuffStat_hasLaw_binomial_general`,
  `fstSuffStat_not_binomial_half_even_counterexample`.
- Integral and trapezoidal functional sign test $U_n^+$ (lines 168–176): `integralDiffStat`,
  `trapezoidalDiffStat`, `trapezoidalDiffStat_uniformGrid_eq`, `fstIntStat`,
  `fstIntStat_hasLaw_binomial`, `fstIntStat_trapezoidal_hasLaw_binomial`.

## Formalization notes

Four discrepancies in Section 3 of `signed_drt.tex` (`arXiv:2509.24170v2`) are recorded and
resolved under standard Lean axioms:

1. **Proposition 3.2 (`\label{prop:suffCat}`, lines 147–153)**: the text asserts that the scalar
   linear combination $t_c[g_i(\mathcal{S})] = \sum_{s=1}^S \mathbf{w}'\mathbf{g}_i(s)$ is
   sufficient for the categorical parameter $\mathbf{p}$ for arbitrary real weights $\mathbf{w}$,
   arguing that a linear combination of sufficient statistics is sufficient. For $S = 2$ and the
   canonical weights $\mathbf{w} = (-1, 0, 1)'$ of Remark 3.1, the distinct count vectors
   $(1, 0, 1)$ and $(0, 2, 0)$ both map to $t_c = 0$, and the conditional probabilities of
   observing $(0, 0)$ given $t_c = 0$ are $1/3$ under $\mathbf{p}_1 = (1/3, 1/3, 1/3)$ versus
   $2/3$ under $\mathbf{p}_2 = (1/4, 1/2, 1/4)$ (`prop_suffCat_cond_prob_witness`,
   `prop_suffCat_counterexample`). The full category-count vector `signCountVec` is sufficient
   (`prop_suffCat_vector`), and `weightedSignStat w` is sufficient on the interior simplex if and
   only if $\mathbf{c} \mapsto \mathbf{w}'\mathbf{c}$ is injective on the count simplex
   $\{\mathbf{c} \in \mathbb{N}^3 : c_{-1} + c_0 + c_1 = S\}$ (`prop_suffCat_iff`, witnessed by
   $\mathbf{w} = (1, S+1, (S+1)^2)'$ in `prop_suffCat_base_weights`).
2. **Null distribution of $U_r^+$ for even grid sizes $S$ (lines 163–166)**: the text states that
   $U_r^+ = \sum_{i=1}^n \mathbf{1}[t_r\{g_i(\mathcal{S})\} > 0]$ follows $\mathrm{Bin}(n, 1/2)$
   under $H_0$. When $S$ is odd and $G_i(s) \in \{-1, 1\}$ are i.i.d. $\mathcal{R}(1/2)$,
   $t_r\{g_i(\mathcal{S})\} \neq 0$ surely and $U_r^+ \sim \mathrm{Bin}(n, 1/2)$
   (`fstSuffStat_hasLaw_binomial_of_odd`). When $S$ is even, however,
   $\mathbb{P}(t_r\{g_i(\mathcal{S})\} = 0) = \binom{S}{S/2} 2^{-S} > 0$, so
   $U_r^+ \sim \mathrm{Bin}\bigl(n, \tfrac{1}{2}(1 - \binom{S}{S/2} 2^{-S})\bigr)$
   (`fstSuffStat_hasLaw_binomial_general`); for $(n, S) = (1, 2)$,
   $\mathbb{P}(U_r^+ = 1) = 1/4 \neq 1/2$ (`fstSuffStat_not_binomial_half_even_counterexample`).
3. **Affine transformation in the proof of Proposition 3.1 (line 124)**: the proof writes
   $B_i(s) = 2G_i(s) - 1$ for $G_i(s) \in \{-1, 1\}$, which maps $-1 \mapsto -3 \notin \{0, 1\}$;
   the forward map from generalized Rademacher $G_i(s) \in \{-1, 1\}$ to Bernoulli
   $B_i(s) \in \{0, 1\}$ is $B_i(s) = (G_i(s) + 1) / 2$, with inverse $G_i(s) = 2B_i(s) - 1$
   (`rademacher_bernoulli_affine_bijection`).
4. **Argument typo in the display for $U_n^+$ (line 174)**: the display writes
   $1[t_n\{g_i(\mathcal{S})\} > 0]$ where the preceding prose (lines 168–173) defines
   $t_n[d_i(\mathcal{S})] = \int_{\mathcal{S}} d_i(s)\,ds$ on the difference curve $d_i$ rather
   than the sign curve $g_i$ (`fstIntStat_hasLaw_binomial`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_24170

/-! ### Section 2: Paired Functions and Discrete Grid Evaluation -/

section PairedFunctions

/-- Pointwise difference function `D_i(s) = X_{i1}(s) - X_{i0}(s)` for subject `i` at `s`. -/
def pairedDiff {n : ℕ} {S : Type*} (X : Fin n → Fin 2 → S → ℝ) (i : Fin n) (s : S) : ℝ :=
  X i 1 s - X i 0 s

/-- Definitional unfolding of `pairedDiff`. -/
lemma pairedDiff_def {n : ℕ} {S : Type*} (X : Fin n → Fin 2 → S → ℝ) (i : Fin n) (s : S) :
    pairedDiff X i s = X i 1 s - X i 0 s :=
  rfl

/-- Evaluation of `pairedDiff` at subject `i` and location `s`. -/
@[simp]
lemma pairedDiff_apply {n : ℕ} {S : Type*} (X : Fin n → Fin 2 → S → ℝ) (i : Fin n) (s : S) :
    pairedDiff X i s = X i 1 s - X i 0 s :=
  rfl

/-- Swapping conditions `0` and `1` negates `pairedDiff`. -/
theorem pairedDiff_swap {n : ℕ} {S : Type*} (X : Fin n → Fin 2 → S → ℝ) (i : Fin n) (s : S) :
    pairedDiff (fun i' j ↦ X i' (Equiv.swap 0 1 j)) i s = -pairedDiff X i s := by
  simp [pairedDiff_apply]

/-- Discrete evaluation of a real-valued function `f` on a finite sampling grid `grid`. -/
def evalOnGrid {S : ℕ} (f : ℝ → ℝ) (grid : Fin S → ℝ) : Fin S → ℝ :=
  fun k ↦ f (grid k)

/-- Definitional unfolding of `evalOnGrid`. -/
lemma evalOnGrid_def {S : ℕ} (f : ℝ → ℝ) (grid : Fin S → ℝ) :
    evalOnGrid f grid = fun k ↦ f (grid k) :=
  rfl

/-- Evaluation of `evalOnGrid f grid` at grid index `k`. -/
@[simp]
lemma evalOnGrid_apply {S : ℕ} (f : ℝ → ℝ) (grid : Fin S → ℝ) (k : Fin S) :
    evalOnGrid f grid k = f (grid k) :=
  rfl

/-- Discretely sampled paired difference `D_i(s_k) = X_{i1}(s_k) - X_{i0}(s_k)` on `grid`. -/
def pairedGridDiff {n S : ℕ} (X : Fin n → Fin 2 → ℝ → ℝ) (grid : Fin S → ℝ)
    (i : Fin n) (k : Fin S) : ℝ :=
  pairedDiff X i (grid k)

/-- Definitional unfolding of `pairedGridDiff`. -/
lemma pairedGridDiff_def {n S : ℕ} (X : Fin n → Fin 2 → ℝ → ℝ) (grid : Fin S → ℝ)
    (i : Fin n) (k : Fin S) :
    pairedGridDiff X grid i k = pairedDiff X i (grid k) :=
  rfl

/-- Evaluation of `pairedGridDiff` at subject `i` and grid index `k`. -/
@[simp]
lemma pairedGridDiff_apply {n S : ℕ} (X : Fin n → Fin 2 → ℝ → ℝ) (grid : Fin S → ℝ)
    (i : Fin n) (k : Fin S) :
    pairedGridDiff X grid i k = X i 1 (grid k) - X i 0 (grid k) :=
  rfl

/-- `pairedGridDiff X grid i` equals `evalOnGrid (pairedDiff X i) grid`. -/
lemma pairedGridDiff_eq_evalOnGrid {n S : ℕ} (X : Fin n → Fin 2 → ℝ → ℝ) (grid : Fin S → ℝ)
    (i : Fin n) :
    pairedGridDiff X grid i = evalOnGrid (pairedDiff X i) grid :=
  rfl

/-- Swapping conditions `0` and `1` negates `pairedGridDiff X grid i`. -/
theorem pairedGridDiff_swap {n S : ℕ} (X : Fin n → Fin 2 → ℝ → ℝ) (grid : Fin S → ℝ)
    (i : Fin n) :
    pairedGridDiff (fun i' j ↦ X i' (Equiv.swap 0 1 j)) grid i = -pairedGridDiff X grid i := by
  ext k
  simp [pairedGridDiff_apply]

end PairedFunctions

/-! ### Section 3: Sign Process and Generalized Rademacher Model -/

section GeneralizedRademacher

/-- Pointwise sign `G_i(s) = \mathrm{sign}[D_i(s)]` of a difference array `d`. -/
def diffSign {n : ℕ} {S : Type*} (d : Fin n → S → ℝ) (i : Fin n) (s : S) : ℝ :=
  Real.sign (d i s)

/-- Definitional unfolding of `diffSign`. -/
lemma diffSign_def {n : ℕ} {S : Type*} (d : Fin n → S → ℝ) (i : Fin n) (s : S) :
    diffSign d i s = Real.sign (d i s) :=
  rfl

/-- Evaluation of `diffSign` at `(i, s)`. -/
@[simp]
lemma diffSign_apply {n : ℕ} {S : Type*} (d : Fin n → S → ℝ) (i : Fin n) (s : S) :
    diffSign d i s = Real.sign (d i s) :=
  rfl

/-- Evaluating `diffSign` on `pairedGridDiff X grid` agrees with evaluating
`diffSign (pairedDiff X)` on `grid`. -/
lemma diffSign_pairedGridDiff {n S : ℕ} (X : Fin n → Fin 2 → ℝ → ℝ) (grid : Fin S → ℝ)
    (i : Fin n) (k : Fin S) :
    diffSign (pairedGridDiff X grid) i k = diffSign (pairedDiff X) i (grid k) :=
  rfl

/-- Generalized Rademacher distribution assigning mass `p` to `{1}` and `1 - p` to `{-1}`. -/
def genRademacherMeasure (p : unitInterval) : Measure ℝ :=
  Ber((1 : ℝ), -1, p)

/-- Definitional unfolding of `genRademacherMeasure`. -/
lemma genRademacherMeasure_def (p : unitInterval) :
    genRademacherMeasure p = Ber((1 : ℝ), -1, p) :=
  rfl

/-- `genRademacherMeasure p` is a probability measure for every `p : unitInterval`. -/
instance isProbabilityMeasure_genRademacherMeasure (p : unitInterval) :
    IsProbabilityMeasure (genRademacherMeasure p) := by
  rw [genRademacherMeasure_def]
  infer_instance

/-- Singleton mass formula for `genRademacherMeasure p`. -/
@[simp]
lemma genRademacherMeasure_singleton (p : unitInterval) (x : ℝ) :
    genRademacherMeasure p {x} =
      if x = 1 then (unitInterval.toNNReal p : ℝ≥0∞)
      else if x = -1 then (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)
      else 0 := by
  rw [genRademacherMeasure_def]
  by_cases hx1 : x = 1
  · subst hx1
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by norm_num)]
    simp
  · by_cases hxm1 : x = -1
    · subst hxm1
      rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton (-1))
        (by norm_num) rfl]
      simp [hx1]
    · rw [bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton x)
        (Ne.symm hx1) (Ne.symm hxm1)]
      simp [hx1, hxm1]

/-- Under `genRademacherMeasure p`, `{1}` has mass `p`. -/
lemma genRademacherMeasure_singleton_one (p : unitInterval) :
    genRademacherMeasure p {1} = (unitInterval.toNNReal p : ℝ≥0∞) := by
  simp

/-- Under `genRademacherMeasure p`, `{-1}` has mass `1 - p`. -/
lemma genRademacherMeasure_singleton_neg_one (p : unitInterval) :
    genRademacherMeasure p {-1} = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp [hne]

/-- Under `genRademacherMeasure p`, any singleton `{x}` with `x ≠ 1` and `x ≠ -1` has mass `0`. -/
lemma genRademacherMeasure_singleton_of_ne (p : unitInterval) {x : ℝ}
    (h1 : x ≠ 1) (hm1 : x ≠ -1) :
    genRademacherMeasure p {x} = 0 := by
  simp [h1, hm1]

/-- At `p = 1 / 2`, `genRademacherMeasure` equals `TauCeti.Probability.rademacherMeasure`. -/
theorem genRademacherMeasure_half_eq_rademacherMeasure :
    genRademacherMeasure ⟨1 / 2, by norm_num⟩ = TauCeti.Probability.rademacherMeasure := by
  rw [genRademacherMeasure_def, bernoulliMeasure_def,
    TauCeti.Probability.rademacherMeasure_eq, add_comm]
  congr 2
  ext
  simp
  norm_num

/-- Grid sign-sum statistic `t_r[g_i(S)] = ∑_{s=1}^S g_i(s)`. -/
def rademacherSignStat {S : ℕ} (g : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, g s

/-- Definitional unfolding of `rademacherSignStat`. -/
lemma rademacherSignStat_def {S : ℕ} (g : Fin S → ℝ) :
    rademacherSignStat g = ∑ s : Fin S, g s :=
  rfl

/-- `rademacherSignStat` vanishes at `0`. -/
@[simp]
lemma rademacherSignStat_zero {S : ℕ} :
    rademacherSignStat (0 : Fin S → ℝ) = 0 := by
  simp [rademacherSignStat_def]

/-- Negating the sign tuple negates `rademacherSignStat`. -/
@[simp]
lemma rademacherSignStat_neg {S : ℕ} (g : Fin S → ℝ) :
    rademacherSignStat (-g) = -rademacherSignStat g := by
  simp [rademacherSignStat_def]

/-- `rademacherSignStat` is Borel measurable on `Fin S → ℝ`. -/
theorem measurable_rademacherSignStat {S : ℕ} :
    Measurable (rademacherSignStat (S := S)) := by
  have heq : (rademacherSignStat (S := S)) = fun g : Fin S → ℝ ↦ ∑ s : Fin S, g s := rfl
  rw [heq]
  exact Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s

/-- Sufficiency of `rademacherSignStat` for the generalized Rademacher product family over
`p ∈ (0, 1)`. -/
theorem prop_suffRad (S : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : {p : ℝ // 0 < p ∧ p < 1} ↦
        Measure.pi (fun _ : Fin S ↦ genRademacherMeasure ⟨p.1, p.2.1.le, p.2.2.le⟩))
      (rademacherSignStat (S := S)) := by
  have heq : (rademacherSignStat (S := S)) = fun g : Fin S → ℝ ↦ ∑ s : Fin S, g s := rfl
  rw [heq]
  simpa only [genRademacherMeasure_def] using
    ProbabilityTheory.isSufficientStatistic_sum_generalizedRademacher_Ioo S

/-- Sufficiency of `rademacherSignStat` for the generalized Rademacher product family over the
closed unit interval `p : unitInterval`. -/
theorem prop_suffRad_unitInterval (S : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : unitInterval ↦ Measure.pi (fun _ : Fin S ↦ genRademacherMeasure p))
      (rademacherSignStat (S := S)) := by
  have heq : (rademacherSignStat (S := S)) = fun g : Fin S → ℝ ↦ ∑ s : Fin S, g s := rfl
  rw [heq]
  simpa only [genRademacherMeasure_def] using
    ProbabilityTheory.isSufficientStatistic_sum_generalizedRademacher S

/-- Blackwell sufficiency of the pushforward kernel induced by `rademacherSignStat` for the
generalized Rademacher product experiment over `p ∈ (0, 1)`. -/
theorem prop_suffRad_blackwell (S : ℕ) :
    @ProbabilityTheory.IsBlackwellSufficient {p : ℝ // 0 < p ∧ p < 1} ℝ (Fin S → ℝ) ⊤ _ _
      ((@ProbabilityTheory.Kernel.mk {p : ℝ // 0 < p ∧ p < 1} (Fin S → ℝ) ⊤ _
        (fun p ↦ Measure.pi (fun _ : Fin S ↦ genRademacherMeasure ⟨p.1, p.2.1.le, p.2.2.le⟩))
        fun _ _ ↦ trivial).map (rademacherSignStat (S := S)))
      (@ProbabilityTheory.Kernel.mk {p : ℝ // 0 < p ∧ p < 1} (Fin S → ℝ) ⊤ _
        (fun p ↦ Measure.pi (fun _ : Fin S ↦ genRademacherMeasure ⟨p.1, p.2.1.le, p.2.2.le⟩))
        fun _ _ ↦ trivial) :=
  (prop_suffRad S).isBlackwellSufficient_top measurable_rademacherSignStat

/-- If `G` has law `genRademacherMeasure p`, then `(G + 1) / 2` has law `Ber((1 : ℝ), 0, p)` and
is inverted by `b ↦ 2 * b - 1`, whereas `2 * (-1 : ℝ) - 1 = -3 ≠ 0`. -/
theorem rademacher_bernoulli_affine_bijection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℝ} {p : unitInterval}
    (hG : HasLaw G (genRademacherMeasure p) P) :
    HasLaw (fun ω ↦ (G ω + 1) / 2) Ber((1 : ℝ), 0, p) P ∧
      (∀ ω, 2 * ((G ω + 1) / 2) - 1 = G ω) ∧
      (2 * (-1 : ℝ) - 1 = -3 ∧ 2 * (-1 : ℝ) - 1 ≠ 0) := by
  have hmap : (genRademacherMeasure p).map (fun x : ℝ ↦ (x + 1) / 2) = Ber((1 : ℝ), 0, p) := by
    rw [genRademacherMeasure_def, map_bernoulliMeasure' (1 : ℝ) (-1 : ℝ) (by fun_prop) p]
    norm_num
  have hlaw : HasLaw (fun x : ℝ ↦ (x + 1) / 2) Ber((1 : ℝ), 0, p) (genRademacherMeasure p) :=
    ⟨(by fun_prop : Measurable (fun x : ℝ ↦ (x + 1) / 2)).aemeasurable, hmap⟩
  refine ⟨hlaw.comp hG, fun ω ↦ by ring, by norm_num, by norm_num⟩

end GeneralizedRademacher

/-! ### Section 3: Categorical Model, Weighted Sign Statistics, and Sufficiency -/

section CategoricalSignModel

/-- Canonical numeric sign values `(-1, 0, 1)` indexed by `Fin 3`. -/
def signValue : Fin 3 → ℝ :=
  ![-1, 0, 1]

/-- Definitional unfolding of `signValue`. -/
lemma signValue_def : signValue = ![-1, 0, 1] :=
  rfl

/-- Evaluation of `signValue` at `0`. -/
@[simp]
lemma signValue_zero : signValue 0 = -1 :=
  rfl

/-- Evaluation of `signValue` at `1`. -/
@[simp]
lemma signValue_one : signValue 1 = 0 :=
  rfl

/-- Evaluation of `signValue` at `2`. -/
@[simp]
lemma signValue_two : signValue 2 = 1 :=
  rfl

/-- `signValue : Fin 3 → ℝ` is injective. -/
lemma signValue_injective : Function.Injective signValue := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (simp only [signValue_def] at hij; norm_num at hij)

/-- Iverson indicator vector `([g = -1], [g = 0], [g = 1])` of a real-valued sign `g`. -/
def iversonSignVec (g : ℝ) : Fin 3 → ℝ :=
  ![if g = -1 then 1 else 0, if g = 0 then 1 else 0, if g = 1 then 1 else 0]

/-- Definitional unfolding of `iversonSignVec`. -/
lemma iversonSignVec_def (g : ℝ) :
    iversonSignVec g = ![if g = -1 then 1 else 0, if g = 0 then 1 else 0, if g = 1 then 1 else 0] :=
  rfl

/-- First coordinate `[g = -1]` of `iversonSignVec g`. -/
@[simp]
lemma iversonSignVec_zero (g : ℝ) :
    iversonSignVec g 0 = if g = -1 then 1 else 0 :=
  rfl

/-- Second coordinate `[g = 0]` of `iversonSignVec g`. -/
@[simp]
lemma iversonSignVec_one (g : ℝ) :
    iversonSignVec g 1 = if g = 0 then 1 else 0 :=
  rfl

/-- Third coordinate `[g = 1]` of `iversonSignVec g`. -/
@[simp]
lemma iversonSignVec_two (g : ℝ) :
    iversonSignVec g 2 = if g = 1 then 1 else 0 :=
  rfl

private lemma measurable_iversonSignVec_apply (k : Fin 3) :
    Measurable (fun g : ℝ ↦ iversonSignVec g k) := by
  fin_cases k
  · exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const

private lemma iversonSignVec_signValue (k j : Fin 3) :
    iversonSignVec (signValue k) j = if k = j then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [signValue_def] <;> norm_num

/-- Weighted categorical sign statistic `t_c[g_i(S)] = ∑_{s=1}^S w' g_i(s)`. -/
def weightedSignStat {S : ℕ} (w : Fin 3 → ℝ) (g : Fin S → ℝ) : ℝ :=
  ∑ s : Fin S, ∑ k : Fin 3, w k * iversonSignVec (g s) k

/-- Definitional unfolding of `weightedSignStat`. -/
lemma weightedSignStat_def {S : ℕ} (w : Fin 3 → ℝ) (g : Fin S → ℝ) :
    weightedSignStat w g = ∑ s : Fin S, ∑ k : Fin 3, w k * iversonSignVec (g s) k :=
  rfl

/-- `weightedSignStat w` is Borel measurable on `Fin S → ℝ`. -/
theorem measurable_weightedSignStat {S : ℕ} (w : Fin 3 → ℝ) :
    Measurable (weightedSignStat (S := S) w) := by
  have heq : (weightedSignStat (S := S) w) =
      fun g : Fin S → ℝ ↦ ∑ s : Fin S, ∑ k : Fin 3, w k * iversonSignVec (g s) k := rfl
  rw [heq]
  exact Finset.measurable_sum _ fun s _ ↦
    Finset.measurable_sum _ fun k _ ↦
      ((measurable_iversonSignVec_apply k).comp (measurable_pi_apply s)).const_mul (w k)

/-- Category-count vector `(N_{-1}, N_0, N_1)` recording how many grid points take each sign. -/
def signCountVec {S : ℕ} (g : Fin S → ℝ) : Fin 3 → ℕ :=
  fun k ↦ #{s : Fin S | iversonSignVec (g s) k = 1}

/-- Definitional unfolding of `signCountVec`. -/
lemma signCountVec_def {S : ℕ} (g : Fin S → ℝ) :
    signCountVec g = fun k ↦ #{s : Fin S | iversonSignVec (g s) k = 1} :=
  rfl

/-- `signCountVec` is Borel measurable from `Fin S → ℝ` to `Fin 3 → ℕ`. -/
theorem measurable_signCountVec {S : ℕ} :
    Measurable (signCountVec (S := S)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have heq : (fun g : Fin S → ℝ ↦ signCountVec g k) =
      fun g ↦ ∑ s : Fin S, if iversonSignVec (g s) k = 1 then (1 : ℕ) else 0 := by
    ext g
    change #{s : Fin S | iversonSignVec (g s) k = 1} = _
    rw [Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun s _ ↦
    Measurable.ite
      (measurableSet_eq_fun ((measurable_iversonSignVec_apply k).comp (measurable_pi_apply s))
        measurable_const)
      measurable_const measurable_const

/-- `weightedSignStat w g` equals the inner product `∑ k, w k * signCountVec g k`. -/
theorem weightedSignStat_eq_sum_signCountVec {S : ℕ} (w : Fin 3 → ℝ) (g : Fin S → ℝ) :
    weightedSignStat w g = ∑ k : Fin 3, w k * (signCountVec g k : ℝ) := by
  rw [weightedSignStat_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  change ∑ s : Fin S, iversonSignVec (g s) k = ((#{s : Fin S | iversonSignVec (g s) k = 1} : ℕ) : ℝ)
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  fin_cases k
  · by_cases h : g s = -1 <;> simp [h]
  · by_cases h : g s = 0 <;> simp [h]
  · by_cases h : g s = 1 <;> simp [h]

private def decodeSign {S : ℕ} (g : Fin S → ℝ) (s : Fin S) : Fin 3 :=
  if g s = -1 then 0 else if g s = 0 then 1 else 2

private lemma measurable_decodeSign {S : ℕ} :
    Measurable (decodeSign (S := S)) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  have heq : (fun g : Fin S → ℝ ↦ decodeSign g s) =
      fun g ↦ if g s = -1 then (0 : Fin 3) else if g s = 0 then 1 else 2 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply s) measurable_const)
    measurable_const
    (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply s) measurable_const)
      measurable_const measurable_const)

private lemma decodeSign_val (c : Fin 3) :
    (if signValue c = -1 then (0 : Fin 3) else if signValue c = 0 then 1 else 2) = c := by
  fin_cases c
  · simp [signValue_zero]
  · have hne : (0 : ℝ) ≠ -1 := by norm_num
    simp [signValue_one, hne]
  · have hne1 : (1 : ℝ) ≠ -1 := by norm_num
    have hne2 : (1 : ℝ) ≠ 0 := by norm_num
    simp [signValue_two, hne1, hne2]

private lemma decodeSign_encode {S : ℕ} (x : Fin S → Fin 3) :
    decodeSign (fun s ↦ signValue (x s)) = x := by
  funext s
  exact decodeSign_val (x s)

private lemma weightedSignStat_encode {S : ℕ} (w : Fin 3 → ℝ) (x : Fin S → Fin 3) :
    weightedSignStat w (fun s ↦ signValue (x s)) = ∑ s : Fin S, w (x s) := by
  rw [weightedSignStat_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [iversonSignVec_signValue]
  rw [Finset.sum_eq_single (x s)]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact absurd (Finset.mem_univ (x s)) hnot

private lemma signCountVec_encode {S : ℕ} (x : Fin S → Fin 3) :
    signCountVec (fun s ↦ signValue (x s)) = fun k : Fin 3 ↦ #{s : Fin S | x s = k} := by
  funext k
  dsimp only [signCountVec]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iversonSignVec_signValue]
  by_cases h : x s = k <;> simp [h]

private lemma map_kernel_bind {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace T] (κ : ProbabilityTheory.Kernel T Ω) {f : Ω → Ω'} (hf : Measurable f)
    (μ : Measure T) :
    (κ.map f) ∘ₘ μ = (κ ∘ₘ μ).map f := by
  ext A hA
  rw [Measure.bind_apply hA (κ.map f).aemeasurable,
    Measure.map_apply hf hA,
    Measure.bind_apply (hf hA) κ.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  rw [ProbabilityTheory.Kernel.map_apply' κ hf t hA]

private lemma isSufficientStatistic_encode_iff {Θ T : Type*} [MeasurableSpace T] {S : ℕ}
    (Q : Θ → Measure (Fin S → Fin 3)) (T_Q : (Fin S → Fin 3) → T)
    (T_P : (Fin S → ℝ) → T) (hT_P : Measurable T_P)
    (hcomm : ∀ x, T_P (fun s ↦ signValue (x s)) = T_Q x) :
    ProbabilityTheory.IsSufficientStatistic
        (fun θ ↦ (Q θ).map (fun x s ↦ signValue (x s))) T_P ↔
      ProbabilityTheory.IsSufficientStatistic Q T_Q := by
  let Φ : (Fin S → Fin 3) → (Fin S → ℝ) := fun x s ↦ signValue (x s)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun s ↦ (measurable_of_countable _).comp (measurable_pi_apply s)
  have hcomp : T_P ∘ Φ = T_Q := funext hcomm
  rw [ProbabilityTheory.isSufficientStatistic_iff, ProbabilityTheory.isSufficientStatistic_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨κ, hκ, hrec⟩
    refine ⟨κ.map decodeSign, ProbabilityTheory.Kernel.IsMarkovKernel.map κ measurable_decodeSign,
      fun θ ↦ ?_⟩
    have hmapT : ((Q θ).map Φ).map T_P = (Q θ).map T_Q := by
      rw [Measure.map_map hT_P hΦ, hcomp]
    rw [← hmapT, map_kernel_bind κ measurable_decodeSign, hrec θ,
      Measure.map_map measurable_decodeSign hΦ]
    have hid : decodeSign ∘ Φ = id := funext decodeSign_encode
    rw [hid, Measure.map_id]
  · rintro ⟨κ, hκ, hrec⟩
    refine ⟨κ.map Φ, ProbabilityTheory.Kernel.IsMarkovKernel.map κ hΦ, fun θ ↦ ?_⟩
    have hmapT : ((Q θ).map Φ).map T_P = (Q θ).map T_Q := by
      rw [Measure.map_map hT_P hΦ, hcomp]
    rw [hmapT, map_kernel_bind κ hΦ, hrec θ]

private def simplexVec3 (a b c : ℝ≥0) (h : a + b + c = 1) : Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![a, b, c]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_three, h]

private lemma simplexVec3_weights (a b c : ℝ≥0) (h : a + b + c = 1) :
    (simplexVec3 a b c h).weights 0 = a ∧
      (simplexVec3 a b c h).weights 1 = b ∧
      (simplexVec3 a b c h).weights 2 = c :=
  ⟨rfl, rfl, rfl⟩

private lemma catSignLaw_fin2_apply (p : Convexity.StdSimplex ℝ≥0 (Fin 3))
    {E : Set (Fin 2 → ℝ)} (hE : MeasurableSet E) [DecidablePred (· ∈ E)] :
    ((Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p)).map
      (fun x s ↦ signValue (x s))) E =
      ∑ a : Fin 3, ∑ b : Fin 3,
        if (fun s ↦ signValue (![a, b] s)) ∈ E then
          (p.weights a : ℝ≥0∞) * (p.weights b : ℝ≥0∞)
        else 0 := by
  let Φ : (Fin 2 → Fin 3) → (Fin 2 → ℝ) := fun x s ↦ signValue (x s)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun s ↦ (measurable_of_countable _).comp (measurable_pi_apply s)
  rw [Measure.map_apply hΦ hE]
  have huniv : Φ ⁻¹' E = ((Finset.univ.filter (fun x : Fin 2 → Fin 3 ↦ Φ x ∈ E) :
      Finset (Fin 2 → Fin 3)) : Set (Fin 2 → Fin 3)) := by
    ext x
    simp
  rw [huniv, ← sum_measure_singleton, Finset.sum_filter]
  have hsum_eq :
      (∑ x : Fin 2 → Fin 3, if Φ x ∈ E then
        (Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p)) {x} else 0) =
      ∑ x : Fin 2 → Fin 3, if Φ x ∈ E then
        (p.weights (x 0) : ℝ≥0∞) * (p.weights (x 1) : ℝ≥0∞) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [Measure.pi_singleton, Fin.prod_univ_two,
        TauCeti.Probability.categoricalMeasure_singleton,
        TauCeti.Probability.categoricalMeasure_singleton]
    · rfl
  rw [hsum_eq, ← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have heq : (finTwoArrowEquiv (Fin 3)).symm (a, b) = ![a, b] := by
    ext s
    fin_cases s <;> rfl
  rw [heq]
  rfl

/-- Concrete conditional-probability witness for `S = 2` and `w = ![-1, 0, 1]`: under
`p₁ = (1/3, 1/3, 1/3)` and `p₂ = (1/4, 1/2, 1/4)`, the conditional probabilities of observing
`![0, 0]` given `weightedSignStat ![-1, 0, 1] g = 0` are `1 / 3` and `2 / 3` respectively. -/
theorem prop_suffCat_cond_prob_witness :
    let P_cat : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} →
        Measure (Fin 2 → ℝ) :=
      fun p ↦ (Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p.1)).map
        (fun x s ↦ signValue (x s))
    let T : (Fin 2 → ℝ) → ℝ := weightedSignStat (S := 2) ![-1, 0, 1]
    ∃ p₁ p₂ : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k},
      (P_cat p₁)[{![0, 0]} | T ⁻¹' {0}] = (1 / 3 : ℝ≥0∞) ∧
        (P_cat p₂)[{![0, 0]} | T ⁻¹' {0}] = (2 / 3 : ℝ≥0∞) ∧
        (P_cat p₁)[{![0, 0]} | T ⁻¹' {0}] ≠ (P_cat p₂)[{![0, 0]} | T ⁻¹' {0}] := by
  classical
  dsimp only
  let P_cat : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} →
      Measure (Fin 2 → ℝ) :=
    fun p ↦ (Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p.1)).map
      (fun x s ↦ signValue (x s))
  let T : (Fin 2 → ℝ) → ℝ := weightedSignStat (S := 2) ![-1, 0, 1]
  have hT_meas : Measurable T := measurable_weightedSignStat ![-1, 0, 1]
  have hpos_of_pos : ∀ (a b c : ℝ≥0) (h : a + b + c = 1), 0 < a → 0 < b → 0 < c →
      ∀ k : Fin 3, 0 < (simplexVec3 a b c h).weights k := by
    intro a b c h ha hb hc k
    obtain ⟨h0, h1, h2⟩ := simplexVec3_weights a b c h
    fin_cases k
    · change 0 < (simplexVec3 a b c h).weights 0; rwa [h0]
    · change 0 < (simplexVec3 a b c h).weights 1; rwa [h1]
    · change 0 < (simplexVec3 a b c h).weights 2; rwa [h2]
  let p₁ : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} :=
    ⟨simplexVec3 (1 / 3) (1 / 3) (1 / 3) (by norm_num),
      hpos_of_pos _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let p₂ : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} :=
    ⟨simplexVec3 (1 / 4) (1 / 2) (1 / 4) (by norm_num),
      hpos_of_pos _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hT_eval : ∀ a b : Fin 3,
      T (fun s ↦ signValue (![a, b] s)) =
        (![-1, 0, 1] : Fin 3 → ℝ) a + (![-1, 0, 1] : Fin 3 → ℝ) b := by
    intro a b
    dsimp only [T]
    rw [weightedSignStat_encode, Fin.sum_univ_two]
    simp
  have hzero_eq : ∀ a b : Fin 3,
      ((fun s ↦ signValue (![a, b] s)) = ![0, 0]) ↔ (a = 1 ∧ b = 1) := by
    intro a b
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨signValue_injective (h0.trans signValue_one.symm),
        signValue_injective (h1.trans signValue_one.symm)⟩
    · rintro ⟨rfl, rfl⟩
      ext s
      fin_cases s <;> simp [signValue_one]
  have hB_formula : ∀ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      (Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p)).map
        (fun x s ↦ signValue (x s)) (T ⁻¹' {0}) =
        (p.weights 0 : ℝ≥0∞) * p.weights 2 + (p.weights 1 : ℝ≥0∞) * p.weights 1 +
          (p.weights 2 : ℝ≥0∞) * p.weights 0 := by
    intro p
    rw [catSignLaw_fin2_apply p (hT_meas (measurableSet_singleton 0))]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hT_eval]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num [add_assoc]
  have hBA_formula : ∀ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      (Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p)).map
        (fun x s ↦ signValue (x s)) (T ⁻¹' {0} ∩ {![0, 0]}) =
        (p.weights 1 : ℝ≥0∞) * p.weights 1 := by
    intro p
    rw [catSignLaw_fin2_apply p ((hT_meas (measurableSet_singleton 0)).inter
      (measurableSet_singleton _))]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hT_eval, hzero_eq]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hcond_eval : ∀ (a b c : ℝ≥0) (hsum : a + b + c = 1)
      (hpos : ∀ k, 0 < (simplexVec3 a b c hsum).weights k)
      (hden : a * c + b * b + c * a ≠ 0) (r : ℝ≥0)
      (hcalc : (a * c + b * b + c * a)⁻¹ * (b * b) = r),
      (P_cat ⟨simplexVec3 a b c hsum, hpos⟩)[{![0, 0]} | T ⁻¹' {0}] = (r : ℝ≥0∞) := by
    intro a b c hsum hpos hden r hcalc
    let q := simplexVec3 a b c hsum
    rw [cond_apply (hT_meas (measurableSet_singleton 0))]
    change (P_cat ⟨q, hpos⟩ (T ⁻¹' {0}))⁻¹ * P_cat ⟨q, hpos⟩ (T ⁻¹' {0} ∩ {![0, 0]}) = r
    dsimp only [P_cat]
    rw [hB_formula q, hBA_formula q]
    obtain ⟨h0, h1, h2⟩ := simplexVec3_weights a b c hsum
    rw [h0, h1, h2]
    simp_rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
    rw [← ENNReal.coe_inv hden, ← ENNReal.coe_mul, hcalc]
  have hcond₁ : (P_cat p₁)[{![0, 0]} | T ⁻¹' {0}] = (1 / 3 : ℝ≥0∞) := by
    have hcoe : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
    rw [hcoe]
    exact hcond_eval _ _ _ _ _ (by norm_num) (1 / 3) (by norm_num)
  have hcond₂ : (P_cat p₂)[{![0, 0]} | T ⁻¹' {0}] = (2 / 3 : ℝ≥0∞) := by
    have hcoe : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
    rw [hcoe]
    exact hcond_eval _ _ _ _ _ (by norm_num) (2 / 3) (by norm_num)
  refine ⟨p₁, p₂, hcond₁, hcond₂, ?_⟩
  rw [hcond₁, hcond₂]
  intro h
  have hreal := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_div] at hreal

/-- Counterexample to sufficiency of scalar weighted sums: for `S = 2` and `w = ![-1, 0, 1]`,
`weightedSignStat (S := 2) ![-1, 0, 1]` is not sufficient for the interior i.i.d. categorical sign
family. -/
theorem prop_suffCat_counterexample :
    let P_cat : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} →
        Measure (Fin 2 → ℝ) :=
      fun p ↦ (Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p.1)).map
        (fun x s ↦ signValue (x s))
    ¬ ProbabilityTheory.IsSufficientStatistic P_cat (weightedSignStat (S := 2) ![-1, 0, 1]) := by
  dsimp only
  intro hSuff
  have hSuff_fin := (isSufficientStatistic_encode_iff
    (fun p : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} ↦
      Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p.1))
    (fun x : Fin 2 → Fin 3 ↦ ∑ s : Fin 2, (![-1, 0, 1] : Fin 3 → ℝ) (x s))
    (weightedSignStat (S := 2) ![-1, 0, 1])
    (measurable_weightedSignStat ![-1, 0, 1])
    (fun x ↦ weightedSignStat_encode ![-1, 0, 1] x)).mp hSuff
  exact ProbabilityTheory.not_isSufficientStatistic_weighted_fin3_fin2 hSuff_fin

/-- Sufficiency of the category-count vector `signCountVec` for the i.i.d. categorical sign
family over the entire standard simplex `Convexity.StdSimplex ℝ≥0 (Fin 3)`. -/
theorem prop_suffCat_vector (S : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : Convexity.StdSimplex ℝ≥0 (Fin 3) ↦
        (Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p)).map
          (fun x s ↦ signValue (x s)))
      (signCountVec (S := S)) := by
  exact (isSufficientStatistic_encode_iff
    (fun p : Convexity.StdSimplex ℝ≥0 (Fin 3) ↦
      Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p))
    (fun x : Fin S → Fin 3 ↦ fun k : Fin 3 ↦ #{s : Fin S | x s = k})
    (signCountVec (S := S))
    (measurable_signCountVec (S := S))
    (fun x ↦ signCountVec_encode x)).mpr
    (@ProbabilityTheory.isSufficientStatistic_counts_categorical S (Fin 3) _ _ _ _ _)

/-- Necessary and sufficient injectivity criterion for sufficiency of `weightedSignStat (S := S) w`
over the interior categorical simplex. -/
theorem prop_suffCat_iff (S : ℕ) (w : Fin 3 → ℝ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} ↦
        (Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p.1)).map
          (fun x s ↦ signValue (x s)))
      (weightedSignStat (S := S) w) ↔
    Set.InjOn (fun c : Fin 3 → ℕ ↦ ∑ k, w k * (c k : ℝ)) {c : Fin 3 → ℕ | ∑ k, c k = S} := by
  rw [isSufficientStatistic_encode_iff
    (fun p : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} ↦
      Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p.1))
    (fun x : Fin S → Fin 3 ↦ ∑ s : Fin S, w (x s))
    (weightedSignStat (S := S) w)
    (measurable_weightedSignStat w)
    (fun x ↦ weightedSignStat_encode w x)]
  exact @ProbabilityTheory.isSufficientStatistic_weighted_categorical_iff S (Fin 3) _ _ _ _ w

/-- Positive scalar-weight witness: `weightedSignStat (S := S) ![1, (S + 1 : ℝ), ((S + 1 : ℝ) ^ 2)]`
is sufficient over the entire standard simplex `Convexity.StdSimplex ℝ≥0 (Fin 3)`. -/
theorem prop_suffCat_base_weights (S : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : Convexity.StdSimplex ℝ≥0 (Fin 3) ↦
        (Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p)).map
          (fun x s ↦ signValue (x s)))
      (weightedSignStat (S := S) ![1, (S + 1 : ℝ), ((S + 1 : ℝ) ^ 2)]) := by
  let w : Fin 3 → ℝ := ![1, (S + 1 : ℝ), ((S + 1 : ℝ) ^ 2)]
  have hw : ∀ k : Fin 3, w k = (((S + 1 : ℕ) : ℝ) ^ (k : ℕ)) := by
    intro k
    fin_cases k <;> simp [w]
  have hstat : (fun x : Fin S → Fin 3 ↦ ∑ s : Fin S, w (x s)) =
      (fun x : Fin S → Fin 3 ↦ ∑ s : Fin S, (((S + 1 : ℕ) : ℝ) ^ (x s : ℕ))) := by
    ext x
    simp_rw [hw]
  rw [isSufficientStatistic_encode_iff
    (fun p : Convexity.StdSimplex ℝ≥0 (Fin 3) ↦
      Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p))
    (fun x : Fin S → Fin 3 ↦ ∑ s : Fin S, w (x s))
    (weightedSignStat (S := S) w)
    (measurable_weightedSignStat w)
    (fun x ↦ weightedSignStat_encode w x), hstat]
  exact ProbabilityTheory.isSufficientStatistic_base_encoding_categorical 3 S

/-- Restriction of `prop_suffCat_base_weights` to the interior simplex. -/
theorem prop_suffCat_base_weights_interior (S : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} ↦
        (Measure.pi (fun _ : Fin S ↦ TauCeti.Probability.categoricalMeasure p.1)).map
          (fun x s ↦ signValue (x s)))
      (weightedSignStat (S := S) ![1, (S + 1 : ℝ), ((S + 1 : ℝ) ^ 2)]) :=
  (prop_suffCat_base_weights S).comp_param Subtype.val

/-- For any grid sign tuple taking values in `{-1, 0, 1}`, `weightedSignStat ![-1, 0, 1]`
coincides with `rademacherSignStat`. -/
theorem remark_sign {S : ℕ} {g : Fin S → ℝ} (hg : ∀ s, g s = -1 ∨ g s = 0 ∨ g s = 1) :
    weightedSignStat ![-1, 0, 1] g = rademacherSignStat g := by
  rw [weightedSignStat_def, rademacherSignStat_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.sum_univ_three]
  rcases hg s with h | h | h <;> simp [h] <;> norm_num

end CategoricalSignModel

/-! ### Section 3: Functional Sign Test Statistics `U_r^+` and `U_n^+` -/

section FunctionalSignTests

/-- Sufficient-statistic functional sign test statistic `U_r^+ = ∑_{i=1}^n 1[t_r(g_i) > 0]`. -/
def fstSuffStat {n S : ℕ} (g : Fin n → Fin S → ℝ) : ℕ :=
  #{i : Fin n | 0 < rademacherSignStat (g i)}

/-- Definitional unfolding of `fstSuffStat`. -/
lemma fstSuffStat_def {n S : ℕ} (g : Fin n → Fin S → ℝ) :
    fstSuffStat g = #{i : Fin n | 0 < rademacherSignStat (g i)} :=
  rfl

/-- `fstSuffStat` coincides with `ProbabilityTheory.signTestPlus` applied to subject-level
`rademacherSignStat` scores. -/
lemma fstSuffStat_eq_signTestPlus {n S : ℕ} (g : Fin n → Fin S → ℝ) :
    fstSuffStat g = ProbabilityTheory.signTestPlus (fun i ↦ rademacherSignStat (g i)) := by
  rw [fstSuffStat_def, ProbabilityTheory.signTestPlus_def]

/-- `fstSuffStat` is Borel measurable from `Fin n → Fin S → ℝ` to `ℕ`. -/
theorem measurable_fstSuffStat {n S : ℕ} :
    Measurable (fstSuffStat (n := n) (S := S)) := by
  have heq : (fstSuffStat (n := n) (S := S)) =
      fun g : Fin n → Fin S → ℝ ↦
        ∑ i : Fin n, if 0 < rademacherSignStat (g i) then (1 : ℕ) else 0 := by
    ext g
    rw [fstSuffStat_def, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite
      (measurableSet_lt measurable_const
        (measurable_rademacherSignStat.comp (measurable_pi_apply i)))
      measurable_const measurable_const

private lemma rademacherSignStat_eq_two_mul_count_sub {S : ℕ} {g : Fin S → ℝ}
    (hg : ∀ s, g s = 1 ∨ g s = -1) :
    rademacherSignStat g = 2 * ((#{s : Fin S | g s = 1} : ℕ) : ℝ) - (S : ℝ) := by
  rw [rademacherSignStat_def]
  have hterm : ∀ s : Fin S, g s = 2 * (if g s = 1 then (1 : ℝ) else 0) - 1 := by
    intro s
    rcases hg s with h | h
    · simp only [h, ↓reduceIte]
      norm_num
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [h, hne, ↓reduceIte]
      norm_num
  have hcount :
      ∑ s : Fin S, (if g s = 1 then (1 : ℝ) else 0) = ((#{s : Fin S | g s = 1} : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : g s = 1
    · simp only [hs, ↓reduceIte, Nat.cast_one]
    · simp only [hs, ↓reduceIte, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma rademacherSignStat_ne_zero_of_odd {S : ℕ} (hOdd : Odd S) {g : Fin S → ℝ}
    (hg : ∀ s, g s = 1 ∨ g s = -1) :
    rademacherSignStat g ≠ 0 := by
  intro hzero
  rw [rademacherSignStat_eq_two_mul_count_sub hg] at hzero
  have heq : 2 * (#{s : Fin S | g s = 1} : ℕ) = S := by
    have hcast : ((2 * #{s : Fin S | g s = 1} : ℕ) : ℝ) = (S : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_injective hcast
  obtain ⟨m, rfl⟩ := hOdd
  omega

/-- Exact `Bin(n, 1 / 2)` null distribution of `fstSuffStat` for odd grid size `S` under
subject-level independence and sign-flip symmetry. -/
theorem fstSuffStat_hasLaw_binomial_of_odd {Ω : Type*} [MeasurableSpace Ω]
    {n S : ℕ} (hOdd : Odd S) {G : Ω → Fin n → Fin S → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ G ω i) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ G ω i))
    (hsym : ∀ i, P.map (fun ω ↦ -G ω i) = P.map (fun ω ↦ G ω i))
    (hpm : ∀ i, ∀ᵐ ω ∂P, ∀ s, G ω i s = 1 ∨ G ω i s = -1) :
    HasLaw (fun ω ↦ fstSuffStat (G ω)) Bin(n, ⟨1 / 2, by norm_num⟩) P := by
  let X : Ω → Fin n → ℝ := fun ω i ↦ rademacherSignStat (G ω i)
  have hX_indep : iIndepFun (fun i ω ↦ X ω i) P :=
    hindep.comp (fun _ ↦ rademacherSignStat) (fun _ ↦ measurable_rademacherSignStat)
  have hX_meas : ∀ i, Measurable (fun ω ↦ X ω i) :=
    fun i ↦ measurable_rademacherSignStat.comp (hmeas i)
  have hX_sym : ∀ i, P.map (fun ω ↦ -X ω i) = P.map (fun ω ↦ X ω i) := by
    intro i
    have hneg_meas : Measurable (fun ω ↦ -G ω i) :=
      Measurable.of_eval fun s ↦ ((measurable_pi_apply s).comp (hmeas i)).neg
    have hcomp1 : (fun ω ↦ -X ω i) = rademacherSignStat ∘ (fun ω ↦ -G ω i) := by
      ext ω
      simp [X]
    have hcomp2 : (fun ω ↦ X ω i) = rademacherSignStat ∘ (fun ω ↦ G ω i) := rfl
    rw [hcomp1, hcomp2, ← Measure.map_map measurable_rademacherSignStat hneg_meas, hsym i,
      Measure.map_map measurable_rademacherSignStat (hmeas i)]
  have hX_zero : ∀ i, ∀ᵐ ω ∂P, X ω i ≠ 0 := by
    intro i
    filter_upwards [hpm i] with ω hω
    exact rademacherSignStat_ne_zero_of_odd hOdd hω
  have heq : (fun ω ↦ fstSuffStat (G ω)) = fun ω ↦ ProbabilityTheory.signTestPlus (X ω) := by
    ext ω
    exact fstSuffStat_eq_signTestPlus (G ω)
  rw [heq]
  exact ProbabilityTheory.hasLaw_signTestPlus_binomial hX_indep hX_meas hX_sym hX_zero

/-- Exact marginal probability `P(t_r(G_i) > 0)` for a vector of `S` i.i.d. Rademacher signs:
`1 / 2` when `S` is odd, and `(1 - S.choose (S / 2) * (1 / 2) ^ S) / 2` when `S` is even. -/
def evenGridPosProb (S : ℕ) : ℝ :=
  if Odd S then 1 / 2 else (1 - (S.choose (S / 2) : ℝ) * (1 / 2 : ℝ) ^ S) / 2

/-- Definitional unfolding of `evenGridPosProb`. -/
lemma evenGridPosProb_def (S : ℕ) :
    evenGridPosProb S =
      if Odd S then 1 / 2 else (1 - (S.choose (S / 2) : ℝ) * (1 / 2 : ℝ) ^ S) / 2 :=
  rfl

/-- `evenGridPosProb S` lies in `[0, 1]` for every `S : ℕ`. -/
lemma evenGridPosProb_nonneg_and_le_one (S : ℕ) :
    0 ≤ evenGridPosProb S ∧ evenGridPosProb S ≤ 1 := by
  rw [evenGridPosProb_def]
  split_ifs with hOdd
  · constructor <;> norm_num
  · have hchoose_le : S.choose (S / 2) ≤ 2 ^ S := Nat.choose_le_two_pow S (S / 2)
    have hchoose_real : (S.choose (S / 2) : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hchoose_le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hprod_le : (S.choose (S / 2) : ℝ) * (1 / 2 : ℝ) ^ S ≤ 1 := by
      have hdiv : (S.choose (S / 2) : ℝ) / (2 : ℝ) ^ S ≤ 1 :=
        (div_le_one hpow_pos).mpr hchoose_real
      simpa [div_eq_mul_inv, one_div] using hdiv
    have hprod_nonneg : 0 ≤ (S.choose (S / 2) : ℝ) * (1 / 2 : ℝ) ^ S := by positivity
    constructor <;> linarith

private lemma rademacher_pi_ae_pm_one (S : ℕ) :
    ∀ᵐ g : Fin S → ℝ ∂(Measure.pi fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure),
      ∀ s : Fin S, g s = 1 ∨ g s = -1 := by
  rw [ae_all_iff]
  intro s
  have heval : HasLaw (Function.eval s) TauCeti.Probability.rademacherMeasure
      (Measure.pi fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure) :=
    (measurePreserving_eval (fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure) s).hasLaw
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure heval.map_eq

private lemma rademacher_pi_pos_prob_eq (S : ℕ) :
    (Measure.pi fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure).real
      {g : Fin S → ℝ | 0 < rademacherSignStat g} = evenGridPosProb S := by
  let μRad := TauCeti.Probability.rademacherMeasure
  let μS : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ μRad
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let A_pos : Set (Fin S → ℝ) := {g | 0 < rademacherSignStat g}
  let A_neg : Set (Fin S → ℝ) := {g | rademacherSignStat g < 0}
  let A_zero : Set (Fin S → ℝ) := {g | rademacherSignStat g = 0}
  have hA_pos : MeasurableSet A_pos :=
    measurableSet_lt measurable_const measurable_rademacherSignStat
  have hA_neg : MeasurableSet A_neg :=
    measurableSet_lt measurable_rademacherSignStat measurable_const
  have hA_zero : MeasurableSet A_zero :=
    measurableSet_eq_fun measurable_rademacherSignStat measurable_const
  have hneg_map : μS.map (fun g : Fin S → ℝ ↦ -g) = μS := by
    have hneg_eq : (fun g : Fin S → ℝ ↦ -g) = fun g s ↦ -g s := rfl
    dsimp only [μS]
    rw [hneg_eq, Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
    congr 1
    funext _
    exact TauCeti.Probability.rademacherMeasure_map_neg
  have hneg_meas : Measurable (fun g : Fin S → ℝ ↦ -g) :=
    Measurable.of_eval fun s ↦ (measurable_pi_apply s).neg
  have hpos_eq_neg : μS.real A_neg = μS.real A_pos := by
    have hpre : (fun g : Fin S → ℝ ↦ -g) ⁻¹' A_pos = A_neg := by
      ext g
      simp [A_pos, A_neg]
    calc
      μS.real A_neg = μS.real ((fun g : Fin S → ℝ ↦ -g) ⁻¹' A_pos) := by rw [hpre]
      _ = (μS.map (fun g : Fin S → ℝ ↦ -g)).real A_pos :=
          (map_measureReal_apply hneg_meas hA_pos).symm
      _ = μS.real A_pos := by rw [hneg_map]
  have hsum_one : μS.real A_neg + μS.real A_zero + μS.real A_pos = 1 := by
    have hdisj1 : Disjoint A_neg A_zero := by
      rw [Set.disjoint_left]
      intro g h1 h2
      simp only [A_neg, A_zero, Set.mem_ofPred_eq] at h1 h2
      linarith
    have hdisj2 : Disjoint (A_neg ∪ A_zero) A_pos := by
      rw [Set.disjoint_left]
      intro g h1 h2
      simp only [Set.mem_union, A_neg, A_zero, A_pos, Set.mem_ofPred_eq] at h1 h2
      rcases h1 with h1 | h1 <;> linarith
    have hunion : (A_neg ∪ A_zero) ∪ A_pos = Set.univ := by
      ext g
      simp only [Set.mem_union, A_neg, A_zero, A_pos, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy (rademacherSignStat g) 0 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← measureReal_union hdisj1 hA_zero, ← measureReal_union hdisj2 hA_pos, hunion]
    simp [measureReal_def]
  let K : (Fin S → ℝ) → ℕ := fun g ↦ #{s : Fin S | g s = 1}
  have hK_meas : Measurable K := by
    have heq : K = fun g : Fin S → ℝ ↦ ∑ s : Fin S, if g s = 1 then (1 : ℕ) else 0 := by
      ext g
      change #{s : Fin S | g s = 1} = _
      rw [Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum _ fun s _ ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply s) measurable_const)
        measurable_const measurable_const
  have hK_law : HasLaw K Bin(S, pHalf) μS := by
    let B : Fin S → (Fin S → ℝ) → ℕ := fun s g ↦ if g s = 1 then 1 else 0
    have hB_indep : iIndepFun B μS :=
      (iIndepFun_pi (μ := fun _ : Fin S ↦ μRad) (fun _ ↦ aemeasurable_id)).comp
        (fun _ (x : ℝ) ↦ if x = 1 then (1 : ℕ) else 0)
        (fun _ ↦ Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
          measurable_const measurable_const)
    have hB_law : ∀ s : Fin S, HasLaw (B s) Ber((1 : ℕ), 0, pHalf) μS := by
      intro s
      let E : Set (Fin S → ℝ) := {g | g s = 1}
      have hE : MeasurableSet E := measurableSet_eq_fun (measurable_pi_apply s) measurable_const
      have hE_real : μS.real E = 1 / 2 := by
        have hpre : E = (Function.eval s) ⁻¹' {1} := rfl
        have heval : HasLaw (Function.eval s) μRad μS :=
          (measurePreserving_eval (fun _ : Fin S ↦ μRad) s).hasLaw
        rw [hpre, ← map_measureReal_apply (measurable_pi_apply s) (measurableSet_singleton 1),
          heval.map_eq]
        simp [μRad, measureReal_def, TauCeti.Probability.rademacherMeasure_singleton]
      have hBer := hasLaw_indicator_one_bernoulliMeasure (P := μS) (M := ℕ) hE.nullMeasurableSet
      have hp_eq : (⟨μS.real E, by simp⟩ : unitInterval) = pHalf := Subtype.ext hE_real
      have hB_eq : E.indicator (1 : (Fin S → ℝ) → ℕ) = B s := by
        ext g
        by_cases hg : g s = 1 <;> simp [E, B, hg]
      rw [hp_eq, hB_eq] at hBer
      exact hBer
    have hsum : HasLaw (fun g : Fin S → ℝ ↦ ∑ s : Fin S, B s g) Bin(S, pHalf) μS := by
      simpa only [Fintype.card_fin] using
        TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hB_indep hB_law
    have hK_eq : (fun g : Fin S → ℝ ↦ ∑ s : Fin S, B s g) = K := by
      ext g
      dsimp only [K, B]
      rw [Finset.card_filter]
    rwa [hK_eq] at hsum
  have hzero_prob :
      μS.real A_zero = if Odd S then 0 else (S.choose (S / 2) : ℝ) * (1 / 2 : ℝ) ^ S := by
    split_ifs with hOdd
    · have hae : A_zero =ᵐ[μS] (∅ : Set (Fin S → ℝ)) := by
        filter_upwards [rademacher_pi_ae_pm_one S] with g hg
        simp only [A_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact rademacherSignStat_ne_zero_of_odd hOdd hg
      rw [measureReal_congr hae, measureReal_empty]
    · have hae : A_zero =ᵐ[μS] (K ⁻¹' {S / 2}) := by
        filter_upwards [rademacher_pi_ae_pm_one S] with g hg
        simp only [A_zero, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        rw [rademacherSignStat_eq_two_mul_count_sub hg]
        constructor
        · intro hzero
          have heq : 2 * K g = S := by
            have hcast : ((2 * K g : ℕ) : ℝ) = (S : ℝ) := by
              push_cast
              linarith
            exact Nat.cast_injective hcast
          omega
        · intro hk
          have heven : Even S := Nat.not_odd_iff_even.mp hOdd
          obtain ⟨m, rfl⟩ := heven
          have hm : K g = m := by omega
          change 2 * (K g : ℝ) - ((m + m : ℕ) : ℝ) = 0
          rw [hm]
          push_cast
          ring
      rw [measureReal_congr hae, ← map_measureReal_apply hK_meas (measurableSet_singleton (S / 2)),
        hK_law.map_eq, ProbabilityTheory.binomial_real_singleton]
      have hp_val : (pHalf : ℝ) = 1 / 2 := rfl
      have h1p_val : (1 - (pHalf : ℝ)) = 1 / 2 := by rw [hp_val]; norm_num
      rw [hp_val, h1p_val, mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self S 2)]
  rw [evenGridPosProb_def]
  by_cases hOdd : Odd S
  · simp only [hOdd, ↓reduceIte] at hzero_prob ⊢
    linarith
  · simp only [hOdd, ↓reduceIte] at hzero_prob ⊢
    linarith

private lemma hasLaw_pi_of_iIndepFun_prod {Ω : Type*} [MeasurableSpace Ω]
    {n S : ℕ} {G : Ω → Fin n → Fin S → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun (p : Fin n × Fin S) ω ↦ G ω p.1 p.2) P)
    (hlaw : ∀ i s, HasLaw (fun ω ↦ G ω i s) TauCeti.Probability.rademacherMeasure P) :
    HasLaw (fun ω i ↦ G ω i)
      (Measure.pi fun _ : Fin n ↦
        Measure.pi fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure)
      P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μRad := TauCeti.Probability.rademacherMeasure
  let μS : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ μRad
  have hG_aemeas : AEMeasurable (fun ω (i : Fin n) ↦ G ω i) P :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun s ↦ (hlaw i s).aemeasurable
  refine ⟨hG_aemeas, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi)
    (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦ μRad.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose B hB hsB using hs
  have hB_meas : ∀ i k, MeasurableSet (B i k) := fun i k ↦ hB i k (Set.mem_univ k)
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ by
    rw [← hsB i]
    exact MeasurableSet.univ_pi (hB_meas i)
  have hpre : (fun ω (i : Fin n) ↦ G ω i) ⁻¹' (Set.univ.pi s) =
      ⋂ p : Fin n × Fin S, (fun ω ↦ G ω p.1 p.2) ⁻¹' (B p.1 p.2) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter,
      ← hsB]
    exact ⟨fun h p ↦ h p.1 p.2, fun h i k ↦ h (i, k)⟩
  rw [Measure.map_apply_of_aemeasurable hG_aemeas (.univ_pi hs_meas), hpre]
  have hindep_all := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) Finset.univ
    (sets := fun p : Fin n × Fin S ↦ B p.1 p.2) (fun p _ ↦ hB_meas p.1 p.2)
  simp only [Finset.mem_univ, Set.iInter_true] at hindep_all
  rw [hindep_all, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← hsB i, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Measure.map_apply_of_aemeasurable (hlaw i k).aemeasurable (hB_meas i k),
    (hlaw i k).map_eq]

private lemma fstSuffStat_hasLaw_pi (n S : ℕ) :
    HasLaw (fstSuffStat (n := n) (S := S))
      Bin(n, ⟨evenGridPosProb S, (evenGridPosProb_nonneg_and_le_one S).1,
        (evenGridPosProb_nonneg_and_le_one S).2⟩)
      (Measure.pi fun _ : Fin n ↦
        Measure.pi fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure) := by
  let μS : Measure (Fin S → ℝ) := Measure.pi fun _ : Fin S ↦ TauCeti.Probability.rademacherMeasure
  let P₀ : Measure (Fin n → Fin S → ℝ) := Measure.pi fun _ : Fin n ↦ μS
  let pS : unitInterval := ⟨evenGridPosProb S, (evenGridPosProb_nonneg_and_le_one S).1,
    (evenGridPosProb_nonneg_and_le_one S).2⟩
  let ind : (Fin S → ℝ) → ℕ := fun g ↦ if 0 < rademacherSignStat g then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_lt measurable_const measurable_rademacherSignStat)
      measurable_const measurable_const
  let B : Fin n → (Fin n → Fin S → ℝ) → ℕ := fun i g ↦ ind (g i)
  have hB_indep : iIndepFun B P₀ :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μS) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hB_law : ∀ i : Fin n, HasLaw (B i) Ber((1 : ℕ), 0, pS) P₀ := by
    intro i
    let E : Set (Fin n → Fin S → ℝ) := {g | 0 < rademacherSignStat (g i)}
    have hE : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_rademacherSignStat.comp (measurable_pi_apply i))
    have hE_real : P₀.real E = evenGridPosProb S := by
      have heval : HasLaw (Function.eval i) μS P₀ :=
        (measurePreserving_eval (fun _ : Fin n ↦ μS) i).hasLaw
      have hset : MeasurableSet {h : Fin S → ℝ | 0 < rademacherSignStat h} :=
        measurableSet_lt measurable_const measurable_rademacherSignStat
      have hpre : E = (Function.eval i) ⁻¹' {h : Fin S → ℝ | 0 < rademacherSignStat h} := rfl
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply i) hset, heval.map_eq]
      exact rademacher_pi_pos_prob_eq S
    have hBer := hasLaw_indicator_one_bernoulliMeasure (P := P₀) (M := ℕ) hE.nullMeasurableSet
    have hp_eq : (⟨P₀.real E, by simp⟩ : unitInterval) = pS := Subtype.ext hE_real
    have hB_eq : E.indicator (1 : (Fin n → Fin S → ℝ) → ℕ) = B i := by
      ext g
      by_cases hg : 0 < rademacherSignStat (g i) <;> simp [E, B, ind, hg]
    rw [hp_eq, hB_eq] at hBer
    exact hBer
  have hsum : HasLaw (fun g : Fin n → Fin S → ℝ ↦ ∑ i : Fin n, B i g) Bin(n, pS) P₀ := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hB_indep hB_law
  have heq : (fun g : Fin n → Fin S → ℝ ↦ ∑ i : Fin n, B i g) = fstSuffStat (n := n) (S := S) := by
    ext g
    rw [fstSuffStat_def, Finset.card_filter]
  rwa [heq] at hsum

/-- Exact binomial null distribution of `fstSuffStat` for arbitrary grid size `S : ℕ` (both odd
and even) when all grid signs `G ω i s` are i.i.d. `TauCeti.Probability.rademacherMeasure`. -/
theorem fstSuffStat_hasLaw_binomial_general {Ω : Type*} [MeasurableSpace Ω]
    {n S : ℕ} {G : Ω → Fin n → Fin S → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun (p : Fin n × Fin S) ω ↦ G ω p.1 p.2) P)
    (hlaw : ∀ i s, HasLaw (fun ω ↦ G ω i s) TauCeti.Probability.rademacherMeasure P) :
    HasLaw (fun ω ↦ fstSuffStat (G ω))
      Bin(n, ⟨evenGridPosProb S, (evenGridPosProb_nonneg_and_le_one S).1,
        (evenGridPosProb_nonneg_and_le_one S).2⟩) P :=
  (fstSuffStat_hasLaw_pi n S).comp (hasLaw_pi_of_iIndepFun_prod hindep hlaw)

/-- Even-grid counterexample (`n = 1`, `S = 2`): under i.i.d. Rademacher grid signs,
`P.real {ω | fstSuffStat (G ω) = 1} = 1 / 4`, so `fstSuffStat (G ω)` does not follow
`Bin(1, 1 / 2)`. -/
theorem fstSuffStat_not_binomial_half_even_counterexample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → Fin 1 → Fin 2 → ℝ}
    (hindep : iIndepFun (fun (p : Fin 1 × Fin 2) ω ↦ G ω p.1 p.2) P)
    (hlaw : ∀ i s, HasLaw (fun ω ↦ G ω i s) TauCeti.Probability.rademacherMeasure P) :
    P.real {ω | fstSuffStat (G ω) = 1} = 1 / 4 ∧
      ¬ HasLaw (fun ω ↦ fstSuffStat (G ω)) Bin(1, ⟨1 / 2, by norm_num⟩) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p₂ : unitInterval := ⟨evenGridPosProb 2, (evenGridPosProb_nonneg_and_le_one 2).1,
    (evenGridPosProb_nonneg_and_le_one 2).2⟩
  have hp₂_val : (p₂ : ℝ) = 1 / 4 := by
    change evenGridPosProb 2 = 1 / 4
    rw [evenGridPosProb_def]
    have hnot : ¬ Odd 2 := by decide
    simp only [hnot, ↓reduceIte]
    norm_num
  have hgen := fstSuffStat_hasLaw_binomial_general hindep hlaw
  have hG_aemeas : AEMeasurable (fun ω ↦ fstSuffStat (G ω)) P := hgen.aemeasurable
  have hprob : P.real {ω | fstSuffStat (G ω) = 1} = 1 / 4 := by
    have hpre : {ω | fstSuffStat (G ω) = 1} = (fun ω ↦ fstSuffStat (G ω)) ⁻¹' {1} := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hG_aemeas (measurableSet_singleton 1),
      hgen.map_eq, ProbabilityTheory.binomial_real_self]
    change (p₂ : ℝ) ^ 1 = 1 / 4
    rw [hp₂_val]
    norm_num
  refine ⟨hprob, fun hhalf ↦ ?_⟩
  have hprob_half : P.real {ω | fstSuffStat (G ω) = 1} = 1 / 2 := by
    have hpre : {ω | fstSuffStat (G ω) = 1} = (fun ω ↦ fstSuffStat (G ω)) ⁻¹' {1} := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hG_aemeas (measurableSet_singleton 1),
      hhalf.map_eq, ProbabilityTheory.binomial_real_self]
    norm_num
  linarith

/-- Integral-based univariate difference score `t_n[d_i] = ∫ s in a..b, d_i(s)`. -/
def integralDiffStat (a b : ℝ) (d : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, d s

/-- Definitional unfolding of `integralDiffStat`. -/
lemma integralDiffStat_def (a b : ℝ) (d : ℝ → ℝ) :
    integralDiffStat a b d = ∫ s in a..b, d s :=
  rfl

/-- Evaluation of `integralDiffStat` at `(a, b, d)`. -/
@[simp]
lemma integralDiffStat_apply (a b : ℝ) (d : ℝ → ℝ) :
    integralDiffStat a b d = ∫ s in a..b, d s :=
  rfl

/-- Negating the difference curve negates `integralDiffStat`. -/
lemma integralDiffStat_neg (a b : ℝ) (d : ℝ → ℝ) :
    integralDiffStat a b (-d) = -integralDiffStat a b d := by
  rw [integralDiffStat_def, integralDiffStat_def]
  exact intervalIntegral.integral_neg

/-- Composite trapezoidal approximation of `∫ d` on a finite grid `grid : Fin (m + 1) → ℝ`. -/
def trapezoidalDiffStat {m : ℕ} (d : ℝ → ℝ) (grid : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, ((grid k.succ - grid k.castSucc) / 2) * (d (grid k.castSucc) + d (grid k.succ))

/-- Definitional unfolding of `trapezoidalDiffStat`. -/
lemma trapezoidalDiffStat_def {m : ℕ} (d : ℝ → ℝ) (grid : Fin (m + 1) → ℝ) :
    trapezoidalDiffStat d grid =
      ∑ k : Fin m,
        ((grid k.succ - grid k.castSucc) / 2) * (d (grid k.castSucc) + d (grid k.succ)) :=
  rfl

/-- `trapezoidalDiffStat` vanishes when `m = 0`. -/
@[simp]
lemma trapezoidalDiffStat_zero (d : ℝ → ℝ) (grid : Fin 1 → ℝ) :
    trapezoidalDiffStat d grid = 0 := by
  simp [trapezoidalDiffStat_def]

/-- Negating the difference curve negates `trapezoidalDiffStat`. -/
@[simp]
lemma trapezoidalDiffStat_neg {m : ℕ} (d : ℝ → ℝ) (grid : Fin (m + 1) → ℝ) :
    trapezoidalDiffStat (-d) grid = -trapezoidalDiffStat d grid := by
  rw [trapezoidalDiffStat_def, trapezoidalDiffStat_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- `d ↦ trapezoidalDiffStat d grid` is Borel measurable on `ℝ → ℝ`. -/
theorem measurable_trapezoidalDiffStat {m : ℕ} (grid : Fin (m + 1) → ℝ) :
    Measurable (fun d : ℝ → ℝ ↦ trapezoidalDiffStat d grid) := by
  have heq : (fun d : ℝ → ℝ ↦ trapezoidalDiffStat d grid) =
      fun d ↦ ∑ k : Fin m,
        ((grid k.succ - grid k.castSucc) / 2) * (d (grid k.castSucc) + d (grid k.succ)) := rfl
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply (grid k.castSucc)).add (measurable_pi_apply (grid k.succ))).const_mul _

/-- On a uniform grid `grid k = a + k * (b - a) / N` (`N ≥ 1`), `trapezoidalDiffStat` coincides
with Mathlib's `trapezoidal_integral d N a b`. -/
theorem trapezoidalDiffStat_uniformGrid_eq {N : ℕ} (hN : 1 ≤ N) (d : ℝ → ℝ) (a b : ℝ) :
    trapezoidalDiffStat d (fun k : Fin (N + 1) ↦ a + (k : ℝ) * (b - a) / (N : ℝ)) =
      trapezoidal_integral d N a b := by
  have hN_pos : 0 < N := Nat.succ_le_iff.mp hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let h : ℝ := (b - a) / (N : ℝ)
  have hb : b = a + (N : ℝ) * h := by
    dsimp only [h]
    field_simp
    ring
  rw [trapezoidalDiffStat_def]
  have hterm : ∀ k : Fin N,
      (((a + ((k.succ : Fin (N + 1)) : ℝ) * (b - a) / (N : ℝ)) -
          (a + ((k.castSucc : Fin (N + 1)) : ℝ) * (b - a) / (N : ℝ))) / 2) *
        (d (a + ((k.castSucc : Fin (N + 1)) : ℝ) * (b - a) / (N : ℝ)) +
          d (a + ((k.succ : Fin (N + 1)) : ℝ) * (b - a) / (N : ℝ))) =
        trapezoidal_integral d 1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) := by
    intro k
    rw [trapezoidal_integral_one]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, h, mul_div_assoc]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ trapezoidal_integral d 1 (a + (k : ℝ) * h)
    (a + ((k : ℝ) + 1) * h)) N, sum_trapezoidal_integral_adjacent_intervals hN_pos, ← hb]

/-- Integral-based functional sign test statistic `U_n^+ = ∑_{i=1}^n 1[score(d_i) > 0]`. -/
def fstIntStat {n : ℕ} (scores : Fin n → ℝ) : ℕ :=
  #{i : Fin n | 0 < scores i}

/-- Definitional unfolding of `fstIntStat`. -/
lemma fstIntStat_def {n : ℕ} (scores : Fin n → ℝ) :
    fstIntStat scores = #{i : Fin n | 0 < scores i} :=
  rfl

/-- `fstIntStat` coincides with `ProbabilityTheory.signTestPlus`. -/
lemma fstIntStat_eq_signTestPlus {n : ℕ} (scores : Fin n → ℝ) :
    fstIntStat scores = ProbabilityTheory.signTestPlus scores := by
  rw [fstIntStat_def, ProbabilityTheory.signTestPlus_def]

/-- `fstIntStat` is Borel measurable from `Fin n → ℝ` to `ℕ`. -/
theorem measurable_fstIntStat {n : ℕ} :
    Measurable (fstIntStat (n := n)) := by
  have heq : (fstIntStat (n := n)) =
      fun scores : Fin n → ℝ ↦ ProbabilityTheory.signTestPlus scores :=
    funext fstIntStat_eq_signTestPlus
  rw [heq]
  exact ProbabilityTheory.measurable_signTestPlus

/-- Exact `Bin(n, 1 / 2)` null distribution of `fstIntStat` for any independent,
reflection-symmetric, almost-surely nonzero subject-level score functional `score`. -/
theorem fstIntStat_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : Ω → Fin n → (ℝ → ℝ)} {score : (ℝ → ℝ) → ℝ} {P : Measure Ω}
    (hindep : iIndepFun (fun i ω ↦ score (D ω i)) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ score (D ω i)))
    (hsym : ∀ i, P.map (fun ω ↦ -score (D ω i)) = P.map (fun ω ↦ score (D ω i)))
    (hzero : ∀ i, ∀ᵐ ω ∂P, score (D ω i) ≠ 0) :
    HasLaw (fun ω ↦ fstIntStat (fun i ↦ score (D ω i))) Bin(n, ⟨1 / 2, by norm_num⟩) P := by
  have heq : (fun ω ↦ fstIntStat (fun i ↦ score (D ω i))) =
      fun ω ↦ ProbabilityTheory.signTestPlus (fun i ↦ score (D ω i)) := by
    ext ω
    exact fstIntStat_eq_signTestPlus (fun i ↦ score (D ω i))
  rw [heq]
  exact ProbabilityTheory.hasLaw_signTestPlus_binomial hindep hmeas hsym hzero

/-- Specialization of `fstIntStat_hasLaw_binomial` to trapezoidal scores
`trapezoidalDiffStat · grid` for independent, reflection-symmetric random curves `D ω i` whose
trapezoidal scores are almost surely nonzero. -/
theorem fstIntStat_trapezoidal_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {D : Ω → Fin n → (ℝ → ℝ)} {P : Measure Ω} (grid : Fin (m + 1) → ℝ)
    (hindep : iIndepFun (fun i ω ↦ D ω i) P)
    (hmeas : ∀ i, Measurable (fun ω ↦ D ω i))
    (hsym : ∀ i, P.map (fun ω ↦ -D ω i) = P.map (fun ω ↦ D ω i))
    (hzero : ∀ i, ∀ᵐ ω ∂P, trapezoidalDiffStat (D ω i) grid ≠ 0) :
    HasLaw (fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (D ω i) grid))
      Bin(n, ⟨1 / 2, by norm_num⟩) P := by
  let score : (ℝ → ℝ) → ℝ := fun d ↦ trapezoidalDiffStat d grid
  have hscore_meas : Measurable score := measurable_trapezoidalDiffStat grid
  have hindep_s : iIndepFun (fun i ω ↦ score (D ω i)) P :=
    hindep.comp (fun _ ↦ score) (fun _ ↦ hscore_meas)
  have hmeas_s : ∀ i, Measurable (fun ω ↦ score (D ω i)) :=
    fun i ↦ hscore_meas.comp (hmeas i)
  have hsym_s : ∀ i, P.map (fun ω ↦ -score (D ω i)) = P.map (fun ω ↦ score (D ω i)) := by
    intro i
    have hneg_meas : Measurable (fun ω ↦ -D ω i) :=
      Measurable.of_eval fun s ↦ ((measurable_pi_apply s).comp (hmeas i)).neg
    have hcomp1 : (fun ω ↦ -score (D ω i)) = score ∘ (fun ω ↦ -D ω i) := by
      ext ω
      simp [score]
    have hcomp2 : (fun ω ↦ score (D ω i)) = score ∘ (fun ω ↦ D ω i) := rfl
    rw [hcomp1, hcomp2, ← Measure.map_map hscore_meas hneg_meas, hsym i,
      Measure.map_map hscore_meas (hmeas i)]
  exact fstIntStat_hasLaw_binomial hindep_s hmeas_s hsym_s hzero

/-- Non-degenerate stochastic witness for `fstIntStat_trapezoidal_hasLaw_binomial` on `n = 2`
subjects with random linear difference curves `D ω i s = ω i * (1 + s)` on `[0, 1]`. -/
theorem exists_trapezoidal_fstIntStat_witness :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let D : (Fin 2 → ℝ) → Fin 2 → (ℝ → ℝ) := fun ω i s ↦ ω i * (1 + s)
    let grid : Fin 2 → ℝ := ![0, 1]
    iIndepFun (fun i ω ↦ D ω i) P ∧
      (∀ i, Measurable (fun ω ↦ D ω i)) ∧
      (∀ i, P.map (fun ω ↦ -D ω i) = P.map (fun ω ↦ D ω i)) ∧
      (∀ i, ∀ᵐ ω ∂P, trapezoidalDiffStat (D ω i) grid ≠ 0) ∧
      HasLaw (fun ω ↦ fstIntStat (fun i ↦ trapezoidalDiffStat (D ω i) grid))
        Bin(2, ⟨1 / 2, by norm_num⟩) P := by
  dsimp only
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let D : (Fin 2 → ℝ) → Fin 2 → (ℝ → ℝ) := fun ω i s ↦ ω i * (1 + s)
  let grid : Fin 2 → ℝ := ![0, 1]
  have hmeas_D : ∀ i : Fin 2, Measurable (fun ω : Fin 2 → ℝ ↦ D ω i) := fun i ↦
    Measurable.of_eval fun s ↦ by
      have hi : Measurable (fun ω : Fin 2 → ℝ ↦ ω i) := measurable_pi_apply i
      exact hi.mul_const (1 + s)
  have hindep_D : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ D ω i) P :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ aemeasurable_id)).comp
      (fun _ (x : ℝ) (s : ℝ) ↦ x * (1 + s))
      (fun _ ↦ Measurable.of_eval fun s ↦ measurable_id.mul_const (1 + s))
  have hsym_D : ∀ i : Fin 2, P.map (fun ω ↦ -D ω i) = P.map (fun ω ↦ D ω i) := by
    intro i
    let φ : ℝ → (ℝ → ℝ) := fun x s ↦ x * (1 + s)
    have hφ : Measurable φ := Measurable.of_eval fun s ↦ measurable_id.mul_const (1 + s)
    have hi : Measurable (Function.eval i : (Fin 2 → ℝ) → ℝ) := measurable_pi_apply i
    have heval : P.map (Function.eval i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    have h1 : (fun ω : Fin 2 → ℝ ↦ -D ω i) = φ ∘ (Neg.neg ∘ Function.eval i) := by
      ext ω s
      simp [D, φ]
    have h2 : (fun ω : Fin 2 → ℝ ↦ D ω i) = φ ∘ Function.eval i := rfl
    rw [h1, h2, ← Measure.map_map hφ (measurable_neg.comp hi),
      ← Measure.map_map hφ hi, ← Measure.map_map measurable_neg hi,
      heval, TauCeti.Probability.rademacherMeasure_map_neg]
  have hzero_D : ∀ i : Fin 2, ∀ᵐ ω ∂P, trapezoidalDiffStat (D ω i) grid ≠ 0 := by
    intro i
    have heval : HasLaw (Function.eval i) TauCeti.Probability.rademacherMeasure P :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      heval.map_eq] with ω hω
    have hval : trapezoidalDiffStat (D ω i) grid = (3 / 2) * ω i := by
      rw [trapezoidalDiffStat_def, Fin.sum_univ_one]
      simp only [D, grid, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
    rw [hval]
    rcases hω with h | h <;> norm_num [h]
  exact ⟨hindep_D, hmeas_D, hsym_D, hzero_D,
    fstIntStat_trapezoidal_hasLaw_binomial grid hindep_D hmeas_D hsym_D hzero_D⟩

end FunctionalSignTests

end Papers.arxiv_2509_24170
