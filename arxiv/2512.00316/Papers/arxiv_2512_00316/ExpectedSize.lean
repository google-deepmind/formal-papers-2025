module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onrina Chandra, Min-ge Xie, "Finite-Sample
   Valid Rank Confidence Sets for a Broad Class of Statistical and Machine Learning Models",
   arXiv:2512.00316 (v2), https://arxiv.org/abs/2512.00316. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00316.Defs
public import Papers.arxiv_2512_00316.ExpectedSizeHelpers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Candidate Set Size Bounds

Formalization of the expected candidate rank set size bounds for `arXiv:2512.00316v2` under
standard Lean axioms.

## Source correspondence

- `\label{expectsize}` and `\label{eq:expected_size_bound_subg_sharp}` (`arXiv:2512.00316v2`,
  Section 2.3): `expectedSizeC4`, `expectedSizeC4Max`, `expectedSizeRate`, `expectedSizeCutoff`,
  `expectedSizeCutoffAppendix`, `expectedSizeCutoffAppendixMax`, `expectedSizeBoundRHS`,
  `expectedSizeBoundRHS_eq_sum_min`, `expectedSizeBoundRHS_eq_lt_add_ge`,
  `expectedSizeBoundRHS_eq_of_injective`, `pred_le_edgeColoring_complete`,
  `integral_card_candidateRankSet_eq_sum_prob`, `expected_card_candidateRankSet_cond_le`,
  `expected_card_candidateRankSet_le`.
- `\eqref{eq:two-term-bound}`,
  `\eqref{sum}`–`\eqref{final bound on prob}` (`arXiv:2512.00316v2`, Appendix):
  `sum_choose_le_mul_max_rpow`, `sum_choose_le_mul_rpow`,
  `card_powerset_filter_le_mul_max_rpow`, `card_powerset_filter_le_mul_rpow`,
  `prob_candidate_appendix_step_max_le`, `prob_candidate_appendix_step_le`,
  `expected_card_candidateRankSet_appendix_max_le`, `expected_card_candidateRankSet_appendix_le`.

## Formalization Notes

In `arXiv:2512.00316v2`, for small discordance budgets `0 < c < 2` the
factor `(c / 2 + 1) (c / 2)^{c / 2}` can be strictly below `1`, making `\tilde g_n < 0` at
`V = 1` (see `Counterexamples.lean`). We prove the exact `expectedSizeCutoff` bound for `2 ≤ c`
and `K - 1 ≤ w₀`, the restored `C₁ (c / 2)` cutoff bound `expectedSizeCutoffAppendix` for
`2 ≤ c`, and the clamped `expectedSizeCutoffAppendixMax` bound across all `0 < c`.
-/

open Finset MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2512_00316

/-! ### Cutoff constants, decay rate, and plausible/implausible RHS functional -/

section ExpectedSizeConstants

/-- Prefactor
`C_4 = (c / 2 + 1) (c / 2)^{c / 2} (1 + c + c^2 \exp(-\Delta_{\min}^2 / (8 \bar v^2)))`. -/
noncomputable def expectedSizeC4 (c Δmin : ℝ) (vBarSq : ℝ≥0) : ℝ :=
  (c / 2 + 1) * (c / 2) ^ (c / 2) * (1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))))

/-- Definitional expansion of `expectedSizeC4`. -/
lemma expectedSizeC4_def (c Δmin : ℝ) (vBarSq : ℝ≥0) :
    expectedSizeC4 c Δmin vBarSq = (c / 2 + 1) * (c / 2) ^ (c / 2) *
      (1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ)))) := by rfl

/-- `expectedSizeC4` is strictly positive for every `0 < c`. -/
lemma expectedSizeC4_pos {c : ℝ} (hc : 0 < c) (Δmin : ℝ) (vBarSq : ℝ≥0) :
    0 < expectedSizeC4 c Δmin vBarSq := by
  rw [expectedSizeC4_def]
  have h1 : 0 < c / 2 + 1 := by linarith
  have h2 : 0 < (c / 2) ^ (c / 2) := Real.rpow_pos_of_pos (by linarith) (c / 2)
  have hnn : 0 ≤ c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))) := by positivity
  have h3 : 0 < 1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))) := by linarith
  positivity

/-- Whenever `2 ≤ c`, `1 < expectedSizeC4 c Δmin vBarSq`. -/
lemma one_lt_expectedSizeC4 {c : ℝ} (hc : 2 ≤ c) (Δmin : ℝ) (vBarSq : ℝ≥0) :
    1 < expectedSizeC4 c Δmin vBarSq := by
  rw [expectedSizeC4_def]
  have h1 : 2 ≤ c / 2 + 1 := by linarith
  have h2 : 1 ≤ (c / 2) ^ (c / 2) := by
    simpa [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (x := c / 2) (by linarith) (by linarith : (0 : ℝ) ≤ c / 2)
  have h12 : 2 ≤ (c / 2 + 1) * (c / 2) ^ (c / 2) := by nlinarith
  have hnn : 0 ≤ c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))) := by positivity
  have h3 : 3 ≤ 1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))) := by linarith
  nlinarith

/-- Clamped prefactor replacing `(c / 2)^{c / 2}` by `(\max(c / 2, 1))^{c / 2}` so `1 < C_4`
holds across all `0 < c` (including `0 < c < 2`). -/
noncomputable def expectedSizeC4Max (c Δmin : ℝ) (vBarSq : ℝ≥0) : ℝ :=
  (c / 2 + 1) * (max (c / 2) 1) ^ (c / 2) *
    (1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))))

/-- Definitional expansion of `expectedSizeC4Max`. -/
lemma expectedSizeC4Max_def (c Δmin : ℝ) (vBarSq : ℝ≥0) :
    expectedSizeC4Max c Δmin vBarSq = (c / 2 + 1) * (max (c / 2) 1) ^ (c / 2) *
      (1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ)))) := by rfl

/-- When `2 ≤ c`, `expectedSizeC4Max` coincides with `expectedSizeC4`. -/
lemma expectedSizeC4Max_eq_expectedSizeC4 {c : ℝ} (hc : 2 ≤ c) (Δmin : ℝ) (vBarSq : ℝ≥0) :
    expectedSizeC4Max c Δmin vBarSq = expectedSizeC4 c Δmin vBarSq := by
  rw [expectedSizeC4Max_def, expectedSizeC4_def, max_eq_left (by linarith)]

/-- For every `0 < c`, `1 < expectedSizeC4Max c Δmin vBarSq`. -/
lemma one_lt_expectedSizeC4Max {c : ℝ} (hc : 0 < c) (Δmin : ℝ) (vBarSq : ℝ≥0) :
    1 < expectedSizeC4Max c Δmin vBarSq := by
  rw [expectedSizeC4Max_def]
  have h1 : 1 < c / 2 + 1 := by linarith
  have h2 : 1 ≤ (max (c / 2) 1) ^ (c / 2) := by
    simpa [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (le_max_right (c / 2) 1) (by linarith : (0 : ℝ) ≤ c / 2)
  have h12 : 1 < (c / 2 + 1) * (max (c / 2) 1) ^ (c / 2) := by nlinarith
  have hnn : 0 ≤ c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))) := by positivity
  have h3 : 1 < 1 + c + c ^ 2 * Real.exp (-Δmin ^ 2 / (8 * (vBarSq : ℝ))) := by linarith
  nlinarith

/-- Exponential decay rate `C_5 = \Delta_{\min}^2 K_{\mathrm{pairs}} / (w_0 \bar\tau^2)`. -/
noncomputable def expectedSizeRate (K w₀ : ℕ) (Δmin : ℝ) (τBarSq : ℝ≥0) : ℝ :=
  (Δmin ^ 2 * (pairCount K : ℝ)) / ((w₀ : ℝ) * (τBarSq : ℝ))

/-- Definitional expansion of `expectedSizeRate`. -/
lemma expectedSizeRate_def (K w₀ : ℕ) (Δmin : ℝ) (τBarSq : ℝ≥0) :
    expectedSizeRate K w₀ Δmin τBarSq =
      (Δmin ^ 2 * (pairCount K : ℝ)) / ((w₀ : ℝ) * (τBarSq : ℝ)) := by rfl

/-- `expectedSizeRate` is strictly positive for `2 ≤ K`, `1 ≤ w₀`, `0 < Δmin`, `0 < τBarSq`. -/
lemma expectedSizeRate_pos {K w₀ : ℕ} {Δmin : ℝ} {τBarSq : ℝ≥0}
    (hK : 2 ≤ K) (hw₀ : 1 ≤ w₀) (hΔ : 0 < Δmin) (hτ : 0 < τBarSq) :
    0 < expectedSizeRate K w₀ Δmin τBarSq := by
  rw [expectedSizeRate_def]
  have hp : (0 : ℝ) < (pairCount K : ℝ) := Nat.cast_pos.mpr (pairCount_pos hK)
  have hw : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr hw₀
  have hτ' : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  positivity

/-- Plausible-region normalized discordance cutoff
`\tilde g_n = (c / 2 + \log C_4 + \log |\mathcal V|) / C_5`. -/
noncomputable def expectedSizeCutoff (K V w₀ : ℕ) (c Δmin : ℝ) (vBarSq τBarSq : ℝ≥0) : ℝ :=
  (c / 2 + Real.log (expectedSizeC4 c Δmin vBarSq) + Real.log (V : ℝ)) /
    expectedSizeRate K w₀ Δmin τBarSq

/-- Definitional expansion of `expectedSizeCutoff`. -/
lemma expectedSizeCutoff_def (K V w₀ : ℕ) (c Δmin : ℝ) (vBarSq τBarSq : ℝ≥0) :
    expectedSizeCutoff K V w₀ c Δmin vBarSq τBarSq =
      (c / 2 + Real.log (expectedSizeC4 c Δmin vBarSq) + Real.log (V : ℝ)) /
        expectedSizeRate K w₀ Δmin τBarSq := by rfl

/-- `expectedSizeCutoff` is strictly positive for `2 ≤ c`, `1 ≤ V`, `2 ≤ K`, `1 ≤ w₀`,
`0 < Δmin`, and `0 < τBarSq`. -/
lemma expectedSizeCutoff_pos {K V w₀ : ℕ} {c Δmin : ℝ} {vBarSq τBarSq : ℝ≥0}
    (hc : 2 ≤ c) (hV : 1 ≤ V) (hK : 2 ≤ K) (hw₀ : 1 ≤ w₀) (hΔ : 0 < Δmin) (hτ : 0 < τBarSq) :
    0 < expectedSizeCutoff K V w₀ c Δmin vBarSq τBarSq := by
  rw [expectedSizeCutoff_def]
  have hlogC4 := Real.log_pos (one_lt_expectedSizeC4 hc Δmin vBarSq)
  have hlogV : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  exact div_pos (by linarith) (expectedSizeRate_pos hK hw₀ hΔ hτ)

/-- Scaled plausible-region cutoff weighting `c / 2` by
`C_1 = \Delta_{\min}^2 / (2 w_0 \bar\tau^2)`. -/
noncomputable def expectedSizeCutoffAppendix (K V w₀ : ℕ) (c Δmin : ℝ)
    (vBarSq τBarSq : ℝ≥0) : ℝ :=
  ((Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (c / 2) +
    Real.log (expectedSizeC4 c Δmin vBarSq) + Real.log (V : ℝ)) /
    expectedSizeRate K w₀ Δmin τBarSq

/-- Definitional expansion of `expectedSizeCutoffAppendix`. -/
lemma expectedSizeCutoffAppendix_def (K V w₀ : ℕ) (c Δmin : ℝ) (vBarSq τBarSq : ℝ≥0) :
    expectedSizeCutoffAppendix K V w₀ c Δmin vBarSq τBarSq =
      ((Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (c / 2) +
        Real.log (expectedSizeC4 c Δmin vBarSq) + Real.log (V : ℝ)) /
        expectedSizeRate K w₀ Δmin τBarSq := by rfl

/-- Scaled plausible-region cutoff pairing `expectedSizeC4Max` with `C_1 (c / 2)` for all
`0 < c`. -/
noncomputable def expectedSizeCutoffAppendixMax (K V w₀ : ℕ) (c Δmin : ℝ)
    (vBarSq τBarSq : ℝ≥0) : ℝ :=
  ((Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (c / 2) +
    Real.log (expectedSizeC4Max c Δmin vBarSq) + Real.log (V : ℝ)) /
    expectedSizeRate K w₀ Δmin τBarSq

/-- Definitional expansion of `expectedSizeCutoffAppendixMax`. -/
lemma expectedSizeCutoffAppendixMax_def (K V w₀ : ℕ) (c Δmin : ℝ) (vBarSq τBarSq : ℝ≥0) :
    expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq =
      ((Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (c / 2) +
        Real.log (expectedSizeC4Max c Δmin vBarSq) + Real.log (V : ℝ)) /
        expectedSizeRate K w₀ Δmin τBarSq := by rfl

/-- For `2 ≤ c`, the clamped scaled cutoff agrees with the un-clamped scaled cutoff. -/
lemma expectedSizeCutoffAppendixMax_eq_expectedSizeCutoffAppendix {K V w₀ : ℕ} {c Δmin : ℝ}
    {vBarSq τBarSq : ℝ≥0} (hc : 2 ≤ c) :
    expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq =
      expectedSizeCutoffAppendix K V w₀ c Δmin vBarSq τBarSq := by
  rw [expectedSizeCutoffAppendixMax_def, expectedSizeCutoffAppendix_def,
    expectedSizeC4Max_eq_expectedSizeC4 hc]

/-- Strict positivity of the clamped scaled cutoff for all `0 < c`, `1 ≤ V`, `2 ≤ K`, `1 ≤ w₀`,
`0 < Δmin`, and `0 < τBarSq`. -/
lemma expectedSizeCutoffAppendixMax_pos {K V w₀ : ℕ} {c Δmin : ℝ} {vBarSq τBarSq : ℝ≥0}
    (hc : 0 < c) (hV : 1 ≤ V) (hK : 2 ≤ K) (hw₀ : 1 ≤ w₀) (hΔ : 0 < Δmin) (hτ : 0 < τBarSq) :
    0 < expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq := by
  rw [expectedSizeCutoffAppendixMax_def]
  have hw : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr hw₀
  have hτ' : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  have hterm1 : 0 < (Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (c / 2) :=
    mul_pos (by positivity) (by linarith)
  have hlogC4 := Real.log_pos (one_lt_expectedSizeC4Max hc Δmin vBarSq)
  have hlogV : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  exact div_pos (by linarith) (expectedSizeRate_pos hK hw₀ hΔ hτ)

/-- Strict positivity of the scaled cutoff for `2 ≤ c`, `1 ≤ V`, `2 ≤ K`, `1 ≤ w₀`, `0 < Δmin`,
and `0 < τBarSq`. -/
lemma expectedSizeCutoffAppendix_pos {K V w₀ : ℕ} {c Δmin : ℝ} {vBarSq τBarSq : ℝ≥0}
    (hc : 2 ≤ c) (hV : 1 ≤ V) (hK : 2 ≤ K) (hw₀ : 1 ≤ w₀) (hΔ : 0 < Δmin) (hτ : 0 < τBarSq) :
    0 < expectedSizeCutoffAppendix K V w₀ c Δmin vBarSq τBarSq := by
  rw [← expectedSizeCutoffAppendixMax_eq_expectedSizeCutoffAppendix hc]
  exact expectedSizeCutoffAppendixMax_pos (by linarith) hV hK hw₀ hΔ hτ

/-- Plausible-plus-implausible expected candidate size upper-bound functional, splitting
`rankPermFinset K` into `g(R) ≤ gtilde` and `gtilde < g(R)`. -/
noncomputable def expectedSizeBoundRHS {D : Type*} (K : ℕ) (θhat : D → Fin K → ℝ)
    (d : D) (rate gtilde : ℝ) : ℝ :=
  (#(@Finset.filter (Fin K → ℕ) (fun R ↦ normalizedDiscordance θhat d R ≤ gtilde)
      (Classical.decPred _) (rankPermFinset K)) : ℝ) +
    ∑ R ∈ @Finset.filter (Fin K → ℕ) (fun R ↦ gtilde < normalizedDiscordance θhat d R)
      (Classical.decPred _) (rankPermFinset K),
      Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))

/-- Definitional expansion of `expectedSizeBoundRHS`. -/
lemma expectedSizeBoundRHS_def {D : Type*} (K : ℕ) (θhat : D → Fin K → ℝ)
    (d : D) (rate gtilde : ℝ)
    [DecidablePred fun R : Fin K → ℕ ↦ normalizedDiscordance θhat d R ≤ gtilde]
    [DecidablePred fun R : Fin K → ℕ ↦ gtilde < normalizedDiscordance θhat d R] :
    expectedSizeBoundRHS K θhat d rate gtilde =
      (#((rankPermFinset K).filter fun R ↦ normalizedDiscordance θhat d R ≤ gtilde) : ℝ) +
        ∑ R ∈ (rankPermFinset K).filter (fun R ↦ gtilde < normalizedDiscordance θhat d R),
          Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde)) := by
  have hflt : ∀ (p : (Fin K → ℕ) → Prop) [DecidablePred p],
      @Finset.filter _ p (Classical.decPred _) (rankPermFinset K) =
        (rankPermFinset K).filter p := fun p _ ↦
    congrArg (fun i ↦ @Finset.filter _ _ i (rankPermFinset K))
      (funext fun _ ↦ Subsingleton.elim _ _)
  dsimp only [expectedSizeBoundRHS]
  rw [hflt, hflt]

/-- Exact identity between `expectedSizeBoundRHS` and the clamped exponential sum over
`rankPermFinset K` when `0 ≤ rate`. -/
lemma expectedSizeBoundRHS_eq_sum_min {D : Type*} (K : ℕ) (θhat : D → Fin K → ℝ)
    (d : D) {rate : ℝ} (hrate : 0 ≤ rate) (gtilde : ℝ) :
    expectedSizeBoundRHS K θhat d rate gtilde =
      ∑ R ∈ rankPermFinset K,
        min (Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))) 1 := by
  classical
  rw [expectedSizeBoundRHS_def]
  let A := (rankPermFinset K).filter fun R ↦ normalizedDiscordance θhat d R ≤ gtilde
  let B := (rankPermFinset K).filter fun R ↦ gtilde < normalizedDiscordance θhat d R
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦
    not_lt_of_ge (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hunion : A ∪ B = rankPermFinset K := by
    ext R; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hR ↦
      (le_or_gt (normalizedDiscordance θhat d R) gtilde).imp (⟨hR, ·⟩) (⟨hR, ·⟩)⟩
  have hsumA :
      ∑ R ∈ A, min (Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))) 1 =
        (#A : ℝ) := by
    calc ∑ R ∈ A, min (Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))) 1
      _ = ∑ _R ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun R hR ↦ by
            have hle := (Finset.mem_filter.mp hR).2
            exact min_eq_right (Real.one_le_exp (by nlinarith))
      _ = (#A : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsumB :
      ∑ R ∈ B, min (Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))) 1 =
        ∑ R ∈ B, Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde)) :=
    Finset.sum_congr rfl fun R hR ↦ by
      have hgt := (Finset.mem_filter.mp hR).2
      exact min_eq_left (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [← hsumA, ← hsumB, ← Finset.sum_union hdisj, hunion]

/-- Equivalence between splitting `expectedSizeBoundRHS` at `≤ gtilde` / `> gtilde` and at
`< gtilde` / `≥ gtilde`, since `exp(-rate * 0) = 1` at equality. -/
lemma expectedSizeBoundRHS_eq_lt_add_ge {D : Type*} (K : ℕ) (θhat : D → Fin K → ℝ)
    (d : D) (rate gtilde : ℝ)
    [DecidablePred fun R : Fin K → ℕ ↦ normalizedDiscordance θhat d R < gtilde]
    [DecidablePred fun R : Fin K → ℕ ↦ gtilde ≤ normalizedDiscordance θhat d R] :
    expectedSizeBoundRHS K θhat d rate gtilde =
      (#((rankPermFinset K).filter fun R ↦ normalizedDiscordance θhat d R < gtilde) : ℝ) +
        ∑ R ∈ (rankPermFinset K).filter (fun R ↦ gtilde ≤ normalizedDiscordance θhat d R),
          Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde)) := by
  classical
  rw [expectedSizeBoundRHS_def]
  let S_lt := (rankPermFinset K).filter fun R ↦ normalizedDiscordance θhat d R < gtilde
  let S_eq := (rankPermFinset K).filter fun R ↦ normalizedDiscordance θhat d R = gtilde
  let S_gt := (rankPermFinset K).filter fun R ↦ gtilde < normalizedDiscordance θhat d R
  have hle_eq : ((rankPermFinset K).filter fun R ↦ normalizedDiscordance θhat d R ≤ gtilde) =
      S_lt ∪ S_eq := by
    ext R; simp only [S_lt, S_eq, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hR, h⟩ ↦ h.lt_or_eq.imp (⟨hR, ·⟩) (⟨hR, ·⟩),
      fun h ↦ h.elim (fun ⟨hR, h⟩ ↦ ⟨hR, h.le⟩) (fun ⟨hR, h⟩ ↦ ⟨hR, h.le⟩)⟩
  have hge_eq : ((rankPermFinset K).filter fun R ↦ gtilde ≤ normalizedDiscordance θhat d R) =
      S_eq ∪ S_gt := by
    ext R; simp only [S_eq, S_gt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hR, h⟩ ↦ h.eq_or_lt.imp (fun he ↦ ⟨hR, he.symm⟩) (⟨hR, ·⟩),
      fun h ↦ h.elim (fun ⟨hR, he⟩ ↦ ⟨hR, he.symm.le⟩) (fun ⟨hR, h⟩ ↦ ⟨hR, h.le⟩)⟩
  have hdisj1 : Disjoint S_lt S_eq := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2
  have hdisj2 : Disjoint S_eq S_gt := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2.ne' (Finset.mem_filter.mp h1).2
  have hsum_eq :
      ∑ R ∈ S_eq, Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde)) =
        (#S_eq : ℝ) := by
    calc ∑ R ∈ S_eq, Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))
      _ = ∑ _R ∈ S_eq, (1 : ℝ) := Finset.sum_congr rfl fun R hR ↦ by
            rw [(Finset.mem_filter.mp hR).2, sub_self, mul_zero, Real.exp_zero]
      _ = (#S_eq : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hle_eq, hge_eq, Finset.card_union_of_disjoint hdisj1, Nat.cast_add,
    Finset.sum_union hdisj2, hsum_eq]
  ring

/-- For any injective `θ₀`, any `θhat d`, and `0 ≤ rate`, `expectedSizeBoundRHS` at `θ₀` is
at most `expectedSizeBoundRHS` at `θhat d` (since ties in `θhat d` can only decrease `g(R)`). -/
lemma expectedSizeBoundRHS_true_le {D : Type*} {K : ℕ} (θ₀ : Fin K → ℝ)
    (hinj : Function.Injective θ₀) (θhat : D → Fin K → ℝ) (d : D) {rate : ℝ} (hrate : 0 ≤ rate)
    (gtilde : ℝ) :
    expectedSizeBoundRHS K (fun _ : Unit ↦ θ₀) () rate gtilde ≤
      expectedSizeBoundRHS K θhat d rate gtilde := by
  obtain ⟨e, he_mem, he_le, _⟩ := exists_equiv_card_mismatchSet_le θ₀ hinj θhat d
  rw [expectedSizeBoundRHS_eq_sum_min K _ () hrate gtilde,
    expectedSizeBoundRHS_eq_sum_min K θhat d hrate gtilde]
  have hreidx :
      ∑ R ∈ rankPermFinset K,
        min (Real.exp (-rate * (normalizedDiscordance θhat d R - gtilde))) 1 =
      ∑ R ∈ rankPermFinset K,
        min (Real.exp (-rate * (normalizedDiscordance θhat d (e R) - gtilde))) 1 :=
    (Finset.sum_bij (fun R _ ↦ e R) (fun R hR ↦ (he_mem R).mpr hR)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun R hR ↦ ⟨e.symm R, (he_mem (e.symm R)).mp (by simpa using hR), by simp⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hreidx]
  refine Finset.sum_le_sum fun R _ ↦ min_le_min_right 1 (Real.exp_le_exp.mpr ?_)
  have hinv_eq : mismatchSet (fun _ : Unit ↦ θ₀) () R = inversionSet θ₀ R := by
    ext p; simp [mem_mismatchSet_iff, mem_inversionSet_iff]
  have hg_le : normalizedDiscordance θhat d (e R) ≤
      normalizedDiscordance (fun _ : Unit ↦ θ₀) () R := by
    rw [normalizedDiscordance_def, normalizedDiscordance_def, hinv_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast he_le R) (by positivity)
  nlinarith

/-- Whenever two score vectors are both injective, `expectedSizeBoundRHS` takes the exact same
value on both by permutation symmetry of `rankPermFinset K`. -/
lemma expectedSizeBoundRHS_eq_of_injective {D₁ D₂ : Type*} {K : ℕ}
    (θhat₁ : D₁ → Fin K → ℝ) (d₁ : D₁) (hinj₁ : Function.Injective (θhat₁ d₁))
    (θhat₂ : D₂ → Fin K → ℝ) (d₂ : D₂) (hinj₂ : Function.Injective (θhat₂ d₂))
    (rate gtilde : ℝ) :
    expectedSizeBoundRHS K θhat₁ d₁ rate gtilde =
      expectedSizeBoundRHS K θhat₂ d₂ rate gtilde := by
  classical
  obtain ⟨e, he_mem, _, he_eq⟩ := exists_equiv_card_mismatchSet_le (θhat₁ d₁) hinj₁ θhat₂ d₂
  have hnorm : ∀ R, normalizedDiscordance θhat₂ d₂ (e R) = normalizedDiscordance θhat₁ d₁ R :=
    fun R ↦ by
      have hinv : inversionSet (θhat₁ d₁) R = mismatchSet θhat₁ d₁ R := by
        ext p; simp [mem_inversionSet_iff, mem_mismatchSet_iff]
      rw [normalizedDiscordance_def, normalizedDiscordance_def, he_eq hinj₂ R, hinv]
  rw [expectedSizeBoundRHS_def, expectedSizeBoundRHS_def]
  congr 1
  · congr 1
    refine Finset.card_bij (fun R _ ↦ e R) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro R hR; rw [Finset.mem_filter] at hR ⊢
      exact ⟨(he_mem R).mpr hR.1, by rw [hnorm R]; exact hR.2⟩
    · intro R hR; rw [Finset.mem_filter] at hR
      refine ⟨e.symm R, Finset.mem_filter.mpr ⟨(he_mem (e.symm R)).mp (by simpa using hR.1), ?_⟩,
        by simp⟩
      have h := hnorm (e.symm R); simp only [Equiv.apply_symm_apply] at h; linarith [hR.2]
  · refine Finset.sum_bij (fun R _ ↦ e R) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      (fun R _ ↦ by rw [hnorm R])
    · intro R hR; rw [Finset.mem_filter] at hR ⊢
      exact ⟨(he_mem R).mpr hR.1, by rw [hnorm R]; exact hR.2⟩
    · intro R hR; rw [Finset.mem_filter] at hR
      refine ⟨e.symm R, Finset.mem_filter.mpr ⟨(he_mem (e.symm R)).mp (by simpa using hR.1), ?_⟩,
        by simp⟩
      have h := hnorm (e.symm R); simp only [Equiv.apply_symm_apply] at h; linarith [hR.2]

end ExpectedSizeConstants

/-! ### Complete ordered-pair graph edge-coloring bounds -/

section CompleteOrderedGraphColoring

/-- Complete finset `\mathcal J = \{(i, j) \in \mathrm{Fin}\,K \times \mathrm{Fin}\,K : i < j\}`
of strictly ordered population index pairs. -/
def orderedPairFinset (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2

/-- Definitional expansion of `orderedPairFinset`. -/
lemma orderedPairFinset_def (K : ℕ) :
    orderedPairFinset K = Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2 := by rfl

/-- Membership characterization for `orderedPairFinset`. -/
@[simp, grind =]
lemma mem_orderedPairFinset_iff {K : ℕ} {p : Fin K × Fin K} :
    p ∈ orderedPairFinset K ↔ p.1 < p.2 := by simp [orderedPairFinset_def]

/-- `orderedPairFinset K` is an ordered edge set. -/
lemma isOrderedEdgeSet_orderedPairFinset (K : ℕ) :
    IsOrderedEdgeSet (orderedPairFinset K) :=
  isOrderedEdgeSet_iff.mpr fun _ hp ↦ mem_orderedPairFinset_iff.mp hp

/-- Every ordered edge set on `Fin K` is a subset of `orderedPairFinset K`. -/
lemma subset_orderedPairFinset_of_isOrderedEdgeSet {K : ℕ} {S : Finset (Fin K × Fin K)}
    (hS : IsOrderedEdgeSet S) : S ⊆ orderedPairFinset K :=
  fun p hp ↦ mem_orderedPairFinset_iff.mpr ((isOrderedEdgeSet_iff.mp hS) p hp)

/-- By Vizing's theorem, for `1 ≤ K`, `orderedPairFinset K` partitions into `w₀` pairwise disjoint
matchings with `1 ≤ w₀ ≤ K`. -/
lemma exists_orderedPairFinset_matching_partition {K : ℕ} (hK : 1 ≤ K) :
    ∃ w₀ : ℕ, 1 ≤ w₀ ∧ w₀ ≤ K ∧ ∃ M : Fin w₀ → Finset (Fin K × Fin K),
      (∀ l, IsPairMatching (M l)) ∧ (∀ l, M l ⊆ orderedPairFinset K) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂)) ∧
      Finset.univ.biUnion M = orderedPairFinset K :=
  exists_matching_partition_of_orderedEdges hK (isOrderedEdgeSet_orderedPairFinset K)

/-- Universal lower bound `K - 1 ≤ w₀` on any `w₀`-matching cover/partition of the complete
ordered-pair graph `orderedPairFinset K` (`2 ≤ K`), proved by counting the `K - 1` edges incident
to vertex `0`. -/
lemma pred_le_edgeColoring_complete {K w₀ : ℕ} (hK : 2 ≤ K)
    (M : Fin w₀ → Finset (Fin K × Fin K)) (hM : ∀ l, IsPairMatching (M l))
    (hcov : orderedPairFinset K ⊆ Finset.univ.biUnion M) :
    K - 1 ≤ w₀ := by
  classical
  let v₀ : Fin K := ⟨0, by omega⟩
  let E₀ : Finset (Fin K × Fin K) := (Finset.univ.erase v₀).image fun j ↦ (v₀, j)
  have hE₀_card : #E₀ = K - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  have hE₀_sub : E₀ ⊆ Finset.univ.biUnion fun l ↦ E₀ ∩ M l := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hj_ne : j ≠ v₀ := (Finset.mem_erase.mp hj).1
    have hlt : v₀ < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj_ne (Fin.ext h))
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp
      (hcov ((mem_orderedPairFinset_iff (p := (v₀, j))).mpr hlt))
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_inter.mpr ⟨hp, hl⟩⟩
  have hle_one : ∀ l : Fin w₀, #(E₀ ∩ M l) ≤ 1 := fun l ↦ by
    rw [Finset.card_le_one_iff]; intro p q hp hq
    obtain ⟨hpE, hpM⟩ := Finset.mem_inter.mp hp; obtain ⟨hqE, hqM⟩ := Finset.mem_inter.mp hq
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hpE; obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hqE
    by_contra hne
    exact ((isPairMatching_iff.mp (hM l)).2 (v₀, j₁) hpM (v₀, j₂) hqM hne).1 rfl
  calc K - 1 = #E₀ := hE₀_card.symm
    _ ≤ #(Finset.univ.biUnion fun l ↦ E₀ ∩ M l) := Finset.card_le_card hE₀_sub
    _ ≤ ∑ l : Fin w₀, #(E₀ ∩ M l) := Finset.card_biUnion_le
    _ ≤ ∑ _l : Fin w₀, 1 := Finset.sum_le_sum fun l _ ↦ hle_one l
    _ = w₀ := by simp

end CompleteOrderedGraphColoring

/-! ### Measurability, integrability, and expected candidate-set size decomposition -/

section MeasurabilityAndDecomposition

private def allRankFinset (K : ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset fun _ : Fin K ↦ Finset.Icc 1 K

private lemma candidateRankSet_subset_allRankFinset {D U : Type*} {K V : ℕ}
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (c : ℝ) (d : D) (v : Fin V → U) :
    candidateRankSet H θhat c d v ⊆ allRankFinset K := fun R hR ↦ by
  obtain ⟨b, rfl, _⟩ := mem_candidateRankSet_iff.mp hR
  exact Fintype.mem_piFinset.mpr fun k ↦
    Finset.mem_Icc.mpr ⟨one_le_rankValue (H d (v b)) k, rankValue_le (H d (v b)) k⟩

/-- Deterministic cardinality bound `#(candidateRankSet H θhat c d v) ≤ V`. -/
lemma card_candidateRankSet_le {D U : Type*} {K V : ℕ}
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (c : ℝ) (d : D) (v : Fin V → U) :
    #(candidateRankSet H θhat c d v) ≤ V := by
  classical
  rw [candidateRankSet_def]
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

private lemma measurable_rankValue_comp {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {θ_fn : Ω → Fin K → ℝ} (hθ : Measurable θ_fn) (k : Fin K) :
    Measurable fun ω ↦ rankValue (θ_fn ω) k := by
  classical
  have heq : (fun ω ↦ rankValue (θ_fn ω) k) =
      fun ω ↦ 1 + ∑ i ∈ Finset.univ.erase k, if θ_fn ω i ≤ θ_fn ω k then 1 else 0 := by
    ext ω; rw [rankValue_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 2; ext i; simp [Finset.mem_erase, and_comm]
  rw [heq]
  exact measurable_const.add (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_le ((measurable_pi_apply i).comp hθ) ((measurable_pi_apply k).comp hθ))
    measurable_const measurable_const)

private lemma measurable_discordanceCount_real {Ω D : Type*} [MeasurableSpace Ω] {K : ℕ}
    {θhat : D → Fin K → ℝ} {d_fn : Ω → D} {θ_fn : Ω → Fin K → ℝ}
    (hθhat : Measurable fun ω ↦ θhat (d_fn ω)) (hθ : Measurable θ_fn) :
    Measurable fun ω ↦ (discordanceCount θhat (d_fn ω) (θ_fn ω) : ℝ) := by
  classical
  have heq : (fun ω ↦ (discordanceCount θhat (d_fn ω) (θ_fn ω) : ℝ)) =
      fun ω ↦ ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2),
        if (θhat (d_fn ω) p.1 - θhat (d_fn ω) p.2) * (θ_fn ω p.1 - θ_fn ω p.2) < 0
        then (1 : ℝ) else 0 := funext fun ω ↦ discordanceCount_eq_sum θhat (d_fn ω) (θ_fn ω)
  rw [heq]; refine Finset.measurable_sum _ fun p _ ↦ ?_
  have hprod := (((measurable_pi_apply p.1).comp hθhat).sub
    ((measurable_pi_apply p.2).comp hθhat)).mul
    (((measurable_pi_apply p.1).comp hθ).sub ((measurable_pi_apply p.2).comp hθ))
  exact Measurable.ite (measurableSet_lt hprod measurable_const) measurable_const measurable_const

/-- Measurability of `{ω | R ∈ candidateRankSet H θhat c (d_fn ω) (v_fn ω)}`. -/
lemma measurableSet_mem_candidateRankSet {Ω D U : Type*} [MeasurableSpace Ω] {K V : ℕ}
    {H : D → U → Fin K → ℝ} {θhat : D → Fin K → ℝ} {c : ℝ} {d_fn : Ω → D} {v_fn : Ω → Fin V → U}
    (hH : ∀ b : Fin V, Measurable fun ω ↦ H (d_fn ω) (v_fn ω b))
    (hθhat : Measurable fun ω ↦ θhat (d_fn ω)) (R : Fin K → ℕ) :
    MeasurableSet {ω | R ∈ candidateRankSet H θhat c (d_fn ω) (v_fn ω)} := by
  have hset : {ω | R ∈ candidateRankSet H θhat c (d_fn ω) (v_fn ω)} =
      ⋃ b : Fin V, (⋂ k : Fin K, {ω | rankValue (H (d_fn ω) (v_fn ω b)) k = R k}) ∩
        {ω | (discordanceCount θhat (d_fn ω) (H (d_fn ω) (v_fn ω b)) : ℝ) < c} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_candidateRankSet_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, funext_iff, rankVector_apply]
  rw [hset]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.inter
    (MeasurableSet.iInter fun k ↦
      (measurable_rankValue_comp (hH b) k) (measurableSet_singleton _))
    (measurableSet_lt (measurable_discordanceCount_real hθhat (hH b)) measurable_const)

private lemma card_subset_eq_sum_indicator {α Ω : Type*} {S₀ : Finset α} {C : Ω → Finset α}
    {ω : Ω} (hsub : C ω ⊆ S₀) :
    (#(C ω) : ℝ) = ∑ x ∈ S₀, Set.indicator {ω' | x ∈ C ω'} (fun _ ↦ (1 : ℝ)) ω := by
  classical
  have hinter : S₀.filter (fun x ↦ x ∈ C ω) = C ω := by
    ext x; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hsub h, h⟩⟩
  rw [← hinter, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ C ω <;> simp [hx]

/-- Measurability of the candidate-set size `ω ↦ (#(candidateRankSet ...) : ℝ)`. -/
lemma measurable_card_candidateRankSet {Ω D U : Type*} [MeasurableSpace Ω] {K V : ℕ}
    {H : D → U → Fin K → ℝ} {θhat : D → Fin K → ℝ} {c : ℝ} {d_fn : Ω → D} {v_fn : Ω → Fin V → U}
    (hH : ∀ b : Fin V, Measurable fun ω ↦ H (d_fn ω) (v_fn ω b))
    (hθhat : Measurable fun ω ↦ θhat (d_fn ω)) :
    Measurable fun ω ↦ (#(candidateRankSet H θhat c (d_fn ω) (v_fn ω)) : ℝ) := by
  have heq : (fun ω ↦ (#(candidateRankSet H θhat c (d_fn ω) (v_fn ω)) : ℝ)) =
      fun ω ↦ ∑ R ∈ allRankFinset K,
        Set.indicator {ω' | R ∈ candidateRankSet H θhat c (d_fn ω') (v_fn ω')}
          (fun _ ↦ (1 : ℝ)) ω := funext fun ω ↦
    card_subset_eq_sum_indicator (candidateRankSet_subset_allRankFinset H θhat c (d_fn ω) _)
  rw [heq]
  exact Finset.measurable_sum _ fun R _ ↦
    measurable_const.indicator (measurableSet_mem_candidateRankSet hH hθhat R)

/-- Integrability of `ω ↦ (#(candidateRankSet ...) : ℝ)` on any finite measure space. -/
lemma integrable_card_candidateRankSet {Ω D U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K V : ℕ} {H : D → U → Fin K → ℝ}
    {θhat : D → Fin K → ℝ} {c : ℝ} {d_fn : Ω → D} {v_fn : Ω → Fin V → U}
    (hH : ∀ b : Fin V, Measurable fun ω ↦ H (d_fn ω) (v_fn ω b))
    (hθhat : Measurable fun ω ↦ θhat (d_fn ω)) :
    Integrable (fun ω ↦ (#(candidateRankSet H θhat c (d_fn ω) (v_fn ω)) : ℝ)) μ := by
  refine Integrable.of_bound (measurable_card_candidateRankSet hH hθhat).aestronglyMeasurable
    (V : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast card_candidateRankSet_le H θhat c (d_fn ω) (v_fn ω)

private lemma measurable_normalizedDiscordance {Ω D : Type*} [MeasurableSpace Ω] {K : ℕ}
    {θhat : D → Fin K → ℝ} {d_fn : Ω → D}
    (hθhat : Measurable fun ω ↦ θhat (d_fn ω)) (R : Fin K → ℕ) :
    Measurable fun ω ↦ normalizedDiscordance θhat (d_fn ω) R := by
  classical
  have heq : (fun ω ↦ normalizedDiscordance θhat (d_fn ω) R) =
      fun ω ↦ (∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2),
        if (θhat (d_fn ω) p.1 - θhat (d_fn ω) p.2) * ((R p.1 : ℝ) - R p.2) < 0
        then (1 : ℝ) else 0) / (2 * (pairCount K : ℝ)) :=
    funext fun ω ↦ normalizedDiscordance_eq_sum θhat (d_fn ω) R
  rw [heq]; refine (Finset.measurable_sum _ fun p _ ↦ ?_).div_const _
  have hprod := (((measurable_pi_apply p.1).comp hθhat).sub
    ((measurable_pi_apply p.2).comp hθhat)).mul_const ((R p.1 : ℝ) - R p.2)
  exact Measurable.ite (measurableSet_lt hprod measurable_const) measurable_const measurable_const

/-- Measurability of `ωU ↦ expectedSizeBoundRHS K θhat (d ωU) rate gtilde`. -/
lemma measurable_expectedSizeBoundRHS {ΩU D : Type*} [MeasurableSpace ΩU] {K : ℕ}
    {θhat : D → Fin K → ℝ} {d : ΩU → D}
    (hθhat : Measurable fun ωU ↦ θhat (d ωU)) (rate gtilde : ℝ) :
    Measurable fun ωU ↦ expectedSizeBoundRHS K θhat (d ωU) rate gtilde := by
  classical
  have heq : (fun ωU ↦ expectedSizeBoundRHS K θhat (d ωU) rate gtilde) = fun ωU ↦
      (∑ R ∈ rankPermFinset K,
        if normalizedDiscordance θhat (d ωU) R ≤ gtilde then (1 : ℝ) else 0) +
      (∑ R ∈ rankPermFinset K, if gtilde < normalizedDiscordance θhat (d ωU) R
        then Real.exp (-rate * (normalizedDiscordance θhat (d ωU) R - gtilde)) else 0) := by
    ext ωU; rw [expectedSizeBoundRHS_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      Finset.sum_filter, Finset.sum_filter]
  rw [heq]
  refine (Finset.measurable_sum _ fun R _ ↦ ?_).add (Finset.measurable_sum _ fun R _ ↦ ?_)
  · exact Measurable.ite
      (measurableSet_le (measurable_normalizedDiscordance hθhat R) measurable_const)
      measurable_const measurable_const
  · have hm := measurable_normalizedDiscordance hθhat R
    exact Measurable.ite (measurableSet_lt measurable_const hm)
      (Real.measurable_exp.comp ((hm.sub_const gtilde).const_mul (-rate))) measurable_const

/-- Integrability of `ωU ↦ expectedSizeBoundRHS K θhat (d ωU) rate gtilde` on any finite measure
space when `0 ≤ rate`. -/
lemma integrable_expectedSizeBoundRHS {ΩU D : Type*} [MeasurableSpace ΩU]
    {μU : Measure ΩU} [IsFiniteMeasure μU] {K : ℕ} {θhat : D → Fin K → ℝ} {d : ΩU → D}
    (hθhat : Measurable fun ωU ↦ θhat (d ωU)) {rate : ℝ} (hrate : 0 ≤ rate) (gtilde : ℝ) :
    Integrable (fun ωU ↦ expectedSizeBoundRHS K θhat (d ωU) rate gtilde) μU := by
  refine Integrable.of_bound
    (measurable_expectedSizeBoundRHS hθhat rate gtilde).aestronglyMeasurable
    (Nat.factorial K : ℝ) (Filter.Eventually.of_forall fun ωU ↦ ?_)
  rw [expectedSizeBoundRHS_eq_sum_min K θhat (d ωU) hrate gtilde]
  have hnn : 0 ≤ ∑ R ∈ rankPermFinset K,
      min (Real.exp (-rate * (normalizedDiscordance θhat (d ωU) R - gtilde))) 1 :=
    Finset.sum_nonneg fun _ _ ↦ le_min (Real.exp_pos _).le (by norm_num)
  rw [Real.norm_of_nonneg hnn]
  calc ∑ R ∈ rankPermFinset K,
        min (Real.exp (-rate * (normalizedDiscordance θhat (d ωU) R - gtilde))) 1
    _ ≤ ∑ _R ∈ rankPermFinset K, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = (Nat.factorial K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, card_rankPermFinset]

private lemma integrable_and_integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have ha_int := hf a (Finset.mem_cons_self a s)
    simp_rw [Finset.sum_cons]; exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, heq]⟩

private lemma integral_card_candidateRankSet_eq_sum_prob_aux {Ω D U : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {K V : ℕ}
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (c : ℝ)
    (d_fn : Ω → D) (v_fn : Ω → Fin V → U)
    (hH_meas : ∀ b : Fin V, Measurable fun ω ↦ H (d_fn ω) (v_fn ω b))
    (hθhat_meas : Measurable fun ω ↦ θhat (d_fn ω))
    (hInj : ∀ᵐ ω ∂μ, ∀ b : Fin V, Function.Injective (H (d_fn ω) (v_fn ω b))) :
    ∫ ω, (#(candidateRankSet H θhat c (d_fn ω) (v_fn ω)) : ℝ) ∂μ =
      ∑ R ∈ rankPermFinset K, μ.real {ω | R ∈ candidateRankSet H θhat c (d_fn ω) (v_fn ω)} := by
  have hae : (fun ω ↦ (#(candidateRankSet H θhat c (d_fn ω) (v_fn ω)) : ℝ)) =ᵐ[μ] fun ω ↦
      ∑ R ∈ rankPermFinset K,
        Set.indicator {ω' | R ∈ candidateRankSet H θhat c (d_fn ω') (v_fn ω')}
          (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hInj] with ω hω; refine card_subset_eq_sum_indicator fun R hR ↦ ?_
    obtain ⟨b, rfl, _⟩ := mem_candidateRankSet_iff.mp hR
    exact mem_rankPermFinset_iff.mpr (isRankPerm_rankVector_of_injective (hω b))
  have hmeas : ∀ R, MeasurableSet {ω | R ∈ candidateRankSet H θhat c (d_fn ω) (v_fn ω)} :=
    fun R ↦ measurableSet_mem_candidateRankSet hH_meas hθhat_meas R
  rw [integral_congr_ae hae, (integrable_and_integral_sum_finset μ _ fun R _ ↦
    (integrable_const (1 : ℝ)).indicator (hmeas R)).2]
  exact Finset.sum_congr rfl fun R _ ↦ integral_indicator_one (hmeas R)

/-- Single-space expected candidate-set size decomposition over `rankPermFinset K` under
almost-sure injectivity (no ties) of `H d (v ωV b)`. -/
lemma integral_card_candidateRankSet_cond_eq_sum_prob {ΩV D U : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsFiniteMeasure μV] {K V : ℕ} (H : D → U → Fin K → ℝ)
    (θhat : D → Fin K → ℝ) (c : ℝ) (d : D) (v : ΩV → Fin V → U)
    (hH_meas : ∀ b : Fin V, Measurable fun ωV ↦ H d (v ωV b))
    (hInj : ∀ᵐ ωV ∂μV, ∀ b : Fin V, Function.Injective (H d (v ωV b))) :
    ∫ ωV, (#(candidateRankSet H θhat c d (v ωV)) : ℝ) ∂μV =
      ∑ R ∈ rankPermFinset K, μV.real {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} :=
  integral_card_candidateRankSet_eq_sum_prob_aux μV H θhat c (fun _ ↦ d) v hH_meas
    measurable_const hInj

/-- Inequality companion to `integral_card_candidateRankSet_cond_eq_sum_prob`. -/
lemma integral_card_candidateRankSet_cond_le_sum_prob {ΩV D U : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsFiniteMeasure μV] {K V : ℕ} (H : D → U → Fin K → ℝ)
    (θhat : D → Fin K → ℝ) (c : ℝ) (d : D) (v : ΩV → Fin V → U)
    (hH_meas : ∀ b : Fin V, Measurable fun ωV ↦ H d (v ωV b))
    (hInj : ∀ᵐ ωV ∂μV, ∀ b : Fin V, Function.Injective (H d (v ωV b))) :
    ∫ ωV, (#(candidateRankSet H θhat c d (v ωV)) : ℝ) ∂μV ≤
      ∑ R ∈ rankPermFinset K, μV.real {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} :=
  (integral_card_candidateRankSet_cond_eq_sum_prob μV H θhat c d v hH_meas hInj).le

/-- Product-measure expected candidate-set size decomposition over `rankPermFinset K`. -/
lemma integral_card_candidateRankSet_eq_sum_prob {ΩU ΩV D U : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV] (μU : Measure ΩU) (μV : Measure ΩV)
    [IsFiniteMeasure μU] [IsFiniteMeasure μV] {K V : ℕ} (H : D → U → Fin K → ℝ)
    (θhat : D → Fin K → ℝ) (c : ℝ) (d : ΩU → D) (v : ΩV → Fin V → U)
    (hH_meas : ∀ b : Fin V, Measurable fun p : ΩU × ΩV ↦ H (d p.1) (v p.2 b))
    (hθhat_meas : Measurable fun ωU : ΩU ↦ θhat (d ωU))
    (hInj : ∀ᵐ p ∂(μU.prod μV), ∀ b : Fin V, Function.Injective (H (d p.1) (v p.2 b))) :
    ∫ p, (#(candidateRankSet H θhat c (d p.1) (v p.2)) : ℝ) ∂(μU.prod μV) =
      ∑ R ∈ rankPermFinset K,
        (μU.prod μV).real {p | R ∈ candidateRankSet H θhat c (d p.1) (v p.2)} :=
  integral_card_candidateRankSet_eq_sum_prob_aux (μU.prod μV) H θhat c (fun p ↦ d p.1)
    (fun p ↦ v p.2) hH_meas (hθhat_meas.comp measurable_fst) hInj

/-- Inequality companion to `integral_card_candidateRankSet_eq_sum_prob`. -/
lemma integral_card_candidateRankSet_le_sum_prob {ΩU ΩV D U : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV] (μU : Measure ΩU) (μV : Measure ΩV)
    [IsFiniteMeasure μU] [IsFiniteMeasure μV] {K V : ℕ} (H : D → U → Fin K → ℝ)
    (θhat : D → Fin K → ℝ) (c : ℝ) (d : ΩU → D) (v : ΩV → Fin V → U)
    (hH_meas : ∀ b : Fin V, Measurable fun p : ΩU × ΩV ↦ H (d p.1) (v p.2 b))
    (hθhat_meas : Measurable fun ωU : ΩU ↦ θhat (d ωU))
    (hInj : ∀ᵐ p ∂(μU.prod μV), ∀ b : Fin V, Function.Injective (H (d p.1) (v p.2 b))) :
    ∫ p, (#(candidateRankSet H θhat c (d p.1) (v p.2)) : ℝ) ∂(μU.prod μV) ≤
      ∑ R ∈ rankPermFinset K,
        (μU.prod μV).real {p | R ∈ candidateRankSet H θhat c (d p.1) (v p.2)} :=
  (integral_card_candidateRankSet_eq_sum_prob μU μV H θhat c d v hH_meas hθhat_meas hInj).le

end MeasurabilityAndDecomposition

/-! ### Repaired exact-formula Lemma 3 (`2 ≤ c`, `K - 1 ≤ w₀`) -/

section ExactFormulaBound

private lemma iIndepFun_sorted_matching {ΩV : Type*} [MeasurableSpace ΩV] {μV : Measure ΩV}
    {K : ℕ} (θstar : ΩV → Fin K → ℝ) (θ₀ : Fin K → ℝ) (σ₀ : Equiv.Perm (Fin K))
    {M : Finset (Fin K × Fin K)} (hM : IsPairMatching M)
    (hB3 : ∀ M' : Finset (Fin K × Fin K), IsPairMatching M' →
      iIndepFun
        (fun (p : M') ωV ↦ (θstar ωV p.1.1 - θstar ωV p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    iIndepFun (fun (p : M) ωV ↦
      (θstar ωV (σ₀ p.1.1) - θstar ωV (σ₀ p.1.2)) - (θ₀ (σ₀ p.1.1) - θ₀ (σ₀ p.1.2))) μV := by
  classical
  have hM_ord := isOrderedEdgeSet_iff.mp hM.isOrderedEdgeSet
  let f : Fin K × Fin K → Fin K × Fin K := fun p ↦
    if σ₀ p.1 < σ₀ p.2 then (σ₀ p.1, σ₀ p.2) else (σ₀ p.2, σ₀ p.1)
  let M' : Finset (Fin K × Fin K) := M.image f
  have hf_ord : ∀ p ∈ M, (f p).1 < (f p).2 := fun p hp ↦ by
    have hne : σ₀ p.1 ≠ σ₀ p.2 := fun h ↦ (hM_ord p hp).ne (σ₀.injective h)
    dsimp [f]; split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  have hf_inj : ∀ p ∈ M, ∀ q ∈ M, f p = f q → p = q := fun p hp q hq heq ↦ by
    have hp_lt := hM_ord p hp; have hq_lt := hM_ord q hq
    dsimp [f] at heq; split_ifs at heq with h1 h2
    · exact Prod.ext (σ₀.injective (congrArg Prod.fst heq))
        (σ₀.injective (congrArg Prod.snd heq))
    · exact False.elim (((σ₀.injective (congrArg Prod.fst heq)) ▸ hp_lt).asymm
        ((σ₀.injective (congrArg Prod.snd heq)) ▸ hq_lt))
    · exact False.elim (((σ₀.injective (congrArg Prod.fst heq)) ▸ hp_lt).asymm
        ((σ₀.injective (congrArg Prod.snd heq)) ▸ hq_lt))
    · exact Prod.ext (σ₀.injective (congrArg Prod.snd heq))
        (σ₀.injective (congrArg Prod.fst heq))
  have hf_verts : ∀ p (u : Fin K),
      (u = (f p).1 ∨ u = (f p).2) ↔ (u = σ₀ p.1 ∨ u = σ₀ p.2) := fun p u ↦ by
    dsimp [f]; split_ifs <;> tauto
  have hM'_match : IsPairMatching M' := by
    rw [isPairMatching_iff]
    refine ⟨isOrderedEdgeSet_iff.mpr fun q hq ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hf_ord p hp
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      have hdisj := (isPairMatching_iff.mp hM).2 p hp q hq (fun h ↦ hab (congrArg f h))
      have hno : ∀ u, ¬ ((u = (f p).1 ∨ u = (f p).2) ∧ (u = (f q).1 ∨ u = (f q).2)) := by
        rintro u ⟨hpu, hqu⟩; rw [hf_verts] at hpu hqu
        rcases hpu with rfl | rfl <;> rcases hqu with heq | heq
        · exact hdisj.1 (σ₀.injective heq)
        · exact hdisj.2.1 (σ₀.injective heq)
        · exact hdisj.2.2.1 (σ₀.injective heq)
        · exact hdisj.2.2.2 (σ₀.injective heq)
      exact ⟨fun h ↦ hno (f p).1 ⟨Or.inl rfl, Or.inl h⟩,
        fun h ↦ hno (f p).1 ⟨Or.inl rfl, Or.inr h⟩,
        fun h ↦ hno (f p).2 ⟨Or.inr rfl, Or.inl h⟩,
        fun h ↦ hno (f p).2 ⟨Or.inr rfl, Or.inr h⟩⟩
  let g_idx : M → M' := fun p ↦ ⟨f p.1, Finset.mem_image_of_mem f p.2⟩
  have hg_inj : Function.Injective g_idx := fun p q h ↦
    Subtype.ext (hf_inj p.1 p.2 q.1 q.2 (congrArg Subtype.val h))
  let φ : M → ℝ → ℝ := fun p x ↦ if σ₀ p.1.1 < σ₀ p.1.2 then x else -x
  have hφ_meas : ∀ p : M, Measurable (φ p) := fun p ↦ by dsimp [φ]; split_ifs <;> fun_prop
  refine (((hB3 M' hM'_match).precomp hg_inj).comp φ hφ_meas).congr fun p ↦
    Filter.Eventually.of_forall fun ωV ↦ ?_
  dsimp [φ, g_idx, f]; split_ifs <;> ring

private lemma injective_of_min_gap {K : ℕ} {θ₀ : Fin K → ℝ} {Δmin : ℝ} (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|) :
    Function.Injective θ₀ := by
  intro i j hij; by_contra hne
  have h := hgap i j hne; rw [hij, sub_self, abs_zero] at h; linarith

private lemma cond_expected_card_le_of_single_inv_bound {ΩV D U : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsProbabilityMeasure μV] {K V w₀ : ℕ} (hK : 2 ≤ K) (hw₀ : 1 ≤ w₀)
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : D) (v : ΩV → Fin V → U)
    (θ₀ : Fin K → ℝ) (hinj₀ : Function.Injective θ₀) (c Δmin : ℝ) (τBarSq : ℝ≥0)
    (hΔ : 0 < Δmin) (hτ : 0 < τBarSq) (gtilde : ℝ)
    (hH_meas : ∀ b : Fin V, Measurable fun ωV ↦ H d (v ωV b))
    (hInj : ∀ᵐ ωV ∂μV, ∀ b : Fin V, Function.Injective (H d (v ωV b)))
    (hsingle : ∀ R ∈ rankPermFinset K, ∀ b : Fin V,
      μV.real {ωV | rankVector (H d (v ωV b)) = R} ≤
        Real.exp (-(Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (#(inversionSet θ₀ R) : ℝ)))
    (hV_le : (V : ℝ) ≤ Real.exp (expectedSizeRate K w₀ Δmin τBarSq * gtilde)) :
    ∫ ωV, (#(candidateRankSet H θhat c d (v ωV)) : ℝ) ∂μV ≤
      expectedSizeBoundRHS K θhat d (expectedSizeRate K w₀ Δmin τBarSq) gtilde := by
  let C₁ : ℝ := Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))
  let rate : ℝ := expectedSizeRate K w₀ Δmin τBarSq
  have hrate_pos : 0 < rate := expectedSizeRate_pos hK hw₀ hΔ hτ
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr hw₀
  have hτ_pos : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  have hp_pos : (0 : ℝ) < (pairCount K : ℝ) := Nat.cast_pos.mpr (pairCount_pos hK)
  have hcand_prob : ∀ R ∈ rankPermFinset K,
      μV.real {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} ≤
        min ((V : ℝ) * Real.exp (-C₁ * (#(inversionSet θ₀ R) : ℝ))) 1 := fun R hR ↦ by
    refine le_min ?_ measureReal_le_one
    have hsub_u : {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} ⊆
        ⋃ b ∈ (Finset.univ : Finset (Fin V)), {ωV | rankVector (H d (v ωV b)) = R} := by
      intro ωV hωV; obtain ⟨b, hb, _⟩ := mem_candidateRankSet_iff.mp hωV
      exact Set.mem_biUnion (Finset.mem_univ b) hb
    calc μV.real {ωV | R ∈ candidateRankSet H θhat c d (v ωV)}
      _ ≤ ∑ b : Fin V, μV.real {ωV | rankVector (H d (v ωV b)) = R} :=
          (measureReal_mono hsub_u (measure_ne_top μV _)).trans
            (measureReal_biUnion_finset_le Finset.univ _)
      _ ≤ ∑ _b : Fin V, Real.exp (-C₁ * (#(inversionSet θ₀ R) : ℝ)) :=
          Finset.sum_le_sum fun b _ ↦ hsingle R hR b
      _ = (V : ℝ) * Real.exp (-C₁ * (#(inversionSet θ₀ R) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have htrue_term : ∀ R ∈ rankPermFinset K,
      min ((V : ℝ) * Real.exp (-C₁ * (#(inversionSet θ₀ R) : ℝ))) 1 ≤
        min (Real.exp (-rate * (normalizedDiscordance (fun _ : Unit ↦ θ₀) () R - gtilde))) 1 := by
    intro R _; refine min_le_min_right 1 ?_
    have hinv_eq : mismatchSet (fun _ : Unit ↦ θ₀) () R = inversionSet θ₀ R := by
      ext p; simp [mem_mismatchSet_iff, mem_inversionSet_iff]
    have hrate_id :
        C₁ * (#(inversionSet θ₀ R) : ℝ) =
          rate * normalizedDiscordance (fun _ : Unit ↦ θ₀) () R := by
      dsimp [C₁, rate]; rw [expectedSizeRate_def, normalizedDiscordance_def, hinv_eq]; field_simp
    calc (V : ℝ) * Real.exp (-C₁ * (#(inversionSet θ₀ R) : ℝ))
      _ ≤ Real.exp (rate * gtilde) * Real.exp (-C₁ * (#(inversionSet θ₀ R) : ℝ)) :=
          mul_le_mul_of_nonneg_right hV_le (Real.exp_pos _).le
      _ = Real.exp (rate * gtilde + (-C₁ * (#(inversionSet θ₀ R) : ℝ))) :=
          (Real.exp_add _ _).symm
      _ = Real.exp (-rate * (normalizedDiscordance (fun _ : Unit ↦ θ₀) () R - gtilde)) := by
          congr 1; linarith
  calc ∫ ωV, (#(candidateRankSet H θhat c d (v ωV)) : ℝ) ∂μV
    _ = ∑ R ∈ rankPermFinset K, μV.real {ωV | R ∈ candidateRankSet H θhat c d (v ωV)} :=
        integral_card_candidateRankSet_cond_eq_sum_prob μV H θhat c d v hH_meas hInj
    _ ≤ ∑ R ∈ rankPermFinset K,
          min (Real.exp (-rate * (normalizedDiscordance (fun _ : Unit ↦ θ₀) () R - gtilde))) 1 :=
        Finset.sum_le_sum fun R hR ↦ (hcand_prob R hR).trans (htrue_term R hR)
    _ = expectedSizeBoundRHS K (fun _ : Unit ↦ θ₀) () rate gtilde :=
        (expectedSizeBoundRHS_eq_sum_min K _ () hrate_pos.le gtilde).symm
    _ ≤ expectedSizeBoundRHS K θhat d rate gtilde :=
        expectedSizeBoundRHS_true_le θ₀ hinj₀ θhat d hrate_pos.le gtilde

/-- Conditional-on-`d` expected candidate-set size bound: for any fixed data realization `d : D`,
when `2 ≤ c` and `K - 1 ≤ w₀`, `∫ ωV, #(candidateRankSet H θhat c d (v ωV)) ∂μV` is bounded by
`expectedSizeBoundRHS` evaluated at `expectedSizeCutoff`. -/
theorem expected_card_candidateRankSet_cond_le {ΩV D U : Type*} [MeasurableSpace ΩV]
    (μV : Measure ΩV) [IsProbabilityMeasure μV] {K V w₀ : ℕ}
    (hK : 2 ≤ K) (hV : 1 ≤ V) (hw₀ : K - 1 ≤ w₀)
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : D) (v : ΩV → Fin V → U)
    (θ₀ : Fin K → ℝ) {c Δmin : ℝ} (hc : 2 ≤ c) (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (vBarSq : ℝ≥0) (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hH_meas : ∀ b : Fin V, Measurable fun ωV ↦ H d (v ωV b))
    (hInj : ∀ᵐ ωV ∂μV, ∀ b : Fin V, Function.Injective (H d (v ωV b)))
    (hB2 : ∀ (b : Fin V) (i j : Fin K), i ≠ j →
      HasSubgaussianMGF (fun ωV ↦ (H d (v ωV b) i - H d (v ωV b) j) - (θ₀ i - θ₀ j))
        (τSq i j) μV)
    (hτle : ∀ i j : Fin K, i ≠ j → τSq i j ≤ τBarSq)
    (hB3 : ∀ (b : Fin V) (M : Finset (Fin K × Fin K)), IsPairMatching M →
      iIndepFun
        (fun (p : M) ωV ↦
          (H d (v ωV b) p.1.1 - H d (v ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    ∫ ωV, (#(candidateRankSet H θhat c d (v ωV)) : ℝ) ∂μV ≤
      expectedSizeBoundRHS K θhat d (expectedSizeRate K w₀ Δmin τBarSq)
        (expectedSizeCutoff K V w₀ c Δmin vBarSq τBarSq) := by
  classical
  have hinj₀ : Function.Injective θ₀ := injective_of_min_gap hΔ hgap
  let σ₀ : Equiv.Perm (Fin K) := Tuple.sort θ₀
  have hσ₀ : StrictMono (θ₀ ∘ σ₀) :=
    (Tuple.monotone_sort θ₀).strictMono_of_injective (hinj₀.comp σ₀.injective)
  have hadj : ∀ i j : Fin K, i.1 + 1 = j.1 → Δmin ≤ θ₀ (σ₀ j) - θ₀ (σ₀ i) := by
    intro i j hij
    have hlt_ij : i < j := Fin.lt_def.mpr (by omega)
    have hne : σ₀ j ≠ σ₀ i := fun h ↦ hlt_ij.ne' (σ₀.injective h)
    have hpos : 0 < θ₀ (σ₀ j) - θ₀ (σ₀ i) := sub_pos.mpr (hσ₀ hlt_ij)
    have hg := hgap (σ₀ j) (σ₀ i) hne
    rwa [abs_of_pos hpos] at hg
  have hw₀1 : 1 ≤ w₀ := by omega
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK1_le_w₀ : (K : ℝ) - 1 ≤ (w₀ : ℝ) := by
    have hle : ((K - 1 : ℕ) : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hle
  have hτ_pos : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  refine cond_expected_card_le_of_single_inv_bound μV hK hw₀1 H θhat d v θ₀ hinj₀ c Δmin
    τBarSq hΔ hτ _ hH_meas hInj ?_ ?_
  · intro R _ b
    let S_R := sortedInversionSet σ₀ R
    obtain ⟨M, hM_sub, hM_match, hM_sq⟩ :=
      exists_matching_sq_bound hK (isOrderedEdgeSet_sortedInversionSet σ₀ R)
    have hM_ord := isOrderedEdgeSet_iff.mp hM_match.isOrderedEdgeSet
    have hsub_ev : {ωV | rankVector (H d (v ωV b)) = R} ⊆
        {ωV | ∀ p ∈ M, (H d (v ωV b) (σ₀ p.1) - H d (v ωV b) (σ₀ p.2)) *
          (θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2)) < 0} := by
      intro ωV hωV p hp
      have hpS := mem_sortedInversionSet_iff.mp (hM_sub hp)
      have hr_lt : rankValue (H d (v ωV b)) (σ₀ p.2) < rankValue (H d (v ωV b)) (σ₀ p.1) := by
        have h1 : rankValue (H d (v ωV b)) (σ₀ p.2) = R (σ₀ p.2) := congrFun hωV (σ₀ p.2)
        have h2 : rankValue (H d (v ωV b)) (σ₀ p.1) = R (σ₀ p.1) := congrFun hωV (σ₀ p.1)
        omega
      have hθ0 : θ₀ (σ₀ p.1) - θ₀ (σ₀ p.2) < 0 := sub_neg.mpr (hσ₀ hpS.1)
      exact mul_neg_of_pos_of_neg (sub_pos.mpr (rankValue_lt_iff.mp hr_lt)) hθ0
    have htele := prob_mismatch_single_matching_telescoping_le μV (fun ωV ↦ H d (v ωV b))
      θ₀ σ₀ M hM_match.isOrderedEdgeSet hΔ hadj τSq τBarSq hτ
      (fun p hp ↦ hB2 b (σ₀ p.1) (σ₀ p.2) fun h ↦ (hM_ord p hp).ne (σ₀.injective h))
      (fun p hp ↦ hτle (σ₀ p.1) (σ₀ p.2) fun h ↦ (hM_ord p hp).ne (σ₀.injective h))
      (iIndepFun_sorted_matching (fun ωV ↦ H d (v ωV b)) θ₀ σ₀ hM_match (hB3 b))
    refine (measureReal_mono hsub_ev (measure_ne_top μV _)).trans
      (htele.trans (Real.exp_le_exp.mpr ?_))
    have hcard_eq : (#(inversionSet θ₀ R) : ℝ) = (#S_R : ℝ) := by
      exact_mod_cast card_inversionSet_eq_card_sortedInversionSet θ₀ σ₀ hσ₀ R
    have hdiv_sq : (#(inversionSet θ₀ R) : ℝ) / (w₀ : ℝ) ≤
        ∑ p ∈ M, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK1_pos hK1_le_w₀).trans
        (by rw [hcard_eq]; exact (div_le_iff₀' hK1_pos).mpr hM_sq)
    have hmul := mul_le_mul_of_nonneg_left hdiv_sq (by positivity : 0 ≤ Δmin ^ 2 / (2 * τBarSq))
    have hrew : (Δmin ^ 2 / (2 * (τBarSq : ℝ))) * ((#(inversionSet θ₀ R) : ℝ) / (w₀ : ℝ)) =
        (Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) * (#(inversionSet θ₀ R) : ℝ) := by ring
    linarith
  · have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
    have hC4_gt1 : 1 < expectedSizeC4 c Δmin vBarSq := one_lt_expectedSizeC4 hc Δmin vBarSq
    have hrate_pos : 0 < expectedSizeRate K w₀ Δmin τBarSq :=
      expectedSizeRate_pos hK hw₀1 hΔ hτ
    rw [expectedSizeCutoff_def, mul_div_cancel₀ _ hrate_pos.ne', Real.exp_add, Real.exp_add,
      Real.exp_log (by linarith : 0 < expectedSizeC4 c Δmin vBarSq), Real.exp_log hV_pos]
    have hexp_ge1 : 1 ≤ Real.exp (c / 2) := Real.one_le_exp (by linarith)
    have hprod_ge1 : 1 ≤ Real.exp (c / 2) * expectedSizeC4 c Δmin vBarSq := by nlinarith
    nlinarith

/-- Unconditional joint expected candidate-set size bound: for `2 ≤ c`, `K - 1 ≤ w₀`, `1 ≤ V`,
`2 ≤ K`, `0 < Δmin`, and `0 < τBarSq`, the `(μU.prod μV)`-expectation of `#candidateRankSet` is
bounded by the `μU`-expectation of `expectedSizeBoundRHS` at `expectedSizeCutoff`. -/
theorem expected_card_candidateRankSet_le {ΩU ΩV D U : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    (μU : Measure ΩU) (μV : Measure ΩV) [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {K V w₀ : ℕ} (hK : 2 ≤ K) (hV : 1 ≤ V) (hw₀ : K - 1 ≤ w₀)
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : ΩU → D) (v : ΩV → Fin V → U)
    (θ₀ : Fin K → ℝ) {c Δmin : ℝ} (hc : 2 ≤ c) (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (vBarSq : ℝ≥0) (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hH_meas : ∀ b : Fin V, Measurable fun p : ΩU × ΩV ↦ H (d p.1) (v p.2 b))
    (hθhat_meas : Measurable fun ωU : ΩU ↦ θhat (d ωU))
    (hInj : ∀ᵐ p ∂(μU.prod μV), ∀ b : Fin V, Function.Injective (H (d p.1) (v p.2 b)))
    (hB2 : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (i j : Fin K), i ≠ j →
      HasSubgaussianMGF
        (fun ωV ↦ (H (d ωU) (v ωV b) i - H (d ωU) (v ωV b) j) - (θ₀ i - θ₀ j))
        (τSq i j) μV)
    (hτle : ∀ i j : Fin K, i ≠ j → τSq i j ≤ τBarSq)
    (hB3 : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (M : Finset (Fin K × Fin K)), IsPairMatching M →
      iIndepFun
        (fun (p : M) ωV ↦
          (H (d ωU) (v ωV b) p.1.1 - H (d ωU) (v ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    ∫ p, (#(candidateRankSet H θhat c (d p.1) (v p.2)) : ℝ) ∂(μU.prod μV) ≤
      ∫ ωU, expectedSizeBoundRHS K θhat (d ωU) (expectedSizeRate K w₀ Δmin τBarSq)
        (expectedSizeCutoff K V w₀ c Δmin vBarSq τBarSq) ∂μU := by
  have hIntLHS := integrable_card_candidateRankSet (μ := μU.prod μV) (c := c) hH_meas
    (hθhat_meas.comp measurable_fst)
  have hIntRHS := integrable_expectedSizeBoundRHS (μU := μU) hθhat_meas
    (expectedSizeRate_pos hK (w₀ := w₀) (by omega) hΔ hτ).le
    (expectedSizeCutoff K V w₀ c Δmin vBarSq τBarSq)
  rw [MeasureTheory.integral_prod _ hIntLHS]
  refine integral_mono_ae hIntLHS.integral_prod_left hIntRHS ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hInj, hB2, hB3] with ωU hInjU hB2U hB3U
  exact expected_card_candidateRankSet_cond_le μV hK hV hw₀ H θhat (d ωU) v θ₀ hc hΔ hgap
    vBarSq τSq τBarSq hτ (fun b ↦ (hH_meas b).comp (measurable_const.prodMk measurable_id))
    hInjU hB2U hτle hB3U

end ExactFormulaBound

/-! ### Appendix combinatorial binomial sum, step bound, and repaired Appendix bounds -/

section AppendixBound

/-- Elementary binomial upper bound `\binom{n}{t} ≤ n^t`. -/
lemma choose_le_pow (n t : ℕ) : n.choose t ≤ n ^ t := by
  calc n.choose t ≤ t.factorial * n.choose t := Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)
    _ = n.descFactorial t := (Nat.descFactorial_eq_factorial_mul_choose n t).symm
    _ ≤ n ^ t := Nat.descFactorial_le_pow n t

/-- General `0 ≤ c` combinatorial binomial sum bound replacing `(c / 2)^{c / 2}` by
`(\max(c / 2, 1))^{c / 2}`, holding for all `0 ≤ c` and `(m : ℝ) ≤ c / 2`. -/
lemma sum_choose_le_mul_max_rpow {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hm : (m : ℝ) ≤ c / 2) :
    (∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), (m.choose t : ℝ)) ≤
      (c / 2 + 1) * (max (c / 2) 1) ^ (c / 2) := by
  have hterm : ∀ t ∈ Finset.range (⌊c / 2⌋₊ + 1),
      (m.choose t : ℝ) ≤ (max (c / 2) 1) ^ (c / 2) := fun t ht ↦ by
    have ht_le : (t : ℝ) ≤ c / 2 :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).trans
        (Nat.floor_le (by linarith))
    have hch : (m.choose t : ℝ) ≤ (m : ℝ) ^ t := by exact_mod_cast choose_le_pow m t
    have hpow : (m : ℝ) ^ t ≤ (max (c / 2) 1) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (hm.trans (le_max_left _ _)) t
    have hrpow : (max (c / 2) 1) ^ (t : ℝ) ≤ (max (c / 2) 1) ^ (c / 2) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) ht_le
    rw [Real.rpow_natCast] at hrpow; exact (hch.trans hpow).trans hrpow
  calc (∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), (m.choose t : ℝ))
    _ ≤ ∑ _t ∈ Finset.range (⌊c / 2⌋₊ + 1), (max (c / 2) 1) ^ (c / 2) :=
        Finset.sum_le_sum hterm
    _ = ((⌊c / 2⌋₊ + 1 : ℕ) : ℝ) * (max (c / 2) 1) ^ (c / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c / 2 + 1) * (max (c / 2) 1) ^ (c / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le (by linarith : 0 ≤ c / 2)]

/-- Combinatorial binomial sum bound `(c / 2 + 1) * (c / 2) ^ (c / 2)` for `2 ≤ c` and
`(m : ℝ) ≤ c / 2`. -/
lemma sum_choose_le_mul_rpow {m : ℕ} {c : ℝ} (hc : 2 ≤ c) (hm : (m : ℝ) ≤ c / 2) :
    (∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), (m.choose t : ℝ)) ≤
      (c / 2 + 1) * (c / 2) ^ (c / 2) := by
  have h := sum_choose_le_mul_max_rpow (by linarith : 0 ≤ c) hm
  rwa [max_eq_left (by linarith)] at h

/-- Powerset filter cardinality bound for all `0 ≤ c` when `(#M₀ : ℝ) ≤ c / 2`. -/
lemma card_powerset_filter_le_mul_max_rpow {α : Type*} (M₀ : Finset α) {c : ℝ}
    (hc : 0 ≤ c) (hM₀ : (#M₀ : ℝ) ≤ c / 2) :
    (#(M₀.powerset.filter fun T ↦ (#T : ℝ) ≤ c / 2) : ℝ) ≤
      (c / 2 + 1) * (max (c / 2) 1) ^ (c / 2) := by
  classical
  have hpart : M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2) =
      (Finset.range (⌊c / 2⌋₊ + 1)).biUnion (fun t ↦ M₀.powersetCard t) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun ⟨hs, hl⟩ ↦ ⟨#T, (Nat.le_floor_iff (by linarith)).mpr hl, hs, rfl⟩,
      fun ⟨_, ht, hs, hc'⟩ ↦ ⟨hs, hc' ▸ (Nat.le_floor_iff (by linarith)).mp ht⟩⟩
  have hdisj : ∀ t₁ ∈ Finset.range (⌊c / 2⌋₊ + 1), ∀ t₂ ∈ Finset.range (⌊c / 2⌋₊ + 1),
      t₁ ≠ t₂ → Disjoint (M₀.powersetCard t₁) (M₀.powersetCard t₂) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  have hcard : (#(M₀.powerset.filter fun T ↦ (#T : ℝ) ≤ c / 2) : ℝ) =
      ∑ t ∈ Finset.range (⌊c / 2⌋₊ + 1), ((#M₀).choose t : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.card_powersetCard]
  rw [hcard]; exact sum_choose_le_mul_max_rpow hc hM₀

/-- Powerset filter cardinality bound `(c / 2 + 1) * (c / 2) ^ (c / 2)` for `2 ≤ c` and
`(#M₀ : ℝ) ≤ c / 2`. -/
lemma card_powerset_filter_le_mul_rpow {α : Type*} (M₀ : Finset α) {c : ℝ}
    (hc : 2 ≤ c) (hM₀ : (#M₀ : ℝ) ≤ c / 2) :
    (#(M₀.powerset.filter fun T ↦ (#T : ℝ) ≤ c / 2) : ℝ) ≤
      (c / 2 + 1) * (c / 2) ^ (c / 2) := by
  have h := card_powerset_filter_le_mul_max_rpow M₀ (by linarith : 0 ≤ c) hM₀
  rwa [max_eq_left (by linarith)] at h

/-- On the global good-gap event `goodGapSetEvent θhat d θ₀ (orderedPairFinset K)`, the plug-in
mismatch set `mismatchSet θhat (d ωU) R` equals the deterministic `inversionSet θ₀ R`. -/
lemma mismatchSet_eq_inversionSet_of_goodGap {D ΩU : Type*} {K : ℕ}
    (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ) {Δmin : ℝ} (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    {ωU : ΩU} (hG : ωU ∈ goodGapSetEvent θhat d θ₀ (orderedPairFinset K)) (R : Fin K → ℕ) :
    mismatchSet θhat (d ωU) R = inversionSet θ₀ R := by
  ext p; rw [mem_mismatchSet_iff, mem_inversionSet_iff]
  refine and_congr_right fun hp_lt ↦ ?_
  have hp_mem : p ∈ orderedPairFinset K := mem_orderedPairFinset_iff.mpr hp_lt
  have hne : θ₀ p.1 ≠ θ₀ p.2 :=
    sub_ne_zero.mp (abs_pos.mp (hΔ.trans_le (hgap p.1 p.2 hp_lt.ne)))
  have hpos := mul_pos_of_mem_goodGapPairEvent hne ((mem_goodGapSetEvent_iff.mp hG) p hp_mem)
  constructor <;> intro hmul
  · have h1 :
        ((θ₀ p.1 - θ₀ p.2) * ((R p.1 : ℝ) - R p.2)) *
          (θhat (d ωU) p.1 - θhat (d ωU) p.2) ^ 2 =
        ((θhat (d ωU) p.1 - θhat (d ωU) p.2) * ((R p.1 : ℝ) - R p.2)) *
          ((θhat (d ωU) p.1 - θhat (d ωU) p.2) * (θ₀ p.1 - θ₀ p.2)) := by ring
    nlinarith [sq_nonneg (θhat (d ωU) p.1 - θhat (d ωU) p.2)]
  · have h1 :
        ((θhat (d ωU) p.1 - θhat (d ωU) p.2) * ((R p.1 : ℝ) - R p.2)) * (θ₀ p.1 - θ₀ p.2) ^ 2 =
        ((θ₀ p.1 - θ₀ p.2) * ((R p.1 : ℝ) - R p.2)) *
          ((θhat (d ωU) p.1 - θhat (d ωU) p.2) * (θ₀ p.1 - θ₀ p.2)) := by ring
    nlinarith [sq_nonneg (θ₀ p.1 - θ₀ p.2)]

/-- Single-ranking subset-sum product tail bound across all `0 < c`, combining sub-Gaussian
estimation and repro contrast bounds with `prob_mismatch_prod_le` and the clamped binomial sum
bound over `T ⊆ M₀` (`(#T : ℝ) ≤ c / 2`) whenever `(#M₀ : ℝ) ≤ c / 2`. -/
theorem prob_candidate_appendix_step_max_le {D ΩU ΩV : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    (μU : Measure ΩU) (μV : Measure ΩV) [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {K V w₀ : ℕ} (hK : 2 ≤ K) (hV : 1 ≤ V) (hw₀ : 1 ≤ w₀)
    (θstar : ΩV → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (M₀ : Finset (Fin K × Fin K)) (M : Fin w₀ → Finset (Fin K × Fin K))
    (hM_match : ∀ l, IsPairMatching (M l)) (hM_sub : ∀ l, M l ⊆ M₀)
    (hM_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂))
    (hM_union : Finset.univ.biUnion M = M₀)
    {c Δmin : ℝ} (hc : 0 < c) (hM₀ : (#M₀ : ℝ) ≤ c / 2)
    (hΔ : 0 < Δmin) (hgap : ∀ p ∈ M₀, Δmin ≤ |θ₀ p.1 - θ₀ p.2|)
    (vSq : Fin K → Fin K → ℝ≥0) (vBarSq : ℝ≥0)
    (hB1 : ∀ p ∈ M₀, HasSubgaussianMGF
      (fun ωU ↦ (θhat (d ωU) p.1 - θhat (d ωU) p.2) - (θ₀ p.1 - θ₀ p.2)) (vSq p.1 p.2) μU)
    (hvle : ∀ p ∈ M₀, vSq p.1 p.2 ≤ vBarSq)
    (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hB2 : ∀ p ∈ M₀, HasSubgaussianMGF
      (fun ωV ↦ (θstar ωV p.1 - θstar ωV p.2) - (θ₀ p.1 - θ₀ p.2)) (τSq p.1 p.2) μV)
    (hτle : ∀ p ∈ M₀, τSq p.1 p.2 ≤ τBarSq)
    (hB3 : ∀ S : Finset (Fin K × Fin K), IsPairMatching S → S ⊆ M₀ →
      iIndepFun
        (fun (p : S) ωV ↦ (θstar ωV p.1.1 - θstar ωV p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    min ((V : ℝ) * ∑ T ∈ M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
        (μU.prod μV).real {ω : ΩU × ΩV |
          ∀ p ∈ M₀ \ T, (θstar ω.2 p.1 - θstar ω.2 p.2) *
            (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0}) 1 ≤
      min (Real.exp (-expectedSizeRate K w₀ Δmin τBarSq *
        ((#M₀ : ℝ) / (2 * (pairCount K : ℝ)) -
          expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq))) 1 := by
  classical
  refine min_le_min_right 1 ?_
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr hw₀
  have hτ_pos : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
  let C₁ : ℝ := Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))
  let C₂ : ℝ := -Δmin ^ 2 / (8 * (vBarSq : ℝ))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₃_term : ∀ T ∈ M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
      (μU.prod μV).real {ω : ΩU × ΩV |
          ∀ p ∈ M₀ \ T, (θstar ω.2 p.1 - θstar ω.2 p.2) *
            (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0} ≤
        (1 + c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) := by
    intro T hT
    obtain ⟨hT_pow, hT_le⟩ := Finset.mem_filter.mp hT
    have hT_sub : T ⊆ M₀ := Finset.mem_powerset.mp hT_pow
    let S := M₀ \ T
    let M_T : Fin w₀ → Finset (Fin K × Fin K) := fun l ↦ M l \ T
    have hMT_sub : ∀ l, M_T l ⊆ S :=
      fun l _ hp ↦ Finset.mem_sdiff.mpr ⟨hM_sub l (Finset.mem_sdiff.mp hp).1,
        (Finset.mem_sdiff.mp hp).2⟩
    have hMT_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M_T l₁) (M_T l₂) :=
      fun l₁ l₂ hne ↦ (hM_disj l₁ l₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
    have hMT_union : Finset.univ.biUnion M_T = S := by
      ext p; simp only [M_T, S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      refine ⟨fun ⟨l, hpM, hpT⟩ ↦ ⟨hM_sub l hpM, hpT⟩, fun ⟨hpM₀, hpT⟩ ↦ ?_⟩
      rw [← hM_union, Finset.mem_biUnion] at hpM₀
      obtain ⟨l, _, hpM⟩ := hpM₀; exact ⟨l, hpM, hpT⟩
    have hstep := prob_mismatch_prod_le μU μV hw₀ θstar θhat d θ₀ S M_T hMT_sub hMT_disj
      hMT_union hΔ (fun p hp ↦ hgap p (Finset.sdiff_subset hp)) vSq vBarSq
      (fun p hp ↦ hB1 p (Finset.sdiff_subset hp)) (fun p hp ↦ hvle p (Finset.sdiff_subset hp))
      τSq τBarSq hτ (fun p hp ↦ hB2 p (Finset.sdiff_subset hp))
      (fun p hp ↦ hτle p (Finset.sdiff_subset hp))
      (fun l ↦ hB3 (M_T l) ((hM_match l).subset Finset.sdiff_subset)
        (Finset.sdiff_subset.trans (hM_sub l)))
    have hS_card : (#S : ℝ) = (#M₀ : ℝ) - (#T : ℝ) := by
      rw [Finset.card_sdiff_of_subset hT_sub, Nat.cast_sub (Finset.card_le_card hT_sub)]
    have hS_ge : (#M₀ : ℝ) - c / 2 ≤ (#S : ℝ) := by linarith
    have hS_le : (#S : ℝ) ≤ c / 2 := by
      have : (0 : ℝ) ≤ (#T : ℝ) := Nat.cast_nonneg _; linarith
    have hexp1 : Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) ≤
        Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have heq : -(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ)) = -C₁ * (#S : ℝ) := by
        dsimp [C₁]; ring
      rw [heq]; nlinarith
    have hexp_ge1 : 1 ≤ Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) :=
      Real.one_le_exp (by nlinarith)
    have hterm2 : (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) ≤
        (c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) := by
      have h2eq : -(Δmin ^ 2) / (8 * (vBarSq : ℝ)) = C₂ := rfl
      have hexpC₂_le1 : Real.exp C₂ ≤ 1 := Real.exp_le_one_iff.mpr (by
        have hdiv : 0 ≤ Δmin ^ 2 / (8 * (vBarSq : ℝ)) := by positivity
        dsimp [C₂]; rw [neg_div]; linarith)
      rw [h2eq]
      calc (#S : ℝ) * (2 * Real.exp C₂) ≤ c * Real.exp C₂ := by nlinarith [Real.exp_pos C₂]
        _ ≤ c + c ^ 2 * Real.exp C₂ := by nlinarith [sq_nonneg c, Real.exp_pos C₂]
        _ ≤ (c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) :=
          le_mul_of_one_le_right (by positivity) hexp_ge1
    calc (μU.prod μV).real {ω : ΩU × ΩV |
          ∀ p ∈ M₀ \ T, (θstar ω.2 p.1 - θstar ω.2 p.2) *
            (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0}
      _ ≤ Real.exp (-(Δmin ^ 2 * (#S : ℝ)) / (2 * (w₀ : ℝ) * (τBarSq : ℝ))) +
            (#S : ℝ) * (2 * Real.exp (-(Δmin ^ 2) / (8 * (vBarSq : ℝ)))) := hstep
      _ ≤ Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) +
            (c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) :=
          add_le_add hexp1 hterm2
      _ = (1 + c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) := by ring
  have hsum_le : ∑ T ∈ M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
      (μU.prod μV).real {ω : ΩU × ΩV |
        ∀ p ∈ M₀ \ T, (θstar ω.2 p.1 - θstar ω.2 p.2) *
          (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0} ≤
      expectedSizeC4Max c Δmin vBarSq * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) := by
    have hcard := card_powerset_filter_le_mul_max_rpow M₀ hc.le hM₀
    calc ∑ T ∈ M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
          (μU.prod μV).real {ω : ΩU × ΩV |
            ∀ p ∈ M₀ \ T, (θstar ω.2 p.1 - θstar ω.2 p.2) *
              (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0}
      _ ≤ ∑ _T ∈ M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
            (1 + c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) :=
          Finset.sum_le_sum hC₃_term
      _ = (#(M₀.powerset.filter fun T ↦ (#T : ℝ) ≤ c / 2) : ℝ) *
            ((1 + c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c / 2 + 1) * (max (c / 2) 1) ^ (c / 2)) *
            ((1 + c + c ^ 2 * Real.exp C₂) * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = expectedSizeC4Max c Δmin vBarSq * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2)) := by
          rw [expectedSizeC4Max_def]; dsimp [C₂]; ring
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hC4_pos : 0 < expectedSizeC4Max c Δmin vBarSq :=
    lt_trans zero_lt_one (one_lt_expectedSizeC4Max hc Δmin vBarSq)
  have hp_pos : (0 : ℝ) < (pairCount K : ℝ) := Nat.cast_pos.mpr (pairCount_pos hK)
  have hrate_pos : 0 < expectedSizeRate K w₀ Δmin τBarSq :=
    expectedSizeRate_pos hK hw₀ hΔ hτ
  have halg :
      (V : ℝ) * (expectedSizeC4Max c Δmin vBarSq * Real.exp (-C₁ * ((#M₀ : ℝ) - c / 2))) =
        Real.exp (-expectedSizeRate K w₀ Δmin τBarSq *
          ((#M₀ : ℝ) / (2 * (pairCount K : ℝ)) -
            expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq)) := by
    rw [← Real.exp_log hV_pos, ← Real.exp_log hC4_pos, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [expectedSizeCutoffAppendixMax_def]
    have hmul_rate : expectedSizeRate K w₀ Δmin τBarSq *
        ((C₁ * (c / 2) + Real.log (expectedSizeC4Max c Δmin vBarSq) + Real.log (V : ℝ)) /
          expectedSizeRate K w₀ Δmin τBarSq) =
        C₁ * (c / 2) + Real.log (expectedSizeC4Max c Δmin vBarSq) + Real.log (V : ℝ) :=
      mul_div_cancel₀ _ hrate_pos.ne'
    have hrate_C1 : expectedSizeRate K w₀ Δmin τBarSq * ((#M₀ : ℝ) / (2 * (pairCount K : ℝ))) =
        C₁ * (#M₀ : ℝ) := by rw [expectedSizeRate_def]; dsimp [C₁]; field_simp
    dsimp [C₁] at hmul_rate ⊢; linarith
  exact (mul_le_mul_of_nonneg_left hsum_le hV_pos.le).trans_eq halg

/-- Single-ranking subset-sum product tail bound for `2 ≤ c` using the scaled plausible-region
cutoff weighting `c / 2` by `C_1`. -/
theorem prob_candidate_appendix_step_le {D ΩU ΩV : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    (μU : Measure ΩU) (μV : Measure ΩV) [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {K V w₀ : ℕ} (hK : 2 ≤ K) (hV : 1 ≤ V) (hw₀ : 1 ≤ w₀)
    (θstar : ΩV → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : ΩU → D) (θ₀ : Fin K → ℝ)
    (M₀ : Finset (Fin K × Fin K)) (M : Fin w₀ → Finset (Fin K × Fin K))
    (hM_match : ∀ l, IsPairMatching (M l)) (hM_sub : ∀ l, M l ⊆ M₀)
    (hM_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M l₁) (M l₂))
    (hM_union : Finset.univ.biUnion M = M₀)
    {c Δmin : ℝ} (hc : 2 ≤ c) (hM₀ : (#M₀ : ℝ) ≤ c / 2)
    (hΔ : 0 < Δmin) (hgap : ∀ p ∈ M₀, Δmin ≤ |θ₀ p.1 - θ₀ p.2|)
    (vSq : Fin K → Fin K → ℝ≥0) (vBarSq : ℝ≥0)
    (hB1 : ∀ p ∈ M₀, HasSubgaussianMGF
      (fun ωU ↦ (θhat (d ωU) p.1 - θhat (d ωU) p.2) - (θ₀ p.1 - θ₀ p.2)) (vSq p.1 p.2) μU)
    (hvle : ∀ p ∈ M₀, vSq p.1 p.2 ≤ vBarSq)
    (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hB2 : ∀ p ∈ M₀, HasSubgaussianMGF
      (fun ωV ↦ (θstar ωV p.1 - θstar ωV p.2) - (θ₀ p.1 - θ₀ p.2)) (τSq p.1 p.2) μV)
    (hτle : ∀ p ∈ M₀, τSq p.1 p.2 ≤ τBarSq)
    (hB3 : ∀ S : Finset (Fin K × Fin K), IsPairMatching S → S ⊆ M₀ →
      iIndepFun
        (fun (p : S) ωV ↦ (θstar ωV p.1.1 - θstar ωV p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    min ((V : ℝ) * ∑ T ∈ M₀.powerset.filter (fun T ↦ (#T : ℝ) ≤ c / 2),
        (μU.prod μV).real {ω : ΩU × ΩV |
          ∀ p ∈ M₀ \ T, (θstar ω.2 p.1 - θstar ω.2 p.2) *
            (θhat (d ω.1) p.1 - θhat (d ω.1) p.2) < 0}) 1 ≤
      min (Real.exp (-expectedSizeRate K w₀ Δmin τBarSq *
        ((#M₀ : ℝ) / (2 * (pairCount K : ℝ)) -
          expectedSizeCutoffAppendix K V w₀ c Δmin vBarSq τBarSq))) 1 := by
  rw [← expectedSizeCutoffAppendixMax_eq_expectedSizeCutoffAppendix hc]
  exact prob_candidate_appendix_step_max_le μU μV hK hV hw₀ θstar θhat d θ₀ M₀ M hM_match
    hM_sub hM_disj hM_union (by linarith) hM₀ hΔ hgap vSq vBarSq hB1 hvle τSq τBarSq hτ
    hB2 hτle hB3

/-- Expected candidate-set size bound across all `0 < c` using the scaled clamped cutoff
and any `w₀`-matching partition of `orderedPairFinset K`. -/
theorem expected_card_candidateRankSet_appendix_max_le {ΩU ΩV D U : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    (μU : Measure ΩU) (μV : Measure ΩV) [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {K V w₀ : ℕ} (hK : 2 ≤ K) (hV : 1 ≤ V) (hw₀ : 1 ≤ w₀)
    (M_all : Fin w₀ → Finset (Fin K × Fin K))
    (hM_match : ∀ l, IsPairMatching (M_all l))
    (hM_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M_all l₁) (M_all l₂))
    (hM_union : Finset.univ.biUnion M_all = orderedPairFinset K)
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : ΩU → D) (v : ΩV → Fin V → U)
    (θ₀ : Fin K → ℝ) {c Δmin : ℝ} (hc : 0 < c) (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (vBarSq : ℝ≥0) (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hH_meas : ∀ b : Fin V, Measurable fun p : ΩU × ΩV ↦ H (d p.1) (v p.2 b))
    (hθhat_meas : Measurable fun ωU : ΩU ↦ θhat (d ωU))
    (hInj : ∀ᵐ p ∂(μU.prod μV), ∀ b : Fin V, Function.Injective (H (d p.1) (v p.2 b)))
    (hB2 : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (i j : Fin K), i ≠ j →
      HasSubgaussianMGF
        (fun ωV ↦ (H (d ωU) (v ωV b) i - H (d ωU) (v ωV b) j) - (θ₀ i - θ₀ j))
        (τSq i j) μV)
    (hτle : ∀ i j : Fin K, i ≠ j → τSq i j ≤ τBarSq)
    (hB3 : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (M : Finset (Fin K × Fin K)), IsPairMatching M →
      iIndepFun
        (fun (p : M) ωV ↦
          (H (d ωU) (v ωV b) p.1.1 - H (d ωU) (v ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    ∫ p, (#(candidateRankSet H θhat c (d p.1) (v p.2)) : ℝ) ∂(μU.prod μV) ≤
      ∫ ωU, expectedSizeBoundRHS K θhat (d ωU) (expectedSizeRate K w₀ Δmin τBarSq)
        (expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq) ∂μU := by
  classical
  have hinj₀ : Function.Injective θ₀ := injective_of_min_gap hΔ hgap
  let rate : ℝ := expectedSizeRate K w₀ Δmin τBarSq
  let gtilde : ℝ := expectedSizeCutoffAppendixMax K V w₀ c Δmin vBarSq τBarSq
  have hrate_pos : 0 < rate := expectedSizeRate_pos hK hw₀ hΔ hτ
  have hIntLHS := integrable_card_candidateRankSet (μ := μU.prod μV) (c := c) hH_meas
    (hθhat_meas.comp measurable_fst)
  have hIntRHS := integrable_expectedSizeBoundRHS (μU := μU) hθhat_meas hrate_pos.le gtilde
  have hV_le_exp : (V : ℝ) ≤ Real.exp (rate * gtilde) := by
    have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
    have hC4_gt1 : 1 < expectedSizeC4Max c Δmin vBarSq := one_lt_expectedSizeC4Max hc Δmin vBarSq
    have hw_pos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr hw₀
    have hτ_pos : (0 : ℝ) < (τBarSq : ℝ) := NNReal.coe_pos.mpr hτ
    let C₁ : ℝ := Δmin ^ 2 / (2 * (w₀ : ℝ) * (τBarSq : ℝ))
    have hC₁_nn : 0 ≤ C₁ * (c / 2) := mul_nonneg (by positivity) (by linarith)
    have hprod_eq : rate * gtilde =
        C₁ * (c / 2) + Real.log (expectedSizeC4Max c Δmin vBarSq) + Real.log (V : ℝ) := by
      dsimp [rate, gtilde, C₁]
      rw [expectedSizeCutoffAppendixMax_def, mul_div_cancel₀ _ hrate_pos.ne']
    rw [hprod_eq, Real.exp_add, Real.exp_add,
      Real.exp_log (by linarith : 0 < expectedSizeC4Max c Δmin vBarSq), Real.exp_log hV_pos]
    have hexp_ge1 : 1 ≤ Real.exp (C₁ * (c / 2)) := Real.one_le_exp hC₁_nn
    have hprod_ge1 : 1 ≤ Real.exp (C₁ * (c / 2)) * expectedSizeC4Max c Δmin vBarSq := by nlinarith
    nlinarith
  rw [MeasureTheory.integral_prod _ hIntLHS]
  refine integral_mono_ae hIntLHS.integral_prod_left hIntRHS ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hInj, hB2, hB3] with ωU hInjU hB2U hB3U
  refine cond_expected_card_le_of_single_inv_bound μV hK hw₀ H θhat (d ωU) v θ₀ hinj₀ c Δmin
    τBarSq hΔ hτ gtilde (fun b ↦ (hH_meas b).comp (measurable_const.prodMk measurable_id))
    hInjU ?_ hV_le_exp
  intro R _ b
  let S := inversionSet θ₀ R
  let M_S : Fin w₀ → Finset (Fin K × Fin K) := fun l ↦ M_all l ∩ S
  have hS_sub : S ⊆ orderedPairFinset K :=
    subset_orderedPairFinset_of_isOrderedEdgeSet (isOrderedEdgeSet_inversionSet θ₀ R)
  have hMS_union : Finset.univ.biUnion M_S = S := by
    ext p; simp only [M_S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    refine ⟨fun ⟨_, _, hpS⟩ ↦ hpS, fun hpS ↦ ?_⟩
    have hpU := hS_sub hpS; rw [← hM_union, Finset.mem_biUnion] at hpU
    obtain ⟨l, _, hpl⟩ := hpU; exact ⟨l, hpl, hpS⟩
  have hsub_ev : {ωV | rankVector (H (d ωU) (v ωV b)) = R} ⊆
      {ωV | ∀ p ∈ S,
        (H (d ωU) (v ωV b) p.1 - H (d ωU) (v ωV b) p.2) * (θ₀ p.1 - θ₀ p.2) < 0} := by
    intro ωV hωV p hp
    have hp_mm : p ∈ mismatchSet (fun _ : Unit ↦ θ₀) () R :=
      mem_mismatchSet_iff.mpr (mem_inversionSet_iff.mp hp)
    exact sign_flip_of_mem_mismatchSet_of_rankVector_eq hωV hp_mm
  have hgood₀ : ∀ p ∈ S, |(θ₀ p.1 - θ₀ p.2) - (θ₀ p.1 - θ₀ p.2)| < |θ₀ p.1 - θ₀ p.2| / 2 :=
    fun p hp ↦ by
      have hpos : 0 < |θ₀ p.1 - θ₀ p.2| :=
        hΔ.trans_le (hgap p.1 p.2 (mem_inversionSet_iff.mp hp).1.ne)
      simp only [sub_self, abs_zero]; linarith
  have hbound := prob_mismatch_of_goodGap_le μV hw₀ (fun ωV ↦ H (d ωU) (v ωV b)) θ₀ θ₀
    S M_S (fun _ ↦ Finset.inter_subset_right)
    (fun l₁ l₂ hne ↦ (hM_disj l₁ l₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left)
    hMS_union hΔ (fun p hp ↦ hgap p.1 p.2 (mem_inversionSet_iff.mp hp).1.ne) hgood₀
    τSq τBarSq hτ (fun p hp ↦ hB2U b p.1 p.2 (mem_inversionSet_iff.mp hp).1.ne)
    (fun p hp ↦ hτle p.1 p.2 (mem_inversionSet_iff.mp hp).1.ne)
    (fun l ↦ hB3U b (M_S l) ((hM_match l).subset Finset.inter_subset_left))
  refine (measureReal_mono hsub_ev (measure_ne_top μV _)).trans (hbound.trans_eq ?_)
  congr 1; ring

/-- Expected candidate-set size bound for `2 ≤ c` using the scaled cutoff and any
`w₀`-matching partition of `orderedPairFinset K`. -/
theorem expected_card_candidateRankSet_appendix_le {ΩU ΩV D U : Type*}
    [MeasurableSpace ΩU] [MeasurableSpace ΩV]
    (μU : Measure ΩU) (μV : Measure ΩV) [IsProbabilityMeasure μU] [IsProbabilityMeasure μV]
    {K V w₀ : ℕ} (hK : 2 ≤ K) (hV : 1 ≤ V) (hw₀ : 1 ≤ w₀)
    (M_all : Fin w₀ → Finset (Fin K × Fin K))
    (hM_match : ∀ l, IsPairMatching (M_all l))
    (hM_disj : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (M_all l₁) (M_all l₂))
    (hM_union : Finset.univ.biUnion M_all = orderedPairFinset K)
    (H : D → U → Fin K → ℝ) (θhat : D → Fin K → ℝ) (d : ΩU → D) (v : ΩV → Fin V → U)
    (θ₀ : Fin K → ℝ) {c Δmin : ℝ} (hc : 2 ≤ c) (hΔ : 0 < Δmin)
    (hgap : ∀ i j : Fin K, i ≠ j → Δmin ≤ |θ₀ i - θ₀ j|)
    (vBarSq : ℝ≥0) (τSq : Fin K → Fin K → ℝ≥0) (τBarSq : ℝ≥0) (hτ : 0 < τBarSq)
    (hH_meas : ∀ b : Fin V, Measurable fun p : ΩU × ΩV ↦ H (d p.1) (v p.2 b))
    (hθhat_meas : Measurable fun ωU : ΩU ↦ θhat (d ωU))
    (hInj : ∀ᵐ p ∂(μU.prod μV), ∀ b : Fin V, Function.Injective (H (d p.1) (v p.2 b)))
    (hB2 : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (i j : Fin K), i ≠ j →
      HasSubgaussianMGF
        (fun ωV ↦ (H (d ωU) (v ωV b) i - H (d ωU) (v ωV b) j) - (θ₀ i - θ₀ j))
        (τSq i j) μV)
    (hτle : ∀ i j : Fin K, i ≠ j → τSq i j ≤ τBarSq)
    (hB3 : ∀ᵐ ωU ∂μU, ∀ (b : Fin V) (M : Finset (Fin K × Fin K)), IsPairMatching M →
      iIndepFun
        (fun (p : M) ωV ↦
          (H (d ωU) (v ωV b) p.1.1 - H (d ωU) (v ωV b) p.1.2) - (θ₀ p.1.1 - θ₀ p.1.2)) μV) :
    ∫ p, (#(candidateRankSet H θhat c (d p.1) (v p.2)) : ℝ) ∂(μU.prod μV) ≤
      ∫ ωU, expectedSizeBoundRHS K θhat (d ωU) (expectedSizeRate K w₀ Δmin τBarSq)
        (expectedSizeCutoffAppendix K V w₀ c Δmin vBarSq τBarSq) ∂μU := by
  simp_rw [← expectedSizeCutoffAppendixMax_eq_expectedSizeCutoffAppendix hc]
  exact expected_card_candidateRankSet_appendix_max_le μU μV hK hV hw₀ M_all hM_match hM_disj
    hM_union H θhat d v θ₀ (by linarith) hΔ hgap vBarSq τSq τBarSq hτ hH_meas hθhat_meas
    hInj hB2 hτle hB3

end AppendixBound

end Papers.arxiv_2512_00316
