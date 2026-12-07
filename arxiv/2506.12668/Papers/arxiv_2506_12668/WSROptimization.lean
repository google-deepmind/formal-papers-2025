module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibo Zhang, Bruno Clerckx, David Vargas,
"SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems", arXiv:2506.12668 (v2), https://arxiv.org/abs/2506.12668v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_12668.Defs
public import PaperLib.InformationTheory.Entropy.ConstellationChannel
public import PaperLib.Optimization.VariationalAnalysis.FiniteMinSubdiff
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Sum-Rate Optimization for SIC-Free and SIC-Based RSMA (`arXiv:2506.12668v2`)

Formalization of Section IV-A (`\label{Section_precoding_opt}` / Weighted Sum-Rate Optimization)
and Appendix A of Sibo Zhang, Bruno Clerckx, and David Vargas,
*SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems* (`arXiv:2506.12668v2`, `main.tex`).

## Main declarations

- `Papers.arxiv_2506_12668.weightedCommonSum_le_of_isFeasibleCommonAlloc`,
  `Papers.arxiv_2506_12668.weightedCommonSum_le_of_isSubFeasibleCommonAlloc`,
  `Papers.arxiv_2506_12668.wsrObj_le_singleUserCommonAlloc`,
  `Papers.arxiv_2506_12668.weightedCommonSum_eq_iff_singleUserCommonAlloc`: single-user common
  stream rate allocation upper bounds and strict-maximum uniqueness.
- `Papers.arxiv_2506_12668.wsr_lemma`, `Papers.arxiv_2506_12668.wsr_lemma_subFeasible`:
  Appendix A Lemma 1 and relaxed Problem $\mathcal{P}_8$ optimality and
  uniqueness.
- `Papers.arxiv_2506_12668.IsWSROptimal`, `Papers.arxiv_2506_12668.IsReducedWSROptimal`,
  `Papers.arxiv_2506_12668.wsr_prop`,
  `Papers.arxiv_2506_12668.isWSROptimal_singleUserCommonAlloc_iff_isReducedWSROptimal`,
  `Papers.arxiv_2506_12668.reducedWSR_uniform_weight_counterexample`,
  `wsr_optimality_nonvacuity_witness`: Proposition 1, equivalence between Problems
  $\mathcal{P}_1$ and $\mathcal{P}_2$,
  witness for the printed private-rate weight subscript in Eq. (21), and non-vacuity witness.
- `Papers.arxiv_2506_12668.pairwiseExpWeight`,
  `Papers.arxiv_2506_12668.pairwiseExpWeightSum`,
  `Papers.arxiv_2506_12668.pairwiseSoftmaxWeight`,
  `Papers.arxiv_2506_12668.pairwiseRankOneTerm`,
  `Papers.arxiv_2506_12668.approxCondEntropyGrad`,
  `Papers.arxiv_2506_12668.frobInnerCLM`,
  `Papers.arxiv_2506_12668.hasFDerivAt_rsmaCondEntropyApprox`,
  `Papers.arxiv_2506_12668.rsmaCondEntropyGrad_col_mem_span_channel`: Eqs. (22)–(23) gradient of
  the approximate conditional entropy, real Fréchet differential formula, and column-span property.
- `Papers.arxiv_2506_12668.wsrSubgradient`, `Papers.arxiv_2506_12668.wsrSubgradient_mem`,
  `Papers.arxiv_2506_12668.mem_clarkeGradSubdiff_reducedWSR`,
  `Papers.arxiv_2506_12668.clarkeGradSubdiff_reducedWSR_eq_convexHull`: Eq. (24) WSR Clarke
  subgradient membership and exact active-branch convex-hull characterization via
  `VariationalAnalysis.clarkeGradSubdiff`.
- `Papers.arxiv_2506_12668.frobProject`, `Papers.arxiv_2506_12668.psgaUpdate`,
  `Papers.arxiv_2506_12668.IsBacktrackingStepSize`,
  `Papers.arxiv_2506_12668.backtrackingStepSize`,
  `Papers.arxiv_2506_12668.backtrackingStepSize_satisfies`,
  `Papers.arxiv_2506_12668.hasFDerivAt_frobProject`,
  `Papers.arxiv_2506_12668.exists_backtrackingStepSize_pos_of_grad`,
  `Papers.arxiv_2506_12668.psgaSeq`, `Papers.arxiv_2506_12668.psga_obj_monotone`,
  `Papers.arxiv_2506_12668.psga_obj_tendsto_of_bddAbove`,
  `Papers.arxiv_2506_12668.psga_stopping_criterion_eventually`,
  `Papers.arxiv_2506_12668.psga_rsma_precoder_tendsto`,
  `psga_rsma_precoder_nonvacuity_witness`: Algorithms 1 and 2 projection, constructive line search,
  first-order Armijo ascent guarantee, convergence, and non-vacuity witness.
-/

public section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace Topology Pointwise
open Finset Filter

namespace Papers.arxiv_2506_12668

variable {K nT M S : ℕ} {α V H : Type*}

/-! ### Joint and Reduced WSR Optimality ($\mathcal{P}_1$, $\mathcal{P}_2$, $\mathcal{P}_8$,
  Lemma 1, Proposition 1) -/

section WSROptimality

private lemma weight_le_of_strict_max {u : Fin K → ℝ} {i : Fin K}
    (hu : ∀ j : Fin K, j ≠ i → u j < u i) (k : Fin K) : u k ≤ u i := by
  by_cases hk : k = i
  · exact hk ▸ le_rfl
  · exact le_of_lt (hu k hk)

/-- If user `i` has maximum weight (`∀ k, u k ≤ u i`), then for any feasible common rate
allocation `c` with total rate `Rc`, the weighted common rate sum `∑ k, u k * c k` is at most
`u i * Rc`. -/
theorem weightedCommonSum_le_of_isFeasibleCommonAlloc {u c : Fin K → ℝ} {Rc : ℝ} {i : Fin K}
    (hu : ∀ k : Fin K, u k ≤ u i) (hc : IsFeasibleCommonAlloc Rc c) :
    ∑ k : Fin K, u k * c k ≤ u i * Rc :=
  calc
    ∑ k : Fin K, u k * c k ≤ ∑ k : Fin K, u i * c k :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hu k) (hc.nonneg k)
    _ = u i * ∑ k : Fin K, c k := (Finset.mul_sum Finset.univ c (u i)).symm
    _ = u i * Rc := by rw [hc.sum_eq]

/-- If user `i` has non-negative maximum weight (`∀ k, u k ≤ u i` and `0 ≤ u i`), then for any
sub-feasible common rate allocation `c`, the weighted common rate sum `∑ k, u k * c k` is at most
`u i * Rc`. -/
theorem weightedCommonSum_le_of_isSubFeasibleCommonAlloc {u c : Fin K → ℝ} {Rc : ℝ} {i : Fin K}
    (hu : ∀ k : Fin K, u k ≤ u i) (hui : 0 ≤ u i) (hc : IsSubFeasibleCommonAlloc Rc c) :
    ∑ k : Fin K, u k * c k ≤ u i * Rc := by
  rw [isSubFeasibleCommonAlloc_iff] at hc
  calc
    ∑ k : Fin K, u k * c k ≤ ∑ k : Fin K, u i * c k :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hu k) (hc.1 k)
    _ = u i * ∑ k : Fin K, c k := (Finset.mul_sum Finset.univ c (u i)).symm
    _ ≤ u i * Rc := mul_le_mul_of_nonneg_left hc.2 hui

/-- If user `i` has maximum weight (`∀ k, u k ≤ u i`), then replacing any feasible common rate
allocation `c` by `singleUserCommonAlloc Rc i` can only increase or preserve the WSR objective. -/
theorem wsrObj_le_singleUserCommonAlloc {u Rp c : Fin K → ℝ} {Rc : ℝ} {i : Fin K}
    (hu : ∀ k : Fin K, u k ≤ u i) (hc : IsFeasibleCommonAlloc Rc c) :
    wsrObj u Rp c ≤ wsrObj u Rp (singleUserCommonAlloc Rc i) := by
  rw [wsrObj_eq_add, wsrObj_singleUserCommonAlloc, reducedWSRObj_def]
  linarith [weightedCommonSum_le_of_isFeasibleCommonAlloc hu hc]

/-- When user `i` has strictly largest weight (`∀ j ≠ i, u j < u i`), a feasible common rate
allocation `c` achieves the maximum weighted common rate sum `u i * Rc` if and only if
`c = singleUserCommonAlloc Rc i`. -/
theorem weightedCommonSum_eq_iff_singleUserCommonAlloc {u c : Fin K → ℝ} {Rc : ℝ} {i : Fin K}
    (hu : ∀ j : Fin K, j ≠ i → u j < u i) (hc : IsFeasibleCommonAlloc Rc c) :
    ∑ k : Fin K, u k * c k = u i * Rc ↔ c = singleUserCommonAlloc Rc i := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, sum_mul_singleUserCommonAlloc]⟩
  have hdiff_zero : ∑ k : Fin K, (u i - u k) * c k = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc.sum_eq, heq, sub_self]
  have hterm_zero : ∀ k ∈ (Finset.univ : Finset (Fin K)), (u i - u k) * c k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (weight_le_of_strict_max hu k)) (hc.nonneg k)).mp hdiff_zero
  have hne_zero : ∀ j : Fin K, j ≠ i → c j = 0 := fun j hj ↦ by
    rcases mul_eq_zero.mp (hterm_zero j (Finset.mem_univ j)) with hsub | hcj
    · linarith [hu j hj]
    · exact hcj
  have hci : c i = Rc := by
    rw [← hc.sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ x ∈ Finset.univ.erase i, c x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hne_zero j (Finset.ne_of_mem_erase hj)
    linarith
  ext k
  rw [singleUserCommonAlloc_apply]
  split_ifs with hk
  · exact hk ▸ hci
  · exact hne_zero k hk

/-- Appendix A Lemma 1: if user `i` has strictly largest weight
(`∀ j ≠ i, u j < u i`), then for any fixed precoder and feasible common rate allocation `c`,
`singleUserCommonAlloc Rc i` maximizes the WSR objective and is the unique optimal common rate
allocation. -/
theorem wsr_lemma {u Rp c : Fin K → ℝ} {Rc : ℝ} {i : Fin K}
    (hu : ∀ j : Fin K, j ≠ i → u j < u i) (hc : IsFeasibleCommonAlloc Rc c) :
    wsrObj u Rp c ≤ wsrObj u Rp (singleUserCommonAlloc Rc i) ∧
      (wsrObj u Rp c = wsrObj u Rp (singleUserCommonAlloc Rc i) ↔
        c = singleUserCommonAlloc Rc i) := by
  refine ⟨wsrObj_le_singleUserCommonAlloc (weight_le_of_strict_max hu) hc, ?_⟩
  rw [wsrObj_eq_add, wsrObj_singleUserCommonAlloc, reducedWSRObj_def, add_right_cancel_iff]
  exact weightedCommonSum_eq_iff_singleUserCommonAlloc hu hc

/-- Problem $\mathcal{P}_8$ (relaxed sub-feasibility `∑ k, c k ≤ Rc` and `c ≥ 0`): if user `i` has
strictly largest and positive weight (`∀ j ≠ i, u j < u i` and `0 < u i`), then `∑ k, u k * c k` is
bounded above by `u i * Rc`, with equality if and only if `c = singleUserCommonAlloc Rc i`. -/
theorem wsr_lemma_subFeasible {u c : Fin K → ℝ} {Rc : ℝ} {i : Fin K}
    (hu : ∀ j : Fin K, j ≠ i → u j < u i) (hui : 0 < u i)
    (hc : IsSubFeasibleCommonAlloc Rc c) :
    ∑ k : Fin K, u k * c k ≤ u i * Rc ∧
      (∑ k : Fin K, u k * c k = u i * Rc ↔ c = singleUserCommonAlloc Rc i) := by
  have hle := weight_le_of_strict_max hu
  refine ⟨weightedCommonSum_le_of_isSubFeasibleCommonAlloc hle hui.le hc,
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h, sum_mul_singleUserCommonAlloc]⟩⟩
  rw [isSubFeasibleCommonAlloc_iff] at hc
  have hsum_le : ∑ k : Fin K, u k * c k ≤ u i * ∑ k : Fin K, c k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (hc.1 k)
  exact (weightedCommonSum_eq_iff_singleUserCommonAlloc hu
    (isFeasibleCommonAlloc_iff.mpr ⟨hc.1, by nlinarith [hc.2]⟩)).mp heq

/-- Joint optimality predicate for WSR maximization ($\mathcal{P}_1$): `(Pstar, cstar)` satisfies
the transmit power budget `frobSq Pstar ≤ PT`, common rate allocation feasibility
`IsFeasibleCommonAlloc (Rc Pstar) cstar`, and achieves at least as large a WSR value as any feasible
pair `(P, c)`. -/
@[expose] def IsWSROptimal (u : Fin K → ℝ) (frobSq : α → ℝ) (PT : ℝ) (Rc : α → ℝ)
    (Rp : α → Fin K → ℝ) (Pstar : α) (cstar : Fin K → ℝ) : Prop :=
  frobSq Pstar ≤ PT ∧
    IsFeasibleCommonAlloc (Rc Pstar) cstar ∧
    ∀ (P : α) (c : Fin K → ℝ),
      frobSq P ≤ PT → IsFeasibleCommonAlloc (Rc P) c →
        wsrObj u (Rp P) c ≤ wsrObj u (Rp Pstar) cstar

theorem isWSROptimal_def (u : Fin K → ℝ) (frobSq : α → ℝ) (PT : ℝ) (Rc : α → ℝ)
    (Rp : α → Fin K → ℝ) (Pstar : α) (cstar : Fin K → ℝ) :
    IsWSROptimal u frobSq PT Rc Rp Pstar cstar =
      (frobSq Pstar ≤ PT ∧
        IsFeasibleCommonAlloc (Rc Pstar) cstar ∧
        ∀ (P : α) (c : Fin K → ℝ),
          frobSq P ≤ PT → IsFeasibleCommonAlloc (Rc P) c →
            wsrObj u (Rp P) c ≤ wsrObj u (Rp Pstar) cstar) := by rfl

@[simp, grind =]
theorem isWSROptimal_iff {u : Fin K → ℝ} {frobSq : α → ℝ} {PT : ℝ} {Rc : α → ℝ}
    {Rp : α → Fin K → ℝ} {Pstar : α} {cstar : Fin K → ℝ} :
    IsWSROptimal u frobSq PT Rc Rp Pstar cstar ↔
      frobSq Pstar ≤ PT ∧
        IsFeasibleCommonAlloc (Rc Pstar) cstar ∧
        ∀ (P : α) (c : Fin K → ℝ),
          frobSq P ≤ PT → IsFeasibleCommonAlloc (Rc P) c →
            wsrObj u (Rp P) c ≤ wsrObj u (Rp Pstar) cstar := by rfl

/-- Proposition 1: if `i` is a maximum-weight user (`∀ k, u k ≤ u i`) and
`(Pstar, cstar)` is an optimal solution of the joint WSR problem $\mathcal{P}_1$, then
`(Pstar, singleUserCommonAlloc (Rc Pstar) i)` is also an optimal solution of $\mathcal{P}_1$ and
achieves the exact same optimal WSR value. -/
theorem wsr_prop {u : Fin K → ℝ} {frobSq : α → ℝ} {PT : ℝ} {Rc : α → ℝ}
    {Rp : α → Fin K → ℝ} {Pstar : α} {cstar : Fin K → ℝ} {i : Fin K}
    (hu : ∀ k : Fin K, u k ≤ u i)
    (hopt : IsWSROptimal u frobSq PT Rc Rp Pstar cstar) :
    IsWSROptimal u frobSq PT Rc Rp Pstar (singleUserCommonAlloc (Rc Pstar) i) ∧
      wsrObj u (Rp Pstar) (singleUserCommonAlloc (Rc Pstar) i) =
        wsrObj u (Rp Pstar) cstar := by
  rcases hopt with ⟨hPstar, hcstar, hmax⟩
  have hsingle := isFeasibleCommonAlloc_singleUserCommonAlloc hcstar.rate_nonneg i
  have heq : wsrObj u (Rp Pstar) (singleUserCommonAlloc (Rc Pstar) i) =
      wsrObj u (Rp Pstar) cstar :=
    le_antisymm (hmax Pstar (singleUserCommonAlloc (Rc Pstar) i) hPstar hsingle)
      (wsrObj_le_singleUserCommonAlloc hu hcstar)
  exact ⟨⟨hPstar, hsingle, fun P c hP hc ↦ heq ▸ hmax P c hP hc⟩, heq⟩

/-- Optimality predicate for the reduced WSR precoder problem $\mathcal{P}_2$ after eliminating
the common rate allocation vector `c` in favor of a maximum-weight user `i`. -/
@[expose] def IsReducedWSROptimal (u : Fin K → ℝ) (i : Fin K) (frobSq : α → ℝ) (PT : ℝ)
    (Rc : α → ℝ) (Rp : α → Fin K → ℝ) (Pstar : α) : Prop :=
  frobSq Pstar ≤ PT ∧
    ∀ P : α, frobSq P ≤ PT →
      reducedWSRObj u i (Rc P) (Rp P) ≤ reducedWSRObj u i (Rc Pstar) (Rp Pstar)

theorem isReducedWSROptimal_def (u : Fin K → ℝ) (i : Fin K) (frobSq : α → ℝ) (PT : ℝ)
    (Rc : α → ℝ) (Rp : α → Fin K → ℝ) (Pstar : α) :
    IsReducedWSROptimal u i frobSq PT Rc Rp Pstar =
      (frobSq Pstar ≤ PT ∧
        ∀ P : α, frobSq P ≤ PT →
          reducedWSRObj u i (Rc P) (Rp P) ≤ reducedWSRObj u i (Rc Pstar) (Rp Pstar)) := by rfl

@[simp, grind =]
theorem isReducedWSROptimal_iff {u : Fin K → ℝ} {i : Fin K} {frobSq : α → ℝ} {PT : ℝ}
    {Rc : α → ℝ} {Rp : α → Fin K → ℝ} {Pstar : α} :
    IsReducedWSROptimal u i frobSq PT Rc Rp Pstar ↔
      frobSq Pstar ≤ PT ∧
        ∀ P : α, frobSq P ≤ PT →
          reducedWSRObj u i (Rc P) (Rp P) ≤ reducedWSRObj u i (Rc Pstar) (Rp Pstar) := by rfl

/-- Equivalence between joint WSR optimality ($\mathcal{P}_1$) of
`(Pstar, singleUserCommonAlloc (Rc Pstar) i)` and reduced WSR optimality ($\mathcal{P}_2$) of
`Pstar` when `i` is a maximum-weight user and achievable common rates are non-negative on the
power-feasible set. -/
theorem isWSROptimal_singleUserCommonAlloc_iff_isReducedWSROptimal
    {u : Fin K → ℝ} {i : Fin K} {frobSq : α → ℝ} {PT : ℝ}
    {Rc : α → ℝ} {Rp : α → Fin K → ℝ} {Pstar : α}
    (hu : ∀ k : Fin K, u k ≤ u i) (hRc : ∀ P : α, frobSq P ≤ PT → 0 ≤ Rc P) :
    IsWSROptimal u frobSq PT Rc Rp Pstar (singleUserCommonAlloc (Rc Pstar) i) ↔
      IsReducedWSROptimal u i frobSq PT Rc Rp Pstar := by
  refine ⟨fun ⟨hPstar, _, hmax⟩ ↦ ⟨hPstar, fun P hP ↦ ?_⟩, fun ⟨hPstar, hmax⟩ ↦
    ⟨hPstar, isFeasibleCommonAlloc_singleUserCommonAlloc (hRc Pstar hPstar) i, fun P c hP hc ↦ ?_⟩⟩
  · simpa only [wsrObj_singleUserCommonAlloc] using
      hmax P (singleUserCommonAlloc (Rc P) i) hP
        (isFeasibleCommonAlloc_singleUserCommonAlloc (hRc P hP) i)
  · calc
      wsrObj u (Rp P) c ≤ wsrObj u (Rp P) (singleUserCommonAlloc (Rc P) i) :=
        wsrObj_le_singleUserCommonAlloc hu hc
      _ = reducedWSRObj u i (Rc P) (Rp P) := wsrObj_singleUserCommonAlloc u (Rp P) (Rc P) i
      _ ≤ reducedWSRObj u i (Rc Pstar) (Rp Pstar) := hmax P hP
      _ = wsrObj u (Rp Pstar) (singleUserCommonAlloc (Rc Pstar) i) :=
        (wsrObj_singleUserCommonAlloc u (Rp Pstar) (Rc Pstar) i).symm

/-- Case-1 witness for Problem $\mathcal{P}_2$: the printed formula
$u_{k'} R_{\mathrm{c}} + \sum_{k \in \mathcal{K}} u_{k'} R_{\mathrm{p}, k}$ with uniform weight
$u_{k'}$ inside the private-rate sum differs from the true single-user reduced WSR
`wsrObj u Rp (singleUserCommonAlloc Rc 0)` even under all standing domain hypotheses
(`∀ k, 0 < u k`, `∀ k, 0 ≤ Rp k`, `0 ≤ Rc`, and `∀ k, u k ≤ u 0`). -/
theorem reducedWSR_uniform_weight_counterexample :
    ∃ (u Rp : Fin 2 → ℝ) (Rc : ℝ),
      (∀ k : Fin 2, 0 < u k) ∧
        (∀ k : Fin 2, 0 ≤ Rp k) ∧
        0 ≤ Rc ∧
        (∀ k : Fin 2, u k ≤ u 0) ∧
        u 0 * Rc + (∑ k : Fin 2, u 0 * Rp k) ≠
          wsrObj u Rp (singleUserCommonAlloc Rc 0) := by
  refine ⟨![2, 1], ![1, 3], 4,
    fun k ↦ by fin_cases k <;> norm_num,
    fun k ↦ by fin_cases k <;> norm_num,
    by norm_num,
    fun k ↦ by fin_cases k <;> norm_num, ?_⟩
  rw [wsrObj_singleUserCommonAlloc, reducedWSRObj_def]
  simp [Fin.sum_univ_two]

/-- Unconditional non-degenerate joint-hypothesis witness for WSR optimality (`IsWSROptimal`,
`IsReducedWSROptimal`, `wsr_prop`, and
`isWSROptimal_singleUserCommonAlloc_iff_isReducedWSROptimal`) on a two-antenna, two-user RSMA
system (`nT = 2`, `K = 2`, `PT = 1`) with non-SDMA precoder `Pstar`, strictly positive unequal
weights `u`, and nontrivial continuous rate functions `Rc`, `Rp`. -/
theorem wsr_optimality_nonvacuity_witness :
    ∃ (u : Fin 2 → ℝ) (Rc : RSMAPrecoder 2 2 → ℝ)
      (Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ) (Pstar : RSMAPrecoder 2 2),
      (∀ k : Fin 2, 0 < u k) ∧
        (∀ j : Fin 2, j ≠ 0 → u j < u 0) ∧
        (∀ k : Fin 2, u k ≤ u 0) ∧
        (∀ P : RSMAPrecoder 2 2, P.frobNormSq ≤ 1 → 0 ≤ Rc P) ∧
        (∀ P : RSMAPrecoder 2 2, ∀ k : Fin 2, 0 ≤ Rp P k) ∧
        0 < Pstar.frobNormSq ∧
        0 < Rc Pstar ∧
        ¬ Pstar.isSDMA ∧
        IsWSROptimal u RSMAPrecoder.frobNormSq 1 Rc Rp Pstar
          (singleUserCommonAlloc (Rc Pstar) 0) ∧
        IsReducedWSROptimal u 0 RSMAPrecoder.frobNormSq 1 Rc Rp Pstar := by
  let u : Fin 2 → ℝ := ![2, 1]
  let Rc : RSMAPrecoder 2 2 → ℝ := fun P ↦ P.frobNormSq
  let Rp : RSMAPrecoder 2 2 → Fin 2 → ℝ :=
    fun P k ↦ if k = 0 then 1 + P.frobNormSq else 2 + P.frobNormSq
  let Pstar : RSMAPrecoder 2 2 :=
    ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]]⟩
  have hPstar_sq : Pstar.frobNormSq = 1 := by
    rw [RSMAPrecoder.frobNormSq_def, Fin.sum_univ_two]
    simp only [vecNormSq_def, Fin.sum_univ_two, Pstar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.normSq_zero, add_zero, zero_add]
    norm_num [Complex.normSq_apply]
  have hu_pos : ∀ k : Fin 2, 0 < u k := fun k ↦ by fin_cases k <;> norm_num [u]
  have hu_strict : ∀ j : Fin 2, j ≠ 0 → u j < u 0 := fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · norm_num [u]
  have hu_max : ∀ k : Fin 2, u k ≤ u 0 := fun k ↦ by fin_cases k <;> norm_num [u]
  have hRc_nonneg : ∀ P : RSMAPrecoder 2 2, P.frobNormSq ≤ 1 → 0 ≤ Rc P :=
    fun P _ ↦ P.frobNormSq_nonneg
  have hRp_nonneg : ∀ P : RSMAPrecoder 2 2, ∀ k : Fin 2, 0 ≤ Rp P k := fun P k ↦ by
    have hnn := P.frobNormSq_nonneg
    dsimp only [Rp]
    split_ifs <;> linarith
  have hnot_sdma : ¬ Pstar.isSDMA := by
    rw [RSMAPrecoder.isSDMA_iff]
    intro h0
    have hval := congrFun h0 0
    simp [Pstar] at hval
  have hred : IsReducedWSROptimal u 0 RSMAPrecoder.frobNormSq 1 Rc Rp Pstar := by
    refine ⟨le_of_eq hPstar_sq, fun P hP ↦ ?_⟩
    simp only [reducedWSRObj_def, Fin.sum_univ_two, u, Rc, Rp, hPstar_sq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    linarith
  have hwsr : IsWSROptimal u RSMAPrecoder.frobNormSq 1 Rc Rp Pstar
      (singleUserCommonAlloc (Rc Pstar) 0) :=
    (isWSROptimal_singleUserCommonAlloc_iff_isReducedWSROptimal hu_max hRc_nonneg).mpr hred
  exact ⟨u, Rc, Rp, Pstar, hu_pos, hu_strict, hu_max, hRc_nonneg, hRp_nonneg,
    by rw [hPstar_sq]; norm_num, by dsimp only [Rc]; rw [hPstar_sq]; norm_num,
    hnot_sdma, hwsr, hred⟩

end WSROptimality

/-! ### Gradient of Approximate Conditional Entropy & Fréchet / Wirtinger Bridge (Eqs. (22)–(23)) -/

section ApproxCondEntropyGrad

open scoped Matrix.Norms.Frobenius

private lemma misoInner_eq_star_dotProduct (h : Fin nT → ℂ) (p : Fin nT → ℂ) :
    misoInner h p = star h ⬝ᵥ p := by
  rw [misoInner_def]; rfl

/-- Pairwise exponential distance weight
$w_{m,l}(\mathbf{P}) = \exp\bigl(-|\mathbf{h}^H \mathbf{P} \mathbf{d}_{m,l}|^2 / (2\sigma^2)\bigr)$
in Eq. (23) of `arXiv:2506.12668v2`, bridged to `InformationTheory.pairwiseExpWeight`. -/
noncomputable abbrev pairwiseExpWeight (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m l : Fin M) : ℝ :=
  InformationTheory.pairwiseExpWeight h P d σSq m l

theorem pairwiseExpWeight_def (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m l : Fin M) :
    pairwiseExpWeight h P d σSq m l =
      Real.exp (-Complex.normSq (misoInner h (P.mulVec (d m l))) / (2 * σSq)) := by
  rw [pairwiseExpWeight, InformationTheory.pairwiseExpWeight_def, misoInner_eq_star_dotProduct]

theorem pairwiseExpWeight_pos (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m l : Fin M) :
    0 < pairwiseExpWeight h P d σSq m l :=
  InformationTheory.pairwiseExpWeight_pos h P d σSq m l

/-- Denominator sum $\sum_{l=1}^{M} w_{m,l}(\mathbf{P})$ of pairwise exponential weights
for transmitted symbol `m` (Eq. (23)), bridged to `InformationTheory.pairwiseExpWeightSum`. -/
noncomputable abbrev pairwiseExpWeightSum (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m : Fin M) : ℝ :=
  InformationTheory.pairwiseExpWeightSum h P d σSq m

theorem pairwiseExpWeightSum_def (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m : Fin M) :
    pairwiseExpWeightSum h P d σSq m = ∑ l : Fin M, pairwiseExpWeight h P d σSq m l := rfl

theorem pairwiseExpWeightSum_pos (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m : Fin M) :
    0 < pairwiseExpWeightSum h P d σSq m :=
  InformationTheory.pairwiseExpWeightSum_pos h P d σSq m

/-- Normalized softmax weight $w_{m,l}(\mathbf{P}) / \sum_{r=1}^M w_{m,r}(\mathbf{P})$
appearing in Eq. (22), bridged to `InformationTheory.pairwiseSoftmaxWeight`. -/
noncomputable abbrev pairwiseSoftmaxWeight (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m l : Fin M) : ℝ :=
  InformationTheory.pairwiseSoftmaxWeight h P d σSq m l

theorem pairwiseSoftmaxWeight_def (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (m l : Fin M) :
    pairwiseSoftmaxWeight h P d σSq m l =
      pairwiseExpWeight h P d σSq m l / pairwiseExpWeightSum h P d σSq m := rfl

/-- Rank-one matrix term $\mathbf{h} \mathbf{h}^H \mathbf{P} \mathbf{v} \mathbf{v}^H$ in the
gradient of the approximate conditional entropy (Eq. (22)). -/
@[expose] noncomputable def pairwiseRankOneTerm (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (v : Fin S → ℂ) : Matrix (Fin nT) (Fin S) ℂ :=
  fun a b ↦ h a * misoInner h (P.mulVec v) * star (v b)

theorem pairwiseRankOneTerm_apply (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (v : Fin S → ℂ) (a : Fin nT) (b : Fin S) :
    pairwiseRankOneTerm h P v a b = h a * misoInner h (P.mulVec v) * star (v b) := by rfl

private lemma pairwiseRankOneTerm_eq_horizon (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (m l : Fin M) :
    pairwiseRankOneTerm h P (d m l) = InformationTheory.pairwiseRankOneTerm h P d m l := by
  ext a b
  rw [pairwiseRankOneTerm_apply, InformationTheory.pairwiseRankOneTerm_apply,
    misoInner_eq_star_dotProduct]

/-- Closed-form Wirtinger gradient matrix $\nabla_{\mathbf{P}} H(\mathbf{s} \mid y,
\mathbf{h}^H \mathbf{P})^{\mathrm{approx}}$ of Eq. (22) (matching
`InformationTheory.approxCondEntropyGrad` and the factor `2` in the real Fréchet derivative
`hasFDerivAt_rsmaCondEntropyApprox`). -/
noncomputable abbrev approxCondEntropyGrad (h : Fin nT → ℂ)
    (P : Matrix (Fin nT) (Fin S) ℂ) (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) :
    Matrix (Fin nT) (Fin S) ℂ :=
  InformationTheory.approxCondEntropyGrad h P d σSq

theorem approxCondEntropyGrad_def (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) :
    approxCondEntropyGrad h P d σSq =
      (-(1 / ((Fintype.card (Fin M) : ℝ) * Real.log 2 * (2 * σSq))) : ℂ) •
        ∑ m : Fin M, ∑ l : Fin M,
          (pairwiseSoftmaxWeight h P d σSq m l : ℂ) • pairwiseRankOneTerm h P (d m l) := by
  ext a b
  simp only [approxCondEntropyGrad, InformationTheory.approxCondEntropyGrad_def,
    Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul,
    pairwiseRankOneTerm_eq_horizon, one_div]
  push_cast
  rfl

/-- Every column of `approxCondEntropyGrad h P d σSq` lies in the complex linear span
`Submodule.span ℂ ({h} : Set (Fin nT → ℂ))` of the user channel vector `h`. -/
theorem rsmaCondEntropyGrad_col_mem_span_channel
    (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) (σSq : ℝ) (b : Fin S) :
    (fun a : Fin nT ↦ approxCondEntropyGrad h P d σSq a b) ∈
      Submodule.span ℂ ({h} : Set (Fin nT → ℂ)) :=
  InformationTheory.approxCondEntropyGrad_col_mem_span_channel h P d σSq b

/-- Real Frobenius inner-product functional $\Delta\mathbf{P} \mapsto
\mathrm{Re}\bigl(\sum_{a,b} \overline{G_{a,b}} \Delta P_{a,b}\bigr)$ as a continuous
`ℝ`-linear map on `Matrix (Fin nT) (Fin S) ℂ`, bridged to `InformationTheory.frobInnerCLM`. -/
noncomputable abbrev frobInnerCLM (G : Matrix (Fin nT) (Fin S) ℂ) :
    Matrix (Fin nT) (Fin S) ℂ →L[ℝ] ℝ :=
  InformationTheory.frobInnerCLM G

theorem frobInnerCLM_apply (G Q : Matrix (Fin nT) (Fin S) ℂ) :
    frobInnerCLM G Q = ∑ a : Fin nT, ∑ b : Fin S, (star (G a b) * Q a b).re := rfl

/-- Real Fréchet derivative of the approximate conditional entropy objective (Eqs. (22)–(23)):
for any channel vector `h : Fin nT → ℂ`, constellation difference vectors
`d : Fin M → Fin M → Fin S → ℂ`, and noise variance `0 < σSq`, the real Fréchet differential of
$$Q \mapsto \frac{1}{M} \sum_{m=1}^M \log_2 \sum_{l=1}^M
  \exp\!\left(-\frac{|\mathbf{h}^H Q \mathbf{d}_{m,l}|^2}{2\sigma^2}\right)$$
at `P` along `ΔP` equals `(2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)`. -/
theorem hasFDerivAt_rsmaCondEntropyApprox [NeZero M]
    (h : Fin nT → ℂ) (P : Matrix (Fin nT) (Fin S) ℂ)
    (d : Fin M → Fin M → Fin S → ℂ) {σSq : ℝ} (hσSq : 0 < σSq) :
    HasFDerivAt
      (fun Q : Matrix (Fin nT) (Fin S) ℂ ↦
        (1 / (Fintype.card (Fin M) : ℝ)) *
          ∑ m : Fin M, Real.logb 2 (pairwiseExpWeightSum h Q d σSq m))
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)) P :=
  InformationTheory.hasFDerivAt_constellationCondEntropyApprox h P d hσSq

end ApproxCondEntropyGrad

/-! ### WSR Clarke Subgradient & Exact Active-Branch Subdifferential (Eq. (24)) -/

section WSRSubdifferential

/-- Clarke subgradient $g(R_{\mathrm{WSR}}) = u_{k'} \nabla_{\mathbf{P}} R_{\mathrm{c}, k^\circ} +
\sum_{k \in \mathcal{K}} u_k \nabla_{\mathbf{P}} R_{\mathrm{p}, k}$ of the reduced WSR objective
(Eq. (24)) with maximum-weight user `kPrime` and bottleneck common-rate user `kCirc`. -/
@[expose] def wsrSubgradient [AddCommMonoid V] [Module ℝ V]
    (u : Fin K → ℝ) (kPrime kCirc : Fin K) (gradRc gradRp : Fin K → V) : V :=
  u kPrime • gradRc kCirc + ∑ k : Fin K, u k • gradRp k

theorem wsrSubgradient_def [AddCommMonoid V] [Module ℝ V]
    (u : Fin K → ℝ) (kPrime kCirc : Fin K) (gradRc gradRp : Fin K → V) :
    wsrSubgradient u kPrime kCirc gradRc gradRp =
      u kPrime • gradRc kCirc + ∑ k : Fin K, u k • gradRp k := by rfl

/-- If every user's common-rate and private-rate gradients lie in a submodule `W` (such as the
subspace spanned by the user channels), then the WSR subgradient also lies in `W`. -/
theorem wsrSubgradient_mem [AddCommMonoid V] [Module ℝ V]
    {u : Fin K → ℝ} {kPrime kCirc : Fin K} {gradRc gradRp : Fin K → V}
    {W : Submodule ℝ V} (hRc : ∀ k : Fin K, gradRc k ∈ W) (hRp : ∀ k : Fin K, gradRp k ∈ W) :
    wsrSubgradient u kPrime kCirc gradRc gradRp ∈ W :=
  W.add_mem (W.smul_mem (u kPrime) (hRc kCirc))
    (W.sum_mem fun k _ ↦ W.smul_mem (u k) (hRp k))

private lemma reducedWSRObj_eq_inf'_add [NeZero K]
    (u : Fin K → ℝ) (kPrime : Fin K) (hu : 0 ≤ u kPrime)
    (RcUser Rp : Fin K → H → ℝ) (Q : H) :
    reducedWSRObj u kPrime
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q)) (fun k ↦ Rp k Q) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u kPrime * RcUser j Q) +
        ∑ k : Fin K, u k * Rp k Q := by
  rw [reducedWSRObj_def]
  congr 1
  apply le_antisymm
  · exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le (fun i ↦ RcUser i Q) (Finset.mem_univ j)) hu
  · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ RcUser j Q) with ⟨j₀, _, hj₀⟩
    exact (Finset.inf'_le (fun j ↦ u kPrime * RcUser j Q) (Finset.mem_univ j₀)).trans_eq
      (by rw [hj₀])

private lemma hasStrictFDerivAt_weightedSum
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : Fin K → ℝ) {Rp : Fin K → H → ℝ} {gRp : Fin K → H} {P : H}
    (hRp : ∀ k : Fin K, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) P) :
    HasStrictFDerivAt (fun Q ↦ ∑ k : Fin K, u k * Rp k Q)
      (innerSL ℝ (∑ k : Fin K, u k • gRp k)) P := by
  have h1 : HasStrictFDerivAt (fun Q ↦ ∑ k : Fin K, u k * Rp k Q)
      (∑ k : Fin K, u k • innerSL ℝ (gRp k)) P := by
    simpa [Finset.sum_fn] using
      HasStrictFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hRp k).const_mul (u k)
  convert h1 using 1
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, sum_inner, real_inner_smul_left]

private lemma hasStrictFDerivAt_smul_rc
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) {Rc : H → ℝ} {g : H} {P : H} (hRc : HasStrictFDerivAt Rc (innerSL ℝ g) P) :
    HasStrictFDerivAt (fun Q ↦ c * Rc Q) (innerSL ℝ (c • g)) P := by
  convert hRc.const_mul c using 1
  ext v
  simp [innerSL_apply_apply]

/-- Genuine Clarke subdifferential membership (Eq. (24)): in any real Hilbert space `H`
(and in particular Frobenius Euclidean space `EuclideanSpace ℝ (Fin nT × Option (Fin K))`), when
user-wise common rate functions `RcUser j` have strict gradients `gRc j`, private rate functions
`Rp k` have strict gradients `gRp k`, `0 ≤ u kPrime`, and `kCirc` attains the bottleneck common
rate `RcUser kCirc P = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P)`, the WSR
subgradient `wsrSubgradient u kPrime kCirc gRc gRp` belongs to
`VariationalAnalysis.clarkeGradSubdiff` of the reduced WSR objective at `P`. -/
theorem mem_clarkeGradSubdiff_reducedWSR [NeZero K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : Fin K → ℝ} {kPrime kCirc : Fin K} (hu : 0 ≤ u kPrime)
    {RcUser Rp : Fin K → H → ℝ} {gRc gRp : Fin K → H} {P : H}
    (hRc : ∀ j : Fin K, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) P)
    (hRp : ∀ k : Fin K, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) P)
    (hact : RcUser kCirc P = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P)) :
    wsrSubgradient u kPrime kCirc gRc gRp ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun Q ↦ reducedWSRObj u kPrime
          (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q))
          (fun k ↦ Rp k Q))
        P := by
  have hfn :
      (fun Q ↦ reducedWSRObj u kPrime
          (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q))
          (fun k ↦ Rp k Q)) =
        (fun Q ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u kPrime * RcUser j Q)) +
          fun Q ↦ ∑ k : Fin K, u k * Rp k Q := by
    ext Q; exact reducedWSRObj_eq_inf'_add u kPrime hu RcUser Rp Q
  rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
    (hasStrictFDerivAt_weightedSum u hRp), Set.mem_add]
  have hkCirc_act : u kPrime * RcUser kCirc P =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u kPrime * RcUser j P) := by
    have h0 := congrArg (fun x ↦ x - ∑ k : Fin K, u k * Rp k P) (congrFun hfn P)
    have hsub :
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u kPrime * RcUser j P) =
          u kPrime * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j P) := by
      simpa [reducedWSRObj_def] using h0.symm
    rw [hsub, hact]
  have hmem_c : u kPrime • gRc kCirc ∈
      VariationalAnalysis.clarkeGradSubdiff
        (fun Q ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u kPrime * RcUser j Q)) P :=
    @VariationalAnalysis.mem_clarkeGradSubdiff_inf'_of_active H (Fin K) _ _
      Finset.univ Finset.univ_nonempty (fun j Q ↦ u kPrime * RcUser j Q) P kCirc
      (Finset.mem_univ kCirc) hkCirc_act (u kPrime • gRc kCirc)
      (hasStrictFDerivAt_smul_rc (u kPrime) (hRc kCirc))
  exact ⟨u kPrime • gRc kCirc, hmem_c, ∑ k : Fin K, u k • gRp k, rfl, rfl⟩

/-- Exact convex-hull characterization of the Clarke generalized gradient of the reduced WSR
objective when `0 < u kPrime`: `clarkeGradSubdiff` at `P` equals the convex hull of
`wsrSubgradient u kPrime kCirc gRc gRp` over all active bottleneck common-rate users `kCirc`. -/
theorem clarkeGradSubdiff_reducedWSR_eq_convexHull [NeZero K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : Fin K → ℝ} {kPrime : Fin K} (hu : 0 < u kPrime)
    {RcUser Rp : Fin K → H → ℝ} {gRc gRp : Fin K → H} {P : H}
    (hRc : ∀ j : Fin K, HasStrictFDerivAt (RcUser j) (innerSL ℝ (gRc j)) P)
    (hRp : ∀ k : Fin K, HasStrictFDerivAt (Rp k) (innerSL ℝ (gRp k)) P) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun Q ↦ reducedWSRObj u kPrime
          (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q))
          (fun k ↦ Rp k Q)) P =
      convexHull ℝ
        (⋃ kCirc ∈ Finset.univ.filter
          (fun j ↦ RcUser j P = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RcUser i P)),
          {wsrSubgradient u kPrime kCirc gRc gRp}) := by
  have hfn :
      (fun Q ↦ reducedWSRObj u kPrime
          (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ RcUser j Q))
          (fun k ↦ Rp k Q)) =
        (fun Q ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u kPrime * RcUser j Q)) +
          fun Q ↦ ∑ k : Fin K, u k * Rp k Q := by
    ext Q; exact reducedWSRObj_eq_inf'_add u kPrime hu.le RcUser Rp Q
  rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
    (hasStrictFDerivAt_weightedSum u hRp)]
  set sRp : H := ∑ k : Fin K, u k • gRp k
  have hsfd_c : ∀ j : Fin K,
      HasStrictFDerivAt (fun Q ↦ u kPrime * RcUser j Q) (innerSL ℝ (u kPrime • gRc j)) P :=
    fun j ↦ hasStrictFDerivAt_smul_rc (u kPrime) (hRc j)
  have hlip_c : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun Q ↦ u kPrime * RcUser j Q) P := by
    intro j _
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hsfd_c j).isLittleO.bound zero_lt_one)
    refine ⟨‖innerSL ℝ (u kPrime • gRc j)‖ + 1, by positivity, Metric.ball P r,
      Metric.ball_mem_nhds P hr, fun y hy z hz ↦ ?_⟩
    have hbd : |u kPrime * RcUser j y - u kPrime * RcUser j z -
        innerSL ℝ (u kPrime • gRc j) (y - z)| ≤ ‖y - z‖ := by
      have hmem : (y, z) ∈ Metric.ball (P, P) r := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
      simpa [one_mul, Real.norm_eq_abs] using hball hmem
    have h1 := abs_add_le
      (u kPrime * RcUser j y - u kPrime * RcUser j z - innerSL ℝ (u kPrime • gRc j) (y - z))
      (innerSL ℝ (u kPrime • gRc j) (y - z))
    rw [sub_add_cancel] at h1
    have h2 : |innerSL ℝ (u kPrime • gRc j) (y - z)| ≤
        ‖innerSL ℝ (u kPrime • gRc j)‖ * ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using (innerSL ℝ (u kPrime • gRc j)).le_opNorm (y - z)
    linarith
  have hinf := VariationalAnalysis.clarkeGradSubdiff_inf'_eq_convexHull_of_hasStrictFDerivAt
    Finset.univ Finset.univ_nonempty hlip_c (fun j _ _ ↦ hsfd_c j)
  have hact_eq :
      Finset.univ.filter (fun j ↦ u kPrime * RcUser j P =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u kPrime * RcUser i P)) =
      Finset.univ.filter (fun j ↦ RcUser j P =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RcUser i P)) := by
    have h0 := congrArg (fun x ↦ x - ∑ k : Fin K, u k * Rp k P) (congrFun hfn P)
    have hinf_scale :
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u kPrime * RcUser i P) =
          u kPrime * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RcUser i P) := by
      simpa [reducedWSRObj_def] using h0.symm
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinf_scale]
    exact mul_left_cancel_iff_of_pos hu
  rw [hinf, hact_eq]
  set S₀ : Set H := ⋃ kCirc ∈ Finset.univ.filter
    (fun j ↦ RcUser j P = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RcUser i P)),
    ({u kPrime • gRc kCirc} : Set H)
  let T : H →ᵃ[ℝ] H := AffineMap.id ℝ H + AffineMap.const ℝ H sRp
  have hT : ∀ v : H, T v = v + sRp := fun _ ↦ rfl
  have hset_eq : convexHull ℝ S₀ + ({sRp} : Set H) = T '' convexHull ℝ S₀ := by
    ext x
    simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_image, hT]
    exact ⟨fun ⟨y, hy, _, rfl, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, sRp, rfl, h⟩⟩
  have himg_eq : T '' S₀ =
      ⋃ kCirc ∈ Finset.univ.filter
        (fun j ↦ RcUser j P = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ RcUser i P)),
        ({wsrSubgradient u kPrime kCirc gRc gRp} : Set H) := by
    ext w
    simp only [S₀, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      hT, wsrSubgradient_def, sRp]
    constructor
    · rintro ⟨_, ⟨kCirc, hk, rfl⟩, rfl⟩
      exact ⟨kCirc, hk, rfl⟩
    · rintro ⟨kCirc, hk, rfl⟩
      exact ⟨u kPrime • gRc kCirc, ⟨kCirc, hk, rfl⟩, rfl⟩
  rw [hset_eq, T.image_convexHull S₀, himg_eq]

end WSRSubdifferential

/-! ### Frobenius Sphere Projection, Backtracking Line Search,
  and PSGA Convergence (Algorithms 1 & 2) -/

section PSGAAlgorithm

/-- Frobenius sphere projection $\Pi_{P_{\mathrm{T}}}(\mathbf{P}) =
\frac{\sqrt{P_{\mathrm{T}}}}{\|\mathbf{P}\|_{\mathrm{F}}} \mathbf{P}$ scaling a precoder `P` onto
the sphere of squared Frobenius norm `PT`. -/
@[expose] noncomputable def frobProject [SMul ℝ α] (PT : ℝ) (normF : α → ℝ) (P : α) : α :=
  (Real.sqrt PT / normF P) • P

theorem frobProject_def [SMul ℝ α] (PT : ℝ) (normF : α → ℝ) (P : α) :
    frobProject PT normF P = (Real.sqrt PT / normF P) • P := by rfl

/-- For any positive-homogeneous norm `normF`, the Frobenius sphere projection of a precoder `P`
with `0 < normF P` has norm $\sqrt{P_{\mathrm{T}}}$. -/
theorem normF_frobProject [SMul ℝ α] (PT : ℝ) {normF : α → ℝ} {P : α}
    (hhom : ∀ (c : ℝ) (Q : α), normF (c • Q) = |c| * normF Q)
    (hP : 0 < normF P) :
    normF (frobProject PT normF P) = Real.sqrt PT := by
  rw [frobProject, hhom, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg PT) (le_of_lt hP)),
    div_mul_cancel₀ _ (ne_of_gt hP)]

/-- For any positive-homogeneous norm `normF`, the squared norm of `frobProject PT normF P` equals
the transmit power budget `PT` whenever `0 ≤ PT` and `normF P ≠ 0`. -/
theorem normF_frobProject_sq [SMul ℝ α] {PT : ℝ} {normF : α → ℝ} {P : α}
    (hhom : ∀ (c : ℝ) (Q : α), normF (c • Q) = |c| * normF Q)
    (hPT : 0 ≤ PT) (hP : normF P ≠ 0) :
    normF (frobProject PT normF P) ^ 2 = PT := by
  rw [frobProject, hhom, mul_pow, sq_abs, div_pow, Real.sq_sqrt hPT,
    div_mul_cancel₀ _ (pow_ne_zero 2 hP)]

/-- The Frobenius sphere projection is the identity on any precoder already on the sphere
`normF P = Real.sqrt PT` when `0 < PT`. -/
theorem frobProject_eq_self_of_normF_eq [MulAction ℝ α] {PT : ℝ} {normF : α → ℝ} {P : α}
    (hPT : 0 < PT) (hP : normF P = Real.sqrt PT) :
    frobProject PT normF P = P := by
  rw [frobProject, hP, div_self (ne_of_gt (Real.sqrt_pos.mpr hPT)), one_smul]

/-- Single Projected Subgradient Ascent (PSGA) update step
$\mathbf{P}^{v+1} = \Pi_{P_{\mathrm{T}}}(\mathbf{P}^v + t \Delta\mathbf{P})$. -/
@[expose] noncomputable def psgaUpdate [Add α] [SMul ℝ α]
    (PT : ℝ) (normF : α → ℝ) (P ΔP : α) (t : ℝ) : α :=
  frobProject PT normF (P + t • ΔP)

theorem psgaUpdate_def [Add α] [SMul ℝ α]
    (PT : ℝ) (normF : α → ℝ) (P ΔP : α) (t : ℝ) :
    psgaUpdate PT normF P ΔP t = frobProject PT normF (P + t • ΔP) := by rfl

/-- With zero step size `t = 0`, the PSGA update leaves any precoder on the Frobenius sphere
`normF P = Real.sqrt PT` unchanged. -/
theorem psgaUpdate_zero_of_normF_eq [AddCommMonoid α] [Module ℝ α]
    {PT : ℝ} {normF : α → ℝ} {P ΔP : α}
    (hPT : 0 < PT) (hP : normF P = Real.sqrt PT) :
    psgaUpdate PT normF P ΔP 0 = P := by
  rw [psgaUpdate, zero_smul, add_zero, frobProject_eq_self_of_normF_eq hPT hP]

/-- Backtracking line search step-size condition for Algorithm 2:
a step size `t` returned by the modified backtracking line search either satisfies `0 < t` with
strict projected Armijo ascent
`f P + αArmijo * t * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP t)`, or falls back to `t = 0` when
the threshold `tMin` is reached. -/
@[expose] def IsBacktrackingStepSize [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo : ℝ) (P ΔP : α) (t : ℝ) : Prop :=
  (0 < t ∧ f P + αArmijo * t * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP t)) ∨ t = 0

theorem isBacktrackingStepSize_def [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo : ℝ) (P ΔP : α) (t : ℝ) :
    IsBacktrackingStepSize f PT normF αArmijo P ΔP t =
      ((0 < t ∧ f P + αArmijo * t * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP t)) ∨ t = 0) := by
  rfl

@[simp, grind =]
theorem isBacktrackingStepSize_iff [AddCommMonoid α] [Module ℝ α]
    {f : α → ℝ} {PT : ℝ} {normF : α → ℝ} {αArmijo : ℝ} {P ΔP : α} {t : ℝ} :
    IsBacktrackingStepSize f PT normF αArmijo P ΔP t ↔
      (0 < t ∧ f P + αArmijo * t * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP t)) ∨ t = 0 := by
  rfl

/-- Every step size returned by the backtracking line search is non-negative. -/
theorem IsBacktrackingStepSize.nonneg [AddCommMonoid α] [Module ℝ α]
    {f : α → ℝ} {PT : ℝ} {normF : α → ℝ} {αArmijo : ℝ} {P ΔP : α} {t : ℝ}
    (ht : IsBacktrackingStepSize f PT normF αArmijo P ΔP t) : 0 ≤ t := by
  rcases ht with ⟨hpos, _⟩ | rfl <;> [exact le_of_lt hpos; exact le_rfl]

/-- Every step size returned by the modified backtracking line search on a sphere-feasible iterate
`normF P = Real.sqrt PT` satisfies the projected Armijo ascent inequality
`f P + αArmijo * t * normF ΔP ^ 2 ≤ f (psgaUpdate PT normF P ΔP t)`. -/
theorem IsBacktrackingStepSize.armijo_le [AddCommMonoid α] [Module ℝ α]
    {f : α → ℝ} {PT : ℝ} {normF : α → ℝ} {αArmijo : ℝ} {P ΔP : α} {t : ℝ}
    (hPT : 0 < PT) (hP : normF P = Real.sqrt PT)
    (ht : IsBacktrackingStepSize f PT normF αArmijo P ΔP t) :
    f P + αArmijo * t * normF ΔP ^ 2 ≤ f (psgaUpdate PT normF P ΔP t) := by
  rcases ht with ⟨_, hlt⟩ | rfl
  · exact le_of_lt hlt
  · rw [psgaUpdate_zero_of_normF_eq hPT hP, mul_zero, zero_mul, add_zero]

/-- Every PSGA update using a backtracking step size on a sphere-feasible iterate produces a
non-decreasing objective value whenever `0 ≤ αArmijo`. -/
theorem IsBacktrackingStepSize.le_psgaUpdate [AddCommMonoid α] [Module ℝ α]
    {f : α → ℝ} {PT : ℝ} {normF : α → ℝ} {αArmijo : ℝ} {P ΔP : α} {t : ℝ}
    (hPT : 0 < PT) (hP : normF P = Real.sqrt PT) (hα : 0 ≤ αArmijo)
    (ht : IsBacktrackingStepSize f PT normF αArmijo P ΔP t) :
    f P ≤ f (psgaUpdate PT normF P ΔP t) := by
  have harmijo := ht.armijo_le hPT hP
  have hnonneg : 0 ≤ αArmijo * t * normF ΔP ^ 2 :=
    mul_nonneg (mul_nonneg hα ht.nonneg) (sq_nonneg _)
  linarith

/-- For any shrinking factor `β ∈ (0, 1)` and positive threshold `tMin > 0`, the backtracking
geometric sequence `β ^ m` reaches `β ^ m ≤ tMin` in finitely many iterations. -/
theorem exists_pow_le_of_lt_one {β tMin : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (htMin : 0 < tMin) :
    ∃ m : ℕ, β ^ m ≤ tMin := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁
  rcases (hlim.eventually (Iio_mem_nhds htMin)).exists with ⟨m, hm⟩
  exact ⟨m, le_of_lt hm⟩

/-- Explicit constructive Algorithm 2 backtracking search over
trial indices `0, 1, ..., m - 1`: starting from `t = β ^ j` (for `j = 0`, `t = 1`), returns the
first `β ^ j` satisfying `β ^ j > tMin` and the strict projected Armijo condition
`f P + αArmijo * (β ^ j) * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP (β ^ j))`, or `0` once
`β ^ j ≤ tMin`. -/
@[expose] noncomputable def backtrackingStepSizeLoop [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (P ΔP : α) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, j =>
      if β ^ j ≤ tMin then 0
      else if f P + αArmijo * (β ^ j) * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP (β ^ j)) then
        β ^ j
      else backtrackingStepSizeLoop f PT normF αArmijo β tMin P ΔP n (j + 1)

/-- Constructive Algorithm 2 step-size selector starting at
`t = β ^ 0 = 1` with maximum iteration budget `m`. -/
@[expose] noncomputable def backtrackingStepSize [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (P ΔP : α) (m : ℕ) : ℝ :=
  backtrackingStepSizeLoop f PT normF αArmijo β tMin P ΔP m 0

theorem backtrackingStepSize_def [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (P ΔP : α) (m : ℕ) :
    backtrackingStepSize f PT normF αArmijo β tMin P ΔP m =
      backtrackingStepSizeLoop f PT normF αArmijo β tMin P ΔP m 0 := by rfl

private lemma backtrackingStepSizeLoop_spec [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (P ΔP : α)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∀ n j : ℕ,
      let t := backtrackingStepSizeLoop f PT normF αArmijo β tMin P ΔP n j
      IsBacktrackingStepSize f PT normF αArmijo P ΔP t ∧
        (β ^ (j + n) ≤ tMin → t = 0 →
          ∀ k : ℕ, j ≤ k → β ^ k > tMin →
            ¬(f P + αArmijo * (β ^ k) * normF ΔP ^ 2 < f (psgaUpdate PT normF P ΔP (β ^ k)))) := by
  intro n; induction n with
  | zero =>
    intro j; simp only [backtrackingStepSizeLoop, add_zero]
    exact ⟨Or.inr rfl, fun hle _ k hjk _ ↦ by linarith [pow_le_pow_of_le_one hβ₀.le hβ₁ hjk]⟩
  | succ n ih =>
    intro j; rw [backtrackingStepSizeLoop]; split_ifs with hle harm
    · exact ⟨Or.inr rfl, fun _ _ k hjk _ ↦ by linarith [pow_le_pow_of_le_one hβ₀.le hβ₁ hjk]⟩
    · exact ⟨Or.inl ⟨pow_pos hβ₀ j, harm⟩, fun _ h0 ↦ absurd h0 (pow_pos hβ₀ j).ne'⟩
    · have hrec := ih (j + 1); rw [show j + 1 + n = j + (n + 1) by omega] at hrec
      refine ⟨hrec.1, fun hle ht0 k hjk hgt ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact harm
      · exact hrec.2 hle ht0 k (by omega) hgt

/-- Correctness of constructive Algorithm 2: whenever `0 < β < 1`
and `0 < tMin`, for any budget `m : ℕ` with `β ^ m ≤ tMin` (guaranteed to exist by
`exists_pow_le_of_lt_one`), `backtrackingStepSize` returns a valid `IsBacktrackingStepSize`, and
if it falls back to `0` then every trial `β ^ k > tMin` failed the strict projected Armijo test. -/
theorem backtrackingStepSize_satisfies [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (P ΔP : α) (m : ℕ)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin) :
    IsBacktrackingStepSize f PT normF αArmijo P ΔP
        (backtrackingStepSize f PT normF αArmijo β tMin P ΔP m) ∧
      (backtrackingStepSize f PT normF αArmijo β tMin P ΔP m = 0 →
        ∀ k : ℕ, β ^ k > tMin →
          ¬(f P + αArmijo * (β ^ k) * normF ΔP ^ 2 <
            f (psgaUpdate PT normF P ΔP (β ^ k)))) := by
  have hspec := backtrackingStepSizeLoop_spec f PT normF αArmijo β tMin P ΔP hβ₀ hβ₁ m 0
  rw [zero_add] at hspec
  exact ⟨hspec.1, fun h0 k hgt ↦ hspec.2 hm h0 k (Nat.zero_le k) hgt⟩

/-- Exact Fréchet derivative of Frobenius sphere projection
`Q ↦ frobProject PT (fun v ↦ ‖v‖) Q = (Real.sqrt PT / ‖Q‖) • Q` on any real inner product space
`H` at a point `P` with `0 < PT` and `‖P‖ = Real.sqrt PT`:
its derivative maps `V` to `V - (⟪P, V⟫_ℝ / PT) • P`, the orthogonal projection onto the tangent
hyperplane `Pᗮ` of the Frobenius sphere. -/
theorem hasFDerivAt_frobProject [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {PT : ℝ} (hPT : 0 < PT) {P : H} (hP : ‖P‖ = Real.sqrt PT) :
    HasFDerivAt (fun Q : H ↦ frobProject PT (fun v ↦ ‖v‖) Q)
      (ContinuousLinearMap.id ℝ H - ((1 / PT) • (innerSL ℝ P)).smulRight P) P := by
  have hP_pos : 0 < ‖P‖ := by rw [hP]; exact Real.sqrt_pos.mpr hPT
  have hP_sq : ‖P‖ ^ 2 = PT := by rw [hP, Real.sq_sqrt hPT.le]
  let φ : ℝ → ℝ := fun r ↦ Real.sqrt PT * r ^ (-1 / 2 : ℝ)
  have hrpow : HasDerivAt φ
      (Real.sqrt PT * ((-1 / 2 : ℝ) * PT ^ ((-1 / 2 : ℝ) - 1))) (‖P‖ ^ 2) := by
    simpa [φ, hP_sq] using (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ))
      (x := PT) (Or.inl hPT.ne')).const_mul (Real.sqrt PT)
  have hcomp : HasFDerivAt (φ ∘ fun Q : H ↦ ‖Q‖ ^ 2)
      ((Real.sqrt PT * ((-1 / 2 : ℝ) * PT ^ ((-1 / 2 : ℝ) - 1))) • ((2 : ℕ) • innerSL ℝ P)) P :=
    hrpow.comp_hasFDerivAt P (hasStrictFDerivAt_norm_sq P).hasFDerivAt
  have hev : (fun Q : H ↦ Real.sqrt PT / ‖Q‖) =ᶠ[𝓝 P] φ ∘ fun Q : H ↦ ‖Q‖ ^ 2 := by
    filter_upwards [(isOpen_compl_singleton : IsOpen ({(0 : H)}ᶜ)).mem_nhds
      (norm_pos_iff.mp hP_pos)] with Q hQ
    have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ
    rw [Function.comp_apply, div_eq_mul_inv, ← Real.rpow_neg_one ‖Q‖]
    dsimp only [φ]; congr 1
    rw [← Real.rpow_natCast ‖Q‖ 2, ← Real.rpow_mul hQ_pos.le]; norm_num
  have hcoeff :
      (Real.sqrt PT * ((-1 / 2 : ℝ) * PT ^ ((-1 / 2 : ℝ) - 1))) • ((2 : ℕ) • innerSL ℝ P) =
        -((1 / PT) • innerSL ℝ P) := by
    have hrpow_val : PT ^ ((-1 / 2 : ℝ) - 1) = (Real.sqrt PT * PT)⁻¹ := by
      rw [show (-1 / 2 : ℝ) - 1 = (-1 : ℝ) + (-1 / 2 : ℝ) by norm_num, Real.rpow_add hPT,
        Real.rpow_neg_one, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hPT.le,
        ← Real.sqrt_eq_rpow, mul_comm PT⁻¹, mul_inv]
    ext v; simp only [smul_apply, neg_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      smul_eq_mul, hrpow_val]
    have hsq_rt : Real.sqrt PT ≠ 0 := (Real.sqrt_pos.mpr hPT).ne'
    field_simp [hPT.ne', hsq_rt]
  have hscalar : HasFDerivAt (fun Q : H ↦ Real.sqrt PT / ‖Q‖) (-((1 / PT) • innerSL ℝ P)) P :=
    hcoeff ▸ hcomp.congr_of_eventuallyEq hev
  have heq_coeff : Real.sqrt PT / ‖P‖ = 1 := by rw [hP, div_self (Real.sqrt_pos.mpr hPT).ne']
  have hfn : (fun Q : H ↦ frobProject PT (fun v ↦ ‖v‖) Q) =
      (fun Q : H ↦ Real.sqrt PT / ‖Q‖) • id := rfl
  rw [hfn]
  refine (hscalar.smul (hasFDerivAt_id P)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, add_apply, neg_apply, heq_coeff, one_smul, smul_eq_mul, id_eq,
    neg_smul, sub_eq_add_neg]

/-- First-order Armijo ascent guarantee for Algorithm 2:
if `f : H → ℝ` has Fréchet gradient `g` at a sphere-feasible point `‖P‖ = √PT > 0` (`PT > 0`),
and the projected ascent inner product `⟪g, ΔP - (⟪P, ΔP⟫_ℝ / PT) • P⟫_ℝ` strictly dominates
`αArmijo * ‖ΔP‖ ^ 2` (in particular whenever `ΔP = g` is not normal to the sphere and
`αArmijo ∈ (0, 1)`), then `backtrackingStepSize` returns a strictly positive step size `t > 0`
and strict Armijo ascent whenever `0 < β < 1`, `0 < tMin < δ` (for a threshold `δ > 0` depending on
`f`, `P`, `ΔP`, `αArmijo`, `β`), and `β ^ m ≤ tMin`. -/
theorem exists_backtrackingStepSize_pos_of_grad [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {g P ΔP : H} {PT αArmijo β : ℝ}
    (hPT : 0 < PT) (hP : ‖P‖ = Real.sqrt PT)
    (hf : HasFDerivAt f (innerSL ℝ g) P)
    (hslope : αArmijo * ‖ΔP‖ ^ 2 < ⟪g, ΔP - ((1 / PT) * ⟪P, ΔP⟫_ℝ) • P⟫_ℝ)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ δ > (0 : ℝ), ∀ (tMin : ℝ) (m : ℕ), 0 < tMin → tMin < δ → β ^ m ≤ tMin →
      0 < backtrackingStepSize f PT (fun v ↦ ‖v‖) αArmijo β tMin P ΔP m ∧
        f P + αArmijo * backtrackingStepSize f PT (fun v ↦ ‖v‖) αArmijo β tMin P ΔP m *
            ‖ΔP‖ ^ 2 <
          f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP
            (backtrackingStepSize f PT (fun v ↦ ‖v‖) αArmijo β tMin P ΔP m)) := by
  let L : ℝ →L[ℝ] H := (1 : ℝ →L[ℝ] ℝ).smulRight ΔP
  have hline : HasFDerivAt (fun t : ℝ ↦ P + t • ΔP) L 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const ΔP).const_add P
  have hcomp_proj : HasFDerivAt (fun t : ℝ ↦ psgaUpdate PT (fun v ↦ ‖v‖) P ΔP t)
      ((ContinuousLinearMap.id ℝ H - ((1 / PT) • (innerSL ℝ P)).smulRight P).comp L) 0 := by
    have hproj0 : HasFDerivAt (fun Q : H ↦ frobProject PT (fun v ↦ ‖v‖) Q)
        (ContinuousLinearMap.id ℝ H - ((1 / PT) • (innerSL ℝ P)).smulRight P)
        (P + (0 : ℝ) • ΔP) := by
          simpa only [zero_smul, add_zero] using hasFDerivAt_frobProject hPT hP
    simpa [psgaUpdate, Function.comp_def] using hproj0.comp (0 : ℝ) hline
  have hcomp_f : HasDerivAt (fun t : ℝ ↦ f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP t))
      (((innerSL ℝ g).comp
        ((ContinuousLinearMap.id ℝ H - ((1 / PT) • (innerSL ℝ P)).smulRight P).comp L)) 1) 0 :=
    (((psgaUpdate_zero_of_normF_eq hPT hP).symm ▸ hf).comp 0 hcomp_proj).hasDerivAt
  have hderiv_val :
      ((innerSL ℝ g).comp
        ((ContinuousLinearMap.id ℝ H - ((1 / PT) • (innerSL ℝ P)).smulRight P).comp L)) 1 =
        ⟪g, ΔP - ((1 / PT) * ⟪P, ΔP⟫_ℝ) • P⟫_ℝ := by
    simp [L, innerSL_apply_apply, inner_sub_right, inner_smul_right]
  rw [hderiv_val] at hcomp_f
  have hslope_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ (f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP t) - f P) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, ΔP - ((1 / PT) * ⟪P, ΔP⟫_ℝ) • P⟫_ℝ) := by
    have heq : (fun t : ℝ ↦ (f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP t) - f P) / t) =
        fun t ↦ t⁻¹ • (f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP (0 + t)) -
          f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP 0)) := by
      ext t; rw [zero_add, psgaUpdate_zero_of_normF_eq hPT hP, smul_eq_mul, div_eq_inv_mul]
    exact heq ▸ hcomp_f.tendsto_slope_zero_right
  rcases Metric.mem_nhdsWithin_iff.1 (hslope_tendsto.eventually (Ioi_mem_nhds hslope)) with
    ⟨δ₀, hδ₀_pos, hball⟩
  refine ⟨min (β * δ₀) 1, lt_min (mul_pos hβ₀ hδ₀_pos) zero_lt_one,
    fun tMin m htMin_pos htMin_lt hm ↦ ?_⟩
  rcases exists_pow_le_of_lt_one hβ₀.le hβ₁ htMin_pos with ⟨K₀, hK₀⟩
  let S : Finset ℕ := (Finset.range (K₀ + 1)).filter (fun k ↦ tMin < β ^ k)
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, pow_zero, true_and]
    exact lt_of_lt_of_le htMin_lt (min_le_right _ _)
  let kMax := S.max' ⟨0, h0_mem⟩
  have hkMax_gt : tMin < β ^ kMax := (Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0_mem⟩)).2
  have hkMax_lt_K₀ : kMax < K₀ := by
    by_contra hnot; linarith [pow_le_pow_of_le_one hβ₀.le hβ₁.le (le_of_not_gt hnot)]
  have hkMax_succ_le : β ^ (kMax + 1) ≤ tMin := by
    by_contra hnot; push Not at hnot
    have := Finset.le_max' S (kMax + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hnot⟩)
    omega
  have hk_arm : f P + αArmijo * (β ^ kMax) * ‖ΔP‖ ^ 2 <
      f (psgaUpdate PT (fun v ↦ ‖v‖) P ΔP (β ^ kMax)) := by
    have hpow_pos : 0 < β ^ kMax := pow_pos hβ₀ kMax
    have hpow_lt : β ^ kMax < δ₀ := lt_of_mul_lt_mul_left (lt_of_le_of_lt
      ((pow_succ' β kMax).symm ▸ hkMax_succ_le) (lt_of_lt_of_le htMin_lt (min_le_left _ _)))
      hβ₀.le
    have hdiv_lt := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpow_pos]; exact hpow_lt, hpow_pos⟩
    linarith [(lt_div_iff₀ hpow_pos).1 hdiv_lt]
  have hspec := backtrackingStepSize_satisfies f PT (fun v ↦ ‖v‖) αArmijo β tMin P ΔP m
    hβ₀ hβ₁.le hm
  rcases hspec.1 with ⟨hpos, harm⟩ | h0
  · exact ⟨hpos, harm⟩
  · exact absurd h0 (fun h0 ↦ hspec.2 h0 kMax hkMax_gt hk_arm)

/-- Explicit Projected Subgradient Ascent (PSGA) iterate sequence (`Algorithm 1`) generated
recursively by choosing subgradient direction `subgrad (P v)` and
backtracking step size
`backtrackingStepSize f PT normF αArmijo β tMin (P v) (subgrad (P v)) m`. -/
@[expose] noncomputable def psgaSeq [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (m : ℕ)
    (subgrad : α → α) (P0 : α) : ℕ → α
  | 0 => P0
  | v + 1 =>
      let Pv := psgaSeq f PT normF αArmijo β tMin m subgrad P0 v
      let ΔP := subgrad Pv
      psgaUpdate PT normF Pv ΔP (backtrackingStepSize f PT normF αArmijo β tMin Pv ΔP m)

theorem psgaSeq_zero [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (m : ℕ)
    (subgrad : α → α) (P0 : α) :
    psgaSeq f PT normF αArmijo β tMin m subgrad P0 0 = P0 := by rfl

theorem psgaSeq_succ [AddCommMonoid α] [Module ℝ α]
    (f : α → ℝ) (PT : ℝ) (normF : α → ℝ) (αArmijo β tMin : ℝ) (m : ℕ)
    (subgrad : α → α) (P0 : α) (v : ℕ) :
    psgaSeq f PT normF αArmijo β tMin m subgrad P0 (v + 1) =
      let Pv := psgaSeq f PT normF αArmijo β tMin m subgrad P0 v
      let ΔP := subgrad Pv
      psgaUpdate PT normF Pv ΔP (backtrackingStepSize f PT normF αArmijo β tMin Pv ΔP m) := by rfl

/-- Every iterate `psgaSeq ... v` stays on the Frobenius power sphere `normF (P v) = Real.sqrt PT`
when `P0` starts on the sphere and `normF` is positive-homogeneous and strictly positive away from
`0` (assuming nonzero pre-projection steps or zero fallback). -/
theorem normF_psgaSeq [AddCommMonoid α] [Module ℝ α]
    {f : α → ℝ} {PT αArmijo β tMin : ℝ} {normF : α → ℝ} {m : ℕ} {subgrad : α → α} {P0 : α}
    (hP0 : normF P0 = Real.sqrt PT)
    (hhom : ∀ (c : ℝ) (Q : α), normF (c • Q) = |c| * normF Q)
    (hpos : ∀ v : ℕ,
      let Pv := psgaSeq f PT normF αArmijo β tMin m subgrad P0 v
      let t := backtrackingStepSize f PT normF αArmijo β tMin Pv (subgrad Pv) m
      0 < normF (Pv + t • subgrad Pv)) :
    ∀ v : ℕ, normF (psgaSeq f PT normF αArmijo β tMin m subgrad P0 v) = Real.sqrt PT
  | 0 => hP0
  | v + 1 => by rw [psgaSeq_succ]; exact normF_frobProject PT hhom (hpos v)

/-- If every step of an iterate sequence `P : ℕ → α` is non-decreasing in the objective `f`, then
the sequence of objective values `fun v ↦ f (P v)` is monotone non-decreasing. -/
theorem psga_obj_monotone {f : α → ℝ} {P : ℕ → α} (hstep : ∀ v : ℕ, f (P v) ≤ f (P (v + 1))) :
    Monotone (fun v ↦ f (P v)) :=
  monotone_nat_of_le_succ hstep

/-- If every step of an iterate sequence `P : ℕ → α` is non-decreasing in an upper-bounded objective
`∀ Q, f Q ≤ B`, then the sequence of objective values `fun v ↦ f (P v)` converges to a finite limit
`L ≤ B` as `v → ∞`. -/
theorem psga_obj_tendsto_of_bddAbove {f : α → ℝ} {P : ℕ → α} {B : ℝ}
    (hstep : ∀ v : ℕ, f (P v) ≤ f (P (v + 1))) (hB : ∀ Q : α, f Q ≤ B) :
    ∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (P v) ≤ L) ∧
      Filter.Tendsto (fun v ↦ f (P v)) Filter.atTop (nhds L) := by
  have hbdd : BddAbove (Set.range (fun v ↦ f (P v))) := ⟨B, by rintro _ ⟨v, rfl⟩; exact hB (P v)⟩
  refine ⟨⨆ v : ℕ, f (P v), ciSup_le fun v ↦ hB (P v), le_ciSup hbdd,
    tendsto_atTop_ciSup (psga_obj_monotone hstep) hbdd⟩

/-- For any non-decreasing iterate sequence in an upper-bounded objective `f` and any tolerance
`ε > 0`, the successive objective difference `|f (P (v + 1)) - f (P v)| < ε` holds for all
sufficiently large iteration indices `v`, guaranteeing finite-time satisfaction of the PSGA stopping
criterion (Algorithm 1, line 11). -/
theorem psga_stopping_criterion_eventually {f : α → ℝ} {P : ℕ → α} {B ε : ℝ}
    (hstep : ∀ v : ℕ, f (P v) ≤ f (P (v + 1))) (hB : ∀ Q : α, f Q ≤ B) (hε : 0 < ε) :
    ∃ V : ℕ, ∀ v ≥ V, |f (P (v + 1)) - f (P v)| < ε := by
  rcases psga_obj_tendsto_of_bddAbove hstep hB with ⟨L, _, _, hlim⟩
  have hdiff : Filter.Tendsto (fun v ↦ f (P (v + 1)) - f (P v)) Filter.atTop (nhds 0) := by
    simpa [sub_self] using (hlim.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim
  rcases Filter.Eventually.exists_forall_of_atTop
      (hdiff.eventually (Metric.ball_mem_nhds 0 hε)) with ⟨V, hV⟩
  exact ⟨V, fun v hv ↦ by simpa [Real.dist_eq] using hV v hv⟩

/-- End-to-end Algorithm 1 + Algorithm 2
convergence theorem instantiated on `RSMAPrecoder nT K` via `toEuclidean` and Frobenius norm
`fun x ↦ ‖x‖`: for any upper-bounded objective `f` on `RSMAPrecoder nT K`, initial precoder `P0`
with `P0.frobNormSq = PT > 0`, backtracking parameters `0 ≤ αArmijo`, `0 < β < 1`, `β ^ m ≤ tMin`,
and any subgradient direction selector `subgrad`, the PSGA sequence
`v ↦ RSMAPrecoder.ofEuclidean (psgaSeq ... v)` stays power-feasible (`frobNormSq = PT`), yields
monotone non-decreasing objectives converging to a limit `L ≤ B`, and satisfies the finite-time
stopping criterion `|f (P (v + 1)) - f (P v)| < ε`. -/
theorem psga_rsma_precoder_tendsto
    {f : RSMAPrecoder nT K → ℝ} {PT αArmijo β tMin B ε : ℝ} {m : ℕ}
    (subgrad : EuclideanSpace ℂ (Fin nT × Option (Fin K)) →
      EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (P0 : RSMAPrecoder nT K)
    (hPT : 0 < PT) (hP0 : P0.frobNormSq = PT)
    (hα : 0 ≤ αArmijo) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hm : β ^ m ≤ tMin)
    (hpos : ∀ v : ℕ,
      let fE := fun x ↦ f (RSMAPrecoder.ofEuclidean x)
      let Pv := psgaSeq fE PT (fun x ↦ ‖x‖) αArmijo β tMin m subgrad P0.toEuclidean v
      let t := backtrackingStepSize fE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv (subgrad Pv) m
      0 < ‖Pv + t • subgrad Pv‖)
    (hB : ∀ P : RSMAPrecoder nT K, f P ≤ B) (hε : 0 < ε) :
    let fE := fun x ↦ f (RSMAPrecoder.ofEuclidean x)
    let Pseq : ℕ → RSMAPrecoder nT K :=
      fun v ↦ RSMAPrecoder.ofEuclidean
        (psgaSeq fE PT (fun x ↦ ‖x‖) αArmijo β tMin m subgrad P0.toEuclidean v)
    (∀ v : ℕ, (Pseq v).frobNormSq = PT) ∧
      Monotone (fun v ↦ f (Pseq v)) ∧
      (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (Pseq v) ≤ L) ∧
        Filter.Tendsto (fun v ↦ f (Pseq v)) Filter.atTop (nhds L)) ∧
      (∃ V : ℕ, ∀ v ≥ V, |f (Pseq (v + 1)) - f (Pseq v)| < ε) := by
  intro fE Pseq
  have hP0_eucl : ‖P0.toEuclidean‖ = Real.sqrt PT := by
    have hsq : ‖P0.toEuclidean‖ ^ 2 = PT := by rw [RSMAPrecoder.norm_toEuclidean_sq, hP0]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hhom : ∀ (c : ℝ) (Q : EuclideanSpace ℂ (Fin nT × Option (Fin K))), ‖c • Q‖ = |c| * ‖Q‖ :=
    fun c Q ↦ by simpa [Real.norm_eq_abs] using norm_smul c Q
  have hnorm_seq := normF_psgaSeq hP0_eucl hhom hpos
  have hstep : ∀ v : ℕ, f (Pseq v) ≤ f (Pseq (v + 1)) := fun v ↦ by
    change fE (psgaSeq fE PT (fun x ↦ ‖x‖) αArmijo β tMin m subgrad P0.toEuclidean v) ≤
      fE (psgaSeq fE PT (fun x ↦ ‖x‖) αArmijo β tMin m subgrad P0.toEuclidean (v + 1))
    rw [psgaSeq_succ]
    exact (backtrackingStepSize_satisfies fE PT (fun x ↦ ‖x‖) αArmijo β tMin _ _ m hβ₀ hβ₁
      hm).1.le_psgaUpdate hPT (hnorm_seq v) hα
  refine ⟨fun v ↦ ?_, psga_obj_monotone hstep, psga_obj_tendsto_of_bddAbove hstep hB,
    psga_stopping_criterion_eventually hstep hB hε⟩
  dsimp only [Pseq]; rw [RSMAPrecoder.frobNormSq_ofEuclidean, hnorm_seq v, Real.sq_sqrt hPT.le]

/-- Unconditional non-degenerate joint-hypothesis witness for `psga_rsma_precoder_tendsto` on a
two-antenna, two-user RSMA system (`nT = 2`, `K = 2`, `PT = 1`), exhibiting a nontrivial globally
bounded objective `f`, a concrete nonzero non-SDMA initial precoder `P0` on the Frobenius sphere, a
nonzero subgradient selector `subgrad`, valid positive backtracking parameters, and all hypotheses
and conclusions of `psga_rsma_precoder_tendsto` simultaneously. -/
theorem psga_rsma_precoder_nonvacuity_witness :
    ∃ (f : RSMAPrecoder 2 2 → ℝ)
      (subgrad : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) →
        EuclideanSpace ℂ (Fin 2 × Option (Fin 2)))
      (P0 : RSMAPrecoder 2 2) (PT αArmijo β tMin B ε : ℝ) (m : ℕ),
      0 < PT ∧
        P0.frobNormSq = PT ∧
        0 < αArmijo ∧
        0 < β ∧
        β < 1 ∧
        0 < tMin ∧
        β ^ m ≤ tMin ∧
        (∀ v : ℕ,
          let fE := fun x ↦ f (RSMAPrecoder.ofEuclidean x)
          let Pv := psgaSeq fE PT (fun x ↦ ‖x‖) αArmijo β tMin m subgrad P0.toEuclidean v
          let t := backtrackingStepSize fE PT (fun x ↦ ‖x‖) αArmijo β tMin Pv (subgrad Pv) m
          0 < ‖Pv + t • subgrad Pv‖) ∧
        (∀ P : RSMAPrecoder 2 2, f P ≤ B) ∧
        0 < ε ∧
        subgrad P0.toEuclidean ≠ 0 ∧
        (∃ P₁ P₂ : RSMAPrecoder 2 2, f P₁ ≠ f P₂) ∧
        (let fE := fun x ↦ f (RSMAPrecoder.ofEuclidean x)
          let Pseq : ℕ → RSMAPrecoder 2 2 :=
            fun v ↦ RSMAPrecoder.ofEuclidean
              (psgaSeq fE PT (fun x ↦ ‖x‖) αArmijo β tMin m subgrad P0.toEuclidean v)
          (∀ v : ℕ, (Pseq v).frobNormSq = PT) ∧
            Monotone (fun v ↦ f (Pseq v)) ∧
            (∃ L : ℝ, L ≤ B ∧ (∀ v : ℕ, f (Pseq v) ≤ L) ∧
              Filter.Tendsto (fun v ↦ f (Pseq v)) Filter.atTop (nhds L)) ∧
            (∃ V : ℕ, ∀ v ≥ V, |f (Pseq (v + 1)) - f (Pseq v)| < ε)) := by
  let f : RSMAPrecoder 2 2 → ℝ := fun P ↦ 1 / (1 + P.frobNormSq)
  let subgrad : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) →
      EuclideanSpace ℂ (Fin 2 × Option (Fin 2)) := fun x ↦ x
  let P0 : RSMAPrecoder 2 2 :=
    ⟨![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]]⟩
  have hP0 : P0.frobNormSq = 1 := by
    rw [RSMAPrecoder.frobNormSq_def, Fin.sum_univ_two]
    simp only [vecNormSq_def, Fin.sum_univ_two, P0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.normSq_zero, add_zero, zero_add]
    norm_num [Complex.normSq_apply]
  have hP0_norm : ‖P0.toEuclidean‖ = 1 := by
    have hsq : ‖P0.toEuclidean‖ ^ 2 = 1 := by rw [RSMAPrecoder.norm_toEuclidean_sq, hP0]
    nlinarith [norm_nonneg P0.toEuclidean]
  let fE := fun x ↦ f (RSMAPrecoder.ofEuclidean x)
  have hhom : ∀ (c : ℝ) (Q : EuclideanSpace ℂ (Fin 2 × Option (Fin 2))),
      ‖c • Q‖ = |c| * ‖Q‖ :=
    fun c Q ↦ by simpa [Real.norm_eq_abs] using norm_smul c Q
  have hstep_pos : ∀ x : EuclideanSpace ℂ (Fin 2 × Option (Fin 2)),
      ‖x‖ = 1 →
        0 < ‖x + backtrackingStepSize fE 1 (fun y ↦ ‖y‖) (1 / 2) (1 / 2) (1 / 2) x (subgrad x) 1 •
            subgrad x‖ := by
    intro x hx
    have ht_nonneg :
        0 ≤ backtrackingStepSize fE 1 (fun y ↦ ‖y‖) (1 / 2) (1 / 2) (1 / 2) x (subgrad x) 1 :=
      (backtrackingStepSize_satisfies fE 1 (fun y ↦ ‖y‖) (1 / 2) (1 / 2) (1 / 2) x (subgrad x) 1
        (by norm_num) (by norm_num) (by norm_num)).1.nonneg
    set t := backtrackingStepSize fE 1 (fun y ↦ ‖y‖) (1 / 2) (1 / 2) (1 / 2) x (subgrad x) 1
    have hcomb : x + t • subgrad x = (1 + t) • x := by
      dsimp only [subgrad]
      rw [add_smul, one_smul]
    rw [hcomb, hhom, abs_of_pos (by linarith), hx, mul_one]
    linarith
  have hnorm : ∀ v : ℕ,
      ‖psgaSeq fE 1 (fun y ↦ ‖y‖) (1 / 2) (1 / 2) (1 / 2) 1 subgrad P0.toEuclidean v‖ = 1 := by
    intro v
    induction v with
    | zero => exact hP0_norm
    | succ v ih =>
      rw [psgaSeq_succ, psgaUpdate_def]
      simpa only [Real.sqrt_one] using normF_frobProject 1 hhom (hstep_pos _ ih)
  have hpos : ∀ v : ℕ,
      let Pv := psgaSeq fE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2) 1 subgrad P0.toEuclidean v
      let t := backtrackingStepSize fE 1 (fun x ↦ ‖x‖) (1 / 2) (1 / 2) (1 / 2) Pv (subgrad Pv) 1
      0 < ‖Pv + t • subgrad Pv‖ := fun v ↦ hstep_pos _ (hnorm v)
  have hB : ∀ P : RSMAPrecoder 2 2, f P ≤ 1 := fun P ↦ by
    dsimp only [f]
    have hnn := P.frobNormSq_nonneg
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hsubgrad_ne : subgrad P0.toEuclidean ≠ 0 := by
    intro h0
    have hn : ‖P0.toEuclidean‖ = 0 := by simpa [subgrad] using congrArg norm h0
    linarith [hP0_norm]
  have hf_nontriv : ∃ P₁ P₂ : RSMAPrecoder 2 2, f P₁ ≠ f P₂ := by
    refine ⟨⟨0, 0⟩, P0, ?_⟩
    have hzero_sq : (⟨0, 0⟩ : RSMAPrecoder 2 2).frobNormSq = 0 := by
      rw [RSMAPrecoder.frobNormSq_def]
      simp
    dsimp only [f]
    rw [hzero_sq, hP0]
    norm_num
  have hconc := psga_rsma_precoder_tendsto (f := f) (PT := 1) (αArmijo := 1 / 2)
    (β := 1 / 2) (tMin := 1 / 2) (B := 1) (ε := 1 / 10) (m := 1) subgrad P0
    (by norm_num) hP0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpos hB (by norm_num)
  exact ⟨f, subgrad, P0, 1, 1 / 2, 1 / 2, 1 / 2, 1, 1 / 10, 1,
    by norm_num, hP0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hpos, hB, by norm_num, hsubgrad_ne, hf_nontriv, hconc⟩

end PSGAAlgorithm

end Papers.arxiv_2506_12668

end
