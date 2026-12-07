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

public import Papers.arxiv_2510_04343.MaximinBundling
public import Papers.arxiv_2510_04343.MinimaxDistribution

/-!
# Minimax Revenue Theorem and Asymptotic Equivalence of Robust Objectives

This module formalizes weak duality across maximin and minimax robust objectives (including
deterministic mechanisms), single-coordinate perturbed valuation vectors and coordinatewise
allocation monotonicity (Lemma ), the exact finite-sum revenue
expansion and tail bound under the `(N + 1)`-point adversarial distribution `wcdProdMeasure`, the
incentive-compatibility payment recursion and asymptotic minimax upper bound
`Filter.limsup (fun m ↦ minimaxRevenue m μ d) atTop ≤ μ - d / 2`
(Theorem ), and the asymptotic convergence of the general and deterministic
maximin and minimax revenue objectives to `μ - d / 2` from Section 3.1 and Section 4 of van Eck,
Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.maximinDeterministicRevenue`,
  `Papers.arxiv_2510_04343.maximinBundlingRevenue_le_maximinDeterministicRevenue`,
  `Papers.arxiv_2510_04343.maximinDeterministicRevenue_le_maximinRevenue`,
  `Papers.arxiv_2510_04343.maximinRevenue_le_minimaxRevenue`,
  `Papers.arxiv_2510_04343.minimaxBundlingRevenue_le_minimaxRevenue`
- `Papers.arxiv_2510_04343.wcdValuation0`, `Papers.arxiv_2510_04343.wcdValuation1`,
  `Papers.arxiv_2510_04343.wcdValuation0_nonneg`,
  `Papers.arxiv_2510_04343.wcdValuation1_nonneg`,
  `Papers.arxiv_2510_04343.wcd_alloc_le_of_le`, `Papers.arxiv_2510_04343.avgAlloc`,
  `Papers.arxiv_2510_04343.wcd_alloc_monotonicity`
- `Papers.arxiv_2510_04343.ptWcd`,
  `Papers.arxiv_2510_04343.expectedRevenue_wcdProdMeasure_eq_sum`,
  `Papers.arxiv_2510_04343.wcdCount`, `Papers.arxiv_2510_04343.avgPay`,
  `Papers.arxiv_2510_04343.minimaxRevenue_limsup_le`
- `Papers.arxiv_2510_04343.tendsto_minimaxRevenue`,
  `Papers.arxiv_2510_04343.tendsto_maximinRevenue`,
  `Papers.arxiv_2510_04343.tendsto_minimaxBundlingRevenue`,
  `Papers.arxiv_2510_04343.tendsto_maximinDeterministicRevenue`

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 3.1 (, `\eqref{eq:bound}`): `minimaxRevenue_limsup_le`,
    `tendsto_minimaxRevenue`, `tendsto_maximinRevenue`, `tendsto_minimaxBundlingRevenue`,
    `tendsto_maximinDeterministicRevenue`.
  - Section 4 (, `\eqref{eq:rev_split}`–`\eqref{eq:pibounds2}`):
    `expectedRevenue_wcdProdMeasure_eq_sum`, `wcdCount`, `avgPay`.
  - Section 4 (Lemma ): `wcdValuation0`, `wcdValuation1`,
    `wcd_alloc_le_of_le`, `avgAlloc`, `wcd_alloc_monotonicity`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### Deterministic Objective and Weak Duality Bounds -/

section WeakDuality

private instance instNonemptyTruthfulSet (m : ℕ) : Nonempty (truthfulSet m) :=
  ⟨⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0⟩⟩

private instance instNonemptyDeterministicTruthfulSet (m : ℕ) :
    Nonempty (deterministicTruthfulSet m) :=
  ⟨⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0,
    bundlingMechanism_isDeterministic m 0⟩⟩

/-- Normalized maximin expected revenue over all deterministic truthful direct mechanisms
`sup_{A ∈ deterministicTruthfulSet m} inf_{P ∈ meanMadProdSet m μ d} expectedRevenue A P / m`. -/
noncomputable def maximinDeterministicRevenue (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨆ A : deterministicTruthfulSet m, ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.maximinDeterministicRevenue`. -/
lemma maximinDeterministicRevenue_def (m : ℕ) (μ d : ℝ) :
    maximinDeterministicRevenue m μ d =
      ⨆ A : deterministicTruthfulSet m, ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m :=
  rfl

private lemma bddBelow_expectedRevenue_div (m : ℕ) (μ d : ℝ) (A : DirectMechanism m) :
    BddBelow (Set.range fun P : meanMadProdSet m μ d ↦ expectedRevenue A P.1 / m) :=
  ⟨0, Set.forall_mem_range.mpr fun P ↦
    div_nonneg (expectedRevenue_nonneg_of_mem_meanMadProd P.2) (Nat.cast_nonneg m)⟩

private lemma bddAbove_expectedRevenue_div {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    BddAbove (Set.range fun A : truthfulSet m ↦ expectedRevenue A.1 P / m) :=
  ⟨(m : ℝ) * μ / m, Set.forall_mem_range.mpr fun A ↦
    div_le_div_of_nonneg_right (expectedRevenue_le_mul_mean A.2 hP) (Nat.cast_nonneg m)⟩

private lemma bddAbove_iInf_expectedRevenue_div {ι : Type*} (m : ℕ) (μ d : ℝ)
    (F : ι → DirectMechanism m) (hF : ∀ a, IsTruthful (F a)) :
    BddAbove (Set.range fun a : ι ↦
      ⨅ P : meanMadProdSet m μ d, expectedRevenue (F a) P.1 / m) := by
  by_cases hne : (meanMadProdSet m μ d).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    exact ⟨(m : ℝ) * μ / m, Set.forall_mem_range.mpr fun a ↦
      (ciInf_le (bddBelow_expectedRevenue_div m μ d (F a)) ⟨P₀, hP₀⟩).trans
        (div_le_div_of_nonneg_right (expectedRevenue_le_mul_mean (hF a) hP₀) (Nat.cast_nonneg m))⟩
  · have hemp : IsEmpty (meanMadProdSet m μ d) := ⟨fun P ↦ hne ⟨P.1, P.2⟩⟩
    exact ⟨0, Set.forall_mem_range.mpr fun _ ↦ by simp⟩

/-- Weak dominance of deterministic grand bundling over deterministic truthful mechanisms in the
maximin problem: `maximinBundlingRevenue m μ d ≤ maximinDeterministicRevenue m μ d`. -/
theorem maximinBundlingRevenue_le_maximinDeterministicRevenue (m : ℕ) (μ d : ℝ) :
    maximinBundlingRevenue m μ d ≤ maximinDeterministicRevenue m μ d := by
  rw [maximinBundlingRevenue_def, maximinDeterministicRevenue_def]
  refine ciSup_le fun p ↦ ?_
  let A : deterministicTruthfulSet m := ⟨bundlingMechanism m p.1,
    bundlingMechanism_isTruthful m p.1, bundlingMechanism_isDeterministic m p.1⟩
  rw [show (⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) =
      ⨅ P : meanMadProdSet m μ d, expectedRevenue A.1 P.1 / m from
    iInf_congr fun P ↦ bundlingRevenue_eq_expectedRevenue m p.2 P.1 ▸ rfl]
  exact le_ciSup (bddAbove_iInf_expectedRevenue_div m μ d
    (fun B : deterministicTruthfulSet m ↦ B.1) (fun B ↦ B.2.1)) A

/-- Weak dominance of deterministic truthful mechanisms over general truthful mechanisms in the
maximin problem: `maximinDeterministicRevenue m μ d ≤ maximinRevenue m μ d`. -/
theorem maximinDeterministicRevenue_le_maximinRevenue (m : ℕ) (μ d : ℝ) :
    maximinDeterministicRevenue m μ d ≤ maximinRevenue m μ d :=
  ciSup_le fun A ↦ le_ciSup (bddAbove_iInf_expectedRevenue_div m μ d
    (fun B : truthfulSet m ↦ B.1) (fun B ↦ B.2)) ⟨A.1, A.2.1⟩

/-- Weak duality (max–min inequality) between general maximin and minimax truthful revenue:
`maximinRevenue m μ d ≤ minimaxRevenue m μ d`. -/
theorem maximinRevenue_le_minimaxRevenue (m : ℕ) (μ d : ℝ) :
    maximinRevenue m μ d ≤ minimaxRevenue m μ d := by
  by_cases hne : (meanMadProdSet m μ d).Nonempty
  · have : Nonempty (meanMadProdSet m μ d) := hne.to_subtype
    rw [maximinRevenue_def, minimaxRevenue_def]
    exact le_ciInf fun P ↦ ciSup_le fun A ↦
      (ciInf_le (bddBelow_expectedRevenue_div m μ d A.1) P).trans
        (le_ciSup (bddAbove_expectedRevenue_div P.2) A)
  · have hemp : IsEmpty (meanMadProdSet m μ d) := ⟨fun P ↦ hne ⟨P.1, P.2⟩⟩
    rw [maximinRevenue_def, minimaxRevenue_def]; simp

/-- Weak dominance of deterministic grand bundling over general truthful mechanisms in the
minimax problem: `minimaxBundlingRevenue m μ d ≤ minimaxRevenue m μ d`. -/
theorem minimaxBundlingRevenue_le_minimaxRevenue (m : ℕ) (μ d : ℝ) :
    minimaxBundlingRevenue m μ d ≤ minimaxRevenue m μ d := by
  by_cases hne : (meanMadProdSet m μ d).Nonempty
  · have : Nonempty (meanMadProdSet m μ d) := hne.to_subtype
    rw [minimaxBundlingRevenue_def, minimaxRevenue_def]
    refine le_ciInf fun P ↦ ?_
    have hBdd_inf : BddBelow (Set.range fun P' : meanMadProdSet m μ d ↦
        ⨆ p : {p : ℝ // 0 ≤ p}, bundlingRevenue m p.1 P'.1 / m) := by
      refine ⟨0, Set.forall_mem_range.mpr fun P' ↦ ?_⟩
      have hBdd_p : BddAbove
          (Set.range fun p : {p : ℝ // 0 ≤ p} ↦ bundlingRevenue m p.1 P'.1 / m) :=
        ⟨(m : ℝ) * μ / m, Set.forall_mem_range.mpr fun p ↦ by
          rw [bundlingRevenue_eq_expectedRevenue m p.2 P'.1]
          exact div_le_div_of_nonneg_right
            (expectedRevenue_le_mul_mean (bundlingMechanism_isTruthful m p.1) P'.2)
            (Nat.cast_nonneg m)⟩
      exact (div_nonneg (bundlingRevenue_nonneg m le_rfl P'.1) (Nat.cast_nonneg m)).trans
        (le_ciSup hBdd_p ⟨0, le_rfl⟩)
    refine (ciInf_le hBdd_inf P).trans (ciSup_le fun p ↦ ?_)
    rw [bundlingRevenue_eq_expectedRevenue m p.2 P.1]
    exact le_ciSup (bddAbove_expectedRevenue_div P.2)
      ⟨bundlingMechanism m p.1, bundlingMechanism_isTruthful m p.1⟩
  · have hemp : IsEmpty (meanMadProdSet m μ d) := ⟨fun P ↦ hne ⟨P.1, P.2⟩⟩
    rw [minimaxBundlingRevenue_def, minimaxRevenue_def]; simp

end WeakDuality

/-! ### Single-Coordinate Perturbed Valuations and Allocation Monotonicity -/

section PerturbedValuations

/-- Constant valuation vector `v^{(0)} = (x_0, \dots, x_0)` at `wcdPoint m N μ d 0`
(`\eqref{def:wcd}`). -/
noncomputable def wcdValuation0 (m N : ℕ) (μ d : ℝ) : Fin m → ℝ :=
  fun _ ↦ wcdPoint m N μ d 0

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdValuation0`. -/
lemma wcdValuation0_def (m N : ℕ) (μ d : ℝ) :
    wcdValuation0 m N μ d = fun _ ↦ wcdPoint m N μ d 0 :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_04343.wcdValuation0`. -/
@[simp, grind =]
theorem wcdValuation0_apply (m N : ℕ) (μ d : ℝ) (i : Fin m) :
    wcdValuation0 m N μ d i = wcdPoint m N μ d 0 :=
  rfl

/-- Single-coordinate perturbed valuation vector `v^{(n, j)}` equal to `wcdPoint m N μ d n` at
coordinate `j` and `wcdPoint m N μ d 0` elsewhere. -/
noncomputable def wcdValuation1 (m N : ℕ) (μ d : ℝ) (n : Fin (N + 1)) (j : Fin m) :
    Fin m → ℝ :=
  Function.update (wcdValuation0 m N μ d) j (wcdPoint m N μ d n)

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdValuation1`. -/
lemma wcdValuation1_def (m N : ℕ) (μ d : ℝ) (n : Fin (N + 1)) (j : Fin m) :
    wcdValuation1 m N μ d n j =
      Function.update (wcdValuation0 m N μ d) j (wcdPoint m N μ d n) :=
  rfl

/-- At atom index `0`, `wcdValuation1 m N μ d 0 j` coincides with `wcdValuation0 m N μ d`. -/
@[simp]
theorem wcdValuation1_zero (m N : ℕ) (μ d : ℝ) (j : Fin m) :
    wcdValuation1 m N μ d 0 j = wcdValuation0 m N μ d :=
  Function.update_eq_self j (wcdValuation0 m N μ d)

/-- Diagonal evaluation `wcdValuation1 m N μ d n j j = wcdPoint m N μ d n`. -/
@[simp]
theorem wcdValuation1_self (m N : ℕ) (μ d : ℝ) (n : Fin (N + 1)) (j : Fin m) :
    wcdValuation1 m N μ d n j j = wcdPoint m N μ d n := by
  rw [wcdValuation1_def, Function.update_self]

/-- Off-diagonal evaluation `wcdValuation1 m N μ d n j i = wcdPoint m N μ d 0` for `i ≠ j`. -/
theorem wcdValuation1_of_ne {m N : ℕ} {μ d : ℝ} {n : Fin (N + 1)} {i j : Fin m}
    (hij : i ≠ j) :
    wcdValuation1 m N μ d n j i = wcdPoint m N μ d 0 := by
  rw [wcdValuation1_def, Function.update_of_ne hij, wcdValuation0_apply]

/-- Coordinatewise nonnegativity of `wcdValuation0 m N μ d`. -/
theorem wcdValuation0_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N) (i : Fin m) :
    0 ≤ wcdValuation0 m N μ d i :=
  wcdPoint_zero_nonneg hN hm hd hd_lt hα

/-- Coordinatewise nonnegativity of `wcdValuation1 m N μ d n j`. -/
theorem wcdValuation1_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    (n : Fin (N + 1)) (j i : Fin m) :
    0 ≤ wcdValuation1 m N μ d n j i := by
  by_cases hij : i = j
  · subst hij; rw [wcdValuation1_self]; exact wcdPoint_nonneg hN hm hd hd_lt hα n
  · rw [wcdValuation1_of_ne hij]; exact wcdPoint_zero_nonneg hN hm hd hd_lt hα

/-- Incentive-compatibility monotonicity of coordinatewise allocations along single-coordinate
perturbations `wcdValuation1`. -/
theorem wcd_alloc_le_of_le {m N : ℕ} {μ d : ℝ} {A : DirectMechanism m}
    (hA : A ∈ truthfulSet m) {a b : Fin (N + 1)} {j : Fin m}
    (ha : ∀ i, 0 ≤ wcdValuation1 m N μ d a j i)
    (hb : ∀ i, 0 ≤ wcdValuation1 m N μ d b j i)
    (hab : wcdPoint m N μ d a ≤ wcdPoint m N μ d b) :
    A.alloc (wcdValuation1 m N μ d a j) j ≤ A.alloc (wcdValuation1 m N μ d b j) j := by
  rcases eq_or_lt_of_le hab with heq | hlt
  · rw [show wcdValuation1 m N μ d a j = wcdValuation1 m N μ d b j by
      rw [wcdValuation1_def, wcdValuation1_def, heq]]
  · set v := wcdValuation1 m N μ d b j
    set w := wcdValuation1 m N μ d a j
    have hic1 := (isIncentiveCompatible_iff A).mp hA.1 v w hb ha
    have hic2 := (isIncentiveCompatible_iff A).mp hA.1 w v ha hb
    have hsum_nn : 0 ≤ ∑ i : Fin m, (A.alloc v i - A.alloc w i) * (v i - w i) := by
      have hring : (∑ i : Fin m, (A.alloc v i - A.alloc w i) * (v i - w i)) =
          ((∑ i, A.alloc v i * v i) - A.pay v - ((∑ i, A.alloc w i * v i) - A.pay w)) +
            ((∑ i, A.alloc w i * w i) - A.pay w - ((∑ i, A.alloc v i * w i) - A.pay v)) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      linarith
    have hterm : ∀ i : Fin m, (A.alloc v i - A.alloc w i) * (v i - w i) =
        if i = j then (A.alloc v j - A.alloc w j) * (wcdPoint m N μ d b - wcdPoint m N μ d a)
        else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; dsimp only [v, w]; rw [wcdValuation1_self, wcdValuation1_self, ite_eq_left rfl]
      · dsimp only [v, w]
        rw [wcdValuation1_of_ne hij, wcdValuation1_of_ne hij, sub_self, mul_zero, ite_eq_right hij]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ j)] at hsum_nn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hsum_nn (sub_pos.mpr hlt))

/-- Average single-coordinate allocation probability
`\bar{s}_n = (1 / m) * \sum_{j=1}^m z_j(v^{(n, j)})` at level `n : Fin (N + 1)`. -/
noncomputable def avgAlloc {m : ℕ} (A : DirectMechanism m) (N : ℕ) (μ d : ℝ)
    (n : Fin (N + 1)) : ℝ :=
  (∑ j : Fin m, A.alloc (wcdValuation1 m N μ d n j) j) / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.avgAlloc`. -/
lemma avgAlloc_def {m : ℕ} (A : DirectMechanism m) (N : ℕ) (μ d : ℝ) (n : Fin (N + 1)) :
    avgAlloc A N μ d n = (∑ j : Fin m, A.alloc (wcdValuation1 m N μ d n j) j) / m :=
  rfl

/-- Nonnegativity `0 ≤ avgAlloc A N μ d n`. -/
theorem avgAlloc_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    (A : DirectMechanism m) (n : Fin (N + 1)) :
    0 ≤ avgAlloc A N μ d n :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦
    A.alloc_nonneg (wcdValuation1_nonneg hN hm hd hd_lt hα n j) j) (Nat.cast_nonneg m)

/-- Unit upper bound `avgAlloc A N μ d n ≤ 1`. -/
theorem avgAlloc_le_one {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    (A : DirectMechanism m) (n : Fin (N + 1)) :
    avgAlloc A N μ d n ≤ 1 := by
  rw [avgAlloc_def, div_le_one (Nat.cast_pos.mpr (by omega))]
  exact (Finset.sum_le_sum fun j _ ↦
    A.alloc_le_one (wcdValuation1_nonneg hN hm hd hd_lt hα n j) j).trans_eq (by simp)

/-- Monotonicity of averaged single-coordinate allocations: for any
truthful mechanism `A ∈ truthfulSet m`, `Monotone (avgAlloc A N μ d)`. -/
theorem wcd_alloc_monotonicity {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) :
    Monotone (avgAlloc A N μ d) := fun a b hab ↦
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦
    wcd_alloc_le_of_le hA (wcdValuation1_nonneg hN hm hd hd_lt hα a j)
      (wcdValuation1_nonneg hN hm hd hd_lt hα b j) (wcdPoint_monotone hN hm hd hab))
    (Nat.cast_nonneg m)

/-- Nonnegativity of successive differences
`avgAlloc A N μ d n.succ - avgAlloc A N μ d n.castSucc` (`\Delta_n \ge 0`). -/
theorem avgAlloc_succ_sub_castSucc_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) (n : Fin N) :
    0 ≤ avgAlloc A N μ d n.succ - avgAlloc A N μ d n.castSucc :=
  sub_nonneg.mpr ((wcd_alloc_monotonicity hN hm hd hd_lt hα hA) (Fin.castSucc_le_succ n))

end PerturbedValuations

/-! ### Exact Finite-Sum Revenue Expansion and Tail Bound -/

section FiniteExpansionAndTail

/-- Valuation vector `i ↦ wcdPoint m N μ d (f i)` indexed by `f : Fin m → Fin (N + 1)`. -/
noncomputable def ptWcd (m N : ℕ) (μ d : ℝ) (f : Fin m → Fin (N + 1)) : Fin m → ℝ :=
  fun i ↦ wcdPoint m N μ d (f i)

/-- Unfolding formula for `Papers.arxiv_2510_04343.ptWcd`. -/
lemma ptWcd_def (m N : ℕ) (μ d : ℝ) (f : Fin m → Fin (N + 1)) :
    ptWcd m N μ d f = fun i ↦ wcdPoint m N μ d (f i) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_04343.ptWcd`. -/
@[simp, grind =]
theorem ptWcd_apply (m N : ℕ) (μ d : ℝ) (f : Fin m → Fin (N + 1)) (i : Fin m) :
    ptWcd m N μ d f i = wcdPoint m N μ d (f i) :=
  rfl

private noncomputable def wcdTupleWeights (m N : ℕ) (f : Fin m → Fin (N + 1)) : ℝ :=
  ∏ i : Fin m, wcdWeight m N (f i)

/-- Exact finite-sum expansion of expected mechanism revenue under `wcdProdMeasure m N μ d` for
`1 ≤ N` and `2 ≤ m`. -/
theorem expectedRevenue_wcdProdMeasure_eq_sum {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    (μ d : ℝ) (A : DirectMechanism m) :
    expectedRevenue A (wcdProdMeasure m N μ d) =
      ∑ f : Fin m → Fin (N + 1),
        (∏ i : Fin m, wcdWeight m N (f i)) * A.pay (ptWcd m N μ d f) := by
  classical
  have hw_nn : ∀ f ∈ (Finset.univ : Finset (Fin m → Fin (N + 1))), 0 ≤ wcdTupleWeights m N f :=
    fun f _ ↦ Finset.prod_nonneg fun i _ ↦ wcdWeight_nonneg hN hm (f i)
  have hw_sum : ∑ f ∈ (Finset.univ : Finset (Fin m → Fin (N + 1))), wcdTupleWeights m N f = 1 := by
    simp_rw [wcdTupleWeights, ← Fintype.prod_sum
      (fun (_ : Fin m) (k : Fin (N + 1)) ↦ wcdWeight m N k), sum_wcdWeight hN hm,
      Finset.prod_const_one]
  let μ₀ := finsetWeightMeasure Finset.univ (wcdTupleWeights m N) hw_nn hw_sum
  have hprob₀ : @IsProbabilityMeasure _ ⊤ μ₀ :=
    instIsProbabilityMeasureFinsetWeightMeasure Finset.univ (wcdTupleWeights m N) hw_nn hw_sum
  let φ : ↥(Finset.univ : Finset (Fin m → Fin (N + 1))) → Fin m → ℝ :=
    fun f ↦ ptWcd m N μ d f.1
  have hφ : @Measurable _ (Fin m → ℝ) ⊤ _ φ := fun _ _ ↦ trivial
  let ν : Measure (Fin m → ℝ) := @Measure.map _ (Fin m → ℝ) ⊤ _ φ μ₀
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [@Measure.map_apply _ (Fin m → ℝ) ⊤ _ μ₀ φ hφ Set.univ MeasurableSet.univ, Set.preimage_univ]
    exact @measure_univ _ ⊤ μ₀ hprob₀⟩
  have hpi : Measure.pi (wcdProdMeasure m N μ d) = ν := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _)
      (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top (wcdProdMeasure m N μ d i) (s i)),
      ENNReal.toReal_prod]
    change ν.real (Set.pi Set.univ s) = ∏ i : Fin m, (wcdProdMeasure m N μ d i).real (s i)
    have h1 : ν.real (Set.pi Set.univ s) =
        μ₀.real {f : ↥(Finset.univ : Finset (Fin m → Fin (N + 1))) |
          ptWcd m N μ d f.1 ∈ Set.pi Set.univ s} := by
      simp only [ν, Measure.real]
      rw [@Measure.map_apply _ (Fin m → ℝ) ⊤ _ μ₀ φ hφ
        (Set.pi Set.univ s) (MeasurableSet.univ_pi hs)]; rfl
    rw [h1, finsetWeightMeasure_real_setOf Finset.univ (wcdTupleWeights m N) hw_nn hw_sum
      (fun f ↦ ptWcd m N μ d f ∈ Set.pi Set.univ s)]
    have hsum_prod : (∑ f : Fin m → Fin (N + 1),
        {j | ptWcd m N μ d j ∈ Set.pi Set.univ s}.indicator (wcdTupleWeights m N) f) =
        ∑ f : Fin m → Fin (N + 1), ∏ i : Fin m,
          Set.indicator (s i) 1 (wcdPoint m N μ d (f i)) * wcdWeight m N (f i) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : f ∈ {j | ptWcd m N μ d j ∈ Set.pi Set.univ s}
      · have hmem : ∀ i, wcdPoint m N μ d (f i) ∈ s i := by simpa [ptWcd_def] using hf
        rw [Set.indicator_of_mem hf, wcdTupleWeights]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [Set.indicator_of_mem (hmem i)]
      · obtain ⟨i₀, hi₀⟩ : ∃ i, wcdPoint m N μ d (f i) ∉ s i := by simpa [ptWcd_def] using hf
        rw [Set.indicator_of_notMem hf]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by rw [Set.indicator_of_notMem hi₀, zero_mul])).symm
    rw [hsum_prod, ← Fintype.prod_sum (fun (i : Fin m) (k : Fin (N + 1)) ↦
      Set.indicator (s i) 1 (wcdPoint m N μ d k) * wcdWeight m N k)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [wcdProdMeasure_apply, ← integral_indicator_one (hs i),
      integral_wcdProbMeasure hN hm μ d (Set.indicator (s i) 1)]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [expectedRevenue_def, hpi,
    integral_map (m := ⊤) (μ := μ₀) (φ := φ) (f := A.pay) hφ.aemeasurable
      A.measurable_pay.aestronglyMeasurable,
    integral_finsetWeightMeasure Finset.univ (wcdTupleWeights m N) hw_nn hw_sum
      (fun f ↦ A.pay (ptWcd m N μ d f))]
  rfl

/-- Number of coordinates `i : Fin m` at which `f : Fin m → Fin (N + 1)` takes a positive atom
index `f i ≠ 0` (`C_α(v)` in ). -/
def wcdCount {m N : ℕ} (f : Fin m → Fin (N + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0).card

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdCount`. -/
lemma wcdCount_def {m N : ℕ} (f : Fin m → Fin (N + 1)) :
    wcdCount f = (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0).card :=
  rfl

private lemma wcdCount_eq_zero_iff {m N : ℕ} (f : Fin m → Fin (N + 1)) :
    wcdCount f = 0 ↔ f = fun _ ↦ 0 := by
  rw [wcdCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [funext_iff]

private lemma sum_univ_eq_zero_add_one_add_ge_two {m N : ℕ}
    (G : (Fin m → Fin (N + 1)) → ℝ) :
    ∑ f : Fin m → Fin (N + 1), G f =
      G (fun _ ↦ 0) +
        (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ wcdCount f = 1), G f) +
        (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ 2 ≤ wcdCount f), G f) := by
  have h00 : wcdCount (fun _ : Fin m ↦ (0 : Fin (N + 1))) = 0 := (wcdCount_eq_zero_iff _).mpr rfl
  have hpt : ∀ f : Fin m → Fin (N + 1), G f = (if f = fun _ ↦ 0 then G f else 0) +
      (if wcdCount f = 1 then G f else 0) + (if 2 ≤ wcdCount f then G f else 0) := fun f ↦ by
    by_cases h0 : f = fun _ ↦ 0
    · subst h0; simp [h00]
    · have hc0 : wcdCount f ≠ 0 := fun hc ↦ h0 ((wcdCount_eq_zero_iff f).mp hc)
      rcases eq_or_ne (wcdCount f) 1 with h1 | h1
      · simp [h0, h1]
      · have h2 : 2 ≤ wcdCount f := by omega
        simp [h0, h1, h2]
  rw [Finset.sum_congr rfl fun f _ ↦ hpt f, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_filter, Finset.sum_filter]

private def singleCoordIdx {m N : ℕ} (n : Fin N) (j : Fin m) : Fin m → Fin (N + 1) :=
  Function.update (fun _ ↦ 0) j n.succ

private lemma filter_singleCoordIdx_ne_zero {m N : ℕ} (n : Fin N) (j : Fin m) :
    (Finset.univ.filter fun i : Fin m ↦ singleCoordIdx n j i ≠ 0) = {j} := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases hij : i = j <;> simp [singleCoordIdx, hij, Fin.succ_ne_zero]

private lemma ne_zero_of_filter_eq_singleton {m N : ℕ} {f : Fin m → Fin (N + 1)} {j : Fin m}
    (hj : (Finset.univ.filter fun i : Fin m ↦ f i ≠ 0) = {j}) : f j ≠ 0 :=
  have hm : j ∈ Finset.univ.filter (fun i : Fin m ↦ f i ≠ 0) :=
    hj ▸ Finset.mem_singleton_self j
  (Finset.mem_filter.mp hm).2

private lemma sum_wcdCount_eq_one {m N : ℕ} (μ d : ℝ) (A : DirectMechanism m) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ wcdCount f = 1),
        (∏ i : Fin m, wcdWeight m N (f i)) * A.pay (ptWcd m N μ d f)) =
      ∑ n : Fin N, ∑ j : Fin m,
        (wcdAlpha m N) ^ (m - 1) * wcdWeight m N n.succ *
          A.pay (wcdValuation1 m N μ d n.succ j) := by
  classical
  have hbij : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin m)),
      (∏ i : Fin m, wcdWeight m N (singleCoordIdx p.1 p.2 i)) *
        A.pay (ptWcd m N μ d (singleCoordIdx p.1 p.2)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ wcdCount f = 1),
        (∏ i : Fin m, wcdWeight m N (f i)) * A.pay (ptWcd m N μ d f) := by
    refine Finset.sum_bij' (fun p _ ↦ singleCoordIdx p.1 p.2)
      (fun f hf ↦
        let j := Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2)
        have hj := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2)
        (Fin.pred (f j) (ne_zero_of_filter_eq_singleton hj), j))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [wcdCount_def, filter_singleCoordIdx_ne_zero, Finset.card_singleton]⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨n, j⟩ _
      have hcnt : wcdCount (singleCoordIdx n j) = 1 := by
        rw [wcdCount_def, filter_singleCoordIdx_ne_zero, Finset.card_singleton]
      have hj_eq : Classical.choose (Finset.card_eq_one.mp hcnt) = j :=
        Finset.singleton_injective
          ((Classical.choose_spec (Finset.card_eq_one.mp hcnt)).symm.trans
            (filter_singleCoordIdx_ne_zero n j))
      have hval : singleCoordIdx n j (Classical.choose (Finset.card_eq_one.mp hcnt)) = n.succ := by
        rw [hj_eq, singleCoordIdx, Function.update_self]
      exact Prod.ext (Fin.ext (by simp [hval])) hj_eq
    · intro f hf
      let j := Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2)
      have hj := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hf).2)
      ext i; by_cases hij : i = j
      · rw [hij, singleCoordIdx, Function.update_self]
        exact congrArg Fin.val (Fin.succ_pred (f j) (ne_zero_of_filter_eq_singleton hj))
      · have hfi : f i = 0 := by
          simpa using (hj ▸ Finset.mem_singleton.not.mpr hij :
            i ∉ Finset.univ.filter (fun k : Fin m ↦ f k ≠ 0))
        rw [singleCoordIdx, Function.update_of_ne hij, hfi]
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt : ptWcd m N μ d (singleCoordIdx n j) = wcdValuation1 m N μ d n.succ j := by
    ext i; by_cases hij : i = j <;> simp [singleCoordIdx, hij, wcdValuation1_of_ne]
  have hprod : (∏ i : Fin m, wcdWeight m N (singleCoordIdx n j i)) =
      (wcdAlpha m N) ^ (m - 1) * wcdWeight m N n.succ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ wcdWeight m N (singleCoordIdx n j i))
      (Finset.mem_univ j), show singleCoordIdx n j j = n.succ by simp [singleCoordIdx],
      Finset.prod_congr rfl fun i hi ↦ by
        rw [singleCoordIdx, Function.update_of_ne (Finset.ne_of_mem_erase hi), wcdWeight_zero],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, mul_comm]
  rw [hpt, hprod]

private lemma prod_wcdWeight_subset_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    (t : Finset (Fin m)) {f : Fin m → Fin (N + 1)} {j₀ : Fin m}
    (hj₀ : j₀ ∈ t) (hfj : f j₀ ≠ 0) :
    (∏ j ∈ t, wcdWeight m N (f j)) ≤ 1 - wcdAlpha m N := by
  let n : Fin N := Fin.pred (f j₀) hfj
  rw [← Finset.mul_prod_erase t (fun j ↦ wcdWeight m N (f j)) hj₀]
  have h1 := Finset.prod_le_one₀ (fun j _ ↦ wcdWeight_nonneg hN hm (f j))
    (fun j _ ↦ wcdWeight_le_one hN hm (f j)) (s := t.erase j₀)
  exact ((mul_le_mul_of_nonneg_left h1 (wcdWeight_nonneg hN hm (f j₀))).trans_eq
    (by rw [mul_one, (Fin.succ_pred (f j₀) hfj).symm])).trans (wcdWeight_succ_le hN hm n)

private lemma term_tail_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m)
    {f : Fin m → Fin (N + 1)} (hf : 2 ≤ wcdCount f) :
    ((∏ j : Fin m, wcdWeight m N (f j)) * A.pay (ptWcd m N μ d f)) / m ≤
      (2 * μ) * (1 - wcdAlpha m N) := by
  have hμ : 0 < μ := by linarith
  have hpt_nn : ∀ i : Fin m, 0 ≤ ptWcd m N μ d f i :=
    fun i ↦ wcdPoint_nonneg hN hm hd hd_lt hα (f i)
  have hir : A.pay (ptWcd m N μ d f) ≤ ∑ i : Fin m, ptWcd m N μ d f i :=
    (sub_nonneg.mp ((isIndividuallyRational_iff A).mp hA.2 (ptWcd m N μ d f) hpt_nn)).trans
      (Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_right (A.alloc_le_one hpt_nn i) (hpt_nn i)).trans_eq (one_mul _))
  have hw_nn : 0 ≤ ∏ j : Fin m, wcdWeight m N (f j) :=
    Finset.prod_nonneg fun j _ ↦ wcdWeight_nonneg hN hm (f j)
  have hcoord : ∀ i : Fin m,
      (∏ j : Fin m, wcdWeight m N (f j)) * ptWcd m N μ d f i ≤
        (2 * μ) * (1 - wcdAlpha m N) := fun i ↦ by
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ f j ≠ 0
    have hS_ge : 2 ≤ S.card := hf
    by_cases hi : f i = 0
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hw_le := prod_wcdWeight_subset_le hN hm Finset.univ (Finset.mem_univ j₀)
        (Finset.mem_filter.mp hj₀).2
      have hx0_le : wcdPoint m N μ d 0 ≤ μ := (wcdPoint_zero_le hN hm hd).trans (by linarith)
      rw [ptWcd_apply, hi]
      have hmul := mul_le_mul hw_le hx0_le (wcdPoint_zero_nonneg hN hm hd hd_lt hα)
        (one_sub_wcdAlpha_pos hN (by omega)).le
      nlinarith [(one_sub_wcdAlpha_pos hN (by omega)).le]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hiS]; omega : 0 < (S.erase i).card)
      have herase_le := prod_wcdWeight_subset_le hN hm (Finset.univ.erase i)
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj₀, Finset.mem_univ _⟩)
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₀)).2
      let n : Fin N := Fin.pred (f i) hi
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ wcdWeight m N (f j)) (Finset.mem_univ i)]
      have hmul_le : ptWcd m N μ d f i * wcdWeight m N (f i) ≤ 2 * μ := by
        rw [ptWcd_apply, (Fin.succ_pred (f i) hi).symm, wcdPoint_mul_wcdWeight_succ hN hm μ d n]
        have hw1 := wcdWeight_le_one hN hm n.succ
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hdN : d / (2 * N) ≤ μ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        nlinarith
      have herase_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, wcdWeight m N (f j) :=
        Finset.prod_nonneg fun j _ ↦ wcdWeight_nonneg hN hm (f j)
      calc
        _ = (ptWcd m N μ d f i * wcdWeight m N (f i)) *
              (∏ j ∈ Finset.univ.erase i, wcdWeight m N (f j)) := by ring
        _ ≤ (2 * μ) * (1 - wcdAlpha m N) := mul_le_mul hmul_le herase_le herase_nn (by positivity)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
  calc
    _ ≤ (∏ j : Fin m, wcdWeight m N (f j)) * ∑ i : Fin m, ptWcd m N μ d f i :=
          mul_le_mul_of_nonneg_left hir hw_nn
    _ = ∑ i : Fin m, (∏ j : Fin m, wcdWeight m N (f j)) * ptWcd m N μ d f i :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin m, (2 * μ) * (1 - wcdAlpha m N) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (2 * μ) * (1 - wcdAlpha m N) * m := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma tail_sum_div_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ 2 ≤ wcdCount f),
        (∏ i : Fin m, wcdWeight m N (f i)) * A.pay (ptWcd m N μ d f)) / m ≤
      2 * μ * Real.exp (-m) := by
  have hμ : 0 < μ := by linarith
  have h1α : 0 ≤ 1 - wcdAlpha m N := (one_sub_wcdAlpha_pos hN (by omega)).le
  have hcard : ((Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ 2 ≤ wcdCount f)).card : ℝ) ≤
      (N + 1 : ℝ) ^ m := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin m → Fin (N + 1)))
      (fun f ↦ 2 ≤ wcdCount f)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hexp_bound : ((N + 1 : ℝ) ^ m) * (1 - wcdAlpha m N) ≤ Real.exp (-m) := by
    rw [one_sub_wcdAlpha_eq, Real.exp_neg, mul_inv]
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN1 : (N + 1 : ℝ) ≤ 2 * N := by linarith
    have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hNm : (1 : ℝ) ≤ N * m := by nlinarith
    have hnum_le : (N + 1 : ℝ) ^ m ≤ (N * m : ℝ) ^ (m + 1) := by
      calc
        (N + 1 : ℝ) ^ m ≤ (2 * N : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hN1 m
        _ = (2 : ℝ) ^ m * (N : ℝ) ^ m := by ring
        _ ≤ (m : ℝ) ^ m * (N : ℝ) ^ m := by gcongr
        _ ≤ (m : ℝ) ^ m * (N : ℝ) ^ m * (N * m : ℝ) :=
              le_mul_of_one_le_right (by positivity) hNm
        _ = (N * m : ℝ) ^ (m + 1) := by ring
    have hdiv_le : (N + 1 : ℝ) ^ m * ((N * m : ℝ) ^ (m + 1))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ hnum_le (by positivity)
    nlinarith [inv_pos.mpr (Real.exp_pos m)]
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _f ∈ Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ 2 ≤ wcdCount f),
          (2 * μ) * (1 - wcdAlpha m N) := Finset.sum_le_sum fun f hf ↦
          term_tail_le hN hm hd hd_lt hα hA (Finset.mem_filter.mp hf).2
    _ = ((Finset.univ.filter (fun f : Fin m → Fin (N + 1) ↦ 2 ≤ wcdCount f)).card : ℝ) *
          ((2 * μ) * (1 - wcdAlpha m N)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1 : ℝ) ^ m * ((2 * μ) * (1 - wcdAlpha m N)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) h1α)
    _ = 2 * μ * ((N + 1 : ℝ) ^ m * (1 - wcdAlpha m N)) := by ring
    _ ≤ 2 * μ * Real.exp (-m) := mul_le_mul_of_nonneg_left hexp_bound (by positivity)

end FiniteExpansionAndTail

/-! ### IC/IR Payment Recursion and Minimax Revenue Theorem -/

section MinimaxRevenueTheorem

/-- Average payment `\bar{π}_n = (1 / m) * \sum_{j=1}^m π(v^{(n, j)})` at atom level
`n : Fin (N + 1)`. -/
noncomputable def avgPay {m : ℕ} (A : DirectMechanism m) (N : ℕ) (μ d : ℝ)
    (n : Fin (N + 1)) : ℝ :=
  (∑ j : Fin m, A.pay (wcdValuation1 m N μ d n j)) / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.avgPay`. -/
lemma avgPay_def {m : ℕ} (A : DirectMechanism m) (N : ℕ) (μ d : ℝ) (n : Fin (N + 1)) :
    avgPay A N μ d n = (∑ j : Fin m, A.pay (wcdValuation1 m N μ d n j)) / m :=
  rfl

private noncomputable def avgAllocDiff {m : ℕ} (A : DirectMechanism m) (N : ℕ) (μ d : ℝ)
    (k : Fin N) : ℝ :=
  avgAlloc A N μ d k.succ - avgAlloc A N μ d k.castSucc

private lemma avgPay_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    (A : DirectMechanism m) (n : Fin (N + 1)) :
    0 ≤ avgPay A N μ d n :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦
    A.pay_nonneg _ (wcdValuation1_nonneg hN hm hd hd_lt hα n j)) (Nat.cast_nonneg m)

private lemma avgPay_zero_eq {m N : ℕ} (hm : 1 ≤ m) (μ d : ℝ) (A : DirectMechanism m) :
    avgPay A N μ d 0 = A.pay (wcdValuation0 m N μ d) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgPay_def]; simp [hm0]

private lemma avgPay_zero_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) :
    avgPay A N μ d 0 ≤ (m : ℝ) * wcdPoint m N μ d 0 * avgAlloc A N μ d 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hir := sub_nonneg.mp ((isIndividuallyRational_iff A).mp hA.2 (wcdValuation0 m N μ d)
    (wcdValuation0_nonneg hN hm hd hd_lt hα))
  rw [avgPay_zero_eq (by omega) μ d A, avgAlloc_def]
  simp only [wcdValuation1_zero, wcdValuation0_apply, ← Finset.sum_mul] at hir ⊢
  exact hir.trans_eq (by field_simp [hm0])

private lemma avgPay_succ_le_castSucc {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) (n : Fin N) :
    avgPay A N μ d n.succ ≤ avgPay A N μ d n.castSucc +
      (wcdPoint m N μ d n.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d n +
      wcdPoint m N μ d 0 * m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx0_nn := wcdPoint_zero_nonneg hN hm hd hd_lt hα
  have hcoord : ∀ j : Fin m,
      A.pay (wcdValuation1 m N μ d n.succ j) ≤ A.pay (wcdValuation1 m N μ d n.castSucc j) +
        (wcdPoint m N μ d n.succ - wcdPoint m N μ d 0) *
          (A.alloc (wcdValuation1 m N μ d n.succ j) j -
            A.alloc (wcdValuation1 m N μ d n.castSucc j) j) +
        wcdPoint m N μ d 0 * m := fun j ↦ by
    set v := wcdValuation1 m N μ d n.succ j
    set w := wcdValuation1 m N μ d n.castSucc j
    have hv_nn := wcdValuation1_nonneg hN hm hd hd_lt hα n.succ j
    have hw_nn := wcdValuation1_nonneg hN hm hd hd_lt hα n.castSucc j
    have hic := (isIncentiveCompatible_iff A).mp hA.1 v w hv_nn hw_nn
    have hsplit : (∑ i : Fin m, (A.alloc v i - A.alloc w i) * v i) =
        (wcdPoint m N μ d n.succ - wcdPoint m N μ d 0) * (A.alloc v j - A.alloc w j) +
          wcdPoint m N μ d 0 * ((∑ i : Fin m, A.alloc v i) - ∑ i : Fin m, A.alloc w i) := by
      have hterm : ∀ i : Fin m, (A.alloc v i - A.alloc w i) * v i =
          wcdPoint m N μ d 0 * (A.alloc v i - A.alloc w i) +
            if i = j then
              (wcdPoint m N μ d n.succ - wcdPoint m N μ d 0) * (A.alloc v j - A.alloc w j)
            else 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; dsimp only [v, w]; rw [wcdValuation1_self, ite_eq_left rfl]; ring
        · dsimp only [v, w]; rw [wcdValuation1_of_ne hij, ite_eq_right hij]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), add_comm]
    have hsum_v : (∑ i : Fin m, A.alloc v i) ≤ m :=
      (Finset.sum_le_sum fun i _ ↦ A.alloc_le_one hv_nn i).trans_eq (by simp)
    have hsum_w : 0 ≤ ∑ i : Fin m, A.alloc w i :=
      Finset.sum_nonneg fun i _ ↦ A.alloc_nonneg hw_nn i
    have hprod_le := mul_le_mul_of_nonneg_left (by linarith :
      (∑ i : Fin m, A.alloc v i) - ∑ i : Fin m, A.alloc w i ≤ m) hx0_nn
    have hpay_le : A.pay v ≤ A.pay w + ∑ i : Fin m, (A.alloc v i - A.alloc w i) * v i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
    linarith
  rw [avgPay_def, avgPay_def, avgAllocDiff, avgAlloc_def, avgAlloc_def]
  have hsum : (∑ j : Fin m, A.pay (wcdValuation1 m N μ d n.succ j)) ≤
      (∑ j : Fin m, A.pay (wcdValuation1 m N μ d n.castSucc j)) +
        (wcdPoint m N μ d n.succ - wcdPoint m N μ d 0) *
          ((∑ j : Fin m, A.alloc (wcdValuation1 m N μ d n.succ j) j) -
            ∑ j : Fin m, A.alloc (wcdValuation1 m N μ d n.castSucc j) j) +
        wcdPoint m N μ d 0 * m * m := by
    refine (Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  exact (div_le_div_of_nonneg_right hsum hm_pos.le).trans_eq (by field_simp [hm0])

private lemma avgPay_nat_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) (n : ℕ) (hn : n ≤ N) :
    avgPay A N μ d ⟨n, by omega⟩ ≤
      (n : ℝ) * wcdPoint m N μ d 0 * m + m * wcdPoint m N μ d 0 * avgAlloc A N μ d 0 +
        ∑ k : Fin N, if k.val < n then
          (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0 := by
  induction n with
  | zero =>
    rw [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from Fin.ext rfl]
    simpa using avgPay_zero_le hN hm hd hd_lt hα hA
  | succ n ih =>
    let n' : Fin N := ⟨n, by omega⟩
    have hstep := avgPay_succ_le_castSucc hN hm hd hd_lt hα hA n'
    have hih := ih (by omega)
    rw [show (⟨n, by omega⟩ : Fin (N + 1)) = n'.castSucc from Fin.ext rfl] at hih
    rw [show (⟨n + 1, by omega⟩ : Fin (N + 1)) = n'.succ from Fin.ext rfl]
    have hsum_split :
        (∑ k : Fin N, if k.val < n + 1 then
          (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0) =
        (∑ k : Fin N, if k.val < n then
          (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0) +
        (wcdPoint m N μ d n'.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d n' := by
      have hite : ∀ k : Fin N,
          (if k.val < n + 1 then
            (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0) =
          (if k.val < n then
            (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0) +
          (if k = n' then
            (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0) :=
        fun k ↦ by
          by_cases hk : k = n'
          · subst hk; simp [n']
          · have hlt : (k.val < n + 1) ↔ (k.val < n) := by
              have : k.val ≠ n := fun h ↦ hk (Fin.ext h); omega
            simp [hk, hlt]
      rw [Finset.sum_congr rfl fun k _ ↦ hite k, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ n')]
    have hcast_succ : ((n + 1 : ℕ) : ℝ) * wcdPoint m N μ d 0 * m =
        (n : ℝ) * wcdPoint m N μ d 0 * m + wcdPoint m N μ d 0 * m := by push_cast; ring
    linarith

private lemma avgPay_succ_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {μ d : ℝ}
    (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) (n : Fin N) :
    avgPay A N μ d n.succ ≤ (N + 1 : ℝ) * m * (μ - d / 2) +
      ∑ k : Fin N, if k ≤ n then
        (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0 := by
  have hraw := avgPay_nat_le hN hm hd hd_lt hα hA (n.val + 1) (by omega)
  rw [show (⟨n.val + 1, by omega⟩ : Fin (N + 1)) = n.succ from Fin.ext rfl] at hraw
  have hx0_nn := wcdPoint_zero_nonneg hN hm hd hd_lt hα
  have hx0_le : wcdPoint m N μ d 0 ≤ μ - d / 2 := wcdPoint_zero_le hN hm hd
  have hs0_le := avgAlloc_le_one hN hm hd hd_lt hα A 0
  have hn_le : ((n.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : n.val + 1 ≤ N)
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hn_le hx0_le hx0_nn (Nat.cast_nonneg N)) hm_nn
  have h2 : (m : ℝ) * wcdPoint m N μ d 0 * avgAlloc A N μ d 0 ≤ (m : ℝ) * (μ - d / 2) :=
    (mul_le_mul_of_nonneg_left hs0_le (mul_nonneg hm_nn hx0_nn)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hx0_le hm_nn)
  have hsum_eq :
      (∑ k : Fin N, if k.val < n.val + 1 then
        (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0) =
      ∑ k : Fin N, if k ≤ n then
        (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) * avgAllocDiff A N μ d k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [show (k.val < n.val + 1) ↔ k ≤ n by rw [Fin.le_def]; omega]
  rw [hsum_eq] at hraw; linarith

private lemma wcdPoint_succ_mul_wcdWeight_succ_of_lt {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hμ : 0 ≤ μ) (hd : 0 ≤ d) {k n : Fin N} (hkn : k < n) :
    wcdPoint m N μ d k.succ * wcdWeight m N n.succ ≤
      μ * (1 - wcdAlpha m N) + (d / (2 * N)) * (m : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sub : (m : ℝ) - 1 ≠ 0 := by linarith
  have hmN : (m : ℝ) ^ N - 1 ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) ^ N := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
    linarith
  have h1α : 1 - wcdAlpha m N ≠ 0 := (one_sub_wcdAlpha_pos hN (by omega)).ne'
  have hid : wcdPoint m N μ d k.succ * wcdWeight m N n.succ =
      μ * wcdWeight m N n.succ +
        (d / (2 * N)) * ((m : ℝ) ^ (N - 1 - n.val) / (m : ℝ) ^ (N - 1 - k.val)) := by
    rw [wcdPoint_succ, wcdWeight_succ]
    have hp1 : (m : ℝ) ^ (N - 1 - n.val) ≠ 0 := pow_ne_zero _ hm_pos.ne'
    have hp2 : (m : ℝ) ^ (N - 1 - k.val) ≠ 0 := pow_ne_zero _ hm_pos.ne'
    field_simp [hN_pos.ne', hm_pos.ne', hm_sub, hmN, h1α, hp1, hp2]
  have hpow : (m : ℝ) ^ (N - 1 - n.val) / (m : ℝ) ^ (N - 1 - k.val) ≤ (m : ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hm_pos]
    have hexp : N - 1 - n.val + 1 ≤ N - 1 - k.val := by
      have : k.val < n.val := hkn; have : n.val < N := n.isLt; omega
    exact (pow_succ (m : ℝ) (N - 1 - n.val)).symm ▸ pow_le_pow_right₀ hm1 hexp
  rw [hid]
  linarith [mul_le_mul_of_nonneg_left (wcdWeight_succ_le hN hm n) hμ,
    mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ d / (2 * N))]

private lemma sum_ite_le_wcdWeight_succ_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    (k : Fin N) :
    (wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) *
        (∑ n : Fin N, if k ≤ n then wcdWeight m N n.succ else 0) ≤
      d / (2 * N) + ((N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹) := by
  have hμ : 0 < μ := by linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1α : 0 ≤ 1 - wcdAlpha m N := (one_sub_wcdAlpha_pos hN (by omega)).le
  have hsum_w_nn : 0 ≤ ∑ n : Fin N, if k ≤ n then wcdWeight m N n.succ else 0 :=
    Finset.sum_nonneg fun n _ ↦ by split_ifs; exacts [wcdWeight_nonneg hN hm n.succ, le_rfl]
  have hdiff_le := sub_le_self (wcdPoint m N μ d k.succ) (wcdPoint_zero_nonneg hN hm hd hd_lt hα)
  have hsplit : (∑ n : Fin N, if k ≤ n then wcdWeight m N n.succ else 0) =
      wcdWeight m N k.succ + ∑ n : Fin N, if k < n then wcdWeight m N n.succ else 0 := by
    have hite : ∀ n : Fin N, (if k ≤ n then wcdWeight m N n.succ else 0) =
        (if n = k then wcdWeight m N n.succ else 0) +
          (if k < n then wcdWeight m N n.succ else 0) := fun n ↦ by
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · simp [hlt, hlt.le, hlt.ne']
      · simp
      · simp [hgt.not_ge, hgt.not_gt, hgt.ne]
    rw [Finset.sum_congr rfl fun n _ ↦ hite n, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ k)]
  have hdiag : wcdPoint m N μ d k.succ * wcdWeight m N k.succ ≤
      d / (2 * N) + μ * (1 - wcdAlpha m N) := by
    rw [wcdPoint_mul_wcdWeight_succ hN hm μ d k]
    linarith [mul_le_mul_of_nonneg_left (wcdWeight_succ_le hN hm k) hμ.le]
  have hoff : (∑ n : Fin N, if k < n then
      wcdPoint m N μ d k.succ * wcdWeight m N n.succ else 0) ≤
      (N : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _n : Fin N, (μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹ / N) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            split_ifs with hkn
            · exact (wcdPoint_succ_mul_wcdWeight_succ_of_lt hN hm hμ.le hd hkn).trans_eq
                (by field_simp [hN0])
            · positivity
      _ = (N : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN0]
  calc
    _ ≤ wcdPoint m N μ d k.succ *
          (∑ n : Fin N, if k ≤ n then wcdWeight m N n.succ else 0) :=
          mul_le_mul_of_nonneg_right hdiff_le hsum_w_nn
    _ = wcdPoint m N μ d k.succ * wcdWeight m N k.succ +
          ∑ n : Fin N, (if k < n then wcdPoint m N μ d k.succ * wcdWeight m N n.succ else 0) := by
          rw [hsplit, mul_add, Finset.mul_sum]
          exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring)
    _ ≤ _ := by linarith

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) :
    (∑ k : Fin N, (f k.succ - f k.castSucc)) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hcast : (∑ i : Fin N, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        f (Fin.last N).castSucc - f (0 : Fin (N + 2)) :=
      ih (fun i : Fin (N + 1) ↦ f i.castSucc)
    rw [Fin.sum_univ_castSucc, hcast,
      show (Fin.last N).succ = Fin.last (N + 1) from Fin.ext rfl]
    ring

private lemma expectedRevenue_wcdProdMeasure_div_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    {A : DirectMechanism m} (hA : A ∈ truthfulSet m) :
    expectedRevenue A (wcdProdMeasure m N μ d) / m ≤
      max (μ - d / 2) (d / (2 * N)) +
        ((N + 1 : ℝ) * m * (μ - d / 2) * (1 - wcdAlpha m N) +
          (N + 1 : ℝ) * μ * (1 - wcdAlpha m N) +
          (d / 2) * (m : ℝ)⁻¹ + 2 * μ * Real.exp (-m)) := by
  have hμ : 0 < μ := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hα_nn : 0 ≤ wcdAlpha m N := wcdAlpha_nonneg hN hm
  have hα_le : wcdAlpha m N ≤ 1 := (wcdAlpha_lt_one hN (by omega)).le
  have h1α : 0 ≤ 1 - wcdAlpha m N := (one_sub_wcdAlpha_pos hN (by omega)).le
  rw [expectedRevenue_wcdProdMeasure_eq_sum hN hm μ d A, sum_univ_eq_zero_add_one_add_ge_two,
    add_div, add_div, sum_wcdCount_eq_one μ d A]
  have h0_le : ((∏ i : Fin m, wcdWeight m N ((fun _ : Fin m ↦ (0 : Fin (N + 1))) i)) *
      A.pay (ptWcd m N μ d (fun _ ↦ 0))) / m ≤ (μ - d / 2) * avgAlloc A N μ d 0 := by
    have h0_eq : ((∏ i : Fin m, wcdWeight m N ((fun _ : Fin m ↦ (0 : Fin (N + 1))) i)) *
        A.pay (ptWcd m N μ d (fun _ ↦ 0))) / m =
        (wcdAlpha m N) ^ m * (avgPay A N μ d 0 / m) := by
      have hpt0 : ptWcd m N μ d (fun _ : Fin m ↦ (0 : Fin (N + 1))) = wcdValuation0 m N μ d := rfl
      rw [hpt0, avgPay_zero_eq (by omega) μ d A]
      simp only [wcdWeight_zero, Finset.prod_const, Finset.card_fin]; ring
    have hp0_nn : 0 ≤ avgPay A N μ d 0 / m :=
      div_nonneg (avgPay_nonneg hN hm hd hd_lt hα A 0) hm_pos.le
    have hpay0_le : avgPay A N μ d 0 / m ≤ wcdPoint m N μ d 0 * avgAlloc A N μ d 0 :=
      (div_le_iff₀ hm_pos).mpr ((avgPay_zero_le hN hm hd hd_lt hα hA).trans_eq (by ring))
    exact ((h0_eq ▸ mul_le_mul_of_nonneg_right (pow_le_one₀ hα_nn hα_le) hp0_nn).trans_eq
      (one_mul _)).trans (hpay0_le.trans (mul_le_mul_of_nonneg_right
        (wcdPoint_zero_le hN hm hd) (avgAlloc_nonneg hN hm hd hd_lt hα A 0)))
  have hsum_Δ : (∑ k : Fin N, avgAllocDiff A N μ d k) ≤ 1 - avgAlloc A N μ d 0 := by
    rw [show (∑ k : Fin N, avgAllocDiff A N μ d k) =
        avgAlloc A N μ d (Fin.last N) - avgAlloc A N μ d 0 from
      sum_fin_succ_sub_castSucc (avgAlloc A N μ d)]
    linarith [avgAlloc_le_one hN hm hd hd_lt hα A (Fin.last N)]
  have h1_le_main : (∑ n : Fin N, ∑ j : Fin m,
      (wcdAlpha m N) ^ (m - 1) * wcdWeight m N n.succ *
        A.pay (wcdValuation1 m N μ d n.succ j)) / m ≤
      (N + 1 : ℝ) * m * (μ - d / 2) * (1 - wcdAlpha m N) +
        (1 - avgAlloc A N μ d 0) *
          (d / (2 * N) + ((N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹)) := by
    have h1_eq : (∑ n : Fin N, ∑ j : Fin m,
        (wcdAlpha m N) ^ (m - 1) * wcdWeight m N n.succ *
          A.pay (wcdValuation1 m N μ d n.succ j)) / m =
        ∑ n : Fin N, (wcdAlpha m N) ^ (m - 1) * wcdWeight m N n.succ * avgPay A N μ d n.succ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [avgPay_def, ← Finset.mul_sum, mul_div_assoc]
    have h1_w : (∑ n : Fin N, (wcdAlpha m N) ^ (m - 1) * wcdWeight m N n.succ *
        avgPay A N μ d n.succ) ≤
        ∑ n : Fin N, wcdWeight m N n.succ * avgPay A N μ d n.succ := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_one₀ hα_nn hα_le)
        (wcdWeight_nonneg hN hm n.succ)) (avgPay_nonneg hN hm hd hd_lt hα A n.succ)).trans_eq
        (by rw [one_mul])
    have hcomm :
        (∑ n : Fin N, ∑ k : Fin N, if k ≤ n then
          wcdWeight m N n.succ * ((wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) *
            avgAllocDiff A N μ d k)
        else 0) =
        ∑ k : Fin N, avgAllocDiff A N μ d k * ((wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) *
          ∑ n : Fin N, if k ≤ n then wcdWeight m N n.succ else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    have hconst_sum :
        (∑ n : Fin N, wcdWeight m N n.succ * ((N + 1 : ℝ) * m * (μ - d / 2))) =
          (N + 1 : ℝ) * m * (μ - d / 2) * (1 - wcdAlpha m N) := by
      rw [← Finset.sum_mul, sum_wcdWeight_succ hN hm]; ring
    have hΔ_sum_le :
        (∑ k : Fin N, avgAllocDiff A N μ d k * ((wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) *
          ∑ n : Fin N, if k ≤ n then wcdWeight m N n.succ else 0)) ≤
        (1 - avgAlloc A N μ d 0) *
          (d / (2 * N) + ((N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹)) := by
      calc
        _ ≤ ∑ k : Fin N, avgAllocDiff A N μ d k *
              (d / (2 * N) + ((N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (sum_ite_le_wcdWeight_succ_le hN hm hd hd_lt hα k)
              (avgAlloc_succ_sub_castSucc_nonneg hN hm hd hd_lt hα hA k)
        _ = (∑ k : Fin N, avgAllocDiff A N μ d k) *
              (d / (2 * N) + ((N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum_Δ (by positivity)
    rw [h1_eq]; refine h1_w.trans ?_
    calc
      _ ≤ ∑ n : Fin N, (wcdWeight m N n.succ * ((N + 1 : ℝ) * m * (μ - d / 2)) +
            ∑ k : Fin N, if k ≤ n then
              wcdWeight m N n.succ * ((wcdPoint m N μ d k.succ - wcdPoint m N μ d 0) *
                avgAllocDiff A N μ d k)
            else 0) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine (mul_le_mul_of_nonneg_left (avgPay_succ_le hN hm hd hd_lt hα hA n)
            (wcdWeight_nonneg hN hm n.succ)).trans_eq ?_
          rw [mul_add, Finset.mul_sum]
          exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring)
      _ = _ := by rw [Finset.sum_add_distrib, hcomm, hconst_sum]
      _ ≤ _ := add_le_add_right hΔ_sum_le _
  have hs0_nn := avgAlloc_nonneg hN hm hd hd_lt hα A 0
  have hs0_le := avgAlloc_le_one hN hm hd hd_lt hα A 0
  have hrem_le :
      (1 - avgAlloc A N μ d 0) * ((N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹) ≤
        (N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (one_mul _)
  have hconv : (μ - d / 2) * avgAlloc A N μ d 0 + (d / (2 * N)) * (1 - avgAlloc A N μ d 0) ≤
      max (μ - d / 2) (d / (2 * N)) := by
    have ha := mul_le_mul_of_nonneg_right (le_max_left (μ - d / 2) (d / (2 * N))) hs0_nn
    have hb := mul_le_mul_of_nonneg_right (le_max_right (μ - d / 2) (d / (2 * N)))
      (sub_nonneg.mpr hs0_le)
    linarith
  have htail := tail_sum_div_le hN hm hd hd_lt hα hA
  linarith

private lemma tendsto_mul_one_sub_wcdAlpha (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 - wcdAlpha m N)) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_
    ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).comp
      tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact mul_nonneg (Nat.cast_nonneg m) (one_sub_wcdAlpha_pos hN hm).le
  · filter_upwards [eventually_ge_atTop 2] with m hm
    rw [one_sub_wcdAlpha_eq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hden : (m : ℝ) ^ 3 ≤ (N * m : ℝ) ^ (m + 1) * Real.exp m := by
      calc
        (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (m + 1) := pow_le_pow_right₀ hm1 (by omega)
        _ ≤ (N * m : ℝ) ^ (m + 1) := pow_le_pow_left₀ hm_pos.le (by nlinarith) (m + 1)
        _ = (N * m : ℝ) ^ (m + 1) * 1 := (mul_one _).symm
        _ ≤ (N * m : ℝ) ^ (m + 1) * Real.exp m :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (Nat.cast_nonneg m)) (by positivity)
    change (m : ℝ) * ((N * m : ℝ) ^ (m + 1) * Real.exp m)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) hm_pos.le).trans_eq
      (by field_simp [hm_pos.ne'])

private lemma tendsto_exp_neg_nat :
    Tendsto (fun m : ℕ ↦ Real.exp (-m)) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun m ↦ (Real.exp_pos (-m)).le) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.exp_neg]
  exact inv_anti₀ (Nat.cast_pos.mpr hm) (by linarith [Real.add_one_le_exp (m : ℝ)])

/-- Minimax Revenue Theorem (, `\eqref{eq:bound}`): for `0 ≤ d < 2 * μ`,
the asymptotic upper limit of normalized minimax expected revenue satisfies
`Filter.limsup (fun m : ℕ ↦ minimaxRevenue m μ d) atTop ≤ μ - d / 2`. -/
theorem minimaxRevenue_limsup_le {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Filter.limsup (fun m : ℕ ↦ minimaxRevenue m μ d) atTop ≤ μ - d / 2 := by
  have hμ : 0 < μ := by linarith
  set L : ℝ := μ - d / 2
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let N : ℕ := Nat.ceil (d / (2 * L)) + 1
  have hN : 1 ≤ N := by omega
  have hd_N : d / (2 * (N : ℝ)) ≤ L := by
    have hleN : d / (2 * L) ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (d / (2 * L)) ≤ N))
    have h1 := (div_le_iff₀ (by positivity)).mp hleN
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let err : ℕ → ℝ := fun m ↦ (N + 1 : ℝ) * L * ((m : ℝ) * (1 - wcdAlpha m N)) +
    (N + 1 : ℝ) * μ * (1 - wcdAlpha m N) + (d / 2) * (m : ℝ)⁻¹ + 2 * μ * Real.exp (-m)
  have hsub_alpha : Tendsto (fun m : ℕ ↦ 1 - wcdAlpha m N) atTop (nhds 0) :=
    (tendsto_const_nhds.sub (tendsto_wcdAlpha N hN)).trans_eq (by norm_num)
  have herr : Tendsto err atTop (nhds 0) := by
    simpa [err] using ((((tendsto_mul_one_sub_wcdAlpha N hN).const_mul ((N + 1 : ℝ) * L)).add
      (hsub_alpha.const_mul ((N + 1 : ℝ) * μ))).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (d / 2))).add
      (tendsto_exp_neg_nat.const_mul (2 * μ))
  have hbound : Tendsto (fun m : ℕ ↦ L + err m) atTop (nhds L) := by
    simpa using tendsto_const_nhds.add herr
  have hev_le : ∀ᶠ m : ℕ in atTop, minimaxRevenue m μ d ≤ L + err m := by
    filter_upwards [eventually_ge_atTop 2, eventually_div_le_wcdAlpha N hN hμ hd_lt] with m hm hα
    have hP := wcdProdMeasure_mem_meanMadProdSet hN hm hd hd_lt hα
    refine (minimaxRevenue_le_of_mem_meanMadProd hP).trans (ciSup_le fun A ↦ ?_)
    have hA_le := expectedRevenue_wcdProdMeasure_div_le hN hm hd hd_lt hα A.2
    rw [max_eq_left hd_N] at hA_le
    exact hA_le.trans_eq (by dsimp [err, L]; ring)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ minimaxRevenue m μ d) :=
    (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun m ↦ minimaxRevenue_nonneg m μ d)).isCoboundedUnder_le
  exact (limsup_le_limsup hev_le hcobdd hbound.isBoundedUnder_le).trans_eq hbound.limsup_eq

end MinimaxRevenueTheorem

/-! ### Asymptotic Convergence of Maximin and Minimax Revenue Objectives -/

section Convergence

private lemma tendsto_of_sandwiched_between_bundling_and_minimax {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) (g : ℕ → ℝ)
    (hlow : ∀ m : ℕ, maximinBundlingRevenue m μ d ≤ g m)
    (hhigh : ∀ m : ℕ, g m ≤ minimaxRevenue m μ d) :
    Tendsto g atTop (nhds (μ - d / 2)) := by
  have hμ : 0 < μ := by linarith
  have hbund := tendsto_maximinBundlingRevenue hd hd_lt
  have hg_mem : ∀ᶠ m : ℕ in atTop, g m ∈ Set.Icc (0 : ℝ) μ := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : Nonempty (meanMadProdSet m μ d) :=
      ((nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩).to_subtype
    have hbund_nn : 0 ≤ maximinBundlingRevenue m μ d := by
      rw [maximinBundlingRevenue_def]
      have hBdd : BddAbove (Set.range fun p : {p : ℝ // 0 ≤ p} ↦
          ⨅ P : meanMadProdSet m μ d, bundlingRevenue m p.1 P.1 / m) :=
        ⟨μ - d / 2, Set.forall_mem_range.mpr (inf_bundlingRevenue_div_le hm hd hd_lt)⟩
      have h0 : (⨅ P : meanMadProdSet m μ d, bundlingRevenue m 0 P.1 / m) = 0 := by
        simp [bundlingRevenue_def]
      exact h0.symm.le.trans (le_ciSup hBdd ⟨0, le_rfl⟩)
    exact ⟨hbund_nn.trans (hlow m), (hhigh m).trans (minimaxRevenue_le_mean hm hd hd_lt)⟩
  have hg_le : IsBoundedUnder (· ≤ ·) atTop g :=
    isBoundedUnder_of_eventually_le (hg_mem.mono fun _ hx ↦ hx.2)
  have hg_ge : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of_eventually_ge (hg_mem.mono fun _ hx ↦ hx.1)
  have hminimax_le : IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ minimaxRevenue m μ d) :=
    isBoundedUnder_of_eventually_le (by
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact minimaxRevenue_le_mean hm hd hd_lt)
  have hliminf : μ - d / 2 ≤ Filter.liminf g atTop :=
    hbund.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall hlow)
      hbund.isBoundedUnder_ge hg_le.isCoboundedUnder_ge)
  have hlimsup : Filter.limsup g atTop ≤ μ - d / 2 :=
    (limsup_le_limsup (Eventually.of_forall hhigh) hg_ge.isCoboundedUnder_le
      hminimax_le).trans (minimaxRevenue_limsup_le hd hd_lt)
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hg_le hg_ge

/-- As `m → ∞` with `0 ≤ d < 2 * μ`, the normalized general minimax truthful revenue
`minimaxRevenue m μ d` converges to `μ - d / 2` (, Section 3.1). -/
theorem tendsto_minimaxRevenue {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ minimaxRevenue m μ d) atTop (nhds (μ - d / 2)) :=
  tendsto_of_sandwiched_between_bundling_and_minimax hd hd_lt (fun m ↦ minimaxRevenue m μ d)
    (fun m ↦ (maximinBundlingRevenue_le_maximinRevenue m μ d).trans
      (maximinRevenue_le_minimaxRevenue m μ d))
    (fun _ ↦ le_rfl)

/-- As `m → ∞` with `0 ≤ d < 2 * μ`, the normalized general maximin truthful revenue
`maximinRevenue m μ d` converges to `μ - d / 2` (Section 3.1). -/
theorem tendsto_maximinRevenue {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ maximinRevenue m μ d) atTop (nhds (μ - d / 2)) :=
  tendsto_of_sandwiched_between_bundling_and_minimax hd hd_lt (fun m ↦ maximinRevenue m μ d)
    (fun m ↦ maximinBundlingRevenue_le_maximinRevenue m μ d)
    (fun m ↦ maximinRevenue_le_minimaxRevenue m μ d)

/-- As `m → ∞` with `0 ≤ d < 2 * μ`, the normalized minimax deterministic grand-bundling revenue
`minimaxBundlingRevenue m μ d` converges to `μ - d / 2` (Section 3.1). -/
theorem tendsto_minimaxBundlingRevenue {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ minimaxBundlingRevenue m μ d) atTop (nhds (μ - d / 2)) :=
  tendsto_of_sandwiched_between_bundling_and_minimax hd hd_lt (fun m ↦ minimaxBundlingRevenue m μ d)
    (fun m ↦ maximinBundlingRevenue_le_minimaxBundlingRevenue m μ d)
    (fun m ↦ minimaxBundlingRevenue_le_minimaxRevenue m μ d)

/-- As `m → ∞` with `0 ≤ d < 2 * μ`, the normalized maximin deterministic truthful revenue
`maximinDeterministicRevenue m μ d` converges to `μ - d / 2` (Section 3.1). -/
theorem tendsto_maximinDeterministicRevenue {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) :
    Tendsto (fun m : ℕ ↦ maximinDeterministicRevenue m μ d) atTop (nhds (μ - d / 2)) :=
  tendsto_of_sandwiched_between_bundling_and_minimax hd hd_lt
    (fun m ↦ maximinDeterministicRevenue m μ d)
    (fun m ↦ maximinBundlingRevenue_le_maximinDeterministicRevenue m μ d)
    (fun m ↦ (maximinDeterministicRevenue_le_maximinRevenue m μ d).trans
      (maximinRevenue_le_minimaxRevenue m μ d))

end Convergence

end Papers.arxiv_2510_04343
