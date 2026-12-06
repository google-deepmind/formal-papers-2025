module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Approximate Synchronization
   of Memristive Hopfield Neural Networks", arXiv:2506.23279, https://arxiv.org/abs/2506.23279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_23279.Hebbian

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Counterexamples and Repairs for Section 4 (`arXiv:2506.23279v1`)

This module provides machine-checked counterexamples for two source discrepancies in Section 4
(`Theorem 4.1`, `\label{TMH}`) of Yuncheng You, *Approximate Synchronization of Memristive Hopfield
Neural Networks* (`arXiv:2506.23279v1`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Overestimated rate `\eqref{Rte}`**: on `mhhnnRateNegCounterexampleParams`
   ($m = 2$, $a_i = 13$, $\eta_i = 1/2$, $k = 100$, $\beta = 1/4$, $P = 1 > P^*(1) = 1/2$),
   `\eqref{Ast}` holds and $\xi_{\mathrm{true}}(1) = 5/2 > 0$, yet `\eqref{Rte}` gives
   $\xi_{\mathrm{paper}}(1) = -10 < 0$. On `mhhnnRateCounterexampleParams`
   ($m = 2$, $a_i = 9$, $\eta_i = 4$, $k = 1$, $J = (1, -1)$, $\gamma = (11, -11)$,
   $\beta = 1/1000$, $P = 3 > P^*(1)$), along the steady state `mhhnnRateCounterexampleState`,
   `\eqref{Rte}` yields $\xi_{\mathrm{paper}}(3) = 13$ and violates the squared-gap residual
   inequality `\eqref{Vt}`/`\eqref{Vsp}` since $(2.004/13)^2 < (2/11)^2$.
2. **Literal `\eqref{Ast}` ($\eta_{\min}$ vs. $\eta_{\max}$)**: `LiteralAstMHHNNParams` replaces
   the sharp uniform bound $a_i > \frac{1}{2} k \eta_j^2$ (`MHHNNParams`) by the literal
   `\eqref{Ast}` condition $a_i > \frac{1}{2} k \eta_{\min}^2$. On the non-degenerate heterogeneous
   witness `mhhnnLiteralAstCounterexampleParams` ($m = 2$, $a_i = 1$, $\eta = (1, 3999)$,
   $k = 1$, $\gamma = (-1, 1)$, $P > P^*(1)$), `mhhnnLiteralAstCounterexampleState` is a unique
   steady state of `\eqref{Heq}` violating both the literal `\eqref{lsp}` ultimate bound
   ($\sum u_i^2 + \rho^2 > G$) and `\eqref{asd}` for $\varepsilon = 1$ ($|u_0 - u_1| = 2000$).

## Main declarations

- `Papers.«arxiv-2506.23279».mhhnnRateNegCounterexampleParams`,
  `Papers.«arxiv-2506.23279».exists_mhhnn_rate_nonpos_counterexample`: `MHHNNParams 2` witness
  ($0 < \eta < 1$) satisfying `\eqref{Ast}` and $P > P^*(1)$ where `\eqref{Rte}` is strictly
  negative ($\xi_{\mathrm{paper}}(P) = -10 < 0$).
- `Papers.«arxiv-2506.23279».mhhnnRateCounterexampleParams`,
  `Papers.«arxiv-2506.23279».mhhnnRateCounterexampleState`,
  `Papers.«arxiv-2506.23279».exists_mhhnn_rate_counterexample`: `MHHNNParams 2` witness
  ($\eta_{\max} > 1$) with equilibrium `mhhnnRateCounterexampleState` refuting the squared-gap
  bound `\eqref{Vt}` and asymptotic residual `\eqref{Vsp}` when using `\eqref{Rte}`.
- `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams`,
  `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams.field`,
  `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams.literalC3`,
  `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams.literalC4`,
  `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams.literalSigma`,
  `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams.literalG`,
  `Papers.«arxiv-2506.23279».LiteralAstMHHNNParams.literalThreshold`: literal `\eqref{Ast}`,
  `\eqref{C3}`, `\eqref{C4}`, `\eqref{dr}`, `\eqref{lsp}`, and `\eqref{Ph}` model.
- `Papers.«arxiv-2506.23279».mhhnnLiteralAstCounterexampleParams`,
  `Papers.«arxiv-2506.23279».mhhnnLiteralAstCounterexampleState`,
  `Papers.«arxiv-2506.23279».mhhnnLiteralAstCounterexample_nonvacuous`,
  `Papers.«arxiv-2506.23279».mhhnnLiteralAstCounterexample_unique_sol`,
  `Papers.«arxiv-2506.23279».exists_mhhnn_literalAst_counterexample`: non-vacuity witness and
  counterexample to literal `\eqref{Ast}`/`\eqref{lsp}`/`\eqref{Ph}`/`\eqref{asd}`.
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

private lemma fin2_inf'_min (f : Fin 2 → ℝ) :
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma fin2_sup'_max (f : Fin 2 → ℝ) :
    Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma fin2_prod_sup' (f : Fin 2 × Fin 2 → ℝ) (v : ℝ)
    (hmem : f (0, 0) = v ∨ f (0, 1) = v) (hle : ∀ i j : Fin 2, f (i, j) ≤ v) :
    Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ f = v := by
  refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ hle i j) ?_
  rcases hmem with h | h
  · exact h ▸ Finset.le_sup' f (Finset.mem_univ ((0 : Fin 2), 0))
  · exact h ▸ Finset.le_sup' f (Finset.mem_univ ((0 : Fin 2), 1))

private lemma fin2_prod_inf' (f : Fin 2 × Fin 2 → ℝ) (v : ℝ)
    (hmem : f (0, 0) = v ∨ f (0, 1) = v) (hle : ∀ i j : Fin 2, v ≤ f (i, j)) :
    Finset.univ.inf' ⟨(0, 0), Finset.mem_univ _⟩ f = v := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun ⟨i, j⟩ _ ↦ hle i j)
  rcases hmem with h | h
  · exact h ▸ Finset.inf'_le f (Finset.mem_univ ((0 : Fin 2), 0))
  · exact h ▸ Finset.inf'_le f (Finset.mem_univ ((0 : Fin 2), 1))

/-! ### 1. Counterexamples to the Exponential Rate Formula `\eqref{Rte}` -/

/-- Concrete `MHHNNParams 2` witness with $0 < \eta < 1$: $m = 2$, $a_0 = a_1 = 13$,
$c_{ij} = 1$, $\lambda_{ij} = 0$, $b = 1$, $\beta = 1/4$, $\eta_0 = \eta_1 = 1/2$, $k = 100$,
$J_0 = J_1 = 0$, $\gamma_0 = \gamma_1 = 0$, $f_i \equiv 0$, and $P = 1$. Both
$a > \frac{1}{2} k \eta_{\max}^2 = \frac{25}{2}$ (`\eqref{Ast}`) and $P = 1 > P^*(1) = 1/2$
(`\eqref{Ph}`) hold, yet `\eqref{Rte}` yields $\xi_{\mathrm{paper}}(1) = -10 < 0$. -/
@[expose] noncomputable def mhhnnRateNegCounterexampleParams : MHHNNParams 2 where
  two_le_m := le_rfl
  a := fun _ ↦ 13
  c := fun _ _ ↦ 1
  lam := fun _ _ ↦ 0
  b := 1
  beta := 1 / 4
  eta := fun _ ↦ 1 / 2
  k := 100
  J := fun _ ↦ 0
  gamma := fun _ ↦ 0
  P := 1
  f := fun _ _ ↦ 0
  c_pos _ _ := zero_lt_one
  b_pos := zero_lt_one
  beta_pos := by norm_num
  eta_pos _ := by norm_num
  k_pos := by norm_num
  P_pos := zero_lt_one
  half_k_eta_sq_lt_a _ _ := by norm_num
  abs_f_le _ _ := by norm_num
  locallyLipschitz_f _ := LipschitzWith.locallyLipschitz (K := 0) (LipschitzWith.const' (0 : ℝ))

/-- When $0 < \eta < 1$, `\eqref{Rte}` (`mhhnnPaperStatedRate`) can be strictly negative even
though Assumption `\eqref{Ast}` and $P > P^*(1)$ (`\eqref{Ph}`) hold and the sharp rate
`\mathrm{mhhnnTrueSyncRate}` is strictly positive. -/
theorem exists_mhhnn_rate_nonpos_counterexample :
    ∃ p : MHHNNParams 2,
      p.mhhnnThreshold 1 < p.P ∧
      p.mhhnnPaperStatedRate p.P = -10 ∧
      p.mhhnnPaperStatedRate p.P < 0 ∧
      0 < p.mhhnnTrueSyncRate p.P := by
  let p := mhhnnRateNegCounterexampleParams
  have haMin : p.aMin = 13 := by
    rw [MHHNNParams.aMin_def, fin2_inf'_min]; norm_num [p, mhhnnRateNegCounterexampleParams]
  have hetaMin : p.etaMin = 1 / 2 := by
    rw [MHHNNParams.etaMin_def, fin2_inf'_min]; norm_num [p, mhhnnRateNegCounterexampleParams]
  have hetaMax : p.etaMax = 1 / 2 := by
    rw [MHHNNParams.etaMax_def, fin2_sup'_max]; norm_num [p, mhhnnRateNegCounterexampleParams]
  have hcMin : p.cMin = 1 := by
    rw [MHHNNParams.cMin_def]
    exact fin2_prod_inf' _ 1 (Or.inl rfl) fun _ _ ↦ le_rfl
  have hlam : p.lamMax = 0 := by
    rw [MHHNNParams.lamMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateNegCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateNegCounterexampleParams]
  have haDiff : p.aDiffMax = 0 := by
    rw [MHHNNParams.aDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateNegCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateNegCounterexampleParams]
  have hetaDiff : p.etaDiffMax = 0 := by
    rw [MHHNNParams.etaDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateNegCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateNegCounterexampleParams]
  have hjDiff : p.jDiffMax = 0 := by
    rw [MHHNNParams.jDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateNegCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateNegCounterexampleParams]
  have hwSq : p.mhhnnWeightBoundSq = 1 := by
    rw [MHHNNParams.mhhnnWeightBoundSq_def, hlam]; norm_num
  have hnum : p.mhhnnGapNumerator = 1 := by
    rw [MHHNNParams.mhhnnGapNumerator_def, haDiff, hetaDiff, hjDiff, hwSq]
    norm_num [p, mhhnnRateNegCounterexampleParams]
  have hthresh : p.mhhnnThreshold 1 < p.P := by
    rw [MHHNNParams.mhhnnThreshold_def, hnum]
    norm_num [p, mhhnnRateNegCounterexampleParams]
  have hpaper : p.mhhnnPaperStatedRate p.P = -10 := by
    rw [MHHNNParams.mhhnnPaperStatedRate_def, haMin, hetaMin]
    norm_num [p, mhhnnRateNegCounterexampleParams]
  have htrue : 0 < p.mhhnnTrueSyncRate p.P := by
    rw [MHHNNParams.mhhnnTrueSyncRate_def, haMin, hetaMax]
    norm_num [p, mhhnnRateNegCounterexampleParams]
  exact ⟨p, hthresh, hpaper, by linarith, htrue⟩

/-- Concrete `MHHNNParams 2` witness with $\eta_{\max} > 1$: $m = 2$, $a_0 = a_1 = 9$,
$c_{ij} = 1$, $\lambda_{ij} = 0$, $b = 1$, $\beta = 1/1000$, $\eta_0 = \eta_1 = 4$, $k = 1$,
$J = (1, -1)$, $\gamma = (11, -11)$, $f_i \equiv 0$, and $P = 3$. Both
$a > \frac{1}{2} k \eta^2 = 8$ (`\eqref{Ast}`) and $P = 3 > P^*(1)$ (`\eqref{Ph}`) hold. -/
@[expose] noncomputable def mhhnnRateCounterexampleParams : MHHNNParams 2 where
  two_le_m := le_rfl
  a := fun _ ↦ 9
  c := fun _ _ ↦ 1
  lam := fun _ _ ↦ 0
  b := 1
  beta := 1 / 1000
  eta := fun _ ↦ 4
  k := 1
  J := ![1, -1]
  gamma := ![11, -11]
  P := 3
  f := fun _ _ ↦ 0
  c_pos _ _ := zero_lt_one
  b_pos := zero_lt_one
  beta_pos := by norm_num
  eta_pos _ := by norm_num
  k_pos := zero_lt_one
  P_pos := by norm_num
  half_k_eta_sq_lt_a _ _ := by norm_num
  abs_f_le _ _ := by norm_num
  locallyLipschitz_f _ := LipschitzWith.locallyLipschitz (K := 0) (LipschitzWith.const' (0 : ℝ))

/-- Exact equilibrium state $g^0 = ((1/11, -1/11), 0, 2)$ of `\eqref{Heq}` for
`mhhnnRateCounterexampleParams`. -/
@[expose] noncomputable def mhhnnRateCounterexampleState : MHHNNState 2 :=
  mkMHHNNState ![1 / 11, -1 / 11] (fun _ _ ↦ 0) 2

lemma mhhnnRateCounterexample_field_eq_zero :
    mhhnnRateCounterexampleParams.field mhhnnRateCounterexampleState = 0 := by
  ext idx
  rcases idx with i | ⟨i, j⟩ | ⟨⟩
  · fin_cases i
    · change hebbianPotential
          (mhhnnRateCounterexampleParams.field mhhnnRateCounterexampleState) 0 = 0
      rw [MHHNNParams.hebbianPotential_field]
      simp only [mhhnnRateCounterexampleParams, mhhnnRateCounterexampleState,
        hebbianPotential_mkMHHNNState, hebbianWeight_mkMHHNNState,
        hebbianMemductance_mkMHHNNState, hebbianWindow_apply, Fin.sum_univ_two]
      norm_num
    · change hebbianPotential
          (mhhnnRateCounterexampleParams.field mhhnnRateCounterexampleState) 1 = 0
      rw [MHHNNParams.hebbianPotential_field]
      simp only [mhhnnRateCounterexampleParams, mhhnnRateCounterexampleState,
        hebbianPotential_mkMHHNNState, hebbianWeight_mkMHHNNState,
        hebbianMemductance_mkMHHNNState, hebbianWindow_apply, Fin.sum_univ_two]
      norm_num
  · change hebbianWeight
        (mhhnnRateCounterexampleParams.field mhhnnRateCounterexampleState) i j = 0
    rw [MHHNNParams.hebbianWeight_field]
    simp [mhhnnRateCounterexampleParams, mhhnnRateCounterexampleState]
  · change hebbianMemductance
        (mhhnnRateCounterexampleParams.field mhhnnRateCounterexampleState) = 0
    rw [MHHNNParams.hebbianMemductance_field]
    simp only [mhhnnRateCounterexampleParams, mhhnnRateCounterexampleState,
      hebbianPotential_mkMHHNNState, hebbianMemductance_mkMHHNNState, Fin.sum_univ_two]
    norm_num

lemma mhhnnSemiflow_rateCounterexample_eq {t : ℝ} (ht : 0 ≤ t) :
    mhhnnRateCounterexampleParams.mhhnnSemiflow t mhhnnRateCounterexampleState =
      mhhnnRateCounterexampleState := by
  have hd : ∀ s : ℝ, HasDerivWithinAt (fun _ : ℝ ↦ mhhnnRateCounterexampleState)
      (mhhnnRateCounterexampleParams.field mhhnnRateCounterexampleState) (Set.Ici s) s := by
    intro s
    rw [mhhnnRateCounterexample_field_eq_zero]
    exact hasDerivWithinAt_const s (Set.Ici s) mhhnnRateCounterexampleState
  have huniq := (mhhnnRateCounterexampleParams.existsUnique_globalForward_mhhnn
    mhhnnRateCounterexampleState).2 (fun _ ↦ mhhnnRateCounterexampleState) t ht rfl
    continuousOn_const (fun s _ ↦ hd s)
  exact (huniq ⟨ht, le_rfl⟩).symm

lemma mhhnnRateCounterexample_threshold_lt_P :
    mhhnnRateCounterexampleParams.mhhnnThreshold 1 < mhhnnRateCounterexampleParams.P := by
  let p := mhhnnRateCounterexampleParams
  have haDiff : p.aDiffMax = 0 := by
    rw [MHHNNParams.aDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateCounterexampleParams]
  have hetaDiff : p.etaDiffMax = 0 := by
    rw [MHHNNParams.etaDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateCounterexampleParams]
  have hjDiff : p.jDiffMax = 2 := by
    rw [MHHNNParams.jDiffMax_def]
    exact fin2_prod_sup' _ 2 (Or.inr (by norm_num [p, mhhnnRateCounterexampleParams]))
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, mhhnnRateCounterexampleParams]
  have hlam : p.lamMax = 0 := by
    rw [MHHNNParams.lamMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateCounterexampleParams]
  have hwSq : p.mhhnnWeightBoundSq = 1 := by
    rw [MHHNNParams.mhhnnWeightBoundSq_def, hlam]; norm_num
  have hnum : p.mhhnnGapNumerator = 2 + 1 / 250 := by
    rw [MHHNNParams.mhhnnGapNumerator_def, haDiff, hetaDiff, hjDiff, hwSq]
    norm_num [p, mhhnnRateCounterexampleParams]
  rw [MHHNNParams.mhhnnThreshold_def, hnum]
  norm_num [p, mhhnnRateCounterexampleParams]

lemma mhhnnRateCounterexample_paperStatedRate :
    mhhnnRateCounterexampleParams.mhhnnPaperStatedRate mhhnnRateCounterexampleParams.P = 13 := by
  have haMin : mhhnnRateCounterexampleParams.aMin = 9 := by
    rw [MHHNNParams.aMin_def, fin2_inf'_min]; norm_num [mhhnnRateCounterexampleParams]
  have hetaMin : mhhnnRateCounterexampleParams.etaMin = 4 := by
    rw [MHHNNParams.etaMin_def, fin2_inf'_min]; norm_num [mhhnnRateCounterexampleParams]
  rw [MHHNNParams.mhhnnPaperStatedRate_def, haMin, hetaMin]
  norm_num [mhhnnRateCounterexampleParams]

lemma mhhnnRateCounterexample_trueSyncRate :
    mhhnnRateCounterexampleParams.mhhnnTrueSyncRate mhhnnRateCounterexampleParams.P = 7 := by
  have haMin : mhhnnRateCounterexampleParams.aMin = 9 := by
    rw [MHHNNParams.aMin_def, fin2_inf'_min]; norm_num [mhhnnRateCounterexampleParams]
  have hetaMax : mhhnnRateCounterexampleParams.etaMax = 4 := by
    rw [MHHNNParams.etaMax_def, fin2_sup'_max]; norm_num [mhhnnRateCounterexampleParams]
  rw [MHHNNParams.mhhnnTrueSyncRate_def, haMin, hetaMax]
  norm_num [mhhnnRateCounterexampleParams]

/-- **Counterexample to `\eqref{Rte}` in `\eqref{Vt}`/`\eqref{Vsp}` (`Theorem 4.1`)**:
On `mhhnnRateCounterexampleParams` (`m = 2`, `aᵢ = 9`, `ηᵢ = 4`, `k = 1`, `P = 3 > P*(1)`),
`\eqref{Rte}` gives `ξ_paper(P) = 13 > ξ_true(P) = 7`, which overestimates the denominator in the
squared-gap asymptotic bound `\eqref{Vt}`/`\eqref{Vsp}` (`C₀_paper = M / 13`): along the
equilibrium trajectory `mhhnnRateCounterexampleState`, for every `T₀ ≥ 0` there exist arbitrarily
large `t ≥ T₀` violating
`|u₀(t) - u₁(t)|^2 ≤ exp (-ξ_paper(P) * (t - T₀)) * |u₀(T₀) - u₁(T₀)|^2 + (M / ξ_paper(P))^2`. -/
theorem exists_mhhnn_rate_counterexample :
    ∃ (p : MHHNNParams 2) (g₀ : MHHNNState 2),
      p.mhhnnThreshold 1 < p.P ∧
      p.mhhnnPaperStatedRate p.P = 13 ∧
      ∀ T₀ : ℝ, 0 ≤ T₀ → ∃ t : ℝ, T₀ ≤ t ∧
        Real.exp (-p.mhhnnPaperStatedRate p.P * (t - T₀)) *
          |hebbianPotential (p.mhhnnSemiflow T₀ g₀) 0 -
            hebbianPotential (p.mhhnnSemiflow T₀ g₀) 1| ^ 2 +
          (p.mhhnnGapNumerator / p.mhhnnPaperStatedRate p.P) ^ 2 <
        |hebbianPotential (p.mhhnnSemiflow t g₀) 0 -
          hebbianPotential (p.mhhnnSemiflow t g₀) 1| ^ 2 := by
  refine ⟨mhhnnRateCounterexampleParams, mhhnnRateCounterexampleState,
    mhhnnRateCounterexample_threshold_lt_P, mhhnnRateCounterexample_paperStatedRate,
      fun T₀ hT₀ ↦ ?_⟩
  let p := mhhnnRateCounterexampleParams
  let g₀ := mhhnnRateCounterexampleState
  have hlam : p.lamMax = 0 := by
    rw [MHHNNParams.lamMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateCounterexampleParams]
  have haDiff : p.aDiffMax = 0 := by
    rw [MHHNNParams.aDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateCounterexampleParams]
  have hetaDiff : p.etaDiffMax = 0 := by
    rw [MHHNNParams.etaDiffMax_def]
    exact fin2_prod_sup' _ 0 (Or.inl (by simp [p, mhhnnRateCounterexampleParams]))
      fun _ _ ↦ by simp [p, mhhnnRateCounterexampleParams]
  have hjDiff : p.jDiffMax = 2 := by
    rw [MHHNNParams.jDiffMax_def]
    exact fin2_prod_sup' _ 2 (Or.inr (by norm_num [p, mhhnnRateCounterexampleParams]))
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, mhhnnRateCounterexampleParams]
  have hwSq : p.mhhnnWeightBoundSq = 1 := by
    rw [MHHNNParams.mhhnnWeightBoundSq_def, hlam]; norm_num
  have hnum : p.mhhnnGapNumerator = 2 + 1 / 250 := by
    rw [MHHNNParams.mhhnnGapNumerator_def, haDiff, hetaDiff, hjDiff, hwSq]
    norm_num [p, mhhnnRateCounterexampleParams]
  have hC₀_sq : (p.mhhnnGapNumerator / p.mhhnnPaperStatedRate p.P) ^ 2 =
      ((2 + 1 / 250 : ℝ) / 13) ^ 2 := by
    rw [hnum, mhhnnRateCounterexample_paperStatedRate]
  have hgap_eq : ∀ {s : ℝ}, 0 ≤ s →
      |hebbianPotential (p.mhhnnSemiflow s g₀) 0 -
        hebbianPotential (p.mhhnnSemiflow s g₀) 1| ^ 2 = (2 / 11 : ℝ) ^ 2 := by
    intro s hs
    rw [mhhnnSemiflow_rateCounterexample_eq hs]
    simp only [mhhnnRateCounterexampleState, hebbianPotential_mkMHHNNState]
    norm_num
  refine ⟨T₀ + 1, by linarith, ?_⟩
  rw [hgap_eq hT₀, hgap_eq (by linarith), hC₀_sq, mhhnnRateCounterexample_paperStatedRate]
  have hexp_le : Real.exp (-13 * (T₀ + 1 - T₀)) ≤ 1 / 2000 := by
    have heq : -13 * (T₀ + 1 - T₀) = -13 := by ring
    rw [heq, Real.exp_neg]
    have hgt : (2000 : ℝ) ≤ Real.exp 13 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      calc (2000 : ℝ) ≤ 2 ^ 13 := by norm_num
        _ ≤ (Real.exp 1) ^ 13 := by gcongr
        _ = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hmul : Real.exp (-13 * (T₀ + 1 - T₀)) * (2 / 11 : ℝ) ^ 2 ≤ (1 / 2000) * (2 / 11) ^ 2 := by
    gcongr
  linarith

/-! ### 2. Counterexample to Literal `\eqref{Ast}` (`\eta_{\min}` vs. `\eta_{\max}`) -/

/-- Parameter structure using the literal `\eqref{Ast}` hypothesis
$a_i > \frac{1}{2} k \eta_{\min}^2$ where $\eta_{\min} = \min_{1 \le j \le m} \eta_j$, in place
of the uniform bound $a_i > \frac{1}{2} k \eta_j^2$ for all $i, j$ enforced by `MHHNNParams`. -/
structure LiteralAstMHHNNParams (m : ℕ) where
  /-- Number of neurons is at least 2. -/
  two_le_m : 2 ≤ m
  /-- Self-decay rates $a_i > 0$. -/
  a : Fin m → ℝ
  /-- Synaptic weight decay rates $c_{ij} > 0$. -/
  c : Fin m → Fin m → ℝ
  /-- Hebbian/anti-Hebbian learning coefficients $\lambda_{ij} \in \mathbb{R}$. -/
  lam : Fin m → Fin m → ℝ
  /-- Memductance decay rate $b > 0$. -/
  b : ℝ
  /-- Activation uniform bound $\beta > 0$. -/
  beta : ℝ
  /-- Memristor window parameters $\eta_i > 0$. -/
  eta : Fin m → ℝ
  /-- Memristive coupling strength $k > 0$. -/
  k : ℝ
  /-- External input potentials $J_i \in \mathbb{R}$. -/
  J : Fin m → ℝ
  /-- Memductance feedback coefficients $\gamma_i \in \mathbb{R}$. -/
  gamma : Fin m → ℝ
  /-- Network interneuron coupling strength $P > 0$. -/
  P : ℝ
  /-- Heterogeneous activation functions $f_i : \mathbb{R} \to \mathbb{R}$. -/
  f : Fin m → ℝ → ℝ
  /-- Positivity of $c_{ij}$. -/
  c_pos : ∀ i j, 0 < c i j
  /-- Positivity of $b$. -/
  b_pos : 0 < b
  /-- Positivity of $\beta$. -/
  beta_pos : 0 < beta
  /-- Positivity of $\eta_i$. -/
  eta_pos : ∀ i, 0 < eta i
  /-- Positivity of $k$. -/
  k_pos : 0 < k
  /-- Positivity of $P$. -/
  P_pos : 0 < P
  /-- Literal `\eqref{Ast}` inequality $a_i > \frac{1}{2} k \eta_{\min}^2$ for all $i$. -/
  half_k_etaMin_sq_lt_a :
    ∀ i, (1 / 2) * k *
      (Finset.univ.inf' ⟨⟨0, by have := two_le_m; omega⟩, Finset.mem_univ _⟩ eta) ^ 2 < a i
  /-- Uniform bound $|f_i(s)| \le \beta$ (`\eqref{Ast}`). -/
  abs_f_le : ∀ i s, |f i s| ≤ beta
  /-- Local Lipschitz continuity of each activation function $f_i$. -/
  locallyLipschitz_f : ∀ i, LocallyLipschitz (f i)

namespace LiteralAstMHHNNParams

variable {m : ℕ} (p : LiteralAstMHHNNParams m)

/-- Vector field of the memristive Hopfield–Hebbian neural network (`\eqref{Heq}`). -/
@[expose] noncomputable def field (g : MHHNNState m) : MHHNNState m :=
  mkMHHNNState
    (fun i ↦
      -p.a i * hebbianPotential g i +
        (∑ j : Fin m, hebbianWeight g i j * p.f j (hebbianPotential g j)) +
        p.k * hebbianWindow (p.eta i) (hebbianMemductance g) * hebbianPotential g i +
        p.J i -
        p.P * (∑ j : Fin m, (hebbianPotential g i - hebbianPotential g j)))
    (fun i j ↦
      -p.c i j * hebbianWeight g i j +
        p.lam i j * p.f i (hebbianPotential g i) * p.f j (hebbianPotential g j))
    ((∑ i : Fin m, p.gamma i * hebbianPotential g i) - p.b * hebbianMemductance g)

/-- Literal `\eqref{C3}` scaling constant
$C_3 = \frac{m \gamma_{\max}^2 / b + \frac{1}{2} b}{a_{\min} - \frac{1}{2} k \eta_{\min}^2}$
using $\eta_{\min} = \min_i \eta_i$. -/
@[expose] noncomputable def literalC3 : ℝ :=
  let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := p.two_le_m; omega⟩, Finset.mem_univ _⟩
  let aMin : ℝ := Finset.univ.inf' hne p.a
  let etaMin : ℝ := Finset.univ.inf' hne p.eta
  let gammaMax : ℝ := Finset.univ.sup' hne fun i : Fin m ↦ |p.gamma i|
  ((m : ℝ) * gammaMax ^ 2 / p.b + (1 / 2) * p.b) /
    (aMin - (1 / 2) * p.k * etaMin ^ 2)

/-- Literal `\eqref{C4}` constant
$C_4 = \left(\frac{m \gamma_{\max}^2}{b} + \frac{b}{2}\right)
\left(J_{\max} + m \beta \sqrt{1 + \frac{\lambda_{\max}^2 \beta^4}{c_{\min}^2}}\right)^2
\left(a_{\min} - \frac{1}{2} k \eta_{\min}^2\right)^{-2}$ using $\eta_{\min} = \min_i \eta_i$. -/
@[expose] noncomputable def literalC4 : ℝ :=
  let i₀ : Fin m := ⟨0, by have := p.two_le_m; omega⟩
  let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
  let aMin : ℝ := Finset.univ.inf' hne p.a
  let etaMin : ℝ := Finset.univ.inf' hne p.eta
  let gammaMax : ℝ := Finset.univ.sup' hne fun i : Fin m ↦ |p.gamma i|
  let jMax : ℝ := Finset.univ.sup' hne fun i : Fin m ↦ |p.J i|
  let cMin : ℝ := Finset.univ.inf' hne2 fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2
  let lamMax : ℝ := Finset.univ.sup' hne2 fun ij : Fin m × Fin m ↦ |p.lam ij.1 ij.2|
  let weightBoundSq : ℝ := 1 + lamMax ^ 2 * p.beta ^ 4 / cMin ^ 2
  ((m : ℝ) * gammaMax ^ 2 / p.b + p.b / 2) *
    (jMax + (m : ℝ) * p.beta * Real.sqrt weightBoundSq) ^ 2 /
    (aMin - (1 / 2) * p.k * etaMin ^ 2) ^ 2

/-- Literal `\eqref{dr}` dissipation exponent $\sigma = b \min\{1 / C_3, 1\}$. -/
@[expose] noncomputable def literalSigma : ℝ :=
  p.b * min (1 / p.literalC3) 1

/-- Literal `\eqref{lsp}` ultimate state bound
$G = 1 + \frac{C_4}{\sigma \min\{C_3, 1\}}$ computed with $\eta_{\min}$. -/
@[expose] noncomputable def literalG : ℝ :=
  1 + p.literalC4 / (p.literalSigma * min p.literalC3 1)

/-- Literal `\eqref{Ph}` coupling threshold $P^*(\varepsilon)$ computed with `p.literalG`. -/
@[expose] noncomputable def literalThreshold (ε : ℝ) : ℝ :=
  let i₀ : Fin m := ⟨0, by have := p.two_le_m; omega⟩
  let hne2 : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
  let aDiffMax : ℝ := Finset.univ.sup' hne2 fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2|
  let etaDiffMax : ℝ := Finset.univ.sup' hne2 fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2|
  let jDiffMax : ℝ := Finset.univ.sup' hne2 fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2|
  let cMin : ℝ := Finset.univ.inf' hne2 fun ij : Fin m × Fin m ↦ p.c ij.1 ij.2
  let lamMax : ℝ := Finset.univ.sup' hne2 fun ij : Fin m × Fin m ↦ |p.lam ij.1 ij.2|
  let weightBoundSq : ℝ := 1 + lamMax ^ 2 * p.beta ^ 4 / cMin ^ 2
  (1 / ((m : ℝ) * ε)) *
    (aDiffMax * Real.sqrt p.literalG +
      p.k * etaDiffMax * (p.literalG * Real.sqrt p.literalG) +
      2 * (m : ℝ) * p.beta * Real.sqrt weightBoundSq + jDiffMax)

end LiteralAstMHHNNParams

/-- Concrete heterogeneous `LiteralAstMHHNNParams 2` witness with $m = 2$, $a = (1, 1)$,
$c_{ij} = 1$, $\lambda_{ij} = 0$, $b = 1$, $\beta = 1$, $\eta = (1, 3999)$, $k = 1$,
$J = (0, 0)$, $\gamma = (-1, 1)$, $P = 3998001 \cdot 3997999 / 2$, and $f_i \equiv 0$. -/
@[expose] noncomputable def mhhnnLiteralAstCounterexampleParams : LiteralAstMHHNNParams 2 where
  two_le_m := le_rfl
  a := ![1, 1]
  c := fun _ _ ↦ 1
  lam := fun _ _ ↦ 0
  b := 1
  beta := 1
  eta := ![1, 3999]
  k := 1
  J := fun _ ↦ 0
  gamma := ![-1, 1]
  P := (3998001 * 3997999 : ℝ) / 2
  f := fun _ _ ↦ 0
  c_pos _ _ := zero_lt_one
  b_pos := zero_lt_one
  beta_pos := zero_lt_one
  eta_pos i := by fin_cases i <;> norm_num
  k_pos := zero_lt_one
  P_pos := by norm_num
  half_k_etaMin_sq_lt_a i := by
    have heta_min :
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (![1, 3999] : Fin 2 → ℝ) ≤ 1 := by
      have h := Finset.inf'_le (![1, 3999] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2))
      simpa using h
    have heta_nonneg :
        0 ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (![1, 3999] : Fin 2 → ℝ) :=
      Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> norm_num
    have hsq :
        (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (![1, 3999] : Fin 2 → ℝ)) ^ 2 ≤ 1 := by
      nlinarith
    fin_cases i <;> simp <;> linarith
  abs_f_le _ _ := by simp
  locallyLipschitz_f _ := LipschitzWith.locallyLipschitz (K := 0) (LipschitzWith.const' (0 : ℝ))

/-- Equilibrium counterexample state $g^0 = ((3997999000, 3998001000), 0, 2000)$ for
`mhhnnLiteralAstCounterexampleParams`. -/
@[expose] noncomputable def mhhnnLiteralAstCounterexampleState : MHHNNState 2 :=
  mkMHHNNState ![3997999000, 3998001000] (fun _ _ ↦ 0) 2000

/-- Standing-hypothesis non-vacuity witness showing `mhhnnLiteralAstCounterexampleParams`
satisfies all literal `\eqref{Ast}` conditions with heterogeneous $\eta$ and $\gamma$. -/
theorem mhhnnLiteralAstCounterexample_nonvacuous :
    let hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    let etaMin : ℝ := Finset.univ.inf' hne mhhnnLiteralAstCounterexampleParams.eta
    let aMin : ℝ := Finset.univ.inf' hne mhhnnLiteralAstCounterexampleParams.a
    etaMin = 1 ∧
    aMin = 1 ∧
    (1 / 2) * mhhnnLiteralAstCounterexampleParams.k * etaMin ^ 2 < aMin ∧
    mhhnnLiteralAstCounterexampleParams.eta 0 ≠ mhhnnLiteralAstCounterexampleParams.eta 1 ∧
    mhhnnLiteralAstCounterexampleParams.gamma 0 ≠ mhhnnLiteralAstCounterexampleParams.gamma 1 ∧
    (∀ i j, 0 < mhhnnLiteralAstCounterexampleParams.c i j) ∧
    0 < mhhnnLiteralAstCounterexampleParams.b ∧
    0 < mhhnnLiteralAstCounterexampleParams.beta ∧
    (∀ i, 0 < mhhnnLiteralAstCounterexampleParams.eta i) ∧
    0 < mhhnnLiteralAstCounterexampleParams.k ∧
    0 < mhhnnLiteralAstCounterexampleParams.P ∧
    (∀ i s, |mhhnnLiteralAstCounterexampleParams.f i s| ≤
      mhhnnLiteralAstCounterexampleParams.beta) := by
  have hetaMin : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
      mhhnnLiteralAstCounterexampleParams.eta = 1 := by
    rw [fin2_inf'_min]; norm_num [mhhnnLiteralAstCounterexampleParams]
  have haMin : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
      mhhnnLiteralAstCounterexampleParams.a = 1 := by
    rw [fin2_inf'_min]; norm_num [mhhnnLiteralAstCounterexampleParams]
  refine ⟨hetaMin, haMin, ?_, ?_, ?_,
    mhhnnLiteralAstCounterexampleParams.c_pos,
    mhhnnLiteralAstCounterexampleParams.b_pos,
    mhhnnLiteralAstCounterexampleParams.beta_pos,
    mhhnnLiteralAstCounterexampleParams.eta_pos,
    mhhnnLiteralAstCounterexampleParams.k_pos,
    mhhnnLiteralAstCounterexampleParams.P_pos,
    mhhnnLiteralAstCounterexampleParams.abs_f_le⟩
  · rw [hetaMin, haMin]; norm_num [mhhnnLiteralAstCounterexampleParams]
  · norm_num [mhhnnLiteralAstCounterexampleParams]
  · norm_num [mhhnnLiteralAstCounterexampleParams]

/-- The state `mhhnnLiteralAstCounterexampleState` is an equilibrium of `\eqref{Heq}` for
`mhhnnLiteralAstCounterexampleParams`. -/
lemma mhhnnLiteralAstCounterexample_field_eq_zero :
    mhhnnLiteralAstCounterexampleParams.field mhhnnLiteralAstCounterexampleState = 0 := by
  ext idx
  rcases idx with i | ⟨i, j⟩ | ⟨⟩
  · fin_cases i <;>
    · change hebbianPotential
          (mhhnnLiteralAstCounterexampleParams.field mhhnnLiteralAstCounterexampleState) _ = 0
      simp only [LiteralAstMHHNNParams.field, mhhnnLiteralAstCounterexampleParams,
        mhhnnLiteralAstCounterexampleState, hebbianPotential_mkMHHNNState,
        hebbianWeight_mkMHHNNState, hebbianMemductance_mkMHHNNState, hebbianWindow_apply,
        Fin.sum_univ_two]
      norm_num
  · change hebbianWeight
        (mhhnnLiteralAstCounterexampleParams.field mhhnnLiteralAstCounterexampleState) i j = 0
    simp [LiteralAstMHHNNParams.field, mhhnnLiteralAstCounterexampleParams,
      mhhnnLiteralAstCounterexampleState]
  · change hebbianMemductance
        (mhhnnLiteralAstCounterexampleParams.field mhhnnLiteralAstCounterexampleState) = 0
    simp only [LiteralAstMHHNNParams.field, mhhnnLiteralAstCounterexampleParams,
      mhhnnLiteralAstCounterexampleState, hebbianPotential_mkMHHNNState,
      hebbianMemductance_mkMHHNNState, Fin.sum_univ_two]
    norm_num

private lemma exists_lipschitzOnWith_literalAst_field :
    ∃ K : ℝ≥0, LipschitzOnWith K mhhnnLiteralAstCounterexampleParams.field
      (Metric.closedBall mhhnnLiteralAstCounterexampleState 1) := by
  let g₀ := mhhnnLiteralAstCounterexampleState
  let p := mhhnnLiteralAstCounterexampleParams
  let u := @hebbianPotential 2
  let w := @hebbianWeight 2
  let r := @hebbianMemductance 2
  let R : ℝ := ‖g₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hmem_norm : ∀ x ∈ Metric.closedBall g₀ 1, ‖x‖ ≤ R := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - g₀) + g₀‖ := by simp
      _ ≤ ‖x - g₀‖ + ‖g₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖g₀‖ := add_le_add hx le_rfl
      _ = R := add_comm 1 ‖g₀‖
  let C₁ : ℝ := 1 + (R * (3999 + R) + (3999 + 2 * R) * R) + 4 * p.P
  have hC₁ : 0 ≤ C₁ := by have := p.P_pos.le; dsimp only [C₁]; positivity
  let K : ℝ≥0 := ⟨2 * C₁ + 7, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hxR := hmem_norm x hx
  have hyR := hmem_norm y hy
  have hu_diff : ∀ i : Fin 2, |u x i - u y i| ≤ ‖x - y‖ :=
    fun i ↦ euclideanSpace_abs_apply_le_norm (x - y) (Sum.inl i)
  have hw_diff : ∀ i j : Fin 2, |w x i j - w y i j| ≤ ‖x - y‖ :=
    fun i j ↦ euclideanSpace_abs_apply_le_norm (x - y) (Sum.inr (Sum.inl (i, j)))
  have hr_diff : |r x - r y| ≤ ‖x - y‖ :=
    euclideanSpace_abs_apply_le_norm (x - y) (Sum.inr (Sum.inr ()))
  have hr_x : |r x| ≤ R := (euclideanSpace_abs_apply_le_norm x (Sum.inr (Sum.inr ()))).trans hxR
  have hr_y : |r y| ≤ R := (euclideanSpace_abs_apply_le_norm y (Sum.inr (Sum.inr ()))).trans hyR
  have hu_y : ∀ i : Fin 2, |u y i| ≤ R :=
    fun i ↦ (euclideanSpace_abs_apply_le_norm y (Sum.inl i)).trans hyR
  have heta : ∀ i : Fin 2, |p.eta i| ≤ 3999 := fun i ↦ by
    fin_cases i <;> norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hfp : ∀ (z : MHHNNState 2) (i : Fin 2),
      u (p.field z) i = -u z i + hebbianWindow (p.eta i) (r z) * u z i -
        p.P * ∑ j : Fin 2, (u z i - u z j) := fun z i ↦ by
    have hai : p.a i = 1 := by fin_cases i <;> rfl
    simp only [LiteralAstMHHNNParams.field, u, r, hebbianPotential_mkMHHNNState, hai]
    have hf0 : ∀ j : Fin 2, p.f j (hebbianPotential z j) = 0 := fun _ ↦ rfl
    have hk1 : p.k = 1 := rfl
    have hJ0 : p.J i = 0 := rfl
    simp only [hf0, mul_zero, Finset.sum_const_zero, add_zero, hk1, one_mul, hJ0]
    ring
  have hpot : ∀ i : Fin 2, |u (p.field x) i - u (p.field y) i| ≤ C₁ * ‖x - y‖ := fun i ↦ by
    have hsplit : u (p.field x) i - u (p.field y) i =
        -(u x i - u y i) + (r x * (p.eta i - r x) * (u x i - u y i) +
          (p.eta i - (r x + r y)) * (r x - r y) * u y i) -
        p.P * ∑ j : Fin 2, ((u x i - u y i) - (u x j - u y j)) := by
      rw [hfp x i, hfp y i]; simp only [hebbianWindow_apply, Fin.sum_univ_two]; ring
    have h1 : |-(u x i - u y i)| ≤ ‖x - y‖ := by rw [abs_neg]; exact hu_diff i
    have hw1 : |r x * (p.eta i - r x) * (u x i - u y i)| ≤ R * (3999 + R) * ‖x - y‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hr_x ((abs_sub _ _).trans (add_le_add (heta i) hr_x))
        (abs_nonneg _) hR) (hu_diff i) (abs_nonneg _) (by positivity)
    have hw2 : |(p.eta i - (r x + r y)) * (r x - r y) * u y i| ≤
        (3999 + 2 * R) * R * ‖x - y‖ := by
      rw [abs_mul, abs_mul]
      have hs : |p.eta i - (r x + r y)| ≤ 3999 + 2 * R := by
        linarith [(abs_sub (p.eta i) (r x + r y)).trans
          (add_le_add (heta i) (abs_add_le (r x) (r y)))]
      calc _ ≤ ((3999 + 2 * R) * ‖x - y‖) * R :=
            mul_le_mul (mul_le_mul hs hr_diff (abs_nonneg _) (by positivity))
              (hu_y i) (abs_nonneg _) (by positivity)
        _ = (3999 + 2 * R) * R * ‖x - y‖ := by ring
    have hcp : |p.P * ∑ j : Fin 2, ((u x i - u y i) - (u x j - u y j))| ≤
        4 * p.P * ‖x - y‖ := by
      rw [abs_mul, abs_of_pos p.P_pos]
      have hs : |∑ j : Fin 2, ((u x i - u y i) - (u x j - u y j))| ≤ 4 * ‖x - y‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin 2, |(u x i - u y i) - (u x j - u y j)|
          _ ≤ ∑ _j : Fin 2, 2 * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
              linarith [abs_sub (u x i - u y i) (u x j - u y j), hu_diff i, hu_diff j]
          _ = 4 * ‖x - y‖ := by simp; ring
      nlinarith [p.P_pos]
    rw [hsplit]
    have ha1 := abs_sub (-(u x i - u y i) + (r x * (p.eta i - r x) * (u x i - u y i) +
      (p.eta i - (r x + r y)) * (r x - r y) * u y i))
      (p.P * ∑ j : Fin 2, ((u x i - u y i) - (u x j - u y j)))
    have ha2 := abs_add_le (-(u x i - u y i)) (r x * (p.eta i - r x) * (u x i - u y i) +
      (p.eta i - (r x + r y)) * (r x - r y) * u y i)
    have ha3 := abs_add_le (r x * (p.eta i - r x) * (u x i - u y i))
      ((p.eta i - (r x + r y)) * (r x - r y) * u y i)
    dsimp only [C₁]; linarith
  have hwt : ∀ i j : Fin 2, |w (p.field x) i j - w (p.field y) i j| ≤ ‖x - y‖ := fun i j ↦ by
    have hs : w (p.field x) i j - w (p.field y) i j = -(w x i j - w y i j) := by
      simp only [LiteralAstMHHNNParams.field, w, hebbianWeight_mkMHHNNState, p,
        mhhnnLiteralAstCounterexampleParams]; ring
    rw [hs, abs_neg]; exact hw_diff i j
  have hmem : |r (p.field x) - r (p.field y)| ≤ 3 * ‖x - y‖ := by
    have hs : r (p.field x) - r (p.field y) =
        (∑ i : Fin 2, p.gamma i * (u x i - u y i)) - (r x - r y) := by
      simp only [LiteralAstMHHNNParams.field, r, u, hebbianMemductance_mkMHHNNState, p,
        mhhnnLiteralAstCounterexampleParams, Fin.sum_univ_two]; ring
    rw [hs]
    have hg : ∀ i : Fin 2, |p.gamma i| = 1 := fun i ↦ by
      fin_cases i <;> norm_num [p, mhhnnLiteralAstCounterexampleParams]
    have hsum : |∑ i : Fin 2, p.gamma i * (u x i - u y i)| ≤ 2 * ‖x - y‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin 2, |p.gamma i * (u x i - u y i)|
        _ ≤ ∑ _i : Fin 2, ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, hg i, one_mul]; exact hu_diff i
        _ = 2 * ‖x - y‖ := by simp
    linarith [(abs_sub _ _).trans (add_le_add hsum hr_diff)]
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖p.field x - p.field y‖
    _ ≤ ∑ idx : Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ Unit, |(p.field x - p.field y) idx| :=
        euclideanSpace_norm_le_sum_abs (p.field x - p.field y)
    _ = (∑ i : Fin 2, |u (p.field x) i - u (p.field y) i|) +
          (∑ i : Fin 2, ∑ j : Fin 2, |w (p.field x) i j - w (p.field y) i j|) +
          |r (p.field x) - r (p.field y)| := by
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
          PiLp.sub_apply, add_assoc]; rfl
    _ ≤ (∑ _i : Fin 2, C₁ * ‖x - y‖) + (∑ _i : Fin 2, ∑ _j : Fin 2, ‖x - y‖) + 3 * ‖x - y‖ :=
        add_le_add (add_le_add (Finset.sum_le_sum fun i _ ↦ hpot i)
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hwt i j)) hmem
    _ = (K : ℝ) * ‖x - y‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        change 2 * (C₁ * ‖x - y‖) + 2 * (2 * ‖x - y‖) + 3 * ‖x - y‖ = (2 * C₁ + 7) * ‖x - y‖
        ring

/-- Any forward solution of `\eqref{Heq}` for `mhhnnLiteralAstCounterexampleParams` starting at
`mhhnnLiteralAstCounterexampleState` remains identically constant on `[0, T]`. -/
theorem mhhnnLiteralAstCounterexample_unique_sol
    {z : ℝ → MHHNNState 2} {T : ℝ} (hT : 0 ≤ T)
    (hz₀ : z 0 = mhhnnLiteralAstCounterexampleState)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt z (mhhnnLiteralAstCounterexampleParams.field (z t)) (Set.Ici t) t) :
    Set.EqOn z (fun _ ↦ mhhnnLiteralAstCounterexampleState) (Set.Icc 0 T) := by
  let g₀ := mhhnnLiteralAstCounterexampleState
  let p := mhhnnLiteralAstCounterexampleParams
  let S : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, z s = g₀}
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨⟨le_rfl, hT⟩, fun s hs ↦ by rw [le_antisymm hs.2 hs.1, hz₀]⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ Set.Icc 0 T :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht ↦ ht.1.2⟩
  have hIco : ∀ s ∈ Set.Ico 0 tStar, z s = g₀ := by
    intro s hs
    obtain ⟨u, huS, hsu⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_mem⟩).mp hs.2
    exact huS.2 s ⟨hs.1, hsu.le⟩
  have htStar_eq : z tStar = g₀ := by
    by_cases h0 : tStar = 0
    · rw [h0, hz₀]
    · have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1 (Ne.symm h0)
      have hne : (𝓝[Set.Ico 0 tStar] tStar).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico htStar_pos.ne]
        exact ⟨htStar_pos.le, le_rfl⟩
      have hsub : Set.Ico 0 tStar ⊆ Set.Icc 0 T :=
        Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right htStar_mem.2)
      have hz_t : Tendsto z (𝓝[Set.Ico 0 tStar] tStar) (𝓝 (z tStar)) :=
        (hz_cont tStar htStar_mem).mono_left (nhdsWithin_mono tStar hsub)
      have hc_t : Tendsto z (𝓝[Set.Ico 0 tStar] tStar) (𝓝 g₀) :=
        tendsto_const_nhds.congr'
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ (hIco s hs).symm)
      exact tendsto_nhds_unique hz_t hc_t
  have hIcc : ∀ s ∈ Set.Icc 0 tStar, z s = g₀ := fun s hs ↦
    hs.2.eq_or_lt.elim (fun h ↦ h ▸ htStar_eq) (fun h ↦ hIco s ⟨hs.1, h⟩)
  have htStar_T : tStar = T := by
    by_contra hne
    have hlt : tStar < T := lt_of_le_of_ne htStar_mem.2 hne
    have hz_ball : {t | z t ∈ Metric.ball g₀ 1} ∈ 𝓝[Set.Icc 0 T] tStar := by
      have hcont_at : Tendsto z (𝓝[Set.Icc 0 T] tStar) (𝓝 g₀) := by
        rw [← htStar_eq]; exact (hz_cont tStar htStar_mem).tendsto
      exact hcont_at (Metric.ball_mem_nhds g₀ zero_lt_one)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hz_ball
    let t₁ : ℝ := min T (tStar + δ / 2)
    have htStar_lt_t₁ : tStar < t₁ := lt_min hlt (by linarith)
    have ht₁_le_T : t₁ ≤ T := min_le_left _ _
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_literalAst_field
    have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ p.field)
      (s := fun _ ↦ Metric.closedBall g₀ 1) (K := K) (f := z) (g := fun _ ↦ g₀)
      (a := tStar) (b := t₁) (fun _ _ ↦ hK)
      (hz_cont.mono (Set.Icc_subset_Icc htStar_mem.1 ht₁_le_T))
      (fun t ht ↦ hz_deriv t ⟨htStar_mem.1.trans ht.1, ht.2.trans_le ht₁_le_T⟩)
      (fun t ht ↦ by
        have hmem_Icc : t ∈ Set.Icc 0 T := ⟨htStar_mem.1.trans ht.1, ht.2.le.trans ht₁_le_T⟩
        have hdist : t ∈ Metric.ball tStar δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have : t₁ ≤ tStar + δ / 2 := min_le_right _ _
          linarith [ht.2]
        exact Metric.ball_subset_closedBall (hδ_ball ⟨hdist, hmem_Icc⟩))
      continuousOn_const
      (fun t _ ↦ by
        have hd := hasDerivWithinAt_const t (Set.Ici t) g₀
        rwa [← mhhnnLiteralAstCounterexample_field_eq_zero] at hd)
      (fun _ _ ↦ Metric.mem_closedBall_self zero_le_one)
      htStar_eq
    have ht₁_mem : t₁ ∈ S := by
      refine ⟨⟨htStar_mem.1.trans htStar_lt_t₁.le, ht₁_le_T⟩, fun s hs ↦ ?_⟩
      by_cases hs_le : s ≤ tStar
      · exact hIcc s ⟨hs.1, hs_le⟩
      · exact huniq ⟨le_of_not_ge hs_le, hs.2⟩
    linarith [le_csSup hS_bdd ht₁_mem]
  exact fun s hs ↦ hIcc s (htStar_T ▸ hs)

/-- **Counterexample to literal `\eqref{Ast}`/`\eqref{lsp}`/`\eqref{Ph}`/`\eqref{asd}`
($\eta_{\min}$ vs. $\eta_{\max}$)**:
On `mhhnnLiteralAstCounterexampleParams : LiteralAstMHHNNParams 2`, the coupling threshold
satisfies $P^*(1) < P$, the steady state `g₀ = mhhnnLiteralAstCounterexampleState` is the unique
global forward solution of `\eqref{Heq}` starting at `g₀`, yet
$\sum_{i=1}^2 u_i^2 + \rho^2 > G$ (violating literal `\eqref{lsp}`) and
$|u_0 - u_1| = 2000 \ge 1$ (violating `\eqref{asd}` for $\varepsilon = 1$). -/
theorem exists_mhhnn_literalAst_counterexample :
    ∃ (p : LiteralAstMHHNNParams 2) (g₀ : MHHNNState 2),
      p.literalThreshold 1 < p.P ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ g₀) (p.field g₀) t) ∧
      (∀ (z : ℝ → MHHNNState 2) (T : ℝ), 0 ≤ T →
        z 0 = g₀ →
        ContinuousOn z (Set.Icc 0 T) →
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (p.field (z t)) (Set.Ici t) t) →
        Set.EqOn z (fun _ ↦ g₀) (Set.Icc 0 T)) ∧
      p.literalG <
        (∑ i : Fin 2, (hebbianPotential g₀ i) ^ 2) + (hebbianMemductance g₀) ^ 2 ∧
      |hebbianPotential g₀ 0 - hebbianPotential g₀ 1| = 2000 := by
  let p := mhhnnLiteralAstCounterexampleParams
  let g₀ := mhhnnLiteralAstCounterexampleState
  have haMin : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ p.a = 1 := by
    rw [fin2_inf'_min]; norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hetaMin : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ p.eta = 1 := by
    rw [fin2_inf'_min]; norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hgamMax : (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 2 ↦ |p.gamma i|) = 1 := by
    rw [fin2_sup'_max]; norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hjMax : (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i : Fin 2 ↦ |p.J i|) = 0 := by
    rw [fin2_sup'_max]; norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hcMin : (Finset.univ.inf' ⟨(0, 0), Finset.mem_univ _⟩
      fun ij : Fin 2 × Fin 2 ↦ p.c ij.1 ij.2) = 1 :=
    le_antisymm (Finset.inf'_le (fun ij : Fin 2 × Fin 2 ↦ p.c ij.1 ij.2) (Finset.mem_univ (0, 0)))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  have hlamMax : (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun ij : Fin 2 × Fin 2 ↦ |p.lam ij.1 ij.2|) = 0 :=
    fin2_prod_sup' _ 0 (Or.inl (by norm_num [p, mhhnnLiteralAstCounterexampleParams]))
      fun _ _ ↦ by norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have haDiff : (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun ij : Fin 2 × Fin 2 ↦ |p.a ij.1 - p.a ij.2|) = 0 :=
    fin2_prod_sup' _ 0 (Or.inl (by norm_num [p, mhhnnLiteralAstCounterexampleParams]))
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hetaDiff : (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun ij : Fin 2 × Fin 2 ↦ |p.eta ij.1 - p.eta ij.2|) = 3998 :=
    fin2_prod_sup' _ 3998 (Or.inr (by norm_num [p, mhhnnLiteralAstCounterexampleParams]))
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hjDiff : (Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun ij : Fin 2 × Fin 2 ↦ |p.J ij.1 - p.J ij.2|) = 0 :=
    fin2_prod_sup' _ 0 (Or.inl (by norm_num [p, mhhnnLiteralAstCounterexampleParams]))
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hC3 : p.literalC3 = 5 := by
    dsimp only [LiteralAstMHHNNParams.literalC3]; rw [haMin, hetaMin, hgamMax]
    norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hC4 : p.literalC4 = 40 := by
    dsimp only [LiteralAstMHHNNParams.literalC4]; rw [haMin, hetaMin, hgamMax, hjMax, hcMin,
      hlamMax]
    norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hSigma : p.literalSigma = 1 / 5 := by
    dsimp only [LiteralAstMHHNNParams.literalSigma]; rw [hC3]
    norm_num [p, mhhnnLiteralAstCounterexampleParams]
  have hG : p.literalG = 201 := by
    dsimp only [LiteralAstMHHNNParams.literalG]; rw [hC3, hC4, hSigma]; norm_num
  have hthresh : p.literalThreshold 1 < p.P := by
    dsimp only [LiteralAstMHHNNParams.literalThreshold]
    rw [haDiff, hetaDiff, hjDiff, hcMin, hlamMax, hG]
    have hsqrt201 : Real.sqrt 201 < 15 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    norm_num [p, mhhnnLiteralAstCounterexampleParams]; nlinarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ g₀) (p.field g₀) t := fun t ↦ by
    rw [mhhnnLiteralAstCounterexample_field_eq_zero]; exact hasDerivAt_const t g₀
  have huniq : ∀ (z : ℝ → MHHNNState 2) (T : ℝ), 0 ≤ T →
      z 0 = g₀ → ContinuousOn z (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt z (p.field (z t)) (Set.Ici t) t) →
      Set.EqOn z (fun _ ↦ g₀) (Set.Icc 0 T) :=
    fun _ _ hT hz₀ hcont hd ↦ mhhnnLiteralAstCounterexample_unique_sol hT hz₀ hcont hd
  have hG_lt :
      p.literalG < (∑ i : Fin 2, (hebbianPotential g₀ i) ^ 2) + (hebbianMemductance g₀) ^ 2 := by
    rw [hG]; simp only [g₀, mhhnnLiteralAstCounterexampleState, hebbianPotential_mkMHHNNState,
      hebbianMemductance_mkMHHNNState, Fin.sum_univ_two]; norm_num
  have hgap : |hebbianPotential g₀ 0 - hebbianPotential g₀ 1| = 2000 := by
    simp only [g₀, mhhnnLiteralAstCounterexampleState, hebbianPotential_mkMHHNNState]; norm_num
  exact ⟨p, g₀, hthresh, hderiv, huniq, hG_lt, hgap⟩

end Papers.arxiv_2506_23279
