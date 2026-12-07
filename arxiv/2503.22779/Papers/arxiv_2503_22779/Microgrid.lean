module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Hu, Li Xia, "Policy Optimization and
   Multi-agent Reinforcement Learning for Mean-variance Team Stochastic Games", arXiv:2503.22779
   (v3), https://arxiv.org/abs/2503.22779v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22779.StorageInvariance

/-!
# Multiple Microgrid Energy Management Model and Ergodic Witness

This module builds on `Papers.arxiv_2503_22779.StorageInvariance` to formalize the multiple
microgrid system (MMS) energy management model, concrete wind (`P_g`) and demand load (`P_d`)
Markov transition matrices, Scenario 1 reducibility under deterministic zero discharge, and an
ergodic three-microgrid witness from Section 5 and Appendix C of
`main.tex` (`arXiv:2503.22779v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.windTransitionMatrix`,
  `Papers.arxiv_2503_22779.loadTransitionMatrix`: explicit 6-state wind power (`P_g`) and
  demand load (`P_d`) Markov transition matrices, with proofs of stochasticity, irreducibility,
  aperiodicity, and unichain structure.
* `Papers.arxiv_2503_22779.windPowerMW`, `Papers.arxiv_2503_22779.demandLoadMW`,
  `Papers.arxiv_2503_22779.storageEnergyMWh`, `Papers.arxiv_2503_22779.storageActionVal`:
  discretized state and storage action valuations.
* `Papers.arxiv_2503_22779.microgridGame`, `Papers.arxiv_2503_22779.scenario1Game`,
  `Papers.arxiv_2503_22779.not_isErgodic_scenario1Game`,
  `Papers.arxiv_2503_22779.scenario1Game_noManagement_stationary`:
  general `N`-microgrid MMS TSG, three-microgrid no-load model, reducibility under deterministic
  zero discharge, and stationary baseline invariance across all stationary probability measures.
* `Papers.arxiv_2503_22779.ergodicMicrogridGame`,
  `Papers.arxiv_2503_22779.isErgodic_ergodicMicrogridGame`,
  `Papers.arxiv_2503_22779.avgReward_invariant_ergodicMicrogridGame`:
  explicit ergodic three-microgrid wind-storage witness satisfying Assumption 1 and policy-invariant
  long-run average reward.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`), Section `\label{sec:exp_results}`,
Subsection `\label{sec:exp_model based}`, Figure `\label{fig:networked microgrids}`
(`networked-grids.eps`), and Appendix `\label{sec:app_setting_details}`:
* Tables `\label{tab:state_para}` and `\label{tab:action_c}`: `windPowerMW`, `demandLoadMW`,
  `storageEnergyMWh`, `storageActionVal`.
* Equations `\label{eq:P_g}` and `\label{eq:P_d}`: `windTransitionMatrix`,
  `loadTransitionMatrix`.
* MMS TSG specification and `\label{coro:eq_eta_NE}` alignment under zero curtailment / `\beta = 0`:
  `microgridGame`, `scenario1Game`, `ergodicMicrogridGame`, `isErgodic_ergodicMicrogridGame`,
  `avgReward_invariant_ergodicMicrogridGame`.

## Formalization Notes

* Under deterministic storage transition $E_{i, t+1} = E_{i, t} - c_{i, t}$ (Appendix
  `\label{sec:app_setting_details}`), the constant no-management policy $c_i \equiv 0, v_i \equiv 0$
  used as the baseline in Subsection `\label{sec:exp_model based}` freezes every storage level
  $E_i$, splitting the state space into $6^3$ closed classes so the raw game `scenario1Game` is not
  uniformly irreducible across all policies (`not_isErgodic_scenario1Game`). Stationary expected
  power exchange remains invariant across every stationary probability measure under zero
  curtailment (`scenario1Game_stationary_reward_eq_wind_of_noCurtailment`), and adding minimal
  boundary wind-coupled trickle charge/discharge restores uniform ergodicity while preserving
  storage conservation and policy-invariant average reward (`ergodicMicrogridGame`,
  `isErgodic_ergodicMicrogridGame`, `avgReward_invariant_ergodicMicrogridGame`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2503_22779

/-! ### Appendix C Wind/Load Matrices and Microgrid Parameter Valuations -/

section AppendixC

/-- Discretized 6-state wind power Markov transition matrix `P_g` estimated from NREL data. -/
noncomputable def windTransitionMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦ match i, j with
    | 0, 0 => (53 / 100 : ℝ) | 0, 1 => (18 / 100 : ℝ) | 0, 2 => (19 / 100 : ℝ)
    | 0, 3 => (4 / 100 : ℝ)  | 0, 4 => (1 / 100 : ℝ)  | 0, 5 => (5 / 100 : ℝ)
    | 1, 0 => (51 / 100 : ℝ) | 1, 1 => (8 / 100 : ℝ)  | 1, 2 => (20 / 100 : ℝ)
    | 1, 3 => (8 / 100 : ℝ)  | 1, 4 => (2 / 100 : ℝ)  | 1, 5 => (11 / 100 : ℝ)
    | 2, 0 => (35 / 100 : ℝ) | 2, 1 => (11 / 100 : ℝ) | 2, 2 => (19 / 100 : ℝ)
    | 2, 3 => (11 / 100 : ℝ) | 2, 4 => (3 / 100 : ℝ)  | 2, 5 => (21 / 100 : ℝ)
    | 3, 0 => (27 / 100 : ℝ) | 3, 1 => (15 / 100 : ℝ) | 3, 2 => (15 / 100 : ℝ)
    | 3, 3 => (14 / 100 : ℝ) | 3, 4 => (3 / 100 : ℝ)  | 3, 5 => (26 / 100 : ℝ)
    | 4, 0 => (14 / 100 : ℝ) | 4, 1 => (11 / 100 : ℝ) | 4, 2 => (13 / 100 : ℝ)
    | 4, 3 => (15 / 100 : ℝ) | 4, 4 => (5 / 100 : ℝ)  | 4, 5 => (42 / 100 : ℝ)
    | 5, 0 => (9 / 100 : ℝ)  | 5, 1 => (3 / 100 : ℝ)  | 5, 2 => (6 / 100 : ℝ)
    | 5, 3 => (6 / 100 : ℝ)  | 5, 4 => (3 / 100 : ℝ)  | 5, 5 => (73 / 100 : ℝ)

/-- Every entry of `windTransitionMatrix` is strictly positive. -/
lemma windTransitionMatrix_pos (i j : Fin 6) : 0 < windTransitionMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [windTransitionMatrix]

/-- Every entry of `windTransitionMatrix` is nonnegative. -/
lemma windTransitionMatrix_nonneg (i j : Fin 6) : 0 ≤ windTransitionMatrix i j :=
  (windTransitionMatrix_pos i j).le

/-- `windTransitionMatrix` is row-stochastic. -/
theorem isStochasticMatrix_windTransitionMatrix : IsStochasticMatrix windTransitionMatrix := by
  refine ⟨windTransitionMatrix_nonneg, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_six, windTransitionMatrix]

/-- `windTransitionMatrix` is irreducible (every entry is already strictly positive). -/
theorem isIrreducible_windTransitionMatrix : windTransitionMatrix.IsIrreducible :=
  isIrreducible_of_pos windTransitionMatrix_pos

/-- `windTransitionMatrix` is aperiodic (every diagonal entry is strictly positive). -/
theorem isAperiodic_windTransitionMatrix : windTransitionMatrix.IsAperiodic :=
  isAperiodic_of_diag_pos windTransitionMatrix_nonneg fun i ↦ windTransitionMatrix_pos i i

/-- `windTransitionMatrix` is unichain. -/
theorem isUnichain_windTransitionMatrix : windTransitionMatrix.IsUnichain :=
  isIrreducible_windTransitionMatrix.isUnichain isStochasticMatrix_windTransitionMatrix

/-- Discretized 6-state demand load Markov transition matrix `P_d`. -/
noncomputable def loadTransitionMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦ match i, j with
    | 0, 0 => (96 / 100 : ℝ) | 0, 1 => (4 / 100 : ℝ)  | 0, 2 => 0
    | 0, 3 => 0              | 0, 4 => 0              | 0, 5 => 0
    | 1, 0 => (12 / 100 : ℝ) | 1, 1 => (74 / 100 : ℝ) | 1, 2 => (14 / 100 : ℝ)
    | 1, 3 => 0              | 1, 4 => 0              | 1, 5 => 0
    | 2, 0 => 0              | 2, 1 => (14 / 100 : ℝ) | 2, 2 => (66 / 100 : ℝ)
    | 2, 3 => (19 / 100 : ℝ) | 2, 4 => (1 / 100 : ℝ)  | 2, 5 => 0
    | 3, 0 => 0              | 3, 1 => 0              | 3, 2 => (6 / 100 : ℝ)
    | 3, 3 => (77 / 100 : ℝ) | 3, 4 => (16 / 100 : ℝ) | 3, 5 => (1 / 100 : ℝ)
    | 4, 0 => 0              | 4, 1 => 0              | 4, 2 => (1 / 100 : ℝ)
    | 4, 3 => (22 / 100 : ℝ) | 4, 4 => (61 / 100 : ℝ) | 4, 5 => (16 / 100 : ℝ)
    | 5, 0 => 0              | 5, 1 => 0              | 5, 2 => 0
    | 5, 3 => (1 / 100 : ℝ)  | 5, 4 => (16 / 100 : ℝ) | 5, 5 => (83 / 100 : ℝ)

/-- Every entry of `loadTransitionMatrix` is nonnegative. -/
lemma loadTransitionMatrix_nonneg (i j : Fin 6) : 0 ≤ loadTransitionMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [loadTransitionMatrix]

/-- Every diagonal entry of `loadTransitionMatrix` is strictly positive. -/
lemma loadTransitionMatrix_diag_pos (i : Fin 6) : 0 < loadTransitionMatrix i i := by
  fin_cases i <;> norm_num [loadTransitionMatrix]

private lemma loadTransitionMatrix_step_up_pos {i : Fin 6} (hi : i.val < 5) :
    0 < loadTransitionMatrix i ⟨i.val + 1, by omega⟩ := by
  fin_cases i <;> (dsimp only at hi; first | omega | norm_num [loadTransitionMatrix])

private lemma loadTransitionMatrix_step_down_pos {i : Fin 6} (hi : 0 < i.val) :
    0 < loadTransitionMatrix i ⟨i.val - 1, by omega⟩ := by
  fin_cases i <;> (dsimp only at hi; first | omega | norm_num [loadTransitionMatrix])

/-- `loadTransitionMatrix` is row-stochastic. -/
theorem isStochasticMatrix_loadTransitionMatrix : IsStochasticMatrix loadTransitionMatrix := by
  refine ⟨loadTransitionMatrix_nonneg, fun i ↦ ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_six, loadTransitionMatrix]

/-- `loadTransitionMatrix` is irreducible (via self-loops and adjacent upward/downward steps). -/
theorem isIrreducible_loadTransitionMatrix : loadTransitionMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess loadTransitionMatrix_nonneg]
  have hup : ∀ d : ℕ, ∀ i j : Fin 6, i.val ≤ j.val → j.val - i.val = d →
      Matrix.HasAccess loadTransitionMatrix i j := by
    intro d; induction d with
    | zero =>
      intro i j hij hdiff
      obtain rfl : i = j := Fin.ext (by omega)
      exact Matrix.hasAccess_of_pos (loadTransitionMatrix_diag_pos i)
    | succ d ih =>
      intro i j hij hdiff
      let i' : Fin 6 := ⟨i.val + 1, by omega⟩
      exact (Matrix.hasAccess_of_pos (loadTransitionMatrix_step_up_pos (by omega))).trans
        loadTransitionMatrix_nonneg (ih i' j (by simp [i']; omega) (by simp [i']; omega))
  have hdown : ∀ d : ℕ, ∀ i j : Fin 6, j.val ≤ i.val → i.val - j.val = d →
      Matrix.HasAccess loadTransitionMatrix i j := by
    intro d; induction d with
    | zero =>
      intro i j hji hdiff
      obtain rfl : i = j := Fin.ext (by omega)
      exact Matrix.hasAccess_of_pos (loadTransitionMatrix_diag_pos i)
    | succ d ih =>
      intro i j hji hdiff
      let i' : Fin 6 := ⟨i.val - 1, by omega⟩
      exact (Matrix.hasAccess_of_pos (loadTransitionMatrix_step_down_pos (by omega))).trans
        loadTransitionMatrix_nonneg (ih i' j (by simp [i']; omega) (by simp [i']; omega))
  intro i j; rcases le_total i.val j.val with hij | hji
  · exact hup (j.val - i.val) i j hij rfl
  · exact hdown (i.val - j.val) i j hji rfl

/-- `loadTransitionMatrix` is aperiodic (every diagonal entry is strictly positive). -/
theorem isAperiodic_loadTransitionMatrix : loadTransitionMatrix.IsAperiodic :=
  isAperiodic_of_diag_pos loadTransitionMatrix_nonneg loadTransitionMatrix_diag_pos

/-- `loadTransitionMatrix` is unichain. -/
theorem isUnichain_loadTransitionMatrix : loadTransitionMatrix.IsUnichain :=
  isIrreducible_loadTransitionMatrix.isUnichain isStochasticMatrix_loadTransitionMatrix

/-- Wind power generation in MW for wind state `g : Fin 6` (`0, 1, 2, 3, 4, 5`). -/
noncomputable def windPowerMW (g : Fin 6) : ℝ := (g : ℕ)

lemma windPowerMW_def (g : Fin 6) : windPowerMW g = (g : ℕ) := rfl

/-- Demand load power in MW for load state `l : Fin 6` (`0.6, 1.2, 1.8, 2.4, 3.0, 3.6`). -/
noncomputable def demandLoadMW (l : Fin 6) : ℝ := ((l : ℕ) + 1 : ℝ) * (3 / 5)

lemma demandLoadMW_def (l : Fin 6) : demandLoadMW l = ((l : ℕ) + 1 : ℝ) * (3 / 5) := rfl

/-- Storage energy level in MWh for storage state `e : Fin 6` (`0, 1, 2, 3, 4, 5`). -/
noncomputable def storageEnergyMWh (e : Fin 6) : ℝ := (e : ℕ)

lemma storageEnergyMWh_def (e : Fin 6) : storageEnergyMWh e = (e : ℕ) := rfl

/-- Storage discharging power value in MW (`-2, -1, 0, 1, 2`) for action `k : Fin 5`. -/
def storageActionVal (k : Fin 5) : ℤ := (k : ℤ) - 2

lemma storageActionVal_def (k : Fin 5) : storageActionVal k = (k : ℤ) - 2 := rfl

lemma storageActionVal_bounds (k : Fin 5) :
    (-2 : ℤ) ≤ storageActionVal k ∧ storageActionVal k ≤ 2 := by
  simp only [storageActionVal]; omega

/-- Storage capacity feasibility predicate `E - E^{\max} \le c \le E` with `E^{\max} = 5`. -/
def IsFeasibleStorageAction (e : Fin 6) (k : Fin 5) : Prop :=
  (e : ℤ) - 5 ≤ storageActionVal k ∧ storageActionVal k ≤ (e : ℤ)

@[simp, grind =]
lemma isFeasibleStorageAction_iff (e : Fin 6) (k : Fin 5) :
    IsFeasibleStorageAction e k ↔
      (e : ℤ) - 5 ≤ storageActionVal k ∧ storageActionVal k ≤ (e : ℤ) :=
  Iff.rfl

/-- Effective storage discharging power clamped into `[(e : ℤ) - 5, (e : ℤ)]`. Agrees with
`storageActionVal k` on all feasible actions. -/
def effectiveDischarge (e : Fin 6) (k : Fin 5) : ℤ :=
  max ((e : ℤ) - 5) (min (e : ℤ) (storageActionVal k))

lemma effectiveDischarge_bounds (e : Fin 6) (k : Fin 5) :
    (e : ℤ) - 5 ≤ effectiveDischarge e k ∧ effectiveDischarge e k ≤ (e : ℤ) := by
  simp only [effectiveDischarge]; omega

lemma effectiveDischarge_power_bounds (e : Fin 6) (k : Fin 5) :
    (-2 : ℤ) ≤ effectiveDischarge e k ∧ effectiveDischarge e k ≤ 2 := by
  have hk := storageActionVal_bounds k
  simp only [effectiveDischarge]; omega

lemma effectiveDischarge_eq_of_isFeasible {e : Fin 6} {k : Fin 5}
    (h : IsFeasibleStorageAction e k) :
    effectiveDischarge e k = storageActionVal k := by
  simp only [effectiveDischarge, isFeasibleStorageAction_iff] at *
  omega

/-- Next storage energy state `E_{t+1} = E_t - c_t` in `Fin 6` under `effectiveDischarge`. -/
def nextStorageState (e : Fin 6) (k : Fin 5) : Fin 6 :=
  ⟨((e : ℤ) - effectiveDischarge e k).toNat, by
    have hb := effectiveDischarge_bounds e k; omega⟩

lemma nextStorageState_val (e : Fin 6) (k : Fin 5) :
    ((nextStorageState e k : ℕ) : ℤ) = (e : ℤ) - effectiveDischarge e k := by
  have hb := effectiveDischarge_bounds e k
  simp [nextStorageState]; omega

lemma storageEnergyMWh_nextStorageState (e : Fin 6) (k : Fin 5) :
    storageEnergyMWh (nextStorageState e k) =
      storageEnergyMWh e - (effectiveDischarge e k : ℝ) := by
  simp only [storageEnergyMWh]
  exact_mod_cast nextStorageState_val e k

lemma storageEnergyMWh_nextStorageState_of_isFeasible {e : Fin 6} {k : Fin 5}
    (h : IsFeasibleStorageAction e k) :
    storageEnergyMWh (nextStorageState e k) = storageEnergyMWh e - (storageActionVal k : ℝ) := by
  rw [storageEnergyMWh_nextStorageState, effectiveDischarge_eq_of_isFeasible h]

/-- Renewable curtailment feasibility predicate `0 ≤ v ≤ G`. -/
def IsFeasibleCurtailment (g v : Fin 6) : Prop := (v : ℕ) ≤ (g : ℕ)

@[simp, grind =]
lemma isFeasibleCurtailment_iff (g v : Fin 6) :
    IsFeasibleCurtailment g v ↔ (v : ℕ) ≤ (g : ℕ) :=
  Iff.rfl

/-- Effective curtailed wind power `min g v`, agreeing with `v` on all feasible actions. -/
def effectiveCurtailment (g v : Fin 6) : Fin 6 := min g v

lemma effectiveCurtailment_le (g v : Fin 6) : (effectiveCurtailment g v : ℕ) ≤ (g : ℕ) :=
  Fin.le_def.mp (min_le_left g v)

lemma effectiveCurtailment_eq_of_isFeasible {g v : Fin 6} (h : IsFeasibleCurtailment g v) :
    effectiveCurtailment g v = v :=
  min_eq_right h

@[simp]
lemma effectiveCurtailment_right_zero (g : Fin 6) : effectiveCurtailment g 0 = 0 :=
  min_eq_right (Fin.zero_le g)

/-- Local state `(G_i, L_i, E_i)` of a single microgrid unit in `Fin 6 × Fin 6 × Fin 6`. -/
abbrev MicrogridUnitState : Type := Fin 6 × Fin 6 × Fin 6

/-- Local action `(c_i, v_i)` of a single microgrid unit in `Fin 5 × Fin 6`. -/
abbrev MicrogridUnitAction : Type := Fin 5 × Fin 6

/-- Joint state feasibility predicate for `N` microgrids (`E_i - 5 ≤ c_i ≤ E_i`, `-2 ≤ c_i ≤ 2`,
and `0 ≤ v_i ≤ G_i`). -/
def IsFeasibleMicrogridAction {N : ℕ} (s : Fin N → MicrogridUnitState)
    (a : Fin N → MicrogridUnitAction) : Prop :=
  ∀ i : Fin N, IsFeasibleStorageAction (s i).2.2 (a i).1 ∧ IsFeasibleCurtailment (s i).1 (a i).2

/-- Joint policy feasibility predicate: positive probability is placed only on feasible actions. -/
def IsFeasibleMicrogridPolicy {N : ℕ}
    (μ : JointPolicy (Fin N) (Fin N → MicrogridUnitState) (fun _ ↦ MicrogridUnitAction)) :
    Prop :=
  ∀ s a, μ.jointProb s a ≠ 0 → IsFeasibleMicrogridAction s a

end AppendixC

/-! ### Part 4: General `N`-Microgrid MMS TSG and Section 5.1 Scenario 1 -/

section MicrogridGames

/-- Combined single-microgrid exogenous `(wind, load)` transition matrix on `Fin 6 × Fin 6`. -/
noncomputable def windLoadMatrix : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
  Matrix.of fun x x' ↦ windTransitionMatrix x.1 x'.1 * loadTransitionMatrix x.2 x'.2

@[simp, grind =]
lemma windLoadMatrix_apply (x x' : Fin 6 × Fin 6) :
    windLoadMatrix x x' = windTransitionMatrix x.1 x'.1 * loadTransitionMatrix x.2 x'.2 :=
  rfl

lemma isStochasticMatrix_windLoadMatrix : IsStochasticMatrix windLoadMatrix := by
  refine ⟨fun x x' ↦ mul_nonneg (windTransitionMatrix_nonneg _ _)
    (loadTransitionMatrix_nonneg _ _), fun ⟨g, l⟩ ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [windLoadMatrix_apply, ← Finset.mul_sum,
    isStochasticMatrix_loadTransitionMatrix.row_sum, mul_one,
    isStochasticMatrix_windTransitionMatrix.row_sum]

private lemma windLoadMatrix_pow_apply (k : ℕ) (x x' : Fin 6 × Fin 6) :
    (windLoadMatrix ^ k) x x' =
      (windTransitionMatrix ^ k) x.1 x'.1 * (loadTransitionMatrix ^ k) x.2 x'.2 := by
  induction k generalizing x x' with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    rcases x with ⟨g, l⟩; rcases x' with ⟨g', l'⟩
    by_cases hg : g = g' <;> by_cases hl : l = l' <;> simp [hg, hl]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [ih, windLoadMatrix_apply]
    calc ∑ g : Fin 6, ∑ l : Fin 6,
            ((windTransitionMatrix ^ k) x.1 g * (loadTransitionMatrix ^ k) x.2 l) *
              (windTransitionMatrix g x'.1 * loadTransitionMatrix l x'.2)
        = (∑ g : Fin 6, (windTransitionMatrix ^ k) x.1 g * windTransitionMatrix g x'.1) *
            (∑ l : Fin 6, (loadTransitionMatrix ^ k) x.2 l * loadTransitionMatrix l x'.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (windTransitionMatrix ^ (k + 1)) x.1 x'.1 *
            (loadTransitionMatrix ^ (k + 1)) x.2 x'.2 := by
          rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]

/-- The single-microgrid `(wind, load)` transition matrix `windLoadMatrix` is irreducible. -/
theorem isIrreducible_windLoadMatrix : windLoadMatrix.IsIrreducible := by
  have hnn : ∀ x x', 0 ≤ windLoadMatrix x x' :=
    fun x x' ↦ isStochasticMatrix_windLoadMatrix.nonneg x x'
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  obtain ⟨kW, hkW0, hkW⟩ := exists_pow_pos_of_isIrreducible_of_diag_pos
    isIrreducible_windTransitionMatrix fun i ↦ windTransitionMatrix_pos i i
  obtain ⟨kL, hkL0, hkL⟩ := exists_pow_pos_of_isIrreducible_of_diag_pos
    isIrreducible_loadTransitionMatrix loadTransitionMatrix_diag_pos
  set K : ℕ := max kW kL
  intro x x'
  refine ⟨K, lt_of_lt_of_le hkW0 (le_max_left _ _), ?_⟩
  rw [windLoadMatrix_pow_apply]
  exact mul_pos (hkW K (le_max_left _ _) x.1 x'.1) (hkL K (le_max_right _ _) x.2 x'.2)

/-- The single-microgrid `(wind, load)` transition matrix `windLoadMatrix` is aperiodic. -/
theorem isAperiodic_windLoadMatrix : windLoadMatrix.IsAperiodic :=
  isAperiodic_of_diag_pos isStochasticMatrix_windLoadMatrix.nonneg fun ⟨g, l⟩ ↦
    mul_pos (windTransitionMatrix_pos g g) (loadTransitionMatrix_diag_pos l)

/-- Exogenous Markov transition matrix for `N` independent microgrids' `(wind, load)` states. -/
noncomputable def mmsExogMatrix (N : ℕ) :
    Matrix (Fin N → Fin 6 × Fin 6) (Fin N → Fin 6 × Fin 6) ℝ :=
  prodTransitionMatrix (fun _ : Fin N ↦ windLoadMatrix)

lemma isStochasticMatrix_mmsExogMatrix (N : ℕ) : IsStochasticMatrix (mmsExogMatrix N) :=
  isStochasticMatrix_prodTransitionMatrix fun _ ↦ isStochasticMatrix_windLoadMatrix

/-- The `N`-microgrid exogenous `(wind, load)` transition matrix `mmsExogMatrix N` is irreducible.
-/
theorem isIrreducible_mmsExogMatrix (N : ℕ) : (mmsExogMatrix N).IsIrreducible :=
  isIrreducible_prodTransitionMatrix_of_diag_pos (fun _ ↦ isIrreducible_windLoadMatrix)
    fun _ ⟨g, l⟩ ↦ mul_pos (windTransitionMatrix_pos g g) (loadTransitionMatrix_diag_pos l)

/-- The `N`-microgrid exogenous `(wind, load)` transition matrix `mmsExogMatrix N` is aperiodic. -/
theorem isAperiodic_mmsExogMatrix (N : ℕ) : (mmsExogMatrix N).IsAperiodic := by
  refine isAperiodic_of_diag_pos (isStochasticMatrix_mmsExogMatrix N).nonneg fun x ↦ ?_
  rw [mmsExogMatrix, prodTransitionMatrix_apply]
  exact Finset.prod_pos fun i _ ↦
    mul_pos (windTransitionMatrix_pos (x i).1 (x i).1) (loadTransitionMatrix_diag_pos (x i).2)

/-- The `N`-microgrid exogenous `(wind, load)` transition matrix `mmsExogMatrix N` is unichain. -/
theorem isUnichain_mmsExogMatrix (N : ℕ) : (mmsExogMatrix N).IsUnichain :=
  (isIrreducible_mmsExogMatrix N).isUnichain (isStochasticMatrix_mmsExogMatrix N)

/-- General `N`-microgrid discrete-time MMS team stochastic game
`⟨Fin N, Fin N → Fin 6 × Fin 6 × Fin 6, fun _ ↦ Fin 5 × Fin 6, P, r⟩`. -/
noncomputable def microgridGame (N : ℕ) :
    TeamStochasticGame (Fin N) (Fin N → MicrogridUnitState) (fun _ ↦ MicrogridUnitAction) where
  transition s a s' := ∏ i : Fin N,
    windTransitionMatrix (s i).1 (s' i).1 *
    loadTransitionMatrix (s i).2.1 (s' i).2.1 *
    (if (s' i).2.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0)
  isProbDist_transition s a := by
    refine isProbDist_iff.mpr ⟨fun s' ↦ Finset.prod_nonneg fun i _ ↦ ?_, ?_⟩
    · refine mul_nonneg (mul_nonneg (windTransitionMatrix_nonneg _ _)
        (loadTransitionMatrix_nonneg _ _)) ?_
      split_ifs <;> norm_num
    · rw [← Fintype.prod_sum fun i (u' : MicrogridUnitState) ↦
        windTransitionMatrix (s i).1 u'.1 * loadTransitionMatrix (s i).2.1 u'.2.1 *
          (if u'.2.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [Fintype.sum_prod_type (f := fun u' : Fin 6 × (Fin 6 × Fin 6) ↦
        windTransitionMatrix (s i).1 u'.1 * loadTransitionMatrix (s i).2.1 u'.2.1 *
          (if u'.2.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0))]
      have hinner (g' : Fin 6) :
          (∑ x : Fin 6 × Fin 6, windTransitionMatrix (s i).1 g' *
              loadTransitionMatrix (s i).2.1 x.1 *
              (if x.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0)) =
            windTransitionMatrix (s i).1 g' := by
        rw [Fintype.sum_prod_type (f := fun x : Fin 6 × Fin 6 ↦
          windTransitionMatrix (s i).1 g' * loadTransitionMatrix (s i).2.1 x.1 *
            (if x.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0))]
        simp_rw [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one,
          ← Finset.mul_sum, isStochasticMatrix_loadTransitionMatrix.row_sum, mul_one]
      simp_rw [hinner, isStochasticMatrix_windTransitionMatrix.row_sum]
  reward s a := ∑ i : Fin N,
    (windPowerMW (s i).1 + (effectiveDischarge (s i).2.2 (a i).1 : ℝ) -
      ((effectiveCurtailment (s i).1 (a i).2 : ℕ) : ℝ) - demandLoadMW (s i).2.1)

/-- On feasible actions, `microgridGame N` agrees with the raw exchange-power reward formula
`r(s, a) = ∑ i, (G_i + c_i - v_i - L_i)`. -/
theorem microgridGame_reward_eq_of_isFeasible (N : ℕ) {s : Fin N → MicrogridUnitState}
    {a : Fin N → MicrogridUnitAction} (hfeas : IsFeasibleMicrogridAction s a) :
    (microgridGame N).reward s a = ∑ i : Fin N,
      (windPowerMW (s i).1 + (storageActionVal (a i).1 : ℝ) -
        (((a i).2 : ℕ) : ℝ) - demandLoadMW (s i).2.1) := by
  simp only [microgridGame]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [effectiveDischarge_eq_of_isFeasible (hfeas i).1,
    effectiveCurtailment_eq_of_isFeasible (hfeas i).2]

/-- Storage conservation holds for every transition of `microgridGame N`. -/
theorem microgridGame_storageConservation (N : ℕ) (i : Fin N)
    (s : Fin N → MicrogridUnitState) (a : Fin N → MicrogridUnitAction)
    (s' : Fin N → MicrogridUnitState)
    (htrans : (microgridGame N).transition s a s' ≠ 0) :
    storageEnergyMWh (s' i).2.2 =
      storageEnergyMWh (s i).2.2 - (effectiveDischarge (s i).2.2 (a i).1 : ℝ) := by
  have hfactor :
      windTransitionMatrix (s i).1 (s' i).1 * loadTransitionMatrix (s i).2.1 (s' i).2.1 *
        (if (s' i).2.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0) ≠ 0 :=
    fun h0 ↦ htrans (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hite : (if (s' i).2.2 = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0) ≠ 0 :=
    right_ne_zero_of_mul hfactor
  have heq : (s' i).2.2 = nextStorageState (s i).2.2 (a i).1 := by
    by_contra hne; simp [hne] at hite
  rw [heq, storageEnergyMWh_nextStorageState]

/-- Under any stationary probability distribution `π` of `microgridGame N` and policy `μ`, the
stationary expected discharge of every microgrid `i` vanishes. -/
theorem microgridGame_stationary_discharge_eq_zero (N : ℕ) (i : Fin N)
    (μ : JointPolicy (Fin N) (Fin N → MicrogridUnitState) (fun _ ↦ MicrogridUnitAction))
    {π : (Fin N → MicrogridUnitState) → ℝ}
    (hπ : IsStationaryMeasure ((microgridGame N).transitionMatrix μ) π) :
    ∑ s : Fin N → MicrogridUnitState, π s * ∑ a : Fin N → MicrogridUnitAction,
      μ.jointProb s a * (effectiveDischarge (s i).2.2 (a i).1 : ℝ) = 0 :=
  (microgridGame N).stationary_expected_discharge_eq_zero
    (fun j s ↦ storageEnergyMWh (s j).2.2)
    (fun j s a ↦ (effectiveDischarge (s j).2.2 (a j).1 : ℝ))
    i (microgridGame_storageConservation N i) μ hπ

/-- On `microgridGame N`, when curtailment is zero (`(a i).2 = 0` on `supp μ`), the stationary
expected reward under ANY stationary probability distribution `π` equals the exogenous
wind-minus-load stationary mean, independent of storage scheduling and initial storage levels. -/
theorem microgridGame_stationary_reward_eq_exog_of_noCurtailment (N : ℕ)
    (μ : JointPolicy (Fin N) (Fin N → MicrogridUnitState) (fun _ ↦ MicrogridUnitAction))
    (hcurt : ∀ s a, μ.jointProb s a ≠ 0 → ∀ i : Fin N, (a i).2 = 0)
    {π : (Fin N → MicrogridUnitState) → ℝ}
    (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure ((microgridGame N).transitionMatrix μ) π) :
    ∑ s : Fin N → MicrogridUnitState, π s * (microgridGame N).expectedReward μ s =
      ∑ x : Fin N → Fin 6 × Fin 6, (isUnichain_mmsExogMatrix N).stationary x *
        ∑ i : Fin N, (windPowerMW (x i).1 - demandLoadMW (x i).2) := by
  let exogProj : (Fin N → MicrogridUnitState) → (Fin N → Fin 6 × Fin 6) :=
    fun s i ↦ ((s i).1, (s i).2.1)
  have hexog_trans : ∀ s a x',
      (∑ s' : Fin N → MicrogridUnitState,
        if exogProj s' = x' then (microgridGame N).transition s a s' else 0) =
        mmsExogMatrix N (exogProj s) x' := by
    intro s a x'
    let ePack : (Fin N → MicrogridUnitState) ≃
        (Fin N → Fin 6 × Fin 6) × (Fin N → Fin 6) :=
      { toFun := fun s' ↦ (exogProj s', fun i ↦ (s' i).2.2)
        invFun := fun p i ↦ ((p.1 i).1, (p.1 i).2, p.2 i)
        left_inv := fun s' ↦ by ext i <;> rfl
        right_inv := fun p ↦ by ext i <;> rfl }
    calc ∑ s' : Fin N → MicrogridUnitState,
            (if exogProj s' = x' then (microgridGame N).transition s a s' else 0)
        = ∑ p : (Fin N → Fin 6 × Fin 6) × (Fin N → Fin 6),
            if p.1 = x' then (microgridGame N).transition s a (ePack.symm p) else 0 :=
          (Fintype.sum_equiv ePack _ _ fun s' ↦ rfl)
      _ = ∑ e' : Fin N → Fin 6,
            (microgridGame N).transition s a (ePack.symm (x', e')) := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ y : Fin N → Fin 6 × Fin 6,
              (∑ e' : Fin N → Fin 6,
                if y = x' then (microgridGame N).transition s a (ePack.symm (y, e')) else 0) =
                if y = x' then
                  ∑ e' : Fin N → Fin 6,
                    (microgridGame N).transition s a (ePack.symm (y, e')) else 0 := by
            intro y; split_ifs <;> simp
          simp_rw [h1]; simp [Finset.sum_ite_eq']
      _ = ∏ i : Fin N, ∑ e'i : Fin 6,
            (windTransitionMatrix (s i).1 (x' i).1 *
              loadTransitionMatrix (s i).2.1 (x' i).2 *
              (if e'i = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0)) :=
          (Fintype.prod_sum fun i (e'i : Fin 6) ↦
            windTransitionMatrix (s i).1 (x' i).1 * loadTransitionMatrix (s i).2.1 (x' i).2 *
              (if e'i = nextStorageState (s i).2.2 (a i).1 then (1 : ℝ) else 0)).symm
      _ = mmsExogMatrix N (exogProj s) x' := by
          simp [Finset.sum_ite_eq', mmsExogMatrix, prodTransitionMatrix_apply,
            windLoadMatrix_apply, exogProj]
  let G0 : TeamStochasticGame (Fin N) (Fin N → MicrogridUnitState)
      (fun _ ↦ MicrogridUnitAction) :=
    { transition := (microgridGame N).transition
      isProbDist_transition := (microgridGame N).isProbDist_transition
      reward := fun s a ↦
        (∑ i : Fin N, (windPowerMW (s i).1 - demandLoadMW (s i).2.1)) +
          ∑ i : Fin N, (effectiveDischarge (s i).2.2 (a i).1 : ℝ) }
  have hexp_eq :
      ∑ s : Fin N → MicrogridUnitState, π s * (microgridGame N).expectedReward μ s =
        ∑ s : Fin N → MicrogridUnitState, π s * G0.expectedReward μ s := by
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (π s * ·) ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hμ : μ.jointProb s a = 0
    · rw [hμ, zero_mul, zero_mul]
    · have ha0 := hcurt s a hμ
      have hsub : ∀ i : Fin N, effectiveCurtailment (s i).1 (a i).2 = 0 :=
        fun i ↦ by rw [ha0 i, effectiveCurtailment_right_zero]
      congr 1
      change ∑ i : Fin N, (windPowerMW (s i).1 + (effectiveDischarge (s i).2.2 (a i).1 : ℝ) -
          ((effectiveCurtailment (s i).1 (a i).2 : ℕ) : ℝ) - demandLoadMW (s i).2.1) =
        (∑ i : Fin N, (windPowerMW (s i).1 - demandLoadMW (s i).2.1)) +
          ∑ i : Fin N, (effectiveDischarge (s i).2.2 (a i).1 : ℝ)
      simp_rw [hsub]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sub_eq_add_neg, add_left_comm, add_comm]
  rw [hexp_eq]
  exact G0.stationary_reward_eq_exog_of_proj exogProj (mmsExogMatrix N)
    (isUnichain_mmsExogMatrix N) hexog_trans
    (fun j s ↦ storageEnergyMWh (s j).2.2)
    (fun j s a ↦ (effectiveDischarge (s j).2.2 (a j).1 : ℝ))
    (fun x ↦ ∑ i : Fin N, (windPowerMW (x i).1 - demandLoadMW (x i).2))
    (fun i s a s' h ↦ microgridGame_storageConservation N i s a s' h)
    (fun _ _ ↦ rfl) μ hπ_prob hπ_stat

/-- Three-microgrid no-load team stochastic game with wind generation and curtailment only on
microgrid `0`: state is `(g, e) ∈ Fin 6 × (Fin 3 → Fin 6)` and action is
`a : Fin 3 → Fin 5 × Fin 6`. -/
noncomputable def scenario1Game :
    TeamStochasticGame (Fin 3) (Fin 6 × (Fin 3 → Fin 6)) (fun _ ↦ MicrogridUnitAction) where
  transition s a s' :=
    windTransitionMatrix s.1 s'.1 *
      ∏ i : Fin 3, if s'.2 i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0
  isProbDist_transition s a := by
    refine isProbDist_iff.mpr ⟨fun s' ↦ mul_nonneg (windTransitionMatrix_nonneg _ _)
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_prod_type]
    have hstor : (∑ e' : Fin 3 → Fin 6, ∏ i : Fin 3,
        if e' i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.prod_sum fun i e'i ↦
        if e'i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0]
      simp
    simp_rw [← Finset.mul_sum, hstor, mul_one, isStochasticMatrix_windTransitionMatrix.row_sum]
  reward s a :=
    windPowerMW s.1 +
      (∑ i : Fin 3, (effectiveDischarge (s.2 i) (a i).1 : ℝ)) -
      ((effectiveCurtailment s.1 (a 0).2 : ℕ) : ℝ)

/-- Action feasibility predicate for `scenario1Game`: all three storage units obey capacity bounds,
microgrid `0` obeys `0 ≤ v_0 ≤ G`, and microgrids `1` and `2` have zero curtailment
(`v_1 = v_2 = 0`). -/
def IsFeasibleScenario1Action (s : Fin 6 × (Fin 3 → Fin 6))
    (a : Fin 3 → MicrogridUnitAction) : Prop :=
  (∀ i : Fin 3, IsFeasibleStorageAction (s.2 i) (a i).1) ∧
    IsFeasibleCurtailment s.1 (a 0).2 ∧ (a 1).2 = 0 ∧ (a 2).2 = 0

/-- On feasible actions, `scenario1Game.reward` recovers the exact exchanged-power formula. -/
theorem scenario1Game_reward_eq_of_isFeasible {s : Fin 6 × (Fin 3 → Fin 6)}
    {a : Fin 3 → MicrogridUnitAction} (hfeas : IsFeasibleScenario1Action s a) :
    scenario1Game.reward s a =
      windPowerMW s.1 + (∑ i : Fin 3, (storageActionVal (a i).1 : ℝ)) - ((a 0).2 : ℕ) := by
  simp only [scenario1Game]
  rw [effectiveCurtailment_eq_of_isFeasible hfeas.2.1]
  have hsum : ∑ i : Fin 3, (effectiveDischarge (s.2 i) (a i).1 : ℝ) =
      ∑ i : Fin 3, (storageActionVal (a i).1 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [effectiveDischarge_eq_of_isFeasible (hfeas.1 i)]
  rw [hsum]

/-- Storage conservation holds for every transition of `scenario1Game`. -/
theorem scenario1Game_storageConservation (i : Fin 3)
    (s : Fin 6 × (Fin 3 → Fin 6)) (a : Fin 3 → MicrogridUnitAction)
    (s' : Fin 6 × (Fin 3 → Fin 6))
    (htrans : scenario1Game.transition s a s' ≠ 0) :
    storageEnergyMWh (s'.2 i) =
      storageEnergyMWh (s.2 i) - (effectiveDischarge (s.2 i) (a i).1 : ℝ) := by
  have hprod :
      (∏ j : Fin 3, if s'.2 j = nextStorageState (s.2 j) (a j).1 then (1 : ℝ) else 0) ≠ 0 :=
    right_ne_zero_of_mul htrans
  have hfactor : (if s'.2 i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0) ≠ 0 :=
    fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have heq : s'.2 i = nextStorageState (s.2 i) (a i).1 := by
    by_contra hne; simp [hne] at hfactor
  rw [heq, storageEnergyMWh_nextStorageState]

/-- Under any stationary probability distribution `π` and policy `μ` with zero curtailment
(`(a 0).2 = 0` on `supp μ`), `scenario1Game`'s stationary expected reward equals the no-management
exogenous wind expectation, independent of storage control and initial storage level. -/
theorem scenario1Game_stationary_reward_eq_wind_of_noCurtailment
    (μ : JointPolicy (Fin 3) (Fin 6 × (Fin 3 → Fin 6)) (fun _ ↦ MicrogridUnitAction))
    (hcurt : ∀ s a, μ.jointProb s a ≠ 0 → (a 0).2 = 0)
    {π : Fin 6 × (Fin 3 → Fin 6) → ℝ}
    (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (scenario1Game.transitionMatrix μ) π) :
    ∑ s : Fin 6 × (Fin 3 → Fin 6), π s * scenario1Game.expectedReward μ s =
      ∑ g : Fin 6, isUnichain_windTransitionMatrix.stationary g * windPowerMW g := by
  let G0 : TeamStochasticGame (Fin 3) (Fin 6 × (Fin 3 → Fin 6)) (fun _ ↦ MicrogridUnitAction) :=
    { transition := scenario1Game.transition
      isProbDist_transition := scenario1Game.isProbDist_transition
      reward := fun s a ↦
        windPowerMW s.1 + ∑ i : Fin 3, (effectiveDischarge (s.2 i) (a i).1 : ℝ) }
  have hexog_trans : ∀ s a x',
      (∑ s' : Fin 6 × (Fin 3 → Fin 6), if s'.1 = x' then G0.transition s a s' else 0) =
        windTransitionMatrix s.1 x' := by
    intro s a x'
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y : Fin 6,
        (∑ e' : Fin 3 → Fin 6, if y = x' then G0.transition s a (y, e') else 0) =
          if y = x' then ∑ e' : Fin 3 → Fin 6, G0.transition s a (y, e') else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change ∑ e' : Fin 3 → Fin 6,
      windTransitionMatrix s.1 x' *
        ∏ i : Fin 3, (if e' i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0) =
      windTransitionMatrix s.1 x'
    rw [← Finset.mul_sum]
    have hstor : (∑ e' : Fin 3 → Fin 6, ∏ i : Fin 3,
        if e' i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.prod_sum fun i e'i ↦
        if e'i = nextStorageState (s.2 i) (a i).1 then (1 : ℝ) else 0]
      simp
    rw [hstor, mul_one]
  have hexp_eq :
      ∑ s : Fin 6 × (Fin 3 → Fin 6), π s * scenario1Game.expectedReward μ s =
        ∑ s : Fin 6 × (Fin 3 → Fin 6), π s * G0.expectedReward μ s := by
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (π s * ·) ?_
    simp only [TeamStochasticGame.expectedReward_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hμ : μ.jointProb s a = 0
    · rw [hμ, zero_mul, zero_mul]
    · have ha0 := hcurt s a hμ
      congr 1
      change windPowerMW s.1 + (∑ i : Fin 3, (effectiveDischarge (s.2 i) (a i).1 : ℝ)) -
          ((effectiveCurtailment s.1 (a 0).2 : ℕ) : ℝ) =
        windPowerMW s.1 + ∑ i : Fin 3, (effectiveDischarge (s.2 i) (a i).1 : ℝ)
      rw [ha0, effectiveCurtailment_right_zero]
      simp
  rw [hexp_eq]
  exact G0.stationary_reward_eq_exog_of_proj Prod.fst windTransitionMatrix
    isUnichain_windTransitionMatrix hexog_trans
    (fun i s ↦ storageEnergyMWh (s.2 i))
    (fun i s a ↦ (effectiveDischarge (s.2 i) (a i).1 : ℝ))
    windPowerMW scenario1Game_storageConservation (fun _ _ ↦ rfl) μ hπ_prob hπ_stat

/-- No-optimization deterministic policy `(c_i = 0, v_i = 0)` on `scenario1Game`. -/
def scenario1NoMgmtDetPolicy :
    DetJointPolicy (Fin 3) (Fin 6 × (Fin 3 → Fin 6)) (fun _ ↦ MicrogridUnitAction) :=
  fun _ _ ↦ (2, 0)

/-- Stationary joint policy corresponding to `scenario1NoMgmtDetPolicy`. -/
noncomputable def scenario1NoMgmtPolicy :
    JointPolicy (Fin 3) (Fin 6 × (Fin 3 → Fin 6)) (fun _ ↦ MicrogridUnitAction) :=
  scenario1NoMgmtDetPolicy.toJointPolicy

private lemma nextStorageState_two_eq (e : Fin 6) : nextStorageState e 2 = e := by
  apply Fin.ext
  have hb := nextStorageState_val e 2
  have hval : effectiveDischarge e 2 = 0 :=
    effectiveDischarge_eq_of_isFeasible (by simp [storageActionVal]; omega)
  rw [hval, sub_zero] at hb
  exact_mod_cast hb

private lemma scenario1Game_transitionMatrix_noMgmt (s s' : Fin 6 × (Fin 3 → Fin 6)) :
    scenario1Game.transitionMatrix scenario1NoMgmtPolicy s s' =
      windTransitionMatrix s.1 s'.1 * if s'.2 = s.2 then (1 : ℝ) else 0 := by
  rw [TeamStochasticGame.transitionMatrix_apply]
  let a0 : Fin 3 → MicrogridUnitAction := fun i ↦ scenario1NoMgmtDetPolicy i s
  have hsum : ∑ a : Fin 3 → MicrogridUnitAction,
      scenario1NoMgmtPolicy.jointProb s a * scenario1Game.transition s a s' =
      scenario1NoMgmtPolicy.jointProb s a0 * scenario1Game.transition s a0 s' := by
    refine Finset.sum_eq_single a0 (fun a _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a0) h)
    have hex : ∃ i : Fin 3, a i ≠ a0 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hj : scenario1NoMgmtPolicy.jointProb s a = 0 := by
      rw [scenario1NoMgmtPolicy, JointPolicy.jointProb_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [DetJointPolicy.toJointPolicy_apply]
      simp [a0, hi]
    rw [hj, zero_mul]
  have ha0 : scenario1NoMgmtPolicy.jointProb s a0 = 1 := by
    rw [scenario1NoMgmtPolicy, JointPolicy.jointProb_apply]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [DetJointPolicy.toJointPolicy_apply]
    simp [a0]
  rw [hsum, ha0, one_mul]
  change windTransitionMatrix s.1 s'.1 *
      (∏ i : Fin 3, if s'.2 i = nextStorageState (s.2 i) 2 then (1 : ℝ) else 0) =
    windTransitionMatrix s.1 s'.1 * if s'.2 = s.2 then (1 : ℝ) else 0
  congr 1
  by_cases he : s'.2 = s.2
  · rw [he]
    simp [nextStorageState_two_eq]
  · have hex : ∃ i : Fin 3, s'.2 i ≠ s.2 i := by
      by_contra hall; push Not at hall; exact he (funext hall)
    obtain ⟨i, hi⟩ := hex
    simp only [he, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nextStorageState_two_eq, hi])

/-- The constant no-optimization deterministic policy `(c_i = 0, v_i = 0)` traps initial storage
states in `scenario1Game`, showing `scenario1Game` is not uniformly ergodic over all policies. -/
theorem not_isErgodic_scenario1Game : ¬ scenario1Game.IsErgodic := by
  intro hErg
  refine not_isIrreducible_of_closed_subset
    (scenario1Game.isStochasticMatrix_transitionMatrix scenario1NoMgmtPolicy).nonneg
    (fun s ↦ s.2 = fun _ ↦ 0) (fun s s' hs hs' ↦ ?_)
    (s₀ := (0, fun _ ↦ 0)) (s₁ := (0, fun _ ↦ 1)) rfl (fun h ↦ absurd (congrFun h 0) (by decide))
    (hErg scenario1NoMgmtPolicy)
  rw [scenario1Game_transitionMatrix_noMgmt]
  have hsne : s'.2 ≠ s.2 := by rw [hs]; exact hs'
  simp [hsne]

/-- Under the no-optimization policy `(c = 0, v = 0)` on `scenario1Game`, concentrating storage
on `(0, 0, 0)` with `windTransitionMatrix`'s stationary distribution yields an explicit stationary
probability measure whose expected reward equals `∑ g, π_g(g) * windPowerMW g`. -/
theorem scenario1Game_noManagement_stationary :
    ∃ π0 : Fin 6 × (Fin 3 → Fin 6) → ℝ,
      IsProbDist π0 ∧
      IsStationaryMeasure (scenario1Game.transitionMatrix scenario1NoMgmtPolicy) π0 ∧
      ∑ s, π0 s * scenario1Game.expectedReward scenario1NoMgmtPolicy s =
        ∑ g : Fin 6, isUnichain_windTransitionMatrix.stationary g * windPowerMW g := by
  let π0 : Fin 6 × (Fin 3 → Fin 6) → ℝ :=
    fun s ↦ isUnichain_windTransitionMatrix.stationary s.1 *
      (if s.2 = (fun _ ↦ 0) then (1 : ℝ) else 0)
  have hprob : IsProbDist π0 := by
    refine isProbDist_iff.mpr ⟨fun ⟨g, e⟩ ↦ mul_nonneg
      (isUnichain_windTransitionMatrix.isProbDist_stationary.nonneg g)
      (by split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_prod_type]
    have hsum0 : (∑ e : Fin 3 → Fin 6,
        if e = (fun _ ↦ (0 : Fin 6)) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 6))
        (fun e _ he ↦ by simp [he]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    simp only [π0, ← Finset.mul_sum, hsum0, mul_one,
      isUnichain_windTransitionMatrix.isProbDist_stationary.sum_eq_one]
  have hstat : IsStationaryMeasure (scenario1Game.transitionMatrix scenario1NoMgmtPolicy) π0 := by
    rw [isStationaryMeasure_iff]
    ext ⟨g', e'⟩
    simp only [Matrix.vecMul, dotProduct, scenario1Game_transitionMatrix_noMgmt,
      Fintype.sum_prod_type, π0]
    have hinner (g : Fin 6) :
        ∑ e : Fin 3 → Fin 6,
          (isUnichain_windTransitionMatrix.stationary g *
            (if e = (fun _ ↦ 0) then (1 : ℝ) else 0)) *
          (windTransitionMatrix g g' * (if e' = e then (1 : ℝ) else 0)) =
        (isUnichain_windTransitionMatrix.stationary g * windTransitionMatrix g g') *
          (if e' = (fun _ ↦ 0) then (1 : ℝ) else 0) := by
      rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 6))
        (fun e _ he ↦ by simp [he]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [mul_comm]
    simp_rw [hinner, ← Finset.sum_mul]
    have hs := congrFun isUnichain_windTransitionMatrix.isStationaryMeasure_stationary g'
    simpa [Matrix.vecMul, dotProduct] using
      congrArg (· * (if e' = (fun _ ↦ 0) then (1 : ℝ) else 0)) hs
  refine ⟨π0, hprob, hstat, scenario1Game_stationary_reward_eq_wind_of_noCurtailment
    scenario1NoMgmtPolicy (fun s a ha ↦ ?_) hprob hstat⟩
  change scenario1NoMgmtDetPolicy.toJointPolicy.jointProb s a ≠ 0 at ha
  rw [JointPolicy.jointProb_toJointPolicy] at ha
  split_ifs at ha with heq
  · subst heq; rfl
  · exact absurd rfl ha

end MicrogridGames

/-! ### Part 5: Concrete Ergodic `N = 3` Wind-Storage Microgrid Witness -/

section ErgodicWitness

/-- Wind-coupled storage discharge rule for the ergodic 3-microgrid witness: at `g = 0` (calm)
each positive storage discharges 1 MWh; at `g = 5` (peak wind) each non-full storage charges 1 MWh;
for `g ∈ {1, 2, 3, 4}` agents freely select `c ∈ {-2, -1, 0, 1, 2}` within capacity limits. -/
def ergodicDischarge (g e : Fin 6) (k : Fin 5) : ℤ :=
  if g = 0 then (if 0 < (e : ℕ) then 1 else 0)
  else if g = 5 then (if (e : ℕ) < 5 then -1 else 0)
  else effectiveDischarge e k

lemma ergodicDischarge_bounds (g e : Fin 6) (k : Fin 5) :
    (e : ℤ) - 5 ≤ ergodicDischarge g e k ∧ ergodicDischarge g e k ≤ (e : ℤ) := by
  have hb := effectiveDischarge_bounds e k
  simp only [ergodicDischarge]; split_ifs <;> omega

lemma ergodicDischarge_power_bounds (g e : Fin 6) (k : Fin 5) :
    (-2 : ℤ) ≤ ergodicDischarge g e k ∧ ergodicDischarge g e k ≤ 2 := by
  have hb := effectiveDischarge_power_bounds e k
  simp only [ergodicDischarge]; split_ifs <;> omega

/-- Next storage energy state in `Fin 6` under `ergodicDischarge`. -/
def nextErgodicStorage (g e : Fin 6) (k : Fin 5) : Fin 6 :=
  ⟨((e : ℤ) - ergodicDischarge g e k).toNat, by
    have hb := ergodicDischarge_bounds g e k; omega⟩

lemma nextErgodicStorage_val (g e : Fin 6) (k : Fin 5) :
    ((nextErgodicStorage g e k : ℕ) : ℤ) = (e : ℤ) - ergodicDischarge g e k := by
  have hb := ergodicDischarge_bounds g e k
  simp [nextErgodicStorage]; omega

lemma storageEnergyMWh_nextErgodicStorage (g e : Fin 6) (k : Fin 5) :
    storageEnergyMWh (nextErgodicStorage g e k) =
      storageEnergyMWh e - (ergodicDischarge g e k : ℝ) := by
  simp only [storageEnergyMWh]
  exact_mod_cast nextErgodicStorage_val g e k

private lemma nextErgodicStorage_zero_eq (e : Fin 6) (k : Fin 5) :
    (nextErgodicStorage 0 e k : ℕ) = (e : ℕ) - 1 := by
  have hb := nextErgodicStorage_val 0 e k
  simp only [ergodicDischarge, ↓reduceIte] at hb
  split_ifs at hb <;> omega

private lemma nextErgodicStorage_five_eq (e : Fin 6) (k : Fin 5) :
    (nextErgodicStorage 5 e k : ℕ) = min 5 ((e : ℕ) + 1) := by
  have hb := nextErgodicStorage_val 5 e k
  simp only [ergodicDischarge, show (5 : Fin 6) ≠ 0 from by decide, ↓reduceIte] at hb
  split_ifs at hb <;> omega

/-- Exogenous 3-microgrid independent wind transition matrix on `Fin 3 → Fin 6`. -/
noncomputable def windProdThreeMatrix : Matrix (Fin 3 → Fin 6) (Fin 3 → Fin 6) ℝ :=
  prodTransitionMatrix (fun _ : Fin 3 ↦ windTransitionMatrix)

/-- `windProdThreeMatrix` is row-stochastic. -/
theorem isStochasticMatrix_windProdThreeMatrix : IsStochasticMatrix windProdThreeMatrix :=
  isStochasticMatrix_prodTransitionMatrix fun _ ↦ isStochasticMatrix_windTransitionMatrix

/-- `windProdThreeMatrix` is irreducible. -/
theorem isIrreducible_windProdThreeMatrix : windProdThreeMatrix.IsIrreducible :=
  isIrreducible_prodTransitionMatrix_of_diag_pos (fun _ ↦ isIrreducible_windTransitionMatrix)
    fun _ i ↦ windTransitionMatrix_pos i i

/-- `windProdThreeMatrix` is unichain. -/
theorem isUnichain_windProdThreeMatrix : windProdThreeMatrix.IsUnichain :=
  isIrreducible_windProdThreeMatrix.isUnichain isStochasticMatrix_windProdThreeMatrix

/-- Concrete ergodic 3-microgrid wind-storage `TeamStochasticGame` on
`(Fin 3 → Fin 6) × (Fin 3 → Fin 6)` with action space `Fin 5` per microgrid (representing the
storage-control subproblem without curtailment). -/
noncomputable def ergodicMicrogridGame :
    TeamStochasticGame (Fin 3) ((Fin 3 → Fin 6) × (Fin 3 → Fin 6)) (fun _ ↦ Fin 5) where
  transition s a s' :=
    windProdThreeMatrix s.1 s'.1 *
      ∏ i : Fin 3, if s'.2 i = nextErgodicStorage (s.1 i) (s.2 i) (a i) then (1 : ℝ) else 0
  isProbDist_transition s a := by
    refine isProbDist_iff.mpr ⟨fun s' ↦ mul_nonneg
      (isStochasticMatrix_windProdThreeMatrix.nonneg s.1 s'.1)
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_prod_type]
    have hstor : (∑ e' : Fin 3 → Fin 6, ∏ i : Fin 3,
        if e' i = nextErgodicStorage (s.1 i) (s.2 i) (a i) then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.prod_sum fun i e'i ↦
        if e'i = nextErgodicStorage (s.1 i) (s.2 i) (a i) then (1 : ℝ) else 0]
      simp
    simp_rw [← Finset.mul_sum, hstor, mul_one]
    exact isStochasticMatrix_windProdThreeMatrix.row_sum s.1
  reward s a :=
    ∑ i : Fin 3, (windPowerMW (s.1 i) + (ergodicDischarge (s.1 i) (s.2 i) (a i) : ℝ))

/-- Storage conservation holds for every transition of `ergodicMicrogridGame`. -/
theorem ergodicMicrogridGame_storageConservation (i : Fin 3)
    (s : (Fin 3 → Fin 6) × (Fin 3 → Fin 6)) (a : Fin 3 → Fin 5)
    (s' : (Fin 3 → Fin 6) × (Fin 3 → Fin 6))
    (htrans : ergodicMicrogridGame.transition s a s' ≠ 0) :
    storageEnergyMWh (s'.2 i) =
      storageEnergyMWh (s.2 i) - (ergodicDischarge (s.1 i) (s.2 i) (a i) : ℝ) := by
  have hprod :
      (∏ j : Fin 3,
        if s'.2 j = nextErgodicStorage (s.1 j) (s.2 j) (a j) then (1 : ℝ) else 0) ≠ 0 :=
    right_ne_zero_of_mul htrans
  have hfactor :
      (if s'.2 i = nextErgodicStorage (s.1 i) (s.2 i) (a i) then (1 : ℝ) else 0) ≠ 0 :=
    fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have heq : s'.2 i = nextErgodicStorage (s.1 i) (s.2 i) (a i) := by
    by_contra hne; simp [hne] at hfactor
  rw [heq, storageEnergyMWh_nextErgodicStorage]

private lemma exists_pos_jointProb {ι S : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (s : S) :
    ∃ a : ∀ i, A i, 0 < μ.jointProb s a := by
  classical
  by_contra hall; push Not at hall
  have hzero : ∀ a : ∀ i, A i, μ.jointProb s a = 0 :=
    fun a ↦ le_antisymm (hall a) (μ.jointProb_nonneg s a)
  have hsum := μ.sum_jointProb_eq_one s
  simp_rw [hzero, Finset.sum_const_zero] at hsum
  norm_num at hsum

/-- Every joint policy on `ergodicMicrogridGame` induces an irreducible 11-step-positive Markov
chain, proving `ergodicMicrogridGame.IsErgodic`. -/
theorem isErgodic_ergodicMicrogridGame : ergodicMicrogridGame.IsErgodic := by
  classical
  intro μ
  have hPnn : ∀ s s', 0 ≤ ergodicMicrogridGame.transitionMatrix μ s s' :=
    (ergodicMicrogridGame.isStochasticMatrix_transitionMatrix μ).nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hPnn]
  let step : ((Fin 3 → Fin 6) × (Fin 3 → Fin 6)) → (Fin 3 → Fin 6) →
      ((Fin 3 → Fin 6) × (Fin 3 → Fin 6)) := fun s g' ↦
    (g', fun i ↦ nextErgodicStorage (s.1 i) (s.2 i) ((exists_pos_jointProb μ s).choose i))
  have hstep_pos : ∀ s g', 0 < ergodicMicrogridGame.transitionMatrix μ s (step s g') := by
    intro s g'
    let a0 := (exists_pos_jointProb μ s).choose
    have ha0 : 0 < μ.jointProb s a0 := (exists_pos_jointProb μ s).choose_spec
    have htrans : 0 < ergodicMicrogridGame.transition s a0 (step s g') := by
      refine mul_pos ?_ (Finset.prod_pos fun i _ ↦ by simp [step, a0])
      change 0 < prodTransitionMatrix (fun _ : Fin 3 ↦ windTransitionMatrix) s.1 g'
      rw [prodTransitionMatrix_apply]
      exact Finset.prod_pos fun i _ ↦ windTransitionMatrix_pos (s.1 i) (g' i)
    rw [TeamStochasticGame.transitionMatrix_apply]
    refine Finset.sum_pos' (fun a _ ↦ mul_nonneg (μ.jointProb_nonneg s a)
      ((ergodicMicrogridGame.isProbDist_transition s a).nonneg _)) ?_
    exact ⟨a0, Finset.mem_univ a0, mul_pos ha0 htrans⟩
  intro s₁ ⟨g₂, e₂⟩
  let schedule : ℕ → (Fin 3 → Fin 6) := fun t ↦
    if t ≤ 4 then (fun _ ↦ 0)
    else if t ≤ 9 then (fun i ↦ if t - 5 < 5 - (e₂ i : ℕ) then 0 else 5)
    else g₂
  let path : ℕ → ((Fin 3 → Fin 6) × (Fin 3 → Fin 6)) :=
    Nat.rec s₁ (fun t curr ↦ step curr (schedule t))
  have hdown : ∀ t : ℕ, t ≤ 4 →
      ∀ i : Fin 3, (path (t + 1)).1 i = 0 ∧ ((path (t + 1)).2 i : ℕ) ≤ 5 - t := by
    intro t
    induction t with
    | zero =>
      intro _ i
      exact ⟨by simp [path, step, schedule], Nat.le_of_lt_succ ((path 1).2 i).isLt⟩
    | succ t ih =>
      intro ht i
      have hprev := ih (Nat.le_of_succ_le ht) i
      refine ⟨by simp [path, step, schedule, ht], ?_⟩
      change (nextErgodicStorage ((path (t + 1)).1 i) ((path (t + 1)).2 i) _ : ℕ) ≤ 5 - (t + 1)
      rw [hprev.1, nextErgodicStorage_zero_eq]; omega
  have hzero6 : ∀ i : Fin 3, ((path 6).2 i : ℕ) = 0 := fun i ↦ by
    have h5 := hdown 4 (le_refl 4) i
    change (path 5).1 i = 0 ∧ ((path 5).2 i : ℕ) ≤ 1 at h5
    change (nextErgodicStorage ((path 5).1 i) ((path 5).2 i) _ : ℕ) = 0
    rw [h5.1, nextErgodicStorage_zero_eq]; omega
  have hup : ∀ k : ℕ, k ≤ 5 → ∀ i : Fin 3,
      ((path (6 + k)).2 i : ℕ) = k - min k (5 - (e₂ i : ℕ)) := by
    intro k
    induction k with
    | zero => intro _ i; simpa using hzero6 i
    | succ k ih =>
      intro hk i
      have hprev := ih (Nat.le_of_succ_le hk) i
      have hwind : (path (6 + k)).1 i = if k < 5 - (e₂ i : ℕ) then 0 else 5 := by
        rw [show 6 + k = (5 + k) + 1 by omega]
        have hstep_eq : (path ((5 + k) + 1)).1 = schedule (5 + k) := rfl
        rw [hstep_eq]
        simp [schedule, show ¬ (5 + k ≤ 4) by omega, show 5 + k ≤ 9 by omega]
      rw [show 6 + (k + 1) = (6 + k) + 1 by omega]
      change (nextErgodicStorage ((path (6 + k)).1 i) ((path (6 + k)).2 i) _ : ℕ) = _
      rw [hwind]
      split_ifs
      · rw [nextErgodicStorage_zero_eq, hprev]; omega
      · rw [nextErgodicStorage_five_eq, hprev]; omega
  have hpath11 : path 11 = (g₂, e₂) := by
    refine Prod.ext (by change schedule 10 = g₂; simp [schedule]) (funext fun i ↦ Fin.ext ?_)
    have h5 := hup 5 (le_refl 5) i
    have hlt := (e₂ i).isLt
    change ((path (6 + 5)).2 i : ℕ) = (e₂ i : ℕ)
    rw [h5]; omega
  refine ⟨11, by decide, ?_⟩
  rw [show s₁ = path 0 from rfl, ← hpath11]
  exact pow_pos_of_pos_chain hPnn path fun t _ ↦ hstep_pos (path t) (schedule t)

/-- For the ergodic 3-microgrid wind-storage game `ergodicMicrogridGame`, every joint policy `μ`
yields the exact same long-run average exchanged power `avgReward`. -/
theorem avgReward_invariant_ergodicMicrogridGame
    (μ₁ μ₂ : JointPolicy (Fin 3) ((Fin 3 → Fin 6) × (Fin 3 → Fin 6)) (fun _ ↦ Fin 5)) :
    ergodicMicrogridGame.avgReward isErgodic_ergodicMicrogridGame μ₁ =
      ergodicMicrogridGame.avgReward isErgodic_ergodicMicrogridGame μ₂ := by
  have hexog_trans : ∀ x e a x',
      (∑ e' : Fin 3 → Fin 6, ergodicMicrogridGame.transition (x, e) a (x', e')) =
        windProdThreeMatrix x x' := by
    intro x e a x'
    change ∑ e' : Fin 3 → Fin 6, windProdThreeMatrix x x' *
      ∏ i : Fin 3, (if e' i = nextErgodicStorage (x i) (e i) (a i) then (1 : ℝ) else 0) = _
    rw [← Finset.mul_sum]
    have hstor : (∑ e' : Fin 3 → Fin 6, ∏ i : Fin 3,
        if e' i = nextErgodicStorage (x i) (e i) (a i) then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.prod_sum fun i e'i ↦
        if e'i = nextErgodicStorage (x i) (e i) (a i) then (1 : ℝ) else 0]; simp
    rw [hstor, mul_one]
  exact ergodicMicrogridGame.avgReward_invariant_of_exog isErgodic_ergodicMicrogridGame
    windProdThreeMatrix isUnichain_windProdThreeMatrix hexog_trans
    (fun i s ↦ storageEnergyMWh (s.2 i))
    (fun i s a ↦ (ergodicDischarge (s.1 i) (s.2 i) (a i) : ℝ))
    (fun x ↦ ∑ i : Fin 3, windPowerMW (x i)) ergodicMicrogridGame_storageConservation
    (fun x e a ↦ by
      change ∑ i : Fin 3, (windPowerMW (x i) + (ergodicDischarge (x i) (e i) (a i) : ℝ)) = _
      rw [Finset.sum_add_distrib])
    μ₁ μ₂

end ErgodicWitness

end Papers.arxiv_2503_22779
