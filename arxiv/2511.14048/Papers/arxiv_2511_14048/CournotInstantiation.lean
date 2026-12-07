module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14048.CournotGame

/-!
# Table 1 ($N = 5$) Nash–Cournot Configurations and Joint Non-Vacuity

This module formalizes the nine Table 1 parameter configurations and joint non-vacuity proof for
the $N = 5$ stochastic Nash–Cournot oligopoly model in Section 4.2 of Zifan Wang, Georgios
Pantazis, Sergio Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein
Distributionally Robust Nash Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach*
(`arXiv:2511.14048v2`), in Lean with standard axioms:

1. **Table 1 ($N = 5$) configurations**: the nine risk-aversion profiles `table1Rho`, reciprocal
   penalties `table1Lam`, and heterogeneous empirical sample counts
   `table1SampleCounts = ![20, 15, 10, 8, 6]` totaling `59` samples
   (`totalSamples_table1SampleCounts`).
2. **Corrected strong monotonicity modulus**: verification that Case 1 Scenario 1 yields
   $\mu_\xi = 3/40$ (`muXi_table1_case1_scen1`) and strictly positive
   $\bar{\mu} = 1 - \frac{3\sqrt{5}}{40}$ (`strongMonoModulus_table1_case1_scen1_pos`).
3. **Complete joint non-vacuity**: `cournot_table1_case1_scen1_joint_nonvacuity` simultaneously
   instantiates Proposition 12 (`existsUnique_isLagrangianDRNE`) and Theorem 13
   (`avg_expected_sq_dist_inv_sqrt_le`) on a concrete 5-agent Cournot game.

## Main declarations

- `Papers.arxiv_2511_14048.table1Rho`, `Papers.arxiv_2511_14048.table1Lam`,
  `Papers.arxiv_2511_14048.table1Rho_pos`,
  `Papers.arxiv_2511_14048.riskAversionParam_table1Lam`.
- `Papers.arxiv_2511_14048.table1SampleCounts`,
  `Papers.arxiv_2511_14048.totalSamples_table1SampleCounts`.
- `Papers.arxiv_2511_14048.muXi_table1_case1_scen1`,
  `Papers.arxiv_2511_14048.strongMonoModulus_table1_case1_scen1_pos`,
  `Papers.arxiv_2511_14048.cournot_table1_case1_scen1_joint_nonvacuity`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:experiments}`, lines
660–693):

- Table 1 risk-aversion profiles and sample counts (lines 660–693): `table1Rho`, `table1Lam`,
  `table1SampleCounts`, `cournot_table1_case1_scen1_joint_nonvacuity`.

## Formalization Notes

None in this module (Section 4.1 sign convention is addressed in
`Papers.arxiv_2511_14048.CournotGame`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

/-! ### Table 1 ($N = 5$) Parameter Configurations and Joint Non-Vacuity -/

section Table1Instantiation

/-- Risk-aversion parameter vectors $\rho = (\rho_1, \dots, \rho_5)$ from Table 1 of
`ifacconf.tex` (Section 4.2, lines 660–683), indexed by `caseIdx : Fin 3` (Cases 1–3) and
`scenarioIdx : Fin 3` (Scenarios 1–3). -/
def table1Rho (caseIdx scenarioIdx : Fin 3) : Fin 5 → ℝ :=
  match caseIdx, scenarioIdx with
  | 0, 0 => ![1 / 20, 3 / 40, 1 / 10, 1 / 8, 3 / 20]
  | 0, 1 => ![2, 3 / 40, 1 / 10, 1 / 8, 3 / 20]
  | 0, 2 => ![2, 2, 1 / 10, 1 / 8, 3 / 20]
  | 1, 0 => ![1 / 5, 3 / 10, 2 / 5, 1 / 2, 3 / 5]
  | 1, 1 => ![4, 3 / 10, 2 / 5, 1 / 2, 3 / 5]
  | 1, 2 => ![4, 4, 2 / 5, 1 / 2, 3 / 5]
  | 2, 0 => ![6 / 5, 13 / 10, 7 / 5, 3 / 2, 8 / 5]
  | 2, 1 => ![8, 13 / 10, 7 / 5, 3 / 2, 8 / 5]
  | 2, 2 => ![8, 8, 7 / 5, 3 / 2, 8 / 5]

/-- Penalty parameters $\lambda_i = 1 / \rho_i$ corresponding to `table1Rho`. -/
def table1Lam (caseIdx scenarioIdx : Fin 3) : Fin 5 → ℝ :=
  fun i ↦ (table1Rho caseIdx scenarioIdx i)⁻¹

/-- Every entry of `table1Rho` is strictly positive. -/
theorem table1Rho_pos (caseIdx scenarioIdx : Fin 3) (i : Fin 5) :
    0 < table1Rho caseIdx scenarioIdx i := by
  fin_cases caseIdx <;> fin_cases scenarioIdx <;> fin_cases i <;>
    simp [table1Rho]

/-- Every entry of `table1Lam` is strictly positive, and `riskAversionParam` recovers
`table1Rho`. -/
theorem riskAversionParam_table1Lam (caseIdx scenarioIdx : Fin 3) (i : Fin 5) :
    riskAversionParam (table1Lam caseIdx scenarioIdx) i = table1Rho caseIdx scenarioIdx i := by
  rw [riskAversionParam_def, table1Lam, inv_inv]

/-- Per-agent empirical sample counts $K = (20, 15, 10, 8, 6)$ in Section 4.2 (`ifacconf.tex`,
line 692). -/
def table1SampleCounts : Fin 5 → ℕ :=
  ![20, 15, 10, 8, 6]

/-- Total sample count $K = \sum_{i=1}^5 K_i = 59$ (`ifacconf.tex`, lines 225, 692). -/
theorem totalSamples_table1SampleCounts :
    totalSamples table1SampleCounts = 59 := by
  rw [totalSamples_def]
  decide

/-- For Table 1 Case 1 Scenario 1 ($\rho = [0.05, 0.075, 0.10, 0.125, 0.15]$, i.e.
$\lambda = [20, 40/3, 10, 8, 20/3]$), the perturbation modulus with $L_{x_i} = L_{\xi_i} = 1$ equals
$\mu_\xi = \frac{1}{2} \max_i \rho_i = \frac{3}{40} = 0.075$. -/
theorem muXi_table1_case1_scen1 :
    muXi (fun _ : Fin 5 ↦ 1) (fun _ : Fin 5 ↦ 1) (table1Lam 0 0) = 3 / 40 := by
  apply le_antisymm
  · rw [muXi_def]
    simp only [Finset.univ_nonempty, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp [table1Lam, table1Rho] <;> norm_num
  · calc (3 : ℝ) / 40 = 1 * 1 / (2 * table1Lam 0 0 4) := by
          simp [table1Lam, table1Rho]; norm_num
      _ ≤ muXi (fun _ : Fin 5 ↦ 1) (fun _ : Fin 5 ↦ 1) (table1Lam 0 0) :=
          le_muXi (fun _ : Fin 5 ↦ 1) (fun _ : Fin 5 ↦ 1) (table1Lam 0 0) 4

/-- For Table 1 Case 1 Scenario 1, the corrected strong monotonicity modulus
$\bar{\mu} = 1 - \sqrt{5}\,\mu_\xi = 1 - \frac{3\sqrt{5}}{40}$ is strictly positive. -/
theorem strongMonoModulus_table1_case1_scen1_pos :
    0 < 1 - Real.sqrt 5 * muXi (fun _ : Fin 5 ↦ 1) (fun _ : Fin 5 ↦ 1) (table1Lam 0 0) := by
  rw [muXi_table1_case1_scen1]
  have hsq : (3 * Real.sqrt 5) ^ 2 < (40 : ℝ) ^ 2 := by
    calc (3 * Real.sqrt 5) ^ 2 = 9 * Real.sqrt 5 ^ 2 := by ring
      _ = 45 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ < 40 ^ 2 := by norm_num
  have hlt : 3 * Real.sqrt 5 < 40 :=
    (abs_lt_of_sq_lt_sq' (by linarith) (by norm_num)).2
  linarith

/-- **Joint non-vacuity and Theorem 13 instantiation on the $N = 5$ stochastic Nash–Cournot game**:
with $N = 5, n = 1, m = 1$, compact convex intervals $X_i = [0, 10]$ and $\Xi_i = [-5, 5]$,
inverse demand intercept $a = 20$, marginal costs $c_i = i + 1$, Table 1 Case 1 Scenario 1
penalties $\lambda = \mathrm{table1Lam}\,0\,0$, sample counts $K = (20, 15, 10, 8, 6)$, empirical
samples $\xi_i^{(k)} \in [0, 1]$ (with $\xi_i^{(0)} = 0$), and inner accuracy
$\varepsilon_i = 10^{-3}$, **every** hypothesis of Proposition 12
(`isStronglyMonotoneOperatorOn_lagrangianPseudoGrad`) and Theorem 13
(`avg_expected_sq_dist_inv_sqrt_le`, `exists_bigO_bound_avg_expected_sq_dist`) holds
jointly, yielding a unique Lagrangian DRNE `xStar` and explicit $\mathcal{O}(1/\sqrt{T} + \epsilon)$
ergodic convergence of Algorithm 1. -/
theorem cournot_table1_case1_scen1_joint_nonvacuity :
    let X : Fin 5 → Set (DecisionVec 1) :=
      fun _ ↦ {x : DecisionVec 1 | 0 ≤ x 0 ∧ x 0 ≤ 10}
    let Ξ : Fin 5 → Set (UncertaintyVec 1) :=
      fun _ ↦ {ξ : UncertaintyVec 1 | -5 ≤ ξ 0 ∧ ξ 0 ≤ 5}
    let f := cournotCost (N := 5) 20 (fun i : Fin 5 ↦ (i : ℝ) + 1)
    let ξSample : ∀ i : Fin 5, Fin (table1SampleCounts i) → UncertaintyVec 1 :=
      fun _ _ ↦ 0
    let lam := table1Lam 0 0
    let ε : Fin 5 → ℝ := fun _ ↦ 1 / 1000
    let μBar : ℝ := 1 - Real.sqrt 5 * muXi (fun _ : Fin 5 ↦ 1) (fun _ : Fin 5 ↦ 1) lam
    ∃ (hX : IsStandingStrategySet X) (xStar : JointDecision 5 1) (D U : ℝ),
      0 < μBar ∧
      0 ≤ D ∧
      0 ≤ U ∧
      (0 : JointDecision 5 1) ∈ jointStrategySet X ∧
      IsLagrangianDRNE X f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam xStar ∧
      GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
        (lagrangianPseudoGrad f Ξ ξSample lam) ∧
      IsApproxInnerMaximizer X f Ξ lam ε (innerMaxMap f Ξ lam) ∧
      (∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ D) ∧
      (∀ x ∈ jointStrategySet X, ∀ i : Fin 5, ∀ ξ ∈ Ξ i,
        ‖gradient (fun y : DecisionVec 1 ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ U) ∧
      (∀ T : ℕ, 0 < T →
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖algoIterates X hX f (fun _ ↦ (Real.sqrt T)⁻¹)
            (innerMaxMap f Ξ lam) 0 ω (t + 1) - xStar‖ ^ 2
            ∂(trajectoryMeasure ξSample) ≤
          D ^ 2 / (T : ℝ)
            + (D ^ 2 + (5 : ℝ) * U ^ 2) / (2 * μBar * Real.sqrt T)
            + D * (∑ i : Fin 5, (1 : ℝ) * ε i) / μBar) := by
  intro X Ξ f ξSample lam ε μBar
  have hX_closed : ∀ i : Fin 5, IsClosed (X i) := fun _ ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0) continuous_const)
  have hX_conv : ∀ i : Fin 5, Convex ℝ (X i) := fun _ u hu v hv a b ha hb hab ↦ by
    simp only [X, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    constructor <;> nlinarith
  have hX_ne : ∀ i : Fin 5, (X i).Nonempty := fun _ ↦ ⟨0, by simp [X]⟩
  have hX : IsStandingStrategySet X := fun i ↦ ⟨hX_closed i, hX_conv i, hX_ne i⟩
  have hΞ_closed : ∀ i : Fin 5, IsClosed (Ξ i) := fun _ ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0) continuous_const)
  have hΞ_conv : ∀ i : Fin 5, Convex ℝ (Ξ i) := fun _ u hu v hv a b ha hb hab ↦ by
    simp only [Ξ, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    constructor <;> nlinarith
  have hΞ_ne : ∀ i : Fin 5, (Ξ i).Nonempty := fun _ ↦ ⟨0, by simp [Ξ]⟩
  have hK : ∀ i : Fin 5, 0 < table1SampleCounts i := by
    intro i; fin_cases i <;> decide
  have hlam : ∀ i : Fin 5, 0 < lam i := fun i ↦
    inv_pos.mpr (table1Rho_pos 0 0 i)
  have hf_conc : ∀ i z', ConcaveOn ℝ (Ξ i) (f i z') := fun i z' ↦
    concaveOn_cournotCost _ _ i (hΞ_conv i) z'
  have hf_diff : ∀ i z', Differentiable ℝ (f i z') := fun i z' ↦
    differentiable_cournotCost _ _ i z'
  have hf_conv_x : ∀ i z' ξ, ξ ∈ Ξ i →
      ConvexOn ℝ (X i) (fun y ↦ f i (updateDecision z' i y) ξ) := fun i z' ξ _ ↦
    convexOn_cournotCost_own _ _ i (hX_conv i) z' ξ
  have hLipXi : IsCrossGradientLipschitz X f Ξ (fun _ ↦ 1) :=
    isCrossGradientLipschitz_cournotCost _ _ X Ξ
  have hLipX : IsOwnGradLipschitzInUncertainty X f Ξ (fun _ ↦ 1) :=
    isOwnGradLipschitzInUncertainty_cournotCost _ _ X Ξ
  have hMono : IsNominalStrongMonotone X f Ξ 1 :=
    isNominalStrongMonotone_cournotCost _ _ X Ξ
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) μBar
      (lagrangianPseudoGrad f Ξ ξSample lam) := by
    simpa [μBar] using isStronglyMonotoneOperatorOn_lagrangianPseudoGrad hK hΞ_ne hΞ_closed
      hΞ_conv hlam (fun _ ↦ zero_le_one) (fun i z _ ↦ hf_conc i z)
      (fun i z _ ↦ hf_diff i z) hLipXi hLipX hMono
  have hgrad_xi_cont : ∀ i z' ξ, ContinuousAt (fun w ↦ gradient (f i w) ξ) z' := by
    intro i z' ξ
    have heq : (fun w : JointDecision 5 1 ↦ gradient (f i w) ξ) = fun w ↦ w i :=
      funext fun w ↦ gradient_cournotCost_xi _ _ i w ξ
    rw [heq]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ DecisionVec 1) i).continuousAt
  have hgrad_own_cont : ∀ i : Fin 5, Continuous
      (fun p : JointDecision 5 1 × UncertaintyVec 1 ↦
        gradient (fun y : DecisionVec 1 ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)) := by
    intro i
    have heq : (fun p : JointDecision 5 1 × UncertaintyVec 1 ↦
        gradient (fun y : DecisionVec 1 ↦ f i (updateDecision p.1 i y) p.2) (p.1 i)) =
        fun p ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          p.1 i 0 + (∑ j : Fin 5, p.1 j 0) - 20 + ((i : ℝ) + 1) + p.2 0 :=
      funext fun p ↦ gradient_cournotCost_own _ _ i p.1 p.2
    rw [heq]
    refine continuous_toLp2.comp (continuous_pi fun _ ↦ ?_)
    fun_prop
  -- Lipschitz continuity of `lagrangianPseudoGrad` on `jointStrategySet X`
  have hLipFK : ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X,
      ‖lagrangianPseudoGrad f Ξ ξSample lam x - lagrangianPseudoGrad f Ξ ξSample lam y‖ ≤
        (16 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hcomp : ∀ i : Fin 5,
        ‖lagrangianPseudoGrad f Ξ ξSample lam x i -
          lagrangianPseudoGrad f Ξ ξSample lam y i‖ ≤
        (1 + (1 / (2 * lam i))) * ‖x - y‖ + ∑ j : Fin 5, ‖x j - y j‖ := by
      intro i
      rw [lagrangianPseudoGrad_apply, lagrangianPseudoGrad_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hsum_le :
          ‖∑ k : Fin (table1SampleCounts i),
              gradient (fun w ↦ f i (updateDecision x i w)
                (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) -
            ∑ k : Fin (table1SampleCounts i),
              gradient (fun w ↦ f i (updateDecision y i w)
                (innerMaxMap f Ξ lam i y (ξSample i k))) (y i)‖ ≤
          ∑ k : Fin (table1SampleCounts i),
            ((1 + (1 / (2 * lam i))) * ‖x - y‖ + ∑ j : Fin 5, ‖x j - y j‖) := by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [gradient_cournotCost_own, gradient_cournotCost_own]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        have hM : ‖innerMaxMap f Ξ lam i x (ξSample i k) -
            innerMaxMap f Ξ lam i y (ξSample i k)‖ ≤ (1 / (2 * lam i)) * ‖x - y‖ :=
          norm_innerMaxMap_sub_le (hΞ_ne i) (hΞ_closed i) (hΞ_conv i) (hlam i)
            (fun z _ ↦ hf_conc i z) (fun z _ ↦ hf_diff i z) hLipXi hx hy (ξSample i k)
        have hM0 : |innerMaxMap f Ξ lam i x (ξSample i k) 0 -
            innerMaxMap f Ξ lam i y (ξSample i k) 0| ≤ (1 / (2 * lam i)) * ‖x - y‖ := by
          have h0 : |innerMaxMap f Ξ lam i x (ξSample i k) 0 -
              innerMaxMap f Ξ lam i y (ξSample i k) 0| ≤
              ‖innerMaxMap f Ξ lam i x (ξSample i k) -
                innerMaxMap f Ξ lam i y (ξSample i k)‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, le_rfl]
          exact h0.trans hM
        have hxi0 : |x i 0 - y i 0| ≤ ‖x - y‖ := by
          have h1 : |x i 0 - y i 0| = ‖x i - y i‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
          exact h1 ▸ PiLp.norm_apply_le (x - y) i
        have hsum_abs : |∑ j : Fin 5, x j 0 - ∑ j : Fin 5, y j 0| ≤
            ∑ j : Fin 5, ‖x j - y j‖ := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, le_rfl]
        have hdiff_eq :
            (x i 0 + (∑ j : Fin 5, x j 0) - 20 + ((i : ℝ) + 1) +
              innerMaxMap f Ξ lam i x (ξSample i k) 0) -
            (y i 0 + (∑ j : Fin 5, y j 0) - 20 + ((i : ℝ) + 1) +
              innerMaxMap f Ξ lam i y (ξSample i k) 0) =
            (x i 0 - y i 0) + (∑ j : Fin 5, x j 0 - ∑ j : Fin 5, y j 0) +
              (innerMaxMap f Ξ lam i x (ξSample i k) 0 -
                innerMaxMap f Ξ lam i y (ξSample i k) 0) := by
          ring
        rw [hdiff_eq]
        calc |(x i 0 - y i 0) + (∑ j : Fin 5, x j 0 - ∑ j : Fin 5, y j 0) +
                (innerMaxMap f Ξ lam i x (ξSample i k) 0 -
                  innerMaxMap f Ξ lam i y (ξSample i k) 0)|
            ≤ |(x i 0 - y i 0) + (∑ j : Fin 5, x j 0 - ∑ j : Fin 5, y j 0)| +
                |innerMaxMap f Ξ lam i x (ξSample i k) 0 -
                  innerMaxMap f Ξ lam i y (ξSample i k) 0| := abs_add_le _ _
          _ ≤ |x i 0 - y i 0| + |∑ j : Fin 5, x j 0 - ∑ j : Fin 5, y j 0| +
                |innerMaxMap f Ξ lam i x (ξSample i k) 0 -
                  innerMaxMap f Ξ lam i y (ξSample i k) 0| := by
              linarith [abs_add_le (x i 0 - y i 0) (∑ j : Fin 5, x j 0 - ∑ j : Fin 5, y j 0)]
          _ ≤ ‖x - y‖ + ∑ j : Fin 5, ‖x j - y j‖ + (1 / (2 * lam i)) * ‖x - y‖ := by
              linarith
          _ = (1 + 1 / (2 * lam i)) * ‖x - y‖ + ∑ j : Fin 5, ‖x j - y j‖ := by ring
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      have hK_pos : (0 : ℝ) < table1SampleCounts i := Nat.cast_pos.mpr (hK i)
      calc (table1SampleCounts i : ℝ)⁻¹ *
              ‖∑ k : Fin (table1SampleCounts i),
                  gradient (fun w ↦ f i (updateDecision x i w)
                    (innerMaxMap f Ξ lam i x (ξSample i k))) (x i) -
                ∑ k : Fin (table1SampleCounts i),
                  gradient (fun w ↦ f i (updateDecision y i w)
                    (innerMaxMap f Ξ lam i y (ξSample i k))) (y i)‖
          ≤ (table1SampleCounts i : ℝ)⁻¹ *
              ((table1SampleCounts i : ℝ) *
                ((1 + 1 / (2 * lam i)) * ‖x - y‖ + ∑ j : Fin 5, ‖x j - y j‖)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK_pos.le)
        _ = (1 + 1 / (2 * lam i)) * ‖x - y‖ + ∑ j : Fin 5, ‖x j - y j‖ := by
            field_simp [hK_pos.ne']
    have hlam_bound : ∀ i : Fin 5, 1 + 1 / (2 * lam i) ≤ 2 := by
      intro i
      fin_cases i <;> simp [lam, table1Lam, table1Rho] <;> norm_num
    have hcomp_bound : ∀ i : Fin 5,
        ‖lagrangianPseudoGrad f Ξ ξSample lam x i -
          lagrangianPseudoGrad f Ξ ξSample lam y i‖ ≤ 7 * ‖x - y‖ := by
      intro i
      have h1 := (hcomp i).trans (add_le_add
        (mul_le_mul_of_nonneg_right (hlam_bound i) (norm_nonneg _))
        (Finset.sum_le_sum fun j _ ↦ PiLp.norm_apply_le (x - y) j))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at h1
      linarith
    have hsq :
        ‖lagrangianPseudoGrad f Ξ ξSample lam x -
          lagrangianPseudoGrad f Ξ ξSample lam y‖ ^ 2 ≤ (16 * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin 5,
              ‖lagrangianPseudoGrad f Ξ ξSample lam x i -
                lagrangianPseudoGrad f Ξ ξSample lam y i‖ ^ 2
          ≤ ∑ _ : Fin 5, (7 * ‖x - y‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp_bound i) 2
        _ = 5 * (7 * ‖x - y‖) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
        _ ≤ (16 * ‖x - y‖) ^ 2 := by
            nlinarith [sq_nonneg ‖x - y‖]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hμ_pos : 0 < μBar := strongMonoModulus_table1_case1_scen1_pos
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isLagrangianDRNE (gx := cournotJointGrad 20
      (fun i : Fin 5 ↦ (i : ℝ) + 1)) hK hX_ne hX_closed hX_conv hΞ_ne hΞ_closed hΞ_conv hlam
    (fun _ ↦ zero_le_one) hf_conc hf_diff hf_conv_x
    (fun i z' k ↦ hgrad_xi_cont i z' _)
    (fun i z' k ↦ Eventually.of_forall fun p ↦ hasGradientAt_cournotCost_joint _ _ i p.1 p.2)
    (fun i z' k ↦ (continuous_cournotJointGrad _ _ i).continuousAt)
    hLipXi hLipX hMono hμ_pos hLipFK
  have hx0_mem : (0 : JointDecision 5 1) ∈ jointStrategySet X := by
    rw [mem_jointStrategySet_iff]
    intro i
    simp [X]
  have hdiam : ∀ x ∈ jointStrategySet X, ‖x - xStar‖ ≤ 100 := by
    intro x hx
    have hnorm_bound : ∀ z ∈ jointStrategySet X, ‖z‖ ≤ 50 := by
      intro z hz
      rw [mem_jointStrategySet_iff] at hz
      have hsq : ‖z‖ ^ 2 ≤ 50 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ i : Fin 5, ‖z i‖ ^ 2 ≤ ∑ _ : Fin 5, (10 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
              simp only [Real.norm_eq_abs, sq_abs]
              have hzi := hz i
              simp only [X, Set.mem_ofPred_eq] at hzi
              nlinarith [hzi.1, hzi.2]
          _ = 5 * (10 : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
          _ ≤ 50 ^ 2 := by norm_num
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    calc ‖x - xStar‖ ≤ ‖x‖ + ‖xStar‖ := norm_sub_le x xStar
      _ ≤ 50 + 50 := add_le_add (hnorm_bound x hx) (hnorm_bound xStar hxStar.1)
      _ = 100 := by norm_num
  have hgrad_bdd : ∀ x ∈ jointStrategySet X, ∀ i : Fin 5, ∀ ξ ∈ Ξ i,
      ‖gradient (fun y : DecisionVec 1 ↦ f i (updateDecision x i y) ξ) (x i)‖ ≤ 100 := by
    intro x hx i ξ hξ
    rw [mem_jointStrategySet_iff] at hx
    rw [gradient_cournotCost_own, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hxi := hx i
    simp only [X, Set.mem_ofPred_eq] at hxi
    simp only [Ξ, Set.mem_ofPred_eq] at hξ
    have hsum_le : 0 ≤ ∑ j : Fin 5, x j 0 ∧ ∑ j : Fin 5, x j 0 ≤ 50 := by
      constructor
      · exact Finset.sum_nonneg fun j _ ↦ (hx j).1
      · calc ∑ j : Fin 5, x j 0 ≤ ∑ _ : Fin 5, (10 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ (hx j).2
          _ = 50 := by simp; norm_num
    have hi_le : (i : ℝ) ≤ 4 := by
      have hi : i.val < 5 := i.isLt
      exact_mod_cast Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_of_lt_succ (by omega)))
    rw [abs_le]
    constructor <;> linarith [hxi.1, hxi.2, hξ.1, hξ.2, hsum_le.1, hsum_le.2, hi_le]
  have happrox : IsApproxInnerMaximizer X f Ξ lam ε (innerMaxMap f Ξ lam) :=
    isApproxInnerMaximizer_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hlam (fun _ ↦ by norm_num [ε])
      hf_conc hf_diff (fun i ξ ↦ by
        have heq : (fun x : JointDecision 5 1 ↦ gradient (f i x) ξ) = fun x ↦ x i :=
          funext fun x ↦ gradient_cournotCost_xi _ _ i x ξ
        rw [heq]
        exact PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ DecisionVec 1) i)
  refine ⟨hX, xStar, 100, 100, hμ_pos, by norm_num, by norm_num, hx0_mem, hxStar, hstrong,
    happrox, hdiam, hgrad_bdd, fun T hT ↦ ?_⟩
  exact avg_expected_sq_dist_inv_sqrt_le hX hK hx0_mem hxStar hΞ_ne hΞ_closed hΞ_conv
    hlam hf_conc hf_diff hf_conv_x
    (fun i z' ξ ↦ hgrad_xi_cont i z' ξ)
    (fun i z' k ↦ Eventually.of_forall fun p ↦ hasGradientAt_cournotCost_joint _ _ i p.1 p.2)
    (fun i z' k ↦ (continuous_cournotJointGrad _ _ i).continuousAt)
    hLipX (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num [ε])
    happrox (fun i ↦ (hgrad_own_cont i).measurable) hstrong hμ_pos hdiam hgrad_bdd hT

end Table1Instantiation

end Papers.arxiv_2511_14048
