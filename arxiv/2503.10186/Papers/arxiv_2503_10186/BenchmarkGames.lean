module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10186.SpectralConvergence

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmark Network Games and Threshold Counterexamples

This module formalizes the three network polymatrix game families analyzed in Section 4 of
`arXiv:2503.10186v2` (Network Shapley, Network Sato, and Conflict Network games), computes their
intensities of identical interests $\delta_I$, and provides executable Lean counterexamples at
strict interior random-graph parameters to the omission of the intensity factor $\delta_I$ in the
literal inequalities $T_k(N) > \rho^{ER}$ and $T_k(N) > \rho^{SB}$ of Theorems 1 and 2
(`convergence.tex`, lines 116 and 127).

## Main declarations

- **Network Shapley Game (`experiments.tex`, lines 18–23)**:
  `Papers.arxiv_2503_10186.shapleyMatrixA`, `Papers.arxiv_2503_10186.shapleyMatrixB`,
  `Papers.arxiv_2503_10186.networkShapleyGame`,
  `Papers.arxiv_2503_10186.isBimatrixNetworkGame_networkShapleyGame`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_networkShapleyGame_le`.
- **Network Sato Game (`experiments.tex`, lines 25–32)**:
  `Papers.arxiv_2503_10186.satoMatrixA`, `Papers.arxiv_2503_10186.satoMatrixB`,
  `Papers.arxiv_2503_10186.networkSatoGame`,
  `Papers.arxiv_2503_10186.isBimatrixNetworkGame_networkSatoGame`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_networkSatoGame`,
  `Papers.arxiv_2503_10186.intensityOfIdenticalInterests_networkSatoGame_benchmark`.
- **Conflict Network Game (`experiments.tex`, lines 34–36)**:
  `Papers.arxiv_2503_10186.IsConflictNetworkGame`,
  `Papers.arxiv_2503_10186.conflictNetworkGameWitness`,
  `Papers.arxiv_2503_10186.isConflictNetworkGame_conflictNetworkGameWitness`,
  `Papers.arxiv_2503_10186.not_isBimatrixNetworkGame_conflictNetworkGameWitness`.
- **Executable Interior Counterexamples for Theorems 1 and 2 (`convergence.tex`, lines 114–134)**:
  `Papers.arxiv_2503_10186.erCounterexampleGame`,
  `Papers.arxiv_2503_10186.erCounterexampleProb`,
  `Papers.arxiv_2503_10186.sbmCounterexampleIntraProb`,
  `Papers.arxiv_2503_10186.erSpectralRadiusBound_counterexample_lt_four`,
  `Papers.arxiv_2503_10186.sbmSpectralRadiusBound_counterexample_lt_four`,
  `Papers.arxiv_2503_10186.exists_two_isQRE_erCounterexampleGame_top`,
  `Papers.arxiv_2503_10186.not_existsUnique_isQRE_er_without_intensity_factor`,
  `Papers.arxiv_2503_10186.not_existsUnique_isQRE_sbm_without_intensity_factor`.

## Source correspondence

- `tex_files/experiments.tex`:
  - Network Shapley game (lines 18–23): `shapleyMatrixA`, `shapleyMatrixB`, `networkShapleyGame`,
    `isBimatrixNetworkGame_networkShapleyGame`,
    `intensityOfIdenticalInterests_networkShapleyGame_le`.
  - Network Sato game (lines 25–32): `satoMatrixA`, `satoMatrixB`, `networkSatoGame`,
    `isBimatrixNetworkGame_networkSatoGame`, `intensityOfIdenticalInterests_networkSatoGame`,
    `intensityOfIdenticalInterests_networkSatoGame_benchmark`.
  - Conflict Network game (lines 34–36): `IsConflictNetworkGame`, `conflictNetworkGameWitness`,
    `isConflictNetworkGame_conflictNetworkGameWitness`,
    `not_isBimatrixNetworkGame_conflictNetworkGameWitness`.
- `tex_files/convergence.tex` (`\label{thm::er-convergence}`, lines 71, 76–77, and 114–134):
  `erCounterexampleGame`, `erCounterexampleProb`, `sbmCounterexampleIntraProb`,
  `erSpectralRadiusBound_counterexample_lt_four`,
  `sbmSpectralRadiusBound_counterexample_lt_four`,
  `exists_two_isQRE_erCounterexampleGame_top`, `not_existsUnique_isQRE_er_without_intensity_factor`,
  `not_existsUnique_isQRE_sbm_without_intensity_factor`.

## Formalization notes

See `Papers/arxiv_2503_10186/README.md` (`## Formalization Notes`, Entry 1): compiled Theorems 1
and 2 in `convergence.tex` (lines 116 and 127) state the exploration-rate thresholds
$T_k(N) > \rho^{ER}$ and $T_k(N) > \rho^{SB}$ without the intensity factor $\delta_I$ from Lemma 1
($T_k > \delta_I \cdot \rho(G)$, line 37). `not_existsUnique_isQRE_er_without_intensity_factor` and
`not_existsUnique_isQRE_sbm_without_intensity_factor` formally disprove those literal statements at
strict interior random-graph parameters $p = 3/4 \in (0, 1)$ and $N = 2$, $C = 2$,
$p_c = 1/2 \in (0, 1)$, $q = 3/4 \in (0, 1)$ (matching `convergence.tex`, lines 71 and 76–77) on a
2-agent symmetric coordination game with $A = B = 100 I_2$, $\epsilon = 1/2$, and
$T_0 = T_1 = 4 > \rho^{ER} = \rho^{SB}$, where the probability of a unique QRE is at most
$1/4 < 1 - \epsilon = 1/2$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_10186

/-! ### 1. Section 4 Benchmark Game Models -/

section BenchmarkGameModels

private lemma l2_opNorm_le_sqrt_sum_sq {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    ‖M‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) * ‖x‖
  have hcoord : ∀ i : m,
      ((M.toEuclideanLin x).ofLp i) ^ 2 ≤
        (∑ j : n, M i j ^ 2) * ∑ j : n, (x.ofLp j) ^ 2 := by
    intro i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ M i j) (fun j ↦ x.ofLp j)
  have hsum :
      ∑ i : m, ((M.toEuclideanLin x).ofLp i) ^ 2 ≤
        (∑ i : m, ∑ j : n, M i j ^ 2) * ∑ j : n, (x.ofLp j) ^ 2 := by
    calc ∑ i : m, ((M.toEuclideanLin x).ofLp i) ^ 2
        ≤ ∑ i : m, (∑ j : n, M i j ^ 2) * ∑ j : n, (x.ofLp j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : m, ∑ j : n, M i j ^ 2) * ∑ j : n, (x.ofLp j) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  have hsqrt_sq :
      Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (∑ i : m, ∑ j : n, M i j ^ 2) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, hsqrt_sq, EuclideanSpace.real_norm_sq_eq]
    exact hsum
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Row-player $3 \times 3$ payoff matrix $A(\beta)$ of the Network Shapley game
(`experiments.tex`, lines 18–23). -/
def shapleyMatrixA (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then β
    else 0

/-- Column-player $3 \times 3$ payoff matrix $B(\beta)$ of the Network Shapley game
(`experiments.tex`, lines 18–23). -/
def shapleyMatrixB (β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then -β
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else 0

/-- Network Shapley polymatrix game on `g : SimpleGraph V` with edge orientation `orient`. -/
noncomputable def networkShapleyGame {V : Type*} (g : SimpleGraph V) (orient : V → V → Prop)
    (β : ℝ) : NetworkPolymatrixGame V (fun _ ↦ Fin 3) where
  graph := g
  payoff k l := by
    classical
    exact if orient k l then shapleyMatrixA β else shapleyMatrixB β

/-- Whenever `orient` assigns opposite directions to each undirected edge of `g`,
`networkShapleyGame g orient β` satisfies Assumption 1 (`IsBimatrixNetworkGame`). -/
theorem isBimatrixNetworkGame_networkShapleyGame {V : Type*} (g : SimpleGraph V)
    (orient : V → V → Prop) (horient : ∀ k l : V, g.Adj k l → (orient k l ↔ ¬ orient l k))
    (β : ℝ) :
    IsBimatrixNetworkGame (networkShapleyGame g orient β)
      (shapleyMatrixA β) (shapleyMatrixB β) := by
  classical
  intro k l hadj
  dsimp only [networkShapleyGame]
  by_cases ho : orient k l
  · have hno : ¬ orient l k := (horient k l hadj).mp ho
    exact Or.inl ⟨by simp [ho], by simp [hno]⟩
  · have hlo : orient l k := Classical.not_not.mp (mt (horient k l hadj).mpr ho)
    exact Or.inr ⟨by simp [ho], by simp [hlo]⟩

/-- Upper bound on the intensity of identical interests of the Network Shapley game:
$\delta_I \le \sqrt{3\bigl((1 - \beta)^2 + (\beta + 1)^2\bigr)}$. -/
theorem intensityOfIdenticalInterests_networkShapleyGame_le {V : Type*} [Fintype V]
    (g : SimpleGraph V) (orient : V → V → Prop)
    (horient : ∀ k l : V, g.Adj k l → (orient k l ↔ ¬ orient l k)) (β : ℝ) :
    intensityOfIdenticalInterests (networkShapleyGame g orient β) ≤
      Real.sqrt (3 * ((1 - β) ^ 2 + (β + 1) ^ 2)) := by
  refine (intensityOfIdenticalInterests_le_of_isBimatrixNetworkGame
    (isBimatrixNetworkGame_networkShapleyGame g orient horient β)).trans ?_
  refine (l2_opNorm_le_sqrt_sum_sq (shapleyMatrixA β + (shapleyMatrixB β)ᵀ)).trans
    (Real.sqrt_le_sqrt ?_)
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.transpose_apply, shapleyMatrixA,
    shapleyMatrixB, Matrix.of_apply]
  norm_num
  ring_nf
  exact le_rfl

/-- Row-player $3 \times 3$ payoff matrix $A(\epsilon_X)$ of the Network Sato game
(`experiments.tex`, lines 25–31). -/
def satoMatrixA (epsX : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then epsX
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1
    else 1

/-- Column-player $3 \times 3$ payoff matrix $B(\epsilon_Y)$ of the Network Sato game
(`experiments.tex`, lines 25–31). -/
def satoMatrixB (epsY : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then epsY
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1
    else 1

/-- Network Sato polymatrix game on `g : SimpleGraph V` with edge orientation `orient`. -/
noncomputable def networkSatoGame {V : Type*} (g : SimpleGraph V) (orient : V → V → Prop)
    (epsX epsY : ℝ) : NetworkPolymatrixGame V (fun _ ↦ Fin 3) where
  graph := g
  payoff k l := by
    classical
    exact if orient k l then satoMatrixA epsX else satoMatrixB epsY

/-- Whenever `orient` assigns opposite directions to each undirected edge of `g`,
`networkSatoGame g orient epsX epsY` satisfies Assumption 1 (`IsBimatrixNetworkGame`). -/
theorem isBimatrixNetworkGame_networkSatoGame {V : Type*} (g : SimpleGraph V)
    (orient : V → V → Prop) (horient : ∀ k l : V, g.Adj k l → (orient k l ↔ ¬ orient l k))
    (epsX epsY : ℝ) :
    IsBimatrixNetworkGame (networkSatoGame g orient epsX epsY)
      (satoMatrixA epsX) (satoMatrixB epsY) := by
  classical
  intro k l hadj
  dsimp only [networkSatoGame]
  by_cases ho : orient k l
  · have hno : ¬ orient l k := (horient k l hadj).mp ho
    exact Or.inl ⟨by simp [ho], by simp [hno]⟩
  · have hlo : orient l k := Classical.not_not.mp (mt (horient k l hadj).mpr ho)
    exact Or.inr ⟨by simp [ho], by simp [hlo]⟩

/-- Exact matrix identity $A(\epsilon_X) + B(\epsilon_Y)^\top = (\epsilon_X + \epsilon_Y) I_3$
for the Network Sato game. -/
theorem satoMatrix_add_transpose (epsX epsY : ℝ) :
    satoMatrixA epsX + (satoMatrixB epsY)ᵀ = (epsX + epsY) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, satoMatrixA, satoMatrixB, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, mul_zero]
    fin_cases i
    · fin_cases j
      · contradiction
      · norm_num
      · norm_num
    · fin_cases j
      · norm_num
      · contradiction
      · norm_num
    · fin_cases j
      · norm_num
      · norm_num
      · contradiction

/-- Exact intensity of identical interests of the Network Sato game on any graph with at least one
edge: $\delta_I = |\epsilon_X + \epsilon_Y|$. -/
theorem intensityOfIdenticalInterests_networkSatoGame {V : Type*} [Fintype V]
    (g : SimpleGraph V) (orient : V → V → Prop)
    (horient : ∀ k l : V, g.Adj k l → (orient k l ↔ ¬ orient l k))
    (hedge : ∃ k l : V, g.Adj k l) (epsX epsY : ℝ) :
    intensityOfIdenticalInterests (networkSatoGame g orient epsX epsY) = |epsX + epsY| := by
  have hbim := isBimatrixNetworkGame_networkSatoGame g orient horient epsX epsY
  rw [intensityOfIdenticalInterests_eq_of_isBimatrixNetworkGame hbim hedge,
    satoMatrix_add_transpose, norm_smul, Real.norm_eq_abs, norm_one, mul_one]

/-- Benchmark parameter specialization (`experiments.tex`, line 32): for $\epsilon_X = 0.5$ and
$\epsilon_Y = -0.3$, the Network Sato game has $\delta_I = 0.2$. -/
theorem intensityOfIdenticalInterests_networkSatoGame_benchmark {V : Type*} [Fintype V]
    (g : SimpleGraph V) (orient : V → V → Prop)
    (horient : ∀ k l : V, g.Adj k l → (orient k l ↔ ¬ orient l k))
    (hedge : ∃ k l : V, g.Adj k l) :
    intensityOfIdenticalInterests (networkSatoGame g orient (0.5 : ℝ) (-0.3 : ℝ)) = 0.2 := by
  rw [intensityOfIdenticalInterests_networkSatoGame g orient horient hedge]
  norm_num

/-- **Conflict Network Game** (`experiments.tex`, lines 34–36): each agent $k$ has a valuation
$v_k > 0$, each edge $(k, l)$ has contest success matrices $(P^{kl}, P^{lk})$ with
$(P^{kl})_{ij} + (P^{lk})_{ji} = 1$, and $(A^{kl})_{ij} = v_k (P^{kl})_{ij} - c^{kl}_i$. -/
def IsConflictNetworkGame {V : Type*} {Act : V → Type*} (G : NetworkPolymatrixGame V Act) : Prop :=
  ∃ (v : V → ℝ) (P : ∀ k l : V, Matrix (Act k) (Act l) ℝ) (c : ∀ k _l : V, Act k → ℝ),
    (∀ k, 0 < v k) ∧
    (∀ k l, G.graph.Adj k l → ∀ i j, P k l i j + P l k j i = 1) ∧
    (∀ k l, G.graph.Adj k l → ∀ i j, G.payoff k l i j = v k * P k l i j - c k l i)

/-- Three-agent Conflict Network game witness on `⊤ : SimpleGraph (Fin 3)` with heterogeneous
valuations $v = (1, 2, 3)$ and fair contest matrices $P^{kl}_{ij} = 1/2$. -/
noncomputable def conflictNetworkGameWitness : NetworkPolymatrixGame (Fin 3) (fun _ ↦ Fin 2) where
  graph := ⊤
  payoff k _ :=
    let vk : ℝ := if k = 0 then 1 else if k = 1 then 2 else 3
    Matrix.of fun _ _ : Fin 2 ↦ vk * (1 / 2 : ℝ)

/-- `conflictNetworkGameWitness` is a valid Conflict Network game. -/
theorem isConflictNetworkGame_conflictNetworkGameWitness :
    IsConflictNetworkGame conflictNetworkGameWitness := by
  refine ⟨fun k ↦ if k = 0 then 1 else if k = 1 then 2 else 3,
    fun _ _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ),
    fun _ _ _ ↦ 0,
    fun k ↦ ?_,
    fun _ _ _ _ _ ↦ ?_,
    fun k l _ i j ↦ by simp [conflictNetworkGameWitness]⟩
  · fin_cases k
    · norm_num
    · norm_num
    · norm_num
  · simp only [Matrix.of_apply]
    norm_num

/-- `conflictNetworkGameWitness` does not satisfy Assumption 1 (`IsBimatrixNetworkGame`),
confirming that Conflict Network games strictly extend the uniform bimatrix setting. -/
theorem not_isBimatrixNetworkGame_conflictNetworkGameWitness (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ IsBimatrixNetworkGame conflictNetworkGameWitness A B := by
  intro hbim
  have hadj01 : conflictNetworkGameWitness.graph.Adj 0 1 := by
    change (⊤ : SimpleGraph (Fin 3)).Adj 0 1
    decide
  have hadj10 : conflictNetworkGameWitness.graph.Adj 1 0 := hadj01.symm
  have hadj20 : conflictNetworkGameWitness.graph.Adj 2 0 := by
    change (⊤ : SimpleGraph (Fin 3)).Adj 2 0
    decide
  have hval0 : conflictNetworkGameWitness.payoff 0 1 0 0 = 1 / 2 := by
    simp [conflictNetworkGameWitness]
  have hval1 : conflictNetworkGameWitness.payoff 1 0 0 0 = 1 := by
    simp [conflictNetworkGameWitness]
  have hval2 : conflictNetworkGameWitness.payoff 2 0 0 0 = 3 / 2 := by
    simp only [conflictNetworkGameWitness, Matrix.of_apply]
    norm_num
  have h0 : (1 / 2 : ℝ) = A 0 0 ∨ (1 / 2 : ℝ) = B 0 0 := by
    rcases hbim 0 1 hadj01 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hval0.symm.trans (congrFun (congrFun h 0) 0))
    · exact Or.inr (hval0.symm.trans (congrFun (congrFun h 0) 0))
  have h1 : (1 : ℝ) = A 0 0 ∨ (1 : ℝ) = B 0 0 := by
    rcases hbim 1 0 hadj10 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hval1.symm.trans (congrFun (congrFun h 0) 0))
    · exact Or.inr (hval1.symm.trans (congrFun (congrFun h 0) 0))
  have h2 : (3 / 2 : ℝ) = A 0 0 ∨ (3 / 2 : ℝ) = B 0 0 := by
    rcases hbim 2 0 hadj20 with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hval2.symm.trans (congrFun (congrFun h 0) 0))
    · exact Or.inr (hval2.symm.trans (congrFun (congrFun h 0) 0))
  rcases h0 with h0A | h0B
  · rcases h1 with h1A | h1B
    · linarith
    · rcases h2 with h2A | h2B
      · linarith
      · linarith
  · rcases h1 with h1A | h1B
    · rcases h2 with h2A | h2B
      · linarith
      · linarith
    · linarith

end BenchmarkGameModels

/-! ### 2. Executable Counterexamples for Theorems 1 and 2 (`convergence.tex` lines 116 & 127) -/

section ThresholdCounterexamples

/-- Two-agent, two-action symmetric coordination network game with $A = B = 100 I_2$
($\delta_I = \|A + B^\top\|_2 = 200$) on an arbitrary simple graph `g : SimpleGraph (Fin 2)`. -/
def erCounterexampleGame (g : SimpleGraph (Fin 2)) :
    NetworkPolymatrixGame (Fin 2) (fun _ ↦ Fin 2) where
  graph := g
  payoff _ _ := (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- `erCounterexampleGame g` satisfies Assumption 1 with $A = B = 100 I_2$. -/
theorem isBimatrixNetworkGame_erCounterexampleGame (g : SimpleGraph (Fin 2)) :
    IsBimatrixNetworkGame (erCounterexampleGame g)
      ((100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  exact fun _ _ _ ↦ Or.inl ⟨rfl, rfl⟩

/-- Strict interior Erdős–Rényi edge probability $p = 3/4 \in (0, 1)$ (`convergence.tex`, line 71)
and inter-community SBM probability $q = 3/4 \in (0, 1)$ (`convergence.tex`, line 77). -/
noncomputable def erCounterexampleProb : unitInterval :=
  ⟨3 / 4, by norm_num, by norm_num⟩

/-- Real coercion of `erCounterexampleProb`. -/
@[simp]
theorem coe_erCounterexampleProb : (erCounterexampleProb : ℝ) = 3 / 4 := by
  rfl

/-- Strict interior Stochastic Block Model intra-community edge probability $p_c = 1/2 \in (0, 1)$
(`convergence.tex`, line 76). -/
noncomputable def sbmCounterexampleIntraProb : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Real coercion of `sbmCounterexampleIntraProb`. -/
@[simp]
theorem coe_sbmCounterexampleIntraProb : (sbmCounterexampleIntraProb : ℝ) = 1 / 2 := by
  rfl

/-- For $N = 2$, $p = 3/4 \in (0, 1)$, and $\epsilon = 1/2$, the Erdős–Rényi spectral radius bound
satisfies $\rho^{ER} = \frac{3}{4} + \sqrt{\frac{3}{8} \ln 8} + \frac{2}{3} \ln 8 < 4$, so
$T_k = 4 > \rho^{ER}$ holds for both agents. -/
theorem erSpectralRadiusBound_counterexample_lt_four :
    erSpectralRadiusBound 2 erCounterexampleProb (1 / 2) < 4 := by
  rw [erSpectralRadiusBound_def, coe_erCounterexampleProb]
  push_cast
  have hlog8 : Real.log 8 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
  have harg : 2 * (2 : ℝ) / (1 / 2 : ℝ) = 8 := by norm_num
  rw [harg]
  have hrad_le :
      2 * ((2 : ℝ) - 1) * (3 / 4) * (1 - 3 / 4) * Real.log 8 ≤ (5 / 4 : ℝ) ^ 2 := by
    linarith
  have hsqrt_le :
      Real.sqrt (2 * ((2 : ℝ) - 1) * (3 / 4) * (1 - 3 / 4) * Real.log 8) ≤ 5 / 4 := by
    calc Real.sqrt (2 * ((2 : ℝ) - 1) * (3 / 4) * (1 - 3 / 4) * Real.log 8)
        ≤ Real.sqrt ((5 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  linarith

/-- For $N = 2$, $C = 2$, $p_c = 1/2 \in (0, 1)$, $q = 3/4 \in (0, 1)$, and $\epsilon = 1/2$,
the balanced Stochastic Block Model spectral radius bound satisfies
$\rho^{SB} = \rho^{ER}(2, 3/4, 1/2) < 4$. -/
theorem sbmSpectralRadiusBound_counterexample_lt_four :
    sbmSpectralRadiusBound 2 2 (fun _ ↦ (sbmCounterexampleIntraProb : ℝ))
      erCounterexampleProb (1 / 2) < 4 := by
  have hsb :
      sbmSpectralRadiusBound 2 2 (fun _ ↦ (sbmCounterexampleIntraProb : ℝ))
        erCounterexampleProb (1 / 2) =
        erSpectralRadiusBound 2 erCounterexampleProb (1 / 2) := by
    rw [sbmSpectralRadiusBound_def, erSpectralRadiusBound_def]
    push_cast
    have hdiv : (2 : ℝ) / (2 : ℝ) = 1 := by norm_num
    rw [hdiv, sub_self, zero_mul, add_zero, zero_mul, add_zero]
    ring_nf
  rw [hsb]
  exact erSpectralRadiusBound_counterexample_lt_four

/-- On the complete 2-vertex graph `⊤ : SimpleGraph (Fin 2)`, `erCounterexampleGame ⊤` at uniform
exploration rate $T_k = 4$ admits at least two distinct logit QREs (the uniform distribution and
an asymmetric equilibrium with $x_{k,0} \ge 3/4$). -/
theorem exists_two_isQRE_erCounterexampleGame_top :
    ∃ x₁ x₂ : JointSpace (Fin 2) (fun _ ↦ Fin 2),
      IsQRE (erCounterexampleGame ⊤) (fun _ ↦ 4) x₁ ∧
      IsQRE (erCounterexampleGame ⊤) (fun _ ↦ 4) x₂ ∧
      x₁ ≠ x₂ := by
  have hact0 : ∀ (x : JointSpace (Fin 2) (fun _ ↦ Fin 2)) (i : Fin 2),
      actionReward (erCounterexampleGame ⊤) x 0 i = 100 * x ⟨1, i⟩ := by
    classical
    intro x i
    rw [actionReward_def]
    have hnb : (erCounterexampleGame ⊤).graph.neighborFinset 0 = {1} := by
      ext b
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      fin_cases b
      · simp [erCounterexampleGame]
      · simp [erCounterexampleGame]
    rw [Finset.sum_congr hnb (fun _ _ ↦ rfl), Finset.sum_singleton]
    fin_cases i
    · simp [erCounterexampleGame, Fin.sum_univ_two]
    · simp [erCounterexampleGame, Fin.sum_univ_two]
  have hact1 : ∀ (x : JointSpace (Fin 2) (fun _ ↦ Fin 2)) (i : Fin 2),
      actionReward (erCounterexampleGame ⊤) x 1 i = 100 * x ⟨0, i⟩ := by
    classical
    intro x i
    rw [actionReward_def]
    have hnb : (erCounterexampleGame ⊤).graph.neighborFinset 1 = {0} := by
      ext b
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      fin_cases b
      · simp [erCounterexampleGame]
      · simp [erCounterexampleGame]
    rw [Finset.sum_congr hnb (fun _ _ ↦ rfl), Finset.sum_singleton]
    fin_cases i
    · simp [erCounterexampleGame, Fin.sum_univ_two]
    · simp [erCounterexampleGame, Fin.sum_univ_two]
  have hact : ∀ (x : JointSpace (Fin 2) (fun _ ↦ Fin 2)) (k i : Fin 2),
      actionReward (erCounterexampleGame ⊤) x k i = 100 * x ⟨1 - k, i⟩ := by
    intro x k i
    fin_cases k
    · exact hact0 x i
    · exact hact1 x i
  let xUnif : JointSpace (Fin 2) (fun _ ↦ Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hUnif_mem : xUnif ∈ jointSimplex (Fin 2) (fun _ ↦ Fin 2) := by
    refine ⟨fun _ _ ↦ by norm_num [xUnif], fun k ↦ ?_⟩
    simp [xUnif]
  have hUnif_coord : ∀ (k i : Fin 2),
      xUnif ⟨k, i⟩ =
        boltzmannStrategy 4 (fun j ↦ actionReward (erCounterexampleGame ⊤) xUnif k j) i := by
    intro k i
    simp only [boltzmannStrategy_apply, Fin.sum_univ_two, hact, xUnif]
    norm_num
    field_simp [Real.exp_ne_zero (25 / 2 : ℝ)]
    ring
  have hUnif_qre : IsQRE (erCounterexampleGame ⊤) (fun _ ↦ 4) xUnif :=
    ⟨hUnif_mem, hUnif_coord⟩
  let φ : ℝ → ℝ := fun s ↦
    Real.exp (25 * s) / (Real.exp (25 * s) + Real.exp (25 * (1 - s))) - s
  have hφ_cont : Continuous φ := by
    refine Continuous.sub (Continuous.div ?_ ?_ fun s ↦ ?_) continuous_id
    · exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    · positivity
  have hφ_left : 0 < φ (3 / 4) := by
    dsimp only [φ]
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp_gt : (3 : ℝ) < Real.exp (25 / 2) := by
      calc (3 : ℝ) < 4 := by norm_num
        _ = 2 ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by gcongr
        _ = Real.exp 2 := by
            rw [← Real.exp_nat_mul]
            norm_num
        _ ≤ Real.exp (25 / 2) := Real.exp_le_exp.mpr (by norm_num)
    have hsplit : Real.exp (25 * (3 / 4 : ℝ)) =
        Real.exp (25 * (1 - (3 / 4 : ℝ))) * Real.exp (25 / 2) := by
      rw [← Real.exp_add]
      ring_nf
    have hpos_b : 0 < Real.exp (25 * (1 - (3 / 4 : ℝ))) := Real.exp_pos _
    rw [hsplit, sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith
  have hφ_right : φ 1 < 0 := by
    dsimp only [φ]
    have hpos1 : 0 < Real.exp (25 * (1 : ℝ)) := Real.exp_pos _
    have hpos0 : 0 < Real.exp (25 * (1 - (1 : ℝ))) := Real.exp_pos _
    rw [sub_neg, div_lt_one (by positivity)]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ (3 / 4)) := ⟨hφ_right.le, hφ_left.le⟩
  obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 1) hφ_cont.continuousOn h0_mem
  have hsStar_fix :
      Real.exp (25 * sStar) / (Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar))) = sStar :=
    sub_eq_zero.mp hsStar_eq
  let xAsym : JointSpace (Fin 2) (fun _ ↦ Fin 2) :=
    WithLp.toLp 2 fun a : Σ _ : Fin 2, Fin 2 ↦ if a.2 = 0 then sStar else 1 - sStar
  have hxAsym_mem : xAsym ∈ jointSimplex (Fin 2) (fun _ ↦ Fin 2) := by
    refine ⟨fun k i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i
      · simp only [xAsym, Fin.zero_eta, ↓reduceIte]
        linarith [hsStar_mem.1]
      · simp only [xAsym, Fin.mk_one, one_ne_zero, ↓reduceIte]
        linarith [hsStar_mem.2]
    · simp [xAsym, Fin.sum_univ_two]
  have hxAsym_qre : IsQRE (erCounterexampleGame ⊤) (fun _ ↦ 4) xAsym := by
    refine ⟨hxAsym_mem, fun k i ↦ ?_⟩
    have hcomp :
        1 - sStar =
          Real.exp (25 * (1 - sStar)) / (Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar))) := by
      have hden : Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar)) ≠ 0 := by positivity
      calc 1 - sStar
          = 1 - Real.exp (25 * sStar) /
              (Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar))) := by rw [hsStar_fix]
        _ = Real.exp (25 * (1 - sStar)) /
              (Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar))) := by
            field_simp [hden]
            ring
    have h_case0 : ∀ k₀ : Fin 2,
        xAsym ⟨k₀, 0⟩ =
          boltzmannStrategy 4 (fun j ↦ actionReward (erCounterexampleGame ⊤) xAsym k₀ j) 0 := by
      intro k₀
      calc xAsym ⟨k₀, 0⟩
          = sStar := by simp [xAsym]
        _ = Real.exp (25 * sStar) / (Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar))) :=
            hsStar_fix.symm
        _ = boltzmannStrategy 4 (fun j ↦ actionReward (erCounterexampleGame ⊤) xAsym k₀ j) 0 := by
            simp only [boltzmannStrategy_apply, Fin.sum_univ_two, hact, xAsym, Fin.isValue,
              one_ne_zero, ↓reduceIte]
            congr 1
            · congr 1
              ring
            · congr 1
              · congr 1
                ring
              · congr 1
                ring
    have h_case1 : ∀ k₀ : Fin 2,
        xAsym ⟨k₀, 1⟩ =
          boltzmannStrategy 4 (fun j ↦ actionReward (erCounterexampleGame ⊤) xAsym k₀ j) 1 := by
      intro k₀
      calc xAsym ⟨k₀, 1⟩
          = 1 - sStar := by simp [xAsym, Fin.isValue, one_ne_zero]
        _ = Real.exp (25 * (1 - sStar)) /
              (Real.exp (25 * sStar) + Real.exp (25 * (1 - sStar))) := hcomp
        _ = boltzmannStrategy 4 (fun j ↦ actionReward (erCounterexampleGame ⊤) xAsym k₀ j) 1 := by
            simp only [boltzmannStrategy_apply, Fin.sum_univ_two, hact, xAsym, Fin.isValue,
              one_ne_zero, ↓reduceIte]
            congr 1
            · congr 1
              ring
            · congr 1
              · congr 1
                ring
              · congr 1
                ring
    fin_cases i
    · exact h_case0 k
    · exact h_case1 k
  refine ⟨xUnif, xAsym, hUnif_qre, hxAsym_qre, fun h_eq ↦ ?_⟩
  have h00 : xUnif ⟨0, 0⟩ = xAsym ⟨0, 0⟩ := congrFun (congrArg WithLp.ofLp h_eq) ⟨0, 0⟩
  simp only [xUnif, xAsym, ↓reduceIte] at h00
  linarith [hsStar_mem.1]

private lemma eq_top_of_adj_fin2 {g : SimpleGraph (Fin 2)} (hadj : g.Adj 0 1) :
    g = ⊤ := by
  ext a b
  fin_cases a
  · fin_cases b
    · simp
    · simpa using hadj
  · fin_cases b
    · simpa [SimpleGraph.adj_comm] using hadj
    · simp

/-- **Interior counterexample to literal Theorem 1 (`\label{thm::er-convergence}`,
`convergence.tex` lines 71 and 116)**: with $N = 2$, strict interior edge probability
$p = 3/4 \in (0, 1)$, $\epsilon = 1/2$, $A = B = 100 I_2$, and $T_k = 4$, the inequality
$T_k > \rho^{ER}$ holds for every agent $k \in \{0, 1\}$, yet the probability that
`erCounterexampleGame g` has a unique QRE under `SimpleGraph.binomialRandom (Fin 2) (3/4)` is at
most $1/4 < 1 - \epsilon = 1/2$. -/
theorem not_existsUnique_isQRE_er_without_intensity_factor :
    (erCounterexampleProb : ℝ) ∈ Set.Ioo 0 1 ∧
      (∀ k : Fin 2,
        erSpectralRadiusBound 2 erCounterexampleProb (1 / 2) < (fun _ : Fin 2 ↦ (4 : ℝ)) k) ∧
      (SimpleGraph.binomialRandom (Fin 2) erCounterexampleProb).real
        {g : SimpleGraph (Fin 2) |
          ∃! xStar : JointSpace (Fin 2) (fun _ ↦ Fin 2),
            IsQRE (erCounterexampleGame g) (fun _ ↦ 4) xStar} < 1 - (1 / 2 : ℝ) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ erSpectralRadiusBound_counterexample_lt_four, ?_⟩
  let e₀₁ : EdgeIdx 2 := ⟨(0, 1), by decide⟩
  have hG := isIndepEdgeRandomGraph_indepEdgeMeasure (fun _ : EdgeIdx 2 ↦ erCounterexampleProb)
  have hmeas_adj : MeasurableSet {g : SimpleGraph (Fin 2) | g.Adj 0 1} :=
    measurableSet_setOfPred.mpr ((SimpleGraph.measurable_iff_adj.mp measurable_id) 0 1)
  have hprob_edge :
      (SimpleGraph.binomialRandom (Fin 2) erCounterexampleProb).real
        {g : SimpleGraph (Fin 2) | g.Adj 0 1} = 3 / 4 := by
    rw [binomialRandom_eq_indepEdgeMeasure]
    simpa [e₀₁] using (hG.2.2.2.2.2 e₀₁).trans (indepEdgeProbMatrix_apply _ e₀₁)
  have hsub_compl :
      {g : SimpleGraph (Fin 2) |
        ∃! xStar : JointSpace (Fin 2) (fun _ ↦ Fin 2),
          IsQRE (erCounterexampleGame g) (fun _ ↦ 4) xStar} ⊆
        {g : SimpleGraph (Fin 2) | g.Adj 0 1}ᶜ := by
    intro g hg hadj
    rw [eq_top_of_adj_fin2 hadj] at hg
    obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := exists_two_isQRE_erCounterexampleGame_top
    obtain ⟨xStar, _, huniq⟩ := hg
    exact hne ((huniq x₁ hx₁).trans (huniq x₂ hx₂).symm)
  have hcompl :
      (SimpleGraph.binomialRandom (Fin 2) erCounterexampleProb).real
        {g : SimpleGraph (Fin 2) | g.Adj 0 1}ᶜ = 1 / 4 := by
    rw [probReal_compl_eq_one_sub hmeas_adj, hprob_edge]
    norm_num
  have hle :
      (SimpleGraph.binomialRandom (Fin 2) erCounterexampleProb).real
        {g : SimpleGraph (Fin 2) |
          ∃! xStar : JointSpace (Fin 2) (fun _ ↦ Fin 2),
            IsQRE (erCounterexampleGame g) (fun _ ↦ 4) xStar} ≤ 1 / 4 :=
    (measureReal_mono hsub_compl).trans_eq hcompl
  linarith

/-- **Interior counterexample to literal Theorem 2 (`\label{thm::sbm-convergence}`,
`convergence.tex` lines 76–77 and 127)**: for the balanced two-community Stochastic Block Model
with $N = 2$, $C = 2$, community assignment `id : Fin 2 → Fin 2` ($N_c = N/C = 1$), strict
interior intra-community probability $p_c = 1/2 \in (0, 1)$, strict interior inter-community
probability $q = 3/4 \in (0, 1)$, $\epsilon = 1/2$, $A = B = 100 I_2$, and $T_k = 4$, the
inequality $T_k > \rho^{SB}$ holds for every agent, yet the probability of a unique QRE is at most
$1/4 < 1 - \epsilon = 1/2$. -/
theorem not_existsUnique_isQRE_sbm_without_intensity_factor :
    (sbmCounterexampleIntraProb : ℝ) ∈ Set.Ioo 0 1 ∧
      (erCounterexampleProb : ℝ) ∈ Set.Ioo 0 1 ∧
      (∀ c : Fin 2,
        (Finset.univ.filter fun i : Fin 2 ↦ (id : Fin 2 → Fin 2) i = c).card = 2 / 2) ∧
      (∀ k : Fin 2,
        sbmSpectralRadiusBound 2 2 (fun _ ↦ (sbmCounterexampleIntraProb : ℝ))
          erCounterexampleProb (1 / 2) < (fun _ : Fin 2 ↦ (4 : ℝ)) k) ∧
      (sbmRandomGraph 2 2 id (fun _ ↦ sbmCounterexampleIntraProb) erCounterexampleProb).real
        {g : SimpleGraph (Fin 2) |
          ∃! xStar : JointSpace (Fin 2) (fun _ ↦ Fin 2),
            IsQRE (erCounterexampleGame g) (fun _ ↦ 4) xStar} < 1 - (1 / 2 : ℝ) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_,
    fun _ ↦ sbmSpectralRadiusBound_counterexample_lt_four, ?_⟩
  · intro c
    fin_cases c
    · decide
    · decide
  · let e₀₁ : EdgeIdx 2 := ⟨(0, 1), by decide⟩
    have hG := isIndepEdgeRandomGraph_sbmRandomGraph 2 2 id
      (fun _ ↦ sbmCounterexampleIntraProb) erCounterexampleProb
    have hmeas_adj : MeasurableSet {g : SimpleGraph (Fin 2) | g.Adj 0 1} :=
      measurableSet_setOfPred.mpr ((SimpleGraph.measurable_iff_adj.mp measurable_id) 0 1)
    have hprob_edge :
        (sbmRandomGraph 2 2 id (fun _ ↦ sbmCounterexampleIntraProb) erCounterexampleProb).real
          {g : SimpleGraph (Fin 2) | g.Adj 0 1} = 3 / 4 := by
      simpa [e₀₁, sbmEdgeProb_def] using (hG.2.2.2.2.2 e₀₁).trans (indepEdgeProbMatrix_apply _ e₀₁)
    have hsub_compl :
        {g : SimpleGraph (Fin 2) |
          ∃! xStar : JointSpace (Fin 2) (fun _ ↦ Fin 2),
            IsQRE (erCounterexampleGame g) (fun _ ↦ 4) xStar} ⊆
          {g : SimpleGraph (Fin 2) | g.Adj 0 1}ᶜ := by
      intro g hg hadj
      rw [eq_top_of_adj_fin2 hadj] at hg
      obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := exists_two_isQRE_erCounterexampleGame_top
      obtain ⟨xStar, _, huniq⟩ := hg
      exact hne ((huniq x₁ hx₁).trans (huniq x₂ hx₂).symm)
    have hcompl :
        (sbmRandomGraph 2 2 id (fun _ ↦ sbmCounterexampleIntraProb) erCounterexampleProb).real
          {g : SimpleGraph (Fin 2) | g.Adj 0 1}ᶜ = 1 / 4 := by
      rw [probReal_compl_eq_one_sub hmeas_adj, hprob_edge]
      norm_num
    have hle :
        (sbmRandomGraph 2 2 id (fun _ ↦ sbmCounterexampleIntraProb) erCounterexampleProb).real
          {g : SimpleGraph (Fin 2) |
            ∃! xStar : JointSpace (Fin 2) (fun _ ↦ Fin 2),
              IsQRE (erCounterexampleGame g) (fun _ ↦ 4) xStar} ≤ 1 / 4 :=
      (measureReal_mono hsub_compl).trans_eq hcompl
    linarith

end ThresholdCounterexamples

end Papers.arxiv_2503_10186
