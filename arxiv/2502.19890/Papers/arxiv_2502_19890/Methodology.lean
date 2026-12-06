module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2502_19890.NTKResidualConvergence
public import Papers.arxiv_2502_19890.SwitchingRegion

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 4 Methodology and Section 5 Experimental Framework

This module formalizes Section 4 (`\label{sec:method}`, `main.tex:736-982`) and Section 5
(`main.tex:984-1132`) of Kim, Kim, and Kim, *Physics-Informed Neural Networks for Optimal
Vaccination Plan in SIR Epidemic Models* (`arXiv:2502.19890v1`), including:

1. **Bounded Computational Domain $D = [0, \ell_x] \times [\mu, \mu + \ell_y]$, Three-Part
   Boundary $\Gamma = D_1 \cup D_2 \cup D_3$, and Section 4.1 HJB Losses** (`\eqref{def:bdry}`,
   `\eqref{eq:bdry_loss}`, `main.tex:770-818`).
2. **Classical 4-Stage Runge–Kutta Scheme (`rk4Tableau`, `rk4ExplicitStep`) and Algorithms 1 & 2**
   (`\label{alg:approx_era}`, `main.tex:819-853, 898-930`),
   establishing node consistency, explicitness, order-3 and 4th-order Butcher quadrature
   conditions, uniform Lipschitz increment stability (`HasLipschitzIncrement`), and the global
   Ladyzhenskaya–Grönwall trajectory error bound against `TauCeti.flowOfLipschitz`.
3. **Uncontrolled SIR Dynamics PINN (`\eqref{eq:loss_dy}`, `main.tex:932-962`) and Continuous-Time
   $L^2([0, T])$ Grönwall Trajectory Error Bound** (`norm_uncontrolledPINN_sub_traj_le`):
   bounding $\sup_{t \in [0, T]} \|w(z, t) - (S^0(t), I^0(t))\|$ in terms of the initial-condition
   loss $\sqrt{\mathcal{L}_0(z)}$ and the Lebesgue $L^2([0, T])$ ODE residual
   $\sqrt{T}\sqrt{\int_0^T \mathcal{L}_p(z, s)\,ds}$.
4. **Switching-Time Dynamic Programming Loss (`\eqref{eq:tau_dp_loss}`, `main.tex:964-980`)**:
   exact zero-loss equivalence with Theorem 2 + Corollary 6.2 optimality
   (`exists_zero_switchingDPPLoss`, `switchingDPPLoss_exact_eq_zero_iff`) and quantitative
   bang-bang suboptimality bound under approximate PINN surrogates
   (`bangBangObjective_sub_min_le_of_approx`).
5. **Section 5 Neural Architectures and Full Experimental Suite Joint Non-Vacuity Witness**
   (`main.tex:984-1132`): $C^\infty$ smoothness of `Real.tanh` residual networks and `softplus`
   readout layers, together with a unified machine-checked witness
   `section5_experimental_suite_nonvacuous` simultaneously instantiating the paper's exact
   Section 5 parameters $(\beta, \gamma, \mu, \ell_x, \ell_y, T, N_T, dt, N_x, N_y) =
   (2, 10, 0.01, 20, 0.99, 2.5, 250, 0.01, 2, 20)$.
-/

namespace Papers.arxiv_2502_19890

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient

public section

/-! ### 1. Computational Domain $D$, Augmented Boundary $\Gamma = D_1 \cup D_2 \cup D_3$, and
Three-Part Boundary Loss (`main.tex:770-818`) -/

/-- Bounded computational domain $D := [0, \ell_x] \times [\mu, \mu + \ell_y]$
(`main.tex:738`). -/
def computationalDomain (μ ℓ_x ℓ_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  scaledRestrictedDomain μ ℓ_x ℓ_y 1 1

/-- Bottom boundary segment $D_1 := [0, \ell_x] \times \{\mu\}$ (`\eqref{def:bdry}`,
`main.tex:810`). -/
def bdrySegmentD1 (μ ℓ_x : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc 0 ℓ_x ∧ z 1 = μ}

/-- Left boundary segment $D_2 := \{0\} \times [\mu, \mu + \ell_y]$ (`\eqref{def:bdry}`,
`main.tex:810`). -/
def bdrySegmentD2 (μ ℓ_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 = 0 ∧ z 1 ∈ Icc μ (μ + ℓ_y)}

/-- Top boundary segment $D_3 := [0, \ell_x] \times \{\mu + \ell_y\}$ (`\eqref{def:bdry}`,
`main.tex:810`). -/
def bdrySegmentD3 (μ ℓ_x ℓ_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc 0 ℓ_x ∧ z 1 = μ + ℓ_y}

/-- Right boundary segment $D_4 := \{\ell_x\} \times [\mu, \mu + \ell_y]$ (`main.tex:935`). -/
def bdrySegmentRight (μ ℓ_x ℓ_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 = ℓ_x ∧ z 1 ∈ Icc μ (μ + ℓ_y)}

/-- Three-part HJB augmented boundary $\Gamma := D_1 \cup D_2 \cup D_3$ (`\eqref{def:bdry}`,
`main.tex:810`). -/
def augmentedBoundaryGamma (μ ℓ_x ℓ_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  bdrySegmentD1 μ ℓ_x ∪ bdrySegmentD2 μ ℓ_y ∪ bdrySegmentD3 μ ℓ_x ℓ_y

/-- Full topological rectangle boundary $\partial D = D_1 \cup D_2 \cup D_3 \cup D_4$ used in
Algorithm 2 (`main.tex:935`). -/
def fullRectBoundary (μ ℓ_x ℓ_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  augmentedBoundaryGamma μ ℓ_x ℓ_y ∪ bdrySegmentRight μ ℓ_x ℓ_y

/-- `augmentedBoundaryGamma` coincides with `scaledAugmentedBoundary μ ℓ_x ℓ_y 1 1` and is a
subset of `fullRectBoundary` and `computationalDomain` (`\eqref{def:bdry}`, `main.tex:810`). -/
theorem augmentedBoundaryGamma_eq_and_subset {μ ℓ_x ℓ_y : ℝ}
    (hℓx : 0 ≤ ℓ_x) (hℓy : 0 ≤ ℓ_y) :
    augmentedBoundaryGamma μ ℓ_x ℓ_y = scaledAugmentedBoundary μ ℓ_x ℓ_y 1 1 ∧
      augmentedBoundaryGamma μ ℓ_x ℓ_y ⊆ fullRectBoundary μ ℓ_x ℓ_y ∧
      fullRectBoundary μ ℓ_x ℓ_y ⊆ computationalDomain μ ℓ_x ℓ_y := by
  have heq : augmentedBoundaryGamma μ ℓ_x ℓ_y = scaledAugmentedBoundary μ ℓ_x ℓ_y 1 1 := by
    ext z
    simp only [augmentedBoundaryGamma, bdrySegmentD1, bdrySegmentD2, bdrySegmentD3,
      mem_scaledAugmentedBoundary_iff, Set.mem_union, Set.mem_ofPred_eq, one_mul, or_assoc]
  refine ⟨heq, Set.subset_union_left, ?_⟩
  rintro z (hz_aug | ⟨hz0, hz1⟩)
  · exact scaledAugmentedBoundary_subset_restricted hℓx hℓy zero_le_one zero_le_one (heq ▸ hz_aug)
  · rw [computationalDomain, mem_scaledRestrictedDomain_iff]
    simp only [one_mul]
    refine ⟨?_, hz1⟩
    rw [hz0]
    exact ⟨hℓx, le_rfl⟩

/-- Three-part HJB boundary collocation loss (`\eqref{eq:bdry_loss}`, `main.tex:815`):
$$\mathcal{L}_b[v] = \frac{1}{N_b^1 + N_b^2 + N_b^3}
  \sum_{k=1}^3 \sum_{j=1}^{N_b^k} (v(x_{b,k}^j) - u_{\mathrm{ref}}(x_{b,k}^j))^2.$$ -/
noncomputable def hjbThreePartBoundaryLoss {N₁ N₂ N₃ : ℕ}
    (pts₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (pts₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (pts₃ : Fin N₃ → EuclideanSpace ℝ (Fin 2))
    (u_ref v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ((N₁ + N₂ + N₃ : ℕ) : ℝ)⁻¹ *
    ((∑ j : Fin N₁, (v (pts₁ j) - u_ref (pts₁ j)) ^ 2) +
      (∑ j : Fin N₂, (v (pts₂ j) - u_ref (pts₂ j)) ^ 2) +
      (∑ j : Fin N₃, (v (pts₃ j) - u_ref (pts₃ j)) ^ 2))

/-- Nonnegativity and exact zero-loss characterization of `hjbThreePartBoundaryLoss`
(`\eqref{eq:bdry_loss}`, `main.tex:815`). -/
theorem hjbThreePartBoundaryLoss_nonneg_and_eq_zero_iff {N₁ N₂ N₃ : ℕ}
    (hN : 0 < N₁ + N₂ + N₃)
    (pts₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2))
    (pts₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (pts₃ : Fin N₃ → EuclideanSpace ℝ (Fin 2))
    (u_ref v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ hjbThreePartBoundaryLoss pts₁ pts₂ pts₃ u_ref v ∧
      (hjbThreePartBoundaryLoss pts₁ pts₂ pts₃ u_ref v = 0 ↔
        (∀ j, v (pts₁ j) = u_ref (pts₁ j)) ∧
          (∀ j, v (pts₂ j) = u_ref (pts₂ j)) ∧
          (∀ j, v (pts₃ j) = u_ref (pts₃ j))) := by
  have hN_pos : (0 : ℝ) < (N₁ + N₂ + N₃ : ℕ) := Nat.cast_pos.mpr hN
  have hs1 : 0 ≤ ∑ j : Fin N₁, (v (pts₁ j) - u_ref (pts₁ j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ j : Fin N₂, (v (pts₂ j) - u_ref (pts₂ j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs3 : 0 ≤ ∑ j : Fin N₃, (v (pts₃ j) - u_ref (pts₃ j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (add_nonneg (add_nonneg hs1 hs2) hs3), ?_⟩
  unfold hjbThreePartBoundaryLoss
  rw [mul_eq_zero, or_iff_right (inv_ne_zero hN_pos.ne')]
  constructor
  · intro hsum
    have h10 : ∑ j : Fin N₁, (v (pts₁ j) - u_ref (pts₁ j)) ^ 2 = 0 := by linarith
    have h20 : ∑ j : Fin N₂, (v (pts₂ j) - u_ref (pts₂ j)) ^ 2 = 0 := by linarith
    have h30 : ∑ j : Fin N₃, (v (pts₃ j) - u_ref (pts₃ j)) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h10 h20 h30
    exact ⟨fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h10 j (Finset.mem_univ j))),
      fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h20 j (Finset.mem_univ j))),
      fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h30 j (Finset.mem_univ j)))⟩
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

/-! ### 2. Classical 4-Stage Runge–Kutta Scheme (`rk4Tableau`, `rk4ExplicitStep`) and
Algorithms 1 & 2 -/

/-- Classical 4-stage explicit Runge–Kutta (RK4) Butcher tableau with $c = (0, 1/2, 1/2, 1)$,
$b = (1/6, 1/3, 1/3, 1/6)$, and subdiagonal entries $a_{10} = 1/2, a_{21} = 1/2, a_{32} = 1$
(`main.tex:819, 839, 918, 961`). -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- Node consistency, explicitness, order-3 Butcher tree conditions, and 4th-order quadrature
and linear-tree identities of `rk4Tableau`. -/
theorem rk4Tableau_consistency_and_order :
    rk4Tableau.IsNodeConsistent ∧
      rk4Tableau.IsExplicit ∧
      rk4Tableau.IsOrderThree ∧
      (∑ i : Fin 4, rk4Tableau.weights i * rk4Tableau.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        rk4Tableau.weights i * rk4Tableau.matrix i j *
          rk4Tableau.matrix j k * rk4Tableau.nodes k) = 1 / 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ButcherTableau.isNodeConsistent_iff]
    intro i; rw [Fin.sum_univ_four]
    fin_cases i <;> norm_num [rk4Tableau]
  · rw [ButcherTableau.isExplicit_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]
  · rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff]
    simp only [Fin.sum_univ_four]
    norm_num [rk4Tableau]
  · simp only [Fin.sum_univ_four]
    norm_num [rk4Tableau]
  · simp only [Fin.sum_univ_four]
    norm_num [rk4Tableau]

/-- Explicit 4-stage RK4 stage vector $(Y_0, Y_1, Y_2, Y_3)$ for $y' = f(y)$ with step `dt`. -/
noncomputable def rk4ExplicitStages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y₀ : E) : Fin 4 → E :=
  let Y₀ := y₀
  let Y₁ := y₀ + (dt / 2) • f Y₀
  let Y₂ := y₀ + (dt / 2) • f Y₁
  let Y₃ := y₀ + dt • f Y₂
  ![Y₀, Y₁, Y₂, Y₃]

/-- Explicit one-step RK4 update $\Phi_{dt}^{\mathrm{RK4}}(y_0)$ (`main.tex:839, 918`). -/
noncomputable def rk4ExplicitStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (y₀ : E) : E :=
  rk4Tableau.stageOut f dt y₀ (rk4ExplicitStages f dt y₀)

/-- `rk4ExplicitStages` solves `rk4Tableau.IsStageSolution` for every step `dt`, and
`rk4ExplicitStep` has uniform Lipschitz increment constant
$\Lambda = L (1 + \frac{h_0 L}{2} + \frac{(h_0 L)^2}{6} + \frac{(h_0 L)^3}{24})$ on $(0, h_0]$,
yielding the Ladyzhenskaya–Grönwall global convergence bound against `TauCeti.flowOfLipschitz`. -/
theorem rk4ExplicitStep_stageSol_and_lipschitzIncrement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {L h₀ : ℝ} (hL : 0 ≤ L) (hh₀ : 0 < h₀)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) :
    (∀ dt : ℝ, ∀ y₀ : E, rk4Tableau.IsStageSolution f dt y₀ (rk4ExplicitStages f dt y₀)) ∧
      HasLipschitzIncrement (rk4ExplicitStep f) h₀
        (L * (1 + h₀ * L / 2 + (h₀ * L) ^ 2 / 6 + (h₀ * L) ^ 3 / 24)) := by
  refine ⟨fun dt y₀ ↦ ?_, ?_⟩
  · rw [ButcherTableau.isStageSolution_iff_forall]
    intro i; rw [Fin.sum_univ_four]
    fin_cases i
    · have hm : ∀ j : Fin 4, rk4Tableau.matrix 0 j = 0 := fun j ↦ by
        fin_cases j <;> norm_num [rk4Tableau]
      simp [hm, rk4ExplicitStages]
    · have h10 : rk4Tableau.matrix 1 0 = 1 / 2 := by norm_num [rk4Tableau]
      have h11 : rk4Tableau.matrix 1 1 = 0 := by norm_num [rk4Tableau]
      have h12 : rk4Tableau.matrix 1 2 = 0 := by norm_num [rk4Tableau]
      have h13 : rk4Tableau.matrix 1 3 = 0 := by norm_num [rk4Tableau]
      simp only [Fin.mk_one, h10, h11, h12, h13, zero_smul, add_zero, smul_smul,
        rk4ExplicitStages, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; congr 1; ring
    · have h20 : rk4Tableau.matrix 2 0 = 0 := by norm_num [rk4Tableau]
      have h21 : rk4Tableau.matrix 2 1 = 1 / 2 := by norm_num [rk4Tableau]
      have h22 : rk4Tableau.matrix 2 2 = 0 := by norm_num [rk4Tableau]
      have h23 : rk4Tableau.matrix 2 3 = 0 := by norm_num [rk4Tableau]
      simp only [Fin.reduceFinMk, h20, h21, h22, h23, zero_smul, add_zero, zero_add, smul_smul,
        rk4ExplicitStages, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons]
      congr 1; congr 1; ring
    · have h30 : rk4Tableau.matrix 3 0 = 0 := by norm_num [rk4Tableau]
      have h31 : rk4Tableau.matrix 3 1 = 0 := by norm_num [rk4Tableau]
      have h32 : rk4Tableau.matrix 3 2 = 1 := by norm_num [rk4Tableau]
      have h33 : rk4Tableau.matrix 3 3 = 0 := by norm_num [rk4Tableau]
      simp [Fin.reduceFinMk, h30, h31, h32, h33, rk4ExplicitStages]
  · rw [hasLipschitzIncrement_iff]
    intro h hh u v
    have hh_pos : 0 < h := hh.1
    have hh_le : h ≤ h₀ := hh.2
    rw [oneStepIncrement_of_ne_zero _ hh_pos.ne', oneStepIncrement_of_ne_zero _ hh_pos.ne']
    set Y := rk4ExplicitStages f h u
    set Z := rk4ExplicitStages f h v
    have hstep_sub : (rk4ExplicitStep f h u - u) - (rk4ExplicitStep f h v - v) =
        h • ∑ i : Fin 4, rk4Tableau.weights i • (f (Y i) - f (Z i)) := by
      unfold rk4ExplicitStep
      rw [ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply,
        add_sub_cancel_left, add_sub_cancel_left, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      rfl
    have hinc_eq : h⁻¹ • (rk4ExplicitStep f h u - u) - h⁻¹ • (rk4ExplicitStep f h v - v) =
        ∑ i : Fin 4, rk4Tableau.weights i • (f (Y i) - f (Z i)) := by
      rw [← smul_sub, hstep_sub, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
    rw [hinc_eq]
    have hd0 : ‖Y 0 - Z 0‖ ≤ ‖u - v‖ := le_rfl
    have hd1 : ‖Y 1 - Z 1‖ ≤ (1 + h₀ * L / 2) * ‖u - v‖ := by
      have heq : Y 1 - Z 1 = (u - v) + (h / 2) • (f (Y 0) - f (Z 0)) := by
        dsimp only [Y, Z, rk4ExplicitStages]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [smul_sub]; abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hf (Y 0) (Z 0)) (show 0 ≤ h / 2 by positivity)
      have hm : h * L ≤ h₀ * L := mul_le_mul_of_nonneg_right hh_le hL
      have h2 : h / 2 * (L * ‖Y 0 - Z 0‖) ≤ (h₀ * L / 2) * ‖u - v‖ := by
        calc h / 2 * (L * ‖Y 0 - Z 0‖) = (h * L / 2) * ‖Y 0 - Z 0‖ := by ring
          _ ≤ (h₀ * L / 2) * ‖u - v‖ :=
              mul_le_mul (by linarith) hd0 (norm_nonneg _) (by positivity)
      linarith
    have hd2 : ‖Y 2 - Z 2‖ ≤ (1 + h₀ * L / 2 + (h₀ * L) ^ 2 / 4) * ‖u - v‖ := by
      have heq : Y 2 - Z 2 = (u - v) + (h / 2) • (f (Y 1) - f (Z 1)) := by
        change (u + (h / 2) • f (Y 1)) - (v + (h / 2) • f (Z 1)) =
          (u - v) + (h / 2) • (f (Y 1) - f (Z 1))
        rw [add_sub_add_comm, smul_sub]
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hf (Y 1) (Z 1)) (show 0 ≤ h / 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg (show 0 ≤ h / 2 by positivity) hL)
      have hm : h * L ≤ h₀ * L := mul_le_mul_of_nonneg_right hh_le hL
      have hprod : (h / 2 * L) * (1 + h₀ * L / 2) ≤ h₀ * L / 2 + (h₀ * L) ^ 2 / 4 := by
        nlinarith [mul_nonneg hh₀.le hL]
      have h3 := mul_le_mul_of_nonneg_right hprod (norm_nonneg (u - v))
      linarith
    have hd3 : ‖Y 3 - Z 3‖ ≤
        (1 + h₀ * L + (h₀ * L) ^ 2 / 2 + (h₀ * L) ^ 3 / 4) * ‖u - v‖ := by
      have heq : Y 3 - Z 3 = (u - v) + h • (f (Y 2) - f (Z 2)) := by
        dsimp only [Y, Z, rk4ExplicitStages]
        simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        rw [smul_sub]; abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
      have h1 := mul_le_mul_of_nonneg_left (hf (Y 2) (Z 2)) hh_pos.le
      have h2 := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hh_pos.le hL)
      have hm : h * L ≤ h₀ * L := mul_le_mul_of_nonneg_right hh_le hL
      have hprod : (h * L) * (1 + h₀ * L / 2 + (h₀ * L) ^ 2 / 4) ≤
          h₀ * L + (h₀ * L) ^ 2 / 2 + (h₀ * L) ^ 3 / 4 := by
        have hpos_quad : 0 ≤ 1 + h₀ * L / 2 + (h₀ * L) ^ 2 / 4 := by positivity
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right hprod (norm_nonneg (u - v))
      linarith
    have htri : ‖∑ i : Fin 4, rk4Tableau.weights i • (f (Y i) - f (Z i))‖ ≤
        (1 / 6) * (L * ‖Y 0 - Z 0‖) + (1 / 3) * (L * ‖Y 1 - Z 1‖) +
          (1 / 3) * (L * ‖Y 2 - Z 2‖) + (1 / 6) * (L * ‖Y 3 - Z 3‖) := by
      refine (norm_sum_le Finset.univ _).trans ?_
      rw [Fin.sum_univ_four]
      simp only [norm_smul, Real.norm_eq_abs, rk4Tableau, Fin.isValue]
      norm_num
      linarith [hf (Y 0) (Z 0), hf (Y 1) (Z 1), hf (Y 2) (Z 2), hf (Y 3) (Z 3)]
    refine htri.trans ?_
    calc (1 / 6) * (L * ‖Y 0 - Z 0‖) + (1 / 3) * (L * ‖Y 1 - Z 1‖) +
          (1 / 3) * (L * ‖Y 2 - Z 2‖) + (1 / 6) * (L * ‖Y 3 - Z 3‖)
        ≤ (1 / 6) * (L * ‖u - v‖) +
            (1 / 3) * (L * ((1 + h₀ * L / 2) * ‖u - v‖)) +
            (1 / 3) * (L * ((1 + h₀ * L / 2 + (h₀ * L) ^ 2 / 4) * ‖u - v‖)) +
            (1 / 6) * (L * ((1 + h₀ * L + (h₀ * L) ^ 2 / 2 + (h₀ * L) ^ 3 / 4) * ‖u - v‖)) := by
          gcongr
      _ = L * (1 + h₀ * L / 2 + (h₀ * L) ^ 2 / 6 + (h₀ * L) ^ 3 / 24) * ‖u - v‖ := by ring

/-- **Algorithm 1 (`\label{alg:approx_era}`, `main.tex:823-853`)**:
given time resolution $d\tau > 0$, step size $dt > 0$, maximum iteration $M$, switching grid count
$N_\tau$, and state trajectory sampler `trajStep : ℝ → ℕ → EuclideanSpace ℝ (Fin 2)` producing the
discrete trajectory $(S_m, I_m)$ under bang-bang switch $\tau = s \cdot d\tau$, returns the minimum
discrete hitting time $m_\tau \cdot dt$ across $s \in \{0, \dots, N_\tau\}$. -/
noncomputable def approxMinEradicationTimeAlg1 (μ dτ dt : ℝ) (M N_τ : ℕ)
    (trajStep : ℝ → ℕ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Finset.range (N_τ + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N_τ)) fun s ↦
    let τ := (s : ℝ) * dτ
    if hhit : ∃ m ∈ Finset.range (M + 1), (trajStep τ m) 1 ≤ μ then
      ((Nat.find hhit : ℕ) : ℝ) * dt
    else
      ((M + 1 : ℕ) : ℝ) * dt

/-- Nonnegativity of `approxMinEradicationTimeAlg1` for $dt \ge 0$, and consistency upper bound:
when `trajStep τ m` samples the exact controlled SIR trajectory at $t = m \cdot dt$ and some
switching index $s \le N_\tau$ reaches $I^{r_\tau}(m \cdot dt) \le \mu$ at $m \le M$, Algorithm 1's
output is bounded above by $m \cdot dt$. -/
theorem approxMinEradicationTimeAlg1_nonneg_and_le {μ dτ dt : ℝ} (hdt : 0 ≤ dt)
    (M N_τ : ℕ) (trajStep : ℝ → ℕ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ approxMinEradicationTimeAlg1 μ dτ dt M N_τ trajStep ∧
      ∀ s ≤ N_τ, ∀ m ≤ M, (trajStep ((s : ℝ) * dτ) m) 1 ≤ μ →
        approxMinEradicationTimeAlg1 μ dτ dt M N_τ trajStep ≤ (m : ℝ) * dt := by
  refine ⟨?_, fun s hs m hm hhit_m ↦ ?_⟩
  · unfold approxMinEradicationTimeAlg1
    rw [Finset.le_inf'_iff]
    intro s _
    dsimp only
    split_ifs <;> positivity
  · unfold approxMinEradicationTimeAlg1
    have hs_mem : s ∈ Finset.range (N_τ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
    refine (Finset.inf'_le _ hs_mem).trans ?_
    have hex : ∃ m' ∈ Finset.range (M + 1), (trajStep ((s : ℝ) * dτ) m') 1 ≤ μ :=
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hhit_m⟩
    simp only [hex, ↓reduceDIte]
    have hfind_le : Nat.find hex ≤ m :=
      Nat.find_min' hex ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hhit_m⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfind_le) hdt

/-! ### 3. Uncontrolled SIR Dynamics PINN (`\eqref{eq:loss_dy}`, `main.tex:939-962`) and
Continuous-Time $L^2([0, T])$ Grönwall Trajectory Error Bound -/

/-- Initial-condition loss $\mathcal{L}_0[w](z) = \|w(z, 0) - z\|_2^2$ (`main.tex:945`). -/
noncomputable def uncontrolledInitLoss
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖w z 0 - z‖ ^ 2

/-- Continuous-time ODE residual loss $\mathcal{L}_p[w](z, t) =
\|\partial_t w(z, t) - b(w(z, t), 0)\|_2^2$ (`main.tex:949`). -/
noncomputable def uncontrolledODEResidualLoss (β γ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ‖deriv (w z) t - sirConstVel β γ 0 (w z t)‖ ^ 2

/-- Reference boundary trajectory loss $\mathcal{L}_{\mathrm{bdry}}[w](z, t) =
\|w(z, t) - g_{\mathrm{ref}}(z, t)\|_2^2$ (`main.tex:955`). -/
noncomputable def uncontrolledBdryRefLoss
    (w g_ref : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ‖w z t - g_ref z t‖ ^ 2

/-- Full empirical uncontrolled-dynamics PINN loss (`\eqref{eq:loss_dy}`, `main.tex:941`). -/
noncomputable def uncontrolledDynamicsPINNLoss (β γ : ℝ) {N_p N_int N_bdry : ℕ}
    (pts_p : Fin N_p → EuclideanSpace ℝ (Fin 2))
    (pts_int : Fin N_int → EuclideanSpace ℝ (Fin 2) × ℝ)
    (pts_bdry : Fin N_bdry → EuclideanSpace ℝ (Fin 2) × ℝ)
    (g_ref w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((N_p + N_int + N_bdry : ℕ) : ℝ)⁻¹ *
    ((∑ i : Fin N_p, uncontrolledInitLoss w (pts_p i)) +
      (∑ j : Fin N_int, uncontrolledODEResidualLoss β γ w (pts_int j).1 (pts_int j).2) +
      (∑ k : Fin N_bdry, uncontrolledBdryRefLoss w g_ref (pts_bdry k).1 (pts_bdry k).2))

private lemma norm_sq_euclid2_meth (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  have h : ⟪z, z⟫_ℝ = z 0 * z 0 + z 1 * z 1 := by
    conv_lhs => rw [euclid2_eta z]
    exact inner_stateVec (z 0) (z 1) (z 0) (z 1)
  rw [← real_inner_self_eq_norm_sq, h]
  ring

private lemma sirConstVel_zero_lipschitzOn_box {β γ M : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 ≤ M)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu1 : 0 ≤ u 1) (hu1_b : u 1 ≤ 2 * M)
    (hv0 : 0 ≤ v 0) (hv0_b : v 0 ≤ M) :
    ‖sirConstVel β γ 0 u - sirConstVel β γ 0 v‖ ≤ (6 * β * M + γ) * ‖u - v‖ := by
  have hdu0 : |u 0 - v 0| ≤ ‖u - v‖ := by
    have hsq : (u 0 - v 0) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sq_euclid2_meth]; simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
  have hdu1 : |u 1 - v 1| ≤ ‖u - v‖ := by
    have hsq : (u 1 - v 1) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sq_euclid2_meth]; simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (u 0 - v 0)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
  have hnorm_sum : ∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ |q 0| + |q 1| := fun q ↦ by
    have hsq : ‖q‖ ^ 2 ≤ (|q 0| + |q 1|) ^ 2 := by
      rw [norm_sq_euclid2_meth]
      have h0 : q 0 ^ 2 = |q 0| ^ 2 := (sq_abs _).symm
      have h1 : q 1 ^ 2 = |q 1| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (q 0), abs_nonneg (q 1)]
    nlinarith [norm_nonneg q, abs_nonneg (q 0), abs_nonneg (q 1)]
  have hbu1 : β * u 1 ≤ 2 * β * M := by
    calc β * u 1 ≤ β * (2 * M) := mul_le_mul_of_nonneg_left hu1_b hβ.le
      _ = 2 * β * M := by ring
  have hbv0 : β * v 0 ≤ β * M := mul_le_mul_of_nonneg_left hv0_b hβ.le
  have hc0 : |(-β * u 0 * u 1) - (-β * v 0 * v 1)| ≤
      2 * β * M * |u 0 - v 0| + β * M * |u 1 - v 1| := by
    have hid : (-β * u 0 * u 1) - (-β * v 0 * v 1) =
        (-(β * u 1)) * (u 0 - v 0) - (β * v 0) * (u 1 - v 1) := by ring
    calc |(-β * u 0 * u 1) - (-β * v 0 * v 1)|
        = |(-(β * u 1)) * (u 0 - v 0) - (β * v 0) * (u 1 - v 1)| := by rw [hid]
      _ ≤ |(-(β * u 1)) * (u 0 - v 0)| + |(β * v 0) * (u 1 - v 1)| := abs_sub _ _
      _ = (β * u 1) * |u 0 - v 0| + (β * v 0) * |u 1 - v 1| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hβ.le hu1),
            abs_mul, abs_of_nonneg (mul_nonneg hβ.le hv0)]
      _ ≤ 2 * β * M * |u 0 - v 0| + β * M * |u 1 - v 1| :=
          add_le_add (mul_le_mul_of_nonneg_right hbu1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hbv0 (abs_nonneg _))
  have hc1 : |(β * u 0 * u 1 - γ * u 1) - (β * v 0 * v 1 - γ * v 1)| ≤
      2 * β * M * |u 0 - v 0| + (β * M + γ) * |u 1 - v 1| := by
    have hid : (β * u 0 * u 1 - γ * u 1) - (β * v 0 * v 1 - γ * v 1) =
        (β * u 1) * (u 0 - v 0) + (β * v 0 - γ) * (u 1 - v 1) := by ring
    have hbg : |β * v 0 - γ| ≤ β * M + γ :=
      abs_le.mpr ⟨by linarith [mul_nonneg hβ.le hv0], by linarith⟩
    calc |(β * u 0 * u 1 - γ * u 1) - (β * v 0 * v 1 - γ * v 1)|
        = |(β * u 1) * (u 0 - v 0) + (β * v 0 - γ) * (u 1 - v 1)| := by rw [hid]
      _ ≤ |(β * u 1) * (u 0 - v 0)| + |(β * v 0 - γ) * (u 1 - v 1)| := abs_add_le _ _
      _ = (β * u 1) * |u 0 - v 0| + |β * v 0 - γ| * |u 1 - v 1| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hβ.le hu1), abs_mul]
      _ ≤ 2 * β * M * |u 0 - v 0| + (β * M + γ) * |u 1 - v 1| :=
          add_le_add (mul_le_mul_of_nonneg_right hbu1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hbg (abs_nonneg _))
  refine (hnorm_sum _).trans ?_
  simp only [PiLp.sub_apply, sirConstVel_zero_coord, sirConstVel_one_coord, zero_mul, sub_zero]
  linarith [mul_le_mul_of_nonneg_left hdu0 (by positivity : 0 ≤ 4 * β * M),
    mul_le_mul_of_nonneg_left hdu1 (by positivity : 0 ≤ 2 * β * M + γ)]

private lemma intervalIntegral_norm_le_sqrt_mul_sqrt {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr_cont : ContinuousOn r (Icc 0 T)) :
    ∫ s in (0 : ℝ)..T, r s ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, r s ^ 2) := by
  set I₂ := ∫ s in (0 : ℝ)..T, r s ^ 2
  have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg (r s)
  have hyoung : ∀ α > 0, ∫ s in (0 : ℝ)..T, r s ≤ (α / 2) * T + I₂ / (2 * α) := fun α hα ↦ by
    have hpt : ∀ s ∈ uIcc 0 T, r s ≤ α / 2 + r s ^ 2 / (2 * α) := fun s _ ↦ by
      rw [div_add_div _ _ two_ne_zero (mul_ne_zero two_ne_zero hα.ne'),
        le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r s - α)]
    have hr2_int : IntervalIntegrable (fun s ↦ r s ^ 2) volume 0 T :=
      (hr_cont.pow 2).intervalIntegrable_of_Icc hT
    have hr2_div : IntervalIntegrable (fun s ↦ r s ^ 2 / (2 * α)) volume 0 T :=
      hr2_int.div_const (2 * α)
    calc ∫ s in (0 : ℝ)..T, r s
        ≤ ∫ s in (0 : ℝ)..T, (α / 2 + r s ^ 2 / (2 * α)) :=
          intervalIntegral.integral_mono_on hT (hr_cont.intervalIntegrable_of_Icc hT)
            (intervalIntegrable_const.add hr2_div)
            fun s hs ↦ hpt s (uIcc_of_le hT ▸ hs)
      _ = (α / 2) * T + I₂ / (2 * α) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hr2_div,
            intervalIntegral.integral_const, intervalIntegral.integral_div]
          dsimp only [I₂]
          simp [smul_eq_mul, mul_comm]
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · rcases eq_or_lt_of_le hI₂_nn with hI0 | hI_pos
    · rw [← hI0, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hα_pos : 0 < ε / T := div_pos hε hT_pos
      have hy := hyoung (ε / T) hα_pos
      rw [← hI0, zero_div, add_zero] at hy
      have hcancel : (ε / T / 2) * T = ε / 2 := by field_simp [hT_pos.ne']
      linarith
    · set α := Real.sqrt (I₂ / T)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hI_pos hT_pos)
      refine (hyoung α hα_pos).trans_eq ?_
      have hα_sq : α ^ 2 = I₂ / T := Real.sq_sqrt (div_nonneg hI₂_nn hT_pos.le)
      have hsq_div : α = Real.sqrt I₂ / Real.sqrt T := Real.sqrt_div hI₂_nn T
      have hsqT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
      have hsqI_ne : Real.sqrt I₂ ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
      have hI₂_eq : I₂ = Real.sqrt I₂ ^ 2 := (Real.sq_sqrt hI₂_nn).symm
      have hT_eq : T = Real.sqrt T ^ 2 := (Real.sq_sqrt hT_pos.le).symm
      rw [hsq_div]
      conv_lhs => enter [1, 2]; rw [hT_eq]
      conv_lhs => enter [2, 1]; rw [hI₂_eq]
      field_simp [hsqT_ne, hsqI_ne]
      ring

private lemma continuous_sirConstVel_zero (β γ : ℝ) : Continuous (sirConstVel β γ 0) := by
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (funext fun q ↦ coordCLM_apply 0 q) ▸ (coordCLM 0).continuous
  have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (funext fun q ↦ coordCLM_apply 1 q) ▸ (coordCLM 1).continuous
  have hp1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ -β * q 0 * q 1 - 0 * q 0) := by
    fun_prop
  have hp2 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ β * q 0 * q 1 - γ * q 1) := by
    fun_prop
  exact (continuous_stateVec.comp (hp1.prodMk hp2)).congr fun q ↦ (sirConstVel_def β γ 0 q).symm

/-- **Continuous-Time $L^2([0, T])$ Grönwall Trajectory Error Bound for the Uncontrolled SIR PINN
(`\eqref{eq:loss_dy}`, `main.tex:939-952`)**:
for any initial state $z \in [0, M] \times [0, M]$ and any $C^1$ neural trajectory $t \mapsto
w(z, t)$ taking values in $[0, \infty) \times [0, 2M]$ on $[0, T]$ ($T \ge 0$), every $t \in
[0, T]$ satisfies
$$\|w(z, t) - (S^0(t), I^0(t))\| \le
  \left(\sqrt{\mathcal{L}_0[w](z)} +
    \sqrt{T}\,\sqrt{\int_0^T \mathcal{L}_p[w](z, s)\,ds}\right)
  \exp\!\big((6\beta M + \gamma)\,t\big).$$ -/
theorem norm_uncontrolledPINN_sub_traj_le {β γ M T : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) (hz0_M : z 0 ≤ M)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (hw_c1 : ContDiff ℝ 1 (w z))
    (hw_box : ∀ s ∈ Icc 0 T, 0 ≤ w z s 1 ∧ w z s 1 ≤ 2 * M) :
    ∀ t ∈ Icc 0 T,
      ‖w z t - controlledSIRTraj β γ zeroControl (z 0) (z 1) t‖ ≤
        (Real.sqrt (uncontrolledInitLoss w z) +
          Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, uncontrolledODEResidualLoss β γ w z s)) *
        Real.exp ((6 * β * M + γ) * t) := by
  intro t ht
  set γ₀ := controlledSIRTraj β γ zeroControl (z 0) (z 1)
  set L := 6 * β * M + γ
  have hL_nn : 0 ≤ L := by positivity
  set res : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ deriv (w z) s - sirConstVel β γ 0 (w z s)
  have hderiv_cont : Continuous (deriv (w z)) := hw_c1.continuous_deriv le_rfl
  have hvel_w_cont : Continuous (fun s ↦ sirConstVel β γ 0 (w z s)) :=
    (continuous_sirConstVel_zero β γ).comp hw_c1.continuous
  have hres_cont : Continuous res := hderiv_cont.sub hvel_w_cont
  set C_err : ℝ := Real.sqrt (uncontrolledInitLoss w z) +
    Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, uncontrolledODEResidualLoss β γ w z s)
  have hinit_eq : Real.sqrt (uncontrolledInitLoss w z) = ‖w z 0 - z‖ :=
    Real.sqrt_sq (norm_nonneg _)
  have hres_int_le : ∫ s in (0 : ℝ)..T, ‖res s‖ ≤
      Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, uncontrolledODEResidualLoss β γ w z s) :=
    intervalIntegral_norm_le_sqrt_mul_sqrt hT hres_cont.norm.continuousOn
  let err : ℝ → ℝ := fun u ↦ ‖w z u - γ₀ u‖
  have herr_cont : ContinuousOn err (Icc 0 t) :=
    (hw_c1.continuous.sub (continuous_controlledSIRTraj _ _ _ _ _)).norm.continuousOn
  have hsol₀ := (Eq.mp (isControlledSIRSol_def β γ zeroControl (z 0) (z 1) γ₀)
    (isControlledSIRSol_controlledSIRTraj hβ hγ zeroControl_mem_admissibleControls hz0 hz1)).2
  have hgron_in : ∀ u ∈ Icc 0 t, err u ≤ C_err + ∫ s in (0 : ℝ)..u, L * err s := by
    intro u hu
    have hw_ftc : w z u = w z 0 + ∫ s in (0 : ℝ)..u, deriv (w z) s := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hw_c1.differentiable one_ne_zero s).hasDerivAt)
        (hderiv_cont.intervalIntegrable 0 u)
      rw [hint]; abel
    have hγ₀_ftc : γ₀ u = z + ∫ s in (0 : ℝ)..u, sirConstVel β γ 0 (γ₀ s) := by
      have h1 := hsol₀ u hu.1
      rw [stateVec_eta] at h1
      refine h1.trans (congrArg (z + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_))
      rw [sirField_def, zeroControl_apply, sirConstVel_def]
    have hvel_γ₀_cont : Continuous (fun s ↦ sirConstVel β γ 0 (γ₀ s)) :=
      (continuous_sirConstVel_zero β γ).comp
        (continuous_controlledSIRTraj β γ zeroControl (z 0) (z 1))
    have hdiff_u : w z u - γ₀ u = (w z 0 - z) +
        (∫ s in (0 : ℝ)..u, res s) +
        (∫ s in (0 : ℝ)..u, (sirConstVel β γ 0 (w z s) - sirConstVel β γ 0 (γ₀ s))) := by
      have hi_res : IntervalIntegrable res volume 0 u := hres_cont.intervalIntegrable 0 u
      have hi_vdiff : IntervalIntegrable
          (fun s ↦ sirConstVel β γ 0 (w z s) - sirConstVel β γ 0 (γ₀ s)) volume 0 u :=
        (hvel_w_cont.sub hvel_γ₀_cont).intervalIntegrable 0 u
      have hsum_eq : (∫ s in (0 : ℝ)..u, (res s + (sirConstVel β γ 0 (w z s) -
          sirConstVel β γ 0 (γ₀ s)))) =
          ∫ s in (0 : ℝ)..u, (deriv (w z) s - sirConstVel β γ 0 (γ₀ s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by dsimp only [res]; abel
      have hsub_int := intervalIntegral.integral_sub
        (hderiv_cont.intervalIntegrable (μ := volume) 0 u)
        (hvel_γ₀_cont.intervalIntegrable (μ := volume) 0 u)
      rw [hw_ftc, hγ₀_ftc]
      calc (w z 0 + ∫ s in (0 : ℝ)..u, deriv (w z) s) -
            (z + ∫ s in (0 : ℝ)..u, sirConstVel β γ 0 (γ₀ s))
          = (w z 0 - z) + ((∫ s in (0 : ℝ)..u, deriv (w z) s) -
              ∫ s in (0 : ℝ)..u, sirConstVel β γ 0 (γ₀ s)) := by abel
        _ = (w z 0 - z) + ∫ s in (0 : ℝ)..u, (deriv (w z) s - sirConstVel β γ 0 (γ₀ s)) := by
            rw [← hsub_int]
        _ = _ := by rw [← hsum_eq, intervalIntegral.integral_add hi_res hi_vdiff, ← add_assoc]
    have hnorm_u : err u ≤ ‖w z 0 - z‖ + (∫ s in (0 : ℝ)..u, ‖res s‖) +
        ∫ s in (0 : ℝ)..u, L * err s := by
      dsimp only [err]
      rw [hdiff_u]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      have hn_res := intervalIntegral.norm_integral_le_integral_norm (f := res) (μ := volume) hu.1
      have hn_lip : ‖∫ s in (0 : ℝ)..u, (sirConstVel β γ 0 (w z s) - sirConstVel β γ 0 (γ₀ s))‖ ≤
          ∫ s in (0 : ℝ)..u, L * err s := by
        refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
        refine intervalIntegral.integral_mono_on hu.1
          ((hvel_w_cont.sub hvel_γ₀_cont).norm.intervalIntegrable 0 u)
          ((herr_cont.mono (Icc_subset_Icc_right hu.2)).const_mul L |>.intervalIntegrable_of_Icc
            hu.1)
          fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (hu.2.trans ht.2)⟩
        obtain ⟨hw1, hw1_2M⟩ := hw_box s hsT
        have hγ0_nn : 0 ≤ γ₀ s 0 := by
          dsimp only [γ₀]; rw [← controlledSIRS_def]
          exact controlledSIRS_nonneg zeroControl_mem_admissibleControls hz0 hs.1
        have hγ0_M : γ₀ s 0 ≤ M := by
          dsimp only [γ₀]; rw [← controlledSIRS_def]
          exact (controlledSIRS_le_init hβ zeroControl_mem_admissibleControls
            (z 0) (z 1) hs.1).trans hz0_M
        exact sirConstVel_zero_lipschitzOn_box hβ hγ hM hw1 hw1_2M hγ0_nn hγ0_M
      linarith
    have hu_le_T : ∫ s in (0 : ℝ)..u, ‖res s‖ ≤ ∫ s in (0 : ℝ)..T, ‖res s‖ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hres_cont.norm.intervalIntegrable (μ := volume) 0 u)
        (hres_cont.norm.intervalIntegrable (μ := volume) u T)
      have htail_nn : 0 ≤ ∫ s in u..T, ‖res s‖ :=
        intervalIntegral.integral_nonneg (hu.2.trans ht.2) fun _ _ ↦ norm_nonneg _
      linarith
    dsimp only [C_err]
    linarith [hinit_eq, hres_int_le]
  have hgron_out := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 herr_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ae_of_all _ fun _ ↦ hL_nn) hgron_in t ⟨ht.1, le_rfl⟩
  have hint_const : ∫ _ in (0 : ℝ)..t, L = L * t := by simp [smul_eq_mul, mul_comm]
  rwa [hint_const] at hgron_out

/-! ### 4. Switching-Time DPP Loss (`\eqref{eq:tau_dp_loss}`, `main.tex:964-980`): Exact Zero-Loss
Optimality and Surrogate Stability -/

/-- Switching-curve tangency penalty (`main.tex:973-978`):
$\mathrm{pen}(z, \tau) = (\partial_x \hat{u}^{r_0}(\hat{w}(z, \tau)))^2$ for $z \notin
\mathcal{S}$, and $0$ for $z \in \mathcal{S}$. -/
noncomputable def switchingPenalty (β γ μ : ℝ)
    (u0_hat : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w_hat : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  (switchingRegion β γ μ)ᶜ.indicator (fun x ↦ ((∇ u0_hat (w_hat x τ)) 0) ^ 2) z

/-- Switching-time dynamic programming loss (`\eqref{eq:tau_dp_loss}`, `main.tex:968`). -/
noncomputable def switchingDPPLoss (β γ μ : ℝ)
    (u_hat u0_hat : EuclideanSpace ℝ (Fin 2) → ℝ)
    (w_hat : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (τ_net : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((u_hat (pts i) - τ_net (pts i) - u0_hat (w_hat (pts i) (τ_net (pts i)))) ^ 2 +
      switchingPenalty β γ μ u0_hat w_hat (pts i) (τ_net (pts i)))

/-- **Exact Zero-Loss Optimality Equivalence for `\eqref{eq:tau_dp_loss}` (`main.tex:967-980`)**:
with exact value functions $u$, $u^{r_0}$ and exact uncontrolled flow $w_{\mathrm{exact}}(z, t) =
(S^0(t), I^0(t))$:
1. There exists a nonnegative switching map $\tau^* : \mathbb{R}^2 \to [0, \infty)$ achieving
   `switchingDPPLoss = 0` on any finite collocation set `pts : Fin N → Ω` (`N > 0`).
2. Conversely, any nonnegative $\tau_{\mathrm{net}}$ achieving `switchingDPPLoss = 0` yields an
   exact optimal bang-bang control $u(z_i) = u^{r_{\tau_{\mathrm{net}}(z_i)}}(z_i)$ at every $z_i =
   \mathrm{pts}(i)$ and satisfies the Corollary 6.2 tangency condition
   $\partial_x u^{r_0}(S^0(\tau_{\mathrm{net}}(z_i)), I^0(\tau_{\mathrm{net}}(z_i))) = 0$ whenever
   $z_i \notin \mathcal{S}$. -/
theorem switchingDPPLoss_exact_optimality {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {N : ℕ} (hN : 0 < N) (pts : Fin N → EuclideanSpace ℝ (Fin 2))
    (hpts : ∀ i, pts i ∈ sirOpenDomain μ) :
    let u_ex := minEradicationTimeVec β γ μ
    let u0_ex := eradicationTimeVec β γ μ immediateControl
    let w_ex : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun z t ↦ controlledSIRTraj β γ zeroControl (z 0) (z 1) t
    (∃ τ_star : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ z, 0 ≤ τ_star z) ∧
        switchingDPPLoss β γ μ u_ex u0_ex w_ex pts τ_star = 0) ∧
    (∀ τ_net : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ i, 0 ≤ τ_net (pts i)) →
      switchingDPPLoss β γ μ u_ex u0_ex w_ex pts τ_net = 0 →
      ∀ i : Fin N,
        u_ex (pts i) = bangBangObjective β γ μ (pts i) (τ_net (pts i)) ∧
        u_ex (pts i) = eradicationTimeVec β γ μ (bangBangControl (τ_net (pts i))) (pts i) ∧
        (pts i ∉ switchingRegion β γ μ →
          (∇ u0_ex (w_ex (pts i) (τ_net (pts i)))) 0 = 0)) := by
  intro u_ex u0_ex w_ex
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, fun τ_net hτ_nn hloss i ↦ ?_⟩
  · -- Construct `τ_star` pointwise on `Ω`: `0` unless `z ∈ Ω \ S`, where Corollary 6.2 applies:
    have hex_z : ∀ z : EuclideanSpace ℝ (Fin 2), ∃ τ ≥ 0,
        z ∈ sirOpenDomain μ →
          (u_ex z - τ - u0_ex (w_ex z τ)) ^ 2 +
            switchingPenalty β γ μ u0_ex w_ex z τ = 0 := fun z ↦ by
      by_cases hz_op : z ∈ sirOpenDomain μ
      · by_cases hz_sw : z ∈ switchingRegion β γ μ
        · refine ⟨0, le_rfl, fun _ ↦ ?_⟩
          have hu_eq := (mem_switchingRegion_iff.mp hz_sw).2
          have hpen0 : switchingPenalty β γ μ u0_ex w_ex z 0 = 0 := by
            unfold switchingPenalty
            exact Set.indicator_of_notMem (not_not.mpr hz_sw) _
          rw [hpen0, add_zero]
          have hw0 : w_ex z 0 = z := by
            dsimp only [w_ex]; rw [controlledSIRTraj_zero, stateVec_eta]
          dsimp only [u_ex, u0_ex]
          rw [hw0, sub_zero, hu_eq, sub_self, zero_pow (by norm_num)]
        · obtain ⟨τ_s, hτ_ioo, _, hu_obj, _, _, hgx0⟩ :=
            exists_optimal_switch_off_switchingRegion hβ hγ hμ ⟨hz_op, hz_sw⟩
          refine ⟨τ_s, hτ_ioo.1.le, fun _ ↦ ?_⟩
          have hpen0 : switchingPenalty β γ μ u0_ex w_ex z τ_s = 0 := by
            unfold switchingPenalty
            rw [Set.indicator_of_mem hz_sw]
            dsimp only [u0_ex, w_ex]; rw [hgx0]; norm_num
          have hdpp : u_ex z - τ_s - u0_ex (w_ex z τ_s) = 0 := by
            dsimp only [u_ex, u0_ex, w_ex]
            rw [hu_obj, bangBangObjective_def, eradicationTimeVec_def,
              controlledSIRS_def, controlledSIRI_def]
            ring
          rw [hdpp, hpen0]; norm_num
      · exact ⟨0, le_rfl, fun h ↦ (hz_op h).elim⟩
    choose τ_star hτ_nn hτ_zero using hex_z
    refine ⟨τ_star, hτ_nn, ?_⟩
    unfold switchingDPPLoss
    rw [Finset.sum_eq_zero fun i _ ↦ hτ_zero (pts i) (hpts i), mul_zero]
  · unfold switchingDPPLoss at hloss
    have hsum0 : ∑ j : Fin N,
        ((u_ex (pts j) - τ_net (pts j) - u0_ex (w_ex (pts j) (τ_net (pts j)))) ^ 2 +
          switchingPenalty β γ μ u0_ex w_ex (pts j) (τ_net (pts j))) = 0 :=
      (mul_eq_zero.mp hloss).resolve_left (inv_ne_zero hN_pos.ne')
    have hpen_nn : ∀ j : Fin N, 0 ≤ switchingPenalty β γ μ u0_ex w_ex (pts j) (τ_net (pts j)) :=
      fun j ↦ by unfold switchingPenalty; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) (hpen_nn j)] at hsum0
    have hi_zero := hsum0 i (Finset.mem_univ i)
    have hsq_nn := sq_nonneg (u_ex (pts i) - τ_net (pts i) - u0_ex (w_ex (pts i) (τ_net (pts i))))
    have hdpp_sq : (u_ex (pts i) - τ_net (pts i) - u0_ex (w_ex (pts i) (τ_net (pts i)))) ^ 2 = 0 :=
      le_antisymm (by linarith [hpen_nn i]) hsq_nn
    have hpen_i : switchingPenalty β γ μ u0_ex w_ex (pts i) (τ_net (pts i)) = 0 := by
      linarith
    have hdpp_eq : u_ex (pts i) = bangBangObjective β γ μ (pts i) (τ_net (pts i)) := by
      have hsub := sub_eq_zero.mp (sq_eq_zero_iff.mp hdpp_sq)
      dsimp only [u_ex, u0_ex, w_ex] at hsub ⊢
      rw [bangBangObjective_def]
      rw [eradicationTimeVec_def, ← controlledSIRS_def, ← controlledSIRI_def] at hsub
      linarith
    obtain ⟨hx_i, hy_i⟩ := mem_sirOpenDomain_iff.mp (hpts i)
    obtain ⟨hu_inf, _, _, _⟩ := minEradicationTime_eq_inf_bangBang hβ hγ hμ hx_i.le hy_i.le
    rw [stateVec_eta, ← minEradicationTimeVec_def] at hu_inf
    have hmin_i : bangBangObjective β γ μ (pts i) (τ_net (pts i)) =
        infBangBangTimeVec β γ μ (pts i) := by
      dsimp only [u_ex] at hdpp_eq; linarith
    obtain ⟨hτ_lt, _⟩ := minimizer_lt_uncontrolled_eradicationTime hβ hγ hμ (hpts i)
      (hτ_nn i) hmin_i
    have hbb_eq : u_ex (pts i) =
        eradicationTimeVec β γ μ (bangBangControl (τ_net (pts i))) (pts i) := by
      rw [hdpp_eq, eradicationTimeVec_def,
        eradicationTime_bangBangControl_eq hβ hγ hμ hx_i.le hy_i.le (hτ_nn i) hτ_lt.le,
        bangBangObjective_def]
    refine ⟨hdpp_eq, hbb_eq, fun hnot_sw ↦ ?_⟩
    unfold switchingPenalty at hpen_i
    rw [Set.indicator_of_mem hnot_sw] at hpen_i
    exact sq_eq_zero_iff.mp hpen_i

/-- **Quantitative Bang-Bang Suboptimality Bound under Approximate Surrogates**:
if $|\hat{u}(z) - u(z)| \le \varepsilon_u$,
$|\hat{u}^{r_0}(\hat{w}(z, \tau)) - u^{r_0}(S^0(\tau), I^0(\tau))| \le \varepsilon_0$, and the
DPP residual satisfies $|\hat{u}(z) - \tau - \hat{u}^{r_0}(\hat{w}(z, \tau))| \le
\varepsilon_{\mathrm{dpp}}$ ($\tau \ge 0$), then
$$0 \le G(z, \tau) - u(z) \le \varepsilon_u + \varepsilon_0 + \varepsilon_{\mathrm{dpp}}.$$ -/
theorem bangBangObjective_sub_min_le_of_approx {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirClosedDomain μ) {τ : ℝ} (hτ : 0 ≤ τ)
    {u_hat_z u0_hat_w ε_u ε_0 ε_dpp : ℝ}
    (hu_err : |u_hat_z - minEradicationTimeVec β γ μ z| ≤ ε_u)
    (hu0_err : |u0_hat_w - eradicationTime β γ μ immediateControl
        (controlledSIRS β γ zeroControl (z 0) (z 1) τ)
        (controlledSIRI β γ zeroControl (z 0) (z 1) τ)| ≤ ε_0)
    (hdpp_err : |u_hat_z - τ - u0_hat_w| ≤ ε_dpp) :
    0 ≤ bangBangObjective β γ μ z τ - minEradicationTimeVec β γ μ z ∧
      bangBangObjective β γ μ z τ - minEradicationTimeVec β γ μ z ≤
        ε_u + ε_0 + ε_dpp := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz
  obtain ⟨hu_inf, _, _, _⟩ := minEradicationTime_eq_inf_bangBang hβ hγ hμ hz0 hz1
  obtain ⟨_, _, _, hall0⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz le_rfl
  rw [stateVec_eta, ← minEradicationTimeVec_def] at hu_inf
  have hge := hall0 τ hτ
  refine ⟨by linarith, ?_⟩
  rw [bangBangObjective_def]
  linarith [(abs_le.mp hu_err).1, (abs_le.mp hu_err).2,
    (abs_le.mp hu0_err).1, (abs_le.mp hu0_err).2,
    (abs_le.mp hdpp_err).1, (abs_le.mp hdpp_err).2]

/-! ### 5. Section 5 Neural Architectures (`Real.tanh` Residual FFNN, `softplus`) and Full
Experimental Suite Non-Vacuity Witness (`main.tex:984-1132`) -/

/-- Smooth `softplus` output activation $\varsigma(x) = \ln(1 + e^x) > 0$ used in the final layer
of the switching-time network (`main.tex:1011`). -/
noncomputable def softplusActivation (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

/-- Single hidden residual block $h \mapsto h + \tanh_{\mathrm{coord}}(W h + b)$ of width
$W_{\mathrm{dim}}$ (`fig:ffnn`, `main.tex:991-998`). -/
noncomputable def tanhResidualBlock {W_dim : ℕ}
    (lin : EuclideanSpace ℝ (Fin W_dim) →L[ℝ] EuclideanSpace ℝ (Fin W_dim))
    (bias : EuclideanSpace ℝ (Fin W_dim))
    (h : EuclideanSpace ℝ (Fin W_dim)) : EuclideanSpace ℝ (Fin W_dim) :=
  h + WithLp.toLp 2 fun k : Fin W_dim ↦ Real.tanh ((lin h + bias) k)

/-- $C^\infty$ smoothness of `Real.tanh`, `softplusActivation` (together with strict positivity
$\varsigma(x) > 0$), and every `tanhResidualBlock` (`main.tex:997, 1011`). -/
theorem smooth_section5_architectures {W_dim : ℕ}
    (lin : EuclideanSpace ℝ (Fin W_dim) →L[ℝ] EuclideanSpace ℝ (Fin W_dim))
    (bias : EuclideanSpace ℝ (Fin W_dim)) :
    ContDiff ℝ ∞ Real.tanh ∧
      ContDiff ℝ ∞ softplusActivation ∧
      (∀ x : ℝ, 0 < softplusActivation x) ∧
      ContDiff ℝ ∞ (tanhResidualBlock lin bias) := by
  have htanh : ContDiff ℝ ∞ Real.tanh := by
    have heq : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  have hsoft : ContDiff ℝ ∞ softplusActivation :=
    (contDiff_const.add Real.contDiff_exp).log fun x ↦ by positivity
  have hsoft_pos : ∀ x : ℝ, 0 < softplusActivation x := fun x ↦
    Real.log_pos (by linarith [Real.exp_pos x])
  have hres : ContDiff ℝ ∞ (tanhResidualBlock lin bias) := by
    let eqv := EuclideanSpace.equiv (Fin W_dim) ℝ
    have hpi : ContDiff ℝ ∞
        (fun (h : EuclideanSpace ℝ (Fin W_dim)) (k : Fin W_dim) ↦
          Real.tanh ((lin h + bias) k)) := by
      rw [contDiff_pi]
      intro k
      have hcoord : ContDiff ℝ ∞ (fun h : EuclideanSpace ℝ (Fin W_dim) ↦ (lin h + bias) k) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin W_dim ↦ ℝ) k).contDiff.comp
          (eqv.contDiff.comp (lin.contDiff.add contDiff_const))
      exact htanh.comp hcoord
    unfold tanhResidualBlock
    exact contDiff_id.add (eqv.symm.contDiff.comp hpi)
  exact ⟨htanh, hsoft, hsoft_pos, hres⟩

/-- **Section 5 Full Experimental Suite Joint Non-Vacuity Theorem (`main.tex:984-1132`)**:
simultaneously instantiates the paper's exact experimental parameter configuration
$(\beta, \gamma, \mu, \ell_x, \ell_y, T, N_T, dt, N_x, N_y) =
(2, 10, 1/100, 20, 99/100, 5/2, 250, 1/100, 2, 20)$ across:
1. Unique viscosity solvability of $u$ on $\Omega$ (Theorem 1) and repaired scaled viscosity
   solvability on $\hat{\Omega}$ (`VariableScaling`);
2. Bang-bang optimal reduction (Theorem 2) at the Figure 6 test trajectories $(5, 1/2)$ and
   $(10, 1/2)$;
3. Zero-loss optimal switching solvability (`\eqref{eq:tau_dp_loss}`);
4. Classical RK4 order conditions with step $dt = T / N_T = 1/100$;
5. Repaired Theorem 3 polynomial NTK upper scaling bound for $(N_x, N_y) = (2, 20)$. -/
theorem section5_experimental_suite_nonvacuous :
    let β : ℝ := 2
    let γ : ℝ := 10
    let μ : ℝ := 1 / 100
    let ℓ_x : ℝ := 20
    let ℓ_y : ℝ := 99 / 100
    let T : ℝ := 5 / 2
    let N_T : ℕ := 250
    let dt : ℝ := T / N_T
    let N_x : ℝ := 2
    let N_y : ℝ := 20
    let pts : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![stateVec 5 (1 / 2), stateVec 10 (1 / 2)]
    dt = 1 / 100 ∧
      (∀ i, pts i ∈ computationalDomain μ ℓ_x ℓ_y ∩ sirOpenDomain μ) ∧
      IsHJBViscositySol β γ μ (minEradicationTimeVec β γ μ) ∧
      IsScaledHJBViscositySol β γ μ N_x N_y 0 0
        (scaledFun N_x N_y 0 0 (minEradicationTimeVec β γ μ)) ∧
      rk4Tableau.IsOrderThree ∧
      (∃ τ_star : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ z, 0 ≤ τ_star z) ∧
          switchingDPPLoss β γ μ (minEradicationTimeVec β γ μ)
            (eradicationTimeVec β γ μ immediateControl)
            (fun z t ↦ controlledSIRTraj β γ zeroControl (z 0) (z 1) t) pts τ_star = 0) ∧
      0 < ntkHomogPoly N_x N_y := by
  dsimp only
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hγ : (0 : ℝ) < 10 := by norm_num
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hNx : (0 : ℝ) < 2 := by norm_num
  have hNy : (0 : ℝ) < 20 := by norm_num
  have hpts_dom : ∀ i : Fin 2,
      (![stateVec 5 (1 / 2), stateVec 10 (1 / 2)] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i ∈
        computationalDomain (1 / 100) 20 (99 / 100) ∩ sirOpenDomain (1 / 100) := by
    intro i
    fin_cases i <;>
      simp [computationalDomain, mem_scaledRestrictedDomain_iff, mem_sirOpenDomain_iff] <;>
      norm_num
  have hpts_open : ∀ i : Fin 2,
      (![stateVec 5 (1 / 2), stateVec 10 (1 / 2)] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i ∈
        sirOpenDomain (1 / 100) := fun i ↦ (hpts_dom i).2
  exact ⟨by norm_num, hpts_dom,
    isHJBViscositySol_minEradicationTimeVec hβ hγ hμ,
    (isScaledHJBViscositySol_iff_recoverFun hNx hNy _).mpr
      (by rw [recoverFun_scaledFun hNx.ne' hNy.ne']
          exact isHJBViscositySol_minEradicationTimeVec hβ hγ hμ),
    rk4Tableau_consistency_and_order.2.2.1,
    (switchingDPPLoss_exact_optimality hβ hγ hμ (by norm_num) _ hpts_open).1,
    by rw [ntkHomogPoly_def]; norm_num⟩

end

end Papers.arxiv_2502_19890
