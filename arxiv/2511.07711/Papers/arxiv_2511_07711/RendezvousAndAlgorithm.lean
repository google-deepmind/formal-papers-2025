module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Arenas-Uribe, Hasan A. Poonawala,
   Jesse B. Hoagg, "Geometric Conditions for Lossless Convexification in Linear Optimal Control
   with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous",
   arXiv:2511.07711 (v3), https://arxiv.org/abs/2511.07711v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ClohessyWiltshire
public import PaperLib.Optimization.Control.ZeroOrderHold
public import PaperLib.Optimization.Convex.QuasiconvexBisection.Bisection
public import Papers.arxiv_2511_07711.PolytopeAndExamples

import Mathlib.Tactic.Linter.Style

/-!
# Spacecraft Rendezvous Dynamics, ZOH Discretization, and Time-Horizon Bisection

Formalizes Section 5 of `main.tex`
(`arXiv:2511.07711v3`):

- **Yamanaka–Ankersen (YA) relative orbital motion**: Keplerian orbital radius $r_c(\nu)$,
  angular momentum $h = \sqrt{\mu a (1 - e^2)}$, angular rate $\dot{\nu} = h / r_c^2$, the
  6-state LTV state matrix `yaStateMatrix` and 3-input matrix `yaInputMatrix`, exact reduction
  to Clohessy–Wiltshire (`Dynamics.cwGenerator`) in the circular-orbit limit $e = 0$, and
  unconditional controllability (`yaPair_isControllable`) via `Matrix.IsControllable`.
- **Zero-order hold (ZOH) discrete-time convex program (`prob:CP_Mayer_discrete`)**: augmented
  block matrices `augmentedStateMatrix` ($\hat{A}$) and `augmentedInputMatrix` ($\hat{B}$), ZOH
  discretization `zohAugmentedStateMat` ($\hat{A}_k$) and `zohAugmentedInputMat` ($\hat{B}_k$)
  via `Dynamics.zohStateMat` and `Dynamics.zohInputMat`, and discrete-time admissibility and
  optimality `IsDiscreteMayerCpAdmissible`, `IsDiscreteMayerCpFeasible`, `IsDiscreteMayerCpOptimal`.
- **Outer time-horizon bisection (`fig:bisection`)**: `bisectionStep` (via
  `Optimization.bisectionStep`), `bisectionRun` (via `Optimization.bisectionIter`),
  `bisectionOutput`, bracket ordering, width halving $(t_{\max} - t_{\min}) / 2^k$, feasibility
  and infeasibility invariants, termination guarantees (`bisectionRun_converges_of_pow`,
  `bisectionRun_exists_converges`), and verification of the Section 5.B rendezvous bracket
  $[100, 500]$ with tolerance $\varepsilon = 1.0$.
- **Discreteness metrics**: pointwise Euclidean distance `pointDiscretenessDistance` ($d(u_k)$)
  and normalized trajectory average `avgDiscretenessDistance` ($\bar{d}(u)$), proving
  nonnegativity and exact zero-characterization $d(u_k) = 0 \iff u_k \in \mathcal{U}$.

## Main declarations

- `keplerAngularMomentum`, `keplerOrbitalRadius`, `keplerTrueAnomalyRate`.
- `yaStateMatrix`, `yaInputMatrix`, `yaStateMatrix_circular_eq_cwGenerator`,
  `yaPair_isControllable`, `yaStateMatrix_continuousOn`, `rendezvousInputSet_satisfies_A1`,
  `rendezvousInputSet_minCost_le`, `rendezvousBoxStateSet`, `rendezvousInitState`,
  `rendezvousInitState_mem_box`.
- `augmentedStateMatrix`, `augmentedInputMatrix`, `zohAugmentedStateMat`, `zohAugmentedInputMat`.
- `IsDiscreteMayerCpAdmissible`, `IsDiscreteMayerCpFeasible`, `IsDiscreteMayerCpOptimal`.
- `bisectionStep`, `bisectionRun`, `bisectionOutput`, `bisectionRun_width`,
  `bisectionRun_upper_feasible`, `bisectionRun_converges_of_pow`,
  `bisectionRun_exists_converges`, `rendezvous_bisection_nine_steps`.
- `pointDiscretenessDistance`, `avgDiscretenessDistance`,
  `pointDiscretenessDistance_eq_zero_iff`, `avgDiscretenessDistance_eq_zero_iff`.

## Source correspondence

`main.tex` (`arXiv:2511.07711v3`, Section 5):
- Section 5 (`main.tex:436-468`): `keplerAngularMomentum`,
  `keplerOrbitalRadius`, `keplerTrueAnomalyRate`, `yaStateMatrix`, `yaInputMatrix`,
  `yaPair_isControllable`, `yaStateMatrix_continuousOn`, `rendezvousInputSet_satisfies_A1`.
- Section 5.A (Problem 4, `main.tex:481-566`):
  `zohAugmentedStateMat`, `zohAugmentedInputMat`, `IsDiscreteMayerCpAdmissible`,
  `bisectionRun`, `pointDiscretenessDistance`, `avgDiscretenessDistance`.
- Section 5.B (`main.tex:574`): `rendezvousInitState`,
  `rendezvousInitState_mem_box`, `rendezvous_bisection_nine_steps`.
- Section 5.C (`main.tex:614`): `rendezvousBoxStateSet`.

## Formalization notes

- In `main.tex` (line 565), $\bar{d}(u) = \frac{1}{N}
  \sum_{k=0}^N \frac{d(u_k)}{u_{\max}}$ sums $N + 1$ terms ($k = 0, \dots, N$) while dividing
  by $N$; `avgDiscretenessDistance` preserves the literal formula and requires $0 < N$ for
  zero-characterization.
-/

public section

namespace Papers.arxiv_2511_07711

open Set Finset
open scoped Matrix

/-! ### 1. Keplerian Orbit and Yamanaka–Ankersen Relative Motion Dynamics -/

section YamanakaAnkersen

/-- Specific orbital angular momentum $h = \sqrt{\mu a (1 - e^2)}$ of a Keplerian orbit with
gravitational parameter $\mu$, semimajor axis $a$, and eccentricity $e$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def keplerAngularMomentum (μGrav a e : ℝ) : ℝ :=
  Real.sqrt (μGrav * a * (1 - e ^ 2))

/-- Definitional unfolding of `keplerAngularMomentum`. -/
theorem keplerAngularMomentum_def (μGrav a e : ℝ) :
    keplerAngularMomentum μGrav a e = Real.sqrt (μGrav * a * (1 - e ^ 2)) := rfl

/-- Instantaneous orbital radius $r_c(\nu) = \frac{a(1 - e^2)}{1 + e\cos\nu}$ of the chief
spacecraft at true anomaly $\nu$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def keplerOrbitalRadius (a e ν : ℝ) : ℝ :=
  a * (1 - e ^ 2) / (1 + e * Real.cos ν)

/-- Definitional unfolding of `keplerOrbitalRadius`. -/
theorem keplerOrbitalRadius_def (a e ν : ℝ) :
    keplerOrbitalRadius a e ν = a * (1 - e ^ 2) / (1 + e * Real.cos ν) := rfl

/-- Positivity of `keplerOrbitalRadius` for $a > 0$ and $|e| < 1$. -/
lemma keplerOrbitalRadius_pos {a e : ℝ} (ha : 0 < a) (he : |e| < 1) (ν : ℝ) :
    0 < keplerOrbitalRadius a e ν := by
  rw [keplerOrbitalRadius_def]
  have he_sq : e ^ 2 < 1 := by nlinarith [abs_lt.mp he]
  have hcos : |e * Real.cos ν| < 1 := by
    rw [abs_mul]
    calc
      |e| * |Real.cos ν| ≤ |e| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ν) (abs_nonneg e)
      _ = |e| := mul_one _
      _ < 1 := he
  exact div_pos (mul_pos ha (sub_pos.mpr he_sq)) (by linarith [abs_lt.mp hcos])

/-- True anomaly rate $\dot{\nu} = h / r_c^2$ of the chief spacecraft. -/
@[expose, nolint defsWithUnderscore]
noncomputable def keplerTrueAnomalyRate (μGrav a e ν : ℝ) : ℝ :=
  keplerAngularMomentum μGrav a e / (keplerOrbitalRadius a e ν) ^ 2

/-- Definitional unfolding of `keplerTrueAnomalyRate`. -/
theorem keplerTrueAnomalyRate_def (μGrav a e ν : ℝ) :
    keplerTrueAnomalyRate μGrav a e ν =
      keplerAngularMomentum μGrav a e / (keplerOrbitalRadius a e ν) ^ 2 := rfl

/-- Yamanaka–Ankersen $6 \times 6$ relative motion state matrix $A(t)$ in the Hill frame
(radial, along-track, cross-track position and velocity). -/
@[expose, nolint defsWithUnderscore]
noncomputable def yaStateMatrix (νDot νDDot μGrav rc : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 3 then 1
    else if i.1 = 1 ∧ j.1 = 4 then 1
    else if i.1 = 2 ∧ j.1 = 5 then 1
    else if i.1 = 3 ∧ j.1 = 0 then νDot ^ 2 + 2 * μGrav / rc ^ 3
    else if i.1 = 3 ∧ j.1 = 1 then νDDot
    else if i.1 = 3 ∧ j.1 = 4 then 2 * νDot
    else if i.1 = 4 ∧ j.1 = 0 then -νDDot
    else if i.1 = 4 ∧ j.1 = 1 then νDot ^ 2 - μGrav / rc ^ 3
    else if i.1 = 4 ∧ j.1 = 3 then -2 * νDot
    else if i.1 = 5 ∧ j.1 = 2 then -(μGrav / rc ^ 3)
    else 0

/-- Definitional unfolding of `yaStateMatrix`. -/
theorem yaStateMatrix_def (νDot νDDot μGrav rc : ℝ) :
    yaStateMatrix νDot νDDot μGrav rc =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 3 then 1
        else if i.1 = 1 ∧ j.1 = 4 then 1
        else if i.1 = 2 ∧ j.1 = 5 then 1
        else if i.1 = 3 ∧ j.1 = 0 then νDot ^ 2 + 2 * μGrav / rc ^ 3
        else if i.1 = 3 ∧ j.1 = 1 then νDDot
        else if i.1 = 3 ∧ j.1 = 4 then 2 * νDot
        else if i.1 = 4 ∧ j.1 = 0 then -νDDot
        else if i.1 = 4 ∧ j.1 = 1 then νDot ^ 2 - μGrav / rc ^ 3
        else if i.1 = 4 ∧ j.1 = 3 then -2 * νDot
        else if i.1 = 5 ∧ j.1 = 2 then -(μGrav / rc ^ 3)
        else 0 := rfl

/-- Entrywise evaluation of `yaStateMatrix`. -/
@[simp, grind =]
lemma yaStateMatrix_apply (νDot νDDot μGrav rc : ℝ) (i j : Fin 6) :
    yaStateMatrix νDot νDDot μGrav rc i j =
      if i.1 = 0 ∧ j.1 = 3 then 1
      else if i.1 = 1 ∧ j.1 = 4 then 1
      else if i.1 = 2 ∧ j.1 = 5 then 1
      else if i.1 = 3 ∧ j.1 = 0 then νDot ^ 2 + 2 * μGrav / rc ^ 3
      else if i.1 = 3 ∧ j.1 = 1 then νDDot
      else if i.1 = 3 ∧ j.1 = 4 then 2 * νDot
      else if i.1 = 4 ∧ j.1 = 0 then -νDDot
      else if i.1 = 4 ∧ j.1 = 1 then νDot ^ 2 - μGrav / rc ^ 3
      else if i.1 = 4 ∧ j.1 = 3 then -2 * νDot
      else if i.1 = 5 ∧ j.1 = 2 then -(μGrav / rc ^ 3)
      else 0 := rfl

/-- Yamanaka–Ankersen $6 \times 3$ thruster acceleration input matrix $B = \begin{bmatrix} 0 \\
I_3 \end{bmatrix}$. -/
@[expose, nolint defsWithUnderscore]
def yaInputMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 3 then 1 else 0

/-- Definitional unfolding of `yaInputMatrix`. -/
theorem yaInputMatrix_def :
    yaInputMatrix = Matrix.of fun i j ↦ if i.1 = j.1 + 3 then 1 else 0 := rfl

/-- Entrywise evaluation of `yaInputMatrix`. -/
@[simp, grind =]
lemma yaInputMatrix_apply (i : Fin 6) (j : Fin 3) :
    yaInputMatrix i j = if i.1 = j.1 + 3 then 1 else 0 := rfl

/-- `yaInputMatrix` coincides with `Dynamics.cwThrustInputMat 1`. -/
lemma yaInputMatrix_eq_cwThrustInputMat :
    yaInputMatrix = Dynamics.cwThrustInputMat 1 := by
  ext i j
  simp [yaInputMatrix_apply, Dynamics.cwThrustInputMat_apply]

/-- Circular-orbit specialization ($e = 0$, $\ddot{\nu} = 0$, $r_c = a$, $\dot{\nu} = \gamma =
\sqrt{\mu / a^3}$): `yaStateMatrix` reduces identically to `Dynamics.cwGenerator γ`. -/
theorem yaStateMatrix_circular_eq_cwGenerator {μGrav a : ℝ} (hμ : 0 ≤ μGrav) (ha : 0 < a) (ν : ℝ) :
    let γ : ℝ := Real.sqrt (μGrav / a ^ 3)
    yaStateMatrix (keplerTrueAnomalyRate μGrav a 0 ν) 0 μGrav (keplerOrbitalRadius a 0 ν) =
      Dynamics.cwGenerator γ := by
  intro γ
  have hrc : keplerOrbitalRadius a 0 ν = a := by
    simp [keplerOrbitalRadius_def]
  have hrate : keplerTrueAnomalyRate μGrav a 0 ν = γ := by
    rw [keplerTrueAnomalyRate_def, keplerAngularMomentum_def, hrc]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one]
    have ha_sq : a ^ 2 = Real.sqrt (a ^ 4) := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg a)]
    rw [ha_sq, ← Real.sqrt_div (mul_nonneg hμ ha.le)]
    congr 1
    field_simp [ha.ne']
  have hγ_sq : γ ^ 2 = μGrav / a ^ 3 :=
    Real.sq_sqrt (div_nonneg hμ (pow_nonneg ha.le 3))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yaStateMatrix_apply, Dynamics.cwGenerator_apply, hrc, hrate, hγ_sq]
  ring

/-- **Unconditional instantaneous controllability of the Yamanaka–Ankersen pair**: for all
orbital parameters $(\dot{\nu}, \ddot{\nu}, \mu, r_c) \in \mathbb{R}^4$, the pair
`(yaStateMatrix νDot νDDot μGrav rc, yaInputMatrix)` is controllable (`Matrix.IsControllable`),
steering any state to any target in 2 discrete steps. -/
theorem yaPair_isControllable (νDot νDDot μGrav rc : ℝ) :
    Matrix.IsControllable (yaStateMatrix νDot νDDot μGrav rc) yaInputMatrix := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  intro x
  let A := yaStateMatrix νDot νDDot μGrav rc
  let B := yaInputMatrix
  let u₀ : Fin 3 → ℝ := fun j ↦ x ⟨j.1, by omega⟩
  let w : Fin 6 → ℝ := A *ᵥ (B *ᵥ u₀)
  let u₁ : Fin 3 → ℝ := fun j ↦ x (Fin.natAdd 3 j) - w (Fin.natAdd 3 j)
  refine ⟨2, fun k ↦ if k = 0 then u₀ else u₁, ?_⟩
  have hw_top : ∀ j : Fin 3, w ⟨j.1, by omega⟩ = u₀ j := by
    intro j
    fin_cases j <;>
      simp [w, A, B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        Fin.sum_univ_three, yaStateMatrix_apply, yaInputMatrix_apply]
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
  simp only [Matrix.mulVec_zero, zero_add, ↓reduceIte, one_ne_zero]
  ext i
  fin_cases i <;>
    simp [w, u₀, u₁, A, B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Fin.sum_univ_three, yaStateMatrix_apply, yaInputMatrix_apply]

/-- Continuity of the time-varying Yamanaka–Ankersen state matrix $A(t)$ on $[0, t_f]$ for
continuous orbital anomaly trajectories $\nu, \dot{\nu}, \ddot{\nu}$ with $a > 0$ and
$|e| < 1$. -/
theorem yaStateMatrix_continuousOn {μGrav a e tf : ℝ} (ha : 0 < a) (he : |e| < 1)
    {ν νDot νDDot : ℝ → ℝ}
    (hν : ContinuousOn ν (Set.Icc 0 tf))
    (hνDot : ContinuousOn νDot (Set.Icc 0 tf))
    (hνDDot : ContinuousOn νDDot (Set.Icc 0 tf)) :
    ContinuousOn
      (fun t ↦ yaStateMatrix (νDot t) (νDDot t) μGrav (keplerOrbitalRadius a e (ν t)))
      (Set.Icc 0 tf) := by
  have hcos_ne : ∀ t, 1 + e * Real.cos (ν t) ≠ 0 := by
    intro t
    have hcos : |e * Real.cos (ν t)| < 1 := by
      rw [abs_mul]
      calc
        |e| * |Real.cos (ν t)| ≤ |e| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg e)
        _ = |e| := mul_one _
        _ < 1 := he
    linarith [abs_lt.mp hcos]
  have hrc_cont : ContinuousOn (fun t ↦ keplerOrbitalRadius a e (ν t)) (Set.Icc 0 tf) := by
    simp only [keplerOrbitalRadius_def]
    refine ContinuousOn.div continuousOn_const ?_ (fun t _ ↦ hcos_ne t)
    exact continuousOn_const.add
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hν))
  have hrc3_cont : ContinuousOn (fun t ↦ (keplerOrbitalRadius a e (ν t)) ^ 3) (Set.Icc 0 tf) :=
    hrc_cont.pow 3
  have hrc3_ne : ∀ t ∈ Set.Icc 0 tf, (keplerOrbitalRadius a e (ν t)) ^ 3 ≠ 0 :=
    fun t _ ↦ pow_ne_zero 3 (keplerOrbitalRadius_pos ha he (ν t)).ne'
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [yaStateMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, one_ne_zero,
      Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte]
  all_goals first
    | exact continuousOn_const
    | exact hνDDot
    | exact hνDDot.neg
    | exact continuousOn_const.mul hνDot
    | exact (ContinuousOn.div continuousOn_const hrc3_cont hrc3_ne).neg
    | exact (hνDot.pow 2).add (ContinuousOn.div continuousOn_const hrc3_cont hrc3_ne)
    | exact (hνDot.pow 2).sub (ContinuousOn.div continuousOn_const hrc3_cont hrc3_ne)

/-- The 3-axis cold-gas thruster input set $\mathcal{U} = \{-0.05, 0, 0.05\}^3$ of Section 5
(`boxInputSet 3 (1 / 20)`) satisfies Assumption (A1). -/
theorem rendezvousInputSet_satisfies_A1 :
    AssumptionA1 (boxInputSet 3 (1 / 20)) (boxInputSet_nonempty 3 (1 / 20)) l1Norm :=
  boxInputSet_satisfies_A1 3 (by norm_num)

/-- Minimum $\ell^1$ cost lower bound $c_{\min}(\mathcal{U}) \le \|u\|_1$ for the
rendezvous thruster set $\mathcal{U} = \{-0.05, 0, 0.05\}^3$. -/
lemma rendezvousInputSet_minCost_le (u : EuclideanSpace ℝ (Fin 3)) :
    minCost (boxInputSet 3 (1 / 20)) (boxInputSet_nonempty 3 (1 / 20)) l1Norm ≤ l1Norm u :=
  boxInputSet_minCost_le 3 (1 / 20) u

/-- Initial-condition box $\mathcal{X}_0 = \{x \in \mathbb{R}^6 : \|r\|_\infty \le 500,\,
\|v\|_\infty \le 5\}$ from Section 5.C (`main.tex:614`). -/
@[expose, nolint defsWithUnderscore]
def rendezvousBoxStateSet : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | (∀ i : Fin 3, |x ⟨i.1, by omega⟩| ≤ 500) ∧ (∀ i : Fin 3, |x (Fin.natAdd 3 i)| ≤ 5)}

/-- Definitional unfolding of `rendezvousBoxStateSet`. -/
theorem rendezvousBoxStateSet_def :
    rendezvousBoxStateSet =
      {x : EuclideanSpace ℝ (Fin 6) |
        (∀ i : Fin 3, |x ⟨i.1, by omega⟩| ≤ 500) ∧
          (∀ i : Fin 3, |x (Fin.natAdd 3 i)| ≤ 5)} := rfl

/-- Nominal rendezvous initial state $r_0 = [-100, -500, -100]\,\mathrm{m}$,
$v_0 = [0, 0, 0]\,\mathrm{m/s}$ from Section 5.B (`main.tex:574`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rendezvousInitState : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-100, -500, -100, 0, 0, 0]

/-- Definitional unfolding of `rendezvousInitState`. -/
theorem rendezvousInitState_def :
    rendezvousInitState = WithLp.toLp 2 ![-100, -500, -100, 0, 0, 0] := rfl

/-- The nominal rendezvous initial state lies inside $\mathcal{X}_0$. -/
lemma rendezvousInitState_mem_box : rendezvousInitState ∈ rendezvousBoxStateSet := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    simp [rendezvousInitState_def, Fin.natAdd] <;>
    norm_num

end YamanakaAnkersen

/-! ### 2. Augmented System Matrices and Zero-Order Hold Discretization (Problem 4) -/

section DiscreteTimeZOH

/-- Augmented $(n + 1) \times (n + 1)$ state matrix $\hat{A} = \begin{bmatrix} A & 0 \\ 0 & 0
\end{bmatrix}$ (`main.tex:225`). -/
@[expose, nolint defsWithUnderscore]
def augmentedStateMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Definitional unfolding of `augmentedStateMatrix`. -/
theorem augmentedStateMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    augmentedStateMatrix A =
      Matrix.of fun i j ↦
        if hi : i.1 < n then
          if hj : j.1 < n then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0 := rfl

/-- Augmented $(n + 1) \times (m + 1)$ input matrix $\hat{B} = \begin{bmatrix} B & 0 \\ 0 & 1
\end{bmatrix}$ (`main.tex:228`). -/
@[expose, nolint defsWithUnderscore]
def augmentedInputMatrix {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < m then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 = m then 1 else 0

/-- Definitional unfolding of `augmentedInputMatrix`. -/
theorem augmentedInputMatrix_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    augmentedInputMatrix B =
      Matrix.of fun i j ↦
        if hi : i.1 < n then
          if hj : j.1 < m then B ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if j.1 = m then 1 else 0 := rfl

/-- Zero-order hold discrete-time augmented state transition matrix $\hat{A}_k =
\exp(\hat{A}(t_k)\Delta t)$ via `Dynamics.zohStateMat`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zohAugmentedStateMat {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (tk Δt : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Dynamics.zohStateMat (augmentedStateMatrix (A tk)) Δt

/-- Definitional unfolding of `zohAugmentedStateMat`. -/
theorem zohAugmentedStateMat_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (tk Δt : ℝ) :
    zohAugmentedStateMat A tk Δt =
      Dynamics.zohStateMat (augmentedStateMatrix (A tk)) Δt := rfl

/-- Zero-order hold discrete-time augmented input matrix $\hat{B}_k =
\left(\int_0^{\Delta t} \exp(\hat{A}(t_k)\tau)\,d\tau\right)\hat{B}(t_k)$ via
`Dynamics.zohInputMat`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zohAugmentedInputMat {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tk Δt : ℝ) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ :=
  Dynamics.zohInputMat (augmentedStateMatrix (A tk)) (augmentedInputMatrix (B tk)) Δt

/-- Definitional unfolding of `zohAugmentedInputMat`. -/
theorem zohAugmentedInputMat_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tk Δt : ℝ) :
    zohAugmentedInputMat A B tk Δt =
      Dynamics.zohInputMat (augmentedStateMatrix (A tk)) (augmentedInputMatrix (B tk)) Δt := rfl

/-- At $\Delta t = 0$, $\hat{A}_k = I$ and $\hat{B}_k = 0$. -/
lemma zohAugmented_zero_step {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tk : ℝ) :
    zohAugmentedStateMat A tk 0 = 1 ∧ zohAugmentedInputMat A B tk 0 = 0 :=
  ⟨Dynamics.zohStateMat_zero _, Dynamics.zohInputMat_zero _ _⟩

/-- Every ZOH state transition matrix $\hat{A}_k$ is invertible with inverse
`zohAugmentedStateMat A tk (-Δt)`. -/
lemma zohAugmentedStateMat_inv {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (tk Δt : ℝ) :
    (zohAugmentedStateMat A tk Δt)⁻¹ = zohAugmentedStateMat A tk (-Δt) :=
  Dynamics.zohStateMat_inv _ Δt

/-- Stacking $(x, x_c) \in \mathbb{R}^n \times \mathbb{R}$ into `Fin (n + 1) → ℝ`. -/
@[nolint defsWithUnderscore]
def packAugmentedVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (xc : ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if hi : i.1 < n then x ⟨i.1, hi⟩ else xc

/-- Admissibility for the Discrete-time Mayer-form Convex Problem (`prob:CP_Mayer_discrete`,
Eqs. (13a)–(13e), `main.tex:488-496`) on an $N$-step uniform grid with $\Delta t = t_f / N$ and
$t_k = k \Delta t$. -/
@[nolint defsWithUnderscore]
def IsDiscreteMayerCpAdmissible {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ) (N : ℕ)
    (xInit xf : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (xcSeq : ℕ → ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin m)) (μSeq : ℕ → ℝ) : Prop :=
  let Δt : ℝ := tf / (N : ℝ)
  xSeq 0 = xInit ∧ xSeq N = xf ∧ xcSeq 0 = 0 ∧
    ∀ k < N,
      (uSeq k, μSeq k) ∈ relaxedAugmentedSet Uset hU ψ ∧
      packAugmentedVec (xSeq (k + 1)) (xcSeq (k + 1)) =
        zohAugmentedStateMat A ((k : ℝ) * Δt) Δt *ᵥ packAugmentedVec (xSeq k) (xcSeq k) +
          zohAugmentedInputMat A B ((k : ℝ) * Δt) Δt *ᵥ packAugmentedVec (uSeq k) (μSeq k)

/-- Feasibility of Problem 4 (`prob:CP_Mayer_discrete`) at time horizon $t_f$. -/
@[nolint defsWithUnderscore]
def IsDiscreteMayerCpFeasible {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ) (N : ℕ)
    (xInit xf : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ xSeq xcSeq uSeq μSeq,
    IsDiscreteMayerCpAdmissible A B Uset hU ψ tf N xInit xf xSeq xcSeq uSeq μSeq

/-- Global optimality for Problem 4 (`prob:CP_Mayer_discrete`), minimizing $x_{c,N}$. -/
@[nolint defsWithUnderscore]
def IsDiscreteMayerCpOptimal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ) (N : ℕ)
    (xInit xf : EuclideanSpace ℝ (Fin n))
    (xStar : ℕ → EuclideanSpace ℝ (Fin n)) (xcStar : ℕ → ℝ)
    (uStar : ℕ → EuclideanSpace ℝ (Fin m)) (μStar : ℕ → ℝ) : Prop :=
  IsDiscreteMayerCpAdmissible A B Uset hU ψ tf N xInit xf xStar xcStar uStar μStar ∧
    ∀ xSeq xcSeq uSeq μSeq,
      IsDiscreteMayerCpAdmissible A B Uset hU ψ tf N xInit xf xSeq xcSeq uSeq μSeq →
      xcStar N ≤ xcSeq N

end DiscreteTimeZOH

/-! ### 3. Outer Time-Horizon Bisection Algorithm (`fig:bisection`) -/

section BisectionAlgorithm

open PaperLib

/-- One step of the outer bisection loop (`fig:bisection`): evaluates `feasible` at the midpoint
$t_{\mathrm{mid}} = (t_\ell + t_u) / 2$ and sets $t_u \leftarrow t_{\mathrm{mid}}$ if feasible or
$t_\ell \leftarrow t_{\mathrm{mid}}$ otherwise, via `Optimization.bisectionStep`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev bisectionStep (feasible : ℝ → Prop) (bounds : ℝ × ℝ) : ℝ × ℝ :=
  Optimization.bisectionStep feasible bounds

/-- $k$ iterations of the outer bisection loop starting from $(t_{\min}, t_{\max})$, via
`Optimization.bisectionIter`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev bisectionRun (feasible : ℝ → Prop) (k : ℕ) (tMin tMax : ℝ) : ℝ × ℝ :=
  Optimization.bisectionIter feasible tMin tMax k

/-- Output horizon $t_f^* = t_u^{(k)}$ returned by `bisectionRun`. -/
@[nolint defsWithUnderscore]
noncomputable def bisectionOutput (feasible : ℝ → Prop) (k : ℕ) (tMin tMax : ℝ) : ℝ :=
  (bisectionRun feasible k tMin tMax).2

/-- Bracket ordering invariant: if $t_{\min} \le t_{\max}$, then $t_\ell^{(k)} \le t_u^{(k)}$
for every iteration $k \in \mathbb{N}$. -/
theorem bisectionRun_order (feasible : ℝ → Prop) {tMin tMax : ℝ} (hle : tMin ≤ tMax) (k : ℕ) :
    (bisectionRun feasible k tMin tMax).1 ≤ (bisectionRun feasible k tMin tMax).2 :=
  Optimization.bisectionIter_fst_le_snd feasible hle k

/-- Exact geometric width halving: $t_u^{(k)} - t_\ell^{(k)} = (t_{\max} - t_{\min}) / 2^k$. -/
theorem bisectionRun_width (feasible : ℝ → Prop) (tMin tMax : ℝ) (k : ℕ) :
    (bisectionRun feasible k tMin tMax).2 - (bisectionRun feasible k tMin tMax).1 =
      (tMax - tMin) / (2 : ℝ) ^ k :=
  Optimization.bisectionIter_width feasible tMin tMax k

/-- Upper-endpoint feasibility invariant: if `feasible tMax` holds initially, then
`feasible (bisectionOutput feasible k tMin tMax)` holds for every $k \in \mathbb{N}$. -/
theorem bisectionRun_upper_feasible (feasible : ℝ → Prop)
    {tMin tMax : ℝ} (hfeas : feasible tMax) (k : ℕ) :
    feasible (bisectionOutput feasible k tMin tMax) := by
  dsimp only [bisectionOutput, bisectionRun]
  induction k with
  | zero =>
    rw [Optimization.bisectionIter_zero]
    exact hfeas
  | succ k ih =>
    rw [Optimization.bisectionIter_succ]
    set lu := Optimization.bisectionIter feasible tMin tMax k
    by_cases hmid : feasible ((lu.1 + lu.2) / 2)
    · rw [Optimization.bisectionStep_of_pos hmid]
      exact hmid
    · rw [Optimization.bisectionStep_of_neg hmid]
      exact ih

/-- Lower-endpoint infeasibility invariant: if `¬ feasible tMin` holds initially, then
`¬ feasible (bisectionRun feasible k tMin tMax).1` holds for every $k \in \mathbb{N}$. -/
theorem bisectionRun_lower_infeasible (feasible : ℝ → Prop)
    {tMin tMax : ℝ} (hinfeas : ¬ feasible tMin) (k : ℕ) :
    ¬ feasible (bisectionRun feasible k tMin tMax).1 := by
  dsimp only [bisectionRun]
  induction k with
  | zero =>
    rw [Optimization.bisectionIter_zero]
    exact hinfeas
  | succ k ih =>
    rw [Optimization.bisectionIter_succ]
    set lu := Optimization.bisectionIter feasible tMin tMax k
    by_cases hmid : feasible ((lu.1 + lu.2) / 2)
    · rw [Optimization.bisectionStep_of_pos hmid]
      exact ih
    · rw [Optimization.bisectionStep_of_neg hmid]
      exact hmid

/-- Convergence tolerance guarantee: if $0 < \varepsilon$, $t_{\min} \le t_{\max}$, and
$t_{\max} - t_{\min} \le \varepsilon \cdot 2^k$, then $t_u^{(k)} - t_\ell^{(k)} \le \varepsilon$. -/
theorem bisectionRun_converges_of_pow (feasible : ℝ → Prop)
    {tMin tMax ε : ℝ} {k : ℕ} (hwidth : tMax - tMin ≤ ε * (2 : ℝ) ^ k) :
    (bisectionRun feasible k tMin tMax).2 - (bisectionRun feasible k tMin tMax).1 ≤ ε := by
  rw [bisectionRun_width, div_le_iff₀ (by positivity)]
  exact hwidth

/-- Existence of finite termination step $k \in \mathbb{N}$ achieving strict bracket width
$t_u^{(k)} - t_\ell^{(k)} < \varepsilon$ for any $\varepsilon > 0$. -/
theorem bisectionRun_exists_converges (feasible : ℝ → Prop) (tMin tMax : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (bisectionRun feasible k tMin tMax).2 - (bisectionRun feasible k tMin tMax).1 < ε :=
  Optimization.exists_bisectionIter_width_lt feasible tMin tMax hε

/-- Verification of the Section 5.B (`subsec:validation`) bisection bracket $[100, 500]$ with
tolerance $\varepsilon = 1.0$: after $k = 9$ iterations the bracket width is $400 / 512 = 0.78125
\le 1.0$, $t_f = 192.1875 = 100 + 118 \cdot (400 / 512)$ is an exact dyadic grid point, and for
every $k < 9$ the bracket width strictly exceeds $1.0$. -/
theorem rendezvous_bisection_nine_steps (feasible : ℝ → Prop) :
    (bisectionRun feasible 9 100 500).2 - (bisectionRun feasible 9 100 500).1 = 25 / 32 ∧
      (25 : ℝ) / 32 ≤ 1 ∧
      (192.1875 : ℝ) = 100 + 118 * ((500 - 100) / (2 : ℝ) ^ 9) ∧
      ∀ k < 9, 1 < (bisectionRun feasible k 100 500).2 - (bisectionRun feasible k 100 500).1 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [bisectionRun_width]
    norm_num
  · intro k hk
    interval_cases k <;> rw [bisectionRun_width] <;> norm_num

end BisectionAlgorithm

/-! ### 4. Control Discreteness Metrics (Section 5.A) -/

section DiscretenessMetrics

/-- Pointwise Euclidean distance $d(u) = \min_{\zeta \in \mathcal{U}} \|u - \zeta\|_2$ from a
relaxed control vector $u$ to the discrete input set $\mathcal{U}$ (`main.tex:564`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pointDiscretenessDistance {U : Type*} [NormedAddCommGroup U]
    (Uset : Finset U) (hU : Uset.Nonempty) (u : U) : ℝ :=
  Uset.inf' hU (fun ζ ↦ ‖u - ζ‖)

/-- Definitional unfolding of `pointDiscretenessDistance`. -/
theorem pointDiscretenessDistance_def {U : Type*} [NormedAddCommGroup U]
    (Uset : Finset U) (hU : Uset.Nonempty) (u : U) :
    pointDiscretenessDistance Uset hU u = Uset.inf' hU (fun ζ ↦ ‖u - ζ‖) := rfl

/-- Nonnegativity $0 \le d(u)$. -/
lemma pointDiscretenessDistance_nonneg {U : Type*} [NormedAddCommGroup U]
    (Uset : Finset U) (hU : Uset.Nonempty) (u : U) :
    0 ≤ pointDiscretenessDistance Uset hU u := by
  rw [pointDiscretenessDistance_def, Finset.le_inf'_iff]
  intro ζ _
  exact norm_nonneg _

/-- Exact discrete-membership characterization: $d(u) = 0 \iff u \in \mathcal{U}$. -/
@[simp, grind =]
theorem pointDiscretenessDistance_eq_zero_iff {U : Type*} [NormedAddCommGroup U]
    {Uset : Finset U} {hU : Uset.Nonempty} {u : U} :
    pointDiscretenessDistance Uset hU u = 0 ↔ u ∈ Uset := by
  constructor
  · intro h0
    obtain ⟨ζ, hζ, hmin⟩ := Finset.exists_mem_eq_inf' hU (fun ζ ↦ ‖u - ζ‖)
    rw [← pointDiscretenessDistance_def, h0] at hmin
    have huζ : u = ζ := sub_eq_zero.mp (norm_eq_zero.mp hmin.symm)
    rwa [huζ]
  · intro hu
    refine le_antisymm ?_ (pointDiscretenessDistance_nonneg Uset hU u)
    calc
      pointDiscretenessDistance Uset hU u ≤ ‖u - u‖ := Finset.inf'_le (fun ζ ↦ ‖u - ζ‖) hu
      _ = 0 := by simp

/-- Normalized average discreteness distance $\bar{d}(u) = \frac{1}{N} \sum_{k=0}^N
\frac{d(u_k)}{u_{\max}}$ (`main.tex:565`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def avgDiscretenessDistance {U : Type*} [NormedAddCommGroup U]
    (Uset : Finset U) (hU : Uset.Nonempty) (uMax : ℝ) (N : ℕ) (uSeq : ℕ → U) : ℝ :=
  ((Finset.range (N + 1)).sum fun k ↦ pointDiscretenessDistance Uset hU (uSeq k) / uMax) / (N : ℝ)

/-- Definitional unfolding of `avgDiscretenessDistance`. -/
theorem avgDiscretenessDistance_def {U : Type*} [NormedAddCommGroup U]
    (Uset : Finset U) (hU : Uset.Nonempty) (uMax : ℝ) (N : ℕ) (uSeq : ℕ → U) :
    avgDiscretenessDistance Uset hU uMax N uSeq =
      ((Finset.range (N + 1)).sum fun k ↦ pointDiscretenessDistance Uset hU (uSeq k) / uMax) /
        (N : ℝ) := rfl

/-- Nonnegativity $0 \le \bar{d}(u)$ when $0 < u_{\max}$. -/
lemma avgDiscretenessDistance_nonneg {U : Type*} [NormedAddCommGroup U]
    (Uset : Finset U) (hU : Uset.Nonempty) {uMax : ℝ} (huMax : 0 < uMax)
    (N : ℕ) (uSeq : ℕ → U) :
    0 ≤ avgDiscretenessDistance Uset hU uMax N uSeq := by
  rw [avgDiscretenessDistance_def]
  refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Nat.cast_nonneg N)
  exact div_nonneg (pointDiscretenessDistance_nonneg Uset hU (uSeq k)) huMax.le

/-- Exact discrete-trajectory characterization: for $0 < u_{\max}$ and $0 < N$, $\bar{d}(u) = 0$
if and only if $u_k \in \mathcal{U}$ for every $k \in \{0, \dots, N\}$. -/
theorem avgDiscretenessDistance_eq_zero_iff {U : Type*} [NormedAddCommGroup U]
    {Uset : Finset U} {hU : Uset.Nonempty} {uMax : ℝ} (huMax : 0 < uMax)
    {N : ℕ} (hN : 0 < N) {uSeq : ℕ → U} :
    avgDiscretenessDistance Uset hU uMax N uSeq = 0 ↔ ∀ k ≤ N, uSeq k ∈ Uset := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [avgDiscretenessDistance_def, div_eq_zero_iff]
  simp only [hN_pos.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    div_nonneg (pointDiscretenessDistance_nonneg Uset hU (uSeq k)) huMax.le)]
  simp only [Finset.mem_range, Nat.lt_succ_iff, div_eq_zero_iff, huMax.ne', or_false,
    pointDiscretenessDistance_eq_zero_iff]

end DiscretenessMetrics

end Papers.arxiv_2511_07711
