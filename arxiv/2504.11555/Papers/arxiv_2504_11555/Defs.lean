module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.TimeVaryingObservability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Linear Dynamical Systems with Bilinear Observations, Kalman Filter, and LQG Policy

Core definitions and algebraic properties for finite-horizon quadratic optimal control of linear
dynamical systems with bilinear observations ($\mathrm{LDS\text{-}BO}(A, B, C_0, C_1, \dots, C_p)$)
built directly on canonical `Matrix`, `Matrix.riccatiStep`, `Matrix.lqrGain`,
`ProbabilityTheory.predictorKalmanGain`, and `ProbabilityTheory.kalmanCovarianceStep` carriers:

1. **Bilinear observation dynamics and quadratic cost**: input-dependent observation matrix
   `bilinearObsMatrix`, information history `InfoHistory`, admissible feedback policies
   `AdmissiblePolicy`, `IsMeasurableAdmissiblePolicy`, closed-loop trajectories `ldsboState` /
   `ldsboOutput`, finite-horizon quadratic cost `finiteHorizonQuadraticCost`, and stochastic
   expectation `expectedFiniteHorizonCost` / `IsFiniteCostPolicy` / `IsOptimalAdmissiblePolicy`.
2. **Well-posedness assumptions**: positive definiteness of cost matrices
   `IsWellPosedCostMatrices` ($Q_T, Q, R \succ 0$) and covariance well-posedness
   `IsWellPosedNoiseCov` ($\Sigma_0, \Sigma_w \succeq 0$, $\Sigma_z \succ 0$).
3. **Bilinear-observation Kalman filter**: input-dependent Kalman gain `bilinearKalmanGain`,
   one-step covariance update `bilinearKalmanCovStep` (with exact algebraic equivalence to the
   paper's gain-expanded form), one-step state estimate update `bilinearKalmanStateStep`, and
   sequential recursions `bilinearKalmanCov` and `bilinearKalmanState`.
4. **Separation-principle LQG controller**: backward Riccati recursion `lqgRiccatiK`, LQR feedback
   gain `lqgGain`, certainty-equivalent LQG control input `lqgPolicyInput`, and separation-principle
   admissible policy `lqgAdmissiblePolicy`.

## Main declarations

- `Papers.arxiv_2504_11555.bilinearObsMatrix`,
  `Papers.arxiv_2504_11555.InfoHistory`, `Papers.arxiv_2504_11555.AdmissiblePolicy`,
  `Papers.arxiv_2504_11555.IsMeasurableAdmissiblePolicy`,
  `Papers.arxiv_2504_11555.ldsboStep`, `Papers.arxiv_2504_11555.ldsboState`,
  `Papers.arxiv_2504_11555.ldsboOutput`, `Papers.arxiv_2504_11555.ldsboControl`,
  `Papers.arxiv_2504_11555.ldsboHistory`, `Papers.arxiv_2504_11555.finiteHorizonQuadraticCost`,
  `Papers.arxiv_2504_11555.expectedFiniteHorizonCost`,
  `Papers.arxiv_2504_11555.IsFiniteCostPolicy`,
  `Papers.arxiv_2504_11555.IsOptimalAdmissiblePolicy`.
- `Papers.arxiv_2504_11555.IsWellPosedCostMatrices`,
  `Papers.arxiv_2504_11555.IsWellPosedNoiseCov`.
- `Papers.arxiv_2504_11555.bilinearKalmanGain`,
  `Papers.arxiv_2504_11555.bilinearKalmanCovStep`,
  `Papers.arxiv_2504_11555.bilinearKalmanCovStep_eq_add_gain`,
  `Papers.arxiv_2504_11555.bilinearKalmanStateStep`,
  `Papers.arxiv_2504_11555.bilinearKalmanCov`, `Papers.arxiv_2504_11555.bilinearKalmanState`,
  `Papers.arxiv_2504_11555.posSemidef_bilinearKalmanCov`.
- `Papers.arxiv_2504_11555.lqgRiccatiK`, `Papers.arxiv_2504_11555.lqgRiccatiP`,
  `Papers.arxiv_2504_11555.lqgGain`, `Papers.arxiv_2504_11555.lqgPolicyInput`,
  `Papers.arxiv_2504_11555.lqgAdmissiblePolicy`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Eq. `(2.1)` (`newfile.tex:1247-1251`): `bilinearObsMatrix`, `ldsboState`, `ldsboOutput`.
- Eq. `(2.2)` (`newfile.tex:1254-1259`): `finiteHorizonQuadraticCost`, `expectedFiniteHorizonCost`,
  `IsOptimalAdmissiblePolicy`.
- Assumption 1 (`newfile.tex:1261-1262`): `IsWellPosedCostMatrices`, `IsWellPosedNoiseCov`.
- Definition 1 (`newfile.tex:1265-1267`): `InfoHistory`, `AdmissiblePolicy`,
  `IsMeasurableAdmissiblePolicy`, `ldsboHistory`.
- Definition 2 / Sec. 2.2 (`newfile.tex:1272-1291`): `bilinearKalmanGain`,
  `bilinearKalmanCovStep`, `bilinearKalmanCovStep_eq_add_gain`, `bilinearKalmanStateStep`,
  `bilinearKalmanCov`, `bilinearKalmanState`.
- Definition 2 (`newfile.tex:1303-1305`), Eq. `(3.1)`–`(3.2)` (`newfile.tex:1307-1317`):
  `lqgRiccatiK`, `lqgRiccatiP`, `lqgGain`, `lqgPolicyInput`, `lqgAdmissiblePolicy`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_11555

/-! ### Section 1: Bilinear observation dynamics, admissible policies, and quadratic cost -/

section BilinearDynamics

variable {m n p : Type*}

/-- Input-dependent observation matrix
$C(u) = C_0 + \sum_{k \in p} u_k C_k \in \mathbb{R}^{m \times n}$. -/
def bilinearObsMatrix [Fintype p] (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (u : p → ℝ) :
    Matrix m n ℝ :=
  C₀ + ∑ k : p, u k • C k

/-- Definitional formula for `bilinearObsMatrix`. -/
lemma bilinearObsMatrix_def [Fintype p] (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (u : p → ℝ) :
    bilinearObsMatrix C₀ C u = C₀ + ∑ k : p, u k • C k := by rfl

/-- Entry `(i, j)` of `bilinearObsMatrix C₀ C u`. -/
@[simp, grind =]
lemma bilinearObsMatrix_apply [Fintype p] (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (u : p → ℝ) (i : m) (j : n) :
    bilinearObsMatrix C₀ C u i j = (C₀ + ∑ k : p, u k • C k) i j := by rfl

/-- At zero control input $u = 0$, `bilinearObsMatrix` reduces to $C_0$. -/
@[simp]
lemma bilinearObsMatrix_zero_input [Fintype p] (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) :
    bilinearObsMatrix C₀ C 0 = C₀ := by
  simp [bilinearObsMatrix]

/-- When all bilinear slopes $C_k$ vanish, `bilinearObsMatrix` reduces to the LTI matrix $C_0$. -/
@[simp]
lemma bilinearObsMatrix_zero_slopes [Fintype p] (C₀ : Matrix m n ℝ) (u : p → ℝ) :
    bilinearObsMatrix C₀ (fun _ : p ↦ (0 : Matrix m n ℝ)) u = C₀ := by
  simp [bilinearObsMatrix]

/-- Available observation-control history $\mathcal{I}_t = (u_{0:t-1}, y_{0:t-1})$ at time $t$. -/
abbrev InfoHistory (p : Type*) (m : Type*) (t : ℕ) :=
  (Fin t → (p → ℝ)) × (Fin t → (m → ℝ))

/-- Admissible causal control policy $\mu_t : \mathcal{I}_t \to \mathbb{R}^p$ for
$t \in \mathbb{N}$. -/
abbrev AdmissiblePolicy (p : Type*) (m : Type*) :=
  (t : ℕ) → InfoHistory p m t → (p → ℝ)

/-- Borel measurability of every stage map $\mu_t : \mathcal{I}_t \to \mathbb{R}^p$ of an
admissible control policy. -/
def IsMeasurableAdmissiblePolicy (μ : AdmissiblePolicy p m) : Prop :=
  ∀ t : ℕ, Measurable (μ t)

/-- Characterization of `IsMeasurableAdmissiblePolicy`. -/
@[grind =]
lemma isMeasurableAdmissiblePolicy_iff (μ : AdmissiblePolicy p m) :
    IsMeasurableAdmissiblePolicy μ ↔ ∀ t : ℕ, Measurable (μ t) := Iff.rfl

/-- Appends one step `(u_t, y_t)` to the information history $\mathcal{I}_t$ to form
$\mathcal{I}_{t+1}$. -/
def extendInfoHistory {t : ℕ} (h : InfoHistory p m t) (u : p → ℝ) (y : m → ℝ) :
    InfoHistory p m (t + 1) :=
  (Fin.snoc (α := fun _ ↦ p → ℝ) h.1 u, Fin.snoc (α := fun _ ↦ m → ℝ) h.2 y)

/-- Definitional formula for `extendInfoHistory`. -/
lemma extendInfoHistory_def {t : ℕ} (h : InfoHistory p m t) (u : p → ℝ) (y : m → ℝ) :
    extendInfoHistory h u y =
      (Fin.snoc (α := fun _ ↦ p → ℝ) h.1 u, Fin.snoc (α := fun _ ↦ m → ℝ) h.2 y) := by rfl

/-- First component (control history) of `extendInfoHistory`. -/
@[simp, grind =]
lemma extendInfoHistory_fst {t : ℕ} (h : InfoHistory p m t) (u : p → ℝ) (y : m → ℝ) :
    (extendInfoHistory h u y).1 = Fin.snoc (α := fun _ ↦ p → ℝ) h.1 u := by rfl

/-- Second component (output history) of `extendInfoHistory`. -/
@[simp, grind =]
lemma extendInfoHistory_snd {t : ℕ} (h : InfoHistory p m t) (u : p → ℝ) (y : m → ℝ) :
    (extendInfoHistory h u y).2 = Fin.snoc (α := fun _ ↦ m → ℝ) h.2 y := by rfl

/-- Recursive closed-loop evolution `(history_t, x_t)` of $\mathrm{LDS\text{-}BO}$ under policy
`μ` and noise realizations `(w, z)`. -/
def ldsboStep [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) :
    (t : ℕ) → InfoHistory p m t × (n → ℝ)
  | 0 => ((fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i), x₀)
  | t + 1 =>
      let prev := ldsboStep A B C₀ C x₀ w z μ t
      let ut := μ t prev.1
      let yt := bilinearObsMatrix C₀ C ut *ᵥ prev.2 + z t
      (extendInfoHistory prev.1 ut yt, A *ᵥ prev.2 + B *ᵥ ut + w t)

/-- Initial closed-loop step `(history_0, x_0)` at $t = 0$. -/
@[simp, grind =]
lemma ldsboStep_zero [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) :
    ldsboStep A B C₀ C x₀ w z μ 0 =
      ((fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i), x₀) := by rfl

/-- One-step recursion for `ldsboStep` at $t + 1$. -/
@[simp, grind =]
lemma ldsboStep_succ [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboStep A B C₀ C x₀ w z μ (t + 1) =
      let prev := ldsboStep A B C₀ C x₀ w z μ t
      let ut := μ t prev.1
      let yt := bilinearObsMatrix C₀ C ut *ᵥ prev.2 + z t
      (extendInfoHistory prev.1 ut yt, A *ᵥ prev.2 + B *ᵥ ut + w t) := by rfl

/-- Information history $\mathcal{I}_t$ along the closed-loop trajectory. -/
def ldsboHistory [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    InfoHistory p m t :=
  (ldsboStep A B C₀ C x₀ w z μ t).1

/-- Definitional formula for `ldsboHistory`. -/
lemma ldsboHistory_def [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboHistory A B C₀ C x₀ w z μ t = (ldsboStep A B C₀ C x₀ w z μ t).1 := by rfl

/-- Initial empty information history $\mathcal{I}_0$. -/
@[simp, grind =]
lemma ldsboHistory_zero [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) :
    ldsboHistory A B C₀ C x₀ w z μ 0 = (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i) := by rfl

/-- State $x_t$ at time $t$ along the closed-loop trajectory. -/
def ldsboState [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    n → ℝ :=
  (ldsboStep A B C₀ C x₀ w z μ t).2

/-- Definitional formula for `ldsboState`. -/
lemma ldsboState_def [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboState A B C₀ C x₀ w z μ t = (ldsboStep A B C₀ C x₀ w z μ t).2 := by rfl

/-- Control input $u_t = \mu_t(\mathcal{I}_t)$ at time $t$ along the closed-loop trajectory. -/
def ldsboControl [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    p → ℝ :=
  μ t (ldsboHistory A B C₀ C x₀ w z μ t)

/-- Definitional formula for `ldsboControl`. -/
lemma ldsboControl_def [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboControl A B C₀ C x₀ w z μ t = μ t (ldsboHistory A B C₀ C x₀ w z μ t) := by rfl

/-- Bilinear observation $y_t = C(u_t) x_t + z_t$ at time $t$ along the closed-loop trajectory. -/
def ldsboOutput [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    m → ℝ :=
  bilinearObsMatrix C₀ C (ldsboControl A B C₀ C x₀ w z μ t) *ᵥ
      ldsboState A B C₀ C x₀ w z μ t + z t

/-- Definitional formula for `ldsboOutput`. -/
lemma ldsboOutput_def [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboOutput A B C₀ C x₀ w z μ t =
      bilinearObsMatrix C₀ C (ldsboControl A B C₀ C x₀ w z μ t) *ᵥ
        ldsboState A B C₀ C x₀ w z μ t + z t := by rfl

/-- Initial closed-loop state $x_0$. -/
@[simp, grind =]
lemma ldsboState_zero [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) :
    ldsboState A B C₀ C x₀ w z μ 0 = x₀ := by rfl

/-- One-step state transition $x_{t+1} = A x_t + B u_t + w_t$. -/
@[simp, grind =]
lemma ldsboState_succ [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboState A B C₀ C x₀ w z μ (t + 1) =
      A *ᵥ ldsboState A B C₀ C x₀ w z μ t +
        B *ᵥ ldsboControl A B C₀ C x₀ w z μ t + w t := by rfl

/-- One-step history update $\mathcal{I}_{t+1} = (\mathcal{I}_t, u_t, y_t)$. -/
@[simp, grind =]
lemma ldsboHistory_succ [Fintype n] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (x₀ : n → ℝ)
    (w : ℕ → n → ℝ) (z : ℕ → m → ℝ) (μ : AdmissiblePolicy p m) (t : ℕ) :
    ldsboHistory A B C₀ C x₀ w z μ (t + 1) =
      extendInfoHistory (ldsboHistory A B C₀ C x₀ w z μ t)
        (ldsboControl A B C₀ C x₀ w z μ t) (ldsboOutput A B C₀ C x₀ w z μ t) := by rfl

/-- Finite-horizon quadratic control cost
$x_T^\top Q_T x_T + \sum_{t=0}^{T-1} (x_t^\top Q x_t + u_t^\top R u_t)$. -/
def finiteHorizonQuadraticCost [Fintype n] [Fintype p]
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → p → ℝ) : ℝ :=
  x T ⬝ᵥ (Q_T *ᵥ x T) +
    ∑ t ∈ Finset.range T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))

/-- Definitional formula for `finiteHorizonQuadraticCost`. -/
lemma finiteHorizonQuadraticCost_def [Fintype n] [Fintype p]
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → p → ℝ) :
    finiteHorizonQuadraticCost Q Q_T R T x u =
      x T ⬝ᵥ (Q_T *ᵥ x T) +
        ∑ t ∈ Finset.range T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by rfl

/-- At horizon $T = 0$, `finiteHorizonQuadraticCost` reduces to the terminal cost
$x_0^\top Q_T x_0$. -/
@[simp, grind =]
lemma finiteHorizonQuadraticCost_zero [Fintype n] [Fintype p]
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (x : ℕ → n → ℝ) (u : ℕ → p → ℝ) :
    finiteHorizonQuadraticCost Q Q_T R 0 x u = x 0 ⬝ᵥ (Q_T *ᵥ x 0) := by
  simp [finiteHorizonQuadraticCost]

/-- Horizon-$(T + 1)$ splitting of `finiteHorizonQuadraticCost`. -/
lemma finiteHorizonQuadraticCost_succ [Fintype n] [Fintype p]
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (x : ℕ → n → ℝ) (u : ℕ → p → ℝ) :
    finiteHorizonQuadraticCost Q Q_T R (T + 1) x u =
      x (T + 1) ⬝ᵥ (Q_T *ᵥ x (T + 1)) +
        (∑ t ∈ Finset.range T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
        (x T ⬝ᵥ (Q *ᵥ x T) + u T ⬝ᵥ (R *ᵥ u T)) := by
  rw [finiteHorizonQuadraticCost_def, Finset.sum_range_succ, add_assoc]

/-- Nonnegativity of `finiteHorizonQuadraticCost` for positive semidefinite cost matrices. -/
lemma finiteHorizonQuadraticCost_nonneg [Fintype n] [Fintype p]
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hQT : Q_T.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (T : ℕ) (x : ℕ → n → ℝ) (u : ℕ → p → ℝ) :
    0 ≤ finiteHorizonQuadraticCost Q Q_T R T x u := by
  rw [finiteHorizonQuadraticCost_def]
  refine add_nonneg (by simpa only [star_trivial] using hQT.dotProduct_mulVec_nonneg (x T))
    (Finset.sum_nonneg fun t _ ↦ add_nonneg
      (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x t))
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u t)))

/-- Expected finite-horizon quadratic cost
$\mathbb{E}_P\bigl[x_T^\top Q_T x_T + \sum_{t=0}^{T-1} (x_t^\top Q x_t + u_t^\top R u_t)\bigr]$
of policy `μ` on $\mathrm{LDS\text{-}BO}(A, B, C_0, C)$. -/
noncomputable def expectedFiniteHorizonCost {Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (P : MeasureTheory.Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ)
    (μ : AdmissiblePolicy p m) : ℝ :=
  ∫ ω, finiteHorizonQuadraticCost Q Q_T R T
    (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)
    (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ) ∂P

/-- Definitional formula for `expectedFiniteHorizonCost`. -/
lemma expectedFiniteHorizonCost_def {Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (P : MeasureTheory.Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ)
    (μ : AdmissiblePolicy p m) :
    expectedFiniteHorizonCost A B C₀ C Q Q_T R T P x₀ w z μ =
      ∫ ω, finiteHorizonQuadraticCost Q Q_T R T
        (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)
        (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ) ∂P := by rfl

/-- Measurable admissibility and finite expected quadratic cost on horizon `T`. -/
def IsFiniteCostPolicy {Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (P : MeasureTheory.Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ)
    (μ : AdmissiblePolicy p m) : Prop :=
  IsMeasurableAdmissiblePolicy μ ∧
    MeasureTheory.Integrable (fun ω ↦ finiteHorizonQuadraticCost Q Q_T R T
      (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)
      (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)) P

/-- Characterization of `IsFiniteCostPolicy`. -/
@[grind =]
lemma isFiniteCostPolicy_iff {Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (P : MeasureTheory.Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ)
    (μ : AdmissiblePolicy p m) :
    IsFiniteCostPolicy A B C₀ C Q Q_T R T P x₀ w z μ ↔
      IsMeasurableAdmissiblePolicy μ ∧
        MeasureTheory.Integrable (fun ω ↦ finiteHorizonQuadraticCost Q Q_T R T
          (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)
          (ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)) P := Iff.rfl

/-- Optimality of a finite-cost measurable admissible policy `μstar` for problem `(2)`:
`μstar` achieves expected cost at most that of every finite-cost measurable admissible policy. -/
def IsOptimalAdmissiblePolicy {Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (P : MeasureTheory.Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ)
    (μstar : AdmissiblePolicy p m) : Prop :=
  IsFiniteCostPolicy A B C₀ C Q Q_T R T P x₀ w z μstar ∧
    ∀ μ : AdmissiblePolicy p m, IsFiniteCostPolicy A B C₀ C Q Q_T R T P x₀ w z μ →
      expectedFiniteHorizonCost A B C₀ C Q Q_T R T P x₀ w z μstar ≤
        expectedFiniteHorizonCost A B C₀ C Q Q_T R T P x₀ w z μ

/-- Characterization of `IsOptimalAdmissiblePolicy`. -/
@[grind =]
lemma isOptimalAdmissiblePolicy_iff {Ω : Type*} [Fintype n] [Fintype p]
    [MeasurableSpace Ω] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ)
    (P : MeasureTheory.Measure Ω) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (z : ℕ → Ω → m → ℝ)
    (μstar : AdmissiblePolicy p m) :
    IsOptimalAdmissiblePolicy A B C₀ C Q Q_T R T P x₀ w z μstar ↔
      IsFiniteCostPolicy A B C₀ C Q Q_T R T P x₀ w z μstar ∧
        ∀ μ : AdmissiblePolicy p m, IsFiniteCostPolicy A B C₀ C Q Q_T R T P x₀ w z μ →
          expectedFiniteHorizonCost A B C₀ C Q Q_T R T P x₀ w z μstar ≤
            expectedFiniteHorizonCost A B C₀ C Q Q_T R T P x₀ w z μ := Iff.rfl

end BilinearDynamics

/-! ### Section 2: Positive-definite cost and covariance well-posedness assumptions -/

section WellPosedness

variable {m n p : Type*}

/-- Positive definiteness of the terminal state, running state, and running control cost matrices
$Q_T, Q, R \succ 0$ (Assumption 1(iii)). -/
def IsWellPosedCostMatrices (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) : Prop :=
  Q_T.PosDef ∧ Q.PosDef ∧ R.PosDef

/-- Characterization of `IsWellPosedCostMatrices`. -/
@[grind =]
lemma isWellPosedCostMatrices_iff {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ} :
    IsWellPosedCostMatrices Q Q_T R ↔ Q_T.PosDef ∧ Q.PosDef ∧ R.PosDef := Iff.rfl

/-- Covariance well-posedness for the initial state and noise processes:
$\Sigma_0 \succeq 0$, $\Sigma_w \succeq 0$, and $\Sigma_z \succ 0$. -/
def IsWellPosedNoiseCov (cov₀ covW : Matrix n n ℝ) (covZ : Matrix m m ℝ) : Prop :=
  cov₀.PosSemidef ∧ covW.PosSemidef ∧ covZ.PosDef

/-- Characterization of `IsWellPosedNoiseCov`. -/
@[grind =]
lemma isWellPosedNoiseCov_iff {cov₀ covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} :
    IsWellPosedNoiseCov cov₀ covW covZ ↔
      cov₀.PosSemidef ∧ covW.PosSemidef ∧ covZ.PosDef := Iff.rfl

end WellPosedness

/-! ### Section 3: Input-dependent bilinear Kalman filter -/

section BilinearKalmanFilter

variable {m n p : Type*} [Fintype n] [Fintype p] [Fintype m] [DecidableEq m]

/-- Input-dependent predictor Kalman gain
$L(u) = -A \Sigma C(u)^\top (C(u) \Sigma C(u)^\top + \Sigma_z)^{-1}
= -K_{\mathrm{pred}}(A, C(u), \Sigma_z, \Sigma)$. -/
noncomputable def bilinearKalmanGain (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covZ : Matrix m m ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    Matrix n m ℝ :=
  -ProbabilityTheory.predictorKalmanGain A (bilinearObsMatrix C₀ C u) covZ covX

/-- Definitional formula for `bilinearKalmanGain`. -/
lemma bilinearKalmanGain_def (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covZ : Matrix m m ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) :
    bilinearKalmanGain A C₀ C covZ covX u =
      -A * covX * (bilinearObsMatrix C₀ C u)ᵀ *
        (bilinearObsMatrix C₀ C u * covX * (bilinearObsMatrix C₀ C u)ᵀ + covZ)⁻¹ := by
  rw [bilinearKalmanGain, ProbabilityTheory.predictorKalmanGain_def,
    ProbabilityTheory.kalmanFilterGain_def]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- One-step predictor Kalman covariance update for bilinear observations:
$\Sigma' = \mathcal{K}_{A, C(u), \Sigma_w, \Sigma_z}(\Sigma)$. -/
noncomputable def bilinearKalmanCovStep (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (covX : Matrix n n ℝ) (u : p → ℝ) : Matrix n n ℝ :=
  ProbabilityTheory.kalmanCovarianceStep A (bilinearObsMatrix C₀ C u) covW covZ covX

/-- Definitional formula for `bilinearKalmanCovStep`. -/
lemma bilinearKalmanCovStep_def (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (covX : Matrix n n ℝ) (u : p → ℝ) :
    bilinearKalmanCovStep A C₀ C covW covZ covX u =
      ProbabilityTheory.kalmanCovarianceStep A (bilinearObsMatrix C₀ C u) covW covZ covX := by
  rfl

/-- Equivalence of `bilinearKalmanCovStep` with the paper's gain-expanded update
$A \Sigma A^\top + L(u) C(u) \Sigma A^\top + \Sigma_w$. -/
theorem bilinearKalmanCovStep_eq_add_gain (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (covX : Matrix n n ℝ) (u : p → ℝ) :
    bilinearKalmanCovStep A C₀ C covW covZ covX u =
      A * covX * Aᵀ +
        bilinearKalmanGain A C₀ C covZ covX u * bilinearObsMatrix C₀ C u * covX * Aᵀ + covW := by
  rw [bilinearKalmanCovStep,
    ProbabilityTheory.kalmanCovarianceStep_eq_sub_predictorKalmanGain, bilinearKalmanGain]
  simp only [Matrix.neg_mul]
  abel

/-- One-step predictor Kalman state-estimate update:
$\hat{x}' = A \hat{x} + B u - L(u)(y - C(u)\hat{x})$. -/
noncomputable def bilinearKalmanStateStep (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covZ : Matrix m m ℝ)
    (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) (y : m → ℝ) : n → ℝ :=
  A *ᵥ xhat + B *ᵥ u -
    bilinearKalmanGain A C₀ C covZ covX u *ᵥ (y - bilinearObsMatrix C₀ C u *ᵥ xhat)

/-- Definitional formula for `bilinearKalmanStateStep`. -/
lemma bilinearKalmanStateStep_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covZ : Matrix m m ℝ)
    (xhat : n → ℝ) (covX : Matrix n n ℝ) (u : p → ℝ) (y : m → ℝ) :
    bilinearKalmanStateStep A B C₀ C covZ xhat covX u y =
      A *ᵥ xhat + B *ᵥ u -
        bilinearKalmanGain A C₀ C covZ covX u *ᵥ (y - bilinearObsMatrix C₀ C u *ᵥ xhat) := by rfl

/-- Sequential bilinear Kalman error covariance $\Sigma_{t|t-1}$ initialized at $\Sigma_0$. -/
noncomputable def bilinearKalmanCov (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) : ℕ → Matrix n n ℝ
  | 0 => cov₀
  | t + 1 =>
      bilinearKalmanCovStep A C₀ C covW covZ (bilinearKalmanCov A C₀ C covW covZ cov₀ u t) (u t)

/-- Initial Kalman error covariance $\Sigma_{0|-1} = \Sigma_0$. -/
@[simp, grind =]
lemma bilinearKalmanCov_zero (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) :
    bilinearKalmanCov A C₀ C covW covZ cov₀ u 0 = cov₀ := by rfl

/-- One-step recursion for `bilinearKalmanCov`. -/
@[simp, grind =]
lemma bilinearKalmanCov_succ (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) (t : ℕ) :
    bilinearKalmanCov A C₀ C covW covZ cov₀ u (t + 1) =
      bilinearKalmanCovStep A C₀ C covW covZ
        (bilinearKalmanCov A C₀ C covW covZ cov₀ u t) (u t) := by rfl

/-- `bilinearKalmanCov` coincides with `ProbabilityTheory.predictorKalmanCovTV` along the
time-varying observation sequence $t \mapsto C(u_t)$. -/
theorem bilinearKalmanCov_eq_predictorKalmanCovTV (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) (t : ℕ) :
    bilinearKalmanCov A C₀ C covW covZ cov₀ u t =
      ProbabilityTheory.predictorKalmanCovTV (fun _ ↦ A)
        (fun s ↦ bilinearObsMatrix C₀ C (u s)) (fun _ ↦ covW) (fun _ ↦ covZ) cov₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [bilinearKalmanCov_succ, ih, ProbabilityTheory.predictorKalmanCovTV_succ]
      rfl

/-- Positive semidefiniteness of $\Sigma_{t|t-1}$ for all $t \in \mathbb{N}$ whenever
$\Sigma_0 \succeq 0$, $\Sigma_w \succeq 0$, and $\Sigma_z \succ 0$. -/
theorem posSemidef_bilinearKalmanCov (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (u : ℕ → p → ℝ) (t : ℕ) :
    (bilinearKalmanCov A C₀ C covW covZ cov₀ u t).PosSemidef := by
  rw [bilinearKalmanCov_eq_predictorKalmanCovTV]
  exact ProbabilityTheory.posSemidef_predictorKalmanCovTV (fun _ ↦ A)
    (fun s ↦ bilinearObsMatrix C₀ C (u s)) hCov.1 (fun _ ↦ hCov.2.1) (fun _ ↦ hCov.2.2) t

/-- Symmetry of $\Sigma_{t|t-1}$ for all $t \in \mathbb{N}$. -/
theorem isSymm_bilinearKalmanCov (A : Matrix n n ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ) (u : ℕ → p → ℝ) (t : ℕ) :
    (bilinearKalmanCov A C₀ C covW covZ cov₀ u t).IsSymm :=
  (posSemidef_bilinearKalmanCov A C₀ C hCov u t).isHermitian.isSymm

/-- Sequential bilinear Kalman state estimate $\hat{x}_{t|t-1}$ initialized at $\hat{x}_0$. -/
noncomputable def bilinearKalmanState (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) (y : ℕ → m → ℝ) :
    ℕ → n → ℝ
  | 0 => xhat₀
  | t + 1 =>
      bilinearKalmanStateStep A B C₀ C covZ
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u y t)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ u t) (u t) (y t)

/-- Initial Kalman state estimate $\hat{x}_{0|-1} = \hat{x}_0$. -/
@[simp, grind =]
lemma bilinearKalmanState_zero (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) (y : ℕ → m → ℝ) :
    bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u y 0 = xhat₀ := by rfl

/-- One-step recursion for `bilinearKalmanState`. -/
@[simp, grind =]
lemma bilinearKalmanState_succ (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (u : ℕ → p → ℝ) (y : ℕ → m → ℝ) (t : ℕ) :
    bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u y (t + 1) =
      bilinearKalmanStateStep A B C₀ C covZ
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ u y t)
        (bilinearKalmanCov A C₀ C covW covZ cov₀ u t) (u t) (y t) := by rfl

/-- Zero-extension of a finite prefix `f : Fin t → α` to an infinite sequence `ℕ → α`. -/
def extendFinSeqZero {α : Type*} [Zero α] {t : ℕ} (f : Fin t → α) (s : ℕ) : α :=
  if hs : s < t then f ⟨s, hs⟩ else 0

/-- Definitional formula for `extendFinSeqZero`. -/
lemma extendFinSeqZero_def {α : Type*} [Zero α] {t : ℕ} (f : Fin t → α) (s : ℕ) :
    extendFinSeqZero f s = if hs : s < t then f ⟨s, hs⟩ else 0 := by rfl

/-- Evaluation of `extendFinSeqZero` inside the prefix `s < t`. -/
@[simp]
lemma extendFinSeqZero_of_lt {α : Type*} [Zero α] {t s : ℕ} (f : Fin t → α) (hs : s < t) :
    extendFinSeqZero f s = f ⟨s, hs⟩ := by
  rw [extendFinSeqZero_def]; exact dite_eq_left hs

/-- Evaluation of `extendFinSeqZero` past the prefix `¬ (s < t)`. -/
@[simp]
lemma extendFinSeqZero_of_not_lt {α : Type*} [Zero α] {t s : ℕ} (f : Fin t → α)
    (hs : ¬ s < t) :
    extendFinSeqZero f s = 0 := by
  rw [extendFinSeqZero_def]; exact dite_eq_right hs

/-- Prefix preservation when appending via `Fin.snoc`. -/
@[simp]
lemma extendFinSeqZero_snoc_lt {α : Type*} [Zero α] {t s : ℕ} (f : Fin t → α) (a : α)
    (hs : s < t) :
    extendFinSeqZero (Fin.snoc (α := fun _ ↦ α) f a) s = extendFinSeqZero f s := by
  rw [extendFinSeqZero_of_lt _ (Nat.lt_succ_of_lt hs), extendFinSeqZero_of_lt _ hs]
  exact Fin.snoc_castSucc (α := fun _ ↦ α) a f ⟨s, hs⟩

/-- Evaluation of `extendFinSeqZero` at the appended index `t`. -/
lemma extendFinSeqZero_snoc_self {α : Type*} [Zero α] {t : ℕ} (f : Fin t → α) (a : α) :
    extendFinSeqZero (Fin.snoc (α := fun _ ↦ α) f a) t = a := by
  rw [extendFinSeqZero_of_lt _ (Nat.lt_succ_self t)]
  exact Fin.snoc_last (α := fun _ ↦ α) a f

end BilinearKalmanFilter

/-! ### Section 4: Separation-principle LQG Riccati recursion and controller -/

section LQGController

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- Backward LQG Riccati cost-to-go matrix $K_t$ on horizon $T$, with $K_T = Q_T$ and
$K_t = \mathcal{T}_{A, B, Q, R}(K_{t+1})$ for $t < T$. -/
noncomputable def lqgRiccatiK (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) : Matrix n n ℝ :=
  Matrix.riccatiIter A B Q R Q_T (T - t)

/-- Definitional formula for `lqgRiccatiK`. -/
lemma lqgRiccatiK_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) :
    lqgRiccatiK A B Q Q_T R T t = Matrix.riccatiIter A B Q R Q_T (T - t) := by rfl

/-- At terminal time $t = T$, $K_T = Q_T$. -/
@[simp, grind =]
lemma lqgRiccatiK_self (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T : ℕ) :
    lqgRiccatiK A B Q Q_T R T T = Q_T := by
  simp [lqgRiccatiK]

/-- Backward one-step recursion $K_t = \mathcal{T}_{A, B, Q, R}(K_{t+1})$ for $t < T$. -/
lemma lqgRiccatiK_of_lt (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) {T t : ℕ} (ht : t < T) :
    lqgRiccatiK A B Q Q_T R T t =
      Matrix.riccatiStep A B Q R (lqgRiccatiK A B Q Q_T R T (t + 1)) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [lqgRiccatiK, hsub, Matrix.riccatiIter_succ, lqgRiccatiK]

/-- Control-reduction quadratic matrix
$P_t = A^\top K_{t+1} B (B^\top K_{t+1} B + R)^{-1} B^\top K_{t+1} A$. -/
noncomputable def lqgRiccatiP (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) : Matrix n n ℝ :=
  Aᵀ * lqgRiccatiK A B Q Q_T R T (t + 1) * B *
    (Matrix.lqrControlHessian B R (lqgRiccatiK A B Q Q_T R T (t + 1)))⁻¹ *
    (Bᵀ * lqgRiccatiK A B Q Q_T R T (t + 1) * A)

/-- Definitional formula for `lqgRiccatiP`. -/
lemma lqgRiccatiP_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) :
    lqgRiccatiP A B Q Q_T R T t =
      Aᵀ * lqgRiccatiK A B Q Q_T R T (t + 1) * B *
        (Matrix.lqrControlHessian B R (lqgRiccatiK A B Q Q_T R T (t + 1)))⁻¹ *
        (Bᵀ * lqgRiccatiK A B Q Q_T R T (t + 1) * A) := by rfl

/-- Expansion $K_t = A^\top K_{t+1} A - P_t + Q$ for $t < T$. -/
lemma lqgRiccatiK_eq_sub_lqgRiccatiP (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) {T t : ℕ} (ht : t < T) :
    lqgRiccatiK A B Q Q_T R T t =
      Aᵀ * lqgRiccatiK A B Q Q_T R T (t + 1) * A -
        lqgRiccatiP A B Q Q_T R T t + Q := by
  rw [lqgRiccatiK_of_lt A B Q Q_T R ht, Matrix.riccatiStep_def, lqgRiccatiP]
  abel

/-- Positive semidefiniteness of every LQG Riccati matrix $K_t$. -/
theorem posSemidef_lqgRiccatiK (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    {Q Q_T : Matrix n n ℝ} {R : Matrix p p ℝ}
    (hCost : IsWellPosedCostMatrices Q Q_T R) (T t : ℕ) :
    (lqgRiccatiK A B Q Q_T R T t).PosSemidef :=
  Matrix.posSemidef_riccatiIter A B hCost.2.1.posSemidef hCost.2.2 hCost.1.posSemidef (T - t)

/-- Optimal LQG state-feedback gain $L_t = -(B^\top K_{t+1} B + R)^{-1} B^\top K_{t+1} A$. -/
noncomputable def lqgGain (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) : Matrix p n ℝ :=
  -Matrix.lqrGain A B R (lqgRiccatiK A B Q Q_T R T (t + 1))

/-- Definitional formula for `lqgGain`. -/
lemma lqgGain_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) :
    lqgGain A B Q Q_T R T t =
      -Matrix.lqrGain A B R (lqgRiccatiK A B Q Q_T R T (t + 1)) := by rfl

/-- Separation-principle LQG control input $u_t^{\mathrm{LQG}} = L_t \hat{x}_{t|t-1}$. -/
noncomputable def lqgPolicyInput (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) (xhat : n → ℝ) : p → ℝ :=
  lqgGain A B Q Q_T R T t *ᵥ xhat

/-- Definitional formula for `lqgPolicyInput`. -/
lemma lqgPolicyInput_def (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (T t : ℕ) (xhat : n → ℝ) :
    lqgPolicyInput A B Q Q_T R T t xhat = lqgGain A B Q Q_T R T t *ᵥ xhat := by rfl

/-- Separation-principle LQG admissible control policy:
$\mu_t^{\mathrm{LQG}}(\mathcal{I}_t) = L_t \hat{x}_{t|t-1}(\mathcal{I}_t)$ (Definition 2). -/
noncomputable def lqgAdmissiblePolicy {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (T : ℕ) : AdmissiblePolicy p m :=
  fun t h ↦
    lqgPolicyInput A B Q Q_T R T t
      (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero h.1) (extendFinSeqZero h.2) t)

/-- Definitional formula for `lqgAdmissiblePolicy`. -/
lemma lqgAdmissiblePolicy_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    (Q Q_T : Matrix n n ℝ) (R : Matrix p p ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (T t : ℕ) (h : InfoHistory p m t) :
    lqgAdmissiblePolicy A B C₀ C Q Q_T R covW covZ xhat₀ cov₀ T t h =
      lqgPolicyInput A B Q Q_T R T t
        (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) t) := by rfl

end LQGController

end Papers.arxiv_2504_11555
