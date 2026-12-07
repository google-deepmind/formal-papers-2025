module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_02579.LegendreProjection
public import Papers.arxiv_2512_02579.ProblemAndDiscretization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Closed-Loop Stability Analysis via Legendre-Projection Lyapunov Functional and LMI

This module formalizes Section IV of Toledo-Zucco, Gouaisbaut, and
Chapput (arXiv:2512.02579v1), proving the closed-loop Lyapunov stability and asymptotic
convergence theorem for the ODE-transport PDE cascade interconnected with the finite-dimensional
FEM Smith-predictor dynamic controller, together with a concrete non-degenerate intended-domain
Linear Matrix Inequality (LMI) witness.

## Main declarations

* `AugIdx`, `card_augIdx`, `augIdxEquiv`: Augmented state index type
  $(\mathrm{Fin}\,n \oplus \mathrm{Fin}\,N) \oplus \mathrm{Fin}\,l$ of cardinality $n + N + l$.
* `LambdaIdx`, `card_lambdaIdx`, `lambdaIdxEquiv`: LMI block matrix index type
  $\mathrm{AugIdx}\,n\,N\,l \oplus \mathrm{Fin}\,1$ of cardinality $n + N + l + 1$.
* `barK`, `mathcalA`, `mathcalB1`, `mathcalB2`, `mathcalB`, `barQ`, `matrixPsi`, `matrixLambda`:
  Block matrices $\bar{K}$, $\mathcal{A}$, $\mathcal{B}_1$, $\mathcal{B}_2$, $\mathcal{B}$,
  $\bar{Q}$, $\Psi$, and $\Lambda$ defining the closed-loop augmented dynamics and LMI stability
  condition.
* `matrixPsi_isSymm`, `matrixLambda_isSymm`: Symmetry preservation for $\Psi$ and $\Lambda$ when
  $P$ is symmetric.
* `IsClosedLoopCascadeSol`, `isClosedLoopCascadeSol_of_shift`: Solution predicate for the
  closed-loop ODE-PDE cascade interconnecting the plant, transport PDE, and FEM dynamic controller,
  together with its constructive realization along $C^1$ travelling-wave transport profiles.
* `etaVec`, `barK_mulVec_etaVec`, `dotProduct_barQ_etaVec`, `hasDerivAt_etaVec`: Augmented state
  vector $\eta(t) = [X(t)^\top, \hat{u}_d(t)^\top, \Omega(t)^\top]^\top$ and its closed-loop
  differential equation $\dot{\eta}(t) = \mathcal{A}\eta(t) + \mathcal{B}_1 u(D, t) +
  \mathcal{B}_2 u(0, t)$.
* `lyapunovFunctional`, `lambdaVec`, `integral_weighted_transport_deriv`: Legendre-projection
  Lyapunov functional $V(t) = \eta(t)^\top P \eta(t) + \alpha \int_0^D (1 + \zeta) u(\zeta, t)^2
  \,d\zeta$, augmented boundary vector $[\eta(t)^\top, u(0, t)]^\top$, and weighted transport
  integration-by-parts identity.
* `hasDerivAt_lyapunovFunctional`, `deriv_lyapunovFunctional_le_lambda`: Exact time-derivative
  identity for $V(t)$ and the Bessel-inequality upper bound
  $\dot{V}(t) \le [\eta(t)^\top, u(0, t)] \Lambda [\eta(t)^\top, u(0, t)]^\top$.
* `closedLoop_lyapunov_deriv_nonpos`, `closedLoop_lyapunov_antitone`,
  `closedLoop_asymptotic_stability`: Main closed-loop stability theorem establishing $V(t) \ge 0$,
  $\dot{V}(t) \le 0$, monotonicity of $V(t)$, and asymptotic convergence
  $\lim_{t \to \infty} V(t) = 0$, $\lim_{t \to \infty} X(t) = 0$,
  $\lim_{t \to \infty} \hat{u}_d(t) = 0$, $\lim_{t \to \infty} \Omega(t) = 0$, and
  $\lim_{t \to \infty} \int_0^D u(\zeta, t)^2\,d\zeta = 0$ under the LMI $P > 0$, $\alpha > 0$,
  $\Lambda < 0$.
* `witnessA`, `witnessB`, `witnessK`, `witnessP`, `witnessP_posDef`, `witnessLambda_neg_posDef`,
  `exists_nondegenerate_closedLoop_lmi_witness`: Concrete non-degenerate intended-domain witness
  ($n = 1$, $N = 2$, $l = 1$, $D = 1$) satisfying all hypotheses of the main stability theorem.

## Source correspondence

* Section IV:
  * Equation (19): `barK`, `barK_mulVec_etaVec`
  * Equation (20): `mathcalA`
  * Equation (21): `mathcalB1`, `mathcalB2`, `mathcalB`, `mathcalB_mulVec`
  * Equation (25): `barQ`, `barQ_isSymm`, `dotProduct_barQ_etaVec`
  * Equation (26): `matrixPsi`, `matrixPsi_isSymm`
  * Equation (27): `matrixLambda`, `matrixLambda_isSymm`
  * Equation (28) and main theorem: `closedLoop_lyapunov_deriv_nonpos`,
    `closedLoop_lyapunov_antitone`, `closedLoop_asymptotic_stability`
  * Equation (29): `IsClosedLoopCascadeSol`,
    `isClosedLoopCascadeSol_of_shift`
  * Equation (36): `lyapunovFunctional`
  * Equation (37): `etaVec`
  * Equation (38): `hasDerivAt_etaVec`
  * Equation (39) and Section IV proof equations: `lambdaVec`, `integral_weighted_transport_deriv`,
    `hasDerivAt_lyapunovFunctional`, `deriv_lyapunovFunctional_le_lambda`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_02579

open Filter Finset Matrix MeasureTheory Topology intervalIntegral

/-! ### Section IV.A: Augmented Index Types and Block Matrices `(19)`–`(27)` -/

/-- Index type $(\mathrm{Fin}\,n \oplus \mathrm{Fin}\,N) \oplus \mathrm{Fin}\,l$ for the augmented
state vector $\eta(t) = [X(t)^\top, \hat{u}_d(t)^\top, \Omega(t)^\top]^\top \in
\mathbb{R}^{n + N + l}$. -/
abbrev AugIdx (n N l : ℕ) : Type :=
  (Fin n ⊕ Fin N) ⊕ Fin l

/-- The cardinality of `AugIdx n N l` is $n + N + l$. -/
theorem card_augIdx (n N l : ℕ) : Fintype.card (AugIdx n N l) = n + N + l := by
  simp [AugIdx]

/-- Canonical equivalence between `AugIdx n N l` and `Fin (n + N + l)`. -/
@[expose] def augIdxEquiv (n N l : ℕ) : AugIdx n N l ≃ Fin (n + N + l) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin l))).trans finSumFinEquiv

/-- Index type $\mathrm{AugIdx}\,n\,N\,l \oplus \mathrm{Fin}\,1$ for the $(n + N + l + 1) \times
(n + N + l + 1)$ LMI matrix $\Lambda$. -/
abbrev LambdaIdx (n N l : ℕ) : Type :=
  AugIdx n N l ⊕ Fin 1

/-- The cardinality of `LambdaIdx n N l` is $n + N + l + 1$. -/
theorem card_lambdaIdx (n N l : ℕ) : Fintype.card (LambdaIdx n N l) = n + N + l + 1 := by
  simp [LambdaIdx]

/-- Canonical equivalence between `LambdaIdx n N l` and `Fin (n + N + l + 1)`. -/
@[expose] def lambdaIdxEquiv (n N l : ℕ) : LambdaIdx n N l ≃ Fin (n + N + l + 1) :=
  (Equiv.sumCongr (augIdxEquiv n N l) (Equiv.refl (Fin 1))).trans finSumFinEquiv

/-- Augmented feedback gain row matrix
$$\bar{K} = \begin{bmatrix} K_2 & K_1 & 0_{1 \times l} \end{bmatrix} \in
  \mathbb{R}^{1 \times (n + N + l)}.$$ -/
@[expose] noncomputable def barK {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) : Matrix (Fin 1) (AugIdx n N l) ℝ :=
  Matrix.of fun r idx ↦
    match idx with
    | Sum.inl (Sum.inl i) => gainK2 A K D r i
    | Sum.inl (Sum.inr j) => gainK1 A B K D N r j
    | Sum.inr _ => 0

/-- Plant-state block entry of `barK`. -/
@[simp, grind =]
theorem barK_inl_inl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N l : ℕ) (r : Fin 1) (i : Fin n) :
    barK A B K D N l r (Sum.inl (Sum.inl i)) = gainK2 A K D r i := rfl

/-- Controller-state block entry of `barK`. -/
@[simp, grind =]
theorem barK_inl_inr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N l : ℕ) (r : Fin 1) (j : Fin N) :
    barK A B K D N l r (Sum.inl (Sum.inr j)) = gainK1 A B K D N r j := rfl

/-- Legendre-projection block entry of `barK`. -/
@[simp, grind =]
theorem barK_inr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N l : ℕ) (r : Fin 1) (k : Fin l) :
    barK A B K D N l r (Sum.inr k) = 0 := rfl

/-- Augmented system state matrix
$$\mathcal{A} = \begin{bmatrix}
  A & 0_{n \times N} & 0_{n \times l} \\
  \tilde{B}_d & \tilde{A}_d & 0_{N \times l} \\
  0_{l \times n} & 0_{l \times N} & -\frac{1}{D} M
\end{bmatrix} \in \mathbb{R}^{(n + N + l) \times (n + N + l)}.$$ -/
@[expose] noncomputable def mathcalA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) : Matrix (AugIdx n N l) (AugIdx n N l) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A 0 (tildeBd A B K D N) (tildeAd A B K D N))
    0 0 (-(1 / D) • matrixM l)

/-- Inlet boundary input column matrix
$$\mathcal{B}_1 = \begin{bmatrix} 0_{n \times 1} \\ 0_{N \times 1} \\ L(D) \end{bmatrix} \in
  \mathbb{R}^{(n + N + l) \times 1}.$$ -/
@[expose] def mathcalB1 (n N l : ℕ) : Matrix (AugIdx n N l) (Fin 1) ℝ :=
  Matrix.of fun idx c ↦
    match idx with
    | Sum.inl _ => 0
    | Sum.inr k => vecLD l k c

/-- Top $(n + N)$-block entry of `mathcalB1`. -/
@[simp, grind =]
theorem mathcalB1_inl (n N l : ℕ) (ij : Fin n ⊕ Fin N) (c : Fin 1) :
    mathcalB1 n N l (Sum.inl ij) c = 0 :=
  rfl

/-- Bottom Legendre-block entry of `mathcalB1`. -/
@[simp, grind =]
theorem mathcalB1_inr (n N l : ℕ) (k : Fin l) (c : Fin 1) :
    mathcalB1 n N l (Sum.inr k) c = vecLD l k c :=
  rfl

/-- Outlet boundary input column matrix
$$\mathcal{B}_2 = \begin{bmatrix} B \\ 0_{N \times 1} \\ -L(0) \end{bmatrix} \in
  \mathbb{R}^{(n + N + l) \times 1}.$$ -/
@[expose] def mathcalB2 {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (N l : ℕ) :
    Matrix (AugIdx n N l) (Fin 1) ℝ :=
  Matrix.of fun idx c ↦
    match idx with
    | Sum.inl (Sum.inl i) => B i c
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr k => -vecL0 l k c

/-- Plant-state block entry of `mathcalB2`. -/
@[simp, grind =]
theorem mathcalB2_inl_inl {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (N l : ℕ)
    (i : Fin n) (c : Fin 1) :
    mathcalB2 B N l (Sum.inl (Sum.inl i)) c = B i c :=
  rfl

/-- Controller-state block entry of `mathcalB2`. -/
@[simp, grind =]
theorem mathcalB2_inl_inr {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (N l : ℕ)
    (j : Fin N) (c : Fin 1) :
    mathcalB2 B N l (Sum.inl (Sum.inr j)) c = 0 :=
  rfl

/-- Legendre-projection block entry of `mathcalB2`. -/
@[simp, grind =]
theorem mathcalB2_inr {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (N l : ℕ)
    (k : Fin l) (c : Fin 1) :
    mathcalB2 B N l (Sum.inr k) c = -vecL0 l k c :=
  rfl

/-- Combined boundary input matrix
$$\mathcal{B} = \begin{bmatrix} \mathcal{B}_1 & \mathcal{B}_2 \end{bmatrix} \in
  \mathbb{R}^{(n + N + l) \times (1 + 1)}.$$ -/
@[expose] def mathcalB {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (N l : ℕ) :
    Matrix (AugIdx n N l) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun idx c ↦
    match c with
    | Sum.inl c1 => mathcalB1 n N l idx c1
    | Sum.inr c2 => mathcalB2 B N l idx c2

/-- Action of $\mathcal{B} = [\mathcal{B}_1, \mathcal{B}_2]$ on a 2-component boundary vector
$[u_D, u_0]^\top$. -/
theorem mathcalB_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin 1) ℝ) (N l : ℕ)
    (uD u0 : ℝ) (idx : AugIdx n N l) :
    (mathcalB B N l *ᵥ Sum.elim (fun _ : Fin 1 ↦ uD) (fun _ : Fin 1 ↦ u0)) idx =
      mathcalB1 n N l idx 0 * uD + mathcalB2 B N l idx 0 * u0 := by
  simp [mathcalB, mulVec, dotProduct]

/-- Augmented Legendre weight matrix
$$\bar{Q} = \begin{bmatrix}
  0_{n \times n} & 0_{n \times N} & 0_{n \times l} \\
  0_{N \times n} & 0_{N \times N} & 0_{N \times l} \\
  0_{l \times n} & 0_{l \times N} & Q
\end{bmatrix} \in \mathbb{R}^{(n + N + l) \times (n + N + l)}.$$ -/
@[expose] def barQ (n N l : ℕ) : Matrix (AugIdx n N l) (AugIdx n N l) ℝ :=
  Matrix.fromBlocks 0 0 0 (matrixQ l)

/-- The augmented Legendre weight matrix $\bar{Q}$ is symmetric. -/
theorem barQ_isSymm (n N l : ℕ) : (barQ n N l).IsSymm := by
  simp only [Matrix.IsSymm, barQ, Matrix.fromBlocks_transpose, transpose_zero,
    (matrixQ_isSymm l).eq]

/-- The top-left $(n + N + l) \times (n + N + l)$ LMI block matrix
$$\Psi = \mathcal{A}^\top P + P \mathcal{A} + \alpha(1 + D)\bar{K}^\top \bar{K}
  - \frac{\alpha}{D}\bar{Q} + P \mathcal{B}_1 \bar{K} + \bar{K}^\top \mathcal{B}_1^\top P.$$ -/
@[expose] noncomputable def matrixPsi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    Matrix (AugIdx n N l) (AugIdx n N l) ℝ :=
  (mathcalA A B K D N l)ᵀ * P + P * (mathcalA A B K D N l) +
    (α * (1 + D)) • ((barK A B K D N l)ᵀ * (barK A B K D N l)) -
    (α / D) • (barQ n N l) +
    P * (mathcalB1 n N l) * (barK A B K D N l) +
    (barK A B K D N l)ᵀ * (mathcalB1 n N l)ᵀ * P

/-- The $(n + N + l + 1) \times (n + N + l + 1)$ LMI stability matrix
$$\Lambda = \begin{bmatrix}
  \Psi & P \mathcal{B}_2 \\
  \mathcal{B}_2^\top P & -\alpha
\end{bmatrix}.$$ -/
@[expose] noncomputable def matrixLambda {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ) :
    Matrix (LambdaIdx n N l) (LambdaIdx n N l) ℝ :=
  Matrix.fromBlocks (matrixPsi A B K D N l P α) (P * mathcalB2 B N l)
    ((mathcalB2 B N l)ᵀ * P) (Matrix.of fun _ _ ↦ -α)

/-- If $P$ is symmetric, then $\Psi$ is symmetric. -/
theorem matrixPsi_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) {P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ}
    (hP : P.IsSymm) (α : ℝ) :
    (matrixPsi A B K D N l P α).IsSymm := by
  rw [Matrix.IsSymm, matrixPsi]
  simp only [transpose_add, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
    hP.eq, (barQ_isSymm n N l).eq, Matrix.mul_assoc]
  abel

/-- If $P$ is symmetric, then $\Lambda$ is symmetric. -/
theorem matrixLambda_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N l : ℕ) {P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ}
    (hP : P.IsSymm) (α : ℝ) :
    (matrixLambda A B K D N l P α).IsSymm := by
  simp only [Matrix.IsSymm, matrixLambda, Matrix.fromBlocks_transpose,
    (matrixPsi_isSymm A B K D N l hP α).eq, transpose_mul, transpose_transpose, hP.eq]
  rfl

/-! ### Section IV.B: Closed-Loop ODE-PDE Cascade, Augmented State, and Lyapunov Functional -/

/-- Solution predicate for the closed-loop ODE-PDE cascade interconnecting the plant, transport
PDE, and finite-dimensional dynamic state-feedback controller:
$$\begin{cases}
  \dot{X}(t) = A X(t) + B u(0, t), \\
  \partial_t u(\zeta, t) = \partial_\zeta u(\zeta, t), \quad \zeta \in [0, D], \\
  u(D, t) = K_1 \hat{u}_d(t) + K_2 X(t), \\
  \dot{\hat{u}}_d(t) = \tilde{A}_d \hat{u}_d(t) + \tilde{B}_d X(t),
\end{cases}$$
together with spatial $C^1$ regularity on $[0, D]$ and Leibniz differentiation under the spatial
integral for the Legendre projections and weighted transport energy. -/
def IsClosedLoopCascadeSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i : Fin n,
    HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * u 0 t) t) ∧
  (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
    HasDerivAt (fun s ↦ u ζ s) (deriv (fun y ↦ u y t) ζ) t) ∧
  (∀ t ≥ 0,
    ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D) ∧
    ContinuousOn (fun ζ ↦ deriv (fun y ↦ u y t) ζ) (Set.Icc 0 D) ∧
    ∀ ζ ∈ Set.Icc 0 D, HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) ∧
  (∀ t ≥ 0,
    u D t = ((gainK1 A B K D N) *ᵥ ud t) 0 + ((gainK2 A K D) *ᵥ X t) 0) ∧
  (∀ t ≥ 0, ∀ j : Fin N,
    HasDerivAt (fun s ↦ ud s j)
      ((tildeAd A B K D N *ᵥ ud t) j + (tildeBd A B K D N *ᵥ X t) j) t) ∧
  (∀ t ≥ 0, ∀ k : ℕ,
    HasDerivAt (fun s ↦ legendreProj D u k s)
      (∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * deriv (fun y ↦ u y t) ζ) t) ∧
  (∀ t ≥ 0,
    HasDerivAt (fun s ↦ ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ s) ^ 2)
      (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (2 * u ζ t * deriv (fun y ↦ u y t) ζ)) t)

theorem isClosedLoopCascadeSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClosedLoopCascadeSol A B K D N X ud u =
      ((∀ t ≥ 0, ∀ i : Fin n, HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * u 0 t) t) ∧
      (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0, HasDerivAt (fun s ↦ u ζ s) (deriv (fun y ↦ u y t) ζ) t) ∧
      (∀ t ≥ 0, ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D) ∧
        ContinuousOn (fun ζ ↦ deriv (fun y ↦ u y t) ζ) (Set.Icc 0 D) ∧
        ∀ ζ ∈ Set.Icc 0 D, HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) ∧
      (∀ t ≥ 0, u D t = ((gainK1 A B K D N) *ᵥ ud t) 0 + ((gainK2 A K D) *ᵥ X t) 0) ∧
      (∀ t ≥ 0, ∀ j : Fin N, HasDerivAt (fun s ↦ ud s j)
        ((tildeAd A B K D N *ᵥ ud t) j + (tildeBd A B K D N *ᵥ X t) j) t) ∧
      (∀ t ≥ 0, ∀ k : ℕ, HasDerivAt (fun s ↦ legendreProj D u k s)
        (∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * deriv (fun y ↦ u y t) ζ) t) ∧
      (∀ t ≥ 0, HasDerivAt (fun s ↦ ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ s) ^ 2)
        (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (2 * u ζ t * deriv (fun y ↦ u y t) ζ)) t)) := by
  unfold IsClosedLoopCascadeSol; rfl

@[grind =]
theorem isClosedLoopCascadeSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClosedLoopCascadeSol A B K D N X ud u ↔
      (∀ t ≥ 0, ∀ i : Fin n, HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * u 0 t) t) ∧
      (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0, HasDerivAt (fun s ↦ u ζ s) (deriv (fun y ↦ u y t) ζ) t) ∧
      (∀ t ≥ 0, ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D) ∧
        ContinuousOn (fun ζ ↦ deriv (fun y ↦ u y t) ζ) (Set.Icc 0 D) ∧
        ∀ ζ ∈ Set.Icc 0 D, HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) ∧
      (∀ t ≥ 0, u D t = ((gainK1 A B K D N) *ᵥ ud t) 0 + ((gainK2 A K D) *ᵥ X t) 0) ∧
      (∀ t ≥ 0, ∀ j : Fin N, HasDerivAt (fun s ↦ ud s j)
        ((tildeAd A B K D N *ᵥ ud t) j + (tildeBd A B K D N *ᵥ X t) j) t) ∧
      (∀ t ≥ 0, ∀ k : ℕ, HasDerivAt (fun s ↦ legendreProj D u k s)
        (∫ ζ in (0 : ℝ)..D, shiftedLegendreOn D k ζ * deriv (fun y ↦ u y t) ζ) t) ∧
      (∀ t ≥ 0, HasDerivAt (fun s ↦ ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ s) ^ 2)
        (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (2 * u ζ t * deriv (fun y ↦ u y t) ζ)) t) := by
  rw [isClosedLoopCascadeSol_def]

/-- Differentiation under the interval integral for a spatial weight $P(\zeta)$ multiplied by a
$C^1$ travelling wave $g(s + \zeta - D)$. -/
private theorem hasDerivAt_integral_mul_shift (D : ℝ) (P g g' : ℝ → ℝ)
    (hP : Continuous P) (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : Continuous g') (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ζ in (0 : ℝ)..D, P ζ * g (s + ζ - D))
      (∫ ζ in (0 : ℝ)..D, P ζ * g' (t + ζ - D)) t := by
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg y).differentiableAt
  have hg_cont : Continuous g := hg_diff.continuous
  let S : Set ℝ := Set.Icc (t - 1) (t + 1)
  have hS_nhds : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (S ×ˢ Set.uIcc 0 D) := isCompact_Icc.prod isCompact_uIcc
  have hContF' : Continuous fun p : ℝ × ℝ ↦ P p.2 * g' (p.1 + p.2 - D) :=
    (hP.comp continuous_snd).mul
      (hg'.comp ((continuous_fst.add continuous_snd).sub continuous_const))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hContF'.continuousOn
  have hDeriv : ∀ ζ x,
      HasDerivAt (fun s ↦ P ζ * g (s + ζ - D)) (P ζ * g' (x + ζ - D)) x := by
    intro ζ x
    have h1 : HasDerivAt (fun s : ℝ ↦ s + ζ - D) 1 x := by
      simpa using ((hasDerivAt_id x).add_const ζ).sub_const D
    have h2 := (hg (x + ζ - D)).comp x h1
    rw [mul_one] at h2
    exact h2.const_mul (P ζ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ζ ↦ P ζ * g (s + ζ - D)) (F' := fun s ζ ↦ P ζ * g' (s + ζ - D))
    (bound := fun _ ↦ M) hS_nhds
    (Filter.Eventually.of_forall fun _ ↦
      (hP.mul (hg_cont.comp ((continuous_const.add continuous_id).sub continuous_const)))
        |>.aestronglyMeasurable)
    ((hP.mul (hg_cont.comp ((continuous_const.add continuous_id).sub continuous_const)))
      |>.intervalIntegrable 0 D)
    ((hP.mul (hg'.comp ((continuous_const.add continuous_id).sub continuous_const)))
      |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ hζ x hx ↦ hM (x, ζ) ⟨hx, Set.uIoc_subset_uIcc hζ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ζ _ x _ ↦ hDeriv ζ x)).2

/-- Any $C^1$ travelling-wave transport profile $u(\zeta, t) = U(t + \zeta - D)$ satisfying the
plant ODE, controller ODE, and boundary feedback relation $U(t) = K_1 \hat{u}_d(t) + K_2 X(t)$
forms a valid solution of the closed-loop ODE-PDE cascade `IsClosedLoopCascadeSol` and satisfies
the characteristic propagation identity $u(\zeta, t) = u(D, t + \zeta - D)$. -/
theorem isClosedLoopCascadeSol_of_shift {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (U : ℝ → ℝ)
    (hDiff : Differentiable ℝ U) (hContDeriv : Continuous (deriv U))
    (hX : ∀ t ≥ 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * U (t - D)) t)
    (hU : ∀ t ≥ 0,
      U t = ((gainK1 A B K D N) *ᵥ ud t) 0 + ((gainK2 A K D) *ᵥ X t) 0)
    (hUd : ∀ t ≥ 0, ∀ j : Fin N,
      HasDerivAt (fun s ↦ ud s j)
        ((tildeAd A B K D N *ᵥ ud t) j + (tildeBd A B K D N *ᵥ X t) j) t) :
    IsClosedLoopCascadeSol A B K D N X ud (fun ζ t ↦ U (t + ζ - D)) ∧
      ∀ t ≥ D, ∀ ζ ∈ Set.Icc 0 D,
        (fun y s ↦ U (s + y - D)) ζ t =
          (fun y s ↦ U (s + y - D)) D (t + ζ - D) := by
  have hSpatial : ∀ ζ t : ℝ,
      HasDerivAt (fun y ↦ U (t + y - D)) (deriv U (t + ζ - D)) ζ := by
    intro ζ t
    have h1 : HasDerivAt (fun y : ℝ ↦ t + y - D) 1 ζ := by
      simpa using ((hasDerivAt_id ζ).const_add t).sub_const D
    have h2 := (hDiff (t + ζ - D)).hasDerivAt.comp ζ h1
    rw [mul_one] at h2; exact h2
  have hTime : ∀ ζ t : ℝ,
      HasDerivAt (fun s ↦ U (s + ζ - D)) (deriv U (t + ζ - D)) t := by
    intro ζ t
    have h1 : HasDerivAt (fun s : ℝ ↦ s + ζ - D) 1 t := by
      simpa using ((hasDerivAt_id t).add_const ζ).sub_const D
    have h2 := (hDiff (t + ζ - D)).hasDerivAt.comp t h1
    rw [mul_one] at h2; exact h2
  refine ⟨⟨?_, ?_, ?_, ?_, hUd, ?_, ?_⟩, ?_⟩
  · intro t ht i; simpa using hX t ht i
  · intro ζ _ t _; rw [(hSpatial ζ t).deriv]; exact hTime ζ t
  · intro t _
    have hDerivEq : (fun ζ ↦ deriv (fun y ↦ U (t + y - D)) ζ) =
        fun ζ ↦ deriv U (t + ζ - D) := by ext ζ; exact (hSpatial ζ t).deriv
    refine ⟨?_, ?_, ?_⟩
    · exact (hDiff.continuous.comp
        ((continuous_const.add continuous_id).sub continuous_const)).continuousOn
    · rw [hDerivEq]
      exact (hContDeriv.comp
        ((continuous_const.add continuous_id).sub continuous_const)).continuousOn
    · intro ζ _; rw [(hSpatial ζ t).deriv]; exact hSpatial ζ t
  · intro t ht; simpa [add_sub_cancel_right] using hU t ht
  · intro t _ k
    have hDerivEq :
        (∫ ζ in (0 : ℝ)..D,
          shiftedLegendreOn D k ζ * deriv (fun y ↦ U (t + y - D)) ζ) =
        ∫ ζ in (0 : ℝ)..D,
          shiftedLegendreOn D k ζ * deriv U (t + ζ - D) := by
      refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
      rw [(hSpatial ζ t).deriv]
    rw [hDerivEq]
    simp_rw [legendreProj_def]
    exact hasDerivAt_integral_mul_shift D (shiftedLegendreOn D k) U (deriv U)
      (continuous_shiftedLegendreOn D k) (fun y ↦ (hDiff y).hasDerivAt) hContDeriv t
  · intro t _
    have hDerivEq :
        (∫ ζ in (0 : ℝ)..D,
          (1 + ζ) * (2 * U (t + ζ - D) * deriv (fun y ↦ U (t + y - D)) ζ)) =
        ∫ ζ in (0 : ℝ)..D,
          (1 + ζ) * (2 * U (t + ζ - D) * deriv U (t + ζ - D)) := by
      refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
      rw [(hSpatial ζ t).deriv]
    rw [hDerivEq]
    have hSqDeriv : ∀ y, HasDerivAt (fun z ↦ U z ^ 2) (2 * U y * deriv U y) y := by
      intro y; convert (hDiff y).hasDerivAt.pow 2 using 1; ring
    exact hasDerivAt_integral_mul_shift D (fun ζ ↦ 1 + ζ) (fun z ↦ U z ^ 2)
      (fun z ↦ 2 * U z * deriv U z) (continuous_const.add continuous_id) hSqDeriv
      ((continuous_const.mul hDiff.continuous).mul hContDeriv) t
  · intro t _ ζ _; dsimp; ring_nf

/-- Augmented state vector
$$\eta(t) = \begin{bmatrix} X(t) \\ \hat{u}_d(t) \\ \Omega(t) \end{bmatrix} \in
  \mathbb{R}^{n + N + l}.$$ -/
@[expose] noncomputable def etaVec {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    AugIdx n N l → ℝ :=
  Sum.elim (Sum.elim (X t) (ud t)) (legendreProjVec D l u t)

/-- Plant-state component of `etaVec`. -/
@[simp, grind =]
theorem etaVec_inl_inl {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (i : Fin n) :
    etaVec D l X ud u t (Sum.inl (Sum.inl i)) = X t i :=
  rfl

/-- Controller-state component of `etaVec`. -/
@[simp, grind =]
theorem etaVec_inl_inr {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (j : Fin N) :
    etaVec D l X ud u t (Sum.inl (Sum.inr j)) = ud t j :=
  rfl

/-- Legendre-projection component of `etaVec`. -/
@[simp, grind =]
theorem etaVec_inr {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (k : Fin l) :
    etaVec D l X ud u t (Sum.inr k) = legendreProjVec D l u t k :=
  rfl

/-- Squared Euclidean norm of `etaVec` decomposes into the sum of squared norms of $X(t)$,
$\hat{u}_d(t)$, and $\Omega(t)$. -/
theorem dotProduct_etaVec_self {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    dotProduct (etaVec D l X ud u t) (etaVec D l X ud u t) =
      dotProduct (X t) (X t) + dotProduct (ud t) (ud t) +
        dotProduct (legendreProjVec D l u t) (legendreProjVec D l u t) := by
  simp only [etaVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Along any closed-loop solution, the inlet boundary value satisfies
$u(D, t) = \bar{K} \eta(t)$ for all $t \ge 0$. -/
theorem barK_mulVec_etaVec {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u) {t : ℝ} (ht : t ≥ 0) :
    ((barK A B K D N l) *ᵥ etaVec D l X ud u t) 0 = u D t := by
  rw [hSol.2.2.2.1 t ht]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, barK_inl_inl, barK_inl_inr, barK_inr,
    etaVec_inl_inl, etaVec_inl_inr, zero_mul, Finset.sum_const_zero, add_zero]
  ring

/-- The quadratic form of $\bar{Q}$ on $\eta(t)$ equals the Legendre weight quadratic form
$\Omega(t)^\top Q \Omega(t)$. -/
theorem dotProduct_barQ_etaVec {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    dotProduct (etaVec D l X ud u t) (barQ n N l *ᵥ etaVec D l X ud u t) =
      dotProduct (legendreProjVec D l u t) (matrixQ l *ᵥ legendreProjVec D l u t) := by
  simp [etaVec, barQ, mulVec, dotProduct]

/-- Augmented state differential equation along any solution of the closed-loop ODE-PDE cascade:
$$\dot{\eta}(t) = \mathcal{A}\eta(t) + \mathcal{B}_1 u(D, t) + \mathcal{B}_2 u(0, t).$$ -/
theorem hasDerivAt_etaVec {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    {D : ℝ} (hD : 0 < D) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u)
    {t : ℝ} (ht : t ≥ 0) (idx : AugIdx n N l) :
    HasDerivAt (fun s ↦ etaVec D l X ud u s idx)
      ((mathcalA A B K D N l *ᵥ etaVec D l X ud u t) idx +
        (mathcalB1 n N l) idx 0 * u D t +
        (mathcalB2 B N l) idx 0 * u 0 t) t := by
  rcases idx with (i | j) | k
  · have hRHS :
        (mathcalA A B K D N l *ᵥ etaVec D l X ud u t) (Sum.inl (Sum.inl i)) +
          (mathcalB1 n N l) (Sum.inl (Sum.inl i)) 0 * u D t +
          (mathcalB2 B N l) (Sum.inl (Sum.inl i)) 0 * u 0 t =
        (A *ᵥ X t) i + B i 0 * u 0 t := by
      simp only [mathcalA, etaVec, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        zero_mulVec, add_zero, mathcalB1_inl, mathcalB2_inl_inl, zero_mul]
    rw [hRHS]; exact hSol.1 t ht i
  · have hRHS :
        (mathcalA A B K D N l *ᵥ etaVec D l X ud u t) (Sum.inl (Sum.inr j)) +
          (mathcalB1 n N l) (Sum.inl (Sum.inr j)) 0 * u D t +
          (mathcalB2 B N l) (Sum.inl (Sum.inr j)) 0 * u 0 t =
        (tildeAd A B K D N *ᵥ ud t) j + (tildeBd A B K D N *ᵥ X t) j := by
      simp only [mathcalA, etaVec, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, Pi.add_apply,
        mathcalB1_inl, mathcalB2_inl_inr, zero_mul]
      ring
    rw [hRHS]; exact hSol.2.2.2.2.1 t ht j
  · have hReg := hSol.2.2.1 t ht
    have huζ : ∀ ζ ∈ Set.uIcc 0 D,
        HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ := by
      rw [Set.uIcc_of_le hD.le]; exact hReg.2.2
    have huζ_int : IntervalIntegrable (fun ζ ↦ deriv (fun y ↦ u y t) ζ) volume 0 D := by
      have hCont : ContinuousOn (fun ζ ↦ deriv (fun y ↦ u y t) ζ) (Set.uIcc 0 D) := by
        rw [Set.uIcc_of_le hD.le]; exact hReg.2.1
      exact hCont.intervalIntegrable
    have hLeg := hasDerivAt_legendreProjVec hD.ne' k
      (u_ζ := fun ζ s ↦ deriv (fun y ↦ u y s) ζ)
      (hSol.2.2.2.2.2.1 t ht k) huζ huζ_int
    have hRHS :
        (mathcalA A B K D N l *ᵥ etaVec D l X ud u t) (Sum.inr k) +
          (mathcalB1 n N l) (Sum.inr k) 0 * u D t +
          (mathcalB2 B N l) (Sum.inr k) 0 * u 0 t =
        vecLD l k 0 * u D t - vecL0 l k 0 * u 0 t -
          (1 / D) * (matrixM l *ᵥ legendreProjVec D l u t) k := by
      simp only [mathcalA, etaVec, fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inr,
        zero_mulVec, zero_add, smul_mulVec, Pi.smul_apply, smul_eq_mul,
        mathcalB1_inr, mathcalB2_inr, neg_mul]
      ring
    rw [hRHS]; exact hLeg

/-- Legendre-projection Lyapunov functional
$$V(t) = \eta(t)^\top P \eta(t) + \alpha \int_0^D (1 + \zeta) u(\zeta, t)^2\,d\zeta.$$ -/
@[expose] noncomputable def lyapunovFunctional {n N l : ℕ} (D : ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (α : ℝ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  dotProduct (etaVec D l X ud u t) (P *ᵥ etaVec D l X ud u t) +
    α * ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2

/-- Augmented boundary state vector $[\eta(t)^\top, u(0, t)]^\top \in \mathbb{R}^{n + N + l + 1}$
appearing in the LMI quadratic form. -/
@[expose] noncomputable def lambdaVec {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    LambdaIdx n N l → ℝ :=
  Sum.elim (etaVec D l X ud u t) (fun _ ↦ u 0 t)

/-- Augmented-state component of `lambdaVec`. -/
@[simp, grind =]
theorem lambdaVec_inl {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ)
    (idx : AugIdx n N l) :
    lambdaVec D l X ud u t (Sum.inl idx) = etaVec D l X ud u t idx :=
  rfl

/-- Outlet-boundary component of `lambdaVec`. -/
@[simp, grind =]
theorem lambdaVec_inr {n N : ℕ} (D : ℝ) (l : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (c : Fin 1) :
    lambdaVec D l X ud u t (Sum.inr c) = u 0 t :=
  rfl

/-- Spatial integration-by-parts identity for the weighted transport energy derivative:
$$\int_0^D (1 + \zeta)\bigl(2 u(\zeta, t)\,\partial_\zeta u(\zeta, t)\bigr)\,d\zeta
  = (1 + D) u(D, t)^2 - u(0, t)^2 - \int_0^D u(\zeta, t)^2\,d\zeta.$$ -/
theorem integral_weighted_transport_deriv {D : ℝ} (hD : 0 < D)
    {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hu_cont : ContinuousOn (fun ζ ↦ u ζ t) (Set.Icc 0 D))
    (hu'_cont : ContinuousOn (fun ζ ↦ deriv (fun y ↦ u y t) ζ) (Set.Icc 0 D))
    (hu_deriv : ∀ ζ ∈ Set.Icc 0 D, HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) :
    (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (2 * u ζ t * deriv (fun y ↦ u y t) ζ)) =
      (1 + D) * (u D t) ^ 2 - (u 0 t) ^ 2 - ∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 + ζ) * (u ζ t) ^ 2
  have hu_uIcc : ContinuousOn (fun ζ ↦ u ζ t) (Set.uIcc 0 D) := by
    rwa [Set.uIcc_of_le hD.le]
  have hu'_uIcc : ContinuousOn (fun ζ ↦ deriv (fun y ↦ u y t) ζ) (Set.uIcc 0 D) := by
    rwa [Set.uIcc_of_le hD.le]
  have hFDeriv : ∀ ζ ∈ Set.uIcc 0 D,
      HasDerivAt F ((u ζ t) ^ 2 + (1 + ζ) * (2 * u ζ t * deriv (fun y ↦ u y t) ζ)) ζ := by
    intro ζ hζ
    rw [Set.uIcc_of_le hD.le] at hζ
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 ζ := (hasDerivAt_id ζ).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ (u y t) ^ 2)
        (2 * u ζ t * deriv (fun y ↦ u y t) ζ) ζ := by
      convert (hu_deriv ζ hζ).pow 2 using 1; ring
    convert h1.mul h2 using 1; ring
  have hInt1 : IntervalIntegrable (fun ζ ↦ (u ζ t) ^ 2) volume 0 D :=
    (hu_uIcc.pow 2).intervalIntegrable
  have hInt2 : IntervalIntegrable
      (fun ζ ↦ (1 + ζ) * (2 * u ζ t * deriv (fun y ↦ u y t) ζ)) volume 0 D :=
    ((continuousOn_const.add continuousOn_id).mul
      ((continuousOn_const.mul hu_uIcc).mul hu'_uIcc)).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hFDeriv (hInt1.add hInt2)
  rw [intervalIntegral.integral_add hInt1 hInt2] at hFTC
  dsimp [F] at hFTC; linarith

/-! ### Section IV.C: Lyapunov Time Derivative and Closed-Loop Stability (Theorem 1) -/

private theorem dotProduct_mulVec_isSymm {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (u v : ι → ℝ) :
    dotProduct (P *ᵥ u) v = dotProduct u (P *ᵥ v) := by
  nth_rw 2 [← hP.eq]
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Exact algebraic expansion of the LMI quadratic form
$[\eta(t)^\top, u(0, t)] \Lambda [\eta(t)^\top, u(0, t)]^\top$ along a closed-loop trajectory. -/
theorem dotProduct_matrixLambda_lambdaVec {n N l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (hP : P.IsSymm) (α : ℝ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u) {t : ℝ} (ht : t ≥ 0) :
    dotProduct (lambdaVec D l X ud u t)
        (matrixLambda A B K D N l P α *ᵥ lambdaVec D l X ud u t) =
      2 * dotProduct (etaVec D l X ud u t)
        (P *ᵥ fun idx ↦
          (mathcalA A B K D N l *ᵥ etaVec D l X ud u t) idx +
            (mathcalB1 n N l) idx 0 * u D t +
            (mathcalB2 B N l) idx 0 * u 0 t) +
      α * (1 + D) * (u D t) ^ 2 - α * (u 0 t) ^ 2 -
      (α / D) * dotProduct (legendreProjVec D l u t)
        (matrixQ l *ᵥ legendreProjVec D l u t) := by
  let η := etaVec D l X ud u t
  let Kbar := barK A B K D N l
  let AA := mathcalA A B K D N l
  let B1 := mathcalB1 n N l
  let B2 := mathcalB2 B N l
  have huD : (Kbar *ᵥ η) 0 = u D t := barK_mulVec_etaVec A B K D l X ud u hSol ht
  have hKbar_vec : Kbar *ᵥ η = fun _ ↦ u D t := by ext c; fin_cases c; exact huD
  have hB1_vec : B1 *ᵥ (fun _ ↦ u D t) = fun idx ↦ B1 idx 0 * u D t := by
    ext idx; simp [mulVec, dotProduct]
  have hB2_vec : B2 *ᵥ (fun _ ↦ u 0 t) = fun idx ↦ B2 idx 0 * u 0 t := by
    ext idx; simp [mulVec, dotProduct]
  have hQ : dotProduct η (barQ n N l *ᵥ η) =
      dotProduct (legendreProjVec D l u t) (matrixQ l *ᵥ legendreProjVec D l u t) :=
    dotProduct_barQ_etaVec D l X ud u t
  have hSumDot : ∀ (x : AugIdx n N l → ℝ) (y : Fin 1 → ℝ),
      dotProduct (Sum.elim η (fun _ : Fin 1 ↦ u 0 t)) (Sum.elim x y) =
        dotProduct η x + dotProduct (fun _ : Fin 1 ↦ u 0 t) y :=
    fun _ _ ↦ by simp [dotProduct]
  have hLambdaExpand :
      dotProduct (lambdaVec D l X ud u t)
          (matrixLambda A B K D N l P α *ᵥ lambdaVec D l X ud u t) =
        dotProduct η (matrixPsi A B K D N l P α *ᵥ η) +
          dotProduct η ((P * B2) *ᵥ fun _ ↦ u 0 t) +
          dotProduct (fun _ : Fin 1 ↦ u 0 t) (((B2ᵀ * P) *ᵥ η)) -
          α * (u 0 t) ^ 2 := by
    change dotProduct (Sum.elim η (fun _ : Fin 1 ↦ u 0 t))
      (Matrix.fromBlocks (matrixPsi A B K D N l P α) (P * B2) (B2ᵀ * P)
        (Matrix.of fun _ _ ↦ -α) *ᵥ Sum.elim η (fun _ : Fin 1 ↦ u 0 t)) = _
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hSumDot,
      dotProduct_add, dotProduct_add]
    have hNegAlpha :
        dotProduct (fun _ : Fin 1 ↦ u 0 t) ((Matrix.of fun _ _ : Fin 1 ↦ -α) *ᵥ fun _ ↦ u 0 t) =
          -α * (u 0 t) ^ 2 := by
      simp [mulVec, dotProduct]; ring
    rw [hNegAlpha]; ring
  have hB2_left : dotProduct η ((P * B2) *ᵥ fun _ ↦ u 0 t) =
      dotProduct η (P *ᵥ fun idx ↦ B2 idx 0 * u 0 t) := by
    rw [← mulVec_mulVec, hB2_vec]
  have hB2_right : dotProduct (fun _ : Fin 1 ↦ u 0 t) ((B2ᵀ * P) *ᵥ η) =
      dotProduct η (P *ᵥ fun idx ↦ B2 idx 0 * u 0 t) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hB2_vec,
      dotProduct_comm, dotProduct_mulVec_isSymm hP]
  have hAA_left : dotProduct η ((AAᵀ * P) *ᵥ η) = dotProduct η (P *ᵥ (AA *ᵥ η)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm,
      dotProduct_mulVec_isSymm hP]
  have hKbar_sq : dotProduct η ((Kbarᵀ * Kbar) *ᵥ η) = (u D t) ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, huD, sq]
  have hB1_left : dotProduct η ((P * B1 * Kbar) *ᵥ η) =
      dotProduct η (P *ᵥ fun idx ↦ B1 idx 0 * u D t) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hKbar_vec, hB1_vec]
  have hB1_right : dotProduct η ((Kbarᵀ * B1ᵀ * P) *ᵥ η) =
      dotProduct η (P *ᵥ fun idx ↦ B1 idx 0 * u D t) := by
    rw [← transpose_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec,
      hKbar_vec, hB1_vec, dotProduct_comm, dotProduct_mulVec_isSymm hP]
  have hSplit :
      dotProduct η
        (P *ᵥ fun idx ↦ (AA *ᵥ η) idx + B1 idx 0 * u D t + B2 idx 0 * u 0 t) =
      dotProduct η (P *ᵥ (AA *ᵥ η)) +
        dotProduct η (P *ᵥ fun idx ↦ B1 idx 0 * u D t) +
        dotProduct η (P *ᵥ fun idx ↦ B2 idx 0 * u 0 t) := by
    have hFun : (fun idx ↦ (AA *ᵥ η) idx + B1 idx 0 * u D t + B2 idx 0 * u 0 t) =
        (AA *ᵥ η) + (fun idx ↦ B1 idx 0 * u D t) + (fun idx ↦ B2 idx 0 * u 0 t) := by
      ext idx; rfl
    rw [hFun, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add]
  have hPsiExpand :
      dotProduct η (matrixPsi A B K D N l P α *ᵥ η) =
        dotProduct η (P *ᵥ (AA *ᵥ η)) + dotProduct η (P *ᵥ (AA *ᵥ η)) +
          α * (1 + D) * (u D t) ^ 2 -
          (α / D) * dotProduct (legendreProjVec D l u t)
            (matrixQ l *ᵥ legendreProjVec D l u t) +
          dotProduct η (P *ᵥ fun idx ↦ B1 idx 0 * u D t) +
          dotProduct η (P *ᵥ fun idx ↦ B1 idx 0 * u D t) := by
    unfold matrixPsi
    simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hPAA : (P * AA) *ᵥ η = P *ᵥ (AA *ᵥ η) := (mulVec_mulVec η P AA).symm
    rw [hAA_left, hPAA, hKbar_sq, hQ, hB1_left, hB1_right]
  rw [hLambdaExpand, hPsiExpand, hB2_left, hB2_right, hSplit]
  ring

/-- Time derivative of the quadratic form $s \mapsto v(s)^\top P v(s)$ for a symmetric matrix
$P$. -/
private theorem hasDerivAt_quadForm {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (hP : P.IsSymm) (v : ℝ → ι → ℝ) (v' : ι → ℝ) (t : ℝ)
    (hv : ∀ i : ι, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ dotProduct (v s) (P *ᵥ v s))
      (2 * dotProduct (v t) (P *ᵥ v')) t := by
  have hFn : (fun s ↦ dotProduct (v s) (P *ᵥ v s)) =
      fun s ↦ ∑ i : ι, ∑ j : ι, v s i * (P i j * v s j) := by
    ext s; simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hFn]
  have hSumDeriv : HasDerivAt
      (fun s ↦ ∑ i : ι, ∑ j : ι, v s i * (P i j * v s j))
      (∑ i : ι, ∑ j : ι, (v' i * (P i j * v t j) + v t i * (P i j * v' j))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hv i).mul ((hv j).const_mul (P i j))
  convert hSumDeriv using 1
  simp only [Finset.sum_add_distrib]
  have hLeft : (∑ i : ι, ∑ j : ι, v' i * (P i j * v t j)) =
      dotProduct (v t) (P *ᵥ v') := by
    rw [Finset.sum_comm]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hji : P i j = P j i := by
      simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hP j) i
    rw [hji]; ring
  have hRight : (∑ i : ι, ∑ j : ι, v t i * (P i j * v' j)) =
      dotProduct (v t) (P *ᵥ v') := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  linarith

/-- Exact time derivative of the Legendre-projection Lyapunov functional $V(t)$ along any
closed-loop trajectory:
$$\dot{V}(t) = \begin{bmatrix} \eta(t) \\ u(0, t) \end{bmatrix}^\top \Lambda
  \begin{bmatrix} \eta(t) \\ u(0, t) \end{bmatrix} -
  \alpha \left(\int_0^D u(\zeta, t)^2\,d\zeta - \frac{1}{D}\Omega(t)^\top Q \Omega(t)\right).$$ -/
theorem hasDerivAt_lyapunovFunctional {n N l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) {D : ℝ} (hD : 0 < D)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (hP : P.IsSymm) (α : ℝ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u) {t : ℝ} (ht : t ≥ 0) :
    HasDerivAt (lyapunovFunctional D P α X ud u)
      (dotProduct (lambdaVec D l X ud u t)
        (matrixLambda A B K D N l P α *ᵥ lambdaVec D l X ud u t) -
        α * ((∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) -
          (1 / D) * dotProduct (legendreProjVec D l u t)
            (matrixQ l *ᵥ legendreProjVec D l u t))) t := by
  have hQuad := hasDerivAt_quadForm P hP (etaVec D l X ud u)
    (fun idx ↦ (mathcalA A B K D N l *ᵥ etaVec D l X ud u t) idx +
      (mathcalB1 n N l) idx 0 * u D t + (mathcalB2 B N l) idx 0 * u 0 t)
    t (hasDerivAt_etaVec A B K hD l X ud u hSol ht)
  have hReg := hSol.2.2.1 t ht
  have hIntDeriv := (hSol.2.2.2.2.2.2 t ht).const_mul α
  rw [integral_weighted_transport_deriv hD hReg.1 hReg.2.1 hReg.2.2] at hIntDeriv
  unfold lyapunovFunctional
  convert hQuad.add hIntDeriv using 1
  rw [dotProduct_matrixLambda_lambdaVec A B K D P hP α X ud u hSol ht]
  ring

/-- Upper bound on the time derivative of the Lyapunov functional $V(t)$ via the shifted Legendre
Bessel inequality:
$$\dot{V}(t) \le \begin{bmatrix} \eta(t) \\ u(0, t) \end{bmatrix}^\top \Lambda
  \begin{bmatrix} \eta(t) \\ u(0, t) \end{bmatrix}.$$ -/
theorem deriv_lyapunovFunctional_le_lambda {n N l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) {D : ℝ} (hD : 0 < D)
    (P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ) (hP : P.IsSymm)
    {α : ℝ} (hα : 0 < α)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u) {t : ℝ} (ht : t ≥ 0) :
    deriv (lyapunovFunctional D P α X ud u) t ≤
      dotProduct (lambdaVec D l X ud u t)
        (matrixLambda A B K D N l P α *ᵥ lambdaVec D l X ud u t) := by
  rw [(hasDerivAt_lyapunovFunctional A B K hD P hP α X ud u hSol ht).deriv]
  have hBessel := legendre_orthogonality_ineq hD l (hSol.2.2.1 t ht).1
  have hDiffNonneg : 0 ≤ α * ((∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) -
      (1 / D) * dotProduct (legendreProjVec D l u t)
        (matrixQ l *ᵥ legendreProjVec D l u t)) :=
    mul_nonneg hα.le (sub_nonneg.mpr hBessel)
  linarith

/-- Under the LMI conditions $P > 0$, $\alpha > 0$, and $\Lambda < 0$, the Lyapunov functional
$V(t)$ is non-negative and its time derivative satisfies $\dot{V}(t) \le 0$ (and $\dot{V}(t) < 0$
whenever $[\eta(t)^\top, u(0, t)]^\top \ne 0$) for all $t \ge 0$. -/
theorem closedLoop_lyapunov_deriv_nonpos {n N l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) {D : ℝ} (hD : 0 < D)
    {P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ} (hP : P.PosDef)
    {α : ℝ} (hα : 0 < α)
    (hLambda : (-matrixLambda A B K D N l P α).PosDef)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u) {t : ℝ} (ht : t ≥ 0) :
    0 ≤ lyapunovFunctional D P α X ud u t ∧
      deriv (lyapunovFunctional D P α X ud u) t ≤ 0 ∧
      (lambdaVec D l X ud u t ≠ 0 → deriv (lyapunovFunctional D P α X ud u) t < 0) := by
  have hPSymm : P.IsSymm := hP.isHermitian
  have hPNonneg : 0 ≤ dotProduct (etaVec D l X ud u t) (P *ᵥ etaVec D l X ud u t) :=
    hP.posSemidef.dotProduct_mulVec_nonneg (etaVec D l X ud u t)
  have hIntNonneg : 0 ≤ ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2 := by
    refine intervalIntegral.integral_nonneg hD.le fun ζ hζ ↦ ?_
    exact mul_nonneg (by linarith [hζ.1]) (sq_nonneg _)
  have hVNonneg : 0 ≤ lyapunovFunctional D P α X ud u t :=
    add_nonneg hPNonneg (mul_nonneg hα.le hIntNonneg)
  have hDerivLe := deriv_lyapunovFunctional_le_lambda A B K hD P hPSymm hα X ud u hSol ht
  have hLambdaNonpos :
      dotProduct (lambdaVec D l X ud u t)
        (matrixLambda A B K D N l P α *ᵥ lambdaVec D l X ud u t) ≤ 0 := by
    have hNegNonneg :=
      hLambda.posSemidef.dotProduct_mulVec_nonneg (lambdaVec D l X ud u t)
    simp only [star_trivial, neg_mulVec, dotProduct_neg] at hNegNonneg
    linarith
  refine ⟨hVNonneg, le_trans hDerivLe hLambdaNonpos, fun hNe ↦ ?_⟩
  have hNegPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hLambda).2 hNe
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at hNegPos
  linarith

/-- Under the LMI conditions $P > 0$, $\alpha > 0$, and $\Lambda < 0$, the Lyapunov functional
$V(t)$ is non-increasing on $[0, \infty)$: for all $0 \le s \le t$, $V(t) \le V(s)$. -/
theorem closedLoop_lyapunov_antitone {n N l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) {D : ℝ} (hD : 0 < D)
    {P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ} (hP : P.PosDef)
    {α : ℝ} (hα : 0 < α)
    (hLambda : (-matrixLambda A B K D N l P α).PosDef)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    lyapunovFunctional D P α X ud u t ≤ lyapunovFunctional D P α X ud u s := by
  have hAntitone : AntitoneOn (lyapunovFunctional D P α X ud u) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro x hx
      exact (hasDerivAt_lyapunovFunctional A B K hD P hP.isHermitian α X ud u hSol hx)
        |>.continuousAt.continuousWithinAt
    · intro x hx
      exact (hasDerivAt_lyapunovFunctional A B K hD P hP.isHermitian α X ud u hSol
        (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      exact (closedLoop_lyapunov_deriv_nonpos A B K hD hP hα hLambda X ud u hSol
        (interior_subset hx)).2.1
  exact hAntitone hs (le_trans hs hst) hst

/-- Every positive-definite matrix $M$ on a finite index type $\iota$ admits strictly positive
Rayleigh-quotient bounds $0 < c \le C$ such that
$c (v^\top v) \le v^\top M v \le C (v^\top v)$ for all $v \in \mathbb{R}^\iota$. -/
theorem posDef_exists_pos_bounds {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) :
    ∃ c > 0, ∃ C > 0, ∀ v : ι → ℝ,
      c * dotProduct v v ≤ dotProduct v (M *ᵥ v) ∧
        dotProduct v (M *ᵥ v) ≤ C * dotProduct v v := by
  by_cases hEmpty : IsEmpty ι
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun v ↦ ?_⟩
    simp [dotProduct]
  · rw [not_isEmpty_iff] at hEmpty
    let S : Set (ι → ℝ) := Metric.sphere 0 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    let v1 : ι → ℝ := fun _ ↦ 1
    have hv1_norm : ‖v1‖ = 1 := by
      rw [Pi.norm_def]
      simpa [v1] using Finset.sup_const Finset.univ_nonempty (1 : NNReal)
    have hS_nonempty : S.Nonempty := ⟨v1, by simp [S, hv1_norm]⟩
    have hContM : Continuous fun v : ι → ℝ ↦ dotProduct v (M *ᵥ v) := by
      simp only [dotProduct, mulVec]
      exact continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).mul <| continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_apply j)
    have hContV : Continuous fun v : ι → ℝ ↦ dotProduct v v := by
      simp only [dotProduct]
      exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
    have hPosV : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v v := by
      intro v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hPosM : ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v (M *ᵥ v) :=
      fun _ hv ↦ (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv
    have hNeS : ∀ v ∈ S, v ≠ 0 := by
      intro v hv h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv
      norm_num at hv
    let q : (ι → ℝ) → ℝ := fun v ↦ dotProduct v (M *ᵥ v) / dotProduct v v
    have hContQ : ContinuousOn q S :=
      hContM.continuousOn.div hContV.continuousOn fun v hv ↦ ne_of_gt (hPosV v (hNeS v hv))
    obtain ⟨vmin, hvmin_mem, hvmin⟩ := hS_compact.exists_isMinOn hS_nonempty hContQ
    obtain ⟨vmax, hvmax_mem, hvmax⟩ := hS_compact.exists_isMaxOn hS_nonempty hContQ
    have hc_pos : 0 < q vmin :=
      div_pos (hPosM vmin (hNeS vmin hvmin_mem)) (hPosV vmin (hNeS vmin hvmin_mem))
    have hC_pos : 0 < q vmax :=
      div_pos (hPosM vmax (hNeS vmax hvmax_mem)) (hPosV vmax (hNeS vmax hvmax_mem))
    refine ⟨q vmin, hc_pos, q vmax, hC_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have ha_ne : ‖v‖⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hnorm_pos)
      let u : ι → ℝ := ‖v‖⁻¹ • v
      have hu_mem : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right]; dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hqu : q u = q v := by
        dsimp [q, u]
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero ha_ne ha_ne)]
      have hMin : q vmin ≤ q u := hvmin hu_mem
      have hMax : q u ≤ q vmax := hvmax hu_mem
      rw [hqu] at hMin hMax
      have hvv_pos : 0 < dotProduct v v := hPosV v hv
      exact ⟨(le_div_iff₀ hvv_pos).mp hMin, (div_le_iff₀ hvv_pos).mp hMax⟩

/-- Closed-loop asymptotic stability theorem: under the LMI conditions $P > 0$, $\alpha > 0$, and
$\Lambda < 0$, every closed-loop solution propagating along transport characteristics for $t \ge D$
converges asymptotically to zero as $t \to \infty$:
$$\lim_{t \to \infty} V(t) = 0, \quad \lim_{t \to \infty} X(t) = 0, \quad
  \lim_{t \to \infty} \hat{u}_d(t) = 0, \quad \lim_{t \to \infty} \Omega(t) = 0, \quad
  \lim_{t \to \infty} \int_0^D u(\zeta, t)^2\,d\zeta = 0.$$ -/
theorem closedLoop_asymptotic_stability {n N l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) {D : ℝ} (hD : 0 < D)
    {P : Matrix (AugIdx n N l) (AugIdx n N l) ℝ} (hP : P.PosDef)
    {α : ℝ} (hα : 0 < α)
    (hLambda : (-matrixLambda A B K D N l P α).PosDef)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (u : ℝ → ℝ → ℝ)
    (hSol : IsClosedLoopCascadeSol A B K D N X ud u)
    (hChar : ∀ t ≥ D, ∀ ζ ∈ Set.Icc 0 D, u ζ t = u D (t + ζ - D)) :
    Tendsto (lyapunovFunctional D P α X ud u) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun t ↦ X t i) atTop (𝓝 0)) ∧
      (∀ j : Fin N, Tendsto (fun t ↦ ud t j) atTop (𝓝 0)) ∧
      (∀ k : Fin l, Tendsto (fun t ↦ legendreProjVec D l u t k) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) atTop (𝓝 0) := by
  let V := lyapunovFunctional D P α X ud u
  let η := etaVec D l X ud u
  obtain ⟨cP, hcP_pos, CP, hCP_pos, hP_bounds⟩ := posDef_exists_pos_bounds P hP
  obtain ⟨cΛ, hcΛ_pos, _, _, hΛ_bounds⟩ :=
    posDef_exists_pos_bounds (-matrixLambda A B K D N l P α) hLambda
  have hEtaContOn : ContinuousOn (fun s ↦ dotProduct (η s) (η s)) (Set.Ici 0) := by
    simp only [dotProduct]
    refine continuousOn_finsetSum _ fun idx _ ↦ ?_
    have hIdx : ContinuousOn (fun s ↦ η s idx) (Set.Ici 0) :=
      fun s hs ↦ (hasDerivAt_etaVec A B K hD l X ud u hSol hs idx).continuousAt.continuousWithinAt
    exact hIdx.mul hIdx
  let f : ℝ → ℝ := fun s ↦ dotProduct (η (max s 0)) (η (max s 0))
  have hf_cont : Continuous f :=
    hEtaContOn.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hf_eq : ∀ s ≥ 0, f s = dotProduct (η s) (η s) := fun s hs ↦ by
    dsimp [f]; rw [max_eq_left hs]
  let G : ℝ → ℝ := fun t ↦ V t + cΛ * ∫ s in (0 : ℝ)..t, f s
  have hG_deriv : ∀ t ≥ 0,
      HasDerivAt G (deriv V t + cΛ * f t) t ∧ deriv V t + cΛ * f t ≤ 0 := by
    intro t ht
    have hV_der := hasDerivAt_lyapunovFunctional A B K hD P hP.isHermitian α X ud u hSol ht
    have hInt_der := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 t) (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hf_cont.continuousAt
    have hG_d : HasDerivAt G (deriv V t + cΛ * f t) t := by
      rw [← hV_der.deriv] at hV_der
      exact hV_der.add (hInt_der.const_mul cΛ)
    have hV_le := deriv_lyapunovFunctional_le_lambda A B K hD P hP.isHermitian hα X ud u hSol ht
    have hΛ_le : dotProduct (lambdaVec D l X ud u t)
        (matrixLambda A B K D N l P α *ᵥ lambdaVec D l X ud u t) ≤ -cΛ * f t := by
      have h1 := (hΛ_bounds (lambdaVec D l X ud u t)).1
      simp only [neg_mulVec, dotProduct_neg] at h1
      have h2 : f t ≤ dotProduct (lambdaVec D l X ud u t) (lambdaVec D l X ud u t) := by
        rw [hf_eq t ht]
        simp only [lambdaVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fin.sum_univ_one]
        have : 0 ≤ u 0 t * u 0 t := mul_self_nonneg _
        linarith
      have h3 : cΛ * f t ≤ cΛ * dotProduct (lambdaVec D l X ud u t) (lambdaVec D l X ud u t) :=
        mul_le_mul_of_nonneg_left h2 hcΛ_pos.le
      linarith
    exact ⟨hG_d, by linarith⟩
  have hG_anti : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro t ht; exact (hG_deriv t ht).1.continuousAt.continuousWithinAt
    · intro t ht
      exact (hG_deriv t (interior_subset ht)).1.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hG_deriv t (interior_subset ht)).1.deriv]
      exact (hG_deriv t (interior_subset ht)).2
  have hInt_f_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      cΛ * (∫ s in a..b, f s) ≤ V a - V b := by
    intro a b ha hab
    have hGab : G b ≤ G a := hG_anti ha (le_trans ha hab) hab
    dsimp [G] at hGab
    have hAdj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a b)
    rw [eq_sub_of_add_eq' hAdj]; linarith
  let Kbar := barK A B K D N l
  let CK : ℝ := ∑ idx : AugIdx n N l, (Kbar 0 idx) ^ 2
  have hCK_nonneg : 0 ≤ CK := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hKbar_bound : ∀ s ≥ 0, (u D s) ^ 2 ≤ CK * f s := by
    intro s hs
    have hCS :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx ↦ Kbar 0 idx) (fun idx ↦ η s idx)
    have hLHS : (∑ idx : AugIdx n N l, Kbar 0 idx * η s idx) ^ 2 = (u D s) ^ 2 := by
      rw [← barK_mulVec_etaVec A B K D l X ud u hSol hs]; rfl
    have hRHS : (∑ idx : AugIdx n N l, η s idx ^ 2) = f s := by
      rw [hf_eq s hs, dotProduct]
      refine Finset.sum_congr rfl fun idx _ ↦ sq (η s idx)
    rw [hLHS, hRHS] at hCS; exact hCS
  have hEnergy_bound : ∀ t ≥ D,
      (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2) ≤
        (1 + D) * CK * ∫ s in (t - D)..t, f s := by
    intro t ht
    have hMono : (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2) ≤
        ∫ ζ in (0 : ℝ)..D, (1 + D) * (CK * f (t + ζ - D)) := by
      refine intervalIntegral.integral_mono_on hD.le ?_ ?_ fun ζ hζ ↦ ?_
      · have hu_uIcc : ContinuousOn (fun ζ ↦ u ζ t) (Set.uIcc 0 D) := by
          rw [Set.uIcc_of_le hD.le]; exact (hSol.2.2.1 t (le_trans hD.le ht)).1
        exact ((continuousOn_const.add continuousOn_id).mul (hu_uIcc.pow 2)).intervalIntegrable
      · exact (continuous_const.mul (continuous_const.mul
          (hf_cont.comp ((continuous_const.add continuous_id).sub continuous_const))))
          |>.intervalIntegrable 0 D
      · rw [hChar t ht ζ hζ]
        exact mul_le_mul (by linarith [hζ.2]) (hKbar_bound (t + ζ - D) (by linarith [hζ.1]))
          (sq_nonneg _) (by linarith [hD.le])
    have hShift : (∫ ζ in (0 : ℝ)..D, f (t + ζ - D)) = ∫ s in (t - D)..t, f s := by
      have hFun : (fun ζ ↦ f (t + ζ - D)) = fun ζ ↦ f (ζ + (t - D)) := by ext ζ; ring_nf
      rw [hFun, intervalIntegral.integral_comp_add_right]; ring_nf
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hShift] at hMono
    linarith
  let C1 : ℝ := α * (1 + D) * CK / cΛ
  have hC1_nonneg : 0 ≤ C1 := by dsimp [C1]; positivity
  have hVt_le : ∀ t ≥ D, V t ≤ CP * f t + C1 * (V (t - D) - V t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hD.le ht
    have hP_le : dotProduct (η t) (P *ᵥ η t) ≤ CP * f t := by
      rw [hf_eq t ht0]; exact (hP_bounds (η t)).2
    have hE_le := hEnergy_bound t ht
    have hF_le := (le_div_iff₀' hcΛ_pos).mpr (hInt_f_le (by linarith) (by linarith) :
      cΛ * (∫ s in (t - D)..t, f s) ≤ V (t - D) - V t)
    have hMul : α * (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2) ≤ C1 * (V (t - D) - V t) := by
      calc α * (∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2)
        _ ≤ α * ((1 + D) * CK * ∫ s in (t - D)..t, f s) :=
          mul_le_mul_of_nonneg_left hE_le hα.le
        _ = (α * (1 + D) * CK) * ∫ s in (t - D)..t, f s := by ring
        _ ≤ (α * (1 + D) * CK) * ((V (t - D) - V t) / cΛ) :=
          mul_le_mul_of_nonneg_left hF_le (by positivity)
        _ = C1 * (V (t - D) - V t) := by dsimp [C1]; ring
    have hV_def : V t = dotProduct (η t) (P *ᵥ η t) +
        α * ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2 := rfl
    linarith
  let Ctot : ℝ := CP / (D * cΛ) + C1
  have hVT_bound : ∀ T ≥ 2 * D, V T ≤ Ctot * (V (T - 2 * D) - V T) := by
    intro T hT
    have hPointwise : ∀ t ∈ Set.Icc (T - D) T,
        V T - C1 * (V (T - 2 * D) - V T) ≤ CP * f t := by
      intro t ht
      have h1 := hVt_le t (by linarith [ht.1])
      have hV_upper : V (t - D) ≤ V (T - 2 * D) :=
        closedLoop_lyapunov_antitone A B K hD hP hα hLambda X ud u hSol
          (by linarith) (by linarith [ht.1])
      have hV_lower : V T ≤ V t :=
        closedLoop_lyapunov_antitone A B K hD hP hα hLambda X ud u hSol
          (by linarith [ht.1, hD.le]) ht.2
      have hMul : C1 * (V (t - D) - V t) ≤ C1 * (V (T - 2 * D) - V T) :=
        mul_le_mul_of_nonneg_left (by linarith) hC1_nonneg
      linarith
    have hIntLe :
        (∫ _ in (T - D)..T, (V T - C1 * (V (T - 2 * D) - V T))) ≤
          ∫ t in (T - D)..T, CP * f t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((continuous_const.mul hf_cont).intervalIntegrable (T - D) T) hPointwise
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel,
      intervalIntegral.integral_const_mul] at hIntLe
    have hF_le : (∫ t in (T - D)..T, f t) ≤ (V (T - 2 * D) - V T) / cΛ := by
      have hStep := (le_div_iff₀' hcΛ_pos).mpr
        (hInt_f_le (by linarith) (by linarith) :
          cΛ * (∫ t in (T - D)..T, f t) ≤ V (T - D) - V T)
      have hMono : V (T - D) ≤ V (T - 2 * D) :=
        closedLoop_lyapunov_antitone A B K hD hP hα hLambda X ud u hSol
          (by linarith) (by linarith)
      exact le_trans hStep (div_le_div_of_nonneg_right (by linarith) hcΛ_pos.le)
    have hD_mul : D * (V T - C1 * (V (T - 2 * D) - V T)) ≤ CP * ((V (T - 2 * D) - V T) / cΛ) :=
      le_trans hIntLe (mul_le_mul_of_nonneg_left hF_le hCP_pos.le)
    have hDivD := (le_div_iff₀' hD).mpr hD_mul
    have hAlg : CP * ((V (T - 2 * D) - V T) / cΛ) / D + C1 * (V (T - 2 * D) - V T) =
        Ctot * (V (T - 2 * D) - V T) := by dsimp [Ctot]; ring
    linarith
  let Vext : ℝ → ℝ := fun t ↦ V (max t 0)
  have hVext_anti : Antitone Vext := fun a b hab ↦
    closedLoop_lyapunov_antitone A B K hD hP hα hLambda X ud u hSol
      (le_max_right a 0) (max_le_max_right 0 hab)
  have hVext_bdd : BddBelow (Set.range Vext) := ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact (closedLoop_lyapunov_deriv_nonpos A B K hD hP hα hLambda X ud u hSol
      (le_max_right t 0)).1⟩
  have hV_lim : Tendsto V atTop (𝓝 (⨅ t, Vext t)) := by
    refine (tendsto_atTop_ciInf hVext_anti hVext_bdd).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [Vext]; rw [max_eq_left ht]
  have hV_shift_lim : Tendsto (fun t ↦ V (t - 2 * D)) atTop (𝓝 (⨅ t, Vext t)) := by
    have hComp : (fun t ↦ V (t - 2 * D)) = V ∘ fun t ↦ id t + -2 * D := by
      ext t; simp [sub_eq_add_neg]
    rw [hComp]
    exact hV_lim.comp (tendsto_atTop_add_const_right atTop (-2 * D) tendsto_id)
  have hDiff_zero : Tendsto (fun t ↦ Ctot * (V (t - 2 * D) - V t)) atTop (𝓝 0) := by
    simpa using (hV_shift_lim.sub hV_lim).const_mul Ctot
  have hV_zero : Tendsto V atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDiff_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (closedLoop_lyapunov_deriv_nonpos A B K hD hP hα hLambda X ud u hSol ht).1
    · filter_upwards [eventually_ge_atTop (2 * D)] with t ht
      exact hVT_bound t ht
  have hEtaSq_zero : Tendsto (fun t ↦ dotProduct (η t) (η t)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun t ↦ (1 / cP) * V t) atTop (𝓝 0) := by
      simpa using hV_zero.const_mul (1 / cP)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hIntNonneg : 0 ≤ α * ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2 :=
      mul_nonneg hα.le (intervalIntegral.integral_nonneg hD.le fun _ hζ ↦
        mul_nonneg (by linarith [hζ.1]) (sq_nonneg _))
    have h1 : cP * dotProduct (η t) (η t) ≤ V t := by
      have := (hP_bounds (η t)).1
      have hV_def : V t = dotProduct (η t) (P *ᵥ η t) +
          α * ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2 := rfl
      linarith
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀' hcP_pos).mpr h1
  have hCoord_zero : ∀ idx : AugIdx n N l, Tendsto (fun t ↦ η t idx) atTop (𝓝 0) := by
    intro idx
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hSq : Tendsto (fun t ↦ (η t idx) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEtaSq_zero
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [sq]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (η t j)) (Finset.mem_univ idx)
    have hSqrt : Tendsto (fun t ↦ √((η t idx) ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hSq
    simpa [Real.sqrt_sq_eq_abs] using hSqrt
  have hU2_zero : Tendsto (fun t ↦ ∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun t ↦ (1 / α) * V t) atTop (𝓝 0) := by
      simpa using hV_zero.const_mul (1 / α)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Filter.Eventually.of_forall fun _ ↦
        intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hPNonneg : 0 ≤ dotProduct (η t) (P *ᵥ η t) :=
      hP.posSemidef.dotProduct_mulVec_nonneg (η t)
    have hIntMono : (∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) ≤
        ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2 := by
      have hu_uIcc : ContinuousOn (fun ζ ↦ u ζ t) (Set.uIcc 0 D) := by
        rw [Set.uIcc_of_le hD.le]; exact (hSol.2.2.1 t ht).1
      refine intervalIntegral.integral_mono_on hD.le (hu_uIcc.pow 2).intervalIntegrable
        (((continuousOn_const.add continuousOn_id).mul (hu_uIcc.pow 2)).intervalIntegrable)
        fun ζ hζ ↦ by nlinarith [hζ.1, sq_nonneg (u ζ t)]
    have h1 : α * (∫ ζ in (0 : ℝ)..D, (u ζ t) ^ 2) ≤ V t := by
      have := mul_le_mul_of_nonneg_left hIntMono hα.le
      have hV_def : V t = dotProduct (η t) (P *ᵥ η t) +
          α * ∫ ζ in (0 : ℝ)..D, (1 + ζ) * (u ζ t) ^ 2 := rfl
      linarith
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀' hα).mpr h1
  exact ⟨hV_zero, fun i ↦ hCoord_zero (Sum.inl (Sum.inl i)),
    fun j ↦ hCoord_zero (Sum.inl (Sum.inr j)),
    fun k ↦ hCoord_zero (Sum.inr k), hU2_zero⟩

/-! ### Section IV.D: Concrete Non-Degenerate Intended-Domain Witness for Theorem 1 -/

/-- Concrete open-loop integrator plant matrix $A = [0] \in \mathbb{R}^{1 \times 1}$. -/
@[expose] def witnessA : Matrix (Fin 1) (Fin 1) ℝ :=
  0

/-- Concrete plant input matrix $B = [1] \in \mathbb{R}^{1 \times 1}$. -/
@[expose] def witnessB : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Concrete stabilizing state-feedback gain $K = [-1/2] \in \mathbb{R}^{1 \times 1}$ such that
$A + B K = [-1/2]$ is Hurwitz. -/
@[expose] noncomputable def witnessK : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -1 / 2

/-- Closed-form evaluation of `gainK2 witnessA witnessK 1`. -/
theorem gainK2_witness :
    gainK2 witnessA witnessK 1 = Matrix.of fun _ _ ↦ -1 / 2 := by
  ext i j; fin_cases i; fin_cases j
  change (witnessK * NormedSpace.exp ((1 : ℝ) • witnessA)) 0 0 = -1 / 2
  simp [witnessA, witnessK, NormedSpace.exp_zero]

/-- Closed-form evaluation of `gainK1 witnessA witnessB witnessK 1 2`. -/
theorem gainK1_witness :
    gainK1 witnessA witnessB witnessK 1 2 = Matrix.of fun _ _ ↦ -1 / 4 := by
  have hStep : meshStep 1 2 = 1 := by
    change (1 : ℝ) / ((2 : ℝ) - 1) = 1; norm_num
  have hDef0 : ∀ ζ, pwLinearBasis 1 2 0 ζ =
      if ζ ∈ Set.Icc 0 (meshStep 1 2) then -(1 / meshStep 1 2) * (ζ - meshStep 1 2) else 0 :=
    fun _ ↦ rfl
  have hDef1 : ∀ ζ, pwLinearBasis 1 2 1 ζ =
      if ζ ∈ Set.Icc (((2 : ℝ) - 2) * meshStep 1 2) (((2 : ℝ) - 1) * meshStep 1 2) then
        (1 / meshStep 1 2) * (ζ - ((2 : ℝ) - 2) * meshStep 1 2)
      else 0 :=
    fun _ ↦ rfl
  have hInt0 : (∫ ζ in (0 : ℝ)..1, pwLinearBasis 1 2 0 ζ) = 1 / 2 := by
    have hCongr : (∫ ζ in (0 : ℝ)..1, pwLinearBasis 1 2 0 ζ) =
        ∫ ζ in (0 : ℝ)..1, (1 - ζ) := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hζ
      rw [hDef0 ζ, hStep]
      split_ifs <;> [ring; contradiction]
    rw [hCongr]
    have hDeriv : ∀ ζ ∈ Set.uIcc 0 1,
        HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - ζ) ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 ζ := hasDerivAt_id ζ
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * ζ ^ (2 - 1) * 1 / 2) ζ :=
        (h1.pow 2).div_const 2
      convert h1.sub h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (Continuous.intervalIntegrable (by continuity) 0 1)]
    norm_num
  have hInt1 : (∫ ζ in (0 : ℝ)..1, pwLinearBasis 1 2 1 ζ) = 1 / 2 := by
    have hCongr : (∫ ζ in (0 : ℝ)..1, pwLinearBasis 1 2 1 ζ) =
        ∫ ζ in (0 : ℝ)..1, ζ := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hζ
      rw [hDef1 ζ, hStep]
      have hIn : ζ ∈ Set.Icc (((2 : ℝ) - 2) * 1) (((2 : ℝ) - 1) * 1) :=
        ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hIn)]; ring
    rw [hCongr]
    have hDeriv : ∀ ζ ∈ Set.uIcc 0 1, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ζ ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 ζ := hasDerivAt_id ζ
      convert (h1.pow 2).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (Continuous.intervalIntegrable (by continuity) 0 1)]
    norm_num
  have hK1Def : ∀ j, gainK1 witnessA witnessB witnessK 1 2 0 j =
      ∫ ζ in (0 : ℝ)..1,
        (witnessK * NormedSpace.exp ((1 - ζ) • witnessA) * witnessB) 0 0 *
          pwLinearBasis 1 2 j ζ :=
    fun _ ↦ rfl
  ext r j; fin_cases r; fin_cases j
  · change gainK1 witnessA witnessB witnessK 1 2 0 0 = -1 / 4
    rw [hK1Def 0]
    simp [witnessA, witnessB, witnessK, NormedSpace.exp_zero,
      Matrix.mul_apply, intervalIntegral.integral_const_mul, hInt0]
    norm_num
  · change gainK1 witnessA witnessB witnessK 1 2 0 1 = -1 / 4
    rw [hK1Def 1]
    simp [witnessA, witnessB, witnessK, NormedSpace.exp_zero,
      Matrix.mul_apply, intervalIntegral.integral_const_mul, hInt1]
    norm_num

/-- Closed-form inverse of the $2 \times 2$ FEM mass matrix `matrixEd 1 2`. -/
theorem matrixEd_inv_witness :
    (matrixEd 1 2)⁻¹ = Matrix.of ![![4, -2], ![-2, 4]] := by
  have hStep : meshStep 1 2 = 1 := by
    change (1 : ℝ) / ((2 : ℝ) - 1) = 1; norm_num
  have hEd : ∀ i j : Fin 2,
      matrixEd 1 2 i j = (meshStep 1 2 / 6) * if i.val = j.val then 2 else 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hMul : Matrix.of ![![(4 : ℝ), -2], ![-2, 4]] * matrixEd 1 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hEd, hStep]; norm_num
  exact Matrix.inv_eq_left_inv hMul

/-- Closed-form evaluation of `tildeAd witnessA witnessB witnessK 1 2`. -/
theorem tildeAd_witness :
    tildeAd witnessA witnessB witnessK 1 2 =
      Matrix.of ![![-1 / 2, 7 / 2], ![-2, -4]] := by
  have hDef : tildeAd witnessA witnessB witnessK 1 2 =
      (matrixEd 1 2)⁻¹ * (matrixAd 2 + matrixBd 2 * gainK1 witnessA witnessB witnessK 1 2) :=
    rfl
  have hAd : ∀ i j : Fin 2,
      matrixAd 2 i j = (1 / 2 : ℝ) * if i.val = 0 ∧ j.val = 1 then 1 else -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hBd : ∀ i : Fin 2, matrixBd 2 i 0 = if i.val = 1 then 1 else 0 := by
    intro i; fin_cases i <;> rfl
  rw [hDef, matrixEd_inv_witness, gainK1_witness]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hAd, hBd]; norm_num

/-- Closed-form evaluation of `tildeBd witnessA witnessB witnessK 1 2`. -/
theorem tildeBd_witness :
    tildeBd witnessA witnessB witnessK 1 2 =
      Matrix.of ![![1], ![-2]] := by
  have hDef : tildeBd witnessA witnessB witnessK 1 2 =
      (matrixEd 1 2)⁻¹ * (matrixBd 2 * gainK2 witnessA witnessK 1) :=
    rfl
  have hBd : ∀ i : Fin 2, matrixBd 2 i 0 = if i.val = 1 then 1 else 0 := by
    intro i; fin_cases i <;> rfl
  rw [hDef, matrixEd_inv_witness, gainK2_witness]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hBd]; norm_num

/-- Explicit $4 \times 4$ symmetric rational Lyapunov matrix $P$ for the $(n, N, l) = (1, 2, 1)$
closed-loop LMI witness. -/
@[expose] noncomputable def witnessP : Matrix (AugIdx 1 2 1) (AugIdx 1 2 1) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => 18 / 10
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr j) => if j.val = 0 then -1 / 40 else -1 / 5
    | Sum.inl (Sum.inl _), Sum.inr _ => 18 / 10
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inl _) => if i.val = 0 then -1 / 40 else -1 / 5
    | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) =>
        if i.val = 0 then (if j.val = 0 then 9 / 25 else 4 / 25)
        else (if j.val = 0 then 4 / 25 else 3 / 10)
    | Sum.inl (Sum.inr i), Sum.inr _ => if i.val = 0 then -1 / 40 else -1 / 5
    | Sum.inr _, Sum.inl (Sum.inl _) => 18 / 10
    | Sum.inr _, Sum.inl (Sum.inr j) => if j.val = 0 then -1 / 40 else -1 / 5
    | Sum.inr _, Sum.inr _ => 37 / 20

/-- `witnessP` is symmetric. -/
theorem witnessP_isSymm : witnessP.IsSymm := by
  ext r c
  rcases r with (i | j) | k <;> rcases c with (i' | j') | k' <;>
    simp only [witnessP, transpose_apply, of_apply]
  · fin_cases j <;> fin_cases j' <;> rfl

/-- Exact $L D L^\top$ sum-of-squares decomposition of the quadratic form $v^\top P v$ for
`witnessP`. -/
theorem dotProduct_witnessP_eq_sos (v : AugIdx 1 2 1 → ℝ) :
    let v0 := v (Sum.inl (Sum.inl 0)); let v1 := v (Sum.inl (Sum.inr 0))
    let v2 := v (Sum.inl (Sum.inr 1)); let v3 := v (Sum.inr 0)
    dotProduct v (witnessP *ᵥ v) =
      (9 / 5 : ℝ) * (v0 + v3 - (1 / 72) * v1 - (1 / 9) * v2) ^ 2 +
        (5179 / 14400 : ℝ) * (v1 + (2264 / 5179) * v2) ^ 2 +
        (54133 / 258950 : ℝ) * v2 ^ 2 + (1 / 20 : ℝ) * v3 ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
    witnessP, of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  ring

/-- `witnessP` is strictly positive definite (`witnessP.PosDef`). -/
theorem witnessP_posDef : witnessP.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨witnessP_isSymm, fun v hv ↦ ?_⟩
  simp only [star_trivial]; rw [dotProduct_witnessP_eq_sos v]
  let v0 := v (Sum.inl (Sum.inl 0)); let v1 := v (Sum.inl (Sum.inr 0))
  let v2 := v (Sum.inl (Sum.inr 1)); let v3 := v (Sum.inr 0)
  by_contra hNotPos; push Not at hNotPos
  have h1 : 0 ≤ (9 / 5 : ℝ) * (v0 + v3 - (1 / 72) * v1 - (1 / 9) * v2) ^ 2 := by positivity
  have h2 : 0 ≤ (5179 / 14400 : ℝ) * (v1 + (2264 / 5179) * v2) ^ 2 := by positivity
  have h3 : 0 ≤ (54133 / 258950 : ℝ) * v2 ^ 2 := by positivity
  have h4 : 0 ≤ (1 / 20 : ℝ) * v3 ^ 2 := by positivity
  have hv3 : v3 = 0 := by nlinarith
  have hv2 : v2 = 0 := by nlinarith
  have hv1_sq : (v1 + (2264 / 5179) * v2) ^ 2 = 0 := by nlinarith
  have hv1 : v1 = 0 := by linarith [sq_eq_zero_iff.mp hv1_sq]
  have hv0_sq : (v0 + v3 - (1 / 72) * v1 - (1 / 9) * v2) ^ 2 = 0 := by nlinarith
  have hv0 : v0 = 0 := by linarith [sq_eq_zero_iff.mp hv0_sq]
  apply hv; ext idx; rcases idx with (i | j) | k
  · fin_cases i; exact hv0
  · fin_cases j <;> [exact hv1; exact hv2]
  · fin_cases k; exact hv3

/-- Exact $L D L^\top$ sum-of-squares decomposition of the negated LMI quadratic form
$w^\top (-\Lambda) w$ for the $(n, N, l) = (1, 2, 1)$ closed-loop witness with $\alpha = 1/2$. -/
theorem dotProduct_neg_matrixLambda_witness_eq_sos (w : LambdaIdx 1 2 1 → ℝ) :
    let w0 := w (Sum.inl (Sum.inl (Sum.inl 0))); let w1 := w (Sum.inl (Sum.inl (Sum.inr 0)))
    let w2 := w (Sum.inl (Sum.inl (Sum.inr 1))); let w3 := w (Sum.inl (Sum.inr 0))
    let w4 := w (Sum.inr 0)
    dotProduct w
        ((-matrixLambda witnessA witnessB witnessK 1 2 1 witnessP (1 / 2)) *ᵥ w) =
      (4 / 5 : ℝ) * (w0 - (7 / 40) * w1 - (19 / 320) * w2 + (11 / 16) * w3) ^ 2 +
        (1801 / 2000 : ℝ) * (w1 - (1073 / 14408) * w2 + (585 / 3602) * w3) ^ 2 +
        (5116271 / 4610560 : ℝ) * (w2 - (951860 / 5116271) * w3) ^ 2 +
        (27992677 / 511627100 : ℝ) * w3 ^ 2 + (1 / 2 : ℝ) * (w4 + (1 / 10) * w3) ^ 2 := by
  unfold matrixLambda matrixPsi mathcalA barK
  rw [tildeAd_witness, tildeBd_witness, gainK1_witness, gainK2_witness]
  simp [mathcalB1, mathcalB2, barQ, witnessA, witnessB, witnessP,
    dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- The negated LMI matrix $-\Lambda$ is strictly positive definite ($\Lambda < 0$) for the
concrete $(n, N, l) = (1, 2, 1)$ witness with $D = 1$ and $\alpha = 1/2$. -/
theorem witnessLambda_neg_posDef :
    (-matrixLambda witnessA witnessB witnessK 1 2 1 witnessP (1 / 2)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hSymm : (-matrixLambda witnessA witnessB witnessK 1 2 1 witnessP (1 / 2)).IsSymm := by
    rw [Matrix.IsSymm, transpose_neg,
      (matrixLambda_isSymm witnessA witnessB witnessK 1 2 1 witnessP_isSymm (1 / 2)).eq]
  refine ⟨hSymm, fun w hw ↦ ?_⟩
  simp only [star_trivial]; rw [dotProduct_neg_matrixLambda_witness_eq_sos w]
  let w0 := w (Sum.inl (Sum.inl (Sum.inl 0))); let w1 := w (Sum.inl (Sum.inl (Sum.inr 0)))
  let w2 := w (Sum.inl (Sum.inl (Sum.inr 1))); let w3 := w (Sum.inl (Sum.inr 0))
  let w4 := w (Sum.inr 0)
  by_contra hNotPos; push Not at hNotPos
  have h1 : 0 ≤ (4 / 5 : ℝ) * (w0 - (7 / 40) * w1 - (19 / 320) * w2 + (11 / 16) * w3) ^ 2 := by
    positivity
  have h2 : 0 ≤ (1801 / 2000 : ℝ) * (w1 - (1073 / 14408) * w2 + (585 / 3602) * w3) ^ 2 := by
    positivity
  have h3 : 0 ≤ (5116271 / 4610560 : ℝ) * (w2 - (951860 / 5116271) * w3) ^ 2 := by positivity
  have h4 : 0 ≤ (27992677 / 511627100 : ℝ) * w3 ^ 2 := by positivity
  have h5 : 0 ≤ (1 / 2 : ℝ) * (w4 + (1 / 10) * w3) ^ 2 := by positivity
  have hw3 : w3 = 0 := by nlinarith
  have hw4_sq : (w4 + (1 / 10) * w3) ^ 2 = 0 := by nlinarith
  have hw4 : w4 = 0 := by linarith [sq_eq_zero_iff.mp hw4_sq]
  have hw2_sq : (w2 - (951860 / 5116271) * w3) ^ 2 = 0 := by nlinarith
  have hw2 : w2 = 0 := by linarith [sq_eq_zero_iff.mp hw2_sq]
  have hw1_sq : (w1 - (1073 / 14408) * w2 + (585 / 3602) * w3) ^ 2 = 0 := by nlinarith
  have hw1 : w1 = 0 := by linarith [sq_eq_zero_iff.mp hw1_sq]
  have hw0_sq : (w0 - (7 / 40) * w1 - (19 / 320) * w2 + (11 / 16) * w3) ^ 2 = 0 := by nlinarith
  have hw0 : w0 = 0 := by linarith [sq_eq_zero_iff.mp hw0_sq]
  apply hw; ext idx; rcases idx with ((i | j) | k) | c
  · fin_cases i; exact hw0
  · fin_cases j <;> [exact hw1; exact hw2]
  · fin_cases k; exact hw3
  · fin_cases c; exact hw4

/-- Non-vacuity and joint consistency of the closed-loop LMI stability theorem on a concrete
non-degenerate intended-domain system ($n = 1$, $N = 2$, $l = 1$, $D = 1$, non-Hurwitz open-loop
integrator $A = 0$, controllable input $B = 1$, Hurwitz feedback gain $K = -1/2$, $\alpha = 1/2$,
and $P = \text{witnessP}$): all LMI hypotheses $P > 0$, $\alpha > 0$, and $\Lambda < 0$ hold
simultaneously, and the trivial trajectory satisfies `IsClosedLoopCascadeSol`. -/
theorem exists_nondegenerate_closedLoop_lmi_witness :
    (0 : ℝ) < 1 ∧ (2 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 1 ∧ witnessP.PosDef ∧ (0 : ℝ) < 1 / 2 ∧
      (-matrixLambda witnessA witnessB witnessK 1 2 1 witnessP (1 / 2)).PosDef ∧
      IsClosedLoopCascadeSol witnessA witnessB witnessK 1 2
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨zero_lt_one, le_rfl, le_rfl, witnessP_posDef, by norm_num,
    witnessLambda_neg_posDef, ?_⟩
  exact (isClosedLoopCascadeSol_of_shift witnessA witnessB witnessK 1 2
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (differentiable_const 0)
    (by simp only [deriv_const']; exact continuous_const)
    (fun t _ _ ↦ by simpa [mulVec] using hasDerivAt_const t (0 : ℝ))
    (fun _ _ ↦ by simp [mulVec])
    (fun t _ _ ↦ by simpa [mulVec] using hasDerivAt_const t (0 : ℝ))).1

end Papers.arxiv_2512_02579
