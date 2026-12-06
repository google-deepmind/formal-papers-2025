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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_19890.VariableScaling

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Neural Tangent Kernel (NTK) Theory, Erratum 3 Disproof, and Repaired Scaling Bounds

This module formalizes Section 3.3 (`main.tex:384-735`) of Kim, Kim, and Kim,
*Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models*
(`arXiv:2502.19890v1`), including:

1. **PINN Gradient Flow and Block NTK Matrix** (`main.tex:389-428`):
   parameter gradient flow $\dot{\theta} = -\nabla_\theta \mathcal{L}$ ($\lambda_r = \lambda_b =
   1/2$), the block NTK Gram matrix $K(\theta) = \begin{pmatrix} K_{uu} & K_{ur} \\ K_{ru} &
   K_{rr} \end{pmatrix}$, symmetry, positive semidefiniteness, the exact residual evolution ODE,
   and the weighted trace identity
   $$\frac{\mathrm{Tr}(K)}{N_r + N_b} = \frac{N_b}{N_r + N_b}\frac{\mathrm{Tr}(K_{uu})}{N_b} +
     \frac{N_r}{N_r + N_b}\frac{\mathrm{Tr}(K_{rr})}{N_r}.$$
2. **Lemma 1 (`\label{lem:gaussian}`, `main.tex:466-473`)**:
   exact even and odd raw moments of centered Gaussian laws $X \sim \mathcal{N}(0, \delta^2)$:
   $\mathbb{E}[X^{2n}] = \frac{(2n)!}{2^n n!} \delta^{2n}$ and $\mathbb{E}[X^{2n - 1}] = 0$.
3. **One-Hidden-Layer Cubic-ReLU PINN and Infinite-Width Gaussian Initialization**
   (`\eqref{eq:onelayer}`, `\eqref{domain-restricted}`, `\eqref{extended-boundary}`,
   `main.tex:431-453`): $C^2$ regularity of $\sigma(z) = \max(0, z^3)$, quadratic derivative
   bounds, and the canonical standard normal product law `pinnInitLaw` on
   $\mathbb{R} \times (\mathbb{N} \to \mathbb{R}^4)$.
4. **Theorem 3 (`\label{thm:ntk}`, `main.tex:456-463`) — Boundary NTK Convergence, Erratum 3
   Counterexample for Nonlinear $K_{rr}(0)$, and Both Sharp Repairs**:
   * **Boundary kernel $K_{uu}(0)$**: exact convergence in probability (`TendstoInMeasure`) of
     $\mathrm{Tr}(K_{uu}(0)) / N_b$ to a deterministic limit bounded by
     $C_b (N_x^2 + N_y^2 + 1)^3$ (`tendstoInMeasure_ntkBoundaryTraceAvg`,
     `ntkBoundaryDeterministicLimit_le_scaled`).
   * **Erratum 3 Counterexample** (`not_tendstoInMeasure_const_ntkResidualTrace` and
     `ntkResidualTrace_standing_nonvacuous`): for the nonlinear HJB operator $\mathcal{D}$ with
     $(\partial_x u)^+$, the collective switching indicator
     $\delta_{d_1}(\omega) = \mathbf{1}_{\{\partial_x u(x_r, y_r; \theta) \ge 0\}}$ (`main.tex:570`)
     couples all $d_1$ hidden neurons and flips sign under the measure-preserving reflection
     $W_2 \mapsto -W_2$. At the paper's exact experimental parameters $(\beta, \gamma, \mu,
     \ell_x, \ell_y, N_x, N_y) = (2, 10, 1/100, 20, 99/100, 1, 1)$ and interior point
     $(x_r, y_r) = (5, 1/2)$, $\mathrm{Tr}(K_{rr}(0)) / N_r$ does **not** converge in probability
     to any deterministic constant $c \in \mathbb{R}$.
   * **Sharp Repair A (Linear operator $\mathcal{D}^0$, `\eqref{eq:u0}`)**: without the
     $(\partial_x)^+$ kink, $\mathrm{Tr}(K_{rr}^0(0)) / N_r$ converges in probability to an exact
     deterministic limit bounded by $C_0 P(N_x, N_y)$
     (`tendstoInMeasure_ntkLinearResidualTraceAvg`).
   * **Sharp Repair B (Nonlinear operator $\mathcal{D}$ — Stochastic Upper-Envelope Convergence)**:
     the paper's power-mean upper envelope (`main.tex:584, 634, 665, 705`) bounds
     $\mathrm{Tr}(K_{rr}(0)) / N_r$ pointwise for all widths $d_1 \ge 1$, converges in probability
     to a deterministic limit bounded by $C_r P(N_x, N_y)$ for the explicit degree-3 homogeneous
     polynomial $P(N_x, N_y) = N_x^6 + N_x^4 N_y^2 + N_x^2 N_y^4 + N_y^6$ in $(N_x^2, N_y^2)$,
     yields asymptotic high-probability $O(P(N_x, N_y))$ tail control, and scales as $O(N^6)$ when
     $N_x = N_y = N$ (`ntkResidualTraceAvg_le_upperEnvelope`,
     `tendstoInMeasure_ntkResidualUpperEnvelope`, `ntkResidualUpperDeterministic_le_homogPoly`,
     `tendsto_prob_ntkResidualTraceAvg_gt_zero`, `ntkTotalUpperDeterministic_isBigO_pow_six`).
-/

namespace Papers.arxiv_2502_19890

open Asymptotics Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Gradient Nat NNReal

public section

/-! ### 1. PINN Gradient Flow, Block NTK Matrix, and Trace Identity (`main.tex:389-428`) -/

/-- Boundary-boundary block $(K_{uu})_{ij}(\theta) = \langle \nabla_\theta u(x_b^i; \theta),
\nabla_\theta u(x_b^j; \theta)\rangle$ (`main.tex:411`). -/
noncomputable def ntkBlockUU {P N_b : ℕ}
    (u_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) (i j : Fin N_b) : ℝ :=
  ⟪∇ (u_eval (x_b i)) θ, ∇ (u_eval (x_b j)) θ⟫_ℝ

/-- Residual-boundary block $(K_{ru})_{ij}(\theta) = \langle \nabla_\theta \mathcal{D}[u](x_r^i;
\theta), \nabla_\theta u(x_b^j; \theta)\rangle$ (`main.tex:412`). -/
noncomputable def ntkBlockRU {P N_r N_b : ℕ}
    (r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (u_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) (i : Fin N_r) (j : Fin N_b) : ℝ :=
  ⟪∇ (r_eval (x_r i)) θ, ∇ (u_eval (x_b j)) θ⟫_ℝ

/-- Boundary-residual block $(K_{ur})_{ij}(\theta) = \langle \nabla_\theta u(x_b^i; \theta),
\nabla_\theta \mathcal{D}[u](x_r^j; \theta)\rangle$ (`main.tex:409`). -/
noncomputable def ntkBlockUR {P N_b N_r : ℕ}
    (u_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) (i : Fin N_b) (j : Fin N_r) : ℝ :=
  ⟪∇ (u_eval (x_b i)) θ, ∇ (r_eval (x_r j)) θ⟫_ℝ

/-- Residual-residual block $(K_{rr})_{ij}(\theta) = \langle \nabla_\theta \mathcal{D}[u](x_r^i;
\theta), \nabla_\theta \mathcal{D}[u](x_r^j; \theta)\rangle$ (`main.tex:413`). -/
@[expose] noncomputable def ntkBlockRR {P N_r : ℕ}
    (r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) (i j : Fin N_r) : ℝ :=
  ⟪∇ (r_eval (x_r i)) θ, ∇ (r_eval (x_r j)) θ⟫_ℝ

/-- Combined boundary-and-residual parameter gradient vector at index
$p \in \mathrm{Fin}\,N_b \oplus \mathrm{Fin}\,N_r$. -/
noncomputable def ntkFeatureGrad {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) : Fin N_b ⊕ Fin N_r → EuclideanSpace ℝ (Fin P)
  | Sum.inl j => ∇ (u_eval (x_b j)) θ
  | Sum.inr i => ∇ (r_eval (x_r i)) θ

/-- Full $(N_b + N_r) \times (N_b + N_r)$ Neural Tangent Kernel Gram matrix
$K(\theta) = \begin{pmatrix} K_{uu} & K_{ur} \\ K_{ru} & K_{rr} \end{pmatrix}$ (`main.tex:416-423`).
-/
noncomputable def ntkMatrix {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) : Matrix (Fin N_b ⊕ Fin N_r) (Fin N_b ⊕ Fin N_r) ℝ :=
  Matrix.of fun p q ↦ ⟪ntkFeatureGrad u_eval r_eval x_b x_r θ p,
    ntkFeatureGrad u_eval r_eval x_b x_r θ q⟫_ℝ

/-- Definitional expansion of `ntkMatrix`. -/
lemma ntkMatrix_apply {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) (p q : Fin N_b ⊕ Fin N_r) :
    ntkMatrix u_eval r_eval x_b x_r θ p q =
      ⟪ntkFeatureGrad u_eval r_eval x_b x_r θ p,
        ntkFeatureGrad u_eval r_eval x_b x_r θ q⟫_ℝ := by rfl

/-- Transpose identity $K_{ru} = K_{ur}^\top$ (`main.tex:409`). -/
theorem ntkBlockRU_eq_transpose_UR {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) (i : Fin N_r) (j : Fin N_b) :
    ntkBlockRU r_eval u_eval x_r x_b θ i j = ntkBlockUR u_eval r_eval x_b x_r θ j i :=
  real_inner_comm _ _

/-- Symmetry and positive semidefiniteness of the PINN NTK matrix $K(\theta)$ (`main.tex:427`):
$K(\theta)^\top = K(\theta)$ and $\sum_{p, q} v_p K_{pq}(\theta) v_q =
\left\|\sum_p v_p \Phi_p(\theta)\right\|^2 \ge 0$ for every vector $v$. -/
theorem ntkMatrix_symm_and_posSemidef {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) :
    (ntkMatrix u_eval r_eval x_b x_r θ).IsSymm ∧
      ∀ v : Fin N_b ⊕ Fin N_r → ℝ,
        (∑ p, ∑ q, v p * ntkMatrix u_eval r_eval x_b x_r θ p q * v q =
          ‖∑ p, v p • ntkFeatureGrad u_eval r_eval x_b x_r θ p‖ ^ 2) ∧
        0 ≤ ∑ p, ∑ q, v p * ntkMatrix u_eval r_eval x_b x_r θ p q * v q := by
  refine ⟨Matrix.IsSymm.ext fun p q ↦ by
    simp only [ntkMatrix_apply]
    exact real_inner_comm _ _, fun v ↦ ?_⟩
  have hquad : ∑ p, ∑ q, v p * ntkMatrix u_eval r_eval x_b x_r θ p q * v q =
      ‖∑ p, v p • ntkFeatureGrad u_eval r_eval x_b x_r θ p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, ntkMatrix_apply]
    ring
  exact ⟨hquad, hquad ▸ sq_nonneg _⟩

/-- Exact weighted trace decomposition of the PINN NTK matrix (`main.tex:428`):
$$\frac{\mathrm{Tr}(K)}{N_r + N_b} =
  \frac{N_b}{N_r + N_b} \frac{\mathrm{Tr}(K_{uu})}{N_b} +
  \frac{N_r}{N_r + N_b} \frac{\mathrm{Tr}(K_{rr})}{N_r}.$$ -/
theorem ntkMatrix_trace_avg_eq {P N_b N_r : ℕ} (hNb : 0 < N_b) (hNr : 0 < N_r)
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) :
    Matrix.trace (ntkMatrix u_eval r_eval x_b x_r θ) / ((N_r : ℝ) + (N_b : ℝ)) =
      ((N_b : ℝ) / ((N_r : ℝ) + (N_b : ℝ))) *
        (Matrix.trace (Matrix.of (ntkBlockUU u_eval x_b θ)) / (N_b : ℝ)) +
      ((N_r : ℝ) / ((N_r : ℝ) + (N_b : ℝ))) *
        (Matrix.trace (Matrix.of (ntkBlockRR r_eval x_r θ)) / (N_r : ℝ)) := by
  have hNb0 : (N_b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNb.ne'
  have hNr0 : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNr.ne'
  have htot0 : (N_r : ℝ) + (N_b : ℝ) ≠ 0 := by positivity
  have htr : Matrix.trace (ntkMatrix u_eval r_eval x_b x_r θ) =
      Matrix.trace (Matrix.of (ntkBlockUU u_eval x_b θ)) +
        Matrix.trace (Matrix.of (ntkBlockRR r_eval x_r θ)) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, ntkMatrix_apply,
      ntkFeatureGrad, ntkBlockUU, ntkBlockRR, Matrix.of_apply]
  rw [htr]
  field_simp

/-- Half-squared-residual PINN training objective ($\lambda_r = \lambda_b = 1/2$ in Wang–Yu–
Perdikaris~\cite{wang2022and}, `main.tex:390-408`):
$$\mathcal{L}(\theta) = \frac{1}{2}\sum_{j=1}^{N_b} (u(x_b^j; \theta) - g(x_b^j))^2 +
  \frac{1}{2}\sum_{i=1}^{N_r} (\mathcal{D}[u](x_r^i; \theta) - f(x_r^i))^2.$$ -/
noncomputable def pinnHalfSqSumLoss {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin N_b, (u_eval (x_b j) θ - g (x_b j)) ^ 2) +
    (1 / 2 : ℝ) * (∑ i : Fin N_r, (r_eval (x_r i) θ - f (x_r i)) ^ 2)

/-- Definitional expansion of `pinnHalfSqSumLoss`. -/
lemma pinnHalfSqSumLoss_def {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin P)) :
    pinnHalfSqSumLoss u_eval r_eval g f x_b x_r θ =
      (1 / 2 : ℝ) * (∑ j : Fin N_b, (u_eval (x_b j) θ - g (x_b j)) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin N_r, (r_eval (x_r i) θ - f (x_r i)) ^ 2) := by rfl

private lemma gradient_half_sum_sq {P m : ℕ}
    (fn : Fin m → EuclideanSpace ℝ (Fin P) → ℝ) (target : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin P))
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fn k) θ) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ∑ k : Fin m, (fn k w - target k) ^ 2)
      (∑ k : Fin m, (fn k θ - target k) • fderiv ℝ (fn k) θ) θ := by
  have hterm : ∀ k : Fin m, HasFDerivAt (fun w ↦ (fn k w - target k) ^ 2)
      ((2 * (fn k θ - target k)) • fderiv ℝ (fn k) θ) θ := fun k ↦ by
    have hsub : HasFDerivAt (fun w ↦ fn k w - target k) (fderiv ℝ (fn k) θ) θ :=
      ((hdiff k).hasFDerivAt.sub_const (target k))
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (fn k θ - target k)) (fn k θ - target k) :=
      (hasDerivAt_pow 2 (fn k θ - target k)).congr_deriv (by ring)
    refine (hsq.comp_hasFDerivAt θ hsub).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
  have hsum : HasFDerivAt (fun w ↦ ∑ k : Fin m, (fn k w - target k) ^ 2)
      (∑ k : Fin m, (2 * (fn k θ - target k)) • fderiv ℝ (fn k) θ) θ := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun k _ ↦ hterm k
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **PINN NTK Residual Evolution System** (`main.tex:390-408`):
along any gradient-flow trajectory $\dot{\theta}(t) = -\nabla_\theta \mathcal{L}(\theta(t))$,
the boundary and PDE evaluations evolve according to
$$\frac{d}{dt}\begin{bmatrix} u(x_b; \theta(t)) \\ \mathcal{D}[u](x_r; \theta(t)) \end{bmatrix} =
  -\begin{bmatrix} K_{uu}(t) & K_{ur}(t) \\ K_{ru}(t) & K_{rr}(t) \end{bmatrix}
  \begin{bmatrix} u(x_b; \theta(t)) - g(x_b) \\
    \mathcal{D}[u](x_r; \theta(t)) - f(x_r) \end{bmatrix}.$$ -/
theorem pinn_ntk_evolution_ode {P N_b N_r : ℕ}
    (u_eval r_eval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin P) → ℝ)
    (g f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2))
    (x_r : Fin N_r → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ → EuclideanSpace ℝ (Fin P)) {t : ℝ}
    (hu_diff : ∀ j : Fin N_b, DifferentiableAt ℝ (u_eval (x_b j)) (θ t))
    (hr_diff : ∀ i : Fin N_r, DifferentiableAt ℝ (r_eval (x_r i)) (θ t))
    (hflow : HasDerivAt θ (-∇ (pinnHalfSqSumLoss u_eval r_eval g f x_b x_r) (θ t)) t) :
    (∀ i : Fin N_b, HasDerivAt (fun s ↦ u_eval (x_b i) (θ s))
      (-(∑ j : Fin N_b, ntkBlockUU u_eval x_b (θ t) i j *
            (u_eval (x_b j) (θ t) - g (x_b j)) +
          ∑ k : Fin N_r, ntkBlockUR u_eval r_eval x_b x_r (θ t) i k *
            (r_eval (x_r k) (θ t) - f (x_r k)))) t) ∧
    (∀ i : Fin N_r, HasDerivAt (fun s ↦ r_eval (x_r i) (θ s))
      (-(∑ j : Fin N_b, ntkBlockRU r_eval u_eval x_r x_b (θ t) i j *
            (u_eval (x_b j) (θ t) - g (x_b j)) +
          ∑ k : Fin N_r, ntkBlockRR r_eval x_r (θ t) i k *
            (r_eval (x_r k) (θ t) - f (x_r k)))) t) := by
  have hLb := gradient_half_sum_sq (fun j ↦ u_eval (x_b j)) (fun j ↦ g (x_b j)) (θ t) hu_diff
  have hLr := gradient_half_sum_sq (fun i ↦ r_eval (x_r i)) (fun i ↦ f (x_r i)) (θ t) hr_diff
  have hL : HasFDerivAt (pinnHalfSqSumLoss u_eval r_eval g f x_b x_r)
      ((∑ j : Fin N_b, (u_eval (x_b j) (θ t) - g (x_b j)) • fderiv ℝ (u_eval (x_b j)) (θ t)) +
        ∑ k : Fin N_r, (r_eval (x_r k) (θ t) - f (x_r k)) • fderiv ℝ (r_eval (x_r k)) (θ t))
      (θ t) := hLb.add hLr
  have hgrad_inner : ∀ w : EuclideanSpace ℝ (Fin P),
      ⟪w, ∇ (pinnHalfSqSumLoss u_eval r_eval g f x_b x_r) (θ t)⟫_ℝ =
        (∑ j : Fin N_b, ⟪w, ∇ (u_eval (x_b j)) (θ t)⟫_ℝ *
            (u_eval (x_b j) (θ t) - g (x_b j))) +
          ∑ k : Fin N_r, ⟪w, ∇ (r_eval (x_r k)) (θ t)⟫_ℝ *
            (r_eval (x_r k) (θ t) - f (x_r k)) := fun w ↦ by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hL.fderiv,
      add_apply, sum_apply, sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul, gradient,
        real_inner_comm, InnerProductSpace.toDual_symm_apply, mul_comm]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, smul_eq_mul, gradient,
        real_inner_comm, InnerProductSpace.toDual_symm_apply, mul_comm]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · refine ((hu_diff i).hasFDerivAt.comp_hasDerivAt t hflow).congr_deriv ?_
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient, inner_neg_right,
      hgrad_inner (∇ (u_eval (x_b i)) (θ t))]
    rfl
  · refine ((hr_diff i).hasFDerivAt.comp_hasDerivAt t hflow).congr_deriv ?_
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient, inner_neg_right,
      hgrad_inner (∇ (r_eval (x_r i)) (θ t))]
    rfl

/-! ### 2. Lemma 1 (`\label{lem:gaussian}`, `main.tex:466-473`): Gaussian Raw Moments -/

/-- Factorial / odd-double-factorial identity $(2n)! = 2^n n! (2n - 1)‼$. -/
theorem even_factorial_eq_pow_two_mul_doubleFactorial :
    ∀ n : ℕ, (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼
  | 0 => rfl
  | k + 1 => by
    have hsplit : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [hsplit, Nat.factorial_eq_mul_doubleFactorial (2 * k + 1), ← hsplit,
      Nat.doubleFactorial_two_mul (k + 1)]
    rfl

/-- **Lemma 1 (`\label{lem:gaussian}`, `main.tex:466-473`)**:
if $X \sim \mathcal{N}(0, \delta^2)$, then for every $n \in \mathbb{N}$,
$$\mathbb{E}[X^{2n}] = \frac{(2n)!}{2^n n!} \delta^{2n}, \qquad
  \mathbb{E}[X^{2n+1}] = 0, \qquad
  \forall m \ge 1,\ \mathbb{E}[X^{2m - 1}] = 0.$$ -/
theorem gaussian_even_and_odd_moments (δ : ℝ) :
    let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
    (∀ n : ℕ, ∫ x, x ^ (2 * n) ∂gaussianReal 0 v =
      ((2 * n)! : ℝ) / ((2 : ℝ) ^ n * (n ! : ℝ)) * δ ^ (2 * n)) ∧
    (∀ n : ℕ, ∫ x, x ^ (2 * n + 1) ∂gaussianReal 0 v = 0) ∧
    (∀ m : ℕ, 1 ≤ m → ∫ x, x ^ (2 * m - 1) ∂gaussianReal 0 v = 0) := by
  intro v
  have hodd : ∀ n : ℕ, ∫ x, x ^ (2 * n + 1) ∂gaussianReal 0 v = 0 := fun n ↦ by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v n
    simpa only [ProbabilityTheory.centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq,
      ProbabilityTheory.integral_id_gaussianReal, sub_zero] using h
  refine ⟨fun n ↦ ?_, hodd, fun m hm ↦ ?_⟩
  · have hev := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n
    simp only [sub_zero] at hev
    have hcoe : (v : ℝ) ^ n = δ ^ (2 * n) := by
      change (δ ^ 2) ^ n = δ ^ (2 * n)
      rw [← pow_mul]
    have hdf : ((2 * n)! : ℝ) = (2 : ℝ) ^ n * (n ! : ℝ) * ((2 * n - 1 : ℕ)‼ : ℝ) := by
      exact_mod_cast even_factorial_eq_pow_two_mul_doubleFactorial n
    have hnz : (2 : ℝ) ^ n * (n ! : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [hev, hcoe, hdf, mul_div_cancel_left₀ _ hnz, mul_comm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    exact hodd k

/-! ### 3. Cubic-ReLU Network `\eqref{eq:onelayer}`, Gaussian Initialization, and SLLN -/

/-- Twice-differentiable cubic-ReLU activation $\sigma(z) = \max(0, z^3)$ (`main.tex:438`). -/
def cubicReLU (z : ℝ) : ℝ := max 0 (z ^ 3)

/-- First derivative $\sigma'(z) = 3 \max(0, z)^2$ of `cubicReLU`. -/
def cubicReLUDeriv (z : ℝ) : ℝ := 3 * max 0 z ^ 2

/-- Second derivative $\sigma''(z) = 6 \max(0, z)$ of `cubicReLU`. -/
def cubicReLUSecondDeriv (z : ℝ) : ℝ := 6 * max 0 z

/-- Definitional expansion of `cubicReLU`. -/
lemma cubicReLU_def (z : ℝ) : cubicReLU z = max 0 (z ^ 3) := by rfl

/-- Definitional expansion of `cubicReLUDeriv`. -/
lemma cubicReLUDeriv_def (z : ℝ) : cubicReLUDeriv z = 3 * max 0 z ^ 2 := by rfl

/-- Definitional expansion of `cubicReLUSecondDeriv`. -/
lemma cubicReLUSecondDeriv_def (z : ℝ) : cubicReLUSecondDeriv z = 6 * max 0 z := by rfl

/-- Continuity of `cubicReLU`, `cubicReLUDeriv`, and `cubicReLUSecondDeriv`. -/
theorem continuous_cubicReLU_and_derivs :
    Continuous cubicReLU ∧ Continuous cubicReLUDeriv ∧ Continuous cubicReLUSecondDeriv :=
  ⟨continuous_const.max (continuous_id.pow 3),
    continuous_const.mul ((continuous_const.max continuous_id).pow 2),
    continuous_const.mul (continuous_const.max continuous_id)⟩

/-- Exact derivative `HasDerivAt cubicReLU (cubicReLUDeriv z) z` on all of $\mathbb{R}$. -/
theorem hasDerivAt_cubicReLU (z : ℝ) : HasDerivAt cubicReLU (cubicReLUDeriv z) z := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hev : cubicReLU =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz_neg] with w (hw : w < 0)
      have hw3 : w ^ 3 ≤ 0 := by nlinarith [sq_nonneg w]
      exact max_eq_left hw3
    have hd0 : cubicReLUDeriv z = 0 := by
      rw [cubicReLUDeriv_def, max_eq_left hz_neg.le]; ring
    rw [hd0]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd0 : cubicReLUDeriv 0 = 0 := by simp [cubicReLUDeriv_def]
    rw [hd0]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ t ^ 2) (fun t ↦ ?_) ?_
    · rw [zero_add, cubicReLU_def, cubicReLU_def, zero_pow (by norm_num), max_self, sub_zero,
        smul_eq_mul, Real.norm_eq_abs]
      rcases le_or_gt t 0 with ht | ht
      · have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
        rw [max_eq_left ht3, mul_zero, abs_zero]
        exact sq_nonneg t
      · have ht3 : 0 ≤ t ^ 3 := by positivity
        rw [max_eq_right ht3]
        have hmul : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp [ht.ne']
        rw [hmul, abs_of_nonneg (sq_nonneg t)]
    · have h0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
          (continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
  · have hev : cubicReLU =ᶠ[𝓝 z] fun w ↦ w ^ 3 := by
      filter_upwards [Ioi_mem_nhds hz_pos] with w (hw : 0 < w)
      exact max_eq_right (by positivity)
    have hd_pos : cubicReLUDeriv z = 3 * z ^ 2 := by
      rw [cubicReLUDeriv_def, max_eq_right hz_pos.le]
    rw [hd_pos]
    exact ((hasDerivAt_pow 3 z).congr_deriv (by norm_num)).congr_of_eventuallyEq hev

/-- Exact pointwise second derivative `HasDerivAt cubicReLUDeriv (cubicReLUSecondDeriv z) z` on all
of $\mathbb{R}$. -/
theorem hasDerivAt_cubicReLUDeriv (z : ℝ) :
    HasDerivAt cubicReLUDeriv (cubicReLUSecondDeriv z) z := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hev : cubicReLUDeriv =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz_neg] with w hw
      rw [cubicReLUDeriv_def, max_eq_left hw.le]; ring
    have hd0 : cubicReLUSecondDeriv z = 0 := by
      rw [cubicReLUSecondDeriv_def, max_eq_left hz_neg.le, mul_zero]
    rw [hd0]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd0 : cubicReLUSecondDeriv 0 = 0 := by simp [cubicReLUSecondDeriv_def]
    rw [hd0]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ 3 * |t|) (fun t ↦ ?_) ?_
    · rw [zero_add, cubicReLUDeriv_def, cubicReLUDeriv_def, max_self, zero_pow (by norm_num),
        mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      rcases le_or_gt t 0 with ht | ht
      · rw [max_eq_left ht, zero_pow (by norm_num), mul_zero, mul_zero, abs_zero]
        exact mul_nonneg (by norm_num) (abs_nonneg t)
      · rw [max_eq_right ht.le]
        have hmul : t⁻¹ * (3 * t ^ 2) = 3 * t := by field_simp [ht.ne']
        rw [hmul, abs_of_pos (by positivity), abs_of_pos ht]
    · have h0 : Tendsto (fun t : ℝ ↦ 3 * |t|) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ 3 * |t|) := continuous_const.mul continuous_abs
        simpa only [abs_zero, mul_zero] using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
  · have hev : cubicReLUDeriv =ᶠ[𝓝 z] fun w ↦ 3 * w ^ 2 := by
      filter_upwards [Ioi_mem_nhds hz_pos] with w hw
      rw [cubicReLUDeriv_def, max_eq_right hw.le]
    have hd_pos : cubicReLUSecondDeriv z = 6 * z := by
      rw [cubicReLUSecondDeriv_def, max_eq_right hz_pos.le]
    rw [hd_pos]
    exact (((hasDerivAt_pow 2 z).const_mul 3).congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Twice continuous differentiability ($C^2$) of `cubicReLU` (`main.tex:438`). -/
theorem contDiff_two_cubicReLU : ContDiff ℝ 2 cubicReLU := by
  have hc1_deriv : ContDiff ℝ 1 cubicReLUDeriv := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_cubicReLUDeriv z).differentiableAt, ?_⟩
    have hdeq : deriv cubicReLUDeriv = cubicReLUSecondDeriv :=
      funext fun z ↦ (hasDerivAt_cubicReLUDeriv z).deriv
    rw [hdeq]
    exact continuous_cubicReLU_and_derivs.2.2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_cubicReLU z).differentiableAt, by simp, ?_⟩
  have hdeq : deriv cubicReLU = cubicReLUDeriv :=
    funext fun z ↦ (hasDerivAt_cubicReLU z).deriv
  rwa [hdeq]

/-- Pointwise polynomial bounds on $\sigma(z)^2$, $\sigma'(z)^2$, and $\sigma''(z)^2$
(`main.tex:599, 674`). -/
theorem cubicReLU_sq_bounds (z : ℝ) :
    cubicReLU z ^ 2 ≤ z ^ 6 ∧
      cubicReLUDeriv z ^ 2 ≤ 9 * z ^ 4 ∧
      cubicReLUSecondDeriv z ^ 2 ≤ 36 * z ^ 2 := by
  rcases le_or_gt z 0 with hz | hz
  · have hz3 : z ^ 3 ≤ 0 := by nlinarith [sq_nonneg z]
    simp only [cubicReLU_def, cubicReLUDeriv_def, cubicReLUSecondDeriv_def,
      max_eq_left hz, max_eq_left hz3, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · have hz3 : 0 ≤ z ^ 3 := by positivity
    simp only [cubicReLU_def, cubicReLUDeriv_def, cubicReLUSecondDeriv_def,
      max_eq_right hz.le, max_eq_right hz3]
    exact ⟨by ring_nf; exact le_rfl, by ring_nf; exact le_rfl, by ring_nf; exact le_rfl⟩

/-- Parameter tuple $((W_1^{1k}, W_1^{2k}), (b_1^k, W_2^k)) \in (\mathbb{R} \times \mathbb{R})
\times (\mathbb{R} \times \mathbb{R})$ of the $k$-th hidden neuron (`main.tex:436, 488`). -/
abbrev NeuronParam : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- Standard normal product law $\mathcal{N}(0, 1)^{\otimes 4}$ on `NeuronParam`. -/
noncomputable def neuronGaussianLaw : Measure NeuronParam :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Sample space $\mathbb{R} \times (\mathbb{N} \to \mathrm{NeuronParam})$ carrying $(b_2,
(W_1^{1k}, W_1^{2k}, b_1^k, W_2^k)_{k \in \mathbb{N}})$ (`main.tex:439`). -/
abbrev PINNInitSample : Type := ℝ × (ℕ → NeuronParam)

/-- Canonical infinite-width standard normal initialization measure
$\mathcal{N}(0, 1) \otimes (\mathcal{N}(0, 1)^{\otimes 4})^{\otimes \mathbb{N}}$ on
`PINNInitSample` (`main.tex:439`). -/
noncomputable def pinnInitLaw : Measure PINNInitSample :=
  (gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw)

/-- Probability measure instance for `neuronGaussianLaw`. -/
scoped instance instIsProbabilityMeasureNeuronGaussianLaw :
    IsProbabilityMeasure neuronGaussianLaw := by
  unfold neuronGaussianLaw
  infer_instance

/-- Probability measure instance for `pinnInitLaw`. -/
scoped instance instIsProbabilityMeasurePINNInitLaw :
    IsProbabilityMeasure pinnInitLaw := by
  unfold pinnInitLaw
  infer_instance

/-- Pre-activation $S_k(z) = W_1^{1k} x + W_1^{2k} y + b_1^k$ (`main.tex:436, 490`). -/
def neuronPreact (p : NeuronParam) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p.1.1 * z 0 + p.1.2 * z 1 + p.2.1

/-- Definitional expansion of `neuronGaussianLaw`. -/
lemma neuronGaussianLaw_def :
    neuronGaussianLaw =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by rfl

/-- Definitional expansion of `pinnInitLaw`. -/
lemma pinnInitLaw_def :
    pinnInitLaw =
      (gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw) := by rfl

/-- Definitional expansion of `neuronPreact`. -/
lemma neuronPreact_def (p : NeuronParam) (z : EuclideanSpace ℝ (Fin 2)) :
    neuronPreact p z = p.1.1 * z 0 + p.1.2 * z 1 + p.2.1 := by rfl

/-- One-hidden-layer cubic-ReLU PINN $u(x, y; \theta)$ of width $d_1$ (`\eqref{eq:onelayer}`,
`main.tex:435-437`). -/
noncomputable def oneLayerPINN (d₁ : ℕ) (ω : PINNInitSample)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.sqrt d₁)⁻¹ * (∑ k ∈ Finset.range d₁, (ω.2 k).2.2 * cubicReLU (neuronPreact (ω.2 k) z)) +
    ω.1

/-- Scaled rectangular training domain $[0, N_x \ell_x] \times [N_y \mu, N_y(\mu + \ell_y)]$
(`\eqref{domain-restricted}`, `main.tex:443`). -/
def scaledRestrictedDomain (μ ℓ_x ℓ_y N_x N_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc 0 (N_x * ℓ_x) ∧ z 1 ∈ Icc (N_y * μ) (N_y * (μ + ℓ_y))}

/-- Scaled 3-part augmented boundary
$([0, N_x \ell_x] \times \{N_y \mu\}) \cup (\{0\} \times [N_y \mu, N_y(\mu + \ell_y)]) \cup
([0, N_x \ell_x] \times \{N_y(\mu + \ell_y)\})$ (`\eqref{extended-boundary}`, `main.tex:447`). -/
def scaledAugmentedBoundary (μ ℓ_x ℓ_y N_x N_y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (z 0 ∈ Icc 0 (N_x * ℓ_x) ∧ z 1 = N_y * μ) ∨
    (z 0 = 0 ∧ z 1 ∈ Icc (N_y * μ) (N_y * (μ + ℓ_y))) ∨
    (z 0 ∈ Icc 0 (N_x * ℓ_x) ∧ z 1 = N_y * (μ + ℓ_y))}

/-- Membership characterization for `scaledRestrictedDomain`. -/
lemma mem_scaledRestrictedDomain_iff {μ ℓ_x ℓ_y N_x N_y : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ scaledRestrictedDomain μ ℓ_x ℓ_y N_x N_y ↔
      z 0 ∈ Icc 0 (N_x * ℓ_x) ∧ z 1 ∈ Icc (N_y * μ) (N_y * (μ + ℓ_y)) := by rfl

/-- Membership characterization for `scaledAugmentedBoundary`. -/
lemma mem_scaledAugmentedBoundary_iff {μ ℓ_x ℓ_y N_x N_y : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ scaledAugmentedBoundary μ ℓ_x ℓ_y N_x N_y ↔
      (z 0 ∈ Icc 0 (N_x * ℓ_x) ∧ z 1 = N_y * μ) ∨
        (z 0 = 0 ∧ z 1 ∈ Icc (N_y * μ) (N_y * (μ + ℓ_y))) ∨
        (z 0 ∈ Icc 0 (N_x * ℓ_x) ∧ z 1 = N_y * (μ + ℓ_y)) := by rfl

/-- Every point of `scaledAugmentedBoundary` belongs to `scaledRestrictedDomain` when
$\ell_x, \ell_y \ge 0$ and $N_x, N_y \ge 0$. -/
theorem scaledAugmentedBoundary_subset_restricted {μ ℓ_x ℓ_y N_x N_y : ℝ}
    (hℓx : 0 ≤ ℓ_x) (hℓy : 0 ≤ ℓ_y) (hNx : 0 ≤ N_x) (hNy : 0 ≤ N_y) :
    scaledAugmentedBoundary μ ℓ_x ℓ_y N_x N_y ⊆ scaledRestrictedDomain μ ℓ_x ℓ_y N_x N_y := by
  intro z hz
  rw [mem_scaledRestrictedDomain_iff]
  rcases mem_scaledAugmentedBoundary_iff.mp hz with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨hx, ?_⟩
    rw [hy]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_left (by linarith) hNy⟩
  · refine ⟨?_, hy⟩
    rw [hx]
    exact ⟨le_rfl, mul_nonneg hNx hℓx⟩
  · refine ⟨hx, ?_⟩
    rw [hy]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hNy, le_rfl⟩

/-- Eighth-moment polynomial domination envelope $1 + w_{11}^8 + w_{12}^8 + b_1^8 + w_2^8$. -/
def neuronDomEnv (p : NeuronParam) : ℝ :=
  1 + p.1.1 ^ 8 + p.1.2 ^ 8 + p.2.1 ^ 8 + p.2.2 ^ 8

/-- Maximum absolute neuron parameter coordinate $\max(1, |w_{11}|, |w_{12}|, |b_1|, |w_2|)$. -/
def neuronMaxCoord (p : NeuronParam) : ℝ :=
  max 1 (max |p.1.1| (max |p.1.2| (max |p.2.1| |p.2.2|)))

lemma one_le_neuronMaxCoord (p : NeuronParam) : 1 ≤ neuronMaxCoord p :=
  le_max_left _ _

lemma abs_coords_le_neuronMaxCoord (p : NeuronParam) :
    |p.1.1| ≤ neuronMaxCoord p ∧ |p.1.2| ≤ neuronMaxCoord p ∧
      |p.2.1| ≤ neuronMaxCoord p ∧ |p.2.2| ≤ neuronMaxCoord p :=
  ⟨(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _),
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)⟩

lemma neuronMaxCoord_pow_eight_le_domEnv (p : NeuronParam) :
    neuronMaxCoord p ^ 8 ≤ neuronDomEnv p := by
  have h1 : 0 ≤ p.1.1 ^ 8 := by positivity
  have h2 : 0 ≤ p.1.2 ^ 8 := by positivity
  have h3 : 0 ≤ p.2.1 ^ 8 := by positivity
  have h4 : 0 ≤ p.2.2 ^ 8 := by positivity
  have he8 : Even 8 := by decide
  unfold neuronMaxCoord neuronDomEnv
  rcases max_choice 1 (max |p.1.1| (max |p.1.2| (max |p.2.1| |p.2.2|))) with h | h
  · rw [h]; linarith
  · rw [h]
    rcases max_choice |p.1.1| (max |p.1.2| (max |p.2.1| |p.2.2|)) with ha | ha
    · rw [ha, he8.pow_abs]; linarith
    · rw [ha]
      rcases max_choice |p.1.2| (max |p.2.1| |p.2.2|) with hb | hb
      · rw [hb, he8.pow_abs]; linarith
      · rw [hb]
        rcases max_choice |p.2.1| |p.2.2| with hc | hc <;> rw [hc, he8.pow_abs] <;> linarith

lemma neuronMaxCoord_pow_le_domEnv {k : ℕ} (hk : k ≤ 8) (p : NeuronParam) :
    neuronMaxCoord p ^ k ≤ neuronDomEnv p :=
  (pow_le_pow_right₀ (one_le_neuronMaxCoord p) hk).trans (neuronMaxCoord_pow_eight_le_domEnv p)

lemma abs_neuronPreact_le (p : NeuronParam) (z : EuclideanSpace ℝ (Fin 2)) :
    |neuronPreact p z| ≤ (|z 0| + |z 1| + 1) * neuronMaxCoord p := by
  obtain ⟨hc1, hc2, hc3, _⟩ := abs_coords_le_neuronMaxCoord p
  have hR_nn : 0 ≤ neuronMaxCoord p := zero_le_one.trans (one_le_neuronMaxCoord p)
  calc |p.1.1 * z 0 + p.1.2 * z 1 + p.2.1|
      ≤ |p.1.1 * z 0 + p.1.2 * z 1| + |p.2.1| := abs_add_le _ _
    _ ≤ |p.1.1 * z 0| + |p.1.2 * z 1| + |p.2.1| :=
        add_le_add_left (abs_add_le _ _) _
    _ = |p.1.1| * |z 0| + |p.1.2| * |z 1| + |p.2.1| := by rw [abs_mul, abs_mul]
    _ ≤ neuronMaxCoord p * |z 0| + neuronMaxCoord p * |z 1| + neuronMaxCoord p * 1 := by
        nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    _ = (|z 0| + |z 1| + 1) * neuronMaxCoord p := by ring

private lemma integrable_pow_eight_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 8) (gaussianReal 0 1) := by
  by_contra hni
  have h0 : ∫ x, x ^ 8 ∂gaussianReal 0 1 = 0 := MeasureTheory.integral_undef hni
  have hval := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 4
  simp only [sub_zero, NNReal.coe_one, one_pow, one_mul, Nat.reduceMul] at hval
  have hpos : (0 : ℝ) < ((2 * 4 - 1 : ℕ)‼ : ℝ) := by positivity
  linarith

private lemma integral_pow_eight_gaussianReal :
    ∫ x, x ^ 8 ∂gaussianReal 0 1 = 105 := by
  have hval := (gaussian_even_and_odd_moments 1).1 4
  have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  rw [hv] at hval
  norm_num [Nat.factorial] at hval
  exact hval

private lemma measurePreserving_neuronCoords :
    MeasurePreserving (fun p : NeuronParam ↦ p.1.1) neuronGaussianLaw (gaussianReal 0 1) ∧
    MeasurePreserving (fun p : NeuronParam ↦ p.1.2) neuronGaussianLaw (gaussianReal 0 1) ∧
    MeasurePreserving (fun p : NeuronParam ↦ p.2.1) neuronGaussianLaw (gaussianReal 0 1) ∧
    MeasurePreserving (fun p : NeuronParam ↦ p.2.2) neuronGaussianLaw (gaussianReal 0 1) := by
  unfold neuronGaussianLaw
  exact ⟨measurePreserving_fst.comp measurePreserving_fst,
    measurePreserving_snd.comp measurePreserving_fst,
    measurePreserving_fst.comp measurePreserving_snd,
    measurePreserving_snd.comp measurePreserving_snd⟩

private lemma integrable_neuronDomEnv : Integrable neuronDomEnv neuronGaussianLaw := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := measurePreserving_neuronCoords
  have hi1 : Integrable (fun p : NeuronParam ↦ p.1.1 ^ 8) neuronGaussianLaw :=
    (hm1.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have hi2 : Integrable (fun p : NeuronParam ↦ p.1.2 ^ 8) neuronGaussianLaw :=
    (hm2.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have hi3 : Integrable (fun p : NeuronParam ↦ p.2.1 ^ 8) neuronGaussianLaw :=
    (hm3.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have hi4 : Integrable (fun p : NeuronParam ↦ p.2.2 ^ 8) neuronGaussianLaw :=
    (hm4.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  exact ((((integrable_const (1 : ℝ)).add hi1).add hi2).add hi3).add hi4

private lemma integral_neuronDomEnv : ∫ p, neuronDomEnv p ∂neuronGaussianLaw = 421 := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := measurePreserving_neuronCoords
  have hi1 : Integrable (fun p : NeuronParam ↦ p.1.1 ^ 8) neuronGaussianLaw :=
    (hm1.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have hi2 : Integrable (fun p : NeuronParam ↦ p.1.2 ^ 8) neuronGaussianLaw :=
    (hm2.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have hi3 : Integrable (fun p : NeuronParam ↦ p.2.1 ^ 8) neuronGaussianLaw :=
    (hm3.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have hi4 : Integrable (fun p : NeuronParam ↦ p.2.2 ^ 8) neuronGaussianLaw :=
    (hm4.integrable_comp (by fun_prop)).mpr integrable_pow_eight_gaussianReal
  have he1 : ∫ p : NeuronParam, p.1.1 ^ 8 ∂neuronGaussianLaw = 105 := by
    rw [← integral_pow_eight_gaussianReal, ← hm1.map_eq,
      integral_map hm1.measurable.aemeasurable (by fun_prop)]
  have he2 : ∫ p : NeuronParam, p.1.2 ^ 8 ∂neuronGaussianLaw = 105 := by
    rw [← integral_pow_eight_gaussianReal, ← hm2.map_eq,
      integral_map hm2.measurable.aemeasurable (by fun_prop)]
  have he3 : ∫ p : NeuronParam, p.2.1 ^ 8 ∂neuronGaussianLaw = 105 := by
    rw [← integral_pow_eight_gaussianReal, ← hm3.map_eq,
      integral_map hm3.measurable.aemeasurable (by fun_prop)]
  have he4 : ∫ p : NeuronParam, p.2.2 ^ 8 ∂neuronGaussianLaw = 105 := by
    rw [← integral_pow_eight_gaussianReal, ← hm4.map_eq,
      integral_map hm4.measurable.aemeasurable (by fun_prop)]
  have hi01 : Integrable (fun p : NeuronParam ↦ 1 + p.1.1 ^ 8) neuronGaussianLaw :=
    (integrable_const (1 : ℝ)).add hi1
  have hi012 : Integrable (fun p : NeuronParam ↦ 1 + p.1.1 ^ 8 + p.1.2 ^ 8) neuronGaussianLaw :=
    hi01.add hi2
  have hi0123 : Integrable (fun p : NeuronParam ↦ 1 + p.1.1 ^ 8 + p.1.2 ^ 8 + p.2.1 ^ 8)
      neuronGaussianLaw := hi012.add hi3
  unfold neuronDomEnv
  rw [integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2,
    integral_add (integrable_const (1 : ℝ)) hi1, integral_const, probReal_univ, one_smul,
    he1, he2, he3, he4]
  norm_num

/-- Finite-sum continuity, integrability, and expectation linearity over a `Finset`. -/
lemma continuous_integrable_integral_sum {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → α → ℝ)
    (hcont : ∀ i ∈ s, Continuous (f i))
    (hint : ∀ i ∈ s, Integrable (f i) μ) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) ∧
      Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, integrable_const 0, by simp⟩
  | insert a t hat ih =>
    obtain ⟨hc_t, hi_t, heq_t⟩ := ih
      (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    have hc_a : Continuous (f a) := hcont a (Finset.mem_insert_self a t)
    have hi_a : Integrable (f a) μ := hint a (Finset.mem_insert_self a t)
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hsum_eq, Finset.sum_insert hat]
    have hi_add : Integrable (fun x ↦ f a x + ∑ i ∈ t, f i x) μ := hi_a.add hi_t
    exact ⟨hc_a.add hc_t, hi_add, by rw [integral_add hi_a hi_t, heq_t]⟩

/-- Dominated integrability and expectation bound under `neuronGaussianLaw`. -/
lemma integrable_of_le_domEnv {g : NeuronParam → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hbound : ∀ p, |g p| ≤ C * neuronDomEnv p) :
    Integrable g neuronGaussianLaw ∧
      ∫ p, g p ∂neuronGaussianLaw ≤ 421 * C := by
  have hint : Integrable g neuronGaussianLaw :=
    (integrable_neuronDomEnv.const_mul C).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hbound p)
  have hle : ∫ p, g p ∂neuronGaussianLaw ≤ ∫ p, C * neuronDomEnv p ∂neuronGaussianLaw :=
    integral_mono hint (integrable_neuronDomEnv.const_mul C) fun p ↦
      (le_abs_self (g p)).trans (hbound p)
  rw [integral_const_mul, integral_neuronDomEnv] at hle
  exact ⟨hint, by linarith⟩

lemma ae_and_tendstoInMeasure_empAvg {g : NeuronParam → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g neuronGaussianLaw) :
    (∀ᵐ ω ∂pinnInitLaw,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (ω.2 k))
        atTop (𝓝 (∫ p, g p ∂neuronGaussianLaw))) ∧
    TendstoInMeasure pinnInitLaw
      (fun n (ω : PINNInitSample) ↦
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (ω.2 k))
      atTop (fun _ ↦ ∫ p, g p ∂neuronGaussianLaw) := by
  have hsnd : MeasurePreserving Prod.snd pinnInitLaw
      (Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw) := by
    unfold pinnInitLaw
    exact measurePreserving_snd
  have hsl_seq := TauCeti.Probability.strong_law_ae_infinitePi neuronGaussianLaw hg_int
  have hshift : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  have hae_seq : ∀ᵐ seq ∂(Measure.infinitePi fun _ : ℕ ↦ neuronGaussianLaw),
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (seq k))
        atTop (𝓝 (∫ p, g p ∂neuronGaussianLaw)) := by
    filter_upwards [hsl_seq] with seq hseq
    exact (hseq.comp hshift).congr fun n ↦ by simp [smul_eq_mul]
  have hae : ∀ᵐ ω ∂pinnInitLaw,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (ω.2 k))
        atTop (𝓝 (∫ p, g p ∂neuronGaussianLaw)) :=
    hsnd.quasiMeasurePreserving.ae hae_seq
  have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω : PINNInitSample ↦
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (ω.2 k)) pinnInitLaw := fun n ↦ by
    refine (Measurable.const_mul ?_ _).aestronglyMeasurable
    exact Finset.measurable_sum _ fun k _ ↦
      hg_meas.comp ((measurable_pi_apply k).comp measurable_snd)
  exact ⟨hae, tendstoInMeasure_of_tendsto_ae hmeas_n hae⟩

/-! ### 4. Boundary NTK Convergence in Probability (`\eqref{eq:kernel-decomposition}`,
`\eqref{eq:1}`, `main.tex:477-526`) -/

/-- Single-neuron boundary NTK summand (`\eqref{eq:kernel-decomposition}`, `main.tex:481-520`):
$(W_2 \sigma'(S))^2 (x_b^2 + y_b^2 + 1) + \sigma(S)^2 + 1$. -/
def ntkBoundaryNeuronSummand (z : EuclideanSpace ℝ (Fin 2)) (p : NeuronParam) : ℝ :=
  (p.2.2 * cubicReLUDeriv (neuronPreact p z) * z 0) ^ 2 +
    (p.2.2 * cubicReLUDeriv (neuronPreact p z) * z 1) ^ 2 +
    cubicReLU (neuronPreact p z) ^ 2 +
    (p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 + 1

/-- Empirical boundary NTK diagonal entry at a single boundary point $z$ and width $d_1$
(`\eqref{eq:kernel-decomposition}`, `main.tex:481-486`). -/
noncomputable def ntkBoundaryDiag (d₁ : ℕ) (z : EuclideanSpace ℝ (Fin 2))
    (ω : PINNInitSample) : ℝ :=
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    ((ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z) * z 0) ^ 2) +
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    ((ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z) * z 1) ^ 2) +
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    cubicReLU (neuronPreact (ω.2 k) z) ^ 2) +
  ((d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
    ((ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z)) ^ 2) + 1

/-- Empirical average boundary NTK trace $\frac{\mathrm{Tr}(K_{uu}(0))}{N_b}$ (`main.tex:479`). -/
noncomputable def ntkBoundaryTraceAvg (d₁ : ℕ) {N_b : ℕ}
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) : ℝ :=
  (N_b : ℝ)⁻¹ * ∑ j : Fin N_b, ntkBoundaryDiag d₁ (x_b j) ω

/-- Infinite-width deterministic boundary NTK limit
$\frac{1}{N_b} \sum_{j=1}^{N_b} \mathbb{E}[\mathrm{ntkBoundaryNeuronSummand}(x_b^j)]$
(`main.tex:494-525`). -/
noncomputable def ntkBoundaryDeterministicLimit {N_b : ℕ}
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N_b : ℝ)⁻¹ * ∑ j : Fin N_b, ∫ p, ntkBoundaryNeuronSummand (x_b j) p ∂neuronGaussianLaw

private lemma ntkBoundaryNeuronSummand_cont_and_bound (z : EuclideanSpace ℝ (Fin 2)) :
    Continuous (ntkBoundaryNeuronSummand z) ∧
      ∀ p : NeuronParam, |ntkBoundaryNeuronSummand z p| ≤
        684 * (z 0 ^ 2 + z 1 ^ 2 + 1) ^ 3 * neuronDomEnv p := by
  have hc_pre : Continuous (fun p : NeuronParam ↦ neuronPreact p z) :=
    (((continuous_fst.comp continuous_fst).mul continuous_const).add
      ((continuous_snd.comp continuous_fst).mul continuous_const)).add
      (continuous_fst.comp continuous_snd)
  have hc_sig := continuous_cubicReLU_and_derivs.1.comp hc_pre
  have hc_dsig := continuous_cubicReLU_and_derivs.2.1.comp hc_pre
  have hc_w2 : Continuous (fun p : NeuronParam ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hcont : Continuous (ntkBoundaryNeuronSummand z) :=
    ((((((hc_w2.mul hc_dsig).mul continuous_const).pow 2).add
      (((hc_w2.mul hc_dsig).mul continuous_const).pow 2)).add
      (hc_sig.pow 2)).add ((hc_w2.mul hc_dsig).pow 2)).add continuous_const
  refine ⟨hcont, fun p ↦ ?_⟩
  have hnn : 0 ≤ ntkBoundaryNeuronSummand z p := by
    unfold ntkBoundaryNeuronSummand; positivity
  rw [abs_of_nonneg hnn]
  set Qz : ℝ := z 0 ^ 2 + z 1 ^ 2 + 1
  have hQz_ge1 : 1 ≤ Qz := by dsimp only [Qz]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hsum_sq : (|z 0| + |z 1| + 1) ^ 2 ≤ 3 * Qz := by
    dsimp only [Qz]
    have h0 : |z 0| ^ 2 = z 0 ^ 2 := sq_abs _
    have h1 : |z 1| ^ 2 = z 1 ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|z 0| - |z 1|), sq_nonneg (|z 0| - 1), sq_nonneg (|z 1| - 1)]
  have hpre_abs := abs_neuronPreact_le p z
  have hR_ge1 := one_le_neuronMaxCoord p
  obtain ⟨_, _, _, hw2⟩ := abs_coords_le_neuronMaxCoord p
  obtain ⟨hsig_b, hdsig_b, _⟩ := cubicReLU_sq_bounds (neuronPreact p z)
  have hS2 : neuronPreact p z ^ 2 ≤ 3 * Qz * neuronMaxCoord p ^ 2 := by
    have h1 : neuronPreact p z ^ 2 = |neuronPreact p z| ^ 2 := (sq_abs _).symm
    have h2 : |neuronPreact p z| ^ 2 ≤ ((|z 0| + |z 1| + 1) * neuronMaxCoord p) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hpre_abs 2
    calc neuronPreact p z ^ 2
        ≤ (|z 0| + |z 1| + 1) ^ 2 * neuronMaxCoord p ^ 2 := by linarith [h1, h2]
      _ ≤ (3 * Qz) * neuronMaxCoord p ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
  have hS4 : neuronPreact p z ^ 4 ≤ 9 * Qz ^ 2 * neuronMaxCoord p ^ 4 := by
    calc neuronPreact p z ^ 4 = (neuronPreact p z ^ 2) ^ 2 := by ring
      _ ≤ (3 * Qz * neuronMaxCoord p ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hS2 2
      _ = 9 * Qz ^ 2 * neuronMaxCoord p ^ 4 := by ring
  have hS6 : neuronPreact p z ^ 6 ≤ 27 * Qz ^ 3 * neuronMaxCoord p ^ 6 := by
    calc neuronPreact p z ^ 6 = (neuronPreact p z ^ 2) ^ 3 := by ring
      _ ≤ (3 * Qz * neuronMaxCoord p ^ 2) ^ 3 :=
          pow_le_pow_left₀ (sq_nonneg _) hS2 3
      _ = 27 * Qz ^ 3 * neuronMaxCoord p ^ 6 := by ring
  have hw2_sq : p.2.2 ^ 2 ≤ neuronMaxCoord p ^ 2 := by
    rw [← sq_abs p.2.2]
    exact pow_le_pow_left₀ (abs_nonneg _) hw2 2
  have hterm_w : (p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 * Qz ≤
      81 * Qz ^ 3 * neuronDomEnv p := by
    have h1 : (p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 ≤
        81 * Qz ^ 2 * neuronMaxCoord p ^ 6 := by
      calc (p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2
          = p.2.2 ^ 2 * cubicReLUDeriv (neuronPreact p z) ^ 2 := by ring
        _ ≤ neuronMaxCoord p ^ 2 * (9 * neuronPreact p z ^ 4) :=
            mul_le_mul hw2_sq hdsig_b (sq_nonneg _) (by positivity)
        _ ≤ neuronMaxCoord p ^ 2 * (9 * (9 * Qz ^ 2 * neuronMaxCoord p ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS4 (by norm_num)) (sq_nonneg _)
        _ = 81 * Qz ^ 2 * neuronMaxCoord p ^ 6 := by ring
    calc (p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 * Qz
        ≤ (81 * Qz ^ 2 * neuronMaxCoord p ^ 6) * Qz :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 81 * Qz ^ 3 * neuronMaxCoord p ^ 6 := by ring
      _ ≤ 81 * Qz ^ 3 * neuronDomEnv p :=
          mul_le_mul_of_nonneg_left (neuronMaxCoord_pow_le_domEnv (by omega) p) (by positivity)
  have hterm_sig : cubicReLU (neuronPreact p z) ^ 2 ≤ 27 * Qz ^ 3 * neuronDomEnv p :=
    hsig_b.trans (hS6.trans (mul_le_mul_of_nonneg_left
      (neuronMaxCoord_pow_le_domEnv (by omega) p) (by positivity)))
  have h1_dom : (1 : ℝ) ≤ Qz ^ 3 * neuronDomEnv p := by
    have hQ3 : 1 ≤ Qz ^ 3 := one_le_pow₀ hQz_ge1
    have hd1 : 1 ≤ neuronDomEnv p :=
      (one_le_pow₀ hR_ge1).trans (neuronMaxCoord_pow_eight_le_domEnv p)
    nlinarith
  have hsplit : ntkBoundaryNeuronSummand z p =
      (p.2.2 * cubicReLUDeriv (neuronPreact p z)) ^ 2 * Qz +
        cubicReLU (neuronPreact p z) ^ 2 + 1 := by
    unfold ntkBoundaryNeuronSummand; dsimp only [Qz]; ring
  rw [hsplit]
  linarith

/-- **Theorem 3 Part A (`\label{thm:ntk}`, `\eqref{eq:1}`, `main.tex:458, 477-526`) —
Infinite-Width Convergence in Probability and Polynomial Scaling of $\mathrm{Tr}(K_{uu}(0))/N_b$**:
1. As the width $d_1 \to \infty$, `ntkBoundaryTraceAvg (d₁ + 1) x_b` converges both almost surely
   and in probability (`TendstoInMeasure pinnInitLaw`) to `ntkBoundaryDeterministicLimit x_b`.
2. For every $N_b \ge 1$ and boundary sample $x_b$ in `scaledAugmentedBoundary μ ℓ_x ℓ_y N_x N_y`,
   $$1 \le \mathrm{ntkBoundaryDeterministicLimit}(x_b) \le
     C_b(\mu, \ell_x, \ell_y)\,(N_x^2 + N_y^2 + 1)^3,$$
   and under isotropic scaling $N_x = N_y = N$ it is $O(N^6)$ as $N \to \infty$. -/
theorem tendstoInMeasure_ntkBoundaryTraceAvg {N_b : ℕ} (hNb : 0 < N_b)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)) :
    (∀ᵐ ω ∂pinnInitLaw,
      Tendsto (fun d₁ : ℕ ↦ ntkBoundaryTraceAvg (d₁ + 1) x_b ω) atTop
        (𝓝 (ntkBoundaryDeterministicLimit x_b))) ∧
    TendstoInMeasure pinnInitLaw
      (fun d₁ ω ↦ ntkBoundaryTraceAvg (d₁ + 1) x_b ω) atTop
      (fun _ ↦ ntkBoundaryDeterministicLimit x_b) ∧
    1 ≤ ntkBoundaryDeterministicLimit x_b := by
  obtain ⟨hsum_cont, hsum_int, hsum_eq⟩ := continuous_integrable_integral_sum
    neuronGaussianLaw Finset.univ (fun j ↦ ntkBoundaryNeuronSummand (x_b j))
    (fun j _ ↦ (ntkBoundaryNeuronSummand_cont_and_bound (x_b j)).1)
    (fun j _ ↦ by
      obtain ⟨hcj, hbj⟩ := ntkBoundaryNeuronSummand_cont_and_bound (x_b j)
      exact (integrable_of_le_domEnv hcj hbj).1)
  let g_tot : NeuronParam → ℝ :=
    fun p ↦ (N_b : ℝ)⁻¹ * ∑ j : Fin N_b, ntkBoundaryNeuronSummand (x_b j) p
  have hg_cont : Continuous g_tot := continuous_const.mul hsum_cont
  have hg_int : Integrable g_tot neuronGaussianLaw := hsum_int.const_mul _
  obtain ⟨hae_g, hprob_g⟩ := ae_and_tendstoInMeasure_empAvg hg_cont.measurable hg_int
  have hint_eq : ∫ p, g_tot p ∂neuronGaussianLaw = ntkBoundaryDeterministicLimit x_b := by
    dsimp only [g_tot, ntkBoundaryDeterministicLimit]
    rw [integral_const_mul, hsum_eq]
  have hfn_eq : ∀ d₁ : ℕ, ∀ ω : PINNInitSample,
      ((d₁ + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (d₁ + 1), g_tot (ω.2 k)) =
        ntkBoundaryTraceAvg (d₁ + 1) x_b ω := fun d₁ ω ↦ by
    have hd1 : ((d₁ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d₁)
    dsimp only [g_tot]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    unfold ntkBoundaryTraceAvg
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold ntkBoundaryNeuronSummand ntkBoundaryDiag
    have hsum1 : ∑ x ∈ Finset.range (d₁ + 1),
        (((ω.2 x).2.2 * cubicReLUDeriv (neuronPreact (ω.2 x) (x_b j)) * (x_b j) 0) ^ 2 +
          ((ω.2 x).2.2 * cubicReLUDeriv (neuronPreact (ω.2 x) (x_b j)) * (x_b j) 1) ^ 2 +
          cubicReLU (neuronPreact (ω.2 x) (x_b j)) ^ 2 +
          ((ω.2 x).2.2 * cubicReLUDeriv (neuronPreact (ω.2 x) (x_b j))) ^ 2 + 1) =
        (∑ x ∈ Finset.range (d₁ + 1),
            ((ω.2 x).2.2 * cubicReLUDeriv (neuronPreact (ω.2 x) (x_b j)) * (x_b j) 0) ^ 2) +
          (∑ x ∈ Finset.range (d₁ + 1),
            ((ω.2 x).2.2 * cubicReLUDeriv (neuronPreact (ω.2 x) (x_b j)) * (x_b j) 1) ^ 2) +
          (∑ x ∈ Finset.range (d₁ + 1),
            cubicReLU (neuronPreact (ω.2 x) (x_b j)) ^ 2) +
          (∑ x ∈ Finset.range (d₁ + 1),
            ((ω.2 x).2.2 * cubicReLUDeriv (neuronPreact (ω.2 x) (x_b j))) ^ 2) +
          ((d₁ + 1 : ℕ) : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
    rw [hsum1, mul_add, mul_add, mul_add, mul_add, inv_mul_cancel₀ hd1]
  rw [hint_eq] at hae_g hprob_g
  have hge_one : 1 ≤ ntkBoundaryDeterministicLimit x_b := by
    have hNb0 : (0 : ℝ) < N_b := Nat.cast_pos.mpr hNb
    rw [← hint_eq]
    have h1_le : ∀ p : NeuronParam, 1 ≤ g_tot p := fun p ↦ by
      dsimp only [g_tot]
      have hterm_ge : ∀ j ∈ (Finset.univ : Finset (Fin N_b)),
          (1 : ℝ) ≤ ntkBoundaryNeuronSummand (x_b j) p := fun j _ ↦ by
        unfold ntkBoundaryNeuronSummand
        linarith [sq_nonneg (p.2.2 * cubicReLUDeriv (neuronPreact p (x_b j)) * (x_b j) 0),
          sq_nonneg (p.2.2 * cubicReLUDeriv (neuronPreact p (x_b j)) * (x_b j) 1),
          sq_nonneg (cubicReLU (neuronPreact p (x_b j))),
          sq_nonneg (p.2.2 * cubicReLUDeriv (neuronPreact p (x_b j)))]
      have hsum_ge : (N_b : ℝ) ≤ ∑ j : Fin N_b, ntkBoundaryNeuronSummand (x_b j) p := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] using Finset.sum_le_sum hterm_ge
      rw [inv_mul_eq_div, one_le_div hNb0]
      exact hsum_ge
    calc (1 : ℝ) = ∫ _ : NeuronParam, (1 : ℝ) ∂neuronGaussianLaw := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ p, g_tot p ∂neuronGaussianLaw :=
          integral_mono (integrable_const 1) hg_int h1_le
  exact ⟨hae_g.mono fun ω hω ↦ hω.congr fun d₁ ↦ hfn_eq d₁ ω,
    hprob_g.congr_left fun d₁ ↦ ae_of_all _ fun ω ↦ hfn_eq d₁ ω, hge_one⟩

/-- Explicit $(N_x^2 + N_y^2 + 1)^3$ scaling bound for `ntkBoundaryDeterministicLimit` on
`scaledAugmentedBoundary` (`\eqref{eq:1}`, `main.tex:523-526`). -/
theorem ntkBoundaryDeterministicLimit_le_scaled {μ ℓ_x ℓ_y N_x N_y : ℝ}
    (hμ : 0 ≤ μ) (hℓx : 0 ≤ ℓ_x) (hℓy : 0 ≤ ℓ_y) (hNx : 0 ≤ N_x) (hNy : 0 ≤ N_y)
    {N_b : ℕ} (hNb : 0 < N_b)
    {x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)}
    (hxb : ∀ j, x_b j ∈ scaledAugmentedBoundary μ ℓ_x ℓ_y N_x N_y) :
    let M := max 1 (max ℓ_x (μ + ℓ_y))
    ntkBoundaryDeterministicLimit x_b ≤
      (287964 * M ^ 6) * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3 := by
  intro M
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_lx : ℓ_x ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ly : μ + ℓ_y ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hNb_pos : (0 : ℝ) < N_b := Nat.cast_pos.mpr hNb
  have hper_j : ∀ j : Fin N_b,
      ∫ p, ntkBoundaryNeuronSummand (x_b j) p ∂neuronGaussianLaw ≤
        (287964 * M ^ 6) * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3 := fun j ↦ by
    have hmem := scaledAugmentedBoundary_subset_restricted hℓx hℓy hNx hNy (hxb j)
    obtain ⟨hx_mem, hy_mem⟩ := mem_scaledRestrictedDomain_iff.mp hmem
    have hx_le : (x_b j) 0 ^ 2 ≤ M ^ 2 * N_x ^ 2 := by
      have h1 : (x_b j) 0 ≤ M * N_x :=
        hx_mem.2.trans (by nlinarith)
      nlinarith [hx_mem.1]
    have hy_le : (x_b j) 1 ^ 2 ≤ M ^ 2 * N_y ^ 2 := by
      have h0 : 0 ≤ (x_b j) 1 := (mul_nonneg hNy hμ).trans hy_mem.1
      have h1 : (x_b j) 1 ≤ M * N_y :=
        hy_mem.2.trans (by nlinarith)
      nlinarith
    have hQ_le : ((x_b j) 0 ^ 2 + (x_b j) 1 ^ 2 + 1) ≤ M ^ 2 * (N_x ^ 2 + N_y ^ 2 + 1) := by
      have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM_ge1
      nlinarith
    obtain ⟨hcj, hbj⟩ := ntkBoundaryNeuronSummand_cont_and_bound (x_b j)
    have hint_le := (integrable_of_le_domEnv hcj hbj).2
    have hpow3 : ((x_b j) 0 ^ 2 + (x_b j) 1 ^ 2 + 1) ^ 3 ≤
        M ^ 6 * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3 := by
      calc ((x_b j) 0 ^ 2 + (x_b j) 1 ^ 2 + 1) ^ 3
          ≤ (M ^ 2 * (N_x ^ 2 + N_y ^ 2 + 1)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hQ_le 3
        _ = M ^ 6 * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3 := by ring
    calc ∫ p, ntkBoundaryNeuronSummand (x_b j) p ∂neuronGaussianLaw
        ≤ 421 * (684 * ((x_b j) 0 ^ 2 + (x_b j) 1 ^ 2 + 1) ^ 3) := hint_le
      _ ≤ 421 * (684 * (M ^ 6 * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3)) := by
          gcongr
      _ = (287964 * M ^ 6) * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3 := by ring
  unfold ntkBoundaryDeterministicLimit
  rw [inv_mul_eq_div, div_le_iff₀ hNb_pos]
  calc ∑ j : Fin N_b, ∫ p, ntkBoundaryNeuronSummand (x_b j) p ∂neuronGaussianLaw
      ≤ ∑ _ : Fin N_b, (287964 * M ^ 6) * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3 :=
        Finset.sum_le_sum fun j _ ↦ hper_j j
    _ = ((287964 * M ^ 6) * (N_x ^ 2 + N_y ^ 2 + 1) ^ 3) * N_b := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### 5. Finite-Width Parameter Bridge and Exact Parameter-Gradient Linkage -/

/-- Unpack a finite-width parameter vector $\theta \in \mathbb{R}^{4 d_1 + 1}$ into a
`PINNInitSample` (`\eqref{eq:onelayer}`, `main.tex:435-439`). -/
def pinnOfParam (d₁ : ℕ) (θ : EuclideanSpace ℝ (Fin (4 * d₁ + 1))) : PINNInitSample :=
  (θ ⟨4 * d₁, by omega⟩, fun k ↦
    if hk : k < d₁ then
      ((θ ⟨4 * k, by omega⟩, θ ⟨4 * k + 1, by omega⟩),
        (θ ⟨4 * k + 2, by omega⟩, θ ⟨4 * k + 3, by omega⟩))
    else ((0, 0), (0, 0)))

/-- Pack the first $d_1$ neurons and output bias of `ω : PINNInitSample` into a finite-width
parameter vector $\theta \in \mathbb{R}^{4 d_1 + 1}$ (`\eqref{eq:onelayer}`,
`main.tex:435-439`). -/
noncomputable def pinnParamVec (d₁ : ℕ) (ω : PINNInitSample) :
    EuclideanSpace ℝ (Fin (4 * d₁ + 1)) :=
  WithLp.toLp 2 fun m : Fin (4 * d₁ + 1) ↦
    if m.1 = 4 * d₁ then ω.1
    else
      let k := m.1 / 4
      match m.1 % 4 with
      | 0 => (ω.2 k).1.1
      | 1 => (ω.2 k).1.2
      | 2 => (ω.2 k).2.1
      | _ => (ω.2 k).2.2

/-- Round-trip identity: unpacking `pinnParamVec d₁ ω` via `pinnOfParam d₁` recovers the output
bias and the first $d_1$ hidden neurons of `ω`. -/
theorem pinnOfParam_pinnParamVec_apply (d₁ : ℕ) (ω : PINNInitSample) :
    (pinnOfParam d₁ (pinnParamVec d₁ ω)).1 = ω.1 ∧
      ∀ k < d₁, (pinnOfParam d₁ (pinnParamVec d₁ ω)).2 k = ω.2 k := by
  refine ⟨by simp [pinnOfParam, pinnParamVec], fun k hk ↦ ?_⟩
  have hne : ∀ r < 4, 4 * k + r ≠ 4 * d₁ := fun r hr ↦ by omega
  have hdiv : ∀ r < 4, (4 * k + r) / 4 = k := fun r hr ↦ by omega
  simp [pinnOfParam, pinnParamVec, hk, hk.ne, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hdiv 1 (by omega), hdiv 2 (by omega), hdiv 3 (by omega)]

/-- Evaluating `oneLayerPINN d₁` at `pinnOfParam d₁ (pinnParamVec d₁ ω)` agrees with
`oneLayerPINN d₁ ω`. -/
theorem oneLayerPINN_pinnOfParam_pinnParamVec (d₁ : ℕ) (ω : PINNInitSample)
    (z : EuclideanSpace ℝ (Fin 2)) :
    oneLayerPINN d₁ (pinnOfParam d₁ (pinnParamVec d₁ ω)) z = oneLayerPINN d₁ ω z := by
  obtain ⟨h1, h2⟩ := pinnOfParam_pinnParamVec_apply d₁ ω
  unfold oneLayerPINN
  rw [h1]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h2 k (Finset.mem_range.mp hk)]

private lemma inner_euclid2_stateVec (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪stateVec a b, v⟫_ℝ = a * v 0 + b * v 1 := by
  conv_lhs => rw [← stateVec_eta v]
  exact inner_stateVec a b (v 0) (v 1)

/-- Exact spatial gradient of `oneLayerPINN d₁ ω` at $z \in \mathbb{R}^2$. -/
theorem hasGradientAt_oneLayerPINN (d₁ : ℕ) (ω : PINNInitSample)
    (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (oneLayerPINN d₁ ω)
      (stateVec
        ((Real.sqrt d₁)⁻¹ * ∑ k ∈ Finset.range d₁,
          (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z))
        ((Real.sqrt d₁)⁻¹ * ∑ k ∈ Finset.range d₁,
          (ω.2 k).2.2 * (ω.2 k).1.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z))) z := by
  have hterm : ∀ k ∈ Finset.range d₁,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
          (ω.2 k).2.2 * cubicReLU (neuronPreact (ω.2 k) w))
        (((ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (stateVec (ω.2 k).1.1 (ω.2 k).1.2)) z := fun k _ ↦ by
    let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (stateVec (ω.2 k).1.1 (ω.2 k).1.2)
    have hpre : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ neuronPreact (ω.2 k) w) D z := by
      have heq : (fun w ↦ neuronPreact (ω.2 k) w) = fun w ↦ D w + (ω.2 k).2.1 := by
        ext w; rw [neuronPreact_def, InnerProductSpace.toDual_apply_apply, inner_euclid2_stateVec]
      rw [heq]; exact D.hasFDerivAt.add_const _
    refine (((hasDerivAt_cubicReLU (neuronPreact (ω.2 k) z)).comp_hasFDerivAt z hpre).const_mul
      (ω.2 k).2.2).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hsum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∑ k ∈ Finset.range d₁, (ω.2 k).2.2 * cubicReLU (neuronPreact (ω.2 k) w))
      (∑ k ∈ Finset.range d₁,
        ((ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (stateVec (ω.2 k).1.1 (ω.2 k).1.2)) z := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum hterm
  refine ((hsum.const_mul (Real.sqrt d₁)⁻¹).add_const ω.1).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, inner_euclid2_stateVec,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact first spatial partial derivative $\partial_x u(z; \omega)$ of `oneLayerPINN d₁ ω`. -/
theorem gradient_oneLayerPINN_zero (d₁ : ℕ) (ω : PINNInitSample)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ (oneLayerPINN d₁ ω) z 0 =
      (Real.sqrt d₁)⁻¹ * ∑ k ∈ Finset.range d₁,
        (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z) := by
  rw [(hasGradientAt_oneLayerPINN d₁ ω z).gradient, stateVec_zero]

/-- Exact second spatial partial derivative $\partial_y u(z; \omega)$ of `oneLayerPINN d₁ ω`. -/
theorem gradient_oneLayerPINN_one (d₁ : ℕ) (ω : PINNInitSample)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ (oneLayerPINN d₁ ω) z 1 =
      (Real.sqrt d₁)⁻¹ * ∑ k ∈ Finset.range d₁,
        (ω.2 k).2.2 * (ω.2 k).1.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z) := by
  rw [(hasGradientAt_oneLayerPINN d₁ ω z).gradient, stateVec_one]

private noncomputable def eProj {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma eProj_apply {n : ℕ} (i : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    eProj i θ = θ i := rfl

private lemma eProj_single {n : ℕ} (i j : Fin n) :
    eProj i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  simp [eProj, EuclideanSpace.proj]

/-- Continuity of the spatial partial derivative $\theta \mapsto \partial_x u(z; \theta)$ on
parameter space $\mathbb{R}^{4 d_1 + 1}$. -/
theorem continuous_oneLayerPINN_grad_zero (d₁ : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) ↦
      ∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0) := by
  let g : ℕ → EuclideanSpace ℝ (Fin (4 * d₁ + 1)) → ℝ := fun k θ ↦
    if hk : k < d₁ then
      θ ⟨4 * k + 3, by omega⟩ * θ ⟨4 * k, by omega⟩ *
        cubicReLUDeriv (θ ⟨4 * k, by omega⟩ * z 0 +
          θ ⟨4 * k + 1, by omega⟩ * z 1 + θ ⟨4 * k + 2, by omega⟩)
    else 0
  have heq : (fun θ : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) ↦
      ∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0) =
      fun θ ↦ (Real.sqrt d₁)⁻¹ * ∑ k ∈ Finset.range d₁, g k θ := by
    ext θ; rw [gradient_oneLayerPINN_zero]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ by
      simp [g, pinnOfParam, neuronPreact_def, Finset.mem_range.mp hk]
  have hcg : ∀ k ∈ Finset.range d₁, Continuous (g k) := fun k hk ↦ by
    have hk' : k < d₁ := Finset.mem_range.mp hk
    have hgk : g k = fun θ ↦ θ ⟨4 * k + 3, by omega⟩ * θ ⟨4 * k, by omega⟩ *
        cubicReLUDeriv (θ ⟨4 * k, by omega⟩ * z 0 +
          θ ⟨4 * k + 1, by omega⟩ * z 1 + θ ⟨4 * k + 2, by omega⟩) := by
      ext θ; simp [g, hk']
    rw [hgk]
    have hc : ∀ i : Fin (4 * d₁ + 1),
        Continuous (fun θ : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) ↦ θ i) :=
      fun i ↦ (eProj i).continuous
    exact ((hc _).mul (hc _)).mul (continuous_cubicReLU_and_derivs.2.1.comp
      ((((hc _).mul continuous_const).add ((hc _).mul continuous_const)).add (hc _)))
  have hsum_cont : ∀ s : Finset ℕ, (∀ k ∈ s, Continuous (g k)) →
      Continuous (fun θ ↦ ∑ k ∈ s, g k θ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [continuous_const]
    | insert a t hat ih =>
      intro hc
      have heq_ins : (fun θ ↦ ∑ k ∈ insert a t, g k θ) = fun θ ↦ g a θ + ∑ k ∈ t, g k θ := by
        ext θ; exact Finset.sum_insert hat
      rw [heq_ins]
      exact (hc a (Finset.mem_insert_self a t)).add
        (ih fun k hk ↦ hc k (Finset.mem_insert_of_mem hk))
  rw [heq]
  exact continuous_const.mul (hsum_cont _ hcg)

private lemma sum_fin_four_mul_add_one_eq (d₁ : ℕ) (F : Fin (4 * d₁ + 1) → ℝ)
    (H : ℕ → ℝ) (C : ℝ)
    (hH : ∀ k (hk : k < d₁),
      F ⟨4 * k, by omega⟩ + F ⟨4 * k + 1, by omega⟩ +
        F ⟨4 * k + 2, by omega⟩ + F ⟨4 * k + 3, by omega⟩ = H k)
    (hC : F ⟨4 * d₁, by omega⟩ = C) :
    ∑ m : Fin (4 * d₁ + 1), F m = (∑ k ∈ Finset.range d₁, H k) + C := by
  let G : ℕ → ℝ := fun i ↦ if h : i < 4 * d₁ + 1 then F ⟨i, h⟩ else 0
  have h4 : ∀ n, ∑ i ∈ Finset.range (4 * n), G i =
      ∑ k ∈ Finset.range n, (G (4 * k) + G (4 * k + 1) + G (4 * k + 2) + G (4 * k + 3)) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have heq : 4 * (m + 1) = (((4 * m + 1) + 1) + 1) + 1 := by omega
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, show 4 * m + 1 + 1 = 4 * m + 2 by omega,
        show 4 * m + 1 + 1 + 1 = 4 * m + 3 by omega, ih, Finset.sum_range_succ]; ring
  have hfin : ∑ m : Fin (4 * d₁ + 1), F m = ∑ i ∈ Finset.range (4 * d₁ + 1), G i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [G]; rw [dite_eq_left m.2]
  rw [hfin, Finset.sum_range_succ, h4]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < d₁ := Finset.mem_range.mp hk
    have ha : 4 * k < 4 * d₁ + 1 := by omega
    have hb : 4 * k + 1 < 4 * d₁ + 1 := by omega
    have hc : 4 * k + 2 < 4 * d₁ + 1 := by omega
    have hd : 4 * k + 3 < 4 * d₁ + 1 := by omega
    dsimp only [G]
    rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd]
    exact hH k hk'
  · have hlast : 4 * d₁ < 4 * d₁ + 1 := by omega
    dsimp only [G]
    rw [dite_eq_left hlast]
    exact hC

private lemma inner_gradient_self_of_pinnSum {d₁ : ℕ}
    {g : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin (4 * d₁ + 1))}
    {F : ℕ → EuclideanSpace ℝ (Fin (4 * d₁ + 1)) → ℝ}
    (d0 d1 d2 d3 : ℕ → ℝ) (cb : ℝ)
    (hg_eq : g = fun θ ↦ (Real.sqrt d₁)⁻¹ * (∑ k ∈ Finset.range d₁, F k θ) +
      cb * θ ⟨4 * d₁, by omega⟩)
    (hF : ∀ k (hk : k < d₁), HasFDerivAt (F k)
      (d0 k • eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ +
        d1 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ +
        d2 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 2, by omega⟩ +
        d3 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 3, by omega⟩) θ₀) :
    ⟪∇ g θ₀, ∇ g θ₀⟫_ℝ =
      (d₁ : ℝ)⁻¹ * (∑ k ∈ Finset.range d₁, (d0 k ^ 2 + d1 k ^ 2 + d2 k ^ 2 + d3 k ^ 2)) +
        cb ^ 2 := by
  let L0 : ℕ → EuclideanSpace ℝ (Fin (4 * d₁ + 1)) →L[ℝ] ℝ := fun k ↦
    if hk : k < d₁ then
      d0 k • eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ +
        d1 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ +
        d2 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 2, by omega⟩ +
        d3 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 3, by omega⟩
    else 0
  let L : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) →L[ℝ] ℝ :=
    (Real.sqrt d₁)⁻¹ • (∑ k ∈ Finset.range d₁, L0 k) +
      cb • eProj (n := 4 * d₁ + 1) ⟨4 * d₁, by omega⟩
  have hsum : HasFDerivAt (fun θ ↦ ∑ k ∈ Finset.range d₁, F k θ)
      (∑ k ∈ Finset.range d₁, L0 k) θ₀ := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun k hk ↦ by
      have hk' : k < d₁ := Finset.mem_range.mp hk
      have hLk : L0 k = d0 k • eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ +
          d1 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ +
          d2 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 2, by omega⟩ +
          d3 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 3, by omega⟩ := by simp [L0, hk']
      rw [hLk]; exact hF k hk'
  have hfull : HasFDerivAt g L θ₀ := by
    rw [hg_eq]
    exact (hsum.const_mul (Real.sqrt d₁)⁻¹).add
      ((eProj (n := 4 * d₁ + 1) ⟨4 * d₁, by omega⟩).hasFDerivAt.const_mul cb)
  have hmk : ∀ {a b : ℕ} {ha hb : _}, a ≠ b →
      (⟨a, ha⟩ : Fin (4 * d₁ + 1)) ≠ ⟨b, hb⟩ := fun h heq ↦ h (congrArg Fin.val heq)
  have hL0_zero : ∀ j (hj : j < d₁) (m : Fin (4 * d₁ + 1)),
      4 * j ≠ m.1 → 4 * j + 1 ≠ m.1 → 4 * j + 2 ≠ m.1 → 4 * j + 3 ≠ m.1 →
      L0 j (EuclideanSpace.single m 1) = 0 := fun j hj m h0 h1 h2 h3 ↦ by
    have hL0j : L0 j = d0 j • eProj (n := 4 * d₁ + 1) ⟨4 * j, by omega⟩ +
        d1 j • eProj (n := 4 * d₁ + 1) ⟨4 * j + 1, by omega⟩ +
        d2 j • eProj (n := 4 * d₁ + 1) ⟨4 * j + 2, by omega⟩ +
        d3 j • eProj (n := 4 * d₁ + 1) ⟨4 * j + 3, by omega⟩ := by simp [L0, hj]
    rw [hL0j]
    simp only [add_apply, smul_apply, smul_eq_mul, eProj_single, Fin.ext_iff,
      h0, h1, h2, h3, ↓reduceIte, mul_zero, add_zero]
  have hL_neu : ∀ k (hk : k < d₁) (r : ℕ) (hr : r < 4),
      L (EuclideanSpace.single ⟨4 * k + r, by omega⟩ 1) =
        (Real.sqrt d₁)⁻¹ *
          (match r with | 0 => d0 k | 1 => d1 k | 2 => d2 k | _ => d3 k) := fun k hk r hr ↦ by
    have hlast : (⟨4 * d₁, by omega⟩ : Fin (4 * d₁ + 1)) ≠ ⟨4 * k + r, by omega⟩ :=
      hmk (by omega)
    simp only [L, add_apply, smul_apply, sum_apply, smul_eq_mul, eProj_single,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlast, mul_zero, add_zero]
    congr 1
    rw [Finset.sum_eq_single k]
    · have hL0k : L0 k = d0 k • eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ +
          d1 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ +
          d2 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 2, by omega⟩ +
          d3 k • eProj (n := 4 * d₁ + 1) ⟨4 * k + 3, by omega⟩ := by simp [L0, hk]
      rw [hL0k]
      simp only [add_apply, smul_apply, smul_eq_mul, eProj_single]
      interval_cases r <;> simp [Fin.ext_iff]
    · intro j hj hjk
      exact hL0_zero j (Finset.mem_range.mp hj) ⟨4 * k + r, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
  have hL_bias : L (EuclideanSpace.single ⟨4 * d₁, by omega⟩ 1) = cb := by
    simp only [L, add_apply, smul_apply, sum_apply, smul_eq_mul, eProj_single, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_zero fun j hj ↦ hL0_zero j (Finset.mem_range.mp hj) ⟨4 * d₁, by omega⟩
      (by have := Finset.mem_range.mp hj; dsimp; omega)
      (by have := Finset.mem_range.mp hj; dsimp; omega)
      (by have := Finset.mem_range.mp hj; dsimp; omega)
      (by have := Finset.mem_range.mp hj; dsimp; omega), mul_zero, zero_add]
  have hsq : ⟪∇ g θ₀, ∇ g θ₀⟫_ℝ = ∑ m : Fin (4 * d₁ + 1), (L (EuclideanSpace.single m 1)) ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcm : (∇ g θ₀) m = L (EuclideanSpace.single m 1) := by
      have hi : ⟪∇ g θ₀, EuclideanSpace.single m (1 : ℝ)⟫_ℝ = (∇ g θ₀) m := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [← hi, gradient, InnerProductSpace.toDual_symm_apply, hfull.fderiv]
    rw [RCLike.inner_apply, conj_trivial, hcm, sq]
  rw [hsq, sum_fin_four_mul_add_one_eq d₁ _
    (fun k ↦ (d₁ : ℝ)⁻¹ * (d0 k ^ 2 + d1 k ^ 2 + d2 k ^ 2 + d3 k ^ 2)) (cb ^ 2)
    (fun k hk ↦ by
      have h0 : L (EuclideanSpace.single ⟨4 * k, by omega⟩ 1) = (Real.sqrt d₁)⁻¹ * d0 k := by
        simpa using hL_neu k hk 0 (by omega)
      have h1 : L (EuclideanSpace.single ⟨4 * k + 1, by omega⟩ 1) = (Real.sqrt d₁)⁻¹ * d1 k := by
        simpa using hL_neu k hk 1 (by omega)
      have h2 : L (EuclideanSpace.single ⟨4 * k + 2, by omega⟩ 1) = (Real.sqrt d₁)⁻¹ * d2 k := by
        simpa using hL_neu k hk 2 (by omega)
      have h3 : L (EuclideanSpace.single ⟨4 * k + 3, by omega⟩ 1) = (Real.sqrt d₁)⁻¹ * d3 k := by
        exact hL_neu k hk 3 (by omega)
      rw [h0, h1, h2, h3]
      have hinv : ((Real.sqrt (d₁ : ℝ))⁻¹) ^ 2 = (d₁ : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d₁)]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hinv]; ring)
    (by rw [hL_bias]), ← Finset.mul_sum]

private lemma hasFDerivAt_pinnCoords {d₁ : ℕ} (z : EuclideanSpace ℝ (Fin 2))
    (θ₀ : EuclideanSpace ℝ (Fin (4 * d₁ + 1))) {k : ℕ} (hk : k < d₁) :
    HasFDerivAt (fun θ ↦ ((pinnOfParam d₁ θ).2 k).1.1)
      (eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩) θ₀ ∧
    HasFDerivAt (fun θ ↦ ((pinnOfParam d₁ θ).2 k).1.2)
      (eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩) θ₀ ∧
    HasFDerivAt (fun θ ↦ ((pinnOfParam d₁ θ).2 k).2.2)
      (eProj (n := 4 * d₁ + 1) ⟨4 * k + 3, by omega⟩) θ₀ ∧
    HasFDerivAt (fun θ ↦ neuronPreact ((pinnOfParam d₁ θ).2 k) z)
      (z 0 • eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ +
        z 1 • eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ +
        eProj (n := 4 * d₁ + 1) ⟨4 * k + 2, by omega⟩) θ₀ := by
  have h11 : (fun θ ↦ ((pinnOfParam d₁ θ).2 k).1.1) =
      fun θ ↦ eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ θ := by
    ext θ; simp [pinnOfParam, hk, eProj_apply]
  have h12 : (fun θ ↦ ((pinnOfParam d₁ θ).2 k).1.2) =
      fun θ ↦ eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ θ := by
    ext θ; simp [pinnOfParam, hk, eProj_apply]
  have h22 : (fun θ ↦ ((pinnOfParam d₁ θ).2 k).2.2) =
      fun θ ↦ eProj (n := 4 * d₁ + 1) ⟨4 * k + 3, by omega⟩ θ := by
    ext θ; simp [pinnOfParam, hk, eProj_apply]
  have hpre : (fun θ ↦ neuronPreact ((pinnOfParam d₁ θ).2 k) z) =
      fun θ ↦ z 0 * eProj (n := 4 * d₁ + 1) ⟨4 * k, by omega⟩ θ +
        z 1 * eProj (n := 4 * d₁ + 1) ⟨4 * k + 1, by omega⟩ θ +
        eProj (n := 4 * d₁ + 1) ⟨4 * k + 2, by omega⟩ θ := by
    ext θ; simp [pinnOfParam, hk, neuronPreact_def, eProj_apply]; ring
  rw [h11, h12, h22, hpre]
  exact ⟨(eProj _).hasFDerivAt, (eProj _).hasFDerivAt, (eProj _).hasFDerivAt,
    (((eProj _).hasFDerivAt.const_mul (z 0)).add
      ((eProj _).hasFDerivAt.const_mul (z 1))).add (eProj _).hasFDerivAt⟩

/-- Exact linkage between the abstract boundary NTK diagonal block `ntkBlockUU` of `oneLayerPINN`
at parameter vector `pinnParamVec d₁ ω` and the explicit finite-width formula `ntkBoundaryDiag`
(`\eqref{eq:kernel-decomposition}`, `main.tex:481-486`). -/
theorem ntkBlockUU_oneLayerPINN_eq_ntkBoundaryDiag (d₁ N_b : ℕ)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) (j : Fin N_b) :
    ntkBlockUU (fun z θ ↦ oneLayerPINN d₁ (pinnOfParam d₁ θ) z) x_b
      (pinnParamVec d₁ ω) j j = ntkBoundaryDiag d₁ (x_b j) ω := by
  set z : EuclideanSpace ℝ (Fin 2) := x_b j
  set θ₀ : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) := pinnParamVec d₁ ω
  obtain ⟨_, hneu⟩ := pinnOfParam_pinnParamVec_apply d₁ ω
  unfold ntkBlockUU
  rw [inner_gradient_self_of_pinnSum
    (fun k ↦ (ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z) * z 0)
    (fun k ↦ (ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z) * z 1)
    (fun k ↦ (ω.2 k).2.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z))
    (fun k ↦ cubicReLU (neuronPreact (ω.2 k) z)) 1
    (F := fun k θ ↦
      ((pinnOfParam d₁ θ).2 k).2.2 * cubicReLU (neuronPreact ((pinnOfParam d₁ θ).2 k) z))
    (by ext θ; dsimp only [z]; simp [oneLayerPINN, pinnOfParam])
    (fun k hk ↦ by
      obtain ⟨_, _, hw2, hpre⟩ := hasFDerivAt_pinnCoords z θ₀ hk
      have hact := (hasDerivAt_cubicReLU
        (neuronPreact ((pinnOfParam d₁ θ₀).2 k) z)).comp_hasFDerivAt θ₀ hpre
      refine (hw2.mul hact).congr_fderiv ?_
      ext v
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
      dsimp only [θ₀]
      rw [hneu k hk]
      ring)]
  unfold ntkBoundaryDiag
  simp only [Finset.sum_add_distrib, mul_add, one_pow]
  ring

/-- Exact parameter-gradient squared norm of a linear first-order PDE residual
$a\,\partial_x u(z; \theta) + b\,\partial_y u(z; \theta)$ for `oneLayerPINN d₁` evaluated at
`pinnParamVec d₁ ω` (`main.tex:540-582`). -/
theorem inner_gradient_oneLayerPINN_linearPDE (a b : ℝ) (d₁ : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) (ω : PINNInitSample) :
    let f : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) → ℝ :=
      fun θ ↦ a * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 0) +
        b * (∇ (oneLayerPINN d₁ (pinnOfParam d₁ θ)) z 1)
    ⟪∇ f (pinnParamVec d₁ ω), ∇ f (pinnParamVec d₁ ω)⟫_ℝ =
      (d₁ : ℝ)⁻¹ * ∑ k ∈ Finset.range d₁,
        ((a * (ω.2 k).2.2 * ((ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0 +
              cubicReLUDeriv (neuronPreact (ω.2 k) z)) +
            b * (ω.2 k).2.2 * (ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0) ^
              2 +
          (a * (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
            b * (ω.2 k).2.2 * ((ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
              cubicReLUDeriv (neuronPreact (ω.2 k) z))) ^ 2 +
          (a * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z) +
            b * (ω.2 k).1.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z)) ^ 2 +
          (a * (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) +
            b * (ω.2 k).2.2 * (ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z)) ^ 2) :=
  by
  intro f
  set θ₀ : EuclideanSpace ℝ (Fin (4 * d₁ + 1)) := pinnParamVec d₁ ω
  obtain ⟨_, hneu⟩ := pinnOfParam_pinnParamVec_apply d₁ ω
  have hf_eq : f = fun θ ↦ (Real.sqrt d₁)⁻¹ * (∑ k ∈ Finset.range d₁,
      ((pinnOfParam d₁ θ).2 k).2.2 *
        (a * ((pinnOfParam d₁ θ).2 k).1.1 + b * ((pinnOfParam d₁ θ).2 k).1.2) *
        cubicReLUDeriv (neuronPreact ((pinnOfParam d₁ θ).2 k) z)) +
      0 * θ ⟨4 * d₁, by omega⟩ := by
    ext θ
    dsimp only [f]
    rw [gradient_oneLayerPINN_zero, gradient_oneLayerPINN_one, zero_mul, add_zero,
      ← mul_assoc, mul_comm a, mul_assoc, ← mul_assoc b, mul_comm b, mul_assoc,
      ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [inner_gradient_self_of_pinnSum
    (fun k ↦ a * (ω.2 k).2.2 * ((ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0 +
        cubicReLUDeriv (neuronPreact (ω.2 k) z)) +
      b * (ω.2 k).2.2 * (ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 0)
    (fun k ↦ a * (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
      b * (ω.2 k).2.2 * ((ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) * z 1 +
        cubicReLUDeriv (neuronPreact (ω.2 k) z)))
    (fun k ↦ a * (ω.2 k).2.2 * (ω.2 k).1.1 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z) +
      b * (ω.2 k).2.2 * (ω.2 k).1.2 * cubicReLUSecondDeriv (neuronPreact (ω.2 k) z))
    (fun k ↦ a * (ω.2 k).1.1 * cubicReLUDeriv (neuronPreact (ω.2 k) z) +
      b * (ω.2 k).1.2 * cubicReLUDeriv (neuronPreact (ω.2 k) z)) 0 hf_eq
    (fun k hk ↦ by
      obtain ⟨hw11, hw12, hw2, hpre⟩ := hasFDerivAt_pinnCoords z θ₀ hk
      have hcoeff := hw2.mul ((hw11.const_mul a).add (hw12.const_mul b))
      have hact := (hasDerivAt_cubicReLUDeriv
        (neuronPreact ((pinnOfParam d₁ θ₀).2 k) z)).comp_hasFDerivAt θ₀ hpre
      refine (hcoeff.mul hact).congr_fderiv ?_
      ext v
      simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, add_apply, smul_apply,
        smul_eq_mul]
      dsimp only [θ₀]
      rw [hneu k hk]
      ring)]
  rw [zero_pow (by norm_num), add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end

end Papers.arxiv_2502_19890
