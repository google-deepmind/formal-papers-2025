module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_18412.MomentSystem
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Characteristic Diagonalization and Strang Splitting

This module formalizes the spectral diagonalization of the symmetric convection matrix $A_N$,
the decoupled forward and adjoint characteristic transport PDEs (`eq:0610`, `main_v1.tex:760-776`,
`main_v1.tex:796`), the continuous-space and periodic-grid linear-interpolated semi-Lagrangian
characteristic transport and source substeps, the symmetric forward and backward adjoint Strang
splitting schemes with total-mass conservation and discrete periodic $\ell^2_{\Delta x}$
non-expansiveness (`main_v1.tex:780-796`), and the exact CFL time-step condition
(`main_v1.tex:857`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_18412.convectionEigVecs`,
  `Papers.arxiv_2508_18412.convectionEigVals`,
  `Papers.arxiv_2508_18412.convectionMatrix_eq_spectral`: orthogonal spectral diagonalization of
  the symmetric convection matrix $A_N$ (`main_v1.tex:763`).
- `Papers.arxiv_2508_18412.charVar`,
  `Papers.arxiv_2508_18412.characteristic_transport_pde`,
  `Papers.arxiv_2508_18412.characteristic_adjoint_pde`: characteristic variables
  $\mathbf{w} = R^\top \mathbf{m}$ and decoupled forward and adjoint transport equations
  (`eq:0610`, `main_v1.tex:767-776, 796`).
- `Papers.arxiv_2508_18412.charTransportStep`,
  `Papers.arxiv_2508_18412.momentSourceStep`,
  `Papers.arxiv_2508_18412.momentStrangSplitStep`,
  `Papers.arxiv_2508_18412.momentStrangSplitStep_preserves_total_mass`: continuous-space
  semi-Lagrangian Strang splitting step, `strangSplitStep` bridge, and mass conservation
  (`main_v1.tex:780-795`).
- `Papers.arxiv_2508_18412.charTransportGridStep`,
  `Papers.arxiv_2508_18412.charTransportGridStep_char_l2_nonexpansive`,
  `Papers.arxiv_2508_18412.charTransportGridStep_l2_nonexpansive`,
  `Papers.arxiv_2508_18412.charTransportGridStep_const`,
  `Papers.arxiv_2508_18412.momentSourceGridStep`,
  `Papers.arxiv_2508_18412.momentStrangSplitGridStep`: periodic uniform-grid linear-interpolated
  semi-Lagrangian characteristic transport, discrete $\ell^2_{\Delta x}$ stability, constant
  preservation, and nodal Strang splitting (`main_v1.tex:780-796`).
- `Papers.arxiv_2508_18412.adjointCharTransportStep`,
  `Papers.arxiv_2508_18412.adjointSourceStep`,
  `Papers.arxiv_2508_18412.adjointStrangSplitStep`,
  `Papers.arxiv_2508_18412.adjointStrangSplitStep_eq_strangSplitStep`: backward adjoint
  semi-Lagrangian Strang splitting step and `strangSplitStep` bridge (`main_v1.tex:796`).
- `Papers.arxiv_2508_18412.cflMaxWaveSpeed`,
  `Papers.arxiv_2508_18412.cflConditionExact`: exact semi-Lagrangian CFL time-step condition
  $\max_{0 \le k \le N} |\lambda_k| \Delta t / \Delta x = C$ (`main_v1.tex:857`).
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Matrix Finset

/-- Orthogonal eigenvector matrix $R \in \mathbb{R}^{(N+1)\times(N+1)}$ diagonalizing the symmetric
convection matrix $A_N$ (`main_v1.tex:763`). -/
noncomputable def convectionEigVecs (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  ((convectionMatrix_isHermitian N).eigenvectorUnitary :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)

theorem convectionEigVecs_def (N : ℕ) :
    convectionEigVecs N =
      ((convectionMatrix_isHermitian N).eigenvectorUnitary :
        Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
  by unfold convectionEigVecs; rfl

/-- Real eigenvalues $\lambda_0, \dots, \lambda_N$ of the symmetric convection matrix $A_N$
(`main_v1.tex:763`). -/
noncomputable def convectionEigVals (N : ℕ) : Fin (N + 1) → ℝ :=
  (convectionMatrix_isHermitian N).eigenvalues

theorem convectionEigVals_def (N : ℕ) :
    convectionEigVals N = (convectionMatrix_isHermitian N).eigenvalues :=
  by unfold convectionEigVals; rfl

theorem convectionEigVecs_transpose_mul_self (N : ℕ) :
    (convectionEigVecs N)ᵀ * convectionEigVecs N = 1 := by
  rw [convectionEigVecs_def]
  have hstar : ((convectionMatrix_isHermitian N).eigenvectorUnitary :
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ᵀ =
      (star (convectionMatrix_isHermitian N).eigenvectorUnitary :
        Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  rw [hstar, Unitary.coe_star_mul_self]

theorem convectionEigVecs_mul_transpose_self (N : ℕ) :
    convectionEigVecs N * (convectionEigVecs N)ᵀ = 1 := by
  rw [convectionEigVecs_def]
  have hstar : ((convectionMatrix_isHermitian N).eigenvectorUnitary :
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)ᵀ =
      (star (convectionMatrix_isHermitian N).eigenvectorUnitary :
        Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  rw [hstar, ← Unitary.coe_star, Unitary.coe_mul_star_self]

theorem convectionMatrix_eq_spectral (N : ℕ) :
    convectionMatrix N =
      convectionEigVecs N * Matrix.diagonal (convectionEigVals N) * (convectionEigVecs N)ᵀ := by
  have hspec := (convectionMatrix_isHermitian N).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa only [convectionEigVecs_def, convectionEigVals_def, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hspec

theorem convectionEigVecs_transpose_mul_convectionMatrix (N : ℕ) :
    (convectionEigVecs N)ᵀ * convectionMatrix N =
      Matrix.diagonal (convectionEigVals N) * (convectionEigVecs N)ᵀ := by
  rw [convectionMatrix_eq_spectral N, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    convectionEigVecs_transpose_mul_self N, Matrix.one_mul]

/-- Characteristic moment variables $\mathbf{w} = R^\top \mathbf{m}$ (`main_v1.tex:767`). -/
noncomputable def charVar (N : ℕ) (m : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (convectionEigVecs N)ᵀ *ᵥ m

theorem charVar_def (N : ℕ) (m : Fin (N + 1) → ℝ) :
    charVar N m = (convectionEigVecs N)ᵀ *ᵥ m :=
  by unfold charVar; rfl

@[simp]
theorem convectionEigVecs_mulVec_charVar (N : ℕ) (m : Fin (N + 1) → ℝ) :
    convectionEigVecs N *ᵥ charVar N m = m := by
  rw [charVar_def, Matrix.mulVec_mulVec, convectionEigVecs_mul_transpose_self, Matrix.one_mulVec]

@[simp]
theorem charVar_mulVec_convectionEigVecs (N : ℕ) (w : Fin (N + 1) → ℝ) :
    charVar N (convectionEigVecs N *ᵥ w) = w := by
  rw [charVar_def, Matrix.mulVec_mulVec, convectionEigVecs_transpose_mul_self, Matrix.one_mulVec]

/-- Decoupled characteristic transport PDEs (`eq:0610`, `main_v1.tex:771-776`):
$\partial_t w_k + \lambda_k \partial_x w_k = (R^\top \mathbf{F})_k$ for $k = 0, \dots, N$. -/
theorem characteristic_transport_pde (N : ℕ) {m F : ℝ → ℝ → Fin (N + 1) → ℝ} {x t : ℝ}
    (ht : ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun s ↦ m x s i) t)
    (hx : ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun y ↦ m y t i) x)
    (hpde :
      (fun i : Fin (N + 1) ↦ deriv (fun s ↦ m x s i) t) +
        convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x) =
      F x t)
    (k : Fin (N + 1)) :
    deriv (fun s ↦ charVar N (m x s) k) t +
      convectionEigVals N k * deriv (fun y ↦ charVar N (m y t) k) x =
    ((convectionEigVecs N)ᵀ *ᵥ F x t) k := by
  have hdt : deriv (fun s ↦ charVar N (m x s) k) t =
      ((convectionEigVecs N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun s ↦ m x s i) t)) k := by
    have hd : HasDerivAt (fun s ↦ charVar N (m x s) k)
        (∑ i : Fin (N + 1), (convectionEigVecs N)ᵀ k i * deriv (fun s ↦ m x s i) t) t := by
      simp_rw [charVar_def, Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun i _ ↦ (ht i).hasDerivAt.const_mul _
    simpa [Matrix.mulVec, dotProduct] using hd.deriv
  have hdx : deriv (fun y ↦ charVar N (m y t) k) x =
      ((convectionEigVecs N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x)) k := by
    have hd : HasDerivAt (fun y ↦ charVar N (m y t) k)
        (∑ i : Fin (N + 1), (convectionEigVecs N)ᵀ k i * deriv (fun y ↦ m y t i) x) x := by
      simp_rw [charVar_def, Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun i _ ↦ (hx i).hasDerivAt.const_mul _
    simpa [Matrix.mulVec, dotProduct] using hd.deriv
  have hdiag :
      convectionEigVals N k *
          ((convectionEigVecs N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x)) k =
        ((convectionEigVecs N)ᵀ *ᵥ
          (convectionMatrix N *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ m y t i) x))) k := by
    rw [Matrix.mulVec_mulVec, convectionEigVecs_transpose_mul_convectionMatrix,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rw [hdt, hdx, hdiag, ← Pi.add_apply, ← Matrix.mulVec_add, hpde]

/-- Characteristic diagonalization of the continuous adjoint PDE (`main_v1.tex:796`): since
$A_N^\top = A_N$, if $\lambda$ solves
$\partial_t \lambda + A_N^\top \partial_x \lambda = -(E_N + H) D_N^\top \lambda$, then the
characteristic adjoint variable $\widetilde{\mathbf{w}} = R^\top \lambda$ satisfies
$\partial_t (R^\top \lambda)_k + \lambda_k \partial_x (R^\top \lambda)_k
= -(E_N + H) (R^\top D_N^\top \lambda)_k$. -/
theorem characteristic_adjoint_pde (N : ℕ) {lam : ℝ → ℝ → Fin (N + 1) → ℝ}
    {E H : ℝ → ℝ → ℝ} {x t : ℝ}
    (ht : ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun s ↦ lam x s i) t)
    (hx : ∀ i : Fin (N + 1), DifferentiableAt ℝ (fun y ↦ lam y t i) x)
    (hadj :
      (fun i : Fin (N + 1) ↦ deriv (fun s ↦ lam x s i) t) +
        (convectionMatrix N)ᵀ *ᵥ (fun i : Fin (N + 1) ↦ deriv (fun y ↦ lam y t i) x) =
      -(E x t + H x t) • ((sourceMatrix N)ᵀ *ᵥ lam x t))
    (k : Fin (N + 1)) :
    deriv (fun s ↦ charVar N (lam x s) k) t +
      convectionEigVals N k * deriv (fun y ↦ charVar N (lam y t) k) x =
    -(E x t + H x t) * ((convectionEigVecs N)ᵀ *ᵥ ((sourceMatrix N)ᵀ *ᵥ lam x t)) k := by
  rw [convectionMatrix_transpose N] at hadj
  have h := characteristic_transport_pde N
    (F := fun y s ↦ -(E y s + H y s) • ((sourceMatrix N)ᵀ *ᵥ lam y s)) ht hx hadj k
  simpa [Matrix.mulVec_smul, smul_eq_mul, neg_mul] using h

/-- Exact semi-Lagrangian characteristic transport step of step size `τ` (`main_v1.tex:781, 793`):
$w_k^{\mathrm{next}}(x) = w_k(x - \tau \lambda_k)$,
$\mathbf{m}^{\mathrm{next}}(x) = R \mathbf{w}^{\mathrm{next}}(x)$. -/
noncomputable def charTransportStep (N : ℕ) (τ : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) (x : ℝ) : Fin (N + 1) → ℝ :=
  convectionEigVecs N *ᵥ
    (fun k : Fin (N + 1) ↦ charVar N (m (x - τ * convectionEigVals N k)) k)

theorem charTransportStep_def (N : ℕ) (τ : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    charTransportStep N τ m x =
      convectionEigVecs N *ᵥ
        (fun k : Fin (N + 1) ↦ charVar N (m (x - τ * convectionEigVals N k)) k) :=
  by unfold charTransportStep; rfl

theorem charTransportStep_add (N : ℕ) (τ₁ τ₂ : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    charTransportStep N τ₂ (charTransportStep N τ₁ m) x =
      charTransportStep N (τ₁ + τ₂) m x := by
  simp only [charTransportStep_def]
  congr 1; ext k
  rw [charVar_mulVec_convectionEigVecs]
  have harg : x - τ₂ * convectionEigVals N k - τ₁ * convectionEigVals N k =
      x - (τ₁ + τ₂) * convectionEigVals N k := by ring
  rw [harg]

theorem charTransportStep_half_comp (N : ℕ) (dt : ℝ) (m : ℝ → Fin (N + 1) → ℝ) :
    charTransportStep N (dt / 2) (charTransportStep N (dt / 2) m) =
      charTransportStep N dt m := by
  ext x i; rw [charTransportStep_add, add_halves]

theorem charTransportStep_periodic (N : ℕ) (τ per : ℝ) {m : ℝ → Fin (N + 1) → ℝ}
    (hper : ∀ j : Fin (N + 1), Function.Periodic (fun x ↦ m x j) per) :
    ∀ i : Fin (N + 1), Function.Periodic (fun x ↦ charTransportStep N τ m x i) per := by
  intro i x; dsimp only
  have hm_per : ∀ y : ℝ, m (y + per) = m y := fun y ↦ funext fun j ↦ hper j y
  simp only [charTransportStep_def]
  congr 1; ext k
  have harg : x + per - τ * convectionEigVals N k = (x - τ * convectionEigVals N k) + per := by
    ring
  rw [harg, hm_per]

theorem charTransportStep_preserves_integral (N : ℕ) (a b τ : ℝ)
    {m : ℝ → Fin (N + 1) → ℝ}
    (hper : ∀ j : Fin (N + 1), Function.Periodic (fun x ↦ m x j) (b - a))
    (hint : ∀ j : Fin (N + 1), IntervalIntegrable (fun x ↦ m x j) volume a b) (i : Fin (N + 1)) :
    ∫ x in a..b, charTransportStep N τ m x i = ∫ x in a..b, m x i := by
  have hint_shift : ∀ (d : ℝ) (j : Fin (N + 1)),
      IntervalIntegrable (fun x ↦ m (x - d) j) volume a b := by
    intro d j
    rcases eq_or_ne a b with rfl | hab
    · simp
    · have hper_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hj_ab : IntervalIntegrable (fun x ↦ m x j) volume a (a + (b - a)) := by
        simpa [add_sub_cancel] using hint j
      have hj_shift := (hper j).intervalIntegrable hper_ne hj_ab (a - d) (b - d)
      have h2 := hj_shift.comp_sub_right d
      rwa [sub_add_cancel, sub_add_cancel] at h2
  have hint_val : ∀ (d : ℝ) (j : Fin (N + 1)),
      ∫ x in a..b, m (x - d) j = ∫ x in a..b, m x j := by
    intro d j
    rw [intervalIntegral.integral_comp_sub_right (f := fun x ↦ m x j) d]
    have h1 : a - d + (b - a) = b - d := by ring
    have h2 : a + (b - a) = b := by ring
    simpa [h1, h2] using (hper j).intervalIntegral_add_eq (a - d) a
  have hexpand : (fun x ↦ charTransportStep N τ m x i) = fun x ↦
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        (convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j) *
          m (x - τ * convectionEigVals N k) j := by
    ext x
    simp only [charTransportStep_def, charVar_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (hint_shift (τ * convectionEigVals N _) j).const_mul _,
      intervalIntegral.integral_const_mul, hint_val]
    have hsum_comm :
        ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
            (convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j) * ∫ x in a..b, m x j =
          ∑ j : Fin (N + 1),
            (∑ k : Fin (N + 1), convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j) *
              ∫ x in a..b, m x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hsum_comm]
    have hortho : ∀ j : Fin (N + 1),
        ∑ k : Fin (N + 1), convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j =
          if i = j then 1 else 0 := fun j ↦ by
      have h := congrFun (congrFun (convectionEigVecs_mul_transpose_self N) i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hortho, ite_mul, one_mul, zero_mul]; simp
  · intro k _
    have hpi := IntervalIntegrable.sum Finset.univ fun j _ ↦
      (hint_shift (τ * convectionEigVals N k) j).const_mul
        (convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j)
    rwa [show (∑ j : Fin (N + 1), fun x ↦
          convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j *
            m (x - τ * convectionEigVals N k) j) =
        fun x ↦ ∑ j : Fin (N + 1),
          convectionEigVecs N i k * (convectionEigVecs N)ᵀ k j *
            m (x - τ * convectionEigVals N k) j from
      funext fun x ↦ Finset.sum_apply x Finset.univ _] at hpi

/-- Source integration substep of the Strang splitting scheme (`main_v1.tex:785-787`):
$\mathbf{m}^{n+1,*}(x) = \mathbf{m}(x) + \Delta t (E_N(\rho)(x) + H(x)) D_N \mathbf{m}(x)$,
where $\rho(y) = (2\pi)^{1/4} m_0(y)$. -/
noncomputable def momentSourceStep (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) (x : ℝ) : Fin (N + 1) → ℝ :=
  let rho : ℝ → ℝ := fun y ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * m y 0
  m x + dt • ((Efield rho x + H x) • (sourceMatrix N *ᵥ m x))

theorem momentSourceStep_def (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    momentSourceStep N Efield H dt m x =
      let rho : ℝ → ℝ := fun y ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * m y 0
      m x + dt • ((Efield rho x + H x) • (sourceMatrix N *ᵥ m x)) :=
  by unfold momentSourceStep; rfl

/-- The source matrix satisfies $(D_N \mathbf{m})_0 = 0$, so `momentSourceStep` preserves the
zeroth moment $m_0$ (and hence macroscopic density $\rho_N$) identically at every point
(`main_v1.tex:785-787`). -/
theorem momentSourceStep_preserves_zero_moment (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    momentSourceStep N Efield H dt m x 0 = m x 0 := by
  rw [momentSourceStep_def]
  have hzero : (sourceMatrix N *ᵥ m x) 0 = 0 := by
    rw [sourceMatrix_mulVec_apply]; simp
  simp [hzero]

/-- One symmetric Strang splitting time step for the truncated moment system
(`main_v1.tex:780-795`). -/
noncomputable def momentStrangSplitStep (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) : ℝ → Fin (N + 1) → ℝ :=
  charTransportStep N (dt / 2)
    (momentSourceStep N Efield H dt (charTransportStep N (dt / 2) m))

theorem momentStrangSplitStep_def (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) :
    momentStrangSplitStep N Efield H dt m =
      charTransportStep N (dt / 2)
        (momentSourceStep N Efield H dt (charTransportStep N (dt / 2) m)) :=
  by unfold momentStrangSplitStep; rfl

/-- `momentStrangSplitStep` is an instance of `strangSplitStep` from
`PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`. -/
theorem momentStrangSplitStep_eq_strangSplitStep (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ)
    (m : ℝ → Fin (N + 1) → ℝ) :
    momentStrangSplitStep N Efield H dt m =
      strangSplitStep (charTransportStep N) (momentSourceStep N Efield H) dt m := by
  rw [momentStrangSplitStep_def, strangSplitStep_apply]

/-- Combined interior step telescoping for `n + 1` Strang steps of `momentStrangSplitStep`,
using `strangSplitStep_iterate_eq_combined` from
`PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`. -/
theorem momentStrangSplitStep_iterate_eq_combined (N : ℕ)
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) (dt : ℝ) (n : ℕ)
    (m : ℝ → Fin (N + 1) → ℝ) :
    (momentStrangSplitStep N Efield H dt)^[n + 1] m =
      charTransportStep N (dt / 2)
        ((strangCombinedInteriorStep (charTransportStep N) (momentSourceStep N Efield H) dt)^[n]
          (momentSourceStep N Efield H dt (charTransportStep N (dt / 2) m))) := by
  have hfun : momentStrangSplitStep N Efield H dt =
      strangSplitStep (charTransportStep N) (momentSourceStep N Efield H) dt := by
    ext u x i
    exact congrFun (congrFun (momentStrangSplitStep_eq_strangSplitStep N Efield H dt u) x) i
  rw [hfun]
  exact strangSplitStep_iterate_eq_combined (charTransportStep_half_comp N dt) n m

/-- Conservation of total mass $\int_a^b m_0(x)\,dx$ under `momentStrangSplitStep` for
`(b - a)`-periodic functions (`main_v1.tex:780-795`). -/
theorem momentStrangSplitStep_preserves_total_mass (N : ℕ) {a b dt : ℝ}
    (Efield : (ℝ → ℝ) → ℝ → ℝ) (H : ℝ → ℝ) {m : ℝ → Fin (N + 1) → ℝ}
    (hm_per : ∀ j : Fin (N + 1), Function.Periodic (fun x ↦ m x j) (b - a))
    (hm_int : ∀ j : Fin (N + 1), IntervalIntegrable (fun x ↦ m x j) volume a b)
    (hE_per : Function.Periodic
      (Efield (fun y ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * charTransportStep N (dt / 2) m y 0))
      (b - a))
    (hH_per : Function.Periodic H (b - a))
    (hmid_int : ∀ j : Fin (N + 1),
      IntervalIntegrable
        (fun x ↦ momentSourceStep N Efield H dt (charTransportStep N (dt / 2) m) x j)
        volume a b) :
    ∫ x in a..b, momentStrangSplitStep N Efield H dt m x 0 = ∫ x in a..b, m x 0 := by
  let m1 := charTransportStep N (dt / 2) m
  let m2 := momentSourceStep N Efield H dt m1
  have hm1_per : ∀ j : Fin (N + 1), Function.Periodic (fun x ↦ m1 x j) (b - a) :=
    charTransportStep_periodic N (dt / 2) (b - a) hm_per
  have hm2_per : ∀ j : Fin (N + 1), Function.Periodic (fun x ↦ m2 x j) (b - a) := by
    intro j x
    have hm1_shift : m1 (x + (b - a)) = m1 x := funext fun r ↦ hm1_per r x
    dsimp only [m2]
    rw [momentSourceStep_def, momentSourceStep_def]
    have hrho_shift : (fun y ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * m1 y 0) =
        fun y ↦ (2 * Real.pi) ^ ((1 : ℝ) / 4) * charTransportStep N (dt / 2) m y 0 := rfl
    dsimp only
    rw [hrho_shift, hE_per x, hH_per x, hm1_shift]
  rw [momentStrangSplitStep_def]
  change ∫ x in a..b, charTransportStep N (dt / 2) m2 x 0 = ∫ x in a..b, m x 0
  rw [charTransportStep_preserves_integral N a b (dt / 2) hm2_per hmid_int 0]
  have hm2_0 : (fun x ↦ m2 x 0) = fun x ↦ m1 x 0 := by
    ext x; exact momentSourceStep_preserves_zero_moment N Efield H dt m1 x
  rw [hm2_0]
  exact charTransportStep_preserves_integral N a b (dt / 2) hm_per hm_int 0

/-! ### 4. Periodic Uniform-Grid Linear-Interpolated Semi-Lagrangian Splitting
(`main_v1.tex:780-796`) -/

/-- Periodic uniform-grid linear-interpolated semi-Lagrangian characteristic transport substep
(`main_v1.tex:781, 793, 796`): on a periodic grid of `M` nodes with spacing `dx` (`[NeZero M]`),
each characteristic mode $w_k(x_j) = (R^\top \mathbf{m}(x_j))_k$ is interpolated at departure
point $x_j - \tau \lambda_k$ via `NumericalAnalysis.periodicLinearInterpShift` and mapped back to
moment space via $R \mathbf{w}^{\mathrm{next}}(x_j)$. -/
noncomputable def charTransportGridStep (N M : ℕ) [NeZero M] (dx τ : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) (j : Fin M) : Fin (N + 1) → ℝ :=
  convectionEigVecs N *ᵥ
    (fun k : Fin (N + 1) ↦
      NumericalAnalysis.periodicLinearInterpShift dx (-(τ * convectionEigVals N k)) M
        (fun i : Fin M ↦ charVar N (m i) k) j)

theorem charTransportGridStep_def (N M : ℕ) [NeZero M] (dx τ : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) (j : Fin M) :
    charTransportGridStep N M dx τ m j =
      convectionEigVecs N *ᵥ
        (fun k : Fin (N + 1) ↦
          NumericalAnalysis.periodicLinearInterpShift dx (-(τ * convectionEigVals N k)) M
            (fun i : Fin M ↦ charVar N (m i) k) j) :=
  by unfold charTransportGridStep; rfl

@[simp]
theorem charVar_charTransportGridStep (N M : ℕ) [NeZero M] (dx τ : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) (j : Fin M) (k : Fin (N + 1)) :
    charVar N (charTransportGridStep N M dx τ m j) k =
      NumericalAnalysis.periodicLinearInterpShift dx (-(τ * convectionEigVals N k)) M
        (fun i : Fin M ↦ charVar N (m i) k) j := by
  rw [charTransportGridStep_def]
  exact congrFun (charVar_mulVec_convectionEigVecs N _) k

/-- Characteristic-wise periodic $\ell^2_{\Delta x}$ non-expansiveness of `charTransportGridStep`
when `0 < dx` (`main_v1.tex:781, 793, 796`), via
`NumericalAnalysis.isPeriodicL2NonExpansive_periodicLinearInterpShift`. -/
theorem charTransportGridStep_char_l2_nonexpansive (N M : ℕ) [NeZero M] {dx : ℝ}
    (hdx : 0 < dx) (τ : ℝ) (m : Fin M → Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    NumericalAnalysis.periodicGridL2Norm dx
        (fun j : Fin M ↦ charVar N (charTransportGridStep N M dx τ m j) k) ≤
      NumericalAnalysis.periodicGridL2Norm dx (fun j : Fin M ↦ charVar N (m j) k) := by
  have hfun : (fun j : Fin M ↦ charVar N (charTransportGridStep N M dx τ m j) k) =
      NumericalAnalysis.periodicLinearInterpShift dx (-(τ * convectionEigVals N k)) M
        (fun i : Fin M ↦ charVar N (m i) k) :=
    funext fun j ↦ charVar_charTransportGridStep N M dx τ m j k
  rw [hfun]
  exact (NumericalAnalysis.isPeriodicL2NonExpansive_iff dx _).mp
    (NumericalAnalysis.isPeriodicL2NonExpansive_periodicLinearInterpShift hdx
      (-(τ * convectionEigVals N k)) M)
    (fun i : Fin M ↦ charVar N (m i) k)

/-- Parseval identity between physical-moment Euclidean energy and characteristic-mode periodic
$\ell^2_{\Delta x}$ squared norms using $R^\top R = I$ (`convectionEigVecs_transpose_mul_self`). -/
theorem sum_periodicGridL2NormSq_charVar_eq (N M : ℕ) (dx : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1),
        NumericalAnalysis.periodicGridL2NormSq dx (fun j : Fin M ↦ charVar N (m j) k) =
      ∑ j : Fin M, dx * ∑ i : Fin (N + 1), (m j i) ^ 2 := by
  have hpoint : ∀ j : Fin M,
      ∑ k : Fin (N + 1), (charVar N (m j) k) ^ 2 = ∑ i : Fin (N + 1), (m j i) ^ 2 := by
    intro j
    have hdot : ∑ k : Fin (N + 1), (charVar N (m j) k) ^ 2 =
        dotProduct (charVar N (m j)) (charVar N (m j)) := by
      simp only [dotProduct, sq]
    rw [hdot, charVar_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, convectionEigVecs_mul_transpose_self, Matrix.one_mulVec]
    simp only [dotProduct, sq]
  calc
    ∑ k : Fin (N + 1),
        NumericalAnalysis.periodicGridL2NormSq dx (fun j : Fin M ↦ charVar N (m j) k)
      = ∑ k : Fin (N + 1), dx * ∑ j : Fin M, (charVar N (m j) k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [NumericalAnalysis.periodicGridL2NormSq_apply]
    _ = ∑ k : Fin (N + 1), ∑ j : Fin M, dx * (charVar N (m j) k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum Finset.univ _ dx
    _ = ∑ j : Fin M, ∑ k : Fin (N + 1), dx * (charVar N (m j) k) ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin M, dx * ∑ k : Fin (N + 1), (charVar N (m j) k) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum Finset.univ _ dx).symm
    _ = ∑ j : Fin M, dx * ∑ i : Fin (N + 1), (m j i) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hpoint j]

/-- Total discrete spatial-moment $\ell^2_{\Delta x}$ non-expansiveness of `charTransportGridStep`
when `0 < dx`:
$\sum_{j=0}^{M-1} \Delta x \sum_{i=0}^{N} (m^{\mathrm{next}}_{j,i})^2
\le \sum_{j=0}^{M-1} \Delta x \sum_{i=0}^{N} (m_{j,i})^2$. -/
theorem charTransportGridStep_l2_nonexpansive (N M : ℕ) [NeZero M] {dx : ℝ}
    (hdx : 0 < dx) (τ : ℝ) (m : Fin M → Fin (N + 1) → ℝ) :
    ∑ j : Fin M, dx * ∑ i : Fin (N + 1), (charTransportGridStep N M dx τ m j i) ^ 2 ≤
      ∑ j : Fin M, dx * ∑ i : Fin (N + 1), (m j i) ^ 2 := by
  rw [← sum_periodicGridL2NormSq_charVar_eq N M dx (charTransportGridStep N M dx τ m),
    ← sum_periodicGridL2NormSq_charVar_eq N M dx m]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← NumericalAnalysis.sq_periodicGridL2Norm hdx.le,
    ← NumericalAnalysis.sq_periodicGridL2Norm hdx.le]
  have hle := charTransportGridStep_char_l2_nonexpansive N M hdx τ m k
  have hnonneg : 0 ≤ NumericalAnalysis.periodicGridL2Norm dx
      (fun j : Fin M ↦ charVar N (charTransportGridStep N M dx τ m j) k) :=
    NumericalAnalysis.periodicGridL2Norm_nonneg dx _
  nlinarith

/-- `charTransportGridStep` preserves spatially constant grid moment profiles (`m j = c`)
identically (`main_v1.tex:781, 793`). -/
theorem charTransportGridStep_const (N M : ℕ) [NeZero M] (dx τ : ℝ)
    (c : Fin (N + 1) → ℝ) (j : Fin M) :
    charTransportGridStep N M dx τ (fun _ : Fin M ↦ c) j = c := by
  rw [charTransportGridStep_def]
  have hchar : (fun k : Fin (N + 1) ↦
      NumericalAnalysis.periodicLinearInterpShift dx (-(τ * convectionEigVals N k)) M
        (fun _ : Fin M ↦ charVar N c k) j) = charVar N c := by
    ext k
    rw [NumericalAnalysis.periodicLinearInterpShift_apply]
    have hext : NumericalAnalysis.periodicGridExtend (fun _ : Fin M ↦ charVar N c k) =
        fun _ : ℤ ↦ charVar N c k := by
      ext r; rw [NumericalAnalysis.periodicGridExtend_apply]
    rw [hext]
    exact (NumericalAnalysis.isConstantPreservingInterpolator_iff _).mp
      (NumericalAnalysis.isConstantPreservingInterpolator_linearGridInterp dx)
      (charVar N c k) _
  rw [hchar, convectionEigVecs_mulVec_charVar]

/-- Nodal source integration substep of the discrete Strang splitting scheme on a periodic
uniform grid of `M` nodes with spacing `dx` (`main_v1.tex:785-787`):
$\mathbf{m}^{n+1,*}_j = \mathbf{m}_j + \Delta t (E_N(\mathbf{m})(j) + H(x_j)) D_N \mathbf{m}_j$
at $x_j = j\,\Delta x$. -/
noncomputable def momentSourceGridStep (N M : ℕ)
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) (j : Fin M) : Fin (N + 1) → ℝ :=
  m j + dt • ((EfieldGrid m j + H (NumericalAnalysis.uniformGridNode dx (j : ℤ))) •
    (sourceMatrix N *ᵥ m j))

theorem momentSourceGridStep_def (N M : ℕ)
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) (j : Fin M) :
    momentSourceGridStep N M EfieldGrid H dx dt m j =
      m j + dt • ((EfieldGrid m j + H (NumericalAnalysis.uniformGridNode dx (j : ℤ))) •
        (sourceMatrix N *ᵥ m j)) :=
  by unfold momentSourceGridStep; rfl

/-- `momentSourceGridStep` preserves the zeroth moment $(m_j)_0$ at every grid node `j` and
therefore preserves the total nodal zeroth moment $\sum_{j=0}^{M-1} (m_j)_0$
(`main_v1.tex:785-787`). -/
theorem momentSourceGridStep_preserves_zero_moment (N M : ℕ)
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) (j : Fin M) :
    momentSourceGridStep N M EfieldGrid H dx dt m j 0 = m j 0 := by
  rw [momentSourceGridStep_def]
  have hzero : (sourceMatrix N *ᵥ m j) 0 = 0 := by
    rw [sourceMatrix_mulVec_apply]; simp
  simp [hzero]

theorem momentSourceGridStep_preserves_total_mass (N M : ℕ)
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) :
    ∑ j : Fin M, momentSourceGridStep N M EfieldGrid H dx dt m j 0 = ∑ j : Fin M, m j 0 :=
  Finset.sum_congr rfl fun j _ ↦
    momentSourceGridStep_preserves_zero_moment N M EfieldGrid H dx dt m j

/-- One symmetric Strang splitting time step on a periodic uniform grid of `M` nodes with
spacing `dx` (`main_v1.tex:780-796`), using `charTransportGridStep` for the half-step
characteristic linear-interpolated advection and `momentSourceGridStep` for the nodal source
update. -/
noncomputable def momentStrangSplitGridStep (N M : ℕ) [NeZero M]
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) : Fin M → Fin (N + 1) → ℝ :=
  charTransportGridStep N M dx (dt / 2)
    (momentSourceGridStep N M EfieldGrid H dx dt (charTransportGridStep N M dx (dt / 2) m))

theorem momentStrangSplitGridStep_def (N M : ℕ) [NeZero M]
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) :
    momentStrangSplitGridStep N M EfieldGrid H dx dt m =
      charTransportGridStep N M dx (dt / 2)
        (momentSourceGridStep N M EfieldGrid H dx dt (charTransportGridStep N M dx (dt / 2) m)) :=
  by unfold momentStrangSplitGridStep; rfl

/-- `momentStrangSplitGridStep` is an instance of `strangSplitStep` from
`PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`. -/
theorem momentStrangSplitGridStep_eq_strangSplitStep (N M : ℕ) [NeZero M]
    (EfieldGrid : (Fin M → Fin (N + 1) → ℝ) → Fin M → ℝ) (H : ℝ → ℝ) (dx dt : ℝ)
    (m : Fin M → Fin (N + 1) → ℝ) :
    momentStrangSplitGridStep N M EfieldGrid H dx dt m =
      strangSplitStep (charTransportGridStep N M dx)
        (momentSourceGridStep N M EfieldGrid H dx) dt m := by
  rw [momentStrangSplitGridStep_def, strangSplitStep_apply]

/-! ### 5. Backward Adjoint Characteristic Strang Splitting (`main_v1.tex:796`) -/

/-- Backward adjoint characteristic transport step of step size `τ` (`main_v1.tex:796`):
integrating $\partial_t \lambda + A_N^\top \partial_x \lambda = 0$ backward in time ($t \mapsto t -
\tau$)
using $A_N^\top = A_N$ traces characteristics forward to $x + \tau \lambda_k$, so
$\widetilde{w}_k^{\mathrm{prev}}(x) = \widetilde{w}_k(x + \tau \lambda_k)$ and
$\lambda^{\mathrm{prev}}(x) = R \widetilde{\mathbf{w}}^{\mathrm{prev}}(x)$. -/
noncomputable def adjointCharTransportStep (N : ℕ) (τ : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) (x : ℝ) : Fin (N + 1) → ℝ :=
  convectionEigVecs N *ᵥ
    (fun k : Fin (N + 1) ↦ charVar N (lam (x + τ * convectionEigVals N k)) k)

theorem adjointCharTransportStep_def (N : ℕ) (τ : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    adjointCharTransportStep N τ lam x =
      convectionEigVecs N *ᵥ
        (fun k : Fin (N + 1) ↦ charVar N (lam (x + τ * convectionEigVals N k)) k) :=
  by unfold adjointCharTransportStep; rfl

/-- Backward adjoint transport with step `τ` coincides with forward `charTransportStep` with
step `-τ`. -/
theorem adjointCharTransportStep_eq_charTransportStep_neg (N : ℕ) (τ : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    adjointCharTransportStep N τ lam x = charTransportStep N (-τ) lam x := by
  rw [adjointCharTransportStep_def, charTransportStep_def]
  congr 1; ext k
  have harg : x + τ * convectionEigVals N k = x - (-τ) * convectionEigVals N k := by ring
  rw [harg]

theorem adjointCharTransportStep_add (N : ℕ) (τ₁ τ₂ : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    adjointCharTransportStep N τ₂ (adjointCharTransportStep N τ₁ lam) x =
      adjointCharTransportStep N (τ₁ + τ₂) lam x := by
  have h1 : adjointCharTransportStep N τ₁ lam = charTransportStep N (-τ₁) lam :=
    funext fun y ↦ adjointCharTransportStep_eq_charTransportStep_neg N τ₁ lam y
  rw [adjointCharTransportStep_eq_charTransportStep_neg, h1, charTransportStep_add,
    adjointCharTransportStep_eq_charTransportStep_neg]
  have hneg : -τ₁ + -τ₂ = -(τ₁ + τ₂) := by ring
  rw [hneg]

theorem adjointCharTransportStep_half_comp (N : ℕ) (dt : ℝ) (lam : ℝ → Fin (N + 1) → ℝ) :
    adjointCharTransportStep N (dt / 2) (adjointCharTransportStep N (dt / 2) lam) =
      adjointCharTransportStep N dt lam := by
  ext x i; rw [adjointCharTransportStep_add, add_halves]

/-- Backward source substep for the continuous adjoint PDE
$\partial_t \lambda + A_N^\top \partial_x \lambda = -(E_N + H) D_N^\top \lambda$
(`eq:cont adjoint pde`, `main_v1.tex:738, 796`): stepping backward by `dt` from $t^{n+1}$ to $t^n$
gives $\lambda^{n,*} = \lambda^{n+1/2} + \Delta t (E_N + H) D_N^\top \lambda^{n+1/2}$. -/
noncomputable def adjointSourceStep (N : ℕ) (E H : ℝ → ℝ) (dt : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) (x : ℝ) : Fin (N + 1) → ℝ :=
  lam x + dt • ((E x + H x) • ((sourceMatrix N)ᵀ *ᵥ lam x))

theorem adjointSourceStep_def (N : ℕ) (E H : ℝ → ℝ) (dt : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) (x : ℝ) :
    adjointSourceStep N E H dt lam x =
      lam x + dt • ((E x + H x) • ((sourceMatrix N)ᵀ *ᵥ lam x)) :=
  by unfold adjointSourceStep; rfl

/-- One symmetric backward Strang splitting time step for the adjoint PDE (`main_v1.tex:796`). -/
noncomputable def adjointStrangSplitStep (N : ℕ) (E H : ℝ → ℝ) (dt : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) : ℝ → Fin (N + 1) → ℝ :=
  adjointCharTransportStep N (dt / 2)
    (adjointSourceStep N E H dt (adjointCharTransportStep N (dt / 2) lam))

theorem adjointStrangSplitStep_def (N : ℕ) (E H : ℝ → ℝ) (dt : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) :
    adjointStrangSplitStep N E H dt lam =
      adjointCharTransportStep N (dt / 2)
        (adjointSourceStep N E H dt (adjointCharTransportStep N (dt / 2) lam)) :=
  by unfold adjointStrangSplitStep; rfl

/-- `adjointStrangSplitStep` is an instance of `strangSplitStep` from
`PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`. -/
theorem adjointStrangSplitStep_eq_strangSplitStep (N : ℕ) (E H : ℝ → ℝ) (dt : ℝ)
    (lam : ℝ → Fin (N + 1) → ℝ) :
    adjointStrangSplitStep N E H dt lam =
      strangSplitStep (adjointCharTransportStep N) (adjointSourceStep N E H) dt lam := by
  rw [adjointStrangSplitStep_def, strangSplitStep_apply]

/-- Combined interior step telescoping for `n + 1` backward Strang steps of
`adjointStrangSplitStep`. -/
theorem adjointStrangSplitStep_iterate_eq_combined (N : ℕ) (E H : ℝ → ℝ) (dt : ℝ) (n : ℕ)
    (lam : ℝ → Fin (N + 1) → ℝ) :
    (adjointStrangSplitStep N E H dt)^[n + 1] lam =
      adjointCharTransportStep N (dt / 2)
        ((strangCombinedInteriorStep (adjointCharTransportStep N) (adjointSourceStep N E H) dt)^[n]
          (adjointSourceStep N E H dt (adjointCharTransportStep N (dt / 2) lam))) := by
  have hfun : adjointStrangSplitStep N E H dt =
      strangSplitStep (adjointCharTransportStep N) (adjointSourceStep N E H) dt := by
    ext u x i
    exact congrFun (congrFun (adjointStrangSplitStep_eq_strangSplitStep N E H dt u) x) i
  rw [hfun]
  exact strangSplitStep_iterate_eq_combined (adjointCharTransportStep_half_comp N dt) n lam

/-! ### 6. Semi-Lagrangian CFL Condition (`main_v1.tex:857`) -/

/-- Maximum characteristic wave speed $\max_{0 \le k \le N} |\lambda_k|$ of the truncated
convection matrix $A_N$ (`main_v1.tex:857`). -/
noncomputable def cflMaxWaveSpeed (N : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ |convectionEigVals N k|)

theorem cflMaxWaveSpeed_def (N : ℕ) :
    cflMaxWaveSpeed N =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ |convectionEigVals N k|) :=
  by unfold cflMaxWaveSpeed; rfl

theorem abs_convectionEigVals_le_cflMaxWaveSpeed (N : ℕ) (k : Fin (N + 1)) :
    |convectionEigVals N k| ≤ cflMaxWaveSpeed N := by
  rw [cflMaxWaveSpeed_def]
  exact Finset.le_sup' (fun j : Fin (N + 1) ↦ |convectionEigVals N j|) (Finset.mem_univ k)

theorem cflMaxWaveSpeed_nonneg (N : ℕ) : 0 ≤ cflMaxWaveSpeed N :=
  (abs_nonneg (convectionEigVals N 0)).trans (abs_convectionEigVals_le_cflMaxWaveSpeed N 0)

/-- Exact semi-Lagrangian CFL condition (`main_v1.tex:857`, where $C = 3$ is used):
$\max_{0 \le k \le N} \frac{|\lambda_k| \Delta t}{\Delta x} = C$, expressed via
`NumericalAnalysis.courantNumber`. -/
def cflConditionExact (N : ℕ) (dt dx C : ℝ) : Prop :=
  Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) ↦ |NumericalAnalysis.courantNumber (convectionEigVals N k) dt dx|) = C

theorem cflConditionExact_def (N : ℕ) (dt dx C : ℝ) :
    cflConditionExact N dt dx C =
      (Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (N + 1) ↦
          |NumericalAnalysis.courantNumber (convectionEigVals N k) dt dx|) = C) :=
  by unfold cflConditionExact; rfl

/-- When `0 ≤ dt` and `0 < dx`, the maximum characteristic Courant number equals
`cflMaxWaveSpeed N * dt / dx` (`main_v1.tex:857`). -/
theorem sup_abs_courantNumber_eq_cflMaxWaveSpeed_mul_div (N : ℕ) {dt dx : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (N + 1) ↦ |NumericalAnalysis.courantNumber (convectionEigVals N k) dt dx|) =
      cflMaxWaveSpeed N * dt / dx := by
  have hfactor : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hrew : (fun k : Fin (N + 1) ↦
      |NumericalAnalysis.courantNumber (convectionEigVals N k) dt dx|) =
      fun k : Fin (N + 1) ↦ |convectionEigVals N k| * (dt / dx) := by
    ext k
    simp only [NumericalAnalysis.courantNumber_apply, abs_div, abs_mul, abs_of_nonneg hdt,
      abs_of_pos hdx]
    ring
  rw [hrew, cflMaxWaveSpeed_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k hk ↦ ?_
    have hle : |convectionEigVals N k| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N + 1) ↦ |convectionEigVals N j|) :=
      Finset.le_sup' (fun j : Fin (N + 1) ↦ |convectionEigVals N j|) hk
    calc
      |convectionEigVals N k| * (dt / dx)
        ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (N + 1) ↦ |convectionEigVals N j|) * (dt / dx) :=
          mul_le_mul_of_nonneg_right hle hfactor
      _ = Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (N + 1) ↦ |convectionEigVals N j|) * dt / dx := by ring
  · obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (N + 1) ↦ |convectionEigVals N j|)
    rw [hk_eq]
    have hle : |convectionEigVals N k| * (dt / dx) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (N + 1) ↦ |convectionEigVals N j| * (dt / dx)) :=
      Finset.le_sup' (fun j : Fin (N + 1) ↦ |convectionEigVals N j| * (dt / dx)) hk
    calc
      |convectionEigVals N k| * dt / dx = |convectionEigVals N k| * (dt / dx) := by ring
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (N + 1) ↦ |convectionEigVals N j| * (dt / dx)) := hle

/-- Equivalent scalar form of `cflConditionExact` for `0 ≤ dt` and `0 < dx`:
$\left(\max_{0 \le k \le N} |\lambda_k|\right) \frac{\Delta t}{\Delta x} =
  C$ (`main_v1.tex:857`). -/
theorem cflConditionExact_iff_cflMaxWaveSpeed (N : ℕ) {dt dx : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (C : ℝ) :
    cflConditionExact N dt dx C ↔ cflMaxWaveSpeed N * dt / dx = C := by
  rw [cflConditionExact_def, sup_abs_courantNumber_eq_cflMaxWaveSpeed_mul_div N hdt hdx]

/-- For $N = 1$, $A_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies $A_1^2 = I_2$,
so every eigenvalue satisfies $\lambda_k^2 = 1$, hence $|\lambda_k| = 1$ and
`cflMaxWaveSpeed 1 = 1` (`main_v1.tex:857`). -/
theorem cflMaxWaveSpeed_one : cflMaxWaveSpeed 1 = 1 := by
  have hsq_eig : ∀ k : Fin 2, convectionEigVals 1 k ^ 2 = 1 := by
    intro k
    let v : Fin 2 → ℝ := ((convectionMatrix_isHermitian 1).eigenvectorBasis k).ofLp
    have hv_norm : dotProduct v v = 1 := by
      have hn := (convectionMatrix_isHermitian 1).eigenvectorBasis.norm_eq_one k
      have hsq : ‖(convectionMatrix_isHermitian 1).eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hn]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq, v] using hsq
    have hv_eig : convectionMatrix 1 *ᵥ v = convectionEigVals 1 k • v := by
      rw [convectionEigVals_def]
      exact (convectionMatrix_isHermitian 1).mulVec_eigenvectorBasis k
    have hv_sq : convectionMatrix 1 *ᵥ (convectionMatrix 1 *ᵥ v) = v := by
      ext i
      fin_cases i <;>
        simp [convectionMatrix_mulVec_apply, v]
    have hlam_sq : (convectionEigVals 1 k ^ 2) • v = v := by
      calc
        (convectionEigVals 1 k ^ 2) • v
          = convectionEigVals 1 k • (convectionEigVals 1 k • v) := by
              rw [smul_smul, sq]
        _ = convectionEigVals 1 k • (convectionMatrix 1 *ᵥ v) := by rw [hv_eig]
        _ = convectionMatrix 1 *ᵥ (convectionEigVals 1 k • v) := by
              rw [Matrix.mulVec_smul]
        _ = convectionMatrix 1 *ᵥ (convectionMatrix 1 *ᵥ v) := by rw [hv_eig]
        _ = v := hv_sq
    have hdot_eq : dotProduct ((convectionEigVals 1 k ^ 2) • v) v = dotProduct v v := by
      rw [hlam_sq]
    rw [smul_dotProduct, smul_eq_mul, hv_norm, mul_one] at hdot_eq
    exact hdot_eq
  have habs_eig : ∀ k : Fin 2, |convectionEigVals 1 k| = 1 := fun k ↦
    abs_eq (by norm_num) |>.mpr (sq_eq_one_iff.mp (hsq_eig k))
  rw [cflMaxWaveSpeed_def]
  have hfun : (fun k : Fin (1 + 1) ↦ |convectionEigVals 1 k|) = fun _ ↦ (1 : ℝ) :=
    funext habs_eig
  rw [hfun]
  exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)

/-- Positivity of `cflMaxWaveSpeed N` for all `N ≥ 1`: since the `(0, 1)` entry of $A_N$ is
$1 \ne 0$, $A_N$ cannot have all eigenvalues zero (`main_v1.tex:857`). -/
theorem cflMaxWaveSpeed_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cflMaxWaveSpeed N := by
  by_contra hle
  push Not at hle
  have hzero : cflMaxWaveSpeed N = 0 := le_antisymm hle (cflMaxWaveSpeed_nonneg N)
  have heig0 : convectionEigVals N = 0 := by
    ext k
    have hk : |convectionEigVals N k| ≤ 0 :=
      (abs_convectionEigVals_le_cflMaxWaveSpeed N k).trans_eq hzero
    exact abs_nonpos_iff.mp hk
  have hmat0 : convectionMatrix N = 0 := by
    rw [convectionMatrix_eq_spectral N, heig0]
    simp
  have h01 : convectionMatrix N ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    rw [hmat0]; simp
  rw [convectionMatrix_apply] at h01
  norm_num at h01

/-- Concrete non-vacuity witness for the paper's CFL condition (`main_v1.tex:857`): at $N = 1$ with
spatial mesh $\Delta x > 0$ and time step $\Delta t = 3\,\Delta x$, the exact CFL number equals
$3$. -/
theorem cflConditionExact_three_witness {dx : ℝ} (hdx : 0 < dx) :
    cflConditionExact 1 (3 * dx) dx 3 := by
  rw [cflConditionExact_iff_cflMaxWaveSpeed 1 (by positivity) hdx 3, cflMaxWaveSpeed_one]
  have hdx_ne : dx ≠ 0 := hdx.ne'
  field_simp

end Papers.arxiv_2508_18412

