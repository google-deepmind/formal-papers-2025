module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro N Diaz, Shane A McQuarrie, John T
   Tencer, Patrick J Blonigan, "Interpretable and flexible non-intrusive reduced-order models
   using reproducing kernel Hilbert spaces", arXiv:2506.10224 (v1),
   https://arxiv.org/abs/2506.10224, DOI: https://doi.org/10.1016/j.cma.2026.118734. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10224.Defs
public import Papers.arxiv_2506_10224.ErrorPrelims
public import Papers.arxiv_2506_10224.KernelInterpolation
public import Papers.arxiv_2506_10224.ModelReduction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# A Posteriori Error Estimates and Stability Bounds for Kernel and Intrusive ROMs

This module formalizes Section 5.2 and Appendices B and C of Diaz, McQuarrie, Tencer, and Blonigan
(`arXiv:2506.10224v1`) under standard Lean axioms, building on `Defs`, `KernelInterpolation`,
`ModelReduction`, and `ErrorPrelims`:

1. **A Posteriori Error Bounds (Section 5.2)**: reconstruction error $e(t) = q(t) - g(\hat{q}(t))$
   (`romReconstructionError`), four-term derivative decomposition
   (`romReconstructionError_deriv_decomp`), error functions $\alpha_P, \alpha_K, \beta$
   (`errorAlphaP`, `errorAlphaK`, `errorBeta`), Kernel ROM *a posteriori* error bounds under sharp
   `HasFiniteLocalLogLipschitz` and `IntervalIntegrable` hypotheses
   (`kernel_rom_a_posteriori_error_of_interpolates`, `kernel_rom_a_posteriori_error`,
   `kernel_rom_a_posteriori_error_of_hasFDerivAt`, `qm_kernel_rom_a_posteriori_error`), and
   intrusive projection-based / quadratic-manifold ROM error bounds
   (`galerkin_rom_a_posteriori_error`, `galerkin_rom_a_posteriori_error_of_hasFDerivAt`,
   `qm_galerkin_rom_a_posteriori_error`).
2. **Stability for Linear Systems on Quadratic Manifolds (Appendix B)**: pointwise inner-product
   bound (`lti_qm_rom_dotProduct_deriv_le`), Rayleigh-parameterized bound
   (`lti_qm_rom_stability_of_rayleigh_le`), and headline Proposition B.1 (`lti_qm_rom_stability`)
   directly using the maximum eigenvalue of `symmPart A`.
3. **Intrusive vs. Kernel ROM Latent Error (Appendix C)**: latent error
   $\hat{e}(t) = \tilde{q}(t) - \hat{q}(t)$ (`romLatentError`, `romLatentError_deriv_decomp`,
   `intrusive_vs_kernel_rom_error_of_interpolates`, `intrusive_vs_kernel_rom_error`), genuine
   RKHS counterexample to the printed exponent typo in Equation (C.2) at an interior time
   $t = 1 \in (0, 2)$ (`prop_c1_printed_exponent_counterexample`), and a non-degenerate joint
   non-vacuity witness on $\mathbb{R}^2 \to \mathbb{R}^1$ with $M \ne I$, $W \ne 0$,
   $\alpha_P > 0$, and $\alpha_K > 0$ (`intended_domain_joint_nonvacuity_fin_two`).

## Main declarations

- `Papers.arxiv_2506_10224.romReconstructionError`,
  `Papers.arxiv_2506_10224.romReconstructionError_deriv_decomp`,
  `Papers.arxiv_2506_10224.errorAlphaP`, `Papers.arxiv_2506_10224.errorAlphaK`,
  `Papers.arxiv_2506_10224.errorBeta`,
  `Papers.arxiv_2506_10224.kernel_rom_a_posteriori_error`,
  `Papers.arxiv_2506_10224.kernel_rom_a_posteriori_error_of_hasFDerivAt`,
  `Papers.arxiv_2506_10224.qm_kernel_rom_a_posteriori_error`,
  `Papers.arxiv_2506_10224.galerkin_rom_a_posteriori_error`,
  `Papers.arxiv_2506_10224.qm_galerkin_rom_a_posteriori_error`
- `Papers.arxiv_2506_10224.lti_qm_rom_dotProduct_deriv_le`,
  `Papers.arxiv_2506_10224.lti_qm_rom_stability_of_rayleigh_le`,
  `Papers.arxiv_2506_10224.lti_qm_rom_stability`
- `Papers.arxiv_2506_10224.romLatentError`,
  `Papers.arxiv_2506_10224.intrusive_vs_kernel_rom_error`,
  `Papers.arxiv_2506_10224.prop_c1_printed_exponent_counterexample`,
  `Papers.arxiv_2506_10224.intended_domain_joint_nonvacuity_fin_two`

## Source correspondence

- `main.tex`: Theorem 5.1,
  Corollary 5.1, Proposition B.1,
  and Proposition C.1.

## Formalization Notes

- In Proposition C.1 (`\label{prop:non-intrusive_vs_intrusive_error}`, Equation (C.2), line 1913
  of `arXiv:2506.10224v1`), the displayed upper bound prints
  $\Lambda_{\hat{M}}[\hat{f}](\hat{q}(\tau))$ in the exponential factor (along with two LaTeX
  typos on the same line: $\tilde{Q}$ for $\hat{Q}$ and `\int_s\trp` for $\int_s^t$), whereas the
  proof on lines 1929–1946 bounds
  $\langle \hat{e}(t), \tilde{f}(\tilde{q}(t)) - \tilde{f}(\hat{q}(t)) \rangle_{\hat{M}} \le
  \Lambda_{\hat{M}}[\tilde{f}](\hat{q}(t)) \|\hat{e}(t)\|_{\hat{M}}^2$ and applies Lemma 5.1 with
  $\beta(\tau) = \Lambda_{\hat{M}}[\tilde{f}](\hat{q}(\tau))$. Theorem
  `intrusive_vs_kernel_rom_error` proves the bound with $\Lambda_{\hat{M}}[\tilde{f}]$, and
  `prop_c1_printed_exponent_counterexample` demonstrates on genuine RKHS carriers at the interior
  time $t = 1 \in (0, 2)$ that replacing $\tilde{f}$ by $\hat{f}$ in the exponent makes Equation
  (C.2) false when $\tilde{f}$ vanishes at the interpolation node (so $\hat{f} = 0$ and
  $\Lambda_{\hat{M}}[\hat{f}] = 0$).
-/

public section

open MeasureTheory (volume)
open intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2506_10224

/-! ### 1. Section 5.2: A Posteriori Error Bounds for Kernel and Intrusive ROMs -/

section APosterioriErrorBounds

/-- The Kernel ROM reconstruction error $e(t) = q(t) - g(\hat{q}(t)) \in \mathbb{R}^{n_q}$. -/
def romReconstructionError {n_q r : Type*}
    (q : ℝ → n_q → ℝ) (g : (r → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (t : ℝ) : n_q → ℝ :=
  q t - g (q_hat t)

/-- Unfolded definition of `romReconstructionError`. -/
theorem romReconstructionError_def {n_q r : Type*}
    (q : ℝ → n_q → ℝ) (g : (r → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (t : ℝ) :
    romReconstructionError q g q_hat t = q t - g (q_hat t) := by rfl

@[simp, grind =]
theorem romReconstructionError_apply {n_q r : Type*}
    (q : ℝ → n_q → ℝ) (g : (r → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (t : ℝ) (i : n_q) :
    romReconstructionError q g q_hat t i = q t i - g (q_hat t) i := by rfl

/-- Four-term algebraic decomposition of the Kernel ROM reconstruction error time derivative
$\frac{\mathrm{d}}{\mathrm{d}t} e(t) = f(q(t)) - g'(\hat{q}(t)) \hat{f}(\hat{q}(t))$. -/
theorem romReconstructionError_deriv_decomp {n_q r : Type*} [Fintype n_q] [Fintype r]
    [DecidableEq n_q] (f : (n_q → ℝ) → (n_q → ℝ)) (g : (r → ℝ) → (n_q → ℝ))
    (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ)
    (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (q : ℝ → n_q → ℝ) (q_hat : ℝ → r → ℝ) (t : ℝ) :
    f (q t) - g' (q_hat t) *ᵥ f_hat (q_hat t) =
      (f (q t) - f (g (q_hat t))) + (1 - g' (q_hat t) * Vᵀ) *ᵥ f (g (q_hat t)) +
        g' (q_hat t) *ᵥ (Vᵀ *ᵥ f (g (q_hat t)) + δ_vec (q_hat t) - f_hat (q_hat t)) -
        g' (q_hat t) *ᵥ δ_vec (q_hat t) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_add]; abel

/-- Projection residual error function
$\alpha_P(s) = \|(I - g'(\hat{q}(s)) V^{\mathsf{T}}) f(g(\hat{q}(s)))\|_M$. -/
noncomputable def errorAlphaP {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q]
    (M : Matrix n_q n_q ℝ) (g : (r → ℝ) → (n_q → ℝ)) (g' : (r → ℝ) → Matrix n_q r ℝ)
    (V : Matrix n_q r ℝ) (f : (n_q → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (s : ℝ) : ℝ :=
  Matrix.qNorm M ((1 - g' (q_hat s) * Vᵀ) *ᵥ f (g (q_hat s)))

/-- Unfolded definition of `errorAlphaP`. -/
theorem errorAlphaP_def {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q]
    (M : Matrix n_q n_q ℝ) (g : (r → ℝ) → (n_q → ℝ)) (g' : (r → ℝ) → Matrix n_q r ℝ)
    (V : Matrix n_q r ℝ) (f : (n_q → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (s : ℝ) :
    errorAlphaP M g g' V f q_hat s =
      Matrix.qNorm M ((1 - g' (q_hat s) * Vᵀ) *ᵥ f (g (q_hat s))) := by rfl

/-- Nonnegativity of `errorAlphaP`. -/
theorem errorAlphaP_nonneg {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q]
    (M : Matrix n_q n_q ℝ) (g : (r → ℝ) → (n_q → ℝ)) (g' : (r → ℝ) → Matrix n_q r ℝ)
    (V : Matrix n_q r ℝ) (f : (n_q → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (s : ℝ) :
    0 ≤ errorAlphaP M g g' V f q_hat s := Matrix.qNorm_nonneg M _

/-- Kernel interpolation and training-data discrepancy error function (Equation (5.8b)):
$\alpha_K(s) = \|g'(\hat{q}(s))\|_{M_r \to M} (P_{K, \hat{Q}}(\hat{q}(s)) \|L_r\|_2
\|\tilde{f} + \delta\|_{\mathcal{H}_K^r} + \delta(s))$. -/
noncomputable def errorAlphaK {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m]
    [DecidableEq r] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] (M : Matrix n_q n_q ℝ) (M_r L_r : Matrix r r ℝ)
    (g' : (r → ℝ) → Matrix n_q r ℝ) (Q_hat : m → (r → ℝ)) (f_tilde_plus_delta : r → H)
    (δ : ℝ → ℝ) (q_hat : ℝ → r → ℝ) (s : ℝ) : ℝ :=
  Matrix.qOpNormFromTo M_r M (g' (q_hat s)) *
    (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_r‖ * vecRkhsNorm H f_tilde_plus_delta + δ s)

/-- Unfolded definition of `errorAlphaK`. -/
theorem errorAlphaK_def {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m] [DecidableEq r]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] (M : Matrix n_q n_q ℝ) (M_r L_r : Matrix r r ℝ)
    (g' : (r → ℝ) → Matrix n_q r ℝ) (Q_hat : m → (r → ℝ)) (f_tilde_plus_delta : r → H)
    (δ : ℝ → ℝ) (q_hat : ℝ → r → ℝ) (s : ℝ) :
    errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat s =
      Matrix.qOpNormFromTo M_r M (g' (q_hat s)) *
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_r‖ * vecRkhsNorm H f_tilde_plus_delta +
          δ s) := by rfl

/-- Nonnegativity of `errorAlphaK` when `0 ≤ δ s`. -/
theorem errorAlphaK_nonneg {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m] [DecidableEq r]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] (M : Matrix n_q n_q ℝ) (M_r L_r : Matrix r r ℝ)
    (g' : (r → ℝ) → Matrix n_q r ℝ) (Q_hat : m → (r → ℝ)) (f_tilde_plus_delta : r → H)
    {δ : ℝ → ℝ} (q_hat : ℝ → r → ℝ) {s : ℝ} (hδ : 0 ≤ δ s) :
    0 ≤ errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat s := by
  rw [errorAlphaK_def]
  exact mul_nonneg (Matrix.qOpNormFromTo_nonneg M_r M _)
    (add_nonneg (mul_nonneg (mul_nonneg (RKHS.powerFunction_nonneg Q_hat _) (norm_nonneg _))
      (vecRkhsNorm_nonneg H f_tilde_plus_delta)) hδ)

/-- Local logarithmic Lipschitz growth rate function $\beta(s) = \Lambda_M[f](g(\hat{q}(s)))$. -/
noncomputable def errorBeta {n_q r : Type*} [Fintype n_q] (M : Matrix n_q n_q ℝ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (g : (r → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (s : ℝ) : ℝ :=
  localLogLipschitz M f (g (q_hat s))

/-- Unfolded definition of `errorBeta`. -/
theorem errorBeta_def {n_q r : Type*} [Fintype n_q] (M : Matrix n_q n_q ℝ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (g : (r → ℝ) → (n_q → ℝ)) (q_hat : ℝ → r → ℝ) (s : ℝ) :
    errorBeta M f g q_hat s = localLogLipschitz M f (g (q_hat s)) := by rfl

private lemma romReconstructionError_qInner_deriv_le
    {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m] [DecidableEq n_q] [DecidableEq r]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M : Matrix n_q n_q ℝ} {M_r L_r : Matrix r r ℝ}
    (hM : M.PosDef) (hM_r : M_r.PosDef) (hCholesky_r : M_r = L_r * L_rᵀ)
    {f : (n_q → ℝ) → (n_q → ℝ)} (g : (r → ℝ) → (n_q → ℝ))
    (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ) (Q_hat : m → (r → ℝ))
    (f_tilde_plus_delta s_hat : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q : ℝ → n_q → ℝ) (q_hat : ℝ → r → ℝ) {s : ℝ}
    (hf_fin : HasFiniteLocalLogLipschitz M f (g (q_hat s)))
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = (Vᵀ *ᵥ f (g z)) i + δ_vec z i)
    (hs_mem : ∀ i : r, s_hat i ∈ RKHS.nodalSubspace H Q_hat)
    (hs_interp : ∀ (i : r) (j : m), s_hat i (Q_hat j) = f_tilde_plus_delta i (Q_hat j))
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r), f_hat z i = s_hat i z)
    (hδ_bound : Matrix.qNorm M_r (δ_vec (q_hat s)) ≤ δ s) :
    Matrix.qInner M (q s - g (q_hat s)) (f (q s) - g' (q_hat s) *ᵥ f_hat (q_hat s)) ≤
      errorBeta M f g q_hat s * Matrix.qNormSq M (q s - g (q_hat s)) +
        (errorAlphaP M g g' V f q_hat s +
          errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat s) *
          Matrix.qNorm M (q s - g (q_hat s)) := by
  let e_s : n_q → ℝ := q s - g (q_hat s)
  let w_interp : r → ℝ := Vᵀ *ᵥ f (g (q_hat s)) + δ_vec (q_hat s) - f_hat (q_hat s)
  rw [romReconstructionError_deriv_decomp f g g' V f_hat δ_vec q q_hat s,
    Matrix.qInner_sub_right, Matrix.qInner_add_right, Matrix.qInner_add_right]
  have h1 : Matrix.qInner M e_s (f (q s) - f (g (q_hat s))) ≤
      errorBeta M f g q_hat s * Matrix.qNormSq M e_s :=
    qInner_sub_le_localLogLipschitz_of_hasFinite hM hf_fin (q s)
  have h2 : Matrix.qInner M e_s ((1 - g' (q_hat s) * Vᵀ) *ᵥ f (g (q_hat s))) ≤
      errorAlphaP M g g' V f q_hat s * Matrix.qNorm M e_s := by
    have hcs := (le_abs_self _).trans (Matrix.abs_qInner_le_qNorm_mul_qNorm hM.posSemidef e_s
      ((1 - g' (q_hat s) * Vᵀ) *ᵥ f (g (q_hat s))))
    rw [errorAlphaP_def, mul_comm]; exact hcs
  have hw_eq : w_interp = fun i ↦ f_tilde_plus_delta i (q_hat s) - s_hat i (q_hat s) := by
    ext i; simp only [w_interp, Pi.sub_apply, Pi.add_apply, hf_tilde_eval (q_hat s) i,
      hf_hat_eval (q_hat s) i]
  have hw_bound : Matrix.qNorm M_r w_interp ≤
      RKHS.powerFunction H Q_hat (q_hat s) * ‖L_r‖ * vecRkhsNorm H f_tilde_plus_delta := by
    rw [hw_eq]
    exact qNorm_sub_vecKernelInterpolant_le_of_interpolates H hCholesky_r Q_hat
      f_tilde_plus_delta s_hat hs_mem hs_interp (q_hat s)
  have h3 : Matrix.qInner M e_s (g' (q_hat s) *ᵥ w_interp) ≤
      (Matrix.qOpNormFromTo M_r M (g' (q_hat s)) *
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_r‖ * vecRkhsNorm H f_tilde_plus_delta)) *
        Matrix.qNorm M e_s := by
    have hcs := (le_abs_self _).trans
      (Matrix.abs_qInner_le_qNorm_mul_qNorm hM.posSemidef e_s (g' (q_hat s) *ᵥ w_interp))
    have hop := (Matrix.qNorm_mulVec_le_qOpNormFromTo hM_r hM.posSemidef (g' (q_hat s))
      w_interp).trans
      (mul_le_mul_of_nonneg_left hw_bound (Matrix.qOpNormFromTo_nonneg M_r M _))
    calc Matrix.qInner M e_s (g' (q_hat s) *ᵥ w_interp)
        ≤ Matrix.qNorm M e_s * Matrix.qNorm M (g' (q_hat s) *ᵥ w_interp) := hcs
      _ ≤ Matrix.qNorm M e_s * (Matrix.qOpNormFromTo M_r M (g' (q_hat s)) *
            (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_r‖ *
              vecRkhsNorm H f_tilde_plus_delta)) :=
          mul_le_mul_of_nonneg_left hop (Matrix.qNorm_nonneg M e_s)
      _ = _ := mul_comm _ _
  have h4 : -Matrix.qInner M e_s (g' (q_hat s) *ᵥ δ_vec (q_hat s)) ≤
      (Matrix.qOpNormFromTo M_r M (g' (q_hat s)) * δ s) * Matrix.qNorm M e_s := by
    have hcs := (neg_le_abs _).trans
      (Matrix.abs_qInner_le_qNorm_mul_qNorm hM.posSemidef e_s (g' (q_hat s) *ᵥ δ_vec (q_hat s)))
    have hop := (Matrix.qNorm_mulVec_le_qOpNormFromTo hM_r hM.posSemidef (g' (q_hat s))
      (δ_vec (q_hat s))).trans
      (mul_le_mul_of_nonneg_left hδ_bound (Matrix.qOpNormFromTo_nonneg M_r M _))
    calc -Matrix.qInner M e_s (g' (q_hat s) *ᵥ δ_vec (q_hat s))
        ≤ Matrix.qNorm M e_s * Matrix.qNorm M (g' (q_hat s) *ᵥ δ_vec (q_hat s)) := hcs
      _ ≤ Matrix.qNorm M e_s * (Matrix.qOpNormFromTo M_r M (g' (q_hat s)) * δ s) :=
          mul_le_mul_of_nonneg_left hop (Matrix.qNorm_nonneg M e_s)
      _ = _ := mul_comm _ _
  rw [errorAlphaK_def]
  change Matrix.qInner M e_s (f (q s) - f (g (q_hat s))) +
      Matrix.qInner M e_s ((1 - g' (q_hat s) * Vᵀ) *ᵥ f (g (q_hat s))) +
      Matrix.qInner M e_s (g' (q_hat s) *ᵥ w_interp) -
      Matrix.qInner M e_s (g' (q_hat s) *ᵥ δ_vec (q_hat s)) ≤
    errorBeta M f g q_hat s * Matrix.qNormSq M e_s + (errorAlphaP M g g' V f q_hat s +
      Matrix.qOpNormFromTo M_r M (g' (q_hat s)) * (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_r‖ *
        vecRkhsNorm H f_tilde_plus_delta + δ s)) * Matrix.qNorm M e_s
  linarith

/-- **Theorem 5.1 (A posteriori error bound for Kernel ROMs, general native-space interpolant
form)**: under the sharp local finiteness guard `HasFiniteLocalLogLipschitz` along $g(\hat{q}(s))$
and `IntervalIntegrable` error functions,
$\|e(t)\|_M \le \int_0^t (\alpha_P(s) + \alpha_K(s)) e^{\int_s^t \beta(\tau)\,\mathrm{d}\tau}\,
\mathrm{d}s + e^{\int_0^t \beta(\tau)\,\mathrm{d}\tau} \|e(0)\|_M$. -/
theorem kernel_rom_a_posteriori_error_of_interpolates
    {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m] [DecidableEq n_q] [DecidableEq r]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M : Matrix n_q n_q ℝ} {M_r L_r : Matrix r r ℝ}
    (hM : M.PosDef) (hM_r : M_r.PosDef) (hCholesky_r : M_r = L_r * L_rᵀ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (g : (r → ℝ) → (n_q → ℝ))
    (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ) (Q_hat : m → (r → ℝ))
    (f_tilde_plus_delta s_hat : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q : ℝ → n_q → ℝ) (q_hat : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (g (q_hat s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hg_qhat : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ g (q_hat τ)) (g' (q_hat s) *ᵥ f_hat (q_hat s)) s)
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = (Vᵀ *ᵥ f (g z)) i + δ_vec z i)
    (hs_mem : ∀ i : r, s_hat i ∈ RKHS.nodalSubspace H Q_hat)
    (hs_interp : ∀ (i : r) (j : m), s_hat i (Q_hat j) = f_tilde_plus_delta i (Q_hat j))
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r), f_hat z i = s_hat i z)
    (hδ_bound : ∀ s ∈ Set.Icc 0 T, Matrix.qNorm M_r (δ_vec (q_hat s)) ≤ δ s)
    (hαP_int : IntervalIntegrable (errorAlphaP M g g' V f q_hat) volume 0 T)
    (hαK_int : IntervalIntegrable
      (errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat) volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f g q_hat) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (romReconstructionError q g q_hat t) ≤
      (∫ s in (0 : ℝ)..t,
        (errorAlphaP M g g' V f q_hat s +
          errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat s) *
        Real.exp (∫ τ in s..t, errorBeta M f g q_hat τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f g q_hat τ) *
        Matrix.qNorm M (romReconstructionError q g q_hat 0) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have huicc : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc ht)
  refine qNorm_le_timeVarying_gronwall hM.posSemidef ht.1
    (fun s hs ↦ (hq s (hsub hs)).sub (hg_qhat s (hsub hs)))
    ((hαP_int.add hαK_int).mono_set huicc) (hβ_int.mono_set huicc)
    (fun s hs ↦ add_nonneg (errorAlphaP_nonneg M g g' V f q_hat s)
      (errorAlphaK_nonneg H M M_r L_r g' Q_hat f_tilde_plus_delta q_hat
        ((Matrix.qNorm_nonneg M_r _).trans (hδ_bound s (hsub hs)))))
    (fun s hs ↦ romReconstructionError_qInner_deriv_le H hM hM_r hCholesky_r g g' V Q_hat
      f_tilde_plus_delta s_hat f_hat δ_vec δ q q_hat (hf_fin s (hsub hs)) hf_tilde_eval hs_mem
      hs_interp hf_hat_eval (hδ_bound s (hsub hs)))

/-- **Theorem 5.1 (A posteriori error bound for Kernel ROMs, `RKHS.kernelInterpolant` form)**. -/
theorem kernel_rom_a_posteriori_error
    {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m]
    [DecidableEq n_q] [DecidableEq r] [DecidableEq m]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M : Matrix n_q n_q ℝ} {M_r L_r : Matrix r r ℝ}
    (hM : M.PosDef) (hM_r : M_r.PosDef) (hCholesky_r : M_r = L_r * L_rᵀ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (g : (r → ℝ) → (n_q → ℝ))
    (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ)
    {Q_hat : m → (r → ℝ)} (hK : (RKHS.collocationMatrix H Q_hat).PosDef)
    (f_tilde_plus_delta : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q : ℝ → n_q → ℝ) (q_hat : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (g (q_hat s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hg_qhat : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ g (q_hat τ)) (g' (q_hat s) *ᵥ f_hat (q_hat s)) s)
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = (Vᵀ *ᵥ f (g z)) i + δ_vec z i)
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r),
      f_hat z i = RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_plus_delta i (Q_hat j)) z)
    (hδ_bound : ∀ s ∈ Set.Icc 0 T, Matrix.qNorm M_r (δ_vec (q_hat s)) ≤ δ s)
    (hαP_int : IntervalIntegrable (errorAlphaP M g g' V f q_hat) volume 0 T)
    (hαK_int : IntervalIntegrable
      (errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat) volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f g q_hat) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (romReconstructionError q g q_hat t) ≤
      (∫ s in (0 : ℝ)..t,
        (errorAlphaP M g g' V f q_hat s +
          errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat s) *
        Real.exp (∫ τ in s..t, errorBeta M f g q_hat τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f g q_hat τ) *
        Matrix.qNorm M (romReconstructionError q g q_hat 0) :=
  kernel_rom_a_posteriori_error_of_interpolates H hM hM_r hCholesky_r f g g' V Q_hat
    f_tilde_plus_delta
    (fun i ↦ RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_plus_delta i (Q_hat j)))
    f_hat δ_vec δ q q_hat hf_fin hq hg_qhat hf_tilde_eval
    (fun _ ↦ RKHS.kernelInterpolant_mem_nodalSubspace H Q_hat _)
    (fun i j ↦ RKHS.kernelInterpolant_apply_node hK (fun k ↦ f_tilde_plus_delta i (Q_hat k)) j)
    hf_hat_eval hδ_bound hαP_int hαK_int hβ_int ht

/-- **Theorem 5.1 (Chain-rule form)**: derives $\frac{\mathrm{d}}{\mathrm{d}t} g(\hat{q}(t)) =
g'(\hat{q}(t)) \hat{f}(\hat{q}(t))$ directly from the Kernel ROM ODE
$\frac{\mathrm{d}}{\mathrm{d}t} \hat{q}(t) = \hat{f}(\hat{q}(t))$ and genuine Fréchet
differentiability `HasFDerivAt g (g' (q_hat s)).toLin'.toContinuousLinearMap (q_hat s)`. -/
theorem kernel_rom_a_posteriori_error_of_hasFDerivAt
    {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m]
    [DecidableEq n_q] [DecidableEq r] [DecidableEq m]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M : Matrix n_q n_q ℝ} {M_r L_r : Matrix r r ℝ}
    (hM : M.PosDef) (hM_r : M_r.PosDef) (hCholesky_r : M_r = L_r * L_rᵀ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (g : (r → ℝ) → (n_q → ℝ))
    (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ)
    {Q_hat : m → (r → ℝ)} (hK : (RKHS.collocationMatrix H Q_hat).PosDef)
    (f_tilde_plus_delta : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q : ℝ → n_q → ℝ) (q_hat : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (g (q_hat s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hq_hat : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_hat (f_hat (q_hat s)) s)
    (hg_fderiv : ∀ s ∈ Set.Icc 0 T,
      HasFDerivAt g (g' (q_hat s)).toLin'.toContinuousLinearMap (q_hat s))
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = (Vᵀ *ᵥ f (g z)) i + δ_vec z i)
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r),
      f_hat z i = RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_plus_delta i (Q_hat j)) z)
    (hδ_bound : ∀ s ∈ Set.Icc 0 T, Matrix.qNorm M_r (δ_vec (q_hat s)) ≤ δ s)
    (hαP_int : IntervalIntegrable (errorAlphaP M g g' V f q_hat) volume 0 T)
    (hαK_int : IntervalIntegrable
      (errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat) volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f g q_hat) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (romReconstructionError q g q_hat t) ≤
      (∫ s in (0 : ℝ)..t,
        (errorAlphaP M g g' V f q_hat s +
          errorAlphaK H M M_r L_r g' Q_hat f_tilde_plus_delta δ q_hat s) *
        Real.exp (∫ τ in s..t, errorBeta M f g q_hat τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f g q_hat τ) *
        Matrix.qNorm M (romReconstructionError q g q_hat 0) :=
  kernel_rom_a_posteriori_error H hM hM_r hCholesky_r f g g' V hK f_tilde_plus_delta f_hat δ_vec δ
    q q_hat hf_fin hq
    (fun s hs ↦ by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
        using (hg_fderiv s hs).comp_hasDerivAt s (hq_hat s hs))
    hf_tilde_eval hf_hat_eval hδ_bound hαP_int hαK_int hβ_int ht

/-- **Theorem 5.1 specialized to the quadratic manifold decoder** `qmDecoder q_bar V W` and its
exact Fréchet Jacobian `qmDecoderJacobian V W`. -/
theorem qm_kernel_rom_a_posteriori_error
    {n_q r m : Type*} [Fintype n_q] [Fintype r] [Fintype m]
    [DecidableEq n_q] [DecidableEq r] [DecidableEq m]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M : Matrix n_q n_q ℝ} {M_r L_r : Matrix r r ℝ}
    (hM : M.PosDef) (hM_r : M_r.PosDef) (hCholesky_r : M_r = L_r * L_rᵀ)
    (f : (n_q → ℝ) → (n_q → ℝ)) (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ)
    (W : Matrix n_q (r × r) ℝ) {Q_hat : m → (r → ℝ)} (hK : (RKHS.collocationMatrix H Q_hat).PosDef)
    (f_tilde_plus_delta : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q : ℝ → n_q → ℝ) (q_hat : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (qmDecoder q_bar V W (q_hat s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hq_hat : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_hat (f_hat (q_hat s)) s)
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = (Vᵀ *ᵥ f (qmDecoder q_bar V W z)) i + δ_vec z i)
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r),
      f_hat z i = RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_plus_delta i (Q_hat j)) z)
    (hδ_bound : ∀ s ∈ Set.Icc 0 T, Matrix.qNorm M_r (δ_vec (q_hat s)) ≤ δ s)
    (hαP_int : IntervalIntegrable
      (errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat) volume 0 T)
    (hαK_int : IntervalIntegrable
      (errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_plus_delta δ q_hat)
      volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f (qmDecoder q_bar V W) q_hat) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (romReconstructionError q (qmDecoder q_bar V W) q_hat t) ≤
      (∫ s in (0 : ℝ)..t,
        (errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat s +
          errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_plus_delta δ q_hat s) *
        Real.exp (∫ τ in s..t, errorBeta M f (qmDecoder q_bar V W) q_hat τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f (qmDecoder q_bar V W) q_hat τ) *
        Matrix.qNorm M (romReconstructionError q (qmDecoder q_bar V W) q_hat 0) :=
  kernel_rom_a_posteriori_error H hM hM_r hCholesky_r f (qmDecoder q_bar V W)
    (qmDecoderJacobian V W) V hK f_tilde_plus_delta f_hat δ_vec δ q q_hat hf_fin hq
    (fun s hs ↦ hasDerivAt_qmDecoder_comp q_bar V W (hq_hat s hs))
    hf_tilde_eval hf_hat_eval hδ_bound hαP_int hαK_int hβ_int ht

/-- **Corollary 5.1 (Intrusive projection-based / quadratic-manifold ROM error bound)**:
$\|q(t) - g(\tilde{q}(t))\|_M \le \int_0^t \alpha_P(s) e^{\int_s^t \beta(\tau)\,\mathrm{d}\tau}\,
\mathrm{d}s + e^{\int_0^t \beta(\tau)\,\mathrm{d}\tau} \|q(0) - g(\tilde{q}(0))\|_M$. -/
theorem galerkin_rom_a_posteriori_error
    {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q]
    {M : Matrix n_q n_q ℝ} (hM : M.PosDef) (f : (n_q → ℝ) → (n_q → ℝ))
    (g : (r → ℝ) → (n_q → ℝ)) (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ)
    (q : ℝ → n_q → ℝ) (q_tilde : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (g (q_tilde s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hg_qtilde : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ g (q_tilde τ)) (g' (q_tilde s) *ᵥ (Vᵀ *ᵥ f (g (q_tilde s)))) s)
    (hαP_int : IntervalIntegrable (errorAlphaP M g g' V f q_tilde) volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f g q_tilde) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (q t - g (q_tilde t)) ≤
      (∫ s in (0 : ℝ)..t,
        errorAlphaP M g g' V f q_tilde s * Real.exp (∫ τ in s..t, errorBeta M f g q_tilde τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f g q_tilde τ) *
        Matrix.qNorm M (q 0 - g (q_tilde 0)) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have huicc : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc ht)
  refine qNorm_le_timeVarying_gronwall hM.posSemidef ht.1
    (fun s hs ↦ (hq s (hsub hs)).sub (hg_qtilde s (hsub hs)))
    (hαP_int.mono_set huicc) (hβ_int.mono_set huicc)
    (fun s _ ↦ errorAlphaP_nonneg M g g' V f q_tilde s) fun s hs ↦ ?_
  dsimp only [Pi.sub_apply]
  have hdecomp : f (q s) - g' (q_tilde s) *ᵥ (Vᵀ *ᵥ f (g (q_tilde s))) =
      (f (q s) - f (g (q_tilde s))) + (1 - g' (q_tilde s) * Vᵀ) *ᵥ f (g (q_tilde s)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]; abel
  rw [hdecomp, Matrix.qInner_add_right]
  have h1 := qInner_sub_le_localLogLipschitz_of_hasFinite hM (hf_fin s (hsub hs)) (q s)
  have h2 : Matrix.qInner M (q s - g (q_tilde s))
      ((1 - g' (q_tilde s) * Vᵀ) *ᵥ f (g (q_tilde s))) ≤
      errorAlphaP M g g' V f q_tilde s * Matrix.qNorm M (q s - g (q_tilde s)) := by
    have hcs := (le_abs_self _).trans (Matrix.abs_qInner_le_qNorm_mul_qNorm hM.posSemidef
      (q s - g (q_tilde s)) ((1 - g' (q_tilde s) * Vᵀ) *ᵥ f (g (q_tilde s))))
    rw [errorAlphaP_def, mul_comm]; exact hcs
  change _ ≤ localLogLipschitz M f (g (q_tilde s)) * _ + _; linarith

/-- **Corollary 5.1 (Chain-rule form)**: derives $\frac{\mathrm{d}}{\mathrm{d}t} g(\tilde{q}(t))$
from $\frac{\mathrm{d}}{\mathrm{d}t} \tilde{q}(t) = V^{\mathsf{T}} f(g(\tilde{q}(t)))$ and
genuine Fréchet differentiability of $g$. -/
theorem galerkin_rom_a_posteriori_error_of_hasFDerivAt
    {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q] [DecidableEq r]
    {M : Matrix n_q n_q ℝ} (hM : M.PosDef) (f : (n_q → ℝ) → (n_q → ℝ))
    (g : (r → ℝ) → (n_q → ℝ)) (g' : (r → ℝ) → Matrix n_q r ℝ) (V : Matrix n_q r ℝ)
    (q : ℝ → n_q → ℝ) (q_tilde : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (g (q_tilde s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hq_tilde : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_tilde (Vᵀ *ᵥ f (g (q_tilde s))) s)
    (hg_fderiv : ∀ s ∈ Set.Icc 0 T,
      HasFDerivAt g (g' (q_tilde s)).toLin'.toContinuousLinearMap (q_tilde s))
    (hαP_int : IntervalIntegrable (errorAlphaP M g g' V f q_tilde) volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f g q_tilde) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (q t - g (q_tilde t)) ≤
      (∫ s in (0 : ℝ)..t,
        errorAlphaP M g g' V f q_tilde s * Real.exp (∫ τ in s..t, errorBeta M f g q_tilde τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f g q_tilde τ) *
        Matrix.qNorm M (q 0 - g (q_tilde 0)) :=
  galerkin_rom_a_posteriori_error hM f g g' V q q_tilde hf_fin hq
    (fun s hs ↦ by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
        using (hg_fderiv s hs).comp_hasDerivAt s (hq_tilde s hs))
    hαP_int hβ_int ht

/-- **Corollary 5.1 specialized to the intrusive quadratic manifold ROM** with decoder
`qmDecoder q_bar V W` and exact Jacobian `qmDecoderJacobian V W`. -/
theorem qm_galerkin_rom_a_posteriori_error
    {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q] [DecidableEq r]
    {M : Matrix n_q n_q ℝ} (hM : M.PosDef) (f : (n_q → ℝ) → (n_q → ℝ))
    (q_bar : n_q → ℝ) (V : Matrix n_q r ℝ) (W : Matrix n_q (r × r) ℝ)
    (q : ℝ → n_q → ℝ) (q_tilde : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M f (qmDecoder q_bar V W (q_tilde s)))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (f (q s)) s)
    (hq_tilde : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt q_tilde (qmIntrusiveRomRhs q_bar V W f (q_tilde s)) s)
    (hαP_int : IntervalIntegrable
      (errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_tilde) volume 0 T)
    (hβ_int : IntervalIntegrable (errorBeta M f (qmDecoder q_bar V W) q_tilde) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M (q t - qmDecoder q_bar V W (q_tilde t)) ≤
      (∫ s in (0 : ℝ)..t,
        errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_tilde s *
          Real.exp (∫ τ in s..t, errorBeta M f (qmDecoder q_bar V W) q_tilde τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f (qmDecoder q_bar V W) q_tilde τ) *
        Matrix.qNorm M (q 0 - qmDecoder q_bar V W (q_tilde 0)) :=
  galerkin_rom_a_posteriori_error hM f (qmDecoder q_bar V W) (qmDecoderJacobian V W) V q q_tilde
    hf_fin hq
    (fun s hs ↦ by
      have h := hq_tilde s hs
      rw [qmIntrusiveRomRhs_def] at h
      exact hasDerivAt_qmDecoder_comp q_bar V W h)
    hαP_int hβ_int ht

end APosterioriErrorBounds

/-! ### 2. Appendix B: Stability for Linear Systems on Quadratic Manifolds -/

section LTIStability

private lemma norm_toLp_two_sq {r : Type*} [Fintype r] (v : r → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma norm_toLp_two_mulVec_of_transpose_mul_self
    {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq r] {V : Matrix n_q r ℝ}
    (hV : Vᵀ * V = 1) (z : r → ℝ) : ‖WithLp.toLp 2 (V *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  have hsq : ‖WithLp.toLp 2 (V *ᵥ z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [norm_toLp_two_sq, norm_toLp_two_sq, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.dotProduct_mulVec, hV, Matrix.one_mulVec]
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (V *ᵥ z))),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 z)), hsq]

private lemma norm_toLp_two_eq_qNorm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) :
    ‖WithLp.toLp 2 z‖ = Matrix.qNorm (1 : Matrix ι ι ℝ) z := by
  rw [Matrix.qNorm_def, Matrix.qNormSq_one, ← norm_toLp_two_sq, Real.sqrt_sq (norm_nonneg _)]

variable {n_q r : Type*} [Fintype n_q] [Fintype r] [DecidableEq n_q] [DecidableEq r]

/-- **Pointwise inner-product bound for the LTI quadratic-manifold ROM**:
$\tilde{q}(t)^{\mathsf{T}} (V^{\mathsf{T}} A V \tilde{q}(t) +
V^{\mathsf{T}} A W [\tilde{q}(t) \otimes \tilde{q}(t)]) \le
\lambda \|\tilde{q}(t)\|_2^2 + \|A\|_2 \|W\|_2 \|\tilde{q}(t)\|_2
\|\tilde{q}(t) \otimes \tilde{q}(t)\|_2$. -/
theorem lti_qm_rom_dotProduct_deriv_le
    (A : Matrix n_q n_q ℝ) {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1)
    (W : Matrix n_q (r × r) ℝ) {lam : ℝ}
    (hlam : ∀ v : n_q → ℝ, dotProduct v (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ v) ≤ lam * dotProduct v v)
    (q_tilde : ℝ → r → ℝ) (t : ℝ) :
    dotProduct (q_tilde t)
        ((Vᵀ * A * V) *ᵥ q_tilde t +
          (Vᵀ * A * W) *ᵥ vecKronecker (q_tilde t) (q_tilde t)) ≤
      lam * ‖WithLp.toLp 2 (q_tilde t)‖ ^ 2 + ‖A‖ * ‖W‖ * ‖WithLp.toLp 2 (q_tilde t)‖ *
        ‖WithLp.toLp 2 (vecKronecker (q_tilde t) (q_tilde t))‖ := by
  let z : r → ℝ := q_tilde t
  let kz : r × r → ℝ := vecKronecker z z
  rw [dotProduct_add]
  have h1 : dotProduct z ((Vᵀ * A * V) *ᵥ z) ≤ lam * ‖WithLp.toLp 2 z‖ ^ 2 := by
    have hquad : dotProduct z ((Vᵀ * A * V) *ᵥ z) =
        dotProduct (V *ᵥ z) (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ (V *ᵥ z)) := by
      rw [← symmPart_def, dotProduct_symmPart_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec z Vᵀ (A * V), ← Matrix.mulVec_mulVec z A V,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    have hVz : dotProduct (V *ᵥ z) (V *ᵥ z) = ‖WithLp.toLp 2 z‖ ^ 2 := by
      rw [← norm_toLp_two_sq, norm_toLp_two_mulVec_of_transpose_mul_self hV]
    rw [hquad, ← hVz]; exact hlam (V *ᵥ z)
  have h2 : dotProduct z ((Vᵀ * A * W) *ᵥ kz) ≤
      ‖A‖ * ‖W‖ * ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 kz‖ := by
    have hpair : dotProduct z ((Vᵀ * A * W) *ᵥ kz) =
        ⟪WithLp.toLp 2 (V *ᵥ z), A.toEuclideanLin (W.toEuclideanLin (WithLp.toLp 2 kz))⟫_ℝ := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec kz Vᵀ (A * W),
        ← Matrix.mulVec_mulVec kz A W, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [hpair]
    calc ⟪WithLp.toLp 2 (V *ᵥ z), A.toEuclideanLin (W.toEuclideanLin (WithLp.toLp 2 kz))⟫_ℝ
        ≤ ‖WithLp.toLp 2 (V *ᵥ z)‖ *
            ‖A.toEuclideanLin (W.toEuclideanLin (WithLp.toLp 2 kz))‖ := real_inner_le_norm _ _
      _ = ‖WithLp.toLp 2 z‖ * ‖A.toEuclideanLin (W.toEuclideanLin (WithLp.toLp 2 kz))‖ := by
          rw [norm_toLp_two_mulVec_of_transpose_mul_self hV]
      _ ≤ ‖WithLp.toLp 2 z‖ * (‖A‖ * ‖W.toEuclideanLin (WithLp.toLp 2 kz)‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le A _) (norm_nonneg _)
      _ ≤ ‖WithLp.toLp 2 z‖ * (‖A‖ * (‖W‖ * ‖WithLp.toLp 2 kz‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le W _) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖A‖ * ‖W‖ * ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 kz‖ := by ring
  linarith

/-- **Proposition B.1 (Rayleigh upper-bound form)**: stability estimate for the LTI quadratic
manifold ROM with any upper bound $\lambda$ on the Rayleigh quotient of
$\frac{1}{2}(A + A^{\mathsf{T}})$. -/
theorem lti_qm_rom_stability_of_rayleigh_le
    (A : Matrix n_q n_q ℝ) {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1)
    (W : Matrix n_q (r × r) ℝ) {lam : ℝ}
    (hlam : ∀ v : n_q → ℝ, dotProduct v (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ v) ≤ lam * dotProduct v v)
    (q_tilde : ℝ → r → ℝ) (q₀ : n_q → ℝ) {T : ℝ}
    (hq_tilde : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt q_tilde ((Vᵀ * A * V) *ᵥ q_tilde s +
        (Vᵀ * A * W) *ᵥ vecKronecker (q_tilde s) (q_tilde s)) s)
    (hq₀ : q_tilde 0 = Vᵀ *ᵥ q₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖WithLp.toLp 2 (q_tilde t)‖ ≤
      ‖A‖ * ‖W‖ * (∫ s in (0 : ℝ)..t,
        ‖WithLp.toLp 2 (vecKronecker (q_tilde s) (q_tilde s))‖ * Real.exp (lam * (t - s))) +
      Real.exp (lam * t) * ‖WithLp.toLp 2 (Vᵀ *ᵥ q₀)‖ := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hq_cont : ContinuousOn q_tilde (Set.Icc 0 t) := fun s hs ↦
    (hq_tilde s (hsub hs)).continuousAt.continuousWithinAt
  have hkron_cont : ContinuousOn (fun s ↦ vecKronecker (q_tilde s) (q_tilde s)) (Set.Icc 0 t) :=
    continuousOn_pi.mpr fun p ↦ by
      simpa only [vecKronecker_apply, Function.comp_apply] using
        ((continuous_apply p.1).comp_continuousOn hq_cont).fun_mul
          ((continuous_apply p.2).comp_continuousOn hq_cont)
  have hnorm_kron_cont : ContinuousOn
      (fun s ↦ ‖WithLp.toLp 2 (vecKronecker (q_tilde s) (q_tilde s))‖) (Set.Icc 0 t) := by
    have hsq_cont : ContinuousOn
        (fun s ↦ Matrix.qNormSq (1 : Matrix (r × r) (r × r) ℝ)
          (vecKronecker (q_tilde s) (q_tilde s))) (Set.Icc 0 t) := by
      simpa only [Matrix.qNormSq_one] using Dynamics.continuousOn_dotProduct hkron_cont hkron_cont
    exact hsq_cont.sqrt.congr fun s _ ↦ by rw [norm_toLp_two_eq_qNorm_one, Matrix.qNorm_def]
  let b : ℝ → ℝ := fun s ↦ (‖A‖ * ‖W‖) * ‖WithLp.toLp 2 (vecKronecker (q_tilde s) (q_tilde s))‖
  have hb_cont : ContinuousOn b (Set.Icc 0 t) := continuousOn_const.mul hnorm_kron_cont
  have hb_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ b s := fun s _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hgron := Matrix.qNorm_one_le_gronwall_of_dotProduct_deriv_le (α := lam) ht.1
    (fun s hs ↦ hq_tilde s (hsub hs)) hb_cont hb_nn fun s _ ↦ by
      have hpt := lti_qm_rom_dotProduct_deriv_le A hV W hlam q_tilde s
      rw [norm_toLp_two_sq, ← Matrix.qNormSq_one, norm_toLp_two_eq_qNorm_one (q_tilde s)] at hpt
      dsimp only [b]; linarith
  rw [← norm_toLp_two_eq_qNorm_one (q_tilde t), hq₀,
    ← norm_toLp_two_eq_qNorm_one (Vᵀ *ᵥ q₀)] at hgron
  have hint : (∫ s in (0 : ℝ)..t, Real.exp (lam * (t - s)) * b s) =
      ‖A‖ * ‖W‖ * ∫ s in (0 : ℝ)..t,
        ‖WithLp.toLp 2 (vecKronecker (q_tilde s) (q_tilde s))‖ * Real.exp (lam * (t - s)) := by
    rw [← integral_const_mul]; exact integral_congr fun s _ ↦ by dsimp only [b]; ring
  rw [hint] at hgron; linarith

/-- **Proposition B.1 (Stability for linear systems on quadratic manifolds)**: with
$\lambda = \max \sigma(\frac{1}{2}(A + A^{\mathsf{T}}))$,
$\|\tilde{q}(t)\|_2 \le \|A\|_2 \|W\|_2 \int_0^t \|\tilde{q}(s) \otimes \tilde{q}(s)\|_2
e^{\lambda (t - s)}\,\mathrm{d}s + e^{\lambda t} \|V^{\mathsf{T}} q_0\|_2$. -/
theorem lti_qm_rom_stability [Nonempty n_q]
    (A : Matrix n_q n_q ℝ) {V : Matrix n_q r ℝ} (hV : Vᵀ * V = 1)
    (W : Matrix n_q (r × r) ℝ) (q_tilde : ℝ → r → ℝ) (q₀ : n_q → ℝ) {T : ℝ}
    (hq_tilde : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt q_tilde ((Vᵀ * A * V) *ᵥ q_tilde s +
        (Vᵀ * A * W) *ᵥ vecKronecker (q_tilde s) (q_tilde s)) s)
    (hq₀ : q_tilde 0 = Vᵀ *ᵥ q₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let lam := Finset.univ.sup' Finset.univ_nonempty (isHermitian_symmPart A).eigenvalues
    ‖WithLp.toLp 2 (q_tilde t)‖ ≤
      ‖A‖ * ‖W‖ * (∫ s in (0 : ℝ)..t,
        ‖WithLp.toLp 2 (vecKronecker (q_tilde s) (q_tilde s))‖ * Real.exp (lam * (t - s))) +
      Real.exp (lam * t) * ‖WithLp.toLp 2 (Vᵀ *ᵥ q₀)‖ := by
  intro lam
  have hlam : ∀ v : n_q → ℝ,
      dotProduct v (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ v) ≤ lam * dotProduct v v := fun v ↦ by
    have hq := qInner_mulVec_le_matrixLogNorm Matrix.PosDef.one (symmPart A) v
    rw [Matrix.qInner_one, Matrix.qNormSq_one,
      matrixLogNorm_one_eq_sup'_eigenvalues (isHermitian_symmPart A)] at hq
    rwa [← symmPart_def]
  exact lti_qm_rom_stability_of_rayleigh_le A hV W hlam q_tilde q₀ hq_tilde hq₀ ht

end LTIStability

/-! ### 3. Appendix C: Error Estimate Between Intrusive ROM and Kernel ROM -/

section IntrusiveVsKernelError

/-- The latent-space error $\hat{e}(t) = \tilde{q}(t) - \hat{q}(t) \in \mathbb{R}^r$. -/
def romLatentError {r : Type*} (q_tilde q_hat : ℝ → r → ℝ) (t : ℝ) : r → ℝ := q_tilde t - q_hat t

/-- Unfolded definition of `romLatentError`. -/
theorem romLatentError_def {r : Type*} (q_tilde q_hat : ℝ → r → ℝ) (t : ℝ) :
    romLatentError q_tilde q_hat t = q_tilde t - q_hat t := by rfl

@[simp, grind =]
theorem romLatentError_apply {r : Type*} (q_tilde q_hat : ℝ → r → ℝ) (t : ℝ) (i : r) :
    romLatentError q_tilde q_hat t i = q_tilde t i - q_hat t i := by rfl

/-- Three-term algebraic decomposition of the latent error derivative
$\frac{\mathrm{d}}{\mathrm{d}t}\hat{e}(t) = \tilde{f}(\tilde{q}(t)) - \hat{f}(\hat{q}(t))$. -/
theorem romLatentError_deriv_decomp {r : Type*}
    (f_tilde f_hat δ_vec : (r → ℝ) → (r → ℝ)) (q_tilde q_hat : ℝ → r → ℝ) (t : ℝ) :
    f_tilde (q_tilde t) - f_hat (q_hat t) =
      (f_tilde (q_tilde t) - f_tilde (q_hat t)) +
        (f_tilde (q_hat t) + δ_vec (q_hat t) - f_hat (q_hat t)) - δ_vec (q_hat t) := by abel

/-- **Proposition C.1 (Latent error estimate between intrusive ROM and Kernel ROM, general
native-space interpolant form)**. -/
theorem intrusive_vs_kernel_rom_error_of_interpolates
    {r m : Type*} [Fintype r] [Fintype m] [DecidableEq r]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M_hat L_hat : Matrix r r ℝ}
    (hM_hat : M_hat.PosDef) (hCholesky : M_hat = L_hat * L_hatᵀ)
    (f_tilde : (r → ℝ) → (r → ℝ)) (Q_hat : m → (r → ℝ))
    (f_tilde_plus_delta s_hat : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q_tilde q_hat : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M_hat f_tilde (q_hat s))
    (hq_tilde : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_tilde (f_tilde (q_tilde s)) s)
    (hq_hat : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_hat (f_hat (q_hat s)) s) (hq0 : q_tilde 0 = q_hat 0)
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = f_tilde z i + δ_vec z i)
    (hs_mem : ∀ i : r, s_hat i ∈ RKHS.nodalSubspace H Q_hat)
    (hs_interp : ∀ (i : r) (j : m), s_hat i (Q_hat j) = f_tilde_plus_delta i (Q_hat j))
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r), f_hat z i = s_hat i z)
    (hδ_bound : ∀ s ∈ Set.Icc 0 T, Matrix.qNorm M_hat (δ_vec (q_hat s)) ≤ δ s)
    (hα_int : IntervalIntegrable
      (fun s ↦ RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
        vecRkhsNorm H f_tilde_plus_delta + δ s) volume 0 T)
    (hβ_int : IntervalIntegrable
      (fun s ↦ localLogLipschitz M_hat f_tilde (q_hat s)) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M_hat (q_tilde t - q_hat t) ≤
      ∫ s in (0 : ℝ)..t,
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
          vecRkhsNorm H f_tilde_plus_delta + δ s) *
        Real.exp (∫ τ in s..t, localLogLipschitz M_hat f_tilde (q_hat τ)) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have huicc : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc ht)
  have hgron := qNorm_le_timeVarying_gronwall hM_hat.posSemidef ht.1
    (fun s hs ↦ (hq_tilde s (hsub hs)).sub (hq_hat s (hsub hs)))
    (hα_int.mono_set huicc) (hβ_int.mono_set huicc)
    (fun s hs ↦ add_nonneg
      (mul_nonneg (mul_nonneg (RKHS.powerFunction_nonneg Q_hat _) (norm_nonneg _))
        (vecRkhsNorm_nonneg H f_tilde_plus_delta))
      ((Matrix.qNorm_nonneg M_hat _).trans (hδ_bound s (hsub hs))))
    fun s hs ↦ by
      dsimp only [Pi.sub_apply]
      let e_s : r → ℝ := q_tilde s - q_hat s
      let w_s : r → ℝ := f_tilde (q_hat s) + δ_vec (q_hat s) - f_hat (q_hat s)
      change Matrix.qInner M_hat e_s (f_tilde (q_tilde s) - f_hat (q_hat s)) ≤
        localLogLipschitz M_hat f_tilde (q_hat s) * Matrix.qNormSq M_hat e_s +
          (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
            vecRkhsNorm H f_tilde_plus_delta + δ s) * Matrix.qNorm M_hat e_s
      rw [romLatentError_deriv_decomp f_tilde f_hat δ_vec q_tilde q_hat s,
        Matrix.qInner_sub_right, Matrix.qInner_add_right]
      have h1 := qInner_sub_le_localLogLipschitz_of_hasFinite hM_hat (hf_fin s (hsub hs))
        (q_tilde s)
      have hw_eq : w_s = fun i ↦ f_tilde_plus_delta i (q_hat s) - s_hat i (q_hat s) := by
        ext i; simp only [w_s, Pi.sub_apply, Pi.add_apply, hf_tilde_eval (q_hat s) i,
          hf_hat_eval (q_hat s) i]
      have hw_bound : Matrix.qNorm M_hat w_s ≤
          RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ * vecRkhsNorm H f_tilde_plus_delta := by
        rw [hw_eq]
        exact qNorm_sub_vecKernelInterpolant_le_of_interpolates H hCholesky Q_hat
          f_tilde_plus_delta s_hat hs_mem hs_interp (q_hat s)
      have h2 : Matrix.qInner M_hat e_s w_s ≤
          (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ * vecRkhsNorm H f_tilde_plus_delta) *
            Matrix.qNorm M_hat e_s := by
        have hcs := (le_abs_self _).trans
          (Matrix.abs_qInner_le_qNorm_mul_qNorm hM_hat.posSemidef e_s w_s)
        calc Matrix.qInner M_hat e_s w_s
            ≤ Matrix.qNorm M_hat e_s * Matrix.qNorm M_hat w_s := hcs
          _ ≤ Matrix.qNorm M_hat e_s * (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
                vecRkhsNorm H f_tilde_plus_delta) :=
              mul_le_mul_of_nonneg_left hw_bound (Matrix.qNorm_nonneg M_hat e_s)
          _ = _ := mul_comm _ _
      have h3 : -Matrix.qInner M_hat e_s (δ_vec (q_hat s)) ≤
          δ s * Matrix.qNorm M_hat e_s := by
        have hcs := (neg_le_abs _).trans
          (Matrix.abs_qInner_le_qNorm_mul_qNorm hM_hat.posSemidef e_s (δ_vec (q_hat s)))
        calc -Matrix.qInner M_hat e_s (δ_vec (q_hat s))
            ≤ Matrix.qNorm M_hat e_s * Matrix.qNorm M_hat (δ_vec (q_hat s)) := hcs
          _ ≤ Matrix.qNorm M_hat e_s * δ s :=
              mul_le_mul_of_nonneg_left (hδ_bound s (hsub hs)) (Matrix.qNorm_nonneg M_hat e_s)
          _ = δ s * Matrix.qNorm M_hat e_s := mul_comm _ _
      linarith
  change Matrix.qNorm M_hat (q_tilde t - q_hat t) ≤
    (∫ s in (0 : ℝ)..t,
      (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
        vecRkhsNorm H f_tilde_plus_delta + δ s) *
      Real.exp (∫ τ in s..t, localLogLipschitz M_hat f_tilde (q_hat τ))) +
    Real.exp (∫ τ in (0 : ℝ)..t, localLogLipschitz M_hat f_tilde (q_hat τ)) *
      Matrix.qNorm M_hat (q_tilde 0 - q_hat 0) at hgron
  rwa [hq0, sub_self, Matrix.qNorm_zero, mul_zero, add_zero] at hgron

/-- **Proposition C.1 (Latent error estimate between intrusive ROM and Kernel ROM,
`RKHS.kernelInterpolant` form)**. -/
theorem intrusive_vs_kernel_rom_error
    {r m : Type*} [Fintype r] [Fintype m] [DecidableEq r] [DecidableEq m]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (r → ℝ) ℝ] {M_hat L_hat : Matrix r r ℝ}
    (hM_hat : M_hat.PosDef) (hCholesky : M_hat = L_hat * L_hatᵀ)
    (f_tilde : (r → ℝ) → (r → ℝ)) {Q_hat : m → (r → ℝ)}
    (hK : (RKHS.collocationMatrix H Q_hat).PosDef)
    (f_tilde_plus_delta : r → H) (f_hat δ_vec : (r → ℝ) → (r → ℝ)) (δ : ℝ → ℝ)
    (q_tilde q_hat : ℝ → r → ℝ) {T : ℝ}
    (hf_fin : ∀ s ∈ Set.Icc 0 T, HasFiniteLocalLogLipschitz M_hat f_tilde (q_hat s))
    (hq_tilde : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_tilde (f_tilde (q_tilde s)) s)
    (hq_hat : ∀ s ∈ Set.Icc 0 T, HasDerivAt q_hat (f_hat (q_hat s)) s) (hq0 : q_tilde 0 = q_hat 0)
    (hf_tilde_eval : ∀ (z : r → ℝ) (i : r),
      f_tilde_plus_delta i z = f_tilde z i + δ_vec z i)
    (hf_hat_eval : ∀ (z : r → ℝ) (i : r),
      f_hat z i = RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_plus_delta i (Q_hat j)) z)
    (hδ_bound : ∀ s ∈ Set.Icc 0 T, Matrix.qNorm M_hat (δ_vec (q_hat s)) ≤ δ s)
    (hα_int : IntervalIntegrable
      (fun s ↦ RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
        vecRkhsNorm H f_tilde_plus_delta + δ s) volume 0 T)
    (hβ_int : IntervalIntegrable
      (fun s ↦ localLogLipschitz M_hat f_tilde (q_hat s)) volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Matrix.qNorm M_hat (q_tilde t - q_hat t) ≤
      ∫ s in (0 : ℝ)..t,
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
          vecRkhsNorm H f_tilde_plus_delta + δ s) *
        Real.exp (∫ τ in s..t, localLogLipschitz M_hat f_tilde (q_hat τ)) :=
  intrusive_vs_kernel_rom_error_of_interpolates H hM_hat hCholesky f_tilde Q_hat
    f_tilde_plus_delta
    (fun i ↦ RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_plus_delta i (Q_hat j)))
    f_hat δ_vec δ q_tilde q_hat hf_fin hq_tilde hq_hat hq0 hf_tilde_eval
    (fun _ ↦ RKHS.kernelInterpolant_mem_nodalSubspace H Q_hat _)
    (fun i j ↦ RKHS.kernelInterpolant_apply_node hK (fun k ↦ f_tilde_plus_delta i (Q_hat k)) j)
    hf_hat_eval hδ_bound hα_int hβ_int ht

end IntrusiveVsKernelError

/-! ### 4. Counterexample to Printed Exponent Typo in Equation (C.2) and Joint Non-Vacuity -/

section CounterexampleAndNonVacuity

/-- The 1D affine-linear kernel $K(x, y) = 1 + x_0 y_0$ on $\mathbb{R}^1$. -/
def affineLinearKernel1D (x y : Fin 1 → ℝ) : ℝ := 1 + x 0 * y 0

/-- Positive semidefiniteness of `affineLinearKernel1D`. -/
theorem posSemidef_affineLinearKernel1D : Matrix.PosSemidef affineLinearKernel1D := by
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ by simp [affineLinearKernel1D, mul_comm], fun c ↦ ?_⟩
  have hquad : (c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * affineLinearKernel1D x y * cy) =
      (∑ x ∈ c.support, c x) ^ 2 + (∑ x ∈ c.support, c x * x 0) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, affineLinearKernel1D]
    rw [sq, Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hquad]; positivity

private lemma affineLinear_kernel_one (x y : Fin 1 → ℝ) :
    RKHS.kernel posSemidef_affineLinearKernel1D.KolmogorovSpace x y 1 =
      affineLinearKernel1D x y := by
  have : Fact (TauCeti.positiveDefiniteKernelOperator affineLinearKernel1D).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_affineLinearKernel1D⟩
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

private lemma affineLinear_kerFun_one_apply (y x : Fin 1 → ℝ) :
    RKHS.kerFun posSemidef_affineLinearKernel1D.KolmogorovSpace y 1 x =
      affineLinearKernel1D x y := by
  rw [RKHS.kerFun_apply, affineLinear_kernel_one]

private lemma affineLinear_inner_kerFun_one (x y : Fin 1 → ℝ) :
    ⟪RKHS.kerFun posSemidef_affineLinearKernel1D.KolmogorovSpace y 1,
      RKHS.kerFun posSemidef_affineLinearKernel1D.KolmogorovSpace x 1⟫_ℝ =
      affineLinearKernel1D x y := by
  rw [← RKHS.kernel_inner, affineLinear_kernel_one]
  simp

private lemma l2_opNorm_one_le_one {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  have h1 : (1 : Matrix n n ℝ).toEuclideanLin x = x := by
    apply WithLp.ofLp_injective 2; exact Matrix.one_mulVec x.ofLp
  rw [h1, one_mul]

private lemma l2_opNorm_one_eq_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    ‖(1 : Matrix n n ℝ)‖ = 1 := by
  refine le_antisymm l2_opNorm_one_le_one ?_
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [x]
    nlinarith [norm_nonneg x]
  have h1 : (1 : Matrix n n ℝ).toEuclideanLin x = x := by
    apply WithLp.ofLp_injective 2; exact Matrix.one_mulVec x.ofLp
  have hle := Matrix.norm_toEuclideanLin_le (1 : Matrix n n ℝ) x
  rw [h1, hx_norm, mul_one] at hle
  exact hle

private lemma collocationMatrix_affineLinearKernel1D_one_posDef :
    (RKHS.collocationMatrix posSemidef_affineLinearKernel1D.KolmogorovSpace
      (fun _ : Fin 1 ↦ (fun _ : Fin 1 ↦ (1 : ℝ)))).PosDef := by
  let H := posSemidef_affineLinearKernel1D.KolmogorovSpace
  let Q_hat : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (RKHS.isSymm_collocationMatrix H Q_hat).eq, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by rw [Subsingleton.elim i 0, h0]; rfl
  have hK00 : RKHS.collocationMatrix H Q_hat 0 0 = 2 := by
    rw [RKHS.collocationMatrix_apply, affineLinear_kernel_one]
    dsimp [affineLinearKernel1D, Q_hat]; norm_num
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_trivial]
  rw [hK00]
  nlinarith [sq_pos_of_ne_zero hv0]

private lemma powerFunction_affineLinearKernel1D_one (z : Fin 1 → ℝ) :
    RKHS.powerFunction posSemidef_affineLinearKernel1D.KolmogorovSpace
      (fun _ : Fin 1 ↦ (fun _ : Fin 1 ↦ (1 : ℝ))) z = |1 - z 0| / Real.sqrt 2 := by
  let H := posSemidef_affineLinearKernel1D.KolmogorovSpace
  let Q_hat : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
  have hnorm_sq : ∀ u : Fin 1 → ℝ,
      ‖RKHS.kerFun H z 1 - ∑ j : Fin 1, u j • RKHS.kerFun H (Q_hat j) 1‖ ^ 2 =
        2 * (u 0 - (1 + z 0) / 2) ^ 2 + (1 - z 0) ^ 2 / 2 := fun u ↦ by
    rw [Fin.sum_univ_one, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      affineLinear_inner_kerFun_one, affineLinear_inner_kerFun_one,
      affineLinear_inner_kerFun_one]
    dsimp [affineLinearKernel1D, Q_hat]; ring
  rw [RKHS.powerFunction_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
      ⟨fun _ ↦ (1 + z 0) / 2, ?_⟩
    dsimp only
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, sub_self, sq, mul_zero, mul_zero, zero_add,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  · refine le_csInf ⟨_, fun _ ↦ 0, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_div (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0 - (1 + z 0) / 2)])

/-- **Counterexample on genuine RKHS carriers to the printed exponent $\Lambda_{\hat{M}}[\hat{f}]$
in Equation (C.2)** at the strictly interior time $t = 1 \in (0, 2)$: for
$K(x, y) = 1 + x_0 y_0$, node $\hat{Q}_0 = (1)$, and
$\tilde{f}(x) = x - (1) \in \mathcal{H}_K^1$, the unregularized kernel interpolant is
$\hat{f} = 0$, so the printed Equation (C.2) bound with $\Lambda_{\hat{M}}[\hat{f}] = 0$ fails at
$t = 1 \in (0, 2)$ while the repaired bound with $\Lambda_{\hat{M}}[\tilde{f}] = 1$ holds. -/
theorem prop_c1_printed_exponent_counterexample :
    let H := posSemidef_affineLinearKernel1D.KolmogorovSpace
    let M_hat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L_hat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q_hat : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
    let f_tilde_rkhs : Fin 1 → H :=
      fun _ ↦ RKHS.kerFun H (fun _ ↦ 1) 1 - (2 : ℝ) • RKHS.kerFun H (fun _ ↦ 0) 1
    let f_tilde : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x 0 - 1
    let f_hat : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun z i ↦ RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_rkhs i (Q_hat j)) z
    let δ_vec : (Fin 1 → ℝ) → (Fin 1 → ℝ) := 0
    let δ : ℝ → ℝ := fun _ ↦ (1 / 10 : ℝ)
    let q_hat : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let q_tilde : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - Real.exp t
    M_hat.PosDef ∧ M_hat = L_hat * L_hatᵀ ∧ (RKHS.collocationMatrix H Q_hat).PosDef ∧
      Matrix.IsQLipschitz M_hat f_tilde ∧
      (∀ (z : Fin 1 → ℝ) (i : Fin 1), f_tilde_rkhs i z = f_tilde z i + δ_vec z i) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 2, Matrix.qNorm M_hat (δ_vec (q_hat s)) < δ s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 2, HasDerivAt q_tilde (f_tilde (q_tilde s)) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 2, HasDerivAt q_hat (f_hat (q_hat s)) s) ∧ q_tilde 0 = q_hat 0 ∧
      ((1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2) ∧
      (∫ s in (0 : ℝ)..1,
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
          vecRkhsNorm H f_tilde_rkhs + δ s) *
        Real.exp (∫ τ in s..(1 : ℝ), localLogLipschitz M_hat f_hat (q_hat τ))) <
        Matrix.qNorm M_hat (q_tilde 1 - q_hat 1) ∧
      Matrix.qNorm M_hat (q_tilde 1 - q_hat 1) ≤
        ∫ s in (0 : ℝ)..1,
          (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
            vecRkhsNorm H f_tilde_rkhs + δ s) *
          Real.exp (∫ τ in s..(1 : ℝ), localLogLipschitz M_hat f_tilde (q_hat τ)) := by
  intro H M_hat L_hat Q_hat f_tilde_rkhs f_tilde f_hat δ_vec δ q_hat q_tilde
  have hM_hat : M_hat.PosDef := Matrix.PosDef.one
  have hCholesky : M_hat = L_hat * L_hatᵀ := by simp [M_hat, L_hat]
  have hK : (RKHS.collocationMatrix H Q_hat).PosDef :=
    collocationMatrix_affineLinearKernel1D_one_posDef
  have hf_tilde_eq : f_tilde = fun z ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z + fun _ ↦ -1 := by
    ext z i; rw [Matrix.one_mulVec, Subsingleton.elim i 0]; dsimp [f_tilde]; ring
  have hf_tilde_lip : Matrix.IsQLipschitz M_hat f_tilde :=
    Matrix.isQLipschitz_iff.mpr ⟨1, Matrix.isQLipschitzWith_iff.mpr ⟨zero_le_one, fun u v ↦ by
      rw [hf_tilde_eq, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, Matrix.one_mulVec, one_mul]⟩⟩
  have hf_eval : ∀ (z : Fin 1 → ℝ) (i : Fin 1),
      f_tilde_rkhs i z = f_tilde z i + δ_vec z i := fun z i ↦ by
    dsimp [f_tilde_rkhs, f_tilde, δ_vec]
    rw [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      affineLinear_kerFun_one_apply, affineLinear_kerFun_one_apply]
    dsimp [affineLinearKernel1D]; ring
  have hf_node : ∀ i j : Fin 1, f_tilde_rkhs i (Q_hat j) = 0 := fun i j ↦ by
    rw [hf_eval (Q_hat j) i]; dsimp [f_tilde, Q_hat, δ_vec]; norm_num
  have hf_hat_zero : f_hat = fun _ ↦ 0 := by
    ext z i; dsimp [f_hat]
    rw [RKHS.kernelInterpolant_apply_eq_dotProduct]
    have hfun0 : (fun j : Fin 1 ↦ f_tilde_rkhs i (Q_hat j)) = 0 := funext (hf_node i)
    rw [hfun0, Matrix.mulVec_zero, dotProduct_zero]
  have hδ_lt : ∀ s ∈ Set.Icc (0 : ℝ) 2, Matrix.qNorm M_hat (δ_vec (q_hat s)) < δ s := fun s _ ↦ by
    dsimp [δ_vec, δ]; rw [Matrix.qNorm_zero]; norm_num
  have hq_tilde_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 2,
      HasDerivAt q_tilde (f_tilde (q_tilde s)) s := fun s _ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0]; dsimp [q_tilde, f_tilde]
    exact ((hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_exp s)).congr_deriv (by ring)
  have hq_hat_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 2,
      HasDerivAt q_hat (f_hat (q_hat s)) s := fun s _ ↦ by
    rw [hf_hat_zero]; exact hasDerivAt_const s (0 : Fin 1 → ℝ)
  have hq0 : q_tilde 0 = q_hat 0 := by ext i; dsimp [q_tilde, q_hat]; rw [Real.exp_zero, sub_self]
  have hnorm_ftilde : vecRkhsNorm H f_tilde_rkhs = Real.sqrt 2 := by
    rw [vecRkhsNorm_def, vecRkhsNormSq_def, Fin.sum_univ_one]; congr 1; dsimp [f_tilde_rkhs]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      affineLinear_inner_kerFun_one, affineLinear_inner_kerFun_one,
      affineLinear_inner_kerFun_one]
    dsimp [affineLinearKernel1D]; norm_num
  have hprod_eq_one : RKHS.powerFunction H Q_hat (fun _ ↦ 0) * ‖L_hat‖ *
      vecRkhsNorm H f_tilde_rkhs = 1 := by
    rw [powerFunction_affineLinearKernel1D_one, l2_opNorm_one_eq_one, hnorm_ftilde]
    simp only [sub_zero, abs_one, mul_one]
    exact div_mul_cancel₀ 1 (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hprinted_rhs_le :
      (∫ s in (0 : ℝ)..1,
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
          vecRkhsNorm H f_tilde_rkhs + δ s) *
        Real.exp (∫ τ in s..(1 : ℝ), localLogLipschitz M_hat f_hat (q_hat τ))) ≤ 11 / 10 := by
    have hlog_fhat : ∀ τ : ℝ, localLogLipschitz M_hat f_hat (q_hat τ) = 0 := fun τ ↦ by
      rw [hf_hat_zero, localLogLipschitz_zero]
    simp only [hlog_fhat, integral_zero, Real.exp_zero, mul_one]
    dsimp only [q_hat, δ]; rw [hprod_eq_one, integral_const, smul_eq_mul, sub_zero, one_mul]
    norm_num
  have hlhs_eq : Matrix.qNorm M_hat (q_tilde 1 - q_hat 1) = Real.exp 1 - 1 := by
    rw [Matrix.qNorm_def, Matrix.qNormSq_one]
    have hdot : dotProduct (q_tilde 1 - q_hat 1) (q_tilde 1 - q_hat 1) =
        (Real.exp 1 - 1) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, q_tilde, q_hat]; ring
    rw [hdot, Real.sqrt_sq]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_ftilde : ∀ s : ℝ, localLogLipschitz M_hat f_tilde (q_hat s) = 1 := fun s ↦ by
    rw [hf_tilde_eq, localLogLipschitz_affine_eq_matrixLogNorm]
    refine le_antisymm
      ((matrixLogNorm_le_iff Matrix.PosDef.one 1).mpr fun x ↦ by
        rw [Matrix.one_mulVec, Matrix.qInner_one, Matrix.qNormSq_one, one_mul]) ?_
    have hle := qInner_mulVec_le_matrixLogNorm Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ 1)
    have hnorm1 : Matrix.qNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) = 1 := by
      rw [Matrix.qNormSq_one]; simp [dotProduct]
    rw [Matrix.one_mulVec, ← Matrix.qNormSq_def, hnorm1, mul_one] at hle; exact hle
  have hrepaired : Matrix.qNorm M_hat (q_tilde 1 - q_hat 1) ≤
      ∫ s in (0 : ℝ)..1,
        (RKHS.powerFunction H Q_hat (q_hat s) * ‖L_hat‖ *
          vecRkhsNorm H f_tilde_rkhs + δ s) *
        Real.exp (∫ τ in s..(1 : ℝ), localLogLipschitz M_hat f_tilde (q_hat τ)) :=
    intrusive_vs_kernel_rom_error H hM_hat hCholesky f_tilde hK f_tilde_rkhs f_hat δ_vec δ
      q_tilde q_hat
      (fun s _ ↦ hasFiniteLocalLogLipschitz_of_isQLipschitz hM_hat hf_tilde_lip _)
      hq_tilde_deriv hq_hat_deriv hq0 hf_eval (fun _ _ ↦ rfl)
      (fun s hs ↦ (hδ_lt s hs).le)
      (by dsimp only [q_hat, δ]; exact intervalIntegrable_const)
      (by simp only [hlog_ftilde]; exact intervalIntegrable_const)
      ⟨zero_le_one, by norm_num⟩
  refine ⟨hM_hat, hCholesky, hK, hf_tilde_lip, hf_eval, hδ_lt, hq_tilde_deriv, hq_hat_deriv,
    hq0, ⟨zero_lt_one, by norm_num⟩, ?_, hrepaired⟩
  rw [hlhs_eq]; linarith

/-- **Non-degenerate intended-domain joint non-vacuity theorem on $n_q = \mathrm{Fin}\,2$,
$r = \mathrm{Fin}\,1$**: with non-identity weight $M = \mathrm{diag}(1, 4)$, nonzero quadratic
manifold matrix $W = [0, 1]^{\mathsf{T}}$ ($V^{\mathsf{T}} V = I$, $V^{\mathsf{T}} W = 0$),
linear FOM $A = \mathrm{diag}(-1, -3)$, and a genuine 1D Kolmogorov RKHS Kernel ROM with
$\hat{f} \ne \tilde{f}$, all error terms are strictly positive ($\alpha_P > 0$ on $[0, 1]$,
$\alpha_K > 0$ on $(0, 1]$) and Theorem 5.1 (`qm_kernel_rom_a_posteriori_error`), Corollary 5.1
(`qm_galerkin_rom_a_posteriori_error`), and Proposition B.1 (`lti_qm_rom_stability`) hold
simultaneously. -/
theorem intended_domain_joint_nonvacuity_fin_two :
    let H := posSemidef_affineLinearKernel1D.KolmogorovSpace
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -3]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let q_bar : Fin 2 → ℝ := 0
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := A.mulVec
    let Q_hat : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 1
    let f_tilde_rkhs : Fin 1 → H :=
      fun _ ↦ RKHS.kerFun H (fun _ ↦ 0) 1 - RKHS.kerFun H (fun _ ↦ 1) 1
    let f_hat : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun z i ↦ RKHS.kernelInterpolant H Q_hat (fun j ↦ f_tilde_rkhs i (Q_hat j)) z
    let δ : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), Real.exp (-3 * t)]
    let q_tilde : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-t)
    let q_hat : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * Real.exp (-t / 2) - 1
    let lam := Finset.univ.sup' Finset.univ_nonempty (isHermitian_symmPart A).eigenvalues
    M ≠ 1 ∧ W ≠ 0 ∧ M.PosDef ∧ M = L * Lᵀ ∧ Vᵀ * V = 1 ∧ Vᵀ * W = 0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q_hat (f_hat (q_hat s)) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        0 < errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat s) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 1,
        0 < errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_rkhs δ q_hat s) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm M (romReconstructionError q (qmDecoder q_bar V W) q_hat t) ≤
          (∫ s in (0 : ℝ)..t,
            (errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat s +
              errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_rkhs δ q_hat s) *
            Real.exp (∫ τ in s..t, errorBeta M f (qmDecoder q_bar V W) q_hat τ)) +
          Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f (qmDecoder q_bar V W) q_hat τ) *
            Matrix.qNorm M (romReconstructionError q (qmDecoder q_bar V W) q_hat 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm M (q t - qmDecoder q_bar V W (q_tilde t)) ≤
          (∫ s in (0 : ℝ)..t,
            errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_tilde s *
              Real.exp (∫ τ in s..t, errorBeta M f (qmDecoder q_bar V W) q_tilde τ)) +
          Real.exp (∫ τ in (0 : ℝ)..t, errorBeta M f (qmDecoder q_bar V W) q_tilde τ) *
            Matrix.qNorm M (q 0 - qmDecoder q_bar V W (q_tilde 0))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (q_tilde t)‖ ≤
          ‖A‖ * ‖W‖ *
            (∫ s in (0 : ℝ)..t, ‖WithLp.toLp 2 (vecKronecker (q_tilde s) (q_tilde s))‖ *
              Real.exp (lam * (t - s))) +
            Real.exp (lam * t) * ‖WithLp.toLp 2 (Vᵀ *ᵥ q 0)‖) := by
  intro H M L M_r L_r A V W q_bar f Q_hat f_tilde_rkhs f_hat δ q q_tilde q_hat lam
  have hM_ne : M ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 1) h; simp [M] at h11
  have hW_ne : W ≠ 0 := fun h ↦ by
    have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ ↦ X 1 (0, 0)) h
    simp [W] at h10
  have hM_pd : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_chol : M = L * Lᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, L, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hMr_pd : M_r.PosDef := Matrix.PosDef.one
  have hMr_chol : M_r = L_r * L_rᵀ := by simp [M_r, L_r]
  have hVtV : Vᵀ * V = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [V, Matrix.mul_apply]
  have hVtW : Vᵀ * W = 0 := by
    ext i p; rw [Subsingleton.elim i 0]; simp [V, W, Matrix.mul_apply]
  have hK : (RKHS.collocationMatrix H Q_hat).PosDef :=
    collocationMatrix_affineLinearKernel1D_one_posDef
  have hf_lip : Matrix.IsQLipschitz M f := Matrix.isQLipschitz_mulVec hM_pd A
  have hf_fin : ∀ z : Fin 2 → ℝ, HasFiniteLocalLogLipschitz M f z := fun z ↦
    hasFiniteLocalLogLipschitz_of_isQLipschitz hM_pd hf_lip z
  have hq_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (f (q s)) s := fun s _ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · dsimp [q, f, A]; simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero]
      exact (hasDerivAt_id s).fun_neg.exp.congr_deriv (by dsimp; ring)
    · dsimp [q, f, A]
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hlin : HasDerivAt (fun x : ℝ ↦ -3 * x) (-3) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-3 : ℝ)
      exact hlin.exp.congr_deriv (by ring)
  have hftilde_eval : ∀ (z : Fin 1 → ℝ) (i : Fin 1),
      f_tilde_rkhs i z = (Vᵀ *ᵥ f (qmDecoder q_bar V W z)) i + (0 : (Fin 1 → ℝ) → Fin 1 → ℝ) z i :=
    fun z i ↦ by
      rw [Subsingleton.elim i 0]
      dsimp [f_tilde_rkhs, q_bar, V, W, f, A]
      rw [RKHS.coe_sub, Pi.sub_apply, affineLinear_kerFun_one_apply, affineLinear_kerFun_one_apply,
        qmDecoder_def]
      simp [affineLinearKernel1D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfhat_formula : ∀ (z : Fin 1 → ℝ) (i : Fin 1), f_hat z i = -(1 + z 0) / 2 := fun z i ↦ by
    rw [Subsingleton.elim i 0]
    dsimp [f_hat]
    rw [RKHS.kernelInterpolant_apply_eq_dotProduct, dotProduct, Fin.sum_univ_one]
    have hK00 : RKHS.collocationMatrix H Q_hat 0 0 = 2 := by
      rw [RKHS.collocationMatrix_apply, affineLinear_kernel_one]
      dsimp [affineLinearKernel1D, Q_hat]; norm_num
    have hKinv : (RKHS.collocationMatrix H Q_hat)⁻¹ 0 0 = (2 : ℝ)⁻¹ := by
      have hmul := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0)
        (Matrix.nonsing_inv_mul (RKHS.collocationMatrix H Q_hat) hK.det_pos.ne'.isUnit)
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hK00] at hmul
      linarith
    have hy0 : f_tilde_rkhs 0 (Q_hat 0) = -1 := by
      rw [hftilde_eval (Q_hat 0) 0, qmDecoder_def]
      simp [q_bar, V, W, f, A, Q_hat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hKinv, hy0, affineLinear_kernel_one]
    dsimp [affineLinearKernel1D, Q_hat]; ring
  have hqhat_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q_hat (f_hat (q_hat s)) s := fun s _ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    rw [Subsingleton.elim i 0, hfhat_formula (q_hat s) 0]
    dsimp [q_hat]
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) s := by
      simpa only [neg_div, one_div] using (hasDerivAt_id' s).fun_neg.div_const (2 : ℝ)
    exact ((hlin.exp.const_mul 2).sub_const 1).congr_deriv (by ring)
  have hqtilde_deriv_lti : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt q_tilde ((Vᵀ * A * V) *ᵥ q_tilde s +
        (Vᵀ * A * W) *ᵥ vecKronecker (q_tilde s) (q_tilde s)) s := fun s _ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; rw [Subsingleton.elim i 0]
    have hrhs : ((Vᵀ * A * V) *ᵥ q_tilde s +
        (Vᵀ * A * W) *ᵥ vecKronecker (q_tilde s) (q_tilde s)) 0 = -Real.exp (-s) := by
      simp [V, A, W, q_tilde, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hrhs]; exact (hasDerivAt_id s).fun_neg.exp.congr_deriv (by dsimp; ring)
  have hqtilde_deriv_qm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt q_tilde (qmIntrusiveRomRhs q_bar V W f (q_tilde s)) s := fun s hs ↦ by
    have hrhs : qmIntrusiveRomRhs q_bar V W f (q_tilde s) =
        (Vᵀ * A * V) *ᵥ q_tilde s + (Vᵀ * A * W) *ᵥ vecKronecker (q_tilde s) (q_tilde s) := by
      ext i; rw [Subsingleton.elim i 0, qmIntrusiveRomRhs_def, qmDecoder_def]
      simp [q_bar, V, W, f, A, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hrhs]; exact hqtilde_deriv_lti s hs
  have hαP_formula : ∀ (z : ℝ → Fin 1 → ℝ) (s : ℝ),
      errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f z s =
        2 * (z s 0) ^ 2 := fun z s ↦ by
    rw [errorAlphaP_def, Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def]
    have hvec : (1 - qmDecoderJacobian V W (z s) * Vᵀ) *ᵥ f (qmDecoder q_bar V W (z s)) =
        ![0, -(z s 0) ^ 2] := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, qmDecoderJacobian_mulVec,
        qmDecoder_def]
      ext i; fin_cases i <;>
        simp [q_bar, V, W, f, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fintype.sum_prod_type, Matrix.mul_apply, vecKronecker_apply]; ring
    rw [hvec]
    have hdot : dotProduct ![0, -(z s 0) ^ 2] (M *ᵥ ![0, -(z s 0) ^ 2]) =
        (2 * (z s 0) ^ 2) ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
    rw [hdot, Real.sqrt_sq (by positivity)]
  have hqhat_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < q_hat s 0 := fun s hs ↦ by
    dsimp [q_hat]
    have he1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hmono : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-s / 2) :=
      Real.exp_le_exp.mpr (by linarith [hs.2])
    have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
  have hαP_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 < errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat s := fun s hs ↦ by
    rw [hαP_formula]; nlinarith [hqhat_pos s hs]
  have hqOp_formula : ∀ s : ℝ,
      Matrix.qOpNormFromTo M_r M (qmDecoderJacobian V W (q_hat s)) =
        Real.sqrt (1 + 16 * (q_hat s 0) ^ 2) := fun s ↦ by
    have hJ : ∀ v : Fin 1 → ℝ,
        Matrix.qNorm M (qmDecoderJacobian V W (q_hat s) *ᵥ v) =
          Real.sqrt (1 + 16 * (q_hat s 0) ^ 2) * Matrix.qNorm M_r v := fun v ↦ by
      rw [Matrix.qNorm_def, Matrix.qNorm_def, Matrix.qNormSq_def, Matrix.qInner_def,
        Matrix.qNormSq_one]
      have hdot1 : dotProduct (qmDecoderJacobian V W (q_hat s) *ᵥ v)
          (M *ᵥ (qmDecoderJacobian V W (q_hat s) *ᵥ v)) =
          (1 + 16 * (q_hat s 0) ^ 2) * (v 0) ^ 2 := by
        rw [qmDecoderJacobian_mulVec]
        simp [V, W, M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_prod_type,
          vecKronecker_apply]; ring
      have hdot2 : dotProduct v v = (v 0) ^ 2 := by simp [dotProduct, sq]
      rw [hdot1, hdot2, Real.sqrt_mul (by positivity)]
    refine le_antisymm
      (Matrix.qOpNormFromTo_le_of_forall_le (Real.sqrt_nonneg _) fun v ↦ (hJ v).le) ?_
    have hle := Matrix.qNorm_mulVec_le_qOpNormFromTo hMr_pd hM_pd.posSemidef
      (qmDecoderJacobian V W (q_hat s)) (fun _ ↦ 1)
    have h1 : Matrix.qNorm M_r (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
      rw [Matrix.qNorm_def, Matrix.qNormSq_one]; simp [dotProduct]
    rwa [hJ, h1, mul_one, mul_one] at hle
  have hnorm_ftilde : vecRkhsNorm H f_tilde_rkhs = 1 := by
    rw [vecRkhsNorm_def, vecRkhsNormSq_def, Fin.sum_univ_one]
    have h1 : ‖f_tilde_rkhs 0‖ ^ 2 = 1 := by
      dsimp [f_tilde_rkhs]
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        affineLinear_inner_kerFun_one, affineLinear_inner_kerFun_one,
        affineLinear_inner_kerFun_one]
      dsimp [affineLinearKernel1D]; norm_num
    rw [h1, Real.sqrt_one]
  have hαK_formula : ∀ s : ℝ,
      errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_rkhs δ q_hat s =
        Real.sqrt (1 + 16 * (q_hat s 0) ^ 2) * (|1 - q_hat s 0| / Real.sqrt 2) := fun s ↦ by
    rw [errorAlphaK_def, hqOp_formula, powerFunction_affineLinearKernel1D_one,
      l2_opNorm_one_eq_one, hnorm_ftilde]
    dsimp [δ]; ring
  have hαK_pos : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      0 < errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_rkhs δ q_hat s := by
    intro s hs
    rw [hαK_formula]
    have hlt1 : q_hat s 0 < 1 := by
      dsimp [q_hat]
      have hexp_lt : Real.exp (-s / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hs.1])
      linarith
    have hpos1 : 0 < Real.sqrt (1 + 16 * (q_hat s 0) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hpos2 : 0 < |1 - q_hat s 0| / Real.sqrt 2 :=
      div_pos (abs_pos.mpr (by linarith)) (Real.sqrt_pos.mpr zero_lt_two)
    exact mul_pos hpos1 hpos2
  have hqhat_cont : Continuous (fun s ↦ q_hat s 0) :=
    ((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).const_mul 2).sub continuous_const
  have hαP_qhat_int : IntervalIntegrable
      (errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat) volume 0 1 := by
    have hfun : errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_hat =
        fun s ↦ 2 * (q_hat s 0) ^ 2 := funext (hαP_formula q_hat)
    rw [hfun]; exact (continuous_const.mul (hqhat_cont.pow 2)).intervalIntegrable 0 1
  have hαP_qtilde_int : IntervalIntegrable
      (errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_tilde) volume 0 1 := by
    have hfun : errorAlphaP M (qmDecoder q_bar V W) (qmDecoderJacobian V W) V f q_tilde =
        fun s ↦ 2 * (Real.exp (-s)) ^ 2 := funext (hαP_formula q_tilde)
    rw [hfun]
    exact (continuous_const.mul
      ((Real.continuous_exp.comp continuous_neg).pow 2)).intervalIntegrable 0 1
  have hαK_int : IntervalIntegrable
      (errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_rkhs δ q_hat) volume 0 1 := by
    have hfun : errorAlphaK H M M_r L_r (qmDecoderJacobian V W) Q_hat f_tilde_rkhs δ q_hat =
        fun s ↦ Real.sqrt (1 + 16 * (q_hat s 0) ^ 2) * (|1 - q_hat s 0| / Real.sqrt 2) :=
      funext hαK_formula
    rw [hfun]
    have hcont : Continuous
        (fun s ↦ Real.sqrt (1 + 16 * (q_hat s 0) ^ 2) * (|1 - q_hat s 0| / Real.sqrt 2)) :=
      ((continuous_const.add (continuous_const.mul (hqhat_cont.pow 2))).sqrt).mul
        (((continuous_const.sub hqhat_cont).abs).div_const _)
    exact hcont.intervalIntegrable 0 1
  have hβ_const : ∀ z : ℝ → Fin 1 → ℝ,
      errorBeta M f (qmDecoder q_bar V W) z = fun _ ↦ matrixLogNorm M A := fun z ↦ by
    ext s; rw [errorBeta_def, localLogLipschitz_mulVec_eq_matrixLogNorm]
  have hq0_proj : q_tilde 0 = Vᵀ *ᵥ q 0 := by
    ext i; rw [Subsingleton.elim i 0]; simp [q_tilde, V, q, Matrix.mulVec, dotProduct]
  refine ⟨hM_ne, hW_ne, hM_pd, hM_chol, hVtV, hVtW, hqhat_deriv, hαP_pos, hαK_pos,
    fun t ht ↦ qm_kernel_rom_a_posteriori_error H hM_pd hMr_pd hMr_chol f q_bar V W hK
      f_tilde_rkhs f_hat 0 δ q q_hat (fun s _ ↦ hf_fin _) hq_deriv hqhat_deriv hftilde_eval
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [δ]) hαP_qhat_int hαK_int
      (by rw [hβ_const]; exact intervalIntegrable_const) ht,
    fun t ht ↦ qm_galerkin_rom_a_posteriori_error hM_pd f q_bar V W q q_tilde
      (fun s _ ↦ hf_fin _) hq_deriv hqtilde_deriv_qm hαP_qtilde_int
      (by rw [hβ_const]; exact intervalIntegrable_const) ht,
    fun t ht ↦ lti_qm_rom_stability A hVtV W q_tilde (q 0) hqtilde_deriv_lti hq0_proj ht⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2506_10224
