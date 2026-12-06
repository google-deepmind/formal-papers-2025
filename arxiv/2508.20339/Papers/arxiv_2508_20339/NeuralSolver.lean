module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2508_20339.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Physics-Informed Neural Network Eigenfunction Solver and Sigmoid Realization

Formalizes the continuous $L^2(\mathcal{R})$ eigenpair variational objective, the two-output
feedforward artificial neural network realization with sigmoid activations, and the empirical
collocation / reference-data PINN loss from Section 3.5 Step 5 (`\label{ml: step 5}`, lines
464–503 of `sub1.tex`) and
Supplement SM2 (`(SM2.1)`, `arXiv:2508.20339v1`) under standard Lean axioms:

1. **Continuous $L^2(\mathcal{R})$ eigenfunction objective**: `contEigenpairObjective`,
   nonnegativity, exact real/imaginary operator-residual norm-squared splits
   `norm_sq_forwardOpC_sub_eigenvalue` and `norm_sq_backwardOpC_sub_eigenvalue`, global minimality
   `isMinOn_contEigenpairObjective_of_exact`, and exact zero-objective characterization on
   nondegenerate rectangular domains `contEigenpairObjective_rectBox_eq_zero_iff`.
2. **Two-output feedforward ANN realization with `Real.sigmoid`**: `annRealizeRe`, `annRealizeIm`,
   `annRealizeComplex`, arbitrary-order smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`) via
   `ContDiff.sigmoid` and `NeuralNetwork.ANN.contDiff_realizeAt`, and automatic $C^2$ eigenpair
   certification (`isForwardEigenpair_annRealizeComplex_sigmoid`,
   `isBackwardEigenpair_annRealizeComplex_sigmoid`).
3. **Empirical PINN collocation loss**: `eigenpairResidualOp`, `annEigenpairLoss`, exact bridge to
   `NeuralNetwork.pinnDataLoss` (`w_p = 1`, `w_b = 0`, `w_d = 1`), exact four-sum real/imaginary
   decomposition for both `forwardOpC` and `backwardOpC`, zero-loss characterization
   `annEigenpairLoss_eq_zero_iff`, global optimality `isMinOn_annEigenpairLoss_of_exact`, and
   strict positivity on the trivial zero function `annEigenpairLoss_zero_pos`.
4. **SM2 feedforward network witnesses and Step 5 data-loss point-argument discrepancy**:
   `sm2ArchitectureANN`, `sm2_sigmoid_ann_witness`, and `erratum_step5_data_loss_point_mismatch`.

## Source correspondence

Anchored to `sub1.tex` and Supplement SM2 (`arXiv:2508.20339v1`):

- Continuous $L^2(\mathcal{R})$ objective (`\label{eq: ml : object}`, lines 470–482):
  `contEigenpairObjective`, `contEigenpairObjective_nonneg`, `norm_sq_forwardOpC_sub_eigenvalue`,
  `norm_sq_backwardOpC_sub_eigenvalue`, `contEigenpairObjective_eq_zero_of_exact`,
  `isMinOn_contEigenpairObjective_of_exact`, `contEigenpairObjective_rectBox_eq_zero_iff`.
- Two-output feedforward network with sigmoid hidden layers and linear output layer (Supplement SM2
  `(SM2.1)` and `sub1.tex` line 484): `annRealizeRe`, `annRealizeIm`, `annRealizeComplex`,
  `contDiff_sigmoid`, `contDiff_annRealizeRe_sigmoid`, `contDiff_annRealizeIm_sigmoid`,
  `contDiff_annRealizeComplex_sigmoid`, `isForwardEigenpair_annRealizeComplex_sigmoid`,
  `isBackwardEigenpair_annRealizeComplex_sigmoid`, `sm2ArchitectureANN`, `sm2_sigmoid_ann_witness`.
- Empirical PINN loss and trivial-eigenfunction exclusion (`sub1.tex`, lines 199, 480–499, 782):
  `eigenpairResidualOp`, `annEigenpairLoss`, `annEigenpairLoss_eq_pinnDataLoss`,
  `annEigenpairLoss_nonneg`, `annEigenpairLoss_forwardOpC_re_im`,
  `annEigenpairLoss_backwardOpC_re_im`, `annEigenpairLoss_forwardOpC_ann`,
  `annEigenpairLoss_backwardOpC_ann`, `annEigenpairLoss_eq_zero_iff`,
  `isMinOn_annEigenpairLoss_of_exact`, `physicsLoss_eigenpairResidualOp_forwardOpC_zero`,
  `physicsLoss_eigenpairResidualOp_backwardOpC_zero`, `annEigenpairLoss_zero_pos`.

## Formalization Notes

In Section 3.5 (`sub1.tex`, line 492, `arXiv:2508.20339v1`), the last two training-data sums of
$J_{\mathscr{L}}(\chi)$ write $\mathcal{N}^R(\mathbf{y}_j; \chi) - \Re[\tilde{U}_{\lambda_n}
(\mathbf{x}_i)]$ and $\mathcal{N}^I(\mathbf{y}_j; \chi) - \Im[\tilde{U}_{\lambda_n}(\mathbf{x}_i)]$
with an unbound collocation point $\mathbf{y}_j$ inside a sum over $i = 1, \dots, N_x$, whereas
the surrounding text (lines 483 and 499) specifies evaluating the network at the training points
$\mathbf{x}_i \in \mathcal{X}$. Whenever two training targets differ (`U_tilde 0 ≠ U_tilde 1`),
evaluating $U$ at any single point $y_j$ makes the literal two-point sum strictly positive for
every function $U$, whereas `NeuralNetwork.dataLoss` evaluated at `X_pts i` vanishes on exact
interpolants (`erratum_step5_data_loss_point_mismatch`).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory Matrix Set Filter Topology

section ContinuousEigenpairObjective
variable {n m : ℕ}

/-- Continuous $L^2(R)$ variational objective
$\int_R \|\mathscr{L}[U](x) - \lambda U(x)\|^2\,dx + \int_R \|U(x) - \tilde{U}(x)\|^2\,dx$. -/
noncomputable def contEigenpairObjective (R : Set (EuclideanSpace ℝ (Fin n)))
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) (U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  (∫ x in R, ‖L_op U x - lam * U x‖ ^ 2) + (∫ x in R, ‖U x - U_tilde x‖ ^ 2)
lemma contEigenpairObjective_def (R : Set (EuclideanSpace ℝ (Fin n)))
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) (U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ) :
    contEigenpairObjective R L_op lam U_tilde U =
      (∫ x in R, ‖L_op U x - lam * U x‖ ^ 2) + (∫ x in R, ‖U x - U_tilde x‖ ^ 2) := by rfl
@[simp, grind =] lemma contEigenpairObjective_apply (R : Set (EuclideanSpace ℝ (Fin n)))
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) (U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ) :
    contEigenpairObjective R L_op lam U_tilde U =
      (∫ x in R, ‖L_op U x - lam * U x‖ ^ 2) + (∫ x in R, ‖U x - U_tilde x‖ ^ 2) := by rfl

/-- Nonnegativity of `contEigenpairObjective`. -/
theorem contEigenpairObjective_nonneg (R : Set (EuclideanSpace ℝ (Fin n)))
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) (U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ contEigenpairObjective R L_op lam U_tilde U := by
  rw [contEigenpairObjective_apply]
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma complex_eigenresidual_norm_sq (lR lI μ ω uR uI : ℝ) :
    ‖((lR : ℂ) + Complex.I * (lI : ℂ)) -
        ((μ : ℂ) + Complex.I * (ω : ℂ)) * ((uR : ℂ) + Complex.I * (uI : ℂ))‖ ^ 2 =
      (lR - μ * uR + ω * uI) ^ 2 + (lI - μ * uI - ω * uR) ^ 2 := by
  rw [complex_norm_sq_eq_re_sq_add_im_sq]; simp; ring

/-- Exact real and imaginary decomposition of the squared complex Fokker–Planck eigenresidual norm
$\|\mathcal{L}[u^R + i u^I](x) - (\mu + i\omega)(u^R(x) + i u^I(x))\|^2$. -/
theorem norm_sq_forwardOpC_sub_eigenvalue
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ ω : ℝ) (uR uI : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖forwardOpC f g (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) x -
        ((μ : ℂ) + Complex.I * (ω : ℂ)) * ((uR x : ℂ) + Complex.I * (uI x : ℂ))‖ ^ 2 =
      (forwardOp f g uR x - μ * uR x + ω * uI x) ^ 2 +
        (forwardOp f g uI x - μ * uI x - ω * uR x) ^ 2 := by
  rw [forwardOpC_of_re_im]; exact complex_eigenresidual_norm_sq _ _ _ _ _ _

/-- Exact real and imaginary decomposition of the squared complex Koopman eigenresidual norm
$\|\mathcal{L}^\dagger[u^R + i u^I](x) - (\mu + i\omega)(u^R(x) + i u^I(x))\|^2$. -/
theorem norm_sq_backwardOpC_sub_eigenvalue
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ ω : ℝ) (uR uI : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖backwardOpC f g (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) x -
        ((μ : ℂ) + Complex.I * (ω : ℂ)) * ((uR x : ℂ) + Complex.I * (uI x : ℂ))‖ ^ 2 =
      (backwardOp f g uR x - μ * uR x + ω * uI x) ^ 2 +
        (backwardOp f g uI x - μ * uI x - ω * uR x) ^ 2 := by
  rw [backwardOpC_of_re_im]; exact complex_eigenresidual_norm_sq _ _ _ _ _ _

/-- Any function $U$ satisfying $\mathscr{L}[U] = \lambda U$ and $U = \tilde{U}$ pointwise on $R$
has zero `contEigenpairObjective`. -/
theorem contEigenpairObjective_eq_zero_of_exact (R : Set (EuclideanSpace ℝ (Fin n)))
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) {U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ}
    (hL : ∀ x ∈ R, L_op U x = lam * U x) (hU : ∀ x ∈ R, U x = U_tilde x) :
    contEigenpairObjective R L_op lam U_tilde U = 0 := by
  rw [contEigenpairObjective_apply,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hL x hx],
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hU x hx], add_zero]

/-- Any function $U$ satisfying $\mathscr{L}[U] = \lambda U$ and $U = \tilde{U}$ pointwise on $R$
is a global minimizer (`IsMinOn ... Set.univ`) of `contEigenpairObjective`. -/
theorem isMinOn_contEigenpairObjective_of_exact (R : Set (EuclideanSpace ℝ (Fin n)))
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) {U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ}
    (hL : ∀ x ∈ R, L_op U x = lam * U x) (hU : ∀ x ∈ R, U x = U_tilde x) :
    IsMinOn (contEigenpairObjective R L_op lam U_tilde) Set.univ U := fun V _ ↦ by
  rw [contEigenpairObjective_eq_zero_of_exact R L_op lam hL hU]
  exact contEigenpairObjective_nonneg R L_op lam U_tilde V

private lemma setIntegral_rectBox_eq_zero_iff_of_nonneg {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : ContinuousOn g (rectBox a b))
    (hg_nonneg : ∀ x ∈ rectBox a b, 0 ≤ g x) :
    (∫ x in rectBox a b, g x) = 0 ↔ ∀ x ∈ rectBox a b, g x = 0 := by
  refine ⟨fun hint0 x₀ hx₀ ↦ ?_, setIntegral_eq_zero_of_forall_eq_zero⟩
  by_contra hx₀_ne
  have hgx₀ : 0 < g x₀ := lt_of_le_of_ne (hg_nonneg x₀ hx₀) (Ne.symm hx₀_ne)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ :=
    Metric.continuousOn_iff.mp hg_cont x₀ hx₀ (g x₀ / 2) (half_pos hgx₀)
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
  let t : ℝ := min (1 / 2) (δ / (2 * (‖c - x₀‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y₁ : EuclideanSpace ℝ (Fin n) := x₀ + t • (c - x₀)
  have hy₁_int : y₁ ∈ interior (rectBox a b) := by
    rw [interior_rectBox]; intro i
    have hx₀i := mem_rectBox_iff.mp hx₀ i
    have hbi := hab i
    have hy₁i : y₁ i = (1 - t) * x₀ i + t * ((a i + b i) / 2) := by
      simp [y₁, c, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
    rw [hy₁i]; exact ⟨by nlinarith, by nlinarith⟩
  have hy₁_ball : y₁ ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, show y₁ - x₀ = t • (c - x₀) by dsimp [y₁]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ / (2 * (‖c - x₀‖ + 1)) := min_le_right _ _
    have hmul : t * (‖c - x₀‖ + 1) ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ ‖c - x₀‖ + 1)
      calc t * (‖c - x₀‖ + 1) ≤ δ / (2 * (‖c - x₀‖ + 1)) * (‖c - x₀‖ + 1) := this
        _ = δ / 2 := by field_simp
    nlinarith [norm_nonneg (c - x₀)]
  let V : Set (EuclideanSpace ℝ (Fin n)) := interior (rectBox a b) ∩ Metric.ball x₀ δ
  have hV_open : IsOpen V := isOpen_interior.inter Metric.isOpen_ball
  have hV_sub : V ⊆ rectBox a b := Set.inter_subset_left.trans interior_subset
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨y₁, hy₁_int, hy₁_ball⟩
  have hV_lt_top : volume V < ⊤ :=
    (measure_mono hV_sub).trans_lt (isCompact_rectBox a b).measure_lt_top
  have hV_real_pos : 0 < volume.real V := ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
  have hg_int : IntegrableOn g (rectBox a b) volume :=
    hg_cont.integrableOn_compact (isCompact_rectBox a b)
  have hlb_V : ∀ y ∈ V, g x₀ / 2 ≤ g y := fun y hy ↦ by
    have hd := Real.dist_eq (g y) (g x₀) ▸ hδ_spec y (hV_sub hy) hy.2
    linarith [(abs_lt.mp hd).1]
  have hint_V : volume.real V * (g x₀ / 2) ≤ ∫ y in V, g y := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hV_lt_top.ne) (hg_int.mono_set hV_sub)
      hV_open.measurableSet hlb_V
  have hint_box : ∫ y in V, g y ≤ ∫ y in rectBox a b, g y :=
    setIntegral_mono_set hg_int
      ((ae_restrict_iff' (measurableSet_rectBox a b)).mpr (Filter.Eventually.of_forall hg_nonneg))
      (Filter.Eventually.of_forall hV_sub)
  linarith [(mul_pos hV_real_pos (half_pos hgx₀)).trans_le (hint_V.trans hint_box)]

/-- On a nondegenerate box `rectBox a b` (`∀ i, a i < b i`), when `L_op U`, `U`, and `U_tilde` are
continuous on `rectBox a b`, `contEigenpairObjective` vanishes if and only if `L_op U x = lam * U x`
and `U x = U_tilde x` hold at every point `x ∈ rectBox a b`. -/
theorem contEigenpairObjective_rectBox_eq_zero_iff {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ}
    {lam : ℂ} {U_tilde U : EuclideanSpace ℝ (Fin n) → ℂ}
    (hL_cont : ContinuousOn (L_op U) (rectBox a b))
    (hU_cont : ContinuousOn U (rectBox a b)) (hUt_cont : ContinuousOn U_tilde (rectBox a b)) :
    contEigenpairObjective (rectBox a b) L_op lam U_tilde U = 0 ↔
      (∀ x ∈ rectBox a b, L_op U x = lam * U x) ∧ (∀ x ∈ rectBox a b, U x = U_tilde x) := by
  have hc1 : ContinuousOn (fun x ↦ ‖L_op U x - lam * U x‖ ^ 2) (rectBox a b) :=
    ((hL_cont.sub (continuousOn_const.mul hU_cont)).norm).pow 2
  have hc2 : ContinuousOn (fun x ↦ ‖U x - U_tilde x‖ ^ 2) (rectBox a b) :=
    ((hU_cont.sub hUt_cont).norm).pow 2
  rw [contEigenpairObjective_apply,
    add_eq_zero_iff_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _),
    setIntegral_rectBox_eq_zero_iff_of_nonneg hab hc1 fun _ _ ↦ sq_nonneg _,
    setIntegral_rectBox_eq_zero_iff_of_nonneg hab hc2 fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end ContinuousEigenpairObjective

section SigmoidNetworkRealization
variable {n m : ℕ}

/-- Real-part output $\mathcal{N}^R(x; \chi)$ of a two-output feedforward `NeuralNetwork.ANN`. -/
def annRealizeRe (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n) (hout : Φ.outDim = 2)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Φ.realizeAt act hin hout x.ofLp 0
lemma annRealizeRe_def (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) :
    annRealizeRe Φ act hin hout = fun x ↦ Φ.realizeAt act hin hout x.ofLp 0 := by rfl
@[simp, grind =] lemma annRealizeRe_apply (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin n)) :
    annRealizeRe Φ act hin hout x = Φ.realizeAt act hin hout x.ofLp 0 := by rfl

/-- Imaginary-part output $\mathcal{N}^I(x; \chi)$ of a two-output feedforward `ANN`. -/
def annRealizeIm (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n) (hout : Φ.outDim = 2)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Φ.realizeAt act hin hout x.ofLp 1
lemma annRealizeIm_def (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) :
    annRealizeIm Φ act hin hout = fun x ↦ Φ.realizeAt act hin hout x.ofLp 1 := by rfl
@[simp, grind =] lemma annRealizeIm_apply (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin n)) :
    annRealizeIm Φ act hin hout x = Φ.realizeAt act hin hout x.ofLp 1 := by rfl

/-- Complex eigenfunction realization $\mathcal{N}^R(x; \chi) + i \mathcal{N}^I(x; \chi)$ of a
two-output feedforward `NeuralNetwork.ANN` on `EuclideanSpace ℝ (Fin n)`. -/
def annRealizeComplex (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (annRealizeRe Φ act hin hout x : ℂ) + Complex.I * (annRealizeIm Φ act hin hout x : ℂ)
lemma annRealizeComplex_def (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) :
    annRealizeComplex Φ act hin hout = fun x ↦
      (annRealizeRe Φ act hin hout x : ℂ) + Complex.I * (annRealizeIm Φ act hin hout x : ℂ) := by
  rfl
@[simp, grind =] lemma annRealizeComplex_apply (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = n) (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin n)) :
    annRealizeComplex Φ act hin hout x =
      (annRealizeRe Φ act hin hout x : ℂ) + Complex.I * (annRealizeIm Φ act hin hout x : ℂ) := by
  rfl

/-- Real part of `annRealizeComplex` recovers `annRealizeRe`. -/
lemma re_annRealizeComplex (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin n)) :
    (annRealizeComplex Φ act hin hout x).re = annRealizeRe Φ act hin hout x := by simp

/-- Imaginary part of `annRealizeComplex` recovers `annRealizeIm`. -/
lemma im_annRealizeComplex (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) (x : EuclideanSpace ℝ (Fin n)) :
    (annRealizeComplex Φ act hin hout x).im = annRealizeIm Φ act hin hout x := by simp

/-- $C^k$ regularity of `annRealizeRe` for any $C^k$ scalar activation function `act`. -/
theorem contDiff_annRealizeRe (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {act : ℝ → ℝ}
    (ha : ContDiff ℝ k act) (hin : Φ.inDim = n) (hout : Φ.outDim = 2) :
    ContDiff ℝ k (annRealizeRe Φ act hin hout) := by
  rw [annRealizeRe_def]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2) (E := fun _ ↦ ℝ)))

/-- $C^k$ regularity of `annRealizeIm` for any $C^k$ scalar activation function `act`. -/
theorem contDiff_annRealizeIm (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {act : ℝ → ℝ}
    (ha : ContDiff ℝ k act) (hin : Φ.inDim = n) (hout : Φ.outDim = 2) :
    ContDiff ℝ k (annRealizeIm Φ act hin hout) := by
  rw [annRealizeIm_def]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2) (E := fun _ ↦ ℝ)))

/-- $C^k$ regularity of `annRealizeComplex` for any $C^k$ scalar activation function `act`. -/
theorem contDiff_annRealizeComplex (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {act : ℝ → ℝ}
    (ha : ContDiff ℝ k act) (hin : Φ.inDim = n) (hout : Φ.outDim = 2) :
    ContDiff ℝ k (annRealizeComplex Φ act hin hout) := by
  rw [annRealizeComplex_def]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_annRealizeRe Φ ha hin hout)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_annRealizeIm Φ ha hin hout)))

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`, including real-analytic `k = ⊤`) of
`Real.sigmoid`. -/
theorem contDiff_sigmoid {k : WithTop ℕ∞} : ContDiff ℝ k Real.sigmoid :=
  (contDiff_id.sigmoid).of_le le_top

/-- Arbitrary-order smoothness of `annRealizeRe` with `Real.sigmoid` activation. -/
theorem contDiff_annRealizeRe_sigmoid (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) {k : WithTop ℕ∞} :
    ContDiff ℝ k (annRealizeRe Φ Real.sigmoid hin hout) :=
  contDiff_annRealizeRe Φ contDiff_sigmoid hin hout

/-- Arbitrary-order smoothness of `annRealizeIm` with `Real.sigmoid` activation. -/
theorem contDiff_annRealizeIm_sigmoid (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) {k : WithTop ℕ∞} :
    ContDiff ℝ k (annRealizeIm Φ Real.sigmoid hin hout) :=
  contDiff_annRealizeIm Φ contDiff_sigmoid hin hout

/-- Arbitrary-order smoothness of `annRealizeComplex` with `Real.sigmoid` activation. -/
theorem contDiff_annRealizeComplex_sigmoid (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) {k : WithTop ℕ∞} :
    ContDiff ℝ k (annRealizeComplex Φ Real.sigmoid hin hout) :=
  contDiff_annRealizeComplex Φ contDiff_sigmoid hin hout

/-- Any two-output `Real.sigmoid` `ANN` not identically zero on `Ω` that satisfies the forward
eigenvalue equation on `Ω` automatically forms a $C^2$ `IsForwardEigenpair`. -/
theorem isForwardEigenpair_annRealizeComplex_sigmoid (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ}
    (hne : ∃ x ∈ Ω, annRealizeComplex Φ Real.sigmoid hin hout x ≠ 0)
    (heq : ∀ x ∈ Ω, forwardOpC f g (annRealizeComplex Φ Real.sigmoid hin hout) x =
      lam * annRealizeComplex Φ Real.sigmoid hin hout x) :
    IsForwardEigenpair f g Ω lam (annRealizeComplex Φ Real.sigmoid hin hout) :=
  (isForwardEigenpair_iff f g Ω lam _).mpr
    ⟨(contDiff_annRealizeComplex_sigmoid Φ hin hout).contDiffOn, hne, heq⟩

/-- Any two-output `Real.sigmoid` `ANN` not identically zero on `Ω` that satisfies the backward
eigenvalue equation on `Ω` automatically forms a $C^2$ `IsBackwardEigenpair`. -/
theorem isBackwardEigenpair_annRealizeComplex_sigmoid (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n)
    (hout : Φ.outDim = 2) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam : ℂ}
    (hne : ∃ x ∈ Ω, annRealizeComplex Φ Real.sigmoid hin hout x ≠ 0)
    (heq : ∀ x ∈ Ω, backwardOpC f g (annRealizeComplex Φ Real.sigmoid hin hout) x =
      lam * annRealizeComplex Φ Real.sigmoid hin hout x) :
    IsBackwardEigenpair f g Ω lam (annRealizeComplex Φ Real.sigmoid hin hout) :=
  (isBackwardEigenpair_iff f g Ω lam _).mpr
    ⟨(contDiff_annRealizeComplex_sigmoid Φ hin hout).contDiffOn, hne, heq⟩

end SigmoidNetworkRealization

section EmpiricalCollocationLoss
variable {n m N_y N_x : ℕ}

/-- Eigenpair PDE residual operator $U \mapsto (\mathscr{L}[U] - \lambda U)$. -/
def eigenpairResidualOp (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) (U : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  L_op U x - lam * U x
lemma eigenpairResidualOp_def
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (U : EuclideanSpace ℝ (Fin n) → ℂ) :
    eigenpairResidualOp L_op lam U = fun x ↦ L_op U x - lam * U x := by rfl
@[simp, grind =] lemma eigenpairResidualOp_apply
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (U : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    eigenpairResidualOp L_op lam U x = L_op U x - lam * U x := by rfl

/-- Empirical PINN eigenpair loss combining physics collocation over `Y_pts` and reference-data
fitting over `X_pts` without explicit boundary conditions. -/
noncomputable def annEigenpairLoss
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (U : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  NeuralNetwork.physicsLoss (eigenpairResidualOp L_op lam) 0 Y_pts U +
    NeuralNetwork.dataLoss X_pts U_tilde U
lemma annEigenpairLoss_def (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (lam : ℂ) (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n))
    (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n)) (U_tilde : Fin N_x → ℂ) :
    annEigenpairLoss L_op lam Y_pts X_pts U_tilde = fun U ↦
      NeuralNetwork.physicsLoss (eigenpairResidualOp L_op lam) 0 Y_pts U +
        NeuralNetwork.dataLoss X_pts U_tilde U := by rfl
@[simp, grind =] lemma annEigenpairLoss_apply
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (U : EuclideanSpace ℝ (Fin n) → ℂ) :
    annEigenpairLoss L_op lam Y_pts X_pts U_tilde U =
      NeuralNetwork.physicsLoss (eigenpairResidualOp L_op lam) 0 Y_pts U +
        NeuralNetwork.dataLoss X_pts U_tilde U := by rfl

/-- Exact compatibility with `NeuralNetwork.pinnDataLoss` at weights `w_p = 1`, `w_b = 0`,
`w_d = 1` (reflecting replacement of explicit boundary conditions by reference data). -/
theorem annEigenpairLoss_eq_pinnDataLoss {ι_b B : Type*} [Fintype ι_b] [SeminormedAddCommGroup B]
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (B_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → B)
    (φ : EuclideanSpace ℝ (Fin n) → B) (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (U : EuclideanSpace ℝ (Fin n) → ℂ) :
    annEigenpairLoss L_op lam Y_pts X_pts U_tilde U =
      NeuralNetwork.pinnDataLoss 1 0 1 (eigenpairResidualOp L_op lam) 0 B_op φ
        Y_pts pts_b X_pts U_tilde U := by
  rw [annEigenpairLoss_apply, NeuralNetwork.pinnDataLoss_def, NeuralNetwork.pinnLoss_def]; ring

/-- Nonnegativity of `annEigenpairLoss`. -/
theorem annEigenpairLoss_nonneg
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (U : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ annEigenpairLoss L_op lam Y_pts X_pts U_tilde U :=
  add_nonneg (NeuralNetwork.physicsLoss_nonneg _ _ _ _) (NeuralNetwork.dataLoss_nonneg _ _ _)

private lemma dataLoss_re_im_eq (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (uR uI : EuclideanSpace ℝ (Fin n) → ℝ) :
    NeuralNetwork.dataLoss X_pts U_tilde (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) =
      (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uR (X_pts i) - (U_tilde i).re) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uI (X_pts i) - (U_tilde i).im) ^ 2) := by
  rw [NeuralNetwork.dataLoss_def, Fintype.card_fin]
  have hterm : ∀ i : Fin N_x,
      ‖((uR (X_pts i) : ℂ) + Complex.I * (uI (X_pts i) : ℂ)) - U_tilde i‖ ^ 2 =
        (uR (X_pts i) - (U_tilde i).re) ^ 2 + (uI (X_pts i) - (U_tilde i).im) ^ 2 := fun i ↦ by
    rw [complex_norm_sq_eq_re_sq_add_im_sq]; simp
  simp_rw [hterm, Finset.sum_add_distrib]; ring

/-- Exact four-sum real and imaginary decomposition of `annEigenpairLoss` for `forwardOpC`. -/
theorem annEigenpairLoss_forwardOpC_re_im
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (μ ω : ℝ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (uR uI : EuclideanSpace ℝ (Fin n) → ℝ) :
    annEigenpairLoss (forwardOpC f g) ((μ : ℂ) + Complex.I * (ω : ℂ)) Y_pts X_pts U_tilde
        (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) =
      (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (forwardOp f g uR (Y_pts j) - μ * uR (Y_pts j) + ω * uI (Y_pts j)) ^ 2) +
        (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (forwardOp f g uI (Y_pts j) - μ * uI (Y_pts j) - ω * uR (Y_pts j)) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uR (X_pts i) - (U_tilde i).re) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uI (X_pts i) - (U_tilde i).im) ^ 2) := by
  rw [annEigenpairLoss_apply, dataLoss_re_im_eq, NeuralNetwork.physicsLoss_def, Fintype.card_fin]
  simp only [NeuralNetwork.physicsResidual_apply, Pi.zero_apply, sub_zero,
    eigenpairResidualOp_apply, norm_sq_forwardOpC_sub_eigenvalue, Finset.sum_add_distrib]; ring

/-- Exact four-sum real and imaginary decomposition of `annEigenpairLoss` for `backwardOpC`. -/
theorem annEigenpairLoss_backwardOpC_re_im
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (μ ω : ℝ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (uR uI : EuclideanSpace ℝ (Fin n) → ℝ) :
    annEigenpairLoss (backwardOpC f g) ((μ : ℂ) + Complex.I * (ω : ℂ)) Y_pts X_pts U_tilde
        (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) =
      (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (backwardOp f g uR (Y_pts j) - μ * uR (Y_pts j) + ω * uI (Y_pts j)) ^ 2) +
        (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (backwardOp f g uI (Y_pts j) - μ * uI (Y_pts j) - ω * uR (Y_pts j)) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uR (X_pts i) - (U_tilde i).re) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uI (X_pts i) - (U_tilde i).im) ^ 2) := by
  rw [annEigenpairLoss_apply, dataLoss_re_im_eq, NeuralNetwork.physicsLoss_def, Fintype.card_fin]
  simp only [NeuralNetwork.physicsResidual_apply, Pi.zero_apply, sub_zero,
    eigenpairResidualOp_apply, norm_sq_backwardOpC_sub_eigenvalue, Finset.sum_add_distrib]; ring

/-- Four-sum decomposition of `annEigenpairLoss` on a two-output `ANN` for `forwardOpC`. -/
theorem annEigenpairLoss_forwardOpC_ann (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = n) (hout : Φ.outDim = 2)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (μ ω : ℝ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) :
    let uR := annRealizeRe Φ act hin hout
    let uI := annRealizeIm Φ act hin hout
    annEigenpairLoss (forwardOpC f g) ((μ : ℂ) + Complex.I * (ω : ℂ)) Y_pts X_pts U_tilde
        (annRealizeComplex Φ act hin hout) =
      (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (forwardOp f g uR (Y_pts j) - μ * uR (Y_pts j) + ω * uI (Y_pts j)) ^ 2) +
        (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (forwardOp f g uI (Y_pts j) - μ * uI (Y_pts j) - ω * uR (Y_pts j)) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uR (X_pts i) - (U_tilde i).re) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uI (X_pts i) - (U_tilde i).im) ^ 2) := by
  rw [annRealizeComplex_def]
  exact annEigenpairLoss_forwardOpC_re_im f g μ ω Y_pts X_pts U_tilde _ _

/-- Four-sum decomposition of `annEigenpairLoss` on a two-output `ANN` for `backwardOpC`. -/
theorem annEigenpairLoss_backwardOpC_ann (Φ : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : Φ.inDim = n) (hout : Φ.outDim = 2)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (μ ω : ℝ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) :
    let uR := annRealizeRe Φ act hin hout
    let uI := annRealizeIm Φ act hin hout
    annEigenpairLoss (backwardOpC f g) ((μ : ℂ) + Complex.I * (ω : ℂ)) Y_pts X_pts U_tilde
        (annRealizeComplex Φ act hin hout) =
      (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (backwardOp f g uR (Y_pts j) - μ * uR (Y_pts j) + ω * uI (Y_pts j)) ^ 2) +
        (1 / (N_y : ℝ)) * (∑ j : Fin N_y,
          (backwardOp f g uI (Y_pts j) - μ * uI (Y_pts j) - ω * uR (Y_pts j)) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uR (X_pts i) - (U_tilde i).re) ^ 2) +
        (1 / (N_x : ℝ)) * (∑ i : Fin N_x, (uI (X_pts i) - (U_tilde i).im) ^ 2) := by
  rw [annRealizeComplex_def]
  exact annEigenpairLoss_backwardOpC_re_im f g μ ω Y_pts X_pts U_tilde _ _

/-- On nonempty collocation and training sets (`0 < N_y`, `0 < N_x`), `annEigenpairLoss` vanishes
if and only if `L_op U (Y_pts j) = lam * U (Y_pts j)` for all `j` and `U (X_pts i) = U_tilde i`
for all `i`. -/
theorem annEigenpairLoss_eq_zero_iff (hNy : 0 < N_y) (hNx : 0 < N_x)
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) (U : EuclideanSpace ℝ (Fin n) → ℂ) :
    annEigenpairLoss L_op lam Y_pts X_pts U_tilde U = 0 ↔
      (∀ j : Fin N_y, L_op U (Y_pts j) = lam * U (Y_pts j)) ∧
      (∀ i : Fin N_x, U (X_pts i) = U_tilde i) := by
  have hne_y : Nonempty (Fin N_y) := Fin.pos_iff_nonempty.mp hNy
  have hne_x : Nonempty (Fin N_x) := Fin.pos_iff_nonempty.mp hNx
  rw [annEigenpairLoss_apply,
    add_eq_zero_iff_of_nonneg (NeuralNetwork.physicsLoss_nonneg _ _ _ _)
      (NeuralNetwork.dataLoss_nonneg _ _ _),
    NeuralNetwork.physicsLoss_eq_zero_iff, NeuralNetwork.dataLoss_eq_zero_iff]
  simp only [eigenpairResidualOp_apply, Pi.zero_apply, sub_eq_zero]

/-- Any function $U$ satisfying the discrete eigenvalue equations on `Y_pts` and matching `U_tilde`
on `X_pts` is a global minimizer (`IsMinOn ... Set.univ`) of `annEigenpairLoss`. -/
theorem isMinOn_annEigenpairLoss_of_exact
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    (U_tilde : Fin N_x → ℂ) {U : EuclideanSpace ℝ (Fin n) → ℂ}
    (hY : ∀ j : Fin N_y, L_op U (Y_pts j) = lam * U (Y_pts j))
    (hX : ∀ i : Fin N_x, U (X_pts i) = U_tilde i) :
    IsMinOn (annEigenpairLoss L_op lam Y_pts X_pts U_tilde) Set.univ U := fun V _ ↦ by
  rw [annEigenpairLoss_apply,
    NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ Y_pts fun j ↦ by
      simp [eigenpairResidualOp_apply, hY j],
    NeuralNetwork.dataLoss_eq_zero_of_exact X_pts U_tilde hX, add_zero]
  exact annEigenpairLoss_nonneg L_op lam Y_pts X_pts U_tilde V

/-- Without reference data, the `forwardOpC` physics loss vanishes on `U = 0`. -/
theorem physicsLoss_eigenpairResidualOp_forwardOpC_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) :
    NeuralNetwork.physicsLoss (eigenpairResidualOp (forwardOpC f g) lam) 0 Y_pts 0 = 0 := by
  refine NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ Y_pts fun j ↦ ?_
  rw [eigenpairResidualOp_apply]
  change forwardOpC f g (fun _ ↦ ((0 : ℝ) : ℂ)) (Y_pts j) - lam * 0 = 0
  rw [forwardOpC_ofReal, show forwardOp f g (fun _ ↦ 0) (Y_pts j) = 0 by
    simp [forwardOp_apply, mul_zero, show ∀ k : Fin n,
      coordDeriv k (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 from
      fun _ ↦ funext fun _ ↦ by simp [coordDeriv_apply]]]; simp

/-- Without reference data, the `backwardOpC` physics loss vanishes on `U = 0`. -/
theorem physicsLoss_eigenpairResidualOp_backwardOpC_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) :
    NeuralNetwork.physicsLoss (eigenpairResidualOp (backwardOpC f g) lam) 0 Y_pts 0 = 0 :=
  NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ Y_pts fun j ↦ by
    change backwardOpC f g (fun _ ↦ 0) (Y_pts j) - lam * 0 = 0
    rw [backwardOpC_const]; simp

/-- Nonvanishing reference data (`∃ i, U_tilde i ≠ 0` on `0 < N_x`) strictly penalizes the trivial
zero function `U = 0` (`0 < annEigenpairLoss ... 0`), excluding trivial zero solutions. -/
theorem annEigenpairLoss_zero_pos (hNx : 0 < N_x)
    (L_op : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) (lam : ℂ)
    (Y_pts : Fin N_y → EuclideanSpace ℝ (Fin n)) (X_pts : Fin N_x → EuclideanSpace ℝ (Fin n))
    {U_tilde : Fin N_x → ℂ} (hUt : ∃ i : Fin N_x, U_tilde i ≠ 0) :
    0 < annEigenpairLoss L_op lam Y_pts X_pts U_tilde 0 := by
  obtain ⟨i₀, hi₀⟩ := hUt
  have hd_pos : 0 < NeuralNetwork.dataLoss X_pts U_tilde 0 := by
    rw [NeuralNetwork.dataLoss_def, Fintype.card_fin]
    refine div_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ i₀))) (Nat.cast_pos.mpr hNx)
    simpa using sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  exact add_pos_of_nonneg_of_pos (NeuralNetwork.physicsLoss_nonneg _ _ _ _) hd_pos

end EmpiricalCollocationLoss

section ArchitectureWitnessesErratum

/-- Chain of `h` zero-weight hidden layers of width `w` terminating in output layer `L_out`. -/
def sm2HiddenChain (w : ℕ) :
    ℕ → NeuralNetwork.AffineLayer w 2 → NeuralNetwork.ANNChain w 2
  | 0, L_out => NeuralNetwork.ANNChain.single L_out
  | h + 1, L_out => NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (sm2HiddenChain w h L_out)
lemma sm2HiddenChain_zero (w : ℕ) (L_out : NeuralNetwork.AffineLayer w 2) :
    sm2HiddenChain w 0 L_out = NeuralNetwork.ANNChain.single L_out := by rfl
@[simp, grind =] lemma sm2HiddenChain_succ (w h : ℕ) (L_out : NeuralNetwork.AffineLayer w 2) :
    sm2HiddenChain w (h + 1) L_out =
      NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (sm2HiddenChain w h L_out) := by rfl

private lemma length_sm2HiddenChain (w h : ℕ) (L_out : NeuralNetwork.AffineLayer w 2) :
    (sm2HiddenChain w h L_out).length = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [ih]

private lemma hasPosDims_sm2HiddenChain {w : ℕ} (hw : 0 < w) (h : ℕ)
    (L_out : NeuralNetwork.AffineLayer w 2) :
    (sm2HiddenChain w h L_out).HasPosDims := by
  induction h with
  | zero => rw [sm2HiddenChain_zero, NeuralNetwork.ANNChain.hasPosDims_single]; exact ⟨hw, by omega⟩
  | succ h ih => rw [sm2HiddenChain_succ, NeuralNetwork.ANNChain.hasPosDims_cons]; exact ⟨hw, ih⟩

private lemma realize_sm2HiddenChain_zero_weight (w h : ℕ) (b_out : Fin 2 → ℝ)
    (act : ℝ → ℝ) (z : Fin w → ℝ) :
    (sm2HiddenChain w h ⟨0, b_out⟩).realize act z = b_out := by
  induction h generalizing z with
  | zero =>
    ext k
    simp [sm2HiddenChain_zero, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply]
  | succ h ih => simp [NeuralNetwork.ANNChain.realize_cons, ih]

/-- Feedforward two-output `NeuralNetwork.ANN` with input dimension `n`, `h + 1` hidden layers of
width `w` (e.g. `w = 90`, `h = 3` for four hidden layers of width `90`), and output bias `b_out`. -/
def sm2ArchitectureANN (n w h : ℕ) (b_out : Fin 2 → ℝ) : NeuralNetwork.ANN where
  inDim := n
  outDim := 2
  chain := NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (sm2HiddenChain w h ⟨0, b_out⟩)
lemma sm2ArchitectureANN_def (n w h : ℕ) (b_out : Fin 2 → ℝ) :
    sm2ArchitectureANN n w h b_out =
      ⟨n, 2, NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (sm2HiddenChain w h ⟨0, b_out⟩)⟩ := by rfl
@[simp, grind =] lemma inDim_sm2ArchitectureANN (n w h : ℕ) (b_out : Fin 2 → ℝ) :
    (sm2ArchitectureANN n w h b_out).inDim = n := by rfl
@[simp, grind =] lemma outDim_sm2ArchitectureANN (n w h : ℕ) (b_out : Fin 2 → ℝ) :
    (sm2ArchitectureANN n w h b_out).outDim = 2 := by rfl

private lemma annRealizeComplex_sm2ArchitectureANN (n w h : ℕ) (b_out : Fin 2 → ℝ) (act : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    annRealizeComplex (sm2ArchitectureANN n w h b_out) act
        (inDim_sm2ArchitectureANN n w h b_out) (outDim_sm2ArchitectureANN n w h b_out) x =
      (b_out 0 : ℂ) + Complex.I * (b_out 1 : ℂ) := by
  have hreal : ∀ k : Fin 2,
      (sm2ArchitectureANN n w h b_out).realizeAt act
        (inDim_sm2ArchitectureANN n w h b_out) (outDim_sm2ArchitectureANN n w h b_out) x.ofLp k =
      b_out k := fun k ↦ by
    rw [NeuralNetwork.ANN.realizeAt_apply]
    change (NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (sm2HiddenChain w h ⟨0, b_out⟩)).realize act
      (NeuralNetwork.castVec rfl x.ofLp) (k.cast rfl) = b_out k
    rw [NeuralNetwork.ANNChain.realize_cons, realize_sm2HiddenChain_zero_weight]; rfl
  rw [annRealizeComplex_apply, annRealizeRe_apply, annRealizeIm_apply, hreal 0, hreal 1]

/-- Concrete width-`90`, six-node-layer (`4` hidden layers of width `90`, `length = 5`) two-output
`Real.sigmoid` `NeuralNetwork.ANN` witness for any positive state dimension `0 < n` (including
`n = 2, 3, 4`), simultaneously achieving `HasPosDims`, $C^\infty$ smoothness, nonvanishing backward
eigenpair status, and zero `annEigenpairLoss` while the trivial zero function has positive loss. -/
theorem sm2_sigmoid_ann_witness {n m : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    let Φ : NeuralNetwork.ANN := sm2ArchitectureANN n 90 3 ![1, 2]
    let hin : Φ.inDim = n := inDim_sm2ArchitectureANN n 90 3 ![1, 2]
    let hout : Φ.outDim = 2 := outDim_sm2ArchitectureANN n 90 3 ![1, 2]
    let Y_pts : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    let X_pts : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    let U_tilde : Fin 1 → ℂ := fun _ ↦ 1 + 2 * Complex.I
    Φ.inDim = n ∧ Φ.outDim = 2 ∧ Φ.length = 5 ∧ Φ.hiddenLength = 4 ∧ Φ.HasPosDims ∧
      ContDiff ℝ (⊤ : ℕ∞) (annRealizeComplex Φ Real.sigmoid hin hout) ∧
      IsBackwardEigenpair f g Set.univ 0 (annRealizeComplex Φ Real.sigmoid hin hout) ∧
      annEigenpairLoss (backwardOpC f g) 0 Y_pts X_pts U_tilde
        (annRealizeComplex Φ Real.sigmoid hin hout) = 0 ∧
      0 < annEigenpairLoss (backwardOpC f g) 0 Y_pts X_pts U_tilde 0 := by
  intro Φ hin hout Y_pts X_pts U_tilde
  have hlen : Φ.length = 5 := by
    rw [show Φ = _ from sm2ArchitectureANN_def n 90 3 ![1, 2], NeuralNetwork.ANN.length_mk,
      NeuralNetwork.ANNChain.length_cons, length_sm2HiddenChain]
  have hhlen : Φ.hiddenLength = 4 := by rw [NeuralNetwork.ANN.hiddenLength_def, hlen]
  have hpos : Φ.HasPosDims := by
    rw [show Φ = _ from sm2ArchitectureANN_def n 90 3 ![1, 2], NeuralNetwork.ANN.hasPosDims_mk,
      NeuralNetwork.ANNChain.hasPosDims_cons]
    exact ⟨hn, hasPosDims_sm2HiddenChain (by norm_num) 3 _⟩
  have hconst : annRealizeComplex Φ Real.sigmoid hin hout = fun _ ↦ 1 + 2 * Complex.I := by
    ext x
    have hx := annRealizeComplex_sm2ArchitectureANN n 90 3 ![1, 2] Real.sigmoid x
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
    exact hx.trans (by norm_num; ring)
  have hne_c : (1 : ℂ) + 2 * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  have heig : IsBackwardEigenpair f g Set.univ 0 (annRealizeComplex Φ Real.sigmoid hin hout) := by
    refine isBackwardEigenpair_annRealizeComplex_sigmoid Φ hin hout ⟨0, trivial, ?_⟩ fun x _ ↦ ?_
    · rw [hconst]; exact hne_c
    · rw [hconst, backwardOpC_const, zero_mul]
  have hloss0 : annEigenpairLoss (backwardOpC f g) 0 Y_pts X_pts U_tilde
      (annRealizeComplex Φ Real.sigmoid hin hout) = 0 := by
    rw [annEigenpairLoss_eq_zero_iff one_pos one_pos]
    refine ⟨fun _ ↦ ?_, fun _ ↦ by rw [hconst]⟩
    rw [hconst, backwardOpC_const, zero_mul]
  have hpos0 : 0 < annEigenpairLoss (backwardOpC f g) 0 Y_pts X_pts U_tilde 0 :=
    annEigenpairLoss_zero_pos one_pos _ 0 Y_pts X_pts ⟨0, hne_c⟩
  exact ⟨hin, hout, hlen, hhlen, hpos, contDiff_annRealizeComplex_sigmoid Φ hin hout,
    heig, hloss0, hpos0⟩

private lemma two_point_single_eval_pos {d : ℕ} {U_tilde : Fin 2 → ℂ} (hne : U_tilde 0 ≠ U_tilde 1)
    (y_j : EuclideanSpace ℝ (Fin d)) (U : EuclideanSpace ℝ (Fin d) → ℂ) :
    0 < (1 / (2 : ℝ)) * (∑ i : Fin 2, ((U y_j).re - (U_tilde i).re) ^ 2) +
      (1 / (2 : ℝ)) * (∑ i : Fin 2, ((U y_j).im - (U_tilde i).im) ^ 2) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  by_contra hle
  push Not at hle
  have hs0 := sq_nonneg ((U y_j).re - (U_tilde 0).re)
  have hs1 := sq_nonneg ((U y_j).re - (U_tilde 1).re)
  have ht0 := sq_nonneg ((U y_j).im - (U_tilde 0).im)
  have ht1 := sq_nonneg ((U y_j).im - (U_tilde 1).im)
  have hr0 : (U y_j).re = (U_tilde 0).re := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hr1 : (U y_j).re = (U_tilde 1).re := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hi0 : (U y_j).im = (U_tilde 0).im := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hi1 : (U y_j).im = (U_tilde 1).im := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  exact hne (Complex.ext (hr0.symm.trans hr1) (hi0.symm.trans hi1))

/-- **Erratum counterexample (point-argument mismatch in empirical training loss)**:
for any two distinct training target values `U_tilde 0 ≠ U_tilde 1`, evaluating a candidate
function `U` at any single point `y_j` inside the `Fin 2` sum produces a strictly positive residual
for every `U` and every `y_j`, whereas `NeuralNetwork.dataLoss X_pts U_tilde U = 0` whenever `U`
matches `U_tilde` at `X_pts` (witnessed concretely by a two-output `Real.sigmoid` `ANN`). -/
theorem erratum_step5_data_loss_point_mismatch {n : ℕ} :
    (∀ (X_pts : Fin 2 → EuclideanSpace ℝ (Fin n)) (U_tilde : Fin 2 → ℂ),
      U_tilde 0 ≠ U_tilde 1 →
      (∀ (y_j : EuclideanSpace ℝ (Fin n)) (U : EuclideanSpace ℝ (Fin n) → ℂ),
        0 < (1 / (2 : ℝ)) * (∑ i : Fin 2, ((U y_j).re - (U_tilde i).re) ^ 2) +
          (1 / (2 : ℝ)) * (∑ i : Fin 2, ((U y_j).im - (U_tilde i).im) ^ 2)) ∧
      (∀ U : EuclideanSpace ℝ (Fin n) → ℂ,
        (∀ i : Fin 2, U (X_pts i) = U_tilde i) → NeuralNetwork.dataLoss X_pts U_tilde U = 0)) ∧
    (∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 2)
        (X_pts : Fin 2 → EuclideanSpace ℝ (Fin 1)) (U_tilde : Fin 2 → ℂ),
      U_tilde 0 ≠ U_tilde 1 ∧
      NeuralNetwork.dataLoss X_pts U_tilde (annRealizeComplex Φ Real.sigmoid hin hout) = 0 ∧
      ∀ y_j : EuclideanSpace ℝ (Fin 1),
        0 < (1 / (2 : ℝ)) * (∑ i : Fin 2,
            ((annRealizeComplex Φ Real.sigmoid hin hout y_j).re - (U_tilde i).re) ^ 2) +
          (1 / (2 : ℝ)) * (∑ i : Fin 2,
            ((annRealizeComplex Φ Real.sigmoid hin hout y_j).im - (U_tilde i).im) ^ 2)) := by
  refine ⟨fun X_pts U_tilde hne ↦ ⟨two_point_single_eval_pos hne,
    fun U hU ↦ NeuralNetwork.dataLoss_eq_zero_of_exact X_pts U_tilde hU⟩, ?_⟩
  let L : NeuralNetwork.AffineLayer 1 2 :=
    ⟨Matrix.of fun i _ ↦ if (i : Fin 2) = 0 then 1 else 0, ![1, 0]⟩
  let X_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 1]
  let U_tilde : Fin 2 → ℂ := ![1, 2]
  have hne : U_tilde 0 ≠ U_tilde 1 := by
    intro h; have := congrArg Complex.re h; norm_num [U_tilde] at this
  have hinterp : ∀ i : Fin 2,
      annRealizeComplex (NeuralNetwork.ANN.single L) Real.sigmoid
        (NeuralNetwork.ANN.inDim_single L) (NeuralNetwork.ANN.outDim_single L) (X_pts i) =
        U_tilde i := fun i ↦ by
    have hreal : ∀ k : Fin 2,
        (NeuralNetwork.ANN.single L).realizeAt Real.sigmoid
          (NeuralNetwork.ANN.inDim_single L) (NeuralNetwork.ANN.outDim_single L)
          (X_pts i).ofLp k = L.eval (X_pts i).ofLp k := fun k ↦ by
      rw [NeuralNetwork.ANN.realizeAt_apply]; rfl
    rw [annRealizeComplex_apply, annRealizeRe_apply, annRealizeIm_apply, hreal 0, hreal 1]
    fin_cases i <;>
      simp [L, X_pts, U_tilde, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single, one_add_one_eq_two]
  exact ⟨NeuralNetwork.ANN.single L, NeuralNetwork.ANN.inDim_single L,
    NeuralNetwork.ANN.outDim_single L, X_pts, U_tilde, hne,
    NeuralNetwork.dataLoss_eq_zero_of_exact X_pts U_tilde hinterp,
    fun y_j ↦ two_point_single_eval_pos hne y_j _⟩

end ArchitectureWitnessesErratum

end Papers.arxiv_2508_20339
