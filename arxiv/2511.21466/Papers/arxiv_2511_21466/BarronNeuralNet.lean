module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.MeasureTheory.OptimalTransport.HilbertWassersteinLift
public import Mathlib.Data.Matrix.Basic

/-!
# Two-Layer Neural Networks and Mean-Field Representation

This module formalizes the two-layer neural network and mean-field representation framework from
Sections 1 and 2 of De Deyn, Herty, and Samaey,
*Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Single-neuron parameter space $\mathbb{R}^{d+2}$**: `ParamSpace d`
   (`EuclideanSpace ℝ (Fin (d + 2))`) with continuous linear projections `paramW`, `paramB`,
   `paramC`, constructor `paramMk`, Pythagorean splitting `paramNormSq_eq`, and continuous linear
   equivalence `paramEquiv`.
2. **Two-layer neural networks and empirical risk**: unscaled width-$M$ networks `twoLayerNet`
   (including the matrix-vector form `twoLayerNet_eq_dotProduct_mulVec`), scaled networks
   `scaledTwoLayerNet` (bridged to `Real.reluRidgeNet` and
   `TauCeti.Neuromanifold.reluActivation`), and finite-sample empirical risk `fnEmpiricalRisk`.
3. **Empirical and mean-field measure representations**: single-neuron evaluation `neuronEval`,
   mean-field network `meanFieldNet` over `TauCeti.WassersteinSpace 2 (ParamSpace d)`, exact
   empirical-measure identity `scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2` via
   `MeasureTheory.empiricalMeasureP2`, Cauchy–Schwarz integrability `integrable_neuronEval_relu`,
   and global Lipschitz continuity `lipschitzWith_meanFieldNet_relu`.

## Main declarations

* `ParamSpace`, `paramW`, `paramB`, `paramC`, `paramMk`, `paramEquiv`, `paramNormSq_eq`.
* `twoLayerNet`, `twoLayerNet_eq_dotProduct_mulVec`, `scaledTwoLayerNet`,
  `scaledTwoLayerNet_relu_eq_reluRidgeNet`, `scaledTwoLayerNet_relu_eq_reluActivation`,
  `fnEmpiricalRisk`, `fnEmpiricalRisk_twoLayerNet`.
* `neuronEval`, `meanFieldNet`, `scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2`,
  `integrable_neuronEval_relu`, `lipschitzWith_meanFieldNet_relu`, `continuous_meanFieldNet_relu`.

## Source correspondence

* `main.tex`:
  * Section 1, `\eqref{intro:nn_matrix}`: `twoLayerNet`, `twoLayerNet_eq_dotProduct_mulVec`.
  * Section 1, `\eqref{intro:emp_risk}`: `fnEmpiricalRisk`, `fnEmpiricalRisk_twoLayerNet`.
  * Section 2, `\eqref{intro:disc_nn}`: `scaledTwoLayerNet`,
    `scaledTwoLayerNet_relu_eq_reluRidgeNet`, `scaledTwoLayerNet_relu_eq_reluActivation`.
  * Section 2, `\eqref{intro:integral_disc_nn}`: `neuronEval`,
    `scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2`.
  * Section 2, `\eqref{intro:cont_nn}`: `meanFieldNet`, `integrable_neuronEval_relu`,
    `lipschitzWith_meanFieldNet_relu`, `continuous_meanFieldNet_relu`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### 1. Single-Neuron Parameter Space $\mathbb{R}^{d+2}$ -/

section ParamSpace

/-- Single-neuron parameter space $\mathbb{R}^{d+2} \cong \mathbb{R}^d \times \mathbb{R} \times
\mathbb{R}$, modeled on `EuclideanSpace ℝ (Fin (d + 2))`. -/
abbrev ParamSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 2))

theorem paramSpace_def (d : ℕ) : ParamSpace d = EuclideanSpace ℝ (Fin (d + 2)) := rfl

/-- Hidden-layer weight vector $\bm{w} \in \mathbb{R}^d$ extracted from
$\theta \in \mathbb{R}^{d+2}$. -/
def paramW {d : ℕ} (θ : ParamSpace d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ θ.ofLp (Fin.castAdd 2 j))

theorem paramW_def {d : ℕ} (θ : ParamSpace d) :
    paramW θ = WithLp.toLp 2 (fun j : Fin d ↦ θ.ofLp (Fin.castAdd 2 j)) := rfl

/-- Hidden-layer bias $b \in \mathbb{R}$ extracted from $\theta \in \mathbb{R}^{d+2}$. -/
def paramB {d : ℕ} (θ : ParamSpace d) : ℝ := θ.ofLp (Fin.natAdd d 0)

theorem paramB_def {d : ℕ} (θ : ParamSpace d) : paramB θ = θ.ofLp (Fin.natAdd d 0) := rfl

/-- Output-layer scalar weight $c \in \mathbb{R}$ extracted from $\theta \in \mathbb{R}^{d+2}$. -/
def paramC {d : ℕ} (θ : ParamSpace d) : ℝ := θ.ofLp (Fin.natAdd d 1)

theorem paramC_def {d : ℕ} (θ : ParamSpace d) : paramC θ = θ.ofLp (Fin.natAdd d 1) := rfl

/-- Assemble $(\bm{w}, b, c) \in \mathbb{R}^d \times \mathbb{R} \times \mathbb{R}$ into a single
parameter vector in $\mathbb{R}^{d+2}$. -/
def paramMk {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) : ParamSpace d :=
  WithLp.toLp 2 (Fin.append w.ofLp ![b, c])

theorem paramMk_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    paramMk w b c = WithLp.toLp 2 (Fin.append w.ofLp ![b, c]) := rfl

@[simp, grind =] theorem paramW_paramMk {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    paramW (paramMk w b c) = w := by ext j; simp [paramW, paramMk]
@[simp, grind =] theorem paramB_paramMk {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    paramB (paramMk w b c) = b := by simp [paramB, paramMk]
@[simp, grind =] theorem paramC_paramMk {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    paramC (paramMk w b c) = c := by simp [paramC, paramMk]

@[simp, grind =] theorem paramMk_paramW_paramB_paramC {d : ℕ} (θ : ParamSpace d) :
    paramMk (paramW θ) (paramB θ) (paramC θ) = θ := by
  ext i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · simp [paramMk, paramW]
  · fin_cases k <;> simp [paramMk, paramB, paramC]

@[simp] theorem paramW_zero (d : ℕ) : paramW (0 : ParamSpace d) = 0 := by ext j; simp [paramW]
@[simp] theorem paramB_zero (d : ℕ) : paramB (0 : ParamSpace d) = 0 := by simp [paramB]
@[simp] theorem paramC_zero (d : ℕ) : paramC (0 : ParamSpace d) = 0 := by simp [paramC]

theorem paramMk_zero (d : ℕ) : paramMk (0 : EuclideanSpace ℝ (Fin d)) 0 0 = 0 := by
  simpa using paramMk_paramW_paramB_paramC (0 : ParamSpace d)

@[simp, grind =] theorem paramW_add {d : ℕ} (θ₁ θ₂ : ParamSpace d) :
    paramW (θ₁ + θ₂) = paramW θ₁ + paramW θ₂ := by ext j; simp [paramW]
@[simp, grind =] theorem paramB_add {d : ℕ} (θ₁ θ₂ : ParamSpace d) :
    paramB (θ₁ + θ₂) = paramB θ₁ + paramB θ₂ := by simp [paramB]
@[simp, grind =] theorem paramC_add {d : ℕ} (θ₁ θ₂ : ParamSpace d) :
    paramC (θ₁ + θ₂) = paramC θ₁ + paramC θ₂ := by simp [paramC]

@[simp, grind =] theorem paramW_sub {d : ℕ} (θ₁ θ₂ : ParamSpace d) :
    paramW (θ₁ - θ₂) = paramW θ₁ - paramW θ₂ := by ext j; simp [paramW]
@[simp, grind =] theorem paramB_sub {d : ℕ} (θ₁ θ₂ : ParamSpace d) :
    paramB (θ₁ - θ₂) = paramB θ₁ - paramB θ₂ := by simp [paramB]
@[simp, grind =] theorem paramC_sub {d : ℕ} (θ₁ θ₂ : ParamSpace d) :
    paramC (θ₁ - θ₂) = paramC θ₁ - paramC θ₂ := by simp [paramC]

@[simp, grind =] theorem paramW_smul {d : ℕ} (r : ℝ) (θ : ParamSpace d) :
    paramW (r • θ) = r • paramW θ := by ext j; simp [paramW]
@[simp, grind =] theorem paramB_smul {d : ℕ} (r : ℝ) (θ : ParamSpace d) :
    paramB (r • θ) = r * paramB θ := by simp [paramB]
@[simp, grind =] theorem paramC_smul {d : ℕ} (r : ℝ) (θ : ParamSpace d) :
    paramC (r • θ) = r * paramC θ := by simp [paramC]

/-- Pythagorean decomposition of the squared Euclidean norm on `ParamSpace d`. -/
theorem paramNormSq_eq {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    ‖paramMk w b c‖ ^ 2 = ‖w‖ ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [paramMk, WithLp.ofLp_toLp, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_sq_param_eq {d : ℕ} (θ : ParamSpace d) :
    ‖θ‖ ^ 2 = ‖paramW θ‖ ^ 2 + paramB θ ^ 2 + paramC θ ^ 2 := by
  conv_lhs => rw [← paramMk_paramW_paramB_paramC θ]
  exact paramNormSq_eq (paramW θ) (paramB θ) (paramC θ)

theorem norm_paramW_le {d : ℕ} (θ : ParamSpace d) : ‖paramW θ‖ ≤ ‖θ‖ := by
  have hsq : ‖paramW θ‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sq_param_eq θ]; linarith [sq_nonneg (paramB θ), sq_nonneg (paramC θ)]
  nlinarith [norm_nonneg (paramW θ), norm_nonneg θ]

theorem abs_paramB_le {d : ℕ} (θ : ParamSpace d) : |paramB θ| ≤ ‖θ‖ := by
  have hsq : |paramB θ| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [sq_abs, norm_sq_param_eq θ]; linarith [sq_nonneg ‖paramW θ‖, sq_nonneg (paramC θ)]
  nlinarith [abs_nonneg (paramB θ), norm_nonneg θ]

theorem abs_paramC_le {d : ℕ} (θ : ParamSpace d) : |paramC θ| ≤ ‖θ‖ := by
  have hsq : |paramC θ| ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [sq_abs, norm_sq_param_eq θ]; linarith [sq_nonneg ‖paramW θ‖, sq_nonneg (paramB θ)]
  nlinarith [abs_nonneg (paramC θ), norm_nonneg θ]

theorem norm_paramMk_le {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) :
    ‖paramMk w b c‖ ≤ ‖w‖ + |b| + |c| := by
  have hsq : ‖paramMk w b c‖ ^ 2 ≤ (‖w‖ + |b| + |c|) ^ 2 := by
    rw [paramNormSq_eq, ← sq_abs b, ← sq_abs c]
    nlinarith [norm_nonneg w, abs_nonneg b, abs_nonneg c]
  nlinarith [norm_nonneg (paramMk w b c), norm_nonneg w, abs_nonneg b, abs_nonneg c]

@[fun_prop] theorem continuous_paramW (d : ℕ) : Continuous (paramW (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun _ ↦ (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))
@[fun_prop] theorem continuous_paramB (d : ℕ) : Continuous (paramB (d := d)) :=
  (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
@[fun_prop] theorem continuous_paramC (d : ℕ) : Continuous (paramC (d := d)) :=
  (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

@[fun_prop] theorem continuous_paramMk (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ paramMk p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · simp only [Fin.append_left]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · fin_cases k
    · simp only [Fin.append_right, Fin.zero_eta, Matrix.cons_val_zero]
      exact continuous_fst.comp continuous_snd
    · simp only [Fin.append_right, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact continuous_snd.comp continuous_snd

@[fun_prop] theorem measurable_paramW (d : ℕ) : Measurable (paramW (d := d)) :=
  (continuous_paramW d).measurable
@[fun_prop] theorem measurable_paramB (d : ℕ) : Measurable (paramB (d := d)) :=
  (continuous_paramB d).measurable
@[fun_prop] theorem measurable_paramC (d : ℕ) : Measurable (paramC (d := d)) :=
  (continuous_paramC d).measurable
@[fun_prop] theorem measurable_paramMk (d : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ paramMk p.1 p.2.1 p.2.2) :=
  (continuous_paramMk d).measurable

/-- Continuous linear equivalence identifying `ParamSpace d` ($\mathbb{R}^{d+2}$) with
$\mathbb{R}^d \times \mathbb{R} \times \mathbb{R}$. -/
def paramEquiv (d : ℕ) : ParamSpace d ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ × ℝ where
  toFun θ := (paramW θ, paramB θ, paramC θ)
  map_add' θ₁ θ₂ :=
    Prod.ext (by ext j; simp [paramW]) (Prod.ext (by simp [paramB]) (by simp [paramC]))
  map_smul' r θ :=
    Prod.ext (by ext j; simp [paramW]) (Prod.ext (by simp [paramB]) (by simp [paramC]))
  invFun p := paramMk p.1 p.2.1 p.2.2
  left_inv θ := paramMk_paramW_paramB_paramC θ
  right_inv p := by rcases p with ⟨w, b, c⟩; simp
  continuous_toFun :=
    (continuous_paramW d).prodMk ((continuous_paramB d).prodMk (continuous_paramC d))
  continuous_invFun := continuous_paramMk d

theorem paramEquiv_def (d : ℕ) (θ : ParamSpace d) :
    paramEquiv d θ = (paramW θ, paramB θ, paramC θ) := rfl
@[simp] theorem paramEquiv_apply (d : ℕ) (θ : ParamSpace d) :
    paramEquiv d θ = (paramW θ, paramB θ, paramC θ) := rfl
@[simp] theorem paramEquiv_symm_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ) :
    (paramEquiv d).symm p = paramMk p.1 p.2.1 p.2.2 := rfl

/-- Continuous linear equivalence flattening an ensemble of `M` neurons in `ParamSpace d`
($\mathbb{R}^{d+2}$) into $\mathbb{R}^{M(d+2)}$ ($d_o = M(d + 2)$, `\eqref{intro:nn_matrix}`). -/
def networkParamsEquiv (M d : ℕ) :
    (Fin M → ParamSpace d) ≃L[ℝ] EuclideanSpace ℝ (Fin (M * (d + 2))) where
  toFun Θ := WithLp.toLp 2 (fun idx ↦
    let p := finProdFinEquiv.symm idx
    (Θ p.1).ofLp p.2)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun θ m := WithLp.toLp 2 (fun j ↦ θ.ofLp (finProdFinEquiv (m, j)))
  left_inv Θ := by ext m j; simp
  right_inv θ := by
    ext idx
    change θ.ofLp (finProdFinEquiv (finProdFinEquiv.symm idx)) = θ.ofLp idx
    rw [finProdFinEquiv.apply_symm_apply]
  continuous_toFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_apply _))
  continuous_invFun :=
    continuous_pi fun _ ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

end ParamSpace

/-! ### 2. Two-Layer Neural Networks and Empirical Risk -/

section FiniteNetworks

/-- Unscaled width-$M$ two-layer neural network $\hat{g}(\bm{x}; \bm{\theta}) =
\sum_{m=1}^M c_m \sigma(\langle \bm{w}_m, \bm{x} \rangle + b_m)$. -/
def twoLayerNet {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin M, c m * σ (⟪w m, x⟫ + b m)

theorem twoLayerNet_def {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet σ w b c x = ∑ m : Fin M, c m * σ (⟪w m, x⟫ + b m) := rfl

@[simp] theorem twoLayerNet_zero_width {d : ℕ} (σ : ℝ → ℝ)
    (w : Fin 0 → EuclideanSpace ℝ (Fin d)) (b c : Fin 0 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet σ w b c x = 0 := by simp [twoLayerNet_def]

@[simp] theorem twoLayerNet_zero_weights {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet σ w b 0 x = 0 := by simp [twoLayerNet_def]

/-- Matrix-vector representation
$\hat{g}(\bm{x}; \bm{\theta}) = \bm{c}^\top \sigma(W \bm{x} + \bm{b})$ of a two-layer neural
network. -/
theorem twoLayerNet_eq_dotProduct_mulVec {d M : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin M) (Fin d) ℝ) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet σ (fun m ↦ WithLp.toLp 2 (W m)) b c x =
      dotProduct c (fun m ↦ σ ((Matrix.mulVec W x.ofLp + b) m)) := by
  simp only [twoLayerNet_def, dotProduct, Pi.add_apply, Matrix.mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (x.ofLp j) (W m j)]

/-- Mean-field-scaled width-$M$ two-layer neural network $\hat{g}_M(\bm{x}; \bm{\theta}) =
\frac{1}{M} \sum_{m=1}^M c_m \sigma(\langle \bm{w}_m, \bm{x} \rangle + b_m)$. -/
def scaledTwoLayerNet {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, c m * σ (⟪w m, x⟫ + b m)

theorem scaledTwoLayerNet_def {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet σ w b c x = (M : ℝ)⁻¹ * ∑ m : Fin M, c m * σ (⟪w m, x⟫ + b m) := rfl

@[simp] theorem scaledTwoLayerNet_zero_width {d : ℕ} (σ : ℝ → ℝ)
    (w : Fin 0 → EuclideanSpace ℝ (Fin d)) (b c : Fin 0 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet σ w b c x = 0 := by simp [scaledTwoLayerNet_def]

@[simp] theorem scaledTwoLayerNet_zero_weights {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet σ w b 0 x = 0 := by simp [scaledTwoLayerNet_def]

theorem scaledTwoLayerNet_eq_inv_mul_twoLayerNet {d M : ℕ} (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet σ w b c x = (M : ℝ)⁻¹ * twoLayerNet σ w b c x := rfl

theorem twoLayerNet_eq_scaledTwoLayerNet {d M : ℕ} (hM : 0 < M) (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet σ w b c x = scaledTwoLayerNet σ w b (fun m ↦ (M : ℝ) * c m) x := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [scaledTwoLayerNet_def, twoLayerNet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul]

theorem scaledTwoLayerNet_relu_eq_reluRidgeNet {d M : ℕ}
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet Real.relu w b c x =
      Real.reluRidgeNet (fun m ↦ (M : ℝ)⁻¹ * c m) w b 0 x := by
  rw [scaledTwoLayerNet_def, Real.reluRidgeNet_def, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

theorem scaledTwoLayerNet_relu_eq_reluActivation {d M : ℕ}
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet Real.relu w b c x =
      (M : ℝ)⁻¹ * ∑ m : Fin M,
        c m * TauCeti.Neuromanifold.reluActivation () (fun k ↦ ⟪w k, x⟫ + b k) m := by
  rw [scaledTwoLayerNet_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Real.relu_def, TauCeti.Neuromanifold.reluActivation_apply]

@[fun_prop] theorem continuous_twoLayerNet {d M : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    Continuous (twoLayerNet σ w b c) := by
  rw [show twoLayerNet σ w b c = fun x ↦ ∑ m : Fin M, c m * σ (⟪w m, x⟫ + b m) from rfl]; fun_prop

@[fun_prop] theorem continuous_scaledTwoLayerNet {d M : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ) :
    Continuous (scaledTwoLayerNet σ w b c) := by
  rw [show scaledTwoLayerNet σ w b c = fun x ↦ (M : ℝ)⁻¹ * twoLayerNet σ w b c x from rfl]
  fun_prop

/-- Finite-sample empirical risk
$\hat{R}(f) = \frac{1}{S} \sum_{s=1}^S \mathcal{L}(y_s, f(\bm{x}_s))$ over a dataset
$\{(\bm{x}_s, y_s)\}_{s=1}^S$. -/
def fnEmpiricalRisk {α β : Type*} {S : ℕ} (loss : β → β → ℝ) (f : α → β)
    (x : Fin S → α) (y : Fin S → β) : ℝ :=
  (S : ℝ)⁻¹ * ∑ s : Fin S, loss (y s) (f (x s))

theorem fnEmpiricalRisk_def {α β : Type*} {S : ℕ} (loss : β → β → ℝ) (f : α → β)
    (x : Fin S → α) (y : Fin S → β) :
    fnEmpiricalRisk loss f x y = (S : ℝ)⁻¹ * ∑ s : Fin S, loss (y s) (f (x s)) := rfl

@[simp] theorem fnEmpiricalRisk_zero_samples {α β : Type*} (loss : β → β → ℝ) (f : α → β)
    (x : Fin 0 → α) (y : Fin 0 → β) : fnEmpiricalRisk loss f x y = 0 := by
  simp [fnEmpiricalRisk_def]

theorem fnEmpiricalRisk_nonneg {α β : Type*} {S : ℕ} {loss : β → β → ℝ}
    (hloss : ∀ y₁ y₂, 0 ≤ loss y₁ y₂) (f : α → β) (x : Fin S → α) (y : Fin S → β) :
    0 ≤ fnEmpiricalRisk loss f x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S))
    (Finset.sum_nonneg fun s _ ↦ hloss (y s) (f (x s)))

theorem fnEmpiricalRisk_twoLayerNet {d M S : ℕ} (loss : ℝ → ℝ → ℝ) (σ : ℝ → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ)
    (x : Fin S → EuclideanSpace ℝ (Fin d)) (y : Fin S → ℝ) :
    fnEmpiricalRisk loss (twoLayerNet σ w b c) x y =
      (S : ℝ)⁻¹ * ∑ s : Fin S, loss (y s) (∑ m : Fin M, c m * σ (⟪w m, x s⟫ + b m)) := rfl

end FiniteNetworks

/-! ### 3. Empirical Measure Representation and Mean-Field Neural Networks -/

section MeanFieldNetworks

/-- Single-neuron output $\phi(\bm{x}; \theta) = c \sigma(\langle \bm{w}, \bm{x} \rangle + b)$
for $\theta = (\bm{w}, b, c) \in \mathbb{R}^{d+2}$. -/
def neuronEval {d : ℕ} (σ : ℝ → ℝ) (θ : ParamSpace d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  paramC θ * σ (⟪paramW θ, x⟫ + paramB θ)

theorem neuronEval_def {d : ℕ} (σ : ℝ → ℝ) (θ : ParamSpace d) (x : EuclideanSpace ℝ (Fin d)) :
    neuronEval σ θ x = paramC θ * σ (⟪paramW θ, x⟫ + paramB θ) := rfl

@[simp, grind =] theorem neuronEval_paramMk {d : ℕ} (σ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (b c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuronEval σ (paramMk w b c) x = c * σ (⟪w, x⟫ + b) := by simp [neuronEval_def]

@[simp] theorem neuronEval_zero_param {d : ℕ} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuronEval σ 0 x = 0 := by simp [neuronEval_def]

@[fun_prop] theorem continuous_neuronEval_param {d : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (x : EuclideanSpace ℝ (Fin d)) : Continuous (fun θ : ParamSpace d ↦ neuronEval σ θ x) := by
  rw [show (fun θ : ParamSpace d ↦ neuronEval σ θ x) =
    fun θ ↦ paramC θ * σ (⟪paramW θ, x⟫ + paramB θ) from rfl]; fun_prop

@[fun_prop] theorem continuous_neuronEval_input {d : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (θ : ParamSpace d) : Continuous (neuronEval σ θ) := by
  rw [show neuronEval σ θ = fun x ↦ paramC θ * σ (⟪paramW θ, x⟫ + paramB θ) from rfl]; fun_prop

theorem abs_neuronEval_relu_le_norm_sq {d : ℕ} (θ : ParamSpace d)
    (x : EuclideanSpace ℝ (Fin d)) : |neuronEval Real.relu θ x| ≤ (‖x‖ + 1) * ‖θ‖ ^ 2 := by
  rw [neuronEval_def, abs_mul]
  have h1 : |paramC θ| ≤ ‖θ‖ := abs_paramC_le θ
  have h2 : |Real.relu (⟪paramW θ, x⟫ + paramB θ)| ≤ ‖θ‖ * (‖x‖ + 1) := by
    rw [abs_of_nonneg (Real.relu_nonneg _)]
    calc Real.relu (⟪paramW θ, x⟫ + paramB θ)
        ≤ |⟪paramW θ, x⟫| + |paramB θ| := (Real.relu_le_abs _).trans (abs_add_le _ _)
      _ ≤ ‖paramW θ‖ * ‖x‖ + |paramB θ| := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ ‖θ‖ * ‖x‖ + ‖θ‖ := by
          gcongr
          · exact norm_paramW_le θ
          · exact abs_paramB_le θ
      _ = ‖θ‖ * (‖x‖ + 1) := by ring
  calc |paramC θ| * |Real.relu (⟪paramW θ, x⟫ + paramB θ)|
      ≤ ‖θ‖ * (‖θ‖ * (‖x‖ + 1)) := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = (‖x‖ + 1) * ‖θ‖ ^ 2 := by ring

theorem abs_neuronEval_relu_sub_le {d : ℕ} (θ : ParamSpace d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |neuronEval Real.relu θ x - neuronEval Real.relu θ y| ≤ ‖θ‖ ^ 2 * ‖x - y‖ := by
  rw [neuronEval_def, neuronEval_def, ← mul_sub, abs_mul]
  have h1 : |paramC θ| ≤ ‖θ‖ := abs_paramC_le θ
  have h2 : |Real.relu (⟪paramW θ, x⟫ + paramB θ) - Real.relu (⟪paramW θ, y⟫ + paramB θ)| ≤
      ‖θ‖ * ‖x - y‖ := by
    calc |Real.relu (⟪paramW θ, x⟫ + paramB θ) - Real.relu (⟪paramW θ, y⟫ + paramB θ)|
        ≤ |(⟪paramW θ, x⟫ + paramB θ) - (⟪paramW θ, y⟫ + paramB θ)| :=
          Real.abs_relu_sub_relu_le _ _
      _ = |⟪paramW θ, x - y⟫| := by rw [add_sub_add_right_eq_sub, ← inner_sub_right]
      _ ≤ ‖paramW θ‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖θ‖ * ‖x - y‖ := mul_le_mul_of_nonneg_right (norm_paramW_le θ) (norm_nonneg _)
  calc |paramC θ| * |Real.relu (⟪paramW θ, x⟫ + paramB θ) - Real.relu (⟪paramW θ, y⟫ + paramB θ)|
      ≤ ‖θ‖ * (‖θ‖ * ‖x - y‖) := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = ‖θ‖ ^ 2 * ‖x - y‖ := by ring

/-- Mean-field two-layer neural network $g(\bm{x}) = \int_{\mathbb{R}^{d+2}}
c \sigma(\langle \bm{w}, \bm{x} \rangle + b) \, d\mu(\bm{w}, b, c)$ for
$\mu \in \mathcal{P}_2(\mathbb{R}^{d+2})$. -/
def meanFieldNet {d : ℕ} (σ : ℝ → ℝ) (μ : TauCeti.WassersteinSpace 2 (ParamSpace d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ θ, neuronEval σ θ x ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))

theorem meanFieldNet_def {d : ℕ} (σ : ℝ → ℝ) (μ : TauCeti.WassersteinSpace 2 (ParamSpace d))
    (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldNet σ μ x =
      ∫ θ, neuronEval σ θ x ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) :=
  rfl

@[simp] theorem meanFieldNet_zero_act {d : ℕ} (μ : TauCeti.WassersteinSpace 2 (ParamSpace d))
    (x : EuclideanSpace ℝ (Fin d)) : meanFieldNet 0 μ x = 0 := by
  simp [meanFieldNet_def, neuronEval_def]

/-- Exact empirical-measure representation of a width-$M$ scaled two-layer network via
`MeasureTheory.empiricalMeasureP2`. -/
theorem scaledTwoLayerNet_eq_meanFieldNet_empiricalMeasureP2 {d M : ℕ} (hM : 0 < M)
    (σ : ℝ → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledTwoLayerNet σ w b c x =
      meanFieldNet σ
        (MeasureTheory.empiricalMeasureP2 hM (fun m ↦ paramMk (w m) (b m) (c m))) x := by
  rw [meanFieldNet_def, MeasureTheory.empiricalMeasureP2_toMeasure,
    MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, smul_eq_mul,
    scaledTwoLayerNet_def]
  simp only [neuronEval_paramMk]

theorem integrable_neuronEval_relu {d : ℕ}
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun θ : ParamSpace d ↦ neuronEval Real.relu θ x)
      ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) := by
  have hmom : Integrable (fun θ : ParamSpace d ↦ ‖θ‖ ^ 2)
      ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) :=
    μ.hasFiniteMoment.memLp_id.integrable_norm_pow two_ne_zero
  refine (hmom.const_mul (‖x‖ + 1)).mono'
    (continuous_neuronEval_param Real.continuous_relu x).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_neuronEval_relu_le_norm_sq θ x

theorem abs_meanFieldNet_relu_sub_le {d : ℕ}
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) (x y : EuclideanSpace ℝ (Fin d)) :
    |meanFieldNet Real.relu μ x - meanFieldNet Real.relu μ y| ≤
      (∫ θ : ParamSpace d, ‖θ‖ ^ 2
        ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))) * ‖x - y‖ := by
  have hint_x := integrable_neuronEval_relu μ x
  have hint_y := integrable_neuronEval_relu μ y
  have hmom : Integrable (fun θ : ParamSpace d ↦ ‖θ‖ ^ 2)
      ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) :=
    μ.hasFiniteMoment.memLp_id.integrable_norm_pow two_ne_zero
  rw [meanFieldNet_def, meanFieldNet_def, ← integral_sub hint_x hint_y]
  calc |∫ θ, (neuronEval Real.relu θ x - neuronEval Real.relu θ y)
          ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))|
      ≤ ∫ θ, |neuronEval Real.relu θ x - neuronEval Real.relu θ y|
          ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun θ ↦ neuronEval Real.relu θ x - neuronEval Real.relu θ y)
    _ ≤ ∫ θ, ‖θ‖ ^ 2 * ‖x - y‖
          ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) :=
        integral_mono (hint_x.sub hint_y).abs (hmom.mul_const _) fun θ ↦
          abs_neuronEval_relu_sub_le θ x y
    _ = (∫ θ, ‖θ‖ ^ 2 ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))) *
          ‖x - y‖ := integral_mul_const _ _

theorem lipschitzWith_meanFieldNet_relu {d : ℕ}
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) :
    LipschitzWith
      (∫ θ : ParamSpace d, ‖θ‖ ^ 2
        ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d))).toNNReal
      (meanFieldNet Real.relu μ) := by
  have hnonneg : 0 ≤ ∫ θ : ParamSpace d, ‖θ‖ ^ 2
      ∂((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hnonneg]
  exact abs_meanFieldNet_relu_sub_le μ x y

@[fun_prop] theorem continuous_meanFieldNet_relu {d : ℕ}
    (μ : TauCeti.WassersteinSpace 2 (ParamSpace d)) : Continuous (meanFieldNet Real.relu μ) :=
  (lipschitzWith_meanFieldNet_relu μ).continuous

end MeanFieldNetworks

end Papers.arxiv_2511_21466
