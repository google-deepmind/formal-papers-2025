module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.Preliminaries
public import PaperLib.Analysis.ODE.Reachability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Feedforward Neural Networks and Interval Inclusion Functions

Formalization in Lean under standard Lean axioms of the $H$-layer feedforward neural network (FNN)
controller architecture, slope-bounded diagonal activations, FNN-controlled closed-loop dynamics,
and localized interval and CROWN-style affine inclusion functions from Section 3.1 of Ajeyemi,
Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability for Systems with Control
Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **Feedforward neural networks**: `nnLayerDim`, `FeedforwardNN`, `FeedforwardNN.evalLayer`,
  `FeedforwardNN.eval`, `IsSlopeBoundedActivation`, `FeedforwardNN.HasSlopeBoundedActivations`,
  `isSlopeBoundedActivation_of_deriv_mem_Icc`, `relu_isSlopeBoundedActivation`,
  `leakyRelu_isSlopeBoundedActivation`, `logisticSigmoid`, `sigmoid_isSlopeBoundedActivation`,
  `IsSlopeBoundedActivation.lipschitzWith_one`, `FeedforwardNN.exists_lipschitzWith`,
  `FeedforwardNN.continuous_eval`.
- **FNN-controlled dynamics and reachable sets**: `nnControlledField`, `nnReachSet`,
  `locallyLipschitzOn_nnControlledField`.
- **Interval and CROWN affine inclusion functions**: `InclusionMap`, `MatrixInclusionMap`,
  `AffineEnclosure`, `IsInclusionOn`, `IsGlobalInclusion`, `IsMatrixInclusionOn`,
  `IsAffineEnclosureOn`, `AffineEnclosure.toInclusionMap`, `IsAffineEnclosureOn.toInclusionOn`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 3.1 (lines 206–236):
  - Eq. (4) and slope-bounded diagonal activations (ReLU, leaky ReLU, sigmoid):
    `FeedforwardNN`, `FeedforwardNN.eval`, `IsSlopeBoundedActivation`,
    `relu_isSlopeBoundedActivation`, `leakyRelu_isSlopeBoundedActivation`,
    `sigmoid_isSlopeBoundedActivation`, `FeedforwardNN.exists_lipschitzWith`.
  - Eq. (5) and reachable sets $\mathcal{R}_{\mathrm{nn}}(t,
    \mathcal{X}_0)$: `nnControlledField`, `nnReachSet`, `locallyLipschitzOn_nnControlledField`.
  - Localized interval inclusion maps and Eq. (6): `InclusionMap`,
    `MatrixInclusionMap`, `AffineEnclosure`, `IsInclusionOn`, `IsMatrixInclusionOn`,
    `IsAffineEnclosureOn`, `AffineEnclosure.toInclusionMap`, `IsAffineEnclosureOn.toInclusionOn`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2504_08249

/-! ### 1. Feedforward Neural Networks -/

section FeedforwardNetworks

/-- Layer width schedule `n₀, n₁, ..., n_H` of an `H`-layer feedforward neural network. -/
@[expose]
def nnLayerDim (n : ℕ) {H : ℕ} (hiddenDim : Fin H → ℕ) : Fin (H + 1) → ℕ :=
  Fin.cases n hiddenDim

theorem nnLayerDim_def (n : ℕ) {H : ℕ} (hiddenDim : Fin H → ℕ) :
    nnLayerDim n hiddenDim = Fin.cases n hiddenDim := by rfl
@[simp, grind =] theorem nnLayerDim_zero (n : ℕ) {H : ℕ} (hiddenDim : Fin H → ℕ) :
    nnLayerDim n hiddenDim 0 = n := by rfl
@[simp, grind =] theorem nnLayerDim_succ (n : ℕ) {H : ℕ} (hiddenDim : Fin H → ℕ) (i : Fin H) :
    nnLayerDim n hiddenDim i.succ = hiddenDim i := by rfl

/-- An `H`-layer feedforward neural network mapping `Fin n → ℝ` to `Fin m → ℝ`. -/
structure FeedforwardNN (n m H : ℕ) where
  /-- Width $n_{i+1}$ of each hidden layer $i \in \{0, \dots, H-1\}$. -/
  hiddenDim : Fin H → ℕ
  /-- Weight matrix $W^{(i)}$ at hidden layer $i$. -/
  weights :
    (i : Fin H) → Matrix (Fin (hiddenDim i)) (Fin (nnLayerDim n hiddenDim i.castSucc)) ℝ
  /-- Bias vector $b^{(i)}$ at hidden layer $i$. -/
  biases : (i : Fin H) → (Fin (hiddenDim i) → ℝ)
  /-- Activation map $\Phi^{(i)}$ at hidden layer $i$. -/
  activations : (i : Fin H) → (Fin (hiddenDim i) → ℝ) → (Fin (hiddenDim i) → ℝ)
  /-- Output weight matrix $W^{(H)}$. -/
  outWeight : Matrix (Fin m) (Fin (nnLayerDim n hiddenDim (Fin.last H))) ℝ
  /-- Output bias vector $b^{(H)}$. -/
  outBias : Fin m → ℝ

/-- Recursive hidden-layer representation `φ^{(k)}` (`k = 0, ..., H`) of `nn` at input `x`. -/
def FeedforwardNN.evalLayer {n m H : ℕ} (nn : FeedforwardNN n m H) (x : Fin n → ℝ) :
    (k : Fin (H + 1)) → (Fin (nnLayerDim n nn.hiddenDim k) → ℝ) :=
  Fin.induction x fun i prev ↦ nn.activations i (nn.weights i *ᵥ prev + nn.biases i)

theorem FeedforwardNN.evalLayer_def {n m H : ℕ} (nn : FeedforwardNN n m H) (x : Fin n → ℝ) :
    nn.evalLayer x =
      Fin.induction x fun i prev ↦ nn.activations i (nn.weights i *ᵥ prev + nn.biases i) := by rfl

@[simp, grind =] theorem FeedforwardNN.evalLayer_zero {n m H : ℕ} (nn : FeedforwardNN n m H)
    (x : Fin n → ℝ) : nn.evalLayer x 0 = x := by
  change Fin.induction (motive := fun k ↦ Fin (nnLayerDim n nn.hiddenDim k) → ℝ) x
    (fun i prev ↦ nn.activations i (nn.weights i *ᵥ prev + nn.biases i)) 0 = x
  exact Fin.induction_zero _ _

@[simp, grind =] theorem FeedforwardNN.evalLayer_succ {n m H : ℕ} (nn : FeedforwardNN n m H)
    (x : Fin n → ℝ) (i : Fin H) : nn.evalLayer x i.succ =
      nn.activations i (nn.weights i *ᵥ nn.evalLayer x i.castSucc + nn.biases i) := by
  change Fin.induction (motive := fun k ↦ Fin (nnLayerDim n nn.hiddenDim k) → ℝ) x
    (fun j prev ↦ nn.activations j (nn.weights j *ᵥ prev + nn.biases j)) i.succ = _
  exact Fin.induction_succ _ _ i

/-- Output evaluation `𝒩(x) = W^{(H)} φ^{(H)} + b^{(H)}` of a feedforward neural network. -/
def FeedforwardNN.eval {n m H : ℕ} (nn : FeedforwardNN n m H) (x : Fin n → ℝ) : Fin m → ℝ :=
  nn.outWeight *ᵥ nn.evalLayer x (Fin.last H) + nn.outBias

theorem FeedforwardNN.eval_def {n m H : ℕ} (nn : FeedforwardNN n m H) (x : Fin n → ℝ) :
    nn.eval x = nn.outWeight *ᵥ nn.evalLayer x (Fin.last H) + nn.outBias := by rfl
@[simp, grind =] theorem FeedforwardNN.eval_apply {n m H : ℕ} (nn : FeedforwardNN n m H)
    (x : Fin n → ℝ) (i : Fin m) :
    nn.eval x i = (nn.outWeight *ᵥ nn.evalLayer x (Fin.last H)) i + nn.outBias i := by rfl
@[simp, grind =] theorem FeedforwardNN.eval_zero {n m : ℕ} (nn : FeedforwardNN n m 0)
    (x : Fin n → ℝ) : nn.eval x = nn.outWeight *ᵥ x + nn.outBias := by
  change nn.outWeight *ᵥ nn.evalLayer x 0 + nn.outBias = nn.outWeight *ᵥ x + nn.outBias
  rw [FeedforwardNN.evalLayer_zero]

/-- Coordinatewise diagonal activation predicate with secant slopes bounded in `[0, 1]`. -/
def IsSlopeBoundedActivation {d : ℕ} (Φ : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∃ σ : Fin d → ℝ → ℝ, (∀ z j, Φ z j = σ j (z j)) ∧
    ∀ j x y, x ≠ y → 0 ≤ (σ j x - σ j y) / (x - y) ∧ (σ j x - σ j y) / (x - y) ≤ 1

theorem isSlopeBoundedActivation_def {d : ℕ} (Φ : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsSlopeBoundedActivation Φ = (∃ σ : Fin d → ℝ → ℝ, (∀ z j, Φ z j = σ j (z j)) ∧
      ∀ j x y, x ≠ y → 0 ≤ (σ j x - σ j y) / (x - y) ∧ (σ j x - σ j y) / (x - y) ≤ 1) := by rfl
@[grind =] theorem isSlopeBoundedActivation_iff {d : ℕ} {Φ : (Fin d → ℝ) → (Fin d → ℝ)} :
    IsSlopeBoundedActivation Φ ↔ ∃ σ : Fin d → ℝ → ℝ, (∀ z j, Φ z j = σ j (z j)) ∧
      ∀ j x y, x ≠ y → 0 ≤ (σ j x - σ j y) / (x - y) ∧ (σ j x - σ j y) / (x - y) ≤ 1 := Iff.rfl

/-- Predicate asserting that every hidden layer of `nn` uses a slope-bounded diagonal activation. -/
def FeedforwardNN.HasSlopeBoundedActivations {n m H : ℕ} (nn : FeedforwardNN n m H) : Prop :=
  ∀ i : Fin H, IsSlopeBoundedActivation (nn.activations i)

theorem FeedforwardNN.hasSlopeBoundedActivations_def {n m H : ℕ} (nn : FeedforwardNN n m H) :
    nn.HasSlopeBoundedActivations = ∀ i : Fin H, IsSlopeBoundedActivation (nn.activations i) :=
  by rfl
@[grind =] theorem FeedforwardNN.hasSlopeBoundedActivations_iff {n m H : ℕ}
    {nn : FeedforwardNN n m H} :
    nn.HasSlopeBoundedActivations ↔ ∀ i : Fin H, IsSlopeBoundedActivation (nn.activations i) :=
  Iff.rfl

/-- Mean-value sufficient condition for `IsSlopeBoundedActivation`: any coordinatewise activation
whose scalar components have derivatives everywhere in `[0, 1]` has secant slopes in `[0, 1]`. -/
theorem isSlopeBoundedActivation_of_deriv_mem_Icc {d : ℕ} (σ σ' : Fin d → ℝ → ℝ)
    (hderiv : ∀ j t, HasDerivAt (σ j) (σ' j t) t)
    (hbounds : ∀ j t, 0 ≤ σ' j t ∧ σ' j t ≤ 1) :
    IsSlopeBoundedActivation (fun (z : Fin d → ℝ) j ↦ σ j (z j)) := by
  refine ⟨σ, fun _ _ ↦ rfl, fun j x y hxy ↦ ?_⟩
  have hlt_case {a b : ℝ} (hab : a < b) :
      0 ≤ (σ j b - σ j a) / (b - a) ∧ (σ j b - σ j a) / (b - a) ≤ 1 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (σ j) (σ' j) hab
      (fun t _ ↦ (hderiv j t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv j t)
    rw [← hc]
    exact hbounds j c
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hsym : (σ j x - σ j y) / (x - y) = (σ j y - σ j x) / (y - x) := by
      rw [← neg_sub (σ j y) (σ j x), ← neg_sub y x, neg_div_neg_eq]
    rw [hsym]
    exact hlt_case hlt
  · exact hlt_case hgt

private lemma relu_slope_bounds {x y : ℝ} (hlt : x < y) :
    0 ≤ (max x 0 - max y 0) / (x - y) ∧ (max x 0 - max y 0) / (x - y) ≤ 1 := by
  have heq : (max x 0 - max y 0) / (x - y) = (max y 0 - max x 0) / (y - x) := by
    rw [← neg_sub (max y 0) (max x 0), ← neg_sub y x, neg_div_neg_eq]
  rw [heq]; have hyx : 0 < y - x := sub_pos.mpr hlt
  refine ⟨div_nonneg (sub_nonneg.mpr (max_le_max hlt.le le_rfl)) hyx.le, (div_le_one hyx).mpr ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (hx.trans hlt.le)]
  · rcases le_or_gt 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right hx.le]; linarith
    · rw [max_eq_right hy.le, max_eq_right hx.le]; linarith

/-- The coordinatewise ReLU map `z ↦ (j ↦ max (z j) 0)` satisfies `IsSlopeBoundedActivation`. -/
theorem relu_isSlopeBoundedActivation {d : ℕ} :
    IsSlopeBoundedActivation (fun (z : Fin d → ℝ) j ↦ max (z j) 0) := by
  refine ⟨fun _ t ↦ max t 0, fun _ _ ↦ rfl, fun _ x y hxy ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact relu_slope_bounds hlt
  · have hsym : (max x 0 - max y 0) / (x - y) = (max y 0 - max x 0) / (y - x) := by
      rw [← neg_sub (max y 0) (max x 0), ← neg_sub y x, neg_div_neg_eq]
    rw [hsym]; exact relu_slope_bounds hgt

/-- The coordinatewise leaky ReLU map `z ↦ (j ↦ max (z j) (a * z j))` with negative-branch slope
`a ∈ [0, 1]` satisfies `IsSlopeBoundedActivation`. -/
theorem leakyRelu_isSlopeBoundedActivation {d : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsSlopeBoundedActivation (fun (z : Fin d → ℝ) j ↦ max (z j) (a * z j)) := by
  have hdecomp (t : ℝ) : max t (a * t) = (1 - a) * max t 0 + a * t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_left (by nlinarith : a * t ≤ t)]; ring
    · rw [max_eq_right ht.le, max_eq_right (by nlinarith : t ≤ a * t)]; ring
  obtain ⟨σ, hdiag, hrelu⟩ := relu_isSlopeBoundedActivation (d := d)
  refine ⟨fun _ t ↦ max t (a * t), fun _ _ ↦ rfl, fun j x y hxy ↦ ?_⟩
  obtain ⟨hr0, hr1⟩ := hrelu j x y hxy
  rw [← hdiag (fun _ ↦ x) j, ← hdiag (fun _ ↦ y) j] at hr0 hr1
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsl : (max x (a * x) - max y (a * y)) / (x - y) =
      (1 - a) * ((max x 0 - max y 0) / (x - y)) + a := by
    rw [hdecomp x, hdecomp y]
    field_simp [hne]
    ring
  rw [hsl]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Standard logistic sigmoid scalar function $\sigma(t) = (1 + e^{-t})^{-1}$. -/
def logisticSigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

theorem logisticSigmoid_def (t : ℝ) : logisticSigmoid t = (1 + Real.exp (-t))⁻¹ := by rfl

/-- The coordinatewise logistic sigmoid map `z ↦ (j ↦ logisticSigmoid (z j))` satisfies
`IsSlopeBoundedActivation`. -/
theorem sigmoid_isSlopeBoundedActivation {d : ℕ} :
    IsSlopeBoundedActivation (fun (z : Fin d → ℝ) j ↦ logisticSigmoid (z j)) := by
  refine isSlopeBoundedActivation_of_deriv_mem_Icc (fun _ ↦ logisticSigmoid)
    (fun _ t ↦ Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) (fun _ t ↦ ?_) (fun _ t ↦ ?_)
  · have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
    have hd_exp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (((hasDerivAt_id t).neg).exp).const_add 1
    exact (hd_exp.inv hden).congr_deriv (by ring)
  · have he : 0 < Real.exp (-t) := Real.exp_pos (-t)
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    nlinarith [sq_nonneg (Real.exp (-t))]

/-- Every slope-bounded diagonal activation function is `1`-Lipschitz in the `ℓ_∞` norm. -/
theorem IsSlopeBoundedActivation.lipschitzWith_one {d : ℕ} {Φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hΦ : IsSlopeBoundedActivation Φ) : LipschitzWith 1 Φ := by
  obtain ⟨σ, hdiag, hsl⟩ := hΦ
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro j; rw [hdiag u j, hdiag v j, Real.dist_eq]
  have hcoord : |σ j (u j) - σ j (v j)| ≤ |u j - v j| := by
    rcases eq_or_ne (u j) (v j) with heq | hne
    · simp [heq]
    · obtain ⟨h0, h1⟩ := hsl j (u j) (v j) hne
      have hmul : σ j (u j) - σ j (v j) = ((σ j (u j) - σ j (v j)) / (u j - v j)) * (u j - v j) :=
        (div_mul_cancel₀ _ (sub_ne_zero.mpr hne)).symm
      rw [hmul, abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  exact hcoord.trans (by simpa only [Real.dist_eq] using dist_le_pi_dist u v j)

private lemma lipschitzWith_mulVec_add {q p : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) (b : Fin q → ℝ) :
    LipschitzWith (Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊) (fun x ↦ A *ᵥ x + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i; rw [dist_eq_norm, ← Pi.sub_apply, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub,
    Matrix.mulVec, dotProduct]
  calc ‖∑ j, A i j * (x - y) j‖
    _ ≤ ∑ j, ‖A i j‖ * ‖(x - y) j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ ≤ ∑ j, ‖A i j‖ * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (↑(Finset.univ.sup fun i' ↦ ∑ j, ‖A i' j‖₊) : ℝ) * dist x y := by
        rw [dist_eq_norm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun i' ↦ ∑ j, ‖A i' j‖₊) (Finset.mem_univ i))

/-- Every feedforward neural network with slope-bounded activations is globally Lipschitz on
`Fin n → ℝ`. -/
theorem FeedforwardNN.exists_lipschitzWith {n m H : ℕ} (nn : FeedforwardNN n m H)
    (hnn : nn.HasSlopeBoundedActivations) : ∃ K : ℝ≥0, LipschitzWith K nn.eval := by
  have hlayer : ∀ k : Fin (H + 1), ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ nn.evalLayer x k) := by
    intro k
    refine Fin.induction ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [FeedforwardNN.evalLayer_zero, NNReal.coe_one, one_mul]; exact le_rfl⟩
      (fun i ⟨K_prev, hprev⟩ ↦ ?_) k
    have hcomp := (hnn i).lipschitzWith_one.comp
      ((lipschitzWith_mulVec_add (nn.weights i) (nn.biases i)).comp hprev)
    have heq : (fun x ↦ nn.evalLayer x i.succ) = (nn.activations i ∘
        (fun x ↦ nn.weights i *ᵥ x + nn.biases i) ∘ fun x ↦ nn.evalLayer x i.castSucc) :=
      funext fun x ↦ FeedforwardNN.evalLayer_succ nn x i
    exact ⟨_, heq ▸ hcomp⟩
  rcases hlayer (Fin.last H) with ⟨K_last, hlast⟩
  exact ⟨_ * K_last, (lipschitzWith_mulVec_add nn.outWeight nn.outBias).comp hlast⟩

/-- Continuity of `nn.eval` for any feedforward neural network with slope-bounded activations. -/
theorem FeedforwardNN.continuous_eval {n m H : ℕ} (nn : FeedforwardNN n m H)
    (hnn : nn.HasSlopeBoundedActivations) : Continuous nn.eval := by
  obtain ⟨_, hlip⟩ := nn.exists_lipschitzWith hnn
  exact hlip.continuous

end FeedforwardNetworks

/-! ### 2. FNN-Controlled Dynamics and Reachable Sets -/

section FNNDynamics

/-- Right-hand side vector field `f̃(x) + g(x) 𝒩(x)` of the FNN-controlled closed-loop system. -/
def nnControlledField {n m : ℕ} (f_tilde : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (N : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  f_tilde x + g x *ᵥ N x

theorem nnControlledField_def {n m : ℕ} (f_tilde : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (N : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : nnControlledField f_tilde g N x = f_tilde x + g x *ᵥ N x := by rfl
@[simp, grind =] theorem nnControlledField_apply {n m : ℕ}
    (f_tilde : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (N : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (i : Fin n) :
    nnControlledField f_tilde g N x i = f_tilde x i + (g x *ᵥ N x) i := by rfl

/-- Point-time reachable set `ℛ_nn(t, X₀) = {φ_nn(t, x₀) | x₀ ∈ X₀}` at time `t`. -/
def nnReachSet {n : ℕ} (φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (X₀ : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ODE.reachSetAt φ_nn t X₀

theorem nnReachSet_def {n : ℕ} (φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (X₀ : Set (Fin n → ℝ)) : nnReachSet φ_nn t X₀ = ODE.reachSetAt φ_nn t X₀ := by rfl
@[grind =] theorem mem_nnReachSet_iff {n : ℕ} {φ_nn : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {X₀ : Set (Fin n → ℝ)} {y : Fin n → ℝ} :
    y ∈ nnReachSet φ_nn t X₀ ↔ ∃ x₀ ∈ X₀, φ_nn t x₀ = y := ODE.mem_reachSetAt_iff

private lemma norm_mulVec_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖M *ᵥ v‖ ≤ (m : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; rw [Matrix.mulVec, dotProduct]
  calc ‖∑ j : Fin m, M i j * v j‖
    _ ≤ ∑ j : Fin m, ‖M i j‖ * ‖v j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ ≤ ∑ j : Fin m, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
        (Matrix.norm_apply_le_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * ‖M‖ * ‖v‖ := by simp [mul_assoc]

/-- Local Lipschitz continuity of `nnControlledField f_tilde g N` on `D`. -/
theorem locallyLipschitzOn_nnControlledField {n m : ℕ} {D : Set (Fin n → ℝ)}
    {f_tilde : (Fin n → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {N : (Fin n → ℝ) → (Fin m → ℝ)} (hf : LocallyLipschitzOn D f_tilde)
    (hg : LocallyLipschitzOn D g) (hN : LocallyLipschitzOn D N) :
    LocallyLipschitzOn D (nnControlledField f_tilde g N) := by
  intro x hx
  obtain ⟨K₁, s₁, hs₁, hlip₁⟩ := hf hx; obtain ⟨K₂, s₂, hs₂, hlip₂⟩ := hg hx
  obtain ⟨K₃, s₃, hs₃, hlip₃⟩ := hN hx
  let s : Set (Fin n → ℝ) := s₁ ∩ s₂ ∩ s₃ ∩ (D ∩ Metric.ball x 1)
  have hs_mem : s ∈ 𝓝[D] x := inter_mem (inter_mem (inter_mem hs₁ hs₂) hs₃)
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one)))
  let Mg : ℝ≥0 := K₂ + ‖g x‖₊; let MN : ℝ≥0 := K₃ + ‖N x‖₊
  refine ⟨K₁ + (m : ℝ≥0) * (K₂ * MN + Mg * K₃), s, hs_mem,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hNy : ‖N y‖ ≤ (MN : ℝ) := (norm_le_norm_sub_add (N y) (N x)).trans <| by
    have hd1 : ‖N y - N x‖ ≤ K₃ * dist y x := by
      simpa only [dist_eq_norm] using hlip₃.dist_le_mul y hy.1.2 x (mem_of_mem_nhdsWithin hx hs₃)
    have hd := hd1.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy.2.2).le K₃.coe_nonneg)
    have hcoe : (MN : ℝ) = K₃ + ‖N x‖ := by simp only [MN, NNReal.coe_add, coe_nnNorm]
    linarith
  have hgz : ‖g z‖ ≤ (Mg : ℝ) := (norm_le_norm_sub_add (g z) (g x)).trans <| by
    have hd1 : ‖g z - g x‖ ≤ K₂ * dist z x := by
      simpa only [dist_eq_norm] using hlip₂.dist_le_mul z hz.1.1.2 x (mem_of_mem_nhdsWithin hx hs₂)
    have hd := hd1.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz.2.2).le K₂.coe_nonneg)
    have hcoe : (Mg : ℝ) = K₂ + ‖g x‖ := by simp only [Mg, NNReal.coe_add, coe_nnNorm]
    linarith
  have hdiff : nnControlledField f_tilde g N y - nnControlledField f_tilde g N z =
      (f_tilde y - f_tilde z) + ((g y - g z) *ᵥ N y + g z *ᵥ (N y - N z)) := by
    rw [nnControlledField_def, nnControlledField_def, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
  rw [dist_eq_norm, hdiff]
  have hf_bd : ‖f_tilde y - f_tilde z‖ ≤ K₁ * dist y z := by
    simpa only [dist_eq_norm] using hlip₁.dist_le_mul y hy.1.1.1 z hz.1.1.1
  have hg_bd : ‖g y - g z‖ ≤ K₂ * dist y z := by
    simpa only [dist_eq_norm] using hlip₂.dist_le_mul y hy.1.1.2 z hz.1.1.2
  have hN_bd : ‖N y - N z‖ ≤ K₃ * dist y z := by
    simpa only [dist_eq_norm] using hlip₃.dist_le_mul y hy.1.2 z hz.1.2
  have ht1 : ‖(g y - g z) *ᵥ N y‖ ≤ (m : ℝ) * (K₂ * MN) * dist y z := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul hg_bd hNy (norm_nonneg _) (by positivity)) (Nat.cast_nonneg m)
    linarith [norm_mulVec_le (g y - g z) (N y),
      show (m : ℝ) * (K₂ * dist y z * MN) = (m : ℝ) * (K₂ * MN) * dist y z by ring]
  have ht2 : ‖g z *ᵥ (N y - N z)‖ ≤ (m : ℝ) * (Mg * K₃) * dist y z := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul hgz hN_bd (norm_nonneg _) Mg.coe_nonneg) (Nat.cast_nonneg m)
    linarith [norm_mulVec_le (g z) (N y - N z),
      show (m : ℝ) * (Mg * (K₃ * dist y z)) = (m : ℝ) * (Mg * K₃) * dist y z by ring]
  calc ‖(f_tilde y - f_tilde z) + ((g y - g z) *ᵥ N y + g z *ᵥ (N y - N z))‖
    _ ≤ ‖f_tilde y - f_tilde z‖ + (‖(g y - g z) *ᵥ N y‖ + ‖g z *ᵥ (N y - N z)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ K₁ * dist y z + ((m : ℝ) * (K₂ * MN) * dist y z + (m : ℝ) * (Mg * K₃) * dist y z) := by
        linarith
    _ = ↑(K₁ + (m : ℝ≥0) * (K₂ * MN + Mg * K₃)) * dist y z := by
        simp only [Mg, MN, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, coe_nnNorm]; ring

end FNNDynamics

/-! ### 3. Inclusion Functions and CROWN Localized Affine Enclosures -/

section InclusionFunctions

/-- Interval inclusion map `(lo, hi) : ℝⁿ × ℝⁿ → ℝᵖ × ℝᵖ` for `d : ℝⁿ → ℝᵖ`. -/
@[ext]
structure InclusionMap (n p : ℕ) where
  /-- Lower inclusion bound $\underline{\mathsf{D}}(u, v)$. -/
  lo : (Fin n → ℝ) → (Fin n → ℝ) → (Fin p → ℝ)
  /-- Upper inclusion bound $\overline{\mathsf{D}}(u, v)$. -/
  hi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin p → ℝ)

/-- Entrywise interval matrix inclusion map `(lo, hi)` for `g : ℝⁿ → ℝ^{n×m}`. -/
@[ext]
structure MatrixInclusionMap (n m : ℕ) where
  /-- Lower matrix inclusion bound $\underline{\mathsf{G}}(u, v)$. -/
  lo : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Upper matrix inclusion bound $\overline{\mathsf{G}}(u, v)$. -/
  hi : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ

/-- Localized affine enclosure `(slope, dLo, dHi)` providing box-dependent affine bounds
`slope(u, v) x + dLo(u, v) ≤ N(x) ≤ slope(u, v) x + dHi(u, v)`. -/
@[ext]
structure AffineEnclosure (n m : ℕ) where
  /-- Box-dependent linear slope matrix $C_{[u, v]}$. -/
  slope : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ
  /-- Lower affine intercept offset $\underline{d}_{[u, v]}$. -/
  dLo : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)
  /-- Upper affine intercept offset $\overline{d}_{[u, v]}$. -/
  dHi : (Fin n → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)

/-- Predicate asserting that `D` is a valid inclusion function for `d` on `[Y_lo, Y_hi]`. -/
def IsInclusionOn {n p : ℕ} (D : InclusionMap n p) (d : (Fin n → ℝ) → (Fin p → ℝ))
    (Y_lo Y_hi : Fin n → ℝ) : Prop :=
  ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi → ∀ x ∈ Set.Icc u v, D.lo u v ≤ d x ∧ d x ≤ D.hi u v

theorem isInclusionOn_def {n p : ℕ} (D : InclusionMap n p) (d : (Fin n → ℝ) → (Fin p → ℝ))
    (Y_lo Y_hi : Fin n → ℝ) : IsInclusionOn D d Y_lo Y_hi =
      (∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
        ∀ x ∈ Set.Icc u v, D.lo u v ≤ d x ∧ d x ≤ D.hi u v) := by rfl

@[grind =] theorem isInclusionOn_iff {n p : ℕ} {D : InclusionMap n p}
    {d : (Fin n → ℝ) → (Fin p → ℝ)} {Y_lo Y_hi : Fin n → ℝ} : IsInclusionOn D d Y_lo Y_hi ↔
      ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
        ∀ x ∈ Set.Icc u v, D.lo u v ≤ d x ∧ d x ≤ D.hi u v := Iff.rfl

/-- Predicate asserting that `D` is a global inclusion function for `d`. -/
def IsGlobalInclusion {n p : ℕ} (D : InclusionMap n p) (d : (Fin n → ℝ) → (Fin p → ℝ)) : Prop :=
  ∀ u v, u ≤ v → ∀ x ∈ Set.Icc u v, D.lo u v ≤ d x ∧ d x ≤ D.hi u v

theorem isGlobalInclusion_def {n p : ℕ} (D : InclusionMap n p) (d : (Fin n → ℝ) → (Fin p → ℝ)) :
    IsGlobalInclusion D d =
      (∀ u v, u ≤ v → ∀ x ∈ Set.Icc u v, D.lo u v ≤ d x ∧ d x ≤ D.hi u v) := by rfl

@[grind =] theorem isGlobalInclusion_iff {n p : ℕ} {D : InclusionMap n p}
    {d : (Fin n → ℝ) → (Fin p → ℝ)} : IsGlobalInclusion D d ↔
      ∀ u v, u ≤ v → ∀ x ∈ Set.Icc u v, D.lo u v ≤ d x ∧ d x ≤ D.hi u v := Iff.rfl

theorem IsGlobalInclusion.isInclusionOn {n p : ℕ} {D : InclusionMap n p}
    {d : (Fin n → ℝ) → (Fin p → ℝ)} (hD : IsGlobalInclusion D d) (Y_lo Y_hi : Fin n → ℝ) :
    IsInclusionOn D d Y_lo Y_hi := fun u v _ huv _ x hx ↦ hD u v huv x hx

/-- Predicate asserting that `G` is an entrywise matrix inclusion function for `g` on
`[Y_lo, Y_hi]`. -/
def IsMatrixInclusionOn {n m : ℕ} (G : MatrixInclusionMap n m)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (Y_lo Y_hi : Fin n → ℝ) : Prop :=
  ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
    ∀ x ∈ Set.Icc u v, ∀ i j, G.lo u v i j ≤ g x i j ∧ g x i j ≤ G.hi u v i j

theorem isMatrixInclusionOn_def {n m : ℕ} (G : MatrixInclusionMap n m)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (Y_lo Y_hi : Fin n → ℝ) :
    IsMatrixInclusionOn G g Y_lo Y_hi = (∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
      ∀ x ∈ Set.Icc u v, ∀ i j, G.lo u v i j ≤ g x i j ∧ g x i j ≤ G.hi u v i j) := by rfl

@[grind =] theorem isMatrixInclusionOn_iff {n m : ℕ} {G : MatrixInclusionMap n m}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {Y_lo Y_hi : Fin n → ℝ} :
    IsMatrixInclusionOn G g Y_lo Y_hi ↔ ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
      ∀ x ∈ Set.Icc u v, ∀ i j, G.lo u v i j ≤ g x i j ∧ g x i j ≤ G.hi u v i j := Iff.rfl

/-- Predicate asserting that `A` is a localized affine enclosure for `N` on `[Y_lo, Y_hi]`. -/
def IsAffineEnclosureOn {n m : ℕ} (A : AffineEnclosure n m)
    (N : (Fin n → ℝ) → (Fin m → ℝ)) (Y_lo Y_hi : Fin n → ℝ) : Prop :=
  ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
    ∀ x ∈ Set.Icc u v, A.slope u v *ᵥ x + A.dLo u v ≤ N x ∧ N x ≤ A.slope u v *ᵥ x + A.dHi u v

theorem isAffineEnclosureOn_def {n m : ℕ} (A : AffineEnclosure n m)
    (N : (Fin n → ℝ) → (Fin m → ℝ)) (Y_lo Y_hi : Fin n → ℝ) :
    IsAffineEnclosureOn A N Y_lo Y_hi = (∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
      ∀ x ∈ Set.Icc u v,
        A.slope u v *ᵥ x + A.dLo u v ≤ N x ∧ N x ≤ A.slope u v *ᵥ x + A.dHi u v) := by rfl

@[grind =] theorem isAffineEnclosureOn_iff {n m : ℕ} {A : AffineEnclosure n m}
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {Y_lo Y_hi : Fin n → ℝ} :
    IsAffineEnclosureOn A N Y_lo Y_hi ↔ ∀ u v, Y_lo ≤ u → u ≤ v → v ≤ Y_hi →
      ∀ x ∈ Set.Icc u v,
        A.slope u v *ᵥ x + A.dLo u v ≤ N x ∧ N x ≤ A.slope u v *ᵥ x + A.dHi u v := Iff.rfl

/-- Box inclusion map induced by an `AffineEnclosure` via positive/negative matrix splitting. -/
def AffineEnclosure.toInclusionMap {n m : ℕ} (A : AffineEnclosure n m) : InclusionMap n m where
  lo u v := posPartMatrix (A.slope u v) *ᵥ u + negPartMatrix (A.slope u v) *ᵥ v + A.dLo u v
  hi u v := posPartMatrix (A.slope u v) *ᵥ v + negPartMatrix (A.slope u v) *ᵥ u + A.dHi u v

theorem AffineEnclosure.toInclusionMap_def {n m : ℕ} (A : AffineEnclosure n m) :
    A.toInclusionMap =
      { lo := fun u v ↦
          posPartMatrix (A.slope u v) *ᵥ u + negPartMatrix (A.slope u v) *ᵥ v + A.dLo u v
        hi := fun u v ↦
          posPartMatrix (A.slope u v) *ᵥ v + negPartMatrix (A.slope u v) *ᵥ u + A.dHi u v } := by
            rfl

@[simp, grind =] theorem AffineEnclosure.toInclusionMap_lo {n m : ℕ} (A : AffineEnclosure n m)
    (u v : Fin n → ℝ) : A.toInclusionMap.lo u v =
      posPartMatrix (A.slope u v) *ᵥ u + negPartMatrix (A.slope u v) *ᵥ v + A.dLo u v := by rfl

@[simp, grind =] theorem AffineEnclosure.toInclusionMap_hi {n m : ℕ} (A : AffineEnclosure n m)
    (u v : Fin n → ℝ) : A.toInclusionMap.hi u v =
      posPartMatrix (A.slope u v) *ᵥ v + negPartMatrix (A.slope u v) *ᵥ u + A.dHi u v := by rfl

/-- Converting a localized affine enclosure via `AffineEnclosure.toInclusionMap` yields a valid
interval inclusion function on `[Y_lo, Y_hi]`. -/
theorem IsAffineEnclosureOn.toInclusionOn {n m : ℕ} {A : AffineEnclosure n m}
    {N : (Fin n → ℝ) → (Fin m → ℝ)} {Y_lo Y_hi : Fin n → ℝ}
    (hA : IsAffineEnclosureOn A N Y_lo Y_hi) : IsInclusionOn A.toInclusionMap N Y_lo Y_hi := by
  intro u v hu huv hv x hx
  obtain ⟨hlo, hhi⟩ := hA u v hu huv hv x hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := posPartMatrix_mulVec_add_negPartMatrix_mulVec_le (A.slope u v) hx i
    have h2 := hlo i
    simp only [AffineEnclosure.toInclusionMap_lo, Pi.add_apply] at h1 h2 ⊢; linarith
  · have h1 := le_posPartMatrix_mulVec_add_negPartMatrix_mulVec (A.slope u v) hx i
    have h2 := hhi i
    simp only [AffineEnclosure.toInclusionMap_hi, Pi.add_apply] at h1 h2 ⊢; linarith

end InclusionFunctions

end Papers.arxiv_2504_08249
