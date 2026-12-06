module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Approximate Synchronization
   of Memristive Hopfield Neural Networks", arXiv:2506.23279, https://arxiv.org/abs/2506.23279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Definitions and Vector Fields for Memristive Hopfield Neural Networks

Section 1 and Definition 1.1 of Yuncheng You, *Approximate Synchronization of Memristive Hopfield
Neural Networks* (`arXiv:2506.23279v1`):

1. **Euclidean norm coordinate bounds**: `euclideanSpace_norm_le_sum_abs` and
   `euclideanSpace_abs_apply_le_norm`.
2. **Sigmoidal coupling function** `sigmoid r V s = (1 + exp (-r (s - V)))⁻¹` (`\eqref{Ga}`).
3. **mHNN state space and parameters**: `MHNNState m` (`ℝ^{m+1}`), `MHNNParams m` (`\eqref{Meq}`,
   `\eqref{Asp}`), quadratic memristor window `memristorWindow`, evolutionary vector field
   `MHNNParams.field` (`\eqref{pb}`–`\eqref{opf}`), and `MHNNParams.linearCouplingField`.
4. **Network synchronous degree** (`\eqref{gap}`, Definition 1.1): `syncDegree`,
   `syncDegree_eq_sup_lt`, and `IsApproxExpSynchronizable`.
5. **Non-degenerate parameter witness**: `sampleMHNNParams`.

## Source correspondence

- `\label{Meq}`, `\label{pb}`, `\label{opA}`, `\label{opf}`: `MHNNParams`, `MHNNParams.field`.
- `\label{Ga}`: `sigmoid`; `\label{inc}`: `MHNNState`, `mkMHNNState`.
- `\label{Asp}`: `MHNNParams`, `memristorWindow`.
- Definition 1.1 (`\label{gap}`): `syncDegree`, `syncDegree_eq_sup_lt`,
  `IsApproxExpSynchronizable`.
-/

public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2506_23279

/-! ### 1. Euclidean Norm Coordinate Bounds -/

/-- On a finite `EuclideanSpace ℝ ι`, the Euclidean norm is bounded above by the $\ell^1$ sum of
coordinate magnitudes: $\|x\| \le \sum_{i} |x_i|$. -/
lemma euclideanSpace_norm_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : ι, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)
  have hnonneg : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
  nlinarith [norm_nonneg x]

/-- On a finite `EuclideanSpace ℝ ι`, each coordinate magnitude is bounded by the Euclidean norm:
$|x_i| \le \|x\|$. -/
lemma euclideanSpace_abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-! ### 2. Sigmoidal Synaptic Coupling Function -/

/-- Sigmoidal interneuron synaptic coupling function
$\Gamma(s) = (1 + \exp(-r(s - V)))^{-1}$ (`\eqref{Ga}`). -/
@[expose] noncomputable def sigmoid (r V s : ℝ) : ℝ :=
  1 / (1 + Real.exp (-r * (s - V)))

/-- Unfolding formula for `sigmoid`. -/
lemma sigmoid_def (r V s : ℝ) : sigmoid r V s = 1 / (1 + Real.exp (-r * (s - V))) := rfl

/-- `sigmoid r V s` is strictly positive for all real arguments. -/
lemma sigmoid_pos (r V s : ℝ) : 0 < sigmoid r V s := by unfold sigmoid; positivity

/-- `sigmoid r V s` is non-negative for all real arguments. -/
lemma sigmoid_nonneg (r V s : ℝ) : 0 ≤ sigmoid r V s := (sigmoid_pos r V s).le

/-- `sigmoid r V s` is strictly less than `1` for all real arguments. -/
lemma sigmoid_lt_one (r V s : ℝ) : sigmoid r V s < 1 := by
  unfold sigmoid; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-r * (s - V))]

/-- Lower bound for `sigmoid r V s` when `r > 0` and `|s| ≤ R`. -/
lemma one_div_one_add_exp_le_sigmoid {r V R s : ℝ} (hr : 0 < r) (hs : |s| ≤ R) :
    1 / (1 + Real.exp (r * (R + |V|))) ≤ sigmoid r V s := by
  unfold sigmoid
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : -R ≤ s := (abs_le.mp hs).1
  have h2 : V ≤ |V| := le_abs_self V
  have harg : -r * (s - V) ≤ r * (R + |V|) := by nlinarith
  linarith [Real.exp_le_exp.mpr harg]

/-- `sigmoid r V` is differentiable everywhere with derivative
$r \exp(-r(s - V)) / (1 + \exp(-r(s - V)))^2$. -/
lemma hasDerivAt_sigmoid (r V s : ℝ) :
    HasDerivAt (sigmoid r V)
      (r * Real.exp (-r * (s - V)) / (1 + Real.exp (-r * (s - V))) ^ 2) s := by
  have hden : HasDerivAt (fun x ↦ 1 + Real.exp (-r * (x - V)))
      (Real.exp (-r * (s - V)) * (-r * 1)) s :=
    (((hasDerivAt_id s).sub_const V).const_mul (-r)).exp.const_add 1
  have hne : 1 + Real.exp (-r * (s - V)) ≠ 0 := by positivity
  convert hden.inv hne using 1
  · ext x; simp [sigmoid, one_div]
  · ring

/-- `sigmoid r V` is globally `|r|`-Lipschitz on `ℝ`. -/
lemma lipschitzWith_sigmoid (r V : ℝ) :
    LipschitzWith (Real.toNNReal |r|) (sigmoid r V) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_sigmoid r V s).differentiableAt)
  intro s
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal |r| (abs_nonneg r), Real.norm_eq_abs,
    (hasDerivAt_sigmoid r V s).deriv]
  have he : 0 < Real.exp (-r * (s - V)) := Real.exp_pos _
  have hden : 0 < (1 + Real.exp (-r * (s - V))) ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_of_pos he, abs_of_pos hden, div_le_iff₀ hden]
  have h1 : Real.exp (-r * (s - V)) ≤ (1 + Real.exp (-r * (s - V))) ^ 2 := by
    nlinarith [sq_nonneg (1 - Real.exp (-r * (s - V)))]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg r)

/-! ### 3. Memristive Hopfield Neural Network (mHNN) State Space and Parameters -/

/-- State space $\mathbb{R}^{m+1}$ of an $m$-neuron memristive Hopfield neural network, realized
as `EuclideanSpace ℝ (Fin m ⊕ Unit)` so the Euclidean norm squared equals
$\sum_{i=1}^m u_i^2 + \rho^2$. -/
abbrev MHNNState (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Unit)

/-- Electrical potential $u_i$ of the $i$-th neuron in state `g : MHNNState m`. -/
@[expose] def neuronPotential {m : ℕ} (g : MHNNState m) (i : Fin m) : ℝ := g (Sum.inl i)

/-- Memductance $\rho$ of the memristor in state `g : MHNNState m`. -/
@[expose] def memductance {m : ℕ} (g : MHNNState m) : ℝ := g (Sum.inr ())

/-- Constructor for `MHNNState m` from neuron potentials `u : Fin m → ℝ` and memductance `ρ : ℝ`. -/
@[expose] noncomputable def mkMHNNState {m : ℕ} (u : Fin m → ℝ) (ρ : ℝ) : MHNNState m :=
  (WithLp.equiv 2 (Fin m ⊕ Unit → ℝ)).symm (Sum.elim u fun _ ↦ ρ)

@[simp] lemma neuronPotential_mkMHNNState {m : ℕ} (u : Fin m → ℝ) (ρ : ℝ) (i : Fin m) :
    neuronPotential (mkMHNNState u ρ) i = u i := rfl

@[simp] lemma memductance_mkMHNNState {m : ℕ} (u : Fin m → ℝ) (ρ : ℝ) :
    memductance (mkMHNNState u ρ) = ρ := rfl

/-- Expansion of the Euclidean norm squared on `MHNNState m`:
$\|g\|^2 = \sum_{i=1}^m u_i^2 + \rho^2$. -/
lemma norm_sq_mhnnState {m : ℕ} (g : MHNNState m) :
    ‖g‖ ^ 2 = (∑ i : Fin m, (neuronPotential g i) ^ 2) + (memductance g) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

/-- Bound on an individual neuron potential from `‖g‖ ^ 2`. -/
lemma neuronPotential_sq_le_norm_sq {m : ℕ} (g : MHNNState m) (i : Fin m) :
    (neuronPotential g i) ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [norm_sq_mhnnState]
  have hsum : (neuronPotential g i) ^ 2 ≤ ∑ j : Fin m, (neuronPotential g j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (neuronPotential g j)) (Finset.mem_univ i)
  linarith [sq_nonneg (memductance g)]

/-- Bound on the memductance squared from `‖g‖ ^ 2`. -/
lemma memductance_sq_le_norm_sq {m : ℕ} (g : MHNNState m) :
    (memductance g) ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [norm_sq_mhnnState]
  have hsum : 0 ≤ ∑ j : Fin m, (neuronPotential g j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (neuronPotential g j)
  linarith

/-- Quadratic memristor window function $\varphi_i(s) = 1 - \eta_i s^2$ (`\eqref{Asp}`). -/
@[expose] def memristorWindow (η s : ℝ) : ℝ := 1 - η * s ^ 2

@[simp] lemma memristorWindow_apply (η s : ℝ) : memristorWindow η s = 1 - η * s ^ 2 := rfl

/-- Parameters and standing assumptions (`\eqref{Meq}`, `\eqref{Ga}`, `\eqref{Asp}`) for an
$m$-neuron memristive Hopfield neural network. -/
structure MHNNParams (m : ℕ) where
  /-- Number of neurons is at least 2. -/
  two_le_m : 2 ≤ m
  /-- Self-decay rates $a_i > 0$. -/
  a : Fin m → ℝ
  /-- Memductance decay rate $b > 0$. -/
  b : ℝ
  /-- Activation uniform bound $\beta > 0$. -/
  beta : ℝ
  /-- Memristor quadratic window coefficients $\eta_i > 0$. -/
  eta : Fin m → ℝ
  /-- Memristive coupling strength $k > 0$. -/
  k : ℝ
  /-- Synaptic interconnection weights $w_{ij} \in \mathbb{R}$. -/
  w : Fin m → Fin m → ℝ
  /-- External input potentials $J_i \in \mathbb{R}$. -/
  J : Fin m → ℝ
  /-- Memductance feedback coefficients $\gamma_i \in \mathbb{R}$. -/
  gamma : Fin m → ℝ
  /-- Network interneuron coupling strength $P > 0$. -/
  P : ℝ
  /-- Sigmoidal slope parameter $r > 0$. -/
  r : ℝ
  /-- Neuron bursting switch threshold $V \in \mathbb{R}$. -/
  V : ℝ
  /-- Heterogeneous activation functions $f_i : \mathbb{R} \to \mathbb{R}$. -/
  f : Fin m → ℝ → ℝ
  /-- Standing positivity, dissipativity ($a_i > k$), and activation regularity (`\eqref{Asp}`). -/
  b_pos : 0 < b
  beta_pos : 0 < beta
  eta_pos : ∀ i, 0 < eta i
  k_pos : 0 < k
  P_pos : 0 < P
  r_pos : 0 < r
  k_lt_a : ∀ i, k < a i
  abs_f_le : ∀ i s, |f i s| ≤ beta
  locallyLipschitz_f : ∀ i, LocallyLipschitz (f i)

namespace MHNNParams

variable {m : ℕ} (p : MHNNParams m)

/-- Canonical first neuron index `0 : Fin m`. -/
@[expose] def firstNeuron : Fin m :=
  ⟨0, by have := p.two_le_m; omega⟩

section
include p
/-- `(Finset.univ : Finset (Fin m))` is nonempty. -/
lemma univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨p.firstNeuron, Finset.mem_univ _⟩
end

/-- Every $a_i$ is strictly positive since $a_i > k > 0$. -/
lemma a_pos (i : Fin m) : 0 < p.a i :=
  lt_trans p.k_pos (p.k_lt_a i)

/-- Minimum self-decay rate $a = \min_{1 \le i \le m} a_i$. -/
@[expose] noncomputable def aMin : ℝ := Finset.univ.inf' p.univ_nonempty p.a

/-- $a = \min_i a_i \le a_i$ for every $i$. -/
lemma aMin_le (i : Fin m) : p.aMin ≤ p.a i :=
  Finset.inf'_le p.a (Finset.mem_univ i)

/-- $a > k$ (`\eqref{Asp}`). -/
lemma k_lt_aMin : p.k < p.aMin := by
  rw [aMin, Finset.lt_inf'_iff]
  exact fun i _ ↦ p.k_lt_a i

/-- $0 < a - k$. -/
lemma aMin_sub_k_pos : 0 < p.aMin - p.k :=
  sub_pos.mpr p.k_lt_aMin

/-- Maximum weight magnitude $W = \max_{i,j} |w_{ij}|$. -/
@[expose] noncomputable def wMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.w ij.1 ij.2|

lemma abs_w_le_wMax (i j : Fin m) : |p.w i j| ≤ p.wMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.w ij.1 ij.2|) (Finset.mem_univ (i, j))

lemma wMax_nonneg : 0 ≤ p.wMax :=
  (abs_nonneg _).trans (p.abs_w_le_wMax p.firstNeuron p.firstNeuron)

/-- Maximum external input magnitude $J = \max_i |J_i|$. -/
@[expose] noncomputable def jMax : ℝ :=
  Finset.univ.sup' p.univ_nonempty fun i : Fin m ↦ |p.J i|

lemma abs_J_le_jMax (i : Fin m) : |p.J i| ≤ p.jMax :=
  Finset.le_sup' (fun i : Fin m ↦ |p.J i|) (Finset.mem_univ i)

lemma jMax_nonneg : 0 ≤ p.jMax :=
  (abs_nonneg _).trans (p.abs_J_le_jMax p.firstNeuron)

/-- Maximum memductance feedback magnitude $\gamma = \max_i |\gamma_i|$. -/
@[expose] noncomputable def gammaMax : ℝ :=
  Finset.univ.sup' p.univ_nonempty fun i : Fin m ↦ |p.gamma i|

lemma abs_gamma_le_gammaMax (i : Fin m) : |p.gamma i| ≤ p.gammaMax :=
  Finset.le_sup' (fun i : Fin m ↦ |p.gamma i|) (Finset.mem_univ i)

lemma gammaMax_nonneg : 0 ≤ p.gammaMax :=
  (abs_nonneg _).trans (p.abs_gamma_le_gammaMax p.firstNeuron)

lemma gamma_sq_le_gammaMax_sq (i : Fin m) : (p.gamma i) ^ 2 ≤ p.gammaMax ^ 2 :=
  sq_le_sq.mpr (by rw [abs_of_nonneg p.gammaMax_nonneg]; exact p.abs_gamma_le_gammaMax i)

/-- Maximum pairwise decay mismatch $a^* = \max_{i,j} |a_i - a_j|$. -/
@[expose] noncomputable def aDiffMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2|

lemma abs_a_sub_le_aDiffMax (i j : Fin m) : |p.a i - p.a j| ≤ p.aDiffMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.a ij.1 - p.a ij.2|) (Finset.mem_univ (i, j))

lemma aDiffMax_nonneg : 0 ≤ p.aDiffMax :=
  (abs_nonneg _).trans (p.abs_a_sub_le_aDiffMax p.firstNeuron p.firstNeuron)

/-- Maximum pairwise weight row mismatch $W^* = \max_{i,j,\ell} |w_{i\ell} - w_{j\ell}|$. -/
@[expose] noncomputable def wDiffMax : ℝ :=
  Finset.univ.sup' ⟨((p.firstNeuron, p.firstNeuron), p.firstNeuron), Finset.mem_univ _⟩
    fun ijl : (Fin m × Fin m) × Fin m ↦ |p.w ijl.1.1 ijl.2 - p.w ijl.1.2 ijl.2|

lemma abs_w_sub_le_wDiffMax (i j l : Fin m) : |p.w i l - p.w j l| ≤ p.wDiffMax :=
  Finset.le_sup' (fun ijl : (Fin m × Fin m) × Fin m ↦ |p.w ijl.1.1 ijl.2 - p.w ijl.1.2 ijl.2|)
    (Finset.mem_univ ((i, j), l))

lemma wDiffMax_nonneg : 0 ≤ p.wDiffMax :=
  (abs_nonneg _).trans (p.abs_w_sub_le_wDiffMax p.firstNeuron p.firstNeuron p.firstNeuron)

/-- Maximum pairwise memristor window mismatch $\eta^* = \max_{i,j} |\eta_i - \eta_j|$. -/
@[expose] noncomputable def etaDiffMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2|

lemma abs_eta_sub_le_etaDiffMax (i j : Fin m) : |p.eta i - p.eta j| ≤ p.etaDiffMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.eta ij.1 - p.eta ij.2|) (Finset.mem_univ (i, j))

lemma etaDiffMax_nonneg : 0 ≤ p.etaDiffMax :=
  (abs_nonneg _).trans (p.abs_eta_sub_le_etaDiffMax p.firstNeuron p.firstNeuron)

/-- Maximum pairwise external input mismatch $J^* = \max_{i,j} |J_i - J_j|$. -/
@[expose] noncomputable def jDiffMax : ℝ :=
  Finset.univ.sup' ⟨(p.firstNeuron, p.firstNeuron), Finset.mem_univ _⟩
    fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2|

lemma abs_J_sub_le_jDiffMax (i j : Fin m) : |p.J i - p.J j| ≤ p.jDiffMax :=
  Finset.le_sup' (fun ij : Fin m × Fin m ↦ |p.J ij.1 - p.J ij.2|) (Finset.mem_univ (i, j))

lemma jDiffMax_nonneg : 0 ≤ p.jDiffMax :=
  (abs_nonneg _).trans (p.abs_J_sub_le_jDiffMax p.firstNeuron p.firstNeuron)

/-- Right-hand side vector field $A g + F(g)$ of the mHNN initial value problem
(`\eqref{Meq}`, `\eqref{pb}`–`\eqref{opf}`). -/
@[expose] noncomputable def field (g : MHNNState m) : MHNNState m :=
  mkMHNNState
    (fun i ↦ -p.a i * neuronPotential g i +
      (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)) +
      p.k * memristorWindow (p.eta i) (memductance g) * neuronPotential g i + p.J i -
      p.P * neuronPotential g i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)))
    ((∑ i : Fin m, p.gamma i * neuronPotential g i) - p.b * memductance g)

@[simp] lemma neuronPotential_field (g : MHNNState m) (i : Fin m) :
    neuronPotential (p.field g) i = -p.a i * neuronPotential g i +
      (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)) +
      p.k * memristorWindow (p.eta i) (memductance g) * neuronPotential g i + p.J i -
      p.P * neuronPotential g i * (∑ j : Fin m, sigmoid p.r p.V (neuronPotential g j)) := rfl

@[simp] lemma memductance_field (g : MHNNState m) :
    memductance (p.field g) =
      (∑ i : Fin m, p.gamma i * neuronPotential g i) - p.b * memductance g := rfl

/-- Right-hand side vector field of the mHNN with linear synaptic coupling
$-P \sum_{j=1}^m (u_i - u_j)$ (Corollary 3.2, `\eqref{wP}`). -/
@[expose] noncomputable def linearCouplingField (g : MHNNState m) : MHNNState m :=
  mkMHNNState
    (fun i ↦ -p.a i * neuronPotential g i +
      (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)) +
      p.k * memristorWindow (p.eta i) (memductance g) * neuronPotential g i + p.J i -
      p.P * (∑ j : Fin m, (neuronPotential g i - neuronPotential g j)))
    ((∑ i : Fin m, p.gamma i * neuronPotential g i) - p.b * memductance g)

@[simp] lemma neuronPotential_linearCouplingField (g : MHNNState m) (i : Fin m) :
    neuronPotential (p.linearCouplingField g) i = -p.a i * neuronPotential g i +
      (∑ j : Fin m, p.w i j * p.f j (neuronPotential g j)) +
      p.k * memristorWindow (p.eta i) (memductance g) * neuronPotential g i + p.J i -
      p.P * (∑ j : Fin m, (neuronPotential g i - neuronPotential g j)) := rfl

@[simp] lemma memductance_linearCouplingField (g : MHNNState m) :
    memductance (p.linearCouplingField g) =
      (∑ i : Fin m, p.gamma i * neuronPotential g i) - p.b * memductance g := rfl

/-- Each activation function $f_i$ is Lipschitz on any closed ball `Metric.closedBall 0 R`. -/
lemma exists_lipschitzOnWith_f_closedBall (i : Fin m) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (p.f i) (Metric.closedBall 0 R) :=
  (p.locallyLipschitz_f i).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)

lemma abs_neuronPotential_le_of_mem_closedBall {R : ℝ} {g : MHNNState m}
    (hg : g ∈ Metric.closedBall (0 : MHNNState m) R) (i : Fin m) :
    |neuronPotential g i| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hg
  exact (euclideanSpace_abs_apply_le_norm g (Sum.inl i)).trans hg

lemma abs_memductance_le_of_mem_closedBall {R : ℝ} {g : MHNNState m}
    (hg : g ∈ Metric.closedBall (0 : MHNNState m) R) :
    |memductance g| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hg
  exact (euclideanSpace_abs_apply_le_norm g (Sum.inr ())).trans hg

end MHNNParams

/-! ### 4. Network Synchronous Degree and Approximate Synchronization (Definition 1.1) -/

/-- Network synchronous degree (`\eqref{gap}`, Definition 1.1) of a family of trajectories
`u : Z → ℝ → Fin m → ℝ` over initial states `g⁰ : Z`:
$$\deg_s(\mathcal{NW}) = \sup_{g^0 \in Z} \max_{i, j}
  \limsup_{t \to \infty} |u_i(t; g^0) - u_j(t; g^0)|.$$ -/
@[expose] noncomputable def syncDegree {Z : Type*} {m : ℕ} [Nonempty (Fin m)]
    (u : Z → ℝ → Fin m → ℝ) : ℝ :=
  sSup (Set.range fun g₀ : Z ↦
    Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin m ↦
      Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop)

/-- Equivalence between the all-pairs maximum in `syncDegree` and the strict upper-triangular
maximum $\max_{1 \le i < j \le m} \limsup_{t \to \infty} |u_i(t; g^0) - u_j(t; g^0)|$ in
`\eqref{gap}` (`Definition 1.1`) for $m \ge 2$ and asymptotically bounded pairwise gaps. -/
lemma syncDegree_eq_sup_lt {Z : Type*} {m : ℕ} [Nonempty (Fin m)] (hm : 2 ≤ m)
    (u : Z → ℝ → Fin m → ℝ)
    (hbdd : ∀ (g₀ : Z) (i j : Fin m),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ |u g₀ t i - u g₀ t j|)) :
    syncDegree u =
      sSup (Set.range fun g₀ : Z ↦
        (Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2).sup'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          fun ij ↦ Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop) := by
  let sLt := Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2
  let ij₀ : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hij₀ : ij₀ ∈ sLt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr zero_lt_one⟩
  have h_inner : ∀ g₀ : Z,
      (Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin m ↦
        Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop) =
      sLt.sup' ⟨ij₀, hij₀⟩ fun ij : Fin m × Fin m ↦
        Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop := by
    intro g₀
    let f : Fin m × Fin m → ℝ := fun ij ↦
      Filter.limsup (fun t : ℝ ↦ |u g₀ t ij.1 - u g₀ t ij.2|) Filter.atTop
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun ij _ ↦ Finset.le_sup' f (Finset.mem_univ ij))
    refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
    change f (i, j) ≤ _
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · have hzero : f (i, i) = 0 := by
        simp only [f, sub_self, abs_zero, Filter.limsup_const]
      rw [hzero]
      exact (Filter.le_limsup_of_frequently_le
        (Filter.Eventually.of_forall fun t ↦ abs_nonneg _).frequently
        (hbdd g₀ ij₀.1 ij₀.2)).trans (Finset.le_sup' f hij₀)
    · have hcomm : f (i, j) = f (j, i) := by
        simp only [f, abs_sub_comm (u g₀ _ i) (u g₀ _ j)]
      rw [hcomm]
      exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  unfold syncDegree
  simp_rw [h_inner]
  dsimp only [sLt]

/-- Quantitative approximate exponential synchronization (`\eqref{gap}`, `\eqref{aas}`,
Definition 1.1) for a parameterized family of network trajectories `u : ℝ → Z → ℝ → Fin m → ℝ`
indexed by coupling strength `P > 0`: for every prescribed gap `ε > 0`, there exist a threshold
`P*` and an exponential convergence rate function `μ : ℝ → ℝ` (`μ P > 0` for `P > P*`) such
that whenever `P > P*`, all pairwise interneuron gaps are asymptotically bounded above, the
trajectory-wise maximum gaps are bounded above over initial states `g⁰ : Z`, the synchronous
degree is strictly less than `ε`, and every trajectory gap decays exponentially at rate `μ P`
after an initial transient time `T(g⁰)`. -/
@[expose] def IsApproxExpSynchronizable {Z : Type*} {m : ℕ} [Nonempty (Fin m)]
    (u : ℝ → Z → ℝ → Fin m → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (Pstar : ℝ) (μ : ℝ → ℝ),
      ∀ P : ℝ, Pstar < P →
        0 < μ P ∧
        (∀ g₀ : Z, ∀ i j : Fin m,
          Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℝ ↦ |u P g₀ t i - u P g₀ t j|)) ∧
        BddAbove (Set.range fun g₀ : Z ↦
          Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin m ↦
            Filter.limsup (fun t : ℝ ↦ |u P g₀ t ij.1 - u P g₀ t ij.2|) Filter.atTop) ∧
        syncDegree (u P) < ε ∧
        ∀ g₀ : Z, ∃ (T₀ C₀ : ℝ), 0 ≤ T₀ ∧ 0 ≤ C₀ ∧
          ∀ t : ℝ, T₀ < t → ∀ i j : Fin m,
            |u P g₀ t i - u P g₀ t j| ^ 2 ≤
              Real.exp (-μ P * (t - T₀)) * |u P g₀ T₀ i - u P g₀ T₀ j| ^ 2 + C₀ ^ 2 ∧
              C₀ < ε

/-! ### 5. Concrete Non-Degenerate mHNN Parameter Witness -/

/-- Non-degenerate 2-neuron heterogeneous memristive Hopfield neural network parameter witness
(`m = 2`, distinct self-decay rates `a₀ = 2`, `a₁ = 3`, distinct memristor windows `η₀ = 1`,
`η₁ = 2`, and distinct sigmoidal activations). -/
@[expose] noncomputable def sampleMHNNParams : MHNNParams 2 where
  two_le_m := le_rfl
  a := fun i ↦ if i = 0 then 2 else 3
  b := 1
  beta := 1
  eta := fun i ↦ if i = 0 then 1 else 2
  k := 1
  w := fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 2 else 1)
  J := fun i ↦ if i = 0 then 1 else -1
  gamma := fun i ↦ if i = 0 then 1 else 2
  P := 5
  r := 1
  V := 0
  f := fun i s ↦ if i = 0 then sigmoid 1 0 s else sigmoid 2 1 s - 1 / 2
  b_pos := zero_lt_one
  beta_pos := zero_lt_one
  eta_pos := fun i ↦ by fin_cases i <;> norm_num
  k_pos := zero_lt_one
  P_pos := by norm_num
  r_pos := zero_lt_one
  k_lt_a := fun i ↦ by fin_cases i <;> norm_num
  abs_f_le := fun i s ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [abs_of_pos (sigmoid_pos 1 0 s)]
      exact (sigmoid_lt_one 1 0 s).le
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith [sigmoid_pos 2 1 s, sigmoid_lt_one 2 1 s]
  locallyLipschitz_f := fun i ↦ by
    fin_cases i
    · exact (lipschitzWith_sigmoid 1 0).locallyLipschitz
    · exact ((lipschitzWith_sigmoid 2 1).sub (LipschitzWith.const _)).locallyLipschitz

end Papers.arxiv_2506_23279
