module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feedforward Neural Network Controllers and Nonlinearity Isolation

This module formalizes Sections 4.A--4.B of Biazetto, Fiacchini, Prieur, and de Andrade
(`arXiv:2511.11997v1`) under standard Lean axioms: $\ell$-layer feedforward neural network
controllers bridged to canonical `NeuralNetwork.ANN` carriers, global Lipschitz regularity,
strict lower triangularity and nilpotent invertibility, and the isolated affine-nonlinear
controller representation separating stacked hidden activation units from linear weights.

## Main declarations

* `Papers.«arxiv-2511.11997».lipschitzWith_multidimAct`: preservation of Lipschitz constants by
  `NeuralNetwork.multidimAct`.
* `Papers.«arxiv-2511.11997».FeedforwardController`,
  `Papers.«arxiv-2511.11997».FeedforwardController.layerOut`,
  `Papers.«arxiv-2511.11997».FeedforwardController.eval`,
  `Papers.«arxiv-2511.11997».FeedforwardController.evalScalar`,
  `Papers.«arxiv-2511.11997».FeedforwardController.toANN`,
  `Papers.«arxiv-2511.11997».FeedforwardController.toANN_realize`, and
  `Papers.«arxiv-2511.11997».FeedforwardController.exists_lipschitzWith_eval_euclidean`:
  recursive $\ell$-layer feedforward architecture, canonical `NeuralNetwork.ANN` bridge, and
  global Lipschitz bounds.
* `Papers.«arxiv-2511.11997».IsStrictLowerTriangular`,
  `Papers.«arxiv-2511.11997».IsStrictLowerTriangular.isNilpotent`, and
  `Papers.«arxiv-2511.11997».IsStrictLowerTriangular.isUnit_one_sub`: strict lower triangularity,
  vanishing $n$-th power, and invertibility of $I - M$.
* `Papers.«arxiv-2511.11997».IsolatedController`,
  `Papers.«arxiv-2511.11997».IsIsolatedResponse`,
  `Papers.«arxiv-2511.11997».IsolatedController.existsUnique_isIsolatedResponse`, and
  `Papers.«arxiv-2511.11997».FeedforwardController.toIsolated`: isolated affine-nonlinear
  controller representation, well-posedness under strict lower triangularity, and equivalence
  with $\ell$-layer feedforward evaluation.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.11997v1`, Sections 4.A--4.B):
* Eqs. (10)--(12): `FeedforwardController`, `FeedforwardController.layerOut`,
  `FeedforwardController.eval`, `FeedforwardController.evalScalar`,
  `FeedforwardController.toANN`, `FeedforwardController.toANN_realize`.
* Eqs. (13)--(15): `NeuralNetwork.multidimAct`, `IsolatedController`,
  `IsIsolatedResponse`, `FeedforwardController.toIsolated`,
  `FeedforwardController.isStrictLowerTriangular_toIsolated`,
  `FeedforwardController.isIsolatedResponse_toIsolated_iff`,
  `FeedforwardController.toIsolated_eval_eq`.
-/

public section

namespace Papers.arxiv_2511_11997

open scoped Matrix

/-! ### Coordinatewise Nonlinearity and Feedforward Controllers -/

theorem multidimAct_zero_of_map_zero {φ : ℝ → ℝ} (hφ : φ 0 = 0) (n : ℕ) :
    NeuralNetwork.multidimAct φ (0 : Fin n → ℝ) = 0 := funext fun _ ↦ by simp [hφ]

/-- Coordinatewise application of a $K$-Lipschitz scalar map is $K$-Lipschitz. -/
theorem lipschitzWith_multidimAct {φ : ℝ → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) (n : ℕ) :
    LipschitzWith K (NeuralNetwork.multidimAct φ (d := n)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (by positivity)).mpr fun i ↦
    (hφ.dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

private lemma exists_lipschitzWith_affine {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin p → ℝ) : ∃ K : NNReal, LipschitzWith K (fun x : Fin q → ℝ ↦ A *ᵥ x + b) := by
  let Cval : ℝ := ∑ i : Fin p, ∑ j : Fin q, |A i j|
  let C : NNReal := ⟨Cval, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff
    (mul_nonneg C.coe_nonneg dist_nonneg)).mpr fun i ↦ ?_⟩
  have hsub : (A *ᵥ x + b) i - (A *ᵥ y + b) i = ∑ j : Fin q, A i j * (x j - y j) := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow : |(A *ᵥ x + b) i - (A *ᵥ y + b) i| ≤ (∑ j : Fin q, |A i j|) * dist x y := by
    rw [hsub, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist x y j)
      (abs_nonneg _)
  have hC : (C : ℝ) = Cval := rfl
  rw [Real.dist_eq, hC]
  exact hrow.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun r : Fin p ↦ ∑ j, |A r j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) dist_nonneg)

/-- An $\ell$-layer feedforward neural network controller mapping $\mathbb{R}^{n_0}$ to
$\mathbb{R}^{n_u}$ with shared scalar activation $\varphi : \mathbb{R} \to \mathbb{R}$. -/
@[ext]
structure FeedforwardController (n₀ nᵤ ℓ : ℕ) where
  /-- Width $n_i$ of hidden layer $i \in \{0, \dots, \ell - 1\}$. -/
  hiddenWidth : Fin ℓ → ℕ
  /-- Hidden weight matrix $W_i \in \mathbb{R}^{n_i \times n_{i-1}}$ for layer $i$. -/
  W : ∀ i : Fin ℓ, Matrix (Fin (hiddenWidth i)) (Fin (Fin.cases n₀ hiddenWidth i.castSucc)) ℝ
  /-- Hidden bias vector $b_i \in \mathbb{R}^{n_i}$ for layer $i$. -/
  b : ∀ i : Fin ℓ, Fin (hiddenWidth i) → ℝ
  /-- Output weight matrix $W_{\ell + 1} \in \mathbb{R}^{n_u \times n_\ell}$. -/
  WOut : Matrix (Fin nᵤ) (Fin (Fin.cases n₀ hiddenWidth (Fin.last ℓ))) ℝ
  /-- Output bias vector $b_{\ell + 1} \in \mathbb{R}^{n_u}$. -/
  bOut : Fin nᵤ → ℝ
  /-- Scalar activation function $\varphi : \mathbb{R} \to \mathbb{R}$. -/
  φ : ℝ → ℝ

namespace FeedforwardController

section Basic

variable {n₀ nᵤ ℓ : ℕ} (nn : FeedforwardController n₀ nᵤ ℓ)

/-- Width of layer $j \in \{0, \dots, \ell\}$. -/
abbrev layerWidth (j : Fin (ℓ + 1)) : ℕ := Fin.cases n₀ nn.hiddenWidth j

/-- Total number of hidden activation units $n_\phi = \sum_{i=1}^\ell n_i$. -/
@[expose] def totalNeurons : ℕ := ∑ i : Fin ℓ, nn.hiddenWidth i

theorem totalNeurons_def : nn.totalNeurons = ∑ i : Fin ℓ, nn.hiddenWidth i := rfl

/-- Recursive post-activation signal $\omega_j(Z) \in \mathbb{R}^{n_j}$ at layer $j$. -/
def layerOut (Z : Fin n₀ → ℝ) (j : Fin (ℓ + 1)) : Fin (nn.layerWidth j) → ℝ :=
  Fin.induction (motive := fun j ↦ Fin (nn.layerWidth j) → ℝ)
    Z (fun k prev ↦ NeuralNetwork.multidimAct nn.φ (nn.W k *ᵥ prev + nn.b k)) j

theorem layerOut_def (Z : Fin n₀ → ℝ) (j : Fin (ℓ + 1)) :
    nn.layerOut Z j = Fin.induction (motive := fun j ↦ Fin (nn.layerWidth j) → ℝ)
      Z (fun k prev ↦ NeuralNetwork.multidimAct nn.φ (nn.W k *ᵥ prev + nn.b k)) j := by rfl

@[simp, grind =] theorem layerOut_zero (Z : Fin n₀ → ℝ) : nn.layerOut Z 0 = Z := by
  exact Fin.induction_zero (motive := fun j ↦ Fin (nn.layerWidth j) → ℝ)
    Z (fun k prev ↦ NeuralNetwork.multidimAct nn.φ (nn.W k *ᵥ prev + nn.b k))

@[simp, grind =] theorem layerOut_succ (Z : Fin n₀ → ℝ) (k : Fin ℓ) :
    nn.layerOut Z k.succ =
      NeuralNetwork.multidimAct nn.φ (nn.W k *ᵥ nn.layerOut Z k.castSucc + nn.b k) := by
  exact Fin.induction_succ (motive := fun j ↦ Fin (nn.layerWidth j) → ℝ)
    Z (fun k prev ↦ NeuralNetwork.multidimAct nn.φ (nn.W k *ᵥ prev + nn.b k)) k

/-- Output $u_\phi(Z) = W_{\ell + 1} \omega_\ell(Z) + b_{\ell + 1}$ of `nn`. -/
def eval (Z : Fin n₀ → ℝ) : Fin nᵤ → ℝ := nn.WOut *ᵥ nn.layerOut Z (Fin.last ℓ) + nn.bOut

theorem eval_def (Z : Fin n₀ → ℝ) :
    nn.eval Z = nn.WOut *ᵥ nn.layerOut Z (Fin.last ℓ) + nn.bOut := by rfl

@[simp, grind =] theorem eval_apply (Z : Fin n₀ → ℝ) (i : Fin nᵤ) :
    nn.eval Z i = (nn.WOut *ᵥ nn.layerOut Z (Fin.last ℓ)) i + nn.bOut i := by rfl

/-- Zero-bias feedforward controllers with $\varphi(0) = 0$ satisfy `nn.eval 0 = 0`. -/
theorem eval_zero_eq_zero (hb : ∀ i, nn.b i = 0) (hbOut : nn.bOut = 0) (hφ : nn.φ 0 = 0) :
    nn.eval 0 = 0 := by
  have hlayer : ∀ j : Fin (ℓ + 1), nn.layerOut 0 j = 0 :=
    Fin.induction (layerOut_zero nn 0) fun k ih ↦ by
      simp [layerOut_succ, ih, hb k, multidimAct_zero_of_map_zero hφ]; rfl
  ext i
  simp [hlayer (Fin.last ℓ), hbOut]

/-- Layer output $Z \mapsto \omega_j(Z)$ is globally Lipschitz when $\varphi$ is Lipschitz. -/
theorem exists_lipschitzWith_layerOut {Kφ : NNReal} (hφ : LipschitzWith Kφ nn.φ)
    (j : Fin (ℓ + 1)) : ∃ K : NNReal, LipschitzWith K (fun Z ↦ nn.layerOut Z j) := by
  refine Fin.induction (motive := fun j ↦
    ∃ K : NNReal, LipschitzWith K (fun Z ↦ nn.layerOut Z j)) ?_ ?_ j
  · exact ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [layerOut_zero, layerOut_zero, NNReal.coe_one, one_mul]
      exact le_rfl⟩
  · intro k ⟨Kprev, hprev⟩
    obtain ⟨Kaff, haff⟩ := exists_lipschitzWith_affine (nn.W k) (nn.b k)
    have hcomp := (lipschitzWith_multidimAct hφ (nn.hiddenWidth k)).comp (haff.comp hprev)
    exact ⟨Kφ * (Kaff * Kprev), LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [layerOut_succ, layerOut_succ]
      exact hcomp.dist_le_mul x y⟩

/-- Global Lipschitz continuity of `nn.eval` on `Fin n₀ → ℝ`. -/
theorem exists_lipschitzWith_eval {Kφ : NNReal} (hφ : LipschitzWith Kφ nn.φ) :
    ∃ K : NNReal, LipschitzWith K nn.eval := by
  obtain ⟨Klast, hlast⟩ := nn.exists_lipschitzWith_layerOut hφ (Fin.last ℓ)
  obtain ⟨Kout, hout⟩ := exists_lipschitzWith_affine nn.WOut nn.bOut
  have hcomp := hout.comp hlast
  exact ⟨Kout * Klast, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [eval_def, eval_def]
    exact hcomp.dist_le_mul x y⟩

/-- Global Lipschitz continuity of `nn.eval` on `EuclideanSpace ℝ (Fin n₀)`. -/
theorem exists_lipschitzWith_eval_euclidean {Kφ : NNReal} (hφ : LipschitzWith Kφ nn.φ) :
    ∃ K : NNReal, LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n₀) ↦ nn.eval x.ofLp) := by
  obtain ⟨K, hK⟩ := nn.exists_lipschitzWith_eval hφ
  exact ⟨K * 1, hK.comp (PiLp.lipschitzWith_ofLp 2 fun _ : Fin n₀ ↦ ℝ)⟩

end Basic

section Scalar

variable {n₀ ℓ : ℕ} (nn : FeedforwardController n₀ 1 ℓ)

/-- Scalar specialization $\pi : \mathbb{R}^{n_0} \to \mathbb{R}$ for $n_u = 1$. -/
def evalScalar (Z : Fin n₀ → ℝ) : ℝ := nn.eval Z 0

theorem evalScalar_def (Z : Fin n₀ → ℝ) : nn.evalScalar Z = nn.eval Z 0 := by rfl

@[simp, grind =] theorem evalScalar_zero_eq_zero (hb : ∀ i, nn.b i = 0) (hbOut : nn.bOut = 0)
    (hφ : nn.φ 0 = 0) : nn.evalScalar 0 = 0 := by
  rw [evalScalar_def, nn.eval_zero_eq_zero hb hbOut hφ, Pi.zero_apply]

/-- Global Lipschitz continuity of `nn.evalScalar` on `EuclideanSpace ℝ (Fin n₀)`. -/
theorem exists_lipschitzWith_evalScalar_euclidean {Kφ : NNReal} (hφ : LipschitzWith Kφ nn.φ) :
    ∃ K : NNReal, LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n₀) ↦ nn.evalScalar x.ofLp) := by
  obtain ⟨K, hK⟩ := nn.exists_lipschitzWith_eval_euclidean hφ
  have hcomp := (LipschitzWith.eval (0 : Fin 1)).comp hK
  exact ⟨1 * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [evalScalar_def, evalScalar_def]
    exact hcomp.dist_le_mul x y⟩

end Scalar

end FeedforwardController

/-! ### Strict Lower Triangularity and Isolation of Nonlinearities -/

/-- Strict lower triangularity on $n \times n$ real matrices: $M_{ij} = 0$ for all $i \le j$. -/
def IsStrictLowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≤ j → M i j = 0

theorem isStrictLowerTriangular_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictLowerTriangular M = ∀ i j : Fin n, i ≤ j → M i j = 0 := by rfl

@[simp, grind =] theorem isStrictLowerTriangular_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsStrictLowerTriangular M ↔ ∀ i j : Fin n, i ≤ j → M i j = 0 := by rfl

/-- Right multiplication by a diagonal matrix preserves strict lower triangularity. -/
theorem IsStrictLowerTriangular.mul_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStrictLowerTriangular M) (d : Fin n → ℝ) :
    IsStrictLowerTriangular (M * Matrix.diagonal d) := fun i j hij ↦ by
  rw [Matrix.mul_diagonal, hM i j hij, zero_mul]

/-- If $M$ is strictly lower triangular, then $(M^k)_{ij} = 0$ whenever $i < j + k$. -/
theorem IsStrictLowerTriangular.pow_apply_eq_zero_of_lt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStrictLowerTriangular M) :
    ∀ (k : ℕ) (i j : Fin n), (i : ℕ) < (j : ℕ) + k → (M ^ k) i j = 0
  | 0, i, j, hij => by simp [show i ≠ j from fun h ↦ by subst h; omega]
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmj : m ≤ j
    · rw [hM m j hmj, mul_zero]
    · rw [hM.pow_apply_eq_zero_of_lt k i m (by have := Nat.lt_of_not_ge hmj; omega), zero_mul]

/-- The $n$-th power of an $n \times n$ strictly lower triangular matrix is zero. -/
theorem IsStrictLowerTriangular.pow_card_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStrictLowerTriangular M) : M ^ n = 0 :=
  Matrix.ext fun i j ↦ hM.pow_apply_eq_zero_of_lt n i j (by omega)

/-- Every strictly lower triangular matrix is nilpotent. -/
theorem IsStrictLowerTriangular.isNilpotent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStrictLowerTriangular M) : IsNilpotent M := ⟨n, hM.pow_card_eq_zero⟩

/-- If $M$ is strictly lower triangular, then $I - M$ is invertible. -/
theorem IsStrictLowerTriangular.isUnit_one_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsStrictLowerTriangular M) : IsUnit (1 - M) := hM.isNilpotent.isUnit_one_sub

/-- Isolated affine-nonlinear neural network controller $\mathcal{N}$ mapping $\mathbb{R}^{n_0}$
to $\mathbb{R}^{n_u}$ through $n_\phi$ scalar activation units $\varphi$. -/
@[ext]
structure IsolatedController (n₀ nᵤ nφ : ℕ) where
  /-- Direct state-to-control matrix $N_{uz} \in \mathbb{R}^{n_u \times n_0}$. -/
  Nuz : Matrix (Fin nᵤ) (Fin n₀) ℝ
  /-- Post-activation-to-control matrix $N_{u\omega} \in \mathbb{R}^{n_u \times n_\phi}$. -/
  Nuw : Matrix (Fin nᵤ) (Fin nφ) ℝ
  /-- Control bias vector $N_{ub} \in \mathbb{R}^{n_u}$. -/
  Nub : Fin nᵤ → ℝ
  /-- State-to-pre-activation matrix $N_{\nu z} \in \mathbb{R}^{n_\phi \times n_0}$. -/
  Nvz : Matrix (Fin nφ) (Fin n₀) ℝ
  /-- Hidden interconnection matrix $N_{\nu\omega} \in \mathbb{R}^{n_\phi \times n_\phi}$. -/
  Nvw : Matrix (Fin nφ) (Fin nφ) ℝ
  /-- Pre-activation bias vector $N_{\nu b} \in \mathbb{R}^{n_\phi}$. -/
  Nvb : Fin nφ → ℝ
  /-- Scalar activation function $\varphi : \mathbb{R} \to \mathbb{R}$. -/
  φ : ℝ → ℝ

/-- Input-output relation $(u, \nu, \omega)$ of an `IsolatedController` at state $Z$. -/
def IsIsolatedResponse {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) (ν ω : Fin nφ → ℝ) : Prop :=
  u = ic.Nuz *ᵥ Z + ic.Nuw *ᵥ ω + ic.Nub ∧
    ν = ic.Nvz *ᵥ Z + ic.Nvw *ᵥ ω + ic.Nvb ∧ ω = NeuralNetwork.multidimAct ic.φ ν

theorem isIsolatedResponse_def {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) (ν ω : Fin nφ → ℝ) :
    IsIsolatedResponse ic Z u ν ω = (u = ic.Nuz *ᵥ Z + ic.Nuw *ᵥ ω + ic.Nub ∧
      ν = ic.Nvz *ᵥ Z + ic.Nvw *ᵥ ω + ic.Nvb ∧ ω = NeuralNetwork.multidimAct ic.φ ν) := by rfl
@[simp, grind =] theorem isIsolatedResponse_iff_eqs {n₀ nᵤ nφ : ℕ}
    {ic : IsolatedController n₀ nᵤ nφ} {Z : Fin n₀ → ℝ} {u : Fin nᵤ → ℝ} {ν ω : Fin nφ → ℝ} :
    IsIsolatedResponse ic Z u ν ω ↔ u = ic.Nuz *ᵥ Z + ic.Nuw *ᵥ ω + ic.Nub ∧
      ν = ic.Nvz *ᵥ Z + ic.Nvw *ᵥ ω + ic.Nvb ∧ ω = NeuralNetwork.multidimAct ic.φ ν := by rfl

namespace IsolatedController

private def forwardPreAct {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (i : Fin nφ) : ℝ :=
  (ic.Nvz *ᵥ Z) i + (∑ j : Fin i.1, ic.Nvw i ⟨j.1, j.2.trans i.2⟩ *
    ic.φ (forwardPreAct ic Z ⟨j.1, j.2.trans i.2⟩)) + ic.Nvb i
termination_by i.1
decreasing_by exact j.2

private lemma sum_fin_lt_eq_mulVec_of_strictLowerTriangular {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    (v : Fin nφ → ℝ) (i : Fin nφ) :
    (∑ j : Fin i.1, ic.Nvw i ⟨j.1, j.2.trans i.2⟩ * v ⟨j.1, j.2.trans i.2⟩) =
      (ic.Nvw *ᵥ v) i := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hsplit : (∑ k : Fin nφ, ic.Nvw i k * v k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin nφ ↦ k.1 < i.1), ic.Nvw i k * v k := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    rw [htri i k hk, zero_mul]
  rw [hsplit]
  exact Finset.sum_bij (fun (j : Fin i.1) _ ↦ (⟨j.1, j.2.trans i.2⟩ : Fin nφ))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma eq_forwardPreAct_of_isIsolatedResponse {n₀ nᵤ nφ : ℕ}
    (ic : IsolatedController n₀ nᵤ nφ) (htri : IsStrictLowerTriangular ic.Nvw)
    {Z : Fin n₀ → ℝ} {u : Fin nᵤ → ℝ} {ν ω : Fin nφ → ℝ}
    (hresp : IsIsolatedResponse ic Z u ν ω) : ν = forwardPreAct ic Z := by
  rcases hresp with ⟨_, hν, rfl⟩
  ext i
  induction hlt : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    have hνi := congrFun hν i; simp only [Pi.add_apply] at hνi
    rw [← sum_fin_lt_eq_mulVec_of_strictLowerTriangular ic htri
      (NeuralNetwork.multidimAct ic.φ ν) i] at hνi
    rw [hνi, forwardPreAct]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [NeuralNetwork.multidimAct_apply, ih j.1 (hlt ▸ j.2) ⟨j.1, j.2.trans i.2⟩ rfl]

/-- When $N_{\nu\omega}$ is strictly lower triangular, every state $Z$ admits a unique triple
$(u, \nu, \omega)$ satisfying `IsIsolatedResponse ic Z u ν ω`. -/
theorem existsUnique_isIsolatedResponse {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ∃! p : (Fin nᵤ → ℝ) × (Fin nφ → ℝ) × (Fin nφ → ℝ),
      IsIsolatedResponse ic Z p.1 p.2.1 p.2.2 := by
  let ν₀ := forwardPreAct ic Z; let ω₀ := NeuralNetwork.multidimAct ic.φ ν₀
  let u₀ := ic.Nuz *ᵥ Z + ic.Nuw *ᵥ ω₀ + ic.Nub
  have hex : IsIsolatedResponse ic Z u₀ ν₀ ω₀ := by
    refine ⟨rfl, funext fun i ↦ ?_, rfl⟩
    dsimp only [ν₀, ω₀]; rw [forwardPreAct]; simp only [Pi.add_apply]
    rw [← sum_fin_lt_eq_mulVec_of_strictLowerTriangular ic htri
      (NeuralNetwork.multidimAct ic.φ (forwardPreAct ic Z)) i]
    rfl
  refine ⟨(u₀, ν₀, ω₀), hex, fun ⟨u, ν, ω⟩ h ↦ ?_⟩
  have hν : ν = ν₀ := eq_forwardPreAct_of_isIsolatedResponse ic htri h
  have hω : ω = ω₀ := h.2.2.trans (by rw [hν])
  exact Prod.ext (h.1.trans (by rw [hω])) (Prod.ext hν hω)

/-- Unique control output $u_\phi(Z)$ when $N_{\nu\omega}$ is strictly lower triangular. -/
noncomputable def eval {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) : Fin nᵤ → ℝ :=
  (ic.existsUnique_isIsolatedResponse htri Z).choose.1
/-- Unique pre-activation vector $\nu_\phi(Z)$ when $N_{\nu\omega}$ is strictly lower
triangular. -/
noncomputable def preAct {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) : Fin nφ → ℝ :=
  (ic.existsUnique_isIsolatedResponse htri Z).choose.2.1
/-- Unique post-activation vector $\omega_\phi(Z)$ when $N_{\nu\omega}$ is strictly lower
triangular. -/
noncomputable def postAct {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) : Fin nφ → ℝ :=
  (ic.existsUnique_isIsolatedResponse htri Z).choose.2.2

theorem eval_def {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ic.eval htri Z = (ic.existsUnique_isIsolatedResponse htri Z).choose.1 := by rfl
theorem preAct_def {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ic.preAct htri Z = (ic.existsUnique_isIsolatedResponse htri Z).choose.2.1 := by rfl
theorem postAct_def {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ic.postAct htri Z = (ic.existsUnique_isIsolatedResponse htri Z).choose.2.2 := by rfl

/-- `(ic.eval htri Z, ic.preAct htri Z, ic.postAct htri Z)` satisfies `IsIsolatedResponse`. -/
theorem isIsolatedResponse_eval {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    IsIsolatedResponse ic Z (ic.eval htri Z) (ic.preAct htri Z) (ic.postAct htri Z) := by
  exact (ic.existsUnique_isIsolatedResponse htri Z).choose_spec.1

/-- Characterization of `IsIsolatedResponse` by `eval`, `preAct`, and `postAct`. -/
theorem isIsolatedResponse_iff {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw)
    {Z : Fin n₀ → ℝ} {u : Fin nᵤ → ℝ} {ν ω : Fin nφ → ℝ} :
    IsIsolatedResponse ic Z u ν ω ↔
      u = ic.eval htri Z ∧ ν = ic.preAct htri Z ∧ ω = ic.postAct htri Z := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hν, hω⟩ ↦ ?_⟩
  · have heq := (ic.existsUnique_isIsolatedResponse htri Z).unique
      (y₁ := (u, ν, ω)) (y₂ := (ic.eval htri Z, ic.preAct htri Z, ic.postAct htri Z))
      h (ic.isIsolatedResponse_eval htri Z)
    exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq, congrArg (fun p ↦ p.2.2) heq⟩
  · subst hu hν hω; exact ic.isIsolatedResponse_eval htri Z

@[simp, grind =] theorem postAct_eq_multidimAct {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ic.postAct htri Z = NeuralNetwork.multidimAct ic.φ (ic.preAct htri Z) := by
  exact (ic.isIsolatedResponse_eval htri Z).2.2
theorem preAct_eq {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ic.preAct htri Z = ic.Nvz *ᵥ Z + ic.Nvw *ᵥ ic.postAct htri Z + ic.Nvb := by
  exact (ic.isIsolatedResponse_eval htri Z).2.1
theorem eval_eq {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) :
    ic.eval htri Z = ic.Nuz *ᵥ Z + ic.Nuw *ᵥ ic.postAct htri Z + ic.Nub := by
  exact (ic.isIsolatedResponse_eval htri Z).1

/-- Coordinatewise forward-substitution formula for `ic.preAct htri Z i`. -/
theorem preAct_apply_eq_sum_lt {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) (Z : Fin n₀ → ℝ) (i : Fin nφ) :
    ic.preAct htri Z i = (ic.Nvz *ᵥ Z) i + (∑ j : Fin i.1, ic.Nvw i ⟨j.1, j.2.trans i.2⟩ *
      ic.φ (ic.preAct htri Z ⟨j.1, j.2.trans i.2⟩)) + ic.Nvb i := by
  have heq : ic.preAct htri Z = forwardPreAct ic Z :=
    eq_forwardPreAct_of_isIsolatedResponse ic htri (ic.isIsolatedResponse_eval htri Z)
  simp_rw [heq]; exact forwardPreAct.eq_1 ic Z i

/-- Zero-bias isolated controllers with $\varphi(0) = 0$ fix the origin $(0, 0, 0)$. -/
theorem zero_equilibrium {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw)
    (hub : ic.Nub = 0) (hvb : ic.Nvb = 0) (hφ : ic.φ 0 = 0) :
    ic.eval htri 0 = 0 ∧ ic.preAct htri 0 = 0 ∧ ic.postAct htri 0 = 0 := by
  have hresp : IsIsolatedResponse ic 0 0 0 0 :=
    ⟨by simp [hub], by simp [hvb], (multidimAct_zero_of_map_zero hφ nφ).symm⟩
  simpa only [eq_comm (a := (0 : Fin nᵤ → ℝ)), eq_comm (a := (0 : Fin nφ → ℝ))] using
    (ic.isIsolatedResponse_iff htri).mp hresp

/-- Global Lipschitz continuity of `ic.eval htri` on `Fin n₀ → ℝ`. -/
theorem exists_lipschitzWith_eval {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) {Kφ : NNReal} (hφ : LipschitzWith Kφ ic.φ) :
    ∃ K : NNReal, LipschitzWith K (ic.eval htri) := by
  have hsum_lip : ∀ {m : ℕ} (f : Fin m → (Fin n₀ → ℝ) → ℝ) (Kf : Fin m → NNReal),
      (∀ j, LipschitzWith (Kf j) (f j)) →
        LipschitzWith (∑ j, Kf j) (fun Z ↦ ∑ j, f j Z) := by
    intro m; induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro f Kf hKf; simpa only [Fin.sum_univ_castSucc] using
        (ih (fun j ↦ f j.castSucc) (fun j ↦ Kf j.castSucc) fun j ↦ hKf j.castSucc).add
          (hKf (Fin.last m))
  obtain ⟨Kvz, hvz⟩ := exists_lipschitzWith_affine ic.Nvz ic.Nvb
  have hcoord : ∀ i : Fin nφ, ∃ Ki : NNReal, LipschitzWith Ki (fun Z ↦ ic.preAct htri Z i) := by
    intro i
    induction hlt : i.1 using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      choose Ksub hKsub using fun j : Fin i.1 ↦ ih j.1 (hlt ▸ j.2) ⟨j.1, j.2.trans i.2⟩ rfl
      have hbase : LipschitzWith (1 * Kvz) (fun Z ↦ (ic.Nvz *ᵥ Z) i + ic.Nvb i) :=
        (LipschitzWith.eval i).comp hvz
      have hterm : ∀ j : Fin i.1,
          let j' : Fin nφ := ⟨j.1, j.2.trans i.2⟩
          LipschitzWith (‖ic.Nvw i j'‖₊ * (Kφ * Ksub j))
            (fun Z ↦ ic.Nvw i j' * ic.φ (ic.preAct htri Z j')) :=
        fun j ↦ (lipschitzWith_smul (ic.Nvw i ⟨j.1, j.2.trans i.2⟩)).comp (hφ.comp (hKsub j))
      refine ⟨1 * Kvz + ∑ j : Fin i.1, ‖ic.Nvw i ⟨j.1, j.2.trans i.2⟩‖₊ * (Kφ * Ksub j), ?_⟩
      have htot := hbase.add (hsum_lip _ _ hterm)
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have heq : ∀ Z, ic.preAct htri Z i = ((ic.Nvz *ᵥ Z) i + ic.Nvb i) +
          ∑ j : Fin i.1, ic.Nvw i ⟨j.1, j.2.trans i.2⟩ *
            ic.φ (ic.preAct htri Z ⟨j.1, j.2.trans i.2⟩) := fun Z ↦ by
        rw [ic.preAct_apply_eq_sum_lt htri Z i]; ring
      rw [heq x, heq y]; exact htot.dist_le_mul x y
  choose Kpre hKpre using hcoord
  have hpre : LipschitzWith (Finset.univ.sup Kpre) (ic.preAct htri) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (by positivity)).mpr fun i ↦
      ((hKpre i).dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup (f := Kpre) (Finset.mem_univ i)) dist_nonneg)
  have hpost : LipschitzWith (Kφ * Finset.univ.sup Kpre) (ic.postAct htri) := by
    simpa only [Function.comp_def, (ic.postAct_eq_multidimAct htri _).symm] using
      (lipschitzWith_multidimAct hφ nφ).comp hpre
  obtain ⟨Kuz, huz⟩ := exists_lipschitzWith_affine ic.Nuz ic.Nub
  obtain ⟨Kuw, huw⟩ := exists_lipschitzWith_affine ic.Nuw (0 : Fin nᵤ → ℝ)
  have huw' : LipschitzWith (Kuw * (Kφ * Finset.univ.sup Kpre))
      (fun Z ↦ ic.Nuw *ᵥ ic.postAct htri Z) := by
    simpa only [Function.comp_def, add_zero] using huw.comp hpost
  have htot := huz.add huw'
  refine ⟨Kuz + Kuw * (Kφ * Finset.univ.sup Kpre), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have heval : ∀ Z, ic.eval htri Z = (ic.Nuz *ᵥ Z + ic.Nub) + ic.Nuw *ᵥ ic.postAct htri Z :=
    fun Z ↦ funext fun r ↦ by rw [ic.eval_eq htri Z]; simp only [Pi.add_apply]; ring
  rw [heval x, heval y]; exact htot.dist_le_mul x y

/-- Global Lipschitz continuity of `ic.eval htri` on `EuclideanSpace ℝ (Fin n₀)`. -/
theorem exists_lipschitzWith_eval_euclidean {n₀ nᵤ nφ : ℕ} (ic : IsolatedController n₀ nᵤ nφ)
    (htri : IsStrictLowerTriangular ic.Nvw) {Kφ : NNReal} (hφ : LipschitzWith Kφ ic.φ) :
    ∃ K : NNReal, LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n₀) ↦ ic.eval htri x.ofLp) := by
  obtain ⟨K, hK⟩ := ic.exists_lipschitzWith_eval htri hφ
  exact ⟨K * 1, hK.comp (PiLp.lipschitzWith_ofLp 2 fun _ : Fin n₀ ↦ ℝ)⟩

end IsolatedController

/-! ### Lifting `FeedforwardController` to `IsolatedController` and Canonical `NeuralNetwork.ANN` -/

namespace FeedforwardController
variable {n₀ nᵤ ℓ : ℕ} (nn : FeedforwardController n₀ nᵤ ℓ)

private def toANNChainAux :
    ∀ (m j : ℕ) (hm : j + m = ℓ), NeuralNetwork.ANNChain (nn.layerWidth ⟨j, by omega⟩) nᵤ
  | 0, j, hm =>
    let hj : Fin.last ℓ = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
    let hdim : Fin.cases n₀ nn.hiddenWidth (Fin.last ℓ) = nn.layerWidth ⟨j, by omega⟩ := by
      rw [hj]
    NeuralNetwork.ANNChain.single
      ((NeuralNetwork.AffineLayer.mk nn.WOut nn.bOut).cast hdim rfl)
  | m + 1, j, hm =>
    let k : Fin ℓ := ⟨j, by omega⟩
    have hk_in : nn.layerWidth k.castSucc = nn.layerWidth ⟨j, by omega⟩ := rfl
    have hk_out : nn.hiddenWidth k = nn.layerWidth ⟨j + 1, by omega⟩ := by
      have hsucc : k.succ = ⟨j + 1, by omega⟩ := Fin.ext rfl
      rw [← hsucc]; simp [layerWidth]
    let head := (NeuralNetwork.AffineLayer.mk (nn.W k) (nn.b k)).cast hk_in hk_out
    NeuralNetwork.ANNChain.cons head (toANNChainAux m (j + 1) (by omega))

private lemma layerWidth_zero : nn.layerWidth ⟨0, Nat.zero_lt_succ ℓ⟩ = n₀ := by simp [layerWidth]

/-- Canonical `NeuralNetwork.ANNChain` realization of `nn`. -/
def toANNChain : NeuralNetwork.ANNChain n₀ nᵤ :=
  (nn.toANNChainAux ℓ 0 (Nat.zero_add ℓ)).cast nn.layerWidth_zero rfl

/-- Canonical `NeuralNetwork.ANN` associated to `nn`. -/
@[expose] def toANN : NeuralNetwork.ANN := ⟨n₀, nᵤ, nn.toANNChain⟩

@[simp, grind =] theorem toANN_inDim : nn.toANN.inDim = n₀ := rfl
@[simp, grind =] theorem toANN_outDim : nn.toANN.outDim = nᵤ := rfl

private theorem toANNChainAux_length :
    ∀ (m j : ℕ) (hm : j + m = ℓ), (nn.toANNChainAux m j hm).length = m + 1
  | 0, _, _ => rfl
  | m + 1, j, hm => by
    dsimp only [toANNChainAux]
    rw [NeuralNetwork.ANNChain.length_cons, toANNChainAux_length m (j + 1) (by omega)]

@[simp, grind =] theorem toANN_length : nn.toANN.length = ℓ + 1 := by
  dsimp only [toANN, toANNChain]
  rw [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cast, toANNChainAux_length]

private lemma layerOut_cast_eq {j₁ j₂ : Fin (ℓ + 1)} (hj : j₁ = j₂)
    (hw : nn.layerWidth j₁ = nn.layerWidth j₂) (Z : Fin n₀ → ℝ) (c : Fin (nn.layerWidth j₁)) :
    nn.layerOut Z j₁ c = nn.layerOut Z j₂ (Fin.cast hw c) := by subst hj; rfl

private lemma toANNChainAux_realize (Z : Fin n₀ → ℝ) :
    ∀ (m j : ℕ) (hm : j + m = ℓ),
      (nn.toANNChainAux m j hm).realize nn.φ (nn.layerOut Z ⟨j, by omega⟩) = nn.eval Z
  | 0, j, hm => by
    have hj : Fin.last ℓ = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
    have hdim : Fin.cases n₀ nn.hiddenWidth (Fin.last ℓ) = nn.layerWidth ⟨j, by omega⟩ := by
      rw [hj]
    simp only [toANNChainAux, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_cast, NeuralNetwork.castVec_rfl]
    rw [eval_def]
    ext r
    simp only [NeuralNetwork.AffineLayer.eval_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [NeuralNetwork.castVec_apply, ← nn.layerOut_cast_eq hj hdim Z c]
  | m + 1, j, hm => by
    let k : Fin ℓ := ⟨j, by omega⟩
    have hk_in : nn.layerWidth k.castSucc = nn.layerWidth ⟨j, by omega⟩ := rfl
    have hsucc : k.succ = ⟨j + 1, by omega⟩ := Fin.ext rfl
    have hk_out : nn.hiddenWidth k = nn.layerWidth ⟨j + 1, by omega⟩ := by
      rw [← hsucc]; simp [layerWidth]
    have hk_out_succ : nn.layerWidth k.succ = nn.layerWidth ⟨j + 1, by omega⟩ :=
      congrArg nn.layerWidth hsucc
    dsimp only [toANNChainAux]
    rw [NeuralNetwork.ANNChain.realize_cons]
    have hcast_eq :
        NeuralNetwork.multidimAct nn.φ
          (((NeuralNetwork.AffineLayer.mk (nn.W k) (nn.b k)).cast hk_in hk_out).eval
            (nn.layerOut Z ⟨j, by omega⟩)) =
        nn.layerOut Z ⟨j + 1, by omega⟩ := by
      have hk_cast : k.castSucc = ⟨j, by omega⟩ := Fin.ext rfl
      rw [NeuralNetwork.AffineLayer.eval_cast]
      ext c
      simp only [NeuralNetwork.multidimAct_apply, NeuralNetwork.castVec_apply,
        NeuralNetwork.AffineLayer.eval_apply]
      have hrhs : nn.layerOut Z ⟨j + 1, by omega⟩ c =
          nn.φ ((nn.W k *ᵥ nn.layerOut Z k.castSucc + nn.b k) (Fin.cast hk_out.symm c)) := by
        rw [nn.layerOut_cast_eq hsucc.symm hk_out_succ.symm Z c]
        rw [congrFun (nn.layerOut_succ Z k) (Fin.cast hk_out_succ.symm c)]
        exact NeuralNetwork.multidimAct_apply _ _ (Fin.cast hk_out.symm c)
      have hvec : NeuralNetwork.castVec hk_in (nn.layerOut Z ⟨j, by omega⟩) =
          nn.layerOut Z k.castSucc := by
        ext i
        rw [NeuralNetwork.castVec_apply]
        exact nn.layerOut_cast_eq hk_cast.symm hk_in.symm Z i
      rw [hrhs, hvec]; rfl
    rw [hcast_eq]
    exact toANNChainAux_realize Z m (j + 1) (by omega)

/-- Exact realization agreement between `nn.toANN : NeuralNetwork.ANN` and `nn.eval`. -/
@[simp, grind =] theorem toANN_realize (Z : Fin n₀ → ℝ) :
    nn.toANN.realize nn.φ Z = nn.eval Z := by
  have h0 : (0 : Fin (ℓ + 1)) = ⟨0, by omega⟩ := Fin.ext rfl
  have hw0 : n₀ = nn.layerWidth ⟨0, by omega⟩ := by simp [layerWidth]
  have hw0' : nn.layerWidth ⟨0, by omega⟩ = nn.layerWidth 0 := congrArg nn.layerWidth h0.symm
  dsimp only [toANN, toANNChain]
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cast,
    NeuralNetwork.castVec_rfl]
  have hcast : NeuralNetwork.castVec hw0.symm Z = nn.layerOut Z ⟨0, by omega⟩ := by
    ext c
    rw [NeuralNetwork.castVec_apply, nn.layerOut_cast_eq h0.symm hw0' Z c]
    rw [congrFun (nn.layerOut_zero Z) (Fin.cast hw0' c)]
    congr 1
  change (nn.toANNChainAux ℓ 0 (Nat.zero_add ℓ)).realize nn.φ
    (NeuralNetwork.castVec hw0.symm Z) = nn.eval Z
  rw [hcast]
  exact nn.toANNChainAux_realize Z ℓ 0 (Nat.zero_add ℓ)

/-- Scalar realization agreement on `EuclideanSpace ℝ (Fin n₀)` for $n_u = 1$. -/
theorem toANN_realizeEuclidScalar (nn₁ : FeedforwardController n₀ 1 ℓ)
    (x : EuclideanSpace ℝ (Fin n₀)) :
    nn₁.toANN.realizeEuclidScalar nn₁.φ rfl rfl x = nn₁.evalScalar x.ofLp := by
  have h1 : nn₁.toANN.realizeEuclidScalar nn₁.φ rfl rfl x =
      nn₁.toANN.realizeEuclidScalar nn₁.φ (toANN_inDim nn₁) (toANN_outDim nn₁) x := rfl
  rw [h1, NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_apply]
  have harg : NeuralNetwork.castVec (toANN_inDim nn₁) x.ofLp = x.ofLp := rfl
  rw [harg, toANN_realize, evalScalar_def]; rfl

/-- Stacked pre-activation signal $\nu_\phi(Z) \in \mathbb{R}^{n_\phi}$ across hidden layers. -/
def stackedPreAct (Z : Fin n₀ → ℝ) : Fin nn.totalNeurons → ℝ := fun idx ↦
  let p := finSigmaFinEquiv.symm idx
  (nn.W p.1 *ᵥ nn.layerOut Z p.1.castSucc + nn.b p.1) p.2
theorem stackedPreAct_def (Z : Fin n₀ → ℝ) : nn.stackedPreAct Z = fun idx ↦
    let p := finSigmaFinEquiv.symm idx
    (nn.W p.1 *ᵥ nn.layerOut Z p.1.castSucc + nn.b p.1) p.2 := by rfl
@[simp, grind =] theorem stackedPreAct_apply (Z : Fin n₀ → ℝ) (idx : Fin nn.totalNeurons) :
    nn.stackedPreAct Z idx =
      (nn.W (finSigmaFinEquiv.symm idx).1 *ᵥ
        nn.layerOut Z (finSigmaFinEquiv.symm idx).1.castSucc +
        nn.b (finSigmaFinEquiv.symm idx).1) (finSigmaFinEquiv.symm idx).2 := by rfl

/-- Stacked post-activation signal $\omega_\phi(Z) \in \mathbb{R}^{n_\phi}$ across layers. -/
def stackedPostAct (Z : Fin n₀ → ℝ) : Fin nn.totalNeurons → ℝ := fun idx ↦
  let p := finSigmaFinEquiv.symm idx; nn.layerOut Z p.1.succ p.2
theorem stackedPostAct_def (Z : Fin n₀ → ℝ) : nn.stackedPostAct Z = fun idx ↦
    let p := finSigmaFinEquiv.symm idx; nn.layerOut Z p.1.succ p.2 := by rfl
@[simp, grind =] theorem stackedPostAct_eq_multidimAct (Z : Fin n₀ → ℝ) :
    nn.stackedPostAct Z = NeuralNetwork.multidimAct nn.φ (nn.stackedPreAct Z) := by
  ext idx; simp [stackedPostAct_def]

/-- Canonical isolated controller $\mathcal{N}$ associated to `nn`. -/
def toIsolated : IsolatedController n₀ nᵤ nn.totalNeurons where
  Nuz := Matrix.of fun r c ↦
    if h0 : Fin.last ℓ = 0 then nn.WOut r (Fin.cast (by rw [h0]; rfl) c) else 0
  Nuw := Matrix.of fun r col ↦
    let p := finSigmaFinEquiv.symm col
    if hp : p.1.succ = Fin.last ℓ then nn.WOut r (Fin.cast (by rw [← hp]; rfl) p.2) else 0
  Nub := nn.bOut
  Nvz := Matrix.of fun row c ↦
    let p := finSigmaFinEquiv.symm row
    if hp : p.1.castSucc = 0 then nn.W p.1 p.2 (Fin.cast (by rw [hp]; rfl) c) else 0
  Nvw := Matrix.of fun row col ↦
    let p := finSigmaFinEquiv.symm row; let q := finSigmaFinEquiv.symm col
    if hpq : p.1.castSucc = q.1.succ then nn.W p.1 p.2 (Fin.cast (by rw [hpq]; rfl) q.2) else 0
  Nvb := fun row ↦ (nn.b (finSigmaFinEquiv.symm row).1) (finSigmaFinEquiv.symm row).2
  φ := nn.φ
theorem toIsolated_Nuz : nn.toIsolated.Nuz = Matrix.of fun r c ↦
    if h0 : Fin.last ℓ = 0 then nn.WOut r (Fin.cast (by rw [h0]; rfl) c) else 0 := by rfl
@[simp, grind =] theorem toIsolated_Nuz_apply (r : Fin nᵤ) (c : Fin n₀) :
    nn.toIsolated.Nuz r c =
      if h0 : Fin.last ℓ = 0 then nn.WOut r (Fin.cast (by rw [h0]; rfl) c) else 0 := by rfl
theorem toIsolated_Nuw : nn.toIsolated.Nuw = Matrix.of fun r col ↦
    let p := finSigmaFinEquiv.symm col
    if hp : p.1.succ = Fin.last ℓ then nn.WOut r (Fin.cast (by rw [← hp]; rfl) p.2)
    else 0 := by rfl
@[simp, grind =] theorem toIsolated_Nuw_apply (r : Fin nᵤ) (col : Fin nn.totalNeurons) :
    nn.toIsolated.Nuw r col =
      let p := finSigmaFinEquiv.symm col
      if hp : p.1.succ = Fin.last ℓ then nn.WOut r (Fin.cast (by rw [← hp]; rfl) p.2)
      else 0 := by rfl
@[simp, grind =] theorem toIsolated_Nub : nn.toIsolated.Nub = nn.bOut := by rfl
theorem toIsolated_Nvz : nn.toIsolated.Nvz = Matrix.of fun row c ↦
    let p := finSigmaFinEquiv.symm row
    if hp : p.1.castSucc = 0 then nn.W p.1 p.2 (Fin.cast (by rw [hp]; rfl) c) else 0 := by rfl
@[simp, grind =] theorem toIsolated_Nvz_apply (row : Fin nn.totalNeurons) (c : Fin n₀) :
    nn.toIsolated.Nvz row c =
      let p := finSigmaFinEquiv.symm row
      if hp : p.1.castSucc = 0 then nn.W p.1 p.2 (Fin.cast (by rw [hp]; rfl) c) else 0 := by rfl
theorem toIsolated_Nvw : nn.toIsolated.Nvw = Matrix.of fun row col ↦
    let p := finSigmaFinEquiv.symm row; let q := finSigmaFinEquiv.symm col
    if hpq : p.1.castSucc = q.1.succ then nn.W p.1 p.2 (Fin.cast (by rw [hpq]; rfl) q.2)
    else 0 := by rfl
@[simp, grind =] theorem toIsolated_Nvw_apply (row col : Fin nn.totalNeurons) :
    nn.toIsolated.Nvw row col =
      let p := finSigmaFinEquiv.symm row; let q := finSigmaFinEquiv.symm col
      if hpq : p.1.castSucc = q.1.succ then nn.W p.1 p.2 (Fin.cast (by rw [hpq]; rfl) q.2)
      else 0 := by rfl
theorem toIsolated_Nvb : nn.toIsolated.Nvb =
    fun row ↦ (nn.b (finSigmaFinEquiv.symm row).1) (finSigmaFinEquiv.symm row).2 := by rfl
@[simp, grind =] theorem toIsolated_Nvb_apply (row : Fin nn.totalNeurons) :
    nn.toIsolated.Nvb row =
      (nn.b (finSigmaFinEquiv.symm row).1) (finSigmaFinEquiv.symm row).2 := by rfl
@[simp, grind =] theorem toIsolated_φ : nn.toIsolated.φ = nn.φ := by rfl

/-- When $\ell > 0$, the direct feedthrough block $N_{uz}$ of `nn.toIsolated` vanishes. -/
theorem toIsolated_Nuz_eq_zero_of_pos (hℓ : 0 < ℓ) : nn.toIsolated.Nuz = 0 := by
  ext r c
  have hne : Fin.last ℓ ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv; omega
  simp [hne]

/-- Zero hidden and output biases in `nn` yield `Nub = 0` and `Nvb = 0` in `nn.toIsolated`. -/
theorem toIsolated_zero_biases (hb : ∀ i, nn.b i = 0) (hbOut : nn.bOut = 0) :
    nn.toIsolated.Nub = 0 ∧ nn.toIsolated.Nvb = 0 := by
  exact ⟨by rw [toIsolated_Nub, hbOut], funext fun _ ↦ by simp [hb]⟩

/-- The hidden interconnection matrix $N_{\nu\omega}$ of `nn.toIsolated` is strictly lower
triangular. -/
theorem isStrictLowerTriangular_toIsolated : IsStrictLowerTriangular nn.toIsolated.Nvw := by
  intro row col hle; simp only [toIsolated_Nvw_apply]
  split_ifs with hpq
  · exfalso
    let e : (i : Fin ℓ) × Fin (nn.hiddenWidth i) ≃ Fin nn.totalNeurons := finSigmaFinEquiv
    let p := finSigmaFinEquiv.symm row; let q := finSigmaFinEquiv.symm col
    have hpq_val : p.1.1 = q.1.1 + 1 := by
      have hv := congrArg Fin.val hpq; simp only [Fin.val_castSucc, Fin.val_succ] at hv; exact hv
    have hrow : (row : ℕ) = (∑ i : Fin p.1.1, nn.hiddenWidth (Fin.castLE p.1.2.le i)) + p.2.1 :=
      (congrArg Fin.val (e.apply_symm_apply row)).symm.trans (finSigmaFinEquiv_apply p)
    have hcol : (col : ℕ) = (∑ i : Fin q.1.1, nn.hiddenWidth (Fin.castLE q.1.2.le i)) + q.2.1 :=
      (congrArg Fin.val (e.apply_symm_apply col)).symm.trans (finSigmaFinEquiv_apply q)
    have hsum_ge :
        (∑ i : Fin q.1.1, nn.hiddenWidth (Fin.castLE q.1.2.le i)) + nn.hiddenWidth q.1 ≤
          ∑ i : Fin p.1.1, nn.hiddenWidth (Fin.castLE p.1.2.le i) := by
      have hsplit : ∑ i : Fin p.1.1, nn.hiddenWidth (Fin.castLE p.1.2.le i) =
          ∑ i : Fin (q.1.1 + 1), nn.hiddenWidth (Fin.castLE (by omega) i) :=
        Finset.sum_bij (fun i _ ↦ Fin.cast hpq_val i) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨Fin.cast hpq_val.symm j, Finset.mem_univ _, by ext; simp⟩)
          fun _ _ ↦ by congr 1
      rw [hsplit, Fin.sum_univ_castSucc]
      have hlast : Fin.castLE (by omega : q.1.1 + 1 ≤ ℓ) (Fin.last q.1.1) = q.1 := by ext; simp
      have hinit : (∑ i : Fin q.1.1,
          nn.hiddenWidth (Fin.castLE (by omega : q.1.1 + 1 ≤ ℓ) i.castSucc)) =
          ∑ i : Fin q.1.1, nn.hiddenWidth (Fin.castLE q.1.2.le i) :=
        Finset.sum_congr rfl fun _ _ ↦ by congr 1
      rw [hinit, hlast]
    have hq2 : q.2.1 < nn.hiddenWidth q.1 := q.2.2
    have hle_nat : (row : ℕ) ≤ (col : ℕ) := hle
    omega
  · rfl

/-- `(nn.eval Z, nn.stackedPreAct Z, nn.stackedPostAct Z)` satisfies `IsIsolatedResponse`. -/
theorem isIsolatedResponse_toIsolated_stacked (Z : Fin n₀ → ℝ) :
    IsIsolatedResponse nn.toIsolated Z
      (nn.eval Z) (nn.stackedPreAct Z) (nn.stackedPostAct Z) := by
  let e : (i : Fin ℓ) × Fin (nn.hiddenWidth i) ≃ Fin nn.totalNeurons := finSigmaFinEquiv
  have he_symm : ∀ x, finSigmaFinEquiv.symm (e x) = x := fun x ↦ e.symm_apply_apply x
  refine ⟨?_, ?_, nn.stackedPostAct_eq_multidimAct Z⟩
  · ext r; simp only [eval_apply, Pi.add_apply, toIsolated_Nub]; congr 1
    rcases Fin.eq_zero_or_eq_succ (Fin.last ℓ) with h0 | ⟨k, hk⟩
    · have hℓ0 : ℓ = 0 := by simpa using congrArg Fin.val h0
      have hNuw : (nn.toIsolated.Nuw *ᵥ nn.stackedPostAct Z) r = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun col _ ↦
          absurd (finSigmaFinEquiv.symm col).1.2 (by omega)
      have hNuz : (nn.toIsolated.Nuz *ᵥ Z) r = (nn.WOut *ᵥ nn.layerOut Z (Fin.last ℓ)) r := by
        subst hℓ0
        have hl0 : nn.layerOut Z (Fin.last 0) = Z := layerOut_zero nn Z
        rw [hl0]; simp [Matrix.mulVec, dotProduct]; rfl
      rw [hNuw, add_zero, hNuz]
    · have hne0 : Fin.last ℓ ≠ 0 := by rw [hk]; exact Fin.succ_ne_zero k
      have hNuz : (nn.toIsolated.Nuz *ᵥ Z) r = 0 := by simp [Matrix.mulVec, dotProduct, hne0]
      have hNuw : (nn.toIsolated.Nuw *ᵥ nn.stackedPostAct Z) r =
          (nn.WOut *ᵥ nn.layerOut Z (Fin.last ℓ)) r := by
        change (∑ col : Fin nn.totalNeurons,
            nn.toIsolated.Nuw r col * nn.stackedPostAct Z col) =
          ∑ c, nn.WOut r c * nn.layerOut Z (Fin.last ℓ) c
        rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
        · have hw : nn.hiddenWidth k = Fin.cases n₀ nn.hiddenWidth (Fin.last ℓ) := by
            rw [hk, Fin.cases_succ]
          refine Fintype.sum_equiv (finCongr hw) _ _ fun c ↦ ?_
          have hpair : finSigmaFinEquiv.symm (e ⟨k, c⟩) = ⟨k, c⟩ := he_symm ⟨k, c⟩
          have hp1 : (finSigmaFinEquiv.symm (e ⟨k, c⟩)).1.succ = Fin.last ℓ := by rw [hpair, hk]
          simp only [toIsolated_Nuw_apply, stackedPostAct_def, finCongr_apply]
          rw [dite_eq_left_of_eq_true (eq_true hp1)]
          refine congrArg₂ (· * ·) (congrArg (nn.WOut r) (Fin.ext ?_)) ?_
          · exact congrArg (fun x : (i : Fin ℓ) × Fin (nn.hiddenWidth i) ↦ x.2.1) hpair
          · rw [hpair]; exact nn.layerOut_cast_eq hk.symm hw Z c
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hne : k'.succ ≠ Fin.last ℓ := by rw [hk]; exact fun h ↦ hk' (Fin.succ_inj.mp h)
          simp only [toIsolated_Nuw_apply, he_symm]
          rw [dite_eq_right_of_eq_false (eq_false hne), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ k) h
      rw [hNuz, zero_add, hNuw]
  · ext row; simp only [stackedPreAct_apply, Pi.add_apply, toIsolated_Nvb_apply]
    let p := finSigmaFinEquiv.symm row
    change (nn.W p.1 *ᵥ nn.layerOut Z p.1.castSucc) p.2 + nn.b p.1 p.2 =
      (nn.toIsolated.Nvz *ᵥ Z) row + (nn.toIsolated.Nvw *ᵥ nn.stackedPostAct Z) row + nn.b p.1 p.2
    congr 1
    rcases Fin.eq_zero_or_eq_succ p.1.castSucc with hp0 | ⟨k, hk⟩
    · have hNvw : (nn.toIsolated.Nvw *ᵥ nn.stackedPostAct Z) row = 0 := by
        change ∑ col : Fin nn.totalNeurons,
          nn.toIsolated.Nvw row col * nn.stackedPostAct Z col = 0
        refine Finset.sum_eq_zero fun col _ ↦ ?_
        have hne : (finSigmaFinEquiv.symm row).1.castSucc ≠
            (finSigmaFinEquiv.symm col).1.succ := by
          rw [hp0]; exact (Fin.succ_ne_zero _).symm
        simp only [toIsolated_Nvw_apply]
        rw [dite_eq_right_of_eq_false (eq_false hne), zero_mul]
      have hNvz : (nn.toIsolated.Nvz *ᵥ Z) row =
          (nn.W p.1 *ᵥ nn.layerOut Z p.1.castSucc) p.2 := by
        change (∑ c : Fin n₀, nn.toIsolated.Nvz row c * Z c) =
          ∑ c, nn.W p.1 p.2 c * nn.layerOut Z p.1.castSucc c
        have hw0 : n₀ = Fin.cases n₀ nn.hiddenWidth p.1.castSucc := by rw [hp0]; rfl
        refine Fintype.sum_equiv (finCongr hw0) _ _ fun c ↦ ?_
        have hp0' : (finSigmaFinEquiv.symm row).1.castSucc = 0 := hp0
        simp only [toIsolated_Nvz_apply, finCongr_apply]
        rw [dite_eq_left_of_eq_true (eq_true hp0')]; congr 1
        exact (congrFun (layerOut_zero nn Z) c).symm.trans (nn.layerOut_cast_eq hp0.symm hw0 Z c)
      rw [hNvw, add_zero, hNvz]
    · have hp_ne0 : (finSigmaFinEquiv.symm row).1.castSucc ≠ 0 := by
        rw [hk]; exact Fin.succ_ne_zero k
      have hNvz : (nn.toIsolated.Nvz *ᵥ Z) row = 0 := by
        change ∑ c : Fin n₀, nn.toIsolated.Nvz row c * Z c = 0
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [toIsolated_Nvz_apply]
        rw [dite_eq_right_of_eq_false (eq_false hp_ne0), zero_mul]
      have hNvw : (nn.toIsolated.Nvw *ᵥ nn.stackedPostAct Z) row =
          (nn.W p.1 *ᵥ nn.layerOut Z p.1.castSucc) p.2 := by
        change (∑ col : Fin nn.totalNeurons,
            nn.toIsolated.Nvw row col * nn.stackedPostAct Z col) =
          ∑ c, nn.W p.1 p.2 c * nn.layerOut Z p.1.castSucc c
        rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
        · have hwk : nn.hiddenWidth k = Fin.cases n₀ nn.hiddenWidth p.1.castSucc := by
            rw [hk, Fin.cases_succ]
          refine Fintype.sum_equiv (finCongr hwk) _ _ fun c ↦ ?_
          have hpair : finSigmaFinEquiv.symm (e ⟨k, c⟩) = ⟨k, c⟩ := he_symm ⟨k, c⟩
          have hk' : (finSigmaFinEquiv.symm row).1.castSucc =
              (finSigmaFinEquiv.symm (e ⟨k, c⟩)).1.succ := by rw [hpair, hk]
          simp only [toIsolated_Nvw_apply, stackedPostAct_def, finCongr_apply]
          rw [dite_eq_left_of_eq_true (eq_true hk')]
          refine congrArg₂ (· * ·) (congrArg (nn.W p.1 p.2) (Fin.ext ?_)) ?_
          · exact congrArg (fun x : (i : Fin ℓ) × Fin (nn.hiddenWidth i) ↦ x.2.1) hpair
          · rw [hpair]; exact nn.layerOut_cast_eq hk.symm hwk Z c
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hne : (finSigmaFinEquiv.symm row).1.castSucc ≠ k'.succ := by
            rw [hk]; exact fun h ↦ hk' (Fin.succ_inj.mp h).symm
          simp only [toIsolated_Nvw_apply, he_symm]
          rw [dite_eq_right_of_eq_false (eq_false hne), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ k) h
      rw [hNvz, zero_add, hNvw]

/-- Equivalence between `IsIsolatedResponse nn.toIsolated` and recursive feedforward signals. -/
theorem isIsolatedResponse_toIsolated_iff {Z : Fin n₀ → ℝ} {u : Fin nᵤ → ℝ}
    {ν ω : Fin nn.totalNeurons → ℝ} :
    IsIsolatedResponse nn.toIsolated Z u ν ω ↔
      u = nn.eval Z ∧ ν = nn.stackedPreAct Z ∧ ω = nn.stackedPostAct Z := by
  have h1 := nn.toIsolated.isIsolatedResponse_iff nn.isStrictLowerTriangular_toIsolated
    (Z := Z) (u := u) (ν := ν) (ω := ω)
  have h2 := (nn.toIsolated.isIsolatedResponse_iff nn.isStrictLowerTriangular_toIsolated).mp
    (nn.isIsolatedResponse_toIsolated_stacked Z)
  rw [h1, ← h2.1, ← h2.2.1, ← h2.2.2]

@[simp, grind =] theorem toIsolated_eval_eq (Z : Fin n₀ → ℝ) :
    nn.toIsolated.eval nn.isStrictLowerTriangular_toIsolated Z = nn.eval Z :=
  ((nn.toIsolated.isIsolatedResponse_iff nn.isStrictLowerTriangular_toIsolated).mp
    (nn.isIsolatedResponse_toIsolated_stacked Z)).1.symm

@[simp, grind =] theorem toIsolated_preAct_eq (Z : Fin n₀ → ℝ) :
    nn.toIsolated.preAct nn.isStrictLowerTriangular_toIsolated Z = nn.stackedPreAct Z :=
  ((nn.toIsolated.isIsolatedResponse_iff nn.isStrictLowerTriangular_toIsolated).mp
    (nn.isIsolatedResponse_toIsolated_stacked Z)).2.1.symm

/-- The isolated post-activation vector of `nn.toIsolated` coincides with `nn.stackedPostAct`. -/
@[grind =] theorem toIsolated_postAct_eq (Z : Fin n₀ → ℝ) :
    nn.toIsolated.postAct nn.isStrictLowerTriangular_toIsolated Z = nn.stackedPostAct Z :=
  ((nn.toIsolated.isIsolatedResponse_iff nn.isStrictLowerTriangular_toIsolated).mp
    (nn.isIsolatedResponse_toIsolated_stacked Z)).2.2.symm

end FeedforwardController

end Papers.arxiv_2511_11997
