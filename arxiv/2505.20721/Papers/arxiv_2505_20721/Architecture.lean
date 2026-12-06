module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijun Ye, Chen-Song Zhang, Wansheng Wang,
   "Recurrent Neural Operators: Stable Long-Term PDE Prediction", arXiv:2505.20721 (v1),
   https://arxiv.org/abs/2505.20721v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Deep Neural Operator, FNO, and Multigrid Neural Operator Architectures

This module formalizes the evolution problem formulation, the deep neural operator architecture with
learnable affine bias parameterization, the Fourier Neural Operator (FNO) spectral layer, and the
Multigrid Neural Operator (MgNO) V-cycle hierarchy from `arXiv:2505.20721v1`:

1. **General evolution equation (`EvolutionProblem`, `IsEvolutionSolution`)**: Banach-space
   initial-boundary value problem $\partial_t u = \mathcal{D}(u, f_1)$, $u(0) = f_2$,
   $\mathcal{B}u(t) = f_3(t)$.
2. **Deep neural operator architecture (`DeepNeuralOperator`, `affineBias`)**: $L$-hidden-layer
   operator $\mathcal{G}_\theta(f) = \mathcal{Q} g^L$ with $g^0 = f$,
   $g^l = \sigma(\mathcal{K}^l g^{l-1} + b^l)$, and affine bias
   $b^l_i = \sum_{j=1}^n \alpha_{ij}^l g^{l-1}_j + \beta_i^l$.
3. **Fourier Neural Operator (`FNOLayer`)**: spectral linear operator
   $[\mathcal{K}^l g]_i = \mathcal{F}^{-1}(\sum_{j=1}^n \gamma_{ij}^l \mathcal{F}(g_j))$ on 2D
   periodic grids using `Matrix.unitaryDFT2D`, with mode-truncation mask, spectral diagonalization,
   and Plancherel $L^2$ norm bound.
4. **Multigrid Neural Operator (`MultigridHierarchy`, `conv2DGrid`, `stridedRestrict2D`,
   `transposedProlong2D`)**: residual correction iterations $\mathcal{I}_\kappa^{(a)}$, restriction
   $\mathcal{R}_a^b$, prolongation $\mathcal{P}_b^a$, multi-level V-cycle $\mathcal{K}^l$, and
   concrete 2D grid convolution, stride-2 restriction, and stride-2 transposed prolongation maps.

## Main declarations

- `Papers.arxiv_2505_20721.EvolutionProblem`,
  `Papers.arxiv_2505_20721.IsEvolutionSolution`.
- `Papers.arxiv_2505_20721.DeepNeuralOperator`,
  `Papers.arxiv_2505_20721.DeepNeuralOperator.channelAct`,
  `Papers.arxiv_2505_20721.DeepNeuralOperator.hiddenState`,
  `Papers.arxiv_2505_20721.DeepNeuralOperator.eval`,
  `Papers.arxiv_2505_20721.affineBias`.
- `Papers.arxiv_2505_20721.FNOLayer`, `Papers.arxiv_2505_20721.FNOLayer.eval`,
  `Papers.arxiv_2505_20721.FNOLayer.unitaryDFT2D_mulVec_eval`,
  `Papers.arxiv_2505_20721.FNOLayer.norm_sq_eval_le`.
- `Papers.arxiv_2505_20721.residualCorrectionStep`,
  `Papers.arxiv_2505_20721.residualCorrection`,
  `Papers.arxiv_2505_20721.mgnoRestrict`,
  `Papers.arxiv_2505_20721.mgnoProlong`,
  `Papers.arxiv_2505_20721.MultigridLevelData`,
  `Papers.arxiv_2505_20721.MultigridHierarchy`,
  `Papers.arxiv_2505_20721.MultigridHierarchy.vCycleEval`,
  `Papers.arxiv_2505_20721.MultigridHierarchy.vCycleEval_add`,
  `Papers.arxiv_2505_20721.MultigridHierarchy.vCycleEval_smul`,
  `Papers.arxiv_2505_20721.conv2DGrid`,
  `Papers.arxiv_2505_20721.conv2DGridCLM`,
  `Papers.arxiv_2505_20721.stridedRestrict2D`,
  `Papers.arxiv_2505_20721.stridedRestrict2DCLM`,
  `Papers.arxiv_2505_20721.transposedProlong2D`,
  `Papers.arxiv_2505_20721.transposedProlong2DCLM`.

## Source correspondence

From `RNO.tex` (`arXiv:2505.20721v1`):

- Section 1, Eq. (1) (`RNO.tex:76-85`): `EvolutionProblem`, `IsEvolutionSolution`.
- Section 3.1, Eq. (2)–(3) (`RNO.tex:144-160`): `DeepNeuralOperator`,
  `DeepNeuralOperator.channelAct`, `DeepNeuralOperator.hiddenState`,
  `DeepNeuralOperator.eval`, `affineBias`.
- Appendix A.1 (`RNO.tex:401-406`): `FNOLayer`, `FNOLayer.eval`,
  `FNOLayer.unitaryDFT2D_mulVec_eval`, `FNOLayer.norm_sq_eval_le`.
- Appendix A.2 (`RNO.tex:408-458`): `residualCorrectionStep`, `residualCorrection`,
  `mgnoRestrict`, `mgnoProlong`, `MultigridLevelData`, `MultigridHierarchy`,
  `MultigridHierarchy.vCycleEval`, `conv2DGrid`, `stridedRestrict2D`, `transposedProlong2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_20721

open scoped BigOperators Matrix

/-! ### 1. Evolution Equation Formulation -/

section EvolutionEquation

/-- Abstract Banach-space evolution problem
$\partial_t u = \mathcal{D}(u, f_1)$, $u(0) = f_2$, $\mathcal{B}u(t) = f_3(t)$
on state space `U`, forcing/parameter space `F₁`, initial-state space `F₂`, boundary-data space
`F₃`, and codomain `D`. -/
structure EvolutionProblem (U F₁ F₂ F₃ D : Type*) where
  /-- Potentially nonlinear differential operator $\mathcal{D} : U \times F_1 \to D$. -/
  diffOp : U → F₁ → D
  /-- Boundary trace operator $\mathcal{B} : U \to F_3$. -/
  boundaryOp : U → F₃

/-- Exact time-continuous solution predicate for an `EvolutionProblem` with `D = U` and
`F₂ = U` over `t ∈ Set.Ici (0 : ℝ)`. -/
def IsEvolutionSolution {U F₁ F₃ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (prob : EvolutionProblem U F₁ U F₃ U) (f₁ : F₁) (f₂ : U) (f₃ : ℝ → F₃)
    (u : ℝ → U) : Prop :=
  (∀ t : ℝ, 0 ≤ t → HasDerivAt u (prob.diffOp (u t) f₁) t) ∧
    u 0 = f₂ ∧
    (∀ t : ℝ, 0 ≤ t → prob.boundaryOp (u t) = f₃ t)

/-- Characterization of `IsEvolutionSolution` across module boundaries. -/
lemma isEvolutionSolution_iff {U F₁ F₃ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (prob : EvolutionProblem U F₁ U F₃ U) (f₁ : F₁) (f₂ : U) (f₃ : ℝ → F₃)
    (u : ℝ → U) :
    IsEvolutionSolution prob f₁ f₂ f₃ u ↔
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (prob.diffOp (u t) f₁) t) ∧
        u 0 = f₂ ∧
        (∀ t : ℝ, 0 ≤ t → prob.boundaryOp (u t) = f₃ t) := by rfl

end EvolutionEquation

/-! ### 2. Deep Neural Operator Architecture and Affine Bias -/

section DeepNeuralOperatorArch

/-- Deep neural operator with `L + 1` hidden layers of uniform width `n`, mapping input Banach
space `F` to output Banach space `U`:
$g^0 = f$, $g^1 = \sigma(\mathcal{K}^1 f + b^1(f))$,
$g^{l+1} = \sigma(\mathcal{K}^{l+1} g^l + b^{l+1}(g^l))$ for $l = 1, \dots, L$, and
$\mathcal{G}_\theta(f) = \mathcal{Q} g^{L+1}$. -/
structure DeepNeuralOperator (F U : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (L n : ℕ) where
  /-- First-layer linear operator $\mathcal{K}^1 : F \to U^n$. -/
  firstLinear : F →L[ℝ] (Fin n → U)
  /-- Hidden-layer linear operators $\mathcal{K}^{l+2} : U^n \to U^n$ for `l : Fin L`. -/
  hiddenLinear : Fin L → ((Fin n → U) →L[ℝ] (Fin n → U))
  /-- First-layer bias map $b^1 : F \to U^n$. -/
  firstBias : F → (Fin n → U)
  /-- Hidden-layer bias maps $b^{l+2} : U^n \to U^n$ for `l : Fin L`. -/
  hiddenBias : Fin L → (Fin n → U) → (Fin n → U)
  /-- Channelwise nonlinear activation $\sigma : U \to U$. -/
  activation : U → U
  /-- Output readout operator $\mathcal{Q} : U^n \to U$. -/
  readout : (Fin n → U) →L[ℝ] U

variable {F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace DeepNeuralOperator

/-- Apply the channelwise nonlinear activation $\sigma$ across all `n` channels of `U^n`. -/
def channelAct {L n : ℕ} (G : DeepNeuralOperator F U L n) (v : Fin n → U) : Fin n → U :=
  fun i ↦ G.activation (v i)

@[simp, grind =]
lemma channelAct_apply {L n : ℕ} (G : DeepNeuralOperator F U L n) (v : Fin n → U) (i : Fin n) :
    G.channelAct v i = G.activation (v i) := by rfl

/-- Hidden state after `k` steps (`k ≤ L`), where `k = 0` gives $g^1$ and `k = L` gives
$g^{L+1}$. -/
def hiddenState {L n : ℕ} (G : DeepNeuralOperator F U L n) (f : F) :
    (k : ℕ) → k ≤ L → (Fin n → U)
  | 0, _ => G.channelAct (G.firstLinear f + G.firstBias f)
  | k + 1, hk =>
    let idx : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
    let prev := G.hiddenState f k (Nat.le_of_succ_le hk)
    G.channelAct (G.hiddenLinear idx prev + G.hiddenBias idx prev)

@[simp]
lemma hiddenState_zero {L n : ℕ} (G : DeepNeuralOperator F U L n) (f : F) (hk : 0 ≤ L) :
    G.hiddenState f 0 hk = G.channelAct (G.firstLinear f + G.firstBias f) := by rfl

@[simp]
lemma hiddenState_succ {L n : ℕ} (G : DeepNeuralOperator F U L n) (f : F)
    (k : ℕ) (hk : k + 1 ≤ L) :
    G.hiddenState f (k + 1) hk =
      let idx : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      let prev := G.hiddenState f k (Nat.le_of_succ_le hk)
      G.channelAct (G.hiddenLinear idx prev + G.hiddenBias idx prev) := by rfl

/-- Forward evaluation $\mathcal{G}_\theta(f) = \mathcal{Q} g^{L+1}$ of a deep neural operator. -/
def eval {L n : ℕ} (G : DeepNeuralOperator F U L n) (f : F) : U :=
  G.readout (G.hiddenState f L le_rfl)

lemma eval_def {L n : ℕ} (G : DeepNeuralOperator F U L n) (f : F) :
    G.eval f = G.readout (G.hiddenState f L le_rfl) := by rfl

@[simp]
lemma eval_zero_layers {n : ℕ} (G : DeepNeuralOperator F U 0 n) (f : F) :
    G.eval f = G.readout (G.channelAct (G.firstLinear f + G.firstBias f)) := by rfl

end DeepNeuralOperator

/-- Learnable affine bias parameterization
$b^l_i(g) = \sum_{j=1}^n \alpha_{ij}^l g_j + \beta_i^l$ on `Fin n → U`. -/
def affineBias {n : ℕ} (α : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → U)
    (g : Fin n → U) : Fin n → U :=
  fun i ↦ (∑ j : Fin n, α i j • g j) + β i

lemma affineBias_def {n : ℕ} (α : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → U)
    (g : Fin n → U) :
    affineBias α β g = fun i ↦ (∑ j : Fin n, α i j • g j) + β i := by rfl

@[simp, grind =]
lemma affineBias_apply {n : ℕ} (α : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → U)
    (g : Fin n → U) (i : Fin n) :
    affineBias α β g i = (∑ j : Fin n, α i j • g j) + β i := by rfl

/-- Difference of `affineBias` cancels the constant offset `β`. -/
lemma affineBias_sub {n : ℕ} (α : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → U)
    (g₁ g₂ : Fin n → U) (i : Fin n) :
    affineBias α β g₁ i - affineBias α β g₂ i = ∑ j : Fin n, α i j • (g₁ j - g₂ j) := by
  simp only [affineBias_apply, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]

/-- Norm bound for `affineBias α β g` in terms of entrywise coefficient bound `M_α`. -/
lemma norm_affineBias_le {n : ℕ} (α : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → U)
    {M_α : ℝ} (hM : ∀ i j, |α i j| ≤ M_α) (g : Fin n → U) :
    ‖affineBias α β g‖ ≤ (n : ℝ) * M_α * ‖g‖ + ‖β‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : affineBias α β g = β := by ext i; exact Fin.elim0 i
    simp [h0]
  · have hM0 : 0 ≤ M_α :=
      (abs_nonneg (α ⟨0, hn⟩ ⟨0, hn⟩)).trans (hM ⟨0, hn⟩ ⟨0, hn⟩)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hsum : ‖∑ j : Fin n, α i j • g j‖ ≤ (n : ℝ) * M_α * ‖g‖ := by
      calc ‖∑ j : Fin n, α i j • g j‖
          ≤ ∑ j : Fin n, ‖α i j • g j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, |α i j| * ‖g j‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin n, M_α * ‖g‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul (hM i j) (norm_le_pi_norm g j) (norm_nonneg _)
              ((abs_nonneg (α i j)).trans (hM i j))
        _ = (n : ℝ) * M_α * ‖g‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    calc ‖affineBias α β g i‖
        ≤ ‖∑ j : Fin n, α i j • g j‖ + ‖β i‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * M_α * ‖g‖ + ‖β‖ := add_le_add hsum (norm_le_pi_norm β i)

/-- Lipschitz bound for `affineBias α β` on `Fin n → U`. -/
lemma norm_affineBias_sub_le {n : ℕ} (α : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → U)
    {M_α : ℝ} (hM : ∀ i j, |α i j| ≤ M_α) (g₁ g₂ : Fin n → U) :
    ‖affineBias α β g₁ - affineBias α β g₂‖ ≤ (n : ℝ) * M_α * ‖g₁ - g₂‖ := by
  have heq : affineBias α β g₁ - affineBias α β g₂ = affineBias α 0 (g₁ - g₂) := by
    ext i
    change affineBias α β g₁ i - affineBias α β g₂ i = affineBias α 0 (g₁ - g₂) i
    rw [affineBias_sub]
    simp [affineBias_apply]
  rw [heq]
  simpa using norm_affineBias_le α (0 : Fin n → U) hM (g₁ - g₂)

end DeepNeuralOperatorArch

/-! ### 3. Fourier Neural Operator Spectral Layer (Appendix A.1) -/

section FourierNeuralOperator

/-- 2D Fourier Neural Operator (FNO) linear spectral layer with `n` channels on an `nr × nc`
periodic grid, parameterized by spectral mixing weights $\gamma_{ij}^l(k)$ and a high-frequency
truncation mask `modeMask`. -/
structure FNOLayer (n nr nc : ℕ) where
  /-- Learnable Fourier-domain channel mixing weights $\gamma_{ij}^l(k) \in \mathbb{C}$. -/
  weights : Fin n → Fin n → Fin nr × Fin nc → ℂ
  /-- Active low-frequency mode indicator (truncated modes evaluate to `0`). -/
  modeMask : Fin nr × Fin nc → Bool

namespace FNOLayer

/-- Apply the FNO spectral linear operator
$[\mathcal{K}^l g]_i = \mathcal{F}^{-1}(\sum_{j=1}^n \gamma_{ij}^l \mathcal{F}(g_j))$
on `Fin n → (Fin nr × Fin nc → ℂ)` using `Matrix.unitaryDFT2D nr nc`. -/
noncomputable def eval {n nr nc : ℕ} (L : FNOLayer n nr nc)
    (g : Fin n → (Fin nr × Fin nc → ℂ)) : Fin n → (Fin nr × Fin nc → ℂ) :=
  fun i ↦
    (Matrix.unitaryDFT2D nr nc).conjTranspose.mulVec fun k ↦
      if L.modeMask k then
        ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec (g j) k)
      else 0

/-- Spectral-domain representation of `FNOLayer.eval` under `Matrix.unitaryDFT2D`. -/
theorem unitaryDFT2D_mulVec_eval {n nr nc : ℕ} [NeZero nr] [NeZero nc]
    (L : FNOLayer n nr nc) (g : Fin n → (Fin nr × Fin nc → ℂ)) (i : Fin n)
    (k : Fin nr × Fin nc) :
    (Matrix.unitaryDFT2D nr nc).mulVec (L.eval g i) k =
      if L.modeMask k then
        ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec (g j) k)
      else 0 := by
  change (Matrix.unitaryDFT2D nr nc).mulVec
      ((Matrix.unitaryDFT2D nr nc).conjTranspose.mulVec fun m ↦
        if L.modeMask m then
          ∑ j : Fin n, L.weights i j m * ((Matrix.unitaryDFT2D nr nc).mulVec (g j) m)
        else 0) k = _
  rw [Matrix.mulVec_mulVec, Matrix.unitaryDFT2D_mul_conjTranspose, Matrix.one_mulVec]

/-- Additivity of `FNOLayer.eval`. -/
theorem eval_add {n nr nc : ℕ} (L : FNOLayer n nr nc)
    (g₁ g₂ : Fin n → (Fin nr × Fin nc → ℂ)) :
    L.eval (g₁ + g₂) = L.eval g₁ + L.eval g₂ := by
  ext i
  unfold eval
  have hinner :
      (fun k ↦ if L.modeMask k then
          ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec ((g₁ + g₂) j) k)
        else 0) =
      (fun k ↦ if L.modeMask k then
          ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec (g₁ j) k)
        else 0) +
      (fun k ↦ if L.modeMask k then
          ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec (g₂ j) k)
        else 0) := by
    ext k
    simp only [Pi.add_apply, Matrix.mulVec_add, mul_add, Finset.sum_add_distrib]
    split_ifs <;> simp
  rw [hinner, Matrix.mulVec_add]
  rfl

/-- Complex scalar homogeneity of `FNOLayer.eval`. -/
theorem eval_smul {n nr nc : ℕ} (L : FNOLayer n nr nc) (c : ℂ)
    (g : Fin n → (Fin nr × Fin nc → ℂ)) :
    L.eval (c • g) = c • L.eval g := by
  ext i
  unfold eval
  have hinner :
      (fun k ↦ if L.modeMask k then
          ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec ((c • g) j) k)
        else 0) =
      c • (fun k ↦ if L.modeMask k then
          ∑ j : Fin n, L.weights i j k * ((Matrix.unitaryDFT2D nr nc).mulVec (g j) k)
        else 0) := by
    ext k
    simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
    split_ifs with hk
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp
  rw [hinner, Matrix.mulVec_smul]
  rfl

/-- Plancherel $L^2$ energy bound for `FNOLayer.eval` when spectral weights satisfy
`‖L.weights i j k‖ ≤ W`. -/
theorem norm_sq_eval_le {n nr nc : ℕ} [NeZero nr] [NeZero nc]
    (L : FNOLayer n nr nc) {W : ℝ} (hW : ∀ i j k, ‖L.weights i j k‖ ≤ W)
    (g : Fin n → (Fin nr × Fin nc → ℂ)) :
    ∑ i : Fin n, ∑ p : Fin nr × Fin nc, ‖L.eval g i p‖ ^ 2 ≤
      (n : ℝ) ^ 2 * W ^ 2 * ∑ j : Fin n, ∑ p : Fin nr × Fin nc, ‖g j p‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hW0 : 0 ≤ W :=
      (norm_nonneg (L.weights ⟨0, hn⟩ ⟨0, hn⟩ (0, 0))).trans (hW ⟨0, hn⟩ ⟨0, hn⟩ (0, 0))
    have hchan : ∀ i : Fin n,
        ∑ p : Fin nr × Fin nc, ‖L.eval g i p‖ ^ 2 ≤
          (n : ℝ) * W ^ 2 * ∑ j : Fin n, ∑ p : Fin nr × Fin nc, ‖g j p‖ ^ 2 := by
      intro i
      rw [← Matrix.sum_norm_sq_unitaryDFT2D_mulVec (nr := nr) (nc := nc) (L.eval g i)]
      calc ∑ k : Fin nr × Fin nc, ‖(Matrix.unitaryDFT2D nr nc).mulVec (L.eval g i) k‖ ^ 2
          ≤ ∑ k : Fin nr × Fin nc,
              (W * ∑ j : Fin n, ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [unitaryDFT2D_mulVec_eval]
            split_ifs with hk
            · have htri : ‖∑ j : Fin n, L.weights i j k *
                  (Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ ≤
                  W * ∑ j : Fin n, ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ := by
                rw [Finset.mul_sum]
                calc ‖∑ j : Fin n, L.weights i j k *
                        (Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖
                    ≤ ∑ j : Fin n, ‖L.weights i j k *
                        (Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ := norm_sum_le _ _
                  _ = ∑ j : Fin n, ‖L.weights i j k‖ *
                        ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ := by
                      simp only [norm_mul]
                  _ ≤ ∑ j : Fin n, W * ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ := by
                      refine Finset.sum_le_sum fun j _ ↦ ?_
                      exact mul_le_mul_of_nonneg_right (hW i j k) (norm_nonneg _)
              exact pow_le_pow_left₀ (norm_nonneg _) htri 2
            · rw [norm_zero, zero_pow two_ne_zero]
              exact sq_nonneg _
        _ ≤ ∑ k : Fin nr × Fin nc,
              W ^ 2 * ((n : ℝ) *
                ∑ j : Fin n, ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg W)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
              (fun _ : Fin n ↦ (1 : ℝ))
              (fun j : Fin n ↦ ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖)
            simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hcs
        _ = (n : ℝ) * W ^ 2 *
              ∑ j : Fin n, ∑ k : Fin nr × Fin nc,
                ‖(Matrix.unitaryDFT2D nr nc).mulVec (g j) k‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp only [← Finset.mul_sum]
            ring
        _ = (n : ℝ) * W ^ 2 * ∑ j : Fin n, ∑ p : Fin nr × Fin nc, ‖g j p‖ ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦
              Matrix.sum_norm_sq_unitaryDFT2D_mulVec (nr := nr) (nc := nc) (g j)
    calc ∑ i : Fin n, ∑ p : Fin nr × Fin nc, ‖L.eval g i p‖ ^ 2
        ≤ ∑ _i : Fin n, (n : ℝ) * W ^ 2 * ∑ j : Fin n, ∑ p : Fin nr × Fin nc, ‖g j p‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hchan i
      _ = (n : ℝ) * ((n : ℝ) * W ^ 2 * ∑ j : Fin n, ∑ p : Fin nr × Fin nc, ‖g j p‖ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) ^ 2 * W ^ 2 * ∑ j : Fin n, ∑ p : Fin nr × Fin nc, ‖g j p‖ ^ 2 := by ring

end FNOLayer

end FourierNeuralOperator

/-! ### 4. Multigrid Neural Operator (MgNO) V-Cycle Architecture (Appendix A.2) -/

section MultigridNeuralOperator

universe u

/-- Single residual-correction smoothing step
$u_k^{(a)} = u_{k-1}^{(a)} + \mathcal{B}_k (f^{(a)} - \mathcal{A}_k u_{k-1}^{(a)})$. -/
def residualCorrectionStep {V : Type*} [AddCommGroup V] (A B : V → V) (f u : V) : V :=
  u + B (f - A u)

@[simp, grind =]
lemma residualCorrectionStep_apply {V : Type*} [AddCommGroup V] (A B : V → V) (f u : V) :
    residualCorrectionStep A B f u = u + B (f - A u) := by rfl

/-- Multi-step residual correction operator $\mathcal{I}_\kappa^{(a)}(f^{(a)}, u^{(a)})$ applying
successive smoothing pairs `(A_k, B_k)`. -/
def residualCorrection {V : Type*} [AddCommGroup V] :
    List (V → V) → List (V → V) → V → V → V
  | [], _, _, u => u
  | _, [], _, u => u
  | A :: As, B :: Bs, f, u => residualCorrection As Bs f (residualCorrectionStep A B f u)

@[simp]
lemma residualCorrection_nil_left {V : Type*} [AddCommGroup V] (Bs : List (V → V)) (f u : V) :
    residualCorrection [] Bs f u = u := by rfl

@[simp]
lemma residualCorrection_nil_right {V : Type*} [AddCommGroup V] (As : List (V → V)) (f u : V) :
    residualCorrection As [] f u = u := by
  cases As <;> rfl

@[simp]
lemma residualCorrection_cons {V : Type*} [AddCommGroup V] (A : V → V) (As : List (V → V))
    (B : V → V) (Bs : List (V → V)) (f u : V) :
    residualCorrection (A :: As) (B :: Bs) f u =
      residualCorrection As Bs f (residualCorrectionStep A B f u) := by rfl

/-- Multigrid restriction operator
$\mathcal{R}_a^b(f^{(a)}, u^{(a)}) = (\mathcal{R}(f^{(a)} - \mathcal{A} u^{(a)}), 0)$. -/
def mgnoRestrict {V_fine V_coarse : Type*} [Sub V_fine] [Zero V_coarse]
    (A : V_fine → V_fine) (R : V_fine → V_coarse) (f u : V_fine) : V_coarse × V_coarse :=
  (R (f - A u), 0)

@[simp, grind =]
lemma mgnoRestrict_fst {V_fine V_coarse : Type*} [Sub V_fine] [Zero V_coarse]
    (A : V_fine → V_fine) (R : V_fine → V_coarse) (f u : V_fine) :
    (mgnoRestrict A R f u).1 = R (f - A u) := by rfl

@[simp, grind =]
lemma mgnoRestrict_snd {V_fine V_coarse : Type*} [Sub V_fine] [Zero V_coarse]
    (A : V_fine → V_fine) (R : V_fine → V_coarse) (f u : V_fine) :
    (mgnoRestrict A R f u).2 = 0 := by rfl

/-- Multigrid prolongation operator
$\mathcal{P}_b^a((f^{(a)}, u^{(a)}), u^{(b)}) = (f^{(a)}, u^{(a)} + \mathcal{P} u^{(b)})$
inheriting fine-grid state `(f^{(a)}, u^{(a)})`. -/
def mgnoProlong {V_fine V_coarse : Type*} [Add V_fine]
    (P : V_coarse → V_fine) (f_fine u_fine : V_fine) (u_coarse : V_coarse) : V_fine × V_fine :=
  (f_fine, u_fine + P u_coarse)

@[simp, grind =]
lemma mgnoProlong_fst {V_fine V_coarse : Type*} [Add V_fine]
    (P : V_coarse → V_fine) (f_fine u_fine : V_fine) (u_coarse : V_coarse) :
    (mgnoProlong P f_fine u_fine u_coarse).1 = f_fine := by rfl

@[simp, grind =]
lemma mgnoProlong_snd {V_fine V_coarse : Type*} [Add V_fine]
    (P : V_coarse → V_fine) (f_fine u_fine : V_fine) (u_coarse : V_coarse) :
    (mgnoProlong P f_fine u_fine u_coarse).2 = u_fine + P u_coarse := by rfl

/-- Pre- and post-smoothing linear operators on a single grid level `V`. -/
structure MultigridLevelData (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Forward system operators $\mathcal{A}_k$ in pre-smoothing. -/
  preA : List (V →L[ℝ] V)
  /-- Smoother operators $\mathcal{B}_k$ in pre-smoothing. -/
  preB : List (V →L[ℝ] V)
  /-- Forward system operators $\mathcal{A}_k$ in post-smoothing. -/
  postA : List (V →L[ℝ] V)
  /-- Smoother operators $\mathcal{B}_k$ in post-smoothing. -/
  postB : List (V →L[ℝ] V)

/-- Multi-level multigrid V-cycle hierarchy of depth `J` (`J + 1` resolution levels
$r_1 > r_2 > \cdots > r_{J+1}$) with finest-level Banach space `V`. -/
inductive MultigridHierarchy :
    (V : Type u) → [NormedAddCommGroup V] → [NormedSpace ℝ V] → ℕ → Type (u + 1)
  | coarsest {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (level : MultigridLevelData V) : MultigridHierarchy V 0
  | refine {J : ℕ} {V_fine V_coarse : Type u}
      [NormedAddCommGroup V_fine] [NormedSpace ℝ V_fine]
      [NormedAddCommGroup V_coarse] [NormedSpace ℝ V_coarse]
      (fine : MultigridLevelData V_fine)
      (restrictA : V_fine →L[ℝ] V_fine)
      (restrictR : V_fine →L[ℝ] V_coarse)
      (prolongP : V_coarse →L[ℝ] V_fine)
      (coarse : MultigridHierarchy V_coarse J) : MultigridHierarchy V_fine (J + 1)

/-- Complete multigrid V-cycle operator $\mathcal{K}^l(g) = \hat{u}^{(r_1)}$ starting from
$(f^{(r_1)}, u^{(r_1)}) = (g, 0)$, executing downward pre-smoothing + restriction, coarse solve,
and upward prolongation + post-smoothing. -/
def MultigridHierarchy.vCycleEval {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    {J : ℕ} → MultigridHierarchy V J → V → V
  | 0, MultigridHierarchy.coarsest level, g =>
    residualCorrection (level.preA.map fun T ↦ (T : V → V))
      (level.preB.map fun T ↦ (T : V → V)) g 0
  | _ + 1, MultigridHierarchy.refine fine restrictA restrictR prolongP coarse, g =>
    let u_pre := residualCorrection (fine.preA.map fun T ↦ (T : V → V))
      (fine.preB.map fun T ↦ (T : V → V)) g 0
    let f_coarse := (mgnoRestrict restrictA restrictR g u_pre).1
    let u_coarse := coarse.vCycleEval f_coarse
    let u_prolong := (mgnoProlong prolongP g u_pre u_coarse).2
    residualCorrection (fine.postA.map fun T ↦ (T : V → V))
      (fine.postB.map fun T ↦ (T : V → V)) g u_prolong

@[simp]
lemma MultigridHierarchy.vCycleEval_coarsest {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (level : MultigridLevelData V) (g : V) :
    (MultigridHierarchy.coarsest level).vCycleEval g =
      residualCorrection (level.preA.map fun T ↦ (T : V → V))
        (level.preB.map fun T ↦ (T : V → V)) g 0 := by rfl

@[simp]
lemma MultigridHierarchy.vCycleEval_refine {J : ℕ} {V_fine V_coarse : Type u}
    [NormedAddCommGroup V_fine] [NormedSpace ℝ V_fine]
    [NormedAddCommGroup V_coarse] [NormedSpace ℝ V_coarse]
    (fine : MultigridLevelData V_fine)
    (restrictA : V_fine →L[ℝ] V_fine)
    (restrictR : V_fine →L[ℝ] V_coarse)
    (prolongP : V_coarse →L[ℝ] V_fine)
    (coarse : MultigridHierarchy V_coarse J) (g : V_fine) :
    (MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval g =
      let u_pre := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
        (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g 0
      let f_coarse := (mgnoRestrict restrictA restrictR g u_pre).1
      let u_coarse := coarse.vCycleEval f_coarse
      let u_prolong := (mgnoProlong prolongP g u_pre u_coarse).2
      residualCorrection (fine.postA.map fun T ↦ (T : V_fine → V_fine))
        (fine.postB.map fun T ↦ (T : V_fine → V_fine)) g u_prolong := by rfl

/-- Joint `ℝ`-linearity of `residualCorrection` when the system and smoother operators are
`ℝ`-linear. -/
lemma residualCorrection_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (As Bs : List (V →L[ℝ] V)) (f₁ f₂ u₁ u₂ : V),
      residualCorrection (As.map fun T ↦ (T : V → V))
          (Bs.map fun T ↦ (T : V → V)) (f₁ + f₂) (u₁ + u₂) =
        residualCorrection (As.map fun T ↦ (T : V → V))
            (Bs.map fun T ↦ (T : V → V)) f₁ u₁ +
          residualCorrection (As.map fun T ↦ (T : V → V))
            (Bs.map fun T ↦ (T : V → V)) f₂ u₂
  | [], _, _, _, u₁, u₂ => rfl
  | _ :: _, [], _, _, u₁, u₂ => rfl
  | A :: As, B :: Bs, f₁, f₂, u₁, u₂ => by
    change residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
        ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) (f₁ + f₂) (u₁ + u₂) =
      residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
        ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f₁ u₁ +
      residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
        ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f₂ u₂
    rw [residualCorrection_cons, residualCorrection_cons, residualCorrection_cons,
      residualCorrectionStep_apply, residualCorrectionStep_apply, residualCorrectionStep_apply,
      map_add]
    have hinner : f₁ + f₂ - (A u₁ + A u₂) = (f₁ - A u₁) + (f₂ - A u₂) := by abel
    have hstep : u₁ + u₂ + B (f₁ + f₂ - (A u₁ + A u₂)) =
        (u₁ + B (f₁ - A u₁)) + (u₂ + B (f₂ - A u₂)) := by
      rw [hinner, map_add]
      abel
    rw [hstep]
    exact residualCorrection_add As Bs f₁ f₂ _ _

/-- Joint `ℝ`-homogeneity of `residualCorrection` when the system and smoother operators are
`ℝ`-linear. -/
lemma residualCorrection_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (As Bs : List (V →L[ℝ] V)) (c : ℝ) (f u : V),
      residualCorrection (As.map fun T ↦ (T : V → V))
          (Bs.map fun T ↦ (T : V → V)) (c • f) (c • u) =
        c • residualCorrection (As.map fun T ↦ (T : V → V))
          (Bs.map fun T ↦ (T : V → V)) f u
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | A :: As, B :: Bs, c, f, u => by
    change residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
        ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) (c • f) (c • u) =
      c • residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
        ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f u
    rw [residualCorrection_cons, residualCorrection_cons, residualCorrectionStep_apply,
      residualCorrectionStep_apply, map_smul, ← smul_sub, map_smul, ← smul_add]
    exact residualCorrection_smul As Bs c f _

/-- Additivity of `MultigridHierarchy.vCycleEval`. -/
theorem MultigridHierarchy.vCycleEval_add :
    ∀ {J : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (H : MultigridHierarchy V J) (g₁ g₂ : V),
      H.vCycleEval (g₁ + g₂) = H.vCycleEval g₁ + H.vCycleEval g₂
  | 0, V, _, _, MultigridHierarchy.coarsest level, g₁, g₂ => by
    simpa [vCycleEval_coarsest] using residualCorrection_add level.preA level.preB g₁ g₂ 0 0
  | _ + 1, V_fine, _, _,
      MultigridHierarchy.refine fine restrictA restrictR prolongP coarse, g₁, g₂ => by
    simp only [vCycleEval_refine, mgnoRestrict_fst, mgnoProlong_snd]
    set u₁ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
      (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g₁ 0
    set u₂ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
      (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g₂ 0
    have hpre : residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
          (fine.preB.map fun T ↦ (T : V_fine → V_fine)) (g₁ + g₂) 0 = u₁ + u₂ := by
      simpa [u₁, u₂] using residualCorrection_add fine.preA fine.preB g₁ g₂ 0 0
    rw [hpre]
    have hinner : (g₁ + g₂) - restrictA (u₁ + u₂) =
        (g₁ - restrictA u₁) + (g₂ - restrictA u₂) := by
      rw [map_add]
      abel
    have hfc : restrictR ((g₁ + g₂) - restrictA (u₁ + u₂)) =
        restrictR (g₁ - restrictA u₁) + restrictR (g₂ - restrictA u₂) := by
      rw [hinner, map_add]
    rw [hfc, MultigridHierarchy.vCycleEval_add coarse, map_add]
    set c₁ := coarse.vCycleEval (restrictR (g₁ - restrictA u₁))
    set c₂ := coarse.vCycleEval (restrictR (g₂ - restrictA u₂))
    have hup : (u₁ + u₂) + (prolongP c₁ + prolongP c₂) =
        (u₁ + prolongP c₁) + (u₂ + prolongP c₂) := by abel
    rw [hup]
    exact residualCorrection_add fine.postA fine.postB g₁ g₂ _ _

/-- Real scalar homogeneity of `MultigridHierarchy.vCycleEval`. -/
theorem MultigridHierarchy.vCycleEval_smul :
    ∀ {J : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (H : MultigridHierarchy V J) (c : ℝ) (g : V),
      H.vCycleEval (c • g) = c • H.vCycleEval g
  | 0, V, _, _, MultigridHierarchy.coarsest level, c, g => by
    simpa [vCycleEval_coarsest] using residualCorrection_smul level.preA level.preB c g 0
  | _ + 1, V_fine, _, _,
      MultigridHierarchy.refine fine restrictA restrictR prolongP coarse, c, g => by
    simp only [vCycleEval_refine, mgnoRestrict_fst, mgnoProlong_snd]
    set u₁ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
      (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g 0
    have hpre : residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
          (fine.preB.map fun T ↦ (T : V_fine → V_fine)) (c • g) 0 = c • u₁ := by
      simpa [u₁] using residualCorrection_smul fine.preA fine.preB c g 0
    rw [hpre]
    have hfc : restrictR (c • g - restrictA (c • u₁)) = c • restrictR (g - restrictA u₁) := by
      rw [map_smul, ← smul_sub, map_smul]
    rw [hfc, MultigridHierarchy.vCycleEval_smul coarse, map_smul, ← smul_add]
    exact residualCorrection_smul fine.postA fine.postB c g _

/-- 2D periodic grid circular convolution `K * u` on `Fin nr × Fin nc → ℝ`. -/
def conv2DGrid {nr nc : ℕ} (K u : Fin nr × Fin nc → ℝ) : Fin nr × Fin nc → ℝ :=
  Matrix.circConv2D K u

@[simp, grind =]
lemma conv2DGrid_apply {nr nc : ℕ} (K u : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc) :
    conv2DGrid K u p = ∑ q : Fin nr × Fin nc, K q * u (p.1 - q.1, p.2 - q.2) :=
  Matrix.circConv2D_apply K u p

/-- `conv2DGrid K` as a continuous `ℝ`-linear operator on `Fin nr × Fin nc → ℝ`. -/
noncomputable def conv2DGridCLM {nr nc : ℕ} (K : Fin nr × Fin nc → ℝ) :
    (Fin nr × Fin nc → ℝ) →L[ℝ] (Fin nr × Fin nc → ℝ) :=
  let lin : (Fin nr × Fin nc → ℝ) →ₗ[ℝ] (Fin nr × Fin nc → ℝ) :=
    { toFun := conv2DGrid K
      map_add' := fun u v ↦ by
        ext p; simp [conv2DGrid_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext p
        simp only [conv2DGrid_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring }
  lin.mkContinuous (∑ q : Fin nr × Fin nc, |K q|) fun u ↦ by
    have hC0 : 0 ≤ ∑ q : Fin nr × Fin nc, |K q| :=
      Finset.sum_nonneg fun q _ ↦ abs_nonneg (K q)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg u))]
    intro p
    change |conv2DGrid K u p| ≤ (∑ q : Fin nr × Fin nc, |K q|) * ‖u‖
    rw [conv2DGrid_apply, Finset.sum_mul]
    calc |∑ q : Fin nr × Fin nc, K q * u (p.1 - q.1, p.2 - q.2)|
        ≤ ∑ q : Fin nr × Fin nc, |K q * u (p.1 - q.1, p.2 - q.2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin nr × Fin nc, |K q| * |u (p.1 - q.1, p.2 - q.2)| := by
          simp only [abs_mul]
      _ ≤ ∑ q : Fin nr × Fin nc, |K q| * ‖u‖ := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u _) (abs_nonneg (K q))

@[simp]
lemma conv2DGridCLM_apply {nr nc : ℕ} (K u : Fin nr × Fin nc → ℝ) :
    conv2DGridCLM K u = conv2DGrid K u := by rfl

/-- 2D strided convolution `R *_2 u` with stride `2`, downsampling `2h × 2w` to `h × w`. -/
def stridedRestrict2D {h w : ℕ} (R : Fin (2 * h) × Fin (2 * w) → ℝ)
    (u : Fin (2 * h) × Fin (2 * w) → ℝ) : Fin h × Fin w → ℝ :=
  fun p ↦ conv2DGrid R u (⟨2 * p.1.val, by omega⟩, ⟨2 * p.2.val, by omega⟩)

@[simp, grind =]
lemma stridedRestrict2D_apply {h w : ℕ} (R : Fin (2 * h) × Fin (2 * w) → ℝ)
    (u : Fin (2 * h) × Fin (2 * w) → ℝ) (p : Fin h × Fin w) :
    stridedRestrict2D R u p =
      conv2DGrid R u (⟨2 * p.1.val, by omega⟩, ⟨2 * p.2.val, by omega⟩) := by rfl

/-- `stridedRestrict2D R` as a continuous `ℝ`-linear operator from `2h × 2w` to `h × w`. -/
noncomputable def stridedRestrict2DCLM {h w : ℕ} (R : Fin (2 * h) × Fin (2 * w) → ℝ) :
    (Fin (2 * h) × Fin (2 * w) → ℝ) →L[ℝ] (Fin h × Fin w → ℝ) :=
  let lin : (Fin (2 * h) × Fin (2 * w) → ℝ) →ₗ[ℝ] (Fin h × Fin w → ℝ) :=
    { toFun := stridedRestrict2D R
      map_add' := fun u v ↦ by
        ext p
        change (conv2DGridCLM R (u + v)) _ = (conv2DGridCLM R u) _ + (conv2DGridCLM R v) _
        rw [map_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext p
        change (conv2DGridCLM R (c • u)) _ = c • (conv2DGridCLM R u) _
        rw [map_smul, Pi.smul_apply] }
  lin.mkContinuous ‖conv2DGridCLM R‖ fun u ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro p
    exact (norm_le_pi_norm (conv2DGridCLM R u) _).trans ((conv2DGridCLM R).le_opNorm u)

lemma stridedRestrict2DCLM_apply {h w : ℕ} (R : Fin (2 * h) × Fin (2 * w) → ℝ)
    (u : Fin (2 * h) × Fin (2 * w) → ℝ) :
    stridedRestrict2DCLM R u = stridedRestrict2D R u := by rfl

/-- 2D transposed convolution `P *^2 u` with stride `2`, upsampling `h × w` to `2h × 2w`. -/
def transposedProlong2D {h w : ℕ} (P : Fin (2 * h) × Fin (2 * w) → ℝ)
    (u : Fin h × Fin w → ℝ) : Fin (2 * h) × Fin (2 * w) → ℝ :=
  let up : Fin (2 * h) × Fin (2 * w) → ℝ := fun q ↦
    if h1 : q.1.val % 2 = 0 then
      if h2 : q.2.val % 2 = 0 then
        u (⟨q.1.val / 2, by omega⟩, ⟨q.2.val / 2, by omega⟩)
      else 0
    else 0
  conv2DGrid P up

lemma transposedProlong2D_def {h w : ℕ} (P : Fin (2 * h) × Fin (2 * w) → ℝ)
    (u : Fin h × Fin w → ℝ) :
    transposedProlong2D P u =
      conv2DGrid P (fun q ↦
        if h1 : q.1.val % 2 = 0 then
          if h2 : q.2.val % 2 = 0 then
            u (⟨q.1.val / 2, by omega⟩, ⟨q.2.val / 2, by omega⟩)
          else 0
        else 0) := by rfl

/-- `transposedProlong2D P` as a continuous `ℝ`-linear operator from `h × w` to `2h × 2w`. -/
noncomputable def transposedProlong2DCLM {h w : ℕ} (P : Fin (2 * h) × Fin (2 * w) → ℝ) :
    (Fin h × Fin w → ℝ) →L[ℝ] (Fin (2 * h) × Fin (2 * w) → ℝ) :=
  let zeroUpsample : (Fin h × Fin w → ℝ) →L[ℝ] (Fin (2 * h) × Fin (2 * w) → ℝ) :=
    let upLin : (Fin h × Fin w → ℝ) →ₗ[ℝ] (Fin (2 * h) × Fin (2 * w) → ℝ) :=
      { toFun := fun u q ↦
          if h1 : q.1.val % 2 = 0 then
            if h2 : q.2.val % 2 = 0 then
              u (⟨q.1.val / 2, by omega⟩, ⟨q.2.val / 2, by omega⟩)
            else 0
          else 0
        map_add' := fun u v ↦ by
          ext q; dsimp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c u ↦ by
          ext q; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    upLin.mkContinuous 1 fun u ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
      intro q
      change |upLin u q| ≤ ‖u‖
      dsimp only [upLin, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs
      · exact norm_le_pi_norm u _
      · simp [norm_nonneg u]
      · simp [norm_nonneg u]
  (conv2DGridCLM P).comp zeroUpsample

lemma transposedProlong2DCLM_apply {h w : ℕ} (P : Fin (2 * h) × Fin (2 * w) → ℝ)
    (u : Fin h × Fin w → ℝ) :
    transposedProlong2DCLM P u = transposedProlong2D P u := by rfl

end MultigridNeuralOperator

attribute [nolint defsWithUnderscore]
  EvolutionProblem.diffOp EvolutionProblem.boundaryOp IsEvolutionSolution
  DeepNeuralOperator.firstLinear DeepNeuralOperator.hiddenLinear
  DeepNeuralOperator.firstBias DeepNeuralOperator.hiddenBias
  DeepNeuralOperator.activation DeepNeuralOperator.readout
  DeepNeuralOperator.channelAct DeepNeuralOperator.hiddenState
  DeepNeuralOperator.eval affineBias
  FNOLayer.weights FNOLayer.modeMask FNOLayer.eval
  residualCorrectionStep residualCorrection mgnoRestrict mgnoProlong
  MultigridLevelData.preA MultigridLevelData.preB
  MultigridLevelData.postA MultigridLevelData.postB
  MultigridHierarchy.vCycleEval
  conv2DGrid conv2DGridCLM stridedRestrict2D stridedRestrict2DCLM
  transposedProlong2D transposedProlong2DCLM

end Papers.arxiv_2505_20721
