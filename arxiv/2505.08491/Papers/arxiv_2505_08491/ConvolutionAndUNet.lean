module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Channel Discrete Convolution and Recursive Multi-Level U-Net Hypothesis Spaces

Multi-channel $d$-dimensional discrete convolution, zero-padded finite-grid convolutional layers,
recursive skip-connection U-Net evaluation, and inductive input/parameter continuity from
Section 4.2 (Fig. 3) of Dimola, Franco, and Zunino (`arXiv:2505.08491v1`):

1. **Multi-channel $d$-D lattice and finite-grid convolution (`convLattice`, `convGrid`,
   `convGridCLM`)**:
   discrete multi-channel convolution on $\mathbb{Z}^d$, linearity in signal and kernel, exact
   lattice-translation equivariance (`convLattice_translate`), zero-padding extension and finite
   grid restriction (`extendZero`, `restrictGrid`), joint kernel-and-input continuity
   (`continuous_convGrid_uncurried`), and resolution-agnostic continuous linear convolution
   operators on arbitrary tensor-product grids `GridTensor d c n`.
2. **Recursive skip-connection U-Net architecture (`channelStack`, `MultiLevelUNet`,
   `unetHypothesisSet`)**:
   channel concatenation $[a \mid b]$, recursive encoder-decoder evaluation
   $\mathcal{U}_{j+1}(X) = \Psi_{j+1}([\mathcal{U}_j(\Phi_{j+1}(X)) \mid \Phi_{j+1}(X)])$ with
   base bottleneck $\mathcal{U}_0 = \Psi_0 \circ \Phi_0$, inductive input and parameter continuity
   (`continuous_eval`, `continuous_eval_param`, `continuous_eval_ofConvGrid_param`),
   multi-resolution convolutional instantiation (`MultiLevelUNet.ofConvGrid`), and two-channel
   Euclidean preconditioner hypothesis spaces (`unetHypothesisSet`,
   `unetHypothesisSet_subset_continuous`).

## Main declarations

- `convLattice`, `translateLattice`, `convLattice_translate`, `continuous_convLattice`.
- `GridTensor`, `extendZero`, `extendZero_of_bounds`, `restrictGrid`, `convGrid`,
  `continuous_convGrid`, `continuous_convGrid_uncurried`, `convGridCLM`.
- `channelStack`, `continuous_channelStack`, `MultiLevelUNet`, `MultiLevelUNet.eval`,
  `MultiLevelUNet.encode`, `MultiLevelUNet.HasContinuousLayers`, `MultiLevelUNet.continuous_eval`,
  `MultiLevelUNet.continuous_eval_param`, `MultiLevelUNet.ConvGridKernels`,
  `MultiLevelUNet.ofConvGrid`, `MultiLevelUNet.hasContinuousLayers_ofConvGrid`,
  `MultiLevelUNet.continuous_eval_ofConvGrid`, `MultiLevelUNet.toEuclidPrecond`,
  `MultiLevelUNet.continuous_toEuclidPrecond`, `MultiLevelUNet.continuous_toEuclidPrecond_theta`,
  `MultiLevelUNet.continuous_eval_ofConvGrid_param`.
- `unetHypothesisSet`, `unetHypothesisSet_subset_continuous`.

## Source correspondence

- `preprint.tex` (`arXiv:2505.08491v1`):
  - Section 4.2 (pp. 13–14): `convLattice`, `convLattice_translate`,
    `GridTensor`, `extendZero`, `restrictGrid`, `convGrid`, `convGridCLM`, `channelStack`,
    `continuous_channelStack`, `MultiLevelUNet`, `MultiLevelUNet.eval`, `MultiLevelUNet.encode`,
    `MultiLevelUNet.continuous_eval`, `MultiLevelUNet.ofConvGrid`, `MultiLevelUNet.toEuclidPrecond`,
    `MultiLevelUNet.continuous_toEuclidPrecond`, `unetHypothesisSet`,
    `unetHypothesisSet_subset_continuous`.
-/

public section

namespace Papers.arxiv_2505_08491

/-! ### 1. Multi-Channel $d$-D Lattice and Grid Convolution (Section 4.2) -/

section MultiChannelConvolution

/-- Multi-channel $d$-dimensional discrete convolution on `Fin d → ℤ` with finite kernel window
`S : Finset (Fin d → ℤ)`: $(k \ast X)_i(p) = \sum_j \sum_{q \in S} k_{i, j}(q) X_j(p - q)$. -/
def convLattice {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (X : Fin cIn → (Fin d → ℤ) → ℝ) (i : Fin cOut) (p : Fin d → ℤ) : ℝ :=
  ∑ j : Fin cIn, ∑ q ∈ S, k i j q * X j (p - q)
theorem convLattice_def {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S k X = fun i p ↦ ∑ j : Fin cIn, ∑ q ∈ S, k i j q * X j (p - q) := by rfl
@[simp, grind =] theorem convLattice_apply {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (X : Fin cIn → (Fin d → ℤ) → ℝ) (i : Fin cOut) (p : Fin d → ℤ) :
    convLattice S k X i p = ∑ j : Fin cIn, ∑ q ∈ S, k i j q * X j (p - q) := by rfl
@[simp, grind =] theorem convLattice_zero_right {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S k (0 : Fin cIn → (Fin d → ℤ) → ℝ) = 0 := by ext i p; simp [convLattice_apply]
@[simp, grind =] theorem convLattice_zero_kernel {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S (0 : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) X = 0 := by
  ext i p; simp [convLattice_apply]
@[simp, grind =] theorem convLattice_empty {d cIn cOut : ℕ}
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice (∅ : Finset (Fin d → ℤ)) k X = 0 := by ext i p; simp [convLattice_apply]

/-- Additivity of `convLattice` in the input tensor `X`. -/
theorem convLattice_add_right {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (X Y : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S k (X + Y) = convLattice S k X + convLattice S k Y := by
  ext i p; simp only [convLattice_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `convLattice` in the input tensor `X`. -/
theorem convLattice_smul_right {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (c : ℝ) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S k (c • X) = c • convLattice S k X := by
  ext i p; simp only [convLattice_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    ← Finset.mul_sum]

/-- Additivity of `convLattice` in the convolutional kernel `k`. -/
theorem convLattice_add_kernel {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k₁ k₂ : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S (k₁ + k₂) X = convLattice S k₁ X + convLattice S k₂ X := by
  ext i p; simp only [convLattice_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `convLattice` in the convolutional kernel `k`. -/
theorem convLattice_smul_kernel {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (c : ℝ) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S (c • k) X = c • convLattice S k X := by
  ext i p; simp only [convLattice_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Integer-lattice shift operator `(translateLattice τ X) j p = X j (p - τ)`. -/
def translateLattice {d c : ℕ} (τ : Fin d → ℤ) (X : Fin c → (Fin d → ℤ) → ℝ) :
    Fin c → (Fin d → ℤ) → ℝ := fun j p ↦ X j (p - τ)
theorem translateLattice_def {d c : ℕ} (τ : Fin d → ℤ) (X : Fin c → (Fin d → ℤ) → ℝ) :
    translateLattice τ X = fun j p ↦ X j (p - τ) := by rfl
@[simp, grind =] theorem translateLattice_apply {d c : ℕ} (τ : Fin d → ℤ)
    (X : Fin c → (Fin d → ℤ) → ℝ) (j : Fin c) (p : Fin d → ℤ) :
    translateLattice τ X j p = X j (p - τ) := by rfl
@[simp, grind =] theorem translateLattice_zero {d c : ℕ} (X : Fin c → (Fin d → ℤ) → ℝ) :
    translateLattice 0 X = X := by ext j p; simp [translateLattice_apply]

/-- **Exact lattice translation equivariance of multi-channel convolution**: shifting `X` by
`τ : Fin d → ℤ` shifts `convLattice S k X` by `τ`. -/
theorem convLattice_translate {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (τ : Fin d → ℤ)
    (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S k (translateLattice τ X) = translateLattice τ (convLattice S k X) := by
  ext i p; simp only [convLattice_apply, translateLattice_apply, sub_right_comm]

/-- Continuity of `convLattice S k` in the product topology. -/
theorem continuous_convLattice {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) : Continuous (convLattice S k) := by
  refine continuous_pi fun i ↦ continuous_pi fun p ↦ ?_
  change Continuous fun X : Fin cIn → (Fin d → ℤ) → ℝ ↦
    ∑ j : Fin cIn, ∑ q ∈ S, k i j q * X j (p - q)
  fun_prop

/-- Multi-channel tensor on a $d$-dimensional finite structured grid of shape `n : Fin d → ℕ`. -/
abbrev GridTensor (d c : ℕ) (n : Fin d → ℕ) : Type := Fin c → ((r : Fin d) → Fin (n r)) → ℝ

/-- Zero-padding extension of `X : GridTensor d c n` to the full integer lattice `Fin d → ℤ`. -/
def extendZero {d c : ℕ} {n : Fin d → ℕ} (X : GridTensor d c n) (j : Fin c) (p : Fin d → ℤ) : ℝ :=
  if hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ) then
    X j fun r ↦ ⟨(p r).toNat, by have := hp r; omega⟩
  else 0
theorem extendZero_def {d c : ℕ} {n : Fin d → ℕ} (X : GridTensor d c n) :
    extendZero X = fun j p ↦
      if hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ) then
        X j fun r ↦ ⟨(p r).toNat, by have := hp r; omega⟩
      else 0 := by rfl

/-- Evaluation of `extendZero X` at an in-bounds integer multi-index `p`. -/
theorem extendZero_of_bounds {d c : ℕ} {n : Fin d → ℕ} (X : GridTensor d c n)
    (j : Fin c) {p : Fin d → ℤ} (hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ)) :
    extendZero X j p = X j (fun r ↦ ⟨(p r).toNat, by have := hp r; omega⟩) :=
  dite_eq_left_of_eq_true (eq_true hp)

private lemma extendZero_of_not_bounds {d c : ℕ} {n : Fin d → ℕ} (X : GridTensor d c n)
    (j : Fin c) {p : Fin d → ℤ} (hp : ¬ ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ)) :
    extendZero X j p = 0 := dite_eq_right_of_eq_false (eq_false hp)

@[simp, grind =] theorem extendZero_zero {d c : ℕ} {n : Fin d → ℕ} :
    extendZero (0 : GridTensor d c n) = 0 := by
  ext j p; by_cases hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ)
  · rw [extendZero_of_bounds _ j hp]; rfl
  · rw [extendZero_of_not_bounds _ j hp]; rfl

/-- Additivity of `extendZero`. -/
theorem extendZero_add {d c : ℕ} {n : Fin d → ℕ} (X Y : GridTensor d c n) :
    extendZero (X + Y) = extendZero X + extendZero Y := by
  ext j p; by_cases hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ)
  · simp only [Pi.add_apply, extendZero_of_bounds _ j hp]
  · simp only [Pi.add_apply, extendZero_of_not_bounds _ j hp, add_zero]

/-- Scalar homogeneity of `extendZero`. -/
theorem extendZero_smul {d c : ℕ} {n : Fin d → ℕ} (a : ℝ) (X : GridTensor d c n) :
    extendZero (a • X) = a • extendZero X := by
  ext j p; by_cases hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ)
  · simp only [Pi.smul_apply, extendZero_of_bounds _ j hp]
  · simp only [Pi.smul_apply, extendZero_of_not_bounds _ j hp, smul_zero]

/-- Continuity of zero-padding `extendZero`. -/
theorem continuous_extendZero {d c : ℕ} {n : Fin d → ℕ} :
    Continuous (extendZero (d := d) (c := c) (n := n)) := by
  refine continuous_pi fun j ↦ continuous_pi fun p ↦ ?_
  by_cases hp : ∀ r : Fin d, 0 ≤ p r ∧ p r < (n r : ℤ)
  · let idx : (r : Fin d) → Fin (n r) := fun r ↦ ⟨(p r).toNat, by have := hp r; omega⟩
    have hfun : (fun X : GridTensor d c n ↦ extendZero X j p) = fun X ↦ X j idx :=
      funext fun X ↦ extendZero_of_bounds X j hp
    rw [hfun]; exact (continuous_apply idx).comp (continuous_apply j)
  · have hfun : (fun X : GridTensor d c n ↦ extendZero X j p) = fun _ ↦ 0 :=
      funext fun X ↦ extendZero_of_not_bounds X j hp
    rw [hfun]; exact continuous_const

/-- Restriction of a lattice tensor `Y : Fin c → (Fin d → ℤ) → ℝ` to a grid `n : Fin d → ℕ`. -/
def restrictGrid {d c : ℕ} (n : Fin d → ℕ) (Y : Fin c → (Fin d → ℤ) → ℝ) : GridTensor d c n :=
  fun i idx ↦ Y i fun r ↦ ((idx r : ℕ) : ℤ)
theorem restrictGrid_def {d c : ℕ} (n : Fin d → ℕ) (Y : Fin c → (Fin d → ℤ) → ℝ) :
    restrictGrid n Y = fun i idx ↦ Y i fun r ↦ ((idx r : ℕ) : ℤ) := by rfl
@[simp, grind =] theorem restrictGrid_apply {d c : ℕ} (n : Fin d → ℕ)
    (Y : Fin c → (Fin d → ℤ) → ℝ) (i : Fin c) (idx : (r : Fin d) → Fin (n r)) :
    restrictGrid n Y i idx = Y i fun r ↦ ((idx r : ℕ) : ℤ) := by rfl
@[simp, grind =] theorem restrictGrid_extendZero {d c : ℕ} {n : Fin d → ℕ}
    (X : GridTensor d c n) : restrictGrid n (extendZero X) = X := by
  ext i idx
  rw [restrictGrid_apply,
    extendZero_of_bounds X i (fun r ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (idx r).isLt⟩)]
  congr 1

/-- Additivity of `restrictGrid`. -/
theorem restrictGrid_add {d c : ℕ} (n : Fin d → ℕ) (X Y : Fin c → (Fin d → ℤ) → ℝ) :
    restrictGrid n (X + Y) = restrictGrid n X + restrictGrid n Y := by rfl

/-- Scalar homogeneity of `restrictGrid`. -/
theorem restrictGrid_smul {d c : ℕ} (n : Fin d → ℕ) (a : ℝ) (X : Fin c → (Fin d → ℤ) → ℝ) :
    restrictGrid n (a • X) = a • restrictGrid n X := by rfl

/-- Continuity of `restrictGrid n`. -/
theorem continuous_restrictGrid {d c : ℕ} (n : Fin d → ℕ) :
    Continuous (restrictGrid (d := d) (c := c) n) :=
  continuous_pi fun i ↦ continuous_pi fun idx ↦
    (continuous_apply (fun r ↦ ((idx r : ℕ) : ℤ))).comp (continuous_apply i)

/-- Resolution-agnostic zero-padded multi-channel convolution on a finite grid of arbitrary shape
`n : Fin d → ℕ`, applying the fixed kernel `(S, k)` via `extendZero` and `restrictGrid`. -/
def convGrid {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ)
    (X : GridTensor d cIn n) : GridTensor d cOut n :=
  restrictGrid n (convLattice S k (extendZero X))
theorem convGrid_def {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) (X : GridTensor d cIn n) :
    convGrid S k n X = restrictGrid n (convLattice S k (extendZero X)) := by rfl
@[simp, grind =] theorem convGrid_zero_right {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) :
    convGrid S k n (0 : GridTensor d cIn n) = 0 := by ext i idx; simp [convGrid_def]

/-- Additivity of `convGrid` in `X`. -/
theorem convGrid_add_right {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) (X Y : GridTensor d cIn n) :
    convGrid S k n (X + Y) = convGrid S k n X + convGrid S k n Y := by
  rw [convGrid_def, extendZero_add, convLattice_add_right, restrictGrid_add, ← convGrid_def,
    ← convGrid_def]

/-- Scalar homogeneity of `convGrid` in `X`. -/
theorem convGrid_smul_right {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) (a : ℝ)
    (X : GridTensor d cIn n) : convGrid S k n (a • X) = a • convGrid S k n X := by
  rw [convGrid_def, extendZero_smul, convLattice_smul_right, restrictGrid_smul, ← convGrid_def]

/-- Continuity of `convGrid S k n` for every spatial resolution `n : Fin d → ℕ`. -/
theorem continuous_convGrid {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) :
    Continuous (convGrid S k n) :=
  (continuous_restrictGrid n).comp ((continuous_convLattice S k).comp continuous_extendZero)

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Joint continuity of `(k, X) ↦ convGrid S k n X` in kernel weights and input grid tensor. -/
theorem continuous_convGrid_uncurried {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (n : Fin d → ℕ) :
    Continuous (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn n ↦
      convGrid S p.1 n p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun idx ↦ ?_
  change Continuous fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn n ↦
    ∑ j : Fin cIn, ∑ q ∈ S, p.1 i j q * extendZero p.2 j ((fun r ↦ ((idx r : ℕ) : ℤ)) - q)
  refine continuous_sum_finset _ fun j _ ↦ continuous_sum_finset _ fun q _ ↦ ?_
  let pt : Fin d → ℤ := (fun r ↦ ((idx r : ℕ) : ℤ)) - q
  have hk : Continuous
      (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn n ↦ p.1 i j q) := by
    fun_prop
  have hx : Continuous
      (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn n ↦
        extendZero p.2 j pt) :=
    (continuous_apply pt).comp ((continuous_apply j).comp
      (continuous_extendZero.comp continuous_snd))
  exact hk.mul hx

/-- Bundled continuous linear map `GridTensor d cIn n →L[ℝ] GridTensor d cOut n` induced by a
fixed kernel `(S, k)` at any spatial grid resolution `n : Fin d → ℕ`. -/
def convGridCLM {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) :
    GridTensor d cIn n →L[ℝ] GridTensor d cOut n where
  toFun := convGrid S k n
  map_add' := convGrid_add_right S k n
  map_smul' := convGrid_smul_right S k n
  cont := continuous_convGrid S k n
@[simp, grind =] theorem convGridCLM_apply {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) (X : GridTensor d cIn n) :
    convGridCLM S k n X = convGrid S k n X := by rfl

end MultiChannelConvolution

/-! ### 2. Recursive Multi-Level U-Net and Hypothesis Space (Section 4.2) -/

section MultiLevelUNetTheory

universe u

/-- Channel concatenation `[a | b]` stacking `a : Fin ca → α` and `b : Fin cb → α`. -/
def channelStack {α : Type u} {ca cb : ℕ} (a : Fin ca → α) (b : Fin cb → α) : Fin (ca + cb) → α :=
  Fin.append a b
theorem channelStack_def {α : Type u} {ca cb : ℕ} (a : Fin ca → α) (b : Fin cb → α) :
    channelStack a b = Fin.append a b := by rfl
@[simp, grind =] theorem channelStack_left {α : Type u} {ca cb : ℕ}
    (a : Fin ca → α) (b : Fin cb → α) (i : Fin ca) :
    channelStack a b (Fin.castAdd cb i) = a i := Fin.append_left a b i
@[simp, grind =] theorem channelStack_right {α : Type u} {ca cb : ℕ}
    (a : Fin ca → α) (b : Fin cb → α) (j : Fin cb) :
    channelStack a b (Fin.natAdd ca j) = b j := Fin.append_right a b j

/-- Joint continuity of `channelStack` whenever `α` is a topological space. -/
theorem continuous_channelStack {α : Type u} [TopologicalSpace α] {ca cb : ℕ} :
    Continuous (fun p : (Fin ca → α) × (Fin cb → α) ↦ channelStack p.1 p.2) := by
  refine continuous_pi fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [channelStack_left]; exact (continuous_apply i).comp continuous_fst
  · simp only [channelStack_right]; exact (continuous_apply j).comp continuous_snd

/-- Recursive multi-level U-Net operator across resolution levels `j : ℕ` with spatial feature
domains `M j`, encoder channel counts `cEnc j`, and output channel counts `cOut j`. -/
structure MultiLevelUNet (M : ℕ → Type u) (cEnc cOut : ℕ → ℕ) where
  /-- Bottleneck channel count $c_b$ at the coarsest level `0`. -/
  cB : ℕ
  /-- Base bottleneck encoder $\Phi_0 : M_0^{c_{\mathrm{enc}}(0)} \to M_0^{c_b}$. -/
  phi0 : (Fin (cEnc 0) → M 0) → (Fin cB → M 0)
  /-- Base bottleneck decoder $\Psi_0 : M_0^{c_b} \to M_0^{c_{\mathrm{out}}(0)}$. -/
  psi0 : (Fin cB → M 0) → (Fin (cOut 0) → M 0)
  /-- Level-$(j+1)$ encoder $\Phi_{j+1}$ coarsening from level `j + 1` to level `j`. -/
  phiSucc : ∀ j : ℕ, (Fin (cEnc (j + 1)) → M (j + 1)) → (Fin (cEnc j) → M j)
  /-- Level-$(j+1)$ decoder $\Psi_{j+1}$ acting on the skip-connection channel stack. -/
  psiSucc : ∀ j : ℕ, (Fin (cOut j + cEnc j) → M j) → (Fin (cOut (j + 1)) → M (j + 1))

namespace MultiLevelUNet

/-- Recursive evaluation $\mathcal{U}_j$ of a multi-level U-Net at depth `j : ℕ`. -/
def eval {M : ℕ → Type u} {cEnc cOut : ℕ → ℕ} (U : MultiLevelUNet M cEnc cOut) :
    ∀ j : ℕ, (Fin (cEnc j) → M j) → (Fin (cOut j) → M j)
  | 0, X => U.psi0 (U.phi0 X)
  | j + 1, X => U.psiSucc j (channelStack (U.eval j (U.phiSucc j X)) (U.phiSucc j X))
@[simp, grind =] theorem eval_zero {M : ℕ → Type u} {cEnc cOut : ℕ → ℕ}
    (U : MultiLevelUNet M cEnc cOut) (X : Fin (cEnc 0) → M 0) :
    U.eval 0 X = U.psi0 (U.phi0 X) := by rfl
@[simp, grind =] theorem eval_succ {M : ℕ → Type u} {cEnc cOut : ℕ → ℕ}
    (U : MultiLevelUNet M cEnc cOut) (j : ℕ) (X : Fin (cEnc (j + 1)) → M (j + 1)) :
    U.eval (j + 1) X =
      U.psiSucc j (channelStack (U.eval j (U.phiSucc j X)) (U.phiSucc j X)) := by rfl

/-- Multi-level encoder composition $\Phi_0 \circ \Phi_1 \circ \dots \circ \Phi_L$. -/
def encode {M : ℕ → Type u} {cEnc cOut : ℕ → ℕ} (U : MultiLevelUNet M cEnc cOut) :
    ∀ L : ℕ, (Fin (cEnc L) → M L) → (Fin U.cB → M 0)
  | 0, X => U.phi0 X
  | L + 1, X => U.encode L (U.phiSucc L X)
@[simp, grind =] theorem encode_zero {M : ℕ → Type u} {cEnc cOut : ℕ → ℕ}
    (U : MultiLevelUNet M cEnc cOut) (X : Fin (cEnc 0) → M 0) : U.encode 0 X = U.phi0 X := by rfl
@[simp, grind =] theorem encode_succ {M : ℕ → Type u} {cEnc cOut : ℕ → ℕ}
    (U : MultiLevelUNet M cEnc cOut) (L : ℕ) (X : Fin (cEnc (L + 1)) → M (L + 1)) :
    U.encode (L + 1) X = U.encode L (U.phiSucc L X) := by rfl

/-- Layerwise continuity predicate for a `MultiLevelUNet`. -/
def HasContinuousLayers {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    {cEnc cOut : ℕ → ℕ} (U : MultiLevelUNet M cEnc cOut) : Prop :=
  Continuous U.phi0 ∧ Continuous U.psi0 ∧
    (∀ j : ℕ, Continuous (U.phiSucc j)) ∧ (∀ j : ℕ, Continuous (U.psiSucc j))
@[grind =] theorem hasContinuousLayers_iff {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    {cEnc cOut : ℕ → ℕ} {U : MultiLevelUNet M cEnc cOut} :
    U.HasContinuousLayers ↔
      Continuous U.phi0 ∧ Continuous U.psi0 ∧
        (∀ j : ℕ, Continuous (U.phiSucc j)) ∧ (∀ j : ℕ, Continuous (U.psiSucc j)) := by rfl

/-- **Inductive continuity of multi-level U-Net evaluation**: if all base and inter-level encoder
and decoder maps are continuous, then `U.eval L` is continuous for every depth `L : ℕ`. -/
theorem continuous_eval {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    {cEnc cOut : ℕ → ℕ} (U : MultiLevelUNet M cEnc cOut)
    (hphi0 : Continuous U.phi0) (hpsi0 : Continuous U.psi0)
    (hphi : ∀ j : ℕ, Continuous (U.phiSucc j)) (hpsi : ∀ j : ℕ, Continuous (U.psiSucc j))
    (L : ℕ) : Continuous (U.eval L) := by
  induction L with
  | zero => exact hpsi0.comp hphi0
  | succ j ih =>
    exact (hpsi j).comp (continuous_channelStack.comp ((ih.comp (hphi j)).prodMk (hphi j)))

/-- Joint continuity of `(θ, X) ↦ (U θ).eval L X` when each encoder/decoder layer is jointly
continuous in `(θ, ·)`. -/
theorem continuous_eval_param {Θ : Type*} [TopologicalSpace Θ]
    {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] {cEnc cOut : ℕ → ℕ} {cB : ℕ}
    (U : Θ → MultiLevelUNet M cEnc cOut) (hcB : ∀ θ, (U θ).cB = cB)
    (hbase : Continuous (fun p : Θ × (Fin (cEnc 0) → M 0) ↦ (U p.1).eval 0 p.2))
    (hphi : ∀ j : ℕ, Continuous (fun p : Θ × (Fin (cEnc (j + 1)) → M (j + 1)) ↦
      (U p.1).phiSucc j p.2))
    (hpsi : ∀ j : ℕ, Continuous (fun p : Θ × (Fin (cOut j + cEnc j) → M j) ↦
      (U p.1).psiSucc j p.2))
    (L : ℕ) : Continuous (fun p : Θ × (Fin (cEnc L) → M L) ↦ (U p.1).eval L p.2) := by
  let _ := hcB
  induction L with
  | zero => exact hbase
  | succ j ih =>
    exact (hpsi j).comp (continuous_fst.prodMk (continuous_channelStack.comp
      ((ih.comp (continuous_fst.prodMk (hphi j))).prodMk (hphi j))))

/-- Trainable convolutional kernel tuple `(kPhi0, kPsi0, kEnc, kDec)` for a multi-resolution
convolutional `MultiLevelUNet` on $d$-dimensional grids. -/
abbrev ConvGridKernels (d : ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ) : Type :=
  (Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ) ×
  (Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ) ×
  (∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ) ×
  (∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ)

/-- Concrete multi-resolution convolutional U-Net instantiation on structured $d$-dimensional grids
`M j = (((r : Fin d) → Fin (n j r)) → ℝ)` with encoder/bottleneck activation `σ`, per-stage decoder
activation `σDec`, kernels `(S, k*)`, and spatial pooling and upsampling operators. -/
def ofConvGrid {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    (σ : ℝ → ℝ) (σDec : ℕ → ℝ → ℝ) (S : Finset (Fin d → ℤ))
    (kPhi0 : Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ)
    (kPsi0 : Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ)
    (kEnc : ∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ)
    (pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j))
    (upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1)))
    (kDec : ∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ) :
    MultiLevelUNet (fun j ↦ ((r : Fin d) → Fin (n j r)) → ℝ) cEnc cOut where
  cB := cB
  phi0 := fun X c idx ↦ σ (convGrid S kPhi0 (n 0) X c idx)
  psi0 := fun X c idx ↦ σ (convGrid S kPsi0 (n 0) X c idx)
  phiSucc := fun j X c idx ↦ σ (pool j (convGrid S (kEnc j) (n (j + 1)) X) c idx)
  psiSucc := fun j X c idx ↦ σDec j (convGrid S (kDec j) (n (j + 1)) (upsample j X) c idx)

/-- Base bottleneck evaluation of `ofConvGrid` at level `0`. -/
@[grind =] theorem ofConvGrid_eval_zero {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    (σ : ℝ → ℝ) (σDec : ℕ → ℝ → ℝ) (S : Finset (Fin d → ℤ))
    (kPhi0 : Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ)
    (kPsi0 : Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ)
    (kEnc : ∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ)
    (pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j))
    (upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1)))
    (kDec : ∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ)
    (X : GridTensor d (cEnc 0) (n 0)) (c : Fin (cOut 0)) (idx : (r : Fin d) → Fin (n 0 r)) :
    (ofConvGrid n cEnc cOut cB σ σDec S kPhi0 kPsi0 kEnc pool upsample kDec).eval 0 X c idx =
      σ (convGrid S kPsi0 (n 0)
        (fun c' idx' ↦ σ (convGrid S kPhi0 (n 0) X c' idx')) c idx) := by rfl

@[simp, grind =] theorem ofConvGrid_phiSucc {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    (σ : ℝ → ℝ) (σDec : ℕ → ℝ → ℝ) (S : Finset (Fin d → ℤ))
    (kPhi0 : Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ)
    (kPsi0 : Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ)
    (kEnc : ∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ)
    (pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j))
    (upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1)))
    (kDec : ∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ)
    (j : ℕ) (X : GridTensor d (cEnc (j + 1)) (n (j + 1))) (c : Fin (cEnc j))
    (idx : (r : Fin d) → Fin (n j r)) :
    (ofConvGrid n cEnc cOut cB σ σDec S kPhi0 kPsi0 kEnc pool upsample kDec).phiSucc j X c idx =
      σ (pool j (convGrid S (kEnc j) (n (j + 1)) X) c idx) := by rfl

@[simp, grind =] theorem ofConvGrid_psiSucc {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    (σ : ℝ → ℝ) (σDec : ℕ → ℝ → ℝ) (S : Finset (Fin d → ℤ))
    (kPhi0 : Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ)
    (kPsi0 : Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ)
    (kEnc : ∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ)
    (pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j))
    (upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1)))
    (kDec : ∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ)
    (j : ℕ) (X : GridTensor d (cOut j + cEnc j) (n j)) (c : Fin (cOut (j + 1)))
    (idx : (r : Fin d) → Fin (n (j + 1) r)) :
    (ofConvGrid n cEnc cOut cB σ σDec S kPhi0 kPsi0 kEnc pool upsample kDec).psiSucc j X c idx =
      σDec j (convGrid S (kDec j) (n (j + 1)) (upsample j X) c idx) := by rfl

/-- Layerwise continuity of `MultiLevelUNet.ofConvGrid` whenever `σ`, `σDec`, `pool`, and `upsample`
are continuous. -/
theorem hasContinuousLayers_ofConvGrid {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {σDec : ℕ → ℝ → ℝ} (hσDec : ∀ j, Continuous (σDec j))
    (S : Finset (Fin d → ℤ))
    (kPhi0 : Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ)
    (kPsi0 : Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ)
    (kEnc : ∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ)
    {pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j)}
    (hpool : ∀ j, Continuous (pool j))
    {upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1))}
    (hupsample : ∀ j, Continuous (upsample j))
    (kDec : ∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ) :
    HasContinuousLayers
      (ofConvGrid n cEnc cOut cB σ σDec S kPhi0 kPsi0 kEnc pool upsample kDec) := by
  refine ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦ hσ.comp ((continuous_apply idx).comp
      ((continuous_apply c).comp (continuous_convGrid S kPhi0 (n 0))))
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦ hσ.comp ((continuous_apply idx).comp
      ((continuous_apply c).comp (continuous_convGrid S kPsi0 (n 0))))
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦ hσ.comp ((continuous_apply idx).comp
      ((continuous_apply c).comp ((hpool j).comp (continuous_convGrid S (kEnc j) (n (j + 1))))))
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦ (hσDec j).comp ((continuous_apply idx).comp
      ((continuous_apply c).comp ((continuous_convGrid S (kDec j) (n (j + 1))).comp (hupsample j))))

/-- Every multi-resolution convolutional U-Net built via `MultiLevelUNet.ofConvGrid` from
continuous `σ`, `σDec`, `pool`, and `upsample` evaluates continuously at every depth `L : ℕ`. -/
theorem continuous_eval_ofConvGrid {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {σDec : ℕ → ℝ → ℝ} (hσDec : ∀ j, Continuous (σDec j))
    (S : Finset (Fin d → ℤ))
    (kPhi0 : Fin cB → Fin (cEnc 0) → (Fin d → ℤ) → ℝ)
    (kPsi0 : Fin (cOut 0) → Fin cB → (Fin d → ℤ) → ℝ)
    (kEnc : ∀ j : ℕ, Fin (cEnc j) → Fin (cEnc (j + 1)) → (Fin d → ℤ) → ℝ)
    {pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j)}
    (hpool : ∀ j, Continuous (pool j))
    {upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1))}
    (hupsample : ∀ j, Continuous (upsample j))
    (kDec : ∀ j : ℕ, Fin (cOut (j + 1)) → Fin (cOut j + cEnc j) → (Fin d → ℤ) → ℝ) (L : ℕ) :
    Continuous
      ((ofConvGrid n cEnc cOut cB σ σDec S kPhi0 kPsi0 kEnc pool upsample kDec).eval L) := by
  have hcont := hasContinuousLayers_ofConvGrid n cEnc cOut cB hσ hσDec S kPhi0 kPsi0 kEnc hpool
    hupsample kDec
  exact continuous_eval _ hcont.1 hcont.2.1 hcont.2.2.1 hcont.2.2.2 L

/-- Two-channel Euclidean preconditioner `(v, d_h) ↦ z` induced by a depth-`L` U-Net on spatial
node domains `ι j` with `cEnc L = 2`, `cOut L = 1`, and node bijection `e : Fin Nh ≃ ι L`. -/
def toEuclidPrecond {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    (U : MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut) (L : ℕ)
    (hcEnc : cEnc L = 2) (hcOut : cOut L = 1) {Nh : ℕ} (e : Fin Nh ≃ ι L)
    (vd : EuclideanSpace ℝ (Fin Nh) × EuclideanSpace ℝ (Fin Nh)) : EuclideanSpace ℝ (Fin Nh) :=
  let inpL : Fin (cEnc L) → ι L → ℝ := fun c idx ↦
    if c.cast hcEnc = 0 then vd.1.ofLp (e.symm idx) else vd.2.ofLp (e.symm idx)
  WithLp.toLp 2 fun k ↦ U.eval L inpL ((0 : Fin 1).cast hcOut.symm) (e k)
theorem toEuclidPrecond_def {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    (U : MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut) (L : ℕ)
    (hcEnc : cEnc L = 2) (hcOut : cOut L = 1) {Nh : ℕ} (e : Fin Nh ≃ ι L)
    (vd : EuclideanSpace ℝ (Fin Nh) × EuclideanSpace ℝ (Fin Nh)) :
    U.toEuclidPrecond L hcEnc hcOut e vd =
      WithLp.toLp 2 fun k ↦
        U.eval L (fun c idx ↦
          if c.cast hcEnc = 0 then vd.1.ofLp (e.symm idx) else vd.2.ofLp (e.symm idx))
          ((0 : Fin 1).cast hcOut.symm) (e k) := by rfl

/-- Continuity of `MultiLevelUNet.toEuclidPrecond` whenever `U` has continuous layers. -/
theorem continuous_toEuclidPrecond {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    {U : MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut} (L : ℕ)
    (hU : U.HasContinuousLayers) (hcEnc : cEnc L = 2) (hcOut : cOut L = 1)
    {Nh : ℕ} (e : Fin Nh ≃ ι L) : Continuous (U.toEuclidPrecond L hcEnc hcOut e) := by
  rcases hasContinuousLayers_iff.mp hU with ⟨hphi0, hpsi0, hphi, hpsi⟩
  have hinp : Continuous (fun vd : EuclideanSpace ℝ (Fin Nh) × EuclideanSpace ℝ (Fin Nh) ↦
      (fun c : Fin (cEnc L) ↦ fun idx : ι L ↦
        if c.cast hcEnc = 0 then vd.1.ofLp (e.symm idx) else vd.2.ofLp (e.symm idx))) := by
    refine continuous_pi fun c ↦ continuous_pi fun idx ↦ ?_
    by_cases hc : c.cast hcEnc = 0 <;> simp only [hc, ↓reduceIte]
    · exact (continuous_apply (e.symm idx)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply (e.symm idx)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have heval : Continuous (U.eval L) := U.continuous_eval hphi0 hpsi0 hphi hpsi L
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  exact (continuous_apply (e k)).comp
    ((continuous_apply ((0 : Fin 1).cast hcOut.symm)).comp (heval.comp hinp))

/-- Continuity of `θ ↦ (U θ).toEuclidPrecond L hcEnc hcOut e vd` when `(θ, X) ↦ (U θ).eval L X`
is jointly continuous. -/
theorem continuous_toEuclidPrecond_theta {Θ : Type*} [TopologicalSpace Θ]
    {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    (U : Θ → MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut) (L : ℕ)
    (heval : Continuous (fun p : Θ × (Fin (cEnc L) → ι L → ℝ) ↦ (U p.1).eval L p.2))
    (hcEnc : cEnc L = 2) (hcOut : cOut L = 1) {Nh : ℕ} (e : Fin Nh ≃ ι L)
    (vd : EuclideanSpace ℝ (Fin Nh) × EuclideanSpace ℝ (Fin Nh)) :
    Continuous (fun θ : Θ ↦ (U θ).toEuclidPrecond L hcEnc hcOut e vd) := by
  let inpL : Fin (cEnc L) → ι L → ℝ := fun c idx ↦
    if c.cast hcEnc = 0 then vd.1.ofLp (e.symm idx) else vd.2.ofLp (e.symm idx)
  have hout : Continuous (fun θ : Θ ↦ (U θ).eval L inpL ((0 : Fin 1).cast hcOut.symm)) :=
    (continuous_apply ((0 : Fin 1).cast hcOut.symm)).comp
      (heval.comp (continuous_id.prodMk (continuous_const (y := inpL))))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ (continuous_apply (e k)).comp hout)

/-- Joint continuity in kernel tuple and input tensor for `ofConvGrid`. -/
theorem continuous_eval_ofConvGrid_param {d : ℕ} (n : ℕ → Fin d → ℕ) (cEnc cOut : ℕ → ℕ) (cB : ℕ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) {σDec : ℕ → ℝ → ℝ} (hσDec : ∀ j, Continuous (σDec j))
    (S : Finset (Fin d → ℤ))
    {pool : ∀ j : ℕ, GridTensor d (cEnc j) (n (j + 1)) → GridTensor d (cEnc j) (n j)}
    (hpool : ∀ j, Continuous (pool j))
    {upsample : ∀ j : ℕ,
      GridTensor d (cOut j + cEnc j) (n j) → GridTensor d (cOut j + cEnc j) (n (j + 1))}
    (hupsample : ∀ j, Continuous (upsample j)) (L : ℕ) :
    Continuous (fun p : ConvGridKernels d cEnc cOut cB × GridTensor d (cEnc L) (n L) ↦
      (ofConvGrid n cEnc cOut cB σ σDec S p.1.1 p.1.2.1 p.1.2.2.1 pool upsample
        p.1.2.2.2).eval L p.2) := by
  let U : ConvGridKernels d cEnc cOut cB →
      MultiLevelUNet (fun j ↦ ((r : Fin d) → Fin (n j r)) → ℝ) cEnc cOut :=
    fun θ ↦ ofConvGrid n cEnc cOut cB σ σDec S θ.1 θ.2.1 θ.2.2.1 pool upsample θ.2.2.2
  have hk0 : Continuous (fun θ : ConvGridKernels d cEnc cOut cB ↦ θ.1) := by fun_prop
  have hkpsi0 : Continuous (fun θ : ConvGridKernels d cEnc cOut cB ↦ θ.2.1) := by fun_prop
  have hkenc : ∀ j, Continuous (fun θ : ConvGridKernels d cEnc cOut cB ↦ θ.2.2.1 j) :=
    fun _ ↦ by fun_prop
  have hkdec : ∀ j, Continuous (fun θ : ConvGridKernels d cEnc cOut cB ↦ θ.2.2.2 j) :=
    fun _ ↦ by fun_prop
  have hphi0 : Continuous (fun p : ConvGridKernels d cEnc cOut cB × GridTensor d (cEnc 0) (n 0) ↦
      (U p.1).phi0 p.2) :=
    continuous_pi fun c ↦ continuous_pi fun idx ↦ hσ.comp ((continuous_apply idx).comp
      ((continuous_apply c).comp ((continuous_convGrid_uncurried S (n 0)).comp
        ((hk0.comp continuous_fst).prodMk continuous_snd))))
  have hpsi0 : Continuous (fun p : ConvGridKernels d cEnc cOut cB × GridTensor d cB (n 0) ↦
      (U p.1).psi0 p.2) :=
    continuous_pi fun c ↦ continuous_pi fun idx ↦ hσ.comp ((continuous_apply idx).comp
      ((continuous_apply c).comp ((continuous_convGrid_uncurried S (n 0)).comp
        ((hkpsi0.comp continuous_fst).prodMk continuous_snd))))
  have hbase : Continuous (fun p : ConvGridKernels d cEnc cOut cB × GridTensor d (cEnc 0) (n 0) ↦
      (U p.1).eval 0 p.2) := hpsi0.comp (continuous_fst.prodMk hphi0)
  have hphi : ∀ j, Continuous
      (fun p : ConvGridKernels d cEnc cOut cB × GridTensor d (cEnc (j + 1)) (n (j + 1)) ↦
        (U p.1).phiSucc j p.2) := fun j ↦
    continuous_pi fun c ↦ continuous_pi fun idx ↦ hσ.comp ((continuous_apply idx).comp
      ((continuous_apply c).comp ((hpool j).comp ((continuous_convGrid_uncurried S (n (j + 1))).comp
        (((hkenc j).comp continuous_fst).prodMk continuous_snd)))))
  have hpsi : ∀ j, Continuous
      (fun p : ConvGridKernels d cEnc cOut cB × GridTensor d (cOut j + cEnc j) (n j) ↦
        (U p.1).psiSucc j p.2) := fun j ↦
    continuous_pi fun c ↦ continuous_pi fun idx ↦ (hσDec j).comp ((continuous_apply idx).comp
      ((continuous_apply c).comp ((continuous_convGrid_uncurried S (n (j + 1))).comp
        (((hkdec j).comp continuous_fst).prodMk ((hupsample j).comp continuous_snd)))))
  exact continuous_eval_param U (fun _ ↦ rfl) hbase hphi hpsi L

end MultiLevelUNet

/-- Parameterized U-Net hypothesis space
$\mathcal{H} = \{\mathcal{U}_L(\cdot; \theta)\}_{\theta \in \Theta}$ of two-channel Euclidean
preconditioners over a trainable parameter domain `Θ`. -/
def unetHypothesisSet {Θ : Type*} {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    (arch : Θ → MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut) (L : ℕ)
    (hcEnc : cEnc L = 2) (hcOut : cOut L = 1) {Nh : ℕ} (e : Fin Nh ≃ ι L) :
    Set (EuclideanSpace ℝ (Fin Nh) × EuclideanSpace ℝ (Fin Nh) → EuclideanSpace ℝ (Fin Nh)) :=
  Set.range fun θ : Θ ↦ (arch θ).toEuclidPrecond L hcEnc hcOut e
theorem unetHypothesisSet_def {Θ : Type*} {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    (arch : Θ → MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut) (L : ℕ)
    (hcEnc : cEnc L = 2) (hcOut : cOut L = 1) {Nh : ℕ} (e : Fin Nh ≃ ι L) :
    unetHypothesisSet arch L hcEnc hcOut e =
      Set.range fun θ : Θ ↦ (arch θ).toEuclidPrecond L hcEnc hcOut e := by rfl

/-- Every parameterized family of layerwise-continuous U-Nets defines a hypothesis space contained
in `{P | Continuous P}`. -/
theorem unetHypothesisSet_subset_continuous {Θ : Type*} {ι : ℕ → Type*} {cEnc cOut : ℕ → ℕ}
    {arch : Θ → MultiLevelUNet (fun j ↦ ι j → ℝ) cEnc cOut} (L : ℕ)
    (hcont : ∀ θ : Θ, (arch θ).HasContinuousLayers)
    (hcEnc : cEnc L = 2) (hcOut : cOut L = 1) {Nh : ℕ} (e : Fin Nh ≃ ι L) :
    unetHypothesisSet arch L hcEnc hcOut e ⊆ {P | Continuous P} := by
  rintro _ ⟨θ, rfl⟩; exact MultiLevelUNet.continuous_toEuclidPrecond L (hcont θ) hcEnc hcOut e

end MultiLevelUNetTheory

end Papers.arxiv_2505_08491

end
