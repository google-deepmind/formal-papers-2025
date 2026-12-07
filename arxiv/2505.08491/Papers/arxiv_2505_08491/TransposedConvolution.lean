module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2505_08491.ConvolutionAndUNet

/-!
# Affine Grid Convolutions and Trainable $d$-Dimensional Transposed Grid Convolutions

Per-channel affine grid convolutions and trainable stride-$s$ $d$-dimensional transposed lattice
and grid convolutions underlying the convolutional and upsampling layers of Section 4.2
(Fig. 3, Table 1) of Dimola, Franco, and Zunino (`arXiv:2505.08491v1`):

1. **Affine zero-padded grid convolutions (`convGridAffine`)**:
   multi-channel $d$-dimensional grid convolution with per-channel affine bias `b : Fin cOut → ℝ`,
   zero-bias reduction to `convGrid`, input continuity (`continuous_convGridAffine`), and joint
   continuity in `((k, b), X)` (`continuous_convGridAffine_uncurried`).
2. **Stride-$s$ transposed lattice and finite-grid convolutions (`convTransposeLattice`,
   `convTransposeGrid`, `convTransposeGridCLM`, `convTransposeGridAffine`)**:
   multi-channel transposed convolution on `Fin d → ℤ` and zero-padded finite grids
   `GridTensor d cIn nCoarse → GridTensor d cOut nFine`, linearity in the coarse input tensor,
   bundled continuous linear map `convTransposeGridCLM`, per-channel affine bias extension
   `convTransposeGridAffine`, and joint continuity in kernel weights, channel biases, and coarse
   input tensors (`continuous_convTransposeGrid_uncurried`,
   `continuous_convTransposeGridAffine_uncurried`).

## Main declarations

- `convGridAffine`, `convGridAffine_apply`, `convGridAffine_zero_bias`,
  `continuous_convGridAffine`, `continuous_convGridAffine_uncurried`.
- `convTransposeLattice`, `convTransposeGrid`, `convTransposeGrid_add_right`,
  `convTransposeGrid_smul_right`, `continuous_convTransposeGrid_uncurried`,
  `continuous_convTransposeGrid`, `convTransposeGridCLM`.
- `convTransposeGridAffine`, `convTransposeGridAffine_apply`, `convTransposeGridAffine_zero_bias`,
  `continuous_convTransposeGridAffine`, `continuous_convTransposeGridAffine_uncurried`.

## Source correspondence

- `preprint.tex` (`arXiv:2505.08491v1`):
  - Section 4.2, lines 503–510, Fig. 3, and Table 1 (`Conv.` and `Trasp. conv. + Skip` stages):
    `convGridAffine`, `convTransposeLattice`, `convTransposeGrid`, `convTransposeGridCLM`,
    `convTransposeGridAffine`, `continuous_convGridAffine_uncurried`,
    `continuous_convTransposeGridAffine_uncurried`.
-/

public section

namespace Papers.arxiv_2505_08491

/-! ### 1. Affine Zero-Padded Multi-Channel Grid Convolutions (Section 4.2) -/

section AffineAndTransposedConvolution

private lemma continuous_finset_sum_grid {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Multi-channel $d$-dimensional zero-padded grid convolution with per-channel affine bias
`b : Fin cOut → ℝ`. -/
def convGridAffine {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ) (n : Fin d → ℕ)
    (X : GridTensor d cIn n) : GridTensor d cOut n :=
  fun i idx ↦ convGrid S k n X i idx + b i

theorem convGridAffine_def {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ) (n : Fin d → ℕ)
    (X : GridTensor d cIn n) :
    convGridAffine S k b n X = fun i idx ↦ convGrid S k n X i idx + b i := by rfl

@[simp, grind =] theorem convGridAffine_apply {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ) (n : Fin d → ℕ)
    (X : GridTensor d cIn n) (i : Fin cOut) (idx : (r : Fin d) → Fin (n r)) :
    convGridAffine S k b n X i idx = convGrid S k n X i idx + b i := by rfl

@[simp, grind =] theorem convGridAffine_zero_bias {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (n : Fin d → ℕ) (X : GridTensor d cIn n) :
    convGridAffine S k 0 n X = convGrid S k n X := by
  ext i idx; simp [convGridAffine_apply]

/-- Continuity of `convGridAffine S k b n` in the input grid tensor. -/
theorem continuous_convGridAffine {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ) (n : Fin d → ℕ) :
    Continuous (convGridAffine S k b n) :=
  continuous_pi fun i ↦ continuous_pi fun idx ↦
    ((continuous_apply idx).comp ((continuous_apply i).comp (continuous_convGrid S k n))).add
      continuous_const

/-- Joint continuity of `((k, b), X) ↦ convGridAffine S k b n X` in kernel weights, channel biases,
and input grid tensor. -/
theorem continuous_convGridAffine_uncurried {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    (n : Fin d → ℕ) :
    Continuous (fun p : ((Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × (Fin cOut → ℝ)) ×
        GridTensor d cIn n ↦
      convGridAffine S p.1.1 p.1.2 n p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun idx ↦ ?_
  have hconv : Continuous (fun p : ((Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × (Fin cOut → ℝ)) ×
      GridTensor d cIn n ↦ convGrid S p.1.1 n p.2 i idx) :=
    (continuous_apply idx).comp ((continuous_apply i).comp
      ((continuous_convGrid_uncurried S n).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hbias : Continuous (fun p : ((Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × (Fin cOut → ℝ)) ×
      GridTensor d cIn n ↦ p.1.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  exact hconv.add hbias

/-! ### 2. Stride-$s$ Transposed Lattice and Grid Convolutions (Table 1) -/

/-- Multi-channel $d$-dimensional transposed discrete convolution on `Fin d → ℤ` with upsampling
factor `stride : ℕ` and finite kernel window `S : Finset (Fin d → ℤ)`. -/
def convTransposeLattice {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (X : Fin cIn → (Fin d → ℤ) → ℝ) (i : Fin cOut) (p : Fin d → ℤ) : ℝ :=
  ∑ j : Fin cIn, ∑ q ∈ S,
    if ∀ r : Fin d, (p r - q r) % (stride : ℤ) = 0 then
      k i j q * X j (fun r ↦ (p r - q r) / (stride : ℤ))
    else 0

theorem convTransposeLattice_def {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convTransposeLattice stride S k X = fun i p ↦
      ∑ j : Fin cIn, ∑ q ∈ S,
        if ∀ r : Fin d, (p r - q r) % (stride : ℤ) = 0 then
          k i j q * X j (fun r ↦ (p r - q r) / (stride : ℤ))
        else 0 := by rfl

@[simp, grind =] theorem convTransposeLattice_apply {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (X : Fin cIn → (Fin d → ℤ) → ℝ) (i : Fin cOut) (p : Fin d → ℤ) :
    convTransposeLattice stride S k X i p =
      ∑ j : Fin cIn, ∑ q ∈ S,
        if ∀ r : Fin d, (p r - q r) % (stride : ℤ) = 0 then
          k i j q * X j (fun r ↦ (p r - q r) / (stride : ℤ))
        else 0 := by rfl

@[simp, grind =] theorem convTransposeLattice_zero_right {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) :
    convTransposeLattice stride S k (0 : Fin cIn → (Fin d → ℤ) → ℝ) = 0 := by
  ext i p; simp [convTransposeLattice_apply]

/-- Zero-padded $d$-dimensional transposed grid convolution upsampling `GridTensor d cIn nCoarse`
to `GridTensor d cOut nFine` with factor `stride` and kernel `(S, k)`. -/
def convTransposeGrid {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse) : GridTensor d cOut nFine :=
  restrictGrid nFine (convTransposeLattice stride S k (extendZero X))

theorem convTransposeGrid_def {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (nCoarse nFine : Fin d → ℕ)
    (X : GridTensor d cIn nCoarse) :
    convTransposeGrid stride S k nCoarse nFine X =
      restrictGrid nFine (convTransposeLattice stride S k (extendZero X)) := by rfl

@[simp, grind =] theorem convTransposeGrid_zero_right {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (nCoarse nFine : Fin d → ℕ) :
    convTransposeGrid stride S k nCoarse nFine (0 : GridTensor d cIn nCoarse) = 0 := by
  ext i idx; simp [convTransposeGrid_def]

/-- Additivity of `convTransposeGrid` in the coarse input tensor `X`. -/
theorem convTransposeGrid_add_right {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (nCoarse nFine : Fin d → ℕ)
    (X Y : GridTensor d cIn nCoarse) :
    convTransposeGrid stride S k nCoarse nFine (X + Y) =
      convTransposeGrid stride S k nCoarse nFine X +
        convTransposeGrid stride S k nCoarse nFine Y := by
  ext i idx
  simp only [convTransposeGrid_def, restrictGrid_apply, convTransposeLattice_apply,
    extendZero_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

/-- Scalar homogeneity of `convTransposeGrid` in the coarse input tensor `X`. -/
theorem convTransposeGrid_smul_right {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (nCoarse nFine : Fin d → ℕ)
    (a : ℝ) (X : GridTensor d cIn nCoarse) :
    convTransposeGrid stride S k nCoarse nFine (a • X) =
      a • convTransposeGrid stride S k nCoarse nFine X := by
  ext i idx
  simp only [convTransposeGrid_def, restrictGrid_apply, convTransposeLattice_apply,
    extendZero_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

/-- Joint continuity of `(k, X) ↦ convTransposeGrid stride S k nCoarse nFine X`. -/
theorem continuous_convTransposeGrid_uncurried {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (nCoarse nFine : Fin d → ℕ) :
    Continuous (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn nCoarse ↦
      convTransposeGrid stride S p.1 nCoarse nFine p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun idx ↦ ?_
  simp only [convTransposeGrid_def, restrictGrid_apply, convTransposeLattice_apply]
  refine continuous_finset_sum_grid _ fun j _ ↦ continuous_finset_sum_grid _ fun q _ ↦ ?_
  by_cases hdiv : ∀ r : Fin d, (((idx r : ℕ) : ℤ) - q r) % (stride : ℤ) = 0
  · have heq : (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn nCoarse ↦
        if ∀ r : Fin d, (((idx r : ℕ) : ℤ) - q r) % (stride : ℤ) = 0 then
          p.1 i j q * extendZero p.2 j (fun r ↦ (((idx r : ℕ) : ℤ) - q r) / (stride : ℤ))
        else 0) =
        fun p ↦ p.1 i j q *
          extendZero p.2 j (fun r ↦ (((idx r : ℕ) : ℤ) - q r) / (stride : ℤ)) :=
      funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hdiv h
    rw [heq]
    have hk : Continuous
        (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn nCoarse ↦
          p.1 i j q) := by fun_prop
    have hx : Continuous
        (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn nCoarse ↦
          extendZero p.2 j (fun r ↦ (((idx r : ℕ) : ℤ) - q r) / (stride : ℤ))) :=
      (continuous_apply (fun r ↦ (((idx r : ℕ) : ℤ) - q r) / (stride : ℤ))).comp
        ((continuous_apply j).comp (continuous_extendZero.comp continuous_snd))
    exact hk.mul hx
  · have heq : (fun p : (Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × GridTensor d cIn nCoarse ↦
        if ∀ r : Fin d, (((idx r : ℕ) : ℤ) - q r) % (stride : ℤ) = 0 then
          p.1 i j q * extendZero p.2 j (fun r ↦ (((idx r : ℕ) : ℤ) - q r) / (stride : ℤ))
        else 0) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hdiv
    rw [heq]
    exact continuous_const

/-- Continuity of `convTransposeGrid stride S k nCoarse nFine` for fixed kernel `k`. -/
theorem continuous_convTransposeGrid {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (nCoarse nFine : Fin d → ℕ) :
    Continuous (convTransposeGrid stride S k nCoarse nFine) :=
  (continuous_convTransposeGrid_uncurried stride S nCoarse nFine).comp
    (continuous_const.prodMk continuous_id)

/-- Bundled continuous linear map `GridTensor d cIn nCoarse →L[ℝ] GridTensor d cOut nFine` induced
by transposed grid convolution with fixed `(stride, S, k)`. -/
def convTransposeGridCLM {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (nCoarse nFine : Fin d → ℕ) :
    GridTensor d cIn nCoarse →L[ℝ] GridTensor d cOut nFine where
  toFun := convTransposeGrid stride S k nCoarse nFine
  map_add' := convTransposeGrid_add_right stride S k nCoarse nFine
  map_smul' := convTransposeGrid_smul_right stride S k nCoarse nFine
  cont := continuous_convTransposeGrid stride S k nCoarse nFine

@[simp, grind =] theorem convTransposeGridCLM_apply {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse) :
    convTransposeGridCLM stride S k nCoarse nFine X =
      convTransposeGrid stride S k nCoarse nFine X := by rfl

/-- Multi-channel $d$-dimensional transposed grid convolution with per-channel affine bias
`b : Fin cOut → ℝ`. -/
def convTransposeGridAffine {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse) : GridTensor d cOut nFine :=
  fun i idx ↦ convTransposeGrid stride S k nCoarse nFine X i idx + b i

theorem convTransposeGridAffine_def {d cIn cOut : ℕ} (stride : ℕ) (S : Finset (Fin d → ℤ))
    (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse) :
    convTransposeGridAffine stride S k b nCoarse nFine X =
      fun i idx ↦ convTransposeGrid stride S k nCoarse nFine X i idx + b i := by rfl

@[simp, grind =] theorem convTransposeGridAffine_apply {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse)
    (i : Fin cOut) (idx : (r : Fin d) → Fin (nFine r)) :
    convTransposeGridAffine stride S k b nCoarse nFine X i idx =
      convTransposeGrid stride S k nCoarse nFine X i idx + b i := by rfl

@[simp, grind =] theorem convTransposeGridAffine_zero_bias {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse) :
    convTransposeGridAffine stride S k 0 nCoarse nFine X =
      convTransposeGrid stride S k nCoarse nFine X := by
  ext i idx; simp [convTransposeGridAffine_apply]

/-- Continuity of `convTransposeGridAffine stride S k b nCoarse nFine` in the input tensor. -/
theorem continuous_convTransposeGridAffine {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (k : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) (b : Fin cOut → ℝ)
    (nCoarse nFine : Fin d → ℕ) :
    Continuous (convTransposeGridAffine stride S k b nCoarse nFine) :=
  continuous_pi fun i ↦ continuous_pi fun idx ↦
    ((continuous_apply idx).comp
      ((continuous_apply i).comp (continuous_convTransposeGrid stride S k nCoarse nFine))).add
      continuous_const

/-- Joint continuity of `((k, b), X) ↦ convTransposeGridAffine stride S k b nCoarse nFine X` in
transposed-convolution weights, channel biases, and coarse input tensor. -/
theorem continuous_convTransposeGridAffine_uncurried {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) (nCoarse nFine : Fin d → ℕ) :
    Continuous (fun p : ((Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × (Fin cOut → ℝ)) ×
        GridTensor d cIn nCoarse ↦
      convTransposeGridAffine stride S p.1.1 p.1.2 nCoarse nFine p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun idx ↦ ?_
  have hconv : Continuous (fun p : ((Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × (Fin cOut → ℝ)) ×
      GridTensor d cIn nCoarse ↦
        convTransposeGrid stride S p.1.1 nCoarse nFine p.2 i idx) :=
    (continuous_apply idx).comp ((continuous_apply i).comp
      ((continuous_convTransposeGrid_uncurried stride S nCoarse nFine).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hbias : Continuous (fun p : ((Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ) × (Fin cOut → ℝ)) ×
      GridTensor d cIn nCoarse ↦ p.1.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  exact hconv.add hbias

end AffineAndTransposedConvolution

end Papers.arxiv_2505_08491

end
