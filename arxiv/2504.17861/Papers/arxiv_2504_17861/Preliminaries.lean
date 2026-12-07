module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Hamidreza Afshin, "Efficient iterative techniques for solving tensor problems
   with the T-product", arXiv:2504.17861v1, https://arxiv.org/abs/2504.17861. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Third-Order Tensor Basics, Mode-3 DFT, `bdiag`/`bcirc`, `unfold`/`fold`, and the T-Product

First half of Sections 1 and 2 of *Efficient iterative techniques for solving tensor problems
with the T-product* (`arXiv:2504.17861v1`), covering order-`d` and third-order tensors on
`EuclideanSpace`, slices and tubes, standard basis tensors, the DFT matrix and mode-3 FFT/IFFT,
`bdiag` and `bcirc`, `unfold`/`fold`, the T-product and its half-spectrum FFT algorithm, and
T-product ring/module identities.

## Main declarations

- **Tensors, slices, tubes, and basis tensors**: `TensorD`, `IsSquareDims`, `Tensor3`,
  `tensor3OfFn`, `horizontalSlice`, `lateralSlice`, `frontalSlice`, `tube`, `tensor3OfSlices`,
  `basisTensor3`, `toComplex3`.
- **Mode-3 DFT/FFT, block-diagonal, and block-circulant**: `dftRoot`, `dftMatrix`, `fft3`,
  `ifft3`, `fft3Real`, `bdiag`, `bcirc`.
- **Unfolding, T-product, and half-spectrum FFT algorithm**: `unfold3`, `fold3`, `unfold3Equiv`,
  `tProd`, `algo1FreqSlices`, `algo1TProd`, `algo1TProd_eq_tProd`, `tProd_add`, `add_tProd`,
  `tProd_assoc`.

## Source correspondence

- `Revised-Final.tex`:
  - Section 1 (lines 91–103): `TensorD`, `IsSquareDims`, `Tensor3`, `horizontalSlice`,
    `lateralSlice`, `frontalSlice`, `tube`, `basisTensor3`.
  - Section 2, Definition 2.1 (lines 117–158): `dftRoot`, `dftMatrix`, `fft3`, `ifft3`,
    `fft3Real`, `bdiag`, `bcirc`.
  - Section 2, Definition 2.2 (lines 160–171): `unfold3`, `fold3`, `unfold3Equiv`.
  - Section 2, Definition 2.3 & Algorithm 1 (lines 172–199): `tProd`,
    `eq_tProd_iff_bdiag_fft3Real`, `algo1FreqSlices`, `algo1TProd`, `algo1TProd_eq_tProd`.
  - Section 2, Lemma 2.4 (lines 203–217): `tProd_add`, `add_tProd`, `tProd_assoc`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2504_17861

/-! ### Section 1: Order-`d` and third-order tensors, slices, tubes, and basis tensors -/

/-- Order-`d` tensor over `𝔽` with dimension tuple `dims : Fin d → ℕ`. -/
abbrev TensorD (𝔽 : Type*) {d : ℕ} (dims : Fin d → ℕ) : Type _ :=
  EuclideanSpace 𝔽 ((j : Fin d) → Fin (dims j))

/-- A dimension tuple `dims : Fin d → ℕ` is square of size `n` if every mode equals `n`. -/
def IsSquareDims {d : ℕ} (dims : Fin d → ℕ) (n : ℕ) : Prop := ∀ j, dims j = n
/-- Unfolding characterization of `IsSquareDims`. -/
theorem isSquareDims_def {d : ℕ} (dims : Fin d → ℕ) (n : ℕ) :
    IsSquareDims dims n ↔ ∀ j, dims j = n := Iff.rfl
/-- Characterization of `IsSquareDims`. -/
@[grind =] theorem isSquareDims_iff {d : ℕ} {dims : Fin d → ℕ} {n : ℕ} :
    IsSquareDims dims n ↔ ∀ j, dims j = n := Iff.rfl

/-- Third-order tensor of size `n₁ × n₂ × n₃` over `R` on `EuclideanSpace`. -/
abbrev Tensor3 (R : Type*) (n₁ n₂ n₃ : ℕ) : Type _ :=
  EuclideanSpace R (Fin n₁ × Fin n₂ × Fin n₃)

/-- Extensionality for third-order tensors entrywise over `(i, j, k)`. -/
@[ext] theorem tensor3_ext {R : Type*} {n₁ n₂ n₃ : ℕ} {C D : Tensor3 R n₁ n₂ n₃}
    (h : ∀ (i : Fin n₁) (j : Fin n₂) (k : Fin n₃), C (i, j, k) = D (i, j, k)) : C = D :=
  PiLp.ext fun ⟨i, j, k⟩ ↦ h i j k

/-- Construct a third-order tensor `Tensor3 R n₁ n₂ n₃` from a three-argument entry function. -/
def tensor3OfFn {R : Type*} {n₁ n₂ n₃ : ℕ} (f : Fin n₁ → Fin n₂ → Fin n₃ → R) :
    Tensor3 R n₁ n₂ n₃ := WithLp.toLp 2 (fun p ↦ f p.1 p.2.1 p.2.2)
/-- Unfolding equation for `tensor3OfFn`. -/
theorem tensor3OfFn_def {R : Type*} {n₁ n₂ n₃ : ℕ} (f : Fin n₁ → Fin n₂ → Fin n₃ → R) :
    tensor3OfFn f = WithLp.toLp 2 (fun p ↦ f p.1 p.2.1 p.2.2) := by rfl
/-- Entry evaluation of `tensor3OfFn f` at `(i, j, k)`. -/
@[simp, grind =] theorem tensor3OfFn_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (f : Fin n₁ → Fin n₂ → Fin n₃ → R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    tensor3OfFn f (i, j, k) = f i j k := by rfl
/-- Zero compatibility of `tensor3OfFn`. -/
@[simp] theorem tensor3OfFn_zero {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} :
    tensor3OfFn (fun (_ : Fin n₁) (_ : Fin n₂) (_ : Fin n₃) ↦ (0 : R)) = 0 := by rfl
/-- Additivity of `tensor3OfFn`. -/
theorem tensor3OfFn_add {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (f g : Fin n₁ → Fin n₂ → Fin n₃ → R) :
    tensor3OfFn (fun i j k ↦ f i j k + g i j k) = tensor3OfFn f + tensor3OfFn g := by rfl
/-- Subtraction compatibility of `tensor3OfFn`. -/
theorem tensor3OfFn_sub {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (f g : Fin n₁ → Fin n₂ → Fin n₃ → R) :
    tensor3OfFn (fun i j k ↦ f i j k - g i j k) = tensor3OfFn f - tensor3OfFn g := by rfl
/-- Negation compatibility of `tensor3OfFn`. -/
theorem tensor3OfFn_neg {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (f : Fin n₁ → Fin n₂ → Fin n₃ → R) :
    tensor3OfFn (fun i j k ↦ -f i j k) = -tensor3OfFn f := by rfl
/-- Scalar-multiplication compatibility of `tensor3OfFn`. -/
theorem tensor3OfFn_smul {S R : Type*} [SMul S R] {n₁ n₂ n₃ : ℕ}
    (c : S) (f : Fin n₁ → Fin n₂ → Fin n₃ → R) :
    tensor3OfFn (fun i j k ↦ c • f i j k) = c • tensor3OfFn f := by rfl

/-- The `i`-th horizontal slice `C(i, :, :)` of a third-order tensor `C`. -/
def horizontalSlice {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (i : Fin n₁) :
    Matrix (Fin n₂) (Fin n₃) R := Matrix.of fun j k ↦ C (i, j, k)
/-- Unfolding equation for `horizontalSlice`. -/
theorem horizontalSlice_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (i : Fin n₁) :
    horizontalSlice C i = Matrix.of fun j k ↦ C (i, j, k) := by rfl
/-- Entry evaluation of `horizontalSlice`. -/
@[simp, grind =] theorem horizontalSlice_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    horizontalSlice C i j k = C (i, j, k) := by rfl

/-- The `j`-th lateral slice `C(:, j, :)` of a third-order tensor `C`. -/
def lateralSlice {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (j : Fin n₂) :
    Matrix (Fin n₁) (Fin n₃) R := Matrix.of fun i k ↦ C (i, j, k)
/-- Unfolding equation for `lateralSlice`. -/
theorem lateralSlice_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (j : Fin n₂) :
    lateralSlice C j = Matrix.of fun i k ↦ C (i, j, k) := by rfl
/-- Entry evaluation of `lateralSlice`. -/
@[simp, grind =] theorem lateralSlice_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (j : Fin n₂) (i : Fin n₁) (k : Fin n₃) :
    lateralSlice C j i k = C (i, j, k) := by rfl

/-- The `k`-th frontal slice `C(:, :, k)` (denoted `C^{(k)}`) of a third-order tensor `C`. -/
def frontalSlice {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) :
    Matrix (Fin n₁) (Fin n₂) R := Matrix.of fun i j ↦ C (i, j, k)
/-- Unfolding equation for `frontalSlice`. -/
theorem frontalSlice_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice C k = Matrix.of fun i j ↦ C (i, j, k) := by rfl
/-- Entry evaluation of `frontalSlice`. -/
@[simp, grind =] theorem frontalSlice_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    frontalSlice C k i j = C (i, j, k) := by rfl

/-- The mode-3 tube fiber `C(i, j, :)` of a third-order tensor `C`. -/
def tube {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (i : Fin n₁) (j : Fin n₂) :
    Fin n₃ → R := fun k ↦ C (i, j, k)
/-- Unfolding equation for `tube`. -/
theorem tube_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) (i : Fin n₁) (j : Fin n₂) :
    tube C i j = fun k ↦ C (i, j, k) := by rfl
/-- Entry evaluation of `tube`. -/
@[simp, grind =] theorem tube_apply {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) : tube C i j k = C (i, j, k) := by rfl

/-- Assemble a third-order tensor from its `Fin n₃`-indexed family of frontal slices. -/
def tensor3OfSlices {R : Type*} {n₁ n₂ n₃ : ℕ}
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) : Tensor3 R n₁ n₂ n₃ :=
  tensor3OfFn fun i j k ↦ S k i j
/-- Unfolding equation for `tensor3OfSlices`. -/
theorem tensor3OfSlices_def {R : Type*} {n₁ n₂ n₃ : ℕ}
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    tensor3OfSlices S = tensor3OfFn fun i j k ↦ S k i j := by rfl
/-- Entry evaluation of `tensor3OfSlices`. -/
@[simp, grind =] theorem tensor3OfSlices_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    tensor3OfSlices S (i, j, k) = S k i j := by rfl
/-- Frontal slice of `tensor3OfSlices S` recovers `S k`. -/
@[simp] theorem frontalSlice_tensor3OfSlices {R : Type*} {n₁ n₂ n₃ : ℕ}
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) :
    frontalSlice (tensor3OfSlices S) k = S k := by ext i j; rfl
/-- Reassembling the frontal slices of `C` recovers `C`. -/
@[simp] theorem tensor3OfSlices_frontalSlice {R : Type*} {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) : tensor3OfSlices (frontalSlice C) = C := by ext i j k; rfl
/-- Frontal slice of the zero tensor is the zero matrix. -/
@[simp] theorem frontalSlice_zero {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (k : Fin n₃) :
    frontalSlice (0 : Tensor3 R n₁ n₂ n₃) k = 0 := by ext i j; rfl
/-- Additivity of `frontalSlice`. -/
theorem frontalSlice_add {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (C D : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (C + D) k = frontalSlice C k + frontalSlice D k := by ext i j; rfl
/-- Subtraction compatibility of `frontalSlice`. -/
theorem frontalSlice_sub {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (C D : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (C - D) k = frontalSlice C k - frontalSlice D k := by ext i j; rfl
/-- Negation compatibility of `frontalSlice`. -/
theorem frontalSlice_neg {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) : frontalSlice (-C) k = -frontalSlice C k := by
  ext i j; rfl
/-- Scalar-multiplication compatibility of `frontalSlice`. -/
theorem frontalSlice_smul {S R : Type*} [SMul S R] {n₁ n₂ n₃ : ℕ}
    (c : S) (C : Tensor3 R n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (c • C) k = c • frontalSlice C k := by ext i j; rfl
/-- Two third-order tensors are equal if and only if all of their frontal slices agree. -/
theorem frontalSlice_ext_iff {R : Type*} {n₁ n₂ n₃ : ℕ} {C D : Tensor3 R n₁ n₂ n₃} :
    C = D ↔ ∀ k : Fin n₃, frontalSlice C k = frontalSlice D k :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ tensor3_ext fun i j k ↦ congrFun (congrFun (h k) i) j⟩

/-- Standard basis tensor `E_{i₁ i₂ i₃}` with `1` at `(i₁, i₂, i₃)` and `0` elsewhere. -/
def basisTensor3 {R : Type*} [Zero R] [One R] {n₁ n₂ n₃ : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) : Tensor3 R n₁ n₂ n₃ :=
  tensor3OfFn fun j₁ j₂ j₃ ↦ if j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃ then 1 else 0
/-- Unfolding equation for `basisTensor3`. -/
theorem basisTensor3_def {R : Type*} [Zero R] [One R] {n₁ n₂ n₃ : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) :
    (basisTensor3 i₁ i₂ i₃ : Tensor3 R n₁ n₂ n₃) =
      tensor3OfFn fun j₁ j₂ j₃ ↦ if j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃ then 1 else 0 := by rfl
/-- Entry evaluation of `basisTensor3`. -/
@[simp, grind =] theorem basisTensor3_apply {R : Type*} [Zero R] [One R] {n₁ n₂ n₃ : ℕ}
    (i₁ j₁ : Fin n₁) (i₂ j₂ : Fin n₂) (i₃ j₃ : Fin n₃) :
    (basisTensor3 i₁ i₂ i₃ : Tensor3 R n₁ n₂ n₃) (j₁, j₂, j₃) =
      if j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃ then 1 else 0 := by rfl

/-- Inner product of `C` with `basisTensor3 i₁ i₂ i₃` on the right extracts `C (i₁, i₂, i₃)`. -/
@[simp] theorem inner_basisTensor3_right {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) :
    ⟪C, basisTensor3 i₁ i₂ i₃⟫_ℝ = C (i₁, i₂, i₃) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (i₁, i₂, i₃)]
  · simp
  · rintro ⟨j₁, j₂, j₃⟩ _ hne
    have hnot : ¬ (j₁ = i₁ ∧ j₂ = i₂ ∧ j₃ = i₃) := by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp [basisTensor3_apply, hnot]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Inner product of `basisTensor3 i₁ i₂ i₃` with `C` on the left extracts `C (i₁, i₂, i₃)`. -/
@[simp] theorem inner_basisTensor3_left {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃) :
    ⟪basisTensor3 i₁ i₂ i₃, C⟫_ℝ = C (i₁, i₂, i₃) := by
  rw [real_inner_comm, inner_basisTensor3_right]

/-- A real third-order tensor orthogonal to all standard basis tensors is zero. -/
theorem eq_zero_of_forall_inner_basisTensor3 {n₁ n₂ n₃ : ℕ} {C : Tensor3 ℝ n₁ n₂ n₃}
    (h : ∀ (i₁ : Fin n₁) (i₂ : Fin n₂) (i₃ : Fin n₃), ⟪C, basisTensor3 i₁ i₂ i₃⟫_ℝ = 0) :
    C = 0 := by ext i₁ i₂ i₃; simpa using h i₁ i₂ i₃

/-- Embed a real third-order tensor entrywise into `Tensor3 ℂ n₁ n₂ n₃`. -/
def toComplex3 {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) : Tensor3 ℂ n₁ n₂ n₃ :=
  tensor3OfFn fun i j k ↦ (C (i, j, k) : ℂ)
/-- Unfolding equation for `toComplex3`. -/
theorem toComplex3_def {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    toComplex3 C = tensor3OfFn fun i j k ↦ (C (i, j, k) : ℂ) := by rfl
/-- Entry evaluation of `toComplex3`. -/
@[simp, grind =] theorem toComplex3_apply {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) : toComplex3 C (i, j, k) = (C (i, j, k) : ℂ) := by rfl
/-- Frontal slices commute with `toComplex3` via `Complex.ofReal`. -/
@[simp] theorem frontalSlice_toComplex3 {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (toComplex3 C) k = (frontalSlice C k).map Complex.ofReal := by ext i j; rfl
/-- `toComplex3` is injective. -/
theorem toComplex3_injective {n₁ n₂ n₃ : ℕ} : Function.Injective (@toComplex3 n₁ n₂ n₃) := by
  intro C D h; ext i j k; exact Complex.ofReal_injective (congrArg (fun X ↦ X (i, j, k)) h)
/-- Injectivity iff for `toComplex3`. -/
@[simp] theorem toComplex3_inj {n₁ n₂ n₃ : ℕ} {C D : Tensor3 ℝ n₁ n₂ n₃} :
    toComplex3 C = toComplex3 D ↔ C = D := toComplex3_injective.eq_iff
/-- Zero preservation of `toComplex3`. -/
@[simp] theorem toComplex3_zero {n₁ n₂ n₃ : ℕ} :
    toComplex3 (0 : Tensor3 ℝ n₁ n₂ n₃) = 0 := by ext i j k; simp
/-- Additivity of `toComplex3`. -/
theorem toComplex3_add {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    toComplex3 (C + D) = toComplex3 C + toComplex3 D := by ext i j k; simp
/-- Subtraction preservation of `toComplex3`. -/
theorem toComplex3_sub {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    toComplex3 (C - D) = toComplex3 C - toComplex3 D := by ext i j k; simp
/-- Negation preservation of `toComplex3`. -/
theorem toComplex3_neg {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    toComplex3 (-C) = -toComplex3 C := by ext i j k; simp
/-- Real scalar-multiplication compatibility of `toComplex3`. -/
theorem toComplex3_smul {n₁ n₂ n₃ : ℕ} (r : ℝ) (C : Tensor3 ℝ n₁ n₂ n₃) :
    toComplex3 (r • C) = (r : ℂ) • toComplex3 C := by ext i j k; simp

/-! ### Section 2: DFT matrix, mode-3 FFT/IFFT, `bdiag`, and `bcirc` -/

/-- Primitive `n`-th root of unity `ϑ = exp(-2πi / n)` for the unnormalized DFT matrix. -/
noncomputable def dftRoot (n : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / (n : ℂ)))
/-- Unfolding equation for `dftRoot`. -/
theorem dftRoot_def (n : ℕ) :
    dftRoot n = Complex.exp (-(2 * Real.pi * Complex.I / (n : ℂ))) := by rfl

/-- The unnormalized `n × n` DFT matrix `F_n` with `(j, k)`-entry `dftRoot n ^ (j * k)`. -/
noncomputable def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (j k : Fin n) ↦ dftRoot n ^ ((j : ℕ) * (k : ℕ))
/-- Unfolding equation for `dftMatrix`. -/
theorem dftMatrix_def (n : ℕ) :
    dftMatrix n = Matrix.of fun (j k : Fin n) ↦ dftRoot n ^ ((j : ℕ) * (k : ℕ)) := by rfl
/-- Entry evaluation of `dftMatrix`. -/
@[simp, grind =] theorem dftMatrix_apply (n : ℕ) (j k : Fin n) :
    dftMatrix n j k = dftRoot n ^ ((j : ℕ) * (k : ℕ)) := by rfl
/-- Exponential form of the `(j, k)`-entry of `dftMatrix n`. -/
theorem dftMatrix_apply_exp (n : ℕ) (j k : Fin n) :
    dftMatrix n j k = Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ))) := by
  rw [dftMatrix_apply, dftRoot_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Relation between `dftMatrix n` and `(Matrix.posDFTMatrix n)ᴴ` for all `n`. -/
theorem dftMatrix_eq_sqrt_smul_conjTranspose_posDFTMatrix (n : ℕ) :
    dftMatrix n = (Real.sqrt n : ℂ) • (Matrix.posDFTMatrix n)ᴴ := by
  ext j k
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fin.pos j)))
  rw [dftMatrix_apply_exp, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.posDFTMatrix_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, smul_eq_mul,
    mul_inv_cancel_left₀ hsqrt_ne]
  congr 1; simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]; ring

/-- Symmetry of the DFT matrix: `(dftMatrix n)ᵀ = dftMatrix n`. -/
@[simp] theorem dftMatrix_transpose (n : ℕ) : (dftMatrix n)ᵀ = dftMatrix n := by
  ext j k; simp [dftMatrix_apply, mul_comm]

/-- Orthogonality relation `(dftMatrix n)ᴴ * dftMatrix n = n • 1`. -/
theorem dftMatrix_conjTranspose_mul_self (n : ℕ) :
    (dftMatrix n)ᴴ * dftMatrix n = (n : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn.ne'⟩
    rw [dftMatrix_eq_sqrt_smul_conjTranspose_posDFTMatrix, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.posDFTMatrix_mul_conjTranspose_self, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Orthogonality relation `dftMatrix n * (dftMatrix n)ᴴ = n • 1`. -/
theorem dftMatrix_mul_conjTranspose_self (n : ℕ) :
    dftMatrix n * (dftMatrix n)ᴴ = (n : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn.ne'⟩
    rw [dftMatrix_eq_sqrt_smul_conjTranspose_posDFTMatrix, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.posDFTMatrix_conjTranspose_mul_self, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- Normalized DFT matrix `(√n)⁻¹ • dftMatrix n` belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem unitary_inv_sqrt_smul_dftMatrix (n : ℕ) :
    ((Real.sqrt n : ℂ)⁻¹ • dftMatrix n) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Unitary.mem_iff.mpr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : NeZero n := ⟨hn.ne'⟩
    have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
    rw [dftMatrix_eq_sqrt_smul_conjTranspose_posDFTMatrix, smul_smul, inv_mul_cancel₀ hsqrt_ne,
      one_smul, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (Matrix.posDFTMatrix_mem_unitaryGroup n)

/-- Inverse formula `(dftMatrix n)⁻¹ = n⁻¹ • (dftMatrix n)ᴴ`. -/
theorem dftMatrix_inv (n : ℕ) :
    (dftMatrix n)⁻¹ = ((n : ℂ)⁻¹) • (dftMatrix n)ᴴ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose_self, smul_smul, inv_mul_cancel₀ hnne,
      one_smul]

/-- `dftMatrix n` is invertible (`IsUnit`). -/
theorem isUnit_dftMatrix (n : ℕ) : IsUnit (dftMatrix n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim (dftMatrix 0) 1 ▸ isUnit_one
  · have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul : dftMatrix n * (((n : ℂ)⁻¹) • (dftMatrix n)ᴴ) = 1 := by
      rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose_self, smul_smul, inv_mul_cancel₀ hnne,
        one_smul]
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩

private lemma dftRoot_pow_self {n : ℕ} (hn : 0 < n) : dftRoot n ^ n = 1 := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [dftRoot_def, ← Complex.exp_nat_mul, show (n : ℂ) * -(2 * Real.pi * Complex.I / (n : ℂ)) =
      -(2 * Real.pi * Complex.I) by field_simp [hnne],
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma dftMatrix_add_right {n : ℕ} (k r s : Fin n) :
    dftMatrix n k (r + s) = dftMatrix n k r * dftMatrix n k s := by
  have hpow : (dftRoot n ^ (k : ℕ)) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, dftRoot_pow_self (Fin.pos k), one_pow]
  simp only [dftMatrix_apply, pow_mul]
  by_cases hrs : (r : ℕ) + (s : ℕ) < n
  · rw [show ((r + s : Fin n) : ℕ) = (r : ℕ) + (s : ℕ) by rw [Fin.val_add, Nat.mod_eq_of_lt hrs],
      pow_add]
  · have hr := r.isLt; have hs := s.isLt
    have hval : ((r + s : Fin n) : ℕ) + n = (r : ℕ) + (s : ℕ) := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (not_lt.mp hrs), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← pow_add, ← hval, pow_add, hpow, mul_one]

private lemma star_dftMatrix_apply {n : ℕ} (k m : Fin n) :
    star (dftMatrix n k m) = dftMatrix n (-k) m := by
  have : NeZero n := ⟨(Fin.pos k).ne'⟩
  have hpos (q : Fin n) :
      dftMatrix n q m = (Real.sqrt n : ℂ) * star (Matrix.posDFTMatrix n q m) := by
    rw [dftMatrix_eq_sqrt_smul_conjTranspose_posDFTMatrix, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    congr 2; exact congrFun (congrFun (Matrix.transpose_posDFTMatrix n) q) m
  rw [hpos k, hpos (-k), star_mul', star_star, RCLike.star_def, Complex.conj_ofReal,
    ← RCLike.star_def, Matrix.star_posDFTMatrix_apply, neg_neg]

/-- Conjugating a `(k, m)`-entry of `dftMatrix n` negates the column index `m ↦ -m`. -/
theorem dftMatrix_neg_right {n : ℕ} (k m : Fin n) :
    dftMatrix n k (-m) = star (dftMatrix n k m) := by
  have hsymm (a b : Fin n) : dftMatrix n a b = dftMatrix n b a :=
    congrFun (congrFun (dftMatrix_transpose n).symm a) b
  rw [hsymm k (-m), ← star_dftMatrix_apply, hsymm m k]

/-- Mode-3 forward discrete Fourier transform `fft(C, [], 3)` on complex third-order tensors. -/
noncomputable def fft3 {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) : Tensor3 ℂ n₁ n₂ n₃ :=
  tensor3OfFn fun i j k ↦ (dftMatrix n₃ *ᵥ tube C i j) k
/-- Unfolding equation for `fft3`. -/
theorem fft3_def {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) :
    fft3 C = tensor3OfFn fun i j k ↦ (dftMatrix n₃ *ᵥ tube C i j) k := by rfl
/-- Entry evaluation of `fft3`. -/
@[simp, grind =] theorem fft3_apply {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    fft3 C (i, j, k) = (dftMatrix n₃ *ᵥ tube C i j) k := by rfl

/-- Mode-3 inverse discrete Fourier transform `ifft(C, [], 3)` on complex third-order tensors. -/
noncomputable def ifft3 {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) : Tensor3 ℂ n₁ n₂ n₃ :=
  tensor3OfFn fun i j k ↦ ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ tube C i j) k
/-- Unfolding equation for `ifft3`. -/
theorem ifft3_def {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) :
    ifft3 C = tensor3OfFn fun i j k ↦ ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ tube C i j) k := by rfl
/-- Entry evaluation of `ifft3`. -/
@[simp, grind =] theorem ifft3_apply {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    ifft3 C (i, j, k) = ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ tube C i j) k := by rfl

/-- Mode-3 forward discrete Fourier transform on real third-order tensors `fft(C, [], 3)`. -/
noncomputable def fft3Real {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) : Tensor3 ℂ n₁ n₂ n₃ :=
  fft3 (toComplex3 C)
/-- Unfolding equation for `fft3Real`. -/
theorem fft3Real_def {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    fft3Real C = fft3 (toComplex3 C) := by rfl
/-- Entry evaluation of `fft3Real`. -/
@[simp, grind =] theorem fft3Real_apply {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    fft3Real C (i, j, k) = (dftMatrix n₃ *ᵥ tube (toComplex3 C) i j) k := by rfl

/-- Left inverse `ifft3 (fft3 C) = C`. -/
@[simp] theorem ifft3_fft3 {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) :
    ifft3 (fft3 C) = C := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · ext i j k; exact k.elim0
  · have hnne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₃.ne'
    ext i j k
    change ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ (dftMatrix n₃ *ᵥ tube C i j)) k = C (i, j, k)
    rw [Matrix.mulVec_mulVec, Matrix.smul_mul, dftMatrix_conjTranspose_mul_self, smul_smul,
      inv_mul_cancel₀ hnne, one_smul, Matrix.one_mulVec, tube_apply]

/-- Right inverse `fft3 (ifft3 C) = C`. -/
@[simp] theorem fft3_ifft3 {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) :
    fft3 (ifft3 C) = C := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · ext i j k; exact k.elim0
  · have hnne : (n₃ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₃.ne'
    ext i j k
    change (dftMatrix n₃ *ᵥ ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ tube C i j)) k = C (i, j, k)
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, dftMatrix_mul_conjTranspose_self, smul_smul,
      inv_mul_cancel₀ hnne, one_smul, Matrix.one_mulVec, tube_apply]

/-- `fft3` is injective. -/
theorem fft3_injective {n₁ n₂ n₃ : ℕ} : Function.Injective (@fft3 n₁ n₂ n₃) :=
  Function.LeftInverse.injective ifft3_fft3
/-- `fft3Real` is injective. -/
theorem fft3Real_injective {n₁ n₂ n₃ : ℕ} :
    Function.Injective (@fft3Real n₁ n₂ n₃) := fft3_injective.comp toComplex3_injective

/-- Zero preservation of `fft3`. -/
@[simp] theorem fft3_zero {n₁ n₂ n₃ : ℕ} : fft3 (0 : Tensor3 ℂ n₁ n₂ n₃) = 0 := by
  ext i j k; change (dftMatrix n₃ *ᵥ 0) k = 0; simp
/-- Additivity of `fft3`. -/
theorem fft3_add {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℂ n₁ n₂ n₃) :
    fft3 (C + D) = fft3 C + fft3 D := by
  ext i j k; have ht : tube (C + D) i j = tube C i j + tube D i j := by rfl
  simp [ht, Matrix.mulVec_add]
/-- Subtraction preservation of `fft3`. -/
theorem fft3_sub {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℂ n₁ n₂ n₃) :
    fft3 (C - D) = fft3 C - fft3 D := by
  ext i j k; have ht : tube (C - D) i j = tube C i j - tube D i j := by rfl
  simp [ht, Matrix.mulVec_sub]
/-- Negation preservation of `fft3`. -/
theorem fft3_neg {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) : fft3 (-C) = -fft3 C := by
  ext i j k; change (dftMatrix n₃ *ᵥ (-tube C i j)) k = -(dftMatrix n₃ *ᵥ tube C i j) k
  simp [Matrix.mulVec_neg]
/-- Scalar-multiplication compatibility of `fft3`. -/
theorem fft3_smul {n₁ n₂ n₃ : ℕ} (c : ℂ) (C : Tensor3 ℂ n₁ n₂ n₃) :
    fft3 (c • C) = c • fft3 C := by
  ext i j k; have ht : tube (c • C) i j = c • tube C i j := rfl; simp [ht, Matrix.mulVec_smul]

/-- Zero preservation of `ifft3`. -/
@[simp] theorem ifft3_zero {n₁ n₂ n₃ : ℕ} : ifft3 (0 : Tensor3 ℂ n₁ n₂ n₃) = 0 := by
  ext i j k; change ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ 0) k = 0; simp
/-- Additivity of `ifft3`. -/
theorem ifft3_add {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℂ n₁ n₂ n₃) :
    ifft3 (C + D) = ifft3 C + ifft3 D := by
  ext i j k; have ht : tube (C + D) i j = tube C i j + tube D i j := by rfl
  simp [ht, Matrix.mulVec_add]
/-- Subtraction preservation of `ifft3`. -/
theorem ifft3_sub {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℂ n₁ n₂ n₃) :
    ifft3 (C - D) = ifft3 C - ifft3 D := by
  ext i j k; have ht : tube (C - D) i j = tube C i j - tube D i j := by rfl
  simp [ht, Matrix.mulVec_sub]
/-- Negation preservation of `ifft3`. -/
theorem ifft3_neg {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) : ifft3 (-C) = -ifft3 C := by
  ext i j k
  change ((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ (-tube C i j)) k =
    -((((n₃ : ℂ)⁻¹) • (dftMatrix n₃)ᴴ) *ᵥ tube C i j) k
  simp [Matrix.mulVec_neg]
/-- Scalar-multiplication compatibility of `ifft3`. -/
theorem ifft3_smul {n₁ n₂ n₃ : ℕ} (c : ℂ) (C : Tensor3 ℂ n₁ n₂ n₃) :
    ifft3 (c • C) = c • ifft3 C := by
  ext i j k; have ht : tube (c • C) i j = c • tube C i j := rfl; simp [ht, Matrix.mulVec_smul]

/-- Zero preservation of `fft3Real`. -/
@[simp] theorem fft3Real_zero {n₁ n₂ n₃ : ℕ} : fft3Real (0 : Tensor3 ℝ n₁ n₂ n₃) = 0 := by
  rw [fft3Real_def, toComplex3_zero, fft3_zero]
/-- Additivity of `fft3Real`. -/
theorem fft3Real_add {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    fft3Real (C + D) = fft3Real C + fft3Real D := by
  rw [fft3Real_def, toComplex3_add, fft3_add]; rfl
/-- Subtraction preservation of `fft3Real`. -/
theorem fft3Real_sub {n₁ n₂ n₃ : ℕ} (C D : Tensor3 ℝ n₁ n₂ n₃) :
    fft3Real (C - D) = fft3Real C - fft3Real D := by
  rw [fft3Real_def, toComplex3_sub, fft3_sub]; rfl
/-- Negation preservation of `fft3Real`. -/
theorem fft3Real_neg {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) :
    fft3Real (-C) = -fft3Real C := by rw [fft3Real_def, toComplex3_neg, fft3_neg]; rfl
/-- Real scalar-multiplication compatibility of `fft3Real`. -/
theorem fft3Real_smul {n₁ n₂ n₃ : ℕ} (r : ℝ) (C : Tensor3 ℝ n₁ n₂ n₃) :
    fft3Real (r • C) = (r : ℂ) • fft3Real C := by rw [fft3Real_def, toComplex3_smul, fft3_smul]; rfl

/-- Frontal slice expansion of `fft3 C` as a DFT-weighted sum of frontal slices of `C`. -/
theorem frontalSlice_fft3_eq_sum {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℂ n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (fft3 C) k = ∑ m : Fin n₃, dftMatrix n₃ k m • frontalSlice C m := by
  ext i j; simp [Matrix.sum_apply, Matrix.mulVec, dotProduct]

/-- Conjugate symmetry of Fourier slices of a real tensor. -/
theorem frontalSlice_fft3Real_neg {n₁ n₂ n₃ : ℕ} (C : Tensor3 ℝ n₁ n₂ n₃) (k : Fin n₃) :
    frontalSlice (fft3Real C) (-k) = (frontalSlice (fft3Real C) k).map star := by
  ext i j
  simp only [frontalSlice_apply, fft3Real_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
    tube_apply, toComplex3_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← RCLike.star_def, star_dftMatrix_apply]

/-- Block-diagonal matrix `bdiag(C)` formed from the frontal slices of `C`. -/
def bdiag {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) R := Matrix.blockDiagRect (frontalSlice C)
/-- Unfolding equation for `bdiag`. -/
theorem bdiag_def {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    bdiag C = Matrix.blockDiagRect (frontalSlice C) := by rfl
/-- Entry evaluation of `bdiag`. -/
@[simp, grind =] theorem bdiag_apply {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (p : Fin n₃) (i : Fin n₁) (q : Fin n₃) (j : Fin n₂) :
    bdiag C (p, i) (q, j) = if p = q then C (i, j, p) else 0 := by rfl
/-- `bdiag` is injective for all dimensions. -/
theorem bdiag_injective {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} :
    Function.Injective (@bdiag R _ n₁ n₂ n₃) := by
  intro C D h; ext i j k; simpa [bdiag_apply] using congrFun (congrFun h (k, i)) (k, j)
/-- Zero preservation of `bdiag`. -/
@[simp] theorem bdiag_zero {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} :
    bdiag (0 : Tensor3 R n₁ n₂ n₃) = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [bdiag_apply, Matrix.zero_apply]
  change (if p = q then (0 : R) else 0) = 0
  rw [ite_self]
/-- Additivity of `bdiag`. -/
theorem bdiag_add {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C D : Tensor3 R n₁ n₂ n₃) :
    bdiag (C + D) = bdiag C + bdiag D := by
  rw [bdiag_def, bdiag_def, bdiag_def, ← Matrix.blockDiagRect_add]; rfl
/-- Subtraction compatibility of `bdiag`. -/
theorem bdiag_sub {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C D : Tensor3 R n₁ n₂ n₃) :
    bdiag (C - D) = bdiag C - bdiag D := by
  rw [bdiag_def, bdiag_def, bdiag_def, ← Matrix.blockDiagRect_sub]; rfl
/-- Negation compatibility of `bdiag`. -/
theorem bdiag_neg {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    bdiag (-C) = -bdiag C := by rw [bdiag_def, bdiag_def, ← Matrix.blockDiagRect_neg]; rfl
/-- Scalar-multiplication compatibility of `bdiag`. -/
theorem bdiag_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {n₁ n₂ n₃ : ℕ}
    (s : S) (C : Tensor3 R n₁ n₂ n₃) : bdiag (s • C) = s • bdiag C := by
  rw [bdiag_def, bdiag_def, ← Matrix.blockDiagRect_smul]; rfl
/-- Blockwise multiplication of two `bdiag` matrices. -/
@[simp] theorem bdiag_mul {R : Type*} [NonUnitalNonAssocSemiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    bdiag C * bdiag D = bdiag (tensor3OfSlices fun k ↦ frontalSlice C k * frontalSlice D k) := by
  rw [bdiag_def, bdiag_def, Matrix.blockDiagRect_mul, bdiag_def]; rfl
/-- Transpose of `bdiag C` transposes each frontal slice block. -/
@[simp] theorem bdiag_transpose {R : Type*} [Zero R] {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    (bdiag C)ᵀ = bdiag (tensor3OfSlices fun k ↦ (frontalSlice C k)ᵀ) := by
  rw [bdiag_def, Matrix.blockDiagRect_transpose, bdiag_def]; rfl
/-- Conjugate transpose of `bdiag C` conjugate-transposes each frontal slice block. -/
@[simp] theorem bdiag_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R] {n₁ n₂ n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) :
    (bdiag C)ᴴ = bdiag (tensor3OfSlices fun k ↦ (frontalSlice C k)ᴴ) := by
  rw [bdiag_def, Matrix.blockDiagRect_conjTranspose, bdiag_def]; rfl

/-- Block-circulant matrix `bcirc(C)` generated by the frontal slices of `C`. -/
def bcirc {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) R := Matrix.blockCirculant (frontalSlice C)
/-- Unfolding equation for `bcirc`. -/
theorem bcirc_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    bcirc C = Matrix.blockCirculant (frontalSlice C) := by rfl
/-- Entry evaluation of `bcirc`. -/
@[simp, grind =] theorem bcirc_apply {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃)
    (p : Fin n₃) (i : Fin n₁) (q : Fin n₃) (j : Fin n₂) :
    bcirc C (p, i) (q, j) = C (i, j, p - q) := by rfl
/-- `bcirc` is injective for all dimensions (including `n₃ = 0`). -/
theorem bcirc_injective {R : Type*} {n₁ n₂ n₃ : ℕ} : Function.Injective (@bcirc R n₁ n₂ n₃) := by
  intro C D h
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · ext i j k; exact k.elim0
  · have : NeZero n₃ := ⟨hn₃.ne'⟩; ext i j k
    simpa [bcirc_apply] using congrFun (congrFun h (k, i)) (0, j)
/-- Zero preservation of `bcirc`. -/
@[simp] theorem bcirc_zero {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} :
    bcirc (0 : Tensor3 R n₁ n₂ n₃) = 0 := by rfl
/-- Additivity of `bcirc`. -/
theorem bcirc_add {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C D : Tensor3 R n₁ n₂ n₃) :
    bcirc (C + D) = bcirc C + bcirc D := by rfl
/-- Subtraction compatibility of `bcirc`. -/
theorem bcirc_sub {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C D : Tensor3 R n₁ n₂ n₃) :
    bcirc (C - D) = bcirc C - bcirc D := by rfl
/-- Negation compatibility of `bcirc`. -/
theorem bcirc_neg {R : Type*} [AddCommGroup R] {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    bcirc (-C) = -bcirc C := by rfl
/-- Scalar-multiplication compatibility of `bcirc`. -/
theorem bcirc_smul {S R : Type*} [SMul S R] {n₁ n₂ n₃ : ℕ} (s : S) (C : Tensor3 R n₁ n₂ n₃) :
    bcirc (s • C) = s • bcirc C := by rfl

/-! ### Section 2 (cont.): `unfold3`, `fold3`, `tProd`, Algorithm 1, and T-product algebra -/

/-- Mode-3 block-column unfolding `unfold(C)` of size `(n₃ × n₁) × n₂`. -/
def unfold3 {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    Matrix (Fin n₃ × Fin n₁) (Fin n₂) R := Matrix.of fun p j ↦ C (p.2, j, p.1)
/-- Unfolding equation for `unfold3`. -/
theorem unfold3_def {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    unfold3 C = Matrix.of fun p j ↦ C (p.2, j, p.1) := by rfl
/-- Entry evaluation of `unfold3`. -/
@[simp, grind =] theorem unfold3_apply {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) : unfold3 C (k, i) j = C (i, j, k) := by rfl

/-- Inverse operator `fold(M)` reshaping an `(n₃ × n₁) × n₂` matrix back to `Tensor3`. -/
def fold3 {R : Type*} {n₁ n₂ n₃ : ℕ} (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) R) :
    Tensor3 R n₁ n₂ n₃ := tensor3OfFn fun i j k ↦ M (k, i) j
/-- Unfolding equation for `fold3`. -/
theorem fold3_def {R : Type*} {n₁ n₂ n₃ : ℕ} (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) R) :
    fold3 M = tensor3OfFn fun i j k ↦ M (k, i) j := by rfl
/-- Entry evaluation of `fold3`. -/
@[simp, grind =] theorem fold3_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    fold3 M (i, j, k) = M (k, i) j := by rfl
/-- `fold3` is a left inverse to `unfold3`. -/
@[simp] theorem fold3_unfold3 {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    fold3 (unfold3 C) = C := by ext i j k; rfl
/-- `unfold3` is a left inverse to `fold3`. -/
@[simp] theorem unfold3_fold3 {R : Type*} {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) R) : unfold3 (fold3 M) = M := by ext ⟨k, i⟩ j; rfl

/-- Equivalence between `Tensor3 R n₁ n₂ n₃` and `Matrix (Fin n₃ × Fin n₁) (Fin n₂) R`. -/
def unfold3Equiv (R : Type*) (n₁ n₂ n₃ : ℕ) :
    Tensor3 R n₁ n₂ n₃ ≃ Matrix (Fin n₃ × Fin n₁) (Fin n₂) R where
  toFun := unfold3
  invFun := fold3
  left_inv := fold3_unfold3
  right_inv := unfold3_fold3
/-- Forward evaluation of `unfold3Equiv`. -/
@[simp] theorem unfold3Equiv_apply {R : Type*} {n₁ n₂ n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    unfold3Equiv R n₁ n₂ n₃ C = unfold3 C := by rfl
/-- Inverse evaluation of `unfold3Equiv`. -/
@[simp] theorem unfold3Equiv_symm_apply {R : Type*} {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃ × Fin n₁) (Fin n₂) R) :
    (unfold3Equiv R n₁ n₂ n₃).symm M = fold3 M := by rfl

/-- The T-product `C ⋆ D = fold(bcirc(C) · unfold(D))` of compatible third-order tensors. -/
def tProd {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) : Tensor3 R n₁ l n₃ :=
  fold3 (bcirc C * unfold3 D)
/-- Unfolding equation for `tProd`. -/
theorem tProd_def {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    tProd C D = fold3 (bcirc C * unfold3 D) := by rfl
/-- Entrywise circular convolution formula for `tProd C D`. -/
theorem tProd_apply {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) (i : Fin n₁) (j : Fin l) (k : Fin n₃) :
    tProd C D (i, j, k) = ∑ m : Fin n₃, ∑ s : Fin n₂, C (i, s, k - m) * D (s, j, m) := by
  rw [tProd_def, fold3_apply, Matrix.mul_apply, Fintype.sum_prod_type]; rfl
/-- Frontal slices of `tProd C D` are given by circular matrix convolution of frontal slices. -/
theorem frontalSlice_tProd {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) (k : Fin n₃) :
    frontalSlice (tProd C D) k = ∑ m : Fin n₃, frontalSlice C (k - m) * frontalSlice D m := by
  ext i j; simp [tProd_apply, Matrix.sum_apply, Matrix.mul_apply]
/-- Unfolding a T-product gives `bcirc C * unfold3 D`. -/
@[simp] theorem unfold3_tProd {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    unfold3 (tProd C D) = bcirc C * unfold3 D := by rw [tProd_def, unfold3_fold3]
/-- `bcirc` is multiplicative with respect to `tProd`: `bcirc (C ⋆ D) = bcirc C * bcirc D`. -/
@[simp] theorem bcirc_tProd {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    bcirc (tProd C D) = bcirc C * bcirc D := by
  rw [bcirc_def, bcirc_def, bcirc_def, Matrix.blockCirculant_mul]
  congr 1; ext k i j; exact congrFun (congrFun (frontalSlice_tProd C D k) i) j
/-- `toComplex3` commutes with `tProd`. -/
theorem toComplex3_tProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) :
    toComplex3 (tProd C D) = tProd (toComplex3 C) (toComplex3 D) := by
  ext i j k; simp [tProd_apply]

/-- Pointwise matrix-product theorem for `fft3` frontal slices of `tProd C D`. -/
@[simp] theorem frontalSlice_fft3_tProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℂ n₁ n₂ n₃) (D : Tensor3 ℂ n₂ l n₃) (k : Fin n₃) :
    frontalSlice (fft3 (tProd C D)) k = frontalSlice (fft3 C) k * frontalSlice (fft3 D) k := by
  have : NeZero n₃ := ⟨(Fin.pos k).ne'⟩
  ext i j
  rw [frontalSlice_fft3_eq_sum, frontalSlice_fft3_eq_sum, frontalSlice_fft3_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, frontalSlice_tProd,
    Matrix.mul_apply, frontalSlice_apply, Finset.sum_mul, Finset.mul_sum]
  have hreidx (s : Fin n₃) :
      ∑ x : Fin n₃, ∑ t : Fin n₂, dftMatrix n₃ k x * (C (i, t, x - s) * D (t, j, s)) =
        ∑ r : Fin n₃, ∑ t : Fin n₂,
          dftMatrix n₃ k r * C (i, t, r) * (dftMatrix n₃ k s * D (t, j, s)) := by
    refine (Fintype.sum_equiv (Equiv.addRight s) _ _ fun r ↦ ?_).symm
    have had : (Equiv.addRight s) r = r + s := rfl
    rw [had, add_sub_cancel_right, dftMatrix_add_right]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  calc
    ∑ x : Fin n₃, ∑ x_1 : Fin n₃, ∑ i_1 : Fin n₂,
        dftMatrix n₃ k x * (C (i, i_1, x - x_1) * D (i_1, j, x_1)) =
      ∑ s : Fin n₃, ∑ x : Fin n₃, ∑ t : Fin n₂,
        dftMatrix n₃ k x * (C (i, t, x - s) * D (t, j, s)) := Finset.sum_comm
    _ = ∑ s : Fin n₃, ∑ r : Fin n₃, ∑ t : Fin n₂,
        dftMatrix n₃ k r * C (i, t, r) * (dftMatrix n₃ k s * D (t, j, s)) :=
      Finset.sum_congr rfl fun s _ ↦ hreidx s
    _ = ∑ s : Fin n₃, ∑ t : Fin n₂, ∑ r : Fin n₃,
        dftMatrix n₃ k r * C (i, t, r) * (dftMatrix n₃ k s * D (t, j, s)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : Fin n₂, ∑ s : Fin n₃, ∑ r : Fin n₃,
        dftMatrix n₃ k r * C (i, t, r) * (dftMatrix n₃ k s * D (t, j, s)) := Finset.sum_comm
    _ = ∑ t : Fin n₂, ∑ r : Fin n₃, ∑ s : Fin n₃,
        dftMatrix n₃ k r * C (i, t, r) * (dftMatrix n₃ k s * D (t, j, s)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : Fin n₂, ∑ x_1 : Fin n₃, ∑ i_1 : Fin n₃,
        dftMatrix n₃ k i_1 * C (i, x, i_1) * (dftMatrix n₃ k x_1 * D (x, j, x_1)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Pointwise matrix-product theorem for `fft3Real` frontal slices of `tProd C D`. -/
@[simp] theorem frontalSlice_fft3Real_tProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) (k : Fin n₃) :
    frontalSlice (fft3Real (tProd C D)) k =
      frontalSlice (fft3Real C) k * frontalSlice (fft3Real D) k := by
  rw [fft3Real_def, toComplex3_tProd, frontalSlice_fft3_tProd]; rfl

/-- `bdiag ∘ fft3Real` intertwines `tProd` with matrix multiplication (`C̄ · D̄`). -/
@[simp] theorem bdiag_fft3Real_tProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) :
    bdiag (fft3Real (tProd C D)) = bdiag (fft3Real C) * bdiag (fft3Real D) := by
  rw [bdiag_mul]; congr 1; rw [frontalSlice_ext_iff]; intro k
  rw [frontalSlice_fft3Real_tProd, frontalSlice_tensor3OfSlices]

/-- Fourier block-diagonal characterization of the T-product:
`E = tProd C D ↔ bdiag (fft3Real E) = bdiag (fft3Real C) * bdiag (fft3Real D)`. -/
theorem eq_tProd_iff_bdiag_fft3Real {n₁ n₂ l n₃ : ℕ}
    {C : Tensor3 ℝ n₁ n₂ n₃} {D : Tensor3 ℝ n₂ l n₃} {E : Tensor3 ℝ n₁ l n₃} :
    E = tProd C D ↔ bdiag (fft3Real E) = bdiag (fft3Real C) * bdiag (fft3Real D) := by
  rw [← bdiag_fft3Real_tProd, bdiag_injective.eq_iff, fft3Real_injective.eq_iff]

/-- Frequency-domain slice assembly for the half-spectrum FFT T-product algorithm: uses the
half-spectrum cutoff `k < n₃ / 2 + 1` (`⌈(n₃ + 1) / 2⌉`, corresponding to `1..[(n₃ + 1) / 2]`
in 1-based indexing) and conjugate reflection `(-k)` (corresponding to `n₃ - i + 2`). -/
noncomputable def algo1FreqSlices {n₁ n₂ l n₃ : ℕ}
    (C_hat : Tensor3 ℂ n₁ n₂ n₃) (D_hat : Tensor3 ℂ n₂ l n₃) : Tensor3 ℂ n₁ l n₃ :=
  tensor3OfSlices fun k ↦
    if (k : ℕ) < n₃ / 2 + 1 then frontalSlice C_hat k * frontalSlice D_hat k
    else (frontalSlice C_hat (-k) * frontalSlice D_hat (-k)).map star
/-- Unfolding equation for `algo1FreqSlices`. -/
theorem algo1FreqSlices_def {n₁ n₂ l n₃ : ℕ}
    (C_hat : Tensor3 ℂ n₁ n₂ n₃) (D_hat : Tensor3 ℂ n₂ l n₃) :
    algo1FreqSlices C_hat D_hat =
      tensor3OfSlices fun k ↦
        if (k : ℕ) < n₃ / 2 + 1 then frontalSlice C_hat k * frontalSlice D_hat k
        else (frontalSlice C_hat (-k) * frontalSlice D_hat (-k)).map star := by rfl

/-- Half-spectrum FFT T-product taking the real part of `ifft3 (algo1FreqSlices ...)`. -/
noncomputable def algo1TProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) : Tensor3 ℝ n₁ l n₃ :=
  tensor3OfFn fun i j k ↦ (ifft3 (algo1FreqSlices (fft3Real C) (fft3Real D)) (i, j, k)).re
/-- Unfolding equation for `algo1TProd`. -/
theorem algo1TProd_def {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) :
    algo1TProd C D =
      tensor3OfFn fun i j k ↦ (ifft3 (algo1FreqSlices (fft3Real C) (fft3Real D)) (i, j, k)).re := by
  rfl

/-- By conjugate symmetry of `fft3Real`, `algo1FreqSlices` equals `fft3Real (tProd C D)`. -/
theorem algo1FreqSlices_eq_fft3Real_tProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) :
    algo1FreqSlices (fft3Real C) (fft3Real D) = fft3Real (tProd C D) := by
  rw [frontalSlice_ext_iff]; intro k
  rw [algo1FreqSlices_def, frontalSlice_tensor3OfSlices, frontalSlice_fft3Real_tProd]
  split_ifs with hk
  · rfl
  · rw [frontalSlice_fft3Real_neg, frontalSlice_fft3Real_neg]; ext i j; simp [Matrix.mul_apply]

/-- Inverse FFT of `algo1FreqSlices (fft3Real C) (fft3Real D)` equals `toComplex3 (tProd C D)`. -/
theorem ifft3_algo1FreqSlices_eq_toComplex3 {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) :
    ifft3 (algo1FreqSlices (fft3Real C) (fft3Real D)) = toComplex3 (tProd C D) := by
  rw [algo1FreqSlices_eq_fft3Real_tProd, fft3Real_def, ifft3_fft3]

/-- Exactness of the half-spectrum FFT T-product algorithm:
`algo1TProd C D = tProd C D`. -/
theorem algo1TProd_eq_tProd {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 ℝ n₁ n₂ n₃) (D : Tensor3 ℝ n₂ l n₃) :
    algo1TProd C D = tProd C D := by
  ext i j k
  rw [algo1TProd_def, tensor3OfFn_apply, ifft3_algo1FreqSlices_eq_toComplex3, toComplex3_apply,
    Complex.ofReal_re]

/-- Left distributivity of `tProd` over tensor addition. -/
theorem tProd_add {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D E : Tensor3 R n₂ l n₃) :
    tProd C (D + E) = tProd C D + tProd C E := bcirc_injective <| by
  rw [bcirc_tProd, bcirc_add, bcirc_add, Matrix.mul_add, bcirc_tProd, bcirc_tProd]
/-- Right distributivity of `tProd` over tensor addition. -/
theorem add_tProd {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ}
    (C D : Tensor3 R n₁ n₂ n₃) (E : Tensor3 R n₂ l n₃) :
    tProd (C + D) E = tProd C E + tProd D E := bcirc_injective <| by
  rw [bcirc_tProd, bcirc_add, bcirc_add, Matrix.add_mul, bcirc_tProd, bcirc_tProd]
/-- Associativity of the T-product: `tProd C (tProd D E) = tProd (tProd C D) E`. -/
theorem tProd_assoc {R : Type*} [Semiring R] {n₁ n₂ n₄ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ n₄ n₃) (E : Tensor3 R n₄ l n₃) :
    tProd C (tProd D E) = tProd (tProd C D) E :=
  bcirc_injective <| by simp [Matrix.mul_assoc]
/-- Left zero annihilation for `tProd`. -/
@[simp] theorem zero_tProd {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ} (D : Tensor3 R n₂ l n₃) :
    tProd (0 : Tensor3 R n₁ n₂ n₃) D = 0 := bcirc_injective <| by simp
/-- Right zero annihilation for `tProd`. -/
@[simp] theorem tProd_zero {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ} (C : Tensor3 R n₁ n₂ n₃) :
    tProd C (0 : Tensor3 R n₂ l n₃) = 0 := bcirc_injective <| by simp
/-- Left negation compatibility of `tProd`. -/
theorem neg_tProd {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) : tProd (-C) D = -tProd C D :=
  bcirc_injective <| by simp [bcirc_neg]
/-- Right negation compatibility of `tProd`. -/
theorem tProd_neg {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) : tProd C (-D) = -tProd C D :=
  bcirc_injective <| by simp [bcirc_neg]
/-- Right subtraction distributivity of `tProd`. -/
theorem sub_tProd {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ}
    (C D : Tensor3 R n₁ n₂ n₃) (E : Tensor3 R n₂ l n₃) :
    tProd (C - D) E = tProd C E - tProd D E := bcirc_injective <| by
  rw [bcirc_tProd, bcirc_sub, bcirc_sub, Matrix.sub_mul, bcirc_tProd, bcirc_tProd]
/-- Left subtraction distributivity of `tProd`. -/
theorem tProd_sub {R : Type*} [Ring R] {n₁ n₂ l n₃ : ℕ}
    (C : Tensor3 R n₁ n₂ n₃) (D E : Tensor3 R n₂ l n₃) :
    tProd C (D - E) = tProd C D - tProd C E := bcirc_injective <| by
  rw [bcirc_tProd, bcirc_sub, bcirc_sub, Matrix.mul_sub, bcirc_tProd, bcirc_tProd]
/-- Left scalar-multiplication compatibility of `tProd`. -/
theorem smul_tProd {R : Type*} [Semiring R] {n₁ n₂ l n₃ : ℕ}
    (r : R) (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    tProd (r • C) D = r • tProd C D := bcirc_injective <| by simp [bcirc_smul]
/-- Right scalar-multiplication compatibility of `tProd` over a commutative semiring. -/
theorem tProd_smul {R : Type*} [CommSemiring R] {n₁ n₂ l n₃ : ℕ}
    (r : R) (C : Tensor3 R n₁ n₂ n₃) (D : Tensor3 R n₂ l n₃) :
    tProd C (r • D) = r • tProd C D := bcirc_injective <| by simp [bcirc_smul]

end Papers.arxiv_2504_17861
