module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2505_08491.TransposedConvolution

/-!
# Concrete Seven-Stage Depth-3 3D $\mathcal{U}_3$ Preconditioner Across Mesh Resolutions

Concrete seven-stage depth-3 (`L = 3`) 3D convolutional U-Net $\mathcal{U}_3$ instantiation with
per-channel affine biases, trainable stride-2 3D transposed-convolutional upsampling, and zero-shot
mesh resolution transfer from Section 4.2 (Fig. 3, Table 1) and Section 5.6 (lines 760–868)
of Dimola, Franco, and Zunino (`arXiv:2505.08491v1`):

1. **Seven-stage `2 → 32 → 64 → 128 → 128 → 64 → 32 → 1` depth-3 3D $\mathcal{U}_3$ hierarchy
   (`NeuralNetwork.relu`, `u3DecAct`, `u3ResGridShape`, `u3GridShape`, `u3EncChannels`,
   `u3OutChannels`)**:
   ReLU internal activations with linear top-stage regression output (`u3DecAct`), encoder channel
   schedule `[128, 64, 32, 2]`, decoder output channel schedule `[128, 64, 32, 1]`, bottleneck
   width `128`, and spatial grid hierarchy $(N/4)^3 \leftrightarrow (N/2)^3 \leftrightarrow N^3
   \leftrightarrow N^3$ across fine mesh side lengths $N$ (recovering $21^3 \to 21^3 \to 10^3 \to
   5^3 \to 5^3 \to 10^3 \to 21^3 \to 21^3$ at $N = 21$, as well as $N \in \{41, 81, 101\}$).
2. **3D pooling, transposed-convolutional upsampling, and resolution-transferable $\mathcal{U}_3$
   (`u3MaxPoolAtRes`, `u3StagePoolAtRes`, `u3TransposedUpsampleAtRes`, `U3KernelTuple`,
   `u3MultiLevelUNetAtRes`, `u3PrecondAtRes`)**:
   stride-2 $2^3$ 3D max-pooling on coarsening transitions, trainable stride-2 3D transposed
   convolution on $(N/4)^3 \to (N/2)^3$ and $(N/2)^3 \to N^3$, $3^3$ cubic stencils, input
   continuity (`continuous_u3PrecondAtRes`), parameter continuity
   (`continuous_u3PrecondAtRes_theta`), homogeneous zero preservation under zero biases
   (`u3PrecondAtRes_zero_of_zero_bias`), signed fine-grid inhabitation
   (`exists_u3PrecondAtRes_mem_unetHypothesisSet`), and active coarse-bottleneck propagation across
   both transposed-convolutional upsampling stages for $4 \le N$
   (`exists_u3PrecondAtRes_coarse_bottleneck_active`).

3. **Finite-dimensional $\mathbb{R}^t$ parameterization and Table 1 parameter schedule
   (`U3ParamIndex`, `u3ActiveParamDim`, `u3Unpack`, `u3Pack`, `u3PrecondVecAtRes`,
   `unetHypothesisSet_u3MultiLevelUNetAtRes_eq_range_vec`, `u3Table1ParamCounts`,
   `u3Table1TotalParams`)**:
   explicit finite-dimensional Euclidean parameterization $\theta \in \mathbb{R}^t$
   (`t = u3ActiveParamDim`) realizing the exact same hypothesis set as `U3KernelTuple` via
   `u3PrecondVecAtRes N θ := u3PrecondAtRes N (u3Unpack θ)`, together with the seven-row Table 1
   channel/grid/parameter-count schedule (`1,091,929` total parameters) and exact $3^3 / 2^3$
   kernel count identities for Stages 2–5.

## Main declarations

- `continuous_neuralNetwork_relu`, `u3DecAct`, `continuous_u3DecAct`.
- `u3ResGridShape`, `u3GridShape`, `u3EncChannels`, `u3OutChannels`.
- `u3MaxPoolAtRes`, `u3StagePoolAtRes`, `u3MaxPool`, `continuous_u3StagePoolAtRes`,
  `cubeStencil3D`, `transposedStencil3D`, `u3TransposedUpsampleAtRes`, `U3KernelTuple`.
- `u3MultiLevelUNetAtRes`, `u3MultiLevelUNet`, `hasContinuousLayers_u3MultiLevelUNetAtRes`,
  `u3ResNodeEquiv`, `u3NodeEquiv`, `u3PrecondAtRes`, `u3Precond`, `continuous_u3PrecondAtRes`,
  `continuous_u3PrecondAtRes_theta`, `u3PrecondAtRes_zero_of_zero_bias`,
  `exists_u3PrecondAtRes_mem_unetHypothesisSet`, `exists_u3Precond_mem_unetHypothesisSet`,
  `exists_u3PrecondAtRes_coarse_bottleneck_active`.
- `U3ParamIndex`, `u3ActiveParamDim`, `u3ActiveParamDim_eq`, `u3Unpack`, `u3Pack`,
  `continuous_u3Unpack`, `continuous_u3Pack`, `u3PrecondVecAtRes`, `u3PrecondVec`,
  `continuous_u3PrecondVecAtRes`, `continuous_u3PrecondVecAtRes_theta`,
  `u3PrecondAtRes_u3Unpack_u3Pack`, `unetHypothesisSet_u3MultiLevelUNetAtRes_eq_range_vec`,
  `exists_u3PrecondVecAtRes_mem_unetHypothesisSet`,
  `exists_u3PrecondVecAtRes_coarse_bottleneck_active`.
- `u3Table1InputChannels`, `u3Table1OutputChannels`, `u3Table1InputGridSide`,
  `u3Table1OutputGridSide`, `u3Table1ParamCounts`, `u3Table1TotalParams`,
  `u3Table1TotalParams_eq`.

## Source correspondence

- `preprint.tex` (`arXiv:2505.08491v1`):
  - Section 4.2, Fig. 3, and Table 1:
    `u3GridShape`, `u3EncChannels`, `u3OutChannels`, `u3DecAct`, `u3StagePoolAtRes`,
    `u3TransposedUpsampleAtRes`, `cubeStencil3D`, `transposedStencil3D`, `U3KernelTuple`,
    `u3MultiLevelUNet`, `u3Precond`, `U3ParamIndex`, `u3ActiveParamDim`, `u3PrecondVec`,
    `unetHypothesisSet_u3MultiLevelUNetAtRes_eq_range_vec`, `u3Table1ParamCounts`,
    `u3Table1TotalParams`, `exists_u3Precond_mem_unetHypothesisSet`,
    `exists_u3PrecondAtRes_coarse_bottleneck_active`.
  - Section 5.6 (lines 760–868, zero-shot deployment across $N \in \{21, 41, 81, 101\}$):
    `u3ResGridShape`, `u3MultiLevelUNetAtRes`, `u3PrecondAtRes`, `u3PrecondVecAtRes`,
    `continuous_u3PrecondAtRes`, `continuous_u3PrecondAtRes_theta`,
    `continuous_u3PrecondVecAtRes`, `continuous_u3PrecondVecAtRes_theta`,
    `exists_u3PrecondAtRes_mem_unetHypothesisSet`.
-/

public section

namespace Papers.arxiv_2505_08491

/-! ### 1. Seven-Stage Depth-3 3D $\mathcal{U}_3$ Hierarchy, Pooling, and Transposed Upsampling -/

section ConcreteU3Architecture

/-- Continuity of `NeuralNetwork.relu : ℝ → ℝ`. -/
theorem continuous_neuralNetwork_relu : Continuous NeuralNetwork.relu := by
  have heq : NeuralNetwork.relu = fun x : ℝ ↦ max x 0 := funext NeuralNetwork.relu_def
  rw [heq]
  exact continuous_id.max continuous_const

/-- Per-stage decoder output activation for $\mathcal{U}_3$: `NeuralNetwork.relu` at internal
coarsened decoder stages `0` and `1`, and linear identity `id` at output stage `2 + _` so
preconditioned outputs admit signed entries. -/
def u3DecAct : ℕ → ℝ → ℝ
  | 0 => NeuralNetwork.relu
  | 1 => NeuralNetwork.relu
  | _ + 2 => id
@[simp, grind =] theorem u3DecAct_zero : u3DecAct 0 = NeuralNetwork.relu := by rfl
@[simp, grind =] theorem u3DecAct_one : u3DecAct 1 = NeuralNetwork.relu := by rfl
@[simp, grind =] theorem u3DecAct_add_two (j : ℕ) : u3DecAct (j + 2) = id := by rfl

/-- Continuity of `u3DecAct j` for every stage `j : ℕ`. -/
theorem continuous_u3DecAct (j : ℕ) : Continuous (u3DecAct j) := by
  match j with
  | 0 | 1 => exact continuous_neuralNetwork_relu
  | _ + 2 => exact continuous_id

/-- Spatial 3D grid resolution hierarchy for the depth-3 $\mathcal{U}_3$ architecture deployed at
fine side length `N : ℕ`: $(N / 4)^3$ at bottleneck level `0`, $(N / 2)^3$ at intermediate level
`1`, and $N^3$ at both feature-stem level `2` and input/output level `3` (recovering
$5^3 \leftrightarrow 10^3 \leftrightarrow 21^3 \leftrightarrow 21^3$ at $N = 21$). -/
def u3ResGridShape (N : ℕ) : ℕ → Fin 3 → ℕ
  | 0 => fun _ ↦ N / 4
  | 1 => fun _ ↦ N / 2
  | 2 => fun _ ↦ N
  | 3 => fun _ ↦ N
  | j + 4 => fun _ ↦ N * 2 ^ (j + 1)

/-- Baseline training 3D grid resolution schedule $5^3, 10^3, 21^3, 21^3$ (`N = 21`). -/
abbrev u3GridShape : ℕ → Fin 3 → ℕ := u3ResGridShape 21
@[simp, grind =] theorem u3GridShape_zero : u3GridShape 0 = fun _ ↦ 5 := by rfl
@[simp, grind =] theorem u3GridShape_one : u3GridShape 1 = fun _ ↦ 10 := by rfl
@[simp, grind =] theorem u3GridShape_two : u3GridShape 2 = fun _ ↦ 21 := by rfl
@[simp, grind =] theorem u3GridShape_three : u3GridShape 3 = fun _ ↦ 21 := by rfl

private lemma u3ResGridShape_pos {N : ℕ} (hN : 4 ≤ N) (j : ℕ) (r : Fin 3) :
    0 < u3ResGridShape N j r := by
  match j with
  | 0 | 1 | 2 | 3 => dsimp [u3ResGridShape]; omega
  | k + 4 => dsimp [u3ResGridShape]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

private lemma two_mul_u3ResGridShape_le_of_ne_two (N : ℕ) {j : ℕ} (hj : j ≠ 2) (r : Fin 3) :
    2 * u3ResGridShape N j r ≤ u3ResGridShape N (j + 1) r := by
  match j with
  | 0 | 1 | 3 => dsimp [u3ResGridShape]; omega
  | 2 => exact absurd rfl hj
  | k + 4 =>
    change 2 * (N * 2 ^ (k + 1)) ≤ N * 2 ^ (k + 2)
    rw [Nat.pow_succ]; exact le_of_eq (by ring)

/-- Encoder input channel schedule for the seven-stage depth-3 $\mathcal{U}_3$: `128` at bottleneck
level `0`, `64` at level `1`, `32` at fine feature level `2`, and `2` (residual vector and 1D
distance field) at input level `3`. -/
def u3EncChannels : ℕ → ℕ
  | 0 => 128
  | 1 => 64
  | 2 => 32
  | _ + 3 => 2
@[simp, grind =] theorem u3EncChannels_zero : u3EncChannels 0 = 128 := by rfl
@[simp, grind =] theorem u3EncChannels_one : u3EncChannels 1 = 64 := by rfl
@[simp, grind =] theorem u3EncChannels_two : u3EncChannels 2 = 32 := by rfl
@[simp, grind =] theorem u3EncChannels_three : u3EncChannels 3 = 2 := by rfl

/-- Decoder output channel schedule for the seven-stage depth-3 $\mathcal{U}_3$: `128` at
bottleneck level `0`, `64` at level `1`, `32` at fine feature level `2`, and `1` (preconditioned
3D correction) at output level `3`. -/
def u3OutChannels : ℕ → ℕ
  | 0 => 128
  | 1 => 64
  | 2 => 32
  | _ + 3 => 1
@[simp, grind =] theorem u3OutChannels_zero : u3OutChannels 0 = 128 := by rfl
@[simp, grind =] theorem u3OutChannels_one : u3OutChannels 1 = 64 := by rfl
@[simp, grind =] theorem u3OutChannels_two : u3OutChannels 2 = 32 := by rfl
@[simp, grind =] theorem u3OutChannels_three : u3OutChannels 3 = 1 := by rfl

/-- Stride-2 $2 \times 2 \times 2$ 3D max-pooling operator on any coarsening transition `j ≠ 2`. -/
def u3MaxPoolAtRes (N : ℕ) {j : ℕ} (hj : j ≠ 2)
    (X : GridTensor 3 (u3EncChannels j) (u3ResGridShape N (j + 1))) :
    GridTensor 3 (u3EncChannels j) (u3ResGridShape N j) :=
  fun c idx ↦
    Finset.univ.sup' Finset.univ_nonempty fun δ : Fin 3 → Fin 2 ↦
      X c fun r ↦ ⟨2 * (idx r).1 + (δ r).1, by
        have h1 := (idx r).2
        have h2 := (δ r).2
        have h3 := two_mul_u3ResGridShape_le_of_ne_two N hj r
        omega⟩

/-- Per-stage 3D encoder spatial transition for $\mathcal{U}_3$: resolution-preserving identity at
stem stage `j = 2` ($N^3 \to N^3$, `2 → 32`) and stride-2 $2 \times 2 \times 2$ max-pooling on
coarsening stages `j = 1` ($N^3 \to (N/2)^3$, `32 → 64`) and `j = 0` ($(N/2)^3 \to (N/4)^3$,
`64 → 128`). -/
def u3StagePoolAtRes (N : ℕ) : ∀ j : ℕ,
    GridTensor 3 (u3EncChannels j) (u3ResGridShape N (j + 1)) →
      GridTensor 3 (u3EncChannels j) (u3ResGridShape N j)
  | 0 => u3MaxPoolAtRes N (by decide)
  | 1 => u3MaxPoolAtRes N (by decide)
  | 2 => id
  | _ + 3 => u3MaxPoolAtRes N (by omega)

/-- Baseline `N = 21` per-stage 3D encoder spatial operator. -/
abbrev u3MaxPool : ∀ j : ℕ,
    GridTensor 3 (u3EncChannels j) (u3GridShape (j + 1)) →
      GridTensor 3 (u3EncChannels j) (u3GridShape j) := u3StagePoolAtRes 21

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hcons : (fun x ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.sup'_cons ht (fun i ↦ f i x)
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_u3MaxPoolAtRes (N : ℕ) {j : ℕ} (hj : j ≠ 2) :
    Continuous (u3MaxPoolAtRes N hj) :=
  continuous_pi fun c ↦ continuous_pi fun _ ↦
    continuous_finset_sup' Finset.univ_nonempty fun _ _ ↦
      (continuous_apply _).comp (continuous_apply c)

/-- Continuity of `u3StagePoolAtRes N j` for every `N, j : ℕ`. -/
theorem continuous_u3StagePoolAtRes (N j : ℕ) : Continuous (u3StagePoolAtRes N j) := by
  match j with
  | 0 => exact continuous_u3MaxPoolAtRes N (by decide)
  | 1 => exact continuous_u3MaxPoolAtRes N (by decide)
  | 2 => exact continuous_id
  | _ + 3 => exact continuous_u3MaxPoolAtRes N (by omega)

/-- Continuity of baseline `u3MaxPool j`. -/
theorem continuous_u3MaxPool (j : ℕ) : Continuous (u3MaxPool j) :=
  continuous_u3StagePoolAtRes 21 j

/-- Cubic $3 \times 3 \times 3$ 3D convolutional stencil $\{-1, 0, 1\}^3 \subset \mathbb{Z}^3$. -/
def cubeStencil3D : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ ({-1, 0, 1} : Finset ℤ)

/-- Causal $3 \times 3 \times 3$ 3D stride-2 transposed-convolution stencil
$\{0, 1, 2\}^3 \subset \mathbb{Z}^3$, covering both even transitions ($(N/4)^3 \to (N/2)^3$) and
odd-side transitions such as $10^3 \to 21^3$. -/
def transposedStencil3D : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ ({0, 1, 2} : Finset ℤ)

/-- Per-stage trainable 3D decoder spatial transition for $\mathcal{U}_3$: stride-2 3D transposed
grid convolution with per-channel affine bias on coarsened transitions `j ≠ 2` (`j = 0` on
$(N/4)^3 \to (N/2)^3$ and `j = 1` on $(N/2)^3 \to N^3$) and resolution-preserving identity at top
regression stage `j = 2` ($N^3 \to N^3$). -/
def u3TransposedUpsampleAtRes (N : ℕ)
    (kUp : ∀ j : ℕ, (Fin (u3OutChannels j + u3EncChannels j) →
      Fin (u3OutChannels j + u3EncChannels j) → (Fin 3 → ℤ) → ℝ) ×
      (Fin (u3OutChannels j + u3EncChannels j) → ℝ)) :
    ∀ j : ℕ,
      GridTensor 3 (u3OutChannels j + u3EncChannels j) (u3ResGridShape N j) →
        GridTensor 3 (u3OutChannels j + u3EncChannels j) (u3ResGridShape N (j + 1))
  | 0 => convTransposeGridAffine 2 transposedStencil3D (kUp 0).1 (kUp 0).2
      (u3ResGridShape N 0) (u3ResGridShape N 1)
  | 1 => convTransposeGridAffine 2 transposedStencil3D (kUp 1).1 (kUp 1).2
      (u3ResGridShape N 1) (u3ResGridShape N 2)
  | 2 => id
  | k + 3 => convTransposeGridAffine 2 transposedStencil3D (kUp (k + 3)).1 (kUp (k + 3)).2
      (u3ResGridShape N (k + 3)) (u3ResGridShape N (k + 4))

/-- Continuity of `u3TransposedUpsampleAtRes N kUp j` for fixed weights `kUp`. -/
theorem continuous_u3TransposedUpsampleAtRes (N : ℕ)
    (kUp : ∀ j : ℕ, (Fin (u3OutChannels j + u3EncChannels j) →
      Fin (u3OutChannels j + u3EncChannels j) → (Fin 3 → ℤ) → ℝ) ×
      (Fin (u3OutChannels j + u3EncChannels j) → ℝ))
    (j : ℕ) : Continuous (u3TransposedUpsampleAtRes N kUp j) := by
  match j with
  | 0 => exact continuous_convTransposeGridAffine 2 transposedStencil3D (kUp 0).1 (kUp 0).2 _ _
  | 1 => exact continuous_convTransposeGridAffine 2 transposedStencil3D (kUp 1).1 (kUp 1).2 _ _
  | 2 => exact continuous_id
  | k + 3 =>
    exact continuous_convTransposeGridAffine 2 transposedStencil3D
      (kUp (k + 3)).1 (kUp (k + 3)).2 _ _

/-! ### 2. Multi-Resolution $\mathcal{U}_3$ Operator, Continuity, and Hypothesis Space -/

/-- Resolution-independent trainable 3D parameter tuple `((kPhi0, bPhi0), kEnc, kUp, kDec)` for the
seven-stage depth-3 $\mathcal{U}_3$ architecture, comprising $3^3$ convolution kernels and
per-channel affine biases for the `(N / 4)^3` bottleneck (`128 → 128`), three encoder stages, and
three decoder stages together with stride-2 3D transposed-convolution kernels and biases for the
coarsened upsampling stages. -/
abbrev U3KernelTuple : Type :=
  ((Fin (u3OutChannels 0) → Fin (u3EncChannels 0) → (Fin 3 → ℤ) → ℝ) ×
    (Fin (u3OutChannels 0) → ℝ)) ×
  (∀ j : ℕ, (Fin (u3EncChannels j) → Fin (u3EncChannels (j + 1)) → (Fin 3 → ℤ) → ℝ) ×
    (Fin (u3EncChannels j) → ℝ)) ×
  (∀ j : ℕ, (Fin (u3OutChannels j + u3EncChannels j) →
      Fin (u3OutChannels j + u3EncChannels j) → (Fin 3 → ℤ) → ℝ) ×
    (Fin (u3OutChannels j + u3EncChannels j) → ℝ)) ×
  (∀ j : ℕ, (Fin (u3OutChannels (j + 1)) →
      Fin (u3OutChannels j + u3EncChannels j) → (Fin 3 → ℤ) → ℝ) ×
    (Fin (u3OutChannels (j + 1)) → ℝ))

/-- Seven-stage depth-3 (`L = 3`) 3D convolutional `MultiLevelUNet` $\mathcal{U}_3$ (`2 → 32 → 64 →
128 → 128 → 64 → 32 → 1`) deployed at fine side length `N : ℕ` using shared trainable parameters
`θ : U3KernelTuple` (with `phi0` realizing the `(N / 4)^3` `128 → 128` bottleneck convolution and
`psi0 = id` so the seven stages of `eval 3` correspond 1-to-1 to the three encoder stages, single
bottleneck stage, two transposed-convolutional skip stages, and final `32 → 1` convolution). -/
def u3MultiLevelUNetAtRes (N : ℕ) (θ : U3KernelTuple) :
    MultiLevelUNet (fun j ↦ ((r : Fin 3) → Fin (u3ResGridShape N j r)) → ℝ)
      u3EncChannels u3OutChannels where
  cB := u3OutChannels 0
  phi0 := fun X c idx ↦
    NeuralNetwork.relu (convGridAffine cubeStencil3D θ.1.1 θ.1.2 (u3ResGridShape N 0) X c idx)
  psi0 := id
  phiSucc := fun j X c idx ↦
    NeuralNetwork.relu
      (u3StagePoolAtRes N j
        (convGridAffine cubeStencil3D (θ.2.1 j).1 (θ.2.1 j).2
          (u3ResGridShape N (j + 1)) X) c idx)
  psiSucc := fun j X c idx ↦
    u3DecAct j
      (convGridAffine cubeStencil3D (θ.2.2.2 j).1 (θ.2.2.2 j).2
        (u3ResGridShape N (j + 1))
        (u3TransposedUpsampleAtRes N θ.2.2.1 j X) c idx)

@[simp] private lemma u3MultiLevelUNetAtRes_phi0 (N : ℕ) (θ : U3KernelTuple)
    (X : GridTensor 3 (u3EncChannels 0) (u3ResGridShape N 0))
    (c : Fin (u3OutChannels 0)) (idx : (r : Fin 3) → Fin (u3ResGridShape N 0 r)) :
    (u3MultiLevelUNetAtRes N θ).phi0 X c idx =
      NeuralNetwork.relu (convGridAffine cubeStencil3D θ.1.1 θ.1.2 (u3ResGridShape N 0) X c idx) :=
  rfl
@[simp] private lemma u3MultiLevelUNetAtRes_phiSucc (N : ℕ) (θ : U3KernelTuple) (j : ℕ)
    (X : GridTensor 3 (u3EncChannels (j + 1)) (u3ResGridShape N (j + 1)))
    (c : Fin (u3EncChannels j)) (idx : (r : Fin 3) → Fin (u3ResGridShape N j r)) :
    (u3MultiLevelUNetAtRes N θ).phiSucc j X c idx =
      NeuralNetwork.relu (u3StagePoolAtRes N j
        (convGridAffine cubeStencil3D (θ.2.1 j).1 (θ.2.1 j).2
          (u3ResGridShape N (j + 1)) X) c idx) := rfl
@[simp] private lemma u3MultiLevelUNetAtRes_psiSucc (N : ℕ) (θ : U3KernelTuple) (j : ℕ)
    (X : GridTensor 3 (u3OutChannels j + u3EncChannels j) (u3ResGridShape N j))
    (c : Fin (u3OutChannels (j + 1))) (idx : (r : Fin 3) → Fin (u3ResGridShape N (j + 1) r)) :
    (u3MultiLevelUNetAtRes N θ).psiSucc j X c idx =
      u3DecAct j (convGridAffine cubeStencil3D (θ.2.2.2 j).1 (θ.2.2.2 j).2
        (u3ResGridShape N (j + 1))
        (u3TransposedUpsampleAtRes N θ.2.2.1 j X) c idx) := rfl

/-- Concrete baseline `N = 21` (`21^3 = 9261` DOFs) seven-stage depth-3 3D `MultiLevelUNet`
$\mathcal{U}_3$. -/
abbrev u3MultiLevelUNet (θ : U3KernelTuple) :
    MultiLevelUNet (fun j ↦ ((r : Fin 3) → Fin (u3GridShape j r)) → ℝ)
      u3EncChannels u3OutChannels := u3MultiLevelUNetAtRes 21 θ

/-- Layerwise continuity of `u3MultiLevelUNetAtRes N θ` for every `N : ℕ` and `θ`. -/
theorem hasContinuousLayers_u3MultiLevelUNetAtRes (N : ℕ) (θ : U3KernelTuple) :
    (u3MultiLevelUNetAtRes N θ).HasContinuousLayers := by
  rw [MultiLevelUNet.hasContinuousLayers_iff]
  refine ⟨?_, continuous_id, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦
      continuous_neuralNetwork_relu.comp ((continuous_apply idx).comp
        ((continuous_apply c).comp
          (continuous_convGridAffine cubeStencil3D θ.1.1 θ.1.2 (u3ResGridShape N 0))))
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦
      continuous_neuralNetwork_relu.comp ((continuous_apply idx).comp
        ((continuous_apply c).comp
          ((continuous_u3StagePoolAtRes N j).comp
            (continuous_convGridAffine cubeStencil3D (θ.2.1 j).1 (θ.2.1 j).2
              (u3ResGridShape N (j + 1))))))
  · exact continuous_pi fun c ↦ continuous_pi fun idx ↦
      (continuous_u3DecAct j).comp ((continuous_apply idx).comp
        ((continuous_apply c).comp
          ((continuous_convGridAffine cubeStencil3D (θ.2.2.2 j).1 (θ.2.2.2 j).2
              (u3ResGridShape N (j + 1))).comp
            (continuous_u3TransposedUpsampleAtRes N θ.2.2.1 j))))

/-- Layerwise continuity of baseline `u3MultiLevelUNet θ`. -/
theorem hasContinuousLayers_u3MultiLevelUNet (θ : U3KernelTuple) :
    (u3MultiLevelUNet θ).HasContinuousLayers :=
  hasContinuousLayers_u3MultiLevelUNetAtRes 21 θ

private lemma continuous_eval_u3MultiLevelUNetAtRes_of_proj {Θ : Type*} [TopologicalSpace Θ]
    (N : ℕ)
    (f0 : Θ → (Fin (u3OutChannels 0) → Fin (u3EncChannels 0) → (Fin 3 → ℤ) → ℝ) ×
      (Fin (u3OutChannels 0) → ℝ))
    (fEnc : Θ → ∀ j : ℕ, (Fin (u3EncChannels j) → Fin (u3EncChannels (j + 1)) →
      (Fin 3 → ℤ) → ℝ) × (Fin (u3EncChannels j) → ℝ))
    (fUp : Θ → ∀ j : ℕ, (Fin (u3OutChannels j + u3EncChannels j) →
      Fin (u3OutChannels j + u3EncChannels j) → (Fin 3 → ℤ) → ℝ) ×
      (Fin (u3OutChannels j + u3EncChannels j) → ℝ))
    (fDec : Θ → ∀ j : ℕ, (Fin (u3OutChannels (j + 1)) →
      Fin (u3OutChannels j + u3EncChannels j) → (Fin 3 → ℤ) → ℝ) ×
      (Fin (u3OutChannels (j + 1)) → ℝ))
    (hf0 : Continuous f0)
    (hfEnc : ∀ j, Continuous (fun θ ↦ fEnc θ j))
    (hfUp : ∀ j, Continuous (fun θ ↦ fUp θ j))
    (hfDec : ∀ j, Continuous (fun θ ↦ fDec θ j))
    (L : ℕ) :
    Continuous (fun p : Θ × GridTensor 3 (u3EncChannels L) (u3ResGridShape N L) ↦
      (u3MultiLevelUNetAtRes N (f0 p.1, fEnc p.1, fUp p.1, fDec p.1)).eval L p.2) := by
  let U : Θ → MultiLevelUNet (fun j ↦ ((r : Fin 3) → Fin (u3ResGridShape N j r)) → ℝ)
      u3EncChannels u3OutChannels :=
    fun θ ↦ u3MultiLevelUNetAtRes N (f0 θ, fEnc θ, fUp θ, fDec θ)
  have hbase : Continuous (fun p : Θ × GridTensor 3 (u3EncChannels 0)
      (u3ResGridShape N 0) ↦ (U p.1).eval 0 p.2) := by
    simp only [U, MultiLevelUNet.eval_zero]
    exact continuous_pi fun c ↦ continuous_pi fun idx ↦
      continuous_neuralNetwork_relu.comp ((continuous_apply idx).comp
        ((continuous_apply c).comp
          ((continuous_convGridAffine_uncurried cubeStencil3D (u3ResGridShape N 0)).comp
            ((hf0.comp continuous_fst).prodMk continuous_snd))))
  have hphi : ∀ j, Continuous (fun p : Θ × GridTensor 3 (u3EncChannels (j + 1))
      (u3ResGridShape N (j + 1)) ↦ (U p.1).phiSucc j p.2) := fun j ↦
    continuous_pi fun c ↦ continuous_pi fun idx ↦
      continuous_neuralNetwork_relu.comp ((continuous_apply idx).comp
        ((continuous_apply c).comp ((continuous_u3StagePoolAtRes N j).comp
          ((continuous_convGridAffine_uncurried cubeStencil3D (u3ResGridShape N (j + 1))).comp
            (((hfEnc j).comp continuous_fst).prodMk continuous_snd)))))
  have hup : ∀ j, Continuous (fun p : Θ ×
      GridTensor 3 (u3OutChannels j + u3EncChannels j) (u3ResGridShape N j) ↦
        u3TransposedUpsampleAtRes N (fUp p.1) j p.2) := fun j ↦ by
    match j with
    | 0 =>
      exact (continuous_convTransposeGridAffine_uncurried 2 transposedStencil3D
        (u3ResGridShape N 0) (u3ResGridShape N 1)).comp
        (((hfUp 0).comp continuous_fst).prodMk continuous_snd)
    | 1 =>
      exact (continuous_convTransposeGridAffine_uncurried 2 transposedStencil3D
        (u3ResGridShape N 1) (u3ResGridShape N 2)).comp
        (((hfUp 1).comp continuous_fst).prodMk continuous_snd)
    | 2 => exact continuous_snd
    | k + 3 =>
      exact (continuous_convTransposeGridAffine_uncurried 2 transposedStencil3D
        (u3ResGridShape N (k + 3)) (u3ResGridShape N (k + 4))).comp
        (((hfUp (k + 3)).comp continuous_fst).prodMk continuous_snd)
  have hpsi : ∀ j, Continuous (fun p : Θ ×
      GridTensor 3 (u3OutChannels j + u3EncChannels j) (u3ResGridShape N j) ↦
        (U p.1).psiSucc j p.2) := fun j ↦
    continuous_pi fun c ↦ continuous_pi fun idx ↦
      (continuous_u3DecAct j).comp ((continuous_apply idx).comp
        ((continuous_apply c).comp
          ((continuous_convGridAffine_uncurried cubeStencil3D (u3ResGridShape N (j + 1))).comp
            (((hfDec j).comp continuous_fst).prodMk (hup j)))))
  exact MultiLevelUNet.continuous_eval_param U (fun _ ↦ rfl) hbase hphi hpsi L

/-- Joint continuity of `(θ, X) ↦ (u3MultiLevelUNetAtRes N θ).eval L X` at every depth `L : ℕ`. -/
theorem continuous_eval_u3MultiLevelUNetAtRes_param (N L : ℕ) :
    Continuous (fun p : U3KernelTuple × GridTensor 3 (u3EncChannels L) (u3ResGridShape N L) ↦
      (u3MultiLevelUNetAtRes N p.1).eval L p.2) :=
  continuous_eval_u3MultiLevelUNetAtRes_of_proj N (Θ := U3KernelTuple)
    (fun θ ↦ θ.1) (fun θ ↦ θ.2.1) (fun θ ↦ θ.2.2.1) (fun θ ↦ θ.2.2.2)
    continuous_fst
    (fun j ↦ (continuous_apply j).comp (continuous_fst.comp continuous_snd))
    (fun j ↦ (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    (fun j ↦ (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    L

/-- Node bijection between `Fin (N ^ 3)` and the 3D fine grid
`(r : Fin 3) → Fin (u3ResGridShape N 3 r)`. -/
noncomputable def u3ResNodeEquiv (N : ℕ) :
    Fin (N ^ 3) ≃ ((r : Fin 3) → Fin (u3ResGridShape N 3 r)) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    rw [Fin.prod_univ_three]
    dsimp [u3ResGridShape]
    ring)).symm

/-- Node bijection between `Fin (21 ^ 3)` (`9261` DOFs) and
`(r : Fin 3) → Fin (u3GridShape 3 r)`. -/
noncomputable abbrev u3NodeEquiv : Fin (21 ^ 3) ≃ ((r : Fin 3) → Fin (u3GridShape 3 r)) :=
  u3ResNodeEquiv 21

/-- Resolution-transferable two-channel Euclidean preconditioner `(v, d_h) ↦ z` on
`EuclideanSpace ℝ (Fin (N ^ 3))` induced by evaluating the seven-stage depth-3
`u3MultiLevelUNetAtRes N θ` at `L = 3`. -/
noncomputable def u3PrecondAtRes (N : ℕ) (θ : U3KernelTuple) :
    EuclideanSpace ℝ (Fin (N ^ 3)) × EuclideanSpace ℝ (Fin (N ^ 3)) →
      EuclideanSpace ℝ (Fin (N ^ 3)) :=
  (u3MultiLevelUNetAtRes N θ).toEuclidPrecond 3 u3EncChannels_three u3OutChannels_three
    (u3ResNodeEquiv N)

/-- Concrete two-channel Euclidean preconditioner `(v, d_h) ↦ z` on
`EuclideanSpace ℝ (Fin (21 ^ 3))` induced by `u3MultiLevelUNet θ` at depth `L = 3`. -/
noncomputable abbrev u3Precond (θ : U3KernelTuple) :
    EuclideanSpace ℝ (Fin (21 ^ 3)) × EuclideanSpace ℝ (Fin (21 ^ 3)) →
      EuclideanSpace ℝ (Fin (21 ^ 3)) := u3PrecondAtRes 21 θ

/-- Continuity of `u3PrecondAtRes N θ` on `EuclideanSpace ℝ (Fin (N ^ 3))` for every `N : ℕ`. -/
theorem continuous_u3PrecondAtRes (N : ℕ) (θ : U3KernelTuple) :
    Continuous (u3PrecondAtRes N θ) :=
  MultiLevelUNet.continuous_toEuclidPrecond 3 (hasContinuousLayers_u3MultiLevelUNetAtRes N θ)
    u3EncChannels_three u3OutChannels_three (u3ResNodeEquiv N)

/-- Continuity of baseline `u3Precond θ` on `EuclideanSpace ℝ (Fin (21 ^ 3))`. -/
theorem continuous_u3Precond (θ : U3KernelTuple) : Continuous (u3Precond θ) :=
  continuous_u3PrecondAtRes 21 θ

/-- Continuity of `θ ↦ u3PrecondAtRes N θ vd` in `θ : U3KernelTuple` for any `N : ℕ` and fixed
input pair `vd`, enabling Weierstrass empirical risk minimization on compact parameter sets. -/
theorem continuous_u3PrecondAtRes_theta (N : ℕ)
    (vd : EuclideanSpace ℝ (Fin (N ^ 3)) × EuclideanSpace ℝ (Fin (N ^ 3))) :
    Continuous (fun θ : U3KernelTuple ↦ u3PrecondAtRes N θ vd) :=
  MultiLevelUNet.continuous_toEuclidPrecond_theta (u3MultiLevelUNetAtRes N) 3
    (continuous_eval_u3MultiLevelUNetAtRes_param N 3)
    u3EncChannels_three u3OutChannels_three (u3ResNodeEquiv N) vd

/-- Continuity of `θ ↦ u3Precond θ vd` in the trainable 3D parameter tuple `θ`. -/
theorem continuous_u3Precond_theta
    (vd : EuclideanSpace ℝ (Fin (21 ^ 3)) × EuclideanSpace ℝ (Fin (21 ^ 3))) :
    Continuous (fun θ : U3KernelTuple ↦ u3Precond θ vd) :=
  continuous_u3PrecondAtRes_theta 21 vd

/-! ### 3. Zero Preservation, Signed Inhabitation, and Coarse-Bottleneck Activity -/

private lemma channelStack_zero {α : Type*} {ca cb : ℕ} :
    channelStack (0 : Fin ca → α → ℝ) (0 : Fin cb → α → ℝ) = 0 := by
  ext k x; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp

private lemma u3StagePoolAtRes_zero (N j : ℕ) : u3StagePoolAtRes N j 0 = 0 := by
  match j with
  | 0 | 1 | _ + 3 => ext c idx; simp [u3StagePoolAtRes, u3MaxPoolAtRes]
  | 2 => rfl

/-- **Homogeneous zero preservation under zero affine biases**: whenever all bottleneck, encoder,
transposed-upsampling, and decoder biases in `θ` vanish, `u3PrecondAtRes N θ (0, 0) = 0`. -/
theorem u3PrecondAtRes_zero_of_zero_bias (N : ℕ) (θ : U3KernelTuple)
    (hb0 : θ.1.2 = 0) (hbEnc : ∀ j, (θ.2.1 j).2 = 0)
    (hbUp : ∀ j, (θ.2.2.1 j).2 = 0) (hbDec : ∀ j, (θ.2.2.2 j).2 = 0) :
    u3PrecondAtRes N θ (0, 0) = 0 := by
  have hup0 : ∀ j, u3TransposedUpsampleAtRes N θ.2.2.1 j 0 = 0 := fun j ↦ by
    match j with
    | 0 | 1 | _ + 3 =>
      rw [u3TransposedUpsampleAtRes, hbUp, convTransposeGridAffine_zero_bias,
        convTransposeGrid_zero_right]
    | 2 => rfl
  have hphi0 : ∀ j, (u3MultiLevelUNetAtRes N θ).phiSucc j 0 = 0 := fun j ↦ by
    ext c idx
    rw [u3MultiLevelUNetAtRes_phiSucc, hbEnc j, convGridAffine_zero_bias, convGrid_zero_right,
      u3StagePoolAtRes_zero]
    exact NeuralNetwork.relu_zero
  have hpsi0 : ∀ j, (u3MultiLevelUNetAtRes N θ).psiSucc j 0 = 0 := fun j ↦ by
    ext c idx
    rw [u3MultiLevelUNetAtRes_psiSucc, hup0 j, hbDec j, convGridAffine_zero_bias,
      convGrid_zero_right]
    match j with
    | 0 | 1 => exact NeuralNetwork.relu_zero
    | _ + 2 => rfl
  have heval0 : ∀ L, (u3MultiLevelUNetAtRes N θ).eval L 0 = 0 := fun L ↦ by
    induction L with
    | zero =>
      rw [MultiLevelUNet.eval_zero]; ext c idx
      change (u3MultiLevelUNetAtRes N θ).phi0 0 c idx = 0
      rw [u3MultiLevelUNetAtRes_phi0, hb0, convGridAffine_zero_bias, convGrid_zero_right]
      exact NeuralNetwork.relu_zero
    | succ j ih =>
      rw [MultiLevelUNet.eval_succ, hphi0 j, ih, channelStack_zero, hpsi0 j]
  rw [u3PrecondAtRes, MultiLevelUNet.toEuclidPrecond_def]
  apply WithLp.ofLp_injective 2; ext k
  have hinp0 : (fun (c : Fin (u3EncChannels 3)) (idx : (r : Fin 3) → Fin (u3ResGridShape N 3 r)) ↦
      if c.cast u3EncChannels_three = 0 then
        (0 : EuclideanSpace ℝ (Fin (N ^ 3))).ofLp ((u3ResNodeEquiv N).symm idx)
      else (0 : EuclideanSpace ℝ (Fin (N ^ 3))).ofLp ((u3ResNodeEquiv N).symm idx)) = 0 := by
    ext c idx; split_ifs <;> rfl
  change (u3MultiLevelUNetAtRes N θ).eval 3 _ _ _ = 0
  rw [hinp0, heval0 3]; rfl

private def chanOriginTap (cOut cIn : ℕ) (j₀ : Fin cIn) (s : ℝ) :
    Fin cOut → Fin cIn → (Fin 3 → ℤ) → ℝ :=
  fun _ j q ↦ if j = j₀ ∧ q = 0 then s else 0
private lemma zero_mem_cubeStencil3D : (0 : Fin 3 → ℤ) ∈ cubeStencil3D := by
  simp [cubeStencil3D, Fintype.mem_piFinset]
private lemma zero_mem_transposedStencil3D : (0 : Fin 3 → ℤ) ∈ transposedStencil3D := by
  simp [transposedStencil3D, Fintype.mem_piFinset]

private lemma convGrid_chanTap_apply {cIn cOut : ℕ} (j₀ : Fin cIn) (s : ℝ)
    {n : Fin 3 → ℕ} (X : GridTensor 3 cIn n) (i : Fin cOut) (idx : (r : Fin 3) → Fin (n r)) :
    convGrid cubeStencil3D (chanOriginTap cOut cIn j₀ s) n X i idx = s * X j₀ idx := by
  rw [convGrid_def, restrictGrid_apply, convLattice_apply]
  rw [Finset.sum_eq_single j₀
    (fun j _ hj ↦ Finset.sum_eq_zero fun q _ ↦ by simp [chanOriginTap, hj]) (by simp)]
  rw [Finset.sum_eq_single 0 (fun q _ hq ↦ by simp [chanOriginTap, hq])
    (fun h0 ↦ absurd zero_mem_cubeStencil3D h0)]
  simp only [chanOriginTap, and_self, ↓reduceIte, sub_zero]
  rw [extendZero_of_bounds X j₀
    (fun r ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (idx r).isLt⟩)]
  congr 2

private lemma convTransposeGrid_originTap_apply {cIn cOut : ℕ} (j₀ : Fin cIn) (s : ℝ)
    {nCoarse nFine : Fin 3 → ℕ} (hc : ∀ r, 0 < nCoarse r) (hf : ∀ r, 0 < nFine r)
    (X : GridTensor 3 cIn nCoarse) (i : Fin cOut) :
    convTransposeGrid 2 transposedStencil3D (chanOriginTap cOut cIn j₀ s)
      nCoarse nFine X i (fun r ↦ ⟨0, hf r⟩) = s * X j₀ (fun r ↦ ⟨0, hc r⟩) := by
  rw [convTransposeGrid_def, restrictGrid_apply, convTransposeLattice_apply]
  rw [Finset.sum_eq_single j₀
    (fun j _ hj ↦ Finset.sum_eq_zero fun q _ ↦ by simp [chanOriginTap, hj]) (by simp)]
  rw [Finset.sum_eq_single 0 (fun q _ hq ↦ by simp [chanOriginTap, hq])
    (fun h0 ↦ absurd zero_mem_transposedStencil3D h0)]
  split_ifs with hcond
  · simp only [chanOriginTap, and_self, ↓reduceIte]
    rw [extendZero_of_bounds X j₀
      (fun r ↦ ⟨by norm_num, by have := hc r; dsimp; omega⟩)]
    congr 2
  · exact absurd (fun _ ↦ by norm_num) hcond

/-- **Non-degenerate signed inhabitation of the depth-3 3D $\mathcal{U}_3$ hypothesis space across
mesh resolutions**: for every `N : ℕ` and target scalar `s : ℝ` (both positive and negative), there
exists a parameter tuple `θ : U3KernelTuple` such that `u3PrecondAtRes N θ` belongs to
`unetHypothesisSet`, is continuous, maps `(0, 0) ↦ 0`, and maps `(1, 0) ↦ s • 1` on
`EuclideanSpace ℝ (Fin (N ^ 3))`. -/
theorem exists_u3PrecondAtRes_mem_unetHypothesisSet (N : ℕ) (s : ℝ) :
    ∃ θ : U3KernelTuple,
      (u3MultiLevelUNetAtRes N θ).HasContinuousLayers ∧
      u3PrecondAtRes N θ ∈ unetHypothesisSet (u3MultiLevelUNetAtRes N) 3
        u3EncChannels_three u3OutChannels_three (u3ResNodeEquiv N) ∧
      Continuous (u3PrecondAtRes N θ) ∧
      u3PrecondAtRes N θ (0, 0) = 0 ∧
      u3PrecondAtRes N θ (WithLp.toLp 2 (fun _ ↦ 1), 0) = WithLp.toLp 2 (fun _ ↦ s) := by
  let kStem := chanOriginTap (u3EncChannels 2) (u3EncChannels 3) ⟨0, by decide⟩ 1
  let kHead := chanOriginTap (u3OutChannels 3) (u3OutChannels 2 + u3EncChannels 2)
    (Fin.natAdd (u3OutChannels 2) ⟨0, by decide⟩) s
  let θ : U3KernelTuple :=
    ((0, 0),
     fun j ↦ if hj : j = 2 then (hj ▸ kStem, 0) else (0, 0),
     fun _ ↦ (0, 0),
     fun j ↦ if hj : j = 2 then (hj ▸ kHead, 0) else (0, 0))
  have hmem : u3PrecondAtRes N θ ∈ unetHypothesisSet (u3MultiLevelUNetAtRes N) 3
      u3EncChannels_three u3OutChannels_three (u3ResNodeEquiv N) := by
    rw [unetHypothesisSet_def]; exact ⟨θ, rfl⟩
  have hzero : u3PrecondAtRes N θ (0, 0) = 0 :=
    u3PrecondAtRes_zero_of_zero_bias N θ rfl
      (fun j ↦ by dsimp [θ]; split_ifs <;> rfl) (fun _ ↦ rfl)
      (fun j ↦ by dsimp [θ]; split_ifs <;> rfl)
  refine ⟨θ, hasContinuousLayers_u3MultiLevelUNetAtRes N θ, hmem,
    continuous_u3PrecondAtRes N θ, hzero, ?_⟩
  have hrelu1 : NeuralNetwork.relu 1 = 1 := NeuralNetwork.relu_eq_self_of_nonneg zero_le_one
  let inp3 : GridTensor 3 (u3EncChannels 3) (u3ResGridShape N 3) := fun c _ ↦
    if c.cast u3EncChannels_three = (0 : Fin 2) then 1 else 0
  have hinp3 : ∀ idx, inp3 ⟨0, by decide⟩ idx = 1 := fun _ ↦ rfl
  have hphi2 : (u3MultiLevelUNetAtRes N θ).phiSucc 2 inp3 = fun _ _ ↦ 1 := by
    ext c idx
    rw [u3MultiLevelUNetAtRes_phiSucc]
    change NeuralNetwork.relu (convGridAffine cubeStencil3D kStem 0 (u3ResGridShape N 3) inp3 c idx)
      = 1
    rw [convGridAffine_zero_bias, convGrid_chanTap_apply ⟨0, by decide⟩ 1 inp3 c idx,
      hinp3 idx, one_mul, hrelu1]
  have heval3 : (u3MultiLevelUNetAtRes N θ).eval 3 inp3 = fun _ _ ↦ s := by
    rw [MultiLevelUNet.eval_succ, hphi2]
    ext c idx
    rw [u3MultiLevelUNetAtRes_psiSucc, u3DecAct_add_two 0, id_eq]
    change convGridAffine cubeStencil3D kHead 0 (u3ResGridShape N 3)
      (channelStack ((u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)) (fun _ _ ↦ 1)) c idx = s
    rw [convGridAffine_zero_bias,
      convGrid_chanTap_apply (Fin.natAdd (u3OutChannels 2) ⟨0, by decide⟩) s _ c idx]
    have hstk : channelStack (α := ((r : Fin 3) → Fin (u3ResGridShape N 2 r)) → ℝ)
        ((u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)) (fun _ _ ↦ 1)
        (Fin.natAdd (u3OutChannels 2) (⟨0, by decide⟩ : Fin (u3EncChannels 2))) idx = 1 := by
      rw [channelStack_right]
    change s * channelStack (α := ((r : Fin 3) → Fin (u3ResGridShape N 2 r)) → ℝ)
        ((u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)) (fun _ _ ↦ 1)
        (Fin.natAdd (u3OutChannels 2) (⟨0, by decide⟩ : Fin (u3EncChannels 2))) idx = s
    rw [hstk, mul_one]
  rw [u3PrecondAtRes, MultiLevelUNet.toEuclidPrecond_def]
  apply WithLp.ofLp_injective 2; ext k
  change (u3MultiLevelUNetAtRes N θ).eval 3 inp3
    ((0 : Fin 1).cast u3OutChannels_three.symm) (u3ResNodeEquiv N k) = s
  rw [heval3]

/-- Baseline `N = 21` inhabitation witness mapping `(0, 0) ↦ 0` and `(1, 0) ↦ 1` on
`EuclideanSpace ℝ (Fin (21 ^ 3))`. -/
theorem exists_u3Precond_mem_unetHypothesisSet :
    ∃ θ₀ : U3KernelTuple,
      (u3MultiLevelUNet θ₀).HasContinuousLayers ∧
      u3Precond θ₀ ∈
        unetHypothesisSet u3MultiLevelUNet 3 u3EncChannels_three u3OutChannels_three u3NodeEquiv ∧
      Continuous (u3Precond θ₀) ∧
      u3Precond θ₀ (0, 0) = 0 ∧
      u3Precond θ₀ (WithLp.toLp 2 (fun _ ↦ 1), 0) = WithLp.toLp 2 (fun _ ↦ 1) :=
  exists_u3PrecondAtRes_mem_unetHypothesisSet 21 1
private lemma u3EncChannels_pos (j : ℕ) : 0 < u3EncChannels j := by
  match j with | 0 | 1 | 2 => decide | _ + 3 => simp [u3EncChannels]
private lemma u3OutChannels_pos (j : ℕ) : 0 < u3OutChannels j := by
  match j with | 0 | 1 | 2 => decide | _ + 3 => simp [u3OutChannels]
private lemma u3StagePoolAtRes_const_one (N j : ℕ) :
    u3StagePoolAtRes N j (fun _ _ ↦ (1 : ℝ)) = fun _ _ ↦ 1 := by
  match j with
  | 0 | 1 | _ + 3 => ext c idx; simp [u3StagePoolAtRes, u3MaxPoolAtRes]
  | 2 => rfl

/-- **Active coarse-bottleneck and transposed-convolution propagation across all `L = 3` scales**:
for every `4 ≤ N` (so the coarsest grid `(N / 4)^3` is nonempty), there exists `θ : U3KernelTuple`
with zero top-stage skip weights whose evaluation propagates `(1, 0)` through all three encoder
stages, the `128`-channel `(N / 4)^3` bottleneck, and both stride-2 3D transposed-convolutional
upsampling stages `(N / 4)^3 → (N / 2)^3 → N^3` to a nonzero output on
`EuclideanSpace ℝ (Fin (N ^ 3))` while mapping `(0, 0) ↦ 0`. -/
theorem exists_u3PrecondAtRes_coarse_bottleneck_active (N : ℕ) (hN : 4 ≤ N) :
    ∃ θ : U3KernelTuple,
      (∀ (c : Fin (u3OutChannels 3)) (j : Fin (u3EncChannels 2)) (q : Fin 3 → ℤ),
        (θ.2.2.2 2).1 c (Fin.natAdd (u3OutChannels 2) j) q = 0) ∧
      u3PrecondAtRes N θ (0, 0) = 0 ∧
      u3PrecondAtRes N θ (WithLp.toLp 2 (fun _ ↦ 1), 0) ≠ 0 := by
  let θ : U3KernelTuple :=
    ((chanOriginTap (u3OutChannels 0) (u3EncChannels 0) ⟨0, u3EncChannels_pos 0⟩ 1, 0),
     fun j ↦ (chanOriginTap (u3EncChannels j) (u3EncChannels (j + 1))
       ⟨0, u3EncChannels_pos (j + 1)⟩ 1, 0),
     fun j ↦ (chanOriginTap (u3OutChannels j + u3EncChannels j)
       (u3OutChannels j + u3EncChannels j)
       ⟨0, Nat.add_pos_left (u3OutChannels_pos j) _⟩ 1, 0),
     fun j ↦ (chanOriginTap (u3OutChannels (j + 1))
       (u3OutChannels j + u3EncChannels j)
       ⟨0, Nat.add_pos_left (u3OutChannels_pos j) _⟩ 1, 0))
  refine ⟨θ, fun c j q ↦ ?_,
    u3PrecondAtRes_zero_of_zero_bias N θ rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), ?_⟩
  · dsimp only [θ, chanOriginTap]
    have hne : Fin.natAdd (u3OutChannels 2) j ≠ ⟨0, Nat.add_pos_left (u3OutChannels_pos 2) _⟩ := by
      intro h
      have hv : 32 + j.1 = 0 := congrArg Fin.val h
      omega
    simp [hne]
  · have hrelu1 : NeuralNetwork.relu 1 = 1 := NeuralNetwork.relu_eq_self_of_nonneg zero_le_one
    have hphi_one : ∀ (j : ℕ) (X : GridTensor 3 (u3EncChannels (j + 1))
        (u3ResGridShape N (j + 1))),
        (∀ idx, X ⟨0, u3EncChannels_pos (j + 1)⟩ idx = 1) →
          (u3MultiLevelUNetAtRes N θ).phiSucc j X = fun _ _ ↦ 1 := fun j X hX ↦ by
      have hconv : convGridAffine cubeStencil3D (θ.2.1 j).1 (θ.2.1 j).2
          (u3ResGridShape N (j + 1)) X = fun _ _ ↦ 1 := by
        ext c idx
        dsimp only [θ]
        rw [convGridAffine_zero_bias,
          convGrid_chanTap_apply ⟨0, u3EncChannels_pos (j + 1)⟩ 1 X c idx, hX idx, one_mul]
      ext c idx
      rw [u3MultiLevelUNetAtRes_phiSucc, hconv, u3StagePoolAtRes_const_one, hrelu1]
    let inp3 : GridTensor 3 (u3EncChannels 3) (u3ResGridShape N 3) := fun c _ ↦
      if c.cast u3EncChannels_three = (0 : Fin 2) then 1 else 0
    have hphi2 : (u3MultiLevelUNetAtRes N θ).phiSucc 2 inp3 = fun _ _ ↦ 1 :=
      hphi_one 2 inp3 fun _ ↦ rfl
    have hphi1 : (u3MultiLevelUNetAtRes N θ).phiSucc 1 (fun _ _ ↦ 1) = fun _ _ ↦ 1 :=
      hphi_one 1 _ fun _ ↦ rfl
    have hphi0_step : (u3MultiLevelUNetAtRes N θ).phiSucc 0 (fun _ _ ↦ 1) = fun _ _ ↦ 1 :=
      hphi_one 0 _ fun _ ↦ rfl
    have heval0 : (u3MultiLevelUNetAtRes N θ).eval 0 (fun _ _ ↦ 1) = fun _ _ ↦ 1 := by
      rw [MultiLevelUNet.eval_zero]; ext c idx
      change (u3MultiLevelUNetAtRes N θ).phi0 (fun _ _ ↦ 1) c idx = 1
      rw [u3MultiLevelUNetAtRes_phi0]
      dsimp only [θ]
      rw [convGridAffine_zero_bias,
        convGrid_chanTap_apply ⟨0, u3EncChannels_pos 0⟩ 1 _ c idx, one_mul, hrelu1]
    let z : ∀ j, (r : Fin 3) → Fin (u3ResGridShape N j r) :=
      fun j r ↦ ⟨0, u3ResGridShape_pos hN j r⟩
    have heval1 : (u3MultiLevelUNetAtRes N θ).eval 1 (fun _ _ ↦ 1)
        ⟨0, u3OutChannels_pos 1⟩ (z 1) = 1 := by
      rw [MultiLevelUNet.eval_succ, hphi0_step, heval0, u3MultiLevelUNetAtRes_psiSucc,
        u3DecAct_zero, u3TransposedUpsampleAtRes]
      dsimp only [θ]
      rw [convGridAffine_zero_bias, convTransposeGridAffine_zero_bias,
        convGrid_chanTap_apply _ 1 _ _ (z 1), one_mul,
        convTransposeGrid_originTap_apply _ 1 (u3ResGridShape_pos hN 0)
          (u3ResGridShape_pos hN 1) _ _, one_mul]
      have hch : (⟨0, Nat.add_pos_left (u3OutChannels_pos 0) _⟩ :
          Fin (u3OutChannels 0 + u3EncChannels 0)) =
            Fin.castAdd (u3EncChannels 0) ⟨0, u3OutChannels_pos 0⟩ := rfl
      rw [hch, channelStack_left, hrelu1]
    have heval2 : (u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)
        ⟨0, u3OutChannels_pos 2⟩ (z 2) = 1 := by
      rw [MultiLevelUNet.eval_succ, hphi1, u3MultiLevelUNetAtRes_psiSucc, u3DecAct_one,
        u3TransposedUpsampleAtRes]
      dsimp only [θ]
      rw [convGridAffine_zero_bias, convTransposeGridAffine_zero_bias,
        convGrid_chanTap_apply _ 1 _ _ (z 2), one_mul,
        convTransposeGrid_originTap_apply _ 1 (u3ResGridShape_pos hN 1)
          (u3ResGridShape_pos hN 2) _ _, one_mul]
      have hch : (⟨0, Nat.add_pos_left (u3OutChannels_pos 1) _⟩ :
          Fin (u3OutChannels 1 + u3EncChannels 1)) =
            Fin.castAdd (u3EncChannels 1) ⟨0, u3OutChannels_pos 1⟩ := rfl
      rw [hch, channelStack_left, heval1, hrelu1]
    have heval3 : (u3MultiLevelUNetAtRes N θ).eval 3 inp3
        ((0 : Fin 1).cast u3OutChannels_three.symm) (z 3) = 1 := by
      rw [MultiLevelUNet.eval_succ, hphi2, u3MultiLevelUNetAtRes_psiSucc, u3DecAct_add_two 0,
        id_eq]
      change convGridAffine cubeStencil3D (θ.2.2.2 2).1 (θ.2.2.2 2).2 (u3ResGridShape N 3)
        (channelStack ((u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)) (fun _ _ ↦ 1))
        ((0 : Fin 1).cast u3OutChannels_three.symm) (z 3) = 1
      dsimp only [θ]
      rw [convGridAffine_zero_bias, convGrid_chanTap_apply _ 1 _ _ (z 3), one_mul]
      have hch : (⟨0, Nat.add_pos_left (u3OutChannels_pos 2) _⟩ :
          Fin (u3OutChannels 2 + u3EncChannels 2)) =
            Fin.castAdd (u3EncChannels 2) ⟨0, u3OutChannels_pos 2⟩ := rfl
      have hstk : channelStack (α := ((r : Fin 3) → Fin (u3ResGridShape N 2 r)) → ℝ)
          ((u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)) (fun _ _ ↦ 1)
          (Fin.castAdd (u3EncChannels 2) ⟨0, u3OutChannels_pos 2⟩) (z 2) = 1 := by
        rw [channelStack_left, heval2]
      change channelStack (α := ((r : Fin 3) → Fin (u3ResGridShape N 2 r)) → ℝ)
          ((u3MultiLevelUNetAtRes N θ).eval 2 (fun _ _ ↦ 1)) (fun _ _ ↦ 1)
          ⟨0, Nat.add_pos_left (u3OutChannels_pos 2) _⟩ (z 2) = 1
      rw [hch, hstk]
    intro hzero
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (N ^ 3)) ↦
      v.ofLp ((u3ResNodeEquiv N).symm (z 3))) hzero
    simp only [u3PrecondAtRes, MultiLevelUNet.toEuclidPrecond_def, Equiv.apply_symm_apply] at hk
    exact one_ne_zero (heval3.symm.trans hk)
end ConcreteU3Architecture

/-! ### 4. Finite-Dimensional $\mathbb{R}^t$ Parameterization and Table 1 Schedule -/

section FiniteDimensionalParamAndTable1

/-- Exact cardinality $3^3 = 27$ of the cubic 3D stencil `cubeStencil3D`. -/
theorem cubeStencil3D_card : cubeStencil3D.card = 27 := by
  simp only [cubeStencil3D, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  decide

/-- Exact cardinality $3^3 = 27$ of the transposed-convolution 3D stencil `transposedStencil3D`. -/
theorem transposedStencil3D_card : transposedStencil3D.card = 27 := by
  simp only [transposedStencil3D, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  decide

/-- Finite index type enumerating all active scalar trainable parameters (kernels on their
$3 \times 3 \times 3$ stencils and per-channel biases) used by `u3MultiLevelUNetAtRes` at
depth `L = 3`. -/
abbrev U3ParamIndex : Type :=
  (Fin (u3OutChannels 0) × Fin (u3EncChannels 0) × ↥cubeStencil3D) ⊕
  Fin (u3OutChannels 0) ⊕
  (Σ j : Fin 3, Fin (u3EncChannels j.1) × Fin (u3EncChannels (j.1 + 1)) × ↥cubeStencil3D) ⊕
  (Σ j : Fin 3, Fin (u3EncChannels j.1)) ⊕
  (Σ j : Fin 2, Fin (u3OutChannels j.1 + u3EncChannels j.1) ×
    Fin (u3OutChannels j.1 + u3EncChannels j.1) × ↥transposedStencil3D) ⊕
  (Σ j : Fin 2, Fin (u3OutChannels j.1 + u3EncChannels j.1)) ⊕
  (Σ j : Fin 3, Fin (u3OutChannels (j.1 + 1)) ×
    Fin (u3OutChannels j.1 + u3EncChannels j.1) × ↥cubeStencil3D) ⊕
  (Σ j : Fin 3, Fin (u3OutChannels (j.1 + 1)))

/-- Total finite-dimensional trainable parameter count $t$ for `u3MultiLevelUNetAtRes` at
depth `L = 3`. -/
def u3ActiveParamDim : ℕ := Fintype.card U3ParamIndex

/-- Exact parameter count $t = 3{,}487{,}937$ for the active weights of `u3MultiLevelUNetAtRes`
across its $3^3$ convolution and transposed-convolution stencils and channel biases. -/
theorem u3ActiveParamDim_eq : u3ActiveParamDim = 3487937 := by
  unfold u3ActiveParamDim U3ParamIndex
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_coe, cubeStencil3D_card, transposedStencil3D_card, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.coe_ofNat_eq_mod]
  norm_num [u3OutChannels, u3EncChannels]

/-- Canonical bijection between active parameter coordinates `U3ParamIndex` and
`Fin u3ActiveParamDim`. -/
noncomputable def u3ParamIndexEquiv : U3ParamIndex ≃ Fin u3ActiveParamDim :=
  Fintype.equivFin U3ParamIndex

/-- Map a finite-dimensional parameter vector `θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)` to a
full `U3KernelTuple` by placing each active coordinate on its $3^3$ stencil and zero elsewhere. -/
noncomputable def u3Unpack (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) : U3KernelTuple :=
  let v : U3ParamIndex → ℝ := fun idx ↦ θ.ofLp (u3ParamIndexEquiv idx)
  ((fun c c' q ↦ if hq : q ∈ cubeStencil3D then v (.inl (c, c', ⟨q, hq⟩)) else 0,
    fun c ↦ v (.inr (.inl c))),
   fun j ↦ if hj : j < 3 then
      (fun c c' q ↦ if hq : q ∈ cubeStencil3D then
          v (.inr (.inr (.inl ⟨⟨j, hj⟩, (c, c', ⟨q, hq⟩)⟩))) else 0,
        fun c ↦ v (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, c⟩)))))
     else (0, 0),
   fun j ↦ if hj : j < 2 then
      (fun c c' q ↦ if hq : q ∈ transposedStencil3D then
          v (.inr (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, (c, c', ⟨q, hq⟩)⟩))))) else 0,
        fun c ↦ v (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, c⟩)))))))
     else (0, 0),
   fun j ↦ if hj : j < 3 then
      (fun c c' q ↦ if hq : q ∈ cubeStencil3D then
          v (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, (c, c', ⟨q, hq⟩)⟩))))))) else 0,
        fun c ↦ v (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨j, hj⟩, c⟩))))))))
     else (0, 0))

/-- Read out the active finite-dimensional coordinates of `θ : U3KernelTuple` at a given
`U3ParamIndex`. -/
def u3PackCoord (θ : U3KernelTuple) : U3ParamIndex → ℝ
  | .inl (c, c', q) => θ.1.1 c c' q.1
  | .inr (.inl c) => θ.1.2 c
  | .inr (.inr (.inl ⟨j, (c, c', q)⟩)) => (θ.2.1 j.1).1 c c' q.1
  | .inr (.inr (.inr (.inl ⟨j, c⟩))) => (θ.2.1 j.1).2 c
  | .inr (.inr (.inr (.inr (.inl ⟨j, (c, c', q)⟩)))) => (θ.2.2.1 j.1).1 c c' q.1
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨j, c⟩))))) => (θ.2.2.1 j.1).2 c
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, (c, c', q)⟩)))))) => (θ.2.2.2 j.1).1 c c' q.1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, c⟩)))))) => (θ.2.2.2 j.1).2 c

/-- Pack the active trainable weights of `θ : U3KernelTuple` into the finite-dimensional
Euclidean space `EuclideanSpace ℝ (Fin u3ActiveParamDim)`. -/
noncomputable def u3Pack (θ : U3KernelTuple) : EuclideanSpace ℝ (Fin u3ActiveParamDim) :=
  WithLp.toLp 2 fun k ↦ u3PackCoord θ (u3ParamIndexEquiv.symm k)

/-- Additivity of `u3Unpack`. -/
theorem u3Unpack_add (θ₁ θ₂ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    u3Unpack (θ₁ + θ₂) = u3Unpack θ₁ + u3Unpack θ₂ := by
  refine Prod.ext (Prod.ext (by ext; dsimp [u3Unpack]; split_ifs <;> simp)
    (by ext; dsimp [u3Unpack]))
    (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)))
  · by_cases hj : j < 3 <;> simp only [u3Unpack, hj, ↓reduceDIte, Pi.add_apply, Prod.mk_add_mk]
    · refine Prod.ext (by ext; dsimp; split_ifs <;> simp) (by ext; simp)
    · simp
  · by_cases hj : j < 2 <;> simp only [u3Unpack, hj, ↓reduceDIte, Pi.add_apply, Prod.mk_add_mk]
    · refine Prod.ext (by ext; dsimp; split_ifs <;> simp) (by ext; simp)
    · simp
  · by_cases hj : j < 3 <;> simp only [u3Unpack, hj, ↓reduceDIte, Pi.add_apply, Prod.mk_add_mk]
    · refine Prod.ext (by ext; dsimp; split_ifs <;> simp) (by ext; simp)
    · simp

/-- Scalar homogeneity of `u3Unpack`. -/
theorem u3Unpack_smul (a : ℝ) (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    u3Unpack (a • θ) = a • u3Unpack θ := by
  refine Prod.ext (Prod.ext (by ext; dsimp [u3Unpack]; split_ifs <;> simp)
    (by ext; dsimp [u3Unpack]))
    (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)))
  · by_cases hj : j < 3 <;> simp only [u3Unpack, hj, ↓reduceDIte, Pi.smul_apply, Prod.smul_mk]
    · refine Prod.ext (by ext; dsimp; split_ifs <;> simp) (by ext; simp)
    · simp
  · by_cases hj : j < 2 <;> simp only [u3Unpack, hj, ↓reduceDIte, Pi.smul_apply, Prod.smul_mk]
    · refine Prod.ext (by ext; dsimp; split_ifs <;> simp) (by ext; simp)
    · simp
  · by_cases hj : j < 3 <;> simp only [u3Unpack, hj, ↓reduceDIte, Pi.smul_apply, Prod.smul_mk]
    · refine Prod.ext (by ext; dsimp; split_ifs <;> simp) (by ext; simp)
    · simp

private lemma continuous_u3Coord (idx : U3ParamIndex) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦
      θ.ofLp (u3ParamIndexEquiv idx)) :=
  (continuous_apply (u3ParamIndexEquiv idx)).comp (PiLp.continuous_ofLp 2 _)

/-- Continuity of `u3Unpack : EuclideanSpace ℝ (Fin u3ActiveParamDim) → U3KernelTuple`. -/
theorem continuous_u3Unpack : Continuous u3Unpack := by
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_)
    (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · refine continuous_pi fun c ↦ continuous_pi fun c' ↦ continuous_pi fun q ↦ ?_
    by_cases hq : q ∈ cubeStencil3D
    · simpa [u3Unpack, hq] using continuous_u3Coord (.inl (c, c', ⟨q, hq⟩))
    · simpa [u3Unpack, hq] using continuous_const
  · exact continuous_pi fun c ↦ continuous_u3Coord (.inr (.inl c))
  · refine continuous_pi fun j ↦ ?_
    by_cases hj : j < 3
    · simp only [hj, ↓reduceDIte]
      refine Continuous.prodMk
        (continuous_pi fun c ↦ continuous_pi fun c' ↦ continuous_pi fun q ↦ ?_)
        (continuous_pi fun c ↦ continuous_u3Coord (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, c⟩)))))
      by_cases hq : q ∈ cubeStencil3D
      · simpa [hq] using continuous_u3Coord (.inr (.inr (.inl ⟨⟨j, hj⟩, (c, c', ⟨q, hq⟩)⟩)))
      · simpa [hq] using continuous_const
    · simp only [hj, ↓reduceDIte]; exact continuous_const
  · refine continuous_pi fun j ↦ ?_
    by_cases hj : j < 2
    · simp only [hj, ↓reduceDIte]
      refine Continuous.prodMk
        (continuous_pi fun c ↦ continuous_pi fun c' ↦ continuous_pi fun q ↦ ?_)
        (continuous_pi fun c ↦
          continuous_u3Coord (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, c⟩)))))))
      by_cases hq : q ∈ transposedStencil3D
      · simpa [hq] using
          continuous_u3Coord (.inr (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, (c, c', ⟨q, hq⟩)⟩)))))
      · simpa [hq] using continuous_const
    · simp only [hj, ↓reduceDIte]; exact continuous_const
  · refine continuous_pi fun j ↦ ?_
    by_cases hj : j < 3
    · simp only [hj, ↓reduceDIte]
      refine Continuous.prodMk
        (continuous_pi fun c ↦ continuous_pi fun c' ↦ continuous_pi fun q ↦ ?_)
        (continuous_pi fun c ↦
          continuous_u3Coord (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨j, hj⟩, c⟩))))))))
      by_cases hq : q ∈ cubeStencil3D
      · simpa [hq] using
          continuous_u3Coord
            (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨j, hj⟩, (c, c', ⟨q, hq⟩)⟩)))))))
      · simpa [hq] using continuous_const
    · simp only [hj, ↓reduceDIte]; exact continuous_const

/-- Continuity of `u3Pack : U3KernelTuple → EuclideanSpace ℝ (Fin u3ActiveParamDim)`. -/
theorem continuous_u3Pack : Continuous u3Pack := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  rcases u3ParamIndexEquiv.symm k with
    ⟨c, c', q⟩ | c | ⟨j, c, c', q⟩ | ⟨j, c⟩ | ⟨j, c, c', q⟩ | ⟨j, c⟩ |
      ⟨j, c, c', q⟩ | ⟨j, c⟩
  · exact (continuous_apply q.1).comp ((continuous_apply c').comp ((continuous_apply c).comp
      (continuous_fst.comp continuous_fst)))
  · exact (continuous_apply c).comp (continuous_snd.comp continuous_fst)
  · exact (continuous_apply q.1).comp ((continuous_apply c').comp ((continuous_apply c).comp
      (continuous_fst.comp ((continuous_apply j.1).comp (continuous_fst.comp continuous_snd)))))
  · exact (continuous_apply c).comp (continuous_snd.comp ((continuous_apply j.1).comp
      (continuous_fst.comp continuous_snd)))
  · exact (continuous_apply q.1).comp ((continuous_apply c').comp ((continuous_apply c).comp
      (continuous_fst.comp ((continuous_apply j.1).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
  · exact (continuous_apply c).comp (continuous_snd.comp ((continuous_apply j.1).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  · exact (continuous_apply q.1).comp ((continuous_apply c').comp ((continuous_apply c).comp
      (continuous_fst.comp ((continuous_apply j.1).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  · exact (continuous_apply c).comp (continuous_snd.comp ((continuous_apply j.1).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- Right-inverse identity `u3Pack (u3Unpack θ) = θ` on
`EuclideanSpace ℝ (Fin u3ActiveParamDim)`. -/
@[simp] theorem u3Pack_u3Unpack (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    u3Pack (u3Unpack θ) = θ := by
  apply WithLp.ofLp_injective 2
  ext k
  have hcoord : ∀ idx : U3ParamIndex,
      u3PackCoord (u3Unpack θ) idx = θ.ofLp (u3ParamIndexEquiv idx) := fun idx ↦ by
    rcases idx with ⟨c, c', q⟩ | c | ⟨j, c, c', q⟩ | ⟨j, c⟩ | ⟨j, c, c', q⟩ | ⟨j, c⟩ |
      ⟨j, c, c', q⟩ | ⟨j, c⟩
    · simp [u3PackCoord, u3Unpack, q.2]
    · simp [u3PackCoord, u3Unpack]
    · simp [u3PackCoord, u3Unpack, j.isLt, q.2]
    · simp [u3PackCoord, u3Unpack, j.isLt]
    · have hj : (j.1 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp j.isLt
      simp [u3PackCoord, u3Unpack, hj, q.2]
    · have hj : (j.1 : ℕ) ≤ 1 := Nat.lt_succ_iff.mp j.isLt
      simp [u3PackCoord, u3Unpack, hj]
    · simp [u3PackCoord, u3Unpack, j.isLt, q.2]
    · simp [u3PackCoord, u3Unpack, j.isLt]
  simp only [u3Pack, WithLp.toLp_ofLp, hcoord, Equiv.apply_symm_apply]

/-- Finite-dimensional $\mathbb{R}^t$-parametrized two-channel Euclidean preconditioner
`u3PrecondVecAtRes N θ := u3PrecondAtRes N (u3Unpack θ)` (`θ ∈ ℝ^t`, `t = u3ActiveParamDim`). -/
noncomputable def u3PrecondVecAtRes (N : ℕ) (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    EuclideanSpace ℝ (Fin (N ^ 3)) × EuclideanSpace ℝ (Fin (N ^ 3)) →
      EuclideanSpace ℝ (Fin (N ^ 3)) :=
  u3PrecondAtRes N (u3Unpack θ)
theorem u3PrecondVecAtRes_def (N : ℕ) (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    u3PrecondVecAtRes N θ = u3PrecondAtRes N (u3Unpack θ) := by rfl

/-- Baseline `N = 21` finite-dimensional $\mathbb{R}^t$-parametrized preconditioner
`u3PrecondVec θ`. -/
noncomputable abbrev u3PrecondVec (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    EuclideanSpace ℝ (Fin (21 ^ 3)) × EuclideanSpace ℝ (Fin (21 ^ 3)) →
      EuclideanSpace ℝ (Fin (21 ^ 3)) :=
  u3PrecondVecAtRes 21 θ

/-- Input continuity of `u3PrecondVecAtRes N θ` for any `N : ℕ` and `θ ∈ ℝ^t`. -/
theorem continuous_u3PrecondVecAtRes (N : ℕ) (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    Continuous (u3PrecondVecAtRes N θ) :=
  continuous_u3PrecondAtRes N (u3Unpack θ)

/-- Input continuity of baseline `u3PrecondVec θ` for any `θ ∈ ℝ^t`. -/
theorem continuous_u3PrecondVec (θ : EuclideanSpace ℝ (Fin u3ActiveParamDim)) :
    Continuous (u3PrecondVec θ) :=
  continuous_u3PrecondVecAtRes 21 θ

/-- Parameter continuity of `θ ↦ u3PrecondVecAtRes N θ vd` on the finite-dimensional Euclidean
parameter space `EuclideanSpace ℝ (Fin u3ActiveParamDim)`. -/
theorem continuous_u3PrecondVecAtRes_theta (N : ℕ)
    (vd : EuclideanSpace ℝ (Fin (N ^ 3)) × EuclideanSpace ℝ (Fin (N ^ 3))) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦ u3PrecondVecAtRes N θ vd) :=
  (continuous_u3PrecondAtRes_theta N vd).comp continuous_u3Unpack

/-- Parameter continuity of baseline `θ ↦ u3PrecondVec θ vd` on `ℝ^t`. -/
theorem continuous_u3PrecondVec_theta
    (vd : EuclideanSpace ℝ (Fin (21 ^ 3)) × EuclideanSpace ℝ (Fin (21 ^ 3))) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin u3ActiveParamDim) ↦ u3PrecondVec θ vd) :=
  continuous_u3PrecondVecAtRes_theta 21 vd

private lemma convLattice_congr_stencil {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    {k₁ k₂ : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ}
    (hk : ∀ i j, ∀ q ∈ S, k₁ i j q = k₂ i j q) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convLattice S k₁ X = convLattice S k₂ X := by
  ext i p
  simp only [convLattice_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  rw [hk i j q hq]

private lemma convGridAffine_congr_stencil {d cIn cOut : ℕ} (S : Finset (Fin d → ℤ))
    {k₁ k₂ : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ}
    (hk : ∀ i j, ∀ q ∈ S, k₁ i j q = k₂ i j q)
    {b₁ b₂ : Fin cOut → ℝ} (hb : b₁ = b₂) (n : Fin d → ℕ) (X : GridTensor d cIn n) :
    convGridAffine S k₁ b₁ n X = convGridAffine S k₂ b₂ n X := by
  ext i idx
  simp only [convGridAffine_apply, convGrid_def, restrictGrid_apply,
    convLattice_congr_stencil S hk, hb]

private lemma convTransposeLattice_congr_stencil {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) {k₁ k₂ : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ}
    (hk : ∀ i j, ∀ q ∈ S, k₁ i j q = k₂ i j q) (X : Fin cIn → (Fin d → ℤ) → ℝ) :
    convTransposeLattice stride S k₁ X = convTransposeLattice stride S k₂ X := by
  ext i p
  simp only [convTransposeLattice_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  split_ifs <;> simp [hk i j q hq]

private lemma convTransposeGridAffine_congr_stencil {d cIn cOut : ℕ} (stride : ℕ)
    (S : Finset (Fin d → ℤ)) {k₁ k₂ : Fin cOut → Fin cIn → (Fin d → ℤ) → ℝ}
    (hk : ∀ i j, ∀ q ∈ S, k₁ i j q = k₂ i j q) {b₁ b₂ : Fin cOut → ℝ} (hb : b₁ = b₂)
    (nCoarse nFine : Fin d → ℕ) (X : GridTensor d cIn nCoarse) :
    convTransposeGridAffine stride S k₁ b₁ nCoarse nFine X =
      convTransposeGridAffine stride S k₂ b₂ nCoarse nFine X := by
  ext i idx
  simp only [convTransposeGridAffine_apply, convTransposeGrid_def, restrictGrid_apply,
    convTransposeLattice_congr_stencil stride S hk, hb]

/-- Exact invariance of `u3MultiLevelUNetAtRes` evaluation under `u3Unpack ∘ u3Pack` at every
depth `L ≤ 3`. -/
theorem u3MultiLevelUNetAtRes_eval_u3Unpack_u3Pack (N : ℕ) (θ : U3KernelTuple) :
    ∀ L : ℕ, L ≤ 3 → ∀ X : GridTensor 3 (u3EncChannels L) (u3ResGridShape N L),
      (u3MultiLevelUNetAtRes N (u3Unpack (u3Pack θ))).eval L X =
        (u3MultiLevelUNetAtRes N θ).eval L X := by
  intro L hL X
  have hphi0 : ∀ Y, (u3MultiLevelUNetAtRes N (u3Unpack (u3Pack θ))).phi0 Y =
      (u3MultiLevelUNetAtRes N θ).phi0 Y := by
    intro Y
    ext c idx
    dsimp only [u3MultiLevelUNetAtRes]
    rw [convGridAffine_congr_stencil cubeStencil3D (k₂ := θ.1.1) (b₂ := θ.1.2)
      (fun c c' q hq ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hq])
      (funext fun c ↦ by simp [u3Unpack, u3Pack, u3PackCoord])]
  have hphiSucc : ∀ j, j < 3 → ∀ Y,
      (u3MultiLevelUNetAtRes N (u3Unpack (u3Pack θ))).phiSucc j Y =
        (u3MultiLevelUNetAtRes N θ).phiSucc j Y := by
    intro j hj Y
    ext c idx
    dsimp only [u3MultiLevelUNetAtRes]
    rw [convGridAffine_congr_stencil cubeStencil3D (k₂ := (θ.2.1 j).1) (b₂ := (θ.2.1 j).2)
      (fun c c' q hq ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hj, hq])
      (funext fun c ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hj])]
  have hup : ∀ j, j < 3 → ∀ Y,
      u3TransposedUpsampleAtRes N (u3Unpack (u3Pack θ)).2.2.1 j Y =
        u3TransposedUpsampleAtRes N θ.2.2.1 j Y := by
    intro j hj Y
    match j with
    | 0 =>
      exact convTransposeGridAffine_congr_stencil 2 transposedStencil3D
        (k₂ := (θ.2.2.1 0).1) (b₂ := (θ.2.2.1 0).2)
        (fun c c' q hq ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hq])
        (funext fun c ↦ by simp [u3Unpack, u3Pack, u3PackCoord]) _ _ Y
    | 1 =>
      exact convTransposeGridAffine_congr_stencil 2 transposedStencil3D
        (k₂ := (θ.2.2.1 1).1) (b₂ := (θ.2.2.1 1).2)
        (fun c c' q hq ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hq])
        (funext fun c ↦ by simp [u3Unpack, u3Pack, u3PackCoord]) _ _ Y
    | 2 => rfl
    | _ + 3 => omega
  have hpsiSucc : ∀ j, j < 3 → ∀ Y,
      (u3MultiLevelUNetAtRes N (u3Unpack (u3Pack θ))).psiSucc j Y =
        (u3MultiLevelUNetAtRes N θ).psiSucc j Y := by
    intro j hj Y
    ext c idx
    dsimp only [u3MultiLevelUNetAtRes]
    rw [hup j hj Y,
      convGridAffine_congr_stencil cubeStencil3D (k₂ := (θ.2.2.2 j).1) (b₂ := (θ.2.2.2 j).2)
        (fun c c' q hq ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hj, hq])
        (funext fun c ↦ by simp [u3Unpack, u3Pack, u3PackCoord, hj])]
  induction L with
  | zero =>
    rw [MultiLevelUNet.eval_zero, MultiLevelUNet.eval_zero, hphi0 X]
    rfl
  | succ j ih =>
    rw [MultiLevelUNet.eval_succ, MultiLevelUNet.eval_succ, hphiSucc j (by omega),
      ih (by omega), hpsiSucc j (by omega)]

/-- Projection invariance of `u3PrecondAtRes`: for every `θ : U3KernelTuple`, packing into
`ℝ^t` and unpacking reproduces `u3PrecondAtRes N θ` identically. -/
theorem u3PrecondAtRes_u3Unpack_u3Pack (N : ℕ) (θ : U3KernelTuple) :
    u3PrecondVecAtRes N (u3Pack θ) = u3PrecondAtRes N θ := by
  ext vd k
  simp only [u3PrecondVecAtRes, u3PrecondAtRes, MultiLevelUNet.toEuclidPrecond_def]
  rw [u3MultiLevelUNetAtRes_eval_u3Unpack_u3Pack N θ 3 (le_refl 3)]

/-- Exact equality between the $\mathcal{U}_3$ hypothesis set parametrized by `U3KernelTuple` and
the range of `u3PrecondVecAtRes N` over the finite-dimensional Euclidean space `ℝ^t`
(`t = u3ActiveParamDim`):
$\mathcal{H} = \{ \mathcal{U}_3(\cdot; \theta) \}_{\theta \in \mathbb{R}^t}$. -/
theorem unetHypothesisSet_u3MultiLevelUNetAtRes_eq_range_vec (N : ℕ) :
    unetHypothesisSet (u3MultiLevelUNetAtRes N) 3 u3EncChannels_three u3OutChannels_three
      (u3ResNodeEquiv N) = Set.range (u3PrecondVecAtRes N) := by
  ext f
  simp only [unetHypothesisSet_def, Set.mem_range]
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨u3Pack θ, ?_⟩, fun ⟨θ, hθ⟩ ↦ ⟨u3Unpack θ, hθ⟩⟩
  rw [u3PrecondAtRes_u3Unpack_u3Pack]
  exact hθ

/-- Signed fine-grid inhabitation witness in `EuclideanSpace ℝ (Fin u3ActiveParamDim)`. -/
theorem exists_u3PrecondVecAtRes_mem_unetHypothesisSet (N : ℕ) (s : ℝ) :
    ∃ θ : EuclideanSpace ℝ (Fin u3ActiveParamDim),
      u3PrecondVecAtRes N θ ∈ unetHypothesisSet (u3MultiLevelUNetAtRes N) 3
        u3EncChannels_three u3OutChannels_three (u3ResNodeEquiv N) ∧
      Continuous (u3PrecondVecAtRes N θ) ∧
      u3PrecondVecAtRes N θ (0, 0) = 0 ∧
      u3PrecondVecAtRes N θ (WithLp.toLp 2 (fun _ ↦ 1), 0) = WithLp.toLp 2 (fun _ ↦ s) := by
  obtain ⟨θ₀, -, hmem, hcont, h0, hs⟩ := exists_u3PrecondAtRes_mem_unetHypothesisSet N s
  refine ⟨u3Pack θ₀, by rw [unetHypothesisSet_def]; exact ⟨u3Unpack (u3Pack θ₀), rfl⟩,
    continuous_u3PrecondVecAtRes N (u3Pack θ₀), ?_, ?_⟩
  · simpa [u3PrecondAtRes_u3Unpack_u3Pack] using h0
  · simpa [u3PrecondAtRes_u3Unpack_u3Pack] using hs

/-- Finite-dimensional `ℝ^t` witness for active coarse-bottleneck propagation across all `L = 3`
scales when `4 ≤ N`. -/
theorem exists_u3PrecondVecAtRes_coarse_bottleneck_active (N : ℕ) (hN : 4 ≤ N) :
    ∃ θ : EuclideanSpace ℝ (Fin u3ActiveParamDim),
      (∀ (c : Fin (u3OutChannels 3)) (j : Fin (u3EncChannels 2)) (q : Fin 3 → ℤ),
        ((u3Unpack θ).2.2.2 2).1 c (Fin.natAdd (u3OutChannels 2) j) q = 0) ∧
      u3PrecondVecAtRes N θ (0, 0) = 0 ∧
      u3PrecondVecAtRes N θ (WithLp.toLp 2 (fun _ ↦ 1), 0) ≠ 0 := by
  obtain ⟨θ₀, hskip, h0, hne⟩ := exists_u3PrecondAtRes_coarse_bottleneck_active N hN
  refine ⟨u3Pack θ₀, fun c j q ↦ ?_, ?_, ?_⟩
  · dsimp only [u3Unpack, u3Pack, u3PackCoord]
    by_cases hq : q ∈ cubeStencil3D
    · simp only [Nat.lt_add_one, ↓reduceDIte, hq]
      convert hskip c j q
      simp
    · simp [hq]
  · simpa [u3PrecondAtRes_u3Unpack_u3Pack] using h0
  · simpa [u3PrecondAtRes_u3Unpack_u3Pack] using hne

/-- Input channel counts across the seven rows of Table 1. -/
def u3Table1InputChannels : Fin 7 → ℕ := ![2, 32, 64, 128, 128, 64, 32]

/-- Output channel counts across the seven rows of Table 1. -/
def u3Table1OutputChannels : Fin 7 → ℕ := ![32, 64, 128, 128, 64, 32, 1]

/-- Cubic grid side lengths at input across the seven rows of Table 1 (`N = 21`). -/
def u3Table1InputGridSide : Fin 7 → ℕ := ![21, 21, 10, 5, 5, 10, 21]

/-- Cubic grid side lengths at output across the seven rows of Table 1 (`N = 21`). -/
def u3Table1OutputGridSide : Fin 7 → ℕ := ![21, 10, 5, 5, 10, 21, 21]

/-- Trainable parameter counts reported per row in Table 1. -/
def u3Table1ParamCounts : Fin 7 → ℕ := ![13840, 55296, 221184, 442368, 286784, 71912, 545]

/-- Total parameter count summed across the seven rows of Table 1. -/
def u3Table1TotalParams : ℕ := ∑ i : Fin 7, u3Table1ParamCounts i

/-- Exact Table 1 parameter sum $13{,}840 + 55{,}296 + 221{,}184 + 442{,}368 + 286{,}784 +
71{,}912 + 545 = 1{,}091{,}929$. -/
theorem u3Table1TotalParams_eq : u3Table1TotalParams = 1091929 := by
  decide

/-- The Table 1 total parameter count satisfies $\theta \approx 10^6$ ($900{,}000 \le t \le
1{,}100{,}000$). -/
theorem u3Table1TotalParams_near_one_million :
    900000 ≤ u3Table1TotalParams ∧ u3Table1TotalParams ≤ 1100000 := by
  rw [u3Table1TotalParams_eq]; decide

/-- Exact $3^3$ convolution parameter counts for Stages 2, 3, and 4 of Table 1 and exact
$2^3 + 3^3$ transposed-convolution + skip-convolution + bias parameter count for Stage 5. -/
theorem u3Table1_stage_kernel_formulas :
    u3Table1InputChannels 1 * u3Table1OutputChannels 1 * 27 = u3Table1ParamCounts 1 ∧
    u3Table1InputChannels 2 * u3Table1OutputChannels 2 * 27 = u3Table1ParamCounts 2 ∧
    u3Table1InputChannels 3 * u3Table1OutputChannels 3 * 27 = u3Table1ParamCounts 3 ∧
    u3Table1InputChannels 4 * u3Table1OutputChannels 4 * 8 +
      (u3Table1OutputChannels 4 + u3Table1OutputChannels 4) *
        u3Table1OutputChannels 4 * 27 + u3Table1OutputChannels 4 =
      u3Table1ParamCounts 4 := by
  decide

/-- Stage 6 of Table 1 reports `71,912` parameters rather than the single-block stride-2 $2^3$
transposed-convolution + skip-$3^3$ convolution + bias count `71,712`. -/
theorem u3Table1_stage6_ne_single_tconv_conv :
    u3Table1InputChannels 5 * u3Table1OutputChannels 5 * 8 +
      (u3Table1OutputChannels 5 + u3Table1OutputChannels 5) *
        u3Table1OutputChannels 5 * 27 + u3Table1OutputChannels 5 ≠
      u3Table1ParamCounts 5 := by
  decide

end FiniteDimensionalParamAndTable1

end Papers.arxiv_2505_08491
end
