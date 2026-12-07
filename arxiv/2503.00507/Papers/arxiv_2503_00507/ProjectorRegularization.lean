module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei
   Wang, Yisen Wang, "Projection Head is Secretly an Information Bottleneck", arXiv:2503.00507
   (v2), https://arxiv.org/abs/2503.00507v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00507.Defs
public import Papers.arxiv_2503_00507.MatrixSurrogate

import Mathlib.Data.List.Sort
import Papers.arxiv_2503_00507.InformationBounds

/-!
# Training Regularization, Structural Projector Regularizations, and Discretized Projector Bounds

Formalizes the training and structural projector regularizations and the theoretical lower bound
for discretized projectors from `arXiv:2503.00507v2` (Section 4, Appendix B.2, and Appendix C)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_00507.rowNormalize`, `Papers.arxiv_2503_00507.hasUnitRows_rowNormalize`:
  row-wise $\ell_2$ feature normalization and unit-row verification for matrices with nonzero rows.
- `Papers.arxiv_2503_00507.infoNCESampleLoss`, `Papers.arxiv_2503_00507.infoNCESampleLoss_pos`,
  `Papers.arxiv_2503_00507.barlowCrossCorr`, `Papers.arxiv_2503_00507.barlowTwinsLoss`,
  `Papers.arxiv_2503_00507.simclrRegularizedLoss`,
  `Papers.arxiv_2503_00507.barlowTwinsRegularizedLoss`: SimCLR InfoNCE and Barlow Twins
  contrastive losses augmented with the matrix mutual-information bottleneck regularizer
  $\lambda \mathcal{L}_{\mathrm{reg}}$.
- `Papers.arxiv_2503_00507.condEntropy_R_Z2_sub_eq_condEntropy_R_Z1_sub`,
  `Papers.arxiv_2503_00507.mutualInfo_diff_eq_neg_entropy_add_mutualInfo_add_cond`,
  `Papers.arxiv_2503_00507.mutualInfo_diff_ge_neg_entropy_add_mutualInfo`,
  `Papers.arxiv_2503_00507.mutualInfo_diff_eq_of_deterministic_projector`,
  `Papers.arxiv_2503_00507.discretized_projector_lower_bound`: Appendix C chain-rule identity and
  discretized-projector lower bound, bounding
  $I(Y; Z_1) \ge -H(Z_2) + I(Z_2; R) + I(R; Y)$.
- `Papers.arxiv_2503_00507.fsqCoord`, `Papers.arxiv_2503_00507.fsqProjector`,
  `Papers.arxiv_2503_00507.fsqQuantized`, `Papers.arxiv_2503_00507.fsqCoord_mem_Icc`,
  `Papers.arxiv_2503_00507.surjOn_fsqCoord`, `Papers.arxiv_2503_00507.card_fsqRange`,
  `Papers.arxiv_2503_00507.fintypeCard_fsqRange`,
  `Papers.arxiv_2503_00507.fsqCoord_eq_zero_of_le_one`,
  `Papers.arxiv_2503_00507.fsq_downstream_lower_bound`: Finite Scalar Quantization (FSQ)
  discretized projector, range cardinality $2\lfloor L/2 \rfloor + 1$, single-point collapse for
  $L \le 1$, and quantized downstream bound.
- `Papers.arxiv_2503_00507.topKIndices`, `Papers.arxiv_2503_00507.topKActivation`,
  `Papers.arxiv_2503_00507.sparseAutoencoderProjector`,
  `Papers.arxiv_2503_00507.card_topKIndices_le`,
  `Papers.arxiv_2503_00507.topKActivation_le_of_mem_of_notMem`,
  `Papers.arxiv_2503_00507.sparseAutoencoder_bottleneck_dpi`: top-$k$ sparse autoencoder
  projector, boundary collapses at $k = 0$ and $d \le k$, and deterministic bottleneck identity
  $I(Z_1; R) \le I(Z_1; Z_2) = H(Z_2)$.

## Source correspondence

`camera_ready.tex` (`arXiv:2503.00507v2`):
- Section 4.1 (`\mathcal{L}_{total}`, lines 308–317) and Appendix B.2 (`\mathcal{L}_{simclr}`,
  `\mathcal{L}_{BT}`, `\mathcal{C}_{ij}`, lines 720–731): `rowNormalize`,
  `hasUnitRows_rowNormalize`, `infoNCESampleLoss`, `infoNCESampleLoss_pos`, `simclrBatchLoss`,
  `barlowCrossCorr`, `barlowTwinsLoss`, `barlowTwinsLoss_nonneg`, `simclrRegularizedLoss`,
  `barlowTwinsRegularizedLoss`.
- Discretized projector lower bound (`\label{theorem-3}`, lines 383–388) and Appendix C
  (lines 939–963): `condEntropy_R_Z2_sub_eq_condEntropy_R_Z1_sub`,
  `mutualInfo_diff_eq_neg_entropy_add_mutualInfo_add_cond`,
  `mutualInfo_diff_ge_neg_entropy_add_mutualInfo`,
  `mutualInfo_diff_eq_of_deterministic_projector`, `discretized_projector_lower_bound`.
- Section 4.2.1 (FSQ discretized projector, lines 355–357, 392): `fsqCoord`, `fsqProjector`,
  `fsqQuantized`, `fsqCoord_mem_Icc`, `surjOn_fsqCoord`, `card_fsqRange`, `fintypeCard_fsqRange`,
  `fsqCoord_eq_zero_of_le_one`, `fsq_downstream_lower_bound`.
- Section 4.2.2 (top-$k$ sparse projector, lines 397–401):
  `topKIndices`, `topKActivation`, `sparseAutoencoderProjector`, `card_topKIndices`,
  `card_topKIndices_le`, `topKActivation_le_of_mem_of_notMem`, `topKActivation_zero`,
  `sparseAutoencoderProjector_zero`, `topKActivation_of_card_le`,
  `sparseAutoencoder_bottleneck_dpi`.

## Formalization Notes

- In Appendix C (`camera_ready.tex:954`), the text cites `lemma \ref{lem-1}` for the conditional
  independence $H(R \mid Z_2) = H(R \mid Z_2, Z_1)$ along $Z_1 \to Z_2 \to R$; in the paper's
  numbering, `lem-1` (`camera_ready.tex:503`) concerns $Y \to Z_1 \to R$, whereas
  $Z_1 \to Z_2 \to R$ is `lem-2` (`camera_ready.tex:527`, formalized in `Defs.lean` as
  `isDiscreteMarkovChain_Z1_Z2_R`).
- For `infoNCESampleLoss`, strict positivity `0 < infoNCESampleLoss anchor pos neg` requires at
  least one negative sample (`0 < n`), since for `n = 0` the denominator equals the numerator and
  the loss is `0`.
- For `fsqCoord L z = ⌊⌊L / 2⌋ tanh z + 1 / 2⌋`, the discrete image is
  `{-⌊L / 2⌋, ..., ⌊L / 2⌋}` of cardinality `2 * (L / 2) + 1` (odd for every `L : ℕ`; for `L ≤ 1`
  this collapses to `{0}` of cardinality `1`, matching `camera_ready.tex:392`).
-/

public section

namespace Papers.arxiv_2503_00507

open MeasureTheory ProbabilityTheory InformationTheory Matrix

universe u v

/-! ### 1. Training Regularization & Contrastive Losses (`Section 4.1`, `Appendix B.2`) -/

section TrainingRegularization

/-- Row-wise $\ell_2$ normalization $\hat{Z}_{i,j} = Z_{i,j} / \sqrt{\sum_k Z_{i,k}^2}$ of a
feature matrix `Z : Matrix ι κ ℝ`. -/
noncomputable def rowNormalize {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Z i j / (∑ k : κ, (Z i k) ^ 2).sqrt

/-- Definitional unfolding of `rowNormalize`. -/
theorem rowNormalize_def {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) :
    rowNormalize Z = Matrix.of fun i j ↦ Z i j / (∑ k : κ, (Z i k) ^ 2).sqrt := by
  rfl

/-- Entrywise evaluation of `rowNormalize`. -/
@[simp] theorem rowNormalize_apply {ι κ : Type*} [Fintype κ] (Z : Matrix ι κ ℝ) (i : ι) (j : κ) :
    rowNormalize Z i j = Z i j / (∑ k : κ, (Z i k) ^ 2).sqrt := by
  rfl

/-- If every row of `Z : Matrix ι κ ℝ` has at least one nonzero coordinate, then `rowNormalize Z`
has unit $\ell_2$-norm rows. -/
theorem hasUnitRows_rowNormalize {ι κ : Type*} [Fintype κ] {Z : Matrix ι κ ℝ}
    (hZ : ∀ i : ι, ∃ j : κ, Z i j ≠ 0) :
    HasUnitRows (rowNormalize Z) := by
  rw [hasUnitRows_iff]
  intro i
  obtain ⟨j₀, hj₀⟩ := hZ i
  have hsum_pos : 0 < ∑ k : κ, (Z i k) ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg (Z i k))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hsq : ((∑ k : κ, (Z i k) ^ 2).sqrt) ^ 2 = ∑ k : κ, (Z i k) ^ 2 :=
    Real.sq_sqrt hsum_pos.le
  simp only [rowNormalize_apply, div_pow, ← Finset.sum_div, hsq]
  exact div_self hsum_pos.ne'

/-- On nonempty finite `ι`, rescaling the Gram matrix of `rowNormalize Z` by `(card ι)⁻¹` yields a
density matrix whenever every row of `Z` has a nonzero entry. -/
theorem isDensityMatrix_inv_card_smul_featureGram_rowNormalize {ι κ : Type*} [Fintype ι]
    [Nonempty ι] [Fintype κ] {Z : Matrix ι κ ℝ} (hZ : ∀ i : ι, ∃ j : κ, Z i j ≠ 0) :
    ((Fintype.card ι : ℝ)⁻¹ • featureGram (rowNormalize Z)).IsDensityMatrix :=
  isDensityMatrix_inv_card_smul_featureGram (hasUnitRows_rowNormalize hZ)

/-- Per-sample InfoNCE contrastive loss (`camera_ready.tex:314, 722`):
$-\log(\exp(f(x)^\top f(x^+)) / (\exp(f(x)^\top f(x^+)) + \sum_{i=1}^n \exp(f(x)^\top f(x^-_i))))$.
-/
noncomputable def infoNCESampleLoss {n d : ℕ} (anchor pos : Fin d → ℝ)
    (neg : Fin n → Fin d → ℝ) : ℝ :=
  -Real.log (Real.exp (∑ k : Fin d, anchor k * pos k) /
    (Real.exp (∑ k : Fin d, anchor k * pos k) +
      ∑ i : Fin n, Real.exp (∑ k : Fin d, anchor k * neg i k)))

/-- Definitional unfolding of `infoNCESampleLoss`. -/
theorem infoNCESampleLoss_def {n d : ℕ} (anchor pos : Fin d → ℝ) (neg : Fin n → Fin d → ℝ) :
    infoNCESampleLoss anchor pos neg =
      -Real.log (Real.exp (∑ k : Fin d, anchor k * pos k) /
        (Real.exp (∑ k : Fin d, anchor k * pos k) +
          ∑ i : Fin n, Real.exp (∑ k : Fin d, anchor k * neg i k))) := by
  rfl

/-- The per-sample InfoNCE loss is always nonnegative. -/
theorem infoNCESampleLoss_nonneg {n d : ℕ} (anchor pos : Fin d → ℝ) (neg : Fin n → Fin d → ℝ) :
    0 ≤ infoNCESampleLoss anchor pos neg := by
  rw [infoNCESampleLoss_def, neg_nonneg]
  set num : ℝ := Real.exp (∑ k : Fin d, anchor k * pos k)
  set negSum : ℝ := ∑ i : Fin n, Real.exp (∑ k : Fin d, anchor k * neg i k)
  have hnum_pos : 0 < num := Real.exp_pos _
  have hneg_nn : 0 ≤ negSum := Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hden_pos : 0 < num + negSum := by linarith
  exact Real.log_nonpos (div_nonneg hnum_pos.le hden_pos.le)
    ((div_le_one hden_pos).mpr (by linarith))

/-- With at least one negative sample (`0 < n`), the per-sample InfoNCE loss is strictly
positive. -/
theorem infoNCESampleLoss_pos {n d : ℕ} (hn : 0 < n) (anchor pos : Fin d → ℝ)
    (neg : Fin n → Fin d → ℝ) :
    0 < infoNCESampleLoss anchor pos neg := by
  rw [infoNCESampleLoss_def, neg_pos]
  set num : ℝ := Real.exp (∑ k : Fin d, anchor k * pos k)
  set negSum : ℝ := ∑ i : Fin n, Real.exp (∑ k : Fin d, anchor k * neg i k)
  have hnum_pos : 0 < num := Real.exp_pos _
  have hneg_pos : 0 < negSum :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hden_pos : 0 < num + negSum := by linarith
  exact Real.log_neg (div_pos hnum_pos hden_pos) ((div_lt_one hden_pos).mpr (by linarith))

/-- Batch-averaged SimCLR InfoNCE loss $\mathcal{L}_{\mathrm{simclr}}$ over a batch of size `B`
(`camera_ready.tex:722`). -/
noncomputable def simclrBatchLoss {B n d : ℕ} (anchor pos : Fin B → Fin d → ℝ)
    (neg : Fin B → Fin n → Fin d → ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, infoNCESampleLoss (anchor b) (pos b) (neg b)

/-- Definitional unfolding of `simclrBatchLoss`. -/
theorem simclrBatchLoss_def {B n d : ℕ} (anchor pos : Fin B → Fin d → ℝ)
    (neg : Fin B → Fin n → Fin d → ℝ) :
    simclrBatchLoss anchor pos neg =
      (B : ℝ)⁻¹ * ∑ b : Fin B, infoNCESampleLoss (anchor b) (pos b) (neg b) := by
  rfl

/-- Batch-averaged SimCLR InfoNCE loss is nonnegative. -/
theorem simclrBatchLoss_nonneg {B n d : ℕ} (anchor pos : Fin B → Fin d → ℝ)
    (neg : Fin B → Fin n → Fin d → ℝ) :
    0 ≤ simclrBatchLoss anchor pos neg :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
    (Finset.sum_nonneg fun b _ ↦ infoNCESampleLoss_nonneg (anchor b) (pos b) (neg b))

/-- Barlow Twins cross-correlation matrix entry
$\mathcal{C}_{ij} = (\sum_b z^A_{b,i} z^B_{b,j}) /
(\sqrt{\sum_b (z^A_{b,i})^2}\sqrt{\sum_b (z^B_{b,j})^2})$ (`camera_ready.tex:728`). -/
noncomputable def barlowCrossCorr {B d : ℕ} (zA zB : Matrix (Fin B) (Fin d) ℝ)
    (i j : Fin d) : ℝ :=
  (∑ b : Fin B, zA b i * zB b j) /
    ((∑ b : Fin B, (zA b i) ^ 2).sqrt * (∑ b : Fin B, (zB b j) ^ 2).sqrt)

/-- Definitional unfolding of `barlowCrossCorr`. -/
theorem barlowCrossCorr_def {B d : ℕ} (zA zB : Matrix (Fin B) (Fin d) ℝ) (i j : Fin d) :
    barlowCrossCorr zA zB i j =
      (∑ b : Fin B, zA b i * zB b j) /
        ((∑ b : Fin B, (zA b i) ^ 2).sqrt * (∑ b : Fin B, (zB b j) ^ 2).sqrt) := by
  rfl

/-- Barlow Twins contrastive loss (`camera_ready.tex:726`):
$\mathcal{L}_{BT} = \sum_i (1 - \mathcal{C}_{ii})^2 +
\gamma \sum_i \sum_{j \neq i} \mathcal{C}_{ij}^2$. -/
noncomputable def barlowTwinsLoss {B d : ℕ} (γ : ℝ) (zA zB : Matrix (Fin B) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin d, (1 - barlowCrossCorr zA zB i i) ^ 2) +
    γ * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (barlowCrossCorr zA zB i j) ^ 2

/-- Definitional unfolding of `barlowTwinsLoss`. -/
theorem barlowTwinsLoss_def {B d : ℕ} (γ : ℝ) (zA zB : Matrix (Fin B) (Fin d) ℝ) :
    barlowTwinsLoss γ zA zB =
      (∑ i : Fin d, (1 - barlowCrossCorr zA zB i i) ^ 2) +
        γ * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (barlowCrossCorr zA zB i j) ^ 2 := by
  rfl

/-- Barlow Twins loss is nonnegative whenever the off-diagonal weight satisfies `0 ≤ γ`. -/
theorem barlowTwinsLoss_nonneg {B d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (zA zB : Matrix (Fin B) (Fin d) ℝ) :
    0 ≤ barlowTwinsLoss γ zA zB := by
  rw [barlowTwinsLoss_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (mul_nonneg hγ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

/-- Regularized SimCLR objective
$\mathcal{L}_{\mathrm{simclr\_total}} = \mathcal{L}_{\mathrm{simclr}} +
\lambda \mathcal{L}_{\mathrm{reg}}$ (`camera_ready.tex:314, 730`). -/
noncomputable def simclrRegularizedLoss {B n d d₁ d₂ : ℕ} (α lam : ℝ)
    (anchor pos : Fin B → Fin d → ℝ) (neg : Fin B → Fin n → Fin d → ℝ)
    (Z₁ : Matrix (Fin B) (Fin d₁) ℝ) (Z₂ : Matrix (Fin B) (Fin d₂) ℝ) : ℝ :=
  simclrBatchLoss anchor pos neg +
    lam * bottleneckRegularizer α (rowNormalize Z₁) (rowNormalize Z₂)

/-- Definitional unfolding of `simclrRegularizedLoss`. -/
theorem simclrRegularizedLoss_def {B n d d₁ d₂ : ℕ} (α lam : ℝ)
    (anchor pos : Fin B → Fin d → ℝ) (neg : Fin B → Fin n → Fin d → ℝ)
    (Z₁ : Matrix (Fin B) (Fin d₁) ℝ) (Z₂ : Matrix (Fin B) (Fin d₂) ℝ) :
    simclrRegularizedLoss α lam anchor pos neg Z₁ Z₂ =
      simclrBatchLoss anchor pos neg +
        lam * bottleneckRegularizer α (rowNormalize Z₁) (rowNormalize Z₂) := by
  rfl

/-- Setting `lam = 0` recovers the unregularized SimCLR batch loss. -/
@[simp] theorem simclrRegularizedLoss_zero_lam {B n d d₁ d₂ : ℕ} (α : ℝ)
    (anchor pos : Fin B → Fin d → ℝ) (neg : Fin B → Fin n → Fin d → ℝ)
    (Z₁ : Matrix (Fin B) (Fin d₁) ℝ) (Z₂ : Matrix (Fin B) (Fin d₂) ℝ) :
    simclrRegularizedLoss α 0 anchor pos neg Z₁ Z₂ = simclrBatchLoss anchor pos neg := by
  simp [simclrRegularizedLoss_def]

/-- Regularized Barlow Twins objective
$\mathcal{L}_{\mathrm{BT\_total}} = \mathcal{L}_{\mathrm{BT}} + \lambda \mathcal{L}_{\mathrm{reg}}$
(`camera_ready.tex:730`). -/
noncomputable def barlowTwinsRegularizedLoss {B d d₁ d₂ : ℕ} (α γ lam : ℝ)
    (zA zB : Matrix (Fin B) (Fin d) ℝ)
    (Z₁ : Matrix (Fin B) (Fin d₁) ℝ) (Z₂ : Matrix (Fin B) (Fin d₂) ℝ) : ℝ :=
  barlowTwinsLoss γ zA zB +
    lam * bottleneckRegularizer α (rowNormalize Z₁) (rowNormalize Z₂)

/-- Definitional unfolding of `barlowTwinsRegularizedLoss`. -/
theorem barlowTwinsRegularizedLoss_def {B d d₁ d₂ : ℕ} (α γ lam : ℝ)
    (zA zB : Matrix (Fin B) (Fin d) ℝ)
    (Z₁ : Matrix (Fin B) (Fin d₁) ℝ) (Z₂ : Matrix (Fin B) (Fin d₂) ℝ) :
    barlowTwinsRegularizedLoss α γ lam zA zB Z₁ Z₂ =
      barlowTwinsLoss γ zA zB +
        lam * bottleneckRegularizer α (rowNormalize Z₁) (rowNormalize Z₂) := by
  rfl

/-- Setting `lam = 0` recovers the unregularized Barlow Twins loss. -/
@[simp] theorem barlowTwinsRegularizedLoss_zero_lam {B d d₁ d₂ : ℕ} (α γ : ℝ)
    (zA zB : Matrix (Fin B) (Fin d) ℝ)
    (Z₁ : Matrix (Fin B) (Fin d₁) ℝ) (Z₂ : Matrix (Fin B) (Fin d₂) ℝ) :
    barlowTwinsRegularizedLoss α γ 0 zA zB Z₁ Z₂ = barlowTwinsLoss γ zA zB := by
  simp [barlowTwinsRegularizedLoss_def]

end TrainingRegularization

/-! ### 2. Appendix C & Discretized Projector Downstream Bound -/

section DiscretizedLowerBound

variable {Ω : Type v} [MeasurableSpace Ω] {αZ₁ αZ₂ αR : Type u}
  [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
  [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
  [MeasurableSpace αR] [MeasurableSingletonClass αR]
  {Z₁ : Ω → αZ₁} {Z₂ : Ω → αZ₂} {R : Ω → αR}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional entropy identity along `Z₁ → Z₂ → R` (`camera_ready.tex:954-960`):
$H(R \mid Z_2) - H(Z_2 \mid R, Z_1) = H(R \mid Z_1) - H(Z_2 \mid Z_1)$. -/
theorem condEntropy_R_Z2_sub_eq_condEntropy_R_Z1_sub
    [Fintype αZ₁] [Fintype αZ₂] [Fintype αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    condEntropyRVReal R Z₂ P - condEntropyRVReal Z₂ (fun ω ↦ (R ω, Z₁ ω)) P =
      condEntropyRVReal R Z₁ P - condEntropyRVReal Z₂ Z₁ P := by
  have hMarkov : condEntropyRVReal R (fun ω ↦ (Z₁ ω, Z₂ ω)) P = condEntropyRVReal R Z₂ P :=
    hMC.condEntropyRVReal_eq_of_le (measurable_triFlowChain hZ₁ hZ₂ hR)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have hMarkov_swap : condEntropyRVReal R (fun ω ↦ (Z₂ ω, Z₁ ω)) P = condEntropyRVReal R Z₂ P := by
    have hcomm : condEntropyRVReal R (MeasurableEquiv.prodComm ∘ fun ω ↦ (Z₁ ω, Z₂ ω)) P =
        condEntropyRVReal R (fun ω ↦ (Z₁ ω, Z₂ ω)) P :=
      condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm
        hR.aemeasurable (hZ₁.prodMk hZ₂).aemeasurable
    exact hcomm.trans hMarkov
  have hchain₁ : condEntropyRVReal (fun ω ↦ (R ω, Z₂ ω)) Z₁ P =
      condEntropyRVReal Z₂ Z₁ P + condEntropyRVReal R (fun ω ↦ (Z₂ ω, Z₁ ω)) P :=
    condEntropyRVReal_prod_left hR.aemeasurable hZ₂.aemeasurable hZ₁.aemeasurable
  have hchain₂ : condEntropyRVReal (fun ω ↦ (Z₂ ω, R ω)) Z₁ P =
      condEntropyRVReal R Z₁ P + condEntropyRVReal Z₂ (fun ω ↦ (R ω, Z₁ ω)) P :=
    condEntropyRVReal_prod_left hZ₂.aemeasurable hR.aemeasurable hZ₁.aemeasurable
  have hswap : condEntropyRVReal (fun ω ↦ (Z₂ ω, R ω)) Z₁ P =
      condEntropyRVReal (fun ω ↦ (R ω, Z₂ ω)) Z₁ P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (R ω, Z₂ ω)) Z₁ P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hR.prodMk hZ₂).aemeasurable hZ₁.aemeasurable
  linarith

/-- Exact mutual-information trade-off identity along `Z₁ → Z₂ → R` (`camera_ready.tex:946-951`):
$I(Z_1; R) - I(Z_1; Z_2) = -H(Z_2) + I(Z_2; R) + H(Z_2 \mid R, Z_1)$. -/
theorem mutualInfo_diff_eq_neg_entropy_add_mutualInfo_add_cond
    [Fintype αZ₁] [Fintype αZ₂] [Fintype αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    (mutualInfoRV Z₁ R P).toReal - (mutualInfoRV Z₁ Z₂ P).toReal =
      -shannonEntropyRVReal Z₂ P + (mutualInfoRV Z₂ R P).toReal +
        condEntropyRVReal Z₂ (fun ω ↦ (R ω, Z₁ ω)) P := by
  have hZ₁R : (mutualInfoRV Z₁ R P).toReal =
      shannonEntropyRVReal R P - condEntropyRVReal R Z₁ P := by
    rw [mutualInfoRV_comm hZ₁.aemeasurable hR.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hR.aemeasurable hZ₁.aemeasurable]
  have hZ₁Z₂ : (mutualInfoRV Z₁ Z₂ P).toReal =
      shannonEntropyRVReal Z₂ P - condEntropyRVReal Z₂ Z₁ P := by
    rw [mutualInfoRV_comm hZ₁.aemeasurable hZ₂.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ₂.aemeasurable hZ₁.aemeasurable]
  have hZ₂R : (mutualInfoRV Z₂ R P).toReal =
      shannonEntropyRVReal R P - condEntropyRVReal R Z₂ P := by
    rw [mutualInfoRV_comm hZ₂.aemeasurable hR.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hR.aemeasurable hZ₂.aemeasurable]
  have hcond := condEntropy_R_Z2_sub_eq_condEntropy_R_Z1_sub hZ₁ hZ₂ hR hMC
  linarith

/-- Inequality form of the mutual-information trade-off along `Z₁ → Z₂ → R`
(`camera_ready.tex:952`):
$-H(Z_2) + I(Z_2; R) \le I(Z_1; R) - I(Z_1; Z_2)$. -/
theorem mutualInfo_diff_ge_neg_entropy_add_mutualInfo
    [Finite αZ₁] [Fintype αZ₂] [Finite αR]
    (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ Z₂ R) P) :
    -shannonEntropyRVReal Z₂ P + (mutualInfoRV Z₂ R P).toReal ≤
      (mutualInfoRV Z₁ R P).toReal - (mutualInfoRV Z₁ Z₂ P).toReal := by
  let _ := Fintype.ofFinite αZ₁
  let _ := Fintype.ofFinite αR
  have heq := mutualInfo_diff_eq_neg_entropy_add_mutualInfo_add_cond hZ₁ hZ₂ hR hMC
  have hnn : 0 ≤ condEntropyRVReal Z₂ (fun ω ↦ (R ω, Z₁ ω)) P :=
    condEntropyRVReal_nonneg Z₂ (fun ω ↦ (R ω, Z₁ ω)) P
  linarith

/-- For a deterministic projector `Z₂ = g ∘ Z₁` with measurable `g`, $H(Z_2 \mid R, Z_1) = 0$, so
equality holds in `mutualInfo_diff_ge_neg_entropy_add_mutualInfo`. -/
theorem mutualInfo_diff_eq_of_deterministic_projector
    [Finite αZ₁] [Fintype αZ₂] [Finite αR]
    {g : αZ₁ → αZ₂} (hg : Measurable g)
    (hZ₁ : Measurable Z₁) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ (g ∘ Z₁) R) P) :
    (mutualInfoRV Z₁ R P).toReal - (mutualInfoRV Z₁ (g ∘ Z₁) P).toReal =
      -shannonEntropyRVReal (g ∘ Z₁) P + (mutualInfoRV (g ∘ Z₁) R P).toReal := by
  let _ := Fintype.ofFinite αZ₁
  let _ := Fintype.ofFinite αR
  have hzero : condEntropyRVReal (g ∘ Z₁) (fun ω ↦ (R ω, Z₁ ω)) P = 0 := by
    have hcomp : (g ∘ Z₁) = (g ∘ Prod.snd) ∘ (fun ω ↦ (R ω, Z₁ ω)) := rfl
    rw [hcomp]
    exact condEntropyRVReal_comp_self (hg.comp measurable_snd) (hR.prodMk hZ₁).aemeasurable
  have heq := mutualInfo_diff_eq_neg_entropy_add_mutualInfo_add_cond hZ₁ (hg.comp hZ₁) hR hMC
  linarith

/-- **Discretized-Projector Downstream Lower Bound** (`\label{theorem-3}`,
`camera_ready.tex:383-388`): under the five-stage discrete Markov information flow
`Y → X → Z₁ → Z₂ → R`, the downstream mutual information $I(Y; Z_1)$ of the encoder features is
lower-bounded by $-H(Z_2) + I(Z_2; R) + I(R; Y) \le I(Y; Z_1)$. -/
theorem discretized_projector_lower_bound {αY αX : Type u}
    [Finite αY] [MeasurableSpace αY] [MeasurableSingletonClass αY]
    [Finite αX] [MeasurableSpace αX] [MeasurableSingletonClass αX]
    [Finite αZ₁] [Fintype αZ₂] [Finite αR]
    {Y : Ω → αY} {X : Ω → αX}
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    -shannonEntropyRVReal Z₂ P + (mutualInfoRV Z₂ R P).toReal +
      (mutualInfoRV R Y P).toReal ≤ (mutualInfoRV Y Z₁ P).toReal := by
  have h1 := downstream_lower_bound hY hX hZ₁ hZ₂ hR hMC
  have h2 := mutualInfo_diff_ge_neg_entropy_add_mutualInfo hZ₁ hZ₂ hR
    (isDiscreteMarkovChain_Z1_Z2_R hY hX hZ₁ hZ₂ hR hMC)
  linarith

end DiscretizedLowerBound

/-! ### 3. Finite Scalar Quantization (FSQ) Discretized Projector (`Section 4.2.1`) -/

section FSQProjector

/-- Coordinatewise Finite Scalar Quantization (FSQ) map (`camera_ready.tex:355-357`):
$\hat{f}(x)_i = \lfloor \lfloor L/2 \rfloor \tanh(f(x)_i) + 1/2 \rfloor$. -/
noncomputable def fsqCoord (L : ℕ) (z : ℝ) : ℤ :=
  ⌊((L / 2 : ℕ) : ℝ) * Real.tanh z + (1 / 2 : ℝ)⌋

/-- Definitional unfolding of `fsqCoord`. -/
theorem fsqCoord_def (L : ℕ) (z : ℝ) :
    fsqCoord L z = ⌊((L / 2 : ℕ) : ℝ) * Real.tanh z + (1 / 2 : ℝ)⌋ := by
  rfl

/-- Coordinatewise FSQ discretized projector acting on `Fin d → ℝ` (`camera_ready.tex:355`). -/
noncomputable def fsqProjector (L : ℕ) {d : ℕ} (v : Fin d → ℝ) : Fin d → ℤ :=
  fun i ↦ fsqCoord L (v i)

/-- Definitional unfolding of `fsqProjector`. -/
theorem fsqProjector_def (L : ℕ) {d : ℕ} (v : Fin d → ℝ) :
    fsqProjector L v = fun i ↦ fsqCoord L (v i) := by
  rfl

/-- Coordinate evaluation of `fsqProjector`. -/
@[simp] theorem fsqProjector_apply (L : ℕ) {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    fsqProjector L v i = fsqCoord L (v i) := by
  rfl

/-- Because $\tanh(z) \in (-1, 1)$, every quantized coordinate `fsqCoord L z` lies in the closed
integer interval `[-(↑(L / 2) : ℤ), (↑(L / 2) : ℤ)]`. -/
theorem fsqCoord_mem_Icc (L : ℕ) (z : ℝ) :
    fsqCoord L z ∈ Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ) := by
  rw [Finset.mem_Icc, fsqCoord_def]
  set m : ℕ := L / 2
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0]
    have h0 : ⌊((0 : ℕ) : ℝ) * Real.tanh z + (1 / 2 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [h0]
    exact ⟨le_rfl, le_rfl⟩
  · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hlt1 : Real.tanh z < 1 := Real.tanh_lt_one z
    have hgt1 : -1 < Real.tanh z := Real.neg_one_lt_tanh z
    have hmul_lt : (m : ℝ) * Real.tanh z < (m : ℝ) := by nlinarith
    have hmul_gt : -(m : ℝ) < (m : ℝ) * Real.tanh z := by nlinarith
    refine ⟨Int.le_floor.mpr ?_, ?_⟩
    · push_cast; linarith
    · have hfloor_lt : ⌊(m : ℝ) * Real.tanh z + 1 / 2⌋ < (m : ℤ) + 1 :=
        Int.floor_lt.mpr (by push_cast; linarith)
      omega

private lemma exists_tanh_eq_of_mem_Ioo {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    ∃ z : ℝ, Real.tanh z = t := by
  let z := Real.log ((1 + t) / (1 - t)) / 2
  refine ⟨z, ?_⟩
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t := by linarith
  have hratio : 0 < (1 + t) / (1 - t) := div_pos h1 h2
  have hexp : Real.exp (2 * z) = (1 + t) / (1 - t) := by
    dsimp [z]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hratio]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp z ≠ 0 := Real.exp_ne_zero z
  rw [Real.exp_neg]
  have hsq : Real.exp z ^ 2 = (1 + t) / (1 - t) := by
    rw [sq, ← Real.exp_add, ← two_mul, hexp]
  field_simp [hpos, h2.ne'] at hsq ⊢
  linarith

/-- Every integer point `k ∈ Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)` is attained by
`fsqCoord L z` for some `z : ℝ`. -/
theorem surjOn_fsqCoord (L : ℕ) :
    Set.SurjOn (fsqCoord L) Set.univ (Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)) := by
  intro k hk
  rw [Finset.mem_coe, Finset.mem_Icc] at hk
  set m : ℕ := L / 2
  have hk_lo : -(m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hk_hi : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  set denom : ℝ := (m : ℝ) + 1 / 2
  have hden_def : denom = (m : ℝ) + 1 / 2 := rfl
  have hden_pos : 0 < denom := by linarith
  set t : ℝ := (k : ℝ) / denom
  have ht1 : -1 < t := by
    dsimp [t]
    rw [lt_div_iff₀ hden_pos]
    linarith
  have ht2 : t < 1 := by
    dsimp [t]
    rw [div_lt_iff₀ hden_pos]
    linarith
  obtain ⟨z, hz⟩ := exists_tanh_eq_of_mem_Ioo ht1 ht2
  refine ⟨z, Set.mem_univ z, ?_⟩
  rw [fsqCoord_def, hz]
  change ⌊(m : ℝ) * t + 1 / 2⌋ = k
  rw [Int.floor_eq_iff]
  have hdiff : (m : ℝ) * t + 1 / 2 - (k : ℝ) = (denom - (k : ℝ)) / (2 * denom) := by
    dsimp [t]
    rw [hden_def]
    field_simp [hden_pos.ne']
    ring
  have hnum_pos : 0 < denom - (k : ℝ) := by linarith
  have hnum_lt : denom - (k : ℝ) < 2 * denom := by linarith
  have h2den : 0 < 2 * denom := by linarith
  constructor
  · have hpos : 0 < (denom - (k : ℝ)) / (2 * denom) := div_pos hnum_pos h2den
    linarith
  · have hlt1 : (denom - (k : ℝ)) / (2 * denom) < 1 := (div_lt_one h2den).mpr hnum_lt
    linarith

/-- The discrete coordinate alphabet `Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)` has
cardinality `2 * (L / 2) + 1`. -/
theorem card_fsqRange (L : ℕ) :
    (Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)).card = 2 * (L / 2) + 1 := by
  rw [Int.card_Icc]
  omega

/-- Subtype cardinality of the FSQ coordinate alphabet
`↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ))`. -/
theorem fintypeCard_fsqRange (L : ℕ) :
    Fintype.card ↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)) =
      2 * (L / 2) + 1 := by
  rw [Fintype.card_coe, card_fsqRange]

/-- Bundled coordinatewise FSQ quantized projector landing in the finite subtype alphabet
`Fin d → ↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ))`. -/
noncomputable def fsqQuantized (L : ℕ) {d : ℕ} (v : Fin d → ℝ) :
    Fin d → ↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)) :=
  fun i ↦ ⟨fsqCoord L (v i), fsqCoord_mem_Icc L (v i)⟩

/-- Definitional unfolding of `fsqQuantized`. -/
theorem fsqQuantized_def (L : ℕ) {d : ℕ} (v : Fin d → ℝ) :
    fsqQuantized L v = fun i ↦ ⟨fsqCoord L (v i), fsqCoord_mem_Icc L (v i)⟩ := by
  rfl

/-- Coercing `fsqQuantized L v i` to `ℤ` recovers `fsqProjector L v i`. -/
@[simp] theorem coe_fsqQuantized_apply (L : ℕ) {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (fsqQuantized L v i : ℤ) = fsqCoord L (v i) := by
  rfl

/-- For `L ≤ 1`, `fsqCoord L z = 0` for all `z : ℝ` (single-point collapse,
`camera_ready.tex:392`). -/
theorem fsqCoord_eq_zero_of_le_one {L : ℕ} (hL : L ≤ 1) (z : ℝ) :
    fsqCoord L z = 0 := by
  have hdiv : L / 2 = 0 := Nat.div_eq_of_lt (by omega)
  rw [fsqCoord_def, hdiv, Int.floor_eq_iff]
  norm_num

/-- Entropy cap for any `d`-dimensional FSQ-quantized representation
`Z₂ : Ω → (Fin d → ↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)))`:
$H(Z_2) \le d \log(2 \lfloor L / 2 \rfloor + 1)$. -/
theorem shannonEntropyRVReal_fsq_le {Ω : Type v} [MeasurableSpace Ω] (d L : ℕ)
    (Z₂ : Ω → (Fin d → ↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ))))
    (P : Measure Ω) [IsProbabilityMeasure P] :
    shannonEntropyRVReal Z₂ P ≤ (d : ℝ) * Real.log (2 * ((L / 2 : ℕ) : ℝ) + 1) := by
  rw [shannonEntropyRVReal_def]
  have hle := shannonEntropyReal_le_log_card (P.map Z₂)
  rw [Fintype.card_fun, Fintype.card_fin, fintypeCard_fsqRange, Nat.cast_pow, Real.log_pow] at hle
  push_cast at hle
  exact hle

/-- **FSQ Downstream Performance Lower Bound** (`camera_ready.tex:383-392`): for a `d`-dimensional
FSQ projector `Z₂` with parameter `L` along `Y → X → Z₁ → Z₂ → R`, the entropy of `Z₂` is bounded
by $d \log(2\lfloor L/2 \rfloor + 1)$, yielding
$-d \log(2\lfloor L/2 \rfloor + 1) + I(Z_2; R) + I(R; Y) \le I(Y; Z_1)$. -/
theorem fsq_downstream_lower_bound {Ω : Type v} [MeasurableSpace Ω] {αY αX αZ₁ αR : Type}
    [Finite αY] [MeasurableSpace αY] [MeasurableSingletonClass αY]
    [Finite αX] [MeasurableSpace αX] [MeasurableSingletonClass αX]
    [Finite αZ₁] [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
    [Finite αR] [MeasurableSpace αR] [MeasurableSingletonClass αR]
    (d L : ℕ) {Y : Ω → αY} {X : Ω → αX} {Z₁ : Ω → αZ₁}
    {Z₂ : Ω → (Fin d → ↥(Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)))}
    {R : Ω → αR} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : Measurable Y) (hX : Measurable X) (hZ₁ : Measurable Z₁)
    (hZ₂ : Measurable Z₂) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (flowChain Y X Z₁ Z₂ R) P) :
    shannonEntropyRVReal Z₂ P ≤ (d : ℝ) * Real.log (2 * ((L / 2 : ℕ) : ℝ) + 1) ∧
      -(d : ℝ) * Real.log (2 * ((L / 2 : ℕ) : ℝ) + 1) + (mutualInfoRV Z₂ R P).toReal +
        (mutualInfoRV R Y P).toReal ≤ (mutualInfoRV Y Z₁ P).toReal := by
  have hH := shannonEntropyRVReal_fsq_le d L Z₂ P
  have hT := discretized_projector_lower_bound hY hX hZ₁ hZ₂ hR hMC
  exact ⟨hH, by linarith⟩

end FSQProjector

/-! ### 4. Top-`k` Sparse Autoencoder Projector (`Section 4.2.2`) -/

section SparseProjector

/-- Descending coordinate order with deterministic index tie-breaking on `Fin d` for `u : Fin d → ℝ`
(`camera_ready.tex:397-403`). -/
def topKRel {d : ℕ} (u : Fin d → ℝ) (i j : Fin d) : Prop :=
  u j < u i ∨ (u i = u j ∧ i ≤ j)

/-- Definitional unfolding of `topKRel`. -/
theorem topKRel_def {d : ℕ} (u : Fin d → ℝ) (i j : Fin d) :
    topKRel u i j = (u j < u i ∨ (u i = u j ∧ i ≤ j)) := by
  rfl

/-- Transitivity of `topKRel u`. -/
instance instIsTransTopKRel {d : ℕ} (u : Fin d → ℝ) : IsTrans (Fin d) (topKRel u) where
  trans i j k hij hjk := by
    rcases hij with h1 | ⟨h1, hi⟩ <;> rcases hjk with h2 | ⟨h2, hj⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans hi hj⟩

/-- Antisymmetry of `topKRel u`. -/
instance instAntisymmTopKRel {d : ℕ} (u : Fin d → ℝ) :
    Std.Antisymm (topKRel u) where
  antisymm i j hij hji := by
    rcases hij with h1 | ⟨_, hi⟩ <;> rcases hji with h2 | ⟨_, hj⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · linarith
    · linarith
    · exact le_antisymm hi hj

/-- Totality of `topKRel u`. -/
instance instTotalTopKRel {d : ℕ} (u : Fin d → ℝ) : Std.Total (topKRel u) where
  total i j := by
    rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inl (Or.inl hgt)

/-- Set of top `min k d` coordinate indices of `u : Fin d → ℝ` sorted by descending value with
deterministic index tie-breaking (`camera_ready.tex:397-403`). -/
noncomputable def topKIndices {d : ℕ} (k : ℕ) (u : Fin d → ℝ) : Finset (Fin d) := by
  let _ : DecidableRel (topKRel u) := Classical.decRel _
  exact (((Finset.univ : Finset (Fin d)).sort (topKRel u)).take k).toFinset

/-- Definitional unfolding of `topKIndices`. -/
theorem topKIndices_def {d : ℕ} (k : ℕ) (u : Fin d → ℝ) :
    topKIndices k u =
      ((@Finset.sort (Fin d) Finset.univ (topKRel u) (Classical.decRel _)
        (instIsTransTopKRel u) (instAntisymmTopKRel u) (instTotalTopKRel u)).take k).toFinset := by
  rfl

/-- Coordinatewise top-`k` activation retaining the `k` largest coordinates of `u : Fin d → ℝ`
and zeroing out the remaining coordinates (`camera_ready.tex:398`). -/
noncomputable def topKActivation {d : ℕ} (k : ℕ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ if i ∈ topKIndices k u then u i else 0

/-- Definitional unfolding of `topKActivation`. -/
theorem topKActivation_def {d : ℕ} (k : ℕ) (u : Fin d → ℝ) :
    topKActivation k u = fun i ↦ if i ∈ topKIndices k u then u i else 0 := by
  rfl

/-- Coordinate evaluation of `topKActivation`. -/
@[simp] theorem topKActivation_apply {d : ℕ} (k : ℕ) (u : Fin d → ℝ) (i : Fin d) :
    topKActivation k u i = if i ∈ topKIndices k u then u i else 0 := by
  rfl

/-- Top-`k` sparse autoencoder projection head (`\label{sparse formular}`,
`camera_ready.tex:397-401`):
$h = \mathrm{Topk}(W_{\mathrm{enc}}(z_1 - b_{\mathrm{pre}}))$,
$z_2 = W_{\mathrm{dec}} h + b_{\mathrm{pre}}$. -/
noncomputable def sparseAutoencoderProjector {d d_hid : ℕ}
    (W_enc : Matrix (Fin d_hid) (Fin d) ℝ) (b_pre : Fin d → ℝ)
    (W_dec : Matrix (Fin d) (Fin d_hid) ℝ) (k : ℕ) (z₁ : Fin d → ℝ) : Fin d → ℝ :=
  W_dec.mulVec (topKActivation k (W_enc.mulVec (z₁ - b_pre))) + b_pre

/-- Definitional unfolding of `sparseAutoencoderProjector`. -/
theorem sparseAutoencoderProjector_def {d d_hid : ℕ}
    (W_enc : Matrix (Fin d_hid) (Fin d) ℝ) (b_pre : Fin d → ℝ)
    (W_dec : Matrix (Fin d) (Fin d_hid) ℝ) (k : ℕ) (z₁ : Fin d → ℝ) :
    sparseAutoencoderProjector W_enc b_pre W_dec k z₁ =
      W_dec.mulVec (topKActivation k (W_enc.mulVec (z₁ - b_pre))) + b_pre := by
  rfl

/-- The active index set `topKIndices k u` has exact cardinality `min k d`. -/
theorem card_topKIndices {d : ℕ} (k : ℕ) (u : Fin d → ℝ) :
    (topKIndices k u).card = min k d := by
  classical
  have hnodup :
      (((Finset.univ : Finset (Fin d)).sort (topKRel u)).take k).Nodup :=
    ((Finset.univ : Finset (Fin d)).sort_nodup (topKRel u)).take
  rw [topKIndices_def]
  change (((Finset.univ : Finset (Fin d)).sort (topKRel u)).take k).toFinset.card = min k d
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort, Finset.card_fin]

/-- The active index set `topKIndices k u` has cardinality at most `k`. -/
theorem card_topKIndices_le {d : ℕ} (k : ℕ) (u : Fin d → ℝ) :
    (topKIndices k u).card ≤ k := by
  rw [card_topKIndices]
  exact Nat.min_le_left k d

/-- Every selected top-`k` coordinate is at least as large as every unselected coordinate. -/
theorem topKActivation_le_of_mem_of_notMem {d : ℕ} (k : ℕ) (u : Fin d → ℝ) {i j : Fin d}
    (hi : i ∈ topKIndices k u) (hj : j ∉ topKIndices k u) :
    u j ≤ u i := by
  classical
  set l : List (Fin d) := (Finset.univ : Finset (Fin d)).sort (topKRel u)
  have hi_take : i ∈ l.take k := by
    rw [topKIndices_def] at hi
    exact List.mem_toFinset.mp hi
  have hj_not_take : j ∉ l.take k := by
    intro hmem
    apply hj
    rw [topKIndices_def]
    exact List.mem_toFinset.mpr hmem
  have hj_mem : j ∈ l := ((Finset.univ : Finset (Fin d)).mem_sort (topKRel u)).mpr
    (Finset.mem_univ j)
  obtain ⟨idx_i, hidx_i_lt, hidx_i_eq⟩ := List.mem_iff_getElem.mp hi_take
  obtain ⟨idx_j, hidx_j_lt, hidx_j_eq⟩ := List.mem_iff_getElem.mp hj_mem
  have hidx_i_lt_k : idx_i < k := lt_of_lt_of_le hidx_i_lt (List.length_take_le k l)
  have hidx_i_lt_l : idx_i < l.length := lt_of_lt_of_le hidx_i_lt (List.length_take_le' k l)
  have hk_le_idx_j : k ≤ idx_j := by
    by_contra hlt
    push Not at hlt
    have hlt_take : idx_j < (l.take k).length := by
      rw [List.length_take]
      exact lt_min hlt hidx_j_lt
    have hj_in : j ∈ l.take k :=
      List.mem_iff_getElem.mpr ⟨idx_j, hlt_take, by simp [List.getElem_take, hidx_j_eq]⟩
    exact hj_not_take hj_in
  have hpair : l.Pairwise (topKRel u) := (Finset.univ : Finset (Fin d)).pairwise_sort (topKRel u)
  have hlt_fin : (⟨idx_i, hidx_i_lt_l⟩ : Fin l.length) < ⟨idx_j, hidx_j_lt⟩ :=
    Fin.lt_def.mpr (lt_of_lt_of_le hidx_i_lt_k hk_le_idx_j)
  have hrel : topKRel u l[idx_i] l[idx_j] := hpair.rel_get_of_lt hlt_fin
  have hi_l : l[idx_i] = i := by
    simpa [List.getElem_take] using hidx_i_eq
  rw [hi_l, hidx_j_eq] at hrel
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- At `k = 0`, `topKActivation 0 u` vanishes identically. -/
@[simp] theorem topKActivation_zero {d : ℕ} (u : Fin d → ℝ) :
    topKActivation 0 u = 0 := by
  ext i
  have hcard : (topKIndices 0 u).card = 0 := by simp [card_topKIndices]
  rw [Finset.card_eq_zero] at hcard
  simp [topKActivation_apply, hcard]

/-- At `k = 0`, the sparse autoencoder projector collapses to the constant bias `b_pre`. -/
@[simp] theorem sparseAutoencoderProjector_zero {d d_hid : ℕ}
    (W_enc : Matrix (Fin d_hid) (Fin d) ℝ) (b_pre : Fin d → ℝ)
    (W_dec : Matrix (Fin d) (Fin d_hid) ℝ) (z₁ : Fin d → ℝ) :
    sparseAutoencoderProjector W_enc b_pre W_dec 0 z₁ = b_pre := by
  simp [sparseAutoencoderProjector_def]

/-- When `d ≤ k`, `topKActivation k u` retains every coordinate unchanged. -/
theorem topKActivation_of_card_le {d k : ℕ} (hk : d ≤ k) (u : Fin d → ℝ) :
    topKActivation k u = u := by
  have huniv : topKIndices k u = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_topKIndices, Fintype.card_fin, Nat.min_eq_right hk]
  ext i
  simp [topKActivation_apply, huniv]

/-- **Deterministic Sparse Projector Bottleneck & DPI** (`camera_ready.tex:403`): for any
deterministic projector `Z₂ = g ∘ Z₁` with measurable `g : αZ₁ → αZ₂` along `Z₁ → Z₂ → R`,
$I(Z_1; R) \le I(Z_1; Z_2)$ and $I(Z_1; Z_2) = H(Z_2)$. -/
theorem sparseAutoencoder_bottleneck_dpi {Ω : Type v} [MeasurableSpace Ω] {αZ₁ αZ₂ αR : Type u}
    [Finite αZ₁] [MeasurableSpace αZ₁] [MeasurableSingletonClass αZ₁]
    [Fintype αZ₂] [MeasurableSpace αZ₂] [MeasurableSingletonClass αZ₂]
    [Finite αR] [MeasurableSpace αR] [MeasurableSingletonClass αR]
    {Z₁ : Ω → αZ₁} {R : Ω → αR} {g : αZ₁ → αZ₂}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ₁ : Measurable Z₁) (hg : Measurable g) (hR : Measurable R)
    (hMC : IsDiscreteMarkovChain (triFlowChain Z₁ (g ∘ Z₁) R) P) :
    (mutualInfoRV Z₁ R P).toReal ≤ (mutualInfoRV Z₁ (g ∘ Z₁) P).toReal ∧
      (mutualInfoRV Z₁ (g ∘ Z₁) P).toReal = shannonEntropyRVReal (g ∘ Z₁) P := by
  let _ := Fintype.ofFinite αZ₁
  refine ⟨(information_processing hZ₁ (hg.comp hZ₁) hR hMC).1, ?_⟩
  rw [mutualInfoRV_comm hZ₁.aemeasurable (hg.comp hZ₁).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hg.comp hZ₁).aemeasurable hZ₁.aemeasurable,
    condEntropyRVReal_comp_self hg hZ₁.aemeasurable, sub_zero]

end SparseProjector

end Papers.arxiv_2503_00507

end
