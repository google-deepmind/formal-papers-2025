module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canchen Jiang, Ariel Liebman, Bo Jie, Hao
   Wang, "Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of
   Electric Vehicles Under Uncertainties", arXiv:2502.09290, https://arxiv.org/abs/2502.09290,
   DOI: https://doi.org/10.1016/j.renene.2025.122668. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Tactic.FinCases

/-!
# Transformer-Based Forecasting Model (`GRU-EN-TFD`) and LSTM Baseline

Lean 4 formalization of Section 4.2 ("Transformer-based Forecasting Model", `GRU-EN-TFD` and `LSTM`
baseline, lines 441–470 & line 570) of Canchen Jiang, Ariel Liebman, Bo Jie, and Hao Wang,
*Dynamic Rolling Horizon Optimization for Network-Constrained V2X Value Stacking of Electric
Vehicles Under Uncertainties* (`main.tex`, `arXiv:2502.09290v2`).

## Main declarations

- **Min-max scaling**: `Papers.arxiv_2502_09290.minMaxNormalize`,
  `Papers.arxiv_2502_09290.minMaxDenormalize`, `Papers.arxiv_2502_09290.minMaxNormalizeVec`,
  `Papers.arxiv_2502_09290.minMaxDenormalizeVec`, `Papers.arxiv_2502_09290.seqMin`,
  `Papers.arxiv_2502_09290.seqMax`, `Papers.arxiv_2502_09290.seqRange`,
  `Papers.arxiv_2502_09290.seqRange_eq_gridRange`,
  `Papers.arxiv_2502_09290.minMaxDenormalize_minMaxNormalize`,
  `Papers.arxiv_2502_09290.minMaxNormalize_minMaxDenormalize`,
  `Papers.arxiv_2502_09290.minMaxNormalize_mem_Icc`,
  `Papers.arxiv_2502_09290.exists_minMax_degenerate_witness`.
- **GRU & LSTM cells/layers**: `Papers.arxiv_2502_09290.hadamardMul`,
  `Papers.arxiv_2502_09290.GRUParams`, `Papers.arxiv_2502_09290.gruStep`,
  `Papers.arxiv_2502_09290.gruRollout`, `Papers.arxiv_2502_09290.gruLayer`,
  `Papers.arxiv_2502_09290.abs_gruRollout_le`, `Papers.arxiv_2502_09290.continuous_gruLayer`,
  `Papers.arxiv_2502_09290.LSTMParams`, `Papers.arxiv_2502_09290.lstmStep`,
  `Papers.arxiv_2502_09290.lstmRollout`, `Papers.arxiv_2502_09290.lstmLayer`,
  `Papers.arxiv_2502_09290.abs_lstmLayer_lt_one`, `Papers.arxiv_2502_09290.continuous_lstmLayer`.
- **Encoder**: `Papers.arxiv_2502_09290.attentionScores`,
  `Papers.arxiv_2502_09290.scaledDotProductAttention`, `Papers.arxiv_2502_09290.probSparseScore`,
  `Papers.arxiv_2502_09290.probSparseScore_nonneg`,
  `Papers.arxiv_2502_09290.probSparseScore_eq_zero_iff`, `Papers.arxiv_2502_09290.meanValue`,
  `Papers.arxiv_2502_09290.probSparseThresholdMask`,
  `Papers.arxiv_2502_09290.probSparseSelfAttention`, `Papers.arxiv_2502_09290.seqLinearProj`,
  `Papers.arxiv_2502_09290.poolWindow`, `Papers.arxiv_2502_09290.maxPool1d`,
  `Papers.arxiv_2502_09290.EncoderParams`, `Papers.arxiv_2502_09290.encoderWithMask`,
  `Papers.arxiv_2502_09290.encoderLayer`, `Papers.arxiv_2502_09290.continuous_encoderWithMask`.
- **Temporal fusion decoder, `GRU-EN-TFD`, RMSE, and witnesses**:
  `Papers.arxiv_2502_09290.staticEnrichment`, `Papers.arxiv_2502_09290.causalMask`,
  `Papers.arxiv_2502_09290.temporalSelfAttention`,
  `Papers.arxiv_2502_09290.temporalSelfAttention_congr_causal`,
  `Papers.arxiv_2502_09290.positionWiseFFN`, `Papers.arxiv_2502_09290.TFDParams`,
  `Papers.arxiv_2502_09290.tfdLayer`, `Papers.arxiv_2502_09290.GruEnTfdParams`,
  `Papers.arxiv_2502_09290.gruEnTfdForecastWithMask`, `Papers.arxiv_2502_09290.gruEnTfdForecast`,
  `Papers.arxiv_2502_09290.forecastRMSE`, `Papers.arxiv_2502_09290.forecastRMSE_nonneg`,
  `Papers.arxiv_2502_09290.forecastRMSE_eq_zero_iff`,
  `Papers.arxiv_2502_09290.continuous_gruEnTfdForecastWithMask`,
  `Papers.arxiv_2502_09290.exists_lstmLayer_eval_witness`,
  `Papers.arxiv_2502_09290.exists_gruEnTfd_eval_witness`,
  `Papers.arxiv_2502_09290.exists_gruEnTfd_48_24_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09290v2`, lines 441–470, 570,
788–819, `\label{Transformer}`, `\label{fig: GRU-EN-TFD}`, `\label{Tab: 1}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_09290

/-! ### Common Vector & Continuity Helpers -/

section Helpers

/-- Elementwise (Hadamard) product `(u ⊙ v) i = u i * v i` on `Fin d → ℝ`. -/
def hadamardMul {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ := fun i ↦ u i * v i
lemma hadamardMul_def {d : ℕ} (u v : Fin d → ℝ) : hadamardMul u v = fun i ↦ u i * v i := rfl
@[simp, grind =] lemma hadamardMul_apply {d : ℕ} (u v : Fin d → ℝ) (i : Fin d) :
    hadamardMul u v i = u i * v i := rfl

private lemma continuous_hadamardMul_comp {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f g : α → Fin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ hadamardMul (f a) (g a)) :=
  continuous_pi fun i ↦ ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

/-- Joint continuity of `hadamardMul` on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem continuous_hadamardMul {d : ℕ} :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ hadamardMul p.1 p.2) :=
  continuous_hadamardMul_comp continuous_fst continuous_snd

private lemma continuous_mulVec_comp {α : Type*} [TopologicalSpace α] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {f : α → Fin n → ℝ} (hf : Continuous f) :
    Continuous (fun a ↦ M.mulVec (f a)) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun a ↦ ∑ j : Fin n, M i j * f a j
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp hf)

private lemma continuous_affine_gate_comp {α : Type*} [TopologicalSpace α] {inDim hidDim : ℕ}
    (W : Matrix (Fin hidDim) (Fin inDim) ℝ) (U : Matrix (Fin hidDim) (Fin hidDim) ℝ)
    (b : Fin hidDim → ℝ) (act : ℝ → ℝ) (hact : Continuous act)
    {fh : α → Fin hidDim → ℝ} {fx : α → Fin inDim → ℝ} (hh : Continuous fh) (hx : Continuous fx) :
    Continuous (fun a ↦ NeuralNetwork.multidimAct act (W.mulVec (fx a) + U.mulVec (fh a) + b)) :=
  (NeuralNetwork.continuous_multidimAct hact).comp
    (((continuous_mulVec_comp W hx).add (continuous_mulVec_comp U hh)).add continuous_const)

private lemma continuous_padSeq {K d : ℕ} (m : ℕ) :
    Continuous (fun x : Fin K → Fin d → ℝ ↦
      if hm : m < K then x ⟨m, hm⟩ else (0 : Fin d → ℝ)) := by
  by_cases hm : m < K
  · refine (continuous_apply (⟨m, hm⟩ : Fin K)).congr fun _ ↦ ?_; split_ifs; rfl
  · refine (continuous_const : Continuous fun _ : Fin K → Fin d → ℝ ↦ (0 : Fin d → ℝ)).congr
      fun _ ↦ ?_; split_ifs; rfl

private lemma continuous_concatVec_comp {α : Type*} [TopologicalSpace α] {n m : ℕ}
    {f : α → Fin n → Fin m → ℝ} (hf : Continuous f) :
    Continuous (fun a ↦ NeuralNetwork.concatVec (f a)) := by
  refine continuous_pi fun idx ↦ ?_; simp_rw [NeuralNetwork.concatVec_def]
  exact ((continuous_apply (finProdFinEquiv.symm idx).2).comp
    ((continuous_apply (finProdFinEquiv.symm idx).1).comp hf))

private lemma continuous_blockVec_comp {α : Type*} [TopologicalSpace α] {n m : ℕ}
    {f : α → Fin (n * m) → ℝ} (hf : Continuous f) :
    Continuous (fun a ↦ NeuralNetwork.blockVec (n := n) (m := m) (f a)) := by
  refine continuous_pi fun k ↦ continuous_pi fun i ↦ ?_; simp_rw [NeuralNetwork.blockVec_def]
  exact (continuous_apply (finProdFinEquiv (k, i))).comp hf

private lemma inf'_le_simplex_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : s.IsSimplexWeightOn w) (v : ι → ℝ) : s.inf' hs v ≤ ∑ j ∈ s, w j * v j := by
  have hle : ∑ j ∈ s, w j * s.inf' hs v ≤ ∑ j ∈ s, w j * v j :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le v hj) (hw.1 j hj)
  rwa [← Finset.sum_mul, hw.2, one_mul] at hle

private lemma simplex_sum_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} (hw : s.IsSimplexWeightOn w) (v : ι → ℝ) : ∑ j ∈ s, w j * v j ≤ s.sup' hs v := by
  have hle : ∑ j ∈ s, w j * v j ≤ ∑ j ∈ s, w j * s.sup' hs v :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' v hj) (hw.1 j hj)
  rwa [← Finset.sum_mul, hw.2, one_mul] at hle

private lemma continuous_softmax_apply {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : α → ι → ℝ} (hf : Continuous f) (i : ι) :
    Continuous (fun a ↦ s.softmax (f a) i) := by
  simp_rw [Finset.softmax_apply]
  refine (Real.continuous_exp.comp ((continuous_apply i).comp hf)).div ?_ fun a ↦
    (Finset.sum_exp_pos hs (f a)).ne'
  exact continuous_finsetSum s fun j _ ↦ Real.continuous_exp.comp ((continuous_apply j).comp hf)

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j t hjt ih =>
    by_cases ht : t.Nonempty
    · have hcont_t := ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun a ↦ (insert j t).sup' hs (fun i ↦ f i a)) =
          fun a ↦ max (f j a) (t.sup' ht (fun i ↦ f i a)) :=
        funext fun a ↦ Finset.sup'_insert ht (fun i ↦ f i a)
      rw [heq]; exact (hf j (Finset.mem_insert_self j t)).max hcont_t
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      have heq : (fun a ↦ (insert j (∅ : Finset ι)).sup' hs (fun i ↦ f i a)) = f j :=
        funext fun a ↦ by simp
      rw [heq]; exact hf j (Finset.mem_insert_self j ∅)

end Helpers

/-! ### Section 1: Min-Max Normalization & Denormalization -/

section MinMaxNormalization

/-- Scalar Min-Max normalization `(x - lo) / (hi - lo)` (totalized to `0` when `lo = hi`). -/
noncomputable def minMaxNormalize (lo hi x : ℝ) : ℝ := (x - lo) / (hi - lo)
lemma minMaxNormalize_def (lo hi x : ℝ) : minMaxNormalize lo hi x = (x - lo) / (hi - lo) := rfl

/-- Scalar Min-Max denormalization `lo + z * (hi - lo)`. -/
noncomputable def minMaxDenormalize (lo hi z : ℝ) : ℝ := lo + z * (hi - lo)
lemma minMaxDenormalize_def (lo hi z : ℝ) : minMaxDenormalize lo hi z = lo + z * (hi - lo) := rfl

@[simp, grind =] lemma minMaxNormalize_lo (lo hi : ℝ) : minMaxNormalize lo hi lo = 0 := by
  simp [minMaxNormalize_def]
@[simp] lemma minMaxNormalize_hi {lo hi : ℝ} (h : lo ≠ hi) : minMaxNormalize lo hi hi = 1 := by
  rw [minMaxNormalize_def, div_self (sub_ne_zero.mpr h.symm)]
@[simp, grind =] lemma minMaxDenormalize_zero (lo hi : ℝ) : minMaxDenormalize lo hi 0 = lo := by
  simp [minMaxDenormalize_def]
@[simp, grind =] lemma minMaxDenormalize_one (lo hi : ℝ) : minMaxDenormalize lo hi 1 = hi := by
  simp [minMaxDenormalize_def]

/-- Left inverse identity: `minMaxDenormalize lo hi (minMaxNormalize lo hi x) = x` (`lo ≠ hi`). -/
theorem minMaxDenormalize_minMaxNormalize {lo hi x : ℝ} (h : lo ≠ hi) :
    minMaxDenormalize lo hi (minMaxNormalize lo hi x) = x := by
  rw [minMaxDenormalize_def, minMaxNormalize_def, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]; ring

/-- Right inverse identity: `minMaxNormalize lo hi (minMaxDenormalize lo hi z) = z` (`lo ≠ hi`). -/
theorem minMaxNormalize_minMaxDenormalize {lo hi z : ℝ} (h : lo ≠ hi) :
    minMaxNormalize lo hi (minMaxDenormalize lo hi z) = z := by
  rw [minMaxNormalize_def, minMaxDenormalize_def, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.symm)]

/-- Unit-interval containment `[0, 1]` for normalized values in `[lo, hi]` (`lo < hi`). -/
theorem minMaxNormalize_mem_Icc {lo hi x : ℝ} (hlh : lo < hi) (hx : x ∈ Set.Icc lo hi) :
    minMaxNormalize lo hi x ∈ Set.Icc 0 1 := by
  have hpos := sub_pos.mpr hlh; rw [Set.mem_Icc, minMaxNormalize_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 lo)⟩
/-- Range containment `[lo, hi]` for denormalized values in `[0, 1]` (`lo ≤ hi`). -/
theorem minMaxDenormalize_mem_Icc {lo hi z : ℝ} (hlh : lo ≤ hi) (hz : z ∈ Set.Icc 0 1) :
    minMaxDenormalize lo hi z ∈ Set.Icc lo hi := by
  have hnn := sub_nonneg.mpr hlh; rw [Set.mem_Icc, minMaxDenormalize_def]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hz.1 hnn), by nlinarith [hz.2]⟩
/-- Strict monotonicity of `minMaxNormalize lo hi` when `lo < hi`. -/
theorem minMaxNormalize_strictMono {lo hi : ℝ} (hlh : lo < hi) :
    StrictMono (minMaxNormalize lo hi) := fun _ _ hab ↦
  div_lt_div_of_pos_right (sub_lt_sub_right hab lo) (sub_pos.mpr hlh)
/-- Strict monotonicity of `minMaxDenormalize lo hi` when `lo < hi`. -/
theorem minMaxDenormalize_strictMono {lo hi : ℝ} (hlh : lo < hi) :
    StrictMono (minMaxDenormalize lo hi) := fun _ _ hab ↦ by
  simp only [minMaxDenormalize_def]; have hpos := sub_pos.mpr hlh; gcongr
/-- Continuity of scalar Min-Max normalization for fixed `(lo, hi)`. -/
@[continuity, fun_prop] theorem continuous_minMaxNormalize (lo hi : ℝ) :
    Continuous (minMaxNormalize lo hi) := by
  rw [show minMaxNormalize lo hi = fun x ↦ (x - lo) / (hi - lo) from
    funext (minMaxNormalize_def lo hi)]
  exact (continuous_id.sub continuous_const).div_const (hi - lo)
/-- Continuity of scalar Min-Max denormalization for fixed `(lo, hi)`. -/
@[continuity, fun_prop] theorem continuous_minMaxDenormalize (lo hi : ℝ) :
    Continuous (minMaxDenormalize lo hi) := by
  rw [show minMaxDenormalize lo hi = fun z ↦ lo + z * (hi - lo) from
    funext (minMaxDenormalize_def lo hi)]
  exact continuous_const.add (continuous_id.mul continuous_const)
/-- Degenerate totalization: `minMaxNormalize c c x = 0`. -/
theorem minMaxNormalize_degenerate (c x : ℝ) : minMaxNormalize c c x = 0 := by
  simp [minMaxNormalize_def]
/-- Degenerate constant behavior: `minMaxDenormalize c c z = c`. -/
theorem minMaxDenormalize_degenerate (c z : ℝ) : minMaxDenormalize c c z = c := by
  simp [minMaxDenormalize_def]
/-- Sharpness witness for the `lo ≠ hi` guard in Min-Max inverse theorems. -/
theorem exists_minMax_degenerate_witness : ∃ lo hi x : ℝ, lo = hi ∧ x ≠ lo ∧
    minMaxNormalize lo hi x = 0 ∧ minMaxDenormalize lo hi (minMaxNormalize lo hi x) ≠ x :=
  ⟨1, 1, 3, rfl, by norm_num, minMaxNormalize_degenerate 1 3, by
    rw [minMaxNormalize_degenerate, minMaxDenormalize_degenerate]; norm_num⟩

section VectorAndStats
variable {K n : ℕ}

/-- Featurewise Min-Max normalization of `x : Fin K → Fin n → ℝ`. -/
noncomputable def minMaxNormalizeVec (lo hi : Fin n → ℝ) (x : Fin K → Fin n → ℝ) :
    Fin K → Fin n → ℝ := fun k j ↦ minMaxNormalize (lo j) (hi j) (x k j)
lemma minMaxNormalizeVec_def (lo hi : Fin n → ℝ) (x : Fin K → Fin n → ℝ) :
    minMaxNormalizeVec lo hi x = fun k j ↦ minMaxNormalize (lo j) (hi j) (x k j) := rfl
@[simp, grind =] lemma minMaxNormalizeVec_apply (lo hi : Fin n → ℝ) (x : Fin K → Fin n → ℝ)
    (k : Fin K) (j : Fin n) :
    minMaxNormalizeVec lo hi x k j = minMaxNormalize (lo j) (hi j) (x k j) := rfl

/-- Featurewise Min-Max denormalization of `z : Fin K → Fin n → ℝ`. -/
noncomputable def minMaxDenormalizeVec (lo hi : Fin n → ℝ) (z : Fin K → Fin n → ℝ) :
    Fin K → Fin n → ℝ := fun k j ↦ minMaxDenormalize (lo j) (hi j) (z k j)
lemma minMaxDenormalizeVec_def (lo hi : Fin n → ℝ) (z : Fin K → Fin n → ℝ) :
    minMaxDenormalizeVec lo hi z = fun k j ↦ minMaxDenormalize (lo j) (hi j) (z k j) := rfl
@[simp, grind =] lemma minMaxDenormalizeVec_apply (lo hi : Fin n → ℝ) (z : Fin K → Fin n → ℝ)
    (k : Fin K) (j : Fin n) :
    minMaxDenormalizeVec lo hi z k j = minMaxDenormalize (lo j) (hi j) (z k j) := rfl

/-- Vector left-inverse identity under `∀ j, lo j ≠ hi j`. -/
theorem minMaxDenormalizeVec_minMaxNormalizeVec {lo hi : Fin n → ℝ} (h : ∀ j, lo j ≠ hi j)
    (x : Fin K → Fin n → ℝ) : minMaxDenormalizeVec lo hi (minMaxNormalizeVec lo hi x) = x := by
  ext k j; exact minMaxDenormalize_minMaxNormalize (h j)
/-- Vector right-inverse identity under `∀ j, lo j ≠ hi j`. -/
theorem minMaxNormalizeVec_minMaxDenormalizeVec {lo hi : Fin n → ℝ} (h : ∀ j, lo j ≠ hi j)
    (z : Fin K → Fin n → ℝ) : minMaxNormalizeVec lo hi (minMaxDenormalizeVec lo hi z) = z := by
  ext k j; exact minMaxNormalize_minMaxDenormalize (h j)
/-- Continuity of `minMaxNormalizeVec lo hi`. -/
@[continuity, fun_prop] theorem continuous_minMaxNormalizeVec (lo hi : Fin n → ℝ) :
    Continuous (minMaxNormalizeVec (K := K) lo hi) :=
  continuous_pi fun k ↦ continuous_pi fun j ↦
    (continuous_minMaxNormalize (lo j) (hi j)).comp ((continuous_apply j).comp (continuous_apply k))
/-- Continuity of `minMaxDenormalizeVec lo hi`. -/
@[continuity, fun_prop] theorem continuous_minMaxDenormalizeVec (lo hi : Fin n → ℝ) :
    Continuous (minMaxDenormalizeVec (K := K) lo hi) :=
  continuous_pi fun k ↦ continuous_pi fun j ↦
    (continuous_minMaxDenormalize (lo j) (hi j)).comp
      ((continuous_apply j).comp (continuous_apply k))
variable [Nonempty (Fin K)]
/-- Featurewise minimum over `Fin K → Fin n → ℝ`. -/
noncomputable def seqMin (x : Fin K → Fin n → ℝ) (j : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ x k j)
lemma seqMin_def (x : Fin K → Fin n → ℝ) (j : Fin n) :
    seqMin x j = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ x k j) := rfl
/-- Featurewise maximum over `Fin K → Fin n → ℝ`. -/
noncomputable def seqMax (x : Fin K → Fin n → ℝ) (j : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k j)
lemma seqMax_def (x : Fin K → Fin n → ℝ) (j : Fin n) :
    seqMax x j = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k j) := rfl
/-- Featurewise dynamic range `seqMax x j - seqMin x j`. -/
noncomputable def seqRange (x : Fin K → Fin n → ℝ) (j : Fin n) : ℝ := seqMax x j - seqMin x j
lemma seqRange_def (x : Fin K → Fin n → ℝ) (j : Fin n) :
    seqRange x j = seqMax x j - seqMin x j := rfl
/-- Agreement between `Papers.arxiv_2502_09290.seqRange` and `NumericalAnalysis.gridRange`. -/
theorem seqRange_eq_gridRange (x : Fin K → Fin n → ℝ) (j : Fin n) :
    seqRange x j = NumericalAnalysis.gridRange (fun k ↦ x k j) :=
  (NumericalAnalysis.gridRange_def (fun k ↦ x k j)).symm
lemma seqMin_le (x : Fin K → Fin n → ℝ) (k : Fin K) (j : Fin n) : seqMin x j ≤ x k j :=
  Finset.inf'_le (fun m ↦ x m j) (Finset.mem_univ k)
lemma le_seqMax (x : Fin K → Fin n → ℝ) (k : Fin K) (j : Fin n) : x k j ≤ seqMax x j :=
  Finset.le_sup' (fun m ↦ x m j) (Finset.mem_univ k)
/-- Nonnegativity of featurewise sequence range. -/
theorem seqRange_nonneg (x : Fin K → Fin n → ℝ) (j : Fin n) : 0 ≤ seqRange x j := by
  rw [seqRange_eq_gridRange]; exact NumericalAnalysis.gridRange_nonneg _
/-- Strict positivity characterization of featurewise sequence range. -/
theorem seqRange_pos_iff (x : Fin K → Fin n → ℝ) (j : Fin n) :
    0 < seqRange x j ↔ ∃ k₁ k₂ : Fin K, x k₁ j ≠ x k₂ j := by
  rw [seqRange_eq_gridRange]; exact NumericalAnalysis.gridRange_pos_iff _
/-- Empirical Min-Max normalization maps every entry into `[0, 1]` when `0 < seqRange x j`. -/
theorem minMaxNormalizeVec_seqMin_seqMax_mem_Icc (x : Fin K → Fin n → ℝ) (k : Fin K) {j : Fin n}
    (hr : 0 < seqRange x j) : minMaxNormalizeVec (seqMin x) (seqMax x) x k j ∈ Set.Icc 0 1 :=
  minMaxNormalize_mem_Icc (sub_pos.mp hr) ⟨seqMin_le x k j, le_seqMax x k j⟩

end VectorAndStats
end MinMaxNormalization

/-! ### Section 2: GRU Cell & Layer -/

section GRU

/-- Parameters of a Gated Recurrent Unit (GRU) cell mapping `(inDim, hidDim)`. -/
@[ext] structure GRUParams (inDim hidDim : ℕ) where
  /-- Input-to-update weight matrix `W_z`. -/ wZ : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Input-to-reset weight matrix `W_r`. -/ wR : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Input-to-candidate weight matrix `W_h`. -/ wH : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Recurrent-to-update weight matrix `U_z`. -/ uZ : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Recurrent-to-reset weight matrix `U_r`. -/ uR : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Recurrent-to-candidate weight matrix `U_h`. -/ uH : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Update-gate bias `b_z`. -/ bZ : Fin hidDim → ℝ
  /-- Reset-gate bias `b_r`. -/ bR : Fin hidDim → ℝ
  /-- Candidate-state bias `b_h`. -/ bH : Fin hidDim → ℝ

section GRUOps
variable {inDim hidDim : ℕ} (P : GRUParams inDim hidDim)

/-- GRU update gate `z_t = σ(W_z x_t + U_z h_{t-1} + b_z)`. -/
noncomputable def gruUpdateGate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (P.wZ.mulVec x + P.uZ.mulVec h + P.bZ)
lemma gruUpdateGate_def (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : gruUpdateGate P h x =
    NeuralNetwork.multidimAct Real.sigmoid (P.wZ.mulVec x + P.uZ.mulVec h + P.bZ) := rfl
@[simp, grind =] lemma gruUpdateGate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) :
    gruUpdateGate P h x i = Real.sigmoid ((P.wZ.mulVec x + P.uZ.mulVec h + P.bZ) i) := rfl

/-- GRU reset gate `r_t = σ(W_r x_t + U_r h_{t-1} + b_r)`. -/
noncomputable def gruResetGate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (P.wR.mulVec x + P.uR.mulVec h + P.bR)
lemma gruResetGate_def (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : gruResetGate P h x =
    NeuralNetwork.multidimAct Real.sigmoid (P.wR.mulVec x + P.uR.mulVec h + P.bR) := rfl
@[simp, grind =] lemma gruResetGate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) :
    gruResetGate P h x i = Real.sigmoid ((P.wR.mulVec x + P.uR.mulVec h + P.bR) i) := rfl

/-- GRU candidate state `\tilde{h}_t = \tanh(W_h x_t + U_h (r_t ⊙ h_{t-1}) + b_h)`. -/
noncomputable def gruCandidate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.tanh
    (P.wH.mulVec x + P.uH.mulVec (hadamardMul (gruResetGate P h x) h) + P.bH)
lemma gruCandidate_def (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : gruCandidate P h x =
    NeuralNetwork.multidimAct Real.tanh
      (P.wH.mulVec x + P.uH.mulVec (hadamardMul (gruResetGate P h x) h) + P.bH) := rfl
@[simp, grind =] lemma gruCandidate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) : gruCandidate P h x i = Real.tanh
      ((P.wH.mulVec x + P.uH.mulVec (hadamardMul (gruResetGate P h x) h) + P.bH) i) := rfl

/-- Single-step GRU transition `h_t = (1 - z_t) ⊙ h_{t-1} + z_t ⊙ \tilde{h}_t`. -/
noncomputable def gruStep (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  hadamardMul (fun i ↦ 1 - gruUpdateGate P h x i) h +
    hadamardMul (gruUpdateGate P h x) (gruCandidate P h x)
lemma gruStep_def (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : gruStep P h x =
    hadamardMul (fun i ↦ 1 - gruUpdateGate P h x i) h +
      hadamardMul (gruUpdateGate P h x) (gruCandidate P h x) := rfl
@[simp, grind =] lemma gruStep_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    gruStep P h x i =
      (1 - gruUpdateGate P h x i) * h i + gruUpdateGate P h x i * gruCandidate P h x i := rfl

lemma gruUpdateGate_pos (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    0 < gruUpdateGate P h x i := Real.sigmoid_pos _
lemma gruUpdateGate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    gruUpdateGate P h x i < 1 := Real.sigmoid_lt_one _
lemma gruResetGate_pos (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    0 < gruResetGate P h x i := Real.sigmoid_pos _
lemma gruResetGate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    gruResetGate P h x i < 1 := Real.sigmoid_lt_one _
lemma abs_gruCandidate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    |gruCandidate P h x i| < 1 := Real.abs_tanh_lt_one _

/-- One-step coordinate bound for `gruStep`: `|gruStep P h x i| ≤ max |h i| 1`. -/
theorem abs_gruStep_le (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (i : Fin hidDim) :
    |gruStep P h x i| ≤ max |h i| 1 := by
  have hz0 := (gruUpdateGate_pos P h x i).le
  have hz1 : 0 ≤ 1 - gruUpdateGate P h x i := sub_nonneg.mpr (gruUpdateGate_lt_one P h x i).le
  have hc := (abs_gruCandidate_lt_one P h x i).le
  calc |gruStep P h x i|
      ≤ |(1 - gruUpdateGate P h x i) * h i| + |gruUpdateGate P h x i * gruCandidate P h x i| :=
        abs_add_le _ _
    _ = (1 - gruUpdateGate P h x i) * |h i| + gruUpdateGate P h x i * |gruCandidate P h x i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hz1, abs_of_nonneg hz0]
    _ ≤ (1 - gruUpdateGate P h x i) * max |h i| 1 + gruUpdateGate P h x i * max |h i| 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hz1)
          (mul_le_mul_of_nonneg_left (hc.trans (le_max_right _ _)) hz0)
    _ = max |h i| 1 := by ring

/-- Strict unit-cube invariance for `gruStep`: `|h i| < 1 → |gruStep P h x i| < 1`. -/
theorem abs_gruStep_lt_one_of_lt_one {h : Fin hidDim → ℝ} {i : Fin hidDim} (hh : |h i| < 1)
    (x : Fin inDim → ℝ) : |gruStep P h x i| < 1 := by
  have hz0 := (gruUpdateGate_pos P h x i).le
  have hz1 : 0 ≤ 1 - gruUpdateGate P h x i := sub_nonneg.mpr (gruUpdateGate_lt_one P h x i).le
  have h1 := mul_le_of_le_one_right hz1 hh.le
  have h2 := mul_lt_of_lt_one_right (gruUpdateGate_pos P h x i) (abs_gruCandidate_lt_one P h x i)
  calc |gruStep P h x i|
      ≤ |(1 - gruUpdateGate P h x i) * h i| + |gruUpdateGate P h x i * gruCandidate P h x i| :=
        abs_add_le _ _
    _ = (1 - gruUpdateGate P h x i) * |h i| + gruUpdateGate P h x i * |gruCandidate P h x i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hz1, abs_of_nonneg hz0]
    _ < (1 - gruUpdateGate P h x i) + gruUpdateGate P h x i := by linarith
    _ = 1 := by ring

/-- Discrete-time rollout of a GRU cell via `Dynamics.stateRollout`. -/
noncomputable def gruRollout (h0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) : ℕ → Fin hidDim → ℝ :=
  Dynamics.stateRollout (fun _ h v ↦ gruStep P h v) h0 u
lemma gruRollout_def (h0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) :
    gruRollout P h0 u = Dynamics.stateRollout (fun _ h v ↦ gruStep P h v) h0 u := rfl
@[simp, grind =] lemma gruRollout_zero (h0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) :
    gruRollout P h0 u 0 = h0 := Dynamics.stateRollout_zero _ h0 u
@[simp, grind =] lemma gruRollout_succ (h0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) (k : ℕ) :
    gruRollout P h0 u (k + 1) = gruStep P (gruRollout P h0 u k) (u k) :=
  Dynamics.stateRollout_succ _ h0 u k
/-- Coordinatewise trajectory boundedness of `gruRollout`. -/
theorem abs_gruRollout_le (h0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) (k : ℕ)
    (i : Fin hidDim) : |gruRollout P h0 u k i| ≤ max |h0 i| 1 := by
  induction k with
  | zero => rw [gruRollout_zero]; exact le_max_left _ _
  | succ k ih =>
    rw [gruRollout_succ]; exact (abs_gruStep_le P _ (u k) i).trans (max_le ih (le_max_right _ _))
/-- Uniform sup-norm trajectory bound on `gruRollout` for nonempty hidden dimension. -/
theorem abs_gruRollout_le_max_sup [Nonempty (Fin hidDim)] (h0 : Fin hidDim → ℝ)
    (u : ℕ → Fin inDim → ℝ) (k : ℕ) (i : Fin hidDim) : |gruRollout P h0 u k i| ≤
      max (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |h0 j|)) 1 :=
  (abs_gruRollout_le P h0 u k i).trans
    (max_le_max (Finset.le_sup' (fun j ↦ |h0 j|) (Finset.mem_univ i)) le_rfl)
/-- Strict unit-cube invariance along `gruRollout`. -/
theorem abs_gruRollout_lt_one_of_lt_one {h0 : Fin hidDim → ℝ} {i : Fin hidDim}
    (hh : |h0 i| < 1) (u : ℕ → Fin inDim → ℝ) (k : ℕ) : |gruRollout P h0 u k i| < 1 := by
  induction k with
  | zero => rw [gruRollout_zero]; exact hh
  | succ k ih => rw [gruRollout_succ]; exact abs_gruStep_lt_one_of_lt_one P ih (u k)

/-- Finite-horizon GRU layer mapping `x : Fin K → Fin inDim → ℝ` to hidden states. -/
noncomputable def gruLayer {K : ℕ} (h0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ)
    (k : Fin K) : Fin hidDim → ℝ :=
  gruRollout P h0 (fun m ↦ if hm : m < K then x ⟨m, hm⟩ else 0) (k.val + 1)
lemma gruLayer_def {K : ℕ} (h0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ) :
    gruLayer P h0 x = fun k ↦
      gruRollout P h0 (fun m ↦ if hm : m < K then x ⟨m, hm⟩ else 0) (k.val + 1) := rfl
@[simp, grind =] lemma gruLayer_apply {K : ℕ} (h0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ)
    (k : Fin K) : gruLayer P h0 x k =
      gruRollout P h0 (fun m ↦ if hm : m < K then x ⟨m, hm⟩ else 0) (k.val + 1) := rfl
/-- Coordinatewise trajectory bound for `gruLayer`. -/
theorem abs_gruLayer_le {K : ℕ} (h0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ)
    (k : Fin K) (i : Fin hidDim) : |gruLayer P h0 x k i| ≤ max |h0 i| 1 :=
  abs_gruRollout_le P h0 _ (k.val + 1) i

private lemma continuous_gruStep_comp {α : Type*} [TopologicalSpace α]
    {fh : α → Fin hidDim → ℝ} {fx : α → Fin inDim → ℝ} (hh : Continuous fh)
    (hx : Continuous fx) : Continuous (fun a ↦ gruStep P (fh a) (fx a)) := by
  have hz := continuous_affine_gate_comp P.wZ P.uZ P.bZ Real.sigmoid continuous_sigmoid hh hx
  have hr := continuous_affine_gate_comp P.wR P.uR P.bR Real.sigmoid continuous_sigmoid hh hx
  have hcand : Continuous (fun a ↦ gruCandidate P (fh a) (fx a)) :=
    (NeuralNetwork.continuous_multidimAct Real.continuous_tanh).comp
      (((continuous_mulVec_comp P.wH hx).add
        (continuous_mulVec_comp P.uH (continuous_hadamardMul_comp hr hh))).add continuous_const)
  have h1mz : Continuous (fun a i ↦ 1 - gruUpdateGate P (fh a) (fx a) i) :=
    continuous_pi fun i ↦ continuous_const.sub ((continuous_apply i).comp hz)
  exact (continuous_hadamardMul_comp h1mz hh).add (continuous_hadamardMul_comp hz hcand)

/-- Joint continuity of `gruStep P` on `(Fin hidDim → ℝ) × (Fin inDim → ℝ)`. -/
theorem continuous_gruStep_uncurry :
    Continuous (fun p : (Fin hidDim → ℝ) × (Fin inDim → ℝ) ↦ gruStep P p.1 p.2) :=
  continuous_gruStep_comp P continuous_fst continuous_snd
/-- Continuity of the finite-horizon GRU layer `gruLayer P h0`. -/
@[continuity, fun_prop] theorem continuous_gruLayer {K : ℕ} (h0 : Fin hidDim → ℝ) :
    Continuous (gruLayer (K := K) P h0) := by
  have hroll : ∀ m : ℕ, Continuous (fun x : Fin K → Fin inDim → ℝ ↦
      gruRollout P h0 (fun t ↦ if ht : t < K then x ⟨t, ht⟩ else 0) m) := by
    intro m; induction m with
    | zero => simp_rw [gruRollout_zero]; exact continuous_const
    | succ m ih =>
      simp_rw [gruRollout_succ]; exact continuous_gruStep_comp P ih (continuous_padSeq m)
  exact continuous_pi fun k ↦ hroll (k.val + 1)

end GRUOps
end GRU

/-! ### Section 3: LSTM Baseline Cell & Layer -/

section LSTM

/-- Parameters of a Long Short-Term Memory (LSTM) baseline cell mapping `(inDim, hidDim)`. -/
@[ext] structure LSTMParams (inDim hidDim : ℕ) where
  /-- Input-to-forget weight matrix `W_f`. -/ wF : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Input-to-input weight matrix `W_i`. -/ wI : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Input-to-output weight matrix `W_o`. -/ wO : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Input-to-candidate weight matrix `W_c`. -/ wC : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Recurrent-to-forget weight matrix `U_f`. -/ uF : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Recurrent-to-input weight matrix `U_i`. -/ uI : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Recurrent-to-output weight matrix `U_o`. -/ uO : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Recurrent-to-candidate weight matrix `U_c`. -/ uC : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Forget-gate bias `b_f`. -/ bF : Fin hidDim → ℝ
  /-- Input-gate bias `b_i`. -/ bI : Fin hidDim → ℝ
  /-- Output-gate bias `b_o`. -/ bO : Fin hidDim → ℝ
  /-- Candidate-cell bias `b_c`. -/ bC : Fin hidDim → ℝ

section LSTMOps
variable {inDim hidDim : ℕ} (P : LSTMParams inDim hidDim)

/-- LSTM forget gate `f_t = σ(W_f x_t + U_f h_{t-1} + b_f)`. -/
noncomputable def lstmForgetGate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (P.wF.mulVec x + P.uF.mulVec h + P.bF)
@[simp, grind =] lemma lstmForgetGate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) :
    lstmForgetGate P h x i = Real.sigmoid ((P.wF.mulVec x + P.uF.mulVec h + P.bF) i) := rfl
/-- LSTM input gate `i_t = σ(W_i x_t + U_i h_{t-1} + b_i)`. -/
noncomputable def lstmInputGate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (P.wI.mulVec x + P.uI.mulVec h + P.bI)
@[simp, grind =] lemma lstmInputGate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) :
    lstmInputGate P h x i = Real.sigmoid ((P.wI.mulVec x + P.uI.mulVec h + P.bI) i) := rfl
/-- LSTM output gate `o_t = σ(W_o x_t + U_o h_{t-1} + b_o)`. -/
noncomputable def lstmOutputGate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid (P.wO.mulVec x + P.uO.mulVec h + P.bO)
@[simp, grind =] lemma lstmOutputGate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) :
    lstmOutputGate P h x i = Real.sigmoid ((P.wO.mulVec x + P.uO.mulVec h + P.bO) i) := rfl
/-- LSTM candidate cell state `\tilde{c}_t = \tanh(W_c x_t + U_c h_{t-1} + b_c)`. -/
noncomputable def lstmCandidate (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) : Fin hidDim → ℝ :=
  NeuralNetwork.multidimAct Real.tanh (P.wC.mulVec x + P.uC.mulVec h + P.bC)
@[simp, grind =] lemma lstmCandidate_apply (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ)
    (i : Fin hidDim) :
    lstmCandidate P h x i = Real.tanh ((P.wC.mulVec x + P.uC.mulVec h + P.bC) i) := rfl

/-- Single-step LSTM transition `(h_{t-1}, c_{t-1}) ↦ (h_t, c_t)`. -/
noncomputable def lstmStep (state : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) (x : Fin inDim → ℝ) :
    (Fin hidDim → ℝ) × (Fin hidDim → ℝ) :=
  let cNext := hadamardMul (lstmForgetGate P state.1 x) state.2 +
    hadamardMul (lstmInputGate P state.1 x) (lstmCandidate P state.1 x)
  (hadamardMul (lstmOutputGate P state.1 x) (NeuralNetwork.multidimAct Real.tanh cNext), cNext)
lemma lstmStep_def (state : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) (x : Fin inDim → ℝ) :
    lstmStep P state x = (hadamardMul (lstmOutputGate P state.1 x)
      (NeuralNetwork.multidimAct Real.tanh (hadamardMul (lstmForgetGate P state.1 x) state.2 +
        hadamardMul (lstmInputGate P state.1 x) (lstmCandidate P state.1 x))),
      hadamardMul (lstmForgetGate P state.1 x) state.2 +
        hadamardMul (lstmInputGate P state.1 x) (lstmCandidate P state.1 x)) := rfl
@[simp, grind =] lemma lstmStep_fst_apply (state : (Fin hidDim → ℝ) × (Fin hidDim → ℝ))
    (x : Fin inDim → ℝ) (j : Fin hidDim) : (lstmStep P state x).1 j =
      lstmOutputGate P state.1 x j * Real.tanh ((lstmStep P state x).2 j) := rfl
@[simp, grind =] lemma lstmStep_snd_apply (state : (Fin hidDim → ℝ) × (Fin hidDim → ℝ))
    (x : Fin inDim → ℝ) (j : Fin hidDim) : (lstmStep P state x).2 j =
      lstmForgetGate P state.1 x j * state.2 j +
        lstmInputGate P state.1 x j * lstmCandidate P state.1 x j := rfl

lemma lstmForgetGate_pos (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    0 < lstmForgetGate P h x j := Real.sigmoid_pos _
lemma lstmForgetGate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    lstmForgetGate P h x j < 1 := Real.sigmoid_lt_one _
lemma lstmInputGate_pos (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    0 < lstmInputGate P h x j := Real.sigmoid_pos _
lemma lstmInputGate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    lstmInputGate P h x j < 1 := Real.sigmoid_lt_one _
lemma lstmOutputGate_pos (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    0 < lstmOutputGate P h x j := Real.sigmoid_pos _
lemma lstmOutputGate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    lstmOutputGate P h x j < 1 := Real.sigmoid_lt_one _
lemma abs_lstmCandidate_lt_one (h : Fin hidDim → ℝ) (x : Fin inDim → ℝ) (j : Fin hidDim) :
    |lstmCandidate P h x j| < 1 := Real.abs_tanh_lt_one _

/-- Strict hidden-state bound after one LSTM step: `|(lstmStep P state x).1 j| < 1`. -/
theorem abs_lstmStep_fst_lt_one (state : (Fin hidDim → ℝ) × (Fin hidDim → ℝ))
    (x : Fin inDim → ℝ) (j : Fin hidDim) : |(lstmStep P state x).1 j| < 1 := by
  rw [lstmStep_fst_apply, abs_mul, abs_of_pos (lstmOutputGate_pos P state.1 x j)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (lstmOutputGate_lt_one P state.1 x j).le).trans_lt (Real.abs_tanh_lt_one _)

/-- One-step cell-state growth bound: `|(lstmStep P state x).2 j| ≤ |state.2 j| + 1`. -/
theorem abs_lstmStep_snd_le (state : (Fin hidDim → ℝ) × (Fin hidDim → ℝ))
    (x : Fin inDim → ℝ) (j : Fin hidDim) : |(lstmStep P state x).2 j| ≤ |state.2 j| + 1 := by
  rw [lstmStep_snd_apply]
  have hf0 := (lstmForgetGate_pos P state.1 x j).le
  have hf1 := (lstmForgetGate_lt_one P state.1 x j).le
  have hi0 := (lstmInputGate_pos P state.1 x j).le
  have hi1 := (lstmInputGate_lt_one P state.1 x j).le
  have hc1 := (abs_lstmCandidate_lt_one P state.1 x j).le
  calc |lstmForgetGate P state.1 x j * state.2 j +
          lstmInputGate P state.1 x j * lstmCandidate P state.1 x j|
      ≤ |lstmForgetGate P state.1 x j * state.2 j| +
          |lstmInputGate P state.1 x j * lstmCandidate P state.1 x j| := abs_add_le _ _
    _ = lstmForgetGate P state.1 x j * |state.2 j| +
          lstmInputGate P state.1 x j * |lstmCandidate P state.1 x j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hf0, abs_of_nonneg hi0]
    _ ≤ 1 * |state.2 j| + 1 * 1 := add_le_add (mul_le_mul_of_nonneg_right hf1 (abs_nonneg _))
        (mul_le_mul hi1 hc1 (abs_nonneg _) zero_le_one)
    _ = |state.2 j| + 1 := by ring

/-- Discrete-time rollout of an LSTM cell via `Dynamics.stateRollout`. -/
noncomputable def lstmRollout (h0 c0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) :
    ℕ → (Fin hidDim → ℝ) × (Fin hidDim → ℝ) :=
  Dynamics.stateRollout (fun _ s v ↦ lstmStep P s v) (h0, c0) u
lemma lstmRollout_def (h0 c0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) :
    lstmRollout P h0 c0 u = Dynamics.stateRollout (fun _ s v ↦ lstmStep P s v) (h0, c0) u := rfl
@[simp, grind =] lemma lstmRollout_zero (h0 c0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) :
    lstmRollout P h0 c0 u 0 = (h0, c0) := Dynamics.stateRollout_zero _ (h0, c0) u
@[simp, grind =] lemma lstmRollout_succ (h0 c0 : Fin hidDim → ℝ) (u : ℕ → Fin inDim → ℝ) (k : ℕ) :
    lstmRollout P h0 c0 u (k + 1) = lstmStep P (lstmRollout P h0 c0 u k) (u k) :=
  Dynamics.stateRollout_succ _ (h0, c0) u k

/-- Finite-horizon LSTM baseline layer mapping `x : Fin K → Fin inDim → ℝ` to hidden states. -/
noncomputable def lstmLayer {K : ℕ} (h0 c0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ)
    (k : Fin K) : Fin hidDim → ℝ :=
  (lstmRollout P h0 c0 (fun m ↦ if hm : m < K then x ⟨m, hm⟩ else 0) (k.val + 1)).1
lemma lstmLayer_def {K : ℕ} (h0 c0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ) :
    lstmLayer P h0 c0 x = fun k ↦
      (lstmRollout P h0 c0 (fun m ↦ if hm : m < K then x ⟨m, hm⟩ else 0) (k.val + 1)).1 := rfl
@[simp, grind =] lemma lstmLayer_apply {K : ℕ} (h0 c0 : Fin hidDim → ℝ)
    (x : Fin K → Fin inDim → ℝ) (k : Fin K) : lstmLayer P h0 c0 x k =
      (lstmRollout P h0 c0 (fun m ↦ if hm : m < K then x ⟨m, hm⟩ else 0) (k.val + 1)).1 := rfl

/-- Strict hidden-state bound along `lstmLayer`: `|lstmLayer P h0 c0 x k j| < 1`. -/
theorem abs_lstmLayer_lt_one {K : ℕ} (h0 c0 : Fin hidDim → ℝ) (x : Fin K → Fin inDim → ℝ)
    (k : Fin K) (j : Fin hidDim) : |lstmLayer P h0 c0 x k j| < 1 := by
  rw [lstmLayer_apply, lstmRollout_succ]; exact abs_lstmStep_fst_lt_one P _ _ j

private lemma continuous_lstmStep_comp {α : Type*} [TopologicalSpace α]
    {fs : α → (Fin hidDim → ℝ) × (Fin hidDim → ℝ)} {fx : α → Fin inDim → ℝ}
    (hs : Continuous fs) (hx : Continuous fx) : Continuous (fun a ↦ lstmStep P (fs a) (fx a)) := by
  have hh := continuous_fst.comp hs; have hc0 := continuous_snd.comp hs
  have hf := continuous_affine_gate_comp P.wF P.uF P.bF Real.sigmoid continuous_sigmoid hh hx
  have hi := continuous_affine_gate_comp P.wI P.uI P.bI Real.sigmoid continuous_sigmoid hh hx
  have ho := continuous_affine_gate_comp P.wO P.uO P.bO Real.sigmoid continuous_sigmoid hh hx
  have hc := continuous_affine_gate_comp P.wC P.uC P.bC Real.tanh Real.continuous_tanh hh hx
  have hcNext := (continuous_hadamardMul_comp hf hc0).add (continuous_hadamardMul_comp hi hc)
  exact (continuous_hadamardMul_comp ho
    ((NeuralNetwork.continuous_multidimAct Real.continuous_tanh).comp hcNext)).prodMk hcNext

/-- Joint continuity of `lstmStep P` on `((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) × (Fin inDim → ℝ)`.
-/
theorem continuous_lstmStep_uncurry : Continuous
    (fun p : ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) × (Fin inDim → ℝ) ↦ lstmStep P p.1 p.2) :=
  continuous_lstmStep_comp P continuous_fst continuous_snd
/-- Continuity of the finite-horizon LSTM layer `lstmLayer P h0 c0`. -/
@[continuity, fun_prop] theorem continuous_lstmLayer {K : ℕ} (h0 c0 : Fin hidDim → ℝ) :
    Continuous (lstmLayer (K := K) P h0 c0) := by
  have hroll : ∀ m : ℕ, Continuous (fun x : Fin K → Fin inDim → ℝ ↦
      lstmRollout P h0 c0 (fun t ↦ if ht : t < K then x ⟨t, ht⟩ else 0) m) := by
    intro m; induction m with
    | zero => simp_rw [lstmRollout_zero]; exact continuous_const
    | succ m ih =>
      simp_rw [lstmRollout_succ]; exact continuous_lstmStep_comp P ih (continuous_padSeq m)
  exact continuous_pi fun k ↦ continuous_fst.comp (hroll (k.val + 1))

end LSTMOps
end LSTM

/-! ### Section 4: Encoder (ProbSparse Self-Attention, Linear Projection, and `MaxPool1d`) -/

section Encoder

section Attention
variable {L_Q L_K d_K d_V : ℕ}

/-- Scaled dot-product attention logits `((Q i) ⬝ᵥ (K j)) / √d_K`. -/
noncomputable def attentionScores (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ)
    (i : Fin L_Q) (j : Fin L_K) : ℝ := (∑ c : Fin d_K, Q i c * K j c) / Real.sqrt (d_K : ℝ)
lemma attentionScores_def (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ) :
    attentionScores Q K = fun i j ↦ (∑ c : Fin d_K, Q i c * K j c) / Real.sqrt (d_K : ℝ) := rfl
@[simp, grind =] lemma attentionScores_apply (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (i : Fin L_Q) (j : Fin L_K) :
    attentionScores Q K i j = (∑ c : Fin d_K, Q i c * K j c) / Real.sqrt (d_K : ℝ) := rfl

private lemma continuous_attentionScores_row_comp {α : Type*} [TopologicalSpace α]
    {fQ : α → Fin L_Q → Fin d_K → ℝ} {fK : α → Fin L_K → Fin d_K → ℝ}
    (hQ : Continuous fQ) (hK : Continuous fK) (i : Fin L_Q) :
    Continuous (fun a ↦ attentionScores (fQ a) (fK a) i) := by
  refine continuous_pi fun j ↦ ?_; simp_rw [attentionScores_apply]
  refine Continuous.div_const (continuous_finsetSum Finset.univ fun c _ ↦ ?_) _
  exact ((continuous_apply c).comp ((continuous_apply i).comp hQ)).mul
    ((continuous_apply c).comp ((continuous_apply j).comp hK))

private lemma continuous_maskedAttention_comp {α : Type*} [TopologicalSpace α]
    (mask : Fin L_Q → Finset (Fin L_K)) (hmask : ∀ i, (mask i).Nonempty)
    {fQ : α → Fin L_Q → Fin d_K → ℝ} {fK : α → Fin L_K → Fin d_K → ℝ}
    {fV : α → Fin L_K → Fin d_V → ℝ}
    (hQ : Continuous fQ) (hK : Continuous fK) (hV : Continuous fV) :
    Continuous (fun a i m ↦
      ∑ j ∈ mask i, (mask i).softmax (attentionScores (fQ a) (fK a) i) j * fV a j m) := by
  refine continuous_pi fun i ↦ continuous_pi fun m ↦ continuous_finsetSum (mask i) fun j _ ↦ ?_
  exact (continuous_softmax_apply (hmask i) (continuous_attentionScores_row_comp hQ hK i) j).mul
    ((continuous_apply m).comp ((continuous_apply j).comp hV))

/-- Standard scaled dot-product attention built via `Finset.softmax` over `Fin L_K`. -/
noncomputable def scaledDotProductAttention (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ) (i : Fin L_Q) (m : Fin d_V) : ℝ :=
  ∑ j : Fin L_K, Finset.univ.softmax (attentionScores Q K i) j * V j m
lemma scaledDotProductAttention_def (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ)
    (V : Fin L_K → Fin d_V → ℝ) : scaledDotProductAttention Q K V =
      fun i m ↦ ∑ j : Fin L_K, Finset.univ.softmax (attentionScores Q K i) j * V j m := rfl
@[simp, grind =] lemma scaledDotProductAttention_apply (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ) (i : Fin L_Q) (m : Fin d_V) :
    scaledDotProductAttention Q K V i m =
      ∑ j : Fin L_K, Finset.univ.softmax (attentionScores Q K i) j * V j m := rfl

/-- Simplex lower bound for `scaledDotProductAttention`. -/
theorem inf'_le_scaledDotProductAttention [Nonempty (Fin L_K)] (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ) (i : Fin L_Q) (m : Fin d_V) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V j m) ≤
      scaledDotProductAttention Q K V i m := by
  rw [scaledDotProductAttention_apply]
  exact inf'_le_simplex_sum Finset.univ_nonempty
    (Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _) (fun j ↦ V j m)
/-- Simplex upper bound for `scaledDotProductAttention`. -/
theorem scaledDotProductAttention_le_sup' [Nonempty (Fin L_K)] (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ) (i : Fin L_Q) (m : Fin d_V) :
    scaledDotProductAttention Q K V i m ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j m) := by
  rw [scaledDotProductAttention_apply]
  exact simplex_sum_le_sup' Finset.univ_nonempty
    (Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _) (fun j ↦ V j m)

private lemma continuous_scaledDotProductAttention_comp {α : Type*} [TopologicalSpace α]
    {fQ : α → Fin L_Q → Fin d_K → ℝ} {fK : α → Fin L_K → Fin d_K → ℝ}
    {fV : α → Fin L_K → Fin d_V → ℝ}
    (hQ : Continuous fQ) (hK : Continuous fK) (hV : Continuous fV) :
    Continuous (fun a ↦ scaledDotProductAttention (fQ a) (fK a) (fV a)) := by
  by_cases hne : Nonempty (Fin L_K)
  · simp_rw [scaledDotProductAttention_def]
    exact continuous_maskedAttention_comp (fun _ ↦ Finset.univ)
      (fun _ ↦ Finset.univ_nonempty) hQ hK hV
  · have : IsEmpty (Fin L_K) := not_nonempty_iff.mp hne
    have hzero : (fun a ↦ scaledDotProductAttention (fQ a) (fK a) (fV a)) = 0 := by
      ext a i m; simp [scaledDotProductAttention_apply]
    rw [hzero]; exact continuous_const
/-- Joint continuity of `scaledDotProductAttention` in `(Q, K, V)`. -/
theorem continuous_scaledDotProductAttention : Continuous
    (fun p : (Fin L_Q → Fin d_K → ℝ) × (Fin L_K → Fin d_K → ℝ) × (Fin L_K → Fin d_V → ℝ) ↦
      scaledDotProductAttention p.1 p.2.1 p.2.2) :=
  continuous_scaledDotProductAttention_comp continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)

/-- ProbSparse score `M(q_i, K) = max_j s_{i,j} - (1 / L_K) ∑_j s_{i,j}`. -/
noncomputable def probSparseScore [Nonempty (Fin L_K)] (s : Fin L_Q → Fin L_K → ℝ)
    (i : Fin L_Q) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (s i) - NumericalAnalysis.meanGridValue (s i)
lemma probSparseScore_def [Nonempty (Fin L_K)] (s : Fin L_Q → Fin L_K → ℝ) (i : Fin L_Q) :
    probSparseScore s i =
      Finset.univ.sup' Finset.univ_nonempty (s i) - NumericalAnalysis.meanGridValue (s i) := rfl
/-- Nonnegativity of `probSparseScore` on nonempty key grids. -/
theorem probSparseScore_nonneg [Nonempty (Fin L_K)] (s : Fin L_Q → Fin L_K → ℝ) (i : Fin L_Q) :
    0 ≤ probSparseScore s i := sub_nonneg.mpr (NumericalAnalysis.meanGridValue_le_sup' (s i))

/-- `probSparseScore s i = 0` iff the score row `s i` is constant across all keys. -/
theorem probSparseScore_eq_zero_iff [Nonempty (Fin L_K)] (s : Fin L_Q → Fin L_K → ℝ)
    (i : Fin L_Q) : probSparseScore s i = 0 ↔ ∀ j₁ j₂ : Fin L_K, s i j₁ = s i j₂ := by
  refine ⟨fun h j₁ j₂ ↦ ?_, fun h ↦ ?_⟩
  · set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (s i)
    have hmean : NumericalAnalysis.meanGridValue (s i) = M := by
      rw [probSparseScore_def, sub_eq_zero] at h; exact h.symm
    have hdiff : NumericalAnalysis.meanGridValue (fun j ↦ M - s i j) = 0 := by
      change NumericalAnalysis.meanGridValue ((fun _ ↦ M) - s i) = 0
      rw [NumericalAnalysis.meanGridValue_sub, NumericalAnalysis.meanGridValue_const,
        hmean, sub_self]
    have hcard : (Fintype.card (Fin L_K) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin L_K)), 0 ≤ M - s i j := fun j _ ↦
      sub_nonneg.mpr (Finset.le_sup' (s i) (Finset.mem_univ j))
    rw [NumericalAnalysis.meanGridValue_def, div_eq_zero_iff, or_iff_left hcard,
      Finset.sum_eq_zero_iff_of_nonneg hnn] at hdiff
    have hj₁ : s i j₁ = M := by linarith [hdiff j₁ (Finset.mem_univ j₁)]
    have hj₂ : s i j₂ = M := by linarith [hdiff j₂ (Finset.mem_univ j₂)]
    exact hj₁.trans hj₂.symm
  · obtain ⟨j₀⟩ := ‹Nonempty (Fin L_K)›
    have hconst : s i = fun _ ↦ s i j₀ := funext fun j ↦ h j j₀
    rw [probSparseScore_def, hconst, Finset.sup'_const, NumericalAnalysis.meanGridValue_const,
      sub_self]

/-- Mean value vector `(1 / L_K) ∑_j V_j` assigned to inactive queries. -/
noncomputable def meanValue (V : Fin L_K → Fin d_V → ℝ) (m : Fin d_V) : ℝ :=
  NumericalAnalysis.meanGridValue (fun j ↦ V j m)
lemma meanValue_def (V : Fin L_K → Fin d_V → ℝ) :
    meanValue V = fun m ↦ NumericalAnalysis.meanGridValue (fun j ↦ V j m) := rfl
@[simp, grind =] lemma meanValue_apply (V : Fin L_K → Fin d_V → ℝ) (m : Fin d_V) :
    meanValue V m = NumericalAnalysis.meanGridValue (fun j ↦ V j m) := rfl
/-- Lower bound on `meanValue` by key minimum. -/
theorem inf'_le_meanValue [Nonempty (Fin L_K)] (V : Fin L_K → Fin d_V → ℝ) (m : Fin d_V) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V j m) ≤ meanValue V m :=
  NumericalAnalysis.inf'_le_meanGridValue (fun j ↦ V j m)
/-- Upper bound on `meanValue` by key maximum. -/
theorem meanValue_le_sup' [Nonempty (Fin L_K)] (V : Fin L_K → Fin d_V → ℝ) (m : Fin d_V) :
    meanValue V m ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j m) :=
  NumericalAnalysis.meanGridValue_le_sup' (fun j ↦ V j m)

private lemma continuous_meanValue_comp {α : Type*} [TopologicalSpace α]
    {fV : α → Fin L_K → Fin d_V → ℝ} (hV : Continuous fV) :
    Continuous (fun a ↦ meanValue (fV a)) := by
  refine continuous_pi fun m ↦ ?_; simp_rw [meanValue_apply, NumericalAnalysis.meanGridValue_def]
  exact (continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_apply m).comp ((continuous_apply j).comp hV)).div_const _
/-- Continuity of `meanValue`. -/
@[continuity, fun_prop] theorem continuous_meanValue :
    Continuous (meanValue (L_K := L_K) (d_V := d_V)) := continuous_meanValue_comp continuous_id

/-- Threshold active-query indicator: `true` iff `τ ≤ probSparseScore (attentionScores Q K) i`. -/
noncomputable def probSparseThresholdMask [Nonempty (Fin L_K)] (τ : ℝ)
    (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ) (i : Fin L_Q) : Bool := by
  classical exact decide (τ ≤ probSparseScore (attentionScores Q K) i)
/-- Constant score rows are marked inactive (`false`) under any strictly positive threshold. -/
theorem probSparseThresholdMask_eq_false_of_const [Nonempty (Fin L_K)] {τ : ℝ} (hτ : 0 < τ)
    (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ) (i : Fin L_Q)
    (hconst : ∀ j₁ j₂ : Fin L_K, attentionScores Q K i j₁ = attentionScores Q K i j₂) :
    probSparseThresholdMask τ Q K i = false := by
  classical rw [probSparseThresholdMask]
  simp [(probSparseScore_eq_zero_iff (attentionScores Q K) i).mpr hconst, not_le.mpr hτ]

/-- ProbSparse self-attention: active queries receive `scaledDotProductAttention` and inactive
queries receive `meanValue V`. -/
noncomputable def probSparseSelfAttention (active : Fin L_Q → Bool) (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ) (i : Fin L_Q) : Fin d_V → ℝ :=
  if active i then scaledDotProductAttention Q K V i else meanValue V
lemma probSparseSelfAttention_def (active : Fin L_Q → Bool) (Q : Fin L_Q → Fin d_K → ℝ)
    (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ) : probSparseSelfAttention active Q K V =
      fun i ↦ if active i then scaledDotProductAttention Q K V i else meanValue V := rfl
@[simp, grind =] lemma probSparseSelfAttention_apply (active : Fin L_Q → Bool)
    (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ)
    (i : Fin L_Q) : probSparseSelfAttention active Q K V i =
      if active i then scaledDotProductAttention Q K V i else meanValue V := rfl
/-- Simplex value-range containment for `probSparseSelfAttention`. -/
theorem probSparseSelfAttention_mem_Icc [Nonempty (Fin L_K)] (active : Fin L_Q → Bool)
    (Q : Fin L_Q → Fin d_K → ℝ) (K : Fin L_K → Fin d_K → ℝ) (V : Fin L_K → Fin d_V → ℝ)
    (i : Fin L_Q) (m : Fin d_V) : probSparseSelfAttention active Q K V i m ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ V j m))
        (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ V j m)) := by
  rw [probSparseSelfAttention_apply]
  by_cases hi : active i = true
  · simp only [hi, ↓reduceIte]
    exact ⟨inf'_le_scaledDotProductAttention Q K V i m, scaledDotProductAttention_le_sup' Q K V i m⟩
  · have hfalse := Bool.eq_false_iff.mpr hi; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact ⟨inf'_le_meanValue V m, meanValue_le_sup' V m⟩

private lemma continuous_probSparseSelfAttention_comp {α : Type*} [TopologicalSpace α]
    (active : Fin L_Q → Bool) {fQ : α → Fin L_Q → Fin d_K → ℝ} {fK : α → Fin L_K → Fin d_K → ℝ}
    {fV : α → Fin L_K → Fin d_V → ℝ}
    (hQ : Continuous fQ) (hK : Continuous fK) (hV : Continuous fV) :
    Continuous (fun a ↦ probSparseSelfAttention active (fQ a) (fK a) (fV a)) := by
  refine continuous_pi fun i ↦ ?_; simp_rw [probSparseSelfAttention_apply]
  by_cases hi : active i = true
  · simp only [hi, ↓reduceIte]
    exact (continuous_apply i).comp (continuous_scaledDotProductAttention_comp hQ hK hV)
  · have hfalse := Bool.eq_false_iff.mpr hi; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact continuous_meanValue_comp hV
/-- Joint continuity of `probSparseSelfAttention active` in `(Q, K, V)`. -/
theorem continuous_probSparseSelfAttention (active : Fin L_Q → Bool) : Continuous
    (fun p : (Fin L_Q → Fin d_K → ℝ) × (Fin L_K → Fin d_K → ℝ) × (Fin L_K → Fin d_V → ℝ) ↦
      probSparseSelfAttention active p.1 p.2.1 p.2.2) :=
  continuous_probSparseSelfAttention_comp active continuous_fst
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
end Attention

/-- Time-stepwise linear projection of `Fin K → Fin d₁ → ℝ` via `NeuralNetwork.AffineLayer`. -/
def seqLinearProj {K d₁ d₂ : ℕ} (L : NeuralNetwork.AffineLayer d₁ d₂)
    (x : Fin K → Fin d₁ → ℝ) : Fin K → Fin d₂ → ℝ := fun k ↦ L.eval (x k)
lemma seqLinearProj_def {K d₁ d₂ : ℕ} (L : NeuralNetwork.AffineLayer d₁ d₂)
    (x : Fin K → Fin d₁ → ℝ) : seqLinearProj L x = fun k ↦ L.eval (x k) := rfl
@[simp, grind =] lemma seqLinearProj_apply {K d₁ d₂ : ℕ} (L : NeuralNetwork.AffineLayer d₁ d₂)
    (x : Fin K → Fin d₁ → ℝ) (k : Fin K) : seqLinearProj L x k = L.eval (x k) := rfl
/-- Continuity of `seqLinearProj L`. -/
@[continuity, fun_prop] theorem continuous_seqLinearProj {K d₁ d₂ : ℕ}
    (L : NeuralNetwork.AffineLayer d₁ d₂) : Continuous (seqLinearProj (K := K) L) :=
  continuous_pi fun k ↦ L.continuous_eval.comp (continuous_apply k)

section MaxPool
variable {L_in L_out stride kernel d : ℕ}
/-- Index window `[o * stride, o * stride + kernel)` inside `Fin L_in` for `MaxPool1d`. -/
def poolWindow (L_in stride kernel o : ℕ) : Finset (Fin L_in) :=
  Finset.univ.filter fun j : Fin L_in ↦ o * stride ≤ j.val ∧ j.val < o * stride + kernel
lemma mem_poolWindow_iff {o : ℕ} {j : Fin L_in} :
    j ∈ poolWindow L_in stride kernel o ↔ o * stride ≤ j.val ∧ j.val < o * stride + kernel := by
  simp [poolWindow]
/-- Nonemptiness of `poolWindow` when `0 < kernel` and `o * stride < L_in`. -/
theorem poolWindow_nonempty {o : ℕ} (hk : 0 < kernel) (ho : o * stride < L_in) :
    (poolWindow L_in stride kernel o).Nonempty :=
  ⟨⟨o * stride, ho⟩, mem_poolWindow_iff.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hk⟩⟩

/-- 1D temporal max pooling `MaxPool1d` via `Finset.sup'` over stride windows. -/
noncomputable def maxPool1d (L_out stride kernel : ℕ) (x : Fin L_in → Fin d → ℝ)
    (o : Fin L_out) (c : Fin d) : ℝ :=
  let w := poolWindow L_in stride kernel o.val
  if hw : w.Nonempty then w.sup' hw (fun j ↦ x j c) else 0
lemma maxPool1d_def (L_out stride kernel : ℕ) (x : Fin L_in → Fin d → ℝ)
    (o : Fin L_out) (c : Fin d) : maxPool1d L_out stride kernel x o c =
      let w := poolWindow L_in stride kernel o.val
      if hw : w.Nonempty then w.sup' hw (fun j ↦ x j c) else 0 := rfl
lemma maxPool1d_apply_of_nonempty (L_out stride kernel : ℕ) (x : Fin L_in → Fin d → ℝ)
    (o : Fin L_out) (c : Fin d) (hw : (poolWindow L_in stride kernel o.val).Nonempty) :
    maxPool1d L_out stride kernel x o c =
      (poolWindow L_in stride kernel o.val).sup' hw (fun j ↦ x j c) := by
  simp [maxPool1d_def, hw]
lemma le_maxPool1d (x : Fin L_in → Fin d → ℝ) {o : Fin L_out} {j : Fin L_in}
    (hj : j ∈ poolWindow L_in stride kernel o.val) (c : Fin d) :
    x j c ≤ maxPool1d L_out stride kernel x o c := by
  have hw : (poolWindow L_in stride kernel o.val).Nonempty := ⟨j, hj⟩
  rw [maxPool1d_apply_of_nonempty L_out stride kernel x o c hw]
  exact Finset.le_sup' (fun m ↦ x m c) hj
lemma maxPool1d_le_iff (x : Fin L_in → Fin d → ℝ) {o : Fin L_out}
    (hw : (poolWindow L_in stride kernel o.val).Nonempty) (c : Fin d) (M : ℝ) :
    maxPool1d L_out stride kernel x o c ≤ M ↔
      ∀ j ∈ poolWindow L_in stride kernel o.val, x j c ≤ M := by
  rw [maxPool1d_apply_of_nonempty L_out stride kernel x o c hw, Finset.sup'_le_iff]
/-- Global sequence minimum lower bound for `maxPool1d`. -/
theorem inf'_le_maxPool1d [Nonempty (Fin L_in)] (x : Fin L_in → Fin d → ℝ) {o : Fin L_out}
    (hw : (poolWindow L_in stride kernel o.val).Nonempty) (c : Fin d) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j c) ≤
      maxPool1d L_out stride kernel x o c := by
  obtain ⟨j₀, hj₀⟩ := hw
  exact (Finset.inf'_le (fun j ↦ x j c) (Finset.mem_univ j₀)).trans (le_maxPool1d x hj₀ c)
/-- Global sequence maximum upper bound for `maxPool1d`. -/
theorem maxPool1d_le_sup' [Nonempty (Fin L_in)] (x : Fin L_in → Fin d → ℝ) {o : Fin L_out}
    (hw : (poolWindow L_in stride kernel o.val).Nonempty) (c : Fin d) :
    maxPool1d L_out stride kernel x o c ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ x j c) :=
  (maxPool1d_le_iff x hw c _).mpr fun j _ ↦ Finset.le_sup' (fun m ↦ x m c) (Finset.mem_univ j)
/-- Monotonicity of `maxPool1d`. -/
theorem maxPool1d_mono {x y : Fin L_in → Fin d → ℝ} (hxy : ∀ j c, x j c ≤ y j c)
    (o : Fin L_out) (c : Fin d) :
    maxPool1d L_out stride kernel x o c ≤ maxPool1d L_out stride kernel y o c := by
  by_cases hw : (poolWindow L_in stride kernel o.val).Nonempty
  · rw [maxPool1d_apply_of_nonempty L_out stride kernel x o c hw,
      maxPool1d_apply_of_nonempty L_out stride kernel y o c hw]
    exact Finset.sup'_le hw _ fun j hj ↦ (hxy j c).trans (Finset.le_sup' (fun m ↦ y m c) hj)
  · simp [maxPool1d_def, hw]
/-- Continuity of `maxPool1d`. -/
@[continuity, fun_prop] theorem continuous_maxPool1d :
    Continuous (maxPool1d (L_in := L_in) (d := d) L_out stride kernel) := by
  refine continuous_pi fun o ↦ continuous_pi fun c ↦ ?_
  by_cases hw : (poolWindow L_in stride kernel o.val).Nonempty
  · have heq : (fun x : Fin L_in → Fin d → ℝ ↦ maxPool1d L_out stride kernel x o c) =
        fun x ↦ (poolWindow L_in stride kernel o.val).sup' hw (fun j ↦ x j c) :=
      funext fun x ↦ maxPool1d_apply_of_nonempty L_out stride kernel x o c hw
    rw [heq]
    exact continuous_finset_sup' hw fun j _ ↦ (continuous_apply c).comp (continuous_apply j)
  · have heq : (fun x : Fin L_in → Fin d → ℝ ↦ maxPool1d L_out stride kernel x o c) = 0 :=
      funext fun x ↦ by simp [maxPool1d_def, hw]
    rw [heq]; exact continuous_const

end MaxPool

/-- Parameters of the Encoder (`ProbSparse Self-Attention`, `Concat`, `Linear`, `MaxPool1d`). -/
@[ext] structure EncoderParams (K L_enc dModel nHeads dKey dVal : ℕ) where
  /-- Per-head query projections. -/ qProj : Fin nHeads → NeuralNetwork.AffineLayer dModel dKey
  /-- Per-head key projections. -/ kProj : Fin nHeads → NeuralNetwork.AffineLayer dModel dKey
  /-- Per-head value projections. -/ vProj : Fin nHeads → NeuralNetwork.AffineLayer dModel dVal
  /-- Output projection after multi-head concatenation. -/
  outProj : NeuralNetwork.AffineLayer (nHeads * dVal) dModel
  /-- Pooling stride in `MaxPool1d`. -/ poolStride : ℕ
  /-- Pooling kernel width in `MaxPool1d`. -/ poolKernel : ℕ
  /-- ProbSparse query-sparsity threshold `τ`. -/ sparsityThreshold : ℝ

/-- Encoder pass with explicit per-head active query mask `active`. -/
noncomputable def encoderWithMask {K L_enc dModel nHeads dKey dVal : ℕ}
    (E : EncoderParams K L_enc dModel nHeads dKey dVal)
    (active : Fin nHeads → Fin K → Bool) (x : Fin K → Fin dModel → ℝ) :
    Fin L_enc → Fin dModel → ℝ :=
  let headOut : Fin nHeads → Fin K → Fin dVal → ℝ := fun h ↦
    probSparseSelfAttention (active h)
      (seqLinearProj (E.qProj h) x) (seqLinearProj (E.kProj h) x) (seqLinearProj (E.vProj h) x)
  maxPool1d L_enc E.poolStride E.poolKernel
    (fun k ↦ E.outProj.eval (NeuralNetwork.concatVec (fun h ↦ headOut h k)))

/-- Full threshold-based Encoder layer using `probSparseThresholdMask E.sparsityThreshold`. -/
noncomputable def encoderLayer {K L_enc dModel nHeads dKey dVal : ℕ} [Nonempty (Fin K)]
    (E : EncoderParams K L_enc dModel nHeads dKey dVal) (x : Fin K → Fin dModel → ℝ) :
    Fin L_enc → Fin dModel → ℝ :=
  encoderWithMask E (fun h ↦ probSparseThresholdMask E.sparsityThreshold
    (seqLinearProj (E.qProj h) x) (seqLinearProj (E.kProj h) x)) x

private lemma continuous_encoderWithMask_comp {α : Type*} [TopologicalSpace α]
    {K L_enc dModel nHeads dKey dVal : ℕ} (E : EncoderParams K L_enc dModel nHeads dKey dVal)
    (active : Fin nHeads → Fin K → Bool) {fx : α → Fin K → Fin dModel → ℝ} (hx : Continuous fx) :
    Continuous (fun a ↦ encoderWithMask E active (fx a)) := by
  have hHead : ∀ h : Fin nHeads, Continuous (fun a ↦ probSparseSelfAttention (active h)
      (seqLinearProj (E.qProj h) (fx a)) (seqLinearProj (E.kProj h) (fx a))
      (seqLinearProj (E.vProj h) (fx a))) := fun h ↦
    continuous_probSparseSelfAttention_comp (active h)
      ((continuous_seqLinearProj (E.qProj h)).comp hx)
      ((continuous_seqLinearProj (E.kProj h)).comp hx)
      ((continuous_seqLinearProj (E.vProj h)).comp hx)
  have hProj : Continuous (fun a k ↦ E.outProj.eval (NeuralNetwork.concatVec (fun h ↦
      probSparseSelfAttention (active h) (seqLinearProj (E.qProj h) (fx a))
        (seqLinearProj (E.kProj h) (fx a)) (seqLinearProj (E.vProj h) (fx a)) k))) :=
    continuous_pi fun k ↦ E.outProj.continuous_eval.comp
      (continuous_concatVec_comp (continuous_pi fun h ↦ (continuous_apply k).comp (hHead h)))
  exact (continuous_maxPool1d (L_out := L_enc) (stride := E.poolStride)
    (kernel := E.poolKernel)).comp hProj

/-- Continuity of `encoderWithMask E active` for any fixed active query mask `active`. -/
@[continuity, fun_prop] theorem continuous_encoderWithMask {K L_enc dModel nHeads dKey dVal : ℕ}
    (E : EncoderParams K L_enc dModel nHeads dKey dVal) (active : Fin nHeads → Fin K → Bool) :
    Continuous (encoderWithMask E active) := continuous_encoderWithMask_comp E active continuous_id
end Encoder

/-! ### Section 5: Temporal Fusion Decoder (`TFD`), Full `GRU-EN-TFD`, and RMSE -/

section TemporalFusionDecoder
section TFDBlocks
variable {L dModel statDim dOut d_K d_V : ℕ}
/-- Static enrichment layer fusing `h` with static context `s` via
`Real.tanh (L_t.eval (h k) + L_s.eval s)`. -/
noncomputable def staticEnrichment (L_t : NeuralNetwork.AffineLayer dModel dOut)
    (L_s : NeuralNetwork.AffineLayer statDim dOut) (h : Fin L → Fin dModel → ℝ)
    (s : Fin statDim → ℝ) (k : Fin L) : Fin dOut → ℝ :=
  NeuralNetwork.multidimAct Real.tanh (L_t.eval (h k) + L_s.eval s)
lemma staticEnrichment_def (L_t : NeuralNetwork.AffineLayer dModel dOut)
    (L_s : NeuralNetwork.AffineLayer statDim dOut) (h : Fin L → Fin dModel → ℝ)
    (s : Fin statDim → ℝ) : staticEnrichment L_t L_s h s =
      fun k ↦ NeuralNetwork.multidimAct Real.tanh (L_t.eval (h k) + L_s.eval s) := rfl
@[simp, grind =] lemma staticEnrichment_apply (L_t : NeuralNetwork.AffineLayer dModel dOut)
    (L_s : NeuralNetwork.AffineLayer statDim dOut) (h : Fin L → Fin dModel → ℝ)
    (s : Fin statDim → ℝ) (k : Fin L) (c : Fin dOut) :
    staticEnrichment L_t L_s h s k c = Real.tanh ((L_t.eval (h k) + L_s.eval s) c) := rfl
/-- Strict unit-cube bound for `staticEnrichment`. -/
theorem abs_staticEnrichment_lt_one (L_t : NeuralNetwork.AffineLayer dModel dOut)
    (L_s : NeuralNetwork.AffineLayer statDim dOut) (h : Fin L → Fin dModel → ℝ)
    (s : Fin statDim → ℝ) (k : Fin L) (c : Fin dOut) :
    |staticEnrichment L_t L_s h s k c| < 1 := Real.abs_tanh_lt_one _

private lemma continuous_staticEnrichment_comp {α : Type*} [TopologicalSpace α]
    (L_t : NeuralNetwork.AffineLayer dModel dOut) (L_s : NeuralNetwork.AffineLayer statDim dOut)
    {fh : α → Fin L → Fin dModel → ℝ} {fs : α → Fin statDim → ℝ}
    (hh : Continuous fh) (hs : Continuous fs) :
    Continuous (fun a ↦ staticEnrichment L_t L_s (fh a) (fs a)) :=
  continuous_pi fun k ↦ (NeuralNetwork.continuous_multidimAct Real.continuous_tanh).comp
    ((L_t.continuous_eval.comp ((continuous_apply k).comp hh)).add (L_s.continuous_eval.comp hs))
/-- Joint continuity of `staticEnrichment L_t L_s` in `(h, s)`. -/
theorem continuous_staticEnrichment (L_t : NeuralNetwork.AffineLayer dModel dOut)
    (L_s : NeuralNetwork.AffineLayer statDim dOut) : Continuous
      (fun p : (Fin L → Fin dModel → ℝ) × (Fin statDim → ℝ) ↦ staticEnrichment L_t L_s p.1 p.2) :=
  continuous_staticEnrichment_comp L_t L_s continuous_fst continuous_snd

/-- Causal key mask `Finset.univ.filter (· ≤ i)` restricting attention at step `i` to `j ≤ i`. -/
def causalMask (i : Fin L) : Finset (Fin L) := Finset.univ.filter (fun j ↦ j ≤ i)
@[simp, grind =] lemma mem_causalMask_iff {i j : Fin L} : j ∈ causalMask i ↔ j ≤ i := by
  simp [causalMask]
lemma self_mem_causalMask (i : Fin L) : i ∈ causalMask i := mem_causalMask_iff.mpr le_rfl
lemma causalMask_nonempty (i : Fin L) : (causalMask i).Nonempty := ⟨i, self_mem_causalMask i⟩

/-- Causal temporal self-attention restricted to `j ≤ i` via `Finset.softmax`. -/
noncomputable def temporalSelfAttention (Q : Fin L → Fin d_K → ℝ) (K : Fin L → Fin d_K → ℝ)
    (V : Fin L → Fin d_V → ℝ) (i : Fin L) (m : Fin d_V) : ℝ :=
  ∑ j ∈ causalMask i, (causalMask i).softmax (attentionScores Q K i) j * V j m
lemma temporalSelfAttention_def (Q : Fin L → Fin d_K → ℝ) (K : Fin L → Fin d_K → ℝ)
    (V : Fin L → Fin d_V → ℝ) : temporalSelfAttention Q K V =
      fun i m ↦ ∑ j ∈ causalMask i, (causalMask i).softmax (attentionScores Q K i) j * V j m := rfl
@[simp, grind =] lemma temporalSelfAttention_apply (Q : Fin L → Fin d_K → ℝ)
    (K : Fin L → Fin d_K → ℝ) (V : Fin L → Fin d_V → ℝ) (i : Fin L) (m : Fin d_V) :
    temporalSelfAttention Q K V i m =
      ∑ j ∈ causalMask i, (causalMask i).softmax (attentionScores Q K i) j * V j m := rfl
/-- Initial-step evaluation: `temporalSelfAttention Q K V 0 = V 0`. -/
theorem temporalSelfAttention_zero (hL : 0 < L) (Q : Fin L → Fin d_K → ℝ)
    (K : Fin L → Fin d_K → ℝ) (V : Fin L → Fin d_V → ℝ) :
    temporalSelfAttention Q K V ⟨0, hL⟩ = V ⟨0, hL⟩ := by
  have hmask : causalMask ⟨0, hL⟩ = {⟨0, hL⟩} := by ext j; simp [Fin.le_def, Fin.ext_iff]
  ext m; rw [temporalSelfAttention_apply, hmask, Finset.sum_singleton,
    Finset.softmax_singleton_self, one_mul]
/-- Strict causality of `temporalSelfAttention`: step `i` depends only on `Q i` and `(K j, V j)`
for `j ≤ i`. -/
theorem temporalSelfAttention_congr_causal {Q₁ Q₂ : Fin L → Fin d_K → ℝ}
    {K₁ K₂ : Fin L → Fin d_K → ℝ} {V₁ V₂ : Fin L → Fin d_V → ℝ} {i : Fin L}
    (hQ : Q₁ i = Q₂ i) (hKV : ∀ j ≤ i, K₁ j = K₂ j ∧ V₁ j = V₂ j) :
    temporalSelfAttention Q₁ K₁ V₁ i = temporalSelfAttention Q₂ K₂ V₂ i := by
  ext m; rw [temporalSelfAttention_apply, temporalSelfAttention_apply]
  have hs : ∀ j ∈ causalMask i, attentionScores Q₁ K₁ i j = attentionScores Q₂ K₂ i j := by
    intro j hj; simp only [attentionScores_apply, (hKV j (mem_causalMask_iff.mp hj)).1, hQ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hw : (causalMask i).softmax (attentionScores Q₁ K₁ i) j =
      (causalMask i).softmax (attentionScores Q₂ K₂ i) j := by
    simp only [Finset.softmax_apply]; rw [hs j hj]; congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hs l hl]
  rw [hw, (hKV j (mem_causalMask_iff.mp hj)).2]
/-- Simplex lower bound on `temporalSelfAttention` over causal keys `j ≤ i`. -/
theorem inf'_le_temporalSelfAttention (Q : Fin L → Fin d_K → ℝ) (K : Fin L → Fin d_K → ℝ)
    (V : Fin L → Fin d_V → ℝ) (i : Fin L) (m : Fin d_V) :
    (causalMask i).inf' (causalMask_nonempty i) (fun j ↦ V j m) ≤
      temporalSelfAttention Q K V i m := by
  rw [temporalSelfAttention_apply]
  exact inf'_le_simplex_sum (causalMask_nonempty i)
    (Finset.isSimplexWeightOn_softmax (causalMask_nonempty i) _) (fun j ↦ V j m)
/-- Simplex upper bound on `temporalSelfAttention` over causal keys `j ≤ i`. -/
theorem temporalSelfAttention_le_sup' (Q : Fin L → Fin d_K → ℝ) (K : Fin L → Fin d_K → ℝ)
    (V : Fin L → Fin d_V → ℝ) (i : Fin L) (m : Fin d_V) : temporalSelfAttention Q K V i m ≤
      (causalMask i).sup' (causalMask_nonempty i) (fun j ↦ V j m) := by
  rw [temporalSelfAttention_apply]
  exact simplex_sum_le_sup' (causalMask_nonempty i)
    (Finset.isSimplexWeightOn_softmax (causalMask_nonempty i) _) (fun j ↦ V j m)
/-- Joint continuity of `temporalSelfAttention` in `(Q, K, V)`. -/
theorem continuous_temporalSelfAttention : Continuous
    (fun p : (Fin L → Fin d_K → ℝ) × (Fin L → Fin d_K → ℝ) × (Fin L → Fin d_V → ℝ) ↦
      temporalSelfAttention p.1 p.2.1 p.2.2) := by
  simp_rw [temporalSelfAttention_def]
  exact continuous_maskedAttention_comp causalMask causalMask_nonempty continuous_fst
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
end TFDBlocks

/-- Two-layer ReLU position-wise FFN via `NeuralNetwork.AffineLayer` and `NeuralNetwork.relu`. -/
def positionWiseFFN {dModel dFF dOut : ℕ} (L₁ : NeuralNetwork.AffineLayer dModel dFF)
    (L₂ : NeuralNetwork.AffineLayer dFF dOut) (x : Fin dModel → ℝ) : Fin dOut → ℝ :=
  L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x))
lemma positionWiseFFN_def {dModel dFF dOut : ℕ} (L₁ : NeuralNetwork.AffineLayer dModel dFF)
    (L₂ : NeuralNetwork.AffineLayer dFF dOut) (x : Fin dModel → ℝ) : positionWiseFFN L₁ L₂ x =
      L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x)) := rfl
@[simp, grind =] lemma positionWiseFFN_apply {dModel dFF dOut : ℕ}
    (L₁ : NeuralNetwork.AffineLayer dModel dFF) (L₂ : NeuralNetwork.AffineLayer dFF dOut)
    (x : Fin dModel → ℝ) (i : Fin dOut) : positionWiseFFN L₁ L₂ x i =
      L₂.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (L₁.eval x)) i := rfl
/-- Exact agreement between `positionWiseFFN` and a 2-layer ReLU `NeuralNetwork.ANN`. -/
theorem positionWiseFFN_eq_annRealize {dModel dFF dOut : ℕ}
    (L₁ : NeuralNetwork.AffineLayer dModel dFF) (L₂ : NeuralNetwork.AffineLayer dFF dOut)
    (x : Fin dModel → ℝ) : positionWiseFFN L₁ L₂ x = (NeuralNetwork.ANN.mk dModel dOut
      (NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂))).realize
        NeuralNetwork.relu x := rfl
/-- Continuity of `positionWiseFFN L₁ L₂`. -/
@[continuity, fun_prop] theorem continuous_positionWiseFFN {dModel dFF dOut : ℕ}
    (L₁ : NeuralNetwork.AffineLayer dModel dFF) (L₂ : NeuralNetwork.AffineLayer dFF dOut) :
    Continuous (positionWiseFFN L₁ L₂) := L₂.continuous_eval.comp
  ((NeuralNetwork.continuous_multidimAct NeuralNetwork.continuous_relu).comp L₁.continuous_eval)

/-- Parameters of the Temporal Fusion Decoder (`TFD`). -/
@[ext] structure TFDParams (dModel statDim dKey dVal dFF : ℕ) where
  /-- Temporal enrichment layer. -/ enrichTemp : NeuralNetwork.AffineLayer dModel dModel
  /-- Static enrichment layer. -/ enrichStat : NeuralNetwork.AffineLayer statDim dModel
  /-- Causal attention query projection. -/ qProj : NeuralNetwork.AffineLayer dModel dKey
  /-- Causal attention key projection. -/ kProj : NeuralNetwork.AffineLayer dModel dKey
  /-- Causal attention value projection. -/ vProj : NeuralNetwork.AffineLayer dModel dVal
  /-- Causal attention output projection. -/ attnProj : NeuralNetwork.AffineLayer dVal dModel
  /-- First FFN affine layer. -/ ffnLayer₁ : NeuralNetwork.AffineLayer dModel dFF
  /-- Second FFN affine layer. -/ ffnLayer₂ : NeuralNetwork.AffineLayer dFF dModel

/-- Temporal Fusion Decoder (`TFD`) layer composing static enrichment, causal temporal
self-attention, and position-wise FFN. -/
noncomputable def tfdLayer {L_enc dModel statDim dKey dVal dFF : ℕ}
    (D : TFDParams dModel statDim dKey dVal dFF) (encOut : Fin L_enc → Fin dModel → ℝ)
    (s : Fin statDim → ℝ) : Fin L_enc → Fin dModel → ℝ :=
  let enriched := staticEnrichment D.enrichTemp D.enrichStat encOut s
  let attn := seqLinearProj D.attnProj (temporalSelfAttention (seqLinearProj D.qProj enriched)
    (seqLinearProj D.kProj enriched) (seqLinearProj D.vProj enriched))
  fun i ↦ positionWiseFFN D.ffnLayer₁ D.ffnLayer₂ (attn i)

private lemma continuous_tfdLayer_comp {α : Type*} [TopologicalSpace α]
    {L_enc dModel statDim dKey dVal dFF : ℕ} (D : TFDParams dModel statDim dKey dVal dFF)
    {fenc : α → Fin L_enc → Fin dModel → ℝ} {fs : α → Fin statDim → ℝ}
    (henc : Continuous fenc) (hs : Continuous fs) :
    Continuous (fun a ↦ tfdLayer D (fenc a) (fs a)) := by
  have henrich := continuous_staticEnrichment_comp D.enrichTemp D.enrichStat henc hs
  have hattn : Continuous (fun a ↦ seqLinearProj D.attnProj (temporalSelfAttention
      (seqLinearProj D.qProj (staticEnrichment D.enrichTemp D.enrichStat (fenc a) (fs a)))
      (seqLinearProj D.kProj (staticEnrichment D.enrichTemp D.enrichStat (fenc a) (fs a)))
      (seqLinearProj D.vProj (staticEnrichment D.enrichTemp D.enrichStat (fenc a) (fs a))))) := by
    refine (continuous_seqLinearProj D.attnProj).comp ?_
    simp_rw [temporalSelfAttention_def]
    exact continuous_maskedAttention_comp causalMask causalMask_nonempty
      ((continuous_seqLinearProj D.qProj).comp henrich)
      ((continuous_seqLinearProj D.kProj).comp henrich)
      ((continuous_seqLinearProj D.vProj).comp henrich)
  exact continuous_pi fun i ↦
    (continuous_positionWiseFFN D.ffnLayer₁ D.ffnLayer₂).comp ((continuous_apply i).comp hattn)
/-- Joint continuity of `tfdLayer D` in `(encOut, s)`. -/
theorem continuous_tfdLayer {L_enc dModel statDim dKey dVal dFF : ℕ}
    (D : TFDParams dModel statDim dKey dVal dFF) : Continuous
      (fun p : (Fin L_enc → Fin dModel → ℝ) × (Fin statDim → ℝ) ↦ tfdLayer D p.1 p.2) :=
  continuous_tfdLayer_comp D continuous_fst continuous_snd

/-- Complete bundled parameters of the `GRU-EN-TFD` forecasting network. -/
@[ext] structure GruEnTfdParams
    (K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim : ℕ) where
  /-- Input Min-Max lower bounds. -/ inLo : Fin inDim → ℝ
  /-- Input Min-Max upper bounds. -/ inHi : Fin inDim → ℝ
  /-- GRU layer parameters. -/ gru : GRUParams inDim gruHidDim
  /-- Initial GRU hidden state `h₀`. -/ gruInit : Fin gruHidDim → ℝ
  /-- Linear projection from GRU to Encoder. -/
  gruProj : NeuralNetwork.AffineLayer gruHidDim dModel
  /-- Encoder parameters. -/ encoder : EncoderParams K L_enc dModel nHeads dKey dVal
  /-- Temporal Fusion Decoder parameters. -/ decoder : TFDParams dModel statDim dKey dVal dFF
  /-- Final dense output projection. -/
  denseOut : NeuralNetwork.AffineLayer (L_enc * dModel) (H * outDim)
  /-- Output Min-Max lower bounds. -/ outLo : Fin outDim → ℝ
  /-- Output Min-Max upper bounds. -/ outHi : Fin outDim → ℝ

/-- Complete `GRU-EN-TFD` forecasting pipeline with a fixed per-head active mask `active`:
`MinMaxNormalize` → `GRU` → `Linear` → `Encoder` → `TFD` → `Dense` → `MinMaxDenormalize`. -/
noncomputable def gruEnTfdForecastWithMask
    {K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim : ℕ}
    (P : GruEnTfdParams K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim)
    (active : Fin nHeads → Fin K → Bool) (x : Fin K → Fin inDim → ℝ)
    (s : Fin statDim → ℝ) : Fin H → Fin outDim → ℝ :=
  let lin := seqLinearProj P.gruProj (gruLayer P.gru P.gruInit (minMaxNormalizeVec P.inLo P.inHi x))
  let dec := tfdLayer P.decoder (encoderWithMask P.encoder active lin) s
  minMaxDenormalizeVec P.outLo P.outHi
    (NeuralNetwork.blockVec (n := H) (m := outDim) (P.denseOut.eval (NeuralNetwork.concatVec dec)))

/-- Complete `GRU-EN-TFD` forecasting operator with threshold-based ProbSparse query selection. -/
noncomputable def gruEnTfdForecast
    {K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim : ℕ} [Nonempty (Fin K)]
    (P : GruEnTfdParams K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim)
    (x : Fin K → Fin inDim → ℝ) (s : Fin statDim → ℝ) : Fin H → Fin outDim → ℝ :=
  let lin := seqLinearProj P.gruProj (gruLayer P.gru P.gruInit (minMaxNormalizeVec P.inLo P.inHi x))
  gruEnTfdForecastWithMask P (fun h ↦ probSparseThresholdMask P.encoder.sparsityThreshold
    (seqLinearProj (P.encoder.qProj h) lin) (seqLinearProj (P.encoder.kProj h) lin)) x s

/-- Joint continuity of `gruEnTfdForecastWithMask P active` in `(x, s)`. -/
theorem continuous_gruEnTfdForecastWithMask
    {K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim : ℕ}
    (P : GruEnTfdParams K H inDim gruHidDim dModel nHeads dKey dVal L_enc statDim dFF outDim)
    (active : Fin nHeads → Fin K → Bool) :
    Continuous (fun p : (Fin K → Fin inDim → ℝ) × (Fin statDim → ℝ) ↦
      gruEnTfdForecastWithMask P active p.1 p.2) := by
  have hlin : Continuous (fun p : (Fin K → Fin inDim → ℝ) × (Fin statDim → ℝ) ↦
      seqLinearProj P.gruProj (gruLayer P.gru P.gruInit (minMaxNormalizeVec P.inLo P.inHi p.1))) :=
    (continuous_seqLinearProj P.gruProj).comp ((continuous_gruLayer P.gru P.gruInit).comp
      ((continuous_minMaxNormalizeVec P.inLo P.inHi).comp continuous_fst))
  have henc := continuous_encoderWithMask_comp P.encoder active hlin
  have hdec := continuous_tfdLayer_comp P.decoder henc continuous_snd
  exact (continuous_minMaxDenormalizeVec P.outLo P.outHi).comp
    (continuous_blockVec_comp (P.denseOut.continuous_eval.comp (continuous_concatVec_comp hdec)))

section RMSE
variable {H outDim : ℕ}
/-- Forecasting Root Mean Square Error (RMSE) via `NumericalAnalysis.rootMeanSquareError`. -/
noncomputable def forecastRMSE (yPred yTrue : Fin H → Fin outDim → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError (Function.uncurry yPred) (Function.uncurry yTrue)
lemma forecastRMSE_def (yPred yTrue : Fin H → Fin outDim → ℝ) : forecastRMSE yPred yTrue =
    NumericalAnalysis.rootMeanSquareError (Function.uncurry yPred) (Function.uncurry yTrue) := rfl
/-- Agreement between `forecastRMSE` and `NeuralNetwork.overallRootMeanSquareError`. -/
theorem forecastRMSE_eq_overallRMSE (yPred yTrue : Fin H → Fin outDim → ℝ) :
    forecastRMSE yPred yTrue = NeuralNetwork.overallRootMeanSquareError yPred yTrue :=
  (NeuralNetwork.overallRootMeanSquareError_def yPred yTrue).symm
/-- Nonnegativity of `forecastRMSE`. -/
theorem forecastRMSE_nonneg (yPred yTrue : Fin H → Fin outDim → ℝ) :
    0 ≤ forecastRMSE yPred yTrue := NumericalAnalysis.rootMeanSquareError_nonneg _ _
/-- Definiteness of `forecastRMSE`: zero error iff predictions match ground truth identically. -/
theorem forecastRMSE_eq_zero_iff (yPred yTrue : Fin H → Fin outDim → ℝ) :
    forecastRMSE yPred yTrue = 0 ↔ yPred = yTrue := by
  rw [forecastRMSE_eq_overallRMSE]; exact NeuralNetwork.overallRootMeanSquareError_eq_zero_iff _ _
/-- Double-sum square-root expansion of `forecastRMSE`. -/
theorem forecastRMSE_eq_sqrt (yPred yTrue : Fin H → Fin outDim → ℝ) :
    forecastRMSE yPred yTrue = Real.sqrt ((∑ t : Fin H, ∑ c : Fin outDim,
      (yPred t c - yTrue t c) ^ 2) / ((H : ℝ) * (outDim : ℝ))) := by
  rw [forecastRMSE_eq_overallRMSE, NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum]
  simp

/-- Affine RMSE scaling under Min-Max denormalization for a single target series (`outDim = 1`). -/
theorem forecastRMSE_minMaxDenormalizeVec_single (lo hi : Fin 1 → ℝ)
    (zPred zTrue : Fin H → Fin 1 → ℝ) :
    forecastRMSE (minMaxDenormalizeVec lo hi zPred) (minMaxDenormalizeVec lo hi zTrue) =
      |hi 0 - lo 0| * forecastRMSE zPred zTrue := by
  have heqPred : Function.uncurry (minMaxDenormalizeVec lo hi zPred) =
      fun idx : Fin H × Fin 1 ↦ (hi 0 - lo 0) * Function.uncurry zPred idx + lo 0 := by
    ext ⟨t, c⟩; obtain rfl : c = 0 := Subsingleton.elim c 0
    simp only [Function.uncurry_apply_pair, minMaxDenormalizeVec_apply, minMaxDenormalize_def]; ring
  have heqTrue : Function.uncurry (minMaxDenormalizeVec lo hi zTrue) =
      fun idx : Fin H × Fin 1 ↦ (hi 0 - lo 0) * Function.uncurry zTrue idx + lo 0 := by
    ext ⟨t, c⟩; obtain rfl : c = 0 := Subsingleton.elim c 0
    simp only [Function.uncurry_apply_pair, minMaxDenormalizeVec_apply, minMaxDenormalize_def]; ring
  rw [forecastRMSE_def, heqPred, heqTrue, NumericalAnalysis.rootMeanSquareError_affine,
    forecastRMSE_def]

end RMSE
end TemporalFusionDecoder

/-! ### Non-Vacuity & Concrete Evaluation Witnesses -/

section Witnesses

private def zeroAffine (m n : ℕ) : NeuralNetwork.AffineLayer m n where weight := 0; bias := 0
private def constBiasAffine (m n : ℕ) (b : Fin n → ℝ) : NeuralNetwork.AffineLayer m n where
  weight := 0; bias := b
private def oneAffine (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun _ _ ↦ 1; bias := 0
private def lstmWitnessParams : LSTMParams 1 1 where
  wF := 0; wI := 0; wO := 0; wC := Matrix.of fun _ _ ↦ 1
  uF := 0; uI := 0; uO := 0; uC := 0; bF := 0; bI := 0; bO := 0; bC := 0

/-- Concrete non-degenerate evaluation witness for the LSTM baseline layer. -/
theorem exists_lstmLayer_eval_witness :
    ∃ (P : LSTMParams 1 1) (h0 c0 : Fin 1 → ℝ) (x₁ x₂ : Fin 2 → Fin 1 → ℝ),
      lstmLayer P h0 c0 x₁ 0 0 = 0 ∧
      lstmLayer P h0 c0 x₂ 0 0 = (2 : ℝ)⁻¹ * Real.tanh ((2 : ℝ)⁻¹ * Real.tanh 1) ∧
      0 < lstmLayer P h0 c0 x₂ 0 0 ∧ lstmLayer P h0 c0 x₂ 0 0 < 1 ∧
      lstmLayer P h0 c0 x₁ 0 0 ≠ lstmLayer P h0 c0 x₂ 0 0 := by
  let x₁ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let x₂ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hx1 : lstmLayer lstmWitnessParams 0 0 x₁ 0 0 = 0 := by
    simp [lstmLayer_apply, lstmRollout_succ, lstmWitnessParams, Matrix.mulVec, dotProduct, x₁]
  have hx2 : lstmLayer lstmWitnessParams 0 0 x₂ 0 0 =
      (2 : ℝ)⁻¹ * Real.tanh ((2 : ℝ)⁻¹ * Real.tanh 1) := by
    simp [lstmLayer_apply, lstmRollout_succ, lstmWitnessParams, Matrix.mulVec, dotProduct, x₂]
  have hpos : 0 < lstmLayer lstmWitnessParams 0 0 x₂ 0 0 := by
    rw [hx2]
    have ht1 : 0 < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (zero_lt_one' ℝ)
    have ht2 : 0 < Real.tanh ((2 : ℝ)⁻¹ * Real.tanh 1) := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (mul_pos (by norm_num) ht1)
    exact mul_pos (by norm_num) ht2
  exact ⟨lstmWitnessParams, 0, 0, x₁, x₂, hx1, hx2, hpos,
    (abs_lt.mp (abs_lstmLayer_lt_one lstmWitnessParams 0 0 x₂ 0 0)).2, by rw [hx1]; exact hpos.ne⟩

private def gruEvalParams : GRUParams 1 1 where
  wZ := 0; wR := 0; wH := 0; uZ := 0; uR := 0; uH := 0; bZ := 0; bR := 0; bH := 0
private def encEvalParams : EncoderParams 4 2 1 1 1 1 where
  qProj _ := zeroAffine 1 1; kProj _ := zeroAffine 1 1
  vProj _ := ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩; outProj := ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
  poolStride := 2; poolKernel := 2; sparsityThreshold := 1
private def tfdEvalParams : TFDParams 1 1 1 1 1 where
  enrichTemp := zeroAffine 1 1; enrichStat := zeroAffine 1 1; qProj := zeroAffine 1 1
  kProj := zeroAffine 1 1; vProj := zeroAffine 1 1; attnProj := zeroAffine 1 1
  ffnLayer₁ := constBiasAffine 1 1 (fun _ ↦ 1); ffnLayer₂ := ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
private noncomputable def gruEnTfdEvalParams : GruEnTfdParams 4 2 1 1 1 1 1 1 2 1 1 1 where
  inLo := fun _ ↦ 0; inHi := fun _ ↦ 10; gru := gruEvalParams; gruInit := fun _ ↦ 1
  gruProj := ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩; encoder := encEvalParams; decoder := tfdEvalParams
  denseOut := ⟨Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 2,
    fun i ↦ if i.val = 0 then (2 : ℝ)⁻¹ else 1⟩
  outLo := fun _ ↦ 10; outHi := fun _ ↦ 20

private lemma gruEval_steps (z : Fin 4 → Fin 1 → ℝ) :
    gruLayer gruEvalParams (fun _ ↦ 1) z 0 0 = (2 : ℝ)⁻¹ ∧
    gruLayer gruEvalParams (fun _ ↦ 1) z 1 0 = (4 : ℝ)⁻¹ := by
  have hstep : ∀ h v : Fin 1 → ℝ, gruStep gruEvalParams h v 0 = (2 : ℝ)⁻¹ * h 0 := fun h v ↦ by
    simp [gruStep_apply, gruEvalParams]; norm_num
  have h0 : gruLayer gruEvalParams (fun _ ↦ 1) z 0 0 = (2 : ℝ)⁻¹ := by
    have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    rw [gruLayer_apply, hv0, gruRollout_succ, gruRollout_zero, hstep]; norm_num
  have h1 : gruLayer gruEvalParams (fun _ ↦ 1) z 1 0 = (4 : ℝ)⁻¹ := by
    have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    rw [gruLayer_apply, hv1, gruRollout_succ, hstep]
    rw [show gruRollout gruEvalParams (fun _ ↦ 1)
      (fun m ↦ if hm : m < 4 then z ⟨m, hm⟩ else 0) 1 0 = (2 : ℝ)⁻¹ from h0]
    norm_num
  exact ⟨h0, h1⟩

/-- Concrete exact rational evaluation witness for `gruLayer` and `gruEnTfdForecast`. -/
theorem exists_gruEnTfd_eval_witness :
    ∃ (P : GruEnTfdParams 4 2 1 1 1 1 1 1 2 1 1 1)
      (x : Fin 4 → Fin 1 → ℝ) (s : Fin 1 → ℝ),
      gruLayer P.gru P.gruInit (minMaxNormalizeVec P.inLo P.inHi x) 0 0 = (2 : ℝ)⁻¹ ∧
      gruLayer P.gru P.gruInit (minMaxNormalizeVec P.inLo P.inHi x) 1 0 = (4 : ℝ)⁻¹ ∧
      gruEnTfdForecast P x s 0 0 = 45 ∧ gruEnTfdForecast P x s 1 0 = 60 := by
  let x : Fin 4 → Fin 1 → ℝ := fun k _ ↦ (k.val : ℝ)
  let s : Fin 1 → ℝ := fun _ ↦ 1
  obtain ⟨h0, h1⟩ := gruEval_steps (minMaxNormalizeVec gruEnTfdEvalParams.inLo
    gruEnTfdEvalParams.inHi x)
  have htfd : ∀ enc : Fin 2 → Fin 1 → ℝ, tfdLayer tfdEvalParams enc s = fun _ _ ↦ (1 : ℝ) := by
    intro enc; ext i c; obtain rfl : c = 0 := Subsingleton.elim c 0
    have hen : staticEnrichment tfdEvalParams.enrichTemp tfdEvalParams.enrichStat enc s =
        fun _ _ ↦ 0 := by ext j d; simp [staticEnrichment_apply, tfdEvalParams, zeroAffine]
    have hattn : seqLinearProj tfdEvalParams.attnProj
        (temporalSelfAttention (seqLinearProj tfdEvalParams.qProj (fun _ _ ↦ (0 : ℝ)))
          (seqLinearProj tfdEvalParams.kProj (fun _ _ ↦ (0 : ℝ)))
          (seqLinearProj tfdEvalParams.vProj (fun _ _ ↦ (0 : ℝ)))) i = fun _ ↦ 0 := by
      ext d; simp [seqLinearProj_apply, tfdEvalParams, zeroAffine]
    dsimp only [tfdLayer]; rw [hen, hattn]
    simp [positionWiseFFN_apply, tfdEvalParams, constBiasAffine, NeuralNetwork.relu_def]
  have hcon : NeuralNetwork.concatVec (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) = fun _ ↦ 1 := rfl
  have hf : ∀ t : Fin 2, gruEnTfdForecast gruEnTfdEvalParams x s t 0 =
      10 + (if t.val = 0 then (7 / 2 : ℝ) else 5) * 10 := by
    intro t; rw [gruEnTfdForecast, gruEnTfdForecastWithMask]
    simp only [minMaxDenormalizeVec_apply, minMaxDenormalize_def, NeuralNetwork.blockVec_apply,
      gruEnTfdEvalParams]
    rw [htfd, hcon]
    fin_cases t <;>
    · simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.isValue]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one]
      norm_num [finProdFinEquiv]
  refine ⟨gruEnTfdEvalParams, x, s, h0, h1, ?_, ?_⟩
  · simpa using (hf 0).trans (by norm_num)
  · simpa using (hf 1).trans (by norm_num)

private def gru48Params : GRUParams 1 2 where
  wZ := Matrix.of fun _ _ ↦ 1; wR := Matrix.of fun _ _ ↦ 1; wH := Matrix.of fun _ _ ↦ 1
  uZ := 1; uR := 1; uH := 1; bZ := 0; bR := 0; bH := 0
private noncomputable def enc48Params : EncoderParams 48 24 2 1 2 2 where
  qProj _ := oneAffine 2 2; kProj _ := oneAffine 2 2; vProj _ := oneAffine 2 2
  outProj := oneAffine 2 2; poolStride := 2; poolKernel := 2; sparsityThreshold := 1 / 4
private def tfd48Params : TFDParams 2 2 2 2 2 where
  enrichTemp := oneAffine 2 2; enrichStat := oneAffine 2 2; qProj := oneAffine 2 2
  kProj := oneAffine 2 2; vProj := oneAffine 2 2; attnProj := oneAffine 2 2
  ffnLayer₁ := oneAffine 2 2; ffnLayer₂ := oneAffine 2 2
private def dense48Params : NeuralNetwork.AffineLayer (24 * 2) (24 * 1) where
  weight := Matrix.of fun row col ↦
    if ((finProdFinEquiv.symm row).1 = 0 ∨ (finProdFinEquiv.symm row).1 = 1) ∧
      col = finProdFinEquiv (0, 0) then 1 else 0
  bias := fun row ↦ if (finProdFinEquiv.symm row).1 = 1 then 2 else 0
private noncomputable def gruEnTfd48Params : GruEnTfdParams 48 24 1 2 2 1 2 2 24 2 2 1 where
  inLo := fun _ ↦ 0; inHi := fun _ ↦ 47; gru := gru48Params; gruInit := fun _ ↦ 0
  gruProj := oneAffine 2 2; encoder := enc48Params; decoder := tfd48Params
  denseOut := dense48Params; outLo := fun _ ↦ 10; outHi := fun _ ↦ 20

private lemma dense48Params_diff (v : Fin (24 * 2) → ℝ) :
    dense48Params.eval v (finProdFinEquiv (1, 0)) =
      dense48Params.eval v (finProdFinEquiv (0, 0)) + 2 := by
  have heval : ∀ t : Fin 24, (dense48Params.weight.mulVec v) (finProdFinEquiv (t, 0)) =
      if t = 0 ∨ t = 1 then v (finProdFinEquiv (0, 0)) else 0 := by
    intro t; simp only [dense48Params, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Equiv.symm_apply_apply]
    by_cases ht : t = 0 ∨ t = 1
    · simp only [ht, ↓reduceIte, true_and]; rw [Finset.sum_eq_single (finProdFinEquiv (0, 0))]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [ht]
  simp only [NeuralNetwork.AffineLayer.eval_apply, heval]; simp [dense48Params]

/-- Non-degenerate `K = 48, H = 24` paper-configuration witness for `GRU-EN-TFD`. -/
theorem exists_gruEnTfd_48_24_witness :
    ∃ (P : GruEnTfdParams 48 24 1 2 2 1 2 2 24 2 2 1)
      (x : Fin 48 → Fin 1 → ℝ) (s : Fin 2 → ℝ) (yTrue : Fin 24 → Fin 1 → ℝ),
      (∀ o : Fin 24, (poolWindow 48 P.encoder.poolStride P.encoder.poolKernel o.val).Nonempty) ∧
      (∀ k : Fin 48, minMaxNormalizeVec P.inLo P.inHi x k 0 ∈ Set.Icc 0 1) ∧
      gruEnTfdForecast P x s 0 0 ≠ gruEnTfdForecast P x s 1 0 ∧
      0 < forecastRMSE (gruEnTfdForecast P x s) yTrue := by
  let x : Fin 48 → Fin 1 → ℝ := fun k _ ↦ (k.val : ℝ)
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let yTrue : Fin 24 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hwin : ∀ o : Fin 24, (poolWindow 48 gruEnTfd48Params.encoder.poolStride
      gruEnTfd48Params.encoder.poolKernel o.val).Nonempty := fun o ↦
    poolWindow_nonempty (by norm_num [gruEnTfd48Params, enc48Params])
      (by change o.val * 2 < 48; omega)
  have hnorm : ∀ k : Fin 48,
      minMaxNormalizeVec gruEnTfd48Params.inLo gruEnTfd48Params.inHi x k 0 ∈ Set.Icc 0 1 :=
    fun k ↦ minMaxNormalize_mem_Icc (by norm_num [gruEnTfd48Params])
      ⟨by simp [gruEnTfd48Params, x], by
        simp only [gruEnTfd48Params, x]; exact_mod_cast Nat.lt_succ_iff.mp k.isLt⟩
  have hdiff : gruEnTfdForecast gruEnTfd48Params x s 0 0 ≠
      gruEnTfdForecast gruEnTfd48Params x s 1 0 := by
    simp only [gruEnTfdForecast, gruEnTfdForecastWithMask, minMaxDenormalizeVec_apply,
      minMaxDenormalize_def, NeuralNetwork.blockVec_apply, gruEnTfd48Params]
    rw [dense48Params_diff]; intro heq; linarith
  have hrmse : 0 < forecastRMSE (gruEnTfdForecast gruEnTfd48Params x s) yTrue := by
    rw [lt_iff_le_and_ne]
    refine ⟨forecastRMSE_nonneg _ _, fun h0 ↦ ?_⟩
    have heq := (forecastRMSE_eq_zero_iff (gruEnTfdForecast gruEnTfd48Params x s) yTrue).mp h0.symm
    exact hdiff ((congrFun (congrFun heq 0) 0).trans (congrFun (congrFun heq 1) 0).symm)
  exact ⟨gruEnTfd48Params, x, s, yTrue, hwin, hnorm, hdiff, hrmse⟩

end Witnesses

end Papers.arxiv_2502_09290
