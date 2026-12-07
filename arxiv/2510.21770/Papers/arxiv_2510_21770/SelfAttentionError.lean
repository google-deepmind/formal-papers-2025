module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Numerical Fragility in
   Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization",
   arXiv:2510.21770 (v2), https://arxiv.org/abs/2510.21770. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Papers.arxiv_2510_21770.NormsAndResidual
public import Papers.arxiv_2510_21770.SoftmaxAndDropout
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Self-Attention Forward Error Bounds

Formalization of Section 3.2, Appendix A.1, and Appendix A.2 of Baek (2026) under
standard Lean axioms:

1. **Self-Attention Pipeline & Sensitivity Coefficients (`Section 3.2`)**:
   scaled attention scores `attnScores`, attention probability matrix `attnProbs`, attention
   output `attnOutput`, and sensitivity coefficients `kappaSoftmax`, `chiScore`, and `kappaVal`.
2. **GEMM & Scaling Kernel Lemmas (`Appendix A.1`)**:
   first-order score error bound (`score_forward_bound`) and
   row-backward-error GEMM output forward bound (`gemm_output_forward_bound`).
3. **Second-Order Softmax Fréchet Remainder**:
   elementary Taylor remainder bound `frobenius_rowSoftmax_taylor_rem_le` for row-wise softmax.
4. **Theorem 1 (`\label{thm:attn}`, `Appendix A.2`)**:
   stage-by-stage self-attention forward error in absolute (`self_attention_forward_error_abs`)
   and relative (`self_attention_forward_error_rel`) forms, plus a concrete `Fin 2 × Fin 2`
   non-vacuity witness (`exists_nontrivial_self_attention_error`).

## Main declarations

- `Papers.arxiv_2510_21770.attnScores`, `Papers.arxiv_2510_21770.attnProbs`,
  `Papers.arxiv_2510_21770.attnOutput`, `Papers.arxiv_2510_21770.perturbedAttnScores`,
  `Papers.arxiv_2510_21770.perturbedAttnProbs`,
  `Papers.arxiv_2510_21770.perturbedAttnOutput`, `Papers.arxiv_2510_21770.kappaSoftmax`,
  `Papers.arxiv_2510_21770.chiScore`, `Papers.arxiv_2510_21770.kappaVal`.
- `Papers.arxiv_2510_21770.score_forward_bound`,
  `Papers.arxiv_2510_21770.gemm_output_forward_bound`,
  `Papers.arxiv_2510_21770.gemm_output_forward_bound_varying`.
- `Papers.arxiv_2510_21770.frobenius_rowSoftmax_taylor_rem_le`,
  `Papers.arxiv_2510_21770.isBigO_rowSoftmax_taylor_rem`.
- `Papers.arxiv_2510_21770.self_attention_stage2_softmax`,
  `Papers.arxiv_2510_21770.self_attention_forward_error_abs`,
  `Papers.arxiv_2510_21770.self_attention_forward_error_rel`,
  `Papers.arxiv_2510_21770.exists_nontrivial_self_attention_error`.

## Source correspondence

- `camera_ready.tex` (`arXiv:2510.21770v2`):
  - Section 3.2 (`\label{subsec:attn}`, lines 230–324): pipeline definitions, sensitivity
    coefficients, and Theorem 1 (`\label{thm:attn}`, eq. `\eqref{eq:attn-bound}`).
  - Appendix A.1 (`\label{lem:score-bound}`, lines 1257–1284): `score_forward_bound`.
  - Appendix A.1 (`\label{lem:gemm-out}`, lines 1286–1355): `gemm_output_forward_bound`.
  - Appendix A.2 (`\label{app:attn-proof}`, lines 1473–1640): `self_attention_stage2_softmax`,
    `self_attention_forward_error_abs`, `self_attention_forward_error_rel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21770

open scoped Matrix Topology Filter

section SelfAttentionPipeline

open scoped Matrix.Norms.Frobenius

/-- Scaled dot-product attention scores $S = \frac{1}{\sqrt{d}} Q K^\top$ (`Section 3.2`). -/
noncomputable def attnScores {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt (d : ℝ)) • (Q * Kᵀ)

/-- Definitional expansion of `attnScores`. -/
lemma attnScores_def {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) :
    attnScores Q K = (1 / Real.sqrt (d : ℝ)) • (Q * Kᵀ) := by rfl

/-- Entrywise evaluation of `attnScores`. -/
@[simp, grind =] lemma attnScores_apply {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (i j : Fin n) :
    attnScores Q K i j = (1 / Real.sqrt (d : ℝ)) * (Q * Kᵀ) i j := by rfl

/-- Row-wise softmax attention probability matrix $P = \mathrm{softmax}(S)$ (`Section 3.2`). -/
noncomputable def attnProbs {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  rowSoftmax (attnScores Q K)

/-- Definitional expansion of `attnProbs`. -/
lemma attnProbs_def {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) :
    attnProbs Q K = rowSoftmax (attnScores Q K) := by rfl

/-- Entrywise evaluation of `attnProbs`. -/
@[simp, grind =] lemma attnProbs_apply {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (i j : Fin n) :
    attnProbs Q K i j = Finset.univ.softmax (attnScores Q K i) j := by rfl

/-- Every entry of `attnProbs Q K` is nonnegative. -/
theorem attnProbs_nonneg {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) (i j : Fin n) :
    0 ≤ attnProbs Q K i j := rowSoftmax_nonneg (attnScores Q K) i j

/-- Every entry of `attnProbs Q K` is at most `1`. -/
theorem attnProbs_le_one {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) (i j : Fin n) :
    attnProbs Q K i j ≤ 1 := rowSoftmax_le_one (attnScores Q K) i j

/-- Each row of `attnProbs Q K` sums to `1` whenever `0 < n`. -/
theorem sum_attnProbs_eq_one {n d : ℕ} (hn : 0 < n)
    (Q K : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    ∑ j : Fin n, attnProbs Q K i j = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact sum_rowSoftmax_eq_one (attnScores Q K) i

/-- When `0 < n`, the Frobenius norm `‖attnProbs Q K‖` is strictly positive. -/
theorem attnProbs_frobenius_norm_pos {n d : ℕ} (hn : 0 < n)
    (Q K : Matrix (Fin n) (Fin d) ℝ) : 0 < ‖attnProbs Q K‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact rowSoftmax_frobenius_norm_pos (attnScores Q K)

/-- Self-attention output $A = PV$ (`Section 3.2`). -/
noncomputable def attnOutput {n d : ℕ} (Q K V : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  attnProbs Q K * V

/-- Definitional expansion of `attnOutput`. -/
lemma attnOutput_def {n d : ℕ} (Q K V : Matrix (Fin n) (Fin d) ℝ) :
    attnOutput Q K V = attnProbs Q K * V := by rfl

/-- Perturbed scaled attention scores
$\tilde{S}(u) = \frac{1 + \delta_{\mathrm{div}}(u)}{\sqrt{d}} (Q K^\top + E_{qk}(u))$
(`Section 3.2`, `Appendix A.1`). -/
noncomputable def perturbedAttnScores {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ) (u : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((1 + δ_div u) / Real.sqrt (d : ℝ)) • (Q * Kᵀ + E_qk u)

/-- Definitional expansion of `perturbedAttnScores`. -/
lemma perturbedAttnScores_def {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ) (u : ℝ) :
    perturbedAttnScores Q K E_qk δ_div u =
      ((1 + δ_div u) / Real.sqrt (d : ℝ)) • (Q * Kᵀ + E_qk u) := by rfl

/-- Entrywise evaluation of `perturbedAttnScores`. -/
@[simp, grind =] lemma perturbedAttnScores_apply {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ) (u : ℝ) (i j : Fin n) :
    perturbedAttnScores Q K E_qk δ_div u i j =
      ((1 + δ_div u) / Real.sqrt (d : ℝ)) * (Q * Kᵀ + E_qk u) i j := by rfl

/-- Perturbed attention probability matrix
$\tilde{P}(u) = \mathrm{softmax}(\tilde{S}(u)) + E_{\mathrm{smx}}(u)$
(`Section 3.2`, `Appendix A.2`). -/
noncomputable def perturbedAttnProbs {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  rowSoftmax (perturbedAttnScores Q K E_qk δ_div u) + E_smx u

/-- Definitional expansion of `perturbedAttnProbs`. -/
lemma perturbedAttnProbs_def {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    perturbedAttnProbs Q K E_qk δ_div E_smx u =
      rowSoftmax (perturbedAttnScores Q K E_qk δ_div u) + E_smx u := by rfl

/-- Entrywise evaluation of `perturbedAttnProbs`. -/
@[simp, grind =] lemma perturbedAttnProbs_apply {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (i j : Fin n) :
    perturbedAttnProbs Q K E_qk δ_div E_smx u i j =
      rowSoftmax (perturbedAttnScores Q K E_qk δ_div u) i j + E_smx u i j := by rfl

/-- Perturbed self-attention output
$\tilde{A}(u) = (\tilde{P}(u) + \Delta P_{\mathrm{gemm}}(u)) V$
(`Section 3.2`, `Appendix A.2`). -/
noncomputable def perturbedAttnOutput {n d : ℕ} (Q K V : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (ΔP_gemm : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  (perturbedAttnProbs Q K E_qk δ_div E_smx u + ΔP_gemm u) * V

/-- Definitional expansion of `perturbedAttnOutput`. -/
lemma perturbedAttnOutput_def {n d : ℕ} (Q K V : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (ΔP_gemm : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ) :
    perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u =
      (perturbedAttnProbs Q K E_qk δ_div E_smx u + ΔP_gemm u) * V := by rfl

/-- Entrywise evaluation of `perturbedAttnOutput`. -/
@[simp, grind =] lemma perturbedAttnOutput_apply {n d : ℕ} (Q K V : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (ΔP_gemm : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ) (i : Fin n) (j : Fin d) :
    perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u i j =
      ((perturbedAttnProbs Q K E_qk δ_div E_smx u + ΔP_gemm u) * V) i j := by rfl

/-- Softmax condition number $\kappa_{\mathrm{softmax}} = (\|S\| / \|P\|) d_{\mathrm{smx}}(P)$
(`Section 3.2`, line 261). -/
noncomputable def kappaSoftmax {n : ℕ} (S P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (‖S‖ / ‖P‖) * softmaxDiffNorm P

/-- Definitional expansion of `kappaSoftmax`. -/
lemma kappaSoftmax_def {n : ℕ} (S P : Matrix (Fin n) (Fin n) ℝ) :
    kappaSoftmax S P = (‖S‖ / ‖P‖) * softmaxDiffNorm P := by rfl

/-- Compatibility of `kappaSoftmax` with `softmaxCondNumber`. -/
lemma kappaSoftmax_eq_softmaxCondNumber {n : ℕ} (S P : Matrix (Fin n) (Fin n) ℝ) :
    kappaSoftmax S P = softmaxCondNumber S P := by
  rw [kappaSoftmax_def, softmaxCondNumber_def]

/-- `kappaSoftmax S P` is always nonnegative. -/
theorem kappaSoftmax_nonneg {n : ℕ} (S P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ kappaSoftmax S P := by
  rw [kappaSoftmax_def]
  exact mul_nonneg (div_nonneg (norm_nonneg S) (norm_nonneg P)) (softmaxDiffNorm_nonneg P)

/-- Score amplification coefficient
$\chi_{\mathrm{score}} = (\|Q\| \|K\| / (\|P\| \sqrt{d})) d_{\mathrm{smx}}(P)$
(`Section 3.2`, line 265). -/
noncomputable def chiScore {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (‖Q‖ * ‖K‖ / (‖P‖ * Real.sqrt (d : ℝ))) * softmaxDiffNorm P

/-- Definitional expansion of `chiScore`. -/
lemma chiScore_def {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    chiScore Q K P = (‖Q‖ * ‖K‖ / (‖P‖ * Real.sqrt (d : ℝ))) * softmaxDiffNorm P := by rfl

/-- `chiScore Q K P` is always nonnegative. -/
theorem chiScore_nonneg {n d : ℕ} (Q K : Matrix (Fin n) (Fin d) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ chiScore Q K P := by
  rw [chiScore_def]
  exact mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg Q) (norm_nonneg K))
    (mul_nonneg (norm_nonneg P) (Real.sqrt_nonneg _))) (softmaxDiffNorm_nonneg P)

/-- Value amplification coefficient $\kappa_{\mathrm{val}} = (\|P\| \|V\|_2) / \|A\|$
(`Section 3.2`, line 271). -/
noncomputable def kappaVal {n d : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (V A : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (‖P‖ * Matrix.l2OpNorm V) / ‖A‖

/-- Definitional expansion of `kappaVal`. -/
lemma kappaVal_def {n d : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (V A : Matrix (Fin n) (Fin d) ℝ) :
    kappaVal P V A = (‖P‖ * Matrix.l2OpNorm V) / ‖A‖ := by rfl

/-- `kappaVal P V A` is always nonnegative. -/
theorem kappaVal_nonneg {n d : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (V A : Matrix (Fin n) (Fin d) ℝ) : 0 ≤ kappaVal P V A := by
  rw [kappaVal_def]
  exact div_nonneg (mul_nonneg (norm_nonneg P) (Matrix.l2OpNorm_nonneg V)) (norm_nonneg A)

end SelfAttentionPipeline

section StageKernels

open scoped Matrix.Norms.Frobenius

private lemma mem_Icc_zero_one_nhdsWithin : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := by
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio (1 : ℝ), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩

private lemma isBigO_id_le_one :
    (fun u : ℝ ↦ u) =O[𝓝[≥] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [mem_Icc_zero_one_nhdsWithin] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg hu.1, Real.norm_eq_abs, abs_one, mul_one]
  exact hu.2

private lemma isBigO_const_mul_sq (c : ℝ) :
    (fun u : ℝ ↦ c * u ^ 2) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 :=
  (Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ 2) (𝓝[≥] (0 : ℝ))).const_mul_left c

private lemma isBigO_id_of_le_linear_add_sq {f : ℝ → ℝ} (c : ℝ) {R : ℝ → ℝ}
    (hf : ∀ u : ℝ, 0 ≤ u → |f u| ≤ u * c + |R u|)
    (hR : R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u := by
  rw [Asymptotics.isBigO_iff] at hR ⊢
  obtain ⟨C, hC⟩ := hR
  refine ⟨max c 0 + max C 0, ?_⟩
  filter_upwards [hC, mem_Icc_zero_one_nhdsWithin] with u hu hu01
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)] at hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu01.1]
  have h1 : |f u| ≤ u * c + C * u ^ 2 := (hf u hu01.1).trans (add_le_add_right hu (u * c))
  have h2 : u ^ 2 ≤ u := by nlinarith [hu01.1, hu01.2]
  have hc_le : u * c ≤ max c 0 * u := by nlinarith [hu01.1, le_max_left c 0]
  have hC_le : C * u ^ 2 ≤ max C 0 * u := by
    calc
      C * u ^ 2 ≤ max C 0 * u ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg u)
      _ ≤ max C 0 * u := mul_le_mul_of_nonneg_left h2 (le_max_right C 0)
  linarith

private lemma isBigO_mul_of_isBigO_sq_of_isBigO_id {f g : ℝ → ℝ}
    (hf : f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hg : g =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u) :
    (fun u : ℝ ↦ f u * g u) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  simpa only [mul_one] using hf.mul (hg.trans isBigO_id_le_one)

private lemma isBigO_mul_of_isBigO_id {f g : ℝ → ℝ}
    (hf : f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u)
    (hg : g =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u) :
    (fun u : ℝ ↦ f u * g u) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  simpa only [sq] using hf.mul hg

/-- **Lemma (`lem:score-bound`, GEMM first-order score bound)**:
scaling and GEMM rounding in `S_tilde u := ((1 + δ_div u) / √d) • (Q * Kᵀ + E_qk u)` satisfy
`‖S_tilde u - attnScores Q K‖ ≤ u * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / √d)) + O(u²)`
(`Appendix A.1`, lines 1257–1284). -/
theorem score_forward_bound {n d : ℕ} (hd : 0 < d) (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    {c_gemm : ℝ} (hc_gemm : 0 ≤ c_gemm)
    (hEqk : ∃ R_qk : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_qk u‖ ≤ c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|) ∧
        R_qk =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hδ : ∀ u : ℝ, 0 ≤ u → |δ_div u| ≤ u) :
    let S := attnScores Q K
    let S_tilde : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun u ↦ ((1 + δ_div u) / Real.sqrt (d : ℝ)) • (Q * Kᵀ + E_qk u)
    ∃ R_s : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖S_tilde u - S‖ ≤ u * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) + |R_s u|) ∧
      R_s =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  obtain ⟨R_qk, hRqk_bound, hRqk_bigO⟩ := hEqk
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let S := attnScores Q K
  let R_s : ℝ → ℝ := fun u ↦
    |R_qk u| / Real.sqrt (d : ℝ) +
      (u / Real.sqrt (d : ℝ)) * (c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|)
  refine ⟨R_s, fun u hu ↦ ?_, ?_⟩
  · have hdecomp :
        ((1 + δ_div u) / Real.sqrt (d : ℝ)) • (Q * Kᵀ + E_qk u) - S =
          (δ_div u) • S + ((1 / Real.sqrt (d : ℝ)) • E_qk u +
            (δ_div u / Real.sqrt (d : ℝ)) • E_qk u) := by
      have h1 : ((1 + δ_div u) / Real.sqrt (d : ℝ)) • (Q * Kᵀ + E_qk u) =
          (1 / Real.sqrt (d : ℝ)) • (Q * Kᵀ) + (δ_div u / Real.sqrt (d : ℝ)) • (Q * Kᵀ) +
            ((1 / Real.sqrt (d : ℝ)) • E_qk u + (δ_div u / Real.sqrt (d : ℝ)) • E_qk u) := by
        simp only [smul_add, add_div, add_smul]
      have h2 : (δ_div u / Real.sqrt (d : ℝ)) • (Q * Kᵀ) = (δ_div u) • S := by
        dsimp [S]
        rw [attnScores_def, smul_smul, div_eq_mul_inv, one_div]
      rw [h1, h2]
      dsimp [S]
      rw [attnScores_def]
      abel
    have ht1 : ‖(δ_div u) • S‖ ≤ u * ‖S‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hδ u hu) (norm_nonneg S)
    have ht2 : ‖(1 / Real.sqrt (d : ℝ)) • E_qk u‖ ≤
        u * (c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) + |R_qk u| / Real.sqrt (d : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos)]
      refine (mul_le_mul_of_nonneg_left (hRqk_bound u hu) (by positivity)).trans_eq ?_
      ring
    have ht3 : ‖(δ_div u / Real.sqrt (d : ℝ)) • E_qk u‖ ≤
        (u / Real.sqrt (d : ℝ)) * (c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos]
      exact mul_le_mul (div_le_div_of_nonneg_right (hδ u hu) hd_pos.le)
        (hRqk_bound u hu) (norm_nonneg _) (by positivity)
    have hRs_nn : 0 ≤ R_s u := by dsimp [R_s]; positivity
    rw [hdecomp, abs_of_nonneg hRs_nn]
    have htri : ‖(δ_div u) • S + ((1 / Real.sqrt (d : ℝ)) • E_qk u +
        (δ_div u / Real.sqrt (d : ℝ)) • E_qk u)‖ ≤
        ‖(δ_div u) • S‖ + (‖(1 / Real.sqrt (d : ℝ)) • E_qk u‖ +
          ‖(δ_div u / Real.sqrt (d : ℝ)) • E_qk u‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have hrhs : u * ‖S‖ +
        (u * (c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) + |R_qk u| / Real.sqrt (d : ℝ) +
          (u / Real.sqrt (d : ℝ)) * (c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|)) =
        u * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) + R_s u := by
      dsimp [R_s]; ring
    linarith
  · have hpart1 : (fun u : ℝ ↦ |R_qk u| / Real.sqrt (d : ℝ)) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      simpa [div_eq_mul_inv, mul_comm] using hRqk_bigO.abs_left.const_mul_left (1 / Real.sqrt d)
    have hpart2 :
        (fun u : ℝ ↦ (u / Real.sqrt (d : ℝ)) * (c_gemm * u * ‖Q‖ * ‖K‖)) =O[𝓝[≥] (0 : ℝ)]
          fun u ↦ u ^ 2 := by
      have heq : (fun u : ℝ ↦ (u / Real.sqrt (d : ℝ)) * (c_gemm * u * ‖Q‖ * ‖K‖)) =
          fun u : ℝ ↦ (c_gemm * ‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ)) * u ^ 2 := by
        ext u; ring
      rw [heq]
      exact isBigO_const_mul_sq _
    have hpart3 :
        (fun u : ℝ ↦ (u / Real.sqrt (d : ℝ)) * |R_qk u|) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      have hmul : (fun u : ℝ ↦ |R_qk u| * u) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 :=
        isBigO_mul_of_isBigO_sq_of_isBigO_id hRqk_bigO.abs_left
          (Asymptotics.isBigO_refl _ _)
      have heq : (fun u : ℝ ↦ (u / Real.sqrt (d : ℝ)) * |R_qk u|) =
          fun u : ℝ ↦ (1 / Real.sqrt (d : ℝ)) * (|R_qk u| * u) := by
        ext u; ring
      rw [heq]
      exact hmul.const_mul_left _
    have heq : R_s = fun u ↦ |R_qk u| / Real.sqrt (d : ℝ) +
        ((u / Real.sqrt (d : ℝ)) * (c_gemm * u * ‖Q‖ * ‖K‖) +
          (u / Real.sqrt (d : ℝ)) * |R_qk u|) := by
      ext u; dsimp [R_s]; ring
    rw [heq]
    exact hpart1.add (hpart2.add hpart3)

/-- Row-wise Euclidean norm bound lifts to Frobenius norm: if `0 ≤ γ` and
`‖WithLp.toLp 2 (ΔM i)‖ ≤ γ * ‖WithLp.toLp 2 (M i)‖` for all `i`, then `‖ΔM‖ ≤ γ * ‖M‖`
(`Appendix A.1`, lines 1332–1342). -/
theorem frobenius_norm_le_of_row_norm_le {m k : ℕ} (M ΔM : Matrix (Fin m) (Fin k) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hrow : ∀ i : Fin m, ‖WithLp.toLp 2 (ΔM i)‖ ≤ γ * ‖WithLp.toLp 2 (M i)‖) :
    ‖ΔM‖ ≤ γ * ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg M))).mp ?_
  rw [frobenius_norm_sq_eq_sum, mul_pow, frobenius_norm_sq_eq_sum]
  have hrow_sq : ∀ i : Fin m, ∑ j : Fin k, ΔM i j ^ 2 ≤ γ ^ 2 * ∑ j : Fin k, M i j ^ 2 := by
    intro i
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))).mpr (hrow i)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  exact (Finset.sum_le_sum fun i _ ↦ hrow_sq i).trans_eq (Finset.mul_sum _ _ _).symm

/-- Deterministic backward-error GEMM output bound
`‖(M + ΔM) * V - M * V‖ ≤ γ * ‖M‖ * Matrix.l2OpNorm V` (`Appendix A.1`, lines 1343–1354). -/
theorem frobenius_gemm_backward_bound {m k n : ℕ}
    (M ΔM : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hrow : ∀ i : Fin m, ‖WithLp.toLp 2 (ΔM i)‖ ≤ γ * ‖WithLp.toLp 2 (M i)‖) :
    ‖(M + ΔM) * V - M * V‖ ≤ γ * ‖M‖ * Matrix.l2OpNorm V := by
  have hdiff : (M + ΔM) * V - M * V = ΔM * V := by rw [Matrix.add_mul, add_sub_cancel_left]
  rw [hdiff]
  calc
    ‖ΔM * V‖ ≤ ‖ΔM‖ * Matrix.l2OpNorm V := frobenius_mul_l2OpNorm_le ΔM V
    _ ≤ (γ * ‖M‖) * Matrix.l2OpNorm V :=
        mul_le_mul_of_nonneg_right (frobenius_norm_le_of_row_norm_le M ΔM hγ hrow)
          (Matrix.l2OpNorm_nonneg V)
    _ = γ * ‖M‖ * Matrix.l2OpNorm V := by ring

/-- **Lemma (`lem:gemm-out`, GEMM output forward bound)**:
row-wise backward perturbation `ΔM u` for `A_tilde u := (M + ΔM u) * V` satisfies
`‖A_tilde u - M * V‖ ≤ u * (c'_gemm * ‖M‖ * Matrix.l2OpNorm V) + O(u²)`
(`Appendix A.1`, lines 1286–1355). -/
theorem gemm_output_forward_bound {m k n : ℕ}
    (M : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ)
    (ΔM : ℝ → Matrix (Fin m) (Fin k) ℝ) {c'_gemm : ℝ} (hc'_gemm : 0 ≤ c'_gemm)
    (hΔM : ∃ R_γ : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ∀ i : Fin m,
        ‖WithLp.toLp 2 (ΔM u i)‖ ≤ (c'_gemm * u + |R_γ u|) * ‖WithLp.toLp 2 (M i)‖) ∧
        R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    let A_tilde : ℝ → Matrix (Fin m) (Fin n) ℝ := fun u ↦ (M + ΔM u) * V
    ∃ R_mv : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖A_tilde u - M * V‖ ≤ u * (c'_gemm * ‖M‖ * Matrix.l2OpNorm V) + |R_mv u|) ∧
      R_mv =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  obtain ⟨R_γ, hRγ_bound, hRγ_bigO⟩ := hΔM
  let R_mv : ℝ → ℝ := fun u ↦ |R_γ u| * ‖M‖ * Matrix.l2OpNorm V
  refine ⟨R_mv, fun u hu ↦ ?_, ?_⟩
  · have hγ_nn : 0 ≤ c'_gemm * u + |R_γ u| := by positivity
    have hbound := frobenius_gemm_backward_bound M (ΔM u) V hγ_nn (hRγ_bound u hu)
    have hRmv_nn : 0 ≤ R_mv u :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Matrix.l2OpNorm_nonneg V)
    rw [abs_of_nonneg hRmv_nn]
    exact hbound.trans_eq (by dsimp [R_mv]; ring)
  · have hconst : R_mv = fun u ↦ (‖M‖ * Matrix.l2OpNorm V) * |R_γ u| := by
      ext u; dsimp [R_mv]; ring
    rw [hconst]
    exact hRγ_bigO.abs_left.const_mul_left _

/-- Varying-left-operand GEMM output forward bound: when `M u` approximates `M₀` with
`‖M u - M₀‖ = O(u)` as `u → 0⁺`, row-wise backward error relative to `M u` satisfies
`‖(M u + ΔM u) * V - M u * V‖ ≤ u * (c'_gemm * ‖M₀‖ * Matrix.l2OpNorm V) + O(u²)`
(`Appendix A.2 Stage 3`, lines 1538–1574). -/
theorem gemm_output_forward_bound_varying {m k n : ℕ}
    (M : ℝ → Matrix (Fin m) (Fin k) ℝ) (M₀ : Matrix (Fin m) (Fin k) ℝ)
    (hM : (fun u : ℝ ↦ ‖M u - M₀‖) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u)
    (V : Matrix (Fin k) (Fin n) ℝ)
    (ΔM : ℝ → Matrix (Fin m) (Fin k) ℝ) {c'_gemm : ℝ} (hc'_gemm : 0 ≤ c'_gemm)
    (hΔM : ∃ R_γ : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ∀ i : Fin m,
        ‖WithLp.toLp 2 (ΔM u i)‖ ≤ (c'_gemm * u + |R_γ u|) * ‖WithLp.toLp 2 (M u i)‖) ∧
        R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_mv : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖(M u + ΔM u) * V - M u * V‖ ≤ u * (c'_gemm * ‖M₀‖ * Matrix.l2OpNorm V) + |R_mv u|) ∧
      R_mv =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  obtain ⟨R_γ, hRγ_bound, hRγ_bigO⟩ := hΔM
  let R_mv : ℝ → ℝ := fun u ↦
    (|R_γ u| * ‖M₀‖ + (c'_gemm * u + |R_γ u|) * ‖M u - M₀‖) * Matrix.l2OpNorm V
  refine ⟨R_mv, fun u hu ↦ ?_, ?_⟩
  · have hγ_nn : 0 ≤ c'_gemm * u + |R_γ u| := by positivity
    have hbound := frobenius_gemm_backward_bound (M u) (ΔM u) V hγ_nn (hRγ_bound u hu)
    have hMu_le : ‖M u‖ ≤ ‖M₀‖ + ‖M u - M₀‖ := by
      have htri := norm_add_le M₀ (M u - M₀)
      rwa [add_sub_cancel] at htri
    have hV_nn : 0 ≤ Matrix.l2OpNorm V := Matrix.l2OpNorm_nonneg V
    have hRmv_nn : 0 ≤ R_mv u := by dsimp [R_mv]; positivity
    rw [abs_of_nonneg hRmv_nn]
    have hstep : (c'_gemm * u + |R_γ u|) * ‖M u‖ * Matrix.l2OpNorm V ≤
        (c'_gemm * u + |R_γ u|) * (‖M₀‖ + ‖M u - M₀‖) * Matrix.l2OpNorm V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMu_le hγ_nn) hV_nn
    exact (hbound.trans hstep).trans_eq (by dsimp [R_mv]; ring)
  · have hp1 : (fun u : ℝ ↦ |R_γ u| * ‖M₀‖) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      simpa [mul_comm] using hRγ_bigO.abs_left.const_mul_left ‖M₀‖
    have hp2 : (fun u : ℝ ↦ c'_gemm * u * ‖M u - M₀‖) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      simpa only [mul_assoc] using
        (isBigO_mul_of_isBigO_id (Asymptotics.isBigO_refl _ _) hM).const_mul_left c'_gemm
    have hp3 : (fun u : ℝ ↦ |R_γ u| * ‖M u - M₀‖) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 :=
      isBigO_mul_of_isBigO_sq_of_isBigO_id hRγ_bigO.abs_left hM
    have heq : R_mv = fun u ↦ Matrix.l2OpNorm V *
        (|R_γ u| * ‖M₀‖ + (c'_gemm * u * ‖M u - M₀‖ + |R_γ u| * ‖M u - M₀‖)) := by
      ext u; dsimp [R_mv]; ring
    rw [heq]
    exact (hp1.add (hp2.add hp3)).const_mul_left _

end StageKernels

section SoftmaxSecondOrder

open scoped Matrix.Norms.Frobenius

private lemma abs_softmax_taylor_rem_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (s h : n → ℝ) {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4)
    (hh : ∀ k : n, |h k| ≤ δ) (j : n) :
    |Finset.univ.softmax (s + h) j - Finset.univ.softmax s j -
        (softmaxJac (Finset.univ.softmax s) *ᵥ h) j| ≤
      6 * Finset.univ.softmax s j * δ ^ 2 := by
  let p : n → ℝ := Finset.univ.softmax s
  let Z : ℝ := ∑ k : n, Real.exp (s k)
  have hZ_pos : 0 < Z := Finset.sum_exp_pos Finset.univ_nonempty s
  have hp_nonneg : ∀ k : n, 0 ≤ p k := fun k ↦ Finset.univ.softmax_nonneg s k
  have hp_sum : ∑ k : n, p k = 1 := Finset.sum_softmax Finset.univ_nonempty s
  have hderiv : (softmaxJac p *ᵥ h) j = p j * (h j - ∑ k : n, p k * h k) := by
    simp only [Matrix.mulVec, dotProduct, softmaxJac_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
      mul_assoc]
    ring
  let hbar : ℝ := ∑ k : n, p k * h k
  let r : n → ℝ := fun k ↦ Real.exp (h k) - (1 + h k)
  let rbar : ℝ := ∑ k : n, p k * r k
  let X : ℝ := ∑ k : n, p k * Real.exp (h k)
  have hX_eq : X = 1 + hbar + rbar := by
    have hterm : ∀ k : n, p k * Real.exp (h k) = p k + p k * h k + p k * r k := fun k ↦ by
      dsimp [r]; ring
    simp_rw [X, hterm, Finset.sum_add_distrib, hp_sum]
    rfl
  have hX_lb : 3 / 4 ≤ X := by
    have hexp_ge : ∀ k : n, (3 : ℝ) / 4 ≤ Real.exp (h k) := fun k ↦ by
      have hk_ge : -(1 / 4 : ℝ) ≤ h k := (abs_le.mp (hh k)).1.trans' (neg_le_neg hδ_le)
      linarith [Real.add_one_le_exp (h k)]
    calc
      (3 : ℝ) / 4 = ∑ k : n, p k * (3 / 4) := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ k : n, p k * Real.exp (h k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hexp_ge k) (hp_nonneg k)
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) hX_lb
  have hq_eq : Finset.univ.softmax (s + h) j = p j * Real.exp (h j) / X := by
    simp only [Finset.softmax_apply, Pi.add_apply, Real.exp_add]
    have hp_exp : ∀ k : n, Real.exp (s k) = p k * Z := fun k ↦ by
      dsimp [p, Z]
      rw [Finset.softmax_apply, div_mul_cancel₀ _ hZ_pos.ne']
    have hnum : Real.exp (s j) * Real.exp (h j) = (p j * Real.exp (h j)) * Z := by
      rw [hp_exp j]; ring
    have hden : ∑ k : n, Real.exp (s k) * Real.exp (h k) = X * Z := by
      simp_rw [hp_exp]
      dsimp [X]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hnum, hden, mul_div_mul_right _ _ hZ_pos.ne']
  have hid :
      Finset.univ.softmax (s + h) j - p j - (softmaxJac p *ᵥ h) j =
        p j * (r j - rbar - (hbar + rbar) * (h j - hbar)) / X := by
    rw [hq_eq, hderiv]
    have hexp_j : Real.exp (h j) = 1 + h j + r j := by dsimp [r]; ring
    field_simp [hX_pos.ne']
    rw [hX_eq, hexp_j]
    ring
  have hr_le : ∀ k : n, |r k| ≤ δ ^ 2 := fun k ↦ by
    have hk1 : |h k| ≤ 1 := (hh k).trans (by linarith)
    have hb := Real.exp_bound hk1 (by norm_num : 0 < 2)
    have hsum2 : ∑ m ∈ Finset.range 2, h k ^ m / (m.factorial : ℝ) = 1 + h k := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hsum2] at hb
    have h34 : |h k| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℝ))) ≤ δ ^ 2 := by
      have hsq_le : |h k| ^ 2 ≤ δ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh k) 2
      have hfac : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℝ)) ≤ 1 := by norm_num
      nlinarith [sq_nonneg δ]
    exact hb.trans h34
  have hbar_le : |hbar| ≤ δ := by
    calc
      |hbar| ≤ ∑ k : n, |p k * h k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, p k * |h k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg k)]
      _ ≤ ∑ k : n, p k * δ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hh k) (hp_nonneg k)
      _ = δ := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hrbar_le : |rbar| ≤ δ ^ 2 := by
    calc
      |rbar| ≤ ∑ k : n, |p k * r k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, p k * |r k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg k)]
      _ ≤ ∑ k : n, p k * δ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hr_le k) (hp_nonneg k)
      _ = δ ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hnum_le : |r j - rbar - (hbar + rbar) * (h j - hbar)| ≤ (9 / 2) * δ ^ 2 := by
    have htri1 : |r j - rbar - (hbar + rbar) * (h j - hbar)| ≤
        |r j| + |rbar| + |hbar + rbar| * |h j - hbar| := by
      calc
        |r j - rbar - (hbar + rbar) * (h j - hbar)|
            ≤ |r j - rbar| + |(hbar + rbar) * (h j - hbar)| := abs_sub _ _
        _ ≤ |r j| + |rbar| + |hbar + rbar| * |h j - hbar| := by
            rw [abs_mul]; linarith [abs_sub (r j) rbar]
    have hhr : |hbar + rbar| ≤ (5 / 4) * δ := by
      have hd2 : δ ^ 2 ≤ (1 / 4) * δ := by nlinarith
      linarith [abs_add_le hbar rbar]
    have hhj : |h j - hbar| ≤ 2 * δ := by linarith [abs_sub (h j) hbar, hh j]
    have hprod : |hbar + rbar| * |h j - hbar| ≤ (5 / 4) * δ * (2 * δ) :=
      mul_le_mul hhr hhj (abs_nonneg _) (by positivity)
    linarith [hr_le j]
  rw [hid, abs_div, abs_mul, abs_of_nonneg (hp_nonneg j), abs_of_pos hX_pos]
  calc
    p j * |r j - rbar - (hbar + rbar) * (h j - hbar)| / X
        ≤ p j * ((9 / 2) * δ ^ 2) / (3 / 4) := by
          refine div_le_div₀ (mul_nonneg (hp_nonneg j) (by positivity))
            (mul_le_mul_of_nonneg_left hnum_le (hp_nonneg j)) (by norm_num) hX_lb
    _ = 6 * p j * δ ^ 2 := by ring

/-- Second-order Fréchet Taylor remainder bound for `rowSoftmax`:
for `‖ΔS‖ ≤ 1 / 4`,
`‖rowSoftmax (S + ΔS) - rowSoftmax S - rowSoftmaxDeriv S ΔS‖ ≤ 6 * ‖rowSoftmax S‖ * ‖ΔS‖ ^ 2`. -/
theorem frobenius_rowSoftmax_taylor_rem_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S ΔS : Matrix m n ℝ) (hΔS : ‖ΔS‖ ≤ 1 / 4) :
    ‖rowSoftmax (S + ΔS) - rowSoftmax S - rowSoftmaxDeriv S ΔS‖ ≤
      6 * ‖rowSoftmax S‖ * ‖ΔS‖ ^ 2 := by
  by_cases hn : Nonempty n
  · have hP_nn : 0 ≤ ‖rowSoftmax S‖ := norm_nonneg _
    have hD_nn : 0 ≤ ‖ΔS‖ := norm_nonneg _
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_sq_eq_sum, mul_pow, mul_pow, frobenius_norm_sq_eq_sum]
    have hentry : ∀ i : m, ∀ j : n,
        (rowSoftmax (S + ΔS) - rowSoftmax S - rowSoftmaxDeriv S ΔS) i j ^ 2 ≤
          36 * rowSoftmax S i j ^ 2 * ‖ΔS‖ ^ 4 := by
      intro i j
      have hh : ∀ k : n, |ΔS i k| ≤ ‖ΔS‖ := fun k ↦ by
        have hsq_le : ΔS i k ^ 2 ≤ ‖ΔS‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum]
          exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
            (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
              (Finset.mem_univ i))
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq_le)
      have hpt := abs_softmax_taylor_rem_le (S i) (ΔS i) (norm_nonneg _) hΔS hh j
      have hrhs_nn : 0 ≤ 6 * Finset.univ.softmax (S i) j * ‖ΔS‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (Finset.univ.softmax_nonneg _ _)) (sq_nonneg _)
      have hsq := (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mpr hpt
      have heq : (rowSoftmax (S + ΔS) - rowSoftmax S - rowSoftmaxDeriv S ΔS) i j ^ 2 =
          |Finset.univ.softmax (S i + ΔS i) j - Finset.univ.softmax (S i) j -
            (softmaxJac (Finset.univ.softmax (S i)) *ᵥ ΔS i) j| ^ 2 := by
        simp [sq_abs, rowSoftmax_apply, rowSoftmaxDeriv_apply]; rfl
      have hrhs_sq : (6 * Finset.univ.softmax (S i) j * ‖ΔS‖ ^ 2) ^ 2 =
          36 * rowSoftmax S i j ^ 2 * ‖ΔS‖ ^ 4 := by
        rw [rowSoftmax_apply]; ring
      linarith
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq
      (by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring)
  · have hzero : rowSoftmax (S + ΔS) - rowSoftmax S - rowSoftmaxDeriv S ΔS = 0 := by
      ext i j; exact False.elim (hn ⟨j⟩)
    rw [hzero, norm_zero]
    have hP_nn : 0 ≤ ‖rowSoftmax S‖ := norm_nonneg _
    have hD_nn : 0 ≤ ‖ΔS‖ := norm_nonneg _
    positivity

/-- Asymptotic $O(u^2)$ Fréchet remainder bound for `rowSoftmax` when `‖ΔS u‖ = O(u)` as
`u → 0⁺` (`Appendix A.2 Stage 2`, line 1503). -/
theorem isBigO_rowSoftmax_taylor_rem {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) (ΔS : ℝ → Matrix m n ℝ)
    (hΔS : (fun u : ℝ ↦ ‖ΔS u‖) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u) :
    (fun u : ℝ ↦ ‖rowSoftmax (S + ΔS u) - rowSoftmax S - rowSoftmaxDeriv S (ΔS u)‖)
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff] at hΔS ⊢
  obtain ⟨C1, hC1⟩ := hΔS
  let C1' : ℝ := max C1 1
  have hC1'_pos : 0 < C1' := lt_of_lt_of_le zero_lt_one (le_max_right C1 1)
  refine ⟨6 * ‖rowSoftmax S‖ * C1' ^ 2, ?_⟩
  have hsmall : ∀ᶠ u : ℝ in 𝓝[≥] (0 : ℝ), u < 1 / (4 * C1') :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
  have hnonneg : ∀ᶠ u : ℝ in 𝓝[≥] (0 : ℝ), (0 : ℝ) ≤ u := self_mem_nhdsWithin
  filter_upwards [hC1, hsmall, hnonneg] with u hu1 hu_lt hu_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg hu_nonneg] at hu1
  have hΔS_le : ‖ΔS u‖ ≤ C1' * u :=
    hu1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 1) hu_nonneg)
  have hΔS_quarter : ‖ΔS u‖ ≤ 1 / 4 := by
    have h1 : C1' * u < C1' * (1 / (4 * C1')) := mul_lt_mul_of_pos_left hu_lt hC1'_pos
    have h2 : C1' * (1 / (4 * C1')) = 1 / 4 := by field_simp [hC1'_pos.ne']
    linarith
  have htay := frobenius_rowSoftmax_taylor_rem_le S (ΔS u) hΔS_quarter
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg u)]
  calc
    ‖rowSoftmax (S + ΔS u) - rowSoftmax S - rowSoftmaxDeriv S (ΔS u)‖
        ≤ 6 * ‖rowSoftmax S‖ * ‖ΔS u‖ ^ 2 := htay
    _ ≤ 6 * ‖rowSoftmax S‖ * (C1' * u) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔS_le 2)
          (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = 6 * ‖rowSoftmax S‖ * C1' ^ 2 * u ^ 2 := by ring

end SoftmaxSecondOrder

section Theorem1SelfAttention

open scoped Matrix.Norms.Frobenius

/-- **Stage 2 (`Appendix A.2`, lines 1498–1536)**: combining the score bound (`lem:score-bound`),
the Fréchet Taylor remainder, `frobenius_rowSoftmaxDeriv_le`, and `softmax_kernel_forward_bound`
(`lem:softmax-kernel`) yields
`‖perturbedAttnProbs Q K E_qk δ_div E_smx u - attnProbs Q K‖ ≤ u * ((c_smx + kappaSoftmax S P +
c_gemm * chiScore Q K P) * ‖P‖) + O(u²)`. -/
theorem self_attention_stage2_softmax {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (Q K : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {c_gemm c_smx : ℝ} (hc_gemm : 0 ≤ c_gemm) (hc_smx : 0 ≤ c_smx)
    (hEqk : ∃ R_qk : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_qk u‖ ≤ c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|) ∧
        R_qk =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hδ : ∀ u : ℝ, 0 ≤ u → |δ_div u| ≤ u)
    (hEsmx : ∃ R_smx : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax (perturbedAttnScores Q K E_qk δ_div u)‖ + |R_smx u|) ∧
        R_smx =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_p : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖perturbedAttnProbs Q K E_qk δ_div E_smx u - attnProbs Q K‖ ≤
          u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
            c_gemm * chiScore Q K (attnProbs Q K)) * ‖attnProbs Q K‖) + |R_p u|) ∧
      R_p =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let S := attnScores Q K
  let P := attnProbs Q K
  let ΔS : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ perturbedAttnScores Q K E_qk δ_div u - S
  obtain ⟨R_s, hRs_bound, hRs_bigO⟩ :=
    score_forward_bound hd Q K E_qk δ_div hc_gemm hEqk hδ
  have hRs_bound' : ∀ u : ℝ, 0 ≤ u →
      ‖ΔS u‖ ≤ u * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) + |R_s u| := by
    intro u hu
    simpa only [ΔS, perturbedAttnScores_def] using hRs_bound u hu
  have hΔS_bigO : (fun u : ℝ ↦ ‖ΔS u‖) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u := by
    refine isBigO_id_of_le_linear_add_sq
      (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) (fun u hu ↦ ?_) hRs_bigO
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hRs_bound' u hu
  have hEsmx_rew : ∃ R1 : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax (S + ΔS u)‖ + |R1 u|) ∧
        R1 =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
    obtain ⟨R1, h1, h2⟩ := hEsmx
    refine ⟨R1, fun u hu ↦ ?_, h2⟩
    have hS_eq : S + ΔS u = perturbedAttnScores Q K E_qk δ_div u := by dsimp [ΔS]; abel
    rw [hS_eq]
    exact h1 u hu
  obtain ⟨R_smx2, hRsmx2_bound, hRsmx2_bigO⟩ :=
    softmax_kernel_forward_bound S ΔS E_smx c_smx hΔS_bigO hEsmx_rew
  have htaylor_bigO := isBigO_rowSoftmax_taylor_rem S ΔS hΔS_bigO
  let R_p : ℝ → ℝ := fun u ↦
    softmaxDiffNorm P * |R_s u| + ‖rowSoftmax (S + ΔS u) - P - rowSoftmaxDeriv S (ΔS u)‖ +
      |R_smx2 u|
  refine ⟨R_p, fun u hu ↦ ?_, ?_⟩
  · have hP_pos : 0 < ‖P‖ := attnProbs_frobenius_norm_pos hn Q K
    have hP_eq : P = rowSoftmax S := by dsimp [P]; rw [attnProbs_def]
    have hderiv := frobenius_rowSoftmaxDeriv_le S (ΔS u)
    rw [← hP_eq] at hderiv
    have hcoeff : softmaxDiffNorm P * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) =
        (kappaSoftmax S P + c_gemm * chiScore Q K P) * ‖P‖ := by
      rw [kappaSoftmax_def, chiScore_def]
      field_simp [hP_pos.ne']
    have hterm1 : ‖rowSoftmaxDeriv S (ΔS u)‖ ≤
        u * ((kappaSoftmax S P + c_gemm * chiScore Q K P) * ‖P‖) +
          softmaxDiffNorm P * |R_s u| := by
      calc
        ‖rowSoftmaxDeriv S (ΔS u)‖ ≤ softmaxDiffNorm P * ‖ΔS u‖ := hderiv
        _ ≤ softmaxDiffNorm P *
              (u * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ))) + |R_s u|) :=
            mul_le_mul_of_nonneg_left (hRs_bound' u hu) (softmaxDiffNorm_nonneg P)
        _ = u * (softmaxDiffNorm P * (‖S‖ + c_gemm * (‖Q‖ * ‖K‖ / Real.sqrt (d : ℝ)))) +
              softmaxDiffNorm P * |R_s u| := by ring
        _ = u * ((kappaSoftmax S P + c_gemm * chiScore Q K P) * ‖P‖) +
              softmaxDiffNorm P * |R_s u| := by rw [hcoeff]
    have hdecomp : perturbedAttnProbs Q K E_qk δ_div E_smx u - P =
        rowSoftmaxDeriv S (ΔS u) +
          (rowSoftmax (S + ΔS u) - P - rowSoftmaxDeriv S (ΔS u)) + E_smx u := by
      rw [perturbedAttnProbs_def]
      have hS : perturbedAttnScores Q K E_qk δ_div u = S + ΔS u := by dsimp [ΔS]; abel
      rw [hS]; abel
    have htri : ‖perturbedAttnProbs Q K E_qk δ_div E_smx u - P‖ ≤
        ‖rowSoftmaxDeriv S (ΔS u)‖ +
          ‖rowSoftmax (S + ΔS u) - P - rowSoftmaxDeriv S (ΔS u)‖ + ‖E_smx u‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsmx := hRsmx2_bound u hu
    rw [← hP_eq] at hsmx
    have hd_nn : 0 ≤ softmaxDiffNorm P := softmaxDiffNorm_nonneg P
    have hcs_nn : 0 ≤ c_smx := hc_smx
    have hRp_nn : 0 ≤ R_p u := by dsimp [R_p]; positivity
    rw [abs_of_nonneg hRp_nn]
    calc
      ‖perturbedAttnProbs Q K E_qk δ_div E_smx u - P‖
          ≤ ‖rowSoftmaxDeriv S (ΔS u)‖ +
              ‖rowSoftmax (S + ΔS u) - P - rowSoftmaxDeriv S (ΔS u)‖ + ‖E_smx u‖ := htri
      _ ≤ (u * ((kappaSoftmax S P + c_gemm * chiScore Q K P) * ‖P‖) +
              softmaxDiffNorm P * |R_s u|) +
              ‖rowSoftmax (S + ΔS u) - P - rowSoftmaxDeriv S (ΔS u)‖ +
              (c_smx * u * ‖P‖ + |R_smx2 u|) :=
            add_le_add (add_le_add hterm1 le_rfl) hsmx
      _ = u * ((c_smx + kappaSoftmax S P + c_gemm * chiScore Q K P) * ‖P‖) + R_p u := by
            dsimp [R_p]; ring
  · have ht1 : (fun u : ℝ ↦ softmaxDiffNorm P * |R_s u|) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 :=
      hRs_bigO.abs_left.const_mul_left (softmaxDiffNorm P)
    have hP_eq : P = rowSoftmax S := by dsimp [P]; rw [attnProbs_def]
    have ht2 : (fun u : ℝ ↦ ‖rowSoftmax (S + ΔS u) - P - rowSoftmaxDeriv S (ΔS u)‖)
        =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      simpa only [← hP_eq] using htaylor_bigO
    exact (ht1.add ht2).add hRsmx2_bigO.abs_left

/-- **Theorem 1 (`thm:attn`, eq. `\eqref{eq:attn-bound}`, absolute forward error)**:
under floating-point score GEMM/scaling, row-wise softmax kernel, and value-projection GEMM
error models, the finite-precision self-attention output
`perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u` satisfies
`‖perturbedAttnOutput ... u - attnOutput Q K V‖ ≤ u * ((c_smx + kappaSoftmax S P +
c_gemm * chiScore Q K P + c'_gemm) * ‖P‖ * Matrix.l2OpNorm V) + O(u²)`
(`Section 3.2`, `Appendix A.2`). -/
theorem self_attention_forward_error_abs {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (Q K V : Matrix (Fin n) (Fin d) ℝ)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (ΔP_gemm : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {c_gemm c_smx c'_gemm : ℝ}
    (hc_gemm : 0 ≤ c_gemm) (hc_smx : 0 ≤ c_smx) (hc'_gemm : 0 ≤ c'_gemm)
    (hEqk : ∃ R_qk : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_qk u‖ ≤ c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|) ∧
        R_qk =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hδ : ∀ u : ℝ, 0 ≤ u → |δ_div u| ≤ u)
    (hEsmx : ∃ R_smx : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax (perturbedAttnScores Q K E_qk δ_div u)‖ + |R_smx u|) ∧
        R_smx =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hΔP : ∃ R_γ : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ∀ i : Fin n,
        ‖WithLp.toLp 2 (ΔP_gemm u i)‖ ≤
          (c'_gemm * u + |R_γ u|) *
            ‖WithLp.toLp 2 (perturbedAttnProbs Q K E_qk δ_div E_smx u i)‖) ∧
        R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_abs : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - attnOutput Q K V‖ ≤
          u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
            c_gemm * chiScore Q K (attnProbs Q K) + c'_gemm) *
            ‖attnProbs Q K‖ * Matrix.l2OpNorm V) + |R_abs u|) ∧
      R_abs =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let P_tilde := perturbedAttnProbs Q K E_qk δ_div E_smx
  obtain ⟨R_p, hRp_bound, hRp_bigO⟩ :=
    self_attention_stage2_softmax hn hd Q K E_qk δ_div E_smx hc_gemm hc_smx hEqk hδ hEsmx
  have hP_diff_bigO :
      (fun u : ℝ ↦ ‖P_tilde u - attnProbs Q K‖) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u := by
    refine isBigO_id_of_le_linear_add_sq
      ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
        c_gemm * chiScore Q K (attnProbs Q K)) * ‖attnProbs Q K‖) (fun u hu ↦ ?_) hRp_bigO
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hRp_bound u hu
  obtain ⟨R_mv, hRmv_bound, hRmv_bigO⟩ :=
    gemm_output_forward_bound_varying P_tilde (attnProbs Q K) hP_diff_bigO V ΔP_gemm hc'_gemm hΔP
  let R_abs : ℝ → ℝ := fun u ↦ |R_p u| * Matrix.l2OpNorm V + |R_mv u|
  refine ⟨R_abs, fun u hu ↦ ?_, ?_⟩
  · have hdecomp : perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - attnOutput Q K V =
        (P_tilde u - attnProbs Q K) * V + ((P_tilde u + ΔP_gemm u) * V - P_tilde u * V) := by
      rw [perturbedAttnOutput_def, attnOutput_def, Matrix.sub_mul]
      dsimp [P_tilde]
      abel
    have htri : ‖perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - attnOutput Q K V‖ ≤
        ‖(P_tilde u - attnProbs Q K) * V‖ + ‖(P_tilde u + ΔP_gemm u) * V - P_tilde u * V‖ := by
      rw [hdecomp]; exact norm_add_le _ _
    have hterm1 : ‖(P_tilde u - attnProbs Q K) * V‖ ≤
        u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
          c_gemm * chiScore Q K (attnProbs Q K)) *
          ‖attnProbs Q K‖ * Matrix.l2OpNorm V) + |R_p u| * Matrix.l2OpNorm V := by
      calc
        ‖(P_tilde u - attnProbs Q K) * V‖ ≤ ‖P_tilde u - attnProbs Q K‖ * Matrix.l2OpNorm V :=
            frobenius_mul_l2OpNorm_le (P_tilde u - attnProbs Q K) V
        _ ≤ (u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
              c_gemm * chiScore Q K (attnProbs Q K)) * ‖attnProbs Q K‖) + |R_p u|) *
              Matrix.l2OpNorm V :=
            mul_le_mul_of_nonneg_right (hRp_bound u hu) (Matrix.l2OpNorm_nonneg V)
        _ = u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
              c_gemm * chiScore Q K (attnProbs Q K)) *
              ‖attnProbs Q K‖ * Matrix.l2OpNorm V) + |R_p u| * Matrix.l2OpNorm V := by ring
    have hterm2 := hRmv_bound u hu
    have hV_nn : 0 ≤ Matrix.l2OpNorm V := Matrix.l2OpNorm_nonneg V
    have hRabs_nn : 0 ≤ R_abs u := by dsimp [R_abs]; positivity
    rw [abs_of_nonneg hRabs_nn]
    calc
      ‖perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - attnOutput Q K V‖
          ≤ ‖(P_tilde u - attnProbs Q K) * V‖ +
              ‖(P_tilde u + ΔP_gemm u) * V - P_tilde u * V‖ := htri
      _ ≤ (u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
              c_gemm * chiScore Q K (attnProbs Q K)) *
              ‖attnProbs Q K‖ * Matrix.l2OpNorm V) + |R_p u| * Matrix.l2OpNorm V) +
              (u * (c'_gemm * ‖attnProbs Q K‖ * Matrix.l2OpNorm V) + |R_mv u|) :=
            add_le_add hterm1 hterm2
      _ = u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
            c_gemm * chiScore Q K (attnProbs Q K) + c'_gemm) *
            ‖attnProbs Q K‖ * Matrix.l2OpNorm V) + R_abs u := by
            dsimp [R_abs]; ring
  · have hp1 : (fun u : ℝ ↦ |R_p u| * Matrix.l2OpNorm V) =O[𝓝[≥] (0 : ℝ)] fun u ↦ u ^ 2 := by
      simpa [mul_comm] using hRp_bigO.abs_left.const_mul_left (Matrix.l2OpNorm V)
    exact hp1.add hRmv_bigO.abs_left

/-- **Theorem 1 (`thm:attn`, second display, relative forward error)**:
whenever `0 < ‖attnOutput Q K V‖`, dividing `self_attention_forward_error_abs` by
`‖attnOutput Q K V‖` yields
`‖perturbedAttnOutput ... u - attnOutput Q K V‖ / ‖attnOutput Q K V‖ ≤ u * ((c_smx +
kappaSoftmax S P + c_gemm * chiScore Q K P + c'_gemm) * kappaVal P V (attnOutput Q K V)) +
O(u²)`. -/
theorem self_attention_forward_error_rel {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (Q K V : Matrix (Fin n) (Fin d) ℝ) (hA_pos : 0 < ‖attnOutput Q K V‖)
    (E_qk : ℝ → Matrix (Fin n) (Fin n) ℝ) (δ_div : ℝ → ℝ)
    (E_smx : ℝ → Matrix (Fin n) (Fin n) ℝ) (ΔP_gemm : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {c_gemm c_smx c'_gemm : ℝ}
    (hc_gemm : 0 ≤ c_gemm) (hc_smx : 0 ≤ c_smx) (hc'_gemm : 0 ≤ c'_gemm)
    (hEqk : ∃ R_qk : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_qk u‖ ≤ c_gemm * u * ‖Q‖ * ‖K‖ + |R_qk u|) ∧
        R_qk =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hδ : ∀ u : ℝ, 0 ≤ u → |δ_div u| ≤ u)
    (hEsmx : ∃ R_smx : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax (perturbedAttnScores Q K E_qk δ_div u)‖ + |R_smx u|) ∧
        R_smx =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hΔP : ∃ R_γ : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ∀ i : Fin n,
        ‖WithLp.toLp 2 (ΔP_gemm u i)‖ ≤
          (c'_gemm * u + |R_γ u|) *
            ‖WithLp.toLp 2 (perturbedAttnProbs Q K E_qk δ_div E_smx u i)‖) ∧
        R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_rel : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - attnOutput Q K V‖ /
          ‖attnOutput Q K V‖ ≤
          u * ((c_smx + kappaSoftmax (attnScores Q K) (attnProbs Q K) +
            c_gemm * chiScore Q K (attnProbs Q K) + c'_gemm) *
            kappaVal (attnProbs Q K) V (attnOutput Q K V)) + |R_rel u|) ∧
      R_rel =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  obtain ⟨R_abs, hRabs_bound, hRabs_bigO⟩ :=
    self_attention_forward_error_abs hn hd Q K V E_qk δ_div E_smx ΔP_gemm
      hc_gemm hc_smx hc'_gemm hEqk hδ hEsmx hΔP
  refine ⟨fun u ↦ R_abs u / ‖attnOutput Q K V‖, fun u hu ↦ ?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right (hRabs_bound u hu) hA_pos.le
    rw [add_div, mul_div_assoc] at hdiv
    have hrem_eq : |R_abs u| / ‖attnOutput Q K V‖ = |R_abs u / ‖attnOutput Q K V‖| := by
      rw [abs_div, abs_of_pos hA_pos]
    rw [hrem_eq] at hdiv
    refine hdiv.trans_eq ?_
    rw [kappaVal_def]
    ring
  · simpa [div_eq_mul_inv, mul_comm] using
      hRabs_bigO.const_mul_left (1 / ‖attnOutput Q K V‖)

/-- Concrete `Fin 2 × Fin 2` non-vacuity witness for `self_attention_forward_error_abs` and
`self_attention_forward_error_rel` with nonzero `Q`, `K`, `V`, `A = attnOutput Q K V`, strictly
positive sensitivity coefficients, and nontrivial perturbed outputs
`perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u ≠ A` for all `u > 0`. -/
theorem exists_nontrivial_self_attention_error :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S := attnScores Q K
    let P := attnProbs Q K
    let A := attnOutput Q K V
    ∃ (E_qk : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δ_div : ℝ → ℝ)
      (E_smx : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ΔP_gemm : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Q ≠ 0 ∧ K ≠ 0 ∧ V ≠ 0 ∧ A ≠ 0 ∧ 0 < ‖A‖ ∧
      0 < kappaSoftmax S P ∧ 0 < chiScore Q K P ∧ 0 < kappaVal P V A ∧
      (∀ u : ℝ, 0 < u → perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u ≠ A) ∧
      (∃ R_abs : ℝ → ℝ,
        (∀ u : ℝ, 0 ≤ u →
          ‖perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - A‖ ≤
            u * ((1 + kappaSoftmax S P + 1 * chiScore Q K P + 1) *
              ‖P‖ * Matrix.l2OpNorm V) + |R_abs u|) ∧
        R_abs =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) ∧
      (∃ R_rel : ℝ → ℝ,
        (∀ u : ℝ, 0 ≤ u →
          ‖perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u - A‖ / ‖A‖ ≤
            u * ((1 + kappaSoftmax S P + 1 * chiScore Q K P + 1) *
              kappaVal P V A) + |R_rel u|) ∧
        R_rel =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S := attnScores Q K
  let P := attnProbs Q K
  let A := attnOutput Q K V
  let E_qk : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ u • (Q * Kᵀ)
  let δ_div : ℝ → ℝ := fun u ↦ u
  let E_smx : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ u • rowSoftmax (perturbedAttnScores Q K E_qk δ_div u)
  let ΔP_gemm : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ u • perturbedAttnProbs Q K E_qk δ_div E_smx u
  have hQ_ne : Q ≠ 0 := one_ne_zero
  have hK_ne : K ≠ 0 := one_ne_zero
  have hV_ne : V ≠ 0 := one_ne_zero
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_sq_eq_sum, Real.sq_sqrt (by norm_num), Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp; norm_num
  have hS_norm : ‖S‖ = 1 := by
    have hS_eq : S = (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [S]
      rw [attnScores_def]
      simp [Q, K]
    rw [hS_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_one]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt2]
  have hP_pos : 0 < ‖P‖ := attnProbs_frobenius_norm_pos (by norm_num) Q K
  have hA_eq : A = P := by
    dsimp [A, P]
    rw [attnOutput_def]
    simp [V]
  have hA_pos : 0 < ‖A‖ := by
    rw [hA_eq]
    exact hP_pos
  have hA_ne : A ≠ 0 := norm_pos_iff.mp hA_pos
  have hd_smx_pos : 0 < softmaxDiffNorm P := by
    have hp_pos : ∀ j : Fin 2, 0 < P 0 j := fun j ↦
      Finset.softmax_pos Finset.univ_nonempty (attnScores Q K 0) j
    have hp_sum : ∑ j : Fin 2, P 0 j = 1 := sum_attnProbs_eq_one (by norm_num) Q K 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hqf_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, x.ofLp i * softmaxJac (P 0) i j * x.ofLp j := by
      rw [(softmaxJac_quadForm hp_sum x.ofLp).1, (softmaxJac_quadForm hp_sum x.ofLp).2,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : x.ofLp 0 = 1 := rfl
      have h1 : x.ofLp 1 = 0 := rfl
      rw [h0, h1]
      nlinarith [hp_pos 0, hp_pos 1]
    have hjac_pos : 0 < Matrix.l2OpNorm (softmaxJac (P 0)) := by
      by_contra hle
      have h0 : Matrix.l2OpNorm (softmaxJac (P 0)) = 0 :=
        le_antisymm (not_lt.mp hle) (Matrix.l2OpNorm_nonneg _)
      have hmat0 : softmaxJac (P 0) = 0 := (Matrix.l2OpNorm_eq_zero_iff _).mp h0
      rw [hmat0] at hqf_pos
      simp at hqf_pos
    exact lt_of_lt_of_le hjac_pos (l2OpNorm_softmaxJac_row_le_softmaxDiffNorm P 0)
  have hkappa_smx : 0 < kappaSoftmax S P := by
    rw [kappaSoftmax_def, hS_norm]
    exact mul_pos (div_pos zero_lt_one hP_pos) hd_smx_pos
  have hchi_score : 0 < chiScore Q K P := by
    rw [chiScore_def]
    have hQ_norm : ‖Q‖ = Real.sqrt 2 := hnorm_one
    rw [hQ_norm]
    exact mul_pos (div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_pos.mpr (by norm_num)))
      (mul_pos hP_pos (Real.sqrt_pos.mpr (by norm_num)))) hd_smx_pos
  have hkappa_val : 0 < kappaVal P V A := by
    rw [kappaVal_def, show Matrix.l2OpNorm V = 1 from by simp [V]]
    exact div_pos (mul_pos hP_pos zero_lt_one) hA_pos
  have hEqk : ∃ R_qk : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_qk u‖ ≤ 1 * u * ‖Q‖ * ‖K‖ + |R_qk u|) ∧
        R_qk =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
    refine ⟨fun _ ↦ 0, fun u hu ↦ ?_, Asymptotics.isBigO_zero _ _⟩
    have hmul_le : ‖Q * Kᵀ‖ ≤ ‖Q‖ * ‖K‖ := by
      calc
        ‖Q * Kᵀ‖ ≤ ‖Q‖ * Matrix.l2OpNorm Kᵀ := frobenius_mul_l2OpNorm_le Q Kᵀ
        _ ≤ ‖Q‖ * ‖Kᵀ‖ := mul_le_mul_of_nonneg_left (l2OpNorm_le_frobenius Kᵀ) (norm_nonneg Q)
        _ = ‖Q‖ * ‖K‖ := by rw [frobenius_norm_transpose]
    rw [abs_zero, add_zero]
    calc
      ‖E_qk u‖ = u * ‖Q * Kᵀ‖ := by
          dsimp [E_qk]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
      _ ≤ u * (‖Q‖ * ‖K‖) := mul_le_mul_of_nonneg_left hmul_le hu
      _ = 1 * u * ‖Q‖ * ‖K‖ := by ring
  have hδ : ∀ u : ℝ, 0 ≤ u → |δ_div u| ≤ u := fun u hu ↦ by
    dsimp [δ_div]; rw [abs_of_nonneg hu]
  have hEsmx : ∃ R_smx : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u →
        ‖E_smx u‖ ≤ 1 * u * ‖rowSoftmax (perturbedAttnScores Q K E_qk δ_div u)‖ + |R_smx u|) ∧
        R_smx =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
    refine ⟨fun _ ↦ 0, fun u hu ↦ ?_, Asymptotics.isBigO_zero _ _⟩
    dsimp only [E_smx]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, abs_zero, add_zero]; linarith
  have hΔP : ∃ R_γ : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ∀ i : Fin 2,
        ‖WithLp.toLp 2 (ΔP_gemm u i)‖ ≤
          (1 * u + |R_γ u|) *
            ‖WithLp.toLp 2 (perturbedAttnProbs Q K E_qk δ_div E_smx u i)‖) ∧
        R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
    refine ⟨fun _ ↦ 0, fun u hu i ↦ ?_, Asymptotics.isBigO_zero _ _⟩
    dsimp only [ΔP_gemm]
    let P_u := perturbedAttnProbs Q K E_qk δ_div E_smx u
    change ‖WithLp.toLp 2 (fun j : Fin 2 ↦ (u • P_u) i j)‖ ≤ _
    rw [show WithLp.toLp 2 (fun j : Fin 2 ↦ (u • P_u) i j) =
      u • WithLp.toLp 2 (P_u i) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hu, abs_zero, add_zero]; linarith
  have hne : ∀ u : ℝ, 0 < u → perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u ≠ A := by
    intro u hu heq
    have hrow :
        ∑ j : Fin 2, perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u 0 j =
          ∑ j : Fin 2, A 0 j := by
      rw [heq]
    have hA_sum : ∑ j : Fin 2, A 0 j = 1 := by
      rw [hA_eq]; exact sum_attnProbs_eq_one (by norm_num) Q K 0
    have hAt_sum :
        ∑ j : Fin 2, perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u 0 j = (1 + u) ^ 2 := by
      let S_u := perturbedAttnScores Q K E_qk δ_div u
      let P_u := perturbedAttnProbs Q K E_qk δ_div E_smx u
      have hmat :
          perturbedAttnOutput Q K V E_qk δ_div E_smx ΔP_gemm u =
            (1 + u) ^ 2 • rowSoftmax S_u := by
        have hP : P_u = (1 + u) • rowSoftmax S_u := by
          dsimp [P_u, S_u, E_smx]
          rw [perturbedAttnProbs_def, add_smul, one_smul]
        have hadd : P_u + ΔP_gemm u = (1 + u) ^ 2 • rowSoftmax S_u := by
          dsimp [ΔP_gemm, P_u]
          calc
            P_u + u • P_u = (1 : ℝ) • P_u + u • P_u := by rw [one_smul]
            _ = (1 + u) • P_u := by rw [← add_smul]
            _ = (1 + u) • ((1 + u) • rowSoftmax S_u) := by rw [hP]
            _ = (1 + u) ^ 2 • rowSoftmax S_u := by rw [smul_smul, sq]
        rw [perturbedAttnOutput_def]
        change (P_u + ΔP_gemm u) * V = _
        rw [hadd, show V = 1 from rfl, Matrix.mul_one]
      rw [hmat]
      simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        sum_rowSoftmax_eq_one S_u 0, mul_one]
    rw [hAt_sum, hA_sum] at hrow
    nlinarith
  exact ⟨E_qk, δ_div, E_smx, ΔP_gemm, hQ_ne, hK_ne, hV_ne, hA_ne, hA_pos,
    hkappa_smx, hchi_score, hkappa_val, hne,
    self_attention_forward_error_abs (by norm_num) (by norm_num) Q K V E_qk δ_div E_smx ΔP_gemm
      zero_le_one zero_le_one zero_le_one hEqk hδ hEsmx hΔP,
    self_attention_forward_error_rel (by norm_num) (by norm_num) Q K V hA_pos E_qk δ_div E_smx
      ΔP_gemm zero_le_one zero_le_one zero_le_one hEqk hδ hEsmx hΔP⟩

end Theorem1SelfAttention

end Papers.arxiv_2510_21770
