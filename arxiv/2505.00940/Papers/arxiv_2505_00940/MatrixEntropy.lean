module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.BregmanDiv
public import Papers.arxiv_2505_00940.OperatorNorms
public import TauCeti.Analysis.Matrix.Entropy

/-!
# Matrix Negative Entropy, Matrix KL Geometry, Fantope Range, and Smoothness

This module formalizes the matrix negative-entropy mirror map $\psi_1(M) = \mathrm{Tr}(M \log M)$,
matrix Kullback-Leibler Bregman divergence $D_{\psi_1}$, its equivalence to
`Matrix.vonNeumannEntropy` and `Matrix.relativeEntropy`, the Fantope range bound
$R_{\mathcal{F}^k}^2 = k \log(d/k)$, and the block smoothness $(0, \rho_{\max}, \rho_{\max}, 0)$
of `stablePcaMinimaxObj` from Section 3.2, Appendix A.4, Appendix B.8, and Appendix C.6
(Lemma 8) of Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`):

1. **Matrix negative entropy and Fantope range**: `matrixNegEntropy`,
   `matrixNegEntropy_eq_neg_vonNeumannEntropy`, `convexOn_matrixNegEntropy`,
   `matrixNegEntropy_nonpos_of_mem_fantope`, `matrixNegEntropy_rankKProjector_eq_zero`,
   `matrixNegEntropy_ge_of_mem_fantope`, `matrixNegEntropy_initFantopeMatrix`, and
   `matrixNegEntropy_fantope_range_eq`.
2. **Matrix KL divergence and Bregman equivalence**: `matrixKLDiv`,
   `matrixKLDiv_eq_relativeEntropy_toReal`, `matrixNegEntropyGrad`,
   `matrixKLDiv_eq_bregmanDiv`, `matrixKLDiv_nonneg`, and `matrixKLDiv_initFantopeMatrix_le`.
3. **Block smoothness of `stablePcaMinimaxObj`**: `stablePcaGradM`, `stablePcaGradOmega`,
   `stablePcaMinimaxObj_sub_left_eq`, `stablePcaMinimaxObj_sub_right_eq`,
   `abs_traceInner_stablePcaGradM_sub_le`, `abs_traceInner_stablePcaGradM_sub_le_of_isSymm`, and
   `abs_sum_stablePcaGradOmega_sub_mul_le`.

Strong convexity of `matrixNegEntropy` on $\mathcal{F}^1$ and $\mathcal{F}^k$ is formalized in
`Papers.arxiv_2505_00940.MatrixEntropyConvexity`.

## Main declarations

- `Papers.arxiv_2505_00940.matrixNegEntropy`,
  `Papers.arxiv_2505_00940.matrixKLDiv`: matrix negative entropy and matrix KL divergence.
- `Papers.arxiv_2505_00940.matrixNegEntropy_fantope_range_eq`,
  `Papers.arxiv_2505_00940.matrixKLDiv_initFantopeMatrix_le`: exact Fantope entropy range
  $R_{\mathcal{F}^k}^2 = k \log(d/k)$ and KL range bound from `initFantopeMatrix d k`.
- `Papers.arxiv_2505_00940.stablePcaGradM`,
  `Papers.arxiv_2505_00940.stablePcaGradOmega`,
  `Papers.arxiv_2505_00940.abs_traceInner_stablePcaGradM_sub_le`,
  `Papers.arxiv_2505_00940.abs_traceInner_stablePcaGradM_sub_le_of_isSymm`,
  `Papers.arxiv_2505_00940.abs_sum_stablePcaGradOmega_sub_mul_le`: partial gradients and
  $(0, \rho_{\max}, \rho_{\max}, 0)$-block smoothness of `stablePcaMinimaxObj`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (Bregman divergences) and Appendix A.4 (preliminary definitions):
    `matrixNegEntropy`, `matrixKLDiv`, `matrixNegEntropyGrad`, `matrixKLDiv_eq_bregmanDiv`.
  - Section 3.2 (minimax saddle objective), Appendix B.8 (Lemma 8, line 2416), and Appendix C.6
    (proof of Lemma 8, line 3159): Fantope range and block smoothness.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set
open scoped BigOperators Matrix

/-! ### 1. Matrix Negative Entropy, von Neumann Bridge, and Fantope Range -/

section MatrixNegEntropy

/-- Matrix negative entropy $\psi_1(M) = \mathrm{Tr}(M \log M)$ on $\mathbb{R}^{d \times d}$ with
convention $0 \log 0 = 0$. -/
@[expose]
noncomputable def matrixNegEntropy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (cfc (fun x : ℝ ↦ x * Real.log x) M).trace

/-- Definitional equation for `matrixNegEntropy`. -/
theorem matrixNegEntropy_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixNegEntropy M = (cfc (fun x : ℝ ↦ x * Real.log x) M).trace :=
  rfl

/-- Equivalence between `matrixNegEntropy` and `-Matrix.vonNeumannEntropy`. -/
theorem matrixNegEntropy_eq_neg_vonNeumannEntropy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixNegEntropy M = -M.vonNeumannEntropy := by
  rw [matrixNegEntropy_def, Matrix.vonNeumannEntropy_def, RCLike.re_to_real,
    Real.negMulLog_eq_neg, cfc_neg, Matrix.trace_neg, neg_neg]

@[simp, grind =]
theorem matrixNegEntropy_zero {d : ℕ} :
    matrixNegEntropy (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [matrixNegEntropy_eq_neg_vonNeumannEntropy, Matrix.vonNeumannEntropy_zero, neg_zero]

@[simp, grind =]
theorem matrixNegEntropy_one {d : ℕ} :
    matrixNegEntropy (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [matrixNegEntropy_eq_neg_vonNeumannEntropy, Matrix.vonNeumannEntropy_one, neg_zero]

/-- Spectral eigenvalue sum formula for `matrixNegEntropy` on Hermitian matrices. -/
theorem matrixNegEntropy_eq_sum_eigenvalues {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) :
    matrixNegEntropy M = ∑ i : Fin d, hM.eigenvalues i * Real.log (hM.eigenvalues i) := by
  rw [matrixNegEntropy_def, hM.trace_cfc]
  rfl

/-- Matrix product trace identity `matrixNegEntropy M = (M * cfc Real.log M).trace` for
Hermitian matrices. -/
theorem matrixNegEntropy_eq_trace_mul_cfc_log {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) :
    matrixNegEntropy M = (M * cfc Real.log M).trace := by
  rw [matrixNegEntropy_def, hM.mul_cfc]

/-- Convexity of `matrixNegEntropy` on the positive-semidefinite cone. -/
theorem convexOn_matrixNegEntropy {d : ℕ} :
    ConvexOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef} matrixNegEntropy := by
  have hconv :
      ConvexOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef}
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦ -M.vonNeumannEntropy) :=
    Matrix.concaveOn_vonNeumannEntropy.neg
  simpa only [← matrixNegEntropy_eq_neg_vonNeumannEntropy] using hconv

/-- Every eigenvalue of `M ∈ fantope d k` lies in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) (i : Fin d) :
    0 ≤ (isHermitian_of_mem_fantope hM).eigenvalues i ∧
      (isHermitian_of_mem_fantope hM).eigenvalues i ≤ 1 := by
  let hMh := isHermitian_of_mem_fantope hM
  refine ⟨hM.1.eigenvalues_nonneg i, ?_⟩
  let v : Fin d → ℝ := (hMh.eigenvectorBasis i).ofLp
  have hv_norm1 : ‖hMh.eigenvectorBasis i‖ = 1 := hMh.eigenvectorBasis.norm_eq_one i
  have hv_dot : dotProduct v v = 1 := by
    have hsq : ‖hMh.eigenvectorBasis i‖ ^ 2 = ∑ r : Fin d, (v r) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (hMh.eigenvectorBasis i)
    rw [hv_norm1, one_pow] at hsq
    simpa [dotProduct, sq] using hsq.symm
  have hMv : M *ᵥ v = hMh.eigenvalues i • v := hMh.mulVec_eigenvectorBasis i
  have hq := hM.2.1.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hMv, dotProduct_sub,
    dotProduct_smul, hv_dot, smul_eq_mul, mul_one] at hq
  linarith

/-- On `fantope d k`, matrix negative entropy is nonpositive: $\psi_1(M) \le 0$. -/
theorem matrixNegEntropy_nonpos_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : matrixNegEntropy M ≤ 0 := by
  rw [matrixNegEntropy_eq_sum_eigenvalues (isHermitian_of_mem_fantope hM)]
  refine sum_nonpos fun i _ ↦ ?_
  have hi := eigenvalues_mem_Icc_of_mem_fantope hM i
  exact Real.mul_log_nonpos hi.1 hi.2

/-- Every rank-`k` orthogonal projector has zero matrix negative entropy: $\psi_1(P) = 0$. -/
theorem matrixNegEntropy_rankKProjector_eq_zero {d k : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rankKProjectors d k) : matrixNegEntropy P = 0 := by
  let hPh := isHermitian_of_mem_rankKProjectors hP
  have hidem : P * P = P := mul_self_of_mem_rankKProjectors hP
  rw [matrixNegEntropy_eq_sum_eigenvalues hPh]
  refine sum_eq_zero fun i _ ↦ ?_
  let v : Fin d → ℝ := (hPh.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hPh.eigenvectorBasis.norm_eq_one i
    have hzero : hPh.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hPv : P *ᵥ v = hPh.eigenvalues i • v := hPh.mulVec_eigenvectorBasis i
  have hsq : hPh.eigenvalues i • v = (hPh.eigenvalues i * hPh.eigenvalues i) • v := by
    calc hPh.eigenvalues i • v
      _ = P *ᵥ v := hPv.symm
      _ = (P * P) *ᵥ v := by rw [hidem]
      _ = P *ᵥ (P *ᵥ v) := (Matrix.mulVec_mulVec v P P).symm
      _ = P *ᵥ (hPh.eigenvalues i • v) := by rw [hPv]
      _ = hPh.eigenvalues i • (P *ᵥ v) := Matrix.mulVec_smul P (hPh.eigenvalues i) v
      _ = hPh.eigenvalues i • (hPh.eigenvalues i • v) := by rw [hPv]
      _ = (hPh.eigenvalues i * hPh.eigenvalues i) • v := smul_smul _ _ _
  have heig_sq : hPh.eigenvalues i = hPh.eigenvalues i * hPh.eigenvalues i :=
    smul_left_injective ℝ hv_ne hsq
  have h01 : hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
    have hfac : hPh.eigenvalues i * (hPh.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact value of `matrixNegEntropy` at the uniform Fantope initializer
`initFantopeMatrix d k = (k / d) • I_d`: for `0 < d`, $\psi_1(\frac{k}{d} I_d) = k \log(k/d)$. -/
theorem matrixNegEntropy_initFantopeMatrix {d k : ℕ} (hd : 0 < d) :
    matrixNegEntropy (initFantopeMatrix d k) = (k : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [matrixNegEntropy_eq_neg_vonNeumannEntropy, initFantopeMatrix_def,
    Matrix.isHermitian_one.vonNeumannEntropy_smul, Matrix.vonNeumannEntropy_one, mul_zero,
    zero_add, Real.negMulLog_eq_neg, Matrix.trace_one, Fintype.card_fin, RCLike.natCast_re]
  field_simp [hd0]

/-- Lower bound for `matrixNegEntropy` on `fantope d k`: for `0 < d` and `k ≤ d`,
$k \log(k/d) \le \psi_1(M)$. -/
theorem matrixNegEntropy_ge_of_mem_fantope {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    (k : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) ≤ matrixNegEntropy M := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hM0 : M = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hM.1).mp (by simpa using hM.2.2)
    subst hM0
    simp
  · have hc_pos : 0 < (k : ℝ) / (d : ℝ) :=
      div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hd)
    have hinit_mem := initFantopeMatrix_mem_fantope hd hk
    have hrel := hM.1.relativeEntropy_nonneg hinit_mem.1 (hM.2.2.trans hinit_mem.2.2.symm)
    rw [initFantopeMatrix_def, (isHermitian_of_mem_fantope hM).relativeEntropy_smul_one hc_pos.ne',
      ← EReal.coe_zero, EReal.coe_le_coe_iff, ← matrixNegEntropy_eq_neg_vonNeumannEntropy,
      RCLike.re_to_real, hM.2.2] at hrel
    linarith

/-- Matrix negative-entropy oscillation bound on `fantope d k`: for `0 < d`, `k ≤ d`, and
`M, M' ∈ fantope d k`, $\psi_1(M) - \psi_1(M') \le k \log(d/k)$. -/
theorem matrixNegEntropy_range_le {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) (hM' : M' ∈ fantope d k) :
    matrixNegEntropy M - matrixNegEntropy M' ≤ (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) := by
  have hle0 := matrixNegEntropy_nonpos_of_mem_fantope hM
  have hge := matrixNegEntropy_ge_of_mem_fantope hd hk hM'
  have hlog : -(k : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) = (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) := by
    rw [← inv_div (d : ℝ) (k : ℝ), Real.log_inv]
    ring
  linarith

/-- Maximum of `matrixNegEntropy` over `fantope d k` is `0` (`k ≤ d`). -/
theorem sSup_matrixNegEntropy_fantope {d k : ℕ} (hk : k ≤ d) :
    sSup (matrixNegEntropy '' fantope d k) = 0 := by
  obtain ⟨P, hP⟩ := (rankKProjectors_nonempty_iff d k).mpr hk
  have hP_fan : P ∈ fantope d k := rankKProjectors_subset_fantope d k hP
  refine IsGreatest.csSup_eq ⟨⟨P, hP_fan, matrixNegEntropy_rankKProjector_eq_zero hP⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact matrixNegEntropy_nonpos_of_mem_fantope hM

/-- Minimum of `matrixNegEntropy` over `fantope d k` is $k \log(k/d)$ (`0 < d`, `k ≤ d`). -/
theorem sInf_matrixNegEntropy_fantope {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    sInf (matrixNegEntropy '' fantope d k) = (k : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) := by
  refine IsLeast.csInf_eq
    ⟨⟨initFantopeMatrix d k, initFantopeMatrix_mem_fantope hd hk,
      matrixNegEntropy_initFantopeMatrix hd⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact matrixNegEntropy_ge_of_mem_fantope hd hk hM

/-- **Fantope negative-entropy range identity** (`\label{lem: stablepca_condition_verify}`):
for `0 < d` and `k ≤ d`,
$R_{\mathcal{F}^k}^2 = \sup_{M \in \mathcal{F}^k} \psi_1(M) - \inf_{M \in \mathcal{F}^k} \psi_1(M)
= k \log(d/k)$. -/
theorem matrixNegEntropy_fantope_range_eq {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    sSup (matrixNegEntropy '' fantope d k) - sInf (matrixNegEntropy '' fantope d k) =
      (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) := by
  rw [sSup_matrixNegEntropy_fantope hk, sInf_matrixNegEntropy_fantope hd hk, zero_sub,
    ← inv_div (d : ℝ) (k : ℝ), Real.log_inv, mul_neg, neg_neg]

end MatrixNegEntropy

/-! ### 2. Matrix KL Divergence, Bregman Equivalence, and Klein Nonnegativity -/

section MatrixKLAndBregman

/-- Matrix Kullback-Leibler divergence
$D_{\psi_1}(M, M') = \mathrm{Tr}(M (\log M - \log M'))$ on $\mathbb{R}^{d \times d}$. -/
@[expose]
noncomputable def matrixKLDiv {d : ℕ} (M M' : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (M * (cfc Real.log M - cfc Real.log M')).trace

/-- Definitional equation for `matrixKLDiv`. -/
theorem matrixKLDiv_def {d : ℕ} (M M' : Matrix (Fin d) (Fin d) ℝ) :
    matrixKLDiv M M' = (M * (cfc Real.log M - cfc Real.log M')).trace :=
  rfl

@[simp, grind =]
theorem matrixKLDiv_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixKLDiv M M = 0 := by
  simp [matrixKLDiv_def]

/-- Under the kernel support condition $\ker(M') \subseteq \ker(M)$, `M.relativeEntropy M'`
equals `(matrixKLDiv M M' : EReal)`. -/
theorem relativeEntropy_eq_coe_matrixKLDiv {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hker : LinearMap.ker M'.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    M.relativeEntropy M' = (matrixKLDiv M M' : EReal) := by
  rw [Matrix.relativeEntropy_of_ker_le hker, matrixKLDiv_def, RCLike.re_to_real]

/-- Under the kernel support condition $\ker(M') \subseteq \ker(M)$, `matrixKLDiv M M'` equals
`(M.relativeEntropy M').toReal`. -/
theorem matrixKLDiv_eq_relativeEntropy_toReal {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hker : LinearMap.ker M'.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    matrixKLDiv M M' = (M.relativeEntropy M').toReal := by
  rw [relativeEntropy_eq_coe_matrixKLDiv hker, EReal.toReal_coe]

/-- When `M'.PosDef`, `matrixKLDiv M M'` equals `(M.relativeEntropy M').toReal`. -/
theorem matrixKLDiv_eq_relativeEntropy_toReal_of_posDef {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM' : M'.PosDef) :
    matrixKLDiv M M' = (M.relativeEntropy M').toReal := by
  rw [Matrix.relativeEntropy_of_posDef hM', matrixKLDiv_def, RCLike.re_to_real, EReal.toReal_coe]

/-- Formal matrix gradient $\nabla\psi_1(M) = \log M + I_d$ of `matrixNegEntropy`. -/
@[expose]
noncomputable def matrixNegEntropyGrad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  cfc Real.log M + 1

/-- Definitional equation for `matrixNegEntropyGrad`. -/
theorem matrixNegEntropyGrad_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixNegEntropyGrad M = cfc Real.log M + 1 :=
  rfl

/-- `matrixNegEntropyGrad M` is always symmetric. -/
theorem isSymm_matrixNegEntropyGrad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (matrixNegEntropyGrad M).IsSymm := by
  have hcfc : (cfc Real.log M).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M))
  rw [matrixNegEntropyGrad_def]
  exact hcfc.add Matrix.isSymm_one

/-- General Bregman identity for `matrixNegEntropy` and `matrixNegEntropyGrad` on symmetric
matrices:
$D_{\psi_1,\mathrm{Breg}}(M, M') = D_{\psi_1}(M, M') - (\mathrm{Tr}(M) - \mathrm{Tr}(M'))$. -/
theorem bregmanDiv_matrixNegEntropy_eq {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hM' : M'.IsSymm) :
    bregmanDiv traceInner matrixNegEntropy matrixNegEntropyGrad M M' =
      matrixKLDiv M M' - (M.trace - M'.trace) := by
  have hMh := Matrix.isHermitian_iff_isSymm.mpr hM
  have hMh' := Matrix.isHermitian_iff_isSymm.mpr hM'
  rw [bregmanDiv_def, matrixKLDiv_def, matrixNegEntropy_eq_trace_mul_cfc_log hMh,
    matrixNegEntropy_eq_trace_mul_cfc_log hMh',
    traceInner_eq_trace_mul_of_isSymm (isSymm_matrixNegEntropyGrad M') (M - M'),
    matrixNegEntropyGrad_def, add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm (cfc Real.log M') M, Matrix.trace_mul_comm (cfc Real.log M') M']
  ring

/-- **Equivalence between matrix KL divergence and Bregman divergence of negative entropy** for
symmetric matrices of equal trace. -/
theorem matrixKLDiv_eq_bregmanDiv {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (hM' : M'.IsSymm) (htr : M.trace = M'.trace) :
    bregmanDiv traceInner matrixNegEntropy matrixNegEntropyGrad M M' = matrixKLDiv M M' := by
  rw [bregmanDiv_matrixNegEntropy_eq hM hM', htr, sub_self, sub_zero]

/-- On `fantope d k`, `bregmanDiv traceInner matrixNegEntropy matrixNegEntropyGrad M M'` equals
`matrixKLDiv M M'`. -/
theorem matrixKLDiv_eq_bregmanDiv_of_mem_fantope {d k : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) (hM' : M' ∈ fantope d k) :
    bregmanDiv traceInner matrixNegEntropy matrixNegEntropyGrad M M' = matrixKLDiv M M' :=
  matrixKLDiv_eq_bregmanDiv (isSymm_of_mem_fantope hM) (isSymm_of_mem_fantope hM')
    (hM.2.2.trans hM'.2.2.symm)

/-- **Klein's inequality** in `matrixKLDiv` form: for positive-semidefinite `M, M'` with
$\ker(M') \subseteq \ker(M)$, $\mathrm{Tr}(M) - \mathrm{Tr}(M') \le D_{\psi_1}(M, M')$. -/
theorem trace_sub_le_matrixKLDiv {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hM' : M'.PosSemidef)
    (hker : LinearMap.ker M'.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    M.trace - M'.trace ≤ matrixKLDiv M M' := by
  have h := hM.re_trace_sub_trace_le_relativeEntropy hM'
  rwa [relativeEntropy_eq_coe_matrixKLDiv hker, RCLike.re_to_real, EReal.coe_le_coe_iff] at h

/-- **Nonnegativity of matrix KL divergence** for equal-trace positive-semidefinite matrices under
the kernel support condition. -/
theorem matrixKLDiv_nonneg {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hM' : M'.PosSemidef) (htr : M.trace = M'.trace)
    (hker : LinearMap.ker M'.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    0 ≤ matrixKLDiv M M' := by
  have h := trace_sub_le_matrixKLDiv hM hM' hker
  linarith

/-- Nonnegativity of `matrixKLDiv M M'` for equal-trace matrices with `M.PosSemidef` and
`M'.PosDef`. -/
theorem matrixKLDiv_nonneg_of_posDef {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hM' : M'.PosDef) (htr : M.trace = M'.trace) :
    0 ≤ matrixKLDiv M M' := by
  refine matrixKLDiv_nonneg hM hM'.posSemidef htr ?_
  rw [LinearMap.ker_eq_bot.mpr hM'.mulVec_injective]
  exact bot_le

/-- Exact matrix KL divergence from `M ∈ fantope d k` to `initFantopeMatrix d k`:
$D_{\psi_1}(M, \frac{k}{d} I_d) = \psi_1(M) - k \log(k/d)$. -/
theorem matrixKLDiv_initFantopeMatrix_eq {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    matrixKLDiv M (initFantopeMatrix d k) =
      matrixNegEntropy M - (k : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hM0 : M = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hM.1).mp (by simpa using hM.2.2)
    subst hM0
    simp [initFantopeMatrix_def]
  · have hc_pos : 0 < (k : ℝ) / (d : ℝ) :=
      div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hd)
    have hpd := initFantopeMatrix_posDef hk0 hk
    have h0 : (matrixKLDiv M (initFantopeMatrix d k) : EReal) =
        M.relativeEntropy (initFantopeMatrix d k) := by
      rw [Matrix.relativeEntropy_of_posDef hpd, matrixKLDiv_def, RCLike.re_to_real]
    have h1 :
        (matrixKLDiv M (initFantopeMatrix d k) : EReal) =
          ((-M.vonNeumannEntropy - Real.log ((k : ℝ) / (d : ℝ)) * M.trace : ℝ) : EReal) := by
      rw [h0, initFantopeMatrix_def]
      simpa only [RCLike.re_to_real] using
        (isHermitian_of_mem_fantope hM).relativeEntropy_smul_one hc_pos.ne'
    rw [EReal.coe_eq_coe_iff, ← matrixNegEntropy_eq_neg_vonNeumannEntropy, hM.2.2, mul_comm] at h1
    exact h1

/-- **Fantope KL range bound from the uniform initializer**
(`\label{lem: stablepca_condition_verify}`): for `0 < d`, `k ≤ d`, and `M ∈ fantope d k`,
$D_{\psi_1}(M, \frac{k}{d} I_d) \le k \log(d/k)$. -/
theorem matrixKLDiv_initFantopeMatrix_le {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    matrixKLDiv M (initFantopeMatrix d k) ≤ (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) := by
  rw [matrixKLDiv_initFantopeMatrix_eq hd hk hM]
  have hle0 := matrixNegEntropy_nonpos_of_mem_fantope hM
  have hlog : -(k : ℝ) * Real.log ((k : ℝ) / (d : ℝ)) = (k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) := by
    rw [← inv_div (d : ℝ) (k : ℝ), Real.log_inv]
    ring
  linarith

end MatrixKLAndBregman

/-! ### 3. Block Smoothness of `stablePcaMinimaxObj` (`\label{lem: stablepca_condition_verify}`) -/

section StablePCABlockSmoothness

/-- Partial gradient of `stablePcaMinimaxObj` with respect to $M$:
$\nabla_M f(M, \omega) = -\Sigma(\omega) = -\sum_{l=1}^L \omega_l \Sigma^{(l)}$. -/
@[expose]
def stablePcaGradM {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (_M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -weightedCov Sigma ω

/-- Definitional equation for `stablePcaGradM`. -/
theorem stablePcaGradM_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    stablePcaGradM Sigma M ω = -weightedCov Sigma ω :=
  rfl

/-- Partial gradient of `stablePcaMinimaxObj` with respect to $\omega$:
$(\nabla_\omega f(M, \omega))_l = -\langle \Sigma^{(l)}, M\rangle$. -/
@[expose]
noncomputable def stablePcaGradOmega {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (_ω : Fin L → ℝ) : Fin L → ℝ :=
  fun l ↦ -traceInner (Sigma l) M

/-- Definitional equation for `stablePcaGradOmega`. -/
theorem stablePcaGradOmega_def {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    stablePcaGradOmega Sigma M ω = fun l ↦ -traceInner (Sigma l) M :=
  rfl

@[simp, grind =]
theorem stablePcaGradOmega_apply {L d : ℕ} (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) (l : Fin L) :
    stablePcaGradOmega Sigma M ω l = -traceInner (Sigma l) M :=
  rfl

/-- First-order linearity / convexity identity of `stablePcaMinimaxObj` in $M$:
$f(M', \omega) - f(M, \omega) = \langle \nabla_M f(M', \omega), M' - M\rangle$. -/
theorem stablePcaMinimaxObj_sub_left_eq {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M M' : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) :
    stablePcaMinimaxObj Sigma M' ω - stablePcaMinimaxObj Sigma M ω =
      traceInner (stablePcaGradM Sigma M' ω) (M' - M) := by
  rw [stablePcaMinimaxObj_def, stablePcaMinimaxObj_def, stablePcaGradM_def,
    traceInner_neg_left, traceInner_sub_right]
  ring

/-- First-order linearity / concavity identity of `stablePcaMinimaxObj` in $\omega$:
$f(M, \omega) - f(M, \omega') = -\langle \nabla_\omega f(M, \omega'), \omega' - \omega\rangle$. -/
theorem stablePcaMinimaxObj_sub_right_eq {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (ω ω' : Fin L → ℝ) :
    stablePcaMinimaxObj Sigma M ω - stablePcaMinimaxObj Sigma M ω' =
      -∑ l : Fin L, stablePcaGradOmega Sigma M ω' l * (ω' l - ω l) := by
  simp only [stablePcaMinimaxObj_eq_neg_sum, stablePcaGradOmega_apply, neg_mul, sum_neg_distrib,
    neg_neg]
  rw [sub_neg_eq_add, neg_add_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  ring

/-- Zero self-smoothness ($\beta_{11} = 0$) for `stablePcaGradM`: `stablePcaGradM` is independent
of $M$. -/
theorem stablePcaGradM_sub_eq_zero_of_omega_eq {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin L → ℝ) :
    stablePcaGradM Sigma M₁ ω - stablePcaGradM Sigma M₂ ω = 0 := by
  simp [stablePcaGradM_def]

/-- Zero self-smoothness ($\beta_{22} = 0$) for `stablePcaGradOmega`: `stablePcaGradOmega` is
independent of $\omega$. -/
theorem stablePcaGradOmega_sub_eq_zero_of_mat_eq {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (ω₁ ω₂ : Fin L → ℝ) :
    stablePcaGradOmega Sigma M ω₁ - stablePcaGradOmega Sigma M ω₂ = 0 := by
  simp [stablePcaGradOmega_def]

/-- **$(0, \rho_{\max})$-block smoothness of $\nabla_M f(M, \omega)$**
(`\label{lem: stablepca_condition_verify}`): for any symmetric $dM$,
$|\langle \nabla_M f(M_1, \omega_1) - \nabla_M f(M_2, \omega_2), dM\rangle| \le
\rho_{\max} \|\omega_1 - \omega_2\|_1 \|dM\|_*$. -/
theorem abs_traceInner_stablePcaGradM_sub_le {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ)
    (ω₁ ω₂ : Fin L → ℝ) {dM : Matrix (Fin d) (Fin d) ℝ} (hdM : dM.IsSymm) :
    |traceInner (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂) dM| ≤
      maxSourceOpNorm Sigma * (∑ l : Fin L, |ω₁ l - ω₂ l|) * dM.traceNorm := by
  have hsub :
      stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂ =
        -weightedCov Sigma (ω₁ - ω₂) := by
    rw [stablePcaGradM_def, stablePcaGradM_def, weightedCov_def, weightedCov_def,
      weightedCov_def]
    ext i j
    simp [Matrix.sum_apply, sub_mul, sum_sub_distrib]
    ring
  rw [hsub, traceInner_neg_left, abs_neg, traceInner_weightedCov_left]
  calc |∑ l : Fin L, (ω₁ - ω₂) l * traceInner (Sigma l) dM|
    _ ≤ ∑ l : Fin L, |(ω₁ - ω₂) l * traceInner (Sigma l) dM| := abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin L, |ω₁ l - ω₂ l| * |traceInner (Sigma l) dM| := by
      refine sum_congr rfl fun l _ ↦ ?_
      rw [Pi.sub_apply, abs_mul]
    _ ≤ ∑ l : Fin L, |ω₁ l - ω₂ l| * (maxSourceOpNorm Sigma * dM.traceNorm) := by
      refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_traceInner_le_spectralNorm_mul_traceNorm (Sigma l) hdM).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_le_maxSourceOpNorm Sigma l)
          dM.traceNorm_nonneg)
    _ = (∑ l : Fin L, |ω₁ l - ω₂ l|) * (maxSourceOpNorm Sigma * dM.traceNorm) :=
      (sum_mul _ _ _).symm
    _ = maxSourceOpNorm Sigma * (∑ l : Fin L, |ω₁ l - ω₂ l|) * dM.traceNorm := by ring

/-- **$(0, \rho_{\max})$-block smoothness of $\nabla_M f(M, \omega)$ for arbitrary perturbations**
whenever each source matrix $\Sigma^{(l)}$ is symmetric:
$|\langle \nabla_M f(M_1, \omega_1) - \nabla_M f(M_2, \omega_2), dM\rangle| \le
\rho_{\max} \|\omega_1 - \omega_2\|_1 \|dM\|_*$. -/
theorem abs_traceInner_stablePcaGradM_sub_le_of_isSymm {L d : ℕ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ l : Fin L, (Sigma l).IsSymm)
    (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) (ω₁ ω₂ : Fin L → ℝ)
    (dM : Matrix (Fin d) (Fin d) ℝ) :
    |traceInner (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂) dM| ≤
      maxSourceOpNorm Sigma * (∑ l : Fin L, |ω₁ l - ω₂ l|) * dM.traceNorm := by
  let dMsym : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (dM + dMᵀ)
  have hdMsym : dMsym.IsSymm := by
    rw [Matrix.IsSymm]
    ext i j
    simp [dMsym, add_comm]
  have htr_sym :
      traceInner (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂) dM =
        traceInner (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂) dMsym := by
    have hgrad_sym : (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂).IsSymm := by
      rw [stablePcaGradM_def, stablePcaGradM_def]
      exact (isSymm_weightedCov hSigma ω₁).neg.sub (isSymm_weightedCov hSigma ω₂).neg
    have htr_t :
        traceInner (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂) dMᵀ =
          traceInner (stablePcaGradM Sigma M₁ ω₁ - stablePcaGradM Sigma M₂ ω₂) dM := by
      rw [traceInner_eq_trace_mul_of_isSymm hgrad_sym dMᵀ,
        traceInner_eq_trace_mul_of_isSymm hgrad_sym dM, ← Matrix.trace_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose, hgrad_sym.eq, Matrix.trace_mul_comm]
    dsimp [dMsym]
    rw [traceInner_smul_right, traceInner_add_right, htr_t]
    ring
  have hdMsym_norm : dMsym.traceNorm ≤ dM.traceNorm := by
    dsimp [dMsym]
    rw [Matrix.traceNorm_smul, Real.norm_of_nonneg (by positivity)]
    have hadd := Matrix.traceNorm_add_le dM dMᵀ
    have htr_tn : dMᵀ.traceNorm = dM.traceNorm := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.traceNorm_conjTranspose dM
    rw [htr_tn] at hadd
    linarith
  have hcoeff_nn : 0 ≤ maxSourceOpNorm Sigma * (∑ l : Fin L, |ω₁ l - ω₂ l|) := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · exact mul_nonneg (maxSourceOpNorm_nonneg hL Sigma) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [htr_sym]
  exact (abs_traceInner_stablePcaGradM_sub_le Sigma M₁ M₂ ω₁ ω₂ hdMsym).trans
    (mul_le_mul_of_nonneg_left hdMsym_norm hcoeff_nn)

/-- **$(\rho_{\max}, 0)$-block smoothness of $\nabla_\omega f(M, \omega)$**
(`\label{lem: stablepca_condition_verify}`): whenever $M_1 - M_2$ is symmetric,
$|\langle \nabla_\omega f(M_1, \omega_1) - \nabla_\omega f(M_2, \omega_2), d\omega\rangle| \le
\rho_{\max} \|M_1 - M_2\|_* \|d\omega\|_1$. -/
theorem abs_sum_stablePcaGradOmega_sub_mul_le {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (hM : (M₁ - M₂).IsSymm) (ω₁ ω₂ dω : Fin L → ℝ) :
    |∑ l : Fin L, (stablePcaGradOmega Sigma M₁ ω₁ l - stablePcaGradOmega Sigma M₂ ω₂ l) *
        dω l| ≤
      maxSourceOpNorm Sigma * (M₁ - M₂).traceNorm * (∑ l : Fin L, |dω l|) := by
  have hpoint :
      ∀ l : Fin L,
        (stablePcaGradOmega Sigma M₁ ω₁ l - stablePcaGradOmega Sigma M₂ ω₂ l) * dω l =
          (-traceInner (Sigma l) (M₁ - M₂)) * dω l := by
    intro l
    rw [stablePcaGradOmega_apply, stablePcaGradOmega_apply, traceInner_sub_right]
    ring
  simp_rw [hpoint]
  calc |∑ l : Fin L, -traceInner (Sigma l) (M₁ - M₂) * dω l|
    _ ≤ ∑ l : Fin L, |-traceInner (Sigma l) (M₁ - M₂) * dω l| := abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin L, |traceInner (Sigma l) (M₁ - M₂)| * |dω l| := by
      refine sum_congr rfl fun l _ ↦ ?_
      rw [abs_mul, abs_neg]
    _ ≤ ∑ l : Fin L, (maxSourceOpNorm Sigma * (M₁ - M₂).traceNorm) * |dω l| := by
      refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_traceInner_le_spectralNorm_mul_traceNorm (Sigma l) hM).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_le_maxSourceOpNorm Sigma l)
          (M₁ - M₂).traceNorm_nonneg)
    _ = maxSourceOpNorm Sigma * (M₁ - M₂).traceNorm * (∑ l : Fin L, |dω l|) :=
      (mul_sum _ _ _).symm

end StablePCABlockSmoothness

end Papers.arxiv_2505_00940
