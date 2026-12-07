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

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Papers.arxiv_2505_00940.MatrixEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strong Convexity of Matrix Negative Entropy on the Fantope

This module formalizes the strong convexity of the matrix negative-entropy mirror map
$\psi_1(M) = \mathrm{Tr}(M \log M)$ with respect to the Schatten-$1$ (nuclear) norm
`Matrix.traceNorm` on $\mathcal{F}^1$ and $\mathcal{F}^k$ (Lemma 8) from Wang, Liu, Lei, Bach, and
Guo (`arXiv:2505.00940v3`):

1. **Logarithmic-mean / arithmetic-mean and Hessian bounds**: `two_div_add_le_dslope_log_add_one`
   and `traceSpectralHessianCLM_mul_log_ge_traceNorm_sq`.
2. **Strong convexity on $\mathcal{F}^1$**:
   `matrixKLDiv_ge_half_traceNorm_sq_of_posDef_trace_one` via second-order Taylor remainder along
   matrix line segments, `matrixKLDiv_ge_half_traceNorm_sq_of_trace_one` via convex
   regularization, and `matrixKLDiv_ge_quarter_traceNorm_sq_of_trace_one`.
3. **Rescaling to $\mathcal{F}^k$ and definiteness**: `matrixKLDiv_smul_left_right`,
   `matrixKLDiv_ge_traceNorm_sq_of_mem_fantope`, `matrixKLDiv_strongConvex_fantope`, and
   `matrixKLDiv_eq_zero_iff_of_mem_fantope`.

## Main declarations

- `Papers.arxiv_2505_00940.traceSpectralHessianCLM_mul_log_ge_traceNorm_sq`: Hessian lower
  bound $\|H\|_*^2 \le D^2 \Phi_{x \log x}(C)(H, H)$ at positive-definite trace-1 matrices.
- `Papers.arxiv_2505_00940.matrixKLDiv_ge_half_traceNorm_sq_of_trace_one`,
  `Papers.arxiv_2505_00940.matrixKLDiv_ge_quarter_traceNorm_sq_of_trace_one`:
  $\frac{1}{2}$-strong convexity on $\mathcal{F}^1$.
- `Papers.arxiv_2505_00940.matrixKLDiv_ge_traceNorm_sq_of_mem_fantope`,
  `Papers.arxiv_2505_00940.matrixKLDiv_strongConvex_fantope`: $\frac{1}{2k}$-strong convexity of
  matrix negative entropy on $\mathcal{F}^k$ with respect to `Matrix.traceNorm`.
- `Papers.arxiv_2505_00940.matrixKLDiv_eq_zero_iff_of_mem_fantope`: definiteness of
  `matrixKLDiv` on $\mathcal{F}^k$ for positive-definite references.

## Source correspondence

- `main.tex`:
  - Appendix B.8 (Lemma 8) and Appendix C.6 (proof of Lemma 8): all strong convexity results.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real Set Topology
open scoped BigOperators Matrix

/-! ### 1. Strong Convexity on $\mathcal{F}^1$ and $\mathcal{F}^k$ (`\label{eq:bubeck_trace1_sc}`)
-/

section MatrixEntropyStrongConvexity

private lemma one_sub_inv_le_log_of_pos {t : ℝ} (ht : 0 < t) : 1 - t⁻¹ ≤ Real.log t := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  linarith

private lemma two_mul_sub_one_le_add_one_mul_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) ≤ (t + 1) * Real.log t := by
  let h : ℝ → ℝ := fun u ↦ (u + 1) * Real.log u - 2 * (u - 1)
  let h' : ℝ → ℝ := fun u ↦ Real.log u + (u + 1) * u⁻¹ - 2
  have hh_deriv : ∀ u > (0 : ℝ), HasDerivAt h (h' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.ne'
    have hmul :
        HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.log x)
          (1 * Real.log u + (u + 1) * u⁻¹) u :=
      ((hasDerivAt_id u).add_const 1).mul (Real.hasDerivAt_log hu0)
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1)) (2 * 1) u :=
      ((hasDerivAt_id u).sub_const 1).const_mul 2
    simpa [h, h'] using hmul.fun_sub hlin
  have hh_deriv_nonneg : ∀ u > (0 : ℝ), 0 ≤ h' u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.ne'
    have h1 : (u + 1) * u⁻¹ = 1 + u⁻¹ := by
      field_simp [hu0]
    have hlog := one_sub_inv_le_log_of_pos hu
    dsimp [h']
    rw [h1]
    linarith
  have hh_mono : MonotoneOn h (Ici (1 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Ici (1 : ℝ)) ?_ ?_ ?_
    · intro u hu
      exact (hh_deriv u (zero_lt_one.trans_le hu)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hh_deriv u (zero_lt_one.trans hu)).hasDerivWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact hh_deriv_nonneg u (zero_lt_one.trans hu)
  have hh1 : h 1 = 0 := by simp [h]
  have hle := hh_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [hh1] at hle
  dsimp [h] at hle
  linarith

/-- Logarithmic-mean / arithmetic-mean inequality: for $a, b > 0$,
$\frac{2}{a + b} \le \mathrm{dslope}(\log + 1, a, b)$. -/
theorem two_div_add_le_dslope_log_add_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 / (a + b) ≤ dslope (fun x : ℝ ↦ Real.log x + 1) a b := by
  have helper : ∀ {x y : ℝ}, 0 < x → x < y →
      2 / (x + y) ≤ (Real.log y - Real.log x) / (y - x) := by
    intro x y hx hxy
    have h1t : 1 ≤ y / x := (one_le_div hx).mpr hxy.le
    have h2 := two_mul_sub_one_le_add_one_mul_log h1t
    have hlog_div : Real.log (y / x) = Real.log y - Real.log x :=
      Real.log_div (hx.trans hxy).ne' hx.ne'
    rw [hlog_div] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 hx.le
    have hx0 : x ≠ 0 := hx.ne'
    have hlhs : x * (2 * (y / x - 1)) = 2 * (y - x) := by
      field_simp [hx0]
    have hrhs : x * ((y / x + 1) * (Real.log y - Real.log x)) =
        (x + y) * (Real.log y - Real.log x) := by
      field_simp [hx0]
      ring
    rw [hlhs, hrhs] at hmul
    have hxy_pos : 0 < x + y := add_pos hx (hx.trans hxy)
    have hdiff_pos : 0 < y - x := sub_pos.mpr hxy
    rw [div_le_div_iff₀ hxy_pos hdiff_pos]
    simpa only [mul_comm (Real.log y - Real.log x)] using hmul
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [dslope_of_ne _ hab.ne', slope_def_field]
    simpa only [add_sub_add_right_eq_sub] using helper ha hab
  · have hd : HasDerivAt (fun x : ℝ ↦ Real.log x + 1) a⁻¹ a :=
      (Real.hasDerivAt_log ha.ne').add_const 1
    rw [dslope_same, hd.deriv]
    have h2 : 2 / (a + a) = a⁻¹ := by
      field_simp [ha.ne']
      ring
    rw [h2]
  · rw [dslope_of_ne _ hba.ne, slope_def_field]
    have hswap : (Real.log b + 1 - (Real.log a + 1)) / (b - a) =
        (Real.log a - Real.log b) / (a - b) := by
      have hne1 : b - a ≠ 0 := sub_ne_zero.mpr hba.ne
      have hne2 : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      field_simp [hne1, hne2]
      ring
    rw [hswap, add_comm a b]
    exact helper hb hba

private lemma dslope_deriv_mul_log_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dslope (deriv (fun x : ℝ ↦ x * Real.log x)) a b =
      dslope (fun x : ℝ ↦ Real.log x + 1) a b := by
  rcases eq_or_ne a b with rfl | hne
  · have hev : deriv (fun x : ℝ ↦ x * Real.log x) =ᶠ[𝓝 a] fun x : ℝ ↦ Real.log x + 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
      exact Real.deriv_mul_log (Set.mem_Ioi.mp hx).ne'
    rw [dslope_same, dslope_same, hev.deriv_eq]
  · rw [dslope_of_ne _ hne.symm, dslope_of_ne _ hne.symm, slope_def_field, slope_def_field,
      Real.deriv_mul_log ha.ne', Real.deriv_mul_log hb.ne']

/-- **Hessian–nuclear-norm Cauchy–Schwarz bound** at a positive-definite trace-1 matrix `C`:
for any symmetric perturbation `H`,
$\|H\|_*^2 \le D^2\Phi_{x \log x}(C)(H, H)$. -/
theorem traceSpectralHessianCLM_mul_log_ge_traceNorm_sq {d : ℕ}
    {C : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hC : (C : Matrix (Fin d) (Fin d) ℝ).PosDef)
    (hCtr : (C : Matrix (Fin d) (Fin d) ℝ).trace = 1)
    (H : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    (H : Matrix (Fin d) (Fin d) ℝ).traceNorm ^ 2 ≤
      Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ x * Real.log x) C H H := by
  let hCh : (C : Matrix (Fin d) (Fin d) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr C.2
  let U : Matrix (Fin d) (Fin d) ℝ := ↑hCh.eigenvectorUnitary
  let lam : Fin d → ℝ := hCh.eigenvalues
  let Hmat : Matrix (Fin d) (Fin d) ℝ := (H : Matrix (Fin d) (Fin d) ℝ)
  have hH_symm : Hmat.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2)
  have hlam_pos : ∀ i : Fin d, 0 < lam i := hC.eigenvalues_pos
  have hlam_sum : ∑ i : Fin d, lam i = 1 := by
    simpa [lam] using hCh.trace_eq_sum_eigenvalues.symm.trans hCtr
  let M : Matrix (Fin d) (Fin d) ℝ := Uᵀ * Hmat * U
  have hM_symm : M.IsSymm := by
    dsimp [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH_symm.eq, ← Matrix.mul_assoc]
  have hhess_ge :
      ∑ i : Fin d, ∑ j : Fin d, (2 / (lam i + lam j)) * (M i j) ^ 2 ≤
        Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ x * Real.log x) C H H := by
    rw [Matrix.traceSpectralHessianCLM_self_real_eq_sum]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    have hdsl := (two_div_add_le_dslope_log_add_one (hlam_pos i) (hlam_pos j)).trans_eq
      (dslope_deriv_mul_log_eq (hlam_pos i) (hlam_pos j)).symm
    exact mul_le_mul_of_nonneg_right hdsl (sq_nonneg _)
  obtain ⟨Z, hZ_orth, hZ_symm, hZH_psd⟩ := hH_symm.exists_isSymm_orthogonal_mul_posSemidef
  have hZZt : Z * Zᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hZ_orth
  have hZ_unit : Z ∈ Matrix.unitaryGroup (Fin d) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hZZt
  have hZ_norm_eq : (Z * Hmat).trace = Hmat.traceNorm := by
    rw [← hZH_psd.traceNorm_eq_trace_real]
    exact Matrix.traceNorm_unitary_mul ⟨Z, hZ_unit⟩ Hmat
  let W : Matrix (Fin d) (Fin d) ℝ := Uᵀ * Z * U
  have hW_symm : W.IsSymm := by
    dsimp [W]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hZ_symm.eq, ← Matrix.mul_assoc]
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hCh.eigenvectorUnitary
  have hW_row : ∀ i : Fin d, ∑ j : Fin d, (W i j) ^ 2 ≤ 1 := by
    have hUtU : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hCh.eigenvectorUnitary
    have hWWt : W * Wᵀ = 1 := by
      calc W * Wᵀ
        _ = (Uᵀ * Z * U) * (Uᵀ * Zᵀ * U) := by
            simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Uᵀ * (Z * (U * Uᵀ) * Zᵀ) * U := by
            simp [Matrix.mul_assoc]
        _ = Uᵀ * (Z * Zᵀ) * U := by
            rw [hUUt, Matrix.mul_one]
        _ = 1 := by
            rw [hZZt, Matrix.mul_one, hUtU]
    intro i
    have hii : (W * Wᵀ) i i = 1 := by rw [hWWt, Matrix.one_apply_eq]
    have hsum : ∑ j : Fin d, (W i j) ^ 2 = (W * Wᵀ) i i := by
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, sq]
    rw [hsum, hii]
  have hWM_tr : Hmat.traceNorm = ∑ i : Fin d, ∑ j : Fin d, W i j * M i j := by
    have hconj : (W * M).trace = (Z * Hmat).trace := by
      have hmul : W * M = Uᵀ * (Z * Hmat) * U := by
        calc Uᵀ * Z * U * (Uᵀ * Hmat * U)
          _ = Uᵀ * (Z * (U * Uᵀ) * Hmat) * U := by simp [Matrix.mul_assoc]
          _ = Uᵀ * (Z * Hmat) * U := by rw [hUUt, Matrix.mul_one]
      rw [hmul, Matrix.trace_mul_comm (Uᵀ * (Z * Hmat)) U, ← Matrix.mul_assoc, hUUt,
        Matrix.one_mul]
    rw [← hZ_norm_eq, ← hconj, Matrix.trace]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun j _ ↦ by rw [hM_symm.apply i j]
  let a : Fin d × Fin d → ℝ := fun p ↦ Real.sqrt ((lam p.1 + lam p.2) / 2) * W p.1 p.2
  let b : Fin d × Fin d → ℝ := fun p ↦ Real.sqrt (2 / (lam p.1 + lam p.2)) * M p.1 p.2
  have hprod : ∑ p : Fin d × Fin d, a p * b p = Hmat.traceNorm := by
    rw [hWM_tr, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hden_pos : 0 < (lam i + lam j) / 2 := by
      linarith [hlam_pos i, hlam_pos j]
    have hinv_eq : 2 / (lam i + lam j) = ((lam i + lam j) / 2)⁻¹ := by
      field_simp
    calc a (i, j) * b (i, j)
      _ = (Real.sqrt ((lam i + lam j) / 2) * Real.sqrt ((lam i + lam j) / 2)⁻¹) *
            (W i j * M i j) := by
          dsimp [a, b]
          rw [hinv_eq]
          ring
      _ = W i j * M i j := by
          rw [← Real.sqrt_mul hden_pos.le, mul_inv_cancel₀ hden_pos.ne', Real.sqrt_one, one_mul]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d)) a b
  rw [hprod] at hcs
  have ha_sq : ∑ p : Fin d × Fin d, (a p) ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hrew : (∑ i : Fin d, ∑ j : Fin d, (a (i, j)) ^ 2) =
        (1 / 2 : ℝ) * (∑ i : Fin d, lam i * ∑ j : Fin d, (W i j) ^ 2) +
          (1 / 2 : ℝ) * (∑ j : Fin d, lam j * ∑ i : Fin d, (W j i) ^ 2) := by
      have h1 : ∀ i j : Fin d, (a (i, j)) ^ 2 =
          (1 / 2 : ℝ) * (lam i * (W i j) ^ 2) + (1 / 2 : ℝ) * (lam j * (W j i) ^ 2) := by
        intro i j
        have hpos : 0 ≤ (lam i + lam j) / 2 := by linarith [hlam_pos i, hlam_pos j]
        dsimp [a]
        rw [mul_pow, Real.sq_sqrt hpos, hW_symm.apply i j]
        ring
      simp_rw [h1, sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun i j : Fin d ↦ lam j * (W j i) ^ 2)]
      simp_rw [← mul_sum]
    have hrow_sum : ∑ i : Fin d, lam i * ∑ j : Fin d, (W i j) ^ 2 ≤ 1 := by
      calc ∑ i : Fin d, lam i * ∑ j : Fin d, (W i j) ^ 2
        _ ≤ ∑ i : Fin d, lam i * 1 :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hW_row i) (hlam_pos i).le
        _ = 1 := by simp [hlam_sum]
    rw [hrew]
    linarith
  have hb_sq : ∑ p : Fin d × Fin d, (b p) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (2 / (lam i + lam j)) * (M i j) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hpos : 0 ≤ 2 / (lam i + lam j) := by
      have := add_pos (hlam_pos i) (hlam_pos j)
      positivity
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt hpos]
  have hb_nonneg : 0 ≤ ∑ p : Fin d × Fin d, (b p) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle1 : Hmat.traceNorm ^ 2 ≤ ∑ p : Fin d × Fin d, (b p) ^ 2 := by
    calc Hmat.traceNorm ^ 2
      _ ≤ (∑ p : Fin d × Fin d, (a p) ^ 2) * ∑ p : Fin d × Fin d, (b p) ^ 2 := hcs
      _ ≤ 1 * ∑ p : Fin d × Fin d, (b p) ^ 2 :=
        mul_le_mul_of_nonneg_right ha_sq hb_nonneg
      _ = ∑ p : Fin d × Fin d, (b p) ^ 2 := one_mul _
  exact hle1.trans (hb_sq.le.trans hhess_ge)

private lemma posDef_add_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.add hB.isHermitian) fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx) (hB.dotProduct_mulVec_nonneg x)

private lemma posDef_convex_comb {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • B + t • A).PosDef := by
  rcases ht0.eq_or_lt with rfl | ht0_pos
  · simpa using hB
  · rcases ht1.eq_or_lt with rfl | ht1_lt
    · simpa using hA
    · exact posDef_add_posSemidef (hB.smul (sub_pos.mpr ht1_lt))
        (hA.smul ht0_pos).posSemidef

/-- Second-order Taylor identity and strong convexity for `matrixKLDiv A B` when `A.PosDef`,
`B.PosDef`, and `A.trace = B.trace = 1`. -/
theorem matrixKLDiv_ge_half_traceNorm_sq_of_posDef_trace_one {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAtr : A.trace = 1) (hBtr : B.trace = 1) :
    (1 / 2 : ℝ) * (A - B).traceNorm ^ 2 ≤ matrixKLDiv A B := by
  let f : ℝ → ℝ := fun x ↦ x * Real.log x
  have hf2 : ContDiffOn ℝ 2 f (Ioi (0 : ℝ)) :=
    contDiffOn_id.mul (contDiffOn_id.log fun _ hx ↦ (mem_Ioi.mp hx).ne')
  have hf1 : ContDiffOn ℝ 1 f (Ioi (0 : ℝ)) := hf2.of_le (by norm_num)
  let Asa : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := ⟨A, hA.isHermitian.isSelfAdjoint⟩
  let Bsa : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := ⟨B, hB.isHermitian.isSelfAdjoint⟩
  let Hsa : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := Asa - Bsa
  let γ : ℝ → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := fun t ↦ Bsa + t • Hsa
  have hγ_coe : ∀ t : ℝ, (γ t : Matrix (Fin d) (Fin d) ℝ) = (1 - t) • B + t • A := by
    intro t
    change B + t • (A - B) = (1 - t) • B + t • A
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hγ_pd : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : Matrix (Fin d) (Fin d) ℝ).PosDef := fun t ht ↦ by
    rw [hγ_coe t]
    exact posDef_convex_comb hA hB ht.1 ht.2
  have hγ_spec : ∀ t ∈ Icc (0 : ℝ) 1,
      spectrum ℝ (γ t : Matrix (Fin d) (Fin d) ℝ) ⊆ Ioi (0 : ℝ) := by
    intro t ht
    have hpd := hγ_pd t ht
    rw [hpd.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hpd.eigenvalues_pos i
  let L : ℝ →L[ℝ] selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    { toFun := fun t ↦ t • Hsa
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun r x ↦ by simp [smul_smul]
      cont := Continuous.subtype_mk (continuous_id.smul continuous_const) _ }
  have hL : ∀ t : ℝ, HasFDerivAt γ L t := fun t ↦ by
    refine ⟨?_⟩
    have hsub : (fun p : ℝ × ℝ ↦ γ p.1 - γ p.2 - L (p.1 - p.2)) = 0 := by
      funext p
      dsimp [γ, L]
      ext i j
      simp
      ring
    rw [hsub]
    exact Asymptotics.IsLittleOTVS.zero _ _
  let φ : ℝ → ℝ := fun t ↦ Matrix.traceSpectralFun f (γ t)
  let φ' : ℝ → ℝ := fun t ↦ Matrix.traceSpectralGradCLM f (γ t) Hsa
  let φ'' : ℝ → ℝ := fun t ↦ Matrix.traceSpectralHessianCLM f (γ t) Hsa Hsa
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hf := Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hf1
      (hγ_spec t ht)
    have hc : HasFDerivAt φ ((Matrix.traceSpectralGradCLM f (γ t)).comp L) t := by
      open scoped Matrix.Norms.Frobenius in
      exact hf.comp t (hL t)
    simpa [φ, φ', L] using hc.hasDerivAt
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hsp := Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      (hf2.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)) (hγ_spec t ht)
    let trH : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      { toFun := fun X ↦ (X * (Hsa : Matrix (Fin d) (Fin d) ℝ)).trace
        map_add' := fun _ _ ↦ by simp [add_mul]
        map_smul' := fun _ _ ↦ by simp
        cont := by unfold Matrix.trace; fun_prop }
    have hcomp : HasFDerivAt (fun x ↦ trH (Matrix.spectralFun (deriv f) (γ x)))
        ((trH.comp (Matrix.daleckiiKreinCLM (deriv f) (γ t))).comp L) t := by
      open scoped Matrix.Norms.Frobenius in
      exact (trH.hasFDerivAt.comp (γ t) hsp).comp t (hL t)
    simpa [φ', φ'', trH, L, Matrix.traceSpectralGradCLM_apply,
      Matrix.traceSpectralHessianCLM_apply] using hcomp.hasDerivAt
  let F : ℝ → ℝ := fun t ↦ φ 1 - φ t - (1 - t) * φ' t
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (-(1 - t) * φ'' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ ↦ φ 1 - φ x) (-φ' t) t := (hφ_deriv t ht).const_sub (φ 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * φ' x) ((-1) * φ' t + (1 - t) * φ'' t) t :=
      ((hasDerivAt_id t).const_sub 1).mul (hφ'_deriv t ht)
    convert h1.fun_sub h2 using 1
    ring
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-2 * (1 - t)) t := by
    intro t
    convert ((hasDerivAt_id t).const_sub 1).fun_pow 2 using 1
    · rfl
    · dsimp only [id_eq]
      norm_num
  have hFc : ContinuousOn F (Icc 0 1) :=
    fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 1) := by
    dsimp [G]
    fun_prop
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun t ↦ -(1 - t) * φ'' t)
    zero_lt_one hFc (fun t ht ↦ hF_deriv t (Ioo_subset_Icc_self ht)) G (fun t ↦ -2 * (1 - t))
    hGc (fun t _ ↦ hG_deriv t)
  have hF1 : F 1 = 0 := by simp [F]
  have hG0 : G 0 = 1 := by simp [G]
  have hG1 : G 1 = 0 := by simp [G]
  have hc_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
  have hF0_eq : F 0 = (1 / 2 : ℝ) * φ'' c := by
    rw [hG1, hG0, hF1] at hratio
    have hmul : (1 - c) * φ'' c = (1 - c) * (2 * F 0) := by linarith
    have h2 : φ'' c = 2 * F 0 := mul_left_cancel₀ hc_ne hmul
    linarith
  have hφ1_eq : φ 1 = matrixNegEntropy A := by
    simp [φ, γ, Asa, Bsa, Hsa, matrixNegEntropy_def, f]
  have hφ0_eq : φ 0 = matrixNegEntropy B := by
    simp [φ, γ, Bsa, matrixNegEntropy_def, f]
  have hφ'0_eq : φ' 0 = traceInner (matrixNegEntropyGrad B) (A - B) := by
    have hcfc_deriv : cfc (deriv f) B = matrixNegEntropyGrad B := by
      rw [matrixNegEntropyGrad_def]
      have h1 : cfc (fun x : ℝ ↦ Real.log x + 1) B = cfc Real.log B + 1 := by
        rw [cfc_add _ _ _ (B.finite_real_spectrum.continuousOn _)
          (B.finite_real_spectrum.continuousOn _),
          cfc_const_one ℝ B hB.isHermitian.isSelfAdjoint]
      rw [← h1]
      refine cfc_congr fun x hx ↦ ?_
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact Real.deriv_mul_log (hB.eigenvalues_pos i).ne'
    have hγ0 : γ 0 = Bsa := by simp [γ]
    change Matrix.traceSpectralGradCLM f (γ 0) Hsa = _
    rw [hγ0, Matrix.traceSpectralGradCLM_apply]
    change (cfc (deriv f) B * (A - B)).trace = _
    rw [hcfc_deriv, traceInner_eq_trace_mul_of_isSymm (isSymm_matrixNegEntropyGrad B) (A - B)]
  have hF0_kl : F 0 = matrixKLDiv A B := by
    have hbreg :
        bregmanDiv traceInner matrixNegEntropy matrixNegEntropyGrad A B = matrixKLDiv A B :=
      matrixKLDiv_eq_bregmanDiv (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
        (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian) (hAtr.trans hBtr.symm)
    rw [← hbreg, bregmanDiv_def]
    dsimp [F]
    rw [hφ1_eq, hφ0_eq, sub_zero, one_mul, hφ'0_eq]
  have hC_pd : (γ c : Matrix (Fin d) (Fin d) ℝ).PosDef := hγ_pd c (Ioo_subset_Icc_self hc)
  have hC_tr : (γ c : Matrix (Fin d) (Fin d) ℝ).trace = 1 := by
    rw [hγ_coe c, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, hAtr, hBtr]
    ring
  have hhess := traceSpectralHessianCLM_mul_log_ge_traceNorm_sq hC_pd hC_tr Hsa
  change (A - B).traceNorm ^ 2 ≤ φ'' c at hhess
  rw [← hF0_kl, hF0_eq]
  linarith

/-- **$\frac{1}{2}$-strong convexity on $\mathcal{F}^1$ (`\label{eq:bubeck_trace1_sc}`)**:
for any $X, Y \in \mathcal{F}^1$ with $Y \succ 0$,
$\frac{1}{2} \|X - Y\|_*^2 \le D_{\psi_1}(X, Y)$. -/
theorem matrixKLDiv_ge_half_traceNorm_sq_of_trace_one {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℝ} (hX : X ∈ fantope d 1) (hY : Y ∈ fantope d 1)
    (hY_pd : Y.PosDef) :
    (1 / 2 : ℝ) * (X - Y).traceNorm ^ 2 ≤ matrixKLDiv X Y := by
  have hkey : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (1 / 2 : ℝ) * (1 - ε) * (X - Y).traceNorm ^ 2 ≤ matrixKLDiv X Y := by
    intro ε hε
    let Xε : Matrix (Fin d) (Fin d) ℝ := (1 - ε) • X + ε • Y
    have hXε_fan : Xε ∈ fantope d 1 :=
      convex_fantope d 1 hX hY (sub_nonneg.mpr hε.2.le) hε.1.le (by ring)
    have hXε_pd : Xε.PosDef := by
      have h1 : ((1 - ε) • X).PosSemidef := hX.1.smul (sub_nonneg.mpr hε.2.le)
      have h2 : (ε • Y).PosDef := hY_pd.smul hε.1
      dsimp [Xε]
      rw [add_comm]
      exact posDef_add_posSemidef h2 h1
    have hsc := matrixKLDiv_ge_half_traceNorm_sq_of_posDef_trace_one hXε_pd hY_pd
      (by simpa using hXε_fan.2.2) (by simpa using hY.2.2)
    have hnorm_eq : (Xε - Y).traceNorm = (1 - ε) * (X - Y).traceNorm := by
      have hdiff : Xε - Y = (1 - ε) • (X - Y) := by
        dsimp [Xε]
        ext i j
        simp
        ring
      rw [hdiff, Matrix.traceNorm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hε.2.le)]
    have hkl_le : matrixKLDiv Xε Y ≤ (1 - ε) * matrixKLDiv X Y := by
      have hconv := convexOn_matrixNegEntropy.2 hX.1 hY.1 (sub_nonneg.mpr hε.2.le) hε.1.le
        (by ring)
      have hXh := isHermitian_of_mem_fantope hX
      have hYh := isHermitian_of_mem_fantope hY
      have hXεh := isHermitian_of_mem_fantope hXε_fan
      have hkl_Xε :
          matrixKLDiv Xε Y = matrixNegEntropy Xε - (Xε * cfc Real.log Y).trace := by
        rw [matrixKLDiv_def, mul_sub, Matrix.trace_sub,
          ← matrixNegEntropy_eq_trace_mul_cfc_log hXεh]
      have hkl_X : matrixKLDiv X Y = matrixNegEntropy X - (X * cfc Real.log Y).trace := by
        rw [matrixKLDiv_def, mul_sub, Matrix.trace_sub, ← matrixNegEntropy_eq_trace_mul_cfc_log hXh]
      have hkl_Y : (Y * cfc Real.log Y).trace = matrixNegEntropy Y :=
        (matrixNegEntropy_eq_trace_mul_cfc_log hYh).symm
      have hlin : (Xε * cfc Real.log Y).trace =
          (1 - ε) * (X * cfc Real.log Y).trace + ε * (Y * cfc Real.log Y).trace := by
        dsimp [Xε]
        rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      rw [hkl_Xε, hkl_X, hlin, hkl_Y]
      dsimp only [smul_eq_mul] at hconv
      linarith
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [hnorm_eq, mul_pow] at hsc
    have hcomb : (1 - ε) * ((1 / 2 : ℝ) * (1 - ε) * (X - Y).traceNorm ^ 2) ≤
        (1 - ε) * matrixKLDiv X Y := by
      linarith
    exact le_of_mul_le_mul_left hcomb h1ε_pos
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (1 / 2 : ℝ) * (X - Y).traceNorm ^ 2 - matrixKLDiv X Y
  have hδ : 0 < δ := sub_pos.mpr hlt
  set N : ℝ := (X - Y).traceNorm ^ 2 + 1
  have hN : 0 < N := by positivity
  set ε : ℝ := min (1 / 2 : ℝ) (δ / N)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hN)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbound := hkey ε ⟨hε_pos, hε_lt1⟩
  have hexp : (1 / 2 : ℝ) * (1 - ε) * (X - Y).traceNorm ^ 2 =
      (1 / 2 : ℝ) * (X - Y).traceNorm ^ 2 - (1 / 2 : ℝ) * (ε * (X - Y).traceNorm ^ 2) := by
    ring
  rw [hexp] at hbound
  have hε_le : ε * (X - Y).traceNorm ^ 2 < 2 * δ := by
    have h1 : ε ≤ δ / N := min_le_right _ _
    have h2 : ε * (X - Y).traceNorm ^ 2 ≤ (δ / N) * (X - Y).traceNorm ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : (δ / N) * (X - Y).traceNorm ^ 2 < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hN]
      dsimp [N]
      nlinarith
    linarith
  dsimp [δ] at hε_le
  linarith

/-- **$\frac{1}{4}$-form of strong convexity on $\mathcal{F}^1$ (`\label{eq:bubeck_trace1_sc}`)**:
for any $X, Y \in \mathcal{F}^1$ with $Y \succ 0$,
$\frac{1}{4} \|X - Y\|_*^2 \le D_{\psi_1}(X, Y)$. -/
theorem matrixKLDiv_ge_quarter_traceNorm_sq_of_trace_one {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℝ} (hX : X ∈ fantope d 1) (hY : Y ∈ fantope d 1)
    (hY_pd : Y.PosDef) :
    (1 / 4 : ℝ) * (X - Y).traceNorm ^ 2 ≤ matrixKLDiv X Y := by
  have hnn : 0 ≤ (X - Y).traceNorm ^ 2 := sq_nonneg _
  have h1 : (1 / 4 : ℝ) * (X - Y).traceNorm ^ 2 ≤ (1 / 2 : ℝ) * (X - Y).traceNorm ^ 2 := by
    linarith
  exact h1.trans (matrixKLDiv_ge_half_traceNorm_sq_of_trace_one hX hY hY_pd)

/-- Positive scalar homogeneity of `matrixKLDiv`: for `c > 0`, `M.IsHermitian`, and `M'.PosDef`,
$D_{\psi_1}(c M, c M') = c \, D_{\psi_1}(M, M')$. -/
theorem matrixKLDiv_smul_left_right {d : ℕ} {M M' : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hM' : M'.PosDef) {c : ℝ} (hc : 0 < c) :
    matrixKLDiv (c • M) (c • M') = c * matrixKLDiv M M' := by
  have hcM : (c • M).IsHermitian := hM.smul (IsSelfAdjoint.all c)
  have h1 : matrixNegEntropy (c • M) =
      c * matrixNegEntropy M + c * Real.log c * M.trace := by
    have hvn := hM.vonNeumannEntropy_smul c
    rw [matrixNegEntropy_eq_neg_vonNeumannEntropy, matrixNegEntropy_eq_neg_vonNeumannEntropy]
    rw [RCLike.re_to_real, Real.negMulLog_eq_neg] at hvn
    linarith
  have hcfc_log : cfc Real.log (c • M') = Real.log c • 1 + cfc Real.log M' := by
    rw [← cfc_comp_smul c Real.log M'
      ((M'.finite_real_spectrum.image (fun x : ℝ ↦ c • x)).continuousOn _)
      hM'.isHermitian.isSelfAdjoint]
    simp_rw [smul_eq_mul]
    have hadd :
        cfc (fun x : ℝ ↦ Real.log (c * x)) M' =
          cfc (fun _ : ℝ ↦ Real.log c) M' + cfc Real.log M' := by
      rw [← cfc_add _ _ _ (M'.finite_real_spectrum.continuousOn _)
        (M'.finite_real_spectrum.continuousOn _)]
      refine cfc_congr fun x hx ↦ ?_
      rw [hM'.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact Real.log_mul hc.ne' (hM'.eigenvalues_pos i).ne'
    rw [hadd, cfc_const (Real.log c) M' hM'.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [matrixKLDiv_def, matrixKLDiv_def, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    ← matrixNegEntropy_eq_trace_mul_cfc_log hcM, ← matrixNegEntropy_eq_trace_mul_cfc_log hM,
    h1, hcfc_log, Matrix.mul_add, Matrix.smul_mul, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma inv_smul_mem_fantope_one_of_mem_fantope {d k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    (k : ℝ)⁻¹ • M ∈ fantope d 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_inv_le1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
  refine ⟨hM.1.smul (inv_nonneg.mpr hk_pos.le), ?_, ?_⟩
  · have h1 : 1 - (k : ℝ)⁻¹ • M =
        (1 - (k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) + (k : ℝ)⁻¹ • (1 - M) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [h1]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hk_inv_le1)).add
      (hM.2.1.smul (inv_nonneg.mpr hk_pos.le))
  · rw [Matrix.trace_smul, smul_eq_mul, hM.2.2, inv_mul_cancel₀ hk_pos.ne', Nat.cast_one]

/-- **Strong convexity of `matrixNegEntropy` on `fantope d k` (sharp $\frac{1}{2k}$ constant)**:
for `0 < k`, `M, M' ∈ fantope d k`, and `M'.PosDef`,
$\frac{1}{2k} \|M - M'\|_*^2 \le D_{\psi_1}(M, M')$. -/
theorem matrixKLDiv_ge_traceNorm_sq_of_mem_fantope {d k : ℕ} (hk : 0 < k)
    {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) (hM' : M' ∈ fantope d k)
    (hM'_pd : M'.PosDef) :
    (M - M').traceNorm ^ 2 / (2 * (k : ℝ)) ≤ matrixKLDiv M M' := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let X : Matrix (Fin d) (Fin d) ℝ := (k : ℝ)⁻¹ • M
  let Y : Matrix (Fin d) (Fin d) ℝ := (k : ℝ)⁻¹ • M'
  have hX : X ∈ fantope d 1 := inv_smul_mem_fantope_one_of_mem_fantope hk hM
  have hY : Y ∈ fantope d 1 := inv_smul_mem_fantope_one_of_mem_fantope hk hM'
  have hY_pd : Y.PosDef := hM'_pd.smul (inv_pos.mpr hk_pos)
  have hM_eq : M = (k : ℝ) • X := by simp [X, hk_pos.ne']
  have hM'_eq : M' = (k : ℝ) • Y := by simp [Y, hk_pos.ne']
  have hkl_scale : matrixKLDiv M M' = (k : ℝ) * matrixKLDiv X Y := by
    conv_lhs => rw [hM_eq, hM'_eq]
    exact matrixKLDiv_smul_left_right (isHermitian_of_mem_fantope hX) hY_pd hk_pos
  have hsc1 := matrixKLDiv_ge_half_traceNorm_sq_of_trace_one hX hY hY_pd
  have hnorm_scale : (X - Y).traceNorm = (k : ℝ)⁻¹ * (M - M').traceNorm := by
    have hdiff : X - Y = (k : ℝ)⁻¹ • (M - M') := by
      dsimp [X, Y]
      rw [smul_sub]
    rw [hdiff, Matrix.traceNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  rw [hnorm_scale, mul_pow] at hsc1
  have hmul := mul_le_mul_of_nonneg_left hsc1 hk_pos.le
  have hlhs :
      (k : ℝ) * ((1 / 2 : ℝ) * ((k : ℝ)⁻¹ ^ 2 * (M - M').traceNorm ^ 2)) =
        (M - M').traceNorm ^ 2 / (2 * (k : ℝ)) := by
    field_simp [hk_pos.ne']
  rw [hlhs, ← hkl_scale] at hmul
  exact hmul

/-- **Strong convexity of `matrixNegEntropy` on `fantope d k` with parameter
$\alpha_1 = \frac{1}{2k}$ (`\label{lem: stablepca_condition_verify}`,
`\label{eq:bubeck_trace1_sc}`)**:
$\|M - M'\|_*^2 \cdot \frac{\alpha_1}{2} \le D_{\psi_1}(M, M')$. -/
theorem matrixKLDiv_strongConvex_fantope {d k : ℕ} (hk : 0 < k)
    {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) (hM' : M' ∈ fantope d k)
    (hM'_pd : M'.PosDef) :
    (M - M').traceNorm ^ 2 * ((1 / (2 * (k : ℝ))) / 2) ≤ matrixKLDiv M M' := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (M - M').traceNorm ^ 2 * ((1 / (2 * (k : ℝ))) / 2) ≤
      (M - M').traceNorm ^ 2 / (2 * (k : ℝ)) := by
    have hnn : 0 ≤ (M - M').traceNorm ^ 2 / (2 * (k : ℝ)) := by positivity
    have heq : (M - M').traceNorm ^ 2 * ((1 / (2 * (k : ℝ))) / 2) =
        ((M - M').traceNorm ^ 2 / (2 * (k : ℝ))) / 2 := by
      ring
    rw [heq]
    linarith
  exact h1.trans (matrixKLDiv_ge_traceNorm_sq_of_mem_fantope hk hM hM' hM'_pd)

/-- Definiteness of `matrixKLDiv` on `fantope d k` when the reference matrix is positive definite:
$D_{\psi_1}(M, M') = 0 \leftrightarrow M = M'$. -/
theorem matrixKLDiv_eq_zero_iff_of_mem_fantope {d k : ℕ} (hk : 0 < k)
    {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) (hM' : M' ∈ fantope d k)
    (hM'_pd : M'.PosDef) :
    matrixKLDiv M M' = 0 ↔ M = M' := by
  constructor
  · intro h0
    have hsc := matrixKLDiv_ge_traceNorm_sq_of_mem_fantope hk hM hM' hM'_pd
    rw [h0] at hsc
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hsq_le : (M - M').traceNorm ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right hsc hk_pos.le
      rwa [div_mul_cancel₀ _ hk_pos.ne', zero_mul] at hmul
    have htn : (M - M').traceNorm = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    exact sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp htn)
  · rintro rfl
    exact matrixKLDiv_self M

end MatrixEntropyStrongConvexity

end Papers.arxiv_2505_00940
