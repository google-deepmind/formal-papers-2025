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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Papers.arxiv_2510_21770.NormsAndResidual

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Row-wise Softmax Jacobian Norm, Kernel Perturbations, and Dropout Sensitivity

Formalization of the row-wise softmax map, its row Jacobian $J(p) = \mathrm{Diag}(p) - pp^\top$,
the sharp spectral norm bound $0 \le \|J(p)\|_2 \le 1/2$, first-order softmax kernel forward-error
transfer, dropout spectral scaling, and a counterexample and sharp repair for post-softmax
dropout condition numbers.

## Main declarations

- `rowSoftmax`, `rowSoftmax_nonneg`, `sum_rowSoftmax_eq_one`, `rowSoftmax_frobenius_norm_pos`:
  row-wise softmax matrix map and basic simplex/Frobenius properties.
- `softmaxJac`, `softmaxJac_quadForm`, `softmaxJac_psd`, `l2OpNorm_softmaxJac_le_half`,
  `l2OpNorm_softmaxJac_twoWayTie_single`, `l2OpNorm_softmaxJac_twoWayTie`: softmax row Jacobian,
  positive semidefiniteness, spectral bound $\|J(p)\|_2 \le 1/2$, and sharpness at two-way ties.
- `softmaxDiffNorm`, `rowSoftmaxDeriv`, `frobenius_rowSoftmaxDeriv_le`,
  `softmax_kernel_forward_bound`: row-wise differential norm $d_{\mathrm{smx}}$, Fréchet
  derivative bound, and first-order kernel error transfer.
- `invertedDropout`, `l2OpNorm_diagonal_mask_mul_le`, `softmaxCondNumber`,
  `postSoftmaxDropoutDiffNorm`, `postSoftmaxDropoutCondNumber`,
  `exists_post_softmax_dropout_kappa_increase`, `post_softmax_dropout_kappa_le`,
  `post_softmax_dropout_kappa_full_mask`: inverted dropout Jacobian scaling, counterexample to the
  Appendix A.7 fixed-mask inequality, and sharp corrected bound.

## Source correspondence

- `camera_ready.tex` (`arXiv:2510.21770v2`):
  - Section 3.2 (`\label{subsec:attn}`, lines 244–264): `rowSoftmax`, `softmaxJac`,
    `softmaxDiffNorm`, `rowSoftmaxDeriv`, `softmaxCondNumber`.
  - Lemma (`\label{lem:softmax-kernel}`, lines 1357–1416): `softmax_kernel_forward_bound`.
  - Lemma (`\label{lem:softmax-jac}`, lines 1418–1425): `softmaxJac_quadForm`, `softmaxJac_psd`,
    `l2OpNorm_softmaxJac_le_half`, `l2OpNorm_softmaxJac_twoWayTie_single`,
    `l2OpNorm_softmaxJac_twoWayTie`.
  - Remark (`\label{rem:dropout}`, lines 2194–2199) & Appendix A.7 unnumbered lemma (lines
    2201–2204): `invertedDropout`, `l2OpNorm_diagonal_mask_mul_le`,
    `exists_post_softmax_dropout_kappa_increase`, `post_softmax_dropout_kappa_le`,
    `post_softmax_dropout_kappa_full_mask`.

## Formalization Notes

- Appendix A.7 unnumbered lemma (*Attention dropout does not worsen $\kappa_{\mathrm{softmax}}$*,
  lines 2201–2204) claims $\kappa'_{\mathrm{softmax}} \le \kappa_{\mathrm{softmax}}$ under a fixed
  post-softmax dropout mask. For $S = \mathbf{1}_{2\times 2}$, $p = 1/2$, and $M = E_{00}$, we have
  $\kappa_{\mathrm{softmax}} = 1 < \sqrt{2} = \kappa'_{\mathrm{softmax}}$
  (`exists_post_softmax_dropout_kappa_increase`). The sharp bound is
  $\kappa'_{\mathrm{softmax}} \le (\|P\| / (p \|P'\|)) \kappa_{\mathrm{softmax}}$
  (`post_softmax_dropout_kappa_le`), with equality for the all-ones mask
  (`post_softmax_dropout_kappa_full_mask`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_21770

open scoped Matrix Topology Filter

section RowSoftmaxAndJacobian

variable {m n : Type*}

/-- Row-wise softmax map `𝒮 : ℝ^{m × n} → ℝ^{m × n}`, applying `Finset.univ.softmax` to each
row of `S` (`Section 3.2`). -/
@[expose] noncomputable def rowSoftmax [Fintype n] (S : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i ↦ Finset.univ.softmax (S i)

/-- Definitional expansion of `rowSoftmax`. -/
lemma rowSoftmax_def [Fintype n] (S : Matrix m n ℝ) :
    rowSoftmax S = Matrix.of fun i ↦ Finset.univ.softmax (S i) := rfl

/-- Entrywise evaluation of `rowSoftmax`. -/
@[simp, grind =] lemma rowSoftmax_apply [Fintype n] (S : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftmax S i j = Finset.univ.softmax (S i) j := rfl

/-- Every entry of `rowSoftmax S` is nonnegative. -/
theorem rowSoftmax_nonneg [Fintype n] (S : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ rowSoftmax S i j := Finset.univ.softmax_nonneg (S i) j

/-- Every entry of `rowSoftmax S` is at most `1`. -/
theorem rowSoftmax_le_one [Fintype n] (S : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftmax S i j ≤ 1 := Finset.univ.softmax_le_one (S i) (Finset.mem_univ j)

/-- Each row of `rowSoftmax S` sums to `1` whenever the column index type is nonempty. -/
theorem sum_rowSoftmax_eq_one [Fintype n] [Nonempty n] (S : Matrix m n ℝ) (i : m) :
    ∑ j : n, rowSoftmax S i j = 1 := Finset.sum_softmax Finset.univ_nonempty (S i)

section RowSoftmaxFrobenius

open scoped Matrix.Norms.Frobenius

/-- On nonempty matrix dimensions, the Frobenius norm `‖rowSoftmax S‖` is strictly positive. -/
theorem rowSoftmax_frobenius_norm_pos [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (S : Matrix m n ℝ) : 0 < ‖rowSoftmax S‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hsum : ∑ j : n, rowSoftmax S i₀ j = 1 := sum_rowSoftmax_eq_one S i₀
  rw [h0] at hsum; simp at hsum

end RowSoftmaxFrobenius

/-- Jacobian matrix $J(p) = \mathrm{Diag}(p) - pp^\top$ of softmax at a probability vector
`p : n → ℝ` (`Section 3.2`, `Lemma lem:softmax-jac`). -/
@[expose] def softmaxJac [DecidableEq n] (p : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

/-- Definitional expansion of `softmaxJac`. -/
lemma softmaxJac_def [DecidableEq n] (p : n → ℝ) :
    softmaxJac p = Matrix.diagonal p - Matrix.vecMulVec p p := rfl

/-- Entrywise evaluation of `softmaxJac`. -/
@[simp, grind =] lemma softmaxJac_apply [DecidableEq n] (p : n → ℝ) (i j : n) :
    softmaxJac p i j = (if i = j then p i else 0) - p i * p j := by
  simp [softmaxJac_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `softmaxJac p` is symmetric. -/
theorem softmaxJac_transpose [DecidableEq n] (p : n → ℝ) : (softmaxJac p)ᵀ = softmaxJac p := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]

/-- Quadratic-form and pairwise-difference identities for `softmaxJac p` when `∑ i, p i = 1`
(`Lemma lem:softmax-jac`). -/
theorem softmaxJac_quadForm [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp_sum : ∑ i : n, p i = 1) (x : n → ℝ) :
    ∑ i : n, ∑ j : n, x i * softmaxJac p i j * x j =
      ∑ i : n, p i * x i ^ 2 - (∑ i : n, p i * x i) ^ 2 ∧
    ∑ i : n, p i * x i ^ 2 - (∑ i : n, p i * x i) ^ 2 =
      (1 / 2) * ∑ i : n, ∑ j : n, p i * p j * (x i - x j) ^ 2 := by
  have h1 : ∑ i : n, ∑ j : n, x i * softmaxJac p i j * x j =
      ∑ i : n, p i * x i ^ 2 - (∑ i : n, p i * x i) ^ 2 := by
    have hterm : ∀ i j : n, x i * softmaxJac p i j * x j =
        (if i = j then p i * x i ^ 2 else 0) - (p i * x i) * (p j * x j) := fun i j ↦ by
      by_cases hij : i = j <;> simp [softmaxJac_apply, hij] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h2 : (1 / 2) * ∑ i : n, ∑ j : n, p i * p j * (x i - x j) ^ 2 =
      ∑ i : n, p i * x i ^ 2 - (∑ i : n, p i * x i) ^ 2 := by
    have hterm : ∀ i j : n, p i * p j * (x i - x j) ^ 2 =
        (p i * x i ^ 2) * p j - 2 * ((p i * x i) * (p j * x j)) + p i * (p j * x j ^ 2) :=
      fun _ _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
      mul_one, ← Finset.sum_mul, hp_sum, one_mul, sq]; ring
  exact ⟨h1, h2.symm⟩

/-- Positive semidefiniteness of `softmaxJac p` on the probability simplex
(`Lemma lem:softmax-jac`). -/
theorem softmaxJac_psd [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : n, p i = 1) (x : n → ℝ) :
    0 ≤ ∑ i : n, ∑ j : n, x i * softmaxJac p i j * x j := by
  rw [(softmaxJac_quadForm hp_sum x).1, (softmaxJac_quadForm hp_sum x).2]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hp_nonneg i) (hp_nonneg j)) (sq_nonneg _))

private lemma softmaxJac_quadForm_le_half_sum_sq [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : n, p i = 1) (x : n → ℝ) :
    ∑ i : n, ∑ j : n, x i * softmaxJac p i j * x j ≤ (1 / 2) * ∑ i : n, x i ^ 2 := by
  rw [(softmaxJac_quadForm hp_sum x).1, (softmaxJac_quadForm hp_sum x).2]
  have hpair : ∀ i j : n, p i * p j * (x i - x j) ^ 2 ≤
      2 * (p i * x i ^ 2) * (if i = j then 0 else p j) +
        2 * (p j * x j ^ 2) * (if i = j then 0 else p i) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]
      nlinarith [sq_nonneg (x i + x j), mul_nonneg (hp_nonneg i) (hp_nonneg j)]
  have herase : ∀ i : n, ∑ j : n, (if i = j then (0 : ℝ) else p j) = 1 - p i := fun i ↦ by
    have hsplit : (∑ j : n, p j) =
        (∑ j : n, if i = j then p j else 0) + ∑ j : n, if i = j then 0 else p j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    simp only [hp_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsplit; linarith
  have hquarter : ∀ i : n, p i * (1 - p i) * x i ^ 2 ≤ (1 / 4) * x i ^ 2 := fun i ↦
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p i - 1 / 2)]) (sq_nonneg (x i))
  have hsum_le : ∑ i : n, ∑ j : n, p i * p j * (x i - x j) ^ 2 ≤ ∑ i : n, x i ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j).trans ?_
    have heq : ∑ i : n, ∑ j : n, (2 * (p i * x i ^ 2) * (if i = j then 0 else p j) +
        2 * (p j * x j ^ 2) * (if i = j then 0 else p i)) =
        2 * (∑ i : n, p i * (1 - p i) * x i ^ 2) + 2 * (∑ j : n, p j * (1 - p j) * x j ^ 2) := by
      simp_rw [Finset.sum_add_distrib]; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, herase i]; ring
      · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have herase' : ∑ i : n, (if i = j then (0 : ℝ) else p i) = 1 - p j := by
          simpa only [eq_comm] using herase j
        rw [← Finset.mul_sum, herase']; ring
    rw [heq]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hquarter i) (by norm_num))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hquarter j) (by norm_num))).trans_eq
      (by simp_rw [← Finset.mul_sum]; ring)
  linarith

private lemma softmaxJac_cauchy_schwarz [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : n, p i = 1) (x y : n → ℝ) :
    (∑ i : n, ∑ j : n, x i * softmaxJac p i j * y j) ^ 2 ≤
      (∑ i : n, ∑ j : n, x i * softmaxJac p i j * x j) *
        (∑ i : n, ∑ j : n, y i * softmaxJac p i j * y j) := by
  let B : (n → ℝ) → (n → ℝ) → ℝ := fun u v ↦ ∑ i : n, ∑ j : n, u i * softmaxJac p i j * v j
  have hsym : B y x = B x y := by
    dsimp [B]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : softmaxJac p j i = softmaxJac p i j := by
      simpa using congr_fun (congr_fun (softmaxJac_transpose p) i) j
    rw [hij]; ring
  have hquad : ∀ t : ℝ, 0 ≤ B x x + 2 * t * B x y + t ^ 2 * B y y := fun t ↦ by
    have hpsd : 0 ≤ B (fun i ↦ x i + t * y i) (fun i ↦ x i + t * y i) :=
      softmaxJac_psd hp_nonneg hp_sum (fun i ↦ x i + t * y i)
    have h1 : B (fun i ↦ x i + t * y i) (fun i ↦ x i + t * y i) =
        B x x + t * B x y + t * B y x + t ^ 2 * B y y := by
      dsimp [B]
      have hterm : ∀ i j : n, (x i + t * y i) * softmaxJac p i j * (x j + t * y j) =
          x i * softmaxJac p i j * x j + t * (x i * softmaxJac p i j * y j) +
            t * (y i * softmaxJac p i j * x j) + t ^ 2 * (y i * softmaxJac p i j * y j) :=
        fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hsym] at hpsd; linarith
  have hBy : 0 ≤ B y y := softmaxJac_psd hp_nonneg hp_sum y
  rcases eq_or_lt_of_le hBy with hBy0 | hBy_pos
  · have hBy0' : B y y = 0 := hBy0.symm
    change (B x y) ^ 2 ≤ B x x * B y y; rw [hBy0', mul_zero]
    by_cases hxy : B x y = 0
    · simp [hxy]
    · exfalso; have h := hquad (-(B x x + 1) / (2 * B x y))
      rw [hBy0', mul_zero, add_zero] at h
      have hmul : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by field_simp [hxy]
      linarith
  · have h := hquad (-B x y / B y y)
    have hid : B x x + 2 * (-B x y / B y y) * B x y + (-B x y / B y y) ^ 2 * B y y =
        B x x - B x y ^ 2 / B y y := by field_simp [hBy_pos.ne']; ring
    rwa [hid, sub_nonneg, div_le_iff₀ hBy_pos] at h

/-- **Lemma (`lem:softmax-jac`)**: For any probability vector `p : n → ℝ`
(`0 ≤ p i`, `∑ i, p i = 1`), the softmax Jacobian satisfies
`0 ≤ Matrix.l2OpNorm (softmaxJac p) ≤ 1 / 2`. -/
theorem l2OpNorm_softmaxJac_le_half [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : n, p i = 1) :
    0 ≤ Matrix.l2OpNorm (softmaxJac p) ∧ Matrix.l2OpNorm (softmaxJac p) ≤ 1 / 2 := by
  refine ⟨Matrix.l2OpNorm_nonneg _, ?_⟩
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  set y : EuclideanSpace ℝ n := Matrix.toEuclideanRectCLM (softmaxJac p) x
  have hy_inner : ‖y‖ ^ 2 = ∑ i : n, ∑ j : n, y.ofLp i * softmaxJac p i j * x.ofLp j := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hyi : y.ofLp i = ∑ j : n, softmaxJac p i j * x.ofLp j := by
      simp [y, Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, sq, hyi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hBy : ∑ i : n, ∑ j : n, y.ofLp i * softmaxJac p i j * y.ofLp j ≤ (1 / 2) * ‖y‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      softmaxJac_quadForm_le_half_sum_sq hp_nonneg hp_sum y.ofLp
  have hBx : ∑ i : n, ∑ j : n, x.ofLp i * softmaxJac p i j * x.ofLp j ≤ (1 / 2) * ‖x‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      softmaxJac_quadForm_le_half_sum_sq hp_nonneg hp_sum x.ofLp
  have hsq4 : ‖y‖ ^ 4 ≤ ((1 / 2) * ‖x‖) ^ 2 * ‖y‖ ^ 2 := by
    calc
      ‖y‖ ^ 4 = (∑ i : n, ∑ j : n, y.ofLp i * softmaxJac p i j * x.ofLp j) ^ 2 := by
            rw [← hy_inner]; ring
      _ ≤ (∑ i : n, ∑ j : n, y.ofLp i * softmaxJac p i j * y.ofLp j) *
            (∑ i : n, ∑ j : n, x.ofLp i * softmaxJac p i j * x.ofLp j) :=
            softmaxJac_cauchy_schwarz hp_nonneg hp_sum y.ofLp x.ofLp
      _ ≤ ((1 / 2) * ‖y‖ ^ 2) * ((1 / 2) * ‖x‖ ^ 2) :=
            mul_le_mul hBy hBx (softmaxJac_psd hp_nonneg hp_sum x.ofLp) (by positivity)
      _ = ((1 / 2) * ‖x‖) ^ 2 * ‖y‖ ^ 2 := by ring
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]; positivity
  · exact (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp
      (by nlinarith [sq_pos_of_pos hy_pos])

/-- Sharpness of `l2OpNorm_softmaxJac_le_half` at any two-way tie supported on distinct indices
`i ≠ j` (`Lemma lem:softmax-jac`). -/
theorem l2OpNorm_softmaxJac_twoWayTie_single [Fintype n] [DecidableEq n] {i j : n} (hij : i ≠ j) :
    let p : n → ℝ := fun k ↦ (1 / 2) * (Pi.single i 1 : n → ℝ) k +
      (1 / 2) * (Pi.single j 1 : n → ℝ) k
    (∀ k, 0 ≤ p k) ∧ ∑ k : n, p k = 1 ∧ Matrix.l2OpNorm (softmaxJac p) = 1 / 2 := by
  intro p
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ by simp only [p, Pi.single_apply]; split_ifs <;> norm_num
  have hpsum : ∑ k : n, p k = 1 := by simp [p, Finset.sum_add_distrib, ← Finset.mul_sum]; norm_num
  refine ⟨hp0, hpsum, le_antisymm (l2OpNorm_softmaxJac_le_half hp0 hpsum).2 ?_⟩
  let x : EuclideanSpace ℝ n := PiLp.single 2 i 1 - PiLp.single 2 j 1
  have hx_apply : ∀ k : n,
      x.ofLp k = (Pi.single i 1 : n → ℝ) k - (Pi.single j 1 : n → ℝ) k := fun k ↦ by
    simp [x, Pi.single_apply]
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : n, ‖x.ofLp k‖ ^ 2 = (if k = i then 1 else 0) + (if k = j then 1 else 0) :=
      fun k ↦ by
        rw [hx_apply, Real.norm_eq_abs, sq_abs]
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, Ne.symm hij]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  have hdot : ∑ l : n, p l * x.ofLp l = 0 := by
    have hterm : ∀ l : n,
        p l * x.ofLp l = (if l = i then (1 / 2 : ℝ) else 0) - (if l = j then 1 / 2 else 0) := by
      intro l; rw [hx_apply]
      by_cases hli : l = i <;> by_cases hlj : l = j <;> simp [p, hli, hlj, hij, Ne.symm hij]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hTx_apply : ∀ k : n, (Matrix.toEuclideanRectCLM (softmaxJac p) x).ofLp k =
      (if k = i then (1 / 2 : ℝ) else 0) - (if k = j then 1 / 2 else 0) := fun k ↦ by
    have hmul : (Matrix.toEuclideanRectCLM (softmaxJac p) x).ofLp k =
        p k * x.ofLp k - p k * ∑ l : n, p l * x.ofLp l := by
      change (softmaxJac p *ᵥ x.ofLp) k = _
      simp only [Matrix.mulVec, dotProduct, softmaxJac_apply, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
        mul_assoc]
    rw [hmul, hdot, mul_zero, sub_zero, hx_apply]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [p, hki, hkj, hij, Ne.symm hij]
  have hTx_norm_sq : ‖Matrix.toEuclideanRectCLM (softmaxJac p) x‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : n, ‖(Matrix.toEuclideanRectCLM (softmaxJac p) x).ofLp k‖ ^ 2 =
        (if k = i then (1 / 4 : ℝ) else 0) + (if k = j then 1 / 4 else 0) := fun k ↦ by
      rw [hTx_apply, Real.norm_eq_abs, sq_abs]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [hki, hkj, hij, Ne.symm hij] <;> norm_num
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  have hx_norm : ‖x‖ = Real.sqrt 2 := by rw [← hx_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  have hTx_norm : ‖Matrix.toEuclideanRectCLM (softmaxJac p) x‖ = (1 / 2) * ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hTx_norm_sq, mul_pow, hx_norm_sq]; ring)
  have hop := (Matrix.toEuclideanRectCLM (softmaxJac p)).le_opNorm x
  rw [← Matrix.l2OpNorm_def, hTx_norm, hx_norm] at hop
  exact le_of_mul_le_mul_right hop (Real.sqrt_pos.mpr (by norm_num))

/-- Sharpness of `l2OpNorm_softmaxJac_le_half` on `Fin 2` at `s = 0` (`Lemma lem:softmax-jac`). -/
theorem l2OpNorm_softmaxJac_twoWayTie :
    let p : Fin 2 → ℝ := Finset.univ.softmax (0 : Fin 2 → ℝ)
    p 0 = 1 / 2 ∧ p 1 = 1 / 2 ∧ Matrix.l2OpNorm (softmaxJac p) = 1 / 2 := by
  intro p
  have hconst : ∀ k : Fin 2, p k = 1 / 2 := fun k ↦ by
    simpa [p, Pi.zero_def, Fintype.card_fin] using
      Finset.softmax_const Finset.univ_nonempty (0 : ℝ) k
  have hpeq : p = fun k : Fin 2 ↦
      (1 / 2) * Pi.single (0 : Fin 2) (1 : ℝ) k + (1 / 2) * Pi.single (1 : Fin 2) (1 : ℝ) k := by
    ext k; fin_cases k <;> simp [hconst]
  refine ⟨hconst 0, hconst 1, ?_⟩
  rw [hpeq]
  exact (l2OpNorm_softmaxJac_twoWayTie_single (by decide : (0 : Fin 2) ≠ 1)).2.2

end RowSoftmaxAndJacobian

section SoftmaxDifferentialAndKernel

variable {m n : Type*}

/-- Row-wise softmax differential operator norm $d_{\mathrm{smx}}(P) = \max_i \|J(P_{i:})\|_2$
(`Section 3.2`, line 253). -/
@[expose] noncomputable def softmaxDiffNorm [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) : ℝ := ⨆ i : m, Matrix.l2OpNorm (softmaxJac (P i))

/-- Definitional expansion of `softmaxDiffNorm`. -/
lemma softmaxDiffNorm_def [Fintype n] [DecidableEq n] (P : Matrix m n ℝ) :
    softmaxDiffNorm P = ⨆ i : m, Matrix.l2OpNorm (softmaxJac (P i)) := rfl

/-- On a nonempty row index type, `softmaxDiffNorm P` equals `Finset.univ.sup'` of the row
Jacobian spectral norms. -/
theorem softmaxDiffNorm_eq_sup' [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) : softmaxDiffNorm P =
      Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ Matrix.l2OpNorm (softmaxJac (P i))) := by
  refine le_antisymm
    (ciSup_le fun i ↦ Finset.le_sup' (fun k : m ↦ Matrix.l2OpNorm (softmaxJac (P k)))
      (Finset.mem_univ i))
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      le_ciSup (Finite.bddAbove_range fun k : m ↦ Matrix.l2OpNorm (softmaxJac (P k))) i)

/-- On an empty row index type, `softmaxDiffNorm P = 0`. -/
@[simp] theorem softmaxDiffNorm_isEmpty [IsEmpty m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) : softmaxDiffNorm P = 0 := Real.iSup_of_isEmpty _

/-- `softmaxDiffNorm P` is always nonnegative. -/
theorem softmaxDiffNorm_nonneg [Fintype n] [DecidableEq n] (P : Matrix m n ℝ) :
    0 ≤ softmaxDiffNorm P := Real.iSup_nonneg fun i ↦ Matrix.l2OpNorm_nonneg (softmaxJac (P i))

/-- Each row Jacobian spectral norm is bounded above by `softmaxDiffNorm P`. -/
theorem l2OpNorm_softmaxJac_row_le_softmaxDiffNorm [Finite m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) (i : m) : Matrix.l2OpNorm (softmaxJac (P i)) ≤ softmaxDiffNorm P :=
  le_ciSup (Finite.bddAbove_range (fun k : m ↦ Matrix.l2OpNorm (softmaxJac (P k)))) i

/-- Whenever every row of `P` is a probability vector, `softmaxDiffNorm P ≤ 1 / 2`. -/
theorem softmaxDiffNorm_le_half [Fintype n] [DecidableEq n] {P : Matrix m n ℝ}
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_sum : ∀ i, ∑ j : n, P i j = 1) :
    softmaxDiffNorm P ≤ 1 / 2 :=
  Real.iSup_le (fun i ↦ (l2OpNorm_softmaxJac_le_half (hP_nonneg i) (hP_sum i)).2) (by norm_num)

/-- For any score matrix `S` with nonempty columns, `softmaxDiffNorm (rowSoftmax S) ≤ 1 / 2`. -/
theorem softmaxDiffNorm_rowSoftmax_le_half [Fintype n] [DecidableEq n]
    [Nonempty n] (S : Matrix m n ℝ) : softmaxDiffNorm (rowSoftmax S) ≤ 1 / 2 :=
  softmaxDiffNorm_le_half (rowSoftmax_nonneg S) (sum_rowSoftmax_eq_one S)

/-- Row-wise Fréchet derivative $D\mathcal{S}_S[\Delta S]$ of `rowSoftmax` at `S` in direction
`ΔS` (`Section 3.2`, line 251). -/
@[expose] noncomputable def rowSoftmaxDeriv [Fintype n] [DecidableEq n] (S ΔS : Matrix m n ℝ) :
    Matrix m n ℝ := Matrix.of fun i j ↦ (softmaxJac (rowSoftmax S i) *ᵥ ΔS i) j

/-- Definitional expansion of `rowSoftmaxDeriv`. -/
lemma rowSoftmaxDeriv_def [Fintype n] [DecidableEq n] (S ΔS : Matrix m n ℝ) :
    rowSoftmaxDeriv S ΔS = Matrix.of fun i j ↦ (softmaxJac (rowSoftmax S i) *ᵥ ΔS i) j := rfl

/-- Entrywise evaluation of `rowSoftmaxDeriv`. -/
@[simp, grind =] lemma rowSoftmaxDeriv_apply [Fintype n] [DecidableEq n]
    (S ΔS : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftmaxDeriv S ΔS i j = (softmaxJac (rowSoftmax S i) *ᵥ ΔS i) j := rfl

section SoftmaxFrobeniusKernel

open scoped Matrix.Norms.Frobenius

/-- Frobenius norm bound $\|D\mathcal{S}_S[\Delta S]\| \le d_{\mathrm{smx}}(\mathrm{softmax}(S))
\|\Delta S\|$ (`Section 3.2`, line 255). -/
theorem frobenius_rowSoftmaxDeriv_le [Fintype m] [Fintype n] [DecidableEq n]
    (S ΔS : Matrix m n ℝ) :
    ‖rowSoftmaxDeriv S ΔS‖ ≤ softmaxDiffNorm (rowSoftmax S) * ‖ΔS‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (softmaxDiffNorm_nonneg _) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_sum, mul_pow, frobenius_norm_sq_eq_sum]
  have hrow : ∀ i : m, ∑ j : n, rowSoftmaxDeriv S ΔS i j ^ 2 ≤
      softmaxDiffNorm (rowSoftmax S) ^ 2 * ∑ j : n, ΔS i j ^ 2 := fun i ↦ by
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 (ΔS i)
    have hmul : Matrix.toEuclideanRectCLM (softmaxJac (rowSoftmax S i)) v =
        WithLp.toLp 2 (rowSoftmaxDeriv S ΔS i) := by ext j; rfl
    have hop : ‖Matrix.toEuclideanRectCLM (softmaxJac (rowSoftmax S i)) v‖ ≤
        softmaxDiffNorm (rowSoftmax S) * ‖v‖ := by
      have h1 := (Matrix.toEuclideanRectCLM (softmaxJac (rowSoftmax S i))).le_opNorm v
      rw [← Matrix.l2OpNorm_def] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (l2OpNorm_softmaxJac_row_le_softmaxDiffNorm (rowSoftmax S) i) (norm_nonneg v))
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (softmaxDiffNorm_nonneg _) (norm_nonneg v))).mpr hop
    rw [hmul, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs, v] using hsq
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.mul_sum _ _ _).symm

private lemma abs_softmax_sub_le_of_sup_le_quarter [Fintype n] (a b : n → ℝ) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4) (hab : ∀ k : n, |a k - b k| ≤ δ) (j : n) :
    |Finset.univ.softmax b j - Finset.univ.softmax a j| ≤ 4 * δ * Finset.univ.softmax a j := by
  by_cases hn : Nonempty n
  · have hne : (Finset.univ : Finset n).Nonempty := Finset.univ_nonempty
    have hexp_lo : ∀ k : n, Real.exp (-δ) * Real.exp (a k) ≤ Real.exp (b k) := fun k ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hab k)).1])
    have hexp_hi : ∀ k : n, Real.exp (b k) ≤ Real.exp δ * Real.exp (a k) := fun k ↦ by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp (hab k)).2])
    have hsum_lo : Real.exp (-δ) * (∑ k : n, Real.exp (a k)) ≤ ∑ k : n, Real.exp (b k) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hexp_lo k
    have hsum_hi : ∑ k : n, Real.exp (b k) ≤ Real.exp δ * (∑ k : n, Real.exp (a k)) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hexp_hi k
    have h2d : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [two_mul, Real.exp_add]
    have hsmx_hi : Finset.univ.softmax b j ≤ Real.exp (2 * δ) * Finset.univ.softmax a j := by
      simp only [Finset.softmax_apply]
      have hpos : 0 < Real.exp (-δ) * ∑ k : n, Real.exp (a k) :=
        mul_pos (Real.exp_pos _) (Finset.sum_exp_pos hne a)
      refine (div_le_div₀ (by positivity) (hexp_hi j) hpos hsum_lo).trans_eq ?_
      rw [Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv, h2d]; ring
    have hsmx_lo : Real.exp (-(2 * δ)) * Finset.univ.softmax a j ≤ Finset.univ.softmax b j := by
      simp only [Finset.softmax_apply]
      have heq : Real.exp (-(2 * δ)) * (Real.exp (a j) / ∑ k : n, Real.exp (a k)) =
          (Real.exp (-δ) * Real.exp (a j)) / (Real.exp δ * ∑ k : n, Real.exp (a k)) := by
        rw [Real.exp_neg, Real.exp_neg, h2d, mul_inv]; ring
      exact heq.trans_le
        (div_le_div₀ (by positivity) (hexp_lo j) (Finset.sum_exp_pos hne b) hsum_hi)
    have hexp_neg_ge : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by
      linarith [Real.add_one_le_exp (-(2 * δ))]
    have hexp_pos_le : Real.exp (2 * δ) ≤ 1 + 4 * δ := by
      have hpos_den : 0 < 1 - 2 * δ := by linarith
      have hinv : Real.exp (2 * δ) ≤ (1 - 2 * δ)⁻¹ := by
        simpa [Real.exp_neg] using inv_anti₀ hpos_den hexp_neg_ge
      have hfrac : (1 - 2 * δ)⁻¹ ≤ 1 + 4 * δ := by
        rw [inv_eq_one_div, div_le_iff₀ hpos_den]; nlinarith
      linarith
    exact abs_sub_le_iff.mpr
      ⟨by nlinarith [Finset.univ.softmax_nonneg a j],
       by nlinarith [Finset.univ.softmax_nonneg a j]⟩
  · simp [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hn)]

/-- Local Frobenius Lipschitz bound for `rowSoftmax` when `‖ΔS‖ ≤ 1 / 4`. -/
theorem frobenius_rowSoftmax_sub_le [Fintype m] [Fintype n] (S ΔS : Matrix m n ℝ)
    (hΔS : ‖ΔS‖ ≤ 1 / 4) :
    ‖rowSoftmax (S + ΔS) - rowSoftmax S‖ ≤ 4 * ‖rowSoftmax S‖ * ‖ΔS‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum, mul_pow, mul_pow, frobenius_norm_sq_eq_sum]
  have hentry : ∀ i : m, ∀ j : n,
      (rowSoftmax (S + ΔS) - rowSoftmax S) i j ^ 2 ≤ 16 * rowSoftmax S i j ^ 2 * ‖ΔS‖ ^ 2 := by
    intro i j
    have hab : ∀ k : n, |S i k - (S + ΔS) i k| ≤ ‖ΔS‖ := fun k ↦ by
      have hsq_le : ΔS i k ^ 2 ≤ ‖ΔS‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum]
        exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      have hsub : |S i k - (S + ΔS) i k| = |ΔS i k| := by simp
      rw [hsub]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq_le)
    have hpt := abs_softmax_sub_le_of_sup_le_quarter (S i) ((S + ΔS) i) (norm_nonneg _) hΔS hab j
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (Finset.univ.softmax_nonneg _ _))).mpr hpt
    have heq : (rowSoftmax (S + ΔS) - rowSoftmax S) i j ^ 2 =
        |Finset.univ.softmax ((S + ΔS) i) j - Finset.univ.softmax (S i) j| ^ 2 := by simp [sq_abs]
    have hrhs_sq : (4 * ‖ΔS‖ * Finset.univ.softmax (S i) j) ^ 2 =
        16 * rowSoftmax S i j ^ 2 * ‖ΔS‖ ^ 2 := by rw [rowSoftmax_apply]; ring
    linarith
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq
    (by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring)

/-- **Lemma (`lem:softmax-kernel`)**: First-order forward error transfer for the row-wise
softmax kernel: if `‖ΔS u‖ = O(u)` as `u → 0⁺` and `‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax (S + ΔS u)‖
+ |R1 u|` with `R1 = O(u²)`, then `‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax S‖ + |R2 u|` with
`R2 = O(u²)`. -/
theorem softmax_kernel_forward_bound [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ΔS E_smx : ℝ → Matrix m n ℝ) (c_smx : ℝ)
    (hΔS : (fun u : ℝ ↦ ‖ΔS u‖) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u)
    (hE : ∃ R1 : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax (S + ΔS u)‖ + |R1 u|) ∧
        R1 =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R2 : ℝ → ℝ,
      (∀ u : ℝ, 0 ≤ u → ‖E_smx u‖ ≤ c_smx * u * ‖rowSoftmax S‖ + |R2 u|) ∧
        R2 =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rcases hE with ⟨R1, hR1_bound, hR1_bigO⟩
  let R2 : ℝ → ℝ := fun u ↦ |R1 u| + |c_smx| * u * ‖rowSoftmax (S + ΔS u) - rowSoftmax S‖
  refine ⟨R2, fun u hu ↦ ?_, ?_⟩
  · have hR2_nonneg : 0 ≤ R2 u := by dsimp [R2]; positivity
    have habs : (c_smx * (‖rowSoftmax (S + ΔS u)‖ - ‖rowSoftmax S‖)) * u ≤
        (|c_smx| * ‖rowSoftmax (S + ΔS u) - rowSoftmax S‖) * u :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg c_smx)))) hu
    rw [abs_of_nonneg hR2_nonneg]; dsimp [R2]; linarith [hR1_bound u hu]
  · rw [Asymptotics.isBigO_iff] at hΔS hR1_bigO ⊢
    rcases hΔS with ⟨C1, hC1⟩; rcases hR1_bigO with ⟨C2, hC2⟩
    let C1' : ℝ := max C1 1
    have hC1'_pos : 0 < C1' := lt_of_lt_of_le zero_lt_one (le_max_right C1 1)
    refine ⟨max C2 0 + |c_smx| * 4 * ‖rowSoftmax S‖ * C1', ?_⟩
    have hsmall : ∀ᶠ u : ℝ in 𝓝[≥] (0 : ℝ), u < 1 / (4 * C1') :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
    have hnonneg : ∀ᶠ u : ℝ in 𝓝[≥] (0 : ℝ), (0 : ℝ) ≤ u := self_mem_nhdsWithin
    filter_upwards [hC1, hC2, hsmall, hnonneg] with u hu1 hu2 hu_lt hu_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg hu_nonneg] at hu1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)] at hu2
    have hΔS_le_C1' : ‖ΔS u‖ ≤ C1' * u :=
      hu1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 1) hu_nonneg)
    have hΔS_quarter : ‖ΔS u‖ ≤ 1 / 4 := by
      have h1 : C1' * u < C1' * (1 / (4 * C1')) := mul_lt_mul_of_pos_left hu_lt hC1'_pos
      have h2 : C1' * (1 / (4 * C1')) = 1 / 4 := by field_simp [hC1'_pos.ne']
      linarith
    have hlip := frobenius_rowSoftmax_sub_le S (ΔS u) hΔS_quarter
    have hR2_nonneg : 0 ≤ R2 u := by dsimp [R2]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hR2_nonneg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
    dsimp [R2]
    have hterm1 : |R1 u| ≤ max C2 0 * u ^ 2 :=
      hu2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) (sq_nonneg u))
    have hterm2 : |c_smx| * u * ‖rowSoftmax (S + ΔS u) - rowSoftmax S‖ ≤
        (|c_smx| * 4 * ‖rowSoftmax S‖ * C1') * u ^ 2 :=
      (mul_le_mul_of_nonneg_left
        (hlip.trans (mul_le_mul_of_nonneg_left hΔS_le_C1' (by positivity)))
        (by positivity)).trans_eq (by ring)
    linarith

end SoftmaxFrobeniusKernel

end SoftmaxDifferentialAndKernel

section DropoutSensitivity

variable {m n : Type*}

/-- Inverted dropout operator $\mathrm{Drop}_p(Z) = (M / p) \odot Z$ (`Remark rem:dropout`). -/
@[expose] noncomputable def invertedDropout (p : ℝ) (M Z : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (M i j / p) * Z i j

/-- Definitional expansion of `invertedDropout`. -/
lemma invertedDropout_def (p : ℝ) (M Z : Matrix m n ℝ) :
    invertedDropout p M Z = Matrix.of fun i j ↦ (M i j / p) * Z i j := rfl

/-- Entrywise evaluation of `invertedDropout`. -/
@[simp, grind =] lemma invertedDropout_apply (p : ℝ) (M Z : Matrix m n ℝ) (i : m) (j : n) :
    invertedDropout p M Z i j = (M i j / p) * Z i j := rfl

/-- Under the all-ones mask `M = 1`, `invertedDropout p M Z` scales `Z` by `1 / p`. -/
theorem invertedDropout_const_one (p : ℝ) (Z : Matrix m n ℝ) :
    invertedDropout p (Matrix.of fun _ _ ↦ 1) Z = (1 / p) • Z := by
  ext i j; simp [invertedDropout_apply]

private lemma l2OpNorm_diagonal_le [Fintype m] [DecidableEq m] (d : m → ℝ) {C : ℝ}
    (hC_nonneg : 0 ≤ C) (hd : ∀ i : m, |d i| ≤ C) :
    Matrix.l2OpNorm (Matrix.diagonal d) ≤ C := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hval : (Matrix.toEuclideanRectCLM (Matrix.diagonal d) x).ofLp i = d i * x.ofLp i := by
    simp [Matrix.mulVec_diagonal]
  rw [hval, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hC_nonneg).mpr (hd i)) (sq_nonneg _)

/-- **Remark (`rem:dropout`)**: Left multiplication by a diagonal inverted-dropout mask
`Diag(mask / p)` with `0 ≤ mask i ≤ 1` and `0 < p` scales the Euclidean spectral norm by at
most `1 / p`. -/
theorem l2OpNorm_diagonal_mask_mul_le [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) {mask : m → ℝ} (hmask_nonneg : ∀ i, 0 ≤ mask i)
    (hmask_le : ∀ i, mask i ≤ 1) (J : Matrix m n ℝ) :
    Matrix.l2OpNorm (Matrix.diagonal (fun i ↦ mask i / p) * J) ≤
      (1 / p) * Matrix.l2OpNorm J := by
  have hdiag : Matrix.l2OpNorm (Matrix.diagonal (fun i ↦ mask i / p)) ≤ 1 / p :=
    l2OpNorm_diagonal_le _ (by positivity) fun i ↦ by
      rw [abs_of_nonneg (div_nonneg (hmask_nonneg i) hp.le)]
      exact div_le_div_of_nonneg_right (hmask_le i) hp.le
  exact (Matrix.l2OpNorm_mul_le _ J).trans
    (mul_le_mul_of_nonneg_right hdiag (Matrix.l2OpNorm_nonneg J))

section PostSoftmaxDropout

open scoped Matrix.Norms.Frobenius

/-- Softmax condition number $\kappa_{\mathrm{softmax}} = (\|S\| / \|P\|) d_{\mathrm{smx}}(P)$
(`Section 3.2`, line 261). -/
@[expose] noncomputable def softmaxCondNumber [Fintype m] [Fintype n] [DecidableEq n]
    (S P : Matrix m n ℝ) : ℝ := (‖S‖ / ‖P‖) * softmaxDiffNorm P

/-- Definitional expansion of `softmaxCondNumber`. -/
lemma softmaxCondNumber_def [Fintype m] [Fintype n] [DecidableEq n] (S P : Matrix m n ℝ) :
    softmaxCondNumber S P = (‖S‖ / ‖P‖) * softmaxDiffNorm P := rfl

/-- Row-wise differential operator norm $d'_{\mathrm{smx}} = \max_i \|\mathrm{Diag}(M_{i:} / p)
J(P_{i:})\|_2$ under post-softmax inverted dropout (`Appendix A.7`, line 2203). -/
@[expose] noncomputable def postSoftmaxDropoutDiffNorm [Fintype n] [DecidableEq n]
    (p : ℝ) (M P : Matrix m n ℝ) : ℝ :=
  ⨆ i : m, Matrix.l2OpNorm (Matrix.diagonal (fun j ↦ M i j / p) * softmaxJac (P i))

/-- Definitional expansion of `postSoftmaxDropoutDiffNorm`. -/
lemma postSoftmaxDropoutDiffNorm_def [Fintype n] [DecidableEq n]
    (p : ℝ) (M P : Matrix m n ℝ) :
    postSoftmaxDropoutDiffNorm p M P =
      ⨆ i : m, Matrix.l2OpNorm (Matrix.diagonal (fun j ↦ M i j / p) * softmaxJac (P i)) := rfl

/-- Post-softmax dropout condition number $\kappa'_{\mathrm{softmax}} = (\|S\| / \|P'\|)
d'_{\mathrm{smx}}$ with $P' = \mathrm{Drop}_p(P)$ (`Appendix A.7`, line 2202). -/
@[expose] noncomputable def postSoftmaxDropoutCondNumber [Fintype m] [Fintype n] [DecidableEq n]
    (p : ℝ) (S M P : Matrix m n ℝ) : ℝ :=
  (‖S‖ / ‖invertedDropout p M P‖) * postSoftmaxDropoutDiffNorm p M P

/-- Definitional expansion of `postSoftmaxDropoutCondNumber`. -/
lemma postSoftmaxDropoutCondNumber_def [Fintype m] [Fintype n] [DecidableEq n]
    (p : ℝ) (S M P : Matrix m n ℝ) :
    postSoftmaxDropoutCondNumber p S M P =
      (‖S‖ / ‖invertedDropout p M P‖) * postSoftmaxDropoutDiffNorm p M P := rfl

/-- **Disproof of Appendix A.7 unnumbered lemma**: For $S = \mathbf{1}_{2 \times 2}$,
$P = \mathrm{softmax}(S)$, dropout rate $p = 1/2$, and binary mask $M = E_{00}$, we have
$\kappa_{\mathrm{softmax}} = 1 < \sqrt{2} = \kappa'_{\mathrm{softmax}}$. -/
theorem exists_post_softmax_dropout_kappa_increase :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := rowSoftmax S
    let p : ℝ := 1 / 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    0 < p ∧ p < 1 ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      softmaxCondNumber S P = 1 ∧
      postSoftmaxDropoutCondNumber p S M P = Real.sqrt 2 ∧
      softmaxCondNumber S P < postSoftmaxDropoutCondNumber p S M P := by
  intro S P p M
  have hM_bin : ∀ i j : Fin 2, M i j = 0 ∨ M i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [M]
  have hS_norm : ‖S‖ = 2 := (sq_eq_sq₀ (norm_nonneg S) (by norm_num)).mp (by
    rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [S]; norm_num)
  have hP_entry : ∀ i j : Fin 2, P i j = 1 / 2 := fun i j ↦ by
    change Finset.univ.softmax (fun _ : Fin 2 ↦ (1 : ℝ)) j = 1 / 2
    simpa [Fintype.card_fin] using Finset.softmax_const Finset.univ_nonempty (1 : ℝ) j
  have hP_norm : ‖P‖ = 1 := (sq_eq_sq₀ (norm_nonneg P) zero_le_one).mp (by
    rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hP_entry]; norm_num)
  have hP_row : ∀ i : Fin 2, P i = Finset.univ.softmax (0 : Fin 2 → ℝ) := fun i ↦ by
    ext j; rw [hP_entry i j]; fin_cases j
    · exact l2OpNorm_softmaxJac_twoWayTie.1.symm
    · exact l2OpNorm_softmaxJac_twoWayTie.2.1.symm
  have hd_smx : softmaxDiffNorm P = 1 / 2 := by
    refine le_antisymm
      (Real.iSup_le (fun i ↦ by rw [hP_row i]; exact l2OpNorm_softmaxJac_twoWayTie.2.2.le)
        (by norm_num))
      (le_trans (by rw [hP_row 0]; exact l2OpNorm_softmaxJac_twoWayTie.2.2.ge)
        (l2OpNorm_softmaxJac_row_le_softmaxDiffNorm P 0))
  have hkappa : softmaxCondNumber S P = 1 := by
    rw [softmaxCondNumber, hS_norm, hP_norm, hd_smx]; norm_num
  have hP'_norm : ‖invertedDropout p M P‖ = 1 := by
    have hP'_eq : invertedDropout p M P = Matrix.single 0 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [invertedDropout_apply, M, p, hP_entry]
    rw [hP'_eq]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp
  have hrow1_zero : Matrix.diagonal (fun j : Fin 2 ↦ M 1 j / p) * softmaxJac (P 1) = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [M, p]
  have hrow0_norm :
      Matrix.l2OpNorm (Matrix.diagonal (fun j : Fin 2 ↦ M 0 j / p) * softmaxJac (P 0)) =
        1 / Real.sqrt 2 := by
    set A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun j : Fin 2 ↦ M 0 j / p) * softmaxJac (P 0)
    have hA : A 0 0 = 1 / 2 ∧ A 0 1 = -(1 / 2) ∧ A 1 0 = 0 ∧ A 1 1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, M, p, hP_entry]
      norm_num
    have hAx : ∀ x : EuclideanSpace ℝ (Fin 2),
        (Matrix.toEuclideanRectCLM A x).ofLp 0 = (1 / 2) * (x.ofLp 0 - x.ofLp 1) ∧
        (Matrix.toEuclideanRectCLM A x).ofLp 1 = 0 := fun x ↦ by
      refine ⟨?_, ?_⟩
      · change (A *ᵥ x.ofLp) 0 = _
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA.1, hA.2.1]; ring
      · change (A *ᵥ x.ofLp) 1 = _
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA.2.2.1, hA.2.2.2]; ring
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2OpNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, (hAx x).1, (hAx x).2]
      simp only [Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
      have hx_norm : ‖x‖ = Real.sqrt 2 := by
        have hx_sq : ‖x‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
        rw [← hx_sq, Real.sqrt_sq (norm_nonneg x)]
      have hTx1 : ‖Matrix.toEuclideanRectCLM A x‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (hAx x).1, (hAx x).2]
          simp [x]; norm_num)
      have hTx_norm : ‖Matrix.toEuclideanRectCLM A x‖ = (1 / Real.sqrt 2) * ‖x‖ := by
        rw [hTx1, hx_norm]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]
      have hop := (Matrix.toEuclideanRectCLM A).le_opNorm x
      rw [← Matrix.l2OpNorm_def, hTx_norm, hx_norm] at hop
      exact le_of_mul_le_mul_right hop (Real.sqrt_pos.mpr (by norm_num))
  have hd'_smx : postSoftmaxDropoutDiffNorm p M P = 1 / Real.sqrt 2 := by
    refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (by positivity))
      (hrow0_norm.ge.trans (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦
        Matrix.l2OpNorm (Matrix.diagonal (fun j ↦ M i j / p) * softmaxJac (P i)))) 0))
    fin_cases i
    · exact hrow0_norm.le
    · have h1_eq : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
      rw [h1_eq, hrow1_zero, Matrix.l2OpNorm_zero]; positivity
  have hkappa' : postSoftmaxDropoutCondNumber p S M P = Real.sqrt 2 := by
    rw [postSoftmaxDropoutCondNumber, hS_norm, hP'_norm, hd'_smx]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]; linarith
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨by norm_num [p], by norm_num [p], hM_bin, hkappa, hkappa', by linarith⟩

/-- **Sharp repair for Appendix A.7**: Under post-softmax inverted dropout with mask
`0 ≤ M i j ≤ 1` and rate `0 < p`, whenever `0 < ‖Drop_p(P)‖`, the condition number satisfies
$\kappa'_{\mathrm{softmax}} \le (\|P\| / (p \|P'\|)) \kappa_{\mathrm{softmax}}$. -/
theorem post_softmax_dropout_kappa_le [Fintype m] [Fintype n] [DecidableEq n]
    (S M : Matrix m n ℝ) {p : ℝ} (hp : 0 < p)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_le : ∀ i j, M i j ≤ 1)
    (hP'_pos : 0 < ‖invertedDropout p M (rowSoftmax S)‖) :
    postSoftmaxDropoutCondNumber p S M (rowSoftmax S) ≤
      (‖rowSoftmax S‖ / (p * ‖invertedDropout p M (rowSoftmax S)‖)) *
        softmaxCondNumber S (rowSoftmax S) := by
  set P : Matrix m n ℝ := rowSoftmax S
  set P' : Matrix m n ℝ := invertedDropout p M P
  have hd'_le : postSoftmaxDropoutDiffNorm p M P ≤ (1 / p) * softmaxDiffNorm P :=
    Real.iSup_le (fun i ↦
      (l2OpNorm_diagonal_mask_mul_le hp (hM_nonneg i) (hM_le i) (softmaxJac (P i))).trans
        (mul_le_mul_of_nonneg_left (l2OpNorm_softmaxJac_row_le_softmaxDiffNorm P i)
          (div_nonneg zero_le_one hp.le)))
      (mul_nonneg (div_nonneg zero_le_one hp.le) (softmaxDiffNorm_nonneg P))
  have hP_ne : ‖P‖ ≠ 0 := fun hP0 ↦ by
    have hP'_zero : P' = 0 := by ext i j; simp [P', invertedDropout_apply, norm_eq_zero.mp hP0]
    rw [hP'_zero, norm_zero] at hP'_pos; exact lt_irrefl 0 hP'_pos
  exact (mul_le_mul_of_nonneg_left hd'_le (div_nonneg (norm_nonneg S) hP'_pos.le)).trans_eq
    (by rw [softmaxCondNumber]; field_simp [hp.ne', hP'_pos.ne', hP_ne])

/-- Exact invariance $\kappa'_{\mathrm{softmax}} = \kappa_{\mathrm{softmax}}$ when the dropout
mask is identically `1` (`P' = (1 / p) • P`). -/
theorem post_softmax_dropout_kappa_full_mask [Fintype m] [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) {p : ℝ} (hp : 0 < p) :
    postSoftmaxDropoutCondNumber p S (Matrix.of fun _ _ ↦ 1) (rowSoftmax S) =
      softmaxCondNumber S (rowSoftmax S) := by
  set P : Matrix m n ℝ := rowSoftmax S
  set M1 : Matrix m n ℝ := Matrix.of fun _ _ ↦ 1
  have hP'_norm : ‖invertedDropout p M1 P‖ = (1 / p) * ‖P‖ := by
    rw [invertedDropout_const_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hd'_eq : postSoftmaxDropoutDiffNorm p M1 P = (1 / p) * softmaxDiffNorm P := by
    have hrow : ∀ i : m,
        Matrix.l2OpNorm (Matrix.diagonal (fun j : n ↦ M1 i j / p) * softmaxJac (P i)) =
          (1 / p) * Matrix.l2OpNorm (softmaxJac (P i)) := fun i ↦ by
      have hmat : Matrix.diagonal (fun j : n ↦ M1 i j / p) * softmaxJac (P i) =
          (1 / p) • softmaxJac (P i) := by ext a b; simp [M1, Matrix.diagonal_mul]
      rw [hmat, Matrix.l2OpNorm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [postSoftmaxDropoutDiffNorm, softmaxDiffNorm_def, hrow]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
  rw [postSoftmaxDropoutCondNumber, hP'_norm, hd'_eq, softmaxCondNumber]; field_simp [hp.ne']

end PostSoftmaxDropout

end DropoutSensitivity

end Papers.arxiv_2510_21770
