module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05409.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Directional Poincaré Inequality on Compact Lie Groups

This module formalizes Section 3.1 of Dattori da Silva and Pedroso Kowacs
(`arXiv:2510.05409`):

1. **Mean-zero necessity and one-dimensional reduction (Proposition 3.1)**:
   `directional_poincare_meanZero_mp` proves unconditionally that a directional Poincaré
   inequality on mean-value-zero functions in `H^1(G)` forces `\lambda_{\min}[\sigma_Y(\xi)] \ge
   C \langle \xi \rangle^{-(\delta - 1)}` for every non-trivial `[\xi] \in \widehat{G}`, while
   `directional_poincare_meanZero_of_dim_eq_one` proves the full equivalence unconditionally when
   all irreducible representations are one-dimensional (e.g. on any torus; the general compact
   Lie group sufficiency and torus rigidity (Corollary 3.2) are proved
   unconditionally in `Papers.arxiv_2510_05409.GreenfieldWallach`).
2. **Fourier characterization of `(\ker P|_{H^{m+s}(G)})^\perp` (Definition 3.3,
   Proposition 3.4)**:
   `orthKerSobolev` and `mem_orthKerSobolev_iff_cols_mem_orthKer` prove that `f \in (\ker
   P|_{H^{m+s}(G)})^\perp` if and only if for every `[\xi] \in \widehat{G}`, every column of
   `\widehat{f}(\xi)` belongs to `(\ker \sigma_P(\xi))^\perp`.
3. **Main directional Poincaré theorem (Theorem 3.5)**:
   `directional_poincare_general_iff` proves unconditionally that for a left-invariant real vector
   field `Y` on a compact Lie group `G` and `\delta \ge 1`, a directional Poincaré inequality
   holds on `(\ker Y|_{H^1(G)})^\perp` if and only if `\lambda_{\min}^{>0}[\sigma_Y(\xi)] \ge
   C \langle \xi \rangle^{-(\delta - 1)}` whenever `\sigma_Y(\xi) \ne 0`, with explicit constant
   `\frac{\sqrt{3} C}{(4 \sqrt{C_1})^{\delta - 1}}`.
4. **General Fourier multipliers and composed inequalities (Corollary 3.6,
   Proposition 3.7)**:
   `directional_poincare_multiplier_iff` extends the characterization to general Fourier
   multipliers (with the sharp guard `\delta = 1 \vee \sigma_P(\mathbf{1}_G) = 0`;
   `coro_poincare_multipliers_counterexample_id` exhibits the failure at `P = \mathrm{Id}`,
   `\delta = 2`, `f = \mathbf{1}_G` when both fail), and `composed_ineq_normal` /
   `composed_ineq_vectorField` establish the iterated second-order inequalities.

## Main declarations

* `Papers.arxiv_2510_05409.directional_poincare_meanZero_mp`,
  `Papers.arxiv_2510_05409.directional_poincare_meanZero_of_dim_eq_one`
* `Papers.arxiv_2510_05409.orthKerSobolev`,
  `Papers.arxiv_2510_05409.mem_orthKerSobolev_iff_cols_mem_orthKer`
* `Papers.arxiv_2510_05409.directional_poincare_general_iff`
* `Papers.arxiv_2510_05409.directional_poincare_multiplier_iff`,
  `Papers.arxiv_2510_05409.coro_poincare_multipliers_counterexample_id`
* `Papers.arxiv_2510_05409.composed_ineq_normal`,
  `Papers.arxiv_2510_05409.composed_ineq_normal_orthKer`,
  `Papers.arxiv_2510_05409.composed_ineq_vectorField`

## Source correspondence

* `main.tex`:
  * Proposition 3.1: `directional_poincare_meanZero_mp`,
    `directional_poincare_meanZero_of_dim_eq_one`.
  * Definition 3.3: `orthKerSobolev`.
  * Proposition 3.4: `mem_orthKerSobolev_iff_cols_mem_orthKer`.
  * Theorem 3.5: `directional_poincare_general_iff`.
  * Corollary 3.6: `directional_poincare_multiplier_iff`.
  * Proposition 3.7: `composed_ineq_normal`,
    `composed_ineq_normal_orthKer`.
  * Unnumbered Corollary (Section 3.1): `composed_ineq_vectorField`,
    `composed_ineq_vectorField_orthKer`.
-/

public section

open MeasureTheory Filter Matrix
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2510_05409

section SingleModeHelpers

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Single-mode Fourier sequence supported at `i₀` with vector `v` in column `j₀` and `0` in all
other columns and modes. -/
noncomputable def singleModeCol [DecidableEq ι] (i₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    FourierSeq models :=
  fun i =>
    if h : i = i₀ then
      h ▸ Matrix.of fun r c => if c = j₀ then v r else 0
    else 0

@[simp]
theorem singleModeCol_apply_self [DecidableEq ι] (i₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    singleModeCol i₀ v j₀ i₀ = Matrix.of fun r c => if c = j₀ then v r else 0 := by
  simp [singleModeCol]

@[simp]
theorem singleModeCol_apply_ne [DecidableEq ι] {i i₀ : ι} (h : i ≠ i₀)
    (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    singleModeCol i₀ v j₀ i = 0 := by
  simp [singleModeCol, h]

/-- Hilbert--Schmidt norm squared of `singleModeCol i₀ v j₀` at `i₀` equals `‖v‖^2`. -/
theorem hsNorm_sq_singleModeCol_self [DecidableEq ι] (i₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    hsNorm (singleModeCol i₀ v j₀ i₀) ^ 2 = ‖v‖ ^ 2 := by
  rw [singleModeCol_apply_self, hsNorm_sq, EuclideanSpace.norm_sq_eq, Finset.sum_comm]
  have hcol : ∀ c : Fin (models i₀).dim,
      ∑ r : Fin (models i₀).dim, ‖(if c = j₀ then v r else 0)‖ ^ 2 =
        if c = j₀ then ∑ r : Fin (models i₀).dim, ‖v r‖ ^ 2 else 0 := by
    intro c
    split_ifs <;> simp
  simp only [Matrix.of_apply, hcol, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `singleModeCol i₀ v j₀` belongs to `H^s(G)` for every `s ∈ ℝ`. -/
theorem memSobolev_singleModeCol [DecidableEq ι] (ν : ι → ℝ) (s : ℝ) (i₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    MemSobolev ν s (singleModeCol i₀ v j₀) := by
  rw [memSobolev_def]
  refine summable_of_ne_finset_zero (s := {i₀}) fun i hi => ?_
  rw [Finset.mem_singleton] at hi
  simp [singleModeCol_apply_ne hi]

/-- Sobolev norm squared of `singleModeCol i₀ v j₀`. -/
theorem sobolevNorm_sq_singleModeCol [DecidableEq ι] {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (s : ℝ)
    (i₀ : ι) (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    sobolevNorm ν s (singleModeCol i₀ v j₀) ^ 2 =
      ((models i₀).dim : ℝ) * laplacianWeight (ν i₀) ^ (2 * s) * ‖v‖ ^ 2 := by
  rw [sobolevNorm_sq hν, tsum_eq_single i₀]
  · rw [hsNorm_sq_singleModeCol_self]
  · intro i hi
    simp [singleModeCol_apply_ne hi]

/-- Gradient norm squared of `singleModeCol i₀ v j₀`. -/
theorem gradientNorm_sq_singleModeCol [DecidableEq ι] {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (i₀ : ι) (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    gradientNorm ν (singleModeCol i₀ v j₀) ^ 2 = ((models i₀).dim : ℝ) * ν i₀ * ‖v‖ ^ 2 := by
  rw [gradientNorm_sq hν, gradientNormSq_def, tsum_eq_single i₀]
  · rw [hsNorm_sq_singleModeCol_self]
  · intro i hi
    simp [singleModeCol_apply_ne hi]

/-- Applying `σ` to `singleModeCol i₀ v j₀` yields
`singleModeCol i₀ (Matrix.toEuclideanLin (σ i₀) v) j₀`. -/
theorem multiplierApply_singleModeCol [DecidableEq ι]
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) (i₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models i₀).dim)) (j₀ : Fin (models i₀).dim) :
    multiplierApply σ (singleModeCol i₀ v j₀) =
      singleModeCol i₀ (Matrix.toEuclideanLin (σ i₀) v) j₀ := by
  ext i r c
  by_cases hi : i = i₀
  · subst hi
    simp only [multiplierApply_apply, singleModeCol_apply_self, Matrix.mul_apply, Matrix.of_apply]
    by_cases hc : c = j₀
    · subst hc
      simp [Matrix.mulVec, dotProduct]
    · simp [hc]
  · simp [multiplierApply_apply, singleModeCol_apply_ne hi]

end SingleModeHelpers

/-! ### 1. Necessity of lower bounds and Greenfield--Wallach torus rigidity -/

section PropNecessary

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- **Proposition 3.1, necessity direction**:
If a left-invariant operator `Y` with symbol `\sigma_Y` satisfies the directional Poincaré
inequality on all mean-value-zero `u \in H^1(G)` (`u i₀ = 0`), then there exists `C > 0` such that
`\lambda_{\min}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}` for all non-trivial
`[\xi] \ne [\mathbf{1}_G]`. -/
theorem directional_poincare_meanZero_mp {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ}
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hP : ∃ c > 0, ∀ u : FourierSeq models, MemSobolev ν 1 u → u i₀ = 0 →
      gradientNorm ν u ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply σ u) ≥
        c * sobolevNorm ν 0 u ^ δ) :
    ∃ C > 0, ∀ i : ι, i ≠ i₀ →
      smallestSingularValue (σ i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1)) := by
  classical
  obtain ⟨c, hc, hP⟩ := hP
  by_contra! hno
  -- Case 1: some non-trivial mode `i₁ ≠ i₀` has `\lambda_{\min}[\sigma(i₁)] = 0`.
  by_cases hzero : ∃ i₁ : ι, i₁ ≠ i₀ ∧ smallestSingularValue (σ i₁) = 0
  · obtain ⟨i₁, hi₁, hsv0⟩ := hzero
    obtain ⟨v₀, hv₀_norm, hv₀_apply⟩ :=
      exists_unit_norm_apply_eq_smallestSingularValue (σ i₁) (models i₁).dim_pos
    rw [hsv0] at hv₀_apply
    let j₀ : Fin (models i₁).dim := ⟨0, (models i₁).dim_pos⟩
    let u := singleModeCol i₁ v₀ j₀
    have hu_mem : MemSobolev ν 1 u := memSobolev_singleModeCol ν 1 i₁ v₀ j₀
    have hu_zero : u i₀ = 0 := singleModeCol_apply_ne (Ne.symm hi₁) v₀ j₀
    have hu_l2 : sobolevNorm ν 0 u = Real.sqrt (models i₁).dim := by
      have hsq := sobolevNorm_sq_singleModeCol hν 0 i₁ v₀ j₀
      rw [hv₀_norm, one_pow, mul_one, mul_zero, Real.rpow_zero, mul_one] at hsq
      rw [← Real.sqrt_sq (sobolevNorm_nonneg ν 0 u), hsq]
    have hPu_l2 : sobolevNorm ν 0 (multiplierApply σ u) = 0 := by
      rw [multiplierApply_singleModeCol]
      have hsq := sobolevNorm_sq_singleModeCol hν 0 i₁ (Matrix.toEuclideanLin (σ i₁) v₀) j₀
      rw [hv₀_apply, zero_pow two_ne_zero, mul_zero] at hsq
      nlinarith [sobolevNorm_nonneg ν 0 (singleModeCol i₁ (Matrix.toEuclideanLin (σ i₁) v₀) j₀)]
    have hineq := hP u hu_mem hu_zero
    rw [hPu_l2, mul_zero, hu_l2] at hineq
    have hdim_pos : (0 : ℝ) < Real.sqrt (models i₁).dim :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (models i₁).dim_pos)
    have hrhs_pos : 0 < c * (Real.sqrt (models i₁).dim) ^ δ :=
      mul_pos hc (Real.rpow_pos_of_pos hdim_pos δ)
    linarith
  -- Case 2: `\lambda_{\min}[\sigma(i)] > 0` for all `i ≠ i₀`, but decays faster than
  -- `n⁻¹ \langle i \rangle^{-(\delta - 1)}`.
  · push Not at hzero
    obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (inv_pos.mpr hc) hn
    obtain ⟨i_n, hi_n, hlt_n⟩ := hno (1 / (n : ℝ)) (one_div_pos.mpr hn_pos)
    obtain ⟨v_n, hv_norm, hv_apply⟩ :=
      exists_unit_norm_apply_eq_smallestSingularValue (σ i_n) (models i_n).dim_pos
    let j₀ : Fin (models i_n).dim := ⟨0, (models i_n).dim_pos⟩
    let u := singleModeCol i_n v_n j₀
    have hu_mem : MemSobolev ν 1 u := memSobolev_singleModeCol ν 1 i_n v_n j₀
    have hu_zero : u i₀ = 0 := singleModeCol_apply_ne (Ne.symm hi_n) v_n j₀
    have hu_l2 : sobolevNorm ν 0 u = Real.sqrt (models i_n).dim := by
      have hsq := sobolevNorm_sq_singleModeCol hν 0 i_n v_n j₀
      rw [hv_norm, one_pow, mul_one, mul_zero, Real.rpow_zero, mul_one] at hsq
      rw [← Real.sqrt_sq (sobolevNorm_nonneg ν 0 u), hsq]
    have hu_grad : gradientNorm ν u ≤ Real.sqrt (models i_n).dim * laplacianWeight (ν i_n) := by
      have hsq := gradientNorm_sq_singleModeCol hν i_n v_n j₀
      rw [hv_norm, one_pow, mul_one] at hsq
      have hle :
          gradientNorm ν u ^ 2 ≤ (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (laplacianEigenvalue_le_weight_sq (hν i_n))
          (Nat.cast_nonneg _)
      nlinarith [gradientNorm_nonneg ν u,
        mul_nonneg (Real.sqrt_nonneg (models i_n).dim) (laplacianWeight_pos (hν i_n)).le]
    have hPu_l2 : sobolevNorm ν 0 (multiplierApply σ u) =
        Real.sqrt (models i_n).dim * smallestSingularValue (σ i_n) := by
      rw [multiplierApply_singleModeCol]
      have hsq := sobolevNorm_sq_singleModeCol hν 0 i_n (Matrix.toEuclideanLin (σ i_n) v_n) j₀
      rw [hv_apply, mul_zero, Real.rpow_zero, mul_one] at hsq
      have hprod : (Real.sqrt (models i_n).dim * smallestSingularValue (σ i_n)) ^ 2 =
          sobolevNorm ν 0 (singleModeCol i_n (Matrix.toEuclideanLin (σ i_n) v_n) j₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
      nlinarith [sobolevNorm_nonneg ν 0 (singleModeCol i_n (Matrix.toEuclideanLin (σ i_n) v_n) j₀),
        mul_nonneg (Real.sqrt_nonneg (models i_n).dim) (smallestSingularValue_nonneg (σ i_n))]
    have hineq := hP u hu_mem hu_zero
    rw [hPu_l2, hu_l2] at hineq
    have hdim_pos : (0 : ℝ) < Real.sqrt (models i_n).dim :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (models i_n).dim_pos)
    have hw_pos : 0 < laplacianWeight (ν i_n) := laplacianWeight_pos (hν i_n)
    have hgrad_pow : gradientNorm ν u ^ (δ - 1) ≤
        (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ (δ - 1) :=
      Real.rpow_le_rpow (gradientNorm_nonneg ν u) hu_grad (by linarith)
    have hprod_lt : gradientNorm ν u ^ (δ - 1) *
        (Real.sqrt (models i_n).dim * smallestSingularValue (σ i_n)) <
        (1 / (n : ℝ)) * (Real.sqrt (models i_n).dim) ^ δ := by
      calc gradientNorm ν u ^ (δ - 1) *
              (Real.sqrt (models i_n).dim * smallestSingularValue (σ i_n))
          ≤ (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ (δ - 1) *
              (Real.sqrt (models i_n).dim * smallestSingularValue (σ i_n)) := by
            gcongr
            exact mul_nonneg hdim_pos.le (smallestSingularValue_nonneg _)
        _ < (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ (δ - 1) *
              (Real.sqrt (models i_n).dim *
                ((1 / (n : ℝ)) * laplacianWeight (ν i_n) ^ (-(δ - 1)))) := by
            gcongr
        _ = (1 / (n : ℝ)) * ((Real.sqrt (models i_n).dim) ^ (δ - 1) *
              (Real.sqrt (models i_n).dim) ^ (1 : ℝ)) *
              (laplacianWeight (ν i_n) ^ (δ - 1) * laplacianWeight (ν i_n) ^ (-(δ - 1))) := by
            rw [Real.mul_rpow hdim_pos.le hw_pos.le, Real.rpow_one]
            ring
        _ = (1 / (n : ℝ)) * (Real.sqrt (models i_n).dim) ^ δ := by
            rw [← Real.rpow_add hdim_pos, ← Real.rpow_add hw_pos,
              show δ - 1 + 1 = δ by ring, show δ - 1 + -(δ - 1) = 0 by ring,
              Real.rpow_zero, mul_one]
    have h1n_lt_c : 1 / (n : ℝ) < c := by
      rw [one_div]
      exact inv_lt_of_inv_lt₀ hc hn
    have hrhs_gt : (1 / (n : ℝ)) * (Real.sqrt (models i_n).dim) ^ δ <
        c * (Real.sqrt (models i_n).dim) ^ δ := by
      gcongr
    linarith

/-- Global matrix symbol `\sigma_Y(\xi)` of a real left-invariant vector field `Y` on a compact
connected Lie group `G`: an order-`1` Fourier multiplier whose matrix symbol is skew-Hermitian on
every unitary representation (`\sigma_Y(\xi)^* = -\sigma_Y(\xi)`) and vanishes on the trivial
representation (`\sigma_Y(\mathbf{1}_G) = 0`). -/
structure RealVectorFieldSymbol (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (i₀ : ι) extends
    FourierMultiplierSymbol models ν 1 where
  /-- Skew-Hermitian symmetry `\sigma_Y(\xi)^* = -\sigma_Y(\xi)` of a real vector field. -/
  skew_hermitian : ∀ i : ι, (symbol i)ᴴ = -symbol i
  /-- Vanishing `\sigma_Y(\mathbf{1}_G) = 0` on the trivial representation. -/
  symbol_trivial : symbol i₀ = 0

end PropNecessary

/-! ### 2. Orthogonal complement of the kernel in Sobolev space (Definition 3.3,
Proposition 3.4) -/

section OrthKer

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- **Definition 3.3**: the orthogonal complement `(\ker P|_{H^{m+s}(G)})^\perp`
inside `H^{m+s}(G)` with respect to the `H^{m+s}(G)` inner product. -/
@[expose] def orthKerSobolev (ν : ι → ℝ) (m s : ℝ)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) :
    Set (FourierSeq models) :=
  {f | MemSobolev ν (m + s) f ∧
    ∀ u : FourierSeq models, MemSobolev ν (m + s) u → multiplierApply σ u = 0 →
      sobolevInner ν (m + s) f u = 0}

theorem mem_orthKerSobolev_iff (ν : ι → ℝ) (m s : ℝ)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (f : FourierSeq models) :
    f ∈ orthKerSobolev ν m s σ ↔
      MemSobolev ν (m + s) f ∧
      ∀ u : FourierSeq models, MemSobolev ν (m + s) u → multiplierApply σ u = 0 →
        sobolevInner ν (m + s) f u = 0 :=
  Iff.rfl

/-- **Proposition 3.4**:
A distribution `f \in H^{m+s}(G)` belongs to `(\ker P|_{H^{m+s}(G)})^\perp` if and only if for
every `[\xi] \in \widehat{G}`, every column of `\widehat{f}(\xi)` belongs to
`(\ker \sigma_P(\xi))^\perp`. -/
theorem mem_orthKerSobolev_iff_cols_mem_orthKer {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (m s : ℝ) (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    {f : FourierSeq models} (hf : MemSobolev ν (m + s) f) :
    f ∈ orthKerSobolev ν m s σ ↔
      ∀ (i : ι) (j : Fin (models i).dim),
        (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
          EuclideanSpace ℂ (Fin (models i).dim)) ∈
          (LinearMap.ker (Matrix.toEuclideanLin (σ i)))ᗮ := by
  classical
  rw [mem_orthKerSobolev_iff]
  refine ⟨fun ⟨_, horth⟩ i j => ?_, fun hcols => ⟨hf, fun u _ hu0 => ?_⟩⟩
  · rw [Submodule.mem_orthogonal]
    intro v hv
    let u := singleModeCol i v j
    have hu_mem : MemSobolev ν (m + s) u := memSobolev_singleModeCol ν (m + s) i v j
    have hu_ker : multiplierApply σ u = 0 := by
      rw [multiplierApply_singleModeCol]
      have hv0 : Matrix.toEuclideanLin (σ i) v = 0 := LinearMap.mem_ker.mp hv
      ext i' r c
      by_cases hi : i' = i
      · subst hi
        simp [hv0]
      · simp [singleModeCol_apply_ne hi]
    have hinner := horth u hu_mem hu_ker
    rw [sobolevInner_def, tsum_eq_single i] at hinner
    · have hdim_ne : ((models i).dim : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (models i).dim_pos.ne'
      have hw_ne : ((laplacianWeight (ν i) ^ (2 * (m + s)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (laplacianWeight_pos (hν i)) _).ne'
      simp only [hdim_ne, hw_ne, mul_eq_zero, false_or] at hinner
      rw [hsInner_eq_sum_cols, Finset.sum_eq_single j] at hinner
      · have hcol_eq : (WithLp.toLp 2 (fun r : Fin (models i).dim => u i r j) :
            EuclideanSpace ℂ (Fin (models i).dim)) = v := by
          ext r
          simp [u]
        rw [hcol_eq] at hinner
        exact inner_eq_zero_symm.mp hinner
      · intro c _ hc
        have hcol0 : (WithLp.toLp 2 (fun r : Fin (models i).dim => u i r c) :
            EuclideanSpace ℂ (Fin (models i).dim)) = 0 := by
          ext r
          simp [u, hc]
        rw [hcol0, inner_zero_right]
      · intro hj_not
        exact absurd (Finset.mem_univ j) hj_not
    · intro i' hi'
      simp [u, singleModeCol_apply_ne hi', hsInner_def]
  · rw [sobolevInner_def]
    have hterm : ∀ i : ι,
        ((models i).dim : ℂ) * (laplacianWeight (ν i) ^ (2 * (m + s)) : ℝ) *
          hsInner (f i) (u i) = 0 := by
      intro i
      have hker_col : ∀ j : Fin (models i).dim,
          (WithLp.toLp 2 (fun r : Fin (models i).dim => u i r j) :
            EuclideanSpace ℂ (Fin (models i).dim)) ∈
            LinearMap.ker (Matrix.toEuclideanLin (σ i)) := by
        intro j
        rw [LinearMap.mem_ker]
        ext r
        have h0 := congrFun (congrFun (congrFun hu0 i) r) j
        simpa [multiplierApply_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h0
      rw [hsInner_eq_sum_cols]
      have hsum0 : ∑ j : Fin (models i).dim,
          ⟪(WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
              EuclideanSpace ℂ (Fin (models i).dim)),
            (WithLp.toLp 2 (fun r : Fin (models i).dim => u i r j) :
              EuclideanSpace ℂ (Fin (models i).dim))⟫_ℂ = 0 :=
        Finset.sum_eq_zero fun j _ =>
          inner_eq_zero_symm.mp
            ((Submodule.mem_orthogonal _ _).mp (hcols i j) _ (hker_col j))
      rw [hsum0, mul_zero]
    simp [hterm]

/-- When `\sigma(i) = 0`, any `f \in (\ker P|_{H^{m+s}(G)})^\perp` satisfies
`\widehat{f}(i) = 0`. -/
theorem apply_eq_zero_of_mem_orthKerSobolev_of_symbol_eq_zero {ν : ι → ℝ}
    (hν : ∀ i, 0 ≤ ν i) {m s : ℝ}
    {σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ}
    {f : FourierSeq models} (hf : f ∈ orthKerSobolev ν m s σ) {i : ι} (hσ0 : σ i = 0) :
    f i = 0 := by
  have hcols := (mem_orthKerSobolev_iff_cols_mem_orthKer hν m s σ hf.1).mp hf i
  ext r j
  have hv := hcols j
  rw [hσ0, map_zero, LinearMap.ker_zero, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv
  exact congrFun (congrArg WithLp.ofLp hv) r

end OrthKer

/-! ### 3. Main directional Poincaré theorem (Theorem 3.5) -/

section MainTheorem

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Tail truncation bound (Eq. (3.8)): for any `g \in H^1(G)` with `\|g\|_{L^2} > 0`
and `\|\nabla g\|_{L^2} > 0`, the `L^2` energy on modes with
`\sqrt{\nu_i} < 2 \|\nabla g\|_{L^2} / \|g\|_{L^2}` is at least `\frac{3}{4} \|g\|_{L^2}^2`. -/
theorem low_frequency_l2_energy_ge {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {g : FourierSeq models}
    (hg1 : MemSobolev ν 1 g) (hg_pos : 0 < sobolevNorm ν 0 g)
    (hG_pos : 0 < gradientNorm ν g) :
    (3 / 4 : ℝ) * sobolevNorm ν 0 g ^ 2 ≤
      ∑' i : ι, if Real.sqrt (ν i) < 2 * (gradientNorm ν g / sobolevNorm ν 0 g) then
        ((models i).dim : ℝ) * hsNorm (g i) ^ 2
      else 0 := by
  classical
  set R := 2 * (gradientNorm ν g / sobolevNorm ν 0 g)
  have hR_pos : 0 < R := by positivity
  have hL2_sum : Summable fun i : ι => ((models i).dim : ℝ) * hsNorm (g i) ^ 2 := by
    simpa [memSobolev_def] using hg1.of_nonneg_of_le
      (fun i => by positivity) (fun i => by
        have hw1 : (1 : ℝ) ≤ laplacianWeight (ν i) ^ (2 * (1 : ℝ)) := by
          rw [show (2 * (1 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
          nlinarith [one_le_laplacianWeight (hν i)]
        calc ((models i).dim : ℝ) * hsNorm (g i) ^ 2
            = ((models i).dim : ℝ) * ((1 : ℝ) * hsNorm (g i) ^ 2) := by ring
          _ ≤ ((models i).dim : ℝ) * (laplacianWeight (ν i) ^ (2 * (1 : ℝ)) *
                hsNorm (g i) ^ 2) := by gcongr
          _ = ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * (1 : ℝ)) *
                hsNorm (g i) ^ 2 := by ring)
  have hGrad_sum : Summable fun i : ι => ((models i).dim : ℝ) * ν i * hsNorm (g i) ^ 2 := by
    refine hg1.of_nonneg_of_le (fun i => by have := hν i; positivity) (fun i => ?_)
    have hpow : laplacianWeight (ν i) ^ (2 * (1 : ℝ)) = laplacianWeight (ν i) ^ 2 := by norm_num
    rw [hpow]
    gcongr
    exact laplacianEigenvalue_le_weight_sq (hν i)
  let low : ι → ℝ := fun i =>
    if Real.sqrt (ν i) < R then ((models i).dim : ℝ) * hsNorm (g i) ^ 2 else 0
  let high : ι → ℝ := fun i =>
    if R ≤ Real.sqrt (ν i) then ((models i).dim : ℝ) * hsNorm (g i) ^ 2 else 0
  have hsplit : ∀ i : ι,
      low i + high i = ((models i).dim : ℝ) * hsNorm (g i) ^ 2 := by
    intro i
    simp only [low, high]
    split_ifs <;> linarith
  have hlow_sum : Summable low :=
    hL2_sum.of_nonneg_of_le (fun i => by simp only [low]; split_ifs <;> positivity)
      (fun i => by simp only [low]; split_ifs <;> [exact le_rfl; positivity])
  have hhigh_sum : Summable high :=
    hL2_sum.of_nonneg_of_le (fun i => by simp only [high]; split_ifs <;> positivity)
      (fun i => by simp only [high]; split_ifs <;> [exact le_rfl; positivity])
  have htot : (∑' i, low i) + (∑' i, high i) = sobolevNorm ν 0 g ^ 2 := by
    rw [← hlow_sum.tsum_add hhigh_sum, sobolevNorm_sq hν]
    refine tsum_congr fun i => ?_
    rw [hsplit i]
    simp
  have hhigh_bound : R ^ 2 * (∑' i, high i) ≤ gradientNorm ν g ^ 2 := by
    rw [← hhigh_sum.tsum_mul_left, gradientNorm_sq hν, gradientNormSq_def]
    refine Summable.tsum_le_tsum (fun i => ?_) (hhigh_sum.mul_left _) hGrad_sum
    simp only [high]
    split_ifs with hRi
    · have hR_sq : R ^ 2 ≤ ν i := by
        have := pow_le_pow_left₀ hR_pos.le hRi 2
        rwa [Real.sq_sqrt (hν i)] at this
      calc R ^ 2 * (((models i).dim : ℝ) * hsNorm (g i) ^ 2)
          = ((models i).dim : ℝ) * R ^ 2 * hsNorm (g i) ^ 2 := by ring
        _ ≤ ((models i).dim : ℝ) * ν i * hsNorm (g i) ^ 2 := by gcongr
    · simp only [mul_zero]
      have := hν i
      positivity
  have hhigh_le_quarter : ∑' i, high i ≤ (1 / 4 : ℝ) * sobolevNorm ν 0 g ^ 2 := by
    have hR_sq_eq : R ^ 2 = 4 * gradientNorm ν g ^ 2 / sobolevNorm ν 0 g ^ 2 := by
      dsimp [R]; ring
    rw [hR_sq_eq] at hhigh_bound
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hg_pos)] at hhigh_bound
    nlinarith [sq_pos_of_pos hG_pos]
  linarith

/-- **Corollary 3.6 / Theorem 3.5**
(`main.tex:394, 505`) for Fourier multipliers and left-invariant vector
fields:
Given a left-invariant multiplier `P` of order `m ∈ ℝ` on a compact Lie group `G` (with
trivial representation index `i₀`, `\nu_{i₀} = 0`, spectral gap `0 < \nu_{\min} \le \nu_i` for
all `i \ne i₀`, and `C_1 = 1 + \nu_{\min}^{-1}`), and `\delta \ge 1` with either `\delta = 1` or
`\sigma_P(\mathbf{1}_G) = 0` (automatic for every left-invariant vector field `Y`),
there exists `c > 0` such that
`\|\nabla_G f\|_{L^2(G)}^{\delta - 1} \|Pf\|_{L^2(G)} \ge c \|f\|_{L^2(G)}^\delta`
for every `f \in (\ker P|_{H^1(G)})^\perp` if and only if there exists `C > 0` such that
`\lambda_{\min}^{>0}[\sigma_P(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}`
for all `[\xi] \in \widehat{G}` with `\sigma_P(\xi) \ne 0`. -/
theorem directional_poincare_multiplier_iff {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    {m : ℝ} (P : FourierMultiplierSymbol models ν m) (hm : m ≤ 1) {δ : ℝ} (hδ : 1 ≤ δ)
    (hZeroMode : δ = 1 ∨ P.symbol i₀ = 0) :
    (∃ c > 0, ∀ f : FourierSeq models, f ∈ orthKerSobolev ν m (1 - m) P.symbol →
      gradientNorm ν f ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply P.symbol f) ≥
        c * sobolevNorm ν 0 f ^ δ) ↔
    (∃ C > 0, ∀ i : ι, P.symbol i ≠ 0 →
      smallestPosSingularValue (P.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1))) := by
  classical
  have hm_eq : m + (1 - m) = 1 := by ring
  constructor
  · rintro ⟨c, hc, hP⟩
    by_contra! hno
    obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (inv_pos.mpr hc) hn
    obtain ⟨i_n, hσ_ne, hlt_n⟩ := hno (1 / (n : ℝ)) (one_div_pos.mpr hn_pos)
    obtain ⟨v_n, hv_orth, hv_norm, hv_apply⟩ :=
      exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue hσ_ne
    let j₀ : Fin (models i_n).dim := ⟨0, (models i_n).dim_pos⟩
    let f := singleModeCol i_n v_n j₀
    have hf1 : MemSobolev ν 1 f := memSobolev_singleModeCol ν 1 i_n v_n j₀
    have hf_orth : f ∈ orthKerSobolev ν m (1 - m) P.symbol := by
      refine (mem_orthKerSobolev_iff_cols_mem_orthKer hν m (1 - m) P.symbol
        (show MemSobolev ν (m + (1 - m)) f by rwa [hm_eq])).mpr ?_
      intro i j
      by_cases hi : i = i_n
      · subst hi
        by_cases hj : j = j₀
        · rw [hj]
          have hcol_eq : (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j₀) :
              EuclideanSpace ℂ (Fin (models i).dim)) = v_n := by
            ext r; simp [f]
          rwa [hcol_eq]
        · have hcol0 : (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
              EuclideanSpace ℂ (Fin (models i).dim)) = 0 := by
            ext r; simp [f, hj]
          rw [hcol0]; exact Submodule.zero_mem _
      · have hcol0 : (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
            EuclideanSpace ℂ (Fin (models i).dim)) = 0 := by
          ext r; simp [f, singleModeCol_apply_ne hi]
        rw [hcol0]; exact Submodule.zero_mem _
    have hf_l2 : sobolevNorm ν 0 f = Real.sqrt (models i_n).dim := by
      have hsq := sobolevNorm_sq_singleModeCol hν 0 i_n v_n j₀
      rw [hv_norm, one_pow, mul_one, mul_zero, Real.rpow_zero, mul_one] at hsq
      rw [← Real.sqrt_sq (sobolevNorm_nonneg ν 0 f), hsq]
    have hf_grad : gradientNorm ν f ≤ Real.sqrt (models i_n).dim * laplacianWeight (ν i_n) := by
      have hsq := gradientNorm_sq_singleModeCol hν i_n v_n j₀
      rw [hv_norm, one_pow, mul_one] at hsq
      have hle :
          gradientNorm ν f ^ 2 ≤ (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (laplacianEigenvalue_le_weight_sq (hν i_n))
          (Nat.cast_nonneg _)
      nlinarith [gradientNorm_nonneg ν f,
        mul_nonneg (Real.sqrt_nonneg (models i_n).dim) (laplacianWeight_pos (hν i_n)).le]
    have hPf_l2 : sobolevNorm ν 0 (multiplierApply P.symbol f) =
        Real.sqrt (models i_n).dim * smallestPosSingularValue (P.symbol i_n) := by
      rw [multiplierApply_singleModeCol]
      have hsq := sobolevNorm_sq_singleModeCol hν 0 i_n
        (Matrix.toEuclideanLin (P.symbol i_n) v_n) j₀
      rw [hv_apply, mul_zero, Real.rpow_zero, mul_one] at hsq
      have hprod :
          (Real.sqrt (models i_n).dim * smallestPosSingularValue (P.symbol i_n)) ^ 2 =
            sobolevNorm ν 0
              (singleModeCol i_n (Matrix.toEuclideanLin (P.symbol i_n) v_n) j₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
      nlinarith [sobolevNorm_nonneg ν 0
          (singleModeCol i_n (Matrix.toEuclideanLin (P.symbol i_n) v_n) j₀),
        mul_nonneg (Real.sqrt_nonneg (models i_n).dim)
          (smallestPosSingularValue_nonneg (P.symbol i_n))]
    have hineq := hP f hf_orth
    rw [hPf_l2, hf_l2] at hineq
    have hdim_pos : (0 : ℝ) < Real.sqrt (models i_n).dim :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (models i_n).dim_pos)
    have hw_pos : 0 < laplacianWeight (ν i_n) := laplacianWeight_pos (hν i_n)
    have hgrad_pow : gradientNorm ν f ^ (δ - 1) ≤
        (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ (δ - 1) :=
      Real.rpow_le_rpow (gradientNorm_nonneg ν f) hf_grad (by linarith)
    have hprod_lt : gradientNorm ν f ^ (δ - 1) *
        (Real.sqrt (models i_n).dim * smallestPosSingularValue (P.symbol i_n)) <
        (1 / (n : ℝ)) * (Real.sqrt (models i_n).dim) ^ δ := by
      calc gradientNorm ν f ^ (δ - 1) *
              (Real.sqrt (models i_n).dim * smallestPosSingularValue (P.symbol i_n))
          ≤ (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ (δ - 1) *
              (Real.sqrt (models i_n).dim * smallestPosSingularValue (P.symbol i_n)) := by
            gcongr
            exact mul_nonneg hdim_pos.le (smallestPosSingularValue_nonneg _)
        _ < (Real.sqrt (models i_n).dim * laplacianWeight (ν i_n)) ^ (δ - 1) *
              (Real.sqrt (models i_n).dim *
                ((1 / (n : ℝ)) * laplacianWeight (ν i_n) ^ (-(δ - 1)))) := by
            gcongr
        _ = (1 / (n : ℝ)) * ((Real.sqrt (models i_n).dim) ^ (δ - 1) *
              (Real.sqrt (models i_n).dim) ^ (1 : ℝ)) *
              (laplacianWeight (ν i_n) ^ (δ - 1) * laplacianWeight (ν i_n) ^ (-(δ - 1))) := by
            rw [Real.mul_rpow hdim_pos.le hw_pos.le, Real.rpow_one]
            ring
        _ = (1 / (n : ℝ)) * (Real.sqrt (models i_n).dim) ^ δ := by
            rw [← Real.rpow_add hdim_pos, ← Real.rpow_add hw_pos,
              show δ - 1 + 1 = δ by ring, show δ - 1 + -(δ - 1) = 0 by ring,
              Real.rpow_zero, mul_one]
    have h1n_lt_c : 1 / (n : ℝ) < c := by
      rw [one_div]; exact inv_lt_of_inv_lt₀ hc hn
    have hrhs_gt : (1 / (n : ℝ)) * (Real.sqrt (models i_n).dim) ^ δ <
        c * (Real.sqrt (models i_n).dim) ^ δ := by
      gcongr
    linarith
  · rintro ⟨C, hC, hsv⟩
    set C₁ : ℝ := 1 + νMin⁻¹
    have hC₁ : 1 < C₁ := by
      have : 0 < νMin⁻¹ := inv_pos.mpr hMin
      linarith
    set c : ℝ := Real.sqrt (3 / 4) * C / (2 * Real.sqrt C₁) ^ (δ - 1)
    have hc : 0 < c := by
      have : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
      have : 0 < Real.sqrt C₁ := Real.sqrt_pos.mpr (by linarith)
      positivity
    refine ⟨c, hc, fun f hf_orth => ?_⟩
    by_cases hf0 : sobolevNorm ν 0 f = 0
    · rw [hf0, Real.zero_rpow (by linarith), mul_zero]
      exact mul_nonneg (Real.rpow_nonneg (gradientNorm_nonneg ν f) _)
        (sobolevNorm_nonneg ν 0 _)
    have hf_pos : 0 < sobolevNorm ν 0 f := lt_of_le_of_ne (sobolevNorm_nonneg ν 0 f) (Ne.symm hf0)
    have hf1 : MemSobolev ν 1 f := hm_eq ▸ hf_orth.1
    have hcols :=
      (mem_orthKerSobolev_iff_cols_mem_orthKer hν m (1 - m) P.symbol hf_orth.1).mp hf_orth
    have hmode_bound : ∀ i : ι,
        C ^ 2 * (((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-2 * (δ - 1)) *
          hsNorm (f i) ^ 2) ≤
        ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * (0 : ℝ)) *
          hsNorm (multiplierApply P.symbol f i) ^ 2 := by
      intro i
      simp only [mul_zero, Real.rpow_zero, mul_one, multiplierApply_apply]
      by_cases hσi : P.symbol i = 0
      · have hfi0 : f i = 0 := apply_eq_zero_of_mem_orthKerSobolev_of_symbol_eq_zero hν hf_orth hσi
        simp [hσi, hfi0]
      · have hsv_i := hsv i hσi
        have hhs_i := smallestPosSingularValue_mul_hsNorm_le hσi (f i) (hcols i)
        have hw_pos : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
        have hsq1 : (C * laplacianWeight (ν i) ^ (-(δ - 1)) * hsNorm (f i)) ^ 2 ≤
            hsNorm (P.symbol i * f i) ^ 2 := by
          refine pow_le_pow_left₀
            (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hw_pos.le _)) (hsNorm_nonneg _)) ?_ 2
          exact (mul_le_mul_of_nonneg_right hsv_i (hsNorm_nonneg _)).trans hhs_i
        have hsq2 : (C * laplacianWeight (ν i) ^ (-(δ - 1)) * hsNorm (f i)) ^ 2 =
            C ^ 2 * (laplacianWeight (ν i) ^ (-2 * (δ - 1)) * hsNorm (f i) ^ 2) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (laplacianWeight (ν i) ^ (-(δ - 1))) 2,
            ← Real.rpow_mul hw_pos.le]
          ring_nf
        rw [hsq2] at hsq1
        calc C ^ 2 * (((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-2 * (δ - 1)) *
                hsNorm (f i) ^ 2)
            = ((models i).dim : ℝ) *
                (C ^ 2 * (laplacianWeight (ν i) ^ (-2 * (δ - 1)) * hsNorm (f i) ^ 2)) := by ring
          _ ≤ ((models i).dim : ℝ) * hsNorm (P.symbol i * f i) ^ 2 := by gcongr
    have hPf_sum : MemSobolev ν 0 (multiplierApply P.symbol f) := by
      have hfm : MemSobolev ν m f :=
        hf1.of_nonneg_of_le (fun i => by have := laplacianWeight_pos (hν i); positivity)
          (fun i => by
            have hw : 1 ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
            have hexp : 2 * m ≤ 2 * (1 : ℝ) := by linarith
            have hpow : laplacianWeight (ν i) ^ (2 * m) ≤ laplacianWeight (ν i) ^ (2 * (1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hw hexp
            gcongr)
      exact P.memSobolev_apply (s := 0) hν (by simpa using hfm)
    have hPf_sum' : Summable fun i : ι =>
        ((models i).dim : ℝ) * hsNorm (multiplierApply P.symbol f i) ^ 2 := by
      simpa [memSobolev_def, mul_zero, Real.rpow_zero, mul_one] using hPf_sum
    have hweight_sum : Summable fun i : ι =>
        ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-2 * (δ - 1)) * hsNorm (f i) ^ 2 := by
      refine hf1.of_nonneg_of_le (fun i => by
        have := laplacianWeight_pos (hν i); positivity) (fun i => ?_)
      have hw : 1 ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
      have hexp : -2 * (δ - 1) ≤ 2 * (1 : ℝ) := by linarith
      have hpow : laplacianWeight (ν i) ^ (-2 * (δ - 1)) ≤ laplacianWeight (ν i) ^ (2 * (1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hw hexp
      gcongr
    by_cases hδ1 : δ = 1
    · subst hδ1
      simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_zero,
        mul_one] at hmode_bound hweight_sum ⊢
      have htsum := Summable.tsum_le_tsum hmode_bound (hweight_sum.mul_left (C ^ 2)) hPf_sum'
      rw [tsum_mul_left] at htsum
      have hf_sq : (∑' i : ι, ((models i).dim : ℝ) * hsNorm (f i) ^ 2) =
          sobolevNorm ν 0 f ^ 2 := by
        simpa [mul_zero, Real.rpow_zero, mul_one] using (sobolevNorm_sq hν (s := 0) (u := f)).symm
      have hPf_sq : (∑' i : ι, ((models i).dim : ℝ) * hsNorm (multiplierApply P.symbol f i) ^ 2) =
          sobolevNorm ν 0 (multiplierApply P.symbol f) ^ 2 := by
        simpa [mul_zero, Real.rpow_zero, mul_one] using
          (sobolevNorm_sq hν (s := 0) (u := multiplierApply P.symbol f)).symm
      rw [hf_sq, hPf_sq] at htsum
      have hsqrt_c : c = Real.sqrt (3 / 4) * C := by simp [c]
      have hsq_c : (c * sobolevNorm ν 0 f) ^ 2 ≤
          sobolevNorm ν 0 (multiplierApply P.symbol f) ^ 2 := by
        rw [hsqrt_c, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg C, sq_nonneg (sobolevNorm ν 0 f)]
      exact le_of_sq_le_sq hsq_c (sobolevNorm_nonneg ν 0 _)
    · have hσi₀0 : P.symbol i₀ = 0 := hZeroMode.resolve_left hδ1
      have hδ_gt : 1 < δ := lt_of_le_of_ne hδ (Ne.symm hδ1)
      have hfi₀0 : f i₀ = 0 :=
        apply_eq_zero_of_mem_orthKerSobolev_of_symbol_eq_zero hν hf_orth hσi₀0
      have hGrad_sum : Summable fun i : ι => ((models i).dim : ℝ) * ν i * hsNorm (f i) ^ 2 := by
        refine hf1.of_nonneg_of_le (fun i => by have := hν i; positivity) (fun i => ?_)
        have hpow : laplacianWeight (ν i) ^ (2 * (1 : ℝ)) = laplacianWeight (ν i) ^ 2 := by norm_num
        rw [hpow]
        gcongr
        exact laplacianEigenvalue_le_weight_sq (hν i)
      have hGrad_pos : 0 < gradientNorm ν f := by
        by_contra! hG0
        have hG_eq0 : gradientNorm ν f = 0 := le_antisymm hG0 (gradientNorm_nonneg ν f)
        have hGsq0 : ∑' i, ((models i).dim : ℝ) * ν i * hsNorm (f i) ^ 2 = 0 := by
          have := gradientNorm_sq hν f
          rw [hG_eq0, zero_pow two_ne_zero, gradientNormSq_def] at this
          exact this.symm
        have hfi_all0 : ∀ i : ι, f i = 0 := by
          intro i
          by_cases hi : i = i₀
          · exact hi ▸ hfi₀0
          · by_contra hfi_ne
            have hdim_pos : (0 : ℝ) < (models i).dim := Nat.cast_pos.mpr (models i).dim_pos
            have hν_pos : 0 < ν i := hMin.trans_le (hGap i hi)
            have hhs_pos : 0 < hsNorm (f i) ^ 2 :=
              sq_pos_of_pos ((hsNorm_pos_iff (f i)).mpr hfi_ne)
            have hterm_pos : 0 < ((models i).dim : ℝ) * ν i * hsNorm (f i) ^ 2 := by positivity
            have hle := hGrad_sum.le_tsum i (fun k _ => by have := hν k; positivity)
            linarith
        have hf_l2_0 : sobolevNorm ν 0 f = 0 := by
          rw [sobolevNorm_def]
          simp [hfi_all0]
        exact hf0 hf_l2_0
      set R := 2 * (gradientNorm ν f / sobolevNorm ν 0 f)
      have hR_pos : 0 < R := by positivity
      let trunc : ι → ℝ := fun i =>
        if Real.sqrt (ν i) < R then
          ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-2 * (δ - 1)) * hsNorm (f i) ^ 2
        else 0
      have htrunc_sum : Summable trunc :=
        hweight_sum.of_nonneg_of_le
          (fun i => by
            dsimp [trunc]
            split_ifs
            · have := laplacianWeight_pos (hν i); positivity
            · exact le_rfl)
          (fun i => by
            dsimp [trunc]
            split_ifs
            · exact le_rfl
            · have := laplacianWeight_pos (hν i); positivity)
      have htrunc_ge :
          (1 / (4 * C₁) ^ (δ - 1)) * (sobolevNorm ν 0 f ^ (2 * (δ - 1)) /
            gradientNorm ν f ^ (2 * (δ - 1))) *
            (∑' i : ι, if Real.sqrt (ν i) < R then ((models i).dim : ℝ) * hsNorm (f i) ^ 2 else 0) ≤
          ∑' i : ι, trunc i := by
        have hlow_sum : Summable fun i : ι =>
            if Real.sqrt (ν i) < R then ((models i).dim : ℝ) * hsNorm (f i) ^ 2 else 0 := by
          have hL2 : Summable fun i : ι => ((models i).dim : ℝ) * hsNorm (f i) ^ 2 := by
            simpa [memSobolev_def, mul_zero, Real.rpow_zero, mul_one] using hf1.of_nonneg_of_le
              (fun i => by positivity) (fun i => by
                have hw1 : (1 : ℝ) ≤ laplacianWeight (ν i) ^ (2 * (1 : ℝ)) := by
                  rw [show (2 * (1 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
                  nlinarith [one_le_laplacianWeight (hν i)]
                calc ((models i).dim : ℝ) * hsNorm (f i) ^ 2
                    = ((models i).dim : ℝ) * ((1 : ℝ) * hsNorm (f i) ^ 2) := by ring
                  _ ≤ ((models i).dim : ℝ) * (laplacianWeight (ν i) ^ (2 * (1 : ℝ)) *
                        hsNorm (f i) ^ 2) := by gcongr
                  _ = ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * (1 : ℝ)) *
                        hsNorm (f i) ^ 2 := by ring)
          exact hL2.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
            (fun i => by split_ifs <;> [exact le_rfl; positivity])
        rw [← hlow_sum.tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i => ?_) (hlow_sum.mul_left _) htrunc_sum
        simp only [trunc]
        split_ifs with hRi
        · by_cases hi : i = i₀
          · subst hi; simp [hfi₀0]
          · have hνi_pos : 0 < ν i := hMin.trans_le (hGap i hi)
            have hw_pos : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
            have hC1_bound : laplacianWeight (ν i) ^ 2 ≤ C₁ * ν i :=
              weight_sq_le_mul_laplacianEigenvalue hMin (hGap i hi)
            have hν_bound : ν i ≤ R ^ 2 := by
              have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRi.le 2
              rwa [Real.sq_sqrt (hν i)] at this
            have hw_sq_le : laplacianWeight (ν i) ^ 2 ≤ C₁ * R ^ 2 :=
              hC1_bound.trans (mul_le_mul_of_nonneg_left hν_bound (by positivity))
            have hC1R_pos : 0 < C₁ * R ^ 2 := by positivity
            have hw_neg_pow :
                (C₁ * R ^ 2) ^ (-(δ - 1)) ≤ laplacianWeight (ν i) ^ (-2 * (δ - 1)) := by
              calc (C₁ * R ^ 2) ^ (-(δ - 1))
                  ≤ (laplacianWeight (ν i) ^ 2) ^ (-(δ - 1)) :=
                    Real.rpow_le_rpow_of_nonpos (pow_pos hw_pos 2) hw_sq_le (by linarith)
                _ = laplacianWeight (ν i) ^ (-2 * (δ - 1)) := by
                    rw [← Real.rpow_natCast (laplacianWeight (ν i)) 2, ← Real.rpow_mul hw_pos.le]
                    ring_nf
            have hcoeff_eq :
                (1 / (4 * C₁) ^ (δ - 1)) * (sobolevNorm ν 0 f ^ (2 * (δ - 1)) /
                  gradientNorm ν f ^ (2 * (δ - 1))) = (C₁ * R ^ 2) ^ (-(δ - 1)) := by
              have h4R : C₁ * R ^ 2 =
                  4 * C₁ * (gradientNorm ν f ^ 2 / sobolevNorm ν 0 f ^ 2) := by
                dsimp [R]; ring
              have h4C1_prod :
                  (4 * C₁ * (gradientNorm ν f ^ 2 / sobolevNorm ν 0 f ^ 2)) ^ (δ - 1) =
                    (4 ^ (δ - 1) * C₁ ^ (δ - 1)) *
                      (gradientNorm ν f ^ 2 / sobolevNorm ν 0 f ^ 2) ^ (δ - 1) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
              rw [h4R, Real.rpow_neg (by positivity), h4C1_prod,
                Real.mul_rpow (by positivity) (by positivity),
                Real.div_rpow (sq_nonneg _) (sq_nonneg _),
                ← Real.rpow_natCast (gradientNorm ν f) 2,
                ← Real.rpow_natCast (sobolevNorm ν 0 f) 2,
                ← Real.rpow_mul (gradientNorm_nonneg ν f),
                ← Real.rpow_mul (sobolevNorm_nonneg ν 0 f),
                mul_inv, mul_inv, inv_div, one_div]
              push_cast
              ring
            rw [hcoeff_eq]
            calc (C₁ * R ^ 2) ^ (-(δ - 1)) * (((models i).dim : ℝ) * hsNorm (f i) ^ 2)
                = ((models i).dim : ℝ) * (C₁ * R ^ 2) ^ (-(δ - 1)) * hsNorm (f i) ^ 2 := by ring
              _ ≤ ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-2 * (δ - 1)) *
                    hsNorm (f i) ^ 2 := by gcongr
        · simp
      have hlow_l2 := low_frequency_l2_energy_ge hν hf1 hf_pos hGrad_pos
      have hPf_ge :
          C ^ 2 * (∑' i, trunc i) ≤ sobolevNorm ν 0 (multiplierApply P.symbol f) ^ 2 := by
        rw [sobolevNorm_sq hν]
        have hPf_summable : Summable fun i : ι =>
            ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * (0 : ℝ)) *
              hsNorm (multiplierApply P.symbol f i) ^ 2 := hPf_sum
        have hstep := Summable.tsum_le_tsum (fun i => by
          by_cases hRi : Real.sqrt (ν i) < R
          · simpa [trunc, hRi] using hmode_bound i
          · simp only [trunc, hRi, ↓reduceIte, mul_zero]
            have := laplacianWeight_pos (hν i); positivity)
          (htrunc_sum.mul_left (C ^ 2)) hPf_summable
        rwa [tsum_mul_left] at hstep
      have hsq_final :
          (c * sobolevNorm ν 0 f ^ δ) ^ 2 ≤
            (gradientNorm ν f ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply P.symbol f)) ^ 2 := by
        have hc_sq : c ^ 2 = (3 / 4 : ℝ) * C ^ 2 / (4 * C₁) ^ (δ - 1) := by
          dsimp [c]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num),
            ← Real.rpow_natCast ((2 * Real.sqrt C₁) ^ (δ - 1)) 2,
            ← Real.rpow_mul (by positivity),
            show (δ - 1) * (2 : ℕ) = (2 : ℕ) * (δ - 1) by ring,
            Real.rpow_mul (by positivity), Real.rpow_natCast, mul_pow,
            Real.sq_sqrt (by linarith)]
          norm_num
        have hmul_grad :
            (c * sobolevNorm ν 0 f ^ δ) ^ 2 ≤
              gradientNorm ν f ^ (2 * (δ - 1)) *
                sobolevNorm ν 0 (multiplierApply P.symbol f) ^ 2 := by
          have h1 : (3 / 4 : ℝ) * C ^ 2 / (4 * C₁) ^ (δ - 1) *
              sobolevNorm ν 0 f ^ (2 * δ) ≤
              gradientNorm ν f ^ (2 * (δ - 1)) *
                (C ^ 2 * (∑' i, trunc i)) := by
            have hpos_grad : 0 < gradientNorm ν f ^ (2 * (δ - 1)) :=
              Real.rpow_pos_of_pos hGrad_pos _
            rw [← div_le_iff₀' hpos_grad]
            calc (3 / 4 : ℝ) * C ^ 2 / (4 * C₁) ^ (δ - 1) *
                    sobolevNorm ν 0 f ^ (2 * δ) / gradientNorm ν f ^ (2 * (δ - 1))
                = C ^ 2 * ((1 / (4 * C₁) ^ (δ - 1)) *
                    (sobolevNorm ν 0 f ^ (2 * (δ - 1)) / gradientNorm ν f ^ (2 * (δ - 1))) *
                    ((3 / 4 : ℝ) * sobolevNorm ν 0 f ^ 2)) := by
                  have hsplit_exp : sobolevNorm ν 0 f ^ (2 * δ) =
                      sobolevNorm ν 0 f ^ (2 * (δ - 1)) * sobolevNorm ν 0 f ^ 2 := by
                    rw [← Real.rpow_natCast (sobolevNorm ν 0 f) 2, ← Real.rpow_add hf_pos]
                    congr 1; push_cast; ring
                  rw [hsplit_exp]
                  ring
              _ ≤ C ^ 2 * ((1 / (4 * C₁) ^ (δ - 1)) *
                    (sobolevNorm ν 0 f ^ (2 * (δ - 1)) / gradientNorm ν f ^ (2 * (δ - 1))) *
                    (∑' i, if Real.sqrt (ν i) < R then
                      ((models i).dim : ℝ) * hsNorm (f i) ^ 2 else 0)) := by gcongr
              _ ≤ C ^ 2 * (∑' i, trunc i) := by gcongr
          calc (c * sobolevNorm ν 0 f ^ δ) ^ 2
              = c ^ 2 * (sobolevNorm ν 0 f ^ δ) ^ 2 := by ring
            _ = (3 / 4 : ℝ) * C ^ 2 / (4 * C₁) ^ (δ - 1) * sobolevNorm ν 0 f ^ (2 * δ) := by
                rw [hc_sq, ← Real.rpow_natCast (sobolevNorm ν 0 f ^ δ) 2,
                  ← Real.rpow_mul hf_pos.le, show δ * (2 : ℕ) = 2 * δ by push_cast; ring]
            _ ≤ gradientNorm ν f ^ (2 * (δ - 1)) * (C ^ 2 * (∑' i, trunc i)) := h1
            _ ≤ gradientNorm ν f ^ (2 * (δ - 1)) *
                  sobolevNorm ν 0 (multiplierApply P.symbol f) ^ 2 := by gcongr
        calc (c * sobolevNorm ν 0 f ^ δ) ^ 2
            ≤ gradientNorm ν f ^ (2 * (δ - 1)) *
                sobolevNorm ν 0 (multiplierApply P.symbol f) ^ 2 := hmul_grad
          _ = (gradientNorm ν f ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply P.symbol f)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (gradientNorm ν f ^ (δ - 1)) 2,
                ← Real.rpow_mul (gradientNorm_nonneg ν f),
                show (δ - 1) * (2 : ℕ) = 2 * (δ - 1) by push_cast; ring]
      nlinarith [mul_nonneg hc.le (Real.rpow_nonneg (sobolevNorm_nonneg ν 0 f) δ),
        mul_nonneg (Real.rpow_nonneg (gradientNorm_nonneg ν f) (δ - 1))
          (sobolevNorm_nonneg ν 0 (multiplierApply P.symbol f))]

/-- **Theorem 3.5**:
For a left-invariant real vector field `Y` on a compact Lie group `G`
(so `\sigma_Y(\mathbf{1}_G) = 0`) and `\delta \ge 1`, there exists `c > 0` such that
`\|\nabla_G f\|_{L^2(G)}^{\delta - 1} \|Yf\|_{L^2(G)} \ge c \|f\|_{L^2(G)}^\delta`
for all `f \in (\ker Y|_{H^1(G)})^\perp` if and only if there exists `C > 0` such that
`\lambda_{\min}^{>0}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}`
for all `[\xi] \in \widehat{G}` with `\sigma_Y(\xi) \ne 0`. -/
theorem directional_poincare_general_iff {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    (Y : FourierMultiplierSymbol models ν 1) (hYi₀ : Y.symbol i₀ = 0)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (∃ c > 0, ∀ f : FourierSeq models, f ∈ orthKerSobolev ν 1 0 Y.symbol →
      gradientNorm ν f ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply Y.symbol f) ≥
        c * sobolevNorm ν 0 f ^ δ) ↔
    (∃ C > 0, ∀ i : ι, Y.symbol i ≠ 0 →
      smallestPosSingularValue (Y.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1))) := by
  simpa using directional_poincare_multiplier_iff hν hMin hGap Y le_rfl hδ (Or.inr hYi₀)

/-- **Counterexample to unguarded Corollary 3.6**:
For the identity operator `P = \mathrm{Id}` (`\sigma_{\mathrm{Id}}(\xi) = I_{d_\xi}`, so
`\sigma_{\mathrm{Id}}(\mathbf{1}_G) = 1 \ne 0`) and `\delta = 2`, the symbol lower bound
`\lambda_{\min}^{>0}[\sigma_{\mathrm{Id}}(\xi)] = 1 \ge 1 \cdot \langle \xi \rangle^{-1}` holds
everywhere, yet the constant function `f = \mathbf{1}_G` belongs to
`(\ker \mathrm{Id}|_{H^1(G)})^\perp` with `\|\nabla_G f\|_{L^2(G)} = 0` and `\|f\|_{L^2(G)} = 1`,
refuting the unguarded inequality. -/
theorem coro_poincare_multipliers_counterexample_id [DecidableEq ι]
    (i₀ : ι) (hi₀_dim : (models i₀).dim = 1) {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (hνi₀ : ν i₀ = 0) :
    let σId : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ := fun _ => 1
    let f₀ : FourierSeq models := fun i => if i = i₀ then 1 else 0
    (∀ i : ι, σId i ≠ 0 →
      smallestPosSingularValue (σId i) ≥ 1 * laplacianWeight (ν i) ^ (-(2 - 1 : ℝ))) ∧
    f₀ ∈ orthKerSobolev ν 0 1 σId ∧
    gradientNorm ν f₀ ^ (2 - 1 : ℝ) * sobolevNorm ν 0 (multiplierApply σId f₀) = 0 ∧
    sobolevNorm ν 0 f₀ ^ (2 : ℝ) = 1 := by
  intro σId f₀
  have hf₀_1 : MemSobolev ν 1 f₀ := by
    rw [memSobolev_def]
    refine summable_of_ne_finset_zero (s := {i₀}) fun i hi => ?_
    rw [Finset.mem_singleton] at hi
    simp [f₀, hi]
  have h1_hs : hsNorm (1 : Matrix (Fin (models i₀).dim) (Fin (models i₀).dim) ℂ) ^ 2 = 1 := by
    rw [hsNorm_sq]
    simp only [Matrix.one_apply]
    have hsum : (∑ i : Fin (models i₀).dim, ∑ j : Fin (models i₀).dim,
        ‖(if i = j then (1 : ℂ) else 0)‖ ^ 2) = ((models i₀).dim : ℝ) := by
      simp [apply_ite norm]
    rw [hsum, hi₀_dim]
    norm_num
  refine ⟨fun i _ => ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 ⟨0, (models i).dim_pos⟩) ⟨0, (models i).dim_pos⟩
      simp at this
    have hsv_eq : smallestPosSingularValue (σId i) = 1 := by
      obtain ⟨v, _, hv_norm, hv_apply⟩ :=
        exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue (A := σId i) h1
      have hTv : Matrix.toEuclideanLin (σId i) v = v := by
        ext r; simp [σId]
      rw [hTv, hv_norm] at hv_apply
      exact hv_apply.symm
    rw [hsv_eq, one_mul]
    have hw : 1 ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
    have hpow : laplacianWeight (ν i) ^ (-(2 - 1 : ℝ)) ≤ laplacianWeight (ν i) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
    simpa using hpow
  · refine ⟨by simpa [zero_add] using hf₀_1, fun u _ hu0 => ?_⟩
    have hu_i₀ : u i₀ = 0 := by
      have h0 := congrFun hu0 i₀
      simpa [multiplierApply_apply, σId] using h0
    rw [sobolevInner_def, tsum_eq_single i₀]
    · simp [hu_i₀, hsInner_def]
    · intro i hi
      simp [f₀, hi, hsInner_def]
  · have hgrad0 : gradientNorm ν f₀ = 0 := by
      rw [gradientNorm_def, gradientNormSq_def, tsum_eq_single i₀]
      · simp [hνi₀]
      · intro i hi
        simp [f₀, hi]
    rw [hgrad0]
    norm_num
  · have hsq : sobolevNorm ν 0 f₀ ^ 2 = 1 := by
      rw [sobolevNorm_sq hν, tsum_eq_single i₀]
      · simp only [f₀, ↓reduceIte, mul_zero, Real.rpow_zero, mul_one, h1_hs, hi₀_dim]
        norm_num
      · intro i hi
        simp [f₀, hi]
    simpa [Real.rpow_two] using hsq

/-- **Proposition 3.1, unconditional torus case**:
When every irreducible unitary representation of `G` is one-dimensional (e.g. on any torus),
`\lambda_{\min}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}` for all `i \ne i₀`
is equivalent to the directional Poincaré inequality on all mean-value-zero `u \in H^1(G)`. -/
theorem directional_poincare_meanZero_of_dim_eq_one
    (hdim : ∀ i : ι, (models i).dim = 1) {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    (Y : FourierMultiplierSymbol models ν 1) (hYi₀ : Y.symbol i₀ = 0)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (∃ c > 0, ∀ u : FourierSeq models, MemSobolev ν 1 u → u i₀ = 0 →
      gradientNorm ν u ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply Y.symbol u) ≥
        c * sobolevNorm ν 0 u ^ δ) ↔
    (∃ C > 0, ∀ i : ι, i ≠ i₀ →
      smallestSingularValue (Y.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1))) := by
  classical
  refine ⟨directional_poincare_meanZero_mp hν hδ, ?_⟩
  rintro ⟨C, hC, hsv⟩
  have hpos_bound : ∀ i : ι, Y.symbol i ≠ 0 →
      smallestPosSingularValue (Y.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1)) := by
    intro i hσi
    have hi_ne : i ≠ i₀ := fun h => hσi (h ▸ hYi₀)
    have hsv_i := hsv i hi_ne
    have hrank_le :
        Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (Y.symbol i))) ≤ 1 := by
      calc Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (Y.symbol i)))
          ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin (models i).dim)) :=
            Submodule.finrank_le _
        _ = (models i).dim := by simp
        _ = 1 := hdim i
    have hrank_pos :
        0 < Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (Y.symbol i))) := by
      rw [Module.finrank_pos_iff]
      have hT : Matrix.toEuclideanLin (Y.symbol i) ≠ 0 :=
        fun h => hσi ((Matrix.toEuclideanLin.map_eq_zero_iff).mp h)
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hT
      exact ⟨⟨⟨Matrix.toEuclideanLin (Y.symbol i) v, LinearMap.mem_range_self _ v⟩, 0,
        fun h0 => hv (congrArg Subtype.val h0)⟩⟩
    have hrank1 : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (Y.symbol i))) = 1 := by
      omega
    have heq_sv : smallestPosSingularValue (Y.symbol i) = smallestSingularValue (Y.symbol i) := by
      have hi1 : (models i).dim = 1 := hdim i
      have h0 : 0 < (models i).dim := (models i).dim_pos
      have hsub : (models i).dim - 1 = 0 := by omega
      simp only [smallestPosSingularValue_def, smallestSingularValue_def, h0, ↓reduceIte,
        hrank1, hsub]
    rwa [heq_sv]
  obtain ⟨c, hc, hmain⟩ :=
    (directional_poincare_general_iff hν hMin hGap Y hYi₀ hδ).mpr ⟨C, hC, hpos_bound⟩
  refine ⟨c, hc, fun u hu1 hui₀ => hmain u ?_⟩
  refine (mem_orthKerSobolev_iff_cols_mem_orthKer hν 1 0 Y.symbol (by simpa using hu1)).mpr ?_
  intro i j
  by_cases hi : i = i₀
  · subst hi
    have hcol0 : (WithLp.toLp 2 (fun r : Fin (models i).dim => u i r j) :
        EuclideanSpace ℂ (Fin (models i).dim)) = 0 := by
      ext r; simp [hui₀]
    rw [hcol0]
    exact Submodule.zero_mem _
  · have hsv_pos : 0 < smallestSingularValue (Y.symbol i) :=
      lt_of_lt_of_le (mul_pos hC (Real.rpow_pos_of_pos (laplacianWeight_pos (hν i)) _)) (hsv i hi)
    have hker_bot : LinearMap.ker (Matrix.toEuclideanLin (Y.symbol i)) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hle := smallestSingularValue_mul_norm_le (Y.symbol i) v
      rw [hv, norm_zero] at hle
      have hv0 : ‖v‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hsv_pos) (norm_nonneg v)
      exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp hv0)
    rw [hker_bot, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top

end MainTheorem

/-! ### 4. Iterated inequalities for normal multipliers and vector fields
(Proposition 3.7) -/

section ComposedInequalities

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- For a normal complex matrix `A` (`A * Aᴴ = Aᴴ * A`),
`\mathrm{ran}(A) \subseteq (\ker A)^\perp`. -/
private theorem col_mul_mem_orthKer_of_normal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hNorm : A * Aᴴ = Aᴴ * A) (B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (WithLp.toLp 2 (fun r : Fin n => (A * B) r j) : EuclideanSpace ℂ (Fin n)) ∈
      (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hAv : A *ᵥ (WithLp.ofLp v) = 0 := by
    ext r
    exact congrFun (congrArg WithLp.ofLp hv) r
  have hAstar_v : Aᴴ *ᵥ (WithLp.ofLp v) = 0 := by
    have hnorm0 : ‖(WithLp.toLp 2 (Aᴴ *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ (Fin n))‖ = 0 := by
      have hid : ⟪(WithLp.toLp 2 (Aᴴ *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ (Fin n)),
            WithLp.toLp 2 (Aᴴ *ᵥ WithLp.ofLp v)⟫_ℂ =
          ⟪(WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ (Fin n)),
            WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)⟫_ℂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct]
        calc (Aᴴ *ᵥ WithLp.ofLp v) ⬝ᵥ star (Aᴴ *ᵥ WithLp.ofLp v)
            = (Aᴴ *ᵥ WithLp.ofLp v) ⬝ᵥ (star (WithLp.ofLp v) ᵥ* Aᴴᴴ) := by
                rw [Matrix.star_mulVec]
          _ = (Aᴴ *ᵥ WithLp.ofLp v) ⬝ᵥ (star (WithLp.ofLp v) ᵥ* A) := by
                rw [Matrix.conjTranspose_conjTranspose]
          _ = (star (WithLp.ofLp v) ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ WithLp.ofLp v) := by
                rw [dotProduct_comm]
          _ = ((star (WithLp.ofLp v) ᵥ* A) ᵥ* Aᴴ) ⬝ᵥ WithLp.ofLp v := by
                rw [Matrix.dotProduct_mulVec]
          _ = (star (WithLp.ofLp v) ᵥ* (A * Aᴴ)) ⬝ᵥ WithLp.ofLp v := by
                rw [Matrix.vecMul_vecMul]
          _ = (star (WithLp.ofLp v) ᵥ* (Aᴴ * A)) ⬝ᵥ WithLp.ofLp v := by
                rw [hNorm]
          _ = ((star (WithLp.ofLp v) ᵥ* Aᴴ) ᵥ* A) ⬝ᵥ WithLp.ofLp v := by
                rw [Matrix.vecMul_vecMul]
          _ = (star (WithLp.ofLp v) ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
                rw [Matrix.dotProduct_mulVec]
          _ = (A *ᵥ WithLp.ofLp v) ⬝ᵥ (star (WithLp.ofLp v) ᵥ* Aᴴ) := by
                rw [dotProduct_comm]
          _ = (A *ᵥ WithLp.ofLp v) ⬝ᵥ star (A *ᵥ WithLp.ofLp v) := by
                rw [Matrix.star_mulVec]
      have hAv0 : (WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) : EuclideanSpace ℂ (Fin n)) = 0 := by
        ext r
        exact congrFun hAv r
      rw [hAv0, inner_zero_left, inner_self_eq_norm_sq_to_K] at hid
      exact Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hid)
    ext r
    exact congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0)) r
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  have hcol : (fun r : Fin n => (A * B) r j) = A *ᵥ (fun k : Fin n => B k j) := by
    ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  calc (A *ᵥ fun k : Fin n => B k j) ⬝ᵥ star (WithLp.ofLp v)
      = star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ fun k : Fin n => B k j) := by rw [dotProduct_comm]
    _ = (star (WithLp.ofLp v) ᵥ* A) ⬝ᵥ (fun k : Fin n => B k j) := by
          rw [Matrix.dotProduct_mulVec]
    _ = (star (WithLp.ofLp v) ᵥ* Aᴴᴴ) ⬝ᵥ (fun k : Fin n => B k j) := by
          rw [Matrix.conjTranspose_conjTranspose]
    _ = star (Aᴴ *ᵥ WithLp.ofLp v) ⬝ᵥ (fun k : Fin n => B k j) := by rw [Matrix.star_mulVec]
    _ = 0 := by rw [hAstar_v, star_zero, zero_dotProduct]

/-- **Proposition 3.7, first inequality
(Eq. (3.10))**:
For a normal Fourier multiplier `P` of order `m ∈ ℝ` satisfying
`\lambda_{\min}^{>0}[\sigma_P(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}`,
there exists `c > 0` such that
`\|\nabla_G(Pu)\|_{L^2(G)}^{\delta - 1} \|P^2 u\|_{L^2(G)} \ge c \|Pu\|_{L^2(G)}^\delta`
for every `u \in H^{m+1}(G)`. -/
theorem composed_ineq_normal {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    {m : ℝ} (P : FourierMultiplierSymbol models ν m) (hm : m ≤ 1)
    (hNorm : ∀ i : ι, P.symbol i * (P.symbol i)ᴴ = (P.symbol i)ᴴ * P.symbol i)
    {δ : ℝ} (hδ : 1 ≤ δ) (hZeroMode : δ = 1 ∨ P.symbol i₀ = 0)
    (hSym : ∃ C > 0, ∀ i : ι, P.symbol i ≠ 0 →
      smallestPosSingularValue (P.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1))) :
    ∃ c > 0, ∀ u : FourierSeq models, MemSobolev ν (m + 1) u →
      gradientNorm ν (multiplierApply P.symbol u) ^ (δ - 1) *
        sobolevNorm ν 0 (multiplierApply P.symbol (multiplierApply P.symbol u)) ≥
        c * sobolevNorm ν 0 (multiplierApply P.symbol u) ^ δ := by
  classical
  obtain ⟨c, hc, hP⟩ :=
    (directional_poincare_multiplier_iff hν hMin hGap P hm hδ hZeroMode).mpr hSym
  refine ⟨c, hc, fun u hum1 => hP (multiplierApply P.symbol u) ?_⟩
  have hPu1 : MemSobolev ν 1 (multiplierApply P.symbol u) := P.memSobolev_apply hν (s := 1) hum1
  refine (mem_orthKerSobolev_iff_cols_mem_orthKer hν m (1 - m) P.symbol
    (by simpa [add_sub_cancel] using hPu1)).mpr fun i j => ?_
  simpa [multiplierApply_apply] using col_mul_mem_orthKer_of_normal (hNorm i) (u i) j

/-- **Proposition 3.7, second inequality
(Eq. (3.11))**:
If additionally `u \in (\ker P|_{H^1(G)})^\perp`, then
`\|\nabla_G u\|_{L^2(G)}^{\delta(\delta - 1)} \|\nabla_G(Pu)\|_{L^2(G)}^{\delta - 1}
\|P^2 u\|_{L^2(G)} \ge c^{\delta + 1} \|u\|_{L^2(G)}^{\delta^2}`. -/
theorem composed_ineq_normal_orthKer {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    {m : ℝ} (P : FourierMultiplierSymbol models ν m) (hm : m ≤ 1)
    (hNorm : ∀ i : ι, P.symbol i * (P.symbol i)ᴴ = (P.symbol i)ᴴ * P.symbol i)
    {δ : ℝ} (hδ : 1 ≤ δ) (hZeroMode : δ = 1 ∨ P.symbol i₀ = 0)
    (hSym : ∃ C > 0, ∀ i : ι, P.symbol i ≠ 0 →
      smallestPosSingularValue (P.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1))) :
    ∃ c > 0, ∀ u : FourierSeq models,
      MemSobolev ν (m + 1) u → u ∈ orthKerSobolev ν m (1 - m) P.symbol →
      gradientNorm ν u ^ (δ * (δ - 1)) *
        gradientNorm ν (multiplierApply P.symbol u) ^ (δ - 1) *
        sobolevNorm ν 0 (multiplierApply P.symbol (multiplierApply P.symbol u)) ≥
        c ^ (δ + 1) * sobolevNorm ν 0 u ^ (δ ^ 2) := by
  classical
  obtain ⟨c, hc, hP⟩ :=
    (directional_poincare_multiplier_iff hν hMin hGap P hm hδ hZeroMode).mpr hSym
  refine ⟨c, hc, fun u hum1 hu_orth => ?_⟩
  have hPu1 : MemSobolev ν 1 (multiplierApply P.symbol u) := P.memSobolev_apply hν (s := 1) hum1
  have hPu_orth : multiplierApply P.symbol u ∈ orthKerSobolev ν m (1 - m) P.symbol :=
    (mem_orthKerSobolev_iff_cols_mem_orthKer hν m (1 - m) P.symbol
      (by simpa [add_sub_cancel] using hPu1)).mpr fun i j => by
      simpa [multiplierApply_apply] using col_mul_mem_orthKer_of_normal (hNorm i) (u i) j
  have h1 := hP (multiplierApply P.symbol u) hPu_orth
  have h2 := hP u hu_orth
  have hgrad_nonneg : 0 ≤ gradientNorm ν u ^ (δ * (δ - 1)) :=
    Real.rpow_nonneg (gradientNorm_nonneg ν u) _
  have hpow2 : (c * sobolevNorm ν 0 u ^ δ) ^ δ ≤
      (gradientNorm ν u ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply P.symbol u)) ^ δ :=
    Real.rpow_le_rpow
      (mul_nonneg hc.le (Real.rpow_nonneg (sobolevNorm_nonneg ν 0 u) _)) h2 (by linarith)
  have hpow2_lhs : (c * sobolevNorm ν 0 u ^ δ) ^ δ = c ^ δ * sobolevNorm ν 0 u ^ (δ ^ 2) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (sobolevNorm_nonneg ν 0 u) _),
      ← Real.rpow_mul (sobolevNorm_nonneg ν 0 u), sq]
  have hpow2_rhs : (gradientNorm ν u ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply P.symbol u)) ^ δ =
      gradientNorm ν u ^ (δ * (δ - 1)) * sobolevNorm ν 0 (multiplierApply P.symbol u) ^ δ := by
    rw [Real.mul_rpow (Real.rpow_nonneg (gradientNorm_nonneg ν u) _)
      (sobolevNorm_nonneg ν 0 _), ← Real.rpow_mul (gradientNorm_nonneg ν u), mul_comm (δ - 1) δ]
  rw [hpow2_lhs, hpow2_rhs] at hpow2
  calc gradientNorm ν u ^ (δ * (δ - 1)) *
          gradientNorm ν (multiplierApply P.symbol u) ^ (δ - 1) *
          sobolevNorm ν 0 (multiplierApply P.symbol (multiplierApply P.symbol u))
      = gradientNorm ν u ^ (δ * (δ - 1)) *
          (gradientNorm ν (multiplierApply P.symbol u) ^ (δ - 1) *
            sobolevNorm ν 0 (multiplierApply P.symbol (multiplierApply P.symbol u))) := by ring
    _ ≥ gradientNorm ν u ^ (δ * (δ - 1)) *
          (c * sobolevNorm ν 0 (multiplierApply P.symbol u) ^ δ) := by gcongr
    _ = c * (gradientNorm ν u ^ (δ * (δ - 1)) *
          sobolevNorm ν 0 (multiplierApply P.symbol u) ^ δ) := by ring
    _ ≥ c * (c ^ δ * sobolevNorm ν 0 u ^ (δ ^ 2)) := by gcongr
    _ = (c ^ (1 : ℝ) * c ^ δ) * sobolevNorm ν 0 u ^ (δ ^ 2) := by rw [Real.rpow_one]; ring
    _ = c ^ (δ + 1) * sobolevNorm ν 0 u ^ (δ ^ 2) := by
        rw [← Real.rpow_add hc, add_comm 1 δ]

/-- **Corollary 3.8 (Section 3.1)**:
Since every real left-invariant vector field `Y` is anti-symmetric on `L^2(G)` (so
`\sigma_Y(\xi)^* = -\sigma_Y(\xi)`, hence `\sigma_Y(\xi)` is normal) and satisfies
`\sigma_Y(\mathbf{1}_G) = 0`, both composed inequalities hold for `Y` on `H^2(G)` and
`(\ker Y|_{H^2(G)})^\perp`. -/
theorem composed_ineq_vectorField {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    (Y : FourierMultiplierSymbol models ν 1) (hYi₀ : Y.symbol i₀ = 0)
    (hAnti : ∀ i : ι, (Y.symbol i)ᴴ = -Y.symbol i)
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hSym : ∃ C > 0, ∀ i : ι, Y.symbol i ≠ 0 →
      smallestPosSingularValue (Y.symbol i) ≥ C * laplacianWeight (ν i) ^ (-(δ - 1))) :
    ∃ c > 0,
      (∀ u : FourierSeq models, MemSobolev ν 2 u →
        gradientNorm ν (multiplierApply Y.symbol u) ^ (δ - 1) *
          sobolevNorm ν 0 (multiplierApply Y.symbol (multiplierApply Y.symbol u)) ≥
          c * sobolevNorm ν 0 (multiplierApply Y.symbol u) ^ δ) ∧
      (∀ u : FourierSeq models, MemSobolev ν 2 u → u ∈ orthKerSobolev ν 1 0 Y.symbol →
        gradientNorm ν u ^ (δ * (δ - 1)) *
          gradientNorm ν (multiplierApply Y.symbol u) ^ (δ - 1) *
          sobolevNorm ν 0 (multiplierApply Y.symbol (multiplierApply Y.symbol u)) ≥
          c ^ (δ + 1) * sobolevNorm ν 0 u ^ (δ ^ 2)) := by
  have hNorm : ∀ i : ι, Y.symbol i * (Y.symbol i)ᴴ = (Y.symbol i)ᴴ * Y.symbol i := fun i => by
    rw [hAnti i, Matrix.mul_neg, Matrix.neg_mul]
  obtain ⟨c, hc, h1⟩ :=
    composed_ineq_normal hν hMin hGap Y le_rfl hNorm hδ (Or.inr hYi₀) hSym
  obtain ⟨c₂, hc₂, h2⟩ :=
    composed_ineq_normal_orthKer hν hMin hGap Y le_rfl hNorm hδ (Or.inr hYi₀) hSym
  refine ⟨min c c₂, lt_min hc hc₂, fun u hu2 => ?_, fun u hu2 hu_orth => ?_⟩
  · have hm : (1 : ℝ) + 1 = 2 := by norm_num
    refine (h1 u (hm ▸ hu2)).trans' ?_
    gcongr
    · exact Real.rpow_nonneg (sobolevNorm_nonneg ν 0 _) _
    · exact min_le_left c c₂
  · have hm : (1 : ℝ) + 1 = 2 := by norm_num
    have hmin_le : (min c c₂) ^ (δ + 1) ≤ c₂ ^ (δ + 1) :=
      Real.rpow_le_rpow (le_min hc.le hc₂.le) (min_le_right c c₂) (by linarith)
    refine (h2 u (hm ▸ hu2) (by simpa using hu_orth)).trans' ?_
    gcongr
    exact Real.rpow_nonneg (sobolevNorm_nonneg ν 0 u) _

/-- **Sharp `L^2` bound in the `\delta = 1` elliptic/subelliptic regime**:
When `\lambda_{\min}^{>0}[\sigma(\xi)] \ge c > 0` whenever `\sigma(\xi) \ne 0`, every
`u \in (\ker \sigma|_{H^1(G)})^\perp` satisfies `c \|u\|_{L^2(G)} \le \|\sigma u\|_{L^2(G)}`. -/
theorem sobolevNorm_zero_le_of_smallestPosSingularValue_ge {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (hsv : ∀ i : ι, σ i ≠ 0 → smallestPosSingularValue (σ i) ≥ c)
    {u : FourierSeq models}
    (hu : MemSobolev ν 1 u)
    (hPu : MemSobolev ν 0 (multiplierApply σ u))
    (horth : u ∈ orthKerSobolev ν 1 0 σ) :
    c * sobolevNorm ν 0 u ≤ sobolevNorm ν 0 (multiplierApply σ u) := by
  classical
  have hcols := (mem_orthKerSobolev_iff_cols_mem_orthKer hν 1 0 σ (by simpa using hu)).mp horth
  have hu0 : Summable fun i : ι => ((models i).dim : ℝ) * hsNorm (u i) ^ 2 := by
    simpa [memSobolev_def, mul_zero, Real.rpow_zero, mul_one] using hu.of_nonneg_of_le
      (fun i => by positivity) (fun i => by
        have hw1 : (1 : ℝ) ≤ laplacianWeight (ν i) ^ (2 * (1 : ℝ)) := by
          rw [show (2 * (1 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
          nlinarith [one_le_laplacianWeight (hν i)]
        calc ((models i).dim : ℝ) * hsNorm (u i) ^ 2
            = ((models i).dim : ℝ) * ((1 : ℝ) * hsNorm (u i) ^ 2) := by ring
          _ ≤ ((models i).dim : ℝ) * (laplacianWeight (ν i) ^ (2 * (1 : ℝ)) *
                hsNorm (u i) ^ 2) := by gcongr
          _ = ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * (1 : ℝ)) *
                hsNorm (u i) ^ 2 := by ring)
  have hPu' : Summable fun i : ι =>
      ((models i).dim : ℝ) * hsNorm (multiplierApply σ u i) ^ 2 := by
    simpa [memSobolev_def, mul_zero, Real.rpow_zero, mul_one] using hPu
  have hmode : ∀ i : ι,
      c ^ 2 * (((models i).dim : ℝ) * hsNorm (u i) ^ 2) ≤
      ((models i).dim : ℝ) * hsNorm (multiplierApply σ u i) ^ 2 := by
    intro i
    simp only [multiplierApply_apply]
    by_cases hσi : σ i = 0
    · have hui0 : u i = 0 := apply_eq_zero_of_mem_orthKerSobolev_of_symbol_eq_zero hν horth hσi
      simp [hσi, hui0]
    · have hsv_i := hsv i hσi
      have hhs_i := smallestPosSingularValue_mul_hsNorm_le hσi (u i) (hcols i)
      have hsq1 : (c * hsNorm (u i)) ^ 2 ≤ hsNorm (σ i * u i) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc (hsNorm_nonneg _))
          ((mul_le_mul_of_nonneg_right hsv_i (hsNorm_nonneg _)).trans hhs_i) 2
      calc c ^ 2 * (((models i).dim : ℝ) * hsNorm (u i) ^ 2)
          = ((models i).dim : ℝ) * (c * hsNorm (u i)) ^ 2 := by ring
        _ ≤ ((models i).dim : ℝ) * hsNorm (σ i * u i) ^ 2 := by gcongr
  have htsum := Summable.tsum_le_tsum hmode (hu0.mul_left (c ^ 2)) hPu'
  rw [tsum_mul_left] at htsum
  have hu_sq : (∑' i : ι, ((models i).dim : ℝ) * hsNorm (u i) ^ 2) = sobolevNorm ν 0 u ^ 2 := by
    simpa [mul_zero, Real.rpow_zero, mul_one] using (sobolevNorm_sq hν (s := 0) (u := u)).symm
  have hPu_sq : (∑' i : ι, ((models i).dim : ℝ) * hsNorm (multiplierApply σ u i) ^ 2) =
      sobolevNorm ν 0 (multiplierApply σ u) ^ 2 := by
    simpa [mul_zero, Real.rpow_zero, mul_one] using
      (sobolevNorm_sq hν (s := 0) (u := multiplierApply σ u)).symm
  rw [hu_sq, hPu_sq, ← mul_pow] at htsum
  exact le_of_sq_le_sq htsum (sobolevNorm_nonneg ν 0 _)

end ComposedInequalities

end Papers.arxiv_2510_05409
