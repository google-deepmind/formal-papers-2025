module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2510_07044.Defs

import PaperLib.Analysis.Approximation.ChebyshevSystem
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Signed Kernel Condition Properties, Compact Level Sets, and Sample Rate Existence

Signed kernel condition (SKC) properties, sublevel compactness, and optimal sample-rate codebook
existence for `arXiv:2510.07044v2`.

## Main declarations
* `Papers.arxiv_2510_07044.hasSignedKernelCondition_iff_diff_inter_ker_eq_zero`,
  `Papers.arxiv_2510_07044.robustnessConstant_pos`,
  `Papers.arxiv_2510_07044.nnlr_error_bound_of_hasSignedKernelCondition`.
* `Papers.arxiv_2510_07044.isCompact_nnlr_levelSet_of_normed`,
  `Papers.arxiv_2510_07044.isCompact_nnlr_levelSet`,
  `Papers.arxiv_2510_07044.isClosed_image_nonnegVecSet`,
  `Papers.arxiv_2510_07044.isClosed_add_image_nonnegVecSet`,
  `Papers.arxiv_2510_07044.col_ne_zero_of_hasSignedKernelCondition`.
* `Papers.arxiv_2510_07044.exists_codebook_hasSignedKernelCondition`,
  `Papers.arxiv_2510_07044.paperDefACodebook`,
  `Papers.arxiv_2510_07044.not_hasSignedKernelCondition_paperDefACodebook_three_eight_four`.

## Source correspondence
* `Sections/result_activity_detection.tex`: `\label{Theorem:sample_rate}`,
  `\label{Equation:Theorem:sample_rate:defA}`.
* `Sections/proof_signed_kernel_condition.tex`: `\label{Theorem:skc_properties}`,
  `\label{Equation:Theorem:skc_recovery:kernel_recovery}`.
* `Sections/proof_coordinate_descent.tex`: `\label{Lemma:nnlr_level_set_compact}`,
  `\label{Lemma:ml_level_set_compact}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_07044
open Filter Matrix Polynomial Set Topology
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Kernel-Cone Equivalence and Positivity of the Robustness Constant -/

/-- The non-negative orthant $\mathbb{R}_+^N$ is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_nonnegVecSet (N : ℕ) : IsClosed (nonnegVecSet N) := by
  rw [show nonnegVecSet N = ⋂ n : Fin N, {z : EuclideanSpace ℝ (Fin N) | 0 ≤ z n} by ext z; simp]
  exact isClosed_iInter fun n ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ n)

private theorem continuous_apply_realVecToComplex {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A_op : (Fin N → ℂ) →ₗ[ℂ] E) :
    Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦ A_op (realVecToComplex v)) :=
  A_op.continuous_of_finiteDimensional.comp <| continuous_pi fun n ↦ by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n)

/-- Kernel-cone uniqueness characterization of `HasSignedKernelCondition`. -/
theorem hasSignedKernelCondition_iff_diff_inter_ker_eq_zero {N : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℂ E] (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) :
    HasSignedKernelCondition A_op S ↔ ∀ z ∈ nonnegVecSet N, ∀ x ∈ sparseVecSet N S ∩ nonnegVecSet N,
      A_op (realVecToComplex (z - x)) = 0 → z = x := by
  rw [hasSignedKernelCondition_iff_real]
  refine ⟨fun hSKC z hz x hx hker ↦ ?_, fun huniq v hv_ker hv_ne ↦ ?_⟩
  · by_contra hne; have hlt := hSKC (z - x) hker (sub_ne_zero.mpr hne)
    have hsub : (Finset.univ.filter fun n : Fin N ↦ (z - x) n < 0) ⊆
        Finset.univ.filter fun n : Fin N ↦ x n ≠ 0 := fun n hn ↦ by
      have hn' : z n - x n < 0 := by simpa using (Finset.mem_filter.mp hn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ n, fun hx0 ↦ by
        linarith [mem_nonnegVecSet.mp hz n]⟩
    exact absurd (le_trans (Finset.card_le_card hsub) (mem_sparseVecSet.mp hx.1)) (not_le_of_gt hlt)
  · by_contra hle; push Not at hle
    let z : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n ↦ max (v n) 0
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n ↦ max (-v n) 0
    have hz : z ∈ nonnegVecSet N := mem_nonnegVecSet.mpr fun n ↦ le_max_right (v n) 0
    have hx_nn : x ∈ nonnegVecSet N := mem_nonnegVecSet.mpr fun n ↦ le_max_right (-v n) 0
    have hx_sp : x ∈ sparseVecSet N S := mem_sparseVecSet.mpr <|
      le_trans (Finset.card_le_card (t := Finset.univ.filter fun n : Fin N ↦ v n < 0) fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x] at hn ⊢
        by_contra hvn; exact hn (max_eq_right (by linarith))) hle
    have hzx : z - x = v := by
      ext n; simp only [PiLp.sub_apply, z, x]; rcases le_total (v n) 0 with hvn | hvn
      · rw [max_eq_right hvn, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hvn, max_eq_right (by linarith)]; ring
    exact hv_ne (by rw [← hzx, huniq z hz x ⟨hx_sp, hx_nn⟩ (by rwa [hzx]), sub_self])

private def skcCone (N S : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  ⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ I.card ≤ S),
    {v : EuclideanSpace ℝ (Fin N) | ∀ n : Fin N, n ∉ I → 0 ≤ v n}
private theorem isClosed_skcCone (N S : ℕ) : IsClosed (skcCone N S) := by
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun I _ ↦ ?_
  rw [show {v : EuclideanSpace ℝ (Fin N) | ∀ n : Fin N, n ∉ I → 0 ≤ v n} =
      ⋂ n : Fin N, ⋂ (_ : n ∉ I), {v : EuclideanSpace ℝ (Fin N) | 0 ≤ v n} by ext v; simp]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ n)

/-- Strict positivity of `robustnessConstant A_op S` under `HasSignedKernelCondition` (`N > 0`). -/
theorem robustnessConstant_pos {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A_op : (Fin N → ℂ) →ₗ[ℂ] E) {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) : 0 < robustnessConstant A_op S := by
  let K := skcCone N S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
  have hK_comp : IsCompact K :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1).inter_left (isClosed_skcCone N S)
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos N⟩ 1)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congr_arg (fun w ↦ w ⟨0, NeZero.pos N⟩) h0
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  have he₀_nn : e₀ ∈ nonnegVecSet N := mem_nonnegVecSet.mpr fun n ↦ by
    simp only [e₀, Pi.single_apply]; split_ifs <;> norm_num
  let u₀ : EuclideanSpace ℝ (Fin N) := (‖e₀‖⁻¹ : ℝ) • e₀
  have hu₀_K : u₀ ∈ K := ⟨Set.mem_biUnion (x := (∅ : Finset (Fin N))) (by simp) fun n _ ↦
    mul_nonneg (inv_nonneg.mpr he₀_pos.le) (mem_nonnegVecSet.mp he₀_nn n),
    by simp [u₀, norm_smul, inv_mul_cancel₀ he₀_pos.ne']⟩
  obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK_comp.exists_isMinOn ⟨u₀, hu₀_K⟩
    (continuous_norm.comp (continuous_apply_realVecToComplex A_op)).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀K.2
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
  have hAv₀_ne : A_op (realVecToComplex v₀) ≠ 0 := fun hker ↦ by
    obtain ⟨I, hI, hv₀I⟩ := Set.mem_iUnion₂.mp hv₀K.1
    have hlt := (hasSignedKernelCondition_iff_real A_op S).mp hSKC v₀ hker hv₀_ne
    have hsub : (Finset.univ.filter fun n : Fin N ↦ v₀ n < 0) ⊆ I := fun n hn ↦ by
      by_contra hnI; linarith [(Finset.mem_filter.mp hn).2, hv₀I n hnI]
    exact not_le_of_gt hlt (le_trans (Finset.card_le_card hsub) (Finset.mem_filter.mp hI).2)
  rw [robustnessConstant_def]; refine lt_of_lt_of_le (norm_pos_iff.mpr hAv₀_ne) (le_csInf
    ⟨_, e₀, he₀_nn, 0, ⟨zero_mem_sparseVecSet N S, zero_mem_nonnegVecSet N⟩, he₀_ne, rfl⟩ ?_)
  rintro r ⟨z, hz, x, hx, hzx, rfl⟩
  let d := z - x; have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  let u : EuclideanSpace ℝ (Fin N) := (‖d‖⁻¹ : ℝ) • d
  have hu_cone : u ∈ skcCone N S := Set.mem_biUnion
    (x := Finset.univ.filter fun n : Fin N ↦ x n ≠ 0) (by simpa using mem_sparseVecSet.mp hx.1)
    fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hn
      simp only [u, d, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr hd_pos.le) (mem_nonnegVecSet.mp hz n)
  simpa [u, d, realVecToComplex_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd_pos), div_eq_inv_mul] using
    hv₀_min ⟨hu_cone, by simp [u, norm_smul, inv_mul_cancel₀ hd_pos.ne']⟩

/-- Recovery error bound for non-negative least residual minimizers under SKC. -/
theorem nnlr_error_bound_of_hasSignedKernelCondition {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A_op : (Fin N → ℂ) →ₗ[ℂ] E) {S : ℕ}
    (hSKC : HasSignedKernelCondition A_op S) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N) (W' : E) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ nonnegVecSet N)
    (hmin : IsMinOn (fun z' ↦ ‖A_op (realVecToComplex z') - W'‖) (nonnegVecSet N) z) :
    ‖x - z‖ ≤ (2 / robustnessConstant A_op S) * ‖W' - A_op (realVecToComplex x)‖ := by
  have hτ : 0 < robustnessConstant A_op S := robustnessConstant_pos A_op hSKC
  by_cases hzx : z = x
  · subst hzx; simp only [sub_self, norm_zero]; positivity
  · have hmul : robustnessConstant A_op S * ‖z - x‖ ≤ ‖A_op (realVecToComplex (z - x))‖ :=
      (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))).mp
        (robustnessConstant_le_div A_op S hz hx hzx)
    have hopt : ‖A_op (realVecToComplex z) - W'‖ ≤ ‖W' - A_op (realVecToComplex x)‖ := by
      simpa [norm_sub_rev] using hmin hx.2
    have hsplit : A_op (realVecToComplex (z - x)) =
        (A_op (realVecToComplex z) - W') + (W' - A_op (realVecToComplex x)) := by
      rw [realVecToComplex_sub, map_sub]; abel
    have htri : ‖A_op (realVecToComplex (z - x))‖ ≤ 2 * ‖W' - A_op (realVecToComplex x)‖ := by
      linarith [hsplit ▸ norm_add_le (A_op (realVecToComplex z) - W')
        (W' - A_op (realVecToComplex x))]
    rw [norm_sub_rev x z, div_mul_eq_mul_div, le_div_iff₀' hτ]; exact le_trans hmul htri

/-! ### 2. Compactness of Sublevel Sets and Closedness of Shifted Cone Images -/

/-- Sublevel sets `{z ∈ ℝ_+^N | ‖A_op z - W'‖ ≤ γ}` are compact under `HasSignedKernelCondition`. -/
theorem isCompact_nnlr_levelSet_of_normed {N S : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A_op : (Fin N → ℂ) →ₗ[ℂ] E} (hSKC : HasSignedKernelCondition A_op S)
    (W' : E) (γ : ℝ) : IsCompact {z ∈ nonnegVecSet N | ‖A_op (realVecToComplex z) - W'‖ ≤ γ} := by
  rw [Metric.isCompact_iff_isClosed_bounded]; refine ⟨(isClosed_nonnegVecSet N).inter (isClosed_le
    (continuous_norm.comp ((continuous_apply_realVecToComplex A_op).sub continuous_const))
    continuous_const), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Metric.isBounded_iff.mpr ⟨0, fun x _ y _ ↦ by simp [Subsingleton.elim x y]⟩
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    let R : ℝ := (2 / robustnessConstant A_op S) * (max γ 0 + ‖W'‖)
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R)).subset ?_
    rintro z ⟨hz_nn, hz_le⟩
    have hbd := nnlr_error_bound_of_hasSignedKernelCondition A_op hSKC
      ⟨zero_mem_sparseVecSet N S, zero_mem_nonnegVecSet N⟩ (A_op (realVecToComplex z)) hz_nn
      fun _ _ ↦ by simp
    simp only [zero_sub, norm_neg, realVecToComplex_zero, map_zero, sub_zero] at hbd
    have h1 := norm_add_le (A_op (realVecToComplex z) - W') W'; rw [sub_add_cancel] at h1
    have hAz : ‖A_op (realVecToComplex z)‖ ≤ max γ 0 + ‖W'‖ := by linarith [le_max_left γ 0]
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hbd (mul_le_mul_of_nonneg_left hAz
      (div_nonneg zero_le_two (robustnessConstant_nonneg A_op S)))

section L2LevelSet
open scoped Matrix.Norms.L2Operator
/-- Spectral-norm non-negative least residual sublevel sets are compact under SKC. -/
theorem isCompact_nnlr_levelSet {M N S : ℕ} {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ}
    (hSKC : HasSignedKernelCondition A_op S) (W' : Matrix (Fin M) (Fin M) ℂ) (γ : ℝ) :
    IsCompact {z ∈ nonnegVecSet N | ‖A_op (realVecToComplex z) - W'‖ ≤ γ} :=
  isCompact_nnlr_levelSet_of_normed hSKC W' γ
end L2LevelSet

/-- Under `HasSignedKernelCondition`, `{A_op z | z ∈ ℝ_+^N}` is closed. -/
theorem isClosed_image_nonnegVecSet {M N S : ℕ}
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} (hSKC : HasSignedKernelCondition A_op S) :
    IsClosed {A_op (realVecToComplex z) | z ∈ nonnegVecSet N} := by
  open scoped Matrix.Norms.L2Operator in
  rw [← isSeqClosed_iff_isClosed]; intro y Y hy hlim; choose z hz_nn hz_eq using hy
  have hev : ∀ᶠ k in atTop, z k ∈ {w ∈ nonnegVecSet N | ‖A_op (realVecToComplex w) - Y‖ ≤ 1} := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
      (Iio_mem_nhds zero_lt_one)] with k hk using ⟨hz_nn k, by rw [hz_eq k]; exact le_of_lt hk⟩
  obtain ⟨z₀, hz₀, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_nnlr_levelSet hSKC Y 1).tendsto_subseq' hev.frequently
  have hyφ1 : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (A_op (realVecToComplex z₀))) := by
    simpa [Function.comp_def, hz_eq] using
      ((continuous_apply_realVecToComplex A_op).tendsto z₀).comp hφ_lim
  exact ⟨z₀, hz₀.1, tendsto_nhds_unique hyφ1 (hlim.comp hφ_mono.tendsto_atTop)⟩

/-- Under `HasSignedKernelCondition`, the shifted cone image `{A_op z + Sigma | z ∈ ℝ_+^N}` is
closed. -/
theorem isClosed_add_image_nonnegVecSet {M N S : ℕ}
    {A_op : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ} (hSKC : HasSignedKernelCondition A_op S)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) :
    IsClosed {A_op (realVecToComplex z) + Sigma | z ∈ nonnegVecSet N} := by
  rw [show {A_op (realVecToComplex z) + Sigma | z ∈ nonnegVecSet N} =
      (fun Y : Matrix (Fin M) (Fin M) ℂ ↦ Y - Sigma) ⁻¹'
        {A_op (realVecToComplex z) | z ∈ nonnegVecSet N} by ext Y; simp [eq_sub_iff_add_eq]]
  exact (isClosed_image_nonnegVecSet hSKC).preimage (continuous_id.sub continuous_const)

/-- Every column of `A` is non-zero when `codebookOp A` satisfies `HasSignedKernelCondition`. -/
theorem col_ne_zero_of_hasSignedKernelCondition {M N S : ℕ} {A : Matrix (Fin M) (Fin N) ℂ}
    (hSKC : HasSignedKernelCondition (codebookOp A) S) (n : Fin N) : A.col n ≠ 0 := by
  intro hcol; let e : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single n 1)
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congr_arg (fun w ↦ w n) h0
  have hker : codebookOp A (realVecToComplex e) = 0 := by
    rw [codebookOp_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkn : k = n <;> simp [e, hcol, hkn]
  have hlt := (hasSignedKernelCondition_iff_real (codebookOp A) S).mp hSKC e hker he_ne
  have hemp : (Finset.univ.filter fun k : Fin N ↦ e k < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ not_lt.mpr (by
      simp only [e, Pi.single_apply]; split_ifs <;> norm_num)
  rw [hemp, Finset.card_empty] at hlt; exact Nat.not_lt_zero S hlt

/-! ### 3. Optimal Sample-Rate Codebook Existence via Lacunary Polynomial Curve -/

private def lacunaryVec (M : ℕ) (t : ℝ) : Fin M → ℂ :=
  fun m ↦ ((t ^ (4 ^ (m : ℕ)) : ℝ) : ℂ) + Complex.I * ((t ^ (2 * 4 ^ (m : ℕ)) : ℝ) : ℂ)
private def quadLacunary {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) : ℝ :=
  (star (lacunaryVec M t) ⬝ᵥ (H *ᵥ lacunaryVec M t)).re
private def quadTermPoly (z : ℂ) (i j : ℕ) : Polynomial ℝ :=
  Polynomial.C z.re * (Polynomial.X ^ (4 ^ i + 4 ^ j) + Polynomial.X ^ (2 * 4 ^ i + 2 * 4 ^ j)) +
    Polynomial.C z.im * (Polynomial.X ^ (2 * 4 ^ i + 4 ^ j) - Polynomial.X ^ (4 ^ i + 2 * 4 ^ j))
private def quadPoly {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) : Polynomial ℝ :=
  ∑ i : Fin M, ∑ j : Fin M, quadTermPoly (H i j) i j
private theorem poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  classical induction s using Finset.induction_on <;> simp [*]
private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical induction s using Finset.induction_on <;> simp [*]
private theorem eval_quadPoly {M : ℕ} (H : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) :
    (quadPoly H).eval t = quadLacunary H t := by
  simp only [quadPoly, quadTermPoly, quadLacunary, dotProduct, mulVec, Finset.mul_sum,
    Complex.re_sum, poly_eval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [lacunaryVec, Pi.star_apply, RCLike.star_def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_add,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
private theorem pow_four_step {a b : ℕ} (h : a < b) : 4 * 4 ^ a ≤ 4 ^ b :=
  (show 4 * 4 ^ a = 4 ^ (a + 1) by ring) ▸ Nat.pow_le_pow_right (by omega) (by omega)
private theorem pow_four_rel (a b : ℕ) :
    (a < b ∧ 4 * 4 ^ a ≤ 4 ^ b) ∨ (a = b ∧ 4 ^ a = 4 ^ b) ∨ (b < a ∧ 4 * 4 ^ b ≤ 4 ^ a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Or.inl ⟨h, pow_four_step h⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨h, pow_four_step h⟩)
private theorem quadTermPoly_coeff_outside (z : ℂ) {i j m ℓ d : ℕ}
    (hd : (m ≤ ℓ ∧ d = 4 ^ m + 4 ^ ℓ) ∨ (m < ℓ ∧ d = 2 * 4 ^ m + 4 ^ ℓ))
    (hne : ¬((i = m ∧ j = ℓ) ∨ (i = ℓ ∧ j = m))) : (quadTermPoly z i j).coeff d = 0 := by
  have hpi := Nat.one_le_pow i 4 (by omega); have hpj := Nat.one_le_pow j 4 (by omega)
  have hpm := Nat.one_le_pow m 4 (by omega); have hpℓ := Nat.one_le_pow ℓ 4 (by omega)
  have hmℓ := pow_four_rel m ℓ; have him := pow_four_rel i m; have hjm := pow_four_rel j m
  have hiℓ := pow_four_rel i ℓ; have hjℓ := pow_four_rel j ℓ
  simp [quadTermPoly, show d ≠ 4 ^ i + 4 ^ j by omega, show d ≠ 2 * 4 ^ i + 2 * 4 ^ j by omega,
    show d ≠ 2 * 4 ^ i + 4 ^ j by omega, show d ≠ 4 ^ i + 2 * 4 ^ j by omega]
private theorem sum_offDiag_pair {M : ℕ} {m ℓ : Fin M} (hne : m ≠ ℓ) (f : Fin M → Fin M → ℝ)
    (hz : ∀ i j : Fin M, ¬((i = m ∧ j = ℓ) ∨ (i = ℓ ∧ j = m)) → f i j = 0) :
    ∑ i : Fin M, ∑ j : Fin M, f i j = f m ℓ + f ℓ m := by
  rw [Finset.sum_eq_add m ℓ hne
    (fun i _ ⟨h1, h2⟩ ↦ Finset.sum_eq_zero fun j _ ↦ hz i j (by tauto)) (by simp) (by simp),
    Finset.sum_eq_single ℓ (fun j _ hj ↦ hz m j (by tauto)) (by simp),
    Finset.sum_eq_single m (fun j _ hj ↦ hz ℓ j (by tauto)) (by simp)]
private theorem eq_zero_of_isHermitian_quadLacunary_eq_zero {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.IsHermitian) {a b : ℝ} (hab : a < b) (hzero : ∀ t ∈ Ioo a b, quadLacunary H t = 0) :
    H = 0 := by
  have hp : quadPoly H = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hab).mono
    fun t ht ↦ by change (quadPoly H).eval t = 0; rw [eval_quadPoly]; exact hzero t ht)
  let qf (r s : Fin M) : Polynomial ℝ := quadTermPoly (H r s) r s
  have hcoeff (d : ℕ) : ∑ i : Fin M, ∑ j : Fin M, (qf i j).coeff d = 0 := by
    simpa [quadPoly, qf, poly_coeff_sum] using congr_arg (fun p : Polynomial ℝ ↦ p.coeff d) hp
  have hoff {m ℓ : Fin M} (hmℓ : m < ℓ) : H m ℓ = 0 := by
    have hmℓ_val : (m : ℕ) < (ℓ : ℕ) := hmℓ; have hmℓ_pow := pow_four_step hmℓ_val
    have hpm := Nat.one_le_pow (m : ℕ) 4 (by omega); have hne : m ≠ ℓ := ne_of_lt hmℓ
    have hre := hcoeff (4 ^ (m : ℕ) + 4 ^ (ℓ : ℕ))
    have him := hcoeff (2 * 4 ^ (m : ℕ) + 4 ^ (ℓ : ℕ))
    rw [sum_offDiag_pair hne (fun i j ↦ (qf i j).coeff _) fun i j hij ↦
      quadTermPoly_coeff_outside _ (Or.inl ⟨hmℓ_val.le, rfl⟩) (by simpa [Fin.ext_iff] using hij)]
      at hre
    rw [sum_offDiag_pair hne (fun i j ↦ (qf i j).coeff _) fun i j hij ↦
      quadTermPoly_coeff_outside _ (Or.inr ⟨hmℓ_val, rfl⟩) (by simpa [Fin.ext_iff] using hij)]
      at him
    have hsym : (H ℓ m).re = (H m ℓ).re := by simpa using congr_arg Complex.re (hH.apply ℓ m).symm
    have hskew : (H ℓ m).im = -(H m ℓ).im := by
      have h := congr_arg Complex.im (hH.apply ℓ m)
      simp only [RCLike.star_def, Complex.conj_im] at h; linarith
    simp only [qf, quadTermPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, hsym, hskew] at hre him
    split_ifs at hre <;> try (exfalso; omega)
    split_ifs at him <;> try (exfalso; omega)
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hdiag (i : Fin M) : H i i = 0 := by
    have hpi := Nat.one_le_pow (i : ℕ) 4 (by omega); have hre := hcoeff (4 ^ (i : ℕ) + 4 ^ (i : ℕ))
    have hsum1 := Finset.sum_eq_single i
      (f := fun r : Fin M ↦ ∑ s : Fin M, (qf r s).coeff (4 ^ (i : ℕ) + 4 ^ (i : ℕ)))
      (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ quadTermPoly_coeff_outside _
        (Or.inl ⟨le_rfl, rfl⟩) (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hr (Fin.ext h)))
      (fun h ↦ absurd (Finset.mem_univ i) h)
    have hsum2 := Finset.sum_eq_single i
      (f := fun s : Fin M ↦ (qf i s).coeff (4 ^ (i : ℕ) + 4 ^ (i : ℕ)))
      (fun s _ hs ↦ quadTermPoly_coeff_outside _ (Or.inl ⟨le_rfl, rfl⟩)
        (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact hs (Fin.ext h)))
      (fun h ↦ absurd (Finset.mem_univ i) h)
    rw [hsum1, hsum2] at hre
    simp only [qf, quadTermPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte] at hre
    split_ifs at hre <;> try (exfalso; omega)
    have him : (H i i).im = 0 := by
      have h := congr_arg Complex.im (hH.apply i i)
      simp only [RCLike.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext (by simp; linarith) (by simp [him])
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.zero_apply]; rcases lt_trichotomy i j with h | rfl | h
  · exact hoff h
  · exact hdiag i
  · rw [← hH.apply i j, hoff h, star_zero]
private def hermIdxEquiv (M : ℕ) : Fin (M ^ 2) ≃ Fin M × Fin M :=
  (Fin.castOrderIso (sq M)).toEquiv.trans finProdFinEquiv.symm
private def hermMat {M : ℕ} (c : Fin M × Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ if i = j then (c (i, i) : ℂ)
    else if i < j then (c (i, j) : ℂ) + Complex.I * (c (j, i) : ℂ)
    else (c (j, i) : ℂ) - Complex.I * (c (i, j) : ℂ)
private theorem isHermitian_hermMat {M : ℕ} (c : Fin M × Fin M → ℝ) : (hermMat c).IsHermitian := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hermMat, ne_of_lt hij, ne_of_gt hij, hij, not_lt_of_gt hij, sub_eq_add_neg]
  · simp [hermMat]
  · simp [hermMat, ne_of_gt hji, ne_of_lt hji, hji, not_lt_of_gt hji, sub_eq_add_neg]
private theorem hermMat_eq_zero_iff {M : ℕ} (c : Fin M × Fin M → ℝ) : hermMat c = 0 ↔ c = 0 := by
  refine ⟨fun h0 ↦ funext fun ⟨i, j⟩ ↦ ?_, fun hc ↦ by ext i j; simp [hermMat, hc]⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [hermMat, ne_of_lt hij, hij] using congr_arg (fun B : Matrix _ _ ℂ ↦ (B i j).re) h0
  · simpa [hermMat] using congr_arg (fun B : Matrix _ _ ℂ ↦ (B i i).re) h0
  · simpa [hermMat, ne_of_lt hji, hji] using congr_arg (fun B : Matrix _ _ ℂ ↦ (B j i).im) h0
private theorem hermMat_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin M × Fin M → ℝ) :
    hermMat (fun p ↦ ∑ k ∈ s, f k p) = ∑ k ∈ s, hermMat (f k) := by
  ext i j; simp only [hermMat, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
private theorem hermMat_smul {M : ℕ} (r : ℝ) (c : Fin M × Fin M → ℝ) :
    hermMat (fun p ↦ r * c p) = (r : ℂ) • hermMat c := by
  ext i j; simp only [hermMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring
private def IsRatRegOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℝ, (∀ x ∈ Ioo a b, q.eval x ≠ 0) ∧ ∀ x ∈ Ioo a b, f x = p.eval x / q.eval x
private theorem IsRatRegOn.mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) {f : ℝ → ℝ}
    (hf : IsRatRegOn a b f) : IsRatRegOn a' b' f :=
  let ⟨p, q, hq, hfeq⟩ := hf
  ⟨p, q, fun x hx ↦ hq x (Ioo_subset_Ioo ha hb hx), fun x hx ↦ hfeq x (Ioo_subset_Ioo ha hb hx)⟩
private theorem IsRatRegOn.contDiffAt {a b : ℝ} {f : ℝ → ℝ} (hf : IsRatRegOn a b f) {x : ℝ}
    (hx : x ∈ Ioo a b) (m : ℕ) : ContDiffAt ℝ m f x := by
  obtain ⟨p, q, hq, hfeq⟩ := hf
  have hp (r : Polynomial ℝ) : ContDiffAt ℝ m (fun t : ℝ ↦ r.eval t) x := by
    simpa using (r.contDiff_aeval (R := ℝ) (𝕜 := ℝ) m).contDiffAt (x := x)
  refine ((hp p).div (hp q) (hq x hx)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using hfeq t ht
private theorem IsRatRegOn.add {a b : ℝ} {f g : ℝ → ℝ} (hf : IsRatRegOn a b f)
    (hg : IsRatRegOn a b g) : IsRatRegOn a b (fun x ↦ f x + g x) := by
  obtain ⟨p₁, q₁, hq₁, hf₁⟩ := hf; obtain ⟨p₂, q₂, hq₂, hg₂⟩ := hg
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁ x hx) (hq₂ x hx)
  · dsimp only; rw [hf₁ x hx, hg₂ x hx, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, div_add_div _ _ (hq₁ x hx) (hq₂ x hx)]; ring
private theorem IsRatRegOn.const_mul {a b : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : IsRatRegOn a b f) :
    IsRatRegOn a b (fun x ↦ c * f x) := by
  obtain ⟨p, q, hq, hfeq⟩ := hf; refine ⟨Polynomial.C c * p, q, hq, fun x hx ↦ ?_⟩
  dsimp only; rw [hfeq x hx, Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
private theorem IsRatRegOn.sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsRatRegOn a b (f i)) : IsRatRegOn a b (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private theorem IsRatRegOn.eq_zero_of_subinterval {a b a₁ b₁ : ℝ} (ha : a ≤ a₁) (hab₁ : a₁ < b₁)
    (hb : b₁ ≤ b) {f : ℝ → ℝ} (hf : IsRatRegOn a b f) (hzero : ∀ x ∈ Ioo a₁ b₁, f x = 0) :
    ∀ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨p, q, hq, hfeq⟩ := hf
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p ((Set.Ioo_infinite hab₁).mono
    fun x hx ↦ (div_eq_zero_iff.mp (hfeq x (Ioo_subset_Ioo ha hb hx) ▸ hzero x hx)).resolve_right
      (hq x (Ioo_subset_Ioo ha hb hx)))
  intro x hx; rw [hfeq x hx, hp0, Polynomial.eval_zero, zero_div]
private theorem IsRatRegOn.exists_subinterval_ne_zero {a b : ℝ} {f : ℝ → ℝ} (hf : IsRatRegOn a b f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hne : f x₀ ≠ 0) :
    ∃ a₁ b₁ : ℝ, a ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ b ∧ ∀ x ∈ Ioo a₁ b₁, f x ≠ 0 := by
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hf.contDiffAt hx₀ 0).continuousAt.eventually_ne hne)
  let δ : ℝ := min (r / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hδ : 0 < δ := lt_min (half_pos hr_pos) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hδ1 : δ ≤ (x₀ - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ2 : δ ≤ (b - x₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨x₀ - δ, x₀ + δ, by linarith [hx₀.1], by linarith, by linarith [hx₀.2], fun x hx ↦ ?_⟩
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  exact hr_ball x (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1],
    by linarith [hx.2]⟩)
private theorem IsRatRegOn.quotient_deriv {a b : ℝ} {f g : ℝ → ℝ} (hf : IsRatRegOn a b f)
    (hg : IsRatRegOn a b g) (hg_ne : ∀ x ∈ Ioo a b, g x ≠ 0) :
    IsRatRegOn a b (fun x ↦ deriv (fun t ↦ f t / g t) x) := by
  obtain ⟨p₁, q₁, hq₁, hf₁⟩ := hf; obtain ⟨p₂, q₂, hq₂, hg₂⟩ := hg
  let P : Polynomial ℝ := p₁ * q₂; let Q : Polynomial ℝ := q₁ * p₂
  have hQ_ne : ∀ x ∈ Ioo a b, Q.eval x ≠ 0 := fun x hx ↦ by
    have hgx := hg_ne x hx; rw [hg₂ x hx] at hgx; rw [Polynomial.eval_mul]
    exact mul_ne_zero (hq₁ x hx) (fun hp0 ↦ hgx (by rw [hp0, zero_div]))
  refine ⟨P.derivative * Q - P * Q.derivative, Q ^ 2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Polynomial.eval_pow]; exact pow_ne_zero 2 (hQ_ne x hx)
  · dsimp only; have hev : (fun t ↦ f t / g t) =ᶠ[𝓝 x] (fun t ↦ P.eval t / Q.eval t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [hf₁ t ht, hg₂ t ht, div_div_div_eq]; simp only [P, Q, Polynomial.eval_mul]
    rw [(((P.hasDerivAt x).div (Q.hasDerivAt x) (hQ_ne x hx)).congr_of_eventuallyEq hev).deriv]
    simp
private theorem exists_subinterval_hasNonvanishingWronskiansOn :
    ∀ (D : ℕ) {a b : ℝ}, a < b → ∀ (u : Fin D → ℝ → ℝ), (∀ i, IsRatRegOn a b (u i)) →
      LinearIndependent ℝ (fun i (x : Ioo a b) ↦ u i x) →
      ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ Real.HasNonvanishingWronskiansOn u (Ioo a' b')
  | 0, a, b, hab, u, _, _ => ⟨a, b, le_rfl, hab, le_rfl, fun i ↦ i.elim0, fun k hk _ _ ↦ by
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [Real.smoothWronskian_zero]⟩
  | n + 1, a, b, _, u, hu_rat, hu_li => by
      have hu0_ex : ∃ x₀ ∈ Ioo a b, u 0 x₀ ≠ 0 := by
        by_contra hall; push Not at hall; let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
        have hsum0 : (∑ i : Fin (n + 1), e0 i • fun x : Ioo a b ↦ u i x) = 0 := by
          ext ⟨x, hx⟩; rw [Finset.sum_apply, Finset.sum_eq_single 0
            (fun i _ hi ↦ by simp [e0, hi]) (by simp)]; simp [e0, hall x hx]
        simpa [e0] using Fintype.linearIndependent_iff.mp hu_li e0 hsum0 0
      obtain ⟨x₀, hx₀, hu0_ne⟩ := hu0_ex
      obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hu0_nz⟩ := (hu_rat 0).exists_subinterval_ne_zero hx₀ hu0_ne
      let v : Fin n → ℝ → ℝ := Real.quotientDerivSystem u
      have hv_rat (j : Fin n) : IsRatRegOn a₁ b₁ (v j) :=
        ((hu_rat j.succ).mono ha₁ hb₁).quotient_deriv ((hu_rat 0).mono ha₁ hb₁) hu0_nz
      have hv_li : LinearIndependent ℝ (fun j (x : Ioo a₁ b₁) ↦ v j x) := by
        rw [Fintype.linearIndependent_iff]; intro c hc_sum
        let F : ℝ → ℝ := fun t ↦ (∑ j : Fin n, c j * u j.succ t) / u 0 t
        have hF_deriv (x : ℝ) (hx : x ∈ Ioo a₁ b₁) : HasDerivAt F (∑ j, c j * v j x) x := by
          have hxab := Ioo_subset_Ioo ha₁ hb₁ hx
          have hd (j : Fin n) : HasDerivAt (fun t ↦ c j * (u j.succ t / u 0 t)) (c j * v j x) x :=
            ((((hu_rat j.succ).contDiffAt hxab 1).differentiableAt one_ne_zero).div
              (((hu_rat 0).contDiffAt hxab 1).differentiableAt one_ne_zero)
              (hu0_nz x hx)).hasDerivAt.const_mul (c j)
          refine (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hd j).congr_of_eventuallyEq ?_
          filter_upwards with t; simp [F, Finset.sum_div, mul_div_assoc]
        have hF_diffOn : DifferentiableOn ℝ F (Ioo a₁ b₁) :=
          fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt
        have hF_d0 : Set.EqOn (deriv F) 0 (Ioo a₁ b₁) := fun x hx ↦ by
          rw [(hF_deriv x hx).deriv]; simpa [smul_eq_mul] using congr_fun hc_sum ⟨x, hx⟩
        have hm₁ : (a₁ + b₁) / 2 ∈ Ioo a₁ b₁ := ⟨by linarith, by linarith⟩
        let cFull : Fin (n + 1) → ℝ := Fin.cons (-F ((a₁ + b₁) / 2)) c
        have hcomb_all : ∀ x ∈ Ioo a b, ∑ i : Fin (n + 1), cFull i * u i x = 0 :=
          (IsRatRegOn.sum Finset.univ fun i _ ↦
            (hu_rat i).const_mul (cFull i)).eq_zero_of_subinterval ha₁ hab₁ hb₁ fun x hx ↦ by
              have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hF_diffOn
                hF_d0 hx hm₁
              rw [Fin.sum_univ_succ]; simp [cFull, (div_eq_iff (hu0_nz x hx)).mp hconst]
        have hcFull0 := Fintype.linearIndependent_iff.mp hu_li cFull
          (by ext ⟨x, hx⟩; simpa [smul_eq_mul] using hcomb_all x hx)
        intro j; simpa [cFull] using hcFull0 j.succ
      obtain ⟨a', b', ha', hab', hb', hv_wr⟩ :=
        exists_subinterval_hasNonvanishingWronskiansOn n hab₁ v hv_rat hv_li
      refine ⟨a', b', le_trans ha₁ ha', hab', le_trans hb' hb₁,
        fun i x hx ↦ (hu_rat i).contDiffAt
          (Ioo_subset_Ioo (le_trans ha₁ ha') (le_trans hb' hb₁) hx) n, fun k hk x hx ↦ ?_⟩
      rcases k with _ | m
      · simp [Real.smoothWronskian_zero]
      · have hx₁ : x ∈ Ioo a₁ b₁ := Ioo_subset_Ioo ha' hb' hx
        have hx_ab : x ∈ Ioo a b := Ioo_subset_Ioo (le_trans ha₁ ha') (le_trans hb' hb₁) hx
        rw [Real.smoothWronskian_eq_pow_mul_quotientDeriv
          (fun i : Fin (m + 1) ↦ u ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
          (fun _ ↦ (hu_rat _).contDiffAt hx_ab m) (hu0_nz x hx₁)]
        exact mul_ne_zero (pow_ne_zero (m + 1) (hu0_nz x hx₁))
          (hv_wr.2 m (Nat.le_of_succ_le_succ hk) x hx)
private theorem same_sign_of_no_zero {a' b' p r : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo a' b')) (hp : p ∈ Ioo a' b') (hr : r ∈ Ioo a' b') (hpr : p < r)
    (hno : ∀ x ∈ Icc p r, g x ≠ 0) : 0 < g p * g r := by
  by_contra hle; push Not at hle
  have hsub : Icc p r ⊆ Ioo a' b' := fun x hx ↦ ⟨lt_of_lt_of_le hp.1 hx.1, lt_of_le_of_lt hx.2 hr.2⟩
  have hne := mul_ne_zero (hno p (left_mem_Icc.mpr hpr.le)) (hno r (right_mem_Icc.mpr hpr.le))
  rcases mul_neg_iff.mp (lt_of_le_of_ne hle hne) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hpr.le (hg_cont.mono hsub) ⟨h2.le, h1.le⟩
    exact hno w hw hw0
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hpr.le (hg_cont.mono hsub) ⟨h1.le, h2.le⟩
    exact hno w hw hw0
private theorem deriv_eq_zero_of_pos_endpts {a' b' p q r : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo a' b')) (hp : p ∈ Ioo a' b') (hr : r ∈ Ioo a' b') (hpq : p < q)
    (hqr : q < r) (hgq : g q = 0) (h1 : 0 < g p) (h2 : 0 < g r)
    (huniq : ∀ x ∈ Icc p r, g x = 0 → x = q) : deriv g q = 0 := by
  have hsub : Icc p r ⊆ Ioo a' b' := fun x hx ↦ ⟨lt_of_lt_of_le hp.1 hx.1, lt_of_le_of_lt hx.2 hr.2⟩
  refine IsLocalMin.deriv_eq_zero ?_; filter_upwards [Ioo_mem_nhds hpq hqr] with x hx
  rw [hgq]; by_contra hneg; push Not at hneg
  rcases lt_or_gt_of_ne (fun h : x = q ↦ by subst h; linarith) with hlt | hgt'
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hx.1.le
      (hg_cont.mono ((Icc_subset_Icc_right (hlt.trans hqr).le).trans hsub)) ⟨hneg.le, h1.le⟩
    linarith [hw.2, huniq w ⟨hw.1, le_trans hw.2 (hlt.trans hqr).le⟩ hw0]
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hx.2.le
      (hg_cont.mono ((Icc_subset_Icc_left (hpq.trans hgt').le).trans hsub)) ⟨hneg.le, h2.le⟩
    linarith [hw.1, huniq w ⟨le_trans (hpq.trans hgt').le hw.1, hw.2⟩ hw0]
private theorem opp_sign_of_unique_simple_zero {a' b' p q r : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo a' b')) (hp : p ∈ Ioo a' b') (hr : r ∈ Ioo a' b') (hpq : p < q)
    (hqr : q < r) (hgq : g q = 0) (hdq : deriv g q ≠ 0)
    (huniq : ∀ x ∈ Icc p r, g x = 0 → x = q) : g p * g r < 0 := by
  have hgp : g p ≠ 0 := fun h0 ↦ hpq.ne (huniq p ⟨le_rfl, (hpq.trans hqr).le⟩ h0)
  have hgr : g r ≠ 0 := fun h0 ↦ hqr.ne' (huniq r ⟨(hpq.trans hqr).le, le_rfl⟩ h0)
  by_contra hge; push Not at hge
  rcases mul_pos_iff.mp (lt_of_le_of_ne hge (mul_ne_zero hgp hgr).symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hdq (deriv_eq_zero_of_pos_endpts hg_cont hp hr hpq hqr hgq h1 h2 huniq)
  · have hdneg := deriv_eq_zero_of_pos_endpts hg_cont.neg hp hr hpq hqr (by simp [hgq])
      (neg_pos.mpr h1) (neg_pos.mpr h2) fun x hx hx0 ↦ huniq x hx (neg_eq_zero.mp hx0)
    rw [deriv.neg] at hdneg; exact hdq (neg_eq_zero.mp hdneg)
private theorem trace_codebookOp_mul {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (v : EuclideanSpace ℝ (Fin N)) (H : Matrix (Fin M) (Fin M) ℂ) :
    ((codebookOp A (realVecToComplex v)) * H).trace.re =
      ∑ n : Fin N, v n * (star (A.col n) ⬝ᵥ (H *ᵥ A.col n)).re := by
  rw [codebookOp_apply, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, realVecToComplex_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 2; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, mulVec, Pi.star_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Deterministic codebook existence satisfying `HasSignedKernelCondition` for all
$S \le \lceil \frac{1}{2} M^2 \rceil - 1$. -/
theorem exists_codebook_hasSignedKernelCondition (M N : ℕ) :
    ∃ A : Matrix (Fin M) (Fin N) ℂ, ∀ S : ℕ,
      (S : ℤ) ≤ ⌈(1 / 2 : ℝ) * (M : ℝ) ^ 2⌉ - 1 → HasSignedKernelCondition (codebookOp A) S := by
  rcases eq_or_ne M 0 with rfl | hM_ne
  · exact ⟨0, fun S hS ↦ by norm_num at hS; omega⟩
  have : NeZero M := ⟨hM_ne⟩; let D : ℕ := M ^ 2
  let eBasis : Fin D → Fin M × Fin M → ℝ := fun k p ↦ if p = hermIdxEquiv M k then 1 else 0
  let Bmat : Fin D → Matrix (Fin M) (Fin M) ℂ := fun k ↦ hermMat (eBasis k)
  let u : Fin D → ℝ → ℝ := fun k t ↦ quadLacunary (Bmat k) t
  have hu_rat (k : Fin D) : IsRatRegOn 0 1 (u k) :=
    ⟨quadPoly (Bmat k), 1, fun _ _ ↦ by simp, fun t _ ↦ by simp [u, eval_quadPoly]⟩
  have hcomb_quad (c : Fin D → ℝ) (t : ℝ) :
      quadLacunary (hermMat (c ∘ (hermIdxEquiv M).symm)) t = ∑ k : Fin D, c k * u k t := by
    have hfun : (c ∘ (hermIdxEquiv M).symm) = fun p ↦ ∑ k : Fin D, c k * eBasis k p := by
      ext p; rw [Finset.sum_eq_single ((hermIdxEquiv M).symm p)
        (fun k _ hk ↦ by simp [eBasis, show p ≠ hermIdxEquiv M k from fun h ↦ hk (by simp [h])])
        (by simp)]; simp [eBasis]
    have hherm : hermMat (c ∘ (hermIdxEquiv M).symm) = ∑ k : Fin D, (c k : ℂ) • Bmat k := by
      rw [hfun, hermMat_sum]; exact Finset.sum_congr rfl fun k _ ↦ hermMat_smul (c k) _
    simp only [hherm, quadLacunary, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, u]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
  have hu_li : LinearIndependent ℝ (fun k (x : Ioo (0 : ℝ) 1) ↦ u k x) := by
    rw [Fintype.linearIndependent_iff]; intro c hc_sum
    have hH0 := eq_zero_of_isHermitian_quadLacunary_eq_zero (isHermitian_hermMat _) zero_lt_one
      fun t ht ↦ by rw [hcomb_quad]; simpa [smul_eq_mul] using congr_fun hc_sum ⟨t, ht⟩
    intro k; simpa using congr_fun ((hermMat_eq_zero_iff _).mp hH0) (hermIdxEquiv M k)
  obtain ⟨a', b', ha'0, hab', hb'1, hu_wr⟩ :=
    exists_subinterval_hasNonvanishingWronskiansOn D zero_lt_one u hu_rat hu_li
  let t : Fin N → ℝ := fun n ↦ a' + ((n.1 + 1 : ℝ) / (N + 1 : ℝ)) * (b' - a')
  let A : Matrix (Fin M) (Fin N) ℂ := Matrix.of fun m n ↦ lacunaryVec M (t n) m
  refine ⟨A, fun S hS ↦ ?_⟩; have h2S : 2 * S < D := sampleRateBound_iff.mp hS
  rw [hasSignedKernelCondition_iff_real]; intro v hv_ker hv_ne; by_contra hneg_le
  push Not at hneg_le; rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact hv_ne (Subsingleton.elim v 0)
  have ht_mono : StrictMono t := fun n₁ n₂ hn ↦ by
    have hlt : ((n₁.1 + 1 : ℝ) / (N + 1 : ℝ)) < ((n₂.1 + 1 : ℝ) / (N + 1 : ℝ)) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hn 1) (by positivity)
    dsimp only [t]; linarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr hab')]
  have ht_mem (n : Fin N) : t n ∈ Ioo a' b' := by
    have hdiff : 0 < b' - a' := sub_pos.mpr hab'
    have hlt1 : ((n.1 + 1 : ℝ) / (N + 1 : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.add_lt_add_right n.2 1)
    exact ⟨by linarith [mul_pos (show 0 < (n.1 + 1 : ℝ) / (N + 1 : ℝ) by positivity) hdiff],
      by linarith [mul_lt_mul_of_pos_right hlt1 hdiff]⟩
  let supp : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ v n ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hv_ne (PiLp.ext fun n ↦ ?_); rw [PiLp.zero_apply]; by_contra hvn
    have hm : n ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ n, hvn⟩; simp [hemp] at hm
  let m : ℕ := supp.card; have hm_pos : 1 ≤ m := Finset.card_pos.mpr hsupp_ne
  let idx : Fin m ↪o Fin N := supp.orderEmbOfFin rfl; let w : Fin m → ℝ := fun k ↦ v (idx k)
  have hw_ne (k : Fin m) : w k ≠ 0 := (Finset.mem_filter.mp (supp.orderEmbOfFin_mem rfl k)).2
  let SC : Finset ℕ := (Finset.range (m - 1)).filter fun j ↦
    if hj : j + 1 < m then w ⟨j, by omega⟩ * w ⟨j + 1, hj⟩ < 0 else False
  have hSC_lt_m (j : ℕ) (hj : j ∈ SC) : j + 1 < m := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
  have hSC_le : SC.card ≤ 2 * S := by
    let filt (δ : ℕ) : Finset ℕ :=
      SC.filter fun j ↦ if hj : j + δ < m then w ⟨j + δ, hj⟩ < 0 else False
    have hhalf (δ : ℕ) (hδ : δ ≤ 1) : (filt δ).card ≤ S :=
      le_trans (Finset.card_le_card_of_injOn
        (fun j ↦ if hj : j + δ < m then (idx ⟨j + δ, hj⟩ : Fin N) else ⟨0, hN_pos⟩)
        (fun j hj ↦ by
          have hj_lt : j + δ < m := by have := hSC_lt_m j (Finset.mem_filter.mp hj).1; omega
          have hlt0 : w ⟨j + δ, hj_lt⟩ < 0 := by
            simpa [filt, hj_lt] using (Finset.mem_filter.mp hj).2
          simpa [hj_lt, w] using hlt0)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 : j₁ + δ < m := by have := hSC_lt_m j₁ (Finset.mem_filter.mp hj₁).1; omega
          have h2 : j₂ + δ < m := by have := hSC_lt_m j₂ (Finset.mem_filter.mp hj₂).1; omega
          simp only [h1, h2, ↓reduceDIte] at heq
          have := Fin.mk.inj (idx.injective heq); omega)) hneg_le
    have hcov : SC ⊆ filt 0 ∪ filt 1 := fun j hj ↦ by
      have hj_lt := hSC_lt_m j hj
      have hprod : w ⟨j, by omega⟩ * w ⟨j + 1, hj_lt⟩ < 0 := by
        simpa [hj_lt] using (Finset.mem_filter.mp hj).2
      rcases mul_neg_iff.mp hprod with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by simp [hj_lt, hr]⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, by simp [show j < m by omega, hl]⟩)
    linarith [Finset.card_le_card hcov, Finset.card_union_le (filt 0) (filt 1),
      hhalf 0 (by omega), hhalf 1 (by omega)]
  let sNode : Fin m → ℝ := fun k ↦ t (idx k)
  have hsNode_mono : StrictMono sNode := ht_mono.comp idx.strictMono
  have hs_le {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≤ b) :
      sNode ⟨a, ha⟩ ≤ sNode ⟨b, hb⟩ := hsNode_mono.monotone hab
  have hsNode_mem (k : Fin m) : sNode k ∈ Ioo a' b' := ht_mem (idx k)
  let rMid (j : ℕ) : ℝ :=
    if hj : j + 1 < m then (sNode ⟨j, by omega⟩ + sNode ⟨j + 1, hj⟩) / 2 else a'
  let Z : Finset ℝ := SC.image rMid
  have hrMid_bounds (j : ℕ) (hj : j + 1 < m) :
      sNode ⟨j, by omega⟩ < rMid j ∧ rMid j < sNode ⟨j + 1, hj⟩ := by
    have hlt : sNode ⟨j, by omega⟩ < sNode ⟨j + 1, hj⟩ := hsNode_mono (by simp [Fin.lt_def])
    simp only [rMid, hj, ↓reduceDIte]; exact ⟨by linarith, by linarith⟩
  have hZ_card : Z.card = SC.card := Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have h1 := hSC_lt_m j₁ hj₁; have h2 := hSC_lt_m j₂ hj₂; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(hrMid_bounds j₁ h1).2, (hrMid_bounds j₂ h2).1, hs_le h1 (by omega) hlt]
    · linarith [(hrMid_bounds j₁ h1).1, (hrMid_bounds j₂ h2).2, hs_le h2 (by omega) hgt]
  have hZ_sub : (Z : Set ℝ) ⊆ Ioo a' b' := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; have hj_lt := hSC_lt_m j hj
    exact ⟨lt_trans (hsNode_mem ⟨j, by omega⟩).1 (hrMid_bounds j hj_lt).1,
      lt_trans (hrMid_bounds j hj_lt).2 (hsNode_mem ⟨j + 1, hj_lt⟩).2⟩
  let K : ℕ := Z.card + 1; have hKD : K ≤ D := by omega
  let uK : Fin K → ℝ → ℝ := fun i ↦ u ⟨i.1, lt_of_lt_of_le i.2 hKD⟩
  have huK_wr : Real.HasNonvanishingWronskiansOn uK (Ioo a' b') :=
    ⟨fun i x hx ↦ (hu_rat ⟨i.1, lt_of_lt_of_le i.2 hKD⟩).contDiffAt
      (Ioo_subset_Ioo ha'0 hb'1 hx) (K - 1), fun k hk x hx ↦ hu_wr.2 k (le_trans hk hKD) x hx⟩
  let evalMap : (Fin K → ℝ) →ₗ[ℝ] (Z → ℝ) :=
    LinearMap.pi fun z : Z ↦ ∑ i : Fin K, LinearMap.smulRight (LinearMap.proj i) (uK i z.1)
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]; omega)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin K, c i * uK i x
  have hg_Z (z : ℝ) (hz : z ∈ Z) : g z = 0 := by
    simpa [evalMap, g, smul_eq_mul] using congr_fun (LinearMap.mem_ker.mp hc_mem) ⟨z, hz⟩
  have hg_iff_Z (x : ℝ) (hx : x ∈ Ioo a' b') : g x = 0 ↔ x ∈ Z := ⟨fun hgx ↦ by
    by_contra hxZ
    have hlt := huK_wr.card_zeros_lt hc_ne (Z := insert x Z)
      (fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hx) (hZ_sub ·))
      fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hgx) (hg_Z y)
    rw [Finset.card_insert_of_notMem hxZ] at hlt; omega, hg_Z x⟩
  have hg_deriv_ne (z : ℝ) (hz : z ∈ Z) : deriv g z ≠ 0 := fun hdz ↦ by
    let mult : ℝ → ℕ := fun x ↦ if x = z then 2 else 1
    have hmult := huK_wr.sum_zero_multiplicity_le hc_ne hZ_sub mult fun x hx j hj ↦ by
      by_cases hxz : x = z
      · subst hxz; simp only [mult, ↓reduceIte] at hj; interval_cases j
        · simpa using hg_Z x hx
        · simpa [iteratedDeriv_one] using hdz
      · simp only [mult, hxz, ↓reduceIte, Nat.lt_one_iff] at hj; subst hj; simpa using hg_Z x hx
    have herase : ∑ x ∈ Z.erase z, mult x = Z.card - 1 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun x hx ↦ by
        simp [mult, Finset.ne_of_mem_erase hx]]; simp [Finset.card_erase_of_mem hz]
    have hZ_pos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨z, hz⟩
    have hsum_mult : ∑ x ∈ Z, mult x = K := by
      rw [← Finset.add_sum_erase Z mult hz, herase]; simp only [mult, ↓reduceIte]; omega
    omega
  have hg_rat : IsRatRegOn a' b' g := IsRatRegOn.sum Finset.univ fun i _ ↦
    IsRatRegOn.const_mul (c i) (IsRatRegOn.mono ha'0 hb'1 (hu_rat ⟨i.1, lt_of_lt_of_le i.2 hKD⟩))
  have hg_cont : ContinuousOn g (Ioo a' b') := fun x hx ↦
    (hg_rat.contDiffAt hx 0).continuousAt.continuousWithinAt
  have hsNode_not_Z (k : Fin m) : sNode k ∉ Z := fun hkZ ↦ by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hkZ; have hj_lt := hSC_lt_m j hj
    rcases le_or_gt k.1 j with hle | hgt
    · linarith [(hrMid_bounds j hj_lt).1, hs_le k.2 (by omega) hle]
    · linarith [(hrMid_bounds j hj_lt).2, hs_le hj_lt k.2 hgt]
  have hstep (j : ℕ) (hj : j + 1 < m) :
      0 < (w ⟨j, by omega⟩ * g (sNode ⟨j, by omega⟩)) *
        (w ⟨j + 1, hj⟩ * g (sNode ⟨j + 1, hj⟩)) := by
    let p := sNode ⟨j, by omega⟩; let q := sNode ⟨j + 1, hj⟩
    have hp_mem : p ∈ Ioo a' b' := hsNode_mem ⟨j, by omega⟩
    have hr_mem : q ∈ Ioo a' b' := hsNode_mem ⟨j + 1, hj⟩
    have hpr : p < q := hsNode_mono (by simp [Fin.lt_def])
    have hZ_int (x : ℝ) (hxI : x ∈ Icc p q) (hxZ : x ∈ Z) : j ∈ SC ∧ x = rMid j := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxZ; have hi_lt := hSC_lt_m i hi
      have hij : i = j := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [(hrMid_bounds i hi_lt).2, hxI.1, hs_le hi_lt (by omega) hlt]
        · linarith [(hrMid_bounds i hi_lt).1, hxI.2, hs_le hj (by omega) hgt]
      subst hij; exact ⟨hi, rfl⟩
    change 0 < (w ⟨j, by omega⟩ * g p) * (w ⟨j + 1, hj⟩ * g q)
    rw [show (w ⟨j, by omega⟩ * g p) * (w ⟨j + 1, hj⟩ * g q) =
      (w ⟨j, by omega⟩ * w ⟨j + 1, hj⟩) * (g p * g q) by ring]
    by_cases hjSC : j ∈ SC
    · have hw_neg : w ⟨j, by omega⟩ * w ⟨j + 1, hj⟩ < 0 := by
        simpa [hj] using (Finset.mem_filter.mp hjSC).2
      have hr_in_Z : rMid j ∈ Z := Finset.mem_image_of_mem _ hjSC
      exact mul_pos_of_neg_of_neg hw_neg (opp_sign_of_unique_simple_zero hg_cont hp_mem hr_mem
        (hrMid_bounds j hj).1 (hrMid_bounds j hj).2 (hg_Z _ hr_in_Z) (hg_deriv_ne _ hr_in_Z)
        fun x hxI hgx0 ↦ (hZ_int x hxI ((hg_iff_Z x
          ⟨lt_of_lt_of_le hp_mem.1 hxI.1, lt_of_le_of_lt hxI.2 hr_mem.2⟩).mp hgx0)).2)
    · have hw_nneg : 0 ≤ w ⟨j, by omega⟩ * w ⟨j + 1, hj⟩ := by
        by_contra hlt; push Not at hlt
        exact hjSC (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hj, hlt]⟩)
      exact mul_pos (lt_of_le_of_ne hw_nneg (mul_ne_zero (hw_ne _) (hw_ne _)).symm)
        (same_sign_of_no_zero hg_cont hp_mem hr_mem hpr fun x hxI hgx0 ↦
          hjSC (hZ_int x hxI ((hg_iff_Z x
            ⟨lt_of_lt_of_le hp_mem.1 hxI.1, lt_of_le_of_lt hxI.2 hr_mem.2⟩).mp hgx0)).1)
  let term : Fin m → ℝ := fun k ↦ w k * g (sNode k); let t0 := term ⟨0, hm_pos⟩
  have hterm0_ne : t0 ≠ 0 := mul_ne_zero (hw_ne _)
    fun hg0 ↦ hsNode_not_Z ⟨0, hm_pos⟩ ((hg_iff_Z _ (hsNode_mem _)).mp hg0)
  have hsame_sign (k : ℕ) : ∀ hk : k < m, 0 < t0 * term ⟨k, hk⟩ := by
    induction k with
    | zero => exact fun _ ↦ mul_self_pos.mpr hterm0_ne
    | succ k ih =>
        intro hk; have h1 := ih (by omega); have h2 := hstep k hk
        have hsq : 0 < (term ⟨k, by omega⟩) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at h1
        have hprod : 0 < (term ⟨k, by omega⟩) ^ 2 * (t0 * term ⟨k + 1, hk⟩) := by
          linarith [show (t0 * term ⟨k, by omega⟩) * (term ⟨k, by omega⟩ * term ⟨k + 1, hk⟩) =
            (term ⟨k, by omega⟩) ^ 2 * (t0 * term ⟨k + 1, hk⟩) by ring, mul_pos h1 h2]
        exact (pos_iff_pos_of_mul_pos hprod).mp hsq
  let H : Matrix (Fin M) (Fin M) ℂ := ∑ i : Fin K, (c i : ℂ) • Bmat ⟨i.1, lt_of_lt_of_le i.2 hKD⟩
  have hsum_zero : ∑ k : Fin m, term k = 0 := by
    have htr0 : ((codebookOp A (realVecToComplex v)) * H).trace.re = 0 := by
      rw [hv_ker, zero_mul, Matrix.trace_zero, Complex.zero_re]
    rw [trace_codebookOp_mul] at htr0
    have hH_quad (n : Fin N) : (star (A.col n) ⬝ᵥ (H *ᵥ A.col n)).re = g (t n) := by
      rw [show A.col n = lacunaryVec M (t n) by ext i; simp [A]]
      simp only [H, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; exact Finset.sum_congr rfl fun i _ ↦ rfl
    simp_rw [hH_quad] at htr0
    have hsub_sum : ∑ n : Fin N, v n * g (t n) = ∑ n ∈ supp, v n * g (t n) := by
      rw [← Finset.sum_subset (Finset.subset_univ supp)]
      intro n _ hn; simp [show v n = 0 by by_contra hne0; exact hn (by simp [supp, hne0])]
    rw [← Finset.sum_coe_sort supp (fun n ↦ v n * g (t n))] at hsub_sum
    linarith [Fintype.sum_equiv (supp.orderIsoOfFin rfl) term
      (fun n : supp ↦ v n.1 * g (t n.1)) fun _ ↦ rfl]
  have hpos_sum : 0 < ∑ k : Fin m, t0 * term k :=
    Finset.sum_pos (fun k _ ↦ hsame_sign k.1 k.2) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  rw [← Finset.mul_sum, hsum_zero, mul_zero] at hpos_sum; exact lt_irrefl 0 hpos_sum

/-! ### 4. Counterexample to the Literal Prime-Phase Formula at `(M, N, S) = (3, 8, 4)` -/

/-- Literal codebook matrix $A \in \mathbb{C}^{M \times N}$ from the source proof formula with
$N' = \max\{M^2 - N, 0\}$. -/
def paperDefACodebook (M N : ℕ) : Matrix (Fin M) (Fin N) ℂ :=
  let N' : ℝ := max ((M : ℝ) ^ 2 - (N : ℝ)) 0
  Matrix.of fun (m : Fin M) (n : Fin N) ↦
    (((m.1 + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I *
      ((Real.sqrt ((Nat.nth Nat.Prime m.1 : ℝ) / (Nat.nth Nat.Prime M : ℝ)) *
        (Real.pi / ((N : ℝ) + N' + 1 - (M : ℝ) ^ 2)) * ((n.1 : ℝ) + N') : ℝ) : ℂ))

/-- Entrywise formula for `paperDefACodebook`. -/
@[simp] theorem paperDefACodebook_apply (M N : ℕ) (m : Fin M) (n : Fin N) :
    paperDefACodebook M N m n =
      (((m.1 + 1 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((Real.sqrt ((Nat.nth Nat.Prime m.1 : ℝ) / (Nat.nth Nat.Prime M : ℝ)) *
          (Real.pi / ((N : ℝ) + max ((M : ℝ) ^ 2 - (N : ℝ)) 0 + 1 - (M : ℝ) ^ 2)) *
          ((n.1 : ℝ) + max ((M : ℝ) ^ 2 - (N : ℝ)) 0) : ℝ) : ℂ)) := by rfl

private theorem paperDefACodebook_mul_conj (M N : ℕ) (m : Fin M) (n : Fin N) :
    paperDefACodebook M N m n * star (paperDefACodebook M N m n) = (((m.1 + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by
  set θ : ℝ := Real.sqrt ((Nat.nth Nat.Prime m.1 : ℝ) / (Nat.nth Nat.Prime M : ℝ)) *
    (Real.pi / ((N : ℝ) + max ((M : ℝ) ^ 2 - (N : ℝ)) 0 + 1 - (M : ℝ) ^ 2)) *
    ((n.1 : ℝ) + max ((M : ℝ) ^ 2 - (N : ℝ)) 0)
  let r : ℝ := (m.1 + 1 : ℝ) ^ (-(1 / 2 : ℝ))
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      show (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = -(Complex.I * (θ : ℂ)) by simp,
      add_neg_cancel, Complex.exp_zero]
  have hr2 : r ^ 2 = (m.1 + 1 : ℝ)⁻¹ := by
    have hpos : (0 : ℝ) < (m.1 + 1 : ℝ) := by positivity
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    exact Real.rpow_neg_one (m.1 + 1 : ℝ)
  calc paperDefACodebook M N m n * star (paperDefACodebook M N m n)
      = ((r ^ 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (θ : ℂ)))) := by
        change ((r : ℂ) * _) * star ((r : ℂ) * _) = _
        rw [star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring
    _ = (((m.1 + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hexp, mul_one, hr2]

/-- At `(M, N, S) = (3, 8, 4)`, the sample-rate bound holds, yet `paperDefACodebook 3 8` fails the
signed kernel condition of order `4`. -/
theorem not_hasSignedKernelCondition_paperDefACodebook_three_eight_four :
    (4 : ℤ) ≤ ⌈(1 / 2 : ℝ) * (3 : ℝ) ^ 2⌉ - 1 ∧
      ¬ HasSignedKernelCondition (codebookOp (paperDefACodebook 3 8)) 4 := by
  refine ⟨sampleRateBound_iff.mpr (by norm_num), fun hSKC ↦ ?_⟩
  let A := paperDefACodebook 3 8
  let lSum : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := ∑ n : Fin 8, LinearMap.proj n
  let lRe (i j : Fin 3) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := ∑ n : Fin 8,
    LinearMap.smulRight (LinearMap.proj n) (Matrix.vecMulVec (A.col n) (star (A.col n)) i j).re
  let lIm (i j : Fin 3) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := ∑ n : Fin 8,
    LinearMap.smulRight (LinearMap.proj n) (Matrix.vecMulVec (A.col n) (star (A.col n)) i j).im
  let realMap : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
    LinearMap.pi ![lSum, lRe 0 1, lIm 0 1, lRe 0 2, lIm 0 2, lRe 1 2, lIm 1 2]
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := realMap) (by simp))
  have hu0 : realMap u = 0 := LinearMap.mem_ker.mp hu_mem
  let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 u
  have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne (funext fun n ↦ by simpa [v] using congr_arg (· n) h0)
  have hv_ker : codebookOp A (realVecToComplex v) = 0 := by
    have hsum0 : ∑ n : Fin 8, u n = 0 := by simpa [realMap, lSum] using congr_fun hu0 0
    have hent (i j : Fin 3) (hr : lRe i j u = 0) (hi : lIm i j u = 0) :
        codebookOp A (realVecToComplex v) i j = 0 := Complex.ext
      (by simpa [codebookOp_apply, Matrix.sum_apply, lRe, v, smul_eq_mul] using hr)
      (by simpa [codebookOp_apply, Matrix.sum_apply, lIm, v, smul_eq_mul] using hi)
    have h01 := hent 0 1 (by simpa [realMap] using congr_fun hu0 1)
      (by simpa [realMap] using congr_fun hu0 2)
    have h02 := hent 0 2 (by simpa [realMap] using congr_fun hu0 3)
      (by simpa [realMap] using congr_fun hu0 4)
    have h12 := hent 1 2 (by simpa [realMap] using congr_fun hu0 5)
      (by simpa [realMap] using congr_fun hu0 6)
    have hherm : (codebookOp A (realVecToComplex v)).IsHermitian := by
      rw [Matrix.IsHermitian, codebookOp_apply, conjTranspose_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, RCLike.star_def, realVecToComplex_apply, smul_eq_mul, star_mul',
        Complex.conj_ofReal, starRingEnd_self_apply]; ring
    have hdiag (m : Fin 3) : codebookOp A (realVecToComplex v) m m = 0 := by
      simp only [codebookOp_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Matrix.col_apply, Pi.star_apply, realVecToComplex_apply, smul_eq_mul, A]
      simp_rw [paperDefACodebook_mul_conj 3 8 m, ← Finset.sum_mul]
      rw [show (∑ n : Fin 8, (v n : ℂ)) = ((∑ n : Fin 8, u n : ℝ) : ℂ) by simp [v],
        hsum0, Complex.ofReal_zero, zero_mul]
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [hdiag, h01, h02, h12, ← hherm.apply 1 0, ← hherm.apply 2 0, ← hherm.apply 2 1]
  have hreal_skc := (hasSignedKernelCondition_iff_real (codebookOp A) 4).mp hSKC
  have hcard1 := hreal_skc v hv_ker hv_ne
  have hcard2 := hreal_skc (-v) (by rw [show -v = (-1 : ℝ) • v by simp, realVecToComplex_smul,
    map_smul, hv_ker, smul_zero]) (neg_ne_zero.mpr hv_ne)
  have hdisj : Disjoint (Finset.univ.filter fun n : Fin 8 ↦ v n < 0)
      (Finset.univ.filter fun n : Fin 8 ↦ (-v) n < 0) :=
    Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
      have h1 := (Finset.mem_filter.mp hn1).2; have h2 := (Finset.mem_filter.mp hn2).2
      simp only [PiLp.neg_apply] at h2; linarith
  have htot : (Finset.univ.filter fun n : Fin 8 ↦ v n < 0).card +
      (Finset.univ.filter fun n : Fin 8 ↦ (-v) n < 0).card ≤ 8 := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact le_trans (Finset.card_le_univ _) (by simp)
  omega

end Papers.arxiv_2510_07044
