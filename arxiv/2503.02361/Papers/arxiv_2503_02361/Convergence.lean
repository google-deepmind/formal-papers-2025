module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Masoudi, Davod Khojasteh Salkuyeh,
   "Positive semidefinite and positive semidefinite splitting iteration methods for solving
   nonsingular positive semidefinite systems", arXiv:2503.02361,
   https://arxiv.org/abs/2503.02361, DOI: https://doi.org/10.4208/nmtma.OA-2025-0134. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_02361.ConvergenceBounds

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Convergence Theory and Special Cases for the PPS Method

Section 3 and Section 2 convergence conditions (i)–(vi) of Masoudi and Salkuyeh (`NMTA0134.tex`,
`arXiv:2503.02361v2`) on top of `Papers/arxiv_2503_02361/ConvergenceBounds.lean`.

## Main declarations

- `ppsR1`, `ppsR2`, `spectralRadius_ppsIterMatrix_eq_sSup_ppsR`,
  `spectralRadius_ppsIterMatrix_eq_sqrt_one_sub_sInf_ppsR`,
  `spectralRadius_ppsIterMatrix_lt_one_iff_forall_ppsR2_ne_zero`: Theorem 3.2 and `1 - min`
  formula.
- `ppsK`, `spectralRadius_lt_one_of_isStrictlyAccretive_ppsK`,
  `spectralRadius_lt_one_of_isStrictlyAccretive_K_unnormalized`,
  `spectralRadius_lt_one_of_commute`, `spectralRadius_lt_one_of_commute_on_eigenvectors`:
  Corollaries 3.1 and 3.2 and commuting conditions (v)–(vi).
- `spectralRadius_lt_one_of_ker_hermitianPart_subset_ker`,
  `spectralRadius_lt_one_of_eigenvectors_subset_ker_union`,
  `spectralRadius_lt_one_of_posDef_or_posSemidef_or_skew_or_ker_union`,
  `charpoly_ppsIterMatrix_swap`, `spectrum_ppsIterMatrix_swap`, `spectralRadius_ppsIterMatrix_swap`,
  `exists_isUnit_conj_swap_tilde`, `rem39_similarity_counterexample`: Theorem 3.3, Corollary 3.3,
  Remark 3.2, Comments (1)–(3), and conditions (i)–(iv).
- `saddlePoint_eqqA_convergent`, `saddlePoint_eqqB_convergent`, `saddlePoint_eqqA_not_rem39_iv`,
  `nonconvergentPsd_props`, `dampedPpsM`, `dampedPpsIterMatrix`, `dampedPpsStep`,
  `spectralRadius_dampedPpsIterMatrix_lt_one`, `forall_tendsto_dampedPpsStep`: Equations
  (20)–(22), non-convergent PSD witness, and damped iteration (23).

## Source correspondence

- `NMTA0134.tex` (`arXiv:2503.02361v2`): Section 2 (i)–(vi) and Section 3 (Theorem 3.2,
  Corollaries 3.1–3.3, Theorem 3.3, Remark 3.2, Equations (20)–(23)).
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2503_02361

section TheoremConvPPS

variable {ι : Type*} [Fintype ι]

private lemma eigenvectors_nonempty [Nonempty ι] (T : Matrix ι ι ℂ) : T.eigenvectors.Nonempty := by
  classical
  have hdeg : T.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic T).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
  obtain ⟨x, hx, hTx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ)
  exact ⟨x, Matrix.mem_eigenvectors.mpr ⟨hx, μ, hTx⟩⟩

private lemma smul_mem_eigenvectors {T : Matrix ι ι ℂ} {x : ι → ℂ} (hx : x ∈ T.eigenvectors)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ T.eigenvectors := by
  obtain ⟨hx0, μ, hTx⟩ := Matrix.mem_eigenvectors.mp hx
  exact Matrix.mem_eigenvectors.mpr
    ⟨smul_ne_zero hc hx0, μ, by rw [Matrix.mulVec_smul, hTx, smul_comm]⟩

variable [DecidableEq ι]

/-- First normalized quadratic form `r₁(x)`:
`Re (x^* (I + Ãᴴ Ã + P̃₁ P̃₂ + P̃₂ᴴ P̃₁ᴴ + P̃₂ᴴ P̃₁ᴴ P̃₁ P̃₂) x)`. -/
noncomputable def ppsR1 (Sigma A P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (1 + (tildeMat Sigma A)ᴴ * tildeMat Sigma A +
    tildeMat Sigma P₁ * tildeMat Sigma P₂ + (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ +
    (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ * tildeMat Sigma P₁ * tildeMat Sigma P₂) *ᵥ x).re

/-- Second normalized quadratic form `r₂(x)`:
`Re (x^* (Ã + Ãᴴ + Ãᴴ P̃₁ P̃₂ + P̃₂ᴴ P̃₁ᴴ Ã) x)`. -/
noncomputable def ppsR2 (Sigma A P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (star x ⬝ᵥ (tildeMat Sigma A + (tildeMat Sigma A)ᴴ +
    (tildeMat Sigma A)ᴴ * tildeMat Sigma P₁ * tildeMat Sigma P₂ +
    (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ * tildeMat Sigma A) *ᵥ x).re

/-- Definitional formula for `ppsR1`. -/
theorem ppsR1_def (Sigma A P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) :
    ppsR1 Sigma A P₁ P₂ x = (star x ⬝ᵥ (1 + (tildeMat Sigma A)ᴴ * tildeMat Sigma A +
      tildeMat Sigma P₁ * tildeMat Sigma P₂ + (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ +
      (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ *
        tildeMat Sigma P₁ * tildeMat Sigma P₂) *ᵥ x).re := by rfl

/-- Definitional formula for `ppsR2`. -/
theorem ppsR2_def (Sigma A P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) :
    ppsR2 Sigma A P₁ P₂ x = (star x ⬝ᵥ (tildeMat Sigma A + (tildeMat Sigma A)ᴴ +
      (tildeMat Sigma A)ᴴ * tildeMat Sigma P₁ * tildeMat Sigma P₂ +
      (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ * tildeMat Sigma A) *ᵥ x).re := by rfl

private lemma tildePlus_eq_add_prod {Sigma A P₁ P₂ : Matrix ι ι ℂ} (hA : P₁ + P₂ = A) :
    tildePlus Sigma P₁ P₂ = 1 + tildeMat Sigma A + tildeMat Sigma P₁ * tildeMat Sigma P₂ := by
  have hAt : tildeMat Sigma P₁ + tildeMat Sigma P₂ = tildeMat Sigma A := by
    rw [← tildeMat_add, hA]
  simp only [tildePlus_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, ← hAt]
  abel

private lemma tildeMinus_eq_sub_prod {Sigma A P₁ P₂ : Matrix ι ι ℂ} (hA : P₁ + P₂ = A) :
    tildeMinus Sigma P₁ P₂ = 1 - tildeMat Sigma A + tildeMat Sigma P₁ * tildeMat Sigma P₂ := by
  have hAt : tildeMat Sigma P₁ + tildeMat Sigma P₂ = tildeMat Sigma A := by
    rw [← tildeMat_add, hA]
  simp only [tildeMinus_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← hAt]
  abel

/-- `‖tildeMinus *ᵥ x‖² = r₁(x) - r₂(x)`. -/
theorem norm_sq_tildeMinus_mulVec {Sigma A P₁ P₂ : Matrix ι ι ℂ} (hA : P₁ + P₂ = A)
    (x : ι → ℂ) :
    ‖WithLp.toLp 2 (tildeMinus Sigma P₁ P₂ *ᵥ x)‖ ^ 2 =
      ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x := by
  let At := tildeMat Sigma A; let P₁t := tildeMat Sigma P₁; let P₂t := tildeMat Sigma P₂
  have hid : (1 - At + P₁t * P₂t)ᴴ * (1 - At + P₁t * P₂t) =
      (1 + Atᴴ * At + P₁t * P₂t + P₂tᴴ * P₁tᴴ + P₂tᴴ * P₁tᴴ * P₁t * P₂t) -
        (At + Atᴴ + Atᴴ * P₁t * P₂t + P₂tᴴ * P₁tᴴ * At) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  rw [norm_sq_toLp_eq_re_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, tildeMinus_eq_sub_prod hA]
  change (star x ⬝ᵥ ((1 - At + P₁t * P₂t)ᴴ * (1 - At + P₁t * P₂t)) *ᵥ x).re = _
  rw [hid, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; rfl

/-- `‖tildePlus *ᵥ x‖² = r₁(x) + r₂(x)`. -/
theorem norm_sq_tildePlus_mulVec {Sigma A P₁ P₂ : Matrix ι ι ℂ} (hA : P₁ + P₂ = A)
    (x : ι → ℂ) :
    ‖WithLp.toLp 2 (tildePlus Sigma P₁ P₂ *ᵥ x)‖ ^ 2 =
      ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x := by
  let At := tildeMat Sigma A; let P₁t := tildeMat Sigma P₁; let P₂t := tildeMat Sigma P₂
  have hid : (1 + At + P₁t * P₂t)ᴴ * (1 + At + P₁t * P₂t) =
      (1 + Atᴴ * At + P₁t * P₂t + P₂tᴴ * P₁tᴴ + P₂tᴴ * P₁tᴴ * P₁t * P₂t) +
        (At + Atᴴ + Atᴴ * P₁t * P₂t + P₂tᴴ * P₁tᴴ * At) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  rw [norm_sq_toLp_eq_re_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, tildePlus_eq_add_prod hA]
  change (star x ⬝ᵥ ((1 + At + P₁t * P₂t)ᴴ * (1 + At + P₁t * P₂t)) *ᵥ x).re = _
  rw [hid, Matrix.add_mulVec, dotProduct_add, Complex.add_re]; rfl

/-- For every eigenpair `(μ, x)` of `tildePlus⁻¹ * tildeMinus`, we have `0 ≤ r₂(x) ≤ r₁(x)`,
`0 < r₁(x)`, and `‖μ‖ = √((r₁(x) - r₂(x)) / (r₁(x) + r₂(x)))`. -/
theorem ppsR_bounds_of_eigenvector {Sigma A P₁ P₂ : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂)
    (hSigma : Sigma.PosDef) {x : ι → ℂ} {μ : ℂ} (hx : x ≠ 0)
    (hTx : ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x) :
    0 ≤ ppsR2 Sigma A P₁ P₂ x ∧ ppsR2 Sigma A P₁ P₂ x ≤ ppsR1 Sigma A P₁ P₂ x ∧
      0 < ppsR1 Sigma A P₁ P₂ x ∧
      ‖μ‖ = Real.sqrt ((ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x) /
        (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x)) := by
  have hU_plus := isUnit_tildePlus hSigma h.isAccretive_left h.isAccretive_right
  have heq_mul : tildeMinus Sigma P₁ P₂ *ᵥ x = μ • (tildePlus Sigma P₁ P₂ *ᵥ x) := by
    have h0 := congrArg (tildePlus Sigma P₁ P₂ *ᵥ ·) hTx
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((tildePlus Sigma P₁ P₂).isUnit_iff_isUnit_det.mp hU_plus), Matrix.one_mul,
      Matrix.mulVec_smul] at h0
  have hplus_ne : tildePlus Sigma P₁ P₂ *ᵥ x ≠ 0 := fun h0 ↦
    hx (Matrix.mulVec_injective_of_isUnit hU_plus (h0.trans (Matrix.mulVec_zero _).symm))
  have hplus_pos : 0 < ‖WithLp.toLp 2 (tildePlus Sigma P₁ P₂ *ᵥ x)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hplus_ne ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
  have hnorm_sq : ‖WithLp.toLp 2 (tildeMinus Sigma P₁ P₂ *ᵥ x)‖ ^ 2 =
      ‖μ‖ ^ 2 * ‖WithLp.toLp 2 (tildePlus Sigma P₁ P₂ *ᵥ x)‖ ^ 2 := by
    rw [heq_mul, show WithLp.toLp 2 (μ • (tildePlus Sigma P₁ P₂ *ᵥ x)) =
      μ • WithLp.toLp 2 (tildePlus Sigma P₁ P₂ *ᵥ x) by rfl, norm_smul, mul_pow]
  have hdiv : ‖μ‖ ^ 2 = (ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x) /
      (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x) := by
    rw [← norm_sq_tildeMinus_mulVec h.eq_add.symm x, ← norm_sq_tildePlus_mulVec h.eq_add.symm x,
      hnorm_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hplus_pos.ne')]
  have hm1_le : ‖μ‖ ≤ 1 :=
    (norm_eigenvalue_le_ppsM1_of_eigenvector hSigma h.isAccretive_left h.isAccretive_right
      hx hTx).trans (ppsM1_le_one hSigma h.isAccretive_left h.isAccretive_right x)
  have hμ_sq_le : ‖μ‖ ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hm1_le
  have hsub_nonneg : 0 ≤ ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x := by
    rw [← norm_sq_tildeMinus_mulVec h.eq_add.symm x]; exact sq_nonneg _
  have hadd_pos : 0 < ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x := by
    rw [← norm_sq_tildePlus_mulVec h.eq_add.symm x]; exact sq_pos_of_pos hplus_pos
  have hr2_nonneg : 0 ≤ ppsR2 Sigma A P₁ P₂ x := by
    linarith [(div_le_one hadd_pos).mp (hdiv ▸ hμ_sq_le)]
  exact ⟨hr2_nonneg, by linarith, by linarith, by rw [← hdiv, Real.sqrt_sq (norm_nonneg _)]⟩

/-- **Spectral radius formula in terms of `r₁, r₂`**: on a nonempty index type,
`spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂)` equals the supremum of
`√((r₁(x) - r₂(x)) / (r₁(x) + r₂(x)))` over `x ∈ (tildePlus⁻¹ * tildeMinus).eigenvectors`. -/
theorem spectralRadius_ppsIterMatrix_eq_sSup_ppsR [Nonempty ι] {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
      ENNReal.ofReal (sSup {r : ℝ | ∃ x ∈ T.eigenvectors,
        r = Real.sqrt ((ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x) /
          (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x))}) := by
  intro T
  let S : Set ℝ := {r : ℝ | ∃ x ∈ T.eigenvectors,
    r = Real.sqrt ((ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x) /
      (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x))}
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty T
  obtain ⟨hx₀0, μ₀_wit, hTx₀⟩ := Matrix.mem_eigenvectors.mp hx₀
  have hne : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hbdd : BddAbove S := ⟨1, by
    rintro _ ⟨x, hx_eig, rfl⟩; obtain ⟨hx0, μ, hTx⟩ := Matrix.mem_eigenvectors.mp hx_eig
    rw [← (ppsR_bounds_of_eigenvector h hSigma hx0 hTx).2.2.2]
    exact (norm_eigenvalue_le_ppsM1_of_eigenvector hSigma h.isAccretive_left h.isAccretive_right
      hx0 hTx).trans (ppsM1_le_one hSigma h.isAccretive_left h.isAccretive_right x)⟩
  rw [spectralRadius_eq_of_unital, spectrum_ppsIterMatrix_eq_spectrum_tilde hSigma
    h.isAccretive_left h.isAccretive_right]
  have hspec_ne : (spectrum ℂ T).Nonempty :=
    ⟨μ₀_wit, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x₀, hx₀0, hTx₀⟩⟩
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
  · obtain ⟨x, hx, hTx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hle : ‖μ‖ ≤ sSup S := by
      rw [(ppsR_bounds_of_eigenvector h hSigma hx hTx).2.2.2]
      exact le_csSup hbdd ⟨x, Matrix.mem_eigenvectors.mpr ⟨hx, μ, hTx⟩, rfl⟩
    exact (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hle)
  · obtain ⟨μ₀, -, hμ₀⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
    rw [← spectralRadius_eq_of_unital, ← hμ₀]
    have hsup_le : sSup S ≤ ‖μ₀‖ := csSup_le hne fun r ⟨x, hx_eig, hr⟩ ↦ by
      obtain ⟨hx0, μ, hTx⟩ := Matrix.mem_eigenvectors.mp hx_eig
      subst hr; rw [← (ppsR_bounds_of_eigenvector h hSigma hx0 hTx).2.2.2]
      have hle_spec : (‖μ‖₊ : ℝ≥0∞) ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
        rw [hμ₀, spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun ν (_ : ν ∈ spectrum ℂ T) ↦ (‖ν‖₊ : ℝ≥0∞)) μ
          (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx0, hTx⟩)
      exact_mod_cast hle_spec
    exact (ENNReal.ofReal_le_ofReal hsup_le).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ₀))

/-- **Equivalent `1 - min` spectral radius formula (`NMTA0134.tex`, Theorem 3.2)**: on a nonempty
index type, the minimum of `2 r₂(x) / (r₁(x) + r₂(x))` over `x ∈ T.eigenvectors` is attained and
`ρ(Γ_PPS) = √(1 - min_{x ∈ ev(P̃₊⁻¹ P̃₋)} (2 r₂(x) / (r₁(x) + r₂(x))))`. -/
theorem spectralRadius_ppsIterMatrix_eq_sqrt_one_sub_sInf_ppsR [Nonempty ι]
    {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    let Q : Set ℝ := {q : ℝ | ∃ x ∈ T.eigenvectors,
      q = 2 * ppsR2 Sigma A P₁ P₂ x / (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x)}
    (∃ q₀, IsLeast Q q₀) ∧
      spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) = ENNReal.ofReal (Real.sqrt (1 - sInf Q)) := by
  intro T Q
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty T
  obtain ⟨hx₀0, μ_wit, hTx₀⟩ := Matrix.mem_eigenvectors.mp hx₀
  have hspec_ne : (spectrum ℂ T).Nonempty :=
    ⟨μ_wit, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x₀, hx₀0, hTx₀⟩⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
  obtain ⟨x_star, hx_star, hTx_star⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ₀_mem
  let q_star : ℝ :=
    2 * ppsR2 Sigma A P₁ P₂ x_star / (ppsR1 Sigma A P₁ P₂ x_star + ppsR2 Sigma A P₁ P₂ x_star)
  have hb_star := ppsR_bounds_of_eigenvector h hSigma hx_star hTx_star
  have h1_sub_eq (x : ι → ℂ) (hd : 0 < ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x) :
      1 - 2 * ppsR2 Sigma A P₁ P₂ x / (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x) =
        (ppsR1 Sigma A P₁ P₂ x - ppsR2 Sigma A P₁ P₂ x) /
          (ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x) := by field_simp [hd.ne']; ring
  have hleast : IsLeast Q q_star := by
    refine ⟨⟨x_star, Matrix.mem_eigenvectors.mpr ⟨hx_star, μ₀, hTx_star⟩, rfl⟩, ?_⟩
    rintro q ⟨x, hx_eig, rfl⟩
    obtain ⟨hx0, μ, hTx⟩ := Matrix.mem_eigenvectors.mp hx_eig
    have hb := ppsR_bounds_of_eigenvector h hSigma hx0 hTx
    have hle_spec : (‖μ‖₊ : ℝ≥0∞) ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
      rw [hμ₀, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun ν (_ : ν ∈ spectrum ℂ T) ↦ (‖ν‖₊ : ℝ≥0∞)) μ
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx0, hTx⟩)
    have hsq_le : ‖μ‖ ^ 2 ≤ ‖μ₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg μ) (by exact_mod_cast hle_spec) 2
    rw [hb.2.2.2, hb_star.2.2.2,
      Real.sq_sqrt (div_nonneg (by linarith [hb.2.1]) (by linarith [hb.2.2.1])),
      Real.sq_sqrt (div_nonneg (by linarith [hb_star.2.1]) (by linarith [hb_star.2.2.1])),
      ← h1_sub_eq x (by linarith [hb.2.2.1]),
      ← h1_sub_eq x_star (by linarith [hb_star.2.2.1])] at hsq_le
    linarith
  refine ⟨⟨q_star, hleast⟩, ?_⟩
  rw [spectralRadius_ppsIterMatrix_eq_tilde hSigma h.isAccretive_left h.isAccretive_right, ← hμ₀,
    hleast.csInf_eq, show 1 - q_star = _ from h1_sub_eq x_star (by linarith [hb_star.2.2.1]),
    ← hb_star.2.2.2, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ₀)]; rfl

/-- **If-and-only-if convergence criterion**: `ρ(Γ_PPS) < 1` iff `r₂(x) ≠ 0` for every eigenvector
`x ∈ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂).eigenvectors`. -/
theorem spectralRadius_ppsIterMatrix_lt_one_iff_forall_ppsR2_ne_zero {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 ↔
      ∀ x ∈ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂).eigenvectors,
        ppsR2 Sigma A P₁ P₂ x ≠ 0 := by
  let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
  rw [Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  have hspec_eq := spectrum_ppsIterMatrix_eq_spectrum_tilde hSigma h.isAccretive_left
    h.isAccretive_right
  refine ⟨fun hlt x hx_eig hr2 ↦ ?_, fun hne μ v hv0 hGv ↦ ?_⟩
  · obtain ⟨hx0, μ, hTx⟩ := Matrix.mem_eigenvectors.mp hx_eig
    obtain ⟨v, hv0, hGv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      (hspec_eq ▸ Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx0, hTx⟩)
    have hbounds := ppsR_bounds_of_eigenvector h hSigma hx0 hTx
    have hnorm1 : ‖μ‖ = 1 := by
      rw [hbounds.2.2.2, hr2, sub_zero, add_zero, div_self hbounds.2.2.1.ne', Real.sqrt_one]
    linarith [hlt μ v hv0 hGv]
  · obtain ⟨x, hx0, hTx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      (hspec_eq.symm ▸ Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hGv⟩)
    have hbounds := ppsR_bounds_of_eigenvector h hSigma hx0 hTx
    have hr2_pos : 0 < ppsR2 Sigma A P₁ P₂ x :=
      lt_of_le_of_ne hbounds.1 (Ne.symm (hne x (Matrix.mem_eigenvectors.mpr ⟨hx0, μ, hTx⟩)))
    rw [hbounds.2.2.2]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa [one_pow] using
      (div_lt_one (by linarith [hbounds.2.2.1])).mpr (by linarith : ppsR1 Sigma A P₁ P₂ x -
        ppsR2 Sigma A P₁ P₂ x < ppsR1 Sigma A P₁ P₂ x + ppsR2 Sigma A P₁ P₂ x))

/-- Normalized matrix `K := Ã + P̃₂ᴴ P̃₁ᴴ Ã` governing the quadratic form `r₂`. -/
noncomputable def ppsK (Sigma A P₁ P₂ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  tildeMat Sigma A + (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ * tildeMat Sigma A

/-- Definitional formula for `ppsK`. -/
theorem ppsK_def (Sigma A P₁ P₂ : Matrix ι ι ℂ) :
    ppsK Sigma A P₁ P₂ =
      tildeMat Sigma A + (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ * tildeMat Sigma A := by rfl

/-- Normalization identity `tildeMat Sigma (A + P₂ᴴ Sigma⁻¹ P₁ᴴ Sigma⁻¹ A) = ppsK Sigma A P₁ P₂`. -/
theorem tildeMat_K_unnormalized {Sigma A P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef) :
    tildeMat Sigma (A + P₂ᴴ * Sigma⁻¹ * P₁ᴴ * Sigma⁻¹ * A) = ppsK Sigma A P₁ P₂ := by
  rw [tildeMat_add, ppsK_def, tildeMat_conjTranspose, tildeMat_conjTranspose,
    tildeMat_mul hSigma, tildeMat_mul hSigma]

/-- Exact identity `ppsR2(x) = x^* (K + Kᴴ) x = 2 * Re (x^* K x)`. -/
theorem ppsR2_eq_dotProduct_ppsK_hermitianPart (Sigma A P₁ P₂ : Matrix ι ι ℂ) (x : ι → ℂ) :
    ppsR2 Sigma A P₁ P₂ x = (star x ⬝ᵥ (ppsK Sigma A P₁ P₂ + (ppsK Sigma A P₁ P₂)ᴴ) *ᵥ x).re := by
  have hsum : ppsK Sigma A P₁ P₂ + (ppsK Sigma A P₁ P₂)ᴴ = tildeMat Sigma A + (tildeMat Sigma A)ᴴ +
      (tildeMat Sigma A)ᴴ * tildeMat Sigma P₁ * tildeMat Sigma P₂ +
      (tildeMat Sigma P₂)ᴴ * (tildeMat Sigma P₁)ᴴ * tildeMat Sigma A := by
    simp only [ppsK_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]; abel
  rw [ppsR2_def, hsum]

/-- Horn–Johnson Rayleigh lower bound: when `K` is PD (`(K + Kᴴ).PosDef`), `ppsR2` is bounded
below by `λ_min(K + Kᴴ) * ‖x‖²` with `0 < λ_min(K + Kᴴ)`. -/
theorem minEigenvalue_mul_sq_le_ppsR2_of_isStrictlyAccretive [Nonempty ι]
    {Sigma A P₁ P₂ : Matrix ι ι ℂ} (hK : (ppsK Sigma A P₁ P₂).IsStrictlyAccretive) :
    let H := ppsK Sigma A P₁ P₂ + (ppsK Sigma A P₁ P₂)ᴴ
    have hH : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
    let lamMin := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    0 < lamMin ∧ ∀ x : ι → ℂ, lamMin * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ppsR2 Sigma A P₁ P₂ x := by
  intro H hH lamMin
  have hpd : H.PosDef := Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hK
  have hlam_pos : 0 < lamMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by
    have hvec_ne : (hH.eigenvectorBasis i : EuclideanSpace ℂ ι).ofLp ≠ 0 :=
      fun h0 ↦ hH.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    exact hH.eigenvalues_eq i ▸ (Complex.pos_iff.mp (hpd.dotProduct_mulVec_pos hvec_ne)).1
  refine ⟨hlam_pos, fun x ↦ ?_⟩
  rw [ppsR2_eq_dotProduct_ppsK_hermitianPart]
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ); let y : ι → ℂ := Uᴴ *ᵥ x
  have hspec : H = U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hH.spectral_theorem
  have hy_norm : ‖WithLp.toLp 2 y‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hUh_mem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    exact congrArg (· ^ 2) (norm_toLp_mulVec_eq_of_mem_unitary hUh_mem x)
  have hquad : (star x ⬝ᵥ H *ᵥ x).re = ∑ i : ι, hH.eigenvalues i * Complex.normSq (y i) := by
    conv_lhs => rw [hspec]
    rw [show (U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ) *ᵥ x =
      U *ᵥ (Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *ᵥ y) by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, y],
      show star x ⬝ᵥ U *ᵥ (Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *ᵥ y) =
        star y ⬝ᵥ Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) *ᵥ y by
        conv_lhs => rw [← Matrix.conjTranspose_conjTranspose U, Matrix.dotProduct_mulVec,
          ← Matrix.star_mulVec]]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
      Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (starRingEnd ℂ) (y i) * ((hH.eigenvalues i : ℂ) * y i) =
      (hH.eigenvalues i : ℂ) * ((starRingEnd ℂ) (y i) * y i) by ring,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq]
  rw [hquad, show ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, Complex.normSq (y i) by
    rw [← hy_norm, norm_sq_toLp_eq_re_dotProduct,
      Matrix.star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re,
      Matrix.complexNormSq_def], Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i))
      (Complex.normSq_nonneg _)

/-- If `ppsK Sigma A P₁ P₂` is strictly accretive, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_isStrictlyAccretive_ppsK {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef)
    (hK : (ppsK Sigma A P₁ P₂).IsStrictlyAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  rw [spectralRadius_ppsIterMatrix_lt_one_iff_forall_ppsR2_ne_zero h hSigma]
  intro x hx_eig; obtain ⟨hx0, _, _⟩ := Matrix.mem_eigenvectors.mp hx_eig
  rw [ppsR2_eq_dotProduct_ppsK_hermitianPart]
  exact (Complex.pos_iff.mp ((Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp
    hK).dotProduct_mulVec_pos hx0)).1.ne'

/-- If `A + P₂ᴴ Sigma⁻¹ P₁ᴴ Sigma⁻¹ A` is strictly accretive, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_isStrictlyAccretive_K_unnormalized {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef)
    (hK : (A + P₂ᴴ * Sigma⁻¹ * P₁ᴴ * Sigma⁻¹ * A).IsStrictlyAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  refine spectralRadius_lt_one_of_isStrictlyAccretive_ppsK h hSigma ?_
  rw [← tildeMat_K_unnormalized hSigma]; exact (isStrictlyAccretive_tildeMat_iff hSigma _).mpr hK

/-- When `tildeMat Sigma P₁` and `tildeMat Sigma P₂` commute and `A` is PD, `ppsK` is PD. -/
theorem isStrictlyAccretive_ppsK_of_commute {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hcomm : Commute (tildeMat Sigma P₁) (tildeMat Sigma P₂)) :
    (ppsK Sigma A P₁ P₂).IsStrictlyAccretive := by
  let P₁t := tildeMat Sigma P₁; let P₂t := tildeMat Sigma P₂; let At := tildeMat Sigma A
  have hAt_pd : At.IsStrictlyAccretive := (isStrictlyAccretive_tildeMat_iff hSigma A).mpr hA
  have hP₁t_psd : (P₁t + P₁tᴴ).PosSemidef := Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp
    ((isAccretive_tildeMat_iff hSigma P₁).mpr h.isAccretive_left)
  have hP₂t_psd : (P₂t + P₂tᴴ).PosSemidef := Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp
    ((isAccretive_tildeMat_iff hSigma P₂).mpr h.isAccretive_right)
  have hAt_eq : P₁t + P₂t = At := by rw [← tildeMat_add, h.eq_add.symm]
  have hsum : ppsK Sigma A P₁ P₂ + (ppsK Sigma A P₁ P₂)ᴴ =
      (At + Atᴴ) + (P₂tᴴ * (P₁t + P₁tᴴ) * P₂t + P₁tᴴ * (P₂t + P₂tᴴ) * P₁t) := by
    have hcH : P₁tᴴ * P₂tᴴ = P₂tᴴ * P₁tᴴ := by
      simpa only [Matrix.conjTranspose_mul] using (congrArg Matrix.conjTranspose hcomm.eq).symm
    calc ppsK Sigma A P₁ P₂ + (ppsK Sigma A P₁ P₂)ᴴ
        = At + Atᴴ + (P₁t + P₂t)ᴴ * (P₁t * P₂t) + P₂tᴴ * P₁tᴴ * (P₁t + P₂t) := by
          simp only [ppsK_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hAt_eq]; abel
      _ = At + Atᴴ + (P₂tᴴ * P₁t * P₂t + P₁tᴴ * P₂t * P₁t) +
            (P₂tᴴ * P₁tᴴ * P₂t + P₁tᴴ * P₂tᴴ * P₁t) := by
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
            show P₁tᴴ * (P₁t * P₂t) = P₁tᴴ * P₂t * P₁t by rw [hcomm.eq, Matrix.mul_assoc], ← hcH]
          simp only [Matrix.mul_assoc]; abel
      _ = (At + Atᴴ) + (P₂tᴴ * (P₁t + P₁tᴴ) * P₂t + P₁tᴴ * (P₂t + P₂tᴴ) * P₁t) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hsum]
  exact (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hAt_pd).add_posSemidef
    ((hP₁t_psd.conjTranspose_mul_mul_same P₂t).add (hP₂t_psd.conjTranspose_mul_mul_same P₁t))

/-- When `A` is PD and `P̃₁` commutes with `P̃₂`, `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_commute {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hcomm : Commute (tildeMat Sigma P₁) (tildeMat Sigma P₂)) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 :=
  spectralRadius_lt_one_of_isStrictlyAccretive_ppsK h hSigma
    (isStrictlyAccretive_ppsK_of_commute h hSigma hA hcomm)

/-- When `A` is strictly accretive and `P₁ * Sigma⁻¹ * P₂ = P₂ * Sigma⁻¹ * P₁`,
`ρ(Γ_PPS) < 1` (covering `Sigma = α • 1` when `P₁` commutes with `P₂`). -/
theorem spectralRadius_lt_one_of_commute_inv {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hcomm : P₁ * Sigma⁻¹ * P₂ = P₂ * Sigma⁻¹ * P₁) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  refine spectralRadius_lt_one_of_commute h hSigma hA ?_
  change tildeMat Sigma P₁ * tildeMat Sigma P₂ = tildeMat Sigma P₂ * tildeMat Sigma P₁
  rw [tildeMat_mul hSigma, tildeMat_mul hSigma, hcomm]

/-- When `A` is strictly accretive and `P̃₁ P̃₂ x = P̃₂ P̃₁ x` on an eigenvector `x` of
`P̃₊⁻¹ P̃₋`, `‖μ‖ ≤ min (m₁ x) (m₂ x) < 1`. -/
theorem norm_eigenvalue_le_min_ppsM1_ppsM2_of_commute_on_eigenvector
    {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef)
    (hA : A.IsStrictlyAccretive) {x : ι → ℂ} {μ : ℂ} (hx : x ≠ 0)
    (hTx : ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *ᵥ x = μ • x)
    (hcommx : (tildeMat Sigma P₁ * tildeMat Sigma P₂) *ᵥ x =
      (tildeMat Sigma P₂ * tildeMat Sigma P₁) *ᵥ x) :
    ‖μ‖ ≤ min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ x) ∧
      min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ x) < 1 := by
  let P₁t := tildeMat Sigma P₁; let P₂t := tildeMat Sigma P₂
  have hU₁ := isUnit_one_add_tildeMat hSigma h.isAccretive_left
  have hU₂ := isUnit_one_add_tildeMat hSigma h.isAccretive_right
  have hdet₂ := (1 + P₂t).isUnit_iff_isUnit_det.mp hU₂
  have hdet_plus := (tildePlus Sigma P₁ P₂).isUnit_iff_isUnit_det.mp
    (isUnit_tildePlus hSigma h.isAccretive_left h.isAccretive_right)
  have hm1 := norm_eigenvalue_le_ppsM1_of_eigenvector hSigma h.isAccretive_left
    h.isAccretive_right hx hTx
  have hcomm_sub : ((1 - P₁t) * (1 - P₂t)) *ᵥ x = ((1 - P₂t) * (1 - P₁t)) *ᵥ x := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    change x - P₁t *ᵥ x - (P₂t *ᵥ x - (P₁t * P₂t) *ᵥ x) =
      x - P₂t *ᵥ x - (P₁t *ᵥ x - (P₂t * P₁t) *ᵥ x); rw [hcommx]; abel
  have heq_mul : tildeMinus Sigma P₁ P₂ *ᵥ x = μ • (tildePlus Sigma P₁ P₂ *ᵥ x) := by
    have h0 := congrArg (tildePlus Sigma P₁ P₂ *ᵥ ·) hTx
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (tildePlus Sigma P₁ P₂) hdet_plus, Matrix.one_mul,
      Matrix.mulVec_smul] at h0
  have heq_swap : (1 + P₂t)⁻¹ *ᵥ ((1 - P₂t) *ᵥ ((1 - P₁t) *ᵥ x)) = μ • ((1 + P₁t) *ᵥ x) := by
    have h0 := congrArg ((1 + P₂t)⁻¹ *ᵥ ·) heq_mul
    rw [tildeMinus_def, tildePlus_def, Matrix.mulVec_smul] at h0
    have hcomm_add : ((1 + P₁t) * (1 + P₂t)) *ᵥ x = ((1 + P₂t) * (1 + P₁t)) *ᵥ x := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.add_mulVec, Matrix.one_mulVec]
      change x + P₁t *ᵥ x + (P₂t *ᵥ x + (P₁t * P₂t) *ᵥ x) =
        x + P₂t *ᵥ x + (P₁t *ᵥ x + (P₂t * P₁t) *ᵥ x); rw [hcommx]; abel
    change (1 + P₂t)⁻¹ *ᵥ (((1 - P₁t) * (1 - P₂t)) *ᵥ x) =
      μ • ((1 + P₂t)⁻¹ *ᵥ (((1 + P₁t) * (1 + P₂t)) *ᵥ x)) at h0
    rw [hcomm_sub, hcomm_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc (1 + P₂t)⁻¹ (1 + P₂t), Matrix.nonsing_inv_mul (1 + P₂t) hdet₂,
      Matrix.one_mul] at h0
    simpa only [← Matrix.mulVec_mulVec] using h0
  have hmul_le : ‖μ‖ * ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ x)‖ ≤
      ppsCayleyNorm P₂t * ‖WithLp.toLp 2 ((1 - P₁t) *ᵥ x)‖ := by
    have hnorm := norm_toLp_mulVec_le ((1 + P₂t)⁻¹ * (1 - P₂t)) ((1 - P₁t) *ᵥ x)
    rw [← Matrix.mulVec_mulVec, ← ppsCayleyNorm_def, heq_swap,
      show WithLp.toLp 2 (μ • ((1 + P₁t) *ᵥ x)) = μ • WithLp.toLp 2 ((1 + P₁t) *ᵥ x) by rfl,
      norm_smul] at hnorm
    exact hnorm
  have hden_ne : (1 + P₁t) *ᵥ x ≠ 0 := fun h0 ↦
    hx (Matrix.mulVec_injective_of_isUnit hU₁ (h0.trans (Matrix.mulVec_zero _).symm))
  have hden_pos : 0 < ‖WithLp.toLp 2 ((1 + P₁t) *ᵥ x)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hden_ne ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
  have hm2 : ‖μ‖ ≤ ppsM2 Sigma P₁ P₂ x := by
    rw [ppsM2_def, ppsFactorRatio_eq_norm_div, mul_div_assoc']
    exact (le_div_iff₀ hden_pos).mpr hmul_le
  have hAt_pos : 0 < (star x ⬝ᵥ tildeMat Sigma A *ᵥ x).re := by
    simpa [RCLike.re_to_complex] using Matrix.isStrictlyAccretive_iff_dotProduct.mp
      ((isStrictlyAccretive_tildeMat_iff hSigma A).mpr hA) x hx
  have hsplit_re : (star x ⬝ᵥ (P₁t + P₁tᴴ) *ᵥ x).re +
      (star x ⬝ᵥ (P₂t + P₂tᴴ) *ᵥ x).re = 2 * (star x ⬝ᵥ tildeMat Sigma A *ᵥ x).re := by
    rw [re_dotProduct_hermitianPart_eq, re_dotProduct_hermitianPart_eq, ← mul_add,
      ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, ← tildeMat_add, h.eq_add.symm]
  have hsum_pos : 0 < (star x ⬝ᵥ (P₁t + P₁tᴴ) *ᵥ x).re ∨
      0 < (star x ⬝ᵥ (P₂t + P₂tᴴ) *ᵥ x).re := by
    by_contra hboth; push Not at hboth; linarith [add_nonpos hboth.1 hboth.2]
  refine ⟨le_min hm1 hm2, ?_⟩
  rcases hsum_pos with hp₁ | hp₂
  · have hf₂_le := ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one _).mp
      ((isAccretive_tildeMat_iff hSigma P₂).mpr h.isAccretive_right)).2
    exact lt_of_le_of_lt (min_le_right _ _) (ppsM2_def Sigma P₁ P₂ x ▸
      (mul_le_of_le_one_left (ppsFactorRatio_nonneg _ _) hf₂_le).trans_lt
        (ppsFactorRatio_lt_one_of_re_pos hp₁))
  · have hf₁_le := ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one _).mp
      ((isAccretive_tildeMat_iff hSigma P₁).mpr h.isAccretive_left)).2
    exact lt_of_le_of_lt (min_le_left _ _) (ppsM1_def Sigma P₁ P₂ x ▸
      (mul_le_of_le_one_left (ppsFactorRatio_nonneg _ _) hf₁_le).trans_lt
        (ppsFactorRatio_lt_one_of_re_pos hp₂))

/-- On a nonempty index type, when `A` is strictly accretive and `P̃₁ P̃₂ x = P̃₂ P̃₁ x` on
every eigenvector `x ∈ ev(P̃₊⁻¹ P̃₋)`, `ρ(Γ_PPS) ≤ sup_{x ∈ ev} min {m₁(x), m₂(x)} < 1`. -/
theorem spectralRadius_lt_one_of_commute_on_eigenvectors [Nonempty ι]
    {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef)
    (hA : A.IsStrictlyAccretive)
    (hcomm : ∀ x ∈ ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂).eigenvectors,
      (tildeMat Sigma P₁ * tildeMat Sigma P₂) *ᵥ x =
        (tildeMat Sigma P₂ * tildeMat Sigma P₁) *ᵥ x) :
    let T := (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂
    let S : Set ℝ := {r | ∃ x ∈ T.eigenvectors,
      r = min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ x)}
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) ≤ ENNReal.ofReal (sSup S) ∧
      sSup S < 1 ∧ spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  intro T S
  obtain ⟨x₀, hx₀⟩ := eigenvectors_nonempty T
  obtain ⟨hx₀0, _, _⟩ := Matrix.mem_eigenvectors.mp hx₀
  have hne : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hbdd : BddAbove S := ⟨1, by
    rintro _ ⟨x, _, rfl⟩
    exact (min_le_left _ _).trans (ppsM1_le_one hSigma h.isAccretive_left h.isAccretive_right x)⟩
  have hspec_le : spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) ≤ ENNReal.ofReal (sSup S) := by
    rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
    intro μ hμ
    rw [spectrum_ppsIterMatrix_eq_spectrum_tilde hSigma h.isAccretive_left h.isAccretive_right,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨x, hx0, hTx⟩ := hμ
    have hx_mem : x ∈ T.eigenvectors := Matrix.mem_eigenvectors.mpr ⟨hx0, μ, hTx⟩
    have hbound := norm_eigenvalue_le_min_ppsM1_ppsM2_of_commute_on_eigenvector h hSigma hA hx0 hTx
      (hcomm x hx_mem)
    calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm
      _ ≤ ENNReal.ofReal (sSup S) :=
        ENNReal.ofReal_le_ofReal (hbound.1.trans (le_csSup hbdd ⟨x, hx_mem, rfl⟩))
  have hsup_lt : sSup S < 1 := by
    let unitEigs : Set (EuclideanSpace ℂ ι) := {v | ‖v‖ = 1 ∧ v.ofLp ∈ T.eigenvectors}
    have hunit_eq : unitEigs = (Metric.sphere (0 : EuclideanSpace ℂ ι) 1) ∩
        ⋃ μ ∈ spectrum ℂ T, {v | T *ᵥ v.ofLp = μ • v.ofLp} := by
      ext v; simp only [unitEigs, mem_sphere_zero_iff_norm, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, Matrix.mem_eigenvectors]
      refine ⟨fun ⟨hv1, hv0, μ, hTv⟩ ↦ ⟨hv1, μ,
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v.ofLp, hv0, hTv⟩, hTv⟩, ?_⟩
      rintro ⟨hv1, μ, _, hTv⟩
      refine ⟨hv1, fun h0 ↦ (zero_ne_one : (0 : ℝ) ≠ 1) ?_, μ, hTv⟩
      have hv0 : v = 0 := WithLp.ofLp_injective 2 h0; rw [← hv1, hv0, norm_zero]
    have hcompact : IsCompact unitEigs := by
      rw [hunit_eq]
      refine (isCompact_sphere 0 1).inter_right (T.finite_spectrum.isClosed_biUnion fun μ _ ↦ ?_)
      rw [show {v : EuclideanSpace ℂ ι | T *ᵥ v.ofLp = μ • v.ofLp} =
          {v : EuclideanSpace ℂ ι | (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T) v = μ • v} by
        ext v; exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩]
      exact isClosed_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T).continuous
        ((continuous_const : Continuous fun _ : EuclideanSpace ℂ ι ↦ μ).smul continuous_id)
    have hunit_ne : unitEigs.Nonempty := by
      let r0 : ℝ := ‖WithLp.toLp 2 x₀‖
      have hr0_pos : 0 < r0 :=
        norm_pos_iff.mpr fun h0 ↦ hx₀0 ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
      let c : ℂ := ((r0⁻¹ : ℝ) : ℂ)
      refine ⟨WithLp.toLp 2 (c • x₀), ?_, smul_mem_eigenvectors hx₀
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr0_pos.ne'))⟩
      change ‖c • WithLp.toLp 2 x₀‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr0_pos.le),
        inv_mul_cancel₀ hr0_pos.ne']
    let g : EuclideanSpace ℂ ι → ℝ := fun v ↦
      min (ppsM1 Sigma P₁ P₂ v.ofLp) (ppsM2 Sigma P₁ P₂ v.ofLp)
    have hcont_ratio (P : Matrix ι ι ℂ) (hP : P.IsAccretive) :
        ContinuousOn (fun v : EuclideanSpace ℂ ι ↦ ppsFactorRatio P v.ofLp)
          (Metric.sphere 0 1) := by
      refine ContinuousOn.congr (f := fun v : EuclideanSpace ℂ ι ↦
          ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P)) v‖ /
            ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 + P)) v‖) ?_
        (fun v _ ↦ by dsimp only; rw [ppsFactorRatio_eq_norm_div]; rfl)
      refine ContinuousOn.div
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P)).continuous.norm.continuousOn
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 + P)).continuous.norm.continuousOn
        fun v hv h0 ↦ ?_
      have hU := ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one P).mp hP).1
      have hzero : (1 + P) *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp h0)
      have hv0 : v = 0 := WithLp.ofLp_injective 2
        (Matrix.mulVec_injective_of_isUnit hU (hzero.trans (Matrix.mulVec_zero _).symm))
      exact (zero_ne_one : (0 : ℝ) ≠ 1) (by rw [← mem_sphere_zero_iff_norm.mp hv, hv0, norm_zero])
    have hg_cont : ContinuousOn g unitEigs := by
      have hsub : unitEigs ⊆ Metric.sphere 0 1 := fun v hv ↦ mem_sphere_zero_iff_norm.mpr hv.1
      simp only [g, ppsM1_def, ppsM2_def]
      exact ((continuousOn_const.mul (hcont_ratio (tildeMat Sigma P₂)
        ((isAccretive_tildeMat_iff hSigma P₂).mpr h.isAccretive_right))).mono hsub).inf
        ((continuousOn_const.mul (hcont_ratio (tildeMat Sigma P₁)
          ((isAccretive_tildeMat_iff hSigma P₁).mpr h.isAccretive_left))).mono hsub)
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := hcompact.exists_isMaxOn hunit_ne hg_cont
    have hlt_v₀ : g v₀ < 1 := by
      obtain ⟨hv₀0, μ₀, hTv₀⟩ := Matrix.mem_eigenvectors.mp hv₀_mem.2
      exact (norm_eigenvalue_le_min_ppsM1_ppsM2_of_commute_on_eigenvector h hSigma hA hv₀0 hTv₀
        (hcomm v₀.ofLp hv₀_mem.2)).2
    have hle_v₀ : sSup S ≤ g v₀ := by
      refine csSup_le hne ?_; rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx0, _, _⟩ := Matrix.mem_eigenvectors.mp hx
      let rx : ℝ := ‖WithLp.toLp 2 x‖
      have hrx_pos : 0 < rx :=
        norm_pos_iff.mpr fun h0 ↦ hx0 ((norm_toLp_eq_zero_iff _).mp (by simp [h0]))
      let c : ℂ := ((rx⁻¹ : ℝ) : ℂ)
      have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hrx_pos.ne')
      let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (c • x)
      have hv_mem : v ∈ unitEigs := ⟨by
        change ‖c • WithLp.toLp 2 x‖ = 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrx_pos.le),
          inv_mul_cancel₀ hrx_pos.ne'], smul_mem_eigenvectors hx hc_ne⟩
      have heq_g : min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ x) = g v := by
        change min (ppsM1 Sigma P₁ P₂ x) (ppsM2 Sigma P₁ P₂ x) =
          min (ppsM1 Sigma P₁ P₂ (c • x)) (ppsM2 Sigma P₁ P₂ (c • x))
        rw [ppsM1_smul _ _ _ hc_ne, ppsM2_smul _ _ _ hc_ne]
      exact heq_g ▸ hv₀_max hv_mem
    exact hle_v₀.trans_lt hlt_v₀
  exact ⟨hspec_le, hsup_lt, hspec_le.trans_lt (ENNReal.ofReal_lt_one.mpr hsup_lt)⟩

end TheoremConvPPS

section TheoremSomeconverAndRemark39

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectralRadius_lt_one_of_forall_spectrum_lt_one {M : Matrix ι ι ℂ}
    (hlt : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) : spectralRadius ℂ M < 1 := by
  rw [spectralRadius_eq_of_unital]
  have hfin : (spectrum ℂ M).Finite := M.finite_spectrum
  have hle : (⨆ μ ∈ spectrum ℂ M, (‖μ‖₊ : ℝ≥0∞)) ≤
      hfin.toFinset.sup (fun μ ↦ (‖μ‖₊ : ℝ≥0∞)) :=
    iSup₂_le fun μ hμ ↦ Finset.le_sup (f := fun μ ↦ (‖μ‖₊ : ℝ≥0∞)) (hfin.mem_toFinset.mpr hμ)
  refine hle.trans_lt ((Finset.sup_lt_iff zero_lt_one).mpr fun μ hμ ↦ ?_)
  exact_mod_cast hlt μ (hfin.mem_toFinset.mp hμ)

omit [DecidableEq ι] in
/-- Horn–Johnson Observation 7.1.6: for an HPSD matrix `H`, `(star x ⬝ᵥ H *ᵥ x).re = 0`
implies `H *ᵥ x = 0`. -/
theorem posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) {x : ι → ℂ} (hx : (star x ⬝ᵥ H *ᵥ x).re = 0) : H *ᵥ x = 0 := by
  let y : ι → ℂ := H *ᵥ x; let a : ℝ := (star y ⬝ᵥ H *ᵥ y).re; let b : ℝ := ‖WithLp.toLp 2 y‖ ^ 2
  have ha_nonneg : 0 ≤ a := by
    simpa [a, RCLike.re_to_complex] using (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg y)).1
  have hb_eq : b = (star y ⬝ᵥ y).re := norm_sq_toLp_eq_re_dotProduct y
  have hxy_re : (star x ⬝ᵥ H *ᵥ y).re = b := by
    conv_lhs => rw [← hH.isHermitian.eq]
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]; simp [y, hb_eq]
  have hyx_re : (star y ⬝ᵥ H *ᵥ x).re = b := by simpa [y] using hb_eq.symm
  have hquad (t : ℝ) : 0 ≤ 2 * t * b + t ^ 2 * a := by
    have h0 : 0 ≤ (star (x + (t : ℂ) • y) ⬝ᵥ H *ᵥ (x + (t : ℂ) • y)).re := by
      simpa [RCLike.re_to_complex] using
        (Complex.nonneg_iff.mp (hH.dotProduct_mulVec_nonneg (x + (t : ℂ) • y))).1
    rw [show star (x + (t : ℂ) • y) ⬝ᵥ H *ᵥ (x + (t : ℂ) • y) =
        star x ⬝ᵥ H *ᵥ x + (t : ℂ) * (star x ⬝ᵥ H *ᵥ y) +
          (t : ℂ) * (star y ⬝ᵥ H *ᵥ x) + ((t : ℂ) * (t : ℂ)) * (star y ⬝ᵥ H *ᵥ y) by
      simp only [Pi.star_def, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, star_add, star_smul,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; ring] at h0
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero] at h0
    rw [hx, hxy_re, hyx_re] at h0; linarith
  have hb0 : b = 0 := by
    let t : ℝ := -b / (a + 1); have hqt := hquad t; have ha1 : 0 < a + 1 := by linarith
    rw [show 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 by
      dsimp only [t]; field_simp [ha1.ne']; ring] at hqt
    have hnum_nonpos : -(b ^ 2 * (a + 2)) ≤ 0 := by nlinarith [sq_nonneg b]
    have hnum_nonneg : 0 ≤ -(b ^ 2 * (a + 2)) := nonneg_of_mul_nonneg_left hqt (by positivity)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : b ^ 2 * (a + 2) = 0)).resolve_right
      (by linarith : (0 : ℝ) < a + 2).ne')
  exact (norm_toLp_eq_zero_iff y).mp (sq_eq_zero_iff.mp hb0)

/-- If `A` is strictly accretive, `A = P₁ + P₂` is an accretive splitting, `Sigma` is HPD,
and `ev(Γ_PPS) ∩ nul(P₂ + P₂ᴴ) ⊆ nul(P₂)`, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_ker_hermitianPart_subset_ker {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hker : ∀ x ∈ (ppsIterMatrix Sigma P₁ P₂).eigenvectors,
      (P₂ + P₂ᴴ) *ᵥ x = 0 → P₂ *ᵥ x = 0) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  have hU_sqrt : IsUnit (CFC.sqrt Sigma) := hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma
  have hdet_sqrt := (CFC.sqrt Sigma).isUnit_iff_isUnit_det.mp hU_sqrt
  rw [spectralRadius_ppsIterMatrix_eq_tilde hSigma h.isAccretive_left h.isAccretive_right]
  refine spectralRadius_lt_one_of_forall_spectrum_lt_one fun μ hμ ↦ ?_
  obtain ⟨y, hy0, hTy⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let x : ι → ℂ := (CFC.sqrt Sigma)⁻¹ *ᵥ y
  have hx_eig : x ∈ (ppsIterMatrix Sigma P₁ P₂).eigenvectors := by
    have heq : CFC.sqrt Sigma *ᵥ x = y := by
      simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_sqrt, Matrix.one_mulVec]
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [← heq, h0, Matrix.mulVec_zero])
    exact Matrix.mem_eigenvectors.mpr ⟨hx0, μ,
      ((eigenvector_ppsIterMatrix_iff_tilde hSigma h.isAccretive_left
        h.isAccretive_right x μ).mpr ⟨by rwa [heq], by rwa [heq]⟩).2⟩
  let P₁t := tildeMat Sigma P₁; let P₂t := tildeMat Sigma P₂; let At := tildeMat Sigma A
  have hP₂t_psd : (P₂t + P₂tᴴ).PosSemidef := Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp
    ((isAccretive_tildeMat_iff hSigma P₂).mpr h.isAccretive_right)
  have h2_nonneg : 0 ≤ (star y ⬝ᵥ (P₂t + P₂tᴴ) *ᵥ y).re := by
    simpa [RCLike.re_to_complex] using
      (Complex.nonneg_iff.mp (hP₂t_psd.dotProduct_mulVec_nonneg y)).1
  rcases lt_or_eq_of_le h2_nonneg with hp₂ | hz₂
  · have hm1_le := norm_eigenvalue_le_ppsM1_of_eigenvector hSigma h.isAccretive_left
      h.isAccretive_right hy0 hTy
    have hf₁_le := ((isAccretive_iff_isUnit_and_ppsCayleyNorm_le_one _).mp
      ((isAccretive_tildeMat_iff hSigma P₁).mpr h.isAccretive_left)).2
    rw [ppsM1_def] at hm1_le
    exact hm1_le.trans_lt ((mul_le_of_le_one_left (ppsFactorRatio_nonneg _ _) hf₁_le).trans_lt
      (ppsFactorRatio_lt_one_of_re_pos hp₂))
  · have hP₂t_ker := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero hP₂t_psd hz₂.symm
    have hHerm_inv : ((CFC.sqrt Sigma)⁻¹).IsHermitian :=
      ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)).inv).isHermitian
    have hP₂_ker : (P₂ + P₂ᴴ) *ᵥ x = 0 := by
      have hsum : P₂t + P₂tᴴ = (CFC.sqrt Sigma)⁻¹ * ((P₂ + P₂ᴴ) * (CFC.sqrt Sigma)⁻¹) := by
        simp only [P₂t, tildeMat_def, Matrix.conjTranspose_mul, hHerm_inv.eq,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [hsum, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hP₂t_ker
      exact Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hU_sqrt)
        (hP₂t_ker.trans (Matrix.mulVec_zero _).symm)
    have hP₂ty0 : P₂t *ᵥ y = 0 := by
      simp only [P₂t, tildeMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      change (CFC.sqrt Sigma)⁻¹ *ᵥ (P₂ *ᵥ x) = 0
      rw [hker x hx_eig hP₂_ker, Matrix.mulVec_zero]
    have hr2_pos : 0 < ppsR2 Sigma A P₁ P₂ y := by
      rw [ppsR2_def]
      have h3 : (star y ⬝ᵥ (Atᴴ * P₁t * P₂t) *ᵥ y).re = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP₂ty0,
          Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
      have h4 : (star y ⬝ᵥ (P₂tᴴ * P₁tᴴ * At) *ᵥ y).re = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.star_mulVec, hP₂ty0, star_zero, zero_dotProduct, Complex.zero_re]
      have hadd_re := re_dotProduct_hermitianPart_eq At y
      have hAt_pos : 0 < (star y ⬝ᵥ At *ᵥ y).re := by
        have hpd := (isStrictlyAccretive_tildeMat_iff hSigma A).mpr hA
        simpa [RCLike.re_to_complex] using Matrix.isStrictlyAccretive_iff_dotProduct.mp hpd y hy0
      simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at hadd_re ⊢; linarith
    have hbounds := ppsR_bounds_of_eigenvector h hSigma hy0 hTy
    rw [hbounds.2.2.2]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa [one_pow] using
      (div_lt_one (by linarith [hbounds.2.2.1])).mpr (by linarith : ppsR1 Sigma A P₁ P₂ y -
        ppsR2 Sigma A P₁ P₂ y < ppsR1 Sigma A P₁ P₂ y + ppsR2 Sigma A P₁ P₂ y))

/-- If `A` is strictly accretive, `A = P₁ + P₂` is an accretive splitting, `Sigma` is HPD,
and `ev(Γ_PPS) ⊆ nul(P₂) ∪ nul(P₁ + P₁ᴴ)`, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_eigenvectors_subset_ker_union {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hker : ∀ x ∈ (ppsIterMatrix Sigma P₁ P₂).eigenvectors,
      P₂ *ᵥ x = 0 ∨ (P₁ + P₁ᴴ) *ᵥ x = 0) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  refine spectralRadius_lt_one_of_ker_hermitianPart_subset_ker h hSigma hA fun x hx h2 ↦ ?_
  rcases hker x hx with hp2 | hp1
  · exact hp2
  · exfalso
    have hsum : (A + Aᴴ) *ᵥ x = 0 := by
      rw [show A + Aᴴ = (P₁ + P₁ᴴ) + (P₂ + P₂ᴴ) by rw [h.eq_add, Matrix.conjTranspose_add]; abel,
        Matrix.add_mulVec, hp1, h2, zero_add]
    exact (Matrix.mem_eigenvectors.mp hx).1 (Matrix.mulVec_injective_of_isUnit
      (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hA).isUnit
      (hsum.trans (Matrix.mulVec_zero _).symm))

/-- If `A` is strictly accretive, `A = P₁ + P₂` is an accretive splitting, `Sigma` is HPD,
and either `P₂` is strictly accretive, `P₂` is HPSD, `P₁` is skew-Hermitian, or
`nul(P₂) ∪ nul(P₁ + P₁ᴴ) = ℂⁿ`, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_posDef_or_posSemidef_or_skew_or_ker_union
    {A P₁ P₂ Sigma : Matrix ι ι ℂ} (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef)
    (hA : A.IsStrictlyAccretive)
    (hcond : P₂.IsStrictlyAccretive ∨ P₂.PosSemidef ∨ P₁ᴴ = -P₁ ∨
      (∀ x : ι → ℂ, P₂ *ᵥ x = 0 ∨ (P₁ + P₁ᴴ) *ᵥ x = 0)) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  rcases hcond with hpd | hpsd | hskew | hunion
  · exact spectralRadius_lt_one_of_isStrictlyAccretive_right h hSigma hpd
  · refine spectralRadius_lt_one_of_ker_hermitianPart_subset_ker h hSigma hA fun x _ hx ↦ ?_
    have hre_sum : (star x ⬝ᵥ (P₂ + P₂ᴴ) *ᵥ x).re = 0 := by
      rw [hx, dotProduct_zero, Complex.zero_re]
    exact posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero hpsd
      (by linarith [re_dotProduct_hermitianPart_eq P₂ x])
  · exact spectralRadius_lt_one_of_eigenvectors_subset_ker_union h hSigma hA fun x _ ↦
      Or.inr (by simp [hskew])
  · exact spectralRadius_lt_one_of_eigenvectors_subset_ker_union h hSigma hA fun x _ ↦ hunion x

/-- Swapping `(P₁, P₂)` preserves the characteristic polynomial of `ppsIterMatrix`. -/
theorem charpoly_ppsIterMatrix_swap {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    (ppsIterMatrix Sigma P₁ P₂).charpoly = (ppsIterMatrix Sigma P₂ P₁).charpoly := by
  have hdet_sqrt :=
    (CFC.sqrt Sigma).isUnit_iff_isUnit_det.mp (hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma)
  have hchar (X Y : Matrix ι ι ℂ) (hX : X.IsAccretive) (hY : Y.IsAccretive) :
      (ppsIterMatrix Sigma X Y).charpoly =
        ((tildeMat Sigma X).accretiveCayley * (tildeMat Sigma Y).accretiveCayley).charpoly := by
    have hdetY := (Sigma + Y).isUnit_iff_isUnit_det.mp (isUnit_posDef_add_isAccretive hSigma hY)
    have hinvL : ((CFC.sqrt Sigma)⁻¹ * (Sigma + Y)) * ((Sigma + Y)⁻¹ * CFC.sqrt Sigma) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Sigma + Y) (Sigma + Y)⁻¹ (CFC.sqrt Sigma),
        Matrix.mul_nonsing_inv _ hdetY, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet_sqrt]
    rw [ppsIterMatrix_eq_conj_cayley hSigma hX hY, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hinvL, Matrix.one_mul]
  rw [hchar P₁ P₂ hP₁ hP₂, hchar P₂ P₁ hP₂ hP₁, Matrix.charpoly_mul_comm]

/-- Swapping `(P₁, P₂)` preserves `spectrum ℂ (ppsIterMatrix Sigma P₁ P₂)`. -/
theorem spectrum_ppsIterMatrix_swap {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    spectrum ℂ (ppsIterMatrix Sigma P₁ P₂) = spectrum ℂ (ppsIterMatrix Sigma P₂ P₁) := by
  have hsc (M : Matrix ι ι ℂ) (μ : ℂ) : (μ • (1 : Matrix ι ι ℂ) - M).det = M.charpoly.eval μ := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [spectrum_ppsIterMatrix_eq_spectrum_cayley hSigma hP₁ hP₂,
    spectrum_ppsIterMatrix_eq_spectrum_cayley hSigma hP₂ hP₁]
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, ne_eq, not_not, hsc, Matrix.charpoly_mul_comm]

/-- Swapping `(P₁, P₂)` preserves `spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂)`. -/
theorem spectralRadius_ppsIterMatrix_swap {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) =
      spectralRadius ℂ (ppsIterMatrix Sigma P₂ P₁) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    spectrum_ppsIterMatrix_swap hSigma hP₁ hP₂]

private lemma mul_units_conj_comp {R : Type*} [Monoid R] {u v c : Rˣ} {A B X Y : R}
    (hA : A = (u : R) * X * (↑u⁻¹ : R)) (hB : B = (v : R) * Y * (↑v⁻¹ : R))
    (hY : Y = (c : R) * X * (↑c⁻¹ : R)) :
    B = ↑(v * c * u⁻¹) * A * ↑(v * c * u⁻¹)⁻¹ := by
  rw [hB, hY, hA]
  simp only [Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, Units.inv_mul_cancel_left]

/-- If `1 - tildeMat Sigma P₁` or `1 - tildeMat Sigma P₂` is invertible, then
`(tildePlus Sigma P₂ P₁)⁻¹ * tildeMinus Sigma P₂ P₁` is unit-conjugate (similar) to
`(tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂`. -/
theorem exists_isUnit_conj_swap_tilde {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive)
    (hU : IsUnit (1 - tildeMat Sigma P₁) ∨ IsUnit (1 - tildeMat Sigma P₂)) :
    ∃ U : (Matrix ι ι ℂ)ˣ,
      (tildePlus Sigma P₂ P₁)⁻¹ * tildeMinus Sigma P₂ P₁ =
        (U : Matrix ι ι ℂ) * ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *
          (↑U⁻¹ : Matrix ι ι ℂ) := by
  let P₁t := tildeMat Sigma P₁; let P₂t := tildeMat Sigma P₂
  let C₁ := P₁t.accretiveCayley; let C₂ := P₂t.accretiveCayley
  have hU₁ : IsUnit (1 + P₁t) := isUnit_one_add_tildeMat hSigma hP₁
  have hU₂ : IsUnit (1 + P₂t) := isUnit_one_add_tildeMat hSigma hP₂
  let u₁ : (Matrix ι ι ℂ)ˣ := (Matrix.isUnit_nonsing_inv_iff.mpr hU₁).unit
  let u₂ : (Matrix ι ι ℂ)ˣ := (Matrix.isUnit_nonsing_inv_iff.mpr hU₂).unit
  have hconj (X Y : Matrix ι ι ℂ) (hY : Y.IsAccretive) :
      (tildePlus Sigma X Y)⁻¹ * tildeMinus Sigma X Y =
        (1 + tildeMat Sigma Y)⁻¹ *
          ((tildeMat Sigma X).accretiveCayley * (tildeMat Sigma Y).accretiveCayley) *
          (1 + tildeMat Sigma Y) := by
    have hdetY :=
      (1 + tildeMat Sigma Y).isUnit_iff_isUnit_det.mp (isUnit_one_add_tildeMat hSigma hY)
    have hid : 1 - tildeMat Sigma Y =
        ((1 - tildeMat Sigma Y) * (1 + tildeMat Sigma Y)⁻¹) * (1 + tildeMat Sigma Y) := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetY, Matrix.mul_one]
    rw [inv_tildePlus_eq, tildeMinus_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 + tildeMat Sigma X)⁻¹ (1 - tildeMat Sigma X) (1 - tildeMat Sigma Y),
      ← Matrix.one_sub_mul_inv_one_add (tildeMat Sigma X), ← Matrix.accretiveCayley_def]
    conv_lhs => rhs; rhs; rw [hid, ← Matrix.accretiveCayley_def]
  have hu₁_eq : (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂ =
      (u₂ : Matrix ι ι ℂ) * (C₁ * C₂) * (↑u₂⁻¹ : Matrix ι ι ℂ) := by
    rw [hconj P₁ P₂ hP₂]; congr 1
    rw [Matrix.coe_units_inv, show (u₂ : Matrix ι ι ℂ) = (1 + P₂t)⁻¹ from rfl,
      Matrix.nonsing_inv_nonsing_inv _ ((1 + P₂t).isUnit_iff_isUnit_det.mp hU₂)]
  have hu₂_eq : (tildePlus Sigma P₂ P₁)⁻¹ * tildeMinus Sigma P₂ P₁ =
      (u₁ : Matrix ι ι ℂ) * (C₂ * C₁) * (↑u₁⁻¹ : Matrix ι ι ℂ) := by
    rw [hconj P₂ P₁ hP₁]; congr 1
    rw [Matrix.coe_units_inv, show (u₁ : Matrix ι ι ℂ) = (1 + P₁t)⁻¹ from rfl,
      Matrix.nonsing_inv_nonsing_inv _ ((1 + P₁t).isUnit_iff_isUnit_det.mp hU₁)]
  rcases hU with hm₁ | hm₂
  · let c₁ : (Matrix ι ι ℂ)ˣ := (hm₁.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU₁)).unit
    have hC₁ : C₁ = (c₁ : Matrix ι ι ℂ) := Matrix.accretiveCayley_def P₁t
    refine ⟨u₁ * c₁⁻¹ * u₂⁻¹, mul_units_conj_comp hu₁_eq hu₂_eq ?_⟩
    simp only [inv_inv, ← hC₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑c₁⁻¹ : Matrix ι ι ℂ) C₁, show (↑c₁⁻¹ : Matrix ι ι ℂ) * C₁ = 1 by
      rw [hC₁]; simp, Matrix.one_mul]
  · let c₂ : (Matrix ι ι ℂ)ˣ := (hm₂.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU₂)).unit
    have hC₂ : C₂ = (c₂ : Matrix ι ι ℂ) := Matrix.accretiveCayley_def P₂t
    refine ⟨u₁ * c₂ * u₂⁻¹, mul_units_conj_comp hu₁_eq hu₂_eq ?_⟩
    rw [← hC₂, ← Matrix.mul_one (C₂ * C₁), ← show C₂ * (↑c₂⁻¹ : Matrix ι ι ℂ) = 1 by
      rw [hC₂]; simp]
    simp only [Matrix.mul_assoc]

/-- Counterexample showing that similarity under swapping `(P₁, P₂)` fails in general even
when `A = P₁ + P₂` and `P₁, P₂` are strictly accretive with `Sigma = 1`. -/
theorem rem39_similarity_counterexample :
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else 1)
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then 1 else 2) else 0
    let A : Matrix (Fin 2) (Fin 2) ℂ := P₁ + P₂
    let Sigma : Matrix (Fin 2) (Fin 2) ℂ := 1
    A.IsStrictlyAccretive ∧ P₁.IsStrictlyAccretive ∧ P₂.IsStrictlyAccretive ∧
      Sigma.PosDef ∧ IsPPSplitting A P₁ P₂ ∧
      (tildePlus Sigma P₂ P₁)⁻¹ * tildeMinus Sigma P₂ P₁ = 0 ∧
      (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂ ≠ 0 ∧
      ¬ ∃ U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
        (tildePlus Sigma P₂ P₁)⁻¹ * tildeMinus Sigma P₂ P₁ =
          (U : Matrix (Fin 2) (Fin 2) ℂ) * ((tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂) *
            (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro P₁ P₂ A Sigma
  have hP₁ : P₁.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose]
    have hH : (P₁ + P₁ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    have hre : (star x ⬝ᵥ (P₁ + P₁ᴴ) *ᵥ x).re =
        Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 0 - x 1) := by
      simp [P₁, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.conjTranspose_apply,
        Complex.normSq_apply]; ring
    have hpos : 0 < (star x ⬝ᵥ (P₁ + P₁ᴴ) *ᵥ x).re := by
      rw [hre]; by_contra hle; push Not at hle
      have h0 : Complex.normSq (x 0) = 0 := by
        linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1),
          Complex.normSq_nonneg (x 0 - x 1)]
      have h1 : Complex.normSq (x 1) = 0 := by
        linarith [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1),
          Complex.normSq_nonneg (x 0 - x 1)]
      exact hx (funext fun i ↦ by
        fin_cases i <;> [exact Complex.normSq_eq_zero.mp h0; exact Complex.normSq_eq_zero.mp h1])
    exact Complex.pos_iff.mpr ⟨hpos, congrArg Complex.im (dotProduct_hermitian_re_eq _ hH x)⟩
  have hP₂ : P₂.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose,
      show P₂ + P₂ᴴ = Matrix.diagonal ![(2 : ℂ), 4] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P₂, Matrix.conjTranspose_apply] <;> norm_num,
      Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hA : A.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose,
      show A + Aᴴ = (P₁ + P₁ᴴ) + (P₂ + P₂ᴴ) by
        rw [show A = P₁ + P₂ from rfl, Matrix.conjTranspose_add]; abel]
    exact (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hP₁).add
      (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hP₂)
  have hSigma : Sigma.PosDef := Matrix.PosDef.one
  have htm : tildeMat Sigma P₁ = P₁ ∧ tildeMat Sigma P₂ = P₂ := by
    rw [tildeMat_def, tildeMat_def]; simp [Sigma]
  have hzero : (tildePlus Sigma P₂ P₁)⁻¹ * tildeMinus Sigma P₂ P₁ = 0 := by
    rw [show tildeMinus Sigma P₂ P₁ = 0 by
      rw [tildeMinus_def, htm.1, htm.2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, P₂, Matrix.mul_apply], Matrix.mul_zero]
  have hne : (tildePlus Sigma P₁ P₂)⁻¹ * tildeMinus Sigma P₁ P₂ ≠ 0 := by
    intro h0
    have hm0 : tildeMinus Sigma P₁ P₂ = 0 := by
      have := congrArg (tildePlus Sigma P₁ P₂ * ·) h0
      rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
          ((tildePlus Sigma P₁ P₂).isUnit_iff_isUnit_det.mp
            (isUnit_tildePlus hSigma hP₁.isAccretive hP₂.isAccretive)),
        Matrix.one_mul, Matrix.mul_zero] at this
    have h01 := congr_fun (congr_fun hm0 0) 1
    simp [tildeMinus_def, htm.1, htm.2, P₁, P₂, Matrix.mul_apply] at h01; norm_num at h01
  refine ⟨hA, hP₁, hP₂, hSigma, isPPSplitting_iff.mpr ⟨rfl, hP₁.isAccretive, hP₂.isAccretive⟩,
    hzero, hne, ?_⟩
  rintro ⟨U, hconj⟩; rw [hzero] at hconj
  exact hne (by simpa [Matrix.mul_assoc] using congrArg (fun M ↦
    (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)) hconj.symm)

/-- If `A` is strictly accretive and `P₁` is HPSD, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_posSemidef_left {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hP₁ : P₁.PosSemidef) : spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 := by
  rw [spectralRadius_ppsIterMatrix_swap hSigma h.isAccretive_left h.isAccretive_right]
  exact spectralRadius_lt_one_of_posDef_or_posSemidef_or_skew_or_ker_union
    (isPPSplitting_iff.mpr ⟨h.eq_add.trans (add_comm _ _), h.isAccretive_right, h.isAccretive_left⟩)
    hSigma hA (Or.inr (Or.inl hP₁))

/-- If `A` is strictly accretive and `P₂` is HPSD, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_posSemidef_right {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hP₂ : P₂.PosSemidef) : spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 :=
  spectralRadius_lt_one_of_posDef_or_posSemidef_or_skew_or_ker_union h hSigma hA
    (Or.inr (Or.inl hP₂))

/-- If `A` is strictly accretive and `P₁` is skew-Hermitian, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_skewHermitian_left {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hP₁ : P₁ᴴ = -P₁) : spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 :=
  spectralRadius_lt_one_of_posDef_or_posSemidef_or_skew_or_ker_union h hSigma hA
    (Or.inr (Or.inr (Or.inl hP₁)))

/-- If `A` is strictly accretive and `nul(P₂) ∪ nul(P₁ + P₁ᴴ) = ℂⁿ`, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_ker_union_right {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) (hA : A.IsStrictlyAccretive)
    (hunion : ∀ x : ι → ℂ, P₂ *ᵥ x = 0 ∨ (P₁ + P₁ᴴ) *ᵥ x = 0) :
    spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 :=
  spectralRadius_lt_one_of_posDef_or_posSemidef_or_skew_or_ker_union h hSigma hA
    (Or.inr (Or.inr (Or.inr hunion)))

/-- If `A = P + S` is strictly accretive with `P` accretive and `S` skew-Hermitian, then
`ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_comment1 {A P S Sigma : Matrix ι ι ℂ}
    (hA : A.IsStrictlyAccretive) (heq : A = P + S) (hP : P.IsAccretive) (hS : Sᴴ = -S)
    (hSigma : Sigma.PosDef) : spectralRadius ℂ (ppsIterMatrix Sigma P S) < 1 := by
  rw [spectralRadius_ppsIterMatrix_swap hSigma hP (isAccretive_of_skewHermitian hS)]
  exact spectralRadius_lt_one_of_skewHermitian_left
    (isPPSplitting_iff.mpr ⟨heq.trans (add_comm _ _), isAccretive_of_skewHermitian hS, hP⟩)
    hSigma hA hS

/-- If `A = H + P` is strictly accretive with `H` HPSD and `P` accretive, then
`ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_comment2 {A H P Sigma : Matrix ι ι ℂ}
    (hA : A.IsStrictlyAccretive) (heq : A = H + P) (hH : H.PosSemidef) (hP : P.IsAccretive)
    (hSigma : Sigma.PosDef) : spectralRadius ℂ (ppsIterMatrix Sigma H P) < 1 :=
  spectralRadius_lt_one_of_posSemidef_left
    (isPPSplitting_iff.mpr ⟨heq, isAccretive_of_posSemidef hH, hP⟩) hSigma hA hH

/-- If `A = P₁ + P₂` with `P₁` strictly accretive and `P₂` accretive, then `ρ(Γ_PPS) < 1`. -/
theorem spectralRadius_lt_one_of_comment3 {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (heq : A = P₁ + P₂) (hP₁ : P₁.IsStrictlyAccretive) (hP₂ : P₂.IsAccretive)
    (hSigma : Sigma.PosDef) : spectralRadius ℂ (ppsIterMatrix Sigma P₁ P₂) < 1 :=
  spectralRadius_lt_one_of_isStrictlyAccretive_left
    (isPPSplitting_iff.mpr ⟨heq, hP₁.isAccretive, hP₂⟩) hSigma hP₁

end TheoremSomeconverAndRemark39

section SaddlePointCounterexampleAndDamped

private lemma fromBlocks_diag_quad {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) (x : ι₁ ⊕ ι₂ → ℂ) :
    star x ⬝ᵥ (Matrix.fromBlocks A 0 0 C) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ C *ᵥ (x ∘ Sum.inr) := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext i; cases i <;> rfl
  conv_lhs => rw [hx, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_diag_isHermitian_iff {ι₁ ι₂ : Type*}
    (A : Matrix ι₁ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) :
    (Matrix.fromBlocks A 0 0 C).IsHermitian ↔ A.IsHermitian ∧ C.IsHermitian := by
  refine ⟨fun hh ↦ ⟨?_, ?_⟩, fun ⟨hA, hC⟩ ↦ ?_⟩
  · ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hh (.inl i)) (.inl j)
  · ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hh (.inr i)) (.inr j)
  · ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.conjTranspose_apply, hA.apply, hC.apply]

private lemma posDef_fromBlocks_diag_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) :
    (Matrix.fromBlocks A 0 0 C).PosDef ↔ A.PosDef ∧ C.PosDef := by
  classical
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂
  refine ⟨fun h ↦ ?_, fun ⟨hA, hC⟩ ↦ ?_⟩
  · obtain ⟨hHA, hHC⟩ := (fromBlocks_diag_isHermitian_iff A C).mp h.isHermitian
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hHA fun u hu ↦ ?_,
      Matrix.PosDef.of_dotProduct_mulVec_pos hHC fun v hv ↦ ?_⟩
    · simpa [fromBlocks_diag_quad] using h.dotProduct_mulVec_pos (x := Sum.elim u 0)
        (fun heq ↦ hu (by ext i; simpa using congr_fun heq (Sum.inl i)))
    · simpa [fromBlocks_diag_quad] using h.dotProduct_mulVec_pos (x := Sum.elim 0 v)
        (fun heq ↦ hv (by ext j; simpa using congr_fun heq (Sum.inr j)))
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((fromBlocks_diag_isHermitian_iff A C).mpr ⟨hA.isHermitian, hC.isHermitian⟩) fun x hx ↦ ?_
    rw [fromBlocks_diag_quad]
    by_cases hl : x ∘ Sum.inl = 0
    · have hr : x ∘ Sum.inr ≠ 0 := fun hr0 ↦ hx (by
        ext i; rcases i with i | i <;> [exact congr_fun hl i; exact congr_fun hr0 i])
      simpa [hl] using hC.dotProduct_mulVec_pos hr
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hl)
        (hC.posSemidef.dotProduct_mulVec_nonneg _)

private lemma posSemidef_fromBlocks_diag_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) :
    (Matrix.fromBlocks A 0 0 C).PosSemidef ↔ A.PosSemidef ∧ C.PosSemidef := by
  classical
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂
  refine ⟨fun h ↦ ?_, fun ⟨hA, hC⟩ ↦ ?_⟩
  · obtain ⟨hHA, hHC⟩ := (fromBlocks_diag_isHermitian_iff A C).mp h.isHermitian
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHA fun u ↦ ?_,
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHC fun v ↦ ?_⟩
    · simpa [fromBlocks_diag_quad] using h.dotProduct_mulVec_nonneg (Sum.elim u 0)
    · simpa [fromBlocks_diag_quad] using h.dotProduct_mulVec_nonneg (Sum.elim 0 v)
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((fromBlocks_diag_isHermitian_iff A C).mpr ⟨hA.isHermitian, hC.isHermitian⟩) fun x ↦ ?_
    rw [fromBlocks_diag_quad]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hC.dotProduct_mulVec_nonneg _)

section SaddlePoint

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Block saddle-point matrix `[[A, Bᴴ], [-B, C]]`. -/
def spMatrix (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks A Bᴴ (-B) C

/-- First factor `[[0, 0], [0, C]]` of the lower-right saddle-point splitting. -/
def spP1A (C : Matrix ι₂ ι₂ ℂ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks 0 0 0 C

/-- Second factor `[[A, Bᴴ], [-B, 0]]` of the lower-right saddle-point splitting. -/
def spP2A (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₁ ℂ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ :=
  Matrix.fromBlocks A Bᴴ (-B) 0

/-- First factor `[[A, 0], [0, 0]]` of the upper-left saddle-point splitting. -/
def spP1B (A : Matrix ι₁ ι₁ ℂ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks A 0 0 0

/-- Second factor `[[0, Bᴴ], [-B, C]]` of the upper-left saddle-point splitting. -/
def spP2B (B : Matrix ι₂ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ :=
  Matrix.fromBlocks 0 Bᴴ (-B) C

/-- `spMatrix A B C` is PD iff both `A` and `C` are PD. -/
theorem spMatrix_isStrictlyAccretive_iff (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₁ ℂ)
    (C : Matrix ι₂ ι₂ ℂ) :
    (spMatrix A B C).IsStrictlyAccretive ↔ A.IsStrictlyAccretive ∧ C.IsStrictlyAccretive := by
  have hsum : spMatrix A B C + (spMatrix A B C)ᴴ = Matrix.fromBlocks (A + Aᴴ) 0 0 (C + Cᴴ) := by
    rw [spMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add]
    simp [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hsum,
    posDef_fromBlocks_diag_iff]

/-- `(spP1A C, spP2A A B)` is an accretive splitting of `spMatrix A B C`. -/
theorem spSplittingA_isPPSplitting {A : Matrix ι₁ ι₁ ℂ} (B : Matrix ι₂ ι₁ ℂ) {C : Matrix ι₂ ι₂ ℂ}
    (hA : A.IsAccretive) (hC : C.IsAccretive) :
    IsPPSplitting (spMatrix A B C) (spP1A C) (spP2A A B) := by
  refine isPPSplitting_iff.mpr ⟨by simp [spMatrix, spP1A, spP2A, Matrix.fromBlocks_add], ?_, ?_⟩
  · rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose,
      show spP1A C + (spP1A C)ᴴ = Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℂ) 0 0 (C + Cᴴ) by
        simp [spP1A, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add],
      posSemidef_fromBlocks_diag_iff]
    exact ⟨Matrix.PosSemidef.zero, Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hC⟩
  · rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose,
      show spP2A A B + (spP2A A B)ᴴ = Matrix.fromBlocks (A + Aᴴ) 0 0 (0 : Matrix ι₂ ι₂ ℂ) by
        simp [spP2A, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add,
          Matrix.conjTranspose_neg], posSemidef_fromBlocks_diag_iff]
    exact ⟨Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hA, Matrix.PosSemidef.zero⟩

/-- `(spP1B A, spP2B B C)` is an accretive splitting of `spMatrix A B C`. -/
theorem spSplittingB_isPPSplitting {A : Matrix ι₁ ι₁ ℂ} (B : Matrix ι₂ ι₁ ℂ) {C : Matrix ι₂ ι₂ ℂ}
    (hA : A.IsAccretive) (hC : C.IsAccretive) :
    IsPPSplitting (spMatrix A B C) (spP1B A) (spP2B B C) := by
  refine isPPSplitting_iff.mpr ⟨by simp [spMatrix, spP1B, spP2B, Matrix.fromBlocks_add], ?_, ?_⟩
  · rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose,
      show spP1B A + (spP1B A)ᴴ = Matrix.fromBlocks (A + Aᴴ) 0 0 (0 : Matrix ι₂ ι₂ ℂ) by
        simp [spP1B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add],
      posSemidef_fromBlocks_diag_iff]
    exact ⟨Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hA, Matrix.PosSemidef.zero⟩
  · rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose,
      show spP2B B C + (spP2B B C)ᴴ = Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℂ) 0 0 (C + Cᴴ) by
        simp [spP2B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add,
          Matrix.conjTranspose_neg], posSemidef_fromBlocks_diag_iff]
    exact ⟨Matrix.PosSemidef.zero, Matrix.isAccretive_iff_posSemidef_add_conjTranspose.mp hC⟩

/-- Unconditional convergence `ρ(Γ_PPS) < 1` for the lower-right saddle-point splitting. -/
theorem saddlePoint_eqqA_convergent {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₁ ℂ} {C : Matrix ι₂ ι₂ ℂ}
    {Sigma : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hAC : (spMatrix A B C).IsStrictlyAccretive)
    (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma (spP1A C) (spP2A A B)) < 1 := by
  obtain ⟨hA, hC⟩ := (spMatrix_isStrictlyAccretive_iff A B C).mp hAC
  have hsplit := spSplittingA_isPPSplitting B hA.isAccretive hC.isAccretive
  rw [spectralRadius_ppsIterMatrix_swap hSigma hsplit.isAccretive_left hsplit.isAccretive_right]
  refine spectralRadius_lt_one_of_ker_hermitianPart_subset_ker
    (isPPSplitting_iff.mpr ⟨hsplit.eq_add.trans (add_comm _ _),
      hsplit.isAccretive_right, hsplit.isAccretive_left⟩)
    hSigma hAC fun x _ hx ↦ ?_
  have hx' : (Matrix.fromBlocks (0 : Matrix ι₁ ι₁ ℂ) 0 0 (C + Cᴴ)) *ᵥ x = 0 := by
    simpa [spP1A, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add] using hx
  have hr0 : x ∘ Sum.inr = 0 := Matrix.mulVec_injective_of_isUnit
    (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hC).isUnit
    ((funext fun j ↦ by simpa [Matrix.fromBlocks_mulVec] using congr_fun hx' (Sum.inr j)).trans
      (Matrix.mulVec_zero _).symm)
  ext i; rcases i with i | j
  · simp [spP1A, Matrix.fromBlocks_mulVec]
  · simpa [spP1A, Matrix.fromBlocks_mulVec] using
      congr_fun (by rw [hr0, Matrix.mulVec_zero] : C *ᵥ (x ∘ Sum.inr) = 0) j

/-- Unconditional convergence `ρ(Γ_PPS) < 1` for the upper-left saddle-point splitting. -/
theorem saddlePoint_eqqB_convergent {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₁ ℂ} {C : Matrix ι₂ ι₂ ℂ}
    {Sigma : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ} (hAC : (spMatrix A B C).IsStrictlyAccretive)
    (hSigma : Sigma.PosDef) :
    spectralRadius ℂ (ppsIterMatrix Sigma (spP1B A) (spP2B B C)) < 1 := by
  obtain ⟨hA, hC⟩ := (spMatrix_isStrictlyAccretive_iff A B C).mp hAC
  have hsplit := spSplittingB_isPPSplitting B hA.isAccretive hC.isAccretive
  rw [spectralRadius_ppsIterMatrix_swap hSigma hsplit.isAccretive_left hsplit.isAccretive_right]
  refine spectralRadius_lt_one_of_ker_hermitianPart_subset_ker
    (isPPSplitting_iff.mpr ⟨hsplit.eq_add.trans (add_comm _ _),
      hsplit.isAccretive_right, hsplit.isAccretive_left⟩)
    hSigma hAC fun x _ hx ↦ ?_
  have hx' : (Matrix.fromBlocks (A + Aᴴ) 0 0 (0 : Matrix ι₂ ι₂ ℂ)) *ᵥ x = 0 := by
    simpa [spP1B, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add] using hx
  have hl0 : x ∘ Sum.inl = 0 := Matrix.mulVec_injective_of_isUnit
    (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hA).isUnit
    ((funext fun i ↦ by simpa [Matrix.fromBlocks_mulVec] using congr_fun hx' (Sum.inl i)).trans
      (Matrix.mulVec_zero _).symm)
  ext i; rcases i with i | j
  · simpa [spP1B, Matrix.fromBlocks_mulVec] using
      congr_fun (by rw [hl0, Matrix.mulVec_zero] : A *ᵥ (x ∘ Sum.inl) = 0) i
  · simp [spP1B, Matrix.fromBlocks_mulVec]

/-- When both block dimensions are positive and `spMatrix A B C` is strictly accretive,
neither kernel-union condition holds for `(spP1A C, spP2A A B)`. -/
theorem saddlePoint_eqqA_not_rem39_iv [Nonempty ι₁] [Nonempty ι₂]
    {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₁ ℂ} {C : Matrix ι₂ ι₂ ℂ}
    (hAC : (spMatrix A B C).IsStrictlyAccretive) :
    ¬ ((∀ x : ι₁ ⊕ ι₂ → ℂ, spP1A C *ᵥ x = 0 ∨ (spP2A A B + (spP2A A B)ᴴ) *ᵥ x = 0) ∨
       (∀ x : ι₁ ⊕ ι₂ → ℂ, spP2A A B *ᵥ x = 0 ∨ (spP1A C + (spP1A C)ᴴ) *ᵥ x = 0)) := by
  obtain ⟨hA, hC⟩ := (spMatrix_isStrictlyAccretive_iff A B C).mp hAC
  let e : ι₁ → ℂ := Pi.single (Classical.arbitrary ι₁) 1
  let f : ι₂ → ℂ := Pi.single (Classical.arbitrary ι₂) 1
  have he : e ≠ 0 := fun h ↦ by simpa [e] using congr_fun h (Classical.arbitrary ι₁)
  have hf : f ≠ 0 := fun h ↦ by simpa [f] using congr_fun h (Classical.arbitrary ι₂)
  rintro (h1 | h2)
  · rcases h1 (Sum.elim e f) with hp1 | hp2
    · exact hf (Matrix.mulVec_injective_of_isUnit hC.isUnit ((funext fun j ↦ by
        simpa [spP1A, Matrix.fromBlocks_mulVec] using congr_fun hp1 (Sum.inr j)).trans
        (Matrix.mulVec_zero _).symm))
    · exact he (Matrix.mulVec_injective_of_isUnit
        (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hA).isUnit
        ((funext fun i ↦ by simpa [spP2A, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add,
          Matrix.fromBlocks_mulVec] using congr_fun hp2 (Sum.inl i)).trans
          (Matrix.mulVec_zero _).symm))
  · let e' : ι₁ → ℂ := if A *ᵥ e + Bᴴ *ᵥ f = 0 then (2 : ℂ) • e else e
    have htop_ne : A *ᵥ e' + Bᴴ *ᵥ f ≠ 0 := by
      by_cases hz : A *ᵥ e + Bᴴ *ᵥ f = 0
      · simp only [e', hz, ↓reduceIte, Matrix.mulVec_smul]; intro h0
        have hAe : A *ᵥ e = 0 := by
          calc A *ᵥ e = (2 : ℂ) • (A *ᵥ e) + Bᴴ *ᵥ f - (A *ᵥ e + Bᴴ *ᵥ f) := by module
            _ = 0 := by rw [h0, hz, sub_zero]
        exact he (Matrix.mulVec_injective_of_isUnit hA.isUnit
          (hAe.trans (Matrix.mulVec_zero _).symm))
      · simp [e', hz]
    rcases h2 (Sum.elim e' f) with hp2 | hp1
    · exact htop_ne (funext fun i ↦ by
        simpa [spP2A, Matrix.fromBlocks_mulVec] using congr_fun hp2 (Sum.inl i))
    · exact hf (Matrix.mulVec_injective_of_isUnit
        (Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hC).isUnit
        ((funext fun j ↦ by simpa [spP1A, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_add,
          Matrix.fromBlocks_mulVec] using congr_fun hp1 (Sum.inr j)).trans
          (Matrix.mulVec_zero _).symm))

end SaddlePoint

section NonconvergentPsdAndDamped

/-- Nonsingular skew-Hermitian `2 × 2` accretive matrix `[[0, -1], [1, 0]]`. -/
def nonconvergentPsdA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then -1 else 1

/-- Verification of the non-convergent accretive `2 × 2` example, including `Γ_PPS = -A ≠ A`,
`spectrum ℂ Γ_PPS = {I, -I}`, `ρ(Γ_PPS) = 1`, and divergence of the iterates. -/
theorem nonconvergentPsd_props :
    let A := nonconvergentPsdA
    A.IsAccretive ∧ ¬ A.IsStrictlyAccretive ∧ IsUnit A ∧ IsPPSplitting A A 0 ∧
      ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 = -A ∧
      ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 ≠ A ∧
      spectrum ℂ (ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0) = {Complex.I, -Complex.I} ∧
      spectralRadius ℂ (ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0) = 1 ∧
      ¬ Tendsto (fun k : ℕ ↦ (ppsStep (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 0)^[k] ![1, 0])
          atTop (𝓝 (A⁻¹ *ᵥ 0)) := by
  intro A
  have hskew : Aᴴ = -A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, nonconvergentPsdA, Matrix.conjTranspose_apply]
  have hacc : A.IsAccretive := isAccretive_of_skewHermitian hskew
  have hnot_pd : ¬ A.IsStrictlyAccretive := by
    rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, hskew, add_neg_cancel]
    intro hpd; have h0 := hpd.diag_pos (i := 0); simp at h0
  have hA_sq : A * A = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, nonconvergentPsdA, Matrix.mul_apply]
  have hA_unit : IsUnit A := ⟨⟨A, -A, by simp [hA_sq], by simp [hA_sq]⟩, rfl⟩
  have hsplit := isPPSplitting_iff.mpr ⟨(add_zero A).symm, hacc, isAccretive_zero⟩
  have hSigma : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := Matrix.PosDef.one
  have hU : IsUnit (1 + A) := isUnit_posDef_add_isAccretive hSigma hacc
  have hG : ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 = -A := by
    simp only [ppsIterMatrix_def, add_zero, sub_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
    rw [show 1 - A = (-A) * (1 + A) by
        rw [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_one, hA_sq]; abel,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((1 + A).isUnit_iff_isUnit_det.mp hU),
      Matrix.mul_one]
  have hG_ne : ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 ≠ A := by
    rw [hG]; intro h0; have h1 := congr_fun (congr_fun h0 1) 0
    simp [A, nonconvergentPsdA] at h1; norm_num at h1
  have hspec : spectrum ℂ (ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0) =
      {Complex.I, -Complex.I} := by
    rw [hG]; ext μ
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, ne_eq, not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - -A).det = μ ^ 2 + 1 by
      simp [A, nonconvergentPsdA, Matrix.det_fin_two, sq]]
    exact ⟨fun h0 ↦ sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [Complex.I_sq]; exact eq_neg_of_add_eq_zero_left h0),
      by rintro (rfl | rfl) <;> simp [Complex.I_sq]⟩
  have hrho : spectralRadius ℂ (ppsIterMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0) = 1 := by
    rw [spectralRadius_eq_of_unital, hspec]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (le_iSup₂_of_le Complex.I (by simp) (by simp))
    rcases hμ with rfl | rfl <;> simp
  have hnot_conv :
      ¬ Tendsto (fun k : ℕ ↦ (ppsStep (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 0)^[k] ![1, 0])
          atTop (𝓝 (A⁻¹ *ᵥ 0)) := by
    have hstep_eq (u : Fin 2 → ℂ) : ppsStep (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 0 u = (-A) *ᵥ u := by
      simp [ppsStep_eq_ppsIterMatrix_mulVec_add hSigma hacc, hG, ppsConstVec_def]
    have hiter (k : ℕ) : (ppsStep (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 0)^[k] ![1, 0] =
        (-A) ^ k *ᵥ ![1, 0] := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hstep_eq, Matrix.mulVec_mulVec, pow_succ']
    have hpow4 : (-A) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, show (-A) ^ 2 = -1 by rw [sq, neg_mul_neg, hA_sq],
        neg_one_sq]
    intro ht; rw [Matrix.mulVec_zero] at ht
    have hsub := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp
      (ht.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun b hb ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 4 * m) atTop atTop))
    have hconst : (fun m : ℕ ↦ ((ppsStep (1 : Matrix (Fin 2) (Fin 2) ℂ) A 0 0)^[4 * m]
        ![1, 0]) 0) = fun _ ↦ (1 : ℂ) := by
      ext m; rw [hiter, pow_mul, hpow4, one_pow, Matrix.one_mulVec]; rfl
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
      (hsub.congr fun m ↦ congr_fun hconst m))
  exact ⟨hacc, hnot_pd, hA_unit, hsplit, hG, hG_ne, hspec, hrho, hnot_conv⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_smul_of_ne_zero {c : ℂ} (hc : c ≠ 0) {M : Matrix ι ι ℂ} (hM : IsUnit M) :
    IsUnit (c • M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  exact (IsUnit.mk0 _ (pow_ne_zero _ hc)).mul (M.isUnit_iff_isUnit_det.mp hM)

private lemma inv_smul_matrix_of_isUnit {c : ℂ} (hc : c ≠ 0) {X : Matrix ι ι ℂ} (hX : IsUnit X) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := Matrix.inv_eq_right_inv (by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX)])

/-- Damped splitting matrix `M_β := β⁻¹ • M_PPS` (`β ≠ 0`). -/
noncomputable def dampedPpsM (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  (β⁻¹ : ℂ) • ppsM Sigma P₁ P₂

/-- Definitional formula for `dampedPpsM`. -/
theorem dampedPpsM_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) :
    dampedPpsM Sigma P₁ P₂ β = (β⁻¹ : ℂ) • ppsM Sigma P₁ P₂ := by rfl

/-- Damped preconditioner `P_β := (2 * β)⁻¹ • P_PPS` (`β ≠ 0`). -/
noncomputable def dampedPpsPrecond (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  ((2 * β : ℝ)⁻¹ : ℂ) • ppsPrecond Sigma P₁ P₂

/-- Definitional formula for `dampedPpsPrecond`. -/
theorem dampedPpsPrecond_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) :
    dampedPpsPrecond Sigma P₁ P₂ β = ((2 * β : ℝ)⁻¹ : ℂ) • ppsPrecond Sigma P₁ P₂ := by rfl

/-- Exact equality `M_β = P_β = (2β)⁻¹ P_PPS`. -/
theorem dampedPpsM_eq_dampedPpsPrecond (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) :
    dampedPpsM Sigma P₁ P₂ β = dampedPpsPrecond Sigma P₁ P₂ β := by
  rw [dampedPpsM_def, dampedPpsPrecond_def, ppsPrecond_eq_two_smul_ppsM, smul_smul]
  congr 1; push_cast; ring

/-- Damped iteration matrix `(1 - β) I + β Γ_PPS`. -/
noncomputable def dampedPpsIterMatrix (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  ((1 - β : ℝ) : ℂ) • 1 + (β : ℂ) • ppsIterMatrix Sigma P₁ P₂

/-- Definitional formula for `dampedPpsIterMatrix`. -/
theorem dampedPpsIterMatrix_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) :
    dampedPpsIterMatrix Sigma P₁ P₂ β =
      ((1 - β : ℝ) : ℂ) • 1 + (β : ℂ) • ppsIterMatrix Sigma P₁ P₂ := by rfl

/-- One step of the damped PPS iteration: `u ↦ ((1 - β) I + β Γ_PPS) u + β M_PPS⁻¹ b`. -/
noncomputable def dampedPpsStep (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) (b u : ι → ℂ) : ι → ℂ :=
  dampedPpsIterMatrix Sigma P₁ P₂ β *ᵥ u + (β : ℂ) • ((ppsM Sigma P₁ P₂)⁻¹ *ᵥ b)

/-- Definitional formula for `dampedPpsStep`. -/
theorem dampedPpsStep_def (Sigma P₁ P₂ : Matrix ι ι ℂ) (β : ℝ) (b u : ι → ℂ) :
    dampedPpsStep Sigma P₁ P₂ β b u =
      dampedPpsIterMatrix Sigma P₁ P₂ β *ᵥ u + (β : ℂ) • ((ppsM Sigma P₁ P₂)⁻¹ *ᵥ b) := by rfl

/-- Invertibility of `dampedPpsM` when `β ≠ 0`, `Sigma` is HPD, and `P₁, P₂` are accretive. -/
theorem isUnit_dampedPpsM {Sigma P₁ P₂ : Matrix ι ι ℂ} (hSigma : Sigma.PosDef)
    (hP₁ : P₁.IsAccretive) (hP₂ : P₂.IsAccretive) {β : ℝ} (hβ : β ≠ 0) :
    IsUnit (dampedPpsM Sigma P₁ P₂ β) :=
  dampedPpsM_def Sigma P₁ P₂ β ▸ isUnit_smul_of_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hβ)) (isUnit_ppsM hSigma hP₁ hP₂)

/-- `dampedPpsIterMatrix` equals `Matrix.splittingIterMatrix (dampedPpsM) (dampedPpsM - A)`. -/
theorem dampedPpsIterMatrix_eq_splittingIterMatrix {A Sigma P₁ P₂ : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hSigma : Sigma.PosDef) {β : ℝ} (hβ : β ≠ 0) :
    dampedPpsIterMatrix Sigma P₁ P₂ β =
      Matrix.splittingIterMatrix (dampedPpsM Sigma P₁ P₂ β) (dampedPpsM Sigma P₁ P₂ β - A) := by
  have hUM := isUnit_ppsM hSigma h.isAccretive_left h.isAccretive_right
  have hdetMβ := (dampedPpsM Sigma P₁ P₂ β).isUnit_iff_isUnit_det.mp
    (isUnit_dampedPpsM hSigma h.isAccretive_left h.isAccretive_right hβ)
  have hinvβ : (dampedPpsM Sigma P₁ P₂ β)⁻¹ = (β : ℂ) • (ppsM Sigma P₁ P₂)⁻¹ := by
    rw [dampedPpsM_def, inv_smul_matrix_of_isUnit
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hβ)) hUM, inv_inv]
  rw [Matrix.splittingIterMatrix_def, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetMβ, hinvβ,
    Matrix.smul_mul, dampedPpsIterMatrix_def, ppsIterMatrix_eq_one_sub_inv_ppsM_mul h hSigma]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring

private lemma norm_one_sub_add_mul_lt_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {μ : ℂ}
    (hμ_le : ‖μ‖ ≤ 1) (hμ_ne : μ ≠ 1) : ‖((1 - β : ℝ) : ℂ) + (β : ℂ) * μ‖ < 1 := by
  have hns_le : Complex.normSq μ ≤ 1 := by
    simpa [Complex.normSq_eq_norm_sq] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hμ_le
  have hre_lt : μ.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm μ).trans hμ_le) fun hre1 ↦
      hμ_ne (Complex.ext hre1 ?_)
    have hsq : μ.re * μ.re + μ.im * μ.im ≤ 1 := by simpa [Complex.normSq_apply] using hns_le
    rw [Complex.one_im]; rw [hre1, one_mul] at hsq; nlinarith [sq_nonneg μ.im]
  have hsq : ‖((1 - β : ℝ) : ℂ) + (β : ℂ) * μ‖ ^ 2 < 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show Complex.normSq (((1 - β : ℝ) : ℂ) + (β : ℂ) * μ) =
        (1 - β) ^ 2 + 2 * (1 - β) * β * μ.re + β ^ 2 * Complex.normSq μ by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring]
    have h2b : 0 < 2 * (1 - β) * β := by nlinarith [hβ.1, hβ.2]
    nlinarith [sq_nonneg β]
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Global spectral radius bound for damped PPS: for any nonsingular accretive
`A = P₁ + P₂`, any HPD `Sigma`, and any `β ∈ (0, 1)`, `ρ((1 - β) I + β Γ_PPS) < 1`. -/
theorem spectralRadius_dampedPpsIterMatrix_lt_one {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hA : IsUnit A) (hSigma : Sigma.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    spectralRadius ℂ (dampedPpsIterMatrix Sigma P₁ P₂ β) < 1 := by
  refine spectralRadius_lt_one_of_forall_spectrum_lt_one fun ν hν ↦ ?_
  obtain ⟨v, hv0, hDv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hν
  have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.1.ne'
  let μ : ℂ := (ν - ((1 - β : ℝ) : ℂ)) / (β : ℂ)
  have hGv : ppsIterMatrix Sigma P₁ P₂ *ᵥ v = μ • v := by
    have h0 : ((1 - β : ℝ) : ℂ) • v + (β : ℂ) • (ppsIterMatrix Sigma P₁ P₂ *ᵥ v) = ν • v := by
      simpa [dampedPpsIterMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hDv
    have h1 := eq_sub_of_add_eq' h0; rw [← sub_smul] at h1
    have h2 := congrArg ((β : ℂ)⁻¹ • ·) h1
    rwa [smul_smul, inv_mul_cancel₀ hβne, one_smul, smul_smul, ← div_eq_inv_mul] at h2
  have hμ_le : ‖μ‖ ≤ 1 := by
    obtain ⟨hy0, hTy⟩ := (eigenvector_ppsIterMatrix_iff_tilde hSigma h.isAccretive_left
      h.isAccretive_right v μ).mp ⟨hv0, hGv⟩
    exact (norm_eigenvalue_le_ppsM1_of_eigenvector hSigma h.isAccretive_left h.isAccretive_right
      hy0 hTy).trans (ppsM1_le_one hSigma h.isAccretive_left h.isAccretive_right _)
  have hμ_ne : μ ≠ 1 := by
    intro hμ1; rw [hμ1, one_smul, ppsIterMatrix_eq_one_sub_inv_ppsM_mul h hSigma,
      Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self] at hGv
    have hUM := isUnit_ppsM hSigma h.isAccretive_left h.isAccretive_right
    have hAv0 : A *ᵥ v = 0 := Matrix.mulVec_injective_of_isUnit
      (Matrix.isUnit_nonsing_inv_iff.mpr hUM) (by rwa [Matrix.mulVec_mulVec, Matrix.mulVec_zero])
    exact hv0 (Matrix.mulVec_injective_of_isUnit hA (hAv0.trans (Matrix.mulVec_zero _).symm))
  rw [show ν = ((1 - β : ℝ) : ℂ) + (β : ℂ) * μ by dsimp only [μ]; field_simp [hβne]; ring]
  exact norm_one_sub_add_mul_lt_one hβ hμ_le hμ_ne

/-- Global convergence of the damped PPS iteration: for any nonsingular accretive
`A = P₁ + P₂`, any HPD `Sigma`, and any `β ∈ (0, 1)`, the iterates converge to `A⁻¹ b` from
every starting vector `u₀` and right-hand side `b`. -/
theorem forall_tendsto_dampedPpsStep {A P₁ P₂ Sigma : Matrix ι ι ℂ}
    (h : IsPPSplitting A P₁ P₂) (hA : IsUnit A) (hSigma : Sigma.PosDef)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (b u₀ : ι → ℂ) :
    Tendsto (fun k : ℕ ↦ (dampedPpsStep Sigma P₁ P₂ β b)^[k] u₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  let M := dampedPpsM Sigma P₁ P₂ β; let N := M - A
  have hUM := isUnit_ppsM hSigma h.isAccretive_left h.isAccretive_right
  have hM := isUnit_dampedPpsM hSigma h.isAccretive_left h.isAccretive_right hβ.1.ne'
  have hsplit := A.isMatrixSplitting_iff.mpr ⟨hM, (sub_sub_cancel M A).symm⟩
  have hstep : dampedPpsStep Sigma P₁ P₂ β b = Matrix.splittingStep M N b := by
    ext u i
    have hinvM : M⁻¹ = (β : ℂ) • (ppsM Sigma P₁ P₂)⁻¹ := by
      rw [show M = dampedPpsM Sigma P₁ P₂ β from rfl, dampedPpsM_def,
        inv_smul_matrix_of_isUnit (inv_ne_zero (Complex.ofReal_ne_zero.mpr hβ.1.ne')) hUM, inv_inv]
    rw [dampedPpsStep_def, Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
      dampedPpsIterMatrix_eq_splittingIterMatrix h hSigma hβ.1.ne', hinvM, Matrix.smul_mulVec]
  rw [hstep]
  refine (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplit hA).mpr
    ?_ b u₀
  rw [← dampedPpsIterMatrix_eq_splittingIterMatrix h hSigma hβ.1.ne']
  exact spectralRadius_dampedPpsIterMatrix_lt_one h hA hSigma hβ

end NonconvergentPsdAndDamped
end SaddlePointCounterexampleAndDamped
end Papers.arxiv_2503_02361
end
