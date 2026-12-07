module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2510_00121.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_00121.DividedDifferences
import Papers.arxiv_2510_00121.MatrixChainRule
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Divided-Difference Matrix Criteria for Operator Monotone and Convex Functions

Final part of Section 3.2 ("The Chain Rule and Divided Differences") of Curt Healey's review of
Löwner's theorem (`arXiv:2510.00121v2`), proving Löwner's divided-difference matrix
characterization of finite-order operator monotonicity, segment second-derivative positivity and
second divided-difference matrix positivity for finite-order operator convex functions, and
finite-order operator monotonicity of `L_{t₁} f`.

## Main declarations

* `OperatorMonotone.isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix_of_isOpen`,
  `OperatorMonotone.isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix`: divided
  difference matrix characterization of `IsOperatorMonotoneOrderOn`.
* `OperatorMonotone.posSemidef_iteratedDeriv_two_cfc_segment_of_isOpen`,
  `OperatorMonotone.posSemidef_iteratedDeriv_two_cfc_segment`: positivity of `(f ∘ γ)''(t)` along
  Hermitian segments.
* `OperatorMonotone.posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn_of_isOpen`,
  `OperatorMonotone.posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn`,
  `OperatorMonotone.posSemidef_secondDividedDiffMatrix_zero_of_isOperatorConvexOrderOn`:
  positive semidefiniteness of `[Δ²f(t_i, t_j, t_k)]` for operator convex functions of order `n`.
* `OperatorMonotone.secondDividedDiff_eq_firstDividedDiff_loewnerTransform`,
  `OperatorMonotone.secondDividedDiffMatrix_tail_eq_firstDividedDiffMatrix_loewnerTransform`,
  `OperatorMonotone.isOperatorMonotoneOrderOn_loewnerTransform_of_isOperatorConvexOrderOn_succ`,
  `OperatorMonotone.isOperatorMonotoneOrderOn_loewnerTransform_of_forall_isOperatorConvexOrderOn`,
  and
`OperatorMonotone.isOperatorMonotoneOrderOn_loewnerTransform_Ioo_of_forall_isOperatorConvexOrderOn`
  — principal-submatrix reduction and finite-order operator monotonicity of `L_{t₁} f`.

## Source correspondence

Read against Section 3.2 (`loewner_theorem_review.tex`, lines 660–793, `arXiv:2510.00121v2`):
* `\label{first-divided-difference-positive-implies-matrix-monotone}`:
  `OperatorMonotone.isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix_of_isOpen`,
  `OperatorMonotone.isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix`.
* `\label{lemma-for-second-difference}`:
  `OperatorMonotone.posSemidef_iteratedDeriv_two_cfc_segment_of_isOpen`,
  `OperatorMonotone.posSemidef_iteratedDeriv_two_cfc_segment`.
* `\label{matrix-convex-implies-second-divided-difference-positive}`:
  `OperatorMonotone.posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn_of_isOpen`,
  `OperatorMonotone.posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn`,
  `OperatorMonotone.posSemidef_secondDividedDiffMatrix_zero_of_isOperatorConvexOrderOn`.
* `\label{second-divided-difference-positivity-implies-first-derivative-positive}`:
  `OperatorMonotone.secondDividedDiff_eq_firstDividedDiff_loewnerTransform`,
  `OperatorMonotone.secondDividedDiffMatrix_tail_eq_firstDividedDiffMatrix_loewnerTransform`.
* Finite-order step of `\label{concavity-implies-divided-difference-is-operator-monotone}`:
  `OperatorMonotone.isOperatorMonotoneOrderOn_loewnerTransform_of_isOperatorConvexOrderOn_succ`,
  `OperatorMonotone.isOperatorMonotoneOrderOn_loewnerTransform_of_forall_isOperatorConvexOrderOn`,
  and the `(a, b)` specialization
`OperatorMonotone.isOperatorMonotoneOrderOn_loewnerTransform_Ioo_of_forall_isOperatorConvexOrderOn`
  for `C²` operator convex functions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Set Filter Matrix
open scoped Topology MatrixOrder Matrix.Norms.L2Operator ComplexOrder

/-! ### Divided-Difference Characterizations of Finite-Order Operator Monotonicity and Convexity -/

section DividedDifferencePositivity

private def hermitianMatricesWithSpectrumIn (n : ℕ) (U : Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A.IsHermitian ∧ spectrum ℝ A ⊆ U}

private lemma isHermitian_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  ext i j; simp [Complex.real_smul, hA.apply i j]

private lemma posSemidef_iff_real_map {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    M.PosSemidef ↔ (M.map Complex.ofReal).PosSemidef := by
  constructor
  · intro hM
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · ext i j
      simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
      exact congrArg Complex.ofReal (hM.isHermitian.apply i j)
    · let u : Fin n → ℝ := fun i ↦ (z i).re
      let v : Fin n → ℝ := fun i ↦ (z i).im
      have hu : 0 ≤ star u ⬝ᵥ (M *ᵥ u) := hM.dotProduct_mulVec_nonneg u
      have hv : 0 ≤ star v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_nonneg v
      have hsym : ∀ i j, M j i = M i j := fun i j ↦ hM.isHermitian.apply i j
      have hexpand : star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) =
          (((star u ⬝ᵥ (M *ᵥ u)) + (star v ⬝ᵥ (M *ᵥ v)) : ℝ) : ℂ) +
            Complex.I * (((∑ i : Fin n, ∑ j : Fin n,
              (u i * M i j * v j - v i * M i j * u j)) : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, map_apply, Pi.star_apply, star_trivial,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum_j : ∑ j : Fin n, star (z i) * ((M i j : ℂ) * z j) =
            ∑ j : Fin n, ((u i : ℂ) * ((M i j : ℂ) * (u j : ℂ)) +
              (v i : ℂ) * ((M i j : ℂ) * (v j : ℂ)) +
              Complex.I * ((u i : ℂ) * (M i j : ℂ) * (v j : ℂ) -
                (v i : ℂ) * (M i j : ℂ) * (u j : ℂ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hz_i : z i = (u i : ℂ) + (v i : ℂ) * Complex.I := (Complex.re_add_im (z i)).symm
          have hz_j : z j = (u j : ℂ) + (v j : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
          have hsz_i : star (z i) = (u i : ℂ) - (v i : ℂ) * Complex.I := by
            rw [hz_i, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
              Complex.conj_I, Complex.conj_ofReal]; ring
          rw [hsz_i, hz_j]
          ring_nf
          simp only [Complex.I_sq]
          ring
        exact hsum_j
      have him_zero : (∑ i : Fin n, ∑ j : Fin n,
          (u i * M i j * v j - v i * M i j * u j)) = 0 := by
        simp_rw [Finset.sum_sub_distrib, sub_eq_zero]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hsym i j]; ring
      rw [hexpand, him_zero, Complex.ofReal_zero, mul_zero, add_zero]
      exact RCLike.ofReal_nonneg.mpr (add_nonneg hu hv)
  · intro hMC
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      have hij := hMC.isHermitian.apply i j
      simp only [map_apply, Complex.star_def, Complex.conj_ofReal] at hij
      exact Complex.ofReal_injective hij
    · have hx := hMC.re_dotProduct_nonneg (fun i ↦ (x i : ℂ))
      have heq : RCLike.re (star (fun i ↦ (x i : ℂ)) ⬝ᵥ ((M.map Complex.ofReal) *ᵥ
          fun i ↦ (x i : ℂ))) = star x ⬝ᵥ (M *ᵥ x) := by
        simp only [dotProduct, mulVec, map_apply, Pi.star_apply, star_trivial,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        rfl
      rwa [heq] at hx

private lemma posSemidef_of_re_dotProduct_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hre : ∀ v : Fin n → ℂ, 0 ≤ RCLike.re (star v ⬝ᵥ (M *ᵥ v))) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun v ↦ ?_
  have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
    have hconj := congrArg Complex.im (hM.star_dotProduct_mulVec_comm v v)
    simp only [Complex.star_def, Complex.conj_im] at hconj; linarith
  exact RCLike.nonneg_iff.mpr ⟨hre v, him⟩

private noncomputable def quadFormCLM {n : ℕ} (v : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ where
  toFun M := RCLike.re (star v ⬝ᵥ (M *ᵥ v))
  map_add' M₁ M₂ := by simp [add_mulVec, dotProduct_add]
  map_smul' r M := by simp [smul_mulVec, dotProduct_smul, Complex.real_smul]
  cont := by simp only [dotProduct, mulVec]; fun_prop

private lemma posSemidef_sub_smul_one_of_le_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc : ∀ k : Fin n, c ≤ hM.eigenvalues k) :
    (M - c • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  classical
  let UM : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
  have hUM : UM ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := hM.eigenvectorUnitary.2
  have hspecM : M = UM * diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) * UMᴴ := hM.spectral_theorem
  have h1U : (1 : Matrix (Fin n) (Fin n) ℂ) = UM * 1 * UMᴴ := by
    rw [Matrix.mul_one, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hUM]
  have heqM : M - c • (1 : Matrix (Fin n) (Fin n) ℂ) =
      UM * diagonal (fun k ↦ ((hM.eigenvalues k - c : ℝ) : ℂ)) * UMᴴ := by
    conv_lhs => rw [hspecM, h1U]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq, Complex.real_smul]
  rw [heqM]
  have hdiag_psd : (diagonal fun k : Fin n ↦ ((hM.eigenvalues k - c : ℝ) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun k ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hc k))
  simpa using hdiag_psd.conjTranspose_mul_mul_same UMᴴ

private lemma posSemidef_smul_one_sub_of_eigenvalues_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hc : ∀ k : Fin n, hM.eigenvalues k ≤ c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ) - M).PosSemidef := by
  classical
  let UM : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
  have hUM : UM ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := hM.eigenvectorUnitary.2
  have hspecM : M = UM * diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) * UMᴴ := hM.spectral_theorem
  have h1U : (1 : Matrix (Fin n) (Fin n) ℂ) = UM * 1 * UMᴴ := by
    rw [Matrix.mul_one, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hUM]
  have heqM : c • (1 : Matrix (Fin n) (Fin n) ℂ) - M =
      UM * diagonal (fun k ↦ ((c - hM.eigenvalues k : ℝ) : ℂ)) * UMᴴ := by
    conv_lhs => rw [hspecM, h1U]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq, Complex.real_smul]
  rw [heqM]
  have hdiag_psd : (diagonal fun k : Fin n ↦ ((c - hM.eigenvalues k : ℝ) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun k ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hc k))
  simpa using hdiag_psd.conjTranspose_mul_mul_same UMᴴ

private lemma eigenvalues_segment_mem_Icc {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {lo hi t : ℝ}
    (hA_lo : ∀ k, lo ≤ hA.eigenvalues k) (hA_hi : ∀ k, hA.eigenvalues k ≤ hi)
    (hB_lo : ∀ k, lo ≤ hB.eigenvalues k) (hB_hi : ∀ k, hB.eigenvalues k ≤ hi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h_herm : ((1 - t) • A + t • B).IsHermitian) (i : Fin n) :
    lo ≤ h_herm.eigenvalues i ∧ h_herm.eigenvalues i ≤ hi := by
  have hlo_psd : ((1 - t) • A + t • B - lo • 1).PosSemidef := by
    have hcomb : (1 - t) • A + t • B - lo • 1 =
        (1 - t) • (A - lo • 1) + t • (B - lo • 1) := by
      ext p q; simp [Complex.real_smul]; ring
    rw [hcomb]
    exact ((posSemidef_sub_smul_one_of_le_eigenvalues hA hA_lo).smul (sub_nonneg.mpr ht1)).add
      ((posSemidef_sub_smul_one_of_le_eigenvalues hB hB_lo).smul ht0)
  have hhi_psd : (hi • 1 - ((1 - t) • A + t • B)).PosSemidef := by
    have hcomb : hi • 1 - ((1 - t) • A + t • B) =
        (1 - t) • (hi • 1 - A) + t • (hi • 1 - B) := by
      ext p q; simp [Complex.real_smul]; ring
    rw [hcomb]
    exact ((posSemidef_smul_one_sub_of_eigenvalues_le hA hA_hi).smul (sub_nonneg.mpr ht1)).add
      ((posSemidef_smul_one_sub_of_eigenvalues_le hB hB_hi).smul ht0)
  classical
  let v : Fin n → ℂ := ⇑(h_herm.eigenvectorBasis i)
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have hon := h_herm.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at hon
    have hsq : ∑ k : Fin n, ‖v k‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hon
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
    have hcast := congrArg Complex.ofReal hsq
    rw [Complex.ofReal_sum, Complex.ofReal_one] at hcast
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    convert hcast using 2 with k
    exact (Complex.ofReal_pow ‖v k‖ 2).symm
  have hv_eig : ((1 - t) • A + t • B) *ᵥ v = (h_herm.eigenvalues i : ℂ) • v := by
    simpa [v, Complex.real_smul] using h_herm.mulVec_eigenvectorBasis i
  have hlo_v := hlo_psd.re_dotProduct_nonneg v
  have hhi_v := hhi_psd.re_dotProduct_nonneg v
  have hcalc_lo : star v ⬝ᵥ (((1 - t) • A + t • B - lo • 1) *ᵥ v) =
      ((h_herm.eigenvalues i - lo : ℝ) : ℂ) := by
    rw [sub_mulVec, hv_eig, smul_mulVec, one_mulVec, dotProduct_sub]
    simp only [Complex.real_smul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one,
      Complex.ofReal_sub]
  have hcalc_hi : star v ⬝ᵥ ((hi • 1 - ((1 - t) • A + t • B)) *ᵥ v) =
      ((hi - h_herm.eigenvalues i : ℝ) : ℂ) := by
    rw [sub_mulVec, hv_eig, smul_mulVec, one_mulVec, dotProduct_sub]
    simp only [Complex.real_smul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one,
      Complex.ofReal_sub]
  rw [hcalc_lo] at hlo_v; rw [hcalc_hi] at hhi_v
  change 0 ≤ h_herm.eigenvalues i - lo at hlo_v
  change 0 ≤ hi - h_herm.eigenvalues i at hhi_v
  exact ⟨by linarith, by linarith⟩

private lemma exists_eps_segment_mem_hermitianMatricesWithSpectrumIn {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ hermitianMatricesWithSpectrumIn n U)
    (hB : B ∈ hermitianMatricesWithSpectrumIn n U) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ t ∈ Ioo (-ε₁) (1 + ε₁),
      (1 - t) • A + t • B ∈ hermitianMatricesWithSpectrumIn n U := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun t _ ↦ ⟨by ext i; exact Fin.elim0 i, ?_⟩⟩
    intro r hr; exfalso
    rw [spectrum.mem_iff] at hr
    exact hr (isUnit_of_subsingleton _)
  · have : NeZero n := ⟨hn.ne'⟩
    let S : Set ℝ := Set.range hA.1.eigenvalues ∪ Set.range hB.1.eigenvalues
    have hS_comp : IsCompact S :=
      (Set.finite_range hA.1.eigenvalues).isCompact.union
        (Set.finite_range hB.1.eigenvalues).isCompact
    have hS_ne : S.Nonempty := ⟨hA.1.eigenvalues 0, Or.inl ⟨0, rfl⟩⟩
    have hS_sub : S ⊆ U := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hA.2 (hA.1.eigenvalues_mem_spectrum_real i)
      · exact hB.2 (hB.1.eigenvalues_mem_spectrum_real i)
    have ha₀_mem : sInf S ∈ U := hS_sub (hS_comp.sInf_mem hS_ne)
    have hb₀_mem : sSup S ∈ U := hS_sub (hS_comp.sSup_mem hS_ne)
    obtain ⟨δa, hδa, hball_a⟩ := Metric.isOpen_iff.mp hU_open (sInf S) ha₀_mem
    obtain ⟨δb, hδb, hball_b⟩ := Metric.isOpen_iff.mp hU_open (sSup S) hb₀_mem
    let δ : ℝ := min δa δb / 2
    have hδ : 0 < δ := half_pos (lt_min hδa hδb)
    have hI_U : Icc (sInf S - δ) (sSup S + δ) ⊆ U := by
      have hleft : sInf S - δ ∈ U := hball_a <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
        exact (half_lt_self (lt_min hδa hδb)).trans_le (min_le_left _ _)
      have hright : sSup S + δ ∈ U := hball_b <| by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        exact (half_lt_self (lt_min hδa hδb)).trans_le (min_le_right _ _)
      exact hU_conv.ordConnected.out hleft hright
    let ε₁ : ℝ := δ / (‖B - A‖ + 1)
    have hden : 0 < ‖B - A‖ + 1 := by positivity
    have hε₁ : 0 < ε₁ := div_pos hδ hden
    refine ⟨ε₁, hε₁, fun t ht ↦ ?_⟩
    have h_herm : ((1 - t) • A + t • B).IsHermitian :=
      (isHermitian_smul_real hA.1 (1 - t)).add (isHermitian_smul_real hB.1 t)
    refine ⟨h_herm, fun r hr ↦ hI_U ?_⟩
    rw [h_herm.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨i, rfl⟩ := hr
    let eFin : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (by simp [Fintype.card_fin])
    let j : Fin (Fintype.card (Fin n)) := eFin.symm i
    have heig_j : h_herm.eigenvalues i = h_herm.eigenvalues₀ j := rfl
    by_cases ht0 : t ≤ 0
    · rw [heig_j]
      have hsub_mat : ((1 - t) • A + t • B) - A = t • (B - A) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hweyl : |h_herm.eigenvalues₀ j - hA.1.eigenvalues₀ j| ≤ δ :=
        (h_herm.abs_eigenvalues₀_sub_le_norm hA.1 j).trans <| by
          rw [hsub_mat, norm_smul, Real.norm_eq_abs, abs_of_nonpos ht0]
          have ht_le : -t < ε₁ := by linarith [ht.1]
          have hε_mul : ε₁ * ‖B - A‖ ≤ δ := by
            dsimp only [ε₁]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            nlinarith [norm_nonneg (B - A)]
          exact (mul_le_mul_of_nonneg_right ht_le.le (norm_nonneg _)).trans hε_mul
      have hA_mem : hA.1.eigenvalues₀ j ∈ S :=
        Or.inl ⟨eFin j, by simp [IsHermitian.eigenvalues, eFin, j]⟩
      have hlo : sInf S ≤ hA.1.eigenvalues₀ j := csInf_le hS_comp.bddBelow hA_mem
      have hhi : hA.1.eigenvalues₀ j ≤ sSup S := le_csSup hS_comp.bddAbove hA_mem
      rw [abs_le] at hweyl
      exact ⟨by linarith, by linarith⟩
    · by_cases ht1 : 1 ≤ t
      · rw [heig_j]
        have hsub_mat : ((1 - t) • A + t • B) - B = (t - 1) • (B - A) := by
          ext p q; simp [Complex.real_smul]; ring
        have hweyl : |h_herm.eigenvalues₀ j - hB.1.eigenvalues₀ j| ≤ δ :=
          (h_herm.abs_eigenvalues₀_sub_le_norm hB.1 j).trans <| by
            rw [hsub_mat, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
            have ht_le : t - 1 < ε₁ := by linarith [ht.2]
            have hε_mul : ε₁ * ‖B - A‖ ≤ δ := by
              dsimp only [ε₁]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]
              nlinarith [norm_nonneg (B - A)]
            exact (mul_le_mul_of_nonneg_right ht_le.le (norm_nonneg _)).trans hε_mul
        have hB_mem : hB.1.eigenvalues₀ j ∈ S :=
          Or.inr ⟨eFin j, by simp [IsHermitian.eigenvalues, eFin, j]⟩
        have hlo : sInf S ≤ hB.1.eigenvalues₀ j := csInf_le hS_comp.bddBelow hB_mem
        have hhi : hB.1.eigenvalues₀ j ≤ sSup S := le_csSup hS_comp.bddAbove hB_mem
        rw [abs_le] at hweyl
        exact ⟨by linarith, by linarith⟩
      · push Not at ht0 ht1
        obtain ⟨hlo, hhi⟩ := eigenvalues_segment_mem_Icc hA.1 hB.1
          (fun k ↦ csInf_le hS_comp.bddBelow (Or.inl ⟨k, rfl⟩))
          (fun k ↦ le_csSup hS_comp.bddAbove (Or.inl ⟨k, rfl⟩))
          (fun k ↦ csInf_le hS_comp.bddBelow (Or.inr ⟨k, rfl⟩))
          (fun k ↦ le_csSup hS_comp.bddAbove (Or.inr ⟨k, rfl⟩))
          ht0.le ht1.le h_herm i
        exact ⟨by linarith, by linarith⟩

private lemma exists_eps_perturbation_mem_hermitianMatricesWithSpectrumIn {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) {t_vec : Fin n → ℝ} (ht : ∀ i, t_vec i ∈ U)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧
      diagonal (fun i ↦ (t_vec i : ℂ)) - ε • X ∈ hermitianMatricesWithSpectrumIn n U ∧
      diagonal (fun i ↦ (t_vec i : ℂ)) + ε • X ∈ hermitianMatricesWithSpectrumIn n U := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (t_vec i : ℂ))
  have hD_herm : D.IsHermitian := by ext i j; by_cases h : i = j <;> simp [D, h, eq_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, ⟨by ext i; exact Fin.elim0 i, ?_⟩, ⟨by ext i; exact Fin.elim0 i, ?_⟩⟩
    all_goals
      intro r hr; exfalso
      rw [spectrum.mem_iff] at hr
      exact hr (isUnit_of_subsingleton _)
  · have : NeZero n := ⟨hn.ne'⟩
    have hcomp : IsCompact (Set.range t_vec) := (Set.finite_range t_vec).isCompact
    have hsub : Set.range t_vec ⊆ U := by rintro _ ⟨i, rfl⟩; exact ht i
    obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hU_open hsub
    let ε : ℝ := δ / (2 * (‖X‖ + 1))
    have hden : 0 < 2 * (‖X‖ + 1) := by positivity
    have hε : 0 < ε := div_pos hδ hden
    have hεX : ε * ‖X‖ < δ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg X]
    have hpert : ∀ s : ℝ, |s| ≤ ε →
        D + s • X ∈ hermitianMatricesWithSpectrumIn n U := by
      intro s hs
      have h_herm : (D + s • X).IsHermitian := hD_herm.add (isHermitian_smul_real hX s)
      refine ⟨h_herm, fun r hr ↦ hthick ?_⟩
      rw [h_herm.spectrum_real_eq_range_eigenvalues] at hr
      obtain ⟨i, rfl⟩ := hr
      let eFin : Fin (Fintype.card (Fin n)) ≃ Fin n :=
        Fintype.equivOfCardEq (by simp [Fintype.card_fin])
      let j : Fin (Fintype.card (Fin n)) := eFin.symm i
      have heig_j : h_herm.eigenvalues i = h_herm.eigenvalues₀ j := rfl
      rw [heig_j, Metric.mem_thickening_iff]
      have hD_eig : hD_herm.eigenvalues₀ j ∈ Set.range t_vec := by
        have hmem := hD_herm.eigenvalues_mem_spectrum_real (eFin j)
        rw [spectrum_diagonal_real] at hmem
        simpa [IsHermitian.eigenvalues, eFin, j] using hmem
      refine ⟨hD_herm.eigenvalues₀ j, hD_eig, ?_⟩
      rw [Real.dist_eq]
      have hsub_mat : (D + s • X) - D = s • X := by abel
      have hweyl : |h_herm.eigenvalues₀ j - hD_herm.eigenvalues₀ j| ≤ ε * ‖X‖ :=
        (h_herm.abs_eigenvalues₀_sub_le_norm hD_herm j).trans <| by
          rw [hsub_mat, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hs (norm_nonneg X)
      exact lt_of_le_of_lt hweyl hεX
    refine ⟨ε, hε, ?_, ?_⟩
    · simpa [sub_eq_add_neg, neg_smul] using hpert (-ε) (by rw [abs_neg, abs_of_pos hε])
    · exact hpert ε (by rw [abs_of_pos hε])

private lemma hasDerivAt_affine_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • A + s • B) (B - A) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ A + s • (B - A)) (B - A) t := by
    simpa using ((hasDerivAt_id t).smul_const (B - A)).const_add A
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only; rw [sub_smul, one_smul, smul_sub]; abel)

private lemma contDiffOn_affine_matrix {n : ℕ} (k : WithTop ℕ∞) (s : Set ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ContDiffOn ℝ k (fun t : ℝ ↦ (1 - t) • A + t • B) s := by
  fun_prop

private lemma posSemidef_firstDividedDiffMatrix_of_isOperatorMonotoneOrderOn {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hmono : IsOperatorMonotoneOrderOn n U f)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ U) :
    (firstDividedDiffMatrix f t).PosSemidef := by
  rw [posSemidef_iff_real_map]
  have h_herm : ((firstDividedDiffMatrix f t).map Complex.ofReal).IsHermitian := by
    ext i j; simp [firstDividedDiffMatrix_apply, firstDividedDiff_comm]
  refine posSemidef_of_re_dotProduct_nonneg h_herm fun x ↦ ?_
  let xx : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ x i * star (x j)
  have hxx_psd : xx.PosSemidef := by
    let c : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ x i
    have heq_xx : xx = c * cᴴ := by ext i j; simp [xx, c, Matrix.mul_apply]
    rw [heq_xx]; exact posSemidef_self_mul_conjTranspose c
  obtain ⟨ε₂, hε₂, hA_mem, hB_mem⟩ :=
    exists_eps_perturbation_mem_hermitianMatricesWithSpectrumIn hU_open ht hxx_psd.isHermitian
  obtain ⟨ε_seg, hε_seg, hseg_AB⟩ :=
    exists_eps_segment_mem_hermitianMatricesWithSpectrumIn hU_open hU_conv hA_mem hB_mem
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (t i : ℂ))
  let A : Matrix (Fin n) (Fin n) ℂ := D - ε₂ • xx
  let B : Matrix (Fin n) (Fin n) ℂ := D + ε₂ • xx
  let γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (1 - s) • A + s • B
  have hγ_mem : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ hermitianMatricesWithSpectrumIn n U := fun s hs ↦
    hseg_AB s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγ_cd : ContDiffOn ℝ 1 γ (Ioo 0 1) := contDiffOn_affine_matrix 1 (Ioo 0 1) A B
  have hγ_half : γ (1 / 2 : ℝ) = D := by
    simp only [γ, A, B]; ext i j; simp [Complex.real_smul]; ring
  have hγ'_half : deriv γ (1 / 2 : ℝ) = (2 * ε₂ : ℝ) • xx := by
    rw [(hasDerivAt_affine_matrix A B (1 / 2)).deriv]
    simp only [A, B]; ext i j; simp [Complex.real_smul]; ring
  classical
  let Umat : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦
    if hs : s = (1 / 2 : ℝ) then 1 else
      if h : s ∈ Ioo (0 : ℝ) 1 then (hγ_mem s h).1.eigenvectorUnitary else 1
  let lam : ℝ → Fin n → ℝ := fun s ↦
    if hs : s = (1 / 2 : ℝ) then t else
      if h : s ∈ Ioo (0 : ℝ) 1 then (hγ_mem s h).1.eigenvalues else 0
  have hUmat : ∀ s ∈ Ioo (0 : ℝ) 1, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    intro s hs
    by_cases hs2 : s = 1 / 2
    · simp [Umat, hs2]
    · simp only [Umat, hs2, ↓reduceDIte, hs]; exact (hγ_mem s hs).1.eigenvectorUnitary.2
  have hdiag : ∀ s ∈ Ioo (0 : ℝ) 1,
      γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ := by
    intro s hs
    by_cases hs2 : s = 1 / 2
    · subst hs2; rw [hγ_half]; simp [Umat, lam, D]
    · simp only [Umat, lam, hs2, ↓reduceDIte, hs]; exact (hγ_mem s hs).1.spectral_theorem
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hchain := deriv_cfc_comp hU_open hU_conv hf hγ_cd (fun s hs ↦ (hγ_mem s hs).1)
    (fun s hs ↦ (hγ_mem s hs).2) hUmat hdiag hhalf_mem
  have hU_half : Umat (1 / 2) = 1 := by simp [Umat]
  have hlam_half : lam (1 / 2) = t := by simp [lam]
  rw [hU_half, hlam_half, hγ'_half] at hchain
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hchain
  let y : Fin n → ℂ := fun _ ↦ 1
  have hB_sub_A : B - A = (2 * ε₂ : ℝ) • xx := by
    simp only [A, B]; ext i j; simp [Complex.real_smul]; ring
  have hγ_mono : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ∈ Ioo (0 : ℝ) 1 → s₂ ∈ Ioo (0 : ℝ) 1 → s₁ ≤ s₂ →
      cfc f (γ s₁) ≤ cfc f (γ s₂) := by
    intro s₁ s₂ hs₁ hs₂ hsle
    refine hmono (hγ_mem s₁ hs₁).1 (hγ_mem s₂ hs₂).1 (hγ_mem s₁ hs₁).2 (hγ_mem s₂ hs₂).2 ?_
    rw [Matrix.le_iff]
    have hdiff_γ : γ s₂ - γ s₁ = ((s₂ - s₁) * (2 * ε₂)) • xx := by
      have hlin : ((1 - s₂) • A + s₂ • B) - ((1 - s₁) • A + s₁ • B) = (s₂ - s₁) • (B - A) := by
        ext i j; simp [Complex.real_smul]; ring
      rw [show γ s₂ - γ s₁ = ((1 - s₂) • A + s₂ • B) - ((1 - s₁) • A + s₁ • B) from rfl,
        hlin, hB_sub_A, smul_smul]
    rw [hdiff_γ]
    exact hxx_psd.smul (mul_nonneg (sub_nonneg.mpr hsle) (by positivity))
  let g : ℝ → ℝ := fun s ↦ quadFormCLM y (cfc f (γ s))
  have hg_mono : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, g (1 / 2) ≤ g s := by
    intro s hs
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hpsd_diff : (cfc f (γ s) - cfc f (γ (1 / 2))).PosSemidef :=
      Matrix.le_iff.mp (hγ_mono hhalf_mem hsI hs.1.le)
    have hre := hpsd_diff.re_dotProduct_nonneg y
    simp only [g, quadFormCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      sub_mulVec, dotProduct_sub, map_sub] at hre ⊢
    linarith
  have hcfc_diff : DifferentiableAt ℝ (fun s ↦ cfc f (γ s)) (1 / 2) :=
    ((contDiffOn_one_cfc_comp hU_open hU_conv hf hγ_cd (fun s hs ↦ (hγ_mem s hs).1)
      (fun s hs ↦ (hγ_mem s hs).2)).differentiableOn one_ne_zero _ hhalf_mem).differentiableAt
      (isOpen_Ioo.mem_nhds hhalf_mem)
  have hg_hd : HasDerivAt g (quadFormCLM y (deriv (fun s ↦ cfc f (γ s)) (1 / 2))) (1 / 2) :=
    (quadFormCLM y).hasFDerivAt.comp_hasDerivAt (1 / 2) hcfc_diff.hasDerivAt
  have hg'_nonneg : 0 ≤ quadFormCLM y (deriv (fun s ↦ cfc f (γ s)) (1 / 2)) := by
    refine ge_of_tendsto hg_hd.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
    rw [smul_eq_mul, inv_mul_eq_div]
    have hh_mem : 1 / 2 + h ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    exact div_nonneg (sub_nonneg.mpr (hg_mono (1 / 2 + h) hh_mem)) hh.1.le
  rw [hchain] at hg'_nonneg
  have hquad_eq : quadFormCLM y (((firstDividedDiffMatrix f t).map Complex.ofReal) ⊙
        ((2 * ε₂ : ℝ) • xx)) =
      (2 * ε₂) * RCLike.re (star x ⬝ᵥ
        (((firstDividedDiffMatrix f t).map Complex.ofReal) *ᵥ x)) := by
    have hsmul_had : ((firstDividedDiffMatrix f t).map Complex.ofReal) ⊙ ((2 * ε₂ : ℝ) • xx) =
        (2 * ε₂ : ℝ) • (((firstDividedDiffMatrix f t).map Complex.ofReal) ⊙ xx) := by
      ext i j; simp [Complex.real_smul, mul_left_comm]
    rw [hsmul_had, (quadFormCLM y).map_smul, smul_eq_mul]
    congr 1
    change RCLike.re (star y ⬝ᵥ ((((firstDividedDiffMatrix f t).map Complex.ofReal) ⊙ xx) *ᵥ y)) =
      RCLike.re (star x ⬝ᵥ (((firstDividedDiffMatrix f t).map Complex.ofReal) *ᵥ x))
    congr 1
    simp only [dotProduct, mulVec, Matrix.hadamard_apply, map_apply,
      firstDividedDiffMatrix_apply, xx, y, of_apply, Pi.star_apply, star_one, one_mul, mul_one,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [firstDividedDiff_comm f (t j) (t i)]; ring
  rw [hquad_eq] at hg'_nonneg
  exact nonneg_of_mul_nonneg_right hg'_nonneg (by positivity)

private lemma isOperatorMonotoneOrderOn_of_posSemidef_firstDividedDiffMatrix {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U)
    (hpsd : ∀ t : Fin n → ℝ, (∀ i, t i ∈ U) → (firstDividedDiffMatrix f t).PosSemidef) :
    IsOperatorMonotoneOrderOn n U f := by
  intro A B hA_herm hB_herm hA_spec hB_spec hAB
  obtain ⟨ε₁, hε₁, hseg⟩ := exists_eps_segment_mem_hermitianMatricesWithSpectrumIn
    hU_open hU_conv ⟨hA_herm, hA_spec⟩ ⟨hB_herm, hB_spec⟩
  let γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ (1 - t) • A + t • B
  have hγ_cd : ContDiffOn ℝ 1 γ (Ioo (-ε₁) (1 + ε₁)) :=
    contDiffOn_affine_matrix 1 (Ioo (-ε₁) (1 + ε₁)) A B
  have hcfc_cd := contDiffOn_one_cfc_comp hU_open hU_conv hf hγ_cd
    (fun t ht ↦ (hseg t ht).1) (fun t ht ↦ (hseg t ht).2)
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε₁) (1 + ε₁) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBA_psd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hderiv_psd : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (fun s ↦ cfc f (γ s)) t).PosSemidef := by
    intro t ht
    classical
    have ht_mem : t ∈ Ioo (-ε₁) (1 + ε₁) := hIcc_sub ht
    let Umat : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦
      if hs : s ∈ Ioo (-ε₁) (1 + ε₁) then (hseg s hs).1.eigenvectorUnitary else 1
    let lam : ℝ → Fin n → ℝ := fun s ↦
      if hs : s ∈ Ioo (-ε₁) (1 + ε₁) then (hseg s hs).1.eigenvalues else 0
    have hUmat : ∀ s ∈ Ioo (-ε₁) (1 + ε₁), Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
      fun s hs ↦ by
        dsimp only [Umat]; rw [dite_eq_left hs]; exact (hseg s hs).1.eigenvectorUnitary.2
    have hdiag : ∀ s ∈ Ioo (-ε₁) (1 + ε₁),
        γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ := fun s hs ↦ by
      dsimp only [Umat, lam]; rw [dite_eq_left hs, dite_eq_left hs]
      exact (hseg s hs).1.spectral_theorem
    rw [deriv_cfc_comp hU_open hU_conv hf hγ_cd (fun s hs ↦ (hseg s hs).1)
      (fun s hs ↦ (hseg s hs).2) hUmat hdiag ht_mem, (hasDerivAt_affine_matrix A B t).deriv]
    have hlam_U : ∀ i, lam t i ∈ U := fun i ↦ by
      dsimp only [lam]; rw [dite_eq_left ht_mem]
      exact (hseg t ht_mem).2 ((hseg t ht_mem).1.eigenvalues_mem_spectrum_real i)
    have hdd_psd : ((firstDividedDiffMatrix f (lam t)).map Complex.ofReal).PosSemidef :=
      posSemidef_iff_real_map.mp (hpsd (lam t) hlam_U)
    have hconj_psd : ((Umat t)ᴴ * (B - A) * Umat t).PosSemidef :=
      hBA_psd.conjTranspose_mul_mul_same (Umat t)
    simpa using (posSemidef_hadamard hdd_psd hconj_psd).conjTranspose_mul_mul_same (Umat t)ᴴ
  rw [Matrix.le_iff]
  have hcfcA_herm : (cfc f A).IsHermitian := cfc_predicate (p := IsSelfAdjoint) f A
  have hcfcB_herm : (cfc f B).IsHermitian := cfc_predicate (p := IsSelfAdjoint) f B
  refine posSemidef_of_re_dotProduct_nonneg (hcfcB_herm.sub hcfcA_herm) fun x ↦ ?_
  let φ : ℝ → ℝ := fun t ↦ quadFormCLM x (cfc f (γ t))
  have hφ_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (quadFormCLM x (deriv (fun s ↦ cfc f (γ s)) t)) t := fun t ht ↦ by
    have ht_mem : t ∈ Ioo (-ε₁) (1 + ε₁) := hIcc_sub ht
    have hd := (hcfc_cd.differentiableOn one_ne_zero t ht_mem).differentiableAt
      (isOpen_Ioo.mem_nhds ht_mem)
    exact (quadFormCLM x).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have hφ_mono : MonotoneOn φ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hφ_diff t (interior_subset ht)).deriv]
    exact (hderiv_psd t (interior_subset ht)).re_dotProduct_nonneg x
  have h01 : φ 0 ≤ φ 1 := hφ_mono (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hγ0 : γ 0 = A := by simp [γ]
  have hγ1 : γ 1 = B := by simp [γ]
  simp only [φ, hγ0, hγ1] at h01
  have hsub_quad : RCLike.re (star x ⬝ᵥ ((cfc f B - cfc f A) *ᵥ x)) =
      quadFormCLM x (cfc f B) - quadFormCLM x (cfc f A) := by
    simp [quadFormCLM, sub_mulVec, dotProduct_sub]
  rw [hsub_quad]; linarith

/-- **Löwner's divided-difference matrix characterization (open convex domain)**: a `C¹` function
`f : ℝ → ℝ` on an open convex set `U ⊆ ℝ` is operator monotone of order `n` on `U` if and only if
`firstDividedDiffMatrix f t` is positive semidefinite for every `t : Fin n → ℝ` with entries in
`U`. -/
theorem isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix_of_isOpen {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) :
    IsOperatorMonotoneOrderOn n U f ↔
      ∀ t : Fin n → ℝ, (∀ i, t i ∈ U) → (firstDividedDiffMatrix f t).PosSemidef :=
  ⟨fun hmono _ ht ↦
      posSemidef_firstDividedDiffMatrix_of_isOperatorMonotoneOrderOn hU_open hU_conv hf hmono ht,
    isOperatorMonotoneOrderOn_of_posSemidef_firstDividedDiffMatrix hU_open hU_conv hf⟩

/-- **Löwner's divided-difference matrix characterization on `(a, b)`**: a `C¹` function
`f : ℝ → ℝ` on `(a, b)` is operator monotone of order `n` on `(a, b)` if and only if
`[Δf(t_i, t_j)]_{i,j=1}^n ≥ 0` for all `t_1, …, t_n ∈ (a, b)`. -/
theorem isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix {n : ℕ} {a b : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioo a b)) :
    IsOperatorMonotoneOrderOn n (Ioo a b) f ↔
      ∀ t : Fin n → ℝ, (∀ i, t i ∈ Ioo a b) → (firstDividedDiffMatrix f t).PosSemidef :=
  isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix_of_isOpen
    isOpen_Ioo (convex_Ioo a b) hf

private lemma nonneg_deriv_deriv_of_convexOn_Ioo {c d : ℝ} {φ : ℝ → ℝ}
    (hφ_conv : ConvexOn ℝ (Ioo c d) φ) (hφ_cd : ContDiffOn ℝ 2 φ (Ioo c d))
    {t : ℝ} (ht : t ∈ Ioo c d) :
    0 ≤ deriv (deriv φ) t := by
  have hφ1 : ContDiffOn ℝ 1 φ (Ioo c d) := hφ_cd.of_le (by norm_num)
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) (Ioo c d) := hφ_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hmono : MonotoneOn (deriv φ) (Ioo c d) :=
    hφ_conv.monotoneOn_deriv fun s hs ↦
      (hφ1.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((hφ'_cd.differentiableOn one_ne_zero t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  refine ge_of_tendsto hd2.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
  rw [smul_eq_mul, inv_mul_eq_div]
  have hth : t + h ∈ Ioo c d := ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
  exact div_nonneg (sub_nonneg.mpr (hmono ht hth (by linarith [hh.1]))) hh.1.le

/-- **Second derivative positivity along Hermitian segments (open convex domain)**: if `f` is `C²`
and operator convex of order `n` on an open convex set `U ⊆ ℝ`, and `A, B` are `n × n` Hermitian
matrices with spectra in `U`, then `(f ∘ γ)''(t) ≥ 0` for all `t ∈ (0, 1)` where
`γ(t) = (1 - t) • A + t • B`. -/
theorem posSemidef_iteratedDeriv_two_cfc_segment_of_isOpen {n : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hf_conv : IsOperatorConvexOrderOn n U f) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hA_spec : spectrum ℝ A ⊆ U) (hB_spec : spectrum ℝ B ⊆ U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (iteratedDeriv 2 (fun s : ℝ ↦ cfc f ((1 - s) • A + s • B)) t).PosSemidef := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  let γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (1 - s) • A + s • B
  obtain ⟨ε_seg, hε_seg, hseg_AB⟩ := exists_eps_segment_mem_hermitianMatricesWithSpectrumIn
    hU_open hU_conv ⟨hA_herm, hA_spec⟩ ⟨hB_herm, hB_spec⟩
  have hγ_mem : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ hermitianMatricesWithSpectrumIn n U := fun s hs ↦
    hseg_AB s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγ_cd2 : ContDiffOn ℝ 2 γ (Ioo 0 1) := contDiffOn_affine_matrix 2 (Ioo 0 1) A B
  have hcfc_cd2 := contDiffOn_two_cfc_comp hU_open hU_conv hf hγ_cd2
    (fun s hs ↦ (hγ_mem s hs).1) (fun s hs ↦ (hγ_mem s hs).2)
  have hcfc_cd1 : ContDiffOn ℝ 1 (fun s ↦ cfc f (γ s)) (Ioo 0 1) := hcfc_cd2.of_le (by norm_num)
  have hcfc'_cd1 : ContDiffOn ℝ 1 (deriv (fun s ↦ cfc f (γ s))) (Ioo 0 1) :=
    hcfc_cd2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hcfc_herm : ∀ s ∈ Ioo (0 : ℝ) 1, (cfc f (γ s)).IsHermitian := fun s _ ↦
    cfc_predicate (p := IsSelfAdjoint) f (γ s)
  have hd1_herm : ∀ s ∈ Ioo (0 : ℝ) 1, (deriv (fun u ↦ cfc f (γ u)) s).IsHermitian :=
    fun s hs ↦ isHermitian_deriv_of_Ioo (hcfc_cd1.differentiableOn one_ne_zero) hcfc_herm hs
  have hd2_herm : (deriv (deriv (fun s ↦ cfc f (γ s))) t).IsHermitian :=
    isHermitian_deriv_of_Ioo (hcfc'_cd1.differentiableOn one_ne_zero) hd1_herm ht
  refine posSemidef_of_re_dotProduct_nonneg hd2_herm fun x ↦ ?_
  let φ : ℝ → ℝ := fun s ↦ quadFormCLM x (cfc f (γ s))
  have hφ_cd2 : ContDiffOn ℝ 2 φ (Ioo 0 1) := (quadFormCLM x).contDiff.comp_contDiffOn hcfc_cd2
  have hφ_conv : ConvexOn ℝ (Ioo 0 1) φ := by
    refine ⟨convex_Ioo 0 1, fun s₁ hs₁ s₂ hs₂ α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul]
    have hseg_eq : (1 - (α * s₁ + β * s₂)) • A + (α * s₁ + β * s₂) • B =
        α • γ s₁ + β • γ s₂ := by
      have h1 : 1 - (α * s₁ + β * s₂) = α * (1 - s₁) + β * (1 - s₂) := by linarith
      simp only [γ, h1, add_smul, smul_add, smul_smul]; abel
    have hmat_le : cfc f (γ (α * s₁ + β * s₂)) ≤ α • cfc f (γ s₁) + β • cfc f (γ s₂) := by
      change cfc f ((1 - (α * s₁ + β * s₂)) • A + (α * s₁ + β * s₂) • B) ≤ _
      rw [hseg_eq]
      have h1ml : 1 - α = β := by linarith
      simpa [h1ml] using hf_conv (hγ_mem s₁ hs₁).1 (hγ_mem s₂ hs₂).1
        (hγ_mem s₁ hs₁).2 (hγ_mem s₂ hs₂).2 ⟨hα, by linarith⟩
    have hpsd := (Matrix.le_iff.mp hmat_le).re_dotProduct_nonneg x
    have hlin : quadFormCLM x (α • cfc f (γ s₁) + β • cfc f (γ s₂) - cfc f (γ (α * s₁ + β * s₂))) =
        α * φ s₁ + β * φ s₂ - φ (α * s₁ + β * s₂) := by
      simp [φ, sub_eq_add_neg]
    change 0 ≤ quadFormCLM x _ at hpsd
    linarith
  have hφ_d1 : deriv φ =ᶠ[𝓝 t] fun s ↦ quadFormCLM x (deriv (fun u ↦ cfc f (γ u)) s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hd_s := (hcfc_cd1.differentiableOn one_ne_zero s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs)
    exact ((quadFormCLM x).hasFDerivAt.comp_hasDerivAt s hd_s.hasDerivAt).deriv
  have hd2_s := (hcfc'_cd1.differentiableOn one_ne_zero t ht).differentiableAt
    (isOpen_Ioo.mem_nhds ht)
  have hφ_d2 : deriv (deriv φ) t = quadFormCLM x (deriv (deriv (fun s ↦ cfc f (γ s))) t) := by
    rw [hφ_d1.deriv_eq]
    exact ((quadFormCLM x).hasFDerivAt.comp_hasDerivAt t hd2_s.hasDerivAt).deriv
  change 0 ≤ quadFormCLM x (deriv (deriv (fun s ↦ cfc f (γ s))) t)
  rw [← hφ_d2]
  exact nonneg_deriv_deriv_of_convexOn_Ioo hφ_conv hφ_cd2 ht

/-- **Second derivative positivity along Hermitian segments on `(a, b)`**: open-interval
specialization of `posSemidef_iteratedDeriv_two_cfc_segment_of_isOpen`. -/
theorem posSemidef_iteratedDeriv_two_cfc_segment {n : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hf_conv : IsOperatorConvexOrderOn n (Ioo a b) f)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hA_spec : spectrum ℝ A ⊆ Ioo a b) (hB_spec : spectrum ℝ B ⊆ Ioo a b)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (iteratedDeriv 2 (fun s : ℝ ↦ cfc f ((1 - s) • A + s • B)) t).PosSemidef :=
  posSemidef_iteratedDeriv_two_cfc_segment_of_isOpen isOpen_Ioo (convex_Ioo a b) hf hf_conv
    hA_herm hB_herm hA_spec hB_spec ht

private noncomputable def arrowPerturbation {n : ℕ} (k₀ : Fin n) (L : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i = k₀ ∧ j = k₀ then (L : ℂ) else if i = k₀ ∨ j = k₀ then 1 else 0

private lemma isHermitian_arrowPerturbation {n : ℕ} (k₀ : Fin n) (L : ℝ) :
    (arrowPerturbation k₀ L).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, arrowPerturbation, of_apply]
  by_cases hij : j = k₀ ∧ i = k₀
  · obtain ⟨rfl, rfl⟩ := hij; simp
  · have hji : ¬(i = k₀ ∧ j = k₀) := fun h ↦ hij ⟨h.2, h.1⟩
    simp only [hij, hji, ↓reduceIte]
    by_cases hor : j = k₀ ∨ i = k₀
    · simp [hor, hor.symm]
    · have hor' : ¬(i = k₀ ∨ j = k₀) := fun h ↦ hor h.symm
      simp [hor, hor']

private lemma arrowPerturbation_quadForm_term_eq {n : ℕ} (f : ℝ → ℝ) (t : Fin n → ℝ)
    (k₀ : Fin n) {L ε : ℝ} (hL : 0 < L) (x : Fin n → ℂ) (k : Fin n) :
    let X := arrowPerturbation k₀ L
    let y : Fin n → ℂ := fun i ↦ if i = k₀ then x k₀ / (L : ℂ) else x i
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ secondDividedDiff f (t i) (t j) (t k₀)
    star y ⬝ᵥ (((Matrix.of fun i j ↦ (secondDividedDiff f (t i) (t j) (t k) : ℂ)) ⊙
      (Matrix.of fun i j ↦ (((2 * ε : ℝ) • X) i k) *
        star (((2 * ε : ℝ) • X) j k))) *ᵥ y) =
      if k = k₀ then ((4 * ε ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x))
      else ((4 * ε ^ 2 : ℝ) : ℂ) * ((secondDividedDiff f (t k₀) (t k₀) (t k) : ℂ) *
        (star (x k₀ / (L : ℂ)) * (x k₀ / (L : ℂ)))) := by
  intro X y M
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc2 : star ((2 * ε : ℂ)) = 2 * (ε : ℂ) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat, mul_comm]
  have hterm_y : ∀ m i : Fin n, (((2 * ε : ℝ) • X) i m) * y i =
      (2 * ε : ℂ) * (if m = k₀ then x i else if i = k₀ then x k₀ / (L : ℂ) else 0) := by
    intro m i
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      X, arrowPerturbation, y, of_apply]
    by_cases hm : m = k₀
    · rw [hm]
      by_cases hi : i = k₀
      · rw [hi]; simp only [and_self, ↓reduceIte]; rw [mul_assoc, mul_div_cancel₀ _ hL_ne]
      · simp [hi]
    · by_cases hi : i = k₀
      · rw [hi]; simp [hm]
      · simp [hm, hi]
  have hterm_entry : ∀ m i j : Fin n,
      star (y i) * ((secondDividedDiff f (t i) (t j) (t m) : ℂ) *
        ((((2 * ε : ℝ) • X) i m) * star (((2 * ε : ℝ) • X) j m)) * y j) =
      (secondDividedDiff f (t i) (t j) (t m) : ℂ) *
        (star (((2 * ε : ℝ) • X) i m * y i) * (((2 * ε : ℝ) • X) j m * y j)) := by
    intro m i j
    have hreal_entry : ∀ p : Fin n, star (((2 * ε : ℝ) • X) p m) = (((2 * ε : ℝ) • X) p m) := by
      intro p; simp only [Matrix.smul_apply, Complex.real_smul, X, arrowPerturbation, of_apply]
      by_cases h1 : p = k₀ ∧ m = k₀
      · simp [h1, hc2]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p = k₀ ∨ m = k₀ <;> simp [h2, Complex.conj_ofReal]
    rw [star_mul', hreal_entry i, hreal_entry j]; ring
  by_cases hk : k = k₀
  · rw [hk]
    simp only [↓reduceIte, dotProduct, mulVec, Matrix.hadamard_apply, of_apply, map_apply, M,
      Pi.star_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm_entry k₀ i j, hterm_y k₀ i, hterm_y k₀ j]
    simp only [↓reduceIte]; rw [star_mul', hc2]; push_cast; ring
  · simp only [hk, ↓reduceIte, dotProduct, mulVec, Matrix.hadamard_apply, of_apply, Pi.star_apply]
    have hisum : ∀ i : Fin n, star (y i) * ∑ j : Fin n,
          (secondDividedDiff f (t i) (t j) (t k) : ℂ) *
            ((((2 * ε : ℝ) • X) i k) * star (((2 * ε : ℝ) • X) j k)) * y j =
        if i = k₀ then ((4 * ε ^ 2 : ℝ) : ℂ) * ((secondDividedDiff f (t k₀) (t k₀) (t k) : ℂ) *
          (star (x k₀ / (L : ℂ)) * (x k₀ / (L : ℂ)))) else 0 := by
      intro i; rw [Finset.mul_sum]
      have hjsum : ∀ j : Fin n, star (y i) * ((secondDividedDiff f (t i) (t j) (t k) : ℂ) *
            ((((2 * ε : ℝ) • X) i k) * star (((2 * ε : ℝ) • X) j k)) * y j) =
          if i = k₀ ∧ j = k₀ then ((4 * ε ^ 2 : ℝ) : ℂ) *
            ((secondDividedDiff f (t k₀) (t k₀) (t k) : ℂ) *
              (star (x k₀ / (L : ℂ)) * (x k₀ / (L : ℂ)))) else 0 := by
        intro j; rw [hterm_entry k i j, hterm_y k i, hterm_y k j]; simp only [hk, ↓reduceIte]
        by_cases hi : i = k₀
        · rw [hi]
          by_cases hj : j = k₀
          · rw [hj]; simp only [and_self, ↓reduceIte]; rw [star_mul', hc2]; push_cast; ring
          · simp [hj]
        · simp [hi]
      simp_rw [hjsum]; by_cases hi : i = k₀ <;> simp [hi]
    simp_rw [hisum]; simp

private lemma arrowPerturbation_quadForm_eq {n : ℕ} (f : ℝ → ℝ) (t : Fin n → ℝ)
    (k₀ : Fin n) {L ε : ℝ} (hL : 0 < L) (x : Fin n → ℂ) :
    let X := arrowPerturbation k₀ L
    let y : Fin n → ℂ := fun i ↦ if i = k₀ then x k₀ / (L : ℂ) else x i
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ secondDividedDiff f (t i) (t j) (t k₀)
    RCLike.re (star y ⬝ᵥ (((2 : ℂ) • ∑ k : Fin n,
      (Matrix.of fun i j ↦ (secondDividedDiff f (t i) (t j) (t k) : ℂ)) ⊙
        (Matrix.of fun i j ↦ (((2 * ε : ℝ) • X) i k) * star (((2 * ε : ℝ) • X) j k))) *ᵥ y)) =
      (8 * ε ^ 2) * (RCLike.re (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x)) +
        (∑ k ∈ Finset.univ.erase k₀, secondDividedDiff f (t k₀) (t k₀) (t k)) *
          (‖x k₀‖ ^ 2 / L ^ 2)) := by
  intro X y M
  have hsum_split : star y ⬝ᵥ (((2 : ℂ) • ∑ k : Fin n,
        (Matrix.of fun i j ↦ (secondDividedDiff f (t i) (t j) (t k) : ℂ)) ⊙
          (Matrix.of fun i j ↦ (((2 * ε : ℝ) • X) i k) * star (((2 * ε : ℝ) • X) j k))) *ᵥ y) =
      ((8 * ε ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x) +
        ∑ k ∈ Finset.univ.erase k₀, (secondDividedDiff f (t k₀) (t k₀) (t k) : ℂ) *
          (star (x k₀ / (L : ℂ)) * (x k₀ / (L : ℂ)))) := by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀),
      arrowPerturbation_quadForm_term_eq f t k₀ hL x k₀]
    simp only [↓reduceIte]
    have herase : ∑ k ∈ Finset.univ.erase k₀,
          star y ⬝ᵥ (((Matrix.of fun i j ↦ (secondDividedDiff f (t i) (t j) (t k) : ℂ)) ⊙
            (Matrix.of fun i j ↦ (((2 * ε : ℝ) • X) i k) *
              star (((2 * ε : ℝ) • X) j k))) *ᵥ y) =
        ((4 * ε ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.univ.erase k₀,
          (secondDividedDiff f (t k₀) (t k₀) (t k) : ℂ) *
            (star (x k₀ / (L : ℂ)) * (x k₀ / (L : ℂ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [arrowPerturbation_quadForm_term_eq f t k₀ hL x k,
        ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [herase]; push_cast; ring
  have hnorm_div : star (x k₀ / (L : ℂ)) * (x k₀ / (L : ℂ)) =
      ((‖x k₀‖ ^ 2 / L ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL]
    push_cast; rw [div_pow]; rfl
  simp_rw [hnorm_div, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at hsum_split
  have hre_mul : ∀ z : ℂ, RCLike.re (((8 * ε ^ 2 : ℝ) : ℂ) * z) = (8 * ε ^ 2) * RCLike.re z :=
    fun z ↦ Complex.re_ofReal_mul (8 * ε ^ 2) z
  rw [hsum_split, hre_mul, map_add]; congr 2

/-- **Positivity of second divided-difference matrices for operator convex functions (open convex
domain)**: if `f` is `C²` and operator convex of order `n` on an open convex set `U ⊆ ℝ`, then for
every `t : Fin n → ℝ` with entries in `U` and every index `k₀ : Fin n`, the matrix
`[Δ²f(t_i, t_j, t_{k₀})]_{i,j=1}^n` is positive semidefinite. -/
theorem posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn_of_isOpen {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hf_conv : IsOperatorConvexOrderOn n U f)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ U) (k₀ : Fin n) :
    (Matrix.of fun i j : Fin n ↦ secondDividedDiff f (t i) (t j) (t k₀)).PosSemidef := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n ↦ secondDividedDiff f (t i) (t j) (t k₀)
  rw [posSemidef_iff_real_map]
  have hM_herm : (M.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, map_apply, of_apply, M, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (secondDividedDiff_comm_left hU_open hU_conv hf (ht j) (ht i)
      (ht k₀))
  refine posSemidef_of_re_dotProduct_nonneg hM_herm fun x ↦ ?_
  suffices hbound : ∀ L : ℝ, 0 < L →
      0 ≤ RCLike.re (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x)) +
        (∑ k ∈ Finset.univ.erase k₀, secondDividedDiff f (t k₀) (t k₀) (t k)) *
          (‖x k₀‖ ^ 2 / L ^ 2) by
    let C : ℝ := ∑ k ∈ Finset.univ.erase k₀, secondDividedDiff f (t k₀) (t k₀) (t k)
    let R : ℝ := RCLike.re (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x))
    by_contra hneg; push Not at hneg
    have hpos_negR : 0 < -R := neg_pos.mpr hneg
    let B : ℝ := max (|C| * ‖x k₀‖ ^ 2) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let L : ℝ := Real.sqrt (2 * B / (-R)) + 1
    have hL_pos : 0 < L := by positivity
    have hL_gt : Real.sqrt (2 * B / (-R)) < L := by dsimp only [L]; linarith
    have hL_sq : 2 * B / (-R) < L ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_lt
        (pow_lt_pow_left₀ hL_gt (Real.sqrt_nonneg _) two_ne_zero)
    have hterm_le : C * (‖x k₀‖ ^ 2 / L ^ 2) ≤ B / L ^ 2 := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans (le_max_left _ _)
    have hBL_lt : B / L ^ 2 < (-R) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ hpos_negR).mp hL_sq; nlinarith
    have h0 := hbound L hL_pos
    change 0 ≤ R + C * (‖x k₀‖ ^ 2 / L ^ 2) at h0; linarith
  intro L hL
  let X : Matrix (Fin n) (Fin n) ℂ := arrowPerturbation k₀ L
  have hX_herm : X.IsHermitian := isHermitian_arrowPerturbation k₀ L
  obtain ⟨ε, hε, hA_mem, hB_mem⟩ :=
    exists_eps_perturbation_mem_hermitianMatricesWithSpectrumIn hU_open ht hX_herm
  obtain ⟨ε_seg, hε_seg, hseg_AB⟩ :=
    exists_eps_segment_mem_hermitianMatricesWithSpectrumIn hU_open hU_conv hA_mem hB_mem
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (t i : ℂ))
  let A : Matrix (Fin n) (Fin n) ℂ := D - ε • X
  let B : Matrix (Fin n) (Fin n) ℂ := D + ε • X
  let γ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (1 - s) • A + s • B
  have hγ_mem : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ hermitianMatricesWithSpectrumIn n U := fun s hs ↦
    hseg_AB s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hpsd_seg := posSemidef_iteratedDeriv_two_cfc_segment_of_isOpen hU_open hU_conv hf hf_conv
    hA_mem.1 hB_mem.1 hA_mem.2 hB_mem.2 hhalf_mem
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hpsd_seg
  have hγ_cd2 : ContDiffOn ℝ 2 γ (Ioo 0 1) := contDiffOn_affine_matrix 2 (Ioo 0 1) A B
  have hγ_half : γ (1 / 2 : ℝ) = D := by
    simp only [γ, A, B]; ext i j; simp [Complex.real_smul]; ring
  have hγ'_eq : ∀ s : ℝ, deriv γ s = (2 * ε : ℝ) • X := fun s ↦ by
    rw [(hasDerivAt_affine_matrix A B s).deriv]
    simp only [A, B]; ext i j; simp [Complex.real_smul]; ring
  have hγ''_half : deriv (deriv γ) (1 / 2 : ℝ) = 0 := by rw [funext hγ'_eq, deriv_const]
  classical
  let Umat : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦
    if hs : s = (1 / 2 : ℝ) then 1 else
      if h : s ∈ Ioo (0 : ℝ) 1 then (hγ_mem s h).1.eigenvectorUnitary else 1
  let lam : ℝ → Fin n → ℝ := fun s ↦
    if hs : s = (1 / 2 : ℝ) then t else
      if h : s ∈ Ioo (0 : ℝ) 1 then (hγ_mem s h).1.eigenvalues else 0
  have hUmat : ∀ s ∈ Ioo (0 : ℝ) 1, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := fun s hs ↦ by
    by_cases hs2 : s = 1 / 2
    · simp [Umat, hs2]
    · simp only [Umat, hs2, ↓reduceDIte, hs]; exact (hγ_mem s hs).1.eigenvectorUnitary.2
  have hdiag : ∀ s ∈ Ioo (0 : ℝ) 1,
      γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ := fun s hs ↦ by
    by_cases hs2 : s = 1 / 2
    · subst hs2; rw [hγ_half]; simp [Umat, lam, D]
    · simp only [Umat, lam, hs2, ↓reduceDIte, hs]; exact (hγ_mem s hs).1.spectral_theorem
  have hchain2 := deriv_deriv_cfc_comp hU_open hU_conv hf hγ_cd2
    (fun s hs ↦ (hγ_mem s hs).1) (fun s hs ↦ (hγ_mem s hs).2) hUmat hdiag hhalf_mem
  dsimp only at hchain2
  have hU_half : Umat (1 / 2) = 1 := by simp [Umat]
  have hlam_half : lam (1 / 2) = t := by simp [lam]
  rw [hU_half, hlam_half, hγ'_eq (1 / 2), hγ''_half] at hchain2
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, hadamard_zero,
    add_zero] at hchain2
  let y : Fin n → ℂ := fun i ↦ if i = k₀ then x k₀ / (L : ℂ) else x i
  have hy_nonneg := hpsd_seg.re_dotProduct_nonneg y
  change 0 ≤ RCLike.re (star y ⬝ᵥ (deriv (deriv (fun s ↦ cfc f (γ s))) (1 / 2) *ᵥ y)) at hy_nonneg
  rw [hchain2, arrowPerturbation_quadForm_eq f t k₀ hL x] at hy_nonneg
  exact nonneg_of_mul_nonneg_right hy_nonneg (by positivity)

/-- **Positivity of second divided-difference matrices on `(a, b)`**: if `f` is `C²` and operator
convex of order `n` on `(a, b)`, then `[Δ²f(t_i, t_j, t_{k₀})]_{i,j=1}^n ≥ 0` for all
`t_1, …, t_n ∈ (a, b)` and every index `k₀ : Fin n`. -/
theorem posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn {n : ℕ} {a b : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hf_conv : IsOperatorConvexOrderOn n (Ioo a b) f)
    {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Ioo a b) (k₀ : Fin n) :
    (Matrix.of fun i j : Fin n ↦ secondDividedDiff f (t i) (t j) (t k₀)).PosSemidef :=
  posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn_of_isOpen
    isOpen_Ioo (convex_Ioo a b) hf hf_conv ht k₀

/-- Specialization of `posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn` to the first
node `0 : Fin (n + 1)` (`t₁` in 1-indexed source notation):
`[Δ²f(t_i, t_j, t_0)]_{i,j=0}^n ≥ 0`. -/
theorem posSemidef_secondDividedDiffMatrix_zero_of_isOperatorConvexOrderOn {n : ℕ} {a b : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hf_conv : IsOperatorConvexOrderOn (n + 1) (Ioo a b) f)
    {t : Fin (n + 1) → ℝ} (ht : ∀ i, t i ∈ Ioo a b) :
    (Matrix.of fun i j : Fin (n + 1) ↦ secondDividedDiff f (t i) (t j) (t 0)).PosSemidef :=
  posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn hf hf_conv ht 0

end DividedDifferencePositivity

/-! ### Reduction of Second Divided Differences to `L_{t₁} f` and Finite-Order Monotonicity -/

section LoewnerTransformMonotone

/-- For a `C²` function `f` on an open convex set `U ⊆ ℝ`, the second divided difference
`Δ²f(t_i, t_j, t₁)` equals the first divided difference `Δ(L_{t₁} f)(t_i, t_j)` of the Löwner
transform `loewnerTransform f t₁`. -/
theorem secondDividedDiff_eq_firstDividedDiff_loewnerTransform {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {t₁ ti tj : ℝ} (ht₁ : t₁ ∈ U) (hti : ti ∈ U) (htj : tj ∈ U) :
    secondDividedDiff f ti tj t₁ = firstDividedDiff (loewnerTransform f t₁) ti tj := by
  rw [secondDividedDiff_rotate hU_open hU_conv hf hti htj ht₁,
    secondDividedDiff_rotate hU_open hU_conv hf htj ht₁ hti,
    secondDividedDiff_eq_firstDividedDiff_loewnerTransform_left hU_open hU_conv hf ht₁ hti htj]

/-- Principal-submatrix identity on `Fin (n + 1)`: the trailing `n × n` block
`[Δ²f(t_{i+1}, t_{j+1}, t_0)]_{i,j=0}^{n-1}` equals `firstDividedDiffMatrix (L_{t_0} f) (t ∘ succ)`
for any `C²` function `f` on an open convex set `U ⊆ ℝ`. -/
theorem secondDividedDiffMatrix_tail_eq_firstDividedDiffMatrix_loewnerTransform {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {t : Fin (n + 1) → ℝ} (ht : ∀ i, t i ∈ U) :
    (Matrix.of fun i j : Fin n ↦ secondDividedDiff f (t i.succ) (t j.succ) (t 0)) =
      firstDividedDiffMatrix (loewnerTransform f (t 0)) (fun i : Fin n ↦ t i.succ) := by
  ext i j
  rw [of_apply, firstDividedDiffMatrix_apply]
  exact secondDividedDiff_eq_firstDividedDiff_loewnerTransform hU_open hU_conv hf
    (ht 0) (ht i.succ) (ht j.succ)

/-- **Operator convexity of order `n + 1` implies operator monotonicity of `L_{t₁} f` of order
`n`**: if `f` is `C²` and operator convex of order `n + 1` on an open convex set `U ⊆ ℝ`, then
`loewnerTransform f t₁` is operator monotone of order `n` on `U` for every `t₁ ∈ U`. -/
theorem isOperatorMonotoneOrderOn_loewnerTransform_of_isOperatorConvexOrderOn_succ {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hf_conv : IsOperatorConvexOrderOn (n + 1) U f)
    {t₁ : ℝ} (ht₁ : t₁ ∈ U) :
    IsOperatorMonotoneOrderOn n U (loewnerTransform f t₁) := by
  have hL_cd : ContDiffOn ℝ 1 (loewnerTransform f t₁) U :=
    contDiffOn_one_loewnerTransform hU_open hU_conv hf ht₁
  rw [isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix_of_isOpen
    hU_open hU_conv hL_cd]
  intro s hs
  let t : Fin (n + 1) → ℝ := Fin.cons t₁ s
  have ht : ∀ i, t i ∈ U := Fin.cases ht₁ hs
  have hfull_psd :=
    posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn_of_isOpen
      hU_open hU_conv hf hf_conv ht 0
  have hsub_psd : ((Matrix.of fun i j : Fin (n + 1) ↦
      secondDividedDiff f (t i) (t j) (t 0)).submatrix Fin.succ Fin.succ).PosSemidef :=
    hfull_psd.submatrix Fin.succ
  have heq_mat : (Matrix.of fun i j : Fin (n + 1) ↦
        secondDividedDiff f (t i) (t j) (t 0)).submatrix Fin.succ Fin.succ =
      firstDividedDiffMatrix (loewnerTransform f t₁) s := by
    have htail := secondDividedDiffMatrix_tail_eq_firstDividedDiffMatrix_loewnerTransform
      hU_open hU_conv hf ht
    have h0 : t 0 = t₁ := rfl
    have hsucc : (fun i : Fin n ↦ t i.succ) = s := rfl
    rw [h0, hsucc] at htail
    exact htail
  rwa [heq_mat] at hsub_psd

/-- **Finite-order operator monotonicity of `L_{t₁} f` from operator convexity of all finite
orders**: if `f` is `C²` on an open convex set `U ⊆ ℝ` and operator convex of order `m` on `U` for
all `m : ℕ`, then `loewnerTransform f t₁` is operator monotone of order `n` on `U` for all `n : ℕ`
and `t₁ ∈ U`. (Combined with the finite-order characterization of full operator monotonicity in
`Characterization`, this yields full operator monotonicity of `L_{t₁} f`.) -/
theorem isOperatorMonotoneOrderOn_loewnerTransform_of_forall_isOperatorConvexOrderOn
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hf_conv : ∀ m : ℕ, IsOperatorConvexOrderOn m U f)
    {t₁ : ℝ} (ht₁ : t₁ ∈ U) (n : ℕ) :
    IsOperatorMonotoneOrderOn n U (loewnerTransform f t₁) :=
  isOperatorMonotoneOrderOn_loewnerTransform_of_isOperatorConvexOrderOn_succ
    hU_open hU_conv hf (hf_conv (n + 1)) ht₁

/-- Open-interval `(a, b)` specialization of
`isOperatorMonotoneOrderOn_loewnerTransform_of_forall_isOperatorConvexOrderOn`. -/
theorem isOperatorMonotoneOrderOn_loewnerTransform_Ioo_of_forall_isOperatorConvexOrderOn
    {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hf_conv : ∀ m : ℕ, IsOperatorConvexOrderOn m (Ioo a b) f)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (n : ℕ) :
    IsOperatorMonotoneOrderOn n (Ioo a b) (loewnerTransform f t₁) :=
  isOperatorMonotoneOrderOn_loewnerTransform_of_forall_isOperatorConvexOrderOn
    isOpen_Ioo (convex_Ioo a b) hf hf_conv ht₁ n

end LoewnerTransformMonotone

end OperatorMonotone

end Papers.arxiv_2510_00121
