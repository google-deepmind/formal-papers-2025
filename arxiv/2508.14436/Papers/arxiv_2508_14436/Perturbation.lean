module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fredholm.SemiFredholmPath
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace

/-!
# Casazza–Christensen Perturbation Isomorphisms and Fractal-Operator Consequences

This module formalizes the Casazza–Christensen Banach-space perturbation isomorphism lemma and
the operator-theoretic consequences shared across oscillation, energy, and
Lebesgue spaces on the Sierpiński gasket from Section 3 of Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, *Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket* (`arXiv:2508.14436v2`).

## Main declarations

- `Papers.arxiv_2508_14436.norm_le_of_casazza_christensen`,
  `Papers.arxiv_2508_14436.le_norm_of_casazza_christensen`,
  `Papers.arxiv_2508_14436.bijective_of_casazza_christensen`,
  `Papers.arxiv_2508_14436.casazzaChristensenEquiv`,
  `Papers.arxiv_2508_14436.le_norm_casazzaChristensenEquiv_symm`,
  `Papers.arxiv_2508_14436.norm_casazzaChristensenEquiv_symm_le`,
  `Papers.arxiv_2508_14436.le_opNorm_casazzaChristensenEquiv_symm`,
  `Papers.arxiv_2508_14436.opNorm_casazzaChristensenEquiv_symm_le`,
  `Papers.arxiv_2508_14436.exists_continuousLinearEquiv_of_casazza_christensen`.
- `Papers.arxiv_2508_14436.opNorm_le_one_add_mul_opNorm_id_sub`,
  `Papers.arxiv_2508_14436.antilipschitz_and_injective_of_perturbation`,
  `Papers.arxiv_2508_14436.casazzaChristensenEquivOfPerturbation`,
  `Papers.arxiv_2508_14436.casazzaChristensenEquiv_of_perturbation`,
  `Papers.arxiv_2508_14436.one_le_norm_of_eigenvalue_one`,
  `Papers.arxiv_2508_14436.not_isCompactOperator_of_isFredholm`,
  `Papers.arxiv_2508_14436.not_isCompactOperator_of_equiv`,
  `Papers.arxiv_2508_14436.isFredholm_and_index_eq_zero_of_equiv`.

## Source correspondence

- `\label{Lemma1}` (`main2.tex`, Section 3.1, lines 262–270,
  `arXiv:2508.14436v2`, Casazza–Christensen perturbation lemma):
  `norm_le_of_casazza_christensen`, `le_norm_of_casazza_christensen`,
  `exists_continuousLinearEquiv_of_casazza_christensen`, `casazzaChristensenEquiv`,
  `le_opNorm_casazzaChristensenEquiv_symm`, `opNorm_casazzaChristensenEquiv_symm_le`.
- Shared Banach-space operator deductions across Theorems 3.2, 3.3, and 3.6
  (`main2.tex`, Section 3, `arXiv:2508.14436v2`):
  `opNorm_le_one_add_mul_opNorm_id_sub`, `antilipschitz_and_injective_of_perturbation`,
  `casazzaChristensenEquiv_of_perturbation`, `one_le_norm_of_eigenvalue_one`,
  `not_isCompactOperator_of_equiv`, `isFredholm_and_index_eq_zero_of_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open ContinuousLinearMap

section CasazzaChristensenNormBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If a linear endomorphism `T` on a real normed space satisfies
`‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖` with `lam₂ < 1`, then `T` is bounded above by
`‖T x‖ ≤ ((1 + lam₁) / (1 - lam₂)) * ‖x‖` for every `x`. -/
theorem norm_le_of_casazza_christensen (T : X →ₗ[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    ‖T x‖ ≤ ((1 + lam₁) / (1 - lam₂)) * ‖x‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith [norm_sub_norm_le (T x) x, hT x]

/-- If a linear endomorphism `T` on a real normed space satisfies
`‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖` with `0 ≤ lam₂`, then
`((1 - lam₁) / (1 + lam₂)) * ‖x‖ ≤ ‖T x‖` for every `x`. -/
theorem le_norm_of_casazza_christensen (T : X →ₗ[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₂₀ : 0 ≤ lam₂)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    ((1 - lam₁) / (1 + lam₂)) * ‖x‖ ≤ ‖T x‖ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have hsub : ‖x‖ - ‖T x‖ ≤ ‖T x - x‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le x (T x)
  linarith [hT x]

end CasazzaChristensenNormBounds

section CasazzaChristensenBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma isUpperSemiFredholm_and_injective_of_mul_norm_le
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (B : X →L[ℝ] Y) {c : ℝ} (hc : 0 < c) (hbound : ∀ x : X, c * ‖x‖ ≤ ‖B x‖) :
    B.IsUpperSemiFredholm ∧ Function.Injective B := by
  obtain ⟨K, hK⟩ : ∃ K, AntilipschitzWith K B :=
    antilipschitzWith_iff_exists_mul_le_norm.mpr ⟨c, hc, hbound⟩
  have hinj : Function.Injective B := hK.injective
  have hclosed : IsClosed (B.range : Set Y) := hK.isClosed_range B.uniformContinuous
  have hker_bot : B.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hker_fin : FiniteDimensional ℝ B.ker := by
    rw [hker_bot]
    infer_instance
  exact ⟨.of_isClosed_range_of_finite_ker B hclosed hker_fin, hinj⟩

/-- Bijectivity criterion from the Casazza–Christensen perturbation inequality on a real Banach
space: if `T : X →L[ℝ] X` satisfies `‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖` with `lam₁ < 1` and
`lam₂ ∈ [0, 1)`, then `T` is bijective. -/
theorem bijective_of_casazza_christensen (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) :
    Function.Bijective T := by
  let μ : ℝ := max lam₁ lam₂
  have hμ_lt : μ < 1 := max_lt hlam₁ hlam₂
  let c : ℝ := (1 - μ) / (1 + lam₂)
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  let S : ℝ → X →L[ℝ] X := fun t ↦ (1 - t) • ContinuousLinearMap.id ℝ X + t • T
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hS_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : X, c * ‖x‖ ≤ ‖S t x‖ := by
    intro t ⟨ht₀, ht₁⟩ x
    refine le_norm_of_casazza_christensen (S t : X →ₗ[ℝ] X) hlam₂₀ (fun z ↦ ?_) x
    have hdiff : S t z - z = t • (T z - z) := by
      simp only [S, add_apply, smul_apply, id_apply]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hTz : t • T z = S t z - (1 - t) • z := by
      simp only [S, add_apply, smul_apply, id_apply]
      abel
    have hnorm_diff : ‖S t z - z‖ = t * ‖T z - z‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀]
    have hnorm_Tz : t * ‖T z‖ ≤ ‖S t z‖ + (1 - t) * ‖z‖ := by
      have h1 : ‖t • T z‖ ≤ ‖S t z‖ + ‖(1 - t) • z‖ := hTz ▸ norm_sub_le _ _
      rwa [norm_smul, Real.norm_of_nonneg ht₀, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht₁)] at h1
    have hcomb : t * lam₁ + (1 - t) * lam₂ ≤ μ := by
      have hle₁ : lam₁ ≤ μ := le_max_left _ _
      have hle₂ : lam₂ ≤ μ := le_max_right _ _
      nlinarith
    calc ‖S t z - z‖ = t * ‖T z - z‖ := hnorm_diff
      _ ≤ t * (lam₁ * ‖z‖ + lam₂ * ‖T z‖) :=
          mul_le_mul_of_nonneg_left (hT z) ht₀
      _ = t * lam₁ * ‖z‖ + lam₂ * (t * ‖T z‖) := by ring
      _ ≤ t * lam₁ * ‖z‖ + lam₂ * (‖S t z‖ + (1 - t) * ‖z‖) := by
          gcongr
      _ = (t * lam₁ + (1 - t) * lam₂) * ‖z‖ + lam₂ * ‖S t z‖ := by ring
      _ ≤ μ * ‖z‖ + lam₂ * ‖S t z‖ := by gcongr
  have hS_up : ∀ t ∈ Set.Icc (0 : ℝ) 1, (S t).IsUpperSemiFredholm :=
    fun t ht ↦ (isUpperSemiFredholm_and_injective_of_mul_norm_le (S t) hc_pos (hS_bound t ht)).1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hS0 : S 0 = ContinuousLinearMap.id ℝ X := by
    ext x
    simp [S]
  have hS1 : S 1 = T := by
    ext x
    simp [S]
  obtain ⟨hfred, hidx⟩ := hS_cont.isFredholm_and_index_zero_of_isUpperSemiFredholm_of_id
    hS_up isPreconnected_Icc h0_mem hS0 h1_mem
  rw [hS1] at hfred hidx
  have hinj : Function.Injective T :=
    (isUpperSemiFredholm_and_injective_of_mul_norm_le T
      (div_pos (by linarith) (by linarith))
      (le_norm_of_casazza_christensen (T : X →ₗ[ℝ] X) hlam₂₀ hT)).2
  obtain ⟨e, he⟩ := hfred.isInvertible_of_injective_of_index_eq_zero hinj hidx
  exact he ▸ e.bijective

/-- Bundled continuous linear equivalence produced by the Casazza–Christensen perturbation
criterion for a continuous linear endomorphism `T : X →L[ℝ] X` on a real Banach space `X`
satisfying `‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖` with `lam₁ < 1` and `lam₂ ∈ [0, 1)`. -/
noncomputable def casazzaChristensenEquiv (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr
      (bijective_of_casazza_christensen T hlam₁ hlam₂₀ hlam₂ hT).injective)
    (LinearMap.range_eq_top.mpr
      (bijective_of_casazza_christensen T hlam₁ hlam₂₀ hlam₂ hT).surjective)

/-- Definitional unfolding of `casazzaChristensenEquiv`. -/
theorem casazzaChristensenEquiv_def (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) :
    casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT =
      ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr
          (bijective_of_casazza_christensen T hlam₁ hlam₂₀ hlam₂ hT).injective)
        (LinearMap.range_eq_top.mpr
          (bijective_of_casazza_christensen T hlam₁ hlam₂₀ hlam₂ hT).surjective) :=
  rfl

@[simp, grind =]
theorem coe_casazzaChristensenEquiv (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) :
    (casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT : X →L[ℝ] X) = T :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp, grind =]
theorem casazzaChristensenEquiv_apply (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT x = T x :=
  DFunLike.congr_fun (coe_casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT) x

@[simp]
theorem apply_casazzaChristensenEquiv_symm (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    T ((casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm x) = x := by
  rw [← casazzaChristensenEquiv_apply T hlam₁ hlam₂₀ hlam₂ hT]
  exact (casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).apply_symm_apply x

@[simp]
theorem casazzaChristensenEquiv_symm_apply_apply (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    (casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm (T x) = x := by
  rw [← casazzaChristensenEquiv_apply T hlam₁ hlam₂₀ hlam₂ hT]
  exact (casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm_apply_apply x

/-- Pointwise lower norm bound on the inverse of `casazzaChristensenEquiv`:
`((1 - lam₂) / (1 + lam₁)) * ‖x‖ ≤ ‖e.symm x‖` for all `x : X`. -/
theorem le_norm_casazzaChristensenEquiv_symm (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁₀ : 0 ≤ lam₁) (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    ((1 - lam₂) / (1 + lam₁)) * ‖x‖ ≤
      ‖(casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm x‖ := by
  let y := (casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm x
  have hTy : T y = x := apply_casazzaChristensenEquiv_symm T hlam₁ hlam₂₀ hlam₂ hT x
  have hup := norm_le_of_casazza_christensen (T : X →ₗ[ℝ] X) hlam₂ hT y
  change ‖T y‖ ≤ ((1 + lam₁) / (1 - lam₂)) * ‖y‖ at hup
  rw [hTy, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hup
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hlam₁₀])]
  linarith

/-- Pointwise upper norm bound on the inverse of `casazzaChristensenEquiv`:
`‖e.symm x‖ ≤ ((1 + lam₂) / (1 - lam₁)) * ‖x‖` for all `x : X`. -/
theorem norm_casazzaChristensenEquiv_symm_le (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) (x : X) :
    ‖(casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm x‖ ≤
      ((1 + lam₂) / (1 - lam₁)) * ‖x‖ := by
  let y := (casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm x
  have hTy : T y = x := apply_casazzaChristensenEquiv_symm T hlam₁ hlam₂₀ hlam₂ hT x
  have hlow := le_norm_of_casazza_christensen (T : X →ₗ[ℝ] X) hlam₂₀ hT y
  change ((1 - lam₁) / (1 + lam₂)) * ‖y‖ ≤ ‖T y‖ at hlow
  rw [hTy, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- Operator-norm upper bound on `(casazzaChristensenEquiv ...).symm`:
`‖(e.symm : X →L[ℝ] X)‖ ≤ (1 + lam₂) / (1 - lam₁)`. -/
theorem opNorm_casazzaChristensenEquiv_symm_le (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) :
    ‖((casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm : X →L[ℝ] X)‖ ≤
      (1 + lam₂) / (1 - lam₁) :=
  opNorm_le_bound _ (div_nonneg (by linarith) (by linarith))
    (norm_casazzaChristensenEquiv_symm_le T hlam₁ hlam₂₀ hlam₂ hT)

variable [Nontrivial X] in
/-- Operator-norm lower bound on `(casazzaChristensenEquiv ...).symm` on a nontrivial Banach space:
`(1 - lam₂) / (1 + lam₁) ≤ ‖(e.symm : X →L[ℝ] X)‖`. -/
theorem le_opNorm_casazzaChristensenEquiv_symm (T : X →L[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁₀ : 0 ≤ lam₁) (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) :
    (1 - lam₂) / (1 + lam₁) ≤
      ‖((casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT).symm : X →L[ℝ] X)‖ := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let e := casazzaChristensenEquiv T hlam₁ hlam₂₀ hlam₂ hT
  have h1 : ((1 - lam₂) / (1 + lam₁)) * ‖x‖ ≤ ‖(e.symm : X →L[ℝ] X)‖ * ‖x‖ :=
    (le_norm_casazzaChristensenEquiv_symm T hlam₁₀ hlam₁ hlam₂₀ hlam₂ hT x).trans
      ((e.symm : X →L[ℝ] X).le_opNorm x)
  exact le_of_mul_le_mul_right h1 hx_pos

/-- **Casazza–Christensen perturbation isomorphism criterion**: if a linear operator
`T : X →ₗ[ℝ] X` on a real Banach space `X` satisfies
`‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖` for all `x : X` with `lam₁, lam₂ ∈ [0, 1)`, then `T`
lifts to a continuous linear equivalence `e : X ≃L[ℝ] X` whose inverse satisfies
`((1 - lam₂) / (1 + lam₁)) * ‖x‖ ≤ ‖e.symm x‖ ≤ ((1 + lam₂) / (1 - lam₁)) * ‖x‖` for all `x : X`.
No continuity of `T` is assumed a priori. -/
theorem exists_continuousLinearEquiv_of_casazza_christensen (T : X →ₗ[ℝ] X) {lam₁ lam₂ : ℝ}
    (hlam₁₀ : 0 ≤ lam₁) (hlam₁ : lam₁ < 1) (hlam₂₀ : 0 ≤ lam₂) (hlam₂ : lam₂ < 1)
    (hT : ∀ x : X, ‖T x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T x‖) :
    ∃ e : X ≃L[ℝ] X, e.toLinearMap = T ∧
      ∀ x : X, ((1 - lam₂) / (1 + lam₁)) * ‖x‖ ≤ ‖e.symm x‖ ∧
        ‖e.symm x‖ ≤ ((1 + lam₂) / (1 - lam₁)) * ‖x‖ := by
  let T₀ : X →L[ℝ] X :=
    T.mkContinuous ((1 + lam₁) / (1 - lam₂)) (norm_le_of_casazza_christensen T hlam₂ hT)
  have hT₀ : ∀ x : X, ‖T₀ x - x‖ ≤ lam₁ * ‖x‖ + lam₂ * ‖T₀ x‖ := hT
  let e : X ≃L[ℝ] X := casazzaChristensenEquiv T₀ hlam₁ hlam₂₀ hlam₂ hT₀
  refine ⟨e, ?_, fun x ↦ ⟨le_norm_casazzaChristensenEquiv_symm T₀ hlam₁₀ hlam₁ hlam₂₀ hlam₂ hT₀ x,
    norm_casazzaChristensenEquiv_symm_le T₀ hlam₁ hlam₂₀ hlam₂ hT₀ x⟩⟩
  ext x
  exact casazzaChristensenEquiv_apply T₀ hlam₁ hlam₂₀ hlam₂ hT₀ x

end CasazzaChristensenBanach

section PerturbationConsequences

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `F T : X →L[ℝ] X` satisfy `‖F x - x‖ ≤ C * ‖x - T x‖` for all `x` with `0 ≤ C`, then the
operator norm of `F` satisfies `‖F‖ ≤ 1 + C * ‖ContinuousLinearMap.id ℝ X - T‖`. -/
theorem opNorm_le_one_add_mul_opNorm_id_sub (F T : X →L[ℝ] X) {C : ℝ} (hC : 0 ≤ C)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ C * ‖x - T x‖) :
    ‖F‖ ≤ 1 + C * ‖ContinuousLinearMap.id ℝ X - T‖ := by
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have htri : ‖F x‖ - ‖x‖ ≤ ‖F x - x‖ := norm_sub_norm_le (F x) x
  have hdiff : ‖x - T x‖ ≤ ‖ContinuousLinearMap.id ℝ X - T‖ * ‖x‖ := by
    simpa only [sub_apply, id_apply] using (ContinuousLinearMap.id ℝ X - T).le_opNorm x
  have hmul : C * ‖x - T x‖ ≤ C * (‖ContinuousLinearMap.id ℝ X - T‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left hdiff hC
  linarith [hFT x]

/-- Pointwise Casazza–Christensen inequality deduced from a fractal-operator perturbation bound
`‖F x - x‖ ≤ c * ‖F x - T x‖` with `0 ≤ c`:
`‖F x - x‖ ≤ (c * ‖T‖) * ‖x‖ + c * ‖F x‖`. -/
theorem norm_sub_id_le_of_perturbation (F T : X →L[ℝ] X) {c : ℝ} (hc₀ : 0 ≤ c)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) (x : X) :
    ‖F x - x‖ ≤ (c * ‖T‖) * ‖x‖ + c * ‖F x‖ := by
  calc ‖F x - x‖ ≤ c * ‖F x - T x‖ := hFT x
    _ ≤ c * (‖F x‖ + ‖T x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc₀
    _ ≤ c * (‖F x‖ + ‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ = (c * ‖T‖) * ‖x‖ + c * ‖F x‖ := by ring

/-- Boundedness from below, antilipschitz continuity, and injectivity of an operator `F` satisfying
`‖F x - x‖ ≤ c * ‖F x - T x‖` with `0 ≤ c` and `c * ‖T‖ < 1`. -/
theorem antilipschitz_and_injective_of_perturbation (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) :
    (∀ x : X, ((1 - c * ‖T‖) / (1 + c)) * ‖x‖ ≤ ‖F x‖) ∧
      AntilipschitzWith (Real.toNNReal ((1 + c) / (1 - c * ‖T‖))) F ∧
      Function.Injective F := by
  have hlow : ∀ x : X, ((1 - c * ‖T‖) / (1 + c)) * ‖x‖ ≤ ‖F x‖ := fun x ↦
    le_norm_of_casazza_christensen (F : X →ₗ[ℝ] X) hc₀
      (norm_sub_id_le_of_perturbation F T hc₀ hFT) x
  have hpos_num : 0 < 1 - c * ‖T‖ := sub_pos.mpr hcT
  have hpos_den : 0 < 1 + c := by linarith
  have hanti : AntilipschitzWith (Real.toNNReal ((1 + c) / (1 - c * ‖T‖))) F := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub,
      Real.coe_toNNReal _ (div_nonneg hpos_den.le hpos_num.le), div_mul_eq_mul_div,
      le_div_iff₀ hpos_num]
    have hxy := hlow (x - y)
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos_den] at hxy
    linarith
  exact ⟨hlow, hanti, hanti.injective⟩

/-- If `1` belongs to the point spectrum of `T` (`∃ x ≠ 0, T x = x`) and every fixed point of `T`
is also a fixed point of `F`, then `1 ≤ ‖F‖`. -/
theorem one_le_norm_of_eigenvalue_one (F T : X →L[ℝ] X)
    (heig : ∃ x : X, x ≠ 0 ∧ T x = x) (hfix : ∀ x : X, T x = x → F x = x) :
    1 ≤ ‖F‖ := by
  obtain ⟨x, hx0, hTx⟩ := heig
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hFx : F x = x := hfix x hTx
  have hle : 1 * ‖x‖ ≤ ‖F‖ * ‖x‖ := by
    simpa only [one_mul, hFx] using F.le_opNorm x
  exact le_of_mul_le_mul_right hle hx_pos

end Normed

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Bundled continuous linear equivalence for an operator `F : X →L[ℝ] X` on a real Banach space
satisfying `‖F x - x‖ ≤ c * ‖F x - T x‖` with `0 ≤ c`, `c < 1`, and `c * ‖T‖ < 1`. -/
noncomputable def casazzaChristensenEquivOfPerturbation (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) : X ≃L[ℝ] X :=
  casazzaChristensenEquiv F hcT hc₀ hc₁ (norm_sub_id_le_of_perturbation F T hc₀ hFT)

/-- Definitional unfolding of `casazzaChristensenEquivOfPerturbation`. -/
theorem casazzaChristensenEquivOfPerturbation_def (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) :
    casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT =
      casazzaChristensenEquiv F hcT hc₀ hc₁ (norm_sub_id_le_of_perturbation F T hc₀ hFT) :=
  rfl

@[simp, grind =]
theorem coe_casazzaChristensenEquivOfPerturbation (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) :
    (casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT : X →L[ℝ] X) = F :=
  coe_casazzaChristensenEquiv F hcT hc₀ hc₁ _

@[simp, grind =]
theorem casazzaChristensenEquivOfPerturbation_apply (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) (x : X) :
    casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT x = F x :=
  casazzaChristensenEquiv_apply F hcT hc₀ hc₁ _ x

/-- Operator-norm upper bound on `(casazzaChristensenEquivOfPerturbation ...).symm`:
`‖(e.symm : X →L[ℝ] X)‖ ≤ (1 + c) / (1 - c * ‖T‖)`. -/
theorem opNorm_casazzaChristensenEquivOfPerturbation_symm_le (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) :
    ‖((casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT).symm : X →L[ℝ] X)‖ ≤
      (1 + c) / (1 - c * ‖T‖) :=
  opNorm_casazzaChristensenEquiv_symm_le F hcT hc₀ hc₁ _

variable [Nontrivial X] in
/-- Operator-norm lower bound on `(casazzaChristensenEquivOfPerturbation ...).symm` on a nontrivial
Banach space: `(1 - c) / (1 + c * ‖T‖) ≤ ‖(e.symm : X →L[ℝ] X)‖`. -/
theorem le_opNorm_casazzaChristensenEquivOfPerturbation_symm (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) :
    (1 - c) / (1 + c * ‖T‖) ≤
      ‖((casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT).symm : X →L[ℝ] X)‖ :=
  le_opNorm_casazzaChristensenEquiv_symm F (mul_nonneg hc₀ (norm_nonneg T)) hcT hc₀ hc₁ _

/-- Topological automorphism criterion and two-sided inverse operator-norm bounds for `F` satisfying
`‖F x - x‖ ≤ c * ‖F x - T x‖` with `0 ≤ c`, `c < 1`, and `c * ‖T‖ < 1`. -/
theorem casazzaChristensenEquiv_of_perturbation (F T : X →L[ℝ] X) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hcT : c * ‖T‖ < 1)
    (hFT : ∀ x : X, ‖F x - x‖ ≤ c * ‖F x - T x‖) :
    ∃ e : X ≃L[ℝ] X, (e : X →L[ℝ] X) = F ∧
      ‖(e.symm : X →L[ℝ] X)‖ ≤ (1 + c) / (1 - c * ‖T‖) ∧
      (Nontrivial X → (1 - c) / (1 + c * ‖T‖) ≤ ‖(e.symm : X →L[ℝ] X)‖) :=
  ⟨casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT,
    coe_casazzaChristensenEquivOfPerturbation F T hc₀ hc₁ hcT hFT,
    opNorm_casazzaChristensenEquivOfPerturbation_symm_le F T hc₀ hc₁ hcT hFT,
    fun _ ↦ le_opNorm_casazzaChristensenEquivOfPerturbation_symm F T hc₀ hc₁ hcT hFT⟩

end Banach

section FredholmAndCompact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- No Fredholm operator from an infinite-dimensional real normed space `X` into a real normed space
`Y` can be a compact operator. -/
theorem not_isCompactOperator_of_isFredholm {T : X →L[ℝ] Y}
    (hT : T.IsFredholm) (hinf : ¬ FiniteDimensional ℝ X) :
    ¬ IsCompactOperator T := by
  intro hK
  obtain ⟨S, hST, -⟩ := hT.exists_isCompactOperator_comp_sub_one
  have hid : IsCompactOperator (1 : X →L[ℝ] X) := by
    have heq : (1 : X →L[ℝ] X) = S.comp T - (S.comp T - 1) := by abel
    rw [heq, FunLike.coe_sub]
    exact (hK.clm_comp S).sub hST
  exact hinf (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℝ) hid)

/-- Every continuous linear equivalence between real normed spaces is a Fredholm operator of
index `0`. -/
theorem isFredholm_and_index_eq_zero_of_equiv (e : X ≃L[ℝ] Y) :
    (e : X →L[ℝ] Y).IsFredholm ∧ (e : X →L[ℝ] Y).index = 0 :=
  ⟨ContinuousLinearMap.IsInvertible.isFredholm ⟨e, rfl⟩, e.index_eq_zero⟩

/-- A continuous linear equivalence out of an infinite-dimensional real normed space `X` is never a
compact operator. -/
theorem not_isCompactOperator_of_equiv (e : X ≃L[ℝ] Y)
    (hinf : ¬ FiniteDimensional ℝ X) :
    ¬ IsCompactOperator (e : X →L[ℝ] Y) :=
  not_isCompactOperator_of_isFredholm (isFredholm_and_index_eq_zero_of_equiv e).1 hinf

end FredholmAndCompact

end PerturbationConsequences

end Papers.arxiv_2508_14436
