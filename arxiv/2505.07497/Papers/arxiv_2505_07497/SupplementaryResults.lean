module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07497.GeneralizedConjugates

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Supplementary Results on Associated Weight Functions

Formalization of Section 5.3 (`supplsection`) of Gerhard Schindl, *Generalized upper and lower
Legendre conjugates for weight functions* (`arXiv:2505.07497v2`).

## Main declarations

* `hasOmega1_assocWeightFun_iff`, `hasOmega6_assocWeightFun_iff`: exact sequence
  characterizations of $(\\omega_1)$ and $(\\omega_6)$ for $\\mathbf{M} \\in \\mathcal{LC}$.
* `om1om6preservelemma_i`, `om1om6preservelemma_ii`, `om1om6preservelemma_iii`: preservation of
  `HasRootRatioLiminfGtOne` and `HasModerateGrowthSeq` under $\\mathbf{M}\\cdot\\mathbf{N}$
  and $\\mathbf{M}/\\mathbf{N}$.
* `mainthmsindexcor_i`, `mainthmsindexcor_ii`, `mainthmsindexcor_iii`: growth-index consequences
  for $\\omega_{\\mathbf{M}} \\check{\\star} \\omega_{\\mathbf{N}}$ and
  $\\omega_{\\mathbf{M}} \\widehat{\\star} \\omega_{\\mathbf{N}}$.
* `exists_const_mul_le_of_tendsto_root`: exponential-below-sequence bound from root divergence.
* `multlemma65`, `divlemma65`: big-$O$ and little-$o$ comparison criteria between
  $\\omega_{\\mathbf{M}}, \\omega_{\\mathbf{N}}$,
  $\\omega_{\\mathbf{M}} \\check{\\star} \\omega_{\\mathbf{N}}$, and
  $\\omega_{\\mathbf{M}} \\widehat{\\star} \\omega_{\\mathbf{N}}$.

## Source correspondence

* `GeneralizedLegendreenvelope.tex`, Section 5.3 (`supplsection`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal Asymptotics

namespace Papers.arxiv_2505_07497

section SupplementaryResults

/-! ### Preservation of `(mg)` and `liminfom1` under Products and Quotients (Section 5.3) -/

/-- Monotonicity of the root-ratio `liminf > 1` condition (`liminfom1`) in `Q ≥ 2`. -/
lemma InLC.hasRootRatioLiminfGtOne_of_le {M : ℕ → ℝ} (hM : InLC M) {Q₁ Q : ℕ}
    (hQ₁ : 2 ≤ Q₁) (hQ : Q₁ ≤ Q)
    (h : 1 < Filter.liminf
      (fun p : ℕ ↦ ENNReal.ofReal ((M (Q₁ * p)) ^ (((Q₁ * p : ℕ) : ℝ)⁻¹) /
        (M p) ^ ((p : ℝ)⁻¹))) atTop) :
    1 < Filter.liminf
      (fun p : ℕ ↦ ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
        (M p) ^ ((p : ℝ)⁻¹))) atTop := by
  refine lt_of_lt_of_le h (Filter.liminf_le_liminf (eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩)
    (by isBoundedDefault) (by isBoundedDefault))
  apply ENNReal.ofReal_le_ofReal
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hM.isPosSeq p).le _)
  have hle := hM.isLogConvexSeq.root_mono hM.isPosSeq
    (one_le_mul_of_one_le_of_one_le (by omega) hp) (Nat.mul_le_mul_right p hQ)
  simpa only [hM.isNormalizedSeq.zero_eq_one, div_one] using hle

/-- Monotonicity of the root-ratio divergence-to-infinity condition in `Q ≥ 2`. -/
lemma InLC.hasRootRatioTendstoTop_of_le {M : ℕ → ℝ} (hM : InLC M) {Q₁ Q : ℕ}
    (hQ₁ : 2 ≤ Q₁) (hQ : Q₁ ≤ Q)
    (h : Tendsto (fun p : ℕ ↦ (M (Q₁ * p)) ^ (((Q₁ * p : ℕ) : ℝ)⁻¹) /
        (M p) ^ ((p : ℝ)⁻¹)) atTop atTop) :
    Tendsto (fun p : ℕ ↦ (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
        (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨1, fun p hp ↦ ?_⟩) h
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hM.isPosSeq p).le _)
  have hle := hM.isLogConvexSeq.root_mono hM.isPosSeq
    (one_le_mul_of_one_le_of_one_le (by omega) hp) (Nat.mul_le_mul_right p hQ)
  simpa only [hM.isNormalizedSeq.zero_eq_one, div_one] using hle

private lemma hasModerateGrowthSeq_of_double_bound {M : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) {D : ℝ} (hD1 : 1 ≤ D)
    (hdouble : ∀ p : ℕ, M (2 * p) ≤ D ^ (2 * p) * (M p) ^ 2) :
    HasModerateGrowthSeq M := by
  refine ⟨D, hD1, fun p q ↦ ?_⟩
  have hsq : (M (p + q)) ^ 2 ≤ (D ^ (p + q) * M p * M q) ^ 2 := by
    calc (M (p + q)) ^ 2 ≤ M (2 * p) * M (2 * q) := hMlog.sq_add_le_mul_two hMpos p q
      _ ≤ (D ^ (2 * p) * (M p) ^ 2) * (D ^ (2 * q) * (M q) ^ 2) :=
          mul_le_mul (hdouble p) (hdouble q) (hMpos (2 * q)).le
            (mul_nonneg (pow_nonneg (zero_le_one.trans hD1) _) (sq_nonneg _))
      _ = (D ^ (2 * p) * D ^ (2 * q)) * (M p) ^ 2 * (M q) ^ 2 := by ring
      _ = D ^ ((p + q) * 2) * (M p) ^ 2 * (M q) ^ 2 := by
          rw [← pow_add, show 2 * p + 2 * q = (p + q) * 2 by ring]
      _ = (D ^ (p + q) * M p * M q) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hD1) _) (hMpos p).le)
      (hMpos q).le) hsq

private lemma hasModerateGrowthSeq_of_root_ratio_bdd {M : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hM0 : M 0 = 1)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (hbdd : ∃ D ≥ (1 : ℝ), ∀ p : ℕ, 1 ≤ p →
      (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹) ≤ D) :
    HasModerateGrowthSeq M := by
  obtain ⟨D, hD1, hD⟩ := hbdd
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have hpow_Q : ∀ p : ℕ, 1 ≤ p → M (Q * p) ≤ D ^ (Q * p) * (M p) ^ Q := fun p hp ↦ by
    have h1 := hD p hp
    have hrp : 0 < (M p) ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos (hMpos p) _
    rw [div_le_iff₀ hrp] at h1
    have hQpR : (0 : ℝ) < ((Q * p : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hMpos (Q * p)).le _) h1 hQpR.le
    rw [← Real.rpow_mul (hMpos (Q * p)).le, inv_mul_cancel₀ hQpR.ne', Real.rpow_one,
      Real.mul_rpow hDpos.le (Real.rpow_nonneg (hMpos p).le _),
      Real.rpow_natCast, ← Real.rpow_mul (hMpos p).le] at hpow
    have hexp : (p : ℝ)⁻¹ * ((Q * p : ℕ) : ℝ) = (Q : ℝ) := by
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp
      push_cast; field_simp [hpR.ne']
    rwa [hexp, Real.rpow_natCast] at hpow
  have hconv : ∀ p : ℕ, (M (2 * p)) ^ (Q - 1) ≤ (M p) ^ (Q - 2) * M (Q * p) := fun p ↦ by
    have h2Q : 2 * p ≤ Q * p := Nat.mul_le_mul_right p hQ
    have h1 : M (2 * p) / M p = ∏ i ∈ Finset.Icc (p + 1) (2 * p), seqQuot M i := by
      have hsub : Finset.Icc 1 p ⊆ Finset.Icc 1 (2 * p) :=
        Finset.Icc_subset_Icc_right (by omega : p ≤ 2 * p)
      have hsdiff : Finset.Icc 1 (2 * p) \ Finset.Icc 1 p = Finset.Icc (p + 1) (2 * p) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← div_div_div_cancel_right₀ (hMpos.ne_zero 0) (M (2 * p)) (M p),
        div_eq_prod_seqQuot hMpos (2 * p), div_eq_prod_seqQuot hMpos p]
      have hsplit := Finset.prod_sdiff hsub (f := seqQuot M)
      rw [hsdiff] at hsplit
      rw [← hsplit, mul_div_cancel_right₀ _
        (Finset.prod_ne_zero_iff.2 fun x _ ↦ (seqQuot_pos hMpos x).ne')]
    have h2 : M (Q * p) / M (2 * p) = ∏ i ∈ Finset.Icc (2 * p + 1) (Q * p), seqQuot M i := by
      have hsub : Finset.Icc 1 (2 * p) ⊆ Finset.Icc 1 (Q * p) := Finset.Icc_subset_Icc_right h2Q
      have hsdiff : Finset.Icc 1 (Q * p) \ Finset.Icc 1 (2 * p) =
          Finset.Icc (2 * p + 1) (Q * p) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← div_div_div_cancel_right₀ (hMpos.ne_zero 0) (M (Q * p)) (M (2 * p)),
        div_eq_prod_seqQuot hMpos (Q * p), div_eq_prod_seqQuot hMpos (2 * p)]
      have hsplit := Finset.prod_sdiff hsub (f := seqQuot M)
      rw [hsdiff] at hsplit
      rw [← hsplit, mul_div_cancel_right₀ _
        (Finset.prod_ne_zero_iff.2 fun x _ ↦ (seqQuot_pos hMpos x).ne')]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [hM0]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hle1 : M (2 * p) / M p ≤ (seqQuot M (2 * p)) ^ p := by
        rw [h1]
        have hcard : (Finset.Icc (p + 1) (2 * p)).card = p := by rw [Nat.card_Icc]; omega
        calc ∏ i ∈ Finset.Icc (p + 1) (2 * p), seqQuot M i
            ≤ ∏ _ ∈ Finset.Icc (p + 1) (2 * p), seqQuot M (2 * p) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (seqQuot_pos hMpos _).le) fun i hi ↦
                seqQuot_mono hMpos hMlog (by have := (Finset.mem_Icc.1 hi).1; omega)
                  (Finset.mem_Icc.1 hi).2
          _ = (seqQuot M (2 * p)) ^ p := by rw [Finset.prod_const, hcard]
      have hle2 : (seqQuot M (2 * p)) ^ ((Q - 2) * p) ≤ M (Q * p) / M (2 * p) := by
        rw [h2]
        have hcard : (Finset.Icc (2 * p + 1) (Q * p)).card = (Q - 2) * p := by
          rw [Nat.card_Icc, Nat.sub_mul]; omega
        calc (seqQuot M (2 * p)) ^ ((Q - 2) * p)
            = ∏ _ ∈ Finset.Icc (2 * p + 1) (Q * p), seqQuot M (2 * p) := by
              rw [Finset.prod_const, hcard]
          _ ≤ ∏ i ∈ Finset.Icc (2 * p + 1) (Q * p), seqQuot M i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (seqQuot_pos hMpos _).le) fun i hi ↦
                seqQuot_mono hMpos hMlog (one_le_mul_of_one_le_of_one_le (by omega) hp1)
                  (by have := (Finset.mem_Icc.1 hi).1; omega)
      have hpow_le : (M (2 * p) / M p) ^ (Q - 2) ≤ M (Q * p) / M (2 * p) :=
        ((pow_le_pow_left₀ (div_pos (hMpos _) (hMpos _)).le hle1 (Q - 2)).trans_eq
          (by rw [← pow_mul, mul_comm p (Q - 2)])).trans hle2
      rw [div_pow, div_le_div_iff₀ (pow_pos (hMpos p) _) (hMpos (2 * p))] at hpow_le
      have hexp1 : (M (2 * p)) ^ (Q - 2) * M (2 * p) = (M (2 * p)) ^ (Q - 1) := by
        rw [← pow_succ, show Q - 2 + 1 = Q - 1 by omega]
      linarith [hexp1]
  refine hasModerateGrowthSeq_of_double_bound hMpos hMlog hD1 fun p ↦ ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [hM0]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have h1 : (M (2 * p)) ^ (Q - 1) ≤ (D ^ (2 * p) * (M p) ^ 2) ^ (Q - 1) := by
      have hQ_sub : Q - 2 + Q = 2 * (Q - 1) := by omega
      have hQ_le : Q * p ≤ 2 * p * (Q - 1) := by nlinarith
      calc (M (2 * p)) ^ (Q - 1) ≤ (M p) ^ (Q - 2) * M (Q * p) := hconv p
        _ ≤ (M p) ^ (Q - 2) * (D ^ (Q * p) * (M p) ^ Q) :=
            mul_le_mul_of_nonneg_left (hpow_Q p hp1) (pow_nonneg (hMpos p).le _)
        _ = D ^ (Q * p) * ((M p) ^ (Q - 2) * (M p) ^ Q) := by ring
        _ = D ^ (Q * p) * ((M p) ^ 2) ^ (Q - 1) := by
            rw [← pow_add, hQ_sub, pow_mul (M p) 2 (Q - 1)]
        _ ≤ D ^ (2 * p * (Q - 1)) * ((M p) ^ 2) ^ (Q - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 hQ_le)
              (pow_nonneg (sq_nonneg _) _)
        _ = (D ^ (2 * p) * (M p) ^ 2) ^ (Q - 1) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by omega)
      (mul_nonneg (pow_nonneg hDpos.le _) (sq_nonneg _)) h1

/-- Lemma `om1om6preservelemma` `(i)`: preservation of `HasRootRatioLiminfGtOne` and
`HasModerateGrowthSeq` under pointwise products in `ℒ𝒞`. -/
lemma om1om6preservelemma_i {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N) :
    (HasRootRatioLiminfGtOne M → HasRootRatioLiminfGtOne N → HasRootRatioLiminfGtOne (M * N)) ∧
      (HasModerateGrowthSeq M → HasModerateGrowthSeq N → HasModerateGrowthSeq (M * N)) := by
  constructor
  · rintro ⟨Q₁, hQ₁, hlim1⟩ ⟨Q₂, hQ₂, hlim2⟩
    set Q := max Q₁ Q₂
    have hQ : 2 ≤ Q := le_trans hQ₁ (le_max_left _ _)
    have hlim1' := hM.hasRootRatioLiminfGtOne_of_le hQ₁ (le_max_left Q₁ Q₂) hlim1
    have hlim2' := hN.hasRootRatioLiminfGtOne_of_le hQ₂ (le_max_right Q₁ Q₂) hlim2
    refine ⟨Q, hQ, ?_⟩
    have heq : (fun p : ℕ ↦ ENNReal.ofReal
        (((M * N) (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / ((M * N) p) ^ ((p : ℝ)⁻¹))) =
        fun p : ℕ ↦
          ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)) *
          ENNReal.ofReal ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹)) := by
      funext p
      have hM1 : 0 ≤ (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹) :=
        div_nonneg (Real.rpow_nonneg (hM.isPosSeq _).le _) (Real.rpow_nonneg (hM.isPosSeq _).le _)
      rw [← ENNReal.ofReal_mul hM1]
      congr 1; simp only [Pi.mul_apply]
      rw [Real.mul_rpow (hM.isPosSeq _).le (hN.isPosSeq _).le,
        Real.mul_rpow (hM.isPosSeq _).le (hN.isPosSeq _).le]
      ring
    rw [heq]
    have hle : Filter.liminf (fun p : ℕ ↦
          ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹))) atTop *
        Filter.liminf (fun p : ℕ ↦
          ENNReal.ofReal ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹))) atTop ≤
        Filter.liminf (fun p : ℕ ↦
          ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)) *
          ENNReal.ofReal ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹))) atTop :=
      ENNReal.le_liminf_mul
    have hone : (1 : ℝ≥0∞) <
        Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
          (M p) ^ ((p : ℝ)⁻¹))) atTop *
        Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
          (N p) ^ ((p : ℝ)⁻¹))) atTop := by
      calc (1 : ℝ≥0∞)
          < Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal
              ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹))) atTop := by
            dsimp only [Q]; exact hlim2'
        _ = 1 * Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal
              ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹))) atTop :=
            (one_mul _).symm
        _ ≤ Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal
              ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹))) atTop *
            Filter.liminf (fun p : ℕ ↦ ENNReal.ofReal
              ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹))) atTop := by
            dsimp only [Q]; exact mul_le_mul_left hlim1'.le _
    exact hone.trans_le hle
  · rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
    refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun p q ↦ ?_⟩
    simp only [Pi.mul_apply]
    have hle := mul_le_mul (h1 p q) (h2 p q) (hN.isPosSeq _).le
      (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hC₁) _) (hM.isPosSeq p).le)
        (hM.isPosSeq q).le)
    rw [mul_pow]
    linarith

/-- Lemma `om1om6preservelemma` `(ii)`: if `M` satisfies root-ratio divergence to `+∞` and `N` has
moderate growth `(mg)`, then `M / N` satisfies `HasRootRatioLiminfGtOne`. -/
lemma om1om6preservelemma_ii {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N)
    (hMtop : HasRootRatioTendstoTop M) (hNmg : HasModerateGrowthSeq N) :
    HasRootRatioLiminfGtOne (M / N) := by
  obtain ⟨Q, hQ, hlim⟩ := hMtop
  obtain ⟨C, hC1, hC⟩ := exists_pow_mul_le_of_hasModerateGrowthSeq hN.isPosSeq hNmg
  refine ⟨Q, hQ, ?_⟩
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hev : ∀ᶠ p : ℕ in atTop,
      (2 : ℝ≥0∞) ≤ ENNReal.ofReal
        (((M / N) (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / ((M / N) p) ^ ((p : ℝ)⁻¹)) := by
    have hbd_M := hlim.eventually_gt_atTop (2 * C ^ (2 * Q))
    filter_upwards [hbd_M, eventually_ge_atTop (1 : ℕ)] with p hp hp1
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hNp : 0 < N p := hN.isPosSeq p
    have hNQp : 0 < N (Q * p) := hN.isPosSeq (Q * p)
    have hCpow : (N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) ≤ C ^ (2 * Q) * (N p) ^ ((p : ℝ)⁻¹) := by
      have hQp : (0 : ℝ) < ((Q * p : ℕ) : ℝ) := by positivity
      have h1 := Real.rpow_le_rpow hNQp.le (hC Q (by omega) p) (inv_nonneg.2 hQp.le)
      rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans hC1) _) (pow_nonneg hNp.le _),
        ← Real.rpow_natCast C (2 * p * Q ^ 2), ← Real.rpow_mul (zero_le_one.trans hC1),
        ← Real.rpow_natCast (N p) Q, ← Real.rpow_mul hNp.le] at h1
      have hexp1 : ((2 * p * Q ^ 2 : ℕ) : ℝ) * (((Q * p : ℕ) : ℝ)⁻¹) = ((2 * Q : ℕ) : ℝ) := by
        push_cast; field_simp [hQpos.ne', hpR.ne']
      have hexp2 : ((Q : ℕ) : ℝ) * (((Q * p : ℕ) : ℝ)⁻¹) = (p : ℝ)⁻¹ := by
        push_cast; field_simp [hQpos.ne']
      rwa [hexp1, hexp2, Real.rpow_natCast] at h1
    have hC2Q_pos : 0 < C ^ (2 * Q) := pow_pos (zero_lt_one.trans_le hC1) _
    have hdiv_ge : (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹) * (C ^ (2 * Q))⁻¹ ≤
        ((M / N) (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / ((M / N) p) ^ ((p : ℝ)⁻¹) := by
      simp only [Pi.div_apply]
      rw [Real.div_rpow (hM.isPosSeq _).le hNQp.le, Real.div_rpow (hM.isPosSeq _).le hNp.le]
      have heq : (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
          ((M p) ^ ((p : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹)) =
          ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)) *
            ((N p) ^ ((p : ℝ)⁻¹) / (N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹)) := by
        field_simp [(Real.rpow_pos_of_pos (hM.isPosSeq p) _).ne',
          (Real.rpow_pos_of_pos hNp _).ne', (Real.rpow_pos_of_pos hNQp _).ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (Real.rpow_nonneg (hM.isPosSeq _).le _)
          (Real.rpow_nonneg (hM.isPosSeq _).le _))
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hNQp _), inv_mul_le_iff₀ hC2Q_pos]
      simpa [mul_comm] using hCpow
    have h2 : (2 : ℝ) ≤ ((M / N) (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
        ((M / N) p) ^ ((p : ℝ)⁻¹) := by
      calc (2 : ℝ) = (2 * C ^ (2 * Q)) * (C ^ (2 * Q))⁻¹ := by field_simp [hC2Q_pos.ne']
        _ ≤ (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹) * (C ^ (2 * Q))⁻¹ := by
            gcongr
        _ ≤ ((M / N) (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / ((M / N) p) ^ ((p : ℝ)⁻¹) := hdiv_ge
    simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2
  exact lt_of_lt_of_le (by norm_num) (Filter.le_liminf_of_le (by isBoundedDefault) hev)

/-- Lemma `om1om6preservelemma` `(iii)`: if `M` has moderate growth `(mg)`, `N` satisfies
`HasRootRatioLiminfGtOne`, and `M / N` is log-convex, then `M / N` has moderate growth `(mg)`. -/
lemma om1om6preservelemma_iii {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N)
    (hdiv_log : IsLogConvexSeq (M / N)) (hMmg : HasModerateGrowthSeq M)
    (hN1 : HasRootRatioLiminfGtOne N) :
    HasModerateGrowthSeq (M / N) := by
  have hdiv_pos : IsPosSeq (M / N) := hM.isPosSeq.div hN.isPosSeq
  have hdiv_0 : (M / N) 0 = 1 := by
    simp [Pi.div_apply, hM.isNormalizedSeq.zero_eq_one, hN.isNormalizedSeq.zero_eq_one]
  obtain ⟨Q, hQ, hlim⟩ := hN1
  obtain ⟨c, hc1, hclim⟩ := exists_between hlim
  have hc_ne : c ≠ ⊤ := (lt_of_lt_of_le hclim le_top).ne
  have hcR : 1 < c.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal < c.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hc_ne).2 hc1
    simpa using h1
  obtain ⟨P, hP⟩ := eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf hclim)
  obtain ⟨C, hC1, hC⟩ := exists_pow_mul_le_of_hasModerateGrowthSeq hM.isPosSeq hMmg
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  let r : ℕ → ℝ := fun p ↦ ((M / N) (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) /
    ((M / N) p) ^ ((p : ℝ)⁻¹)
  have hratio_bd : ∀ p : ℕ, max 1 P ≤ p → r p ≤ C ^ (2 * Q) / c.toReal := by
    intro p hp
    have hp1 : 1 ≤ p := (le_max_left 1 P).trans hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hQp : (0 : ℝ) < ((Q * p : ℕ) : ℝ) := by positivity
    have hMp : 0 < M p := hM.isPosSeq p
    have hMQp : 0 < M (Q * p) := hM.isPosSeq (Q * p)
    have hNp : 0 < N p := hN.isPosSeq p
    have hNQp : 0 < N (Q * p) := hN.isPosSeq (Q * p)
    have hM_bd : (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) ≤ C ^ (2 * Q) * (M p) ^ ((p : ℝ)⁻¹) := by
      have h1 := Real.rpow_le_rpow hMQp.le (hC Q (by omega) p) (inv_nonneg.2 hQp.le)
      rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans hC1) _) (pow_nonneg hMp.le _),
        ← Real.rpow_natCast C (2 * p * Q ^ 2), ← Real.rpow_mul (zero_le_one.trans hC1),
        ← Real.rpow_natCast (M p) Q, ← Real.rpow_mul hMp.le] at h1
      have hexp1 : ((2 * p * Q ^ 2 : ℕ) : ℝ) * (((Q * p : ℕ) : ℝ)⁻¹) = ((2 * Q : ℕ) : ℝ) := by
        push_cast; field_simp [hQpos.ne', hpR.ne']
      have hexp2 : ((Q : ℕ) : ℝ) * (((Q * p : ℕ) : ℝ)⁻¹) = (p : ℝ)⁻¹ := by
        push_cast; field_simp [hQpos.ne']
      rwa [hexp1, hexp2, Real.rpow_natCast] at h1
    have hN_bd : c.toReal < (N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹) := by
      have hlt := hP p ((le_max_right 1 P).trans hp)
      rw [← ENNReal.ofReal_toReal hc_ne] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.rpow_pos_of_pos hNQp _)
        (Real.rpow_pos_of_pos hNp _))).1 hlt
    dsimp only [r]; simp only [Pi.div_apply]
    rw [Real.div_rpow hMQp.le hNQp.le, Real.div_rpow hMp.le hNp.le]
    have hdiv_eq :
        ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹)) /
          ((M p) ^ ((p : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹)) =
        ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)) /
          ((N (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (N p) ^ ((p : ℝ)⁻¹)) := by
      field_simp [(Real.rpow_pos_of_pos hMp _).ne', (Real.rpow_pos_of_pos hNp _).ne',
        (Real.rpow_pos_of_pos hNQp _).ne']
    rw [hdiv_eq]
    have h1 : (M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹) ≤ C ^ (2 * Q) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hMp _)).2 hM_bd
    exact div_le_div₀ (pow_nonneg (zero_le_one.trans hC1) _) h1 (by linarith) hN_bd.le
  set K := max 1 P
  set D := max 1 (max (C ^ (2 * Q) / c.toReal) ((Finset.range K).sup' ⟨0, Finset.mem_range.2
    (by omega)⟩ r))
  refine hasModerateGrowthSeq_of_root_ratio_bdd hdiv_pos hdiv_log hdiv_0 hQ ⟨D, le_max_left 1 _, ?_⟩
  intro p _
  rcases le_or_gt K p with hKp | hpK
  · exact (hratio_bd p hKp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Finset.le_sup' r (Finset.mem_range.2 hpK)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private lemma hasOmega1_of_hasRootRatioLiminfGtOne {M : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤)
    (h1 : HasRootRatioLiminfGtOne M) : HasOmega1 (assocWeightFun M) := by
  have hMtop' := (seqIota_eq_top_iff_tendsto hMpos).1 hMtop
  obtain ⟨Q, hQ, hlim⟩ := h1
  obtain ⟨c, hc1, hclim⟩ := exists_between hlim
  have hc_ne : c ≠ ⊤ := (lt_of_lt_of_le hclim le_top).ne
  have hcR : 1 < c.toReal := by
    have h : (1 : ℝ≥0∞).toReal < c.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hc_ne).2 hc1
    simpa using h
  obtain ⟨P, hP⟩ := eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf hclim)
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hcR).eventually_ge_atTop 2 |>.exists
  set R := Q ^ max k 1
  have hc_pow : 2 ≤ c.toReal ^ max k 1 :=
    hk.trans (pow_le_pow_right₀ hcR.le (le_max_left _ _))
  have hR1 : 1 ≤ R := one_le_pow₀ (by omega)
  set K₀ := max 1 P
  have hM_iter : ∀ j p : ℕ, K₀ ≤ p →
      (c.toReal) ^ j * (M p) ^ ((p : ℝ)⁻¹) ≤
        (M (Q ^ j * p)) ^ (((Q ^ j * p : ℕ) : ℝ)⁻¹) := by
    intro j p hp
    induction j with
    | zero => simp
    | succ m ih =>
      have hm_le : K₀ ≤ Q ^ m * p := hp.trans (Nat.le_mul_of_pos_left p (pow_pos (by omega) m))
      have h1 := hP (Q ^ m * p) ((le_max_right 1 P).trans hm_le)
      rw [← ENNReal.ofReal_toReal hc_ne] at h1
      have h1R := (ENNReal.ofReal_lt_ofReal_iff (div_pos
        (Real.rpow_pos_of_pos (hMpos _) _) (Real.rpow_pos_of_pos (hMpos _) _))).1 h1
      have hr_pos : 0 < (M (Q ^ m * p)) ^ (((Q ^ m * p : ℕ) : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (hMpos _) _
      rw [lt_div_iff₀ hr_pos] at h1R
      rw [pow_succ', pow_succ']
      calc c.toReal * c.toReal ^ m * (M p) ^ ((p : ℝ)⁻¹)
          = c.toReal * (c.toReal ^ m * (M p) ^ ((p : ℝ)⁻¹)) := by ring
        _ ≤ c.toReal * (M (Q ^ m * p)) ^ (((Q ^ m * p : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (M (Q * (Q ^ m * p))) ^ (((Q * (Q ^ m * p) : ℕ) : ℝ)⁻¹) := h1R.le
        _ = (M (Q * Q ^ m * p)) ^ (((Q * Q ^ m * p : ℕ) : ℝ)⁻¹) := by rw [mul_assoc]
  have hR_bound : ∀ p : ℕ, K₀ ≤ p → 2 ^ (R * p) * (M p) ^ R ≤ M (R * p) := fun p hp ↦ by
    have hp1 : 1 ≤ p := (le_max_left 1 P).trans hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hRpR : (0 : ℝ) < ((R * p : ℕ) : ℝ) := by positivity
    have hiter := (mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg (hMpos p).le _)).trans
      (hM_iter (max k 1) p hp)
    have hpow := Real.rpow_le_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg (hMpos p).le _))
      hiter hRpR.le
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hMpos p).le _), Real.rpow_natCast,
      ← Real.rpow_mul (hMpos p).le, ← Real.rpow_mul (hMpos (R * p)).le,
      inv_mul_cancel₀ hRpR.ne', Real.rpow_one] at hpow
    have hexp : (p : ℝ)⁻¹ * ((R * p : ℕ) : ℝ) = (R : ℝ) := by
      push_cast; field_simp [hpR.ne']
    rwa [hexp, Real.rpow_natCast] at hpow
  have hquot_ge1 : ∃ q₀ : ℕ, ∀ p ≥ q₀, 1 ≤ seqQuot M p := by
    have ht := (tendsto_order.1 (hMtop ▸ tendsto_seqQuot_seqIota hMpos hMlog)).1 1
      ENNReal.one_lt_top
    obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ht
    exact ⟨q₀, fun p hp ↦ ((ENNReal.ofReal_lt_ofReal_iff (seqQuot_pos hMpos p)).1
      (by simpa [ENNReal.ofReal_one] using hq₀ p hp)).le⟩
  obtain ⟨q₀, hq₀⟩ := hquot_ge1
  have hmono_ge : ∀ a b : ℕ, q₀ ≤ a → a ≤ b → M a ≤ M b := fun a b ha hab ↦ by
    have hq_prod : M b / M a = ∏ i ∈ Finset.Icc (a + 1) b, seqQuot M i := by
      have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right hab
      have hsdiff : Finset.Icc 1 b \ Finset.Icc 1 a = Finset.Icc (a + 1) b := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← div_div_div_cancel_right₀ (hMpos.ne_zero 0) (M b) (M a),
        div_eq_prod_seqQuot hMpos b, div_eq_prod_seqQuot hMpos a]
      have hsplit := Finset.prod_sdiff hsub (f := seqQuot M)
      rw [hsdiff] at hsplit
      rw [← hsplit, mul_div_cancel_right₀ _
        (Finset.prod_ne_zero_iff.2 fun x _ ↦ (seqQuot_pos hMpos x).ne')]
    rw [← one_le_div (hMpos a), hq_prod]
    exact Finset.one_le_prod₀ fun i hi ↦ hq₀ i (by have := (Finset.mem_Icc.1 hi).1; omega)
  set K₁ := max K₀ q₀
  let min_head := (Finset.range (R * K₁ + 1)).inf' ⟨0, Finset.mem_range.2 (by omega)⟩ M
  have hmin_head_pos : 0 < min_head := (Finset.lt_inf'_iff _).2 fun i _ ↦ hMpos i
  have hL_term : ∃ C₀ ≥ (1 : ℝ), ∀ t : ℝ≥0, 1 ≤ t →
      ∀ k : ℕ, M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k ≤
        C₀ * Real.exp ((R + 1 : ℝ) * (assocFun M t).toReal) := by
    let C₁ : ℝ := (M 0 / min_head) * (2 : ℝ) ^ (R * K₁) * (M (R * K₁) / M 0)
    let C₂ : ℝ := (M 0)⁻¹ ^ (R - 1) * (2 : ℝ) ^ R * (M (2 * R) / M 0)
    set C₀ := max 1 (max C₁ C₂)
    have hC₀ : 1 ≤ C₀ := le_max_left _ _
    refine ⟨C₀, hC₀, fun t ht1 k ↦ ?_⟩
    have htR1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have htR_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one htR1
    have hfin_t : assocFun M t ≠ ⊤ :=
      (assocFun_lt_top_of_lt_seqIota hMpos (hMtop ▸ ENNReal.coe_lt_top)).ne
    have hexp_term : ∀ m : ℕ, M 0 * (t : ℝ) ^ m / M m ≤ Real.exp (assocFun M t).toReal := fun m ↦ by
      have hle := ENNReal.toReal_mono hfin_t (assocFun_def M t ▸ le_iSup
        (fun q : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (t : ℝ) ^ q / M q))) m)
      rw [ENNReal.toReal_ofReal'] at hle
      have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
      rwa [Real.exp_log (div_pos (mul_pos (hMpos 0) (pow_pos htR_pos m)) (hMpos m))] at hexp
    rcases lt_or_ge k (R * K₁) with hk | hk
    · have hk_le : k ≤ R * K₁ := hk.le
      have hmin : min_head ≤ M k :=
        Finset.inf'_le M (Finset.mem_range.2 (by omega : k < R * K₁ + 1))
      have hpow_le : ((2 * t : ℝ≥0) : ℝ) ^ k ≤ (2 : ℝ) ^ (R * K₁) * (t : ℝ) ^ (R * K₁) := by
        rw [NNReal.coe_mul, NNReal.coe_ofNat]
        exact (pow_le_pow_right₀ (by linarith) hk_le).trans_eq (mul_pow 2 (t : ℝ) (R * K₁))
      have hC1_nn : 0 ≤ C₁ := by
        dsimp only [C₁]; exact mul_nonneg (mul_nonneg (div_pos (hMpos 0) hmin_head_pos).le
          (pow_nonneg (by norm_num) _)) (div_pos (hMpos (R * K₁)) (hMpos 0)).le
      have hterm1 : M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k ≤ C₁ * Real.exp (assocFun M t).toReal := by
        calc M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k
            ≤ M 0 * ((2 : ℝ) ^ (R * K₁) * (t : ℝ) ^ (R * K₁)) / min_head :=
              div_le_div₀ (mul_nonneg (hMpos 0).le (mul_nonneg (pow_nonneg (by norm_num) _)
                (pow_nonneg t.coe_nonneg _)))
                (mul_le_mul_of_nonneg_left hpow_le (hMpos 0).le) hmin_head_pos hmin
          _ = C₁ * (M 0 * (t : ℝ) ^ (R * K₁) / M (R * K₁)) := by
              dsimp only [C₁]
              field_simp [hMpos.ne_zero 0, hMpos.ne_zero (R * K₁), hmin_head_pos.ne']
          _ ≤ C₁ * Real.exp (assocFun M t).toReal :=
              mul_le_mul_of_nonneg_left (hexp_term (R * K₁)) hC1_nn
      have hle_exp : Real.exp (assocFun M t).toReal ≤
          Real.exp ((R + 1 : ℝ) * (assocFun M t).toReal) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (1 : ℝ) ≤ (R + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ R + 1)
        simpa using mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
      exact hterm1.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hle_exp
        (Real.exp_pos _).le (zero_le_one.trans hC₀))
    · set q := k / R
      set r := k % R
      have hqr : k = R * q + r := (Nat.div_add_mod k R).symm
      have hr_lt : r < R := Nat.mod_lt k (by omega)
      have hq_ge : K₁ ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
      have hq_K₀ : K₀ ≤ q := (le_max_left K₀ q₀).trans hq_ge
      have hq_q₀ : q₀ ≤ R * q :=
        (le_max_right K₀ q₀).trans (hq_ge.trans (Nat.le_mul_of_pos_left q hR1))
      have hM_mono : M (R * q) ≤ M k := hmono_ge (R * q) k hq_q₀ (by omega)
      have hR_bd : (2 : ℝ) ^ (R * q) * (M q) ^ R ≤ M (R * q) := hR_bound q hq_K₀
      have h2t_r : ((2 * t : ℝ≥0) : ℝ) ^ r ≤ ((2 * t : ℝ≥0) : ℝ) ^ R := by
        have h2t1 : (1 : ℝ) ≤ ((2 * t : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat]; linarith
        exact pow_le_pow_right₀ h2t1 hr_lt.le
      have ht_R : (t : ℝ) ^ R ≤ (M (2 * R) / M 0) * Real.exp (assocFun M t).toReal := by
        have h1 : (t : ℝ) ^ R ≤ (t : ℝ) ^ (2 * R) := pow_le_pow_right₀ htR1 (by omega)
        have h2 :
            (t : ℝ) ^ (2 * R) = (M (2 * R) / M 0) * (M 0 * (t : ℝ) ^ (2 * R) / M (2 * R)) := by
          field_simp [hMpos.ne_zero 0, hMpos.ne_zero (2 * R)]
        exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (hexp_term (2 * R))
          (div_pos (hMpos (2 * R)) (hMpos 0)).le)
      have hpow_q : (M 0 * (t : ℝ) ^ q / M q) ^ R ≤ Real.exp ((R : ℝ) * (assocFun M t).toReal) := by
        have h1 := pow_le_pow_left₀
          (div_nonneg (mul_nonneg (hMpos 0).le (pow_nonneg htR_pos.le _)) (hMpos q).le)
          (hexp_term q) R
        rwa [← Real.exp_nat_mul] at h1
      have h2t_nn : (0 : ℝ) ≤ ((2 * t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have hsplit : M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k ≤
          (M 0)⁻¹ ^ (R - 1) * (2 : ℝ) ^ R * (t : ℝ) ^ R * (M 0 * (t : ℝ) ^ q / M q) ^ R := by
        have h1 : M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k ≤
            M 0 * ((2 * t : ℝ≥0) : ℝ) ^ R * (((2 * t : ℝ≥0) : ℝ) ^ (R * q) / M (R * q)) := by
          have hM_mono' : M (R * q) ≤ M (R * q + r) := hqr ▸ hM_mono
          rw [hqr, pow_add]
          calc M 0 * (((2 * t : ℝ≥0) : ℝ) ^ (R * q) * ((2 * t : ℝ≥0) : ℝ) ^ r) / M (R * q + r)
              ≤ M 0 * (((2 * t : ℝ≥0) : ℝ) ^ (R * q) * ((2 * t : ℝ≥0) : ℝ) ^ R) / M (R * q) :=
                div_le_div₀ (mul_nonneg (hMpos 0).le (mul_nonneg (pow_nonneg h2t_nn _)
                  (pow_nonneg h2t_nn _)))
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2t_r
                    (pow_nonneg h2t_nn _)) (hMpos 0).le) (hMpos (R * q)) hM_mono'
            _ = M 0 * ((2 * t : ℝ≥0) : ℝ) ^ R * (((2 * t : ℝ≥0) : ℝ) ^ (R * q) / M (R * q)) := by
                ring
        have h2 : ((2 * t : ℝ≥0) : ℝ) ^ (R * q) / M (R * q) ≤ ((t : ℝ) ^ q / M q) ^ R := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_pow, div_pow, ← pow_mul]
          calc (2 : ℝ) ^ (R * q) * (t : ℝ) ^ (R * q) / M (R * q)
              ≤ (2 : ℝ) ^ (R * q) * (t : ℝ) ^ (R * q) / ((2 : ℝ) ^ (R * q) * (M q) ^ R) :=
                div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (by norm_num) _)
                  (pow_nonneg htR_pos.le _)) (mul_pos (pow_pos (by norm_num) _)
                  (pow_pos (hMpos q) _)) hR_bd
            _ = (t : ℝ) ^ (q * R) / (M q) ^ R := by
                rw [mul_comm q R]
                field_simp [(pow_pos (by norm_num) (R * q) : (0 : ℝ) < (2 : ℝ) ^ (R * q)).ne']
        have h3 : M 0 * ((2 * t : ℝ≥0) : ℝ) ^ R * ((t : ℝ) ^ q / M q) ^ R =
            (M 0)⁻¹ ^ (R - 1) * (2 : ℝ) ^ R * (t : ℝ) ^ R * (M 0 * (t : ℝ) ^ q / M q) ^ R := by
          have hM0_R : (M 0) ^ (R - 1) * M 0 = (M 0) ^ R := by
            nth_rw 2 [← pow_one (M 0)]; rw [← pow_add, show R - 1 + 1 = R by omega]
          rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_pow]
          rw [div_pow, div_pow, mul_pow, inv_pow]
          field_simp [hMpos.ne_zero 0, (pow_ne_zero R (hMpos q).ne')]
          rw [mul_comm (M 0), hM0_R]
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (hMpos 0).le
          (pow_nonneg h2t_nn _))).trans_eq h3)
      have hC2_pre : 0 ≤ (M 0)⁻¹ ^ (R - 1) * (2 : ℝ) ^ R :=
        mul_nonneg (pow_nonneg (inv_pos.2 (hMpos 0)).le _) (pow_nonneg (by norm_num) _)
      have hC2_nn : 0 ≤ C₂ := by
        dsimp only [C₂]; exact mul_nonneg hC2_pre (div_pos (hMpos (2 * R)) (hMpos 0)).le
      calc M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k
          ≤ (M 0)⁻¹ ^ (R - 1) * (2 : ℝ) ^ R * (t : ℝ) ^ R * (M 0 * (t : ℝ) ^ q / M q) ^ R :=
            hsplit
        _ ≤ (M 0)⁻¹ ^ (R - 1) * (2 : ℝ) ^ R * ((M (2 * R) / M 0) * Real.exp (assocFun M t).toReal) *
              Real.exp ((R : ℝ) * (assocFun M t).toReal) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_R hC2_pre) hpow_q
              (pow_nonneg (div_nonneg (mul_nonneg (hMpos 0).le (pow_nonneg htR_pos.le _))
                (hMpos q).le) _)
              (mul_nonneg hC2_pre (mul_nonneg (div_pos (hMpos (2 * R)) (hMpos 0)).le
                (Real.exp_pos _).le))
        _ = C₂ * Real.exp ((R + 1 : ℝ) * (assocFun M t).toReal) := by
            dsimp only [C₂]
            rw [show (R + 1 : ℝ) * (assocFun M t).toReal =
              (assocFun M t).toReal + (R : ℝ) * (assocFun M t).toReal by ring, Real.exp_add]
            ring
        _ ≤ C₀ * Real.exp ((R + 1 : ℝ) * (assocFun M t).toReal) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (Real.exp_pos _).le
  obtain ⟨C₀, hC₀, hC₀_bound⟩ := hL_term
  set Lf := max ((R + 1 : ℝ)) (max (Real.log C₀) (max (assocWeightFun M 2 : ℝ) 1))
  refine ⟨Lf, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun t ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have hmono : assocWeightFun M (2 * t) ≤ assocWeightFun M 2 := by
      have h1 : assocFun M (2 * t) ≤ assocFun M 2 := assocFun_monotone hMpos
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 zero_le)
      rw [assocWeightFun_def, assocWeightFun_def]
      exact ENNReal.toNNReal_mono
        (assocFun_lt_top_of_lt_seqIota hMpos (hMtop ▸ ENNReal.coe_lt_top)).ne h1
    have hLf : (assocWeightFun M 2 : ℝ) ≤ Lf :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (NNReal.coe_le_coe.2 hmono).trans
      (hLf.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (NNReal.coe_nonneg _))))
  · have h2tR_pos : (0 : ℝ) < ((2 * t : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; positivity
    have hsup : assocFun M (2 * t) ≤
        ENNReal.ofReal ((R + 1 : ℝ) * (assocFun M t).toReal + Real.log C₀) := by
      rw [assocFun_def]
      refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
      have hk := hC₀_bound t ht1.le k
      calc Real.log (M 0 * ((2 * t : ℝ≥0) : ℝ) ^ k / M k)
          ≤ Real.log (C₀ * Real.exp ((R + 1 : ℝ) * (assocFun M t).toReal)) :=
            Real.log_le_log (div_pos (mul_pos (hMpos 0) (pow_pos h2tR_pos k)) (hMpos k)) hk
        _ = (R + 1 : ℝ) * (assocFun M t).toReal + Real.log C₀ := by
            rw [Real.log_mul (zero_lt_one.trans_le hC₀).ne' (Real.exp_pos _).ne', Real.log_exp,
              add_comm]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (Real.log_nonneg hC₀)),
      assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' (2 * t),
      assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' t,
      ENNReal.coe_toReal, ENNReal.coe_toReal] at h1
    have hR1_le : (R + 1 : ℝ) ≤ Lf := le_max_left _ _
    have hC0_le : Real.log C₀ ≤ Lf := (le_max_left _ _).trans (le_max_right _ _)
    calc (assocWeightFun M (2 * t) : ℝ)
        ≤ (R + 1 : ℝ) * (assocWeightFun M t : ℝ) + Real.log C₀ := h1
      _ ≤ Lf * (assocWeightFun M t : ℝ) + Lf := by gcongr

private lemma hasOmega6_of_hasModerateGrowthSeq {M : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hM0 : M 0 = 1) (hMtop : seqIota M = ⊤)
    (hmg : HasModerateGrowthSeq M) : HasOmega6 (assocWeightFun M) := by
  have hMtop' := (seqIota_eq_top_iff_tendsto hMpos).1 hMtop
  obtain ⟨C, hC1, hC⟩ := hmg
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC1, fun t ↦ ?_⟩
  rw [← ENNReal.coe_toReal (r := assocWeightFun M t),
    ← ENNReal.coe_toReal (r := assocWeightFun M (Real.toNNReal C * t)),
    ← assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' t,
    ← assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' (Real.toNNReal C * t)]
  refine le_add_of_le_of_nonneg ?_ hCpos.le
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [assocFun_zero]
  · have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
    have hCtR : (0 : ℝ) < ((Real.toNNReal C * t : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal C hCpos.le]; exact mul_pos hCpos htR
    have hfin_Ct : assocFun M (Real.toNNReal C * t) ≠ ⊤ :=
      (assocFun_lt_top_of_lt_seqIota hMpos (hMtop ▸ ENNReal.coe_lt_top)).ne
    have hsup : assocFun M t ≤ ENNReal.ofReal ((assocFun M (Real.toNNReal C * t)).toReal / 2) := by
      rw [assocFun_def]
      refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
      have hp_double : (M 0 * (t : ℝ) ^ p / M p) ^ 2 ≤
          M 0 * ((Real.toNNReal C * t : ℝ≥0) : ℝ) ^ (2 * p) / M (2 * p) := by
        have h2p := hC p p
        rw [show p + p = 2 * p by ring, mul_assoc, ← sq] at h2p
        rw [hM0, one_mul, one_mul, div_pow, NNReal.coe_mul, Real.coe_toNNReal C hCpos.le, mul_pow,
          div_le_div_iff₀ (pow_pos (hMpos p) 2) (hMpos (2 * p))]
        calc ((t : ℝ) ^ p) ^ 2 * M (2 * p)
            = (t : ℝ) ^ (2 * p) * M (2 * p) := by rw [← pow_mul, mul_comm p 2]
          _ ≤ (t : ℝ) ^ (2 * p) * (C ^ (2 * p) * (M p) ^ 2) :=
              mul_le_mul_of_nonneg_left h2p (pow_nonneg htR.le _)
          _ = C ^ (2 * p) * (t : ℝ) ^ (2 * p) * (M p) ^ 2 := by ring
      have hfin_term : M 0 * ((Real.toNNReal C * t : ℝ≥0) : ℝ) ^ (2 * p) / M (2 * p) ≤
          Real.exp (assocFun M (Real.toNNReal C * t)).toReal := by
        have hle := ENNReal.toReal_mono hfin_Ct (assocFun_def M (Real.toNNReal C * t) ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal
            (Real.log (M 0 * ((Real.toNNReal C * t : ℝ≥0) : ℝ) ^ q / M q))) (2 * p))
        rw [ENNReal.toReal_ofReal'] at hle
        have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
        rwa [Real.exp_log (div_pos (mul_pos (hMpos 0) (pow_pos hCtR (2 * p)))
          (hMpos (2 * p)))] at hexp
      have hlog : 2 * Real.log (M 0 * (t : ℝ) ^ p / M p) ≤
          (assocFun M (Real.toNNReal C * t)).toReal := by
        have hpos_m : 0 < M 0 * (t : ℝ) ^ p / M p :=
          div_pos (mul_pos (hMpos 0) (pow_pos htR p)) (hMpos p)
        calc 2 * Real.log (M 0 * (t : ℝ) ^ p / M p)
            = ((2 : ℕ) : ℝ) * Real.log (M 0 * (t : ℝ) ^ p / M p) := by norm_num
          _ = Real.log ((M 0 * (t : ℝ) ^ p / M p) ^ 2) := (Real.log_pow _ 2).symm
          _ ≤ Real.log (Real.exp (assocFun M (Real.toNNReal C * t)).toReal) :=
              Real.log_le_log (pow_pos hpos_m 2) (hp_double.trans hfin_term)
          _ = (assocFun M (Real.toNNReal C * t)).toReal := Real.log_exp _
      linarith
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
    rw [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (by norm_num))] at h1
    linarith

private lemma hasRootRatioLiminfGtOne_of_hasOmega1 {M : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hM0 : M 0 = 1) (hMtop : seqIota M = ⊤)
    (hω1 : HasOmega1 (assocWeightFun M)) : HasRootRatioLiminfGtOne M := by
  have hMtop' := (seqIota_eq_top_iff_tendsto hMpos).1 hMtop
  obtain ⟨L, hL1, hL⟩ := hω1
  set Q := ⌈L⌉₊ + 1
  have hQ2 : 2 ≤ Q := by
    have : 1 ≤ ⌈L⌉₊ := Nat.one_le_ceil_iff.2 (zero_lt_one.trans_le hL1)
    omega
  have hLQ : L ≤ (Q : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨Q, hQ2, ?_⟩
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hpow_Q : ∀ p : ℕ, 1 ≤ p → 2 ^ (Q * p) * Real.exp (-L) * (M p) ^ Q ≤ M (Q * p) := fun p _ ↦ by
    have hrev := logConvexMinorant_eq_self hMpos hMlog p
    have hS_ne : {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
        x = (t : ℝ) ^ p / Real.exp (assocFun M t).toReal}.Nonempty :=
      ⟨_, 1, one_pos, hMtop ▸ ENNReal.coe_lt_top, rfl⟩
    rw [logConvexMinorant_eq_sSup_Ioo hMpos (zero_lt_seqIota hMpos hMlog) p, hM0, one_mul] at hrev
    have hsup : sSup {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
        x = (t : ℝ) ^ p / Real.exp (assocFun M t).toReal} ≤
        ((M (Q * p) * Real.exp L) / (2 : ℝ) ^ (Q * p)) ^ ((Q : ℝ)⁻¹) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨t, ht0, -, rfl⟩
      have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht0
      have hfin_2t : assocFun M (2 * t) ≠ ⊤ :=
        (assocFun_lt_top_of_lt_seqIota hMpos (hMtop ▸ ENNReal.coe_lt_top)).ne
      have hterm_2t : ((2 * t : ℝ≥0) : ℝ) ^ (Q * p) / M (Q * p) ≤
          Real.exp (assocFun M (2 * t)).toReal := by
        have hle := ENNReal.toReal_mono hfin_2t (assocFun_def M (2 * t) ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal
            (Real.log (M 0 * ((2 * t : ℝ≥0) : ℝ) ^ q / M q))) (Q * p))
        rw [ENNReal.toReal_ofReal'] at hle
        have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
        have h2t_pos : (0 : ℝ) < ((2 * t : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_mul, NNReal.coe_ofNat]; positivity
        rw [Real.exp_log (div_pos (mul_pos (hMpos 0) (pow_pos h2t_pos (Q * p)))
          (hMpos (Q * p))), hM0, one_mul] at hexp
        exact hexp
      have h2t_exp : Real.exp (assocFun M (2 * t)).toReal ≤
          Real.exp L * Real.exp ((Q : ℝ) * (assocFun M t).toReal) := by
        have h1 := hL t
        rw [← ENNReal.coe_toReal (r := assocWeightFun M t),
          ← ENNReal.coe_toReal (r := assocWeightFun M (2 * t)),
          ← assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' t,
          ← assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' (2 * t)] at h1
        have h2 : (assocFun M (2 * t)).toReal ≤ (Q : ℝ) * (assocFun M t).toReal + L :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_right hLQ ENNReal.toReal_nonneg) le_rfl)
        calc Real.exp (assocFun M (2 * t)).toReal
            ≤ Real.exp ((Q : ℝ) * (assocFun M t).toReal + L) := Real.exp_le_exp.2 h2
          _ = Real.exp L * Real.exp ((Q : ℝ) * (assocFun M t).toReal) := by
              rw [Real.exp_add, mul_comm]
      have hpow_bd : ((t : ℝ) ^ p / Real.exp (assocFun M t).toReal) ^ Q ≤
          M (Q * p) * Real.exp L / (2 : ℝ) ^ (Q * p) := by
        rw [div_pow, ← pow_mul, mul_comm p Q, ← Real.exp_nat_mul]
        have h1 : (2 : ℝ) ^ (Q * p) * (t : ℝ) ^ (Q * p) / M (Q * p) ≤
            Real.exp L * Real.exp ((Q : ℝ) * (assocFun M t).toReal) := by
          have hmul_eq : ((2 * t : ℝ≥0) : ℝ) ^ (Q * p) = (2 : ℝ) ^ (Q * p) * (t : ℝ) ^ (Q * p) := by
            rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_pow]
          exact hmul_eq ▸ hterm_2t.trans h2t_exp
        rw [div_le_div_iff₀ (Real.exp_pos _) (pow_pos (by norm_num) _)]
        have h1' : (2 : ℝ) ^ (Q * p) * (t : ℝ) ^ (Q * p) ≤
            M (Q * p) * Real.exp L * Real.exp ((Q : ℝ) * (assocFun M t).toReal) := by
          have h := (div_le_iff₀ (hMpos (Q * p))).1 h1
          linarith
        linarith
      have hpow := Real.rpow_le_rpow
        (pow_nonneg (div_nonneg (pow_nonneg htR.le _) (Real.exp_pos _).le) _)
        hpow_bd (inv_nonneg.2 hQpos.le)
      rwa [← Real.rpow_natCast ((t : ℝ) ^ p / Real.exp (assocFun M t).toReal) Q,
        ← Real.rpow_mul (div_nonneg (pow_nonneg htR.le _) (Real.exp_pos _).le),
        mul_inv_cancel₀ hQpos.ne', Real.rpow_one] at hpow
    rw [hrev] at hsup
    have hpow := Real.rpow_le_rpow (hMpos p).le hsup hQpos.le
    rw [← Real.rpow_mul (div_nonneg (mul_nonneg (hMpos (Q * p)).le (Real.exp_pos _).le)
        (pow_nonneg (by norm_num) _)),
      inv_mul_cancel₀ hQpos.ne', Real.rpow_one, Real.rpow_natCast,
      le_div_iff₀ (pow_pos (by norm_num) _)] at hpow
    rw [Real.exp_neg]
    calc (2 : ℝ) ^ (Q * p) * (Real.exp L)⁻¹ * (M p) ^ Q
        = ((M p) ^ Q * (2 : ℝ) ^ (Q * p)) * (Real.exp L)⁻¹ := by ring
      _ ≤ (M (Q * p) * Real.exp L) * (Real.exp L)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (inv_pos.2 (Real.exp_pos L)).le
      _ = M (Q * p) := mul_inv_cancel_right₀ (Real.exp_pos L).ne' _
  have hlim_exp : Tendsto (fun p : ℕ ↦ 2 * Real.exp (-L / ((Q * p : ℕ) : ℝ))) atTop (𝓝 2) := by
    have h0 : Tendsto (fun p : ℕ ↦ -L / ((Q * p : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcast : (fun p : ℕ ↦ -L / ((Q * p : ℕ) : ℝ)) =
          fun p : ℕ ↦ (-L / Q) * (p : ℝ)⁻¹ := funext fun p ↦ by push_cast; ring
      rw [hcast]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (-L / Q)
    have hexp := (Real.continuous_exp.continuousAt.tendsto.comp h0).const_mul 2
    simpa only [Function.comp_def, Real.exp_zero, mul_one] using hexp
  have hev : ∀ᶠ p : ℕ in atTop,
      ((3 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal
        ((M (Q * p)) ^ (((Q * p : ℕ) : ℝ)⁻¹) / (M p) ^ ((p : ℝ)⁻¹)) := by
    filter_upwards [hlim_exp.eventually (le_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)),
      eventually_ge_atTop (1 : ℕ)] with p hp hp1
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hQpR : (0 : ℝ) < ((Q * p : ℕ) : ℝ) := by positivity
    have h1 := hpow_Q p hp1
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le)
        (pow_nonneg (hMpos p).le _)) h1 (inv_nonneg.2 hQpR.le)
    rw [Real.mul_rpow (mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le)
        (pow_nonneg (hMpos p).le _),
      Real.mul_rpow (pow_nonneg (by norm_num) _) (Real.exp_pos _).le,
      ← Real.rpow_natCast 2 (Q * p), ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ hQpR.ne', Real.rpow_one,
      ← Real.exp_mul, ← Real.rpow_natCast (M p) Q, ← Real.rpow_mul (hMpos p).le] at hpow
    have hexp : ((Q : ℕ) : ℝ) * (((Q * p : ℕ) : ℝ)⁻¹) = (p : ℝ)⁻¹ := by
      push_cast; field_simp [hQpos.ne']
    rw [hexp, ← div_eq_mul_inv (-L), ← le_div_iff₀ (Real.rpow_pos_of_pos (hMpos p) _)] at hpow
    have h32 : ENNReal.ofReal (((3 / 2 : ℝ≥0) : ℝ)) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.ofReal_coe_nnreal
    rw [← h32]
    exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num at hp ⊢; exact hp) hpow)
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (by norm_num))
    (Filter.le_liminf_of_le (by isBoundedDefault) hev)

private lemma hasModerateGrowthSeq_of_assocWeightFun_hasOmega6 {M : ℕ → ℝ}
    (hMpos : IsPosSeq M) (hMlog : IsLogConvexSeq M) (hMtop : seqIota M = ⊤) (hM0 : 1 ≤ M 0)
    (hω6 : HasOmega6 (assocWeightFun M)) : HasModerateGrowthSeq M := by
  have hMtop' := (seqIota_eq_top_iff_tendsto hMpos).1 hMtop
  obtain ⟨H, hH1, hH⟩ := hω6
  have hHpos : 0 < H := zero_lt_one.trans_le hH1
  set H₁ : ℝ≥0 := Real.toNNReal H
  have hH₁_R : (H₁ : ℝ) = H := Real.coe_toNNReal H hHpos.le
  have hH₁_pos : 0 < H₁ := Real.toNNReal_pos.2 hHpos
  set D : ℝ := Real.exp H * H
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hHpos.le) hH1
  refine hasModerateGrowthSeq_of_double_bound hMpos hMlog hD1 fun p ↦ ?_
  cases p with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul, sq]
    exact le_mul_of_one_le_left (hMpos 0).le hM0
  | succ q =>
    set n := q + 1
    have hrev := logConvexMinorant_eq_self hMpos hMlog (2 * n)
    rw [logConvexMinorant_eq_sSup_Ioo hMpos (zero_lt_seqIota hMpos hMlog) (2 * n)] at hrev
    have hS_ne : {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
        x = (t : ℝ) ^ (2 * n) / Real.exp (assocFun M t).toReal}.Nonempty :=
      ⟨_, 1, one_pos, hMtop ▸ ENNReal.coe_lt_top, rfl⟩
    have hterm_n : ∀ u : ℝ≥0, 0 < u →
        (u : ℝ) ^ n / Real.exp (assocFun M u).toReal ≤ M n / M 0 := fun u hu ↦ by
      have huR : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.2 hu
      have hfin_u : assocFun M u ≠ ⊤ :=
        (assocFun_lt_top_of_lt_seqIota hMpos (hMtop ▸ ENNReal.coe_lt_top)).ne
      have hle := ENNReal.toReal_mono hfin_u (assocFun_def M u ▸ le_iSup
        (fun r : ℕ ↦ ENNReal.ofReal (Real.log (M 0 * (u : ℝ) ^ r / M r))) n)
      rw [ENNReal.toReal_ofReal'] at hle
      have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
      rw [Real.exp_log (div_pos (mul_pos (hMpos 0) (pow_pos huR n)) (hMpos n)),
        div_le_iff₀ (hMpos n)] at hexp
      rw [div_le_div_iff₀ (Real.exp_pos _) (hMpos 0)]; nlinarith
    have hsup : sSup {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
        x = (t : ℝ) ^ (2 * n) / Real.exp (assocFun M t).toReal} ≤
        Real.exp H * H ^ (2 * n) * (M n / M 0) ^ 2 := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨t, ht0, -, rfl⟩
      set u : ℝ≥0 := t / H₁
      have hu0 : 0 < u := div_pos ht0 hH₁_pos
      have hHu : H₁ * u = t := mul_div_cancel₀ t hH₁_pos.ne'
      have h6 := hH u
      rw [hHu, ← ENNReal.coe_toReal (r := assocWeightFun M u),
        ← ENNReal.coe_toReal (r := assocWeightFun M t),
        ← assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' u,
        ← assocFun_eq_coe_assocWeightFun_of_tendsto hMpos hMtop' t] at h6
      have hexp6 : (Real.exp (assocFun M u).toReal) ^ 2 ≤
          Real.exp H * Real.exp (assocFun M t).toReal := by
        calc (Real.exp (assocFun M u).toReal) ^ 2
            = Real.exp (2 * (assocFun M u).toReal) := by
              rw [sq, ← Real.exp_add, two_mul]
          _ ≤ Real.exp ((assocFun M t).toReal + H) := Real.exp_le_exp.2 h6
          _ = Real.exp H * Real.exp (assocFun M t).toReal := by rw [Real.exp_add, mul_comm]
      have hinv6 : (Real.exp (assocFun M t).toReal)⁻¹ ≤
          Real.exp H * ((Real.exp (assocFun M u).toReal) ^ 2)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        calc (1 : ℝ)
            = ((Real.exp (assocFun M u).toReal) ^ 2)⁻¹ *
                (Real.exp (assocFun M u).toReal) ^ 2 :=
              (inv_mul_cancel₀ (pow_pos (Real.exp_pos _) 2).ne').symm
          _ ≤ ((Real.exp (assocFun M u).toReal) ^ 2)⁻¹ *
                (Real.exp H * Real.exp (assocFun M t).toReal) :=
              mul_le_mul_of_nonneg_left hexp6 (inv_nonneg.2 (sq_nonneg _))
          _ = Real.exp H * ((Real.exp (assocFun M u).toReal) ^ 2)⁻¹ *
                Real.exp (assocFun M t).toReal := by ring
      have ht_eq : (t : ℝ) ^ (2 * n) = H ^ (2 * n) * ((u : ℝ) ^ n) ^ 2 := by
        have h1 : (t : ℝ) = H * (u : ℝ) := by
          have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hHu
          rw [NNReal.coe_mul, hH₁_R] at this
          exact this.symm
        rw [h1, mul_pow, ← pow_mul, mul_comm n 2]
      calc (t : ℝ) ^ (2 * n) / Real.exp (assocFun M t).toReal
          = (H ^ (2 * n) * ((u : ℝ) ^ n) ^ 2) * (Real.exp (assocFun M t).toReal)⁻¹ := by
            rw [ht_eq, div_eq_mul_inv]
        _ ≤ (H ^ (2 * n) * ((u : ℝ) ^ n) ^ 2) *
              (Real.exp H * ((Real.exp (assocFun M u).toReal) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv6
              (mul_nonneg (pow_nonneg hHpos.le _) (sq_nonneg _))
        _ = Real.exp H * H ^ (2 * n) * ((u : ℝ) ^ n / Real.exp (assocFun M u).toReal) ^ 2 := by
            rw [div_pow, div_eq_mul_inv]; ring
        _ ≤ Real.exp H * H ^ (2 * n) * (M n / M 0) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (pow_nonneg u.coe_nonneg _) (Real.exp_pos _).le)
                (hterm_n u hu0) 2)
              (mul_nonneg (Real.exp_pos _).le (pow_nonneg hHpos.le _))
    have hM2n : M (2 * n) ≤ (Real.exp H / M 0) * H ^ (2 * n) * (M n) ^ 2 := by
      calc M (2 * n) = M 0 * sSup {x : ℝ | ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < seqIota M ∧
            x = (t : ℝ) ^ (2 * n) / Real.exp (assocFun M t).toReal} := hrev.symm
        _ ≤ M 0 * (Real.exp H * H ^ (2 * n) * (M n / M 0) ^ 2) :=
            mul_le_mul_of_nonneg_left hsup (hMpos 0).le
        _ = (Real.exp H / M 0) * H ^ (2 * n) * (M n) ^ 2 := by
            rw [div_pow]; field_simp [hMpos.ne_zero 0]
    have h1 : Real.exp H / M 0 ≤ (Real.exp H) ^ (2 * n) := by
      calc Real.exp H / M 0 ≤ Real.exp H := div_le_self (Real.exp_pos _).le hM0
        _ ≤ (Real.exp H) ^ (2 * n) := le_self_pow₀ (Real.one_le_exp hHpos.le) (by omega)
    calc M (2 * n) ≤ (Real.exp H / M 0) * H ^ (2 * n) * (M n) ^ 2 := hM2n
      _ ≤ (Real.exp H) ^ (2 * n) * H ^ (2 * n) * (M n) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (pow_nonneg hHpos.le _)) (sq_nonneg _)
      _ = D ^ (2 * n) * (M n) ^ 2 := by dsimp only [D]; rw [mul_pow]

/-- Section 5.3 `(i)`: for `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω₁)` iff `HasRootRatioLiminfGtOne M`. -/
lemma hasOmega1_assocWeightFun_iff {M : ℕ → ℝ} (hM : InLC M) :
    HasOmega1 (assocWeightFun M) ↔ HasRootRatioLiminfGtOne M :=
  ⟨hasRootRatioLiminfGtOne_of_hasOmega1 hM.isPosSeq hM.isLogConvexSeq hM.isNormalizedSeq.zero_eq_one
    hM.seqIota_eq_top,
   hasOmega1_of_hasRootRatioLiminfGtOne hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top⟩

/-- Section 5.3 `(ii)`: for `M ∈ ℒ𝒞`, `ω_M` satisfies `(ω₆)` iff `M` has moderate growth `(mg)`. -/
lemma hasOmega6_assocWeightFun_iff {M : ℕ → ℝ} (hM : InLC M) :
    HasOmega6 (assocWeightFun M) ↔ HasModerateGrowthSeq M :=
  ⟨hasModerateGrowthSeq_of_assocWeightFun_hasOmega6 hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top
    (le_of_eq hM.isNormalizedSeq.zero_eq_one.symm),
   hasOmega6_of_hasModerateGrowthSeq hM.isPosSeq hM.isNormalizedSeq.zero_eq_one hM.seqIota_eq_top⟩

/-- Corollary `mainthmsindexcor` `(i)`: positivity of `γ` and finiteness of `γ̄` under `⋆̌` for
associated weight functions of sequences in `ℒ𝒞`. -/
lemma mainthmsindexcor_i {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N) :
    (0 < gammaIndex (assocWeightFun M) → 0 < gammaIndex (assocWeightFun N) →
      gammaIndex (assocWeightFun (M * N)) =
        gammaIndex (lowerConj (assocWeightFun M) (assocWeightFun N)) ∧
      0 < gammaIndex (lowerConj (assocWeightFun M) (assocWeightFun N))) ∧
    (gammaBarIndex (assocWeightFun M) < ⊤ → gammaBarIndex (assocWeightFun N) < ⊤ →
      gammaBarIndex (assocWeightFun (M * N)) =
        gammaBarIndex (lowerConj (assocWeightFun M) (assocWeightFun N)) ∧
      gammaBarIndex (lowerConj (assocWeightFun M) (assocWeightFun N)) < ⊤) := by
  have hwM := isWeightFun_assocWeightFun hM.isPosSeq hM.tendsto_root
  have hwN := isWeightFun_assocWeightFun hN.isPosSeq hN.tendsto_root
  have heq : assocWeightFun (M * N) = lowerConj (assocWeightFun M) (assocWeightFun N) :=
    funext fun t ↦ lowerConj_assocWeightFun_eq hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top
      hN.isPosSeq hN.isLogConvexSeq hN.seqIota_eq_top t
  refine ⟨fun hγM hγN ↦ ?_, fun hγM hγN ↦ ?_⟩
  · exact ⟨by rw [heq],
      (lt_of_lt_of_le hγM le_self_add).trans_le (lowertransformindexthm_i hwM hwN hγM hγN)⟩
  · exact ⟨by rw [heq],
      (gammaBarIndex_lowerConj_le_add hwM hwN).trans_lt (ENNReal.add_lt_top.2 ⟨hγM, hγN⟩)⟩

/-- Corollary `mainthmsindexcor` `(ii)`: positivity of `γ(ω_M ⋆̂ ω_N) = γ(ω_{M/N})` when `M`
satisfies root-ratio divergence to `+∞` and `γ̄(ω_N) < +∞`. -/
lemma mainthmsindexcor_ii {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N)
    (hdiv_log : IsLogConvexSeq (M / N)) (htri : SeqTriangle N M)
    (hMtop : HasRootRatioTendstoTop M)
    (hN_top : gammaBarIndex (assocWeightFun N) < ⊤) :
    gammaIndex (upperConj (assocWeightFun M) (assocWeightFun N)) =
        gammaIndex (assocWeightFun (M / N)) ∧
      0 < gammaIndex (assocWeightFun (M / N)) := by
  have hdiv_pos : IsPosSeq (M / N) := hM.isPosSeq.div hN.isPosSeq
  have hdiv_tend := seqTriangle_tendsto_div_root hM.isPosSeq hN.isPosSeq htri
  have hdiv_iota : seqIota (M / N) = ⊤ := (seqIota_eq_top_iff_tendsto hdiv_pos).2 hdiv_tend
  have hwN := isWeightFun_assocWeightFun hN.isPosSeq hN.tendsto_root
  have hwdiv := isWeightFun_assocWeightFun hdiv_pos hdiv_tend
  have hNmg : HasModerateGrowthSeq N :=
    (hasOmega6_assocWeightFun_iff hN).1 ((hasOmega6_iff_gammaBarIndex_lt_top hwN).2 hN_top)
  have h1 := om1om6preservelemma_ii hM hN hMtop hNmg
  have hω1 := hasOmega1_of_hasRootRatioLiminfGtOne hdiv_pos hdiv_log hdiv_iota h1
  have heq : upperConj (assocWeightFun M) (assocWeightFun N) = assocWeightFun (M / N) :=
    funext fun t ↦ upperConj_assocWeightFun_eq_of_isLogConvexSeq
      hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top
      hN.isPosSeq hN.isLogConvexSeq hN.seqIota_eq_top hdiv_log htri t
  exact ⟨heq ▸ rfl, (hasOmega1_iff_gammaIndex_pos hwdiv).1 hω1⟩

/-- Corollary `mainthmsindexcor` `(iii)`: finiteness of `γ̄(ω_M ⋆̂ ω_N) = γ̄(ω_{M/N})` when
`γ̄(ω_M) < +∞` and `0 < γ(ω_N)`. -/
lemma mainthmsindexcor_iii {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N)
    (hdiv_log : IsLogConvexSeq (M / N)) (htri : SeqTriangle N M)
    (hM_top : gammaBarIndex (assocWeightFun M) < ⊤)
    (hN_pos : 0 < gammaIndex (assocWeightFun N)) :
    gammaBarIndex (upperConj (assocWeightFun M) (assocWeightFun N)) =
        gammaBarIndex (assocWeightFun (M / N)) ∧
      gammaBarIndex (assocWeightFun (M / N)) < ⊤ := by
  have hdiv_pos : IsPosSeq (M / N) := hM.isPosSeq.div hN.isPosSeq
  have hdiv_tend := seqTriangle_tendsto_div_root hM.isPosSeq hN.isPosSeq htri
  have hdiv_iota : seqIota (M / N) = ⊤ := (seqIota_eq_top_iff_tendsto hdiv_pos).2 hdiv_tend
  have hwM := isWeightFun_assocWeightFun hM.isPosSeq hM.tendsto_root
  have hwN := isWeightFun_assocWeightFun hN.isPosSeq hN.tendsto_root
  have hwdiv := isWeightFun_assocWeightFun hdiv_pos hdiv_tend
  have hMmg : HasModerateGrowthSeq M :=
    (hasOmega6_assocWeightFun_iff hM).1 ((hasOmega6_iff_gammaBarIndex_lt_top hwM).2 hM_top)
  have hN1 : HasRootRatioLiminfGtOne N :=
    (hasOmega1_assocWeightFun_iff hN).1 ((hasOmega1_iff_gammaIndex_pos hwN).2 hN_pos)
  have hdiv_mg := om1om6preservelemma_iii hM hN hdiv_log hMmg hN1
  have hdiv_0 : (M / N) 0 = 1 := by
    simp [Pi.div_apply, hM.isNormalizedSeq.zero_eq_one, hN.isNormalizedSeq.zero_eq_one]
  have hω6 := hasOmega6_of_hasModerateGrowthSeq hdiv_pos hdiv_0 hdiv_iota hdiv_mg
  have heq : upperConj (assocWeightFun M) (assocWeightFun N) = assocWeightFun (M / N) :=
    funext fun t ↦ upperConj_assocWeightFun_eq_of_isLogConvexSeq
      hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top
      hN.isPosSeq hN.isLogConvexSeq hN.seqIota_eq_top hdiv_log htri t
  exact ⟨heq ▸ rfl, (hasOmega6_iff_gammaBarIndex_lt_top hwdiv).1 hω6⟩

/-! ### Big-$O$ and Little-$o$ Comparison Criteria (`multlemma65`, `divlemma65`) -/

/-- When `N p ^ (1 / p) → +∞`, any geometric progression `B^p` with `B > 0` is bounded above by
`A * N p` for some constant `A ≥ 1`. -/
lemma exists_const_mul_le_of_tendsto_root {N : ℕ → ℝ} (hN : IsPosSeq N)
    (hNtop : Tendsto (fun p : ℕ ↦ (N p) ^ ((p : ℝ)⁻¹)) atTop atTop) {B : ℝ} (hB : 0 < B) :
    ∃ A ≥ (1 : ℝ), ∀ p : ℕ, B ^ p ≤ A * N p := by
  obtain ⟨P, hP⟩ := eventually_atTop.1 (hNtop.eventually_ge_atTop B)
  let A := max 1 ((Finset.range (max P 1)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩
    fun p ↦ B ^ p / N p)
  refine ⟨A, le_max_left 1 _, fun p ↦ ?_⟩
  rcases lt_or_ge p (max P 1) with hp | hp
  · have hle := (Finset.le_sup' (fun q ↦ B ^ q / N q) (Finset.mem_range.2 hp)).trans
      (le_max_right 1 _)
    rwa [div_le_iff₀ (hN p)] at hle
  · have hp1 : 1 ≤ p := (le_max_right P 1).trans hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have hB_le := hP p ((le_max_left P 1).trans hp)
    have hpow := Real.rpow_le_rpow hB.le hB_le hpR.le
    rw [← Real.rpow_mul (hN p).le, inv_mul_cancel₀ hpR.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow.trans (le_mul_of_one_le_left (hN p).le (le_max_left 1 _))

private lemma weightTriangle_assocWeightFun_of_pow_mul_le {P Q : ℕ → ℝ}
    (hPpos : IsPosSeq P) (hPtop : seqIota P = ⊤)
    (hQpos : IsPosSeq Q) (hQtop : seqIota Q = ⊤)
    (hstep : ∀ c : ℕ, 1 ≤ c → ∃ A ≥ (1 : ℝ), ∀ p : ℕ, P (c * p) / P 0 ≤ A * (Q p / Q 0) ^ c) :
    WeightTriangle (assocWeightFun P) (assocWeightFun Q) := by
  have hPtop' := (seqIota_eq_top_iff_tendsto hPpos).1 hPtop
  have hQtop' := (seqIota_eq_top_iff_tendsto hQpos).1 hQtop
  have hwP := isWeightFun_assocWeightFun hPpos hPtop'
  have hwQ := isWeightFun_assocWeightFun hQpos hQtop'
  refine (weightTriangle_iff_forall_pos hwP hwQ).2 fun ε hε ↦ ?_
  obtain ⟨c, hc⟩ := exists_nat_gt (max ε⁻¹ 1)
  have hc1 : 1 ≤ c := Nat.one_le_cast.1 ((le_max_right ε⁻¹ 1).trans hc.le)
  have hcR_pos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hcε : (c : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hcR_pos hε).2 ((le_max_left ε⁻¹ 1).trans hc.le)
  obtain ⟨A, hA1, hA⟩ := hstep c hc1
  refine ⟨max (Real.log A / c + 1) 1, le_max_right _ _, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [assocWeightFun_def, assocFun_zero, ENNReal.toNNReal_zero, NNReal.coe_zero,
      mul_zero, zero_add]
    exact le_trans zero_le_one (le_max_right _ _)
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
    have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 htpos
    have hfinP : assocFun P t ≠ ⊤ :=
      (assocFun_lt_top_of_lt_seqIota hPpos (hPtop ▸ ENNReal.coe_lt_top)).ne
    have hsup : assocFun Q t ≤
        ENNReal.ofReal ((c : ℝ)⁻¹ * (assocFun P t).toReal + Real.log A / c) := by
      rw [assocFun_def]
      refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
      have hterm_P : P 0 * (t : ℝ) ^ (c * p) / P (c * p) ≤ Real.exp (assocFun P t).toReal := by
        have hle := ENNReal.toReal_mono hfinP (assocFun_def P t ▸ le_iSup
          (fun q : ℕ ↦ ENNReal.ofReal (Real.log (P 0 * (t : ℝ) ^ q / P q))) (c * p))
        rw [ENNReal.toReal_ofReal'] at hle
        have hexp := Real.exp_le_exp.2 ((le_max_left _ _).trans hle)
        rwa [Real.exp_log (div_pos (mul_pos (hPpos 0) (pow_pos htR (c * p))) (hPpos (c * p)))]
          at hexp
      have hpow_Q : (Q 0 * (t : ℝ) ^ p / Q p) ^ c ≤ A * Real.exp (assocFun P t).toReal := by
        have h1 : (Q 0 * (t : ℝ) ^ p / Q p) ^ c = (t : ℝ) ^ (c * p) / (Q p / Q 0) ^ c := by
          rw [div_pow, div_pow, mul_pow, ← pow_mul, mul_comm p c]
          field_simp [hQpos.ne_zero 0, hQpos.ne_zero p]
        have h2 : (t : ℝ) ^ (c * p) / (Q p / Q 0) ^ c ≤
            A * (P 0 * (t : ℝ) ^ (c * p) / P (c * p)) := by
          rw [div_le_iff₀ (pow_pos (div_pos (hQpos p) (hQpos 0)) c)]
          have hAp := (div_le_iff₀ (hPpos 0)).1 (hA p)
          have h3 : (t : ℝ) ^ (c * p) * P (c * p) ≤
              (t : ℝ) ^ (c * p) * (A * (Q p / Q 0) ^ c * P 0) :=
            mul_le_mul_of_nonneg_left hAp (pow_nonneg htR.le _)
          calc (t : ℝ) ^ (c * p) = (t : ℝ) ^ (c * p) * P (c * p) / P (c * p) := by
                field_simp [hPpos.ne_zero (c * p)]
            _ ≤ (t : ℝ) ^ (c * p) * (A * (Q p / Q 0) ^ c * P 0) / P (c * p) :=
                div_le_div_of_nonneg_right h3 (hPpos (c * p)).le
            _ = A * (P 0 * (t : ℝ) ^ (c * p) / P (c * p)) * (Q p / Q 0) ^ c := by ring
        exact h1 ▸ h2.trans (mul_le_mul_of_nonneg_left hterm_P (zero_le_one.trans hA1))
      have hpos_Q : 0 < Q 0 * (t : ℝ) ^ p / Q p :=
        div_pos (mul_pos (hQpos 0) (pow_pos htR p)) (hQpos p)
      have hlog_Q : (c : ℝ) * Real.log (Q 0 * (t : ℝ) ^ p / Q p) ≤
          (assocFun P t).toReal + Real.log A := by
        calc (c : ℝ) * Real.log (Q 0 * (t : ℝ) ^ p / Q p)
            = Real.log ((Q 0 * (t : ℝ) ^ p / Q p) ^ c) := (Real.log_pow _ c).symm
          _ ≤ Real.log (A * Real.exp (assocFun P t).toReal) :=
              Real.log_le_log (pow_pos hpos_Q c) hpow_Q
          _ = (assocFun P t).toReal + Real.log A := by
              rw [Real.log_mul (zero_lt_one.trans_le hA1).ne' (Real.exp_pos _).ne', Real.log_exp,
                add_comm]
      have hdiv : Real.log (Q 0 * (t : ℝ) ^ p / Q p) ≤
          ((assocFun P t).toReal + Real.log A) / (c : ℝ) :=
        (le_div_iff₀ hcR_pos).2 (by rw [mul_comm]; exact hlog_Q)
      rwa [add_div, div_eq_inv_mul (assocFun P t).toReal] at hdiv
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (inv_nonneg.2 hcR_pos.le)
      ENNReal.toReal_nonneg) (div_nonneg (Real.log_nonneg hA1) hcR_pos.le)),
      assocFun_eq_coe_assocWeightFun_of_tendsto hPpos hPtop' t,
      assocFun_eq_coe_assocWeightFun_of_tendsto hQpos hQtop' t,
      ENNReal.coe_toReal, ENNReal.coe_toReal] at h1
    calc (assocWeightFun Q t : ℝ)
        ≤ (c : ℝ)⁻¹ * (assocWeightFun P t : ℝ) + Real.log A / c := h1
      _ ≤ ε * (assocWeightFun P t : ℝ) + max (Real.log A / c + 1) 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hcε (assocWeightFun P t).coe_nonneg)
            (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _))

private lemma weightTriangle_assocWeightFun_mul_of_hasModerateGrowthSeq
    {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N) (hMmg : HasModerateGrowthSeq M) :
    WeightTriangle (assocWeightFun M) (assocWeightFun (M * N)) := by
  have hMN := hM.mul hN
  refine weightTriangle_assocWeightFun_of_pow_mul_le hM.isPosSeq hM.seqIota_eq_top
    hMN.isPosSeq hMN.seqIota_eq_top fun c hc ↦ ?_
  obtain ⟨C, hC1, hC⟩ := exists_pow_mul_le_of_hasModerateGrowthSeq hM.isPosSeq hMmg
  obtain ⟨A, hA1, hA⟩ := exists_const_mul_le_of_tendsto_root hN.isPosSeq hN.tendsto_root
    (B := C ^ (2 * c ^ 2)) (pow_pos (zero_lt_one.trans_le hC1) _)
  refine ⟨A ^ c, one_le_pow₀ hA1, fun p ↦ ?_⟩
  rw [hM.isNormalizedSeq.zero_eq_one, hMN.isNormalizedSeq.zero_eq_one, div_one, div_one]
  have h2 : (C ^ (2 * c ^ 2)) ^ p ≤ (A * N p) ^ c :=
    (hA p).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hA1 (hN.one_le p)) (by omega))
  calc M (c * p) ≤ C ^ (2 * p * c ^ 2) * (M p) ^ c := hC c hc p
    _ = (C ^ (2 * c ^ 2)) ^ p * (M p) ^ c := by rw [← pow_mul]; ring_nf
    _ ≤ (A * N p) ^ c * (M p) ^ c :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (hM.isPosSeq p).le _)
    _ = A ^ c * ((M * N) p) ^ c := by simp only [Pi.mul_apply, mul_pow]; ring

/-- Proposition `multlemma65`: asymptotic comparison of `ω_M ⋆̌ ω_N` with `ω_M` and `ω_N`. -/
theorem multlemma65 {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N) :
    (WeightPreceq (assocWeightFun M) (lowerConj (assocWeightFun M) (assocWeightFun N)) ∧
      WeightPreceq (assocWeightFun N) (lowerConj (assocWeightFun M) (assocWeightFun N)) ∧
      ¬ WeightTriangle (lowerConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun M) ∧
      ¬ WeightTriangle (lowerConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun N)) ∧
    (HasModerateGrowthSeq M →
      WeightTriangle (assocWeightFun M) (lowerConj (assocWeightFun M) (assocWeightFun N)) ∧
      ¬ WeightPreceq (lowerConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun M)) ∧
    (HasModerateGrowthSeq N →
      WeightTriangle (assocWeightFun N) (lowerConj (assocWeightFun M) (assocWeightFun N)) ∧
      ¬ WeightPreceq (lowerConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun N)) := by
  have hwM := isWeightFun_assocWeightFun hM.isPosSeq hM.tendsto_root
  have hwN := isWeightFun_assocWeightFun hN.isPosSeq hN.tendsto_root
  have hw_lc := hwM.lowerConj hwN
  have hpreM := weightPreceq_left_lowerConj hwM hwN.monotone
  have hpreN := weightPreceq_right_lowerConj hwM.monotone hwN
  have heq : lowerConj (assocWeightFun M) (assocWeightFun N) = assocWeightFun (M * N) :=
    (funext fun t ↦ lowerConj_assocWeightFun_eq hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top
      hN.isPosSeq hN.isLogConvexSeq hN.seqIota_eq_top t).symm
  refine ⟨⟨hpreM, hpreN, hpreM.not_weightTriangle hwM hw_lc,
      hpreN.not_weightTriangle hwN hw_lc⟩, fun hMmg ↦ ?_, fun hNmg ↦ ?_⟩
  · have htri : WeightTriangle (assocWeightFun M)
        (lowerConj (assocWeightFun M) (assocWeightFun N)) := by
      rw [heq]; exact weightTriangle_assocWeightFun_mul_of_hasModerateGrowthSeq hM hN hMmg
    exact ⟨htri, htri.not_weightPreceq hwM hw_lc⟩
  · have htri : WeightTriangle (assocWeightFun N)
        (lowerConj (assocWeightFun M) (assocWeightFun N)) := by
      rw [heq, mul_comm M N]
      exact weightTriangle_assocWeightFun_mul_of_hasModerateGrowthSeq hN hM hNmg
    exact ⟨htri, htri.not_weightPreceq hwN hw_lc⟩

/-- Proposition `divlemma65`: asymptotic comparison of `ω_M ⋆̂ ω_N` with `ω_M`. -/
theorem divlemma65 {M N : ℕ → ℝ} (hM : InLC M) (hN : InLC N)
    (hdiv_log : IsLogConvexSeq (M / N)) (htri : SeqTriangle N M) :
    (WeightPreceq (upperConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun M) ∧
      ¬ WeightTriangle (assocWeightFun M) (upperConj (assocWeightFun M) (assocWeightFun N))) ∧
    (HasModerateGrowthSeq M →
      WeightTriangle (upperConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun M) ∧
      ¬ WeightPreceq (assocWeightFun M) (upperConj (assocWeightFun M) (assocWeightFun N))) := by
  have hwM := isWeightFun_assocWeightFun hM.isPosSeq hM.tendsto_root
  have hwd := isUpperConjWellDef_assocWeightFun_of_seqTriangle hM.isPosSeq hM.seqIota_eq_top
    hN.isPosSeq hN.isLogConvexSeq hN.seqIota_eq_top htri
  have hdiv_pos : IsPosSeq (M / N) := hM.isPosSeq.div hN.isPosSeq
  have hdiv_tend := seqTriangle_tendsto_div_root hM.isPosSeq hN.isPosSeq htri
  have hdiv_iota : seqIota (M / N) = ⊤ := (seqIota_eq_top_iff_tendsto hdiv_pos).2 hdiv_tend
  have hwdiv := isWeightFun_assocWeightFun hdiv_pos hdiv_tend
  have heq : upperConj (assocWeightFun M) (assocWeightFun N) = assocWeightFun (M / N) :=
    funext fun t ↦ upperConj_assocWeightFun_eq_of_isLogConvexSeq
      hM.isPosSeq hM.isLogConvexSeq hM.seqIota_eq_top
      hN.isPosSeq hN.isLogConvexSeq hN.seqIota_eq_top hdiv_log htri t
  have hpre : WeightPreceq (upperConj (assocWeightFun M) (assocWeightFun N)) (assocWeightFun M) :=
    weightPreceq_upperConj hwM hwd
  refine ⟨⟨hpre, ?_⟩, fun hMmg ↦ ?_⟩
  · rw [heq] at hpre ⊢
    exact hpre.not_weightTriangle hwdiv hwM
  · have htri_w : WeightTriangle (upperConj (assocWeightFun M) (assocWeightFun N))
        (assocWeightFun M) := by
      rw [heq]
      refine weightTriangle_assocWeightFun_of_pow_mul_le hdiv_pos hdiv_iota
        hM.isPosSeq hM.seqIota_eq_top fun c hc ↦ ?_
      obtain ⟨C, hC1, hC⟩ := exists_pow_mul_le_of_hasModerateGrowthSeq hM.isPosSeq hMmg
      obtain ⟨A, hA1, hA⟩ := exists_const_mul_le_of_tendsto_root hN.isPosSeq hN.tendsto_root
        (B := C ^ (2 * c ^ 2)) (pow_pos (zero_lt_one.trans_le hC1) _)
      refine ⟨A, hA1, fun p ↦ ?_⟩
      have hdiv0 : (M / N) 0 = 1 := by
        simp [Pi.div_apply, hM.isNormalizedSeq.zero_eq_one, hN.isNormalizedSeq.zero_eq_one]
      rw [hdiv0, hM.isNormalizedSeq.zero_eq_one, div_one, div_one]
      simp only [Pi.div_apply]
      have hNpow : (C ^ (2 * c ^ 2)) ^ p ≤ A * N (c * p) := by
        calc (C ^ (2 * c ^ 2)) ^ p ≤ A * N p := hA p
          _ ≤ A * (N p) ^ c :=
              mul_le_mul_of_nonneg_left (le_self_pow₀ (hN.one_le p) (by omega))
                (zero_le_one.trans hA1)
          _ ≤ A * N (c * p) :=
              mul_le_mul_of_nonneg_left (hN.pow_le_mul hc p) (zero_le_one.trans hA1)
      rw [div_le_iff₀ (hN.isPosSeq (c * p))]
      calc M (c * p) ≤ C ^ (2 * p * c ^ 2) * (M p) ^ c := hC c hc p
        _ = (C ^ (2 * c ^ 2)) ^ p * (M p) ^ c := by rw [← pow_mul]; ring_nf
        _ ≤ (A * N (c * p)) * (M p) ^ c :=
            mul_le_mul_of_nonneg_right hNpow (pow_nonneg (hM.isPosSeq p).le _)
        _ = A * (M p) ^ c * N (c * p) := by ring
    exact ⟨htri_w, by rw [heq] at htri_w ⊢; exact htri_w.not_weightPreceq hwdiv hwM⟩

end SupplementaryResults

end Papers.arxiv_2505_07497

end
