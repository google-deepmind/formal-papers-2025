module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05487.MainTheorem
public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral
public import PaperLib.Analysis.SpecialFunctions.MehtaIntegral

import PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianEquivariance
import PaperLib.LinearAlgebra.Determinant.PfaffianPath
import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Discrepancy Counterexamples for `arXiv:2509.05487v2`

Formalizes compiling genuine-carrier counterexamples (under all standing paper assumptions)
documenting all 7 mathematical errata in Christopher D. Sinclair and Jonathan M. Wells,
*Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer* (`arXiv:2509.05487v2`).

## Main declarations

* `erratum1_monomial_wronskian_counterexample`: Section 3.5 (L559–568), monomial Wronskian
  missing `- L * (L - 1) / 2` shift (`1 ≠ 2` at `L = 2, t = {0, 1}, x = 2`).
* `reversedSkewGramMatrix`, `reversedSkewCorrMatrix`,
  `erratum2_reversed_skew_wronskian_counterexample`: Section 4.1 (L646–737, Corollary 4.2),
  reversed `2 × 2` Wronskian sign `p_j' p_k - p_j p_k'` negating Pfaffians for odd `M` / `M - m`
  (`-1 ≠ 1` at `M = 1`, and `-6 ≠ 6` for `R_1 ![0]` at `M = 2, m = 1` violating nonnegativity).
* `erratum3_selberg_beta_counterexample`: Section 4.3, Proposition 4.5 (L1131–1136), missing
  `- L * (L - 1) / 2` shift (`1/2 ≠ 1` at `a = 1, b = 1`) and uncompensated `/ B(a, b)` factor
  (`1 ≠ 1/2` at `a = 2, b = 1`).
* `erratum4_mehta_normal_counterexample`: Section 4.3, Proposition 4.6 (L1144–1153), missing
  `- L * (L - 1) / 2` shift (`0 ≠ 1` at `L = 2, M = 1`) and `(2j)!!` vs `(2j - 1)‼` normal-moment
  double factorial (`48 ≠ 1` at `L = 4, M = 1`, and `3 ≠ 8` for the fourth Gaussian moment).
* `erratum5_circular_one_point_counterexample`: Section 4.3, Proposition 4.9 (L1207–1213),
  `(-y)^{δu}` instead of `(-y)^{β/2 - δu}` (`6 ≠ -6` at `L = 2, M = 2, y = Complex.I`).
* `erratum6_vanishing_blade_missing_M_ge_two_counterexample`: Section 4.3, Proposition 4.10
  (L1217–1222), missing `2 ≤ M` hypothesis (`1 ≠ 0` at `L = 2, M = 1, x = 1`).
* `erratum7_pair_correlation_spurious_two_pi_counterexample`: Section 4.2.1 (L1077), spurious
  `(2π)⁻¹` normalization factor (`16/3 ≠ 8 / (3π)` at `L = 2, M = 2, β = 4, θ = π / 2`).
-/

public section

noncomputable section

open MeasureTheory Polynomial Matrix Set
open scoped BigOperators Nat

namespace Papers.arxiv_2509_05487

/-! ### Helper Matrices and Small-Dimension Identities -/

/-- Reversed-sign `2 × 2` Wronskian Gram matrix `(∫_[0,1] (p_j' p_k - p_j p_k'))` from Section 4.1
(lines 646–705) for the monomial family `monomialFamily ℝ (2 * M)`. -/
def reversedSkewGramMatrix (M : ℕ) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun j k ↦ ∫ x in Icc (0 : ℝ) 1,
    ((monomialFamily ℝ (2 * M) j).derivative.eval x * (monomialFamily ℝ (2 * M) k).eval x -
      (monomialFamily ℝ (2 * M) j).eval x * (monomialFamily ℝ (2 * M) k).derivative.eval x)

/-- Definitional unfolding of `reversedSkewGramMatrix`. -/
theorem reversedSkewGramMatrix_def (M : ℕ) :
    reversedSkewGramMatrix M = Matrix.of fun j k : Fin (2 * M) ↦ ∫ x in Icc (0 : ℝ) 1,
      ((monomialFamily ℝ (2 * M) j).derivative.eval x * (monomialFamily ℝ (2 * M) k).eval x -
        (monomialFamily ℝ (2 * M) j).eval x * (monomialFamily ℝ (2 * M) k).derivative.eval x) := by
  rfl

@[simp]
theorem reversedSkewGramMatrix_apply (M : ℕ) (j k : Fin (2 * M)) :
    reversedSkewGramMatrix M j k = ∫ x in Icc (0 : ℝ) 1,
      ((monomialFamily ℝ (2 * M) j).derivative.eval x * (monomialFamily ℝ (2 * M) k).eval x -
        (monomialFamily ℝ (2 * M) j).eval x * (monomialFamily ℝ (2 * M) k).derivative.eval x) := by
  rfl

/-- Reversed-sign `2 × 2` Wronskian correlation Gram matrix
`(∫_[0,1] ((s_y p_j)' (s_y p_k) - (s_y p_j) (s_y p_k)'))` from Section 4.1 (Corollary 4.2,
lines 731–736) for `monomialFamily ℝ (2 * (M - m))` and `s_y = nodesProdPoly 2 y`. -/
def reversedSkewCorrMatrix {M m : ℕ} (y : Fin m → ℝ) :
    Matrix (Fin (2 * (M - m))) (Fin (2 * (M - m))) ℝ :=
  Matrix.of fun j k ↦ ∫ x in Icc (0 : ℝ) 1,
    ((nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) j).derivative.eval x *
        (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) k).eval x -
      (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) j).eval x *
        (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) k).derivative.eval x)

/-- Definitional unfolding of `reversedSkewCorrMatrix`. -/
theorem reversedSkewCorrMatrix_def {M m : ℕ} (y : Fin m → ℝ) :
    reversedSkewCorrMatrix (M := M) y =
      Matrix.of fun j k : Fin (2 * (M - m)) ↦ ∫ x in Icc (0 : ℝ) 1,
        ((nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) j).derivative.eval x *
            (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) k).eval x -
          (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) j).eval x *
            (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) k).derivative.eval x) := by
  rfl

@[simp]
theorem reversedSkewCorrMatrix_apply {M m : ℕ} (y : Fin m → ℝ) (j k : Fin (2 * (M - m))) :
    reversedSkewCorrMatrix (M := M) y j k = ∫ x in Icc (0 : ℝ) 1,
      ((nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) j).derivative.eval x *
          (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) k).eval x -
        (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) j).eval x *
          (nodesProdPoly 2 y * monomialFamily ℝ (2 * (M - m)) k).derivative.eval x) := by
  rfl

private lemma reversedSkewGramMatrix_isAlternating (M : ℕ) :
    (reversedSkewGramMatrix M).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  have hsub0 : ∀ a b : ℝ, a * b - b * a = 0 := fun _ _ ↦ by ring
  refine ⟨?_, fun i ↦ by simp only [reversedSkewGramMatrix_apply, hsub0, integral_zero]⟩
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, reversedSkewGramMatrix_apply,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

private lemma reversedSkewCorrMatrix_isAlternating {M m : ℕ} (y : Fin m → ℝ) :
    (reversedSkewCorrMatrix (M := M) y).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  have hsub0 : ∀ a b : ℝ, a * b - b * a = 0 := fun _ _ ↦ by ring
  refine ⟨?_, fun i ↦ by simp only [reversedSkewCorrMatrix_apply, hsub0, integral_zero]⟩
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, reversedSkewCorrMatrix_apply,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ring

private lemma hyperpfaffianVec_fin_one {R : Type*} [CommRing R] {L m : ℕ} (hm : m = 1)
    (hL0 : 0 < L) (c : Set.powersetCard (Fin (L * m)) L → R) :
    hyperpfaffianVec L m
        (∑ t : Set.powersetCard (Fin (L * m)) L,
          c t • (Pi.basisFun R (Fin (L * m))).exteriorPower L t) =
      c ⟨Finset.univ, by subst hm; simp⟩ := by
  subst hm
  let u : Set.powersetCard (Fin (L * 1)) L := ⟨Finset.univ, by simp⟩
  have huniq : ∀ t : Set.powersetCard (Fin (L * 1)) L, t = u := fun t ↦
    Subtype.ext (Finset.eq_univ_of_card t.val (by rw [t.prop]; simp))
  rw [Finset.sum_eq_single u (fun t _ ht ↦ absurd (huniq t) ht) (by simp)]
  rw [hyperpfaffianVec_def, exteriorPower.hyperpfaffian_one_block hL0, SetLike.val_smul, map_smul,
    ← ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin (L * 1))) u,
    (Pi.basisFun R (Fin (L * 1))).topIntegral_basis_univ, smul_eq_mul, mul_one]

private lemma subsetSum_univ (N : ℕ) :
    subsetSum (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin N) N) = ∑ i : Fin N, i.val := by
  rw [subsetSum_eq_sum_val]

private lemma subsetVandermonde_univ (N : ℕ) :
    subsetVandermonde (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin N) N) = 1 := by
  let t : Set.powersetCard (Fin N) N := ⟨Finset.univ, by simp⟩
  let e : Fin N ↪o Fin N := OrderEmbedding.ofStrictMono id fun _ _ h ↦ h
  have hemb : Set.powersetCard.ofFinEmbEquiv.symm t = e := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    symm
    exact Finset.orderEmbOfFin_unique' _ fun _ ↦ Finset.mem_univ _
  apply (Int.cast_injective (α := ℚ))
  rw [subsetVandermonde_cast_eq_prod, hemb]
  refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k hk ↦ ?_
  have hne : ((k : ℕ) : ℚ) - ((j : ℕ) : ℚ) ≠ 0 := by
    have hlt : j.val < k.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
  exact div_self hne

private lemma integral_Icc_pow (k : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_pow, one_div]
  norm_cast

private lemma integral_pi_fin_one_Icc (f : ℝ → ℝ) :
    ∫ x : Fin 1 → ℝ, f (x 0) ∂(Measure.pi fun _ : Fin 1 ↦ volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ t in Icc (0 : ℝ) 1, f t := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    MeasureTheory.measurePreserving_funUnique (volume.restrict (Icc (0 : ℝ) 1)) (Fin 1)
  simpa [MeasurableEquiv.funUnique_apply] using hmp.integral_comp' f

/-! ### Erratum 1: Monomial Wronskian Exponent Shift (Section 3.5, L559–568) -/

/-- **Erratum 1 counterexample (`L = 2, N = 2, t = {0, 1}, x = 2`)**: the unnumbered Lemma in
Section 3.5 (`pfaffianext2_revised.tex`, lines 559–568) omits `- L * (L - 1) / 2` in the monomial
exponent. The true Hasse Wronskian is `1`, whereas `subsetVandermonde t * 2 ^ subsetSum t = 2`. -/
theorem erratum1_monomial_wronskian_counterexample :
    let t : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, by simp⟩
    wronskianEval (fun k ↦ monomialFamily ℤ 2 (Set.powersetCard.ofFinEmbEquiv.symm t k)) (2 : ℤ) =
        1 ∧
      (subsetVandermonde t : ℤ) * (2 : ℤ) ^ subsetSum t = 2 ∧
      wronskianEval (fun k ↦ monomialFamily ℤ 2 (Set.powersetCard.ofFinEmbEquiv.symm t k)) (2 : ℤ) ≠
        (subsetVandermonde t : ℤ) * (2 : ℤ) ^ subsetSum t := by
  intro t
  have hsum : subsetSum t = 1 := by
    rw [show t = ⟨Finset.univ, by simp⟩ from rfl, subsetSum_univ, Fin.sum_univ_two]
    norm_num
  have hvand : subsetVandermonde t = 1 := by
    rw [show t = ⟨Finset.univ, by simp⟩ from rfl, subsetVandermonde_univ]
  have hwr : wronskianEval
      (fun k ↦ monomialFamily ℤ 2 (Set.powersetCard.ofFinEmbEquiv.symm t k)) (2 : ℤ) = 1 := by
    rw [wronskianEval_monomialFamily, hvand, hsum]
    norm_num
  have hpaper : (subsetVandermonde t : ℤ) * (2 : ℤ) ^ subsetSum t = 2 := by
    rw [hvand, hsum]
    norm_num
  exact ⟨hwr, hpaper, by rw [hwr, hpaper]; decide⟩

/-! ### Erratum 2: Reversed `2 × 2` Skew Wronskian Sign (Section 4.1, L646–737) -/

/-- **Erratum 2 counterexample (`M = 1, β = 4` and `M = 2, m = 1, β = 4, y = ![0]`)**:
Section 4.1 (`pfaffianext2_revised.tex`, lines 646–737, Corollary 4.2) defines `Wr(p_j, p_k; x)`
with reversed sign `p_j' p_k - p_j p_k'`, negating the Pfaffian whenever `M` (or `M - m`) is odd.
For `W = ℝ`, `μ = volume.restrict (Icc 0 1)`, `w = 1`, and monomials:
1. At `M = 1, β = 4`, `Z = 1` whereas `(reversedSkewGramMatrix 1).pfaffian = -1 ≠ 1`.
2. At `M = 2, m = 1, β = 4, y = ![0]`, `R_1 ![0] = 6` whereas Corollary 4.2 with
   `reversedSkewCorrMatrix` produces `-6 < 0`, violating nonnegativity (`-6 ≠ 6`). -/
theorem erratum2_reversed_skew_wronskian_counterexample :
    let μ := volume.restrict (Icc (0 : ℝ) 1)
    let w : ℝ → ℝ := fun _ ↦ 1
    (betaPartitionFn μ Complex.ofReal 1 4 w = 1 ∧
      (reversedSkewGramMatrix 1).pfaffian = -1 ∧
      (reversedSkewGramMatrix 1).pfaffian ≠ betaPartitionFn μ Complex.ofReal 1 4 w) ∧
    (betaPartitionFn μ Complex.ofReal 2 4 w = 1 / 30 ∧
      betaCorrelationFn μ Complex.ofReal (by decide : 1 ≤ 2) 4 w ![0] = 6 ∧
      (reversedSkewGramMatrix 2).pfaffian = 1 / 30 ∧
      (betaPartitionFn μ Complex.ofReal 2 4 w)⁻¹ *
          (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j, |(![0] k : ℝ) - ![0] j| ^ 4) *
          (∏ n : Fin 1, w (![0] n)) *
          (reversedSkewCorrMatrix (M := 2) ![0]).pfaffian = -6 ∧
      (betaPartitionFn μ Complex.ofReal 2 4 w)⁻¹ *
          (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j, |(![0] k : ℝ) - ![0] j| ^ 4) *
          (∏ n : Fin 1, w (![0] n)) *
          (reversedSkewCorrMatrix (M := 2) ![0]).pfaffian ≠
        betaCorrelationFn μ Complex.ofReal (by decide : 1 ≤ 2) 4 w ![0]) := by
  intro μ w
  have hZ1 : betaPartitionFn μ Complex.ofReal 1 4 w = 1 := by
    rw [betaPartitionFn_def]
    have hprod : (fun x : Fin 1 → ℝ ↦
        (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j, ‖(x k : ℂ) - (x j : ℂ)‖ ^ 4) *
          ∏ l : Fin 1, w (x l)) = fun _ ↦ 1 := by
      ext x
      simp [w]
    rw [hprod, integral_const]
    have hprob : (Measure.pi fun _ : Fin 1 ↦ μ).real Set.univ = 1 := by
      simp [μ, Measure.real, Measure.pi_univ, Measure.restrict_apply MeasurableSet.univ,
        Real.volume_Icc]
    rw [hprob, one_smul, Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
  have hG1 : (reversedSkewGramMatrix 1).pfaffian = -1 := by
    have hAlt := reversedSkewGramMatrix_isAlternating 1
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hAlt,
      hAlt.pfaffian_one, reversedSkewGramMatrix_apply]
    have hpt : (fun x : ℝ ↦
        (monomialFamily ℝ (2 * 1) 0).derivative.eval x * (monomialFamily ℝ (2 * 1) 1).eval x -
          (monomialFamily ℝ (2 * 1) 0).eval x * (monomialFamily ℝ (2 * 1) 1).derivative.eval x) =
        fun _ ↦ (-1 : ℝ) := by
      ext x
      simp [monomialFamily_apply]
    rw [hpt, integral_const]
    simp [Measure.real, Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]
  have hZ2 : betaPartitionFn μ Complex.ofReal 2 4 w = 1 / 30 := by
    rw [betaPartitionFn_def]
    have hrew : (fun x : Fin 2 → ℝ ↦
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, ‖(x k : ℂ) - (x j : ℂ)‖ ^ 4) *
          ∏ l : Fin 2, w (x l)) =
        fun x : Fin 2 → ℝ ↦
          (∏ n : Fin 2, x n ^ ((1 : ℝ) - 1) * (1 - x n) ^ ((1 : ℝ) - 1)) *
            (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * (2 : ℝ))) := by
      ext x
      simp only [sub_self, Real.rpow_zero, mul_one, Finset.prod_const_one, one_mul, w]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrew, Real.selberg_integral_pi_Icc 2 one_pos one_pos (by norm_num : (0 : ℝ) ≤ 2),
      Fin.prod_univ_two]
    norm_num [Real.Gamma_one, show Real.Gamma 2 = 1 by simp,
      show Real.Gamma 3 = 2 by simp [Nat.factorial],
      show Real.Gamma 4 = 6 by simp [Nat.factorial],
      show Real.Gamma 5 = 24 by simp [Nat.factorial],
      show Real.Gamma 6 = 120 by simp [Nat.factorial]]
  have hR1 : betaCorrelationFn μ Complex.ofReal (by decide : 1 ≤ 2) 4 w ![0] = 6 := by
    rw [betaCorrelationFn_eq_inv_mul_integral, hZ2]
    have hrew : (fun x : Fin (2 - 1) → ℝ ↦
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j,
          ‖((concatConfig (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x k : ℝ) : ℂ) -
            ((concatConfig (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x j : ℝ) : ℂ)‖ ^ 4) *
          ∏ l : Fin 2, w (concatConfig (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x l)) =
        fun x : Fin 1 → ℝ ↦ (x 0) ^ 4 := by
      ext x
      have hc0 : concatConfig (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x 0 = 0 := by
        rw [concatConfig_lt (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x 0 (by decide)]
        rfl
      have hc1 : concatConfig (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x 1 = x 0 := by
        rw [concatConfig_ge (by decide : 1 ≤ 2) (![0] : Fin 1 → ℝ) x 1 (by decide)]
        rfl
      have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
      have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
      rw [Fin.prod_univ_two, hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty, mul_one,
        hc0, hc1]
      simp only [w, Finset.prod_const_one, mul_one, Complex.ofReal_zero, sub_zero,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        |x 0| ^ 4 = (|x 0| ^ 2) ^ 2 := by ring
        _ = (x 0 ^ 2) ^ 2 := by rw [sq_abs]
        _ = x 0 ^ 4 := by ring
    change (((2 - 1).factorial : ℝ) * (1 / 30))⁻¹ *
        ∫ x : Fin 1 → ℝ, _ ∂(Measure.pi fun _ : Fin 1 ↦ μ) = 6
    rw [hrew, integral_pi_fin_one_Icc (fun t : ℝ ↦ t ^ 4), integral_Icc_pow 4]
    norm_num
  have hG2_entry : ∀ j k : Fin 4, j < k →
      reversedSkewGramMatrix 2 j k =
        ((j.val : ℝ) - (k.val : ℝ)) / ((j.val + k.val : ℕ) : ℝ) := fun j k hjk ↦ by
    rw [reversedSkewGramMatrix_apply]
    have hjlt : j.val < k.val := hjk
    have hpt : (fun x : ℝ ↦
        (monomialFamily ℝ (2 * 2) j).derivative.eval x * (monomialFamily ℝ (2 * 2) k).eval x -
          (monomialFamily ℝ (2 * 2) j).eval x * (monomialFamily ℝ (2 * 2) k).derivative.eval x) =
        fun x : ℝ ↦ ((j.val : ℝ) - (k.val : ℝ)) * x ^ (j.val + k.val - 1) := by
      ext x
      simp only [monomialFamily_apply, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rcases j with ⟨j, hj⟩
      rcases k with ⟨k, hk⟩
      dsimp only at hjlt ⊢
      have hkp : 1 ≤ k := by omega
      rcases j with _ | j'
      · simp only [Nat.cast_zero, zero_sub, Nat.zero_add, zero_mul, pow_zero, one_mul]
        ring
      · have hp1 : x ^ (j' + 1 - 1) * x ^ k = x ^ (j' + 1 + k - 1) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : x ^ (j' + 1) * x ^ (k - 1) = x ^ (j' + 1 + k - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [mul_assoc (↑(j' + 1) : ℝ), hp1, mul_left_comm (x ^ (j' + 1)), hp2]
        push_cast
        ring
    rw [hpt, MeasureTheory.integral_const_mul, integral_Icc_pow (j.val + k.val - 1)]
    have hpos : 1 ≤ j.val + k.val := by omega
    rw [Nat.sub_add_cancel hpos, div_eq_mul_inv]
  have hG2 : (reversedSkewGramMatrix 2).pfaffian = 1 / 30 := by
    have hAlt := reversedSkewGramMatrix_isAlternating 2
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hAlt, hAlt.pfaffian_two]
    have h01 : reversedSkewGramMatrix 2 0 1 = -1 := by
      rw [hG2_entry 0 1 (by decide)]; norm_num
    have h02 : reversedSkewGramMatrix 2 0 2 = -1 := by
      rw [hG2_entry 0 2 (by decide)]; norm_num
    have h03 : reversedSkewGramMatrix 2 0 3 = -1 := by
      rw [hG2_entry 0 3 (by decide)]; norm_num
    have h23 : reversedSkewGramMatrix 2 2 3 = -1 / 5 := by
      rw [hG2_entry 2 3 (by decide)]; norm_num
    have h13 : reversedSkewGramMatrix 2 1 3 = -1 / 2 := by
      rw [hG2_entry 1 3 (by decide)]; norm_num
    have h12 : reversedSkewGramMatrix 2 1 2 = -1 / 3 := by
      rw [hG2_entry 1 2 (by decide)]; norm_num
    rw [h01, h23, h02, h13, h03, h12]
    norm_num
  have hCy : (reversedSkewCorrMatrix (M := 2) (![0] : Fin 1 → ℝ)).pfaffian = -1 / 5 := by
    have hAlt := reversedSkewCorrMatrix_isAlternating (M := 2) (![0] : Fin 1 → ℝ)
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hAlt,
      hAlt.pfaffian_one, reversedSkewCorrMatrix_apply]
    have hsy : nodesProdPoly 2 (![0] : Fin 1 → ℝ) = Polynomial.X ^ 2 := by
      simp [nodesProdPoly_def, nodeFactorPoly_def]
    have hp0 : monomialFamily ℝ (2 * (2 - 1)) 0 = (1 : ℝ[X]) := by
      simp [monomialFamily_apply]
    have hp1 : monomialFamily ℝ (2 * (2 - 1)) 1 = Polynomial.X := by
      simp [monomialFamily_apply]
    have hpt : (fun x : ℝ ↦
        (nodesProdPoly 2 (![0] : Fin 1 → ℝ) *
            monomialFamily ℝ (2 * (2 - 1)) 0).derivative.eval x *
            (nodesProdPoly 2 (![0] : Fin 1 → ℝ) *
              monomialFamily ℝ (2 * (2 - 1)) 1).eval x -
          (nodesProdPoly 2 (![0] : Fin 1 → ℝ) *
            monomialFamily ℝ (2 * (2 - 1)) 0).eval x *
            (nodesProdPoly 2 (![0] : Fin 1 → ℝ) *
              monomialFamily ℝ (2 * (2 - 1)) 1).derivative.eval x) =
        fun x : ℝ ↦ -x ^ 4 := by
      ext x
      rw [hsy, hp0, hp1, mul_one,
        show (Polynomial.X : ℝ[X]) ^ 2 * Polynomial.X = Polynomial.X ^ 3 by ring]
      simp only [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hpt, integral_neg, integral_Icc_pow 4]
    norm_num
  have hrev_val :
      (betaPartitionFn μ Complex.ofReal 2 4 w)⁻¹ *
          (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j, |(![0] k : ℝ) - ![0] j| ^ 4) *
          (∏ n : Fin 1, w (![0] n)) *
          (reversedSkewCorrMatrix (M := 2) ![0]).pfaffian = -6 := by
    rw [hZ2, hCy]
    simp [w]
    norm_num
  refine ⟨⟨hZ1, hG1, by rw [hG1, hZ1]; norm_num⟩,
    ⟨hZ2, hR1, hG2, hrev_val, by rw [hrev_val, hR1]; norm_num⟩⟩

/-! ### Erratum 3: Selberg / Beta Hyperpfaffian Formula (Section 4.3, Proposition 4.5, L1131–1136)
-/

/-- **Erratum 3 counterexample (`L = 2, M = 1, β = 4`)**: Proposition 4.5
(`pfaffianext2_revised.tex`, lines 1131–1136) has two flaws:
1. At `(a, b) = (1, 1)`, using `subsetSum t` instead of `subsetSum t - L * (L - 1) / 2` yields
   `LHS = 1 / 2 ≠ 1 = RHS`.
2. At `(a, b) = (2, 1)`, even after repairing the `- L * (L - 1) / 2` index shift, dividing by
   `B(a, b)` inside `PF` without dividing/multiplying the RHS by `B(a, b)^M` yields
   `LHS = 1 ≠ 1 / 2 = RHS`. -/
theorem erratum3_selberg_beta_counterexample :
    (hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      (ProbabilityTheory.beta ((1 : ℝ) + (subsetSum t : ℝ)) 1 /
        ProbabilityTheory.beta (1 : ℝ) 1 * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) = 1 / 2 ∧
      ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
        (Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) * Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((2 : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (1 + 1 + ((1 : ℝ) + n - 1) * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (2 : ℝ) ^ 2 / 2)) = 1 ∧
      hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
        (ProbabilityTheory.beta ((1 : ℝ) + (subsetSum t : ℝ)) 1 /
          ProbabilityTheory.beta (1 : ℝ) 1 * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) ≠
      ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
        (Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) * Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((2 : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (1 + 1 + ((1 : ℝ) + n - 1) * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (2 : ℝ) ^ 2 / 2))) ∧
    (hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      (ProbabilityTheory.beta ((2 : ℝ) + ((subsetSum t - 2 * (2 - 1) / 2 : ℕ) : ℝ)) 1 /
        ProbabilityTheory.beta (2 : ℝ) 1 * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) = 1 ∧
      ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
        (Real.Gamma (2 + n * ((2 : ℝ) ^ 2 / 2)) * Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((2 : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (2 + 1 + ((1 : ℝ) + n - 1) * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (2 : ℝ) ^ 2 / 2)) = 1 / 2 ∧
      hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
        (ProbabilityTheory.beta ((2 : ℝ) + ((subsetSum t - 2 * (2 - 1) / 2 : ℕ) : ℝ)) 1 /
          ProbabilityTheory.beta (2 : ℝ) 1 * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) ≠
      ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
        (Real.Gamma (2 + n * ((2 : ℝ) ^ 2 / 2)) * Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((2 : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (2 + 1 + ((1 : ℝ) + n - 1) * ((2 : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (2 : ℝ) ^ 2 / 2))) := by
  have hb11 : ProbabilityTheory.beta (1 : ℝ) 1 = 1 := by
    rw [Real.beta_eq_Gamma_mul_div one_pos one_pos]
    norm_num [Real.Gamma_one, show Real.Gamma 2 = 1 by simp]
  have hb21 : ProbabilityTheory.beta (2 : ℝ) 1 = 1 / 2 := by
    rw [Real.beta_eq_Gamma_mul_div (by norm_num) one_pos]
    norm_num [Real.Gamma_one, show Real.Gamma 2 = 1 by simp,
      show Real.Gamma 3 = 2 by simp [Nat.factorial]]
  have hsum_u : subsetSum (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin 2) 2) = 1 := by
    rw [subsetSum_univ, Fin.sum_univ_two]
    norm_num
  have hvand_u : subsetVandermonde (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin 2) 2) = 1 :=
    subsetVandermonde_univ 2
  have hL1 : hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      (ProbabilityTheory.beta ((1 : ℝ) + (subsetSum t : ℝ)) 1 /
        ProbabilityTheory.beta (1 : ℝ) 1 * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) = 1 / 2 := by
    rw [hyperpfaffianVec_fin_one rfl (by decide : 0 < 2), hsum_u, hvand_u, hb11]
    norm_num [hb21]
  have hR1 : ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
      (Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) * Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) *
        Real.Gamma (((n : ℝ) + 1) * ((2 : ℝ) ^ 2 / 2) + 1)) /
      (Real.Gamma (1 + 1 + ((1 : ℝ) + n - 1) * ((2 : ℝ) ^ 2 / 2)) *
        Real.Gamma (1 + (2 : ℝ) ^ 2 / 2)) = 1 := by
    rw [Fin.prod_univ_one]
    norm_num [Real.Gamma_one, show Real.Gamma 2 = 1 by simp,
      show Real.Gamma 3 = 2 by simp [Nat.factorial]]
  have hL2 : hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      (ProbabilityTheory.beta ((2 : ℝ) + ((subsetSum t - 2 * (2 - 1) / 2 : ℕ) : ℝ)) 1 /
        ProbabilityTheory.beta (2 : ℝ) 1 * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) = 1 := by
    rw [hyperpfaffianVec_fin_one rfl (by decide : 0 < 2), hsum_u, hvand_u]
    norm_num [hb21]
  have hR2 : ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
      (Real.Gamma (2 + n * ((2 : ℝ) ^ 2 / 2)) * Real.Gamma (1 + n * ((2 : ℝ) ^ 2 / 2)) *
        Real.Gamma (((n : ℝ) + 1) * ((2 : ℝ) ^ 2 / 2) + 1)) /
      (Real.Gamma (2 + 1 + ((1 : ℝ) + n - 1) * ((2 : ℝ) ^ 2 / 2)) *
        Real.Gamma (1 + (2 : ℝ) ^ 2 / 2)) = 1 / 2 := by
    rw [Fin.prod_univ_one]
    norm_num [Real.Gamma_one, show Real.Gamma 2 = 1 by simp,
      show Real.Gamma 3 = 2 by simp [Nat.factorial]]
  refine ⟨⟨hL1, hR1, by rw [hL1, hR1]; norm_num⟩, ⟨hL2, hR2, by rw [hL2, hR2]; norm_num⟩⟩

/-! ### Erratum 4: Mehta / Normal Moments Hyperpfaffian Formula (Section 4.3, L1144–1153) -/

/-- **Erratum 4 counterexample (`L = 2, M = 1` and `L = 4, M = 1`)**: Proposition 4.6
(`pfaffianext2_revised.tex`, lines 1144–1153) omits `- L * (L - 1) / 2` inside `Σ t` and writes
the even double factorial `(2j)!!` instead of the standard-normal moment `(2j - 1)‼`.
1. At `L = 2, M = 1`, `Σ {0, 1} = 1` is odd, so `E = ∅` gives `0 ≠ 1`.
2. At `L = 4, M = 1`, `Σ {0, 1, 2, 3} = 6` is even, giving `(6)‼ = 48 ≠ 1`.
3. For the fourth normal moment, `(√(2π))⁻¹ ∫ x^4 exp(-x^2/2) = 3 ≠ 8 = (4)‼`. -/
theorem erratum4_mehta_normal_counterexample :
    let E2 := Finset.univ.filter fun t : Set.powersetCard (Fin (2 * 1)) 2 ↦ Even (subsetSum t)
    let E4 := Finset.univ.filter fun t : Set.powersetCard (Fin (4 * 1)) 4 ↦ Even (subsetSum t)
    (hyperpfaffianVec 2 1 (∑ t ∈ E2,
        (((subsetSum t)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) = 0 ∧
      ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
        ((((n.val + 1) * (2 ^ 2 / 2)).factorial : ℝ) / ((2 ^ 2 / 2).factorial : ℝ)) = 1 ∧
      hyperpfaffianVec 2 1 (∑ t ∈ E2,
        (((subsetSum t)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) ≠
        ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
          ((((n.val + 1) * (2 ^ 2 / 2)).factorial : ℝ) / ((2 ^ 2 / 2).factorial : ℝ))) ∧
    (hyperpfaffianVec 4 1 (∑ t ∈ E4,
        (((subsetSum t)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (4 * 1))).exteriorPower 4 t) = 48 ∧
      ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
        ((((n.val + 1) * (4 ^ 2 / 2)).factorial : ℝ) / ((4 ^ 2 / 2).factorial : ℝ)) = 1 ∧
      hyperpfaffianVec 4 1 (∑ t ∈ E4,
        (((subsetSum t)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (4 * 1))).exteriorPower 4 t) ≠
        ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
          ((((n.val + 1) * (4 ^ 2 / 2)).factorial : ℝ) / ((4 ^ 2 / 2).factorial : ℝ))) ∧
    ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 4 * Real.exp (-(x ^ 2 / 2)) = 3 ∧
      ((4‼ : ℕ) : ℝ) = 8 ∧
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 4 * Real.exp (-(x ^ 2 / 2)) ≠ ((4‼ : ℕ) : ℝ)) := by
  intro E2 E4
  have hE2_empty : E2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have htu : t = ⟨Finset.univ, by simp⟩ :=
      Subtype.ext (Finset.eq_univ_of_card t.val (by rw [t.prop]; simp))
    have hodd : ¬ Even (subsetSum t) := by
      rw [htu, subsetSum_univ, Fin.sum_univ_two]
      decide
    exact hodd (Finset.mem_filter.mp ht).2
  have hL2 : hyperpfaffianVec 2 1 (∑ t ∈ E2,
      (((subsetSum t)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (2 * 1))).exteriorPower 2 t) = 0 := by
    rw [hE2_empty, Finset.sum_empty, hyperpfaffianVec_zero_succ]
  have hR2 : ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
      ((((n.val + 1) * (2 ^ 2 / 2)).factorial : ℝ) / ((2 ^ 2 / 2).factorial : ℝ)) = 1 := by
    rw [Fin.prod_univ_one]
    simp
  let u4 : Set.powersetCard (Fin 4) 4 := ⟨Finset.univ, by simp⟩
  have hsum4 : subsetSum u4 = 6 := by
    rw [show u4 = ⟨Finset.univ, by simp⟩ from rfl, subsetSum_univ, Fin.sum_univ_four]
    norm_num
  have hvand4 : subsetVandermonde u4 = 1 := subsetVandermonde_univ 4
  have hE4_univ : E4 = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro t
    have htu : t = u4 := Subtype.ext (Finset.eq_univ_of_card t.val (by rw [t.prop]; simp))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [htu, hsum4]
    exact ⟨3, rfl⟩
  have hL4 : hyperpfaffianVec 4 1 (∑ t ∈ E4,
      (((subsetSum t)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (4 * 1))).exteriorPower 4 t) = 48 := by
    rw [hE4_univ, hyperpfaffianVec_fin_one rfl (by decide : 0 < 4), show (⟨Finset.univ, by simp⟩ :
      Set.powersetCard (Fin (4 * 1)) 4) = u4 from rfl, hsum4, hvand4]
    have h6 : (6 : ℕ)‼ = 48 := by decide
    rw [h6]
    norm_num
  have hR4 : ((1 : ℕ).factorial : ℝ)⁻¹ * ∏ n : Fin 1,
      ((((n.val + 1) * (4 ^ 2 / 2)).factorial : ℝ) / ((4 ^ 2 / 2).factorial : ℝ)) = 1 := by
    rw [Fin.prod_univ_one]
    simp [Nat.factorial_ne_zero]
  have hmom4 : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 4 * Real.exp (-(x ^ 2 / 2)) = 3 := by
    rw [Real.integral_pow_mul_exp_neg_sq_div_two 4, ite_eq_left ⟨2, rfl⟩]
    have h3 : (3 : ℕ)‼ = 3 := by decide
    norm_num [h3]
  have h4df : ((4‼ : ℕ) : ℝ) = 8 := by
    have h4 : (4 : ℕ)‼ = 8 := by decide
    rw [h4]
    norm_num
  refine ⟨⟨hL2, hR2, by rw [hL2, hR2]; norm_num⟩, ⟨hL4, hR4, by rw [hL4, hR4]; norm_num⟩,
    ⟨hmom4, h4df, by rw [hmom4, h4df]; norm_num⟩⟩

/-! ### Erratum 5: One-Point Circular Hyperpfaffian Formula (Section 4.3, L1207–1213) -/

/-- **Erratum 5 counterexample (`L = 2, M = 2, β = 4, y = Complex.I`)**: the fourth Proposition
in Section 4.3 (`pfaffianext2_revised.tex`, lines 1207–1213) writes `(-y)^{δu}` instead of
`(-y)^{β/2 - δu}`. At `y = i`, unique `u = {0, 1}` has `δu = 0`, yielding `LHS = 6 ≠ -6 = RHS`. -/
theorem erratum5_circular_one_point_counterexample :
    let d : Set.powersetCard (Fin (2 * (2 - 1))) 2 → ℤ := fun u ↦
      (subsetSum u : ℤ) - ((2 * (2 * (2 - 1) - 1) / 2 : ℕ) : ℤ)
    hyperpfaffianVec 2 (2 - 1) (∑ u : Set.powersetCard (Fin (2 * (2 - 1))) 2,
      (if Int.natAbs (d u) ≤ 2 ^ 2 / 2 then
        (((2 ^ 2).choose ((d u + (2 ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-Complex.I) ^ (d u) *
          (subsetVandermonde u : ℂ)) else 0) •
        (Pi.basisFun ℂ (Fin (2 * (2 - 1)))).exteriorPower 2 u) = 6 ∧
    (((2 - 1).factorial : ℂ)⁻¹) *
      (Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 2 ^ 2 / 2) : ℂ) *
      Complex.I ^ (2 ^ 2 * (2 - 1) / 2) = -6 ∧
    hyperpfaffianVec 2 (2 - 1) (∑ u : Set.powersetCard (Fin (2 * (2 - 1))) 2,
      (if Int.natAbs (d u) ≤ 2 ^ 2 / 2 then
        (((2 ^ 2).choose ((d u + (2 ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-Complex.I) ^ (d u) *
          (subsetVandermonde u : ℂ)) else 0) •
        (Pi.basisFun ℂ (Fin (2 * (2 - 1)))).exteriorPower 2 u) ≠
    (((2 - 1).factorial : ℂ)⁻¹) *
      (Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 2 ^ 2 / 2) : ℂ) *
      Complex.I ^ (2 ^ 2 * (2 - 1) / 2) := by
  intro d
  let u : Set.powersetCard (Fin (2 * (2 - 1))) 2 := ⟨Finset.univ, by simp⟩
  have hsum : subsetSum u = 1 := by
    rw [show u = ⟨Finset.univ, by simp⟩ from rfl, subsetSum_univ]
    show (∑ i : Fin (2 * (2 - 1)), i.val) = 1
    decide
  have hvand : subsetVandermonde u = 1 := subsetVandermonde_univ (2 * (2 - 1))
  have hdu : d u = 0 := by
    simp only [d, hsum]
    norm_num
  have hLHS : hyperpfaffianVec 2 (2 - 1) (∑ v : Set.powersetCard (Fin (2 * (2 - 1))) 2,
      (if Int.natAbs (d v) ≤ 2 ^ 2 / 2 then
        (((2 ^ 2).choose ((d v + (2 ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-Complex.I) ^ (d v) *
          (subsetVandermonde v : ℂ)) else 0) •
        (Pi.basisFun ℂ (Fin (2 * (2 - 1)))).exteriorPower 2 v) = 6 := by
    rw [hyperpfaffianVec_fin_one rfl (by decide : 0 < 2)]
    change (if Int.natAbs (d u) ≤ 2 ^ 2 / 2 then _ else 0) = 6
    rw [hdu, hvand]
    have hch : Nat.choose 4 2 = 6 := by decide
    norm_num [hch]
  have hmult : Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 2 ^ 2 / 2) = 6 := by
    rw [show (fun _ : Fin 2 ↦ 2 ^ 2 / 2) = ![2, 2] from funext fun i ↦ by fin_cases i <;> rfl,
      Nat.multinomial_univ_two]
    decide
  have hRHS : (((2 - 1).factorial : ℂ)⁻¹) *
      (Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 2 ^ 2 / 2) : ℂ) *
      Complex.I ^ (2 ^ 2 * (2 - 1) / 2) = -6 := by
    rw [hmult]
    norm_num [Complex.I_sq]
  exact ⟨hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

/-! ### Erratum 6: Vanishing Monomial Blade Missing `2 ≤ M` (Section 4.3, L1217–1222) -/

/-- **Erratum 6 counterexample (`L = 2, M = 1, x = 1`)**: the fifth Proposition in Section 4.3
(`pfaffianext2_revised.tex`, lines 1217–1222) states `PF(∑_t x^{Σ t} Δ̃ t e_t) = 0` without `2 ≤ M`.
At `L = 2, M = 1, x = 1`, both `x^{Σ t}` and `x^{Σ t - L(L-1)/2}` give `PF = 1 ≠ 0`. -/
theorem erratum6_vanishing_blade_missing_M_ge_two_counterexample :
    hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      ((1 : ℂ) ^ subsetSum t * (subsetVandermonde t : ℂ)) •
        (Pi.basisFun ℂ (Fin (2 * 1))).exteriorPower 2 t) = 1 ∧
    hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      ((1 : ℂ) ^ (subsetSum t - 2 * (2 - 1) / 2) * (subsetVandermonde t : ℂ)) •
        (Pi.basisFun ℂ (Fin (2 * 1))).exteriorPower 2 t) = 1 ∧
    hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      ((1 : ℂ) ^ subsetSum t * (subsetVandermonde t : ℂ)) •
        (Pi.basisFun ℂ (Fin (2 * 1))).exteriorPower 2 t) ≠ 0 ∧
    hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      ((1 : ℂ) ^ (subsetSum t - 2 * (2 - 1) / 2) * (subsetVandermonde t : ℂ)) •
        (Pi.basisFun ℂ (Fin (2 * 1))).exteriorPower 2 t) ≠ 0 := by
  have hvand := subsetVandermonde_univ 2
  have h1 : hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      ((1 : ℂ) ^ subsetSum t * (subsetVandermonde t : ℂ)) •
        (Pi.basisFun ℂ (Fin (2 * 1))).exteriorPower 2 t) = 1 := by
    rw [hyperpfaffianVec_fin_one rfl (by decide : 0 < 2), hvand]
    simp
  have h2 : hyperpfaffianVec 2 1 (∑ t : Set.powersetCard (Fin (2 * 1)) 2,
      ((1 : ℂ) ^ (subsetSum t - 2 * (2 - 1) / 2) * (subsetVandermonde t : ℂ)) •
        (Pi.basisFun ℂ (Fin (2 * 1))).exteriorPower 2 t) = 1 := by
    rw [hyperpfaffianVec_fin_one rfl (by decide : 0 < 2), hvand]
    simp
  exact ⟨h1, h2, by rw [h1]; norm_num, by rw [h2]; norm_num⟩

/-! ### Erratum 7: Circular Pair Correlation Spurious `(2π)⁻¹` (Section 4.2.1, L1077) -/

/-- **Erratum 7 counterexample (`L = 2, M = 2, β = 4, θ = π / 2`)**: Section 4.2.1
(`pfaffianext2_revised.tex`, line 1077) includes a spurious `(2π)⁻¹` factor in `R_2(θ)` even
though `μ` is already the normalized Haar probability measure on `𝕋`. At `θ = π / 2`, the true
value is `16 / 3` whereas the `(2π)⁻¹`-scaled formula gives `8 / (3π)` (`16 / 3 ≠ 8 / (3π)`). -/
theorem erratum7_pair_correlation_spurious_two_pi_counterexample :
    circularPairCorrelationAngle (by decide : 2 ≤ 2) 4 (Real.pi / 2) = 16 / 3 ∧
    (((2 : ℕ).factorial : ℝ) / ((2 - 2 : ℕ).factorial : ℝ)) *
      (Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 4 / 2) : ℝ)⁻¹ *
      ((2 * Real.sin (Real.pi / 2)) ^ 4 / (2 * Real.pi)) = 8 / (3 * Real.pi) ∧
    circularPairCorrelationAngle (by decide : 2 ≤ 2) 4 (Real.pi / 2) ≠
      (((2 : ℕ).factorial : ℝ) / ((2 - 2 : ℕ).factorial : ℝ)) *
        (Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 4 / 2) : ℝ)⁻¹ *
        ((2 * Real.sin (Real.pi / 2)) ^ 4 / (2 * Real.pi)) := by
  have htrue : circularPairCorrelationAngle (by decide : 2 ≤ 2) 4 (Real.pi / 2) = 16 / 3 := by
    rw [circularPairCorrelationAngle_two_four, Real.sin_pi_div_two]
    norm_num
  have hmult : Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 4 / 2) = 6 := by
    rw [show (fun _ : Fin 2 ↦ 4 / 2) = ![2, 2] from funext fun i ↦ by fin_cases i <;> rfl,
      Nat.multinomial_univ_two]
    decide
  have hpaper : (((2 : ℕ).factorial : ℝ) / ((2 - 2 : ℕ).factorial : ℝ)) *
      (Nat.multinomial Finset.univ (fun _ : Fin 2 ↦ 4 / 2) : ℝ)⁻¹ *
      ((2 * Real.sin (Real.pi / 2)) ^ 4 / (2 * Real.pi)) = 8 / (3 * Real.pi) := by
    rw [hmult, Real.sin_pi_div_two]
    norm_num [Nat.factorial]
    ring
  have hne : (16 / 3 : ℝ) ≠ 8 / (3 * Real.pi) := by
    intro h
    have hpi : Real.pi = 1 / 2 := by
      have hne0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hne0] at h
      linarith
    linarith [Real.pi_gt_three]
  exact ⟨htrue, hpaper, by rw [htrue, hpaper]; exact hne⟩

end Papers.arxiv_2509_05487

end
