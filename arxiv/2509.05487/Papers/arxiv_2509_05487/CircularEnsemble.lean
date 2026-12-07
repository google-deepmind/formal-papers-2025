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
public import Papers.arxiv_2509_05487.AppendixHyperpfaffian
public import PaperLib.Probability.RandomMatrix.GunsonTorusIntegral
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Analysis.CompactAbelianProjection.Weissler
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Circular Beta-Ensembles, Theorem 4.3, Pair Correlation, and Appendix Evaluations

Formalizes `arXiv:2509.05487v2` (Sinclair–Wells) Sec. 4.2, 4.2.1, 5.2, and Appendix Cases I–III
(`\beta = 16, M \in \{4, 5, 6\}`):
* `centeredSubsetSum`, `circularGramVector`, `circularPartitionFn_eq_hyperpfaffianVec` (Sec. 4.2)
* `centeredLaurentCoeff`, `circularCorrelationGramVector`, `circularCorrelationFn_eq_hyperpfaffian`
  (Theorem 4.3; Sec. 4.2, 5.2)
* `circularShiftVec`, `circularLaurentShiftSum`, `circularCorrelationFn_eq_hyperpfaffian_moduli`
  (Corollary 4.4)
* `IsSortedShiftTuple`, `sortedShiftTuples`, `shiftTupleMult`,
  `circularPairCorrelationAngle_eq_sum_unordered`, `circularPairCorrelationAngle_eq_sum_sorted`
  (repaired Sec. 4.2.1 line 1077 without spurious `(2\pi)^{-1}`, matching Appendix L1439/1469/1514)
* `circularPairCorrelationAngle_{four,five,six}_sixteen_{poly,fourier}`,
  `integral_circularPairCorrelationAngle_zeroTwoPi` (Appendix evaluations & normalization witnesses)
-/

public section

noncomputable section

open MeasureTheory Set Polynomial
open scoped BigOperators Nat

namespace Papers.arxiv_2509_05487

/-! ### 1. Circular Gram `L`-Vector and Partition Identity -/

/-- Centered subset index sum `\delta\mathfrak{u} = \Sigma\mathfrak{u} - L(L M' - 1)/2` for an
`L`-element subset `u` of `Fin (L * M')`. -/
def centeredSubsetSum {L M' : ℕ} (u : Set.powersetCard (Fin (L * M')) L) : ℤ :=
  (subsetSum u : ℤ) - ((L * (L * M' - 1) / 2 : ℕ) : ℤ)

/-- Definitional unfolding of `centeredSubsetSum`. -/
theorem centeredSubsetSum_def {L M' : ℕ} (u : Set.powersetCard (Fin (L * M')) L) :
    centeredSubsetSum u = (subsetSum u : ℤ) - ((L * (L * M' - 1) / 2 : ℕ) : ℤ) := by rfl

/-- Agreement of `centeredSubsetSum` for `L = 4` with the index shift in
`AppendixPolynomials.circularShiftFourVec`. -/
theorem centeredSubsetSum_four {M' : ℕ} (u : Set.powersetCard (Fin (4 * M')) 4) :
    centeredSubsetSum u =
      (∑ k : Fin 4, (Set.powersetCard.ofFinEmbEquiv.symm u k : ℤ)) - 2 * (4 * (M' : ℤ) - 1) := by
  have hle : 4 ≤ 4 * M' := by simpa [u.prop] using Finset.card_le_univ u.val
  have hdiv : 4 * (4 * M' - 1) / 2 = 2 * (4 * M' - 1) := by omega
  rw [centeredSubsetSum_def, subsetSum_def, hdiv, Nat.cast_sum]
  push_cast [Nat.cast_sub (show 1 ≤ 4 * M' by omega)]; ring

private lemma even_half_sq_of_even {L : ℕ} (hL : Even L) : Even (L ^ 2 / 2) := by
  obtain ⟨r, rfl⟩ := hL
  rw [show (r + r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
  exact ⟨r ^ 2, by ring⟩

private lemma two_mul_half_sq_of_even {L : ℕ} (hL : Even L) : 2 * (L ^ 2 / 2) = L ^ 2 := by
  obtain ⟨r, rfl⟩ := hL
  rw [show (r + r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma I_pow_four_mul_eq_one (k : ℕ) : Complex.I ^ (4 * k) = 1 := by
  rw [pow_mul, show (Complex.I ^ 4 : ℂ) = 1 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num, one_pow]

private lemma repr_sum_ite_eq {R ι E : Type*} [CommRing R] [Fintype ι] [AddCommGroup E]
    [Module R E] (B : Module.Basis ι R E) (p : ι → Prop) [DecidablePred p] (c : ι → R) (t : ι) :
    B.repr (∑ s : ι, if p s then c s • B s else 0) t = if p t then c t else 0 := by
  classical
  rw [← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single t]
  · split_ifs <;> simp [Module.Basis.coord_apply]
  · intro s _ hs; split_ifs
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right hs, smul_zero]
    · simp
  · simp

/-- Reversing all indices in `Fin (L * M')` negates `centeredSubsetSum` for even `L`. -/
@[simp, grind =]
theorem centeredSubsetSum_revSubsetEquiv {L M' : ℕ} (hL : Even L)
    (u : Set.powersetCard (Fin (L * M')) L) :
    centeredSubsetSum (exteriorPower.revSubsetEquiv (L * M') L u) = -centeredSubsetSum u := by
  have := subsetSum_revSubsetEquiv_add u
  have := Nat.two_mul_div_two_of_even (hL.mul_right (L * M' - 1))
  rw [centeredSubsetSum_def, centeredSubsetSum_def]; omega

/-- Circular Gram `L`-vector `\gamma = \sum_{\delta\mathfrak{t} = 0} \widetilde{\Delta}\mathfrak{t}`
`\mathbf{e}_{\mathfrak{t}} \in \bigwedge^L R^{LM}`. -/
def circularGramVector (R : Type*) [CommRing R] (L M : ℕ) : ⋀[R]^L (Fin (L * M) → R) :=
  ∑ t : Set.powersetCard (Fin (L * M)) L,
    if centeredSubsetSum t = 0 then
      (subsetVandermonde t : R) • (Pi.basisFun R (Fin (L * M))).exteriorPower L t
    else 0

/-- Definitional unfolding of `circularGramVector`. -/
theorem circularGramVector_def (R : Type*) [CommRing R] (L M : ℕ) :
    circularGramVector R L M = ∑ t : Set.powersetCard (Fin (L * M)) L,
      if centeredSubsetSum t = 0 then
        (subsetVandermonde t : R) • (Pi.basisFun R (Fin (L * M))).exteriorPower L t
      else 0 := by rfl

@[simp, grind =]
theorem repr_circularGramVector (R : Type*) [CommRing R] (L M : ℕ)
    (t : Set.powersetCard (Fin (L * M)) L) :
    ((Pi.basisFun R (Fin (L * M))).exteriorPower L).repr (circularGramVector R L M) t =
      if centeredSubsetSum t = 0 then (subsetVandermonde t : R) else 0 := by
  rw [circularGramVector_def]
  exact repr_sum_ite_eq _ (fun s ↦ centeredSubsetSum s = 0) (fun s ↦ (subsetVandermonde s : R)) t

private lemma mul_pred_add_choose_two {L M : ℕ} (hL : Even L) (hM : 1 ≤ M) :
    L * (L - 1) / 2 + (M - 1) * (L ^ 2 / 2) = L * (L * M - 1) / 2 := by
  obtain ⟨r, rfl⟩ := hL; rcases r with _ | r; · simp
  rw [show r + 1 + (r + 1) = 2 * (r + 1) by ring,
    show (2 * (r + 1)) ^ 2 = 2 * (2 * (r + 1) ^ 2) by ring,
    mul_assoc 2 (r + 1), mul_assoc 2 (r + 1)]
  simp only [Nat.mul_div_right _ (by decide : 0 < 2)]
  zify [show 1 ≤ 2 * (r + 1) by omega, hM, Nat.mul_pos (by omega : 0 < 2 * (r + 1)) hM]; ring

private lemma zpow_sub_eq_natCast_mul_inv {z : ℂ} (hz : z ≠ 0) (a b : ℕ) :
    z ^ a * (z⁻¹) ^ b = z ^ ((a : ℤ) - (b : ℤ)) := by
  rw [← zpow_natCast z a, ← zpow_natCast (z⁻¹) b, inv_zpow, ← zpow_neg, ← zpow_add₀ hz,
    sub_eq_add_neg]

/-- Pointwise circular monomial Wronskian gauge identity on `Circle`. -/
theorem wronskianEval_monomialFamily_mul_circularWeight {L M : ℕ} (hL : Even L)
    (t : Set.powersetCard (Fin (L * M)) L) (z : Circle) :
    wronskianEval
        (fun k ↦ monomialFamily ℂ (L * M) (Set.powersetCard.ofFinEmbEquiv.symm t k)) (z : ℂ) *
      complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2) (fun _ ↦ 1) z =
      Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * (subsetVandermonde t : ℂ) *
        (z : ℂ) ^ centeredSubsetSum t := by
  rw [wronskianEval_monomialFamily, complexEnsembleWeight_apply, Complex.ofReal_one, mul_one,
    div_eq_mul_inv, mul_pow, show (subsetVandermonde t : ℂ) *
      (z : ℂ) ^ (subsetSum t - L * (L - 1) / 2) * (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) *
        ((z : ℂ)⁻¹) ^ ((M - 1) * (L ^ 2 / 2))) = Complex.I ^ ((M - 1) * (L ^ 2 / 2)) *
      (subsetVandermonde t : ℂ) * ((z : ℂ) ^ (subsetSum t - L * (L - 1) / 2) *
        ((z : ℂ)⁻¹) ^ ((M - 1) * (L ^ 2 / 2))) by ring,
    zpow_sub_eq_natCast_mul_inv (Circle.coe_ne_zero z)]
  congr 2; rcases Nat.eq_zero_or_pos L with rfl | _
  · simp [centeredSubsetSum_def, subsetSum_zero_card]
  · have hle : t.val.card ≤ Fintype.card (Fin (L * M)) := Finset.card_le_univ t.val
    rw [t.prop, Fintype.card_fin] at hle
    have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hle; omega
    have hch := choose_two_le_subsetSum t; have hsum := mul_pred_add_choose_two hL hM
    rw [centeredSubsetSum_def]; omega

/-- Haar-circle monomial Wronskian integral evaluating to
`I^((M - 1)(L^2 / 2)) \widetilde{\Delta}\mathfrak{t}` when `\delta\mathfrak{t} = 0` and `0`
otherwise. -/
theorem integral_wronskianEval_monomialFamily_mul_circularWeight {L M : ℕ} (hL : Even L)
    (t : Set.powersetCard (Fin (L * M)) L) :
    ∫ z : Circle, wronskianEval
          (fun k ↦ monomialFamily ℂ (L * M) (Set.powersetCard.ofFinEmbEquiv.symm t k)) (z : ℂ) *
          complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2) (fun _ ↦ 1) z
        ∂(TauCeti.haarProb Circle) =
      if centeredSubsetSum t = 0 then
        Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * (subsetVandermonde t : ℂ)
      else 0 := by
  simp_rw [wronskianEval_monomialFamily_mul_circularWeight hL t, mul_assoc, integral_const_mul,
    Circle.integral_zpow_haarProb]; split_ifs <;> simp

/-- Parity cancellation `I ^ (M * ((M - 1) * (L ^ 2 / 2))) = 1` for even `L`. -/
theorem I_pow_circular_partition_cancel {L : ℕ} (hL : Even L) (M : ℕ) :
    Complex.I ^ (M * ((M - 1) * (L ^ 2 / 2))) = 1 := by
  obtain ⟨a, ha⟩ := Nat.even_mul_pred_self M; obtain ⟨b, hb⟩ := even_half_sq_of_even hL
  rw [← mul_assoc, ha, hb, show (a + a) * (b + b) = 4 * (a * b) by ring]
  exact I_pow_four_mul_eq_one (a * b)

private lemma integrable_zpow_mul_circularWeight (M β k : ℕ) :
    Integrable (fun z : Circle ↦ (z : ℂ) ^ k *
        complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M β (fun _ ↦ 1) z)
      (TauCeti.haarProb Circle) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  simp_rw [complexEnsembleWeight_apply, Complex.ofReal_one, mul_one]
  exact (continuous_subtype_val.pow k).mul
    ((continuous_const.div continuous_subtype_val Circle.coe_ne_zero).pow _)

/-- The complex Gram `L`-vector of the circular `L^2`-ensemble with respect to monomials agrees
with `circularGramVector` up to the unit phase `I ^ ((M - 1) * (L^2 / 2))`. -/
theorem gramVector_circular_eq_smul (L M : ℕ) (hL : Even L) :
    gramVector (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) L M
        (monomialFamily ℂ (L * M))
        (complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2) (fun _ ↦ 1)) =
      Complex.I ^ ((M - 1) * (L ^ 2 / 2)) • circularGramVector ℂ L M := by
  apply ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr.injective; ext t
  rw [repr_gramVector, map_smul, Finsupp.smul_apply, repr_circularGramVector, smul_eq_mul,
    integral_wronskianEval_monomialFamily_mul_circularWeight hL t]
  split_ifs <;> simp

/-- **Circular hyperpfaffian partition identity (Section 4.2):** for even positive `L` and `M`,
`(circularPartitionFn M (L ^ 2) : ℂ) = hyperpfaffianVec L M (circularGramVector ℂ L M)`. -/
theorem circularPartitionFn_eq_hyperpfaffianVec (L M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    (circularPartitionFn M (L ^ 2) : ℂ) = hyperpfaffianVec L M (circularGramVector ℂ L M) := by
  have hL_sq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  rw [ofReal_circularPartitionFn_eq_unifiedPartitionFn M hL_sq,
    unifiedPartitionFn_eq_hyperpfaffianVec (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ))
      hL hL0 (isCompleteMonicFamily_monomialFamily ℂ (L * M))
      (fun k _ ↦ integrable_zpow_mul_circularWeight M (L ^ 2) k),
    gramVector_circular_eq_smul L M hL, hyperpfaffianVec_smul, ← pow_mul,
    mul_comm ((M - 1) * (L ^ 2 / 2)) M, I_pow_circular_partition_cancel hL M, one_mul]

/-- Scalar-extension compatibility of `hyperpfaffianVec L M (circularGramVector R L M)` with
`circularGramVector ℤ L M` over any commutative ring `R`. -/
theorem hyperpfaffianVec_circularGramVector_eq_intCast (R : Type*) [CommRing R] (L M : ℕ) :
    hyperpfaffianVec L M (circularGramVector R L M) =
      ((hyperpfaffianVec L M (circularGramVector ℤ L M) : ℤ) : R) := by
  change _ = Int.castRingHom R (hyperpfaffianVec L M (circularGramVector ℤ L M))
  rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def,
    exteriorPower.hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff]
  congr 1; funext t; simp only [Function.comp_apply, repr_circularGramVector]
  split_ifs <;> simp

/-- Real form of the circular hyperpfaffian partition identity over `ℝ`. -/
theorem circularPartitionFn_eq_hyperpfaffianVec_real (L M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    circularPartitionFn M (L ^ 2) = hyperpfaffianVec L M (circularGramVector ℝ L M) := by
  apply Complex.ofReal_injective
  rw [circularPartitionFn_eq_hyperpfaffianVec L M hL hL0,
    hyperpfaffianVec_circularGramVector_eq_intCast ℂ,
    hyperpfaffianVec_circularGramVector_eq_intCast ℝ, Complex.ofReal_intCast]

/-- Exact integer identity `M! * PF(\gamma) = \binom{M L^2 / 2}{L^2 / 2, \dots, L^2 / 2}` for the
integer circular Gram `L`-vector `circularGramVector ℤ L M`. -/
theorem factorial_mul_hyperpfaffianVec_circularGramVector_int (L M : ℕ) (hL : Even L)
    (hL0 : 0 < L) :
    (M.factorial : ℤ) * hyperpfaffianVec L M (circularGramVector ℤ L M) =
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℤ) := by
  have hL_sq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  apply Int.cast_injective (α := ℂ)
  have hZ := circularPartitionFn_eq_hyperpfaffianVec L M hL hL0
  rw [circularPartitionFn_eq_multinomial M hL_sq, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_natCast,
    hyperpfaffianVec_circularGramVector_eq_intCast ℂ] at hZ
  have hZ' := congrArg ((M.factorial : ℂ) * ·) hZ
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)),
    one_mul] at hZ'; push_cast; exact hZ'.symm

/-! ### 2. Centered Laurent Coefficients and Theorem 4.3 (`\label{thm:circ-thm}`) -/

/-- Centered Laurent coefficient `[x^{-s} P(x)]_{(j)}` of degree shift `s : ℕ` at exponent
`j : ℤ`, equal to `P.coeff (j + s).toNat` when `0 ≤ j + s` and `0` otherwise. -/
def centeredLaurentCoeff {R : Type*} [CommRing R] (s : ℕ) (P : R[X]) (j : ℤ) : R :=
  if 0 ≤ j + (s : ℤ) then P.coeff (j + (s : ℤ)).toNat else 0

/-- Definitional unfolding of `centeredLaurentCoeff`. -/
theorem centeredLaurentCoeff_def {R : Type*} [CommRing R] (s : ℕ) (P : R[X]) (j : ℤ) :
    centeredLaurentCoeff s P j =
      if 0 ≤ j + (s : ℤ) then P.coeff (j + (s : ℤ)).toNat else 0 := by rfl

/-- Vanishing of `centeredLaurentCoeff s P j` below `-s`. -/
theorem centeredLaurentCoeff_eq_zero_of_lt_neg {R : Type*} [CommRing R] {s : ℕ} (P : R[X])
    {j : ℤ} (hj : j < -(s : ℤ)) : centeredLaurentCoeff s P j = 0 := by
  rw [centeredLaurentCoeff_def, ite_eq_right (by omega)]

/-- Vanishing of `centeredLaurentCoeff s P j` when `P.natDegree < j + s`. -/
theorem centeredLaurentCoeff_eq_zero_of_natDegree_lt {R : Type*} [CommRing R] {s : ℕ} {P : R[X]}
    {j : ℤ} (hj : (P.natDegree : ℤ) < j + (s : ℤ)) : centeredLaurentCoeff s P j = 0 := by
  rw [centeredLaurentCoeff_def]
  split_ifs with h0 <;> [exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega); rfl]

/-- When `P.natDegree ≤ 2 * s`, `centeredLaurentCoeff s P j` vanishes whenever `s < j.natAbs`. -/
theorem centeredLaurentCoeff_eq_zero_of_lt {R : Type*} [CommRing R] {s : ℕ} {P : R[X]}
    (hdeg : P.natDegree ≤ 2 * s) {j : ℤ} (hj : s < j.natAbs) :
    centeredLaurentCoeff s P j = 0 := by
  by_cases hj0 : j < -(s : ℤ)
  · exact centeredLaurentCoeff_eq_zero_of_lt_neg P hj0
  · exact centeredLaurentCoeff_eq_zero_of_natDegree_lt (by omega)

/-- For monic `P` of degree `2 * s`, the top centered Laurent coefficient equals `1`. -/
theorem centeredLaurentCoeff_top_eq_one {R : Type*} [CommRing R] {s : ℕ} {P : R[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 2 * s) : centeredLaurentCoeff s P (s : ℤ) = 1 := by
  rw [centeredLaurentCoeff_def, ite_eq_left (by omega),
    show ((s : ℤ) + (s : ℤ)).toNat = 2 * s by omega, ← hdeg]
  exact hmon.leadingCoeff

/-- The bottom centered Laurent coefficient `centeredLaurentCoeff s P (-s)` equals `P.coeff 0`. -/
theorem centeredLaurentCoeff_bot_eq {R : Type*} [CommRing R] (s : ℕ) (P : R[X]) :
    centeredLaurentCoeff s P (-(s : ℤ)) = P.coeff 0 := by
  rw [centeredLaurentCoeff_def, ite_eq_left (by omega)]; simp

/-- Centered Laurent expansion of `x^{-s} P(x)` over units `x : Rˣ` for any `P` of degree at most
`2 * s`. -/
theorem zpow_neg_mul_eval_units_eq_sum_centeredLaurentCoeff {R : Type*} [CommRing R] {s : ℕ}
    {P : R[X]} (hdeg : P.natDegree ≤ 2 * s) (x : Rˣ) :
    ((x ^ (-(s : ℤ)) : Rˣ) : R) * P.eval (x : R) =
      ∑ j ∈ Finset.Icc (-(s : ℤ)) s, centeredLaurentCoeff s P j * ((x ^ j : Rˣ) : R) := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_subset (Finset.range_mono
      (by omega : P.natDegree + 1 ≤ 2 * s + 1)) (fun d _ hd ↦ by
        rw [Finset.mem_range, not_lt] at hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_mul]), Finset.mul_sum]
  refine Finset.sum_bij (fun (d : ℕ) _ ↦ (d : ℤ) - (s : ℤ))
    (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hd; omega⟩)
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨(j + (s : ℤ)).toNat, Finset.mem_range.mpr
      (by rw [Finset.mem_Icc] at hj; omega), by rw [Finset.mem_Icc] at hj; omega⟩) fun d hd ↦ ?_
  have hd_le : d ≤ 2 * s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [← mul_assoc, mul_comm ((x ^ (-(s : ℤ)) : Rˣ) : R) (P.coeff d), mul_assoc,
    show ((x ^ (-(s : ℤ)) : Rˣ) : R) * (x : R) ^ d = ((x ^ ((d : ℤ) - (s : ℤ)) : Rˣ) : R) by
      rw [← Units.val_pow_eq_pow_val x d, ← Units.val_mul, ← zpow_natCast x d, ← zpow_add,
        neg_add_eq_sub],
    centeredLaurentCoeff_def, ite_eq_left (by omega), show ((d : ℤ) - s + s).toNat = d by omega]

/-- Centered Laurent expansion of `x^{-s} P(x)` over any field `K` at nonzero `x : K`. -/
theorem zpow_neg_mul_eval_eq_sum_centeredLaurentCoeff {K : Type*} [Field K] {s : ℕ}
    {P : K[X]} (hdeg : P.natDegree ≤ 2 * s) {x : K} (hx : x ≠ 0) :
    x ^ (-(s : ℤ)) * P.eval x =
      ∑ j ∈ Finset.Icc (-(s : ℤ)) s, centeredLaurentCoeff s P j * x ^ j := by
  simpa only [Units.val_mk0, Units.val_zpow_eq_zpow_val] using
    zpow_neg_mul_eval_units_eq_sum_centeredLaurentCoeff hdeg (Units.mk0 x hx)

private lemma integral_zpow_mul_sum_Icc_haarProb (s : ℕ) (a : ℤ → ℂ) (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k * ∑ j ∈ Finset.Icc (-(s : ℤ)) s, a j * (z : ℂ) ^ j
        ∂(TauCeti.haarProb Circle) =
      if (-k) ∈ Finset.Icc (-(s : ℤ)) s then a (-k) else 0 := by
  have hexp (z : Circle) : (z : ℂ) ^ k * ∑ j ∈ Finset.Icc (-(s : ℤ)) s, a j * (z : ℂ) ^ j =
      ∑ j ∈ Finset.Icc (-(s : ℤ)) s, a j * (z : ℂ) ^ (k + j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm, ← zpow_add₀ (Circle.coe_ne_zero z)]
  have hint (j : ℤ) : Integrable (fun z : Circle ↦ a j * (z : ℂ) ^ (k + j))
      (TauCeti.haarProb Circle) :=
    Continuous.integrable_of_hasCompactSupport (continuous_const.mul
      (continuous_subtype_val.zpow₀ (k + j) fun z ↦ Or.inl (Circle.coe_ne_zero z)))
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hexp]; rw [integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [integral_const_mul, Circle.integral_zpow_haarProb]
  by_cases hmem : -k ∈ Finset.Icc (-(s : ℤ)) s
  · rw [ite_eq_left hmem, Finset.sum_eq_single (-k) (fun j _ hj ↦ by simp [show k + j ≠ 0 by omega])
      (fun h ↦ absurd hmem h)]; simp
  · rw [ite_eq_right hmem, Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      simp [show k + j ≠ 0 from fun h0 ↦ hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]]

/-- Haar-circle coefficient extraction `\int_{\mathbb{T}} z^k (z^{-s} P(z)) \, d\mu(z) =`
`centeredLaurentCoeff s P (-k)` for `P : ℂ[X]` of degree at most `2 * s`. -/
theorem integral_zpow_mul_eval_haarProb {s : ℕ} {P : ℂ[X]} (hdeg : P.natDegree ≤ 2 * s)
    (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k * ((z : ℂ) ^ (-(s : ℤ)) * P.eval (z : ℂ))
        ∂(TauCeti.haarProb Circle) = centeredLaurentCoeff s P (-k) := by
  simp_rw [fun z : Circle ↦
    zpow_neg_mul_eval_eq_sum_centeredLaurentCoeff hdeg (Circle.coe_ne_zero z)]
  rw [integral_zpow_mul_sum_Icc_haarProb]; split_ifs with h
  · rfl
  · rw [Finset.mem_Icc, not_and_or] at h; rcases h with hk | hk
    · exact (centeredLaurentCoeff_eq_zero_of_lt_neg P (not_le.mp hk)).symm
    · exact (centeredLaurentCoeff_eq_zero_of_natDegree_lt (by have := hdeg; omega)).symm

/-- Circular correlation Gram `L`-vector `\gamma_{\mathbf{y}} \in \bigwedge^L \mathbb{C}^{L(M-m)}`
from Theorem 4.3 (`pfaffianext2_revised.tex`, line 1011). -/
def circularCorrelationGramVector (L M m : ℕ) (y : Fin m → ℂ) :
    ⋀[ℂ]^L (Fin (L * (M - m)) → ℂ) :=
  let P : ℂ[X] := ∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) ^ (L ^ 2)
  ∑ u : Set.powersetCard (Fin (L * (M - m))) L,
    if (centeredSubsetSum u).natAbs ≤ L ^ 2 * m / 2 then
      (centeredLaurentCoeff (L ^ 2 * m / 2) P (centeredSubsetSum u) *
        (subsetVandermonde u : ℂ)) • (Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L u
    else 0

/-- Definitional unfolding of `circularCorrelationGramVector`. -/
theorem circularCorrelationGramVector_def (L M m : ℕ) (y : Fin m → ℂ) :
    circularCorrelationGramVector L M m y =
      ∑ u : Set.powersetCard (Fin (L * (M - m))) L,
        if (centeredSubsetSum u).natAbs ≤ L ^ 2 * m / 2 then
          (centeredLaurentCoeff (L ^ 2 * m / 2)
              (∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) ^ (L ^ 2))
              (centeredSubsetSum u) * (subsetVandermonde u : ℂ)) •
            (Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L u
        else 0 := by rfl

@[simp, grind =]
theorem repr_circularCorrelationGramVector (L M m : ℕ) (y : Fin m → ℂ)
    (u : Set.powersetCard (Fin (L * (M - m))) L) :
    ((Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L).repr
        (circularCorrelationGramVector L M m y) u =
      if (centeredSubsetSum u).natAbs ≤ L ^ 2 * m / 2 then
        centeredLaurentCoeff (L ^ 2 * m / 2)
            (∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) ^ (L ^ 2))
            (centeredSubsetSum u) * (subsetVandermonde u : ℂ)
      else 0 := by
  rw [circularCorrelationGramVector_def]
  exact repr_sum_ite_eq _ (fun s ↦ (centeredSubsetSum s).natAbs ≤ L ^ 2 * m / 2) _ u

private lemma natDegree_prod_sub_pow (β m : ℕ) (y : Fin m → ℂ) :
    (∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) ^ β).natDegree = β * m := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (y j)).pow β]
  simp [(Polynomial.monic_X_sub_C _).natDegree_pow, mul_comm]

/-- For even `L`, `centeredLaurentCoeff (L^2 * m / 2) P (centeredSubsetSum u)` already vanishes
outside `[-(L^2 * m / 2), L^2 * m / 2]`, simplifying `repr_circularCorrelationGramVector`. -/
theorem repr_circularCorrelationGramVector_of_even {L : ℕ} (hL : Even L) (M m : ℕ)
    (y : Fin m → ℂ) (u : Set.powersetCard (Fin (L * (M - m))) L) :
    ((Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L).repr
        (circularCorrelationGramVector L M m y) u =
      centeredLaurentCoeff (L ^ 2 * m / 2)
          (∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) ^ (L ^ 2)) (centeredSubsetSum u) *
        (subsetVandermonde u : ℂ) := by
  rw [repr_circularCorrelationGramVector]; split_ifs with h
  · rfl
  · have hdeg : (∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) ^ (L ^ 2)).natDegree ≤
        2 * (L ^ 2 * m / 2) := by
      rw [natDegree_prod_sub_pow, ← two_mul_half_sq_of_even hL, mul_assoc,
        Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [centeredLaurentCoeff_eq_zero_of_lt hdeg (not_le.mp h), zero_mul]

@[simp, grind =]
theorem circularCorrelationGramVector_zero_nodes (L M : ℕ) (y : Fin 0 → ℂ) :
    circularCorrelationGramVector L M 0 y = circularGramVector ℂ L M := by
  apply ((Pi.basisFun ℂ (Fin (L * (M - 0)))).exteriorPower L).repr.injective; ext u
  rw [repr_circularCorrelationGramVector]; simp only [Nat.sub_zero, repr_circularGramVector]
  by_cases h : centeredSubsetSum u = 0 <;> simp [centeredLaurentCoeff_def, h]

/-- Relationship between `correlationGramVector` on monomials and the index-reversal of
`circularCorrelationGramVector` on `Circle` (Section 5.2). -/
theorem correlationGramVector_circular_eq_smul {L : ℕ} (hL : Even L) (hL0 : 0 < L)
    {M m : ℕ} (hm : m ≤ M) (y : Fin m → Circle) :
    correlationGramVector (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) L (M - m)
        (monomialFamily ℂ (L * (M - m)))
        (complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2) (fun _ ↦ 1)) y =
      Complex.I ^ ((M - 1) * (L ^ 2 / 2)) •
        ∑ u : Set.powersetCard (Fin (L * (M - m))) L,
          ((Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L).repr
              (circularCorrelationGramVector L M m (fun n ↦ (y n : ℂ)))
              (exteriorPower.revSubsetEquiv (L * (M - m)) L u) •
            (Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L u := by
  apply ((Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L).repr.injective; ext u
  have hM' : 1 ≤ M - m := Nat.pos_of_ne_zero fun h0 ↦ by
    have hle := Finset.card_le_univ u.val; rw [u.prop, Fintype.card_fin, h0] at hle; omega
  let P : ℂ[X] := ∏ j : Fin m, (Polynomial.X - Polynomial.C (y j : ℂ)) ^ (L ^ 2)
  have hdeg : P.natDegree ≤ 2 * (L ^ 2 * m / 2) := by
    dsimp only [P]; rw [natDegree_prod_sub_pow, ← two_mul_half_sq_of_even hL, mul_assoc,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hint_pt (x : Circle) :
      (∏ j : Fin m, ((x : ℂ) - (y j : ℂ)) ^ (L ^ 2)) * wronskianEval
          (fun k ↦ monomialFamily ℂ (L * (M - m)) (Set.powersetCard.ofFinEmbEquiv.symm u k))
          (x : ℂ) *
        complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2) (fun _ ↦ 1) x =
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * (subsetVandermonde u : ℂ)) *
          ((x : ℂ) ^ centeredSubsetSum u * ((x : ℂ) ^ (-((L ^ 2 * m / 2 : ℕ) : ℤ)) *
            P.eval (x : ℂ))) := by
    rw [wronskianEval_monomialFamily, complexEnsembleWeight_apply, Complex.ofReal_one, mul_one,
      div_eq_mul_inv, mul_pow]
    have hx : (x : ℂ) ≠ 0 := Circle.coe_ne_zero x
    have hpow_x : (x : ℂ) ^ (subsetSum u - L * (L - 1) / 2) *
        ((x : ℂ)⁻¹) ^ ((M - 1) * (L ^ 2 / 2)) =
        (x : ℂ) ^ centeredSubsetSum u * (x : ℂ) ^ (-((L ^ 2 * m / 2 : ℕ) : ℤ)) := by
      rw [zpow_sub_eq_natCast_mul_inv hx, ← zpow_add₀ hx]; congr 1
      have hmul : L ^ 2 * m / 2 = m * (L ^ 2 / 2) := by
        conv_lhs => rw [← two_mul_half_sq_of_even hL, mul_assoc,
          Nat.mul_div_right _ (by decide : 0 < 2), mul_comm]
      have hpredZ : ((L * (L - 1) / 2 : ℕ) : ℤ) + ((M - m - 1 : ℕ) : ℤ) * ((L ^ 2 / 2 : ℕ) : ℤ) =
          ((L * (L * (M - m) - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast mul_pred_add_choose_two hL hM'
      have hM_Z : ((M - 1 : ℕ) : ℤ) = ((M - m - 1 : ℕ) : ℤ) + (m : ℤ) := by omega
      rw [centeredSubsetSum_def, hmul, Nat.cast_sub (choose_two_le_subsetSum u), Nat.cast_mul,
        Nat.cast_mul, hM_Z]; nlinarith [hpredZ]
    have hP_eval : P.eval (x : ℂ) = ∏ j : Fin m, ((x : ℂ) - (y j : ℂ)) ^ (L ^ 2) := by
      simp [P, Polynomial.eval_prod]
    rw [hP_eval, show (∏ j : Fin m, ((x : ℂ) - (y j : ℂ)) ^ (L ^ 2)) *
        ((subsetVandermonde u : ℂ) * (x : ℂ) ^ (subsetSum u - L * (L - 1) / 2)) *
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * ((x : ℂ)⁻¹) ^ ((M - 1) * (L ^ 2 / 2))) =
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * (subsetVandermonde u : ℂ)) *
          ((x : ℂ) ^ (subsetSum u - L * (L - 1) / 2) * ((x : ℂ)⁻¹) ^ ((M - 1) * (L ^ 2 / 2))) *
          (∏ j : Fin m, ((x : ℂ) - (y j : ℂ)) ^ (L ^ 2)) by ring, hpow_x]; ring
  rw [repr_correlationGramVector]; simp_rw [hint_pt]
  rw [integral_const_mul, integral_zpow_mul_eval_haarProb hdeg (centeredSubsetSum u), map_smul,
    Finsupp.smul_apply, smul_eq_mul, ← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single u]
  · simp only [Module.Basis.coord_apply, map_smul, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [repr_circularCorrelationGramVector_of_even hL M m (fun n ↦ (y n : ℂ))
      (exteriorPower.revSubsetEquiv (L * (M - m)) L u),
      centeredSubsetSum_revSubsetEquiv hL u, subsetVandermonde_revSubsetEquiv u]
    dsimp only [P]; ring
  · intro s _ hs; rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right hs, smul_zero]
  · simp

/-- Hyperpfaffian reduction of `correlationGramVector` to `circularCorrelationGramVector` via
`Fin.revPerm` index-reversal invariance (`exteriorPower.hyperpfaffian_rev`). -/
theorem hyperpfaffianVec_correlationGramVector_circular {L : ℕ} (hL : Even L) (hL0 : 0 < L)
    {M m : ℕ} (hm : m ≤ M) (y : Fin m → Circle) :
    hyperpfaffianVec L (M - m)
        (correlationGramVector (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) L (M - m)
          (monomialFamily ℂ (L * (M - m)))
          (complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2) (fun _ ↦ 1))
          y) =
      (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - m) *
        hyperpfaffianVec L (M - m) (circularCorrelationGramVector L M m (fun n ↦ (y n : ℂ))) := by
  rw [correlationGramVector_circular_eq_smul hL hL0 hm y, hyperpfaffianVec_smul,
    hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_rev hL]

/-- Parity cancellation `I ^ ((M - m) * (M + m - 1) * (L ^ 2 / 2)) = 1` for even `L` and
`m ≤ M`. -/
theorem I_pow_circular_cancel {L : ℕ} (hL : Even L) {M m : ℕ} (hm : m ≤ M) :
    Complex.I ^ ((M - m) * (M + m - 1) * (L ^ 2 / 2)) = 1 := by
  have hev : Even ((M - m) * (M + m - 1)) := by
    rcases m with _ | m'
    · simpa using Nat.even_mul_pred_self M
    · rcases Nat.even_or_odd (M - (m' + 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (M + (m' + 1) - 1), by rw [hk]; ring⟩
      · exact ⟨(M - (m' + 1)) * (k + m' + 1), by
          rw [show M + (m' + 1) - 1 = 2 * (k + m' + 1) by omega]; ring⟩
  obtain ⟨a, ha⟩ := hev; obtain ⟨b, hb⟩ := even_half_sq_of_even hL
  rw [ha, hb, show (a + a) * (b + b) = 4 * (a * b) by ring]; exact I_pow_four_mul_eq_one (a * b)

private lemma prod_I_div_pow_eq {m : ℕ} (y : Fin m → Circle) (e : ℕ) :
    (∏ j : Fin m, (Complex.I / (y j : ℂ)) ^ e) =
      Complex.I ^ (m * e) * ∏ n : Fin m, (y n : ℂ) ^ (-(e : ℤ)) := by
  simp_rw [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm e m]
  congr 1; exact Finset.prod_congr rfl fun n _ ↦ by rw [← zpow_natCast, inv_zpow, ← zpow_neg]

private lemma I_pow_corr_cancel_diff {L M m : ℕ} (hL : Even L) (hm : m ≤ M) :
    Complex.I ^ (m * ((M - m) * (L ^ 2 / 2))) * (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - m) =
      1 := by
  rw [← pow_mul, ← pow_add]; rcases m with _ | m'
  · rw [zero_mul, zero_add, Nat.sub_zero, mul_comm _ M]
    exact I_pow_circular_partition_cancel hL M
  · rw [show (m' + 1) * ((M - (m' + 1)) * (L ^ 2 / 2)) + ((M - 1) * (L ^ 2 / 2)) *
        (M - (m' + 1)) = (M - (m' + 1)) * (M + (m' + 1) - 1) * (L ^ 2 / 2) by
      rw [show M + (m' + 1) - 1 = m' + 1 + (M - 1) by omega]; ring]
    exact I_pow_circular_cancel hL hm

/-- **Theorem 4.3 (`\label{thm:circ-thm}`):** hyperpfaffian formula for the `m`-point correlation
function `R_m(y)` of the circular `\beta = L^2` ensemble (`L` even positive, `m ≤ M`). -/
theorem circularCorrelationFn_eq_hyperpfaffian {L M m : ℕ} (hm : m ≤ M)
    (hL : Even L) (hL0 : 0 < L) (y : Fin m → Circle) :
    (circularCorrelationFn hm (L ^ 2) y : ℂ) =
      (M.factorial : ℂ) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)⁻¹ *
        ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ‖(y k : ℂ) - (y j : ℂ)‖ ^ (L ^ 2) : ℝ) : ℂ) *
        (∏ n : Fin m, (y n : ℂ) ^ (-(((M - m) * (L ^ 2 / 2) : ℕ) : ℤ))) *
        hyperpfaffianVec L (M - m) (circularCorrelationGramVector L M m (fun n ↦ (y n : ℂ))) := by
  have hmain := betaCorrelationFn_eq_norm_mul_hyperpfaffian_of_isBetaGauge
    (TauCeti.haarProb Circle) circleBetaGauge hm hL hL0
    (isCompleteMonicFamily_monomialFamily ℂ (L * (M - m)))
    (fun k _ ↦ integrable_zpow_mul_circularWeight M (L ^ 2) k) y
  rw [← circularCorrelationFn_def, ← circularPartitionFn_def,
    circularPartitionFn_eq_multinomial M (by rw [sq]; exact hL.mul_left L), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_inv, inv_inv,
    hyperpfaffianVec_correlationGramVector_circular hL hL0 hm y,
    show (∏ j : Fin m, ((Complex.I / (y j : ℂ)) ^ ((M - m) * (L ^ 2 / 2)) * ((1 : ℝ) : ℂ))) =
      Complex.I ^ (m * ((M - m) * (L ^ 2 / 2))) *
        ∏ n : Fin m, (y n : ℂ) ^ (-(((M - m) * (L ^ 2 / 2) : ℕ) : ℤ)) by
      simp_rw [Complex.ofReal_one, mul_one]; exact prod_I_div_pow_eq y _] at hmain
  calc (circularCorrelationFn hm (L ^ 2) y : ℂ)
      = ((M.factorial : ℂ) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)⁻¹ *
          ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ‖(y k : ℂ) - (y j : ℂ)‖ ^ (L ^ 2) : ℝ) : ℂ) *
          (∏ n : Fin m, (y n : ℂ) ^ (-(((M - m) * (L ^ 2 / 2) : ℕ) : ℤ)))) *
          (Complex.I ^ (m * ((M - m) * (L ^ 2 / 2))) *
            (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - m)) *
          hyperpfaffianVec L (M - m) (circularCorrelationGramVector L M m (fun n ↦ (y n : ℂ))) := by
        rw [hmain]; ring
    _ = _ := by rw [I_pow_corr_cancel_diff hL hm, mul_one]

/-- Norm-free Laurent form of Theorem 4.3 (`\label{thm:circ-thm}`), expressing the Vandermonde and
gauge weights purely via `∏_{j<k} (y_k - y_j)^{L^2} * ∏ y_n^{-(M-1)(L^2/2)}`. -/
theorem circularCorrelationFn_eq_hyperpfaffian_laurent {L M m : ℕ} (hm : m ≤ M)
    (hL : Even L) (hL0 : 0 < L) (y : Fin m → Circle) :
    (circularCorrelationFn hm (L ^ 2) y : ℂ) =
      (M.factorial : ℂ) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)⁻¹ *
        (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ((y k : ℂ) - (y j : ℂ)) ^ (L ^ 2)) *
        (∏ n : Fin m, (y n : ℂ) ^ (-(((M - 1) * (L ^ 2 / 2) : ℕ) : ℤ))) *
        hyperpfaffianVec L (M - m) (circularCorrelationGramVector L M m (fun n ↦ (y n : ℂ))) := by
  have hmain := betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge
    (TauCeti.haarProb Circle) circleBetaGauge hm hL hL0
    (isCompleteMonicFamily_monomialFamily ℂ (L * (M - m)))
    (fun k _ ↦ integrable_zpow_mul_circularWeight M (L ^ 2) k) y
  rw [← circularCorrelationFn_def, ← circularPartitionFn_def,
    circularPartitionFn_eq_multinomial M (by rw [sq]; exact hL.mul_left L), Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_inv, inv_inv,
    hyperpfaffianVec_correlationGramVector_circular hL hL0 hm y,
    show (∏ j : Fin m, complexEnsembleWeight (fun w : Circle ↦ Complex.I / (w : ℂ)) M (L ^ 2)
        (fun _ ↦ 1) (y j)) = Complex.I ^ (m * ((M - 1) * (L ^ 2 / 2))) *
        ∏ n : Fin m, (y n : ℂ) ^ (-(((M - 1) * (L ^ 2 / 2) : ℕ) : ℤ)) by
      simp_rw [complexEnsembleWeight_apply, Complex.ofReal_one, mul_one]
      exact prod_I_div_pow_eq y _] at hmain
  have hI : Complex.I ^ (m * ((M - 1) * (L ^ 2 / 2))) *
      (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - m) = 1 := by
    rw [← pow_mul, ← pow_add, mul_comm m _, ← mul_add, Nat.add_sub_of_le hm, mul_comm _ M]
    exact I_pow_circular_partition_cancel hL M
  calc (circularCorrelationFn hm (L ^ 2) y : ℂ)
      = ((M.factorial : ℂ) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)⁻¹ *
          (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ((y k : ℂ) - (y j : ℂ)) ^ (L ^ 2)) *
          (∏ n : Fin m, (y n : ℂ) ^ (-(((M - 1) * (L ^ 2 / 2) : ℕ) : ℤ)))) *
          (Complex.I ^ (m * ((M - 1) * (L ^ 2 / 2))) *
            (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - m)) *
          hyperpfaffianVec L (M - m) (circularCorrelationGramVector L M m (fun n ↦ (y n : ℂ))) := by
        rw [hmain]; ring
    _ = _ := by rw [hI, mul_one]

/-! ### 3. Shift `L`-Vectors `\epsilon^j`, Moduli `f_{\mathbf{y}}^\beta(\epsilon)`,
Conjugate Symmetry, and Corollary 4.4 -/

/-- Circular shift `L`-vector `\epsilon^j = \sum_{\delta\mathfrak{u} = j}`
`\widetilde{\Delta}\mathfrak{u} \, \mathbf{e}_{\mathfrak{u}} \in \bigwedge^L R^{L M'}`. -/
def circularShiftVec (R : Type*) [CommRing R] (L M' : ℕ) (j : ℤ) : ⋀[R]^L (Fin (L * M') → R) :=
  ∑ u : Set.powersetCard (Fin (L * M')) L,
    if centeredSubsetSum u = j then
      (subsetVandermonde u : R) • (Pi.basisFun R (Fin (L * M'))).exteriorPower L u
    else 0

/-- Definitional unfolding of `circularShiftVec`. -/
theorem circularShiftVec_def (R : Type*) [CommRing R] (L M' : ℕ) (j : ℤ) :
    circularShiftVec R L M' j = ∑ u : Set.powersetCard (Fin (L * M')) L,
      if centeredSubsetSum u = j then
        (subsetVandermonde u : R) • (Pi.basisFun R (Fin (L * M'))).exteriorPower L u
      else 0 := by rfl

@[simp, grind =]
theorem repr_circularShiftVec (R : Type*) [CommRing R] (L M' : ℕ) (j : ℤ)
    (u : Set.powersetCard (Fin (L * M')) L) :
    ((Pi.basisFun R (Fin (L * M'))).exteriorPower L).repr (circularShiftVec R L M' j) u =
      if centeredSubsetSum u = j then (subsetVandermonde u : R) else 0 := by
  rw [circularShiftVec_def]
  exact repr_sum_ite_eq _ (fun s ↦ centeredSubsetSum s = j) (fun s ↦ (subsetVandermonde s : R)) u

/-- At shift `j = 0`, `circularShiftVec` equals `circularGramVector`. -/
theorem circularShiftVec_zero_eq_circularGramVector (R : Type*) [CommRing R] (L M : ℕ) :
    circularShiftVec R L M 0 = circularGramVector R L M := by rfl

/-- Agreement of `circularShiftVec R 4 M' j` with `AppendixPolynomials.circularShiftFourVec`. -/
theorem circularShiftVec_four (R : Type*) [CommRing R] (M' : ℕ) (j : ℤ) :
    circularShiftVec R 4 M' j = circularShiftFourVec R M' j := by
  rw [circularShiftVec_def, circularShiftFourVec_def]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [centeredSubsetSum_four u, subsetVandermonde_def]

/-- Moduli shift-vector combination
`f_{\mathbf{y}}^\beta(\epsilon) = \sum_{j = -\beta m/2}^{\beta m/2} b_j(\mathbf{y}) \epsilon^j`. -/
def circularLaurentShiftSum (L M m : ℕ) (y : Fin m → ℂ) : ⋀[ℂ]^L (Fin (L * (M - m)) → ℂ) :=
  let P : ℂ[X] := ∏ n : Fin m, (Polynomial.X - Polynomial.C (y n)) ^ (L ^ 2)
  ∑ j ∈ Finset.Icc (-((L ^ 2 * m / 2 : ℕ) : ℤ)) ((L ^ 2 * m / 2 : ℕ) : ℤ),
    centeredLaurentCoeff (L ^ 2 * m / 2) P j • circularShiftVec ℂ L (M - m) j

/-- Definitional unfolding of `circularLaurentShiftSum`. -/
theorem circularLaurentShiftSum_def (L M m : ℕ) (y : Fin m → ℂ) :
    circularLaurentShiftSum L M m y =
      ∑ j ∈ Finset.Icc (-((L ^ 2 * m / 2 : ℕ) : ℤ)) ((L ^ 2 * m / 2 : ℕ) : ℤ),
        centeredLaurentCoeff (L ^ 2 * m / 2)
            (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n)) ^ (L ^ 2)) j •
          circularShiftVec ℂ L (M - m) j := by rfl

private lemma repr_sum_Icc_circularShiftVec {R : Type*} [CommRing R] (L M' s : ℕ) (f : ℤ → R)
    (u : Set.powersetCard (Fin (L * M')) L) :
    ((Pi.basisFun R (Fin (L * M'))).exteriorPower L).repr
        (∑ j ∈ Finset.Icc (-(s : ℤ)) s, f j • circularShiftVec R L M' j) u =
      if (centeredSubsetSum u).natAbs ≤ s then f (centeredSubsetSum u) * (subsetVandermonde u : R)
      else 0 := by
  rw [← Module.Basis.coord_apply, map_sum]
  simp_rw [map_smul, Module.Basis.coord_apply, repr_circularShiftVec, smul_eq_mul]
  by_cases hnat : (centeredSubsetSum u).natAbs ≤ s
  · rw [ite_eq_left hnat, Finset.sum_eq_single (centeredSubsetSum u)
      (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]; simp
  · rw [ite_eq_right hnat, Finset.sum_eq_zero]
    exact fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [show centeredSubsetSum u ≠ j by omega]

/-- Identification `\gamma_{\mathbf{y}} = f_{\mathbf{y}}^\beta(\epsilon)`. -/
theorem circularCorrelationGramVector_eq_circularLaurentShiftSum (L M m : ℕ) (y : Fin m → ℂ) :
    circularCorrelationGramVector L M m y = circularLaurentShiftSum L M m y := by
  apply ((Pi.basisFun ℂ (Fin (L * (M - m)))).exteriorPower L).repr.injective; ext u
  rw [repr_circularCorrelationGramVector, circularLaurentShiftSum_def,
    repr_sum_Icc_circularShiftVec]

/-- **Corollary 4.4 (`\label{cor:moduli}`):** moduli-shift-vector form of Theorem 4.3. -/
theorem circularCorrelationFn_eq_hyperpfaffian_moduli {L M m : ℕ} (hm : m ≤ M)
    (hL : Even L) (hL0 : 0 < L) (y : Fin m → Circle) :
    (circularCorrelationFn hm (L ^ 2) y : ℂ) =
      (M.factorial : ℂ) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)⁻¹ *
        ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ‖(y k : ℂ) - (y j : ℂ)‖ ^ (L ^ 2) : ℝ) : ℂ) *
        (∏ n : Fin m, (y n : ℂ) ^ (-(((M - m) * (L ^ 2 / 2) : ℕ) : ℤ))) *
        hyperpfaffianVec L (M - m) (circularLaurentShiftSum L M m (fun n ↦ (y n : ℂ))) := by
  rw [← circularCorrelationGramVector_eq_circularLaurentShiftSum]
  exact circularCorrelationFn_eq_hyperpfaffian hm hL hL0 y

private lemma star_centered_eval_circle {m β s : ℕ} (hβ : Even β) (hs2 : 2 * s = β * m)
    (j : ℤ) (z : ℂ) (w : Fin m → ℂ) (hz : z ≠ 0) (hw : ∀ n, w n ≠ 0)
    (hsz : star z = z⁻¹) (hsw : ∀ n, star (w n) = (w n)⁻¹) :
    let P : ℂ[X] := ∏ n : Fin m, (Polynomial.X - Polynomial.C (w n)) ^ β
    star (z ^ j * (z ^ (-(s : ℤ)) * P.eval z)) =
      ((∏ n : Fin m, w n) ^ β)⁻¹ * (z ^ (-j) * (z ^ (-(s : ℤ)) * P.eval z)) := by
  intro P
  have hP : star (P.eval z) = z ^ (-((β * m : ℕ) : ℤ)) * ((∏ n, w n) ^ β)⁻¹ * P.eval z := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, star_prod, star_pow, star_sub, hsz, hsw]
    have hfac (n : Fin m) : (z⁻¹ - (w n)⁻¹) ^ β =
        ((z⁻¹) ^ β * ((w n)⁻¹) ^ β) * (z - w n) ^ β := by
      have hsub : z⁻¹ - (w n)⁻¹ = -((z * w n)⁻¹ * (z - w n)) := by field_simp [hz, hw n]; ring
      rw [hsub, neg_pow, hβ.neg_one_pow, one_mul, mul_pow, mul_inv, mul_pow]
    have hwp : (∏ n : Fin m, (w n ^ β)⁻¹) = ((∏ n : Fin m, w n) ^ β)⁻¹ := by
      rw [Finset.prod_inv_distrib, ← Finset.prod_pow]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, ← pow_mul, zpow_neg, zpow_natCast, hwp]
  have hzj (k : ℤ) : star (z ^ k) = z ^ (-k) := by rw [star_zpow₀, hsz, inv_zpow, zpow_neg]
  have hpows : z ^ (s : ℤ) * z ^ (-((β * m : ℕ) : ℤ)) = z ^ (-(s : ℤ)) := by
    rw [← zpow_add₀ hz]; congr 1; omega
  rw [star_mul, star_mul, hzj j, hzj (-(s : ℤ)), neg_neg, hP, show z ^ (-((β * m : ℕ) : ℤ)) *
      ((∏ n, w n) ^ β)⁻¹ * P.eval z * z ^ (s : ℤ) * z ^ (-j) = ((∏ n, w n) ^ β)⁻¹ *
      (z ^ (-j) * ((z ^ (s : ℤ) * z ^ (-((β * m : ℕ) : ℤ))) * P.eval z)) by ring, hpows]

/-- **Conjugate-reciprocal symmetry of centered Laurent coefficients:** for even `β` and nodes
`y : Fin m → Circle`, `star (b_{-j}) = (∏ n, y_n ^ β)⁻¹ * b_j`. -/
theorem star_centeredLaurentCoeff_neg {m β : ℕ} (hβ : Even β) (y : Fin m → Circle) (j : ℤ) :
    star (centeredLaurentCoeff (β * m / 2)
        (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β) (-j)) =
      ((∏ n : Fin m, (y n : ℂ)) ^ β)⁻¹ *
        centeredLaurentCoeff (β * m / 2)
          (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β) j := by
  let P : ℂ[X] := ∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β
  let s : ℕ := β * m / 2
  have hs2 : 2 * s = β * m := Nat.two_mul_div_two_of_even (hβ.mul_right m)
  have hdeg : P.natDegree ≤ 2 * s := hs2 ▸ (natDegree_prod_sub_pow β m (fun n ↦ (y n : ℂ))).le
  have hconj_pt (x : Circle) : star ((x : ℂ) ^ j * ((x : ℂ) ^ (-(s : ℤ)) * P.eval (x : ℂ))) =
      ((∏ n : Fin m, (y n : ℂ)) ^ β)⁻¹ *
        ((x : ℂ) ^ (-j) * ((x : ℂ) ^ (-(s : ℤ)) * P.eval (x : ℂ))) :=
    star_centered_eval_circle hβ hs2 j (x : ℂ) (fun n ↦ (y n : ℂ)) (Circle.coe_ne_zero x)
      (fun n ↦ Circle.coe_ne_zero (y n))
      (by simpa [Complex.star_def] using (Circle.coe_inv_eq_conj x).symm)
      (fun n ↦ by simpa [Complex.star_def] using (Circle.coe_inv_eq_conj (y n)).symm)
  have hstar_int : star (centeredLaurentCoeff s P (-j)) =
      ∫ x : Circle, star ((x : ℂ) ^ j * ((x : ℂ) ^ (-(s : ℤ)) * P.eval (x : ℂ)))
        ∂(TauCeti.haarProb Circle) := by
    rw [← integral_zpow_mul_eval_haarProb hdeg j]; exact (integral_conj (𝕜 := ℂ)).symm
  rw [hstar_int]; simp_rw [hconj_pt]
  rw [integral_const_mul, integral_zpow_mul_eval_haarProb hdeg (-j), neg_neg]

/-- When `(∏ n, y_n) ^ β = 1` (for example `∏ n, y_n = 1`), `star (b_{-j}) = b_j`. -/
theorem star_centeredLaurentCoeff_neg_of_prod_eq_one {m β : ℕ} (hβ : Even β) (y : Fin m → Circle)
    (hy : (∏ n : Fin m, (y n : ℂ)) ^ β = 1) (j : ℤ) :
    star (centeredLaurentCoeff (β * m / 2)
        (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β) (-j)) =
      centeredLaurentCoeff (β * m / 2)
        (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β) j := by
  rw [star_centeredLaurentCoeff_neg hβ y j, hy, inv_one, one_mul]

/-- When `(∏ n, y_n) ^ β = 1`, the middle coefficient `b_0` is real (`b_0.im = 0`). -/
theorem centeredLaurentCoeff_zero_im_eq_zero_of_prod_eq_one {m β : ℕ} (hβ : Even β)
    (y : Fin m → Circle) (hy : (∏ n : Fin m, (y n : ℂ)) ^ β = 1) :
    (centeredLaurentCoeff (β * m / 2)
        (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β) 0).im = 0 := by
  have h := star_centeredLaurentCoeff_neg_of_prod_eq_one hβ y hy 0; rw [neg_zero] at h
  have him := congrArg Complex.im h
  change -(centeredLaurentCoeff (β * m / 2)
      (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β) 0).im = _ at him
  linarith

/-- When `(∏ n, y_n) ^ β = 1` and `Even β`, the lowest coefficient `b_{-β m/2}` equals `1`. -/
theorem centeredLaurentCoeff_neg_top_eq_one_of_prod_eq_one {m β : ℕ} (hβ : Even β)
    (y : Fin m → Circle) (hy : (∏ n : Fin m, (y n : ℂ)) ^ β = 1) :
    centeredLaurentCoeff (β * m / 2)
        (∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β)
        (-((β * m / 2 : ℕ) : ℤ)) = 1 := by
  have htop := centeredLaurentCoeff_top_eq_one
    (P := ∏ n : Fin m, (Polynomial.X - Polynomial.C (y n : ℂ)) ^ β)
    (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C _).pow β)
    (by rw [natDegree_prod_sub_pow, Nat.two_mul_div_two_of_even (hβ.mul_right m)])
  have hst := star_centeredLaurentCoeff_neg_of_prod_eq_one hβ y hy (β * m / 2 : ℕ)
  rw [htop] at hst; simpa using congrArg star hst

/-- Rotational normalization on `Circle`: for `1 ≤ m` and any `y : Fin m → Circle`, there exists
`α : Circle` such that `∏ n, α * y n = 1`. -/
theorem exists_mul_left_prod_eq_one {m : ℕ} (hm : 1 ≤ m) (y : Fin m → Circle) :
    ∃ α : Circle, ∏ n : Fin m, α * y n = 1 := by
  let w : Circle := ∏ n : Fin m, y n; let θw : ℝ := Complex.arg (w : ℂ)
  refine ⟨Circle.exp (-(θw / (m : ℝ))), ?_⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply Subtype.ext
  have hαm : ((Circle.exp (-(θw / (m : ℝ))) ^ m : Circle) : ℂ) =
      Complex.exp (-(θw : ℂ) * Complex.I) := by
    rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]; congr 1; push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  have hw : (w : ℂ) = Complex.exp ((θw : ℂ) * Complex.I) := by
    simpa [Circle.norm_coe] using (Complex.norm_mul_exp_arg_mul_I (w : ℂ)).symm
  rw [Circle.coe_mul, hαm, hw, Circle.coe_one, ← Complex.exp_add,
    show -(θw : ℂ) * Complex.I + (θw : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]

/-! ### 4. Section 4.2.1 Pair Correlation `R_2(\theta)` Expansions -/

/-- Rational specialization `(x - e^{i\theta})^\beta (x - e^{-i\theta})^\beta x^{-\beta} =`
`(x + x^{-1} - 2 \cos \theta)^\beta` for `x ≠ 0`. -/
theorem zpow_neg_mul_pair_eval (β : ℕ) (θ : ℝ) {x : ℂ} (hx : x ≠ 0) :
    x ^ (-(β : ℤ)) * ((x - (Circle.exp θ : ℂ)) ^ β * (x - (Circle.exp (-θ) : ℂ)) ^ β) =
      (x + x⁻¹ - ((2 * Real.cos θ : ℝ) : ℂ)) ^ β := by
  have hcos : (Circle.exp θ : ℂ) + (Circle.exp (-θ) : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]; ring
  have hprod : (Circle.exp θ : ℂ) * (Circle.exp (-θ) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have hpair : x⁻¹ * ((x - (Circle.exp θ : ℂ)) * (x - (Circle.exp (-θ) : ℂ))) =
      x + x⁻¹ - ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show (x - (Circle.exp θ : ℂ)) * (x - (Circle.exp (-θ) : ℂ)) =
      x ^ 2 - ((2 * Real.cos θ : ℝ) : ℂ) * x + 1 by rw [← hcos, ← hprod]; ring]
    field_simp [hx]; ring
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, ← mul_pow, hpair]

private lemma eval₂_intCast_ofReal (Q : ℤ[X]) (x : ℝ) :
    Q.eval₂ (Int.castRingHom ℂ) (x : ℂ) = ((Q.eval₂ (Int.castRingHom ℝ) x : ℝ) : ℂ) := by
  simp only [Polynomial.eval₂_eq_sum_range, eq_intCast]; push_cast; rfl

/-- Exact identification of the centered Laurent coefficient of
`\prod_{i=1}^2 (X - y_i)^\beta` at `(e^{i\theta}, e^{-i\theta})` with `pairLaurentCoeff`. -/
theorem centeredLaurentCoeff_pair_exp_eq_pairLaurentCoeff (β : ℕ) (j : ℤ) (θ : ℝ) :
    centeredLaurentCoeff β
        (∏ i : Fin 2,
          (Polynomial.X - Polynomial.C ((![Circle.exp θ, Circle.exp (-θ)] i : ℂ))) ^ β) j =
      (pairLaurentCoeff β j θ : ℂ) := by
  let P : ℂ[X] :=
    ∏ i : Fin 2, (Polynomial.X - Polynomial.C ((![Circle.exp θ, Circle.exp (-θ)] i : ℂ))) ^ β
  have hdeg : P.natDegree ≤ 2 * β := by rw [natDegree_prod_sub_pow, mul_comm]
  conv_lhs => rw [← neg_neg j, ← integral_zpow_mul_eval_haarProb hdeg (-j)]
  have hexp (x : Circle) : (x : ℂ) ^ (-(β : ℤ)) * P.eval (x : ℂ) =
      ∑ k ∈ Finset.Icc (-(β : ℤ)) β, (pairLaurentCoeff β k θ : ℂ) * (x : ℂ) ^ k := by
    rw [show P.eval (x : ℂ) = ((x : ℂ) - (Circle.exp θ : ℂ)) ^ β *
        ((x : ℂ) - (Circle.exp (-θ) : ℂ)) ^ β by simp [P, Fin.prod_univ_two],
      zpow_neg_mul_pair_eval β θ (Circle.coe_ne_zero x)]
    have hL := laurent_sub_pow_eq_sum_pairLaurentCoeffPoly β
      (Units.mk0 (x : ℂ) (Circle.coe_ne_zero x)) ((2 * Real.cos θ : ℝ) : ℂ)
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val] at hL
    rw [hL]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [eval₂_intCast_ofReal, ← pairLaurentCoeff_def]
  simp_rw [hexp]; rw [integral_zpow_mul_sum_Icc_haarProb, neg_neg]
  split_ifs with h
  · rfl
  · rw [Finset.mem_Icc] at h; rw [pairLaurentCoeff_eq_zero_of_lt (by omega) θ, Complex.ofReal_zero]

/-- Exact norm-Vandermonde simplification `|e^{-i\theta} - e^{i\theta}|^\beta =`
`(2 \sin \theta)^\beta` for even `β`. -/
theorem prod_norm_pair_exp_eq {β : ℕ} (hβ : Even β) (θ : ℝ) :
    (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j,
        ‖((![Circle.exp θ, Circle.exp (-θ)] k : Circle) : ℂ) -
          ((![Circle.exp θ, Circle.exp (-θ)] j : Circle) : ℂ)‖ ^ β) =
      (2 * Real.sin θ) ^ β := by
  rw [Fin.prod_univ_two, show (Finset.Ioi (0 : Fin 2)) = {1} by decide,
    show (Finset.Ioi (1 : Fin 2)) = ∅ by decide, Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Circle.coe_exp]
  rw [show Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - Complex.exp ((θ : ℝ) * Complex.I) =
      (-2 : ℂ) * Complex.I * (Real.sin θ : ℂ) by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
      rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring,
    norm_mul, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨r, rfl⟩ := hβ
  rw [mul_pow, mul_pow, show r + r = 2 * r by ring, pow_mul |Real.sin θ|, sq_abs, ← pow_mul]

/-- Real pair-correlation Gram `L`-vector `\sum_{j = -\beta}^\beta b_j(\theta) \epsilon^j` over
`ℝ`. -/
def circularPairGammaVec (L M : ℕ) (θ : ℝ) : ⋀[ℝ]^L (Fin (L * (M - 2)) → ℝ) :=
  ∑ j ∈ Finset.Icc (-((L ^ 2 : ℕ) : ℤ)) ((L ^ 2 : ℕ) : ℤ),
    pairLaurentCoeff (L ^ 2) j θ • circularShiftVec ℝ L (M - 2) j

/-- Definitional unfolding of `circularPairGammaVec`. -/
theorem circularPairGammaVec_def (L M : ℕ) (θ : ℝ) :
    circularPairGammaVec L M θ =
      ∑ j ∈ Finset.Icc (-((L ^ 2 : ℕ) : ℤ)) ((L ^ 2 : ℕ) : ℤ),
        pairLaurentCoeff (L ^ 2) j θ • circularShiftVec ℝ L (M - 2) j := by rfl

@[simp, grind =]
theorem repr_circularPairGammaVec (L M : ℕ) (θ : ℝ)
    (u : Set.powersetCard (Fin (L * (M - 2))) L) :
    ((Pi.basisFun ℝ (Fin (L * (M - 2)))).exteriorPower L).repr (circularPairGammaVec L M θ) u =
      if (centeredSubsetSum u).natAbs ≤ L ^ 2 then
        pairLaurentCoeff (L ^ 2) (centeredSubsetSum u) θ * (subsetVandermonde u : ℝ)
      else 0 := by
  rw [circularPairGammaVec_def]; exact repr_sum_Icc_circularShiftVec L (M - 2) (L ^ 2) _ u

/-- Agreement of `circularPairGammaVec 4 M θ` with `AppendixPolynomials.appendixGammaFourVec` at
`y = 2 * cos θ`. -/
theorem circularPairGammaVec_four (M : ℕ) (θ : ℝ) :
    circularPairGammaVec 4 M θ = appendixGammaFourVec ℝ (M - 2) (2 * Real.cos θ) := by
  rw [circularPairGammaVec_def, appendixGammaFourVec_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (4 ^ 2 : ℕ) = 16 by decide, pairLaurentCoeff_def, circularShiftVec_four ℝ (M - 2) j]

/-- Agreement of the complex `circularCorrelationGramVector` at `m = 2, y = (e^{iθ}, e^{-iθ})`
with `circularPairGammaVec`, in hyperpfaffian value. -/
theorem hyperpfaffianVec_circularCorrelationGramVector_two_exp (L M : ℕ) (θ : ℝ) :
    hyperpfaffianVec L (M - 2)
        (circularCorrelationGramVector L M 2 (fun n ↦ (![Circle.exp θ, Circle.exp (-θ)] n : ℂ))) =
      ((hyperpfaffianVec L (M - 2) (circularPairGammaVec L M θ) : ℝ) : ℂ) := by
  change _ = algebraMap ℝ ℂ (hyperpfaffianVec L (M - 2) (circularPairGammaVec L M θ))
  rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def,
    exteriorPower.hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff]
  congr 1; funext u
  simp only [Function.comp_apply, repr_circularCorrelationGramVector, repr_circularPairGammaVec,
    Nat.mul_div_left (L ^ 2) (by decide : 0 < 2)]
  split_ifs with h
  · rw [centeredLaurentCoeff_pair_exp_eq_pairLaurentCoeff]; push_cast; rfl
  · simp

/-- Real hyperpfaffian formula for `circularPairCorrelationAngle hM (L ^ 2) θ` (Section 4.2.1). -/
theorem circularPairCorrelationAngle_eq_hyperpfaffianVec {L M : ℕ} (hM : 2 ≤ M)
    (hL : Even L) (hL0 : 0 < L) (θ : ℝ) :
    circularPairCorrelationAngle hM (L ^ 2) θ =
      (M.factorial : ℝ) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℝ)⁻¹ *
        (2 * Real.sin θ) ^ (L ^ 2) *
        hyperpfaffianVec L (M - 2) (circularPairGammaVec L M θ) := by
  apply Complex.ofReal_injective
  rw [circularPairCorrelationAngle_def,
    circularCorrelationFn_eq_hyperpfaffian hM hL hL0 ![Circle.exp θ, Circle.exp (-θ)],
    prod_norm_pair_exp_eq (by rw [sq]; exact hL.mul_left L) θ,
    show (∏ n : Fin 2, ((![Circle.exp θ, Circle.exp (-θ)] n : Circle) : ℂ) ^
        (-(((M - 2) * (L ^ 2 / 2) : ℕ) : ℤ))) = 1 by
      rw [Fin.prod_univ_two]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← mul_zpow, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
        Circle.coe_one, one_zpow],
    mul_one, hyperpfaffianVec_circularCorrelationGramVector_two_exp]
  push_cast; rfl

/-- Membership predicate for the sorted zero-sum shift-tuple index set `E`
(`pfaffianext2_revised.tex`, line 1068): `j : Fin (M - 2) → ℤ` is monotone, satisfies
`|j n| ≤ β`, and has `∑ n, j n = 0`. -/
def IsSortedShiftTuple (M β : ℕ) (j : Fin (M - 2) → ℤ) : Prop :=
  Monotone j ∧ (∀ n : Fin (M - 2), |j n| ≤ (β : ℤ)) ∧ ∑ n : Fin (M - 2), j n = 0

@[simp, grind =]
theorem isSortedShiftTuple_iff (M β : ℕ) (j : Fin (M - 2) → ℤ) :
    IsSortedShiftTuple M β j ↔
      Monotone j ∧ (∀ n : Fin (M - 2), |j n| ≤ (β : ℤ)) ∧ ∑ n : Fin (M - 2), j n = 0 := Iff.rfl

/-- Finite index set `E` of sorted zero-sum shift tuples `j : Fin (M - 2) → ℤ` with
`|j n| ≤ β`. -/
def sortedShiftTuples (M β : ℕ) : Finset (Fin (M - 2) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (M - 2) ↦ Finset.Icc (-(β : ℤ)) (β : ℤ)).filter
    fun j ↦ (∀ a b : Fin (M - 2), a ≤ b → j a ≤ j b) ∧ ∑ n : Fin (M - 2), j n = 0

/-- Definitional unfolding of `sortedShiftTuples`. -/
theorem sortedShiftTuples_def (M β : ℕ) :
    sortedShiftTuples M β =
      (Fintype.piFinset fun _ : Fin (M - 2) ↦ Finset.Icc (-(β : ℤ)) (β : ℤ)).filter
        fun j ↦ (∀ a b : Fin (M - 2), a ≤ b → j a ≤ j b) ∧ ∑ n : Fin (M - 2), j n = 0 := by rfl

@[simp, grind =]
theorem mem_sortedShiftTuples_iff (M β : ℕ) (j : Fin (M - 2) → ℤ) :
    j ∈ sortedShiftTuples M β ↔ IsSortedShiftTuple M β j := by
  simp only [sortedShiftTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    isSortedShiftTuple_iff]
  exact ⟨fun ⟨hb, hm, hs⟩ ↦ ⟨fun _ _ hab ↦ hm _ _ hab, fun n ↦ abs_le.mpr (hb n), hs⟩,
    fun ⟨hm, hb, hs⟩ ↦ ⟨fun n ↦ abs_le.mp (hb n), fun _ _ hab ↦ hm hab, hs⟩⟩

/-- Multinomial multiplicity
`\mathrm{mult}(\mathbf{j}) = (M - 2)! / \prod_{|k| \leq \beta} N_{\{k\}}(\mathbf{j})!`
of a shift tuple `j : Fin (M - 2) → ℤ`. -/
def shiftTupleMult (M β : ℕ) (j : Fin (M - 2) → ℤ) : ℕ :=
  Nat.multinomial (Finset.Icc (-(β : ℤ)) β)
    fun k : ℤ ↦ (Finset.univ.filter fun n : Fin (M - 2) ↦ j n = k).card

/-- Definitional unfolding of `shiftTupleMult`. -/
theorem shiftTupleMult_def (M β : ℕ) (j : Fin (M - 2) → ℤ) :
    shiftTupleMult M β j = Nat.multinomial (Finset.Icc (-(β : ℤ)) β)
      (fun k : ℤ ↦ (Finset.univ.filter fun n : Fin (M - 2) ↦ j n = k).card) := by rfl

/-- Explicit factorial-ratio form
`\mathrm{mult}(\mathbf{j}) = (M - 2)! \prod_{|k| \leq \beta} (N_{\{k\}}(\mathbf{j})!)^{-1}`
over any characteristic-zero field `K`. -/
theorem shiftTupleMult_cast_eq {K : Type*} [Field K] [CharZero K] {M β : ℕ}
    {j : Fin (M - 2) → ℤ} (hj : ∀ n : Fin (M - 2), |j n| ≤ (β : ℤ)) :
    (shiftTupleMult M β j : K) =
      ((M - 2).factorial : K) *
        ∏ k ∈ Finset.Icc (-(β : ℤ)) β,
          (((Finset.univ.filter fun n : Fin (M - 2) ↦ j n = k).card.factorial : K)⁻¹) := by
  let cnt : ℤ → ℕ := fun k ↦ (Finset.univ.filter fun n : Fin (M - 2) ↦ j n = k).card
  have hsum_cnt : ∑ k ∈ Finset.Icc (-(β : ℤ)) β, cnt k = M - 2 := by
    have hcard := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin (M - 2)))
      (Finset.Icc (-(β : ℤ)) β) j
    rwa [show Finset.univ.filter (fun n : Fin (M - 2) ↦ j n ∈ Finset.Icc (-(β : ℤ)) β) =
      Finset.univ by ext n; simp [Finset.mem_Icc, abs_le.mp (hj n)],
      Finset.card_univ, Fintype.card_fin] at hcard
  have hspec := Nat.multinomial_spec (Finset.Icc (-(β : ℤ)) β) cnt; rw [hsum_cnt] at hspec
  have hcast : ((∏ k ∈ Finset.Icc (-(β : ℤ)) β, (cnt k)! : ℕ) : K) * (shiftTupleMult M β j : K) =
      ((M - 2).factorial : K) := by exact_mod_cast hspec
  have hprod_ne : ((∏ k ∈ Finset.Icc (-(β : ℤ)) β, (cnt k)! : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _)
  have hinv := congrArg (((∏ k ∈ Finset.Icc (-(β : ℤ)) β, (cnt k)! : ℕ) : K)⁻¹ * ·) hcast
  rw [← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul, Nat.cast_prod, ← Finset.prod_inv_distrib,
    mul_comm] at hinv; exact hinv

private lemma list_prod_sum_eq_sum_list_prod' {A ι : Type*} [Semiring A] (S : Finset ι) :
    ∀ {k : ℕ} (g : Fin k → ι → A),
      (List.ofFn fun r : Fin k ↦ ∑ i ∈ S, g r i).prod =
        ∑ f : Fin k → S, (List.ofFn fun r : Fin k ↦ g r (f r).1).prod
  | 0, _ => by simp
  | k + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_sum_eq_sum_list_prod' S (fun r i ↦ g r.succ i),
      Finset.sum_mul, ← Finset.sum_coe_sort S]
    simp_rw [Finset.mul_sum]
    let e : (S × (Fin k → S)) ≃ (Fin (k + 1) → S) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl, right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [e, List.ofFn_succ]

private lemma list_prod_smul_eq_prod_smul' {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] :
    ∀ {k : ℕ} (c : Fin k → R) (a : Fin k → A),
      (List.ofFn fun j : Fin k ↦ c j • a j).prod = (∏ j : Fin k, c j) • (List.ofFn a).prod
  | 0, _, _ => by simp
  | k + 1, c, a => by
    rw [List.ofFn_succ, List.prod_cons,
      show (fun i : Fin k ↦ c i.succ • a i.succ) = fun i ↦ Fin.tail c i • Fin.tail a i from rfl,
      list_prod_smul_eq_prod_smul' (Fin.tail c) (Fin.tail a), smul_mul_smul_comm,
      Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]; rfl

private lemma list_prod_even_basis_eq_zero_of_not_disjoint {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {N L : ℕ} (hL : Even L) (b : Module.Basis (Fin N) R V)
    {m : ℕ} (u : Fin m → Set.powersetCard (Fin N) L)
    (hnd : ¬ Pairwise fun a c ↦ Disjoint (u a).val (u c).val) :
    (List.ofFn fun n : Fin m ↦ b.ExteriorAlgebra (u n).val).prod = 0 := by
  obtain ⟨a, c, hac, hndac⟩ : ∃ a c : Fin m, a ≠ c ∧ ¬ Disjoint (u a).val (u c).val := by
    by_contra h; push Not at h; exact hnd fun a c hac ↦ h a c hac
  match m with
  | 0 => exact a.elim0
  | 1 => exact absurd (Subsingleton.elim a c) hac
  | k + 2 =>
    let σ₁ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 a
    let σ := σ₁ * Equiv.swap 1 (σ₁.symm c)
    have hne2 : (0 : Fin (k + 2)) ≠ σ₁.symm c := fun h ↦
      hac (by simpa [σ₁] using congrArg σ₁ h)
    have hσ0 : σ 0 = a := by
      dsimp only [σ]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hne2,
        Equiv.swap_apply_left]
    have hσ1 : σ 1 = c := by simp [σ]
    have hcoe : (List.ofFn fun n : Fin (k + 2) ↦ b.ExteriorAlgebra (u n).val) =
        List.ofFn fun n : Fin (k + 2) ↦
          ((b.exteriorPower L (u n) : ⋀[R]^L V) : ExteriorAlgebra R V) :=
      congrArg List.ofFn <| funext fun n ↦ by simp [ExteriorAlgebra.basis_eq_coe_basis]
    rw [hcoe, ← exteriorPower.list_prod_even_comp_perm hL (fun n ↦ b.exteriorPower L (u n)) σ,
      List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc]
    simp only [Fin.succ_zero_eq_one, hσ0, hσ1, ← ExteriorAlgebra.basis_eq_coe_basis]
    rw [ExteriorAlgebra.basis_mul_of_not_disjoint b (u a) (u c) hndac, zero_mul]

/-- For even `L`, the top-degree exterior integral of `∏_n \epsilon^{j_n}` vanishes unless
`∑ n, j_n = 0`. -/
theorem topIntegral_list_prod_circularShiftVec_eq_zero_of_sum_ne_zero {R : Type*} [CommRing R]
    {L m' : ℕ} (hL : Even L) {j : Fin m' → ℤ} (hsum : ∑ n : Fin m', j n ≠ 0) :
    (Pi.basisFun R (Fin (L * m'))).topIntegral
        (List.ofFn fun n : Fin m' ↦
          (circularShiftVec R L m' (j n) : ExteriorAlgebra R (Fin (L * m') → R))).prod = 0 := by
  let b := Pi.basisFun R (Fin (L * m'))
  have hexp (n : Fin m') :
      (circularShiftVec R L m' (j n) : ExteriorAlgebra R (Fin (L * m') → R)) =
        ∑ u : Set.powersetCard (Fin (L * m')) L,
          (if centeredSubsetSum u = j n then (subsetVandermonde u : R) else 0) •
            b.ExteriorAlgebra u.val := by
    rw [circularShiftVec_def, Submodule.coe_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> [rw [SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis b u]; simp]
  simp_rw [hexp]; rw [list_prod_sum_eq_sum_list_prod' Finset.univ, map_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [list_prod_smul_eq_prod_smul', map_smul, smul_eq_mul]
  by_cases hmatch : ∀ n : Fin m', centeredSubsetSum (f n).1 = j n
  · by_cases hdisj : Pairwise fun a c : Fin m' ↦ Disjoint (f a).1.val (f c).1.val
    · exfalso
      have hc : ∀ n : Fin m', (f n).1.val.card = L := fun n ↦ (f n).1.prop
      have hbi : Finset.univ.biUnion (fun n : Fin m' ↦ (f n).1.val) = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [Finset.card_biUnion (fun a _ c _ hac ↦ hdisj hac)]
        simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      have hsum_nat : (∑ n : Fin m', subsetSum (f n).1) = ∑ i : Fin (L * m'), (i : ℕ) := by
        simp_rw [subsetSum_eq_sum_val]
        rw [← Finset.sum_biUnion (fun a _ c _ hac ↦ hdisj hac), hbi]
      have h0 : ∑ n : Fin m', centeredSubsetSum (f n).1 = 0 := by
        simp_rw [centeredSubsetSum_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, hsum_nat,
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (L * m'), Finset.sum_range_id]
        have heq : m' * (L * (L * m' - 1) / 2) = L * m' * (L * m' - 1) / 2 :=
          Nat.mul_left_cancel (by decide : 0 < 2) (by
            rw [← mul_assoc, mul_comm 2 m', mul_assoc,
              Nat.two_mul_div_two_of_even (hL.mul_right _),
              Nat.two_mul_div_two_of_even ((hL.mul_right m').mul_right _)]; ring)
        rw [← Nat.cast_mul, heq, sub_self]
      exact hsum (by rw [← h0]; exact Finset.sum_congr rfl fun n _ ↦ (hmatch n).symm)
    · rw [list_prod_even_basis_eq_zero_of_not_disjoint hL b (fun n ↦ (f n).1) hdisj, map_zero,
        mul_zero]
  · push Not at hmatch; obtain ⟨n₀, hn₀⟩ := hmatch
    rw [Finset.prod_eq_zero (Finset.mem_univ n₀) (ite_eq_right hn₀), zero_mul]

/-- **Unordered multilinear sum expansion** of `circularPairCorrelationAngle hM (L ^ 2) θ`
(Section 4.2.1). -/
theorem circularPairCorrelationAngle_eq_sum_unordered {L M : ℕ} (hM : 2 ≤ M)
    (hL : Even L) (hL0 : 0 < L) (θ : ℝ) :
    circularPairCorrelationAngle hM (L ^ 2) θ =
      ((M.factorial : ℝ) / ((M - 2).factorial : ℝ)) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℝ)⁻¹ *
        (2 * Real.sin θ) ^ (L ^ 2) *
        ∑ f : Fin (M - 2) → Finset.Icc (-((L ^ 2 : ℕ) : ℤ)) ((L ^ 2 : ℕ) : ℤ),
          (∏ n : Fin (M - 2), pairLaurentCoeff (L ^ 2) (f n : ℤ) θ) *
            (Pi.basisFun ℝ (Fin (L * (M - 2)))).topIntegral
              (List.ofFn fun n : Fin (M - 2) ↦
                (circularShiftVec ℝ L (M - 2) (f n : ℤ) :
                  ExteriorAlgebra ℝ (Fin (L * (M - 2)) → ℝ))).prod := by
  rw [circularPairCorrelationAngle_eq_hyperpfaffianVec hM hL hL0 θ, circularPairGammaVec_def,
    hyperpfaffianVec_def, exteriorPower.hyperpfaffian_sum_eq_inv_factorial_mul_sum hL hL0]
  simp_rw [SetLike.val_smul, list_prod_smul_eq_prod_smul', map_smul, smul_eq_mul]
  rw [div_eq_mul_inv]; ring

private lemma perm_stab_card_eq_prod_factorial {k : ℕ} {S : Finset ℤ} {j : Fin k → ℤ}
    (hjS : ∀ n : Fin k, j n ∈ S) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦ j ∘ τ = j).card =
      ∏ a ∈ S, (Finset.univ.filter fun n : Fin k ↦ j n = a).card ! := by
  classical
  let toPerm (g : (a : S) → Equiv.Perm {n : Fin k // j n = a.1}) : Equiv.Perm (Fin k) :=
    let f : Fin k → Fin k := fun n ↦ (g ⟨j n, hjS n⟩ ⟨n, rfl⟩).1
    have happly (n : Fin k) (a : S) (ha : j n = a.1) : f n = (g a ⟨n, ha⟩).1 := by
      have hs : (⟨j n, hjS n⟩ : S) = a := Subtype.ext ha; subst hs; rfl
    have hfj (n : Fin k) : j (f n) = j n := (g ⟨j n, hjS n⟩ ⟨n, rfl⟩).2
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun n₁ n₂ h12 ↦ by
      have hj12 : j n₁ = j n₂ := by rw [← hfj n₁, ← hfj n₂, h12]
      have h2 := happly n₂ ⟨j n₁, hjS n₁⟩ hj12.symm
      rw [← h12, happly n₁ ⟨j n₁, hjS n₁⟩ rfl] at h2
      exact congrArg Subtype.val ((g ⟨j n₁, hjS n₁⟩).injective (Subtype.ext h2)))
  let e : {τ : Equiv.Perm (Fin k) // j ∘ τ = j} ≃
      ((a : S) → Equiv.Perm {n : Fin k // j n = a.1}) :=
    { toFun := fun τ a ↦
        { toFun := fun n ↦ ⟨τ.1 n.1, by simpa [Function.comp] using (congrFun τ.2 n.1).trans n.2⟩
          invFun := fun n ↦ ⟨τ.1.symm n.1, by
            have h := congrFun τ.2 (τ.1.symm n.1)
            dsimp [Function.comp] at h; rw [τ.1.apply_symm_apply] at h; exact h.symm.trans n.2⟩
          left_inv := fun n ↦ Subtype.ext (τ.1.symm_apply_apply n.1)
          right_inv := fun n ↦ Subtype.ext (τ.1.apply_symm_apply n.1) }
      invFun := fun g ↦ ⟨toPerm g, funext fun n ↦ (g ⟨j n, hjS n⟩ ⟨n, rfl⟩).2⟩
      left_inv := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun a ↦ Equiv.ext fun ⟨n, hn⟩ ↦ Subtype.ext <| by
        have hs : (⟨j n, hjS n⟩ : S) = a := Subtype.ext hn
        change (g ⟨j n, hjS n⟩ ⟨n, rfl⟩).1 = (g a ⟨n, hn⟩).1; subst hs; rfl }
  have h1 : (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦ j ∘ τ = j).card =
      Fintype.card {τ : Equiv.Perm (Fin k) // j ∘ τ = j} := by
    rw [← Fintype.card_coe (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦ j ∘ τ = j)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun τ ↦ by simp)
  rw [h1, Fintype.card_congr e, Fintype.card_pi]; simp_rw [Fintype.card_perm, Fintype.card_subtype]
  exact Finset.prod_coe_sort S (fun a ↦ (Finset.univ.filter fun n : Fin k ↦ j n = a).card !)

private lemma card_fiber_sort_eq_multinomial {M β : ℕ} {j : Fin (M - 2) → ℤ}
    (hj : IsSortedShiftTuple M β j) :
    ((Fintype.piFinset fun _ : Fin (M - 2) ↦ Finset.Icc (-(β : ℤ)) (β : ℤ)).filter
        fun g ↦ g ∘ Tuple.sort g = j).card = shiftTupleMult M β j := by
  classical
  let S : Finset ℤ := Finset.Icc (-(β : ℤ)) (β : ℤ)
  let F : Finset (Fin (M - 2) → ℤ) :=
    (Fintype.piFinset fun _ : Fin (M - 2) ↦ S).filter fun g ↦ g ∘ Tuple.sort g = j
  have hjS : ∀ n : Fin (M - 2), j n ∈ S := fun n ↦ Finset.mem_Icc.mpr (abs_le.mp (hj.2.1 n))
  have hfib_sum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Equiv.Perm (Fin (M - 2)))) F (fun σ ↦ j ∘ ⇑σ)
  have hfilt_univ :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin (M - 2)) ↦ j ∘ ⇑σ ∈ F) = Finset.univ :=
    Finset.filter_eq_self.mpr fun σ _ ↦ Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      fun n ↦ hjS (σ n), by rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
        Tuple.sort_eq_refl_iff_monotone.mpr hj.1]; rfl⟩
  rw [hfilt_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib_sum
  have hfib_const (g : Fin (M - 2) → ℤ) (hg : g ∈ F) :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (M - 2)) ↦ j ∘ ⇑σ = g).card =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (M - 2)) ↦ j ∘ ⇑τ = j).card :=
    Finset.card_bij (fun σ _ ↦ σ * Tuple.sort g)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, (Finset.mem_filter.mp hσ).2,
          (Finset.mem_filter.mp hg).2]⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun τ hτ ↦ ⟨τ * (Tuple.sort g)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, (Finset.mem_filter.mp hτ).2,
          ← (Finset.mem_filter.mp hg).2, Function.comp_assoc, ← Equiv.Perm.coe_mul,
          mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]⟩, by simp [mul_assoc]⟩)
  have hprod : F.card * ∏ a ∈ S, (Finset.univ.filter fun n : Fin (M - 2) ↦ j n = a).card ! =
      (M - 2).factorial := by
    rw [← perm_stab_card_eq_prod_factorial hjS, ← smul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_congr rfl fun g hg ↦ (hfib_const g hg).symm).trans hfib_sum
  have hspec := Nat.multinomial_spec S
    (fun a : ℤ ↦ (Finset.univ.filter fun n : Fin (M - 2) ↦ j n = a).card)
  rw [show ∑ a ∈ S, (Finset.univ.filter fun n : Fin (M - 2) ↦ j n = a).card = M - 2 by
    simpa [show Finset.univ.filter (fun n : Fin (M - 2) ↦ j n ∈ S) = Finset.univ by
      ext n; simp [hjS n]] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin (M - 2))) S j] at hspec
  exact Nat.mul_right_cancel (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (hprod.trans (hspec.symm.trans (mul_comm _ _)))

/-- **Repaired Section 4.2.1 pair-correlation expansion (`\label{sec:pair-cor}`, line 1077)** as a
multinomial-weighted sum over sorted zero-sum shift tuples `E = sortedShiftTuples M (L^2)` (without
the spurious `(2\pi)⁻¹` factor; see source discrepancies). -/
theorem circularPairCorrelationAngle_eq_sum_sorted {L M : ℕ} (hM : 2 ≤ M)
    (hL : Even L) (hL0 : 0 < L) (θ : ℝ) :
    circularPairCorrelationAngle hM (L ^ 2) θ =
      ((M.factorial : ℝ) / ((M - 2).factorial : ℝ)) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℝ)⁻¹ *
        (2 * Real.sin θ) ^ (L ^ 2) *
        ∑ j ∈ sortedShiftTuples M (L ^ 2),
          (shiftTupleMult M (L ^ 2) j : ℝ) *
            (∏ n : Fin (M - 2), pairLaurentCoeff (L ^ 2) (j n) θ) *
            (Pi.basisFun ℝ (Fin (L * (M - 2)))).topIntegral
              (List.ofFn fun n : Fin (M - 2) ↦
                (circularShiftVec ℝ L (M - 2) (j n) :
                  ExteriorAlgebra ℝ (Fin (L * (M - 2)) → ℝ))).prod := by
  classical
  rw [circularPairCorrelationAngle_eq_sum_unordered hM hL hL0 θ]; congr 1
  let S : Finset ℤ := Finset.Icc (-((L ^ 2 : ℕ) : ℤ)) ((L ^ 2 : ℕ) : ℤ)
  let G : Finset (Fin (M - 2) → ℤ) := Fintype.piFinset fun _ : Fin (M - 2) ↦ S
  let term : (Fin (M - 2) → ℤ) → ℝ := fun g ↦
    (∏ n : Fin (M - 2), pairLaurentCoeff (L ^ 2) (g n) θ) *
      (Pi.basisFun ℝ (Fin (L * (M - 2)))).topIntegral (List.ofFn fun n : Fin (M - 2) ↦
        (circularShiftVec ℝ L (M - 2) (g n) : ExteriorAlgebra ℝ (Fin (L * (M - 2)) → ℝ))).prod
  have hbij : (∑ f : Fin (M - 2) → S, term (fun n ↦ (f n : ℤ))) = ∑ g ∈ G, term g :=
    Finset.sum_bij (fun (f : Fin (M - 2) → S) _ n ↦ (f n : ℤ))
      (fun f _ ↦ Fintype.mem_piFinset.mpr fun n ↦ (f n).2)
      (fun _ _ _ _ h ↦ funext fun n ↦ Subtype.ext (congrFun h n))
      (fun g hg ↦ ⟨fun n ↦ ⟨g n, Fintype.mem_piFinset.mp hg n⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  let G₀ : Finset (Fin (M - 2) → ℤ) := G.filter fun g ↦ ∑ n : Fin (M - 2), g n = 0
  have hfilt : ∑ g ∈ G, term g = ∑ g ∈ G₀, term g := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs with hs
    · rfl
    · simp [term, topIntegral_list_prod_circularShiftVec_eq_zero_of_sum_ne_zero hL hs]
  have hmaps : ∀ g ∈ G₀, g ∘ Tuple.sort g ∈ sortedShiftTuples M (L ^ 2) := by
    intro g hg; obtain ⟨hgG, hsum⟩ := Finset.mem_filter.mp hg
    rw [mem_sortedShiftTuples_iff, isSortedShiftTuple_iff]
    refine ⟨Tuple.monotone_sort g, fun n ↦ abs_le.mpr (Finset.mem_Icc.mp
      (Fintype.mem_piFinset.mp hgG (Tuple.sort g n))), by rw [← hsum]; exact Equiv.sum_comp _ g⟩
  rw [hbij, hfilt, ← Finset.sum_fiberwise_of_maps_to hmaps term]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_prop := (mem_sortedShiftTuples_iff M (L ^ 2) j).mp hj
  have hconst : ∀ g ∈ G₀.filter (fun g ↦ g ∘ Tuple.sort g = j), term g = term j := by
    intro g hg; dsimp only [term]; rw [← (Finset.mem_filter.mp hg).2,
      ← Equiv.prod_comp (Tuple.sort g) (fun n ↦ pairLaurentCoeff (L ^ 2) (g n) θ),
      ← exteriorPower.list_prod_even_comp_perm hL
        (fun n ↦ circularShiftVec ℝ L (M - 2) (g n)) (Tuple.sort g)]; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfib_eq : G₀.filter (fun g ↦ g ∘ Tuple.sort g = j) =
      G.filter (fun g ↦ g ∘ Tuple.sort g = j) := by
    ext g; simp only [G₀, Finset.mem_filter, and_assoc]
    exact ⟨fun ⟨hg, _, hs⟩ ↦ ⟨hg, hs⟩, fun ⟨hg, hs⟩ ↦ ⟨hg, by
      rw [← Equiv.sum_comp (Tuple.sort g) g]
      exact (congrArg (Finset.sum Finset.univ) hs).trans hj_prop.2.2, hs⟩⟩
  rw [hfib_eq]; change ((G.filter fun g ↦ g ∘ Tuple.sort g = j).card : ℝ) * term j = _
  rw [card_fiber_sort_eq_multinomial hj_prop]; dsimp only [term]; ring

/-! ### 5. Exact Appendix Pair-Correlation Evaluations (`\beta = 16, M \in \{4, 5, 6\}`) and
Integral Normalization Witnesses -/

/-- Exact agreement between `circularCorrelationGramVector 4 M 2 ![Circle.exp θ, Circle.exp (-θ)]`
and `appendixGammaFourVec ℂ (M - 2) (2 * cos θ)` (Appendix Cases I–III bridge). -/
theorem circularCorrelationGramVector_four_two_exp (M : ℕ) (θ : ℝ) :
    circularCorrelationGramVector 4 M 2 (fun n ↦ (![Circle.exp θ, Circle.exp (-θ)] n : ℂ)) =
      appendixGammaFourVec ℂ (M - 2) ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [circularCorrelationGramVector_eq_circularLaurentShiftSum, circularLaurentShiftSum_def,
    appendixGammaFourVec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (4 ^ 2 : ℕ) = 16 by decide, show 16 * 2 / 2 = 16 by decide,
    circularShiftVec_four ℂ (M - 2) j, centeredLaurentCoeff_pair_exp_eq_pairLaurentCoeff,
    pairLaurentCoeff_def, ← eval₂_intCast_ofReal]

private lemma circularPairCorrelationAngle_sixteen_of_eval {M D : ℕ} (hM : 2 ≤ M)
    (hmul : Nat.multinomial Finset.univ (fun _ : Fin M ↦ 8) = D) {P : ℤ[X]} (θ : ℝ)
    (hpf : ((M - 2).factorial : ℝ) * exteriorPower.hyperpfaffian 4 (M - 2)
        (Pi.basisFun ℝ (Fin (4 * (M - 2)))) (appendixGammaFourVec ℝ (M - 2) (2 * Real.cos θ)) =
      (P.map (Int.castRingHom ℝ)).eval (2 * Real.cos θ)) :
    circularPairCorrelationAngle hM 16 θ =
      ((M.factorial : ℝ) / ((M - 2).factorial : ℝ) * (D : ℝ)⁻¹) *
        (2 * Real.sin θ) ^ 16 * (P.map (Int.castRingHom ℝ)).eval (2 * Real.cos θ) := by
  have h := circularPairCorrelationAngle_eq_hyperpfaffianVec hM
    (by decide : Even 4) (by decide : 0 < 4) θ
  rw [show (4 ^ 2 : ℕ) = 16 by decide, show (16 / 2 : ℕ) = 8 by decide, hmul,
    circularPairGammaVec_four, hyperpfaffianVec_def] at h
  rw [h, ← hpf]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- **Appendix Case I (`\beta = 16, M = 4`, polynomial form, repaired Haar normalization):**
`R_2(\theta) = (12 / 99561092450391000) (2 \sin \theta)^{16} r(2 \cos \theta)`. -/
theorem circularPairCorrelationAngle_four_sixteen_poly (θ : ℝ) :
    circularPairCorrelationAngle (by decide : 2 ≤ 4) 16 θ =
      (12 / 99561092450391000 : ℝ) * (2 * Real.sin θ) ^ 16 *
        (appendixPolyM4.map (Int.castRingHom ℝ)).eval (2 * Real.cos θ) := by
  rw [circularPairCorrelationAngle_sixteen_of_eval (by decide : 2 ≤ 4) multinomial_fin_four_eight
    θ (by simpa [Nat.factorial] using two_factorial_mul_hyperpfaffian_appendixGamma_M4 ℝ _)]
  norm_num [Nat.factorial]

/-- **Appendix Case I (`\beta = 16, M = 4`, Fourier cosine form, repaired Haar normalization):**
`R_2(\theta) = (12 / 99561092450391000) (2 \sin \theta)^{16} appendixFourierM4(\theta)`. -/
theorem circularPairCorrelationAngle_four_sixteen_fourier (θ : ℝ) :
    circularPairCorrelationAngle (by decide : 2 ≤ 4) 16 θ =
      (12 / 99561092450391000 : ℝ) * (2 * Real.sin θ) ^ 16 * appendixFourierM4 θ := by
  rw [circularPairCorrelationAngle_four_sixteen_poly, appendixPolyM4_two_cos]

/-- **Appendix Case II (`\beta = 16, M = 5`, polynomial form, repaired Haar normalization):**
`R_2(\theta) = (20 / 7656714453153197981835000) (2 \sin \theta)^{16} r(2 \cos \theta)`. -/
theorem circularPairCorrelationAngle_five_sixteen_poly (θ : ℝ) :
    circularPairCorrelationAngle (by decide : 2 ≤ 5) 16 θ =
      (20 / 7656714453153197981835000 : ℝ) * (2 * Real.sin θ) ^ 16 *
        (appendixPolyM5.map (Int.castRingHom ℝ)).eval (2 * Real.cos θ) := by
  rw [circularPairCorrelationAngle_sixteen_of_eval (by decide : 2 ≤ 5) multinomial_fin_five_eight
    θ (by simpa [Nat.factorial] using three_factorial_mul_hyperpfaffian_appendixGamma_M5 ℝ _)]
  norm_num [Nat.factorial]

/-- **Appendix Case II (`\beta = 16, M = 5`, Fourier cosine form, repaired Haar normalization):**
`R_2(\theta) = (20 / 7656714453153197981835000) (2 \sin \theta)^{16} appendixFourierM5(\theta)`. -/
theorem circularPairCorrelationAngle_five_sixteen_fourier (θ : ℝ) :
    circularPairCorrelationAngle (by decide : 2 ≤ 5) 16 θ =
      (20 / 7656714453153197981835000 : ℝ) * (2 * Real.sin θ) ^ 16 * appendixFourierM5 θ := by
  rw [circularPairCorrelationAngle_five_sixteen_poly, appendixPolyM5_two_cos]

/-- **Appendix Case III (`\beta = 16, M = 6`, polynomial form, repaired Haar normalization):**
`R_2(\theta) = (30 / 2889253496242619386328267523990000) (2 \sin \theta)^{16} r(2 \cos \theta)`.
-/
theorem circularPairCorrelationAngle_six_sixteen_poly (θ : ℝ) :
    circularPairCorrelationAngle (by decide : 2 ≤ 6) 16 θ =
      (30 / 2889253496242619386328267523990000 : ℝ) * (2 * Real.sin θ) ^ 16 *
        (appendixPolyM6.map (Int.castRingHom ℝ)).eval (2 * Real.cos θ) := by
  rw [circularPairCorrelationAngle_sixteen_of_eval (by decide : 2 ≤ 6) multinomial_fin_six_eight
    θ (by simpa [Nat.factorial] using four_factorial_mul_hyperpfaffian_appendixGamma_M6 ℝ _)]
  norm_num [Nat.factorial]

/-- **Appendix Case III (`\beta = 16, M = 6`, Fourier cosine form, repaired Haar normalization):**
`R_2(\theta) = (30 / 2889253496242619386328267523990000) (2 \sin \theta)^{16}`
`appendixFourierM6(\theta)`. -/
theorem circularPairCorrelationAngle_six_sixteen_fourier (θ : ℝ) :
    circularPairCorrelationAngle (by decide : 2 ≤ 6) 16 θ =
      (30 / 2889253496242619386328267523990000 : ℝ) * (2 * Real.sin θ) ^ 16 *
        appendixFourierM6 θ := by
  rw [circularPairCorrelationAngle_six_sixteen_poly, appendixPolyM6_two_cos]

/-- Continuity of `circularPairCorrelationAngle hM β`. -/
theorem continuous_circularPairCorrelationAngle {M : ℕ} (hM : 2 ≤ M) (β : ℕ) :
    Continuous (circularPairCorrelationAngle hM β) := by
  change Continuous fun θ ↦ circularPairCorrelationAngle hM β θ
  simp_rw [circularPairCorrelationAngle_def, circularCorrelationFn_def, betaCorrelationFn_def,
    marginalCorrelationReal_def, ← circularJointDensity_def]
  refine continuous_const.mul ?_
  have hcont_joint : Continuous (fun p : (ℝ × (Fin (M - 2) → Circle)) ↦
      circularJointDensity M β (concatConfig hM ![Circle.exp p.1, Circle.exp (-p.1)] p.2)) := by
    refine (continuous_circularJointDensity M β).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : (i : ℕ) < 2
    · simp_rw [concatConfig_lt hM _ _ i hi]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with h0 | h1
      · simp_rw [show (⟨(i : ℕ), hi⟩ : Fin 2) = 0 from Fin.ext h0, Matrix.cons_val_zero]
        exact Circle.exp.continuous.comp continuous_fst
      · simp_rw [show (⟨(i : ℕ), hi⟩ : Fin 2) = 1 from Fin.ext h1, Matrix.cons_val_one]
        exact Circle.exp.continuous.comp continuous_fst.neg
    · simp_rw [concatConfig_ge hM _ _ i (not_lt.mp hi)]
      exact (continuous_apply _).comp continuous_snd
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Fin M → Circle))).exists_bound_of_continuousOn
      (continuous_circularJointDensity M β).continuousOn
  exact continuous_of_dominated (bound := fun _ : Fin (M - 2) → Circle ↦ C)
    (fun θ ↦ (hcont_joint.comp (Continuous.prodMk_right θ)).aestronglyMeasurable)
    (fun θ ↦ Filter.Eventually.of_forall fun x ↦ hC _ (Set.mem_univ _)) (integrable_const C)
    (Filter.Eventually.of_forall fun x ↦ hcont_joint.comp (Continuous.prodMk_left x))

private lemma intervalIntegral_sub_half_periodic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g Real.pi) (θ₀ : ℝ) :
    ∫ θ₁ : ℝ, g ((θ₀ - θ₁) / 2) ∂ProbabilityTheory.zeroTwoPiProbMeasure =
      ∫ t : ℝ, g t ∂ProbabilityTheory.zeroTwoPiProbMeasure := by
  rw [ProbabilityTheory.zeroTwoPiProbMeasure_def, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 1; let f₁ : ℝ → ℝ := fun u ↦ g (u / 2)
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := fun u ↦ by
    dsimp only [f₁]; rw [add_div, show 2 * Real.pi / 2 = Real.pi by ring]; exact hg_per (u / 2)
  have hsub := intervalIntegral.integral_comp_sub_left f₁ θ₀ (a := 0) (b := 2 * Real.pi)
  have hper1 := hf₁_per.intervalIntegral_add_eq (θ₀ - 2 * Real.pi) 0
  have hdiv := intervalIntegral.integral_comp_div g (a := 0) (b := 2 * Real.pi)
    (by norm_num : (2 : ℝ) ≠ 0)
  have hper2 := hg_per.intervalIntegral_add_eq Real.pi 0
  rw [sub_zero] at hsub; rw [sub_add_cancel, zero_add] at hper1
  rw [zero_div, show 2 * Real.pi / 2 = Real.pi by ring, smul_eq_mul] at hdiv
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hper2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  change ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), f₁ (θ₀ - θ₁) = ∫ t in (0 : ℝ)..(2 * Real.pi), g t
  rw [hsub, hper1]; change ∫ u in (0 : ℝ)..(2 * Real.pi), g (u / 2) = _
  rw [hdiv, ← hadj, hper2]; ring

/-- **Universal pair-correlation integral normalization:** for every `2 ≤ M` and even `β`,
`\int_0^{2\pi} R_2(\theta) \, d\theta / (2\pi) = M (M - 1)`. -/
theorem integral_circularPairCorrelationAngle_zeroTwoPi {M β : ℕ} (hM : 2 ≤ M) (hβ : Even β) :
    ∫ θ, circularPairCorrelationAngle hM β θ ∂ProbabilityTheory.zeroTwoPiProbMeasure =
      (M : ℝ) * ((M : ℝ) - 1) := by
  let haar2 : Measure (Fin 2 → Circle) := Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb Circle
  let unif2 : Measure (Fin 2 → ℝ) :=
    Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.zeroTwoPiProbMeasure
  have hhaar2 : haar2 = unif2.map (fun (θ : Fin 2 → ℝ) (i : Fin 2) ↦ Circle.exp (θ i)) := by
    dsimp only [haar2]; rw [← ProbabilityTheory.map_exp_zeroTwoPiProbMeasure_eq_haarProb]
    exact (Measure.pi_map_pi fun _ : Fin 2 ↦ Circle.exp.continuous.measurable.aemeasurable).symm
  have hsplit :=
    integral_pi_split (TauCeti.haarProb Circle) hM (integrable_circularJointDensity M β)
  rw [integral_circularJointDensity_eq_one M hβ] at hsplit
  have hfun_eq : (fun y : Fin 2 → Circle ↦ circularCorrelationFn hM β y) =
      fun y : Fin 2 → Circle ↦ ((M.factorial : ℝ) / ((M - 2).factorial : ℝ)) *
        ∫ x : Fin (M - 2) → Circle, circularJointDensity M β (concatConfig hM y x)
          ∂(Measure.pi fun _ : Fin (M - 2) ↦ TauCeti.haarProb Circle) := by
    ext y; simp [circularCorrelationFn_def, betaCorrelationFn_def, marginalCorrelationReal_def,
      circularJointDensity_def]
  have hR2_int : ∫ y : Fin 2 → Circle, circularCorrelationFn hM β y ∂haar2 =
      (M.factorial : ℝ) / ((M - 2).factorial : ℝ) := by
    rw [hfun_eq, integral_const_mul, ← hsplit, mul_one]
  have hprod_int : Integrable (fun p : (Fin 2 → Circle) × (Fin (M - 2) → Circle) ↦
      circularJointDensity M β (concatConfig hM p.1 p.2))
      (haar2.prod (Measure.pi fun _ : Fin (M - 2) ↦ TauCeti.haarProb Circle)) :=
    ((measurePreserving_concatConfig (TauCeti.haarProb Circle) hM).integrable_comp_emb
      (concatConfigMeasurableEquiv Circle hM).measurableEmbedding).mpr
      (integrable_circularJointDensity M β) |>.congr (Filter.Eventually.of_forall fun p ↦ by simp)
  have hR2_aesm : AEStronglyMeasurable (circularCorrelationFn hM β) haar2 := by
    change AEStronglyMeasurable (fun y ↦ circularCorrelationFn hM β y) haar2
    rw [hfun_eq]; exact (hprod_int.integral_prod_left.const_mul _).aestronglyMeasurable
  have hR2_unif : ∫ θ : Fin 2 → ℝ, circularPairCorrelationAngle hM β ((θ 0 - θ 1) / 2) ∂unif2 =
      (M.factorial : ℝ) / ((M - 2).factorial : ℝ) := by
    have hmap_meas : AEMeasurable (fun (θ : Fin 2 → ℝ) (i : Fin 2) ↦ Circle.exp (θ i)) unif2 :=
      (continuous_pi fun i ↦
        Circle.exp.continuous.comp (continuous_apply i)).measurable.aemeasurable
    rw [← hR2_int, hhaar2, MeasureTheory.integral_map hmap_meas (hhaar2 ▸ hR2_aesm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [show (fun i : Fin 2 ↦ Circle.exp (θ i)) = ![Circle.exp (θ 0), Circle.exp (θ 1)] from
      funext fun i ↦ by fin_cases i <;> rfl, circularCorrelationFn_two_exp hM β (θ 0) (θ 1)]
  let g := circularPairCorrelationAngle hM β
  have hg_cont : Continuous g := continuous_circularPairCorrelationAngle hM β
  have hg_per : Function.Periodic g Real.pi := circularPairCorrelationAngle_add_pi hM β
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hg_cont.continuousOn (s := Set.Icc 0 Real.pi))
  have hg_bound (t : ℝ) : ‖g t‖ ≤ C := by
    rw [← hg_per.sub_zsmul_eq ⌊t / Real.pi⌋, zsmul_eq_mul]
    exact hC _ ⟨by linarith [(le_div_iff₀ Real.pi_pos).mp (Int.floor_le (t / Real.pi))],
      by linarith [(div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (t / Real.pi))]⟩
  have hg_int_prod : Integrable (fun p : ℝ × ℝ ↦ g ((p.1 - p.2) / 2))
      (ProbabilityTheory.zeroTwoPiProbMeasure.prod ProbabilityTheory.zeroTwoPiProbMeasure) :=
    Integrable.of_bound
      (hg_cont.comp ((continuous_fst.sub continuous_snd).div_const 2)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun _ ↦ hg_bound _)
  have hfubini : ∫ θ : Fin 2 → ℝ, g ((θ 0 - θ 1) / 2) ∂unif2 = ∫ θ₀ : ℝ,
      (∫ θ₁ : ℝ, g ((θ₀ - θ₁) / 2) ∂ProbabilityTheory.zeroTwoPiProbMeasure)
        ∂ProbabilityTheory.zeroTwoPiProbMeasure := by
    have hcomp := (MeasureTheory.measurePreserving_piFinTwo
      (fun _ : Fin 2 ↦ ProbabilityTheory.zeroTwoPiProbMeasure)).integral_comp'
      (fun p : ℝ × ℝ ↦ g ((p.1 - p.2) / 2))
    simp only [MeasurableEquiv.piFinTwo_apply] at hcomp
    rw [show unif2 = Measure.pi fun _ ↦ ProbabilityTheory.zeroTwoPiProbMeasure from rfl,
      hcomp, MeasureTheory.integral_prod _ hg_int_prod]
  have hconst_int : ∫ θ₀ : ℝ, (∫ θ₁ : ℝ, g ((θ₀ - θ₁) / 2)
      ∂ProbabilityTheory.zeroTwoPiProbMeasure) ∂ProbabilityTheory.zeroTwoPiProbMeasure =
      ∫ t : ℝ, g t ∂ProbabilityTheory.zeroTwoPiProbMeasure := by
    simp_rw [intervalIntegral_sub_half_periodic hg_cont hg_per]; simp
  have hfac_eq : ((M.factorial : ℝ) / ((M - 2).factorial : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) := by
    have hM2 : M = (M - 2) + 2 := by omega
    have hM_cast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
      linarith [show ((M - 2 : ℕ) : ℝ) + 2 = (M : ℝ) by exact_mod_cast hM2.symm]
    conv_lhs => rw [hM2, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; rw [hM_cast]; ring
  rw [← hconst_int, ← hfubini, hR2_unif, hfac_eq]

/-- Concrete normalization witness for `M = 4, β = 16`:
`\int_0^{2\pi} R_2(\theta) \, d\theta / (2\pi) = 12 = 4 \cdot 3` (repaired normalization without
the spurious `(2\pi)^{-1}` factor). -/
theorem integral_circularPairCorrelationAngle_four_sixteen_zeroTwoPi :
    ∫ θ, circularPairCorrelationAngle (by decide : 2 ≤ 4) 16 θ
        ∂ProbabilityTheory.zeroTwoPiProbMeasure = 12 := by
  rw [integral_circularPairCorrelationAngle_zeroTwoPi (by decide : 2 ≤ 4) (by decide : Even 16)]
  norm_num

/-- Concrete Appendix Case I Fourier integral witness:
`(12 / 99561092450391000) \int_0^{2\pi} (2 \sin \theta)^{16} r(2 \cos \theta) \, d\theta`
`/ (2\pi) = 12`. -/
theorem integral_appendixFourierM4_mul_sin_pow_zeroTwoPi :
    ∫ θ, (12 / 99561092450391000 : ℝ) * (2 * Real.sin θ) ^ 16 * appendixFourierM4 θ
        ∂ProbabilityTheory.zeroTwoPiProbMeasure = 12 := by
  simp_rw [← circularPairCorrelationAngle_four_sixteen_fourier]
  exact integral_circularPairCorrelationAngle_four_sixteen_zeroTwoPi

end Papers.arxiv_2509_05487

end
