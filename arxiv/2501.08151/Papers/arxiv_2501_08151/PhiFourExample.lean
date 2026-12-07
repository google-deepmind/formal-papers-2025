module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.ExponentialRenorm
public import Papers.arxiv_2501_08151.PhiFourCoproduct
public import Papers.arxiv_2501_08151.Section2Examples

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sections 5.1–5.2 (Part II): `\Phi^4_3` Counterterms, Cumulant Re-Indexing, and 3D Witness

Formalizes the counterterm computation and cumulant-expansion re-indexing of Sections 5.1–5.2 of
Yvain Bruned and Yingtong Hou, *Renormalising Feynman diagrams with multi-indices*
(`arXiv:2501.08151v3`, `multi_indices_QFT.tex`, `L3011–3194`) under standard Lean axioms, building
on `PhiFourCoproduct`:

- Counterterms `\gamma_4 = 0`, `\gamma_2 = 8 a^2 \Pi_\mathbf{M}(z_3^2)`, and
  `\gamma_0 = (a^2 / 2)\Pi_\mathbf{M}(z_4^2) - (a^3 / 6)\Pi_\mathbf{M}(z_4^3)` from
  `prop:exponential` (`L3170–3193`).
- Algebraic cumulant re-indexing (`L3143–3168`) and full instantiation of `prop_exponential_diagram`
  and `prop_exponential_subcritical_trunc` matching `renormalisation_measure2` (`L3165`).
- Genuine 3D centered Gaussian non-vacuity witness on the unit cube `[0, 1]^3 \subset \mathbb{R}^3`
  with constant covariance `K \equiv 1`, evaluating `\Pi_\mathbf{M}(z_3^2) = 6`,
  `\Pi_\mathbf{M}(z_4^2) = 24`, `\Pi_\mathbf{M}(z_4^3) = 1728`, and `\gamma_2 = 48 a^2`.

## Source correspondence

- `\Phi^4_3` cumulant re-indexing and `renormalisation_measure2`
  (`multi_indices_QFT.tex`, Section 5.2, `L3142–3168`)
- Counterterms `\gamma_4, \gamma_2, \gamma_0` via `prop:exponential` (`L3170–3194`)

## Formalization Notes

See `Papers/arxiv_2501_08151/README.md` (`## Formalization Notes`, Note 3): in
`multi_indices_QFT.tex`, `L3149–3152` omits the prefactor `(-\alpha)^n / n!` from the summand for
`n \ge 4`, `L3157` prints `(-\alpha)^p` instead of `(-\alpha)^q`, and `L3156–3161` includes
`1, z_2, z_4` outside `MultiIndex` alongside `z_2 z_4` whose valuation `\Pi_\mathbf{M}` vanishes
(disproved and repaired in Section 7 below).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators Matrix RealInnerProductSpace TensorProduct
open MeasureTheory ProbabilityTheory

/-! ### Private Combinatorial Helpers for `\Phi^4_3` Counterterms -/

private theorem mem_rawMultiIndexOfSizeWithRule_single_four (n : ℕ) :
    Finsupp.single 4 n ∈ rawMultiIndexOfSizeWithRule phi43Rule n := by
  rw [mem_rawMultiIndexOfSizeWithRule]
  refine ⟨multiNorm_single 4 n, fun k hk ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; simp at hk
  · rw [Finsupp.support_single 4 hn, Finset.mem_singleton] at hk
    subst hk
    exact mem_phi43Rule.mpr (Or.inr rfl)

private theorem upsilonRaw_single_four_of_mem_rule {a : ℝ} {n : ℕ} {γ : RawMultiIndex}
    (hγ : γ ∈ rawMultiIndexOfSizeWithRule phi43Rule n) (hne : γ ≠ Finsupp.single 4 n) :
    upsilonRaw (Finsupp.single 4 a) γ = 0 := by
  obtain ⟨hnorm, hsub⟩ := mem_rawMultiIndexOfSizeWithRule.mp hγ
  have hex : ∃ j ∈ γ.support, j ≠ 4 := by
    by_contra hall
    push Not at hall
    have hsupp : γ.support ⊆ {4} := fun j hj ↦ Finset.mem_singleton.mpr (hall j hj)
    have h4 : γ 4 = n := by
      have hsum : multiNorm γ = γ 4 := by
        rw [multiNorm_def, Finsupp.sum,
          Finset.sum_subset hsupp fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj,
          Finset.sum_singleton]
      exact hsum.symm.trans hnorm
    apply hne
    ext j
    by_cases hj : j = 4
    · subst hj; simp [h4]
    · simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte]
      by_contra h0
      exact hj (hall j (Finsupp.mem_support_iff.mpr h0))
  obtain ⟨j, hj_supp, hj4⟩ := hex
  have hj2 : j = 2 := by
    rcases mem_phi43Rule.mp (hsub hj_supp) with rfl | rfl
    · rfl
    · exact absurd rfl hj4
  subst hj2
  rw [upsilonRaw_def]
  refine Finset.prod_eq_zero hj_supp ?_
  have hj_pos : γ 2 ≠ 0 := Finsupp.mem_support_iff.mp hj_supp
  simp [hj_pos]

private theorem upsilonRaw_single_four_self (a : ℝ) (n : ℕ) :
    upsilonRaw (Finsupp.single 4 a) (Finsupp.single 4 n) = (-a) ^ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [upsilonRaw_def, Finsupp.support_single 4 hn]

private theorem phi43_derivD_iterate_coeff_single_four_ne_zero {δ : MultiIndex}
    (hneg : IsNegDegMultiIndex 3 (-1) δ) {k n : ℕ}
    (hne : (derivD^[k] (MvPolynomial.monomial δ.1 1)).coeff (Finsupp.single 4 n) ≠ 0) :
    (δ = phi43Z3Sq ∧ n = 2 ∧ k = 2) ∨
      (δ = phi43Z4Pow 2 (by omega) ∧ n = 2 ∧ k = 0) ∨
      (δ = phi43Z4Pow 3 (by omega) ∧ n = 3 ∧ k = 0) := by
  have hγ : Finsupp.single 4 n ∈ (derivD^[k] (MvPolynomial.monomial δ.1 1)).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hB : ∀ j ∈ (Finsupp.single 4 n).support, j ≤ 4 := fun j hj ↦ by
    have hj4 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    omega
  have hδle := le_of_mem_support_derivD_iterate hγ hB
  obtain ⟨hN, hE⟩ := derivD_iterate_support_norm_edgeSum hγ
  simp only [multiNorm_single, multiEdgeSum_single] at hN hE
  rcases (isNegDeg_phi43_of_le_four hδle).mp hneg with rfl | rfl | rfl
  · simp only [phi43Z3Sq_val, multiNorm_single, multiEdgeSum_single] at hN hE
    exact Or.inl ⟨rfl, hN, by omega⟩
  · simp only [phi43Z4Pow_val, multiNorm_single, multiEdgeSum_single] at hN hE
    exact Or.inr (Or.inl ⟨rfl, hN, by omega⟩)
  · simp only [phi43Z4Pow_val, multiNorm_single, multiEdgeSum_single] at hN hE
    exact Or.inr (Or.inr ⟨rfl, hN, by omega⟩)

private theorem gammaCoeffAt_phi43_eq_zero_of (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (a : ℝ)
    {k n : ℕ}
    (hk : ∀ δ : MultiIndex, IsNegDegMultiIndex 3 (-1) δ →
      (derivD^[k] (MvPolynomial.monomial δ.1 1)).coeff (Finsupp.single 4 n) = 0) :
    gammaCoeffAt 3 (-1) phi43Rule χ (Finsupp.single 4 a) k n = 0 := by
  rw [gammaCoeffAt_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  by_cases hEq : γ = Finsupp.single 4 n
  · subst hEq
    refine Finset.sum_eq_zero fun δ hδ ↦ ?_
    rw [rawInnerM_monomial_right, hk δ (mem_negDegMultiIndexOfSizeForRule.mp hδ).1,
      zero_mul, zero_div, mul_zero, zero_mul]
  · refine Finset.sum_eq_zero fun δ _ ↦ ?_
    rw [upsilonRaw_single_four_of_mem_rule hγ hEq, mul_zero]

private theorem gammaCoeffAt_phi43_single_eq (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (a : ℝ)
    {k n : ℕ} {δ₀ : MultiIndex}
    (hmem : δ₀ ∈ negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule n)
    (huniq : ∀ δ : MultiIndex, IsNegDegMultiIndex 3 (-1) δ → δ ≠ δ₀ →
      (derivD^[k] (MvPolynomial.monomial δ.1 1)).coeff (Finsupp.single 4 n) = 0) :
    gammaCoeffAt 3 (-1) phi43Rule χ (Finsupp.single 4 a) k n =
      -(χ (MvPolynomial.X δ₀) *
        rawInnerM (derivD^[k] (MvPolynomial.monomial δ₀.1 1))
          (MvPolynomial.monomial (Finsupp.single 4 n) 1) /
        ((k.factorial : ℝ) * (rawHatSymmFactorM (Finsupp.single 4 n) : ℝ) *
          (symmFactorM δ₀ : ℝ)) *
        (-a) ^ n) := by
  rw [gammaCoeffAt_def,
    Finset.sum_eq_single (Finsupp.single 4 n)
      (fun γ hγ hne ↦ Finset.sum_eq_zero fun δ _ ↦ by
        rw [upsilonRaw_single_four_of_mem_rule hγ hne, mul_zero])
      (fun hnot ↦ absurd (mem_rawMultiIndexOfSizeWithRule_single_four n) hnot),
    Finset.sum_eq_single δ₀
      (fun δ hδ hne ↦ by
        rw [rawInnerM_monomial_right,
          huniq δ (mem_negDegMultiIndexOfSizeForRule.mp hδ).1 hne,
          zero_mul, zero_div, mul_zero, zero_mul])
      (fun hnot ↦ absurd hmem hnot),
    upsilonRaw_single_four_self]
  ring

/-! ### 4. Counterterms `\gamma_4, \gamma_2, \gamma_0` via `prop:exponential` -/

public section

/-- For `\Phi^4_3` with rule `\{2, 4\}`, all counterterm coefficients `\gamma_{k,n}` vanish for
`n > 3`. -/
theorem gammaCoeffAt_phi43_eq_zero_of_gt_three (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ)
    (α : ℕ →₀ ℝ) (k : ℕ) {n : ℕ} (hn : 3 < n) :
    gammaCoeffAt 3 (-1) phi43Rule χ α k n = 0 := by
  rw [gammaCoeffAt_def, negDegMultiIndexOfSizeForRule_phi43_gt_three hn]
  simp

/-- Degree-`n` quartic counterterm coefficient `\gamma_{4,n}` vanishes for every `n : ℕ`. -/
theorem gammaCoeffAt_phi43_four (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (a : ℝ) (n : ℕ) :
    gammaCoeffAt 3 (-1) phi43Rule χ (Finsupp.single 4 a) 4 n = 0 := by
  refine gammaCoeffAt_phi43_eq_zero_of χ a fun δ hdeg ↦ ?_
  by_contra hne
  rcases phi43_derivD_iterate_coeff_single_four_ne_zero hdeg hne with
    ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> omega

/-- Quartic counterterm `\gamma_4 = 0` (`L3181`). -/
theorem gammaReal_phi43_four (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (a : ℝ) :
    gammaReal 3 (-1) phi43Rule χ (Finsupp.single 4 a) 3 4 = 0 := by
  rw [gammaReal_def]
  exact Finset.sum_eq_zero fun n _ ↦ gammaCoeffAt_phi43_four χ a n

/-- Exact degree-`n` mass counterterm coefficient `\gamma_{2,n}` (`L3183–3186`). -/
theorem gammaCoeffAt_phi43_two {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) (n : ℕ) :
    gammaCoeffAt 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 2 n =
      if n = 2 then 8 * a ^ 2 * piM Λ K X P phi43Z3Sq else 0 := by
  by_cases hn : n = 2
  · subst hn
    simp only [↓reduceIte]
    have hmem : phi43Z3Sq ∈ negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule 2 := by
      rw [negDegMultiIndexOfSizeForRule_phi43_two]
      exact Finset.mem_insert_self _ _
    rw [gammaCoeffAt_phi43_single_eq _ a hmem fun δ hdeg hne ↦ by
      by_contra hc
      rcases phi43_derivD_iterate_coeff_single_four_ne_zero hdeg hc with
        ⟨hEq, _, _⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
      · exact hne hEq
      · omega
      · omega]
    have hχ : bphzCharacterM Λ K X P 3 (-1) (MvPolynomial.X phi43Z3Sq) =
        -piM Λ K X P phi43Z3Sq := by
      rw [bphzCharacterM_apply, antipodeM_phi43_z3Sq, map_neg, piMAlg_X]
    have hcoeff2 :
        (derivD^[2] (MvPolynomial.monomial phi43Z3Sq.1 1)).coeff (Finsupp.single 4 2) = 2 := by
      rw [phi43Z3Sq_val, derivD_z3Sq_two,
        show ∀ (p q : MvPolynomial ℕ ℝ) m, (p + q).coeff m = p.coeff m + q.coeff m from
          fun p q m ↦ DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single 3 1 + Finsupp.single 5 1 ≠ Finsupp.single 4 2 := fun h ↦ by
        have := congrArg (fun f : RawMultiIndex ↦ f 3) h
        simp at this
      simp [hne]
    have hS4 : (rawSymmFactorM (Finsupp.single 4 2) : ℝ) = 1152 := by
      rw [rawSymmFactorM_single]; norm_num [Nat.factorial]
    have hH4 : (rawHatSymmFactorM (Finsupp.single 4 2) : ℝ) = 2 := by
      rw [rawHatSymmFactorM_single]; norm_num [Nat.factorial]
    have hS3 : (symmFactorM phi43Z3Sq : ℝ) = 72 := by
      rw [symmFactorM_def, phi43Z3Sq_val, rawSymmFactorM_single]; norm_num [Nat.factorial]
    rw [hχ, rawInnerM_monomial_right, hcoeff2, hS4, hH4, hS3]
    norm_num [Nat.factorial]
    ring
  · simp only [hn, ↓reduceIte]
    refine gammaCoeffAt_phi43_eq_zero_of _ a fun δ hdeg ↦ ?_
    by_contra hc
    rcases phi43_derivD_iterate_coeff_single_four_ne_zero hdeg hc with
      ⟨_, hn2, _⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
    · exact hn hn2
    · omega
    · omega

/-- Exact mass counterterm `\gamma_2 = 8 a^2 \Pi_\mathbf{M}(z_3^2)` (`L3183–3186`). -/
theorem gammaReal_phi43_two {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    gammaReal 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 3 2 =
      8 * a ^ 2 * piM Λ K X P phi43Z3Sq := by
  rw [gammaReal_def]
  simp [gammaCoeffAt_phi43_two]

/-- Exact degree-`n` vacuum counterterm coefficient `\gamma_{0,n}` (`L3190–3191`). -/
theorem gammaCoeffAt_phi43_zero {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) (n : ℕ) :
    gammaCoeffAt 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 0 n =
      if n = 2 then (a ^ 2 / 2) * piM Λ K X P (phi43Z4Pow 2 (by omega))
      else if n = 3 then -(a ^ 3 / 6) * piM Λ K X P (phi43Z4Pow 3 (by omega))
      else 0 := by
  by_cases hn2 : n = 2
  · subst hn2
    simp only [↓reduceIte]
    have hmem : phi43Z4Pow 2 (by omega) ∈ negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule 2 := by
      rw [negDegMultiIndexOfSizeForRule_phi43_two]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [gammaCoeffAt_phi43_single_eq _ a hmem fun δ hdeg hne ↦ by
      by_contra hc
      rcases phi43_derivD_iterate_coeff_single_four_ne_zero hdeg hc with
        ⟨_, _, hk⟩ | ⟨hEq, _, _⟩ | ⟨_, _, _⟩
      · omega
      · exact hne hEq
      · omega]
    have hχ : bphzCharacterM Λ K X P 3 (-1) (MvPolynomial.X (phi43Z4Pow 2 (by omega))) =
        -piM Λ K X P (phi43Z4Pow 2 (by omega)) := by
      rw [bphzCharacterM_apply, antipodeM_phi43_z4Pow2, map_neg, piMAlg_X]
    have hcoeff1 :
        (derivD^[0] (MvPolynomial.monomial (phi43Z4Pow 2 (by omega)).1 1)).coeff
          (Finsupp.single 4 2) = 1 := by
      simp [phi43Z4Pow_val]
    have hS4 : (symmFactorM (phi43Z4Pow 2 (by omega)) : ℝ) =
        (rawSymmFactorM (Finsupp.single 4 2) : ℝ) := by
      rw [symmFactorM_def, phi43Z4Pow_val]
    have hH4 : (rawHatSymmFactorM (Finsupp.single 4 2) : ℝ) = 2 := by
      rw [rawHatSymmFactorM_single]; norm_num [Nat.factorial]
    have hS4_ne : (rawSymmFactorM (Finsupp.single 4 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rawSymmFactorM_pos _).ne'
    rw [hχ, rawInnerM_monomial_right, hcoeff1, one_mul, hS4, hH4, Nat.factorial_zero, Nat.cast_one]
    field_simp [hS4_ne]
  · simp only [hn2, ↓reduceIte]
    by_cases hn3 : n = 3
    · subst hn3
      simp only [↓reduceIte]
      have hmem :
          phi43Z4Pow 3 (by omega) ∈ negDegMultiIndexOfSizeForRule 3 (-1) phi43Rule 3 :=
        mem_negDegMultiIndexOfSizeForRule.mpr
          ⟨isNegDeg_phi43_z4Pow3, by simp, by simp [multiEdgeSum_single]⟩
      rw [gammaCoeffAt_phi43_single_eq _ a hmem fun δ hdeg hne ↦ by
        by_contra hc
        rcases phi43_derivD_iterate_coeff_single_four_ne_zero hdeg hc with
          ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨hEq, _, _⟩
        · omega
        · omega
        · exact hne hEq]
      have hχ : bphzCharacterM Λ K X P 3 (-1) (MvPolynomial.X (phi43Z4Pow 3 (by omega))) =
          -piM Λ K X P (phi43Z4Pow 3 (by omega)) := by
        rw [bphzCharacterM_apply, antipodeM_phi43_z4Pow3, map_neg, piMAlg_X]
      have hcoeff1 :
          (derivD^[0] (MvPolynomial.monomial (phi43Z4Pow 3 (by omega)).1 1)).coeff
            (Finsupp.single 4 3) = 1 := by
        simp [phi43Z4Pow_val]
      have hS4 : (symmFactorM (phi43Z4Pow 3 (by omega)) : ℝ) =
          (rawSymmFactorM (Finsupp.single 4 3) : ℝ) := by
        rw [symmFactorM_def, phi43Z4Pow_val]
      have hH4 : (rawHatSymmFactorM (Finsupp.single 4 3) : ℝ) = 6 := by
        rw [rawHatSymmFactorM_single]; norm_num [Nat.factorial]
      have hS4_ne : (rawSymmFactorM (Finsupp.single 4 3) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (rawSymmFactorM_pos _).ne'
      rw [hχ, rawInnerM_monomial_right, hcoeff1, one_mul, hS4, hH4, Nat.factorial_zero,
        Nat.cast_one]
      field_simp [hS4_ne]
    · simp only [hn3, ↓reduceIte]
      refine gammaCoeffAt_phi43_eq_zero_of _ a fun δ hdeg ↦ ?_
      by_contra hc
      rcases phi43_derivD_iterate_coeff_single_four_ne_zero hdeg hc with
        ⟨_, _, hk⟩ | ⟨_, hn2', _⟩ | ⟨_, hn3', _⟩
      · omega
      · exact hn2 hn2'
      · exact hn3 hn3'

/-- Exact vacuum counterterm `\gamma_0 = \frac{a^2}{2}\Pi_\mathbf{M}(z_4^2) -
\frac{a^3}{6}\Pi_\mathbf{M}(z_4^3)` (`L3190–3191`). -/
theorem gammaReal_phi43_zero {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    gammaReal 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 3 0 =
      (a ^ 2 / 2) * piM Λ K X P (phi43Z4Pow 2 (by omega)) -
        (a ^ 3 / 6) * piM Λ K X P (phi43Z4Pow 3 (by omega)) := by
  rw [gammaReal_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    gammaCoeffAt_phi43_zero]
  norm_num
  ring

/-! ### 5. `prop:exponential` Instantiation and Cumulant Re-Indexing (`L3143–3193`) -/

/-- Renormalised coupling vector `\alpha' = \alpha z_4 + \gamma_2 z_2` for `\Phi^4_3`, where
`\gamma_2 = 8 a^2 \Pi_\mathbf{M}(z_3^2)`. -/
noncomputable def phi43AlphaShift {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) : ℕ →₀ ℝ :=
  Finsupp.single 4 a + Finsupp.single 2 (8 * a ^ 2 * piM Λ K X P phi43Z3Sq)

/-- Unfolding lemma for `phi43AlphaShift`. -/
theorem phi43AlphaShift_def {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    phi43AlphaShift Λ K X P a =
      Finsupp.single 4 a + Finsupp.single 2 (8 * a ^ 2 * piM Λ K X P phi43Z3Sq) := by rfl

@[simp]
theorem phi43AlphaShift_two {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    phi43AlphaShift Λ K X P a 2 = 8 * a ^ 2 * piM Λ K X P phi43Z3Sq := by
  simp [phi43AlphaShift_def]

@[simp]
theorem phi43AlphaShift_four {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    phi43AlphaShift Λ K X P a 4 = a := by
  simp [phi43AlphaShift_def]

@[simp]
theorem phi43AlphaShift_zero {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    phi43AlphaShift Λ K X P a 0 = 0 := by
  simp [phi43AlphaShift_def]

/-- Support of `phi43AlphaShift` is contained in `phi43Rule = {2, 4}`. -/
theorem phi43AlphaShift_support {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    (phi43AlphaShift Λ K X P a).support ⊆ phi43Rule := by
  intro k hk
  rw [phi43AlphaShift_def, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply] at hk
  rw [mem_phi43Rule]
  by_cases h4 : 4 = k <;> by_cases h2 : 2 = k
  · omega
  · exact Or.inr h4.symm
  · exact Or.inl h2.symm
  · simp [h4, h2] at hk

/-- Pointwise agreement of `phi43AlphaShift` with `\alpha_k + \gamma_k` across `phi43Rule`. -/
theorem phi43AlphaShift_eq_add_gammaReal {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) (k : ℕ) :
    phi43AlphaShift Λ K X P a k =
      if k ∈ phi43Rule then
        Finsupp.single 4 a k +
          gammaReal 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 3 k
      else 0 := by
  split_ifs with h
  · rw [mem_phi43Rule] at h
    rcases h with rfl | rfl
    · simp [gammaReal_phi43_two]
    · simp [gammaReal_phi43_four]
  · rw [mem_phi43Rule] at h
    push Not at h
    rw [phi43AlphaShift_def, Finsupp.add_apply]
    simp [h.1.symm, h.2.symm]

/-- Explicit counterterm polynomials `\gamma_4(T)`, `\gamma_2(T)`, and `\gamma_0(T)` for
`\Phi^4_3`. -/
theorem gammaPoly_phi43_four (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (a : ℝ) :
    gammaPoly 3 (-1) phi43Rule χ (Finsupp.single 4 a) 3 4 = 0 := by
  ext n
  rw [gammaPoly_def, PowerSeries.coeff_trunc, Polynomial.coeff_zero]
  split_ifs with hn
  · rw [coeff_gammaSeries, gammaCoeffAt_phi43_four]
  · rfl

/-- Explicit quadratic counterterm polynomial `\gamma_2(T) = (8 a^2 \Pi_\mathbf{M}(z_3^2)) T^2`.
-/
theorem gammaPoly_phi43_two {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    gammaPoly 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 3 2 =
      Polynomial.C (8 * a ^ 2 * piM Λ K X P phi43Z3Sq) * Polynomial.X ^ 2 := by
  ext n
  rw [gammaPoly_def, PowerSeries.coeff_trunc, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < 4
  · simp only [hn, ↓reduceIte, coeff_gammaSeries, gammaCoeffAt_phi43_two]
  · simp only [hn, ↓reduceIte]
    have h2 : n ≠ 2 := by omega
    simp [h2]

/-- Explicit vacuum counterterm polynomial
`\gamma_0(T) = \frac{a^2}{2}\Pi_\mathbf{M}(z_4^2) T^2 -
\frac{a^3}{6}\Pi_\mathbf{M}(z_4^3) T^3`. -/
theorem gammaPoly_phi43_zero {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    gammaPoly 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 3 0 =
      Polynomial.C ((a ^ 2 / 2) * piM Λ K X P (phi43Z4Pow 2 (by omega))) * Polynomial.X ^ 2 -
        Polynomial.C ((a ^ 3 / 6) * piM Λ K X P (phi43Z4Pow 3 (by omega))) * Polynomial.X ^ 3 := by
  ext n
  rw [gammaPoly_def, PowerSeries.coeff_trunc, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, coeff_gammaSeries,
    gammaCoeffAt_phi43_zero]
  by_cases hn : n < 4
  · simp only [hn, ↓reduceIte]
    by_cases h2 : n = 2
    · subst h2; simp
    · by_cases h3 : n = 3
      · subst h3; simp
      · simp [h2, h3]
  · simp only [hn, ↓reduceIte]
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    simp [h2, h3]

/-- Degree-`2` term of the renormalised cumulant expansion in `MultiIndexForestAlg` (`L3144–3146`).
-/
theorem phi43_renormMHat_term_two {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    ((-a) ^ 2 / ((2 : ℕ).factorial : ℝ)) •
        renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow 2 (by omega))) =
      (a ^ 2 / 2) • MvPolynomial.X (phi43Z4Pow 2 (by omega)) -
        ((a ^ 2 / 2) * piM Λ K X P (phi43Z4Pow 2 (by omega))) • (1 : MultiIndexForestAlg) := by
  rw [renormMHat_phi43_z4Pow2, smul_sub, smul_smul, neg_pow_two]
  norm_num [Nat.factorial]

/-- Degree-`3` term of the renormalised cumulant expansion in `MultiIndexForestAlg` (`L3145–3147`).
-/
theorem phi43_renormMHat_term_three {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) :
    ((-a) ^ 3 / ((3 : ℕ).factorial : ℝ)) •
        renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow 3 (by omega))) =
      -(a ^ 3 / 6) • MvPolynomial.X (phi43Z4Pow 3 (by omega)) +
        ((a ^ 3 / 6) * piM Λ K X P (phi43Z4Pow 3 (by omega))) • (1 : MultiIndexForestAlg) := by
  rw [renormMHat_phi43_z4Pow3, smul_sub, smul_smul, sub_eq_add_neg]
  norm_num [Nat.factorial]
  congr 1
  · rw [← neg_smul]; congr 1; ring
  · rw [← neg_smul]; congr 1; ring

/-- Re-indexed form (`p = n - m`, `q = n - 2m`) of the degree-`n` renormalised cumulant term
`((-a)^n / n!) • \hat{M}_\mathbf{M}(z_4^n)` in `MultiIndexForestAlg` for `n \ge 4` (`L3149–3161`).
-/
theorem phi43_renormMHat_term_of_four_le {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ((-a) ^ n / (n.factorial : ℝ)) •
        renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow n (by omega))) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((1 / ((n - m).factorial : ℝ)) * (((n - m).choose (n - 2 * m) : ℕ) : ℝ) *
          (-(8 * a ^ 2 * piM Λ K X P phi43Z3Sq)) ^ m * (-a) ^ (n - 2 * m)) •
          MvPolynomial.X (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)) := by
  rw [renormMHat_phi43_z4Pow_of_four_le Λ K X P hn, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : 2 * m ≤ n := by have := Finset.mem_range.mp hm; omega
  rw [smul_smul]
  congr 1
  have hchoose : (((n - m).choose (n - 2 * m) : ℕ) : ℝ) * (((n - 2 * m).factorial : ℝ) *
      (m.factorial : ℝ)) = ((n - m).factorial : ℝ) := by
    have hnat := Nat.add_choose_mul_factorial_mul_factorial (n - 2 * m) m
    rw [show n - 2 * m + m = n - m by omega,
      ← Nat.choose_symm (by omega : m ≤ n - m), show n - m - m = n - 2 * m by omega,
      mul_assoc] at hnat
    exact_mod_cast hnat
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hq_ne : ((n - 2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_a : (-a) ^ n = (a ^ 2) ^ m * (-a) ^ (n - 2 * m) := by
    calc (-a) ^ n = (-a) ^ (2 * m + (n - 2 * m)) := by congr 1; omega
      _ = (a ^ 2) ^ m * (-a) ^ (n - 2 * m) := by rw [pow_add, pow_mul, neg_sq]
  have hpow_b : (-(8 * a ^ 2 * piM Λ K X P phi43Z3Sq)) ^ m =
      (-8 : ℝ) ^ m * (a ^ 2) ^ m * (piM Λ K X P phi43Z3Sq) ^ m := by
    rw [show -(8 * a ^ 2 * piM Λ K X P phi43Z3Sq) =
      (-8 : ℝ) * a ^ 2 * piM Λ K X P phi43Z3Sq by ring, mul_pow, mul_pow]
  rw [hpow_a, hpow_b]
  field_simp [hn_ne, hm_ne, hq_ne, hp_ne]
  rw [← hchoose]
  ring

private theorem upsilonM_single_four_eq_zero_of_ne {a : ℝ} {n : ℕ} {β : MultiIndex}
    (hβ : β ∈ multiIndexOfSizeWithRule phi43Rule n) (hne : β ≠ phi43Z4Pow n (by
      have := (mem_multiIndexOfSizeWithRule.mp hβ).1
      have := β.two_le_multiNorm
      omega)) :
    upsilonM (Finsupp.single 4 a) β = 0 := by
  obtain ⟨hnorm, hsub⟩ := mem_multiIndexOfSizeWithRule.mp hβ
  rw [upsilonM_def]
  exact upsilonRaw_single_four_of_mem_rule (mem_rawMultiIndexOfSizeWithRule.mpr ⟨hnorm, hsub⟩)
    fun hEq ↦ hne (Subtype.ext (hEq.trans (phi43Z4Pow_val n _).symm))

/-- Exact degree-`n` coefficient of `renormCumulantSeriesM` for `\Phi^4_3` (`L3144`). -/
theorem phi43_coeff_renormCumulantSeriesM_lt {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) {n : ℕ} (hn : n < 2) :
    PowerSeries.coeff n (renormCumulantSeriesM 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a)) =
      0 := by
  rw [coeff_renormCumulantSeriesM]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have := (mem_multiIndexOfSizeWithRule.mp hβ).1
  have := β.two_le_multiNorm
  omega

/-- For every `n \ge 2`, the `n`-th coefficient of `renormCumulantSeriesM` for `\Phi^4_3` equals
`((-a)^n / n!) \Pi_\mathbf{M}(\hat{M}_\mathbf{M}(z_4^n))` (`L3144`). -/
theorem phi43_coeff_renormCumulantSeriesM {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω) (a : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (renormCumulantSeriesM 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a)) =
      ((-a) ^ n / (n.factorial : ℝ)) *
        piMAlg Λ K X P (renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow n hn))) := by
  rw [coeff_renormCumulantSeriesM]
  have hmem : phi43Z4Pow n hn ∈ multiIndexOfSizeWithRule phi43Rule n := by
    rw [mem_multiIndexOfSizeWithRule]
    refine ⟨by simp, fun k hk ↦ ?_⟩
    rw [phi43Z4Pow_val, Finsupp.support_single 4 (by omega), Finset.mem_singleton] at hk
    subst hk
    exact mem_phi43Rule.mpr (Or.inr rfl)
  rw [Finset.sum_eq_single (phi43Z4Pow n hn)
    (fun β hβ hne ↦ by rw [upsilonM_single_four_eq_zero_of_ne hβ hne, zero_div, zero_mul])
    (fun hnot ↦ absurd hmem hnot)]
  have hβR : IsRuleMultiIndex (phi43Rule : Set ℕ) (phi43Z4Pow n hn).1 := by
    rw [phi43Z4Pow_val]
    exact (isRuleMultiIndex_single_iff _ _ _).mpr (Or.inr (mem_phi43Rule.mpr (Or.inr rfl)))
  rw [renormMHatRule_eq_renormMHat_of_closed Λ K X P phi43_rule_closed hβR,
    upsilonM_def, phi43Z4Pow_val, upsilonRaw_single_four_self, hatSymmFactorM_def, phi43Z4Pow_val,
    rawHatSymmFactorM_single]

/-- Instantiation of `prop_exponential_diagram` for `\Phi^4_3`: the BPHZ Feynman-diagram cumulant
series equals `renormCumulantSeriesM` at every order `n : ℕ`. -/
theorem phi43_prop_exponential_diagram {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bphzCumulantSeriesF 3 (-1) Λ K hG.kernel_symm (Finsupp.single 4 a)) =
      PowerSeries.coeff n
        (renormCumulantSeriesM 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a)) :=
  prop_exponential_diagram 3 (-1) phi43Rule Λ K X P
    (Finsupp.support_single_subset.trans (by simp [phi43Rule_def])) phi43_rule_closed n

/-- Exact shifted cumulant coefficient at vertex order `m \ge 2` matching `L3156–3161` over
populated multi-indices `(m_2, m_4)` with `m_2 + m_4 = m`. -/
theorem phi43_coeff_logOf_shifted_eq {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (a : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    PowerSeries.coeff m
        (PowerSeries.logOf (diagramMomentSeries Λ K X P (phi43AlphaShift Λ K X P a))) =
      ∑ θ ∈ multiIndexOfSizeWithRule phi43Rule m,
        ((1 / (m.factorial : ℝ)) * ((m.choose (θ.1 4) : ℕ) : ℝ) *
          (-(8 * a ^ 2 * piM Λ K X P phi43Z3Sq)) ^ (θ.1 2) * (-a) ^ (θ.1 4)) *
          piM Λ K X P θ := by
  rw [coeff_logOf_diagramMomentSeries_multi Λ K X P (phi43AlphaShift_zero Λ K X P a) (by omega)]
  have hsub : multiIndexOfSizeWithRule (phi43AlphaShift Λ K X P a).support m ⊆
      multiIndexOfSizeWithRule phi43Rule m := fun θ hθ ↦
    mem_multiIndexOfSizeWithRule.mpr
      ⟨(mem_multiIndexOfSizeWithRule.mp hθ).1,
        (mem_multiIndexOfSizeWithRule.mp hθ).2.trans (phi43AlphaShift_support Λ K X P a)⟩
  rw [Finset.sum_subset hsub fun θ hθ hnot ↦ by
    obtain ⟨k, hkθ, hkα⟩ := Finset.not_subset.mp fun hsub' ↦
      hnot (mem_multiIndexOfSizeWithRule.mpr ⟨(mem_multiIndexOfSizeWithRule.mp hθ).1, hsub'⟩)
    have hu0 : upsilonM (phi43AlphaShift Λ K X P a) θ = 0 := by
      rw [upsilonM_def, upsilonRaw_def]
      exact Finset.prod_eq_zero hkθ
        (by simp [Finsupp.notMem_support_iff.mp hkα, Finsupp.mem_support_iff.mp hkθ])
    rw [hu0, zero_div, zero_mul]]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  obtain ⟨hm_norm, hθ_sub⟩ := mem_multiIndexOfSizeWithRule.mp hθ
  have hsum24 : θ.1 2 + θ.1 4 = m := by
    have hnorm' : multiNorm θ.1 = θ.1 2 + θ.1 4 := by
      rw [multiNorm_def, Finsupp.sum,
        Finset.sum_subset hθ_sub fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk,
        phi43Rule_def, Finset.sum_pair (by decide : (2 : ℕ) ≠ 4)]
    exact hnorm'.symm.trans hm_norm
  have hu : upsilonM (phi43AlphaShift Λ K X P a) θ =
      (-(8 * a ^ 2 * piM Λ K X P phi43Z3Sq)) ^ (θ.1 2) * (-a) ^ (θ.1 4) := by
    rw [upsilonM_def, upsilonRaw_def,
      Finset.prod_subset hθ_sub fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, pow_zero],
      phi43Rule_def, Finset.prod_pair (by decide : (2 : ℕ) ≠ 4),
      phi43AlphaShift_two, phi43AlphaShift_four]
  have hS : (hatSymmFactorM θ : ℝ) = ((θ.1 2).factorial : ℝ) * ((θ.1 4).factorial : ℝ) := by
    rw [hatSymmFactorM_def, rawHatSymmFactorM_def, Nat.cast_prod,
      Finset.prod_subset hθ_sub fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, Nat.factorial_zero, Nat.cast_one],
      phi43Rule_def, Finset.prod_pair (by decide : (2 : ℕ) ≠ 4)]
  have hchoose : ((m.choose (θ.1 4) : ℕ) : ℝ) * (((θ.1 4).factorial : ℝ) *
      ((θ.1 2).factorial : ℝ)) = (m.factorial : ℝ) := by
    have hnat := Nat.add_choose_mul_factorial_mul_factorial (θ.1 4) (θ.1 2)
    rw [show θ.1 4 + θ.1 2 = m by omega, ← Nat.choose_symm (by omega : θ.1 2 ≤ m),
      show m - θ.1 2 = θ.1 4 by omega, mul_assoc] at hnat
    exact_mod_cast hnat
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2_ne : ((θ.1 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4_ne : ((θ.1 4).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hu, hS]
  congr 1
  field_simp [hm_ne, h2_ne, h4_ne]
  rw [← hchoose]
  ring

/-- Instantiation of `prop_exponential_subcritical_coeff` for `\Phi^4_3` at vertex order `m : ℕ`.
-/
theorem phi43_prop_exponential_subcritical_coeff {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (a : ℝ) (m : ℕ) :
    shiftedCumulantTerm 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a) m =
      (shiftedCumulantPoly 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a) 3 m : PowerSeries ℝ) ∧
    (shiftedCumulantPoly 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a) 3 m).eval 1 =
      PowerSeries.coeff m
        (PowerSeries.logOf (diagramMomentSeries Λ K X P (phi43AlphaShift Λ K X P a))) :=
  prop_exponential_subcritical_coeff 3 (-1) phi43Rule zero_notMem_phi43Rule Λ K X P
    (fun k _ _ hn ↦ gammaCoeffAt_phi43_eq_zero_of_gt_three _ _ k hn)
    (phi43AlphaShift_eq_add_gammaReal Λ K X P a) m

/-- Instantiation of `prop_exponential_subcritical_trunc` for `\Phi^4_3`: evaluating the shifted
multi-index cumulants up to vertex order `M_cut` at `T = 1` recovers the truncated cumulant
expansion of the renormalised measure with couplings `a z_4 + 8 a^2 \Pi_\mathbf{M}(z_3^2) z_2`
(`L3165`). -/
theorem phi43_prop_exponential_subcritical_trunc {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (a : ℝ) (M_cut : ℕ) :
    (∑ m ∈ Finset.range (M_cut + 1),
        shiftedCumulantPoly 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a) 3 m).eval 1 =
      ((PowerSeries.logOf
        (diagramMomentSeries Λ K X P (phi43AlphaShift Λ K X P a))).trunc (M_cut + 1)).eval 1 :=
  prop_exponential_subcritical_trunc 3 (-1) phi43Rule zero_notMem_phi43Rule Λ K X P
    (fun k _ _ hn ↦ gammaCoeffAt_phi43_eq_zero_of_gt_three _ _ k hn)
    (phi43AlphaShift_eq_add_gammaReal Λ K X P a) M_cut

/-- Degree-`n` renormalised-measure decomposition for `\Phi^4_3`: the BPHZ Feynman-diagram
cumulant coefficient equals the explicit vacuum counterterm contribution `-\gamma_{0,n}` plus the
`T^n`-coefficient of the polynomial shifted cumulants. -/
theorem phi43_prop_exponential_diagram_coeff_subcritical {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bphzCumulantSeriesF 3 (-1) Λ K hG.kernel_symm (Finsupp.single 4 a)) =
      -(if n = 2 then (a ^ 2 / 2) * piM Λ K X P (phi43Z4Pow 2 (by omega))
        else if n = 3 then -(a ^ 3 / 6) * piM Λ K X P (phi43Z4Pow 3 (by omega))
        else 0) +
        ∑ m ∈ Finset.Icc 2 n,
          (shiftedCumulantPoly 3 (-1) phi43Rule Λ K X P
            (Finsupp.single 4 a) 3 m).coeff n := by
  rw [phi43_prop_exponential_diagram Λ K X P a n, prop_exponential_multi, coeff_gammaSeries,
    gammaCoeffAt_phi43_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(phi43_prop_exponential_subcritical_coeff Λ K X P a m).1, Polynomial.coeff_coe]

/-- Renormalised partition-function exponent identity matching `renormalisation_measure2`
(`L3165`): adding the vacuum counterterm `-\gamma_0` to the truncated shifted cumulant sum yields
`-\frac{a^2}{2}\Pi_\mathbf{M}(z_4^2) + \frac{a^3}{6}\Pi_\mathbf{M}(z_4^3)` plus the cumulant
expansion at coupling `a z_4 + 8 a^2 \Pi_\mathbf{M}(z_3^2) z_2`. -/
theorem phi43_renorm_measure_shift_trunc {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (a : ℝ) (M_cut : ℕ) :
    -gammaReal 3 (-1) phi43Rule (bphzCharacterM Λ K X P 3 (-1)) (Finsupp.single 4 a) 3 0 +
        (∑ m ∈ Finset.range (M_cut + 1),
          shiftedCumulantPoly 3 (-1) phi43Rule Λ K X P (Finsupp.single 4 a) 3 m).eval 1 =
      (-(a ^ 2 / 2) * piM Λ K X P (phi43Z4Pow 2 (by omega)) +
          (a ^ 3 / 6) * piM Λ K X P (phi43Z4Pow 3 (by omega))) +
        ((PowerSeries.logOf
          (diagramMomentSeries Λ K X P (phi43AlphaShift Λ K X P a))).trunc (M_cut + 1)).eval 1 := by
  rw [gammaReal_phi43_zero, phi43_prop_exponential_subcritical_trunc]
  ring

/-! ### 6. Genuine 3D Gaussian Field Non-Vacuity Witness -/

/-- Three-dimensional unit cube `\Lambda = [0, 1]^3 \subset \mathbb{R}^3`. -/
def unitCube3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  { x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 }

/-- Unfolding lemma for `unitCube3D`. -/
theorem unitCube3D_def :
    unitCube3D = { x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 } := by rfl

/-- Measurability of `unitCube3D`. -/
theorem measurableSet_unitCube3D : MeasurableSet unitCube3D := by
  have hEq : unitCube3D =
      ⋂ i : Fin 3, (EuclideanSpace.proj i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp [unitCube3D]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- `unitCube3D` has Lebesgue measure `1`. -/
theorem volume_unitCube3D : volume unitCube3D = 1 := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hpre : e ⁻¹' (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) = unitCube3D := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, unitCube3D,
      Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi, Real.volume_Icc]
  norm_num

/-- Zero belongs to `unitCube3D`. -/
theorem zero_mem_unitCube3D : (0 : EuclideanSpace ℝ (Fin 3)) ∈ unitCube3D := by
  intro i; simp

end

private theorem isFiniteMeasure_unitCube3D_pi (m : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin m → EuclideanSpace ℝ (Fin 3))).restrict
      (Set.pi Set.univ fun _ : Fin m ↦ unitCube3D)) :=
  ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
      simp [volume_unitCube3D]⟩

private theorem integrable_exp_abs_gaussianReal_3D :
    Integrable (fun ω : ℝ ↦ Real.exp (|ω| / 2)) (gaussianReal 0 1) := by
  have h1 : Integrable (fun ω : ℝ ↦ Real.exp (ω / 2)) (gaussianReal 0 1) := by
    simpa [div_eq_inv_mul] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (2⁻¹ : ℝ)
  have h2 : Integrable (fun ω : ℝ ↦ Real.exp (-(ω / 2))) (gaussianReal 0 1) := by
    simpa [neg_div, div_eq_inv_mul] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-(2⁻¹ : ℝ))
  refine (h1.add h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
  rcases le_total 0 ω with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_nonneg (-(ω / 2))]
  · rw [abs_of_nonpos h, neg_div]; linarith [Real.exp_nonneg (ω / 2)]

private theorem integrable_prod_poly_of_exp_bound_3D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ} {v : ℝ} (k : Fin m → ℕ)
    {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hg_int : Integrable (fun ω ↦ Real.exp (g ω / 2)) P)
    (hX_le : ∀ x ω, |X x ω| ≤ g ω)
    (hmeas : Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin 3)) × Ω ↦
      ∏ i : Fin m, (scaledHermite (k i) v).eval (X (p.1 i) p.2)) :
    Integrable (fun p : (Fin m → EuclideanSpace ℝ (Fin 3)) × Ω ↦
        ∏ i : Fin m, (scaledHermite (k i) v).eval (X (p.1 i) p.2))
      ((volume.restrict (Set.pi Set.univ fun _ : Fin m ↦ unitCube3D)).prod P) := by
  have : IsFiniteMeasure ((volume : Measure (Fin m → EuclideanSpace ℝ (Fin 3))).restrict
      (Set.pi Set.univ fun _ : Fin m ↦ unitCube3D)) := isFiniteMeasure_unitCube3D_pi m
  let C0 : ℝ := ∏ i : Fin m, ∑ j ∈ Finset.range ((scaledHermite (k i) v).natDegree + 1),
    |(scaledHermite (k i) v).coeff j|
  let N : ℕ := ∑ i : Fin m, (scaledHermite (k i) v).natDegree
  let C : ℝ := C0 * (2 ^ N * (N.factorial : ℝ) * Real.exp (1 / 2))
  refine (((integrable_const (1 : ℝ)).mul_prod hg_int).const_mul C).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, ω⟩ ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, one_mul]
  have hC0 : 0 ≤ C0 := Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpt : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      |(scaledHermite (k i) v).eval (X (x i) ω)| ≤
        (∑ j ∈ Finset.range ((scaledHermite (k i) v).natDegree + 1),
          |(scaledHermite (k i) v).coeff j|) * (1 + g ω) ^ (scaledHermite (k i) v).natDegree :=
    fun i _ ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (abs_nonneg _) (by linarith [hX_le (x i) ω]) j).trans
          (pow_le_pow_right₀ (by linarith [hg0 ω]) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
        (abs_nonneg _)
  have hstep1 : (∏ i : Fin m, |(scaledHermite (k i) v).eval (X (x i) ω)|) ≤ C0 * (1 + g ω) ^ N :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hpt).trans_eq <| by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp : (1 + g ω) ^ N ≤ (2 ^ N * (N.factorial : ℝ) * Real.exp (1 / 2)) *
      Real.exp (g ω / 2) := by
    have h := Real.pow_div_factorial_le_exp ((1 + g ω) / 2) (by linarith [hg0 ω]) N
    rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at h
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    have hmul := mul_le_mul_of_nonneg_left h h2.le
    rw [show (2 : ℝ) ^ N * ((1 + g ω) ^ N / 2 ^ N) = (1 + g ω) ^ N by field_simp [h2.ne'],
      add_div, Real.exp_add] at hmul
    linarith
  simpa [C, mul_assoc] using hstep1.trans (mul_le_mul_of_nonneg_left hexp hC0)

public section

/-- Non-vacuous constant centered Gaussian field on `[0, 1]^3 \subset \mathbb{R}^3`:
`X(x, \omega) = \omega` under `gaussianReal 0 1`, with constant covariance kernel `K(z) = 1`. -/
theorem isCenteredGaussianField_const3D :
    IsCenteredGaussianField unitCube3D (fun _ ↦ (1 : ℝ))
      (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) := by
  have hgram : ∀ {m : ℕ}, (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)).PosSemidef := fun {m} ↦ by
    let A : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
    have hEq : (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) = Aᴴ * A := by
      ext i j; simp [A, Matrix.mul_apply]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self A
  refine
    { isProbabilityMeasure := inferInstance
      measurableSet_domain := measurableSet_unitCube3D
      volume_ne_top := by rw [volume_unitCube3D]; exact ENNReal.one_ne_top
      kernel_symm := fun _ ↦ rfl
      measurable_kernel := measurable_const
      cov_posSemidef := fun _ _ ↦ hgram
      hasLaw_fin := fun {m} _ _ ↦ by
        let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
        let f : ℝ → EuclideanSpace ℝ (Fin m) := fun ω ↦ WithLp.toLp 2 fun _ ↦ ω
        have hf_meas : Measurable f := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
          (Measurable.of_eval fun _ ↦ measurable_id)
        refine ⟨hf_meas.aemeasurable, ?_⟩
        apply Measure.ext_of_charFun; ext t
        rw [charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop),
          charFun_multivariateGaussian hgram]
        have hinner : ∀ ω : ℝ, ⟪f ω, t⟫ = (∑ i : Fin m, t i) * ω := fun ω ↦ by
          rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, f, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hinner]
        have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (∑ i : Fin m, t i)
        rw [charFun_apply_real] at hcf
        have hquad : (∑ i : Fin m, t i) ^ 2 = dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t) := by
          simp only [sq, dotProduct, Matrix.mulVec, S, Matrix.of_apply, one_mul, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have hquadC : ((∑ i : Fin m, t i : ℝ) : ℂ) ^ 2 =
            ↑(dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t)) := by exact_mod_cast hquad
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
        change (∫ x : ℝ, Complex.exp (↑((∑ i : Fin m, t i) * x) * Complex.I) ∂gaussianReal 0 1) =
          Complex.exp (-(↑(dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t)) / 2))
        rw [← hquadC]; simpa [mul_comm, mul_assoc] using hcf
      integrable_prod_scaledHermite := fun {m} k ↦
        integrable_prod_poly_of_exp_bound_3D k (g := fun ω : ℝ ↦ |ω|) abs_nonneg
          integrable_exp_abs_gaussianReal_3D (fun _ _ ↦ le_rfl)
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (scaledHermite (k i) 1).continuous.measurable.comp measurable_snd)
      integrable_concreteIntegrand := fun G ↦ by
        have : IsFiniteMeasure ((volume : Measure (Fin G.nv → EuclideanSpace ℝ (Fin 3))).restrict
            (Set.pi Set.univ fun _ : Fin G.nv ↦ unitCube3D)) :=
          isFiniteMeasure_unitCube3D_pi G.nv
        exact Integrable.of_bound
          (measurable_concreteIntegrand measurable_const G).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ ↦ by simp [concreteIntegrand_def, edgeWeight_def]) }

end

private theorem multiIndexForestDecomps_eq_empty_of_norm_le_three {β : MultiIndex}
    (hle : multiNorm β.1 ≤ 3) : multiIndexForestDecomps β = ∅ := by
  ext M
  simp only [Finset.notMem_empty, iff_false]
  intro hM
  obtain ⟨htot, hne⟩ := mem_multiIndexForestDecomps.mp hM
  by_cases h0 : M = 0
  · rw [h0, forestTotalMultiIndexM_zero] at htot
    exact MultiIndex.ne_zero β htot.symm
  · obtain ⟨γ, hγ⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hnorm : forestMultiNorm M ≤ 3 := by
      rw [← multiNorm_forestTotalMultiIndexM, htot]
      exact hle
    have hγ_ge : 2 ≤ multiNorm γ.1 := MultiIndex.two_le_multiNorm γ
    have hMγ_pos : 1 ≤ M γ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hγ)
    by_cases hex : ∃ δ ∈ M.support, δ ≠ γ
    · obtain ⟨δ, hδ, hδne⟩ := hex
      have hδ_ge : 2 ≤ multiNorm δ.1 := MultiIndex.two_le_multiNorm δ
      have hMδ_pos : 1 ≤ M δ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hδ)
      have hsum : M γ * multiNorm γ.1 + M δ * multiNorm δ.1 ≤ forestMultiNorm M := by
        rw [forestMultiNorm_def, Finsupp.sum,
          ← Finset.sum_pair (f := fun x ↦ M x * multiNorm x.1) hδne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ M x * multiNorm x.1)
          (Finset.insert_subset hγ (Finset.singleton_subset_iff.mpr hδ))
          (fun _ _ _ ↦ Nat.zero_le _)
      nlinarith
    · push Not at hex
      by_cases hMγ2 : 2 ≤ M γ
      · have hle_sum : M γ * multiNorm γ.1 ≤ forestMultiNorm M := by
          rw [forestMultiNorm_def, Finsupp.sum]
          exact Finset.single_le_sum (f := fun x ↦ M x * multiNorm x.1)
            (fun _ _ ↦ Nat.zero_le _) hγ
        nlinarith
      · have hMγ1 : M γ = 1 := by omega
        have hMsingle : M = Finsupp.single γ 1 := Finsupp.ext fun δ ↦ by
          by_cases hδ : δ = γ
          · subst hδ; simp [hMγ1]
          · simp only [Finsupp.single_apply, Ne.symm hδ, ↓reduceIte]
            by_contra hne0
            exact hδ (hex δ (Finsupp.mem_support_iff.mpr hne0))
        rw [hMsingle, forestTotalMultiIndexM_single, one_smul] at htot
        exact hne (hMsingle.trans (by rw [Subtype.ext htot]))

private theorem const3D_integral_exp_single (k c : ℕ) (hc : c ≠ 0) (β : MultiIndex)
    (hβ : β.1 = Finsupp.single k c) :
    (∫ ω : ℝ, (∏ j ∈ β.1.support,
        (∫ _x in unitCube3D, (scaledHermite j 1).eval ω) ^ (β.1 j))
      ∂(gaussianReal 0 1)) =
      ∫ ω : ℝ, ((scaledHermite k 1).eval ω) ^ c ∂(gaussianReal 0 1) :=
  integral_congr_ae <| Filter.Eventually.of_forall fun _ ↦ by
    dsimp only
    rw [hβ, Finsupp.support_single k hc, Finset.prod_singleton, Finsupp.single_eq_same]
    simp [Measure.real, volume_unitCube3D]

private theorem integral_scaledHermite_sq_gaussianReal (k : ℕ) :
    ∫ ω : ℝ, ((scaledHermite k 1).eval ω) ^ 2 ∂(gaussianReal 0 1) = (k.factorial : ℝ) := by
  have hlaw : HasLaw (fun ω : ℝ ↦ WithLp.toLp 2 ![ω, ω])
      (multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))) (gaussianReal 0 1) := by
    convert isCenteredGaussianField_const3D.hasLaw_fin
      (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      (fun _ ↦ zero_mem_unitCube3D) using 2
    exact PiLp.ext fun i ↦ by fin_cases i <;> rfl
  have hpsd := isCenteredGaussianField_const3D.cov_posSemidef
    (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 3))) (fun _ ↦ zero_mem_unitCube3D)
  simpa [sq] using lemma_expectation hlaw hpsd k k

private theorem integral_scaledHermite_four_cube_gaussianReal :
    ∫ ω : ℝ, ((scaledHermite 4 1).eval ω) ^ 3 ∂(gaussianReal 0 1) = 1728 := by
  have hlaw1 := isCenteredGaussianField_const3D.hasLaw_fin
    (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 3))) (fun _ ↦ zero_mem_unitCube3D)
  have hpsd1 := isCenteredGaussianField_const3D.cov_posSemidef
    (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 3))) (fun _ ↦ zero_mem_unitCube3D)
  have hmom : ∀ n : ℕ,
      (∫ ω : ℝ, ω ^ (2 * n) ∂(gaussianReal 0 1)) = (Nat.doubleFactorial (2 * n - 1) : ℝ) :=
    fun n ↦ by
      have h := integral_prod_of_hasLaw_multivariateGaussian_zero hlaw1 hpsd1
        (Finset.univ : Finset (Fin (2 * n))) (fun _ ↦ 0)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      rw [h]
      have hcov : ∫ ω : ℝ, ω * ω ∂(gaussianReal 0 1) = 1 := by
        simpa using integral_mul_of_hasLaw_multivariateGaussian_zero hlaw1 hpsd1 0 0
      have hpair : ∀ Q ∈ Finset.univ.filter
          (fun Q : Finpartition (Finset.univ : Finset (Fin (2 * n))) ↦ Q.IsPairing),
          (∏ B ∈ Q.parts,
            pairBlockWeight (fun _ _ ↦ ∫ ω : ℝ, ω * ω ∂(gaussianReal 0 1)) B) = 1 :=
        fun Q hQ ↦ Finset.prod_eq_one fun B hB ↦ by
          obtain ⟨_, _, hab, rfl⟩ := Finset.card_eq_two.mp
            (Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hQ).2 B hB)
          rw [pairBlockWeight_pair hab rfl, hcov]
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finpartition.card_filter_isPairing_fin (2 * n)]
      simp [even_two_mul n]
  have hint : ∀ r : ℕ, Integrable (fun ω : ℝ ↦ ω ^ r) (gaussianReal 0 1) := fun r ↦ by
    simpa using integrable_prod_of_hasLaw_multivariateGaussian_zero hlaw1
      (Finset.univ : Finset (Fin r)) (fun _ ↦ 0)
  have h12 : Integrable (fun ω : ℝ ↦ ω ^ 12 - 18 * ω ^ 10) (gaussianReal 0 1) :=
    (hint 12).sub ((hint 10).const_mul 18)
  have h10 : Integrable (fun ω : ℝ ↦ ω ^ 12 - 18 * ω ^ 10 + 117 * ω ^ 8) (gaussianReal 0 1) :=
    h12.add ((hint 8).const_mul 117)
  have h8 : Integrable (fun ω : ℝ ↦ ω ^ 12 - 18 * ω ^ 10 + 117 * ω ^ 8 - 324 * ω ^ 6)
      (gaussianReal 0 1) := h10.sub ((hint 6).const_mul 324)
  have h6 : Integrable
      (fun ω : ℝ ↦ ω ^ 12 - 18 * ω ^ 10 + 117 * ω ^ 8 - 324 * ω ^ 6 + 351 * ω ^ 4)
      (gaussianReal 0 1) := h8.add ((hint 4).const_mul 351)
  have h4 : Integrable (fun ω : ℝ ↦
      ω ^ 12 - 18 * ω ^ 10 + 117 * ω ^ 8 - 324 * ω ^ 6 + 351 * ω ^ 4 - 162 * ω ^ 2)
      (gaussianReal 0 1) := h6.sub ((hint 2).const_mul 162)
  have hexp : (fun ω : ℝ ↦ ((scaledHermite 4 1).eval ω) ^ 3) = fun ω : ℝ ↦
      ((((((ω ^ 12 - 18 * ω ^ 10) + 117 * ω ^ 8) - 324 * ω ^ 6) + 351 * ω ^ 4) -
        162 * ω ^ 2) + 27) := by
    ext ω
    rw [scaledHermite_four]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hexp, integral_add h4 (integrable_const 27), integral_sub h6 ((hint 2).const_mul 162),
    integral_add h8 ((hint 4).const_mul 351), integral_sub h10 ((hint 6).const_mul 324),
    integral_add h12 ((hint 8).const_mul 117), integral_sub (hint 12) ((hint 10).const_mul 18),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, hmom 6, hmom 5, hmom 4, hmom 3, hmom 2, hmom 1]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  norm_num [Nat.doubleFactorial]

public section

/-- Evaluation of `\Pi_\mathbf{M}(z_3^2) = 6` on the 3D constant Gaussian field over `[0, 1]^3`.
-/
theorem piM_const3D_phi43Z3Sq :
    piM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) phi43Z3Sq = 6 := by
  rw [piM_eq, multiIndexForestDecomps_eq_empty_of_norm_le_three (by simp), Finset.sum_empty,
    sub_zero, const3D_integral_exp_single 3 2 (by omega) phi43Z3Sq phi43Z3Sq_val,
    integral_scaledHermite_sq_gaussianReal 3]
  norm_num [Nat.factorial]

/-- Evaluation of `\Pi_\mathbf{M}(z_4^2) = 24` on the 3D constant Gaussian field over `[0, 1]^3`.
-/
theorem piM_const3D_phi43Z4Pow2 :
    piM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
        (phi43Z4Pow 2 (by omega)) = 24 := by
  rw [piM_eq, multiIndexForestDecomps_eq_empty_of_norm_le_three (by simp), Finset.sum_empty,
    sub_zero, const3D_integral_exp_single 4 2 (by omega) (phi43Z4Pow 2 (by omega))
      (phi43Z4Pow_val 2 (by omega)),
    integral_scaledHermite_sq_gaussianReal 4]
  norm_num [Nat.factorial]

/-- Evaluation of `\Pi_\mathbf{M}(z_4^3) = 1728` on the 3D constant Gaussian field over
`[0, 1]^3`. -/
theorem piM_const3D_phi43Z4Pow3 :
    piM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
        (phi43Z4Pow 3 (by omega)) = 1728 := by
  rw [piM_eq, multiIndexForestDecomps_eq_empty_of_norm_le_three (by simp), Finset.sum_empty,
    sub_zero, const3D_integral_exp_single 4 3 (by omega) (phi43Z4Pow 3 (by omega))
      (phi43Z4Pow_val 3 (by omega)),
    integral_scaledHermite_four_cube_gaussianReal]

/-- On the 3D constant Gaussian field over `[0, 1]^3`, the mass counterterm equals
`\gamma_2 = 48 a^2`. -/
theorem gammaReal_const3D_phi43_two (a : ℝ) :
    gammaReal 3 (-1) phi43Rule
        (bphzCharacterM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
          (gaussianReal 0 1) 3 (-1))
        (Finsupp.single 4 a) 3 2 = 48 * a ^ 2 := by
  rw [gammaReal_phi43_two, piM_const3D_phi43Z3Sq]
  ring

/-- On the 3D constant Gaussian field over `[0, 1]^3`, the vacuum counterterm equals
`\gamma_0 = 12 a^2 - 288 a^3`. -/
theorem gammaReal_const3D_phi43_zero (a : ℝ) :
    gammaReal 3 (-1) phi43Rule
        (bphzCharacterM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
          (gaussianReal 0 1) 3 (-1))
        (Finsupp.single 4 a) 3 0 = 12 * a ^ 2 - 288 * a ^ 3 := by
  rw [gammaReal_phi43_zero, piM_const3D_phi43Z4Pow2, piM_const3D_phi43Z4Pow3]
  ring

/-- Non-vacuous instantiation of `prop_exponential_diagram` on the 3D constant Gaussian field over
`[0, 1]^3`. -/
theorem phi43_const3D_prop_exponential_diagram (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n
        (bphzCumulantSeriesF 3 (-1) unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
          (Finsupp.single 4 a)) =
      PowerSeries.coeff n
        (renormCumulantSeriesM 3 (-1) phi43Rule unitCube3D (fun _ ↦ (1 : ℝ))
          (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) (Finsupp.single 4 a)) :=
  @phi43_prop_exponential_diagram _ _ unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
    (gaussianReal 0 1) isCenteredGaussianField_const3D a n

/-- Non-vacuous instantiation of `prop_exponential_subcritical_trunc` on the 3D constant Gaussian
field over `[0, 1]^3`, with explicit shifted couplings `a z_4 + 48 a^2 z_2`. -/
theorem phi43_const3D_prop_exponential_subcritical_trunc (a : ℝ) (M_cut : ℕ) :
    (∑ m ∈ Finset.range (M_cut + 1),
        shiftedCumulantPoly 3 (-1) phi43Rule unitCube3D (fun _ ↦ (1 : ℝ))
          (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) (Finsupp.single 4 a) 3 m).eval 1 =
      ((PowerSeries.logOf
        (diagramMomentSeries unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
          (gaussianReal 0 1) (Finsupp.single 4 a + Finsupp.single 2 (48 * a ^ 2)))).trunc
        (M_cut + 1)).eval 1 := by
  have hshift : phi43AlphaShift unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
      (gaussianReal 0 1) a = Finsupp.single 4 a + Finsupp.single 2 (48 * a ^ 2) := by
    rw [phi43AlphaShift_def, piM_const3D_phi43Z3Sq]
    congr 1; congr 1; ring
  rw [← hshift]
  exact @phi43_prop_exponential_subcritical_trunc _ _ unitCube3D (fun _ ↦ (1 : ℝ))
    (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) isCenteredGaussianField_const3D a M_cut

/-! ### 7. Formalization Note 3 Counterexamples for Section 5.2 (`L3149–3161`) -/

/-- **Note 3a (`L3149–3152`)**: for `n \ge 4`, the printed right-hand summand in
`multi_indices_QFT.tex` (`L3149–3152`) omits the prefactor `(-a)^n / n!` present on the left-hand
side (`L3144`), disagreeing with `((-a)^n / n!) • \hat{M}_\mathbf{M}(z_4^n)` whenever
`(-a)^n / n! \ne 1`. -/
theorem phi43_erratum3_prefactor_ne {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin 3))) (K : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → Ω → ℝ) (P : Measure Ω)
    (a : ℝ) {n : ℕ} (hn : 4 ≤ n) (hne : (-a) ^ n / (n.factorial : ℝ) ≠ 1) :
    ((-a) ^ n / (n.factorial : ℝ)) •
        renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow n (by omega))) ≠
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((((-8 : ℝ) ^ m * (n.factorial : ℝ) /
            ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ))) *
          (piM Λ K X P phi43Z3Sq) ^ m)) •
          MvPolynomial.X (phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega)) := by
  rw [← renormMHat_phi43_z4Pow_of_four_le Λ K X P hn]
  intro heq
  let ev : MultiIndexForestAlg →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval fun δ ↦ if δ = phi43Z4Pow n (by omega) then 1 else 0
  have hev := congrArg ev heq
  have hevR : ev (renormMHat 3 (-1) Λ K X P (MvPolynomial.X (phi43Z4Pow n (by omega)))) = 1 := by
    rw [renormMHat_phi43_z4Pow_of_four_le Λ K X P hn, map_sum]
    have hrange : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_eq_zero]
    · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_zero, Nat.sub_zero,
        mul_one, map_smul, smul_eq_mul, ev, MvPolynomial.aeval_X]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul,
        phi43Z2PowZ4Pow_zero_left n (by omega)]
      simp
    · intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hneZ : phi43Z2PowZ4Pow m (n - 2 * m) (by omega) (by omega) ≠ phi43Z4Pow n (by omega) :=
        fun h ↦ by
          have h2 := congrArg (fun δ : MultiIndex ↦ δ.1 2) h
          simp [phi43Z2PowZ4Pow_val, phi43Z4Pow_val] at h2
          omega
      simp only [map_smul, smul_eq_mul, ev, MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h ↦
        absurd h hneZ, mul_zero]
  rw [map_smul, hevR, smul_eq_mul, mul_one] at hev
  exact hne hev

/-- **Note 3a witness on the 3D constant Gaussian field**: at `n = 4` and `a = 1` over
`unitCube3D` with `K \equiv 1` (witnessed by `isCenteredGaussianField_const3D`), `1 / 24 \ne 1`. -/
theorem phi43_const3D_erratum3_prefactor_ne :
    (((-1 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) •
        renormMHat 3 (-1) unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
          (MvPolynomial.X (phi43Z4Pow 4 (by omega)))) ≠
      ∑ m ∈ Finset.range (4 / 2 + 1),
        ((((-8 : ℝ) ^ m * ((4 : ℕ).factorial : ℝ) /
            ((m.factorial : ℝ) * (((4 - 2 * m) : ℕ).factorial : ℝ))) *
          (piM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
            phi43Z3Sq) ^ m)) •
          MvPolynomial.X (phi43Z2PowZ4Pow m (4 - 2 * m) (by omega) (by omega)) :=
  phi43_erratum3_prefactor_ne unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
    (gaussianReal 0 1) 1 (by omega) (by norm_num [Nat.factorial])

/-- **Note 3b binomial repair (`L3156–3161`)**: replacing `(-\alpha)^p` in `L3157` with
`(-\alpha)^q` yields the exact binomial expansion of `(-\beta z_2 - \alpha z_4)^p / p!` in `L3160`
over `MvPolynomial \mathbb{N} \mathbb{R}`. -/
theorem phi43_erratum3_binomial_repaired (a β : ℝ) (p : ℕ) :
    ∑ q ∈ Finset.range (p + 1),
        ((1 / (p.factorial : ℝ)) * ((p.choose q : ℕ) : ℝ) * (-β) ^ (p - q) * (-a) ^ q) •
          (MvPolynomial.X 2 ^ (p - q) * MvPolynomial.X 4 ^ q : MvPolynomial ℕ ℝ) =
      (1 / (p.factorial : ℝ)) • ((-β) • MvPolynomial.X 2 + (-a) • MvPolynomial.X 4) ^ p := by
  rw [add_comm ((-β) • MvPolynomial.X 2), add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]
  ring

/-- **Note 3b (`L3157`)**: the printed summand of `L3156–3157` with `(-a)^p` disagrees with the
binomial term `L3160` in `MvPolynomial \mathbb{N} \mathbb{R}` whenever `\beta \ne 0` and
`(-a)^p \ne 1` (which automatically requires `1 \le p`). -/
theorem phi43_erratum3_exponent_ne (a β : ℝ) {p : ℕ} (hβ : β ≠ 0) (ha : (-a) ^ p ≠ 1) :
    ∑ q ∈ Finset.range (p + 1),
        ((1 / (p.factorial : ℝ)) * ((p.choose q : ℕ) : ℝ) * (-β) ^ (p - q) * (-a) ^ p) •
          (MvPolynomial.X 2 ^ (p - q) * MvPolynomial.X 4 ^ q : MvPolynomial ℕ ℝ) ≠
      (1 / (p.factorial : ℝ)) • ((-β) • MvPolynomial.X 2 + (-a) • MvPolynomial.X 4) ^ p := by
  intro heq
  have hev := congrArg (MvPolynomial.aeval fun k : ℕ ↦ if k = 2 then (1 : ℝ) else 0) heq
  simp only [map_sum, map_smul, map_mul, map_pow, map_add, MvPolynomial.aeval_X,
    smul_eq_mul] at hev
  norm_num at hev
  have hsum : (∑ x ∈ Finset.range (p + 1),
      (p.factorial : ℝ)⁻¹ * (p.choose x : ℝ) * (-β) ^ (p - x) * (-a) ^ p * (0 : ℝ) ^ x) =
      (p.factorial : ℝ)⁻¹ * (-β) ^ p * (-a) ^ p := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro q _ hq0
      rw [zero_pow hq0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ p)) hnot
  rw [hsum] at hev
  have hfac : (p.factorial : ℝ)⁻¹ * (-β) ^ p ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
      (pow_ne_zero p (neg_ne_zero.mpr hβ))
  exact ha (mul_left_cancel₀ hfac (by linarith))

/-- **Note 3b witness in `MultiIndexForestAlg` on the 3D constant Gaussian field**: for
`a = 1`, `\beta = 8 a^2 \Pi_\mathbf{M}(z_3^2) = 48`, at `p = 3, q = 0` (`n = 6, m = 3`,
populated multi-index `z_2^3`), the `L3157` coefficient (`+18432`) disagrees with the `L3160`
coefficient (`-18432`). -/
theorem phi43_const3D_erratum3_exponent_z2Cube_ne :
    let β : ℝ := 8 * (1 : ℝ) ^ 2 *
      piM unitCube3D (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) phi43Z3Sq
    ((1 / ((3 : ℕ).factorial : ℝ)) * (((3 : ℕ).choose 0 : ℕ) : ℝ) * (-β) ^ 3 * (-1 : ℝ) ^ 3) •
        (MvPolynomial.X (phi43Z2PowZ4Pow 3 0 (by omega) (by omega)) : MultiIndexForestAlg) ≠
      ((1 / ((3 : ℕ).factorial : ℝ)) * (((3 : ℕ).choose 0 : ℕ) : ℝ) * (-β) ^ 3 * (-1 : ℝ) ^ 0) •
        (MvPolynomial.X (phi43Z2PowZ4Pow 3 0 (by omega) (by omega)) : MultiIndexForestAlg) := by
  intro β heq
  have hβ : β = 48 := by
    dsimp only [β]
    rw [piM_const3D_phi43Z3Sq]
    norm_num
  have hev := congrArg (MvPolynomial.aeval fun _ : MultiIndex ↦ (1 : ℝ)) heq
  simp only [map_smul, MvPolynomial.aeval_X, smul_eq_mul, mul_one,
    Nat.choose_zero_right, Nat.cast_one, hβ] at hev
  norm_num [Nat.factorial] at hev

end

end Papers.arxiv_2501_08151
