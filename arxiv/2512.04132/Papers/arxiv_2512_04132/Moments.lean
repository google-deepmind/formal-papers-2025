module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04132.Defs
public import Papers.arxiv_2512_04132.BivBinomialDefs
public import Papers.arxiv_2512_04132.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mean, Variance, Covariance, and Recovery for Bivariate Binomials

Formalization of Section 4 (`\label{MeanSec}`, Lemma 4.1 `\label{BivBinMeanLem}`, Theorem 4.2
`\label{BivBinVarCovarThm}`, and Fact 4.3 `\label{RecoverFact}` with Erratum 2) of Bart Jacobs,
*A Fresh Look at Bivariate Binomial Distributions* (`arXiv:2512.04132`), under standard Lean
axioms.

## Main declarations

- `meanPairTwoCoin_eq_marginals`, `validity_bivBinomialPMF_projFin`,
  `validity_bivBinomialPMF_projFin_zero`, `validity_bivBinomialPMF_projFin_one`,
  `meanPairBivBin_eq`: mean vector and coordinate validities of `bivBinomialPMF K γ`.
- `pmfVar_bivBinomialPMF`, `pmfCov_bivBinomialPMF`: `K`-scaling laws for coordinate variances
  and covariances of `bivBinomialPMF K γ` proved via `MultinomialLemElts`.
- `recoverCounterexampleCoin`, `recoverFact_literal_counterexample`,
  `not_forall_recoverFact_literal`, `not_forall_ge_two_recoverFact_literal`,
  `recoverFact_nonvacuous`: concrete counterexamples (`K = 1` and `K = 2`) and universal
  refutations of the source's literal recovery formula for `γ(1, 1)`.
- `recoverTwoCoinWeights`, `recoverTwoCoinWeights_bivBinomialPMF`, `recoverTwoCoin`,
  `recoverTwoCoin_bivBinomialPMF`, `eq_of_bivBinomialPMF_meanPair_eq_of_pmfCov_eq`,
  `bivBinomialPMF_eq_of_meanPair_eq_of_pmfCov_eq`, `bivBinomialPMF_injective`,
  `not_injective_bivBinomialPMF_zero`: sharp recovery of `γ` from mean and covariance for `1 ≤ K`
  and injectivity of `bivBinomialPMF K`.

## Source correspondence

- `bivariate-binomial.tex` (`arXiv:2512.04132`):
  - `\label{BivBinMeanLem}`: `meanPairTwoCoin_eq_marginals`, `validity_bivBinomialPMF_projFin`,
    `meanPairBivBin_eq`.
  - `\label{BivBinVarCovarThm}`: `pmfVar_bivBinomialPMF`, `pmfCov_bivBinomialPMF`.
  - `\label{RecoverFact}`: `recoverTwoCoinWeights`, `recoverTwoCoin`,
    `recoverTwoCoin_bivBinomialPMF`, `bivBinomialPMF_injective`, and Erratum 2 refutations.

## Formalization Notes

- `\label{RecoverFact}` (`bivariate-binomial.tex:1912-1914`) prints
  `\gamma(1,1) = \frac{1}{K} \cdot (\cov(\sigma, \Pi_1, \Pi_2) - (\sigma \models \Pi_1) \cdot
  (\sigma \models \Pi_2))`, which has both a wrong sign (`-` instead of `+`) and a missing `1/K`
  factor on the product of validities, and tacitly requires `1 ≤ K`. The repaired formula is
  `(1 / K) * (cov(σ, Π₁, Π₂) + (1 / K) * (σ ⊨ Π₁) * (σ ⊨ Π₂))`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04132

open scoped ENNReal

/-! ### Coordinate validities and mean of a bivariate binomial (`BivBinMeanLem`) -/

/-- First-coordinate validity of a two-coin distribution equals `γ(1, 0) + γ(1, 1)`. -/
lemma validity_projTwoCoin_zero (γ : PMF (Fin 2 × Fin 2)) :
    validity γ (projTwoCoin 0) = (γ (1, 0)).toReal + (γ (1, 1)).toReal := by
  rw [validity_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [projTwoCoin_zero, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, zero_add]

/-- Second-coordinate validity of a two-coin distribution equals `γ(0, 1) + γ(1, 1)`. -/
lemma validity_projTwoCoin_one (γ : PMF (Fin 2 × Fin 2)) :
    validity γ (projTwoCoin 1) = (γ (0, 1)).toReal + (γ (1, 1)).toReal := by
  rw [validity_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [projTwoCoin_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, zero_add]

/-- Real probability of heads in the first marginal of a two-coin distribution. -/
lemma toReal_map_fst_one (γ : PMF (Fin 2 × Fin 2)) :
    ((γ.map Prod.fst) 1).toReal = (γ (1, 0)).toReal + (γ (1, 1)).toReal := by
  rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two,
    ENNReal.toReal_add (γ.apply_ne_top _) (γ.apply_ne_top _)]

/-- Real probability of heads in the second marginal of a two-coin distribution. -/
lemma toReal_map_snd_one (γ : PMF (Fin 2 × Fin 2)) :
    ((γ.map Prod.snd) 1).toReal = (γ (0, 1)).toReal + (γ (1, 1)).toReal := by
  rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two,
    ENNReal.toReal_add (γ.apply_ne_top _) (γ.apply_ne_top _)]

/-- The mean pair of a two-coin distribution equals the heads probabilities of its two
marginals. -/
theorem meanPairTwoCoin_eq_marginals (γ : PMF (Fin 2 × Fin 2)) :
    meanPairTwoCoin γ = (((γ.map Prod.fst) 1).toReal, ((γ.map Prod.snd) 1).toReal) := by
  rw [meanPairTwoCoin_def, validity_projTwoCoin_zero, validity_projTwoCoin_one,
    toReal_map_fst_one, toReal_map_snd_one]

private lemma validity_bivBinomialPMF_eq_sum (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    (f : Fin (K + 1) × Fin (K + 1) → ℝ) (g : ℕ × ℕ → ℝ)
    (hfg : ∀ n : Fin (K + 1) × Fin (K + 1), f n = g (n.1.1, n.2.1)) :
    validity (bivBinomialPMF K γ) f =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * g (marginalHeads φ) := by
  let _ : Fintype {φ : Multiset (Fin 2 × Fin 2) // φ.card = K} :=
    Fintype.ofEquiv (multisetCardFinset (Fin 2 × Fin 2) K)
      (Equiv.subtypeEquivRight fun _ ↦ mem_multisetCardFinset)
  rw [bivBinomialPMF_def, validity_map, validity_eq_sum]
  calc ∑ φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K},
          (multinomialSubPMF K γ φ).toReal * f (marginalHeadsFin K φ)
      = ∑ φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K},
          (multinomialSubPMF K γ φ).toReal * g (marginalHeads φ.1) := by
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        rw [hfg, marginalHeadsFin_def]
    _ = ∑ φ : multisetCardFinset (Fin 2 × Fin 2) K,
          (multinomialPMF K γ φ.1).toReal * g (marginalHeads φ.1) := by
        refine (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_multisetCardFinset)
          _ _ fun φ ↦ ?_).symm
        simp only [Equiv.subtypeEquivRight_apply_coe, multinomialSubPMF_apply]
    _ = ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
          (multinomialPMF K γ φ).toReal * g (marginalHeads φ) :=
        Finset.sum_coe_sort (multisetCardFinset (Fin 2 × Fin 2) K)
          (fun φ ↦ (multinomialPMF K γ φ).toReal * g (marginalHeads φ))

private lemma validity_bivBinomialPMF_projFin_zero_aux (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    validity (bivBinomialPMF K γ) (projFin K 0) = (K : ℝ) * validity γ (projTwoCoin 0) := by
  rw [validity_bivBinomialPMF_eq_sum K γ (projFin K 0) (fun m ↦ (m.1 : ℝ)) (fun _ ↦ by simp)]
  have hsum :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * ((marginalHeads φ).1 : ℝ) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        ((multinomialPMF K γ φ).toReal * (φ.count (1, 0) : ℝ) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 1) : ℝ)) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [marginalHeads_eq_counts]
    simp only [Nat.cast_add]
    ring
  rw [hsum, Finset.sum_add_distrib, sum_multinomialPMF_mul_count,
    sum_multinomialPMF_mul_count, validity_projTwoCoin_zero]
  ring

private lemma validity_bivBinomialPMF_projFin_one_aux (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    validity (bivBinomialPMF K γ) (projFin K 1) = (K : ℝ) * validity γ (projTwoCoin 1) := by
  rw [validity_bivBinomialPMF_eq_sum K γ (projFin K 1) (fun m ↦ (m.2 : ℝ)) (fun _ ↦ by simp)]
  have hsum :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * ((marginalHeads φ).2 : ℝ) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        ((multinomialPMF K γ φ).toReal * (φ.count (0, 1) : ℝ) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 1) : ℝ)) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [marginalHeads_eq_counts]
    simp only [Nat.cast_add]
    ring
  rw [hsum, Finset.sum_add_distrib, sum_multinomialPMF_mul_count,
    sum_multinomialPMF_mul_count, validity_projTwoCoin_one]
  ring

/-- Coordinate validity of a bivariate binomial distribution equals `K` times the corresponding
coordinate validity of its underlying two-coin distribution. -/
theorem validity_bivBinomialPMF_projFin (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (i : Fin 2) :
    validity (bivBinomialPMF K γ) (projFin K i) = (K : ℝ) * validity γ (projTwoCoin i) := by
  fin_cases i
  · exact validity_bivBinomialPMF_projFin_zero_aux K γ
  · exact validity_bivBinomialPMF_projFin_one_aux K γ

/-- First-coordinate validity of `bivBinomialPMF K γ` in terms of the first marginal. -/
theorem validity_bivBinomialPMF_projFin_zero (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    validity (bivBinomialPMF K γ) (projFin K 0) = (K : ℝ) * ((γ.map Prod.fst) 1).toReal := by
  rw [validity_bivBinomialPMF_projFin, validity_projTwoCoin_zero, toReal_map_fst_one]

/-- Second-coordinate validity of `bivBinomialPMF K γ` in terms of the second marginal. -/
theorem validity_bivBinomialPMF_projFin_one (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    validity (bivBinomialPMF K γ) (projFin K 1) = (K : ℝ) * ((γ.map Prod.snd) 1).toReal := by
  rw [validity_bivBinomialPMF_projFin, validity_projTwoCoin_one, toReal_map_snd_one]

/-- The mean pair of a bivariate binomial distribution equals `K` times the mean pair of its
underlying two-coin distribution. -/
theorem meanPairBivBin_eq (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    meanPairBivBin K (bivBinomialPMF K γ) =
      ((K : ℝ) * (meanPairTwoCoin γ).1, (K : ℝ) * (meanPairTwoCoin γ).2) := by
  rw [meanPairBivBin_def, meanPairTwoCoin_def,
    validity_bivBinomialPMF_projFin K γ 0, validity_bivBinomialPMF_projFin K γ 1]

/-! ### Variance and covariance of a bivariate binomial (`BivBinVarCovarThm`) -/

/-- First-coordinate variance of a two-coin distribution. -/
lemma pmfVar_projTwoCoin_zero (γ : PMF (Fin 2 × Fin 2)) :
    pmfVar γ (projTwoCoin 0) =
      (γ (1, 0)).toReal + (γ (1, 1)).toReal - ((γ (1, 0)).toReal + (γ (1, 1)).toReal) ^ 2 := by
  rw [pmfVar_def, validity_projTwoCoin_zero, validity_eq_sum, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [projTwoCoin_zero, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, zero_add]

/-- Second-coordinate variance of a two-coin distribution. -/
lemma pmfVar_projTwoCoin_one (γ : PMF (Fin 2 × Fin 2)) :
    pmfVar γ (projTwoCoin 1) =
      (γ (0, 1)).toReal + (γ (1, 1)).toReal - ((γ (0, 1)).toReal + (γ (1, 1)).toReal) ^ 2 := by
  rw [pmfVar_def, validity_projTwoCoin_one, validity_eq_sum, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [projTwoCoin_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, zero_add]

/-- Cross-coordinate covariance of a two-coin distribution. -/
lemma pmfCov_projTwoCoin_zero_one (γ : PMF (Fin 2 × Fin 2)) :
    pmfCov γ (projTwoCoin 0) (projTwoCoin 1) =
      (γ (1, 1)).toReal -
        ((γ (1, 0)).toReal + (γ (1, 1)).toReal) * ((γ (0, 1)).toReal + (γ (1, 1)).toReal) := by
  rw [pmfCov_def, validity_projTwoCoin_zero, validity_projTwoCoin_one, validity_eq_sum,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [projTwoCoin_zero, projTwoCoin_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, mul_one, zero_add, add_zero]

private lemma pmfVar_bivBinomialPMF_zero (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    pmfVar (bivBinomialPMF K γ) (projFin K 0) = (K : ℝ) * pmfVar γ (projTwoCoin 0) := by
  rw [pmfVar_def, validity_bivBinomialPMF_projFin, validity_projTwoCoin_zero,
    pmfVar_projTwoCoin_zero,
    validity_bivBinomialPMF_eq_sum K γ (fun n ↦ projFin K 0 n * projFin K 0 n)
      (fun m ↦ (m.1 : ℝ) * (m.1 : ℝ)) (fun _ ↦ by simp)]
  have hsum :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * ((marginalHeads φ).1 : ℝ) * ((marginalHeads φ).1 : ℝ) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        ((multinomialPMF K γ φ).toReal * (φ.count (1, 0) : ℝ) ^ 2 +
          2 * ((multinomialPMF K γ φ).toReal * (φ.count (1, 0) : ℝ) *
            (φ.count (1, 1) : ℝ)) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 1) : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [marginalHeads_eq_counts]
    simp only [Nat.cast_add]
    ring
  have hmul :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * ((marginalHeads φ).1 : ℝ) * ((marginalHeads φ).1 : ℝ) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * (((marginalHeads φ).1 : ℝ) * ((marginalHeads φ).1 : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [← hmul, hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_multinomialPMF_mul_count_sq, sum_multinomialPMF_mul_count_sq,
    sum_multinomialPMF_mul_count_mul_count K γ (by decide : ((1, 0) : Fin 2 × Fin 2) ≠ (1, 1))]
  ring

private lemma pmfVar_bivBinomialPMF_one (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    pmfVar (bivBinomialPMF K γ) (projFin K 1) = (K : ℝ) * pmfVar γ (projTwoCoin 1) := by
  rw [pmfVar_def, validity_bivBinomialPMF_projFin, validity_projTwoCoin_one,
    pmfVar_projTwoCoin_one,
    validity_bivBinomialPMF_eq_sum K γ (fun n ↦ projFin K 1 n * projFin K 1 n)
      (fun m ↦ (m.2 : ℝ) * (m.2 : ℝ)) (fun _ ↦ by simp)]
  have hsum :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * ((marginalHeads φ).2 : ℝ) * ((marginalHeads φ).2 : ℝ) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        ((multinomialPMF K γ φ).toReal * (φ.count (0, 1) : ℝ) ^ 2 +
          2 * ((multinomialPMF K γ φ).toReal * (φ.count (0, 1) : ℝ) *
            (φ.count (1, 1) : ℝ)) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 1) : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [marginalHeads_eq_counts]
    simp only [Nat.cast_add]
    ring
  have hmul :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * ((marginalHeads φ).2 : ℝ) * ((marginalHeads φ).2 : ℝ) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * (((marginalHeads φ).2 : ℝ) * ((marginalHeads φ).2 : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [← hmul, hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_multinomialPMF_mul_count_sq, sum_multinomialPMF_mul_count_sq,
    sum_multinomialPMF_mul_count_mul_count K γ (by decide : ((0, 1) : Fin 2 × Fin 2) ≠ (1, 1))]
  ring

/-- Coordinate variance of a bivariate binomial distribution equals `K` times the coordinate
variance of its underlying two-coin distribution. -/
theorem pmfVar_bivBinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (i : Fin 2) :
    pmfVar (bivBinomialPMF K γ) (projFin K i) = (K : ℝ) * pmfVar γ (projTwoCoin i) := by
  fin_cases i
  · exact pmfVar_bivBinomialPMF_zero K γ
  · exact pmfVar_bivBinomialPMF_one K γ

private lemma pmfCov_bivBinomialPMF_zero_one (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    pmfCov (bivBinomialPMF K γ) (projFin K 0) (projFin K 1) =
      (K : ℝ) * pmfCov γ (projTwoCoin 0) (projTwoCoin 1) := by
  rw [pmfCov_def, validity_bivBinomialPMF_projFin, validity_bivBinomialPMF_projFin,
    validity_projTwoCoin_zero, validity_projTwoCoin_one, pmfCov_projTwoCoin_zero_one,
    validity_bivBinomialPMF_eq_sum K γ (fun n ↦ projFin K 0 n * projFin K 1 n)
      (fun m ↦ (m.1 : ℝ) * (m.2 : ℝ)) (fun _ ↦ by simp)]
  have hsum :
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        (multinomialPMF K γ φ).toReal * (((marginalHeads φ).1 : ℝ) * ((marginalHeads φ).2 : ℝ)) =
      ∑ φ ∈ multisetCardFinset (Fin 2 × Fin 2) K,
        ((multinomialPMF K γ φ).toReal * (φ.count (1, 0) : ℝ) * (φ.count (0, 1) : ℝ) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 0) : ℝ) * (φ.count (1, 1) : ℝ) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 1) : ℝ) * (φ.count (0, 1) : ℝ) +
          (multinomialPMF K γ φ).toReal * (φ.count (1, 1) : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [marginalHeads_eq_counts]
    simp only [Nat.cast_add]
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_multinomialPMF_mul_count_mul_count K γ (by decide : ((1, 0) : Fin 2 × Fin 2) ≠ (0, 1)),
    sum_multinomialPMF_mul_count_mul_count K γ (by decide : ((1, 0) : Fin 2 × Fin 2) ≠ (1, 1)),
    sum_multinomialPMF_mul_count_mul_count K γ (by decide : ((1, 1) : Fin 2 × Fin 2) ≠ (0, 1)),
    sum_multinomialPMF_mul_count_sq]
  ring

/-- Covariance of two coordinate projections under a bivariate binomial distribution equals `K`
times the corresponding covariance of its underlying two-coin distribution. -/
theorem pmfCov_bivBinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (i j : Fin 2) :
    pmfCov (bivBinomialPMF K γ) (projFin K i) (projFin K j) =
      (K : ℝ) * pmfCov γ (projTwoCoin i) (projTwoCoin j) := by
  fin_cases i <;> fin_cases j
  · simp only [pmfCov_self, pmfVar_bivBinomialPMF]
  · exact pmfCov_bivBinomialPMF_zero_one K γ
  · rw [pmfCov_comm, pmfCov_comm γ]
    exact pmfCov_bivBinomialPMF_zero_one K γ
  · simp only [pmfCov_self, pmfVar_bivBinomialPMF]

/-! ### Recovery from mean and covariance, and Erratum 2 (`RecoverFact`) -/

/-- Concrete two-coin distribution `(3/8)|0,0⟩ + (5/12)|0,1⟩ + (1/12)|1,0⟩ + (1/8)|1,1⟩` used to
witness non-vacuity and refute the source's literal recovery formula. -/
noncomputable def recoverCounterexampleCoin : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun b : Fin 2 × Fin 2 ↦
      if b = (0, 0) then ENNReal.ofReal (3 / 8)
      else if b = (0, 1) then ENNReal.ofReal (5 / 12)
      else if b = (1, 0) then ENNReal.ofReal (1 / 12)
      else ENNReal.ofReal (1 / 8))
    (by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Prod.mk.injEq, zero_ne_one, and_false, ↓reduceIte,
        and_self, one_ne_zero, and_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Definitional evaluation for `recoverCounterexampleCoin`. -/
lemma recoverCounterexampleCoin_def (b : Fin 2 × Fin 2) :
    recoverCounterexampleCoin b =
      if b = (0, 0) then ENNReal.ofReal (3 / 8)
      else if b = (0, 1) then ENNReal.ofReal (5 / 12)
      else if b = (1, 0) then ENNReal.ofReal (1 / 12)
      else ENNReal.ofReal (1 / 8) := by rfl

/-- Evaluation of `recoverCounterexampleCoin` at `(0, 0)`. -/
@[simp] lemma recoverCounterexampleCoin_zero_zero :
    recoverCounterexampleCoin (0, 0) = ENNReal.ofReal (3 / 8) := by
  simp [recoverCounterexampleCoin_def]

/-- Evaluation of `recoverCounterexampleCoin` at `(0, 1)`. -/
@[simp] lemma recoverCounterexampleCoin_zero_one :
    recoverCounterexampleCoin (0, 1) = ENNReal.ofReal (5 / 12) := by
  simp [recoverCounterexampleCoin_def]

/-- Evaluation of `recoverCounterexampleCoin` at `(1, 0)`. -/
@[simp] lemma recoverCounterexampleCoin_one_zero :
    recoverCounterexampleCoin (1, 0) = ENNReal.ofReal (1 / 12) := by
  simp [recoverCounterexampleCoin_def]

/-- Evaluation of `recoverCounterexampleCoin` at `(1, 1)`. -/
@[simp] lemma recoverCounterexampleCoin_one_one :
    recoverCounterexampleCoin (1, 1) = ENNReal.ofReal (1 / 8) := by
  simp [recoverCounterexampleCoin_def]

/-- Real probabilities of `recoverCounterexampleCoin` on all four outcomes. -/
lemma toReal_recoverCounterexampleCoin :
    (recoverCounterexampleCoin (0, 0)).toReal = 3 / 8 ∧
      (recoverCounterexampleCoin (0, 1)).toReal = 5 / 12 ∧
      (recoverCounterexampleCoin (1, 0)).toReal = 1 / 12 ∧
      (recoverCounterexampleCoin (1, 1)).toReal = 1 / 8 := by
  rw [recoverCounterexampleCoin_zero_zero, recoverCounterexampleCoin_zero_one,
    recoverCounterexampleCoin_one_zero, recoverCounterexampleCoin_one_one,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete counterexamples at `K = 1` and `K = 2` refuting the source's literal formula
`γ(1, 1) = (1 / K) * (cov(σ, Π₁, Π₂) - (σ ⊨ Π₁) * (σ ⊨ Π₂))`. -/
theorem recoverFact_literal_counterexample :
    let γ := recoverCounterexampleCoin
    ((γ (1, 1)).toReal ≠
        (1 / (1 : ℝ)) *
          (pmfCov (bivBinomialPMF 1 γ) (projFin 1 0) (projFin 1 1) -
            validity (bivBinomialPMF 1 γ) (projFin 1 0) *
              validity (bivBinomialPMF 1 γ) (projFin 1 1))) ∧
      ((γ (1, 1)).toReal ≠
        (1 / (2 : ℝ)) *
          (pmfCov (bivBinomialPMF 2 γ) (projFin 2 0) (projFin 2 1) -
            validity (bivBinomialPMF 2 γ) (projFin 2 0) *
              validity (bivBinomialPMF 2 γ) (projFin 2 1))) := by
  intro γ
  rcases toReal_recoverCounterexampleCoin with ⟨_, h01, h10, h11⟩
  simp only [pmfCov_bivBinomialPMF, validity_bivBinomialPMF_projFin,
    pmfCov_projTwoCoin_zero_one, validity_projTwoCoin_zero, validity_projTwoCoin_one]
  change (recoverCounterexampleCoin (1, 1)).toReal ≠ _ ∧
    (recoverCounterexampleCoin (1, 1)).toReal ≠ _
  rw [h01, h10, h11]
  norm_num

/-- Universal refutation of the source's literal recovery formula for `γ(1, 1)` under all
standing hypotheses (`1 ≤ K`). -/
theorem not_forall_recoverFact_literal :
    ¬ (∀ (K : ℕ) (_ : 1 ≤ K) (γ : PMF (Fin 2 × Fin 2))
        (σ : PMF (Fin (K + 1) × Fin (K + 1))),
      σ = bivBinomialPMF K γ →
      (γ (1, 1)).toReal =
        (1 / (K : ℝ)) *
          (pmfCov σ (projFin K 0) (projFin K 1) -
            validity σ (projFin K 0) * validity σ (projFin K 1))) := by
  intro h
  have h1 := h 1 le_rfl recoverCounterexampleCoin (bivBinomialPMF 1 recoverCounterexampleCoin) rfl
  push_cast at h1
  exact recoverFact_literal_counterexample.1 h1

/-- Universal refutation of the source's literal recovery formula for `γ(1, 1)` even restricted to
`2 ≤ K`. -/
theorem not_forall_ge_two_recoverFact_literal :
    ¬ (∀ (K : ℕ) (_ : 2 ≤ K) (γ : PMF (Fin 2 × Fin 2))
        (σ : PMF (Fin (K + 1) × Fin (K + 1))),
      σ = bivBinomialPMF K γ →
      (γ (1, 1)).toReal =
        (1 / (K : ℝ)) *
          (pmfCov σ (projFin K 0) (projFin K 1) -
            validity σ (projFin K 0) * validity σ (projFin K 1))) := by
  intro h
  have h2 := h 2 le_rfl recoverCounterexampleCoin (bivBinomialPMF 2 recoverCounterexampleCoin) rfl
  push_cast at h2
  exact recoverFact_literal_counterexample.2 h2

/-- Non-vacuity witness showing the standing hypotheses `1 ≤ K` and `σ = bivBinomialPMF K γ`
are jointly inhabited by a genuine distribution with strictly positive weights and nonzero
covariance. -/
theorem recoverFact_nonvacuous :
    ∃ (K : ℕ) (_ : 1 ≤ K) (γ : PMF (Fin 2 × Fin 2))
      (σ : PMF (Fin (K + 1) × Fin (K + 1))),
      σ = bivBinomialPMF K γ ∧ (∀ b, 0 < (γ b).toReal) ∧
        pmfCov σ (projFin K 0) (projFin K 1) ≠ 0 := by
  refine ⟨2, by omega, recoverCounterexampleCoin, bivBinomialPMF 2 recoverCounterexampleCoin,
    rfl, fun b ↦ ?_, ?_⟩
  · rcases b with ⟨a, c⟩
    fin_cases a <;> fin_cases c <;> simp <;> norm_num
  · rcases toReal_recoverCounterexampleCoin with ⟨_, h01, h10, h11⟩
    rw [pmfCov_bivBinomialPMF, pmfCov_projTwoCoin_zero_one, h01, h10, h11]
    norm_num

/-- Sharp repaired weight function recovering a two-coin distribution on `Fin 2 × Fin 2` from the
mean and covariance of a distribution `σ` on `Fin (K + 1) × Fin (K + 1)`. -/
noncomputable def recoverTwoCoinWeights (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1)))
    (b : Fin 2 × Fin 2) : ℝ :=
  let w11 : ℝ :=
    (1 / (K : ℝ)) *
      (pmfCov σ (projFin K 0) (projFin K 1) +
        (1 / (K : ℝ)) * (validity σ (projFin K 0) * validity σ (projFin K 1)))
  let w10 : ℝ := (1 / (K : ℝ)) * validity σ (projFin K 0) - w11
  let w01 : ℝ := (1 / (K : ℝ)) * validity σ (projFin K 1) - w11
  if b = (1, 1) then w11
  else if b = (1, 0) then w10
  else if b = (0, 1) then w01
  else 1 - w10 - w01 - w11

/-- Definitional equation for `recoverTwoCoinWeights`. -/
lemma recoverTwoCoinWeights_def (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1)))
    (b : Fin 2 × Fin 2) :
    recoverTwoCoinWeights K σ b =
      (let w11 : ℝ :=
        (1 / (K : ℝ)) *
          (pmfCov σ (projFin K 0) (projFin K 1) +
            (1 / (K : ℝ)) * (validity σ (projFin K 0) * validity σ (projFin K 1)))
      let w10 : ℝ := (1 / (K : ℝ)) * validity σ (projFin K 0) - w11
      let w01 : ℝ := (1 / (K : ℝ)) * validity σ (projFin K 1) - w11
      if b = (1, 1) then w11
      else if b = (1, 0) then w10
      else if b = (0, 1) then w01
      else 1 - w10 - w01 - w11) := by rfl

/-- Repaired recovery formula for `γ(1, 1)`. -/
@[simp]
lemma recoverTwoCoinWeights_one_one (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) :
    recoverTwoCoinWeights K σ (1, 1) =
      (1 / (K : ℝ)) *
        (pmfCov σ (projFin K 0) (projFin K 1) +
          (1 / (K : ℝ)) * (validity σ (projFin K 0) * validity σ (projFin K 1))) := by
  simp [recoverTwoCoinWeights_def]

/-- Recurrence formula for `recoverTwoCoinWeights K σ (1, 0)` in terms of `(1, 1)`. -/
lemma recoverTwoCoinWeights_one_zero_eq (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) :
    recoverTwoCoinWeights K σ (1, 0) =
      (1 / (K : ℝ)) * validity σ (projFin K 0) - recoverTwoCoinWeights K σ (1, 1) := by
  simp [recoverTwoCoinWeights_def]

/-- Recurrence formula for `recoverTwoCoinWeights K σ (0, 1)` in terms of `(1, 1)`. -/
lemma recoverTwoCoinWeights_zero_one_eq (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) :
    recoverTwoCoinWeights K σ (0, 1) =
      (1 / (K : ℝ)) * validity σ (projFin K 1) - recoverTwoCoinWeights K σ (1, 1) := by
  simp [recoverTwoCoinWeights_def]

/-- Normalization formula for `recoverTwoCoinWeights K σ (0, 0)` in terms of the remaining
weights. -/
lemma recoverTwoCoinWeights_zero_zero_eq (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) :
    recoverTwoCoinWeights K σ (0, 0) =
      1 - recoverTwoCoinWeights K σ (1, 0) - recoverTwoCoinWeights K σ (0, 1) -
        recoverTwoCoinWeights K σ (1, 1) := by
  simp [recoverTwoCoinWeights_def]

/-- The repaired recovery weights sum identically to `1` for any `K` and `σ`. -/
@[simp]
theorem sum_recoverTwoCoinWeights (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) :
    ∑ b : Fin 2 × Fin 2, recoverTwoCoinWeights K σ b = 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    recoverTwoCoinWeights_zero_zero_eq]
  ring

/-- For `1 ≤ K`, the repaired recovery weights evaluated at `bivBinomialPMF K γ` recover
`(γ b).toReal` pointwise on `Fin 2 × Fin 2`. -/
theorem recoverTwoCoinWeights_bivBinomialPMF {K : ℕ} (hK : 1 ≤ K)
    (γ : PMF (Fin 2 × Fin 2)) (b : Fin 2 × Fin 2) :
    recoverTwoCoinWeights K (bivBinomialPMF K γ) b = (γ b).toReal := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h11 : recoverTwoCoinWeights K (bivBinomialPMF K γ) (1, 1) = (γ (1, 1)).toReal := by
    rw [recoverTwoCoinWeights_one_one, pmfCov_bivBinomialPMF, validity_bivBinomialPMF_projFin,
      validity_bivBinomialPMF_projFin, pmfCov_projTwoCoin_zero_one, validity_projTwoCoin_zero,
      validity_projTwoCoin_one]
    field_simp
    ring
  have h10 : recoverTwoCoinWeights K (bivBinomialPMF K γ) (1, 0) = (γ (1, 0)).toReal := by
    rw [recoverTwoCoinWeights_one_zero_eq, h11, validity_bivBinomialPMF_projFin,
      validity_projTwoCoin_zero]
    field_simp
    ring
  have h01 : recoverTwoCoinWeights K (bivBinomialPMF K γ) (0, 1) = (γ (0, 1)).toReal := by
    rw [recoverTwoCoinWeights_zero_one_eq, h11, validity_bivBinomialPMF_projFin,
      validity_projTwoCoin_one]
    field_simp
    ring
  have h00 : recoverTwoCoinWeights K (bivBinomialPMF K γ) (0, 0) = (γ (0, 0)).toReal := by
    have hsum :
        (γ (0, 0)).toReal + (γ (0, 1)).toReal + (γ (1, 0)).toReal + (γ (1, 1)).toReal = 1 := by
      have h := γ.sum_toReal_eq_one
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
      linarith
    rw [recoverTwoCoinWeights_zero_zero_eq, h10, h01, h11]
    linarith
  rcases b with ⟨a, c⟩
  fin_cases a <;> fin_cases c
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Nonnegativity of `recoverTwoCoinWeights K (bivBinomialPMF K γ)` when `1 ≤ K`. -/
lemma recoverTwoCoinWeights_bivBinomialPMF_nonneg {K : ℕ} (hK : 1 ≤ K)
    (γ : PMF (Fin 2 × Fin 2)) (b : Fin 2 × Fin 2) :
    0 ≤ recoverTwoCoinWeights K (bivBinomialPMF K γ) b := by
  rw [recoverTwoCoinWeights_bivBinomialPMF hK γ b]
  exact ENNReal.toReal_nonneg

/-- Reconstructed two-coin distribution on `Fin 2 × Fin 2` from the mean and covariance of `σ`
when `recoverTwoCoinWeights K σ` is nonnegative. -/
noncomputable def recoverTwoCoin (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hnn : ∀ b, 0 ≤ recoverTwoCoinWeights K σ b) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (recoverTwoCoinWeights K σ b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hnn b), sum_recoverTwoCoinWeights,
      ENNReal.ofReal_one])

/-- Definitional evaluation for `recoverTwoCoin`. -/
lemma recoverTwoCoin_def (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hnn : ∀ b, 0 ≤ recoverTwoCoinWeights K σ b) (b : Fin 2 × Fin 2) :
    recoverTwoCoin K σ hnn b = ENNReal.ofReal (recoverTwoCoinWeights K σ b) := by
  rfl

/-- Pointwise `ℝ≥0∞` evaluation of `recoverTwoCoin`. -/
@[simp]
lemma recoverTwoCoin_apply (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hnn : ∀ b, 0 ≤ recoverTwoCoinWeights K σ b) (b : Fin 2 × Fin 2) :
    recoverTwoCoin K σ hnn b = ENNReal.ofReal (recoverTwoCoinWeights K σ b) := by
  rfl

/-- Pointwise real evaluation of `recoverTwoCoin`. -/
lemma toReal_recoverTwoCoin_apply (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1)))
    (hnn : ∀ b, 0 ≤ recoverTwoCoinWeights K σ b) (b : Fin 2 × Fin 2) :
    (recoverTwoCoin K σ hnn b).toReal = recoverTwoCoinWeights K σ b := by
  rw [recoverTwoCoin_apply, ENNReal.toReal_ofReal (hnn b)]

/-- Applying `recoverTwoCoin K` to `bivBinomialPMF K γ` recovers `γ` whenever `1 ≤ K`. -/
theorem recoverTwoCoin_bivBinomialPMF {K : ℕ} (hK : 1 ≤ K) (γ : PMF (Fin 2 × Fin 2))
    (hnn : ∀ b, 0 ≤ recoverTwoCoinWeights K (bivBinomialPMF K γ) b :=
      recoverTwoCoinWeights_bivBinomialPMF_nonneg hK γ) :
    recoverTwoCoin K (bivBinomialPMF K γ) hnn = γ := by
  ext b
  rw [recoverTwoCoin_apply, recoverTwoCoinWeights_bivBinomialPMF hK γ b,
    ENNReal.ofReal_toReal (γ.apply_ne_top b)]

/-- Two two-coin distributions whose `K`-trial bivariate binomials (`1 ≤ K`) have the same mean
pair and cross-covariance are equal. -/
theorem eq_of_bivBinomialPMF_meanPair_eq_of_pmfCov_eq {K : ℕ} (hK : 1 ≤ K)
    {γ₁ γ₂ : PMF (Fin 2 × Fin 2)}
    (hmean : meanPairBivBin K (bivBinomialPMF K γ₁) = meanPairBivBin K (bivBinomialPMF K γ₂))
    (hcov : pmfCov (bivBinomialPMF K γ₁) (projFin K 0) (projFin K 1) =
      pmfCov (bivBinomialPMF K γ₂) (projFin K 0) (projFin K 1)) :
    γ₁ = γ₂ := by
  rw [meanPairBivBin_def, meanPairBivBin_def] at hmean
  have h0 : validity (bivBinomialPMF K γ₁) (projFin K 0) =
      validity (bivBinomialPMF K γ₂) (projFin K 0) :=
    congrArg Prod.fst hmean
  have h1 : validity (bivBinomialPMF K γ₁) (projFin K 1) =
      validity (bivBinomialPMF K γ₂) (projFin K 1) :=
    congrArg Prod.snd hmean
  have hw : ∀ b, recoverTwoCoinWeights K (bivBinomialPMF K γ₁) b =
      recoverTwoCoinWeights K (bivBinomialPMF K γ₂) b := fun b ↦ by
    simp only [recoverTwoCoinWeights_def, h0, h1, hcov]
  ext b
  have hreal : (γ₁ b).toReal = (γ₂ b).toReal := by
    rw [← recoverTwoCoinWeights_bivBinomialPMF hK γ₁ b,
      ← recoverTwoCoinWeights_bivBinomialPMF hK γ₂ b, hw b]
  exact (ENNReal.toReal_eq_toReal_iff' (γ₁.apply_ne_top b) (γ₂.apply_ne_top b)).mp hreal

/-- For `1 ≤ K`, a bivariate binomial distribution is uniquely determined by its mean pair and
cross-covariance. -/
theorem bivBinomialPMF_eq_of_meanPair_eq_of_pmfCov_eq {K : ℕ} (hK : 1 ≤ K)
    {γ₁ γ₂ : PMF (Fin 2 × Fin 2)}
    (hmean : meanPairBivBin K (bivBinomialPMF K γ₁) = meanPairBivBin K (bivBinomialPMF K γ₂))
    (hcov : pmfCov (bivBinomialPMF K γ₁) (projFin K 0) (projFin K 1) =
      pmfCov (bivBinomialPMF K γ₂) (projFin K 0) (projFin K 1)) :
    bivBinomialPMF K γ₁ = bivBinomialPMF K γ₂ := by
  rw [eq_of_bivBinomialPMF_meanPair_eq_of_pmfCov_eq hK hmean hcov]

/-- For `1 ≤ K`, `bivBinomialPMF K` is injective: the underlying two-coin distribution `γ` is
uniquely determined by `bivBinomialPMF K γ`. -/
theorem bivBinomialPMF_injective {K : ℕ} (hK : 1 ≤ K) :
    Function.Injective (bivBinomialPMF K) := fun γ₁ γ₂ h ↦
  eq_of_bivBinomialPMF_meanPair_eq_of_pmfCov_eq hK (by rw [h]) (by rw [h])

/-- Sharpness of `1 ≤ K`: at `K = 0`, `bivBinomialPMF 0` is constant and hence not injective. -/
theorem not_injective_bivBinomialPMF_zero : ¬ Function.Injective (bivBinomialPMF 0) := by
  intro hinj
  have heq : bivBinomialPMF 0 (PMF.pure (0, 0)) = bivBinomialPMF 0 (PMF.pure (1, 1)) := by
    ext ⟨a, b⟩
    fin_cases a
    fin_cases b
    have h1 : bivBinomialPMF 0 (PMF.pure (0, 0)) (0, 0) = 1 := by
      have hs := (bivBinomialPMF 0 (PMF.pure (0, 0))).tsum_coe
      rwa [tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one] at hs
    have h2 : bivBinomialPMF 0 (PMF.pure (1, 1)) (0, 0) = 1 := by
      have hs := (bivBinomialPMF 0 (PMF.pure (1, 1))).tsum_coe
      rwa [tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one] at hs
    exact h1.trans h2.symm
  have hpure : (PMF.pure ((0, 0) : Fin 2 × Fin 2)) = PMF.pure (1, 1) := hinj heq
  have hval := congrArg (fun p : PMF (Fin 2 × Fin 2) ↦ p (0, 0)) hpure
  simp at hval

end Papers.arxiv_2512_04132
