module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Romero, Felipe Verástegui, Matías
   Villagra, "A Linear and Scalable Cutting-Plane Algorithm for Electricity Pricing",
   arXiv:2504.09008, https://arxiv.org/abs/2504.09008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09008.PowerFlowModels

import Mathlib.Analysis.Real.Sqrt

/-!
# Nodal Price Accuracy Statistics and Economic Efficiency Metrics After Redispatch

This module formalizes under standard Lean axioms the nodal price accuracy statistics,
participant direct/indirect utilities, welfare–congestion accounting identities, post-redispatch
economic efficiency metrics (`MWP`, `GLOC`, `LLOC`, `RDC`), structural dominance hierarchies,
IP-pricing uplift witnesses, and Lipschitz stability bounds in average nodal price distance
`\delta` from Section IV of Romero, Verástegui, and Villagra, *A Linear and Scalable
Cutting-Plane Algorithm for Electricity Pricing* (`arXiv:2504.09008`).

## Main declarations

- **Nodal price statistics and distance**:
  `Papers.arxiv_2504_09008.nodalPriceAvg`, `Papers.arxiv_2504_09008.nodalPriceVar`,
  `Papers.arxiv_2504_09008.nodalPriceStd`, `Papers.arxiv_2504_09008.nodalPriceDist`,
  `Papers.arxiv_2504_09008.relativeObjGap`,
  `Papers.arxiv_2504_09008.relativeObjGapPct`,
  `Papers.arxiv_2504_09008.nodalPriceStd_eq_zero_iff`,
  `Papers.arxiv_2504_09008.abs_nodalPriceAvg_sub_le_nodalPriceDist`,
  `Papers.arxiv_2504_09008.nodalPriceDist_le_sqrt_avg_sq`,
  `Papers.arxiv_2504_09008.nodalPriceDist_const_nodalPriceAvg_le_std`.
- **Direct utilities and welfare–congestion accounting**:
  `Papers.arxiv_2504_09008.genDirectUtility`,
  `Papers.arxiv_2504_09008.loadDirectUtility`,
  `Papers.arxiv_2504_09008.congestionSurplus`,
  `Papers.arxiv_2504_09008.sum_directUtility_eq_welfareObjective_add_nodalFlow`,
  `Papers.arxiv_2504_09008.sum_directUtility_add_congestionSurplus_eq_welfareObjective`,
  `Papers.arxiv_2504_09008.congestionSurplus_eq_zero_of_dcFlowRegion_const_price`.
- **Post-redispatch efficiency metrics and dominance hierarchy**:
  `Papers.arxiv_2504_09008.IsACFeasibleRedispatch`,
  `Papers.arxiv_2504_09008.loadIndirectUtility`,
  `Papers.arxiv_2504_09008.genLocalIndirectUtility`,
  `Papers.arxiv_2504_09008.genGlobalIndirectUtility`,
  `Papers.arxiv_2504_09008.makeWholePayment`,
  `Papers.arxiv_2504_09008.globalLostOpportunityCost`,
  `Papers.arxiv_2504_09008.localLostOpportunityCost`,
  `Papers.arxiv_2504_09008.redispatchCost`,
  `Papers.arxiv_2504_09008.localLostOpportunityCost_le_globalLostOpportunityCost`,
  `Papers.arxiv_2504_09008.makeWholePayment_le_globalLostOpportunityCost`.
- **Competitive equilibrium, uplift witness, perturbation, and Lipschitz bounds**:
  `Papers.arxiv_2504_09008.localLostOpportunityCost_eq_zero_of_equilibrium`,
  `Papers.arxiv_2504_09008.ipPricing_startup_uplift_witness`,
  `Papers.arxiv_2504_09008.localLostOpportunityCost_redispatch_le`,
  `Papers.arxiv_2504_09008.globalLostOpportunityCost_redispatch_le`,
  `Papers.arxiv_2504_09008.abs_makeWholePayment_sub_le`,
  `Papers.arxiv_2504_09008.abs_localLostOpportunityCost_sub_le`,
  `Papers.arxiv_2504_09008.abs_globalLostOpportunityCost_sub_le`,
  `Papers.arxiv_2504_09008.abs_redispatchCost_sub_le`.
- **Concrete two-bus AC-redispatch benchmark**:
  `Papers.arxiv_2504_09008.twoBusMarketNet`,
  `Papers.arxiv_2504_09008.twoBusMarket_benchmark_metrics`.

## Source correspondence

Anchored to `arxiv_main.tex`:
- Section IV.B (Case 617 and large grids, lines 614–661): nodal price average `nodalPriceAvg`,
  variance `nodalPriceVar`, standard deviation `nodalPriceStd`, average nodal $\ell_1$ price
  distance $\delta(\mathrm{rel}) = \|\lambda_{\mathrm{rel}} - \lambda_{\mathrm{SOC}}\|_1 /
  |\mathcal{B}|$ (`nodalPriceDist`), and relative objective gap `relativeObjGap` /
  `relativeObjGapPct`.
- Section IV.A (Experimental setup, lines 441–460): AC-feasible redispatch
  `IsACFeasibleRedispatch`, direct participant utilities $u_g(z, \lambda)$ and $u_\ell(z, \lambda)$,
  indirect utilities, make-whole payments (`MWP`), global and local lost opportunity costs
  (`GLOC` and `LLOC`), and redispatch costs (`RDC`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09008

/-! ### 1. Nodal price statistics, average price distance, and objective gap -/

section NodalPriceStatistics

variable {B : Type*}

/-- Average nodal electricity price
$\mathrm{Avg}(\lambda) = \frac{1}{|\mathcal{B}|} \sum_{k \in \mathcal{B}} \lambda_k$ across
all network buses `B`. -/
noncomputable def nodalPriceAvg [Fintype B] (lam : B → ℝ) : ℝ :=
  (∑ k : B, lam k) / (Fintype.card B : ℝ)

lemma nodalPriceAvg_def [Fintype B] (lam : B → ℝ) :
    nodalPriceAvg lam = (∑ k : B, lam k) / (Fintype.card B : ℝ) := by rfl

@[grind =] lemma nodalPriceAvg_apply [Fintype B] (lam : B → ℝ) :
    nodalPriceAvg lam = (∑ k : B, lam k) / (Fintype.card B : ℝ) := by rfl

/-- Empirical nodal price variance
$\mathrm{Var}(\lambda) = \frac{1}{|\mathcal{B}|} \sum_{k \in \mathcal{B}}
(\lambda_k - \mathrm{Avg}(\lambda))^2$ across all network buses `B`. -/
noncomputable def nodalPriceVar [Fintype B] (lam : B → ℝ) : ℝ :=
  (∑ k : B, (lam k - nodalPriceAvg lam) ^ 2) / (Fintype.card B : ℝ)

lemma nodalPriceVar_def [Fintype B] (lam : B → ℝ) :
    nodalPriceVar lam = (∑ k : B, (lam k - nodalPriceAvg lam) ^ 2) / (Fintype.card B : ℝ) := by rfl

@[grind =] lemma nodalPriceVar_apply [Fintype B] (lam : B → ℝ) :
    nodalPriceVar lam = (∑ k : B, (lam k - nodalPriceAvg lam) ^ 2) / (Fintype.card B : ℝ) := by rfl

/-- Empirical nodal price standard deviation
$\mathrm{Std}(\lambda) = \sqrt{\mathrm{Var}(\lambda)}$. -/
noncomputable def nodalPriceStd [Fintype B] (lam : B → ℝ) : ℝ := Real.sqrt (nodalPriceVar lam)

lemma nodalPriceStd_def [Fintype B] (lam : B → ℝ) :
    nodalPriceStd lam = Real.sqrt (nodalPriceVar lam) := by rfl

@[grind =] lemma nodalPriceStd_apply [Fintype B] (lam : B → ℝ) :
    nodalPriceStd lam = Real.sqrt (nodalPriceVar lam) := by rfl

/-- Average nodal $\ell_1$ price distance
$\delta(\lambda_1, \lambda_2) = \|\lambda_1 - \lambda_2\|_1 / |\mathcal{B}|$. -/
noncomputable def nodalPriceDist [Fintype B] (lam₁ lam₂ : B → ℝ) : ℝ :=
  (∑ k : B, |lam₁ k - lam₂ k|) / (Fintype.card B : ℝ)

lemma nodalPriceDist_def [Fintype B] (lam₁ lam₂ : B → ℝ) :
    nodalPriceDist lam₁ lam₂ = (∑ k : B, |lam₁ k - lam₂ k|) / (Fintype.card B : ℝ) := by rfl

@[grind =] lemma nodalPriceDist_apply [Fintype B] (lam₁ lam₂ : B → ℝ) :
    nodalPriceDist lam₁ lam₂ = (∑ k : B, |lam₁ k - lam₂ k|) / (Fintype.card B : ℝ) := by rfl

/-- Relative objective gap $|\mathrm{obj}_{\mathrm{rel}} - \mathrm{obj}_{\mathrm{SOC}}| /
|\mathrm{obj}_{\mathrm{SOC}}|$. -/
noncomputable def relativeObjGap (objRel objSoc : ℝ) : ℝ := |objRel - objSoc| / |objSoc|

lemma relativeObjGap_def (objRel objSoc : ℝ) :
    relativeObjGap objRel objSoc = |objRel - objSoc| / |objSoc| := by rfl

@[grind =] lemma relativeObjGap_apply (objRel objSoc : ℝ) :
    relativeObjGap objRel objSoc = |objRel - objSoc| / |objSoc| := by rfl

/-- Relative objective gap expressed in percentage points (`100 * relativeObjGap`). -/
noncomputable def relativeObjGapPct (objRel objSoc : ℝ) : ℝ := 100 * relativeObjGap objRel objSoc

lemma relativeObjGapPct_def (objRel objSoc : ℝ) :
    relativeObjGapPct objRel objSoc = 100 * relativeObjGap objRel objSoc := by rfl

@[grind =] lemma relativeObjGapPct_apply (objRel objSoc : ℝ) :
    relativeObjGapPct objRel objSoc = 100 * relativeObjGap objRel objSoc := by rfl

/-- Nonnegativity of `relativeObjGap` for all objective values. -/
theorem relativeObjGap_nonneg (objRel objSoc : ℝ) : 0 ≤ relativeObjGap objRel objSoc := by
  rw [relativeObjGap_def]; exact div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- When `objSoc ≠ 0`, `relativeObjGap objRel objSoc = 0 ↔ objRel = objSoc`. -/
theorem relativeObjGap_eq_zero_iff {objRel objSoc : ℝ} (hSoc : objSoc ≠ 0) :
    relativeObjGap objRel objSoc = 0 ↔ objRel = objSoc := by
  rw [relativeObjGap_def, div_eq_zero_iff]; simp [hSoc, sub_eq_zero]

/-- On any nonempty finite bus set, the average of a constant nodal price vector `c` is `c`. -/
theorem nodalPriceAvg_const [Fintype B] [Nonempty B] (c : ℝ) :
    nodalPriceAvg (fun _ : B ↦ c) = c := by
  rw [nodalPriceAvg_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- Sum of signed deviations from `nodalPriceAvg lam` vanishes on any nonempty finite bus set. -/
theorem sum_sub_nodalPriceAvg [Fintype B] [Nonempty B] (lam : B → ℝ) :
    ∑ k : B, (lam k - nodalPriceAvg lam) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nodalPriceAvg_def]
  have hcard : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]; ring

/-- Nonnegativity of nodal price variance `nodalPriceVar lam`. -/
theorem nodalPriceVar_nonneg [Fintype B] (lam : B → ℝ) : 0 ≤ nodalPriceVar lam := by
  rw [nodalPriceVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of nodal price standard deviation `nodalPriceStd lam`. -/
theorem nodalPriceStd_nonneg [Fintype B] (lam : B → ℝ) : 0 ≤ nodalPriceStd lam := Real.sqrt_nonneg _

/-- **Zero-variance characterization**: on any nonempty finite bus set, `nodalPriceVar lam = 0` iff
the nodal price vector is spatially uniform (`∀ k m : B, lam k = lam m`). -/
theorem nodalPriceVar_eq_zero_iff [Fintype B] [Nonempty B] (lam : B → ℝ) :
    nodalPriceVar lam = 0 ↔ ∀ k m : B, lam k = lam m := by
  have hcard_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card B : ℝ) ≠ 0 := hcard_pos.ne'
  rw [nodalPriceVar_def, div_eq_zero_iff]
  constructor
  · rintro (hsum | hzero)
    · have hsq : ∀ k ∈ (Finset.univ : Finset B), (lam k - nodalPriceAvg lam) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum
      intro k m
      have hk := sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq k (Finset.mem_univ k)))
      have hm := sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq m (Finset.mem_univ m)))
      exact hk.trans hm.symm
    · exact absurd hzero hcard_ne
  · intro hunif; left; obtain ⟨k₀⟩ := ‹Nonempty B›
    have hconst : lam = fun _ ↦ lam k₀ := funext fun k ↦ hunif k k₀
    rw [hconst, nodalPriceAvg_const]; simp

/-- **Zero-standard-deviation characterization**: on any nonempty finite bus set,
`nodalPriceStd lam = 0` iff nodal prices are uniform across all buses. -/
theorem nodalPriceStd_eq_zero_iff [Fintype B] [Nonempty B] (lam : B → ℝ) :
    nodalPriceStd lam = 0 ↔ ∀ k m : B, lam k = lam m := by
  rw [nodalPriceStd_def, Real.sqrt_eq_zero (nodalPriceVar_nonneg lam), nodalPriceVar_eq_zero_iff]

/-- Nonnegativity of the average nodal price distance `nodalPriceDist`. -/
theorem nodalPriceDist_nonneg [Fintype B] (lam₁ lam₂ : B → ℝ) : 0 ≤ nodalPriceDist lam₁ lam₂ := by
  rw [nodalPriceDist_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Self-distance vanishes for `nodalPriceDist`. -/
theorem nodalPriceDist_self [Fintype B] (lam : B → ℝ) : nodalPriceDist lam lam = 0 := by
  simp [nodalPriceDist_def]

/-- **Definiteness of `nodalPriceDist`**: on any nonempty finite bus set,
`nodalPriceDist lam₁ lam₂ = 0 ↔ lam₁ = lam₂`. -/
theorem nodalPriceDist_eq_zero_iff [Fintype B] [Nonempty B] (lam₁ lam₂ : B → ℝ) :
    nodalPriceDist lam₁ lam₂ = 0 ↔ lam₁ = lam₂ := by
  have hcard_ne : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [nodalPriceDist_def, div_eq_zero_iff]
  constructor
  · rintro (hsum | hzero)
    · have habs : ∀ k ∈ (Finset.univ : Finset B), |lam₁ k - lam₂ k| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg _).mp hsum
      funext k; exact sub_eq_zero.mp (abs_eq_zero.mp (habs k (Finset.mem_univ k)))
    · exact absurd hzero hcard_ne
  · intro heq; left; subst heq; simp

/-- Symmetry of the average nodal price distance `nodalPriceDist`. -/
theorem nodalPriceDist_comm [Fintype B] (lam₁ lam₂ : B → ℝ) :
    nodalPriceDist lam₁ lam₂ = nodalPriceDist lam₂ lam₁ := by
  simp only [nodalPriceDist_def, abs_sub_comm]

/-- Triangle inequality for the average nodal price distance `nodalPriceDist`. -/
theorem nodalPriceDist_triangle [Fintype B] (lam₁ lam₂ lam₃ : B → ℝ) :
    nodalPriceDist lam₁ lam₃ ≤ nodalPriceDist lam₁ lam₂ + nodalPriceDist lam₂ lam₃ := by
  simp only [nodalPriceDist_def]
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ ↦ abs_sub_le (lam₁ k) (lam₂ k) (lam₃ k)) (Nat.cast_nonneg _)

/-- Positive homogeneity / scaling of `nodalPriceDist`. -/
theorem nodalPriceDist_smul [Fintype B] (a : ℝ) (lam₁ lam₂ : B → ℝ) :
    nodalPriceDist (a • lam₁) (a • lam₂) = |a| * nodalPriceDist lam₁ lam₂ := by
  simp only [nodalPriceDist_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, ← Finset.mul_sum,
    mul_div_assoc']

/-- Translation invariance of `nodalPriceDist`. -/
theorem nodalPriceDist_add_right [Fintype B] (lam₁ lam₂ mu : B → ℝ) :
    nodalPriceDist (lam₁ + mu) (lam₂ + mu) = nodalPriceDist lam₁ lam₂ := by
  simp only [nodalPriceDist_def, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Relation between the $\ell_1$ sum of nodal price differences and `nodalPriceDist`. -/
theorem sum_abs_sub_eq_card_mul_nodalPriceDist [Fintype B] [Nonempty B] (lam₁ lam₂ : B → ℝ) :
    ∑ k : B, |lam₁ k - lam₂ k| = (Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂ := by
  have hcard : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [nodalPriceDist_def]
  field_simp [hcard]

/-- Difference of average nodal prices is bounded by the average nodal $\ell_1$ price distance
$\delta$. -/
theorem abs_nodalPriceAvg_sub_le_nodalPriceDist [Fintype B] (lam₁ lam₂ : B → ℝ) :
    |nodalPriceAvg lam₁ - nodalPriceAvg lam₂| ≤ nodalPriceDist lam₁ lam₂ := by
  simp only [nodalPriceAvg_def, nodalPriceDist_def, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- **Cauchy–Schwarz RMS upper bound**: the average nodal $\ell_1$ price distance is at most the
root-mean-square nodal price difference. -/
theorem nodalPriceDist_le_sqrt_avg_sq [Fintype B] [Nonempty B] (lam₁ lam₂ : B → ℝ) :
    nodalPriceDist lam₁ lam₂ ≤
      Real.sqrt ((∑ k : B, (lam₁ k - lam₂ k) ^ 2) / (Fintype.card B : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card B : ℝ) ≠ 0 := hcard_pos.ne'
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset B)
    (fun k ↦ |lam₁ k - lam₂ k|) (fun _ ↦ (1 : ℝ))
  have h1 : (∑ k : B, |lam₁ k - lam₂ k| * 1) = ∑ k : B, |lam₁ k - lam₂ k| := by simp
  have h2 : (∑ k : B, |lam₁ k - lam₂ k| ^ 2) = ∑ k : B, (lam₁ k - lam₂ k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ sq_abs _
  have h3 : (∑ _k : B, (1 : ℝ) ^ 2) = (Fintype.card B : ℝ) := by simp
  rw [h1, h2, h3] at hcs
  have hdiv := div_le_div_of_nonneg_right hcs hcard_pos.le
  rw [nodalPriceDist_def]
  refine hdiv.trans_eq ?_
  have hnum_nonneg : 0 ≤ ∑ k : B, (lam₁ k - lam₂ k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_div hnum_nonneg (Fintype.card B : ℝ)]
  have hsqrt : Real.sqrt (Fintype.card B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
  rw [div_eq_div_iff hcard_ne hsqrt, mul_assoc, Real.mul_self_sqrt hcard_pos.le, mul_comm]

/-- Specialization of the RMS bound to the mean vector: the average nodal price deviation from the
spatial average is at most the standard deviation `nodalPriceStd lam`. -/
theorem nodalPriceDist_const_nodalPriceAvg_le_std [Fintype B] [Nonempty B] (lam : B → ℝ) :
    nodalPriceDist lam (fun _ ↦ nodalPriceAvg lam) ≤ nodalPriceStd lam :=
  (nodalPriceDist_le_sqrt_avg_sq lam (fun _ ↦ nodalPriceAvg lam)).trans_eq (by
    rw [nodalPriceStd_def, nodalPriceVar_def])

end NodalPriceStatistics

/-! ### 2. Direct participant utility and exact welfare–congestion accounting -/

section WelfareCongestionAccounting

variable {B E G L : Type*}

/-- Generator direct utility $u_g(z, \lambda) = p_g \lambda_{k(g)} - (-\pi_g(z))$ under
market allocation `alloc` and nodal prices `lam`, where $-\pi_g$ is generation/commitment cost. -/
def genDirectUtility (net : PowerNetwork B E G L) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ) (g : G) : ℝ :=
  alloc.2.1.pGen g * lam (net.genBus g) -
    (-πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g, alloc.2.2.2.xSu g, alloc.2.2.2.xSd g))

lemma genDirectUtility_def (net : PowerNetwork B E G L) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ) (g : G) :
    genDirectUtility net πG alloc lam g =
      alloc.2.1.pGen g * lam (net.genBus g) -
        (-πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g, alloc.2.2.2.xSu g,
          alloc.2.2.2.xSd g)) := by rfl

@[simp, grind =] lemma genDirectUtility_apply (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (alloc : MarketAllocation E G L) (lam : B → ℝ) (g : G) :
    genDirectUtility net πG alloc lam g =
      alloc.2.1.pGen g * lam (net.genBus g) +
        πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g, alloc.2.2.2.xSu g, alloc.2.2.2.xSd g) := by
  simp only [genDirectUtility, sub_neg_eq_add]

/-- Load direct utility $u_\ell(z, \lambda) = \pi_\ell(p_\ell) - p_\ell \lambda_{k(\ell)}$ under
market allocation `alloc` and nodal prices `lam`. -/
def loadDirectUtility (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ) (l : L) : ℝ :=
  πL l (alloc.2.2.1.pLoad l) - alloc.2.2.1.pLoad l * lam (net.loadBus l)

lemma loadDirectUtility_def (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ) (l : L) :
    loadDirectUtility net πL alloc lam l =
      πL l (alloc.2.2.1.pLoad l) - alloc.2.2.1.pLoad l * lam (net.loadBus l) := by rfl

@[grind =] lemma loadDirectUtility_apply (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ) (l : L) :
    loadDirectUtility net πL alloc lam l =
      πL l (alloc.2.2.1.pLoad l) - alloc.2.2.1.pLoad l * lam (net.loadBus l) := by rfl

/-- System congestion / merchandising surplus
$-\sum_{k \in \mathcal{B}} \lambda_k \sum_{km \in \delta(k)} P_{km}$, measuring net nodal
payments collected by the network operator. -/
def congestionSurplus [Fintype B] [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (lam : B → ℝ) : ℝ :=
  - ∑ k : B, lam k * net.nodalActiveFlow f k

lemma congestionSurplus_def [Fintype B] [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (lam : B → ℝ) :
    congestionSurplus net f lam = - ∑ k : B, lam k * net.nodalActiveFlow f k := by rfl

@[grind =] lemma congestionSurplus_apply [Fintype B] [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) (f : BranchFlow E) (lam : B → ℝ) :
    congestionSurplus net f lam = - ∑ k : B, lam k * net.nodalActiveFlow f k := by rfl

/-- **Exact Market Accounting / Welfare–Congestion Identity**: for any active-power-balanced
allocation `alloc`, total participant direct utility equals `welfareObjective πL πG alloc` plus
the nodal active-flow payment $\sum_{k \in \mathcal{B}} \lambda_k \sum_{km \in \delta(k)}
P_{km}$. -/
theorem sum_directUtility_eq_welfareObjective_add_nodalFlow
    [Fintype B] [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ)
    (hbal : IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1) :
    (∑ l : L, loadDirectUtility net πL alloc lam l) +
        (∑ g : G, genDirectUtility net πG alloc lam g) =
      welfareObjective πL πG alloc + ∑ k : B, lam k * net.nodalActiveFlow alloc.1 k := by
  have hflow : ∑ k : B, lam k * net.nodalActiveFlow alloc.1 k =
      (∑ g : G, alloc.2.1.pGen g * lam (net.genBus g)) -
        (∑ l : L, alloc.2.2.1.pLoad l * lam (net.loadBus l)) := by
    have hbal_mul : ∀ k : B, lam k * net.nodalActiveFlow alloc.1 k =
        (∑ g : G with net.genBus g = k, alloc.2.1.pGen g * lam k) -
          (∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l * lam k) := by
      intro k; rw [(isActivePowerBalance_iff net _ _ _).mp hbal k, mul_sub, Finset.mul_sum,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl fun k _ ↦ hbal_mul k, Finset.sum_sub_distrib]
    have hG : (∑ k : B, ∑ g : G with net.genBus g = k, alloc.2.1.pGen g * lam k) =
        ∑ g : G, alloc.2.1.pGen g * lam (net.genBus g) := by
      simp only [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ ↦ by simp
    have hL : (∑ k : B, ∑ l : L with net.loadBus l = k, alloc.2.2.1.pLoad l * lam k) =
        ∑ l : L, alloc.2.2.1.pLoad l * lam (net.loadBus l) := by
      simp only [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by simp
    rw [hG, hL]
  rw [hflow, welfareObjective_def]
  simp only [loadDirectUtility_apply, genDirectUtility_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- **Welfare decomposition with congestion surplus**: total participant direct utility plus
`congestionSurplus net alloc.1 lam` equals `welfareObjective πL πG alloc` identically under nodal
active power balance. -/
theorem sum_directUtility_add_congestionSurplus_eq_welfareObjective
    [Fintype B] [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ)
    (hbal : IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1) :
    (∑ l : L, loadDirectUtility net πL alloc lam l) +
        (∑ g : G, genDirectUtility net πG alloc lam g) +
        congestionSurplus net alloc.1 lam =
      welfareObjective πL πG alloc := by
  rw [sum_directUtility_eq_welfareObjective_add_nodalFlow net πL πG alloc lam hbal,
    congestionSurplus_def]; ring

/-- Under lossless DC-OPF flows (`f ∈ dcFlowRegion net`) and spatially uniform nodal prices
(`∀ k, lam k = c`), `congestionSurplus net f lam = 0`. -/
theorem congestionSurplus_eq_zero_of_dcFlowRegion_const_price
    [Fintype B] [Fintype E] [DecidableEq B]
    (net : PowerNetwork B E G L) {f : BranchFlow E} (hf : f ∈ dcFlowRegion net)
    (lam : B → ℝ) (c : ℝ) (hconst : ∀ k : B, lam k = c) :
    congestionSurplus net f lam = 0 := by
  rw [congestionSurplus_def]
  have hsum_lam : ∑ k : B, lam k * net.nodalActiveFlow f k =
      c * ∑ k : B, net.nodalActiveFlow f k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hconst k]
  rw [hsum_lam, net.sum_nodalActiveFlow f]
  have hloss : ∑ e : E, (f.pFwd e + f.pRev e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ (dcFlowRegion_lossless_and_zero_reactive hf e).1
  rw [hloss, mul_zero, neg_zero]

/-- When `alloc.1 ∈ dcFlowRegion net` and nodal prices are spatially uniform (`∀ k, lam k = c`),
total participant direct utility equals `welfareObjective πL πG alloc` without any congestion
rent residual. -/
theorem sum_directUtility_eq_welfareObjective_of_dc_const_price
    [Finite B] [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam : B → ℝ) (c : ℝ)
    (hbal : IsActivePowerBalance net alloc.1 alloc.2.1 alloc.2.2.1)
    (hdc : alloc.1 ∈ dcFlowRegion net) (hconst : ∀ k : B, lam k = c) :
    (∑ l : L, loadDirectUtility net πL alloc lam l) +
        (∑ g : G, genDirectUtility net πG alloc lam g) =
      welfareObjective πL πG alloc := by
  cases nonempty_fintype B
  have h := sum_directUtility_add_congestionSurplus_eq_welfareObjective net πL πG alloc lam hbal
  rw [congestionSurplus_eq_zero_of_dcFlowRegion_const_price net hdc lam c hconst, add_zero] at h
  exact h

end WelfareCongestionAccounting

/-! ### 3. Indirect utilities and post-redispatch efficiency metrics (`MWP`, `GLOC`, `LLOC`) -/

section EfficiencyMetricsDefs

variable {B E G L : Type*}

/-- AC-feasible redispatch relation `IsACFeasibleRedispatch net PLInd PGInd z zAC`: the adjusted
allocation `zAC = \phi(z)` lies in `acFlowRegion net`, satisfies nodal active and reactive power
balance, satisfies every individual load and generator feasibility constraint, and preserves the
cleared binary commitment tuple `zAC.2.2.2 = z.2.2.2`. -/
def IsACFeasibleRedispatch [Fintype E] [Fintype G] [Fintype L] [DecidableEq B]
    (net : PowerNetwork B E G L) (PLInd : L → Set (ℝ × ℝ))
    (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ)) (z zAC : MarketAllocation E G L) : Prop :=
  IsWelfareFeasible net (acFlowRegion net) {dL | ∀ l : L, dL l ∈ PLInd l}
      (fun x ↦ {dG | ∀ g : G, dG g ∈ PGInd g (x g)}) zAC ∧
    zAC.2.2.2 = z.2.2.2

@[grind =] lemma isACFeasibleRedispatch_iff [Fintype E] [Fintype G] [Fintype L]
    [DecidableEq B] (net : PowerNetwork B E G L) (PLInd : L → Set (ℝ × ℝ))
    (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ)) (z zAC : MarketAllocation E G L) :
    IsACFeasibleRedispatch net PLInd PGInd z zAC ↔
      IsWelfareFeasible net (acFlowRegion net) {dL | ∀ l : L, dL l ∈ PLInd l}
          (fun x ↦ {dG | ∀ g : G, dG g ∈ PGInd g (x g)}) zAC ∧
        zAC.2.2.2 = z.2.2.2 := Iff.rfl

/-- Individual load indirect utility
$\sup_{(p_\ell, q_\ell) \in \mathcal{P}_\ell} \{\pi_\ell(p_\ell) - p_\ell \lambda_{k(\ell)}\}$
at nodal prices `lam`. -/
noncomputable def loadIndirectUtility (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (lam : B → ℝ) (l : L) : ℝ :=
  sSup ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) '' PLInd l)

lemma loadIndirectUtility_def (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (lam : B → ℝ) (l : L) :
    loadIndirectUtility net πL PLInd lam l =
      sSup ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) '' PLInd l) := by rfl

/-- Local individual generator indirect utility at fixed commitment `x`:
$\sup_{(p_g, q_g) \in \mathcal{P}_g(x_g)} \{p_g \lambda_{k(g)} +
\pi_g(p_g, x_g^{\mathrm{on}}, x_g^{\mathrm{su}}, x_g^{\mathrm{sd}})\}$. -/
noncomputable def genLocalIndirectUtility (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (lam : B → ℝ) (g : G) : ℝ :=
  sSup ((fun pq : ℝ × ℝ ↦
      pq.1 * lam (net.genBus g) + πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) '' PGInd g (x g))

lemma genLocalIndirectUtility_def (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (lam : B → ℝ) (g : G) :
    genLocalIndirectUtility net πG PGInd x lam g =
      sSup ((fun pq : ℝ × ℝ ↦
        pq.1 * lam (net.genBus g) + πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) ''
          PGInd g (x g)) := by rfl

/-- Global individual generator indirect utility optimizing over both binary commitments
$(x_g^{\mathrm{on}}, x_g^{\mathrm{su}}, x_g^{\mathrm{sd}}) \in \{0, 1\}^3$ and dispatch
$(p_g, q_g) \in \mathcal{P}_g(x_g)$. -/
noncomputable def genGlobalIndirectUtility (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (lam : B → ℝ) (g : G) : ℝ :=
  sSup ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
    {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
      (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})

lemma genGlobalIndirectUtility_def (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (lam : B → ℝ) (g : G) :
    genGlobalIndirectUtility net πG PGInd lam g =
      sSup ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
        {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
          (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2}) := by rfl

/-- **Make-whole payments (`MWP`)**: total side-payments required to guarantee non-negative direct
utility for every buyer and seller after redispatch `zAC = \phi(z)`, matching
$\sum_{\tau \in \mathcal{L} \cup \mathcal{G}} [-u_\tau(\phi(z), \lambda)]^+$. -/
def makeWholePayment [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (zAC : MarketAllocation E G L) (lam : B → ℝ) : ℝ :=
  (∑ l : L, max (-loadDirectUtility net πL zAC lam l) 0) +
    (∑ g : G, max (-genDirectUtility net πG zAC lam g) 0)

lemma makeWholePayment_def [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (zAC : MarketAllocation E G L) (lam : B → ℝ) :
    makeWholePayment net πL πG zAC lam =
      (∑ l : L, max (-loadDirectUtility net πL zAC lam l) 0) +
        (∑ g : G, max (-genDirectUtility net πG zAC lam g) 0) := by rfl

@[grind =] lemma makeWholePayment_apply [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (zAC : MarketAllocation E G L) (lam : B → ℝ) :
    makeWholePayment net πL πG zAC lam =
      (∑ l : L, max (-loadDirectUtility net πL zAC lam l) 0) +
        (∑ g : G, max (-genDirectUtility net πG zAC lam g) 0) := by rfl

/-- **Global lost opportunity cost (`GLOC`)**: sum across all loads and generators of the gap
between global indirect utility (allowing commitment changes) and direct utility at `zAC`. -/
noncomputable def globalLostOpportunityCost [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) : ℝ :=
  (∑ l : L, (loadIndirectUtility net πL PLInd lam l - loadDirectUtility net πL zAC lam l)) +
    (∑ g : G, (genGlobalIndirectUtility net πG PGInd lam g - genDirectUtility net πG zAC lam g))

lemma globalLostOpportunityCost_def [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) :
    globalLostOpportunityCost net πL πG PLInd PGInd zAC lam =
      (∑ l : L, (loadIndirectUtility net πL PLInd lam l - loadDirectUtility net πL zAC lam l)) +
        (∑ g : G, (genGlobalIndirectUtility net πG PGInd lam g -
          genDirectUtility net πG zAC lam g)) := by rfl

/-- **Local lost opportunity cost (`LLOC`)**: sum across all loads and generators of the gap
between local indirect utility at fixed commitment `x` and direct utility at `zAC`. -/
noncomputable def localLostOpportunityCost [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (zAC : MarketAllocation E G L) (lam : B → ℝ) : ℝ :=
  (∑ l : L, (loadIndirectUtility net πL PLInd lam l - loadDirectUtility net πL zAC lam l)) +
    (∑ g : G, (genLocalIndirectUtility net πG PGInd x lam g - genDirectUtility net πG zAC lam g))

lemma localLostOpportunityCost_def [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (zAC : MarketAllocation E G L) (lam : B → ℝ) :
    localLostOpportunityCost net πL πG PLInd PGInd x zAC lam =
      (∑ l : L, (loadIndirectUtility net πL PLInd lam l - loadDirectUtility net πL zAC lam l)) +
        (∑ g : G, (genLocalIndirectUtility net πG PGInd x lam g -
          genDirectUtility net πG zAC lam g)) := by rfl

/-- **Redispatch cost (`RDC`)**: total positive direct-utility losses experienced by loads and
generators when moving from the cleared relaxation allocation `z` to the AC-redispatched
allocation `zAC = \phi(z)`, matching
$\sum_{\tau \in \mathcal{L} \cup \mathcal{G}} [u_\tau(z, \lambda) - u_\tau(\phi(z), \lambda)]^+$. -/
def redispatchCost [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (z zAC : MarketAllocation E G L) (lam : B → ℝ) : ℝ :=
  (∑ l : L, max (loadDirectUtility net πL z lam l - loadDirectUtility net πL zAC lam l) 0) +
    (∑ g : G, max (genDirectUtility net πG z lam g - genDirectUtility net πG zAC lam g) 0)

lemma redispatchCost_def [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (z zAC : MarketAllocation E G L) (lam : B → ℝ) :
    redispatchCost net πL πG z zAC lam =
      (∑ l : L, max (loadDirectUtility net πL z lam l - loadDirectUtility net πL zAC lam l) 0) +
        (∑ g : G, max (genDirectUtility net πG z lam g -
          genDirectUtility net πG zAC lam g) 0) := by rfl

@[grind =] lemma redispatchCost_apply [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (z zAC : MarketAllocation E G L) (lam : B → ℝ) :
    redispatchCost net πL πG z zAC lam =
      (∑ l : L, max (loadDirectUtility net πL z lam l - loadDirectUtility net πL zAC lam l) 0) +
        (∑ g : G, max (genDirectUtility net πG z lam g -
          genDirectUtility net πG zAC lam g) 0) := by rfl

end EfficiencyMetricsDefs

/-! ### 4. Dominance hierarchy, competitive equilibrium, uplift witness, and stability bounds -/

section EfficiencyMetricTheorems

variable {B E G L : Type*}

/-- Nonnegativity of `makeWholePayment`. -/
theorem makeWholePayment_nonneg [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (zAC : MarketAllocation E G L) (lam : B → ℝ) :
    0 ≤ makeWholePayment net πL πG zAC lam := by
  rw [makeWholePayment_def net]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)

/-- Nonnegativity of `redispatchCost`. -/
theorem redispatchCost_nonneg [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (z zAC : MarketAllocation E G L) (lam : B → ℝ) :
    0 ≤ redispatchCost net πL πG z zAC lam := by
  rw [redispatchCost_def net]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)

/-- When no redispatch adjustment is needed (`zAC = z`), `redispatchCost` vanishes identically. -/
theorem redispatchCost_self [Fintype G] [Fintype L] (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (z : MarketAllocation E G L) (lam : B → ℝ) :
    redispatchCost net πL πG z z lam = 0 := by simp [redispatchCost_def net]

/-- Individual load direct utility never exceeds `loadIndirectUtility` when the load dispatch is
feasible and its indirect utility image is bounded above. -/
theorem loadDirectUtility_le_loadIndirectUtility (net : PowerNetwork B E G L)
    (πL : L → ℝ → ℝ) (PLInd : L → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) (l : L) (hl : zAC.2.2.1 l ∈ PLInd l)
    (hbdd : BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) '' PLInd l)) :
    loadDirectUtility net πL zAC lam l ≤ loadIndirectUtility net πL PLInd lam l := by
  rw [loadDirectUtility_def, loadIndirectUtility_def]; exact le_csSup hbdd ⟨zAC.2.2.1 l, hl, rfl⟩

/-- Individual generator direct utility never exceeds `genLocalIndirectUtility` when the dispatch
is feasible at `x = zAC.2.2.2` and its local indirect utility image is bounded above. -/
theorem genDirectUtility_le_genLocalIndirectUtility (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) (g : G) (hg : zAC.2.1 g ∈ PGInd g (zAC.2.2.2 g))
    (hbdd : BddAbove ((fun pq : ℝ × ℝ ↦ pq.1 * lam (net.genBus g) +
      πG g (pq.1, zAC.2.2.2.xOn g, zAC.2.2.2.xSu g, zAC.2.2.2.xSd g)) '' PGInd g (zAC.2.2.2 g))) :
    genDirectUtility net πG zAC lam g ≤
      genLocalIndirectUtility net πG PGInd zAC.2.2.2 lam g := by
  rw [genDirectUtility_apply, genLocalIndirectUtility_def]; exact le_csSup hbdd ⟨zAC.2.1 g, hg, rfl⟩

/-- **Local vs. global indirect utility dominance**: for any binary commitment `x`,
`genLocalIndirectUtility net πG PGInd x lam g ≤ genGlobalIndirectUtility net πG PGInd lam g`
provided `PGInd g (x g)` is nonempty and the global utility set is bounded above. -/
theorem genLocalIndirectUtility_le_genGlobalIndirectUtility (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (lam : B → ℝ) (g : G)
    (hx : IsBinaryCommitment x) (hne : (PGInd g (x g)).Nonempty)
    (hbdd : BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
      {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
        (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    genLocalIndirectUtility net πG PGInd x lam g ≤
      genGlobalIndirectUtility net πG PGInd lam g := by
  rw [genLocalIndirectUtility_def, genGlobalIndirectUtility_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨pq, hpq, rfl⟩
  refine le_csSup hbdd ⟨(pq, x g), ⟨?_, hpq⟩, rfl⟩
  have hbin := (isBinaryCommitment_iff x).mp hx g; exact ⟨hbin.1, hbin.2.1, hbin.2.2⟩

/-- Individual generator direct utility never exceeds `genGlobalIndirectUtility` when `zAC` has a
binary, feasible commitment and dispatch and the global utility image is bounded above. -/
theorem genDirectUtility_le_genGlobalIndirectUtility (net : PowerNetwork B E G L)
    (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) (g : G)
    (hx : IsBinaryCommitment zAC.2.2.2) (hg : zAC.2.1 g ∈ PGInd g (zAC.2.2.2 g))
    (hbdd : BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
      {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
        (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    genDirectUtility net πG zAC lam g ≤ genGlobalIndirectUtility net πG PGInd lam g := by
  rw [genDirectUtility_apply, genGlobalIndirectUtility_def]
  refine le_csSup hbdd ⟨(zAC.2.1 g, zAC.2.2.2 g), ⟨?_, hg⟩, rfl⟩
  have hbin := (isBinaryCommitment_iff zAC.2.2.2).mp hx g; exact ⟨hbin.1, hbin.2.1, hbin.2.2⟩

/-- **Nonnegativity of `LLOC`**: for any individually feasible allocation `zAC` with commitment
`x = zAC.2.2.2` and bounded-above indirect utilities, `0 ≤ localLostOpportunityCost`. -/
theorem localLostOpportunityCost_nonneg [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ)
    (hL : ∀ l : L, zAC.2.2.1 l ∈ PLInd l) (hG : ∀ g : G, zAC.2.1 g ∈ PGInd g (zAC.2.2.2 g))
    (hbddL : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) '' PLInd l))
    (hbddG : ∀ g : G,
      BddAbove ((fun pq : ℝ × ℝ ↦ pq.1 * lam (net.genBus g) +
        πG g (pq.1, zAC.2.2.2.xOn g, zAC.2.2.2.xSu g, zAC.2.2.2.xSd g)) '' PGInd g (zAC.2.2.2 g))) :
    0 ≤ localLostOpportunityCost net πL πG PLInd PGInd zAC.2.2.2 zAC lam := by
  rw [localLostOpportunityCost_def]
  exact add_nonneg
    (Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr
      (loadDirectUtility_le_loadIndirectUtility net πL PLInd zAC lam l (hL l) (hbddL l)))
    (Finset.sum_nonneg fun g _ ↦ sub_nonneg.mpr
      (genDirectUtility_le_genLocalIndirectUtility net πG PGInd zAC lam g (hG g) (hbddG g)))

/-- **Nonnegativity of `GLOC`**: for any binary-committed, individually feasible allocation `zAC`
with bounded-above global indirect utilities, `0 ≤ globalLostOpportunityCost`. -/
theorem globalLostOpportunityCost_nonneg [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) (hx : IsBinaryCommitment zAC.2.2.2)
    (hL : ∀ l : L, zAC.2.2.1 l ∈ PLInd l) (hG : ∀ g : G, zAC.2.1 g ∈ PGInd g (zAC.2.2.2 g))
    (hbddL : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) '' PLInd l))
    (hbddG : ∀ g : G,
      BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
        {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
          (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    0 ≤ globalLostOpportunityCost net πL πG PLInd PGInd zAC lam := by
  rw [globalLostOpportunityCost_def]
  exact add_nonneg
    (Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr
      (loadDirectUtility_le_loadIndirectUtility net πL PLInd zAC lam l (hL l) (hbddL l)))
    (Finset.sum_nonneg fun g _ ↦ sub_nonneg.mpr
      (genDirectUtility_le_genGlobalIndirectUtility net πG PGInd zAC lam g hx (hG g) (hbddG g)))

/-- **Dominance `LLOC ≤ GLOC`**: fixing generator commitments cannot exceed global indirect
utility, so `localLostOpportunityCost ≤ globalLostOpportunityCost` whenever `x` is binary,
each `PGInd g (x g)` is nonempty, and global indirect utilities are bounded above. -/
theorem localLostOpportunityCost_le_globalLostOpportunityCost [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (zAC : MarketAllocation E G L) (lam : B → ℝ)
    (hx : IsBinaryCommitment x) (hneG : ∀ g : G, (PGInd g (x g)).Nonempty)
    (hbddG : ∀ g : G,
      BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
        {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
          (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    localLostOpportunityCost net πL πG PLInd PGInd x zAC lam ≤
      globalLostOpportunityCost net πL πG PLInd PGInd zAC lam := by
  simp only [localLostOpportunityCost_def, globalLostOpportunityCost_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun g _ ↦ sub_le_sub_right ?_ _)
  exact genLocalIndirectUtility_le_genGlobalIndirectUtility net πG PGInd x lam g hx (hneG g)
    (hbddG g)

/-- **Dominance `MWP ≤ GLOC`**: when every load has a non-negative-utility shut-off option
`(0, 0) ∈ PLInd l` and every generator has a non-negative-utility offline option
`(0, 0) ∈ PGInd g (0, 0, 0)`, make-whole payments never exceed global lost opportunity costs on
any binary-committed, individually feasible allocation `zAC`. -/
theorem makeWholePayment_le_globalLostOpportunityCost [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam : B → ℝ) (hx : IsBinaryCommitment zAC.2.2.2)
    (hL : ∀ l : L, zAC.2.2.1 l ∈ PLInd l) (hG : ∀ g : G, zAC.2.1 g ∈ PGInd g (zAC.2.2.2 g))
    (h0L : ∀ l : L, (0, 0) ∈ PLInd l ∧ 0 ≤ πL l 0)
    (h0G : ∀ g : G, (0, 0) ∈ PGInd g (0, 0, 0) ∧ 0 ≤ πG g (0, 0, 0, 0))
    (hbddL : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) '' PLInd l))
    (hbddG : ∀ g : G,
      BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
        {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
          (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    makeWholePayment net πL πG zAC lam ≤
      globalLostOpportunityCost net πL πG PLInd PGInd zAC lam := by
  simp only [makeWholePayment_def, globalLostOpportunityCost_def]
  refine add_le_add (Finset.sum_le_sum fun l _ ↦ ?_) (Finset.sum_le_sum fun g _ ↦ ?_)
  · have h_ind_nonneg : 0 ≤ loadIndirectUtility net πL PLInd lam l := by
      rw [loadIndirectUtility_def]
      have h0_eq : (fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam (net.loadBus l)) (0, 0) =
          πL l 0 := by ring
      exact (h0L l).2.trans (h0_eq ▸ le_csSup (hbddL l) ⟨(0, 0), (h0L l).1, rfl⟩)
    have h_dir_le := loadDirectUtility_le_loadIndirectUtility net πL PLInd zAC lam l
      (hL l) (hbddL l)
    exact max_le (by linarith) (by linarith)
  · have h_ind_nonneg : 0 ≤ genGlobalIndirectUtility net πG PGInd lam g := by
      rw [genGlobalIndirectUtility_def]
      have h0_eq : (fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2))
          ((0, 0), 0, 0, 0) = πG g (0, 0, 0, 0) := by ring
      refine (h0G g).2.trans (h0_eq ▸ ?_)
      exact le_csSup (hbddG g) ⟨((0, 0), (0, 0, 0)),
        ⟨⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩, (h0G g).1⟩, rfl⟩
    have h_dir_le := genDirectUtility_le_genGlobalIndirectUtility net πG PGInd zAC lam g hx
      (hG g) (hbddG g)
    exact max_le (by linarith) (by linarith)

/-- **Competitive equilibrium at fixed commitments**: if `z` individually maximizes each load's
and fixed-commitment generator's utility at prices `lam` and requires no AC-feasibility redispatch
(`zAC = z`), then both `localLostOpportunityCost` and `redispatchCost` vanish. -/
theorem localLostOpportunityCost_eq_zero_of_equilibrium [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (z : MarketAllocation E G L) (lam : B → ℝ)
    (hL : ∀ l : L, z.2.2.1 l ∈ PLInd l) (hG : ∀ g : G, z.2.1 g ∈ PGInd g (z.2.2.2 g))
    (hmaxL : ∀ l : L, ∀ pq ∈ PLInd l,
      πL l pq.1 - pq.1 * lam (net.loadBus l) ≤ loadDirectUtility net πL z lam l)
    (hmaxG : ∀ g : G, ∀ pq ∈ PGInd g (z.2.2.2 g),
      pq.1 * lam (net.genBus g) +
          πG g (pq.1, z.2.2.2.xOn g, z.2.2.2.xSu g, z.2.2.2.xSd g) ≤
        genDirectUtility net πG z lam g) :
    localLostOpportunityCost net πL πG PLInd PGInd z.2.2.2 z lam = 0 ∧
      redispatchCost net πL πG z z lam = 0 := by
  have hlocL : ∀ l : L, loadIndirectUtility net πL PLInd lam l = loadDirectUtility net πL z lam l :=
    fun l ↦ le_antisymm
      (csSup_le ⟨_, ⟨z.2.2.1 l, hL l, rfl⟩⟩ (by rintro _ ⟨pq, hpq, rfl⟩; exact hmaxL l pq hpq))
      (le_csSup ⟨_, by rintro _ ⟨pq, hpq, rfl⟩; exact hmaxL l pq hpq⟩ ⟨z.2.2.1 l, hL l, rfl⟩)
  have hlocG : ∀ g : G,
      genLocalIndirectUtility net πG PGInd z.2.2.2 lam g = genDirectUtility net πG z lam g :=
    fun g ↦ le_antisymm
      (csSup_le ⟨_, ⟨z.2.1 g, hG g, rfl⟩⟩ (by rintro _ ⟨pq, hpq, rfl⟩; exact hmaxG g pq hpq))
      (le_csSup ⟨_, by rintro _ ⟨pq, hpq, rfl⟩; exact hmaxG g pq hpq⟩
        ⟨z.2.1 g, hG g, by rw [genDirectUtility_apply]; rfl⟩)
  refine ⟨?_, redispatchCost_self net πL πG z lam⟩
  simp [localLostOpportunityCost_def, hlocL, hlocG]

private lemma sum_sub_le_sum_sub_add_max {ι : Type*} [Fintype ι] (uInd uDirAC uDir : ι → ℝ) :
    ∑ i : ι, (uInd i - uDirAC i) ≤
      (∑ i : ι, (uInd i - uDir i)) + ∑ i : ι, max (uDir i - uDirAC i) 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by linarith [le_max_left (uDir i - uDirAC i) 0]

/-- **Perturbation bound for `LLOC` under redispatch**:
`localLostOpportunityCost ≤ localLostOpportunityCost ... z + redispatchCost ... z zAC`. -/
theorem localLostOpportunityCost_redispatch_le [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (z zAC : MarketAllocation E G L) (lam : B → ℝ) :
    localLostOpportunityCost net πL πG PLInd PGInd x zAC lam ≤
      localLostOpportunityCost net πL πG PLInd PGInd x z lam +
        redispatchCost net πL πG z zAC lam := by
  simp only [localLostOpportunityCost_def, redispatchCost_def]
  have hL := sum_sub_le_sum_sub_add_max (loadIndirectUtility net πL PLInd lam)
    (loadDirectUtility net πL zAC lam) (loadDirectUtility net πL z lam)
  have hG := sum_sub_le_sum_sub_add_max (genLocalIndirectUtility net πG PGInd x lam)
    (genDirectUtility net πG zAC lam) (genDirectUtility net πG z lam)
  linarith

/-- **Perturbation bound for `GLOC` under redispatch**:
`globalLostOpportunityCost ≤ globalLostOpportunityCost ... z + redispatchCost ... z zAC`. -/
theorem globalLostOpportunityCost_redispatch_le [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (z zAC : MarketAllocation E G L) (lam : B → ℝ) :
    globalLostOpportunityCost net πL πG PLInd PGInd zAC lam ≤
      globalLostOpportunityCost net πL πG PLInd PGInd z lam +
        redispatchCost net πL πG z zAC lam := by
  simp only [globalLostOpportunityCost_def, redispatchCost_def]
  have hL := sum_sub_le_sum_sub_add_max (loadIndirectUtility net πL PLInd lam)
    (loadDirectUtility net πL zAC lam) (loadDirectUtility net πL z lam)
  have hG := sum_sub_le_sum_sub_add_max (genGlobalIndirectUtility net πG PGInd lam)
    (genDirectUtility net πG zAC lam) (genDirectUtility net πG z lam)
  linarith

/-! ### 5. Lipschitz stability of efficiency metrics in nodal price distance `δ` -/

section LipschitzStability

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma abs_sSup_image_sub_le {α : Type*} {S : Set α} (hne : S.Nonempty)
    (f g : α → ℝ) (hbddf : BddAbove (f '' S)) (hbddg : BddAbove (g '' S))
    {M : ℝ} (hdiff : ∀ a ∈ S, |f a - g a| ≤ M) : |sSup (f '' S) - sSup (g '' S)| ≤ M := by
  have hfg : sSup (f '' S) ≤ sSup (g '' S) + M := csSup_le (hne.image f) (by
    rintro _ ⟨a, ha, rfl⟩
    have hga := le_csSup hbddg ⟨a, ha, rfl⟩; have hba := (abs_le.mp (hdiff a ha)).2; linarith)
  have hgf : sSup (g '' S) ≤ sSup (f '' S) + M := csSup_le (hne.image g) (by
    rintro _ ⟨a, ha, rfl⟩
    have hfa := le_csSup hbddf ⟨a, ha, rfl⟩; have hab := (abs_le.mp (hdiff a ha)).1; linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_price_at_le_card_mul_dist [Fintype B] [Nonempty B]
    (lam₁ lam₂ : B → ℝ) (k : B) :
    |lam₁ k - lam₂ k| ≤ (Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂ := by
  rw [← sum_abs_sub_eq_card_mul_nodalPriceDist lam₁ lam₂]
  exact Finset.single_le_sum (fun b _ ↦ abs_nonneg (lam₁ b - lam₂ b)) (Finset.mem_univ k)

private lemma abs_loadDirectUtility_sub_le [Fintype B] [Nonempty B]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam₁ lam₂ : B → ℝ) (l : L)
    {Pmax : ℝ} (hp : |alloc.2.2.1.pLoad l| ≤ Pmax) :
    |loadDirectUtility net πL alloc lam₁ l - loadDirectUtility net πL alloc lam₂ l| ≤
      Pmax * ((Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂) := by
  simp only [loadDirectUtility_apply]
  have heq : (πL l (alloc.2.2.1.pLoad l) - alloc.2.2.1.pLoad l * lam₁ (net.loadBus l)) -
      (πL l (alloc.2.2.1.pLoad l) - alloc.2.2.1.pLoad l * lam₂ (net.loadBus l)) =
      -(alloc.2.2.1.pLoad l * (lam₁ (net.loadBus l) - lam₂ (net.loadBus l))) := by ring
  rw [heq, abs_neg, abs_mul]
  exact mul_le_mul hp (abs_price_at_le_card_mul_dist lam₁ lam₂ (net.loadBus l))
    (abs_nonneg _) ((abs_nonneg _).trans hp)

private lemma abs_genDirectUtility_sub_le [Fintype B] [Nonempty B]
    (net : PowerNetwork B E G L) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (alloc : MarketAllocation E G L) (lam₁ lam₂ : B → ℝ) (g : G)
    {Pmax : ℝ} (hp : |alloc.2.1.pGen g| ≤ Pmax) :
    |genDirectUtility net πG alloc lam₁ g - genDirectUtility net πG alloc lam₂ g| ≤
      Pmax * ((Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂) := by
  simp only [genDirectUtility_apply]
  have heq : (alloc.2.1.pGen g * lam₁ (net.genBus g) +
        πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g, alloc.2.2.2.xSu g, alloc.2.2.2.xSd g)) -
      (alloc.2.1.pGen g * lam₂ (net.genBus g) +
        πG g (alloc.2.1.pGen g, alloc.2.2.2.xOn g, alloc.2.2.2.xSu g, alloc.2.2.2.xSd g)) =
      alloc.2.1.pGen g * (lam₁ (net.genBus g) - lam₂ (net.genBus g)) := by ring
  rw [heq, abs_mul]
  exact mul_le_mul hp (abs_price_at_le_card_mul_dist lam₁ lam₂ (net.genBus g))
    (abs_nonneg _) ((abs_nonneg _).trans hp)

private lemma abs_loadIndirectUtility_sub_le [Fintype B] [Nonempty B]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (PLInd : L → Set (ℝ × ℝ))
    (lam₁ lam₂ : B → ℝ) (l : L) {Pmax : ℝ}
    (hne : (PLInd l).Nonempty) (hp : ∀ pq ∈ PLInd l, |pq.1| ≤ Pmax)
    (hbdd₁ : BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam₁ (net.loadBus l)) '' PLInd l))
    (hbdd₂ : BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam₂ (net.loadBus l)) '' PLInd l)) :
    |loadIndirectUtility net πL PLInd lam₁ l - loadIndirectUtility net πL PLInd lam₂ l| ≤
      Pmax * ((Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂) := by
  simp only [loadIndirectUtility_def]
  refine abs_sSup_image_sub_le hne _ _ hbdd₁ hbdd₂ fun pq hpq ↦ ?_
  have heq : (πL l pq.1 - pq.1 * lam₁ (net.loadBus l)) -
      (πL l pq.1 - pq.1 * lam₂ (net.loadBus l)) =
      -(pq.1 * (lam₁ (net.loadBus l) - lam₂ (net.loadBus l))) := by ring
  rw [heq, abs_neg, abs_mul]
  exact mul_le_mul (hp pq hpq) (abs_price_at_le_card_mul_dist lam₁ lam₂ (net.loadBus l))
    (abs_nonneg _) ((abs_nonneg pq.1).trans (hp pq hpq))

private lemma abs_genLocalIndirectUtility_sub_le [Fintype B] [Nonempty B]
    (net : PowerNetwork B E G L) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ)) (x : GenCommitment G)
    (lam₁ lam₂ : B → ℝ) (g : G) {Pmax : ℝ}
    (hne : (PGInd g (x g)).Nonempty) (hp : ∀ pq ∈ PGInd g (x g), |pq.1| ≤ Pmax)
    (hbdd₁ : BddAbove ((fun pq : ℝ × ℝ ↦ pq.1 * lam₁ (net.genBus g) +
      πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) '' PGInd g (x g)))
    (hbdd₂ : BddAbove ((fun pq : ℝ × ℝ ↦ pq.1 * lam₂ (net.genBus g) +
      πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) '' PGInd g (x g))) :
    |genLocalIndirectUtility net πG PGInd x lam₁ g -
        genLocalIndirectUtility net πG PGInd x lam₂ g| ≤
      Pmax * ((Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂) := by
  simp only [genLocalIndirectUtility_def]
  refine abs_sSup_image_sub_le hne _ _ hbdd₁ hbdd₂ fun pq hpq ↦ ?_
  have heq : (pq.1 * lam₁ (net.genBus g) + πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) -
      (pq.1 * lam₂ (net.genBus g) + πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) =
      pq.1 * (lam₁ (net.genBus g) - lam₂ (net.genBus g)) := by ring
  rw [heq, abs_mul]
  exact mul_le_mul (hp pq hpq) (abs_price_at_le_card_mul_dist lam₁ lam₂ (net.genBus g))
    (abs_nonneg _) ((abs_nonneg pq.1).trans (hp pq hpq))

private lemma abs_genGlobalIndirectUtility_sub_le [Fintype B] [Nonempty B]
    (net : PowerNetwork B E G L) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ)) (lam₁ lam₂ : B → ℝ) (g : G) {Pmax : ℝ}
    (hne : ({p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧
      (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧ (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2}).Nonempty)
    (hp : ∀ x : ℝ × ℝ × ℝ,
      ((x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧ (x.2.2 = 0 ∨ x.2.2 = 1)) →
      ∀ pq ∈ PGInd g x, |pq.1| ≤ Pmax)
    (hbdd₁ : BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        p.1.1 * lam₁ (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
      {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
        (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2}))
    (hbdd₂ : BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        p.1.1 * lam₂ (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
      {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
        (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    |genGlobalIndirectUtility net πG PGInd lam₁ g -
        genGlobalIndirectUtility net πG PGInd lam₂ g| ≤
      Pmax * ((Fintype.card B : ℝ) * nodalPriceDist lam₁ lam₂) := by
  simp only [genGlobalIndirectUtility_def]
  refine abs_sSup_image_sub_le hne _ _ hbdd₁ hbdd₂ fun p hp_mem ↦ ?_
  have heq : (p.1.1 * lam₁ (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) -
      (p.1.1 * lam₂ (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) =
      p.1.1 * (lam₁ (net.genBus g) - lam₂ (net.genBus g)) := by ring
  rw [heq, abs_mul]
  have hp1 := hp p.2 hp_mem.1 p.1 hp_mem.2
  exact mul_le_mul hp1 (abs_price_at_le_card_mul_dist lam₁ lam₂ (net.genBus g))
    (abs_nonneg _) ((abs_nonneg p.1.1).trans hp1)

private lemma abs_sum_max_zero_sub_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) {M : ℝ}
    (h : ∀ i : ι, |a i - b i| ≤ M) :
    |∑ i : ι, (max (a i) 0 - max (b i) 0)| ≤ (Fintype.card ι : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), |max (a i) 0 - max (b i) 0| ≤ M :=
    fun i _ ↦ (abs_max_zero_sub_max_zero_le _ _).trans (h i)
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

private lemma abs_sum_sub_diff_le {ι : Type*} [Fintype ι] (f₁ f₂ g₁ g₂ : ι → ℝ) {M : ℝ}
    (hf : ∀ i : ι, |f₁ i - f₂ i| ≤ M) (hg : ∀ i : ι, |g₁ i - g₂ i| ≤ M) :
    |∑ i : ι, ((f₁ i - g₁ i) - (f₂ i - g₂ i))| ≤ (Fintype.card ι : ℝ) * (2 * M) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), |(f₁ i - g₁ i) - (f₂ i - g₂ i)| ≤ 2 * M := by
    intro i _
    have hre : (f₁ i - g₁ i) - (f₂ i - g₂ i) = (f₁ i - f₂ i) - (g₁ i - g₂ i) := by ring
    rw [hre]
    exact (abs_sub _ _).trans (by linarith [hf i, hg i])
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

private lemma abs_sum_max_diff_le {ι : Type*} [Fintype ι] (f₁ f₂ g₁ g₂ : ι → ℝ) {M : ℝ}
    (hf : ∀ i : ι, |f₁ i - f₂ i| ≤ M) (hg : ∀ i : ι, |g₁ i - g₂ i| ≤ M) :
    |∑ i : ι, (max (f₁ i - g₁ i) 0 - max (f₂ i - g₂ i) 0)| ≤ (Fintype.card ι : ℝ) * (2 * M) := by
  refine abs_sum_max_zero_sub_le (fun i ↦ f₁ i - g₁ i) (fun i ↦ f₂ i - g₂ i) fun i ↦ ?_
  have hre : (f₁ i - g₁ i) - (f₂ i - g₂ i) = (f₁ i - f₂ i) - (g₁ i - g₂ i) := by ring
  rw [hre]
  exact (abs_sub _ _).trans (by linarith [hf i, hg i])

/-- **Lipschitz stability of `MWP` in `nodalPriceDist` ($\delta$)**: under active dispatch bounds
`|p_l| ≤ Pmax` and `|p_g| ≤ Pmax`, changing nodal prices from `lam₁` to `lam₂` changes
`makeWholePayment` by at most
`((Fintype.card L + Fintype.card G : ℝ) * Pmax * Fintype.card B) * nodalPriceDist lam₁ lam₂`. -/
theorem abs_makeWholePayment_sub_le [Fintype B] [Nonempty B] [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (zAC : MarketAllocation E G L) (lam₁ lam₂ : B → ℝ) {Pmax : ℝ}
    (hL : ∀ l : L, |zAC.2.2.1.pLoad l| ≤ Pmax) (hG : ∀ g : G, |zAC.2.1.pGen g| ≤ Pmax) :
    |makeWholePayment net πL πG zAC lam₁ - makeWholePayment net πL πG zAC lam₂| ≤
      ((Fintype.card L + Fintype.card G : ℝ) * Pmax * (Fintype.card B : ℝ)) *
        nodalPriceDist lam₁ lam₂ := by
  simp only [makeWholePayment_def]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hL_sum := abs_sum_max_zero_sub_le (fun l ↦ -loadDirectUtility net πL zAC lam₁ l)
    (fun l ↦ -loadDirectUtility net πL zAC lam₂ l) fun l ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_loadDirectUtility_sub_le net πL zAC lam₁ lam₂ l (hL l)
  have hG_sum := abs_sum_max_zero_sub_le (fun g ↦ -genDirectUtility net πG zAC lam₁ g)
    (fun g ↦ -genDirectUtility net πG zAC lam₂ g) fun g ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_genDirectUtility_sub_le net πG zAC lam₁ lam₂ g (hG g)
  exact (abs_add_le _ _).trans ((add_le_add hL_sum hG_sum).trans_eq (by ring))

/-- **Lipschitz stability of `RDC` in `nodalPriceDist` ($\delta$)**: under active dispatch bounds
`|p| ≤ Pmax` on both `z` and `zAC`, changing nodal prices from `lam₁` to `lam₂` changes
`redispatchCost` by at most
`(2 * (Fintype.card L + Fintype.card G : ℝ) * Pmax * Fintype.card B) * nodalPriceDist lam₁ lam₂`. -/
theorem abs_redispatchCost_sub_le [Fintype B] [Nonempty B] [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (z zAC : MarketAllocation E G L) (lam₁ lam₂ : B → ℝ) {Pmax : ℝ}
    (hLz : ∀ l : L, |z.2.2.1.pLoad l| ≤ Pmax) (hLac : ∀ l : L, |zAC.2.2.1.pLoad l| ≤ Pmax)
    (hGz : ∀ g : G, |z.2.1.pGen g| ≤ Pmax) (hGac : ∀ g : G, |zAC.2.1.pGen g| ≤ Pmax) :
    |redispatchCost net πL πG z zAC lam₁ - redispatchCost net πL πG z zAC lam₂| ≤
      (2 * (Fintype.card L + Fintype.card G : ℝ) * Pmax * (Fintype.card B : ℝ)) *
        nodalPriceDist lam₁ lam₂ := by
  simp only [redispatchCost_def]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hL_sum := abs_sum_max_diff_le
    (loadDirectUtility net πL z lam₁) (loadDirectUtility net πL z lam₂)
    (loadDirectUtility net πL zAC lam₁) (loadDirectUtility net πL zAC lam₂)
    (fun l ↦ abs_loadDirectUtility_sub_le net πL z lam₁ lam₂ l (hLz l))
    (fun l ↦ abs_loadDirectUtility_sub_le net πL zAC lam₁ lam₂ l (hLac l))
  have hG_sum := abs_sum_max_diff_le
    (genDirectUtility net πG z lam₁) (genDirectUtility net πG z lam₂)
    (genDirectUtility net πG zAC lam₁) (genDirectUtility net πG zAC lam₂)
    (fun g ↦ abs_genDirectUtility_sub_le net πG z lam₁ lam₂ g (hGz g))
    (fun g ↦ abs_genDirectUtility_sub_le net πG zAC lam₁ lam₂ g (hGac g))
  exact (abs_add_le _ _).trans ((add_le_add hL_sum hG_sum).trans_eq (by ring))

/-- **Lipschitz stability of `LLOC` in `nodalPriceDist` ($\delta$)**: under active dispatch bounds
`|p| ≤ Pmax` on `PLInd`, `PGInd`, and `zAC`, changing nodal prices from `lam₁` to `lam₂` changes
`localLostOpportunityCost` by at most
`(2 * (Fintype.card L + Fintype.card G : ℝ) * Pmax * Fintype.card B) * nodalPriceDist lam₁ lam₂`. -/
theorem abs_localLostOpportunityCost_sub_le [Fintype B] [Nonempty B] [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (x : GenCommitment G) (zAC : MarketAllocation E G L) (lam₁ lam₂ : B → ℝ) {Pmax : ℝ}
    (hneL : ∀ l : L, (PLInd l).Nonempty)
    (hneG : ∀ g : G, (PGInd g (x g)).Nonempty)
    (hpPL : ∀ l : L, ∀ pq ∈ PLInd l, |pq.1| ≤ Pmax)
    (hpPG : ∀ g : G, ∀ pq ∈ PGInd g (x g), |pq.1| ≤ Pmax)
    (hLac : ∀ l : L, |zAC.2.2.1.pLoad l| ≤ Pmax) (hGac : ∀ g : G, |zAC.2.1.pGen g| ≤ Pmax)
    (hbddL₁ : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam₁ (net.loadBus l)) '' PLInd l))
    (hbddL₂ : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam₂ (net.loadBus l)) '' PLInd l))
    (hbddG₁ : ∀ g : G,
      BddAbove ((fun pq : ℝ × ℝ ↦ pq.1 * lam₁ (net.genBus g) +
        πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) '' PGInd g (x g)))
    (hbddG₂ : ∀ g : G,
      BddAbove ((fun pq : ℝ × ℝ ↦ pq.1 * lam₂ (net.genBus g) +
        πG g (pq.1, x.xOn g, x.xSu g, x.xSd g)) '' PGInd g (x g))) :
    |localLostOpportunityCost net πL πG PLInd PGInd x zAC lam₁ -
        localLostOpportunityCost net πL πG PLInd PGInd x zAC lam₂| ≤
      (2 * (Fintype.card L + Fintype.card G : ℝ) * Pmax * (Fintype.card B : ℝ)) *
        nodalPriceDist lam₁ lam₂ := by
  simp only [localLostOpportunityCost_def]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hL_sum := abs_sum_sub_diff_le
    (loadIndirectUtility net πL PLInd lam₁) (loadIndirectUtility net πL PLInd lam₂)
    (loadDirectUtility net πL zAC lam₁) (loadDirectUtility net πL zAC lam₂)
    (fun l ↦ abs_loadIndirectUtility_sub_le net πL PLInd lam₁ lam₂ l
      (hneL l) (hpPL l) (hbddL₁ l) (hbddL₂ l))
    (fun l ↦ abs_loadDirectUtility_sub_le net πL zAC lam₁ lam₂ l (hLac l))
  have hG_sum := abs_sum_sub_diff_le
    (genLocalIndirectUtility net πG PGInd x lam₁) (genLocalIndirectUtility net πG PGInd x lam₂)
    (genDirectUtility net πG zAC lam₁) (genDirectUtility net πG zAC lam₂)
    (fun g ↦ abs_genLocalIndirectUtility_sub_le net πG PGInd x lam₁ lam₂ g
      (hneG g) (hpPG g) (hbddG₁ g) (hbddG₂ g))
    (fun g ↦ abs_genDirectUtility_sub_le net πG zAC lam₁ lam₂ g (hGac g))
  exact (abs_add_le _ _).trans ((add_le_add hL_sum hG_sum).trans_eq (by ring))

/-- **Lipschitz stability of `GLOC` in `nodalPriceDist` ($\delta$)**: under active dispatch bounds
`|p| ≤ Pmax` on `PLInd`, `PGInd` across all binary commitments, and `zAC`, changing nodal prices
from `lam₁` to `lam₂` changes `globalLostOpportunityCost` by at most
`(2 * (Fintype.card L + Fintype.card G : ℝ) * Pmax * Fintype.card B) * nodalPriceDist lam₁ lam₂`. -/
theorem abs_globalLostOpportunityCost_sub_le [Fintype B] [Nonempty B] [Fintype G] [Fintype L]
    (net : PowerNetwork B E G L) (πL : L → ℝ → ℝ) (πG : G → ℝ × ℝ × ℝ × ℝ → ℝ)
    (PLInd : L → Set (ℝ × ℝ)) (PGInd : G → ℝ × ℝ × ℝ → Set (ℝ × ℝ))
    (zAC : MarketAllocation E G L) (lam₁ lam₂ : B → ℝ) {Pmax : ℝ}
    (hneL : ∀ l : L, (PLInd l).Nonempty)
    (hneG : ∀ g : G, ({p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧
      (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧ (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧
      p.1 ∈ PGInd g p.2}).Nonempty)
    (hpPL : ∀ l : L, ∀ pq ∈ PLInd l, |pq.1| ≤ Pmax)
    (hpPG : ∀ g : G, ∀ x : ℝ × ℝ × ℝ,
      ((x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧ (x.2.2 = 0 ∨ x.2.2 = 1)) →
      ∀ pq ∈ PGInd g x, |pq.1| ≤ Pmax)
    (hLac : ∀ l : L, |zAC.2.2.1.pLoad l| ≤ Pmax) (hGac : ∀ g : G, |zAC.2.1.pGen g| ≤ Pmax)
    (hbddL₁ : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam₁ (net.loadBus l)) '' PLInd l))
    (hbddL₂ : ∀ l : L,
      BddAbove ((fun pq : ℝ × ℝ ↦ πL l pq.1 - pq.1 * lam₂ (net.loadBus l)) '' PLInd l))
    (hbddG₁ : ∀ g : G,
      BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam₁ (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
        {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
          (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2}))
    (hbddG₂ : ∀ g : G,
      BddAbove ((fun p : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          p.1.1 * lam₂ (net.genBus g) + πG g (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) ''
        {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
          (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ PGInd g p.2})) :
    |globalLostOpportunityCost net πL πG PLInd PGInd zAC lam₁ -
        globalLostOpportunityCost net πL πG PLInd PGInd zAC lam₂| ≤
      (2 * (Fintype.card L + Fintype.card G : ℝ) * Pmax * (Fintype.card B : ℝ)) *
        nodalPriceDist lam₁ lam₂ := by
  simp only [globalLostOpportunityCost_def]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hL_sum := abs_sum_sub_diff_le
    (loadIndirectUtility net πL PLInd lam₁) (loadIndirectUtility net πL PLInd lam₂)
    (loadDirectUtility net πL zAC lam₁) (loadDirectUtility net πL zAC lam₂)
    (fun l ↦ abs_loadIndirectUtility_sub_le net πL PLInd lam₁ lam₂ l
      (hneL l) (hpPL l) (hbddL₁ l) (hbddL₂ l))
    (fun l ↦ abs_loadDirectUtility_sub_le net πL zAC lam₁ lam₂ l (hLac l))
  have hG_sum := abs_sum_sub_diff_le
    (genGlobalIndirectUtility net πG PGInd lam₁) (genGlobalIndirectUtility net πG PGInd lam₂)
    (genDirectUtility net πG zAC lam₁) (genDirectUtility net πG zAC lam₂)
    (fun g ↦ abs_genGlobalIndirectUtility_sub_le net πG PGInd lam₁ lam₂ g
      (hneG g) (hpPG g) (hbddG₁ g) (hbddG₂ g))
    (fun g ↦ abs_genDirectUtility_sub_le net πG zAC lam₁ lam₂ g (hGac g))
  exact (abs_add_le _ _).trans ((add_le_add hL_sum hG_sum).trans_eq (by ring))

end LipschitzStability

end EfficiencyMetricTheorems

/-! ### 6. Concrete two-bus AC-redispatch market benchmark and IP-pricing uplift witness -/

section ConcreteBenchmarks

/-- Concrete two-bus single-branch lossless inductive power network with one generator at bus `0`
and one load at bus `1`, unit voltage bounds `vMin = vMax = 1`, susceptances `1`, angle limit
`π / 2`, and current-squared limit `4`. -/
@[expose] noncomputable def twoBusMarketNet : PowerNetwork (Fin 2) Unit Unit Unit :=
  PowerNetwork.ofPolarBounds (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ 1)
    (fun _ ↦
      { gFF := 0, gFT := 0, gTF := 0, gTT := 0, bFF := 1, bFT := 1, bTF := 1, bTT := 1
        maxAngleDiff := Real.pi / 2, maxCurrentSq := 4 })

private lemma twoBusMarketNet_src : twoBusMarketNet.src () = 0 := rfl
private lemma twoBusMarketNet_dst : twoBusMarketNet.dst () = 1 := rfl
private lemma twoBusMarketNet_genBus : twoBusMarketNet.genBus () = 0 := rfl
private lemma twoBusMarketNet_loadBus : twoBusMarketNet.loadBus () = 1 := rfl
private lemma twoBusMarketNet_vMin (k : Fin 2) : twoBusMarketNet.vMin k = 1 := rfl
private lemma twoBusMarketNet_vMax (k : Fin 2) : twoBusMarketNet.vMax k = 1 := rfl
private lemma twoBusMarketNet_branch :
    twoBusMarketNet.branch () =
      { gFF := 0, gFT := 0, gTF := 0, gTT := 0, bFF := 1, bFT := 1, bTF := 1, bTT := 1
        maxAngleDiff := Real.pi / 2, maxCurrentSq := 4 } := rfl

/-- Concrete AC-feasible quarter-turn market allocation on `twoBusMarketNet`: branch flows
`(1, -1, -1, -1)`, generator dispatch `(1, -1)`, load dispatch `(1, 1)`, and commitment
`(1, 1, 0)`. -/
@[expose] def twoBusMarketACAlloc : MarketAllocation Unit Unit Unit :=
  (twoBusQuarterTurnFlow,
    GenDispatch.mkGen (fun _ ↦ 1) (fun _ ↦ -1),
    LoadDispatch.mkLoad (fun _ ↦ 1) (fun _ ↦ 1),
    GenCommitment.mkCommit (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0))

/-- Concrete relaxed allocation on `twoBusMarketNet` before redispatch: branch flows
`(1, -1, 0, 0)`, generator dispatch `(1, 0)`, load dispatch `(1, 0)`, and commitment
`(1, 1, 0)`. -/
@[expose] def twoBusMarketDCAlloc : MarketAllocation Unit Unit Unit :=
  (BranchFlow.mkFlow (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0),
    GenDispatch.mkGen (fun _ ↦ 1) (fun _ ↦ 0),
    LoadDispatch.mkLoad (fun _ ↦ 1) (fun _ ↦ 0),
    GenCommitment.mkCommit (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0))

/-- Individual load feasible set on `twoBusMarketNet`: active load in `[0, 1]` and reactive load
in `[-2, 2]`. -/
@[expose] def twoBusPLInd (_ : Unit) : Set (ℝ × ℝ) :=
  {pq | pq.1 ∈ Set.Icc 0 1 ∧ pq.2 ∈ Set.Icc (-2) 2}

/-- Individual generator feasible set on `twoBusMarketNet`: active output `0 ≤ p ≤ 2 * xOn` and
reactive output `-2 * xOn ≤ q ≤ 2 * xOn`. -/
@[expose] def twoBusPGInd (_ : Unit) (x : ℝ × ℝ × ℝ) : Set (ℝ × ℝ) :=
  {pq | pq.1 ∈ Set.Icc 0 (2 * x.1) ∧ pq.2 ∈ Set.Icc (-2 * x.1) (2 * x.1)}

/-- Load bid function on `twoBusMarketNet`: willingness to pay `20 * p_l`. -/
@[expose] def twoBusPiL (_ : Unit) (p : ℝ) : ℝ := 20 * p

/-- Generator profit/cost function with positive start-up cost:
`\pi_g(p, xOn, xSu, xSd) = -(10 * p + 25 * xSu)`. -/
@[expose] def twoBusPiG (_ : Unit) (v : ℝ × ℝ × ℝ × ℝ) : ℝ := -(10 * v.1 + 25 * v.2.2.1)

/-- Nodal price vector `[10, 14]` exhibiting strictly positive nodal price dispersion across the
two buses. -/
@[expose] def twoBusPriceSOC : Fin 2 → ℝ := ![10, 14]

/-- Nodal price vector `[10, 10]` (uniform price, zero variance). -/
@[expose] def twoBusPriceDC : Fin 2 → ℝ := ![10, 10]

private lemma twoBusQuarterTurnFlow_pFwd : twoBusQuarterTurnFlow.pFwd () = 1 := rfl
private lemma twoBusQuarterTurnFlow_pRev : twoBusQuarterTurnFlow.pRev () = -1 := rfl
private lemma twoBusQuarterTurnFlow_qFwd : twoBusQuarterTurnFlow.qFwd () = -1 := rfl
private lemma twoBusQuarterTurnFlow_qRev : twoBusQuarterTurnFlow.qRev () = -1 := rfl

private lemma unit_sum_eq {f : Unit → ℝ} {p : Unit → Prop} [DecidablePred p] (hp : p ()) :
    (∑ u : Unit with p u, f u) = f () := by
  have h : (Finset.univ.filter p : Finset Unit) = {()} := by ext ⟨⟩; simpa using hp
  rw [h, Finset.sum_singleton]

private lemma unit_sum_empty {f : Unit → ℝ} {p : Unit → Prop} [DecidablePred p] (hp : ¬p ()) :
    (∑ u : Unit with p u, f u) = 0 := by
  have h : (Finset.univ.filter p : Finset Unit) = ∅ := by ext ⟨⟩; simpa using hp
  rw [h, Finset.sum_empty]

private lemma twoBusMarketACAlloc_isACFeasibleRedispatch :
    IsACFeasibleRedispatch twoBusMarketNet twoBusPLInd twoBusPGInd
      twoBusMarketDCAlloc twoBusMarketACAlloc := by
  refine ⟨(isWelfareFeasible_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [isActivePowerBalance_iff]
    intro k; fin_cases k
    · change twoBusMarketNet.nodalActiveFlow twoBusQuarterTurnFlow 0 =
        (∑ g : Unit with twoBusMarketNet.genBus g = 0, (1 : ℝ)) -
          (∑ l : Unit with twoBusMarketNet.loadBus l = 0, (1 : ℝ))
      rw [PowerNetwork.nodalActiveFlow_apply,
        unit_sum_eq twoBusMarketNet_src,
        unit_sum_empty (p := fun e ↦ twoBusMarketNet.dst e = 0) (by decide),
        unit_sum_eq twoBusMarketNet_genBus,
        unit_sum_empty (p := fun l ↦ twoBusMarketNet.loadBus l = 0) (by decide)]
      simp [twoBusQuarterTurnFlow_pFwd]
    · change twoBusMarketNet.nodalActiveFlow twoBusQuarterTurnFlow 1 =
        (∑ g : Unit with twoBusMarketNet.genBus g = 1, (1 : ℝ)) -
          (∑ l : Unit with twoBusMarketNet.loadBus l = 1, (1 : ℝ))
      rw [PowerNetwork.nodalActiveFlow_apply,
        unit_sum_empty (p := fun e ↦ twoBusMarketNet.src e = 1) (by decide),
        unit_sum_eq twoBusMarketNet_dst,
        unit_sum_empty (p := fun g ↦ twoBusMarketNet.genBus g = 1) (by decide),
        unit_sum_eq twoBusMarketNet_loadBus]
      simp [twoBusQuarterTurnFlow_pRev]
  · rw [isReactivePowerBalance_iff]
    intro k; fin_cases k
    · change twoBusMarketNet.nodalReactiveFlow twoBusQuarterTurnFlow 0 =
        (∑ g : Unit with twoBusMarketNet.genBus g = 0, (-1 : ℝ)) -
          (∑ l : Unit with twoBusMarketNet.loadBus l = 0, (1 : ℝ))
      rw [PowerNetwork.nodalReactiveFlow_apply,
        unit_sum_eq twoBusMarketNet_src,
        unit_sum_empty (p := fun e ↦ twoBusMarketNet.dst e = 0) (by decide),
        unit_sum_eq twoBusMarketNet_genBus,
        unit_sum_empty (p := fun l ↦ twoBusMarketNet.loadBus l = 0) (by decide)]
      simp [twoBusQuarterTurnFlow_qFwd]
    · change twoBusMarketNet.nodalReactiveFlow twoBusQuarterTurnFlow 1 =
        (∑ g : Unit with twoBusMarketNet.genBus g = 1, (-1 : ℝ)) -
          (∑ l : Unit with twoBusMarketNet.loadBus l = 1, (1 : ℝ))
      rw [PowerNetwork.nodalReactiveFlow_apply,
        unit_sum_empty (p := fun e ↦ twoBusMarketNet.src e = 1) (by decide),
        unit_sum_eq twoBusMarketNet_dst,
        unit_sum_empty (p := fun g ↦ twoBusMarketNet.genBus g = 1) (by decide),
        unit_sum_eq twoBusMarketNet_loadBus]
      simp [twoBusQuarterTurnFlow_qRev]
  · rw [isBinaryCommitment_iff]
    intro _; simp [twoBusMarketACAlloc]
  · intro _; change 1 ∈ Set.Icc (0 : ℝ) (2 * 1) ∧ (-1 : ℝ) ∈ Set.Icc (-2 * 1) (2 * 1); norm_num
  · intro _; change (1 : ℝ) ∈ Set.Icc 0 1 ∧ (1 : ℝ) ∈ Set.Icc (-2) 2; norm_num
  · refine (mem_acFlowRegion_iff _ _).mpr ⟨fun _ ↦ 1, ![Real.pi / 2, 0],
      (isACPolarWitness_iff _ _ _ _).mpr ⟨fun k ↦ by
        simp [twoBusMarketNet_vMin k, twoBusMarketNet_vMax k], fun _ ↦ ?_⟩⟩
    have hpi : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_nonneg zero_le_two
    change |Real.pi / 2 - 0| ≤ (twoBusMarketNet.branch ()).maxAngleDiff ∧
      twoBusQuarterTurnFlow.pFwd () =
        acActiveFwd (twoBusMarketNet.branch ()) |(1 : ℝ)| |(1 : ℝ)| (Real.pi / 2) 0 ∧
      twoBusQuarterTurnFlow.pRev () =
        acActiveRev (twoBusMarketNet.branch ()) |(1 : ℝ)| |(1 : ℝ)| (Real.pi / 2) 0 ∧
      twoBusQuarterTurnFlow.qFwd () =
        acReactiveFwd (twoBusMarketNet.branch ()) |(1 : ℝ)| |(1 : ℝ)| (Real.pi / 2) 0 ∧
      twoBusQuarterTurnFlow.qRev () =
        acReactiveRev (twoBusMarketNet.branch ()) |(1 : ℝ)| |(1 : ℝ)| (Real.pi / 2) 0 ∧
      twoBusQuarterTurnFlow.pFwd () ^ 2 + twoBusQuarterTurnFlow.qFwd () ^ 2 ≤
        (twoBusMarketNet.branch ()).maxCurrentSq * |(1 : ℝ)| ^ 2 ∧
      twoBusQuarterTurnFlow.pRev () ^ 2 + twoBusQuarterTurnFlow.qRev () ^ 2 ≤
        (twoBusMarketNet.branch ()).maxCurrentSq * |(1 : ℝ)| ^ 2
    rw [twoBusQuarterTurnFlow_pFwd, twoBusQuarterTurnFlow_pRev, twoBusQuarterTurnFlow_qFwd,
      twoBusQuarterTurnFlow_qRev, twoBusMarketNet_branch]
    simp only [acActiveFwd_apply, acActiveRev_apply, acReactiveFwd_apply, acReactiveRev_apply,
      sub_zero, abs_of_nonneg hpi, le_rfl, abs_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

private lemma twoBusLoadInd_eq (lam : Fin 2 → ℝ) (v : ℝ) (hv : lam 1 = v) (hvle : v ≤ 20) :
    loadIndirectUtility twoBusMarketNet twoBusPiL twoBusPLInd lam () = 20 - v := by
  rw [loadIndirectUtility_def]
  have hval : (fun pq : ℝ × ℝ ↦ twoBusPiL () pq.1 - pq.1 * lam (twoBusMarketNet.loadBus ()))
      (1, 1) = 20 - v := by simp [twoBusPiL, twoBusMarketNet_loadBus, hv]
  have hupper : ∀ y ∈ (fun pq : ℝ × ℝ ↦ twoBusPiL () pq.1 -
      pq.1 * lam (twoBusMarketNet.loadBus ())) '' twoBusPLInd (), y ≤ 20 - v := by
    rintro _ ⟨pq, hpq, rfl⟩; simp only [twoBusPiL, twoBusMarketNet_loadBus, hv]
    have hdiff : (20 - v) * (1 - pq.1) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hvle) (sub_nonneg.mpr hpq.1.2)
    linarith
  have hmem : (1, 1) ∈ twoBusPLInd () := by norm_num [twoBusPLInd]
  refine le_antisymm (csSup_le ⟨_, ⟨(1, 1), hmem, rfl⟩⟩ hupper) ?_
  exact hval ▸ le_csSup ⟨20 - v, hupper⟩ ⟨(1, 1), hmem, rfl⟩

private lemma twoBusGenLocal_eq (lam : Fin 2 → ℝ) (hlam : lam 0 = 10) :
    genLocalIndirectUtility twoBusMarketNet twoBusPiG twoBusPGInd
      twoBusMarketACAlloc.2.2.2 lam () = -25 := by
  rw [genLocalIndirectUtility_def]
  have hval : (fun pq : ℝ × ℝ ↦ pq.1 * lam (twoBusMarketNet.genBus ()) +
      twoBusPiG () (pq.1, twoBusMarketACAlloc.2.2.2.xOn (), twoBusMarketACAlloc.2.2.2.xSu (),
        twoBusMarketACAlloc.2.2.2.xSd ())) (1, -1) = -25 := by
    simp [twoBusPiG, twoBusMarketNet_genBus, hlam, twoBusMarketACAlloc]
  have hupper : ∀ y ∈ (fun pq : ℝ × ℝ ↦ pq.1 * lam (twoBusMarketNet.genBus ()) +
      twoBusPiG () (pq.1, twoBusMarketACAlloc.2.2.2.xOn (), twoBusMarketACAlloc.2.2.2.xSu (),
        twoBusMarketACAlloc.2.2.2.xSd ())) '' twoBusPGInd () (twoBusMarketACAlloc.2.2.2 ()),
      y ≤ -25 := by
    rintro _ ⟨pq, _, rfl⟩; simp only [twoBusPiG, twoBusMarketNet_genBus, hlam]
    change pq.1 * 10 + -(10 * pq.1 + 25 * (1 : ℝ)) ≤ -25; linarith
  have hmem : (1, -1) ∈ twoBusPGInd () (twoBusMarketACAlloc.2.2.2 ()) := by
    simp [twoBusPGInd, twoBusMarketACAlloc]; norm_num
  refine le_antisymm (csSup_le ⟨_, ⟨(1, -1), hmem, rfl⟩⟩ hupper) ?_
  exact hval ▸ le_csSup ⟨-25, hupper⟩ ⟨(1, -1), hmem, rfl⟩

private lemma twoBusGenGlobal_eq (lam : Fin 2 → ℝ) (hlam : lam 0 = 10) :
    genGlobalIndirectUtility twoBusMarketNet twoBusPiG twoBusPGInd lam () = 0 := by
  rw [genGlobalIndirectUtility_def]
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {p | ((p.2.1 = 0 ∨ p.2.1 = 1) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) ∧
      (p.2.2.2 = 0 ∨ p.2.2.2 = 1)) ∧ p.1 ∈ twoBusPGInd () p.2}
  let f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun p ↦
    p.1.1 * lam (twoBusMarketNet.genBus ()) + twoBusPiG () (p.1.1, p.2.1, p.2.2.1, p.2.2.2)
  change sSup (f '' S) = 0
  have hval : f ((0, 0), (0, 0, 0)) = 0 := by
    dsimp [f]; simp [twoBusPiG, twoBusMarketNet_genBus, hlam]
  have hmem : ((0, 0), (0, 0, 0)) ∈ S :=
    ⟨⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩, by simp [twoBusPGInd]⟩
  have hupper : ∀ y ∈ f '' S, y ≤ 0 := by
    rintro _ ⟨p, hp, rfl⟩; dsimp [f]; simp only [twoBusPiG, twoBusMarketNet_genBus, hlam]
    rcases hp.1.2.1 with hsu | hsu <;> · rw [hsu]; linarith
  refine le_antisymm (csSup_le ⟨_, ⟨_, hmem, rfl⟩⟩ hupper) ?_
  rw [← hval]; exact le_csSup ⟨0, hupper⟩ ⟨_, hmem, rfl⟩

/-- **IP-pricing startup uplift witness (`0 = LLOC < MWP = GLOC`)**: on `twoBusMarketNet` under
prices `twoBusPriceDC = ![10, 10]` and allocation `twoBusMarketACAlloc`, the allocation maximizes
fixed-commitment local utility (`LLOC = 0`), while the positive start-up cost `25` causes
negative direct generator utility (`-25`) so `0 = LLOC < MWP = 25 = GLOC`. This proves both
joint satisfiability of the market model and that `MWP ≤ LLOC` fails in general when unit-commitment
start-up costs are present. -/
theorem ipPricing_startup_uplift_witness :
    IsACFeasibleRedispatch twoBusMarketNet twoBusPLInd twoBusPGInd
        twoBusMarketDCAlloc twoBusMarketACAlloc ∧
      localLostOpportunityCost twoBusMarketNet twoBusPiL twoBusPiG
          twoBusPLInd twoBusPGInd twoBusMarketACAlloc.2.2.2
          twoBusMarketACAlloc twoBusPriceDC = 0 ∧
      makeWholePayment twoBusMarketNet twoBusPiL twoBusPiG
          twoBusMarketACAlloc twoBusPriceDC = 25 ∧
      globalLostOpportunityCost twoBusMarketNet twoBusPiL twoBusPiG
          twoBusPLInd twoBusPGInd twoBusMarketACAlloc twoBusPriceDC = 25 := by
  have hL_ind := twoBusLoadInd_eq twoBusPriceDC 10 rfl (by norm_num)
  have hG_loc := twoBusGenLocal_eq twoBusPriceDC rfl
  have hG_glob := twoBusGenGlobal_eq twoBusPriceDC rfl
  have hL_dir : loadDirectUtility twoBusMarketNet twoBusPiL twoBusMarketACAlloc
      twoBusPriceDC () = 10 := by
    simp [loadDirectUtility_apply, twoBusPiL, twoBusPriceDC, twoBusMarketNet_loadBus,
      twoBusMarketACAlloc]; norm_num
  have hG_dir : genDirectUtility twoBusMarketNet twoBusPiG twoBusMarketACAlloc
      twoBusPriceDC () = -25 := by
    simp [genDirectUtility_apply, twoBusPiG, twoBusPriceDC, twoBusMarketNet_genBus,
      twoBusMarketACAlloc]
  refine ⟨twoBusMarketACAlloc_isACFeasibleRedispatch, ?_, ?_, ?_⟩
  · rw [localLostOpportunityCost_def, Fintype.sum_unique, Fintype.sum_unique, hL_ind, hG_loc,
      hL_dir, hG_dir]; norm_num
  · rw [makeWholePayment_def, Fintype.sum_unique, Fintype.sum_unique, hL_dir, hG_dir]; norm_num
  · rw [globalLostOpportunityCost_def, Fintype.sum_unique, Fintype.sum_unique, hL_ind, hG_glob,
      hL_dir, hG_dir]; norm_num

/-- **Concrete two-bus price statistics and efficiency benchmark**: on `twoBusMarketNet`,
`twoBusPriceSOC = ![10, 14]` has average price `12`, strictly positive variance `4` and standard
deviation `2`, average $\ell_1$ price distance `2` to `twoBusPriceDC = ![10, 10]`, and explicit
post-redispatch efficiency metrics `RDC = 0`, `MWP = 25`, `LLOC = 0`, `GLOC = 25` at
`twoBusPriceSOC`. -/
theorem twoBusMarket_benchmark_metrics :
    nodalPriceAvg twoBusPriceSOC = 12 ∧
      nodalPriceVar twoBusPriceSOC = 4 ∧
      nodalPriceStd twoBusPriceSOC = 2 ∧
      nodalPriceDist twoBusPriceDC twoBusPriceSOC = 2 ∧
      redispatchCost twoBusMarketNet twoBusPiL twoBusPiG
          twoBusMarketDCAlloc twoBusMarketACAlloc twoBusPriceSOC = 0 ∧
      makeWholePayment twoBusMarketNet twoBusPiL twoBusPiG
          twoBusMarketACAlloc twoBusPriceSOC = 25 ∧
      localLostOpportunityCost twoBusMarketNet twoBusPiL twoBusPiG
          twoBusPLInd twoBusPGInd twoBusMarketACAlloc.2.2.2
          twoBusMarketACAlloc twoBusPriceSOC = 0 ∧
      globalLostOpportunityCost twoBusMarketNet twoBusPiL twoBusPiG
          twoBusPLInd twoBusPGInd twoBusMarketACAlloc twoBusPriceSOC = 25 := by
  have hAvg : nodalPriceAvg twoBusPriceSOC = 12 := by
    rw [nodalPriceAvg_def, Fin.sum_univ_two]; simp [twoBusPriceSOC]; norm_num
  have hVar : nodalPriceVar twoBusPriceSOC = 4 := by
    rw [nodalPriceVar_def, hAvg, Fin.sum_univ_two]; simp [twoBusPriceSOC]; norm_num
  have hStd : nodalPriceStd twoBusPriceSOC = 2 := by
    rw [nodalPriceStd_def, hVar]; have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hDist : nodalPriceDist twoBusPriceDC twoBusPriceSOC = 2 := by
    rw [nodalPriceDist_def, Fin.sum_univ_two]; simp [twoBusPriceDC, twoBusPriceSOC]; norm_num
  have hL_dirAC : loadDirectUtility twoBusMarketNet twoBusPiL twoBusMarketACAlloc
      twoBusPriceSOC () = 6 := by
    simp [loadDirectUtility_apply, twoBusPiL, twoBusPriceSOC, twoBusMarketNet_loadBus,
      twoBusMarketACAlloc]; norm_num
  have hL_dirDC : loadDirectUtility twoBusMarketNet twoBusPiL twoBusMarketDCAlloc
      twoBusPriceSOC () = 6 := by
    simp [loadDirectUtility_apply, twoBusPiL, twoBusPriceSOC, twoBusMarketNet_loadBus,
      twoBusMarketDCAlloc]; norm_num
  have hG_dirAC : genDirectUtility twoBusMarketNet twoBusPiG twoBusMarketACAlloc
      twoBusPriceSOC () = -25 := by
    simp [genDirectUtility_apply, twoBusPiG, twoBusPriceSOC, twoBusMarketNet_genBus,
      twoBusMarketACAlloc]
  have hG_dirDC : genDirectUtility twoBusMarketNet twoBusPiG twoBusMarketDCAlloc
      twoBusPriceSOC () = -25 := by
    simp [genDirectUtility_apply, twoBusPiG, twoBusPriceSOC, twoBusMarketNet_genBus,
      twoBusMarketDCAlloc]
  have hL_ind := twoBusLoadInd_eq twoBusPriceSOC 14 rfl (by norm_num)
  have hG_loc := twoBusGenLocal_eq twoBusPriceSOC rfl
  have hG_glob := twoBusGenGlobal_eq twoBusPriceSOC rfl
  refine ⟨hAvg, hVar, hStd, hDist, ?_, ?_, ?_, ?_⟩
  · rw [redispatchCost_def, Fintype.sum_unique, Fintype.sum_unique, hL_dirDC, hL_dirAC, hG_dirDC,
      hG_dirAC]; norm_num
  · rw [makeWholePayment_def, Fintype.sum_unique, Fintype.sum_unique, hL_dirAC, hG_dirAC]; norm_num
  · rw [localLostOpportunityCost_def, Fintype.sum_unique, Fintype.sum_unique, hL_ind, hG_loc,
      hL_dirAC, hG_dirAC]; norm_num
  · rw [globalLostOpportunityCost_def, Fintype.sum_unique, Fintype.sum_unique, hL_ind, hG_glob,
      hL_dirAC, hG_dirAC]; norm_num

end ConcreteBenchmarks

end Papers.arxiv_2504_09008
