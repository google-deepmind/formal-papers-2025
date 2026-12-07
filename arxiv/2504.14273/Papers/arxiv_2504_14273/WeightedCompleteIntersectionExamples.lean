module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Jinzenji, Ken Kuwata, "Elliptic
   Virtual Structure Constants and Gromov-Witten Invariants for Complete Intersections in
   Weighted Projective Space", arXiv:2504.14273v5, https://arxiv.org/abs/2504.14273, DOI:
   https://doi.org/10.3842/SIGMA.2026.023. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14273.DegreeTwoReductions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Complete Intersection Examples (Section 5.4)

Explicit quasi-smooth models, Gromov–Witten selection rules, genus-$0$ and genus-$1$ virtual
structure constants, forward and inverse mirror maps, generating series $F_1^B$ and $F_1^A$,
and Gromov–Witten invariants for the two weighted complete intersections of Section 5.4, proved
under standard Lean axioms:

1. **Fano surface $P(1, 1, 1, 1, 2 \mid 2, 2)$ up to degree $2$** (Table 8):
   `wciP11112_22_mirrorMap_up_to_d2`, `wciP11112_22_inverseMirrorMap_up_to_d2`,
   `wciP11112_22_resTypeI_indiscrete_d2`, `wciP11112_22_resTypeI_part11_d2`,
   `wciP11112_22_resTypeII_d2`, `wciP11112_22_resTypeIII_d2`, `wciP11112_22_resTypeIV_d2`,
   `wciP11112_22_ellipticBSeries_up_to_d2`, `wciP11112_22_ellipticASeries_and_gw_up_to_d2`.
2. **Fano threefold $P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ at degree $1$** (Table 9):
   `weightsP111112`, `wciP111112_22`, `wciP111112_22_isQuasiSmooth`,
   `wciP111112_22_selectionRules`, `wciP111112_22_mirrorMap_degree_one`,
   `wciP111112_22_inverseMirrorMap_degree_one`, `wciP111112_22_gw_and_rel_degree_one`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):
- Section 5.4, lines 826–862, Table 8: $P(1, 1, 1, 1, 2 \mid 2, 2)$ (biholomorphic to a quadric
  hypersurface in $\mathbb{CP}^3$; model `wciP11112_22` and `isQuasiSmoothOnCone_wciP11112_22`
  in `WeightedCompleteIntersection`).
- Section 5.4, lines 864–990, Table 9: $P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ (deformation equivalent to
  a quadric hypersurface in $\mathbb{CP}^4$).

## Formalization Notes

None in Section 5.4. (On line 864, Table 9 denotes the genus-$1$ invariants
$\langle (\mathcal{O}_{h^2})^a (\mathcal{O}_{h^3})^b \rangle_{1, d}$ by $m_d$ in prose while
writing $N^1_{d, a, b}$ in Table 9's column header; both are captured via `mirrorGWOne`.)
-/

public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Shared Polynomial Identities & Quasi-Smooth Model for $P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ -/

section ModelsAndFactors

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Weights $(1, 1, 1, 1, 1, 2)$ of $P(1, 1, 1, 1, 1, 2)$. -/
def weightsP111112 : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 2]

theorem weightsP111112_def : weightsP111112 = ![1, 1, 1, 1, 1, 2] := by rfl

private lemma isWH_C_X_pow {N : ℕ} (a : Fin N → ℕ) (c : ℂ) (i : Fin N) (e d : ℕ)
    (h : e * a i = d) : (MvPolynomial.C c * MvPolynomial.X i ^ e).IsWeightedHomogeneous a d := by
  rw [← h]; exact ((MvPolynomial.isWeightedHomogeneous_X ℂ a i).pow e).C_mul c

private lemma isWH_X_pow {N : ℕ} (a : Fin N → ℕ) (i : Fin N) (e d : ℕ) (h : e * a i = d) :
    (MvPolynomial.X i ^ e : MvPolynomial (Fin N) ℂ).IsWeightedHomogeneous a d := by
  simpa using isWH_C_X_pow a 1 i e d h

private lemma eval_pderiv_X_pow_loc {N : ℕ} (i j : Fin N) (e : ℕ) (x : Fin N → ℂ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin N) ℂ) ^ e)) =
      if j = i then (e : ℂ) * x j ^ (e - 1) else 0 := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]; by_cases h : j = i <;> simp [h]

/-- Codimension-$2$ Fano weighted complete intersection threefold $P(1, 1, 1, 1, 1, 2 \mid 2, 2)$
defined by $\sum_{i=0}^4 X_i^2 + X_5 = 0$ and $\sum_{i=0}^4 (i + 1) X_i^2 + 6 X_5 = 0$. -/
def wciP111112_22 : WeightedCompleteIntersection weightsP111112 ![2, 2] where
  polys := ![
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5,
    MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C 3 * MvPolynomial.X 2 ^ 2 + MvPolynomial.C 4 * MvPolynomial.X 3 ^ 2 +
      MvPolynomial.C 5 * MvPolynomial.X 4 ^ 2 + MvPolynomial.C 6 * MvPolynomial.X 5]
  isWeightedHomogeneous l := by
    have h5 : (MvPolynomial.X 5 : MvPolynomial (Fin 6) ℂ).IsWeightedHomogeneous weightsP111112 2 :=
      by simpa [weightsP111112_def] using MvPolynomial.isWeightedHomogeneous_X ℂ weightsP111112 5
    have h0 : ∀ i : Fin 6, i.val < 5 → 2 * weightsP111112 i = 2 := fun i hi ↦ by
      rw [weightsP111112_def]
      fin_cases i <;> first | rfl | exact absurd hi (by decide)
    fin_cases l
    · exact (((((isWH_X_pow _ 0 2 2 (h0 0 (by decide))).add
        (isWH_X_pow _ 1 2 2 (h0 1 (by decide)))).add
        (isWH_X_pow _ 2 2 2 (h0 2 (by decide)))).add
        (isWH_X_pow _ 3 2 2 (h0 3 (by decide)))).add
        (isWH_X_pow _ 4 2 2 (h0 4 (by decide)))).add h5
    · exact (((((isWH_X_pow _ 0 2 2 (h0 0 (by decide))).add
        ((isWH_X_pow _ 1 2 2 (h0 1 (by decide))).C_mul 2)).add
        ((isWH_X_pow _ 2 2 2 (h0 2 (by decide))).C_mul 3)).add
        ((isWH_X_pow _ 3 2 2 (h0 3 (by decide))).C_mul 4)).add
        ((isWH_X_pow _ 4 2 2 (h0 4 (by decide))).C_mul 5)).add (h5.C_mul 6)

theorem wciP111112_22_polys_zero :
    wciP111112_22.polys 0 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 := by rfl

theorem wciP111112_22_polys_one :
    wciP111112_22.polys 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C 3 * MvPolynomial.X 2 ^ 2 + MvPolynomial.C 4 * MvPolynomial.X 3 ^ 2 +
      MvPolynomial.C 5 * MvPolynomial.X 4 ^ 2 + MvPolynomial.C 6 * MvPolynomial.X 5 := by rfl

/-- Ambient admissibility, Fano property, and quasi-smoothness of `wciP111112_22`. -/
theorem wciP111112_22_isQuasiSmooth :
    IsAdmissibleAmbient weightsP111112 ![2, 2] ∧
      IsFanoWCI weightsP111112 ![2, 2] ∧ wciP111112_22.IsQuasiSmoothOnCone := by
  refine ⟨⟨by decide, by decide, fun i ↦ by rw [weightsP111112_def]; fin_cases i <;> decide,
      ⟨by decide, by rw [weightsP111112_def]; rfl, by rw [weightsP111112_def]; decide⟩,
      fun l ↦ by fin_cases l <;> decide,
      fun l i ↦ by rw [weightsP111112_def]; fin_cases l <;> fin_cases i <;> decide⟩,
    by rw [isFanoWCI_iff, weightsP111112_def]; decide, fun x hx hzero ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h5 := congr_fun hc 5; have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
  have h2 := congr_fun hc 2; have h3 := congr_fun hc 3; have h4 := congr_fun hc 4
  simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    wciP111112_22_polys_zero, wciP111112_22_polys_one, map_add, eval_pderiv_X_pow_loc,
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X] at h5 h0 h1 h2 h3 h4
  norm_num at h5 h0 h1 h2 h3 h4
  have hc0 : c 0 = -6 * c 1 := by linear_combination h5
  by_cases hc1 : c 1 = 0
  · intro l; fin_cases l <;> simp [hc0, hc1]
  · exfalso
    have hx0 : x 0 = 0 := (mul_eq_zero.mp (by rw [hc0] at h0; linear_combination h0 :
      (-10 * c 1) * x 0 = 0)).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx1 : x 1 = 0 := (mul_eq_zero.mp (by rw [hc0] at h1; linear_combination h1 :
      (-8 * c 1) * x 1 = 0)).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx2 : x 2 = 0 := (mul_eq_zero.mp (by rw [hc0] at h2; linear_combination h2 :
      (-6 * c 1) * x 2 = 0)).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx3 : x 3 = 0 := (mul_eq_zero.mp (by rw [hc0] at h3; linear_combination h3 :
      (-4 * c 1) * x 3 = 0)).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hx4 : x 4 = 0 := (mul_eq_zero.mp (by rw [hc0] at h4; linear_combination h4 :
      (-2 * c 1) * x 4 = 0)).resolve_left (mul_ne_zero (by norm_num) hc1)
    have hz0 := hzero 0
    simp [wciP111112_22_polys_zero, hx0, hx1, hx2, hx3, hx4] at hz0
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma polyE_two_eq (x y : ℂ) : polyE 2 x y = 4 * x * y * (x + y) := by
  rw [polyE_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num; ring

private lemma prod_polyE_22 (x y : ℂ) :
    (∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) x y) =
      16 * x ^ 2 * y ^ 2 * (x + y) ^ 2 := by
  rw [Fin.prod_univ_two, show (![2, 2] : Fin 2 → ℕ) 0 = 2 from rfl,
    show (![2, 2] : Fin 2 → ℕ) 1 = 2 from rfl, polyE_two_eq]; ring

private lemma polyQ_weightsP11112 (x y : ℂ) : polyQ weightsP11112 x y = x + y := by
  have h2 : Finset.Ico 1 2 = {1} := rfl
  simp [polyQ_def, Fin.prod_univ_five, weightsP11112_def, h2]

private lemma polyQ_weightsP111112 (x y : ℂ) : polyQ weightsP111112 x y = x + y := by
  have h2 : Finset.Ico 1 2 = {1} := rfl
  simp [polyQ_def, Fin.prod_univ_six, weightsP111112_def, h2]

private lemma nhdsNE_zero_or_half {p : ℂ} (hp : p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ)) :
    ∀ᶠ z₁ in 𝓝[≠] p, z₁ ≠ 0 ∧ z₁ ≠ -1 ∧ z₁ ≠ 1 / 2 := by
  rcases hp with rfl | rfl
  · exact eventually_nhdsNE_ne₂ 0 (-1) (1 / 2) (by norm_num) (by norm_num)
  · filter_upwards [eventually_nhdsNE_ne₂ (1 / 2) 0 (-1) (by norm_num) (by norm_num)] with z h
    exact ⟨h.2.1, h.2.2, h.1⟩

end ModelsAndFactors

/-! ### 2. Fano Surface $P(1, 1, 1, 1, 2 \mid 2, 2)$ up to Degree $2$ (Table 8) -/

section FanoSurfaceP11112_22

private lemma ha_wci5 : ∀ i : Fin 5, 1 ≤ weightsP11112 i :=
  fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide

private lemma hk_22 : ∀ l : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) l :=
  fun l ↦ by fin_cases l <;> decide

private lemma firstChernCoeff_wci5 : firstChernCoeff weightsP11112 ![2, 2] = 2 := by
  rw [firstChernCoeff_def, Fin.sum_univ_five, Fin.sum_univ_two, weightsP11112_def]; decide

private lemma prod_wci5 : (∏ i : Fin 5, (weightsP11112 i : ℂ)) = 2 := by
  simp [Fin.prod_univ_five, weightsP11112_def]

private lemma wci5_vc_d1 (α β n₂ : ℕ) (hα : α ≤ 2) (hsel : 3 = α + β + n₂) :
    genusZeroVirtualConst weightsP11112 ![2, 2] α β 1 ![0, 0, n₂] =
      TauCeti.Contour.residue (fun z₀ ↦ (4 * (z₀ + 1) ^ (n₂ + 1)) / z₀ ^ (3 - α)) 0 := by
  have hsel' : (firstChernCoeff weightsP11112 ![2, 2] : ℤ) + ((5 : ℤ) - 2 - 2) =
      (α : ℤ) + β + ∑ p : Fin 3, (![0, 0, n₂] p : ℤ) * ((p.val : ℤ) - 1) := by
    rw [firstChernCoeff_wci5, Fin.sum_univ_three]
    change 2 + (5 - 2 - 2 : ℤ) = (α : ℤ) + β + (0 * -1 + 0 * 0 + (n₂ : ℤ) * 1); omega
  rw [genusZeroVirtualConst_one_eq_of_sel ha_wci5 hsel']
  refine TauCeti.Contour.residue_congr_nhdsNE ?_
  filter_upwards [eventually_nhdsNE_ne₂ 0 (-1) 1 (by norm_num) (by norm_num)]
    with z₀ ⟨hz0, hz0m1, _⟩
  have hadd : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
  have hpow : z₀ ^ 5 = z₀ ^ α * z₀ ^ 2 * z₀ ^ (3 - α) := by
    rw [← pow_add, ← pow_add, show α + 2 + (3 - α) = 5 by omega]
  rw [prod_wci5, prod_polyE_22, polyQ_weightsP11112, Fin.prod_univ_three,
    show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl, (polyW_two_three z₀).1, hpow]
  dsimp; field_simp [hz0, hadd]; ring

private lemma wci5_g0_d2_integrand (α β n₂ : ℕ) (hα : α ≤ 2) {z₁ : ℂ}
    (hz10 : z₁ ≠ 0) (hz1m1 : z₁ ≠ -1) :
    ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
      genusZeroIntegrand weightsP11112 ![2, 2] α β 2 (by decide) ![0, 0, n₂] z₀ ![z₁, 1] =
        (8 * (z₁ + 1) / z₁ ^ 3) * ((z₀ + z₁) * (z₀ + 2 * z₁ + 1) ^ n₂) /
          (z₀ ^ (3 - α) * ((2 * z₁ - 1) - z₀)) := by
  filter_upwards [eventually_nhdsNE_ne₂ 0 (-z₁) 1 (neg_ne_zero.mpr hz10).symm (by norm_num)]
    with z₀ ⟨hz0, hz01, _⟩
  have hadd0 : z₀ + z₁ ≠ 0 := fun h ↦ hz01 (eq_neg_of_add_eq_zero_left h)
  have hadd1 : z₁ + 1 ≠ 0 := fun h ↦ hz1m1 (eq_neg_of_add_eq_zero_left h)
  have hpow : z₀ ^ 5 = z₀ ^ α * z₀ ^ 2 * z₀ ^ (3 - α) := by
    rw [← pow_add, ← pow_add, show α + 2 + (3 - α) = 5 by omega]
  rw [seqChainResidue_two_genusZeroIntegrand_apply, prod_wci5, prod_polyE_22, prod_polyE_22,
    polyQ_weightsP11112, polyQ_weightsP11112, Fin.prod_univ_two, Fin.prod_univ_three,
    show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two, hpow]
  dsimp; field_simp [hz0, hz10, hadd0, hadd1]; ring

private lemma wci5_hsel2 (α β n₂ : ℕ) (h : 5 = α + β + n₂) :
    firstChernCoeff weightsP11112 ![2, 2] * 2 + ((5 : ℤ) - 2 - 2) =
      (α : ℤ) + β + ∑ p : Fin 3, (![0, 0, n₂] p : ℤ) * ((p.val : ℤ) - 1) := by
  rw [firstChernCoeff_wci5, Fin.sum_univ_three]
  change 2 * 2 + (5 - 2 - 2 : ℤ) = (α : ℤ) + β + (0 * -1 + 0 * 0 + (n₂ : ℤ) * 1); omega

private lemma wci5_g0_d2_203 :
    genusZeroVirtualConst weightsP11112 ![2, 2] 2 0 2 ![0, 0, 3] = 120 := by
  rw [genusZeroVirtualConst_two_eq_of_sel ha_wci5 (wci5_hsel2 2 0 3 rfl)]
  have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        genusZeroIntegrand weightsP11112 ![2, 2] 2 0 2 (by decide) ![0, 0, 3] z₀ ![z₁, 1]) 0 =
      (8 * (z₁ + 1) * (2 * z₁ + 1) ^ 3) / (z₁ ^ 2 * (2 * z₁ - 1)) := fun p hp ↦ by
    filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    let c_z : ℂ := 8 * (z₁ + 1) / z₁ ^ 3
    rw [residue_div_pow_mul_const_sub_one (c_z * (z₁ * (2 * z₁ + 1) ^ 3)) (2 * z₁ - 1) hu
      (H := fun z₀ ↦ c_z * (z₀ ^ 3 + (7 * z₁ + 3) * z₀ ^ 2 +
        (18 * z₁ ^ 2 + 15 * z₁ + 3) * z₀ + (20 * z₁ ^ 3 + 24 * z₁ ^ 2 + 9 * z₁ + 1)))
      (by fun_prop) (by
        filter_upwards [wci5_g0_d2_integrand 2 0 3 le_rfl hz10 hz1m1] with z₀ hz₀
        rw [hz₀]; dsimp [c_z]; ring)]
    dsimp [c_z]; field_simp [hz10, hu]
  rw [residue_bezout_one (P := fun t ↦ 8 * (t + 1) * (2 * t + 1) ^ 3) (Q := fun t ↦ 2 * t - 1)
      (R := fun t ↦ 64 * t ^ 2 + 160 * t + 288) (-8) (-72) 0 (by fun_prop) (by fun_prop)
      (by fun_prop) (by norm_num)
      (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
    residue_simple_pole (P := fun t ↦ 8 * (t + 3 / 2) * (2 * t + 2) ^ 3)
      (Q := fun t ↦ 2 * (t + 1 / 2) ^ 2) (1 / 2) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz
          rw [hz]; congr 1 <;> ring)]
  norm_num

private lemma wci5_g0_d2_104 :
    genusZeroVirtualConst weightsP11112 ![2, 2] 1 0 2 ![0, 0, 4] = 1048 := by
  rw [genusZeroVirtualConst_two_eq_of_sel ha_wci5 (wci5_hsel2 1 0 4 rfl)]
  have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        genusZeroIntegrand weightsP11112 ![2, 2] 1 0 2 (by decide) ![0, 0, 4] z₀ ![z₁, 1]) 0 =
      (8 * (z₁ + 1) * (2 * z₁ + 1) ^ 3 * (14 * z₁ ^ 2 - 3 * z₁ - 1)) /
        (z₁ ^ 3 * (2 * z₁ - 1) ^ 2) := fun p hp ↦ by
    filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    let c_z : ℂ := 8 * (z₁ + 1) / z₁ ^ 3
    rw [residue_div_pow_mul_const_sub_two (c_z * (z₁ * (2 * z₁ + 1) ^ 4))
      (c_z * ((2 * z₁ + 1) ^ 3 * (6 * z₁ + 1))) (2 * z₁ - 1) hu
      (H := fun z₀ ↦ c_z * (z₀ ^ 3 + (9 * z₁ + 4) * z₀ ^ 2 +
        (32 * z₁ ^ 2 + 28 * z₁ + 6) * z₀ + (56 * z₁ ^ 3 + 72 * z₁ ^ 2 + 30 * z₁ + 4)))
      (by fun_prop) (by
        filter_upwards [wci5_g0_d2_integrand 1 0 4 (by decide) hz10 hz1m1] with z₀ hz₀
        rw [hz₀]; dsimp [c_z]; ring)]
    dsimp [c_z]; field_simp [hz10, hu]; ring
  rw [residue_bezout_two
      (P := fun t ↦ 8 * (t + 1) * (2 * t + 1) ^ 3 * (14 * t ^ 2 - 3 * t - 1))
      (Q := fun t ↦ (2 * t - 1) ^ 2)
      (R := fun t ↦ 896 * t ^ 3 + 2048 * t ^ 2 + 3936 * t - 1824)
      (-8) (-112) (-616) 0 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
    residue_bezout_one
      (P := fun t ↦ 8 * (t + 3 / 2) * (2 * t + 2) ^ 3 *
        (14 * (t + 1 / 2) ^ 2 - 3 * (t + 1 / 2) - 1))
      (Q := fun t ↦ 4 * (t + 1 / 2) ^ 3)
      (R := fun t ↦ 896 * t ^ 4 + 4736 * t ^ 3 + 3296 * t ^ 2 - 256 * t - 448)
      192 1664 (1 / 2) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz
          rw [hz]; congr 1 <;> ring)
      (fun _ ↦ by ring)]
  norm_num

private lemma wci5_g0_d2_005 :
    genusZeroVirtualConst weightsP11112 ![2, 2] 0 0 2 ![0, 0, 5] = 5008 := by
  rw [genusZeroVirtualConst_two_eq_of_sel ha_wci5 (wci5_hsel2 0 0 5 rfl)]
  have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        genusZeroIntegrand weightsP11112 ![2, 2] 0 0 2 (by decide) ![0, 0, 5] z₀ ![z₁, 1]) 0 =
      (16 * (z₁ + 1) * (2 * z₁ + 1) ^ 3 * (56 * z₁ ^ 3 - 26 * z₁ ^ 2 - 3 * z₁ + 2)) /
        (z₁ ^ 3 * (2 * z₁ - 1) ^ 3) := fun p hp ↦ by
    filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    let c_z : ℂ := 8 * (z₁ + 1) / z₁ ^ 3
    rw [residue_div_pow_mul_const_sub_three (c_z * (z₁ * (2 * z₁ + 1) ^ 5))
      (c_z * ((2 * z₁ + 1) ^ 4 * (7 * z₁ + 1)))
      (c_z * (5 * (2 * z₁ + 1) ^ 3 * (4 * z₁ + 1))) (2 * z₁ - 1) hu
      (H := fun z₀ ↦ c_z * (z₀ ^ 3 + (11 * z₁ + 5) * z₀ ^ 2 +
        (50 * z₁ ^ 2 + 45 * z₁ + 10) * z₀ + (120 * z₁ ^ 3 + 160 * z₁ ^ 2 + 70 * z₁ + 10)))
      (by fun_prop) (by
        filter_upwards [wci5_g0_d2_integrand 0 0 5 (by decide) hz10 hz1m1] with z₀ hz₀
        rw [hz₀]; dsimp [c_z]; ring)]
    dsimp [c_z]; field_simp [hz10, hu]; ring
  rw [residue_bezout_two
      (P := fun t ↦ 16 * (t + 1) * (2 * t + 1) ^ 3 * (56 * t ^ 3 - 26 * t ^ 2 - 3 * t + 2))
      (Q := fun t ↦ (2 * t - 1) ^ 3)
      (R := fun t ↦ 7168 * t ^ 4 + 14592 * t ^ 3 + 20608 * t ^ 2 - 18752 * t + 3488)
      (-32) (-368) (-1648) 0 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
    residue_bezout_two
      (P := fun t ↦ 16 * (t + 3 / 2) * (2 * t + 2) ^ 3 *
        (56 * (t + 1 / 2) ^ 3 - 26 * (t + 1 / 2) ^ 2 - 3 * (t + 1 / 2) + 2))
      (Q := fun t ↦ 8 * (t + 1 / 2) ^ 3)
      (R := fun t ↦ 7168 * t ^ 4 + 39680 * t ^ 3 + 35584 * t ^ 2 + 6464 * t - 1408)
      192 2048 6656 (1 / 2) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz
          rw [hz]; congr 1 <;> ring)
      (fun _ ↦ by ring)]
  norm_num

private lemma wci5_g0_d2_221 :
    genusZeroVirtualConst weightsP11112 ![2, 2] 2 2 2 ![0, 0, 1] = 8 := by
  rw [genusZeroVirtualConst_two_eq_of_sel ha_wci5 (wci5_hsel2 2 2 1 rfl)]
  have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        genusZeroIntegrand weightsP11112 ![2, 2] 2 2 2 (by decide) ![0, 0, 1] z₀ ![z₁, 1]) 0 =
      (8 * (z₁ + 1) * (2 * z₁ + 1)) / (z₁ ^ 2 * (2 * z₁ - 1)) := fun p hp ↦ by
    filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    let c_z : ℂ := 8 * (z₁ + 1) / z₁ ^ 3
    rw [residue_div_pow_mul_const_sub_one (c_z * (z₁ * (2 * z₁ + 1))) (2 * z₁ - 1) hu
      (H := fun z₀ ↦ c_z * (z₀ + 3 * z₁ + 1)) (by fun_prop) (by
        filter_upwards [wci5_g0_d2_integrand 2 2 1 le_rfl hz10 hz1m1] with z₀ hz₀
        rw [hz₀]; dsimp [c_z]; ring)]
    dsimp [c_z]; field_simp [hz10, hu]
  rw [residue_bezout_one (P := fun t ↦ 8 * (t + 1) * (2 * t + 1)) (Q := fun t ↦ 2 * t - 1)
      (R := fun _ ↦ 96) (-8) (-40) 0 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
    residue_simple_pole (P := fun t ↦ 8 * (t + 3 / 2) * (2 * t + 2))
      (Q := fun t ↦ 2 * (t + 1 / 2) ^ 2) (1 / 2) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz
          rw [hz]; congr 1 <;> ring)]
  norm_num

private lemma wci5_g0_values :
    genusZeroVirtualConst weightsP11112 ![2, 2] 2 0 1 ![0, 0, 1] = 4 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 1 0 1 ![0, 0, 2] = 12 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 0 0 1 ![0, 0, 3] = 24 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 2 1 1 0 = 4 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 2 0 2 ![0, 0, 3] = 120 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 1 0 2 ![0, 0, 4] = 1048 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 0 0 2 ![0, 0, 5] = 5008 ∧
      genusZeroVirtualConst weightsP11112 ![2, 2] 2 2 2 ![0, 0, 1] = 8 := by
  have h21 : genusZeroVirtualConst weightsP11112 ![2, 2] 2 1 1 0 = 4 := by
    rw [show (0 : Fin 3 → ℕ) = ![0, 0, 0] by ext i; fin_cases i <;> rfl]
    exact (wci5_vc_d1 2 1 0 le_rfl rfl).trans (res_poly0 4 fun _ ↦ 4)
  exact ⟨(wci5_vc_d1 2 0 1 le_rfl rfl).trans (res_poly0 4 fun z ↦ 4 * z + 8),
    (wci5_vc_d1 1 0 2 (by decide) rfl).trans (res_poly1 4 12 fun z ↦ 4 * z + 12),
    (wci5_vc_d1 0 0 3 (by decide) rfl).trans (res_poly2 4 16 24 fun z ↦ 4 * z + 16),
    h21, wci5_g0_d2_203, wci5_g0_d2_104, wci5_g0_d2_005, wci5_g0_d2_221⟩

/-- Forward mirror map coefficients for $P(1, 1, 1, 1, 2 \mid 2, 2)$ across $t^0, t^1, t^2$ up
to $q^2$ (Section 5.4, lines 828–831). -/
theorem wciP11112_22_mirrorMap_up_to_d2 :
    let M := mirrorCoordSeries weightsP11112 ![2, 2] (by decide)
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1]) (M 0) = 2 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 3]) (M 0) = 10 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2]) (M 1) = 3 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 4]) (M 1) = 131 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3]) (M 2) = 2 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 5]) (M 2) = 313 / 15 := by
  intro M
  rcases wci5_g0_values with ⟨hw10, hw11, hw12, _, hw20, hw21, hw22, _⟩
  have hpr : ((∏ i : Fin 5, (weightsP11112 i : ℂ)) /
      ∏ l : Fin 2, ((![2, 2] : Fin 2 → ℕ) l : ℂ)) = 1 / 2 := by
    rw [prod_wci5, Fin.prod_univ_two]; norm_num
  have hmf : ∀ r : ℕ, ((multiFactorial (![0, 0, r] : Fin 3 → ℕ) : ℕ) : ℂ) = (r.factorial : ℂ) :=
    fun r ↦ by simp [multiFactorial_def, Fin.prod_univ_three]
  have hlt2 : ∀ r : ℕ, ∀ q : Fin 3, q.val < 2 → (![0, 0, r] : Fin 3 → ℕ) q = 0 :=
    fun _ q hq ↦ by rcases q with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; simp at hq]
  refine ⟨mirrorCoordSeries_coeff_of_genusZero _ 0 (hlt2 1) hw10
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 0 (hlt2 3) hw20
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 1 (hlt2 2) hw11
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 1 (hlt2 4) hw21
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 3) hw12
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 5) hw22
      (by rw [hpr, hmf]; norm_num [Nat.factorial])⟩

/-! #### Graph-by-Graph Elliptic Residues at $d = 2$ on $P(1, 1, 1, 1, 2 \mid 2, 2)$ -/

private lemma chernCoeff_two_wci5 : chernCoeff weightsP11112 ![2, 2] 2 = 2 := by
  rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
  simp [Fin.sum_univ_five, Fin.sum_univ_two, weightsP11112_def]; norm_num

private lemma sel_elliptic_wci5_d2 :
    SatisfiesGWSelectionRule weightsP11112 ![2, 2] 1 2 ![0, 0, 4] := by
  rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_wci5, Fin.sum_univ_three]; decide

/-- Type (i) $\sigma = (2)$ elliptic graph residue for $P(1, 1, 1, 1, 2 \mid 2, 2)$ at $d = 2$,
$n = (0, 0, 4)$. -/
theorem wciP11112_22_resTypeI_indiscrete_d2 :
    resTypeI weightsP11112 ![2, 2] 2 ![0, 0, 4] (Nat.Partition.indiscrete 2) = 28 := by
  rw [resTypeI_two_indiscrete_eq_of_sel (by decide) ha_wci5 sel_elliptic_wci5_d2]
  have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        (topChernPoly weightsP11112 ![2, 2] z₀ /
            (24 * (∏ i : Fin 5, (weightsP11112 i : ℂ)) ^ 3 * z₀ ^ 5)) *
          ((1 / z₁ ^ 5) *
            ((∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) z₀ z₁) /
              (polyQ weightsP11112 z₀ z₁ * (z₁ - z₀))) *
            ((∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) z₁ 1) /
              (polyQ weightsP11112 z₁ 1 * (2 * z₁ - z₀ - 1) *
                ∏ l : Fin 2, ((![2, 2] : Fin 2 → ℕ) l : ℂ) * z₁))) *
          ∏ q : Fin 3, (polyW q.val z₀ z₁ + polyW q.val z₁ 1) ^ (![0, 0, 4] q)) 0 =
        (2 * (z₁ + 1) * (2 * z₁ + 1) ^ 4) / (z₁ ^ 3 * (3 * (2 * z₁ - 1))) := by
    intro p hp
    filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    refine (residue_simple_pole
      (P := fun z₀ ↦ 2 * (z₁ + 1) * (z₀ + z₁) * (z₀ + 2 * z₁ + 1) ^ 4)
      (Q := fun z₀ ↦ 3 * z₁ ^ 3 * (z₁ - z₀) * (2 * z₁ - z₀ - 1)) 0
      (by fun_prop) (by fun_prop) (by simp [hz10, hu]) ?_).trans ?_
    · filter_upwards [eventually_nhdsNE_ne₂ 0 (-z₁) z₁ (neg_ne_zero.mpr hz10).symm hz10.symm,
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds (sub_ne_zero.mpr hu).symm)]
        with z₀ ⟨hz0, hz01, hz0z1⟩ hz0_21
      have hadd0 : z₀ + z₁ ≠ 0 := fun h ↦ hz01 (eq_neg_of_add_eq_zero_left h)
      have hadd1 : z₁ + 1 ≠ 0 := fun h ↦ hz1m1 (eq_neg_of_add_eq_zero_left h)
      have hz10_sub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz0z1.symm
      have h2z10 : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hz0_21 (by linear_combination -h)
      rw [topChernPoly_def, show 5 - 2 - 1 = 2 from rfl, chernCoeff_two_wci5, prod_wci5,
        prod_polyE_22, prod_polyE_22, polyQ_weightsP11112, polyQ_weightsP11112, Fin.prod_univ_two,
        Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
        show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
      dsimp; field_simp [hz0, hz10, hadd0, hadd1, hz10_sub, h2z10]; ring
    · field_simp [hz10, hu]; ring
  rw [residue_bezout_two (P := fun t ↦ 2 * (t + 1) * (2 * t + 1) ^ 4)
      (Q := fun t ↦ 3 * (2 * t - 1))
      (R := fun t ↦ 32 * t ^ 2 + 96 * t + 328)
      (-2 / 3 : ℂ) (-22 / 3 : ℂ) (-36 : ℂ) 0 (by fun_prop) (by fun_prop) (by fun_prop)
      (by norm_num) (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz)
      (fun _ ↦ by ring),
    residue_simple_pole (P := fun t ↦ 2 * (t + 3 / 2) * (2 * t + 2) ^ 4)
      (Q := fun t ↦ 6 * (t + 1 / 2) ^ 3) (1 / 2) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz; rw [hz]; congr 1 <;> ring)]
  norm_num

/-- Type (i) $\sigma = (1, 1)$ elliptic graph residue for $P(1, 1, 1, 1, 2 \mid 2, 2)$ at $d = 2$,
$n = (0, 0, 4)$. -/
theorem wciP11112_22_resTypeI_part11_d2 :
    resTypeI weightsP11112 ![2, 2] 2 ![0, 0, 4] part11 = 2 := by
  rw [resTypeI_two_part11_eq_of_sel (by decide) ha_wci5 sel_elliptic_wci5_d2]
  have hcongr : ∀ᶠ z₁ in 𝓝[≠] (0 : ℂ),
      TauCeti.Contour.residue (fun z₀ ↦
        ((1 / 2 : ℂ) / (24 * (∏ i : Fin 5, (weightsP11112 i : ℂ)) ^ 3 * z₀ ^ 5)) *
          (topChernPoly weightsP11112 ![2, 2] z₀ /
            (∏ l : Fin 2, ((![2, 2] : Fin 2 → ℕ) l : ℂ) * z₀)) *
          ((1 / z₁ ^ 5) *
            (((∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) z₀ z₁) /
                (polyQ weightsP11112 z₀ z₁ * (z₁ - z₀))) *
              ((∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) z₀ 1) /
                (polyQ weightsP11112 z₀ 1 * (1 - z₀))))) *
          ∏ p : Fin 3, (polyW p.val z₀ z₁ + polyW p.val z₀ 1) ^ (![0, 0, 4] p)) 0 =
        ((1 / 3 : ℂ) * (z₁ + 1) ^ 4) / z₁ ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
    have hz10 : z₁ ≠ 0 := hz₁
    refine (residue_simple_pole
      (P := fun z₀ ↦ (z₀ + z₁) * (z₀ + 1) * (2 * z₀ + z₁ + 1) ^ 4)
      (Q := fun z₀ ↦ 3 * z₁ ^ 3 * (z₁ - z₀) * (1 - z₀)) 0
      (by fun_prop) (by fun_prop) (by simp [hz10]) ?_).trans ?_
    · filter_upwards [eventually_nhdsNE_ne₂ 0 (-z₁) (-1) (neg_ne_zero.mpr hz10).symm (by norm_num)]
        with z₀ ⟨hz0, hz01, hz0m1⟩
      have hadd1 : z₀ + z₁ ≠ 0 := fun h ↦ hz01 (eq_neg_of_add_eq_zero_left h)
      have hadd2 : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
      rw [topChernPoly_def, show 5 - 2 - 1 = 2 from rfl, chernCoeff_two_wci5, prod_wci5,
        Fin.prod_univ_two, prod_polyE_22, prod_polyE_22, polyQ_weightsP11112, polyQ_weightsP11112,
        Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
        show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
      dsimp; field_simp [hz0, hz10, hadd1, hadd2]; ring
    · field_simp [hz10]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
  exact res_poly2 (1 / 3) (4 / 3) 2 fun z ↦ (1 / 3 : ℂ) * z + 4 / 3

/-- Type (ii) cyclic loop elliptic graph residue for $P(1, 1, 1, 1, 2 \mid 2, 2)$ at $d = 2$,
$n = (0, 0, 4)$. -/
theorem wciP11112_22_resTypeII_d2 :
    resTypeII weightsP11112 ![2, 2] 2 ![0, 0, 4] = -120 := by
  rw [resTypeII_two_eq_of_sel ha_wci5 sel_elliptic_wci5_d2]
  have hpt : ∀ z₀ : ℂ, z₀ ≠ 0 → z₀ ≠ -1 → z₀ ≠ 1 →
      integrandTypeII weightsP11112 ![2, 2] 2 ![0, 0, 4] ![z₀, 1] =
        (-4 * (z₀ + 1) ^ 6) / (z₀ ^ 3 * (z₀ - 1) ^ 2) := by
    intro z₀ hz0 hz0m1 hz01
    have hadd : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
    have hadd' : 1 + z₀ ≠ 0 := by rwa [add_comm]
    have hsub1 : 2 * z₀ - 1 - 1 ≠ 0 := fun h ↦ hz01 (by linear_combination h / 2)
    have hsub2 : (2 : ℂ) - z₀ - z₀ ≠ 0 := fun h ↦ hz01 (by linear_combination -h / 2)
    rw [seqLoopResidue_two_integrandTypeII_apply, prod_wci5, prod_polyE_22, prod_polyE_22,
      Fin.prod_univ_two, Fin.prod_univ_two, polyQ_weightsP11112, polyQ_weightsP11112,
      Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
    dsimp; field_simp [hz0, hadd, hadd', hsub1, hsub2]; ring
  rw [residue_bezout_two (P := fun t ↦ -4 * (t + 1) ^ 6) (Q := fun t ↦ (t - 1) ^ 2)
      (R := fun t ↦ -288 + 60 * t - 24 * t ^ 2 - 4 * t ^ 3) (-4) (-32) (-120) 0
      (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [eventually_nhdsNE_ne₂ 0 (-1) 1 (by norm_num) (by norm_num)] with z hz
          simpa using hpt z hz.1 hz.2.1 hz.2.2) (fun _ ↦ by ring),
    residue_bezout_one (P := fun t ↦ -4 * (t + 2) ^ 6) (Q := fun t ↦ (t + 1) ^ 3)
      (R := fun t ↦ -192 - 384 * t - 240 * t ^ 2 - 48 * t ^ 3 - 4 * t ^ 4) (-256) 0 1
      (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [eventually_nhdsNE_ne₂ 1 0 (-1) (by norm_num) (by norm_num)] with z hz
          rw [hpt z hz.2.1 hz.2.2 hz.1]; congr 1 <;> ring) (fun _ ↦ by ring)]
  norm_num

/-- **Non-vanishing Type (iii) Fano star-cluster residue** for $P(1, 1, 1, 1, 2 \mid 2, 2)$ at
$d = 2$, $n = (0, 0, 4)$ ($f = 1$, $\sigma = (1)$), equal to $24$. -/
theorem wciP11112_22_resTypeIII_d2 :
    (∑ f ∈ Finset.Ico 1 2, ∑ σ : Nat.Partition (2 - f),
      resTypeIII weightsP11112 ![2, 2] 2 ![0, 0, 4] f σ) = 24 ∧
      resTypeIII weightsP11112 ![2, 2] 2 ![0, 0, 4] 1 (Nat.Partition.indiscrete (2 - 1)) = 24 := by
  have hsum : (∑ f ∈ Finset.Ico 1 2, ∑ σ : Nat.Partition (2 - f),
      resTypeIII weightsP11112 ![2, 2] 2 ![0, 0, 4] f σ) = 24 := by
    rw [resTypeIII_two_eq_of_sel ha_wci5 sel_elliptic_wci5_d2]
    have houter : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
        TauCeti.Contour.residue (fun w ↦
          (1 / (24 * (∏ i : Fin 5, (weightsP11112 i : ℂ)) ^ 2)) *
            (-(((5 : ℂ) - 2) / 5) / w ^ 5 - ((5 : ℂ) + 2) / 5 / z₀ ^ 5) *
            (1 / ((w - z₀) ^ 2 * polyQ weightsP11112 w z₀)) *
            (∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) w z₀ /
              ((((![2, 2] : Fin 2 → ℕ) l : ℂ) * w) *
                (((![2, 2] : Fin 2 → ℕ) l : ℂ) * z₀))) *
            ((∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) z₀ 1) /
              (polyQ weightsP11112 z₀ 1 * (1 - z₀))) *
            ∏ p : Fin 3, (polyW p.val w z₀ + polyW p.val z₀ 1) ^ (![0, 0, 4] p)) z₀ =
          (2 * (z₀ + 1) * (3 * z₀ + 1) ^ 3) / (3 * z₀ ^ 3) := by
      filter_upwards [eventually_nhdsNE_ne₂ 0 (-1) 1 (by norm_num) (by norm_num)]
        with z₀ ⟨hz0, hz0m1, hz01⟩
      let K : ℂ := (z₀ + 1) / (30 * z₀ ^ 3 * (z₀ - 1))
      let h_w : ℂ → ℂ := fun w ↦
        ((3 * z₀ ^ 5 + 7 * w ^ 5) * (w + z₀) * (w + 2 * z₀ + 1) ^ 4) / ((w - z₀) ^ 2 * w ^ 5)
      have hcongr : ∀ᶠ w in 𝓝[≠] z₀,
          (1 / (24 * (∏ i : Fin 5, (weightsP11112 i : ℂ)) ^ 2)) *
            (-(((5 : ℂ) - 2) / 5) / w ^ 5 - ((5 : ℂ) + 2) / 5 / z₀ ^ 5) *
            (1 / ((w - z₀) ^ 2 * polyQ weightsP11112 w z₀)) *
            (∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) w z₀ /
              ((((![2, 2] : Fin 2 → ℕ) l : ℂ) * w) *
                (((![2, 2] : Fin 2 → ℕ) l : ℂ) * z₀))) *
            ((∏ l : Fin 2, polyE ((![2, 2] : Fin 2 → ℕ) l) z₀ 1) /
              (polyQ weightsP11112 z₀ 1 * (1 - z₀))) *
            ∏ p : Fin 3, (polyW p.val w z₀ + polyW p.val z₀ 1) ^ (![0, 0, 4] p) = K * h_w w := by
        filter_upwards [eventually_nhdsNE_ne₂ z₀ 0 (-z₀) hz0
          (fun h ↦ hz0 (by linear_combination h / 2))] with w ⟨hwz, hw0, hwneg⟩
        have hwadd : w + z₀ ≠ 0 := fun h ↦ hwneg (eq_neg_of_add_eq_zero_left h)
        have hz0m1' : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
        have h1z0 : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz01.symm
        have hz01' : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz01
        have hwz' : w - z₀ ≠ 0 := sub_ne_zero.mpr hwz
        rw [prod_wci5, prod_polyE_22, Fin.prod_univ_two, show (![2, 2] : Fin 2 → ℕ) 0 = 2 from rfl,
          show (![2, 2] : Fin 2 → ℕ) 1 = 2 from rfl, polyE_two_eq, polyQ_weightsP11112,
          polyQ_weightsP11112, Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl,
          show (1 : Fin 3).val = 1 from rfl, show (2 : Fin 3).val = 2 from rfl,
          polyW_two, polyW_two]
        dsimp [K, h_w]; field_simp [hz0, hw0, hwadd, hz0m1', h1z0, hz01', hwz']; ring
      have hres_w : TauCeti.Contour.residue h_w z₀ = 20 * (z₀ - 1) * (3 * z₀ + 1) ^ 3 :=
        residue_bezout_one
          (P := fun t ↦ (3 * z₀ ^ 5 + 7 * (z₀ + t) ^ 5) * (2 * z₀ + t) * (3 * z₀ + 1 + t) ^ 4)
          (Q := fun t ↦ (z₀ + t) ^ 5)
          (R := fun t ↦ 7 * t ^ 8 + (133 * z₀ + 28) * t ^ 7 +
            (1106 * z₀ ^ 2 + 448 * z₀ + 42) * t ^ 6 +
            (5292 * z₀ ^ 3 + 3080 * z₀ ^ 2 + 546 * z₀ + 28) * t ^ 5 +
            (15574 * z₀ ^ 4 + 11928 * z₀ ^ 3 + 3342 * z₀ ^ 2 + 440 * z₀ + 27) * t ^ 4 +
            (28289 * z₀ ^ 5 + 26512 * z₀ ^ 4 + 9666 * z₀ ^ 3 + 1708 * z₀ ^ 2 + 129 * z₀) * t ^ 3 +
            (30950 * z₀ ^ 6 + 33620 * z₀ ^ 5 + 14370 * z₀ ^ 4 + 2920 * z₀ ^ 3 + 240 * z₀ ^ 2) *
              t ^ 2 +
            (18870 * z₀ ^ 7 + 22940 * z₀ ^ 6 + 10920 * z₀ ^ 5 + 2420 * z₀ ^ 4 + 210 * z₀ ^ 3) * t +
            (4995 * z₀ ^ 8 + 6660 * z₀ ^ 7 + 3450 * z₀ ^ 6 + 820 * z₀ ^ 5 + 75 * z₀ ^ 4))
          (20 * z₀ * (3 * z₀ + 1) ^ 4) (20 * (z₀ - 1) * (3 * z₀ + 1) ^ 3) z₀
          (by fun_prop) (by fun_prop) (by fun_prop) (by simp [hz0])
          (Filter.Eventually.of_forall fun w ↦ by dsimp [h_w]; congr 1 <;> ring) (fun _ ↦ by ring)
      rw [TauCeti.Contour.residue_congr_nhdsNE hcongr, TauCeti.Contour.residue_const_mul, hres_w]
      dsimp [K]; have hz01' : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz01
      field_simp [hz0, hz01']; ring
    refine (TauCeti.Contour.residue_congr_nhdsNE
      (g := fun z₀ ↦ (2 * (z₀ + 1) * (3 * z₀ + 1) ^ 3) / (3 * z₀ ^ 3)) ?_).trans
      (res_poly2 (2 / 3) (20 / 3) 24 fun z ↦ 18 * z + 36)
    filter_upwards [houter] with z₀ hz₀
    rw [← hz₀]; congr 1
  exact ⟨hsum, by rwa [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
    sum_partition_one] at hsum⟩

/-- Type (iv) point-cluster elliptic graph residue for $P(1, 1, 1, 1, 2 \mid 2, 2)$ at $d = 2$,
$n = (0, 0, 4)$. -/
theorem wciP11112_22_resTypeIV_d2 :
    resTypeIV weightsP11112 ![2, 2] 2 ![0, 0, 4] = -64 / 3 := by
  rw [resTypeIV_eq _ _ (by decide) ha_wci5 hk_22, ite_eq_left sel_elliptic_wci5_d2,
    symmetricFactorR_def]
  simp [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_two, Fin.sum_univ_two,
    Fin.prod_univ_three, weightsP11112_def]; norm_num

private lemma coeff_ellipticBSeries_wci5 (hmN : 2 + 2 ≤ 5) (d r : ℕ) (hd : d ≠ 0) :
    MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) d ![0, 0, r])
      (ellipticBSeries weightsP11112 ![2, 2] hmN) =
      ellipticVirtualConst weightsP11112 ![2, 2] d ![0, 0, r] / (r.factorial : ℂ) := by
  have hfn : (fun p : Fin 3 ↦ (mirrorExponent (N := 5) (m := 2) d ![0, 0, r]) (some p)) =
      ![0, 0, r] := funext (mirrorExponent_some (N := 5) (m := 2) d ![0, 0, r])
  have hst : stripZeroOne (![0, 0, r] : Fin 3 → ℕ) = ![0, 0, r] := by
    ext p; rw [stripZeroOne_apply]; fin_cases p <;> simp
  rw [coeff_ellipticBSeries, mirrorExponent_none, ite_eq_right hd, mirrorExponent_some,
    mirrorExponent_some, ite_eq_left ⟨rfl, rfl⟩, hfn, hst]
  simp [multiFactorial_def, Fin.prod_univ_three]

/-- Complete B-model genus-$1$ virtual constants and $F_1^B$ coefficients up to $q^2$ for
$P(1, 1, 1, 1, 2 \mid 2, 2)$ (Section 5.4, line 842). -/
theorem wciP11112_22_ellipticBSeries_up_to_d2 :
    let hmN : 2 + 2 ≤ 5 := by decide
    genusOneDegreeZeroConst weightsP11112 ![2, 2] = -1 / 6 ∧
      ellipticVirtualConst weightsP11112 ![2, 2] 1 ![0, 0, 2] = -1 ∧
      ellipticVirtualConst weightsP11112 ![2, 2] 2 ![0, 0, 4] = -262 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2])
        (ellipticBSeries weightsP11112 ![2, 2] hmN) = -1 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 4])
        (ellipticBSeries weightsP11112 ![2, 2] hmN) = -131 / 36 := by
  intro hmN
  have hg10 : genusOneDegreeZeroConst weightsP11112 ![2, 2] = -1 / 6 := by
    rw [genusOneDegreeZeroConst_def]
    change -((∏ l : Fin 2, _) / (24 * ∏ i : Fin 5, _)) * chernCoeff _ _ 1 = _
    rw [chernCoeff_one]
    simp [Fin.sum_univ_five, Fin.sum_univ_two, Fin.prod_univ_five, weightsP11112_def]; norm_num
  have hel1 : ellipticVirtualConst weightsP11112 ![2, 2] 1 ![0, 0, 2] = -1 := by
    have hsel1 : SatisfiesGWSelectionRule weightsP11112 ![2, 2] 1 1 ![0, 0, 2] := by
      rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_wci5, Fin.sum_univ_three]; decide
    rw [ellipticVirtualConst_one_closed_eq (by decide) ha_wci5 hk_22 rfl hsel1,
      resTypeIV_eq _ _ le_rfl ha_wci5 hk_22, ite_eq_left hsel1, chernCoeff_two_wci5,
      symmetricFactorR_def]
    simp [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.prod_univ_three, weightsP11112_def]; norm_num
  have hel2 : ellipticVirtualConst weightsP11112 ![2, 2] 2 ![0, 0, 4] = -262 / 3 := by
    rw [ellipticVirtualConst_of_pos _ _ (by decide : 1 ≤ 2), sum_partition_two,
      wciP11112_22_resTypeI_indiscrete_d2, wciP11112_22_resTypeI_part11_d2,
      wciP11112_22_resTypeII_d2, wciP11112_22_resTypeIII_d2.1, wciP11112_22_resTypeIV_d2]
    norm_num
  exact ⟨hg10, hel1, hel2,
    by rw [coeff_ellipticBSeries_wci5 hmN 1 2 one_ne_zero, hel1]; norm_num [Nat.factorial],
    by rw [coeff_ellipticBSeries_wci5 hmN 2 4 two_ne_zero, hel2]; norm_num [Nat.factorial]⟩

/-! #### Degree-2 Polynomial Mirror Inversion, $F_1^A$, and Table 8 Invariants -/

private def wci5FwdPoly : MirrorVar 5 2 → MvPolynomial (MirrorVar 5 2) ℂ
  | none => MvPolynomial.X none + 3 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 2
  | some p =>
    ![MvPolynomial.X (some 0) + 2 * MvPolynomial.X none * MvPolynomial.X (some 2) +
        10 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 3,
      MvPolynomial.X (some 1) + 3 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2 +
        786 * MvPolynomial.C (1 / 36) * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 4,
      MvPolynomial.X (some 2) + 2 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 3 +
        1878 * MvPolynomial.C (1 / 90) * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 5] p

private def wci5CandPoly : MirrorVar 5 2 → MvPolynomial (MirrorVar 5 2) ℂ
  | none => MvPolynomial.X none * (1 - 3 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2)
  | some p =>
    ![MvPolynomial.X (some 0) - 2 * MvPolynomial.X none * MvPolynomial.X (some 2),
      MvPolynomial.X (some 1) - 3 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2 -
        30 * MvPolynomial.C (1 / 36) * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 4,
      MvPolynomial.X (some 2) - 2 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 3 -
        258 * MvPolynomial.C (1 / 90) * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 5] p

private lemma wci5_monomial_eq (c : ℂ) (d r : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X none ^ d *
      MvPolynomial.X (some 2) ^ r : MvPolynomial (MirrorVar 5 2) ℂ) =
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) d ![0, 0, r]) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_eq_smul_one,
    show (1 : MvPolynomial (MirrorVar 5 2) ℂ) = MvPolynomial.monomial 0 1 from rfl,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, zero_add, mul_one, mul_one]
  refine congrArg (MvPolynomial.monomial · c) ?_
  ext v; cases v with
  | none => rw [mirrorExponent_none]; simp
  | some p => rw [mirrorExponent_some]; fin_cases p <;> simp

private lemma wci5_exp_inj {d₁ r₁ d₂ r₂ : ℕ}
    (h : mirrorExponent (N := 5) (m := 2) d₁ ![0, 0, r₁] =
      mirrorExponent (N := 5) (m := 2) d₂ ![0, 0, r₂]) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  have hd := congrArg (· none) h; have hr := congrArg (· (some 2)) h
  rw [mirrorExponent_none, mirrorExponent_none] at hd
  rw [mirrorExponent_some, mirrorExponent_some] at hr
  exact ⟨hd, hr⟩

private lemma wci5_eq_mirrorExp {e : MirrorVar 5 2 →₀ ℕ}
    (h : ∀ q : Fin 3, q.val < 2 → e (some q) = 0) :
    e = mirrorExponent (N := 5) (m := 2) (e none) ![0, 0, e (some 2)] := by
  conv_lhs => rw [eq_mirrorExponent e]
  congr 1; ext q; fin_cases q <;> [exact h 0 (by decide); exact h 1 (by decide); rfl]

private lemma wci5_coeff_triPoly (p : Fin 3) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ)
    (e : MirrorVar 5 2 →₀ ℕ) :
    (MvPolynomial.C c₀ * MvPolynomial.X (some p) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁]) c₁ +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂]) c₂).coeff e =
    (if Finsupp.single (some p) 1 = e then c₀ else 0) +
      (if mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁] = e then c₁ else 0) +
      (if mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂] = e then c₂ else 0) := by
  simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]

private lemma wci5_triPoly_eval (p : Fin 3) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ) :
    let P : MvPolynomial (MirrorVar 5 2) ℂ :=
      MvPolynomial.C c₀ * MvPolynomial.X (some p) +
        MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁]) c₁ +
        MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂]) c₂
    P.coeff (Finsupp.single (some p) 1) = c₀ ∧
      P.coeff (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁]) = c₁ ∧
      P.coeff (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂]) = c₂ := by
  have hne0 : ∀ (d r : ℕ), 1 ≤ d →
      mirrorExponent (N := 5) (m := 2) d ![0, 0, r] ≠ Finsupp.single (some p) 1 := fun d r hd h ↦ by
    have := congrArg (· none) h; rw [mirrorExponent_none, Finsupp.single_eq_of_ne (by simp)] at this
    omega
  have hne12 : mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁] ≠
      mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂] :=
    fun h ↦ by have := (wci5_exp_inj h).1; omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [wci5_coeff_triPoly]
  · rw [ite_eq_left rfl, ite_eq_right (hne0 1 r₁ le_rfl),
      ite_eq_right (hne0 2 r₂ (by decide))]; ring
  · rw [ite_eq_right (hne0 1 r₁ le_rfl).symm, ite_eq_left rfl, ite_eq_right hne12.symm]; ring
  · rw [ite_eq_right (hne0 2 r₂ (by decide)).symm, ite_eq_right hne12, ite_eq_left rfl]; ring

private lemma wci5_series_eq_triPoly {G : MvPowerSeries (MirrorVar 5 2) ℂ}
    (p : Fin 3) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ)
    (h0 : ∀ e : MirrorVar 5 2 →₀ ℕ, e none = 0 →
      MvPowerSeries.coeff e G = if e = Finsupp.single (some p) 1 then c₀ else 0)
    (hnlt2 : ∀ e : MirrorVar 5 2 →₀ ℕ, e none ≠ 0 →
      (¬ ∀ q : Fin 3, q.val < 2 → e (some q) = 0) → MvPowerSeries.coeff e G = 0)
    (hd1 : MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁]) G = c₁)
    (hd1_zero : ∀ r : ℕ, r ≠ r₁ →
      MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r]) G = 0)
    (hd2 : MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂]) G = c₂)
    (hd2_zero : ∀ r : ℕ, r ≠ r₂ →
      MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r]) G = 0)
    {e : MirrorVar 5 2 →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e G =
      (MvPolynomial.C c₀ * MvPolynomial.X (some p) +
        MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁]) c₁ +
        MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂]) c₂).coeff e := by
  rw [wci5_coeff_triPoly]
  rcases eq_or_ne (e none) 0 with he0 | he_pos
  · have hne1 : mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁] ≠ e := fun h ↦ by
      have := congrArg (· none) h; rw [mirrorExponent_none, he0] at this; omega
    have hne2 : mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂] ≠ e := fun h ↦ by
      have := congrArg (· none) h; rw [mirrorExponent_none, he0] at this; omega
    rw [h0 e he0, ite_eq_right hne1, ite_eq_right hne2, add_zero, add_zero]
    by_cases hx : e = Finsupp.single (some p) 1 <;> simp [hx, eq_comm]
  · have hne_s : Finsupp.single (some p) 1 ≠ e := fun h ↦ by
      have := congrArg (· none) h
      rw [Finsupp.single_eq_of_ne (by simp)] at this
      exact he_pos this.symm
    rw [ite_eq_right hne_s, zero_add]
    by_cases hlt2 : ∀ q : Fin 3, q.val < 2 → e (some q) = 0
    · have he_eq := wci5_eq_mirrorExp hlt2
      rcases (by omega : e none = 1 ∨ e none = 2) with h1 | h2
      · rw [h1] at he_eq; rw [he_eq]
        have hne2 : mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂] ≠
            mirrorExponent (N := 5) (m := 2) 1 ![0, 0, e (some 2)] :=
          fun h ↦ by have := (wci5_exp_inj h).1; omega
        rw [ite_eq_right hne2, add_zero]
        by_cases hr : e (some 2) = r₁
        · rw [hr, hd1, ite_eq_left rfl]
        · rw [hd1_zero _ hr, ite_eq_right (fun h ↦ hr (wci5_exp_inj h).2.symm)]
      · rw [h2] at he_eq; rw [he_eq]
        have hne1 : mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁] ≠
            mirrorExponent (N := 5) (m := 2) 2 ![0, 0, e (some 2)] :=
          fun h ↦ by have := (wci5_exp_inj h).1; omega
        rw [ite_eq_right hne1, zero_add]
        by_cases hr : e (some 2) = r₂
        · rw [hr, hd2, ite_eq_left rfl]
        · rw [hd2_zero _ hr, ite_eq_right (fun h ↦ hr (wci5_exp_inj h).2.symm)]
    · rw [hnlt2 e he_pos hlt2,
        ite_eq_right (fun h ↦ hlt2 fun q hq ↦ by
          rw [← h, mirrorExponent_some]
          rcases q with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; simp at hq]),
        ite_eq_right (fun h ↦ hlt2 fun q hq ↦ by
          rw [← h, mirrorExponent_some]
          rcases q with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; simp at hq]),
        add_zero]

private lemma wci5_coord_agree (p : Fin 3) (c₁ c₂ : ℂ) (r₁ r₂ : ℕ)
    (hc₁ : MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁])
      (mirrorCoordSeries weightsP11112 ![2, 2] (by decide) p) = c₁)
    (hc₂ : MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂])
      (mirrorCoordSeries weightsP11112 ![2, 2] (by decide) p) = c₂)
    (hr₁ : r₁ = p.val + 1) (hr₂ : r₂ = p.val + 3)
    {e' : MirrorVar 5 2 →₀ ℕ} (he' : e' none ≤ 2) :
    MvPowerSeries.coeff e' (mirrorCoordSeries weightsP11112 ![2, 2] (by decide) p) =
      (MvPolynomial.C 1 * MvPolynomial.X (some p) +
        MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, r₁]) c₁ +
        MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, r₂]) c₂).coeff e' := by
  have hlt2_vec : ∀ r : ℕ, ∀ q : Fin 3, q.val < 2 → (![0, 0, r] : Fin 3 → ℕ) q = 0 :=
    fun _ q hq ↦ by rcases q with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; simp at hq]
  have hvan : ∀ (d r : ℕ), 1 ≤ d → 2 * d + p.val ≠ r + 1 →
      MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) d ![0, 0, r])
        (mirrorCoordSeries weightsP11112 ![2, 2] (by decide) p) = 0 := fun d r hd hne ↦ by
    have hfn : (fun q : Fin 3 ↦ (mirrorExponent (N := 5) (m := 2) d ![0, 0, r]) (some q)) =
        ![0, 0, r] := funext (mirrorExponent_some (N := 5) (m := 2) d ![0, 0, r])
    rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
      ite_eq_left (Or.inr fun q hq ↦ by rw [mirrorExponent_some]; exact hlt2_vec r q hq),
      mirrorExponent_none, hfn, genusZeroVirtualConst_eq_zero_of_not_sel ha_wci5 hd,
      zero_div, mul_zero]
    rw [firstChernCoeff_wci5, Fin.sum_univ_three]
    change (2 : ℤ) * (d : ℤ) + (5 - 2 - 2) ≠
      ((5 - 2 - 1 - p.val : ℕ) : ℤ) + 0 + (0 + 0 + (r : ℤ) * 1)
    have h2p : ((5 - 2 - 1 - p.val : ℕ) : ℤ) = 2 - (p.val : ℤ) := by
      have : p.val ≤ 2 := by omega
      omega
    rw [h2p]; omega
  refine wci5_series_eq_triPoly p 1 c₁ c₂ r₁ r₂
    (fun e₀ he0 ↦ ?_) (fun e₀ he_pos hn ↦ ?_) hc₁
    (fun r hr ↦ hvan 1 r le_rfl (by omega)) hc₂ (fun r hr ↦ hvan 2 r (by decide) (by omega)) he'
  · have htail0 := coeff_eq_zero_of_novikov_lt
      (one_le_weightedOrder_mirrorCoordTail weightsP11112 ![2, 2] (by decide) ha_wci5 hk_22 p)
      (by omega : e₀ none < 1)
    rw [mirrorCoordTail_def, map_sub, sub_eq_zero] at htail0
    rw [htail0, MvPowerSeries.coeff_X]
  · rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
      ite_eq_right (fun h ↦ h.elim he_pos hn), mul_zero]

private lemma wci5_fwd_agree (v : MirrorVar 5 2) (e : MirrorVar 5 2 →₀ ℕ) (he : e none ≤ 2) :
    MvPowerSeries.coeff e (mirrorSubstMap weightsP11112 ![2, 2] (by decide) v) =
      (wci5FwdPoly v).coeff e := by
  rcases wciP11112_22_mirrorMap_up_to_d2 with ⟨hm01, hm02, hm11, hm12, hm21, hm22⟩
  cases v with
  | none =>
    let P_t1 : MvPolynomial (MirrorVar 5 2) ℂ :=
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 2]) 3
    have ht1 : ∀ e' : MirrorVar 5 2 →₀ ℕ, e' none < 2 →
        MvPowerSeries.coeff e' (mirrorCoordTail weightsP11112 ![2, 2] (by decide) 1) =
          P_t1.coeff e' := fun e' he1 ↦ by
      rw [mirrorCoordTail_def, map_sub,
        wci5_coord_agree 1 3 (131 / 6) 2 4 hm11 hm12 rfl rfl (by omega),
        wci5_coeff_triPoly, MvPowerSeries.coeff_X]
      have hne2 : mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 4] ≠ e' := fun h ↦ by
        have := congrArg (· none) h; rw [mirrorExponent_none] at this; omega
      rw [ite_eq_right hne2, add_zero]
      dsimp [P_t1]; rw [MvPolynomial.coeff_monomial]
      by_cases hx : e' = Finsupp.single (some 1) 1
      · subst hx
        have hne1 : mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 2] ≠ Finsupp.single (some 1) 1 :=
          fun h ↦ by
            have := congrArg (· none) h
            rw [mirrorExponent_none, Finsupp.single_eq_of_ne (by simp)] at this; omega
        rw [ite_eq_left rfl, ite_eq_right hne1]; norm_num
      · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, zero_add, sub_zero, eq_comm]
    have hord := approxMirrorInv_mirrorNovikov_trunc weightsP11112 ![2, 2] (by decide) ha_wci5
      hk_22 2 P_t1 ht1
    have hpoly_eq : (MvPolynomial.X none *
        ∑ r ∈ Finset.range 2, MvPolynomial.C ((r.factorial : ℂ)⁻¹) * P_t1 ^ r :
          MvPolynomial (MirrorVar 5 2) ℂ) = wci5FwdPoly none := by
      dsimp [P_t1, wci5FwdPoly]; rw [← wci5_monomial_eq 3 1 2]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.factorial]
      rw [show (MvPolynomial.C (3 : ℂ) : MvPolynomial (MirrorVar 5 2) ℂ) = 3 from map_ofNat _ 3]
      ring
    rw [hpoly_eq] at hord
    simpa [MvPolynomial.coeff_coe] using (approxMirrorInv_le_weightedOrder_sub_iff 2).mp hord e he
  | some p =>
    rw [mirrorSubstMap_some]; fin_cases p
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
        wci5_coord_agree 0 2 10 1 3 hm01 hm02 rfl rfl he,
        ← wci5_monomial_eq, ← wci5_monomial_eq]; dsimp [wci5FwdPoly]
      simp only [pow_one, map_ofNat]; ring
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
        wci5_coord_agree 1 3 (131 / 6) 2 4 hm11 hm12 rfl rfl he,
        ← wci5_monomial_eq, ← wci5_monomial_eq]; dsimp [wci5FwdPoly]
      rw [show MvPolynomial.C (131 / 6 : ℂ) = 786 * MvPolynomial.C (1 / 36 : ℂ) by
        rw [← map_ofNat MvPolynomial.C 786, ← map_mul]; congr 1; norm_num]
      simp only [map_ofNat]; ring
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
        wci5_coord_agree 2 2 (313 / 15) 3 5 hm21 hm22 rfl rfl he,
        ← wci5_monomial_eq, ← wci5_monomial_eq]; dsimp [wci5FwdPoly]
      rw [show MvPolynomial.C (313 / 15 : ℂ) = 1878 * MvPolynomial.C (1 / 90 : ℂ) by
        rw [← map_ofNat MvPolynomial.C 1878, ← map_mul]; congr 1; norm_num]
      simp only [map_ofNat]; ring

private lemma wci5_cand_dvd :
    ∃ R : MirrorVar 5 2 → MvPolynomial (MirrorVar 5 2) ℂ,
      ∀ v : MirrorVar 5 2,
        MvPolynomial.aeval wci5CandPoly (wci5FwdPoly v) - MvPolynomial.X v =
          MvPolynomial.X none ^ 3 * R v := by
  let Qv : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.X none
  let T2 : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.X (some 2)
  let v36 : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.C (1 / 36)
  let v90 : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.C (1 / 90)
  let U : MvPolynomial (MirrorVar 5 2) ℂ := 1 - 3 * Qv * T2 ^ 2
  let V : MvPolynomial (MirrorVar 5 2) ℂ := -6 * T2 ^ 2 + 9 * Qv * T2 ^ 4
  let B : MvPolynomial (MirrorVar 5 2) ℂ := -2 * T2 ^ 3 - 258 * v90 * Qv * T2 ^ 5
  let P2 : MvPolynomial (MirrorVar 5 2) ℂ := 2 * T2 * B + Qv * B ^ 2
  let P3 : MvPolynomial (MirrorVar 5 2) ℂ := 3 * T2 ^ 2 * B + 3 * Qv * T2 * B ^ 2 + Qv ^ 2 * B ^ 3
  let P4 : MvPolynomial (MirrorVar 5 2) ℂ := 4 * T2 ^ 3 * B + 6 * Qv * T2 ^ 2 * B ^ 2 +
    4 * Qv ^ 2 * T2 * B ^ 3 + Qv ^ 3 * B ^ 4
  let P5 : MvPolynomial (MirrorVar 5 2) ℂ := 5 * T2 ^ 4 * B + 10 * Qv * T2 ^ 3 * B ^ 2 +
    10 * Qv ^ 2 * T2 ^ 2 * B ^ 3 + 5 * Qv ^ 3 * T2 * B ^ 4 + Qv ^ 4 * B ^ 5
  have hv36 : (36 : MvPolynomial (MirrorVar 5 2) ℂ) * v36 = 1 := by
    dsimp [v36]; rw [← map_ofNat MvPolynomial.C 36, ← map_mul]
    rw [show (36 : ℂ) * (1 / 36) = 1 by norm_num, map_one]
  have hv90 : (90 : MvPolynomial (MirrorVar 5 2) ℂ) * v90 = 1 := by
    dsimp [v90]; rw [← map_ofNat MvPolynomial.C 90, ← map_mul]
    rw [show (90 : ℂ) * (1 / 90) = 1 by norm_num, map_one]
  let R : MirrorVar 5 2 → MvPolynomial (MirrorVar 5 2) ℂ := fun
    | none => 3 * V * T2 ^ 2 + 3 * U ^ 2 * P2
    | some p =>
      ![-516 * v90 * T2 ^ 5 - 6 * T2 ^ 2 * B + 10 * V * T2 ^ 3 + 10 * U ^ 2 * P3,
        -1548 * v90 * T2 ^ 6 + 3 * B ^ 2 - 9 * T2 ^ 2 * P2 + 786 * v36 * V * T2 ^ 4 +
          786 * v36 * U ^ 2 * P4,
        -1548 * v90 * T2 ^ 7 + 6 * T2 * B ^ 2 + 2 * Qv * B ^ 3 - 6 * T2 ^ 2 * P3 +
          1878 * v90 * V * T2 ^ 5 + 1878 * v90 * U ^ 2 * P5] p
  refine ⟨R, fun v ↦ ?_⟩
  cases v with
  | none =>
    dsimp [wci5FwdPoly]
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
    dsimp [wci5CandPoly, R, U, V, P2, B, Qv, T2, v90]; ring
  | some p =>
    fin_cases p
    · dsimp [wci5FwdPoly]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
      dsimp [wci5CandPoly, R, U, V, P3, B, Qv, T2, v90]; ring
    · dsimp [wci5FwdPoly]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rw [show (algebraMap ℂ (MvPolynomial (MirrorVar 5 2) ℂ)) (1 / 36) = v36 from rfl]
      dsimp [wci5CandPoly, R, U, V, P2, P4, B, Qv, T2, v36, v90]
      linear_combination 21 * Qv ^ 2 * T2 ^ 4 * hv36
    · dsimp [wci5FwdPoly]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rw [show (algebraMap ℂ (MvPolynomial (MirrorVar 5 2) ℂ)) (1 / 90) = v90 from rfl]
      dsimp [wci5CandPoly, R, U, V, P3, P5, B, Qv, T2, v90]
      linear_combination 18 * Qv ^ 2 * T2 ^ 5 * hv90

private lemma wci5_inv_eq_cand (v : MirrorVar 5 2) {e : MirrorVar 5 2 →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e (mirrorInvSubstMap weightsP11112 ![2, 2] (by decide) v) =
      (wci5CandPoly v).coeff e := by
  obtain ⟨R, hR⟩ := wci5_cand_dvd
  refine approxMirrorInv_coeff_eq_of_mvPoly_approx weightsP11112 ![2, 2] (by decide) ha_wci5 hk_22 2
    wci5FwdPoly wci5CandPoly ?_ ?_ wci5_fwd_agree ?_ v he
  · rintro (_ | p); · simp [wci5CandPoly]
    · fin_cases p <;> simp [wci5CandPoly]
  · intro e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (K := 1)
      (R := 1 - 3 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2)
      (by simp [wci5CandPoly]) (by omega)
  · intro w e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (hR w) (by omega)

/-- Inverse mirror map coefficients for $P(1, 1, 1, 1, 2 \mid 2, 2)$ across $x^0, x^1, x^2$ up
to $Q^2$ (Section 5.4, lines 835–837, confirming that the $Q^2 (t^2)^3$ term in $x^0$ vanishes). -/
theorem wciP11112_22_inverseMirrorMap_up_to_d2 :
    let hmN : 2 + 2 ≤ 5 := by decide
    let I := mirrorInvSubstMap weightsP11112 ![2, 2] hmN
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1]) (I (some 0)) = -2 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 3]) (I (some 0)) = 0 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2]) (I (some 1)) = -3 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 4]) (I (some 1)) = -5 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3]) (I (some 2)) = -2 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 5]) (I (some 2)) = -43 / 15 := by
  intro hmN I
  have h0 : wci5CandPoly (some 0) = MvPolynomial.C 1 * MvPolynomial.X (some 0) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 1]) (-2) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 3]) 0 := by
    rw [MvPolynomial.monomial_zero, add_zero, ← wci5_monomial_eq]; dsimp [wci5CandPoly]
    simp only [pow_one, map_neg, map_ofNat]; ring
  have h1 : wci5CandPoly (some 1) = MvPolynomial.C 1 * MvPolynomial.X (some 1) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 2]) (-3) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 4]) (-5 / 6) := by
    rw [← wci5_monomial_eq, ← wci5_monomial_eq]; dsimp [wci5CandPoly]
    rw [show MvPolynomial.C (-5 / 6 : ℂ) = -30 * MvPolynomial.C (1 / 36 : ℂ) by
      rw [show (-30 : MvPolynomial (MirrorVar 5 2) ℂ) = MvPolynomial.C (-30) by
        rw [map_neg, map_ofNat], ← map_mul]; congr 1; norm_num]
    simp only [map_neg, map_ofNat]; ring
  have h2 : wci5CandPoly (some 2) = MvPolynomial.C 1 * MvPolynomial.X (some 2) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 3]) (-2) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 5]) (-43 / 15) := by
    rw [← wci5_monomial_eq, ← wci5_monomial_eq]; dsimp [wci5CandPoly]
    rw [show MvPolynomial.C (-43 / 15 : ℂ) = -258 * MvPolynomial.C (1 / 90 : ℂ) by
      rw [show (-258 : MvPolynomial (MirrorVar 5 2) ℂ) = MvPolynomial.C (-258) by
        rw [map_neg, map_ofNat], ← map_mul]; congr 1; norm_num]
    simp only [map_neg, map_ofNat]; ring
  rcases wci5_triPoly_eval 0 1 (-2) 0 1 3 with ⟨_, he01, he02⟩
  rcases wci5_triPoly_eval 1 1 (-3) (-5 / 6) 2 4 with ⟨_, he11, he12⟩
  rcases wci5_triPoly_eval 2 1 (-2) (-43 / 15) 3 5 with ⟨_, he21, he22⟩
  dsimp only [I]
  exact ⟨by rw [wci5_inv_eq_cand _ (by rw [mirrorExponent_none]; decide), h0, he01],
    by rw [wci5_inv_eq_cand _ (by rw [mirrorExponent_none]), h0, he02],
    by rw [wci5_inv_eq_cand _ (by rw [mirrorExponent_none]; decide), h1, he11],
    by rw [wci5_inv_eq_cand _ (by rw [mirrorExponent_none]), h1, he12],
    by rw [wci5_inv_eq_cand _ (by rw [mirrorExponent_none]; decide), h2, he21],
    by rw [wci5_inv_eq_cand _ (by rw [mirrorExponent_none]), h2, he22]⟩

private lemma wci5_PB_aeval_dvd :
    let P_B : MvPolynomial (MirrorVar 5 2) ℂ :=
      -MvPolynomial.C (1 / 6) * MvPolynomial.X (some 1) -
        MvPolynomial.C (1 / 2) * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2 -
        131 * MvPolynomial.C (1 / 36) * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 4
    let P_A : MvPolynomial (MirrorVar 5 2) ℂ := -MvPolynomial.C (1 / 6) * MvPolynomial.X (some 1)
    ∃ R_B : MvPolynomial (MirrorVar 5 2) ℂ,
      MvPolynomial.aeval wci5CandPoly P_B - P_A = MvPolynomial.X none ^ 3 * R_B := by
  intro P_B P_A
  let Qv : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.X none
  let T2 : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.X (some 2)
  let v36 : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.C (1 / 36)
  let v90 : MvPolynomial (MirrorVar 5 2) ℂ := MvPolynomial.C (1 / 90)
  let U : MvPolynomial (MirrorVar 5 2) ℂ := 1 - 3 * Qv * T2 ^ 2
  let V : MvPolynomial (MirrorVar 5 2) ℂ := -6 * T2 ^ 2 + 9 * Qv * T2 ^ 4
  let B : MvPolynomial (MirrorVar 5 2) ℂ := -2 * T2 ^ 3 - 258 * v90 * Qv * T2 ^ 5
  let P2 : MvPolynomial (MirrorVar 5 2) ℂ := 2 * T2 * B + Qv * B ^ 2
  let P4 : MvPolynomial (MirrorVar 5 2) ℂ := 4 * T2 ^ 3 * B + 6 * Qv * T2 ^ 2 * B ^ 2 +
    4 * Qv ^ 2 * T2 * B ^ 3 + Qv ^ 3 * B ^ 4
  have hv36 : (36 : MvPolynomial (MirrorVar 5 2) ℂ) * v36 = 1 := by
    dsimp [v36]; rw [← map_ofNat MvPolynomial.C 36, ← map_mul]
    rw [show (36 : ℂ) * (1 / 36) = 1 by norm_num, map_one]
  refine ⟨-18 * v36 * (-516 * v90 * T2 ^ 6 + B ^ 2 - 3 * T2 ^ 2 * P2) -
      131 * v36 * V * T2 ^ 4 - 131 * v36 * U ^ 2 * P4, ?_⟩
  dsimp [P_B, P_A]
  simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]
  rw [show MvPolynomial.C (1 / 6 : ℂ) = 6 * v36 by
      dsimp [v36]; rw [← map_ofNat MvPolynomial.C 6, ← map_mul]; congr 1; norm_num,
    show (algebraMap ℂ (MvPolynomial (MirrorVar 5 2) ℂ)) (1 / 6) = 6 * v36 by
      dsimp [v36]; rw [← map_ofNat MvPolynomial.C 6, ← map_mul]; congr 1; norm_num,
    show (algebraMap ℂ (MvPolynomial (MirrorVar 5 2) ℂ)) (1 / 2) = 18 * v36 by
      dsimp [v36]; rw [← map_ofNat MvPolynomial.C 18, ← map_mul]; congr 1; norm_num,
    show (algebraMap ℂ (MvPolynomial (MirrorVar 5 2) ℂ)) (1 / 36) = v36 from rfl]
  dsimp [wci5CandPoly, U, V, P2, P4, B, Qv, T2, v36, v90]
  linear_combination 5 * v36 * Qv ^ 2 * T2 ^ 4 * hv36

/-- A-model genus-$1$ generating series $F_1^A = -\frac{t^1}{6} + \cdots$ and Table 8 invariants
$n_1 = 4$, $n_2 = 8$, $m_1 = 0$, $m_2 = 0$ on $P(1, 1, 1, 1, 2 \mid 2, 2)$ (Section 5.4,
lines 843–857). -/
theorem wciP11112_22_ellipticASeries_and_gw_up_to_d2 :
    let hmN : 2 + 2 ≤ 5 := by decide
    MvPowerSeries.coeff (Finsupp.single (some 1) 1)
        (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = -1 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2])
        (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = 0 ∧
      mirrorGWOne weightsP11112 ![2, 2] hmN 1 ![0, 0, 2] = 0 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 4])
        (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = 0 ∧
      mirrorGWOne weightsP11112 ![2, 2] hmN 2 ![0, 0, 4] = 0 ∧
      mirrorGWZero weightsP11112 ![2, 2] hmN 2 1 1 0 = 4 ∧
      mirrorGWZero weightsP11112 ![2, 2] hmN 2 2 2 ![0, 0, 1] = 8 := by
  intro hmN
  rcases wciP11112_22_ellipticBSeries_up_to_d2 with ⟨hg10, _, _, hB1, hB2⟩
  rcases wci5_g0_values with ⟨_, _, _, hw21, _, _, _, hw22⟩
  obtain ⟨R, hR⟩ := wci5_cand_dvd
  let P_B : MvPolynomial (MirrorVar 5 2) ℂ :=
    -MvPolynomial.C (1 / 6) * MvPolynomial.X (some 1) -
      MvPolynomial.C (1 / 2) * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2 -
      131 * MvPolynomial.C (1 / 36) * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 4
  have hPB_form : P_B = MvPolynomial.C (-1 / 6) * MvPolynomial.X (some 1) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 2]) (-1 / 2) +
      MvPolynomial.monomial (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 4]) (-131 / 36) := by
    rw [← wci5_monomial_eq, ← wci5_monomial_eq]; dsimp [P_B]
    rw [show MvPolynomial.C (-1 / 6 : ℂ) = -MvPolynomial.C (1 / 6 : ℂ) by
          rw [← map_neg]; congr 1; norm_num,
      show MvPolynomial.C (-1 / 2 : ℂ) = -MvPolynomial.C (1 / 2 : ℂ) by
          rw [← map_neg]; congr 1; norm_num,
      show MvPolynomial.C (-131 / 36 : ℂ) = -131 * MvPolynomial.C (1 / 36 : ℂ) by
        rw [show (-131 : MvPolynomial (MirrorVar 5 2) ℂ) = MvPolynomial.C (-131) by
          rw [map_neg, map_ofNat], ← map_mul]; congr 1; norm_num]
    simp only [pow_one]; ring
  have hB_van : ∀ (d r : ℕ), 1 ≤ d → 2 * d ≠ r →
      MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) d ![0, 0, r])
        (ellipticBSeries weightsP11112 ![2, 2] hmN) = 0 := fun d r hd hne ↦ by
    rw [coeff_ellipticBSeries, mirrorExponent_none, ite_eq_right (by omega), mirrorExponent_some,
      mirrorExponent_some, ite_eq_left ⟨rfl, rfl⟩,
      ellipticVirtualConst_eq_zero_of_not_sel hd (by decide) ha_wci5 hk_22, zero_div]
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_wci5, Fin.sum_univ_three]
    simp only [stripZeroOne_apply, mirrorExponent_some]
    change (2 : ℤ) * (d : ℤ) ≠ 0 + 0 + (r : ℤ) * 1; omega
  have hPB_agree : ∀ e : MirrorVar 5 2 →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (ellipticBSeries weightsP11112 ![2, 2] hmN) = P_B.coeff e :=
    fun e he ↦ by
    rw [hPB_form]
    exact wci5_series_eq_triPoly 1 (-1 / 6) (-1 / 2) (-131 / 36) 2 4
      (fun e₀ he0 ↦ by
        rw [coeff_ellipticBSeries, ite_eq_left he0, hg10,
          show (⟨1, by omega⟩ : Fin 3) = (1 : Fin 3) from rfl]; push_cast; rfl)
      (fun e₀ he_pos hn ↦ by
        rw [coeff_ellipticBSeries, ite_eq_right he_pos, ite_eq_right]
        rintro ⟨h0, h1⟩; exact hn fun q hq ↦ by
          rcases q with ⟨_ | _ | _, _⟩ <;> [exact h0; exact h1; simp at hq])
      hB1 (fun r hr ↦ hB_van 1 r le_rfl (by omega))
      hB2 (fun r hr ↦ hB_van 2 r (by decide) (by omega)) he
  let P_A : MvPolynomial (MirrorVar 5 2) ℂ := -MvPolynomial.C (1 / 6) * MvPolynomial.X (some 1)
  obtain ⟨R_B, hRB⟩ := wci5_PB_aeval_dvd
  have hA_coeff : ∀ e : MirrorVar 5 2 →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = P_A.coeff e := by
    intro e he
    rw [mirrorEllipticASeries_def, subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_dvd
        weightsP11112 ![2, 2] hmN ha_wci5 hk_22 2 wci5FwdPoly wci5CandPoly
        (1 - 3 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2) R P_B rfl
        (fun p ↦ by fin_cases p <;> simp [wci5CandPoly]) wci5_fwd_agree hR hPB_agree he,
      ← sub_eq_zero, ← MvPolynomial.coeff_sub]
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow hRB (by omega)
  have hPA0 : P_A.coeff (Finsupp.single (some 1) 1) = -1 / 6 := by
    dsimp [P_A]; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; norm_num
  have hPA1 : P_A.coeff (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 2]) = 0 := by
    dsimp [P_A]
    rw [neg_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right, mul_zero, neg_zero]
    intro h; have := congrArg (· none) h; rw [Finsupp.single_eq_of_ne (by simp),
      mirrorExponent_none] at this; exact one_ne_zero this.symm
  have hPA2 : P_A.coeff (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 4]) = 0 := by
    dsimp [P_A]
    rw [neg_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right, mul_zero, neg_zero]
    intro h; have := congrArg (· none) h; rw [Finsupp.single_eq_of_ne (by simp),
      mirrorExponent_none] at this; norm_num at this
  have hN1 : mirrorGWZero weightsP11112 ![2, 2] hmN 2 1 1 0 = 4 := by
    rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha_wci5 hk_22 (by decide) rfl rfl, hw21]
  have hN2_ord : (2 : ℕ∞) ≤
      (perturbedTwoPointB weightsP11112 ![2, 2] 2 2).weightedOrder (novikovWeight 5 2) := by
    refine MvPowerSeries.nat_le_weightedOrder (novikovWeight 5 2) fun e he ↦ ?_
    rw [novikovWeight_eq_none] at he
    have he_lt : e none < 2 := Nat.cast_lt.mp he
    rcases (by omega : e none = 0 ∨ e none = 1) with he0 | he1
    · rw [perturbedTwoPointB_classical_sum weightsP11112 ![2, 2] 2 2 e he0, ite_eq_right]
      rintro ⟨c, _, hc⟩; omega
    · rw [coeff_perturbedTwoPointB]; split_ifs with hcond
      · rw [genusZeroVirtualConst_eq_zero_of_not_sel ha_wci5 (by omega), zero_div]
        rw [firstChernCoeff_wci5, he1, Fin.sum_univ_three]
        intro hs
        have hlt := hcond.resolve_left (by omega)
        rw [hlt 0 (by decide), hlt 1 (by decide)] at hs
        simp at hs; omega
      · rfl
  have hN2 : mirrorGWZero weightsP11112 ![2, 2] hmN 2 2 2 ![0, 0, 1] = 8 := by
    have hfn : (fun p : Fin 3 ↦ (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 1]) (some p)) =
        ![0, 0, 1] := funext (mirrorExponent_some (N := 5) (m := 2) 2 ![0, 0, 1])
    rw [mirrorGWZero_def, mirrorGenusZeroTwoPointSeries_def,
      subst_mirrorInvSubstMap_coeff_eq_of_two_le hmN ha_wci5 hk_22 hN2_ord
        (by rw [mirrorExponent_none]),
      coeff_perturbedTwoPointB,
      ite_eq_left (Or.inr fun q hq ↦ by
        rw [mirrorExponent_some]; rcases q with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; simp at hq]),
      mirrorExponent_none, hfn, hw22]
    simp [multiFactorial_def, Fin.prod_univ_three]
  have ha0 : MvPowerSeries.coeff (Finsupp.single (some 1) 1)
      (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = -1 / 6 := by
    rw [hA_coeff _ (by simp), hPA0]
  have ha1 : MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 1 ![0, 0, 2])
      (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = 0 := by
    rw [hA_coeff _ (by rw [mirrorExponent_none]; decide), hPA1]
  have ha2 : MvPowerSeries.coeff (mirrorExponent (N := 5) (m := 2) 2 ![0, 0, 4])
      (mirrorEllipticASeries weightsP11112 ![2, 2] hmN) = 0 := by
    rw [hA_coeff _ (by rw [mirrorExponent_none]), hPA2]
  exact ⟨ha0, ha1, by rw [mirrorGWOne_def, ha1, mul_zero], ha2,
    by rw [mirrorGWOne_def, ha2, mul_zero], hN1, hN2⟩

end FanoSurfaceP11112_22

/-! ### 3. Fano Threefold $P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ at Degree $1$ (Table 9) -/

section FanoThreefoldP111112_22

private lemma ha_wci6 : ∀ i : Fin 6, 1 ≤ weightsP111112 i :=
  fun i ↦ by rw [weightsP111112_def]; fin_cases i <;> decide

private lemma firstChernCoeff_wci6 : firstChernCoeff weightsP111112 ![2, 2] = 3 := by
  rw [firstChernCoeff_def, Fin.sum_univ_six, Fin.sum_univ_two, weightsP111112_def]; decide

private lemma prod_wci6 : (∏ i : Fin 6, (weightsP111112 i : ℂ)) = 2 := by
  simp [Fin.prod_univ_six, weightsP111112_def]

/-- Genus-$0$ and genus-$1$ topological selection rules for $P(1, 1, 1, 1, 1, 2 \mid 2, 2)$
with insertions $(\mathcal{O}_{h^2})^a (\mathcal{O}_{h^3})^b$ (Section 5.4, lines 866–869). -/
theorem wciP111112_22_selectionRules (d a b : ℕ) (hd : 1 ≤ d) :
    (genusZeroVirtualConst weightsP111112 ![2, 2] 2 2 d ![0, 0, a, b] ≠ 0 →
        3 * d = a + 2 * b + 2) ∧
      (SatisfiesGWSelectionRule weightsP111112 ![2, 2] 0 d ![0, 0, a, b] ↔
        3 * d = a + 2 * b) ∧
      (ellipticVirtualConst weightsP111112 ![2, 2] d ![0, 0, a, b] ≠ 0 →
        3 * d = a + 2 * b) := by
  refine ⟨fun hne ↦ ?_, ?_, fun hne ↦ ?_⟩
  · have h := genusZeroVirtualConst_selectionRule ha_wci6 hd hne
    rw [firstChernCoeff_wci6, Fin.sum_univ_four] at h
    change (3 : ℤ) * (d : ℤ) + (6 - 2 - 2) = 2 + 2 + (0 * -1 + 0 * 0 + a * 1 + b * 2) at h
    omega
  · rw [satisfiesGWSelectionRule_zero_iff, firstChernCoeff_wci6, Fin.sum_univ_four]
    change (3 : ℤ) * (d : ℤ) + (6 - 2 - 4) = 0 * -1 + 0 * 0 + a * 1 + b * 2 ↔ _; omega
  · have h := ellipticVirtualConst_selectionRule hd (by decide) ha_wci6 hk_22 hne
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_wci6, Fin.sum_univ_four] at h
    change (3 : ℤ) * (d : ℤ) = 0 * -1 + 0 * 0 + a * 1 + b * 2 at h; omega

private lemma wci6_vc_d1 (α β a b : ℕ) (hα : α ≤ 3) (hsel : 5 = α + β + a + 2 * b) :
    genusZeroVirtualConst weightsP111112 ![2, 2] α β 1 ![0, 0, a, b] =
      TauCeti.Contour.residue
        (fun z₀ ↦ (4 * (z₀ + 1) ^ (a + 1) * (z₀ ^ 2 + z₀ + 1) ^ b) / z₀ ^ (4 - α)) 0 := by
  have hsel' : (firstChernCoeff weightsP111112 ![2, 2] : ℤ) + ((6 : ℤ) - 2 - 2) =
      (α : ℤ) + β + ∑ p : Fin 4, (![0, 0, a, b] p : ℤ) * ((p.val : ℤ) - 1) := by
    rw [firstChernCoeff_wci6, Fin.sum_univ_four]
    change 3 + (6 - 2 - 2 : ℤ) = (α : ℤ) + β + (0 * -1 + 0 * 0 + a * 1 + b * 2); omega
  rw [genusZeroVirtualConst_one_eq_of_sel ha_wci6 hsel']
  refine TauCeti.Contour.residue_congr_nhdsNE ?_
  filter_upwards [eventually_nhdsNE_ne₂ 0 (-1) 1 (by norm_num) (by norm_num)]
    with z₀ ⟨hz0, hz0m1, _⟩
  have hadd : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
  have hpow : z₀ ^ 6 = z₀ ^ α * z₀ ^ 2 * z₀ ^ (4 - α) := by
    rw [← pow_add, ← pow_add, show α + 2 + (4 - α) = 6 by omega]
  rw [prod_wci6, prod_polyE_22, polyQ_weightsP111112, Fin.prod_univ_four,
    show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
    (polyW_two_three z₀).1, (polyW_two_three z₀).2, hpow]
  dsimp; field_simp [hz0, hadd]; ring

private lemma wci6_g0_values :
    genusZeroVirtualConst weightsP111112 ![2, 2] 3 0 1 ![0, 0, 2, 0] = 4 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 3 0 1 ![0, 0, 0, 1] = 4 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 2 0 1 ![0, 0, 3, 0] = 16 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 2 0 1 ![0, 0, 1, 1] = 12 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 1 0 1 ![0, 0, 4, 0] = 40 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 1 0 1 ![0, 0, 2, 1] = 28 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 1 0 1 ![0, 0, 0, 2] = 20 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 0 0 1 ![0, 0, 5, 0] = 80 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 0 0 1 ![0, 0, 3, 1] = 56 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 0 0 1 ![0, 0, 1, 2] = 40 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 2 3 1 0 = 4 ∧
      genusZeroVirtualConst weightsP111112 ![2, 2] 2 2 1 ![0, 0, 1, 0] = 8 := by
  have h23 : genusZeroVirtualConst weightsP111112 ![2, 2] 2 3 1 0 = 4 := by
    rw [show (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] by ext i; fin_cases i <;> rfl]
    exact (wci6_vc_d1 2 3 0 0 (by decide) rfl).trans (res_poly1 4 4 fun _ ↦ 0)
  exact ⟨(wci6_vc_d1 3 0 2 0 le_rfl rfl).trans
      (res_poly0 4 fun z ↦ 4 * z ^ 2 + 12 * z + 12),
    (wci6_vc_d1 3 0 0 1 le_rfl rfl).trans (res_poly0 4 fun z ↦ 4 * z ^ 2 + 8 * z + 8),
    (wci6_vc_d1 2 0 3 0 (by decide) rfl).trans
      (res_poly1 4 16 fun z ↦ 4 * z ^ 2 + 16 * z + 24),
    (wci6_vc_d1 2 0 1 1 (by decide) rfl).trans
      (res_poly1 4 12 fun z ↦ 4 * z ^ 2 + 12 * z + 16),
    (wci6_vc_d1 1 0 4 0 (by decide) rfl).trans
      (res_poly2 4 20 40 fun z ↦ 4 * z ^ 2 + 20 * z + 40),
    (wci6_vc_d1 1 0 2 1 (by decide) rfl).trans
      (res_poly2 4 16 28 fun z ↦ 4 * z ^ 2 + 16 * z + 28),
    (wci6_vc_d1 1 0 0 2 (by decide) rfl).trans
      (res_poly2 4 12 20 fun z ↦ 4 * z ^ 2 + 12 * z + 20),
    (wci6_vc_d1 0 0 5 0 (by decide) rfl).trans
      (res_poly3 4 24 60 80 fun z ↦ 4 * z ^ 2 + 24 * z + 60),
    (wci6_vc_d1 0 0 3 1 (by decide) rfl).trans
      (res_poly3 4 20 44 56 fun z ↦ 4 * z ^ 2 + 20 * z + 44),
    (wci6_vc_d1 0 0 1 2 (by decide) rfl).trans
      (res_poly3 4 16 32 40 fun z ↦ 4 * z ^ 2 + 16 * z + 32),
    h23, (wci6_vc_d1 2 2 1 0 (by decide) rfl).trans (res_poly1 4 8 fun _ ↦ 4)⟩

/-- Full degree-$1$ forward mirror map coefficients across $t^0, t^1, t^2, t^3$ for
$P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ (Section 5.4, lines 872–900). -/
theorem wciP111112_22_mirrorMap_degree_one :
    let M := mirrorCoordSeries weightsP111112 ![2, 2] (by decide)
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 0]) (M 0) = 1 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 1]) (M 0) = 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0]) (M 1) = 4 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1]) (M 1) = 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 0]) (M 2) = 5 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 1]) (M 2) = 7 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 2]) (M 2) = 5 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 5, 0]) (M 3) = 1 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 1]) (M 3) = 14 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 2]) (M 3) = 10 := by
  intro M
  rcases wci6_g0_values with
    ⟨h0a, h0b, h1a, h1b, h2a, h2b, h2c, h3a, h3b, h3c, _, _⟩
  have hpr : ((∏ i : Fin 6, (weightsP111112 i : ℂ)) /
      ∏ l : Fin 2, ((![2, 2] : Fin 2 → ℕ) l : ℂ)) = 1 / 2 := by
    rw [prod_wci6, Fin.prod_univ_two]; norm_num
  have hmf : ∀ r s : ℕ, ((multiFactorial (![0, 0, r, s] : Fin 4 → ℕ) : ℕ) : ℂ) =
      (r.factorial : ℂ) * (s.factorial : ℂ) := fun r s ↦ by
    simp [multiFactorial_def, Fin.prod_univ_four]
  have hlt2 : ∀ r s : ℕ, ∀ q : Fin 4, q.val < 2 → (![0, 0, r, s] : Fin 4 → ℕ) q = 0 :=
    fun _ _ q hq ↦ by rcases q with ⟨_ | _ | _, _⟩ <;> [rfl; rfl; simp at hq]
  refine ⟨mirrorCoordSeries_coeff_of_genusZero _ 0 (hlt2 2 0) h0a
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 0 (hlt2 0 1) h0b
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 1 (hlt2 3 0) h1a
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 1 (hlt2 1 1) h1b
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 4 0) h2a
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 2 1) h2b
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 0 2) h2c
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 3 (hlt2 5 0) h3a
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 3 (hlt2 3 1) h3b
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 3 (hlt2 1 2) h3c
      (by rw [hpr, hmf]; norm_num [Nat.factorial])⟩

/-- Full degree-$1$ inverse mirror map coefficients across $x^0, x^1, x^2, x^3$ for
$P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ (Section 5.4, lines 904–926). -/
theorem wciP111112_22_inverseMirrorMap_degree_one :
    let hmN : 2 + 2 ≤ 6 := by decide
    let I := mirrorInvSubstMap weightsP111112 ![2, 2] hmN
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 0]) (I (some 0)) = -1 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 1]) (I (some 0)) = -2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0]) (I (some 1)) = -4 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1]) (I (some 1)) = -6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 0]) (I (some 2)) = -5 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 1]) (I (some 2)) = -7 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 2]) (I (some 2)) = -5 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 5, 0]) (I (some 3)) = -1 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 1]) (I (some 3)) = -14 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 2]) (I (some 3)) = -10 := by
  intro hmN I
  rcases wciP111112_22_mirrorMap_degree_one with
    ⟨h0a, h0b, h1a, h1b, h2a, h2b, h2c, h3a, h3b, h3c⟩
  have hinv := coeff_mirrorInvSubstMap_some_of_none_eq_one weightsP111112 ![2, 2] hmN
    ha_wci6 hk_22
  exact ⟨by rw [hinv 0 (mirrorExponent_none _ _), h0a],
    by rw [hinv 0 (mirrorExponent_none _ _), h0b],
    by rw [hinv 1 (mirrorExponent_none _ _), h1a]; norm_num,
    by rw [hinv 1 (mirrorExponent_none _ _), h1b],
    by rw [hinv 2 (mirrorExponent_none _ _), h2a]; norm_num,
    by rw [hinv 2 (mirrorExponent_none _ _), h2b],
    by rw [hinv 2 (mirrorExponent_none _ _), h2c],
    by rw [hinv 3 (mirrorExponent_none _ _), h3a]; norm_num,
    by rw [hinv 3 (mirrorExponent_none _ _), h3b]; norm_num,
    by rw [hinv 3 (mirrorExponent_none _ _), h3c]⟩

/-- B-model and A-model genus-$1$ generating series coefficients, Table 9 invariants at $d = 1$
($(a, b) = (1, 1)$ and $(3, 0)$), and the Getzler-type relation
$\frac{3d - 2}{24} N^0_{d, a, b} + N^1_{d, a, b} = 0$ at $d = 1$ for
$P(1, 1, 1, 1, 1, 2 \mid 2, 2)$ (Section 5.4, lines 935–963). -/
theorem wciP111112_22_gw_and_rel_degree_one :
    let hmN : 2 + 2 ≤ 6 := by decide
    genusOneDegreeZeroConst weightsP111112 ![2, 2] = -1 / 3 ∧
      ellipticVirtualConst weightsP111112 ![2, 2] 1 ![0, 0, 1, 1] = -13 / 6 ∧
      ellipticVirtualConst weightsP111112 ![2, 2] 1 ![0, 0, 3, 0] = -3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1])
        (ellipticBSeries weightsP111112 ![2, 2] hmN) = -13 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0])
        (ellipticBSeries weightsP111112 ![2, 2] hmN) = -1 / 2 ∧
      mirrorGWOne weightsP111112 ![2, 2] hmN 1 ![0, 0, 1, 1] = -1 / 6 ∧
      mirrorGWOne weightsP111112 ![2, 2] hmN 1 ![0, 0, 3, 0] = -1 / 3 ∧
      mirrorGWZero weightsP111112 ![2, 2] hmN 2 3 1 0 = 4 ∧
      mirrorGWZero weightsP111112 ![2, 2] hmN 2 2 1 ![0, 0, 1, 0] = 8 ∧
      ((3 * (1 : ℂ) - 2) / 24) * mirrorGWZero weightsP111112 ![2, 2] hmN 2 3 1 0 +
        mirrorGWOne weightsP111112 ![2, 2] hmN 1 ![0, 0, 1, 1] = 0 ∧
      ((3 * (1 : ℂ) - 2) / 24) * mirrorGWZero weightsP111112 ![2, 2] hmN 2 2 1 ![0, 0, 1, 0] +
        mirrorGWOne weightsP111112 ![2, 2] hmN 1 ![0, 0, 3, 0] = 0 := by
  intro hmN
  rcases wci6_g0_values with ⟨_, _, h1a, h1b, _, _, _, _, _, _, h23, h221⟩
  have hg10 : genusOneDegreeZeroConst weightsP111112 ![2, 2] = -1 / 3 := by
    rw [genusOneDegreeZeroConst_def]
    change -((∏ l : Fin 2, _) / (24 * ∏ i : Fin 6, _)) * chernCoeff _ _ 2 = _
    rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [Fin.sum_univ_six, Fin.sum_univ_two, Fin.prod_univ_six, weightsP111112_def]; norm_num
  have hc3 : chernCoeff weightsP111112 ![2, 2] 3 = 2 := by
    rw [chernCoeff_three, chernPowerDiff_apply, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [Fin.sum_univ_six, Fin.sum_univ_two, weightsP111112_def]; norm_num
  have hsel11 : SatisfiesGWSelectionRule weightsP111112 ![2, 2] 1 1 ![0, 0, 1, 1] := by
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_wci6, Fin.sum_univ_four]; decide
  have hsel30 : SatisfiesGWSelectionRule weightsP111112 ![2, 2] 1 1 ![0, 0, 3, 0] := by
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_wci6, Fin.sum_univ_four]; decide
  have hel11 : ellipticVirtualConst weightsP111112 ![2, 2] 1 ![0, 0, 1, 1] = -13 / 6 := by
    rw [ellipticVirtualConst_one_closed_eq (by decide) ha_wci6 hk_22 rfl hsel11,
      resTypeIV_eq _ _ le_rfl ha_wci6 hk_22, ite_eq_left hsel11, hc3, symmetricFactorR_def]
    simp [Fin.prod_univ_six, Fin.sum_univ_six, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.prod_univ_four, weightsP111112_def]; norm_num
  have hel30 : ellipticVirtualConst weightsP111112 ![2, 2] 1 ![0, 0, 3, 0] = -3 := by
    rw [ellipticVirtualConst_one_closed_eq (by decide) ha_wci6 hk_22 rfl hsel30,
      resTypeIV_eq _ _ le_rfl ha_wci6 hk_22, ite_eq_left hsel30, hc3, symmetricFactorR_def]
    simp [Fin.prod_univ_six, Fin.sum_univ_six, Fin.prod_univ_two, Fin.sum_univ_two,
      Fin.prod_univ_four, weightsP111112_def]; norm_num
  have hB : ∀ r s : ℕ, MvPowerSeries.coeff (mirrorExponent (N := 6) (m := 2) 1 ![0, 0, r, s])
      (ellipticBSeries weightsP111112 ![2, 2] hmN) =
      ellipticVirtualConst weightsP111112 ![2, 2] 1 ![0, 0, r, s] /
        ((r.factorial : ℂ) * (s.factorial : ℂ)) := fun r s ↦ by
    have hfn : (fun p : Fin 4 ↦ (mirrorExponent (N := 6) (m := 2) 1 ![0, 0, r, s]) (some p)) =
        ![0, 0, r, s] := funext (mirrorExponent_some (N := 6) (m := 2) 1 ![0, 0, r, s])
    have hst : stripZeroOne (![0, 0, r, s] : Fin 4 → ℕ) = ![0, 0, r, s] := by
      ext p; rw [stripZeroOne_apply]; fin_cases p <;> simp
    rw [coeff_ellipticBSeries, mirrorExponent_none, ite_eq_right one_ne_zero, mirrorExponent_some,
      mirrorExponent_some, ite_eq_left ⟨rfl, rfl⟩, hfn, hst]
    simp [multiFactorial_def, Fin.prod_univ_four]
  have hB11 : MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1])
      (ellipticBSeries weightsP111112 ![2, 2] hmN) = -13 / 6 := by
    rw [hB, hel11]; norm_num [Nat.factorial]
  have hB30 : MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0])
      (ellipticBSeries weightsP111112 ![2, 2] hmN) = -1 / 2 := by
    rw [hB, hel30]; norm_num [Nat.factorial]
  have hN1_11 : mirrorGWOne weightsP111112 ![2, 2] hmN 1 ![0, 0, 1, 1] = -1 / 6 := by
    rw [mirrorGWOne_one_eq _ _ hmN ha_wci6 hk_22 rfl rfl, hel11, hg10, prod_wci6, Fin.prod_univ_two,
      show 6 - 2 - 2 = 2 from rfl, h1b]
    norm_num
  have hN1_30 : mirrorGWOne weightsP111112 ![2, 2] hmN 1 ![0, 0, 3, 0] = -1 / 3 := by
    rw [mirrorGWOne_one_eq _ _ hmN ha_wci6 hk_22 rfl rfl, hel30, hg10, prod_wci6, Fin.prod_univ_two,
      show 6 - 2 - 2 = 2 from rfl, h1a]
    norm_num
  have hN0_11 : mirrorGWZero weightsP111112 ![2, 2] hmN 2 3 1 0 = 4 := by
    rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha_wci6 hk_22 (by decide) rfl rfl, h23]
  have hN0_30 : mirrorGWZero weightsP111112 ![2, 2] hmN 2 2 1 ![0, 0, 1, 0] = 8 := by
    rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha_wci6 hk_22 (by decide) rfl rfl, h221]
  refine ⟨hg10, hel11, hel30, hB11, hB30, hN1_11, hN1_30, hN0_11, hN0_30, ?_, ?_⟩
  · rw [hN0_11, hN1_11]; norm_num
  · rw [hN0_30, hN1_30]; norm_num

end FanoThreefoldP111112_22

end

end Papers.arxiv_2504_14273

end
