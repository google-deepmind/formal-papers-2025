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
# Section 5.1: Examples of Fano Hypersurfaces

Explicit quasi-smooth Fano hypersurface realizations, genus-$0$ and genus-$1$ virtual structure
constants, mirror maps and inverse mirror maps, graph-by-graph elliptic residue evaluations, and
A-model Gromov–Witten invariants for $P(1, 1, 1, 2 \mid 4)$ (up to degree $2$) and the Fano
threefolds $P(1, 1, 1, 1, 2 \mid 2)$ and $P(1, 1, 1, 1, 2 \mid 4)$ (at degree $1$), proved under
standard Lean axioms.

## Main declarations

- **Quasi-smooth Fano hypersurface models**:
  `fanoP1112_4`, `isAdmissibleAmbient_fanoP1112_4`, `isFanoWCI_fanoP1112_4`,
  `isQuasiSmoothOnCone_fanoP1112_4`, `fanoP11112_2`, `isAdmissibleAmbient_fanoP11112_2`,
  `isFanoWCI_fanoP11112_2`, `isQuasiSmoothOnCone_fanoP11112_2`, `fanoP11112_4`,
  `isAdmissibleAmbient_fanoP11112_4`, `isFanoWCI_fanoP11112_4`, `isQuasiSmoothOnCone_fanoP11112_4`.
- **Fano surface $P(1, 1, 1, 2 \mid 4)$ up to degree $2$**:
  `p1112_4_genusZeroVirtualConsts_up_to_d2`, `p1112_4_mirrorMap_up_to_d2`,
  `p1112_4_inverseMirrorMap_up_to_d2`, `p1112_4_resTypeI_indiscrete_d2`,
  `p1112_4_resTypeI_part11_d2`, `p1112_4_resTypeII_d2`, `p1112_4_resTypeIII_d2`,
  `p1112_4_resTypeIV_d2`, `p1112_4_ellipticBSeries_up_to_d2`,
  `p1112_4_ellipticASeries_and_gw_up_to_d2`.
- **Fano threefolds $P(1, 1, 1, 1, 2 \mid 2)$ and $P(1, 1, 1, 1, 2 \mid 4)$ at degree $1$**:
  `p11112_2_genusZeroVirtualConsts_d1`, `p11112_2_mirrorMap_degree_one`,
  `p11112_2_inverseMirrorMap_degree_one`, `p11112_2_gw_and_getzler_degree_one`,
  `p11112_4_mirror_and_gw_degree_one`, `p11112_4_inverseMirrorMap_and_rel_degree_one`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):
- Section 5.1, lines 403–428 (Equations (5.1)–(5.3)): $P(1, 1, 1, 2 \mid 4)$ mirror map, inverse
  mirror map, $F_1^B$ (including the non-vanishing Type (iii) Fano residue at $d = 2$), $F_1^A$,
  and genus-$1$ Gromov–Witten invariants. (Note: line 427 writes subscript `1,1` on
  $\langle (\mathcal{O}_{h^2})^2 \rangle_{1, 2} = 4$ and
  $\langle (\mathcal{O}_{h^2})^3 \rangle_{1, 3} = 448$ immediately after
  $\langle (\mathcal{O}_{h^2})^d \rangle_{1, d}$ on line 426; formalized at curve degree $d = 2$.)
- Section 5.1, lines 429–589 (Tables 1 and 2): $P(1, 1, 1, 1, 2 \mid 2)$ and
  $P(1, 1, 1, 1, 2 \mid 4)$ mirror maps, inverse mirror maps, genus-$0$ and genus-$1$ invariants,
  and Getzler's linear relation at degree $1$.
-/

public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Explicit Quasi-Smooth Fano Hypersurface Realizations -/

section FanoHypersurfaces

private lemma isWH_C_X_pow {N : ℕ} (a : Fin N → ℕ) (c : ℂ) (i : Fin N) (e d : ℕ)
    (h : e * a i = d) : (MvPolynomial.C c * MvPolynomial.X i ^ e).IsWeightedHomogeneous a d := by
  rw [← h]; exact ((MvPolynomial.isWeightedHomogeneous_X ℂ a i).pow e).C_mul c

private lemma isWH_X_pow {N : ℕ} (a : Fin N → ℕ) (i : Fin N) (e d : ℕ) (h : e * a i = d) :
    (MvPolynomial.X i ^ e : MvPolynomial (Fin N) ℂ).IsWeightedHomogeneous a d := by
  simpa using isWH_C_X_pow a 1 i e d h

private lemma eval_pderiv_C_X_pow {N : ℕ} (r : ℂ) (i j : Fin N) (e : ℕ) (x : Fin N → ℂ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.C r * MvPolynomial.X j ^ e)) =
      if j = i then r * (e : ℂ) * x i ^ (e - 1) else 0 := by
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
  by_cases hji : j = i
  · subst hji; simp [mul_assoc]
  · simp [hji]

private lemma eval_pderiv_X_pow {N : ℕ} (i j : Fin N) (e : ℕ) (x : Fin N → ℂ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j ^ e : MvPolynomial (Fin N) ℂ)) =
      if j = i then (e : ℂ) * x i ^ (e - 1) else 0 := by simpa using eval_pderiv_C_X_pow 1 i j e x

/-- Fano surface $P(1, 1, 1, 2 \mid 4)$ defined by $X_0^4 + X_1^4 + X_2^4 + 2 X_3^2 = 0$. -/
def fanoP1112_4 : WeightedCompleteIntersection weightsP1112 ![4] where
  polys _ := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 +
    MvPolynomial.C 2 * MvPolynomial.X 3 ^ 2
  isWeightedHomogeneous l := by
    fin_cases l
    exact (((isWH_X_pow _ 0 4 4 (by rw [weightsP1112_def]; rfl)).add
      (isWH_X_pow _ 1 4 4 (by rw [weightsP1112_def]; rfl))).add
      (isWH_X_pow _ 2 4 4 (by rw [weightsP1112_def]; rfl))).add
      (isWH_C_X_pow _ 2 3 2 4 (by rw [weightsP1112_def]; rfl))

theorem fanoP1112_4_polys (l : Fin 1) :
    fanoP1112_4.polys l = MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 +
      MvPolynomial.C 2 * MvPolynomial.X 3 ^ 2 := by rfl

/-- Ambient admissibility of $P(1, 1, 1, 2 \mid 4)$. -/
theorem isAdmissibleAmbient_fanoP1112_4 : IsAdmissibleAmbient weightsP1112 ![4] :=
  ⟨by decide, by decide, fun i ↦ by rw [weightsP1112_def]; fin_cases i <;> decide,
    ⟨by decide, by rw [weightsP1112_def]; rfl, by rw [weightsP1112_def]; decide⟩,
    fun l ↦ by fin_cases l; decide,
    fun l i ↦ by rw [weightsP1112_def]; fin_cases l; fin_cases i <;> decide⟩

/-- $P(1, 1, 1, 2 \mid 4)$ is Fano ($c_1 = 1 > 0$). -/
theorem isFanoWCI_fanoP1112_4 : IsFanoWCI weightsP1112 ![4] := by decide

/-- `fanoP1112_4` is quasi-smooth on the punctured affine cone and avoids `singPtP1112`. -/
theorem isQuasiSmoothOnCone_fanoP1112_4 :
    fanoP1112_4.IsQuasiSmoothOnCone ∧ singPtP1112 ∉ fanoP1112_4.orbitZeroLocus := by
  refine ⟨fanoP1112_4.isQuasiSmoothOnCone_of_hypersurface fun x hx _ ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, by fin_cases i <;>
      simp only [fanoP1112_4_polys, map_add, eval_pderiv_X_pow, eval_pderiv_C_X_pow] <;>
      norm_num <;> exact hi⟩
  · change mkWeightedProj weightsP1112 ![0, 0, 0, 1] _ ∉ fanoP1112_4.orbitZeroLocus
    rw [fanoP1112_4.mem_orbitZeroLocus_mkWeightedProj]
    intro h; have h0 := h 0; rw [fanoP1112_4_polys] at h0; simp at h0

/-- Fano threefold $P(1, 1, 1, 1, 2 \mid 2)$ defined by
$X_0^2 + X_1^2 + X_2^2 + X_3^2 + X_4 = 0$. -/
def fanoP11112_2 : WeightedCompleteIntersection weightsP11112 ![2] where
  polys _ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4
  isWeightedHomogeneous l := by
    fin_cases l
    have h4 : (MvPolynomial.X 4 : MvPolynomial (Fin 5) ℂ).IsWeightedHomogeneous weightsP11112 2 :=
      by simpa [weightsP11112_def] using MvPolynomial.isWeightedHomogeneous_X ℂ weightsP11112 4
    exact ((((isWH_X_pow _ 0 2 2 (by rw [weightsP11112_def]; rfl)).add
      (isWH_X_pow _ 1 2 2 (by rw [weightsP11112_def]; rfl))).add
      (isWH_X_pow _ 2 2 2 (by rw [weightsP11112_def]; rfl))).add
      (isWH_X_pow _ 3 2 2 (by rw [weightsP11112_def]; rfl))).add h4

theorem fanoP11112_2_polys (l : Fin 1) :
    fanoP11112_2.polys l = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 := by rfl

/-- Ambient admissibility of $P(1, 1, 1, 1, 2 \mid 2)$. -/
theorem isAdmissibleAmbient_fanoP11112_2 : IsAdmissibleAmbient weightsP11112 ![2] :=
  ⟨by decide, by decide, fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide,
    ⟨by decide, by rw [weightsP11112_def]; rfl, by rw [weightsP11112_def]; decide⟩,
    fun l ↦ by fin_cases l; decide,
    fun l i ↦ by rw [weightsP11112_def]; fin_cases l; fin_cases i <;> decide⟩

/-- $P(1, 1, 1, 1, 2 \mid 2)$ is Fano ($c_1 = 4 > 0$). -/
theorem isFanoWCI_fanoP11112_2 : IsFanoWCI weightsP11112 ![2] := by decide

/-- `fanoP11112_2` is quasi-smooth on the punctured affine cone. -/
theorem isQuasiSmoothOnCone_fanoP11112_2 : fanoP11112_2.IsQuasiSmoothOnCone :=
  fanoP11112_2.isQuasiSmoothOnCone_of_hypersurface fun _ _ _ ↦
    ⟨4, by rw [fanoP11112_2_polys]; simp⟩

/-- Fano threefold $P(1, 1, 1, 1, 2 \mid 4)$ defined by
$X_0^4 + X_1^4 + X_2^4 + X_3^4 + 2 X_4^2 = 0$. -/
def fanoP11112_4 : WeightedCompleteIntersection weightsP11112 ![4] where
  polys _ := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 +
    MvPolynomial.X 3 ^ 4 + MvPolynomial.C 2 * MvPolynomial.X 4 ^ 2
  isWeightedHomogeneous l := by
    fin_cases l
    exact ((((isWH_X_pow _ 0 4 4 (by rw [weightsP11112_def]; rfl)).add
      (isWH_X_pow _ 1 4 4 (by rw [weightsP11112_def]; rfl))).add
      (isWH_X_pow _ 2 4 4 (by rw [weightsP11112_def]; rfl))).add
      (isWH_X_pow _ 3 4 4 (by rw [weightsP11112_def]; rfl))).add
      (isWH_C_X_pow _ 2 4 2 4 (by rw [weightsP11112_def]; rfl))

theorem fanoP11112_4_polys (l : Fin 1) :
    fanoP11112_4.polys l = MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 +
      MvPolynomial.X 3 ^ 4 + MvPolynomial.C 2 * MvPolynomial.X 4 ^ 2 := by rfl

/-- Ambient admissibility of $P(1, 1, 1, 1, 2 \mid 4)$. -/
theorem isAdmissibleAmbient_fanoP11112_4 : IsAdmissibleAmbient weightsP11112 ![4] :=
  ⟨by decide, by decide, fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide,
    ⟨by decide, by rw [weightsP11112_def]; rfl, by rw [weightsP11112_def]; decide⟩,
    fun l ↦ by fin_cases l; decide,
    fun l i ↦ by rw [weightsP11112_def]; fin_cases l; fin_cases i <;> decide⟩

/-- $P(1, 1, 1, 1, 2 \mid 4)$ is Fano ($c_1 = 2 > 0$). -/
theorem isFanoWCI_fanoP11112_4 : IsFanoWCI weightsP11112 ![4] := by decide

/-- `fanoP11112_4` is quasi-smooth on the punctured affine cone. -/
theorem isQuasiSmoothOnCone_fanoP11112_4 : fanoP11112_4.IsQuasiSmoothOnCone := by
  refine fanoP11112_4.isQuasiSmoothOnCone_of_hypersurface fun x hx _ ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ⟨i, by fin_cases i <;>
    simp only [fanoP11112_4_polys, map_add, eval_pderiv_X_pow, eval_pderiv_C_X_pow] <;>
    norm_num <;> exact hi⟩

end FanoHypersurfaces

/-! ### 2. Shared Polynomial Factorizations -/

section SharedFactors

private lemma polyQ_weightsP1112 (x y : ℂ) : polyQ weightsP1112 x y = x + y := by
  have h2 : Finset.Ico 1 2 = {1} := rfl
  simp [polyQ_def, Fin.prod_univ_four, weightsP1112_def, h2]

private lemma polyQ_weightsP11112 (x y : ℂ) : polyQ weightsP11112 x y = x + y := by
  have h2 : Finset.Ico 1 2 = {1} := rfl
  simp [polyQ_def, Fin.prod_univ_five, weightsP11112_def, h2]

private lemma polyE_two_div_add {x y : ℂ} (hxy : x + y ≠ 0) :
    polyE 2 x y / (x + y) = 4 * x * y := by
  rw [show polyE 2 x y = (4 * x * y) * (x + y) by simp [polyE_def, Finset.prod_range_succ]; ring,
    mul_div_cancel_right₀ _ hxy]

private lemma polyE_four_div_add {x y : ℂ} (hxy : x + y ≠ 0) :
    polyE 4 x y / (x + y) = 32 * x * y * (x + 3 * y) * (3 * x + y) := by
  rw [show polyE 4 x y = (32 * x * y * (x + 3 * y) * (3 * x + y)) * (x + y) by
    simp [polyE_def, Finset.prod_range_succ]; ring, mul_div_cancel_right₀ _ hxy]

private lemma polyE_four_eq (x y : ℂ) :
    polyE 4 x y = 32 * x * y * (x + y) * (x + 3 * y) * (3 * x + y) := by
  simp [polyE_def, Finset.prod_range_succ]; ring

end SharedFactors

/-! ### 3. Fano Surface $P(1, 1, 1, 2 \mid 4)$ up to Degree $2$ -/

section FanoSurfaceP1112_4

private lemma ha_p1112 : ∀ i : Fin 4, 1 ≤ weightsP1112 i :=
  fun i ↦ by rw [weightsP1112_def]; fin_cases i <;> decide

private lemma hk_four : ∀ l : Fin 1, 1 ≤ (![4] : Fin 1 → ℕ) l :=
  fun l ↦ by fin_cases l; decide

private lemma firstChernCoeff_p1112_4 : firstChernCoeff weightsP1112 ![4] = 1 := by
  rw [firstChernCoeff_def, Fin.sum_univ_four, Fin.sum_univ_one, weightsP1112_def]; decide

private lemma prod_weightsP1112 : (∏ i : Fin 4, (weightsP1112 i : ℂ)) = 2 := by
  simp [Fin.prod_univ_four, weightsP1112_def]

private lemma nhdsNE_zero_or_half {p : ℂ} (hp : p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ)) :
    ∀ᶠ z₁ in 𝓝[≠] p, z₁ ≠ 0 ∧ z₁ ≠ -1 ∧ z₁ ≠ 1 / 2 := by
  rcases hp with rfl | rfl
  · exact eventually_nhdsNE_ne₂ 0 (-1) (1 / 2) (by norm_num) (by norm_num)
  · filter_upwards [eventually_nhdsNE_ne₂ (1 / 2) 0 (-1) (by norm_num) (by norm_num)] with z h
    exact ⟨h.2.1, h.2.2, h.1⟩

private lemma p1112_4_vc_d1 (α n₂ : ℕ) (hα : α ≤ 2) (hsel : 2 = α + n₂) :
    genusZeroVirtualConst weightsP1112 ![4] α 0 1 ![0, 0, n₂] =
      TauCeti.Contour.residue (fun z₀ ↦
        (8 * (z₀ + 3) * (3 * z₀ + 1) * (z₀ + 1) ^ n₂) / z₀ ^ (3 - α)) 0 := by
  have hsel' : (firstChernCoeff weightsP1112 ![4] : ℤ) + ((4 : ℤ) - 1 - 2) =
      (α : ℤ) + 0 + ∑ p : Fin 3, (![0, 0, n₂] p : ℤ) * ((p.val : ℤ) - 1) := by
    rw [firstChernCoeff_p1112_4, Fin.sum_univ_three]
    change (1 : ℤ) + (4 - 1 - 2) = (α : ℤ) + 0 + (0 * (0 - 1) + 0 * (1 - 1) + (n₂ : ℤ) * (2 - 1))
    omega
  have hdiv : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
      polyE 4 z₀ 1 / polyQ weightsP1112 z₀ 1 = z₀ * (32 * (z₀ + 3) * (3 * z₀ + 1)) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -1))] with z₀ hz₀
    rw [polyQ_weightsP1112, polyE_four_div_add (fun h ↦ hz₀ (eq_neg_of_add_eq_zero_left h))]; ring
  rw [genusZeroVirtualConst_one_hypersurface_of_div ha_p1112 (by omega) hsel' hdiv]
  refine TauCeti.Contour.residue_congr_nhdsNE (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  dsimp only
  rw [prod_weightsP1112, Fin.prod_univ_three,
    show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl, (polyW_two_three z₀).1]
  dsimp; field_simp; ring

private lemma p1112_4_g0_d2_integrand (α n₂ : ℕ) (hα : α ≤ 2) {z₁ : ℂ}
    (hz10 : z₁ ≠ 0) (hz1m1 : z₁ ≠ -1) :
    ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
      genusZeroIntegrand weightsP1112 ![4] α 0 2 (by decide) ![0, 0, n₂] z₀ ![z₁, 1] =
        (32 * (z₁ + 3) * (3 * z₁ + 1) / z₁ ^ 3) *
          ((z₀ + 3 * z₁) * (3 * z₀ + z₁) * (z₀ + 2 * z₁ + 1) ^ n₂) /
          (z₀ ^ (3 - α) * ((2 * z₁ - 1) - z₀)) := by
  filter_upwards [eventually_nhdsNE_ne₂ 0 (-z₁) 1 (neg_ne_zero.mpr hz10).symm
    (by norm_num)] with z₀ ⟨hz0, hz01, _⟩
  rw [seqChainResidue_two_genusZeroIntegrand_apply, Fin.prod_univ_one, Fin.prod_univ_one,
    Fin.prod_univ_one, Matrix.cons_val_zero, prod_weightsP1112, polyQ_weightsP1112,
    polyQ_weightsP1112,
    polyE_four_div_add (fun h ↦ hz01 (eq_neg_of_add_eq_zero_left h)),
    polyE_four_div_add (fun h ↦ hz1m1 (eq_neg_of_add_eq_zero_left h)),
    Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
  dsimp
  have hpow : z₀ ^ 4 = (z₀ ^ α * z₀) * z₀ ^ (3 - α) := by
    rw [← pow_succ, ← pow_add, show α + 1 + (3 - α) = 4 by omega]
  rw [hpow]; field_simp [hz0, hz10]; ring

/-- Genus-$0$ virtual structure constants for $P(1, 1, 1, 2 \mid 4)$ at degrees $d = 1$ and
$d = 2$ determining the mirror map $t^0, t^1, t^2$ up to $q^2$. -/
theorem p1112_4_genusZeroVirtualConsts_up_to_d2 :
    genusZeroVirtualConst weightsP1112 ![4] 2 0 1 ![0, 0, 0] = 24 ∧
      genusZeroVirtualConst weightsP1112 ![4] 1 0 1 ![0, 0, 1] = 104 ∧
      genusZeroVirtualConst weightsP1112 ![4] 0 0 1 ![0, 0, 2] = 208 ∧
      genusZeroVirtualConst weightsP1112 ![4] 2 0 2 ![0, 0, 1] = 1392 ∧
      genusZeroVirtualConst weightsP1112 ![4] 1 0 2 ![0, 0, 2] = 19008 ∧
      genusZeroVirtualConst weightsP1112 ![4] 0 0 2 ![0, 0, 3] = 91840 := by
  have hsel2 : ∀ α n₂ : ℕ, 3 = α + n₂ →
      firstChernCoeff weightsP1112 ![4] * 2 + ((4 : ℤ) - 1 - 2) =
        (α : ℤ) + (0 : ℕ) + ∑ p : Fin 3, (![0, 0, n₂] p : ℤ) * ((p.val : ℤ) - 1) := by
    intro α n₂ h; rw [firstChernCoeff_p1112_4, Fin.sum_univ_three]
    change 1 * 2 + (4 - 1 - 2 : ℤ) = (α : ℤ) + 0 + (0 * -1 + 0 * 0 + (n₂ : ℤ) * 1); omega
  refine ⟨(p1112_4_vc_d1 2 0 le_rfl rfl).trans (res_poly0 24 fun z ↦ 24 * z + 80),
    (p1112_4_vc_d1 1 1 (by decide) rfl).trans (res_poly1 24 104 fun z ↦ 24 * z + 104),
    (p1112_4_vc_d1 0 2 (by decide) rfl).trans (res_poly2 24 128 208 fun z ↦ 24 * z + 128),
    ?_, ?_, ?_⟩
  · rw [genusZeroVirtualConst_two_eq_of_sel ha_p1112 (hsel2 2 1 rfl)]
    have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
        TauCeti.Contour.residue (fun z₀ ↦
          genusZeroIntegrand weightsP1112 ![4] 2 0 2 (by decide) ![0, 0, 1] z₀ ![z₁, 1]) 0 =
        (96 * (z₁ + 3) * (2 * z₁ + 1) * (3 * z₁ + 1)) / (z₁ * (2 * z₁ - 1)) := fun p hp ↦ by
      filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
      have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
      let c_z : ℂ := 32 * (z₁ + 3) * (3 * z₁ + 1) / z₁ ^ 3
      rw [residue_div_pow_mul_const_sub_one (c_z * (3 * z₁ ^ 2 * (2 * z₁ + 1))) (2 * z₁ - 1) hu
        (H := fun z₀ ↦ c_z * (3 * z₀ ^ 2 + (16 * z₁ + 3) * z₀ + 23 * z₁ ^ 2 + 10 * z₁))
        (by fun_prop) (by
          filter_upwards [p1112_4_g0_d2_integrand 2 1 le_rfl hz10 hz1m1] with z₀ hz₀
          rw [hz₀]; dsimp [c_z]; ring)]
      dsimp [c_z]; field_simp [hz10, hu]; ring
    rw [residue_simple_pole (P := fun t ↦ 96 * (t + 3) * (2 * t + 1) * (3 * t + 1))
        (Q := fun t ↦ 2 * t - 1) 0 (by fun_prop) (by fun_prop) (by norm_num)
        (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz),
      residue_simple_pole (P := fun t ↦ 96 * (t + 7 / 2) * (2 * t + 2) * (3 * t + 5 / 2))
        (Q := fun t ↦ 2 * (t + 1 / 2)) (1 / 2) (by fun_prop) (by fun_prop) (by norm_num)
        (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz; rw [hz]; congr 1 <;> ring)]
    norm_num
  · rw [genusZeroVirtualConst_two_eq_of_sel ha_p1112 (hsel2 1 2 rfl)]
    have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
        TauCeti.Contour.residue (fun z₀ ↦
          genusZeroIntegrand weightsP1112 ![4] 1 0 2 (by decide) ![0, 0, 2] z₀ ![z₁, 1]) 0 =
        (32 * (z₁ + 3) * (2 * z₁ + 1) * (3 * z₁ + 1) * (58 * z₁ ^ 2 - 3 * z₁ - 10)) /
          (z₁ ^ 2 * (2 * z₁ - 1) ^ 2) := fun p hp ↦ by
      filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
      have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
      let c_z : ℂ := 32 * (z₁ + 3) * (3 * z₁ + 1) / z₁ ^ 3
      rw [residue_div_pow_mul_const_sub_two (c_z * (3 * z₁ ^ 2 * (2 * z₁ + 1) ^ 2))
        (c_z * (2 * z₁ * (2 * z₁ + 1) * (13 * z₁ + 5))) (2 * z₁ - 1) hu
        (H := fun z₀ ↦ c_z * (3 * z₀ ^ 2 + (22 * z₁ + 6) * z₀ + 55 * z₁ ^ 2 + 32 * z₁ + 3))
        (by fun_prop) (by
          filter_upwards [p1112_4_g0_d2_integrand 1 2 (by decide) hz10 hz1m1] with z₀ hz₀
          rw [hz₀]; dsimp [c_z]; ring)]
      dsimp [c_z]; field_simp [hz10, hu]; ring
    rw [residue_bezout_one
        (P := fun t ↦ 32 * (t + 3) * (2 * t + 1) * (3 * t + 1) * (58 * t ^ 2 - 3 * t - 10))
        (Q := fun t ↦ (2 * t - 1) ^ 2)
        (R := fun t ↦ 11136 * t ^ 3 + 42112 * t ^ 2 + 62560 * t - 36480)
        (-960) (-9248) 0 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
        (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
      residue_bezout_one
        (P := fun t ↦ 32 * (t + 7 / 2) * (2 * t + 2) * (3 * t + 5 / 2) *
          (58 * (t + 1 / 2) ^ 2 - 3 * (t + 1 / 2) - 10))
        (Q := fun t ↦ 4 * (t + 1 / 2) ^ 2)
        (R := fun t ↦ 11136 * t ^ 3 + 69952 * t ^ 2 + 24608 * t - 7632)
        1680 28256 (1 / 2) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
        (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz; rw [hz]; congr 1 <;> ring)
        (fun _ ↦ by ring)]; norm_num
  · rw [genusZeroVirtualConst_two_eq_of_sel ha_p1112 (hsel2 0 3 rfl)]
    have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
        TauCeti.Contour.residue (fun z₀ ↦
          genusZeroIntegrand weightsP1112 ![4] 0 0 2 (by decide) ![0, 0, 3] z₀ ![z₁, 1]) 0 =
        (32 * (z₁ + 3) * (2 * z₁ + 1) * (3 * z₁ + 1) *
            (452 * z₁ ^ 4 - 104 * z₁ ^ 3 - 101 * z₁ ^ 2 + 20 * z₁ + 3)) /
          (z₁ ^ 3 * (2 * z₁ - 1) ^ 3) := fun p hp ↦ by
      filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
      have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
      let c_z : ℂ := 32 * (z₁ + 3) * (3 * z₁ + 1) / z₁ ^ 3
      rw [residue_div_pow_mul_const_sub_three (c_z * (3 * z₁ ^ 2 * (2 * z₁ + 1) ^ 3))
        (c_z * (z₁ * (2 * z₁ + 1) ^ 2 * (29 * z₁ + 10)))
        (c_z * (3 * (2 * z₁ + 1) * (27 * z₁ ^ 2 + 14 * z₁ + 1))) (2 * z₁ - 1) hu
        (H := fun z₀ ↦ c_z * (3 * z₀ ^ 2 + (28 * z₁ + 9) * z₀ + 99 * z₁ ^ 2 + 66 * z₁ + 9))
        (by fun_prop) (by
          filter_upwards [p1112_4_g0_d2_integrand 0 3 (by decide) hz10 hz1m1] with z₀ hz₀
          rw [hz₀]; dsimp [c_z]; ring)]
      dsimp [c_z]; field_simp [hz10, hu]; ring
    rw [residue_bezout_two
        (P := fun t ↦ 32 * (t + 3) * (2 * t + 1) * (3 * t + 1) *
          (452 * t ^ 4 - 104 * t ^ 3 - 101 * t ^ 2 + 20 * t + 3))
        (Q := fun t ↦ (2 * t - 1) ^ 3)
        (R := fun t ↦ 86784 * t ^ 4 + 312704 * t ^ 3 + 378688 * t ^ 2 - 403680 * t + 76096)
        (-288) (-5184) (-30400) 0 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
        (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
      residue_bezout_two
        (P := fun t ↦ 32 * (t + 7 / 2) * (2 * t + 2) * (3 * t + 5 / 2) *
          (452 * (t + 1 / 2) ^ 4 - 104 * (t + 1 / 2) ^ 3 - 101 * (t + 1 / 2) ^ 2 +
            20 * (t + 1 / 2) + 3))
        (Q := fun t ↦ 8 * (t + 1 / 2) ^ 3)
        (R := fun t ↦ 86784 * t ^ 4 + 616448 * t ^ 3 + 551296 * t ^ 2 + 90880 * t - 23056)
        1680 31616 122240 (1 / 2) (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
        (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz; rw [hz]; congr 1 <;> ring)
        (fun _ ↦ by ring)]; norm_num

/-- Forward mirror map coefficients for $P(1, 1, 1, 2 \mid 4)$ across $t^0, t^1, t^2$ up to
$q^2$ (Section 5.1, lines 406–408). -/
theorem p1112_4_mirrorMap_up_to_d2 :
    let M := mirrorCoordSeries weightsP1112 ![4] (by decide)
    MvPowerSeries.coeff (mirrorExponent 1 0) (M 0) = 12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 1]) (M 0) = 696 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1]) (M 1) = 52 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2]) (M 1) = 4752 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2]) (M 2) = 52 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 3]) (M 2) = 22960 / 3 := by
  intro M
  rcases p1112_4_genusZeroVirtualConsts_up_to_d2 with ⟨hw10, hw11, hw12, hw20, hw21, hw22⟩
  have hpr : ((∏ i : Fin 4, (weightsP1112 i : ℂ)) /
      ∏ l : Fin 1, ((![4] : Fin 1 → ℕ) l : ℂ)) = 1 / 2 := by
    rw [prod_weightsP1112, Fin.prod_univ_one]; norm_num
  have hmf : ∀ r : ℕ, ((multiFactorial (![0, 0, r] : Fin 3 → ℕ) : ℕ) : ℂ) = (r.factorial : ℂ) :=
    fun r ↦ by simp [multiFactorial_def, Fin.prod_univ_three]
  have hlt2 : ∀ r : ℕ, ∀ q : Fin 3, q.val < 2 → (![0, 0, r] : Fin 3 → ℕ) q = 0 :=
    fun _ q hq ↦ by fin_cases q <;> [rfl; rfl; simp at hq]
  have hz0 : (0 : Fin 3 → ℕ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  refine ⟨?_,
    mirrorCoordSeries_coeff_of_genusZero _ 0 (hlt2 1) hw20 (by rw [hpr, hmf]; norm_num),
    mirrorCoordSeries_coeff_of_genusZero _ 1 (hlt2 1) hw11 (by rw [hpr, hmf]; norm_num),
    mirrorCoordSeries_coeff_of_genusZero _ 1 (hlt2 2) hw21
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 2) hw12
      (by rw [hpr, hmf]; norm_num [Nat.factorial]),
    mirrorCoordSeries_coeff_of_genusZero _ 2 (hlt2 3) hw22
      (by rw [hpr, hmf]; norm_num [Nat.factorial])⟩
  rw [hz0]
  exact mirrorCoordSeries_coeff_of_genusZero _ 0 (hlt2 0) hw10 (by rw [hpr, hmf]; norm_num)

/-! #### Graph-by-Graph Elliptic Residues at $d = 2$ on $P(1, 1, 1, 2 \mid 4)$ -/

private lemma chernCoeff_two_p1112_4 : chernCoeff weightsP1112 ![4] 2 = 5 := by
  rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
  simp [Fin.sum_univ_four, weightsP1112_def]; norm_num

private lemma sel_elliptic_p1112_4_d2 :
    SatisfiesGWSelectionRule weightsP1112 ![4] 1 2 ![0, 0, 2] := by
  rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_p1112_4, Fin.sum_univ_three]; decide

/-- Type (i) $\sigma = (2)$ elliptic graph residue for $P(1, 1, 1, 2 \mid 4)$ at $d = 2$,
$n = (0, 0, 2)$. -/
theorem p1112_4_resTypeI_indiscrete_d2 :
    resTypeI weightsP1112 ![4] 2 ![0, 0, 2] (Nat.Partition.indiscrete 2) = 840 := by
  rw [resTypeI_two_indiscrete_eq_of_sel (by decide) ha_p1112 sel_elliptic_p1112_4_d2]
  have hr : ∀ p ∈ ({(0 : ℂ), 1 / 2} : Set ℂ), ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        (topChernPoly weightsP1112 ![4] z₀ / (24 * (∏ i : Fin 4, (weightsP1112 i : ℂ)) ^ 3 *
            z₀ ^ 4)) *
          ((1 / z₁ ^ 4) * ((∏ l : Fin 1, polyE (![4] l) z₀ z₁) /
              (polyQ weightsP1112 z₀ z₁ * (z₁ - z₀))) *
            ((∏ l : Fin 1, polyE (![4] l) z₁ 1) /
              (polyQ weightsP1112 z₁ 1 * (2 * z₁ - z₀ - 1) *
                ∏ l : Fin 1, ((![4] : Fin 1 → ℕ) l : ℂ) * z₁))) *
          ∏ q : Fin 3, (polyW q.val z₀ z₁ + polyW q.val z₁ 1) ^ (![0, 0, 2] q)) 0 =
        (20 * (z₁ + 3) * (2 * z₁ + 1) ^ 2 * (3 * z₁ + 1)) / (z₁ ^ 2 * (2 * z₁ - 1)) := by
    intro p hp
    filter_upwards [nhdsNE_zero_or_half hp] with z₁ ⟨hz10, hz1m1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    refine (residue_simple_pole
      (P := fun z₀ ↦ 5 * (z₁ + 3) * (3 * z₁ + 1) * (z₀ + 3 * z₁) * (3 * z₀ + z₁) *
        (z₀ + 2 * z₁ + 1) ^ 2)
      (Q := fun z₀ ↦ (3 / 4 : ℂ) * z₁ ^ 3 * (z₁ - z₀) * (2 * z₁ - z₀ - 1)) 0
      (by fun_prop) (by fun_prop) (by simp [hz10, hu]) ?_).trans ?_
    · have hu' : 2 * z₁ - 1 ≠ 0 := hu
      filter_upwards [eventually_nhdsNE_ne₂ 0 (-z₁) z₁ (neg_ne_zero.mpr hz10).symm hz10.symm,
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hu'.symm)]
        with z₀ ⟨hz0, hz01, hz0z1⟩ hz0prop
      have hz01' : z₀ + z₁ ≠ 0 := fun h ↦ hz01 (eq_neg_of_add_eq_zero_left h)
      have hz1m1' : z₁ + 1 ≠ 0 := fun h ↦ hz1m1 (eq_neg_of_add_eq_zero_left h)
      have hdiff1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz0z1.symm
      have hdiff2 : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hz0prop (by linear_combination -h)
      rw [topChernPoly_def, show 4 - 1 - 1 = 2 from rfl, chernCoeff_two_p1112_4, prod_weightsP1112,
        Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
        polyQ_weightsP1112, polyQ_weightsP1112, polyE_four_eq z₀ z₁, polyE_four_eq z₁ 1,
        Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
        show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
      dsimp; field_simp [hz0, hz10, hz01', hz1m1', hdiff1, hdiff2]; ring
    · field_simp [hz10, hu]; ring
  rw [residue_bezout_one (P := fun t ↦ 20 * (t + 3) * (2 * t + 1) ^ 2 * (3 * t + 1))
      (Q := fun t ↦ 2 * t - 1) (R := fun t ↦ 240 * t ^ 2 + 1040 * t + 2220) (-60) (-560) 0
      (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr 0 (Or.inl rfl)] with z hz; simpa using hz) (fun _ ↦ by ring),
    residue_simple_pole (P := fun t ↦ 20 * (t + 7 / 2) * (2 * t + 2) ^ 2 * (3 * t + 5 / 2))
      (Q := fun t ↦ 2 * (t + 1 / 2) ^ 2) (1 / 2) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [hr (1 / 2) (Or.inr rfl)] with z hz; rw [hz]; congr 1 <;> ring)]; norm_num

/-- Type (i) $\sigma = (1, 1)$ elliptic graph residue for $P(1, 1, 1, 2 \mid 4)$ at $d = 2$,
$n = (0, 0, 2)$. -/
theorem p1112_4_resTypeI_part11_d2 :
    resTypeI weightsP1112 ![4] 2 ![0, 0, 2] part11 = 60 := by
  rw [resTypeI_two_part11_eq_of_sel (by decide) ha_p1112 sel_elliptic_p1112_4_d2]
  have hcongr : ∀ᶠ z₁ in 𝓝[≠] (0 : ℂ),
      TauCeti.Contour.residue (fun z₀ ↦
        ((1 / 2 : ℂ) / (24 * (∏ i : Fin 4, (weightsP1112 i : ℂ)) ^ 3 * z₀ ^ 4)) *
          (topChernPoly weightsP1112 ![4] z₀ /
            (∏ l : Fin 1, ((![4] : Fin 1 → ℕ) l : ℂ) * z₀)) *
          ((1 / z₁ ^ 4) * (((∏ l : Fin 1, polyE (![4] l) z₀ z₁) /
              (polyQ weightsP1112 z₀ z₁ * (z₁ - z₀))) *
            ((∏ l : Fin 1, polyE (![4] l) z₀ 1) / (polyQ weightsP1112 z₀ 1 * (1 - z₀))))) *
          ∏ p : Fin 3, (polyW p.val z₀ z₁ + polyW p.val z₀ 1) ^ (![0, 0, 2] p)) 0 =
        (30 * (z₁ + 1) ^ 2) / z₁ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
    have hz10 : z₁ ≠ 0 := hz₁
    refine (residue_simple_pole
      (P := fun z₀ ↦ 5 * (z₀ + 3 * z₁) * (3 * z₀ + z₁) * (z₀ + 3) * (3 * z₀ + 1) *
        (2 * z₀ + z₁ + 1) ^ 2)
      (Q := fun z₀ ↦ (3 / 2 : ℂ) * z₁ ^ 3 * (z₁ - z₀) * (1 - z₀)) 0
      (by fun_prop) (by fun_prop) (by simp [hz10]) ?_).trans ?_
    · filter_upwards [eventually_nhdsNE_ne₂ 0 (-z₁) (-1) (neg_ne_zero.mpr hz10).symm (by norm_num)]
        with z₀ ⟨hz0, hz01, hz0m1⟩
      rw [topChernPoly_def, show 4 - 1 - 1 = 2 from rfl, chernCoeff_two_p1112_4, prod_weightsP1112,
        Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
        polyQ_weightsP1112, polyQ_weightsP1112, div_mul_eq_div_div (polyE 4 z₀ z₁),
        polyE_four_div_add (fun h ↦ hz01 (eq_neg_of_add_eq_zero_left h)),
        div_mul_eq_div_div (polyE 4 z₀ 1),
        polyE_four_div_add (fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)),
        Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
        show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
      dsimp; field_simp [hz0, hz10]; ring
    · field_simp [hz10]; ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
  exact res_poly1 30 60 fun _ ↦ 30

/-- Type (ii) cyclic loop elliptic graph residue for $P(1, 1, 1, 2 \mid 4)$ at $d = 2$,
$n = (0, 0, 2)$. -/
theorem p1112_4_resTypeII_d2 :
    resTypeII weightsP1112 ![4] 2 ![0, 0, 2] = -1720 := by
  rw [resTypeII_two_eq_of_sel ha_p1112 sel_elliptic_p1112_4_d2]
  have hpt : ∀ z₀ : ℂ, z₀ ≠ 0 → z₀ ≠ -1 → z₀ ≠ 1 →
      integrandTypeII weightsP1112 ![4] 2 ![0, 0, 2] ![z₀, 1] =
        (-4 * (z₀ + 1) ^ 2 * (z₀ + 3) ^ 2 * (3 * z₀ + 1) ^ 2) / (z₀ ^ 3 * (z₀ - 1) ^ 2) := by
    intro z₀ hz0 hz0m1 hz01
    have hadd : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
    have hadd' : 1 + z₀ ≠ 0 := by rwa [add_comm]
    have hsub1 : 2 * z₀ - 1 - 1 ≠ 0 := fun h ↦ hz01 (by linear_combination h / 2)
    have hsub2 : (2 : ℂ) - z₀ - z₀ ≠ 0 := fun h ↦ hz01 (by linear_combination -h / 2)
    rw [seqLoopResidue_two_integrandTypeII_apply, prod_weightsP1112, Fin.prod_univ_one,
      Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
      polyQ_weightsP1112, polyQ_weightsP1112, polyE_four_eq z₀ 1, polyE_four_eq 1 z₀,
      Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl,
      show (1 : Fin 3).val = 1 from rfl, show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
    dsimp; field_simp [hz0, hadd, hadd', hsub1, hsub2]; ring
  rw [residue_bezout_two (P := fun t ↦ -4 * (t + 1) ^ 2 * (t + 3) ^ 2 * (3 * t + 1) ^ 2)
      (Q := fun t ↦ (t - 1) ^ 2)
      (R := fun t ↦ -36 * t ^ 3 - 312 * t ^ 2 + 732 * t - 4480)
      (-36) (-384) (-1720) 0 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [eventually_nhdsNE_ne₂ 0 (-1) 1 (by norm_num) (by norm_num)] with z hz
          simpa using hpt z hz.1 hz.2.1 hz.2.2) (fun _ ↦ by ring),
    residue_bezout_one (P := fun t ↦ -4 * (t + 2) ^ 2 * (t + 4) ^ 2 * (3 * t + 4) ^ 2)
      (Q := fun t ↦ (t + 1) ^ 3)
      (R := fun t ↦ -36 * t ^ 4 - 528 * t ^ 3 - 3088 * t ^ 2 - 5120 * t - 2560)
      (-4096) 0 1 (by fun_prop) (by fun_prop) (by fun_prop) (by norm_num)
      (by filter_upwards [eventually_nhdsNE_ne₂ 1 0 (-1) (by norm_num) (by norm_num)] with z hz
          rw [hpt z hz.2.1 hz.2.2 hz.1]; congr 1 <;> ring) (fun _ ↦ by ring)]; norm_num

/-- **Non-vanishing Type (iii) Fano star-cluster residue** for $P(1, 1, 1, 2 \mid 4)$ at $d = 2$,
$n = (0, 0, 2)$ ($f = 1$, $\sigma = (1)$), equal to $608 / 3 \neq 0$ because $c_1 = 1 > 0$. -/
theorem p1112_4_resTypeIII_d2 :
    (∑ f ∈ Finset.Ico 1 2, ∑ σ : Nat.Partition (2 - f),
      resTypeIII weightsP1112 ![4] 2 ![0, 0, 2] f σ) = 608 / 3 ∧
      resTypeIII weightsP1112 ![4] 2 ![0, 0, 2] 1 (Nat.Partition.indiscrete (2 - 1)) = 608 / 3 := by
  have hsum : (∑ f ∈ Finset.Ico 1 2, ∑ σ : Nat.Partition (2 - f),
      resTypeIII weightsP1112 ![4] 2 ![0, 0, 2] f σ) = 608 / 3 := by
    rw [resTypeIII_two_eq_of_sel ha_p1112 sel_elliptic_p1112_4_d2]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
    have houter : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
        TauCeti.Contour.residue (fun w ↦
          (1 / (24 * (∏ i : Fin 4, (weightsP1112 i : ℂ)) ^ 2)) *
            (-(((4 : ℂ) - 1) / (4 : ℂ)) / w ^ 4 - (((4 : ℂ) + 1) / (4 : ℂ)) / z₀ ^ 4) *
            (1 / ((w - z₀) ^ 2 * polyQ weightsP1112 w z₀)) *
            (∏ l : Fin 1, polyE (![4] l) w z₀ /
              ((((![4] : Fin 1 → ℕ) l : ℂ) * w) * (((![4] : Fin 1 → ℕ) l : ℂ) * z₀))) *
            ((∏ l : Fin 1, polyE (![4] l) z₀ 1) / (polyQ weightsP1112 z₀ 1 * (1 - z₀))) *
            ∏ p : Fin 3, (polyW p.val w z₀ + polyW p.val z₀ 1) ^ (![0, 0, 2] p)) z₀ =
          (32 * (z₀ + 3) * (3 * z₀ + 1) ^ 2) / (3 * z₀ ^ 2) := by
      filter_upwards [eventually_nhdsNE_ne₂ 0 (-1) 1 (by norm_num) (by norm_num)]
        with z₀ ⟨hz0, hz0m1, hz01⟩
      let K : ℂ := (z₀ + 3) * (3 * z₀ + 1) / (6 * z₀ ^ 3 * (z₀ - 1))
      let h_w : ℂ → ℂ := fun w ↦
        ((3 * z₀ ^ 4 + 5 * w ^ 4) * (w + 3 * z₀) * (3 * w + z₀) * (w + 2 * z₀ + 1) ^ 2) /
          ((w - z₀) ^ 2 * w ^ 4)
      have hcongr : ∀ᶠ w in 𝓝[≠] z₀,
          (1 / (24 * (∏ i : Fin 4, (weightsP1112 i : ℂ)) ^ 2)) *
            (-(((4 : ℂ) - 1) / (4 : ℂ)) / w ^ 4 - (((4 : ℂ) + 1) / (4 : ℂ)) / z₀ ^ 4) *
            (1 / ((w - z₀) ^ 2 * polyQ weightsP1112 w z₀)) *
            (∏ l : Fin 1, polyE (![4] l) w z₀ /
              ((((![4] : Fin 1 → ℕ) l : ℂ) * w) * (((![4] : Fin 1 → ℕ) l : ℂ) * z₀))) *
            ((∏ l : Fin 1, polyE (![4] l) z₀ 1) / (polyQ weightsP1112 z₀ 1 * (1 - z₀))) *
            ∏ p : Fin 3, (polyW p.val w z₀ + polyW p.val z₀ 1) ^ (![0, 0, 2] p) = K * h_w w := by
        filter_upwards [eventually_nhdsNE_ne₂ z₀ 0 (-z₀) hz0
          (fun h ↦ hz0 (by linear_combination h / 2))] with w ⟨hwz, hw0, hwneg⟩
        have hwadd : w + z₀ ≠ 0 := fun h ↦ hwneg (eq_neg_of_add_eq_zero_left h)
        have hz0m1' : z₀ + 1 ≠ 0 := fun h ↦ hz0m1 (eq_neg_of_add_eq_zero_left h)
        have h1z0 : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz01.symm
        have hz01' : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz01
        have hwz' : w - z₀ ≠ 0 := sub_ne_zero.mpr hwz
        rw [prod_weightsP1112, Fin.prod_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero,
          polyQ_weightsP1112, polyQ_weightsP1112, polyE_four_eq w z₀, polyE_four_eq z₀ 1,
          Fin.prod_univ_three, show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
          show (2 : Fin 3).val = 2 from rfl, polyW_two, polyW_two]
        dsimp [K, h_w]; field_simp [hz0, hw0, hwadd, hz0m1', h1z0, hz01', hwz']; ring
      have hres_w : TauCeti.Contour.residue h_w z₀ = 64 * z₀ * (z₀ - 1) * (3 * z₀ + 1) :=
        residue_bezout_one
          (P := fun t ↦ (3 * z₀ ^ 4 + 5 * (z₀ + t) ^ 4) * (4 * z₀ + t) * (4 * z₀ + 3 * t) *
            (3 * z₀ + 1 + t) ^ 2)
          (Q := fun t ↦ (z₀ + t) ^ 4)
          (R := fun t ↦ 15 * t ^ 6 + (230 * z₀ + 30) * t ^ 5 +
            (1465 * z₀ ^ 2 + 370 * z₀ + 15) * t ^ 4 +
            (4868 * z₀ ^ 3 + 1948 * z₀ ^ 2 + 204 * z₀) * t ^ 3 +
            (8474 * z₀ ^ 4 + 4404 * z₀ ^ 3 + 618 * z₀ ^ 2) * t ^ 2 +
            (7372 * z₀ ^ 5 + 4504 * z₀ ^ 4 + 732 * z₀ ^ 3) * t +
            2552 * z₀ ^ 6 + 1744 * z₀ ^ 5 + 312 * z₀ ^ 4)
          (128 * z₀ ^ 2 * (3 * z₀ + 1) ^ 2) (64 * z₀ * (z₀ - 1) * (3 * z₀ + 1)) z₀
          (by fun_prop) (by fun_prop) (by fun_prop) (by simp [hz0])
          (Filter.Eventually.of_forall fun w ↦ by dsimp [h_w]; congr 1 <;> ring) (fun _ ↦ by ring)
      rw [TauCeti.Contour.residue_congr_nhdsNE hcongr, TauCeti.Contour.residue_const_mul, hres_w]
      dsimp [K]; have hz01' : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz01
      field_simp [hz0, hz01']; ring
    rw [TauCeti.Contour.residue_congr_nhdsNE houter]
    exact res_poly1 32 (608 / 3) fun z ↦ 96 * z + 352
  exact ⟨hsum, by rwa [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
    sum_partition_one] at hsum⟩

/-- Type (iv) point-cluster elliptic graph residue for $P(1, 1, 1, 2 \mid 4)$ at $d = 2$,
$n = (0, 0, 2)$. -/
theorem p1112_4_resTypeIV_d2 :
    resTypeIV weightsP1112 ![4] 2 ![0, 0, 2] = -512 / 3 := by
  rw [resTypeIV_eq _ _ (by decide) ha_p1112 hk_four, ite_eq_left sel_elliptic_p1112_4_d2,
    symmetricFactorR_def]
  simp [Fin.prod_univ_four, Fin.sum_univ_four, Fin.prod_univ_three, weightsP1112_def]; norm_num

/-- Complete B-model genus-$1$ virtual constants and $F_1^B$ coefficients up to $q^2$ for
$P(1, 1, 1, 2 \mid 4)$ (Section 5.1, line 419). -/
theorem p1112_4_ellipticBSeries_up_to_d2 :
    let hmN : 1 + 2 ≤ 4 := by decide
    genusOneDegreeZeroConst weightsP1112 ![4] = -1 / 12 ∧
      ellipticVirtualConst weightsP1112 ![4] 1 ![0, 0, 1] = -13 / 3 ∧
      ellipticVirtualConst weightsP1112 ![4] 2 ![0, 0, 2] = -788 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1])
        (ellipticBSeries weightsP1112 ![4] hmN) = -13 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2])
        (ellipticBSeries weightsP1112 ![4] hmN) = -394 := by
  intro hmN
  have hg10 : genusOneDegreeZeroConst weightsP1112 ![4] = -1 / 12 := by
    rw [genusOneDegreeZeroConst_def]
    change -((∏ l : Fin 1, _) / (24 * ∏ i : Fin 4, _)) * chernCoeff _ _ 1 = _
    rw [chernCoeff_one]
    simp [Fin.sum_univ_four, Fin.prod_univ_four, weightsP1112_def]; norm_num
  have hel1 : ellipticVirtualConst weightsP1112 ![4] 1 ![0, 0, 1] = -13 / 3 := by
    have hsel1 : SatisfiesGWSelectionRule weightsP1112 ![4] 1 1 ![0, 0, 1] := by
      rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_p1112_4, Fin.sum_univ_three]; decide
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha_p1112 (by decide) rfl hsel1,
      resTypeIV_eq _ _ le_rfl ha_p1112 hk_four, ite_eq_left hsel1, chernCoeff_two_p1112_4,
      symmetricFactorR_def]
    simp [Fin.prod_univ_four, Fin.sum_univ_four, Fin.prod_univ_three, weightsP1112_def,
      Nat.factorial]; norm_num
  have hel2 : ellipticVirtualConst weightsP1112 ![4] 2 ![0, 0, 2] = -788 := by
    rw [ellipticVirtualConst_of_pos _ _ (by decide : 1 ≤ 2), sum_partition_two,
      p1112_4_resTypeI_indiscrete_d2, p1112_4_resTypeI_part11_d2, p1112_4_resTypeII_d2,
      p1112_4_resTypeIII_d2.1, p1112_4_resTypeIV_d2]; norm_num
  have hB : ∀ (d r : ℕ), d ≠ 0 →
      MvPowerSeries.coeff (mirrorExponent d ![0, 0, r]) (ellipticBSeries weightsP1112 ![4] hmN) =
        ellipticVirtualConst weightsP1112 ![4] d ![0, 0, r] / (r.factorial : ℂ) := by
    intro d r hd
    have hfn : (fun p : Fin 3 ↦ (mirrorExponent (N := 4) (m := 1) d ![0, 0, r]) (some p)) =
        ![0, 0, r] := funext (mirrorExponent_some (N := 4) (m := 1) d ![0, 0, r])
    have hst : stripZeroOne (![0, 0, r] : Fin 3 → ℕ) = ![0, 0, r] := by
      ext p; rw [stripZeroOne_apply]; fin_cases p <;> simp
    rw [coeff_ellipticBSeries, mirrorExponent_none, ite_eq_right hd, mirrorExponent_some,
      mirrorExponent_some, ite_eq_left ⟨rfl, rfl⟩, hfn, hst]
    simp [multiFactorial_def, Fin.prod_univ_three]
  exact ⟨hg10, hel1, hel2, by rw [hB 1 1 one_ne_zero, hel1]; norm_num,
    by rw [hB 2 2 two_ne_zero, hel2]; norm_num [Nat.factorial]⟩

/-! #### Degree-2 Polynomial Mirror Inversion & Genus-1 A-Series Extraction -/

private def p1112FwdPoly : MirrorVar 4 1 → MvPolynomial (MirrorVar 4 1) ℂ
  | none => MvPolynomial.X none + 52 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2)
  | some p =>
    ![MvPolynomial.X (some 0) + 12 * MvPolynomial.X none +
        696 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2),
      MvPolynomial.X (some 1) + 52 * MvPolynomial.X none * MvPolynomial.X (some 2) +
        4752 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 2,
      MvPolynomial.X (some 2) + 52 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2 +
        91840 * MvPolynomial.C (1 / 12) * MvPolynomial.X none ^ 2 *
          MvPolynomial.X (some 2) ^ 3] p

private def p1112CandPoly : MirrorVar 4 1 → MvPolynomial (MirrorVar 4 1) ℂ
  | none => MvPolynomial.X none * (1 - 52 * MvPolynomial.X none * MvPolynomial.X (some 2))
  | some p =>
    ![MvPolynomial.X (some 0) - 12 * MvPolynomial.X none -
        72 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2),
      MvPolynomial.X (some 1) - 52 * MvPolynomial.X none * MvPolynomial.X (some 2) +
        656 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 2,
      MvPolynomial.X (some 2) - 52 * MvPolynomial.X none * MvPolynomial.X (some 2) ^ 2 +
        5504 * MvPolynomial.C (1 / 12) * MvPolynomial.X none ^ 2 *
          MvPolynomial.X (some 2) ^ 3] p

private def p1112EllipticBPoly : MvPolynomial (MirrorVar 4 1) ℂ :=
  -MvPolynomial.C (1 / 12) * MvPolynomial.X (some 1) -
    52 * MvPolynomial.C (1 / 12) * MvPolynomial.X none * MvPolynomial.X (some 2) -
    394 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 2

private lemma mvPoly_C_X_none_X_two (c : ℂ) (d r : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X none ^ d *
      MvPolynomial.X (some 2) ^ r : MvPolynomial (MirrorVar 4 1) ℂ) =
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) d ![0, 0, r]) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_eq_smul_one,
    show (1 : MvPolynomial (MirrorVar 4 1) ℂ) = MvPolynomial.monomial 0 1 from rfl,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, zero_add, mul_one, mul_one]
  refine congrArg (MvPolynomial.monomial · c) ?_
  ext v; cases v with
  | none => rw [mirrorExponent_none]; simp
  | some p => rw [mirrorExponent_some]; fin_cases p <;> simp

private lemma mirrorExponent_p1112_inj {d₁ r₁ d₂ r₂ : ℕ}
    (h : mirrorExponent (N := 4) (m := 1) d₁ ![0, 0, r₁] =
      mirrorExponent (N := 4) (m := 1) d₂ ![0, 0, r₂]) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  have hd := congrArg (· none) h
  have hr := congrArg (· (some 2)) h
  rw [mirrorExponent_none, mirrorExponent_none] at hd
  rw [mirrorExponent_some, mirrorExponent_some] at hr
  exact ⟨hd, hr⟩

private lemma eq_mirrorExponent_of_lt_two_zero {e : MirrorVar 4 1 →₀ ℕ}
    (h : ∀ q : Fin 3, q.val < 2 → e (some q) = 0) :
    e = mirrorExponent (N := 4) (m := 1) (e none) ![0, 0, e (some 2)] := by
  conv_lhs => rw [eq_mirrorExponent e]
  congr 1; ext q
  fin_cases q
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · rfl

private lemma coeff_p1112TriPoly (p : Fin 3) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ) (e : MirrorVar 4 1 →₀ ℕ) :
    (MvPolynomial.C c₀ * MvPolynomial.X (some p) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁]) c₁ +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂]) c₂).coeff e =
    (if Finsupp.single (some p) 1 = e then c₀ else 0) +
      (if mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁] = e then c₁ else 0) +
      (if mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂] = e then c₂ else 0) := by
  simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]

private lemma p1112TriPoly_eval (p : Fin 3) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ) :
    let P : MvPolynomial (MirrorVar 4 1) ℂ :=
      MvPolynomial.C c₀ * MvPolynomial.X (some p) +
        MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁]) c₁ +
        MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂]) c₂
    P.coeff (Finsupp.single (some p) 1) = c₀ ∧
      P.coeff (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁]) = c₁ ∧
      P.coeff (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂]) = c₂ := by
  have hne0 : ∀ (d r : ℕ), 1 ≤ d →
      mirrorExponent (N := 4) (m := 1) d ![0, 0, r] ≠ Finsupp.single (some p) 1 := fun d r hd h ↦ by
    have := congrArg (· none) h; rw [mirrorExponent_none, Finsupp.single_eq_of_ne (by simp)] at this
    omega
  have hne12 : mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁] ≠
      mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂] :=
    fun h ↦ by have := (mirrorExponent_p1112_inj h).1; omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [coeff_p1112TriPoly]
  · rw [ite_eq_left rfl, ite_eq_right (hne0 1 r₁ le_rfl),
      ite_eq_right (hne0 2 r₂ (by decide))]; ring
  · rw [ite_eq_right (hne0 1 r₁ le_rfl).symm, ite_eq_left rfl,
      ite_eq_right hne12.symm]; ring
  · rw [ite_eq_right (hne0 2 r₂ (by decide)).symm, ite_eq_right hne12,
      ite_eq_left rfl]; ring

private lemma p1112_series_eq_triPoly {G : MvPowerSeries (MirrorVar 4 1) ℂ}
    (p : Fin 3) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ)
    (h0 : ∀ e : MirrorVar 4 1 →₀ ℕ, e none = 0 →
      MvPowerSeries.coeff e G = if e = Finsupp.single (some p) 1 then c₀ else 0)
    (hnlt2 : ∀ e : MirrorVar 4 1 →₀ ℕ, e none ≠ 0 →
      (¬ ∀ q : Fin 3, q.val < 2 → e (some q) = 0) → MvPowerSeries.coeff e G = 0)
    (hd1 : MvPowerSeries.coeff (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁]) G = c₁)
    (hd1_zero : ∀ r : ℕ, r ≠ r₁ →
      MvPowerSeries.coeff (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r]) G = 0)
    (hd2 : MvPowerSeries.coeff (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂]) G = c₂)
    (hd2_zero : ∀ r : ℕ, r ≠ r₂ →
      MvPowerSeries.coeff (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r]) G = 0)
    {e : MirrorVar 4 1 →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e G =
      (MvPolynomial.C c₀ * MvPolynomial.X (some p) +
        MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁]) c₁ +
        MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂]) c₂).coeff e := by
  rw [coeff_p1112TriPoly]
  rcases eq_or_ne (e none) 0 with he0 | he_pos
  · have hne : ∀ d r, 1 ≤ d → mirrorExponent (N := 4) (m := 1) d ![0, 0, r] ≠ e :=
      fun d r hd h ↦ by have := congrArg (· none) h; rw [mirrorExponent_none, he0] at this; omega
    rw [h0 e he0, ite_eq_right (hne 1 r₁ le_rfl), ite_eq_right (hne 2 r₂ (by decide)),
      add_zero, add_zero]
    by_cases hx : e = Finsupp.single (some p) 1 <;> simp [hx, eq_comm]
  · rw [ite_eq_right (fun h ↦ he_pos (by rw [← h]; simp)), zero_add]
    by_cases hlt2 : ∀ q : Fin 3, q.val < 2 → e (some q) = 0
    · have he_eq := eq_mirrorExponent_of_lt_two_zero hlt2
      rcases (by omega : e none = 1 ∨ e none = 2) with h1 | h2
      · rw [h1] at he_eq; rw [he_eq]
        have hne2 : mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂] ≠
            mirrorExponent (N := 4) (m := 1) 1 ![0, 0, e (some 2)] := fun h ↦ by
          have := (mirrorExponent_p1112_inj h).1; omega
        rw [ite_eq_right hne2, add_zero]
        by_cases hr : e (some 2) = r₁
        · rw [hr, hd1, ite_eq_left rfl]
        · rw [hd1_zero _ hr, ite_eq_right (fun h ↦ hr (mirrorExponent_p1112_inj h).2.symm)]
      · rw [h2] at he_eq; rw [he_eq]
        rw [ite_eq_right (fun h ↦ by have := (mirrorExponent_p1112_inj h).1; omega), zero_add]
        by_cases hr : e (some 2) = r₂
        · rw [hr, hd2, ite_eq_left rfl]
        · rw [hd2_zero _ hr, ite_eq_right (fun h ↦ hr (mirrorExponent_p1112_inj h).2.symm)]
    · rw [hnlt2 e he_pos hlt2,
        ite_eq_right (fun h ↦ hlt2 fun q hq ↦ by
          rw [← h, mirrorExponent_some]; fin_cases q <;> [rfl; rfl; simp at hq]),
        ite_eq_right (fun h ↦ hlt2 fun q hq ↦ by
          rw [← h, mirrorExponent_some]; fin_cases q <;> [rfl; rfl; simp at hq]),
        add_zero]

private lemma p1112_fwd_agree (v : MirrorVar 4 1) (e : MirrorVar 4 1 →₀ ℕ) (he : e none ≤ 2) :
    MvPowerSeries.coeff e (mirrorSubstMap weightsP1112 ![4] (by decide) v) =
      (p1112FwdPoly v).coeff e := by
  rcases p1112_4_mirrorMap_up_to_d2 with ⟨hm01, hm02, hm11, hm12, hm21, hm22⟩
  have hz0 : (0 : Fin 3 → ℕ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  rw [hz0] at hm01
  have hcoord : ∀ (p : Fin 3) (c₁ c₂ : ℂ) (r₁ r₂ : ℕ),
      r₁ = p.val → r₂ = p.val + 1 →
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, r₁])
        (mirrorCoordSeries weightsP1112 ![4] (by decide) p) = c₁ →
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, r₂])
        (mirrorCoordSeries weightsP1112 ![4] (by decide) p) = c₂ →
      ∀ e' : MirrorVar 4 1 →₀ ℕ, e' none ≤ 2 →
      MvPowerSeries.coeff e' (mirrorCoordSeries weightsP1112 ![4] (by decide) p) =
        (MvPolynomial.C 1 * MvPolynomial.X (some p) +
          MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, r₁]) c₁ +
          MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, r₂]) c₂).coeff e' := by
    intro p c₁ c₂ r₁ r₂ hr₁ hr₂ hc₁ hc₂ e' he'
    have hlt2_vec : ∀ r : ℕ, ∀ q : Fin 3, q.val < 2 → (![0, 0, r] : Fin 3 → ℕ) q = 0 :=
      fun _ q hq ↦ by fin_cases q <;> [rfl; rfl; simp at hq]
    have hvan : ∀ (d r : ℕ), 1 ≤ d → d + p.val ≠ r + 1 →
        MvPowerSeries.coeff (mirrorExponent (N := 4) (m := 1) d ![0, 0, r])
          (mirrorCoordSeries weightsP1112 ![4] (by decide) p) = 0 := fun d r hd hne ↦ by
      rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
        ite_eq_left (Or.inr fun q hq ↦ by rw [mirrorExponent_some]; exact hlt2_vec r q hq),
        mirrorExponent_none]
      simp_rw [mirrorExponent_some]
      rw [genusZeroVirtualConst_eq_zero_of_not_sel ha_p1112 hd, zero_div, mul_zero]
      rw [firstChernCoeff_p1112_4, Fin.sum_univ_three]
      change (1 : ℤ) * (d : ℤ) + (4 - 1 - 2) ≠
        ((4 - 1 - 1 - p.val : ℕ) : ℤ) + 0 + (0 + 0 + (r : ℤ) * 1)
      have hpv : p.val ≤ 2 := by omega
      omega
    refine p1112_series_eq_triPoly p 1 c₁ c₂ r₁ r₂
      (fun e₀ he0 ↦ ?_) (fun e₀ he_pos hn ↦ ?_) hc₁
      (fun r hr ↦ hvan 1 r le_rfl (by omega)) hc₂ (fun r hr ↦ hvan 2 r (by decide) (by omega)) he'
    · have htail0 := coeff_eq_zero_of_novikov_lt
        (one_le_weightedOrder_mirrorCoordTail weightsP1112 ![4] (by decide) ha_p1112 hk_four p)
        (by omega : e₀ none < 1)
      rw [mirrorCoordTail_def, map_sub, sub_eq_zero] at htail0
      rw [htail0, MvPowerSeries.coeff_X]
    · rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
        ite_eq_right (fun h ↦ h.elim he_pos hn), mul_zero]
  cases v with
  | none =>
    let P_t1 : MvPolynomial (MirrorVar 4 1) ℂ :=
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 1]) 52
    have ht1 : ∀ e' : MirrorVar 4 1 →₀ ℕ, e' none < 2 →
        MvPowerSeries.coeff e' (mirrorCoordTail weightsP1112 ![4] (by decide) 1) =
          P_t1.coeff e' := by
      intro e' he1
      have hne2 : mirrorExponent (N := 4) (m := 1) 2 ![0, 0, 2] ≠ e' := fun h ↦ by
        have := congrArg (· none) h; rw [mirrorExponent_none] at this; omega
      rw [mirrorCoordTail_def, map_sub, hcoord 1 52 4752 1 2 rfl rfl hm11 hm12 e' (by omega),
        coeff_p1112TriPoly, MvPowerSeries.coeff_X, ite_eq_right hne2, add_zero]
      dsimp [P_t1]; rw [MvPolynomial.coeff_monomial]
      by_cases hx : e' = Finsupp.single (some 1) 1
      · subst hx
        have hne1 : mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 1] ≠
            Finsupp.single (some 1) 1 := fun h ↦ by
          have := congrArg (· none) h
          rw [mirrorExponent_none, Finsupp.single_eq_of_ne (by simp)] at this; omega
        simp [hne1]
      · simp [hx, eq_comm]
    have hord := approxMirrorInv_mirrorNovikov_trunc weightsP1112 ![4] (by decide) ha_p1112
      hk_four 2 P_t1 ht1
    have hpoly_eq : (MvPolynomial.X none *
        ∑ r ∈ Finset.range 2, MvPolynomial.C ((r.factorial : ℂ)⁻¹) * P_t1 ^ r :
          MvPolynomial (MirrorVar 4 1) ℂ) = p1112FwdPoly none := by
      dsimp [P_t1, p1112FwdPoly]
      rw [← mvPoly_C_X_none_X_two 52 1 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, inv_one, map_one, map_ofNat, pow_zero, pow_one, mul_one,
        zero_add]; ring
    rw [hpoly_eq] at hord
    simpa [MvPolynomial.coeff_coe] using (approxMirrorInv_le_weightedOrder_sub_iff 2).mp hord e he
  | some p =>
    rw [mirrorSubstMap_some]
    fin_cases p <;> dsimp
    · rw [hcoord 0 12 696 0 1 rfl rfl hm01 hm02 e he]
      congr 1
      rw [← mvPoly_C_X_none_X_two 12 1 0, ← mvPoly_C_X_none_X_two 696 2 1]
      dsimp [p1112FwdPoly]
      simp only [pow_zero, pow_one, mul_one, map_ofNat]; ring
    · rw [hcoord 1 52 4752 1 2 rfl rfl hm11 hm12 e he]
      congr 1
      rw [← mvPoly_C_X_none_X_two 52 1 1, ← mvPoly_C_X_none_X_two 4752 2 2]
      dsimp [p1112FwdPoly]
      simp only [pow_one, map_ofNat]; ring
    · rw [hcoord 2 52 (22960 / 3) 2 3 rfl rfl hm21 hm22 e he]
      congr 1
      rw [← mvPoly_C_X_none_X_two 52 1 2, ← mvPoly_C_X_none_X_two (22960 / 3) 2 3,
        show MvPolynomial.C (22960 / 3 : ℂ) = 91840 * MvPolynomial.C (1 / 12 : ℂ) by
          rw [← map_ofNat MvPolynomial.C 91840, ← map_mul]; congr 1; norm_num]
      dsimp [p1112FwdPoly]
      simp only [pow_one, map_ofNat]; ring

private lemma p1112_cand_dvd :
    ∃ R : MirrorVar 4 1 → MvPolynomial (MirrorVar 4 1) ℂ,
      ∀ v : MirrorVar 4 1,
        MvPolynomial.aeval p1112CandPoly (p1112FwdPoly v) - MvPolynomial.X v =
          MvPolynomial.X none ^ 3 * R v := by
  let Qv : MvPolynomial (MirrorVar 4 1) ℂ := MvPolynomial.X none
  let T2 : MvPolynomial (MirrorVar 4 1) ℂ := MvPolynomial.X (some 2)
  let v12 : MvPolynomial (MirrorVar 4 1) ℂ := MvPolynomial.C (1 / 12)
  let B : MvPolynomial (MirrorVar 4 1) ℂ := -52 * T2 ^ 2 + 5504 * v12 * Qv * T2 ^ 3
  have hv12 : (12 : MvPolynomial (MirrorVar 4 1) ℂ) * v12 = 1 := by
    dsimp [v12]; rw [← map_ofNat MvPolynomial.C 12, ← map_mul]
    rw [show (12 : ℂ) * (1 / 12) = 1 by norm_num, map_one]
  let R : MirrorVar 4 1 → MvPolynomial (MirrorVar 4 1) ℂ := fun
    | none => 52 * (1 - 52 * Qv * T2) ^ 2 * B + 52 * (-104 * T2 + 2704 * Qv * T2 ^ 2) * T2
    | some p =>
      ![696 * (1 - 52 * Qv * T2) ^ 2 * B + 696 * (-104 * T2 + 2704 * Qv * T2 ^ 2) * T2,
        52 * 5504 * v12 * T2 ^ 3 - 2704 * T2 * B +
          4752 * (1 - 52 * Qv * T2) ^ 2 * B * (2 * T2 + Qv * B) +
          4752 * (-104 * T2 + 2704 * Qv * T2 ^ 2) * T2 ^ 2,
        52 * (1 - 52 * Qv * T2) * (11008 * v12 * T2 ^ 4 + B ^ 2) + 52 * 52 * 104 * T2 ^ 4 +
          91840 * v12 * (1 - 52 * Qv * T2) ^ 2 * B *
            (3 * T2 ^ 2 + 3 * Qv * T2 * B + Qv ^ 2 * B ^ 2) +
          91840 * v12 * (-104 * T2 + 2704 * Qv * T2 ^ 2) * T2 ^ 3] p
  refine ⟨R, fun v ↦ ?_⟩
  cases v with
  | none =>
    dsimp [p1112FwdPoly]
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
    dsimp [p1112CandPoly, R, B, Qv, T2, v12]; ring
  | some p =>
    fin_cases p
    · dsimp [p1112FwdPoly]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
      dsimp [p1112CandPoly, R, B, Qv, T2, v12]; ring
    · dsimp [p1112FwdPoly]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
      dsimp [p1112CandPoly, R, B, Qv, T2, v12]; ring
    · dsimp [p1112FwdPoly]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rw [show (algebraMap ℂ (MvPolynomial (MirrorVar 4 1) ℂ)) (1 / 12) = v12 from rfl]
      dsimp [p1112CandPoly, R, B, Qv, T2, v12]
      linear_combination 8112 * Qv ^ 2 * T2 ^ 3 * hv12

private lemma p1112_inv_eq_cand (v : MirrorVar 4 1) {e : MirrorVar 4 1 →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e (mirrorInvSubstMap weightsP1112 ![4] (by decide) v) =
      (p1112CandPoly v).coeff e := by
  obtain ⟨R, hR⟩ := p1112_cand_dvd
  refine approxMirrorInv_coeff_eq_of_mvPoly_approx weightsP1112 ![4] (by decide) ha_p1112 hk_four 2
    p1112FwdPoly p1112CandPoly ?_ ?_ p1112_fwd_agree ?_ v he
  · rintro (_ | p); · simp [p1112CandPoly]
    · fin_cases p <;> simp [p1112CandPoly]
  · intro e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (K := 1)
      (R := 1 - 52 * MvPolynomial.X none * MvPolynomial.X (some 2))
      (by simp [p1112CandPoly]) (by omega)
  · intro w e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (hR w) (by omega)

/-- Inverse mirror map coefficients for $P(1, 1, 1, 2 \mid 4)$ across $x^0, x^1, x^2$ up to $Q^2$
(Equations (5.1)–(5.3), lines 413–415). -/
theorem p1112_4_inverseMirrorMap_up_to_d2 :
    let hmN : 1 + 2 ≤ 4 := by decide
    let I := mirrorInvSubstMap weightsP1112 ![4] hmN
    MvPowerSeries.coeff (mirrorExponent 1 0) (I (some 0)) = -12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 1]) (I (some 0)) = -72 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1]) (I (some 1)) = -52 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2]) (I (some 1)) = 656 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2]) (I (some 2)) = -52 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 3]) (I (some 2)) = 1376 / 3 := by
  intro hmN I
  have hz0 : (0 : Fin 3 → ℕ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  have h0 : p1112CandPoly (some 0) = MvPolynomial.C 1 * MvPolynomial.X (some 0) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 0]) (-12) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, 1]) (-72) := by
    rw [← mvPoly_C_X_none_X_two, ← mvPoly_C_X_none_X_two]; dsimp [p1112CandPoly]
    simp only [pow_zero, pow_one, map_neg, map_ofNat]; ring
  have h1 : p1112CandPoly (some 1) = MvPolynomial.C 1 * MvPolynomial.X (some 1) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 1]) (-52) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, 2]) 656 := by
    rw [← mvPoly_C_X_none_X_two, ← mvPoly_C_X_none_X_two]; dsimp [p1112CandPoly]
    simp only [pow_one, map_neg, map_ofNat]; ring
  have h2 : p1112CandPoly (some 2) = MvPolynomial.C 1 * MvPolynomial.X (some 2) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 2]) (-52) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, 3]) (1376 / 3) := by
    rw [← mvPoly_C_X_none_X_two, ← mvPoly_C_X_none_X_two]; dsimp [p1112CandPoly]
    rw [show MvPolynomial.C (1376 / 3 : ℂ) = 5504 * MvPolynomial.C (1 / 12 : ℂ) by
      rw [← map_ofNat MvPolynomial.C 5504, ← map_mul]; congr 1; norm_num]
    simp only [pow_one, map_neg, map_ofNat]; ring
  rcases p1112TriPoly_eval 0 1 (-12) (-72) 0 1 with ⟨_, he01, he02⟩
  rcases p1112TriPoly_eval 1 1 (-52) 656 1 2 with ⟨_, he11, he12⟩
  rcases p1112TriPoly_eval 2 1 (-52) (1376 / 3) 2 3 with ⟨_, he21, he22⟩
  dsimp only [I]
  exact ⟨by rw [hz0, p1112_inv_eq_cand _ (by rw [mirrorExponent_none]; decide), h0, he01],
    by rw [p1112_inv_eq_cand _ (by rw [mirrorExponent_none]), h0, he02],
    by rw [p1112_inv_eq_cand _ (by rw [mirrorExponent_none]; decide), h1, he11],
    by rw [p1112_inv_eq_cand _ (by rw [mirrorExponent_none]), h1, he12],
    by rw [p1112_inv_eq_cand _ (by rw [mirrorExponent_none]; decide), h2, he21],
    by rw [p1112_inv_eq_cand _ (by rw [mirrorExponent_none]), h2, he22]⟩

/-- A-model genus-$1$ generating series $F_1^A = -\frac{t^1}{12} + 2 Q^2 (t^2)^2 + \cdots$ and
genus-$1$ Gromov–Witten invariants $\langle \mathcal{O}_{h^2} \rangle_{1, 1} = 0$ and
$\langle (\mathcal{O}_{h^2})^2 \rangle_{1, 2} = 4$ on $P(1, 1, 1, 2 \mid 4)$ (Section 5.1,
lines 422–428). -/
theorem p1112_4_ellipticASeries_and_gw_up_to_d2 :
    let hmN : 1 + 2 ≤ 4 := by decide
    MvPowerSeries.coeff (Finsupp.single (some 1) 1)
        (mirrorEllipticASeries weightsP1112 ![4] hmN) = -1 / 12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1])
        (mirrorEllipticASeries weightsP1112 ![4] hmN) = 0 ∧
      mirrorGWOne weightsP1112 ![4] hmN 1 ![0, 0, 1] = 0 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2])
        (mirrorEllipticASeries weightsP1112 ![4] hmN) = 2 ∧
      mirrorGWOne weightsP1112 ![4] hmN 2 ![0, 0, 2] = 4 := by
  intro hmN
  rcases p1112_4_ellipticBSeries_up_to_d2 with ⟨hg10, _, _, hB1, hB2⟩
  obtain ⟨R, hR⟩ := p1112_cand_dvd
  have hPB_form : p1112EllipticBPoly =
      MvPolynomial.C (-1 / 12) * MvPolynomial.X (some 1) +
        MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 1]) (-13 / 3) +
        MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, 2]) (-394) := by
    rw [← mvPoly_C_X_none_X_two, ← mvPoly_C_X_none_X_two]; dsimp [p1112EllipticBPoly]
    rw [show MvPolynomial.C (-1 / 12 : ℂ) = -MvPolynomial.C (1 / 12 : ℂ) by
          rw [← map_neg]; congr 1; norm_num,
      show MvPolynomial.C (-13 / 3 : ℂ) = -52 * MvPolynomial.C (1 / 12 : ℂ) by
        rw [show (-52 : MvPolynomial (MirrorVar 4 1) ℂ) = MvPolynomial.C (-52) by
          rw [map_neg, map_ofNat], ← map_mul]; congr 1; norm_num]
    simp only [pow_one, map_neg, map_ofNat]; ring
  have hB_van : ∀ (d r : ℕ), 1 ≤ d → d ≠ r →
      MvPowerSeries.coeff (mirrorExponent (N := 4) (m := 1) d ![0, 0, r])
        (ellipticBSeries weightsP1112 ![4] hmN) = 0 := fun d r hd hne ↦ by
    rw [coeff_ellipticBSeries, mirrorExponent_none, ite_eq_right (by omega), mirrorExponent_some,
      mirrorExponent_some, ite_eq_left ⟨rfl, rfl⟩,
      ellipticVirtualConst_eq_zero_of_not_sel hd (by decide) ha_p1112 hk_four, zero_div]
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_p1112_4, Fin.sum_univ_three]
    simp only [stripZeroOne_apply, mirrorExponent_some]
    change (1 : ℤ) * (d : ℤ) ≠ 0 + 0 + (r : ℤ) * 1; omega
  have hPB_agree : ∀ e : MirrorVar 4 1 →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (ellipticBSeries weightsP1112 ![4] hmN) = p1112EllipticBPoly.coeff e :=
    fun e he ↦ by
      rw [hPB_form]
      exact p1112_series_eq_triPoly 1 (-1 / 12) (-13 / 3) (-394) 1 2
        (fun e₀ he0 ↦ by
          rw [coeff_ellipticBSeries, ite_eq_left he0, hg10,
            show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
          split_ifs <;> norm_num)
        (fun e₀ he_pos hn ↦ by
          rw [coeff_ellipticBSeries, ite_eq_right he_pos, ite_eq_right]
          rintro ⟨h0, h1⟩; exact hn fun q hq ↦ by
            fin_cases q <;> [exact h0; exact h1; simp at hq])
        hB1 (fun r hr ↦ hB_van 1 r le_rfl hr.symm) hB2
        (fun r hr ↦ hB_van 2 r (by decide) hr.symm) he
  let P_A : MvPolynomial (MirrorVar 4 1) ℂ :=
    -MvPolynomial.C (1 / 12) * MvPolynomial.X (some 1) +
      2 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ 2
  have haeval_dvd : ∃ R_B : MvPolynomial (MirrorVar 4 1) ℂ,
      MvPolynomial.aeval p1112CandPoly p1112EllipticBPoly - P_A =
        MvPolynomial.X none ^ 3 * R_B := by
    let Qv : MvPolynomial (MirrorVar 4 1) ℂ := MvPolynomial.X none
    let T2 : MvPolynomial (MirrorVar 4 1) ℂ := MvPolynomial.X (some 2)
    let v12 : MvPolynomial (MirrorVar 4 1) ℂ := MvPolynomial.C (1 / 12)
    let B : MvPolynomial (MirrorVar 4 1) ℂ := -52 * T2 ^ 2 + 5504 * v12 * Qv * T2 ^ 3
    have hv12 : (12 : MvPolynomial (MirrorVar 4 1) ℂ) * v12 = 1 := by
      dsimp [v12]; rw [← map_ofNat MvPolynomial.C 12, ← map_mul]
      rw [show (12 : ℂ) * (1 / 12) = 1 by norm_num, map_one]
    refine ⟨-v12 * (52 * 5504 * v12 * T2 ^ 3 - 2704 * T2 * B) -
      394 * (1 - 52 * Qv * T2) ^ 2 * B * (2 * T2 + Qv * B) -
      394 * (-104 * T2 + 2704 * Qv * T2 ^ 2) * T2 ^ 2, ?_⟩
    dsimp [p1112EllipticBPoly, P_A]
    simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C]
    rw [show (algebraMap ℂ (MvPolynomial (MirrorVar 4 1) ℂ)) (1 / 12) = v12 from rfl]
    dsimp [p1112CandPoly, Qv, T2, v12, B]
    linear_combination 396 * Qv ^ 2 * T2 ^ 2 * hv12
  obtain ⟨R_B, hR_B⟩ := haeval_dvd
  have hA_eq : ∀ e : MirrorVar 4 1 →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (mirrorEllipticASeries weightsP1112 ![4] hmN) = P_A.coeff e := by
    intro e he
    rw [mirrorEllipticASeries_def,
      subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_dvd weightsP1112 ![4] hmN ha_p1112 hk_four 2
        p1112FwdPoly p1112CandPoly (1 - 52 * MvPolynomial.X none * MvPolynomial.X (some 2)) R
        p1112EllipticBPoly rfl (fun p ↦ by fin_cases p <;> simp [p1112CandPoly]) p1112_fwd_agree hR
        hPB_agree he,
      ← sub_eq_zero, ← MvPolynomial.coeff_sub]
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow hR_B (by omega)
  have hPA_form : P_A = MvPolynomial.C (-1 / 12) * MvPolynomial.X (some 1) +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 1 ![0, 0, 1]) 0 +
      MvPolynomial.monomial (mirrorExponent (N := 4) (m := 1) 2 ![0, 0, 2]) 2 := by
    rw [MvPolynomial.monomial_zero, add_zero, ← mvPoly_C_X_none_X_two]; dsimp [P_A]
    rw [show MvPolynomial.C (-1 / 12 : ℂ) = -MvPolynomial.C (1 / 12 : ℂ) by
      rw [← map_neg]; congr 1; norm_num]
    simp only [map_ofNat]
  rcases p1112TriPoly_eval 1 (-1 / 12) 0 2 1 2 with ⟨heA0, heA1, heA2⟩
  have hc0 : MvPowerSeries.coeff (Finsupp.single (some 1) 1)
      (mirrorEllipticASeries weightsP1112 ![4] hmN) = -1 / 12 := by
    rw [hA_eq _ (by simp), hPA_form, heA0]
  have hc1 : MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1])
      (mirrorEllipticASeries weightsP1112 ![4] hmN) = 0 := by
    rw [hA_eq _ (by rw [mirrorExponent_none]; decide), hPA_form, heA1]
  have hc2 : MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2])
      (mirrorEllipticASeries weightsP1112 ![4] hmN) = 2 := by
    rw [hA_eq _ (by rw [mirrorExponent_none]), hPA_form, heA2]
  exact ⟨hc0, hc1, by rw [mirrorGWOne_def, hc1, mul_zero], hc2,
    by rw [mirrorGWOne_def, hc2]; simp [multiFactorial_def, Fin.prod_univ_three]; norm_num⟩

end FanoSurfaceP1112_4

/-! ### 4. Fano Threefolds $P(1, 1, 1, 1, 2 \mid 2)$ and $P(1, 1, 1, 1, 2 \mid 4)$ at Degree $1$ -/

section FanoThreefoldExamples

private lemma p11112_virtualConst_d1 {k₀ : ℕ} {E_red : ℂ → ℂ} (α β n₂ n₃ : ℕ) (hα : α ≤ 3)
    (hsel : 8 - (k₀ : ℤ) = (α : ℤ) + β + n₂ + 2 * n₃)
    (hdiv : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ), polyE k₀ z₀ 1 / polyQ weightsP11112 z₀ 1 = z₀ * E_red z₀) :
    genusZeroVirtualConst weightsP11112 ![k₀] α β 1 ![0, 0, n₂, n₃] =
      TauCeti.Contour.residue (fun z₀ ↦
        (E_red z₀ * (z₀ + 1) ^ n₂ * (z₀ ^ 2 + z₀ + 1) ^ n₃) / (4 * z₀ ^ (4 - α))) 0 := by
  have ha : ∀ i : Fin 5, 0 < weightsP11112 i :=
    fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide
  have hsel' : (firstChernCoeff weightsP11112 ![k₀] : ℤ) + ((5 : ℤ) - 1 - 2) =
      (α : ℤ) + β + ∑ p : Fin 4, (![0, 0, n₂, n₃] p : ℤ) * ((p.val : ℤ) - 1) := by
    rw [firstChernCoeff_def, Fin.sum_univ_five, Fin.sum_univ_one, Fin.sum_univ_four,
      weightsP11112_def]; dsimp; omega
  rw [genusZeroVirtualConst_one_hypersurface_of_div ha (by omega) hsel' hdiv]
  refine TauCeti.Contour.residue_congr_nhdsNE (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  dsimp only
  rw [show (∏ i : Fin 5, (weightsP11112 i : ℂ)) ^ 2 = 4 by
      simp [Fin.prod_univ_five, weightsP11112_def]; norm_num,
    Fin.prod_univ_four, show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
    (polyW_two_three z₀).1, (polyW_two_three z₀).2]; dsimp; ring

private lemma p11112_2_vc (α β n₂ n₃ : ℕ) (hα : α ≤ 3 := by decide)
    (hsel : 6 = α + β + n₂ + 2 * n₃ := by decide) :
    genusZeroVirtualConst weightsP11112 ![2] α β 1 ![0, 0, n₂, n₃] =
      TauCeti.Contour.residue (fun z₀ ↦
        (4 * (z₀ + 1) ^ n₂ * (z₀ ^ 2 + z₀ + 1) ^ n₃) / (4 * z₀ ^ (4 - α))) 0 :=
  p11112_virtualConst_d1 α β n₂ n₃ hα (by omega) <| by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -1))] with z₀ hz₀
    rw [polyQ_weightsP11112, polyE_two_div_add (fun h ↦ hz₀ (eq_neg_of_add_eq_zero_left h))]; ring

private lemma p11112_4_vc (α β n₂ n₃ : ℕ) (hα : α ≤ 3 := by decide)
    (hsel : 4 = α + β + n₂ + 2 * n₃ := by decide) :
    genusZeroVirtualConst weightsP11112 ![4] α β 1 ![0, 0, n₂, n₃] =
      TauCeti.Contour.residue (fun z₀ ↦
        (32 * (z₀ + 3) * (3 * z₀ + 1) * (z₀ + 1) ^ n₂ * (z₀ ^ 2 + z₀ + 1) ^ n₃) /
          (4 * z₀ ^ (4 - α))) 0 :=
  p11112_virtualConst_d1 α β n₂ n₃ hα (by omega) <| by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (by norm_num : (0 : ℂ) ≠ -1))] with z₀ hz₀
    rw [polyQ_weightsP11112, polyE_four_div_add (fun h ↦ hz₀ (eq_neg_of_add_eq_zero_left h))]; ring

/-- Degree-$1$ genus-$0$ virtual structure constants for $P(1, 1, 1, 1, 2 \mid 2)$ across all $12$
mirror-map monomials and the $3$ two-point Gromov–Witten classes. -/
theorem p11112_2_genusZeroVirtualConsts_d1 :
    genusZeroVirtualConst weightsP11112 ![2] 3 0 1 ![0, 0, 3, 0] = 1 ∧
      genusZeroVirtualConst weightsP11112 ![2] 3 0 1 ![0, 0, 1, 1] = 1 ∧
      genusZeroVirtualConst weightsP11112 ![2] 2 0 1 ![0, 0, 4, 0] = 4 ∧
      genusZeroVirtualConst weightsP11112 ![2] 2 0 1 ![0, 0, 2, 1] = 3 ∧
      genusZeroVirtualConst weightsP11112 ![2] 2 0 1 ![0, 0, 0, 2] = 2 ∧
      genusZeroVirtualConst weightsP11112 ![2] 1 0 1 ![0, 0, 5, 0] = 10 ∧
      genusZeroVirtualConst weightsP11112 ![2] 1 0 1 ![0, 0, 3, 1] = 7 ∧
      genusZeroVirtualConst weightsP11112 ![2] 1 0 1 ![0, 0, 1, 2] = 5 ∧
      genusZeroVirtualConst weightsP11112 ![2] 0 0 1 ![0, 0, 6, 0] = 20 ∧
      genusZeroVirtualConst weightsP11112 ![2] 0 0 1 ![0, 0, 4, 1] = 14 ∧
      genusZeroVirtualConst weightsP11112 ![2] 0 0 1 ![0, 0, 2, 2] = 10 ∧
      genusZeroVirtualConst weightsP11112 ![2] 0 0 1 ![0, 0, 0, 3] = 7 ∧
      genusZeroVirtualConst weightsP11112 ![2] 3 3 1 ![0, 0, 0, 0] = 1 ∧
      genusZeroVirtualConst weightsP11112 ![2] 2 2 1 ![0, 0, 2, 0] = 2 ∧
      genusZeroVirtualConst weightsP11112 ![2] 2 2 1 ![0, 0, 0, 1] = 1 :=
  ⟨(p11112_2_vc 3 0 3 0).trans (res_poly0 1 fun z ↦ z ^ 2 + 3 * z + 3),
   (p11112_2_vc 3 0 1 1).trans (res_poly0 1 fun z ↦ z ^ 2 + 2 * z + 2),
   (p11112_2_vc 2 0 4 0).trans (res_poly1 1 4 fun z ↦ z ^ 2 + 4 * z + 6),
   (p11112_2_vc 2 0 2 1).trans (res_poly1 1 3 fun z ↦ z ^ 2 + 3 * z + 4),
   (p11112_2_vc 2 0 0 2).trans (res_poly1 1 2 fun z ↦ z ^ 2 + 2 * z + 3),
   (p11112_2_vc 1 0 5 0).trans (res_poly2 1 5 10 fun z ↦ z ^ 2 + 5 * z + 10),
   (p11112_2_vc 1 0 3 1).trans (res_poly2 1 4 7 fun z ↦ z ^ 2 + 4 * z + 7),
   (p11112_2_vc 1 0 1 2).trans (res_poly2 1 3 5 fun z ↦ z ^ 2 + 3 * z + 5),
   (p11112_2_vc 0 0 6 0).trans (res_poly3 1 6 15 20 fun z ↦ z ^ 2 + 6 * z + 15),
   (p11112_2_vc 0 0 4 1).trans (res_poly3 1 5 11 14 fun z ↦ z ^ 2 + 5 * z + 11),
   (p11112_2_vc 0 0 2 2).trans (res_poly3 1 4 8 10 fun z ↦ z ^ 2 + 4 * z + 8),
   (p11112_2_vc 0 0 0 3).trans (res_poly3 1 3 6 7 fun z ↦ z ^ 2 + 3 * z + 6),
   (p11112_2_vc 3 3 0 0).trans (res_poly0 1 fun _ ↦ 0),
   (p11112_2_vc 2 2 2 0).trans (res_poly1 1 2 fun _ ↦ 1),
   (p11112_2_vc 2 2 0 1).trans (res_poly1 1 1 fun _ ↦ 1)⟩

/-- Complete degree-$1$ mirror map coefficients for $P(1, 1, 1, 1, 2 \mid 2)$ across $t^0, t^1,
t^2, t^3$ (Section 5.1, lines 431–448). -/
theorem p11112_2_mirrorMap_degree_one :
    let M := mirrorCoordSeries weightsP11112 ![2] (by decide)
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0]) (M 0) = 1 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1]) (M 0) = 1 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 0]) (M 1) = 1 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 1]) (M 1) = 3 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 2]) (M 1) = 1 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 5, 0]) (M 2) = 1 / 12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 1]) (M 2) = 7 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 2]) (M 2) = 5 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 6, 0]) (M 3) = 1 / 36 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 1]) (M 3) = 7 / 12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 2]) (M 3) = 5 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 3]) (M 3) = 7 / 6 := by
  intro M
  rcases p11112_2_genusZeroVirtualConsts_d1 with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _⟩
  have hmf : ∀ a b : ℕ, ((multiFactorial (![0, 0, a, b] : Fin 4 → ℕ) : ℕ) : ℂ) =
      (a.factorial : ℂ) * (b.factorial : ℂ) := fun a b ↦ by
    simp [multiFactorial_def, Fin.prod_univ_four]
  have hpr : ((∏ i : Fin 5, (weightsP11112 i : ℂ)) /
      ∏ l : Fin 1, ((![2] : Fin 1 → ℕ) l : ℂ)) = 1 := by
    simp [Fin.prod_univ_five, weightsP11112_def]
  have hp0 : 5 - 1 - 1 - (0 : Fin 4).val = 3 := rfl
  have hp1 : 5 - 1 - 1 - (1 : Fin 4).val = 2 := rfl
  have hp2 : 5 - 1 - 1 - (2 : Fin 4).val = 1 := rfl
  have hp3 : 5 - 1 - 1 - (3 : Fin 4).val = 0 := rfl
  dsimp only [M]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [coeff_mirrorCoordSeries_one_eq weightsP11112 ![2] (by decide) rfl rfl, hpr, hmf]
      first | rw [hp0] | rw [hp1] | rw [hp2] | rw [hp3]
      first | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8] |
        rw [h9] | rw [h10] | rw [h11] | rw [h12]
      norm_num [Nat.factorial]

/-- Complete degree-$1$ inverse mirror map coefficients for $P(1, 1, 1, 1, 2 \mid 2)$ across
$x^0, x^1, x^2, x^3$ (Section 5.1, lines 452–464). -/
theorem p11112_2_inverseMirrorMap_degree_one :
    let hmN : 1 + 2 ≤ 5 := by decide
    let I := mirrorInvSubstMap weightsP11112 ![2] hmN
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0]) (I (some 0)) = -1 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1]) (I (some 0)) = -1 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 0]) (I (some 1)) = -1 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 1]) (I (some 1)) = -3 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 2]) (I (some 1)) = -1 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 5, 0]) (I (some 2)) = -1 / 12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 1]) (I (some 2)) = -7 / 6 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 2]) (I (some 2)) = -5 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 6, 0]) (I (some 3)) = -1 / 36 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 1]) (I (some 3)) = -7 / 12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 2]) (I (some 3)) = -5 / 2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 3]) (I (some 3)) = -7 / 6 := by
  intro hmN I
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i :=
    fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  rcases p11112_2_mirrorMap_degree_one with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  dsimp only [I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [coeff_mirrorInvSubstMap_some_of_none_eq_one _ _ hmN ha hk _ (mirrorExponent_none 1 _)]
      first | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8] |
        rw [h9] | rw [h10] | rw [h11] | rw [h12]
      first | done | norm_num

/-- Degree-$1$ genus-$0$ and genus-$1$ Gromov–Witten invariants, elliptic virtual structure
constants, and Getzler's linear relation $\frac{2 d - 1}{12} N^0_{d, a, b} + N^1_{d, a, b} = 0$ at
$d = 1$ on $P(1, 1, 1, 1, 2 \mid 2)$ (Table 1, lines 492–494). -/
theorem p11112_2_gw_and_getzler_degree_one :
    let hmN : 1 + 2 ≤ 5 := by decide
    genusOneDegreeZeroConst weightsP11112 ![2] = -1 / 4 ∧
      mirrorGWZero weightsP11112 ![2] hmN 3 3 1 0 = 1 ∧
      mirrorGWZero weightsP11112 ![2] hmN 2 2 1 ![0, 0, 0, 1] = 1 ∧
      mirrorGWZero weightsP11112 ![2] hmN 2 2 1 ![0, 0, 2, 0] = 2 ∧
      ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, 0, 2] = -7 / 12 ∧
      ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, 2, 1] = -5 / 6 ∧
      ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, 4, 0] = -7 / 6 ∧
      mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 0, 2] = -1 / 12 ∧
      mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 2, 1] = -1 / 12 ∧
      mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 4, 0] = -1 / 6 ∧
      ((2 * 1 - 1 : ℂ) / 12) * mirrorGWZero weightsP11112 ![2] hmN 3 3 1 0 +
          mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 0, 2] = 0 ∧
      ((2 * 1 - 1 : ℂ) / 12) * mirrorGWZero weightsP11112 ![2] hmN 2 2 1 ![0, 0, 0, 1] +
          mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 2, 1] = 0 ∧
      ((2 * 1 - 1 : ℂ) / 12) * mirrorGWZero weightsP11112 ![2] hmN 2 2 1 ![0, 0, 2, 0] +
          mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 4, 0] = 0 := by
  intro hmN
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i :=
    fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  rcases p11112_2_genusZeroVirtualConsts_d1 with
    ⟨_, _, hw40, hw21, hw02, _, _, _, _, _, _, _, hg33, hg22_20, hg22_01⟩
  have hc3 : chernCoeff weightsP11112 ![2] 3 = 4 := by
    rw [chernCoeff_three, chernPowerDiff_apply, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [Fin.sum_univ_five, weightsP11112_def]; norm_num
  have hg10 : genusOneDegreeZeroConst weightsP11112 ![2] = -1 / 4 := by
    rw [genusOneDegreeZeroConst_def]
    change -((∏ l : Fin 1, _) / (24 * ∏ i : Fin 5, _)) * chernCoeff _ _ 2 = _
    rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [Fin.sum_univ_five, Fin.prod_univ_five, weightsP11112_def]; norm_num
  have hR : symmetricFactorR weightsP11112 ![2] 1 = -4 := by
    rw [symmetricFactorR_def]; simp [Fin.prod_univ_five, Fin.sum_univ_five, weightsP11112_def]
    norm_num
  have hel : ∀ (n₂ n₃ : ℕ), n₂ + 2 * n₃ = 4 →
      ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, n₂, n₃] =
        1 / 6 - ((2 : ℂ) ^ n₂ * (3 : ℂ) ^ n₃) / 12 := fun n₂ n₃ hn ↦ by
    have hsel : SatisfiesGWSelectionRule weightsP11112 ![2] 1 1 ![0, 0, n₂, n₃] := by
      rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def, Fin.sum_univ_five,
        Fin.sum_univ_one, Fin.sum_univ_four, weightsP11112_def]; dsimp; omega
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha (by decide) rfl hsel,
      resTypeIV_eq _ _ le_rfl ha hk, ite_eq_left hsel, hc3, hR]
    simp [Fin.prod_univ_five, Fin.prod_univ_four, weightsP11112_def]; ring
  have he02 : ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, 0, 2] = -7 / 12 := by
    rw [hel 0 2 rfl]; norm_num
  have he21 : ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, 2, 1] = -5 / 6 := by
    rw [hel 2 1 rfl]; norm_num
  have he40 : ellipticVirtualConst weightsP11112 ![2] 1 ![0, 0, 4, 0] = -7 / 6 := by
    rw [hel 4 0 rfl]; norm_num
  have hN0_02 : mirrorGWZero weightsP11112 ![2] hmN 3 3 1 0 = 1 := by
    rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha hk (by decide) rfl rfl]
    simpa [show (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] by ext i; fin_cases i <;> rfl] using hg33
  have hN0_21 : mirrorGWZero weightsP11112 ![2] hmN 2 2 1 ![0, 0, 0, 1] = 1 := by
    rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha hk (by decide) rfl rfl, hg22_01]
  have hN0_40 : mirrorGWZero weightsP11112 ![2] hmN 2 2 1 ![0, 0, 2, 0] = 2 := by
    rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha hk (by decide) rfl rfl, hg22_20]
  have hpr : ((∏ i : Fin 5, (weightsP11112 i : ℂ)) /
      ∏ l : Fin 1, ((![2] : Fin 1 → ℕ) l : ℂ)) = 1 := by
    simp [Fin.prod_univ_five, weightsP11112_def]
  have hN1_02 : mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 0, 2] = -1 / 12 := by
    rw [mirrorGWOne_one_eq _ _ hmN ha hk rfl rfl, he02, hg10, hpr, hw02]; norm_num
  have hN1_21 : mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 2, 1] = -1 / 12 := by
    rw [mirrorGWOne_one_eq _ _ hmN ha hk rfl rfl, he21, hg10, hpr, hw21]; norm_num
  have hN1_40 : mirrorGWOne weightsP11112 ![2] hmN 1 ![0, 0, 4, 0] = -1 / 6 := by
    rw [mirrorGWOne_one_eq _ _ hmN ha hk rfl rfl, he40, hg10, hpr, hw40]; norm_num
  exact ⟨hg10, hN0_02, hN0_21, hN0_40, he02, he21, he40, hN1_02, hN1_21, hN1_40,
    by rw [hN0_02, hN1_02]; norm_num, by rw [hN0_21, hN1_21]; norm_num,
    by rw [hN0_40, hN1_40]; norm_num⟩

/-- Degree-$1$ genus-$0$ virtual structure constants, mirror map coefficients, elliptic virtual
constants, and Gromov–Witten invariants on $P(1, 1, 1, 1, 2 \mid 4)$ (Section 5.1, lines 532–569,
Table 2). -/
theorem p11112_4_mirror_and_gw_degree_one :
    let hmN : 1 + 2 ≤ 5 := by decide
    let M := mirrorCoordSeries weightsP11112 ![4] (by decide)
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 0]) (M 0) = 12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 0]) (M 1) = 32 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 1]) (M 1) = 52 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0]) (M 2) = 28 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1]) (M 2) = 116 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 0]) (M 3) = 14 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 1]) (M 3) = 116 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 2]) (M 3) = 84 ∧
      genusOneDegreeZeroConst weightsP11112 ![4] = -1 / 2 ∧
      mirrorGWZero weightsP11112 ![4] hmN 3 1 1 0 = 24 ∧
      mirrorGWZero weightsP11112 ![4] hmN 2 2 1 0 = 80 ∧
      ellipticVirtualConst weightsP11112 ![4] 1 ![0, 0, 0, 1] = -26 ∧
      ellipticVirtualConst weightsP11112 ![4] 1 ![0, 0, 2, 0] = -32 ∧
      mirrorGWOne weightsP11112 ![4] hmN 1 ![0, 0, 0, 1] = 0 ∧
      mirrorGWOne weightsP11112 ![4] hmN 1 ![0, 0, 2, 0] = 0 := by
  intro hmN M
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i :=
    fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![4] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  have hv1 := (p11112_4_vc 3 0 1 0).trans (res_poly0 24 fun z ↦ 24 * z ^ 2 + 104 * z + 104)
  have hv2 := (p11112_4_vc 2 0 2 0).trans (res_poly1 24 128 fun z ↦ 24 * z ^ 2 + 128 * z + 208)
  have hv3 := (p11112_4_vc 2 0 0 1).trans (res_poly1 24 104 fun z ↦ 24 * z ^ 2 + 104 * z + 128)
  have hv4 := (p11112_4_vc 1 0 3 0).trans (res_poly2 24 152 336 fun z ↦ 24 * z ^ 2 + 152 * z + 336)
  have hv5 := (p11112_4_vc 1 0 1 1).trans (res_poly2 24 128 232 fun z ↦ 24 * z ^ 2 + 128 * z + 232)
  have hv6 := (p11112_4_vc 0 0 4 0).trans
    (res_poly3 24 176 488 672 fun z ↦ 24 * z ^ 2 + 176 * z + 488)
  have hv7 := (p11112_4_vc 0 0 2 1).trans
    (res_poly3 24 152 360 464 fun z ↦ 24 * z ^ 2 + 152 * z + 360)
  have hv8 := (p11112_4_vc 0 0 0 2).trans
    (res_poly3 24 128 256 336 fun z ↦ 24 * z ^ 2 + 128 * z + 256)
  have hg31 := (p11112_4_vc 3 1 0 0).trans (res_poly0 24 fun z ↦ 24 * z + 80)
  have hg22 := (p11112_4_vc 2 2 0 0).trans (res_poly1 24 80 fun _ ↦ 24)
  have hmf : ∀ a b : ℕ, ((multiFactorial (![0, 0, a, b] : Fin 4 → ℕ) : ℕ) : ℂ) =
      (a.factorial : ℂ) * (b.factorial : ℂ) := fun a b ↦ by
    simp [multiFactorial_def, Fin.prod_univ_four]
  have hpr : ((∏ i : Fin 5, (weightsP11112 i : ℂ)) /
      ∏ l : Fin 1, ((![4] : Fin 1 → ℕ) l : ℂ)) = 1 / 2 := by
    simp [Fin.prod_univ_five, weightsP11112_def]; norm_num
  have hg10 : genusOneDegreeZeroConst weightsP11112 ![4] = -1 / 2 := by
    rw [genusOneDegreeZeroConst_def]
    change -((∏ l : Fin 1, _) / (24 * ∏ i : Fin 5, _)) * chernCoeff _ _ 2 = _
    rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [Fin.sum_univ_five, Fin.prod_univ_five, weightsP11112_def]; norm_num
  have hc3 : chernCoeff weightsP11112 ![4] 3 = -8 := by
    rw [chernCoeff_three, chernPowerDiff_apply, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [Fin.sum_univ_five, weightsP11112_def]; norm_num
  have hR : symmetricFactorR weightsP11112 ![4] 1 = -9 / 2 := by
    rw [symmetricFactorR_def]; simp [Fin.prod_univ_five, Fin.sum_univ_five, weightsP11112_def]
    norm_num
  have hel01 : ellipticVirtualConst weightsP11112 ![4] 1 ![0, 0, 0, 1] = -26 := by
    have hsel : SatisfiesGWSelectionRule weightsP11112 ![4] 1 1 ![0, 0, 0, 1] := by
      rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def, Fin.sum_univ_five,
        Fin.sum_univ_one, Fin.sum_univ_four, weightsP11112_def]; decide
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha (by decide) rfl hsel,
      resTypeIV_eq _ _ le_rfl ha hk, ite_eq_left hsel, hc3, hR]
    simp [Fin.prod_univ_five, Fin.prod_univ_four, weightsP11112_def, Nat.factorial]; norm_num
  have hel20 : ellipticVirtualConst weightsP11112 ![4] 1 ![0, 0, 2, 0] = -32 := by
    have hsel : SatisfiesGWSelectionRule weightsP11112 ![4] 1 1 ![0, 0, 2, 0] := by
      rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def, Fin.sum_univ_five,
        Fin.sum_univ_one, Fin.sum_univ_four, weightsP11112_def]; decide
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha (by decide) rfl hsel,
      resTypeIV_eq _ _ le_rfl ha hk, ite_eq_left hsel, hc3, hR]
    simp [Fin.prod_univ_five, Fin.prod_univ_four, weightsP11112_def, Nat.factorial]; norm_num
  have hz0 : (0 : Fin 4 → ℕ) = ![0, 0, 0, 0] := by ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg10, ?_, ?_, hel01, hel20, ?_, ?_⟩
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]; dsimp; rw [hv1]
    norm_num
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]; dsimp; rw [hv2]
    norm_num [Nat.factorial]
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]; dsimp; rw [hv3]
    norm_num
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]; dsimp; rw [hv4]
    norm_num [Nat.factorial]
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]; dsimp; rw [hv5]
    norm_num
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]
    rw [show 5 - 1 - 1 - (3 : Fin 4).val = 0 from rfl, hv6]; norm_num [Nat.factorial]
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]
    rw [show 5 - 1 - 1 - (3 : Fin 4).val = 0 from rfl, hv7]; norm_num [Nat.factorial]
  · dsimp [M]; rw [coeff_mirrorCoordSeries_one_eq _ _ hmN rfl rfl, hpr, hmf]
    rw [show 5 - 1 - 1 - (3 : Fin 4).val = 0 from rfl, hv8]; norm_num [Nat.factorial]
  · rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha hk (by decide) rfl rfl, hz0, hg31]
  · rw [mirrorGWZero_one_eq_of_gt _ _ hmN ha hk (by decide) rfl rfl, hz0, hg22]
  · rw [mirrorGWOne_one_eq _ _ hmN ha hk rfl rfl, hel01, hg10, hpr, hv3]; norm_num
  · rw [mirrorGWOne_one_eq _ _ hmN ha hk rfl rfl, hel20, hg10, hpr, hv2]; norm_num

/-- Degree-$1$ inverse mirror map coefficients across $x^0, x^1, x^2, x^3$ and the Table 2 linear
combinations $\frac{d - 1}{12} N^0_{d, a, b} + N^1_{d, a, b} = 0$ at $d = 1$ on
$P(1, 1, 1, 1, 2 \mid 4)$ (Section 5.1, lines 540–569). -/
theorem p11112_4_inverseMirrorMap_and_rel_degree_one :
    let hmN : 1 + 2 ≤ 5 := by decide
    let I := mirrorInvSubstMap weightsP11112 ![4] hmN
    MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 0]) (I (some 0)) = -12 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 0]) (I (some 1)) = -32 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 1]) (I (some 1)) = -52 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0]) (I (some 2)) = -28 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1]) (I (some 2)) = -116 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 4, 0]) (I (some 3)) = -14 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 1]) (I (some 3)) = -116 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 2]) (I (some 3)) = -84 ∧
      (((1 - 1 : ℂ) / 12) * mirrorGWZero weightsP11112 ![4] hmN 3 1 1 0 +
          mirrorGWOne weightsP11112 ![4] hmN 1 ![0, 0, 0, 1] = 0) ∧
      (((1 - 1 : ℂ) / 12) * mirrorGWZero weightsP11112 ![4] hmN 2 2 1 0 +
          mirrorGWOne weightsP11112 ![4] hmN 1 ![0, 0, 2, 0] = 0) := by
  intro hmN I
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i :=
    fun i ↦ by rw [weightsP11112_def]; fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![4] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  rcases p11112_4_mirror_and_gw_degree_one with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, hN0_01, hN0_20, _, _, hN1_01, hN1_20⟩
  dsimp only [I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hN0_01, hN1_01]; norm_num, by rw [hN0_20, hN1_20]; norm_num⟩ <;>
    · rw [coeff_mirrorInvSubstMap_some_of_none_eq_one _ _ hmN ha hk _ (mirrorExponent_none 1 _)]
      first | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8]

end FanoThreefoldExamples

end

end Papers.arxiv_2504_14273
