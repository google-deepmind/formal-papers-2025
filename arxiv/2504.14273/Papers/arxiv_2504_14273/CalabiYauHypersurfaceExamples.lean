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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Calabi–Yau Hypersurface Threefold Examples (Section 5.2)

Explicit genus-$0$ and genus-$1$ virtual structure constants, mirror maps $t(x; q)$ and inverse
mirror maps $x(t; Q)$, generating series $F_1^B$ and $F_1^A$, Gopakumar–Vafa rational curve counts
$n_d$, and Bershadsky–Cecotti–Ooguri–Vafa elliptic curve counts $m_d$ up to degree $2$ for the
three weighted Calabi–Yau hypersurface threefolds $P(1, 1, 1, 1, 2 \mid 6)$,
$P(1, 1, 1, 1, 4 \mid 8)$, and $P(1, 1, 1, 2, 5 \mid 10)$, proved under standard Lean axioms.

## Main declarations

- **Sextic $P(1, 1, 1, 1, 2 \mid 6)$**: `cyP11112_6_virtualConsts_degree_two` (individual genus-$0$
  and Type (i)–(iv) elliptic graph residues at $d = 2$) and `cyP11112_6_up_to_degree_two`
  ($t = x + 2772 q + 9545850 q^2 + \cdots$, $x = t - 2772 Q - 1861866 Q^2 + \cdots$,
  $F_1^B = -\frac{7}{4} x - 4194 q - 14373450 q^2 + \cdots$,
  $F_1^A = -\frac{7}{4} t + 657 Q + \frac{1021167}{2} Q^2 + \cdots$, $n_1 = 7884$, $n_2 = 6028452$,
  $m_1 = 0$, $m_2 = 7884$).
- **Octic $P(1, 1, 1, 1, 4 \mid 8)$**: `cyP11114_8_degree_one` and `cyP11114_8_up_to_degree_two`
  ($t = x + 15808 q + 303422880 q^2 + \cdots$, $x = t - 15808 Q - 53530016 Q^2 + \cdots$,
  $F_1^B = -\frac{11}{6} x - \frac{79568}{3} q - \frac{1519889680}{3} q^2 + \cdots$,
  $F_1^A = -\frac{11}{6} t + \frac{7376}{3} Q + 10778784 Q^2 + \cdots$, $n_1 = 29504$,
  $n_2 = 128834912$, $m_1 = 0$, $m_2 = 41312$).
- **Decic $P(1, 1, 1, 2, 5 \mid 10)$**: `cyP11125_10_degree_one` and `cyP11125_10_up_to_degree_two`
  ($t = x + 179520 q + 41513527200 q^2 + \cdots$, $x = t - 179520 Q - 9286096800 Q^2 + \cdots$,
  $F_1^B = -\frac{17}{12} x - \frac{704320}{3} q - \frac{162228419200}{3} q^2 + \cdots$,
  $F_1^A = -\frac{17}{12} t + \frac{58640}{3} Q + \frac{3677018600}{3} Q^2 + \cdots$,
  $n_1 = 231200$, $n_2 = 12215785600$, $m_1 = 280$, $m_2 = 207680680$).
- **Series coefficient bridge**: `cy3_elliptic_series_coeffs` relating `ellipticBSeries` and
  `mirrorEllipticASeries` monomial coefficients directly to `ellipticVirtualConst` and
  `mirrorGWOne`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):
- Section 5.2, Proposition 5.1 (lines 594–597): proved in `EllipticVirtualStructureProperties`
  (`resTypeIII_eq_zero_of_isCalabiYau`, `ellipticVirtualConst_of_isCalabiYau`).
- Section 5.2, lines 598–634: quasi-smooth models `cyP11112_6`, `cyP11114_8`, `cyP11125_10`
  (in `WeightedCompleteIntersection`) and mirror/elliptic series expansions (`cyP11112_6_*`,
  `cyP11114_8_*`, `cyP11125_10_*`).
- Section 5.2, Equations (5.4)–(5.5) and Tables 3–4 (lines 635–682): rational and elliptic curve
  extraction (`mul_mirrorGWZero_one_one_eq_sum_divisors` in `GenusZeroMirrorMap`,
  `bcov_powerSeries_log_identity` in `EllipticMirrorBCOV`, and `n_1, n_2, m_1, m_2` evaluations
  below).

## Formalization Notes

None in Section 5.2.
-/

public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Exact Polynomial Quotients $e_k(x, y) / q_a(x, y)$ for Weighted CY3 Ambients -/

private lemma weightsP11112_vals :
    weightsP11112 0 = 1 ∧ weightsP11112 1 = 1 ∧ weightsP11112 2 = 1 ∧
      weightsP11112 3 = 1 ∧ weightsP11112 4 = 2 := by decide

private lemma weightsP11114_vals :
    weightsP11114 0 = 1 ∧ weightsP11114 1 = 1 ∧ weightsP11114 2 = 1 ∧
      weightsP11114 3 = 1 ∧ weightsP11114 4 = 4 := by decide

private lemma weightsP11125_vals :
    weightsP11125 0 = 1 ∧ weightsP11125 1 = 1 ∧ weightsP11125 2 = 1 ∧
      weightsP11125 3 = 2 ∧ weightsP11125 4 = 5 := by decide

private lemma polyQ_weightsP11112 (x y : ℂ) : polyQ weightsP11112 x y = x + y := by
  have hv := weightsP11112_vals
  rw [polyQ_def, Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
    show Finset.Ico 1 1 = ∅ from rfl, show Finset.Ico 1 2 = {1} from rfl,
    Finset.prod_empty, Finset.prod_singleton]
  norm_num

private lemma polyQ_weightsP11114 (x y : ℂ) :
    polyQ weightsP11114 x y = (x + 3 * y) * (2 * x + 2 * y) * (3 * x + y) := by
  have hv := weightsP11114_vals
  rw [polyQ_def, Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
    show Finset.Ico 1 1 = ∅ from rfl, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.prod_empty, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  norm_num; ring

private lemma polyQ_weightsP11125 (x y : ℂ) :
    polyQ weightsP11125 x y =
      (x + y) * (x + 4 * y) * (2 * x + 3 * y) * (3 * x + 2 * y) * (4 * x + y) := by
  have hv := weightsP11125_vals
  rw [polyQ_def, Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
    show Finset.Ico 1 1 = ∅ from rfl, show Finset.Ico 1 2 = {1} from rfl,
    show Finset.Ico 1 5 = {1, 2, 3, 4} by decide, Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num; ring

/-- Symmetric homogeneous quartic $A_0 (x^4 + y^4) + A_1 (x^3 y + x y^3) + A_2 x^2 y^2$ appearing
in $e_{k_0}(x, y) / (x y \, q_a(x, y))$ for weighted Calabi–Yau hypersurface threefolds. -/
private def cyQuartic (A₀ A₁ A₂ x y : ℂ) : ℂ :=
  A₀ * (x ^ 4 + y ^ 4) + A₁ * (x ^ 3 * y + x * y ^ 3) + A₂ * x ^ 2 * y ^ 2

private lemma polyE_six_div_polyQ_P11112 {x y : ℂ} (hq : polyQ weightsP11112 x y ≠ 0) :
    polyE 6 x y / polyQ weightsP11112 x y = x * y * cyQuartic 4320 33264 64800 x y := by
  rw [show polyE 6 x y = (x * y * cyQuartic 4320 33264 64800 x y) * polyQ weightsP11112 x y by
    rw [polyQ_weightsP11112, polyE_def]; simp only [Finset.prod_range_succ]; unfold cyQuartic; ring,
    mul_div_cancel_right₀ _ hq]

private lemma polyE_eight_div_polyQ_P11114 {x y : ℂ} (hq : polyQ weightsP11114 x y ≠ 0) :
    polyE 8 x y / polyQ weightsP11114 x y = x * y * cyQuartic 53760 505856 977920 x y := by
  rw [show polyE 8 x y = (x * y * cyQuartic 53760 505856 977920 x y) * polyQ weightsP11114 x y by
    rw [polyQ_weightsP11114, polyE_def]; simp only [Finset.prod_range_succ]; unfold cyQuartic; ring,
    mul_div_cancel_right₀ _ hq]

private lemma polyE_ten_div_polyQ_P11125 {x y : ℂ} (hq : polyQ weightsP11125 x y ≠ 0) :
    polyE 10 x y / polyQ weightsP11125 x y = x * y * cyQuartic 1512000 17952000 41072000 x y := by
  rw [show polyE 10 x y =
      (x * y * cyQuartic 1512000 17952000 41072000 x y) * polyQ weightsP11125 x y by
    rw [polyQ_weightsP11125, polyE_def]; simp only [Finset.prod_range_succ]; unfold cyQuartic; ring,
    mul_div_cancel_right₀ _ hq]

/-! ### 2. Parametric Degree-1 and Degree-2 Residue Engine for Calabi–Yau Hypersurface Threefolds -/

private lemma analyticAt_polyQ_right {N : ℕ} (a : Fin N → ℕ) (x p : ℂ) :
    AnalyticAt ℂ (fun y ↦ polyQ a x y) p := by
  have hfn : (fun y ↦ polyQ a x y) = fun y ↦ ∏ i : Fin N, ∏ j ∈ Finset.Ico 1 (a i),
      ((j : ℂ) * x + ((a i - j : ℕ) : ℂ) * y) := funext fun y ↦ polyQ_def a x y
  rw [hfn]
  exact Finset.analyticAt_fun_prod _ fun _ _ ↦ Finset.analyticAt_fun_prod _ fun _ _ ↦ by fun_prop

private lemma cy3_degree_one_virtualConsts {a : Fin 5 → ℕ} {k₀ : ℕ} {A₀ A₁ A₂ : ℂ}
    (hcy : IsCalabiYauWCI a ![k₀]) (ha : ∀ i, 1 ≤ a i) (hq01 : polyQ a 0 1 ≠ 0)
    (hdiv : ∀ x y : ℂ, polyQ a x y ≠ 0 →
      polyE k₀ x y / polyQ a x y = x * y * cyQuartic A₀ A₁ A₂ x y) :
    let pa : ℂ := ∏ i : Fin 5, (a i : ℂ)
    genusZeroVirtualConst a ![k₀] 2 0 1 0 = A₁ / pa ^ 2 ∧
      genusZeroVirtualConst a ![k₀] 1 1 1 0 = A₂ / pa ^ 2 := by
  intro pa
  have ha0 : ∀ i, 0 < a i := fun i ↦ ha i
  have hdiv0 : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
      polyE ((![k₀] : Fin 1 → ℕ) 0) z₀ 1 / polyQ a z₀ 1 =
        z₀ * cyQuartic A₀ A₁ A₂ z₀ 1 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((analyticAt_polyQ_left a 1 0).continuousAt.eventually_ne hq01)] with z₀ hz₀
    change polyE k₀ z₀ 1 / polyQ a z₀ 1 = _
    rw [hdiv z₀ 1 hz₀]; ring
  have hvc : ∀ α β : ℕ, α + β = 2 →
      genusZeroVirtualConst a ![k₀] α β 1 0 =
        TauCeti.Contour.residue (fun z₀ ↦ cyQuartic A₀ A₁ A₂ z₀ 1 / (pa ^ 2 * z₀ ^ (4 - α))) 0 := by
    intro α β _
    have hsel : (firstChernCoeff a ![k₀] : ℤ) + ((5 : ℤ) - 1 - 2) =
        (α : ℤ) + β + ∑ p : Fin 4, ((0 : Fin 4 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) := by
      rw [(firstChernCoeff_eq_zero_iff a ![k₀]).mpr hcy]; simp; omega
    rw [genusZeroVirtualConst_one_hypersurface_of_div ha0 (by omega) hsel hdiv0]
    refine TauCeti.Contour.residue_congr_nhdsNE (Filter.Eventually.of_forall fun z₀ ↦ ?_)
    dsimp only [pa]; simp
  have hpa : pa ^ 2 ≠ 0 := pow_ne_zero 2
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (ha0 i).ne')
  refine ⟨?_, ?_⟩
  · rw [hvc 2 0 rfl]
    exact res_poly1 (A₀ / pa ^ 2) (A₁ / pa ^ 2)
      (fun z ↦ (A₂ + A₁ * z + A₀ * z ^ 2) / pa ^ 2) (by fun_prop)
      (fun z ↦ by unfold cyQuartic; field_simp [hpa]; ring)
  · rw [hvc 1 1 rfl]
    exact res_poly2 (A₀ / pa ^ 2) (A₁ / pa ^ 2) (A₂ / pa ^ 2)
      (fun z ↦ (A₁ + A₀ * z) / pa ^ 2) (by fun_prop)
      (fun z ↦ by unfold cyQuartic; field_simp [hpa]; ring)

private lemma cy3_genusZero_degree_two {a : Fin 5 → ℕ} {k₀ : ℕ} {A₀ A₁ A₂ : ℂ}
    (hcy : IsCalabiYauWCI a ![k₀]) (ha : ∀ i, 1 ≤ a i) (hk0 : 1 ≤ k₀)
    (hq0z : ∀ z : ℂ, z ≠ 0 → polyQ a 0 z ≠ 0) (hq_half : polyQ a (1 / 2) 1 ≠ 0)
    (hdiv : ∀ x y : ℂ, polyQ a x y ≠ 0 →
      polyE k₀ x y / polyQ a x y = x * y * cyQuartic A₀ A₁ A₂ x y) :
    let pa : ℂ := ∏ i : Fin 5, (a i : ℂ)
    genusZeroVirtualConst a ![k₀] 2 0 2 0 =
      (A₀ ^ 2 / 8 + A₀ * A₁ / 2 + A₀ * A₂ / 4 + 5 * A₁ ^ 2 / 8 + A₁ * A₂ / 4) /
        (pa ^ 3 * (k₀ : ℂ)) ∧
    genusZeroVirtualConst a ![k₀] 1 1 2 0 =
      (3 * A₀ ^ 2 / 16 + 3 * A₀ * A₁ / 8 + A₀ * A₂ / 4 + A₁ ^ 2 / 4 + A₁ * A₂ / 2 +
          A₂ ^ 2 / 2) /
        (pa ^ 3 * (k₀ : ℂ)) := by
  intro pa
  have ha0 : ∀ i, 0 < a i := fun i ↦ ha i
  have hD : pa ^ 3 * (k₀ : ℂ) ≠ 0 := mul_ne_zero
    (pow_ne_zero 3 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (ha0 i).ne'))
    (Nat.cast_ne_zero.mpr (by omega))
  have hsel : ∀ α β : ℕ, α + β = 2 →
      firstChernCoeff a ![k₀] * 2 + ((5 : ℤ) - 1 - 2) =
        (α : ℤ) + (β : ℤ) + ∑ p : Fin 4, ((0 : Fin 4 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) := by
    intro α β _; rw [(firstChernCoeff_eq_zero_iff a ![k₀]).mpr hcy]; simp; omega
  let H₁ : ℂ → ℂ := fun z ↦ cyQuartic A₀ A₁ A₂ z 1
  let D : ℂ := pa ^ 3 * (k₀ : ℂ)
  have hinner : ∀ (α β : ℕ), α ≤ 2 → ∀ (z₁ : ℂ), z₁ ≠ 0 → polyQ a z₁ 1 ≠ 0 → z₁ ≠ 1 / 2 →
      ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
        genusZeroIntegrand a ![k₀] α β 2 (by decide) 0 z₀ ![z₁, 1] =
          ((H₁ z₁ / (D * z₁ ^ 4)) * (A₀ * z₁ ^ 4) +
            ((H₁ z₁ / (D * z₁ ^ 4)) * (A₁ * z₁ ^ 3)) * z₀ +
            ((H₁ z₁ / (D * z₁ ^ 4)) * (A₂ * z₁ ^ 2)) * z₀ ^ 2 +
            z₀ ^ 3 * ((H₁ z₁ / (D * z₁ ^ 4)) * (A₁ * z₁ + A₀ * z₀))) /
            (z₀ ^ (4 - α) * ((2 * z₁ - 1) - z₀)) := by
    intro α β hα z₁ hz10 hqz1 _
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((analyticAt_polyQ_left a z₁ 0).continuousAt.eventually_ne (hq0z z₁ hz10))] with z₀ hz0 hqz0
    have hz0' : z₀ ≠ 0 := hz0
    rw [seqChainResidue_two_genusZeroIntegrand_apply, Fin.prod_univ_one, Fin.prod_univ_one,
      Fin.prod_univ_one, show (![k₀] : Fin 1 → ℕ) 0 = k₀ from rfl, hdiv z₀ z₁ hqz0,
      hdiv z₁ 1 hqz1,
      show (∏ p : Fin 4, (polyW p.val z₀ z₁ + polyW p.val z₁ 1) ^ ((0 : Fin 4 → ℕ) p)) = 1 by simp]
    have hpow : z₀ ^ 5 = z₀ ^ (α + 1) * z₀ ^ (4 - α) := by
      rw [← pow_add, show α + 1 + (4 - α) = 5 by omega]
    dsimp only [H₁, D, pa]; unfold cyQuartic
    rw [hpow, pow_succ]
    field_simp [hz0', hz10, hD]; ring
  have hflt : ∀ p : ℂ, (p = 0 ∨ p = 1 / 2) →
      ∀ᶠ z₁ in 𝓝[≠] p, z₁ ≠ 0 ∧ polyQ a z₁ 1 ≠ 0 ∧ z₁ ≠ 1 / 2 := by
    intro p hp
    rcases hp with rfl | rfl
    · filter_upwards [eventually_nhdsNE_ne₂ 0 (1 / 2) 1 (by norm_num) (by norm_num),
        eventually_nhdsWithin_of_eventually_nhds
          ((analyticAt_polyQ_left a 1 0).continuousAt.eventually_ne (hq0z 1 one_ne_zero))]
        with z hz hq
      exact ⟨hz.1, hq, hz.2.1⟩
    · filter_upwards [eventually_nhdsNE_ne₂ (1 / 2) 0 1 (by norm_num) (by norm_num),
        eventually_nhdsWithin_of_eventually_nhds
          ((analyticAt_polyQ_left a 1 (1 / 2)).continuousAt.eventually_ne hq_half)]
        with z hz hq
      exact ⟨hz.2.1, hq, hz.1⟩
  have hr20 : ∀ p : ℂ, (p = 0 ∨ p = 1 / 2) → ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        genusZeroIntegrand a ![k₀] 2 0 2 (by decide) 0 z₀ ![z₁, 1]) 0 =
        (H₁ z₁ * (-A₁ + (A₀ + 2 * A₁) * z₁)) / (D * z₁ * (2 * z₁ - 1) ^ 2) := by
    intro p hp
    filter_upwards [hflt p hp] with z₁ ⟨hz10, hqz1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    rw [residue_div_pow_mul_const_sub_two
      (H := fun z₀ ↦ (H₁ z₁ / (D * z₁ ^ 4)) * (A₂ * z₁ ^ 2 + z₀ * (A₁ * z₁ + A₀ * z₀)))
      ((H₁ z₁ / (D * z₁ ^ 4)) * (A₀ * z₁ ^ 4)) ((H₁ z₁ / (D * z₁ ^ 4)) * (A₁ * z₁ ^ 3))
      (2 * z₁ - 1) hu (by fun_prop) (by
        filter_upwards [hinner 2 0 le_rfl z₁ hz10 hqz1 hz1h] with z₀ hz₀
        rw [hz₀]; congr 1; ring)]
    field_simp [hz10, hu, hD]; ring
  have hr11 : ∀ p : ℂ, (p = 0 ∨ p = 1 / 2) → ∀ᶠ z₁ in 𝓝[≠] p,
      TauCeti.Contour.residue (fun z₀ ↦
        genusZeroIntegrand a ![k₀] 1 1 2 (by decide) 0 z₀ ![z₁, 1]) 0 =
        (H₁ z₁ * (A₂ - (A₁ + 4 * A₂) * z₁ + (A₀ + 2 * A₁ + 4 * A₂) * z₁ ^ 2)) /
          (D * z₁ ^ 2 * (2 * z₁ - 1) ^ 3) := by
    intro p hp
    filter_upwards [hflt p hp] with z₁ ⟨hz10, hqz1, hz1h⟩
    have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
    rw [residue_div_pow_mul_const_sub_three
      (H := fun z₀ ↦ (H₁ z₁ / (D * z₁ ^ 4)) * (A₁ * z₁ + A₀ * z₀))
      ((H₁ z₁ / (D * z₁ ^ 4)) * (A₀ * z₁ ^ 4)) ((H₁ z₁ / (D * z₁ ^ 4)) * (A₁ * z₁ ^ 3))
      ((H₁ z₁ / (D * z₁ ^ 4)) * (A₂ * z₁ ^ 2)) (2 * z₁ - 1) hu (by fun_prop)
      (hinner 1 1 (by decide) z₁ hz10 hqz1 hz1h)]
    have hD0 : D ≠ 0 := hD
    field_simp [hz10, hu, hD0]; ring
  have hD0 : D ≠ 0 := hD
  refine ⟨?_, ?_⟩
  · rw [genusZeroVirtualConst_two_eq_of_sel ha (hsel 2 0 rfl),
      residue_simple_pole (P := fun t ↦ H₁ t * (-A₁ + (A₀ + 2 * A₁) * t))
        (Q := fun t ↦ D * (2 * t - 1) ^ 2) 0
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop) (by fun_prop)
        (mul_ne_zero hD0 (by norm_num))
        (by filter_upwards [hr20 0 (Or.inl rfl)] with z hz; rw [hz]; congr 1 <;> ring),
      residue_bezout_one
        (P := fun t ↦ H₁ (t + 1 / 2) * (-A₁ + (A₀ + 2 * A₁) * (t + 1 / 2)))
        (Q := fun t ↦ 4 * D * (t + 1 / 2))
        (R := fun t ↦ A₀ ^ 2 * t ^ 3 + 5 * A₀ ^ 2 * t ^ 2 / 2 + 5 * A₀ ^ 2 * t / 2 +
          3 * A₀ ^ 2 / 4 + 2 * A₀ * A₁ * t ^ 3 + 5 * A₀ * A₁ * t ^ 2 + 5 * A₀ * A₁ * t -
          5 * A₀ * A₁ / 2 + A₀ * A₂ * t + A₀ * A₂ / 2 + 2 * A₁ ^ 2 * t ^ 2 + 3 * A₁ ^ 2 * t +
          A₁ ^ 2 + 2 * A₁ * A₂ * t + A₁ * A₂)
        (A₀ * (17 * A₀ + 10 * A₁ + 4 * A₂) / (64 * D))
        ((A₀ ^ 2 / 8 + 3 * A₀ * A₁ / 2 + A₀ * A₂ / 4 + 5 * A₁ ^ 2 / 8 + A₁ * A₂ / 4) / D)
        (1 / 2)
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop)
        (by fun_prop) (by fun_prop) (by simp [hD0])
        (by filter_upwards [hr20 (1 / 2) (Or.inr rfl)] with z hz
            rw [hz]; congr 1 <;> ring)
        (fun t ↦ by dsimp only [H₁]; unfold cyQuartic; field_simp [hD0]; ring)]
    dsimp only [H₁, D]; unfold cyQuartic; field_simp [hD]; ring
  · rw [genusZeroVirtualConst_two_eq_of_sel ha (hsel 1 1 rfl),
      residue_bezout_one
        (P := fun t ↦ H₁ t * (A₂ - (A₁ + 4 * A₂) * t + (A₀ + 2 * A₁ + 4 * A₂) * t ^ 2))
        (Q := fun t ↦ D * (2 * t - 1) ^ 3)
        (R := fun t ↦ A₀ ^ 2 * t ^ 4 + A₀ ^ 2 + 2 * A₀ * A₁ * t ^ 4 - 8 * A₀ * A₁ * t ^ 2 +
          13 * A₀ * A₁ * t - 4 * A₀ * A₁ + 4 * A₀ * A₂ * t ^ 4 - 4 * A₀ * A₂ * t ^ 3 +
          18 * A₀ * A₂ * t ^ 2 - 16 * A₀ * A₂ * t + 4 * A₀ * A₂ + 2 * A₁ ^ 2 * t ^ 3 -
          A₁ ^ 2 * t ^ 2 + 2 * A₁ ^ 2 * t - A₁ ^ 2 + 4 * A₁ * A₂ * t ^ 3 + 6 * A₁ * A₂ * t ^ 2 -
          8 * A₁ * A₂ * t + 2 * A₁ * A₂ + 4 * A₂ ^ 2 * t ^ 2 - 4 * A₂ ^ 2 * t + A₂ ^ 2)
        (-(A₀ * A₂) / D) ((A₀ * A₁ - 2 * A₀ * A₂ - A₁ * A₂) / D) 0
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop) (by fun_prop) (by fun_prop)
        (mul_ne_zero hD0 (by norm_num))
        (by filter_upwards [hr11 0 (Or.inl rfl)] with z hz; rw [hz]; congr 1 <;> ring)
        (fun t ↦ by dsimp only [H₁]; unfold cyQuartic; field_simp [hD0]; ring),
      residue_bezout_two
        (P := fun t ↦ H₁ (t + 1 / 2) * (A₂ - (A₁ + 4 * A₂) * (t + 1 / 2) +
          (A₀ + 2 * A₁ + 4 * A₂) * (t + 1 / 2) ^ 2))
        (Q := fun t ↦ 8 * D * (t + 1 / 2) ^ 2)
        (R := fun t ↦ A₀ ^ 2 * t ^ 3 + 3 * A₀ ^ 2 * t ^ 2 + 9 * A₀ ^ 2 * t / 4 + A₀ ^ 2 / 2 +
          2 * A₀ * A₁ * t ^ 3 + 6 * A₀ * A₁ * t ^ 2 + 25 * A₀ * A₁ * t / 2 + 5 * A₀ * A₁ +
          4 * A₀ * A₂ * t ^ 3 + 8 * A₀ * A₂ * t ^ 2 - 11 * A₀ * A₂ * t - 15 * A₀ * A₂ +
          2 * A₁ ^ 2 * t ^ 2 + 2 * A₁ ^ 2 * t + A₁ ^ 2 / 2 + 4 * A₁ * A₂ * t ^ 2 -
          4 * A₁ * A₂ * t - 3 * A₁ * A₂)
        (A₀ * (17 * A₀ + 10 * A₁ + 4 * A₂) / (128 * D))
        ((A₀ ^ 2 / 16 + 3 * A₀ * A₁ / 4 + A₀ * A₂ / 8 + 5 * A₁ ^ 2 / 16 + A₁ * A₂ / 8) / D)
        ((3 * A₀ ^ 2 / 16 - 5 * A₀ * A₁ / 8 + 9 * A₀ * A₂ / 4 + A₁ ^ 2 / 4 + 3 * A₁ * A₂ / 2 +
            A₂ ^ 2 / 2) / D)
        (1 / 2)
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop)
        (by fun_prop) (by fun_prop) (by simp [hD0])
        (by filter_upwards [hr11 (1 / 2) (Or.inr rfl)] with z hz
            rw [hz]; congr 1 <;> ring)
        (fun t ↦ by dsimp only [H₁]; unfold cyQuartic; field_simp [hD0]; ring)]
    dsimp only [D]; field_simp [hD]; ring

private lemma cy3_elliptic_degree_two {a : Fin 5 → ℕ} {k₀ : ℕ} {A₀ A₁ A₂ : ℂ}
    (hcy : IsCalabiYauWCI a ![k₀]) (ha : ∀ i, 1 ≤ a i) (hk0 : 1 ≤ k₀)
    (hq0z : ∀ z : ℂ, z ≠ 0 → polyQ a 0 z ≠ 0) (hq_half : polyQ a (1 / 2) 1 ≠ 0)
    (hq_one : polyQ a 1 1 ≠ 0) (hq_10 : polyQ a 1 0 ≠ 0)
    (hdiv : ∀ x y : ℂ, polyQ a x y ≠ 0 →
      polyE k₀ x y / polyQ a x y = x * y * cyQuartic A₀ A₁ A₂ x y) :
    let pa : ℂ := ∏ i : Fin 5, (a i : ℂ)
    let c₃ : ℂ := (chernCoeff a ![k₀] 3 : ℂ)
    resTypeI a ![k₀] 2 0 (Nat.Partition.indiscrete 2) =
      c₃ * (A₀ ^ 2 / 16 + 5 * A₀ * A₁ / 8 + A₀ * A₂ / 4) / (24 * pa ^ 3 * (k₀ : ℂ)) ∧
    resTypeI a ![k₀] 2 0 part11 =
      c₃ * A₀ ^ 2 / (48 * pa ^ 3 * (k₀ : ℂ)) ∧
    resTypeII a ![k₀] 2 0 =
      -(4 * A₀ ^ 2 + 8 * A₀ * A₁ + 4 * A₀ * A₂ + 2 * A₁ ^ 2 + 2 * A₁ * A₂) /
        (16 * pa ^ 2 * (k₀ : ℂ) ^ 2) ∧
    ellipticVirtualConst a ![k₀] 2 0 =
      resTypeI a ![k₀] 2 0 (Nat.Partition.indiscrete 2) + resTypeI a ![k₀] 2 0 part11 +
        resTypeII a ![k₀] 2 0 + resTypeIV a ![k₀] 2 0 := by
  intro pa c₃
  have ha0 : ∀ i, 0 < a i := fun i ↦ ha i
  have hk0' : ∀ l : Fin 1, 0 < (![k₀] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; exact hk0
  have hsel : SatisfiesGWSelectionRule a ![k₀] 1 2 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff a ![k₀]).mpr hcy]; simp
  have hpa : pa ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (ha0 i).ne'
  have hk0c : (k₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let H₁ : ℂ → ℂ := fun z ↦ cyQuartic A₀ A₁ A₂ z 1
  have htop : ∀ z₀ : ℂ, topChernPoly a ![k₀] z₀ = c₃ * z₀ ^ 3 := fun z₀ ↦ by
    rw [topChernPoly_def]
  -- Type I, σ = (2)
  have hI2 : resTypeI a ![k₀] 2 0 (Nat.Partition.indiscrete 2) =
      c₃ * (A₀ ^ 2 / 16 + 5 * A₀ * A₁ / 8 + A₀ * A₂ / 4) / (24 * pa ^ 3 * (k₀ : ℂ)) := by
    rw [resTypeI_two_indiscrete_eq_of_sel (by decide) ha hsel]
    have hflt : ∀ p : ℂ, (p = 0 ∨ p = 1 / 2) →
        ∀ᶠ z₁ in 𝓝[≠] p, z₁ ≠ 0 ∧ polyQ a z₁ 1 ≠ 0 ∧ z₁ ≠ 1 / 2 := by
      intro p hp; rcases hp with rfl | rfl
      · filter_upwards [eventually_nhdsNE_ne₂ 0 (1 / 2) 1 (by norm_num) (by norm_num),
          eventually_nhdsWithin_of_eventually_nhds
            ((analyticAt_polyQ_left a 1 0).continuousAt.eventually_ne (hq0z 1 one_ne_zero))]
          with z hz hq
        exact ⟨hz.1, hq, hz.2.1⟩
      · filter_upwards [eventually_nhdsNE_ne₂ (1 / 2) 0 1 (by norm_num) (by norm_num),
          eventually_nhdsWithin_of_eventually_nhds
            ((analyticAt_polyQ_left a 1 (1 / 2)).continuousAt.eventually_ne hq_half)]
          with z hz hq
        exact ⟨hz.2.1, hq, hz.1⟩
    have hinner : ∀ p : ℂ, (p = 0 ∨ p = 1 / 2) → ∀ᶠ z₁ in 𝓝[≠] p,
        TauCeti.Contour.residue (fun z₀ ↦
          (topChernPoly a ![k₀] z₀ / (24 * (∏ i : Fin 5, (a i : ℂ)) ^ 3 * z₀ ^ 5)) *
            ((1 / z₁ ^ 5) *
              ((∏ l : Fin 1, polyE ((![k₀] : Fin 1 → ℕ) l) z₀ z₁) / (polyQ a z₀ z₁ * (z₁ - z₀))) *
              ((∏ l : Fin 1, polyE ((![k₀] : Fin 1 → ℕ) l) z₁ 1) /
                (polyQ a z₁ 1 * (2 * z₁ - z₀ - 1) *
                  ∏ l : Fin 1, ((![k₀] : Fin 1 → ℕ) l : ℂ) * z₁))) *
            ∏ p' : Fin (5 - 1), (polyW p'.val z₀ z₁ + polyW p'.val z₁ 1) ^ ((0 : Fin 4 → ℕ) p')) 0 =
        (c₃ * A₀ * H₁ z₁) / ((24 * pa ^ 3 * (k₀ : ℂ)) * z₁ * (2 * z₁ - 1)) := by
      intro p hp
      filter_upwards [hflt p hp] with z₁ ⟨hz10, hqz1, hz1h⟩
      have hu : 2 * z₁ - 1 ≠ 0 := fun h ↦ hz1h (by linear_combination h / 2)
      refine (residue_simple_pole
        (P := fun z₀ ↦ c₃ * cyQuartic A₀ A₁ A₂ z₀ z₁ * H₁ z₁)
        (Q := fun z₀ ↦ (24 * pa ^ 3 * (k₀ : ℂ)) * z₁ ^ 4 * (z₁ - z₀) * (2 * z₁ - z₀ - 1)) 0
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop)
        (by fun_prop) (by simp [hpa, hk0c, hz10, hu]) ?_).trans ?_
      · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          ((analyticAt_polyQ_left a z₁ 0).continuousAt.eventually_ne (hq0z z₁ hz10)),
          eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hz10.symm)]
          with z₀ hz0 hqz0 hz01
        have hz0' : z₀ ≠ 0 := hz0
        have hsub1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz01.symm
        rw [htop, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one,
          show (![k₀] : Fin 1 → ℕ) 0 = k₀ from rfl,
          show (∏ p' : Fin 4, (polyW p'.val z₀ z₁ + polyW p'.val z₁ 1) ^ ((0 : Fin 4 → ℕ) p')) = 1
            by simp,
          div_mul_eq_div_div (polyE k₀ z₀ z₁), hdiv z₀ z₁ hqz0,
          mul_assoc (polyQ a z₁ 1), div_mul_eq_div_div (polyE k₀ z₁ 1), hdiv z₁ 1 hqz1]
        dsimp only [pa, H₁]
        field_simp [hz0', hz10, hpa, hk0c, hsub1]; ring
      · unfold cyQuartic; field_simp [hz10, hu, hpa, hk0c]; ring
    let D₁ : ℂ := 24 * pa ^ 3 * (k₀ : ℂ)
    have hD₁ : D₁ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hpa)) hk0c
    rw [residue_simple_pole (P := fun t ↦ c₃ * A₀ * H₁ t) (Q := fun t ↦ D₁ * (2 * t - 1)) 0
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop) (by fun_prop)
        (mul_ne_zero hD₁ (by norm_num))
        (by filter_upwards [hinner 0 (Or.inl rfl)] with z hz
            rw [hz]; dsimp [D₁]; congr 1 <;> ring),
      residue_simple_pole (P := fun t ↦ c₃ * A₀ * H₁ (t + 1 / 2))
        (Q := fun t ↦ 2 * D₁ * (t + 1 / 2)) (1 / 2)
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop) (by fun_prop) (by simp [hD₁])
        (by filter_upwards [hinner (1 / 2) (Or.inr rfl)] with z hz
            rw [hz]; dsimp [D₁]; congr 1 <;> ring)]
    dsimp only [H₁, D₁]; unfold cyQuartic; field_simp [hpa, hk0c]; ring
  -- Type I, σ = (1, 1)
  have hI11 : resTypeI a ![k₀] 2 0 part11 = c₃ * A₀ ^ 2 / (48 * pa ^ 3 * (k₀ : ℂ)) := by
    rw [resTypeI_two_part11_eq_of_sel (by decide) ha hsel]
    have hinner11 : ∀ᶠ z₁ in 𝓝[≠] (0 : ℂ),
        TauCeti.Contour.residue (fun z₀ ↦
          ((1 / 2 : ℂ) / (24 * (∏ i : Fin 5, (a i : ℂ)) ^ 3 * z₀ ^ 5)) *
            (topChernPoly a ![k₀] z₀ / (∏ l : Fin 1, ((![k₀] : Fin 1 → ℕ) l : ℂ) * z₀)) *
            ((1 / z₁ ^ 5) *
              (((∏ l : Fin 1, polyE ((![k₀] : Fin 1 → ℕ) l) z₀ z₁) / (polyQ a z₀ z₁ * (z₁ - z₀))) *
                ((∏ l : Fin 1, polyE ((![k₀] : Fin 1 → ℕ) l) z₀ 1) / (polyQ a z₀ 1 * (1 - z₀))))) *
            ∏ p' : Fin (5 - 1), (polyW p'.val z₀ z₁ + polyW p'.val z₀ 1) ^ ((0 : Fin 4 → ℕ) p')) 0 =
          (c₃ * A₀ ^ 2 / (48 * pa ^ 3 * (k₀ : ℂ))) / z₁ := by
      filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
      have hz10 : z₁ ≠ 0 := hz₁
      refine (residue_simple_pole
        (P := fun z₀ ↦ c₃ * cyQuartic A₀ A₁ A₂ z₀ z₁ * H₁ z₀)
        (Q := fun z₀ ↦ (48 * pa ^ 3 * (k₀ : ℂ)) * z₁ ^ 4 * (z₁ - z₀) * (1 - z₀)) 0
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop)
        (by fun_prop)
        (by simp [hpa, hk0c, hz10]) ?_).trans ?_
      · filter_upwards [eventually_nhdsNE_ne₂ 0 z₁ 1 hz10.symm (by norm_num),
          eventually_nhdsWithin_of_eventually_nhds
            ((analyticAt_polyQ_left a z₁ 0).continuousAt.eventually_ne (hq0z z₁ hz10)),
          eventually_nhdsWithin_of_eventually_nhds
            ((analyticAt_polyQ_left a 1 0).continuousAt.eventually_ne (hq0z 1 one_ne_zero))]
          with z₀ ⟨hz0, hz0z1, hz01⟩ hqz0z1 hqz01
        have hsubz1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz0z1.symm
        have hsub1 : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz01.symm
        rw [htop, Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one,
          show (![k₀] : Fin 1 → ℕ) 0 = k₀ from rfl,
          show (∏ p' : Fin 4, (polyW p'.val z₀ z₁ + polyW p'.val z₀ 1) ^ ((0 : Fin 4 → ℕ) p')) = 1
            by simp,
          div_mul_eq_div_div (polyE k₀ z₀ z₁), hdiv z₀ z₁ hqz0z1,
          div_mul_eq_div_div (polyE k₀ z₀ 1), hdiv z₀ 1 hqz01]
        have hpa' : (∏ i : Fin 5, (a i : ℂ)) ≠ 0 := hpa
        dsimp only [pa, H₁]
        field_simp [hz0, hz10, hpa', hk0c, hsubz1, hsub1]; ring
      · dsimp only [H₁]; unfold cyQuartic; field_simp [hz10, hpa, hk0c]; ring
    exact (TauCeti.Contour.residue_congr_nhdsNE hinner11).trans
      (res_poly0 (c₃ * A₀ ^ 2 / (48 * pa ^ 3 * (k₀ : ℂ))) (fun _ ↦ 0))
  -- Type II
  have hII : resTypeII a ![k₀] 2 0 =
      -(4 * A₀ ^ 2 + 8 * A₀ * A₁ + 4 * A₀ * A₂ + 2 * A₁ ^ 2 + 2 * A₁ * A₂) /
        (16 * pa ^ 2 * (k₀ : ℂ) ^ 2) := by
    rw [resTypeII_two_eq_of_sel ha hsel]
    let D₂ : ℂ := 16 * pa ^ 2 * (k₀ : ℂ) ^ 2
    have hD₂ : D₂ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpa))
      (pow_ne_zero 2 hk0c)
    have hpt : ∀ z₀ : ℂ, z₀ ≠ 0 → z₀ ≠ 1 → polyQ a z₀ 1 ≠ 0 → polyQ a 1 z₀ ≠ 0 →
        integrandTypeII a ![k₀] 2 0 ![z₀, 1] =
          -(H₁ z₀) ^ 2 / (D₂ * z₀ ^ 4 * (z₀ - 1) ^ 2) := by
      intro z₀ hz0 hz01 hqz01 hq1z0
      rw [seqLoopResidue_two_integrandTypeII_apply, Fin.prod_univ_one, Fin.prod_univ_one,
        Fin.prod_univ_one, Fin.prod_univ_one, show (![k₀] : Fin 1 → ℕ) 0 = k₀ from rfl,
        show (∏ p' : Fin 4, (polyW p'.val z₀ 1 + polyW p'.val 1 z₀) ^ ((0 : Fin 4 → ℕ) p')) = 1
          by simp,
        mul_assoc (polyQ a z₀ 1), div_mul_eq_div_div (polyE k₀ z₀ 1), hdiv z₀ 1 hqz01,
        mul_assoc (polyQ a 1 z₀), div_mul_eq_div_div (polyE k₀ 1 z₀), hdiv 1 z₀ hq1z0,
        show 2 * z₀ - 1 - 1 = 2 * (z₀ - 1) by ring,
        show 2 * (1 : ℂ) - z₀ - z₀ = -2 * (z₀ - 1) by ring]
      have hz01' : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz01
      have hpa' : (∏ i : Fin 5, (a i : ℂ)) ≠ 0 := hpa
      dsimp only [pa, H₁, D₂]; unfold cyQuartic
      field_simp [hz0, hz01', hpa', hk0c]; ring
    rw [residue_bezout_three
        (P := fun t ↦ -(H₁ t) ^ 2) (Q := fun t ↦ D₂ * (t - 1) ^ 2)
        (R := fun t ↦ -A₀ ^ 2 * t ^ 4 + 4 * A₀ ^ 2 * t - 7 * A₀ ^ 2 - 2 * A₀ * A₁ * t ^ 3 +
          6 * A₀ * A₁ * t - 12 * A₀ * A₁ - 2 * A₀ * A₂ * t ^ 2 + 4 * A₀ * A₂ * t -
          6 * A₀ * A₂ - A₁ ^ 2 * t ^ 2 + 2 * A₁ ^ 2 * t - 5 * A₁ ^ 2 - 4 * A₁ * A₂ - A₂ ^ 2)
        (-A₀ ^ 2 / D₂) ((-2 * A₀ ^ 2 - 2 * A₀ * A₁) / D₂)
        ((-3 * A₀ ^ 2 - 4 * A₀ * A₁ - 2 * A₀ * A₂ - A₁ ^ 2) / D₂)
        (-(4 * A₀ ^ 2 + 8 * A₀ * A₁ + 4 * A₀ * A₂ + 2 * A₁ ^ 2 + 2 * A₁ * A₂) / D₂) 0
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop) (by fun_prop) (by fun_prop)
        (mul_ne_zero hD₂ (by norm_num))
        (by filter_upwards [eventually_nhdsNE_ne₂ 0 1 2 (by norm_num) (by norm_num),
              eventually_nhdsWithin_of_eventually_nhds
                ((analyticAt_polyQ_left a 1 0).continuousAt.eventually_ne (hq0z 1 one_ne_zero)),
              eventually_nhdsWithin_of_eventually_nhds
                ((analyticAt_polyQ_right a 1 0).continuousAt.eventually_ne hq_10)]
              with z hz hq1 hq2
            rw [hpt z hz.1 hz.2.1 hq1 hq2]; congr 1 <;> ring)
        (fun t ↦ by dsimp only [H₁]; unfold cyQuartic; field_simp [hD₂]; ring),
      residue_bezout_one
        (P := fun t ↦ -(H₁ (t + 1)) ^ 2) (Q := fun t ↦ D₂ * (t + 1) ^ 4)
        (R := fun t ↦ -A₀ ^ 2 * t ^ 6 - 8 * A₀ ^ 2 * t ^ 5 - 28 * A₀ ^ 2 * t ^ 4 -
          56 * A₀ ^ 2 * t ^ 3 - 68 * A₀ ^ 2 * t ^ 2 - 48 * A₀ ^ 2 * t - 16 * A₀ ^ 2 -
          2 * A₀ * A₁ * t ^ 5 - 14 * A₀ * A₁ * t ^ 4 - 44 * A₀ * A₁ * t ^ 3 -
          72 * A₀ * A₁ * t ^ 2 - 60 * A₀ * A₁ * t - 20 * A₀ * A₁ - 2 * A₀ * A₂ * t ^ 4 -
          12 * A₀ * A₂ * t ^ 3 - 26 * A₀ * A₂ * t ^ 2 - 24 * A₀ * A₂ * t - 8 * A₀ * A₂ -
          A₁ ^ 2 * t ^ 4 - 6 * A₁ ^ 2 * t ^ 3 - 13 * A₁ ^ 2 * t ^ 2 - 12 * A₁ ^ 2 * t -
          4 * A₁ ^ 2 - 2 * A₁ * A₂ * t ^ 3 - 6 * A₁ * A₂ * t ^ 2 - 6 * A₁ * A₂ * t -
          2 * A₁ * A₂)
        (-(2 * A₀ + 2 * A₁ + A₂) ^ 2 / D₂) 0 1
        (by dsimp only [H₁]; unfold cyQuartic; fun_prop) (by fun_prop) (by fun_prop)
        (mul_ne_zero hD₂ (by norm_num))
        (by filter_upwards [eventually_nhdsNE_ne₂ 1 0 2 (by norm_num) (by norm_num),
              eventually_nhdsWithin_of_eventually_nhds
                ((analyticAt_polyQ_left a 1 1).continuousAt.eventually_ne hq_one),
              eventually_nhdsWithin_of_eventually_nhds
                ((analyticAt_polyQ_right a 1 1).continuousAt.eventually_ne hq_one)]
              with z hz hq1 hq2
            rw [hpt z hz.2.1 hz.1 hq1 hq2]; congr 1 <;> ring)
        (fun t ↦ by dsimp only [H₁]; unfold cyQuartic; field_simp [hD₂]; ring),
      add_zero]
  refine ⟨hI2, hI11, hII, ?_⟩
  rw [ellipticVirtualConst_of_isCalabiYau hcy (by decide) (by decide) ha0 hk0' (by decide) 0,
    sum_partition_two]

/-! ### 3. Generating Series Coefficient Bridge for Calabi–Yau Threefolds -/

/-- On any Calabi–Yau weighted complete intersection ($N - m \ge 2$), the pure Novikov monomial
$q^d$ ($d \ge 1$, zero insertions) has coefficient `ellipticVirtualConst a k d 0` in
`ellipticBSeries` ($F_1^B$) and `mirrorGWOne a k hmN d 0` in `mirrorEllipticASeries` ($F_1^A$). -/
theorem cy3_elliptic_series_coeffs {N m : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (hmN : m + 2 ≤ N)
    {d : ℕ} (hd : 1 ≤ d) :
    MvPowerSeries.coeff (mirrorExponent d 0) (ellipticBSeries a k hmN) =
      ellipticVirtualConst a k d 0 ∧
    MvPowerSeries.coeff (mirrorExponent d 0) (mirrorEllipticASeries a k hmN) =
      mirrorGWOne a k hmN d 0 := by
  have hd0 : d ≠ 0 := by omega
  have hfn : (fun p : Fin (N - m) ↦ (mirrorExponent d 0) (some p)) = 0 :=
    funext (mirrorExponent_some d 0)
  have hs0 : stripZeroOne (0 : Fin (N - m) → ℕ) = 0 := by ext p; simp [stripZeroOne_apply]
  refine ⟨?_, ?_⟩
  · rw [coeff_ellipticBSeries, mirrorExponent_none, ite_eq_right hd0,
      mirrorExponent_some, mirrorExponent_some, ite_eq_left ⟨rfl, rfl⟩, hfn, hs0,
      multiFactorial_zero, Nat.cast_one, div_one]
  · rw [mirrorGWOne_def, multiFactorial_zero, Nat.cast_one, one_mul]

/-! ### 4. Sextic Calabi–Yau Threefold $P(1, 1, 1, 1, 2 \mid 6)$ up to Degree $2$ -/

/-- Individual degree-$2$ genus-$0$ virtual structure constants and Type (i), (ii), (iii), and (iv)
elliptic graph residues for the sextic Calabi–Yau threefold $P(1, 1, 1, 1, 2 \mid 6)$. -/
theorem cyP11112_6_virtualConsts_degree_two :
    genusZeroVirtualConst weightsP11112 ![6] 2 0 2 0 = 28637550 ∧
      genusZeroVirtualConst weightsP11112 ![6] 1 1 2 0 = 74609748 ∧
      resTypeI weightsP11112 ![6] 2 0 (Nat.Partition.indiscrete 2) = -9501300 ∧
      resTypeI weightsP11112 ![6] 2 0 part11 = -550800 ∧
      resTypeII weightsP11112 ![6] 2 0 = -3848958 ∧
      resTypeIII weightsP11112 ![6] 2 0 1 (Nat.Partition.indiscrete 1) = 0 ∧
      resTypeIV weightsP11112 ![6] 2 0 = -472392 ∧
      ellipticVirtualConst weightsP11112 ![6] 2 0 = -14373450 := by
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i := fun i ↦ by fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![6] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  have hcy := isCalabiYauWCI_cyP11112_6
  have hv := weightsP11112_vals
  have hpa : (∏ i : Fin 5, (weightsP11112 i : ℂ)) = 2 := by
    rw [Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num
  have hc3 : chernCoeff weightsP11112 ![6] 3 = -68 := by
    rw [chernCoeff_three_of_isCalabiYau hcy, Fin.sum_univ_five, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    norm_num
  rcases cy3_genusZero_degree_two hcy ha (by decide)
    (fun z hz ↦ by rw [polyQ_weightsP11112]; simpa using hz)
    (by rw [polyQ_weightsP11112]; norm_num)
    (fun _ _ hq ↦ polyE_six_div_polyQ_P11112 hq) with ⟨hg20, hg11⟩
  rcases cy3_elliptic_degree_two hcy ha (by decide)
    (fun z hz ↦ by rw [polyQ_weightsP11112]; simpa using hz)
    (by rw [polyQ_weightsP11112]; norm_num) (by rw [polyQ_weightsP11112]; norm_num)
    (by rw [polyQ_weightsP11112]; norm_num)
    (fun _ _ hq ↦ polyE_six_div_polyQ_P11112 hq) with ⟨hI2, hI11, hII, hel2⟩
  rw [hpa] at hg20 hg11 hI2 hI11 hII; rw [hc3] at hI2 hI11
  norm_num at hg20 hg11 hI2 hI11 hII
  have hsel2 : SatisfiesGWSelectionRule weightsP11112 ![6] 1 2 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hIV : resTypeIV weightsP11112 ![6] 2 0 = -472392 := by
    rw [resTypeIV_eq _ _ (by decide) ha hk, ite_eq_left hsel2, symmetricFactorR_def]
    simp_rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_one, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    norm_num
  have hIII : resTypeIII weightsP11112 ![6] 2 0 1 (Nat.Partition.indiscrete (2 - 1)) = 0 :=
    resTypeIII_eq_zero_of_isCalabiYau hcy (by decide) (by decide) ha hk (by decide) 0 (by decide) _
  rw [hI2, hI11, hII, hIV] at hel2; norm_num at hel2
  exact ⟨hg20, hg11, hI2, hI11, hII, hIII, hIV, hel2⟩

private lemma cy3_extract_up_to_degree_two {a : Fin 5 → ℕ} {k₀ : ℕ}
    (hcy : IsCalabiYauWCI a ![k₀]) (ha : ∀ i, 1 ≤ a i) (hk0 : 1 ≤ k₀)
    {pa : ℂ} (hpa : (∏ i : Fin 5, (a i : ℂ)) = pa)
    {w20_1 w11_1 w20_2 w11_2 hel1_v hel2_v : ℂ} {c₀ : ℚ}
    (hw20_1 : genusZeroVirtualConst a ![k₀] 2 0 1 0 = w20_1)
    (hw11_1 : genusZeroVirtualConst a ![k₀] 1 1 1 0 = w11_1)
    (hw20_2 : genusZeroVirtualConst a ![k₀] 2 0 2 0 = w20_2)
    (hw11_2 : genusZeroVirtualConst a ![k₀] 1 1 2 0 = w11_2)
    (hc₀ : genusOneDegreeZeroConst a ![k₀] = c₀)
    (hel1 : ellipticVirtualConst a ![k₀] 1 0 = hel1_v)
    (hel2 : ellipticVirtualConst a ![k₀] 2 0 = hel2_v) :
    let hmN : 1 + 2 ≤ 5 := by decide
    let M := mirrorCoordSeries a ![k₀] (by decide) 1
    let I := mirrorInvSubstMap a ![k₀] hmN
    let M1 := (pa / (k₀ : ℂ)) * w20_1
    let M2 := (pa / (k₀ : ℂ)) * w20_2
    let gw1_1 := hel1_v - (c₀ : ℂ) * M1
    let gw1_2 := hel2_v - M1 * hel1_v + (c₀ : ℂ) * (M1 ^ 2 - M2)
    let gw0_1 := w11_1 - w20_1
    let gw0_2 := w11_2 - M1 * w11_1 + ((k₀ : ℂ) / pa) * (M1 ^ 2 - M2)
    let n1 := gw0_1
    let n2 := (2 * gw0_2 - gw0_1) / 8
    let m1 := gw1_1 - n1 / 12
    let m2 := gw1_2 - n2 / 12 - 3 / 2 * m1 - n1 / 24
    MvPowerSeries.coeff (mirrorExponent 1 0) M = M1 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) M = M2 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0) (I (some 1)) = -M1 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I (some 1)) = M1 ^ 2 - M2 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I none) = -M1 ∧
      genusOneDegreeZeroConst a ![k₀] = c₀ ∧
      ellipticVirtualConst a ![k₀] 1 0 = hel1_v ∧
      ellipticVirtualConst a ![k₀] 2 0 = hel2_v ∧
      mirrorGWOne a ![k₀] hmN 1 0 = gw1_1 ∧
      mirrorGWOne a ![k₀] hmN 2 0 = gw1_2 ∧
      mirrorRationalCurveCount a ![k₀] hmN 1 = n1 ∧
      mirrorRationalCurveCount a ![k₀] hmN 2 = n2 ∧
      mirrorEllipticCurveCount a ![k₀] hmN 1 = m1 ∧
      mirrorEllipticCurveCount a ![k₀] hmN 2 = m2 := by
  intro hmN M I M1 M2 gw1_1 gw1_2 gw0_1 gw0_2 n1 n2 m1 m2
  have hk : ∀ l : Fin 1, 1 ≤ (![k₀] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; exact hk0
  have hM1 : MvPowerSeries.coeff (mirrorExponent 1 0) M = M1 :=
    mirrorCoordSeries_coeff_of_genusZero (by decide) 1 (fun _ _ ↦ rfl) hw20_1
      (by rw [hpa, Fin.prod_univ_one, multiFactorial_def, Fin.prod_univ_four]; simp; rfl)
  have hM2 : MvPowerSeries.coeff (mirrorExponent 2 0) M = M2 :=
    mirrorCoordSeries_coeff_of_genusZero (by decide) 1 (fun _ _ ↦ rfl) hw20_2
      (by rw [hpa, Fin.prod_univ_one, multiFactorial_def, Fin.prod_univ_four]; simp; rfl)
  have hI1 : MvPowerSeries.coeff (mirrorExponent 1 0) (I (some 1)) = -M1 := by
    rw [coeff_mirrorInvSubstMap_some_of_none_eq_one _ _ hmN ha hk 1 (mirrorExponent_none 1 0), hM1]
  have hGW1_1 : mirrorGWOne a ![k₀] hmN 1 0 = gw1_1 := by
    rw [mirrorGWOne_one_eq _ _ hmN ha hk rfl rfl, hel1, hc₀, hpa, Fin.prod_univ_one,
      show 5 - 1 - 2 = 2 from rfl, hw20_1]
    dsimp [gw1_1, M1]
  have hGW0_1 : mirrorGWZero a ![k₀] hmN 1 1 1 0 = gw0_1 := by
    rw [mirrorGWZero_one_eq_of_le _ _ hmN ha hk (by decide) rfl rfl, hw11_1, hw20_1]
  have hn1 : mirrorRationalCurveCount a ![k₀] hmN 1 = n1 := by
    rw [mirrorRationalCurveCount_one, hGW0_1]
  have hm1 : mirrorEllipticCurveCount a ![k₀] hmN 1 = m1 := by
    rw [mirrorEllipticCurveCount_one, hGW1_1, hn1]; dsimp [m1]; ring
  rcases calabiYau_small_mirror_d2 hmN hcy ha hk hM1 hM2 hel1 hel2 with
    ⟨hInone2, hIsome2, hGW1_2, hGW0_2_fn⟩
  have hGW0_2 : mirrorGWZero a ![k₀] hmN 1 1 2 0 = gw0_2 := by
    have h := hGW0_2_fn rfl
    rw [hw11_2, hw11_1, hpa, Fin.prod_univ_one] at h
    exact h
  rw [hc₀] at hGW1_2
  have hn2 : mirrorRationalCurveCount a ![k₀] hmN 2 = n2 := by
    rw [mirrorRationalCurveCount_two, hGW0_2, hGW0_1]
  have hm2 : mirrorEllipticCurveCount a ![k₀] hmN 2 = m2 := by
    rw [mirrorEllipticCurveCount_two, hGW1_2, hn2, hm1, hn1]; dsimp [m2, m1, gw1_2]; ring
  exact ⟨hM1, hM2, hI1, hIsome2, hInone2, hc₀, hel1, hel2, hGW1_1, hGW1_2, hn1, hn2, hm1, hm2⟩

/-- Complete degree-$1$ and degree-$2$ mirror map, inverse mirror map, B-model and A-model genus-$1$
invariants, rational curve counts $n_1 = 7884$, $n_2 = 6028452$, and elliptic curve counts
$m_1 = 0$, $m_2 = 7884$ for the sextic Calabi–Yau threefold $P(1, 1, 1, 1, 2 \mid 6)$. -/
theorem cyP11112_6_up_to_degree_two :
    let hmN : 1 + 2 ≤ 5 := by decide
    let M := mirrorCoordSeries weightsP11112 ![6] (by decide) 1
    let I := mirrorInvSubstMap weightsP11112 ![6] hmN
    MvPowerSeries.coeff (mirrorExponent 1 0) M = 2772 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) M = 9545850 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0) (I (some 1)) = -2772 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I (some 1)) = -1861866 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I none) = -2772 ∧
      genusOneDegreeZeroConst weightsP11112 ![6] = -7 / 4 ∧
      ellipticVirtualConst weightsP11112 ![6] 1 0 = -4194 ∧
      ellipticVirtualConst weightsP11112 ![6] 2 0 = -14373450 ∧
      mirrorGWOne weightsP11112 ![6] hmN 1 0 = 657 ∧
      mirrorGWOne weightsP11112 ![6] hmN 2 0 = 1021167 / 2 ∧
      mirrorRationalCurveCount weightsP11112 ![6] hmN 1 = 7884 ∧
      mirrorRationalCurveCount weightsP11112 ![6] hmN 2 = 6028452 ∧
      mirrorEllipticCurveCount weightsP11112 ![6] hmN 1 = 0 ∧
      mirrorEllipticCurveCount weightsP11112 ![6] hmN 2 = 7884 := by
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11112 i := fun i ↦ by fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![6] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  have hcy := isCalabiYauWCI_cyP11112_6
  have hv := weightsP11112_vals
  have hpa : (∏ i : Fin 5, (weightsP11112 i : ℂ)) = 2 := by
    rw [Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num
  rcases cy3_degree_one_virtualConsts hcy ha (by rw [polyQ_weightsP11112]; norm_num)
    (fun _ _ hq ↦ polyE_six_div_polyQ_P11112 hq) with ⟨hw20_1, hw11_1⟩
  rw [hpa] at hw20_1 hw11_1; norm_num at hw20_1 hw11_1
  rcases cyP11112_6_virtualConsts_degree_two with ⟨hw20_2, hw11_2, _, _, _, _, _, hel2⟩
  have hsel1 : SatisfiesGWSelectionRule weightsP11112 ![6] 1 1 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hel1 : ellipticVirtualConst weightsP11112 ![6] 1 0 = -4194 := by
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha (by decide) rfl hsel1,
      resTypeIV_eq _ _ le_rfl ha hk, ite_eq_left hsel1, chernCoeff_three_of_isCalabiYau hcy,
      symmetricFactorR_def]
    simp_rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_one, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
      show (![6] : Fin 1 → ℕ) 0 = 6 from rfl, show (6 : ℕ).factorial = 720 by decide,
      show (1 - 1 : ℕ).factorial = 1 by decide, show (2 - 1 : ℕ).factorial = 1 by decide]
    norm_num
  have hres := cy3_extract_up_to_degree_two hcy ha (by decide) hpa hw20_1 hw11_1 hw20_2 hw11_2
    genusOneDegreeZeroConst_calabiYau_threefolds.1 hel1 hel2
  dsimp only at hres
  norm_num at hres
  simp only [← neg_div] at hres
  exact hres

/-! ### 5. Octic Calabi–Yau Threefold $P(1, 1, 1, 1, 4 \mid 8)$ up to Degree $2$ -/

/-- Complete degree-$1$ and degree-$2$ mirror map, inverse mirror map, B-model and A-model genus-$1$
invariants, rational curve counts $n_1 = 29504$, $n_2 = 128834912$, and elliptic curve counts
$m_1 = 0$, $m_2 = 41312$ for the octic Calabi–Yau threefold $P(1, 1, 1, 1, 4 \mid 8)$. -/
theorem cyP11114_8_up_to_degree_two :
    let hmN : 1 + 2 ≤ 5 := by decide
    let M := mirrorCoordSeries weightsP11114 ![8] (by decide) 1
    let I := mirrorInvSubstMap weightsP11114 ![8] hmN
    MvPowerSeries.coeff (mirrorExponent 1 0) M = 15808 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) M = 303422880 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0) (I (some 1)) = -15808 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I (some 1)) = -53530016 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I none) = -15808 ∧
      genusOneDegreeZeroConst weightsP11114 ![8] = -11 / 6 ∧
      ellipticVirtualConst weightsP11114 ![8] 1 0 = -79568 / 3 ∧
      ellipticVirtualConst weightsP11114 ![8] 2 0 = -1519889680 / 3 ∧
      mirrorGWOne weightsP11114 ![8] hmN 1 0 = 7376 / 3 ∧
      mirrorGWOne weightsP11114 ![8] hmN 2 0 = 10778784 ∧
      mirrorRationalCurveCount weightsP11114 ![8] hmN 1 = 29504 ∧
      mirrorRationalCurveCount weightsP11114 ![8] hmN 2 = 128834912 ∧
      mirrorEllipticCurveCount weightsP11114 ![8] hmN 1 = 0 ∧
      mirrorEllipticCurveCount weightsP11114 ![8] hmN 2 = 41312 := by
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11114 i := fun i ↦ by fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![8] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  have hcy := isCalabiYauWCI_cyP11114_8
  have hv := weightsP11114_vals
  have hpa : (∏ i : Fin 5, (weightsP11114 i : ℂ)) = 4 := by
    rw [Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num
  have hc3 : chernCoeff weightsP11114 ![8] 3 = -148 := by
    rw [chernCoeff_three_of_isCalabiYau hcy, Fin.sum_univ_five, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    norm_num
  have hq0z : ∀ z : ℂ, z ≠ 0 → polyQ weightsP11114 0 z ≠ 0 := fun z hz ↦ by
    rw [polyQ_weightsP11114]; simp [hz]
  rcases cy3_degree_one_virtualConsts hcy ha (hq0z 1 one_ne_zero)
    (fun _ _ hq ↦ polyE_eight_div_polyQ_P11114 hq) with ⟨hw20_1, hw11_1⟩
  rcases cy3_genusZero_degree_two hcy ha (by decide) hq0z
    (by rw [polyQ_weightsP11114]; norm_num)
    (fun _ _ hq ↦ polyE_eight_div_polyQ_P11114 hq) with ⟨hw20_2, hw11_2⟩
  rcases cy3_elliptic_degree_two hcy ha (by decide) hq0z
    (by rw [polyQ_weightsP11114]; norm_num) (by rw [polyQ_weightsP11114]; norm_num)
    (by rw [polyQ_weightsP11114]; norm_num)
    (fun _ _ hq ↦ polyE_eight_div_polyQ_P11114 hq) with ⟨hI2, hI11, hII, hel2_raw⟩
  rw [hpa] at hw20_1 hw11_1 hw20_2 hw11_2 hI2 hI11 hII; rw [hc3] at hI2 hI11
  norm_num at hw20_1 hw11_1 hw20_2 hw11_2 hI2 hI11 hII
  have hsel1 : SatisfiesGWSelectionRule weightsP11114 ![8] 1 1 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hsel2 : SatisfiesGWSelectionRule weightsP11114 ![8] 1 2 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hel1 : ellipticVirtualConst weightsP11114 ![8] 1 0 = -79568 / 3 := by
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha (by decide) rfl hsel1,
      resTypeIV_eq _ _ le_rfl ha hk, ite_eq_left hsel1, show 5 - 2 = 3 from rfl, hc3,
      symmetricFactorR_def]
    simp_rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_one, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
      show (![8] : Fin 1 → ℕ) 0 = 8 from rfl, show (8 : ℕ).factorial = 40320 by decide,
      show (1 - 1 : ℕ).factorial = 1 by decide, show (4 - 1 : ℕ).factorial = 6 by decide]
    norm_num
  have hIV : resTypeIV weightsP11114 ![8] 2 0 = -16777216 / 3 := by
    rw [resTypeIV_eq _ _ (by decide) ha hk, ite_eq_left hsel2, symmetricFactorR_def]
    simp_rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_one, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    norm_num
  have hel2 : ellipticVirtualConst weightsP11114 ![8] 2 0 = -1519889680 / 3 := by
    rw [hI2, hI11, hII, hIV] at hel2_raw; linear_combination hel2_raw
  have hres := cy3_extract_up_to_degree_two hcy ha (by decide) hpa hw20_1 hw11_1 hw20_2 hw11_2
    genusOneDegreeZeroConst_calabiYau_threefolds.2.1 hel1 hel2
  dsimp only at hres
  norm_num at hres
  simp only [← neg_div] at hres
  exact hres

/-- Degree-$1$ specialization of `cyP11114_8_up_to_degree_two` for $P(1, 1, 1, 1, 4 \mid 8)$. -/
theorem cyP11114_8_degree_one :
    let hmN : 1 + 2 ≤ 5 := by decide
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries weightsP11114 ![8] (by decide) 1) = 15808 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorInvSubstMap weightsP11114 ![8] hmN (some 1)) = -15808 ∧
      genusOneDegreeZeroConst weightsP11114 ![8] = -11 / 6 ∧
      ellipticVirtualConst weightsP11114 ![8] 1 0 = -79568 / 3 ∧
      mirrorGWOne weightsP11114 ![8] hmN 1 0 = 7376 / 3 ∧
      mirrorRationalCurveCount weightsP11114 ![8] hmN 1 = 29504 ∧
      mirrorEllipticCurveCount weightsP11114 ![8] hmN 1 = 0 := by
  rcases cyP11114_8_up_to_degree_two with ⟨h1, _, h3, _, _, h6, h7, _, h9, _, h11, _, h13, _⟩
  exact ⟨h1, h3, h6, h7, h9, h11, h13⟩

/-! ### 6. Decic Calabi–Yau Threefold $P(1, 1, 1, 2, 5 \mid 10)$ up to Degree $2$ -/

/-- Complete degree-$1$ and degree-$2$ mirror map, inverse mirror map, B-model and A-model genus-$1$
invariants, rational curve counts $n_1 = 231200$, $n_2 = 12215785600$, and elliptic curve counts
$m_1 = 280$, $m_2 = 207680680$ for the decic Calabi–Yau threefold $P(1, 1, 1, 2, 5 \mid 10)$. -/
theorem cyP11125_10_up_to_degree_two :
    let hmN : 1 + 2 ≤ 5 := by decide
    let M := mirrorCoordSeries weightsP11125 ![10] (by decide) 1
    let I := mirrorInvSubstMap weightsP11125 ![10] hmN
    MvPowerSeries.coeff (mirrorExponent 1 0) M = 179520 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) M = 41513527200 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0) (I (some 1)) = -179520 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I (some 1)) = -9286096800 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0) (I none) = -179520 ∧
      genusOneDegreeZeroConst weightsP11125 ![10] = -17 / 12 ∧
      ellipticVirtualConst weightsP11125 ![10] 1 0 = -704320 / 3 ∧
      ellipticVirtualConst weightsP11125 ![10] 2 0 = -162228419200 / 3 ∧
      mirrorGWOne weightsP11125 ![10] hmN 1 0 = 58640 / 3 ∧
      mirrorGWOne weightsP11125 ![10] hmN 2 0 = 3677018600 / 3 ∧
      mirrorRationalCurveCount weightsP11125 ![10] hmN 1 = 231200 ∧
      mirrorRationalCurveCount weightsP11125 ![10] hmN 2 = 12215785600 ∧
      mirrorEllipticCurveCount weightsP11125 ![10] hmN 1 = 280 ∧
      mirrorEllipticCurveCount weightsP11125 ![10] hmN 2 = 207680680 := by
  have ha : ∀ i : Fin 5, 1 ≤ weightsP11125 i := fun i ↦ by fin_cases i <;> decide
  have hk : ∀ l : Fin 1, 1 ≤ (![10] : Fin 1 → ℕ) l := fun l ↦ by fin_cases l; decide
  have hcy := isCalabiYauWCI_cyP11125_10
  have hv := weightsP11125_vals
  have hpa : (∏ i : Fin 5, (weightsP11125 i : ℂ)) = 10 := by
    rw [Fin.prod_univ_five, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num
  have hc3 : chernCoeff weightsP11125 ![10] 3 = -288 := by
    rw [chernCoeff_three_of_isCalabiYau hcy, Fin.sum_univ_five, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    norm_num
  have hq0z : ∀ z : ℂ, z ≠ 0 → polyQ weightsP11125 0 z ≠ 0 := fun z hz ↦ by
    rw [polyQ_weightsP11125]; simp [hz]
  rcases cy3_degree_one_virtualConsts hcy ha (hq0z 1 one_ne_zero)
    (fun _ _ hq ↦ polyE_ten_div_polyQ_P11125 hq) with ⟨hw20_1, hw11_1⟩
  rcases cy3_genusZero_degree_two hcy ha (by decide) hq0z
    (by rw [polyQ_weightsP11125]; norm_num)
    (fun _ _ hq ↦ polyE_ten_div_polyQ_P11125 hq) with ⟨hw20_2, hw11_2⟩
  rcases cy3_elliptic_degree_two hcy ha (by decide) hq0z
    (by rw [polyQ_weightsP11125]; norm_num) (by rw [polyQ_weightsP11125]; norm_num)
    (by rw [polyQ_weightsP11125]; norm_num)
    (fun _ _ hq ↦ polyE_ten_div_polyQ_P11125 hq) with ⟨hI2, hI11, hII, hel2_raw⟩
  rw [hpa] at hw20_1 hw11_1 hw20_2 hw11_2 hI2 hI11 hII; rw [hc3] at hI2 hI11
  norm_num at hw20_1 hw11_1 hw20_2 hw11_2 hI2 hI11 hII
  have hsel1 : SatisfiesGWSelectionRule weightsP11125 ![10] 1 1 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hsel2 : SatisfiesGWSelectionRule weightsP11125 ![10] 1 2 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hel1 : ellipticVirtualConst weightsP11125 ![10] 1 0 = -704320 / 3 := by
    rw [ellipticVirtualConst_one_hypersurface_eq (by decide) ha (by decide) rfl hsel1,
      resTypeIV_eq _ _ le_rfl ha hk, ite_eq_left hsel1, show 5 - 2 = 3 from rfl, hc3,
      symmetricFactorR_def]
    simp_rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_one, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
      show (![10] : Fin 1 → ℕ) 0 = 10 from rfl, show (10 : ℕ).factorial = 3628800 by decide,
      show (1 - 1 : ℕ).factorial = 1 by decide, show (2 - 1 : ℕ).factorial = 1 by decide,
      show (5 - 1 : ℕ).factorial = 24 by decide]
    norm_num
  have hIV : resTypeIV weightsP11125 ![10] 2 0 = 8000000000 / 3 := by
    rw [resTypeIV_eq _ _ (by decide) ha hk, ite_eq_left hsel2, symmetricFactorR_def]
    simp_rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.prod_univ_one, Fin.sum_univ_one,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    norm_num
  have hel2 : ellipticVirtualConst weightsP11125 ![10] 2 0 = -162228419200 / 3 := by
    rw [hI2, hI11, hII, hIV] at hel2_raw; linear_combination hel2_raw
  have hres := cy3_extract_up_to_degree_two hcy ha (by decide) hpa hw20_1 hw11_1 hw20_2 hw11_2
    genusOneDegreeZeroConst_calabiYau_threefolds.2.2 hel1 hel2
  dsimp only at hres
  norm_num at hres
  simp only [← neg_div] at hres
  exact hres

/-- Degree-$1$ specialization of `cyP11125_10_up_to_degree_two` for $P(1, 1, 1, 2, 5 \mid 10)$. -/
theorem cyP11125_10_degree_one :
    let hmN : 1 + 2 ≤ 5 := by decide
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries weightsP11125 ![10] (by decide) 1) = 179520 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorInvSubstMap weightsP11125 ![10] hmN (some 1)) = -179520 ∧
      genusOneDegreeZeroConst weightsP11125 ![10] = -17 / 12 ∧
      ellipticVirtualConst weightsP11125 ![10] 1 0 = -704320 / 3 ∧
      mirrorGWOne weightsP11125 ![10] hmN 1 0 = 58640 / 3 ∧
      mirrorRationalCurveCount weightsP11125 ![10] hmN 1 = 231200 ∧
      mirrorEllipticCurveCount weightsP11125 ![10] hmN 1 = 280 := by
  rcases cyP11125_10_up_to_degree_two with ⟨h1, _, h3, _, _, h6, h7, _, h9, _, h11, _, h13, _⟩
  exact ⟨h1, h3, h6, h7, h9, h11, h13⟩

end

end Papers.arxiv_2504_14273
