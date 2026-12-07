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
# Projective Threefold Complete Intersection Examples (Section 5.3)

Formalizes under standard Lean axioms the two projective threefold complete intersection examples of
Section 5.3 of M. Jinzenji and K. Kuwata, *"Elliptic Virtual Structure Constants and Gromov–Witten
Invariants for Complete Intersections in Weighted Projective Space"*, `arXiv:2504.14273v5`,
SIGMA 22 (2026), 023 (`sigma26-023.tex`, lines 733–821):

- **Explicit quasi-smooth threefold models**: `ciProj222_7` ($(2, 2, 2)_7$) and `ciProj223_7`
  ($(2, 2, 3)_7$).
- **$(2, 2, 2)_7$ at $d = 1$ (lines 733–788, Table 6)**: `ciProj222_7_mirror_and_table6_d1`
  (forward/inverse mirror maps, `-1`, `-80/3`, `16/3`, $N^0_{1,(1,0)} = 128$, Table 6 identity).
- **$(2, 2, 3)_7$ up to $d = 2$ (lines 790–821, Table 7)**: `ciProj223_7_mirror_and_table7_d2`
  (mirror maps $108$, $14202$, $-108$, $-2538$, $F_1^B$, $F_1^A$, $n_1 = 720$, $n_2 = 22428$,
  $m_1 = m_2 = 0$).

The projective surface complete intersection examples $(2, 2)_5$ and $(2, 2, 2)_6$ of Section 5.3
are formalized in `Papers.arxiv_2504_14273.ProjectiveCompleteIntersectionExamples`.
-/

public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Weights, Degrees, Residue & Polynomial Helpers, and Threefold Models -/

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Projective weights $(1, 1, 1, 1, 1, 1, 1)$ of $\mathbb{CP}^6 = P(1, 1, 1, 1, 1, 1, 1)$. -/
def weightsProj7 : Fin 7 → ℕ := ![1, 1, 1, 1, 1, 1, 1]
theorem weightsProj7_def : weightsProj7 = ![1, 1, 1, 1, 1, 1, 1] := by rfl

/-- Complete intersection degrees $(2, 2, 3)$ of codimension $3$. -/
def degrees223 : Fin 3 → ℕ := ![2, 2, 3]
theorem degrees223_def : degrees223 = ![2, 2, 3] := by rfl

private lemma polyE_two_eq (x y : ℂ) : polyE 2 x y = 4 * x * y * (x + y) := by
  rw [polyE_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]; norm_num; ring

private lemma polyE_three_eq (x y : ℂ) :
    polyE 3 x y = 9 * x * y * (x + 2 * y) * (2 * x + y) := by
  rw [polyE_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]; norm_num; ring

private lemma res_sp_eq {f : ℂ → ℂ} (P Q : ℂ → ℂ) (p val : ℂ)
    (hf : ∀ z : ℂ, f z = P (z - p) / ((z - p) * Q (z - p)) := by
      intro _; congr 1 <;> ring)
    (hP : AnalyticAt ℂ P 0 := by fun_prop) (hQ : AnalyticAt ℂ Q 0 := by fun_prop)
    (hQ0 : Q 0 ≠ 0 := by norm_num) (hval : P 0 / Q 0 = val := by norm_num) :
    TauCeti.Contour.residue f p = val :=
  (residue_simple_pole p hP hQ hQ0 (by filter_upwards with z; exact hf z)).trans hval

private lemma res_zero_sp_ne2 {f : ℂ → ℂ} (P Q : ℂ → ℂ) {a b val : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hQ0 : Q 0 ≠ 0) (hval : P 0 / Q 0 = val)
    (hf : ∀ z₀ : ℂ, z₀ ≠ 0 → a - z₀ ≠ 0 → b - z₀ ≠ 0 → f z₀ = P z₀ / (z₀ * Q z₀))
    (hP : AnalyticAt ℂ P 0 := by fun_prop) (hQ : AnalyticAt ℂ Q 0 := by fun_prop) :
    TauCeti.Contour.residue f 0 = val :=
  (residue_simple_pole 0 hP hQ hQ0 (by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds ha.symm),
      eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hb.symm)] with z hz h1 h2
    simpa using hf z hz (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr h2.symm))).trans hval

private lemma eventually_ne_sub {u : ℂ} (hu : u ≠ 0) {p : ℂ → Prop}
    (h : ∀ z : ℂ, z ≠ 0 → u - z ≠ 0 → p z) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hu.symm)] with z hz hne
  exact h z hz (sub_ne_zero.mpr hne.symm)

private lemma res_sub2 {f : ℂ → ℂ} (a₀ a₁ u : ℂ) (H : ℂ → ℂ) (hu : u ≠ 0)
    (hf : ∀ z₀ : ℂ, z₀ ≠ 0 → u - z₀ ≠ 0 →
      f z₀ = (a₀ + a₁ * z₀ + z₀ ^ 2 * H z₀) / (z₀ ^ 2 * (u - z₀)))
    (hH : AnalyticAt ℂ H 0 := by fun_prop) : TauCeti.Contour.residue f 0 = a₀ / u ^ 2 + a₁ / u :=
  (residue_div_pow_mul_const_sub_two a₀ a₁ u hu hH (eventually_ne_sub hu hf)).trans
    (by field_simp [hu])

private lemma res_sub3 {f : ℂ → ℂ} (a₀ a₁ a₂ u : ℂ) (H : ℂ → ℂ) (hu : u ≠ 0)
    (hf : ∀ z₀ : ℂ, z₀ ≠ 0 → u - z₀ ≠ 0 →
      f z₀ = (a₀ + a₁ * z₀ + a₂ * z₀ ^ 2 + z₀ ^ 3 * H z₀) / (z₀ ^ 3 * (u - z₀)))
    (hH : AnalyticAt ℂ H 0 := by fun_prop) :
    TauCeti.Contour.residue f 0 = a₀ / u ^ 3 + a₁ / u ^ 2 + a₂ / u :=
  (residue_div_pow_mul_const_sub_three a₀ a₁ a₂ u hu hH (eventually_ne_sub hu hf)).trans
    (by field_simp [hu])

private lemma bez1 {f : ℂ → ℂ} (P Q R : ℂ → ℂ) (c₀ c₁ p : ℂ)
    (hf : ∀ z : ℂ, f z = P (z - p) / ((z - p) ^ 2 * Q (z - p)) := by
      intro _; congr 1 <;> ring)
    (hbez : ∀ t : ℂ, P t - Q t * (c₀ + c₁ * t) = t ^ 2 * R t := by intro _; ring)
    (hQ0 : Q 0 ≠ 0 := by norm_num) (hP : AnalyticAt ℂ P 0 := by fun_prop)
    (hQ : AnalyticAt ℂ Q 0 := by fun_prop) (hR : AnalyticAt ℂ R 0 := by fun_prop) :
    TauCeti.Contour.residue f p = c₁ :=
  residue_bezout_one c₀ c₁ p hP hQ hR hQ0 (by filter_upwards with z; exact hf z) hbez

private lemma bez2 {f : ℂ → ℂ} (P Q R : ℂ → ℂ) (c₀ c₁ c₂ p : ℂ)
    (hf : ∀ z : ℂ, f z = P (z - p) / ((z - p) ^ 3 * Q (z - p)) := by
      intro _; congr 1 <;> ring)
    (hbez : ∀ t : ℂ, P t - Q t * (c₀ + c₁ * t + c₂ * t ^ 2) = t ^ 3 * R t := by intro _; ring)
    (hQ0 : Q 0 ≠ 0 := by norm_num) (hP : AnalyticAt ℂ P 0 := by fun_prop)
    (hQ : AnalyticAt ℂ Q 0 := by fun_prop) (hR : AnalyticAt ℂ R 0 := by fun_prop) :
    TauCeti.Contour.residue f p = c₂ :=
  residue_bezout_two c₀ c₁ c₂ p hP hQ hR hQ0 (by filter_upwards with z; exact hf z) hbez

private lemma bez3 {f : ℂ → ℂ} (P Q R : ℂ → ℂ) (c₀ c₁ c₂ c₃ p : ℂ)
    (hf : ∀ z : ℂ, f z = P (z - p) / ((z - p) ^ 4 * Q (z - p)) := by
      intro _; congr 1 <;> ring)
    (hbez : ∀ t : ℂ,
      P t - Q t * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) = t ^ 4 * R t := by intro _; ring)
    (hQ0 : Q 0 ≠ 0 := by norm_num) (hP : AnalyticAt ℂ P 0 := by fun_prop)
    (hQ : AnalyticAt ℂ Q 0 := by fun_prop) (hR : AnalyticAt ℂ R 0 := by fun_prop) :
    TauCeti.Contour.residue f p = c₃ :=
  residue_bezout_three c₀ c₁ c₂ c₃ p hP hQ hR hQ0 (by filter_upwards with z; exact hf z) hbez

private lemma residue_sum_pts {g h : ℂ → ℂ} {p q r₁ r₂ total : ℂ} (hpq : p ≠ q)
    (hfg : ∀ z : ℂ, z ≠ p → z ≠ q → g z = h z)
    (hr₁ : TauCeti.Contour.residue h p = r₁) (hr₂ : TauCeti.Contour.residue h q = r₂)
    (hsum : r₁ + r₂ = total := by norm_num) :
    TauCeti.Contour.residue g p + TauCeti.Contour.residue g q = total := by
  have hev : ∀ {x y : ℂ}, x ≠ y → (∀ z, z ≠ x → z ≠ y → g z = h z) → g =ᶠ[𝓝[≠] x] h :=
    fun hxy hf ↦ by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hxy)] with z h1 h2
      exact hf z h1 h2
  rw [TauCeti.Contour.residue_congr_nhdsNE (hev hpq hfg),
    TauCeti.Contour.residue_congr_nhdsNE (hev hpq.symm fun z h2 h1 ↦ hfg z h1 h2), hr₁, hr₂, hsum]

private lemma res_sum_0_half {g h : ℂ → ℂ} {r₁ r₂ total : ℂ}
    (hfg : ∀ z : ℂ, z ≠ 0 → 2 * z - 1 ≠ 0 → g z = h z)
    (hr₁ : TauCeti.Contour.residue h 0 = r₁) (hr₂ : TauCeti.Contour.residue h (1 / 2) = r₂)
    (hsum : r₁ + r₂ = total := by norm_num) :
    TauCeti.Contour.residue g 0 + TauCeti.Contour.residue g (1 / 2) = total :=
  residue_sum_pts (by norm_num) (fun z h0 h12 ↦ hfg z h0 fun h ↦ h12 (by linear_combination h / 2))
    hr₁ hr₂ hsum

private lemma isWH_sum_C_X_pow {N : ℕ} (a : Fin N → ℕ) (c : Fin N → ℂ) (e d : ℕ)
    (h : ∀ i : Fin N, e * a i = d) :
    (∑ i : Fin N, MvPolynomial.C (c i) * MvPolynomial.X i ^ e).IsWeightedHomogeneous a d := by
  rw [← MvPolynomial.mem_weightedHomogeneousSubmodule ℂ a d]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule, ← h i]
  exact ((MvPolynomial.isWeightedHomogeneous_X ℂ a i).pow e).C_mul (c i)

private lemma isWH_sum_X_pow {N : ℕ} (a : Fin N → ℕ) (e d : ℕ) (h : ∀ i : Fin N, e * a i = d) :
    (∑ i : Fin N, (MvPolynomial.X i ^ e : MvPolynomial (Fin N) ℂ)).IsWeightedHomogeneous a d := by
  simpa using isWH_sum_C_X_pow a (fun _ ↦ 1) e d h

private lemma eval_pderiv_sum_C_X_pow {N : ℕ} (c : Fin N → ℂ) (e : ℕ) (i : Fin N) (x : Fin N → ℂ) :
    MvPolynomial.eval x
        (MvPolynomial.pderiv i (∑ j : Fin N, MvPolynomial.C (c j) * MvPolynomial.X j ^ e)) =
      c i * (e : ℂ) * x i ^ (e - 1) := by
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]; simp [mul_assoc]
  · intro j _ hji
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]; simp [hji]
  · simp

private lemma eval_pderiv_sum_X_pow {N : ℕ} (e : ℕ) (i : Fin N) (x : Fin N → ℂ) :
    MvPolynomial.eval x
        (MvPolynomial.pderiv i (∑ j : Fin N, (MvPolynomial.X j ^ e : MvPolynomial (Fin N) ℂ))) =
      (e : ℂ) * x i ^ (e - 1) := by
  simpa using eval_pderiv_sum_C_X_pow (fun _ ↦ 1) e i x

private lemma admissible_proj {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hm : 1 ≤ m) (hN : m + 2 ≤ N) (ha : ∀ i, a i = 1) (hk : ∀ l, 1 ≤ k l) :
    IsAdmissibleAmbient a k := by
  have hN0 : 0 < N := by omega
  have hi1 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
  have hdvd : (Finset.univ.erase (⟨0, hN0⟩ : Fin N)).gcd a ∣ 1 := by
    have hd : (Finset.univ.erase (⟨0, hN0⟩ : Fin N)).gcd a ∣ a ⟨1, by omega⟩ :=
      Finset.gcd_dvd (f := a) (Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩)
    rwa [ha] at hd
  exact ⟨hm, hN, fun i ↦ by rw [ha i]; decide, ⟨hN0, ha _, Nat.dvd_one.mp hdvd⟩, hk,
    fun l i ↦ by rw [ha i]; exact one_dvd _⟩

/-- Fano threefold complete intersection $(2, 2, 2)_7 = P(1, 1, 1, 1, 1, 1, 1 \mid 2, 2, 2)$
defined by $\sum_{i=0}^6 (i + 1)^l X_i^2 = 0$ for $l = 0, 1, 2$. -/
def ciProj222_7 : WeightedCompleteIntersection weightsProj7 degreesK3_222 where
  polys := ![∑ i : Fin 7, MvPolynomial.X i ^ 2,
    ∑ i : Fin 7, MvPolynomial.C ((i.val + 1 : ℕ) : ℂ) * MvPolynomial.X i ^ 2,
    ∑ i : Fin 7, MvPolynomial.C (((i.val + 1) ^ 2 : ℕ) : ℂ) * MvPolynomial.X i ^ 2]
  isWeightedHomogeneous l := by
    fin_cases l
    · exact isWH_sum_X_pow weightsProj7 2 2 (fun i ↦ by fin_cases i <;> rfl)
    · exact isWH_sum_C_X_pow weightsProj7 _ 2 2 (fun i ↦ by fin_cases i <;> rfl)
    · exact isWH_sum_C_X_pow weightsProj7 _ 2 2 (fun i ↦ by fin_cases i <;> rfl)

/-- Ambient admissibility, Fano property, and quasi-smoothness of `ciProj222_7`. -/
theorem ciProj222_7_isQuasiSmooth :
    IsAdmissibleAmbient weightsProj7 degreesK3_222 ∧
      IsFanoWCI weightsProj7 degreesK3_222 ∧ ciProj222_7.IsQuasiSmoothOnCone := by
  refine ⟨admissible_proj (by decide) (by decide) (fun i ↦ by fin_cases i <;> rfl)
      (fun l ↦ by fin_cases l <;> decide), by decide, fun x hx hzero ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hne; push Not at hne; obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hgrad : ∀ i : Fin 7, x i ≠ 0 →
      c 0 + c 1 * ((i.val + 1 : ℕ) : ℂ) + c 2 * ((i.val + 1 : ℕ) : ℂ) ^ 2 = 0 := fun i hxi ↦ by
    have hi := congr_fun hc i
    simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      ciProj222_7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eval_pderiv_sum_X_pow, eval_pderiv_sum_C_X_pow] at hi
    push_cast at hi
    exact (mul_eq_zero.mp (by rw [pow_one] at hi; push_cast; linear_combination hi :
      (2 * x i) * (c 0 + c 1 * ((i.val + 1 : ℕ) : ℂ) +
        c 2 * ((i.val + 1 : ℕ) : ℂ) ^ 2) = 0)).resolve_left (mul_ne_zero two_ne_zero hxi)
  have hdiff : ∀ {u v : Fin 7}, u ≠ v → ((u.val + 1 : ℕ) : ℂ) - ((v.val + 1 : ℕ) : ℂ) ≠ 0 :=
    fun huv ↦ sub_ne_zero.mpr <| by exact_mod_cast fun h : _ + 1 = _ + 1 ↦ huv (Fin.ext (by omega))
  by_cases hex : ∃ i₁ : Fin 7, i₁ ≠ i₀ ∧ x i₁ ≠ 0
  · obtain ⟨i₁, hi₁0, hxi₁⟩ := hex
    have hrest : ∀ j : Fin 7, j ≠ i₀ → j ≠ i₁ → x j = 0 := fun j hj0 hj1 ↦ by
      by_contra hxj
      have hlin : ∀ {u : Fin 7}, u ≠ i₀ → x u ≠ 0 →
          c 1 + c 2 * (((u.val + 1 : ℕ) : ℂ) + ((i₀.val + 1 : ℕ) : ℂ)) = 0 :=
        fun {u} hu hxu ↦
          (mul_eq_zero.mp (by linear_combination hgrad u hxu - hgrad i₀ hi₀ :
            (((u.val + 1 : ℕ) : ℂ) - ((i₀.val + 1 : ℕ) : ℂ)) *
              (c 1 + c 2 * (((u.val + 1 : ℕ) : ℂ) + ((i₀.val + 1 : ℕ) : ℂ))) = 0)).resolve_left
            (hdiff hu)
      have hs10 := hlin hi₁0 hxi₁; have hs20 := hlin hj0 hxj
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination hs20 - hs10 :
        (((j.val + 1 : ℕ) : ℂ) - ((i₁.val + 1 : ℕ) : ℂ)) * c 2 = 0)).resolve_left (hdiff hj1)
      have hc1 : c 1 = 0 := by rw [hc2, zero_mul, add_zero] at hs10; exact hs10
      have hc0 : c 0 = 0 := by have eq0 := hgrad i₀ hi₀; rw [hc1, hc2] at eq0; simpa using eq0
      fin_cases l₀ <;> exact hl₀ (by assumption)
    have hz0 := hzero 0; have hz1 := hzero 1
    simp only [ciProj222_7, Matrix.cons_val_zero, Matrix.cons_val_one, map_sum, map_mul,
      map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at hz0 hz1
    have hpair : ∀ f : Fin 7 → ℂ, (∀ j, j ≠ i₀ → j ≠ i₁ → f j = 0) →
        ∑ j : Fin 7, f j = f i₀ + f i₁ := fun f hf ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin 7))),
        Finset.sum_pair hi₁0.symm]
      intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2
    rw [hpair _ (fun j h0 h1 ↦ by rw [hrest j h0 h1, sq, zero_mul])] at hz0
    rw [hpair _ (fun j h0 h1 ↦ by rw [hrest j h0 h1, sq, mul_zero, mul_zero])] at hz1
    exact hxi₁ (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      linear_combination hz1 - ((i₀.val + 1 : ℕ) : ℂ) * hz0 :
      (((i₁.val + 1 : ℕ) : ℂ) - ((i₀.val + 1 : ℕ) : ℂ)) * x i₁ ^ 2 = 0)).resolve_left
      (hdiff hi₁0)))
  · push Not at hex; have hz0 := hzero 0
    simp only [ciProj222_7, Matrix.cons_val_zero, map_sum, map_pow, MvPolynomial.eval_X] at hz0
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [hex j hji, sq, zero_mul]) (by simp)] at hz0
    exact hi₀ (sq_eq_zero_iff.mp hz0)

/-- Calabi–Yau threefold complete intersection $(2, 2, 3)_7 = P(1, 1, 1, 1, 1, 1, 1 \mid 2, 2, 3)$
defined by $\sum_{i=0}^6 X_i^2 = 0$, $\sum_{i=0}^6 i X_i^2 = 0$, and $\sum_{i=0}^6 X_i^3 = 0$. -/
def ciProj223_7 : WeightedCompleteIntersection weightsProj7 degrees223 where
  polys := ![∑ i : Fin 7, MvPolynomial.X i ^ 2,
    ∑ i : Fin 7, MvPolynomial.C (i.val : ℂ) * MvPolynomial.X i ^ 2,
    ∑ i : Fin 7, MvPolynomial.X i ^ 3]
  isWeightedHomogeneous l := by
    fin_cases l
    · exact isWH_sum_X_pow _ 2 2 (fun i ↦ by fin_cases i <;> rfl)
    · exact isWH_sum_C_X_pow _ _ 2 2 (fun i ↦ by fin_cases i <;> rfl)
    · exact isWH_sum_X_pow _ 3 3 (fun i ↦ by fin_cases i <;> rfl)

/-- Ambient admissibility, Calabi–Yau property, and quasi-smoothness of `ciProj223_7`. -/
theorem ciProj223_7_isQuasiSmooth :
    IsAdmissibleAmbient weightsProj7 degrees223 ∧
      IsCalabiYauWCI weightsProj7 degrees223 ∧ ciProj223_7.IsQuasiSmoothOnCone := by
  refine ⟨admissible_proj (by decide) (by decide) (fun i ↦ by fin_cases i <;> rfl)
      (fun l ↦ by fin_cases l <;> decide), by decide, fun x hx hzero ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hne; push Not at hne; obtain ⟨l₀, hl₀⟩ := hne
  let S : Finset (Fin 7) := Finset.univ.filter (fun i ↦ x i ≠ 0)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hx
  have hi₁S : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
  have hS_sub : ∀ f : Fin 7 → ℂ, (∀ j, x j = 0 → f j = 0) → ∑ i ∈ S, f i = ∑ i : Fin 7, f i :=
    fun f hf ↦ Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hf j (by simpa [S] using hj)
  have hF0 : ∑ i ∈ S, x i ^ 2 = 0 := by
    rw [hS_sub _ (fun j h ↦ by simp [h])]
    simpa [ciProj223_7, map_sum, map_pow, MvPolynomial.eval_X] using hzero 0
  have hF1 : ∑ i ∈ S, (i.val : ℂ) * x i ^ 2 = 0 := by
    rw [hS_sub _ (fun j h ↦ by simp [h])]
    simpa [ciProj223_7, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      using hzero 1
  have hex2 : ∃ i₂ ∈ S, i₂ ≠ i₁ := by
    by_contra hall; push Not at hall
    rw [show S = {i₁} from Finset.ext fun j ↦ ⟨fun hj ↦ Finset.mem_singleton.mpr (hall j hj),
      fun hj ↦ (Finset.mem_singleton.mp hj).symm ▸ hi₁S⟩, Finset.sum_singleton] at hF0
    exact hi₁ (sq_eq_zero_iff.mp hF0)
  obtain ⟨i₂, hi₂S, hi₂1⟩ := hex2
  have hgrad : ∀ i ∈ S, 2 * c 0 + 2 * c 1 * (i.val : ℂ) + 3 * c 2 * x i = 0 := fun i hiS ↦ by
    have hi := congr_fun hc i
    simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      ciProj223_7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eval_pderiv_sum_X_pow, eval_pderiv_sum_C_X_pow] at hi
    exact (mul_eq_zero.mp (by
      rw [show (2 - 1 : ℕ) = 1 from rfl, show (3 - 1 : ℕ) = 2 from rfl, pow_one] at hi
      linear_combination hi :
      x i * (2 * c 0 + 2 * c 1 * (i.val : ℂ) + 3 * c 2 * x i) = 0)).resolve_left
      (Finset.mem_filter.mp hiS).2
  by_cases hc2 : c 2 = 0
  · have hg1 := hgrad i₁ hi₁S; have hg2 := hgrad i₂ hi₂S
    simp only [hc2, mul_zero, zero_mul, add_zero] at hg1 hg2
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination hg2 - hg1 :
      2 * ((i₂.val : ℂ) - (i₁.val : ℂ)) * c 1 = 0)).resolve_left (mul_ne_zero two_ne_zero
        (sub_ne_zero.mpr <| by exact_mod_cast fun h : i₂.val = i₁.val ↦ hi₂1 (Fin.ext h)))
    have hc0 : c 0 = 0 := by linear_combination (hg1 - 2 * (i₁.val : ℂ) * hc1) / 2
    fin_cases l₀ <;> exact hl₀ (by assumption)
  · let A : ℂ := -(2 * c 0) / (3 * c 2); let B : ℂ := -(2 * c 1) / (3 * c 2)
    have h3c2 : 3 * c 2 ≠ 0 := mul_ne_zero (by norm_num) hc2
    have hx_lin : ∀ i ∈ S, x i = A + B * (i.val : ℂ) := fun i hiS ↦ by
      have hg := hgrad i hiS; dsimp only [A, B]; field_simp [h3c2]; linear_combination hg
    by_cases hB : B = 0
    · have hxA : ∀ i ∈ S, x i = A := fun i hiS ↦ by rw [hx_lin i hiS, hB, zero_mul, add_zero]
      have hsumA : ∑ i ∈ S, x i ^ 2 = (S.card : ℂ) * A ^ 2 := by
        rw [Finset.sum_congr rfl fun i hiS ↦ by rw [hxA i hiS]]; simp [nsmul_eq_mul]
      rw [hF0] at hsumA
      exact (by rw [← hxA i₁ hi₁S]; exact hi₁ : A ≠ 0) (sq_eq_zero_iff.mp ((mul_eq_zero.mp
        hsumA.symm).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₁, hi₁S⟩).ne')))
    · let t : ℂ := A / B; have hB2 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
      have hxt : ∀ i ∈ S, x i = B * (t + (i.val : ℂ)) := fun i hiS ↦ by
        rw [hx_lin i hiS]; dsimp only [t]; field_simp [hB]
      have hz_sum : ∀ m : ℕ, (∑ i ∈ S, (i.val : ℂ) ^ m * x i ^ 2) = 0 →
          ∑ i ∈ S, (i.val : ℂ) ^ m * (t + (i.val : ℂ)) ^ 2 = 0 := fun m h0 ↦ by
        have hs : ∑ i ∈ S, (i.val : ℂ) ^ m * x i ^ 2 =
            B ^ 2 * ∑ i ∈ S, (i.val : ℂ) ^ m * (t + (i.val : ℂ)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hiS ↦ by rw [hxt i hiS]; ring
        rw [h0] at hs; exact (mul_eq_zero.mp hs.symm).resolve_left hB2
      have h0 := hz_sum 0 (by simpa using hF0); have h1 := hz_sum 1 (by simpa using hF1)
      have hsq_zero : ∑ i ∈ S, (t.re + (i.val : ℝ)) ^ 2 = 0 := by
        by_cases him : t.im = 0
        · have hre := congrArg Complex.re h0; rw [Complex.re_sum, Complex.zero_re] at hre
          exact (Finset.sum_congr rfl fun i _ ↦ by simp [sq, Complex.mul_re, him]).trans hre
        · have him_m : ∀ (f : Fin 7 → ℝ), (∑ i ∈ S, (f i : ℂ) * (t + (i.val : ℂ)) ^ 2) = 0 →
              ∑ i ∈ S, f i * (t.re + (i.val : ℝ)) = 0 := fun f hf ↦ by
            have h' := congrArg Complex.im hf; rw [Complex.im_sum, Complex.zero_im] at h'
            exact (mul_eq_zero.mp (show 2 * t.im * ∑ i ∈ S, f i * (t.re + (i.val : ℝ)) = 0 by
              rw [Finset.mul_sum, ← h']
              exact Finset.sum_congr rfl fun i _ ↦ by
                simp [sq, Complex.mul_im, Complex.mul_re]; ring)).resolve_left
              (mul_ne_zero two_ne_zero him)
          have hcomb : ∑ i ∈ S, (t.re + (i.val : ℝ)) ^ 2 = t.re * (∑ i ∈ S, 1 * (t.re + i.val)) +
              ∑ i ∈ S, (i.val : ℝ) * (t.re + i.val) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hcomb, him_m (fun _ ↦ 1) (by simpa using h0),
            him_m (fun i ↦ (i.val : ℝ)) (by simpa using h1)]; ring
      have hterm : ∀ i ∈ S, t.re + (i.val : ℝ) = 0 := fun i hiS ↦ sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (f := fun j : Fin 7 ↦ (t.re + (j.val : ℝ)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hiS).trans_eq hsq_zero) (sq_nonneg _))
      exact hi₂1 (Fin.ext (by exact_mod_cast (by linarith [hterm i₁ hi₁S, hterm i₂ hi₂S] :
        (i₂.val : ℝ) = (i₁.val : ℝ))))

/-! ### 2. Fano Threefold $(2, 2, 2)_7$ at Degree $1$ (Table 6) -/

section FanoThreefold222_7

private lemma ciProj222_7_ha : ∀ i : Fin 7, 1 ≤ weightsProj7 i := fun i ↦ by fin_cases i <;> decide
private lemma ciProj222_7_hk : ∀ l : Fin 3, 1 ≤ degreesK3_222 l := fun l ↦ by fin_cases l <;> decide
private lemma ciProj222_7_ha_eq : ∀ i : Fin 7, weightsProj7 i = 1 := fun i ↦ by fin_cases i <;> rfl
private lemma ciProj222_7_prod_a : (∏ i : Fin 7, (weightsProj7 i : ℂ)) = 1 := by
  simp [weightsProj7_def, Fin.prod_univ_seven]
private lemma ciProj222_7_prod_k : (∏ l : Fin 3, (degreesK3_222 l : ℂ)) = 8 := by
  simp [degreesK3_222_def, Fin.prod_univ_three]; norm_num
private lemma ciProj222_7_prod_E (x y : ℂ) :
    (∏ l : Fin 3, polyE (degreesK3_222 l) x y) = 64 * x ^ 3 * y ^ 3 * (x + y) ^ 3 := by
  simp [degreesK3_222_def, Fin.prod_univ_three, polyE_two_eq]; ring

private lemma ciProj222_7_vc_d1 (α β n₂ n₃ : ℕ) (hα : α ≤ 3) (hsel : 3 = α + β + n₂ + 2 * n₃) :
    genusZeroVirtualConst weightsProj7 degreesK3_222 α β 1 ![0, 0, n₂, n₃] =
      TauCeti.Contour.residue (fun z₀ ↦
        (64 * (z₀ + 1) ^ (n₂ + 3) * (z₀ ^ 2 + z₀ + 1) ^ n₃) / z₀ ^ (4 - α)) 0 := by
  have hsel' : firstChernCoeff weightsProj7 degreesK3_222 + ((7 : ℤ) - 3 - 2) =
      (α : ℤ) + β + ∑ p : Fin (7 - 3), ((![0, 0, n₂, n₃] : Fin 4 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) :=
    by rw [firstChernCoeff_def, Fin.sum_univ_four]
       simp [weightsProj7_def, degreesK3_222_def, Fin.sum_univ_seven, Fin.sum_univ_three]; omega
  rw [genusZeroVirtualConst_one_eq_of_sel ciProj222_7_ha hsel']
  refine TauCeti.Contour.residue_congr_nhdsNE ?_
  filter_upwards [self_mem_nhdsWithin] with z₀ hz₀; have hz₀' : z₀ ≠ 0 := hz₀
  have hpow : z₀ ^ 7 = z₀ ^ α * z₀ ^ (4 - α) * z₀ ^ 3 := by
    conv_lhs => rw [show (7 : ℕ) = α + (4 - α) + 3 by omega]
    ring
  rw [ciProj222_7_prod_a, polyQ_of_forall_eq_one ciProj222_7_ha_eq, ciProj222_7_prod_E,
    Fin.prod_univ_four, show ((2 : Fin 4) : ℕ) = 2 from rfl,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, (polyW_two_three z₀).1, (polyW_two_three z₀).2, hpow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, pow_zero, mul_one, one_mul, one_pow, div_one]
  field_simp [hz₀']; ring

/-- Degree-$1$ forward and inverse mirror maps, elliptic invariants (`-1`, `-80/3`, `16/3`),
genus-$0$ count $N^0_{1, (1, 0)} = 128$, and the Table 6 vanishing relation
$\frac{1 - 2}{24} N^0_{1, (1, 0)} + N^1_{1, (1, 0)} = 0$ for $(2, 2, 2)_7$
(Section 5.3, lines 733–788, Table 6). -/
theorem ciProj222_7_mirror_and_table6_d1 :
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 0) = 8 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 0])
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 1) = 32 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 0])
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 2) = 40 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 1])
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 2) = 56 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0])
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 3) = 80 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1])
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 3) = 112 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some 0)) = -8 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 0])
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some 1)) = -32 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2, 0])
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some 2)) = -40 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 0, 1])
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some 2)) = -56 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 3, 0])
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some 3)) = -80 / 3 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1, 1])
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some 3)) = -112 ∧
      genusOneDegreeZeroConst weightsProj7 degreesK3_222 = -1 ∧
      ellipticVirtualConst weightsProj7 degreesK3_222 1 ![0, 0, 1, 0] = -80 / 3 ∧
      mirrorGWOne weightsProj7 degreesK3_222 (by omega) 1 ![0, 0, 1, 0] = 16 / 3 ∧
      mirrorGWZero weightsProj7 degreesK3_222 (by omega) 2 1 1 0 = 128 ∧
      (((1 : ℂ) - 2) / 24) * mirrorGWZero weightsProj7 degreesK3_222 (by omega) 2 1 1 0 +
        mirrorGWOne weightsProj7 degreesK3_222 (by omega) 1 ![0, 0, 1, 0] = 0 := by
  have hz0 : (![0, 0, 0, 0] : Fin 4 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  have hfc : ∀ (p : Fin (7 - 3)) (a b : ℕ) (vc val : ℂ),
      genusZeroVirtualConst weightsProj7 degreesK3_222 (7 - 3 - 1 - p.val) 0 1 ![0, 0, a, b] = vc →
      vc / (8 * ((a.factorial * b.factorial : ℕ) : ℂ)) = val →
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, a, b])
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) p) = val :=
    fun p a b vc val hv h ↦ mirrorCoordSeries_coeff_of_genusZero _ p
      (fun q hq ↦ by fin_cases q <;> [rfl; rfl; simp at hq; simp at hq]) hv
      (by rw [ciProj222_7_prod_a, ciProj222_7_prod_k, multiFactorial_def, Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, one_mul,
            Nat.cast_mul]
          have ha0 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hb0 : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [Nat.cast_mul] at h; rw [← h]; field_simp [ha0, hb0])
  have hv0 : genusZeroVirtualConst weightsProj7 degreesK3_222 3 0 1 0 = 64 := by
    rw [← hz0, ciProj222_7_vc_d1 3 0 0 0 (by decide) rfl]
    exact res_poly0 64 (fun z ↦ 64 * z ^ 2 + 192 * z + 192) (by fun_prop) (fun _ ↦ by ring)
  have hv1 : genusZeroVirtualConst weightsProj7 degreesK3_222 2 0 1 ![0, 0, 1, 0] = 256 := by
    rw [ciProj222_7_vc_d1 2 0 1 0 (by decide) rfl]
    exact res_poly1 64 256 (fun z ↦ 64 * z ^ 2 + 256 * z + 384) (by fun_prop) (fun _ ↦ by ring)
  have hf0 : MvPowerSeries.coeff (mirrorExponent 1 0)
      (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) 0) = 8 := by
    rw [← hz0]; exact hfc 0 0 0 64 8 (by rw [hz0]; exact hv0) (by norm_num)
  have hf1 := hfc 1 1 0 256 32 hv1 (by norm_num)
  have hf2a := hfc 2 2 0 640 40 (by
    change genusZeroVirtualConst weightsProj7 degreesK3_222 1 0 1 ![0, 0, 2, 0] = 640
    rw [ciProj222_7_vc_d1 1 0 2 0 (by decide) rfl]
    exact res_poly2 64 320 640 (fun z ↦ 64 * z ^ 2 + 320 * z + 640) (by fun_prop) (fun _ ↦ by ring))
    (by norm_num)
  have hf2b := hfc 2 0 1 448 56 (by
    change genusZeroVirtualConst weightsProj7 degreesK3_222 1 0 1 ![0, 0, 0, 1] = 448
    rw [ciProj222_7_vc_d1 1 0 0 1 (by decide) rfl]
    exact res_poly2 64 256 448 (fun z ↦ 64 * z ^ 2 + 256 * z + 448) (by fun_prop) (fun _ ↦ by ring))
    (by norm_num)
  have hf3a := hfc 3 3 0 1280 (80 / 3) (by
    change genusZeroVirtualConst weightsProj7 degreesK3_222 0 0 1 ![0, 0, 3, 0] = 1280
    rw [ciProj222_7_vc_d1 0 0 3 0 (by decide) rfl]
    exact res_poly3 64 384 960 1280 (fun z ↦ 64 * z ^ 2 + 384 * z + 960) (by fun_prop)
      (fun _ ↦ by ring)) (by norm_num)
  have hf3b := hfc 3 1 1 896 112 (by
    change genusZeroVirtualConst weightsProj7 degreesK3_222 0 0 1 ![0, 0, 1, 1] = 896
    rw [ciProj222_7_vc_d1 0 0 1 1 (by decide) rfl]
    exact res_poly3 64 320 704 896 (fun z ↦ 64 * z ^ 2 + 320 * z + 704) (by fun_prop)
      (fun _ ↦ by ring)) (by norm_num)
  have hinv : ∀ (p : Fin 4) (n : Fin 4 → ℕ) (v : ℂ),
      MvPowerSeries.coeff (mirrorExponent 1 n)
        (mirrorCoordSeries weightsProj7 degreesK3_222 (by omega) p) = v →
      MvPowerSeries.coeff (mirrorExponent 1 n)
        (mirrorInvSubstMap weightsProj7 degreesK3_222 (by omega) (some p)) = -v := fun p n v h ↦ by
    rw [coeff_mirrorInvSubstMap_some_of_none_eq_one _ _ (by omega) ciProj222_7_ha ciProj222_7_hk p
      (mirrorExponent_none 1 n), h]
  have hc0 : genusOneDegreeZeroConst weightsProj7 degreesK3_222 = -1 := by
    rw [genusOneDegreeZeroConst_def, show 7 - 3 - 2 = 2 by rfl, chernCoeff_two,
      chernPowerDiff_apply, chernPowerDiff_apply]
    simp [weightsProj7_def, degreesK3_222_def, Fin.prod_univ_seven, Fin.prod_univ_three,
      Fin.sum_univ_seven, Fin.sum_univ_three]; norm_num
  have hel1 : ellipticVirtualConst weightsProj7 degreesK3_222 1 ![0, 0, 1, 0] = -80 / 3 := by
    have hsel1 : SatisfiesGWSelectionRule weightsProj7 degreesK3_222 1 1 ![0, 0, 1, 0] := by
      rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def, Fin.sum_univ_four]
      simp [weightsProj7_def, degreesK3_222_def, Fin.sum_univ_seven, Fin.sum_univ_three]
    have hc3 : chernCoeff weightsProj7 degreesK3_222 3 = -3 := by
      rw [chernCoeff_three, chernPowerDiff_apply, chernPowerDiff_apply, chernPowerDiff_apply]
      simp [weightsProj7_def, degreesK3_222_def, Fin.sum_univ_seven, Fin.sum_univ_three]; norm_num
    rw [ellipticVirtualConst_one_closed_eq (by decide) ciProj222_7_ha ciProj222_7_hk rfl hsel1,
      resTypeIV_eq _ _ le_rfl ciProj222_7_ha ciProj222_7_hk, ite_eq_left hsel1,
      show 7 - 3 - 1 = 3 by rfl, hc3, ciProj222_7_prod_a, symmetricFactorR_def]
    simp [weightsProj7_def, degreesK3_222_def, Fin.prod_univ_seven, Fin.sum_univ_seven,
      Fin.prod_univ_three, Fin.sum_univ_three, Fin.prod_univ_four]; norm_num
  have hgw1 : mirrorGWOne weightsProj7 degreesK3_222 (by omega) 1 ![0, 0, 1, 0] = 16 / 3 := by
    rw [mirrorGWOne_one_eq _ _ (by omega) ciProj222_7_ha ciProj222_7_hk rfl rfl, hel1, hc0,
      ciProj222_7_prod_a, ciProj222_7_prod_k, show 7 - 3 - 2 = 2 by rfl, hv1]; norm_num
  have hgw0 : mirrorGWZero weightsProj7 degreesK3_222 (by omega) 2 1 1 0 = 128 := by
    rw [mirrorGWZero_one_eq_of_le _ _ (by omega) ciProj222_7_ha ciProj222_7_hk (by decide) rfl rfl,
      show genusZeroVirtualConst weightsProj7 degreesK3_222 2 1 1 0 = 192 by
        rw [← hz0, ciProj222_7_vc_d1 2 1 0 0 (by decide) rfl]
        exact res_poly1 64 192 (fun z ↦ 64 * z + 192) (by fun_prop) (fun _ ↦ by ring),
      hv0]; norm_num
  exact ⟨hf0, hf1, hf2a, hf2b, hf3a, hf3b, hinv 0 0 8 hf0, hinv 1 _ 32 hf1, hinv 2 _ 40 hf2a,
    hinv 2 _ 56 hf2b, by simpa [neg_div] using hinv 3 _ (80 / 3) hf3a, hinv 3 _ 112 hf3b,
    hc0, hel1, hgw1, hgw0, by rw [hgw0, hgw1]; norm_num⟩

end FanoThreefold222_7

/-! ### 3. Calabi–Yau Threefold $(2, 2, 3)_7$ up to Degree $2$ (Table 7) -/

section CalabiYauThreefold223_7

private lemma ciProj223_7_hk : ∀ l : Fin 3, 1 ≤ degrees223 l := fun l ↦ by fin_cases l <;> decide
private lemma ciProj223_7_prod_k : (∏ l : Fin 3, (degrees223 l : ℂ)) = 12 := by
  simp [degrees223_def, Fin.prod_univ_three]; norm_num
private lemma ciProj223_7_prod_E (x y : ℂ) :
    (∏ l : Fin 3, polyE (degrees223 l) x y) =
      144 * x ^ 3 * y ^ 3 * (x + y) ^ 2 * (x + 2 * y) * (2 * x + y) := by
  simp [degrees223_def, Fin.prod_univ_three, polyE_two_eq, polyE_three_eq]; ring
private lemma prod_k_z_223 (z : ℂ) : (∏ l : Fin 3, (degrees223 l : ℂ) * z) = 12 * z ^ 3 := by
  simp [degrees223_def, Fin.prod_univ_three]; ring

private lemma ciProj223_7_g0_d2_integrand (α β : ℕ) (hd : 1 ≤ 2) (z₀ z₁ : ℂ) (hz₁ : z₁ ≠ 0) :
    genusZeroIntegrand weightsProj7 degrees223 α β 2 hd 0 z₀ ![z₁, 1] =
      (1728 * (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1) * z₀ ^ α *
          (z₀ + z₁) ^ 2 * (z₀ + 2 * z₁) * (2 * z₀ + z₁)) /
        (z₀ ^ 4 * z₁ ^ 4 * (2 * z₁ - 1 - z₀)) := by
  rw [seqChainResidue_two_genusZeroIntegrand_apply, ciProj222_7_prod_a,
    polyQ_of_forall_eq_one ciProj222_7_ha_eq, polyQ_of_forall_eq_one ciProj222_7_ha_eq,
    ciProj223_7_prod_E, ciProj223_7_prod_E, prod_k_z_223]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow, div_one]
  by_cases hz₀ : z₀ = 0; · subst hz₀; simp
  · by_cases hprop : 2 * z₁ - 1 - z₀ = 0
    · have hprop' : 2 * z₁ - z₀ - 1 = 0 := by linear_combination hprop
      simp [hprop, hprop']
    · have hprop' : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hprop (by linear_combination h)
      field_simp [hz₀, hz₁, hprop, hprop']; ring

/-- Forward and inverse mirror maps, B-model and A-model genus-$1$ invariants, and Table 7
rational and elliptic curve counts ($n_1 = 720$, $n_2 = 22428$, $m_1 = 0$, $m_2 = 0$) up to
degree $2$ for $(2, 2, 3)_7$ (Section 5.3, lines 790–821, Table 7). -/
theorem ciProj223_7_mirror_and_table7_d2 :
    let hmN : 3 + 2 ≤ 7 := by decide
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries weightsProj7 degrees223 (by omega) 1) = 108 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorCoordSeries weightsProj7 degrees223 (by omega) 1) = 14202 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorInvSubstMap weightsProj7 degrees223 hmN (some 1)) = -108 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorInvSubstMap weightsProj7 degrees223 hmN (some 1)) = -2538 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorInvSubstMap weightsProj7 degrees223 hmN none) = -108 ∧
      genusOneDegreeZeroConst weightsProj7 degrees223 = -5 / 2 ∧
      ellipticVirtualConst weightsProj7 degrees223 1 0 = -210 ∧
      ellipticVirtualConst weightsProj7 degrees223 2 0 = -27126 ∧
      mirrorGWOne weightsProj7 degrees223 hmN 1 0 = 60 ∧
      mirrorGWOne weightsProj7 degrees223 hmN 2 0 = 1899 ∧
      mirrorRationalCurveCount weightsProj7 degrees223 hmN 1 = 720 ∧
      mirrorRationalCurveCount weightsProj7 degrees223 hmN 2 = 22428 ∧
      mirrorEllipticCurveCount weightsProj7 degrees223 hmN 1 = 0 ∧
      mirrorEllipticCurveCount weightsProj7 degrees223 hmN 2 = 0 := by
  have hcy : IsCalabiYauWCI weightsProj7 degrees223 := by decide
  have hQ : ∀ x y : ℂ, polyQ weightsProj7 x y = 1 := polyQ_of_forall_eq_one ciProj222_7_ha_eq
  have hsel_g0 : ∀ α β d : ℕ, α + β = 2 →
      firstChernCoeff weightsProj7 degrees223 * (d : ℤ) + ((7 : ℤ) - 3 - 2) =
        (α : ℤ) + β + ∑ p : Fin (7 - 3), ((0 : Fin 4 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) :=
    fun _ _ _ _ ↦ by rw [(firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp; omega
  have hg1_eq : ∀ α β : ℕ, α + β = 2 →
      genusZeroVirtualConst weightsProj7 degrees223 α β 1 0 = TauCeti.Contour.residue
        (fun z₀ : ℂ ↦ 144 * (z₀ + 1) ^ 2 * (z₀ + 2) * (2 * z₀ + 1) / z₀ ^ (4 - α)) 0 :=
    fun α β hab ↦ by
      rw [genusZeroVirtualConst_one_eq_of_sel ciProj222_7_ha (by simpa using hsel_g0 α β 1 hab)]
      refine TauCeti.Contour.residue_congr_nhdsNE ?_
      filter_upwards [self_mem_nhdsWithin] with z₀ hz₀; have hz₀' : z₀ ≠ 0 := hz₀
      have hpow : z₀ ^ 7 = z₀ ^ α * z₀ ^ (4 - α) * z₀ ^ 3 := by
        conv_lhs => rw [show (7 : ℕ) = α + (4 - α) + 3 by omega]
        ring
      rw [ciProj222_7_prod_a, hQ, ciProj223_7_prod_E, hpow]
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow, div_one]
      field_simp [hz₀']
  have hg1_20 : genusZeroVirtualConst weightsProj7 degrees223 2 0 1 0 = 1296 := by
    rw [hg1_eq 2 0 rfl]
    exact res_poly1 288 1296 (fun z ↦ 288 * z ^ 2 + 1296 * z + 2016) (by fun_prop) (fun _ ↦ by ring)
  have hg1_11 : genusZeroVirtualConst weightsProj7 degrees223 1 1 1 0 = 2016 := by
    rw [hg1_eq 1 1 rfl]
    exact res_poly2 288 1296 2016 (fun z ↦ 288 * z + 1296) (by fun_prop) (fun _ ↦ by ring)
  have hg2_20 : genusZeroVirtualConst weightsProj7 degrees223 2 0 2 0 = 170424 := by
    rw [genusZeroVirtualConst_two_eq_of_sel ciProj222_7_ha (hsel_g0 2 0 2 rfl)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦
        1728 * (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1) * (20 * z₁ - 9) / (z₁ * (2 * z₁ - 1) ^ 2))
      (r₁ := -31104) (r₂ := 201528) (fun z₁ hz₁ hu ↦ ?_)
      (res_sp_eq (fun t ↦ 1728 * (t + 1) ^ 2 * (t + 2) * (2 * t + 1) * (20 * t - 9))
        (fun t ↦ (2 * t - 1) ^ 2) 0 (-31104))
      (bez1 (fun t ↦ 3456 * (t + 3 / 2) ^ 2 * (t + 5 / 2) * (t + 1) * (20 * t + 1))
        (fun t ↦ 4 * t + 2) (fun t ↦ 69120 * t ^ 3 + 452736 * t ^ 2 + 1076544 * t + 309312)
        9720 201528 (1 / 2))
    let C₁ : ℂ := 1728 * (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1)
    rw [res_sub2 (2 * C₁) (9 * C₁ / z₁) (2 * z₁ - 1)
      (fun z₀ ↦ C₁ * (2 * z₀ ^ 2 + 9 * z₀ * z₁ + 14 * z₁ ^ 2) / z₁ ^ 4) hu fun z₀ hz₀ hsub ↦ by
        rw [ciProj223_7_g0_d2_integrand 2 0 _ z₀ z₁ hz₁]; dsimp only [C₁]
        field_simp [hz₀, hz₁, hsub]; ring]
    dsimp only [C₁]; field_simp [hz₁, hu]; ring
  have hg2_11 : genusZeroVirtualConst weightsProj7 degrees223 1 1 2 0 = 338256 := by
    rw [genusZeroVirtualConst_two_eq_of_sel ciProj222_7_ha (hsel_g0 1 1 2 rfl)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦
        1728 * (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1) * (76 * z₁ ^ 2 - 65 * z₁ + 14) /
          (z₁ ^ 2 * (2 * z₁ - 1) ^ 3)) (r₁ := -283392) (r₂ := 621648) (fun z₁ hz₁ hu ↦ ?_)
      (bez1 (fun t ↦ 1728 * (t + 1) ^ 2 * (t + 2) * (2 * t + 1) * (76 * t ^ 2 - 65 * t + 14))
        (fun t ↦ (2 * t - 1) ^ 3)
        (fun t ↦ 262656 * t ^ 4 + 957312 * t ^ 3 + 3143232 * t ^ 2 - 3186432 * t + 710208)
        (-48384) (-283392) 0)
      (bez2 (fun t ↦ 1728 * (t + 3 / 2) ^ 2 * (t + 5 / 2) * (t + 1) * (152 * t ^ 2 + 22 * t + 1))
        (fun t ↦ 2 * (2 * t + 1) ^ 2)
        (fun t ↦ 262656 * t ^ 3 + 1745280 * t ^ 2 - 718848 * t - 1149984) 4860 100764 621648
        (1 / 2))
    let C₁ : ℂ := 1728 * (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1)
    rw [res_sub3 (2 * C₁) (9 * C₁ / z₁) (14 * C₁ / z₁ ^ 2) (2 * z₁ - 1)
      (fun z₀ ↦ C₁ * (2 * z₀ + 9 * z₁) / z₁ ^ 4) hu fun z₀ hz₀ hsub ↦ by
        rw [ciProj223_7_g0_d2_integrand 1 1 _ z₀ z₁ hz₁]; dsimp only [C₁]
        field_simp [hz₀, hz₁, hsub]; ring]
    dsimp only [C₁]; field_simp [hz₁, hu]; ring
  have hc0 : genusOneDegreeZeroConst weightsProj7 degrees223 = -5 / 2 := by
    rw [genusOneDegreeZeroConst_def, show 7 - 3 - 2 = 2 by rfl, chernCoeff_two,
      chernPowerDiff_apply, chernPowerDiff_apply]
    simp [weightsProj7_def, degrees223_def, Fin.prod_univ_seven, Fin.prod_univ_three,
      Fin.sum_univ_seven, Fin.sum_univ_three]; norm_num
  have hc3 : chernCoeff weightsProj7 degrees223 3 = -12 := by
    rw [chernCoeff_three_of_isCalabiYau hcy]
    simp [weightsProj7_def, degrees223_def, Fin.sum_univ_seven, Fin.sum_univ_three]; norm_num
  have hsel : ∀ d : ℕ, SatisfiesGWSelectionRule weightsProj7 degrees223 1 d 0 := fun _ ↦ by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hel1 : ellipticVirtualConst weightsProj7 degrees223 1 0 = -210 := by
    rw [ellipticVirtualConst_one_closed_eq (by decide) ciProj222_7_ha ciProj223_7_hk rfl (hsel 1),
      resTypeIV_eq _ _ le_rfl ciProj222_7_ha ciProj223_7_hk, ite_eq_left (hsel 1),
      show 7 - 3 - 1 = 3 by rfl, hc3, ciProj222_7_prod_a, symmetricFactorR_def]
    simp [weightsProj7_def, degrees223_def, Fin.prod_univ_seven, Fin.sum_univ_seven,
      Fin.prod_univ_three, Fin.sum_univ_three]; norm_num
  have htop : ∀ z : ℂ, topChernPoly weightsProj7 degrees223 z = -12 * z ^ 3 := fun z ↦ by
    rw [topChernPoly_def, show 7 - 3 - 1 = 3 by rfl, hc3]; norm_num
  have hI2 : resTypeI weightsProj7 degrees223 2 0 (Nat.Partition.indiscrete 2) = -15984 := by
    rw [resTypeI_two_indiscrete_eq_of_sel (by decide) ciProj222_7_ha (hsel 2)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦ -1728 * (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1) / (z₁ * (2 * z₁ - 1)))
      (r₁ := 3456) (r₂ := -19440) (fun z₁ hz₁ hu ↦ ?_)
      (res_sp_eq (fun t ↦ -1728 * (t + 1) ^ 2 * (t + 2) * (2 * t + 1)) (fun t ↦ 2 * t - 1) 0 3456)
      (res_sp_eq (fun t ↦ -3456 * (t + 3 / 2) ^ 2 * (t + 5 / 2) * (t + 1)) (fun t ↦ 2 * t + 1)
        (1 / 2) (-19440))
    refine res_zero_sp_ne2
      (fun z₀ ↦ -864 * (z₀ + z₁) ^ 2 * (z₀ + 2 * z₁) * (2 * z₀ + z₁) *
        (z₁ + 1) ^ 2 * (z₁ + 2) * (2 * z₁ + 1))
      (fun z₀ ↦ z₁ ^ 4 * (z₁ - z₀) * (2 * z₁ - 1 - z₀)) hz₁ hu (by simp [hz₁, hu])
      (by field_simp [hz₁, hu]; ring) fun z₀ hz₀ hs1 hs2 ↦ ?_
    have hs2' : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hs2 (by linear_combination h)
    rw [htop, ciProj222_7_prod_a, hQ, hQ, ciProj223_7_prod_E, ciProj223_7_prod_E, prod_k_z_223]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow]
    field_simp [hz₀, hz₁, hs1, hs2']; ring
  have hI11 : resTypeI weightsProj7 degrees223 2 0 part11 = -1728 := by
    rw [resTypeI_two_part11_eq_of_sel (by decide) ciProj222_7_ha (hsel 2)]
    refine (TauCeti.Contour.residue_congr_nhdsNE (g := fun z₁ ↦ -1728 / z₁) ?_).trans
      (res_poly0 (-1728) (fun _ ↦ 0) (by fun_prop) (fun _ ↦ by simp))
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁; have hz₁' : z₁ ≠ 0 := hz₁
    refine res_zero_sp_ne2
      (fun z₀ ↦ -432 * (z₀ + z₁) ^ 2 * (z₀ + 2 * z₁) * (2 * z₀ + z₁) *
        (z₀ + 1) ^ 2 * (z₀ + 2) * (2 * z₀ + 1))
      (fun z₀ ↦ z₁ ^ 4 * (z₁ - z₀) * (1 - z₀)) hz₁' one_ne_zero (by simp [hz₁'])
      (by field_simp [hz₁']; ring) fun z₀ hz₀ hs1 hs2 ↦ ?_
    rw [htop, ciProj222_7_prod_a, hQ, hQ, ciProj223_7_prod_E, ciProj223_7_prod_E, prod_k_z_223]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow]
    field_simp [hz₀, hz₁', hs1, hs2]; ring
  have hII : resTypeII weightsProj7 degrees223 2 0 = -6174 := by
    rw [resTypeII_two_eq_of_sel ciProj222_7_ha (hsel 2)]
    refine residue_sum_pts zero_ne_one
      (h := fun z₀ : ℂ ↦ -9 * (z₀ + 1) ^ 4 * (z₀ + 2) ^ 2 * (2 * z₀ + 1) ^ 2 /
        (z₀ ^ 4 * (z₀ - 1) ^ 2)) (r₁ := -6174) (r₂ := 0) (fun z₀ hz₀ hz1 ↦ ?_)
      (bez3 (fun t ↦ -9 * (t + 1) ^ 4 * (t + 2) ^ 2 * (2 * t + 1) ^ 2) (fun t ↦ (t - 1) ^ 2)
        (fun t ↦ -36 * t ^ 4 - 324 * t ^ 3 - 1233 * t ^ 2 + 3582 * t - 13653)
        (-36) (-396) (-1989) (-6174) 0)
      (bez1 (fun t ↦ -9 * (t + 2) ^ 4 * (t + 3) ^ 2 * (2 * t + 3) ^ 2) (fun t ↦ (t + 1) ^ 4)
        (fun t ↦ -36 * t ^ 6 - 612 * t ^ 5 - 4509 * t ^ 4 - 18810 * t ^ 3 -
          36945 * t ^ 2 - 33048 * t - 11016) (-11664) 0 1)
    rw [seqLoopResidue_two_integrandTypeII_apply, ciProj222_7_prod_a, hQ, hQ,
      ciProj223_7_prod_E, ciProj223_7_prod_E, prod_k_z_223, prod_k_z_223]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow, div_one]
    have hsub : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [show 2 * z₀ - 1 - 1 = 2 * (z₀ - 1) by ring, show 2 - z₀ - z₀ = -2 * (z₀ - 1) by ring]
    field_simp [hz₀, hsub]; ring
  have hIV : resTypeIV weightsProj7 degrees223 2 0 = -3240 := by
    rw [resTypeIV_eq _ _ (by decide) ciProj222_7_ha ciProj223_7_hk, ite_eq_left (hsel 2),
      ciProj222_7_prod_a, symmetricFactorR_def]
    simp [weightsProj7_def, degrees223_def, Fin.prod_univ_seven, Fin.sum_univ_seven,
      Fin.prod_univ_three, Fin.sum_univ_three]; norm_num
  have hel2 : ellipticVirtualConst weightsProj7 degrees223 2 0 = -27126 := by
    rw [ellipticVirtualConst_of_isCalabiYau hcy (by decide) (by decide) ciProj222_7_ha
      ciProj223_7_hk (by decide), sum_partition_two, hI2, hI11, hII, hIV]; norm_num
  have hfc : ∀ (d : ℕ) (vc val : ℂ), genusZeroVirtualConst weightsProj7 degrees223 2 0 d 0 = vc →
      vc / 12 = val → MvPowerSeries.coeff (mirrorExponent d 0)
        (mirrorCoordSeries weightsProj7 degrees223 (by omega) 1) = val := fun d vc val hv h ↦
    mirrorCoordSeries_coeff_of_genusZero _ 1 (fun _ _ ↦ rfl) hv
      (by rw [ciProj222_7_prod_a, ciProj223_7_prod_k, multiFactorial_def]
          simp only [Nat.factorial_zero, Finset.prod_const_one, Nat.cast_one]
          rw [← h]; ring)
  have hc1_fwd := hfc 1 1296 108 hg1_20 (by norm_num)
  have hc2_fwd := hfc 2 170424 14202 hg2_20 (by norm_num)
  have hgw1_1 : mirrorGWOne weightsProj7 degrees223 (by omega) 1 0 = 60 := by
    rw [mirrorGWOne_one_eq _ _ (by omega) ciProj222_7_ha ciProj223_7_hk rfl rfl, hel1, hc0,
      ciProj222_7_prod_a, ciProj223_7_prod_k, show 7 - 3 - 2 = 2 by rfl, hg1_20]; norm_num
  have hgw0_1 : mirrorGWZero weightsProj7 degrees223 (by omega) 1 1 1 0 = 720 := by
    rw [mirrorGWZero_one_eq_of_le _ _ (by omega) ciProj222_7_ha ciProj223_7_hk (by decide) rfl rfl,
      hg1_11, hg1_20]; norm_num
  rcases calabiYau_small_mirror_d2 (by omega) hcy ciProj222_7_ha ciProj223_7_hk hc1_fwd hc2_fwd
    hel1 hel2 with ⟨hnone2, hsome2, hgw1_2, hgw0_2_fn⟩
  have hgw0_2 := hgw0_2_fn rfl
  rw [hg2_11, hg1_11, ciProj222_7_prod_a, ciProj223_7_prod_k] at hgw0_2
  rw [hc0] at hgw1_2; norm_num at hnone2 hsome2 hgw1_2 hgw0_2
  have hn1 : mirrorRationalCurveCount weightsProj7 degrees223 (by omega) 1 = 720 := by
    rw [mirrorRationalCurveCount_one, hgw0_1]
  have hn2 : mirrorRationalCurveCount weightsProj7 degrees223 (by omega) 2 = 22428 := by
    rw [mirrorRationalCurveCount_two, hgw0_2, hgw0_1]; norm_num
  have hm1 : mirrorEllipticCurveCount weightsProj7 degrees223 (by omega) 1 = 0 := by
    rw [mirrorEllipticCurveCount_one, hgw1_1, hn1]; norm_num
  exact ⟨hc1_fwd, hc2_fwd,
    by rw [coeff_mirrorInvSubstMap_some_of_none_eq_one _ _ (by omega) ciProj222_7_ha ciProj223_7_hk
        1 (mirrorExponent_none 1 0), hc1_fwd],
    hsome2, hnone2, hc0, hel1, hel2, hgw1_1, hgw1_2, hn1, hn2, hm1,
    by rw [mirrorEllipticCurveCount_two, hgw1_2, hn2, hm1, hn1]; norm_num⟩

end CalabiYauThreefold223_7

end

end Papers.arxiv_2504_14273

end
