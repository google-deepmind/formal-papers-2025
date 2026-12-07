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
# Projective Surface Complete Intersection Examples (Section 5.3)

Formalizes under standard Lean axioms the projective surface complete intersection examples of
Section 5.3 of M. Jinzenji and K. Kuwata, *"Elliptic Virtual Structure Constants and Gromov–Witten
Invariants for Complete Intersections in Weighted Projective Space"*, `arXiv:2504.14273v5`,
SIGMA 22 (2026), 023 (`sigma26-023.tex`, lines 684–732):

- **Explicit quasi-smooth surface models**: `ciProj22_5` ($(2, 2)_5$) and `k3Proj222_6`
  ($(2, 2, 2)_6$).
- **$(2, 2)_5$ up to $d = 2$ (lines 684–722, Table 5)**: `ciProj22_5_forward_mirror_d2`,
  `ciProj22_5_elliptic_d2`, `ciProj22_5_mirror_and_table5_d2` ($N_1^0 = 16$, $N_2^0 = 40$,
  $F_1^A = 0$ at $d = 1, 2$).
- **$(2, 2, 2)_6$ up to $d = 2$ (lines 724–732)**: `k3Proj222_6_mirror_d2` (mirror maps $24$,
  $564$, $-24$, $12$ and genus-$1$ vanishing up to $d = 2$).

The projective threefold examples $(2, 2, 2)_7$ and $(2, 2, 3)_7$ of Section 5.3 are formalized in
`Papers.arxiv_2504_14273.ProjectiveCompleteIntersectionThreefolds`.
-/

public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Weights, Degrees, Residue & Polynomial Helpers, and Surface Models -/

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Projective weights $(1, 1, 1, 1, 1)$ of $\mathbb{CP}^4 = P(1, 1, 1, 1, 1)$. -/
def weightsProj5 : Fin 5 → ℕ := ![1, 1, 1, 1, 1]
theorem weightsProj5_def : weightsProj5 = ![1, 1, 1, 1, 1] := by rfl

/-- Complete intersection degrees $(2, 2)$ of codimension $2$. -/
def degrees22 : Fin 2 → ℕ := ![2, 2]
theorem degrees22_def : degrees22 = ![2, 2] := by rfl

private lemma polyE_two_eq (x y : ℂ) : polyE 2 x y = 4 * x * y * (x + y) := by
  rw [polyE_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]; norm_num; ring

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

private lemma res_sub1 {f : ℂ → ℂ} (a₀ u : ℂ) (H : ℂ → ℂ) (hu : u ≠ 0)
    (hf : ∀ z₀ : ℂ, z₀ ≠ 0 → u - z₀ ≠ 0 → f z₀ = (a₀ + z₀ * H z₀) / (z₀ * (u - z₀)))
    (hH : AnalyticAt ℂ H 0 := by fun_prop) : TauCeti.Contour.residue f 0 = a₀ / u :=
  residue_div_pow_mul_const_sub_one a₀ u hu hH (eventually_ne_sub hu hf)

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

private lemma res_loop_surface_quadric :
    TauCeti.Contour.residue (fun z₀ : ℂ ↦ -4 * (z₀ + 1) ^ 6 / (z₀ ^ 3 * (z₀ - 1) ^ 2)) 0 +
      TauCeti.Contour.residue (fun z₀ : ℂ ↦ -4 * (z₀ + 1) ^ 6 / (z₀ ^ 3 * (z₀ - 1) ^ 2)) 1 =
      -120 :=
  residue_sum_pts zero_ne_one (fun _ _ _ ↦ rfl)
    (bez2 (fun t ↦ -4 * (t + 1) ^ 6) (fun t ↦ (t - 1) ^ 2)
      (fun t ↦ -288 + 60 * t - 24 * t ^ 2 - 4 * t ^ 3) (-4) (-32) (-120) 0)
    (bez1 (fun t ↦ -4 * (t + 2) ^ 6) (fun t ↦ (t + 1) ^ 3)
      (fun t ↦ -192 - 384 * t - 240 * t ^ 2 - 48 * t ^ 3 - 4 * t ^ 4) (-256) 0 1)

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

/-- Fano surface complete intersection $(2, 2)_5 = P(1, 1, 1, 1, 1 \mid 2, 2)$ defined by
$\sum_{i=0}^4 X_i^2 = 0$ and $\sum_{i=0}^4 (i + 1) X_i^2 = 0$. -/
def ciProj22_5 : WeightedCompleteIntersection weightsProj5 degrees22 where
  polys := ![∑ i : Fin 5, MvPolynomial.X i ^ 2,
    ∑ i : Fin 5, MvPolynomial.C ((i.val + 1 : ℕ) : ℂ) * MvPolynomial.X i ^ 2]
  isWeightedHomogeneous l := by
    fin_cases l
    · exact isWH_sum_X_pow weightsProj5 2 2 (fun i ↦ by fin_cases i <;> rfl)
    · exact isWH_sum_C_X_pow weightsProj5 _ 2 2 (fun i ↦ by fin_cases i <;> rfl)

/-- Ambient admissibility, Fano property, and quasi-smoothness of `ciProj22_5`. -/
theorem ciProj22_5_isQuasiSmooth :
    IsAdmissibleAmbient weightsProj5 degrees22 ∧
      IsFanoWCI weightsProj5 degrees22 ∧ ciProj22_5.IsQuasiSmoothOnCone := by
  refine ⟨admissible_proj (by decide) (by decide) (fun i ↦ by fin_cases i <;> rfl)
      (fun l ↦ by fin_cases l <;> decide), by decide, fun x hx hzero ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hne; push Not at hne; obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hgrad : ∀ i : Fin 5, x i ≠ 0 → c 0 + c 1 * ((i.val + 1 : ℕ) : ℂ) = 0 := fun i hxi ↦ by
    have hi := congr_fun hc i
    simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      ciProj22_5, Matrix.cons_val_zero, Matrix.cons_val_one, eval_pderiv_sum_X_pow,
      eval_pderiv_sum_C_X_pow] at hi
    exact (mul_eq_zero.mp (by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hi
      linear_combination hi : (2 * x i) * (c 0 + c 1 * ((i.val + 1 : ℕ) : ℂ)) = 0)).resolve_left
      (mul_ne_zero two_ne_zero hxi)
  have huniq : ∀ j : Fin 5, j ≠ i₀ → x j = 0 := fun j hji ↦ by
    by_contra hxj; have h0 := hgrad i₀ hi₀; have hj := hgrad j hxj
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination hj - h0 :
      (((j.val + 1 : ℕ) : ℂ) - ((i₀.val + 1 : ℕ) : ℂ)) * c 1 = 0)).resolve_left
        (sub_ne_zero.mpr <| by
          exact_mod_cast fun h : j.val + 1 = i₀.val + 1 ↦ hji (Fin.ext (by omega)))
    have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at h0; exact h0
    fin_cases l₀ <;> exact hl₀ (by assumption)
  have hz0 := hzero 0
  simp only [ciProj22_5, Matrix.cons_val_zero, map_sum, map_pow, MvPolynomial.eval_X] at hz0
  rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [huniq j hji, sq, zero_mul]) (by simp)] at hz0
  exact hi₀ (sq_eq_zero_iff.mp hz0)

private def quadricTripleWCI {N : ℕ} (a : Fin N → ℕ) (ha : ∀ i, a i = 1) :
    WeightedCompleteIntersection a degreesK3_222 where
  polys := ![∑ i : Fin N, MvPolynomial.X i ^ 2,
    ∑ i : Fin N, MvPolynomial.C ((i.val + 1 : ℕ) : ℂ) * MvPolynomial.X i ^ 2,
    ∑ i : Fin N, MvPolynomial.C (((i.val + 1) ^ 2 : ℕ) : ℂ) * MvPolynomial.X i ^ 2]
  isWeightedHomogeneous l := by
    fin_cases l
    · exact isWH_sum_X_pow a 2 2 (fun i ↦ by rw [ha i, mul_one])
    · exact isWH_sum_C_X_pow a _ 2 2 (fun i ↦ by rw [ha i, mul_one])
    · exact isWH_sum_C_X_pow a _ 2 2 (fun i ↦ by rw [ha i, mul_one])

private lemma quadricTriple_isQuasiSmooth {N : ℕ} {a : Fin N → ℕ} (ha : ∀ i, a i = 1) :
    (quadricTripleWCI a ha).IsQuasiSmoothOnCone := by
  intro x hx hzero; rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hne; push Not at hne; obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hgrad : ∀ i : Fin N, x i ≠ 0 →
      c 0 + c 1 * ((i.val + 1 : ℕ) : ℂ) + c 2 * ((i.val + 1 : ℕ) : ℂ) ^ 2 = 0 := fun i hxi ↦ by
    have hi := congr_fun hc i
    simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      quadricTripleWCI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eval_pderiv_sum_X_pow, eval_pderiv_sum_C_X_pow] at hi
    push_cast at hi
    exact (mul_eq_zero.mp (by rw [pow_one] at hi; push_cast; linear_combination hi :
      (2 * x i) * (c 0 + c 1 * ((i.val + 1 : ℕ) : ℂ) +
        c 2 * ((i.val + 1 : ℕ) : ℂ) ^ 2) = 0)).resolve_left (mul_ne_zero two_ne_zero hxi)
  have hdiff : ∀ {u v : Fin N}, u ≠ v → ((u.val + 1 : ℕ) : ℂ) - ((v.val + 1 : ℕ) : ℂ) ≠ 0 :=
    fun huv ↦ sub_ne_zero.mpr <| by exact_mod_cast fun h : _ + 1 = _ + 1 ↦ huv (Fin.ext (by omega))
  by_cases hex : ∃ i₁ : Fin N, i₁ ≠ i₀ ∧ x i₁ ≠ 0
  · obtain ⟨i₁, hi₁0, hxi₁⟩ := hex
    have hrest : ∀ j : Fin N, j ≠ i₀ → j ≠ i₁ → x j = 0 := fun j hj0 hj1 ↦ by
      by_contra hxj
      have hlin : ∀ {u : Fin N}, u ≠ i₀ → x u ≠ 0 →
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
    simp only [quadricTripleWCI, Matrix.cons_val_zero, Matrix.cons_val_one, map_sum, map_mul,
      map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at hz0 hz1
    have hpair : ∀ f : Fin N → ℂ, (∀ j, j ≠ i₀ → j ≠ i₁ → f j = 0) →
        ∑ j : Fin N, f j = f i₀ + f i₁ := fun f hf ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin N))),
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
    simp only [quadricTripleWCI, Matrix.cons_val_zero, map_sum, map_pow, MvPolynomial.eval_X] at hz0
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [hex j hji, sq, zero_mul]) (by simp)] at hz0
    exact hi₀ (sq_eq_zero_iff.mp hz0)

/-- K3 surface complete intersection $(2, 2, 2)_6 = P(1, 1, 1, 1, 1, 1 \mid 2, 2, 2)$ defined by
$\sum_{i=0}^5 (i + 1)^l X_i^2 = 0$ for $l = 0, 1, 2$. -/
def k3Proj222_6 : WeightedCompleteIntersection weightsK3_222 degreesK3_222 :=
  quadricTripleWCI weightsK3_222 (fun i ↦ by fin_cases i <;> rfl)

/-- Ambient admissibility, Calabi–Yau property, and quasi-smoothness of `k3Proj222_6`. -/
theorem k3Proj222_6_isQuasiSmooth :
    IsAdmissibleAmbient weightsK3_222 degreesK3_222 ∧
      IsCalabiYauWCI weightsK3_222 degreesK3_222 ∧ k3Proj222_6.IsQuasiSmoothOnCone :=
  ⟨erratum5_counterexample_K3_222_6.1, erratum5_counterexample_K3_222_6.2.1,
    quadricTriple_isQuasiSmooth (fun i : Fin 6 ↦ by fin_cases i <;> rfl)⟩

/-! ### 2. Fano Surface $(2, 2)_5$ up to Degree $2$ (Table 5) -/

section FanoSurface22_5

private lemma ciProj22_5_ha : ∀ i : Fin 5, 1 ≤ weightsProj5 i := fun i ↦ by fin_cases i <;> decide
private lemma ciProj22_5_hk : ∀ l : Fin 2, 1 ≤ degrees22 l := fun l ↦ by fin_cases l <;> decide
private lemma ciProj22_5_ha_eq : ∀ i : Fin 5, weightsProj5 i = 1 := fun i ↦ by fin_cases i <;> rfl
private lemma ciProj22_5_prod_a : (∏ i : Fin 5, (weightsProj5 i : ℂ)) = 1 := by
  simp [weightsProj5_def, Fin.prod_univ_five]
private lemma ciProj22_5_prod_k : (∏ l : Fin 2, (degrees22 l : ℂ)) = 4 := by
  simp [degrees22_def, Fin.prod_univ_two]; norm_num
private lemma ciProj22_5_prod_E (x y : ℂ) :
    (∏ l : Fin 2, polyE (degrees22 l) x y) = 16 * x ^ 2 * y ^ 2 * (x + y) ^ 2 := by
  simp [degrees22_def, Fin.prod_univ_two, polyE_two_eq]; ring
private lemma ciProj22_5_prod_W2 (r : ℕ) (f : Fin (5 - 2) → ℂ) :
    (∏ p : Fin (5 - 2), f p ^ ((![0, 0, r] : Fin 3 → ℕ) p)) = f 2 ^ r := by
  rw [Fin.prod_univ_three]; simp

private lemma ciProj22_5_g0_d1 (α β r : ℕ) (hα : α ≤ 2)
    (hsel : firstChernCoeff weightsProj5 degrees22 + ((5 : ℤ) - 2 - 2) =
      (α : ℤ) + β + ∑ p : Fin (5 - 2), ((![0, 0, r] : Fin 3 → ℕ) p : ℤ) * ((p.val : ℤ) - 1)) :
    genusZeroVirtualConst weightsProj5 degrees22 α β 1 ![0, 0, r] =
      16 * (Nat.choose (r + 2) (2 - α) : ℂ) := by
  rw [genusZeroVirtualConst_one_eq_of_sel ciProj22_5_ha hsel]
  have hfun : (fun z₀ : ℂ ↦
      (z₀ ^ α / (((∏ i : Fin 5, (weightsProj5 i : ℂ)) ^ 2) * z₀ ^ 5)) *
        ((∏ l : Fin 2, polyE (degrees22 l) z₀ 1) / polyQ weightsProj5 z₀ 1) *
        (∏ p : Fin (5 - 2), (polyW p.val z₀ 1) ^ ((![0, 0, r] : Fin 3 → ℕ) p))) =
      fun z₀ : ℂ ↦ (16 * (z₀ + 1) ^ (r + 2)) / (z₀ - 0) ^ ((2 - α) + 1) := by
    funext z₀
    rw [ciProj22_5_prod_a, polyQ_of_forall_eq_one ciProj22_5_ha_eq, ciProj22_5_prod_E,
      ciProj22_5_prod_W2, show ((2 : Fin 3) : ℕ) = 2 from rfl, polyW_two, sub_zero]
    simp only [one_pow, one_mul, mul_one, div_one]
    by_cases hz : z₀ = 0
    · subst hz; rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl <;> simp
    · have hpow : z₀ ^ 5 = z₀ ^ α * z₀ ^ (2 - α + 1) * z₀ ^ 2 := by
        conv_lhs => rw [show (5 : ℕ) = α + (2 - α + 1) + 2 by omega]
        ring
      rw [hpow]; field_simp [hz]; ring
  rw [hfun, TauCeti.Contour.residue_div_sub_pow_of_analyticAt (k := 2 - α) (by fun_prop),
    iteratedDeriv_const_mul_field 16 (fun z₀ : ℂ ↦ (z₀ + 1) ^ (r + 2)),
    congr_fun (iteratedDeriv_comp_add_const (2 - α) (fun z₀ : ℂ ↦ z₀ ^ (r + 2)) 1) 0, zero_add,
    iteratedDeriv_pow, one_pow, mul_one, Nat.descFactorial_eq_factorial_mul_choose (r + 2) (2 - α)]
  push_cast
  have hfac : (((2 - α).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

private lemma ciProj22_5_g0_d2_integrand (α β r : ℕ) (hd : 1 ≤ 2) (z₀ z₁ : ℂ) (hz₁ : z₁ ≠ 0) :
    genusZeroIntegrand weightsProj5 degrees22 α β 2 hd ![0, 0, r] z₀ ![z₁, 1] =
      (64 * (z₁ + 1) ^ 2 * z₀ ^ α * (z₀ + z₁) ^ 2 * (z₀ + 2 * z₁ + 1) ^ r) /
        (z₀ ^ 3 * z₁ ^ 3 * (2 * z₁ - 1 - z₀)) := by
  rw [seqChainResidue_two_genusZeroIntegrand_apply, ciProj22_5_prod_a,
    polyQ_of_forall_eq_one ciProj22_5_ha_eq, polyQ_of_forall_eq_one ciProj22_5_ha_eq,
    ciProj22_5_prod_E, ciProj22_5_prod_E, Fin.prod_univ_two, ciProj22_5_prod_W2,
    show ((2 : Fin 3) : ℕ) = 2 from rfl, polyW_two, polyW_two,
    show z₀ + z₁ + (z₁ + 1) = z₀ + 2 * z₁ + 1 by ring]
  simp only [degrees22_def, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  by_cases hz₀ : z₀ = 0; · subst hz₀; simp
  · by_cases hprop : 2 * z₁ - 1 - z₀ = 0
    · have hprop' : 2 * z₁ - z₀ - 1 = 0 := by linear_combination hprop
      simp [hprop, hprop']
    · have hprop' : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hprop (by linear_combination h)
      field_simp [hz₀, hz₁, hprop, hprop']; ring

private lemma ciProj22_5_g0_d2_values :
    genusZeroVirtualConst weightsProj5 degrees22 2 0 2 ![0, 0, 1] = 224 ∧
      genusZeroVirtualConst weightsProj5 degrees22 1 0 2 ![0, 0, 2] = 2176 ∧
      genusZeroVirtualConst weightsProj5 degrees22 0 0 2 ![0, 0, 3] = 10624 ∧
      genusZeroVirtualConst weightsProj5 degrees22 2 1 2 0 = 80 := by
  have hsel : ∀ (α β r : ℕ), α + β + r = 3 →
      firstChernCoeff weightsProj5 degrees22 * 2 + ((5 : ℤ) - 2 - 2) = (α : ℤ) + β +
        ∑ p : Fin (5 - 2), ((![0, 0, r] : Fin 3 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) := fun _ _ _ _ ↦ by
    rw [firstChernCoeff_def, Fin.sum_univ_three]
    simp [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]; omega
  have hz0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [genusZeroVirtualConst_two_eq_of_sel ciProj22_5_ha (hsel 2 0 1 rfl)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦ (128 * z₁ ^ 3 + 320 * z₁ ^ 2 + 256 * z₁ + 64) / (z₁ * (2 * z₁ - 1)))
      (r₁ := -64) (r₂ := 288) (fun z₁ hz₁ hu ↦ ?_)
      (res_sp_eq (fun t ↦ 128 * t ^ 3 + 320 * t ^ 2 + 256 * t + 64) (fun t ↦ 2 * t - 1) 0 (-64))
      (res_sp_eq (fun t ↦ 128 * t ^ 3 + 512 * t ^ 2 + 672 * t + 288) (fun t ↦ 2 * t + 1) (1 / 2)
        288)
    rw [res_sub1 (64 * z₁ ^ 2 * (z₁ + 1) ^ 2 * (2 * z₁ + 1) / z₁ ^ 3) (2 * z₁ - 1)
      (fun z₀ ↦ 64 * (z₁ + 1) ^ 2 * (z₀ ^ 2 + (4 * z₁ + 1) * z₀ + 5 * z₁ ^ 2 + 2 * z₁) / z₁ ^ 3) hu
      (fun z₀ hz₀ hsub ↦ by
        rw [ciProj22_5_g0_d2_integrand 2 0 1 _ z₀ z₁ hz₁]; field_simp [hz₀, hz₁, hsub]; ring)]
    field_simp [hz₁, hu]; ring
  · rw [genusZeroVirtualConst_two_eq_of_sel ciProj22_5_ha (hsel 1 0 2 rfl)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦ (1792 * z₁ ^ 5 + 4352 * z₁ ^ 4 + 3008 * z₁ ^ 3 - 576 * z₁ - 128) /
        (z₁ ^ 2 * (2 * z₁ - 1) ^ 2)) (r₁ := -1088) (r₂ := 3264) (fun z₁ hz₁ hu ↦ ?_)
      (bez1 (fun t ↦ 1792 * t ^ 5 + 4352 * t ^ 4 + 3008 * t ^ 3 - 576 * t - 128)
        (fun t ↦ 4 * t ^ 2 - 4 * t + 1) (fun t ↦ 1792 * t ^ 3 + 4352 * t ^ 2 + 7360 * t - 3840)
        (-128) (-1088) 0)
      (bez1 (fun t ↦ 1792 * t ^ 5 + 8832 * t ^ 4 + 16192 * t ^ 3 + 13280 * t ^ 2 + 4416 * t + 288)
        (fun t ↦ 4 * t ^ 2 + 4 * t + 1) (fun t ↦ 1792 * t ^ 3 + 8832 * t ^ 2 + 3136 * t - 928)
        288 3264 (1 / 2))
    rw [res_sub2 (64 * z₁ ^ 2 * (z₁ + 1) ^ 2 * (2 * z₁ + 1) ^ 2 / z₁ ^ 3)
      (128 * z₁ * (z₁ + 1) ^ 2 * (2 * z₁ + 1) * (3 * z₁ + 1) / z₁ ^ 3) (2 * z₁ - 1)
      (fun z₀ ↦ 64 * (z₁ + 1) ^ 2 * (z₀ ^ 2 + (6 * z₁ + 2) * z₀ + 13 * z₁ ^ 2 + 8 * z₁ + 1) /
        z₁ ^ 3) hu (fun z₀ hz₀ hsub ↦ by
        rw [ciProj22_5_g0_d2_integrand 1 0 2 _ z₀ z₁ hz₁]; field_simp [hz₀, hz₁, hsub]; ring)]
    field_simp [hz₁, hu]; ring
  · rw [genusZeroVirtualConst_two_eq_of_sel ciProj22_5_ha (hsel 0 0 3 rfl)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦ (13824 * z₁ ^ 7 + 31488 * z₁ ^ 6 + 17024 * z₁ ^ 5 - 6080 * z₁ ^ 4 -
        6016 * z₁ ^ 3 - 128 * z₁ ^ 2 + 512 * z₁ + 64) / (z₁ ^ 3 * (2 * z₁ - 1) ^ 3))
      (r₁ := -4480) (r₂ := 15104) (fun z₁ hz₁ hu ↦ ?_)
      (bez2 (fun t ↦ 13824 * t ^ 7 + 31488 * t ^ 6 + 17024 * t ^ 5 - 6080 * t ^ 4 -
          6016 * t ^ 3 - 128 * t ^ 2 + 512 * t + 64)
        (fun t ↦ 8 * t ^ 3 - 12 * t ^ 2 + 6 * t - 1)
        (fun t ↦ 13824 * t ^ 4 + 31488 * t ^ 3 + 52864 * t ^ 2 - 52672 * t + 10624)
        (-64) (-896) (-4480) 0)
      (bez2 (fun t ↦ 13824 * t ^ 7 + 79872 * t ^ 6 + 184064 * t ^ 5 + 215040 * t ^ 4 +
          133344 * t ^ 3 + 41600 * t ^ 2 + 5568 * t + 288)
        (fun t ↦ 8 * t ^ 3 + 12 * t ^ 2 + 6 * t + 1)
        (fun t ↦ 13824 * t ^ 4 + 79872 * t ^ 3 + 63232 * t ^ 2 + 3072 * t - 5664)
        288 3840 15104 (1 / 2))
    rw [res_sub3 (64 * z₁ ^ 2 * (z₁ + 1) ^ 2 * (2 * z₁ + 1) ^ 3 / z₁ ^ 3)
      (64 * z₁ * (z₁ + 1) ^ 2 * (2 * z₁ + 1) ^ 2 * (7 * z₁ + 2) / z₁ ^ 3)
      (64 * (z₁ + 1) ^ 2 * (2 * z₁ + 1) * (19 * z₁ ^ 2 + 10 * z₁ + 1) / z₁ ^ 3) (2 * z₁ - 1)
      (fun z₀ ↦ 64 * (z₁ + 1) ^ 2 * (z₀ ^ 2 + (8 * z₁ + 3) * z₀ + 25 * z₁ ^ 2 + 18 * z₁ + 3) /
        z₁ ^ 3) hu (fun z₀ hz₀ hsub ↦ by
        rw [ciProj22_5_g0_d2_integrand 0 0 3 _ z₀ z₁ hz₁]; field_simp [hz₀, hz₁, hsub]; ring)]
    field_simp [hz₁, hu]; ring
  · have hsel0 := hsel 2 1 0 rfl; rw [hz0] at hsel0
    rw [genusZeroVirtualConst_two_eq_of_sel ciProj22_5_ha hsel0]
    refine res_sum_0_half (h := fun z₁ : ℂ ↦ 64 * (z₁ + 1) ^ 2 / (z₁ * (2 * z₁ - 1)))
      (r₁ := -64) (r₂ := 144) (fun z₁ hz₁ hu ↦ ?_)
      (res_sp_eq (fun t ↦ 64 * (t + 1) ^ 2) (fun t ↦ 2 * t - 1) 0 (-64))
      (res_sp_eq (fun t ↦ 64 * t ^ 2 + 192 * t + 144) (fun t ↦ 2 * t + 1) (1 / 2) 144)
    rw [res_sub1 (64 * z₁ ^ 2 * (z₁ + 1) ^ 2 / z₁ ^ 3) (2 * z₁ - 1)
      (fun z₀ ↦ 64 * (z₁ + 1) ^ 2 * (z₀ + 2 * z₁) / z₁ ^ 3) hu (fun z₀ hz₀ hsub ↦ by
        rw [← hz0, ciProj22_5_g0_d2_integrand 2 1 0 _ z₀ z₁ hz₁, pow_zero, mul_one]
        field_simp [hz₀, hz₁, hsub]; ring)]
    field_simp [hz₁, hu]

/-- Forward mirror map coefficients for $(2, 2)_5$ up to degree $d = 2$ (Section 5.3,
lines 689–693). -/
theorem ciProj22_5_forward_mirror_d2 :
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) 0) = 4 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 1])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) 0) = 56 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) 1) = 12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) 1) = 272 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) 2) = 12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 3])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) 2) = 1328 / 3 := by
  have hsel : ∀ (α r : ℕ), α + r = 2 →
      firstChernCoeff weightsProj5 degrees22 + ((5 : ℤ) - 2 - 2) = (α : ℤ) + 0 +
        ∑ p : Fin (5 - 2), ((![0, 0, r] : Fin 3 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) := fun _ _ _ ↦ by
    rw [firstChernCoeff_def, Fin.sum_univ_three]
    simp [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]; omega
  have hfc : ∀ (p : Fin (5 - 2)) (d r : ℕ) (vc val : ℂ),
      genusZeroVirtualConst weightsProj5 degrees22 (5 - 2 - 1 - p.val) 0 d ![0, 0, r] = vc →
      vc / (4 * (r.factorial : ℂ)) = val →
      MvPowerSeries.coeff (mirrorExponent d ![0, 0, r])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) p) = val := fun p d r vc val hv h ↦
    mirrorCoordSeries_coeff_of_genusZero _ p
      (fun q hq ↦ by fin_cases q <;> [rfl; rfl; simp at hq]) hv
      (by rw [ciProj22_5_prod_a, ciProj22_5_prod_k, multiFactorial_def, Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Nat.factorial_zero, one_mul]
          rw [← h]; ring)
  have hz0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
  rcases ciProj22_5_g0_d2_values with ⟨hg20, hg21, hg22, _⟩
  refine ⟨?_, hfc 0 2 1 224 56 hg20 (by norm_num),
    hfc 1 1 1 48 12 (by
      have h := ciProj22_5_g0_d1 1 0 1 (by decide) (hsel 1 1 rfl)
      rw [show Nat.choose (1 + 2) (2 - 1) = 3 by decide] at h; norm_num at h; exact h)
      (by norm_num),
    hfc 1 2 2 2176 272 hg21 (by norm_num),
    hfc 2 1 2 96 12 (by
      have h := ciProj22_5_g0_d1 0 0 2 (by decide) (hsel 0 2 rfl)
      rw [show Nat.choose (2 + 2) (2 - 0) = 6 by decide] at h; norm_num at h; exact h)
      (by norm_num),
    hfc 2 2 3 10624 (1328 / 3) hg22 (by norm_num)⟩
  rw [← hz0]
  exact hfc 0 1 0 16 4 (by
    have h := ciProj22_5_g0_d1 2 0 0 (by decide) (hsel 2 0 rfl)
    rw [show Nat.choose (0 + 2) (2 - 2) = 1 by decide] at h; norm_num at h; simpa using h)
    (by norm_num)

/-- Elliptic B-model values for $(2, 2)_5$ up to degree $2$ (Section 5.3, line 702 & Table 5),
with Type (i)–(iv) decomposition at $d = 2$. -/
theorem ciProj22_5_elliptic_d2 :
    genusOneDegreeZeroConst weightsProj5 degrees22 = -1 / 6 ∧
      ellipticVirtualConst weightsProj5 degrees22 1 ![0, 0, 1] = -2 ∧
      ellipticVirtualConst weightsProj5 degrees22 2 ![0, 0, 2] = -272 / 3 := by
  have hQ : ∀ x y : ℂ, polyQ weightsProj5 x y = 1 := polyQ_of_forall_eq_one ciProj22_5_ha_eq
  have hc0 : genusOneDegreeZeroConst weightsProj5 degrees22 = -1 / 6 := by
    rw [genusOneDegreeZeroConst_def, show (5 - 2 - 2 : ℕ) = 1 by rfl, chernCoeff_one]
    simp [weightsProj5_def, degrees22_def, Fin.prod_univ_five, Fin.prod_univ_two,
      Fin.sum_univ_five, Fin.sum_univ_two]; norm_num
  have hc2 : chernCoeff weightsProj5 degrees22 2 = 2 := by
    rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
    simp [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]; norm_num
  have hsel : ∀ d : ℕ, SatisfiesGWSelectionRule weightsProj5 degrees22 1 d ![0, 0, d] := fun d ↦ by
    rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def, Fin.sum_univ_three]
    simp [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]
  have hw1 : ellipticVirtualConst weightsProj5 degrees22 1 ![0, 0, 1] = -2 := by
    rw [ellipticVirtualConst_one_closed_eq (by decide) ciProj22_5_ha ciProj22_5_hk rfl (hsel 1),
      resTypeIV_eq _ _ le_rfl ciProj22_5_ha ciProj22_5_hk, ite_eq_left (hsel 1),
      show (5 - 2 - 1 : ℕ) = 2 by rfl, hc2, ciProj22_5_prod_a, symmetricFactorR_def]
    simp [weightsProj5_def, degrees22_def, Fin.prod_univ_five, Fin.sum_univ_five,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three]; norm_num
  have htop : ∀ z : ℂ, topChernPoly weightsProj5 degrees22 z = 2 * z ^ 2 := fun z ↦ by
    rw [topChernPoly_def, show (5 - 2 - 1 : ℕ) = 2 by rfl, hc2]; norm_num
  have hI2 : resTypeI weightsProj5 degrees22 2 ![0, 0, 2] (Nat.Partition.indiscrete 2) =
      160 / 3 := by
    rw [resTypeI_two_indiscrete_eq_of_sel (by decide) ciProj22_5_ha (hsel 2)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦ (64 * z₁ ^ 4 + 192 * z₁ ^ 3 + 208 * z₁ ^ 2 + 96 * z₁ + 16) /
        (3 * z₁ ^ 2 * (2 * z₁ - 1))) (r₁ := -128 / 3) (r₂ := 96) (fun z₁ hz₁ hu ↦ ?_)
      (bez1 (fun t ↦ 64 * t ^ 4 + 192 * t ^ 3 + 208 * t ^ 2 + 96 * t + 16) (fun t ↦ 6 * t - 3)
        (fun t ↦ 64 * t ^ 2 + 192 * t + 464) (-16 / 3) (-128 / 3) 0)
      (res_sp_eq (fun t ↦ 64 * (t + 1 / 2) ^ 4 + 192 * (t + 1 / 2) ^ 3 +
          208 * (t + 1 / 2) ^ 2 + 96 * (t + 1 / 2) + 16)
        (fun t ↦ 6 * (t + 1 / 2) ^ 2) (1 / 2) 96)
    refine res_zero_sp_ne2 (fun z₀ ↦ 16 * (z₁ + 1) ^ 2 * (z₀ + z₁) ^ 2 * (z₀ + 2 * z₁ + 1) ^ 2)
      (fun z₀ ↦ 3 * z₁ ^ 3 * (z₁ - z₀) * (2 * z₁ - 1 - z₀)) hz₁ hu (by simp [hz₁, hu])
      (by field_simp [hz₁, hu]; ring) fun z₀ hz₀ hs1 hs2 ↦ ?_
    have hs2' : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hs2 (by linear_combination h)
    rw [htop, ciProj22_5_prod_a, hQ, hQ, ciProj22_5_prod_E, ciProj22_5_prod_E, Fin.prod_univ_two,
      ciProj22_5_prod_W2, show ((2 : Fin 3) : ℕ) = 2 from rfl, polyW_two, polyW_two]
    simp only [degrees22_def, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    field_simp [hz₀, hz₁, hs1, hs2']; ring
  have hI11 : resTypeI weightsProj5 degrees22 2 ![0, 0, 2] part11 = 16 / 3 := by
    rw [resTypeI_two_part11_eq_of_sel (by decide) ciProj22_5_ha (hsel 2)]
    refine (TauCeti.Contour.residue_congr_nhdsNE
      (g := fun z₁ ↦ 8 * (z₁ + 1) ^ 2 / (3 * z₁ ^ 2)) ?_).trans
      (res_poly1 (8 / 3) (16 / 3) (fun _ ↦ 8 / 3) (by fun_prop) (fun _ ↦ by ring))
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁; have hz₁' : z₁ ≠ 0 := hz₁
    refine res_zero_sp_ne2 (fun z₀ ↦ 8 * (z₀ + 1) ^ 2 * (z₀ + z₁) ^ 2 * (2 * z₀ + z₁ + 1) ^ 2)
      (fun z₀ ↦ 3 * z₁ ^ 3 * (z₁ - z₀) * (1 - z₀)) hz₁' one_ne_zero (by simp [hz₁'])
      (by field_simp [hz₁']; ring) fun z₀ hz₀ hs1 hs2 ↦ ?_
    rw [htop, ciProj22_5_prod_a, hQ, hQ, ciProj22_5_prod_E, ciProj22_5_prod_E, Fin.prod_univ_two,
      ciProj22_5_prod_W2, show ((2 : Fin 3) : ℕ) = 2 from rfl, polyW_two, polyW_two]
    simp only [degrees22_def, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    field_simp [hz₀, hz₁', hs1, hs2]; ring
  have hII : resTypeII weightsProj5 degrees22 2 ![0, 0, 2] = -120 := by
    rw [resTypeII_two_eq_of_sel ciProj22_5_ha (hsel 2)]
    refine (residue_sum_pts zero_ne_one
      (h := fun z₀ : ℂ ↦ -4 * (z₀ + 1) ^ 6 / (z₀ ^ 3 * (z₀ - 1) ^ 2))
      (fun z₀ hz₀ hz1 ↦ ?_) rfl rfl rfl).trans res_loop_surface_quadric
    rw [seqLoopResidue_two_integrandTypeII_apply, ciProj22_5_prod_a, hQ, hQ, ciProj22_5_prod_E,
      ciProj22_5_prod_E, Fin.prod_univ_two, Fin.prod_univ_two, ciProj22_5_prod_W2,
      show ((2 : Fin 3) : ℕ) = 2 from rfl, polyW_two, polyW_two]
    simp only [degrees22_def, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    have hsub : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [show 2 * z₀ - 1 - 1 = 2 * (z₀ - 1) by ring, show 2 * 1 - z₀ - z₀ = -2 * (z₀ - 1) by ring]
    field_simp [hz₀, hsub]; ring
  have hIII : (∑ f ∈ Finset.Ico 1 2, ∑ σ : Nat.Partition (2 - f),
      resTypeIII weightsProj5 degrees22 2 ![0, 0, 2] f σ) = 40 / 3 := by
    rw [resTypeIII_two_eq_of_sel ciProj22_5_ha (hsel 2)]
    refine (TauCeti.Contour.residue_congr_nhdsNE
      (g := fun z₀ ↦ 8 * (z₀ + 1) ^ 2 * (3 * z₀ + 1) / (3 * z₀ ^ 2)) ?_).trans
      (res_poly1 (8 / 3) (40 / 3) (fun z₀ ↦ (56 + 24 * z₀) / 3) (by fun_prop) (fun _ ↦ by ring))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds zero_ne_one)] with z₀ hz₀ hz₀1
    have hz₀' : z₀ ≠ 0 := hz₀
    refine residue_bezout_one
      (P := fun t ↦ -2 * (t + 2 * z₀) ^ 2 * (z₀ + 1) ^ 2 * (t + 3 * z₀ + 1) ^ 2 *
        (7 * t ^ 5 + 35 * t ^ 4 * z₀ + 70 * t ^ 3 * z₀ ^ 2 + 70 * t ^ 2 * z₀ ^ 3 +
          35 * t * z₀ ^ 4 + 10 * z₀ ^ 5))
      (Q := fun t ↦ 15 * (t + z₀) ^ 5 * z₀ ^ 3 * (1 - z₀))
      (R := fun t ↦ -2 * (z₀ + 1) ^ 2 * (7 * t ^ 7 + (105 * z₀ + 14) * t ^ 6 +
        (679 * z₀ ^ 2 + 168 * z₀ + 7) * t ^ 5 + (2425 * z₀ ^ 3 + 894 * z₀ ^ 2 + 83 * z₀) * t ^ 4 +
        (5017 * z₀ ^ 4 + 2368 * z₀ ^ 3 + 298 * z₀ ^ 2) * t ^ 3 +
        (6010 * z₀ ^ 5 + 3330 * z₀ ^ 4 + 490 * z₀ ^ 3) * t ^ 2 +
        (3915 * z₀ ^ 6 + 2430 * z₀ ^ 5 + 395 * z₀ ^ 4) * t +
        1090 * z₀ ^ 7 + 740 * z₀ ^ 6 + 130 * z₀ ^ 5))
      (16 * (z₀ + 1) ^ 2 * (3 * z₀ + 1) ^ 2 / (3 * z₀ * (z₀ - 1)))
      (8 * (z₀ + 1) ^ 2 * (3 * z₀ + 1) / (3 * z₀ ^ 2)) z₀
      (by fun_prop) (by fun_prop) (by fun_prop) (by simp [hz₀', sub_ne_zero.mpr hz₀1.symm]) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hz₀')] with w hwz₀ hw0
      have hw_sub : w - z₀ ≠ 0 := sub_ne_zero.mpr hwz₀
      have hz_sub : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz₀1.symm
      rw [ciProj22_5_prod_a, hQ, hQ, Fin.prod_univ_two, Fin.prod_univ_two, ciProj22_5_prod_W2,
        show ((2 : Fin 3) : ℕ) = 2 from rfl, polyW_two, polyW_two]
      simp only [degrees22_def, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat,
        polyE_two_eq]
      field_simp [hw0, hz₀', hw_sub, hz_sub]; ring
    · intro t; have hz_sub : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz₀1; field_simp [hz₀', hz_sub]; ring
  have hIV : resTypeIV weightsProj5 degrees22 2 ![0, 0, 2] = -128 / 3 := by
    rw [resTypeIV_eq _ _ (by decide) ciProj22_5_ha ciProj22_5_hk, ite_eq_left (hsel 2),
      ciProj22_5_prod_a, symmetricFactorR_def]
    simp [weightsProj5_def, degrees22_def, Fin.prod_univ_five, Fin.sum_univ_five,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three]; norm_num
  exact ⟨hc0, hw1, by
    rw [ellipticVirtualConst_of_pos _ _ (by decide), sum_partition_two, hI2, hI11, hII, hIII, hIV]
    norm_num⟩

private abbrev P52 := MvPolynomial (MirrorVar 5 2) ℂ
private abbrev me52 (d : ℕ) (n : Fin (5 - 2) → ℕ) := mirrorExponent (N := 5) (m := 2) d n

private def tri52 (p : Fin (5 - 2)) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ) : P52 :=
  MvPolynomial.C c₀ * MvPolynomial.X (some p) +
    MvPolynomial.C c₁ * MvPolynomial.X none * MvPolynomial.X (some 2) ^ r₁ +
    MvPolynomial.C c₂ * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2) ^ r₂

private def ci225FwdPoly : MirrorVar 5 2 → P52
  | none => MvPolynomial.X none + 12 * MvPolynomial.X none ^ 2 * MvPolynomial.X (some 2)
  | some p => ![tri52 0 1 4 56 0 1, tri52 1 1 12 272 1 2, tri52 2 1 12 (1328 / 3) 2 3] p

private def ci225CandPoly : MirrorVar 5 2 → P52
  | none => MvPolynomial.X none * (1 - 12 * MvPolynomial.X none * MvPolynomial.X (some 2))
  | some p => ![tri52 0 1 (-4) (-8) 0 1, tri52 1 1 (-12) 16 1 2, tri52 2 1 (-12) (-32 / 3) 2 3] p

private def ci225EllipticBPoly : P52 := tri52 1 (-1 / 6) (-2) (-136 / 3) 1 2

private lemma me52_none (d : ℕ) (n : Fin (5 - 2) → ℕ) : me52 d n none = d := mirrorExponent_none d n
private lemma me52_some (d : ℕ) (n : Fin (5 - 2) → ℕ) (p : Fin (5 - 2)) :
    me52 d n (some p) = n p := mirrorExponent_some d n p

private lemma me52_iff {d₁ r₁ d₂ r₂ : ℕ} :
    me52 d₁ ![0, 0, r₁] = me52 d₂ ![0, 0, r₂] ↔ d₁ = d₂ ∧ r₁ = r₂ :=
  ⟨fun h ↦ ⟨by have h1 := congrArg (· none) h; rw [me52_none, me52_none] at h1; exact h1,
    by have h2 := congrArg (· (some 2)) h; rw [me52_some, me52_some] at h2; exact h2⟩,
    fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

private lemma mvPoly_mon_52 (c : ℂ) (d r : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X none ^ d * MvPolynomial.X (some 2) ^ r : P52) =
      MvPolynomial.monomial (me52 d ![0, 0, r]) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_eq_smul_one,
    show (1 : P52) = MvPolynomial.monomial 0 1 from rfl, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add,
    mul_one, mul_one]
  refine congrArg (MvPolynomial.monomial · c) ?_
  ext (_ | p); · rw [me52_none]; simp
  · rw [me52_some]; fin_cases p <;> simp

private lemma coeff_tri52 (p : Fin (5 - 2)) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ) (e : MirrorVar 5 2 →₀ ℕ) :
    (tri52 p c₀ c₁ c₂ r₁ r₂).coeff e =
      (if Finsupp.single (some p) 1 = e then c₀ else 0) +
        (if me52 1 ![0, 0, r₁] = e then c₁ else 0) +
        (if me52 2 ![0, 0, r₂] = e then c₂ else 0) := by
  rw [tri52, show MvPolynomial.C c₁ * MvPolynomial.X none * MvPolynomial.X (some 2) ^ r₁ =
      MvPolynomial.monomial (me52 1 ![0, 0, r₁]) c₁ by simpa [pow_one] using mvPoly_mon_52 c₁ 1 r₁,
    mvPoly_mon_52 c₂ 2 r₂]
  simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]

private lemma coeff_tri52_eval (p : Fin (5 - 2)) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ) :
    (tri52 p c₀ c₁ c₂ r₁ r₂).coeff (me52 1 ![0, 0, r₁]) = c₁ ∧
      (tri52 p c₀ c₁ c₂ r₁ r₂).coeff (me52 2 ![0, 0, r₂]) = c₂ := by
  have hs : ∀ d r, 1 ≤ d → Finsupp.single (some p) 1 ≠ me52 d ![0, 0, r] := fun d r hd h ↦ by
    have := congrArg (· none) h
    rw [Finsupp.single_eq_of_ne (by simp), me52_none] at this; omega
  exact ⟨by simp [coeff_tri52, hs 1 r₁ le_rfl, me52_iff],
    by simp [coeff_tri52, hs 2 r₂ (by decide), me52_iff]⟩

private lemma ci225_series_eq_tri52 {G : MvPowerSeries (MirrorVar 5 2) ℂ}
    (p : Fin (5 - 2)) (c₀ c₁ c₂ : ℂ) (r₁ r₂ : ℕ)
    (h0 : ∀ e : MirrorVar 5 2 →₀ ℕ, e none = 0 →
      MvPowerSeries.coeff e G = if e = Finsupp.single (some p) 1 then c₀ else 0)
    (hnlt2 : ∀ e : MirrorVar 5 2 →₀ ℕ, e none ≠ 0 →
      (¬ ∀ q : Fin (5 - 2), q.val < 2 → e (some q) = 0) → MvPowerSeries.coeff e G = 0)
    (hd : ∀ d r : ℕ, 1 ≤ d → d ≤ 2 →
      MvPowerSeries.coeff (me52 d ![0, 0, r]) G =
        if d = 1 then (if r = r₁ then c₁ else 0) else if r = r₂ then c₂ else 0)
    {e : MirrorVar 5 2 →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e G = (tri52 p c₀ c₁ c₂ r₁ r₂).coeff e := by
  rw [coeff_tri52]
  rcases eq_or_ne (e none) 0 with he0 | he_pos
  · have hne : ∀ d r, 1 ≤ d → me52 d ![0, 0, r] ≠ e := fun d r hd h ↦ by
      have := congrArg (· none) h; rw [me52_none, he0] at this; omega
    rw [h0 e he0, ite_eq_right (hne 1 r₁ le_rfl), ite_eq_right (hne 2 r₂ (by decide)),
      add_zero, add_zero]
    by_cases hx : e = Finsupp.single (some p) 1 <;> simp [hx, eq_comm]
  · rw [ite_eq_right (fun h ↦ he_pos (by rw [← h]; simp)), zero_add]
    by_cases hlt2 : ∀ q : Fin (5 - 2), q.val < 2 → e (some q) = 0
    · have he_eq : e = me52 (e none) ![0, 0, e (some 2)] := by
        conv_lhs => rw [eq_mirrorExponent e]
        congr 1; ext q; fin_cases q <;> [exact hlt2 0 (by decide); exact hlt2 1 (by decide); rfl]
      rw [he_eq, hd _ _ (by omega) he]
      rcases (by omega : e none = 1 ∨ e none = 2) with h | h <;> simp [h, me52_iff, eq_comm]
    · have hne : ∀ d r, me52 d ![0, 0, r] ≠ e := fun _ _ h ↦
        hlt2 fun q hq ↦ by rw [← h, me52_some]; fin_cases q <;> [rfl; rfl; simp at hq]
      rw [hnlt2 e he_pos hlt2, ite_eq_right (hne 1 r₁), ite_eq_right (hne 2 r₂), add_zero]

private lemma ci225_fwd_agree (v : MirrorVar 5 2) (e : MirrorVar 5 2 →₀ ℕ) (he : e none ≤ 2) :
    MvPowerSeries.coeff e (mirrorSubstMap weightsProj5 degrees22 (by omega) v) =
      (ci225FwdPoly v).coeff e := by
  rcases ciProj22_5_forward_mirror_d2 with ⟨hm01, hm02, hm11, hm12, hm21, hm22⟩
  have hz0 : (0 : Fin 3 → ℕ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  rw [hz0] at hm01
  have hcoord : ∀ (p : Fin (5 - 2)) (c₁ c₂ : ℂ) (r₁ r₂ : ℕ), r₁ = p.val → r₂ = p.val + 1 →
      MvPowerSeries.coeff (me52 1 ![0, 0, r₁])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) p) = c₁ →
      MvPowerSeries.coeff (me52 2 ![0, 0, r₂])
        (mirrorCoordSeries weightsProj5 degrees22 (by omega) p) = c₂ →
      ∀ e' : MirrorVar 5 2 →₀ ℕ, e' none ≤ 2 →
      MvPowerSeries.coeff e' (mirrorCoordSeries weightsProj5 degrees22 (by omega) p) =
        (tri52 p 1 c₁ c₂ r₁ r₂).coeff e' := fun p c₁ c₂ r₁ r₂ hr₁ hr₂ hc₁ hc₂ e' he' ↦ by
    have hvan : ∀ (d r : ℕ), 1 ≤ d → d + p.val ≠ r + 1 →
        MvPowerSeries.coeff (me52 d ![0, 0, r])
          (mirrorCoordSeries weightsProj5 degrees22 (by omega) p) = 0 := fun d r hd hne ↦ by
      rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
        ite_eq_left (Or.inr fun q hq ↦ by rw [me52_some]; fin_cases q <;> [rfl; rfl; simp at hq]),
        me52_none]
      simp_rw [me52_some]
      rw [genusZeroVirtualConst_eq_zero_of_not_sel ciProj22_5_ha hd, zero_div, mul_zero]
      rw [firstChernCoeff_def, Fin.sum_univ_three]
      simp only [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]
      change (1 : ℤ) * (d : ℤ) + (5 - 2 - 2) ≠
        ((5 - 2 - 1 - p.val : ℕ) : ℤ) + 0 + (0 + 0 + (r : ℤ) * 1)
      have hpv : p.val ≤ 2 := by omega
      omega
    refine ci225_series_eq_tri52 p 1 c₁ c₂ r₁ r₂ (fun e₀ he0 ↦ ?_) (fun e₀ he_pos hn ↦ ?_)
      (fun d r hd1 hd2 ↦ ?_) he'
    · have htail0 := coeff_eq_zero_of_novikov_lt
        (one_le_weightedOrder_mirrorCoordTail weightsProj5 degrees22 (by omega)
          ciProj22_5_ha ciProj22_5_hk p) (by omega : e₀ none < 1)
      rw [mirrorCoordTail_def, map_sub, sub_eq_zero] at htail0; rw [htail0, MvPowerSeries.coeff_X]
    · rw [mirrorCoordSeries_def, MvPowerSeries.coeff_smul, coeff_perturbedTwoPointB,
        ite_eq_right (fun h ↦ h.elim he_pos hn), mul_zero]
    · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
      · by_cases hr : r = r₁
        · subst hr; simpa using hc₁
        · simp [hr, hvan 1 r le_rfl (by omega)]
      · by_cases hr : r = r₂
        · subst hr; simpa using hc₂
        · simp [hr, hvan 2 r (by decide) (by omega)]
  cases v with
  | none =>
    let P_t1 : P52 := MvPolynomial.monomial (me52 1 ![0, 0, 1]) 12
    have h1_eq : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have hord := approxMirrorInv_mirrorNovikov_trunc weightsProj5 degrees22 (by omega)
      ciProj22_5_ha ciProj22_5_hk 2 P_t1 fun e' he1 ↦ by
        have hne2 : me52 2 ![0, 0, 2] ≠ e' := fun h ↦ by
          have := congrArg (· none) h; rw [me52_none] at this; omega
        rw [mirrorCoordTail_def, map_sub, h1_eq,
          hcoord 1 12 272 1 2 rfl rfl hm11 hm12 e' (by omega), coeff_tri52, MvPowerSeries.coeff_X,
          ite_eq_right hne2, add_zero]
        dsimp [P_t1]; rw [MvPolynomial.coeff_monomial]
        by_cases hx : e' = Finsupp.single (some 1) 1
        · subst hx
          have hne1 : me52 1 ![0, 0, 1] ≠ Finsupp.single (some 1) 1 := fun h ↦ by
            have := congrArg (· none) h
            rw [me52_none, Finsupp.single_eq_of_ne (by simp)] at this; omega
          simp [hne1]
        · simp [hx, eq_comm]
    rw [show (MvPolynomial.X none *
        ∑ r ∈ Finset.range 2, MvPolynomial.C ((r.factorial : ℂ)⁻¹) * P_t1 ^ r : P52) =
        ci225FwdPoly none by
      dsimp [P_t1, ci225FwdPoly]; rw [← mvPoly_mon_52 12 1 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, inv_one, map_one, map_ofNat, pow_one, pow_zero, mul_one,
        zero_add]; ring] at hord
    simpa [MvPolynomial.coeff_coe] using (approxMirrorInv_le_weightedOrder_sub_iff 2).mp hord e he
  | some p =>
    rw [mirrorSubstMap_some]; fin_cases p
    · exact hcoord 0 4 56 0 1 rfl rfl hm01 hm02 e he
    · exact hcoord 1 12 272 1 2 rfl rfl hm11 hm12 e he
    · exact hcoord 2 12 (1328 / 3) 2 3 rfl rfl hm21 hm22 e he

private lemma C_nat_v6 (n : ℕ) (c : ℂ) (h : c = (n : ℂ) * (1 / 6)) :
    MvPolynomial.C c = (n : P52) * MvPolynomial.C (1 / 6) := by rw [h, map_mul, map_natCast]

private lemma C_neg_v6 (n : ℕ) (c : ℂ) (h : c = -(n : ℂ) * (1 / 6)) :
    MvPolynomial.C c = -(n : P52) * MvPolynomial.C (1 / 6) := by
  rw [h, map_mul, map_neg, map_natCast]

private lemma six_mul_C_inv_six : (6 : P52) * MvPolynomial.C (1 / 6 : ℂ) = 1 := by
  rw [← map_ofNat MvPolynomial.C 6, ← map_mul, show (6 : ℂ) * (1 / 6) = 1 by norm_num, map_one]

private lemma ci225_cand_dvd :
    ∃ R : MirrorVar 5 2 → P52, ∀ v : MirrorVar 5 2,
      MvPolynomial.aeval ci225CandPoly (ci225FwdPoly v) - MvPolynomial.X v =
        MvPolynomial.X none ^ 3 * R v := by
  let Qv : P52 := MvPolynomial.X none; let T2 : P52 := MvPolynomial.X (some 2)
  let v6 : P52 := MvPolynomial.C (1 / 6); let U : P52 := 1 - 12 * Qv * T2
  let B : P52 := -12 * T2 ^ 2 - 64 * v6 * Qv * T2 ^ 3
  have h1328 : MvPolynomial.C (1328 / 3 : ℂ) = 2656 * v6 := C_nat_v6 2656 (1328 / 3) (by norm_num)
  have hm32 : MvPolynomial.C (-32 / 3 : ℂ) = -64 * v6 := C_neg_v6 64 (-32 / 3) (by norm_num)
  refine ⟨fun
    | none => 12 * U ^ 2 * B + 12 * (-24 * T2 + 144 * Qv * T2 ^ 2) * T2
    | some p =>
      ![56 * U ^ 2 * B + 56 * (-24 * T2 + 144 * Qv * T2 ^ 2) * T2,
        -768 * v6 * T2 ^ 3 - 144 * T2 * B + 272 * U ^ 2 * B * (2 * T2 + Qv * B) +
          272 * (-24 * T2 + 144 * Qv * T2 ^ 2) * T2 ^ 2,
        -1536 * v6 * T2 ^ 4 + 12 * U * B ^ 2 - 288 * T2 ^ 2 * B +
          2656 * v6 * U ^ 2 * (3 * T2 ^ 2 + 3 * Qv * T2 * B + Qv ^ 2 * B ^ 2) * B +
          2656 * v6 * (-24 * T2 + 144 * Qv * T2 ^ 2) * T2 ^ 3] p, fun v ↦ ?_⟩
  cases v with
  | none =>
    dsimp [ci225FwdPoly]; simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
    dsimp [ci225CandPoly, tri52]; rw [hm32]; simp only [map_neg, map_ofNat]
    dsimp [U, B, Qv, T2, v6]; ring
  | some p =>
    fin_cases p <;> dsimp [ci225FwdPoly, tri52] <;>
      simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq] <;>
      dsimp [ci225CandPoly, tri52] <;> rw [hm32] <;> (try rw [h1328]) <;>
      simp only [map_neg, map_ofNat] <;> dsimp [U, B, Qv, T2, v6]
    · ring
    · ring
    · linear_combination 432 * Qv ^ 2 * T2 ^ 3 * six_mul_C_inv_six

private lemma ci225_inv_eq_cand (v : MirrorVar 5 2) {e : MirrorVar 5 2 →₀ ℕ} (he : e none ≤ 2) :
    MvPowerSeries.coeff e (mirrorInvSubstMap weightsProj5 degrees22 (by omega) v) =
      (ci225CandPoly v).coeff e := by
  obtain ⟨R, hR⟩ := ci225_cand_dvd
  refine approxMirrorInv_coeff_eq_of_mvPoly_approx weightsProj5 degrees22 (by omega)
    ciProj22_5_ha ciProj22_5_hk 2 ci225FwdPoly ci225CandPoly ?_ ?_ ci225_fwd_agree ?_ v he
  · rintro (_ | p); · simp [ci225CandPoly]
    · fin_cases p <;> simp [ci225CandPoly, tri52]
  · intro e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (K := 1)
      (R := 1 - 12 * MvPolynomial.X none * MvPolynomial.X (some 2))
      (by simp [ci225CandPoly]) (by omega)
  · intro w e' he'
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow (hR w) (by omega)

/-- Inverse mirror maps, vanishing of $F_1^A$ at $d = 1, 2$, and Table 5 genus-$0$ counts
$N_1^0 = 16$, $N_2^0 = 40$ for $(2, 2)_5$ (Section 5.3, lines 694–722). -/
theorem ciProj22_5_mirror_and_table5_d2 :
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some 0)) = -4 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 1])
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some 0)) = -8 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 1])
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some 1)) = -12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 2])
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some 1)) = 16 ∧
      MvPowerSeries.coeff (mirrorExponent 1 ![0, 0, 2])
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some 2)) = -12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 ![0, 0, 3])
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some 2)) = -32 / 3 ∧
      mirrorGWOne weightsProj5 degrees22 (by omega) 1 ![0, 0, 1] = 0 ∧
      mirrorGWOne weightsProj5 degrees22 (by omega) 2 ![0, 0, 2] = 0 ∧
      mirrorGWZero weightsProj5 degrees22 (by omega) 1 1 1 0 = 16 ∧
      (1 / 2 : ℂ) * mirrorGWZero weightsProj5 degrees22 (by omega) 2 1 2 0 = 40 := by
  have hz0 : (0 : Fin 3 → ℕ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  rcases ciProj22_5_elliptic_d2 with ⟨hg1_0, he1, he2⟩; obtain ⟨R, hR⟩ := ci225_cand_dvd
  have hstrip : ∀ r : ℕ, stripZeroOne (![0, 0, r] : Fin 3 → ℕ) = ![0, 0, r] := fun r ↦ by
    ext q; rw [stripZeroOne_apply]; fin_cases q <;> simp
  have hPB_agree : ∀ e : MirrorVar 5 2 →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (ellipticBSeries weightsProj5 degrees22 (by omega)) =
        ci225EllipticBPoly.coeff e := fun e he ↦
    ci225_series_eq_tri52 1 (-1 / 6) (-2) (-136 / 3) 1 2
      (fun e₀ he0 ↦ by
        rw [coeff_ellipticBSeries, ite_eq_left he0, hg1_0]
        change (if e₀ = Finsupp.single (some 1) 1 then ((-1 / 6 : ℚ) : ℂ) else 0) = _
        split_ifs <;> norm_num)
      (fun e₀ he_pos hn ↦ by
        rw [coeff_ellipticBSeries, ite_eq_right he_pos, ite_eq_right]
        rintro ⟨h0, h1⟩; exact hn fun q hq ↦ by fin_cases q <;> [exact h0; exact h1; simp at hq])
      (fun d r hd1 hd2 ↦ by
        rw [coeff_ellipticBSeries, me52_none, ite_eq_right (by omega), me52_some, me52_some,
          ite_eq_left ⟨rfl, rfl⟩, funext (me52_some d ![0, 0, r]), hstrip]
        by_cases hdr : d = r
        · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> subst hdr <;>
            simp [he1, he2, multiFactorial_def, Fin.prod_univ_three]; norm_num
        · rw [ellipticVirtualConst_eq_zero_of_not_sel hd1 (by decide) ciProj22_5_ha ciProj22_5_hk,
            zero_div]
          · rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl <;> simp [Ne.symm hdr]
          · rw [satisfiesGWSelectionRule_one_iff, firstChernCoeff_def, Fin.sum_univ_three]
            simp only [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]
            change (1 : ℤ) * (d : ℤ) ≠ 0 + 0 + (r : ℤ) * 1; omega) he
  have hA_eq : ∀ e : MirrorVar 5 2 →₀ ℕ, e none ≤ 2 →
      MvPowerSeries.coeff e (mirrorEllipticASeries weightsProj5 degrees22 (by omega)) =
        (-(MvPolynomial.C (1 / 6 : ℂ) * MvPolynomial.X (some 1) : P52)).coeff e := fun e he ↦ by
    let Qv : P52 := MvPolynomial.X none; let T2 : P52 := MvPolynomial.X (some 2)
    let v6 : P52 := MvPolynomial.C (1 / 6); let U : P52 := 1 - 12 * Qv * T2
    let B : P52 := -12 * T2 ^ 2 - 64 * v6 * Qv * T2 ^ 3
    have haev : MvPolynomial.aeval ci225CandPoly ci225EllipticBPoly -
        (-(MvPolynomial.C (1 / 6 : ℂ) * MvPolynomial.X (some 1))) = Qv ^ 3 *
          (128 * v6 * T2 ^ 3 + 24 * T2 * B - 272 * v6 * U ^ 2 * B * (2 * T2 + Qv * B) -
            272 * v6 * (-24 * T2 + 144 * Qv * T2 ^ 2) * T2 ^ 2) := by
      dsimp [ci225EllipticBPoly, tri52]
      simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      dsimp [ci225CandPoly, tri52]
      rw [show MvPolynomial.C (-1 / 6 : ℂ) = -v6 by
            rw [show (-1 / 6 : ℂ) = -(1 / 6) by ring, map_neg],
        C_neg_v6 272 (-136 / 3) (by norm_num), C_neg_v6 64 (-32 / 3) (by norm_num)]
      simp only [map_neg, map_ofNat]; dsimp [Qv, T2, v6, U, B]
      linear_combination (2 * Qv * T2 - 48 * Qv ^ 2 * T2 ^ 2) * six_mul_C_inv_six
    rw [mirrorEllipticASeries_def,
      subst_mirrorInvSubstMap_coeff_eq_of_mvPoly_dvd weightsProj5 degrees22 (by omega)
        ciProj22_5_ha ciProj22_5_hk 2 ci225FwdPoly ci225CandPoly
        (1 - 12 * MvPolynomial.X none * MvPolynomial.X (some 2)) R ci225EllipticBPoly rfl
        (fun p ↦ by fin_cases p <;> simp [ci225CandPoly, tri52]) ci225_fwd_agree hR hPB_agree he,
      ← sub_eq_zero, ← MvPolynomial.coeff_sub]
    exact approxMirrorInv_mvPoly_coeff_eq_zero_of_dvd_X_none_pow haev (by omega)
  have hgw1 : ∀ d r : ℕ, d ≤ 2 → 1 ≤ d →
      mirrorGWOne weightsProj5 degrees22 (by omega) d ![0, 0, r] = 0 := fun d r hd1 hd0 ↦ by
    rw [mirrorGWOne_def, hA_eq _ (by rw [me52_none]; omega), MvPolynomial.coeff_neg,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right (fun h ↦ by
        have := congrArg (· none) h
        rw [me52_none, Finsupp.single_eq_of_ne (by simp)] at this; omega),
      mul_zero, neg_zero, mul_zero]
  have hgw0_1 : mirrorGWZero weightsProj5 degrees22 (by omega) 1 1 1 0 = 16 := by
    rw [mirrorGWZero_one_eq_of_le weightsProj5 degrees22 (by omega) ciProj22_5_ha ciProj22_5_hk
      (by decide) rfl rfl]
    have hsel' : ∀ α β : ℕ, α + β = 2 →
        firstChernCoeff weightsProj5 degrees22 + ((5 : ℤ) - 2 - 2) = (α : ℤ) + β +
          ∑ p : Fin (5 - 2), ((![0, 0, 0] : Fin 3 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) := fun _ _ _ ↦ by
      rw [firstChernCoeff_def, Fin.sum_univ_three]
      simp [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two]; omega
    rw [hz0, ciProj22_5_g0_d1 1 1 0 (by decide) (hsel' 1 1 rfl),
      ciProj22_5_g0_d1 2 0 0 (by decide) (hsel' 2 0 rfl)]; simp; norm_num
  have hgw0_2 : (1 / 2 : ℂ) * mirrorGWZero weightsProj5 degrees22 (by omega) 2 1 2 0 = 40 := by
    have hord2 : (2 : ℕ∞) ≤
        (perturbedTwoPointB weightsProj5 degrees22 2 1).weightedOrder (novikovWeight 5 2) := by
      refine MvPowerSeries.nat_le_weightedOrder (novikovWeight 5 2) fun e he ↦ ?_
      rw [novikovWeight_eq_none] at he; have he_lt : e none < 2 := by exact_mod_cast he
      rcases eq_or_ne (e none) 0 with he0 | he1
      · rw [perturbedTwoPointB_classical_sum _ _ _ _ e he0, ite_eq_right]; rintro ⟨_, _, _⟩; omega
      · have he1' : e none = 1 := by omega
        rw [coeff_perturbedTwoPointB]; split_ifs with hor
        · rw [genusZeroVirtualConst_eq_zero_of_not_sel ciProj22_5_ha (by omega), zero_div]
          rw [firstChernCoeff_def, Fin.sum_univ_three]
          simp only [weightsProj5_def, degrees22_def, Fin.sum_univ_five, Fin.sum_univ_two, he1']
          rcases hor with h0 | hlt2; · omega
          · rw [hlt2 0 (by decide), hlt2 1 (by decide)]; norm_num; omega
        · rfl
    rw [mirrorGWZero_def, mirrorGenusZeroTwoPointSeries_def, multiFactorial_zero, Nat.cast_one,
      one_mul, subst_mirrorInvSubstMap_coeff_eq_of_two_le (by omega) ciProj22_5_ha ciProj22_5_hk
        hord2 (by rw [me52_none]), coeff_perturbedTwoPointB,
      ite_eq_left (Or.inr fun p _ ↦ by rw [me52_some]; rfl), me52_none, funext (me52_some 2 0),
      multiFactorial_zero, Nat.cast_one, div_one, ciProj22_5_g0_d2_values.2.2.2]; norm_num
  have hinv_e : ∀ (p : Fin (5 - 2)) (d r : ℕ), d ≤ 2 →
      MvPowerSeries.coeff (me52 d ![0, 0, r])
        (mirrorInvSubstMap weightsProj5 degrees22 (by omega) (some p)) =
        (ci225CandPoly (some p)).coeff (me52 d ![0, 0, r]) :=
    fun p d r hd ↦ ci225_inv_eq_cand (some p) (by rw [me52_none]; exact hd)
  exact ⟨by rw [hz0, hinv_e 0 1 0 (by decide)]; exact (coeff_tri52_eval 0 1 (-4) (-8) 0 1).1,
    by rw [hinv_e 0 2 1 le_rfl]; exact (coeff_tri52_eval 0 1 (-4) (-8) 0 1).2,
    by rw [hinv_e 1 1 1 (by decide)]; exact (coeff_tri52_eval 1 1 (-12) 16 1 2).1,
    by rw [hinv_e 1 2 2 le_rfl]; exact (coeff_tri52_eval 1 1 (-12) 16 1 2).2,
    by rw [hinv_e 2 1 2 (by decide)]; exact (coeff_tri52_eval 2 1 (-12) (-32 / 3) 2 3).1,
    by rw [hinv_e 2 2 3 le_rfl]; exact (coeff_tri52_eval 2 1 (-12) (-32 / 3) 2 3).2,
    hgw1 1 1 (by decide) le_rfl, hgw1 2 2 le_rfl (by decide), hgw0_1, hgw0_2⟩

end FanoSurface22_5

/-! ### 3. K3 Surface $(2, 2, 2)_6$ up to Degree $2$ -/

section K3Surface222_6

private lemma k3Proj222_6_ha : ∀ i : Fin 6, 1 ≤ weightsK3_222 i := fun i ↦ by fin_cases i <;> decide
private lemma k3Proj222_6_hk : ∀ l : Fin 3, 1 ≤ degreesK3_222 l := fun l ↦ by fin_cases l <;> decide
private lemma k3Proj222_6_ha_eq : ∀ i : Fin 6, weightsK3_222 i = 1 := fun i ↦ by fin_cases i <;> rfl
private lemma k3Proj222_6_prod_a : (∏ i : Fin 6, (weightsK3_222 i : ℂ)) = 1 := by
  simp [weightsK3_222_def, Fin.prod_univ_six]
private lemma prod_k_222 : (∏ l : Fin 3, (degreesK3_222 l : ℂ)) = 8 := by
  simp [degreesK3_222_def, Fin.prod_univ_three]; norm_num
private lemma prod_E_222 (x y : ℂ) :
    (∏ l : Fin 3, polyE (degreesK3_222 l) x y) = 64 * x ^ 3 * y ^ 3 * (x + y) ^ 3 := by
  simp [degreesK3_222_def, Fin.prod_univ_three, polyE_two_eq]; ring
private lemma prod_k_z_222 (z : ℂ) : (∏ l : Fin 3, (degreesK3_222 l : ℂ) * z) = 8 * z ^ 3 := by
  simp [degreesK3_222_def, Fin.prod_univ_three]; ring

/-- Forward and inverse mirror map coefficients ($24$, $564$, $-24$, $12$, $-24$) and vanishing of
all genus-$1$ virtual constants and Gromov–Witten invariants up to $d = 2$ on the K3 surface
$(2, 2, 2)_6$ (Section 5.3, lines 724–732). -/
theorem k3Proj222_6_mirror_d2 :
    MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorCoordSeries weightsK3_222 degreesK3_222 (by omega) 1) = 24 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorCoordSeries weightsK3_222 degreesK3_222 (by omega) 1) = 564 ∧
      genusOneDegreeZeroConst weightsK3_222 degreesK3_222 = 0 ∧
      ellipticVirtualConst weightsK3_222 degreesK3_222 1 0 = 0 ∧
      ellipticVirtualConst weightsK3_222 degreesK3_222 2 0 = 0 ∧
      MvPowerSeries.coeff (mirrorExponent 1 0)
        (mirrorInvSubstMap weightsK3_222 degreesK3_222 (by omega) (some 1)) = -24 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorInvSubstMap weightsK3_222 degreesK3_222 (by omega) (some 1)) = 12 ∧
      MvPowerSeries.coeff (mirrorExponent 2 0)
        (mirrorInvSubstMap weightsK3_222 degreesK3_222 (by omega) none) = -24 ∧
      mirrorGWOne weightsK3_222 degreesK3_222 (by omega) 1 0 = 0 ∧
      mirrorGWOne weightsK3_222 degreesK3_222 (by omega) 2 0 = 0 := by
  have hcy := erratum5_counterexample_K3_222_6.2.1
  have hel1 := erratum5_counterexample_K3_222_6.2.2.2.2.2.1
  have hQ : ∀ x y : ℂ, polyQ weightsK3_222 x y = 1 := polyQ_of_forall_eq_one k3Proj222_6_ha_eq
  have hsel_g0 : ∀ d : ℕ, firstChernCoeff weightsK3_222 degreesK3_222 * (d : ℤ) +
      ((6 : ℤ) - 3 - 2) = 1 + 0 + ∑ p : Fin (6 - 3), ((0 : Fin 3 → ℕ) p : ℤ) * ((p.val : ℤ) - 1) :=
    fun _ ↦ by rw [(firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have hg1 : genusZeroVirtualConst weightsK3_222 degreesK3_222 1 0 1 0 = 192 := by
    rw [genusZeroVirtualConst_one_eq_of_sel k3Proj222_6_ha (by simpa using hsel_g0 1)]
    refine res_poly1 64 192 (fun z₀ ↦ 64 * z₀ + 192) (by fun_prop) fun z₀ ↦ ?_
    rw [k3Proj222_6_prod_a, hQ, prod_E_222]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow, div_one]
    by_cases hz : z₀ = 0; · subst hz; simp
    · field_simp [hz]; ring
  have hg2 : genusZeroVirtualConst weightsK3_222 degreesK3_222 1 0 2 0 = 4512 := by
    rw [genusZeroVirtualConst_two_eq_of_sel k3Proj222_6_ha (hsel_g0 2)]
    refine res_sum_0_half
      (h := fun z₁ : ℂ ↦ 512 * (z₁ + 1) ^ 3 * (7 * z₁ - 3) / (z₁ * (2 * z₁ - 1) ^ 2))
      (r₁ := -1536) (r₂ := 6048) (fun z₁ hz₁ hu ↦ ?_)
      (res_sp_eq (fun t ↦ 512 * (t + 1) ^ 3 * (7 * t - 3)) (fun t ↦ (2 * t - 1) ^ 2) 0 (-1536))
      (bez1 (fun t ↦ 512 * (t + 3 / 2) ^ 3 * (7 * t + 1 / 2)) (fun t ↦ 4 * t + 2)
        (fun t ↦ 3584 * t ^ 2 + 16384 * t + 1152) 432 6048 (1 / 2))
    rw [res_sub2 (512 * (z₁ + 1) ^ 3) (1536 * (z₁ + 1) ^ 3 / z₁) (2 * z₁ - 1)
      (fun z₀ ↦ 512 * (z₁ + 1) ^ 3 * (z₀ + 3 * z₁) / z₁ ^ 3) hu fun z₀ hz₀ hsub ↦ by
        have hsub' : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hsub (by linear_combination h)
        rw [seqChainResidue_two_genusZeroIntegrand_apply, k3Proj222_6_prod_a, hQ, hQ,
          prod_E_222, prod_E_222, prod_k_z_222]
        simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow, div_one]
        field_simp [hz₀, hz₁, hsub, hsub']; ring]
    field_simp [hz₁, hu]; ring
  have hc0 : genusOneDegreeZeroConst weightsK3_222 degreesK3_222 = 0 := by
    rw [genusOneDegreeZeroConst_def, show 6 - 3 - 2 = 1 by rfl, chernCoeff_one]
    simp [weightsK3_222_def, degreesK3_222_def, Fin.sum_univ_six, Fin.sum_univ_three]; norm_num
  have hsel2 : SatisfiesGWSelectionRule weightsK3_222 degreesK3_222 1 2 0 := by
    rw [satisfiesGWSelectionRule_one_iff, (firstChernCoeff_eq_zero_iff _ _).mpr hcy]; simp
  have htop : ∀ z : ℂ, topChernPoly weightsK3_222 degreesK3_222 z = 3 * z ^ 2 := fun z ↦ by
    have hc2 : chernCoeff weightsK3_222 degreesK3_222 2 = 3 := by
      rw [chernCoeff_two, chernPowerDiff_apply, chernPowerDiff_apply]
      simp [weightsK3_222_def, degreesK3_222_def, Fin.sum_univ_six, Fin.sum_univ_three]; norm_num
    rw [topChernPoly_def, show 6 - 3 - 1 = 2 by rfl, hc2]; norm_num
  have hI2 : resTypeI weightsK3_222 degreesK3_222 2 0 (Nat.Partition.indiscrete 2) = 152 := by
    rw [resTypeI_two_indiscrete_eq_of_sel (by decide) k3Proj222_6_ha hsel2]
    refine res_sum_0_half (h := fun z₁ : ℂ ↦ 64 * (z₁ + 1) ^ 3 / (z₁ * (2 * z₁ - 1)))
      (r₁ := -64) (r₂ := 216) (fun z₁ hz₁ hu ↦ ?_)
      (res_sp_eq (fun t ↦ 64 * (t + 1) ^ 3) (fun t ↦ 2 * t - 1) 0 (-64))
      (res_sp_eq (fun t ↦ 64 * (t + 3 / 2) ^ 3) (fun t ↦ 2 * t + 1) (1 / 2) 216)
    refine res_zero_sp_ne2 (fun z₀ ↦ 64 * (z₁ + 1) ^ 3 * (z₀ + z₁) ^ 3)
      (fun z₀ ↦ z₁ ^ 3 * (z₁ - z₀) * (2 * z₁ - 1 - z₀)) hz₁ hu (by simp [hz₁, hu])
      (by field_simp [hz₁, hu]; ring) fun z₀ hz₀ hs1 hs2 ↦ ?_
    have hs2' : 2 * z₁ - z₀ - 1 ≠ 0 := fun h ↦ hs2 (by linear_combination h)
    rw [htop, k3Proj222_6_prod_a, hQ, hQ, prod_E_222, prod_E_222, prod_k_z_222]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow]
    field_simp [hz₀, hz₁, hs1, hs2']; ring
  have hI11 : resTypeI weightsK3_222 degreesK3_222 2 0 part11 = 32 := by
    rw [resTypeI_two_part11_eq_of_sel (by decide) k3Proj222_6_ha hsel2]
    refine (TauCeti.Contour.residue_congr_nhdsNE (g := fun z₁ ↦ 32 / z₁) ?_).trans
      (res_poly0 32 (fun _ ↦ 0) (by fun_prop) (fun _ ↦ by simp))
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁; have hz₁' : z₁ ≠ 0 := hz₁
    refine res_zero_sp_ne2 (fun z₀ ↦ 32 * (z₀ + z₁) ^ 3 * (z₀ + 1) ^ 3)
      (fun z₀ ↦ z₁ ^ 3 * (z₁ - z₀) * (1 - z₀)) hz₁' one_ne_zero (by simp [hz₁'])
      (by field_simp [hz₁']; ring) fun z₀ hz₀ hs1 hs2 ↦ ?_
    rw [htop, k3Proj222_6_prod_a, hQ, hQ, prod_E_222, prod_E_222, prod_k_z_222]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow]
    field_simp [hz₀, hz₁', hs1, hs2]; ring
  have hII : resTypeII weightsK3_222 degreesK3_222 2 0 = -120 := by
    rw [resTypeII_two_eq_of_sel k3Proj222_6_ha hsel2]
    refine (residue_sum_pts zero_ne_one
      (h := fun z₀ : ℂ ↦ -4 * (z₀ + 1) ^ 6 / (z₀ ^ 3 * (z₀ - 1) ^ 2))
      (fun z₀ hz₀ hz1 ↦ ?_) rfl rfl rfl).trans res_loop_surface_quadric
    rw [seqLoopResidue_two_integrandTypeII_apply, k3Proj222_6_prod_a, hQ, hQ,
      prod_E_222, prod_E_222, prod_k_z_222, prod_k_z_222]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_pow, div_one]
    have hsub : z₀ - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [show 2 * z₀ - 1 - 1 = 2 * (z₀ - 1) by ring, show 2 - z₀ - z₀ = -2 * (z₀ - 1) by ring]
    field_simp [hz₀, hsub]; ring
  have hIV : resTypeIV weightsK3_222 degreesK3_222 2 0 = -64 := by
    rw [resTypeIV_eq _ _ (by decide) k3Proj222_6_ha k3Proj222_6_hk, ite_eq_left hsel2,
      k3Proj222_6_prod_a, symmetricFactorR_def]
    simp [weightsK3_222_def, degreesK3_222_def, Fin.prod_univ_six, Fin.sum_univ_six,
      Fin.prod_univ_three, Fin.sum_univ_three]; norm_num
  have hel2 : ellipticVirtualConst weightsK3_222 degreesK3_222 2 0 = 0 := by
    rw [ellipticVirtualConst_of_isCalabiYau hcy (by decide) (by decide) k3Proj222_6_ha
      k3Proj222_6_hk (by decide), sum_partition_two, hI2, hI11, hII, hIV]; norm_num
  have hfc : ∀ (d : ℕ) (vc val : ℂ), genusZeroVirtualConst weightsK3_222 degreesK3_222 1 0 d 0 =
      vc → vc / 8 = val → MvPowerSeries.coeff (mirrorExponent d 0)
        (mirrorCoordSeries weightsK3_222 degreesK3_222 (by omega) 1) = val := fun d vc val hv h ↦
    mirrorCoordSeries_coeff_of_genusZero _ 1 (fun _ _ ↦ rfl) hv
      (by rw [k3Proj222_6_prod_a, prod_k_222, multiFactorial_def]
          simp only [Nat.factorial_zero, Finset.prod_const_one, Nat.cast_one]
          rw [← h]; ring)
  have hc1_fwd := hfc 1 192 24 hg1 (by norm_num); have hc2_fwd := hfc 2 4512 564 hg2 (by norm_num)
  rcases calabiYau_small_mirror_d2 (by omega) hcy k3Proj222_6_ha k3Proj222_6_hk hc1_fwd hc2_fwd
    hel1 hel2 with ⟨hnone2, hsome2, hgw1_2, _⟩
  rw [hc0] at hgw1_2; norm_num at hnone2 hsome2 hgw1_2
  exact ⟨hc1_fwd, hc2_fwd, hc0, hel1, hel2,
    by rw [coeff_mirrorInvSubstMap_some_of_none_eq_one _ _ (by omega) k3Proj222_6_ha k3Proj222_6_hk
        1 (mirrorExponent_none 1 0), hc1_fwd],
    hsome2, hnone2,
    by rw [mirrorGWOne_one_eq _ _ (by omega) k3Proj222_6_ha k3Proj222_6_hk rfl rfl, hel1, hc0]
       norm_num, hgw1_2⟩

end K3Surface222_6

end

end Papers.arxiv_2504_14273

end
