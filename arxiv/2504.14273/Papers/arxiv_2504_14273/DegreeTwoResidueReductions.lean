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

public import Papers.arxiv_2504_14273.EllipticMirrorBCOV
public import Papers.arxiv_2504_14273.MirrorTruncationEngine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-1 Closed-Form Virtual Constants and Degree-2 Graph Residue Reductions

Shared contour-residue evaluators, degree-$1$ closed-form virtual structure constants, and general
degree-$2$ graph-by-graph sequential residue reductions for complete intersections in weighted
projective space $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$, proved under standard Lean axioms.

## Main declarations

- **Contour residue evaluators**:
  `residue_at_of_bezout`, `residue_simple_pole`, `residue_bezout_one`, `residue_bezout_two`,
  `residue_bezout_three`, `residue_bezout_four`, `res_poly0`, `res_poly1`, `res_poly2`, `res_poly3`,
  `residue_div_pow_mul_const_sub_one`, `residue_div_pow_mul_const_sub_two`,
  `residue_div_pow_mul_const_sub_three`.
- **Degree-$1$ closed forms and degree-$2$ sequential graph residue reductions**:
  `genusZeroVirtualConst_one_hypersurface_of_div`, `ellipticVirtualConst_one_closed_eq`,
  `ellipticVirtualConst_one_hypersurface_eq`, `genusZeroVirtualConst_two_eq_of_sel`,
  `resTypeI_two_indiscrete_eq_of_sel`, `resTypeI_two_part11_eq_of_sel`,
  `resTypeII_two_eq_of_sel`, `resTypeIII_two_eq_of_sel`.

## Source correspondence

In `sigma26-023.tex` (`arXiv:2504.14273v5`, SIGMA 22 (2026), 023):
- Section 3, lines 185–210: genus-$0$ virtual structure constants at $d = 1, 2$.
- Section 4, lines 299–395: Type (i)–(iv) elliptic graph residues at $d = 1, 2$.
- Section 5, lines 400–990: explicit residue reductions across Fano and Calabi–Yau examples.
-/

public section

open Filter Topology Complex

namespace Papers.arxiv_2504_14273

open scoped BigOperators

noncomputable section

/-! ### 1. Bézout, Simple-Pole, Taylor, and Linear-Denominator Contour Residue Evaluators -/

/-- Punctured-neighborhood filter helper excluding two distinct auxiliary points `q₁, q₂` away from
`p`. -/
theorem eventually_nhdsNE_ne₂ (p q₁ q₂ : ℂ) (h₁ : p ≠ q₁) (h₂ : p ≠ q₂) :
    ∀ᶠ z in 𝓝[≠] p, z ≠ p ∧ z ≠ q₁ ∧ z ≠ q₂ := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h₁),
    eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h₂)] with z hz hz₁ hz₂
  exact ⟨hz, hz₁, hz₂⟩

/-- General Bézout polynomial-division contour residue formula at `z = p` of pole order `M + 1`. -/
theorem residue_at_of_bezout {f P Q R : ℂ → ℂ} {M : ℕ} (c : ℕ → ℂ) (p : ℂ)
    (hf : ∀ᶠ z in 𝓝[≠] p, f z = P (z - p) / ((z - p) ^ (M + 1) * Q (z - p)))
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hcong : ∀ t : ℂ, P t - Q t * (∑ r ∈ Finset.range (M + 1), c r * t ^ r) = t ^ (M + 1) * R t) :
    TauCeti.Contour.residue f p = c M := by
  rw [TauCeti.Contour.residue_congr_nhdsNE hf]
  exact residue_div_pow_mul_of_sub_eq_sum c p hP hQ hR hQ0 hcong

/-- Simple-pole contour residue evaluator at `z = p`. -/
theorem residue_simple_pole {f P Q : ℂ → ℂ} (p : ℂ) (hP : AnalyticAt ℂ P 0)
    (hQ : AnalyticAt ℂ Q 0) (hQ0 : Q 0 ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] p, f z = P (z - p) / ((z - p) * Q (z - p))) :
    TauCeti.Contour.residue f p = P 0 / Q 0 := by
  have hf' : f =ᶠ[𝓝[≠] p] fun z ↦ (P (z - p) / Q (z - p)) / (z - p) ^ (0 + 1) := by
    filter_upwards [hf] with z hz
    rw [hz, zero_add, pow_one, div_div, mul_comm (Q (z - p)) (z - p)]
  have hsub : AnalyticAt ℂ (fun z ↦ z - p) p := analyticAt_id.sub analyticAt_const
  have hana : AnalyticAt ℂ (fun z ↦ P (z - p) / Q (z - p)) p :=
    (hP.comp_of_eq hsub (sub_self p)).div (hQ.comp_of_eq hsub (sub_self p)) (by simpa using hQ0)
  rw [TauCeti.Contour.residue_congr_nhdsNE hf',
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt (k := 0) hana]
  simp

/-- Second-order pole Bézout contour residue evaluator at `z = p`. -/
theorem residue_bezout_one {f P Q R : ℂ → ℂ} (c₀ c₁ p : ℂ)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] p, f z = P (z - p) / ((z - p) ^ 2 * Q (z - p)))
    (hcong : ∀ t : ℂ, P t - Q t * (c₀ + c₁ * t) = t ^ 2 * R t) :
    TauCeti.Contour.residue f p = c₁ := by
  let c : ℕ → ℂ := fun r ↦ if r = 0 then c₀ else c₁
  rw [TauCeti.Contour.residue_congr_nhdsNE hf]
  simpa [c] using residue_div_pow_mul_of_sub_eq_sum (M := 1) c p hP hQ hR hQ0 fun t ↦ by
    simpa [c, Finset.sum_range_succ] using hcong t

/-- Third-order pole Bézout contour residue evaluator at `z = p`. -/
theorem residue_bezout_two {f P Q R : ℂ → ℂ} (c₀ c₁ c₂ p : ℂ)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] p, f z = P (z - p) / ((z - p) ^ 3 * Q (z - p)))
    (hcong : ∀ t : ℂ, P t - Q t * (c₀ + c₁ * t + c₂ * t ^ 2) = t ^ 3 * R t) :
    TauCeti.Contour.residue f p = c₂ := by
  let c : ℕ → ℂ := fun r ↦ if r = 0 then c₀ else if r = 1 then c₁ else c₂
  rw [TauCeti.Contour.residue_congr_nhdsNE hf]
  simpa [c] using residue_div_pow_mul_of_sub_eq_sum (M := 2) c p hP hQ hR hQ0 fun t ↦ by
    simpa [c, Finset.sum_range_succ, add_assoc] using hcong t

/-- Fourth-order pole Bézout contour residue evaluator at `z = p`. -/
theorem residue_bezout_three {f P Q R : ℂ → ℂ} (c₀ c₁ c₂ c₃ p : ℂ)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] p, f z = P (z - p) / ((z - p) ^ 4 * Q (z - p)))
    (hcong : ∀ t : ℂ, P t - Q t * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) = t ^ 4 * R t) :
    TauCeti.Contour.residue f p = c₃ := by
  let c : ℕ → ℂ := fun r ↦ if r = 0 then c₀ else if r = 1 then c₁ else if r = 2 then c₂ else c₃
  rw [TauCeti.Contour.residue_congr_nhdsNE hf]
  simpa [c] using residue_div_pow_mul_of_sub_eq_sum (M := 3) c p hP hQ hR hQ0 fun t ↦ by
    simpa [c, Finset.sum_range_succ, add_assoc] using hcong t

/-- Fifth-order pole Bézout contour residue evaluator at `z = p`. -/
theorem residue_bezout_four {f P Q R : ℂ → ℂ} (c₀ c₁ c₂ c₃ c₄ p : ℂ)
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0) (hQ0 : Q 0 ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] p, f z = P (z - p) / ((z - p) ^ 5 * Q (z - p)))
    (hcong : ∀ t : ℂ,
      P t - Q t * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) = t ^ 5 * R t) :
    TauCeti.Contour.residue f p = c₄ := by
  let c : ℕ → ℂ := fun r ↦
    if r = 0 then c₀ else if r = 1 then c₁ else if r = 2 then c₂ else if r = 3 then c₃ else c₄
  rw [TauCeti.Contour.residue_congr_nhdsNE hf]
  simpa [c] using residue_div_pow_mul_of_sub_eq_sum (M := 4) c p hP hQ hR hQ0 fun t ↦ by
    simpa [c, Finset.sum_range_succ, add_assoc] using hcong t

/-- Taylor simple-pole residue at `0`: $\mathrm{Res}_{z=0}((c_0 + z H(z)) / z) = c_0$. -/
theorem residue_taylor_zero_at_zero {f H : ℂ → ℂ} (c₀ : ℂ) (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = (c₀ + z * H z) / z) : TauCeti.Contour.residue f 0 = c₀ := by
  simpa using residue_simple_pole (P := fun t ↦ c₀ + t * H t) (Q := fun _ ↦ 1) 0 (by fun_prop)
    analyticAt_const one_ne_zero (by filter_upwards [hf] with z hz; simpa using hz)

/-- Taylor double-pole residue at `0`:
$\mathrm{Res}_{z=0}((c_0 + c_1 z + z^2 H(z)) / z^2) = c_1$. -/
theorem residue_taylor_one_at_zero {f H : ℂ → ℂ} (c₀ c₁ : ℂ) (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = (c₀ + c₁ * z + z ^ 2 * H z) / z ^ 2) :
    TauCeti.Contour.residue f 0 = c₁ :=
  residue_bezout_one (P := fun t ↦ c₀ + c₁ * t + t ^ 2 * H t) (Q := fun _ ↦ 1) (R := H) c₀ c₁ 0
    (by fun_prop) analyticAt_const hH one_ne_zero
    (by filter_upwards [hf] with z hz; simpa using hz) (fun _ ↦ by ring)

/-- Taylor triple-pole residue at `0`. -/
theorem residue_taylor_two_at_zero {f H : ℂ → ℂ} (c₀ c₁ c₂ : ℂ) (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = (c₀ + c₁ * z + c₂ * z ^ 2 + z ^ 3 * H z) / z ^ 3) :
    TauCeti.Contour.residue f 0 = c₂ :=
  residue_bezout_two (P := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + t ^ 3 * H t) (Q := fun _ ↦ 1)
    (R := H) c₀ c₁ c₂ 0 (by fun_prop) analyticAt_const hH one_ne_zero
    (by filter_upwards [hf] with z hz; simpa using hz) (fun _ ↦ by ring)

/-- Taylor quadruple-pole residue at `0`. -/
theorem residue_taylor_three_at_zero {f H : ℂ → ℂ} (c₀ c₁ c₂ c₃ : ℂ) (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      f z = (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + z ^ 4 * H z) / z ^ 4) :
    TauCeti.Contour.residue f 0 = c₃ :=
  residue_bezout_three (P := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + t ^ 4 * H t)
    (Q := fun _ ↦ 1) (R := H) c₀ c₁ c₂ c₃ 0 (by fun_prop) analyticAt_const hH one_ne_zero
    (by filter_upwards [hf] with z hz; simpa using hz) (fun _ ↦ by ring)

/-- Polynomial-quotient simple-pole residue evaluator at `0`. -/
theorem res_poly0 {f : ℂ → ℂ} (c₀ : ℂ) (H : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0 := by fun_prop)
    (hf : ∀ z : ℂ, f z = (c₀ + z * H z) / z := by intro _; ring) :
    TauCeti.Contour.residue f 0 = c₀ :=
  residue_taylor_zero_at_zero c₀ hH (Filter.Eventually.of_forall hf)

/-- Polynomial-quotient double-pole residue evaluator at `0`. -/
theorem res_poly1 {f : ℂ → ℂ} (c₀ c₁ : ℂ) (H : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0 := by fun_prop)
    (hf : ∀ z : ℂ, f z = (c₀ + c₁ * z + z ^ 2 * H z) / z ^ 2 := by intro _; ring) :
    TauCeti.Contour.residue f 0 = c₁ :=
  residue_taylor_one_at_zero c₀ c₁ hH (Filter.Eventually.of_forall hf)

/-- Polynomial-quotient triple-pole residue evaluator at `0`. -/
theorem res_poly2 {f : ℂ → ℂ} (c₀ c₁ c₂ : ℂ) (H : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0 := by fun_prop)
    (hf : ∀ z : ℂ, f z = (c₀ + c₁ * z + c₂ * z ^ 2 + z ^ 3 * H z) / z ^ 3 := by intro _; ring) :
    TauCeti.Contour.residue f 0 = c₂ :=
  residue_taylor_two_at_zero c₀ c₁ c₂ hH (Filter.Eventually.of_forall hf)

/-- Polynomial-quotient quadruple-pole residue evaluator at `0`. -/
theorem res_poly3 {f : ℂ → ℂ} (c₀ c₁ c₂ c₃ : ℂ) (H : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0 := by fun_prop)
    (hf : ∀ z : ℂ,
      f z = (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + z ^ 4 * H z) / z ^ 4 := by intro _; ring) :
    TauCeti.Contour.residue f 0 = c₃ :=
  residue_taylor_three_at_zero c₀ c₁ c₂ c₃ hH (Filter.Eventually.of_forall hf)

/-- Residue at `0` of $(p_0 + z H(z)) / (z (u - z))$ for $u \neq 0$. -/
theorem residue_div_pow_mul_const_sub_one {f H : ℂ → ℂ} (p₀ u : ℂ) (hu : u ≠ 0)
    (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = (p₀ + z * H z) / (z * (u - z))) :
    TauCeti.Contour.residue f 0 = p₀ / u := by
  simpa using residue_simple_pole (P := fun t ↦ p₀ + t * H t) (Q := fun t ↦ u - t) 0
    (by fun_prop) (by fun_prop) (by simpa using hu)
    (by filter_upwards [hf] with z hz; simpa using hz)

/-- Residue at `0` of $(p_0 + p_1 z + z^2 H(z)) / (z^2 (u - z))$ for $u \neq 0$. -/
theorem residue_div_pow_mul_const_sub_two {f H : ℂ → ℂ} (p₀ p₁ u : ℂ) (hu : u ≠ 0)
    (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = (p₀ + p₁ * z + z ^ 2 * H z) / (z ^ 2 * (u - z))) :
    TauCeti.Contour.residue f 0 = (p₀ + p₁ * u) / u ^ 2 :=
  residue_bezout_one (P := fun t ↦ p₀ + p₁ * t + t ^ 2 * H t) (Q := fun t ↦ u - t)
    (R := fun t ↦ H t + (p₀ + p₁ * u) / u ^ 2) (p₀ / u) ((p₀ + p₁ * u) / u ^ 2) 0
    (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using hu)
    (by filter_upwards [hf] with z hz; simpa using hz) (fun _ ↦ by field_simp [hu]; ring)

/-- Residue at `0` of $(p_0 + p_1 z + p_2 z^2 + z^3 H(z)) / (z^3 (u - z))$ for $u \neq 0$. -/
theorem residue_div_pow_mul_const_sub_three {f H : ℂ → ℂ} (p₀ p₁ p₂ u : ℂ) (hu : u ≠ 0)
    (hH : AnalyticAt ℂ H 0)
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      f z = (p₀ + p₁ * z + p₂ * z ^ 2 + z ^ 3 * H z) / (z ^ 3 * (u - z))) :
    TauCeti.Contour.residue f 0 = (p₀ + p₁ * u + p₂ * u ^ 2) / u ^ 3 :=
  residue_bezout_two (P := fun t ↦ p₀ + p₁ * t + p₂ * t ^ 2 + t ^ 3 * H t) (Q := fun t ↦ u - t)
    (R := fun t ↦ H t + (p₀ + p₁ * u + p₂ * u ^ 2) / u ^ 3) (p₀ / u) ((p₀ + p₁ * u) / u ^ 2)
    ((p₀ + p₁ * u + p₂ * u ^ 2) / u ^ 3) 0 (by fun_prop) (by fun_prop) (by fun_prop)
    (by simpa using hu) (by filter_upwards [hf] with z hz; simpa using hz)
    (fun _ ↦ by field_simp [hu]; ring)

private lemma prod_range_sub_cast_eq_factorial :
    ∀ r : ℕ, (∏ i ∈ Finset.range r, ((r - i : ℕ) : ℂ)) = (r.factorial : ℂ)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.prod_range_succ']
    simp [prod_range_sub_cast_eq_factorial r, Nat.factorial_succ, mul_comm]

private lemma prod_ico_sub_cast_eq_factorial :
    ∀ r : ℕ, (∏ j ∈ Finset.Ico 1 r, ((r - j : ℕ) : ℂ)) = ((r - 1).factorial : ℂ)
  | 0 => by simp
  | r + 1 => by
    have hbij : (∏ j ∈ Finset.Ico 1 (r + 1), ((r + 1 - j : ℕ) : ℂ)) =
        ∏ i ∈ Finset.range r, ((r - i : ℕ) : ℂ) :=
      Finset.prod_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨i + 1,
          Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 1; omega)
    rw [hbij, prod_range_sub_cast_eq_factorial r, Nat.add_sub_cancel]

/-- Evaluation of `polyQ a 0 1` as $\prod_{i=1}^N (a_i - 1)!$. -/
theorem polyQ_zero_one {N : ℕ} (a : Fin N → ℕ) :
    polyQ a 0 1 = ∏ i : Fin N, ((a i - 1).factorial : ℂ) := by
  rw [polyQ_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h0 : ∀ j ∈ Finset.Ico 1 (a i),
      (j : ℂ) * 0 + (((a i - j : ℕ) : ℂ)) * 1 = (((a i - j : ℕ) : ℂ)) := fun _ _ ↦ by ring
  rw [Finset.prod_congr rfl h0, prod_ico_sub_cast_eq_factorial]

/-- Evaluation of `polyW p 0 1 = 1` for $p \ge 1$. -/
theorem polyW_zero_one_of_pos {p : ℕ} (hp : 1 ≤ p) : polyW p 0 1 = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  rw [polyW_def, Finset.sum_range_succ']; simp

/-- Explicit polynomial forms of `polyW 2 z₀ 1` and `polyW 3 z₀ 1`. -/
theorem polyW_two_three (z₀ : ℂ) :
    polyW 2 z₀ 1 = z₀ + 1 ∧ polyW 3 z₀ 1 = z₀ ^ 2 + z₀ + 1 := by
  refine ⟨?_, ?_⟩ <;> · simp [polyW_def, Finset.sum_range_succ]; ring

/-! ### 2. Degree-1 Closed Forms & Degree-2 Graph Residue Reductions -/

/-- Contrapositive vanishing form of `genusZeroVirtualConst_selectionRule`. -/
theorem genusZeroVirtualConst_eq_zero_of_not_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {α β d : ℕ} {n : Fin (N - m) → ℕ} (ha : ∀ i, 1 ≤ a i) (hd : 1 ≤ d)
    (hnsel : firstChernCoeff a k * (d : ℤ) + ((N : ℤ) - m - 2) ≠
      (α : ℤ) + (β : ℤ) + ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) :
    genusZeroVirtualConst a k α β d n = 0 :=
  by_contradiction fun hne ↦ hnsel (genusZeroVirtualConst_selectionRule ha hd hne)

/-- Degree-$1$ genus-$0$ residue reduction for hypersurfaces when `polyE (k 0) z₀ 1 / polyQ a z₀ 1`
factors locally as `z₀ * E_red z₀`. -/
theorem genusZeroVirtualConst_one_hypersurface_of_div {N : ℕ} {a : Fin N → ℕ}
    {k : Fin 1 → ℕ} {α β : ℕ} {n : Fin (N - 1) → ℕ} {E_red : ℂ → ℂ} (ha : ∀ i, 0 < a i)
    (hα : α + 1 ≤ N) (hsel : (firstChernCoeff a k : ℤ) + ((N : ℤ) - 1 - 2) =
      (α : ℤ) + β + ∑ p : Fin (N - 1), (n p : ℤ) * ((p.val : ℤ) - 1))
    (hdiv : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ), polyE (k 0) z₀ 1 / polyQ a z₀ 1 = z₀ * E_red z₀) :
    genusZeroVirtualConst a k α β 1 n = TauCeti.Contour.residue (fun z₀ ↦
      (E_red z₀ * ∏ p : Fin (N - 1), (polyW p.val z₀ 1) ^ (n p)) /
        ((∏ i : Fin N, (a i : ℂ)) ^ 2 * z₀ ^ (N - 1 - α))) 0 := by
  rw [genusZeroVirtualConst_one_eq_of_sel ha hsel]
  refine TauCeti.Contour.residue_congr_nhdsNE ?_
  filter_upwards [self_mem_nhdsWithin, hdiv] with z₀ hz₀ hE
  have hz₀' : z₀ ≠ 0 := hz₀
  have hpow : z₀ ^ N = (z₀ ^ α * z₀) * z₀ ^ (N - 1 - α) := by
    conv_lhs => rw [show N = α + 1 + (N - 1 - α) by omega]
    ring
  rw [Fin.prod_univ_one, hE, hpow, div_mul_eq_mul_div, div_mul_eq_mul_div,
    show z₀ ^ α * (z₀ * E_red z₀) * ∏ p : Fin (N - 1), (polyW p.val z₀ 1) ^ (n p) =
      (z₀ ^ α * z₀) * (E_red z₀ * ∏ p : Fin (N - 1), (polyW p.val z₀ 1) ^ (n p)) by ring,
    show (∏ i : Fin N, (a i : ℂ)) ^ 2 * ((z₀ ^ α * z₀) * z₀ ^ (N - 1 - α)) =
      (z₀ ^ α * z₀) * ((∏ i : Fin N, (a i : ℂ)) ^ 2 * z₀ ^ (N - 1 - α)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero α hz₀') hz₀')]

/-- **General closed-form degree-$1$ elliptic virtual structure constant** for any weighted complete
intersection $P(a_1, \dots, a_N \mid k_1, \dots, k_m)$ satisfying $m + 1 \le N$. -/
theorem ellipticVirtualConst_one_closed_eq {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hmN : m + 1 ≤ N) (ha : ∀ i, 0 < a i) (hk : ∀ l, 0 < k l) {n : Fin (N - m) → ℕ}
    (hn0 : n ⟨0, by omega⟩ = 0) (hsel : SatisfiesGWSelectionRule a k 1 1 n) :
    ellipticVirtualConst a k 1 n =
      ((chernCoeff a k (N - m - 1) : ℂ) *
          ∏ l : Fin m, ((k l : ℂ) * ((k l).factorial : ℂ))) /
        (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * ∏ i : Fin N, ((a i - 1).factorial : ℂ)) +
      resTypeIV a k 1 n := by
  rw [ellipticVirtualConst_one_eq_of_sel hmN ha hk hsel]
  congr 1
  let E_bar : Fin m → ℂ → ℂ := fun l z₀ ↦
    ∏ j ∈ Finset.range (k l), ((j : ℂ) * z₀ + ((k l - j : ℕ) : ℂ) * 1)
  let P : ℂ → ℂ := fun z₀ ↦ (chernCoeff a k (N - m - 1) : ℂ) *
    (∏ l : Fin m, (k l : ℂ) * E_bar l z₀) * ∏ p : Fin (N - m), (polyW p.val z₀ 1) ^ (n p)
  let Q : ℂ → ℂ := fun z₀ ↦ 24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * polyQ a z₀ 1 * (1 - z₀)
  have hP_an : AnalyticAt ℂ P 0 := (analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun l _ ↦ analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun _ _ ↦ by fun_prop))).mul
    (Finset.analyticAt_fun_prod _ fun p _ ↦ (analyticAt_polyW_left p.val 1 0).pow (n p))
  have hQ_an : AnalyticAt ℂ Q 0 :=
    (analyticAt_const.mul (analyticAt_polyQ_left a 1 0)).mul (analyticAt_const.sub analyticAt_id)
  have hQ0_val : Q 0 = 24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 *
      ∏ i : Fin N, ((a i - 1).factorial : ℂ) := by
    dsimp [Q]; rw [polyQ_zero_one, sub_zero, mul_one]
  have hQ0 : Q 0 ≠ 0 := by
    rw [hQ0_val]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (ha i).ne')))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hP0_val : P 0 = (chernCoeff a k (N - m - 1) : ℂ) *
      ∏ l : Fin m, ((k l : ℂ) * ((k l).factorial : ℂ)) := by
    dsimp only [P, E_bar]
    have hE0 : ∀ l : Fin m,
        (∏ j ∈ Finset.range (k l), ((j : ℂ) * 0 + ((k l - j : ℕ) : ℂ) * 1)) =
          ((k l).factorial : ℂ) := fun l ↦ by
      have h0 : ∀ j ∈ Finset.range (k l),
          (j : ℂ) * 0 + ((k l - j : ℕ) : ℂ) * 1 = ((k l - j : ℕ) : ℂ) := fun _ _ ↦ by ring
      rw [Finset.prod_congr rfl h0, prod_range_sub_cast_eq_factorial]
    have hW0 : (∏ p : Fin (N - m), (polyW p.val 0 1) ^ (n p)) = 1 := Finset.prod_eq_one fun p _ ↦ by
      rcases Nat.eq_zero_or_pos p.val with hp0 | hp1
      · rw [show p = ⟨0, by omega⟩ from Fin.ext hp0, hn0, pow_zero]
      · rw [polyW_zero_one_of_pos hp1, one_pow]
    simp_rw [hE0, hW0, mul_one]
  have hf : ∀ᶠ z₀ in 𝓝[≠] (0 : ℂ),
      (topChernPoly a k z₀ / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * z₀ ^ N)) *
        ((∏ l : Fin m, polyE (k l) z₀ 1) / (polyQ a z₀ 1 * (1 - z₀))) *
        (∏ p : Fin (N - m), (polyW p.val z₀ 1) ^ (n p)) =
      P (z₀ - 0) / ((z₀ - 0) * Q (z₀ - 0)) := by
    filter_upwards [self_mem_nhdsWithin] with z₀ hz₀
    have hz₀' : z₀ ≠ 0 := hz₀
    have hE_split : (∏ l : Fin m, polyE (k l) z₀ 1) =
        (∏ l : Fin m, (k l : ℂ) * E_bar l z₀) * z₀ ^ m := by
      have hfactor : ∀ l : Fin m, polyE (k l) z₀ 1 = ((k l : ℂ) * E_bar l z₀) * z₀ := fun l ↦ by
        rw [polyE_def, Finset.prod_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        dsimp only [E_bar]; ring
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hpow_N : z₀ ^ N = (z₀ ^ (N - m - 1) * z₀ ^ m) * z₀ := by
      conv_lhs => rw [show N = (N - m - 1) + m + 1 by omega]
      ring
    rw [topChernPoly_def, hE_split, sub_zero]
    dsimp only [P, Q]
    rw [div_mul_div_comm, div_mul_eq_mul_div, hpow_N]
    set E' := ∏ l : Fin m, (k l : ℂ) * E_bar l z₀
    set W' := ∏ p : Fin (N - m), (polyW p.val z₀ 1) ^ (n p)
    rw [show (chernCoeff a k (N - m - 1) : ℂ) * z₀ ^ (N - m - 1) * (E' * z₀ ^ m) * W' =
        (z₀ ^ (N - m - 1) * z₀ ^ m) * ((chernCoeff a k (N - m - 1) : ℂ) * E' * W') by ring,
      show 24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * ((z₀ ^ (N - m - 1) * z₀ ^ m) * z₀) *
          (polyQ a z₀ 1 * (1 - z₀)) =
        (z₀ ^ (N - m - 1) * z₀ ^ m) *
          (z₀ * (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * polyQ a z₀ 1 * (1 - z₀))) by ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hz₀') (pow_ne_zero _ hz₀'))]
  rw [residue_simple_pole 0 hP_an hQ_an hQ0 hf, hP0_val, hQ0_val]

/-- Closed-form degree-$1$ elliptic virtual structure constant specialized to hypersurfaces
($m = 1$). -/
theorem ellipticVirtualConst_one_hypersurface_eq {N : ℕ} {a : Fin N → ℕ} {k : Fin 1 → ℕ}
    (hmN : 2 ≤ N) (ha : ∀ i, 0 < a i) (hk : 0 < k 0) {n : Fin (N - 1) → ℕ}
    (hn0 : n ⟨0, by omega⟩ = 0) (hsel : SatisfiesGWSelectionRule a k 1 1 n) :
    ellipticVirtualConst a k 1 n =
      ((chernCoeff a k (N - 2) : ℂ) * (k 0 : ℂ) * ((k 0).factorial : ℂ)) /
          (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2 * ∏ i : Fin N, ((a i - 1).factorial : ℂ)) +
        resTypeIV a k 1 n := by
  rw [ellipticVirtualConst_one_closed_eq hmN ha (fun l ↦ by fin_cases l; exact hk) hn0 hsel,
    Fin.prod_univ_one, show N - 1 - 1 = N - 2 by omega, ← mul_assoc]

private lemma homog_E_div_Q {N m L : ℕ} (a : Fin N → ℕ) (k : Fin m → ℕ) (ha : ∀ i, 1 ≤ a i)
    {f g : (Fin L → ℂ) → ℂ} (hf : IsComplexHomogeneous 1 f) (hg : IsComplexHomogeneous 1 g) :
    IsComplexHomogeneous ((m : ℤ) + (N : ℤ) - firstChernCoeff a k)
      (fun v ↦ (∏ l : Fin m, polyE (k l) (f v) (g v)) / polyQ a (f v) (g v)) := by
  have hq := hf.polyQ a hg
  have hdegq : (∑ i : Fin N, ((a i - 1 : ℕ) : ℤ)) = (∑ i : Fin N, (a i : ℤ)) - N := by
    rw [show (∑ i : Fin N, ((a i - 1 : ℕ) : ℤ)) = ∑ i : Fin N, ((a i : ℤ) - 1) from
      Finset.sum_congr rfl fun i _ ↦ by have := ha i; omega, Finset.sum_sub_distrib]; simp
  rw [hdegq] at hq
  have hd := (IsComplexHomogeneous.prod Finset.univ fun l _ ↦ hf.polyE (k l) hg).div hq
  rwa [show (∑ l : Fin m, ((k l : ℤ) + 1)) - ((∑ i : Fin N, (a i : ℤ)) - N) =
      (m : ℤ) + N - firstChernCoeff a k by
    rw [Finset.sum_add_distrib, firstChernCoeff_def]; simp; ring] at hd

private lemma homog_inv_pow {L : ℕ} (N : ℕ) {f : (Fin L → ℂ) → ℂ} (hf : IsComplexHomogeneous 1 f) :
    IsComplexHomogeneous (-(N : ℤ)) (fun v ↦ 1 / (f v) ^ N) := by
  have h := (IsComplexHomogeneous.const 1).div (hf.pow N)
  rwa [show (0 : ℤ) - (N : ℤ) * 1 = -(N : ℤ) by ring] at h

private lemma homog_prod_k {m L : ℕ} (k : Fin m → ℕ) {f : (Fin L → ℂ) → ℂ}
    (hf : IsComplexHomogeneous 1 f) :
    IsComplexHomogeneous (m : ℤ) (fun v ↦ ∏ l : Fin m, (k l : ℂ) * f v) := by
  simpa using IsComplexHomogeneous.prod Finset.univ
    (fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) ↦ hf.const_mul (k l : ℂ))

/-- **Degree-$2$ genus-$0$ sequential residue reduction**: eliminates $z_2 = 1$ under the genus-$0$
selection rule, reducing `genusZeroVirtualConst a k α β 2 n` to the sum of residues at $z_1 = 0$ and
$z_1 = 1/2$. -/
theorem genusZeroVirtualConst_two_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    {α β : ℕ} {n : Fin (N - m) → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hsel : firstChernCoeff a k * 2 + ((N : ℤ) - m - 2) =
      (α : ℤ) + (β : ℤ) + ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1)) :
    let g : ℂ → ℂ := fun z₁ ↦ TauCeti.Contour.residue
      (fun z₀ ↦ genusZeroIntegrand a k α β 2 (by decide) n z₀ ![z₁, 1]) 0
    genusZeroVirtualConst a k α β 2 n =
      TauCeti.Contour.residue g 0 + TauCeti.Contour.residue g (1 / 2) := by
  intro g; rw [genusZeroVirtualConst_of_pos a k α β (by decide : 1 ≤ 2) n]
  let F₃ : (Fin 3 → ℂ) → ℂ := fun v ↦ genusZeroIntegrand a k α β 2 (by decide) n (v 0) ![v 1, v 2]
  have hv0 := IsComplexHomogeneous.coord (n := 3) 0
  have hv1 := IsComplexHomogeneous.coord (n := 3) 1
  have hv2 := IsComplexHomogeneous.coord (n := 3) 2
  have htot := (((((hv0.pow α).mul (hv2.pow β)).div
    ((IsComplexHomogeneous.const ((∏ i : Fin N, (a i : ℂ)) ^ 3)).mul
      ((hv0.pow N).mul ((hv1.pow N).mul (hv2.pow N))))).mul
    ((homog_E_div_Q a k ha hv0 hv1).mul (homog_E_div_Q a k ha hv1 hv2))).mul
    ((IsComplexHomogeneous.const 1).div
      ((homog_prod_k k hv1).mul (((hv1.const_mul 2).sub hv0).sub hv2)))).mul
    (IsComplexHomogeneous.prod Finset.univ fun p (_ : p ∈ Finset.univ) ↦
      ((hv0.polyW p.val hv1).add (hv1.polyW p.val hv2)).pow (n p))
  have hdeg : ((α : ℤ) * 1 + (β : ℤ) * 1 - (0 + ((N : ℤ) * 1 + ((N : ℤ) * 1 + (N : ℤ) * 1)))) +
      (((m : ℤ) + N - firstChernCoeff a k) + ((m : ℤ) + N - firstChernCoeff a k)) +
      (0 - ((m : ℤ) + 1)) + ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) = -3 := by
    linear_combination -hsel
  rw [hdeg] at htot
  have hF₃ : IsComplexHomogeneous (-3) F₃ := by
    convert htot using 1; funext v
    exact seqChainResidue_two_genusZeroIntegrand_apply a k α β (by decide) n (v 0) (v 1) (v 2)
  have hlin := hF₃.residue_linearPole (L := fun _ ↦ 0) (fun _ _ ↦ by ring)
  rw [show (-3 : ℤ) + 1 = -2 by norm_num] at hlin
  have hG : IsComplexHomogeneous (-2) (fun zs : Fin 2 → ℂ ↦
      TauCeti.Contour.residue (fun z₀ ↦ genusZeroIntegrand a k α β 2 (by decide) n z₀ zs) 0) := by
    convert hlin using 1; funext zs; congr 1
  dsimp only [g]; exact seqChainResidue_two_homog_neg_two hG

/-- **Degree-$2$ Type (i) $\sigma = (2)$ residue reduction**: reduces
`resTypeI a k 2 n (Nat.Partition.indiscrete 2)` to residues at $z_1 = 0$ and $z_1 = 1/2$. -/
theorem resTypeI_two_indiscrete_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hm : m + 1 ≤ N) (ha : ∀ i, 1 ≤ a i) {n : Fin (N - m) → ℕ}
    (hsel : SatisfiesGWSelectionRule a k 1 2 n) :
    let g : ℂ → ℂ := fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦
      (topChernPoly a k z₀ / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 3 * z₀ ^ N)) *
        ((1 / z₁ ^ N) * ((∏ l : Fin m, polyE (k l) z₀ z₁) / (polyQ a z₀ z₁ * (z₁ - z₀))) *
          ((∏ l : Fin m, polyE (k l) z₁ 1) /
            (polyQ a z₁ 1 * (2 * z₁ - z₀ - 1) * ∏ l : Fin m, (k l : ℂ) * z₁))) *
        ∏ p : Fin (N - m), (polyW p.val z₀ z₁ + polyW p.val z₁ 1) ^ (n p)) 0
    resTypeI a k 2 n (Nat.Partition.indiscrete 2) =
      TauCeti.Contour.residue g 0 + TauCeti.Contour.residue g (1 / 2) := by
  intro g; have hdims := partitionParts_indiscrete (by decide : 1 ≤ 2)
  rw [resTypeI_def, seqArmsResidue_singleton hdims]
  let F₃ : (Fin 3 → ℂ) → ℂ := fun v ↦
    (topChernPoly a k (v 0) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 3 * (v 0) ^ N)) *
      (((1 / (v 1) ^ N) * (1 / (v 2) ^ N)) *
        ((∏ l : Fin m, polyE (k l) (v 0) (v 1)) / (polyQ a (v 0) (v 1) * (v 1 - v 0))) *
        ((∏ l : Fin m, polyE (k l) (v 1) (v 2)) /
          (polyQ a (v 1) (v 2) * (2 * v 1 - v 0 - v 2) * ∏ l : Fin m, (k l : ℂ) * v 1))) *
      ∏ p : Fin (N - m), (polyW p.val (v 0) (v 1) + polyW p.val (v 1) (v 2)) ^ (n p)
  have hflat : ∀ (z₀ : ℂ) (z : Fin 2 → ℂ),
      integrandTypeI a k 2 n (Nat.Partition.indiscrete 2) z₀
        (cast (congrArg ArmVars hdims.symm) (armVarsCons z armVarsNil)) = F₃ (Fin.cons z₀ z) := by
    intro z₀ z; rw [integrandTypeI_def]
    rw [partitionSym_indiscrete (by decide), partitionLen_indiscrete (by decide),
      seqArmsResidue_singleton_armChainFactor_two a k hdims z₀ z]
    have hW : ∀ p : ℕ, armEdgePolyWSum p z₀
        (cast (congrArg ArmVars hdims.symm) (armVarsCons z armVarsNil)) =
        polyW p z₀ (z 0) + polyW p (z 0) (z 1) := fun p ↦ by
      rw [seqArmsResidue_singleton_cast_armEdgePolyWSum p hdims, armEdgePolyWSum_def]
      simp only [List.length_singleton, Fin.sum_univ_one]
      dsimp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero]
      rw [Fin.sum_univ_two]; rfl
    simp_rw [hW]; dsimp only [F₃]
    have hc0 : Fin.cons (α := fun _ ↦ ℂ) z₀ z 0 = z₀ := rfl
    have hc1 : Fin.cons (α := fun _ ↦ ℂ) z₀ z 1 = z 0 := rfl
    have hc2 : Fin.cons (α := fun _ ↦ ℂ) z₀ z 2 = z 1 := rfl
    rw [hc0, hc1, hc2]
    simp only [Nat.sub_self, pow_zero, Finset.prod_const_one, div_one, Rat.cast_one]; ring
  have hv0 := IsComplexHomogeneous.coord (n := 3) 0
  have hv1 := IsComplexHomogeneous.coord (n := 3) 1
  have hv2 := IsComplexHomogeneous.coord (n := 3) 2
  have htc : IsComplexHomogeneous ((N - m - 1 : ℕ) : ℤ)
      (fun v : Fin 3 → ℂ ↦ topChernPoly a k (v 0)) := by
    simpa [topChernPoly_def] using (hv0.pow (N - m - 1)).const_mul (chernCoeff a k (N - m - 1))
  have he1 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1) (fun v : Fin 3 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 0) (v 1)) / (polyQ a (v 0) (v 1) * (v 1 - v 0))) := by
    convert (homog_E_div_Q a k ha hv0 hv1).div (hv1.sub hv0) using 1; funext v; rw [div_div]
  have he2 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1 - m) (fun v : Fin 3 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 1) (v 2)) /
        (polyQ a (v 1) (v 2) * (2 * v 1 - v 0 - v 2) * ∏ l : Fin m, (k l : ℂ) * v 1)) := by
    convert ((homog_E_div_Q a k ha hv1 hv2).div (((hv1.const_mul 2).sub hv0).sub hv2)).div
      (homog_prod_k k hv1) using 1
    funext v; rw [div_div, div_div, mul_assoc]
  have htot := ((htc.div ((IsComplexHomogeneous.const (24 * (∏ i : Fin N, (a i : ℂ)) ^ 3)).mul
    (hv0.pow N))).mul ((((homog_inv_pow N hv1).mul (homog_inv_pow N hv2)).mul he1).mul he2)).mul
    (IsComplexHomogeneous.prod Finset.univ fun p (_ : p ∈ Finset.univ) ↦
      ((hv0.polyW p.val hv1).add (hv1.polyW p.val hv2)).pow (n p))
  have hNm : ((N - m - 1 : ℕ) : ℤ) = (N : ℤ) - m - 1 := by omega
  rw [satisfiesGWSelectionRule_one_iff] at hsel
  have hdeg : (((N - m - 1 : ℕ) : ℤ) - (0 + (N : ℤ) * 1)) +
      (((-(N : ℤ) + -(N : ℤ)) + ((m : ℤ) + N - firstChernCoeff a k - 1)) +
        ((m : ℤ) + N - firstChernCoeff a k - 1 - m)) +
      ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) = -3 := by rw [hNm]; linear_combination -hsel
  have hF₃ : IsComplexHomogeneous (-3) F₃ := by rwa [hdeg] at htot
  have hlin := hF₃.residue_linearPole (L := fun _ ↦ 0) (fun _ _ ↦ by ring)
  rw [show (-3 : ℤ) + 1 = -2 by norm_num] at hlin
  rw [show (fun z : Fin 2 → ℂ ↦ TauCeti.Contour.residue (fun z₀ ↦
      integrandTypeI a k 2 n (Nat.Partition.indiscrete 2) z₀
        (cast (congrArg ArmVars hdims.symm) (armVarsCons z armVarsNil))) 0) =
    fun z : Fin 2 → ℂ ↦ TauCeti.Contour.residue (fun z₀ ↦ F₃ (Fin.cons z₀ z)) 0 from
      funext fun z ↦ congrArg (TauCeti.Contour.residue · 0) (funext fun z₀ ↦ hflat z₀ z),
    seqChainResidue_two_homog_neg_two hlin]
  have hval : ∀ z₁ : ℂ, TauCeti.Contour.residue (fun z₀ ↦ F₃ (Fin.cons z₀ ![z₁, 1])) 0 = g z₁ := by
    intro z₁; dsimp only [g]; congr 1; funext z₀; dsimp only [F₃]
    have hc0 : Fin.cons (α := fun _ ↦ ℂ) z₀ ![z₁, 1] 0 = z₀ := rfl
    have hc1 : Fin.cons (α := fun _ ↦ ℂ) z₀ ![z₁, 1] 1 = z₁ := rfl
    have hc2 : Fin.cons (α := fun _ ↦ ℂ) z₀ ![z₁, 1] 2 = 1 := rfl
    rw [hc0, hc1, hc2, one_pow, div_one, mul_one]
  simp_rw [hval]

/-- **Degree-$2$ Type (i) $\sigma = (1, 1)$ residue reduction**: reduces `resTypeI a k 2 n part11`
by setting the second arm variable $z_{2,1} = 1$ and taking residues at $z_0 = 0$, then
$z_1 = 0$. -/
theorem resTypeI_two_part11_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (hm : m + 1 ≤ N) (ha : ∀ i, 1 ≤ a i) {n : Fin (N - m) → ℕ}
    (hsel : SatisfiesGWSelectionRule a k 1 2 n) :
    resTypeI a k 2 n part11 =
      TauCeti.Contour.residue (fun z₁ ↦ TauCeti.Contour.residue (fun z₀ ↦
        ((1 / 2 : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 3 * z₀ ^ N)) *
          (topChernPoly a k z₀ / (∏ l : Fin m, (k l : ℂ) * z₀)) *
          ((1 / z₁ ^ N) * (((∏ l : Fin m, polyE (k l) z₀ z₁) / (polyQ a z₀ z₁ * (z₁ - z₀))) *
            ((∏ l : Fin m, polyE (k l) z₀ 1) / (polyQ a z₀ 1 * (1 - z₀))))) *
          ∏ p : Fin (N - m), (polyW p.val z₀ z₁ + polyW p.val z₀ 1) ^ (n p)) 0) 0 := by
  have hdims := part11_partitionParts
  rw [resTypeI_def]
  let F₃ : (Fin 3 → ℂ) → ℂ := fun v ↦
    ((1 / 2 : ℂ) / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 3 * (v 0) ^ N)) *
      (topChernPoly a k (v 0) / (∏ l : Fin m, (k l : ℂ) * (v 0))) *
      (((1 / (v 1) ^ N) * (1 / (v 2) ^ N)) *
        (((∏ l : Fin m, polyE (k l) (v 0) (v 1)) / (polyQ a (v 0) (v 1) * (v 1 - v 0))) *
          ((∏ l : Fin m, polyE (k l) (v 0) (v 2)) / (polyQ a (v 0) (v 2) * (v 2 - v 0))))) *
      ∏ p : Fin (N - m), (polyW p.val (v 0) (v 1) + polyW p.val (v 0) (v 2)) ^ (n p)
  have hflat : ∀ z₀ z₁ z₂ : ℂ, integrandTypeI a k 2 n part11 z₀
      (cast (congrArg ArmVars hdims.symm)
        (armVarsCons (fun _ ↦ z₁) (armVarsCons (fun _ ↦ z₂) armVarsNil))) =
      F₃ (Fin.cons z₀ ![z₁, z₂]) := fun z₀ z₁ z₂ ↦ by
    rw [integrandTypeI_def, part11_partitionSym, part11_partitionLen,
      seqArmsResidue_singleton_cast_armChainFactor a k hdims]
    have hW : ∀ p : ℕ, armEdgePolyWSum p z₀
        (cast (congrArg ArmVars hdims.symm)
          (armVarsCons (fun _ ↦ z₁) (armVarsCons (fun _ ↦ z₂) armVarsNil))) =
        polyW p z₀ z₁ + polyW p z₀ z₂ := fun p ↦ by
      rw [seqArmsResidue_singleton_cast_armEdgePolyWSum p hdims, armEdgePolyWSum_def]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ]; simp only [Fin.sum_univ_one]; rfl
    simp_rw [hW]; rw [armChainFactor_def]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.prod_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceSub]
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Nat.zero_lt_succ, ↓reduceDIte, mul_one,
      pow_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]; rfl
  have hv0 := IsComplexHomogeneous.coord (n := 3) 0
  have hv1 := IsComplexHomogeneous.coord (n := 3) 1
  have hv2 := IsComplexHomogeneous.coord (n := 3) 2
  have htc : IsComplexHomogeneous ((N - m - 1 : ℕ) : ℤ)
      (fun v : Fin 3 → ℂ ↦ topChernPoly a k (v 0)) := by
    simpa [topChernPoly_def] using (hv0.pow (N - m - 1)).const_mul (chernCoeff a k (N - m - 1))
  have he1 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1) (fun v : Fin 3 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 0) (v 1)) / (polyQ a (v 0) (v 1) * (v 1 - v 0))) := by
    convert (homog_E_div_Q a k ha hv0 hv1).div (hv1.sub hv0) using 1; funext v; rw [div_div]
  have he2 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1) (fun v : Fin 3 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 0) (v 2)) / (polyQ a (v 0) (v 2) * (v 2 - v 0))) := by
    convert (homog_E_div_Q a k ha hv0 hv2).div (hv2.sub hv0) using 1; funext v; rw [div_div]
  have htot := ((((IsComplexHomogeneous.const (1 / 2 : ℂ)).div
    ((IsComplexHomogeneous.const (24 * (∏ i : Fin N, (a i : ℂ)) ^ 3)).mul (hv0.pow N))).mul
    (htc.div (homog_prod_k k hv0))).mul (((homog_inv_pow N hv1).mul (homog_inv_pow N hv2)).mul
    (he1.mul he2))).mul (IsComplexHomogeneous.prod Finset.univ fun p (_ : p ∈ Finset.univ) ↦
      ((hv0.polyW p.val hv1).add (hv0.polyW p.val hv2)).pow (n p))
  have hNm : ((N - m - 1 : ℕ) : ℤ) = (N : ℤ) - m - 1 := by omega
  rw [satisfiesGWSelectionRule_one_iff] at hsel
  have hdeg : ((0 - (0 + (N : ℤ) * 1)) + (((N - m - 1 : ℕ) : ℤ) - (m : ℤ))) +
      ((-(N : ℤ) + -(N : ℤ)) +
        (((m : ℤ) + N - firstChernCoeff a k - 1) + ((m : ℤ) + N - firstChernCoeff a k - 1))) +
      ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) = -3 := by rw [hNm]; linear_combination -hsel
  have hF₃ : IsComplexHomogeneous (-3) F₃ := by rwa [hdeg] at htot
  have hres2 := hF₃.residue_linearPole (L := fun _ ↦ 0) fun _ _ ↦ by ring
  have hF_arms : ∀ c : ℂ, c ≠ 0 → ∀ zs : ArmVars (partitionParts part11),
      TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k 2 n part11 z₀ (fun i j ↦ c * zs i j)) 0 =
      c ^ (-2 : ℤ) * TauCeti.Contour.residue (fun z₀ ↦ integrandTypeI a k 2 n part11 z₀ zs) 0 := by
    have hgen : ∀ (l : List ℕ) (hl : l = [1, 1]) (c : ℂ) (hc : c ≠ 0) (zs : ArmVars l),
        TauCeti.Contour.residue (fun z₀ ↦ F₃ (Fin.cons z₀
          ![(cast (congrArg ArmVars hl) (fun i j ↦ c * zs i j)) 0 ⟨0, by simp⟩,
            (cast (congrArg ArmVars hl) (fun i j ↦ c * zs i j)) 1 ⟨0, by simp⟩])) 0 =
        c ^ (-2 : ℤ) * TauCeti.Contour.residue (fun z₀ ↦ F₃ (Fin.cons z₀
          ![(cast (congrArg ArmVars hl) zs) 0 ⟨0, by simp⟩,
            (cast (congrArg ArmVars hl) zs) 1 ⟨0, by simp⟩])) 0 ∧
        ∀ w : ArmVars l, w = cast (congrArg ArmVars hl.symm)
          (armVarsCons (fun _ ↦ (cast (congrArg ArmVars hl) w) 0 ⟨0, by simp⟩)
            (armVarsCons (fun _ ↦ (cast (congrArg ArmVars hl) w) 1 ⟨0, by simp⟩) armVarsNil)) := by
      intro l hl c hc zs; subst hl
      refine ⟨?_, fun w ↦ by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩
      have hvec : ![c * zs 0 ⟨0, by simp⟩, c * zs 1 ⟨0, by simp⟩] =
          fun i ↦ c * (![zs 0 ⟨0, by simp⟩, zs 1 ⟨0, by simp⟩] i) := by
        funext i; fin_cases i <;> rfl
      have hcast1 : (cast (congrArg ArmVars rfl) (fun i j ↦ c * zs i j)) 0 ⟨0, by simp⟩ =
          c * zs 0 ⟨0, by simp⟩ := rfl
      have hcast2 : (cast (congrArg ArmVars rfl) (fun i j ↦ c * zs i j)) 1 ⟨0, by simp⟩ =
          c * zs 1 ⟨0, by simp⟩ := rfl
      have hcast3 : (cast (congrArg ArmVars rfl) zs) 0 ⟨0, by simp⟩ = zs 0 ⟨0, by simp⟩ := rfl
      have hcast4 : (cast (congrArg ArmVars rfl) zs) 1 ⟨0, by simp⟩ = zs 1 ⟨0, by simp⟩ := rfl
      rw [hcast1, hcast2, hcast3, hcast4, hvec]
      have h := hres2 c hc ![zs 0 ⟨0, by simp⟩, zs 1 ⟨0, by simp⟩]
      rwa [show (-3 : ℤ) + 1 = -2 by norm_num] at h
    intro c hc zs; obtain ⟨hscale, hdecomp⟩ := hgen _ hdims c hc zs
    conv_lhs => rw [hdecomp (fun i j ↦ c * zs i j)]
    conv_rhs => rw [hdecomp zs]
    simp_rw [hflat]; exact hscale
  rw [seqArmsResidue_pair_one_one_homog_neg_two hdims hF_arms]
  congr 1; funext z₁; congr 1; funext z₀
  rw [hflat z₀ z₁ 1]; dsimp only [F₃]
  have hc0 : Fin.cons (α := fun _ ↦ ℂ) z₀ ![z₁, 1] 0 = z₀ := rfl
  have hc1 : Fin.cons (α := fun _ ↦ ℂ) z₀ ![z₁, 1] 1 = z₁ := rfl
  have hc2 : Fin.cons (α := fun _ ↦ ℂ) z₀ ![z₁, 1] 2 = 1 := rfl
  rw [hc0, hc1, hc2, one_pow, div_one, mul_one]

/-- **Degree-$2$ Type (ii) cyclic loop residue reduction**: reduces `resTypeII a k 2 n` to the sum
of single-variable residues at $z_0 = 0$ and $z_0 = 1$ with $z_1 = 1$. -/
theorem resTypeII_two_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (ha : ∀ i, 1 ≤ a i) {n : Fin (N - m) → ℕ} (hsel : SatisfiesGWSelectionRule a k 1 2 n) :
    resTypeII a k 2 n =
      TauCeti.Contour.residue (fun z₀ ↦ integrandTypeII a k 2 n ![z₀, 1]) 0 +
        TauCeti.Contour.residue (fun z₀ ↦ integrandTypeII a k 2 n ![z₀, 1]) 1 := by
  rw [resTypeII_def]
  have hv0 := IsComplexHomogeneous.coord (n := 2) 0
  have hv1 := IsComplexHomogeneous.coord (n := 2) 1
  have he01 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1 - m) (fun v : Fin 2 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 0) (v 1)) /
        (polyQ a (v 0) (v 1) * (2 * v 0 - v 1 - v 1) * ∏ l : Fin m, (k l : ℂ) * v 0)) := by
    convert ((homog_E_div_Q a k ha hv0 hv1).div (((hv0.const_mul 2).sub hv1).sub hv1)).div
      (homog_prod_k k hv0) using 1
    funext v; rw [div_div, div_div, mul_assoc]
  have he10 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1 - m) (fun v : Fin 2 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 1) (v 0)) /
        (polyQ a (v 1) (v 0) * (2 * v 1 - v 0 - v 0) * ∏ l : Fin m, (k l : ℂ) * v 1)) := by
    convert ((homog_E_div_Q a k ha hv1 hv0).div (((hv1.const_mul 2).sub hv0).sub hv0)).div
      (homog_prod_k k hv1) using 1
    funext v; rw [div_div, div_div, mul_assoc]
  have htot := (((IsComplexHomogeneous.const (1 / (4 * (∏ i : Fin N, (a i : ℂ)) ^ 2))).mul
    (he01.mul he10)).mul ((homog_inv_pow N hv0).mul (homog_inv_pow N hv1))).mul
    (IsComplexHomogeneous.prod Finset.univ fun p (_ : p ∈ Finset.univ) ↦
      ((hv0.polyW p.val hv1).add (hv1.polyW p.val hv0)).pow (n p))
  rw [satisfiesGWSelectionRule_one_iff] at hsel
  have hdeg : ((0 + (((m : ℤ) + N - firstChernCoeff a k - 1 - m) +
        ((m : ℤ) + N - firstChernCoeff a k - 1 - m))) + (-(N : ℤ) + -(N : ℤ))) +
      ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) = -2 := by linear_combination -hsel
  rw [hdeg] at htot
  have hF : IsComplexHomogeneous (-2) (integrandTypeII a k 2 n) := by
    convert htot using 1; funext v
    rw [← seqLoopResidue_two_integrandTypeII_apply a k n (v 0) (v 1),
      show ![v 0, v 1] = v by funext i; fin_cases i <;> rfl]
  exact seqLoopResidue_two_homog_neg_two hF

/-- **Degree-$2$ Type (iii) residue reduction**: reduces the Type (iii) sum at $d = 2$ (consisting
solely of $f = 1$, $\sigma = (1)$) by setting $z_{1,1} = 1$ and taking residues at $w = z_0$, then
$z_0 = 0$. -/
theorem resTypeIII_two_eq_of_sel {N m : ℕ} {a : Fin N → ℕ} {k : Fin m → ℕ}
    (ha : ∀ i, 1 ≤ a i) {n : Fin (N - m) → ℕ} (hsel : SatisfiesGWSelectionRule a k 1 2 n) :
    (∑ f ∈ Finset.Ico 1 2, ∑ σ : Nat.Partition (2 - f), resTypeIII a k 2 n f σ) =
      TauCeti.Contour.residue (fun z₀ ↦ TauCeti.Contour.residue (fun w ↦
        (1 / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2)) *
          (-(((N : ℂ) - m) / (N : ℂ)) / w ^ N - (((N : ℂ) + m) / (N : ℂ)) / z₀ ^ N) *
          (1 / ((w - z₀) ^ 2 * polyQ a w z₀)) *
          (∏ l : Fin m, polyE (k l) w z₀ / (((k l : ℂ) * w) * ((k l : ℂ) * z₀))) *
          ((∏ l : Fin m, polyE (k l) z₀ 1) / (polyQ a z₀ 1 * (1 - z₀))) *
          ∏ p : Fin (N - m), (polyW p.val w z₀ + polyW p.val z₀ 1) ^ (n p)) z₀) 0 := by
  rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, Finset.sum_singleton, sum_partition_one]
  have hdims : partitionParts (Nat.Partition.indiscrete (2 - 1)) = [1] :=
    partitionParts_indiscrete (by decide)
  rw [resTypeIII_def]
  let F₃ : (Fin 3 → ℂ) → ℂ := fun v ↦
    (1 / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2)) *
      (-(((N : ℂ) - m) / (N : ℂ)) / (v 0) ^ N - (((N : ℂ) + m) / (N : ℂ)) / (v 1) ^ N) *
      (1 / ((v 0 - v 1) ^ 2 * polyQ a (v 0) (v 1))) *
      (∏ l : Fin m, polyE (k l) (v 0) (v 1) / (((k l : ℂ) * v 0) * ((k l : ℂ) * v 1))) *
      ((1 / (v 2) ^ N) *
        ((∏ l : Fin m, polyE (k l) (v 1) (v 2)) / (polyQ a (v 1) (v 2) * (v 2 - v 1)))) *
      ∏ p : Fin (N - m), (polyW p.val (v 0) (v 1) + polyW p.val (v 1) (v 2)) ^ (n p)
  have hflat : ∀ w z₀ z₁ : ℂ, integrandTypeIII a k 2 n 1 (Nat.Partition.indiscrete (2 - 1)) w z₀
      (cast (congrArg ArmVars hdims.symm) (armVarsCons (fun _ ↦ z₁) armVarsNil)) =
      F₃ (Fin.cons w ![z₀, z₁]) := fun w z₀ z₁ ↦ by
    rw [integrandTypeIII_def, partitionSym_indiscrete (by decide),
      partitionLen_indiscrete (by decide), seqArmsResidue_singleton_armChainFactor_one a k hdims z₀]
    have hW : ∀ p : ℕ, armEdgePolyWSum p z₀
        (cast (congrArg ArmVars hdims.symm) (armVarsCons (fun _ ↦ z₁) armVarsNil)) =
        polyW p z₀ z₁ := fun p ↦ by
      rw [seqArmsResidue_singleton_cast_armEdgePolyWSum p hdims, armEdgePolyWSum_def]
      simp only [List.length_singleton, Fin.sum_univ_one]
      dsimp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero]
      simp only [Fin.sum_univ_one]; rfl
    simp_rw [hW]; dsimp only [F₃]
    have hc0 : Fin.cons (α := fun _ ↦ ℂ) w ![z₀, z₁] 0 = w := rfl
    have hc1 : Fin.cons (α := fun _ ↦ ℂ) w ![z₀, z₁] 1 = z₀ := rfl
    have hc2 : Fin.cons (α := fun _ ↦ ℂ) w ![z₀, z₁] 2 = z₁ := rfl
    rw [hc0, hc1, hc2]
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, one_div, Rat.cast_one, pow_one,
      Nat.cast_zero, zero_mul, add_zero]
    congr 2; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hv0 := IsComplexHomogeneous.coord (n := 3) 0
  have hv1 := IsComplexHomogeneous.coord (n := 3) 1
  have hv2 := IsComplexHomogeneous.coord (n := 3) 2
  have hpre := (IsComplexHomogeneous.const (1 / (24 * (∏ i : Fin N, (a i : ℂ)) ^ 2))).mul
    (((IsComplexHomogeneous.const (-(((N : ℂ) - m) / (N : ℂ)))).div (hv0.pow N)).sub
      ((IsComplexHomogeneous.const (((N : ℂ) + m) / (N : ℂ))).div (hv1.pow N)))
  have hQE : IsComplexHomogeneous ((N : ℤ) - m - firstChernCoeff a k - 2) (fun v : Fin 3 → ℂ ↦
      (1 / ((v 0 - v 1) ^ 2 * polyQ a (v 0) (v 1))) *
        (∏ l : Fin m, polyE (k l) (v 0) (v 1) / (((k l : ℂ) * v 0) * ((k l : ℂ) * v 1)))) := by
    have hd := ((homog_E_div_Q a k ha hv0 hv1).div ((hv0.sub hv1).pow 2)).div
      ((homog_prod_k k hv0).mul (homog_prod_k k hv1))
    rw [show ((m : ℤ) + N - firstChernCoeff a k) - ((2 : ℕ) : ℤ) * 1 - ((m : ℤ) + m) =
      (N : ℤ) - m - firstChernCoeff a k - 2 by push_cast; ring] at hd
    convert hd using 1; funext v
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, div_div, div_div]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have he12 : IsComplexHomogeneous ((m : ℤ) + N - firstChernCoeff a k - 1) (fun v : Fin 3 → ℂ ↦
      (∏ l : Fin m, polyE (k l) (v 1) (v 2)) / (polyQ a (v 1) (v 2) * (v 2 - v 1))) := by
    convert (homog_E_div_Q a k ha hv1 hv2).div (hv2.sub hv1) using 1; funext v; rw [div_div]
  have htot := ((hpre.mul hQE).mul ((homog_inv_pow N hv2).mul he12)).mul
    (IsComplexHomogeneous.prod Finset.univ fun p (_ : p ∈ Finset.univ) ↦
      ((hv0.polyW p.val hv1).add (hv1.polyW p.val hv2)).pow (n p))
  rw [satisfiesGWSelectionRule_one_iff] at hsel
  have hdeg : (((0 + (0 - (N : ℤ) * 1)) + ((N : ℤ) - m - firstChernCoeff a k - 2)) +
        (-(N : ℤ) + ((m : ℤ) + N - firstChernCoeff a k - 1))) +
      ∑ p : Fin (N - m), (n p : ℤ) * ((p.val : ℤ) - 1) = -3 := by linear_combination -hsel
  rw [hdeg] at htot
  have hF₃ : IsComplexHomogeneous (-3) F₃ := by
    convert htot using 1; funext v; dsimp only [F₃]; ring
  have hres_z0 := (hF₃.residue_linearPole (L := fun u : Fin 2 → ℂ ↦ u 0) (fun _ _ ↦ rfl)
    ).residue_linearPole (L := fun _ : Fin 1 → ℂ ↦ 0) (fun _ _ ↦ by ring)
  have hF_arm : ∀ c : ℂ, c ≠ 0 → ∀ zs : ArmVars (partitionParts (Nat.Partition.indiscrete (2 - 1))),
      TauCeti.Contour.residue (fun z₀ ↦ TauCeti.Contour.residue
        (fun w ↦ integrandTypeIII a k 2 n 1 (Nat.Partition.indiscrete (2 - 1)) w z₀
          (fun i j ↦ c * zs i j)) z₀) 0 =
      c ^ (-1 : ℤ) * TauCeti.Contour.residue (fun z₀ ↦ TauCeti.Contour.residue
        (fun w ↦ integrandTypeIII a k 2 n 1 (Nat.Partition.indiscrete (2 - 1)) w z₀ zs) z₀) 0 := by
    have hgen : ∀ (l : List ℕ) (hl : l = [1]) (c : ℂ) (hc : c ≠ 0) (zs : ArmVars l),
        TauCeti.Contour.residue (fun z₀ ↦ TauCeti.Contour.residue (fun w ↦
          F₃ (Fin.cons w ![z₀, (cast (congrArg ArmVars hl) (fun i j ↦ c * zs i j)) 0 ⟨0, by simp⟩]))
          z₀) 0 =
        c ^ (-1 : ℤ) * TauCeti.Contour.residue (fun z₀ ↦ TauCeti.Contour.residue (fun w ↦
          F₃ (Fin.cons w ![z₀, (cast (congrArg ArmVars hl) zs) 0 ⟨0, by simp⟩])) z₀) 0 ∧
        ∀ u : ArmVars l, u = cast (congrArg ArmVars hl.symm)
          (armVarsCons (fun _ ↦ (cast (congrArg ArmVars hl) u) 0 ⟨0, by simp⟩) armVarsNil) := by
      intro l hl c hc zs; subst hl
      refine ⟨?_, fun u ↦ by funext i j; fin_cases i; fin_cases j; rfl⟩
      have hcast1 : (cast (congrArg ArmVars rfl) (fun i j ↦ c * zs i j)) 0 ⟨0, by simp⟩ =
          c * zs 0 ⟨0, by simp⟩ := rfl
      have hcast2 : (cast (congrArg ArmVars rfl) zs) 0 ⟨0, by simp⟩ = zs 0 ⟨0, by simp⟩ := rfl
      have hcons : ∀ z₀ v₁ : ℂ, (![z₀, v₁] : Fin 2 → ℂ) = Fin.cons z₀ (fun _ : Fin 1 ↦ v₁) :=
        fun z₀ v₁ ↦ by funext j; fin_cases j <;> rfl
      rw [hcast1, hcast2]; simp_rw [hcons]; simpa using hres_z0 c hc (fun _ ↦ zs 0 ⟨0, by simp⟩)
    intro c hc zs; obtain ⟨hscale, hdecomp⟩ := hgen _ hdims c hc zs
    conv_lhs => rw [hdecomp (fun i j ↦ c * zs i j)]
    conv_rhs => rw [hdecomp zs]
    simp_rw [hflat]; exact hscale
  rw [seqArmsResidue_singleton_one_homog_neg_one hdims hF_arm]
  congr 1; funext z₀; congr 1; funext w
  rw [hflat w z₀ 1]; dsimp only [F₃]
  have hc0 : Fin.cons (α := fun _ ↦ ℂ) w ![z₀, 1] 0 = w := rfl
  have hc1 : Fin.cons (α := fun _ ↦ ℂ) w ![z₀, 1] 1 = z₀ := rfl
  have hc2 : Fin.cons (α := fun _ ↦ ℂ) w ![z₀, 1] 2 = 1 := rfl
  rw [hc0, hc1, hc2, one_pow, div_one, one_mul]

end

end Papers.arxiv_2504_14273
