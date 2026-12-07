module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quadratic Denominator Integrals and Recurrences on $(0, \infty)$

This module evaluates the improper rational integrals
$J_k = \int_0^\infty (1 + r + r^2)^{-k}\,dr$, the auxiliary integrals
$I_k = \int_0^\infty \frac{2r + 1}{(1 + r)(1 + r + r^2)^k}\,dr$, and the logarithmic integrals
$K_k = \int_0^\infty \frac{\ln(1 + r)}{(1 + r + r^2)^k}\,dr$ via integration by parts,
together with partial-fraction decompositions for the Wigner surmise-inspired weights
$(r + r^2)^\beta / (1 + r + r^2)^{1 + 3\beta/2}$ at $\beta \in \{2, 4\}$.

## Main declarations

* `Papers.arxiv_2508_14172.quadDenom`: the quadratic polynomial $1 + r + r^2$.
* `Papers.arxiv_2508_14172.J_int`, `Papers.arxiv_2508_14172.J_int_one`,
  `Papers.arxiv_2508_14172.J_int_succ`, `Papers.arxiv_2508_14172.J_int_table`: closed-form
  values and recurrence for $J_k = \int_0^\infty (1 + r + r^2)^{-k}\,dr$.
* `Papers.arxiv_2508_14172.I_int`, `Papers.arxiv_2508_14172.I_int_one`,
  `Papers.arxiv_2508_14172.I_int_succ`, `Papers.arxiv_2508_14172.I_int_table`: closed-form
  values and recurrence for $I_k = \int_0^\infty \frac{2r + 1}{(1 + r)(1 + r + r^2)^k}\,dr$.
* `Papers.arxiv_2508_14172.K_int`, `Papers.arxiv_2508_14172.K_int_succ`,
  `Papers.arxiv_2508_14172.K_int_table`: recurrence and exact reduction of
  $K_k = \int_0^\infty \frac{\ln(1 + r)}{(1 + r + r^2)^k}\,dr$ to $K_1$.
* `Papers.arxiv_2508_14172.integral_wignerWeight_two`,
  `Papers.arxiv_2508_14172.integral_wignerWeight_four`: partial-fraction reductions of
  weighted integrals against $(r + r^2)^\beta / (1 + r + r^2)^{1 + 3\beta/2}$.
-/

public section

namespace Papers.arxiv_2508_14172

open Filter MeasureTheory Set
open scoped Topology

/-! ### Quadratic Denominator and Partial-Fraction Reductions -/

/-- The quadratic denominator $1 + r + r^2$ appearing in Wigner surmise-inspired ratio
distributions. -/
@[expose] def quadDenom (r : ℝ) : ℝ := 1 + r + r ^ 2

/-- Definitional unfolding of `quadDenom`. -/
theorem quadDenom_def (r : ℝ) : quadDenom r = 1 + r + r ^ 2 := rfl

@[simp]
theorem quadDenom_apply (r : ℝ) : quadDenom r = 1 + r + r ^ 2 := rfl

private lemma quadDenom_pos (r : ℝ) : 0 < quadDenom r := by
  unfold quadDenom; nlinarith [sq_nonneg (r + 1 / 2)]

private lemma one_add_sq_le_quadDenom {r : ℝ} (hr : 0 ≤ r) : 1 + r ^ 2 ≤ quadDenom r := by
  unfold quadDenom; linarith

private lemma quadDenom_le_pow {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    quadDenom r ≤ quadDenom r ^ k :=
  le_self_pow₀ (by nlinarith [one_add_sq_le_quadDenom hr, sq_nonneg r]) (by omega)

private lemma continuous_quadDenom : Continuous quadDenom := by unfold quadDenom; fun_prop

/-- Partial-fraction expansion of $\int_0^\infty w(r) \frac{(r + r^2)^2}{(1 + r + r^2)^4}\,dr$
in terms of $\int_0^\infty w(r) (1 + r + r^2)^{-k}\,dr$ for $k \in \{2, 3, 4\}$. -/
theorem integral_wignerWeight_two {w : ℝ → ℝ}
    (hw : ∀ k : ℕ, 2 ≤ k → IntegrableOn (fun r : ℝ ↦ w r / quadDenom r ^ k) (Set.Ioi 0)) :
    (∫ r in Set.Ioi (0 : ℝ),
        w r * ((r + r ^ 2) ^ (2 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 2))) =
      (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 2) -
        2 * (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 3) +
        (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 4) := by
  have hpf : (fun r : ℝ ↦ w r *
        ((r + r ^ 2) ^ (2 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 2))) =
      fun r : ℝ ↦ (w r / quadDenom r ^ 2 - 2 * (w r / quadDenom r ^ 3)) +
        w r / quadDenom r ^ 4 := by
    funext r
    have hnum : (r + r ^ 2) ^ (2 : ℝ) = (r + r ^ 2) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    have hden : (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 2) = quadDenom r ^ 4 := by
      rw [show (1 : ℝ) + (3 / 2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]; rfl
    rw [hnum, hden,
      show (r + r ^ 2) ^ 2 = quadDenom r ^ 2 - 2 * quadDenom r + 1 by unfold quadDenom; ring]
    field_simp [(quadDenom_pos r).ne']
  have h2 := hw 2 (by norm_num)
  have h3 := (hw 3 (by norm_num)).const_mul 2
  have h4 := hw 4 (by norm_num)
  have h23 : IntegrableOn
      (fun r ↦ w r / quadDenom r ^ 2 - 2 * (w r / quadDenom r ^ 3)) (Set.Ioi 0) := h2.sub h3
  rw [hpf, integral_add h23 h4, integral_sub h2 h3, integral_const_mul]

/-- Partial-fraction expansion of $\int_0^\infty w(r) \frac{(r + r^2)^4}{(1 + r + r^2)^7}\,dr$
in terms of $\int_0^\infty w(r) (1 + r + r^2)^{-k}\,dr$ for $k \in \{3, 4, 5, 6, 7\}$. -/
theorem integral_wignerWeight_four {w : ℝ → ℝ}
    (hw : ∀ k : ℕ, 3 ≤ k → IntegrableOn (fun r : ℝ ↦ w r / quadDenom r ^ k) (Set.Ioi 0)) :
    (∫ r in Set.Ioi (0 : ℝ),
        w r * ((r + r ^ 2) ^ (4 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 4))) =
      (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 3) -
        4 * (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 4) +
        6 * (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 5) -
        4 * (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 6) +
        (∫ r in Set.Ioi (0 : ℝ), w r / quadDenom r ^ 7) := by
  have hpf : (fun r : ℝ ↦ w r *
        ((r + r ^ 2) ^ (4 : ℝ) / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 4))) =
      fun r : ℝ ↦ (((w r / quadDenom r ^ 3 - 4 * (w r / quadDenom r ^ 4)) +
        6 * (w r / quadDenom r ^ 5)) - 4 * (w r / quadDenom r ^ 6)) +
        w r / quadDenom r ^ 7 := by
    funext r
    have hnum : (r + r ^ 2) ^ (4 : ℝ) = (r + r ^ 2) ^ (4 : ℕ) := Real.rpow_natCast _ 4
    have hden : (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * 4) = quadDenom r ^ 7 := by
      rw [show (1 : ℝ) + (3 / 2 : ℝ) * 4 = (7 : ℕ) by norm_num, Real.rpow_natCast]; rfl
    rw [hnum, hden,
      show (r + r ^ 2) ^ 4 = quadDenom r ^ 4 - 4 * quadDenom r ^ 3 +
        6 * quadDenom r ^ 2 - 4 * quadDenom r + 1 by unfold quadDenom; ring]
    field_simp [(quadDenom_pos r).ne']
  have h3 := hw 3 (by norm_num)
  have h4 := (hw 4 (by norm_num)).const_mul 4
  have h5 := (hw 5 (by norm_num)).const_mul 6
  have h6 := (hw 6 (by norm_num)).const_mul 4
  have h7 := hw 7 (by norm_num)
  have h34 : IntegrableOn
      (fun r ↦ w r / quadDenom r ^ 3 - 4 * (w r / quadDenom r ^ 4)) (Set.Ioi 0) := h3.sub h4
  have h345 : IntegrableOn (fun r ↦ (w r / quadDenom r ^ 3 - 4 * (w r / quadDenom r ^ 4)) +
      6 * (w r / quadDenom r ^ 5)) (Set.Ioi 0) := h34.add h5
  have h3456 : IntegrableOn (fun r ↦ ((w r / quadDenom r ^ 3 - 4 * (w r / quadDenom r ^ 4)) +
      6 * (w r / quadDenom r ^ 5)) - 4 * (w r / quadDenom r ^ 6)) (Set.Ioi 0) := h345.sub h6
  rw [hpf, integral_add h3456 h7, integral_sub h345 h6, integral_add h34 h5,
    integral_sub h3 h4, integral_const_mul, integral_const_mul, integral_const_mul]

/-! ### Rational Integrals $J_k = \int_0^\infty (1 + r + r^2)^{-k}\,dr$ -/

/-- Integrability of $(1 + r + r^2)^{-k}$ on $(0, \infty)$ for every $k \ge 1$. -/
theorem integrableOn_Ioi_inv_quadDenom_pow {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ 1 / quadDenom r ^ k) (Set.Ioi 0) := by
  refine integrable_inv_one_add_sq.integrableOn.mono'
    ((Continuous.div continuous_const (continuous_quadDenom.pow k)
      fun r ↦ (pow_pos (quadDenom_pos r) k).ne').aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  have hq_pos : 0 < quadDenom r := quadDenom_pos r
  rw [Real.norm_of_nonneg (by positivity)]
  exact (one_div_le_one_div_of_le (quadDenom_pos r) (quadDenom_le_pow hr0 hk)).trans
    ((one_div_le_one_div_of_le (by positivity) (one_add_sq_le_quadDenom hr0)).trans_eq (one_div _))

private lemma tendsto_two_mul_add_one_div_quadDenom_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun r : ℝ ↦ (2 * r + 1) / quadDenom r ^ k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (3 : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    have hq_pos : 0 < quadDenom r := quadDenom_pos r; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := by linarith
    have hq_pos : 0 < quadDenom r := quadDenom_pos r
    refine (div_le_div_of_nonneg_left (by linarith) hq_pos (quadDenom_le_pow hr0 hk)).trans ?_
    rw [div_le_iff₀ hq_pos]
    have hr_inv : r * r⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    unfold quadDenom; nlinarith [sq_nonneg (r - 1)]

private lemma hasDerivAt_quadDenom (r : ℝ) : HasDerivAt quadDenom (2 * r + 1) r := by
  unfold quadDenom
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := by
    simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  convert h1.add (hasDerivAt_pow 2 r) using 1; ring

private lemma hasDerivAt_two_mul_add_one_div_quadDenom_pow (k : ℕ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 * x + 1) / quadDenom x ^ k)
      ((2 - 4 * (k : ℝ)) / quadDenom r ^ k + (3 * (k : ℝ)) / quadDenom r ^ (k + 1)) r := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).add_const 1
  have hden : HasDerivAt (fun x : ℝ ↦ quadDenom x ^ k)
      ((k : ℝ) * quadDenom r ^ (k - 1) * (2 * r + 1)) r := (hasDerivAt_quadDenom r).pow k
  have hq_ne : quadDenom r ≠ 0 := (quadDenom_pos r).ne'
  refine (hnum.div hden (pow_ne_zero k hq_ne)).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hq_eq : (2 * r + 1) ^ 2 = 4 * quadDenom r - 3 := by unfold quadDenom; ring
    calc
      (2 * quadDenom r ^ (m + 1) -
          (2 * r + 1) * ((↑(m + 1) : ℝ) * quadDenom r ^ m * (2 * r + 1))) /
          (quadDenom r ^ (m + 1)) ^ 2 =
        (quadDenom r ^ m * (2 * quadDenom r - (↑(m + 1) : ℝ) * (2 * r + 1) ^ 2)) /
          (quadDenom r ^ m * quadDenom r ^ (m + 2)) := by
        rw [pow_succ (quadDenom r) m, pow_succ (quadDenom r) (m + 1)]; ring
      _ = (2 * quadDenom r - (↑(m + 1) : ℝ) * (4 * quadDenom r - 3)) /
          quadDenom r ^ (m + 2) := by
        rw [mul_div_mul_left _ _ (pow_ne_zero m hq_ne), hq_eq]
      _ = (2 - 4 * (↑(m + 1) : ℝ)) / quadDenom r ^ (m + 1) +
          (3 * (↑(m + 1) : ℝ)) / quadDenom r ^ (m + 1 + 1) := by
        rw [pow_succ (quadDenom r) (m + 1)]; field_simp [hq_ne]; ring

/-- The improper rational integral $J_k = \int_0^\infty (1 + r + r^2)^{-k}\,dr$. -/
@[expose] noncomputable def J_int (k : ℕ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), 1 / quadDenom r ^ k

/-- Definitional unfolding of `J_int`. -/
theorem J_int_def (k : ℕ) : J_int k = ∫ r in Set.Ioi (0 : ℝ), 1 / quadDenom r ^ k := rfl

/-- Recurrence $J_{k+1} = \frac{(4k - 2) J_k - 1}{3k}$ for $k \ge 1$. -/
theorem J_int_succ {k : ℕ} (hk : 1 ≤ k) :
    J_int (k + 1) = ((4 * (k : ℝ) - 2) * J_int k - 1) / (3 * (k : ℝ)) := by
  unfold J_int
  have heq1 : (fun r : ℝ ↦ (2 - 4 * (k : ℝ)) / quadDenom r ^ k) =
      fun r : ℝ ↦ (2 - 4 * (k : ℝ)) * (1 / quadDenom r ^ k) :=
    funext fun _ ↦ div_eq_mul_one_div _ _
  have heq2 : (fun r : ℝ ↦ (3 * (k : ℝ)) / quadDenom r ^ (k + 1)) =
      fun r : ℝ ↦ (3 * (k : ℝ)) * (1 / quadDenom r ^ (k + 1)) :=
    funext fun _ ↦ div_eq_mul_one_div _ _
  have hint1 : IntegrableOn (fun r : ℝ ↦ (2 - 4 * (k : ℝ)) / quadDenom r ^ k) (Set.Ioi 0) := by
    rw [heq1]; exact (integrableOn_Ioi_inv_quadDenom_pow hk).const_mul _
  have hint2 : IntegrableOn (fun r : ℝ ↦ (3 * (k : ℝ)) / quadDenom r ^ (k + 1)) (Set.Ioi 0) := by
    rw [heq2]; exact (integrableOn_Ioi_inv_quadDenom_pow (by omega : 1 ≤ k + 1)).const_mul _
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ hasDerivAt_two_mul_add_one_div_quadDenom_pow k r)
    (hint1.add hint2) (tendsto_two_mul_add_one_div_quadDenom_pow hk)
  rw [integral_add hint1 hint2, heq1, heq2, integral_const_mul, integral_const_mul,
    show (2 * (0 : ℝ) + 1) / quadDenom 0 ^ k = 1 by simp [quadDenom], zero_sub] at hftc
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]; linarith

/-- Base value $J_1 = \int_0^\infty (1 + r + r^2)^{-1}\,dr = \frac{2\pi}{3\sqrt{3}}$. -/
theorem J_int_one : J_int 1 = 2 * Real.pi / (3 * Real.sqrt 3) := by
  unfold J_int
  let F : ℝ → ℝ := fun r ↦ (2 / Real.sqrt 3) * Real.arctan ((2 * r + 1) / Real.sqrt 3)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F (1 / quadDenom r ^ 1) r := by
    intro r _
    have hlin : HasDerivAt (fun x : ℝ ↦ (2 * x + 1) / Real.sqrt 3) (2 / Real.sqrt 3) r := by
      simpa using (((hasDerivAt_id r).const_mul 2).add_const 1).div_const (Real.sqrt 3)
    refine (hlin.arctan.const_mul (2 / Real.sqrt 3)).congr_deriv ?_
    have hden_eq : 1 + ((2 * r + 1) / Real.sqrt 3) ^ 2 = (4 / 3 : ℝ) * quadDenom r := by
      unfold quadDenom; field_simp [hsqrt3_ne]; nlinarith [hsq3]
    rw [pow_one, hden_eq]
    calc
      (2 / Real.sqrt 3) * (1 / ((4 / 3 : ℝ) * quadDenom r) * (2 / Real.sqrt 3)) =
          3 / (Real.sqrt 3 ^ 2 * quadDenom r) := by ring
      _ = 3 / (3 * quadDenom r) := by rw [hsq3]
      _ = 1 / quadDenom r := by ring
  have ht_F : Tendsto F atTop (𝓝 ((2 / Real.sqrt 3) * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Tendsto.atTop_div_const hsqrt3_pos ((tendsto_id.const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds))).const_mul _
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_inv_quadDenom_pow le_rfl) ht_F]
  have harctan0 : Real.arctan ((2 * (0 : ℝ) + 1) / Real.sqrt 3) = Real.pi / 6 := by
    rw [show (2 * (0 : ℝ) + 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ by simp [one_div],
      Real.arctan_inv_of_pos hsqrt3_pos, Real.arctan_sqrt_three]; ring
  dsimp only [F]; rw [harctan0]; field_simp [hsqrt3_ne]; ring

/-- Closed-form table of values $J_2, \dots, J_7$. -/
theorem J_int_table :
    J_int 2 = 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 3 ∧
      J_int 3 = 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 2 ∧
      J_int 4 = 40 * Real.pi / (81 * Real.sqrt 3) - 2 / 3 ∧
      J_int 5 = 140 * Real.pi / (243 * Real.sqrt 3) - 31 / 36 ∧
      J_int 6 = 56 * Real.pi / (81 * Real.sqrt 3) - 11 / 10 ∧
      J_int 7 = 616 * Real.pi / (729 * Real.sqrt 3) - 7 / 5 := by
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : J_int 2 = 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 3 := by
    rw [J_int_succ (k := 1) le_rfl, J_int_one]; norm_num; field_simp [hsqrt3_ne]; ring
  have h3 : J_int 3 = 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 2 := by
    rw [J_int_succ (k := 2) (by norm_num), h2]; norm_num; field_simp [hsqrt3_ne]; ring
  have h4 : J_int 4 = 40 * Real.pi / (81 * Real.sqrt 3) - 2 / 3 := by
    rw [J_int_succ (k := 3) (by norm_num), h3]; norm_num; field_simp [hsqrt3_ne]; ring
  have h5 : J_int 5 = 140 * Real.pi / (243 * Real.sqrt 3) - 31 / 36 := by
    rw [J_int_succ (k := 4) (by norm_num), h4]; norm_num; field_simp [hsqrt3_ne]; ring
  have h6 : J_int 6 = 56 * Real.pi / (81 * Real.sqrt 3) - 11 / 10 := by
    rw [J_int_succ (k := 5) (by norm_num), h5]; norm_num; field_simp [hsqrt3_ne]; ring
  have h7 : J_int 7 = 616 * Real.pi / (729 * Real.sqrt 3) - 7 / 5 := by
    rw [J_int_succ (k := 6) (by norm_num), h6]; norm_num; field_simp [hsqrt3_ne]; ring
  exact ⟨h2, h3, h4, h5, h6, h7⟩

/-! ### Auxiliary Rational Integrals $I_k$ and Logarithmic Integrals $K_k$ -/

private lemma log_one_add_le_four_rpow_quarter {r : ℝ} (hr : 0 < r) :
    Real.log (1 + r) ≤ 4 * (1 + r) ^ ((1 : ℝ) / 4) := by
  have h1r : 0 < 1 + r := by linarith
  rw [show Real.log (1 + r) = 4 * Real.log ((1 + r) ^ ((1 : ℝ) / 4)) by
    rw [Real.log_rpow h1r]; ring]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1r ((1 : ℝ) / 4))]

/-- Integrability of $\ln(1 + r) / (1 + r + r^2)^k$ on $(0, \infty)$ for every $k \ge 1$. -/
theorem integrableOn_Ioi_log_one_add_div_quadDenom_pow {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ Real.log (1 + r) / quadDenom r ^ k) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ ↦ 4 * (1 + r ^ 2) ^ (-(3 : ℝ) / 4)) (Set.Ioi 0) := by
    have hbase : Integrable fun r : ℝ ↦ (1 + ‖r‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
      integrable_rpow_neg_one_add_norm_sq (by norm_num [Module.finrank_self])
    exact ((hbase.congr (Filter.Eventually.of_forall fun r ↦ by norm_num)).const_mul 4).integrableOn
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_Ioi
    have h1r : 0 < 1 + r := by linarith [Set.mem_Ioi.mp hr]
    exact ((Real.continuousAt_log h1r.ne').comp (continuousAt_const.add continuousAt_id) |>.div
      ((continuous_quadDenom.pow k).continuousAt)
      (pow_pos (quadDenom_pos r) k).ne').continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := hr
    have hr0 : 0 ≤ r := le_of_lt hr_pos
    have h1r_pos : 0 < 1 + r := by linarith
    have hq_pos : 0 < quadDenom r := quadDenom_pos r
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg hq_pos.le k))]
    have hq4_le : (1 + r) ^ ((1 : ℝ) / 4) ≤ quadDenom r ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow h1r_pos.le (by unfold quadDenom; nlinarith [sq_nonneg r]) (by norm_num)
    have hq_pow : quadDenom r ^ (1 : ℝ) ≤ quadDenom r ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le
        (by nlinarith [one_add_sq_le_quadDenom hr0, sq_nonneg r]) (by exact_mod_cast hk)
    calc
      Real.log (1 + r) / quadDenom r ^ k
          ≤ (4 * quadDenom r ^ ((1 : ℝ) / 4)) / quadDenom r ^ k :=
        div_le_div_of_nonneg_right
          ((log_one_add_le_four_rpow_quarter hr_pos).trans (by linarith))
          (pow_nonneg hq_pos.le k)
      _ = 4 * (quadDenom r ^ ((1 : ℝ) / 4) / quadDenom r ^ (k : ℝ)) := by
        rw [Real.rpow_natCast]; ring
      _ ≤ 4 * (quadDenom r ^ ((1 : ℝ) / 4) / quadDenom r ^ (1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
          (Real.rpow_nonneg hq_pos.le _) (by positivity) hq_pow) (by norm_num)
      _ = 4 * quadDenom r ^ (-(3 : ℝ) / 4) := by rw [← Real.rpow_sub hq_pos]; norm_num
      _ ≤ 4 * (1 + r ^ 2) ^ (-(3 : ℝ) / 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by ring,
          Real.rpow_neg hq_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) (one_add_sq_le_quadDenom hr0) (by norm_num))

/-- The auxiliary rational integral
$I_k = \int_0^\infty \frac{2r + 1}{(1 + r)(1 + r + r^2)^k}\,dr$. -/
@[expose] noncomputable def I_int (k : ℕ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), (2 * r + 1) / ((1 + r) * quadDenom r ^ k)

/-- Definitional unfolding of `I_int`. -/
theorem I_int_def (k : ℕ) :
    I_int k = ∫ r in Set.Ioi (0 : ℝ), (2 * r + 1) / ((1 + r) * quadDenom r ^ k) := rfl

/-- The logarithmic integral $K_k = \int_0^\infty \frac{\ln(1 + r)}{(1 + r + r^2)^k}\,dr$. -/
@[expose] noncomputable def K_int (k : ℕ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / quadDenom r ^ k

/-- Definitional unfolding of `K_int`. -/
theorem K_int_def (k : ℕ) :
    K_int k = ∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) / quadDenom r ^ k := rfl

private lemma integrableOn_Ioi_two_mul_add_one_div_quadDenom_pow {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ (2 * r + 1) / quadDenom r ^ (k + 1)) (Set.Ioi 0) := by
  refine ((integrableOn_Ioi_inv_quadDenom_pow hk).const_mul 2).mono' ?_ ?_
  · exact ((by fun_prop : Continuous (fun r : ℝ ↦ 2 * r + 1)).div
      (continuous_quadDenom.pow (k + 1))
      fun r ↦ (pow_pos (quadDenom_pos r) (k + 1)).ne').aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have hq_pos : 0 < quadDenom r := quadDenom_pos r
    rw [Real.norm_of_nonneg (by positivity), mul_one_div, pow_succ (quadDenom r) k,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2r : 2 * r + 1 ≤ 2 * quadDenom r := by unfold quadDenom; nlinarith [sq_nonneg r]
    calc
      (2 * r + 1) * quadDenom r ^ k ≤ (2 * quadDenom r) * quadDenom r ^ k :=
        mul_le_mul_of_nonneg_right h2r (by positivity)
      _ = 2 * (quadDenom r ^ k * quadDenom r) := by ring

private lemma integrableOn_Ioi_I_integrand {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ (2 * r + 1) / ((1 + r) * quadDenom r ^ k)) (Set.Ioi 0) := by
  refine ((integrableOn_Ioi_inv_quadDenom_pow hk).const_mul 2).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_Ioi
    have h1r : 1 + r ≠ 0 := by linarith [Set.mem_Ioi.mp hr]
    exact ((by fun_prop : Continuous (fun r : ℝ ↦ 2 * r + 1)).continuousAt.div
      ((continuous_const.add continuous_id).continuousAt.mul
        (continuous_quadDenom.pow k).continuousAt)
      (mul_ne_zero h1r (pow_pos (quadDenom_pos r) k).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have h1r : 0 < 1 + r := by linarith
    have hq_pos : 0 < quadDenom r ^ k := pow_pos (quadDenom_pos r) k
    rw [Real.norm_of_nonneg (by positivity), mul_one_div,
      div_le_div_iff₀ (mul_pos h1r hq_pos) hq_pos]
    nlinarith [hq_pos]

/-- Base value
$I_1 = \int_0^\infty \frac{2r + 1}{(1 + r)(1 + r + r^2)}\,dr = \frac{\pi}{\sqrt{3}}$. -/
theorem I_int_one : I_int 1 = Real.pi / Real.sqrt 3 := by
  unfold I_int
  let F : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.log (quadDenom r / (1 + r) ^ 2)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((1 / 2 : ℝ) * ((2 * r + 1) / quadDenom r) - 1 / (1 + r)) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr
    have h1r_ne : 1 + r ≠ 0 := by linarith
    have hq_ne : quadDenom r ≠ 0 := (quadDenom_pos r).ne'
    have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + r) ^ (2 - 1) * 1) r :=
      ((hasDerivAt_id r).const_add 1).pow 2
    have hquot : HasDerivAt (fun x : ℝ ↦ quadDenom x / (1 + x) ^ 2)
        (((2 * r + 1) * (1 + r) ^ 2 - quadDenom r * (2 * (1 + r) ^ (2 - 1) * 1)) /
          ((1 + r) ^ 2) ^ 2) r :=
      (hasDerivAt_quadDenom r).div hden (pow_ne_zero 2 h1r_ne)
    refine ((hquot.log (div_ne_zero hq_ne (pow_ne_zero 2 h1r_ne))).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [hq_ne, h1r_ne]; ring
  have ht_arg : Tendsto (fun r : ℝ ↦ quadDenom r / (1 + r) ^ 2) atTop (𝓝 1) := by
    have heq : ∀ᶠ r : ℝ in atTop, quadDenom r / (1 + r) ^ 2 = 1 - r / (1 + r) ^ 2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have h1r : 1 + r ≠ 0 := by linarith
      unfold quadDenom; field_simp [h1r]; ring
    have hrem : Tendsto (fun r : ℝ ↦ r / (1 + r) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_inv_atTop_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _; positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have h1r : 0 < 1 + r := by linarith
        rw [← one_div, div_le_div_iff₀ (pow_pos h1r 2) (by linarith)]; nlinarith
    simpa using (tendsto_const_nhds.sub hrem).congr' (heq.mono fun _ h ↦ h.symm)
  have ht_F : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((Real.continuousAt_log one_ne_zero).tendsto.comp ht_arg).const_mul (1 / 2 : ℝ)
  have hint_base := integrableOn_Ioi_I_integrand (k := 1) le_rfl
  have hint_q : IntegrableOn (fun r : ℝ ↦ (3 / 2 : ℝ) * (1 / quadDenom r ^ 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_quadDenom_pow le_rfl).const_mul (3 / 2 : ℝ)
  have hsplit_eq : EqOn (fun r : ℝ ↦ (1 / 2 : ℝ) * ((2 * r + 1) / quadDenom r) - 1 / (1 + r))
      (fun r : ℝ ↦ (2 * r + 1) / ((1 + r) * quadDenom r ^ 1) -
        (3 / 2 : ℝ) * (1 / quadDenom r ^ 1)) (Set.Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have h1r : 1 + r ≠ 0 := by linarith
    have hq_ne : quadDenom r ≠ 0 := (quadDenom_pos r).ne'
    unfold quadDenom at hq_ne ⊢; field_simp [hq_ne, h1r]; ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((hint_base.sub hint_q).congr_fun hsplit_eq.symm measurableSet_Ioi) ht_F
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_eq,
    integral_sub hint_base hint_q, integral_const_mul] at hftc
  have hJ1 : ∫ r in Set.Ioi (0 : ℝ), 1 / quadDenom r ^ 1 = 2 * Real.pi / (3 * Real.sqrt 3) :=
    J_int_one
  rw [show F 0 = 0 by simp [F, quadDenom], sub_zero, hJ1] at hftc
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsqrt3_ne] at hftc ⊢; linarith

private lemma integral_two_mul_add_one_div_quadDenom_pow {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in Set.Ioi (0 : ℝ), (2 * r + 1) / quadDenom r ^ (k + 1) = 1 / (k : ℝ) := by
  have h1div : (fun x : ℝ ↦ 1 / quadDenom x ^ k) = fun x : ℝ ↦ (quadDenom x ^ k)⁻¹ :=
    funext fun _ ↦ one_div _
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ 1 / quadDenom x ^ k)
        (-((k : ℝ) * ((2 * r + 1) / quadDenom r ^ (k + 1)))) r := by
    intro r _; rw [h1div]
    have hq_ne : quadDenom r ≠ 0 := (quadDenom_pos r).ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ quadDenom x ^ k)
        ((k : ℝ) * quadDenom r ^ (k - 1) * (2 * r + 1)) r := (hasDerivAt_quadDenom r).pow k
    refine (hpow.inv (pow_ne_zero k hq_ne)).congr_deriv ?_
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]; rw [pow_succ (quadDenom r) (m + 1), sq]
      field_simp [hq_ne]; ring
  have ht : Tendsto (fun x : ℝ ↦ 1 / quadDenom x ^ k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_two_mul_add_one_div_quadDenom_pow hk) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _
      have hq_pos : 0 < quadDenom r := quadDenom_pos r; positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact div_le_div_of_nonneg_right (by linarith) (pow_pos (quadDenom_pos r) k).le
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_Ioi_two_mul_add_one_div_quadDenom_pow hk).const_mul (k : ℝ)).neg ht
  rw [integral_neg, integral_const_mul, show 1 / quadDenom 0 ^ k = 1 by simp [quadDenom],
    zero_sub] at hftc
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]; linarith

/-- Recurrence $I_{k+1} = I_k - 2 J_k + \frac{3}{2} J_{k+1} + \frac{1}{2k}$ for $k \ge 1$. -/
theorem I_int_succ {k : ℕ} (hk : 1 ≤ k) :
    I_int (k + 1) = I_int k - 2 * J_int k + (3 / 2 : ℝ) * J_int (k + 1) + 1 / (2 * (k : ℝ)) := by
  unfold I_int J_int
  have hsplit_eq : EqOn (fun r : ℝ ↦ (2 * r + 1) / ((1 + r) * quadDenom r ^ (k + 1)))
      (fun r : ℝ ↦ (((2 * r + 1) / ((1 + r) * quadDenom r ^ k) -
        2 * (1 / quadDenom r ^ k)) + (3 / 2 : ℝ) * (1 / quadDenom r ^ (k + 1))) +
        (1 / 2 : ℝ) * ((2 * r + 1) / quadDenom r ^ (k + 1))) (Set.Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have h1r : 1 + r ≠ 0 := by linarith
    have hq_ne : quadDenom r ≠ 0 := (quadDenom_pos r).ne'
    have halg : 2 * r + 1 =
        quadDenom r * (2 * r + 1) - 2 * (1 + r) * quadDenom r + (3 / 2 : ℝ) * (1 + r) +
          (1 / 2 : ℝ) * (1 + r) * (2 * r + 1) := by unfold quadDenom; ring
    calc
      (2 * r + 1) / ((1 + r) * quadDenom r ^ (k + 1)) =
          (quadDenom r * (2 * r + 1) - 2 * (1 + r) * quadDenom r + (3 / 2 : ℝ) * (1 + r) +
            (1 / 2 : ℝ) * (1 + r) * (2 * r + 1)) / ((1 + r) * quadDenom r ^ (k + 1)) := by
        rw [← halg]
      _ = _ := by rw [pow_succ (quadDenom r) k]; field_simp [h1r, hq_ne]; ring
  have hi1 := integrableOn_Ioi_I_integrand hk
  have hi2 := (integrableOn_Ioi_inv_quadDenom_pow hk).const_mul 2
  have hi3 := (integrableOn_Ioi_inv_quadDenom_pow (by omega : 1 ≤ k + 1)).const_mul (3 / 2 : ℝ)
  have hi4 := (integrableOn_Ioi_two_mul_add_one_div_quadDenom_pow hk).const_mul (1 / 2 : ℝ)
  have hi12 : IntegrableOn
      (fun r ↦ (2 * r + 1) / ((1 + r) * quadDenom r ^ k) - 2 * (1 / quadDenom r ^ k))
      (Set.Ioi 0) := hi1.sub hi2
  have hi123 : IntegrableOn (fun r ↦ ((2 * r + 1) / ((1 + r) * quadDenom r ^ k) -
      2 * (1 / quadDenom r ^ k)) + (3 / 2 : ℝ) * (1 / quadDenom r ^ (k + 1))) (Set.Ioi 0) :=
    hi12.add hi3
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit_eq,
    integral_add hi123 hi4, integral_add hi12 hi3, integral_sub hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_two_mul_add_one_div_quadDenom_pow hk]
  ring

/-- Closed-form table of values $I_2, \dots, I_6$. -/
theorem I_int_table :
    I_int 2 = Real.pi / (3 * Real.sqrt 3) ∧
      I_int 3 = Real.pi / (9 * Real.sqrt 3) + 1 / 6 ∧
      I_int 4 = -(Real.pi / (27 * Real.sqrt 3)) + 1 / 3 ∧
      I_int 5 = -(13 * Real.pi / (81 * Real.sqrt 3)) + 1 / 2 ∧
      I_int 6 = -(67 * Real.pi / (243 * Real.sqrt 3)) + 121 / 180 := by
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨hJ2, hJ3, hJ4, hJ5, hJ6, _⟩ := J_int_table
  have h2 : I_int 2 = Real.pi / (3 * Real.sqrt 3) := by
    rw [I_int_succ (k := 1) le_rfl, I_int_one, J_int_one, hJ2]; norm_num
    field_simp [hsqrt3_ne]; ring
  have h3 : I_int 3 = Real.pi / (9 * Real.sqrt 3) + 1 / 6 := by
    rw [I_int_succ (k := 2) (by norm_num), h2, hJ2, hJ3]; norm_num; field_simp [hsqrt3_ne]; ring
  have h4 : I_int 4 = -(Real.pi / (27 * Real.sqrt 3)) + 1 / 3 := by
    rw [I_int_succ (k := 3) (by norm_num), h3, hJ3, hJ4]; norm_num; field_simp [hsqrt3_ne]; ring
  have h5 : I_int 5 = -(13 * Real.pi / (81 * Real.sqrt 3)) + 1 / 2 := by
    rw [I_int_succ (k := 4) (by norm_num), h4, hJ4, hJ5]; norm_num; field_simp [hsqrt3_ne]; ring
  have h6 : I_int 6 = -(67 * Real.pi / (243 * Real.sqrt 3)) + 121 / 180 := by
    rw [I_int_succ (k := 5) (by norm_num), h5, hJ5, hJ6]; norm_num; field_simp [hsqrt3_ne]; ring
  exact ⟨h2, h3, h4, h5, h6⟩

private lemma tendsto_log_antideriv_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun r : ℝ ↦ (2 * r + 1) * Real.log (1 + r) / quadDenom r ^ k) atTop (𝓝 0) := by
  have hlim24 : Tendsto (fun r : ℝ ↦ 24 * r ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 24
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim24 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hlog : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    have hq_pos : 0 < quadDenom r := quadDenom_pos r
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have h1r_pos : 0 < 1 + r := by linarith
    have hq_pos : 0 < quadDenom r := quadDenom_pos r
    have hlog_nonneg : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
    have hlog_bd : Real.log (1 + r) ≤ 8 * r ^ ((1 : ℝ) / 4) := by
      have hrpow_le : (1 + r) ^ ((1 : ℝ) / 4) ≤ 2 * r ^ ((1 : ℝ) / 4) := by
        calc
          (1 + r) ^ ((1 : ℝ) / 4) ≤ (2 * r) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow h1r_pos.le (by linarith) (by norm_num)
          _ = 2 ^ ((1 : ℝ) / 4) * r ^ ((1 : ℝ) / 4) := Real.mul_rpow (by norm_num) hr0
          _ ≤ 2 * r ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
                (Real.rpow_one 2)) (Real.rpow_nonneg hr0 _)
      linarith [log_one_add_le_four_rpow_quarter hr_pos]
    refine (div_le_div_of_nonneg_left (mul_nonneg (by linarith) hlog_nonneg) hq_pos
      (quadDenom_le_pow hr0 hk)).trans ?_
    refine (div_le_div₀ (by positivity)
      (mul_le_mul (by linarith : 2 * r + 1 ≤ 3 * r) hlog_bd hlog_nonneg (by linarith))
      (by positivity) (by unfold quadDenom; linarith : r ^ 2 ≤ quadDenom r)).trans_eq ?_
    calc
      3 * r * (8 * r ^ ((1 : ℝ) / 4)) / r ^ 2 =
          24 * (r * r ^ ((1 : ℝ) / 4) / r ^ 2) := by ring
      _ = 24 * (r ^ (1 : ℝ) * r ^ ((1 : ℝ) / 4) / r ^ (2 : ℝ)) := by
        rw [← Real.rpow_natCast r 2]; nth_rw 1 [← Real.rpow_one r]; norm_num
      _ = 24 * r ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hr_pos, ← Real.rpow_sub hr_pos]; norm_num

/-- Recurrence $K_{k+1} = \frac{(4k - 2) K_k - I_k}{3k}$ for $k \ge 1$. -/
theorem K_int_succ {k : ℕ} (hk : 1 ≤ k) :
    K_int (k + 1) = ((4 * (k : ℝ) - 2) * K_int k - I_int k) / (3 * (k : ℝ)) := by
  unfold K_int I_int
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (2 * x + 1) * Real.log (1 + x) / quadDenom x ^ k)
        (((2 - 4 * (k : ℝ)) * (Real.log (1 + r) / quadDenom r ^ k) +
          (3 * (k : ℝ)) * (Real.log (1 + r) / quadDenom r ^ (k + 1))) +
          (2 * r + 1) / ((1 + r) * quadDenom r ^ k)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have h1r : 1 + r ≠ 0 := by linarith
    have hq_ne : quadDenom r ≠ 0 := (quadDenom_pos r).ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + r)) r := by
      simpa using ((hasDerivAt_id r).const_add 1).log h1r
    have heq : (fun x : ℝ ↦ (2 * x + 1) * Real.log (1 + x) / quadDenom x ^ k) =
        fun x : ℝ ↦ ((2 * x + 1) / quadDenom x ^ k) * Real.log (1 + x) :=
      funext fun _ ↦ (div_mul_eq_mul_div _ _ _).symm
    rw [heq]
    refine ((hasDerivAt_two_mul_add_one_div_quadDenom_pow k r).mul h2).congr_deriv ?_
    rw [pow_succ (quadDenom r) k]; field_simp [h1r, hq_ne]
  have hcont0 : ContinuousWithinAt
      (fun r : ℝ ↦ (2 * r + 1) * Real.log (1 + r) / quadDenom r ^ k) (Set.Ici 0) 0 := by
    have hcont_at : ContinuousAt
        (fun r : ℝ ↦ (2 * r + 1) * Real.log (1 + r) / quadDenom r ^ k) 0 := by
      unfold quadDenom; fun_prop (disch := positivity)
    exact hcont_at.continuousWithinAt
  have h1 := (integrableOn_Ioi_log_one_add_div_quadDenom_pow hk).const_mul (2 - 4 * (k : ℝ))
  have h2 := (integrableOn_Ioi_log_one_add_div_quadDenom_pow (by omega : 1 ≤ k + 1)).const_mul
    (3 * (k : ℝ))
  have h3 := integrableOn_Ioi_I_integrand hk
  have h12 : IntegrableOn (fun r ↦ (2 - 4 * (k : ℝ)) * (Real.log (1 + r) / quadDenom r ^ k) +
      (3 * (k : ℝ)) * (Real.log (1 + r) / quadDenom r ^ (k + 1))) (Set.Ioi 0) := h1.add h2
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
    (h12.add h3) (tendsto_log_antideriv_atTop hk)
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    show (2 * (0 : ℝ) + 1) * Real.log (1 + 0) / quadDenom 0 ^ k = 0 by simp, zero_sub] at hftc
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]; linarith

/-- Reduction table expressing $K_2, \dots, K_7$ in terms of $K_1$, $\pi$, and $\sqrt{3}$. -/
theorem K_int_table :
    K_int 2 = (2 / 3 : ℝ) * K_int 1 - Real.pi / (3 * Real.sqrt 3) ∧
      K_int 3 = (2 / 3 : ℝ) * K_int 1 - 7 * Real.pi / (18 * Real.sqrt 3) ∧
      K_int 4 = (20 / 27 : ℝ) * K_int 1 - 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 54 ∧
      K_int 5 = (70 / 81 : ℝ) * K_int 1 - 167 * Real.pi / (324 * Real.sqrt 3) - 4 / 81 ∧
      K_int 6 = (28 / 27 : ℝ) * K_int 1 - 1477 * Real.pi / (2430 * Real.sqrt 3) - 5 / 54 ∧
      K_int 7 = (308 / 243 : ℝ) * K_int 1 - 884 * Real.pi / (1215 * Real.sqrt 3) - 1463 / 9720 := by
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨hI2, hI3, hI4, hI5, hI6⟩ := I_int_table
  have h2 : K_int 2 = (2 / 3 : ℝ) * K_int 1 - Real.pi / (3 * Real.sqrt 3) := by
    rw [K_int_succ (k := 1) le_rfl, I_int_one]; norm_num; field_simp [hsqrt3_ne]
  have h3 : K_int 3 = (2 / 3 : ℝ) * K_int 1 - 7 * Real.pi / (18 * Real.sqrt 3) := by
    rw [K_int_succ (k := 2) (by norm_num), h2, hI2]; norm_num; field_simp [hsqrt3_ne]; ring
  have h4 : K_int 4 = (20 / 27 : ℝ) * K_int 1 - 4 * Real.pi / (9 * Real.sqrt 3) - 1 / 54 := by
    rw [K_int_succ (k := 3) (by norm_num), h3, hI3]; norm_num; field_simp [hsqrt3_ne]; ring
  have h5 : K_int 5 = (70 / 81 : ℝ) * K_int 1 - 167 * Real.pi / (324 * Real.sqrt 3) - 4 / 81 := by
    rw [K_int_succ (k := 4) (by norm_num), h4, hI4]; norm_num; field_simp [hsqrt3_ne]; ring
  have h6 : K_int 6 =
      (28 / 27 : ℝ) * K_int 1 - 1477 * Real.pi / (2430 * Real.sqrt 3) - 5 / 54 := by
    rw [K_int_succ (k := 5) (by norm_num), h5, hI5]; norm_num; field_simp [hsqrt3_ne]; ring
  have h7 : K_int 7 =
      (308 / 243 : ℝ) * K_int 1 - 884 * Real.pi / (1215 * Real.sqrt 3) - 1463 / 9720 := by
    rw [K_int_succ (k := 6) (by norm_num), h6, hI6]; norm_num; field_simp [hsqrt3_ne]; ring
  exact ⟨h2, h3, h4, h5, h6, h7⟩

end Papers.arxiv_2508_14172
