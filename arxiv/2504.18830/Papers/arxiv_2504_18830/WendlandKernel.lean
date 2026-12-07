module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18830.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wendland Kernel Mean Embeddings

Formalization of Section 3.3 of Briol, Gessner, Karvonen, and Mahsereci,
*A Dictionary of Closed-Form Kernel Mean Embeddings* (`arXiv:2504.18830v1`), covering:

1. Even-order Wendland kernels $K^0, K^2, K^4$ constructed via `Wendland.wendlandTruncPow`.
2. Closed-form mean embedding $K_P^0$ and double integral $K_{PP}^0$ for the 1D uniform measure
   on $[a, b]$, together with a counterexample and repair for the printed third-branch
   inequality.
3. Closed-form mean embeddings $K_P^0$ and $K_P^2$ for the centered 1D Gaussian measure
   $\mathcal{N}(0, \sigma^2)$.

## Main declarations

* `Papers.arxiv_2504_18830.wendland0Kernel`: degree-0 Wendland kernel $K^0(x, y)$.
* `Papers.arxiv_2504_18830.wendland2Kernel`: degree-2 Wendland kernel $K^2(x, y)$.
* `Papers.arxiv_2504_18830.wendland4Kernel`: degree-4 Wendland kernel $K^4(x, y)$.
* `Papers.arxiv_2504_18830.wendland0Kernel_mean_uniform`: closed-form $K_P^0(x)$ for 1D uniform
  measures.
* `Papers.arxiv_2504_18830.wendland0Kernel_double_uniform`: repaired closed-form $K_{PP}^0$ for
  1D uniform measures.
* `Papers.arxiv_2504_18830.wendland0Kernel_double_uniform_paper_counterexample`:
  counterexample at $a = 0, b = 1/2, \ell = 1$ showing the integral is $5/6$ whereas the
  literal printed formula evaluates to $3/2$.
* `Papers.arxiv_2504_18830.wendland0Kernel_mean_gaussian`: closed-form $K_P^0(x)$ for centered
  1D Gaussian measures.
* `Papers.arxiv_2504_18830.wendland2Kernel_mean_gaussian`: closed-form $K_P^2(x)$ for centered
  1D Gaussian measures.

## Source correspondence

* Equation `(32)` (`main.tex:399-402`): `wendland0Kernel`, `wendland2Kernel`, `wendland4Kernel`.
* Equation `(33)` (`eq:Kp_wendland0_uniform`, `main.tex:411-419`):
  `wendland0Kernel_mean_uniform`.
* Equation `(34)` (`eq:Kpp_wendland0_uniform`, `main.tex:421-429`):
  `wendland0Kernel_double_uniform`, `wendland0Kernel_double_uniform_paper_counterexample`.
* Equation `(35)` (`eq:Kp_wendland0_gauss`, `main.tex:437-439`):
  `wendland0Kernel_mean_gaussian`.
* Equation `(36)` (`eq:Kp_wendland2_gauss`, `main.tex:440-450`):
  `wendland2Kernel_mean_gaussian`.

## Formalization Notes

* Equation `(34)` (`eq:Kpp_wendland0_uniform`, `main.tex:422-428`): the third branch prints
  $1 - r/(3\ell)$ under the condition $r > \ell$ instead of $r \le \ell$, and includes a
  redundant fourth branch. At $a = 0$, $b = 1/2$, $\ell = 1$ ($r = 1/2 \le \ell$), the true
  double integral is $5/6$, whereas the printed formula falls through to its fourth branch and
  evaluates to $3/2$. See `wendland0Kernel_double_uniform` and
  `wendland0Kernel_double_uniform_paper_counterexample`.
-/

open MeasureTheory Set
open scoped NNReal Real

namespace Papers.arxiv_2504_18830

public section

section WendlandDefinitions

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The degree-0 Wendland kernel $K^0(x, y) = (1 - \tau)_+$ with $\tau = \|x - y\| / \ell$. -/
noncomputable def wendland0Kernel (ℓ : ℝ) (x y : E) : ℝ :=
  Wendland.wendlandTruncPow 1 (‖x - y‖ / ℓ)

theorem wendland0Kernel_def (ℓ : ℝ) (x y : E) :
    wendland0Kernel ℓ x y = Wendland.wendlandTruncPow 1 (‖x - y‖ / ℓ) := by rfl

/-- The degree-2 Wendland kernel $K^2(x, y) = (1 - \tau)_+^3 (3\tau + 1)$ with
$\tau = \|x - y\| / \ell$. -/
noncomputable def wendland2Kernel (ℓ : ℝ) (x y : E) : ℝ :=
  let τ := ‖x - y‖ / ℓ
  Wendland.wendlandTruncPow 3 τ * (3 * τ + 1)

theorem wendland2Kernel_def (ℓ : ℝ) (x y : E) :
    wendland2Kernel ℓ x y =
      let τ := ‖x - y‖ / ℓ
      Wendland.wendlandTruncPow 3 τ * (3 * τ + 1) := by rfl

/-- The degree-4 Wendland kernel $K^4(x, y) = (1 - \tau)_+^5 (8\tau^2 + 5\tau + 1)$ with
$\tau = \|x - y\| / \ell$. -/
noncomputable def wendland4Kernel (ℓ : ℝ) (x y : E) : ℝ :=
  let τ := ‖x - y‖ / ℓ
  Wendland.wendlandTruncPow 5 τ * (8 * τ ^ 2 + 5 * τ + 1)

theorem wendland4Kernel_def (ℓ : ℝ) (x y : E) :
    wendland4Kernel ℓ x y =
      let τ := ‖x - y‖ / ℓ
      Wendland.wendlandTruncPow 5 τ * (8 * τ ^ 2 + 5 * τ + 1) := by rfl

end WendlandDefinitions

section WendlandUniform

private lemma wendland0Kernel_real_of_le {ℓ x y : ℝ} (hℓ : 0 < ℓ) (h : |x - y| ≤ ℓ) :
    wendland0Kernel ℓ x y = 1 - |x - y| / ℓ := by
  rw [wendland0Kernel_def, Wendland.wendlandTruncPow_def, pow_one, Real.norm_eq_abs]
  have hle : |x - y| / ℓ ≤ 1 := (div_le_one hℓ).mpr h
  exact max_eq_left (sub_nonneg.mpr hle)

private lemma wendland0Kernel_real_of_ge {ℓ x y : ℝ} (hℓ : 0 < ℓ) (h : ℓ ≤ |x - y|) :
    wendland0Kernel ℓ x y = 0 := by
  rw [wendland0Kernel_def, Wendland.wendlandTruncPow_def, pow_one, Real.norm_eq_abs]
  have hge : 1 ≤ |x - y| / ℓ := (one_le_div hℓ).mpr h
  exact max_eq_right (sub_nonpos.mpr hge)

private lemma continuous_wendland0Kernel_real (ℓ x : ℝ) : Continuous (wendland0Kernel ℓ x) := by
  have heq : wendland0Kernel ℓ x = fun y ↦ max (1 - ‖x - y‖ / ℓ) 0 ^ 1 := by
    ext y
    rw [wendland0Kernel_def, Wendland.wendlandTruncPow_def]
  rw [heq]
  fun_prop

private lemma intervalIntegrable_wendland0Kernel (ℓ x u v : ℝ) :
    IntervalIntegrable (wendland0Kernel ℓ x) volume u v :=
  (continuous_wendland0Kernel_real ℓ x).intervalIntegrable u v

private lemma integral_wendland0Kernel_left {ℓ a x : ℝ} (hℓ : 0 < ℓ) (hax : a ≤ x) :
    ∫ y in a..x, wendland0Kernel ℓ x y =
      if a + ℓ < x then ℓ / 2 else (x - a) - (x - a) ^ 2 / (2 * ℓ) := by
  have hint_poly : ∀ u v : ℝ,
      ∫ y in u..v, (1 - (x - y) / ℓ) =
        (v + (x - v) ^ 2 / (2 * ℓ)) - (u + (x - u) ^ 2 / (2 * ℓ)) := by
    intro u v
    have hderiv : ∀ y ∈ uIcc u v,
        HasDerivAt (fun t : ℝ ↦ t + (x - t) ^ 2 / (2 * ℓ)) (1 - (x - y) / ℓ) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := (hasDerivAt_id y).const_sub x
      have h2 := h1.pow 2
      have h3 := (hasDerivAt_id y).add (h2.div_const (2 * ℓ))
      refine h3.congr_deriv ?_
      norm_num
      field_simp [hℓ.ne']
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun y : ℝ ↦ 1 - (x - y) / ℓ)).intervalIntegrable u v)
  split_ifs with hlt
  · have h1 : a ≤ x - ℓ := by linarith
    have h2 : x - ℓ ≤ x := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_wendland0Kernel ℓ x a (x - ℓ))
      (intervalIntegrable_wendland0Kernel ℓ x (x - ℓ) x)]
    have hz : ∫ y in a..(x - ℓ), wendland0Kernel ℓ x y = 0 := by
      rw [intervalIntegral.integral_of_le h1]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_Ioc] at hy
      refine wendland0Kernel_real_of_ge hℓ ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hp : ∫ y in (x - ℓ)..x, wendland0Kernel ℓ x y = ℓ / 2 := by
      have hcongr :
          EqOn (wendland0Kernel ℓ x) (fun y ↦ 1 - (x - y) / ℓ) (uIcc (x - ℓ) x) := by
        intro y hy
        rw [uIcc_of_le h2, mem_Icc] at hy
        rw [wendland0Kernel_real_of_le hℓ (by rw [abs_of_nonneg (by linarith)]; linarith),
          abs_of_nonneg (by linarith)]
      rw [intervalIntegral.integral_congr hcongr, hint_poly]
      field_simp [hℓ.ne']
      ring
    rw [hz, hp, zero_add]
  · have hcongr : EqOn (wendland0Kernel ℓ x) (fun y ↦ 1 - (x - y) / ℓ) (uIcc a x) := by
      intro y hy
      rw [uIcc_of_le hax, mem_Icc] at hy
      rw [wendland0Kernel_real_of_le hℓ (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]
    rw [intervalIntegral.integral_congr hcongr, hint_poly]
    field_simp [hℓ.ne']
    ring

private lemma integral_wendland0Kernel_right {ℓ x b : ℝ} (hℓ : 0 < ℓ) (hxb : x ≤ b) :
    ∫ y in x..b, wendland0Kernel ℓ x y =
      if b ≥ x + ℓ then ℓ / 2 else (b - x) - (b - x) ^ 2 / (2 * ℓ) := by
  have hint_poly : ∀ u v : ℝ,
      ∫ y in u..v, (1 - (y - x) / ℓ) =
        (v - (v - x) ^ 2 / (2 * ℓ)) - (u - (u - x) ^ 2 / (2 * ℓ)) := by
    intro u v
    have hderiv : ∀ y ∈ uIcc u v,
        HasDerivAt (fun t : ℝ ↦ t - (t - x) ^ 2 / (2 * ℓ)) (1 - (y - x) / ℓ) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ t - x) 1 y := (hasDerivAt_id y).sub_const x
      have h2 := h1.pow 2
      have h3 := (hasDerivAt_id y).sub (h2.div_const (2 * ℓ))
      refine h3.congr_deriv ?_
      norm_num
      field_simp [hℓ.ne']
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun y : ℝ ↦ 1 - (y - x) / ℓ)).intervalIntegrable u v)
  split_ifs with hge
  · have h1 : x ≤ x + ℓ := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_wendland0Kernel ℓ x x (x + ℓ))
      (intervalIntegrable_wendland0Kernel ℓ x (x + ℓ) b)]
    have hp : ∫ y in x..(x + ℓ), wendland0Kernel ℓ x y = ℓ / 2 := by
      have hcongr :
          EqOn (wendland0Kernel ℓ x) (fun y ↦ 1 - (y - x) / ℓ) (uIcc x (x + ℓ)) := by
        intro y hy
        rw [uIcc_of_le h1, mem_Icc] at hy
        rw [wendland0Kernel_real_of_le hℓ
            (by rw [abs_of_nonpos (by linarith), neg_sub]; linarith),
          abs_of_nonpos (by linarith), neg_sub]
      rw [intervalIntegral.integral_congr hcongr, hint_poly]
      field_simp [hℓ.ne']
      ring
    have hz : ∫ y in (x + ℓ)..b, wendland0Kernel ℓ x y = 0 := by
      rw [intervalIntegral.integral_of_le hge]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      rw [mem_Ioc] at hy
      refine wendland0Kernel_real_of_ge hℓ ?_
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
    rw [hp, hz, add_zero]
  · have hcongr : EqOn (wendland0Kernel ℓ x) (fun y ↦ 1 - (y - x) / ℓ) (uIcc x b) := by
      intro y hy
      rw [uIcc_of_le hxb, mem_Icc] at hy
      rw [wendland0Kernel_real_of_le hℓ
          (by rw [abs_of_nonpos (by linarith), neg_sub]; linarith),
        abs_of_nonpos (by linarith), neg_sub]
    rw [intervalIntegral.integral_congr hcongr, hint_poly]
    field_simp [hℓ.ne']
    ring

/-- Closed-form kernel mean embedding $K_P^0(x)$ of the degree-0 Wendland kernel under the
uniform probability measure on $[a, b]$ with $a < b$, $r = b - a$, and length-scale $\ell > 0$. -/
theorem wendland0Kernel_mean_uniform {a b ℓ x : ℝ} (hab : a < b) (hℓ : 0 < ℓ)
    (hx : x ∈ Icc a b) :
    kernelMeanEmbedding (wendland0Kernel ℓ) (TauCeti.Probability.uniformMeasure a b) x =
      let r := b - a
      if b ≥ x + ℓ ∧ a + ℓ < x then
        ℓ / r
      else if b ≥ x + ℓ ∧ a + ℓ ≥ x then
        (2 * x * (a + ℓ) + ℓ ^ 2 - a ^ 2 - 2 * a * ℓ - x ^ 2) / (2 * r * ℓ)
      else if b < x + ℓ ∧ a + ℓ < x then
        (2 * b * (ℓ + x) + ℓ ^ 2 - b ^ 2 - 2 * ℓ * x - x ^ 2) / (2 * r * ℓ)
      else
        (2 * (b * ℓ + b * x + a * x) - a ^ 2 - b ^ 2 - 2 * (a * ℓ + x ^ 2)) /
          (2 * r * ℓ) := by
  dsimp only
  set r := b - a
  have hr : 0 < r := sub_pos.mpr hab
  rw [kernelMeanEmbedding_def, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_wendland0Kernel ℓ x a x)
      (intervalIntegrable_wendland0Kernel ℓ x x b),
    integral_wendland0Kernel_left hℓ hx.1, integral_wendland0Kernel_right hℓ hx.2]
  by_cases h1 : b ≥ x + ℓ <;> by_cases h2 : a + ℓ < x
  · simp only [h1, h2, and_self, ite_true]
    field_simp [hr.ne', hℓ.ne']
    ring
  · have h2' : a + ℓ ≥ x := not_lt.mp h2
    simp only [h1, h2, h2', and_false, and_self, ite_false, ite_true]
    field_simp [hr.ne', hℓ.ne']
    ring
  · have h1' : b < x + ℓ := not_le.mp h1
    simp only [h1, h2, h1', false_and, and_self, ite_false, ite_true]
    field_simp [hr.ne', hℓ.ne']
    ring
  · simp only [h1, h2, false_and, and_false, ite_false]
    field_simp [hr.ne', hℓ.ne']
    ring

private lemma integral_quad_polynomial (c₂ c₁ c₀ u v : ℝ) :
    ∫ x in u..v, (c₂ * x ^ 2 + c₁ * x + c₀) =
      (c₂ / 3 * v ^ 3 + c₁ / 2 * v ^ 2 + c₀ * v) -
        (c₂ / 3 * u ^ 3 + c₁ / 2 * u ^ 2 + c₀ * u) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t : ℝ ↦ c₂ / 3 * t ^ 3 + c₁ / 2 * t ^ 2 + c₀ * t)
        (c₂ * x ^ 2 + c₁ * x + c₀) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).pow 3).const_mul (c₂ / 3)
    have h2 := ((hasDerivAt_id x).pow 2).const_mul (c₁ / 2)
    have h3 := (hasDerivAt_id x).const_mul c₀
    refine ((h1.add h2).add h3).congr_deriv ?_
    dsimp only [id_eq]
    norm_num
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun x : ℝ ↦ c₂ * x ^ 2 + c₁ * x + c₀)).intervalIntegrable u v)

private lemma intervalIntegrable_wendland0_mean_uniform {a b ℓ : ℝ} (hab : a < b) (hℓ : 0 < ℓ)
    (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    IntervalIntegrable
      (kernelMeanEmbedding (wendland0Kernel ℓ) (TauCeti.Probability.uniformMeasure a b))
      volume u v := by
  let r := b - a
  let f1 : ℝ → ℝ := fun _ ↦ ℓ / r
  let f2 : ℝ → ℝ := fun x ↦ (2 * x * (a + ℓ) + ℓ ^ 2 - a ^ 2 - 2 * a * ℓ - x ^ 2) / (2 * r * ℓ)
  let f3 : ℝ → ℝ := fun x ↦ (2 * b * (ℓ + x) + ℓ ^ 2 - b ^ 2 - 2 * ℓ * x - x ^ 2) / (2 * r * ℓ)
  let f4 : ℝ → ℝ := fun x ↦
    (2 * (b * ℓ + b * x + a * x) - a ^ 2 - b ^ 2 - 2 * (a * ℓ + x ^ 2)) / (2 * r * ℓ)
  let s1 : Set ℝ := {x : ℝ | b ≥ x + ℓ ∧ a + ℓ < x}
  let s2 : Set ℝ := {x : ℝ | b ≥ x + ℓ ∧ a + ℓ ≥ x}
  let s3 : Set ℝ := {x : ℝ | b < x + ℓ ∧ a + ℓ < x}
  let s4 : Set ℝ := (s1 ∪ s2 ∪ s3)ᶜ
  let g : ℝ → ℝ :=
    s1.indicator f1 + s2.indicator f2 + s3.indicator f3 + s4.indicator f4
  have hs1 : MeasurableSet s1 :=
    (measurableSet_le (measurable_id.add_const ℓ) measurable_const).inter
      (measurableSet_lt measurable_const measurable_id)
  have hs2 : MeasurableSet s2 :=
    (measurableSet_le (measurable_id.add_const ℓ) measurable_const).inter
      (measurableSet_le measurable_id measurable_const)
  have hs3 : MeasurableSet s3 :=
    (measurableSet_lt measurable_const (measurable_id.add_const ℓ)).inter
      (measurableSet_lt measurable_const measurable_id)
  have hs4 : MeasurableSet s4 := ((hs1.union hs2).union hs3).compl
  have hg : IntervalIntegrable g volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    have hf1 : IntegrableOn f1 (Ioc u v) volume :=
      (by fun_prop : Continuous f1).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hf2 : IntegrableOn f2 (Ioc u v) volume :=
      (by fun_prop : Continuous f2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hf3 : IntegrableOn f3 (Ioc u v) volume :=
      (by fun_prop : Continuous f3).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hf4 : IntegrableOn f4 (Ioc u v) volume :=
      (by fun_prop : Continuous f4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (((hf1.indicator hs1).add (hf2.indicator hs2)).add (hf3.indicator hs3)).add
      (hf4.indicator hs4)
  refine hg.congr fun x hx ↦ ?_
  rw [uIoc_of_le huv, mem_Ioc] at hx
  rw [wendland0Kernel_mean_uniform hab hℓ ⟨le_trans hu.1 hx.1.le, le_trans hx.2 hv.2⟩]
  dsimp only [g, Pi.add_apply]
  by_cases h1 : b ≥ x + ℓ <;> by_cases h2 : a + ℓ < x
  · have h1m : x ∈ s1 := ⟨h1, h2⟩
    have h2m : x ∉ s2 := fun h ↦ absurd h.2 (not_le.mpr h2)
    have h3m : x ∉ s3 := fun h ↦ absurd h.1 (not_lt.mpr h1)
    simp [s1, s2, s3, s4, h1, h2, h1m, h2m, h3m, f1, r]
  · have h2' : a + ℓ ≥ x := not_lt.mp h2
    have h1m : x ∉ s1 := fun h ↦ h2 h.2
    have h2m : x ∈ s2 := ⟨h1, h2'⟩
    have h3m : x ∉ s3 := fun h ↦ h2 h.2
    simp [s1, s2, s3, s4, h1, h2, h2', h1m, h2m, h3m, f2, r]
  · have h1' : b < x + ℓ := not_le.mp h1
    have h1m : x ∉ s1 := fun h ↦ h1 h.1
    have h2m : x ∉ s2 := fun h ↦ h1 h.1
    have h3m : x ∈ s3 := ⟨h1', h2⟩
    simp [s1, s2, s3, s4, h1, h2, h1', h1m, h2m, h3m, f3, r]
  · have h1m : x ∉ s1 := fun h ↦ h1 h.1
    have h2m : x ∉ s2 := fun h ↦ h1 h.1
    have h3m : x ∉ s3 := fun h ↦ h2 h.2
    simp [s1, s2, s3, s4, h1, h2, h1m, h2m, h3m, f4, r]

/-- Repaired closed-form double integral $K_{PP}^0$ of the degree-0 Wendland kernel under the
uniform probability measure on $[a, b]$ with $a < b$, $r = b - a$, and length-scale $\ell > 0$. -/
theorem wendland0Kernel_double_uniform {a b ℓ : ℝ} (hab : a < b) (hℓ : 0 < ℓ) :
    kernelDoubleIntegral (wendland0Kernel ℓ) (TauCeti.Probability.uniformMeasure a b)
        (TauCeti.Probability.uniformMeasure a b) =
      let r := b - a
      if r = 2 * ℓ then 5 / 12
      else if ℓ < r then ℓ * (3 * r - ℓ) / (3 * r ^ 2)
      else 1 - r / (3 * ℓ) := by
  dsimp only
  set r := b - a
  have hr : 0 < r := sub_pos.mpr hab
  let P := TauCeti.Probability.uniformMeasure a b
  rw [kernelDoubleIntegral_def, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hmain : ∫ x in a..b, kernelMeanEmbedding (wendland0Kernel ℓ) P x =
      if ℓ < r then ℓ * (3 * r - ℓ) / (3 * r) else r * (1 - r / (3 * ℓ)) := by
    by_cases hlr : ℓ < r
    · simp only [hlr, ite_true]
      by_cases h2l : 2 * ℓ ≤ r
      · have h1 : a ≤ a + ℓ := by linarith
        have h2 : a + ℓ ≤ b - ℓ := by linarith
        have h3 : b - ℓ ≤ b := by linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_wendland0_mean_uniform hab hℓ a (a + ℓ)
            ⟨le_rfl, hab.le⟩ ⟨h1, by linarith⟩ h1)
          (intervalIntegrable_wendland0_mean_uniform hab hℓ (a + ℓ) b
            ⟨h1, by linarith⟩ ⟨hab.le, le_rfl⟩ (by linarith)),
          ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_wendland0_mean_uniform hab hℓ (a + ℓ) (b - ℓ)
            ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2)
          (intervalIntegrable_wendland0_mean_uniform hab hℓ (b - ℓ) b
            ⟨by linarith, h3⟩ ⟨hab.le, le_rfl⟩ h3)]
        have hi1 : ∫ x in a..(a + ℓ), kernelMeanEmbedding (wendland0Kernel ℓ) P x =
            5 * ℓ ^ 2 / (6 * r) := by
          have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
              (fun x ↦ (-1 / (2 * r * ℓ)) * x ^ 2 +
                ((a + ℓ) / (r * ℓ)) * x + (ℓ ^ 2 - a ^ 2 - 2 * a * ℓ) / (2 * r * ℓ))
              (uIcc a (a + ℓ)) := by
            intro x hx
            rw [uIcc_of_le h1, mem_Icc] at hx
            rw [wendland0Kernel_mean_uniform hab hℓ ⟨hx.1, by linarith⟩]
            have hb : b ≥ x + ℓ := by linarith
            have ha : ¬ (a + ℓ < x) := not_lt.mpr hx.2
            simp only [hb, ha, and_false, and_true, not_lt.mp ha, ite_false, ite_true]
            field_simp [hr.ne', hℓ.ne']; ring
          rw [intervalIntegral.integral_congr hc, integral_quad_polynomial]
          field_simp [hr.ne', hℓ.ne']; ring
        have hi2 : ∫ x in (a + ℓ)..(b - ℓ), kernelMeanEmbedding (wendland0Kernel ℓ) P x =
            ℓ * (r - 2 * ℓ) / r := by
          rw [intervalIntegral.integral_of_le h2]
          have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
              (fun _ ↦ ℓ / r) (Ioc (a + ℓ) (b - ℓ)) := by
            intro x hx
            rw [mem_Ioc] at hx
            rw [wendland0Kernel_mean_uniform hab hℓ ⟨by linarith, by linarith⟩]
            have hb : b ≥ x + ℓ := by linarith
            have ha : a + ℓ < x := hx.1
            simp only [hb, ha, and_self, ite_true]; rfl
          rw [setIntegral_congr_fun measurableSet_Ioc hc, MeasureTheory.integral_const,
            Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          field_simp [hr.ne']; ring
        have hi3 : ∫ x in (b - ℓ)..b, kernelMeanEmbedding (wendland0Kernel ℓ) P x =
            5 * ℓ ^ 2 / (6 * r) := by
          rw [intervalIntegral.integral_of_le h3]
          have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
              (fun x ↦ (-1 / (2 * r * ℓ)) * x ^ 2 +
                ((b - ℓ) / (r * ℓ)) * x + (2 * b * ℓ + ℓ ^ 2 - b ^ 2) / (2 * r * ℓ))
              (Ioc (b - ℓ) b) := by
            intro x hx
            rw [mem_Ioc] at hx
            rw [wendland0Kernel_mean_uniform hab hℓ ⟨by linarith, hx.2⟩]
            have hb : ¬ (b ≥ x + ℓ) := not_le.mpr (by linarith [hx.1])
            have ha : a + ℓ < x := by linarith [hx.1]
            simp only [hb, ha, false_and, and_true, not_le.mp hb, ite_false, ite_true]
            field_simp [hr.ne', hℓ.ne']; ring
          rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le h3,
            integral_quad_polynomial]
          field_simp [hr.ne', hℓ.ne']; ring
        rw [hi1, hi2, hi3]
        field_simp [hr.ne']; ring
      · have hlt2 : r < 2 * ℓ := not_le.mp h2l
        have h1 : a ≤ b - ℓ := by linarith
        have h2 : b - ℓ ≤ a + ℓ := by linarith
        have h3 : a + ℓ ≤ b := by linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_wendland0_mean_uniform hab hℓ a (b - ℓ)
            ⟨le_rfl, hab.le⟩ ⟨h1, by linarith⟩ h1)
          (intervalIntegrable_wendland0_mean_uniform hab hℓ (b - ℓ) b
            ⟨h1, by linarith⟩ ⟨hab.le, le_rfl⟩ (by linarith)),
          ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_wendland0_mean_uniform hab hℓ (b - ℓ) (a + ℓ)
            ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2)
          (intervalIntegrable_wendland0_mean_uniform hab hℓ (a + ℓ) b
            ⟨by linarith, h3⟩ ⟨hab.le, le_rfl⟩ h3)]
        have hi1 : ∫ x in a..(b - ℓ), kernelMeanEmbedding (wendland0Kernel ℓ) P x =
            ((r - ℓ) ^ 2 / 2 - (r - ℓ) ^ 3 / (6 * ℓ) + ℓ * (r - ℓ) / 2) / r := by
          have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
              (fun x ↦ (-1 / (2 * r * ℓ)) * x ^ 2 +
                ((a + ℓ) / (r * ℓ)) * x + (ℓ ^ 2 - a ^ 2 - 2 * a * ℓ) / (2 * r * ℓ))
              (uIcc a (b - ℓ)) := by
            intro x hx
            rw [uIcc_of_le h1, mem_Icc] at hx
            rw [wendland0Kernel_mean_uniform hab hℓ ⟨hx.1, by linarith⟩]
            have hb : b ≥ x + ℓ := by linarith
            have ha : ¬ (a + ℓ < x) := not_lt.mpr (by linarith)
            simp only [hb, ha, and_false, and_true, not_lt.mp ha, ite_false, ite_true]
            field_simp [hr.ne', hℓ.ne']; ring
          rw [intervalIntegral.integral_congr hc, integral_quad_polynomial]
          field_simp [hr.ne', hℓ.ne']; ring
        have hi2 : ∫ x in (b - ℓ)..(a + ℓ), kernelMeanEmbedding (wendland0Kernel ℓ) P x =
            (r * (2 * ℓ - r) - (ℓ ^ 3 - (r - ℓ) ^ 3) / (3 * ℓ)) / r := by
          rw [intervalIntegral.integral_of_le h2]
          have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
              (fun x ↦ (-1 / (r * ℓ)) * x ^ 2 +
                ((b + a) / (r * ℓ)) * x +
                (2 * (b * ℓ - a * ℓ) - a ^ 2 - b ^ 2) / (2 * r * ℓ))
              (Ioc (b - ℓ) (a + ℓ)) := by
            intro x hx
            rw [mem_Ioc] at hx
            rw [wendland0Kernel_mean_uniform hab hℓ ⟨by linarith, by linarith⟩]
            have hb : ¬ (b ≥ x + ℓ) := not_le.mpr (by linarith [hx.1])
            have ha : ¬ (a + ℓ < x) := not_lt.mpr hx.2
            simp only [hb, ha, false_and, and_false, ite_false]
            field_simp [hr.ne', hℓ.ne']; ring
          rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le h2,
            integral_quad_polynomial]
          field_simp [hr.ne', hℓ.ne']; ring
        have hi3 : ∫ x in (a + ℓ)..b, kernelMeanEmbedding (wendland0Kernel ℓ) P x =
            ((r - ℓ) ^ 2 / 2 - (r - ℓ) ^ 3 / (6 * ℓ) + ℓ * (r - ℓ) / 2) / r := by
          rw [intervalIntegral.integral_of_le h3]
          have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
              (fun x ↦ (-1 / (2 * r * ℓ)) * x ^ 2 +
                ((b - ℓ) / (r * ℓ)) * x + (2 * b * ℓ + ℓ ^ 2 - b ^ 2) / (2 * r * ℓ))
              (Ioc (a + ℓ) b) := by
            intro x hx
            rw [mem_Ioc] at hx
            rw [wendland0Kernel_mean_uniform hab hℓ ⟨by linarith, hx.2⟩]
            have hb : ¬ (b ≥ x + ℓ) := not_le.mpr (by linarith [hx.1])
            have ha : a + ℓ < x := hx.1
            simp only [hb, ha, false_and, and_true, not_le.mp hb, ite_false, ite_true]
            field_simp [hr.ne', hℓ.ne']; ring
          rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le h3,
            integral_quad_polynomial]
          field_simp [hr.ne', hℓ.ne']; ring
        rw [hi1, hi2, hi3]
        field_simp [hr.ne', hℓ.ne']; ring
    · simp only [hlr, ite_false]
      have hle : r ≤ ℓ := not_lt.mp hlr
      rw [intervalIntegral.integral_of_le hab.le]
      have hc : EqOn (kernelMeanEmbedding (wendland0Kernel ℓ) P)
          (fun x ↦ (-1 / (r * ℓ)) * x ^ 2 +
            ((b + a) / (r * ℓ)) * x +
            (2 * (b * ℓ - a * ℓ) - a ^ 2 - b ^ 2) / (2 * r * ℓ))
          (Ioc a b) := by
        intro x hx
        rw [mem_Ioc] at hx
        rw [wendland0Kernel_mean_uniform hab hℓ ⟨hx.1.le, hx.2⟩]
        have hb : ¬ (b ≥ x + ℓ) := not_le.mpr (by linarith [hx.1])
        have ha : ¬ (a + ℓ < x) := not_lt.mpr (by linarith [hx.2])
        simp only [hb, ha, false_and, and_false, ite_false]
        field_simp [hr.ne', hℓ.ne']; ring
      rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hab.le,
        integral_quad_polynomial]
      field_simp [hr.ne', hℓ.ne']; ring
  rw [hmain]
  by_cases heq : r = 2 * ℓ
  · have hlr : ℓ < r := by linarith
    have hpos :
        (if ℓ < r then ℓ * (3 * r - ℓ) / (3 * r) else r * (1 - r / (3 * ℓ))) =
          ℓ * (3 * r - ℓ) / (3 * r) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlr h
    have hrhs :
        (if r = 2 * ℓ then (5 / 12 : ℝ)
          else if ℓ < r then ℓ * (3 * r - ℓ) / (3 * r ^ 2) else 1 - r / (3 * ℓ)) = 5 / 12 :=
      ite_eq_left_iff.mpr fun h ↦ absurd heq h
    rw [hpos, hrhs, heq]
    field_simp [hℓ.ne']
    have hba : b - a = 2 * ℓ := heq
    linarith
  · simp only [heq, ite_false]
    by_cases hlr : ℓ < r
    · simp only [hlr, ite_true]
      field_simp [hr.ne']
      ring
    · simp only [hlr, ite_false]
      field_simp [hr.ne', hℓ.ne']
      ring

/-- Counterexample to the literal third-branch condition $r > \ell$ of the printed uniform
degree-0 Wendland double integral: at $a = 0$, $b = 1/2$, $\ell = 1$ ($r = 1/2$), the double
integral equals $5/6$, whereas the literal printed piecewise formula evaluates to $3/2$. -/
theorem wendland0Kernel_double_uniform_paper_counterexample :
    let a : ℝ := 0
    let b : ℝ := 1 / 2
    let ℓ : ℝ := 1
    let r : ℝ := b - a
    let paperExpr : ℝ :=
      if r = 2 * ℓ then 5 / 12
      else if ℓ < r ∧ r ≠ 2 * ℓ then ℓ * (3 * r - ℓ) / (3 * r ^ 2)
      else if r > ℓ then 1 - r / (3 * ℓ)
      else ℓ * (9 * r - 2 * ℓ) / (3 * r ^ 2) + r / (3 * ℓ) - 2
    a < b ∧ 0 < ℓ ∧
      kernelDoubleIntegral (wendland0Kernel ℓ) (TauCeti.Probability.uniformMeasure a b)
        (TauCeti.Probability.uniformMeasure a b) = 5 / 6 ∧
      paperExpr = 3 / 2 ∧
      kernelDoubleIntegral (wendland0Kernel ℓ) (TauCeti.Probability.uniformMeasure a b)
        (TauCeti.Probability.uniformMeasure a b) ≠ paperExpr := by
  intro a b ℓ r paperExpr
  have hval := wendland0Kernel_double_uniform (by norm_num : a < b) (by norm_num : (0 : ℝ) < ℓ)
  dsimp only at hval
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hval]
    norm_num [r, a, b, ℓ]
  · norm_num [paperExpr, r, a, b, ℓ]
  · rw [hval]
    norm_num [paperExpr, r, a, b, ℓ]

end WendlandUniform

section WendlandGaussian

private lemma wendland2Kernel_real_of_le {ℓ x y : ℝ} (hℓ : 0 < ℓ) (h : |x - y| ≤ ℓ) :
    wendland2Kernel ℓ x y =
      (1 - |x - y| / ℓ) ^ 3 * (3 * (|x - y| / ℓ) + 1) := by
  rw [wendland2Kernel_def]
  dsimp only
  rw [Wendland.wendlandTruncPow_def, Real.norm_eq_abs]
  have hle : |x - y| / ℓ ≤ 1 := (div_le_one hℓ).mpr h
  simp only [max_eq_left (sub_nonneg.mpr hle)]

private lemma wendland2Kernel_real_of_ge {ℓ x y : ℝ} (hℓ : 0 < ℓ) (h : ℓ ≤ |x - y|) :
    wendland2Kernel ℓ x y = 0 := by
  rw [wendland2Kernel_def]
  dsimp only
  rw [Wendland.wendlandTruncPow_def, Real.norm_eq_abs]
  have hge : 1 ≤ |x - y| / ℓ := (one_le_div hℓ).mpr h
  simp only [max_eq_right (sub_nonpos.mpr hge), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul]

private lemma continuous_wendland2Kernel_real (ℓ x : ℝ) : Continuous (wendland2Kernel ℓ x) := by
  have heq : wendland2Kernel ℓ x =
      fun y ↦ max (1 - ‖x - y‖ / ℓ) 0 ^ 3 * (3 * (‖x - y‖ / ℓ) + 1) := by
    ext y
    rw [wendland2Kernel_def]
    dsimp only
    rw [Wendland.wendlandTruncPow_def]
  rw [heq]
  fun_prop

private lemma gaussianPDFReal_zero_sq (σ y : ℝ) (hσ : 0 < σ) :
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y =
      (√2 * σ * √π)⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ (sq_nonneg σ), sub_zero]
  have hsq : √(2 * π * σ ^ 2) = √2 * σ * √π := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
    ring
  rw [hsq]

private lemma integral_gaussianReal_eq_interval_of_support {σ ℓ x : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ)
    {K : ℝ → ℝ} (hcont : Continuous K) (hsupp : ∀ y, ℓ ≤ |x - y| → K y = 0) :
    ∫ y, K y ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) =
      (∫ y in (x - ℓ)..x,
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y * K y) +
      (∫ y in x..(x + ℓ),
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y * K y) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by
    intro h0
    have h1 : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at h1
    nlinarith
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn : ContinuousOn K (Icc (x - ℓ) (x + ℓ)))
  have hbdd : ∀ y, ‖K y‖ ≤ max C 0 := by
    intro y
    by_cases hy : y ∈ Icc (x - ℓ) (x + ℓ)
    · exact (hC y hy).trans (le_max_left C 0)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have hge : ℓ ≤ |x - y| := by
        rcases hy with hlt | hgt
        · rw [abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos (by linarith), neg_sub]
          linarith
      rw [hsupp y hge, Real.norm_eq_abs, abs_zero]
      exact le_max_right C 0
  have hint_all : Integrable (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 v y * K y) volume := by
    simpa [mul_comm] using
      (ProbabilityTheory.integrable_gaussianPDFReal 0 v).bdd_mul hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall hbdd)
  have hzero_compl : ∀ y ∉ Ioc (x - ℓ) (x + ℓ),
      ProbabilityTheory.gaussianPDFReal 0 v y * K y = 0 := by
    intro y hy
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have hge : ℓ ≤ |x - y| := by
      rcases hy with hle | hgt
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), neg_sub]
        linarith
    rw [hsupp y hge, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl,
    ← intervalIntegral.integral_of_le (by linarith : x - ℓ ≤ x + ℓ),
    ← intervalIntegral.integral_add_adjacent_intervals
      hint_all.intervalIntegrable hint_all.intervalIntegrable]

private lemma hasDerivAt_erf_poly_gaussian (σ s P : ℝ) (Q Q' : ℝ → ℝ)
    (hσ : 0 < σ) (hs : s = √2 * σ) (hQ : ∀ y, HasDerivAt Q (Q' y) y) (y : ℝ) :
    HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * (P * TauCeti.Real.erf (t / s) -
        Q t * (s / √π) * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
      ((P + y * Q y - σ ^ 2 * Q' y) *
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y) y := by
  have hs_pos : 0 < s := by
    rw [hs]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hs_sq : s ^ 2 = 2 * σ ^ 2 := by
    rw [hs, mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 : HasDerivAt (fun t : ℝ ↦ t / s) s⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const s⁻¹
  have h2 := ((TauCeti.Real.hasDerivAt_erf (y / s)).comp y h1).const_mul P
  have h3 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-y / σ ^ 2) y := by
    have hp := ((hasDerivAt_id y).pow 2).neg
    refine (hp.div_const (2 * σ ^ 2)).congr_deriv ?_
    dsimp only [id_eq]
    norm_num
    field_simp [hσ.ne']
  have h4 := (Real.hasDerivAt_exp (-y ^ 2 / (2 * σ ^ 2))).comp y h3
  have h5 := ((hQ y).mul_const (s / √π)).mul h4
  have h6 := (h2.sub h5).const_mul (1 / 2 : ℝ)
  refine h6.congr_deriv ?_
  have hexp_eq : -(y / s) ^ 2 = -y ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, hs_sq]
    ring
  rw [hexp_eq, gaussianPDFReal_zero_sq σ y hσ, ← hs]
  dsimp only [Function.comp_apply]
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hs_pos.ne', hσ.ne', hpi]
  rw [hs_sq]
  ring

private lemma integral_gaussian_poly4_interval (σ c₀ c₁ c₂ c₃ c₄ u v : ℝ) (hσ : 0 < σ) :
    ∫ y in u..v,
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4) =
      let s := √2 * σ
      let φ : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / (2 * σ ^ 2))
      let P := c₀ + σ ^ 2 * c₂ + 3 * σ ^ 4 * c₄
      let Q : ℝ → ℝ := fun y ↦
        (c₁ + 2 * σ ^ 2 * c₃) + (c₂ + 3 * σ ^ 2 * c₄) * y + c₃ * y ^ 2 + c₄ * y ^ 3
      (1 / 2 : ℝ) * (P * (TauCeti.Real.erf (v / s) - TauCeti.Real.erf (u / s)) +
        (s / √π) * (Q u * φ u - Q v * φ v)) := by
  let s := √2 * σ
  let φ : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / (2 * σ ^ 2))
  let P := c₀ + σ ^ 2 * c₂ + 3 * σ ^ 4 * c₄
  let q₀ := c₁ + 2 * σ ^ 2 * c₃
  let q₁ := c₂ + 3 * σ ^ 2 * c₄
  let Q : ℝ → ℝ := fun y ↦ q₀ + q₁ * y + c₃ * y ^ 2 + c₄ * y ^ 3
  let Q' : ℝ → ℝ := fun y ↦ q₁ + 2 * c₃ * y + 3 * c₄ * y ^ 2
  have hQ : ∀ y, HasDerivAt Q (Q' y) y := by
    intro y
    have h0 : HasDerivAt (fun _ : ℝ ↦ q₀) 0 y := hasDerivAt_const y q₀
    have h1 : HasDerivAt (fun t : ℝ ↦ q₁ * t) q₁ y := by
      simpa using (hasDerivAt_id y).const_mul q₁
    have h2 := ((hasDerivAt_id y).pow 2).const_mul c₃
    have h3 := ((hasDerivAt_id y).pow 3).const_mul c₄
    refine (((h0.add h1).add h2).add h3).congr_deriv ?_
    dsimp only [id_eq]
    norm_num
    ring
  have hcont : Continuous (fun y ↦
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4)) := by
    have heq :
        (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
          (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4)) =
        (fun y ↦ (√2 * σ * √π)⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) *
          (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4)) := by
      ext y
      rw [gaussianPDFReal_zero_sq σ y hσ]
    rw [heq]
    fun_prop
  have hderiv : ∀ y ∈ uIcc u v, HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * (P * TauCeti.Real.erf (t / s) -
        Q t * (s / √π) * Real.exp (-t ^ 2 / (2 * σ ^ 2))))
      (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4)) y := by
    intro y _
    refine (hasDerivAt_erf_poly_gaussian σ s P Q Q' hσ rfl hQ y).congr_deriv ?_
    have hpoly : P + y * Q y - σ ^ 2 * Q' y =
        c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 := by
      dsimp only [P, Q, Q', q₀, q₁]
      ring
    rw [hpoly, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  dsimp only [φ]
  ring

/-- Closed-form kernel mean embedding $K_P^0(x)$ of the degree-0 Wendland kernel under the
centered univariate Gaussian measure $\mathcal{N}(0, \sigma^2)$ with $\sigma > 0$ and
length-scale $\ell > 0$. -/
theorem wendland0Kernel_mean_gaussian {σ ℓ x : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) :
    kernelMeanEmbedding (wendland0Kernel ℓ)
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) x =
      let s := √2 * σ
      let φ : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / (2 * σ ^ 2))
      (1 / (2 * ℓ)) * ((ℓ - x) * TauCeti.Real.erf ((ℓ - x) / s) +
        (ℓ + x) * TauCeti.Real.erf ((ℓ + x) / s) -
        2 * x * TauCeti.Real.erf (x / s) +
        (s / √π) * (φ (ℓ - x) + φ (ℓ + x) - 2 * φ x)) := by
  dsimp only
  rw [kernelMeanEmbedding_def,
    integral_gaussianReal_eq_interval_of_support hσ hℓ (continuous_wendland0Kernel_real ℓ x)
      (fun y hy ↦ wendland0Kernel_real_of_ge hℓ hy)]
  have hcongr_left : EqOn
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        wendland0Kernel ℓ x y)
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (((ℓ - x) / ℓ) + (1 / ℓ) * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4))
      (uIcc (x - ℓ) x) := by
    intro y hy
    rw [uIcc_of_le (by linarith : x - ℓ ≤ x), mem_Icc] at hy
    dsimp only
    rw [wendland0Kernel_real_of_le hℓ, abs_of_nonneg (by linarith)]
    · field_simp [hℓ.ne']
      ring
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hcongr_right : EqOn
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        wendland0Kernel ℓ x y)
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (((ℓ + x) / ℓ) + (-1 / ℓ) * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4))
      (uIcc x (x + ℓ)) := by
    intro y hy
    rw [uIcc_of_le (by linarith : x ≤ x + ℓ), mem_Icc] at hy
    dsimp only
    rw [wendland0Kernel_real_of_le hℓ, abs_of_nonpos (by linarith), neg_sub]
    · field_simp [hℓ.ne']
      ring
    · rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
  rw [intervalIntegral.integral_congr hcongr_left, intervalIntegral.integral_congr hcongr_right,
    integral_gaussian_poly4_interval σ ((ℓ - x) / ℓ) (1 / ℓ) 0 0 0 (x - ℓ) x hσ,
    integral_gaussian_poly4_interval σ ((ℓ + x) / ℓ) (-1 / ℓ) 0 0 0 x (x + ℓ) hσ]
  dsimp only
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [show (x - ℓ) / (√2 * σ) = -((ℓ - x) / (√2 * σ)) by ring, TauCeti.Real.erf_neg,
    show (x + ℓ) / (√2 * σ) = (ℓ + x) / (√2 * σ) by ring,
    show -(x - ℓ) ^ 2 / (2 * σ ^ 2) = -(ℓ - x) ^ 2 / (2 * σ ^ 2) by ring,
    show -(x + ℓ) ^ 2 / (2 * σ ^ 2) = -(ℓ + x) ^ 2 / (2 * σ ^ 2) by ring]
  field_simp [hℓ.ne', hpi]
  ring

/-- Closed-form kernel mean embedding $K_P^2(x)$ of the degree-2 Wendland kernel under the
centered univariate Gaussian measure $\mathcal{N}(0, \sigma^2)$ with $\sigma > 0$ and
length-scale $\ell > 0$. -/
theorem wendland2Kernel_mean_gaussian {σ ℓ x : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) :
    kernelMeanEmbedding (wendland2Kernel ℓ)
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2))) x =
      let s := √2 * σ
      let φ : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / (2 * σ ^ 2))
      (1 / (2 * ℓ ^ 4)) *
        ((s / √π) * ((φ (x - ℓ) + φ (x + ℓ)) * (ℓ ^ 3 - ℓ * (7 * σ ^ 2 + 5 * x ^ 2)) +
          16 * ℓ * (2 * σ ^ 2 + x ^ 2) * φ x -
          (φ (x + ℓ) - φ (x - ℓ)) * (ℓ ^ 2 * x + 3 * x * (5 * σ ^ 2 + x ^ 2))) +
        (ℓ ^ 4 - 6 * ℓ ^ 2 * (σ ^ 2 + x ^ 2) + 8 * ℓ * (3 * σ ^ 2 * x + x ^ 3) -
          3 * (3 * σ ^ 4 + 6 * σ ^ 2 * x ^ 2 + x ^ 4)) * TauCeti.Real.erf ((ℓ - x) / s) +
        (ℓ ^ 4 - 6 * ℓ ^ 2 * (σ ^ 2 + x ^ 2) - 8 * ℓ * (3 * σ ^ 2 * x + x ^ 3) -
          3 * (3 * σ ^ 4 + 6 * σ ^ 2 * x ^ 2 + x ^ 4)) * TauCeti.Real.erf ((ℓ + x) / s) +
        16 * ℓ * x * (3 * σ ^ 2 + x ^ 2) * TauCeti.Real.erf (x / s)) := by
  dsimp only
  rw [kernelMeanEmbedding_def,
    integral_gaussianReal_eq_interval_of_support hσ hℓ (continuous_wendland2Kernel_real ℓ x)
      (fun y hy ↦ wendland2Kernel_real_of_ge hℓ hy)]
  let d := ℓ ^ 4
  let c0m := (ℓ ^ 4 - 6 * ℓ ^ 2 * x ^ 2 + 8 * ℓ * x ^ 3 - 3 * x ^ 4) / d
  let c1m := (12 * ℓ ^ 2 * x - 24 * ℓ * x ^ 2 + 12 * x ^ 3) / d
  let c2m := (-6 * ℓ ^ 2 + 24 * ℓ * x - 18 * x ^ 2) / d
  let c3m := (-8 * ℓ + 12 * x) / d
  let c4m := (-3 : ℝ) / d
  let c0p := (ℓ ^ 4 - 6 * ℓ ^ 2 * x ^ 2 - 8 * ℓ * x ^ 3 - 3 * x ^ 4) / d
  let c1p := (12 * ℓ ^ 2 * x + 24 * ℓ * x ^ 2 + 12 * x ^ 3) / d
  let c2p := (-6 * ℓ ^ 2 - 24 * ℓ * x - 18 * x ^ 2) / d
  let c3p := (8 * ℓ + 12 * x) / d
  let c4p := (-3 : ℝ) / d
  have hcongr_left : EqOn
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        wendland2Kernel ℓ x y)
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (c0m + c1m * y + c2m * y ^ 2 + c3m * y ^ 3 + c4m * y ^ 4))
      (uIcc (x - ℓ) x) := by
    intro y hy
    rw [uIcc_of_le (by linarith : x - ℓ ≤ x), mem_Icc] at hy
    dsimp only
    rw [wendland2Kernel_real_of_le hℓ, abs_of_nonneg (by linarith)]
    · dsimp only [c0m, c1m, c2m, c3m, c4m, d]
      field_simp [hℓ.ne']
      ring
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hcongr_right : EqOn
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        wendland2Kernel ℓ x y)
      (fun y ↦ ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y *
        (c0p + c1p * y + c2p * y ^ 2 + c3p * y ^ 3 + c4p * y ^ 4))
      (uIcc x (x + ℓ)) := by
    intro y hy
    rw [uIcc_of_le (by linarith : x ≤ x + ℓ), mem_Icc] at hy
    dsimp only
    rw [wendland2Kernel_real_of_le hℓ, abs_of_nonpos (by linarith), neg_sub]
    · dsimp only [c0p, c1p, c2p, c3p, c4p, d]
      field_simp [hℓ.ne']
      ring
    · rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
  rw [intervalIntegral.integral_congr hcongr_left, intervalIntegral.integral_congr hcongr_right,
    integral_gaussian_poly4_interval σ c0m c1m c2m c3m c4m (x - ℓ) x hσ,
    integral_gaussian_poly4_interval σ c0p c1p c2p c3p c4p x (x + ℓ) hσ]
  dsimp only
  dsimp only [c0m, c1m, c2m, c3m, c4m, c0p, c1p, c2p, c3p, c4p, d]
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [show (x - ℓ) / (√2 * σ) = -((ℓ - x) / (√2 * σ)) by ring, TauCeti.Real.erf_neg,
    show (x + ℓ) / (√2 * σ) = (ℓ + x) / (√2 * σ) by ring]
  field_simp [hℓ.ne', hpi]
  ring

end WendlandGaussian

end

end Papers.arxiv_2504_18830
