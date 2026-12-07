module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Papers.arxiv_2505_20219.CurvatureAndEquivalence
public import Papers.arxiv_2505_20219.Defs

import Mathlib.Analysis.Convex.Continuous

/-!
# Polyak Surrogate Curvature, One-Step LSUC Analysis, and Deterministic Rates

Convexity, subdifferential chain rule, LSUC and quadratic growth (Theorem 1), one-step LSUC
descent (Lemma 1), equivalence with the Polyak stepsize (Theorem 2), deterministic rates, and
Fejér-monotone last-iterate convergence for `polyakSurrogate` (`arXiv:2505.20219v2`).

## Main declarations

* `convexOn_polyakSurrogate`, `smul_mem_subdifferential_polyakSurrogate`,
  `subdifferential_polyakSurrogate_of_eq`, `mem_subdifferential_polyakSurrogate_iff`: convexity and
  exact chain rule `∂φ(y) = (f y - f xStar) • ∂f(y)` in `Papers.arxiv_2505_20219`.
* `not_hasLSUCAt_polyakSurrogate_nonsmooth`, `hasLSUCAtSubgrad_polyakSurrogate`,
  `hasLSUCAt_polyakSurrogate_of_zero_mem`, `hasLSUCAt_polyakSurrogate_of_differentiableAt`,
  `hasLSUCAt_polyakSurrogate_of_norm_sq_le`, `polyakSurrogate_quad_growth_of_hasSharpMin`,
  `not_polyakSurrogate_local_quad_growth_literal`, `polyakSurrogate_local_quad_growth`:
  Theorem 1 curvature results, counterexamples, and repairs.
* `not_weighted_sum_le_without_sub_min`, `one_step_lsuc_descent`, `sum_lsuc_descent_sub_min`,
  `lsuc_weighted_avg_sub_min_le`, `exists_lt_lsuc_best_iterate_sub_min_le`,
  `lsuc_weighted_avg_le_of_eq_zero`: Lemma 1 descent guarantees.
* `polyakStep_eq_surrogate_step`, `polyakIter_succ_eq_surrogate_step`, `polyak_rate_lipschitz`,
  `polyak_rate_selfBounded_weighted`, `polyak_rate_selfBounded_best`,
  `polyak_rate_sharp_lipschitz`: Theorem 2 equivalence and deterministic rates.
* `tendsto_polyakSurrogate_zero_of_bdd_subgrad`, `tendsto_of_isFejerMonotone_of_tendsto_surrogate`,
  `tendsto_polyakIter_of_bdd_subgrad`: last-iterate convergence (`remark:fejer`).

## Source correspondence & errata

Read against `main.tex` (`arXiv:2505.20219v2`, lines 228–367 and
953–1001). Three source-statement refinements are documented in `README.md#formalization-notes`:
1. `thm:curv-polyak` item 1 (`main.tex:279, 962`): full `‖g_y‖ ^ 2`-LSUC fails at nonsmooth
   points and `g_y = 0`; proved for `(f y - f xStar) • g`, differentiable points, and bounded `∂f`.
2. `thm:curv-polyak` item 3 (`main.tex:283, 995`): `μ * ‖g‖ ^ 2 / (2 * L)` drops a factor `1 / 2`
   (failing for `f x = x ^ 2 / 2` at `x = 1`); repaired to `μ * ‖g‖ ^ 2 / (4 * L)`.
3. `lemma:one_step` (`main.tex:305-309`): `eq:polyak_convergence_surrogates` omits `- φ(xStar)`
   (failing for `φ = 10`) and `bar_x_T` omits weights `η_t` in the numerator sum.
-/

public section

namespace Papers.arxiv_2505_20219

open Filter Finset Set Topology
open scoped RealInnerProductSpace

/-! ### Convexity and subdifferential chain rule for `polyakSurrogate` -/

section SurrogateSubdifferential

/-- The Polyak surrogate `polyakSurrogate f xStar` is globally convex whenever `f` is convex on
`Set.univ` and `xStar` is a global minimizer of `f`. -/
theorem convexOn_polyakSurrogate {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {f : H → ℝ} {xStar : H} (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) :
    ConvexOn ℝ univ (polyakSurrogate f xStar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [polyakSurrogate_def, polyakSurrogate_def, polyakSurrogate_def, smul_eq_mul, smul_eq_mul]
  set u : ℝ := f x - f xStar; set v : ℝ := f y - f xStar
  have hconv_f := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv_f
  have heq : a * u + b * v = a * f x + b * f y - f xStar := by
    calc a * (f x - f xStar) + b * (f y - f xStar) =
          a * f x + b * f y - (a + b) * f xStar := by ring
      _ = a * f x + b * f y - f xStar := by rw [hab, one_mul]
  have hsq1 : (f (a • x + b • y) - f xStar) ^ 2 ≤ (a * u + b * v) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hmin (mem_univ _)))
      (heq ▸ sub_le_sub_right hconv_f (f xStar)) 2
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
          (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  linarith [show 0 ≤ a * b * (u - v) ^ 2 by positivity]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Chain rule inclusion: if `xStar` minimizes `f` globally and `g ∈ ∂f(y)`, then
`(f y - f xStar) • g ∈ ∂(polyakSurrogate f xStar)(y)`. -/
theorem smul_mem_subdifferential_polyakSurrogate {f : H → ℝ} {xStar y g : H}
    (hmin : IsMinOn f univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) :
    (f y - f xStar) • g ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (polyakSurrogate f xStar z : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro z
  rw [innerₗ_apply_apply, real_inner_comm, real_inner_smul_left,
    polyakSurrogate_def, polyakSurrogate_def]
  have hsub := apply_add_inner_le_of_mem_subdifferential hg z
  have hsq : 0 ≤ (1 / 2 : ℝ) * ((f z - f xStar) - (f y - f xStar)) ^ 2 := by positivity
  have hprod : 0 ≤ (f y - f xStar) * ((f z - f xStar) - (f y - f xStar) - ⟪g, z - y⟫) :=
    mul_nonneg (sub_nonneg.mpr (hmin (mem_univ y))) (by linarith)
  linarith

/-- At any global minimizer `y` with `f y = f xStar` of a convex function `f`, the subdifferential
of `polyakSurrogate f xStar` at `y` is `{0}`. -/
theorem subdifferential_polyakSurrogate_of_eq {f : H → ℝ} {xStar y : H}
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) (hy : f y = f xStar) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (polyakSurrogate f xStar z : EReal)) y =
      {0} := by
  ext h₀; rw [mem_singleton_iff]; constructor
  · intro hh₀
    have hinner : ∀ z : H, ⟪h₀, z - y⟫ ≤ 0 := fun z ↦ by
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪h₀, z - y⟫ ≤ (1 / 2 : ℝ) * t * (f z - f y) ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        set z_t : H := (1 - t) • y + t • z
        have hsub_φ := apply_add_inner_le_of_mem_subdifferential hh₀ z_t
        rw [polyakSurrogate_def, polyakSurrogate_def, hy, sub_self, zero_pow two_ne_zero,
          mul_zero, zero_add, show z_t - y = t • (z - y) by
            dsimp only [z_t]; rw [sub_smul, one_smul, smul_sub]; abel,
          real_inner_smul_right] at hsub_φ
        have hconv_t := hconv.2 (mem_univ y) (mem_univ z)
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hconv_t
        have hsq_le : (f z_t - f xStar) ^ 2 ≤ (t * (f z - f y)) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr (hmin (mem_univ z_t)))
            (by dsimp only [z_t]; linarith) 2
        have hcomb : t * ⟪h₀, z - y⟫ ≤ t * ((1 / 2 : ℝ) * t * (f z - f y) ^ 2) := by
          linarith [hsub_φ, hsq_le, show (t * (f z - f y)) ^ 2 = t ^ 2 * (f z - f y) ^ 2 by ring]
        exact le_of_mul_le_mul_left hcomb ht.1
      have hcont : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * t * (f z - f y) ^ 2 := by fun_prop
      exact ge_of_tendsto (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds) hev
    have hzero : ⟪h₀, h₀⟫ ≤ 0 := by simpa [add_sub_cancel_left] using hinner (y + h₀)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by rwa [← real_inner_self_eq_norm_sq]) (sq_nonneg ‖h₀‖)))
  · rintro rfl; rw [zero_mem_subdifferential_iff_isMinOn]; intro z _
    rw [polyakSurrogate_def, hy, sub_self, zero_pow two_ne_zero, mul_zero]
    exact polyakSurrogate_nonneg f xStar z

private lemma convexOn_line_of_convexOn {f : H → ℝ} (hconv : ConvexOn ℝ univ f) (y z : H) :
    ConvexOn ℝ univ (fun t : ℝ ↦ f (y + t • (z - y))) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have heq : y + (a • t₁ + b • t₂) • (z - y) =
      a • (y + t₁ • (z - y)) + b • (y + t₂ • (z - y)) := by
    calc y + (a • t₁ + b • t₂) • (z - y) = (a + b) • y +
          (a • t₁ • (z - y) + b • t₂ • (z - y)) := by
            rw [hab, one_smul, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
      _ = a • (y + t₁ • (z - y)) + b • (y + t₂ • (z - y)) := by
            rw [add_smul, smul_add, smul_add]; abel
  dsimp only; rw [heq]; exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Exact chain rule for `polyakSurrogate`: for convex `f` with global minimizer `xStar`,
`h₀ ∈ ∂(polyakSurrogate f xStar)(y)` if and only if `h₀ = (f y - f xStar) • g` for some
`g ∈ ∂f(y)`. -/
theorem mem_subdifferential_polyakSurrogate_iff {f : H → ℝ} {xStar y h₀ : H}
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) :
    h₀ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (polyakSurrogate f xStar z : EReal)) y ↔
      ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y,
        h₀ = (f y - f xStar) • g := by
  constructor
  · intro hh₀
    rcases (sub_nonneg.mpr (hmin (mem_univ y))).eq_or_lt with hy_eq | hy_pos
    · have hy : f y = f xStar := by linarith
      have hh₀_zero : h₀ = 0 := by
        rwa [subdifferential_polyakSurrogate_of_eq hconv hmin hy, mem_singleton_iff] at hh₀
      exact ⟨0, zero_mem_subdifferential_iff_isMinOn.mpr
        (fun z _ ↦ hy.symm ▸ hmin (mem_univ z)), by simp [hh₀_zero]⟩
    · set u : ℝ := f y - f xStar
      refine ⟨u⁻¹ • h₀, ?_, by rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]⟩
      rw [TauCeti.mem_subdifferential_coe_iff]; intro z
      rw [innerₗ_apply_apply, real_inner_comm, real_inner_smul_left]
      have hline : ⟪h₀, z - y⟫ ≤ u * (f z - f y) := by
        let ψ : ℝ → ℝ := fun t ↦ f (y + t • (z - y))
        have hψ_cont : Continuous ψ :=
          continuousOn_univ.mp ((convexOn_line_of_convexOn hconv y z).continuousOn isOpen_univ)
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
            ⟪h₀, z - y⟫ ≤ (1 / 2 : ℝ) * ((ψ t - f xStar) + u) * (f z - f y) := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          have hzt : y + t • (z - y) = (1 - t) • y + t • z := by
            rw [sub_smul, one_smul, smul_sub]; abel
          have hsub_φ := apply_add_inner_le_of_mem_subdifferential hh₀ (y + t • (z - y))
          rw [polyakSurrogate_def, polyakSurrogate_def, add_sub_cancel_left,
            real_inner_smul_right] at hsub_φ
          have hconv_t := hconv.2 (mem_univ y) (mem_univ z)
            (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
          simp only [smul_eq_mul] at hconv_t
          have hft_le : ψ t - f y ≤ t * (f z - f y) := by
            change f (y + t • (z - y)) - f y ≤ t * (f z - f y); rw [hzt]; linarith
          have hsum_nonneg : 0 ≤ (ψ t - f xStar) + u :=
            add_nonneg (sub_nonneg.mpr (hmin (mem_univ _))) hy_pos.le
          have hdiff : (1 / 2 : ℝ) * (ψ t - f xStar) ^ 2 - (1 / 2 : ℝ) * u ^ 2 =
              (1 / 2 : ℝ) * ((ψ t - f xStar) + u) * (ψ t - f y) := by dsimp only [u]; ring
          have hmul_le := mul_le_mul_of_nonneg_left hft_le (by positivity :
            0 ≤ (1 / 2 : ℝ) * ((ψ t - f xStar) + u))
          have hsub_φ' : t * ⟪h₀, z - y⟫ ≤
              (1 / 2 : ℝ) * (ψ t - f xStar) ^ 2 - (1 / 2 : ℝ) * u ^ 2 := by
            dsimp only [ψ, u]; linarith
          exact le_of_mul_le_mul_left (by linarith) ht.1
        have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ((ψ t - f xStar) + u) * (f z - f y))
            (𝓝[>] 0) (𝓝 (u * (f z - f y))) := by
          have hcont : Continuous
              fun t : ℝ ↦ (1 / 2 : ℝ) * ((ψ t - f xStar) + u) * (f z - f y) := by fun_prop
          refine ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq ?_
          congr 1
          rw [show ψ 0 = f y by simp [ψ]]; dsimp only [u]; ring
        exact ge_of_tendsto hlim hev
      have hmul := mul_le_mul_of_nonneg_left hline (inv_nonneg.mpr hy_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul] at hmul; linarith
  · rintro ⟨g, hg, rfl⟩; exact smul_mem_subdifferential_polyakSurrogate hmin hg

end SurrogateSubdifferential

/-! ### Curvature of the Polyak surrogate (Theorem 1 and source refinements) -/

section TheoremOne

/-- Counterexample for the literal nonsmooth statement of surrogate LSUC:
for `f x = |x| + max 0 (x - 1)`, `f` is convex and minimized at `0`, both `1` and `2` belong to
`∂f(1)`, `2` belongs to `∂(polyakSurrogate f 0)(1)`, yet `HasLSUCAt (polyakSurrogate f 0) 0 1 1`
fails. -/
theorem not_hasLSUCAt_polyakSurrogate_nonsmooth :
    let f : ℝ → ℝ := fun x ↦ |x| + max 0 (x - 1)
    ConvexOn ℝ univ f ∧ IsMinOn f univ 0 ∧
      (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) 1 ∧
      (2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) 1 ∧
      (2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (polyakSurrogate f 0 z : EReal)) 1 ∧
      ¬ HasLSUCAt (polyakSurrogate f 0) 0 1 (‖(1 : ℝ)‖ ^ 2) := by
  intro f
  have hconv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [f]
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hmax : max 0 (a * x + b * y - 1) ≤ a * max 0 (x - 1) + b * max 0 (y - 1) := by
      refine max_le (by positivity) ?_
      rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by
        calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
          _ = a * (x - 1) + b * (y - 1) := by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb)
    simp only [smul_eq_mul]; linarith⟩
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change f 0 ≤ f x; dsimp only [f]; norm_num; positivity
  have hf1 : f 1 = 1 := by dsimp only [f]; norm_num
  have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
  have hg1 : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) 1 := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; dsimp only [f] at hf1 ⊢; rw [hf1]
    linarith [le_abs_self z, le_max_left (0 : ℝ) (z - 1)]
  have hg2 : (2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) 1 := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; dsimp only [f] at hf1 ⊢; rw [hf1]
    by_cases hz0 : 0 ≤ z
    · linarith [le_abs_self z, le_max_right (0 : ℝ) (z - 1)]
    · linarith [abs_nonneg z, le_max_left (0 : ℝ) (z - 1)]
  have hφ2 : (2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun z ↦ (polyakSurrogate f 0 z : EReal)) 1 := by
    have hsm := smul_mem_subdifferential_polyakSurrogate hmin hg2
    rwa [hf1, hf0, sub_zero, one_smul] at hsm
  refine ⟨hconv, hmin, hg1, hg2, hφ2, fun hlsuc ↦ ?_⟩
  have hineq := hlsuc.ineq hφ2
  rw [polyakSurrogate_self, polyakSurrogate_def, hf1, hf0, sub_zero, one_pow, mul_one,
    Real.norm_eq_abs, abs_one, one_pow, mul_one, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real] at hineq
  norm_num at hineq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sharp single-subgradient LSUC for `polyakSurrogate f xStar`: if `xStar` minimizes `f` globally
and `0 ≠ g ∈ ∂f(y)`, then `HasLSUCAtSubgrad` holds for `(f y - f xStar) • g` with constant
`‖g‖ ^ 2`. -/
theorem hasLSUCAtSubgrad_polyakSurrogate {f : H → ℝ} {xStar y g : H}
    (hmin : IsMinOn f univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y) (hgne : g ≠ 0) :
    HasLSUCAtSubgrad (polyakSurrogate f xStar) xStar y ((f y - f xStar) • g) (‖g‖ ^ 2) := by
  rw [hasLSUCAtSubgrad_iff]
  have hgpos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgne)
  refine ⟨hgpos, smul_mem_subdifferential_polyakSurrogate hmin hg, ?_⟩
  rw [polyakSurrogate_self, polyakSurrogate_def, zero_sub, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, show (1 / (2 * ‖g‖ ^ 2)) * ((f y - f xStar) ^ 2 *
      ‖g‖ ^ 2) = (1 / 2 : ℝ) * (f y - f xStar) ^ 2 by field_simp [hgpos.ne']]
  have hsub := apply_add_inner_le_of_mem_subdifferential hg xStar
  have hprod : 0 ≤ (f y - f xStar) * (f xStar - f y - ⟪g, xStar - y⟫) :=
    mul_nonneg (sub_nonneg.mpr (hmin (mem_univ y))) (by linarith)
  linarith

/-- If `f` is convex, `xStar` minimizes `f` globally, and `0 ∈ ∂f(y)`, then
`polyakSurrogate f xStar` is `lam`-LSUC at `y` for every `lam > 0`. -/
theorem hasLSUCAt_polyakSurrogate_of_zero_mem {f : H → ℝ} {xStar y : H} {lam : ℝ}
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar)
    (h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y)
    (hlam : 0 < lam) :
    HasLSUCAt (polyakSurrogate f xStar) xStar y lam := by
  have hy : f y = f xStar :=
    le_antisymm ((zero_mem_subdifferential_iff_isMinOn.mp h0) (mem_univ xStar)) (hmin (mem_univ y))
  rw [hasLSUCAt_iff]; refine ⟨hlam, fun h₀ hh₀ ↦ ?_⟩
  rw [subdifferential_polyakSurrogate_of_eq hconv hmin hy, mem_singleton_iff] at hh₀
  subst hh₀; simp [polyakSurrogate_def, hy]

/-- If `f` is convex, `xStar` minimizes `f` globally, and `f` is differentiable at `y` with
`gradient f y ≠ 0`, then `polyakSurrogate f xStar` is `‖gradient f y‖ ^ 2`-LSUC around `y`. -/
theorem hasLSUCAt_polyakSurrogate_of_differentiableAt [CompleteSpace H] {f : H → ℝ}
    {xStar y : H} (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar)
    (hd : DifferentiableAt ℝ f y) (hgrad : gradient f y ≠ 0) :
    HasLSUCAt (polyakSurrogate f xStar) xStar y (‖gradient f y‖ ^ 2) := by
  rw [hasLSUCAt_iff]; refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hgrad), fun h₀ hh₀ ↦ ?_⟩
  rw [mem_subdifferential_polyakSurrogate_iff hconv hmin] at hh₀; obtain ⟨g, hg, rfl⟩ := hh₀
  rw [subdifferential_eq_singleton_of_differentiableAt hconv hd, mem_singleton_iff] at hg; subst hg
  exact (hasLSUCAtSubgrad_iff.mp (hasLSUCAtSubgrad_polyakSurrogate hmin
    (hasGradientAt_mem_subdifferential_of_convexOn hconv hd.hasGradientAt) hgrad)).2.2

/-- If `f` is convex with global minimizer `xStar` and every subgradient `g ∈ ∂f(y)` satisfies
`‖g‖ ^ 2 ≤ M` (`0 < M`), then `polyakSurrogate f xStar` is `M`-LSUC around `y`. -/
theorem hasLSUCAt_polyakSurrogate_of_norm_sq_le {f : H → ℝ} {xStar y : H} {M : ℝ}
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) (hM : 0 < M)
    (hbdd : ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) y, ‖g‖ ^ 2 ≤ M) :
    HasLSUCAt (polyakSurrogate f xStar) xStar y M := by
  rw [hasLSUCAt_iff]; refine ⟨hM, fun h₀ hh₀ ↦ ?_⟩
  rw [mem_subdifferential_polyakSurrogate_iff hconv hmin] at hh₀; obtain ⟨g, hg, rfl⟩ := hh₀
  rcases eq_or_ne g 0 with rfl | hgne
  · have h0φ : (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (polyakSurrogate f xStar z : EReal)) y := by
      simpa only [smul_zero] using smul_mem_subdifferential_polyakSurrogate hmin hg
    simpa only [smul_zero] using (hasLSUCAt_polyakSurrogate_of_zero_mem hconv hmin hg hM).ineq h0φ
  · have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgne)
    have hinv : 1 / (2 * M) ≤ 1 / (2 * ‖g‖ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hbdd g hg])
    exact (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)).trans
      (hasLSUCAtSubgrad_iff.mp (hasLSUCAtSubgrad_polyakSurrogate hmin hg hgne)).2.2

omit [InnerProductSpace ℝ H] in
/-- If `f` has an `s`-sharp minimum at `xStar`, then `polyakSurrogate f xStar` satisfies
`s ^ 2`-quadratic growth around `xStar`. -/
theorem polyakSurrogate_quad_growth_of_hasSharpMin {f : H → ℝ} {xStar : H} {s : ℝ}
    (hs : HasSharpMin f xStar s) (x : H) :
    (s ^ 2 / 2) * ‖x - xStar‖ ^ 2 ≤
      polyakSurrogate f xStar x - polyakSurrogate f xStar xStar := by
  rw [polyakSurrogate_self, sub_zero, polyakSurrogate_def]
  have hsq := pow_le_pow_left₀ (mul_nonneg hs.pos.le (norm_nonneg _)) (hs.le x) 2
  rw [mul_pow] at hsq; linarith

/-- Counterexample for the literal local quadratic growth constant:
`f x = x ^ 2 / 2` satisfies `1`-quadratic growth and `1`-self-boundedness with minimizer `0` and
subgradient `1 ∈ ∂f(1)`, yet `(1 / 2) * (1 * ‖1‖ ^ 2 / (2 * 1)) * ‖1 - 0‖ ^ 2 = 1 / 4` strictly
exceeds `polyakSurrogate f 0 1 = 1 / 8`. -/
theorem not_polyakSurrogate_local_quad_growth_literal :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    ConvexOn ℝ univ f ∧ IsMinOn f univ 0 ∧
      (∀ x : ℝ, (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 ≤ f x - f 0) ∧ IsSelfBounded f 1 ∧
      (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) 1 ∧
      ¬ ((1 / 2 : ℝ) * ((1 : ℝ) * ‖(1 : ℝ)‖ ^ 2 / (2 * 1)) * ‖(1 : ℝ) - 0‖ ^ 2 ≤
        polyakSurrogate f 0 1) := by
  intro f
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := by
    simpa [f, Real.norm_eq_abs, sq_abs] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  have hconv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [f]
    have hdiff : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by
      calc a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
            (a + b) * (a * x ^ 2 + b * y ^ 2) / 2 - (a * x + b * y) ^ 2 / 2 := by
              rw [hab, one_mul]; ring
        _ = a * b * (x - y) ^ 2 / 2 := by ring
    simp only [smul_eq_mul]; linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]⟩
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change f 0 ≤ f x; dsimp only [f]; norm_num; positivity
  have hqg : ∀ x : ℝ, (1 / 2 : ℝ) * ‖x - 0‖ ^ 2 ≤ f x - f 0 := fun x ↦ by
    dsimp only [f]; rw [sub_zero, Real.norm_eq_abs, sq_abs]; norm_num; linarith
  have hself : IsSelfBounded f 1 := isSelfBounded_of_hasLipschitzGrad hsmooth
    ⟨0, fun _ ⟨x, hx⟩ ↦ by subst hx; dsimp only [f]; positivity⟩
  have hg1 : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) 1 := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; dsimp only [f]; nlinarith [sq_nonneg (z - 1)]
  refine ⟨hconv, hmin, hqg, hself, hg1, ?_⟩
  rw [polyakSurrogate_def]; dsimp only [f]; norm_num

/-- Repaired sharp local quadratic growth of `polyakSurrogate f xStar`: if `f` has `μ`-quadratic
growth around global minimizer `xStar` and is `L`-self-bounded (`0 < L`), then for every
`g ∈ ∂f(x)`, `(1 / 2) * (μ * ‖g‖ ^ 2 / (4 * L)) * ‖x - xStar‖ ^ 2 ≤ polyakSurrogate f xStar x`.
(Holds for any `μ : ℝ`, in particular `0 ≤ μ`.) -/
theorem polyakSurrogate_local_quad_growth {f : H → ℝ} {xStar x g : H} {μ L : ℝ}
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ f y - f xStar)
    (hL : 0 < L) (hself : IsSelfBounded f L) (hmin : IsMinOn f univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) :
    (1 / 2 : ℝ) * (μ * ‖g‖ ^ 2 / (4 * L)) * ‖x - xStar‖ ^ 2 ≤ polyakSurrogate f xStar x := by
  rw [polyakSurrogate_def]
  have h1 : ‖g‖ ^ 2 / (2 * L) ≤ f x - f xStar :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [hself.norm_sq_le_of_isMinOn hmin hg])
  have h2 : (1 / 2 : ℝ) * (‖g‖ ^ 2 / (2 * L)) * (f x - f xStar) ≤
      (1 / 2 : ℝ) * (f x - f xStar) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (sub_nonneg.mpr (hmin (mem_univ x)))
    linarith [show (f x - f xStar) ^ 2 = (f x - f xStar) * (f x - f xStar) by ring]
  have h3 := mul_le_mul_of_nonneg_left (hqg x)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (‖g‖ ^ 2 / (2 * L)))
  rw [show (1 / 2 : ℝ) * (μ * ‖g‖ ^ 2 / (4 * L)) * ‖x - xStar‖ ^ 2 =
      (1 / 2 : ℝ) * (‖g‖ ^ 2 / (2 * L)) * ((μ / 2) * ‖x - xStar‖ ^ 2) by
    field_simp [hL.ne']; ring]
  exact h3.trans h2

end TheoremOne

/-! ### One-step LSUC descent and summed guarantees (Lemma 1) -/

section LemmaOne

/-- Counterexample without `- φ(xStar)`: `φ _ = 10` is convex, minimized at `0`,
and `1`-LSUC at `0` with `0 ∈ ∂φ(0)`, yet `1 * φ 0 = 10 > 0 = ‖0 - 0‖ ^ 2 / 2`. -/
theorem not_weighted_sum_le_without_sub_min :
    let φ : ℝ → ℝ := fun _ ↦ 10
    ConvexOn ℝ univ φ ∧ IsMinOn φ univ 0 ∧ HasLSUCAt φ 0 0 1 ∧
      (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (φ z : EReal)) 0 ∧
      (let x₀ : ℝ := 0; let η : ℝ := 1; let x₁ : ℝ := x₀ - η • (0 : ℝ)
       η * (φ x₀ - φ 0) ≤ ‖x₀ - 0‖ ^ 2 / 2 - ‖x₁ - 0‖ ^ 2 / 2 ∧
         ¬ (η * φ x₀ ≤ ‖x₀ - 0‖ ^ 2 / 2)) := by
  intro φ
  have hconv : ConvexOn ℝ univ φ := ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
    dsimp only [φ]; simp only [smul_eq_mul]; nlinarith⟩
  have hmin : IsMinOn φ univ 0 := fun _ _ ↦ le_rfl
  have h0 : (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (φ z : EReal)) 0 :=
    zero_mem_subdifferential_iff_isMinOn.mpr hmin
  have hlsuc : HasLSUCAt φ 0 0 1 := by
    rw [hasLSUCAt_iff]; refine ⟨zero_lt_one, fun g hg ↦ ?_⟩
    rw [TauCeti.mem_subdifferential_coe_iff] at hg
    have hg1 := hg 1; have hgn1 := hg (-1)
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at hg1 hgn1; dsimp only [φ] at hg1 hgn1
    have hg0 : g = 0 := by linarith
    subst hg0; simp [φ]
  refine ⟨hconv, hmin, hlsuc, h0, ?_⟩; norm_num [φ]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Repaired one-step LSUC descent inequality: if `HasLSUCAtSubgrad φ xStar x_t g_t lam_t`,
`η_t = 1 / lam_t`, and `x_next = x_t - η_t • g_t`, then
`η_t * (φ x_t - φ xStar) ≤ ‖x_t - xStar‖ ^ 2 / 2 - ‖x_next - xStar‖ ^ 2 / 2`. -/
theorem one_step_lsuc_descent {φ : H → ℝ} {xStar x_t x_next g_t : H} {lam_t η_t : ℝ}
    (hlsuc : HasLSUCAtSubgrad φ xStar x_t g_t lam_t) (hη : η_t = 1 / lam_t)
    (hnext : x_next = x_t - η_t • g_t) :
    η_t * (φ x_t - φ xStar) ≤ ‖x_t - xStar‖ ^ 2 / 2 - ‖x_next - xStar‖ ^ 2 / 2 := by
  rw [hasLSUCAtSubgrad_iff] at hlsuc; rcases hlsuc with ⟨hlam, _, hineq⟩
  have hηpos : 0 < η_t := hη ▸ one_div_pos.mpr hlam
  have hexp : ‖x_next - xStar‖ ^ 2 =
      ‖x_t - xStar‖ ^ 2 - 2 * η_t * ⟪g_t, x_t - xStar⟫ + η_t ^ 2 * ‖g_t‖ ^ 2 := by
    rw [hnext]; exact TauCeti.norm_sub_smul_sub_sq x_t xStar g_t η_t
  have hineq' : (η_t / 2) * ‖g_t‖ ^ 2 ≤ φ xStar - φ x_t + ⟪g_t, x_t - xStar⟫ := by
    rw [show xStar - x_t = -(x_t - xStar) by abel, inner_neg_right] at hineq
    rw [hη, show 1 / lam_t / 2 = 1 / (2 * lam_t) by ring]; linarith
  have hmul := mul_le_mul_of_nonneg_left hineq' hηpos.le
  have hmul_eq : η_t * ((η_t / 2) * ‖g_t‖ ^ 2) = η_t ^ 2 * ‖g_t‖ ^ 2 / 2 := by ring
  linarith

/-- Telescoping sum of one-step LSUC descent over `T` steps. -/
theorem sum_lsuc_descent_sub_min {φ : H → ℝ} {xStar : H} {x g : ℕ → H} {lam η : ℕ → ℝ} {T : ℕ}
    (hlsuc : ∀ t < T, HasLSUCAtSubgrad φ xStar (x t) (g t) (lam t))
    (hη : ∀ t < T, η t = 1 / lam t) (hnext : ∀ t < T, x (t + 1) = x t - η t • g t) :
    ∑ t ∈ Finset.range T, η t * (φ (x t) - φ xStar) ≤
      ‖x 0 - xStar‖ ^ 2 / 2 - ‖x T - xStar‖ ^ 2 / 2 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ihn := ih (fun t ht ↦ hlsuc t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hη t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hnext t (Nat.lt_succ_of_lt ht))
    have hstep := one_step_lsuc_descent (hlsuc n (Nat.lt_succ_self n))
      (hη n (Nat.lt_succ_self n)) (hnext n (Nat.lt_succ_self n))
    linarith

/-- Weighted-average guarantee under LSUC and convexity (with `- φ xStar` and weighted sum
numerator `∑ η_t • x_t`). -/
theorem lsuc_weighted_avg_sub_min_le {φ : H → ℝ} {xStar : H} {x g : ℕ → H} {lam η : ℕ → ℝ}
    {T : ℕ} (hconv : ConvexOn ℝ univ φ) (hT : 0 < T)
    (hlsuc : ∀ t < T, HasLSUCAtSubgrad φ xStar (x t) (g t) (lam t))
    (hη : ∀ t < T, η t = 1 / lam t) (hnext : ∀ t < T, x (t + 1) = x t - η t • g t) :
    let S : ℝ := ∑ t ∈ Finset.range T, η t
    let xBar : H := S⁻¹ • ∑ t ∈ Finset.range T, η t • x t
    (φ xBar - φ xStar) * S ≤ ∑ t ∈ Finset.range T, η t * (φ (x t) - φ xStar) ∧
      ∑ t ∈ Finset.range T, η t * (φ (x t) - φ xStar) ≤ ‖x 0 - xStar‖ ^ 2 / 2 := by
  intro S xBar
  have hηpos : ∀ t ∈ Finset.range T, 0 < η t := fun t ht ↦ by
    have hlt := Finset.mem_range.mp ht; rw [hη t hlt]
    exact one_div_pos.mpr (hasLSUCAtSubgrad_iff.mp (hlsuc t hlt)).1
  have hSpos : 0 < S := Finset.sum_pos hηpos (Finset.nonempty_range_iff.mpr hT.ne')
  have hw0 : ∀ t ∈ Finset.range T, 0 ≤ η t / S := fun t ht ↦ div_nonneg (hηpos t ht).le hSpos.le
  have hw1 : ∑ t ∈ Finset.range T, η t / S = 1 := by rw [← Finset.sum_div, div_self hSpos.ne']
  have hxBar_eq : xBar = ∑ t ∈ Finset.range T, (η t / S) • x t := by
    dsimp only [xBar]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, inv_mul_eq_div]
  have hjensen := hconv.map_sum_le hw0 hw1 (fun t _ ↦ mem_univ (x t)); rw [← hxBar_eq] at hjensen
  have hmul : φ xBar * S ≤ ∑ t ∈ Finset.range T, η t * φ (x t) := by
    have hsum_eq : (∑ t ∈ Finset.range T, (η t / S) • φ (x t)) * S =
        ∑ t ∈ Finset.range T, η t * φ (x t) := by
      simp only [smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ ↦ by field_simp [hSpos.ne']
    exact (mul_le_mul_of_nonneg_right hjensen hSpos.le).trans_eq hsum_eq
  have hsub_eq : ∑ t ∈ Finset.range T, η t * (φ (x t) - φ xStar) =
      ∑ t ∈ Finset.range T, η t * φ (x t) - φ xStar * S := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  exact ⟨by linarith,
    (sum_lsuc_descent_sub_min hlsuc hη hnext).trans (sub_le_self _ (by positivity))⟩

/-- Best-iterate guarantee under LSUC (requiring neither convexity nor `φ xStar = 0`). -/
theorem exists_lt_lsuc_best_iterate_sub_min_le {φ : H → ℝ} {xStar : H} {x g : ℕ → H}
    {lam η : ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hlsuc : ∀ t < T, HasLSUCAtSubgrad φ xStar (x t) (g t) (lam t))
    (hη : ∀ t < T, η t = 1 / lam t) (hnext : ∀ t < T, x (t + 1) = x t - η t • g t) :
    ∃ tMin < T, (∀ t < T, φ (x tMin) ≤ φ (x t)) ∧
      (φ (x tMin) - φ xStar) * ∑ t ∈ Finset.range T, η t ≤ ‖x 0 - xStar‖ ^ 2 / 2 := by
  obtain ⟨tMin, htMin_mem, htMin⟩ := Finset.exists_min_image (Finset.range T) (fun t ↦ φ (x t))
    (Finset.nonempty_range_iff.mpr hT.ne')
  refine ⟨tMin, Finset.mem_range.mp htMin_mem, fun t ht ↦ htMin t (Finset.mem_range.mpr ht), ?_⟩
  have hsum_le : (φ (x tMin) - φ xStar) * ∑ t ∈ Finset.range T, η t ≤
      ∑ t ∈ Finset.range T, η t * (φ (x t) - φ xStar) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have hlt := Finset.mem_range.mp ht
    have hη_nonneg : 0 ≤ η t :=
      (hη t hlt ▸ one_div_pos.mpr (hasLSUCAtSubgrad_iff.mp (hlsuc t hlt)).1).le
    rw [mul_comm (φ (x tMin) - φ xStar)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (htMin t ht) (φ xStar)) hη_nonneg
  exact hsum_le.trans
    ((sum_lsuc_descent_sub_min hlsuc hη hnext).trans (sub_le_self _ (by positivity)))

/-- Specialization of `lsuc_weighted_avg_sub_min_le` when `φ xStar = 0`. -/
theorem lsuc_weighted_avg_le_of_eq_zero {φ : H → ℝ} {xStar : H} {x g : ℕ → H} {lam η : ℕ → ℝ}
    {T : ℕ} (hconv : ConvexOn ℝ univ φ) (hT : 0 < T) (hzero : φ xStar = 0)
    (hlsuc : ∀ t < T, HasLSUCAtSubgrad φ xStar (x t) (g t) (lam t))
    (hη : ∀ t < T, η t = 1 / lam t) (hnext : ∀ t < T, x (t + 1) = x t - η t • g t) :
    let S : ℝ := ∑ t ∈ Finset.range T, η t
    let xBar : H := S⁻¹ • ∑ t ∈ Finset.range T, η t • x t
    φ xBar * S ≤ ∑ t ∈ Finset.range T, η t * φ (x t) ∧
      ∑ t ∈ Finset.range T, η t * φ (x t) ≤ ‖x 0 - xStar‖ ^ 2 / 2 := by
  simpa [hzero] using lsuc_weighted_avg_sub_min_le hconv hT hlsuc hη hnext

end LemmaOne

/-! ### Equivalence with the Polyak stepsize (Theorem 2) and deterministic rates -/

section TheoremTwoAndRates

private lemma sub_min_le_of_polyakSurrogate_le {H : Type*} {f : H → ℝ} {xStar z : H} {C : ℝ}
    (hmin : IsMinOn f univ xStar) (hC : 0 ≤ C) (hφ : polyakSurrogate f xStar z ≤ C ^ 2 / 2) :
    f z - f xStar ≤ C := by
  rw [polyakSurrogate_def] at hφ
  have hsq : (f z - f xStar) ^ 2 ≤ C ^ 2 := by linarith
  have hnonneg : 0 ≤ f z - f xStar := sub_nonneg.mpr (hmin (mem_univ z))
  by_contra! hlt
  have : C ^ 2 < (f z - f xStar) ^ 2 := by nlinarith
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact equivalence between the unit-relaxation Polyak step and gradient descent on
`polyakSurrogate f xStar` with stepsize `(‖g‖ ^ 2)⁻¹` (and `x` when `g = 0`). -/
theorem polyakStep_eq_surrogate_step {f : H → ℝ} (xStar g x : H) :
    TauCeti.polyakStep 1 (f xStar) f g x = x - (‖g‖ ^ 2)⁻¹ • ((f x - f xStar) • g) := by
  rw [TauCeti.polyakStep_def, TauCeti.polyakStepsize_def, one_mul, div_eq_inv_mul, mul_smul]

/-- Theorem 2 (`main.tex:328-330`): for `xStar` minimizing `f` globally and `0 ≠ g ∈ ∂f(x)`,
`polyakSurrogate f xStar` has `lam = ‖g‖ ^ 2`-LSUC around `x` at the induced subgradient
`g_φ = (f x - f xStar) • g`, and the unit-relaxation Polyak step equals the inverse-LSUC
subgradient step `x - (1 / lam) • g_φ`. -/
theorem polyakStep_surrogate_lsuc_equivalence {f : H → ℝ} {xStar x g : H}
    (hmin : IsMinOn f univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) (hgne : g ≠ 0) :
    let lam : ℝ := ‖g‖ ^ 2
    let g_φ : H := (f x - f xStar) • g
    HasLSUCAtSubgrad (polyakSurrogate f xStar) xStar x g_φ lam ∧
      TauCeti.polyakStep 1 (f xStar) f g x = x - (1 / lam) • g_φ :=
  ⟨hasLSUCAtSubgrad_polyakSurrogate hmin hg hgne, by
    simpa only [one_div] using polyakStep_eq_surrogate_step xStar g x⟩

/-- Iterate-level equivalence between `TauCeti.polyakIter 1 (f xStar)` and subgradient descent on
`polyakSurrogate f xStar`. -/
theorem polyakIter_succ_eq_surrogate_step {f : H → ℝ} (xStar : H) (G : H → H) (x₀ : H) (t : ℕ) :
    TauCeti.polyakIter 1 (f xStar) f G x₀ (t + 1) =
      TauCeti.polyakIter 1 (f xStar) f G x₀ t -
        (‖G (TauCeti.polyakIter 1 (f xStar) f G x₀ t)‖ ^ 2)⁻¹ •
          ((f (TauCeti.polyakIter 1 (f xStar) f G x₀ t) - f xStar) •
            G (TauCeti.polyakIter 1 (f xStar) f G x₀ t)) := by
  rw [TauCeti.polyakIter_succ, polyakStep_eq_surrogate_step]

private lemma polyakIter_surrogate_witness {f : H → ℝ} {xStar : H} (hmin : IsMinOn f univ xStar)
    {subgrad : H → H}
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (x₀ : H) (c : ℝ) (hc : 0 < c) :
    ∃ (lam η : ℕ → ℝ) (g : ℕ → H), (∀ t : ℕ, 0 < lam t) ∧ (∀ t : ℕ, η t = 1 / lam t) ∧
      (∀ t : ℕ, subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) ≠ 0 →
        lam t = ‖subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t)‖ ^ 2) ∧
      (∀ t : ℕ, subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) = 0 →
        lam t = c ∧ polyakSurrogate f xStar (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) = 0) ∧
      (∀ t : ℕ, HasLSUCAtSubgrad (polyakSurrogate f xStar) xStar
        (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) (g t) (lam t)) ∧
      (∀ t : ℕ, TauCeti.polyakIter 1 (f xStar) f subgrad x₀ (t + 1) =
        TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t - η t • g t) := by
  classical
  let x : ℕ → H := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
  let lam : ℕ → ℝ := fun t ↦ if subgrad (x t) = 0 then c else ‖subgrad (x t)‖ ^ 2
  let η : ℕ → ℝ := fun t ↦ 1 / lam t
  let g : ℕ → H := fun t ↦ (f (x t) - f xStar) • subgrad (x t)
  refine ⟨lam, η, g, fun t ↦ ?_, fun _ ↦ rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · dsimp only [lam]; split_ifs with h0
    · exact hc
    · exact sq_pos_of_pos (norm_pos_iff.mpr h0)
  · dsimp only [lam, x]; rw [ite_eq_right ht]
  · dsimp only [lam, x]; rw [ite_eq_left ht]
    have hminy : IsMinOn f univ (x t) := by
      rw [← zero_mem_subdifferential_iff_isMinOn, ← ht]; exact hsub (x t)
    have hfx : f (x t) = f xStar := le_antisymm (hminy (mem_univ xStar)) (hmin (mem_univ (x t)))
    exact ⟨rfl, by rw [polyakSurrogate_def, hfx, sub_self, zero_pow two_ne_zero, mul_zero]⟩
  · by_cases h0 : subgrad (x t) = 0
    · have hminy : IsMinOn f univ (x t) := by
        rw [← zero_mem_subdifferential_iff_isMinOn, ← h0]; exact hsub (x t)
      have hfx : f (x t) = f xStar := le_antisymm (hminy (mem_univ xStar)) (hmin (mem_univ (x t)))
      have hg_zero : g t = 0 := by simp [g, h0]
      have hlsuc : HasLSUCAtSubgrad (polyakSurrogate f xStar) xStar (x t) 0 c := by
        rw [hasLSUCAtSubgrad_iff]; refine ⟨hc, ?_, ?_⟩
        · rw [zero_mem_subdifferential_iff_isMinOn]; intro z _
          rw [polyakSurrogate_def, hfx, sub_self, zero_pow two_ne_zero, mul_zero]
          exact polyakSurrogate_nonneg f xStar z
        · simp [polyakSurrogate_def, hfx]
      simpa only [lam, h0, ↓reduceIte, hg_zero] using hlsuc
    · simpa only [lam, h0, ↓reduceIte, g] using
        hasLSUCAtSubgrad_polyakSurrogate hmin (hsub (x t)) h0
  · rw [polyakIter_succ_eq_surrogate_step]
    by_cases h0 : subgrad (x t) = 0
    · simp [x, g, h0]
    · simp [x, η, lam, g, h0, one_div]

/-- Deterministic convergence rate of the unit-relaxation Polyak method for convex `G`-Lipschitz
objectives (`0 < G`): `O(1/T)` on `polyakSurrogate f xStar` and `O(1/√T)` on `f`. -/
theorem polyak_rate_lipschitz {f : H → ℝ} {xStar x₀ : H} {G : ℝ} {subgrad : H → H} {T : ℕ}
    (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) (hG : 0 < G)
    (hlip : ∀ x y : H, |f x - f y| ≤ G * ‖x - y‖)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hT : 0 < T) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    ∃ η : ℕ → ℝ, (∀ t < T, 1 / G ^ 2 ≤ η t) ∧
      (∀ t < T, subgrad (x t) ≠ 0 → η t = (‖subgrad (x t)‖ ^ 2)⁻¹) ∧
      (let xBar := (∑ t ∈ Finset.range T, η t)⁻¹ • ∑ t ∈ Finset.range T, η t • x t
       polyakSurrogate f xStar xBar ≤ G ^ 2 / (2 * T) * ‖x₀ - xStar‖ ^ 2 ∧
         f xBar - f xStar ≤ G * ‖x₀ - xStar‖ / Real.sqrt T) := by
  intro x
  obtain ⟨lam, η, g, _, hη_def, hlam_nz, hlam_z, hlsuc, hnext⟩ :=
    polyakIter_surrogate_witness hmin hsub x₀ (G ^ 2) (sq_pos_of_pos hG)
  have hη_ge : ∀ t : ℕ, 1 / G ^ 2 ≤ η t := fun t ↦ by
    rw [hη_def t]; by_cases h0 : subgrad (x t) = 0
    · rw [(hlam_z t h0).1]
    · rw [hlam_nz t h0]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr h0))
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_of_lipschitz_of_mem_subdifferential hG.le hlip (hsub (x t))) 2)
  refine ⟨η, fun t _ ↦ hη_ge t, fun t _ ht ↦ by rw [hη_def t, hlam_nz t ht, one_div], ?_⟩
  intro xBar
  have havg := lsuc_weighted_avg_le_of_eq_zero (convexOn_polyakSurrogate hconv hmin) hT
    (polyakSurrogate_self f xStar) (fun t _ ↦ hlsuc t) (fun t _ ↦ hη_def t) (fun t _ ↦ hnext t)
  set S : ℝ := ∑ t ∈ Finset.range T, η t
  have hS_lower : (T : ℝ) / G ^ 2 ≤ S := by
    simpa [S, div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.range T)
      (f := fun _ ↦ 1 / G ^ 2) (g := η) fun t _ ↦ hη_ge t
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS_pos : 0 < S := (div_pos hTpos (sq_pos_of_pos hG)).trans_le hS_lower
  have havg_prod : polyakSurrogate f xStar xBar * S ≤ ‖x₀ - xStar‖ ^ 2 / 2 := by
    have hcomb := havg.1.trans havg.2; rwa [TauCeti.polyakIter_zero] at hcomb
  have hrate_φ : polyakSurrogate f xStar xBar ≤ G ^ 2 / (2 * T) * ‖x₀ - xStar‖ ^ 2 := by
    have h1 : polyakSurrogate f xStar xBar ≤ ‖x₀ - xStar‖ ^ 2 / (2 * S) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [havg_prod])
    have h2 : ‖x₀ - xStar‖ ^ 2 / (2 * S) ≤ ‖x₀ - xStar‖ ^ 2 / (2 * ((T : ℝ) / G ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact h1.trans (h2.trans_eq (by field_simp [hG.ne', hTpos.ne']))
  refine ⟨hrate_φ, sub_min_le_of_polyakSurrogate_le hmin (by positivity) ?_⟩
  rwa [show (G * ‖x₀ - xStar‖ / Real.sqrt T) ^ 2 / 2 = G ^ 2 / (2 * T) * ‖x₀ - xStar‖ ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt hTpos.le]; field_simp [hTpos.ne']]

/-- Best-iterate deterministic convergence rate of the unit-relaxation Polyak method for
`G`-Lipschitz objectives (`0 < G`): `O(1/T)` on `polyakSurrogate f xStar` and `O(1/√T)` on `f`. -/
theorem polyak_rate_lipschitz_best {f : H → ℝ} {xStar x₀ : H} {G : ℝ} {subgrad : H → H} {T : ℕ}
    (hmin : IsMinOn f univ xStar) (hG : 0 < G)
    (hlip : ∀ x y : H, |f x - f y| ≤ G * ‖x - y‖)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hT : 0 < T) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    ∃ tMin < T,
      polyakSurrogate f xStar (x tMin) ≤ G ^ 2 / (2 * T) * ‖x₀ - xStar‖ ^ 2 ∧
        f (x tMin) - f xStar ≤ G * ‖x₀ - xStar‖ / Real.sqrt T := by
  intro x
  obtain ⟨lam, η, g, _, hη_def, hlam_nz, hlam_z, hlsuc, hnext⟩ :=
    polyakIter_surrogate_witness hmin hsub x₀ (G ^ 2) (sq_pos_of_pos hG)
  have hη_ge : ∀ t : ℕ, 1 / G ^ 2 ≤ η t := fun t ↦ by
    rw [hη_def t]; by_cases h0 : subgrad (x t) = 0
    · rw [(hlam_z t h0).1]
    · rw [hlam_nz t h0]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr h0))
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_of_lipschitz_of_mem_subdifferential hG.le hlip (hsub (x t))) 2)
  obtain ⟨tMin, htMin, _, hbest⟩ := exists_lt_lsuc_best_iterate_sub_min_le hT
    (fun t _ ↦ hlsuc t) (fun t _ ↦ hη_def t) (fun t _ ↦ hnext t)
  rw [polyakSurrogate_self, sub_zero, TauCeti.polyakIter_zero] at hbest
  set S : ℝ := ∑ t ∈ Finset.range T, η t
  have hS_lower : (T : ℝ) / G ^ 2 ≤ S := by
    simpa [S, div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.range T)
      (f := fun _ ↦ 1 / G ^ 2) (g := η) fun t _ ↦ hη_ge t
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS_pos : 0 < S := (div_pos hTpos (sq_pos_of_pos hG)).trans_le hS_lower
  have hrate_φ : polyakSurrogate f xStar (x tMin) ≤ G ^ 2 / (2 * T) * ‖x₀ - xStar‖ ^ 2 := by
    have h1 : polyakSurrogate f xStar (x tMin) ≤ ‖x₀ - xStar‖ ^ 2 / (2 * S) :=
      (le_div_iff₀ (by positivity)).mpr (by dsimp only [S]; linarith [hbest])
    have h2 : ‖x₀ - xStar‖ ^ 2 / (2 * S) ≤ ‖x₀ - xStar‖ ^ 2 / (2 * ((T : ℝ) / G ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    exact h1.trans (h2.trans_eq (by field_simp [hG.ne', hTpos.ne']))
  refine ⟨tMin, htMin, hrate_φ, sub_min_le_of_polyakSurrogate_le hmin (by positivity) ?_⟩
  rwa [show (G * ‖x₀ - xStar‖ / Real.sqrt T) ^ 2 / 2 = G ^ 2 / (2 * T) * ‖x₀ - xStar‖ ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt hTpos.le]; field_simp [hTpos.ne']]

private lemma polyak_selfBounded_sum_stepsizes_ge {f : H → ℝ} {xStar x₀ : H} {L : ℝ}
    {subgrad : H → H} {T : ℕ} (hmin : IsMinOn f univ xStar) (hself : IsSelfBounded f L)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hT : 0 < T) (hnz : ∀ t < T, subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) ≠ 0) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    let η : ℕ → ℝ := fun t ↦ (‖subgrad (x t)‖ ^ 2)⁻¹
    0 < ∑ t ∈ Finset.range T, η t ∧
      (T : ℝ) ^ 2 ≤ 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * ∑ t ∈ Finset.range T, η t ∧
      ∑ t ∈ Finset.range T, η t * polyakSurrogate f xStar (x t) ≤ ‖x₀ - xStar‖ ^ 2 / 2 := by
  intro x η
  have hlam_pos : ∀ t < T, 0 < ‖subgrad (x t)‖ ^ 2 := fun t ht ↦
    sq_pos_of_pos (norm_pos_iff.mpr (hnz t ht))
  have hlsuc : ∀ t < T, HasLSUCAtSubgrad (polyakSurrogate f xStar) xStar (x t)
      ((f (x t) - f xStar) • subgrad (x t)) (‖subgrad (x t)‖ ^ 2) := fun t ht ↦
    hasLSUCAtSubgrad_polyakSurrogate hmin (hsub (x t)) (hnz t ht)
  have hsum : ∑ t ∈ Finset.range T, η t * polyakSurrogate f xStar (x t) ≤ ‖x₀ - xStar‖ ^ 2 / 2 := by
    have htel := (sum_lsuc_descent_sub_min hlsuc (fun _ _ ↦ (one_div _).symm)
      (fun t _ ↦ polyakIter_succ_eq_surrogate_step xStar subgrad x₀ t)).trans
      (sub_le_self _ (by positivity))
    simp_rw [polyakSurrogate_self, sub_zero] at htel; dsimp only [x] at htel
    rwa [TauCeti.polyakIter_zero] at htel
  set S : ℝ := ∑ t ∈ Finset.range T, η t
  have hS_pos : 0 < S := Finset.sum_pos (fun t ht ↦
    inv_pos.mpr (hlam_pos t (Finset.mem_range.mp ht))) (Finset.nonempty_range_iff.mpr hT.ne')
  have hsum_sq : ∑ t ∈ Finset.range T, ‖subgrad (x t)‖ ^ 2 ≤ 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    have hle : ∑ t ∈ Finset.range T, ‖subgrad (x t)‖ ^ 2 ≤
        8 * L ^ 2 * ∑ t ∈ Finset.range T, η t * polyakSurrogate f xStar (x t) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have hlt := Finset.mem_range.mp ht
      have h4 : ‖subgrad (x t)‖ ^ 4 ≤ 8 * L ^ 2 * polyakSurrogate f xStar (x t) := by
        have hsq := pow_le_pow_left₀ (sq_nonneg _)
          (hself.norm_sq_le_of_isMinOn hmin (hsub (x t))) 2
        rw [polyakSurrogate_def]
        linarith [show (‖subgrad (x t)‖ ^ 2) ^ 2 = ‖subgrad (x t)‖ ^ 4 by ring]
      have hmul := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr (hlam_pos t hlt).le)
      have hid1 : (‖subgrad (x t)‖ ^ 2)⁻¹ * ‖subgrad (x t)‖ ^ 4 = ‖subgrad (x t)‖ ^ 2 := by
        field_simp [(hlam_pos t hlt).ne']
      have hid2 : (‖subgrad (x t)‖ ^ 2)⁻¹ * (8 * L ^ 2 * polyakSurrogate f xStar (x t)) =
          8 * L ^ 2 * (η t * polyakSurrogate f xStar (x t)) := by dsimp only [η]; ring
      linarith
    linarith [hle.trans (mul_le_mul_of_nonneg_left hsum (by positivity))]
  have hcs : (T : ℝ) ^ 2 ≤ (∑ t ∈ Finset.range T, ‖subgrad (x t)‖ ^ 2) * S := by
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
      (fun t ↦ ‖subgrad (x t)‖) (fun t ↦ (‖subgrad (x t)‖)⁻¹)
    have hlhs : ∑ t ∈ Finset.range T, ‖subgrad (x t)‖ * (‖subgrad (x t)‖)⁻¹ = T := by
      rw [Finset.sum_congr rfl fun t ht ↦ mul_inv_cancel₀
        (norm_ne_zero_iff.mpr (hnz t (Finset.mem_range.mp ht)))]; simp
    have hrhs : ∑ t ∈ Finset.range T, (‖subgrad (x t)‖)⁻¹ ^ 2 = S :=
      Finset.sum_congr rfl fun t _ ↦ by dsimp only [η]; rw [inv_pow]
    rwa [hlhs, hrhs] at hcs_raw
  exact ⟨hS_pos, hcs.trans (mul_le_mul_of_nonneg_right hsum_sq hS_pos.le), hsum⟩

omit [InnerProductSpace ℝ H] in
private lemma polyak_selfBounded_finish {f : H → ℝ} {xStar x₀ z : H} {L : ℝ} {T : ℕ}
    (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hT : 0 < T) {S : ℝ}
    (hS_lower : (T : ℝ) ^ 2 ≤ 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * S)
    (hprod : polyakSurrogate f xStar z * S ≤ ‖x₀ - xStar‖ ^ 2 / 2) :
    polyakSurrogate f xStar z ≤ 2 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 ∧
      polyakSurrogate f xStar z ≤ 4 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 ∧
      f z - f xStar ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrate2 : polyakSurrogate f xStar z ≤ 2 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 := by
    have h2 := mul_le_mul_of_nonneg_left hS_lower (polyakSurrogate_nonneg f xStar z)
    have h3 : polyakSurrogate f xStar z * (4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * S) ≤
        4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * (‖x₀ - xStar‖ ^ 2 / 2) := by
      rw [show polyakSurrogate f xStar z * (4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * S) =
          4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * (polyakSurrogate f xStar z * S) by ring]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have h4 : polyakSurrogate f xStar z * (T : ℝ) ^ 2 ≤ 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 4 := by
      linarith [show 4 * L ^ 2 * ‖x₀ - xStar‖ ^ 2 * (‖x₀ - xStar‖ ^ 2 / 2) =
        2 * L ^ 2 * ‖x₀ - xStar‖ ^ 4 by ring]
    rw [← le_div_iff₀ (sq_pos_of_pos hTpos)] at h4
    linarith [show 2 * L ^ 2 * ‖x₀ - xStar‖ ^ 4 / (T : ℝ) ^ 2 =
      2 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 by ring]
  refine ⟨hrate2, hrate2.trans (by gcongr; norm_num),
    sub_min_le_of_polyakSurrogate_le hmin (by positivity) ?_⟩
  rwa [show (2 * L * ‖x₀ - xStar‖ ^ 2 / T) ^ 2 / 2 =
    2 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 by ring]

/-- Weighted-average deterministic rate of the unit-relaxation Polyak method for convex
`L`-self-bounded objectives (`0 < L`) along iterates with nonvanishing subgradients: `O(1/T^2)` on
`polyakSurrogate f xStar` (both sharp `2 * L ^ 2 / T ^ 2` and `4 * L ^ 2 / T ^ 2`) and `O(1/T)` on
`f`. -/
theorem polyak_rate_selfBounded_weighted {f : H → ℝ} {xStar x₀ : H} {L : ℝ} {subgrad : H → H}
    {T : ℕ} (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar) (hL : 0 < L)
    (hself : IsSelfBounded f L)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hT : 0 < T)
    (hnz : ∀ t < T, subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) ≠ 0) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    let η : ℕ → ℝ := fun t ↦ (‖subgrad (x t)‖ ^ 2)⁻¹
    let xBar := (∑ t ∈ Finset.range T, η t)⁻¹ • ∑ t ∈ Finset.range T, η t • x t
    polyakSurrogate f xStar xBar ≤ 2 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 ∧
      polyakSurrogate f xStar xBar ≤ 4 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 ∧
      f xBar - f xStar ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / T := by
  intro x η xBar
  obtain ⟨_, hS_lower, hsum⟩ := polyak_selfBounded_sum_stepsizes_ge hmin hself hsub hT hnz
  have havg := lsuc_weighted_avg_le_of_eq_zero (convexOn_polyakSurrogate hconv hmin) hT
    (polyakSurrogate_self f xStar)
    (fun t ht ↦ hasLSUCAtSubgrad_polyakSurrogate hmin (hsub (x t)) (hnz t ht))
    (fun _ _ ↦ (one_div _).symm) (fun t _ ↦ polyakIter_succ_eq_surrogate_step xStar subgrad x₀ t)
  exact polyak_selfBounded_finish hmin hL hT hS_lower (havg.1.trans hsum)

/-- Unconditional best-iterate deterministic rate of the unit-relaxation Polyak method for
`L`-self-bounded objectives (`0 < L`), handling any iterate sequence even when a zero subgradient
is encountered before step `T`. -/
theorem polyak_rate_selfBounded_best {f : H → ℝ} {xStar x₀ : H} {L : ℝ} {subgrad : H → H}
    {T : ℕ} (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hself : IsSelfBounded f L)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hT : 0 < T) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    ∃ tMin < T,
      polyakSurrogate f xStar (x tMin) ≤ 2 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 ∧
      polyakSurrogate f xStar (x tMin) ≤ 4 * L ^ 2 / (T : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 4 ∧
      f (x tMin) - f xStar ≤ 2 * L * ‖x₀ - xStar‖ ^ 2 / T := by
  intro x; by_cases hz : ∃ t < T, subgrad (x t) = 0
  · obtain ⟨t, ht, hgt⟩ := hz
    have hminy : IsMinOn f univ (x t) := by
      rw [← zero_mem_subdifferential_iff_isMinOn, ← hgt]; exact hsub (x t)
    have hfx : f (x t) = f xStar := le_antisymm (hminy (mem_univ xStar)) (hmin (mem_univ (x t)))
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · rw [polyakSurrogate_def, hfx, sub_self, zero_pow two_ne_zero, mul_zero]; positivity
    · rw [polyakSurrogate_def, hfx, sub_self, zero_pow two_ne_zero, mul_zero]; positivity
    · rw [hfx, sub_self]; positivity
  · push Not at hz
    obtain ⟨_, hS_lower, _⟩ := polyak_selfBounded_sum_stepsizes_ge hmin hself hsub hT hz
    obtain ⟨tMin, htMin, _, hbest⟩ := exists_lt_lsuc_best_iterate_sub_min_le hT
      (fun t ht ↦ hasLSUCAtSubgrad_polyakSurrogate hmin (hsub (x t)) (hz t ht))
      (fun _ _ ↦ (one_div _).symm) (fun t _ ↦ polyakIter_succ_eq_surrogate_step xStar subgrad x₀ t)
    dsimp only [x] at hbest; rw [polyakSurrogate_self, sub_zero, TauCeti.polyakIter_zero] at hbest
    exact ⟨tMin, htMin, polyak_selfBounded_finish hmin hL hT hS_lower hbest⟩

/-- Linear iterate contraction of the unit-relaxation Polyak method for `s`-sharp, `G`-Lipschitz
objectives (`0 < G`). -/
theorem polyak_rate_sharp_lipschitz {f : H → ℝ} {xStar x₀ : H} {s G : ℝ} {subgrad : H → H}
    (hs : HasSharpMin f xStar s) (hG : 0 < G)
    (hlip : ∀ x y : H, |f x - f y| ≤ G * ‖x - y‖)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (t : ℕ) :
    ‖TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t - xStar‖ ^ 2 ≤
      (1 - s ^ 2 / G ^ 2) ^ t * ‖x₀ - xStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [Subsingleton.elim (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t) xStar,
      Subsingleton.elim x₀ xStar, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  · have hfac_nonneg : 0 ≤ 1 - s ^ 2 / G ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hG)]
      exact pow_le_pow_left₀ hs.pos.le (sharpMin_le_lipschitz hs hlip) 2
    have hone : ∀ x : H, ‖TauCeti.polyakStep 1 (f xStar) f (subgrad x) x - xStar‖ ^ 2 ≤
        (1 - s ^ 2 / G ^ 2) * ‖x - xStar‖ ^ 2 := fun x ↦ by
      by_cases hx : subgrad x = 0
      · have hxeq := hs.eq_of_le
          ((zero_mem_subdifferential_iff_isMinOn.mp (hx ▸ hsub x)) (mem_univ xStar))
        subst hxeq; rw [TauCeti.polyakStep_of_eq 1 (subgrad x) rfl, sub_self, norm_zero,
          zero_pow two_ne_zero, mul_zero]
      · have hstep := one_step_lsuc_descent
          (hasLSUCAtSubgrad_polyakSurrogate hs.isMinOn (hsub x) hx) (one_div _).symm
          (polyakStep_eq_surrogate_step xStar (subgrad x) x)
        have hη_ge : 1 / G ^ 2 ≤ (‖subgrad x‖ ^ 2)⁻¹ := by
          rw [← one_div]; exact one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr hx))
            (pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_of_lipschitz_of_mem_subdifferential hG.le hlip (hsub x)) 2)
        have h1 : (1 / G ^ 2) * ((s ^ 2 / 2) * ‖x - xStar‖ ^ 2) ≤
            (‖subgrad x‖ ^ 2)⁻¹ * (polyakSurrogate f xStar x - polyakSurrogate f xStar xStar) :=
          mul_le_mul hη_ge (polyakSurrogate_quad_growth_of_hasSharpMin hs x)
            (by positivity) (by positivity)
        have halg : (1 / G ^ 2) * ((s ^ 2 / 2) * ‖x - xStar‖ ^ 2) =
            (s ^ 2 / G ^ 2) * (‖x - xStar‖ ^ 2 / 2) := by ring
        linarith [h1.trans hstep]
    induction t with
    | zero => simp
    | succ n ih =>
      rw [TauCeti.polyakIter_succ, pow_succ' _ n, mul_assoc]
      exact (hone _).trans (mul_le_mul_of_nonneg_left ih hfac_nonneg)

/-! ### Asymptotic surrogate and Fejér-monotone last-iterate convergence -/

/-- When subgradients along `TauCeti.polyakIter 1 (f xStar)` are uniformly bounded by `M`,
`∑ t, polyakSurrogate f xStar (x t)` is summable and `polyakSurrogate f xStar (x t) → 0`. -/
theorem tendsto_polyakSurrogate_zero_of_bdd_subgrad {f : H → ℝ} {xStar x₀ : H} {M : ℝ}
    {subgrad : H → H} (hmin : IsMinOn f univ xStar)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hM : ∀ t : ℕ, ‖subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t)‖ ≤ M) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    Summable (fun t : ℕ ↦ polyakSurrogate f xStar (x t)) ∧
      Tendsto (fun t : ℕ ↦ polyakSurrogate f xStar (x t)) atTop (𝓝 0) := by
  intro x; set M₁ : ℝ := max 1 M; have hM₁_pos : 0 < M₁ := lt_max_of_lt_left zero_lt_one
  obtain ⟨lam, η, g, _, hη_def, hlam_nz, hlam_z, hlsuc, hnext⟩ :=
    polyakIter_surrogate_witness hmin hsub x₀ (M₁ ^ 2) (sq_pos_of_pos hM₁_pos)
  have hη_ge : ∀ t : ℕ, 1 / M₁ ^ 2 ≤ η t := fun t ↦ by
    rw [hη_def t]; by_cases h0 : subgrad (x t) = 0
    · rw [(hlam_z t h0).1]
    · rw [hlam_nz t h0]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr h0))
        (pow_le_pow_left₀ (norm_nonneg _) ((hM t).trans (le_max_right 1 M)) 2)
  have hsum_bdd : ∀ N : ℕ, ∑ t ∈ Finset.range N, polyakSurrogate f xStar (x t) ≤
      M₁ ^ 2 * (‖x₀ - xStar‖ ^ 2 / 2) := fun N ↦ by
    have htel := (sum_lsuc_descent_sub_min (T := N) (fun t _ ↦ hlsuc t) (fun t _ ↦ hη_def t)
      (fun t _ ↦ hnext t)).trans (sub_le_self _ (by positivity))
    simp_rw [polyakSurrogate_self, sub_zero] at htel; rw [TauCeti.polyakIter_zero] at htel
    have hlow : (1 / M₁ ^ 2) * ∑ t ∈ Finset.range N, polyakSurrogate f xStar (x t) ≤
        ∑ t ∈ Finset.range N, η t * polyakSurrogate f xStar (x t) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_right (hη_ge t) (polyakSurrogate_nonneg f xStar (x t))
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans htel) (sq_nonneg M₁)
    rwa [show M₁ ^ 2 * ((1 / M₁ ^ 2) * ∑ t ∈ Finset.range N, polyakSurrogate f xStar (x t)) =
      ∑ t ∈ Finset.range N, polyakSurrogate f xStar (x t) by field_simp [hM₁_pos.ne']] at hmul
  have hsummable : Summable (fun t : ℕ ↦ polyakSurrogate f xStar (x t)) :=
    summable_of_sum_range_le (fun t ↦ polyakSurrogate_nonneg f xStar (x t)) hsum_bdd
  exact ⟨hsummable, hsummable.tendsto_atTop_zero⟩

omit [InnerProductSpace ℝ H] in
/-- Last-iterate convergence from Fejér monotonicity and surrogate convergence in proper spaces:
if `x` is Fejér monotone with respect to `C = {y | φ y = φ xStar}` (`C.Nonempty`), `φ` is
continuous, and `φ (x t) → φ xStar`, then `x` converges to some `x' ∈ C`. -/
theorem tendsto_of_isFejerMonotone_of_tendsto_surrogate [ProperSpace H] {φ : H → ℝ} {xStar : H}
    {x : ℕ → H} (hx : Metric.IsFejerMonotone {y : H | φ y = φ xStar} x)
    (hC : {y : H | φ y = φ xStar}.Nonempty) (hcont : Continuous φ)
    (hlim : Tendsto (φ ∘ x) atTop (𝓝 (φ xStar))) :
    ∃ x' ∈ {y : H | φ y = φ xStar}, Tendsto x atTop (𝓝 x') := by
  have hcomp : IsCompact (closure (range x)) := (hx.isBounded_range hC).isCompact_closure
  obtain ⟨x', -, ψ, hψ, hx'_lim⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  have hx'_mem : x' ∈ {y : H | φ y = φ xStar} :=
    tendsto_nhds_unique ((hcont.tendsto x').comp hx'_lim) (hlim.comp hψ.tendsto_atTop)
  obtain ⟨l, -, hl⟩ := hx.exists_tendsto_dist hx'_mem
  have hl_eq : l = 0 := tendsto_nhds_unique (hl.comp hψ.tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp hx'_lim)
  rw [hl_eq] at hl; exact ⟨x', hx'_mem, tendsto_iff_dist_tendsto_zero.mpr hl⟩

/-- Last-iterate convergence of the unit-relaxation Polyak method in a proper inner product space
when `f` is continuous and subgradients along the trajectory are uniformly bounded. -/
theorem tendsto_polyakIter_of_bdd_subgrad [ProperSpace H] {f : H → ℝ} {xStar x₀ : H} {M : ℝ}
    {subgrad : H → H} (hmin : IsMinOn f univ xStar) (hcont : Continuous f)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hM : ∀ t : ℕ, ‖subgrad (TauCeti.polyakIter 1 (f xStar) f subgrad x₀ t)‖ ≤ M) :
    ∃ x' ∈ {y : H | f y = f xStar},
      Tendsto (TauCeti.polyakIter 1 (f xStar) f subgrad x₀) atTop (𝓝 x') := by
  let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀; let φ := polyakSurrogate f xStar
  have hC_eq : {y : H | φ y = φ xStar} = {y : H | f y = f xStar} := by
    ext y; dsimp only [φ]
    rw [mem_ofPred_eq, mem_ofPred_eq, polyakSurrogate_self, polyakSurrogate_def, mul_eq_zero]
    constructor
    · rintro (h0 | hsq)
      · norm_num at h0
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact fun hy ↦ Or.inr (by simp [hy])
  have hx_fejer : Metric.IsFejerMonotone {y : H | φ y = φ xStar} x := by
    rw [Metric.isFejerMonotone_iff]; intro z hz t
    rw [hC_eq, mem_ofPred_eq] at hz; rw [dist_eq_norm, dist_eq_norm]
    exact TauCeti.norm_polyakStep_sub_le zero_le_one (by norm_num) (hsub (x t))
      hz.le (hmin (mem_univ (x t)))
  have hcont_φ : Continuous φ := by
    rw [show φ = fun y ↦ (1 / 2 : ℝ) * (f y - f xStar) ^ 2 by
      ext y; exact polyakSurrogate_def f xStar y]; fun_prop
  have hlim' : Tendsto (φ ∘ x) atTop (𝓝 (φ xStar)) := by
    dsimp only [φ, Function.comp_def]; rw [polyakSurrogate_self]
    exact (tendsto_polyakSurrogate_zero_of_bdd_subgrad hmin hsub hM).2
  obtain ⟨x', hx'_mem, hx'_lim⟩ :=
    tendsto_of_isFejerMonotone_of_tendsto_surrogate hx_fejer ⟨xStar, rfl⟩ hcont_φ hlim'
  rw [hC_eq] at hx'_mem; exact ⟨x', hx'_mem, hx'_lim⟩

/-- Asymptotic surrogate and last-iterate convergence under non-summable LSUC stepsizes
(`main.tex:332` and `remark:fejer`): in a proper inner product space, if `φ` is continuous with
global minimizer `xStar`, `x` evolves by inverse-LSUC subgradient steps with respect to every
minimizer in `C = {y | φ y = φ xStar}`, and `¬ Summable η` (`∑ η_t = +∞`), then
`φ (x t) → φ xStar` and `x` converges to a global minimizer `x' ∈ C`. -/
theorem tendsto_lsuc_of_not_summable_stepsize [ProperSpace H] {φ : H → ℝ} {xStar : H}
    {x g : ℕ → H} {lam η : ℕ → ℝ} (hmin : IsMinOn φ univ xStar) (hcont : Continuous φ)
    (hlsuc : ∀ z ∈ {y : H | φ y = φ xStar}, ∀ t : ℕ, HasLSUCAtSubgrad φ z (x t) (g t) (lam t))
    (hη : ∀ t : ℕ, η t = 1 / lam t) (hnext : ∀ t : ℕ, x (t + 1) = x t - η t • g t)
    (hdiv : ¬ Summable η) :
    Tendsto (φ ∘ x) atTop (𝓝 (φ xStar)) ∧
      ∃ x' ∈ {y : H | φ y = φ xStar}, Tendsto x atTop (𝓝 x') := by
  set C : Set H := {y : H | φ y = φ xStar}
  have hxStar_mem : xStar ∈ C := rfl
  have hη_pos : ∀ t : ℕ, 0 < η t := fun t ↦
    hη t ▸ one_div_pos.mpr (hasLSUCAtSubgrad_iff.mp (hlsuc xStar hxStar_mem t)).1
  have hfejer : Metric.IsFejerMonotone C x := by
    rw [Metric.isFejerMonotone_iff]; intro z hz t
    rw [dist_eq_norm, dist_eq_norm]
    have hstep := one_step_lsuc_descent (hlsuc z hz t) (hη t) (hnext t)
    have hnonneg : 0 ≤ η t * (φ (x t) - φ z) := by
      rw [mem_ofPred_eq] at hz
      exact mul_nonneg (hη_pos t).le (sub_nonneg.mpr (hz ▸ hmin (mem_univ (x t))))
    have hsq : ‖x (t + 1) - z‖ ^ 2 ≤ ‖x t - z‖ ^ 2 := by linarith
    by_contra! hlt
    nlinarith [norm_nonneg (x (t + 1) - z), norm_nonneg (x t - z)]
  have hsum_prod : Summable (fun t : ℕ ↦ η t * (φ (x t) - φ xStar)) := by
    refine summable_of_sum_range_le
      (fun t ↦ mul_nonneg (hη_pos t).le (sub_nonneg.mpr (hmin (mem_univ (x t)))))
      (c := ‖x 0 - xStar‖ ^ 2 / 2) fun N ↦ ?_
    exact (sum_lsuc_descent_sub_min (T := N) (fun t _ ↦ hlsuc xStar hxStar_mem t)
      (fun t _ ↦ hη t) (fun t _ ↦ hnext t)).trans (sub_le_self _ (by positivity))
  have hex_small : ∀ (k N : ℕ), ∃ m : ℕ, N < m ∧ φ (x m) - φ xStar < 1 / ((k : ℝ) + 1) := by
    intro k N; by_contra! hge
    have hc_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hshift : Summable (fun m : ℕ ↦ η (m + (N + 1))) := by
      refine Summable.of_nonneg_of_le (fun m ↦ (hη_pos _).le)
        (f := fun m : ℕ ↦ ((k : ℝ) + 1) *
          (η (m + (N + 1)) * (φ (x (m + (N + 1))) - φ xStar))) (fun m ↦ ?_)
        ((summable_nat_add_iff (N + 1)).mpr hsum_prod |>.mul_left ((k : ℝ) + 1))
      have hm := hge (m + (N + 1)) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hm (mul_nonneg (by positivity : (0 : ℝ) ≤ k + 1)
        (hη_pos (m + (N + 1))).le)
      have hid : ((k : ℝ) + 1) * η (m + (N + 1)) * (1 / ((k : ℝ) + 1)) = η (m + (N + 1)) := by
        field_simp
      linarith
    exact hdiv ((summable_nat_add_iff (N + 1)).mp hshift)
  choose nxt hnxt_gt hnxt_lt using hex_small
  let sub : ℕ → ℕ := fun k ↦ Nat.rec (nxt 0 0) (fun j prev ↦ nxt (j + 1) prev) k
  have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (k + 1) (sub k)
  have hsub_bound : ∀ k : ℕ, φ (x (sub k)) - φ xStar < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => simpa [sub] using hnxt_lt 0 0
    | succ j => simpa [sub] using hnxt_lt (j + 1) (sub j)
  have hsub_lim : Tendsto (fun k : ℕ ↦ φ (x (sub k))) atTop (𝓝 (φ xStar)) := by
    have h0 : Tendsto (fun k : ℕ ↦ φ (x (sub k)) - φ xStar) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun k ↦ sub_nonneg.mpr (hmin (mem_univ (x (sub k))))) (fun k ↦ (hsub_bound k).le)
    simpa using h0.add_const (φ xStar)
  have hcomp : IsCompact (closure (range x)) :=
    (hfejer.isBounded_range ⟨xStar, hxStar_mem⟩).isCompact_closure
  obtain ⟨x', -, ψ, hψ, hx'_lim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ subset_closure (mem_range_self (sub k)))
  have hx'_mem : x' ∈ C :=
    tendsto_nhds_unique ((hcont.tendsto x').comp hx'_lim) (hsub_lim.comp hψ.tendsto_atTop)
  obtain ⟨l, -, hl⟩ := hfejer.exists_tendsto_dist hx'_mem
  have hl_eq : l = 0 := tendsto_nhds_unique (hl.comp (hsub_strict.comp hψ).tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp hx'_lim)
  rw [hl_eq] at hl
  have hx_lim : Tendsto x atTop (𝓝 x') := tendsto_iff_dist_tendsto_zero.mpr hl
  exact ⟨hx'_mem ▸ (hcont.tendsto x').comp hx_lim, x', hx'_mem, hx_lim⟩

/-- Unconditional last-iterate and surrogate convergence of the unit-relaxation Polyak method on
any finite-dimensional real inner product space (`ℝ^d`) for any convex objective attaining its
global minimum, requiring neither an external continuity hypothesis nor an external subgradient
bound (`remark:fejer`, `main.tex:332, 999-1001`). -/
theorem tendsto_polyakIter_of_convexOn [FiniteDimensional ℝ H] {f : H → ℝ} {xStar x₀ : H}
    {subgrad : H → H} (hconv : ConvexOn ℝ univ f) (hmin : IsMinOn f univ xStar)
    (hsub : ∀ x : H, subgrad x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) :
    let x := TauCeti.polyakIter 1 (f xStar) f subgrad x₀
    Tendsto (fun t : ℕ ↦ polyakSurrogate f xStar (x t)) atTop (𝓝 0) ∧
      ∃ x' ∈ {y : H | f y = f xStar}, Tendsto x atTop (𝓝 x') := by
  intro x
  have hcont : Continuous f := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  set R : ℝ := ‖x₀ - xStar‖
  have hx_norm : ∀ t : ℕ, ‖x t - xStar‖ ≤ R := fun t ↦ by
    induction t with
    | zero => simp [x, R]
    | succ k ih =>
      exact (TauCeti.norm_polyakStep_sub_le zero_le_one (by norm_num) (hsub (x k))
        le_rfl (hmin (mem_univ (x k)))).trans ih
  set K : Set H := Metric.closedBall xStar (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall xStar (R + 1)
  have hK_ne : K.Nonempty := ⟨xStar, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨B, hB⟩ := hK_comp.bddAbove_image hcont.continuousOn
  set M : ℝ := max 0 (B - f xStar)
  have hM : ∀ t : ℕ, ‖subgrad (x t)‖ ≤ M := fun t ↦ by
    by_cases hg0 : subgrad (x t) = 0
    · rw [hg0, norm_zero]; exact le_max_left 0 _
    · have hg_pos : 0 < ‖subgrad (x t)‖ := norm_pos_iff.mpr hg0
      set y : H := x t + (‖subgrad (x t)‖)⁻¹ • subgrad (x t)
      have hy_mem : y ∈ K := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖y - xStar‖ = ‖(x t - xStar) + (‖subgrad (x t)‖)⁻¹ • subgrad (x t)‖ := by
              dsimp only [y]; congr 1; abel
          _ ≤ ‖x t - xStar‖ + ‖(‖subgrad (x t)‖)⁻¹ • subgrad (x t)‖ := norm_add_le _ _
          _ = ‖x t - xStar‖ + 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
                inv_mul_cancel₀ hg_pos.ne']
          _ ≤ R + 1 := add_le_add_left (hx_norm t) 1
      have hfy_le : f y ≤ B := hB (mem_image_of_mem f hy_mem)
      have hsub_ineq := apply_add_inner_le_of_mem_subdifferential (hsub (x t)) y
      rw [show y - x t = (‖subgrad (x t)‖)⁻¹ • subgrad (x t) by dsimp only [y]; abel,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        show (‖subgrad (x t)‖)⁻¹ * ‖subgrad (x t)‖ ^ 2 = ‖subgrad (x t)‖ by
          field_simp [hg_pos.ne']] at hsub_ineq
      have hfx_ge : f xStar ≤ f (x t) := hmin (mem_univ (x t))
      exact (by linarith : ‖subgrad (x t)‖ ≤ B - f xStar).trans (le_max_right 0 _)
  exact ⟨(tendsto_polyakSurrogate_zero_of_bdd_subgrad hmin hsub hM).2,
    tendsto_polyakIter_of_bdd_subgrad hmin hcont hsub hM⟩

end TheoremTwoAndRates

end Papers.arxiv_2505_20219

end
