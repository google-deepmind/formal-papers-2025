module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "Homogeneity",
   arXiv:2509.25227 (v2), https://arxiv.org/abs/2509.25227. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25227.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Regularity-Free Single-Variable Homogeneity and Cauchy Reductions

This module formalizes Remark 13 in Section 5 of Martin Himmel, *Homogeneity*
(`arXiv:2509.25227v2`), establishing the regularity-free reductions of single-variable homogeneity
functions `addHom f`, `mulHom f`, `expHom f`, and `logHom f` to constant functions (when depending
only on `x`) and to normalized solutions of the four classical Cauchy functional equations (when
depending only on `t`).

## Main declarations

* `Papers.arxiv_2509_25227.addHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConst_of_addHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConst_of_addHom_indep_t_on_univ_of_subset`,
  `Papers.arxiv_2509_25227.addHom_indep_x_on_univ_cauchy`:
  additive homogeneity depending only on `x` or only on `t`.
* `Papers.arxiv_2509_25227.mulHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConst_of_mulHom_indep_t_on_univ_zero_mem`,
  `Papers.arxiv_2509_25227.isConstOn_Ioi_and_Iio_of_mulHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConstOn_Ioi_and_Iio_of_mulHom_indep_t_on_univ_of_subset`,
  `Papers.arxiv_2509_25227.mulHom_indep_x_on_univ_cauchy`,
  `Papers.arxiv_2509_25227.pexider_mul_indep_x_cauchy`:
  multiplicative homogeneity and Pexider scaling depending only on `x` or only on `t`.
* `Papers.arxiv_2509_25227.expHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConst_of_expHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConst_of_expHom_indep_t_on_univ_of_subset`,
  `Papers.arxiv_2509_25227.expHom_indep_x_on_univ_cauchy`,
  `Papers.arxiv_2509_25227.pexider_exp_indep_x_cauchy`:
  exponential homogeneity and Pexider translation depending only on `x` or only on `t`.
* `Papers.arxiv_2509_25227.logHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConst_of_logHom_indep_t_on_univ_zero_mem`,
  `Papers.arxiv_2509_25227.isConstOn_Ioi_and_Iio_of_logHom_indep_t_on_univ`,
  `Papers.arxiv_2509_25227.isConstOn_Ioi_and_Iio_of_logHom_indep_t_on_univ_of_subset`,
  `Papers.arxiv_2509_25227.logHom_indep_x_on_univ_cauchy`:
  logarithmic homogeneity depending only on `x` or only on `t`.
* `Papers.arxiv_2509_25227.isHomogeneousOn_iff_exists_isMulHomogeneousWith`,
  `Papers.arxiv_2509_25227.isHomogeneousOn_iff_mulHom_eq`,
  `Papers.arxiv_2509_25227.isTranslativeOn_iff_exists_isAddHomogeneousWith`,
  `Papers.arxiv_2509_25227.isTranslativeOn_iff_addHom_eq`,
  `Papers.arxiv_2509_25227.core_homogeneity_and_cauchy_witnesses`:
  bridges between classical and generalized homogeneity/translativity and non-degenerate
  witnesses for the core predicates.

## Source correspondence

* Section 5, Remark 13 (`Homogeneity.tex`, lines 1716–1756):
  regularity-free reductions for all four homogeneity operators (lines 1696–1710 are inside an
  uncompiled `\iffalse ... \fi` block).

## Formalization Notes

None; on lines 1738 and 1750, when `0 ∉ T`, `1 ∈ T`, and `T` is a non-degenerate interval,
`f (t * x) = f x` forces constancy separately on `(0, +∞)` and `(-∞, 0)` since positive scalings
preserve sign and `0`, matching the author's phrasing "can still force constancy".
-/

public section

namespace Papers.arxiv_2509_25227

/-- If `0 ∈ T` and `addHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `g = 0` and `f` is
`T`-periodic (`f (x + t) = f x` for all `x : ℝ` and `t ∈ T`). -/
theorem addHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (h0 : 0 ∈ T) (hg : ∀ x : ℝ, ∀ t ∈ T, addHom f x t = g x) :
    g = 0 ∧ ∀ x : ℝ, ∀ t ∈ T, f (x + t) = f x := by
  have hg0 : g = 0 := by
    ext x
    have h := hg x 0 h0
    simp only [addHom_apply, add_zero, sub_self, Pi.zero_apply] at h ⊢
    exact h.symm
  refine ⟨hg0, fun x t ht ↦ ?_⟩
  have h := hg x t ht
  rw [hg0, Pi.zero_apply, addHom_apply] at h
  linarith

/-- If `T` is a non-degenerate interval containing `0` and `addHom f x t = g x` for all `x : ℝ` and
`t ∈ T`, then `f` is globally constant on `ℝ`. -/
theorem isConst_of_addHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (h0 : 0 ∈ T) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, addHom f x t = g x) :
    ∀ x y : ℝ, f x = f y := by
  have hper := (addHom_indep_t_on_univ h0 hg).2
  exact fun x y ↦ isConstOn_of_add_invariant Set.ordConnected_univ hT hT_nontriv
    (fun z _ t ht ↦ hper z t ht) x trivial y trivial

/-- If `addHom f x t = a t` for all `x : ℝ` and `t ∈ T`, then `a t = f t - f 0` on `T` and the
shifted function `x ↦ f x - f 0` satisfies the additive Cauchy equation on `ℝ × T` (and in
particular `IsAdditiveOn T (fun x ↦ f x - f 0)`). -/
theorem addHom_indep_x_on_univ_cauchy {T : Set ℝ} {f a : ℝ → ℝ}
    (ha : ∀ x : ℝ, ∀ t ∈ T, addHom f x t = a t) :
    (∀ t ∈ T, a t = f t - f 0) ∧
      (∀ x : ℝ, ∀ t ∈ T, f (x + t) - f 0 = (f x - f 0) + (f t - f 0)) ∧
      IsAdditiveOn T (fun x ↦ f x - f 0) := by
  have ha_eq : ∀ t ∈ T, a t = f t - f 0 := by
    intro t ht
    have h := ha 0 t ht
    simp only [addHom_apply, zero_add] at h
    exact h.symm
  have hcauchy : ∀ x : ℝ, ∀ t ∈ T, f (x + t) - f 0 = (f x - f 0) + (f t - f 0) := by
    intro x t ht
    have h := ha x t ht
    rw [addHom_apply, ha_eq t ht] at h
    linarith
  exact ⟨ha_eq, hcauchy,
    (isAdditiveOn_iff T (fun x ↦ f x - f 0)).mpr fun x _ t ht ↦ hcauchy x t ht⟩

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `1 ∈ T` and `mulHom f x t = g x` for all
`x : ℝ` and `t ∈ T`, then `g = 1` and `f (t * x) = f x` for all `x : ℝ` and `t ∈ T`. -/
theorem mulHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h1 : 1 ∈ T) (hg : ∀ x : ℝ, ∀ t ∈ T, mulHom f x t = g x) :
    g = (fun _ ↦ 1) ∧ ∀ x : ℝ, ∀ t ∈ T, f (t * x) = f x := by
  have hg1 : g = fun _ ↦ 1 := by
    ext x
    have h := hg x 1 h1
    rw [mulHom_apply, one_mul, div_self (hf_ne x)] at h
    exact h.symm
  refine ⟨hg1, fun x t ht ↦ ?_⟩
  have h := hg x t ht
  rw [hg1, mulHom_apply, div_eq_one_iff_eq (hf_ne x)] at h
  exact h

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `0 ∈ T`, `1 ∈ T`, and `mulHom f x t = g x` for
all `x : ℝ` and `t ∈ T`, then `f` is globally constant on `ℝ`. -/
theorem isConst_of_mulHom_indep_t_on_univ_zero_mem {T : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    (hg : ∀ x : ℝ, ∀ t ∈ T, mulHom f x t = g x) :
    ∀ x y : ℝ, f x = f y := by
  have hscale := (mulHom_indep_t_on_univ hf_ne h1 hg).2
  intro x y
  have hx0 : f (0 * x) = f x := hscale x 0 h0
  have hy0 : f (0 * y) = f y := hscale y 0 h0
  simp only [zero_mul] at hx0 hy0
  exact hx0.symm.trans hy0

private lemma isConstOn_Ioi_and_Iio_of_scale_invariant {T : Set ℝ} {f : ℝ → ℝ}
    (h1 : 1 ∈ T) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hscale : ∀ x : ℝ, ∀ t ∈ T, f (t * x) = f x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) := by
  by_cases h0 : (0 : ℝ) ∈ T
  · have hall : ∀ x y : ℝ, f x = f y := by
      intro x y
      have hx0 := hscale x 0 h0
      have hy0 := hscale y 0 h0
      simp only [zero_mul] at hx0 hy0
      exact hx0.symm.trans hy0
    exact ⟨fun x _ y _ ↦ hall x y, fun x _ y _ ↦ hall x y⟩
  · have hT_pos : ∀ t ∈ T, 0 < t := by
      intro t ht
      by_contra ht_np
      have ht_le : t ≤ 0 := le_of_not_gt ht_np
      exact h0 (hT.out ht h1 ⟨ht_le, zero_le_one⟩)
    have hpos := isConstOn_of_mul_invariant Set.ordConnected_Ioi hT hT_nontriv
      (fun x hx t ht ↦ mul_pos (hT_pos t ht) hx)
      (Or.inl fun h ↦ lt_irrefl (0 : ℝ) h)
      (fun x _ t ht ↦ hscale x t ht)
    have hneg := isConstOn_of_mul_invariant Set.ordConnected_Iio hT hT_nontriv
      (fun x hx t ht ↦ mul_neg_of_pos_of_neg (hT_pos t ht) hx)
      (Or.inl fun h ↦ lt_irrefl (0 : ℝ) h)
      (fun x _ t ht ↦ hscale x t ht)
    exact ⟨fun x hx y hy ↦ hpos x hx y hy, fun x hx y hy ↦ hneg x hx y hy⟩

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `T` is a non-degenerate interval containing
`1` and `mulHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `f` is constant on `(0, +∞)` and
constant on `(-∞, 0)`. -/
theorem isConstOn_Ioi_and_Iio_of_mulHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h1 : 1 ∈ T) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, mulHom f x t = g x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) :=
  isConstOn_Ioi_and_Iio_of_scale_invariant h1 hT hT_nontriv (mulHom_indep_t_on_univ hf_ne h1 hg).2

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `mulHom f x t = m t` for all `x : ℝ` and
`t ∈ T`, then `m t = f t / f 1` on `T` and the normalized function `x ↦ f x / f 1` satisfies the
multiplicative Cauchy equation on `ℝ × T` (and in particular
`IsMultiplicativeOn T (fun x ↦ f x / f 1)`). -/
theorem mulHom_indep_x_on_univ_cauchy {T : Set ℝ} {f m : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (hm : ∀ x : ℝ, ∀ t ∈ T, mulHom f x t = m t) :
    (∀ t ∈ T, m t = f t / f 1) ∧
      (∀ x : ℝ, ∀ t ∈ T, f (t * x) / f 1 = (f t / f 1) * (f x / f 1)) ∧
      IsMultiplicativeOn T (fun x ↦ f x / f 1) := by
  have hm_eq : ∀ t ∈ T, m t = f t / f 1 := by
    intro t ht
    have h := hm 1 t ht
    rw [mulHom_apply, mul_one] at h
    exact h.symm
  have hcauchy : ∀ x : ℝ, ∀ t ∈ T, f (t * x) / f 1 = (f t / f 1) * (f x / f 1) := by
    intro x t ht
    have h := hm x t ht
    rw [mulHom_apply, hm_eq t ht] at h
    have hfx : f x ≠ 0 := hf_ne x
    calc
      f (t * x) / f 1 = (f (t * x) / f x) * (f x / f 1) := by field_simp [hfx]
      _ = (f t / f 1) * (f x / f 1) := by rw [h]
  refine ⟨hm_eq, hcauchy, ?_⟩
  rw [isMultiplicativeOn_iff]
  intro x hx y _
  exact hcauchy y x hx

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `0 ∈ T` and `expHom f x t = g x` for all
`x : ℝ` and `t ∈ T`, then `g = 1` and `f (x + t) = f x` for all `x : ℝ` and `t ∈ T`. -/
theorem expHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h0 : 0 ∈ T) (hg : ∀ x : ℝ, ∀ t ∈ T, expHom f x t = g x) :
    g = (fun _ ↦ 1) ∧ ∀ x : ℝ, ∀ t ∈ T, f (x + t) = f x := by
  have hg1 : g = fun _ ↦ 1 := by
    ext x
    have h := hg x 0 h0
    rw [expHom_apply, add_zero, div_self (hf_ne x)] at h
    exact h.symm
  refine ⟨hg1, fun x t ht ↦ ?_⟩
  have h := hg x t ht
  rw [hg1, expHom_apply, div_eq_one_iff_eq (hf_ne x)] at h
  exact h

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `T` is a non-degenerate interval containing
`0` and `expHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `f` is globally constant on `ℝ`. -/
theorem isConst_of_expHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h0 : 0 ∈ T) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, expHom f x t = g x) :
    ∀ x y : ℝ, f x = f y := by
  have hper := (expHom_indep_t_on_univ hf_ne h0 hg).2
  exact fun x y ↦ isConstOn_of_add_invariant Set.ordConnected_univ hT hT_nontriv
    (fun z _ t ht ↦ hper z t ht) x trivial y trivial

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `expHom f x t = e t` for all `x : ℝ` and
`t ∈ T`, then `e t = f t / f 0` on `T` and the normalized function `x ↦ f x / f 0` satisfies the
exponential Cauchy equation on `ℝ × T` (and in particular `IsExponentialOn T (fun x ↦ f x / f 0)`).
-/
theorem expHom_indep_x_on_univ_cauchy {T : Set ℝ} {f e : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (he : ∀ x : ℝ, ∀ t ∈ T, expHom f x t = e t) :
    (∀ t ∈ T, e t = f t / f 0) ∧
      (∀ x : ℝ, ∀ t ∈ T, f (x + t) / f 0 = (f x / f 0) * (f t / f 0)) ∧
      IsExponentialOn T (fun x ↦ f x / f 0) := by
  have he_eq : ∀ t ∈ T, e t = f t / f 0 := by
    intro t ht
    have h := he 0 t ht
    rw [expHom_apply, zero_add] at h
    exact h.symm
  have hcauchy : ∀ x : ℝ, ∀ t ∈ T, f (x + t) / f 0 = (f x / f 0) * (f t / f 0) := by
    intro x t ht
    have h := he x t ht
    rw [expHom_apply, he_eq t ht] at h
    have hfx : f x ≠ 0 := hf_ne x
    calc
      f (x + t) / f 0 = (f x / f 0) * (f (x + t) / f x) := by field_simp [hfx]
      _ = (f x / f 0) * (f t / f 0) := by rw [h]
  exact ⟨he_eq, hcauchy,
    (isExponentialOn_iff T (fun x ↦ f x / f 0)).mpr fun x _ t ht ↦ hcauchy x t ht⟩

/-- If `1 ∈ T` and `logHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `g = 0` and
`f (t * x) = f x` for all `x : ℝ` and `t ∈ T`. -/
theorem logHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (h1 : 1 ∈ T) (hg : ∀ x : ℝ, ∀ t ∈ T, logHom f x t = g x) :
    g = 0 ∧ ∀ x : ℝ, ∀ t ∈ T, f (t * x) = f x := by
  have hg0 : g = 0 := by
    ext x
    have h := hg x 1 h1
    simp only [logHom_apply, one_mul, sub_self, Pi.zero_apply] at h ⊢
    exact h.symm
  refine ⟨hg0, fun x t ht ↦ ?_⟩
  have h := hg x t ht
  rw [hg0, Pi.zero_apply, logHom_apply] at h
  linarith

/-- If `0 ∈ T`, `1 ∈ T`, and `logHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `f` is globally
constant on `ℝ`. -/
theorem isConst_of_logHom_indep_t_on_univ_zero_mem {T : Set ℝ} {f g : ℝ → ℝ}
    (h0 : 0 ∈ T) (h1 : 1 ∈ T) (hg : ∀ x : ℝ, ∀ t ∈ T, logHom f x t = g x) :
    ∀ x y : ℝ, f x = f y := by
  have hscale := (logHom_indep_t_on_univ h1 hg).2
  intro x y
  have hx0 := hscale x 0 h0
  have hy0 := hscale y 0 h0
  simp only [zero_mul] at hx0 hy0
  exact hx0.symm.trans hy0

/-- If `T` is a non-degenerate interval containing `1` and `logHom f x t = g x` for all `x : ℝ` and
`t ∈ T`, then `f` is constant on `(0, +∞)` and constant on `(-∞, 0)`. -/
theorem isConstOn_Ioi_and_Iio_of_logHom_indep_t_on_univ {T : Set ℝ} {f g : ℝ → ℝ}
    (h1 : 1 ∈ T) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, logHom f x t = g x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) :=
  isConstOn_Ioi_and_Iio_of_scale_invariant h1 hT hT_nontriv (logHom_indep_t_on_univ h1 hg).2

/-- If `logHom f x t = ℓ t` for all `x : ℝ` and `t ∈ T`, then `ℓ t = f t - f 1` on `T` and the
shifted function `x ↦ f x - f 1` satisfies the logarithmic Cauchy equation on `ℝ × T` (and in
particular `IsLogarithmicOn T (fun x ↦ f x - f 1)`). -/
theorem logHom_indep_x_on_univ_cauchy {T : Set ℝ} {f ℓ : ℝ → ℝ}
    (hℓ : ∀ x : ℝ, ∀ t ∈ T, logHom f x t = ℓ t) :
    (∀ t ∈ T, ℓ t = f t - f 1) ∧
      (∀ x : ℝ, ∀ t ∈ T, f (t * x) - f 1 = (f x - f 1) + (f t - f 1)) ∧
      IsLogarithmicOn T (fun x ↦ f x - f 1) := by
  have hℓ_eq : ∀ t ∈ T, ℓ t = f t - f 1 := by
    intro t ht
    have h := hℓ 1 t ht
    rw [logHom_apply, mul_one] at h
    exact h.symm
  have hcauchy : ∀ x : ℝ, ∀ t ∈ T, f (t * x) - f 1 = (f x - f 1) + (f t - f 1) := by
    intro x t ht
    have h := hℓ x t ht
    rw [logHom_apply, hℓ_eq t ht] at h
    linarith
  refine ⟨hℓ_eq, hcauchy, ?_⟩
  rw [isLogarithmicOn_iff]
  intro x hx y _
  rw [hcauchy y x hx, add_comm]

/-! ### Interval-Containment Generalizations -/

/-- If `0 ∈ T`, `T` contains a non-degenerate interval `J`, and `addHom f x t = g x` for all
`x : ℝ` and `t ∈ T`, then `f` is globally constant on `ℝ`. -/
theorem isConst_of_addHom_indep_t_on_univ_of_subset {T J : Set ℝ} {f g : ℝ → ℝ}
    (h0 : 0 ∈ T) (hJT : J ⊆ T) (hJ : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, addHom f x t = g x) :
    ∀ x y : ℝ, f x = f y := by
  have hper := (addHom_indep_t_on_univ h0 hg).2
  exact fun x y ↦ isConstOn_of_add_invariant Set.ordConnected_univ hJ hJ_nontriv
    (fun z _ t ht ↦ hper z t (hJT ht)) x trivial y trivial

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `0 ∈ T`, `T` contains a non-degenerate
interval `J`, and `expHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `f` is globally constant
on `ℝ`. -/
theorem isConst_of_expHom_indep_t_on_univ_of_subset {T J : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h0 : 0 ∈ T) (hJT : J ⊆ T)
    (hJ : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, expHom f x t = g x) :
    ∀ x y : ℝ, f x = f y := by
  have hper := (expHom_indep_t_on_univ hf_ne h0 hg).2
  exact fun x y ↦ isConstOn_of_add_invariant Set.ordConnected_univ hJ hJ_nontriv
    (fun z _ t ht ↦ hper z t (hJT ht)) x trivial y trivial

private lemma isConstOn_Ioi_and_Iio_of_pos_interval_scale_invariant {J : Set ℝ} {f : ℝ → ℝ}
    (hJ : J.OrdConnected) (hJ_nontriv : J.Nontrivial) (hJ_pos : ∀ t ∈ J, 0 < t)
    (hscale : ∀ x : ℝ, ∀ t ∈ J, f (t * x) = f x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) := by
  have hpos := isConstOn_of_mul_invariant Set.ordConnected_Ioi hJ hJ_nontriv
    (fun x hx t ht ↦ mul_pos (hJ_pos t ht) hx)
    (Or.inl fun h ↦ lt_irrefl (0 : ℝ) h)
    (fun x _ t ht ↦ hscale x t ht)
  have hneg := isConstOn_of_mul_invariant Set.ordConnected_Iio hJ hJ_nontriv
    (fun x hx t ht ↦ mul_neg_of_pos_of_neg (hJ_pos t ht) hx)
    (Or.inl fun h ↦ lt_irrefl (0 : ℝ) h)
    (fun x _ t ht ↦ hscale x t ht)
  exact ⟨fun x hx y hy ↦ hpos x hx y hy, fun x hx y hy ↦ hneg x hx y hy⟩

private lemma isConstOn_Ioi_and_Iio_of_scale_invariant_of_subset {T J : Set ℝ} {f : ℝ → ℝ}
    (hJT : J ⊆ T) (hJ : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (hscale : ∀ x : ℝ, ∀ t ∈ T, f (t * x) = f x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) := by
  by_cases h0 : (0 : ℝ) ∈ J
  · have h0T : (0 : ℝ) ∈ T := hJT h0
    have hall : ∀ x y : ℝ, f x = f y := by
      intro x y
      have hx0 := hscale x 0 h0T
      have hy0 := hscale y 0 h0T
      simp only [zero_mul] at hx0 hy0
      exact hx0.symm.trans hy0
    exact ⟨fun x _ y _ ↦ hall x y, fun x _ y _ ↦ hall x y⟩
  · obtain ⟨t₀, ht₀⟩ := hJ_nontriv.nonempty
    rcases lt_or_gt_of_ne (fun h : t₀ = 0 ↦ h0 (h ▸ ht₀)) with ht₀_neg | ht₀_pos
    · have hJ_neg : ∀ t ∈ J, t < 0 := by
        intro t ht
        by_contra ht_nn
        exact h0 (hJ.out ht₀ ht ⟨ht₀_neg.le, le_of_not_gt ht_nn⟩)
      let J' : Set ℝ := (fun t ↦ t₀ * t) '' J
      have hJ'_ord : J'.OrdConnected := by
        refine ⟨?_⟩
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ w hw
        have hw' : w / t₀ ∈ Set.Icc t₂ t₁ := by
          refine ⟨(le_div_iff_of_neg ht₀_neg).mpr ?_, (div_le_iff_of_neg ht₀_neg).mpr ?_⟩
          · linarith [hw.2, show t₂ * t₀ = t₀ * t₂ by ring]
          · linarith [hw.1, show t₁ * t₀ = t₀ * t₁ by ring]
        exact ⟨w / t₀, hJ.out ht₂ ht₁ hw', mul_div_cancel₀ w ht₀_neg.ne⟩
      have hJ'_nontriv : J'.Nontrivial := by
        obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hJ_nontriv
        exact ⟨t₀ * t₁, ⟨t₁, ht₁, rfl⟩, t₀ * t₂, ⟨t₂, ht₂, rfl⟩,
          fun h ↦ hne (mul_left_cancel₀ ht₀_neg.ne h)⟩
      have hJ'_pos : ∀ s ∈ J', 0 < s := by
        rintro _ ⟨t, ht, rfl⟩
        exact mul_pos_of_neg_of_neg ht₀_neg (hJ_neg t ht)
      have hJ'_scale : ∀ x : ℝ, ∀ s ∈ J', f (s * x) = f x := by
        rintro x _ ⟨t, ht, rfl⟩
        rw [mul_assoc, hscale (t * x) t₀ (hJT ht₀), hscale x t (hJT ht)]
      exact isConstOn_Ioi_and_Iio_of_pos_interval_scale_invariant hJ'_ord hJ'_nontriv
        hJ'_pos hJ'_scale
    · have hJ_pos : ∀ t ∈ J, 0 < t := by
        intro t ht
        by_contra ht_np
        exact h0 (hJ.out ht ht₀ ⟨le_of_not_gt ht_np, ht₀_pos.le⟩)
      exact isConstOn_Ioi_and_Iio_of_pos_interval_scale_invariant hJ hJ_nontriv hJ_pos
        (fun x t ht ↦ hscale x t (hJT ht))

/-- For a nowhere-vanishing function `f : ℝ → ℝ`, if `1 ∈ T`, `T` contains a non-degenerate
interval `J`, and `mulHom f x t = g x` for all `x : ℝ` and `t ∈ T`, then `f` is constant on
`(0, +∞)` and constant on `(-∞, 0)`. -/
theorem isConstOn_Ioi_and_Iio_of_mulHom_indep_t_on_univ_of_subset {T J : Set ℝ} {f g : ℝ → ℝ}
    (hf_ne : ∀ x : ℝ, f x ≠ 0) (h1 : 1 ∈ T) (hJT : J ⊆ T)
    (hJ : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, mulHom f x t = g x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) :=
  isConstOn_Ioi_and_Iio_of_scale_invariant_of_subset hJT hJ hJ_nontriv
    (mulHom_indep_t_on_univ hf_ne h1 hg).2

/-- If `1 ∈ T`, `T` contains a non-degenerate interval `J`, and `logHom f x t = g x` for all
`x : ℝ` and `t ∈ T`, then `f` is constant on `(0, +∞)` and constant on `(-∞, 0)`. -/
theorem isConstOn_Ioi_and_Iio_of_logHom_indep_t_on_univ_of_subset {T J : Set ℝ} {f g : ℝ → ℝ}
    (h1 : 1 ∈ T) (hJT : J ⊆ T) (hJ : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (hg : ∀ x : ℝ, ∀ t ∈ T, logHom f x t = g x) :
    (∀ x > 0, ∀ y > 0, f x = f y) ∧ (∀ x < 0, ∀ y < 0, f x = f y) :=
  isConstOn_Ioi_and_Iio_of_scale_invariant_of_subset hJT hJ hJ_nontriv
    (logHom_indep_t_on_univ h1 hg).2

/-! ### Pexider-Form Multiplicative and Exponential Reductions -/

/-- If `f 1 ≠ 0` and `f (t * x) = m t * f x` for all `x : ℝ` and `t ∈ T`, then `m t = f t / f 1`
on `T`, `f 1 * f (t * x) = f t * f x` on `ℝ × T`, and `x ↦ f x / f 1` is multiplicative on `T`. -/
theorem pexider_mul_indep_x_cauchy {T : Set ℝ} {f m : ℝ → ℝ}
    (hf1 : f 1 ≠ 0) (hm : ∀ x : ℝ, ∀ t ∈ T, f (t * x) = m t * f x) :
    (∀ t ∈ T, m t = f t / f 1) ∧
      (∀ x : ℝ, ∀ t ∈ T, f 1 * f (t * x) = f t * f x) ∧
      IsMultiplicativeOn T (fun x ↦ f x / f 1) := by
  have hm_eq : ∀ t ∈ T, m t = f t / f 1 := by
    intro t ht
    have h := hm 1 t ht
    rw [mul_one] at h
    exact (eq_div_iff hf1).mpr h.symm
  have hcauchy : ∀ x : ℝ, ∀ t ∈ T, f 1 * f (t * x) = f t * f x := by
    intro x t ht
    have h := hm x t ht
    rw [hm_eq t ht] at h
    calc
      f 1 * f (t * x) = f 1 * ((f t / f 1) * f x) := by rw [h]
      _ = (f 1 * (f t / f 1)) * f x := by ring
      _ = f t * f x := by rw [mul_div_cancel₀ _ hf1]
  refine ⟨hm_eq, hcauchy, ?_⟩
  rw [isMultiplicativeOn_iff]
  intro x hx y _
  calc
    f (x * y) / f 1 = (f 1 * f (x * y)) / (f 1 * f 1) := by field_simp [hf1]
    _ = (f x * f y) / (f 1 * f 1) := by rw [hcauchy y x hx]
    _ = (f x / f 1) * (f y / f 1) := by ring

/-- If `f 0 ≠ 0` and `f (x + t) = e t * f x` for all `x : ℝ` and `t ∈ T`, then `e t = f t / f 0`
on `T`, `f 0 * f (x + t) = f x * f t` on `ℝ × T`, and `x ↦ f x / f 0` is exponential on `T`. -/
theorem pexider_exp_indep_x_cauchy {T : Set ℝ} {f e : ℝ → ℝ}
    (hf0 : f 0 ≠ 0) (he : ∀ x : ℝ, ∀ t ∈ T, f (x + t) = e t * f x) :
    (∀ t ∈ T, e t = f t / f 0) ∧
      (∀ x : ℝ, ∀ t ∈ T, f 0 * f (x + t) = f x * f t) ∧
      IsExponentialOn T (fun x ↦ f x / f 0) := by
  have he_eq : ∀ t ∈ T, e t = f t / f 0 := by
    intro t ht
    have h := he 0 t ht
    rw [zero_add] at h
    exact (eq_div_iff hf0).mpr h.symm
  have hcauchy : ∀ x : ℝ, ∀ t ∈ T, f 0 * f (x + t) = f x * f t := by
    intro x t ht
    have h := he x t ht
    rw [he_eq t ht] at h
    calc
      f 0 * f (x + t) = f 0 * ((f t / f 0) * f x) := by rw [h]
      _ = (f 0 * (f t / f 0)) * f x := by ring
      _ = f t * f x := by rw [mul_div_cancel₀ _ hf0]
      _ = f x * f t := by ring
  refine ⟨he_eq, hcauchy, ?_⟩
  rw [isExponentialOn_iff]
  intro x _ y hy
  calc
    f (x + y) / f 0 = (f 0 * f (x + y)) / (f 0 * f 0) := by field_simp [hf0]
    _ = (f x * f y) / (f 0 * f 0) := by rw [hcauchy x y hy]
    _ = (f x / f 0) * (f y / f 0) := by ring

/-! ### Classical-to-Generalized Homogeneity Bridges and Non-Degenerate Witnesses -/

/-- Classical multiplicative homogeneity `IsHomogeneousOn I T f` is equivalent to generalized
multiplicative homogeneity with respect to a function `M x t = m t` independent of `x`. -/
theorem isHomogeneousOn_iff_exists_isMulHomogeneousWith (I T : Set ℝ) (f : ℝ → ℝ) :
    IsHomogeneousOn I T f ↔ ∃ m : ℝ → ℝ, IsMulHomogeneousWith I T f (fun _ t ↦ m t) := by
  simp only [isHomogeneousOn_iff, isMulHomogeneousWith_iff]

/-- For a function `f` nowhere vanishing on `I`, `IsHomogeneousOn I T f` holds if and only if
`mulHom f x t` depends only on `t` on `I × T`. -/
theorem isHomogeneousOn_iff_mulHom_eq {I T : Set ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ I, f x ≠ 0) :
    IsHomogeneousOn I T f ↔ ∃ m : ℝ → ℝ, ∀ x ∈ I, ∀ t ∈ T, mulHom f x t = m t := by
  rw [isHomogeneousOn_iff_exists_isMulHomogeneousWith]
  exact exists_congr fun m ↦
    (isMulHomogeneousWith_iff_eq_mulHom hf).trans
      ⟨fun h x hx t ht ↦ (h x hx t ht).symm, fun h x hx t ht ↦ (h x hx t ht).symm⟩

/-- Classical additive translativity `IsTranslativeOn I T f` is equivalent to generalized
additive homogeneity with respect to a function `A x t = a t` independent of `x`. -/
theorem isTranslativeOn_iff_exists_isAddHomogeneousWith (I T : Set ℝ) (f : ℝ → ℝ) :
    IsTranslativeOn I T f ↔ ∃ a : ℝ → ℝ, IsAddHomogeneousWith I T f (fun _ t ↦ a t) := by
  simp only [isTranslativeOn_iff, isAddHomogeneousWith_iff]

/-- `IsTranslativeOn I T f` holds if and only if `addHom f x t` depends only on `t` on `I × T`. -/
theorem isTranslativeOn_iff_addHom_eq (I T : Set ℝ) (f : ℝ → ℝ) :
    IsTranslativeOn I T f ↔ ∃ a : ℝ → ℝ, ∀ x ∈ I, ∀ t ∈ T, addHom f x t = a t := by
  rw [isTranslativeOn_iff_exists_isAddHomogeneousWith]
  exact exists_congr fun a ↦
    (isAddHomogeneousWith_iff_eq_addHom I T f (fun _ t ↦ a t)).trans
      ⟨fun h x hx t ht ↦ (h x hx t ht).symm, fun h x hx t ht ↦ (h x hx t ht).symm⟩

/-- Non-degenerate concrete witnesses for classical homogeneity, translativity, the four
generalized homogeneity predicates, and the additive, logarithmic, and multiplicative Cauchy
equations on non-degenerate intervals. -/
theorem core_homogeneity_and_cauchy_witnesses :
    (Set.Ioi (0 : ℝ)).OrdConnected ∧ (Set.Ioi (0 : ℝ)).Nontrivial ∧
      (Set.univ : Set ℝ).OrdConnected ∧ (Set.univ : Set ℝ).Nontrivial ∧
      IsHomogeneousOn (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ 2) ∧
      IsTranslativeOn Set.univ Set.univ (fun x ↦ 2 * x) ∧
      IsMulHomogeneousWith (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
        (fun x ↦ x ^ 2) (mulHom (fun x ↦ x ^ 2)) ∧
      IsAddHomogeneousWith Set.univ Set.univ
        (fun x ↦ 2 * x) (addHom (fun x ↦ 2 * x)) ∧
      IsExpHomogeneousWith Set.univ Set.univ Real.exp (expHom Real.exp) ∧
      IsLogHomogeneousWith (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) Real.log (logHom Real.log) ∧
      IsAdditiveOn Set.univ (fun x ↦ 2 * x) ∧
      IsLogarithmicOn (Set.Ioi (0 : ℝ)) Real.log ∧
      IsMultiplicativeOn (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ 2) := by
  refine ⟨Set.ordConnected_Ioi, ⟨1, zero_lt_one, 2, zero_lt_two, ne_of_lt one_lt_two⟩,
    Set.ordConnected_univ, ⟨0, trivial, 1, trivial, zero_ne_one⟩,
    (isHomogeneousOn_iff _ _ _).mpr ⟨fun t ↦ t ^ 2, fun x _ t _ ↦ mul_pow t x 2⟩,
    (isTranslativeOn_iff _ _ _).mpr ⟨fun t ↦ 2 * t, fun x _ t _ ↦ by ring⟩,
    (isMulHomogeneousWith_iff_eq_mulHom (fun x hx ↦ pow_ne_zero 2 (ne_of_gt hx))).mpr
      (fun _ _ _ _ ↦ rfl),
    (isAddHomogeneousWith_iff_eq_addHom Set.univ Set.univ
      (fun x ↦ 2 * x) (addHom (fun x ↦ 2 * x))).mpr (fun _ _ _ _ ↦ rfl),
    (isExpHomogeneousWith_iff_eq_expHom (fun x _ ↦ Real.exp_ne_zero x)).mpr
      (fun _ _ _ _ ↦ rfl),
    (isLogHomogeneousWith_iff_eq_logHom (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
      Real.log (logHom Real.log)).mpr (fun _ _ _ _ ↦ rfl),
    (isAdditiveOn_iff _ _).mpr (fun x _ y _ ↦ by ring),
    (isLogarithmicOn_iff _ _).mpr (fun x hx y hy ↦ Real.log_mul (ne_of_gt hx) (ne_of_gt hy)),
    (isMultiplicativeOn_iff _ _).mpr (fun x _ y _ ↦ mul_pow x y 2)⟩

end Papers.arxiv_2509_25227
