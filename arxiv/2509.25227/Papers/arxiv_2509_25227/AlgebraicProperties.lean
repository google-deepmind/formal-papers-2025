module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "Homogeneity",
   arXiv:2509.25227 (v2), https://arxiv.org/abs/2509.25227. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2509_25227.Defs

/-!
# Algebraic Properties of Homogeneity Functionals

This module formalizes Section 1.4 of Martin Himmel, *Homogeneity* (`arXiv:2509.25227v2`),
analyzing the linearity, multiplicativity, dual multiplicativity, exponential/Möbius behavior, and
generator-inversion identities of the additive, exponential, multiplicative, and logarithmic
homogeneity functionals `addHom`, `expHom`, `mulHom`, and `logHom`.

## Main declarations

* `Papers.arxiv_2509_25227.addHom_add`, `Papers.arxiv_2509_25227.addHom_smul`,
  `Papers.arxiv_2509_25227.exists_addHom_mul_ne`, `Papers.arxiv_2509_25227.addHom_mul_sub_mul`,
  `Papers.arxiv_2509_25227.addHom_mul_eq_dualAddHom_sub`,
  `Papers.arxiv_2509_25227.addHom_dualMul_iff`,
  `Papers.arxiv_2509_25227.addHom_dualMul_iff_of_sub_mem`:
  linearity, non-multiplicativity, remainder identities, and dual multiplicativity of `addHom`.
* `Papers.arxiv_2509_25227.expHom_mul`, `Papers.arxiv_2509_25227.expHom_smul`,
  `Papers.arxiv_2509_25227.exists_expHom_add_ne`, `Papers.arxiv_2509_25227.expHom_add_sub`,
  `Papers.arxiv_2509_25227.expHom_add_ne_add`,
  `Papers.arxiv_2509_25227.expHom_cleared_add_iff`:
  multiplicativity, scale invariance, additivity deviation, and cleared-denominator additivity
  characterization of `expHom`.
* `Papers.arxiv_2509_25227.mulHom_add_ne_add`,
  `Papers.arxiv_2509_25227.mulHom_cleared_ratio`,
  `Papers.arxiv_2509_25227.mulHom_cleared_add_iff`,
  `Papers.arxiv_2509_25227.mulHom_cleared_add_counterexample`,
  `Papers.arxiv_2509_25227.mulHom_smul`,
  `Papers.arxiv_2509_25227.mulHom_smul_eq_mul_iff`,
  `Papers.arxiv_2509_25227.eq_one_of_rpow_mul_mulHom_eq`,
  `Papers.arxiv_2509_25227.mulHom_smul_eq_rpow_mul_iff`,
  `Papers.arxiv_2509_25227.mulHom_mul_ne_add`,
  `Papers.arxiv_2509_25227.mulHom_add_eq_mul_of_mobius`,
  `Papers.arxiv_2509_25227.mulHom_add_eq_mul_iff`,
  `Papers.arxiv_2509_25227.mulHom_add_eq_mul_counterexample`:
  additivity, zero-order homogeneity, non-logarithmicity, Möbius exponentiality, and sign-splitting
  counterexamples for `mulHom`.
* `Papers.arxiv_2509_25227.logHom_add`, `Papers.arxiv_2509_25227.logHom_smul`,
  `Papers.arxiv_2509_25227.logHom_mul_eq_dualLogHom_sub`,
  `Papers.arxiv_2509_25227.logHom_dualMul_iff`,
  `Papers.arxiv_2509_25227.logHom_dualMul_counterexample`:
  linearity, dual-multiplicative remainder identity, scale-invariance characterization, and
  sign-splitting counterexample for `logHom`.
* `Papers.arxiv_2509_25227.expHom_inv`, `Papers.arxiv_2509_25227.mulHom_inv`,
  `Papers.arxiv_2509_25227.addHom_neg`, `Papers.arxiv_2509_25227.logHom_neg`:
  multiplicative and additive generator inversion formulas.

## Source correspondence

* Section 1.4.1, Remarks 6–7 (`Homogeneity.tex`, lines 351–447):
  linearity and dual multiplicativity of `addHom`.
* Section 1.4.2, Remarks 8–9 (`Homogeneity.tex`, lines 449–494): multiplicativity, additivity
  deviation formula, and additivity characterization of `expHom`.
* Section 1.4.3, Remark 10 (`Homogeneity.tex`, lines 496–671): additivity, zero-order homogeneity,
  non-logarithmicity, and Möbius exponentiality of `mulHom`.
* Section 1.4.4, Remark 11 (`Homogeneity.tex`, lines 677–733): linearity and dual multiplicativity
  of `logHom`.
* Section 1.4.5 (`Homogeneity.tex`, lines 735–758): multiplicative and additive inversion of
  generators.
-/

public section

namespace Papers.arxiv_2509_25227

/-! ### Internal Algebraic Helpers for Cleared-Denominator Additivity -/

private lemma cleared_add_iff_sq_sum_eq_zero {A B u v : ℝ} :
    (A + B) * u * v = (A * v + B * u) * (u + v) ↔ A * v ^ 2 + B * u ^ 2 = 0 := by
  have hid : (A + B) * u * v - (A * v + B * u) * (u + v) = -(A * v ^ 2 + B * u ^ 2) := by ring
  constructor <;> intro h <;> linarith

private lemma zero_iff_of_sq_sum_eq_zero {A B u v : ℝ} (hv : v ≠ 0) (hB : B ≠ 0)
    (h : A * v ^ 2 + B * u ^ 2 = 0) : A = 0 ↔ u = 0 := by
  constructor
  · intro hA
    rw [hA, zero_mul, zero_add] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hB)
  · intro hu
    have h' : A * v ^ 2 = 0 := by rw [hu] at h; linarith
    exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero 2 hv)

private lemma eq_zero_or_eq_neg_of_self_sq_sum {u v : ℝ} (hv : v ≠ 0)
    (h : u * v ^ 2 + v * u ^ 2 = 0) : u = 0 ∨ u = -v := by
  have hfac : v * (u * (u + v)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hv) with hu | huv
  · exact Or.inl hu
  · exact Or.inr (eq_neg_of_add_eq_zero_left huv)

/-! ### Section 1.4.1: Additive Homogeneity -/

/-- The additive homogeneity functional is additive in its generator:
`addHom (f + g) x t = addHom f x t + addHom g x t`. -/
theorem addHom_add (f g : ℝ → ℝ) (x t : ℝ) :
    addHom (f + g) x t = addHom f x t + addHom g x t := by
  simp only [addHom_apply, Pi.add_apply]
  ring

/-- The additive homogeneity functional is homogeneous of degree `1` in its generator:
`addHom (c • f) x t = c * addHom f x t`. -/
theorem addHom_smul (c : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    addHom (c • f) x t = c * addHom f x t := by
  simp only [addHom_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The additive homogeneity functional is not multiplicative in general: there exist generators
`f, g : ℝ → ℝ` and points `x, t : ℝ` with `addHom (f * g) x t ≠ addHom f x t * addHom g x t`. -/
theorem exists_addHom_mul_ne :
    ∃ (f g : ℝ → ℝ) (x t : ℝ), addHom (f * g) x t ≠ addHom f x t * addHom g x t := by
  refine ⟨id, id, 1, 1, ?_⟩
  simp only [addHom_apply, Pi.mul_apply, id_eq]
  norm_num

/-- Deviation of `addHom` from multiplicativity:
`addHom (f * g) x t - addHom f x t * addHom g x t = f x * addHom g x t + g x * addHom f x t`. -/
theorem addHom_mul_sub_mul (f g : ℝ → ℝ) (x t : ℝ) :
    addHom (f * g) x t - addHom f x t * addHom g x t =
      f x * addHom g x t + g x * addHom f x t := by
  simp only [addHom_apply, Pi.mul_apply]
  ring

/-- Decomposition of `addHom (f * g) x t` into the dual-multiplicative product
`addHom f x t * dualAddHom g x t` minus the cross-term `f (x + t) * g x - f x * g (x + t)`. -/
theorem addHom_mul_eq_dualAddHom_sub (f g : ℝ → ℝ) (x t : ℝ) :
    addHom (f * g) x t =
      addHom f x t * dualAddHom g x t - (f (x + t) * g x - f x * g (x + t)) := by
  simp only [addHom_apply, dualAddHom_apply, Pi.mul_apply]
  ring

/-- On an interval `I` closed under shifts by a non-degenerate interval `T`, if `g` is non-vanishing
on `I`, then `addHom (f * g) x t = addHom f x t * dualAddHom g x t` for all `x ∈ I` and `t ∈ T` if
and only if `f` is a constant multiple of `g` on `I`. -/
theorem addHom_dualMul_iff {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hIT : ∀ x ∈ I, ∀ t ∈ T, x + t ∈ I) (hg : ∀ x ∈ I, g x ≠ 0) :
    (∀ x ∈ I, ∀ t ∈ T, addHom (f * g) x t = addHom f x t * dualAddHom g x t) ↔
      ∃ c : ℝ, ∀ x ∈ I, f x = c * g x := by
  constructor
  · intro h
    rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · have hconst := isConstOn_of_add_invariant hI hT hT_nontriv (h := fun z ↦ f z / g z)
        (fun x hx t ht ↦ by
          have hxt := h x hx t ht
          rw [addHom_mul_eq_dualAddHom_sub] at hxt
          have hrem : f (x + t) * g x = f x * g (x + t) := by linarith
          exact (div_eq_div_iff (hg (x + t) (hIT x hx t ht)) (hg x hx)).mpr hrem)
      refine ⟨f x₀ / g x₀, fun x hx ↦ ?_⟩
      exact (div_eq_iff (hg x hx)).mp (hconst x hx x₀ hx₀)
  · rintro ⟨c, hc⟩ x hx t ht
    rw [addHom_mul_eq_dualAddHom_sub, hc x hx, hc (x + t) (hIT x hx t ht)]
    ring

/-- Difference-set characterization of dual multiplicativity for `addHom`: if `I + T ⊆ I` and
`y - x ∈ T` for all `x, y ∈ I` (with no non-vanishing assumption on `g`), then
`addHom (f * g) x t = addHom f x t * dualAddHom g x t` holds on `I × T` if and only if `f` is a
scalar multiple of `g` on `I` or `g` vanishes identically on `I`. -/
theorem addHom_dualMul_iff_of_sub_mem {I T : Set ℝ} {f g : ℝ → ℝ}
    (hIT : ∀ x ∈ I, ∀ t ∈ T, x + t ∈ I) (hsub : ∀ x ∈ I, ∀ y ∈ I, y - x ∈ T) :
    (∀ x ∈ I, ∀ t ∈ T, addHom (f * g) x t = addHom f x t * dualAddHom g x t) ↔
      (∃ c : ℝ, ∀ x ∈ I, f x = c * g x) ∨ (∀ x ∈ I, g x = 0) := by
  constructor
  · intro h
    by_cases hg0 : ∀ x ∈ I, g x = 0
    · exact Or.inr hg0
    · push Not at hg0
      obtain ⟨x₀, hx₀, hgx₀⟩ := hg0
      refine Or.inl ⟨f x₀ / g x₀, fun y hy ↦ ?_⟩
      have hxt := h x₀ hx₀ (y - x₀) (hsub x₀ hx₀ y hy)
      rw [addHom_mul_eq_dualAddHom_sub, add_sub_cancel] at hxt
      have hrem : f y * g x₀ = f x₀ * g y := by linarith
      calc
        f y = f y * g x₀ / g x₀ := (mul_div_cancel_right₀ (f y) hgx₀).symm
        _ = f x₀ * g y / g x₀ := by rw [hrem]
        _ = f x₀ / g x₀ * g y := by ring
  · rintro (⟨c, hc⟩ | hg0) x hx t ht
    · rw [addHom_mul_eq_dualAddHom_sub, hc x hx, hc (x + t) (hIT x hx t ht)]
      ring
    · rw [addHom_mul_eq_dualAddHom_sub, hg0 x hx, hg0 (x + t) (hIT x hx t ht)]
      ring

/-! ### Section 1.4.2: Exponential Homogeneity -/

/-- The exponential homogeneity functional is multiplicative in its generator:
`expHom (f * g) x t = expHom f x t * expHom g x t`. -/
theorem expHom_mul (f g : ℝ → ℝ) (x t : ℝ) :
    expHom (f * g) x t = expHom f x t * expHom g x t := by
  simp only [expHom_apply, Pi.mul_apply, div_mul_div_comm]

/-- For any nonzero scalar `c`, the exponential homogeneity functional is invariant under scaling
the generator by `c`: `expHom (c • f) x t = expHom f x t`. -/
theorem expHom_smul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (x t : ℝ) :
    expHom (c • f) x t = expHom f x t := by
  simp only [expHom_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- The exponential homogeneity functional is not additive in general, even when `f x`, `g x`, and
`(f + g) x` are all nonzero. -/
theorem exists_expHom_add_ne :
    ∃ (f g : ℝ → ℝ) (x t : ℝ),
      f x ≠ 0 ∧ g x ≠ 0 ∧ (f + g) x ≠ 0 ∧
        expHom (f + g) x t ≠ expHom f x t + expHom g x t := by
  refine ⟨id, id, 1, 1, ?_⟩
  simp only [expHom_apply, Pi.add_apply, id_eq]
  norm_num

/-- Deviation of `expHom` from additivity at a point `x` where `f x ≠ 0`, `g x ≠ 0`, and
`f x + g x ≠ 0`. -/
theorem expHom_add_sub {f g : ℝ → ℝ} {x : ℝ}
    (hfx : f x ≠ 0) (hgx : g x ≠ 0) (hfgx : f x + g x ≠ 0) (t : ℝ) :
    expHom (f + g) x t - expHom f x t - expHom g x t =
      -(f (x + t) * g x) / ((f x + g x) * f x) -
        (g (x + t) * f x) / ((f x + g x) * g x) := by
  rw [expHom_apply, expHom_apply, expHom_apply, Pi.add_apply, Pi.add_apply]
  field_simp [hfx, hgx, hfgx]
  ring

/-- When `0 ∈ T` and there exists `x ∈ I` at which `f x`, `g x`, and `f x + g x` are all nonzero,
`expHom` cannot be additive on `I × T`. -/
theorem expHom_add_ne_add {I T : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (h0T : 0 ∈ T) (hfx : f x ≠ 0) (hgx : g x ≠ 0) (hfgx : f x + g x ≠ 0) :
    ¬ ∀ y ∈ I, ∀ t ∈ T, expHom (f + g) y t = expHom f y t + expHom g y t := by
  intro h
  have hx0 := h x hx 0 h0T
  simp only [expHom_apply, Pi.add_apply, add_zero, div_self hfgx, div_self hfx, div_self hgx] at hx0
  norm_num at hx0

/-- Cleared-denominator characterization of additivity for `expHom`: on an interval `I` closed under
shifts by a non-degenerate interval `T` containing `0`, if `g` is non-vanishing on `I`, then the
cleared additivity equation holds on `I × T` if and only if `f = 0` on `I` or `f = -g` on `I`. -/
theorem expHom_cleared_add_iff {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (h0T : 0 ∈ T) (hIT : ∀ x ∈ I, ∀ t ∈ T, x + t ∈ I) (hg : ∀ x ∈ I, g x ≠ 0) :
    (∀ x ∈ I, ∀ t ∈ T,
      (f (x + t) + g (x + t)) * f x * g x =
        (f (x + t) * g x + g (x + t) * f x) * (f x + g x)) ↔
      (∀ x ∈ I, f x = 0) ∨ (∀ x ∈ I, f x = -g x) := by
  constructor
  · intro h
    classical
    have hsq : ∀ x ∈ I, ∀ t ∈ T, f (x + t) * g x ^ 2 + g (x + t) * f x ^ 2 = 0 :=
      fun x hx t ht ↦ cleared_add_iff_sq_sum_eq_zero.mp (h x hx t ht)
    have hpt : ∀ x ∈ I, f x = 0 ∨ f x = -g x := by
      intro x hx
      have hx0 := hsq x hx 0 h0T
      rw [add_zero] at hx0
      exact eq_zero_or_eq_neg_of_self_sq_sum (hg x hx) hx0
    let ind : ℝ → ℝ := fun z ↦ if f z = 0 then 1 else 0
    have hind_const := isConstOn_of_add_invariant hI hT hT_nontriv (h := ind)
      (fun x hx t ht ↦ by
        have hiff := zero_iff_of_sq_sum_eq_zero (hg x hx) (hg (x + t) (hIT x hx t ht))
          (hsq x hx t ht)
        simp only [ind, hiff])
    by_cases hf0 : ∀ x ∈ I, f x = 0
    · exact Or.inl hf0
    · push Not at hf0
      obtain ⟨x₀, hx₀, hfx₀⟩ := hf0
      refine Or.inr (fun x hx ↦ (hpt x hx).resolve_left fun hfx ↦ ?_)
      have heq := hind_const x hx x₀ hx₀
      simp only [ind, hfx, hfx₀, ↓reduceIte] at heq
      norm_num at heq
  · rintro (hf0 | hfg) x hx t ht
    · rw [hf0 x hx, hf0 (x + t) (hIT x hx t ht)]; ring
    · rw [hfg x hx, hfg (x + t) (hIT x hx t ht)]; ring

/-! ### Section 1.4.3: Multiplicative Homogeneity -/

/-- When `1 ∈ T` and there exists `x ∈ I` at which `f x`, `g x`, and `f x + g x` are all nonzero,
`mulHom` cannot be additive on `I × T`. -/
theorem mulHom_add_ne_add {I T : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (h1T : 1 ∈ T) (hfx : f x ≠ 0) (hgx : g x ≠ 0) (hfgx : f x + g x ≠ 0) :
    ¬ ∀ y ∈ I, ∀ t ∈ T, mulHom (f + g) y t = mulHom f y t + mulHom g y t := by
  intro h
  have hx1 := h x hx 1 h1T
  simp only [mulHom_apply, Pi.add_apply, one_mul, div_self hfgx, div_self hfx, div_self hgx] at hx1
  norm_num at hx1

/-- Ratio step for cleared-denominator additivity of `mulHom`: if `g x ≠ 0`, `g (t * x) ≠ 0`, and
`(f (t * x) + g (t * x)) * f x * g x = (f (t * x) * g x + g (t * x) * f x) * (f x + g x)`, then
`f (t * x) / g (t * x) = -(f x / g x) ^ 2`. -/
theorem mulHom_cleared_ratio {f g : ℝ → ℝ} {x t : ℝ}
    (hgx : g x ≠ 0) (hgtx : g (t * x) ≠ 0)
    (h : (f (t * x) + g (t * x)) * f x * g x =
      (f (t * x) * g x + g (t * x) * f x) * (f x + g x)) :
    f (t * x) / g (t * x) = -(f x / g x) ^ 2 := by
  have hsq := cleared_add_iff_sq_sum_eq_zero.mp h
  rw [div_pow, ← neg_div, div_eq_div_iff hgtx (pow_ne_zero 2 hgx)]
  linarith

/-- Cleared-denominator characterization of additivity for `mulHom`: on an interval `I` closed under
scaling by a non-degenerate interval `T` containing `1` with `0 ∉ I ∨ 0 ∈ T`, if `g` is
non-vanishing on `I`, then the cleared additivity equation holds on `I × T` if and only if `f = 0`
on `I` or `f = -g` on `I`. -/
theorem mulHom_cleared_add_iff {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (h1T : 1 ∈ T) (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T)
    (hg : ∀ x ∈ I, g x ≠ 0) :
    (∀ x ∈ I, ∀ t ∈ T,
      (f (t * x) + g (t * x)) * f x * g x =
        (f (t * x) * g x + g (t * x) * f x) * (f x + g x)) ↔
      (∀ x ∈ I, f x = 0) ∨ (∀ x ∈ I, f x = -g x) := by
  constructor
  · intro h
    classical
    have hsq : ∀ x ∈ I, ∀ t ∈ T, f (t * x) * g x ^ 2 + g (t * x) * f x ^ 2 = 0 :=
      fun x hx t ht ↦ cleared_add_iff_sq_sum_eq_zero.mp (h x hx t ht)
    have hpt : ∀ x ∈ I, f x = 0 ∨ f x = -g x := by
      intro x hx
      have hx1 := hsq x hx 1 h1T
      rw [one_mul] at hx1
      exact eq_zero_or_eq_neg_of_self_sq_sum (hg x hx) hx1
    let ind : ℝ → ℝ := fun z ↦ if f z = 0 then 1 else 0
    have hind_const := isConstOn_of_mul_invariant hI hT hT_nontriv hTI h0 (h := ind)
      (fun x hx t ht ↦ by
        have hiff := zero_iff_of_sq_sum_eq_zero (hg x hx) (hg (t * x) (hTI x hx t ht))
          (hsq x hx t ht)
        simp only [ind, hiff])
    by_cases hf0 : ∀ x ∈ I, f x = 0
    · exact Or.inl hf0
    · push Not at hf0
      obtain ⟨x₀, hx₀, hfx₀⟩ := hf0
      refine Or.inr (fun x hx ↦ (hpt x hx).resolve_left fun hfx ↦ ?_)
      have heq := hind_const x hx x₀ hx₀
      simp only [ind, hfx, hfx₀, ↓reduceIte] at heq
      norm_num at heq
  · rintro (hf0 | hfg) x hx t ht
    · rw [hf0 x hx, hf0 (t * x) (hTI x hx t ht)]; ring
    · rw [hfg x hx, hfg (t * x) (hTI x hx t ht)]; ring

/-- Counterexample showing sharpness of `0 ∉ I ∨ 0 ∈ T` in `mulHom_cleared_add_iff`: on
`I = (-1, 1)` and `T = (0, 1]` (containing `1` and closed under multiplication) with `g = 1` and
`f = 0` on `(0, +∞)` and `-1` on `(-∞, 0]`, the cleared additivity equation holds on `I × T`, yet
neither `f = 0` on `I` nor `f = -g` on `I` holds. -/
theorem mulHom_cleared_add_counterexample :
    let I : Set ℝ := Set.Ioo (-1) 1
    let T : Set ℝ := Set.Ioc 0 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ if 0 < x then 0 else -1
    I.Nonempty ∧ I.OrdConnected ∧ T.OrdConnected ∧ T.Nontrivial ∧ (1 : ℝ) ∈ T ∧
      (∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) ∧ (∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) ∧
      (0 : ℝ) ∈ I ∧ (0 : ℝ) ∉ T ∧ (∀ x ∈ I, g x ≠ 0) ∧
      (∀ x ∈ I, ∀ t ∈ T,
        (f (t * x) + g (t * x)) * f x * g x =
          (f (t * x) * g x + g (t * x) * f x) * (f x + g x)) ∧
      ¬ ((∀ x ∈ I, f x = 0) ∨ (∀ x ∈ I, f x = -g x)) := by
  refine ⟨⟨0, by norm_num⟩, Set.ordConnected_Ioo, Set.ordConnected_Ioc,
    ⟨1 / 2, by norm_num, 1, by norm_num, by norm_num⟩, by norm_num, ?_, ?_,
    by norm_num, by norm_num, fun _ _ ↦ one_ne_zero, ?_, ?_⟩
  · intro s hs t ht
    exact ⟨mul_pos hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  · intro x hx t ht
    exact ⟨by nlinarith [hx.1, hx.2, ht.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
  · intro x _ t ht
    simp only [mul_pos_iff_of_pos_left ht.1]
    split_ifs <;> ring
  · rintro (hf0 | hfg)
    · have h0 := hf0 0 (by norm_num)
      norm_num at h0
    · have hpos := hfg (1 / 2) (by norm_num)
      norm_num at hpos

/-- The multiplicative homogeneity functional is homogeneous of order `0` in its generator for any
nonzero scalar `c`: `mulHom (c • f) x t = mulHom f x t`. -/
theorem mulHom_smul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (x t : ℝ) :
    mulHom (c • f) x t = mulHom f x t := by
  simp only [mulHom_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- For `c ≠ 0` and `mulHom f x t ≠ 0`, first-order scalar homogeneity
`mulHom (c • f) x t = c * mulHom f x t` holds if and only if `c = 1`. -/
theorem mulHom_smul_eq_mul_iff {c : ℝ} {f : ℝ → ℝ} {x t : ℝ}
    (hc : c ≠ 0) (hm : mulHom f x t ≠ 0) :
    mulHom (c • f) x t = c * mulHom f x t ↔ c = 1 := by
  rw [mulHom_smul hc]
  constructor
  · intro h
    have h1 : 1 * mulHom f x t = c * mulHom f x t := by linarith
    exact (mul_right_cancel₀ hm h1).symm
  · rintro rfl
    rw [one_mul]

/-- If `c > 0`, `p ≠ q`, and `mulHom f x t ≠ 0`, then `c ^ p * mulHom f x t = c ^ q * mulHom f x t`
forces `c = 1`. -/
theorem eq_one_of_rpow_mul_mulHom_eq {c p q : ℝ} {f : ℝ → ℝ} {x t : ℝ}
    (hc : 0 < c) (hpq : p ≠ q) (hm : mulHom f x t ≠ 0)
    (h : c ^ p * mulHom f x t = c ^ q * mulHom f x t) : c = 1 := by
  have hpow : c ^ p = c ^ q := mul_right_cancel₀ hm h
  have hlog : p * Real.log c = q * Real.log c := by
    have hlog_eq := congrArg Real.log hpow
    rwa [Real.log_rpow hc, Real.log_rpow hc] at hlog_eq
  have hsub : (p - q) * Real.log c = 0 := by linarith
  have hlog0 : Real.log c = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpq)
  rw [← Real.exp_log hc, hlog0, Real.exp_zero]

/-- For `c > 0`, `q ≠ 0`, and `mulHom f x t ≠ 0`, degree-`q` homogeneity
`mulHom (c • f) x t = c ^ q * mulHom f x t` holds if and only if `c = 1`. -/
theorem mulHom_smul_eq_rpow_mul_iff {c q : ℝ} {f : ℝ → ℝ} {x t : ℝ}
    (hc : 0 < c) (hq : q ≠ 0) (hm : mulHom f x t ≠ 0) :
    mulHom (c • f) x t = c ^ q * mulHom f x t ↔ c = 1 := by
  constructor
  · intro h
    rw [mulHom_smul hc.ne'] at h
    have h0 : c ^ (0 : ℝ) * mulHom f x t = c ^ q * mulHom f x t := by
      rwa [Real.rpow_zero, one_mul]
    exact eq_one_of_rpow_mul_mulHom_eq hc hq.symm hm h0
  · rintro rfl
    rw [mulHom_smul one_ne_zero, Real.one_rpow, one_mul]

/-- The multiplicative homogeneity functional is never logarithmic on `I × T` when `1 ∈ T` and
there exists `x ∈ I` with `f x ≠ 0` and `g x ≠ 0`. -/
theorem mulHom_mul_ne_add {I T : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (h1T : 1 ∈ T) (hfx : f x ≠ 0) (hgx : g x ≠ 0) :
    ¬ ∀ y ∈ I, ∀ t ∈ T, mulHom (f * g) y t = mulHom f y t + mulHom g y t := by
  intro h
  have hx1 := h x hx 1 h1T
  have hfgx : f x * g x ≠ 0 := mul_ne_zero hfx hgx
  simp only [mulHom_apply, Pi.mul_apply, one_mul, div_self hfgx, div_self hfx, div_self hgx] at hx1
  norm_num at hx1

/-- If `g x = a * f x / (f x - a)` on `I` for some `a ≠ 0` with `f x ≠ 0` and `f x ≠ a` on `I`,
and `T · I ⊆ I`, then `mulHom` is exponential on `(f, g)` over `I × T`:
`mulHom (f + g) x t = mulHom f x t * mulHom g x t`. -/
theorem mulHom_add_eq_mul_of_mobius {I T : Set ℝ} {f g : ℝ → ℝ} {a : ℝ}
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (ha : a ≠ 0)
    (hf0 : ∀ x ∈ I, f x ≠ 0) (hfa : ∀ x ∈ I, f x ≠ a)
    (hg : ∀ x ∈ I, g x = a * f x / (f x - a)) :
    ∀ x ∈ I, ∀ t ∈ T, mulHom (f + g) x t = mulHom f x t * mulHom g x t := by
  intro x hx t ht
  have htx : t * x ∈ I := hTI x hx t ht
  have hfx0 : f x ≠ 0 := hf0 x hx
  have hua : f x - a ≠ 0 := sub_ne_zero.mpr (hfa x hx)
  have hva : f (t * x) - a ≠ 0 := sub_ne_zero.mpr (hfa (t * x) htx)
  have hsum_x : f x + g x = f x ^ 2 / (f x - a) := by
    rw [hg x hx, eq_div_iff hua, add_mul, div_mul_cancel₀ _ hua]
    ring
  have hsum_tx : f (t * x) + g (t * x) = f (t * x) ^ 2 / (f (t * x) - a) := by
    rw [hg (t * x) htx, eq_div_iff hva, add_mul, div_mul_cancel₀ _ hva]
    ring
  have hfgx_ne : f x + g x ≠ 0 := by
    rw [hsum_x]
    exact div_ne_zero (pow_ne_zero 2 hfx0) hua
  have hgx_ne : g x ≠ 0 := by
    rw [hg x hx]
    exact div_ne_zero (mul_ne_zero ha hfx0) hua
  rw [mulHom_apply, mulHom_apply, mulHom_apply, Pi.add_apply, Pi.add_apply,
    div_mul_div_comm, div_eq_div_iff hfgx_ne (mul_ne_zero hfx0 hgx_ne),
    hsum_tx, hsum_x, hg (t * x) htx, hg x hx]
  field_simp [hua, hva]

/-- Complete characterization of exponentiality `mulHom (f + g) x t = mulHom f x t * mulHom g x t`
on a nonempty interval `I` closed under scaling by a non-degenerate interval `T` with
`0 ∉ I ∨ 0 ∈ T`, for generators `f, g` with `f`, `g`, and `f + g` non-vanishing on `I`: it holds
if and only if `g x = a * f x / (f x - a)` on `I` for some `a ≠ 0` avoided by `f` on `I`. -/
theorem mulHom_add_eq_mul_iff {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI_ne : I.Nonempty) (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T)
    (hf0 : ∀ x ∈ I, f x ≠ 0) (hg0 : ∀ x ∈ I, g x ≠ 0) (hfg0 : ∀ x ∈ I, f x + g x ≠ 0) :
    (∀ x ∈ I, ∀ t ∈ T, mulHom (f + g) x t = mulHom f x t * mulHom g x t) ↔
      ∃ a : ℝ, a ≠ 0 ∧ (∀ x ∈ I, f x ≠ a) ∧ ∀ x ∈ I, g x = a * f x / (f x - a) := by
  constructor
  · intro hmul
    let h : ℝ → ℝ := fun z ↦ 1 / f z + 1 / g z
    have hconst := isConstOn_of_mul_invariant hI hT hT_nontriv hTI h0 (h := h)
      (fun x hx t ht ↦ by
        have htx : t * x ∈ I := hTI x hx t ht
        have hfx : f x ≠ 0 := hf0 x hx
        have hgx : g x ≠ 0 := hg0 x hx
        have hfgx : f x + g x ≠ 0 := hfg0 x hx
        have hftx : f (t * x) ≠ 0 := hf0 (t * x) htx
        have hgtx : g (t * x) ≠ 0 := hg0 (t * x) htx
        have heq := hmul x hx t ht
        rw [mulHom_apply, mulHom_apply, mulHom_apply, Pi.add_apply, Pi.add_apply,
          div_mul_div_comm, div_eq_div_iff hfgx (mul_ne_zero hfx hgx)] at heq
        simp only [h]
        field_simp [hfx, hgx, hftx, hgtx]
        linarith)
    obtain ⟨x₀, hx₀⟩ := hI_ne
    have hfx₀ : f x₀ ≠ 0 := hf0 x₀ hx₀
    have hgx₀ : g x₀ ≠ 0 := hg0 x₀ hx₀
    have hfgx₀ : f x₀ + g x₀ ≠ 0 := hfg0 x₀ hx₀
    have hc_eq : h x₀ = (f x₀ + g x₀) / (f x₀ * g x₀) := by
      simp only [h]
      field_simp [hfx₀, hgx₀]
      ring
    have hc_ne : h x₀ ≠ 0 := by
      rw [hc_eq]
      exact div_ne_zero hfgx₀ (mul_ne_zero hfx₀ hgx₀)
    let a : ℝ := 1 / h x₀
    have ha : a ≠ 0 := one_div_ne_zero hc_ne
    have hfa : ∀ x ∈ I, f x ≠ a := by
      intro x hx hfxa
      have hx_eq : 1 / f x + 1 / g x = 1 / a := by
        rw [one_div_one_div]
        exact hconst x hx x₀ hx₀
      rw [hfxa] at hx_eq
      have hginv : (1 : ℝ) / g x = 0 := by linarith
      exact one_div_ne_zero (hg0 x hx) hginv
    refine ⟨a, ha, hfa, fun x hx ↦ ?_⟩
    have hfx : f x ≠ 0 := hf0 x hx
    have hgx : g x ≠ 0 := hg0 x hx
    have hua : f x - a ≠ 0 := sub_ne_zero.mpr (hfa x hx)
    have hx_eq : 1 / f x + 1 / g x = 1 / a := by
      rw [one_div_one_div]
      exact hconst x hx x₀ hx₀
    have hclear : (f x + g x) * a = f x * g x := by
      field_simp [hfx, hgx, ha] at hx_eq
      linarith
    rw [eq_div_iff hua]
    linarith
  · rintro ⟨a, ha, hfa, hg⟩
    exact mulHom_add_eq_mul_of_mobius hTI ha hf0 hfa hg

/-- Counterexample showing sharpness of `0 ∉ I ∨ 0 ∈ T` in `mulHom_add_eq_mul_iff`: on
`I = (-1, 1)` and `T = (0, 1]` with `f = 2` and `g(x) = 2` for `x > 0`, `g(x) = -2 / 3` for
`x ≤ 0`, all interval, multiplicative-semigroup, `1 ∈ T`, scale-closure, and non-vanishing
hypotheses hold and `mulHom (f + g) = mulHom f * mulHom g` on `I × T`, yet no single `a ≠ 0` gives
`g x = a * f x / (f x - a)` across all `x ∈ I`. -/
theorem mulHom_add_eq_mul_counterexample :
    let I : Set ℝ := Set.Ioo (-1) 1
    let T : Set ℝ := Set.Ioc 0 1
    let f : ℝ → ℝ := fun _ ↦ 2
    let g : ℝ → ℝ := fun x ↦ if 0 < x then 2 else -2 / 3
    I.Nonempty ∧ I.OrdConnected ∧ T.OrdConnected ∧ T.Nontrivial ∧ (1 : ℝ) ∈ T ∧
      (∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) ∧ (∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) ∧
      (0 : ℝ) ∈ I ∧ (0 : ℝ) ∉ T ∧
      (∀ x ∈ I, f x ≠ 0) ∧ (∀ x ∈ I, g x ≠ 0) ∧ (∀ x ∈ I, f x + g x ≠ 0) ∧
      (∀ x ∈ I, ∀ t ∈ T, mulHom (f + g) x t = mulHom f x t * mulHom g x t) ∧
      ¬ ∃ a : ℝ, a ≠ 0 ∧ (∀ x ∈ I, f x ≠ a) ∧ ∀ x ∈ I, g x = a * f x / (f x - a) := by
  refine ⟨⟨0, by norm_num⟩, Set.ordConnected_Ioo, Set.ordConnected_Ioc,
    ⟨1 / 2, by norm_num, 1, by norm_num, by norm_num⟩, by norm_num, ?_, ?_,
    by norm_num, by norm_num, fun _ _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht
    exact ⟨mul_pos hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  · intro x hx t ht
    exact ⟨by nlinarith [hx.1, hx.2, ht.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
  · intro x _
    dsimp only; split_ifs <;> norm_num
  · intro x _
    dsimp only; split_ifs <;> norm_num
  · intro x _ t ht
    simp only [mulHom_apply, Pi.add_apply, mul_pos_iff_of_pos_left ht.1]
    split_ifs <;> norm_num
  · rintro ⟨a, _, hfa, hg⟩
    have ha2 : 2 - a ≠ 0 := sub_ne_zero.mpr (hfa (1 / 2) (by norm_num))
    have hpos := hg (1 / 2) (by norm_num)
    have h0 := hg 0 (by norm_num)
    norm_num at hpos h0
    rw [eq_div_iff ha2] at hpos h0
    linarith

/-! ### Section 1.4.4: Logarithmic Homogeneity -/

/-- The logarithmic homogeneity functional is additive in its generator:
`logHom (f + g) x t = logHom f x t + logHom g x t`. -/
theorem logHom_add (f g : ℝ → ℝ) (x t : ℝ) :
    logHom (f + g) x t = logHom f x t + logHom g x t := by
  simp only [logHom_apply, Pi.add_apply]
  ring

/-- The logarithmic homogeneity functional is homogeneous of degree `1` in its generator:
`logHom (c • f) x t = c * logHom f x t`. -/
theorem logHom_smul (c : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    logHom (c • f) x t = c * logHom f x t := by
  simp only [logHom_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Decomposition of `logHom (f * g) x t` into the dual-multiplicative product
`logHom f x t * dualLogHom g x t` minus the cross-term `f (t * x) * g x - f x * g (t * x)`. -/
theorem logHom_mul_eq_dualLogHom_sub (f g : ℝ → ℝ) (x t : ℝ) :
    logHom (f * g) x t =
      logHom f x t * dualLogHom g x t - (f (t * x) * g x - f x * g (t * x)) := by
  simp only [logHom_apply, dualLogHom_apply, Pi.mul_apply]
  ring

/-- On an interval `I` closed under scaling by a non-degenerate interval `T` with `0 ∉ I ∨ 0 ∈ T`,
if `g` is non-vanishing on `I`, then `logHom (f * g) x t = logHom f x t * dualLogHom g x t` holds
for all `x ∈ I` and `t ∈ T` if and only if `f` is a constant multiple of `g` on `I`. -/
theorem logHom_dualMul_iff {I T : Set ℝ} {f g : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected) (hT_nontriv : T.Nontrivial)
    (hTI : ∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) (h0 : 0 ∉ I ∨ 0 ∈ T) (hg : ∀ x ∈ I, g x ≠ 0) :
    (∀ x ∈ I, ∀ t ∈ T, logHom (f * g) x t = logHom f x t * dualLogHom g x t) ↔
      ∃ c : ℝ, ∀ x ∈ I, f x = c * g x := by
  constructor
  · intro h
    rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, fun _ hx ↦ False.elim hx⟩
    · have hconst := isConstOn_of_mul_invariant hI hT hT_nontriv hTI h0
        (h := fun z ↦ f z / g z)
        (fun x hx t ht ↦ by
          have hxt := h x hx t ht
          rw [logHom_mul_eq_dualLogHom_sub] at hxt
          have hrem : f (t * x) * g x = f x * g (t * x) := by linarith
          exact (div_eq_div_iff (hg (t * x) (hTI x hx t ht)) (hg x hx)).mpr hrem)
      refine ⟨f x₀ / g x₀, fun x hx ↦ ?_⟩
      exact (div_eq_iff (hg x hx)).mp (hconst x hx x₀ hx₀)
  · rintro ⟨c, hc⟩ x hx t ht
    rw [logHom_mul_eq_dualLogHom_sub, hc x hx, hc (t * x) (hTI x hx t ht)]
    ring

/-- Counterexample showing that when `0 ∈ I` and `0 ∉ T`, dual multiplicativity of `logHom` on
`I × T` does not force `f` and `g` to be proportional across `I`: on `I = (-1, 1)` and
`T = (0, 1)` with `g = 1` and `f = 1_{(0, +∞)}`, all interval, multiplicative-semigroup,
scale-closure, and non-vanishing hypotheses hold and `logHom (f * g) = logHom f * dualLogHom g` on
`I × T`, yet `f` is not a scalar multiple of `g` on `I`. -/
theorem logHom_dualMul_counterexample :
    let I : Set ℝ := Set.Ioo (-1) 1
    let T : Set ℝ := Set.Ioo 0 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
    I.Nonempty ∧ I.OrdConnected ∧ T.OrdConnected ∧ T.Nontrivial ∧
      (∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) ∧
      (∀ x ∈ I, ∀ t ∈ T, t * x ∈ I) ∧
      (0 : ℝ) ∈ I ∧ (0 : ℝ) ∉ T ∧
      (∀ x ∈ I, g x ≠ 0) ∧
      (∀ x ∈ I, ∀ t ∈ T, logHom (f * g) x t = logHom f x t * dualLogHom g x t) ∧
      ¬ ∃ c : ℝ, ∀ x ∈ I, f x = c * g x := by
  refine ⟨⟨0, by norm_num⟩, Set.ordConnected_Ioo, Set.ordConnected_Ioo,
    ⟨1 / 4, by norm_num, 1 / 2, by norm_num, by norm_num⟩, ?_, ?_, by norm_num, by norm_num,
    fun _ _ ↦ one_ne_zero, ?_, ?_⟩
  · intro s hs t ht
    exact ⟨mul_pos hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  · intro x hx t ht
    exact ⟨by nlinarith [hx.1, hx.2, ht.1, ht.2], by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
  · intro x _ t ht
    simp only [logHom_apply, dualLogHom_apply, Pi.mul_apply, mul_one,
      mul_pos_iff_of_pos_left ht.1]
    ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0 (by norm_num)
    have hpos := hc (1 / 2) (by norm_num)
    norm_num at h0 hpos
    linarith

/-! ### Section 1.4.5: Inversion of Generators -/

/-- Multiplicative inversion of the generator inverts the exponential homogeneity functional:
`expHom (fun y ↦ 1 / f y) x t = 1 / expHom f x t`. -/
theorem expHom_inv (f : ℝ → ℝ) (x t : ℝ) :
    expHom (fun y ↦ 1 / f y) x t = 1 / expHom f x t := by
  simp only [expHom_apply, one_div, inv_div_inv, inv_div]

/-- Multiplicative inversion of the generator inverts the multiplicative homogeneity functional:
`mulHom (fun y ↦ 1 / f y) x t = 1 / mulHom f x t`. -/
theorem mulHom_inv (f : ℝ → ℝ) (x t : ℝ) :
    mulHom (fun y ↦ 1 / f y) x t = 1 / mulHom f x t := by
  simp only [mulHom_apply, one_div, inv_div_inv, inv_div]

/-- Additive negation of the generator negates the additive homogeneity functional:
`addHom (-f) x t = -addHom f x t`. -/
theorem addHom_neg (f : ℝ → ℝ) (x t : ℝ) :
    addHom (-f) x t = -addHom f x t := by
  simp only [addHom_apply, Pi.neg_apply]
  ring

/-- Additive negation of the generator negates the logarithmic homogeneity functional:
`logHom (-f) x t = -logHom f x t`. -/
theorem logHom_neg (f : ℝ → ℝ) (x t : ℝ) :
    logHom (-f) x t = -logHom f x t := by
  simp only [logHom_apply, Pi.neg_apply]
  ring

end Papers.arxiv_2509_25227
