module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2510_14123.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lipschitz-Type Estimates for the Communication Weight Primitive

Formalization of Section 2.4 (`arXiv:2510.14123`) of José A. Carrillo, Young-Pil Choi,
Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in Euler--alignment system with
nonlocal interaction forces*, establishing structural properties and two-sided increment estimates
for the radial communication weight primitive `Ψ(r) = ∫_0^r φ(|s|) ds`.

All analytic properties (monotonicity, continuity, concavity on `[0, ∞)`, increment bounds, and
averaged Lipschitz control) are proved directly for locally integrable, nonnegative, radially
nonincreasing communication weights `IsCommWeight1D φ` without requiring continuity or `C¹`
regularity of `φ` at the origin.

## Main declarations

- `intervalIntegrable_phi_abs`, `psiPrimitive_neg`, `psiPrimitive_eq_integral_of_nonneg`,
  `psiPrimitive_sub_eq_integral`, `psiPrimitive_nonneg`, `abs_psiPrimitive`, `psiPrimitive_mono`,
  `psiPrimitive_continuous`, `psiPrimitive_concaveOn`, `psiPrimitive_add_le`,
  `psiPrimitive_sub_le_of_le_max`, `psiPrimitive_le_mul_of_le`, `psiPrimitive_le_rpow_of_le`:
  fundamental analytic properties of `psiPrimitive φ`.
- `psiPrimitive_sub_ge`, `sub_mul_psiPrimitive_sub_ge`, `psiPrimitive_sub_le`, `lem_psi_lower`,
  `lem_psi_upper`: scale-adapted lower and upper increment bounds.
- `cor_psi_bounded_upper`, `cor_psi_singular_upper`, `cor_psi_bounded`, `cor_psi_singular`:
  bounded-weight and weakly-singular Lipschitz-type bounds.
- `cor_psi_bounded_counterexample`, `cor_psi_singular_counterexample`:
  counterexamples showing that diameter control `Metric.diam (η '' S) ≤ R` is required for the
  lower bounds when `φ` vanishes beyond `R`.
- `lem_psi_avg_antitone`, `lem_psi_avg`, `lem_psi_avg_of_nonneg_mul`:
  averaged Lipschitz estimate and monotonicity of `r ↦ Ψ(r) / r` on `(0, ∞)`.

## Source correspondence (`arXiv:2510.14123v2`, `LT_hydro_final_v2.tex`)

- Lemma 2.2 (`LT_hydro_final_v2.tex:929-938`): `psiPrimitive_sub_ge`,
  `psiPrimitive_sub_le`, `lem_psi_lower`, `lem_psi_upper`.
- Corollary 2.1 (`LT_hydro_final_v2.tex:970-982`): `cor_psi_bounded_upper`,
  `cor_psi_singular_upper`, `cor_psi_bounded`, `cor_psi_singular`.
- Lemma 2.3 (`LT_hydro_final_v2.tex:997-1003`): `lem_psi_avg_antitone`, `lem_psi_avg`,
  `lem_psi_avg_of_nonneg_mul`.

## Formalization notes

In `arXiv:2510.14123v2`, Corollary 2.1 (`LT_hydro_final_v2.tex:970-982`) assumes only
`|η(x) - η(y)| ≤ R` together with local
bounds on `φ` over `(0, R]`. While the upper bounds hold under `|η(x) - η(y)| ≤ R` alone
(`cor_psi_bounded_upper`, `cor_psi_singular_upper`), the lower bounds require the diameter
condition `Metric.diam (η '' S) ≤ R` (`cor_psi_bounded`, `cor_psi_singular`), because `φ` may
vanish outside `[0, R]` while `|η(x) - η(z)|` and `|η(y) - η(z)|` exceed `R`
(`cor_psi_bounded_counterexample`, `cor_psi_singular_counterexample`).
-/

open MeasureTheory Set

public section

namespace Papers.arxiv_2510_14123

/-! ### Internal helpers -/

private lemma phi_nonneg {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ φ r :=
  ((isCommWeight_iff φ).mp ((isCommWeight1D_iff φ).mp hφ).1).1 r hr

private lemma phi_antitoneOn {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) : AntitoneOn φ (Set.Ioi 0) :=
  ((isCommWeight_iff φ).mp ((isCommWeight1D_iff φ).mp hφ).1).2

private lemma intervalIntegrable_phi_abs_of_pos {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {R : ℝ}
    (hR : 0 < R) : IntervalIntegrable (fun s ↦ φ |s|) volume 0 R := by
  refine (intervalIntegrable_congr_ae ?_).mp (((isCommWeight1D_iff φ).mp hφ).2 R hR)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hR.le] at hs
  rw [abs_of_pos hs.1]

private lemma intervalIntegrable_phi_abs_zero {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (r : ℝ) :
    IntervalIntegrable (fun s ↦ φ |s|) volume 0 r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hsub := (intervalIntegrable_phi_abs_of_pos hφ (neg_pos.mpr hr)).comp_sub_left (0 : ℝ)
    have hfun : (fun s : ℝ ↦ φ |0 - s|) = fun s ↦ φ |s| := by ext s; rw [zero_sub, abs_neg]
    rwa [hfun, sub_neg_eq_add, zero_add, sub_zero] at hsub
  · exact IntervalIntegrable.refl
  · exact intervalIntegrable_phi_abs_of_pos hφ hr

private lemma eq_zero_of_odd {Ψ : ℝ → ℝ} (hodd : ∀ r, Ψ (-r) = -Ψ r) : Ψ 0 = 0 := by
  have h := hodd 0
  rw [neg_zero] at h
  linarith

private lemma diam_pos_and_abs_le {S : Set ℝ} {η : ℝ → ℝ} (hη : StrictMono η)
    (hbdd : Bornology.IsBounded (η '' S)) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hyx : y < x) :
    0 < Metric.diam (η '' S) ∧ |η x - η y| ≤ Metric.diam (η '' S) := by
  have hdist : |η x - η y| ≤ Metric.diam (η '' S) := by
    simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hpos : 0 < η x - η y := sub_pos.mpr (hη hyx)
  exact ⟨lt_of_lt_of_le hpos (by rwa [abs_of_pos hpos] at hdist), hdist⟩

/-! ### Fundamental properties of `psiPrimitive` -/

/-- For a locally integrable 1D communication weight `φ`, the radially extended weight `s ↦ φ |s|`
is interval integrable on every real interval `[a, b]`. -/
theorem intervalIntegrable_phi_abs {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ φ |s|) volume a b :=
  (intervalIntegrable_phi_abs_zero hφ a).symm.trans (intervalIntegrable_phi_abs_zero hφ b)

/-- The primitive `psiPrimitive φ` is odd: `Ψ(-r) = -Ψ(r)` for every `r ∈ ℝ`. -/
theorem psiPrimitive_neg (φ : ℝ → ℝ) (r : ℝ) : psiPrimitive φ (-r) = -psiPrimitive φ r := by
  rw [psiPrimitive_apply, psiPrimitive_apply]
  have h := intervalIntegral.integral_comp_neg (f := fun s ↦ φ |s|) (a := (0 : ℝ)) (b := r)
  simp only [abs_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-r)] at h
  linarith

/-- For `r ≥ 0`, `psiPrimitive φ r` equals the integral of `φ` over `[0, r]`. -/
theorem psiPrimitive_eq_integral_of_nonneg (φ : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    psiPrimitive φ r = ∫ s in (0 : ℝ)..r, φ s := by
  rw [psiPrimitive_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hr] at hs
  rw [abs_of_nonneg hs.1]

/-- For a locally integrable 1D communication weight `φ`, increments of `psiPrimitive φ` are given
by `Ψ(b) - Ψ(a) = ∫_a^b φ(|s|) ds`. -/
theorem psiPrimitive_sub_eq_integral {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (a b : ℝ) :
    psiPrimitive φ b - psiPrimitive φ a = ∫ s in a..b, φ |s| := by
  rw [psiPrimitive_apply, psiPrimitive_apply, sub_eq_neg_add,
    ← intervalIntegral.integral_symm 0 a]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_phi_abs hφ a 0) (intervalIntegrable_phi_abs hφ 0 b)

/-- For a locally integrable 1D communication weight `φ`, `psiPrimitive φ r ≥ 0` for all `r ≥ 0`. -/
theorem psiPrimitive_nonneg {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ psiPrimitive φ r := by
  rw [psiPrimitive_eq_integral_of_nonneg φ hr]
  exact intervalIntegral.integral_nonneg hr fun s hs ↦ phi_nonneg hφ hs.1

/-- For a locally integrable 1D communication weight `φ`, `|Ψ(r)| = Ψ(|r|)` for all `r ∈ ℝ`. -/
theorem abs_psiPrimitive {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) (r : ℝ) :
    |psiPrimitive φ r| = psiPrimitive φ |r| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs_of_nonneg (psiPrimitive_nonneg hφ hr)]
  · have hneg : psiPrimitive φ r ≤ 0 := by
      have h := psiPrimitive_nonneg hφ (neg_nonneg.mpr hr)
      rw [psiPrimitive_neg] at h
      linarith
    rw [abs_of_nonpos hr, abs_of_nonpos hneg, psiPrimitive_neg]

/-- For a locally integrable 1D communication weight `φ`, `psiPrimitive φ` is monotone on `ℝ`. -/
theorem psiPrimitive_mono {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) : Monotone (psiPrimitive φ) := by
  intro a b hab
  rw [← sub_nonneg, psiPrimitive_sub_eq_integral hφ]
  exact intervalIntegral.integral_nonneg hab fun s _ ↦ phi_nonneg hφ (abs_nonneg s)

/-- For a locally integrable 1D communication weight `φ`, `psiPrimitive φ` is continuous on `ℝ`. -/
theorem psiPrimitive_continuous {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) :
    Continuous (psiPrimitive φ) := by
  rw [psiPrimitive_def]
  exact intervalIntegral.continuous_primitive (intervalIntegrable_phi_abs hφ) 0

private lemma psiPrimitive_concaveOn_of_le {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {x y a b : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * psiPrimitive φ x + b * psiPrimitive φ y ≤ psiPrimitive φ (a * x + b * y) := by
  set c : ℝ := a * x + b * y
  have hxc : x ≤ c := by nlinarith [show c - x = b * (y - x) by dsimp [c]; nlinarith]
  have hcy : c ≤ y := by nlinarith [show y - c = a * (y - x) by dsimp [c]; nlinarith]
  rcases eq_or_lt_of_le (le_trans hx hxc) with hc_eq | hc_pos
  · have hx0 : x = 0 := by linarith
    have hby0 : b * y = 0 := by dsimp [c] at hc_eq; nlinarith
    rcases mul_eq_zero.mp hby0 with hb0 | hy0
    · rw [show a = 1 by linarith, hb0, one_mul, zero_mul, add_zero, ← hc_eq, hx0]
    · rw [hx0, hy0, ← hc_eq, psiPrimitive_zero]; ring_nf; exact le_rfl
  · have hupper : psiPrimitive φ y - psiPrimitive φ c ≤ (y - c) * φ c := by
      rw [psiPrimitive_sub_eq_integral hφ c y]
      have hle : ∫ s in c..y, φ |s| ≤ ∫ _ in c..y, φ c := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hcy
          (intervalIntegrable_phi_abs hφ c y) intervalIntegrable_const fun s hs ↦ ?_
        have hs0 : 0 < s := lt_trans hc_pos hs.1
        rw [abs_of_pos hs0]
        exact phi_antitoneOn hφ hc_pos hs0 hs.1.le
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    have hlower : (c - x) * φ c ≤ psiPrimitive φ c - psiPrimitive φ x := by
      rw [psiPrimitive_sub_eq_integral hφ x c]
      have hle : ∫ _ in x..c, φ c ≤ ∫ s in x..c, φ |s| := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hxc
          intervalIntegrable_const (intervalIntegrable_phi_abs hφ x c) fun s hs ↦ ?_
        have hs0 : 0 < s := lt_of_le_of_lt hx hs.1
        rw [abs_of_pos hs0]
        exact phi_antitoneOn hφ hs0 hc_pos hs.2.le
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
    have h1 := mul_le_mul_of_nonneg_left hupper hb
    have h2 := mul_le_mul_of_nonneg_left hlower ha
    have hbal : b * (y - c) = a * (c - x) := by dsimp [c]; nlinarith
    have h3 : b * ((y - c) * φ c) = a * ((c - x) * φ c) := by rw [← mul_assoc, hbal, mul_assoc]
    have hsum : (a + b) * psiPrimitive φ c = psiPrimitive φ c := by rw [hab, one_mul]
    linarith

/-- For a locally integrable 1D communication weight `φ`, `psiPrimitive φ` is concave on `[0, ∞)`.
The proof uses only `AntitoneOn φ (Set.Ioi 0)`, without continuity or differentiability of `φ`. -/
theorem psiPrimitive_concaveOn {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) :
    ConcaveOn ℝ (Set.Ici 0) (psiPrimitive φ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact psiPrimitive_concaveOn_of_le hφ hx hxy ha hb hab
  · rw [add_comm (a * x) (b * y), add_comm (a * psiPrimitive φ x) (b * psiPrimitive φ y)]
    exact psiPrimitive_concaveOn_of_le hφ hy hyx hb ha (by linarith)

/-- For a locally integrable 1D communication weight `φ`, `psiPrimitive φ` is subadditive on
`[0, ∞)`: `Ψ(x + y) ≤ Ψ(x) + Ψ(y)` for all `x, y ≥ 0`. -/
theorem psiPrimitive_add_le {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    psiPrimitive φ (x + y) ≤ psiPrimitive φ x + psiPrimitive φ y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy | hxy
  · rw [show x = 0 by linarith, show y = 0 by linarith, add_zero, psiPrimitive_zero, add_zero]
  · have hconc := (psiPrimitive_concaveOn hφ).2
    have h1 := hconc hxy.le (le_rfl : (0 : ℝ) ≤ 0) (div_nonneg hx hxy.le) (div_nonneg hy hxy.le)
      (by field_simp [hxy.ne'])
    have h2 := hconc hxy.le (le_rfl : (0 : ℝ) ≤ 0) (div_nonneg hy hxy.le) (div_nonneg hx hxy.le)
      (by field_simp [hxy.ne']; ring)
    simp only [smul_eq_mul, psiPrimitive_zero, mul_zero, add_zero] at h1 h2
    rw [div_mul_cancel₀ x hxy.ne'] at h1
    rw [div_mul_cancel₀ y hxy.ne'] at h2
    have hsum : x / (x + y) + y / (x + y) = 1 := by field_simp [hxy.ne']
    have hcomb : (x / (x + y) + y / (x + y)) * psiPrimitive φ (x + y) =
        psiPrimitive φ (x + y) := by
      rw [hsum, one_mul]
    linarith

/-- Whenever `a` and `b` have the same sign (`0 ≤ a * b`), `psiPrimitive φ` satisfies
`|Ψ(a) - Ψ(b)| ≤ |Ψ(a - b)|`. -/
theorem psiPrimitive_sub_le_of_le_max {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {a b : ℝ}
    (hab : 0 ≤ a * b) :
    |psiPrimitive φ a - psiPrimitive φ b| ≤ |psiPrimitive φ (a - b)| := by
  have hle : ∀ u v : ℝ, 0 ≤ v → v ≤ u →
      |psiPrimitive φ u - psiPrimitive φ v| ≤ |psiPrimitive φ (u - v)| := by
    intro u v hv hvu
    have hsub := psiPrimitive_add_le hφ hv (sub_nonneg.mpr hvu)
    rw [add_sub_cancel] at hsub
    rw [abs_of_nonneg (sub_nonneg.mpr (psiPrimitive_mono hφ hvu)),
      abs_of_nonneg (psiPrimitive_nonneg hφ (sub_nonneg.mpr hvu))]
    linarith
  have hnonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |psiPrimitive φ u - psiPrimitive φ v| ≤ |psiPrimitive φ (u - v)| := by
    intro u v hu hv
    rcases le_total v u with hvu | huv
    · exact hle u v hv hvu
    · rw [abs_sub_comm, show u - v = -(v - u) by ring, psiPrimitive_neg, abs_neg]
      exact hle v u hu huv
  rcases mul_nonneg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hnonneg a b ha hb
  · have h := hnonneg (-a) (-b) (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
    have h1 : |psiPrimitive φ (-a) - psiPrimitive φ (-b)| =
        |psiPrimitive φ a - psiPrimitive φ b| := by
      rw [psiPrimitive_neg, psiPrimitive_neg,
        show -psiPrimitive φ a - -psiPrimitive φ b = -(psiPrimitive φ a - psiPrimitive φ b) by
          ring, abs_neg]
    have h2 : |psiPrimitive φ (-a - -b)| = |psiPrimitive φ (a - b)| := by
      rw [show -a - -b = -(a - b) by ring, psiPrimitive_neg, abs_neg]
    rwa [h1, h2] at h

/-- If `φ s ≤ ψ_M` for all `s ∈ (0, R]`, then `psiPrimitive φ r ≤ ψ_M * r` for `r ∈ [0, R]`. -/
theorem psiPrimitive_le_mul_of_le {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {R ψ_M r : ℝ}
    (hbound : ∀ s ∈ Set.Ioc 0 R, φ s ≤ ψ_M) (hr : r ∈ Set.Icc 0 R) :
    psiPrimitive φ r ≤ ψ_M * r := by
  rw [psiPrimitive_apply]
  have hle : ∫ s in (0 : ℝ)..r, φ |s| ≤ ∫ _ in (0 : ℝ)..r, ψ_M := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.1
      (intervalIntegrable_phi_abs hφ 0 r) intervalIntegrable_const fun s hs ↦ ?_
    rw [abs_of_pos hs.1]
    exact hbound s ⟨hs.1, le_trans hs.2.le hr.2⟩
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- If `α < 1` and `φ s ≤ B * s ^ (-α)` for all `s ∈ (0, R]`, then
`psiPrimitive φ r ≤ (B / (1 - α)) * r ^ (1 - α)` for every `r ∈ [0, R]`. -/
theorem psiPrimitive_le_rpow_of_le {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {α R B r : ℝ}
    (hα : α < 1) (hbound : ∀ s ∈ Set.Ioc 0 R, φ s ≤ B * s ^ (-α)) (hr : r ∈ Set.Icc 0 R) :
    psiPrimitive φ r ≤ (B / (1 - α)) * r ^ (1 - α) := by
  rw [psiPrimitive_apply]
  have hm1 : (-1 : ℝ) < -α := by linarith
  have hle : ∫ s in (0 : ℝ)..r, φ |s| ≤ ∫ s in (0 : ℝ)..r, B * s ^ (-α) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.1 (intervalIntegrable_phi_abs hφ 0 r)
      ((intervalIntegral.intervalIntegrable_rpow' hm1).const_mul B) fun s hs ↦ ?_
    rw [abs_of_pos hs.1]
    exact hbound s ⟨hs.1, le_trans hs.2.le hr.2⟩
  have hval : ∫ s in (0 : ℝ)..r, B * s ^ (-α) = (B / (1 - α)) * r ^ (1 - α) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hm1),
      show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith : 1 - α ≠ 0), sub_zero]
    ring
  exact hval ▸ hle

/-! ### Increment bounds for `psiPrimitive` -/

/-- Lower increment bound for `psiPrimitive φ`: if `b ≤ a`, `|a| ≤ D`, `|b| ≤ D`, and `0 < D`,
then `φ(D) * (a - b) ≤ Ψ(a) - Ψ(b)`. Proved directly by integration without MVT. -/
theorem psiPrimitive_sub_ge {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {a b D : ℝ}
    (hba : b ≤ a) (ha : |a| ≤ D) (hb : |b| ≤ D) (hD : 0 < D) :
    φ D * (a - b) ≤ psiPrimitive φ a - psiPrimitive φ b := by
  rw [psiPrimitive_sub_eq_integral hφ b a]
  have hae : (fun _ : ℝ ↦ φ D) ≤ᵐ[volume.restrict (Set.Icc b a)] fun s ↦ φ |s| := by
    have hne : ∀ᵐ s ∂volume.restrict (Set.Icc b a), s ≠ 0 :=
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hs0
    have habs_le : |s| ≤ D :=
      abs_le.mpr ⟨by linarith [hs.1, (abs_le.mp hb).1], by linarith [hs.2, (abs_le.mp ha).2]⟩
    exact phi_antitoneOn hφ (abs_pos.mpr hs0) hD habs_le
  have hle : ∫ _ in b..a, φ D ≤ ∫ s in b..a, φ |s| :=
    intervalIntegral.integral_mono_ae_restrict hba intervalIntegrable_const
      (intervalIntegrable_phi_abs hφ b a) hae
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle

/-- Quadratic coercivity lower bound for `psiPrimitive φ`: if `0 < D`, `|a| ≤ D`, and `|b| ≤ D`,
then `φ(D) * (a - b)² ≤ (a - b) * (Ψ(a) - Ψ(b))`. -/
theorem sub_mul_psiPrimitive_sub_ge {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {a b D : ℝ}
    (hD : 0 < D) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    φ D * (a - b) ^ 2 ≤ (a - b) * (psiPrimitive φ a - psiPrimitive φ b) := by
  rcases le_total b a with hba | hab
  · have h := mul_le_mul_of_nonneg_left (psiPrimitive_sub_ge hφ hba ha hb hD) (sub_nonneg.mpr hba)
    linarith
  · have h := mul_le_mul_of_nonneg_left (psiPrimitive_sub_ge hφ hab hb ha hD) (sub_nonneg.mpr hab)
    linarith

private lemma psiPrimitive_midpoint_le {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    psiPrimitive φ u + psiPrimitive φ v ≤ 2 * psiPrimitive φ ((u + v) / 2) := by
  have h := (psiPrimitive_concaveOn hφ).2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * u + 1 / 2 * v = (u + v) / 2 by ring] at h
  linarith

/-- Upper increment bound for `psiPrimitive φ`: for all `b ≤ a`,
`Ψ(a) - Ψ(b) ≤ 2 * Ψ((a - b) / 2)`. -/
theorem psiPrimitive_sub_le {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {a b : ℝ} (hba : b ≤ a) :
    psiPrimitive φ a - psiPrimitive φ b ≤ 2 * psiPrimitive φ ((a - b) / 2) := by
  have hmid : psiPrimitive φ (a - b) ≤ 2 * psiPrimitive φ ((a - b) / 2) := by
    have h := psiPrimitive_midpoint_le hφ (sub_nonneg.mpr hba) le_rfl
    rwa [psiPrimitive_zero, add_zero, add_zero] at h
  rcases le_or_gt 0 b with hb0 | hb0
  · have h := psiPrimitive_add_le hφ hb0 (sub_nonneg.mpr hba)
    rw [add_sub_cancel] at h
    linarith
  · rcases le_or_gt a 0 with ha0 | ha0
    · have h := psiPrimitive_add_le hφ (neg_nonneg.mpr ha0) (sub_nonneg.mpr hba)
      rw [show -a + (a - b) = -b by ring, psiPrimitive_neg, psiPrimitive_neg] at h
      linarith
    · have h := psiPrimitive_midpoint_le hφ ha0.le (neg_nonneg.mpr hb0.le)
      rw [psiPrimitive_neg, show (a + -b) / 2 = (a - b) / 2 by ring] at h
      linarith

/-- Lagrangian lower increment bound: for a strictly increasing map `η` with bounded image `η '' S`
and points `x, y, z ∈ S` with `y < x`,
`φ(diam(η '' S)) * (η(x) - η(y)) ≤ Ψ(η(x) - η(z)) - Ψ(η(y) - η(z))`. -/
theorem lem_psi_lower {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {S : Set ℝ} {η : ℝ → ℝ}
    (hη : StrictMono η) (hbdd : Bornology.IsBounded (η '' S)) {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hyx : y < x) :
    φ (Metric.diam (η '' S)) * (η x - η y) ≤
      psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) := by
  have hD := (diam_pos_and_abs_le hη hbdd hx hy hyx).1
  have hxz : |η x - η z| ≤ Metric.diam (η '' S) := by
    simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
  have hyz : |η y - η z| ≤ Metric.diam (η '' S) := by
    simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hbdd ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
  have h := psiPrimitive_sub_ge hφ (by linarith [hη hyx] : η y - η z ≤ η x - η z) hxz hyz hD
  rwa [show (η x - η z) - (η y - η z) = η x - η y by ring] at h

/-- Lagrangian upper increment bound: for a strictly increasing map `η` and `y < x`,
`Ψ(η(x) - η(z)) - Ψ(η(y) - η(z)) ≤ 2 * Ψ((η(x) - η(y)) / 2)`. -/
theorem lem_psi_upper {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {η : ℝ → ℝ}
    (hη : StrictMono η) {x y z : ℝ} (hyx : y < x) :
    psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ≤
      2 * psiPrimitive φ ((η x - η y) / 2) := by
  have h := psiPrimitive_sub_le hφ (by linarith [hη hyx] : η y - η z ≤ η x - η z)
  rwa [show (η x - η z) - (η y - η z) = η x - η y by ring] at h

/-! ### Bounded and weakly singular weight estimates, and diameter-hypothesis counterexamples -/

/-- Upper Lipschitz bound for locally bounded communication weights: if `y < x`,
`|η(x) - η(y)| ≤ R`, and `φ(r) ≤ ψ_M` on `(0, R]`, then
`Ψ(η(x) - η(z)) - Ψ(η(y) - η(z)) ≤ ψ_M * (η(x) - η(y))`. -/
theorem cor_psi_bounded_upper {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {η : ℝ → ℝ}
    (hη : StrictMono η) {R ψ_M x y z : ℝ} (hyx : y < x) (hR : |η x - η y| ≤ R)
    (hbound : ∀ r ∈ Set.Ioc 0 R, φ r ≤ ψ_M) :
    psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ≤ ψ_M * (η x - η y) := by
  have hd : 0 < η x - η y := sub_pos.mpr (hη hyx)
  have hdR : η x - η y ≤ R := by rwa [abs_of_pos hd] at hR
  have h1 := lem_psi_upper hφ hη (z := z) hyx
  have h2 := psiPrimitive_le_mul_of_le hφ hbound (⟨by linarith, by linarith⟩ :
    (η x - η y) / 2 ∈ Set.Icc 0 R)
  linarith

/-- Upper Hölder-type increment bound for locally weakly singular communication weights:
if `α < 1`, `y < x`, `|η(x) - η(y)| ≤ R`, and `φ(r) ≤ B * r ^ (-α)` on `(0, R]`, then
`Ψ(η(x) - η(z)) - Ψ(η(y) - η(z)) ≤ (2 ^ α * B / (1 - α)) * (η(x) - η(y)) ^ (1 - α)`. -/
theorem cor_psi_singular_upper {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {η : ℝ → ℝ}
    (hη : StrictMono η) {α R B x y z : ℝ} (hα : α < 1) (hyx : y < x)
    (hR : |η x - η y| ≤ R) (hbound : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) :
    psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ≤
      (2 ^ α * B / (1 - α)) * (η x - η y) ^ (1 - α) := by
  set d : ℝ := η x - η y
  have hd : 0 < d := sub_pos.mpr (hη hyx)
  have hdR : d ≤ R := by rwa [abs_of_pos hd] at hR
  have h1 := lem_psi_upper hφ hη (z := z) hyx
  have h2 := psiPrimitive_le_rpow_of_le hφ hα hbound (⟨by linarith, by linarith⟩ :
    d / 2 ∈ Set.Icc 0 R)
  have halg : 2 * ((B / (1 - α)) * (d / 2) ^ (1 - α)) =
      (2 ^ α * B / (1 - α)) * d ^ (1 - α) := by
    rw [Real.div_rpow hd.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pow : (2 : ℝ) ^ α = 2 / (2 : ℝ) ^ (1 - α) := by
      have hsub := Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 (1 - α)
      rwa [show (1 : ℝ) - (1 - α) = α by ring, Real.rpow_one] at hsub
    rw [h2pow]
    ring
  linarith

/-- Two-sided Lipschitz bound for locally bounded communication weights under the global diameter
condition `Metric.diam (η '' S) ≤ R`. -/
theorem cor_psi_bounded {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {S : Set ℝ} {η : ℝ → ℝ}
    (hη : StrictMono η) (hbdd : Bornology.IsBounded (η '' S))
    {R ψ_m ψ_M x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hyx : y < x)
    (hDR : Metric.diam (η '' S) ≤ R)
    (hbound : ∀ r ∈ Set.Ioc 0 R, ψ_m ≤ φ r ∧ φ r ≤ ψ_M) :
    ψ_m * (η x - η y) ≤ psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ∧
      psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ≤ ψ_M * (η x - η y) := by
  obtain ⟨hD_pos, hxy_le_D⟩ := diam_pos_and_abs_le hη hbdd hx hy hyx
  refine ⟨?_, cor_psi_bounded_upper hφ hη hyx (le_trans hxy_le_D hDR) (fun r hr ↦ (hbound r hr).2)⟩
  have hlow := lem_psi_lower hφ hη hbdd hx hy hz hyx
  exact le_trans (mul_le_mul_of_nonneg_right (hbound _ ⟨hD_pos, hDR⟩).1
    (sub_nonneg.mpr (hη hyx).le)) hlow

/-- Two-sided increment bound for locally weakly singular communication weights under the global
diameter condition `Metric.diam (η '' S) ≤ R`. -/
theorem cor_psi_singular {φ : ℝ → ℝ} (hφ : IsCommWeight1D φ) {S : Set ℝ} {η : ℝ → ℝ}
    (hη : StrictMono η) (hbdd : Bornology.IsBounded (η '' S))
    {α R A B x y z : ℝ} (hα : α < 1) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hyx : y < x) (hDR : Metric.diam (η '' S) ≤ R)
    (hbound : ∀ r ∈ Set.Ioc 0 R, A * r ^ (-α) ≤ φ r ∧ φ r ≤ B * r ^ (-α)) :
    A * (Metric.diam (η '' S)) ^ (-α) * (η x - η y) ≤
        psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ∧
      psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z) ≤
        (2 ^ α * B / (1 - α)) * (η x - η y) ^ (1 - α) := by
  obtain ⟨hD_pos, hxy_le_D⟩ := diam_pos_and_abs_le hη hbdd hx hy hyx
  refine ⟨?_, cor_psi_singular_upper hφ hη hα hyx (le_trans hxy_le_D hDR)
    (fun r hr ↦ (hbound r hr).2)⟩
  have hlow := lem_psi_lower hφ hη hbdd hx hy hz hyx
  exact le_trans (mul_le_mul_of_nonneg_right (hbound _ ⟨hD_pos, hDR⟩).1
    (sub_nonneg.mpr (hη hyx).le)) hlow

private lemma isCommWeight1D_indicator_Icc {g : ℝ → ℝ}
    (hnonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g r) (hanti : AntitoneOn g (Set.Ioc 0 1))
    (hint : ∀ R > 0, IntervalIntegrable g volume 0 R) :
    IsCommWeight1D (Set.indicator (Set.Icc (0 : ℝ) 1) g) := by
  rw [isCommWeight1D_iff, isCommWeight_iff]
  refine ⟨⟨fun r _ ↦ Set.indicator_nonneg hnonneg r, ?_⟩, fun R hR ↦ ?_⟩
  · intro a ha b hb hab
    by_cases hb1 : b ≤ 1
    · have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, le_trans hab hb1⟩
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.le, hb1⟩
      rw [Set.indicator_of_mem ha_mem, Set.indicator_of_mem hb_mem]
      exact hanti ⟨ha, le_trans hab hb1⟩ ⟨hb, hb1⟩ hab
    · rw [Set.indicator_of_notMem (fun h : b ∈ Set.Icc (0 : ℝ) 1 ↦ hb1 h.2)]
      exact Set.indicator_nonneg hnonneg a
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp (hint R hR)).indicator
      measurableSet_Icc

private lemma psiPrimitive_sub_eq_zero_of_indicator_Icc {g : ℝ → ℝ}
    (hφ : IsCommWeight1D (Set.indicator (Set.Icc (0 : ℝ) 1) g)) :
    psiPrimitive (Set.indicator (Set.Icc (0 : ℝ) 1) g) 10 -
      psiPrimitive (Set.indicator (Set.Icc (0 : ℝ) 1) g) (19 / 2) = 0 := by
  rw [psiPrimitive_sub_eq_integral hφ]
  have hcongr : ∫ s in (19 / 2 : ℝ)..10, Set.indicator (Set.Icc (0 : ℝ) 1) g |s| =
      ∫ _ in (19 / 2 : ℝ)..10, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (19 / 2 : ℝ) ≤ 10)] at hs
    refine Set.indicator_of_notMem (fun h ↦ ?_) g
    rw [abs_of_nonneg (by linarith [hs.1])] at h
    linarith [hs.1, h.2]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Counterexample demonstrating that the bounded-weight lower bound requires global diameter
control `Metric.diam (η '' S) ≤ R` rather than only the local increment bound `|η(x) - η(y)| ≤ R`:
with `φ = 1_{[0, 1]}`, `S = [0, 10]`, `η = id`, `R = 1`, `x = 10`, `y = 19/2`, and `z = 0`, all
local hypotheses hold while `Ψ(10) - Ψ(19/2) = 0 < 1/2`. -/
theorem cor_psi_bounded_counterexample :
    ∃ (φ : ℝ → ℝ) (S : Set ℝ) (η : ℝ → ℝ) (R ψ_m ψ_M x y z : ℝ),
      IsCommWeight1D φ ∧ IsCompact S ∧ StrictMono η ∧ Bornology.IsBounded (η '' S) ∧
      0 < R ∧ 0 < ψ_m ∧
      (∀ r ∈ Set.Icc 0 R, ψ_m ≤ φ r ∧ φ r ≤ ψ_M) ∧
      x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ y < x ∧ |η x - η y| ≤ R ∧
      ¬ (ψ_m * (η x - η y) ≤ psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z)) := by
  let φ : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hφ : IsCommWeight1D φ := isCommWeight1D_indicator_Icc
    (fun _ _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ intervalIntegrable_const)
  refine ⟨φ, Set.Icc 0 10, id, 1, 1, 1, 10, 19 / 2, 0, hφ, isCompact_Icc, strictMono_id,
    by simpa [Set.image_id] using (isCompact_Icc (a := (0 : ℝ)) (b := 10)).isBounded,
    by norm_num, by norm_num, fun r hr ↦ by simp [φ, hr],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [id_eq, sub_zero]
  rw [psiPrimitive_sub_eq_zero_of_indicator_Icc hφ]
  norm_num

/-- Counterexample demonstrating that the weakly-singular lower bound requires global diameter
control `Metric.diam (η '' S) ≤ R` rather than only `|η(x) - η(y)| ≤ R`: with
`φ(r) = 1_{[0, 1]}(r) r ^ (-1/2)`, `S = [0, 10]`, `η = id`, `α = 1/2`, `R = 1`, `x = 10`,
`y = 19/2`, and `z = 0`, all local hypotheses hold while
`Ψ(10) - Ψ(19/2) = 0 < (diam(η '' S)) ^ (-1/2) * (1/2)`. -/
theorem cor_psi_singular_counterexample :
    ∃ (φ : ℝ → ℝ) (S : Set ℝ) (η : ℝ → ℝ) (α R A B x y z : ℝ),
      IsCommWeight1D φ ∧ IsCompact S ∧ StrictMono η ∧ Bornology.IsBounded (η '' S) ∧
      0 < α ∧ α < 1 ∧ 0 < R ∧ 0 < A ∧
      (∀ r ∈ Set.Ioc 0 R, A * r ^ (-α) ≤ φ r ∧ φ r ≤ B * r ^ (-α)) ∧
      x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ y < x ∧ |η x - η y| ≤ R ∧
      ¬ (A * (Metric.diam (η '' S)) ^ (-α) * (η x - η y) ≤
        psiPrimitive φ (η x - η z) - psiPrimitive φ (η y - η z)) := by
  let g : ℝ → ℝ := fun r ↦ r ^ (-(1 / 2 : ℝ))
  let φ : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) g
  have hφ : IsCommWeight1D φ := isCommWeight1D_indicator_Icc
    (fun _ hr ↦ Real.rpow_nonneg hr.1 _)
    (fun _ ha _ _ hab ↦ Real.rpow_le_rpow_of_nonpos ha.1 hab (by norm_num))
    (fun _ _ ↦ intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
  have hbdd : Bornology.IsBounded (id '' Set.Icc (0 : ℝ) 10) := by
    simpa [Set.image_id] using (isCompact_Icc (a := (0 : ℝ)) (b := 10)).isBounded
  refine ⟨φ, Set.Icc 0 10, id, 1 / 2, 1, 1, 1, 10, 19 / 2, 0, hφ, isCompact_Icc, strictMono_id,
    hbdd, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro r hr
    have hmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    simp [φ, g, Set.indicator_of_mem hmem]
  · have hD_pos : 0 < Metric.diam (id '' Set.Icc (0 : ℝ) 10) :=
      (diam_pos_and_abs_le strictMono_id hbdd (by norm_num : (10 : ℝ) ∈ Set.Icc 0 10)
        (by norm_num : (19 / 2 : ℝ) ∈ Set.Icc 0 10) (by norm_num)).1
    have hpow : 0 < (Metric.diam (id '' Set.Icc (0 : ℝ) 10)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos hD_pos _
    have hzero : psiPrimitive φ (id 10 - id 0) - psiPrimitive φ (id (19 / 2) - id 0) = 0 := by
      simpa only [id_eq, sub_zero] using psiPrimitive_sub_eq_zero_of_indicator_Icc hφ
    rw [hzero]
    change ¬ (1 * Metric.diam (id '' Set.Icc (0 : ℝ) 10) ^ (-(1 / 2 : ℝ)) * (10 - 19 / 2) ≤ 0)
    linarith

/-! ### Averaged Lipschitz estimate -/

/-- If `Ψ : ℝ → ℝ` satisfies `Ψ(0) = 0` and is concave on `[0, ∞)`, then the secant slope
`r ↦ Ψ(r) / r` is nonincreasing on `(0, ∞)`. -/
theorem lem_psi_avg_antitone {Ψ : ℝ → ℝ} (h0 : Ψ 0 = 0)
    (hconc : ConcaveOn ℝ (Set.Ici 0) Ψ) :
    AntitoneOn (fun r ↦ Ψ r / r) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hdiv_le : a / b ≤ 1 := (div_le_one hb).mpr hab
  have h := hconc.2 (le_rfl : (0 : ℝ) ≤ 0) hb.le
    (sub_nonneg.mpr hdiv_le) (div_nonneg ha.le hb.le) (by ring)
  simp only [smul_eq_mul, h0, mul_zero, zero_add] at h
  rw [div_mul_cancel₀ a hb.ne'] at h
  rw [div_le_div_iff₀ hb ha]
  have hmul := mul_le_mul_of_nonneg_left h hb.le
  have hcancel : b * (a / b * Ψ b) = a * Ψ b := by field_simp [hb.ne']
  linarith

private lemma lem_psi_avg_pos_of_le {Ψ : ℝ → ℝ} (h0 : Ψ 0 = 0)
    (hmono : MonotoneOn Ψ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) Ψ)
    {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    |Ψ a - Ψ b| ≤ min (Ψ a / a) (Ψ b / b) * |a - b| := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hanti : Ψ a / a ≤ Ψ b / b := lem_psi_avg_antitone h0 hconc hb ha hba
  rw [min_eq_left hanti, abs_of_nonneg (sub_nonneg.mpr (hmono hb.le ha.le hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)]
  have hcross : b * Ψ a ≤ a * Ψ b := by linarith [(div_le_div_iff₀ ha hb).mp hanti]
  have hmul : a * (Ψ a - Ψ b) ≤ Ψ a * (a - b) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

/-- Averaged Lipschitz estimate: for any odd function `Ψ : ℝ → ℝ` that is monotone and concave on
`[0, ∞)` (without requiring `C¹` regularity), every pair `a, b ∈ ℝ` with `0 < a * b` satisfies
`|Ψ(a) - Ψ(b)| ≤ min (Ψ(a) / a) (Ψ(b) / b) * |a - b|`. -/
theorem lem_psi_avg {Ψ : ℝ → ℝ} (hodd : ∀ r, Ψ (-r) = -Ψ r)
    (hmono : MonotoneOn Ψ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) Ψ)
    {a b : ℝ} (hab : 0 < a * b) :
    |Ψ a - Ψ b| ≤ min (Ψ a / a) (Ψ b / b) * |a - b| := by
  have h0 : Ψ 0 = 0 := eq_zero_of_odd hodd
  have hpos : ∀ u v : ℝ, 0 < u → 0 < v →
      |Ψ u - Ψ v| ≤ min (Ψ u / u) (Ψ v / v) * |u - v| := by
    intro u v hu hv
    rcases le_total v u with hvu | huv
    · exact lem_psi_avg_pos_of_le h0 hmono hconc hv hvu
    · rw [abs_sub_comm, min_comm, abs_sub_comm u v]
      exact lem_psi_avg_pos_of_le h0 hmono hconc hu huv
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hpos a b ha hb
  · have h := hpos (-a) (-b) (neg_pos.mpr ha) (neg_pos.mpr hb)
    have h1 : |Ψ (-a) - Ψ (-b)| = |Ψ a - Ψ b| := by
      rw [hodd, hodd, show -Ψ a - -Ψ b = -(Ψ a - Ψ b) by ring, abs_neg]
    have h2 : |(-a) - (-b)| = |a - b| := by
      rw [show -a - -b = -(a - b) by ring, abs_neg]
    have h3 : Ψ (-a) / (-a) = Ψ a / a := by rw [hodd, neg_div_neg_eq]
    have h4 : Ψ (-b) / (-b) = Ψ b / b := by rw [hodd, neg_div_neg_eq]
    rwa [h1, h2, h3, h4] at h

/-- Scale-threshold corollary of the averaged Lipschitz estimate: for any odd function `Ψ : ℝ → ℝ`
that is monotone and concave on `[0, ∞)`, if `0 ≤ a * b`, `0 < δ`, and `δ ≤ |a| ∨ δ ≤ |b|`, then
`|Ψ(a) - Ψ(b)| ≤ (Ψ(δ) / δ) * |a - b|` (including when `a = 0` or `b = 0`). -/
theorem lem_psi_avg_of_nonneg_mul {Ψ : ℝ → ℝ} (hodd : ∀ r, Ψ (-r) = -Ψ r)
    (hmono : MonotoneOn Ψ (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) Ψ)
    {a b δ : ℝ} (hab : 0 ≤ a * b) (hδ : 0 < δ) (hmax : δ ≤ |a| ∨ δ ≤ |b|) :
    |Ψ a - Ψ b| ≤ (Ψ δ / δ) * |a - b| := by
  have h0 : Ψ 0 = 0 := eq_zero_of_odd hodd
  have habs_eq : ∀ r : ℝ, |Ψ r| = Ψ |r| := by
    intro r
    rcases le_total 0 r with hr | hr
    · have hge : 0 ≤ Ψ r := by simpa [h0] using hmono (le_rfl : (0 : ℝ) ≤ 0) hr hr
      rw [abs_of_nonneg hr, abs_of_nonneg hge]
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hge : 0 ≤ Ψ (-r) := by simpa [h0] using hmono (le_rfl : (0 : ℝ) ≤ 0) hnr hnr
      have hle : Ψ r ≤ 0 := by rw [hodd] at hge; linarith
      rw [abs_of_nonpos hr, abs_of_nonpos hle, hodd]
  have hdiv_abs : ∀ r : ℝ, Ψ r / r = Ψ |r| / |r| := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, hodd, neg_div_neg_eq]
  have hzero_case : ∀ r : ℝ, δ ≤ |r| → |Ψ r| ≤ (Ψ δ / δ) * |r| := by
    intro r hr
    have hr_pos : 0 < |r| := lt_of_lt_of_le hδ hr
    rw [habs_eq, ← div_le_iff₀ hr_pos]
    exact lem_psi_avg_antitone h0 hconc hδ hr_pos hr
  by_cases ha0 : a = 0
  · subst ha0
    have hδb : δ ≤ |b| := hmax.elim (fun h ↦ by simp at h; linarith) id
    simpa [h0, abs_neg] using hzero_case b hδb
  · by_cases hb0 : b = 0
    · subst hb0
      have hδa : δ ≤ |a| := hmax.elim id (fun h ↦ by simp at h; linarith)
      simpa [h0] using hzero_case a hδa
    · have hab_pos : 0 < a * b := lt_of_le_of_ne hab (Ne.symm (mul_ne_zero ha0 hb0))
      have hmin : min (Ψ a / a) (Ψ b / b) ≤ Ψ δ / δ := by
        rcases hmax with hδa | hδb
        · refine le_trans (min_le_left _ _) ?_
          rw [hdiv_abs a]
          exact lem_psi_avg_antitone h0 hconc hδ (lt_of_lt_of_le hδ hδa) hδa
        · refine le_trans (min_le_right _ _) ?_
          rw [hdiv_abs b]
          exact lem_psi_avg_antitone h0 hconc hδ (lt_of_lt_of_le hδ hδb) hδb
      exact le_trans (lem_psi_avg hodd hmono hconc hab_pos)
        (mul_le_mul_of_nonneg_right hmin (abs_nonneg (a - b)))

end Papers.arxiv_2510_14123

end
