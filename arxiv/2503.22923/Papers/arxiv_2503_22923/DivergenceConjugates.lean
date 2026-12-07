module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_22923.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Support Restrictions and Convex Conjugates of Classical `f`-Divergences

Support-restriction properties of standard $f$-divergence ambiguity sets and closed-form
restricted Legendre–Fenchel conjugates and smoothness properties for the $\chi^2$-divergence,
Kullback–Leibler (KL) divergence, and smoothed CVaR divergence generators, following
`arXiv:2503.22923v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.ac_of_fDiv_le_ofReal`,
  `Papers.arxiv_2503_22923.measure_eq_zero_of_fDiv_le_ofReal`,
  `Papers.arxiv_2503_22923.fDiv_dro_obj_eq_bot_of_not_ac`: any finite $f$-divergence ball
  $\{\mathbb{Q} : D_f(\mathbb{Q} \mid \mathbb{P}) \le \rho\}$ forces $\mathbb{Q} \ll \mathbb{P}$
  and $\mathbb{Q}(S) = 0$ whenever $\mathbb{P}(S) = 0$, while for $\mathbb{Q} \not\ll \mathbb{P}$
  and $\lambda > 0$ the $f$-divergence-penalized DRO objective equals $-\infty$.
* `Papers.arxiv_2503_22923.chiSqGen`, `Papers.arxiv_2503_22923.chiSqConj`,
  `Papers.arxiv_2503_22923.chiSqConjDeriv`,
  `Papers.arxiv_2503_22923.fenchelConjNonneg_chiSqGen`,
  `Papers.arxiv_2503_22923.hasSmoothMonotoneConj_chiSqConj`: Pearson $\chi^2$ generator
  $f(t) = (t - 1)^2$, its exact restricted conjugate $f^*(v) = -1 + \frac{1}{4}(v + 2)_+^2$,
  and global $\frac{1}{2}$-smoothness (`HasSmoothMonotoneConj (1 / 2)`).
* `Papers.arxiv_2503_22923.halfChiSqGen`, `Papers.arxiv_2503_22923.halfChiSqConj`,
  `Papers.arxiv_2503_22923.fenchelConjNonneg_halfChiSqGen`,
  `Papers.arxiv_2503_22923.fenchelConjNonneg_halfChiSqGen_ne_chiSqConj`: half-scaled $\chi^2$
  generator $\frac{1}{2}(t - 1)^2$ and its exact restricted conjugate
  $-\frac{1}{2} + \frac{1}{2}(v + 1)_+^2$.
* `Papers.arxiv_2503_22923.klGen`, `Papers.arxiv_2503_22923.klConj`,
  `Papers.arxiv_2503_22923.fDiv_klGen`, `Papers.arxiv_2503_22923.fenchelConjNonneg_klGen`,
  `Papers.arxiv_2503_22923.abs_klConjDeriv_sub_le_of_le`: KL generator
  $f(t) = t \log t - t + 1$, equivalence with `InformationTheory.klDiv`, restricted conjugate
  $f^*(v) = e^v - 1$, and local $e^B$-smoothness on $(-\infty, B]$.
* `Papers.arxiv_2503_22923.smoothedCvarVal`, `Papers.arxiv_2503_22923.smoothedCvarExt`,
  `Papers.arxiv_2503_22923.smoothedCvarConj`, `Papers.arxiv_2503_22923.smoothedCvarConjDeriv`,
  `Papers.arxiv_2503_22923.fenchelConjugate_smoothedCvarExt`,
  `Papers.arxiv_2503_22923.hasSmoothMonotoneConj_smoothedCvarConj`: smoothed CVaR generator on
  $[0, \alpha^{-1})$ for $\alpha \in (0, 1)$, its exact Legendre–Fenchel conjugate
  $f^*(v) = \alpha^{-1} \log(1 - \alpha + \alpha e^v)$, and global $(4\alpha)^{-1}$-smoothness.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Examples `\ref{ex: 1}`, `\ref{ex: 2}` (support restriction of $f$-divergence balls and
  penalized DRO objectives): `ac_of_fDiv_le_ofReal`, `measure_eq_zero_of_fDiv_le_ofReal`,
  `fDiv_dro_obj_eq_bot_of_not_ac`.
* Remark following Assumption `\ref{assum1}` (L333–336) and Appendix Table `\ref{f expression}`
  (L1013–1029): `chiSqGen`, `chiSqConj`, `chiSqConjDeriv`, `fenchelConjNonneg_chiSqGen`,
  `hasSmoothMonotoneConj_chiSqConj`, `halfChiSqGen`, `halfChiSqConj`,
  `fenchelConjNonneg_halfChiSqGen`, `klGen`, `klConj`, `fDiv_klGen`, `fenchelConjNonneg_klGen`,
  `abs_klConjDeriv_sub_le_of_le`, `smoothedCvarVal`, `smoothedCvarExt`, `smoothedCvarConj`,
  `smoothedCvarConjDeriv`, `fenchelConjugate_smoothedCvarExt`,
  `hasSmoothMonotoneConj_smoothedCvarConj`.

## Formalization Notes

* Appendix Table `\ref{f expression}` (L1021) lists $f(t) = \frac{1}{2}(t - 1)^2$ alongside
  $f^*(t) = -1 + \frac{1}{4}(t + 2)_+^2$ (matching the Remark at L333). In fact,
  $-1 + \frac{1}{4}(t + 2)_+^2$ is the restricted conjugate of $f(t) = (t - 1)^2$
  (`fenchelConjNonneg_chiSqGen`), whereas the restricted conjugate of
  $\frac{1}{2}(t - 1)^2$ is $-\frac{1}{2} + \frac{1}{2}(t + 1)_+^2$
  (`fenchelConjNonneg_halfChiSqGen`, `fenchelConjNonneg_halfChiSqGen_ne_chiSqConj`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_22923

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal Topology RealInnerProductSpace

/-! ### Support restriction of `f`-divergence ambiguity sets -/

section SupportRestriction

/-- Any measure `Q` within a finite `f`-divergence ball `D_f(Q ∣ P) ≤ ENNReal.ofReal ρ` is
absolutely continuous with respect to the nominal measure `P`. -/
theorem ac_of_fDiv_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {Q P : Measure Ω}
    {f : ℝ → ℝ} {ρ : ℝ} (h : fDiv f Q P ≤ ENNReal.ofReal ρ) : Q ≪ P := by
  by_contra hnot
  rw [fDiv_of_not_ac f hnot] at h
  exact (h.trans_lt ENNReal.ofReal_lt_top).false

/-- If `D_f(Q ∣ P) ≤ ENNReal.ofReal ρ` and `P` assigns zero mass to `S`, then `Q` also assigns
zero mass to `S`. -/
theorem measure_eq_zero_of_fDiv_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {Q P : Measure Ω}
    {f : ℝ → ℝ} {ρ : ℝ} (h : fDiv f Q P ≤ ENNReal.ofReal ρ) {S : Set Ω} (hP : P S = 0) :
    Q S = 0 :=
  ac_of_fDiv_le_ofReal h hP

/-- For any positive penalty parameter `lam > 0`, if `Q` is not absolutely continuous with
respect to `P`, the `f`-divergence-regularized DRO objective `E_Q[ℓ(x; ·)] - λ D_f(Q ∣ P)`
collapses to `⊥`. -/
theorem fDiv_dro_obj_eq_bot_of_not_ac {E Ω : Type*} [MeasurableSpace Ω] {Q P : Measure Ω}
    {lam : ℝ} {ell : E → Ω → ℝ} {f : ℝ → ℝ} {x : E} (hlam : 0 < lam) (hac : ¬ Q ≪ P) :
    ((∫ ξ, ell x ξ ∂Q : ℝ) : EReal) - (lam : EReal) * (fDiv f Q P : EReal) = ⊥ := by
  rw [fDiv_of_not_ac f hac, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam),
    EReal.sub_top]

end SupportRestriction

/-! ### `χ²`-divergence generator, restricted conjugates, and `(1/2)`-smoothness -/

section ChiSquared

/-- Pearson `χ²`-divergence generator `f(t) = (t - 1)^2`. -/
def chiSqGen (t : ℝ) : ℝ := (t - 1) ^ 2

/-- Unapplied definitional unfolding of `chiSqGen`. -/
theorem chiSqGen_def : chiSqGen = fun t ↦ (t - 1) ^ 2 := by rfl

@[simp]
theorem chiSqGen_apply (t : ℝ) : chiSqGen t = (t - 1) ^ 2 := by rfl

/-- Restricted Legendre–Fenchel conjugate `f*(t) = -1 + (1/4) * max (t + 2) 0 ^ 2` of
`chiSqGen` over `[0, ∞)`. -/
def chiSqConj (t : ℝ) : ℝ := -1 + (1 / 4 : ℝ) * max (t + 2) 0 ^ 2

/-- Unapplied definitional unfolding of `chiSqConj`. -/
theorem chiSqConj_def : chiSqConj = fun t ↦ -1 + (1 / 4 : ℝ) * max (t + 2) 0 ^ 2 := by rfl

@[simp]
theorem chiSqConj_apply (t : ℝ) : chiSqConj t = -1 + (1 / 4 : ℝ) * max (t + 2) 0 ^ 2 := by rfl

/-- Derivative `(f*)'(t) = (1/2) * max (t + 2) 0` of `chiSqConj`. -/
def chiSqConjDeriv (t : ℝ) : ℝ := (1 / 2 : ℝ) * max (t + 2) 0

/-- Unapplied definitional unfolding of `chiSqConjDeriv`. -/
theorem chiSqConjDeriv_def : chiSqConjDeriv = fun t ↦ (1 / 2 : ℝ) * max (t + 2) 0 := by rfl

@[simp]
theorem chiSqConjDeriv_apply (t : ℝ) : chiSqConjDeriv t = (1 / 2 : ℝ) * max (t + 2) 0 := by rfl

/-- Half-scaled `χ²`-divergence generator `(1/2) * (t - 1)^2`. -/
def halfChiSqGen (t : ℝ) : ℝ := (1 / 2 : ℝ) * (t - 1) ^ 2

/-- Unapplied definitional unfolding of `halfChiSqGen`. -/
theorem halfChiSqGen_def : halfChiSqGen = fun t ↦ (1 / 2 : ℝ) * (t - 1) ^ 2 := by rfl

@[simp]
theorem halfChiSqGen_apply (t : ℝ) : halfChiSqGen t = (1 / 2 : ℝ) * (t - 1) ^ 2 := by rfl

/-- Restricted Legendre–Fenchel conjugate `-(1/2) + (1/2) * max (t + 1) 0 ^ 2` of
`halfChiSqGen` over `[0, ∞)`. -/
def halfChiSqConj (t : ℝ) : ℝ := -(1 / 2 : ℝ) + (1 / 2 : ℝ) * max (t + 1) 0 ^ 2

/-- Unapplied definitional unfolding of `halfChiSqConj`. -/
theorem halfChiSqConj_def :
    halfChiSqConj = fun t ↦ -(1 / 2 : ℝ) + (1 / 2 : ℝ) * max (t + 1) 0 ^ 2 := by rfl

@[simp]
theorem halfChiSqConj_apply (t : ℝ) :
    halfChiSqConj t = -(1 / 2 : ℝ) + (1 / 2 : ℝ) * max (t + 1) 0 ^ 2 := by rfl

/-- `chiSqGen` is convex on `[0, ∞)`. -/
theorem convexOn_chiSqGen : ConvexOn ℝ (Set.Ici 0) chiSqGen := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [chiSqGen_apply, smul_eq_mul]
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
  simp only [smul_eq_mul] at h
  rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linarith] at h

/-- `chiSqGen` vanishes at `1`. -/
theorem chiSqGen_one : chiSqGen 1 = 0 := by simp

/-- `chiSqGen` is right-continuous at `0`. -/
theorem tendsto_chiSqGen_zero : Tendsto chiSqGen (𝓝[>] 0) (𝓝 (chiSqGen 0)) := by
  rw [chiSqGen_def]
  exact (((continuous_id.sub continuous_const).pow 2).tendsto 0).mono_left nhdsWithin_le_nhds

/-- For probability measures `μ` and `ν`, the `f`-divergence generated by `chiSqGen` coincides
with `InformationTheory.chiSqDiv`. -/
theorem fDiv_chiSqGen {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fDiv chiSqGen μ ν = chiSqDiv μ ν := by
  rw [chiSqGen_def]
  exact fDiv_sub_one_sq μ ν

/-- The restricted Legendre–Fenchel conjugate of `chiSqGen` over `[0, ∞)` is `chiSqConj`. -/
theorem fenchelConjNonneg_chiSqGen (v : ℝ) :
    fenchelConjNonneg chiSqGen v = (chiSqConj v : EReal) := by
  rw [fenchelConjNonneg_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun r ↦ EReal.coe_le_coe_iff.mpr ?_
    have hr : 0 ≤ r.1 := r.2
    simp only [chiSqGen_apply, chiSqConj_apply]
    rcases max_cases (v + 2) 0 with ⟨hm, hv⟩ | ⟨hm, hv⟩ <;> rw [hm]
    · nlinarith [sq_nonneg (r.1 - (v + 2) / 2)]
    · nlinarith [sq_nonneg r.1]
  · let rStar : Set.Ici (0 : ℝ) := ⟨max ((v + 2) / 2) 0, le_max_right _ _⟩
    refine le_iSup_of_le rStar (EReal.coe_le_coe_iff.mpr ?_)
    simp only [rStar, chiSqGen_apply, chiSqConj_apply]
    rcases max_cases (v + 2) 0 with ⟨hm1, hv⟩ | ⟨hm1, hv⟩
    · have hm2 : max ((v + 2) / 2) 0 = (v + 2) / 2 := max_eq_left (by linarith)
      rw [hm1, hm2]
      ring_nf
      exact le_rfl
    · have hm2 : max ((v + 2) / 2) 0 = 0 := max_eq_right (by linarith)
      rw [hm1, hm2]
      norm_num

/-- The restricted Legendre–Fenchel conjugate of `halfChiSqGen` over `[0, ∞)` equals
`halfChiSqConj`. -/
theorem fenchelConjNonneg_halfChiSqGen (v : ℝ) :
    fenchelConjNonneg halfChiSqGen v = (halfChiSqConj v : EReal) := by
  rw [fenchelConjNonneg_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun r ↦ EReal.coe_le_coe_iff.mpr ?_
    have hr : 0 ≤ r.1 := r.2
    simp only [halfChiSqGen_apply, halfChiSqConj_apply]
    rcases max_cases (v + 1) 0 with ⟨hm, hv⟩ | ⟨hm, hv⟩ <;> rw [hm]
    · nlinarith [sq_nonneg (r.1 - (v + 1))]
    · nlinarith [sq_nonneg r.1]
  · let rStar : Set.Ici (0 : ℝ) := ⟨max (v + 1) 0, le_max_right _ _⟩
    refine le_iSup_of_le rStar (EReal.coe_le_coe_iff.mpr ?_)
    simp only [rStar, halfChiSqGen_apply, halfChiSqConj_apply]
    rcases max_cases (v + 1) 0 with ⟨hm, hv⟩ | ⟨hm, hv⟩ <;> rw [hm]
    · ring_nf
      exact le_rfl
    · norm_num

/-- At `v = -2`, the restricted conjugate of `halfChiSqGen` equals `-1/2` rather than
`chiSqConj (-2) = -1`. -/
theorem fenchelConjNonneg_halfChiSqGen_ne_chiSqConj :
    fenchelConjNonneg halfChiSqGen (-2) ≠ (chiSqConj (-2) : EReal) := by
  rw [fenchelConjNonneg_halfChiSqGen]
  intro h
  have hreal : halfChiSqConj (-2) = chiSqConj (-2) := EReal.coe_eq_coe_iff.mp h
  norm_num [halfChiSqConj_apply, chiSqConj_apply] at hreal

private lemma chiSqConj_bregman_bounds (u y : ℝ) :
    0 ≤ chiSqConj y - chiSqConj u - chiSqConjDeriv u * (y - u) ∧
      chiSqConj y - chiSqConj u - chiSqConjDeriv u * (y - u) ≤ (1 / 4 : ℝ) * (y - u) ^ 2 := by
  simp only [chiSqConj_apply, chiSqConjDeriv_apply]
  rcases max_cases (y + 2) 0 with ⟨hy, hy0⟩ | ⟨hy, hy0⟩ <;>
    rcases max_cases (u + 2) 0 with ⟨hu, hu0⟩ | ⟨hu, hu0⟩ <;>
    rw [hy, hu]
  · constructor <;> nlinarith [sq_nonneg (y - u)]
  · constructor <;> nlinarith [sq_nonneg (y + 2), sq_nonneg (u + 2)]
  · constructor <;> nlinarith [sq_nonneg (y + 2), sq_nonneg (u + 2)]
  · constructor <;> nlinarith [sq_nonneg (y - u)]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases max_cases a 0 with ⟨ha, ha0⟩ | ⟨ha, ha0⟩ <;>
    rcases max_cases b 0 with ⟨hb, hb0⟩ | ⟨hb, hb0⟩ <;>
    rw [ha, hb, abs_le] <;>
    exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)],
      by linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]⟩

/-- `chiSqConj` has derivative `chiSqConjDeriv u` at every `u : ℝ`. -/
theorem hasDerivAt_chiSqConj (u : ℝ) : HasDerivAt chiSqConj (chiSqConjDeriv u) u := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun y : ℝ ↦ (1 / 4 : ℝ) * |y - u|) (fun _ ↦ by positivity)
    (fun y ↦ ?_) ?_
  · simp only [smul_eq_mul, Real.norm_eq_abs]
    rcases eq_or_ne y u with rfl | hne
    · simp
    · have hpos : 0 < |y - u| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hb := chiSqConj_bregman_bounds u y
      rw [mul_comm (y - u) (chiSqConjDeriv u), abs_of_nonneg hb.1]
      calc
        |y - u|⁻¹ * (chiSqConj y - chiSqConj u - chiSqConjDeriv u * (y - u))
          ≤ |y - u|⁻¹ * ((1 / 4 : ℝ) * |y - u| ^ 2) := by
            gcongr
            rw [sq_abs]
            exact hb.2
        _ = (1 / 4 : ℝ) * |y - u| := by
            field_simp [hpos.ne']
  · have hcont : Continuous (fun y : ℝ ↦ (1 / 4 : ℝ) * |y - u|) := by fun_prop
    simpa using hcont.tendsto u

/-- `chiSqConj` is convex, `C^1`, monotone-derivative, and `(1/2)`-smooth on `ℝ`. -/
theorem hasSmoothMonotoneConj_chiSqConj :
    HasSmoothMonotoneConj (1 / 2) chiSqConj chiSqConjDeriv := by
  rw [hasSmoothMonotoneConj_iff]
  refine ⟨by norm_num, ?_, hasDerivAt_chiSqConj, ?_, ?_⟩
  · refine Monotone.convexOn_univ_of_deriv (fun u ↦ (hasDerivAt_chiSqConj u).differentiableAt) ?_
    have hderiv_eq : deriv chiSqConj = chiSqConjDeriv :=
      funext fun u ↦ (hasDerivAt_chiSqConj u).deriv
    rw [hderiv_eq]
    intro u v huv
    simp only [chiSqConjDeriv_apply]
    gcongr
  · intro u v
    simp only [chiSqConjDeriv_apply, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h := abs_max_zero_sub_le (u + 2) (v + 2)
    have hsub : (u + 2) - (v + 2) = u - v := by ring
    rw [hsub] at h
    linarith
  · intro u
    simp only [chiSqConjDeriv_apply]
    positivity

end ChiSquared

/-! ### KL-divergence generator, restricted conjugate, and local smoothness -/

section KullbackLeibler

/-- Kullback–Leibler divergence generator `f(t) = t * log t - t + 1` (with `f(0) = 1` under
`Real.log 0 = 0`). -/
def klGen (t : ℝ) : ℝ := t * Real.log t - t + 1

/-- Unapplied definitional unfolding of `klGen`. -/
theorem klGen_def : klGen = fun t ↦ t * Real.log t - t + 1 := by rfl

@[simp]
theorem klGen_apply (t : ℝ) : klGen t = t * Real.log t - t + 1 := by rfl

/-- Restricted Legendre–Fenchel conjugate `f*(t) = exp t - 1` of `klGen` over `[0, ∞)`. -/
def klConj (t : ℝ) : ℝ := Real.exp t - 1

/-- Unapplied definitional unfolding of `klConj`. -/
theorem klConj_def : klConj = fun t ↦ Real.exp t - 1 := by rfl

@[simp]
theorem klConj_apply (t : ℝ) : klConj t = Real.exp t - 1 := by rfl

/-- `klGen` is convex on `[0, ∞)`. -/
theorem convexOn_klGen : ConvexOn ℝ (Set.Ici 0) klGen := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hml := Real.convexOn_mul_log.2 hx hy ha hb hab
  simp only [klGen_apply, smul_eq_mul] at hml ⊢
  linarith

/-- `klGen` vanishes at `1`. -/
theorem klGen_one : klGen 1 = 0 := by simp

/-- `klGen` is right-continuous at `0`. -/
theorem tendsto_klGen_zero : Tendsto klGen (𝓝[>] 0) (𝓝 (klGen 0)) := by
  rw [klGen_def]
  have hcont : Continuous (fun t : ℝ ↦ t * Real.log t - t + 1) :=
    (Real.continuous_mul_log.sub continuous_id).add continuous_const
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma klGen_nonneg_of_pos {t : ℝ} (ht : 0 < t) : 0 ≤ klGen t := by
  simp only [klGen_apply]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlog
  have hmul : t * (-Real.log t) ≤ t * (t⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hlog ht.le
  have hts : t * (t⁻¹ - 1) = 1 - t := by
    rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one]
  linarith

/-- For probability measures `μ` and `ν`, the `f`-divergence generated by `klGen` coincides with
`InformationTheory.klDiv`. -/
theorem fDiv_klGen {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fDiv klGen μ ν = klDiv μ ν := by
  rw [← fDiv_mul_log μ ν]
  by_cases hμν : μ ≪ ν
  · have hcvx1 : ConvexOn ℝ (Set.Ioi 0) klGen :=
      convexOn_klGen.subset Ioi_subset_Ici_self (convex_Ioi 0)
    have hcvx2 : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) :=
      Real.convexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi 0)
    have ha1 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ klGen t := by
      intro t ht
      simpa using klGen_nonneg_of_pos ht
    have ha2 : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ t * Real.log t := by
      intro t ht
      have h := klGen_nonneg_of_pos ht
      simp only [klGen_apply] at h
      linarith
    rw [fDiv_eq_lintegral_of_subgrad hcvx1 klGen_one ha1 hμν,
      fDiv_eq_lintegral_of_subgrad hcvx2 (by simp) ha2 hμν]
    have hshift : fDivShifted klGen 0 = fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 := by
      ext t
      simp only [fDivShifted_def, klGen_apply]
      have hfun : ∀ s : ℝ, s * Real.log s - s + 1 - 0 * (s - 1) =
          s * Real.log s - 1 * (s - 1) := fun s ↦ by ring
      simp_rw [hfun]
    rw [hshift]
  · rw [fDiv_of_not_ac _ hμν, fDiv_of_not_ac _ hμν]

/-- The restricted Legendre–Fenchel conjugate of `klGen` over `[0, ∞)` is `klConj`. -/
theorem fenchelConjNonneg_klGen (v : ℝ) :
    fenchelConjNonneg klGen v = (klConj v : EReal) := by
  rw [fenchelConjNonneg_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun r ↦ EReal.coe_le_coe_iff.mpr ?_
    simp only [klGen_apply, klConj_apply]
    rcases eq_or_lt_of_le r.2 with hr0 | hrpos
    · rw [← hr0]
      simp [ (Real.exp_pos v).le ]
    · have hexp := Real.add_one_le_exp (v - Real.log r.1)
      rw [Real.exp_sub, Real.exp_log hrpos] at hexp
      have hmul : r.1 * (v - Real.log r.1 + 1) ≤ r.1 * (Real.exp v / r.1) :=
        mul_le_mul_of_nonneg_left hexp hrpos.le
      rw [mul_div_cancel₀ _ hrpos.ne'] at hmul
      linarith
  · let rStar : Set.Ici (0 : ℝ) := ⟨Real.exp v, (Real.exp_pos v).le⟩
    refine le_iSup_of_le rStar (EReal.coe_le_coe_iff.mpr ?_)
    simp only [rStar, klGen_apply, klConj_apply, Real.log_exp]
    linarith

/-- `klConj` has derivative `Real.exp t` at every `t : ℝ`. -/
theorem hasDerivAt_klConj (t : ℝ) : HasDerivAt klConj (Real.exp t) t := by
  rw [klConj_def]
  simpa using (Real.hasDerivAt_exp t).sub_const 1

/-- `klConj` is convex on `ℝ`. -/
theorem convexOn_klConj : ConvexOn ℝ univ klConj := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hexp := convexOn_exp.2 hx hy ha hb hab
  simp only [klConj_apply, smul_eq_mul] at hexp ⊢
  linarith

/-- Local `Real.exp B`-Lipschitz continuity of the derivative `Real.exp` of `klConj` on any
upper-bounded domain `(-∞, B]`. -/
theorem abs_klConjDeriv_sub_le_of_le {B u v : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have hd : ∀ x ∈ Set.Iic B, HasDerivWithinAt Real.exp (Real.exp x) (Set.Iic B) x :=
    fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Iic B, ‖Real.exp x‖ ≤ Real.exp B := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Iic B) hv hu

end KullbackLeibler

/-! ### Smoothed CVaR generator, conjugate, and global `(4α)⁻¹`-smoothness -/

section SmoothedCVaR

/-- Finite-domain formula for the smoothed CVaR generator:
`t * log t + ((1 - α * t) / α) * log ((1 - α * t) / (1 - α))`. -/
def smoothedCvarVal (α t : ℝ) : ℝ :=
  t * Real.log t + ((1 - α * t) / α) * Real.log ((1 - α * t) / (1 - α))

/-- Unapplied definitional unfolding of `smoothedCvarVal`. -/
theorem smoothedCvarVal_def (α : ℝ) :
    smoothedCvarVal α =
      fun t ↦ t * Real.log t + ((1 - α * t) / α) * Real.log ((1 - α * t) / (1 - α)) := by rfl

@[simp]
theorem smoothedCvarVal_apply (α t : ℝ) :
    smoothedCvarVal α t =
      t * Real.log t + ((1 - α * t) / α) * Real.log ((1 - α * t) / (1 - α)) := by rfl

/-- Extended-real smoothed CVaR generator equal to `smoothedCvarVal α t` on `[0, α⁻¹)` and `⊤`
outside `[0, α⁻¹)`. -/
def smoothedCvarExt (α t : ℝ) : EReal :=
  if 0 ≤ t ∧ t < α⁻¹ then (smoothedCvarVal α t : EReal) else ⊤

/-- Definitional unfolding of `smoothedCvarExt`. -/
theorem smoothedCvarExt_def (α t : ℝ) :
    smoothedCvarExt α t =
      if 0 ≤ t ∧ t < α⁻¹ then (smoothedCvarVal α t : EReal) else ⊤ := by rfl

@[simp]
theorem smoothedCvarExt_of_mem {α t : ℝ} (ht : 0 ≤ t ∧ t < α⁻¹) :
    smoothedCvarExt α t = (smoothedCvarVal α t : EReal) := by
  rw [smoothedCvarExt_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]

@[simp]
theorem smoothedCvarExt_of_not_mem {α t : ℝ} (ht : ¬ (0 ≤ t ∧ t < α⁻¹)) :
    smoothedCvarExt α t = ⊤ := by
  rw [smoothedCvarExt_def, ite_eq_right_iff.mpr fun h ↦ (ht h).elim]

/-- Legendre–Fenchel conjugate `f*(t) = α⁻¹ * log (1 - α + α * exp t)` of `smoothedCvarExt α`. -/
def smoothedCvarConj (α t : ℝ) : ℝ :=
  α⁻¹ * Real.log (1 - α + α * Real.exp t)

/-- Unapplied definitional unfolding of `smoothedCvarConj`. -/
theorem smoothedCvarConj_def (α : ℝ) :
    smoothedCvarConj α = fun t ↦ α⁻¹ * Real.log (1 - α + α * Real.exp t) := by rfl

@[simp]
theorem smoothedCvarConj_apply (α t : ℝ) :
    smoothedCvarConj α t = α⁻¹ * Real.log (1 - α + α * Real.exp t) := by rfl

/-- Derivative `(f*)'(t) = exp t / (1 - α + α * exp t)` of `smoothedCvarConj α`. -/
def smoothedCvarConjDeriv (α t : ℝ) : ℝ :=
  Real.exp t / (1 - α + α * Real.exp t)

/-- Unapplied definitional unfolding of `smoothedCvarConjDeriv`. -/
theorem smoothedCvarConjDeriv_def (α : ℝ) :
    smoothedCvarConjDeriv α = fun t ↦ Real.exp t / (1 - α + α * Real.exp t) := by rfl

@[simp]
theorem smoothedCvarConjDeriv_apply (α t : ℝ) :
    smoothedCvarConjDeriv α t = Real.exp t / (1 - α + α * Real.exp t) := by rfl

/-- `smoothedCvarVal α` vanishes at `1`. -/
theorem smoothedCvarVal_one (α : ℝ) : smoothedCvarVal α 1 = 0 := by simp

/-- For `α ∈ (0, 1)`, `smoothedCvarExt α` vanishes at `1`. -/
theorem smoothedCvarExt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    smoothedCvarExt α 1 = 0 := by
  have h1 : (1 : ℝ) < α⁻¹ := one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩
  rw [smoothedCvarExt_of_mem ⟨ zero_le_one, h1 ⟩, smoothedCvarVal_one, EReal.coe_zero]

/-- For `α ∈ (0, 1)`, the Legendre–Fenchel conjugate of `smoothedCvarExt α` is
`smoothedCvarConj α`. -/
theorem fenchelConjugate_smoothedCvarExt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (v : ℝ) :
    fenchelConjugate (innerₗ ℝ) (smoothedCvarExt α) v = (smoothedCvarConj α v : EReal) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set Z : ℝ := 1 - α + α * Real.exp v
  have hZ : 0 < Z := by positivity
  apply le_antisymm
  · rw [fenchelConjugate_apply]
    refine iSup_le fun r ↦ ?_
    by_cases hr : 0 ≤ r ∧ r < α⁻¹
    · rw [smoothedCvarExt_of_mem hr, innerₗ_apply_apply, real_inner_eq_re_inner,
        RCLike.inner_apply, conj_trivial, RCLike.re_to_real, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      simp only [smoothedCvarConj_apply]
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · simp only [smoothedCvarVal_apply, mul_zero, zero_mul, zero_add, sub_zero, one_div,
          Real.log_inv]
        have hZge : 1 - α ≤ Z := by
          simp only [Z]
          linarith [mul_pos hα0 (Real.exp_pos v)]
        have hle := Real.log_le_log h1α hZge
        have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
        have hmul := mul_le_mul_of_nonneg_left hle hinv
        linarith
      · have hαr : α * r < 1 := by
          calc
            α * r < α * α⁻¹ := mul_lt_mul_of_pos_left hr.2 hα0
            _ = 1 := mul_inv_cancel₀ hα0.ne'
        have h1αr : 0 < 1 - α * r := sub_pos.mpr hαr
        set w : ℝ := (1 - α * r) / (1 - α)
        have hw : 0 < w := div_pos h1αr h1α
        set u₁ : ℝ := Real.exp v * Z⁻¹ * r⁻¹
        set u₂ : ℝ := Z⁻¹ * w⁻¹
        have hu₁ : 0 < u₁ := by positivity
        have hu₂ : 0 < u₂ := by positivity
        have hlog₁ : Real.log u₁ = v - Real.log Z - Real.log r := by
          simp only [u₁]
          rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero v) (inv_ne_zero hZ.ne'))
              (inv_ne_zero hrpos.ne'),
            Real.log_mul (Real.exp_ne_zero v) (inv_ne_zero hZ.ne'),
            Real.log_exp, Real.log_inv, Real.log_inv]
          ring
        have hlog₂ : Real.log u₂ = -Real.log Z - Real.log w := by
          simp only [u₂]
          rw [Real.log_mul (inv_ne_zero hZ.ne') (inv_ne_zero hw.ne'),
            Real.log_inv, Real.log_inv]
          ring
        have hkl₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₁)
          (mul_pos hα0 hrpos).le
        have hkl₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₂) h1αr.le
        have hsum : α * r * (u₁ - 1) + (1 - α * r) * (u₂ - 1) = 0 := by
          simp only [u₁, u₂, w]
          have hZdef : 1 - α + α * Real.exp v = Z := rfl
          field_simp [hZ.ne', hrpos.ne', h1α.ne', h1αr.ne']
          linarith
        have hineq : α * r * (v - Real.log Z - Real.log r) +
            (1 - α * r) * (-Real.log Z - Real.log w) ≤ 0 := by
          rw [← hlog₁, ← hlog₂]
          linarith
        have hident : α * (v * r - smoothedCvarVal α r) - Real.log Z =
            α * r * (v - Real.log Z - Real.log r) +
              (1 - α * r) * (-Real.log Z - Real.log w) := by
          simp only [smoothedCvarVal_apply]
          change α * (v * r - (r * Real.log r + (1 - α * r) / α * Real.log w)) - Real.log Z = _
          field_simp [hα0.ne']
          ring
        have hleα : α * (v * r - smoothedCvarVal α r) ≤ Real.log Z := by linarith
        have hdiv := mul_le_mul_of_nonneg_left hleα (inv_nonneg.mpr hα0.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at hdiv
    · rw [smoothedCvarExt_of_not_mem hr]
      simp
  · set rStar : ℝ := Real.exp v / Z
    have hr0 : 0 < rStar := div_pos (Real.exp_pos v) hZ
    have hrα : α * rStar < 1 := by
      simp only [rStar]
      rw [← mul_div_assoc, div_lt_one hZ]
      simp only [Z]
      linarith
    have hrmem : 0 ≤ rStar ∧ rStar < α⁻¹ := by
      refine ⟨hr0.le, ?_⟩
      calc
        rStar = α⁻¹ * (α * rStar) := by rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
        _ < α⁻¹ * 1 := mul_lt_mul_of_pos_left hrα (inv_pos.mpr hα0)
        _ = α⁻¹ := mul_one _
    refine le_trans ?_ (sub_le_fenchelConjugate (B := innerₗ ℝ) (smoothedCvarExt α) rStar v)
    rw [smoothedCvarExt_of_mem hrmem, innerₗ_apply_apply, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    simp only [smoothedCvarVal_apply, smoothedCvarConj_apply]
    have h1m : 1 - α * rStar = (1 - α) / Z := by
      simp only [rStar]
      have hZdef : 1 - α + α * Real.exp v = Z := rfl
      field_simp [hZ.ne']
      linarith
    have hw : (1 - α * rStar) / (1 - α) = Z⁻¹ := by
      rw [h1m]
      field_simp [h1α.ne', hZ.ne']
    have hlogr : Real.log rStar = v - Real.log Z := by
      simp only [rStar]
      rw [Real.log_div (Real.exp_ne_zero v) hZ.ne', Real.log_exp]
    rw [hw, Real.log_inv, h1m, hlogr]
    have hZdef : 1 - α + α * Real.exp v = Z := rfl
    change α⁻¹ * Real.log Z ≤
      v * (Real.exp v / Z) -
        (Real.exp v / Z * (v - Real.log Z) + (1 - α) / Z / α * -Real.log Z)
    have heq : v * (Real.exp v / Z) -
        (Real.exp v / Z * (v - Real.log Z) + (1 - α) / Z / α * -Real.log Z) =
        α⁻¹ * Real.log Z := by
      field_simp [hZ.ne', hα0.ne']
      linarith
    exact heq.ge

/-- For `α ∈ (0, 1)`, `smoothedCvarConj α` has derivative `smoothedCvarConjDeriv α u` at `u`. -/
theorem hasDerivAt_smoothedCvarConj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ) :
    HasDerivAt (smoothedCvarConj α) (smoothedCvarConjDeriv α u) u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hZ : 0 < 1 - α + α * Real.exp u := by positivity
  have hdZ : HasDerivAt (fun t ↦ 1 - α + α * Real.exp t) (α * Real.exp u) u := by
    simpa using ((Real.hasDerivAt_exp u).const_mul α).const_add (1 - α)
  have hd := (hdZ.log hZ.ne').const_mul α⁻¹
  rw [smoothedCvarConj_def]
  refine hd.congr_deriv ?_
  simp only [smoothedCvarConjDeriv_apply]
  field_simp [hα0.ne', hZ.ne']

private lemma hasDerivAt_smoothedCvarConjDeriv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ) :
    HasDerivAt (smoothedCvarConjDeriv α)
      ((1 - α) * Real.exp u / (1 - α + α * Real.exp u) ^ 2) u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hZ : 0 < 1 - α + α * Real.exp u := by positivity
  have hdZ : HasDerivAt (fun t ↦ 1 - α + α * Real.exp t) (α * Real.exp u) u := by
    simpa using ((Real.hasDerivAt_exp u).const_mul α).const_add (1 - α)
  have hd := (Real.hasDerivAt_exp u).div hdZ hZ.ne'
  rw [smoothedCvarConjDeriv_def]
  refine hd.congr_deriv ?_
  ring

private lemma smoothedCvarConjDeriv_deriv_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ) :
    0 ≤ (1 - α) * Real.exp u / (1 - α + α * Real.exp u) ^ 2 ∧
      (1 - α) * Real.exp u / (1 - α + α * Real.exp u) ^ 2 ≤ (4 * α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hZ : 0 < 1 - α + α * Real.exp u := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hZ), inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 4 * α)]
  nlinarith [sq_nonneg (1 - α - α * Real.exp u)]

/-- For `α ∈ (0, 1)`, `smoothedCvarConj α` is convex, `C^1`, monotone-derivative, and
`(4 * α)⁻¹`-smooth on `ℝ`. -/
theorem hasSmoothMonotoneConj_smoothedCvarConj {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSmoothMonotoneConj (4 * α)⁻¹ (smoothedCvarConj α) (smoothedCvarConjDeriv α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set d₂ : ℝ → ℝ := fun u ↦ (1 - α) * Real.exp u / (1 - α + α * Real.exp u) ^ 2
  have hd₁ : ∀ u, HasDerivAt (smoothedCvarConj α) (smoothedCvarConjDeriv α u) u :=
    hasDerivAt_smoothedCvarConj hα0 hα1
  have hd₂ : ∀ u, HasDerivAt (smoothedCvarConjDeriv α) (d₂ u) u :=
    hasDerivAt_smoothedCvarConjDeriv hα0 hα1
  have hmono : Monotone (smoothedCvarConjDeriv α) := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hd₂ u).differentiableAt) fun u ↦ ?_
    rw [(hd₂ u).deriv]
    exact (smoothedCvarConjDeriv_deriv_bounds hα0 hα1 u).1
  rw [hasSmoothMonotoneConj_iff]
  refine ⟨by positivity, ?_, hd₁, ?_, ?_⟩
  · refine Monotone.convexOn_univ_of_deriv (fun u ↦ (hd₁ u).differentiableAt) ?_
    have hderiv_eq : deriv (smoothedCvarConj α) = smoothedCvarConjDeriv α :=
      funext fun u ↦ (hd₁ u).deriv
    rwa [hderiv_eq]
  · intro u v
    have hd_within : ∀ x ∈ (univ : Set ℝ),
        HasDerivWithinAt (smoothedCvarConjDeriv α) (d₂ x) univ x :=
      fun x _ ↦ (hd₂ x).hasDerivWithinAt
    have hb_within : ∀ x ∈ (univ : Set ℝ), ‖d₂ x‖ ≤ (4 * α)⁻¹ := by
      intro x _
      have hb := smoothedCvarConjDeriv_deriv_bounds hα0 hα1 x
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_within hb_within convex_univ
        (mem_univ v) (mem_univ u)
  · intro u
    simp only [smoothedCvarConjDeriv_apply]
    have hZ : 0 < 1 - α + α * Real.exp u := by positivity
    positivity

end SmoothedCVaR

end Papers.arxiv_2503_22923
