module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_15118.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic $SEI_sI_aR$–$B$ Well-Posedness, Positivity, and Boundedness

Establishes global forward-in-time existence, uniqueness, orthant invariance, strict coordinate
positivity preservation, variation-of-constants population and environmental bounds, and uniform
norm boundedness for the deterministic six-compartment cattle HPAI system under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_15118.IsOdeSolution`: global nonnegative trajectory predicate on
  $[0, \infty)$ for `odeDrift p` starting at `x₀`, with `isOdeSolution_def`,
  `isOdeSolution_iff`, and `IsOdeSolution.hasDerivAt`.
* `Papers.arxiv_2512_15118.hasDerivWithinAt_totalPop_of_isOdeSolution`,
  `Papers.arxiv_2512_15118.hasDerivAt_totalPop_of_isOdeSolution`: exact total cattle balance law
  $\frac{d}{dt} N(t) = \Lambda - \mu N(t) - d (I_s(t) + I_a(t))$.
* `Papers.arxiv_2512_15118.exists_baselineRates_host_drift_ne_symptomatic_only`: explicit witness
  on `baselineRates` demonstrating the omitted $-d I_a$ term in the paper's intermediate host sum
  while confirming that the comparison upper bound $\le \Lambda - \mu N$ still holds.
* `Papers.arxiv_2512_15118.totalPop_le_of_isOdeSolution`,
  `Papers.arxiv_2512_15118.envLoad_le_of_isOdeSolution`,
  `Papers.arxiv_2512_15118.norm_le_of_isOdeSolution`: variation-of-constants and uniform-in-time
  bounds on total cattle $N(t)$, environmental pathogen load $B(t)$, and Euclidean norm $\|x(t)\|$.
* `Papers.arxiv_2512_15118.exists_isOdeSolution`,
  `Papers.arxiv_2512_15118.isOdeSolution_eq_on_Ici`,
  `Papers.arxiv_2512_15118.existsUnique_isOdeSolution`: global existence, uniqueness on
  $[0, \infty)$, and orthant forward invariance assuming only `NonnegRates p` and `0 < p.K`.
* `Papers.arxiv_2512_15118.coord_pos_of_isOdeSolution`,
  `Papers.arxiv_2512_15118.recovered_eq_of_isOdeSolution`,
  `Papers.arxiv_2512_15118.exists_isOdeSolution_baselineRates`: strict positivity preservation
  for any initially positive compartment, exact variation-of-constants representation for $R(t)$,
  and instantiation on `baselineRates`.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`):
  * Lines 161–175 (Eq. (1), initial conditions, total cattle $N(t)$):
    `IsOdeSolution`, `exists_isOdeSolution`, `isOdeSolution_eq_on_Ici`,
    `existsUnique_isOdeSolution`.
  * Lines 335–337 (strict positivity of compartments and variation-of-constants nonnegativity of
    $R_t$): `coord_pos_of_isOdeSolution`, `recovered_eq_of_isOdeSolution`,
    `recovered_integral_nonneg_of_isOdeSolution`.
  * Lines 341–374 (total host balance and variation-of-constants bounds for $N_t$ and $B_t$):
    `hasDerivWithinAt_totalPop_of_isOdeSolution`, `hasDerivAt_totalPop_of_isOdeSolution`,
    `totalPop_le_of_isOdeSolution`, `envLoad_le_of_isOdeSolution`, `norm_le_of_isOdeSolution`.

## Formalization Notes

* `main.tex` (`arXiv:2512.15118v1`, lines 346 and 351): when
  summing the five host equations, the displayed identity writes $\Lambda - \mu N_t - d I_{s,t}$,
  omitting the asymptomatic disease-mortality term $-d I_{a,t}$ present in Eq. (1)
  (line 166), Figure 1 (line 217), and Eq. (3) (line 279). Theorem
  `exists_baselineRates_host_drift_ne_symptomatic_only` exhibits an explicit nonnegative state on
  `baselineRates` where the exact host drift sum is strictly smaller than
  $\Lambda - \mu N - d I_s$, while the subsequent differential inequality $\le \Lambda - \mu N_t$
  (line 352) and all resulting bounds remain valid.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ## Deterministic ODE Trajectory Predicate and Coordinate Calculus -/

/-- Global forward-in-time nonnegative trajectory solving the deterministic $SEI_sI_aR$–$B$
ordinary differential equation on $[0, \infty)$ with initial state `x₀`. -/
structure IsOdeSolution (p : EpidemiologicalRates) (x₀ : EuclideanSpace ℝ (Fin 6))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) : Prop where
  /-- Initial state at $t = 0$. -/
  init : x 0 = x₀
  /-- Continuity of the trajectory on $[0, \infty)$. -/
  continuousOn : ContinuousOn x (Ici 0)
  /-- Forward invariance of the nonnegative orthant $\mathbb{R}_+^6$ on $[0, \infty)$. -/
  mem_nonnegOrthant : ∀ t ∈ Ici 0, x t ∈ ODE.nonnegOrthant (Fin 6)
  /-- Right-sided / interior time derivative along $[0, \infty)$ equals `odeDrift p (x t)`. -/
  hasDerivWithinAt : ∀ t ∈ Ici 0, HasDerivWithinAt x (odeDrift p (x t)) (Ici 0) t

@[simp, grind =]
theorem isOdeSolution_iff (p : EpidemiologicalRates) (x₀ : EuclideanSpace ℝ (Fin 6))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    IsOdeSolution p x₀ x ↔
      x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
        (∀ t, 0 ≤ t → x t ∈ ODE.nonnegOrthant (Fin 6)) ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt x (odeDrift p (x t)) (Ici 0) t :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem isOdeSolution_def (p : EpidemiologicalRates) (x₀ : EuclideanSpace ℝ (Fin 6))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    IsOdeSolution p x₀ x =
      (x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧
        (∀ t ∈ Ici 0, x t ∈ ODE.nonnegOrthant (Fin 6)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (odeDrift p (x t)) (Ici 0) t) :=
  propext (isOdeSolution_iff p x₀ x)

/-- At every strictly positive time `0 < t`, an `IsOdeSolution` has an unrestricted two-sided
time derivative `HasDerivAt x (odeDrift p (x t)) t` since `Ici 0 ∈ 𝓝 t`. -/
theorem IsOdeSolution.hasDerivAt {p : EpidemiologicalRates} {x₀ : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (odeDrift p (x t)) t :=
  (hx.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Every coordinate of an `IsOdeSolution` is nonnegative for all `t ≥ 0`. -/
theorem IsOdeSolution.coord_nonneg {p : EpidemiologicalRates} {x₀ : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 6) : 0 ≤ x t i :=
  ODE.mem_nonnegOrthant_iff.mp (hx.mem_nonnegOrthant t ht) i

/-- Continuity of the `i`-th compartment trajectory on `[0, ∞)`. -/
theorem IsOdeSolution.continuousOn_coord {p : EpidemiologicalRates}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) (i : Fin 6) :
    ContinuousOn (fun t ↦ x t i) (Ici 0) :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx.continuousOn

/-- Within-`[0, ∞)` derivative of the `i`-th compartment trajectory at any `t ≥ 0`. -/
theorem IsOdeSolution.hasDerivWithinAt_coord {p : EpidemiologicalRates}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : t ∈ Ici 0) (i : Fin 6) :
    HasDerivWithinAt (fun s ↦ x s i) (odeDrift p (x t) i) (Ici 0) t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ x)
    (EuclideanSpace.proj i (odeDrift p (x t))) (Ici 0) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt t ht)

/-- Two-sided derivative of the `i`-th compartment trajectory at any `0 < t`. -/
theorem IsOdeSolution.hasDerivAt_coord {p : EpidemiologicalRates}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 < t) (i : Fin 6) :
    HasDerivAt (fun s ↦ x s i) (odeDrift p (x t) i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i (odeDrift p (x t))) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)

private lemma continuousOn_totalPop {y : ℝ → EuclideanSpace ℝ (Fin 6)} {s : Set ℝ}
    (hy : ContinuousOn y s) : ContinuousOn (fun t ↦ totalPop (y t)) s := by
  have hc (i : Fin 6) : ContinuousOn (fun t ↦ y t i) s :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hy
  have hfun : (fun t ↦ totalPop (y t)) = fun t ↦ y t 0 + y t 1 + y t 2 + y t 3 + y t 4 := by
    ext t; exact totalPop_apply (y t)
  rw [hfun]
  exact ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)

private lemma hasDerivWithinAt_totalPop {y : ℝ → EuclideanSpace ℝ (Fin 6)}
    {y' : EuclideanSpace ℝ (Fin 6)} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun r ↦ totalPop (y r)) (y' 0 + y' 1 + y' 2 + y' 3 + y' 4) s t := by
  have hc (i : Fin 6) : HasDerivWithinAt (fun r ↦ y r i) (y' i) s t := by
    change HasDerivWithinAt (EuclideanSpace.proj i ∘ y) (EuclideanSpace.proj i y') s t
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hy
  have h5 : HasDerivWithinAt (fun r ↦ y r 0 + y r 1 + y r 2 + y r 3 + y r 4)
      (y' 0 + y' 1 + y' 2 + y' 3 + y' 4) s t :=
    ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)
  have hfun : (fun r ↦ totalPop (y r)) = fun r ↦ y r 0 + y r 1 + y r 2 + y r 3 + y r 4 := by
    ext r; exact totalPop_apply (y r)
  rw [hfun]; exact h5

/-- Core scalar comparison principle: if `f' s + c * f s ≤ 0` on `Ioo 0 T`, then
`s ↦ e^{c s} f s` is antitone on `Icc 0 T`, giving `f t ≤ f 0 * e^{-c t}`. -/
private lemma le_mul_exp_of_deriv_add_mul_nonpos {f f' : ℝ → ℝ} {c T : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s)
    (hf_ineq : ∀ s ∈ Ioo 0 T, f' s + c * f s ≤ 0) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 * Real.exp (-c * t) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * f s
  have hexp : ContinuousOn (fun s ↦ Real.exp (c * s)) (Icc 0 t) := by fun_prop
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hexp.mul (hf_cont.mono (Icc_subset_Icc_right ht.2))
  have hg_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt g (Real.exp (c * s) * c * f s + Real.exp (c * s) * f' s)
        (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd_lin : HasDerivAt (fun r ↦ c * r) c s := by simpa using (hasDerivAt_id s).const_mul c
    exact (((Real.hasDerivAt_exp (c * s)).comp s hd_lin).mul
      (hf_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivWithinAt
  have hg_np : ∀ s ∈ interior (Icc 0 t),
      Real.exp (c * s) * c * f s + Real.exp (c * s) * f' s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hrew : Real.exp (c * s) * c * f s + Real.exp (c * s) * f' s =
        Real.exp (c * s) * (f' s + c * f s) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (hf_ineq s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hg_cont hg_deriv hg_np
  have hmul := mul_le_mul_of_nonneg_left (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
    (Real.exp_nonneg (-c * t))
  have hcancel : Real.exp (-c * t) * (Real.exp (c * t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0] at hmul
  change Real.exp (-c * t) * (Real.exp (c * t) * f t) ≤ Real.exp (-c * t) * f 0 at hmul
  rw [hcancel, mul_comm] at hmul
  exact hmul

/-! ## Host Population Balance, Erratum Counterexample, and Variation-of-Constants Bounds -/

/-- Exact total-cattle differential balance along `[0, ∞)`:
$\frac{d}{dt} N(t) = \Lambda - \mu N(t) - d (I_s(t) + I_a(t))$. -/
theorem hasDerivWithinAt_totalPop_of_isOdeSolution {p : EpidemiologicalRates}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun s ↦ totalPop (x s))
      (p.Lambda - p.mu * totalPop (x t) - p.d * (x t idxIs + x t idxIa)) (Ici 0) t := by
  have h := hasDerivWithinAt_totalPop (hx.hasDerivWithinAt t ht)
  rwa [sum_host_odeDrift p (x t)] at h

/-- Exact two-sided total-cattle derivative for `0 < t`:
$\frac{d}{dt} N(t) = \Lambda - \mu N(t) - d (I_s(t) + I_a(t))$. -/
theorem hasDerivAt_totalPop_of_isOdeSolution {p : EpidemiologicalRates}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ totalPop (x s))
      (p.Lambda - p.mu * totalPop (x t) - p.d * (x t idxIs + x t idxIa)) t :=
  (hasDerivWithinAt_totalPop_of_isOdeSolution hx ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Explicit nonnegative herd state on `baselineRates` (where `NonnegRates baselineRates` holds
and all parameters are strictly positive) demonstrating that the sum of the five host drift
components is strictly less than $\Lambda - \mu N - d I_s$ whenever $I_a > 0$, while the upper
bound $\le \Lambda - \mu N$ continues to hold. -/
theorem exists_baselineRates_host_drift_ne_symptomatic_only :
    ∃ x₀ ∈ ODE.nonnegOrthant (Fin 6),
      0 < totalPop x₀ ∧
        odeDrift baselineRates x₀ 0 + odeDrift baselineRates x₀ 1 +
            odeDrift baselineRates x₀ 2 + odeDrift baselineRates x₀ 3 +
            odeDrift baselineRates x₀ 4 <
          baselineRates.Lambda - baselineRates.mu * totalPop x₀ -
            baselineRates.d * x₀ idxIs ∧
        odeDrift baselineRates x₀ 0 + odeDrift baselineRates x₀ 1 +
            odeDrift baselineRates x₀ 2 + odeDrift baselineRates x₀ 3 +
            odeDrift baselineRates x₀ 4 ≤
          baselineRates.Lambda - baselineRates.mu * totalPop x₀ := by
  let x₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![3000, 10, 10, 10, 0, 10]
  refine ⟨x₀, ?_, ?_, ?_, ?_⟩
  · rw [ODE.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> norm_num [x₀]
  · norm_num [x₀, totalPop_apply]
  · rw [sum_host_odeDrift]
    change _ < baselineRates.Lambda - baselineRates.mu * totalPop x₀ - baselineRates.d * x₀ 2
    norm_num [x₀, totalPop_apply]
  · rw [sum_host_odeDrift]; norm_num [x₀, totalPop_apply]

/-- Variation-of-constants comparison principle for `f' ≤ A - c * f` with `c > 0` on `[0, ∞)`. -/
private lemma scalar_linear_ode_le {f f' : ℝ → ℝ} {A c : ℝ} (hc : 0 < c)
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv : ∀ s > 0, HasDerivAt f (f' s) s)
    (hf_ineq : ∀ s > 0, f' s ≤ A - c * f s) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-c * t) + (A / c) * (1 - Real.exp (-c * t)) ∧
      f t ≤ max (f 0) (A / c) := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hshift := le_mul_exp_of_deriv_add_mul_nonpos (f := fun s ↦ f s - A / c) (c := c) (T := t)
    ((hf_cont.mono Icc_subset_Ici_self).sub continuousOn_const)
    (fun s hs ↦ (hf_deriv s hs.1).sub_const (A / c))
    (fun s hs ↦ by
      have hrew : f' s + c * (f s - A / c) = f' s - (A - c * f s) := by field_simp; ring
      rw [hrew]; exact sub_nonpos.mpr (hf_ineq s hs.1))
    t ⟨ht, le_rfl⟩
  have hbound1 : f t ≤ f 0 * Real.exp (-c * t) + (A / c) * (1 - Real.exp (-c * t)) := by linarith
  refine ⟨hbound1, hbound1.trans ?_⟩
  have h1_sub_nn : 0 ≤ 1 - Real.exp (-c * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  calc f 0 * Real.exp (-c * t) + (A / c) * (1 - Real.exp (-c * t))
      ≤ max (f 0) (A / c) * Real.exp (-c * t) +
          max (f 0) (A / c) * (1 - Real.exp (-c * t)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1_sub_nn)
    _ = max (f 0) (A / c) := by ring

/-- Variation-of-constants and uniform upper bounds for the total live cattle population $N(t)$
along any `IsOdeSolution` when `NonnegRates p` and `0 < p.mu`. -/
theorem totalPop_le_of_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    totalPop (x t) ≤
        totalPop x₀ * Real.exp (-p.mu * t) +
          (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * t)) ∧
      totalPop (x t) ≤ max (totalPop x₀) (p.Lambda / p.mu) := by
  have hres := scalar_linear_ode_le (A := p.Lambda) hmu (continuousOn_totalPop hx.continuousOn)
    (fun s hs ↦ hasDerivAt_totalPop_of_isOdeSolution hx hs)
    (fun s hs ↦ by
      have hd_nn : 0 ≤ p.d * (x s idxIs + x s idxIa) :=
        mul_nonneg hp.d_nonneg
          (add_nonneg (hx.coord_nonneg hs.le idxIs) (hx.coord_nonneg hs.le idxIa))
      linarith)
    ht
  simpa only [hx.init] using hres

/-- Variation-of-constants and uniform upper bounds for the environmental pathogen load $B(t)$
along any `IsOdeSolution` when `NonnegRates p`, `0 < p.mu`, and `0 < p.epsilon`. -/
theorem envLoad_le_of_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (heps : 0 < p.epsilon) {x₀ : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t idxB ≤
        x₀ idxB * Real.exp (-p.epsilon * t) +
          (max p.omegaS p.omegaA * max (totalPop x₀) (p.Lambda / p.mu) / p.epsilon) *
            (1 - Real.exp (-p.epsilon * t)) ∧
      x t idxB ≤
        max (x₀ idxB)
          (max p.omegaS p.omegaA * max (totalPop x₀) (p.Lambda / p.mu) / p.epsilon) := by
  let M_N : ℝ := max (totalPop x₀) (p.Lambda / p.mu)
  let ω_max : ℝ := max p.omegaS p.omegaA
  have hω_nn : 0 ≤ ω_max := hp.omegaS_nonneg.trans (le_max_left _ _)
  have hres := scalar_linear_ode_le (A := ω_max * M_N) heps (hx.continuousOn_coord idxB)
    (fun s hs ↦ hx.hasDerivAt_coord hs idxB)
    (fun s hs ↦ by
      have hx2 := hx.coord_nonneg hs.le 2; have hx3 := hx.coord_nonneg hs.le 3
      have hIsIa_le_N : x s 2 + x s 3 ≤ totalPop (x s) := by
        rw [totalPop_apply]
        linarith [hx.coord_nonneg hs.le 0, hx.coord_nonneg hs.le 1, hx.coord_nonneg hs.le 4]
      have hN_le : totalPop (x s) ≤ M_N := (totalPop_le_of_isOdeSolution hp hmu hx hs.le).2
      have hshed : p.omegaS * x s 2 + p.omegaA * x s 3 ≤ ω_max * M_N := by
        calc p.omegaS * x s 2 + p.omegaA * x s 3
            ≤ ω_max * x s 2 + ω_max * x s 3 :=
              add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx2)
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hx3)
          _ = ω_max * (x s 2 + x s 3) := by ring
          _ ≤ ω_max * M_N := mul_le_mul_of_nonneg_left (hIsIa_le_N.trans hN_le) hω_nn
      change odeDrift p (x s) 5 ≤ ω_max * M_N - p.epsilon * x s 5
      rw [odeDrift_apply_B]; linarith)
    ht
  have hx0B : x 0 idxB = x₀ idxB := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z idxB) hx.init
  simpa only [hx0B, M_N, ω_max] using hres

/-- Uniform-in-time Euclidean norm bound along any `IsOdeSolution` when `NonnegRates p`,
`0 < p.mu`, and `0 < p.epsilon`. -/
theorem norm_le_of_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hmu : 0 < p.mu) (heps : 0 < p.epsilon) {x₀ : EuclideanSpace ℝ (Fin 6)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} (hx : IsOdeSolution p x₀ x) :
    ∃ M ≥ 0, ∀ t ≥ 0, ‖x t‖ ≤ M := by
  let M_N : ℝ := max (totalPop x₀) (p.Lambda / p.mu)
  let M_B : ℝ := max (x₀ idxB) (max p.omegaS p.omegaA * M_N / p.epsilon)
  let C : ℝ := M_N + M_B
  have hMN_nn : 0 ≤ M_N := (div_nonneg hp.Lambda_nonneg hmu.le).trans (le_max_right _ _)
  have hMB_nn : 0 ≤ M_B :=
    (by rw [← hx.init]; exact hx.coord_nonneg le_rfl idxB : 0 ≤ x₀ idxB).trans (le_max_left _ _)
  have hC_nn : 0 ≤ C := add_nonneg hMN_nn hMB_nn
  refine ⟨Real.sqrt 6 * C, by positivity, fun t ht ↦ ?_⟩
  have hN : totalPop (x t) ≤ M_N := (totalPop_le_of_isOdeSolution hp hmu hx ht).2
  have hB : x t idxB ≤ M_B := (envLoad_le_of_isOdeSolution hp hmu heps hx ht).2
  have hcoord (i : Fin 6) : ‖x t i‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.coord_nonneg ht i)]
    have hx0 := hx.coord_nonneg ht 0; have hx1 := hx.coord_nonneg ht 1
    have hx2 := hx.coord_nonneg ht 2; have hx3 := hx.coord_nonneg ht 3
    have hx4 := hx.coord_nonneg ht 4; have hN_eq := totalPop_apply (x t)
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 6, ‖x t i‖ ^ 2 ≤ 6 * C ^ 2 := by
    calc ∑ i : Fin 6, ‖x t i‖ ^ 2
        ≤ ∑ _i : Fin 6, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = 6 * C ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin 6, ‖x t i‖ ^ 2)
      ≤ Real.sqrt (6 * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 6 * C := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hC_nn]

/-! ## Global Existence, Uniqueness, and Forward Invariance on `[0, ∞)` -/

private lemma le_add_mul_of_deriv_le_const {f f' : ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s)
    (hf_le : ∀ s ∈ Ioo 0 T, f' s ≤ C) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 + C * T := by
  intro t ht
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun r ↦ f r - C * r) (f' s - C) s :=
    (hf_deriv s hs).sub (by simpa using (hasDerivAt_id s).const_mul C)
  have h := le_mul_exp_of_deriv_add_mul_nonpos (f := fun r ↦ f r - C * r) (c := 0)
    (hf_cont.sub (continuousOn_const.mul continuousOn_id)) hd
    (fun s hs ↦ by linarith [hf_le s hs]) t ht
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_zero, sub_zero, mul_one] at h
  linarith [mul_le_mul_of_nonneg_left ht.2 hC]

/-- Uniqueness of nonnegative `odeDrift` trajectories on any compact interval `[0, T]` via
compactness-induced hypercube clamping and `ODE.norm_sol_sub_le_of_perturbed`. -/
private lemma eqOn_Icc_of_ode_on_Icc {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 6)}
    {x y : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx_0 : x 0 = x₀)
    (hx_orth : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 6))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (odeDrift p (x t)) t)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy_0 : y 0 = x₀)
    (hy_orth : ∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin 6))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (odeDrift p (y t)) t) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let R' : ℝ := max 0 (max Mx My)
  have hR' : 0 ≤ R' := le_max_left 0 _
  have hbox_of {z : ℝ → EuclideanSpace ℝ (Fin 6)} {Mz : ℝ} (hMz_le : Mz ≤ R')
      (hz_orth : ∀ t ∈ Icc 0 T, z t ∈ ODE.nonnegOrthant (Fin 6))
      (hMz : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ Mz) :
      ∀ t ∈ Icc 0 T, z t ∈ ODE.boxCube (Fin 6) 0 R' := by
    intro t ht
    rw [ODE.mem_boxCube_iff]
    intro i
    refine ⟨ODE.mem_nonnegOrthant_iff.mp (hz_orth t ht) i, ?_⟩
    have hi : z t i ≤ ‖z t‖ := (le_abs_self (z t i)).trans
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z t) i)
    exact hi.trans ((hMz t ht).trans hMz_le)
  have hx_box := hbox_of ((le_max_left Mx My).trans (le_max_right 0 _)) hx_orth hMx
  have hy_box := hbox_of ((le_max_right Mx My).trans (le_max_right 0 _)) hy_orth hMy
  obtain ⟨L, hL⟩ := lipschitzWith_truncatedOdeDrift hp hK hR'
  intro t ht
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ truncatedOdeDrift p hR') (v₂ := fun _ ↦ truncatedOdeDrift p hR')
    (s := fun _ ↦ univ) (L := L) (δ := 0) hx_cont
    (fun s hs ↦ by
      rw [truncatedOdeDrift_eq_odeDrift hR' (hx_box s (Ioo_subset_Icc_self hs))]
      exact hx_deriv s hs)
    (fun _ _ ↦ mem_univ _) hy_cont
    (fun s hs ↦ by
      rw [truncatedOdeDrift_eq_odeDrift hR' (hy_box s (Ioo_subset_Icc_self hs))]
      exact hy_deriv s hs)
    (fun _ _ ↦ mem_univ _) (fun _ _ u _ w _ ↦ hL.norm_sub_le u w) (fun _ _ ↦ by simp) t ht
  rw [hx_0, hy_0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Any two `IsOdeSolution` trajectories with the same initial state coincide on `[0, ∞)`
assuming only `NonnegRates p` and `0 < p.K`. -/
theorem isOdeSolution_eq_on_Ici {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x y : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) (hy : IsOdeSolution p x₀ y) :
    ∀ t ≥ 0, x t = y t := by
  intro _ ht
  exact eqOn_Icc_of_ode_on_Icc hp hK
    (hx.continuousOn.mono Icc_subset_Ici_self) hx.init
    (fun s hs ↦ hx.mem_nonnegOrthant s hs.1) (fun _ hs ↦ hx.hasDerivAt hs.1)
    (hy.continuousOn.mono Icc_subset_Ici_self) hy.init
    (fun s hs ↦ hy.mem_nonnegOrthant s hs.1) (fun _ hs ↦ hy.hasDerivAt hs.1)
    ⟨ht, le_rfl⟩

/-- Existence of a nonnegative `odeDrift` solution on any compact interval `[0, T]` (`T ≥ 0`)
without requiring `0 < p.mu` or `0 < p.epsilon`. -/
private lemma exists_ode_on_Icc {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 6),
      ContinuousOn y (Icc 0 T) ∧ y 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin 6)) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt y (odeDrift p (y t)) (Icc 0 T) t) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt y (odeDrift p (y t)) t := by
  let M₁ : ℝ := totalPop x₀ + p.Lambda * T
  let ω_max : ℝ := max p.omegaS p.omegaA
  let R_T : ℝ := M₁ + (x₀ idxB + ω_max * M₁ * T) + 1
  have hM₁_nn : 0 ≤ M₁ := add_nonneg (totalPop_nonneg hx₀) (mul_nonneg hp.Lambda_nonneg hT)
  have hB0_nn : 0 ≤ x₀ idxB := ODE.mem_nonnegOrthant_iff.mp hx₀ idxB
  have hω_nn : 0 ≤ ω_max := hp.omegaS_nonneg.trans (le_max_left _ _)
  have hR_T : 0 ≤ R_T := by positivity
  obtain ⟨L, hL⟩ := lipschitzWith_truncatedOdeDrift hp hK hR_T
  obtain ⟨y, hy_cont, hy_0, hy_dIcc, hy_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ truncatedOdeDrift p hR_T) hT
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ hL) x₀
  have hy_orth : ∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin 6) :=
    ODE.mem_nonnegOrthant_of_inward hy_cont hy_dIoo (hy_0 ▸ hx₀)
      (fun _ _ z w ↦ hL.norm_sub_le z w)
      (fun _ _ z _ i hzi ↦ by
        rw [truncatedOdeDrift_apply]
        have hu_box := ODE.clampCube_mem_boxCube hR_T z
        have hu_orth : ODE.clampCube hR_T z ∈ ODE.nonnegOrthant (Fin 6) :=
          ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (ODE.mem_boxCube_iff.mp hu_box j).1
        exact odeDrift_inward hp hK hu_orth i (ODE.clampCube_apply_eq_left_of_le hR_T hzi.le))
  have hy_N_le : ∀ t ∈ Icc 0 T, totalPop (y t) ≤ M₁ := by
    have hdN (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun r ↦ totalPop (y r))
        (p.Lambda - p.mu * totalPop (ODE.clampCube hR_T (y s)) -
          p.d * (ODE.clampCube hR_T (y s) 2 + ODE.clampCube hR_T (y s) 3)) s := by
      have h := (hasDerivWithinAt_totalPop (hy_dIoo s hs).hasDerivWithinAt).hasDerivAt univ_mem
      simp only [truncatedOdeDrift_apply, sum_host_odeDrift] at h
      exact h
    have hle := le_add_mul_of_deriv_le_const hp.Lambda_nonneg (continuousOn_totalPop hy_cont) hdN
      (fun s _ ↦ by
        have hu := ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR_T (y s))
        have hu_orth : ODE.clampCube hR_T (y s) ∈ ODE.nonnegOrthant (Fin 6) :=
          ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (hu j).1
        nlinarith [totalPop_nonneg hu_orth, (hu 2).1, (hu 3).1, hp.mu_nonneg, hp.d_nonneg])
    simpa only [hy_0, M₁] using hle
  have hy_host_le_RT (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 6) (hi : i ≠ 5) : y t i ≤ R_T := by
    have horth := ODE.mem_nonnegOrthant_iff.mp (hy_orth t ht)
    have h0 := horth 0; have h1 := horth 1; have h2 := horth 2
    have h3 := horth 3; have h4 := horth 4
    have hN := hy_N_le t ht; rw [totalPop_apply] at hN
    have hM₁_le_RT : M₁ ≤ R_T := by
      dsimp [R_T]; linarith [mul_nonneg (mul_nonneg hω_nn hM₁_nn) hT]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | linarith | exact absurd rfl hi
  have hy_B_le : ∀ t ∈ Icc 0 T, y t 5 ≤ x₀ idxB + ω_max * M₁ * T := by
    have hdB (s : ℝ) (hs : s ∈ Ioo 0 T) :
        HasDerivAt (fun r ↦ y r 5) (odeDrift p (ODE.clampCube hR_T (y s)) 5) s := by
      rw [← truncatedOdeDrift_apply]
      change HasDerivAt (EuclideanSpace.proj (5 : Fin 6) ∘ y)
        (EuclideanSpace.proj (5 : Fin 6) (truncatedOdeDrift p hR_T (y s))) s
      exact (EuclideanSpace.proj (5 : Fin 6)).hasFDerivAt.comp_hasDerivAt s (hy_dIoo s hs)
    have hle := le_add_mul_of_deriv_le_const (f := fun r ↦ y r 5) (mul_nonneg hω_nn hM₁_nn)
      ((EuclideanSpace.proj (5 : Fin 6)).continuous.comp_continuousOn hy_cont) hdB
      (fun s hs ↦ by
        have hs_Icc := Ioo_subset_Icc_self hs
        have horth := ODE.mem_nonnegOrthant_iff.mp (hy_orth s hs_Icc)
        have hu2 : ODE.clampCube hR_T (y s) 2 = y s 2 := by
          rw [ODE.clampCube_apply,
            Set.projIcc_of_mem hR_T ⟨horth 2, hy_host_le_RT s hs_Icc 2 (by decide)⟩]
        have hu3 : ODE.clampCube hR_T (y s) 3 = y s 3 := by
          rw [ODE.clampCube_apply,
            Set.projIcc_of_mem hR_T ⟨horth 3, hy_host_le_RT s hs_Icc 3 (by decide)⟩]
        have hu5_nn : 0 ≤ ODE.clampCube hR_T (y s) 5 :=
          (ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube hR_T (y s)) 5).1
        have h23_le : y s 2 + y s 3 ≤ M₁ := by
          have hN := hy_N_le s hs_Icc; rw [totalPop_apply] at hN
          linarith [horth 0, horth 1, horth 4]
        rw [odeDrift_apply_B, hu2, hu3]
        have hshed : p.omegaS * y s 2 + p.omegaA * y s 3 ≤ ω_max * M₁ := by
          calc p.omegaS * y s 2 + p.omegaA * y s 3
              ≤ ω_max * y s 2 + ω_max * y s 3 :=
                add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (horth 2))
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (horth 3))
            _ = ω_max * (y s 2 + y s 3) := by ring
            _ ≤ ω_max * M₁ := mul_le_mul_of_nonneg_left h23_le hω_nn
        nlinarith [hp.epsilon_nonneg])
    have hy05 : y 0 5 = x₀ idxB := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 5) hy_0
    simpa only [hy05] using hle
  have hy_box : ∀ t ∈ Icc 0 T, y t ∈ ODE.boxCube (Fin 6) 0 R_T := by
    intro t ht
    rw [ODE.mem_boxCube_iff]
    intro i
    refine ⟨ODE.mem_nonnegOrthant_iff.mp (hy_orth t ht) i, ?_⟩
    by_cases hi : i = 5
    · subst hi; have hB := hy_B_le t ht; dsimp [R_T]; linarith
    · exact hy_host_le_RT t ht i hi
  refine ⟨y, hy_cont, hy_0, hy_orth, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← truncatedOdeDrift_eq_odeDrift hR_T (hy_box t ht)]; exact hy_dIcc t ht
  · rw [← truncatedOdeDrift_eq_odeDrift hR_T (hy_box t (Ioo_subset_Icc_self ht))]
    exact hy_dIoo t ht

/-- Global existence of a nonnegative `IsOdeSolution` on `[0, ∞)` for every initial state
`x₀ ∈ ODE.nonnegOrthant (Fin 6)`, assuming only `NonnegRates p` and `0 < p.K`. -/
theorem exists_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6), IsOdeSolution p x₀ x := by
  have hEx (n : ℕ) := exists_ode_on_Icc hp hK hx₀ (T := (n : ℝ) + 2) (by positivity)
  let sol : ℕ → ℝ → EuclideanSpace ℝ (Fin 6) := fun n ↦ (hEx n).choose
  have hsol (n : ℕ) := (hEx n).choose_spec
  let x : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ if t < 0 then x₀ else sol ⌊t⌋₊ t
  have hx_eq_sol (N : ℕ) : EqOn x (sol N) (Icc 0 ((N : ℝ) + 1)) := by
    intro s hs
    dsimp [x]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.1)]
    let m : ℕ := ⌊s⌋₊
    let M : ℝ := min ((m : ℝ) + 2) ((N : ℝ) + 2)
    have hs_M : s ∈ Icc 0 M :=
      ⟨hs.1, le_min (by linarith [Nat.lt_floor_add_one s]) (by linarith [hs.2])⟩
    have hM_le_m : Icc 0 M ⊆ Icc 0 ((m : ℝ) + 2) := Icc_subset_Icc_right (min_le_left _ _)
    have hM_le_N : Icc 0 M ⊆ Icc 0 ((N : ℝ) + 2) := Icc_subset_Icc_right (min_le_right _ _)
    have hM_Ioo_m : Ioo 0 M ⊆ Ioo 0 ((m : ℝ) + 2) := Ioo_subset_Ioo_right (min_le_left _ _)
    have hM_Ioo_N : Ioo 0 M ⊆ Ioo 0 ((N : ℝ) + 2) := Ioo_subset_Ioo_right (min_le_right _ _)
    exact eqOn_Icc_of_ode_on_Icc hp hK
      ((hsol m).1.mono hM_le_m) (hsol m).2.1
      (fun r hr ↦ (hsol m).2.2.1 r (hM_le_m hr)) (fun r hr ↦ (hsol m).2.2.2.2 r (hM_Ioo_m hr))
      ((hsol N).1.mono hM_le_N) (hsol N).2.1
      (fun r hr ↦ (hsol N).2.2.1 r (hM_le_N hr)) (fun r hr ↦ (hsol N).2.2.2.2 r (hM_Ioo_N hr))
      hs_M
  have hx_ev (t : ℝ) :
      x =ᶠ[𝓝[Ici 0] t] sol ⌊t⌋₊ ∧ Icc 0 ((⌊t⌋₊ : ℝ) + 2) ∈ 𝓝[Ici 0] t := by
    have ht1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht2 : t < (⌊t⌋₊ : ℝ) + 2 := by linarith
    refine ⟨?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht1)] with s hs0 hs1
      exact hx_eq_sol ⌊t⌋₊ ⟨hs0, hs1.le⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht2)] with s hs0 hs2
      exact ⟨hs0, hs2.le⟩
  refine ⟨x, (hx_eq_sol 0 ⟨le_rfl, by norm_num⟩).trans (hsol 0).2.1, ?_, ?_, ?_⟩
  · intro t ht
    have ht_mem : t ∈ Icc 0 ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
    exact (((hsol ⌊t⌋₊).1 t ht_mem).mono_of_mem_nhdsWithin (hx_ev t).2).congr_of_eventuallyEq
      (hx_ev t).1 (hx_eq_sol ⌊t⌋₊ ⟨ht, (Nat.lt_floor_add_one t).le⟩)
  · intro t ht
    rw [hx_eq_sol ⌊t⌋₊ ⟨ht, (Nat.lt_floor_add_one t).le⟩]
    exact (hsol ⌊t⌋₊).2.2.1 t ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
  · intro t ht
    have ht_mem : t ∈ Icc 0 ((⌊t⌋₊ : ℝ) + 2) := ⟨ht, by linarith [Nat.lt_floor_add_one t]⟩
    have hxt : x t = sol ⌊t⌋₊ t := hx_eq_sol ⌊t⌋₊ ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hxt]
    exact (((hsol ⌊t⌋₊).2.2.2.1 t ht_mem).mono_of_mem_nhdsWithin
      (hx_ev t).2).congr_of_eventuallyEq (hx_ev t).1 hxt

/-- Global existence and uniqueness of the deterministic $SEI_sI_aR$–$B$ trajectory (normalized to
`x₀` for `t < 0`) under `NonnegRates p`, `0 < p.K`, and `x₀ ∈ ODE.nonnegOrthant (Fin 6)`. -/
theorem existsUnique_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃! x_res : {x : ℝ → EuclideanSpace ℝ (Fin 6) // ∀ t < 0, x t = x₀},
      IsOdeSolution p x₀ x_res.1 := by
  obtain ⟨y, hy⟩ := exists_isOdeSolution hp hK hx₀
  let x : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ if t < 0 then x₀ else y t
  have hx_eq_y : EqOn x y (Ici 0) := fun t ht ↦
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht)
  have hx_sol : IsOdeSolution p x₀ x :=
    ⟨(hx_eq_y (le_rfl : (0 : ℝ) ∈ Ici 0)).trans hy.init,
      hy.continuousOn.congr hx_eq_y,
      fun t ht ↦ (hx_eq_y ht).symm ▸ hy.mem_nonnegOrthant t ht,
      fun t ht ↦ by
        have hxt : x t = y t := hx_eq_y ht
        rw [hxt]; exact (hy.hasDerivWithinAt t ht).congr hx_eq_y hxt⟩
  refine ⟨⟨x, fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h⟩, hx_sol, ?_⟩
  rintro ⟨z, hz_neg⟩ hz_sol
  apply Subtype.ext
  funext t
  rcases lt_or_ge t 0 with ht | ht
  · exact (hz_neg t ht).trans (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
  · exact isOdeSolution_eq_on_Ici hp hK hz_sol hx_sol t ht

/-! ## Strict Positivity Preservation, Recovered Representation, and Concrete Witness -/

/-- Strict positivity preservation for every compartment: if `0 < x₀ i`, then `0 < x t i` for all
`t ≥ 0` along any `IsOdeSolution` when `NonnegRates p` and `0 < p.K`. -/
theorem coord_pos_of_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) (i : Fin 6) (hpos : 0 < x₀ i) :
    ∀ t ≥ 0, 0 < x t i := by
  intro t ht
  let c : Fin 6 → ℝ :=
    ![p.betaS + p.betaA + p.betaB + p.mu, p.sigma + p.mu, p.mu + p.d + p.gamma,
      p.mu + p.d + p.delta, p.mu, p.epsilon]
  have hineq : ∀ s > 0, 0 ≤ odeDrift p (x s) i + c i * x s i := by
    intro s hs
    have horth := hx.mem_nonnegOrthant s hs.le
    have hfoi_nn := forceOfInfection_nonneg hp hK horth
    have hfoi_le := forceOfInfection_le hp hK horth
    have hx0 := hx.coord_nonneg hs.le 0; have hx1 := hx.coord_nonneg hs.le 1
    have hx2 := hx.coord_nonneg hs.le 2; have hx3 := hx.coord_nonneg hs.le 3
    have hL := hp.Lambda_nonneg; have hsig := hp.sigma_nonneg
    have hnu0 := hp.nu_nonneg; have hnu1 := hp.one_sub_nu_nonneg
    have hgam := hp.gamma_nonneg; have hdel := hp.delta_nonneg
    have hows := hp.omegaS_nonneg; have howa := hp.omegaA_nonneg
    fin_cases i <;> dsimp [c]
    · rw [odeDrift_apply_S]; linarith [mul_nonneg (sub_nonneg.mpr hfoi_le) hx0]
    · rw [odeDrift_apply_E]; linarith [mul_nonneg hfoi_nn hx0]
    · rw [odeDrift_apply_Is]; linarith [mul_nonneg (mul_nonneg hnu0 hsig) hx1]
    · rw [odeDrift_apply_Ia]; linarith [mul_nonneg (mul_nonneg hnu1 hsig) hx1]
    · rw [odeDrift_apply_R]; linarith [add_nonneg (mul_nonneg hgam hx2) (mul_nonneg hdel hx3)]
    · rw [odeDrift_apply_B]; linarith [add_nonneg (mul_nonneg hows hx2) (mul_nonneg howa hx3)]
  have hneg := le_mul_exp_of_deriv_add_mul_nonpos (f := fun s ↦ -x s i) (c := c i) (T := t)
    ((hx.continuousOn_coord i).mono Icc_subset_Ici_self).neg
    (fun s hs ↦ (hx.hasDerivAt_coord hs.1 i).neg)
    (fun s hs ↦ by linarith [hineq s hs.1]) t ⟨ht, le_rfl⟩
  have hx0i : x 0 i = x₀ i := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z i) hx.init
  rw [hx0i] at hneg
  have hge : x₀ i * Real.exp (-c i * t) ≤ x t i := by linarith
  exact lt_of_lt_of_le (mul_pos hpos (Real.exp_pos _)) hge

/-- Exact variation-of-constants integral representation for the removed / recovered compartment
$R(t)$ along any `IsOdeSolution`:
$R(t) = e^{-\mu t} (R_0 + \int_0^t e^{\mu s} (\gamma I_s(s) + \delta I_a(s))\,ds)$. -/
theorem recovered_eq_of_isOdeSolution {p : EpidemiologicalRates}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t idxR =
      Real.exp (-p.mu * t) *
        (x₀ idxR +
          ∫ s in (0 : ℝ)..t,
            Real.exp (p.mu * s) * (p.gamma * x s idxIs + p.delta * x s idxIa)) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (p.mu * s) * x s idxR
  let f : ℝ → ℝ := fun s ↦ Real.exp (p.mu * s) * (p.gamma * x s idxIs + p.delta * x s idxIa)
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (p.mu * s)) (Icc 0 t) := by fun_prop
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    hexp_cont.mul ((hx.continuousOn_coord idxR).mono Icc_subset_Ici_self)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    hexp_cont.mul
      (((continuousOn_const.mul ((hx.continuousOn_coord idxIs).mono Icc_subset_Ici_self))).add
        (continuousOn_const.mul ((hx.continuousOn_coord idxIa).mono Icc_subset_Ici_self)))
  have hf_int : IntervalIntegrable f volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (f s) s := by
    intro s hs
    have hd_lin : HasDerivAt (fun r ↦ p.mu * r) p.mu s := by
      simpa using (hasDerivAt_id s).const_mul p.mu
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (p.mu * r)) (Real.exp (p.mu * s) * p.mu) s :=
      (Real.hasDerivAt_exp (p.mu * s)).comp s hd_lin
    have hd_prod := hd_exp.mul (hx.hasDerivAt_coord hs.1 idxR)
    convert hd_prod using 1
    change Real.exp (p.mu * s) * (p.gamma * x s 2 + p.delta * x s 3) =
      Real.exp (p.mu * s) * p.mu * x s 4 + Real.exp (p.mu * s) * odeDrift p (x s) 4
    rw [odeDrift_apply_R]; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv hf_int
  have hF0 : F 0 = x₀ idxR := by dsimp [F]; rw [mul_zero, Real.exp_zero, one_mul, hx.init]
  have hFt : F t = x₀ idxR + ∫ s in (0 : ℝ)..t, f s := by linarith
  calc x t idxR
      = Real.exp (-p.mu * t) * (Real.exp (p.mu * t) * x t idxR) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ = Real.exp (-p.mu * t) * (x₀ idxR + ∫ s in (0 : ℝ)..t, f s) := by rw [← hFt]

/-- Nonnegativity of the cumulative recovery integral
$\int_0^t e^{\mu s} (\gamma I_s(s) + \delta I_a(s))\,ds$ and of $R(t)$ even when $R_0 = 0$. -/
theorem recovered_integral_nonneg_of_isOdeSolution {p : EpidemiologicalRates} (hp : NonnegRates p)
    {x₀ : EuclideanSpace ℝ (Fin 6)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsOdeSolution p x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ s in (0 : ℝ)..t,
          Real.exp (p.mu * s) * (p.gamma * x s idxIs + p.delta * x s idxIa) ∧
      0 ≤ x t idxR := by
  refine ⟨intervalIntegral.integral_nonneg ht fun s hs ↦ ?_, hx.coord_nonneg ht idxR⟩
  exact mul_nonneg (Real.exp_nonneg _)
    (add_nonneg (mul_nonneg hp.gamma_nonneg (hx.coord_nonneg hs.1 idxIs))
      (mul_nonneg hp.delta_nonneg (hx.coord_nonneg hs.1 idxIa)))

/-- Concrete instantiation of global deterministic well-posedness, total-population bound, and
strict positivity preservation on `baselineRates`. -/
theorem exists_isOdeSolution_baselineRates
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      IsOdeSolution baselineRates x₀ x ∧
        (∀ t ≥ 0, totalPop (x t) ≤ max (totalPop x₀) 3000) ∧
        (∀ t ≥ 0, ∀ i : Fin 6, 0 < x₀ i → 0 < x t i) := by
  obtain ⟨x, hx⟩ := exists_isOdeSolution nonnegRates_baselineRates baselineRates_K_pos hx₀
  refine ⟨x, hx, ?_, fun t ht i hi ↦
    coord_pos_of_isOdeSolution nonnegRates_baselineRates baselineRates_K_pos hx i hi t ht⟩
  intro t ht
  have hbound :=
    (totalPop_le_of_isOdeSolution nonnegRates_baselineRates baselineRates_mu_pos hx ht).2
  have hdiv : baselineRates.Lambda / baselineRates.mu = 3000 := by
    norm_num [baselineRates_Lambda, baselineRates_mu]
  rwa [hdiv] at hbound

end Papers.arxiv_2512_15118

end
end
