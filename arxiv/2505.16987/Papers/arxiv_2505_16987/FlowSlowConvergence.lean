module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Slow convergence of ergodic averages for actions of amenable groups",
arXiv:2505.16987 (v2), https://arxiv.org/abs/2505.16987. Original paper copyright (c) 2025
Valery V. Ryzhikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousAperiodic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Action.Basic

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousFlow
import PaperLib.Dynamics.Torus.KroneckerContinuous
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Slow Convergence of Weighted Ergodic Averages for Continuous-Time Flows

This module formalizes the introductory discrete rate analysis and the continuous-time weighted
flow section of Valery V. Ryzhikov, *Slow convergence of ergodic averages for actions of amenable
groups* (`arXiv:2505.16987v2`), under standard Lean axioms:

1. **Shifted Birkhoff averages and non-$o(1/N)$ lower bound**: $L^1$ mean ergodic convergence,
   $\frac{N}{N+1} P_N f - P_{N+1} f = -\frac{f \circ T^{N+1}}{N+1}$, the sharp non-$o(1/N)$ bound
   when $f$ is not $m$-a.e. constant, and an irrational circle-rotation witness.
2. **Kozlov--Treschev weighted flow $L^1$ ergodic theorem**: probability-weighted flow operators
   $P_\mu f(x) = \int_{\mathbb{R}} f(t +ᵥ x)\,\mathrm{d}\mu(t)$ and rescaled density averages
   $P_t f(x) = \int_{\mathbb{R}} h(r)\,f((r t) +ᵥ x)\,\mathrm{d}r$ with $L^1(m)$ convergence.
3. **Arbitrarily slow convergence of weighted flow averages**: for any aperiodic probability
   flow on a countably separated space, Borel probability measures $\nu_n$ on $\mathbb{R}$,
   $a_n \to 0$, measurable $A'$ with $m(A') > 0$, and $\varepsilon > 0$, existence of measurable
   $A$ with $m(A' \triangle A) < \varepsilon$ and infinitely many $n$ with
   $\|P_{\nu_n} \mathbf{1}_A - m(A)\|_{L^1(m)} > a_n$.
4. **Periodic circle counterexample and irrational $2$-torus witness**: unit-speed rotation on
   $(\mathbb{R}/\mathbb{Z}, \mathrm{volume})$ shows aperiodicity is required, while the linear
   flow $(1, \sqrt{2})$ on $(\mathbb{R}/\mathbb{Z})^2$ is both ergodic and aperiodic.

## Main declarations

- Discrete shifted averages: `shiftedBirkhoffAverage`,
  `shiftedBirkhoffAverage_eq_birkhoffAverage_comp`,
  `Ergodic.tendsto_l1_shiftedBirkhoffAverage_sub_integral`,
  `MeasurePreserving.integral_abs_shiftedBirkhoffAverage_diff`,
  `MeasurePreserving.not_isLittleO_shiftedBirkhoffAverage_sub_integral`,
  `exists_ergodic_const_isLittleO_and_literal_ratio_false`.
- Kozlov--Treschev flow averages: `weightedFlowAverage`, `integrable_weightedFlowAverage`,
  `integral_abs_weightedFlowAverage_le`, `kozlovTreschevAverage`,
  `tendsto_l1_kozlovTreschevAverage_sub_integral`.
- Slow flow convergence (Theorem 1):
  `exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage`,
  `exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage_of_ergodicVAdd`.
- Counterexample and torus witness: `exists_periodic_ergodic_flow_counterexample`,
  `ergodicVAdd_torusLinear_one_sqrt_two`,
  `exists_slow_weightedFlowAverage_torusLinear_one_sqrt_two`.

## Source correspondence

Corresponds to `arXiv:2505.16987v2` (`main.tex`):
- Discrete averages (`main.tex` lines 30--33 / 120--123): `shiftedBirkhoffAverage`
  (`_def`, `_apply`, `_zero`, `_eq_birkhoffAverage_comp`, `_mul_div_sub_succ`),
  `Ergodic.tendsto_l1_shiftedBirkhoffAverage_sub_integral`,
  `MeasurePreserving.integral_abs_shiftedBirkhoffAverage_diff`,
  `MeasurePreserving.not_isLittleO_shiftedBirkhoffAverage_sub_integral`,
  `exists_ergodic_const_isLittleO_and_literal_ratio_false`.
- Kozlov--Treschev flow averages (`main.tex` lines 38--39 / 129--130): `weightedFlowAverage`
  (`_def`, `_apply`), `integrable_weightedFlowAverage`, `integral_abs_weightedFlowAverage_le`,
  `kozlovTreschevAverage` (`_def`, `_apply`), `tendsto_l1_kozlovTreschevAverage_sub_integral`.
- Slow flow convergence (`main.tex` lines 42--53 / 133--145):
  `exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage`,
  `exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage_of_ergodicVAdd`,
  `exists_periodic_ergodic_flow_counterexample`, `ergodicVAdd_torusLinear_one_sqrt_two`,
  `exists_slow_weightedFlowAverage_torusLinear_one_sqrt_two`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology symmDiff

namespace Papers.arxiv_2505_16987

/-! ### 1. Introductory Shifted Birkhoff Averages and Non-$o(1/N)$ Rate -/

section ShiftedBirkhoff

variable {X : Type*}

/-- The $1$-indexed shifted Birkhoff average $P_N f(x) = \frac{1}{N} \sum_{i=1}^N f(T^i x)$ for a
self-map $T : X \to X$ and real-valued observable $f : X \to \mathbb{R}$. -/
noncomputable def shiftedBirkhoffAverage (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x)

/-- Operator-level definitional expansion of `MeasureTheory.shiftedBirkhoffAverage`. -/
theorem shiftedBirkhoffAverage_def (T : X → X) (f : X → ℝ) (N : ℕ) :
    shiftedBirkhoffAverage T f N = fun x ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x) := rfl

@[simp, grind =]
theorem shiftedBirkhoffAverage_apply (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    shiftedBirkhoffAverage T f N x = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x) := rfl

/-- At horizon $N = 0$, `MeasureTheory.shiftedBirkhoffAverage` evaluates to $0$. -/
theorem shiftedBirkhoffAverage_zero (T : X → X) (f : X → ℝ) (x : X) :
    shiftedBirkhoffAverage T f 0 x = 0 := by simp

/-- Bridge identifying `shiftedBirkhoffAverage T f N x` with `birkhoffAverage ℝ T (f ∘ T) N x`. -/
theorem shiftedBirkhoffAverage_eq_birkhoffAverage_comp (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    shiftedBirkhoffAverage T f N x = birkhoffAverage ℝ T (f ∘ T) N x := by
  rw [shiftedBirkhoffAverage_apply, birkhoffAverage, birkhoffSum, smul_eq_mul]; congr 1
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
      by omega⟩) fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; have hi_eq : (i - 1).succ = i := by omega
  change f (T^[i] x) = f (T (T^[i - 1] x))
  rw [← Function.iterate_succ_apply' T (i - 1) x, hi_eq]

/-- **Exact telescoping difference identity**: for every $N \in \mathbb{N}$,
$\frac{N}{N + 1} P_N f(x) - P_{N + 1} f(x) = -\frac{f(T^{N + 1} x)}{N + 1}$. -/
theorem shiftedBirkhoffAverage_mul_div_sub_succ (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    ((N : ℝ) / (N + 1 : ℝ)) * shiftedBirkhoffAverage T f N x -
        shiftedBirkhoffAverage T f (N + 1) x = -f (T^[N + 1] x) / (N + 1 : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    rw [shiftedBirkhoffAverage_apply, shiftedBirkhoffAverage_apply, Nat.cast_add, Nat.cast_one,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    field_simp [hNR, show (N + 1 : ℝ) ≠ 0 by positivity]; ring

end ShiftedBirkhoff

section ShiftedBirkhoffMeasure

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- **$L^1$ mean ergodic convergence of shifted Birkhoff averages**: for an ergodic transformation
$T$ of a probability space $(X, m)$ and $f \in L^1(m)$,
$\int_X |P_N f(x) - \int_X f\,\mathrm{d}m|\,\mathrm{d}m(x) \to 0$ as $N \to \infty$. -/
theorem Ergodic.tendsto_l1_shiftedBirkhoffAverage_sub_integral [IsProbabilityMeasure m]
    {T : X → X} (hT : Ergodic T m) {f : X → ℝ} (hf : Integrable f m) :
    Tendsto (fun N ↦ ∫ x, |shiftedBirkhoffAverage T f N x - ∫ y, f y ∂m| ∂m) atTop (𝓝 0) := by
  have hfT : Integrable (f ∘ T) m := hT.toMeasurePreserving.integrable_comp_of_integrable hf
  have hfm : AEStronglyMeasurable f (Measure.map T m) := by
    rw [hT.toMeasurePreserving.map_eq]; exact hf.aestronglyMeasurable
  have hint_comp : ∫ y, (f ∘ T) y ∂m = ∫ y, f y ∂m := by
    simpa only [Function.comp_apply, hT.toMeasurePreserving.map_eq] using
      (integral_map hT.toMeasurePreserving.measurable.aemeasurable hfm).symm
  simpa only [shiftedBirkhoffAverage_eq_birkhoffAverage_comp, hint_comp, Real.norm_eq_abs] using
    hT.tendsto_integral_norm_birkhoffAverage_sub_integral hfT

/-- **$L^1$ norm identity for consecutive shifted Birkhoff averages**: for a measure-preserving map
$T$ on $(X, m)$, $f \in L^1(m)$, and $N \in \mathbb{N}$,
$\int_X \left|\frac{N}{N + 1} P_N f(x) - P_{N + 1} f(x)\right|\,\mathrm{d}m(x) =
\frac{\int_X |f(x)|\,\mathrm{d}m(x)}{N + 1}$. -/
theorem MeasurePreserving.integral_abs_shiftedBirkhoffAverage_diff
    {T : X → X} (hT : MeasurePreserving T m m) {f : X → ℝ} (hf : Integrable f m) (N : ℕ) :
    ∫ x, |((N : ℝ) / (N + 1 : ℝ)) * shiftedBirkhoffAverage T f N x -
        shiftedBirkhoffAverage T f (N + 1) x| ∂m = (∫ x, |f x| ∂m) / (N + 1 : ℝ) := by
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hpt : ∀ x, |((N : ℝ) / (N + 1 : ℝ)) * shiftedBirkhoffAverage T f N x -
      shiftedBirkhoffAverage T f (N + 1) x| = |f (T^[N + 1] x)| / (N + 1 : ℝ) := fun x ↦ by
    rw [shiftedBirkhoffAverage_mul_div_sub_succ, abs_div, abs_neg, abs_of_pos hN1_pos]
  simp_rw [hpt, integral_div]
  congr 1
  have hiter := hT.iterate (N + 1)
  have hfm : AEStronglyMeasurable (fun y ↦ |f y|) (Measure.map (T^[N + 1]) m) := by
    rw [hiter.map_eq]; exact hf.abs.aestronglyMeasurable
  simpa only [Function.comp_apply, hiter.map_eq] using
    (integral_map hiter.measurable.aemeasurable hfm).symm

/-- **Sharp non-$o(1/N)$ lower bound for shifted Birkhoff averages**: on a probability space
$(X, m)$, if $T$ preserves $m$, $f \in L^1(m)$, and $f$ is not $m$-almost everywhere equal to its
mean $\int f\,\mathrm{d}m$, then $\|P_N f - \int f\,\mathrm{d}m\|_{L^1(m)}$ is not $o(1/N)$ as
$N \to \infty$. -/
theorem MeasurePreserving.not_isLittleO_shiftedBirkhoffAverage_sub_integral
    [IsProbabilityMeasure m] {T : X → X} (hT : MeasurePreserving T m m)
    {f : X → ℝ} (hf : Integrable f m) (hnc : ¬ (f =ᵐ[m] fun _ ↦ ∫ y, f y ∂m)) :
    ¬ Asymptotics.IsLittleO Filter.atTop
      (fun N : ℕ ↦ ∫ x, |shiftedBirkhoffAverage T f N x - ∫ y, f y ∂m| ∂m)
      (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  let c : ℝ := ∫ y, f y ∂m
  let g : X → ℝ := fun x ↦ f x - c
  have hg : Integrable g m := hf.sub (integrable_const c)
  have hg_nz : ¬ ((fun x ↦ |g x|) =ᵐ[m] 0) := fun h0 ↦ hnc <| by
    filter_upwards [h0] with x hx; exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  have hδ_pos : 0 < ∫ x, |g x| ∂m := lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _)
    fun heq ↦ hg_nz ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hg.abs).mp heq.symm)
  let δ : ℝ := ∫ x, |g x| ∂m
  let E : ℕ → ℝ := fun N ↦ ∫ x, |shiftedBirkhoffAverage T f N x - c| ∂m
  have hshift_g : ∀ {N : ℕ}, 1 ≤ N → ∀ x : X,
      shiftedBirkhoffAverage T g N x = shiftedBirkhoffAverage T f N x - c := fun {N} hN x ↦ by
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [shiftedBirkhoffAverage_apply, g, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
    field_simp [hNR]
  have hint_sba : ∀ {u : X → ℝ}, Integrable u m → ∀ N : ℕ,
      Integrable (shiftedBirkhoffAverage T u N) m := fun {u} hu N ↦
    (integrable_finsetSum (Finset.Icc 1 N) fun i _ ↦
      (hT.iterate i).integrable_comp_of_integrable hu).const_mul _
  have hint_P : ∀ N : ℕ, Integrable (fun x ↦ shiftedBirkhoffAverage T f N x - c) m :=
    fun N ↦ (hint_sba hf N).sub (integrable_const c)
  have hstep : ∀ {N : ℕ}, 1 ≤ N → δ / (N + 1 : ℝ) ≤ E N + E (N + 1) := fun {N} hN ↦ by
    rw [← MeasurePreserving.integral_abs_shiftedBirkhoffAverage_diff hT hg N]
    have hlhs_int : Integrable (fun x ↦
        |((N : ℝ) / (N + 1 : ℝ)) * shiftedBirkhoffAverage T g N x -
          shiftedBirkhoffAverage T g (N + 1) x|) m :=
      (((hint_sba hg N).const_mul _).sub (hint_sba hg (N + 1))).abs
    refine (integral_mono hlhs_int ((hint_P N).abs.add (hint_P (N + 1)).abs) fun x ↦ ?_).trans_eq
      (integral_add (hint_P N).abs (hint_P (N + 1)).abs)
    rw [hshift_g hN x, hshift_g (by omega : 1 ≤ N + 1) x]
    have hcoeff_nn : 0 ≤ (N : ℝ) / (N + 1 : ℝ) := by positivity
    have hcoeff_le : (N : ℝ) / (N + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc |((N : ℝ) / (N + 1 : ℝ)) * (shiftedBirkhoffAverage T f N x - c) -
            (shiftedBirkhoffAverage T f (N + 1) x - c)|
        ≤ ((N : ℝ) / (N + 1 : ℝ)) * |shiftedBirkhoffAverage T f N x - c| +
            |shiftedBirkhoffAverage T f (N + 1) x - c| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hcoeff_nn])
      _ ≤ 1 * |shiftedBirkhoffAverage T f N x - c| +
            |shiftedBirkhoffAverage T f (N + 1) x - c| := by gcongr
      _ = |shiftedBirkhoffAverage T f N x - c| +
            |shiftedBirkhoffAverage T f (N + 1) x - c| := by rw [one_mul]
  intro ho
  have hev := ho.bound (by positivity : 0 < δ / 6)
  have hev1 : ∀ᶠ N : ℕ in atTop, ‖E N‖ ≤ (δ / 6) * ‖1 / (N : ℝ)‖ ∧
      ‖E (N + 1)‖ ≤ (δ / 6) * ‖1 / ((N + 1 : ℕ) : ℝ)‖ ∧ 1 ≤ N :=
    hev.and (((tendsto_add_atTop_nat 1).eventually hev).and (eventually_ge_atTop 1))
  obtain ⟨N, hEN, hEN1, hN1⟩ := hev1.exists
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hEN
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), Nat.cast_add, Nat.cast_one,
    Real.norm_of_nonneg (by positivity)] at hEN1
  have hinv_le : 1 / (N : ℝ) ≤ 2 / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ hNR_pos hN1R_pos]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hEN' : E N ≤ (δ / 6) * (2 / ((N : ℝ) + 1)) :=
    hEN.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
  have hcomb : δ / ((N : ℝ) + 1) ≤ (δ / 2) / ((N : ℝ) + 1) :=
    (hstep hN1).trans ((add_le_add hEN' hEN1).trans_eq (by ring))
  linarith [(div_le_div_iff_of_pos_right hN1R_pos).mp hcomb]

/-- **Counterexample to the literal ratio $(N+1)/N$ and nonzero-constant $o(1/N)$ convergence**:
on $(\mathbb{R}/\mathbb{Z}, \mathrm{volume})$, the irrational rotation
$T(x) = \sqrt{2} + x \pmod{1}$ is ergodic and the nonzero integrable constant function $f = 1$
satisfies both $\int |\frac{1+1}{1} P_1 f - P_2 f|\,\mathrm{d}\mathrm{volume} \neq
\frac{1}{2} \int |f|\,\mathrm{d}\mathrm{volume}$ and
$\|P_N f - \int f\,\mathrm{d}\mathrm{volume}\|_{L^1} = 0 = o(1/N)$. -/
theorem exists_ergodic_const_isLittleO_and_literal_ratio_false :
    ∃ (T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (f : AddCircle (1 : ℝ) → ℝ),
      Ergodic T volume ∧ Integrable f volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      (∫ x, |(((1 : ℕ) + 1 : ℝ) / (1 : ℕ)) * shiftedBirkhoffAverage T f 1 x -
          shiftedBirkhoffAverage T f (1 + 1) x| ∂volume ≠
        (∫ x, |f x| ∂volume) / ((1 : ℕ) + 1 : ℝ)) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun N : ℕ ↦ ∫ x, |shiftedBirkhoffAverage T f N x - ∫ y, f y ∂volume| ∂volume)
        (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  let a : AddCircle (1 : ℝ) := (Real.sqrt 2 : ℝ)
  let T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun x ↦ a + x
  let f : AddCircle (1 : ℝ) → ℝ := fun _ ↦ 1
  have hd : DenseRange (· • a : ℤ → AddCircle (1 : ℝ)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have hf_nz : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have h1 : (∫ x : AddCircle (1 : ℝ), f x ∂volume) = 0 := (integral_congr_ae h0).trans (by simp)
    have h2 : (∫ x : AddCircle (1 : ℝ), f x ∂volume) = 1 := by simp [f]
    linarith
  have hP_const : ∀ {N : ℕ}, 1 ≤ N → ∀ x : AddCircle (1 : ℝ), shiftedBirkhoffAverage T f N x = 1 :=
    fun {N} hN x ↦ by
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [shiftedBirkhoffAverage_apply, f, show N + 1 - 1 = N by omega, hNR]
  have hratio_ne : ∫ x, |(((1 : ℕ) + 1 : ℝ) / (1 : ℕ)) * shiftedBirkhoffAverage T f 1 x -
      shiftedBirkhoffAverage T f (1 + 1) x| ∂volume ≠
      (∫ x, |f x| ∂volume) / ((1 : ℕ) + 1 : ℝ) := by
    have hp1 : ∀ x, shiftedBirkhoffAverage T f 1 x = 1 := hP_const le_rfl
    have hp2 : ∀ x, shiftedBirkhoffAverage T f (1 + 1) x = 1 := hP_const (by omega)
    simp only [hp1, hp2, f]; norm_num
  have ho : Asymptotics.IsLittleO Filter.atTop
      (fun N : ℕ ↦ ∫ x, |shiftedBirkhoffAverage T f N x - ∫ y, f y ∂volume| ∂volume)
      (fun N : ℕ ↦ 1 / (N : ℝ)) := by
    refine (Asymptotics.isLittleO_zero (g' := fun N : ℕ ↦ 1 / (N : ℝ))
      (l := Filter.atTop)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hint1 : (∫ y : AddCircle (1 : ℝ), f y ∂volume) = 1 := by simp [f]
    simp only [hP_const hN, hint1, sub_self, abs_zero, integral_zero]
  exact ⟨T, f, ergodic_add_left_of_denseRange_zsmul hd volume, integrable_const 1, hf_nz,
    hratio_ne, ho⟩

end ShiftedBirkhoffMeasure

/-! ### 2. Kozlov--Treschev Weighted Flow Averages and $L^1$ Mean Ergodic Theorem -/

section WeightedFlowDefs

variable {X : Type*} [VAdd ℝ X]

/-- Borel measure-weighted continuous-time flow operator
$P_\mu f(x) = \int_{\mathbb{R}} f(t +ᵥ x)\,\mathrm{d}\mu(t)$. -/
noncomputable def weightedFlowAverage (μ : Measure ℝ) (f : X → ℝ) (x : X) : ℝ := ∫ t, f (t +ᵥ x) ∂μ

/-- Operator-level definitional expansion of `MeasureTheory.weightedFlowAverage`. -/
theorem weightedFlowAverage_def (μ : Measure ℝ) (f : X → ℝ) :
    weightedFlowAverage μ f = fun x ↦ ∫ t, f (t +ᵥ x) ∂μ := rfl

@[simp, grind =] theorem weightedFlowAverage_apply (μ : Measure ℝ) (f : X → ℝ) (x : X) :
    weightedFlowAverage μ f x = ∫ t, f (t +ᵥ x) ∂μ := rfl

/-- Kozlov--Treschev rescaled density flow average
$P_t f(x) = \int_{\mathbb{R}} h(r)\,f((r t) +ᵥ x)\,\mathrm{d}r$ on $\mathbb{R}$. -/
noncomputable def kozlovTreschevAverage (h : ℝ → ℝ) (t : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ r, h r * f ((r * t) +ᵥ x) ∂volume

/-- Operator-level definitional expansion of `MeasureTheory.kozlovTreschevAverage`. -/
theorem kozlovTreschevAverage_def (h : ℝ → ℝ) (t : ℝ) (f : X → ℝ) :
    kozlovTreschevAverage h t f = fun x ↦ ∫ r, h r * f ((r * t) +ᵥ x) ∂volume := rfl

@[simp, grind =] theorem kozlovTreschevAverage_apply (h : ℝ → ℝ) (t : ℝ) (f : X → ℝ) (x : X) :
    kozlovTreschevAverage h t f x = ∫ r, h r * f ((r * t) +ᵥ x) ∂volume := rfl

end WeightedFlowDefs

section WeightedFlowContraction

variable {X : Type*} [MeasurableSpace X] {m : Measure X}
  [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X m] [IsProbabilityMeasure m]

private lemma integrable_prod_vadd_prob {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f m) :
    Integrable (fun p : ℝ × X ↦ f (p.1 +ᵥ p.2)) (μ.prod m) := by
  have hvadd : Measurable (fun p : ℝ × X ↦ p.1 +ᵥ p.2) := measurable_vadd
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × X ↦ p.1 +ᵥ p.2) (μ.prod m) m :=
    ⟨hvadd.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hms ↦ by
      rw [Measure.map_apply hvadd hs, Measure.prod_apply (hs.preimage hvadd)]
      have h0 : ∀ t : ℝ, m (Prod.mk t ⁻¹' ((fun p : ℝ × X ↦ p.1 +ᵥ p.2) ⁻¹' s)) = 0 := fun t ↦ by
        change m ((t +ᵥ ·) ⁻¹' s) = 0
        rw [VAddInvariantMeasure.measure_preimage_vadd t hs, hms]
      simp only [h0, lintegral_zero]⟩
  have haesm : AEStronglyMeasurable (fun p : ℝ × X ↦ f (p.1 +ᵥ p.2)) (μ.prod m) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ haesm.eNorm]
  have hslice : ∀ t : ℝ, ∫⁻ x : X, ‖f (t +ᵥ x)‖ₑ ∂m = ∫⁻ x : X, ‖f x‖ₑ ∂m := fun t ↦ by
    have hmp := measurePreserving_vadd t m
    rw [← lintegral_map' (f := fun x ↦ ‖f x‖ₑ)
      (hf.aestronglyMeasurable.eNorm.mono_ac hmp.map_eq.absolutelyContinuous)
      (measurable_const_vadd t).aemeasurable, hmp.map_eq]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  exact hf.hasFiniteIntegral

/-- **Integrability of `weightedFlowAverage`**: for a jointly measurable probability-preserving
$\mathbb{R}$-flow on $(X, m)$, a Borel probability measure $\mu$ on $\mathbb{R}$, and
$f \in L^1(m)$, `weightedFlowAverage μ f` is $m$-integrable. -/
theorem integrable_weightedFlowAverage {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f m) :
    Integrable (weightedFlowAverage μ f) m := by
  simpa only [weightedFlowAverage_def] using
    (integrable_prod_vadd_prob (μ := μ) hf).integral_prod_right

/-- **$L^1$ contraction of `weightedFlowAverage`**: for a jointly measurable probability-preserving
$\mathbb{R}$-flow on $(X, m)$, a Borel probability measure $\mu$ on $\mathbb{R}$, and
$f \in L^1(m)$, $\int_X |P_\mu f(x)|\,\mathrm{d}m(x) \le \int_X |f(x)|\,\mathrm{d}m(x)$. -/
theorem integral_abs_weightedFlowAverage_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f m) :
    ∫ x, |weightedFlowAverage μ f x| ∂m ≤ ∫ x, |f x| ∂m := by
  have hswap := (integrable_prod_vadd_prob (μ := μ) hf.abs).swap
  calc ∫ x, |weightedFlowAverage μ f x| ∂m
      ≤ ∫ x, (∫ t, |f (t +ᵥ x)| ∂μ) ∂m :=
        integral_mono (integrable_weightedFlowAverage hf).abs hswap.integral_prod_left
          fun _ ↦ abs_integral_le_integral_abs
    _ = ∫ t, (∫ x, |f (t +ᵥ x)| ∂m) ∂μ := integral_integral_swap hswap
    _ = ∫ _t, (∫ x, |f x| ∂m) ∂μ := integral_congr_ae (ae_of_all _ fun t ↦ by
        have hmp := measurePreserving_vadd t m
        have hfm : AEStronglyMeasurable (fun x ↦ |f x|) (Measure.map (t +ᵥ ·) m) := by
          rw [hmp.map_eq]; exact hf.abs.aestronglyMeasurable
        simpa only [Function.comp_apply, hmp.map_eq] using
          (integral_map hmp.measurable.aemeasurable hfm).symm)
    _ = ∫ x, |f x| ∂m := by simp

end WeightedFlowContraction

section KozlovTreschevErgodic

private lemma tendsto_l1_sub_translate_volume {h : ℝ → ℝ} (hh : Integrable h volume) :
    Tendsto (fun δ : ℝ ↦ ∫ r, |h r - h (r - δ)| ∂volume) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨g, hg_supp, hg_approx, hg_cont, hg_int⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (ε := ε / 3) (by positivity)
  have happrox' : ∫ r, |h r - g r| ∂volume ≤ ε / 3 := by
    simpa only [Real.norm_eq_abs] using hg_approx
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hg_zero : ∀ r : ℝ, R < |r| → g r = 0 := fun r hr ↦ by_contra fun hnz ↦ by
    have hmem := hR₀ (subset_tsupport g hnz)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left R₀ 0]
  let η : ℝ := (ε / 4) / (2 * (R + 1))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (hg_supp.uniformContinuous_of_continuous hg_cont) η (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ
  have hδ_lt_δ₀ : |δ| < δ₀ := hδ.trans_le (min_le_left _ _)
  have hδ_le_one : |δ| ≤ 1 := hδ.le.trans (min_le_right _ _)
  have hshift_eq : ∫ r, |h (r - δ) - g (r - δ)| ∂volume = ∫ r, |h r - g r| ∂volume :=
    integral_sub_right_eq_self (fun r ↦ |h r - g r|) δ
  let K : Set ℝ := Icc (-(R + 1)) (R + 1)
  have hgg_int : Integrable (fun r ↦ g r - g (r - δ)) volume :=
    hg_int.sub (hg_int.comp_sub_right δ)
  have hK_int : Integrable (K.indicator fun _ ↦ η) volume :=
    (integrableOn_const (hs := by simp [K]) (hC := by simp)).integrable_indicator measurableSet_Icc
  have hgg_le : ∫ r, |g r - g (r - δ)| ∂volume ≤ ε / 4 := by
    calc ∫ r, |g r - g (r - δ)| ∂volume
        ≤ ∫ r, K.indicator (fun _ ↦ η) r ∂volume := integral_mono hgg_int.abs hK_int fun r ↦ by
          by_cases hrK : r ∈ K
          · rw [indicator_of_mem hrK]
            exact Real.dist_eq (g r) (g (r - δ)) ▸ (hδ₀ (by simpa [Real.dist_eq] using hδ_lt_δ₀)).le
          · rw [indicator_of_notMem hrK]
            have hr_gt : R + 1 < |r| := by
              rw [mem_Icc, not_and_or] at hrK
              rcases hrK with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            simp [hg_zero r (by linarith),
              hg_zero (r - δ) (by linarith [abs_sub_abs_le_abs_sub r δ])]
      _ = volume.real K * η := (integral_indicator measurableSet_Icc).trans (setIntegral_const η)
      _ = ε / 4 := by
          rw [Real.volume_real_Icc_of_le (by linarith : -(R + 1) ≤ R + 1)]
          dsimp [η]; field_simp [show (R + 1 - -(R + 1) : ℝ) ≠ 0 by linarith]; ring
  have hf1 : Integrable (fun r ↦ |h r - g r|) volume := (hh.sub hg_int).abs
  have hf2 : Integrable (fun r ↦ |g r - g (r - δ)|) volume := hgg_int.abs
  have hf3 : Integrable (fun r ↦ |h (r - δ) - g (r - δ)|) volume :=
    ((hh.sub hg_int).comp_sub_right δ).abs
  have hf12 : Integrable (fun r ↦ |h r - g r| + |g r - g (r - δ)|) volume := hf1.add hf2
  have htot_le : ∫ r, |h r - h (r - δ)| ∂volume ≤
      (∫ r, |h r - g r| ∂volume) + (∫ r, |g r - g (r - δ)| ∂volume) +
        (∫ r, |h (r - δ) - g (r - δ)| ∂volume) := by
    calc ∫ r, |h r - h (r - δ)| ∂volume
        ≤ ∫ r, ((|h r - g r| + |g r - g (r - δ)|) + |h (r - δ) - g (r - δ)|) ∂volume :=
          integral_mono (hh.sub (hh.comp_sub_right δ)).abs (hf12.add hf3) fun r ↦ by
            linarith [abs_sub_le (h r) (g r) (h (r - δ)),
              abs_sub_le (g r) (g (r - δ)) (h (r - δ)), abs_sub_comm (g (r - δ)) (h (r - δ))]
      _ = (∫ r, |h r - g r| ∂volume) + (∫ r, |g r - g (r - δ)| ∂volume) +
            (∫ r, |h (r - δ) - g (r - δ)| ∂volume) := by
          rw [integral_add hf12 hf3, integral_add hf1 hf2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith [htot_le, happrox', hgg_le, hshift_eq]

private lemma integrable_mul_comp_vadd {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {w : ℝ → ℝ} (hw : Integrable w volume) {u : X → ℝ} (hu_m : Measurable u)
    {M : ℝ} (hu_bd : ∀ y, |u y| ≤ M) (t s : ℝ) (x : X) :
    Integrable (fun r ↦ w r * u (s +ᵥ ((r * t) +ᵥ x))) volume := by
  have hm : Measurable (fun r : ℝ ↦ u (s +ᵥ ((r * t) +ᵥ x))) :=
    hu_m.comp (measurable_const.vadd ((measurable_id.mul_const t).vadd measurable_const))
  refine (hw.abs.mul_const M).mono' (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hu_bd _) (abs_nonneg _)

private noncomputable def flowKoopmanOp {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] (m : Measure X) [VAddInvariantMeasure ℝ X m] (s : ℝ) :
    Lp ℝ 2 m →ₗᵢ[ℝ] Lp ℝ 2 m :=
  Lp.compMeasurePreservingₗᵢ ℝ (s +ᵥ ·) (measurePreserving_vadd s m)

private lemma flowKoopmanOp_coeFn {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {m : Measure X} [VAddInvariantMeasure ℝ X m] (s : ℝ) (v : Lp ℝ 2 m) :
    (flowKoopmanOp m s v : X → ℝ) =ᵐ[m] fun x ↦ (v : X → ℝ) (s +ᵥ x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_vadd s m)

private lemma flowKoopmanOp_comp {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {m : Measure X} [VAddInvariantMeasure ℝ X m] (s₁ s₂ : ℝ)
    (v : Lp ℝ 2 m) :
    flowKoopmanOp m s₁ (flowKoopmanOp m s₂ v) = flowKoopmanOp m (s₂ + s₁) v := by
  apply Lp.ext
  have h1 := flowKoopmanOp_coeFn s₁ (flowKoopmanOp m s₂ v)
  have h2 : (fun x ↦ (flowKoopmanOp m s₂ v : X → ℝ) (s₁ +ᵥ x)) =ᵐ[m]
      fun x ↦ (v : X → ℝ) (s₂ +ᵥ (s₁ +ᵥ x)) :=
    (measurePreserving_vadd s₁ m).quasiMeasurePreserving.ae_eq_comp (flowKoopmanOp_coeFn s₂ v)
  have h3 : (fun x ↦ (v : X → ℝ) (s₂ +ᵥ (s₁ +ᵥ x))) =ᵐ[m]
      fun x ↦ (v : X → ℝ) ((s₂ + s₁) +ᵥ x) := ae_of_all _ fun x ↦ by dsimp only; rw [add_vadd]
  exact h1.trans (h2.trans (h3.trans (flowKoopmanOp_coeFn (s₂ + s₁) v).symm))

private lemma flowKoopmanOp_zero {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {m : Measure X} [VAddInvariantMeasure ℝ X m] (v : Lp ℝ 2 m) :
    flowKoopmanOp m (0 : ℝ) v = v :=
  Lp.ext ((flowKoopmanOp_coeFn (0 : ℝ) v).trans (ae_of_all _ fun _ ↦ by simp))

private def flowSimpleCoboundarySet (X : Type*) [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] (m : Measure X) [IsFiniteMeasure m] [VAddInvariantMeasure ℝ X m] :
    Set (Lp ℝ 2 m) :=
  {z : Lp ℝ 2 m | ∃ (s : ℝ) (u : SimpleFunc X ℝ),
    z = (u.memLp_of_isFiniteMeasure 2 m).toLp u -
      flowKoopmanOp m s ((u.memLp_of_isFiniteMeasure 2 m).toLp u)}

private noncomputable def flowCoboundarySubmodule (X : Type*) [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] (m : Measure X) [IsFiniteMeasure m] [VAddInvariantMeasure ℝ X m] :
    ClosedSubmodule ℝ (Lp ℝ 2 m) :=
  ⟨(Submodule.span ℝ (flowSimpleCoboundarySet X m)).topologicalClosure, isClosed_closure⟩

private lemma flowKoopmanOp_eq_self_of_mem_orthogonal {X : Type*} [MeasurableSpace X]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {m : Measure X} [IsFiniteMeasure m]
    [VAddInvariantMeasure ℝ X m]
    {f₀ : Lp ℝ 2 m} (hf₀ : f₀ ∈ (flowCoboundarySubmodule X m : Submodule ℝ (Lp ℝ 2 m))ᗮ)
    (s : ℝ) : flowKoopmanOp m s f₀ = f₀ := by
  let ψ : Lp ℝ 2 m := flowKoopmanOp m s f₀ - f₀
  have horth_ψ : ⟪f₀, ψ - flowKoopmanOp m (-s) ψ⟫_ℝ = 0 := by
    by_contra hne
    let ε : ℝ := |⟪f₀, ψ - flowKoopmanOp m (-s) ψ⟫_ℝ|
    have hε : 0 < ε := abs_pos.mpr hne
    have hdense : Dense (Lp.simpleFunc ℝ 2 m : Set (Lp ℝ 2 m)) := Lp.simpleFunc.dense (by norm_num)
    let denom : ℝ := 2 * (‖f₀‖ + 1)
    have hdenom_pos : 0 < denom := by positivity
    obtain ⟨y, hdist_y, ⟨u, hu⟩⟩ :=
      Metric.dense_iff.mp hdense ψ (ε / denom) (div_pos hε hdenom_pos)
    have hy_eq : y = (u.memLp_of_isFiniteMeasure 2 m).toLp u := Lp.ext <| by
      rw [← hu]
      exact (AEEqFun.coeFn_mk u u.aestronglyMeasurable).trans
        (u.memLp_of_isFiniteMeasure 2 m).coeFn_toLp.symm
    have hy_mem : y - flowKoopmanOp m (-s) y ∈
        (flowCoboundarySubmodule X m : Submodule ℝ (Lp ℝ 2 m)) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨-s, u, by rw [hy_eq]⟩)
    have horth_y : ⟪f₀, y - flowKoopmanOp m (-s) y⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (hf₀ _ hy_mem)
    have hlt_y : ‖ψ - y‖ < ε / denom := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist_y; exact hdist_y
    have hsplit : ψ - flowKoopmanOp m (-s) ψ =
        (y - flowKoopmanOp m (-s) y) + ((ψ - y) - flowKoopmanOp m (-s) (ψ - y)) := by
      rw [map_sub (flowKoopmanOp m (-s)) ψ y]; abel
    have hlt_self : ε < ε := by
      calc ε = |⟪f₀, (ψ - y) - flowKoopmanOp m (-s) (ψ - y)⟫_ℝ| := by
            dsimp only [ε]; rw [hsplit, inner_add_right, horth_y, zero_add]
        _ ≤ ‖f₀‖ * ‖(ψ - y) - flowKoopmanOp m (-s) (ψ - y)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖f₀‖ + 1) * (2 * ‖ψ - y‖) := mul_le_mul (by linarith)
            ((norm_sub_le _ _).trans_eq (by rw [(flowKoopmanOp m (-s)).norm_map]; ring))
            (norm_nonneg _) (by positivity)
        _ < denom * (ε / denom) := by
            rw [show (‖f₀‖ + 1) * (2 * ‖ψ - y‖) = denom * ‖ψ - y‖ by dsimp [denom]; ring]
            exact mul_lt_mul_of_pos_left hlt_y hdenom_pos
        _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
    exact lt_irrefl _ hlt_self
  have hadj : ⟪flowKoopmanOp m s f₀, ψ⟫_ℝ = ⟪f₀, flowKoopmanOp m (-s) ψ⟫_ℝ := by
    rw [← (flowKoopmanOp m s).inner_map_map f₀ (flowKoopmanOp m (-s) ψ), flowKoopmanOp_comp,
      neg_add_cancel, flowKoopmanOp_zero]
  have hzero : ⟪ψ, ψ⟫_ℝ = 0 := by
    rw [inner_sub_left, hadj, ← inner_sub_right,
      show flowKoopmanOp m (-s) ψ - ψ = -(ψ - flowKoopmanOp m (-s) ψ) by abel,
      inner_neg_right, horth_ψ, neg_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma exists_rep_kozlovTreschev_span {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    [MeasurableVAdd₂ ℝ X] {m : Measure X} [IsFiniteMeasure m] [VAddInvariantMeasure ℝ X m]
    {h : ℝ → ℝ} (hh : Integrable h volume)
    {v : Lp ℝ 2 m} (hv : v ∈ Submodule.span ℝ (flowSimpleCoboundarySet X m)) :
    ∃ (φ : X → ℝ) (M : ℝ) (B : ℝ → ℝ),
      Measurable φ ∧ 0 ≤ M ∧ (∀ x, |φ x| ≤ M) ∧
      ((v : X → ℝ) =ᵐ[m] φ) ∧ (∫ x, φ x ∂m = 0) ∧
      Tendsto B atTop (𝓝 0) ∧ ∀ t : ℝ, 0 < t → ∀ x : X,
        |kozlovTreschevAverage h t φ x| ≤ B t := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
      rcases hz with ⟨s, u, rfl⟩
      obtain ⟨M₁, hM₁⟩ := u.exists_forall_norm_le
      let M₀ : ℝ := max M₁ 0
      have hu_le : ∀ y, |u y| ≤ M₀ := fun y ↦
        (by simpa [Real.norm_eq_abs] using hM₁ y : |u y| ≤ M₁).trans (le_max_left _ _)
      let φ : X → ℝ := fun x ↦ u x - u (s +ᵥ x)
      have hφm : Measurable φ := u.measurable.sub (u.measurable.comp (measurable_const_vadd s))
      have hφ_ae : (((u.memLp_of_isFiniteMeasure 2 m).toLp u -
          flowKoopmanOp m s ((u.memLp_of_isFiniteMeasure 2 m).toLp u) : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
          φ := by
        have hu2 := u.memLp_of_isFiniteMeasure 2 m
        filter_upwards [Lp.coeFn_sub (hu2.toLp u) (flowKoopmanOp m s (hu2.toLp u)),
          hu2.coeFn_toLp, flowKoopmanOp_coeFn s (hu2.toLp u),
          (measurePreserving_vadd s m).quasiMeasurePreserving.ae_eq_comp hu2.coeFn_toLp]
          with x hx1 hx2 hx3 hx4
        dsimp only [Function.comp_apply] at hx4
        rw [hx1, Pi.sub_apply, hx2, hx3, hx4]
      have hφ_int0 : ∫ x, φ x ∂m = 0 := by
        have hmp := measurePreserving_vadd s m
        have hus_int : Integrable (fun x ↦ u (s +ᵥ x)) m :=
          hmp.integrable_comp_of_integrable u.integrable_of_isFiniteMeasure
        dsimp only [φ]
        rw [integral_sub u.integrable_of_isFiniteMeasure hus_int]
        have hum : AEStronglyMeasurable (u : X → ℝ) (Measure.map (s +ᵥ ·) m) := by
          rw [hmp.map_eq]; exact u.aestronglyMeasurable
        have hcomp : ∫ x, u (s +ᵥ x) ∂m = ∫ x, u x ∂m := by
          simpa only [Function.comp_apply, hmp.map_eq] using
            (integral_map hmp.measurable.aemeasurable hum).symm
        rw [hcomp, sub_self]
      let B : ℝ → ℝ := fun t ↦ M₀ * ∫ r, |h r - h (r - s / t)| ∂volume
      have hB_tend : Tendsto B atTop (𝓝 0) := by
        simpa [B, mul_zero] using
          ((tendsto_l1_sub_translate_volume hh).comp
            (tendsto_const_nhds.div_atTop tendsto_id)).const_mul M₀
      refine ⟨φ, M₀ + M₀, B, hφm, by positivity,
        fun x ↦ (abs_sub _ _).trans (add_le_add (hu_le x) (hu_le (s +ᵥ x))),
        hφ_ae, hφ_int0, hB_tend, fun t ht x ↦ ?_⟩
      have hu_int1 : Integrable (fun r ↦ h r * u ((r * t) +ᵥ x)) volume := by
        simpa only [zero_vadd] using integrable_mul_comp_vadd hh u.measurable hu_le t 0 x
      have hu_int2 := integrable_mul_comp_vadd hh u.measurable hu_le t s x
      have hu_int3 : Integrable (fun r ↦ h (r - s / t) * u ((r * t) +ᵥ x)) volume := by
        simpa only [zero_vadd] using
          integrable_mul_comp_vadd (hh.comp_sub_right (s / t)) u.measurable hu_le t 0 x
      have hchg : ∫ r, h r * u (s +ᵥ ((r * t) +ᵥ x)) ∂volume =
          ∫ r, h (r - s / t) * u ((r * t) +ᵥ x) ∂volume := by
        rw [← integral_add_right_eq_self (μ := volume)
          (fun r ↦ h (r - s / t) * u ((r * t) +ᵥ x)) (s / t)]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        dsimp only
        have hr1 : r + s / t - s / t = r := by ring
        have hr2 : (r + s / t) * t = s + r * t := by field_simp [ht.ne']; ring
        rw [hr1, hr2, add_vadd]
      have hfn : kozlovTreschevAverage h t φ x =
          ∫ r, (h r - h (r - s / t)) * u ((r * t) +ᵥ x) ∂volume := by
        rw [kozlovTreschevAverage_apply,
          show (fun r ↦ h r * φ ((r * t) +ᵥ x)) =
            fun r ↦ h r * u ((r * t) +ᵥ x) - h r * u (s +ᵥ ((r * t) +ᵥ x)) by
            ext r; dsimp [φ]; ring,
          integral_sub hu_int1 hu_int2, hchg, ← integral_sub hu_int1 hu_int3]
        exact integral_congr_ae (ae_of_all _ fun r ↦ by dsimp; ring)
      rw [hfn]
      exact abs_integral_le_integral_abs.trans ((integral_mono ((hu_int1.sub hu_int3).congr
        (ae_of_all _ fun r ↦ by dsimp; ring)).abs
        ((hh.sub (hh.comp_sub_right (s / t))).abs.mul_const M₀) fun r ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_le _) (abs_nonneg _)).trans_eq
        (by rw [integral_mul_const, mul_comm]; rfl))
  | zero =>
      exact ⟨fun _ ↦ 0, 0, fun _ ↦ 0, measurable_const, le_rfl, fun _ ↦ by simp,
        Lp.coeFn_zero ℝ 2 m, by simp, tendsto_const_nhds,
        fun _ _ _ ↦ by simp [kozlovTreschevAverage_apply]⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, M₁, B₁, hφ₁m, hM₁_nn, hφ₁_bd, hφ₁_ae, hφ₁_int0, hB₁_tend, hB₁⟩ := ih₁
      obtain ⟨φ₂, M₂, B₂, hφ₂m, hM₂_nn, hφ₂_bd, hφ₂_ae, hφ₂_int0, hB₂_tend, hB₂⟩ := ih₂
      have hφ₁_int : Integrable φ₁ m := (MemLp.of_bound hφ₁m.aestronglyMeasurable M₁
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ₁_bd x)).integrable one_le_two
      have hφ₂_int : Integrable φ₂ m := (MemLp.of_bound hφ₂m.aestronglyMeasurable M₂
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ₂_bd x)).integrable one_le_two
      refine ⟨fun x ↦ φ₁ x + φ₂ x, M₁ + M₂, fun t ↦ B₁ t + B₂ t, hφ₁m.add hφ₂m,
        add_nonneg hM₁_nn hM₂_nn, fun x ↦ (abs_add_le _ _).trans (add_le_add (hφ₁_bd x) (hφ₂_bd x)),
        ?_, by rw [integral_add hφ₁_int hφ₂_int, hφ₁_int0, hφ₂_int0, add_zero],
        by simpa using hB₁_tend.add hB₂_tend, fun t ht x ↦ ?_⟩
      · filter_upwards [Lp.coeFn_add x₁ x₂, hφ₁_ae, hφ₂_ae] with x hx h1 h2
        rw [hx, Pi.add_apply, h1, h2]
      · have hr1 : Integrable (fun r ↦ h r * φ₁ ((r * t) +ᵥ x)) volume := by
          simpa only [zero_vadd] using integrable_mul_comp_vadd hh hφ₁m hφ₁_bd t 0 x
        have hr2 : Integrable (fun r ↦ h r * φ₂ ((r * t) +ᵥ x)) volume := by
          simpa only [zero_vadd] using integrable_mul_comp_vadd hh hφ₂m hφ₂_bd t 0 x
        rw [show kozlovTreschevAverage h t (fun y ↦ φ₁ y + φ₂ y) x =
            kozlovTreschevAverage h t φ₁ x + kozlovTreschevAverage h t φ₂ x by
          rw [kozlovTreschevAverage_apply, kozlovTreschevAverage_apply,
            kozlovTreschevAverage_apply, ← integral_add hr1 hr2]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_add _ _ _)]
        exact (abs_add_le _ _).trans (add_le_add (hB₁ t ht x) (hB₂ t ht x))
  | smul c x₁ _ ih₁ =>
      obtain ⟨φ₁, M₁, B₁, hφ₁m, hM₁_nn, hφ₁_bd, hφ₁_ae, hφ₁_int0, hB₁_tend, hB₁⟩ := ih₁
      refine ⟨fun x ↦ c * φ₁ x, |c| * M₁, fun t ↦ |c| * B₁ t, hφ₁m.const_mul c, by positivity,
        fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ₁_bd x) (abs_nonneg c),
        ?_, by rw [integral_const_mul, hφ₁_int0, mul_zero],
        by simpa [mul_zero] using hB₁_tend.const_mul |c|, fun t ht x ↦ ?_⟩
      · filter_upwards [Lp.coeFn_smul c x₁, hφ₁_ae] with x hx h1
        rw [hx, Pi.smul_apply, smul_eq_mul, h1]
      · rw [show kozlovTreschevAverage h t (fun y ↦ c * φ₁ y) x =
            c * kozlovTreschevAverage h t φ₁ x by
          rw [kozlovTreschevAverage_apply, kozlovTreschevAverage_apply, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring), abs_mul]
        exact mul_le_mul_of_nonneg_left (hB₁ t ht x) (abs_nonneg c)

private lemma integral_abs_coeFn_le_L2_prob {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (z : Lp ℝ 2 m) :
    ∫ x, |(z : X → ℝ) x| ∂m ≤ ‖z‖ := by
  have hz1 : Integrable (z : X → ℝ) m := (Lp.memLp z).integrable one_le_two
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    (Lp.aestronglyMeasurable z)
  rw [measure_univ, ENNReal.one_rpow, mul_one] at hle
  have htoReal := ENNReal.toReal_mono (Lp.memLp z).eLpNorm_ne_top hle
  have hnorm1 : ∫ x, |(z : X → ℝ) x| ∂m = (eLpNorm (z : X → ℝ) 1 m).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hz1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hz1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  rwa [← hnorm1, ← Lp.norm_def] at htoReal

private lemma ae_eq_const_of_forall_vadd_ae_eq {X : Type*} [MeasurableSpace X] [VAdd ℝ X]
    {m : Measure X} [ErgodicVAdd ℝ X m] {f₀ : X → ℝ} (hf₀m : Measurable f₀)
    (hinv : ∀ s : ℝ, (fun x ↦ f₀ (s +ᵥ x)) =ᵐ[m] f₀) :
    ∃ c : ℝ, f₀ =ᵐ[m] Function.const X c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have hpre_inv : ∀ s : ℝ, ((s +ᵥ ·) ⁻¹' (f₀ ⁻¹' U)) =ᵐ[m] (f₀ ⁻¹' U) := fun s ↦
    (hinv s).mono fun x hx ↦ by
      simp only [mem_preimage]; dsimp only at hx; rw [hx]
  simpa only [eventuallyEmptyOrUniv_iff, mem_preimage] using
    ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (hf₀m hU) hpre_inv

private lemma exists_const_coboundary_l1_approx {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X]
    [ErgodicVAdd ℝ X m] {h : ℝ → ℝ} (hh : Integrable h volume)
    {f : X → ℝ} (hf : Integrable f m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ) (φ : X → ℝ) (M : ℝ) (B : ℝ → ℝ),
      Measurable φ ∧ 0 ≤ M ∧ (∀ x, |φ x| ≤ M) ∧
      ∫ x, |f x - (c + φ x)| ∂m < δ ∧ |c - ∫ y, f y ∂m| < δ ∧
      Tendsto B atTop (𝓝 0) ∧ ∀ t : ℝ, 0 < t → ∀ x : X,
        |kozlovTreschevAverage h t φ x| ≤ B t := by
  have hdense1 : Dense (Lp.simpleFunc ℝ 1 m : Set (Lp ℝ 1 m)) := Lp.simpleFunc.dense (by norm_num)
  obtain ⟨y₁, hy₁_dist, ⟨u, hu_eq⟩⟩ :=
    Metric.dense_iff.mp hdense1 (hf.toL1 f) (δ / 2) (by positivity)
  have hy₁_toL1 : y₁ = (u.integrable_of_isFiniteMeasure).toL1 u := Lp.ext <| by
    rw [← hu_eq]
    exact (AEEqFun.coeFn_mk u u.aestronglyMeasurable).trans
      (u.integrable_of_isFiniteMeasure).coeFn_toL1.symm
  have hL1_fu : ∫ x, |f x - u x| ∂m < δ / 2 := by
    have hsub := hf.sub u.integrable_of_isFiniteMeasure
    have hnorm : ∫ x, |f x - u x| ∂m = ‖hf.toL1 f - y₁‖ := by
      rw [hy₁_toL1, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy₁_dist
    exact hnorm ▸ hy₁_dist
  let u₂ : Lp ℝ 2 m := (u.memLp_of_isFiniteMeasure 2 m).toLp u
  let S := flowCoboundarySubmodule X m
  let w₂ : Lp ℝ 2 m := (S : Submodule ℝ (Lp ℝ 2 m)).starProjection u₂
  let f₀₂ : Lp ℝ 2 m := u₂ - w₂
  have hf₀₂_orth : f₀₂ ∈ (S : Submodule ℝ (Lp ℝ 2 m))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u₂
  have hw₂_mem : w₂ ∈ closure (Submodule.span ℝ (flowSimpleCoboundarySet X m) : Set (Lp ℝ 2 m)) :=
    Submodule.starProjection_apply_mem (S : Submodule ℝ (Lp ℝ 2 m)) u₂
  let f₀ : X → ℝ := (Lp.aestronglyMeasurable f₀₂).mk f₀₂
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f₀₂).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f₀₂ : X → ℝ) =ᵐ[m] f₀ := (Lp.aestronglyMeasurable f₀₂).ae_eq_mk
  have hf₀_inv : ∀ s : ℝ, (fun x ↦ f₀ (s +ᵥ x)) =ᵐ[m] f₀ := fun s ↦ by
    have hkp := flowKoopmanOp_eq_self_of_mem_orthogonal hf₀₂_orth s
    have h1 : (fun x ↦ (f₀₂ : X → ℝ) (s +ᵥ x)) =ᵐ[m] (f₀₂ : X → ℝ) :=
      (flowKoopmanOp_coeFn s f₀₂).symm.trans (by rw [hkp])
    exact ((measurePreserving_vadd s m).quasiMeasurePreserving.ae_eq_comp hf₀_ae.symm).trans
      (h1.trans hf₀_ae)
  obtain ⟨c, hc_ae⟩ := ae_eq_const_of_forall_vadd_ae_eq hf₀_meas hf₀_inv
  obtain ⟨v, hv_span, hdist_v⟩ := Metric.mem_closure_iff.mp hw₂_mem (δ / 2) (by positivity)
  obtain ⟨φ, M, B, hφm, hM_nn, hφ_bd, hφ_ae, hφ_int0, hB_tend, hB_bd⟩ :=
    exists_rep_kozlovTreschev_span hh hv_span
  have hφ_int : Integrable φ m := (MemLp.of_bound hφm.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bd x)).integrable one_le_two
  have hw_L1 : ∫ x, |(w₂ : X → ℝ) x - φ x| ∂m < δ / 2 := by
    have hdiff_ae : ((w₂ - v : Lp ℝ 2 m) : X → ℝ) =ᵐ[m] fun x ↦ (w₂ : X → ℝ) x - φ x := by
      filter_upwards [Lp.coeFn_sub w₂ v, hφ_ae] with x hx1 hx2; rw [hx1, Pi.sub_apply, hx2]
    have hint_eq : ∫ x, |(w₂ : X → ℝ) x - φ x| ∂m = ∫ x, |((w₂ - v : Lp ℝ 2 m) : X → ℝ) x| ∂m :=
      integral_congr_ae (hdiff_ae.symm.mono fun _ h ↦ by simp [h])
    have hdv : ‖w₂ - v‖ < δ / 2 := by simpa [dist_eq_norm] using hdist_v
    exact (hint_eq.trans_le (integral_abs_coeFn_le_L2_prob _)).trans_lt hdv
  have hrem_ae : (fun x ↦ |f x - (c + φ x)|) =ᵐ[m]
      fun x ↦ |(f x - u x) + ((w₂ : X → ℝ) x - φ x)| := by
    filter_upwards [hf₀_ae, hc_ae, (u.memLp_of_isFiniteMeasure 2 m).coeFn_toLp,
      Lp.coeFn_sub u₂ w₂] with x hfx hcx hux hsubx
    have hc_eq : c = u x - (w₂ : X → ℝ) x := by
      have : (f₀₂ : X → ℝ) x = c := hfx.trans hcx
      rw [← this, hsubx, Pi.sub_apply, hux]
    rw [hc_eq]; congr 1; ring
  have hw_sub_int : Integrable (fun x ↦ (w₂ : X → ℝ) x - φ x) m :=
    ((Lp.memLp w₂).integrable one_le_two).sub hφ_int
  have hfu_int : Integrable (fun x ↦ f x - u x) m := hf.sub u.integrable_of_isFiniteMeasure
  have hrem_lt : ∫ x, |f x - (c + φ x)| ∂m < δ :=
    ((integral_congr_ae hrem_ae).trans_le (integral_mono (hfu_int.add hw_sub_int).abs
      (hfu_int.abs.add hw_sub_int.abs) fun _ ↦ abs_add_le _ _)).trans_lt
      ((integral_add hfu_int.abs hw_sub_int.abs).trans_lt
        ((add_lt_add hL1_fu hw_L1).trans_eq (add_halves δ)))
  have hc_diff : |c - ∫ y, f y ∂m| < δ := by
    have hcφ_int : Integrable (fun x ↦ c + φ x) m := (integrable_const c).add hφ_int
    have hint_g : ∫ x, (f x - (c + φ x)) ∂m = (∫ y, f y ∂m) - c := by
      rw [integral_sub hf hcφ_int, integral_add (integrable_const c) hφ_int, hφ_int0, add_zero]
      simp
    exact ((abs_sub_comm _ _).trans (congrArg abs hint_g.symm)).trans_le
      abs_integral_le_integral_abs |>.trans_lt hrem_lt
  exact ⟨c, φ, M, B, hφm, hM_nn, hφ_bd, hrem_lt, hc_diff, hB_tend, hB_bd⟩

private lemma integrable_prod_kozlovTreschev {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X]
    [VAddInvariantMeasure ℝ X m] {h : ℝ → ℝ} (hh : Integrable h volume) (t : ℝ)
    {g : X → ℝ} (hg : Integrable g m) :
    Integrable (fun p : X × ℝ ↦ h p.2 * g ((p.2 * t) +ᵥ p.1)) (m.prod volume) := by
  let Φ : ℝ × X → X := fun p ↦ (p.1 * t) +ᵥ p.2
  have hΦ : Measurable Φ := (measurable_fst.mul_const t).vadd measurable_snd
  have hqmp : QuasiMeasurePreserving Φ (volume.prod m) m :=
    ⟨hΦ.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hms ↦ by
      rw [Measure.map_apply hΦ hs, Measure.prod_apply (hs.preimage hΦ)]
      have h0 : ∀ r : ℝ, m (Prod.mk r ⁻¹' (Φ ⁻¹' s)) = 0 := fun r ↦ by
        change m (((r * t) +ᵥ ·) ⁻¹' s) = 0
        rw [VAddInvariantMeasure.measure_preimage_vadd (r * t) hs, hms]
      simp only [h0, lintegral_zero]⟩
  have haesm : AEStronglyMeasurable (fun p : ℝ × X ↦ h p.1 * g ((p.1 * t) +ᵥ p.2))
      (volume.prod m) :=
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  have hprod : Integrable (fun p : ℝ × X ↦ h p.1 * g ((p.1 * t) +ᵥ p.2)) (volume.prod m) := by
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ haesm.eNorm]
    have hslice : ∀ r : ℝ, ∫⁻ x : X, ‖h r * g ((r * t) +ᵥ x)‖ₑ ∂m =
        ‖h r‖ₑ * ∫⁻ x : X, ‖g x‖ₑ ∂m := fun r ↦ by
      simp_rw [eNorm_mul]
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      congr 1
      have hmp := measurePreserving_vadd (r * t) m
      rw [← lintegral_map' (f := fun x ↦ ‖g x‖ₑ)
        (hg.aestronglyMeasurable.eNorm.mono_ac hmp.map_eq.absolutelyContinuous)
        (measurable_const_vadd (r * t)).aemeasurable, hmp.map_eq]
    simp_rw [hslice]
    rw [lintegral_mul_const'' _ hh.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top hh.hasFiniteIntegral hg.hasFiniteIntegral
  exact hprod.swap

private lemma integral_abs_kozlovTreschev_le {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X]
    [VAddInvariantMeasure ℝ X m] {h : ℝ → ℝ} (hh : Integrable h volume)
    (hh_nn : ∀ r, 0 ≤ h r) (hh1 : ∫ r, h r ∂volume = 1) (t : ℝ)
    {g : X → ℝ} (hg : Integrable g m) :
    ∫ x, |kozlovTreschevAverage h t g x| ∂m ≤ ∫ x, |g x| ∂m := by
  have hprod := integrable_prod_kozlovTreschev hh t hg
  have hprod_abs := hprod.abs
  have hkt_int : Integrable (kozlovTreschevAverage h t g) m := by
    simpa only [kozlovTreschevAverage_def] using hprod.integral_prod_left
  calc ∫ x, |kozlovTreschevAverage h t g x| ∂m
      ≤ ∫ x, (∫ r, |h r * g ((r * t) +ᵥ x)| ∂volume) ∂m :=
        integral_mono hkt_int.abs hprod_abs.integral_prod_left fun _ ↦ abs_integral_le_integral_abs
    _ = ∫ r, (∫ x, |h r * g ((r * t) +ᵥ x)| ∂m) ∂volume := integral_integral_swap hprod_abs
    _ = ∫ r, h r * (∫ x, |g x| ∂m) ∂volume := integral_congr_ae (ae_of_all _ fun r ↦ by
        simp_rw [show ∀ x, |h r * g ((r * t) +ᵥ x)| = h r * |g ((r * t) +ᵥ x)| from
          fun _ ↦ by rw [abs_mul, abs_of_nonneg (hh_nn r)], integral_const_mul]
        congr 1
        have hmp := measurePreserving_vadd (r * t) m
        have hgm : AEStronglyMeasurable (fun x ↦ |g x|) (Measure.map ((r * t) +ᵥ ·) m) := by
          rw [hmp.map_eq]; exact hg.abs.aestronglyMeasurable
        simpa only [Function.comp_apply, hmp.map_eq] using
          (integral_map hmp.measurable.aemeasurable hgm).symm)
    _ = ∫ x, |g x| ∂m := by rw [integral_mul_const, hh1, one_mul]

/-- **Kozlov--Treschev weighted flow $L^1$ ergodic theorem**: for an ergodic probability-preserving
jointly measurable $\mathbb{R}$-flow on $(X, m)$, a nonnegative density $h \in L^1(\mathbb{R})$
with $\int_{\mathbb{R}} h(r)\,\mathrm{d}r = 1$, and any observable $f \in L^1(m)$,
$\int_X |P_t f(x) - \int_X f\,\mathrm{d}m|\,\mathrm{d}m(x) \to 0$ as $t \to \infty$. -/
theorem tendsto_l1_kozlovTreschevAverage_sub_integral
    {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [ErgodicVAdd ℝ X m]
    {h : ℝ → ℝ} (hh : Integrable h volume) (hh_nn : ∀ r, 0 ≤ h r)
    (hh1 : ∫ r, h r ∂volume = 1)
    {f : X → ℝ} (hf : Integrable f m) :
    Tendsto (fun t : ℝ ↦ ∫ x, |kozlovTreschevAverage h t f x - ∫ y, f y ∂m| ∂m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, φ, M, B, hφm, _, hφ_bd, hg_lt, hc_lt, hB_tend, hB_bd⟩ :=
    exists_const_coboundary_l1_approx m hh hf (δ := ε / 3) (by positivity)
  let g : X → ℝ := fun x ↦ f x - (c + φ x)
  have hφ_int : Integrable φ m := (MemLp.of_bound hφm.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bd x)).integrable one_le_two
  have hg_int : Integrable g m := hf.sub ((integrable_const c).add hφ_int)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hB_tend) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
  have hBt_le : B t < ε / 3 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hT₀ t ((le_max_left T₀ 1).trans ht))
  have hae_g_int : ∀ᵐ x ∂m, Integrable (fun r ↦ h r * g ((r * t) +ᵥ x)) volume :=
    (integrable_prod_kozlovTreschev hh t hg_int).prod_right_ae
  have hφ_r_int : ∀ x : X, Integrable (fun r ↦ h r * φ ((r * t) +ᵥ x)) volume := fun x ↦ by
    simpa only [zero_vadd] using integrable_mul_comp_vadd hh hφm hφ_bd t 0 x
  have hae_decomp : ∀ᵐ x ∂m,
      |kozlovTreschevAverage h t f x - ∫ y, f y ∂m| ≤
        (|c - ∫ y, f y ∂m| + B t) + |kozlovTreschevAverage h t g x| := by
    filter_upwards [hae_g_int] with x hxg
    have hc_r_int : Integrable (fun r ↦ h r * c) volume := hh.mul_const c
    have hcφ_int : Integrable (fun r ↦ h r * c + h r * φ ((r * t) +ᵥ x)) volume :=
      hc_r_int.add (hφ_r_int x)
    have hkt_eq : kozlovTreschevAverage h t f x =
        c + kozlovTreschevAverage h t φ x + kozlovTreschevAverage h t g x := by
      rw [kozlovTreschevAverage_apply,
        show (fun r ↦ h r * f ((r * t) +ᵥ x)) =
          fun r ↦ (h r * c + h r * φ ((r * t) +ᵥ x)) + h r * g ((r * t) +ᵥ x) by
          ext r; dsimp [g]; ring,
        integral_add hcφ_int hxg, integral_add hc_r_int (hφ_r_int x),
        integral_mul_const, hh1, one_mul]
      rfl
    rw [hkt_eq, show c + kozlovTreschevAverage h t φ x + kozlovTreschevAverage h t g x -
        ∫ y, f y ∂m = (c - ∫ y, f y ∂m) + kozlovTreschevAverage h t φ x +
          kozlovTreschevAverage h t g x by ring]
    linarith [abs_add_le ((c - ∫ y, f y ∂m) + kozlovTreschevAverage h t φ x)
      (kozlovTreschevAverage h t g x),
      abs_add_le (c - ∫ y, f y ∂m) (kozlovTreschevAverage h t φ x), hB_bd t ht_pos x]
  have hf_kt : Integrable (kozlovTreschevAverage h t f) m := by
    simpa only [kozlovTreschevAverage_def] using
      (integrable_prod_kozlovTreschev hh t hf).integral_prod_left
  have hg_kt : Integrable (kozlovTreschevAverage h t g) m := by
    simpa only [kozlovTreschevAverage_def] using
      (integrable_prod_kozlovTreschev hh t hg_int).integral_prod_left
  have hcB_int : Integrable (fun _ : X ↦ |c - ∫ y, f y ∂m| + B t) m := integrable_const _
  have hint_le : ∫ x, |kozlovTreschevAverage h t f x - ∫ y, f y ∂m| ∂m ≤
      (|c - ∫ y, f y ∂m| + B t) + ∫ x, |kozlovTreschevAverage h t g x| ∂m :=
    (integral_mono_ae (hf_kt.sub (integrable_const _)).abs (hcB_int.add hg_kt.abs)
      hae_decomp).trans_eq (by dsimp only [Pi.add_apply]; rw [integral_add hcB_int hg_kt.abs]; simp)
  have hg_kt_le := integral_abs_kozlovTreschev_le hh hh_nn hh1 t hg_int
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith [hint_le, hc_lt, hBt_le, hg_kt_le, hg_lt]

end KozlovTreschevErgodic

/-! ### 3. Arbitrarily Slow Convergence of Weighted Flow Averages -/

section SlowFlowTheorem

private lemma isAtomless_of_countablySeparated_nullSingleton {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] (ν : Measure X) [IsFiniteMeasure ν]
    [NullSingletonClass ν] : IsAtomless ν := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine isAtomless_iff_forall_not_isAtom.mpr fun A hA_atom ↦ ?_
  rcases hA_atom with ⟨hAm, hApos, hAsub⟩
  have hA_ne : ν A ≠ 0 := hApos.ne'
  classical
  let b : ℕ → Bool := fun n ↦ if ν (A ∩ {x : X | f x n = true}) = ν A then true else false
  let E : ℕ → Set X := fun n ↦ {x : X | f x n = b n}
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
    ((measurable_pi_apply n).comp hf_meas) (measurableSet_singleton (b n))
  have hdiff_zero : ∀ n, ν (A \ E n) = 0 := fun n ↦ by
    have hTm : MeasurableSet {x : X | f x n = true} :=
      ((measurable_pi_apply n).comp hf_meas) (measurableSet_singleton true)
    by_cases htrue : ν (A ∩ {x : X | f x n = true}) = ν A
    · have hb : b n = true := by simp [b, htrue]
      rw [show A \ E n = A \ (A ∩ {x : X | f x n = true}) by ext x; simp [E, hb],
        measure_sdiff inter_subset_left (hAm.inter hTm).nullMeasurableSet (measure_ne_top ν _),
        htrue, tsub_self]
    · have hb : b n = false := by simp [b, htrue]
      have hA_zero : ν (A ∩ {x : X | f x n = true}) = 0 :=
        (hAsub _ inter_subset_left (hAm.inter hTm)).resolve_right htrue
      refine measure_mono_null ?_ hA_zero
      rintro x ⟨hxA, hxE⟩
      cases hfx : f x n
      · exact (hxE (by simp [E, hb, hfx])).elim
      · exact ⟨hxA, hfx⟩
  let C : Set X := A ∩ ⋂ n : ℕ, E n
  have hAC_zero : ν (A \ C) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null hdiff_zero)
    rintro x ⟨hxA, hxC⟩
    have hnot : ¬ ∀ n, x ∈ E n := fun h ↦ hxC ⟨hxA, mem_iInter.mpr h⟩
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    exact mem_iUnion.mpr ⟨n, hxA, hn⟩
  have hsp := measure_sdiff (inter_subset_left : C ⊆ A)
    (hAm.inter (MeasurableSet.iInter hEm)).nullMeasurableSet (measure_ne_top ν C)
  rw [hAC_zero] at hsp
  have hνC : ν C = ν A :=
    le_antisymm (measure_mono inter_subset_left) (tsub_eq_zero_iff_le.mp hsp.symm)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (hνC.symm ▸ hA_ne)
  exact hA_ne (hνC.symm.trans (measure_mono_null
    (fun y hy ↦ hf_inj <| funext fun n ↦ (mem_iInter.mp hy.2 n).trans (mem_iInter.mp hx₀.2 n).symm)
    (measure_singleton x₀)))

private lemma nullSingletonClass_of_tower_slice {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : Measure X) [IsProbabilityMeasure m]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X m] [IsAperiodicVAdd ℝ X m]
    {H : ℝ} (hH : 0 < H) {F : Set X} {ν₀ : Measure X} (hν₀_compl : ν₀ Fᶜ = 0)
    (htube : ∀ (E : Set X), MeasurableSet E → E ⊆ F →
      ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Ico 0 H →
      MeasurableSet (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) ∧
        m (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) = ν₀ E * volume S) :
    NullSingletonClass ν₀ := ⟨fun x₀ ↦ by
  by_cases hxF : x₀ ∈ F
  · by_contra hne0
    have hpos0 : 0 < ν₀ {x₀} := pos_iff_ne_zero.mpr hne0
    obtain ⟨hT₀m, hT₀_eq⟩ := htube {x₀} (measurableSet_singleton x₀) (singleton_subset_iff.mpr hxF)
      (Ico 0 (H / 2)) measurableSet_Ico (fun r hr ↦ ⟨hr.1, hr.2.trans_le (by linarith)⟩)
    let T₀ : Set X := ⋃ t ∈ Ico 0 (H / 2), (t +ᵥ · : X → X) '' ({x₀} : Set X)
    have hT₀_pos : 0 < m T₀ := by
      rw [show m T₀ = ν₀ {x₀} * volume (Ico 0 (H / 2)) from hT₀_eq, Real.volume_Ico, sub_zero]
      exact ENNReal.mul_pos hpos0.ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_cases hper : ∃ g : ℝ, g ≠ 0 ∧ g +ᵥ x₀ = x₀
    · obtain ⟨g, hg0, hgx₀⟩ := hper
      have haper_null : m {y : X | ∃ g' : ℝ, g' ≠ 0 ∧ g' +ᵥ y = y} = 0 :=
        isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq.mp
          (inferInstance : IsAperiodicVAdd ℝ X m)
      have hT₀_sub : T₀ ⊆ {y : X | ∃ g' : ℝ, g' ≠ 0 ∧ g' +ᵥ y = y} := by
        intro y hy
        rcases mem_iUnion₂.mp hy with ⟨t, _, z₀, hz₀, rfl⟩
        rw [mem_singleton_iff.mp hz₀]
        exact ⟨g, hg0, by rw [← add_vadd, add_comm g t, add_vadd, hgx₀]⟩
      exact hT₀_pos.ne' (measure_mono_null hT₀_sub haper_null)
    · push Not at hper
      let B : ℕ → Set X := fun n ↦ ((-((n : ℝ) * H)) +ᵥ · : X → X) ⁻¹' T₀
      have hBm : ∀ n, MeasurableSet (B n) := fun _ ↦ hT₀m.preimage (measurable_const_vadd _)
      have hB_eq : ∀ n, m (B n) = m T₀ := fun n ↦
        VAddInvariantMeasure.measure_preimage_vadd (-((n : ℝ) * H)) hT₀m
      have hB_disj : Pairwise (Disjoint on B) := fun n₁ n₂ hne ↦ Set.disjoint_left.mpr
        fun z hz1 hz2 ↦ by
          rcases mem_iUnion₂.mp hz1 with ⟨t₁, ht₁, z₁, hz₁, heq1⟩
          rcases mem_iUnion₂.mp hz2 with ⟨t₂, ht₂, z₂, hz₂, heq2⟩
          rw [mem_singleton_iff.mp hz₁] at heq1; rw [mem_singleton_iff.mp hz₂] at heq2
          have hz1 : z = ((n₁ : ℝ) * H + t₁) +ᵥ x₀ := by
            simpa [← add_vadd] using congrArg (((n₁ : ℝ) * H) +ᵥ · : X → X) heq1.symm
          have hz2 : z = ((n₂ : ℝ) * H + t₂) +ᵥ x₀ := by
            simpa [← add_vadd] using congrArg (((n₂ : ℝ) * H) +ᵥ · : X → X) heq2.symm
          have hz12 : ((n₁ : ℝ) * H + t₁) +ᵥ x₀ = ((n₂ : ℝ) * H + t₂) +ᵥ x₀ := hz1.symm.trans hz2
          have hdiff_vadd : (((n₁ : ℝ) * H + t₁) - ((n₂ : ℝ) * H + t₂)) +ᵥ x₀ = x₀ := by
            have h3 := congrArg ((-((n₂ : ℝ) * H + t₂)) +ᵥ · : X → X) hz12
            simp only [← add_vadd, neg_add_cancel, zero_vadd] at h3; convert h3 using 2; ring
          have htime_ne : ((n₁ : ℝ) * H + t₁) - ((n₂ : ℝ) * H + t₂) ≠ 0 := by
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have : (n₁ : ℝ) + 1 ≤ n₂ := by exact_mod_cast hlt
              nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
            · have : (n₂ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hlt
              nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
          exact hper _ htime_ne hdiff_vadd
      have hsum_top : (∑' n : ℕ, m (B n)) = ⊤ := by
        simp_rw [hB_eq]; exact ENNReal.tsum_const_eq_top_of_ne_zero hT₀_pos.ne'
      have hsum_le : (∑' n : ℕ, m (B n)) ≤ 1 := (measure_iUnion hB_disj hBm).symm.trans_le
        ((measure_mono (subset_univ _)).trans_eq measure_univ)
      rw [hsum_top] at hsum_le; simp at hsum_le
  · exact le_antisymm ((measure_mono (singleton_subset_iff.mpr hxF)).trans_eq hν₀_compl) bot_le⟩

private lemma exists_tower_subbase_of_le_half {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] (m : Measure X) [IsProbabilityMeasure m]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X m] [IsAperiodicVAdd ℝ X m]
    {L : ℝ} (hL : 0 < L) {w : ℝ} (hw_pos : 0 < w) (hw_le : w ≤ 1 / 2) :
    ∃ V I_core : Set X,
      MeasurableSet V ∧ MeasurableSet I_core ∧
      m V = ENNReal.ofReal w ∧ m.real V = w ∧
      m.real I_core = (3 / 4) * w ∧
      ∀ y ∈ I_core, ∀ t ∈ Icc (-L) L, t +ᵥ y ∈ V := by
  have : MeasurableSingletonClass X :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  let H : ℝ := 8 * L
  have hH : 0 < H := by positivity
  obtain ⟨F, ν₀, hFm, hν₀_fin, hν₀_compl, hdisj, hTm, hcompl, hslice, hdisint⟩ :=
    exists_continuous_rokhlin_tower (μ := m) hH (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)
  let T_tower : Set X := ⋃ t ∈ Ico 0 H, (t +ᵥ · : X → X) '' F
  have hT_ge : (1 / 2 : ℝ≥0∞) ≤ m T_tower := by
    have hcov : m Set.univ ≤ m T_tower + m (Set.univ \ T_tower) :=
      (measure_mono fun x _ ↦ (em (x ∈ T_tower)).elim Or.inl fun hx ↦ Or.inr ⟨trivial, hx⟩).trans
        (measure_union_le _ _)
    rw [measure_univ] at hcov
    by_contra hnot
    have hsum_lt : m T_tower + m (Set.univ \ T_tower) < 1 / 2 + 1 / 2 :=
      ENNReal.add_lt_add (lt_of_not_ge hnot) hcompl
    rw [ENNReal.add_halves] at hsum_lt
    exact lt_irrefl _ (hcov.trans_lt hsum_lt)
  let Q_H := {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) < H}
  let S_q : Q_H → Set X := fun q ↦ ⋃ t ∈ Ico (q.1 : ℝ) H, (t +ᵥ · : X → X) '' F
  have hSq_m : ∀ q : Q_H, MeasurableSet (S_q q) := fun q ↦
    (hslice (Ico (q.1 : ℝ) H) measurableSet_Ico (Ico_subset_Ico_left q.2.1)).1
  let τ : X → ℝ := fun z ↦
    (⨆ q : Q_H, (S_q q).indicator (fun _ ↦ ENNReal.ofReal (q.1 : ℝ)) z).toReal
  have hτm : Measurable τ :=
    (Measurable.iSup fun q ↦ measurable_const.indicator (hSq_m q)).ennreal_toReal
  have hτ_val : ∀ x ∈ F, ∀ u ∈ Ico 0 H, τ (u +ᵥ x) = u := fun x hx u hu ↦ by
    have hle : (⨆ q : Q_H, (S_q q).indicator (fun _ ↦ ENNReal.ofReal (q.1 : ℝ)) (u +ᵥ x)) ≤
        ENNReal.ofReal u := iSup_le fun q ↦ by
      by_cases hz : u +ᵥ x ∈ S_q q
      · rw [indicator_of_mem hz]
        rcases mem_iUnion₂.mp hz with ⟨t, htI, x', hx', heq⟩
        have htu : t = u := by_contra fun hne ↦ Set.disjoint_left.mp
          (hdisj t ⟨q.2.1.trans htI.1, htI.2⟩ u hu hne) ⟨x', hx', rfl⟩ ⟨x, hx, heq.symm⟩
        exact ENNReal.ofReal_le_ofReal (htu ▸ htI.1)
      · rw [indicator_of_notMem hz]; exact bot_le
    have hge : ENNReal.ofReal u ≤
        ⨆ q : Q_H, (S_q q).indicator (fun _ ↦ ENNReal.ofReal (q.1 : ℝ)) (u +ᵥ x) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · simp
      · refine le_of_forall_lt fun b hb ↦ ?_
        obtain ⟨r, hr_nn, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = b :=
          ⟨b.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb.trans_le le_top).ne⟩
        obtain ⟨q, hqr, hqu⟩ := exists_rat_btwn ((ENNReal.ofReal_lt_ofReal_iff hu_pos).mp hb)
        let qH : Q_H := ⟨q, hr_nn.trans hqr.le, hqu.trans hu.2⟩
        have hz_mem : u +ᵥ x ∈ S_q qH := mem_iUnion₂.mpr ⟨u, ⟨hqu.le, hu.2⟩, x, hx, rfl⟩
        exact ((ENNReal.ofReal_lt_ofReal_iff (hr_nn.trans_lt hqr)).mpr hqr).trans_le <|
          (by rw [indicator_of_mem hz_mem] :
            ENNReal.ofReal (q : ℝ) =
              (S_q qH).indicator (fun _ ↦ ENNReal.ofReal (q : ℝ)) (u +ᵥ x)).trans_le
          (le_iSup
            (fun q' : Q_H ↦ (S_q q').indicator (fun _ ↦ ENNReal.ofReal (q'.1 : ℝ)) (u +ᵥ x)) qH)
    simp [τ, le_antisymm hle hge, hu.1]
  have htube_meas_apply : ∀ (E : Set X), MeasurableSet E → E ⊆ F →
      ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Ico 0 H →
      MeasurableSet (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) ∧
        m (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) = ν₀ E * volume S := by
    intro E hEm hEF S hSm hSH
    have hW_eq : (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) =
        T_tower ∩ ((fun y ↦ (-τ y) +ᵥ y) ⁻¹' E) ∩ (τ ⁻¹' S) := by
      ext y; simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨t, htS, x, hxE, hxy⟩ ↦ ?_,
        fun ⟨⟨_, hyE⟩, hyS⟩ ↦ ⟨τ y, hyS, (-τ y) +ᵥ y, hyE, by simp⟩⟩
      subst hxy; have hτx := hτ_val x (hEF hxE) t (hSH htS)
      exact ⟨⟨mem_iUnion₂.mpr ⟨t, hSH htS, x, hEF hxE, rfl⟩, by simpa [hτx] using hxE⟩,
        by rwa [hτx]⟩
    have hWm : MeasurableSet (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) := by
      rw [hW_eq]; exact (hTm.inter ((hτm.neg.vadd measurable_id) hEm)).inter (hτm hSm)
    refine ⟨hWm, ?_⟩
    have hWT : (⋃ t ∈ S, (t +ᵥ · : X → X) '' E) ⊆ T_tower := by
      rw [hW_eq]; exact inter_subset_left.trans inter_subset_left
    have hd := hdisint ((⋃ t ∈ S, (t +ᵥ · : X → X) '' E).indicator 1) (measurable_one.indicator hWm)
    rw [lintegral_indicator_one hWm, Measure.restrict_apply hWm, inter_eq_left.mpr hWT] at hd
    rw [hd]
    have hinner : ∀ x ∈ F,
        (∫⁻ t in Ico 0 H, (⋃ u ∈ S, (u +ᵥ · : X → X) '' E).indicator (1 : X → ℝ≥0∞)
          (t +ᵥ x) ∂volume) = E.indicator (1 : X → ℝ≥0∞) x * volume S := fun x hxF ↦ by
      have hcongr : ∀ t ∈ Ico 0 H,
          (⋃ u ∈ S, (u +ᵥ · : X → X) '' E).indicator (1 : X → ℝ≥0∞) (t +ᵥ x) =
            E.indicator 1 x * S.indicator 1 t := fun t htI ↦ by
        have hmem_iff : t +ᵥ x ∈ (⋃ u ∈ S, (u +ᵥ · : X → X) '' E) ↔ x ∈ E ∧ t ∈ S := by
          rw [hW_eq, mem_inter_iff, mem_inter_iff, mem_preimage, mem_preimage, hτ_val x hxF t htI,
            neg_vadd_vadd]
          exact ⟨fun ⟨⟨_, hxE⟩, htS⟩ ↦ ⟨hxE, htS⟩,
            fun ⟨hxE, htS⟩ ↦ ⟨⟨mem_iUnion₂.mpr ⟨t, htI, x, hxF, rfl⟩, hxE⟩, htS⟩⟩
        by_cases hmem : x ∈ E ∧ t ∈ S
        · rw [indicator_of_mem (hmem_iff.mpr hmem), indicator_of_mem hmem.1,
            indicator_of_mem hmem.2]; simp
        · rw [indicator_of_notMem (mt hmem_iff.mp hmem)]
          by_cases hxE : x ∈ E
          · simp [show t ∉ S from fun htS ↦ hmem ⟨hxE, htS⟩]
          · simp [hxE]
      rw [setLIntegral_congr_fun measurableSet_Ico hcongr,
        lintegral_const_mul _ (measurable_one.indicator hSm),
        lintegral_indicator_one hSm, Measure.restrict_apply hSm, inter_eq_left.mpr hSH]
    rw [setLIntegral_congr_fun hFm hinner, lintegral_mul_const _ (measurable_one.indicator hEm),
      lintegral_indicator_one hEm, Measure.restrict_apply hEm, inter_eq_left.mpr hEF]
  have : NullSingletonClass ν₀ := nullSingletonClass_of_tower_slice m hH hν₀_compl htube_meas_apply
  have : IsAtomless ν₀ := isAtomless_of_countablySeparated_nullSingleton ν₀
  have hTF : m T_tower = ν₀ F * ENNReal.ofReal H := by
    dsimp only [T_tower]
    rw [(hslice (Ico 0 H) measurableSet_Ico Subset.rfl).2, Real.volume_Ico, sub_zero]
  have htarget_le : ENNReal.ofReal (w / H) ≤ ν₀ F := by
    have hH_enn_pos : 0 < ENNReal.ofReal H := ENNReal.ofReal_pos.mpr hH
    have hw_le_TF : ENNReal.ofReal w ≤ ν₀ F * ENNReal.ofReal H := by
      rw [← hTF]
      have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      exact (ENNReal.ofReal_le_ofReal hw_le).trans (hhalf.symm ▸ hT_ge)
    calc ENNReal.ofReal (w / H)
        = ENNReal.ofReal w * (ENNReal.ofReal H)⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hw_pos.le, ENNReal.ofReal_inv_of_pos hH]
      _ ≤ (ν₀ F * ENNReal.ofReal H) * (ENNReal.ofReal H)⁻¹ := by gcongr
      _ = ν₀ F := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hH_enn_pos.ne' ENNReal.ofReal_ne_top, mul_one]
  obtain ⟨E, hEm, hEF, hνE⟩ := IsAtomless.exists_subset_measure_eq (μ := ν₀) hFm htarget_le
  let V := ⋃ t ∈ Ico 0 H, (t +ᵥ · : X → X) '' E
  let I_core := ⋃ t ∈ Ico L (H - L), (t +ᵥ · : X → X) '' E
  obtain ⟨hVm, hmV_raw⟩ := htube_meas_apply E hEm hEF (Ico 0 H) measurableSet_Ico Subset.rfl
  obtain ⟨hIm, hmI_raw⟩ := htube_meas_apply E hEm hEF (Ico L (H - L)) measurableSet_Ico
    (fun r hr ↦ ⟨hL.le.trans hr.1, hr.2.trans_le (by dsimp [H]; linarith)⟩)
  have hmV : m V = ENNReal.ofReal w := by
    rw [show m V = ν₀ E * volume (Ico 0 H) from hmV_raw, hνE, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (div_nonneg hw_pos.le hH.le), div_mul_cancel₀ w hH.ne']
  have hmI_real : m.real I_core = (3 / 4) * w := by
    have hlen : H - L - L = (3 / 4) * H := by dsimp [H]; ring
    have hmI : m I_core = ENNReal.ofReal ((3 / 4) * w) := by
      rw [show m I_core = ν₀ E * volume (Ico L (H - L)) from hmI_raw, hνE, Real.volume_Ico, hlen,
        ← ENNReal.ofReal_mul (div_nonneg hw_pos.le hH.le),
        show (w / H) * ((3 / 4) * H) = (3 / 4) * w by field_simp [hH.ne']]
    rw [measureReal_def, hmI, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨V, I_core, hVm, hIm, hmV,
    by rw [measureReal_def, hmV, ENNReal.toReal_ofReal hw_pos.le], hmI_real, fun y hy t ht ↦ ?_⟩
  rcases mem_iUnion₂.mp hy with ⟨u, huI, x, hxE, rfl⟩
  exact mem_iUnion₂.mpr ⟨t + u, ⟨by linarith [ht.1, huI.1], by linarith [ht.2, huI.2]⟩,
    x, hxE, add_vadd t u x⟩

private lemma exists_pos_measureReal_compl_Icc_lt (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ρ.real (Icc (-L) L)ᶜ < δ := by
  let K : ℕ → Set ℝ := fun m ↦ (Icc (-(m + 1 : ℝ)) (m + 1 : ℝ))ᶜ
  have hKm : ∀ m, NullMeasurableSet (K m) ρ := fun _ ↦ measurableSet_Icc.compl.nullMeasurableSet
  have hK_anti : Antitone K := fun m₁ m₂ hm ↦ compl_subset_compl.mpr <|
    Icc_subset_Icc (by have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm; linarith)
      (by have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm; linarith)
  have hK_inter : (⋂ m : ℕ, K m) = ∅ := by
    ext r; simp only [mem_iInter, mem_empty_iff_false, iff_false, K, mem_compl_iff, mem_Icc]
    push Not
    obtain ⟨m, hm⟩ := exists_nat_gt |r|
    exact ⟨m, by linarith [(abs_le.mp hm.le).1], by linarith [(abs_le.mp hm.le).2]⟩
  have htend := tendsto_measure_iInter_atTop hKm hK_anti ⟨0, measure_ne_top ρ _⟩
  rw [hK_inter, measure_empty] at htend
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  refine ⟨(m + 1 : ℝ), by positivity, ?_⟩
  rw [measureReal_def]
  exact ((ENNReal.toReal_lt_toReal (measure_ne_top ρ _) ENNReal.ofReal_ne_top).mpr hm).trans_eq
    (ENNReal.toReal_ofReal hδ.le)

/-- **Arbitrarily slow $L^1$ convergence of weighted flow averages (general aperiodic form)**:
for any aperiodic jointly measurable probability-preserving $\mathbb{R}$-flow on a countably
separated probability space $(X, m)$, any sequence of Borel probability measures $\nu_n$ on
$\mathbb{R}$, any sequence $a_n \to 0$, any measurable set $A' \subseteq X$ with $m(A') > 0$, and
any $\varepsilon > 0$, there exists a measurable set $A \subseteq X$ with
$m(A' \triangle A) < \varepsilon$ such that
$\{n \in \mathbb{N} \mid a_n < \int_X |P_{\nu_n} \mathbf{1}_A(x) - m(A)|\,\mathrm{d}m(x)\}$
is infinite. -/
theorem exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X m]
    [IsAperiodicVAdd ℝ X m]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set X, MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧
      {n : ℕ | a n < ∫ x,
        |weightedFlowAverage (ν n) (A.indicator 1) x - m.real A| ∂m}.Infinite := by
  classical
  let μ₀ : ℝ := m.real A'
  have hμ₀_pos : 0 < μ₀ := ENNReal.toReal_pos hA'pos.ne' (measure_ne_top m A')
  let b : ℕ → ℝ := fun n ↦ max (a n) (1 / (n + 1 : ℝ))
  have hb_pos : ∀ n, 0 < b n := fun n ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have ha_le_b : ∀ n, a n ≤ b n := fun n ↦ le_max_left _ _
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using ha.max hinv
  let η : ℝ := min (ε / 2) (μ₀ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let M : ℝ := 8 / μ₀
  have hM_pos : 0 < M := by positivity
  have hMb_tend : Tendsto (fun n ↦ M * b n) atTop (𝓝 0) := by simpa using hb_tend.const_mul M
  let bound_k : ℕ → ℝ := fun k ↦ min (1 / 2) ((η / 2) * (1 / 2 : ℝ) ^ k)
  have hex_N : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * b n ≤ bound_k k := fun k ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hMb_tend) (bound_k k)
      (lt_min (by positivity) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hM_pos (hb_pos n))] at hlt
    exact hlt.le
  let nSeq : ℕ → ℕ := Nat.rec (Classical.choose (hex_N 0))
    fun k prev ↦ max (prev + 1) (Classical.choose (hex_N (k + 1)))
  have hnSeq_mono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hnSeq_bd : ∀ k : ℕ, M * b (nSeq k) ≤ bound_k k := fun k ↦ by
    cases k with
    | zero => exact Classical.choose_spec (hex_N 0) _ le_rfl
    | succ k => exact Classical.choose_spec (hex_N (k + 1)) _ (le_max_right _ _)
  choose L hL_pos hL_tail using fun k : ℕ ↦
    exists_pos_measureReal_compl_Icc_lt (ν (nSeq k)) (δ := μ₀ / 4) (by positivity)
  choose V I_core hVm hIm hmV _ hmI_real hcore_in using fun k : ℕ ↦
    exists_tower_subbase_of_le_half m (hL_pos k) (mul_pos hM_pos (hb_pos (nSeq k)))
      ((hnSeq_bd k).trans (min_le_left _ _))
  let U : Set X := ⋃ k : ℕ, V k
  have hUm : MeasurableSet U := MeasurableSet.iUnion hVm
  let A : Set X := A' \ U
  have hAm : MeasurableSet A := hA'm.diff hUm
  have hmU_le : m U ≤ ENNReal.ofReal η := by
    calc m U
        ≤ ∑' k : ℕ, m (V k) := measure_iUnion_le V
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (η / 2) * (2⁻¹ : ℝ≥0∞) ^ k := by
          gcongr with k
          rw [hmV k]
          calc ENNReal.ofReal (M * b (nSeq k))
              ≤ ENNReal.ofReal ((η / 2) * (1 / 2 : ℝ) ^ k) :=
                ENNReal.ofReal_le_ofReal ((hnSeq_bd k).trans (min_le_right _ _))
            _ = ENNReal.ofReal (η / 2) * (2⁻¹ : ℝ≥0∞) ^ k := by
                rw [ENNReal.ofReal_mul (by positivity)]; congr 1
                rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
                  ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
      _ = ENNReal.ofReal (η / 2) * 2 := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      _ = ENNReal.ofReal η := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hmU_real : m.real U ≤ η :=
    measureReal_def m U ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmU_le).trans_eq
      (ENNReal.toReal_ofReal hη_pos.le)
  have hsymm_sub : A' ∆ A ⊆ U := fun x hx ↦
    hx.elim (fun ⟨hxA', hxnotA⟩ ↦ by_contra fun hxnotU ↦ hxnotA ⟨hxA', hxnotU⟩)
      fun ⟨hxA, hxnotA'⟩ ↦ (hxnotA' hxA.1).elim
  have hsymm_lt : m.real (A' ∆ A) < ε :=
    (measureReal_mono hsymm_sub (measure_ne_top m U)).trans_lt (hmU_real.trans_lt hη_lt_ε)
  have hmA_ge : μ₀ / 2 ≤ m.real A := by
    have hcov : A' ⊆ A ∪ U := fun x hxA' ↦
      (em (x ∈ U)).elim Or.inr fun hxU ↦ Or.inl ⟨hxA', hxU⟩
    have hle := (measureReal_mono hcov (measure_ne_top m _)).trans (measureReal_union_le A U)
    linarith [hmU_real, min_le_right (ε / 2) (μ₀ / 2)]
  refine ⟨A, hAm, hsymm_lt, (Set.infinite_range_of_injective hnSeq_mono.injective).mono ?_⟩
  rintro _ ⟨k, rfl⟩
  change a (nSeq k) < ∫ x, |weightedFlowAverage (ν (nSeq k)) (A.indicator 1) x - m.real A| ∂m
  have hw_int : Integrable (fun x ↦
      weightedFlowAverage (ν (nSeq k)) (A.indicator 1) x - m.real A) m :=
    (integrable_weightedFlowAverage ((integrable_const (1 : ℝ)).indicator hAm)).sub
      (integrable_const _)
  have hcore_bound : ∀ y ∈ I_core k,
      μ₀ / 4 ≤ |weightedFlowAverage (ν (nSeq k)) (A.indicator 1) y - m.real A| := fun y hy ↦ by
    have hslice_int : Integrable (fun t : ℝ ↦ A.indicator (1 : X → ℝ) (t +ᵥ y)) (ν (nSeq k)) := by
      have hm_s : Measurable (fun t : ℝ ↦ A.indicator (1 : X → ℝ) (t +ᵥ y)) :=
        (measurable_const.indicator hAm).comp (measurable_vadd_const y)
      refine (integrable_const (1 : ℝ)).mono' hm_s.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t +ᵥ y ∈ A <;> simp [ht]
    have hp_le : weightedFlowAverage (ν (nSeq k)) (A.indicator 1) y ≤
        (ν (nSeq k)).real (Icc (-L k) (L k))ᶜ := by
      rw [weightedFlowAverage_apply]
      refine (integral_mono hslice_int
        ((integrable_const (1 : ℝ)).indicator measurableSet_Icc.compl) fun t ↦ ?_).trans_eq
        (integral_indicator_one measurableSet_Icc.compl)
      by_cases htI : t ∈ Icc (-L k) (L k)
      · have hnotA : t +ᵥ y ∉ A := fun hA_mem ↦
          hA_mem.2 (mem_iUnion.mpr ⟨k, hcore_in k y hy t htI⟩)
        simp [htI, hnotA]
      · by_cases htA : t +ᵥ y ∈ A <;> simp [htI, htA]
    have hsub_ge : μ₀ / 4 ≤ m.real A - weightedFlowAverage (ν (nSeq k)) (A.indicator 1) y := by
      linarith [hmA_ge, hp_le.trans_lt (hL_tail k)]
    exact hsub_ge.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hint_ge : (3 / 2) * b (nSeq k) ≤
      ∫ x, |weightedFlowAverage (ν (nSeq k)) (A.indicator 1) x - m.real A| ∂m := by
    calc (3 / 2) * b (nSeq k)
        = ∫ _x in I_core k, (μ₀ / 4) ∂m := by
            rw [setIntegral_const, smul_eq_mul, hmI_real k]; dsimp [M]
            field_simp [hμ₀_pos.ne']; ring
      _ ≤ ∫ x in I_core k,
            |weightedFlowAverage (ν (nSeq k)) (A.indicator 1) x - m.real A| ∂m :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top m _) (hC := by simp))
            hw_int.abs.integrableOn (hIm k) hcore_bound
      _ ≤ ∫ x, |weightedFlowAverage (ν (nSeq k)) (A.indicator 1) x - m.real A| ∂m :=
          setIntegral_le_integral hw_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  linarith [ha_le_b (nSeq k), hint_ge, hb_pos (nSeq k)]

/-- **Arbitrarily slow $L^1$ convergence of weighted flow averages (ergodic aperiodic form)**:
specialization of `exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage` to an ergodic
and aperiodic probability-preserving $\mathbb{R}$-flow on a countably separated space. -/
theorem exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage_of_ergodicVAdd
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [ErgodicVAdd ℝ X m]
    [IsAperiodicVAdd ℝ X m]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {A' : Set X} (hA'm : MeasurableSet A') (hA'pos : 0 < m A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set X, MeasurableSet A ∧ m.real (A' ∆ A) < ε ∧
      {n : ℕ | a n < ∫ x,
        |weightedFlowAverage (ν n) (A.indicator 1) x - m.real A| ∂m}.Infinite :=
  exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage m ν ha hA'm hA'pos hε

end SlowFlowTheorem

/-! ### 4. Periodic Circle Counterexample and Irrational $2$-Torus Witness -/

section FlowWitnesses

/-- **Periodic ergodic circle-flow counterexample**: on $X = \mathbb{R}/\mathbb{Z}$ with Haar
probability measure `volume`, unit-speed rotation $t +ᵥ x = (t \bmod 1) + x$ is ergodic on an
atomless countably separated probability space yet fails `IsAperiodicVAdd ℝ (AddCircle 1) volume`,
and for $\nu_n = \frac{1}{n + 1} \mathrm{volume}|_{[0, n + 1]}$, every measurable set
$A \subseteq \mathbb{R}/\mathbb{Z}$ satisfies $P_{\nu_n} \mathbf{1}_A(x) = \mathrm{volume}(A)$
identically for all $n \in \mathbb{N}$ and $x \in \mathbb{R}/\mathbb{Z}$. -/
theorem exists_periodic_ergodic_flow_counterexample :
    IsAtomless (volume : Measure (AddCircle (1 : ℝ))) ∧
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) ∧
    MeasurableSpace.CountablySeparated (AddCircle (1 : ℝ)) ∧
    ErgodicVAdd ℝ (AddCircle (1 : ℝ)) volume ∧
    ¬ IsAperiodicVAdd ℝ (AddCircle (1 : ℝ)) volume ∧
    ∃ ν : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ν n)) ∧
      (∀ (A : Set (AddCircle (1 : ℝ))), MeasurableSet A →
        ∀ (n : ℕ) (x : AddCircle (1 : ℝ)),
          weightedFlowAverage (ν n) (A.indicator 1) x = volume.real A) ∧
      ∀ (A : Set (AddCircle (1 : ℝ))), MeasurableSet A →
        ¬ {n : ℕ | 1 / (n + 1 : ℝ) <
          ∫ x, |weightedFlowAverage (ν n) (A.indicator 1) x - volume.real A| ∂volume}.Infinite := by
  have : NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) := ⟨fun x ↦ by
    have hcb : ({x} : Set (AddCircle (1 : ℝ))) ⊆ Metric.closedBall x 0 :=
      singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl)
    refine le_antisymm ((measure_mono hcb).trans_eq ?_) bot_le
    rw [AddCircle.volume_closedBall]; simp⟩
  have hAtom : IsAtomless (volume : Measure (AddCircle (1 : ℝ))) :=
    isAtomless_iff_nullSingletonClass.mpr inferInstance
  have hInv : VAddInvariantMeasure ℝ (AddCircle (1 : ℝ)) volume :=
    ⟨fun t s hs ↦ (measurePreserving_add_left volume (t : AddCircle (1 : ℝ))).measure_preimage
      hs.nullMeasurableSet⟩
  have hErg : ErgodicVAdd ℝ (AddCircle (1 : ℝ)) volume :=
    { toVAddInvariantMeasure := hInv
      aeconst_of_forall_preimage_vadd_ae_eq := fun {s} hsm hs ↦ by
        refine ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq
          (G := AddCircle (1 : ℝ)) hsm fun g ↦ ?_
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ g
        exact hs t }
  let ν : ℕ → Measure ℝ :=
    fun n ↦ (ENNReal.ofReal (n + 1 : ℝ))⁻¹ • volume.restrict (Icc 0 (n + 1 : ℝ))
  have hν_prob : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ ⟨by
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    simp only [ν, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hn_pos).ne' ENNReal.ofReal_ne_top⟩
  have hident : ∀ (A : Set (AddCircle (1 : ℝ))), MeasurableSet A →
      ∀ (n : ℕ) (x : AddCircle (1 : ℝ)),
        weightedFlowAverage (ν n) (A.indicator 1) x = volume.real A := fun A hAm n x ↦ by
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [weightedFlowAverage_apply]
    dsimp only [ν]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hn_pos.le, smul_eq_mul,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hn_pos.le]
    let φ : AddCircle (1 : ℝ) → ℝ := fun z ↦ A.indicator 1 (z + x)
    have hφ_int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ φ (t : AddCircle (1 : ℝ)))
        volume a b := fun a b ↦ by
      rw [intervalIntegrable_iff]
      have hm : Measurable (fun t : ℝ ↦ φ (t : AddCircle (1 : ℝ))) :=
        ((measurable_const.indicator hAm).comp (measurable_id.add measurable_const)).comp
          AddCircle.measurable_mk'
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (uIoc a b) volume :=
        integrableOn_const (hs := by simp) (hC := by simp)
      refine hconst.mono' hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      by_cases ht : (t : AddCircle (1 : ℝ)) + x ∈ A <;> simp [φ, ht]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ)) (n := n + 1) fun k _ ↦ hφ_int (k : ℝ) ((k + 1 : ℕ) : ℝ)
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum
    have hexpr : (∫ t in (0 : ℝ)..((n : ℝ) + 1), A.indicator 1 (t +ᵥ x) ∂volume) =
        ∫ t in (0 : ℝ)..((n : ℝ) + 1), φ (t : AddCircle (1 : ℝ)) ∂volume := rfl
    rw [hexpr, ← hsum]
    have hunit : ∀ k : ℕ, (∫ t in (k : ℝ)..((k : ℝ) + 1), φ (t : AddCircle (1 : ℝ)) ∂volume) =
        volume.real A := fun k ↦ by
      rw [AddCircle.intervalIntegral_preimage (1 : ℝ) (k : ℝ) φ]
      change (∫ z : AddCircle (1 : ℝ),
        A.indicator (1 : AddCircle (1 : ℝ) → ℝ) (z + x) ∂volume) = volume.real A
      rw [integral_add_right_eq_self
        (fun z : AddCircle (1 : ℝ) ↦ A.indicator (1 : AddCircle (1 : ℝ) → ℝ) z) x,
        integral_indicator_one hAm]
    simp_rw [hunit]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel_left₀ hn_pos.ne']
  refine ⟨hAtom, inferInstance, inferInstance, hErg, not_isAperiodicVAdd_addCircle_one,
    ν, hν_prob, hident, fun A hAm hinf ↦ hinf (Set.Finite.subset Set.finite_empty fun n hn ↦ ?_)⟩
  simp only [Set.mem_ofPred_eq, hident A hAm n, sub_self, abs_zero, integral_zero] at hn
  linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]

/-- **Ergodicity of the irrational linear flow $(1, \sqrt{2})$ on `UnitAddTorus (Fin 2)`**: the
continuous-time linear flow `(t, x) ↦ x + t • (1, √2) mod ℤ²` on `UnitAddTorus (Fin 2)` is ergodic
with respect to Haar probability measure `volume`. -/
theorem ergodicVAdd_torusLinear_one_sqrt_two :
    @ErgodicVAdd ℝ (UnitAddTorus (Fin 2)) (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd _
      volume := by
  have : MeasurableAdd₂ UnitAddCircle := ⟨continuous_add.measurable⟩
  have : MeasurableAdd₂ (UnitAddTorus (Fin 2)) := ⟨continuous_add.measurable⟩
  have : MeasurableNeg (UnitAddTorus (Fin 2)) := ⟨continuous_neg.measurable⟩
  refine @ErgodicVAdd.mk ℝ (UnitAddTorus (Fin 2))
    (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd _ volume
    (vaddInvariantMeasure_torusLinear ![1, Real.sqrt 2]) fun {s} hsm hs ↦
      aeconst_of_dense_setOfPred_preimage_vadd_ae (M := UnitAddTorus (Fin 2))
        hsm.nullMeasurableSet ((UnitAddTorus.denseRange_pos_smul_torusMk
          UnitAddTorus.linearIndependent_vecCons_one_sqrt_two).mono ?_)
  rintro _ ⟨r, rfl⟩
  rw [Set.mem_ofPred, show (UnitAddTorus.torusMk ((r : ℝ) • ![1, Real.sqrt 2]) +ᵥ ·) =
      (@VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd (r : ℝ) ·) by
    ext x i
    rw [vadd_eq_add, Pi.add_apply, UnitAddTorus.torusMk_apply, Pi.smul_apply, smul_eq_mul,
      torusLinearAddAction_vadd]]
  exact hs (r : ℝ)

/-- **Intended-domain witness for arbitrarily slow flow convergence on `UnitAddTorus (Fin 2)`**:
for the ergodic aperiodic linear flow with velocity $(1, \sqrt{2})$ on
$(\mathrm{UnitAddTorus}\,(\mathrm{Fin}\,2), \mathrm{volume})$, every sequence of Borel probability
measures $\nu_n$ on $\mathbb{R}$, every $a_n \to 0$, every measurable $A'$ of positive measure,
and every $\varepsilon > 0$ admit a measurable perturbation $A$ with
$\mathrm{volume}(A' \triangle A) < \varepsilon$ whose weighted flow averages exceed $a_n$ in
$L^1(\mathrm{volume})$ infinitely often. -/
theorem exists_slow_weightedFlowAverage_torusLinear_one_sqrt_two
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {A' : Set (UnitAddTorus (Fin 2))} (hA'm : MeasurableSet A') (hA'pos : 0 < volume A')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set (UnitAddTorus (Fin 2)), MeasurableSet A ∧ volume.real (A' ∆ A) < ε ∧
      {n : ℕ | a n < ∫ x,
        |@weightedFlowAverage (UnitAddTorus (Fin 2))
          (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd (ν n) (A.indicator 1) x -
            volume.real A| ∂volume}.Infinite :=
  @exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage_of_ergodicVAdd
    (UnitAddTorus (Fin 2)) _ inferInstance volume inferInstance
    (torusLinearAddAction ![1, Real.sqrt 2]) (measurableVAdd₂_torusLinear ![1, Real.sqrt 2])
    ergodicVAdd_torusLinear_one_sqrt_two isAperiodicVAdd_torusLinear_one_sqrt_two
    ν _ a ha A' hA'm hA'pos ε hε
end FlowWitnesses

end Papers.arxiv_2505_16987
