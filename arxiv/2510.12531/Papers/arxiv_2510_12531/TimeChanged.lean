module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InverseSubordinatorCalculus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Time-Changed Point Processes via Inverse Bernstein Subordinators

Formalizes the core subordination calculus of Section 4
(`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 803–896) of Cinque and Orsingher
(*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- product-space realization `timeChangedProcess` on `P.prod Q`, Fubini expectation formula
  (`timeChanged_pmf_eq_expectation`), and general joint-space independence counterpart
  (`timeChanged_pmf_eq_expectation_of_indepFun`);
- Laplace eigenfunction identity `(4.4)` (`inverseSubordinatorLaplace`,
  `bernsteinInverseSubordinatorLaplace`, Volterra, locally-AC Caputo–Bernstein, and
  Laplace-uniqueness Caputo–Bernstein forms for all killing rates $a \ge 0$, plus
  $\frac{1}{2}$-stable and unit-drift witnesses);
- general point-process subordination theorem (Theorem 4.1, `(4.8)`–`(4.10)`) for all $a \ge 0$,
  unconditionally in Volterra form and pointwise in Caputo–Bernstein form (both locally-AC and
  Laplace-uniqueness formulations), plus automatic `(4.9)` commutation and uniform boundedness for
  time-independent finite-stencil operators (`finiteStencilOp`).

## Source correspondence

- Eigenfunction `(4.4)`: lines 836–842.
- Theorem 4.1 (`(4.8)`–`(4.10)`): lines 862–896.

## Formalization Notes

The time-change calculus proceeds directly via `InverseSubordinatorCalculus` without invoking the
Riemann–Liouville boundary problem `(4.7)`. Pointwise Caputo–Bernstein equations require regularity
of the subordinated solution (captured either via local absolute continuity with continuous
derivative on $(0, \infty)$ or via Laplace-uniqueness hypotheses), paired with unconditional
Volterra integral forms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Product-Space and Joint-Space Realizations of `N ∘ L_f` -/

/-- Time-changed stochastic process $(N \circ L_H)(t)(\omega, \omega') =
N(L_H(t, \omega'), \omega)$ realized on the product space $\Omega \times \Omega'$. -/
@[expose]
def timeChangedProcess {Ω Ω' E : Type*} (N : ℝ → Ω → E) (H : ℝ → Ω' → ℝ)
    (t : ℝ) (z : Ω × Ω') : E :=
  N (inverseSubordinator H t z.2) z.1

/-- Definitional unfolding of `timeChangedProcess`. -/
lemma timeChangedProcess_def {Ω Ω' E : Type*} (N : ℝ → Ω → E) (H : ℝ → Ω' → ℝ)
    (t : ℝ) (z : Ω × Ω') :
    timeChangedProcess N H t z = N (inverseSubordinator H t z.2) z.1 := rfl

/-- Killed time-changed stochastic process $(N \circ L_H^\zeta)(t)(\omega, \omega') =
N(\min(L_H(t, \omega'), \zeta(\omega')), \omega)$ realized on $\Omega \times \Omega'$. -/
@[expose]
def killedTimeChangedProcess {Ω Ω' E : Type*} (N : ℝ → Ω → E) (H : ℝ → Ω' → ℝ)
    (ζ : Ω' → ℝ) (t : ℝ) (z : Ω × Ω') : E :=
  N (killedInverseSubordinator H ζ t z.2) z.1

/-- Definitional unfolding of `killedTimeChangedProcess`. -/
lemma killedTimeChangedProcess_def {Ω Ω' E : Type*} (N : ℝ → Ω → E) (H : ℝ → Ω' → ℝ)
    (ζ : Ω' → ℝ) (t : ℝ) (z : Ω × Ω') :
    killedTimeChangedProcess N H ζ t z = N (killedInverseSubordinator H ζ t z.2) z.1 := rfl

/-- Unified inverse Bernstein subordinator for any killing rate $a \ge 0$: equals
`inverseSubordinator H` when $a = 0$ and `killedInverseSubordinator H ζ` when $a \ne 0$. -/
@[expose]
def bernsteinInverseSubordinator {Ω' : Type*} (a : ℝ) (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ)
    (t : ℝ) (ω' : Ω') : ℝ :=
  if a = 0 then inverseSubordinator H t ω' else killedInverseSubordinator H ζ t ω'

/-- Definitional unfolding of `bernsteinInverseSubordinator`. -/
lemma bernsteinInverseSubordinator_def {Ω' : Type*} (a : ℝ) (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ)
    (t : ℝ) (ω' : Ω') :
    bernsteinInverseSubordinator a H ζ t ω' =
      if a = 0 then inverseSubordinator H t ω' else killedInverseSubordinator H ζ t ω' := rfl

@[simp]
lemma bernsteinInverseSubordinator_zero_rate {Ω' : Type*} (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ)
    (t : ℝ) (ω' : Ω') :
    bernsteinInverseSubordinator 0 H ζ t ω' = inverseSubordinator H t ω' := by
  simp [bernsteinInverseSubordinator_def]

lemma bernsteinInverseSubordinator_of_pos {Ω' : Type*} {a : ℝ} (ha : 0 < a) (H : ℝ → Ω' → ℝ)
    (ζ : Ω' → ℝ) (t : ℝ) (ω' : Ω') :
    bernsteinInverseSubordinator a H ζ t ω' = killedInverseSubordinator H ζ t ω' := by
  simp [bernsteinInverseSubordinator_def, ha.ne']

/-- Time-changed stochastic process driven by `bernsteinInverseSubordinator a H ζ` for general
killing rate $a \ge 0$. -/
@[expose]
def bernsteinTimeChangedProcess {Ω Ω' E : Type*} (a : ℝ) (N : ℝ → Ω → E)
    (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (t : ℝ) (z : Ω × Ω') : E :=
  N (bernsteinInverseSubordinator a H ζ t z.2) z.1

/-- Definitional unfolding of `bernsteinTimeChangedProcess`. -/
lemma bernsteinTimeChangedProcess_def {Ω Ω' E : Type*} (a : ℝ) (N : ℝ → Ω → E)
    (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (t : ℝ) (z : Ω × Ω') :
    bernsteinTimeChangedProcess a N H ζ t z =
      N (bernsteinInverseSubordinator a H ζ t z.2) z.1 := rfl

@[simp]
lemma bernsteinTimeChangedProcess_zero_rate {Ω Ω' E : Type*} (N : ℝ → Ω → E)
    (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (t : ℝ) (z : Ω × Ω') :
    bernsteinTimeChangedProcess 0 N H ζ t z = timeChangedProcess N H t z := by
  simp [bernsteinTimeChangedProcess_def, timeChangedProcess_def]

lemma bernsteinTimeChangedProcess_of_pos {Ω Ω' E : Type*} {a : ℝ} (ha : 0 < a)
    (N : ℝ → Ω → E) (H : ℝ → Ω' → ℝ) (ζ : Ω' → ℝ) (t : ℝ) (z : Ω × Ω') :
    bernsteinTimeChangedProcess a N H ζ t z = killedTimeChangedProcess N H ζ t z := by
  simp [bernsteinTimeChangedProcess_def, killedTimeChangedProcess_def,
    bernsteinInverseSubordinator_of_pos ha]

private lemma dyadicRightApprox_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℝ, 0 ≤ x →
      x < ((⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k ∧
      ((⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k - x < δ := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, fun k hk x hx ↦ ?_⟩
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt : x < ((⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k := by
    rw [lt_div_iff₀ h2k, mul_comm]; exact Nat.lt_floor_add_one _
  have hle : ((⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k ≤ x + ((2 : ℝ) ^ k)⁻¹ := by
    calc ((⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
        = (⌊(2 : ℝ) ^ k * x⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * x) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = x + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2k.ne']
  have hpow : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have hK' : ((2 : ℝ) ^ K)⁻¹ < δ := by simpa [one_div] using hK
  exact ⟨hlt, by linarith⟩

/-- Any process `N : ℝ → Ω → E` that is measurable at each `t ≥ 0` and locally eventually
constant from the right on `[0, ∞)` is jointly measurable as `(t, ω) ↦ N (max t 0) ω`. -/
theorem measurable_uncurry_of_eventually_eq_right {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {N : ℝ → Ω → E}
    (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t))
    (hrc : ∀ ω, ∀ t ≥ 0, ∀ᶠ s in 𝓝[Ici t] t, N s ω = N t ω) :
    Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) := by
  let d : ℕ → ℝ → ℝ := fun k s ↦ ((⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
  have hstep : ∀ k : ℕ, Measurable (fun p : ℝ × Ω ↦ N (d k p.1) p.2) := fun k ↦ by
    let g : Ω × ℕ → E := fun q ↦ N (((q.2 : ℝ) + 1) / (2 : ℝ) ^ k) q.1
    have hmg : Measurable g :=
      measurable_from_prod_countable_left fun (m : ℕ) ↦
        hmN (by positivity : 0 ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k)
    exact hmg.comp (measurable_snd.prodMk (Nat.measurable_floor.comp
      ((measurable_const (a := (2 : ℝ) ^ k)).mul (measurable_fst.max measurable_const))))
  have hstab : ∀ p : ℝ × Ω, ∃ K : ℕ, ∀ k ≥ K, N (d k p.1) p.2 = N (max p.1 0) p.2 := by
    rintro ⟨t, ω⟩
    have hmem : {s : ℝ | N s ω = N (max t 0) ω} ∈ 𝓝[Ici (max t 0)] (max t 0) :=
      hrc ω (max t 0) (le_max_right t 0)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    obtain ⟨K, hK⟩ := dyadicRightApprox_ball hδ
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hlt, hdiff⟩ := hK k hk (max t 0) (le_max_right t 0)
    exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]; exact hdiff,
      hlt.le⟩
  intro s hs
  have hpre : (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ⁻¹' s =
      ⋃ K : ℕ, ⋂ k ≥ K, (fun p : ℝ × Ω ↦ N (d k p.1) p.2) ⁻¹' s := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_iInter]
    obtain ⟨K₀, hK₀⟩ := hstab p
    constructor
    · exact fun hp ↦ ⟨K₀, fun k hk ↦ by rwa [hK₀ k hk]⟩
    · rintro ⟨K, hK⟩
      simpa [hK₀ (max K K₀) (le_max_right K K₀)] using hK (max K K₀) (le_max_left K K₀)
  rw [hpre]
  exact MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ hstep k hs

/-- Measurability of `timeChangedProcess N H t` on `Ω × Ω'`. -/
theorem measurable_timeChangedProcess {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {N : ℝ → Ω → E} {H : ℝ → Ω' → ℝ} {t : ℝ}
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmL : Measurable (inverseSubordinator H t)) :
    Measurable (timeChangedProcess N H t) := by
  have heq : timeChangedProcess N H t =
      (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ∘ fun z : Ω × Ω' ↦
        (inverseSubordinator H t z.2, z.1) := by
    ext z
    simp [timeChangedProcess_def, max_eq_left (inverseSubordinator_nonneg H t z.2)]
  rw [heq]
  exact hmN.comp ((hmL.comp measurable_snd).prodMk measurable_fst)

/-- **Product-space Fubini identity**: for a jointly measurable process `N` on `(Ω, P)` and
independent inverse subordinator `L_H` on `(Ω', Q)`, the time-changed probability mass function
satisfies $p_n^f(t) = \int_{\Omega'} P\{N(L_H(t, \omega')) = n\}\,dQ(\omega')$. -/
theorem timeChanged_pmf_eq_expectation {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N : ℝ → Ω → E} {H : ℝ → Ω' → ℝ}
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmL : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (inverseSubordinator H t))
    {t : ℝ} (ht : 0 ≤ t) (n : E) :
    (P.prod Q).real {z | timeChangedProcess N H t z = n} =
      ∫ ω', P.real {ω | N (inverseSubordinator H t ω') ω = n} ∂Q := by
  let S : Set (Ω × Ω') := {z | timeChangedProcess N H t z = n}
  have hmS : MeasurableSet S := (measurable_timeChangedProcess hmN (hmL ht))
    (measurableSet_singleton n)
  have hint : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (P.prod Q) :=
    (integrable_const (1 : ℝ)).indicator hmS
  have h1 : (P.prod Q).real S = ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂(P.prod Q) := by
    rw [integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
  have hm_slice : MeasurableSet {ω : Ω | N (inverseSubordinator H t ω') ω = n} := by
    have heq : (fun ω : Ω ↦ N (inverseSubordinator H t ω') ω) =
        (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ∘ fun ω ↦ (inverseSubordinator H t ω', ω) := by
      ext ω; simp [max_eq_left (inverseSubordinator_nonneg H t ω')]
    rw [show {ω : Ω | N (inverseSubordinator H t ω') ω = n} =
        (fun ω ↦ N (inverseSubordinator H t ω') ω) ⁻¹' {n} from rfl, heq]
    exact (hmN.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton n)
  dsimp only
  rw [show (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, ω')) =
      {ω : Ω | N (inverseSubordinator H t ω') ω = n}.indicator fun _ ↦ (1 : ℝ) from rfl,
    integral_indicator hm_slice, setIntegral_const, smul_eq_mul, mul_one]

/-- **General product-space Fubini identity** for any `AEMeasurable`, a.e. nonnegative random
time `L t` on `(Ω', Q)`. -/
theorem timeChanged_pmf_eq_expectation_of_aemeasurable {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N : ℝ → Ω → E} {L : ℝ → Ω' → ℝ}
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    {t : ℝ} (hmL : AEMeasurable (L t) Q) (hL_nn : ∀ᵐ ω' ∂Q, 0 ≤ L t ω') (n : E) :
    (P.prod Q).real {z | N (L t z.2) z.1 = n} =
      ∫ ω', P.real {ω | N (L t ω') ω = n} ∂Q := by
  let L' : Ω' → ℝ := fun ω' ↦ max (hmL.mk (L t) ω') 0
  have hmL' : Measurable L' := hmL.measurable_mk.max measurable_const
  have hL'_nn : ∀ ω', 0 ≤ L' ω' := fun ω' ↦ le_max_right _ _
  have hL'_ae : L' =ᵐ[Q] L t := by
    filter_upwards [hmL.ae_eq_mk, hL_nn] with ω' hmk hnn
    dsimp only [L']; rw [← hmk, max_eq_left hnn]
  have hS_ae : {z : Ω × Ω' | N (L t z.2) z.1 = n} =ᵐ[P.prod Q]
      {z : Ω × Ω' | N (L' z.2) z.1 = n} := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae hL'_ae]
      with z hz
    simp only [hz]
  let S' : Set (Ω × Ω') := {z | N (L' z.2) z.1 = n}
  have hm_comp : Measurable (fun z : Ω × Ω' ↦ N (L' z.2) z.1) := by
    have heq : (fun z : Ω × Ω' ↦ N (L' z.2) z.1) =
        (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ∘ fun z : Ω × Ω' ↦ (L' z.2, z.1) := by
      ext z; simp [max_eq_left (hL'_nn z.2)]
    rw [heq]; exact hmN.comp ((hmL'.comp measurable_snd).prodMk measurable_fst)
  have hmS' : MeasurableSet S' := hm_comp (measurableSet_singleton n)
  have hint : Integrable (S'.indicator fun _ ↦ (1 : ℝ)) (P.prod Q) :=
    (integrable_const (1 : ℝ)).indicator hmS'
  have h1 : (P.prod Q).real S' = ∫ z, S'.indicator (fun _ ↦ (1 : ℝ)) z ∂(P.prod Q) := by
    rw [integral_indicator hmS', setIntegral_const, smul_eq_mul, mul_one]
  rw [measureReal_congr hS_ae, h1, integral_prod_symm _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hL'_ae] with ω' hω'
  have hm_slice : MeasurableSet {ω : Ω | N (L' ω') ω = n} := by
    have heq : (fun ω : Ω ↦ N (L' ω') ω) =
        (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ∘ fun ω ↦ (L' ω', ω) := by
      ext ω; simp [max_eq_left (hL'_nn ω')]
    rw [show {ω : Ω | N (L' ω') ω = n} = (fun ω ↦ N (L' ω') ω) ⁻¹' {n} from rfl, heq]
    exact (hmN.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton n)
  rw [show (fun ω ↦ S'.indicator (fun _ ↦ (1 : ℝ)) (ω, ω')) =
      {ω : Ω | N (L' ω') ω = n}.indicator fun _ ↦ (1 : ℝ) from rfl,
    integral_indicator hm_slice, setIntegral_const, smul_eq_mul, mul_one, hω']

/-- **Product-space Fubini identity for killed inverse subordinators**. -/
theorem killedTimeChanged_pmf_eq_expectation {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {N : ℝ → Ω → E} {H : ℝ → Ω' → ℝ} {a : ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (_ha : 0 < a) (hH : HasBernsteinSubordinatorLaw Q H b ν) {ζ : Ω' → ℝ}
    (hζ : HasLaw ζ (expMeasure a) Q)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2)) (t : ℝ) (n : E) :
    (P.prod Q).real {z | killedTimeChangedProcess N H ζ t z = n} =
      ∫ ω', P.real {ω | N (killedInverseSubordinator H ζ t ω') ω = n} ∂Q := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hmL : AEMeasurable (killedInverseSubordinator H ζ t) Q :=
    (hH.1.measurable_inverseSubordinator t).aemeasurable.min hζ.aemeasurable
  have hnn : ∀ᵐ ω' ∂Q, 0 ≤ killedInverseSubordinator H ζ t ω' := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ] with ω' hω'
    exact le_min (inverseSubordinator_nonneg H t ω') hω'.le
  exact timeChanged_pmf_eq_expectation_of_aemeasurable hmN hmL hnn n

/-- **Product-space Fubini identity for `bernsteinInverseSubordinator`** ($a \ge 0$). -/
theorem bernsteinTimeChanged_pmf_eq_expectation {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {N : ℝ → Ω → E} {H : ℝ → Ω' → ℝ} {a b : ℝ} {ν : Measure ℝ≥0}
    (ha : 0 ≤ a) (hH : HasBernsteinSubordinatorLaw Q H b ν) {ζ : Ω' → ℝ}
    (hζ : a = 0 ∨ HasLaw ζ (expMeasure a) Q)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2)) {t : ℝ} (ht : 0 ≤ t) (n : E) :
    (P.prod Q).real {z | bernsteinTimeChangedProcess a N H ζ t z = n} =
      ∫ ω', P.real {ω | N (bernsteinInverseSubordinator a H ζ t ω') ω = n} ∂Q := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp_rw [bernsteinTimeChangedProcess_zero_rate, bernsteinInverseSubordinator_zero_rate]
    exact timeChanged_pmf_eq_expectation hmN (fun r _ ↦ hH.1.measurable_inverseSubordinator r) ht n
  · rcases hζ with h0 | hζ_law
    · exact absurd h0 ha_pos.ne'
    · simp_rw [bernsteinTimeChangedProcess_of_pos ha_pos,
        bernsteinInverseSubordinator_of_pos ha_pos]
      exact killedTimeChanged_pmf_eq_expectation ha_pos hH hζ_law hmN t n

private def ratInvPath (t : ℝ) (f : ℝ≥0 → ℝ) : ℝ :=
  sInf ((fun q : {q : ℚ // 0 ≤ q} ↦ (q.1 : ℝ)) ''
    {q : {q : ℚ // 0 ≤ q} | t ≤ f ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩})

private lemma measurable_ratInvPath (t : ℝ) : Measurable (ratInvPath t) := by
  let Q₀ := {q : ℚ // 0 ≤ q}
  let qNN : Q₀ → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha : a < 0
  · have hempty : ratInvPath t ⁻¹' Iic a = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro f hf
      have hnn : 0 ≤ ratInvPath t f := by
        dsimp only [ratInvPath]
        by_cases hne : ((fun q : Q₀ ↦ (q.1 : ℝ)) '' {q : Q₀ | t ≤ f (qNN q)}).Nonempty
        · refine le_csInf hne ?_
          rintro _ ⟨q, _, rfl⟩; exact Rat.cast_nonneg.mpr q.2
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      exact (not_lt.mpr (hnn.trans hf)) ha
    rw [hempty]; exact MeasurableSet.empty
  · have ha0 : 0 ≤ a := not_lt.mp ha
    let E0 : Set (ℝ≥0 → ℝ) := ⋂ q : Q₀, (fun f : ℝ≥0 → ℝ ↦ f (qNN q)) ⁻¹' Iio t
    let En : Set (ℝ≥0 → ℝ) := ⋂ n : ℕ, ⋃ q : Q₀,
      if (q.1 : ℝ) < a + 1 / ((n : ℝ) + 1) then
        (fun f : ℝ≥0 → ℝ ↦ f (qNN q)) ⁻¹' Ici t
      else ∅
    have hpre : ratInvPath t ⁻¹' Iic a = E0 ∪ En := by
      ext f
      simp only [mem_preimage, mem_Iic, mem_union, E0, En, mem_iInter, mem_iUnion, mem_Iio]
      constructor
      · intro hle
        by_cases hne : ∃ q : Q₀, t ≤ f (qNN q)
        · right; intro n
          have hS_ne : ((fun q : Q₀ ↦ (q.1 : ℝ)) '' {q : Q₀ | t ≤ f (qNN q)}).Nonempty :=
            let ⟨q, hq⟩ := hne; ⟨_, q, hq, rfl⟩
          obtain ⟨x, ⟨q, hqt, rfl⟩, hxq⟩ := exists_lt_of_csInf_lt hS_ne
            (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) |>.trans_le' hle)
          refine ⟨q, ?_⟩
          split_ifs with h
          · exact hqt
          · exfalso; simp only [one_div] at hxq h; exact h hxq
        · left; intro q; exact not_le.mp fun h ↦ hne ⟨q, h⟩
      · rintro (h0 | hn)
        · have hempty : {q : Q₀ | t ≤ f (qNN q)} = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun q hq ↦ not_lt.mpr hq (h0 q)
          dsimp only [ratInvPath]
          rw [show {q : Q₀ | t ≤ f (qNN q)} = ∅ from hempty, image_empty, Real.sInf_empty]
          exact ha0
        · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hε
          obtain ⟨q, hq⟩ := hn n
          split_ifs at hq with hlt
          · have hbdd : BddBelow ((fun q : Q₀ ↦ (q.1 : ℝ)) '' {q : Q₀ | t ≤ f (qNN q)}) :=
              ⟨0, by rintro _ ⟨q', _, rfl⟩; exact Rat.cast_nonneg.mpr q'.2⟩
            have hle : ratInvPath t f ≤ (q.1 : ℝ) := csInf_le hbdd ⟨q, hq, rfl⟩
            have hn_le : (1 : ℝ) / ((n : ℝ) + 1) < ε := by simpa [one_div] using hn'
            linarith
          · simp at hq
    rw [hpre]
    refine (MeasurableSet.iInter fun q ↦ (measurable_pi_apply (qNN q)) measurableSet_Iio).union
      (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_)
    split_ifs
    · exact (measurable_pi_apply (qNN q)) measurableSet_Ici
    · exact MeasurableSet.empty

private lemma ratInvPath_eq_inversePath {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0)) (t : ℝ) :
    ratInvPath t (fun s : ℝ≥0 ↦ h (s : ℝ)) = inversePath h t := by
  let Q₀ := {q : ℚ // 0 ≤ q}
  let Sℝ : Set ℝ := {x : ℝ | 0 ≤ x ∧ t ≤ h x}
  let Sℚ : Set ℝ := (fun q : Q₀ ↦ (q.1 : ℝ)) '' {q : Q₀ | t ≤ h (q.1 : ℝ)}
  have hsub : Sℚ ⊆ Sℝ := by rintro _ ⟨q, hq, rfl⟩; exact ⟨Rat.cast_nonneg.mpr q.2, hq⟩
  by_cases hne : Sℝ.Nonempty
  · have ⟨y, hy0, hty⟩ := hne
    obtain ⟨q₀, hq₀⟩ := exists_rat_gt y
    have hq₀0 : 0 ≤ q₀ := Rat.cast_nonneg.mp (hy0.trans hq₀.le)
    have hSℚ_ne : Sℚ.Nonempty := ⟨q₀, ⟨q₀, hq₀0⟩, hty.trans (hmono hy0 (hy0.trans hq₀.le) hq₀.le),
      rfl⟩
    have hbdd : BddBelow Sℝ := ⟨0, fun _ hx ↦ hx.1⟩
    refine le_antisymm ?_ (csInf_le_csInf hbdd hSℚ_ne hsub)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨z, ⟨hz0, htz⟩, hz_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf Sℝ) hε)
    obtain ⟨q, hzq, hq_lt⟩ := exists_rat_btwn hz_lt
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (hz0.trans hzq.le)
    have hq_mem : (q : ℝ) ∈ Sℚ :=
      ⟨⟨q, hq0⟩, htz.trans (hmono hz0 (hz0.trans hzq.le) hzq.le), rfl⟩
    have hbddℚ : BddBelow Sℚ := ⟨0, fun _ hx ↦ (hsub hx).1⟩
    exact (csInf_le hbddℚ hq_mem).trans_lt hq_lt
  · have hSℚ_e : Sℚ = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne (h.mono hsub)
    dsimp only [ratInvPath]; rw [inversePath_def]
    change sInf Sℚ = sInf Sℝ
    rw [Set.not_nonempty_iff_eq_empty.mp hne, hSℚ_e, Real.sInf_empty]

private lemma prob_comp_eq_expectation_of_indepFun {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → E} {T : Ω → ℝ}
    (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t))
    (hrc : ∀ ω, ∀ t ≥ 0, ∀ᶠ s in 𝓝[Ici t] t, N s ω = N t ω)
    (hmT : Measurable T) (hT_nn : ∀ ω, 0 ≤ T ω)
    (hind : IndepFun (fun ω (x : ℝ≥0) ↦ N (x : ℝ) ω) T P) (n : E) :
    P.real {ω | N (T ω) ω = n} = ∫ ω', P.real {ω | N (T ω') ω = n} ∂P := by
  classical
  let d : ℕ → ℕ → ℝ := fun k m ↦ ((m : ℝ) + 1) / (2 : ℝ) ^ k
  let M : ℕ → Ω → ℕ := fun k ω ↦ ⌊(2 : ℝ) ^ k * T ω⌋₊
  have hmM : ∀ k, Measurable (M k) := fun k ↦ Nat.measurable_floor.comp (measurable_const.mul hmT)
  have hm_eval : ∀ k m, Measurable (fun ω ↦ N (d k m) ω) := fun k m ↦ hmN (by positivity)
  have hm_approx : ∀ k, MeasurableSet {ω | N (d k (M k ω)) ω = n} := fun k ↦ by
    rw [show {ω | N (d k (M k ω)) ω = n} =
        ⋃ m : ℕ, ({ω | M k ω = m} ∩ {ω | N (d k m) ω = n}) by ext ω; simp]
    exact MeasurableSet.iUnion fun m ↦
      ((hmM k) (measurableSet_singleton m)).inter ((hm_eval k m) (measurableSet_singleton n))
  have hstep : ∀ k : ℕ, P.real {ω | N (d k (M k ω)) ω = n} =
      ∫ ω', P.real {ω | N (d k (M k ω')) ω = n} ∂P := fun k ↦ by
    have hind_k : IndepFun (fun ω (m : ℕ) ↦ N (d k m) ω) (M k) P :=
      hind.comp (φ := fun (f : ℝ≥0 → E) (m : ℕ) ↦ f ⟨d k m, by positivity⟩)
        (ψ := fun x : ℝ ↦ ⌊(2 : ℝ) ^ k * x⌋₊)
        (measurable_pi_iff.mpr fun m ↦ measurable_pi_apply _)
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
    let A : ℕ → Set Ω := fun m ↦ {ω | M k ω = m} ∩ {ω | N (d k m) ω = n}
    have hmA : ∀ m, MeasurableSet (A m) := fun m ↦
      ((hmM k) (measurableSet_singleton m)).inter ((hm_eval k m) (measurableSet_singleton n))
    have hdisj : Pairwise fun a b ↦ Disjoint (A a) (A b) := fun a b hab ↦
      Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.1.symm.trans hb.1)
    have hP_lhs : P {ω | N (d k (M k ω)) ω = n} =
        ∑' m : ℕ, P {ω | M k ω = m} * P {ω | N (d k m) ω = n} := by
      have hunion : {ω | N (d k (M k ω)) ω = n} = ⋃ m : ℕ, A m := by
        ext ω; simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        exact ⟨fun h ↦ ⟨M k ω, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm.symm ▸ h⟩
      rw [hunion, measure_iUnion hdisj hmA]
      refine tsum_congr fun m ↦ ?_
      have hind_m : IndepFun (M k) (fun ω ↦ N (d k m) ω) P :=
        hind_k.symm.comp measurable_id (measurable_pi_apply m)
      exact hind_m.measure_inter_preimage_eq_mul {m} {n}
        (measurableSet_singleton m) (measurableSet_singleton n)
    have hP_real_lhs : P.real {ω | N (d k (M k ω)) ω = n} =
        ∑' m : ℕ, P.real {ω | M k ω = m} * P.real {ω | N (d k m) ω = n} := by
      rw [measureReal_def, hP_lhs, ENNReal.tsum_toReal_eq
        fun _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      exact tsum_congr fun m ↦ by simp [measureReal_def]
    let f : ℕ → Ω → ℝ := fun m ↦ (M k ⁻¹' {m}).indicator fun _ ↦ P.real {ω | N (d k m) ω = n}
    have hf_int : ∀ m, Integrable (f m) P := fun m ↦
      (integrable_const _).indicator ((hmM k) (measurableSet_singleton m))
    have hf_norm : Summable fun m : ℕ ↦ ∫ ω', ‖f m ω'‖ ∂P := by
      have hdisjM : Pairwise fun a b ↦ Disjoint {ω' | M k ω' = a} {ω' | M k ω' = b} :=
        fun a b hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.symm.trans h2)
      have htsumM : (∑' m : ℕ, P {ω' | M k ω' = m}) = 1 := by
        rw [← measure_iUnion hdisjM fun m ↦ (hmM k) (measurableSet_singleton m),
          show (⋃ m : ℕ, {ω' | M k ω' = m}) = univ by ext ω'; simp, measure_univ]
      have hsum_M : Summable fun m : ℕ ↦ P.real {ω' | M k ω' = m} :=
        ENNReal.summable_toReal (by rw [htsumM]; exact ENNReal.one_ne_top)
      refine hsum_M.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hnorm : (fun ω' ↦ ‖f m ω'‖) =
          (M k ⁻¹' {m}).indicator fun _ ↦ P.real {ω | N (d k m) ω = n} := by
        ext ω'; by_cases h : M k ω' = m <;> simp [f, h, abs_of_nonneg measureReal_nonneg]
      rw [hnorm, integral_indicator ((hmM k) (measurableSet_singleton m)), setIntegral_const,
        smul_eq_mul]
      exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have hpt : (fun ω' ↦ ∑' m : ℕ, f m ω') = fun ω' ↦ P.real {ω | N (d k (M k ω')) ω = n} := by
      ext ω'; rw [tsum_eq_single (M k ω')]
      · simp [f]
      · intro m hm; simp [f, Ne.symm hm]
    have hint_tsum := (integral_tsum_of_summable_integral_norm hf_int hf_norm).symm
    rw [hpt] at hint_tsum
    rw [hP_real_lhs, hint_tsum]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    rw [integral_indicator ((hmM k) (measurableSet_singleton m)), setIntegral_const, smul_eq_mul]
    rfl
  have hlim_pt : ∀ ω x, 0 ≤ x →
      Tendsto (fun k : ℕ ↦ if N (d k ⌊(2 : ℝ) ^ k * x⌋₊) ω = n then (1 : ℝ) else 0)
        atTop (𝓝 (if N x ω = n then 1 else 0)) := by
    intro ω x hx
    have hmem : {s : ℝ | N s ω = N x ω} ∈ 𝓝[Ici x] x := hrc ω x hx
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    obtain ⟨K, hK⟩ := dyadicRightApprox_ball hδ
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    obtain ⟨hlt, hdiff⟩ := hK k hk x hx
    have heq : N (d k ⌊(2 : ℝ) ^ k * x⌋₊) ω = N x ω := hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]; exact hdiff,
      hlt.le⟩
    dsimp only; rw [heq]
  have hLHS : Tendsto (fun k : ℕ ↦ P.real {ω | N (d k (M k ω)) ω = n}) atTop
      (𝓝 (P.real {ω | N (T ω) ω = n})) := by
    have hm_ind : ∀ k, AEStronglyMeasurable
        (fun ω ↦ if N (d k (M k ω)) ω = n then (1 : ℝ) else 0) P := fun k ↦
      ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
        (hm_approx k)).aestronglyMeasurable
    have heq_LHS : ∀ k, P.real {ω | N (d k (M k ω)) ω = n} =
        ∫ ω, (if N (d k (M k ω)) ω = n then (1 : ℝ) else 0) ∂P := fun k ↦ by
      rw [← integral_indicator_one (hm_approx k)]; rfl
    have hmS : MeasurableSet {ω | N (T ω) ω = n} := by
      have hm_N_joint := measurable_uncurry_of_eventually_eq_right hmN hrc
      have hcomp : (fun ω ↦ N (T ω) ω) =
          (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) ∘ fun ω ↦ (T ω, ω) := by
        ext ω; simp [max_eq_left (hT_nn ω)]
      rw [show {ω | N (T ω) ω = n} = (fun ω ↦ N (T ω) ω) ⁻¹' {n} from rfl, hcomp]
      exact (hm_N_joint.comp (hmT.prodMk measurable_id)) (measurableSet_singleton n)
    have heq_lim : P.real {ω | N (T ω) ω = n} =
        ∫ ω, (if N (T ω) ω = n then (1 : ℝ) else 0) ∂P := by
      rw [← integral_indicator_one hmS]; rfl
    simp_rw [heq_LHS, heq_lim]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hm_ind (integrable_const 1)
      (fun k ↦ ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
      (ae_of_all _ fun ω ↦ hlim_pt ω (T ω) (hT_nn ω))
  have hRHS : Tendsto (fun k : ℕ ↦ ∫ ω', P.real {ω | N (d k (M k ω')) ω = n} ∂P) atTop
      (𝓝 (∫ ω', P.real {ω | N (T ω') ω = n} ∂P)) := by
    have hm_outer : ∀ k, AEStronglyMeasurable
        (fun ω' ↦ P.real {ω | N (d k (M k ω')) ω = n}) P := fun k ↦ by
      change AEStronglyMeasurable ((fun m ↦ P.real {ω | N (d k m) ω = n}) ∘ M k) P
      exact (Measurable.of_discrete.comp (hmM k)).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hm_outer (integrable_const 1)
      (fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      (ae_of_all _ fun ω' ↦ ?_)
    have heq_in : ∀ k, P.real {ω | N (d k (M k ω')) ω = n} =
        ∫ ω, (if N (d k (M k ω')) ω = n then (1 : ℝ) else 0) ∂P := fun k ↦ by
      change P.real ((fun ω ↦ N (d k (M k ω')) ω) ⁻¹' {n}) = _
      rw [← integral_indicator_one ((hm_eval k (M k ω')) (measurableSet_singleton n))]; rfl
    have heq_lim_in : P.real {ω | N (T ω') ω = n} =
        ∫ ω, (if N (T ω') ω = n then (1 : ℝ) else 0) ∂P := by
      change P.real (N (T ω') ⁻¹' {n}) = _
      rw [← integral_indicator_one ((hmN (hT_nn ω')) (measurableSet_singleton n))]; rfl
    simp_rw [heq_in, heq_lim_in]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
        ((hm_eval k (M k ω')) (measurableSet_singleton n))).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
      (ae_of_all _ fun ω ↦ hlim_pt ω (T ω') (hT_nn ω'))
  exact tendsto_nhds_unique (hLHS.congr (fun k ↦ hstep k)) hRHS

/-- **General joint-space realization**: on any single probability space `(Ω, P)` carrying a
right-continuous point process `N` and an independent subordinator `H`, the subordinated
probability mass function equals $\int_\Omega P\{N(L_H(t, \omega')) = n\}\,dP(\omega')$. -/
theorem timeChanged_pmf_eq_expectation_of_indepFun {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} {N : ℝ → Ω → E} {H : ℝ → Ω → ℝ} (hH : IsSubordinator P H)
    (hmN : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t))
    (hrc : ∀ ω, ∀ t ≥ 0, ∀ᶠ s in 𝓝[Ici t] t, N s ω = N t ω)
    (hind : IndepFun (fun ω (x : ℝ≥0) ↦ N (x : ℝ) ω) (fun ω (s : ℝ≥0) ↦ H (s : ℝ) ω) P)
    (t : ℝ) (n : E) :
    P.real {ω | N (inverseSubordinator H t ω) ω = n} =
      ∫ ω', P.real {ω | N (inverseSubordinator H t ω') ω = n} ∂P := by
  have := hH.isLevyProcess.isProbabilityMeasure
  have hind_L : IndepFun (fun ω (x : ℝ≥0) ↦ N (x : ℝ) ω) (inverseSubordinator H t) P := by
    refine (hind.comp measurable_id (measurable_ratInvPath t)).congr .rfl ?_
    exact Eventually.of_forall fun ω ↦ ratInvPath_eq_inversePath (hH.monotoneOn ω) t
  exact prob_comp_eq_expectation_of_indepFun hmN hrc (hH.measurable_inverseSubordinator t)
    (inverseSubordinator_nonneg H t) hind_L n

/-! ### 2. Eigenfunction `(4.4)` for Inverse Bernstein Subordinator Laplace Transforms -/

/-- Laplace transform $\tilde{l}(t, y) = \mathbb{E}[e^{-y L_H(t)}]$ of the inverse subordinator
$L_H(t)$ under `Q`. -/
@[expose]
def inverseSubordinatorLaplace {Ω' : Type*} [MeasurableSpace Ω'] (H : ℝ → Ω' → ℝ)
    (Q : Measure Ω') (t y : ℝ) : ℝ :=
  ∫ ω', Real.exp (-y * inverseSubordinator H t ω') ∂Q

/-- Definitional unfolding of `inverseSubordinatorLaplace`. -/
lemma inverseSubordinatorLaplace_def {Ω' : Type*} [MeasurableSpace Ω'] (H : ℝ → Ω' → ℝ)
    (Q : Measure Ω') (t y : ℝ) :
    inverseSubordinatorLaplace H Q t y =
      ∫ ω', Real.exp (-y * inverseSubordinator H t ω') ∂Q := rfl

/-- Initial value $\tilde{l}(0, y) = 1$. -/
@[simp]
theorem inverseSubordinatorLaplace_zero {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {H : ℝ → Ω' → ℝ} (h0 : ∀ ω', H 0 ω' = 0) (y : ℝ) :
    inverseSubordinatorLaplace H Q 0 y = 1 := by
  rw [inverseSubordinatorLaplace_def]
  exact (integral_comp_inverseSubordinator_zero (fun x ↦ Real.exp (-y * x)) h0).trans (by simp)

/-- Continuity of $t \mapsto \tilde{l}(t, y)$ on $[0, \infty)$ for $y \ge 0$. -/
theorem continuousOn_inverseSubordinatorLaplace {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {y : ℝ} (hy : 0 ≤ y) :
    ContinuousOn (fun t ↦ inverseSubordinatorLaplace H Q t y) (Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-y * max 0 x)
  have hg_cont : Continuous g := Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.max continuous_id))
  have hc := hH.continuousOn_integral_comp_inverseSubordinator (E := ℝ) hne
    hg_cont.stronglyMeasurable hg_cont.continuousOn (C := 1) fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [max_eq_right hx]
  refine hc.congr fun t _ ↦ integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
  simp [g, max_eq_right (inverseSubordinator_nonneg H t ω')]

private lemma expNegMul_calculus_aux {y : ℝ} (hy : 0 ≤ y) :
    let g : ℝ → ℝ := fun x ↦ Real.exp (-y * x)
    ContinuousOn g (Ici 0) ∧
      (∀ x > 0, DifferentiableAt ℝ g x) ∧
      (∀ x, deriv g x = -y * Real.exp (-y * x)) ∧
      ContinuousOn (deriv g) (Ici 0) ∧
      (∀ x ≥ 0, |g x| ≤ max 1 y) ∧
      (∀ x ≥ 0, |deriv g x| ≤ max 1 y) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-y * x)
  have hderiv : ∀ x, deriv g x = -y * Real.exp (-y * x) := fun x ↦
    (((hasDerivAt_id' x).const_mul (-y)).exp.congr_deriv (by ring)).deriv
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun x _ ↦ ((hasDerivAt_id' x).const_mul (-y)).exp.differentiableAt, hderiv, ?_, ?_, ?_⟩
  · rw [show deriv g = fun x ↦ -y * Real.exp (-y * x) from funext hderiv]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · intro x hx
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left 1 y)
  · intro x hx
    rw [hderiv, abs_mul, abs_neg, abs_of_nonneg hy, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right hy (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (le_max_right 1 y)

/-- **Unconditional Volterra eigenfunction identity `(4.4)`**: for all $y \ge 0$ and $t \ge 0$,
$b(\tilde{l}(t, y) - 1) + \int_{(0, t]} (\tilde{l}(t - s, y) - 1)\,\nu_f(s)\,ds
= -y \int_{(0, t]} \tilde{l}(s, y)\,ds$. -/
theorem volterra_inverseSubordinatorLaplace {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    b * (inverseSubordinatorLaplace H Q t y - 1) +
        ∫ s in Ioc 0 t,
          (inverseSubordinatorLaplace H Q (t - s) y - 1) * bernsteinTail 0 ν s =
      -y * ∫ s in Ioc 0 t, inverseSubordinatorLaplace H Q s y := by
  obtain ⟨hg_cont, hg_diff, hderiv, hg'_cont, hg_bdd, hg'_bdd⟩ := expNegMul_calculus_aux hy
  have hvolt := hH.integral_bernsteinTail_expectation_eq hne hg_cont hg_diff hg'_cont
    hg_bdd hg'_bdd ht
  rw [show Real.exp (-y * 0) = 1 by simp] at hvolt
  refine hvolt.trans ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp only [hderiv, inverseSubordinatorLaplace_def]
  rw [← integral_const_mul]

/-- **Pointwise Caputo–Bernstein eigenfunction equation `(4.4)`**: under the regularity
hypotheses on $t \mapsto \tilde{l}(t, y)$, $\mathcal{D}_t^f \tilde{l}(t, y) = -y\,\tilde{l}(t, y)$
for all $t > 0$ and $y \ge 0$. -/
theorem bernsteinCaputoDeriv_inverseSubordinatorLaplace {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hs₀ : 0 < s₀) {y : ℝ} (hy : 0 ≤ y)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ inverseSubordinatorLaplace H Q τ y) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ inverseSubordinatorLaplace H Q τ y) r) (Ioi 0))
    (hD_cont : ContinuousOn
      (bernsteinCaputoDeriv 0 b ν (fun τ ↦ inverseSubordinatorLaplace H Q τ y)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv 0 b ν (fun τ ↦ inverseSubordinatorLaplace H Q τ y) t =
      -y * inverseSubordinatorLaplace H Q t y := by
  obtain ⟨hg_cont, hg_diff, hderiv, hg'_cont, hg_bdd, hg'_bdd⟩ := expNegMul_calculus_aux hy
  have hcap := hH.bernsteinCaputoDeriv_expectation_eq hne hs₀ hg_cont hg_diff hg'_cont
    hg_bdd hg'_bdd hu_diff hu'_int hD_cont ht
  refine hcap.trans ?_
  simp only [hderiv, inverseSubordinatorLaplace_def]
  rw [← integral_const_mul]

/-- Deterministic unit-drift subordinator `H s _ = s` on `(ℝ, expMeasure 1)` satisfies
`HasBernsteinSubordinatorLaw _ _ 1 0`. -/
theorem hasBernsteinSubordinatorLaw_driftOne_id :
    HasBernsteinSubordinatorLaw (expMeasure (1 : ℝ)) (fun s (_ : ℝ) ↦ s) 1 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hν0 : TauCeti.IsBernsteinLevyMeasure (0 : Measure ℝ≥0) := by
    rw [TauCeti.isBernsteinLevyMeasure_iff]; exact ⟨by simp, integrable_zero_measure⟩
  refine ⟨⟨by simpa [smul_eq_mul] using isLevyProcess_mul_const (P := expMeasure (1 : ℝ)) (1 : ℝ),
    fun _ _ _ _ _ hst ↦ hst⟩, zero_le_one, hν0, fun r _ lam _ ↦ ?_⟩
  simp [TauCeti.bernsteinLevyKhintchineExponent_apply,
    TauCeti.bernsteinLevyJumpExponent_apply, mul_comm lam r]

/-- Exact evaluation `inverseSubordinator (fun s _ ↦ s) r z = r` for `r ≥ 0`. -/
theorem inverseSubordinator_id {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    inverseSubordinator (fun s (_ : ℝ) ↦ s) r z = r := by
  rw [inverseSubordinator_apply]
  have hset : {x : ℝ | 0 ≤ x ∧ r ≤ x} = Ici r := by
    ext x; simp only [mem_ofPred_eq, mem_Ici, and_iff_right_iff_imp]; exact hr.trans
  rw [hset, csInf_Ici]

/-- **Concrete $\frac{1}{2}$-stable Volterra eigenfunction witness**: for `b = 0` and
$\nu = \mathrm{alphaStableBernsteinMeasure}(1/2)$, the canonical inverse $\frac{1}{2}$-stable
subordinator satisfies `(4.4)` in Volterra form for every $y \ge 0$ and $t \ge 0$. -/
theorem halfStable_inverseSubordinatorLaplace_volterra {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    let ν := alphaStableBernsteinMeasure (1 / 2)
    let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
    let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
      (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
    let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun r ω ↦ prmSubordinator Q₀ r ω + 0 * r
    ∫ s in Ioc 0 t,
        (inverseSubordinatorLaplace H P (t - s) y - 1) *
          (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
      -y * ∫ s in Ioc 0 t, inverseSubordinatorLaplace H P s y := by
  obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
  have hvolt := volterra_inverseSubordinatorLaplace hH (Or.inr htop) hy ht
  rw [zero_mul, zero_add] at hvolt
  refine (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans hvolt
  rw [bernsteinTail_alphaStableBernsteinMeasure (by norm_num) (by norm_num) hs.1]

/-- **Concrete positive-drift Caputo–Bernstein eigenfunction witness**: for `b = 1, ν = 0` and
`H t _ = t` on `(ℝ, expMeasure 1)`, `tilde_l(t, y) = exp (-y * t)` satisfies `(4.4)` pointwise
for every $y \ge 0$ and $t > 0$. -/
theorem driftOne_inverseSubordinatorLaplace_caputo {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    let Q : Measure ℝ := expMeasure 1
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    HasBernsteinSubordinatorLaw Q H 1 0 ∧
      inverseSubordinatorLaplace H Q t y = Real.exp (-y * t) ∧
      bernsteinCaputoDeriv 0 1 0 (fun τ ↦ inverseSubordinatorLaplace H Q τ y) t =
        -y * inverseSubordinatorLaplace H Q t y := by
  let Q : Measure ℝ := expMeasure 1
  let H : ℝ → ℝ → ℝ := fun s _ ↦ s
  have := isProbabilityMeasure_expMeasure one_pos
  have hH : HasBernsteinSubordinatorLaw Q H 1 0 := hasBernsteinSubordinatorLaw_driftOne_id
  have hu_eq : Set.EqOn (fun τ ↦ inverseSubordinatorLaplace H Q τ y)
      (fun τ ↦ Real.exp (-y * τ)) (Ici 0) := fun r hr ↦ by
    dsimp only
    rw [inverseSubordinatorLaplace_def]
    simp_rw [show ∀ z, inverseSubordinator H r z = r from fun z ↦ inverseSubordinator_id hr z]
    simp [integral_const, probReal_univ]
  have hφ_d : ∀ r, HasDerivAt (fun τ ↦ Real.exp (-y * τ)) (-y * Real.exp (-y * r)) r := fun r ↦
    (((hasDerivAt_id' r).const_mul (-y)).exp).congr_deriv (by ring)
  have hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ inverseSubordinatorLaplace H Q τ y) r :=
    fun r hr ↦ (hφ_d r).differentiableAt.congr_of_eventuallyEq
      (hu_eq.eventuallyEq_of_mem (Ici_mem_nhds hr))
  have hu'_eq : ∀ r > 0, deriv (fun τ ↦ inverseSubordinatorLaplace H Q τ y) r =
      -y * Real.exp (-y * r) := fun r hr ↦
    ((hφ_d r).congr_of_eventuallyEq (hu_eq.eventuallyEq_of_mem (Ici_mem_nhds hr))).deriv
  have hu'_int : IntegrableOn (fun r ↦ Real.exp (-(1 * r)) *
      deriv (fun τ ↦ inverseSubordinatorLaplace H Q τ y) r) (Ioi 0) := by
    have hbase : IntegrableOn (fun r ↦ -y * Real.exp (-(1 + y) * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(1 + y) < 0) 0).const_mul (-y)
    refine hbase.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [hu'_eq r hr, show -y * Real.exp (-(1 + y) * r) =
        Real.exp (-(1 * r)) * (-y * Real.exp (-y * r)) by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
  have hD_eval : ∀ r > 0, bernsteinCaputoDeriv 0 1 0
      (fun τ ↦ inverseSubordinatorLaplace H Q τ y) r = -y * Real.exp (-y * r) := fun r hr ↦ by
    rw [bernsteinCaputoDeriv_def, one_mul, hu'_eq r hr]
    have hzero : ∫ s in Ioc 0 r, deriv (fun τ ↦ inverseSubordinatorLaplace H Q τ y) (r - s) *
        bernsteinTail 0 0 s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by rw [bernsteinTail_zero_measure, mul_zero]
    rw [hzero, add_zero]
  have hD_cont : ContinuousOn
      (bernsteinCaputoDeriv 0 1 0 (fun τ ↦ inverseSubordinatorLaplace H Q τ y)) (Ioi 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn).congr fun r hr ↦ hD_eval r hr
  exact ⟨hH, hu_eq ht.le,
    bernsteinCaputoDeriv_inverseSubordinatorLaplace hH (Or.inl one_pos) one_pos hy
      hu_diff hu'_int hD_cont ht⟩

/-! ### 3. Theorem 4.1 (`teoremaProcessiPuntoConTempoInversoSubordinatore`) -/

section Theorem41

private lemma hasDerivAt_zero_piecewise_extension {f : ℝ → ℝ} {d₀ : ℝ}
    (hd : HasDerivWithinAt f d₀ (Ici 0) 0) :
    HasDerivAt (fun x ↦ if 0 ≤ x then f x else f 0 + x * d₀) d₀ 0 := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * d₀
  have hR : HasDerivWithinAt g d₀ (Ici 0) 0 :=
    hd.congr_of_eventuallyEq_of_mem
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x); simp [g, hx])
      self_mem_Ici
  have hL : HasDerivWithinAt g d₀ (Iic 0) 0 := by
    have hlin : HasDerivWithinAt (fun x ↦ f 0 + x * d₀) d₀ (Iic 0) 0 :=
      (((hasDerivWithinAt_id (0 : ℝ) (Iic 0)).mul_const d₀).const_add (f 0)).congr_deriv
        (by simp)
    refine hlin.congr (fun x (hx : x ≤ 0) ↦ ?_) (by simp [g])
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [g]
    · simp [g, not_le.mpr hlt]
  have hu : (Iic (0 : ℝ)) ∪ Ici 0 = univ := by
    ext x; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total x 0
  rw [← hasDerivWithinAt_univ, ← hu]
  exact hL.union hR

private lemma piecewiseLinearIci_props {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv0 : HasDerivWithinAt f (f' 0) (Ici 0) 0)
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Ici 0))
    {C : ℝ} (hf_bdd : ∀ x ≥ 0, |f x| ≤ C) (hf'_bdd : ∀ x ≥ 0, |f' x| ≤ C) :
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
    ContinuousOn g (Ici 0) ∧
      (∀ x > 0, DifferentiableAt ℝ g x) ∧
      (∀ x ≥ 0, deriv g x = f' x) ∧
      ContinuousOn (deriv g) (Ici 0) ∧
      (∀ x ≥ 0, |g x| ≤ C) ∧
      (∀ x ≥ 0, |deriv g x| ≤ C) := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
  have hg_diff_all : ∀ x ≥ 0, HasDerivAt g (f' x) x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact hasDerivAt_zero_piecewise_extension hf_deriv0
    · refine (hf_deriv x hpos).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with y (hy : 0 < y)
      simp [g, hy.le]
  have hg'_eq : ∀ x ≥ 0, deriv g x = f' x := fun x hx ↦ (hg_diff_all x hx).deriv
  refine ⟨hf_cont.congr fun x (hx : 0 ≤ x) ↦ by simp [hx],
    fun x hx ↦ (hg_diff_all x hx.le).differentiableAt, hg'_eq,
    hf'_cont.congr fun x hx ↦ hg'_eq x hx,
    fun x hx ↦ by simpa [g, hx] using hf_bdd x hx,
    fun x hx ↦ by rw [hg'_eq x hx]; exact hf'_bdd x hx⟩

private lemma integral_bernsteinTail_expectation_eq_of_Ici {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv0 : HasDerivWithinAt f (f' 0) (Ici 0) 0)
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Ici 0))
    {C : ℝ} (hf_bdd : ∀ x ≥ 0, |f x| ≤ C) (hf'_bdd : ∀ x ≥ 0, |f' x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    b * ((∫ ω', f (inverseSubordinator H t ω') ∂Q) - f 0) +
        ∫ s in Ioc 0 t,
          ((∫ ω', f (inverseSubordinator H (t - s) ω') ∂Q) - f 0) * bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t, ∫ ω', f' (inverseSubordinator H s ω') ∂Q := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
  obtain ⟨hg_cont, hg_diff, hg'_eq, hg'_cont, hg_bdd, hg'_bdd⟩ :=
    piecewiseLinearIci_props hf_cont hf_deriv0 hf_deriv hf'_cont hf_bdd hf'_bdd
  have hvolt := hH.integral_bernsteinTail_expectation_eq hne hg_cont hg_diff hg'_cont
    hg_bdd hg'_bdd ht
  have heq_f : ∀ r, ∫ ω', g (inverseSubordinator H r ω') ∂Q =
      ∫ ω', f (inverseSubordinator H r ω') ∂Q := fun r ↦
    integral_congr_ae (ae_of_all _ fun ω' ↦ by simp [g, inverseSubordinator_nonneg H r ω'])
  have heq_f' : ∀ r, ∫ ω', deriv g (inverseSubordinator H r ω') ∂Q =
      ∫ ω', f' (inverseSubordinator H r ω') ∂Q := fun r ↦
    integral_congr_ae (ae_of_all _ fun ω' ↦ hg'_eq _ (inverseSubordinator_nonneg H r ω'))
  dsimp only [g] at heq_f heq_f'
  have hg0 : (if (0 : ℝ) ≤ 0 then f 0 else f 0 + 0 * f' 0) = f 0 := by simp
  simp_rw [heq_f, heq_f', hg0] at hvolt
  exact hvolt

private lemma bernsteinCaputoDeriv_expectation_eq_of_Ici {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv0 : HasDerivWithinAt f (f' 0) (Ici 0) 0)
    (hf_deriv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Ici 0))
    {C : ℝ} (hf_bdd : ∀ x ≥ 0, |f x| ≤ C) (hf'_bdd : ∀ x ≥ 0, |f' x| ≤ C)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ ∫ ω', f (inverseSubordinator H τ ω') ∂Q) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ ∫ ω', f (inverseSubordinator H τ ω') ∂Q) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν
      (fun τ ↦ ∫ ω', f (inverseSubordinator H τ ω') ∂Q)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv 0 b ν (fun τ ↦ ∫ ω', f (inverseSubordinator H τ ω') ∂Q) t =
      ∫ ω', f' (inverseSubordinator H t ω') ∂Q := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else f 0 + x * f' 0
  obtain ⟨hg_cont, hg_diff, hg'_eq, hg'_cont, hg_bdd, hg'_bdd⟩ :=
    piecewiseLinearIci_props hf_cont hf_deriv0 hf_deriv hf'_cont hf_bdd hf'_bdd
  have heq_fn : (fun τ ↦ ∫ ω', g (inverseSubordinator H τ ω') ∂Q) =
      fun τ ↦ ∫ ω', f (inverseSubordinator H τ ω') ∂Q := funext fun τ ↦
    integral_congr_ae (ae_of_all _ fun ω' ↦ by simp [g, inverseSubordinator_nonneg H τ ω'])
  have hcap := hH.bernsteinCaputoDeriv_expectation_eq hne hs₀ hg_cont hg_diff hg'_cont
    hg_bdd hg'_bdd (heq_fn ▸ hu_diff) (heq_fn ▸ hu'_int) (heq_fn ▸ hD_cont) ht
  rw [heq_fn] at hcap
  exact hcap.trans (integral_congr_ae (ae_of_all _ fun ω' ↦
    hg'_eq _ (inverseSubordinator_nonneg H t ω')))

/-- **Theorem 4.1 (unconditional Volterra form)**: if `p : ℝ → α → ℝ` solves `(4.8)`
`d/dt p(t, n) = op p t n` on `[0, ∞)` with `p(0, n) = q(n)` and bounded continuous `(p, op p)` on
`[0, ∞)`, and `op` satisfies the `(4.9)` expectation-commutation hypothesis, then
$p^f(t, n) = \int p(L_H(t), n)\,dQ$ solves the Volterra equation for all $t \ge 0$. -/
theorem volterra_timeChanged_of_op {Ω' α : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (inverseSubordinator H r ω') m ∂Q) τ n =
        ∫ ω', op p (inverseSubordinator H τ ω') n ∂Q)
    {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (inverseSubordinator H τ ω') m ∂Q
    pf 0 n = q n ∧
      b * (pf t n - q n) +
          ∫ s in Ioc 0 t, (pf (t - s) n - q n) * bernsteinTail 0 ν s =
        ∫ s in Ioc 0 t, op pf s n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  dsimp only
  have hpf0 : (∫ ω', p (inverseSubordinator H 0 ω') n ∂Q) = q n := by
    rw [integral_comp_inverseSubordinator_zero (fun x ↦ p x n)
      hH.1.isLevyProcess.zero_apply, hp0]
  refine ⟨hpf0, ?_⟩
  have hvolt := integral_bernsteinTail_expectation_eq_of_Ici hH hne hp_cont hp_deriv0 hp_deriv
    hop_cont hp_bdd hop_bdd ht
  rw [hp0] at hvolt
  refine hvolt.trans ?_
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hop_comm s hs.1.le).symm

/-- **Theorem 4.1 (pointwise Caputo–Bernstein form `(4.10)`)**: under the hypotheses of
`volterra_timeChanged_of_op` and regularity of $t \mapsto p^f(t, n)$,
$\mathcal{D}_t^f p^f(t, n) = (O_d\,p^f)(t, n)$ for every $t > 0$. -/
theorem bernsteinCaputoDeriv_timeChanged_of_op {Ω' α : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {p : ℝ → α → ℝ} (op : (ℝ → α → ℝ) → ℝ → α → ℝ) (q : α → ℝ) (n : α)
    (hp0 : p 0 n = q n)
    (hp_cont : ContinuousOn (fun x ↦ p x n) (Ici 0))
    (hp_deriv0 : HasDerivWithinAt (fun x ↦ p x n) (op p 0 n) (Ici 0) 0)
    (hp_deriv : ∀ x > 0, HasDerivAt (fun x ↦ p x n) (op p x n) x)
    (hop_cont : ContinuousOn (fun x ↦ op p x n) (Ici 0))
    {C : ℝ} (hp_bdd : ∀ x ≥ 0, |p x n| ≤ C) (hop_bdd : ∀ x ≥ 0, |op p x n| ≤ C)
    (hop_comm : ∀ τ ≥ 0,
      op (fun r m ↦ ∫ ω', p (inverseSubordinator H r ω') m ∂Q) τ n =
        ∫ ω', op p (inverseSubordinator H τ ω') n ∂Q)
    (hu_diff : ∀ r > 0,
      DifferentiableAt ℝ (fun τ ↦ ∫ ω', p (inverseSubordinator H τ ω') n ∂Q) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ ∫ ω', p (inverseSubordinator H τ ω') n ∂Q) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν
      (fun τ ↦ ∫ ω', p (inverseSubordinator H τ ω') n ∂Q)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (inverseSubordinator H τ ω') m ∂Q
    pf 0 n = q n ∧ bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ n) t = op pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  dsimp only
  have hpf0 : (∫ ω', p (inverseSubordinator H 0 ω') n ∂Q) = q n := by
    rw [integral_comp_inverseSubordinator_zero (fun x ↦ p x n)
      hH.1.isLevyProcess.zero_apply, hp0]
  refine ⟨hpf0, ?_⟩
  exact (bernsteinCaputoDeriv_expectation_eq_of_Ici hH hne hs₀ hp_cont hp_deriv0 hp_deriv
    hop_cont hp_bdd hop_bdd hu_diff hu'_int hD_cont ht).trans (hop_comm t ht.le).symm

/-- Time-independent finite-stencil linear difference operator
$(O_d u)(x, n) = \sum_{j \in S} c_j(n)\,u(x, \mathrm{shift}_j(n))$. -/
@[expose]
def finiteStencilOp {ι α : Type*} (S : Finset ι) (c : ι → α → ℝ)
    (shift : ι → α → α) (u : ℝ → α → ℝ) (x : ℝ) (n : α) : ℝ :=
  ∑ j ∈ S, c j n * u x (shift j n)

/-- Definitional unfolding of `finiteStencilOp`. -/
lemma finiteStencilOp_def {ι α : Type*} (S : Finset ι) (c : ι → α → ℝ)
    (shift : ι → α → α) (u : ℝ → α → ℝ) (x : ℝ) (n : α) :
    finiteStencilOp S c shift u x n = ∑ j ∈ S, c j n * u x (shift j n) := rfl

/-- Uniform boundedness of `finiteStencilOp` from uniform boundedness of `u` on `[0, ∞)`. -/
theorem abs_finiteStencilOp_le {ι α : Type*} (S : Finset ι) (c : ι → α → ℝ)
    (shift : ι → α → α) {u : ℝ → α → ℝ} {C : ℝ}
    (hu : ∀ m, ∀ x ≥ 0, |u x m| ≤ C) (n : α) {x : ℝ} (hx : 0 ≤ x) :
    |finiteStencilOp S c shift u x n| ≤ (∑ j ∈ S, |c j n|) * C := by
  rw [finiteStencilOp_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hu (shift j n) x hx) (abs_nonneg _)

/-- Continuity of `finiteStencilOp` on `[0, ∞)` when each shifted slice is continuous. -/
theorem continuousOn_finiteStencilOp {ι α : Type*} (S : Finset ι) (c : ι → α → ℝ)
    (shift : ι → α → α) {u : ℝ → α → ℝ} (n : α)
    (hu : ∀ j ∈ S, ContinuousOn (fun x ↦ u x (shift j n)) (Ici 0)) :
    ContinuousOn (fun x ↦ finiteStencilOp S c shift u x n) (Ici 0) := by
  rw [show (fun x ↦ finiteStencilOp S c shift u x n) =
      fun x ↦ ∑ j ∈ S, c j n * u x (shift j n) from funext fun x ↦ finiteStencilOp_def ..]
  exact continuousOn_finsetSum S fun j hj ↦ continuousOn_const.mul (hu j hj)

/-- Automatic `(4.9)` commutation identity for `finiteStencilOp`: time-independent finite-stencil
operators commute with integration against $L_H(t)$. -/
theorem finiteStencilOp_expectation_eq {Ω' ι α : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {H : ℝ → Ω' → ℝ} (hH : IsSubordinator Q H)
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) {u : ℝ → α → ℝ} {n : α}
    (hu_cont : ∀ j ∈ S, ContinuousOn (fun x ↦ u x (shift j n)) (Ici 0))
    {C : ℝ} (hu_bdd : ∀ j ∈ S, ∀ x ≥ 0, |u x (shift j n)| ≤ C) (τ : ℝ) :
    finiteStencilOp S c shift (fun r m ↦ ∫ ω', u (inverseSubordinator H r ω') m ∂Q) τ n =
      ∫ ω', finiteStencilOp S c shift u (inverseSubordinator H τ ω') n ∂Q := by
  have hint : ∀ j ∈ S,
      Integrable (fun ω' ↦ c j n * u (inverseSubordinator H τ ω') (shift j n)) Q := by
    intro j hj
    let gext : ℝ → ℝ := fun x ↦ u (max 0 x) (shift j n)
    have hg_cont : Continuous gext :=
      (hu_cont j hj).comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hm : AEStronglyMeasurable (fun ω' ↦ u (inverseSubordinator H τ ω') (shift j n)) Q := by
      have heq : (fun ω' ↦ u (inverseSubordinator H τ ω') (shift j n)) =
          gext ∘ inverseSubordinator H τ := by
        ext ω'; simp [gext, max_eq_right (inverseSubordinator_nonneg H τ ω')]
      rw [heq]
      exact (hg_cont.measurable.comp (hH.measurable_inverseSubordinator τ)).aestronglyMeasurable
    exact (Integrable.of_bound hm C (ae_of_all _ fun ω' ↦ by
      rw [Real.norm_eq_abs]; exact hu_bdd j hj _ (inverseSubordinator_nonneg H τ ω'))).const_mul _
  simp only [finiteStencilOp_def]
  rw [integral_finsetSum S hint]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

/-- **Finite-stencil point-process Theorem 4.1 (Volterra form)**: for a jointly measurable
point process `N` on `(Ω, P)` whose PMF solves `d/dt p(t, m) = finiteStencilOp S c shift p t m`
with `p(0, m) = q(m)`, the product-space PMF of `timeChangedProcess N H` solves the Volterra
equation unconditionally for all $t \ge 0$. -/
theorem volterra_timeChanged_pointProcess_of_finiteStencil {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = m}
    pf 0 n = q n ∧
      b * (pf t n - q n) +
          ∫ s in Ioc 0 t, (pf (t - s) n - q n) * bernsteinTail 0 ν s =
        ∫ s in Ioc 0 t, finiteStencilOp S c shift pf s n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let p : ℝ → α → ℝ := fun x m ↦ P.real {ω | N x ω = m}
  let pf' : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (inverseSubordinator H τ ω') m ∂Q
  have heq : ∀ τ ≥ 0, ∀ m, (P.prod Q).real {z | timeChangedProcess N H τ z = m} = pf' τ m :=
    fun τ hτ m ↦ timeChanged_pmf_eq_expectation hmN
      (fun r _ ↦ hH.1.measurable_inverseSubordinator r) hτ m
  have hp_bdd : ∀ m, ∀ x ≥ 0, |p x m| ≤ (1 : ℝ) := fun m x _ ↦ by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hmain := volterra_timeChanged_of_op hH hne (finiteStencilOp S c shift) q n (hp0 n)
    (hp_cont n) (hn_deriv0 n) (hn_deriv n)
    (continuousOn_finiteStencilOp S c shift n fun j _ ↦ hp_cont (shift j n))
    (fun x hx ↦ (hp_bdd n x hx).trans (le_max_left 1 (∑ j ∈ S, |c j n|)))
    (fun x hx ↦ (abs_finiteStencilOp_le S c shift hp_bdd n hx).trans (by
      rw [mul_one]; exact le_max_right 1 _))
    (fun τ _ ↦ finiteStencilOp_expectation_eq hH.1 S c shift (fun j _ ↦ hp_cont (shift j n))
      (fun j _ x hx ↦ hp_bdd (shift j n) x hx) τ)
    ht
  refine ⟨(heq 0 le_rfl n).trans hmain.1, ?_⟩
  have hL : ∫ s in Ioc 0 t,
      ((P.prod Q).real {z | timeChangedProcess N H (t - s) z = n} - q n) *
        bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t, (pf' (t - s) n - q n) * bernsteinTail 0 ν s := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [heq (t - s) (sub_nonneg.mpr hs.2.le) n]
  have hR : ∫ s in Ioc 0 t, finiteStencilOp S c shift
      (fun τ m ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = m}) s n =
      ∫ s in Ioc 0 t, finiteStencilOp S c shift pf' s n := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      simp only [finiteStencilOp_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [heq s hs.1.le (shift j n)]
  dsimp only
  rw [heq t ht n, hL, hR]
  exact hmain.2

/-- **Finite-stencil point-process Theorem 4.1 (Caputo–Bernstein form `(4.10)`)**: under
regularity of $t \mapsto p_n^f(t)$, the product-space PMF of `timeChangedProcess N H` solves
$\mathcal{D}_t^f p_n^f(t) = (O_d\,p^f)(t, n)$ for every $t > 0$. -/
theorem bernsteinCaputoDeriv_timeChanged_pointProcess_of_finiteStencil {Ω Ω' ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    {N : ℝ → Ω → α} (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (S : Finset ι) (c : ι → α → ℝ) (shift : ι → α → α) (q : α → ℝ)
    (hp0 : ∀ m, P.real {ω | N 0 ω = m} = q m)
    (hp_cont : ∀ m, ContinuousOn (fun x ↦ P.real {ω | N x ω = m}) (Ici 0))
    (hn_deriv0 : ∀ n, HasDerivWithinAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) 0 n) (Ici 0) 0)
    (hn_deriv : ∀ n, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N x ω = n})
      (finiteStencilOp S c shift (fun x m ↦ P.real {ω | N x ω = m}) x n) x)
    (n : α)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ
      (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν
      (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α → ℝ := fun τ m ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = m}
    pf 0 n = q n ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ n) t = finiteStencilOp S c shift pf t n := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let p : ℝ → α → ℝ := fun x m ↦ P.real {ω | N x ω = m}
  let pf' : ℝ → α → ℝ := fun τ m ↦ ∫ ω', p (inverseSubordinator H τ ω') m ∂Q
  have heq : ∀ τ ≥ 0, ∀ m, (P.prod Q).real {z | timeChangedProcess N H τ z = m} = pf' τ m :=
    fun τ hτ m ↦ timeChanged_pmf_eq_expectation hmN
      (fun r _ ↦ hH.1.measurable_inverseSubordinator r) hτ m
  have hp_bdd : ∀ m, ∀ x ≥ 0, |p x m| ≤ (1 : ℝ) := fun m x _ ↦ by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hEq : Set.EqOn (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n})
      (fun τ ↦ pf' τ n) (Ici 0) := fun τ hτ ↦ heq τ hτ n
  have hdiff' : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ pf' τ n) r := fun r hr ↦
    (hu_diff r hr).congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)).symm
  have hint' : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) *
      deriv (fun τ ↦ pf' τ n) r) (Ioi 0) := by
    refine hu'_int.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [(hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq]
  have hD_eq : ∀ r > 0, bernsteinCaputoDeriv 0 b ν
      (fun τ ↦ (P.prod Q).real {z | timeChangedProcess N H τ z = n}) r =
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf' τ n) r := fun r hr ↦ by
    rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def,
      (hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [(hEq.eventuallyEq_of_mem (Ici_mem_nhds (sub_pos.mpr hs.2))).deriv_eq]
  have hmain := bernsteinCaputoDeriv_timeChanged_of_op hH hne hs₀ (finiteStencilOp S c shift) q n
    (hp0 n) (hp_cont n) (hn_deriv0 n) (hn_deriv n)
    (continuousOn_finiteStencilOp S c shift n fun j _ ↦ hp_cont (shift j n))
    (fun x hx ↦ (hp_bdd n x hx).trans (le_max_left 1 (∑ j ∈ S, |c j n|)))
    (fun x hx ↦ (abs_finiteStencilOp_le S c shift hp_bdd n hx).trans (by
      rw [mul_one]; exact le_max_right 1 _))
    (fun τ _ ↦ finiteStencilOp_expectation_eq hH.1 S c shift (fun j _ ↦ hp_cont (shift j n))
      (fun j _ x hx ↦ hp_bdd (shift j n) x hx) τ)
    hdiff' hint' (hD_cont.congr fun r hr ↦ (hD_eq r hr).symm) ht
  refine ⟨(heq 0 le_rfl n).trans hmain.1, ?_⟩
  dsimp only
  rw [hD_eq t ht]
  refine hmain.2.trans ?_
  simp only [finiteStencilOp_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [heq t ht.le (shift j n)]

end Theorem41

end Papers.arxiv_2510_12531
