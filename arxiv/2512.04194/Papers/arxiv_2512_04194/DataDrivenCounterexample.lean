module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matisse Teuwen, Mathijs Schuurmans,
   Panagiotis Patrinos, "Probabilistic Safety under Arbitrary Disturbance Distributions using
   Piecewise-Affine Control Barrier Functions", arXiv:2512.04194v1,
   https://arxiv.org/abs/2512.04194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04194.DataDriven

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Counterexample to Proposition 4.2 (`prop:dd-guarantee-general`) in `arXiv:2512.04194v1`

This module constructs an explicit counterexample (`erratum_dd_guarantee_general_counterexample`)
showing that Proposition 4.2 (`prop:dd-guarantee-general`) of Teuwen, Schuurmans, and Patrinos
(`arXiv:2512.04194v1`) does not hold when a single dataset `𝒟 ~ Pξ^D` is reused across multiple
time steps on a continuous state space `S` with state-dependent disturbance `g(x, ξ)`.

## Construction summary

* State, input, and disturbance dimensions `n = m = nXi = 1`, single half-line barrier
  `B.barrier x = x 0` (`d = 1`, `p = ![1]`, `S = {x | 0 ≤ x 0}`), input set `U = Set.univ`,
  decay rate `α = 0`, and horizon `N = 2`.
* Risk and confidence parameters `ε = 1 / 2`, `γ_tilde = 1 / 2`, `δ = 1 / 4 ≤ 1 - (1 - ε)^(1 / 2)`,
  `γ = 1 / 4 ≤ γ_tilde / 2`, and sample size `D = 5 > D_min(1 / 4, 1 / 4)`.
* Disturbance distribution `Pξ = (1 / 16) ∑_{a=1}^{16} δ_{e₀(a)}` supported on 16 points in `ℝ¹`.
* Each 5-sample dataset `𝒟 ∈ {1, ..., 16}^5` is encoded into a safe state `x_{code(𝒟)} ∈ S`. At
  `x = 0`, `g(0, ξ) = 0` and `κ_𝒟(0) = x_{code(𝒟)}`; at `x = x_m`, `g(x_m, ξ) = +e₀(1)` on the
  at most 5 points appearing in dataset `m` and `-e₀(1)` on the remaining at least 11 points, so
  `q_{1/4}(⟪c_{00}, g(x, ξ)⟫) = -1` at every fixed `x`, yet `Z_{(0)}^{00}(x_{code(𝒟)}) = +1` for
  every dataset `𝒟 ∈ supp(Pξ^5)`.
* Consequently, `κ_𝒟` satisfies Lemma 4.2 (`cor:conditions-dd`) everywhere and `B.barrier` is a
  `(1/4, 1/4)`-pCBF (`IsHighConfProbCBF`), yet `P_2(0; κ_𝒟) ≥ 11 / 16 > 1 / 2 = ε` for
  `Pξ^5`-almost every dataset `𝒟`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_04194

section CounterexampleHelpers

private lemma digit_base16_encode :
    ∀ (k : ℕ) (a : Fin k → Fin 16) (t : Fin k),
      ((∑ s : Fin k, (a s : ℕ) * 16 ^ (s : ℕ)) / 16 ^ (t : ℕ)) % 16 = (a t : ℕ)
  | 0, _, t => Fin.elim0 t
  | k + 1, a, t => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    set rest : ℕ := ∑ s : Fin k, (a s.succ : ℕ) * 16 ^ (s : ℕ)
    have hpow : (∑ s : Fin k, (a s.succ : ℕ) * 16 ^ ((s : ℕ) + 1)) = 16 * rest := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hpow]
    cases t using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (a 0).isLt
    | succ j =>
      simp only [Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt (a 0).isLt, zero_add]
      exact digit_base16_encode k (fun s ↦ a s.succ) j

private lemma e0_eq_iff (x y : ℝ) :
    EuclideanSpace.single (0 : Fin 1) x = EuclideanSpace.single (0 : Fin 1) y ↔ x = y := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simpa only [PiLp.single_apply, ↓reduceIte] using h0
  · intro h
    rw [h]

private lemma inner_e0_single (x : ℝ) :
    ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 1) x⟫_ℝ = x := by
  simp [EuclideanSpace.inner_single_left]

private lemma orderStatistic_const {D : ℕ} {k : Fin D} (c : ℝ) :
    TauCeti.orderStatistic k (fun _ ↦ c) = c := by
  rw [TauCeti.orderStatistic_def]

private def ceSampleFinset (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  Finset.univ.image fun t : Fin 5 ↦
    EuclideanSpace.single 0 ((((m / 16 ^ (t : ℕ)) % 16 : ℕ) : ℝ) + 1)

private lemma card_ceSampleFinset_le (m : ℕ) : (ceSampleFinset m).card ≤ 5 := by
  calc (ceSampleFinset m).card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
    _ = 5 := Fintype.card_fin 5

private def ceStateOfCode (m : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((m : ℝ) + 1)

private def ceDisturbance (x ξ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if 1 ≤ x 0 then
    if ξ ∈ ceSampleFinset (Nat.floor (x 0) - 1) then
      EuclideanSpace.single 0 (1 : ℝ)
    else EuclideanSpace.single 0 (-1 : ℝ)
  else 0

private lemma measurable_ceDisturbance : Measurable (Function.uncurry ceDisturbance) := by
  let coord0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hcoord0 : Measurable coord0 := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hge1 : MeasurableSet {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      1 ≤ q.1 0} :=
    measurableSet_le measurable_const (hcoord0.comp measurable_fst)
  let idx : EuclideanSpace ℝ (Fin 1) → ℕ := fun x ↦ Nat.floor (x 0) - 1
  have hidx : Measurable idx :=
    (measurable_of_countable (fun k : ℕ ↦ k - 1)).comp (Nat.measurable_floor.comp hcoord0)
  let Sfin : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ⋃ m : ℕ, (idx ⁻¹' {m}) ×ˢ (ceSampleFinset m : Set _)
  have hSfin : MeasurableSet Sfin :=
    MeasurableSet.iUnion fun m ↦
      (hidx (measurableSet_singleton m)).prod (ceSampleFinset m).measurableSet
  have hEq :
      {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        q.2 ∈ ceSampleFinset (idx q.1)} = Sfin := by
    ext ⟨x, ξ⟩
    simp only [Sfin, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun h ↦ ⟨idx x, rfl, h⟩, fun ⟨m, hm, hξ⟩ ↦ hm ▸ hξ⟩
  have hbranch : Measurable (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      if q.2 ∈ ceSampleFinset (idx q.1) then
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      else EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [hEq]
    exact hSfin
  exact Measurable.ite hge1 hbranch measurable_const

private lemma ceDisturbance_zero (w : EuclideanSpace ℝ (Fin 1)) : ceDisturbance 0 w = 0 := by
  have hnot : ¬ (1 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)) 0 := by simp
  simp [ceDisturbance]

private lemma ceStateOfCode_ne_zero (m : ℕ) : ceStateOfCode m ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp only [ceStateOfCode, PiLp.single_apply, ↓reduceIte, PiLp.zero_apply] at h0
  linarith

private lemma ceDisturbance_ceStateOfCode (m : ℕ) (w : EuclideanSpace ℝ (Fin 1)) :
    ceDisturbance (ceStateOfCode m) w =
      if w ∈ ceSampleFinset m then EuclideanSpace.single 0 (1 : ℝ)
      else EuclideanSpace.single 0 (-1 : ℝ) := by
  have hx0 : (ceStateOfCode m) 0 = ((m + 1 : ℕ) : ℝ) := by
    simp [ceStateOfCode, Nat.cast_add]
  have hge1 : (1 : ℝ) ≤ (ceStateOfCode m) 0 := by
    rw [hx0]
    norm_cast
    omega
  have hfloor : Nat.floor ((ceStateOfCode m) 0) - 1 = m := by
    rw [hx0, Nat.floor_natCast, Nat.add_sub_cancel]
  simp only [ceDisturbance, hge1, ↓reduceIte, hfloor]

private def ceCodeOfDataset (𝒟 : Dataset 5 1) : ℕ :=
  ∑ t : Fin 5, ((Nat.floor (𝒟 t 0) - 1) % 16) * 16 ^ (t : ℕ)

private lemma measurable_ceCodeOfDataset : Measurable ceCodeOfDataset := by
  have hcoord0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have ht : Measurable (fun 𝒟 : Dataset 5 1 ↦ Nat.floor (𝒟 t 0)) :=
    Nat.measurable_floor.comp (hcoord0.comp (measurable_pi_apply t))
  exact (measurable_of_countable (fun k : ℕ ↦ ((k - 1) % 16) * 16 ^ (t : ℕ))).comp ht

private lemma ceCodeOfDataset_eq_encode (a : Fin 5 → Fin 16) :
    ceCodeOfDataset (fun t ↦ EuclideanSpace.single 0 (((a t : ℕ) : ℝ) + 1)) =
      ∑ t : Fin 5, (a t : ℕ) * 16 ^ (t : ℕ) := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht0 : (EuclideanSpace.single (0 : Fin 1) (((a t : ℕ) : ℝ) + 1)) 0 =
      ((((a t : ℕ) + 1 : ℕ)) : ℝ) := by
    simp [Nat.cast_add]
  rw [ht0, Nat.floor_natCast, Nat.add_sub_cancel, Nat.mod_eq_of_lt (a t).isLt]

end CounterexampleHelpers

/-- **Counterexample to Proposition 4.2 (`prop:dd-guarantee-general`) in `arXiv:2512.04194v1`.**
With `n = m = nXi = 1`, `d = 1`, `p = ![1]`, `B.barrier x = x 0`, `U = Set.univ`, `α = 0`,
`N = 2`, `ε = 1 / 2`, `γ_tilde = 1 / 2`, `δ = 1 / 4`, `γ = 1 / 4`, `D = 5`, and a 16-point
uniform disturbance distribution `Pξ` on `ℝ¹`, there exist measurable dynamics `f, g` and a
measurable data-dependent controller `κ` satisfying all hypotheses of Lemma 4.2
(`cor:conditions-dd`) and making `B.barrier` a `(1 / 4, 1 / 4)`-pCBF (`IsHighConfProbCBF`), yet
`(datasetMeasure Pξ 5).real {𝒟 | exitProbConst P f g ξ B.safeSet 2 0 (κ 𝒟) ≤ 1 / 2}`
is `0 < 1 - 1 / 2`. -/
theorem erratum_dd_guarantee_general_counterexample :
    ∃ (p : Fin 1 → ℕ) (_ : ∀ i, NeZero (p i)),
      p = ![1] ∧
      ∃ (B : PiecewiseAffineBarrier 1 1 p)
        (Pξ : Measure (EuclideanSpace ℝ (Fin 1)))
        (_ : IsProbabilityMeasure Pξ)
        (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (κ : Dataset 5 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        Measurable (Function.uncurry f) ∧
        Measurable (Function.uncurry g) ∧
        (∀ x, Measurable (fun 𝒟 ↦ κ 𝒟 x)) ∧
        (∀ 𝒟, Measurable (κ 𝒟)) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ B.safeSet ∧
        (∃ hD : ∀ i : Fin 1,
            Statistics.minSampleCount ((1 / 4 : ℝ) / totalFacets p)
              (uniformRiskAlloc 1 (1 / 4) i) < ((5 : ℕ) : ℝ),
          ∀ 𝒟 ∈ datasetSupport Pξ 5, ∀ x ∈ B.safeSet, ∀ i : Fin 1, ∃ j : Fin (p i),
            -B.empQuantile g (uniformRiskAlloc 1 (1 / 4)) (1 / 4) i j x
                (binomialQuantileNat_facet_sub_one_lt
                  (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
                  (fun i ↦ by simp only [uniformRiskAlloc_def]; norm_num) hD i) 𝒟 ≤
              ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde 0 i j x) ∧
        IsHighConfProbCBF Pξ f g Set.univ B.barrier 5 (1 / 4) (1 / 4) ∧
        (datasetMeasure Pξ 5).real
          {𝒟 | exitProbConst (Measure.infinitePi (fun _ : ℕ ↦ Pξ))
            f g (fun k (ω : ℕ → _) ↦ ω k) B.safeSet 2 0 (κ 𝒟) ≤ 1 / 2} <
          1 - (1 / 2 : ℝ) := by
  let p : Fin 1 → ℕ := fun _ ↦ 1
  have hp : ∀ i : Fin 1, NeZero (p i) := fun _ ↦ ⟨by decide⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let B : PiecewiseAffineBarrier 1 1 p :=
    { c := fun _ _ ↦ e0
      b := fun _ _ ↦ 0 }
  let pts : Fin 16 → EuclideanSpace ℝ (Fin 1) :=
    fun a ↦ EuclideanSpace.single 0 (((a : ℕ) : ℝ) + 1)
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    rw [e0_eq_iff] at hab
    have hnat : (a : ℕ) = (b : ℕ) := by
      exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = (b : ℕ))
    exact Fin.ext hnat
  let Pξ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 16 : ℝ≥0∞) • ∑ a : Fin 16, Measure.dirac (pts a)
  have hPξ : IsProbabilityMeasure Pξ := by
    refine ⟨?_⟩
    rw [← ENNReal.toReal_eq_one_iff]
    simp only [Pξ, smul_apply, sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    rw [ENNReal.toReal_mul]
    norm_num
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ u ↦ u
  have hf : Measurable (Function.uncurry f) := continuous_snd.measurable
  let δi : Fin 1 → ℝ := uniformRiskAlloc 1 (1 / 4)
  have hγ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδi : ∀ i : Fin 1, δi i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    simp only [δi, uniformRiskAlloc_def]
    norm_num
  have htf : totalFacets p = 1 := by simp [totalFacets_def, p]
  have hD : ∀ i : Fin 1,
      Statistics.minSampleCount ((1 / 4 : ℝ) / totalFacets p) (δi i) < ((5 : ℕ) : ℝ) := by
    intro i
    rw [htf]
    simp only [Nat.cast_one, div_one, δi, uniformRiskAlloc_def]
    exact (Statistics.minSampleCount_lt_iff (by norm_num) ⟨by norm_num, by norm_num⟩ 5).mpr
      (by norm_num)
  let hτ := binomialQuantileNat_facet_sub_one_lt hγ hδi hD
  let κ : Dataset 5 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun 𝒟 x ↦
      if x = 0 then ceStateOfCode (ceCodeOfDataset 𝒟)
      else (-B.empQuantile ceDisturbance δi (1 / 4) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟) • e0
  have hκ_meas_D : ∀ x, Measurable (fun 𝒟 ↦ κ 𝒟 x) := by
    intro x
    by_cases hx : x = 0
    · simp only [κ, hx, ↓reduceIte, ceStateOfCode]
      exact (EuclideanSpace.measurable_single 0).comp
        ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ) + 1)).comp measurable_ceCodeOfDataset)
    · simp only [κ, hx, ↓reduceIte]
      have hsamp : Measurable (fun 𝒟 : Dataset 5 1 ↦
          fun t : Fin 5 ↦ ⟪B.c 0 ⟨0, by decide⟩, ceDisturbance x (𝒟 t)⟫_ℝ) := by
        rw [measurable_pi_iff]
        intro t
        have hgx : Measurable (ceDisturbance x) :=
          measurable_ceDisturbance.comp (measurable_const.prodMk measurable_id)
        exact (innerSL ℝ (B.c 0 ⟨0, by decide⟩)).continuous.measurable.comp
          (hgx.comp (measurable_pi_apply t))
      have hq : Measurable (fun 𝒟 : Dataset 5 1 ↦
          B.empQuantile ceDisturbance δi (1 / 4) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟) := by
        simp only [PiecewiseAffineBarrier.empQuantile_def, PiecewiseAffineBarrier.empSample_def]
        exact (TauCeti.measurable_orderStatistic _).comp hsamp
      exact hq.neg.smul_const e0
  have hκ_meas_x : ∀ 𝒟, Measurable (κ 𝒟) := by
    intro 𝒟
    have hsamp : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        fun t : Fin 5 ↦ ⟪B.c 0 ⟨0, by decide⟩, ceDisturbance x (𝒟 t)⟫_ℝ) := by
      rw [measurable_pi_iff]
      intro t
      have hgt : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ceDisturbance x (𝒟 t)) :=
        measurable_ceDisturbance.comp (measurable_id.prodMk measurable_const)
      exact (innerSL ℝ (B.c 0 ⟨0, by decide⟩)).continuous.measurable.comp hgt
    have hq : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        B.empQuantile ceDisturbance δi (1 / 4) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟) := by
      simp only [PiecewiseAffineBarrier.empQuantile_def, PiecewiseAffineBarrier.empSample_def]
      exact (TauCeti.measurable_orderStatistic _).comp hsamp
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (hq.neg.smul_const e0)
  have hcond : ∀ 𝒟 ∈ datasetSupport Pξ 5, ∀ x ∈ B.safeSet, ∀ i : Fin 1, ∃ j : Fin (p i),
      -B.empQuantile ceDisturbance δi (1 / 4) i j x (hτ i) 𝒟 ≤
        ⟪B.c i j, f x (κ 𝒟 x)⟫_ℝ - B.bTilde 0 i j x := by
    intro 𝒟 _ x _ i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    refine ⟨⟨0, by decide⟩, ?_⟩
    by_cases hx : x = 0
    · subst hx
      have hsamp0 : B.empSample ceDisturbance 0 ⟨0, by decide⟩ 0 𝒟 = fun _ ↦ 0 := by
        ext t
        rw [B.empSample_apply, ceDisturbance_zero, inner_zero_right]
      have hq0 : B.empQuantile ceDisturbance δi (1 / 4) 0 ⟨0, by decide⟩ 0 (hτ 0) 𝒟 = 0 := by
        rw [B.empQuantile_def, hsamp0, orderStatistic_const]
      have hinner0 : ⟪B.c 0 ⟨0, by decide⟩, f 0 (κ 𝒟 0)⟫_ℝ =
          (ceCodeOfDataset 𝒟 : ℝ) + 1 := by
        rw [show B.c 0 ⟨0, by decide⟩ = e0 from rfl, show f 0 (κ 𝒟 0) = κ 𝒟 0 from rfl]
        simp only [κ, ↓reduceIte, ceStateOfCode, e0]
        rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
        simp
      have hb0 : B.bTilde 0 0 ⟨0, by decide⟩ 0 = 0 := by
        simp [B, PiecewiseAffineBarrier.bTilde_def]
      rw [hq0, hinner0, hb0, neg_zero, sub_zero]
      positivity
    · have hinner : ⟪B.c 0 ⟨0, by decide⟩, f x (κ 𝒟 x)⟫_ℝ =
          -B.empQuantile ceDisturbance δi (1 / 4) 0 ⟨0, by decide⟩ x (hτ 0) 𝒟 := by
        rw [show B.c 0 ⟨0, by decide⟩ = e0 from rfl, show f x (κ 𝒟 x) = κ 𝒟 x from rfl]
        simp only [κ, hx, ↓reduceIte, e0]
        rw [real_inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply]
        simp
      have hb : B.bTilde 0 0 ⟨0, by decide⟩ x = 0 := by
        simp [B, PiecewiseAffineBarrier.bTilde_def]
      rw [hinner, hb, sub_zero]
  have hhc : IsHighConfProbCBF Pξ f ceDisturbance Set.univ B.barrier 5 (1 / 4) (1 / 4) := by
    refine isHighConfProbCBF_of_dataDriven Pξ B f ceDisturbance
      (fun x ↦ measurable_ceDisturbance.comp (measurable_const.prodMk measurable_id)) Set.univ
      ⟨by norm_num, by norm_num⟩ hγ δi hδi
      (by simp [δi, uniformRiskAlloc_def]) hD κ (fun x _ ↦ hκ_meas_D x)
      (fun _ _ _ ↦ Set.mem_univ _) hcond
  have h0_safe : (0 : EuclideanSpace ℝ (Fin 1)) ∈ B.safeSet := by
    rw [B.mem_safeSet_iff, B.barrier_def, Finset.le_inf'_iff]
    intro i _
    rw [B.polyBarrier_def, Finset.le_sup'_iff]
    refine ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
    simp [B, PiecewiseAffineBarrier.facetVal_def]
  let Valid : Set (Dataset 5 1) := {𝒟 | ∀ t : Fin 5, 𝒟 t ∈ Set.range pts}
  have hValid_compl_null : (datasetMeasure Pξ 5) Validᶜ = 0 := by
    have hcompl : Validᶜ = ⋃ t : Fin 5, (Function.eval t) ⁻¹' (Set.range pts)ᶜ := by
      ext 𝒟
      simp [Valid]
    rw [hcompl, ← nonpos_iff_eq_zero]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    refine le_of_eq (Finset.sum_eq_zero fun t _ ↦ ?_)
    have hmp := measurePreserving_eval (fun _ : Fin 5 ↦ Pξ) t
    have hpts_eq : Set.range pts = ((Finset.univ.image pts : Finset _) : Set _) := by
      ext w
      simp
    rw [datasetMeasure_def, hpts_eq,
      hmp.measure_preimage (Finset.univ.image pts).measurableSet.compl.nullMeasurableSet]
    simp only [Pξ, smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply' _
      (Finset.univ.image pts).measurableSet.compl]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
    have ha : pts a ∈ ((Finset.univ.image pts : Finset _) : Set _) := by
      simp
    simp
  let Ω := ℕ → EuclideanSpace ℝ (Fin 1)
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Pξ)
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ ω k
  have hlaw1 : ProbabilityTheory.HasLaw (ξ 1) Pξ P :=
    ⟨(measurable_pi_apply 1).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Pξ) 1⟩
  have hexit_ge : ∀ 𝒟 ∈ Valid,
      (11 / 16 : ℝ) ≤ exitProbConst P f ceDisturbance ξ B.safeSet 2 0 (κ 𝒟) := by
    intro 𝒟 h𝒟
    choose a ha using h𝒟
    let m0 : ℕ := ∑ t : Fin 5, (a t : ℕ) * 16 ^ (t : ℕ)
    have h𝒟_fun : 𝒟 = fun t ↦ EuclideanSpace.single 0 (((a t : ℕ) : ℝ) + 1) := by
      ext t j
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (ha t).symm
    have hcode_eq : ceCodeOfDataset 𝒟 = m0 := by
      rw [h𝒟_fun, ceCodeOfDataset_eq_encode a]
    have hx1 : ∀ ω, trajectory f ceDisturbance (fun _ ↦ κ 𝒟) 0 ξ 1 ω = ceStateOfCode m0 := by
      intro ω
      rw [trajectory_succ_apply, trajectory_zero_apply]
      simp only [f, κ, ↓reduceIte, hcode_eq, ceDisturbance_zero, add_zero]
    have hq_m0 : B.empQuantile ceDisturbance δi (1 / 4) 0 ⟨0, by decide⟩
        (ceStateOfCode m0) (hτ 0) 𝒟 = 1 := by
      have hsamp1 : B.empSample ceDisturbance 0 ⟨0, by decide⟩ (ceStateOfCode m0) 𝒟 =
          fun _ ↦ 1 := by
        ext t
        have ht_mem : 𝒟 t ∈ ceSampleFinset m0 := by
          rw [← ha t]
          refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
          simp only [pts, m0, digit_base16_encode 5 a t]
        rw [B.empSample_apply, ceDisturbance_ceStateOfCode m0 (𝒟 t)]
        simp only [ht_mem, ↓reduceIte]
        exact inner_e0_single 1
      rw [B.empQuantile_def, hsamp1, orderStatistic_const]
    have hκ_m0 : κ 𝒟 (ceStateOfCode m0) = EuclideanSpace.single 0 (-1 : ℝ) := by
      simp only [κ, ceStateOfCode_ne_zero m0, ↓reduceIte, hq_m0, neg_smul, one_smul, e0]
      ext j
      fin_cases j
      simp
    let BadA : Finset (Fin 16) := Finset.univ.filter fun b : Fin 16 ↦ pts b ∉ ceSampleFinset m0
    have hBadA_card : 11 ≤ BadA.card := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 16))) (p := fun b : Fin 16 ↦ pts b ∈ ceSampleFinset m0)
      have himg : (Finset.univ.filter fun b : Fin 16 ↦ pts b ∈ ceSampleFinset m0).card ≤
          (ceSampleFinset m0).card := by
        refine Finset.card_le_card_of_injOn pts (fun b hb ↦ (Finset.mem_filter.mp hb).2)
          (fun b₁ _ b₂ _ h ↦ hpts_inj h)
      have hcard16 : (Finset.univ : Finset (Fin 16)).card = 16 := Fintype.card_fin 16
      have h5 := card_ceSampleFinset_le m0
      have hbad_eq :
          Finset.univ.filter (fun b : Fin 16 ↦ ¬ pts b ∈ ceSampleFinset m0) = BadA := rfl
      rw [hbad_eq, hcard16] at hsplit
      omega
    let BadSet : Set (EuclideanSpace ℝ (Fin 1)) := {w | ∃ b ∈ BadA, w = pts b}
    have hBadSet_meas : MeasurableSet BadSet := by
      have heq : BadSet = ⋃ b ∈ BadA, {pts b} := by
        ext w
        simp [BadSet]
      rw [heq]
      exact Finset.measurableSet_biUnion BadA fun b _ ↦ measurableSet_singleton _
    have hPξ_bad : (11 / 16 : ℝ) ≤ Pξ.real BadSet := by
      rw [measureReal_def]
      simp only [Pξ, smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply' _ hBadSet_meas]
      have hsum_eq : (∑ a : Fin 16, BadSet.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pts a)) =
          (BadA.card : ℝ≥0∞) := by
        have hfilt : (∑ a : Fin 16, BadSet.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pts a)) =
            ∑ _a ∈ BadA, (1 : ℝ≥0∞) := by
          trans (∑ a ∈ (Finset.univ : Finset (Fin 16)), if a ∈ BadA then (1 : ℝ≥0∞) else 0)
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases haB : a ∈ BadA
            · have ha_mem : pts a ∈ BadSet := ⟨a, haB, rfl⟩
              simp [haB, ha_mem]
            · have ha_not : pts a ∉ BadSet := by
                rintro ⟨b', hb', heq⟩
                exact haB (hpts_inj heq ▸ hb')
              simp [haB, ha_not]
          · rw [← Finset.sum_filter, Finset.filter_univ_mem]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_eq' :
          (∑ a : Fin 16, BadSet.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) (pts a)) =
            (BadA.card : ℝ≥0∞) := hsum_eq
      rw [hsum_eq', ENNReal.toReal_mul, ENNReal.toReal_natCast]
      have h16 : ((1 / 16 : ℝ≥0∞)).toReal = (1 / 16 : ℝ) := by norm_num
      rw [h16]
      have h11 : (11 : ℝ) ≤ BadA.card := by exact_mod_cast hBadA_card
      linarith
    have hsub_exit : ξ 1 ⁻¹' BadSet ⊆
        {ω | ∃ k ∈ Finset.Icc 1 2,
          trajectory f ceDisturbance (fun _ ↦ κ 𝒟) 0 ξ k ω ∉ B.safeSet} := by
      rintro ω ⟨b, hb, hωb⟩
      refine ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      rw [trajectory_succ_apply, hx1 ω]
      have hnot_mem : pts b ∉ ceSampleFinset m0 := (Finset.mem_filter.mp hb).2
      have hx2 : f (ceStateOfCode m0) (κ 𝒟 (ceStateOfCode m0)) +
          ceDisturbance (ceStateOfCode m0) (ξ 1 ω) = EuclideanSpace.single 0 (-2 : ℝ) := by
        rw [hκ_m0, hωb, ceDisturbance_ceStateOfCode m0 (pts b)]
        simp only [hnot_mem, ↓reduceIte, f]
        ext j
        fin_cases j
        simp
        norm_num
      rw [hx2, B.mem_safeSet_iff, B.barrier_def, Finset.le_inf'_iff]
      push Not
      refine ⟨0, Finset.mem_univ 0, ?_⟩
      rw [B.polyBarrier_def, Finset.sup'_lt_iff]
      intro j _
      fin_cases j
      rw [B.facetVal_def, show B.c 0 0 = e0 from rfl, show B.b 0 0 = 0 from rfl, sub_zero,
        inner_e0_single]
      norm_num
    calc (11 / 16 : ℝ) ≤ Pξ.real BadSet := hPξ_bad
      _ = P.real (ξ 1 ⁻¹' BadSet) := by
          rw [measureReal_def, ← hlaw1.map_eq,
            Measure.map_apply (measurable_pi_apply 1) hBadSet_meas, measureReal_def]
      _ ≤ exitProbConst P f ceDisturbance ξ B.safeSet 2 0 (κ 𝒟) := by
          rw [exitProbConst_def, exitProb_def]
          exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_exit)
  have hsub_compl :
      {𝒟 | exitProbConst P f ceDisturbance ξ B.safeSet 2 0 (κ 𝒟) ≤ 1 / 2} ⊆ Validᶜ := by
    intro 𝒟 h𝒟 h𝒟V
    have h11 := hexit_ge 𝒟 h𝒟V
    rw [Set.mem_ofPred_eq] at h𝒟
    linarith
  have : IsProbabilityMeasure (datasetMeasure Pξ 5) := by
    rw [datasetMeasure_def]
    infer_instance
  have hzero :
      (datasetMeasure Pξ 5).real
        {𝒟 | exitProbConst P f ceDisturbance ξ B.safeSet 2 0 (κ 𝒟) ≤ 1 / 2} = 0 := by
    rw [measureReal_def]
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    calc ((datasetMeasure Pξ 5)
          {𝒟 | exitProbConst P f ceDisturbance ξ B.safeSet 2 0 (κ 𝒟) ≤ 1 / 2}).toReal
        ≤ ((datasetMeasure Pξ 5) Validᶜ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
      _ = 0 := by rw [hValid_compl_null, ENNReal.toReal_zero]
  refine ⟨p, hp, by ext i; fin_cases i; rfl, B, Pξ, hPξ, f, ceDisturbance, κ, hf,
    measurable_ceDisturbance, hκ_meas_D, hκ_meas_x, h0_safe, ⟨hD, hcond⟩, hhc, ?_⟩
  rw [hzero]
  norm_num

end Papers.arxiv_2512_04194

end
