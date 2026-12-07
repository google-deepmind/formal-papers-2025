module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132v4, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import Papers.arxiv_2512_04132.Defs
public import Papers.arxiv_2512_04132.BivBinomialDefs
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.BetaBinomial.Basic
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Laplace's Rule of Succession for Beta, Dirichlet, and Bivariate Binomial Channels

Formalization of Section 5 (Lemmas 5.1–5.2, sunrise rule, Proposition 5.3, and Discrepancy 3) of
Bart Jacobs, *A Fresh Look at Bivariate Binomial Distributions* (`arXiv:2512.04132v4`), under
standard Lean axioms.

## Main declarations

- `betaMeasure_mean`, `clampedBinomialKernel_eq_toMeasure_binomialNatPMF`,
  `betaBinomial_conjugate_posterior`, `betaBinomial_laplace_rule`, `laplace_sunrise_rule`:
  Beta–binomial conjugation and Laplace's sunrise rule `(K + 1) / (K + 2)`.
- `multisetRates`, `dirichletMeasure_mean`, `multinomialCountKernel`, `dirichletPosteriorKernel`,
  `map_swap_compProd_dirichletMeasure_multinomialCountKernel`,
  `countableBayesPosteriorKernel_dirichlet_multinomial_multiset`, `dirichlet_laplace_rule`:
  Dirichlet–multinomial conjugation and posterior mean `flrn (ψ + φ)`.
- `bivBinomialCountKernel`, `bivBinomialFiber`, `bivBinDirichlet_posterior_eq_mixture`,
  `bivBinDirichlet_posterior_dagger_eq_mixture`, `bivBinDirichletProp_posterior_mean`,
  `bivBinDirichletProp_posterior_mean_eq_flrn_avg`, `bivBinDirichletProp_posterior_mean_dagger`,
  `bivBinDirichletProp_unweighted_counterexample`, `not_forall_bivBinDirichletProp_literal`:
  bivariate binomial Dirichlet–multinomial weighted posterior mixture and mean, Mathlib `†`
  restatement, plus Discrepancy 3 counterexample and universal refutation
  (Proposition 5.3: `8/21 ≠ 5/14` at `K = 2`, `n₁ = n₂ = 1`,
  `ψ = |0,0⟩ + |0,1⟩ + |1,0⟩ + 2|1,1⟩`, `b = (1, 1)`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04132

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Lemma 5.1 (`BetaLem`) and Laplace's sunrise rule -/

/-- Mean of `betaMeasure α β` for positive naturals `α, β` is `α / (α + β)`. -/
theorem betaMeasure_mean {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂betaMeasure (α : ℝ) (β : ℝ) = (α : ℝ) / ((α : ℝ) + (β : ℝ)) :=
  TauCeti.Probability.integral_id_betaMeasure (Nat.cast_pos.mpr hα) (Nat.cast_pos.mpr hβ)

/-- Measure bridge: on `[0, 1]`, `clampedBinomialKernel K p` equals `(binomialNatPMF K
⟨p, hp⟩).toMeasure`. -/
theorem clampedBinomialKernel_eq_toMeasure_binomialNatPMF (K : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    clampedBinomialKernel K p = (binomialNatPMF K ⟨p, hp⟩).toMeasure := by
  rw [clampedBinomialKernel_apply, Set.projIcc_of_mem zero_le_one hp, toMeasure_binomialNatPMF]

/-- Beta–binomial conjugate posterior via `countableBayesPosteriorKernel`. -/
theorem betaBinomial_conjugate_posterior {α β K n : ℕ} (hα : 0 < α) (hβ : 0 < β) (hn : n ≤ K) :
    countableBayesPosteriorKernel (betaMeasure (α : ℝ) (β : ℝ)) (clampedBinomialKernel K)
        (betaMeasure (α : ℝ) (β : ℝ)) n =
      betaMeasure ((α + n : ℕ) : ℝ) ((β + (K - n) : ℕ) : ℝ) := by
  have hαR : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr hα
  have hβR : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ
  rw [countableBayesPosteriorKernel_betaMeasure_clampedBinomialKernel K hαR hβR,
    betaBinomialPosteriorKernel_apply_of_le (α : ℝ) (β : ℝ) hn]
  push_cast
  rfl

private lemma eq_of_ae_eq_of_singleton_ne_zero {K α : Type*} [MeasurableSpace K]
    {μ : Measure K} {f g : K → α} (hae : f =ᵐ[μ] g) {k : K} (hk : μ {k} ≠ 0) :
    f k = g k := by
  by_contra hne
  exact hk (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))

private lemma posterior_apply_eq_of_map_swap {Θ K : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace K] {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ K} [IsMarkovKernel κ] {m : Measure K}
    {κ' : Kernel K Θ} [IsMarkovKernel κ']
    (hrev : (π ⊗ₘ κ).map Prod.swap = m ⊗ₘ κ') (hm : κ ∘ₘ π = m)
    {k : K} (hk : m {k} ≠ 0) : (κ†π) k = κ' k := by
  have hcomp : ((κ ∘ₘ π) ⊗ₘ κ') = (π ⊗ₘ κ).map Prod.swap := by rw [hrev, hm]
  exact (eq_of_ae_eq_of_singleton_ne_zero (ae_eq_posterior_of_compProd_eq hcomp)
    (by rwa [hm])).symm

/-- Beta–binomial conjugate posterior via Mathlib's canonical `posterior` (`†`) kernel. -/
theorem posterior_betaMeasure_clampedBinomialKernel {α β K n : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hn : n ≤ K) :
    let _ : IsProbabilityMeasure (betaMeasure (α : ℝ) (β : ℝ)) :=
      isProbabilityMeasureBeta (Nat.cast_pos.mpr hα) (Nat.cast_pos.mpr hβ)
    ((clampedBinomialKernel K)†(betaMeasure (α : ℝ) (β : ℝ))) n =
      betaMeasure ((α + n : ℕ) : ℝ) ((β + (K - n) : ℕ) : ℝ) := by
  dsimp only
  have hαR : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr hα
  have hβR : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ
  let _ : IsProbabilityMeasure (betaMeasure (α : ℝ) (β : ℝ)) := isProbabilityMeasureBeta hαR hβR
  let _ : IsProbabilityMeasure (TauCeti.Probability.betaBinomialMeasure K (α : ℝ) (β : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure hαR hβR K
  let _ : IsMarkovKernel (betaBinomialPosteriorKernel K (α : ℝ) (β : ℝ)) :=
    isMarkovKernel_betaBinomialPosteriorKernel K hαR hβR
  have hpt := posterior_apply_eq_of_map_swap
    (map_swap_compProd_betaMeasure_clampedBinomialKernel K hαR hβR)
    (bind_betaMeasure_clampedBinomialKernel K hαR hβR)
    ((TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff hαR hβR K n).mpr hn)
  rw [hpt, betaBinomialPosteriorKernel_apply_of_le (α : ℝ) (β : ℝ) hn]
  push_cast
  rfl

/-- Beta–binomial conjugate posterior via regular conditional distributions `condDistrib`. -/
theorem betaBinomial_condDistrib_posterior {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ϑ : Ω → ℝ} {Y : Ω → ℕ} {α β K n : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) =
      betaMeasure (α : ℝ) (β : ℝ) ⊗ₘ clampedBinomialKernel K)
    (hn : n ≤ K) :
    condDistrib ϑ Y P n = betaMeasure ((α + n : ℕ) : ℝ) ((β + (K - n) : ℕ) : ℝ) := by
  have h := condDistrib_apply_eq_betaMeasure_of_le (Nat.cast_pos.mpr hα) (Nat.cast_pos.mpr hβ)
    hϑ hY hjoint hn
  push_cast at h ⊢
  exact h

/-- Laplace's rule of succession for the Beta–binomial channel, yielding posterior mean
`(α + n) / (α + β + K)`. -/
theorem betaBinomial_laplace_rule {α β K n : ℕ} (hα : 0 < α) (hβ : 0 < β) (hn : n ≤ K) :
    ∫ x, x ∂countableBayesPosteriorKernel (betaMeasure (α : ℝ) (β : ℝ))
        (clampedBinomialKernel K) (betaMeasure (α : ℝ) (β : ℝ)) n =
      ((α : ℝ) + (n : ℝ)) / ((α : ℝ) + (β : ℝ) + (K : ℝ)) := by
  rw [betaBinomial_conjugate_posterior hα hβ hn,
    betaMeasure_mean (by omega : 0 < α + n) (by omega : 0 < β + (K - n))]
  push_cast [Nat.cast_sub hn]
  ring

/-- Laplace's sunrise rule: starting from uniform prior `betaMeasure 1 1` and observing `K`
successes in `K` trials gives posterior mean `(K + 1) / (K + 2)`. -/
theorem laplace_sunrise_rule (K : ℕ) :
    ∫ x, x ∂countableBayesPosteriorKernel (betaMeasure (1 : ℝ) (1 : ℝ))
        (clampedBinomialKernel K) (betaMeasure (1 : ℝ) (1 : ℝ)) K =
      ((K : ℝ) + 1) / ((K : ℝ) + 2) := by
  have h := betaBinomial_laplace_rule (α := 1) (β := 1) (K := K) (n := K)
    one_pos one_pos (le_refl K)
  push_cast at h
  rw [h]
  ring

/-! ### Lemma 5.2 (`DirichletLem`): Dirichlet–multinomial conjugation and Laplace rule -/

/-- Concentration rate vector `x ↦ (ψ.count x : ℝ)` extracted from a multiset `ψ`. -/
def multisetRates {X : Type*} [DecidableEq X] (ψ : Multiset X) (x : X) : ℝ :=
  (ψ.count x : ℝ)

/-- Definitional equation for `multisetRates`. -/
theorem multisetRates_def {X : Type*} [DecidableEq X] (ψ : Multiset X) (x : X) :
    multisetRates ψ x = (ψ.count x : ℝ) := by rfl

/-- Pointwise evaluation of `multisetRates`. -/
@[simp]
theorem multisetRates_apply {X : Type*} [DecidableEq X] (ψ : Multiset X) (x : X) :
    multisetRates ψ x = (ψ.count x : ℝ) := by rfl

/-- Full-support multisets induce strictly positive Dirichlet concentration rates. -/
lemma multisetRates_pos {X : Type*} [DecidableEq X] {ψ : Multiset X}
    (hψ : ∀ x : X, 0 < ψ.count x) (x : X) :
    0 < multisetRates ψ x :=
  Nat.cast_pos.mpr (hψ x)

/-- Total concentration mass `∑ x, multisetRates ψ x` equals `(ψ.card : ℝ)`. -/
lemma sum_multisetRates {X : Type*} [Fintype X] [DecidableEq X] (ψ : Multiset X) :
    ∑ x : X, multisetRates ψ x = (ψ.card : ℝ) := by
  simp_rw [multisetRates_apply]
  exact_mod_cast (card_eq_sum_count ψ).symm

/-- Additivity of `multisetRates` under multiset addition. -/
lemma multisetRates_add {X : Type*} [DecidableEq X] (ψ φ : Multiset X) (x : X) :
    multisetRates (ψ + φ) x = multisetRates ψ x + (φ.count x : ℝ) := by
  simp [multisetRates_apply]

/-- A full-support multiset on a nonempty type is nonzero. -/
lemma ne_zero_of_forall_count_pos {X : Type*} [DecidableEq X] [Nonempty X] {ψ : Multiset X}
    (hψ : ∀ x : X, 0 < ψ.count x) : ψ ≠ 0 := by
  intro h0
  have hc := hψ (Classical.arbitrary X)
  simp [h0] at hc

/-- Expectation of coordinate `x` under `dirichletMeasure (multisetRates ψ)` equals
`(flrn ψ _ x).toReal`. -/
theorem dirichletMeasure_mean {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {ψ : Multiset X} (hψ : ∀ x : X, 0 < ψ.count x) (x : X) :
    ∫ γ, γ x ∂TauCeti.Probability.dirichletMeasure (multisetRates ψ) =
      (flrn ψ (ne_zero_of_forall_count_pos hψ) x).toReal := by
  rw [TauCeti.Probability.integral_eval_dirichletMeasure (multisetRates_pos hψ) x,
    multisetRates_apply, sum_multisetRates, toReal_flrn_apply]

/-- Vector-valued expectation of `dirichletMeasure (multisetRates ψ)` in `EuclideanSpace ℝ X`. -/
theorem dirichletMeasure_id_mean {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {ψ : Multiset X} (hψ : ∀ x : X, 0 < ψ.count x) :
    ∫ γ, γ ∂TauCeti.Probability.dirichletMeasure (multisetRates ψ) =
      (EuclideanSpace.equiv X ℝ).symm
        (fun x ↦ (flrn ψ (ne_zero_of_forall_count_pos hψ) x).toReal) := by
  rw [TauCeti.Probability.integral_id_dirichletMeasure (multisetRates_pos hψ)]
  congr 1
  funext x
  rw [multisetRates_apply, sum_multisetRates, toReal_flrn_apply]

/-- Multinomial likelihood kernel `EuclideanSpace ℝ X ⇝ (X → ℕ)` extending coordinates off the
standard simplex via `StdSimplex.extendWeights`. -/
noncomputable def multinomialCountKernel (X : Type*) [Fintype X] [Nonempty X] (K : ℕ) :
    Kernel (EuclideanSpace ℝ X) (X → ℕ) where
  toFun γ := TauCeti.Probability.multinomialMeasure K
    ((StdSimplex.single (Classical.arbitrary X) : StdSimplex ℝ≥0 X).extendWeights
      (fun i ↦ (γ i).toNNReal))
  measurable' := TauCeti.Probability.measurable_multinomialMeasure.comp
    (measurable_const.prodMk ((StdSimplex.measurable_extendWeights _).comp (by fun_prop)))

/-- Definitional equation for `multinomialCountKernel`. -/
theorem multinomialCountKernel_def (X : Type*) [Fintype X] [Nonempty X] (K : ℕ) :
    multinomialCountKernel X K =
      ⟨fun γ ↦ TauCeti.Probability.multinomialMeasure K
        ((StdSimplex.single (Classical.arbitrary X) : StdSimplex ℝ≥0 X).extendWeights
          (fun i ↦ (γ i).toNNReal)),
        TauCeti.Probability.measurable_multinomialMeasure.comp
          (measurable_const.prodMk ((StdSimplex.measurable_extendWeights _).comp
            (by fun_prop)))⟩ := by
  rfl

/-- Pointwise evaluation of `multinomialCountKernel`. -/
@[simp]
theorem multinomialCountKernel_apply (X : Type*) [Fintype X] [Nonempty X] (K : ℕ)
    (γ : EuclideanSpace ℝ X) :
    multinomialCountKernel X K γ =
      TauCeti.Probability.multinomialMeasure K
        ((StdSimplex.single (Classical.arbitrary X) : StdSimplex ℝ≥0 X).extendWeights
          (fun i ↦ (γ i).toNNReal)) := by
  rfl

/-- `multinomialCountKernel X K` is a Markov kernel. -/
scoped instance instIsMarkovKernelMultinomialCountKernel (X : Type*) [Fintype X] [Nonempty X]
    (K : ℕ) : IsMarkovKernel (multinomialCountKernel X K) where
  isProbabilityMeasure γ := by
    rw [multinomialCountKernel_apply]
    exact TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K _

/-- Measure bridge: on the Euclidean embedding of a discrete distribution `ω : PMF X`,
`multinomialCountKernel X K` recovers the count-vector pushforward of `multinomialPMF K ω`. -/
theorem multinomialCountKernel_pmf_eq {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (K : ℕ) (ω : PMF X) :
    multinomialCountKernel X K ((EuclideanSpace.equiv X ℝ).symm fun x ↦ (ω x).toReal) =
      ((multinomialPMF K ω).map (multisetEquivFun X)).toMeasure := by
  have hw : (fun i ↦ (((EuclideanSpace.equiv X ℝ).symm fun x ↦ (ω x).toReal) i).toNNReal) =
      (pmfToStdSimplex ω).weights := by
    funext i
    apply NNReal.eq
    rw [pmfToStdSimplex_def]
    change (((ω i).toReal).toNNReal : ℝ) = ((ω i).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    rfl
  rw [multinomialCountKernel_apply, hw, StdSimplex.extendWeights_weights,
    toMeasure_map_multisetEquivFun_multinomialPMF]

/-- Mixing `multinomialCountKernel X K` against `dirichletMeasure a` yields
`dirichletMultinomialMeasure K a`. -/
theorem bind_dirichletMeasure_multinomialCountKernel (X : Type*) [Fintype X] [Nonempty X]
    (K : ℕ) (a : X → ℝ) :
    (TauCeti.Probability.dirichletMeasure a).bind (multinomialCountKernel X K) =
      TauCeti.Probability.dirichletMultinomialMeasure K a := by
  let p : EuclideanSpace ℝ X → StdSimplex ℝ≥0 X := fun γ ↦
    (StdSimplex.single (Classical.arbitrary X) : StdSimplex ℝ≥0 X).extendWeights
      (fun i ↦ (γ i).toNNReal)
  have hp := TauCeti.Probability.ae_extendWeights_dirichletMeasure (a := a)
    (StdSimplex.single (Classical.arbitrary X))
  exact (TauCeti.Probability.dirichletMultinomialMeasure_eq_bind K p hp).symm

/-- Dirichlet–multinomial conjugate posterior kernel `(X → ℕ) ⇝ EuclideanSpace ℝ X`: maps
count vectors `k` with `∑ x, k x = K` to `dirichletMeasure (fun x ↦ a x + (k x : ℝ))` and falls
back to `dirichletMeasure a` otherwise. -/
noncomputable def dirichletPosteriorKernel {X : Type*} [Fintype X] (K : ℕ) (a : X → ℝ) :
    Kernel (X → ℕ) (EuclideanSpace ℝ X) where
  toFun k :=
    if ∑ x, k x = K then TauCeti.Probability.dirichletMeasure (fun x ↦ a x + (k x : ℝ))
    else TauCeti.Probability.dirichletMeasure a
  measurable' := Measurable.of_discrete

/-- Definitional equation for `dirichletPosteriorKernel`. -/
theorem dirichletPosteriorKernel_def {X : Type*} [Fintype X] (K : ℕ) (a : X → ℝ) :
    dirichletPosteriorKernel K a =
      ⟨fun k ↦ if ∑ x, k x = K then
          TauCeti.Probability.dirichletMeasure (fun x ↦ a x + (k x : ℝ))
        else TauCeti.Probability.dirichletMeasure a, Measurable.of_discrete⟩ := by
  rfl

/-- Pointwise evaluation of `dirichletPosteriorKernel`. -/
@[simp]
theorem dirichletPosteriorKernel_apply {X : Type*} [Fintype X] (K : ℕ) (a : X → ℝ)
    (k : X → ℕ) :
    dirichletPosteriorKernel K a k =
      if ∑ x, k x = K then TauCeti.Probability.dirichletMeasure (fun x ↦ a x + (k x : ℝ))
      else TauCeti.Probability.dirichletMeasure a := by
  rfl

/-- Evaluation of `dirichletPosteriorKernel` at a count vector summing to `K`. -/
lemma dirichletPosteriorKernel_apply_of_sum_eq {X : Type*} [Fintype X] {K : ℕ} (a : X → ℝ)
    {k : X → ℕ} (hk : ∑ x, k x = K) :
    dirichletPosteriorKernel K a k =
      TauCeti.Probability.dirichletMeasure (fun x ↦ a x + (k x : ℝ)) := by
  rw [dirichletPosteriorKernel_apply]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hk h)

/-- Evaluation of `dirichletPosteriorKernel` off the `K`-antidiagonal. -/
lemma dirichletPosteriorKernel_apply_of_sum_ne {X : Type*} [Fintype X] {K : ℕ} (a : X → ℝ)
    {k : X → ℕ} (hk : ∑ x, k x ≠ K) :
    dirichletPosteriorKernel K a k = TauCeti.Probability.dirichletMeasure a := by
  rw [dirichletPosteriorKernel_apply]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hk)

/-- For strictly positive prior concentrations, `dirichletPosteriorKernel K a` is Markov. -/
theorem isMarkovKernel_dirichletPosteriorKernel {X : Type*} [Fintype X] [Nonempty X] (K : ℕ)
    {a : X → ℝ} (ha : ∀ x, 0 < a x) :
    IsMarkovKernel (dirichletPosteriorKernel K a) where
  isProbabilityMeasure k := by
    rw [dirichletPosteriorKernel_apply]
    split_ifs
    · exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
        (fun x ↦ add_pos_of_pos_of_nonneg (ha x) (Nat.cast_nonneg _))
    · exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha

private lemma multinomialCountKernel_ae_eq_ofReal {X : Type*} [Fintype X] [Nonempty X]
    {K : ℕ} {a : X → ℝ} {k : X → ℕ} (hk : ∑ x, k x = K) :
    (fun γ ↦ multinomialCountKernel X K γ {k}) =ᵐ[TauCeti.Probability.dirichletMeasure a]
      fun γ ↦ ENNReal.ofReal ((Nat.multinomial Finset.univ k : ℝ) * ∏ x, γ x ^ k x) := by
  filter_upwards [TauCeti.Probability.ae_extendWeights_dirichletMeasure (a := a)
      (StdSimplex.single (Classical.arbitrary X)),
    TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with γ hγ hpos
  rw [multinomialCountKernel_apply, TauCeti.Probability.multinomialMeasure_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hk h), TauCeti.Probability.multinomialWeight_def,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ pow_nonneg (hpos x).le _)]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hw : (((StdSimplex.single (Classical.arbitrary X) : StdSimplex ℝ≥0 X).extendWeights
      (fun i ↦ (γ i).toNNReal)).weights x : ℝ≥0∞) = ENNReal.ofReal (γ x) := by
    rw [← hγ x, ENNReal.ofReal_coe_nnreal]
  rw [hw, ← ENNReal.ofReal_pow (hpos x).le]

private lemma dirichletChartPDFReal_mul_multinomial_eq {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {K : ℕ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {k : X → ℕ} (hk : ∑ x, k x = K)
    (i₀ : X) (y : {i // i ≠ i₀} → ℝ) :
    TauCeti.Probability.dirichletChartPDF a i₀ y *
        ENNReal.ofReal ((Nat.multinomial Finset.univ k : ℝ) *
          ∏ x, TauCeti.Probability.dirichletChart i₀ y x ^ k x) =
      TauCeti.Probability.dirichletMultinomialMeasure K a {k} *
        TauCeti.Probability.dirichletChartPDF (fun x ↦ a x + (k x : ℝ)) i₀ y := by
  let a' : X → ℝ := fun x ↦ a x + (k x : ℝ)
  have ha' : ∀ x, 0 < a' x := fun x ↦ add_pos_of_pos_of_nonneg (ha x) (Nat.cast_nonneg _)
  by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
  · have hchart_pos : ∀ x, 0 < TauCeti.Probability.dirichletChart i₀ y x :=
      fun x ↦ TauCeti.Probability.dirichletChart_pos hy x
    have hdm : TauCeti.Probability.dirichletMultinomialMeasure K a {k} =
        ENNReal.ofReal ((TauCeti.Probability.dirichletMultinomialMeasure K a).real {k}) := by
      let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
      rw [← ofReal_measureReal]
    rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal,
      TauCeti.Probability.dirichletChartPDF_eq_ofReal, hdm,
      ← ENNReal.ofReal_mul (TauCeti.Probability.dirichletChartPDFReal_nonneg ha i₀ y),
      ← ENNReal.ofReal_mul measureReal_nonneg]
    congr 1
    have hdensity (b : X → ℝ) :
        TauCeti.Probability.dirichletChartPDFReal b i₀ y =
          (Real.Gamma (∑ i, b i) / ∏ i, Real.Gamma (b i)) *
            ∏ i, TauCeti.Probability.dirichletChart i₀ y i ^ (b i - 1) := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem b hy,
        Fintype.prod_eq_mul_prod_subtype_ne
          (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i ^ (b i - 1)) i₀]
      simp only [TauCeti.Probability.dirichletChart_apply_self,
        TauCeti.Probability.dirichletChart_apply_coe]
      ring
    have hpow : (∏ i, TauCeti.Probability.dirichletChart i₀ y i ^ (a i - 1)) *
        (∏ i, TauCeti.Probability.dirichletChart i₀ y i ^ k i) =
        ∏ i, TauCeti.Probability.dirichletChart i₀ y i ^ (a' i - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_add (hchart_pos i)]
      congr 1; dsimp [a']; ring
    have hmult : (Nat.multinomial Finset.univ k : ℝ) =
        (K.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ) := by
      have hprod_ne : (∏ i, ((k i).factorial : ℝ)) ≠ 0 := by positivity
      apply (eq_div_iff hprod_ne).2
      rw [mul_comm, ← hk]
      exact_mod_cast Nat.multinomial_spec Finset.univ k
    have hsum_a' : ∑ i, a' i = (∑ i, a i) + (K : ℝ) := by
      simp only [a', Finset.sum_add_distrib, ← Nat.cast_sum, hk]
    have hΓa : (∏ i, Real.Gamma (a i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
    have hΓa' : (∏ i, Real.Gamma (a i + (k i : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha' i)).ne'
    have hΓsum : Real.Gamma ((∑ i, a i) + (K : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg
        (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty) (Nat.cast_nonneg _))).ne'
    rw [hdensity a, hdensity a',
      TauCeti.Probability.dirichletMultinomialMeasure_real_singleton ha,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ← hmult, hsum_a',
      show (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
          (∏ i, TauCeti.Probability.dirichletChart i₀ y i ^ (a i - 1)) *
          ((Nat.multinomial Finset.univ k : ℝ) *
            ∏ x, TauCeti.Probability.dirichletChart i₀ y x ^ k x) =
          (Nat.multinomial Finset.univ k : ℝ) * (Real.Gamma (∑ i, a i) / ∏ i, Real.Gamma (a i)) *
            ((∏ i, TauCeti.Probability.dirichletChart i₀ y i ^ (a i - 1)) *
              ∏ x, TauCeti.Probability.dirichletChart i₀ y x ^ k x) by ring,
      hpow, Finset.prod_div_distrib]
    dsimp [a']
    field_simp
  · simp [TauCeti.Probability.dirichletChartPDF_of_notMem _ hy]

/-- Dirichlet–multinomial joint Bayes reversal: `(dirichletMeasure a ⊗ₘ multinomialCountKernel X
K).map Prod.swap = dirichletMultinomialMeasure K a ⊗ₘ dirichletPosteriorKernel K a`. -/
theorem map_swap_compProd_dirichletMeasure_multinomialCountKernel {X : Type*} [Fintype X]
    [Nonempty X] (K : ℕ) {a : X → ℝ} (ha : ∀ x, 0 < a x) :
    (TauCeti.Probability.dirichletMeasure a ⊗ₘ multinomialCountKernel X K).map Prod.swap =
      TauCeti.Probability.dirichletMultinomialMeasure K a ⊗ₘ dirichletPosteriorKernel K a := by
  classical
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
  let _ := isMarkovKernel_dirichletPosteriorKernel K ha
  rw [map_swap_compProd_eq_compProd_iff]
  intro k A hA
  by_cases hk : ∑ x, k x = K
  · let a' : X → ℝ := fun x ↦ a x + (k x : ℝ)
    have ha' : ∀ x, 0 < a' x := fun x ↦ add_pos_of_pos_of_nonneg (ha x) (Nat.cast_nonneg _)
    let i₀ : X := Classical.arbitrary X
    let B : Set ({i // i ≠ i₀} → ℝ) := TauCeti.Probability.dirichletChart i₀ ⁻¹' A
    have hB : MeasurableSet B := TauCeti.Probability.measurable_dirichletChart hA
    have hlik_meas : Measurable (fun γ : EuclideanSpace ℝ X ↦
        ENNReal.ofReal ((Nat.multinomial Finset.univ k : ℝ) * ∏ x, γ x ^ k x)) := by fun_prop
    have hae_restr : (fun γ ↦ multinomialCountKernel X K γ {k}) =ᵐ[
        (TauCeti.Probability.dirichletMeasure a).restrict A]
        fun γ ↦ ENNReal.ofReal ((Nat.multinomial Finset.univ k : ℝ) * ∏ x, γ x ^ k x) :=
      ae_restrict_of_ae (multinomialCountKernel_ae_eq_ofReal hk)
    rw [dirichletPosteriorKernel_apply_of_sum_eq a hk, lintegral_congr_ae hae_restr,
      TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀,
      TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha' i₀,
      Measure.restrict_map TauCeti.Probability.measurable_dirichletChart hA,
      lintegral_map hlik_meas TauCeti.Probability.measurable_dirichletChart,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (TauCeti.Probability.measurable_dirichletChartPDF a i₀) (by fun_prop) hB,
      Measure.map_apply TauCeti.Probability.measurable_dirichletChart hA,
      withDensity_apply _ hB, ← lintegral_const_mul _
        (TauCeti.Probability.measurable_dirichletChartPDF a' i₀)]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    exact dirichletChartPDFReal_mul_multinomial_eq ha hk i₀ y
  · have hzero : TauCeti.Probability.dirichletMultinomialMeasure K a {k} = 0 := by
      by_contra hne
      exact hk ((TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K k).mp
        hne)
    rw [hzero, zero_mul]
    refine nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral A _).trans_eq ?_)
    rw [← Measure.bind_apply (measurableSet_singleton k)
        (multinomialCountKernel X K).aemeasurable,
      bind_dirichletMeasure_multinomialCountKernel X K a, hzero]

/-- Likelihood weighting of `dirichletMeasure a` by the multinomial singleton mass at `k` with
`∑ x, k x = K` yields `dirichletMeasure (fun x ↦ a x + (k x : ℝ))`. -/
theorem weighted_dirichletMeasure_multinomialCountKernel {X : Type*} [Fintype X] [Nonempty X]
    {K : ℕ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {k : X → ℕ} (hk : ∑ x, k x = K) :
    (TauCeti.Probability.dirichletMeasure a).weighted
        (fun γ ↦ ((multinomialCountKernel X K γ).real {k}).toNNReal) =
      TauCeti.Probability.dirichletMeasure (fun x ↦ a x + (k x : ℝ)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
  let _ := isMarkovKernel_dirichletPosteriorKernel K ha
  rw [← dirichletPosteriorKernel_apply_of_sum_eq a hk]
  exact weighted_eq_of_map_swap_compProd_eq
    (map_swap_compProd_dirichletMeasure_multinomialCountKernel K ha)
    (bind_dirichletMeasure_multinomialCountKernel X K a)
    ((TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K k).mpr hk)

/-- For positive `a`, `countableBayesPosteriorKernel (dirichletMeasure a) (multinomialCountKernel
X K) (dirichletMeasure a)` equals `dirichletPosteriorKernel K a`. -/
theorem countableBayesPosteriorKernel_dirichlet_multinomial {X : Type*} [Fintype X] [Nonempty X]
    (K : ℕ) {a : X → ℝ} (ha : ∀ x, 0 < a x) :
    countableBayesPosteriorKernel (TauCeti.Probability.dirichletMeasure a)
        (multinomialCountKernel X K) (TauCeti.Probability.dirichletMeasure a) =
      dirichletPosteriorKernel K a := by
  ext k A
  by_cases hk : ∑ x, k x = K
  · have hne : ((TauCeti.Probability.dirichletMeasure a).bind
        (multinomialCountKernel X K)) {k} ≠ 0 := by
      rw [bind_dirichletMeasure_multinomialCountKernel]
      exact (TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K k).mpr hk
    rw [countableBayesPosteriorKernel_apply_of_ne_zero _ hne,
      weighted_dirichletMeasure_multinomialCountKernel ha hk,
      dirichletPosteriorKernel_apply_of_sum_eq a hk]
  · have hzero : ((TauCeti.Probability.dirichletMeasure a).bind
        (multinomialCountKernel X K)) {k} = 0 := by
      rw [bind_dirichletMeasure_multinomialCountKernel]
      by_contra hne
      exact hk ((TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K k).mp
        hne)
    rw [countableBayesPosteriorKernel_apply_of_eq_zero _ hzero,
      dirichletPosteriorKernel_apply_of_sum_ne a hk]

/-- Dirichlet–multinomial conjugate posterior for prior `dirichletMeasure (multisetRates ψ)`
and multiset observation `φ ∈ multisetCardFinset X K`. -/
theorem countableBayesPosteriorKernel_dirichlet_multinomial_multiset {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X] {K : ℕ} {ψ φ : Multiset X} (hψ : ∀ x : X, 0 < ψ.count x)
    (hφ : φ ∈ multisetCardFinset X K) :
    countableBayesPosteriorKernel (TauCeti.Probability.dirichletMeasure (multisetRates ψ))
        (multinomialCountKernel X K) (TauCeti.Probability.dirichletMeasure (multisetRates ψ))
        (multisetEquivFun X φ) =
      TauCeti.Probability.dirichletMeasure (multisetRates (ψ + φ)) := by
  have hsum : ∑ x : X, multisetEquivFun X φ x = K := by
    simp only [multisetEquivFun_apply]
    exact (card_eq_sum_count φ).symm.trans (mem_multisetCardFinset.mp hφ)
  rw [countableBayesPosteriorKernel_dirichlet_multinomial K (multisetRates_pos hψ), Kernel.coe_mk]
  change dirichletPosteriorKernel K (multisetRates ψ) (multisetEquivFun X φ) = _
  rw [dirichletPosteriorKernel_apply_of_sum_eq _ hsum]
  congr 1; funext x; rw [multisetEquivFun_apply, multisetRates_add]

/-- Dirichlet–multinomial conjugate posterior via Mathlib's canonical `posterior` (`†`) kernel. -/
theorem posterior_dirichletMeasure_multinomialCountKernel_multiset {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X] {K : ℕ} {ψ φ : Multiset X} (hψ : ∀ x : X, 0 < ψ.count x)
    (hφ : φ ∈ multisetCardFinset X K) :
    let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (multisetRates_pos hψ)
    ((multinomialCountKernel X K)†(TauCeti.Probability.dirichletMeasure (multisetRates ψ)))
        (multisetEquivFun X φ) =
      TauCeti.Probability.dirichletMeasure (multisetRates (ψ + φ)) := by
  dsimp only
  have ha := multisetRates_pos hψ
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
  let _ := isMarkovKernel_dirichletPosteriorKernel K ha
  have hsum : ∑ x : X, multisetEquivFun X φ x = K := by
    simp only [multisetEquivFun_apply]
    exact (card_eq_sum_count φ).symm.trans (mem_multisetCardFinset.mp hφ)
  have hpt := posterior_apply_eq_of_map_swap
    (map_swap_compProd_dirichletMeasure_multinomialCountKernel K ha)
    (bind_dirichletMeasure_multinomialCountKernel X K (multisetRates ψ))
    ((TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K _).mpr hsum)
  rw [hpt, dirichletPosteriorKernel_apply_of_sum_eq _ hsum]
  congr 1; funext x; rw [multisetEquivFun_apply, multisetRates_add]

/-- Laplace's rule of succession for Dirichlet–multinomial updating, giving coordinate posterior
mean `flrn (ψ + φ) _ x`. -/
theorem dirichlet_laplace_rule {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {K : ℕ}
    {ψ φ : Multiset X} (hψ : ∀ x : X, 0 < ψ.count x) (hφ : φ ∈ multisetCardFinset X K)
    (x : X) :
    ∫ γ, γ x ∂countableBayesPosteriorKernel
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (multinomialCountKernel X K)
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (multisetEquivFun X φ) =
      (flrn (ψ + φ) (ne_zero_of_forall_count_pos
        (fun y ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ y) _)) x).toReal := by
  rw [countableBayesPosteriorKernel_dirichlet_multinomial_multiset hψ hφ]
  exact dirichletMeasure_mean
    (fun y ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ y) _) x

/-- Vector-valued Laplace rule for Dirichlet–multinomial updating in `EuclideanSpace ℝ X`. -/
theorem dirichlet_laplace_rule_id {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {K : ℕ}
    {ψ φ : Multiset X} (hψ : ∀ x : X, 0 < ψ.count x) (hφ : φ ∈ multisetCardFinset X K) :
    ∫ γ, γ ∂countableBayesPosteriorKernel
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (multinomialCountKernel X K)
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (multisetEquivFun X φ) =
      (EuclideanSpace.equiv X ℝ).symm (fun x ↦ (flrn (ψ + φ) (ne_zero_of_forall_count_pos
        (fun y ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ y) _)) x).toReal) := by
  rw [countableBayesPosteriorKernel_dirichlet_multinomial_multiset hψ hφ]
  exact dirichletMeasure_id_mean
    (fun y ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ y) _)

/-! ### Proposition 5.3 (`BivBinDirichletProp`) and Discrepancy 3 -/

/-- Marginal heads map on two-coin count vectors `((Fin 2 × Fin 2) → ℕ) → ℕ × ℕ`. -/
def countMarginalHeads (k : (Fin 2 × Fin 2) → ℕ) : ℕ × ℕ :=
  (k (1, 0) + k (1, 1), k (0, 1) + k (1, 1))

/-- Definitional equation for `countMarginalHeads`. -/
theorem countMarginalHeads_def (k : (Fin 2 × Fin 2) → ℕ) :
    countMarginalHeads k = (k (1, 0) + k (1, 1), k (0, 1) + k (1, 1)) := by rfl

/-- Pointwise evaluation of `countMarginalHeads`. -/
@[simp]
theorem countMarginalHeads_apply (k : (Fin 2 × Fin 2) → ℕ) :
    countMarginalHeads k = (k (1, 0) + k (1, 1), k (0, 1) + k (1, 1)) := by rfl

/-- Compatibility between `countMarginalHeads`, `multisetEquivFun`, and `marginalHeads`. -/
lemma countMarginalHeads_multisetEquivFun (φ : Multiset (Fin 2 × Fin 2)) :
    countMarginalHeads (multisetEquivFun (Fin 2 × Fin 2) φ) = marginalHeads φ := by
  rw [countMarginalHeads_apply, marginalHeads_eq_counts]
  simp only [multisetEquivFun_apply]

/-- Bivariate binomial likelihood kernel `EuclideanSpace ℝ (Fin 2 × Fin 2) ⇝ ℕ × ℕ`, defined as
the pushforward of `multinomialCountKernel (Fin 2 × Fin 2) K` along `countMarginalHeads`. -/
noncomputable def bivBinomialCountKernel (K : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin 2 × Fin 2)) (ℕ × ℕ) :=
  (multinomialCountKernel (Fin 2 × Fin 2) K).map countMarginalHeads

/-- Definitional equation for `bivBinomialCountKernel`. -/
theorem bivBinomialCountKernel_def (K : ℕ) :
    bivBinomialCountKernel K =
      (multinomialCountKernel (Fin 2 × Fin 2) K).map countMarginalHeads := by rfl

/-- Pointwise evaluation of `bivBinomialCountKernel`. -/
@[simp]
theorem bivBinomialCountKernel_apply (K : ℕ) (γ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    bivBinomialCountKernel K γ = (multinomialCountKernel (Fin 2 × Fin 2) K γ).map
      countMarginalHeads :=
  Kernel.map_apply _ (measurable_of_countable countMarginalHeads) γ

/-- `bivBinomialCountKernel K` is a Markov kernel. -/
scoped instance instIsMarkovKernelBivBinomialCountKernel (K : ℕ) :
    IsMarkovKernel (bivBinomialCountKernel K) :=
  Kernel.IsMarkovKernel.map _ (measurable_of_countable countMarginalHeads)

/-- Measure bridge: on the Euclidean embedding of `γ : PMF (Fin 2 × Fin 2)`,
`bivBinomialCountKernel K` recovers `(bivBinomialNatPMF K γ).toMeasure`. -/
theorem bivBinomialCountKernel_pmf_eq (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    bivBinomialCountKernel K
        ((EuclideanSpace.equiv (Fin 2 × Fin 2) ℝ).symm fun x ↦ (γ x).toReal) =
      (bivBinomialNatPMF K γ).toMeasure := by
  rw [bivBinomialCountKernel_apply, multinomialCountKernel_pmf_eq,
    PMF.toMeasure_map _ _ (measurable_of_countable countMarginalHeads), PMF.map_comp]
  have hcomp : countMarginalHeads ∘ multisetEquivFun (Fin 2 × Fin 2) = marginalHeads := by
    funext φ; exact countMarginalHeads_multisetEquivFun φ
  rw [hcomp, bivBinomialNatPMF_def]

/-- Fiber of `K`-element multisets on `Fin 2 × Fin 2` with marginal heads `(n₁, n₂)`. -/
noncomputable def bivBinomialFiber (K n₁ n₂ : ℕ) : Finset (Multiset (Fin 2 × Fin 2)) :=
  (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂))

/-- Definitional equation for `bivBinomialFiber`. -/
theorem bivBinomialFiber_def (K n₁ n₂ : ℕ) :
    bivBinomialFiber K n₁ n₂ =
      (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂)) := by
  rfl

/-- Membership characterization for `bivBinomialFiber`. -/
@[simp]
theorem mem_bivBinomialFiber {K n₁ n₂ : ℕ} {φ : Multiset (Fin 2 × Fin 2)} :
    φ ∈ bivBinomialFiber K n₁ n₂ ↔ φ.card = K ∧ marginalHeads φ = (n₁, n₂) := by
  rw [bivBinomialFiber_def, Finset.mem_filter, mem_multisetCardFinset]

/-- Whenever `n₁ ≤ K` and `n₂ ≤ K`, the fiber `bivBinomialFiber K n₁ n₂` is nonempty. -/
lemma nonempty_bivBinomialFiber_of_le {K n₁ n₂ : ℕ} (h1 : n₁ ≤ K) (h2 : n₂ ≤ K) :
    (bivBinomialFiber K n₁ n₂).Nonempty := by
  let k : (Fin 2 × Fin 2) → ℕ
    | (0, 0) => K - max n₁ n₂
    | (0, 1) => n₂ - min n₁ n₂
    | (1, 0) => n₁ - min n₁ n₂
    | (1, 1) => min n₁ n₂
  refine ⟨(multisetEquivFun (Fin 2 × Fin 2)).symm k, mem_bivBinomialFiber.mpr ⟨?_, ?_⟩⟩
  · rw [card_multisetEquivFun_symm]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, k, Fin.isValue]
    omega
  · rw [marginalHeads_eq_counts]
    simp only [count_multisetEquivFun_symm]
    dsimp [k]
    ext <;> dsimp <;> omega

private lemma measure_coe_finset_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ a ∈ s, μ {a} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, Finset.sum_insert ha,
      measure_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet s),
      ih]

private lemma fiber_singleton_sum_eq_map_apply (K n₁ n₂ : ℕ)
    (μ : Measure ((Fin 2 × Fin 2) → ℕ)) (hsupp : ∀ k, k ∉ Finset.piAntidiag Finset.univ K →
      μ {k} = 0) :
    (μ.map countMarginalHeads) {(n₁, n₂)} =
      ∑ φ ∈ bivBinomialFiber K n₁ n₂, μ {multisetEquivFun (Fin 2 × Fin 2) φ} := by
  classical
  let A : Finset ((Fin 2 × Fin 2) → ℕ) :=
    (Finset.piAntidiag Finset.univ K).filter (fun k ↦ countMarginalHeads k = (n₁, n₂))
  let E : Set ((Fin 2 × Fin 2) → ℕ) :=
    (countMarginalHeads ⁻¹' {(n₁, n₂)}) \ (A : Set ((Fin 2 × Fin 2) → ℕ))
  have hpre : countMarginalHeads ⁻¹' {(n₁, n₂)} = (A : Set ((Fin 2 × Fin 2) → ℕ)) ∪ E := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
      Finset.mem_coe, A, E, Finset.mem_filter, Finset.mem_piAntidiag]
    constructor
    · intro hk
      by_cases hsum : ∑ x, k x = K
      · exact Or.inl ⟨⟨hsum, fun x _ ↦ Finset.mem_univ x⟩, hk⟩
      · exact Or.inr ⟨hk, fun ⟨hs, _⟩ ↦ hsum hs.1⟩
    · rintro (⟨_, hk⟩ | ⟨hk, _⟩) <;> exact hk
  have hnull : μ E = 0 := by
    have hUnion : (⋃ k : E, ({k.1} : Set ((Fin 2 × Fin 2) → ℕ))) = E := by ext x; simp
    have hdisjE : Pairwise fun k₁ k₂ : E ↦
        Disjoint ({k₁.1} : Set ((Fin 2 × Fin 2) → ℕ)) {k₂.1} :=
      fun _ _ hne ↦ Set.disjoint_singleton.mpr (fun h ↦ hne (Subtype.ext h))
    rw [← hUnion, measure_iUnion hdisjE (fun _ ↦ measurableSet_singleton _)]
    refine tsum_eq_zero_iff.mpr fun ⟨k, hk⟩ ↦ hsupp k ?_
    simp only [E, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
      A, Finset.mem_filter, not_and] at hk
    intro hmem
    exact hk.2 hmem hk.1
  rw [Measure.map_apply (measurable_of_countable countMarginalHeads) (measurableSet_singleton _)]
  have hdisj : Disjoint (A : Set ((Fin 2 × Fin 2) → ℕ)) E := disjoint_sdiff_self_right
  have hmeasDiff : MeasurableSet E :=
    (measurable_of_countable countMarginalHeads (measurableSet_singleton _)).diff
      (Finset.measurableSet A)
  rw [hpre, measure_union hdisj hmeasDiff, hnull, add_zero, measure_coe_finset_eq_sum]
  have himg : A = (bivBinomialFiber K n₁ n₂).image (multisetEquivFun (Fin 2 × Fin 2)) := by
    ext k
    simp only [A, Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_image,
      mem_bivBinomialFiber]
    constructor
    · rintro ⟨⟨hsum, _⟩, hheads⟩
      refine ⟨(multisetEquivFun (Fin 2 × Fin 2)).symm k, ⟨?_, ?_⟩, AddEquiv.apply_symm_apply _ _⟩
      · rw [card_multisetEquivFun_symm, hsum]
      · rw [← countMarginalHeads_multisetEquivFun, AddEquiv.apply_symm_apply, hheads]
    · rintro ⟨φ, ⟨hcard, hheads⟩, rfl⟩
      refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · simpa only [multisetEquivFun_apply] using (card_eq_sum_count φ).symm.trans hcard
      · rw [countMarginalHeads_multisetEquivFun, hheads]
  rw [himg, Finset.sum_image]
  intro φ₁ _ φ₂ _ h
  exact (multisetEquivFun (Fin 2 × Fin 2)).injective h

private lemma multinomialCountKernel_notMem_piAntidiag (K : ℕ)
    (γ : EuclideanSpace ℝ (Fin 2 × Fin 2)) {k : (Fin 2 × Fin 2) → ℕ}
    (hk : k ∉ Finset.piAntidiag Finset.univ K) :
    multinomialCountKernel (Fin 2 × Fin 2) K γ {k} = 0 := by
  rw [multinomialCountKernel_apply, TauCeti.Probability.multinomialMeasure_singleton]
  have hsum : ∑ i, k i ≠ K :=
    fun h ↦ hk (Finset.mem_piAntidiag.mpr ⟨h, fun _ _ ↦ Finset.mem_univ _⟩)
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)

private lemma bivBinomialCountKernel_singleton_eq_sum (K n₁ n₂ : ℕ)
    (γ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    bivBinomialCountKernel K γ {(n₁, n₂)} =
      ∑ φ ∈ bivBinomialFiber K n₁ n₂,
        multinomialCountKernel (Fin 2 × Fin 2) K γ {multisetEquivFun (Fin 2 × Fin 2) φ} := by
  rw [bivBinomialCountKernel_apply]
  exact fiber_singleton_sum_eq_map_apply K n₁ n₂ _
    (fun k hk ↦ multinomialCountKernel_notMem_piAntidiag K γ hk)

/-- Predictive probability of observing `(n₁, n₂)` under `dirichletMeasure a` and
`bivBinomialCountKernel K` equals the fiber sum of `dirichletMultinomialMeasure K a` weights. -/
theorem bind_dirichletMeasure_bivBinomialCountKernel_singleton (K n₁ n₂ : ℕ)
    {a : (Fin 2 × Fin 2) → ℝ} (ha : ∀ x, 0 < a x) :
    ((TauCeti.Probability.dirichletMeasure a).bind (bivBinomialCountKernel K)) {(n₁, n₂)} =
      ∑ φ ∈ bivBinomialFiber K n₁ n₂,
        TauCeti.Probability.dirichletMultinomialMeasure K a
          {multisetEquivFun (Fin 2 × Fin 2) φ} := by
  rw [show (TauCeti.Probability.dirichletMeasure a).bind (bivBinomialCountKernel K) =
      (bivBinomialCountKernel K) ∘ₘ TauCeti.Probability.dirichletMeasure a from rfl,
    bivBinomialCountKernel_def,
    ← Measure.map_comp _ _ (measurable_of_countable countMarginalHeads),
    show (multinomialCountKernel (Fin 2 × Fin 2) K) ∘ₘ TauCeti.Probability.dirichletMeasure a =
      (TauCeti.Probability.dirichletMeasure a).bind
        (multinomialCountKernel (Fin 2 × Fin 2) K) from rfl,
    bind_dirichletMeasure_multinomialCountKernel]
  refine fiber_singleton_sum_eq_map_apply K n₁ n₂ _ fun k hk ↦ ?_
  rw [TauCeti.Probability.dirichletMultinomialMeasure_singleton ha]
  have hsum : ∑ i, k i ≠ K :=
    fun h ↦ hk (Finset.mem_piAntidiag.mpr ⟨h, fun _ _ ↦ Finset.mem_univ _⟩)
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)

/-- Whenever `n₁ ≤ K` and `n₂ ≤ K`, `(dirichletMeasure a).bind (bivBinomialCountKernel K)`
assigns strictly positive probability to `{(n₁, n₂)}`. -/
theorem bind_dirichletMeasure_bivBinomialCountKernel_ne_zero {K n₁ n₂ : ℕ}
    {a : (Fin 2 × Fin 2) → ℝ} (ha : ∀ x, 0 < a x) (h1 : n₁ ≤ K) (h2 : n₂ ≤ K) :
    ((TauCeti.Probability.dirichletMeasure a).bind (bivBinomialCountKernel K))
        {(n₁, n₂)} ≠ 0 := by
  rw [bind_dirichletMeasure_bivBinomialCountKernel_singleton K n₁ n₂ ha]
  obtain ⟨φ, hφ⟩ := nonempty_bivBinomialFiber_of_le h1 h2
  have hsum : ∑ x : Fin 2 × Fin 2, multisetEquivFun (Fin 2 × Fin 2) φ x = K := by
    simp only [multisetEquivFun_apply]
    exact (card_eq_sum_count φ).symm.trans (mem_bivBinomialFiber.mp hφ).1
  have hpos : TauCeti.Probability.dirichletMultinomialMeasure K a
      {multisetEquivFun (Fin 2 × Fin 2) φ} ≠ 0 :=
    (TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K _).mpr hsum
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos)
    (Finset.single_le_sum (f := fun φ ↦ TauCeti.Probability.dirichletMultinomialMeasure K a
      {multisetEquivFun (Fin 2 × Fin 2) φ}) (fun _ _ ↦ zero_le) hφ))

/-- Exact posterior measure: updating `dirichletMeasure a` via `bivBinomialCountKernel K` at
`(n₁, n₂)` produces the `dirichletMultinomialMeasure K a`-weighted convex mixture of conjugate
Dirichlet posteriors `dirichletMeasure (a + φ)`. -/
theorem bivBinDirichlet_posterior_eq_mixture {K n₁ n₂ : ℕ} {a : (Fin 2 × Fin 2) → ℝ}
    (ha : ∀ x, 0 < a x) (h1 : n₁ ≤ K) (h2 : n₂ ≤ K) :
    countableBayesPosteriorKernel (TauCeti.Probability.dirichletMeasure a)
        (bivBinomialCountKernel K) (TauCeti.Probability.dirichletMeasure a) (n₁, n₂) =
      ((∑ φ ∈ bivBinomialFiber K n₁ n₂,
          TauCeti.Probability.dirichletMultinomialMeasure K a
            {multisetEquivFun (Fin 2 × Fin 2) φ})⁻¹ •
        ∑ φ ∈ bivBinomialFiber K n₁ n₂,
          TauCeti.Probability.dirichletMultinomialMeasure K a
            {multisetEquivFun (Fin 2 × Fin 2) φ} •
            TauCeti.Probability.dirichletMeasure (fun x ↦ a x + (φ.count x : ℝ))) := by
  have hne := bind_dirichletMeasure_bivBinomialCountKernel_ne_zero ha h1 h2
  rw [countableBayesPosteriorKernel_apply_of_ne_zero _ hne]
  let π := TauCeti.Probability.dirichletMeasure a
  let κM := multinomialCountKernel (Fin 2 × Fin 2) K
  have htot : ∫⁻ γ, (((bivBinomialCountKernel K γ).real {(n₁, n₂)}).toNNReal : ℝ≥0∞) ∂π =
      ∑ φ ∈ bivBinomialFiber K n₁ n₂,
        TauCeti.Probability.dirichletMultinomialMeasure K a
          {multisetEquivFun (Fin 2 × Fin 2) φ} := by
    simp_rw [show ∀ γ, (((bivBinomialCountKernel K γ).real {(n₁, n₂)}).toNNReal : ℝ≥0∞) =
        bivBinomialCountKernel K γ {(n₁, n₂)} from fun _ ↦ ofReal_measureReal]
    rw [← Measure.bind_apply (measurableSet_singleton (n₁, n₂))
      (bivBinomialCountKernel K).aemeasurable]
    exact bind_dirichletMeasure_bivBinomialCountKernel_singleton K n₁ n₂ ha
  ext A hA
  rw [Measure.weighted_apply π _ hA, htot]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  congr 1
  simp_rw [show ∀ γ, (((bivBinomialCountKernel K γ).real {(n₁, n₂)}).toNNReal : ℝ≥0∞) =
      bivBinomialCountKernel K γ {(n₁, n₂)} from fun _ ↦ ofReal_measureReal]
  have hfun : (fun γ ↦ bivBinomialCountKernel K γ {(n₁, n₂)}) = fun γ ↦
      ∑ φ ∈ bivBinomialFiber K n₁ n₂, κM γ {multisetEquivFun (Fin 2 × Fin 2) φ} := by
    funext γ
    exact bivBinomialCountKernel_singleton_eq_sum K n₁ n₂ γ
  rw [hfun, lintegral_finsetSum' _ (fun φ _ ↦
    (κM.measurable_coe (measurableSet_singleton _)).aemeasurable)]
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
  let _ := isMarkovKernel_dirichletPosteriorKernel K ha
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  have hsum : ∑ x : Fin 2 × Fin 2, multisetEquivFun (Fin 2 × Fin 2) φ x = K := by
    simp only [multisetEquivFun_apply]
    exact (card_eq_sum_count φ).symm.trans (mem_bivBinomialFiber.mp hφ).1
  have hrev := (map_swap_compProd_eq_compProd_iff.mp
    (map_swap_compProd_dirichletMeasure_multinomialCountKernel K ha))
    (multisetEquivFun (Fin 2 × Fin 2) φ) hA
  rw [hrev, dirichletPosteriorKernel_apply_of_sum_eq a hsum]
  simp only [multisetEquivFun_apply]

/-- Bivariate binomial Dirichlet posterior mixture under Mathlib's canonical `posterior` (`†`)
kernel. -/
theorem bivBinDirichlet_posterior_dagger_eq_mixture {K n₁ n₂ : ℕ} {a : (Fin 2 × Fin 2) → ℝ}
    (ha : ∀ x, 0 < a x) (h1 : n₁ ≤ K) (h2 : n₂ ≤ K) :
    let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
    ((bivBinomialCountKernel K)†(TauCeti.Probability.dirichletMeasure a)) (n₁, n₂) =
      countableBayesPosteriorKernel (TauCeti.Probability.dirichletMeasure a)
        (bivBinomialCountKernel K) (TauCeti.Probability.dirichletMeasure a) (n₁, n₂) := by
  dsimp only
  let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  have hm : (bivBinomialCountKernel K) ∘ₘ TauCeti.Probability.dirichletMeasure a =
      (TauCeti.Probability.dirichletMeasure a).bind (bivBinomialCountKernel K) := rfl
  let _ : IsFiniteMeasure ((TauCeti.Probability.dirichletMeasure a).bind
      (bivBinomialCountKernel K)) := by rw [← hm]; infer_instance
  exact posterior_apply_eq_of_map_swap
    (map_swap_compProd_countableBayesPosteriorKernel (TauCeti.Probability.dirichletMeasure a))
    hm (bind_dirichletMeasure_bivBinomialCountKernel_ne_zero ha h1 h2)

/-- Exact Bayesian posterior expectation of coordinate `b` under Dirichlet prior
`dirichletMeasure (multisetRates ψ)` and bivariate binomial channel `bivBinomialCountKernel K`
at observation `(n₁, n₂)` (`n₁, n₂ ≤ K`), given by the Dirichlet–multinomial weighted `Flrn`
ratio. -/
theorem bivBinDirichletProp_posterior_mean {K n₁ n₂ : ℕ} {ψ : Multiset (Fin 2 × Fin 2)}
    (hψ : ∀ x, 0 < ψ.count x) (h1 : n₁ ≤ K) (h2 : n₂ ≤ K) (b : Fin 2 × Fin 2) :
    ∫ γ, γ b ∂countableBayesPosteriorKernel
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (bivBinomialCountKernel K)
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (n₁, n₂) =
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).count b : ℝ)) /
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).card : ℝ)) := by
  have ha := multisetRates_pos hψ
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
  let w : Multiset (Fin 2 × Fin 2) → ℝ≥0∞ := fun φ ↦
    TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)
      {multisetEquivFun (Fin 2 × Fin 2) φ}
  let Z : ℝ≥0∞ := ∑ φ ∈ bivBinomialFiber K n₁ n₂, w φ
  have hint_comp : ∀ φ ∈ bivBinomialFiber K n₁ n₂,
      Integrable (fun γ : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ γ b)
        (w φ • TauCeti.Probability.dirichletMeasure
          (fun x ↦ multisetRates ψ x + (φ.count x : ℝ))) := by
    intro φ _
    let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
      (fun x ↦ add_pos_of_pos_of_nonneg (ha x) (Nat.cast_nonneg (φ.count x)))
    exact ((TauCeti.Probability.memLp_eval_dirichletMeasure b 1).integrable le_rfl).smul_measure
      (measure_ne_top _ _)
  rw [bivBinDirichlet_posterior_eq_mixture ha h1 h2, integral_smul_measure,
    integral_finsetSum_measure hint_comp, ENNReal.toReal_inv]
  have hZ_toReal : Z.toReal = ∑ φ ∈ bivBinomialFiber K n₁ n₂, (w φ).toReal :=
    ENNReal.toReal_sum (fun φ _ ↦ measure_ne_top _ _)
  have hterm : ∀ φ ∈ bivBinomialFiber K n₁ n₂,
      ∫ γ : EuclideanSpace ℝ (Fin 2 × Fin 2), γ b ∂(w φ • TauCeti.Probability.dirichletMeasure
          (fun x ↦ multisetRates ψ x + (φ.count x : ℝ))) =
        (w φ).toReal * (((ψ + φ).count b : ℝ) / ((ψ + φ).card : ℝ)) := by
    intro φ _
    rw [integral_smul_measure, smul_eq_mul]
    congr 1
    have hrates : (fun x ↦ multisetRates ψ x + (φ.count x : ℝ)) = multisetRates (ψ + φ) :=
      funext fun x ↦ (multisetRates_add ψ φ x).symm
    have hpos : ∀ x, 0 < (ψ + φ).count x :=
      fun x ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ x) _
    rw [hrates, dirichletMeasure_mean hpos b, toReal_flrn_apply]
  have hcard_eq : ∀ φ ∈ bivBinomialFiber K n₁ n₂,
      ((ψ + φ).card : ℝ) = ((ψ.card + K : ℕ) : ℝ) :=
    fun φ hφ ↦ by rw [Multiset.card_add, (mem_bivBinomialFiber.mp hφ).1]
  have hden : ∑ φ ∈ bivBinomialFiber K n₁ n₂,
      (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
          {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).card : ℝ) =
      Z.toReal * ((ψ.card + K : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun φ hφ ↦ by rw [hcard_eq φ hφ]), ← Finset.sum_mul, hZ_toReal]
    simp_rw [w, measureReal_def]
  have hnum : ∑ φ ∈ bivBinomialFiber K n₁ n₂,
      (w φ).toReal * (((ψ + φ).count b : ℝ) / ((ψ + φ).card : ℝ)) =
      (∑ φ ∈ bivBinomialFiber K n₁ n₂, (w φ).toReal * ((ψ + φ).count b : ℝ)) /
        ((ψ.card + K : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [hcard_eq φ hφ, mul_div_assoc']
  rw [Finset.sum_congr rfl hterm]
  change Z.toReal⁻¹ • _ = _
  rw [smul_eq_mul, hnum, hden, inv_mul_eq_div, div_div, mul_comm ((ψ.card + K : ℕ) : ℝ) Z.toReal]
  dsimp only [w]
  simp_rw [← measureReal_def]

/-- Weighted convex-combination form of the bivariate binomial Dirichlet posterior mean in
terms of `flrn (ψ + φ)`. -/
theorem bivBinDirichletProp_posterior_mean_eq_flrn_avg {K n₁ n₂ : ℕ}
    {ψ : Multiset (Fin 2 × Fin 2)} (hψ : ∀ x, 0 < ψ.count x) (h1 : n₁ ≤ K) (h2 : n₂ ≤ K)
    (b : Fin 2 × Fin 2) :
    ∫ γ, γ b ∂countableBayesPosteriorKernel
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (bivBinomialCountKernel K)
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (n₁, n₂) =
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} *
          (flrn (ψ + φ) (ne_zero_of_forall_count_pos
            (fun y ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ y) _))
            b).toReal) /
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ}) := by
  have ha := multisetRates_pos hψ
  let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure ha K
  rw [bivBinDirichletProp_posterior_mean hψ h1 h2 b]
  have hcard_eq : ∀ φ ∈ bivBinomialFiber K n₁ n₂,
      ((ψ + φ).card : ℝ) = ((ψ.card + K : ℕ) : ℝ) :=
    fun φ hφ ↦ by rw [Multiset.card_add, (mem_bivBinomialFiber.mp hφ).1]
  have hM_ne : ((ψ.card + K : ℕ) : ℝ) ≠ 0 := by
    have hψ_pos : 0 < ψ.card := Multiset.card_pos.mpr (ne_zero_of_forall_count_pos hψ)
    exact_mod_cast (Nat.add_pos_left hψ_pos K).ne'
  have hnum :
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).count b : ℝ)) =
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} *
          (flrn (ψ + φ) (ne_zero_of_forall_count_pos
            (fun y ↦ by rw [Multiset.count_add]; exact Nat.add_pos_left (hψ y) _))
            b).toReal) * ((ψ.card + K : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    rw [toReal_flrn_apply, hcard_eq φ hφ, mul_assoc, div_mul_cancel₀ _ hM_ne]
  have hden :
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).card : ℝ)) =
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ}) * ((ψ.card + K : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun φ hφ ↦ by rw [hcard_eq φ hφ]
  rw [hnum, hden, mul_div_mul_right _ _ hM_ne]

private lemma gamma_nat_eval (n : ℕ) : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial n

/-- Counterexample to the source's literal unweighted fiber-sum formula: at `K = 2`, `n₁ = 1`,
`n₂ = 1`, `ψ = |0,0⟩ + |0,1⟩ + |1,0⟩ + 2|1,1⟩`, and `b = (1, 1)`, the true Bayesian posterior
mean is `8 / 21`, whereas `flrn (∑ φ ∈ fiber, (ψ + φ)) (1, 1)` yields `5 / 14`, and
`8 / 21 ≠ 5 / 14`. -/
theorem bivBinDirichletProp_unweighted_counterexample :
    let ψ : Multiset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0), (1, 1), (1, 1)}
    (∀ x, 0 < ψ.count x) ∧
    ∃ (hsum_ne : (∑ φ ∈ bivBinomialFiber 2 1 1, (ψ + φ)) ≠ 0),
      ∫ γ, γ (1, 1) ∂countableBayesPosteriorKernel
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (bivBinomialCountKernel 2)
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (1, 1) = (8 : ℝ) / 21 ∧
      (flrn (∑ φ ∈ bivBinomialFiber 2 1 1, (ψ + φ)) hsum_ne (1, 1)).toReal = (5 : ℝ) / 14 ∧
      ∫ γ, γ (1, 1) ∂countableBayesPosteriorKernel
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (bivBinomialCountKernel 2)
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (1, 1) ≠
        (flrn (∑ φ ∈ bivBinomialFiber 2 1 1, (ψ + φ)) hsum_ne (1, 1)).toReal := by
  intro ψ
  have hψ : ∀ x : Fin 2 × Fin 2, 0 < ψ.count x := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  let φ₁ : Multiset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  let φ₂ : Multiset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
  have hφ_ne : φ₁ ≠ φ₂ := fun h ↦ by
    have hc := congrArg (fun m : Multiset (Fin 2 × Fin 2) ↦ m.count (1, 1)) h
    simp [φ₁, φ₂] at hc
  have hfiber : bivBinomialFiber 2 1 1 = {φ₁, φ₂} := by
    ext φ
    simp only [mem_bivBinomialFiber, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, hheads⟩
      rw [marginalHeads_eq_counts] at hheads
      have hs := card_eq_sum_count φ
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hs
      have h1 : φ.count (1, 0) + φ.count (1, 1) = 1 := congrArg Prod.fst hheads
      have h2 : φ.count (0, 1) + φ.count (1, 1) = 1 := congrArg Prod.snd hheads
      have hc1 : φ₁.count (0, 0) = 1 ∧ φ₁.count (0, 1) = 0 ∧
          φ₁.count (1, 0) = 0 ∧ φ₁.count (1, 1) = 1 := by decide
      have hc2 : φ₂.count (0, 0) = 0 ∧ φ₂.count (0, 1) = 1 ∧
          φ₂.count (1, 0) = 1 ∧ φ₂.count (1, 1) = 0 := by decide
      have eq_of_counts : ∀ {m : Multiset (Fin 2 × Fin 2)},
          φ.count (0, 0) = m.count (0, 0) → φ.count (0, 1) = m.count (0, 1) →
          φ.count (1, 0) = m.count (1, 0) → φ.count (1, 1) = m.count (1, 1) → φ = m := by
        intro m h00 h01 h10 h11
        apply (multisetEquivFun (Fin 2 × Fin 2)).injective
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp only [multisetEquivFun_apply]
        exacts [h00, h01, h10, h11]
      by_cases h11 : φ.count (1, 1) = 1
      · exact Or.inl (eq_of_counts (by omega) (by omega) (by omega) h11)
      · exact Or.inr (eq_of_counts (by omega) (by omega) (by omega) (by omega))
    · rintro (rfl | rfl)
      · exact ⟨by decide, by rw [marginalHeads_eq_counts]; decide⟩
      · exact ⟨by decide, by rw [marginalHeads_eq_counts]; decide⟩
  have hsum_ne : (∑ φ ∈ bivBinomialFiber 2 1 1, (ψ + φ)) ≠ 0 := by
    rw [hfiber, Finset.sum_pair hφ_ne]
    intro h
    have hc := congrArg (fun m : Multiset (Fin 2 × Fin 2) ↦ m.count (1, 1)) h
    simp [ψ, φ₁, φ₂] at hc
  have hmean :
      ∫ γ, γ (1, 1) ∂countableBayesPosteriorKernel
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (bivBinomialCountKernel 2)
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (1, 1) = (8 : ℝ) / 21 := by
    have ha := multisetRates_pos hψ
    have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
    have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 + 1 : ℕ) : ℝ) by norm_num, gamma_nat_eval]; norm_num
    have hG5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = ((4 + 1 : ℕ) : ℝ) by norm_num, gamma_nat_eval]; norm_num
    have hG7 : Real.Gamma 7 = 720 := by
      rw [show (7 : ℝ) = ((6 + 1 : ℕ) : ℝ) by norm_num, gamma_nat_eval]; norm_num
    have hw_eval : ∀ (φ : Multiset (Fin 2 × Fin 2)), φ.card = 2 →
        (TauCeti.Probability.dirichletMultinomialMeasure 2 (multisetRates ψ)).real
          {multisetEquivFun (Fin 2 × Fin 2) φ} =
        ((2 : ℝ) / ((φ.count (0, 0)).factorial * (φ.count (0, 1)).factorial *
            (φ.count (1, 0)).factorial * (φ.count (1, 1)).factorial : ℝ)) *
          ((24 / 720 : ℝ) *
            ((Real.Gamma (1 + φ.count (0, 0)) / 1) * (Real.Gamma (1 + φ.count (0, 1)) / 1) *
              ((Real.Gamma (1 + φ.count (1, 0)) / 1) * (Real.Gamma (2 + φ.count (1, 1)) / 1)))) :=
      fun φ hcard ↦ by
        rw [TauCeti.Probability.dirichletMultinomialMeasure_real_singleton ha]
        have hsum_k : ∑ i : Fin 2 × Fin 2, multisetEquivFun (Fin 2 × Fin 2) φ i = 2 := by
          simp only [multisetEquivFun_apply]; exact (card_eq_sum_count φ).symm.trans hcard
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum_k h), sum_multisetRates,
          show ψ.card = 5 from by decide]
        simp only [Fintype.prod_prod_type, Fin.prod_univ_two, multisetEquivFun_apply,
          multisetRates_apply, Fin.isValue]
        rw [show ψ.count (0, 0) = 1 from by decide, show ψ.count (0, 1) = 1 from by decide,
          show ψ.count (1, 0) = 1 from by decide, show ψ.count (1, 1) = 2 from by decide]
        norm_num only
        rw [hG1, hG2, hG5, hG7]
        ring
    have hw1 : (TauCeti.Probability.dirichletMultinomialMeasure 2 (multisetRates ψ)).real
        {multisetEquivFun (Fin 2 × Fin 2) φ₁} = (2 : ℝ) / 15 := by
      rw [hw_eval φ₁ (by decide), show φ₁.count (0, 0) = 1 from by decide,
        show φ₁.count (0, 1) = 0 from by decide, show φ₁.count (1, 0) = 0 from by decide,
        show φ₁.count (1, 1) = 1 from by decide]
      norm_num only; rw [hG1, hG2, hG3]; norm_num
    have hw2 : (TauCeti.Probability.dirichletMultinomialMeasure 2 (multisetRates ψ)).real
        {multisetEquivFun (Fin 2 × Fin 2) φ₂} = (1 : ℝ) / 15 := by
      rw [hw_eval φ₂ (by decide), show φ₂.count (0, 0) = 0 from by decide,
        show φ₂.count (0, 1) = 1 from by decide, show φ₂.count (1, 0) = 1 from by decide,
        show φ₂.count (1, 1) = 0 from by decide]
      norm_num only; rw [hG1, hG2]; norm_num
    rw [bivBinDirichletProp_posterior_mean hψ (by omega) (by omega) (1, 1),
      hfiber, Finset.sum_pair hφ_ne, Finset.sum_pair hφ_ne, hw1, hw2,
      show (ψ + φ₁).count (1, 1) = 3 from by decide,
      show (ψ + φ₂).count (1, 1) = 2 from by decide,
      show (ψ + φ₁).card = 7 from by decide, show (ψ + φ₂).card = 7 from by decide]
    norm_num
  have hunw :
      (flrn (∑ φ ∈ bivBinomialFiber 2 1 1, (ψ + φ)) hsum_ne (1, 1)).toReal = (5 : ℝ) / 14 := by
    rw [toReal_flrn_apply, hfiber, Finset.sum_pair hφ_ne,
      show ((ψ + φ₁) + (ψ + φ₂)).count (1, 1) = 5 from by decide,
      show ((ψ + φ₁) + (ψ + φ₂)).card = 14 from by decide]
    norm_num
  refine ⟨hψ, hsum_ne, hmean, hunw, ?_⟩
  rw [hmean, hunw]
  norm_num

/-- Bivariate binomial Dirichlet posterior expectation restated directly on Mathlib's canonical
posterior kernel `((bivBinomialCountKernel K)†(dirichletMeasure (multisetRates ψ)))`. -/
theorem bivBinDirichletProp_posterior_mean_dagger {K n₁ n₂ : ℕ}
    {ψ : Multiset (Fin 2 × Fin 2)} (hψ : ∀ x, 0 < ψ.count x) (h1 : n₁ ≤ K) (h2 : n₂ ≤ K)
    (b : Fin 2 × Fin 2) :
    let _ : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (multisetRates_pos hψ)
    ∫ γ, γ b ∂((bivBinomialCountKernel K)†
        (TauCeti.Probability.dirichletMeasure (multisetRates ψ))) (n₁, n₂) =
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).count b : ℝ)) /
      (∑ φ ∈ bivBinomialFiber K n₁ n₂,
        (TauCeti.Probability.dirichletMultinomialMeasure K (multisetRates ψ)).real
            {multisetEquivFun (Fin 2 × Fin 2) φ} * ((ψ + φ).card : ℝ)) := by
  dsimp only
  rw [bivBinDirichlet_posterior_dagger_eq_mixture (multisetRates_pos hψ) h1 h2]
  exact bivBinDirichletProp_posterior_mean hψ h1 h2 b

/-- Universal refutation: the source's literal unweighted fiber-sum formula fails in general
under all standing hypotheses (`n₁, n₂ ≤ K` and full-support `ψ`). -/
theorem not_forall_bivBinDirichletProp_literal :
    ¬ (∀ (K n₁ n₂ : ℕ) (_ : n₁ ≤ K) (_ : n₂ ≤ K) (ψ : Multiset (Fin 2 × Fin 2))
        (_ : ∀ x, 0 < ψ.count x)
        (hsum : (∑ φ ∈ bivBinomialFiber K n₁ n₂, (ψ + φ)) ≠ 0) (b : Fin 2 × Fin 2),
      ∫ γ, γ b ∂countableBayesPosteriorKernel
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (bivBinomialCountKernel K)
          (TauCeti.Probability.dirichletMeasure (multisetRates ψ)) (n₁, n₂) =
        (flrn (∑ φ ∈ bivBinomialFiber K n₁ n₂, (ψ + φ)) hsum b).toReal) := by
  intro h
  obtain ⟨hψ, hsum, _, _, hne⟩ := bivBinDirichletProp_unweighted_counterexample
  exact hne (h 2 1 1 (by omega) (by omega)
    {(0, 0), (0, 1), (1, 0), (1, 1), (1, 1)} hψ hsum (1, 1))

end Papers.arxiv_2512_04132
