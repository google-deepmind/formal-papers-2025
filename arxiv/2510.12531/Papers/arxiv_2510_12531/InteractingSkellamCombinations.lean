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

public import Papers.arxiv_2510_12531.InteractingSkellamDecomposition
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Linear Combinations and Compound Poisson Representation of Interacting Skellam Processes

Formalizes Section 2 Remark 2.4 and Proposition 2.1 of Cinque and Orsingher (*Interacting point
processes*, `arXiv:2510.12531v1`, lines 320–365) under standard Lean axioms:

- **Remark 2.4 (linear combinations)**: `interactingSkellamLinCombSet`,
  `interactingSkellamLinCombRate`,
  `IsInteractingSkellamProcess.isGeneralizedSkellamProcess_linComb`, `interactingSkellamAddRate`,
  `interactingSkellamSubRate`, `IsInteractingSkellamProcess.isGeneralizedSkellamProcess_add`,
  `IsInteractingSkellamProcess.isGeneralizedSkellamProcess_sub`,
  `interactingSkellam_realLinComb_pgf_sub`, and `interactingSkellam_realLinComb_pgf_eval`.
- **Proposition 2.1 (`(2.14)`–`(2.15)`, homogeneous compound Poisson)**:
  `interactingSkellamJumpLaw`,
  `isProbabilityMeasure_interactingSkellamJumpLaw`,
  `interactingSkellamJumpLaw_real_singleton_step`,
  `interactingSkellam_hasLaw_sub_compoundPoissonMeasure`,
  `interactingSkellam_hasLaw_compoundPoissonMeasure`,
  `interactingSkellam_identDistrib_compoundPoissonSum`, and
  `exists_compoundPoisson_interactingSkellam_witness`.

## Source correspondence

- Remark 2.4, lines 320–329.
- Proposition 2.1 and Eqs.
  `(2.14)`–`(2.15)`, lines 337–365.

## Formalization Notes

- Proposition 2.1 (`(2.14)`–`(2.15)`, lines 338–356): requires $0 < \bar{\lambda}$ to normalize
  weights, and centers by $(n_1, n_2)$ when $(n_1, n_2) \ne (0, 0)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
  {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

private lemma proc_prob (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) : IsProbabilityMeasure P :=
  ((isInteractingSkellamProcess_iff ..).mp h).1

private lemma proc_meas (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (N₁ t) ∧ Measurable (N₂ t) :=
  ((isInteractingSkellamProcess_iff ..).mp h).2.1 ht

private lemma proc_zero (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) :
    ∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂ :=
  ((isInteractingSkellamProcess_iff ..).mp h).2.2.1

private lemma proc_indep (h : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) :
    HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N₁ t ω, N₂ t ω)) P :=
  ((isInteractingSkellamProcess_iff ..).mp h).2.2.2.1

private lemma rate_fun_eq (l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ : ℝ → ℝ) :
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 0 = (fun r ↦ l₁ r * l₂ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 1 = (fun r ↦ m₁ r * m₂ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 2 = (fun r ↦ l₁ r * m₂ r + e₂₁ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 3 = (fun r ↦ m₁ r * l₂ r + e₁₂ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 4 = (fun r ↦ l₁ r * d₂ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 5 = (fun r ↦ d₁ r * l₂ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 6 = (fun r ↦ m₁ r * d₂ r) ∧
    interactingSkellamRate l₁ l₂ m₁ m₂ d₁ d₂ e₁₂ e₂₁ 7 = (fun r ↦ d₁ r * m₂ r) :=
  ⟨funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.2.1,
   funext fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.2.2⟩

private lemma rate_nonneg (hl₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hl₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hm₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hm₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (he₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (he₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (j : Fin 8) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r := by
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  fin_cases j <;> dsimp
  · exact r0.symm ▸ mul_nonneg (hl₁ r hr) (hl₂ r hr)
  · exact r1.symm ▸ mul_nonneg (hm₁ r hr) (hm₂ r hr)
  · exact r2.symm ▸ add_nonneg (mul_nonneg (hl₁ r hr) (hm₂ r hr)) (he₂₁ r hr)
  · exact r3.symm ▸ add_nonneg (mul_nonneg (hm₁ r hr) (hl₂ r hr)) (he₁₂ r hr)
  · exact r4.symm ▸ mul_nonneg (hl₁ r hr) (hd₂ r hr)
  · exact r5.symm ▸ mul_nonneg (hd₁ r hr) (hl₂ r hr)
  · exact r6.symm ▸ mul_nonneg (hm₁ r hr) (hd₂ r hr)
  · exact r7.symm ▸ mul_nonneg (hd₁ r hr) (hm₂ r hr)

end Helpers

/-! ### 1. Remark 2.4: Linear Combinations and Order-2 Processes -/

section Remark24

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

/-- Finite jump-size set $\{\pm a, \pm b, \pm(a + b), \pm(a - b)\}$ for the integer linear
combination $a N_1 + b N_2$. -/
def interactingSkellamLinCombSet (a b : ℤ) : Finset ℤ :=
  {a, -a, b, -b, a + b, -(a + b), a - b, -(a - b)}

/-- Definitional unfolding of `interactingSkellamLinCombSet`. -/
lemma interactingSkellamLinCombSet_def (a b : ℤ) :
    interactingSkellamLinCombSet a b = {a, -a, b, -b, a + b, -(a + b), a - b, -(a - b)} := by rfl

/-- Aggregated jump rate at integer step $k \in \mathbb{Z}$ for the linear combination
$a N_1 + b N_2$. -/
def interactingSkellamLinCombRate (a b : ℤ)
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  ∑ j : Fin 8,
    if a * (interactingSkellamStep j).1 + b * (interactingSkellamStep j).2 = k then
      interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s
    else 0

/-- Definitional unfolding of `interactingSkellamLinCombRate`. -/
lemma interactingSkellamLinCombRate_def (a b : ℤ)
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (k : ℤ) (s : ℝ) :
    interactingSkellamLinCombRate a b lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ k s =
      ∑ j : Fin 8,
        if a * (interactingSkellamStep j).1 + b * (interactingSkellamStep j).2 = k then
          interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s
        else 0 := by rfl

/-- Explicit order-$2$ generalized Skellam rates for the sum $N_1 + N_2$ on `{-2, -1, 1, 2}`. -/
def interactingSkellamAddRate
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ : ℝ → ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  if k = 2 then lam₁ s * lam₂ s else if k = -2 then mu₁ s * mu₂ s else
    if k = 1 then lam₁ s * delta₂ s + delta₁ s * lam₂ s else
      if k = -1 then mu₁ s * delta₂ s + delta₁ s * mu₂ s else 0

/-- Definitional unfolding of `interactingSkellamAddRate`. -/
lemma interactingSkellamAddRate_def (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ : ℝ → ℝ) (k : ℤ) (s : ℝ) :
    interactingSkellamAddRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ k s =
      if k = 2 then lam₁ s * lam₂ s else if k = -2 then mu₁ s * mu₂ s else
        if k = 1 then lam₁ s * delta₂ s + delta₁ s * lam₂ s else
          if k = -1 then mu₁ s * delta₂ s + delta₁ s * mu₂ s else 0 := by rfl

/-- Explicit order-$2$ generalized Skellam rates for the difference $N_1 - N_2$ on `{-2, -1, 1, 2}`.
-/
def interactingSkellamSubRate
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  if k = 2 then lam₁ s * mu₂ s + eta₂₁ s else if k = -2 then mu₁ s * lam₂ s + eta₁₂ s else
    if k = 1 then lam₁ s * delta₂ s + delta₁ s * mu₂ s else
      if k = -1 then mu₁ s * delta₂ s + delta₁ s * lam₂ s else 0

/-- Definitional unfolding of `interactingSkellamSubRate`. -/
lemma interactingSkellamSubRate_def
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ) (k : ℤ) (s : ℝ) :
    interactingSkellamSubRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ k s =
      if k = 2 then lam₁ s * mu₂ s + eta₂₁ s else if k = -2 then mu₁ s * lam₂ s + eta₁₂ s else
        if k = 1 then lam₁ s * delta₂ s + delta₁ s * mu₂ s else
          if k = -1 then mu₁ s * delta₂ s + delta₁ s * lam₂ s else 0 := by rfl

/-- **Integer linear combinations (Remark 2.4)**: for any $a, b \in \mathbb{Z}$,
$a N_1 + b N_2$ is a non-homogeneous generalized Skellam process with jump set
`interactingSkellamLinCombSet a b` and rates `interactingSkellamLinCombRate a b ...`. -/
theorem IsInteractingSkellamProcess.isGeneralizedSkellamProcess_linComb
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (a b : ℤ) :
    IsGeneralizedSkellamProcess P (fun t ω ↦ a * N₁ t ω + b * N₂ t ω) (a * n₁ + b * n₂)
      (interactingSkellamLinCombSet a b)
      (interactingSkellamLinCombRate a b lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) := by
  have := proc_prob hproc
  let φ : (ℤ × ℤ) →+ ℤ :=
    { toFun := fun p ↦ a * p.1 + b * p.2, map_zero' := by simp
      map_add' := fun p q ↦ by dsimp; ring }
  rw [isGeneralizedSkellamProcess_iff]
  refine ⟨this, fun t ht ↦ (measurable_const.mul (proc_meas hproc ht).1).add
      (measurable_const.mul (proc_meas hproc ht).2),
    (proc_zero hproc).mono fun ω ⟨h1, h2⟩ ↦ by simp [h1, h2],
    fun k grid hmono ↦ (((proc_indep hproc).map' (f := φ) Measurable.of_discrete)
      k grid hmono).congr fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun s t hs hst u hu ↦ ?_⟩
  have hpgf := interactingSkellam_realPGF_sub hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
    (zpow_ne_zero a hu) (zpow_ne_zero b hu) hs hst
  have hfun : (fun ω ↦ u ^ ((a * N₁ t ω + b * N₂ t ω) - (a * N₁ s ω + b * N₂ s ω))) =
      fun ω ↦ (u ^ a) ^ (N₁ t ω - N₁ s ω) * (u ^ b) ^ (N₂ t ω - N₂ s ω) := by
    ext ω
    rw [show (a * N₁ t ω + b * N₂ t ω) - (a * N₁ s ω + b * N₂ s ω) =
        a * (N₁ t ω - N₁ s ω) + b * (N₂ t ω - N₂ s ω) by ring,
      zpow_add₀ hu, zpow_mul, zpow_mul]
  refine ⟨hfun ▸ hpgf.1, ?_⟩
  rw [laurentPGF_apply, hfun, hpgf.2]
  congr 2
  have hint_lc : ∀ k ∈ interactingSkellamLinCombSet a b, IntegrableOn
      (fun r ↦ interactingSkellamLinCombRate a b
        lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ k r * (1 - u ^ k)) (Ioc s t) := fun k _ ↦ by
    simp_rw [interactingSkellamLinCombRate_def, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ ↦ by
      split_ifs
      · exact ((integrableOn_Ioc_of_continuousOn_Ici (interactingSkellamRate_continuousOn hc_lam₁
          hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ j) t).mono_set
          (Ioc_subset_Ioc_left hs)).mul_const _
      · simp
  simp_rw [interactingSkellamExponent_def, cumulativeRate_def, ← integral_mul_const]
  rw [← integral_finsetSum _ fun k hk ↦ hint_lc k hk]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  let d : Fin 8 → ℤ := fun j ↦ a * (interactingSkellamStep j).1 + b * (interactingSkellamStep j).2
  have hd_mem : ∀ j ∈ (Finset.univ : Finset (Fin 8)), d j ∈ interactingSkellamLinCombSet a b :=
    fun j _ ↦ by
      rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
      fin_cases j <;> simp [d, interactingSkellamLinCombSet_def, s0, s1, s2, s3, s4, s5, s6, s7] <;>
        omega
  have hfib := Finset.sum_fiberwise_of_maps_to hd_mem
    (fun j ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r *
      (1 - u ^ d j))
  have hlhs : (∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r *
      (1 - (u ^ a) ^ (interactingSkellamStep j).1 * (u ^ b) ^ (interactingSkellamStep j).2)) =
      ∑ j : Fin 8, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r *
        (1 - u ^ d j) :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [d]; rw [zpow_add₀ hu, zpow_mul, zpow_mul]
  rw [hlhs, ← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [interactingSkellamLinCombRate_def, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjk
  · subst hjk; rfl
  · ring

private lemma orderTwo_of_linComb {S : ℝ → Ω → ℤ} {n₀ a b : ℤ} {rOrd : ℤ → ℝ → ℝ}
    (h : IsGeneralizedSkellamProcess P S n₀ (interactingSkellamLinCombSet a b)
      (interactingSkellamLinCombRate a b lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁))
    (hset : interactingSkellamLinCombSet a b = {-2, -1, 0, 1, 2})
    (hmatch : ∀ k ∈ ({-2, -1, 1, 2} : Finset ℤ), ∀ r : ℝ,
      interactingSkellamLinCombRate a b lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ k r =
        rOrd k r) :
    IsGeneralizedSkellamProcess P S n₀ {-2, -1, 1, 2} rOrd := by
  rcases (isGeneralizedSkellamProcess_iff ..).mp h with ⟨hP, hm, h0, hind, hpgf⟩
  rw [isGeneralizedSkellamProcess_iff]
  refine ⟨hP, hm, h0, hind, fun s t hs hst u hu ↦ ?_⟩
  rcases hpgf hs hst hu with ⟨hint, heq⟩
  refine ⟨hint, heq.trans ?_⟩
  congr 2
  rw [hset, show ({-2, -1, 0, 1, 2} : Finset ℤ) = insert 0 {-2, -1, 1, 2} by decide,
    Finset.sum_insert (by decide), zpow_zero, sub_self, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1; rw [cumulativeRate_def, cumulativeRate_def]
  exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hmatch k hk r

/-- The sum $N_1 + N_2$ is a non-homogeneous generalized Skellam process of order $2$ on
`{-2, -1, 1, 2}` with rates `interactingSkellamAddRate`. -/
theorem IsInteractingSkellamProcess.isGeneralizedSkellamProcess_add
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r) :
    IsGeneralizedSkellamProcess P (fun t ω ↦ N₁ t ω + N₂ t ω) (n₁ + n₂)
      {-2, -1, 1, 2} (interactingSkellamAddRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂) := by
  have h := hproc.isGeneralizedSkellamProcess_linComb hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
    hc_delta₂ hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ 1 1
  simp only [one_mul] at h
  refine orderTwo_of_linComb h (by rw [interactingSkellamLinCombSet_def]; decide) fun k hk r ↦ ?_
  rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r with
    ⟨r0, r1, _, _, r4, r5, r6, r7⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [interactingSkellamLinCombRate_def, interactingSkellamAddRate_def, Fin.sum_univ_eight,
      s0, s1, s2, s3, s4, s5, s6, s7, r0, r1, r4, r5, r6, r7]

/-- The difference $N_1 - N_2$ is a non-homogeneous generalized Skellam process of order $2$ on
`{-2, -1, 1, 2}` with rates `interactingSkellamSubRate`. -/
theorem IsInteractingSkellamProcess.isGeneralizedSkellamProcess_sub
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r) :
    IsGeneralizedSkellamProcess P (fun t ω ↦ N₁ t ω - N₂ t ω) (n₁ - n₂)
      {-2, -1, 1, 2} (interactingSkellamSubRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) := by
  have h := hproc.isGeneralizedSkellamProcess_linComb hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
    hc_delta₂ hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ 1 (-1)
  rw [show (fun t ω ↦ (1 : ℤ) * N₁ t ω + (-1 : ℤ) * N₂ t ω) = fun t ω ↦ N₁ t ω - N₂ t ω by
      funext t ω; ring, show (1 : ℤ) * n₁ + (-1 : ℤ) * n₂ = n₁ - n₂ by ring] at h
  refine orderTwo_of_linComb h (by rw [interactingSkellamLinCombSet_def]; decide) fun k hk r ↦ ?_
  rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r with
    ⟨_, _, r2, r3, r4, r5, r6, r7⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [interactingSkellamLinCombRate_def, interactingSkellamSubRate_def, Fin.sum_univ_eight,
      s0, s1, s2, s3, s4, s5, s6, s7, r2, r3, r4, r5, r6, r7]
  ring

/-- Real-weight increment PGF (Remark 2.4): for any $a, b \in \mathbb{R}$, $u > 0$, and
$0 \le s \le t$, $u^{a(N_1(t)-N_1(s)) + b(N_2(t)-N_2(s))}$ is integrable with explicit exponential
expectation. -/
theorem interactingSkellam_realLinComb_pgf_sub
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (a b : ℝ) {u : ℝ} (hu : 0 < u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω ↦ u ^ (a * (N₁ t ω - N₁ s ω : ℝ) + b * (N₂ t ω - N₂ s ω : ℝ))) P ∧
      (∫ ω, u ^ (a * (N₁ t ω - N₁ s ω : ℝ) + b * (N₂ t ω - N₂ s ω : ℝ)) ∂P) =
        Real.exp (-∑ j : Fin 8,
          cumulativeRate
            (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) s t *
            (1 - u ^ (a * ((interactingSkellamStep j).1 : ℝ) +
              b * ((interactingSkellamStep j).2 : ℝ)))) := by
  have hpgf := interactingSkellam_realPGF_sub hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
    (Real.rpow_pos_of_pos hu a).ne' (Real.rpow_pos_of_pos hu b).ne' hs hst
  have hrpow : ∀ x y : ℤ, u ^ (a * (x : ℝ) + b * (y : ℝ)) = (u ^ a) ^ x * (u ^ b) ^ y :=
    fun x y ↦ by
      rw [Real.rpow_add hu, Real.rpow_mul hu.le, Real.rpow_mul hu.le,
        Real.rpow_intCast, Real.rpow_intCast]
  have hfun : (fun ω ↦ u ^ (a * (N₁ t ω - N₁ s ω : ℝ) + b * (N₂ t ω - N₂ s ω : ℝ))) =
      fun ω ↦ (u ^ a) ^ (N₁ t ω - N₁ s ω) * (u ^ b) ^ (N₂ t ω - N₂ s ω) := by
    ext ω; exact_mod_cast hrpow (N₁ t ω - N₁ s ω) (N₂ t ω - N₂ s ω)
  refine ⟨hfun ▸ hpgf.1, ?_⟩
  rw [hfun, hpgf.2]
  congr 2
  have hint : ∀ j : Fin 8, IntegrableOn
      (fun r ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r *
        (1 - (u ^ a) ^ (interactingSkellamStep j).1 * (u ^ b) ^ (interactingSkellamStep j).2))
      (Ioc s t) := fun j ↦
    ((integrableOn_Ioc_of_continuousOn_Ici (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂
      hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ j) t).mono_set
      (Ioc_subset_Ioc_left hs)).mul_const _
  simp_rw [interactingSkellamExponent_def, hrpow]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, cumulativeRate_def]

/-- Real-weight marginal PGF (Remark 2.4): for $a, b \in \mathbb{R}$, $u > 0$, and $t \ge 0$,
$\mathbb{E}[u^{a N_1(t) + b N_2(t)}] = u^{a n_1 + b n_2} \exp(\dots)$. -/
theorem interactingSkellam_realLinComb_pgf_eval
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (a b : ℝ) {u : ℝ} (hu : 0 < u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, u ^ (a * (N₁ t ω : ℝ) + b * (N₂ t ω : ℝ)) ∂P) =
      u ^ (a * (n₁ : ℝ) + b * (n₂ : ℝ)) *
        Real.exp (-∑ j : Fin 8,
          cumulativeRate
            (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) 0 t *
            (1 - u ^ (a * ((interactingSkellamStep j).1 : ℝ) +
              b * ((interactingSkellamStep j).2 : ℝ)))) := by
  have := proc_prob hproc
  have hsub := interactingSkellam_realLinComb_pgf_sub hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
    hc_delta₂ hc_eta₁₂ hc_eta₂₁ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ a b hu
    le_rfl ht
  have hae : (fun ω ↦ u ^ (a * (n₁ : ℝ) + b * (n₂ : ℝ)) *
        u ^ (a * (N₁ t ω - N₁ 0 ω : ℝ) + b * (N₂ t ω - N₂ 0 ω : ℝ))) =ᵐ[P]
      fun ω ↦ u ^ (a * (N₁ t ω : ℝ) + b * (N₂ t ω : ℝ)) := by
    filter_upwards [proc_zero hproc] with ω ⟨h1, h2⟩
    rw [← Real.rpow_add hu, h1, h2]; congr 1; ring
  rw [← integral_congr_ae hae, integral_const_mul, hsub.2]

end Remark24

/-! ### 2. Proposition 2.1: Homogeneous Compound Poisson Representation `(2.14)`–`(2.15)` -/

section Proposition21

/-- Discrete jump probability law on $\mathbb{Z} \times \mathbb{Z}$ from `(2.15)` for constant
rates with total rate $\bar{\lambda} > 0$. -/
def interactingSkellamJumpLaw
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ) : Measure (ℤ × ℤ) :=
  let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂)
    (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
    (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
  Measure.sum fun j : Fin 8 ↦
    ENNReal.ofReal (interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 / barLam) •
      Measure.dirac (interactingSkellamStep j)

/-- Definitional unfolding of `interactingSkellamJumpLaw`. -/
lemma interactingSkellamJumpLaw_def (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ) :
    interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ =
      Measure.sum fun j : Fin 8 ↦
        ENNReal.ofReal (interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂)
          (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
          (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 /
            interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂)
              (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
              (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) •
          Measure.dirac (interactingSkellamStep j) := by rfl

section HomogeneousRates

variable {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
  (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
  (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁)
  (hbar : 0 < interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
    (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)

include hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar in
/-- When all constant rates are nonnegative and $\bar{\lambda} > 0$, `interactingSkellamJumpLaw` is
a probability measure on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isProbabilityMeasure_interactingSkellamJumpLaw :
    IsProbabilityMeasure
      (interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) := by
  let r := interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
    (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)
  let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
    (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
  have h1 : ∀ j : Fin 8, 0 ≤ r j 0 / barLam := fun j ↦
    div_nonneg (rate_nonneg (fun _ _ ↦ hlam₁) (fun _ _ ↦ hlam₂) (fun _ _ ↦ hmu₁)
      (fun _ _ ↦ hmu₂) (fun _ _ ↦ hdelta₁) (fun _ _ ↦ hdelta₂) (fun _ _ ↦ heta₁₂)
      (fun _ _ ↦ heta₂₁) j le_rfl) hbar.le
  have h2 : HasSum (fun j : Fin 8 ↦ r j 0 / barLam) 1 := by
    have hsum := hasSum_fintype (fun j : Fin 8 ↦ r j 0 / barLam)
    rwa [← Finset.sum_div, ← interactingSkellamTotalRate_def, div_self hbar.ne'] at hsum
  rw [interactingSkellamJumpLaw_def]
  exact h2.isProbabilityMeasure_sum_dirac h1

include hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar in
/-- Exact singleton mass of each jump direction in `(2.15)` under `interactingSkellamJumpLaw`. -/
theorem interactingSkellamJumpLaw_real_singleton_step (j : Fin 8) :
    (interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).real
        {interactingSkellamStep j} =
      interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 /
        interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0 := by
  have hr_nn : 0 ≤ interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
      (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 :=
    rate_nonneg (fun _ _ ↦ hlam₁) (fun _ _ ↦ hlam₂) (fun _ _ ↦ hmu₁) (fun _ _ ↦ hmu₂)
      (fun _ _ ↦ hdelta₁) (fun _ _ ↦ hdelta₂) (fun _ _ ↦ heta₁₂) (fun _ _ ↦ heta₂₁) j le_rfl
  rw [interactingSkellamJumpLaw_def, measureReal_def, Measure.sum_apply_of_countable,
    tsum_eq_single j]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _),
      ENNReal.toReal_ofReal (div_nonneg hr_nn hbar.le)]
  · intro i hij
    have hne : interactingSkellamStep i ∉ ({interactingSkellamStep j} : Set (ℤ × ℤ)) :=
      fun h ↦ hij (interactingSkellamStep_injective (Set.mem_singleton_iff.mp h))
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem hne, mul_zero]

private lemma complexPGF_compoundPoissonMeasure (r : ℝ≥0) (μ : Measure (ℤ × ℤ))
    [IsProbabilityMeasure μ] {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    (∫ p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 ∂TauCeti.Probability.compoundPoissonMeasure r μ) =
      Complex.exp (-((r : ℂ) * (1 - ∫ p : ℤ × ℤ, z₁ ^ p.1 * z₂ ^ p.2 ∂μ))) := by
  let φ : ℤ × ℤ → ℂ := fun p ↦ z₁ ^ p.1 * z₂ ^ p.2
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (hz₁.symm ▸ one_ne_zero)
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (hz₂.symm ▸ one_ne_zero)
  have hint_all : ∀ ν : Measure (ℤ × ℤ), IsProbabilityMeasure ν → Integrable φ ν := fun ν _ ↦
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simp [φ, norm_zpow, hz₁, hz₂])
  have hint := hint_all (TauCeti.Probability.compoundPoissonMeasure r μ) inferInstance
  have hpow : ∀ n : ℕ, ∫ p : ℤ × ℤ, φ p ∂(μ.convolutionPower n) = (∫ p : ℤ × ℤ, φ p ∂μ) ^ n := by
    intro n; induction n with
    | zero => simp [φ, Measure.convolutionPower_zero]
    | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      have hmul : (fun x : (ℤ × ℤ) × (ℤ × ℤ) ↦ φ (x.1 + x.2)) = fun x ↦ φ x.1 * φ x.2 := by
        ext x; change z₁ ^ (x.1.1 + x.2.1) * z₂ ^ (x.1.2 + x.2.2) = _
        rw [zpow_add₀ hz₁_ne, zpow_add₀ hz₂_ne]; ring
      rw [hmul, integral_prod_mul, ih, pow_succ]
  rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum] at hint ⊢
  rw [integral_sum_measure hint]
  simp_rw [integral_smul_measure, hpow, Complex.real_smul]
  have hexp : HasSum (fun n : ℕ ↦ ((r : ℂ) * ∫ p, φ p ∂μ) ^ n / (n.factorial : ℂ))
      (Complex.exp ((r : ℂ) * ∫ p, φ p ∂μ)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  rw [show (∑' n : ℕ, ((ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
          (n.factorial : ℝ))).toReal : ℂ) * (∫ p, φ p ∂μ) ^ n) =
      (Real.exp (-(r : ℝ)) : ℂ) *
        ∑' n : ℕ, ((r : ℂ) * ∫ p, φ p ∂μ) ^ n / (n.factorial : ℂ) by
      rw [← tsum_mul_left]; congr with n
      rw [ENNReal.toReal_ofReal (by positivity)]; push_cast; rw [mul_pow]; ring,
    hexp.tsum_eq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

include hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar in
/-- **Increment compound Poisson law (Proposition 2.1, `(2.14)`–`(2.15)`)**: for a homogeneous
interacting Skellam process with constant nonnegative rates and $\bar{\lambda} > 0$, each increment
$(N_1(t) - N_1(s), N_2(t) - N_2(s))$ ($0 \le s \le t$) has law
`TauCeti.Probability.compoundPoissonMeasure (barLam * (t - s)).toNNReal jumpLaw`. -/
theorem interactingSkellam_hasLaw_sub_compoundPoissonMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ (N₁ t ω - N₁ s ω, N₂ t ω - N₂ s ω))
      (TauCeti.Probability.compoundPoissonMeasure
        (interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0 * (t - s)).toNNReal
        (interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)) P := by
  have := proc_prob hproc
  have := isProbabilityMeasure_interactingSkellamJumpLaw hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hbar
  let jump := interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
  let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
    (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
  let μ := TauCeti.Probability.compoundPoissonMeasure (barLam * (t - s)).toNNReal jump
  have ht : 0 ≤ t := hs.trans hst
  have hid := identDistrib_of_mvComplexLaurentPGF_sphere_eq
    (P := P) (Q := μ) (X := fun ω ↦ ![N₁ t ω - N₁ s ω, N₂ t ω - N₂ s ω])
    (Y := fun p : ℤ × ℤ ↦ ![p.1, p.2])
    (measurable_pi_iff.mpr fun i ↦ Fin.cases ((proc_meas hproc ht).1.sub (proc_meas hproc hs).1)
      (Fin.cases ((proc_meas hproc ht).2.sub (proc_meas hproc hs).2) finZeroElim) i).aemeasurable
    Measurable.of_discrete.aemeasurable fun z hz ↦ by
      rw [mvComplexLaurentPGF_apply, mvComplexLaurentPGF_apply]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [interactingSkellam_complexPGF_sub hproc continuousOn_const continuousOn_const
          continuousOn_const continuousOn_const continuousOn_const continuousOn_const
          continuousOn_const continuousOn_const (hz 0) (hz 1) hs hst,
        integral_interactingSkellamExponentComplex_eq continuousOn_const continuousOn_const
          continuousOn_const continuousOn_const continuousOn_const continuousOn_const
          continuousOn_const continuousOn_const hs (z 0) (z 1),
        complexPGF_compoundPoissonMeasure _ jump (hz 0) (hz 1)]
      congr 1
      have hj_int : Integrable (fun p : ℤ × ℤ ↦ z 0 ^ p.1 * z 1 ^ p.2) jump :=
        (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by simp [norm_zpow, hz 0, hz 1])
      have hj_eq : (∫ p : ℤ × ℤ, z 0 ^ p.1 * z 1 ^ p.2 ∂jump) = ∑ j : Fin 8,
          (interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
            (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 / barLam : ℂ) *
            (z 0 ^ (interactingSkellamStep j).1 * z 1 ^ (interactingSkellamStep j).2) := by
        dsimp [jump] at hj_int ⊢; rw [interactingSkellamJumpLaw_def] at hj_int ⊢
        rw [integral_sum_measure hj_int]
        simp_rw [integral_smul_measure, integral_dirac, Complex.real_smul, ENNReal.toReal_ofReal
          (div_nonneg (rate_nonneg (fun _ _ ↦ hlam₁) (fun _ _ ↦ hlam₂) (fun _ _ ↦ hmu₁)
            (fun _ _ ↦ hmu₂) (fun _ _ ↦ hdelta₁) (fun _ _ ↦ hdelta₂) (fun _ _ ↦ heta₁₂)
            (fun _ _ ↦ heta₂₁) _ le_rfl) hbar.le), Complex.ofReal_div]
        exact tsum_fintype _
      have hsum1 : ∑ j : Fin 8,
          (interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
            (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 / barLam : ℂ) =
          1 := by
        rw [← Finset.sum_div, ← Complex.ofReal_sum,
          show (∑ j : Fin 8, interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
            (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0) =
            barLam from (interactingSkellamTotalRate_def ..).symm,
          div_self (Complex.ofReal_ne_zero.mpr hbar.ne')]
      rcases rate_fun_eq (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) with
        ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩
      have hcr : ∀ j : Fin 8, cumulativeRate (interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂)
          (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
          (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j) s t =
          interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
            (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 * (t - s) :=
        fun j ↦ by
          have hconst : ∀ r : ℝ, interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂)
              (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
              (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j r =
              interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
                (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) j 0 :=
            fun r ↦ by fin_cases j <;> simp [f0, f1, f2, f3, f4, f5, f6, f7]
          rw [cumulativeRate_def, setIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ hconst r),
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst, mul_comm]
      rw [hj_eq, Real.coe_toNNReal _ (mul_nonneg hbar.le (sub_nonneg.mpr hst)),
        ← mul_one ((barLam * (t - s) : ℝ) : ℂ)]
      conv_rhs => enter [1, 2]; rw [← hsum1]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcr j]; push_cast
      have hb : (barLam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbar.ne'
      field_simp
  have hid2 := hid.comp (Measurable.of_discrete (f := fun v : Fin 2 → ℤ ↦ (v 0, v 1)))
  have hm_pair : Measurable (fun ω ↦ (N₁ t ω - N₁ s ω, N₂ t ω - N₂ s ω)) :=
    ((proc_meas hproc ht).1.sub (proc_meas hproc hs).1).prodMk
      ((proc_meas hproc ht).2.sub (proc_meas hproc hs).2)
  exact ⟨hm_pair.aemeasurable, by simpa [Function.comp_def] using hid2.map_eq⟩

include hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar in
/-- **Marginal compound Poisson law (`(2.14)`–`(2.15)`)**: for a homogeneous interacting Skellam
process with $\bar{\lambda} > 0$, $(N_1(t) - n_1, N_2(t) - n_2)$ has law
`TauCeti.Probability.compoundPoissonMeasure (barLam * t).toNNReal jumpLaw`. -/
theorem interactingSkellam_hasLaw_compoundPoissonMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ (N₁ t ω - n₁, N₂ t ω - n₂))
      (TauCeti.Probability.compoundPoissonMeasure
        (interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0 * t).toNNReal
        (interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)) P := by
  have h := interactingSkellam_hasLaw_sub_compoundPoissonMeasure
    hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar hproc le_rfl ht
  rw [sub_zero] at h
  exact h.congr (by filter_upwards [proc_zero hproc] with ω ⟨h1, h2⟩; simp [h1, h2])

include hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar in
/-- **Proposition 2.1 (`(2.14)`–`(2.15)`, `coppiaSkellamPoissonComposto`)**: for any homogeneous
Poisson process `N` of rate $\bar{\lambda} > 0$ and i.i.d. sequence `Z` with law
`interactingSkellamJumpLaw ...` independent of `N t`, $(N_1(t) - n_1, N_2(t) - n_2)$ equals
$\sum_{k=0}^{N(t)-1} Z_k$ in distribution (and $(N_1(t), N_2(t))$ itself when $n_1 = n_2 = 0$). -/
theorem interactingSkellam_identDistrib_compoundPoissonSum
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {N : ℝ → Ω' → ℕ} {Z : ℕ → Ω' → ℤ × ℤ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hN : IsNonhomogeneousPoissonProcess P' N fun _ ↦ interactingSkellamTotalRate
      (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
      (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0)
    (hZ_ind : iIndepFun Z P')
    (hZ_law : ∀ k, HasLaw (Z k)
      (interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) P')
    {t : ℝ} (ht : 0 ≤ t) (hNZ : IndepFun (N t) (fun ω' k ↦ Z k ω') P') :
    IdentDistrib (fun ω ↦ (N₁ t ω - n₁, N₂ t ω - n₂))
      (fun ω' ↦ ∑ k ∈ Finset.range (N t ω'), Z k ω') P P' ∧
    (n₁ = 0 → n₂ = 0 → IdentDistrib (fun ω ↦ (N₁ t ω, N₂ t ω))
      (fun ω' ↦ ∑ k ∈ Finset.range (N t ω'), Z k ω') P P') := by
  have h1 := interactingSkellam_hasLaw_compoundPoissonMeasure hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hbar hproc ht
  have hN_law := hN.hasLaw_eval ht
  rw [cumulativeRate_def, setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul,
    mul_comm] at hN_law
  have h2 := hZ_ind.hasLaw_sum_range_compoundPoissonMeasure hZ_law hN_law hNZ
  have hid := h1.identDistrib h2
  refine ⟨hid, fun hn₁ hn₂ ↦ by simpa [hn₁, hn₂] using hid⟩

include hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hbar in
/-- Concrete product-space witness `(Ω', P', N, Z)` for Proposition 2.1 (`(2.14)`–`(2.15)`). -/
theorem exists_compoundPoisson_interactingSkellam_witness :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (N : ℝ → Ω' → ℕ)
      (Z : ℕ → Ω' → ℤ × ℤ),
      IsNonhomogeneousPoissonProcess P' N (fun _ ↦ interactingSkellamTotalRate
        (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁)
        (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0) ∧
      iIndepFun Z P' ∧
      (∀ k, HasLaw (Z k)
        (interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) P') ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → IndepFun (N t) (fun ω' k ↦ Z k ω') P' := by
  let jump := interactingSkellamJumpLaw lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
  let barLam := interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
    (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0
  have := isProbabilityMeasure_unitPoissonLaw
  have := isProbabilityMeasure_interactingSkellamJumpLaw hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hbar
  let P' : Measure (Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ)) :=
    unitPoissonLaw.prod (Measure.infinitePi fun _ ↦ jump)
  let N : ℝ → Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ) → ℕ :=
    fun t p ↦ unitPoissonTimeChange (fun _ ↦ barLam) t p.1
  let Z : ℕ → Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ) → ℤ × ℤ := fun k p ↦ p.2 k
  have hbase := isNonhomogeneousPoissonProcess_unitPoissonTimeChange (lam := fun _ ↦ barLam)
    (fun _ _ ↦ hbar.le) fun t _ ↦ integrableOn_Ioc_of_continuousOn_Ici continuousOn_const t
  have hmp1 : MeasurePreserving Prod.fst P' unitPoissonLaw := measurePreserving_fst
  have hmp2 : MeasurePreserving Prod.snd P' (Measure.infinitePi fun _ ↦ jump) :=
    measurePreserving_snd
  have hN : IsNonhomogeneousPoissonProcess P' N fun _ ↦ barLam := by
    rw [isNonhomogeneousPoissonProcess_iff]
    refine ⟨inferInstance, fun t ht ↦ (hbase.measurable_eval ht).comp measurable_fst,
      hmp1.quasiMeasurePreserving.ae hbase.ae_zero,
      fun s t hs hst ↦ hmp1.quasiMeasurePreserving.ae (hbase.ae_le hs hst), ?_, fun s t hs hst ↦ ?_⟩
    · intro k grid hmono
      let Δ : Measure (ℝ × ℝ) → Fin k → ℤ := fun ω i ↦
        (unitPoissonTimeChange (fun _ ↦ barLam) (grid i.succ) ω : ℤ) -
          (unitPoissonTimeChange (fun _ ↦ barLam) (grid i.castSucc) ω : ℤ)
      have hmΔ_i : ∀ i : Fin k, Measurable (fun ω ↦ Δ ω i) := fun i ↦
        (Measurable.of_discrete.comp (hbase.measurable_eval (grid i.succ).2)).sub
          (Measurable.of_discrete.comp (hbase.measurable_eval (grid i.castSucc).2))
      have hmΔ : Measurable Δ := measurable_pi_iff.mpr hmΔ_i
      have hmΔ_fst : ∀ i : Fin k, Measurable
          (fun (p : Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ)) ↦ Δ p.1 i) :=
        fun i ↦ (hmΔ_i i).comp measurable_fst
      have hcomp : (fun (p : Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ)) i ↦ Δ p.1 i) = Δ ∘ Prod.fst := rfl
      change iIndepFun (fun (i : Fin k) (p : Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ)) ↦ Δ p.1 i) P'
      rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmΔ_fst i).aemeasurable, hcomp,
        ← Measure.map_map hmΔ measurable_fst, hmp1.map_eq,
        (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmΔ_i i).aemeasurable).mp
          (hbase.hasIndepIncrements k grid hmono)]
      congr 1; funext i
      have hcomp_i : (fun (p : Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ)) ↦ Δ p.1 i) =
          (fun ω ↦ Δ ω i) ∘ Prod.fst := rfl
      rw [hcomp_i, ← Measure.map_map (hmΔ_i i) measurable_fst, hmp1.map_eq]
    · have hm : Measurable (fun ω ↦ unitPoissonTimeChange (fun _ ↦ barLam) t ω -
          unitPoissonTimeChange (fun _ ↦ barLam) s ω) :=
        (hbase.measurable_eval (hs.trans hst)).sub (hbase.measurable_eval hs)
      have hcomp : (fun p ↦ N t p - N s p) =
          (fun ω ↦ unitPoissonTimeChange (fun _ ↦ barLam) t ω -
            unitPoissonTimeChange (fun _ ↦ barLam) s ω) ∘ Prod.fst := rfl
      exact ⟨(hm.comp measurable_fst).aemeasurable, by
        rw [hcomp, ← Measure.map_map hm measurable_fst, hmp1.map_eq,
          (hbase.hasLaw_sub hs hst).map_eq]⟩
  have hZ_law : ∀ k, HasLaw (Z k) jump P' := fun k ↦
    ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable, by
      rw [show Z k = Function.eval k ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_snd, hmp2.map_eq,
        (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ jump) k).map_eq]⟩
  have hZ_ind : iIndepFun Z P' :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hZ_law measurable_snd.aemeasurable).mpr
      ⟨measurable_snd.aemeasurable, hmp2.map_eq⟩
  exact ⟨Measure (ℝ × ℝ) × (ℕ → ℤ × ℤ), inferInstance, P', N, Z, hN, hZ_ind, hZ_law,
    fun t ht ↦ (indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable).comp
      (hbase.measurable_eval ht) measurable_id⟩

end HomogeneousRates

end Proposition21

end Papers.arxiv_2510_12531
