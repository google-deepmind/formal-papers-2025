module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Shreyas Sundaram, Mahsa
   Ghasemi, "Robust Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2502.14738 (v2), https://arxiv.org/abs/2502.14738. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14738.MaxPenaltyRatios
public import PaperLib.Optimization.SubmodularityRatio.Resilient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Greedy Algorithm and Approximation Guarantees for R-MPIS

This module formalizes Algorithm 1 and Theorem 2 for the Robust Minimum Penalty Information Set
Selection (R-MPIS)
problem from Section 3.2 of:

* Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi, *"Robust Information Selection for
  Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2`.

## Source Correspondence

* Section 3.2, Algorithm 1: stage-one cardinality `rmpisStageOneCard`,
  two-stage trajectory predicate `IsRmpisAlg1Run`, canonical output `rmpisRobustGreedySet`, and
  exact cardinality `= K` when `Nat.ceil (β * A) ≤ K ≤ D.card`.
* Section 3.2, Theorem 2: exact-stage-count guarantees
  `IsRmpisAlg1Run.approx`, `thm_main_thm`, `thm_main_thm_globalSubmodularityRatio`,
  `thm_main_thm_worstCase`, and `thm_main_thm_opt`; exact-division display corollary
  `thm_main_thm_of_exact_mul`; and closed-form penalty-parameter bound `thm_main_thm_closed_form`
  composing Lemma 1, Lemma 2, and Proposition 1 via `Optimization.obliviousGreedyFactor_mono`.

## Formalization Notes Summary

Theorem 2 in `arXiv:2502.14738v2` rewrites the Bogunovic–Zhao–Cevher
(2018) stage-count ratio $(K - \lceil \beta A \rceil) / (K - A)$ as $(1 - \beta c) / (1 - c)$ for
any $c \in (0, 1)$ with $A = \lceil c K \rceil$. When $c K < \lceil c K \rceil$ (or $\beta A$ is
non-integral), $(1 - \beta c) / (1 - c)$ exceeds $(K - \lceil \beta A \rceil) / (K - A)$ and can
overestimate worst-case utility: `counterexample_thm_main_thm_ceil_exponent` constructs a
12-hypothesis, 17-sensor `ObservationModel` and unique-row-penalty `IsPenaltyMatrix` (`K = 9`,
`A = 1`, `β = 17 / 2`, `c = 1 / 1000` with `A = ⌈c K⌉`) on which the unrounded display inequality
fails strictly at a global R-MPIS optimizer. Retaining $(K - \lceil \beta A \rceil) / (K - A)$
gives `thm_main_thm`, while exact `(A : ℝ) = c * K` and `(⌈β A⌉ : ℝ) = β * A` recovers the
display formula in `thm_main_thm_of_exact_mul`. Moreover, whereas Section 3.2 treats $\kappa < 1$
as needed for non-trivial bounds, $\kappa = 1$ holds unconditionally for `rmpisObjective`
(`bipartiteSubadditivityRatio_rmpisObjective_eq_one`).

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_14738

open scoped BigOperators

/-! ### 1. Robust Greedy Algorithm for R-MPIS -/

section Algorithm1

/-- Stage-one oblivious singleton-selection budget `⌈β A⌉` for the R-MPIS robust greedy
algorithm. -/
noncomputable def rmpisStageOneCard (β : ℝ) (A : ℕ) : ℕ := Nat.ceil (β * (A : ℝ))

theorem rmpisStageOneCard_def :
    rmpisStageOneCard = fun (β : ℝ) (A : ℕ) ↦ Nat.ceil (β * (A : ℝ)) := by rfl

@[simp]
theorem rmpisStageOneCard_apply (β : ℝ) (A : ℕ) :
    rmpisStageOneCard β A = Nat.ceil (β * (A : ℝ)) := by rfl

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
  [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]

/-- Relational trajectory predicate for the two-stage R-MPIS robust greedy algorithm on
`rmpisObjective M Xi` over ground set `D` with budgets `K`, `A` and hyperparameter `β`. -/
def IsRmpisAlg1Run (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (D : Finset ι) (K A : ℕ)
    (β : ℝ) (S₀ : Finset ι) (seq₁ : ℕ → Finset ι) (S₁ I : Finset ι) : Prop :=
  Optimization.IsObliviousGreedyRun (rmpisObjective M Xi) D K (rmpisStageOneCard β A) S₀ seq₁ S₁ I

theorem isRmpisAlg1Run_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (D : Finset ι)
    (K A : ℕ) (β : ℝ) (S₀ : Finset ι) (seq₁ : ℕ → Finset ι) (S₁ I : Finset ι) :
    IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I =
      Optimization.IsObliviousGreedyRun (rmpisObjective M Xi) D K (rmpisStageOneCard β A)
        S₀ seq₁ S₁ I := by rfl

@[simp]
theorem isRmpisAlg1Run_iff {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ} {D S₀ S₁ I : Finset ι}
    {K A : ℕ} {β : ℝ} {seq₁ : ℕ → Finset ι} :
    IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I ↔
      Optimization.IsObliviousGreedyRun (rmpisObjective M Xi) D K (rmpisStageOneCard β A)
        S₀ seq₁ S₁ I := by rfl

/-- Every output `I` of `IsRmpisAlg1Run` is a subset of the ground set `D`. -/
theorem IsRmpisAlg1Run.subset {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D S₀ S₁ I : Finset ι} {K A : ℕ} {β : ℝ} {seq₁ : ℕ → Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I) : I ⊆ D :=
  (isRmpisAlg1Run_iff.mp hrun).subset

/-- When `⌈β A⌉ ≤ K`, every output `I` of `IsRmpisAlg1Run` has cardinality at most `K`. -/
theorem IsRmpisAlg1Run.card_le {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D S₀ S₁ I : Finset ι} {K A : ℕ} {β : ℝ} {seq₁ : ℕ → Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I) (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) :
    I.card ≤ K := by
  have hrun' := isRmpisAlg1Run_iff.mp hrun
  rw [rmpisStageOneCard_apply] at hrun'
  exact hrun'.card_le hceil

/-- When `⌈β A⌉ ≤ K` and `K ≤ D.card`, every output `I` of `IsRmpisAlg1Run` has exact
cardinality `K`. -/
theorem IsRmpisAlg1Run.card_eq {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ}
    {D S₀ S₁ I : Finset ι} {K A : ℕ} {β : ℝ} {seq₁ : ℕ → Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I)
    (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) (hKD : K ≤ D.card) : I.card = K := by
  rcases Optimization.isObliviousGreedyRun_iff.mp (isRmpisAlg1Run_iff.mp hrun) with ⟨h1, h2, h3⟩
  have h1' := Optimization.isTopSingletonSet_iff.mp h1
  rw [h3]
  have hdisj : Disjoint S₀ S₁ :=
    Finset.disjoint_left.mpr fun x hx0 hx1 ↦ (Finset.mem_sdiff.mp (h2.subset hx1)).2 hx0
  rw [Finset.card_union_of_disjoint hdisj, h2.card_eq_min, Finset.card_sdiff_of_subset h1'.1]
  have hS0 : S₀.card = min (rmpisStageOneCard β A) D.card := h1'.2.1
  rw [rmpisStageOneCard_apply] at hS0 ⊢
  omega

/-- Canonical source subset returned by the two-stage R-MPIS robust greedy algorithm on
`rmpisObjective M Xi` over ground set `D`. -/
noncomputable def rmpisRobustGreedySet (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (β : ℝ) : Finset ι :=
  Optimization.obliviousGreedySet (rmpisObjective M Xi) D K (rmpisStageOneCard β A)

theorem rmpisRobustGreedySet_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) :
    rmpisRobustGreedySet M Xi = fun (D : Finset ι) (K A : ℕ) (β : ℝ) ↦
      Optimization.obliviousGreedySet (rmpisObjective M Xi) D K (rmpisStageOneCard β A) := by rfl

@[simp]
theorem rmpisRobustGreedySet_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (β : ℝ) :
    rmpisRobustGreedySet M Xi D K A β =
      Optimization.obliviousGreedySet (rmpisObjective M Xi) D K (Nat.ceil (β * (A : ℝ))) := by rfl

/-- `rmpisRobustGreedySet` is realized by a valid `IsRmpisAlg1Run` trajectory. -/
theorem rmpisRobustGreedySet_isRmpisAlg1Run (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (β : ℝ) :
    IsRmpisAlg1Run M Xi D K A β
      (Optimization.topSingletonSet (fun x ↦ rmpisObjective M Xi {x}) D (rmpisStageOneCard β A))
      (greedyFamilySeq (rmpisObjective M Xi)
        (D \ Optimization.topSingletonSet (fun x ↦ rmpisObjective M Xi {x}) D
          (rmpisStageOneCard β A))
        {S : Finset ι |
          S ⊆ D \ Optimization.topSingletonSet (fun x ↦ rmpisObjective M Xi {x}) D
              (rmpisStageOneCard β A) ∧ S.card ≤ K - rmpisStageOneCard β A})
      (greedyFamilyOut (rmpisObjective M Xi)
        (D \ Optimization.topSingletonSet (fun x ↦ rmpisObjective M Xi {x}) D
          (rmpisStageOneCard β A))
        {S : Finset ι |
          S ⊆ D \ Optimization.topSingletonSet (fun x ↦ rmpisObjective M Xi {x}) D
              (rmpisStageOneCard β A) ∧ S.card ≤ K - rmpisStageOneCard β A})
      (rmpisRobustGreedySet M Xi D K A β) := by
  rw [isRmpisAlg1Run_def, rmpisRobustGreedySet_def]
  exact Optimization.obliviousGreedySet_isObliviousGreedyRun (rmpisObjective M Xi) D K
    (rmpisStageOneCard β A)

/-- `rmpisRobustGreedySet` is contained in the ground set `D`. -/
theorem rmpisRobustGreedySet_subset (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (K A : ℕ) (β : ℝ) : rmpisRobustGreedySet M Xi D K A β ⊆ D :=
  (rmpisRobustGreedySet_isRmpisAlg1Run M Xi D K A β).subset

/-- When `⌈β A⌉ ≤ K`, `rmpisRobustGreedySet` has cardinality at most `K`. -/
theorem card_rmpisRobustGreedySet_le (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) {K A : ℕ} {β : ℝ} (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) :
    (rmpisRobustGreedySet M Xi D K A β).card ≤ K :=
  (rmpisRobustGreedySet_isRmpisAlg1Run M Xi D K A β).card_le hceil

/-- When `⌈β A⌉ ≤ K ≤ D.card`, `rmpisRobustGreedySet` has exact cardinality `K`. -/
theorem card_rmpisRobustGreedySet_eq (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) {K A : ℕ} {β : ℝ} (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) (hKD : K ≤ D.card) :
    (rmpisRobustGreedySet M Xi D K A β).card = K :=
  (rmpisRobustGreedySet_isRmpisAlg1Run M Xi D K A β).card_eq hceil hKD

end Algorithm1

/-! ### 2. Performance Guarantees for R-MPIS Robust Greedy -/

section MainTheorem

/-- Trajectory-level R-MPIS post-attack approximation guarantee for any valid `IsRmpisAlg1Run`
against any budget-feasible benchmark `I_star ⊆ D` (`|I_star| ≤ K`) and worst-case removal
`I'_star`. -/
theorem IsRmpisAlg1Run.approx {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    {M : ObservationModel Θ ι O} {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hceil : Nat.ceil (β * (A : ℝ)) ≤ K)
    {S₀ : Finset ι} {seq₁ : ℕ → Finset ι} {S₁ I : Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I)
    {I' I_star I'_star : Finset ι} (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I_star \ B)) :
    Optimization.obliviousGreedyFactor
        (submodularityRatio (rmpisObjective M Xi) D (K - A))
        (Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D)
        (Optimization.invGenCurvature (rmpisObjective M Xi) D)
        (Optimization.superadditivityRatio (rmpisObjective M Xi) D)
        β K A (Nat.ceil (β * (A : ℝ))) *
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I \ I') := by
  have hm₀_low : (A : ℝ) + (β - 1) * (A : ℝ) ≤ (Nat.ceil (β * (A : ℝ)) : ℝ) := by
    rw [show (A : ℝ) + (β - 1) * (A : ℝ) = β * (A : ℝ) by ring]
    exact Nat.le_ceil (β * (A : ℝ))
  have hrun' := isRmpisAlg1Run_iff.mp hrun
  rw [rmpisStageOneCard_apply] at hrun'
  exact hrun'.approx (monotone_rmpisObjective M Xi) (rmpisObjective_nonneg M hXi ∅)
    hAK hβ hm₀_low hceil hI'sub hI'card hIstar_sub hIstar_card hI'star_min

/-- Exact-stage-count performance guarantee for `rmpisRobustGreedySet`: for `A < K`, `1 ≤ β`,
and `⌈β A⌉ ≤ K`, the post-attack utility under any removal `I' ⊆ I` (`|I'| ≤ A`) achieves at
least `obliviousGreedyFactor` times `rmpisObjective M Xi (I_star \ I'_star)` for any feasible
benchmark `I_star ⊆ D` (`|I_star| ≤ K`) and worst-case attack `I'_star`. -/
theorem thm_main_thm {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) {I' I_star I'_star : Finset ι}
    (hI'sub : I' ⊆ rmpisRobustGreedySet M Xi D K A β) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I_star \ B)) :
    Optimization.obliviousGreedyFactor
        (submodularityRatio (rmpisObjective M Xi) D (K - A))
        (Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D)
        (Optimization.invGenCurvature (rmpisObjective M Xi) D)
        (Optimization.superadditivityRatio (rmpisObjective M Xi) D)
        β K A (Nat.ceil (β * (A : ℝ))) *
      rmpisObjective M Xi (I_star \ I'_star) ≤
        rmpisObjective M Xi (rmpisRobustGreedySet M Xi D K A β \ I') :=
  (rmpisRobustGreedySet_isRmpisAlg1Run M Xi D K A β).approx hXi hAK hβ hceil
    hI'sub hI'card hIstar_sub hIstar_card hI'star_min

/-- Specialization of `IsRmpisAlg1Run.approx` replacing `(D, K - A)`-parameterized
`submodularityRatio` with the parameter-free `globalSubmodularityRatio (rmpisObjective M Xi)`. -/
theorem thm_main_thm_globalSubmodularityRatio {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hceil : Nat.ceil (β * (A : ℝ)) ≤ K)
    {S₀ : Finset ι} {seq₁ : ℕ → Finset ι} {S₁ I I' I_star I'_star : Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I)
    (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I_star \ B)) :
    Optimization.obliviousGreedyFactor
        (globalSubmodularityRatio (rmpisObjective M Xi))
        (Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D)
        (Optimization.invGenCurvature (rmpisObjective M Xi) D)
        (Optimization.superadditivityRatio (rmpisObjective M Xi) D)
        β K A (Nat.ceil (β * (A : ℝ))) *
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I \ I') := by
  have hmono := monotone_rmpisObjective M Xi
  have hnn : ∀ S ⊆ D, 0 ≤ rmpisObjective M Xi S := fun S _ ↦ rmpisObjective_nonneg M hXi S
  have hfac := Optimization.obliviousGreedyFactor_mono (remark_submodularityRatio hmono).1.1
    (globalSubmodularityRatio_le_submodularityRatio (rmpisObjective M Xi) D (K - A))
    (Optimization.bipartiteSubadditivityRatio_nonneg hnn) le_rfl le_rfl
    (Optimization.invGenCurvature_le_one hmono D)
    (Optimization.superadditivityRatio_nonneg hnn) le_rfl hβ
    (K := K) (A := A) (m₀ := Nat.ceil (β * (A : ℝ)))
  exact (mul_le_mul_of_nonneg_right hfac (rmpisObjective_nonneg M hXi (I_star \ I'_star))).trans
    (hrun.approx hXi hAK hβ hceil hI'sub hI'card hIstar_sub hIstar_card hI'star_min)

/-- Worst-case utility form of the R-MPIS robust greedy guarantee on `worstCaseRmpisUtility`. -/
theorem thm_main_thm_worstCase {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β)
    (hceil : Nat.ceil (β * (A : ℝ)) ≤ K)
    {S₀ : Finset ι} {seq₁ : ℕ → Finset ι} {S₁ I I_star : Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K) :
    Optimization.obliviousGreedyFactor
        (submodularityRatio (rmpisObjective M Xi) D (K - A))
        (Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D)
        (Optimization.invGenCurvature (rmpisObjective M Xi) D)
        (Optimization.superadditivityRatio (rmpisObjective M Xi) D)
        β K A (Nat.ceil (β * (A : ℝ))) *
      worstCaseRmpisUtility M Xi A I_star ≤ worstCaseRmpisUtility M Xi A I := by
  obtain ⟨I'_star, _, hmin_eq⟩ := Finset.exists_mem_eq_inf' (attackSubsets_nonempty A I_star)
    (fun B ↦ rmpisObjective M Xi (I_star \ B))
  rw [worstCaseRmpisUtility_apply M Xi A I_star, hmin_eq, worstCaseRmpisUtility_apply M Xi A I]
  refine Finset.le_inf' (attackSubsets_nonempty A I) _ fun I' hI' ↦ ?_
  rcases mem_attackSubsets_iff.mp hI' with ⟨hI'sub, hI'card⟩
  exact hrun.approx hXi hAK hβ hceil hI'sub hI'card hIstar_sub hIstar_card fun B hBs hBc ↦
    hmin_eq ▸ Finset.inf'_le (fun J' ↦ rmpisObjective M Xi (I_star \ J'))
      (mem_attackSubsets_iff.mpr ⟨hBs, hBc⟩)

/-- Optimal-pair specialization of the R-MPIS robust greedy guarantee for any outer-level min-max
optimizer `IsRmpisMinMaxOpt M Xi D K A I_star` and inner-level worst-case penalty maximizer
`I'_star`, including `I ⊆ D` and `I.card = K` when `K ≤ D.card` (with `κ = 1` unconditionally). -/
theorem thm_main_thm_opt {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} {β : ℝ} (hAK : A < K) (hKD : K ≤ D.card)
    (hβ : 1 < β) (hceil : Nat.ceil (β * (A : ℝ)) ≤ K) {I' I_star I'_star : Finset ι}
    (hOpt : IsRmpisMinMaxOpt M Xi D K A I_star)
    (hI'_star : I'_star ∈ attackSubsets A I_star ∧
      ∀ J' ∈ attackSubsets A I_star,
        rmpisPenaltySum M Xi (I_star \ J') ≤ rmpisPenaltySum M Xi (I_star \ I'_star))
    (hI' : I' ∈ attackSubsets A (rmpisRobustGreedySet M Xi D K A β)) :
    let I := rmpisRobustGreedySet M Xi D K A β
    I ⊆ D ∧ I.card = K ∧
      Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D = 1 ∧
      Optimization.obliviousGreedyFactor
          (submodularityRatio (rmpisObjective M Xi) D (K - A)) 1
          (Optimization.invGenCurvature (rmpisObjective M Xi) D)
          (Optimization.superadditivityRatio (rmpisObjective M Xi) D)
          β K A (Nat.ceil (β * (A : ℝ))) *
        rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I \ I') := by
  intro I
  rcases mem_budgetSubsets_iff.mp ((isRmpisMinMaxOpt_iff M Xi D K A I_star).mp hOpt).1 with
    ⟨hIstar_sub, hIstar_card⟩
  have hmin := ((rmpisAttack_max_iff_min M Xi A I_star I'_star).mp hI'_star).2
  rcases mem_attackSubsets_iff.mp hI' with ⟨hI'sub, hI'card⟩
  have hκ := bipartiteSubadditivityRatio_rmpisObjective_eq_one M hXi D
  refine ⟨rmpisRobustGreedySet_subset M Xi D K A β,
    card_rmpisRobustGreedySet_eq M Xi D hceil hKD, hκ, hκ ▸ ?_⟩
  exact thm_main_thm M hXi hAK hβ.le hceil hI'sub hI'card hIstar_sub hIstar_card
    fun B hBsub hBcard ↦ hmin B (mem_attackSubsets_iff.mpr ⟨hBsub, hBcard⟩)

/-- Exact-division corollary recovering the literal `(1 - β * c) / (1 - c)` exponential formula
whenever `(A : ℝ) = c * (K : ℝ)` and `(Nat.ceil (β * (A : ℝ)) : ℝ) = β * (A : ℝ)` hold without
ceiling rounding (`0 < K`, `c ∈ Set.Ioo 0 1`). -/
theorem thm_main_thm_of_exact_mul {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    {D : Finset ι} {K A : ℕ} {β c : ℝ} (hK : 0 < K) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hA : (A : ℝ) = c * (K : ℝ)) (hβ : 1 ≤ β) (hceil : Nat.ceil (β * (A : ℝ)) ≤ K)
    (hm₀_exact : (Nat.ceil (β * (A : ℝ)) : ℝ) = β * (A : ℝ))
    {S₀ : Finset ι} {seq₁ : ℕ → Finset ι} {S₁ I I' I_star I'_star : Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I)
    (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I_star \ B)) :
    let γ := submodularityRatio (rmpisObjective M Xi) D (K - A)
    let κ := Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D
    let α := Optimization.invGenCurvature (rmpisObjective M Xi) D
    let ν := Optimization.superadditivityRatio (rmpisObjective M Xi) D
    let P := (β - 1) * ν * (1 - α) / (1 + (β - 1) * ν * (1 - α))
    let E := 1 - Real.exp (-γ * ((1 - β * c) / (1 - c)))
    (κ * P * E / (1 + P * E)) * rmpisObjective M Xi (I_star \ I'_star) ≤
      rmpisObjective M Xi (I \ I') := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hAK : A < K := Nat.cast_lt.mp (by rw [hA]; nlinarith [hc.2])
  have hbase := hrun.approx hXi hAK hβ hceil hI'sub hI'card hIstar_sub hIstar_card hI'star_min
  have hdiv := Optimization.sub_div_sub_eq_of_exact_mul hK hc.2 hA hm₀_exact hceil hAK.le
  intro γ κ α ν P E
  have hexp_eq : -γ * ((K - Nat.ceil (β * (A : ℝ)) : ℕ) : ℝ) / ((K - A : ℕ) : ℝ) =
      -γ * ((1 - β * c) / (1 - c)) := by rw [mul_div_assoc, hdiv]
  have hfac : Optimization.obliviousGreedyFactor γ κ α ν β K A (Nat.ceil (β * (A : ℝ))) =
      κ * P * E / (1 + P * E) := by
    rw [Optimization.obliviousGreedyFactor_def, Optimization.obliviousBalanceProb_def, hexp_eq]
    dsimp only [P, E]; ring
  rwa [← hfac]

/-- Monotonicity comparison bounding the closed-form penalty-parameter `obliviousGreedyFactor`
by the exact R-MPIS `obliviousGreedyFactor`. -/
theorem closedForm_obliviousGreedyFactor_le {Θ ι : Type*} {O : ι → Type*} [Fintype Θ]
    [Nonempty Θ] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (huniq : HasUniquePenalties Xi) {D : Finset ι} (hD : D.Nonempty)
    (hact : ∀ θ_p : Θ, ∀ S ⊆ D, ∀ V ⊆ D, ∀ i ∈ S \ V,
      classUtility M Xi θ_p (S ∪ V) ≠ classUtility M Xi θ_p ((S \ {i}) ∪ V) →
      classUtility M Xi θ_p S ≠ classUtility M Xi θ_p (S \ {i}))
    {K A m₀ : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β) :
    Optimization.obliviousGreedyFactor
        (Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ classSubmodBound Xi θ_p))
        (Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ min 1 (classBipartiteBound Xi θ_p)))
        (Finset.univ.sup' Finset.univ_nonempty (fun θ_p ↦ classInvCurvBound Xi θ_p))
        (Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ classSuperaddBound D Xi θ_p))
        β K A m₀ ≤
      Optimization.obliviousGreedyFactor
        (submodularityRatio (rmpisObjective M Xi) D (K - A))
        (Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D)
        (Optimization.invGenCurvature (rmpisObjective M Xi) D)
        (Optimization.superadditivityRatio (rmpisObjective M Xi) D) β K A m₀ := by
  apply Optimization.obliviousGreedyFactor_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hβ
  · exact Finset.le_inf' Finset.univ_nonempty _ fun θ_p _ ↦
      (classSubmodBound_mem_Ioc hXi huniq θ_p).1.le
  · exact (Finset.le_inf' Finset.univ_nonempty _ fun θ_p _ ↦
      (Finset.inf'_le _ (Finset.mem_univ θ_p)).trans
        (lma_approx_submod M hXi huniq θ_p D (K - A))).trans
      (prop_overall_submodularityRatio M Xi D (by omega : 1 ≤ K - A))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun θ_p _ ↦ le_min zero_le_one ?_
    have hneΘ : (Finset.univ : Finset Θ).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
    have hsup1 : Finset.univ.sup' hneΘ (Xi θ_p) ≤ 1 :=
      Finset.sup'_le _ _ fun j _ ↦ hXi.entry_le_one θ_p j
    rw [classBipartiteBound_def]
    simp only [hneΘ, ↓reduceDIte, univ_inf'_penalty_eq_zero hXi θ_p hneΘ, sub_zero, div_one]
    linarith
  · exact (Finset.le_inf' Finset.univ_nonempty _ fun θ_p _ ↦
      (Finset.inf'_le _ (Finset.mem_univ θ_p)).trans (lma_ratios_bipartite M hXi θ_p D)).trans
      (prop_overall_bipartite M hXi D)
  · exact (prop_overall_invGenCurvature M Xi D).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun θ_p _ ↦
        (lma_ratios_invGenCurvature M hXi huniq θ_p D (hact θ_p)).trans
          (Finset.le_sup' _ (Finset.mem_univ θ_p)))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun θ_p _ ↦ ?_
    rw [classInvCurvBound_def, ← classSubmodBound_def]
    linarith [(classSubmodBound_mem_Ioc hXi huniq θ_p).1]
  · refine Finset.le_inf' Finset.univ_nonempty _ fun θ_p _ ↦ ?_
    have hneΘ : (Finset.univ : Finset Θ).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
    have hsup1 : Finset.univ.sup' hneΘ (Xi θ_p) ≤ 1 :=
      Finset.sup'_le _ _ fun j _ ↦ hXi.entry_le_one θ_p j
    rw [classSuperaddBound_def]
    simp only [hneΘ, ↓reduceDIte, univ_inf'_penalty_eq_zero hXi θ_p hneΘ, sub_zero, mul_one]
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact (Finset.le_inf' Finset.univ_nonempty _ fun θ_p _ ↦
      (Finset.inf'_le _ (Finset.mem_univ θ_p)).trans
        (lma_ratios_superadditivity M hXi θ_p hD)).trans
      (prop_overall_superadditivity M hXi D)

/-- End-to-end closed-form penalty-parameter guarantee composing the R-MPIS robust greedy bound
with the per-hypothesis and aggregate submodularity, curvature, superadditivity, and bipartite
subadditivity bounds via `Optimization.obliviousGreedyFactor_mono`. -/
theorem thm_main_thm_closed_form {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [Nonempty Θ]
    [Finite ι] [DecidableEq ι] [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]
    [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi)
    (huniq : HasUniquePenalties Xi) {D : Finset ι} (hD : D.Nonempty)
    (hact : ∀ θ_p : Θ, ∀ S ⊆ D, ∀ V ⊆ D, ∀ i ∈ S \ V,
      classUtility M Xi θ_p (S ∪ V) ≠ classUtility M Xi θ_p ((S \ {i}) ∪ V) →
      classUtility M Xi θ_p S ≠ classUtility M Xi θ_p (S \ {i}))
    {K A : ℕ} {β : ℝ} (hAK : A < K) (hβ : 1 ≤ β) (hceil : Nat.ceil (β * (A : ℝ)) ≤ K)
    {S₀ : Finset ι} {seq₁ : ℕ → Finset ι} {S₁ I I' I_star I'_star : Finset ι}
    (hrun : IsRmpisAlg1Run M Xi D K A β S₀ seq₁ S₁ I)
    (hI'sub : I' ⊆ I) (hI'card : I'.card ≤ A)
    (hIstar_sub : I_star ⊆ D) (hIstar_card : I_star.card ≤ K)
    (hI'star_min : ∀ B ⊆ I_star, B.card ≤ A →
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I_star \ B)) :
    let γ_lb := Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ classSubmodBound Xi θ_p)
    let κ_lb := Finset.univ.inf' Finset.univ_nonempty
      (fun θ_p ↦ min 1 (classBipartiteBound Xi θ_p))
    let α_ub := Finset.univ.sup' Finset.univ_nonempty (fun θ_p ↦ classInvCurvBound Xi θ_p)
    let ν_lb := Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ classSuperaddBound D Xi θ_p)
    Optimization.obliviousGreedyFactor γ_lb κ_lb α_ub ν_lb β K A (Nat.ceil (β * (A : ℝ))) *
      rmpisObjective M Xi (I_star \ I'_star) ≤ rmpisObjective M Xi (I \ I') := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro γ_lb κ_lb α_ub ν_lb
  have hfac_le := closedForm_obliviousGreedyFactor_le M hXi huniq hD hact hAK hβ
    (m₀ := Nat.ceil (β * (A : ℝ)))
  exact (mul_le_mul_of_nonneg_right hfac_le
    (rmpisObjective_nonneg M hXi (I_star \ I'_star))).trans
    (hrun.approx hXi hAK hβ hceil hI'sub hI'card hIstar_sub hIstar_card hI'star_min)

end MainTheorem

/-! ### 3. Counterexample to Unrounded `A = ⌈c K⌉` Exponent -/

section CeilExponentCounterexample

private def ceilTopCol (p : Fin 12) : Fin 12 := if p.val = 11 then 10 else 11
private def ceilOtherCols (p : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter fun j : Fin 12 ↦ j ≠ p ∧ j ≠ ceilTopCol p
private def ceilOtherSum (p : Fin 12) : ℕ := ∑ k ∈ ceilOtherCols p, (k.val + 1)
private def ceilScale (p : Fin 12) : ℕ := if p.val = 0 then 10000000 else 100000
private def ceilNum (p j : Fin 12) : ℕ :=
  if j = p then 0 else if j = ceilTopCol p then ceilScale p - ceilOtherSum p else j.val + 1

private noncomputable def ceilPenalty : Matrix (Fin 12) (Fin 12) ℝ :=
  fun p j ↦ (ceilNum p j : ℝ) / (ceilScale p : ℝ)

private def ceilSensorTarget (i : Fin 17) : Fin 12 :=
  if hi : i.val < 9 then 0 else ⟨i.val - 8, by omega⟩

private noncomputable def ceilLik (i : Fin 17) (θ : Fin 12) (o : Fin 2) : ℝ :=
  if θ = ceilSensorTarget i then (if o.val = 0 then 1 / 4 else 3 / 4) else 1 / 2

private noncomputable def ceilObsModel : ObservationModel (Fin 12) (Fin 17) (fun _ ↦ Fin 2) where
  lik := ceilLik
  lik_pos i θ o := by dsimp only [ceilLik]; split_ifs <;> norm_num
  sum_lik_eq_one i θ := by
    rw [Fin.sum_univ_two]; simp only [ceilLik, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    split_ifs <;> norm_num

private lemma ten_le_ceilTopCol_val (p : Fin 12) :
    10 ≤ (ceilTopCol p).val := by revert p; decide
private lemma ceilScale_pos (p : Fin 12) : 0 < ceilScale p := by revert p; decide
private lemma ceilNum_diag (p : Fin 12) : ceilNum p p = 0 := by revert p; decide
private lemma ceilNum_sum (p : Fin 12) : ∑ j : Fin 12, ceilNum p j = ceilScale p := by
  revert p; decide
private lemma ceilNum_le_top (p j : Fin 12) : ceilNum p j ≤ ceilNum p (ceilTopCol p) := by
  revert p j; decide
private lemma ceilNum_top_bounds (p : Fin 12) :
    99 * ceilScale p ≤ 100 * ceilNum p (ceilTopCol p) ∧
      ceilNum p (ceilTopCol p) ≤ ceilScale p := by revert p; decide
private lemma ceilNum_inj (p i j : Fin 12) (hij : i ≠ j) : ceilNum p i ≠ ceilNum p j := by
  revert p i j; decide
private lemma ceilNum_strict_zero (p : Fin 12) (hp : p ≠ 0) :
    ceilNum p (ceilTopCol p) * ceilScale 0 < ceilNum 0 (ceilTopCol 0) * ceilScale p := by
  revert p; decide

private lemma ceilScale_cast_pos (p : Fin 12) : (0 : ℝ) < ceilScale p :=
  Nat.cast_pos.mpr (ceilScale_pos p)

private lemma ceilEntry_le_top (p j : Fin 12) :
    ceilPenalty p j ≤ ceilPenalty p (ceilTopCol p) :=
  div_le_div_of_nonneg_right (by exact_mod_cast ceilNum_le_top p j) (Nat.cast_nonneg _)

private lemma ceilTopWeight_bounds (p : Fin 12) :
    99 / 100 ≤ ceilPenalty p (ceilTopCol p) ∧ ceilPenalty p (ceilTopCol p) ≤ 1 := by
  have h1 : 99 * (ceilScale p : ℝ) ≤ 100 * (ceilNum p (ceilTopCol p) : ℝ) := by
    exact_mod_cast (ceilNum_top_bounds p).1
  have h2 : (ceilNum p (ceilTopCol p) : ℝ) ≤ ceilScale p := by
    exact_mod_cast (ceilNum_top_bounds p).2
  exact ⟨(le_div_iff₀ (ceilScale_cast_pos p)).mpr (by linarith),
    (div_le_one (ceilScale_cast_pos p)).mpr h2⟩

private lemma ceilTopWeight_strict_zero {p : Fin 12} (hp : p ≠ 0) :
    ceilPenalty p (ceilTopCol p) < ceilPenalty 0 (ceilTopCol 0) := by
  rw [ceilPenalty, ceilPenalty, div_lt_div_iff₀ (ceilScale_cast_pos p) (ceilScale_cast_pos 0)]
  exact_mod_cast ceilNum_strict_zero p hp

private lemma isPenaltyMatrix_ceilPenalty : IsPenaltyMatrix ceilPenalty := by
  rw [isPenaltyMatrix_iff]
  refine ⟨fun p j ↦ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (ceilEntry_le_top p j).trans (ceilTopWeight_bounds p).2⟩, fun p ↦ ?_,
    fun p ↦ by simp [ceilPenalty, ceilNum_diag]⟩
  simp only [ceilPenalty, ← Finset.sum_div, ← Nat.cast_sum, ceilNum_sum,
    div_self (ceilScale_cast_pos p).ne']

private lemma hasUniquePenalties_ceilPenalty : HasUniquePenalties ceilPenalty := by
  rw [hasUniquePenalties_iff]; intro p i j hij heq
  exact ceilNum_inj p i j hij
    (by exact_mod_cast (div_left_inj₀ (ceilScale_cast_pos p).ne').mp heq)

private def ceilTargetSensors (p : Fin 12) : Finset (Fin 17) :=
  Finset.univ.filter fun i : Fin 17 ↦ ceilSensorTarget i = p

private lemma ceilSensorTarget_val_le_eight (i : Fin 17) :
    (ceilSensorTarget i).val ≤ 8 := by revert i; decide
private lemma card_ceilTargetSensors_zero : (ceilTargetSensors 0).card = 9 := by decide
private lemma ceilSensorTarget_inj_off_zero {i₁ i₂ : Fin 17} (h1 : i₁ ∉ ceilTargetSensors 0)
    (h2 : i₂ ∉ ceilTargetSensors 0) (heq : ceilSensorTarget i₁ = ceilSensorTarget i₂) :
    i₁ = i₂ := by revert i₁ i₂; decide

private lemma mem_obsEquivSet_ceil_singleton (p q : Fin 12) (i : Fin 17) :
    q ∈ ceilObsModel.obsEquivSet p {i} ↔ (q = ceilSensorTarget i ↔ p = ceilSensorTarget i) := by
  rw [ceilObsModel.mem_obsEquivSet_singleton_iff]; constructor
  · intro h; have h0 := h 0; change ceilLik i q 0 = ceilLik i p 0 at h0
    simp only [ceilLik, Fin.val_zero, ↓reduceIte] at h0
    split_ifs at h0 with hq hp hp <;> norm_num at h0
    · exact ⟨fun _ ↦ hp, fun _ ↦ hq⟩
    · exact ⟨fun h' ↦ absurd h' hq, fun h' ↦ absurd h' hp⟩
  · intro hiff o; change ceilLik i q o = ceilLik i p o
    by_cases hp : p = ceilSensorTarget i
    · simp only [ceilLik, hp, hiff.mpr hp]
    · have hq : q ≠ ceilSensorTarget i := fun hq ↦ hp (hiff.mp hq)
      simp only [ceilLik, hp, hq, ↓reduceIte]

private lemma classUtility_ceil_eq (p : Fin 12) (S : Finset (Fin 17)) :
    classUtility ceilObsModel ceilPenalty p S = (1 - ceilPenalty p (ceilTopCol p)) +
      ceilPenalty p (ceilTopCol p) * (if (S ∩ ceilTargetSensors p).Nonempty then 1 else 0) := by
  by_cases hne : (S ∩ ceilTargetSensors p).Nonempty
  · have ⟨i, hi⟩ := hne; rcases Finset.mem_inter.mp hi with ⟨hiS, hiT⟩
    have hip : ceilSensorTarget i = p := (Finset.mem_filter.mp hiT).2
    have hobs : ceilObsModel.obsEquivSet p S = {p} := by
      ext q; simp only [Finset.mem_singleton]
      refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ ceilObsModel.self_mem_obsEquivSet p S⟩
      have hqi := (ceilObsModel.mem_obsEquivSet_iff_forall_mem p q S).mp hq i hiS
      exact ((mem_obsEquivSet_ceil_singleton p q i).mp hqi).mpr hip.symm |>.trans hip
    simp only [hne, ↓reduceIte, classUtility_apply, maxMisclassPenalty_apply, hobs,
      Finset.sup'_singleton, isPenaltyMatrix_ceilPenalty.diag_eq_zero]; ring
  · have htop_mem : ceilTopCol p ∈ ceilObsModel.obsEquivSet p S := by
      rw [ceilObsModel.mem_obsEquivSet_iff_forall_mem]; intro i hiS
      rw [mem_obsEquivSet_ceil_singleton]
      have htop_ne : ceilTopCol p ≠ ceilSensorTarget i := fun heq ↦ by
        have := ten_le_ceilTopCol_val p; have := ceilSensorTarget_val_le_eight i; omega
      have hnot : ceilSensorTarget i ≠ p := fun heq ↦
        hne ⟨i, Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩⟩⟩
      exact ⟨fun h ↦ absurd h htop_ne, fun h ↦ absurd h hnot.symm⟩
    have hmax : maxMisclassPenalty ceilObsModel ceilPenalty p S =
        ceilPenalty p (ceilTopCol p) := by
      rw [maxMisclassPenalty_apply]
      exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ceilEntry_le_top p j)
        (Finset.le_sup' (fun j ↦ ceilPenalty p j) htop_mem)
    simp only [hne, ↓reduceIte, classUtility_apply, hmax]; ring

private lemma isSubmodular_nonempty_inter {E : Type*} [DecidableEq E] (T : Finset E) :
    TauCeti.IsSubmodular (fun S : Finset E ↦ if (S ∩ T).Nonempty then (1 : ℝ) else 0) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  change (if ((A ∪ B) ∩ T).Nonempty then (1 : ℝ) else 0) +
      (if ((A ∩ B) ∩ T).Nonempty then (1 : ℝ) else 0) ≤
    (if (A ∩ T).Nonempty then (1 : ℝ) else 0) + (if (B ∩ T).Nonempty then (1 : ℝ) else 0)
  have hAB_l : ¬ (A ∩ T).Nonempty → ¬ ((A ∩ B) ∩ T).Nonempty := fun hA ⟨x, hx⟩ ↦
    hA ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
      (Finset.mem_inter.mp hx).2⟩⟩
  have hAB_r : ¬ (B ∩ T).Nonempty → ¬ ((A ∩ B) ∩ T).Nonempty := fun hB ⟨x, hx⟩ ↦
    hB ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
      (Finset.mem_inter.mp hx).2⟩⟩
  by_cases hA : (A ∩ T).Nonempty <;> by_cases hB : (B ∩ T).Nonempty
  · simp only [hA, hB, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hA, hB, hAB_r hB, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hA, hB, hAB_l hA, ↓reduceIte]; split_ifs <;> norm_num
  · have hU : ¬ ((A ∪ B) ∩ T).Nonempty := fun ⟨x, hx⟩ ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
      exact (Finset.mem_union.mp hxU).elim (fun hxA ↦ hA ⟨x, Finset.mem_inter.mpr ⟨hxA, hxT⟩⟩)
        (fun hxB ↦ hB ⟨x, Finset.mem_inter.mpr ⟨hxB, hxT⟩⟩)
    simp only [hA, hB, hU, hAB_l hA, ↓reduceIte]; norm_num

private lemma isSubmodular_rmpisObjective_ceil :
    TauCeti.IsSubmodular (rmpisObjective ceilObsModel ceilPenalty) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  change rmpisObjective ceilObsModel ceilPenalty (A ∪ B) +
      rmpisObjective ceilObsModel ceilPenalty (A ∩ B) ≤
    rmpisObjective ceilObsModel ceilPenalty A + rmpisObjective ceilObsModel ceilPenalty B
  simp only [rmpisObjective_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hw0 : 0 ≤ ceilPenalty p (ceilTopCol p) := by linarith [(ceilTopWeight_bounds p).1]
  have hind := (TauCeti.isSubmodular_def _).mp
    (isSubmodular_nonempty_inter (ceilTargetSensors p)) A B
  change classUtility ceilObsModel ceilPenalty p (A ∪ B) +
      classUtility ceilObsModel ceilPenalty p (A ∩ B) ≤
    classUtility ceilObsModel ceilPenalty p A + classUtility ceilObsModel ceilPenalty p B
  simp only [classUtility_ceil_eq p]; linarith [mul_le_mul_of_nonneg_left hind hw0]

private lemma invGenCurvature_eq_zero_of_isSubmodular {E : Type*} [DecidableEq E]
    {g : Finset E → ℝ} (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g) (D : Finset E) :
    Optimization.invGenCurvature g D = 0 := by
  apply le_antisymm _ (Optimization.invGenCurvature_nonneg g D)
  by_cases hne : (Optimization.activeInvCurvatureTriples g D).Nonempty
  · rw [Optimization.invGenCurvature_def]; simp only [hne, ↓reduceDIte, max_le_iff, le_refl,
      true_and]
    refine Finset.sup'_le _ _ fun t ht ↦ ?_
    rcases Optimization.mem_activeInvCurvatureTriples_iff.mp ht with ⟨_, _, hi, hden0⟩
    rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiV⟩
    have hden_pos : 0 < g (t.1 ∪ t.2.1) - g ((t.1 \ {t.2.2}) ∪ t.2.1) :=
      lt_of_le_of_ne
        (sub_nonneg.mpr (hg_mono (Finset.union_subset_union_left Finset.sdiff_subset)))
        (Ne.symm hden0)
    have hi_not : t.2.2 ∉ (t.1 \ {t.2.2}) ∪ t.2.1 := by simp [hiV]
    have hmr := hg_sub.marginalReturn_le_of_subset
      (Finset.subset_union_left : t.1 \ {t.2.2} ⊆ (t.1 \ {t.2.2}) ∪ t.2.1) hi_not
    have hins1 : insert t.2.2 (t.1 \ {t.2.2}) = t.1 := Finset.insert_sdiff_self_of_mem hiS
    have hins2 : insert t.2.2 ((t.1 \ {t.2.2}) ∪ t.2.1) = t.1 ∪ t.2.1 := by
      rw [← Finset.insert_union, hins1]
    rw [marginalReturn_def, marginalReturn_def, hins1, hins2] at hmr
    linarith [(one_le_div hden_pos).mpr hmr]
  · simp [Optimization.invGenCurvature_def, hne]

private noncomputable def ceilBaseConst : ℝ := ∑ p : Fin 12, (1 - ceilPenalty p (ceilTopCol p))

private lemma ceilBaseConst_bounds : 0 ≤ ceilBaseConst ∧ ceilBaseConst ≤ 3 / 25 := by
  refine ⟨Finset.sum_nonneg fun p _ ↦ by linarith [(ceilTopWeight_bounds p).2], ?_⟩
  exact (Finset.sum_le_sum fun p _ ↦
    (by linarith [(ceilTopWeight_bounds p).1] : 1 - ceilPenalty p (ceilTopCol p) ≤ 1 / 100)).trans
    (by norm_num)

private lemma rmpisObjective_ceil_eq (S : Finset (Fin 17)) :
    rmpisObjective ceilObsModel ceilPenalty S = ceilBaseConst +
      (if (S ∩ ceilTargetSensors 0).Nonempty then ceilPenalty 0 (ceilTopCol 0) else 0) +
      ∑ i ∈ S \ ceilTargetSensors 0,
        ceilPenalty (ceilSensorTarget i) (ceilTopCol (ceilSensorTarget i)) := by
  rw [rmpisObjective_apply]; simp only [classUtility_ceil_eq, Finset.sum_add_distrib]
  change ceilBaseConst + ∑ p : Fin 12,
      ceilPenalty p (ceilTopCol p) * (if (S ∩ ceilTargetSensors p).Nonempty then 1 else 0) = _
  rw [add_assoc]; congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 12))]; congr 1
  · split_ifs <;> ring
  · rw [← Finset.sum_filter_of_ne (p := fun p ↦ (S ∩ ceilTargetSensors p).Nonempty)
      fun p _ h0 ↦ by by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at h0; exact h0 rfl]
    symm; refine Finset.sum_bij (fun i _ ↦ ceilSensorTarget i) ?_ ?_ ?_ ?_
    · intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hiS, hi0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun h0 ↦ hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩), Finset.mem_univ _⟩,
        ⟨i, Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩⟩
    · exact fun i₁ hi₁ i₂ hi₂ heq ↦ ceilSensorTarget_inj_off_zero
        (Finset.mem_sdiff.mp hi₁).2 (Finset.mem_sdiff.mp hi₂).2 heq
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_er, i, hi⟩
      rcases Finset.mem_inter.mp hi with ⟨hiS, hiT⟩
      have hip : ceilSensorTarget i = p := (Finset.mem_filter.mp hiT).2
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hiS, fun hi0 ↦ (Finset.mem_erase.mp hp_er).1
        (hip.symm.trans (Finset.mem_filter.mp hi0).2)⟩, hip⟩
    · intro i hi
      have hne : (S ∩ ceilTargetSensors (ceilSensorTarget i)).Nonempty :=
        ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩
      simp [hne]

private lemma rmpisObjective_ceil_singleton_zero {i : Fin 17} (hi : i ∈ ceilTargetSensors 0) :
    rmpisObjective ceilObsModel ceilPenalty {i} =
      ceilBaseConst + ceilPenalty 0 (ceilTopCol 0) := by
  have hne : (({i} : Finset (Fin 17)) ∩ ceilTargetSensors 0).Nonempty :=
    ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hi⟩⟩
  have hsdiff : ({i} : Finset (Fin 17)) \ ceilTargetSensors 0 = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, h⟩; exact h hi
  rw [rmpisObjective_ceil_eq {i}, hsdiff]; simp [hne]

private lemma rmpisObjective_ceil_singleton_other {i : Fin 17} (hi : i ∉ ceilTargetSensors 0) :
    rmpisObjective ceilObsModel ceilPenalty {i} =
      ceilBaseConst + ceilPenalty (ceilSensorTarget i) (ceilTopCol (ceilSensorTarget i)) := by
  have hemp : ¬ (({i} : Finset (Fin 17)) ∩ ceilTargetSensors 0).Nonempty := fun ⟨x, hx⟩ ↦
    hi (Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1 ▸ (Finset.mem_inter.mp hx).2)
  have hsdiff : ({i} : Finset (Fin 17)) \ ceilTargetSensors 0 = {i} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hi⟩⟩
  rw [rmpisObjective_ceil_eq {i}, hsdiff]; simp [hemp]

private lemma one_div_nine_le_superadditivityRatio_ceil :
    1 / 9 ≤ Optimization.superadditivityRatio
      (rmpisObjective ceilObsModel ceilPenalty) Finset.univ := by
  set f := rmpisObjective ceilObsModel ceilPenalty
  have hsum_le : ∀ S : Finset (Fin 17), ∑ i ∈ S, f {i} ≤ 9 * f S := fun S ↦ by
    have hsplit : ∑ i ∈ S, f {i} =
        ∑ i ∈ S \ ceilTargetSensors 0, f {i} + ∑ i ∈ S ∩ ceilTargetSensors 0, f {i} := by
      conv_lhs => rw [← Finset.sdiff_union_inter S (ceilTargetSensors 0)]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter _ _)
    have hpart0 : ∑ i ∈ S ∩ ceilTargetSensors 0, f {i} =
        ((S ∩ ceilTargetSensors 0).card : ℝ) *
          (ceilBaseConst + ceilPenalty 0 (ceilTopCol 0)) := by
      trans ∑ _i ∈ S ∩ ceilTargetSensors 0, (ceilBaseConst + ceilPenalty 0 (ceilTopCol 0))
      · exact Finset.sum_congr rfl fun i hi ↦
          rmpisObjective_ceil_singleton_zero (Finset.mem_inter.mp hi).2
      · simp [nsmul_eq_mul]; ring
    have hpart1 : ∑ i ∈ S \ ceilTargetSensors 0, f {i} =
        ((S \ ceilTargetSensors 0).card : ℝ) * ceilBaseConst +
          ∑ i ∈ S \ ceilTargetSensors 0,
            ceilPenalty (ceilSensorTarget i) (ceilTopCol (ceilSensorTarget i)) := by
      trans ∑ i ∈ S \ ceilTargetSensors 0,
          (ceilBaseConst + ceilPenalty (ceilSensorTarget i) (ceilTopCol (ceilSensorTarget i)))
      · exact Finset.sum_congr rfl fun i hi ↦
          rmpisObjective_ceil_singleton_other (Finset.mem_sdiff.mp hi).2
      · simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hW1_lb : ((S \ ceilTargetSensors 0).card : ℝ) * ceilBaseConst ≤
        8 * ∑ i ∈ S \ ceilTargetSensors 0,
          ceilPenalty (ceilSensorTarget i) (ceilTopCol (ceilSensorTarget i)) := by
      have hc0 := ceilBaseConst_bounds.2
      rw [show ((S \ ceilTargetSensors 0).card : ℝ) * ceilBaseConst =
        ∑ _i ∈ S \ ceilTargetSensors 0, ceilBaseConst by simp [nsmul_eq_mul], Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        linarith [(ceilTopWeight_bounds (ceilSensorTarget i)).1]
    have hc0_nn := ceilBaseConst_bounds.1
    have hw0_nn : 0 ≤ ceilPenalty 0 (ceilTopCol 0) := by linarith [(ceilTopWeight_bounds 0).1]
    rw [hsplit, hpart1, hpart0, show f S = _ from rmpisObjective_ceil_eq S]
    by_cases hne : (S ∩ ceilTargetSensors 0).Nonempty
    · have hcard9 : ((S ∩ ceilTargetSensors 0).card : ℝ) ≤ 9 := by
        have hle := Finset.card_le_card (Finset.inter_subset_right : S ∩ ceilTargetSensors 0 ⊆ _)
        rw [card_ceilTargetSensors_zero] at hle; exact_mod_cast hle
      have hmul9 := mul_le_mul_of_nonneg_right hcard9 (add_nonneg hc0_nn hw0_nn)
      simp only [hne, ↓reduceIte]; linarith
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.not_nonempty_empty, ↓reduceIte,
        Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
  by_cases hne : (Optimization.activeSuperadditivitySets f Finset.univ).Nonempty
  · rw [Optimization.superadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨by norm_num, fun S hS ↦ ?_⟩
    rcases Optimization.mem_activeSuperadditivitySets_iff.mp hS with ⟨_, hsum0⟩
    have hsum_pos : 0 < ∑ i ∈ S, f {i} := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦
        rmpisObjective_nonneg ceilObsModel isPenaltyMatrix_ceilPenalty {i}) (Ne.symm hsum0)
    rw [le_div_iff₀ hsum_pos]; linarith [hsum_le S]
  · simp only [Optimization.superadditivityRatio_def, hne, ↓reduceDIte]; norm_num

private lemma eq_ceilTargetSensors_zero_of_run {S₀ : Finset (Fin 17)}
    {seq₁ : ℕ → Finset (Fin 17)} {S₁ I : Finset (Fin 17)}
    (hrun : IsRmpisAlg1Run ceilObsModel ceilPenalty Finset.univ 9 1 (17 / 2) S₀ seq₁ S₁ I) :
    I = ceilTargetSensors 0 := by
  have hceil9 : Nat.ceil ((17 / 2 : ℝ) * (1 : ℕ)) = 9 := by
    rw [Nat.ceil_eq_iff (by norm_num : 9 ≠ 0)]; norm_num
  rcases Optimization.isObliviousGreedyRun_iff.mp (isRmpisAlg1Run_iff.mp hrun) with ⟨hS0, hS1, hI⟩
  rw [rmpisStageOneCard_apply, hceil9] at hS0 hS1
  have hS1_empty : S₁ = ∅ := Finset.card_eq_zero.mp (by have := hS1.card_eq_min; omega)
  rw [hI, hS1_empty, Finset.union_empty]
  rcases Optimization.isTopSingletonSet_iff.mp hS0 with ⟨_, hcard, hscore⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hsub : S₀ ⊆ ceilTargetSensors 0 := by
    by_contra hnot
    obtain ⟨x, hxS0, hx0⟩ := Finset.not_subset.mp hnot
    have hnot_rev : ¬ ceilTargetSensors 0 ⊆ S₀ := fun hrev ↦
      hnot (Finset.eq_of_subset_of_card_le hrev
        (by rw [card_ceilTargetSensors_zero]; omega)).symm.subset
    obtain ⟨y, hy0, hyS0⟩ := Finset.not_subset.mp hnot_rev
    have hle := hscore x hxS0 y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS0⟩)
    rw [rmpisObjective_ceil_singleton_zero hy0, rmpisObjective_ceil_singleton_other hx0] at hle
    exact (ceilTopWeight_strict_zero
      (fun h0 ↦ hx0 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩))).not_ge (by linarith)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_ceilTargetSensors_zero]; omega)

private lemma exists_worstCase_attack (A : ℕ) (S : Finset (Fin 17)) :
    ∃ B ∈ attackSubsets A S,
      rmpisObjective ceilObsModel ceilPenalty (S \ B) =
        worstCaseRmpisUtility ceilObsModel ceilPenalty A S ∧
      ∀ J' ∈ attackSubsets A S,
        rmpisPenaltySum ceilObsModel ceilPenalty (S \ J') ≤
          rmpisPenaltySum ceilObsModel ceilPenalty (S \ B) := by
  obtain ⟨B, hB_mem, hB_eq⟩ := Finset.exists_mem_eq_inf' (attackSubsets_nonempty A S)
    (fun J' ↦ rmpisObjective ceilObsModel ceilPenalty (S \ J'))
  have hmax := (rmpisAttack_max_iff_min ceilObsModel ceilPenalty A S B).mpr
    ⟨hB_mem, fun J' hJ' ↦ hB_eq ▸ Finset.inf'_le (fun T ↦ rmpisObjective _ _ (S \ T)) hJ'⟩
  exact ⟨B, hB_mem, by rw [worstCaseRmpisUtility_apply, hB_eq], hmax.2⟩

/-- Genuine R-MPIS counterexample witnessing that when `A = Nat.ceil (c * K)` holds with strict
ceiling rounding (`K = 9`, `A = 1`, `β = 17 / 2`, `c = 1 / 1000`), the unrounded exponential
expression `1 - Real.exp (-γ * ((1 - β * c) / (1 - c)))` strictly overestimates the worst-case
post-attack utility of `rmpisRobustGreedySet` against a global R-MPIS optimizer (with both
`submodularityRatio (rmpisObjective M Xi) D (K - A)` and
`globalSubmodularityRatio (rmpisObjective M Xi)` equal to `1`). -/
theorem counterexample_thm_main_thm_ceil_exponent :
    ∃ (M : ObservationModel (Fin 12) (Fin 17) (fun _ ↦ Fin 2)) (Xi : Matrix (Fin 12) (Fin 12) ℝ),
      let D : Finset (Fin 17) := Finset.univ
      let K : ℕ := 9; let A : ℕ := 1; let β : ℝ := 17 / 2; let c : ℝ := 1 / 1000
      let I := rmpisRobustGreedySet M Xi D K A β
      let γ := submodularityRatio (rmpisObjective M Xi) D (K - A)
      let κ := Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D
      let α := Optimization.invGenCurvature (rmpisObjective M Xi) D
      let ν := Optimization.superadditivityRatio (rmpisObjective M Xi) D
      let P := (β - 1) * ν * (1 - α) / (1 + (β - 1) * ν * (1 - α))
      let E := 1 - Real.exp (-γ * ((1 - β * c) / (1 - c)))
      IsPenaltyMatrix Xi ∧ HasUniquePenalties Xi ∧
        A < K ∧ 1 < β ∧ β < (K : ℝ) / (A : ℝ) ∧
        Nat.ceil (β * (A : ℝ)) ≤ K ∧ K ≤ D.card ∧
        c ∈ Set.Ioo (0 : ℝ) 1 ∧ A = Nat.ceil (c * (K : ℝ)) ∧ I.card = K ∧
        globalSubmodularityRatio (rmpisObjective M Xi) = γ ∧
        ∃ I_star I'_star I' : Finset (Fin 17),
          IsRmpisMinMaxOpt M Xi D K A I_star ∧
          (I'_star ∈ attackSubsets A I_star ∧
            ∀ J' ∈ attackSubsets A I_star,
              rmpisPenaltySum M Xi (I_star \ J') ≤ rmpisPenaltySum M Xi (I_star \ I'_star)) ∧
          (I' ∈ attackSubsets A I ∧
            ∀ J' ∈ attackSubsets A I,
              rmpisPenaltySum M Xi (I \ J') ≤ rmpisPenaltySum M Xi (I \ I')) ∧
          rmpisObjective M Xi (I \ I') <
            (κ * P * E / (1 + P * E)) * rmpisObjective M Xi (I_star \ I'_star) := by
  refine ⟨ceilObsModel, ceilPenalty, ?_⟩
  intro D K A β c I γ κ α ν P E
  have hXi := isPenaltyMatrix_ceilPenalty
  have hceil_m0 : Nat.ceil (β * (A : ℝ)) ≤ K := by
    have h9 : Nat.ceil ((17 / 2 : ℝ) * (1 : ℕ)) = 9 := by
      rw [Nat.ceil_eq_iff (by norm_num : 9 ≠ 0)]; norm_num
    dsimp only [β, A, K]; omega
  have hKD : K ≤ D.card := by decide
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [c]; exact ⟨by norm_num, by norm_num⟩
  have hA_ceil : A = Nat.ceil (c * (K : ℝ)) := by
    symm; rw [Nat.ceil_eq_iff (by decide : A ≠ 0)]; dsimp only [A, K, c]; norm_num
  have hI_card : I.card = K :=
    card_rmpisRobustGreedySet_eq ceilObsModel ceilPenalty D hceil_m0 hKD
  obtain ⟨I_star, hIstar_bud, hIstar_max⟩ :=
    Finset.exists_mem_eq_sup' (budgetSubsets_nonempty K D)
      (fun J ↦ worstCaseRmpisUtility ceilObsModel ceilPenalty A J)
  have hOpt_maxmin : IsRmpisMaxMinOpt ceilObsModel ceilPenalty D K A I_star :=
    (isRmpisMaxMinOpt_iff _ _ _ _ _ _).mpr ⟨hIstar_bud, fun J hJ ↦
      hIstar_max ▸ Finset.le_sup' (fun S ↦ worstCaseRmpisUtility _ _ A S) hJ⟩
  have hOpt : IsRmpisMinMaxOpt ceilObsModel ceilPenalty D K A I_star :=
    (isRmpisMinMaxOpt_iff_isRmpisMaxMinOpt _ _ D K A I_star).mpr hOpt_maxmin
  obtain ⟨I'_star, hI'star_mem, hI'star_eq, hI'star_max⟩ := exists_worstCase_attack A I_star
  obtain ⟨I', hI'_mem, hI'_eq, hI'_max⟩ := exists_worstCase_attack A I
  have hI_val_ub : rmpisObjective ceilObsModel ceilPenalty (I \ I') ≤ 28 / 25 := by
    have hI_eq : I = ceilTargetSensors 0 := eq_ceilTargetSensors_zero_of_run
      (rmpisRobustGreedySet_isRmpisAlg1Run ceilObsModel ceilPenalty D K A β)
    have h0_mem : (0 : Fin 17) ∈ I := by rw [hI_eq]; decide
    have h0_att : ({0} : Finset (Fin 17)) ∈ attackSubsets A I :=
      mem_attackSubsets_iff.mpr ⟨Finset.singleton_subset_iff.mpr h0_mem, by decide⟩
    have hle_0 : rmpisObjective ceilObsModel ceilPenalty (I \ I') ≤
        rmpisObjective ceilObsModel ceilPenalty (I \ {0}) := by
      rw [hI'_eq, worstCaseRmpisUtility_apply]
      exact Finset.inf'_le (fun B ↦ rmpisObjective ceilObsModel ceilPenalty (I \ B)) h0_att
    have hsdiff0 : (I \ {0}) \ ceilTargetSensors 0 = ∅ := by
      rw [hI_eq]; ext x; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      exact fun h ↦ h.2 h.1.1
    refine hle_0.trans ?_
    rw [rmpisObjective_ceil_eq (I \ {0}), hsdiff0]; simp only [Finset.sum_empty, add_zero]
    have hc0 := ceilBaseConst_bounds.2; have hw0 := (ceilTopWeight_bounds 0).2
    split_ifs <;> linarith
  have hIstar_val_lb :
      693 / 100 ≤ rmpisObjective ceilObsModel ceilPenalty (I_star \ I'_star) := by
    let rest : Finset (Fin 17) := Finset.univ \ ceilTargetSensors 0
    let J : Finset (Fin 17) := insert (0 : Fin 17) rest
    have hJ_bud : J ∈ budgetSubsets K D := by
      rw [mem_budgetSubsets_iff]; exact ⟨Finset.subset_univ _, by decide⟩
    have hJ_lb : 693 / 100 ≤ worstCaseRmpisUtility ceilObsModel ceilPenalty A J := by
      rw [worstCaseRmpisUtility_apply]; refine Finset.le_inf' _ _ fun B hB ↦ ?_
      rcases mem_attackSubsets_iff.mp hB with ⟨_, hBcard⟩
      have hsub_rest : rest \ B ⊆ (J \ B) \ ceilTargetSensors 0 := fun x hx ↦
        Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1,
            (Finset.mem_sdiff.mp hx).2⟩, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2⟩
      have hrest_card : rest.card = 8 := by decide
      have hcard7 : (7 : ℝ) ≤ (((J \ B) \ ceilTargetSensors 0).card : ℝ) := by
        have := Finset.le_card_sdiff B rest; have := Finset.card_le_card hsub_rest
        exact_mod_cast (by omega : 7 ≤ ((J \ B) \ ceilTargetSensors 0).card)
      rw [rmpisObjective_ceil_eq (J \ B)]
      have hc0 := ceilBaseConst_bounds.1
      have hw0 : 0 ≤ ceilPenalty 0 (ceilTopCol 0) := by linarith [(ceilTopWeight_bounds 0).1]
      have hind_nn : 0 ≤ (if ((J \ B) ∩ ceilTargetSensors 0).Nonempty then
          ceilPenalty 0 (ceilTopCol 0) else 0) := by split_ifs <;> linarith
      have hsum_lb : 693 / 100 ≤ ∑ i ∈ (J \ B) \ ceilTargetSensors 0,
          ceilPenalty (ceilSensorTarget i) (ceilTopCol (ceilSensorTarget i)) := by
        have h1 : (693 / 100 : ℝ) ≤ ∑ _i ∈ (J \ B) \ ceilTargetSensors 0, (99 / 100 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; linarith
        exact h1.trans (Finset.sum_le_sum fun i _ ↦ (ceilTopWeight_bounds (ceilSensorTarget i)).1)
      linarith
    rw [hI'star_eq]
    exact hJ_lb.trans (((isRmpisMaxMinOpt_iff _ _ D K A I_star).mp hOpt_maxmin).2 J hJ_bud)
  have hmono := monotone_rmpisObjective ceilObsModel ceilPenalty
  have hγ_eq : γ = 1 :=
    hmono.submodularityRatio_eq_one_of_isSubmodular isSubmodular_rmpisObjective_ceil D (by decide)
  have hγ_glob : globalSubmodularityRatio (rmpisObjective ceilObsModel ceilPenalty) = γ :=
    ((remark_submodularityRatio hmono).2.mp isSubmodular_rmpisObjective_ceil).trans hγ_eq.symm
  have hκ_eq : κ = 1 := bipartiteSubadditivityRatio_rmpisObjective_eq_one ceilObsModel hXi D
  have hα_eq : α = 0 := invGenCurvature_eq_zero_of_isSubmodular hmono
    isSubmodular_rmpisObjective_ceil D
  have hν_lb : 1 / 9 ≤ ν := one_div_nine_le_superadditivityRatio_ceil
  have hP_lb : 5 / 11 ≤ P := by
    dsimp only [P, β]; rw [hα_eq, sub_zero, mul_one, le_div_iff₀ (by linarith)]; linarith
  have hE_lb : 9 / 19 ≤ E := by
    have harg : -γ * ((1 - β * c) / (1 - c)) = -(661 / 666 : ℝ) := by
      dsimp only [β, c]; rw [hγ_eq]; norm_num
    have hexp1 : (1327 / 666 : ℝ) ≤ Real.exp (661 / 666) := by
      linarith [Real.add_one_le_exp (661 / 666 : ℝ)]
    have hexp2 : Real.exp (-(661 / 666 : ℝ)) ≤ 666 / 1327 := by
      rw [Real.exp_neg]
      have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1327 / 666) hexp1
      rw [one_div] at hle; exact hle.trans (by norm_num)
    dsimp only [E]; rw [harg]; linarith
  have hPE_lb : 45 / 209 ≤ P * E := by nlinarith
  have hfac_lb : 45 / 254 ≤ κ * P * E / (1 + P * E) := by
    rw [hκ_eq, one_mul, le_div_iff₀ (by linarith)]; linarith
  have hrhs_lb : 6237 / 5080 ≤
      (κ * P * E / (1 + P * E)) *
        rmpisObjective ceilObsModel ceilPenalty (I_star \ I'_star) := by nlinarith
  exact ⟨hXi, hasUniquePenalties_ceilPenalty, by decide, by norm_num, by norm_num, hceil_m0, hKD,
    hc_mem, hA_ceil, hI_card, hγ_glob, I_star, I'_star, I', hOpt, ⟨hI'star_mem, hI'star_max⟩,
    ⟨hI'_mem, hI'_max⟩, by linarith⟩

end CeilExponentCounterexample

/-! ### 4. Concrete Four-Sensor Joint-Inhabitation Witness -/

section ConcreteWitness

private noncomputable def fourSensorLik (i : Fin 4) (θ : Fin 3) (o : Fin 2) : ℝ :=
  if o.val = 0 then ((θ.val + 1 : ℕ) : ℝ) / ((i.val + 5 : ℕ) : ℝ)
  else 1 - ((θ.val + 1 : ℕ) : ℝ) / ((i.val + 5 : ℕ) : ℝ)

private noncomputable def fourSensorObsModel :
    ObservationModel (Fin 3) (Fin 4) (fun _ ↦ Fin 2) where
  lik := fourSensorLik
  lik_pos i θ o := by
    dsimp only [fourSensorLik]
    have hden_pos : (0 : ℝ) < ((i.val + 5 : ℕ) : ℝ) := by positivity
    have hlt : ((θ.val + 1 : ℕ) : ℝ) < ((i.val + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    split_ifs
    · exact div_pos (by positivity) hden_pos
    · linarith [(div_lt_one hden_pos).mpr hlt]
  sum_lik_eq_one i θ := by
    rw [Fin.sum_univ_two]
    simp only [fourSensorLik, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]; ring

private lemma sup'_threeHyp_eq (θ_p : Fin 3) :
    (Finset.univ : Finset (Fin 3)).sup' ⟨θ_p, Finset.mem_univ θ_p⟩
      (fun j ↦ threeHypPenaltyMatrix θ_p j) = 2 / 3 := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · fin_cases θ_p <;> fin_cases j <;> norm_num [threeHypPenaltyMatrix_def]
  · fin_cases θ_p
    · exact le_trans (by norm_num [threeHypPenaltyMatrix_def])
        (Finset.le_sup' (fun j ↦ threeHypPenaltyMatrix 0 j) (Finset.mem_univ 2))
    · exact le_trans (by norm_num [threeHypPenaltyMatrix_def])
        (Finset.le_sup' (fun j ↦ threeHypPenaltyMatrix 1 j) (Finset.mem_univ 2))
    · exact le_trans (by norm_num [threeHypPenaltyMatrix_def])
        (Finset.le_sup' (fun j ↦ threeHypPenaltyMatrix 2 j) (Finset.mem_univ 1))

private lemma obsEquivSet_fourSensor_eq_singleton (θ_p : Fin 3) {S : Finset (Fin 4)}
    (hS : S.Nonempty) : fourSensorObsModel.obsEquivSet θ_p S = {θ_p} := by
  obtain ⟨i, hiS⟩ := hS; ext θ_q; simp only [Finset.mem_singleton]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ fourSensorObsModel.self_mem_obsEquivSet θ_p S⟩
  have hqi := (fourSensorObsModel.mem_obsEquivSet_iff_forall_mem θ_p θ_q S).mp hq i hiS
  have h0 := (fourSensorObsModel.mem_obsEquivSet_singleton_iff θ_p θ_q i).mp hqi 0
  change fourSensorLik i θ_q 0 = fourSensorLik i θ_p 0 at h0
  simp only [fourSensorLik, Fin.val_zero, ↓reduceIte] at h0
  have hden_ne : (((i.val + 5 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hnat : θ_q.val + 1 = θ_p.val + 1 := by exact_mod_cast (div_left_inj₀ hden_ne).mp h0
  exact Fin.ext (by omega)

private lemma classUtility_fourSensor_eq (θ_p : Fin 3) (S : Finset (Fin 4)) :
    classUtility fourSensorObsModel threeHypPenaltyMatrix θ_p S =
      if S.Nonempty then 1 else 1 / 3 := by
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte, classUtility_apply, maxMisclassPenalty_apply,
      obsEquivSet_fourSensor_eq_singleton θ_p hS, Finset.sup'_singleton,
      isPenaltyMatrix_threeHypPenaltyMatrix.diag_eq_zero, sub_zero]
  · rcases Finset.not_nonempty_iff_eq_empty.mp hS with rfl
    simp only [Finset.not_nonempty_empty, ↓reduceIte, classUtility_apply,
      maxMisclassPenalty_apply, fourSensorObsModel.obsEquivSet_empty, sup'_threeHyp_eq]; norm_num

/-- Concrete intended-domain joint-inhabitation witness on `Θ = Fin 3`, `ι = Fin 4`, `K = 3`,
`A = 1`, and `β = 3 / 2`, simultaneously satisfying `IsPenaltyMatrix`, `HasUniquePenalties`, and
active-marginal non-degeneracy while executing nontrivial stage-1 (`m₀ = 2`) and stage-2
(`K - m₀ = 1`) greedy selections with a strictly positive closed-form `obliviousGreedyFactor` and
strictly positive post-attack R-MPIS utility. -/
theorem exists_nontrivial_rmpis_robust_greedy_guarantee :
    ∃ (M : ObservationModel (Fin 3) (Fin 4) (fun _ ↦ Fin 2)) (Xi : Matrix (Fin 3) (Fin 3) ℝ),
      let D : Finset (Fin 4) := Finset.univ
      let K : ℕ := 3; let A : ℕ := 1; let β : ℝ := 3 / 2
      let m₀ := rmpisStageOneCard β A
      let I := rmpisRobustGreedySet M Xi D K A β
      let γ_lb := Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ classSubmodBound Xi θ_p)
      let κ_lb := Finset.univ.inf' Finset.univ_nonempty
        (fun θ_p ↦ min 1 (classBipartiteBound Xi θ_p))
      let α_ub := Finset.univ.sup' Finset.univ_nonempty (fun θ_p ↦ classInvCurvBound Xi θ_p)
      let ν_lb := Finset.univ.inf' Finset.univ_nonempty (fun θ_p ↦ classSuperaddBound D Xi θ_p)
      IsPenaltyMatrix Xi ∧ HasUniquePenalties Xi ∧
        (∀ θ_p : Fin 3, ∀ S ⊆ D, ∀ V ⊆ D, ∀ i ∈ S \ V,
          classUtility M Xi θ_p (S ∪ V) ≠ classUtility M Xi θ_p ((S \ {i}) ∪ V) →
          classUtility M Xi θ_p S ≠ classUtility M Xi θ_p (S \ {i})) ∧
        m₀ = 2 ∧ K - m₀ = 1 ∧ I.card = K ∧
        0 < Optimization.obliviousGreedyFactor γ_lb κ_lb α_ub ν_lb β K A m₀ ∧
        0 < Optimization.obliviousGreedyFactor
          (submodularityRatio (rmpisObjective M Xi) D (K - A))
          (Optimization.bipartiteSubadditivityRatio (rmpisObjective M Xi) D)
          (Optimization.invGenCurvature (rmpisObjective M Xi) D)
          (Optimization.superadditivityRatio (rmpisObjective M Xi) D) β K A m₀ ∧
        0 < worstCaseRmpisUtility M Xi A I := by
  refine ⟨fourSensorObsModel, threeHypPenaltyMatrix, ?_⟩; dsimp only
  have hXi := isPenaltyMatrix_threeHypPenaltyMatrix
  have huniq := hasUniquePenalties_threeHypPenaltyMatrix
  have hm₀ : rmpisStageOneCard (3 / 2) 1 = 2 := by
    rw [rmpisStageOneCard_apply, Nat.ceil_eq_iff (by norm_num : 2 ≠ 0)]; norm_num
  have hceil : Nat.ceil ((3 / 2 : ℝ) * (1 : ℕ)) ≤ 3 := by
    rw [← rmpisStageOneCard_apply, hm₀]; omega
  have hact : ∀ θ_p : Fin 3, ∀ S ⊆ (Finset.univ : Finset (Fin 4)),
      ∀ V ⊆ (Finset.univ : Finset (Fin 4)), ∀ i ∈ S \ V,
      classUtility fourSensorObsModel threeHypPenaltyMatrix θ_p (S ∪ V) ≠
        classUtility fourSensorObsModel threeHypPenaltyMatrix θ_p ((S \ {i}) ∪ V) →
      classUtility fourSensorObsModel threeHypPenaltyMatrix θ_p S ≠
        classUtility fourSensorObsModel threeHypPenaltyMatrix θ_p (S \ {i}) := by
    intro θ_p S _ V _ i hi hne_uv
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hS_ne : S.Nonempty := ⟨i, hiS⟩
    have hSV_ne : (S ∪ V).Nonempty := ⟨i, Finset.mem_union_left V hiS⟩
    have hSi_empty : ¬ (S \ {i}).Nonempty := fun hne ↦ hne_uv (by
      rw [classUtility_fourSensor_eq, classUtility_fourSensor_eq]
      simp [hSV_ne, hne.mono Finset.subset_union_left])
    rw [classUtility_fourSensor_eq, classUtility_fourSensor_eq]; simp [hS_ne, hSi_empty]
  set D : Finset (Fin 4) := Finset.univ
  set γ_lb := Finset.univ.inf' Finset.univ_nonempty (classSubmodBound threeHypPenaltyMatrix)
  set κ_lb := Finset.univ.inf' Finset.univ_nonempty
    (fun θ_p ↦ min 1 (classBipartiteBound threeHypPenaltyMatrix θ_p))
  set α_ub := Finset.univ.sup' Finset.univ_nonempty (classInvCurvBound threeHypPenaltyMatrix)
  set ν_lb := Finset.univ.inf' Finset.univ_nonempty (classSuperaddBound D threeHypPenaltyMatrix)
  have hγ_pos : 0 < γ_lb :=
    (Finset.lt_inf'_iff _).mpr fun θ_p _ ↦ (classSubmodBound_mem_Ioc hXi huniq θ_p).1
  have hκ_pos : 0 < κ_lb := by
    rw [Finset.lt_inf'_iff]; intro θ_p _; refine lt_min zero_lt_one ?_
    have hneΘ : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
    rw [classBipartiteBound_def]
    simp only [hneΘ, ↓reduceDIte, univ_inf'_penalty_eq_zero hXi θ_p hneΘ, sub_zero, div_one,
      sup'_threeHyp_eq]
    norm_num
  have hα_lt_one : α_ub < 1 := by
    rw [Finset.sup'_lt_iff]; intro θ_p _; rw [classInvCurvBound_def, ← classSubmodBound_def]
    linarith [(classSubmodBound_mem_Ioc hXi huniq θ_p).1]
  have hν_pos : 0 < ν_lb := by
    rw [Finset.lt_inf'_iff]; intro θ_p _
    have hneΘ : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨θ_p, Finset.mem_univ θ_p⟩
    rw [classSuperaddBound_def]
    simp only [hneΘ, ↓reduceDIte, univ_inf'_penalty_eq_zero hXi θ_p hneΘ, sub_zero, mul_one, D,
      Finset.card_univ, Fintype.card_fin, sup'_threeHyp_eq]
    norm_num
  have hcf_pos : 0 < Optimization.obliviousGreedyFactor γ_lb κ_lb α_ub ν_lb (3 / 2) 3 1
      (rmpisStageOneCard (3 / 2) 1) := by
    rw [hm₀, Optimization.obliviousGreedyFactor_def, Optimization.obliviousBalanceProb_def]
    have hη_pos : 0 < (3 / 2 - 1) * ν_lb * (1 - α_ub) :=
      mul_pos (mul_pos (by norm_num) hν_pos) (sub_pos.mpr hα_lt_one)
    have hP_pos : 0 < (3 / 2 - 1) * ν_lb * (1 - α_ub) /
        (1 + (3 / 2 - 1) * ν_lb * (1 - α_ub)) := div_pos hη_pos (by linarith)
    have hexp_lt : Real.exp (-γ_lb * (((3 - 2 : ℕ) : ℝ)) / (((3 - 1 : ℕ) : ℝ))) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num; linarith
    exact div_pos (mul_pos (mul_pos hP_pos hκ_pos) (by linarith)) (by nlinarith)
  have hexact_pos := hcf_pos.trans_le
    (closedForm_obliviousGreedyFactor_le fourSensorObsModel hXi huniq Finset.univ_nonempty hact
      (by decide : 1 < 3) (by norm_num : (1 : ℝ) ≤ 3 / 2) (m₀ := rmpisStageOneCard (3 / 2) 1))
  have hcard_I :
      (rmpisRobustGreedySet fourSensorObsModel threeHypPenaltyMatrix D 3 1 (3 / 2)).card = 3 :=
    card_rmpisRobustGreedySet_eq fourSensorObsModel threeHypPenaltyMatrix D hceil (by decide)
  have hwc_pos : 0 < worstCaseRmpisUtility fourSensorObsModel threeHypPenaltyMatrix 1
      (rmpisRobustGreedySet fourSensorObsModel threeHypPenaltyMatrix D 3 1 (3 / 2)) := by
    rw [worstCaseRmpisUtility_apply, Finset.lt_inf'_iff]; intro I' hI'
    rcases mem_attackSubsets_iff.mp hI' with ⟨_, hI'card⟩
    have hrem_ne :
        (rmpisRobustGreedySet fourSensorObsModel threeHypPenaltyMatrix D 3 1 (3 / 2) \
          I').Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.le_card_sdiff I'
        (rmpisRobustGreedySet fourSensorObsModel threeHypPenaltyMatrix D 3 1 (3 / 2))
      omega
    rw [rmpisObjective_apply]; simp only [classUtility_fourSensor_eq, hrem_ne, ↓reduceIte]
    norm_num
  exact ⟨hXi, huniq, hact, hm₀, by omega, hcard_I, hcf_pos, hexact_pos, hwc_pos⟩

end ConcreteWitness

end Papers.arxiv_2502_14738
