module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12169.VoterModel

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Subset Voter–Coalescing Random Walk Duality and Consensus Survival Identity

This module formalizes the backward coalescing random walk dual of the pull voter model on finite
directed multigraphs and its exact consequences for monochromatic consensus probabilities and
consensus survival under standard Lean axioms for `arXiv:2506.12169v3`:

1. **Finite-subset coalescing random walks**:
   single-particle coalescing transitions `coalescingStep`, subset transition rate kernel
   `coalescingRate`, infinitesimal generator `coalescingGenerator`, explicit particle-step sum
   representation `coalescingGenerator_eq_sum`, and cardinality monotonicity
   `card_coalescingStep_le`.
2. **Subset occupation and vacancy observables**:
   all-ones and all-zeros subset observables `allOnesOn` and `allZerosOn`, global spin-flip
   intertwining `allOnesOn_flipConfig` and `allZerosOn_flipConfig`, full-vertex monochromatic
   indicator identities `allOnesOn_univ_eq_ite` and `allZerosOn_univ_eq_ite`, non-consensus
   partition of unity `nonConsensusInd_eq_one_sub_allOnesOn_add_allZerosOn`, and homogeneous
   Bernoulli product expectations `integral_bernoulliHomMeasure_allOnesOn` ($u^{|T|}$) and
   `integral_bernoulliHomMeasure_allZerosOn` ($(1 - u)^{|T|}$).
3. **Generator and continuous-time semigroup duality**:
   one-step algebraic update identity `allOnesOn_voterUpdate`, generator duality
   `voterGenerator_allOnesOn_eq_coalescingGenerator` and
   `voterGenerator_allZerosOn_eq_coalescingGenerator`, and continuous-time semigroup duality
   `jumpSemigroup_voterRate_allOnesOn_eq` and `jumpSemigroup_voterRate_allZerosOn_eq`.
4. **Bernoulli–coalescing expectation duality and consensus survival identity**:
   subset expectation duality `integral_bernoulliHomMeasure_jumpSemigroup_allOnesOn` and
   `integral_bernoulliHomMeasure_jumpSemigroup_allZerosOn`, monochromatic consensus probabilities at
   time `t` (`integral_bernoulliHomMeasure_jumpSemigroup_eq_allOne` and
   `integral_bernoulliHomMeasure_jumpSemigroup_eq_allZero`), pointwise survival duality
   `consensusSurvivalFrom_eq_one_sub_coalescing`, and the exact Bernoulli consensus–coalescence
   survival identity `consensusSurvival_eq_one_sub_coalescing`:
   $$\mathbf{P}_u(\tau^u_{\mathrm{cons}} > t) =
     1 - \bigl(P_t^{\mathrm{coal}} (T \mapsto u^{|T|} + (1 - u)^{|T|})\bigr)(V).$$

## Main declarations

* `Papers.arxiv_2506_12169.coalescingStep`,
  `Papers.arxiv_2506_12169.coalescingRate`,
  `Papers.arxiv_2506_12169.coalescingGenerator`,
  `Papers.arxiv_2506_12169.coalescingGenerator_eq_sum`.
* `Papers.arxiv_2506_12169.allOnesOn`,
  `Papers.arxiv_2506_12169.allZerosOn`,
  `Papers.arxiv_2506_12169.allOnesOn_univ_eq_ite`,
  `Papers.arxiv_2506_12169.allZerosOn_univ_eq_ite`,
  `Papers.arxiv_2506_12169.integral_bernoulliHomMeasure_allOnesOn`,
  `Papers.arxiv_2506_12169.integral_bernoulliHomMeasure_allZerosOn`.
* `Papers.arxiv_2506_12169.voterGenerator_allOnesOn_eq_coalescingGenerator`,
  `Papers.arxiv_2506_12169.jumpSemigroup_voterRate_allOnesOn_eq`,
  `Papers.arxiv_2506_12169.jumpSemigroup_voterRate_allZerosOn_eq`.
* `Papers.arxiv_2506_12169.integral_bernoulliHomMeasure_jumpSemigroup_allOnesOn`,
  `Papers.arxiv_2506_12169.integral_bernoulliHomMeasure_jumpSemigroup_allZerosOn`,
  `Papers.arxiv_2506_12169.consensusSurvivalFrom_eq_one_sub_coalescing`,
  `Papers.arxiv_2506_12169.consensusSurvival_eq_one_sub_coalescing`.

## Source correspondence

* Section I (line 669) and Section II.A (`\label{sec:VoterDef}`, lines 759–763): backward
  coalescing random walk duality for the pull voter model on directed multigraphs.
* Section IV: exact link between Bernoulli-initialized consensus survival
  $\mathbf{P}_u(\tau^u_{\mathrm{cons}} > t)$ and the backward coalescing random walk started from
  `Finset.univ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators unitInterval

namespace Papers.arxiv_2506_12169

/-! ### 1. Subset Occupation and Vacancy Observables and Bernoulli Expectations -/

section SubsetObservables
variable {V : Type*}

/-- Subset occupation observable $\Phi(A, \eta) = \prod_{x \in A} \mathbf{1}_{\eta(x) = 1}$
testing whether all vertices in `A` hold opinion `true`. -/
def allOnesOn (A : Finset V) (η : V → Bool) : ℝ :=
  ∏ x ∈ A, ProbabilityTheory.occInd (η x)

/-- Definitional expansion of `allOnesOn`. -/
theorem allOnesOn_def (A : Finset V) (η : V → Bool) :
    allOnesOn A η = ∏ x ∈ A, ProbabilityTheory.occInd (η x) := rfl

/-- On the empty vertex subset, `allOnesOn ∅ η = 1`. -/
@[simp]
theorem allOnesOn_empty (η : V → Bool) : allOnesOn (∅ : Finset V) η = 1 := rfl

/-- On a singleton `{x}`, `allOnesOn {x} η` equals `occInd (η x)`. -/
@[simp]
theorem allOnesOn_singleton (x : V) (η : V → Bool) :
    allOnesOn ({x} : Finset V) η = ProbabilityTheory.occInd (η x) := by
  simp [allOnesOn]

/-- Indicator characterization of `allOnesOn`: `1` if `η x = true` for all `x ∈ A`, else `0`. -/
theorem allOnesOn_eq_ite (A : Finset V) (η : V → Bool) :
    allOnesOn A η = if ∀ x ∈ A, η x = true then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [allOnesOn_def, Finset.prod_insert ha, ← allOnesOn_def, ih]
    cases h : η a <;> simp [h]

/-- On `Finset.univ`, `allOnesOn Finset.univ η` is the indicator of `η = allOne`. -/
theorem allOnesOn_univ_eq_ite [Fintype V] (η : V → Bool) :
    allOnesOn Finset.univ η = if η = allOne then 1 else 0 := by
  rw [allOnesOn_eq_ite]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (funext fun x ↦ (h1 x (Finset.mem_univ x)).trans (allOne_apply x).symm) h2
  · exact absurd (fun x _ ↦ h3 ▸ allOne_apply x) h1
  · rfl

/-- Product-measurable measurability of `allOnesOn A`. -/
@[fun_prop]
theorem measurable_allOnesOn (A : Finset V) : Measurable (allOnesOn A) :=
  Finset.measurable_prod A fun x _ ↦
    (measurable_of_countable ProbabilityTheory.occInd).comp (measurable_pi_apply x)

/-- Subset vacancy observable $\Psi(A, \eta) = \prod_{x \in A} \mathbf{1}_{\eta(x) = 0}$
testing whether all vertices in `A` hold opinion `false`. -/
def allZerosOn (A : Finset V) (η : V → Bool) : ℝ :=
  ∏ x ∈ A, ProbabilityTheory.vacInd (η x)

/-- Definitional expansion of `allZerosOn`. -/
theorem allZerosOn_def (A : Finset V) (η : V → Bool) :
    allZerosOn A η = ∏ x ∈ A, ProbabilityTheory.vacInd (η x) := rfl

/-- On the empty vertex subset, `allZerosOn ∅ η = 1`. -/
@[simp]
theorem allZerosOn_empty (η : V → Bool) : allZerosOn (∅ : Finset V) η = 1 := rfl

/-- On a singleton `{x}`, `allZerosOn {x} η` equals `vacInd (η x)`. -/
@[simp]
theorem allZerosOn_singleton (x : V) (η : V → Bool) :
    allZerosOn ({x} : Finset V) η = ProbabilityTheory.vacInd (η x) := by
  simp [allZerosOn]

/-- Global spin-flip transforms `allOnesOn A` into `allZerosOn A`. -/
@[simp]
theorem allOnesOn_flipConfig (A : Finset V) (η : V → Bool) :
    allOnesOn A (ProbabilityTheory.flipConfig η) = allZerosOn A η := by
  simp [allOnesOn_def, allZerosOn_def]

/-- Global spin-flip transforms `allZerosOn A` into `allOnesOn A`. -/
@[simp]
theorem allZerosOn_flipConfig (A : Finset V) (η : V → Bool) :
    allZerosOn A (ProbabilityTheory.flipConfig η) = allOnesOn A η := by
  simp [allOnesOn_def, allZerosOn_def]

/-- Indicator characterization of `allZerosOn`: `1` if `η x = false` for all `x ∈ A`, else `0`. -/
theorem allZerosOn_eq_ite (A : Finset V) (η : V → Bool) :
    allZerosOn A η = if ∀ x ∈ A, η x = false then 1 else 0 := by
  rw [← allOnesOn_flipConfig, allOnesOn_eq_ite]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (by simpa using h1) h2
  · exact absurd (by simpa using h3) h1
  · rfl

/-- On `Finset.univ`, `allZerosOn Finset.univ η` is the indicator of `η = allZero`. -/
theorem allZerosOn_univ_eq_ite [Fintype V] (η : V → Bool) :
    allZerosOn Finset.univ η = if η = allZero then 1 else 0 := by
  rw [← allOnesOn_flipConfig, allOnesOn_univ_eq_ite]; simp

/-- On any singleton `{z}`, `allOnesOn {z} η + allZerosOn {z} η = 1` for every configuration `η`. -/
theorem allOnesOn_singleton_add_allZerosOn_singleton (z : V) (η : V → Bool) :
    allOnesOn ({z} : Finset V) η + allZerosOn ({z} : Finset V) η = 1 := by
  simp

/-- Partition of unity decomposing `nonConsensusInd η` on a nonempty finite vertex set as
`1 - (allOnesOn Finset.univ η + allZerosOn Finset.univ η)`. -/
theorem nonConsensusInd_eq_one_sub_allOnesOn_add_allZerosOn [Fintype V] [Nonempty V]
    (η : V → Bool) :
    nonConsensusInd η = 1 - (allOnesOn Finset.univ η + allZerosOn Finset.univ η) := by
  rw [allOnesOn_univ_eq_ite, allZerosOn_univ_eq_ite]
  by_cases hm : IsMonochromatic η
  · rcases hm with rfl | rfl
    · simp [allZero_ne_allOne]
    · simp [allZero_ne_allOne.symm]
  · rw [nonConsensusInd_of_not_isMonochromatic hm]
    rw [isMonochromatic_iff, not_or] at hm
    simp [hm.1, hm.2]

/-- Bernoulli product expectation of `allOnesOn T`:
$\int (\prod_{x \in T} \mathbf{1}_{\eta(x) = 1})\,\mathrm{d}\mathrm{Bern}(u)^{\otimes V}(\eta) =
u^{|T|}$. -/
theorem integral_bernoulliHomMeasure_allOnesOn (u : unitInterval) (T : Finset V) :
    ∫ η, allOnesOn T η ∂(ProbabilityTheory.bernoulliHomMeasure V u) = (u : ℝ) ^ T.card := by
  let S : Set V := (T : Set V)
  let ind : (S → Bool) → ℝ := ({fun _ : S ↦ true} : Set (S → Bool)).indicator 1
  have hcomp : allOnesOn T = fun η : V → Bool ↦ ind (S.domRestrict η) := by
    ext η; rw [allOnesOn_eq_ite]
    split_ifs with h
    · have hS : S.domRestrict η = fun _ : S ↦ true := funext fun ⟨x, hx⟩ ↦ h x hx
      exact (Set.indicator_of_mem (Set.mem_singleton_iff.mpr hS) (1 : (S → Bool) → ℝ)).symm
    · have hS : S.domRestrict η ≠ fun _ : S ↦ true := fun heq ↦
        h fun x hx ↦ congrFun heq ⟨x, hx⟩
      exact (Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hS) (1 : (S → Bool) → ℝ)).symm
  have hm_dom : Measurable (S.domRestrict : (V → Bool) → (S → Bool)) :=
    Measurable.of_eval fun i : S ↦ measurable_pi_apply (i : V)
  have : MeasurableSingletonClass (S → Bool) :=
    ⟨fun _ ↦ (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := S)) ▸ trivial⟩
  have hm_ind : AEStronglyMeasurable ind
      ((ProbabilityTheory.bernoulliHomMeasure V u).map S.domRestrict) :=
    (measurable_const.indicator (measurableSet_singleton _)).aestronglyMeasurable
  rw [hcomp, ← integral_map hm_dom.aemeasurable hm_ind,
    ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]
  dsimp only [ind]
  rw [integral_indicator_one (measurableSet_singleton _),
    ProbabilityTheory.bernoulliProdMeasure_real_singleton]
  simp [S]

/-- Bernoulli product expectation of `allZerosOn T`:
$\int (\prod_{x \in T} \mathbf{1}_{\eta(x) = 0})\,\mathrm{d}\mathrm{Bern}(u)^{\otimes V}(\eta) =
(1 - u)^{|T|}$. -/
theorem integral_bernoulliHomMeasure_allZerosOn (u : unitInterval) (T : Finset V) :
    ∫ η, allZerosOn T η ∂(ProbabilityTheory.bernoulliHomMeasure V u) = (1 - (u : ℝ)) ^ T.card := by
  have hcomp : allZerosOn T = fun η : V → Bool ↦ allOnesOn T (ProbabilityTheory.flipConfig η) :=
    funext fun η ↦ (allOnesOn_flipConfig T η).symm
  rw [hcomp, ← integral_map ProbabilityTheory.measurable_flipConfig.aemeasurable
      (measurable_allOnesOn T).aestronglyMeasurable,
    ProbabilityTheory.map_flipConfig_bernoulliHomMeasure,
    integral_bernoulliHomMeasure_allOnesOn]
  simp

end SubsetObservables

/-! ### 2. Coalescing Random Walk Generator and Continuous-Time Semigroup Duality -/

section CoalescingDuality
variable {V : Type*} [DecidableEq V]

/-- Single-particle coalescing step: vertex `x` jumps to `y` and merges with `y` if `y ∈ A`. -/
def coalescingStep (A : Finset V) (x y : V) : Finset V :=
  insert y (A.erase x)

/-- Definitional expansion of `coalescingStep`. -/
theorem coalescingStep_def (A : Finset V) (x y : V) :
    coalescingStep A x y = insert y (A.erase x) := rfl

/-- Membership characterization for `coalescingStep A x y`. -/
@[simp, grind =]
theorem mem_coalescingStep {A : Finset V} {x y z : V} :
    z ∈ coalescingStep A x y ↔ z = y ∨ (z ≠ x ∧ z ∈ A) := by
  simp [coalescingStep]

/-- Jumping from `x ∈ A` to `x` itself leaves `A` unchanged. -/
@[simp]
theorem coalescingStep_self_of_mem {A : Finset V} {x : V} (hx : x ∈ A) :
    coalescingStep A x x = A :=
  Finset.insert_erase hx

/-- On a singleton `{x}`, jumping to `y` moves the single lineage to `{y}`. -/
@[simp]
theorem coalescingStep_singleton (x y : V) :
    coalescingStep ({x} : Finset V) x y = {y} := by
  simp [coalescingStep]

/-- Every coalescing step from `x ∈ A` is non-increasing in subset cardinality. -/
theorem card_coalescingStep_le {A : Finset V} {x : V} (hx : x ∈ A) (y : V) :
    (coalescingStep A x y).card ≤ A.card :=
  (Finset.card_insert_le y (A.erase x)).trans_eq (Finset.card_erase_add_one hx)

/-- Coalescing random walk transition kernel on `Finset V`: each particle `x ∈ A` jumps to `y`
at rate `G.rwRate x y`, coalescing upon collision. -/
def coalescingRate [Fintype V] (G : DirectedMultigraph V) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, ∑ y : V, if coalescingStep A x y = B then G.rwRate x y else 0

/-- Definitional expansion of `coalescingRate`. -/
theorem coalescingRate_def [Fintype V] (G : DirectedMultigraph V) (A B : Finset V) :
    coalescingRate G A B =
      ∑ x ∈ A, ∑ y : V, if coalescingStep A x y = B then G.rwRate x y else 0 := rfl

/-- Nonnegativity of `coalescingRate G A B`. -/
theorem coalescingRate_nonneg [Fintype V] (G : DirectedMultigraph V) (A B : Finset V) :
    0 ≤ coalescingRate G A B :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> [exact G.rwRate_nonneg x y; exact le_rfl]

/-- Off-diagonal nonnegativity of `coalescingRate G`. -/
theorem hasNonnegOffDiag_coalescingRate [Fintype V] (G : DirectedMultigraph V) :
    ProbabilityTheory.HasNonnegOffDiag (coalescingRate G) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (coalescingRate_nonneg G)

/-- Infinitesimal generator $\mathcal{L}_{\mathrm{coal}}$ of the coalescing random walk on
`Finset V`. -/
def coalescingGenerator [Fintype V] (G : DirectedMultigraph V) (g : Finset V → ℝ)
    (A : Finset V) : ℝ :=
  ProbabilityTheory.jumpGenerator (coalescingRate G) g A

/-- Definitional expansion of `coalescingGenerator`. -/
theorem coalescingGenerator_def [Fintype V] (G : DirectedMultigraph V) (g : Finset V → ℝ) :
    coalescingGenerator G g = ProbabilityTheory.jumpGenerator (coalescingRate G) g := rfl

/-- Explicit particle-step sum formula for `coalescingGenerator`. -/
theorem coalescingGenerator_eq_sum [Fintype V] (G : DirectedMultigraph V) (g : Finset V → ℝ)
    (A : Finset V) :
    coalescingGenerator G g A =
      ∑ x ∈ A, ∑ y : V, G.rwRate x y * (g (coalescingStep A x y) - g A) := by
  rw [coalescingGenerator, ProbabilityTheory.jumpGenerator_apply]
  simp_rw [coalescingRate_def, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [ite_mul]

/-- Key one-step algebraic duality identity: for every `x, y ∈ V`,
`allOnesOn A (voterUpdate η x y)` equals `allOnesOn (coalescingStep A x y) η` if `x ∈ A` and
`allOnesOn A η` otherwise. -/
theorem allOnesOn_voterUpdate (A : Finset V) (η : V → Bool) (x y : V) :
    allOnesOn A (voterUpdate η x y) =
      if x ∈ A then allOnesOn (coalescingStep A x y) η else allOnesOn A η := by
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte, allOnesOn_eq_ite]
    have heq : (∀ z ∈ A, voterUpdate η x y z = true) ↔
        ∀ z ∈ coalescingStep A x y, η z = true := by
      refine ⟨fun h z hz ↦ ?_, fun h z hzA ↦ ?_⟩
      · rcases mem_coalescingStep.mp hz with rfl | ⟨hzx, hzA⟩
        · simpa using h x hxA
        · simpa [hzx] using h z hzA
      · by_cases hzx : z = x
        · subst hzx; simpa using h y (mem_coalescingStep.mpr (Or.inl rfl))
        · simpa [hzx] using h z (mem_coalescingStep.mpr (Or.inr ⟨hzx, hzA⟩))
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h3) h1
    · rfl
  · simp only [hxA, ↓reduceIte, allOnesOn_eq_ite]
    have heq : (∀ z ∈ A, voterUpdate η x y z = true) ↔ ∀ z ∈ A, η z = true :=
      forall₂_congr fun z hzA ↦ by rw [voterUpdate_of_ne η (fun h : z = x ↦ hxA (h ▸ hzA))]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h3) h1
    · rfl

/-- **Generator Duality Theorem** between the pull voter model and the coalescing random walk:
$(\mathcal{L}_{\mathrm{vm}} (\Phi(A, \cdot)))(\eta) =
(\mathcal{L}_{\mathrm{coal}} (\Phi(\cdot, \eta)))(A)$. -/
theorem voterGenerator_allOnesOn_eq_coalescingGenerator [Fintype V] (G : DirectedMultigraph V)
    (A : Finset V) (η : V → Bool) :
    voterGenerator G (allOnesOn A) η = coalescingGenerator G (fun B ↦ allOnesOn B η) A := by
  rw [voterGenerator_eq_sum, coalescingGenerator_eq_sum]
  have hterm : ∀ x : V,
      (∑ y : V, G.rwRate x y * (allOnesOn A (voterUpdate η x y) - allOnesOn A η)) =
      if x ∈ A then ∑ y : V, G.rwRate x y * (allOnesOn (coalescingStep A x y) η - allOnesOn A η)
      else 0 := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx, allOnesOn_voterUpdate]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Vacancy generator duality: $(\mathcal{L}_{\mathrm{vm}} (\Psi(A, \cdot)))(\eta) =
(\mathcal{L}_{\mathrm{coal}} (\Psi(\cdot, \eta)))(A)$. -/
theorem voterGenerator_allZerosOn_eq_coalescingGenerator [Fintype V] (G : DirectedMultigraph V)
    (A : Finset V) (η : V → Bool) :
    voterGenerator G (allZerosOn A) η = coalescingGenerator G (fun B ↦ allZerosOn B η) A := by
  have h1 : allZerosOn A = fun ξ ↦ allOnesOn A (ProbabilityTheory.flipConfig ξ) :=
    funext fun ξ ↦ (allOnesOn_flipConfig A ξ).symm
  have h2 : (fun B ↦ allZerosOn B η) =
      fun B ↦ allOnesOn B (ProbabilityTheory.flipConfig η) :=
    funext fun B ↦ (allOnesOn_flipConfig B η).symm
  rw [h1, voterGenerator_comp_flipConfig, voterGenerator_allOnesOn_eq_coalescingGenerator, h2]

/-- **Semigroup Duality Theorem** between the pull voter model and the coalescing random walk:
for all $t \in \mathbb{R}$, $A \subseteq V$, and $\eta : V \to \mathrm{Bool}$,
$(P_t^{\mathrm{vm}} \Phi(A, \cdot))(\eta) = (P_t^{\mathrm{coal}} \Phi(\cdot, \eta))(A)$. -/
theorem jumpSemigroup_voterRate_allOnesOn_eq [Fintype V] (G : DirectedMultigraph V)
    (t : ℝ) (A : Finset V) (η : V → Bool) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t (allOnesOn A) η =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t (fun B ↦ allOnesOn B η) A := by
  let ψ : ℝ → ℝ := fun s ↦
    ∑ B : Finset V,
      ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
        (fun C ↦ if C = B then (1 : ℝ) else 0) A *
      ProbabilityTheory.jumpSemigroup (voterRate G) s (allOnesOn B) η
  have hdecomp : ∀ g : Finset V → ℝ, ∀ u : ℝ,
      ProbabilityTheory.jumpSemigroup (coalescingRate G) u g A =
        ∑ B : Finset V,
          ProbabilityTheory.jumpSemigroup (coalescingRate G) u
            (fun C ↦ if C = B then (1 : ℝ) else 0) A * g B := fun g u ↦ by
    have hg : g = ∑ B : Finset V, g B • (fun C ↦ if C = B then (1 : ℝ) else 0) := by
      ext C; simp [Finset.sum_apply]
    conv_lhs => rw [hg]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hderiv (s : ℝ) : HasDerivAt ψ 0 s := by
    have hterm (B : Finset V) : HasDerivAt
        (fun r ↦ ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - r)
            (fun C ↦ if C = B then (1 : ℝ) else 0) A *
          ProbabilityTheory.jumpSemigroup (voterRate G) r (allOnesOn B) η)
        ((-ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
            (ProbabilityTheory.jumpGenerator (coalescingRate G)
              (fun C ↦ if C = B then (1 : ℝ) else 0)) A) *
          ProbabilityTheory.jumpSemigroup (voterRate G) s (allOnesOn B) η +
          ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
            (fun C ↦ if C = B then (1 : ℝ) else 0) A *
          ProbabilityTheory.jumpGenerator (voterRate G)
            (ProbabilityTheory.jumpSemigroup (voterRate G) s (allOnesOn B)) η) s := by
      have hd1 : HasDerivAt
          (fun r ↦ ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - r)
            (fun C ↦ if C = B then (1 : ℝ) else 0) A)
          (-ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
            (ProbabilityTheory.jumpGenerator (coalescingRate G)
              (fun C ↦ if C = B then (1 : ℝ) else 0)) A) s := by
        simpa only [Function.comp_def, zero_sub, neg_one_smul] using
          (ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (coalescingRate G)
            (fun C ↦ if C = B then (1 : ℝ) else 0) A (t - s)).scomp s
            ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      have hd2 := ProbabilityTheory.hasDerivAt_jumpSemigroup (voterRate G) (allOnesOn B) η s
      exact hd1.mul hd2
    refine (HasDerivAt.fun_sum fun B _ ↦ hterm B).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    set F : Finset V → ℝ := fun B ↦
      ProbabilityTheory.jumpSemigroup (voterRate G) s (allOnesOn B) η
    have hsum1 : ∑ B : Finset V,
        (-ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
          (ProbabilityTheory.jumpGenerator (coalescingRate G)
            (fun C ↦ if C = B then (1 : ℝ) else 0)) A) * F B =
        -ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
          (ProbabilityTheory.jumpGenerator (coalescingRate G) F) A := by
      have hF : F = ∑ B : Finset V, F B • (fun C ↦ if C = B then (1 : ℝ) else 0) := by
        ext C; simp [Finset.sum_apply]
      have hLF : ProbabilityTheory.jumpGenerator (coalescingRate G) F =
          ∑ B : Finset V, F B • ProbabilityTheory.jumpGenerator (coalescingRate G)
            (fun C ↦ if C = B then (1 : ℝ) else 0) := by
        rw [← ProbabilityTheory.jumpGeneratorCLM_apply]
        conv_lhs => rw [hF]
        rw [map_sum]
        simp [ProbabilityTheory.jumpGeneratorCLM_apply]
      rw [hLF, map_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hsum2 : ∑ B : Finset V,
        ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
          (fun C ↦ if C = B then (1 : ℝ) else 0) A *
        ProbabilityTheory.jumpGenerator (voterRate G)
          (ProbabilityTheory.jumpSemigroup (voterRate G) s (allOnesOn B)) η =
        ProbabilityTheory.jumpSemigroup (coalescingRate G) (t - s)
          (ProbabilityTheory.jumpGenerator (coalescingRate G) F) A := by
      rw [hdecomp (ProbabilityTheory.jumpGenerator (coalescingRate G) F) (t - s)]
      refine Finset.sum_congr rfl fun B _ ↦ congrArg _ ?_
      have hcomm : ProbabilityTheory.jumpGenerator (voterRate G)
          (ProbabilityTheory.jumpSemigroup (voterRate G) s (allOnesOn B)) η =
          ProbabilityTheory.jumpSemigroup (voterRate G) s
            (ProbabilityTheory.jumpGenerator (voterRate G) (allOnesOn B)) η := by
        have h1 := ProbabilityTheory.hasDerivAt_jumpSemigroup (voterRate G) (allOnesOn B) η s
        have h2 := ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (voterRate G)
          (allOnesOn B) η s
        exact h1.unique h2
      rw [hcomm]
      have hdual : ProbabilityTheory.jumpGenerator (voterRate G) (allOnesOn B) =
          fun ξ ↦ ∑ C : Finset V, coalescingRate G B C * (allOnesOn C ξ - allOnesOn B ξ) := by
        ext ξ
        rw [← congrFun (voterGenerator_def G (allOnesOn B)) ξ,
          voterGenerator_allOnesOn_eq_coalescingGenerator, coalescingGenerator_def,
          ProbabilityTheory.jumpGenerator_apply]
      have hlin : (fun ξ ↦ ∑ C : Finset V, coalescingRate G B C * (allOnesOn C ξ - allOnesOn B ξ)) =
          ∑ C : Finset V, coalescingRate G B C • (allOnesOn C - allOnesOn B) := by
        ext ξ; simp [Finset.sum_apply]
      rw [hdual, hlin, map_sum, Finset.sum_apply]
      simp_rw [ContinuousLinearMap.map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rfl
    rw [hsum1, hsum2, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hψt : ψ t = ProbabilityTheory.jumpSemigroup (voterRate G) t (allOnesOn A) η := by
    simp [ψ]
  have hψ0 : ψ 0 =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t (fun B ↦ allOnesOn B η) A := by
    simpa [ψ] using (hdecomp (fun B ↦ allOnesOn B η) t).symm
  linarith

/-- Vacancy semigroup duality: $(P_t^{\mathrm{vm}} \Psi(A, \cdot))(\eta) =
(P_t^{\mathrm{coal}} \Psi(\cdot, \eta))(A)$. -/
theorem jumpSemigroup_voterRate_allZerosOn_eq [Fintype V] (G : DirectedMultigraph V)
    (t : ℝ) (A : Finset V) (η : V → Bool) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t (allZerosOn A) η =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t (fun B ↦ allZerosOn B η) A := by
  have h1 : allZerosOn A = fun ξ ↦ allOnesOn A (ProbabilityTheory.flipConfig ξ) :=
    funext fun ξ ↦ (allOnesOn_flipConfig A ξ).symm
  have h2 : (fun B ↦ allZerosOn B η) =
      fun B ↦ allOnesOn B (ProbabilityTheory.flipConfig η) :=
    funext fun B ↦ (allOnesOn_flipConfig B η).symm
  rw [h1, jumpSemigroup_voterRate_comp_flipConfig, jumpSemigroup_voterRate_allOnesOn_eq, h2]

/-! ### 3. Bernoulli–Coalescing Expectation Duality and Consensus Survival Identity -/

/-- **Bernoulli–Coalescing Expectation Duality** (all-ones subset observable): under initial
$\mathrm{Bern}(u)^{\otimes V}$,
$\mathbf{E}_u[\prod_{x \in A} \mathbf{1}_{\eta_t(x) = 1}] =
(P_t^{\mathrm{coal}} (T \mapsto u^{|T|}))(A)$. -/
theorem integral_bernoulliHomMeasure_jumpSemigroup_allOnesOn [Fintype V]
    (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) (A : Finset V) :
    ∫ η, ProbabilityTheory.jumpSemigroup (voterRate G) t (allOnesOn A) η
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ (u : ℝ) ^ T.card) A := by
  let w : (V → Bool) → ℝ := fun η ↦ ∏ i, if η i then (u : ℝ) else 1 - (u : ℝ)
  rw [ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
  simp_rw [jumpSemigroup_voterRate_allOnesOn_eq]
  have hlin : ∑ η : V → Bool, w η *
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t (fun B ↦ allOnesOn B η) A =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (∑ η : V → Bool, w η • (fun B : Finset V ↦ allOnesOn B η)) A := by
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  have hfun : (∑ η : V → Bool, w η • (fun B : Finset V ↦ allOnesOn B η)) =
      fun T : Finset V ↦ (u : ℝ) ^ T.card := by
    ext T
    rw [Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul]
    have hint := integral_bernoulliHomMeasure_allOnesOn (V := V) u T
    rw [ProbabilityTheory.bernoulliHomMeasure_def,
      ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype] at hint
    exact hint
  rw [hlin, hfun]

/-- **Bernoulli–Coalescing Expectation Duality** (all-zeros subset observable): under initial
$\mathrm{Bern}(u)^{\otimes V}$,
$\mathbf{E}_u[\prod_{x \in A} \mathbf{1}_{\eta_t(x) = 0}] =
(P_t^{\mathrm{coal}} (T \mapsto (1 - u)^{|T|}))(A)$. -/
theorem integral_bernoulliHomMeasure_jumpSemigroup_allZerosOn [Fintype V]
    (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) (A : Finset V) :
    ∫ η, ProbabilityTheory.jumpSemigroup (voterRate G) t (allZerosOn A) η
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ (1 - (u : ℝ)) ^ T.card) A := by
  have hflip : ∀ η : V → Bool,
      ProbabilityTheory.jumpSemigroup (voterRate G) t (allZerosOn A) η =
        ProbabilityTheory.jumpSemigroup (voterRate G) t (allOnesOn A)
          (ProbabilityTheory.flipConfig η) := fun η ↦ by
    rw [show allZerosOn A = fun ξ ↦ allOnesOn A (ProbabilityTheory.flipConfig ξ) from
      funext fun ξ ↦ (allOnesOn_flipConfig A ξ).symm,
      jumpSemigroup_voterRate_comp_flipConfig]
  simp_rw [hflip]
  rw [← integral_map ProbabilityTheory.measurable_flipConfig.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable,
    ProbabilityTheory.map_flipConfig_bernoulliHomMeasure,
    integral_bernoulliHomMeasure_jumpSemigroup_allOnesOn]
  simp

/-- Probability of reaching the monochromatic `allOne` state by time `t` under initial
$\mathrm{Bern}(u)^{\otimes V}$ equals $(P_t^{\mathrm{coal}} (T \mapsto u^{|T|}))(V)$. -/
theorem integral_bernoulliHomMeasure_jumpSemigroup_eq_allOne [Fintype V]
    (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) :
    ∫ η, ProbabilityTheory.jumpSemigroup (voterRate G) t
      (fun ξ ↦ if ξ = allOne then (1 : ℝ) else 0) η
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ (u : ℝ) ^ T.card) Finset.univ := by
  rw [show (fun ξ : V → Bool ↦ if ξ = allOne then (1 : ℝ) else 0) = allOnesOn Finset.univ from
    funext fun ξ ↦ (allOnesOn_univ_eq_ite ξ).symm]
  exact integral_bernoulliHomMeasure_jumpSemigroup_allOnesOn G u t Finset.univ

/-- Probability of reaching the monochromatic `allZero` state by time `t` under initial
$\mathrm{Bern}(u)^{\otimes V}$ equals $(P_t^{\mathrm{coal}} (T \mapsto (1 - u)^{|T|}))(V)$. -/
theorem integral_bernoulliHomMeasure_jumpSemigroup_eq_allZero [Fintype V]
    (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) :
    ∫ η, ProbabilityTheory.jumpSemigroup (voterRate G) t
      (fun ξ ↦ if ξ = allZero then (1 : ℝ) else 0) η
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ (1 - (u : ℝ)) ^ T.card) Finset.univ := by
  rw [show (fun ξ : V → Bool ↦ if ξ = allZero then (1 : ℝ) else 0) = allZerosOn Finset.univ from
    funext fun ξ ↦ (allZerosOn_univ_eq_ite ξ).symm]
  exact integral_bernoulliHomMeasure_jumpSemigroup_allZerosOn G u t Finset.univ

/-- **Pointwise Consensus–Coalescence Survival Identity**: from any initial configuration `η` on a
nonempty finite network `G`,
$\mathbf{P}_\eta(\tau_{\mathrm{cons}} > t) =
1 - (P_t^{\mathrm{coal}} (T \mapsto \Phi(T, \eta) + \Psi(T, \eta)))(V)$. -/
theorem consensusSurvivalFrom_eq_one_sub_coalescing [Fintype V] [Nonempty V]
    (G : DirectedMultigraph V) (η : V → Bool) (t : ℝ) :
    consensusSurvivalFrom G η t =
      1 - ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ allOnesOn T η + allZerosOn T η) Finset.univ := by
  have hpart : (nonConsensusInd : (V → Bool) → ℝ) =
      (fun _ ↦ 1) - (allOnesOn Finset.univ + allZerosOn Finset.univ) :=
    funext nonConsensusInd_eq_one_sub_allOnesOn_add_allZerosOn
  rw [consensusSurvivalFrom_def, hpart, map_sub, map_add, Pi.sub_apply, Pi.add_apply,
    ProbabilityTheory.jumpSemigroup_const, jumpSemigroup_voterRate_allOnesOn_eq,
    jumpSemigroup_voterRate_allZerosOn_eq]
  have hsum : (fun T : Finset V ↦ allOnesOn T η + allZerosOn T η) =
      (fun T ↦ allOnesOn T η) + (fun T ↦ allZerosOn T η) := rfl
  rw [hsum, map_add, Pi.add_apply]

/-- **Bernoulli Consensus–Coalescence Survival Identity**: on any nonempty finite directed
multigraph `G`, the consensus survival probability at time `t` from initial
$\mathrm{Bern}(u)^{\otimes V}$ satisfies
$$\mathbf{P}_u(\tau^u_{\mathrm{cons}} > t) =
  1 - \bigl(P_t^{\mathrm{coal}} (T \mapsto u^{|T|} + (1 - u)^{|T|})\bigr)(V).$$ -/
theorem consensusSurvival_eq_one_sub_coalescing [Fintype V] [Nonempty V]
    (G : DirectedMultigraph V) (u : unitInterval) (t : ℝ) :
    consensusSurvival G u t =
      1 - ProbabilityTheory.jumpSemigroup (coalescingRate G) t
        (fun T : Finset V ↦ (u : ℝ) ^ T.card + (1 - (u : ℝ)) ^ T.card) Finset.univ := by
  have hpt : ∀ η : V → Bool, consensusSurvivalFrom G η t =
      1 - (ProbabilityTheory.jumpSemigroup (voterRate G) t (allOnesOn Finset.univ) η +
        ProbabilityTheory.jumpSemigroup (voterRate G) t (allZerosOn Finset.univ) η) := by
    intro η
    have hpart : (nonConsensusInd : (V → Bool) → ℝ) =
        (fun _ ↦ 1) - (allOnesOn Finset.univ + allZerosOn Finset.univ) :=
      funext nonConsensusInd_eq_one_sub_allOnesOn_add_allZerosOn
    rw [consensusSurvivalFrom_def, hpart, map_sub, map_add, Pi.sub_apply, Pi.add_apply,
      ProbabilityTheory.jumpSemigroup_const]
  rw [consensusSurvival_def]
  simp_rw [hpt]
  rw [integral_sub (integrable_const 1) Integrable.of_finite,
    integral_const, probReal_univ, one_smul,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_bernoulliHomMeasure_jumpSemigroup_allOnesOn,
    integral_bernoulliHomMeasure_jumpSemigroup_allZerosOn]
  have hadd : (fun T : Finset V ↦ (u : ℝ) ^ T.card + (1 - (u : ℝ)) ^ T.card) =
      (fun T : Finset V ↦ (u : ℝ) ^ T.card) +
        (fun T : Finset V ↦ (1 - (u : ℝ)) ^ T.card) := rfl
  rw [hadd, map_add, Pi.add_apply]

/-- Initial-time consensus survival probability under $\mathrm{Bern}(u)^{\otimes V}$ on a nonempty
finite network: $\mathbf{P}_u(\tau^u_{\mathrm{cons}} > 0) = 1 - (u^{|V|} + (1 - u)^{|V|})$. -/
@[simp]
theorem consensusSurvival_zero [Fintype V] [Nonempty V] (G : DirectedMultigraph V)
    (u : unitInterval) :
    consensusSurvival G u 0 =
      1 - ((u : ℝ) ^ Fintype.card V + (1 - (u : ℝ)) ^ Fintype.card V) := by
  simp [consensusSurvival_eq_one_sub_coalescing]

end CoalescingDuality

end Papers.arxiv_2506_12169

end
