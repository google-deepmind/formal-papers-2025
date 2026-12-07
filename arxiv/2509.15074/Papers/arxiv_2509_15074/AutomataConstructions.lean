module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.BlockStar
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Weighted Automata Constructions for `ReDiP` (Section 4, Definition 5)

This module formalizes the algebraic weighted-automata constructions from Sections 4.1–4.4 and
4.6 (`main.tex:836-949, 1045-1057`) of Geißler & Winkler (`arXiv:2509.15074`):

* Transition label substitution `labelSubsOne` (`𝒜[X/1]`, Section 4.1) and `labelSubsZero`
  (`𝒜[X/0]`, Section 4.5).
* Concatenation `concat` (`𝒜₁ • 𝒜₂`, Section 4.2, Kuich Theorem 4.6).
* Weighted disjoint union `weightedUnion` (`𝒜₁ p⊕q 𝒜₂`, Section 4.4).
* Definition 5 (`transSubst`, `𝒜[X/𝒜']`, Section 4.3, `fig:transSubs`), together with the gadgets
  `twoStepAut` (for `X += Y`) and `iidGadget` (for `X += iid(D, Y)`).
* Posterior normalization `normalizePGA` (`norm(𝒜)`, Section 4.6).

## Main results

* `Papers.arxiv_2509_15074.FinLinAut.labelSubsOne_behavior`,
  `Papers.arxiv_2509_15074.FinLinAut.labelSubsZero_behavior`,
  `Papers.arxiv_2509_15074.FinLinAut.concat_behavior`,
  `Papers.arxiv_2509_15074.FinLinAut.weightedUnion_behavior`,
  `Papers.arxiv_2509_15074.FinLinAut.transSubst_behavior`,
  `Papers.arxiv_2509_15074.FinLinAut.normalizePGA_behavior`: exact `MvPowerSeries` semantics,
  normalization preservation, mass identities, and exact state/transition bounds.
-/

public section

namespace Papers.arxiv_2509_15074

open scoped ENNReal NNReal BigOperators Matrix

namespace FinLinAut

variable {V : Type}

/-- Normalization product of two normalized `LinEntry`s: scalar entry with weight
`e₁.weight * e₂.weight`. -/
private theorem toSeries_eps_mul_of_isNormalized {e₁ e₂ : LinEntry V}
    (h₁ : e₁.IsNormalized) (h₂ : e₂.IsNormalized) :
    (LinEntry.eps (e₁.weight * e₂.weight) : LinEntry V).toSeries = e₁.toSeries * e₂.toSeries := by
  rcases h₁ with hw1 | hv1
  · have h0 : e₁.toSeries = 0 := (LinEntry.toSeries_eq_zero_iff e₁).mpr hw1
    simp [hw1, h0]
  · rcases h₂ with hw2 | hv2
    · have h0 : e₂.toSeries = 0 := (LinEntry.toSeries_eq_zero_iff e₂).mpr hw2
      simp [hw2, h0]
    · rw [LinEntry.toSeries_eps, LinEntry.toSeries_eq_of_var_none hv1,
        LinEntry.toSeries_eq_of_var_none hv2, ENNReal.coe_mul, map_mul]

/-- Normalized initial/final entries are fixed by `substVar X g`. -/
private theorem substVar_toSeries_of_isNormalized (X : V)
    (g : MvPowerSeries V ℝ≥0∞) {e : LinEntry V} (he : e.IsNormalized) :
    substVar X g e.toSeries = e.toSeries := by
  classical
  rw [substVar_toSeries]
  rcases he with hw | hv
  · have h0 : e.toSeries = 0 := (LinEntry.toSeries_eq_zero_iff e).mpr hw
    split_ifs <;> simp [hw, h0]
  · simp [hv]

/-! ### 4.1 Transition Label Substitution `𝒜[X/1]` and `𝒜[X/0]` -/

/-- Transition label substitution `𝒜[X/1]` (`main.tex:841`): replaces every `r·X` transition with
an ε-transition `r`. -/
@[expose] def labelSubsOne [DecidableEq V] (A : FinLinAut V) (X : V) : FinLinAut V where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  trans q r := if (A.trans q r).var = some X then LinEntry.eps (A.trans q r).weight else A.trans q r
  init := A.init
  final := A.final

theorem labelSubsOne_isNormalized [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.labelSubsOne X).IsNormalized := hA

@[simp] theorem labelSubsOne_numStates [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.labelSubsOne X).numStates = A.numStates := rfl

theorem labelSubsOne_size [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.labelSubsOne X).size = A.size := by
  classical
  unfold size
  change (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
      ((A.labelSubsOne X).trans p.1 p.2).weight ≠ 0).card = _
  refine congrArg Finset.card ?_
  ext ⟨q, r⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (if (A.trans q r).var = some X then LinEntry.eps (A.trans q r).weight
      else A.trans q r).weight ≠ 0 ↔ _
  split_ifs <;> simp

theorem labelSubsOne_behavior [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.labelSubsOne X).behavior = substVar X 1 A.behavior := by
  have hM : (A.labelSubsOne X).toWeightedAutomaton.trans =
      A.toWeightedAutomaton.trans.map (substVar X 1) := by
    refine Matrix.ext (m := Fin A.numStates) (n := Fin A.numStates) fun q r => ?_
    have h1 := toWeightedAutomaton_trans (A.labelSubsOne X) q r
    have h2 := toWeightedAutomaton_trans A q r
    rw [h1, Matrix.map_apply, h2, substVar_toSeries, mul_one]
    change (if (A.trans q r).var = some X then LinEntry.eps (A.trans q r).weight
      else A.trans q r).toSeries = _
    split_ifs <;> simp
  simp only [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum, substVar_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [substVar_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hi1 := toWeightedAutomaton_init (A.labelSubsOne X) q
  have hf1 := toWeightedAutomaton_final (A.labelSubsOne X) r
  have hi2 := toWeightedAutomaton_init A q
  have hf2 := toWeightedAutomaton_final A r
  rw [hi1, hf1, substVar_mul, substVar_mul, hi2, hf2,
    substVar_toSeries_of_isNormalized X 1 (hA.1 q),
    substVar_toSeries_of_isNormalized X 1 (hA.2 r),
    ← substVar_matStar X 1 A.toWeightedAutomaton.trans q r, ← hM]
  rfl

theorem labelSubsOne_mass [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.labelSubsOne X).mass = A.mass := by
  simp only [mass_eq_seriesMass]
  rw [labelSubsOne_behavior hA X]
  exact seriesMass_substVar_of_mass_one X seriesMass_one A.behavior

/-- Transition label zero-substitution `𝒜[X/0]` (`main.tex:998`): deletes every `r·X` transition. -/
@[expose] def labelSubsZero [DecidableEq V] (A : FinLinAut V) (X : V) : FinLinAut V where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  trans q r := if (A.trans q r).var = some X then LinEntry.zero else A.trans q r
  init := A.init
  final := A.final

theorem labelSubsZero_isNormalized [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.labelSubsZero X).IsNormalized := hA

@[simp] theorem labelSubsZero_numStates [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.labelSubsZero X).numStates = A.numStates := rfl

theorem labelSubsZero_size_le [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.labelSubsZero X).size ≤ A.size := by
  classical
  unfold size
  change (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
      ((A.labelSubsZero X).trans p.1 p.2).weight ≠ 0).card ≤ _
  refine Finset.card_le_card fun ⟨q, r⟩ hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  change (if (A.trans q r).var = some X then LinEntry.zero else A.trans q r).weight ≠ 0 at hp
  split_ifs at hp with h
  · simp at hp
  · exact hp

theorem labelSubsZero_behavior [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized) (X : V) :
    (A.labelSubsZero X).behavior = substVar X 0 A.behavior := by
  have hM : (A.labelSubsZero X).toWeightedAutomaton.trans =
      A.toWeightedAutomaton.trans.map (substVar X 0) := by
    refine Matrix.ext (m := Fin A.numStates) (n := Fin A.numStates) fun q r => ?_
    have h1 := toWeightedAutomaton_trans (A.labelSubsZero X) q r
    have h2 := toWeightedAutomaton_trans A q r
    rw [h1, Matrix.map_apply, h2, substVar_toSeries, mul_zero]
    change (if (A.trans q r).var = some X then LinEntry.zero else A.trans q r).toSeries = _
    split_ifs <;> simp
  simp only [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum, substVar_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [substVar_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hi1 := toWeightedAutomaton_init (A.labelSubsZero X) q
  have hf1 := toWeightedAutomaton_final (A.labelSubsZero X) r
  have hi2 := toWeightedAutomaton_init A q
  have hf2 := toWeightedAutomaton_final A r
  rw [hi1, hf1, substVar_mul, substVar_mul, hi2, hf2,
    substVar_toSeries_of_isNormalized X 0 (hA.1 q),
    substVar_toSeries_of_isNormalized X 0 (hA.2 r),
    ← substVar_matStar X 0 A.toWeightedAutomaton.trans q r, ← hM]
  rfl

/-! ### 4.2 Concatenation `𝒜₁ • 𝒜₂` (`fig:concatUnion`, Kuich Theorem 4.6) -/

/-- Concatenation `𝒜₁ • 𝒜₂` (`main.tex:880`, `fig:concatUnion`) of two normalized `FinLinAut V`s
with state set `Fin (𝒜₁.numStates + 𝒜₂.numStates)`. -/
@[expose] def concat (A₁ A₂ : FinLinAut V) : FinLinAut V where
  numStates := A₁.numStates + A₂.numStates
  numStates_pos := Nat.add_pos_left A₁.numStates_pos _
  trans q r :=
    match finSumFinEquiv.symm q, finSumFinEquiv.symm r with
    | Sum.inl q₁, Sum.inl r₁ => A₁.trans q₁ r₁
    | Sum.inl q₁, Sum.inr r₂ => LinEntry.eps ((A₁.final q₁).weight * (A₂.init r₂).weight)
    | Sum.inr _, Sum.inl _ => LinEntry.zero
    | Sum.inr q₂, Sum.inr r₂ => A₂.trans q₂ r₂
  init q :=
    match finSumFinEquiv.symm q with
    | Sum.inl q₁ => A₁.init q₁
    | Sum.inr _ => LinEntry.zero
  final q :=
    match finSumFinEquiv.symm q with
    | Sum.inl _ => LinEntry.zero
    | Sum.inr q₂ => A₂.final q₂

theorem concat_isNormalized {A₁ A₂ : FinLinAut V}
    (h₁ : A₁.IsNormalized) (h₂ : A₂.IsNormalized) :
    (A₁.concat A₂).IsNormalized := by
  constructor
  · intro q
    simp only [concat]
    cases h : finSumFinEquiv.symm q with
    | inl q₁ => exact h₁.1 q₁
    | inr _ => exact Or.inl rfl
  · intro q
    simp only [concat]
    cases h : finSumFinEquiv.symm q with
    | inl _ => exact Or.inl rfl
    | inr q₂ => exact h₂.2 q₂

@[simp] theorem concat_numStates (A₁ A₂ : FinLinAut V) :
    (A₁.concat A₂).numStates = A₁.numStates + A₂.numStates := rfl

theorem concat_size_le (A₁ A₂ : FinLinAut V) :
    (A₁.concat A₂).size ≤ A₁.size + A₂.size + A₁.numStates * A₂.numStates := by
  classical
  unfold size
  let e : (Fin A₁.numStates ⊕ Fin A₂.numStates) × (Fin A₁.numStates ⊕ Fin A₂.numStates) ≃
      Fin (A₁.numStates + A₂.numStates) × Fin (A₁.numStates + A₂.numStates) :=
    Equiv.prodCongr finSumFinEquiv finSumFinEquiv
  have hcard :
      (Finset.univ.filter fun p : Fin (A₁.numStates + A₂.numStates) ×
          Fin (A₁.numStates + A₂.numStates) => ((A₁.concat A₂).trans p.1 p.2).weight ≠ 0).card =
      (Finset.univ.filter fun p : (Fin A₁.numStates ⊕ Fin A₂.numStates) ×
          (Fin A₁.numStates ⊕ Fin A₂.numStates) =>
        ((A₁.concat A₂).trans (finSumFinEquiv p.1) (finSumFinEquiv p.2)).weight ≠ 0).card := by
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e] using hp
    · intro p₁ _ p₂ _ h; exact e.symm.injective h
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  change (Finset.univ.filter fun p : Fin (A₁.numStates + A₂.numStates) ×
      Fin (A₁.numStates + A₂.numStates) => ((A₁.concat A₂).trans p.1 p.2).weight ≠ 0).card ≤ _
  rw [hcard]
  let S₁ : Finset ((Fin A₁.numStates ⊕ Fin A₂.numStates) ×
      (Fin A₁.numStates ⊕ Fin A₂.numStates)) :=
    (Finset.univ.filter fun p : Fin A₁.numStates × Fin A₁.numStates =>
      (A₁.trans p.1 p.2).weight ≠ 0).image (fun p => (Sum.inl p.1, Sum.inl p.2))
  let S₂ : Finset ((Fin A₁.numStates ⊕ Fin A₂.numStates) ×
      (Fin A₁.numStates ⊕ Fin A₂.numStates)) :=
    (Finset.univ.filter fun p : Fin A₂.numStates × Fin A₂.numStates =>
      (A₂.trans p.1 p.2).weight ≠ 0).image (fun p => (Sum.inr p.1, Sum.inr p.2))
  let S₁₂ : Finset ((Fin A₁.numStates ⊕ Fin A₂.numStates) ×
      (Fin A₁.numStates ⊕ Fin A₂.numStates)) :=
    (Finset.univ : Finset (Fin A₁.numStates × Fin A₂.numStates)).image
      (fun p => (Sum.inl p.1, Sum.inr p.2))
  have hsub : (Finset.univ.filter fun p : (Fin A₁.numStates ⊕ Fin A₂.numStates) ×
      (Fin A₁.numStates ⊕ Fin A₂.numStates) =>
        ((A₁.concat A₂).trans (finSumFinEquiv p.1) (finSumFinEquiv p.2)).weight ≠ 0) ⊆
      S₁ ∪ S₂ ∪ S₁₂ := by
    intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concat,
      Equiv.symm_apply_apply] at hp
    cases a with
    | inl q₁ =>
      cases b with
      | inl r₁ =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(q₁, r₁), by simp [hp], rfl⟩))
      | inr r₂ =>
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(q₁, r₂), Finset.mem_univ _, rfl⟩)
    | inr q₂ =>
      cases b with
      | inl r₁ => simp at hp
      | inr r₂ =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(q₂, r₂), by simp [hp], rfl⟩))
  calc _ ≤ (S₁ ∪ S₂ ∪ S₁₂).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂).card + S₁₂.card := Finset.card_union_le _ _
    _ ≤ S₁.card + S₂.card + S₁₂.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter fun p : Fin A₁.numStates × Fin A₁.numStates =>
          (A₁.trans p.1 p.2).weight ≠ 0).card +
        (Finset.univ.filter fun p : Fin A₂.numStates × Fin A₂.numStates =>
          (A₂.trans p.1 p.2).weight ≠ 0).card +
        (Finset.univ : Finset (Fin A₁.numStates × Fin A₂.numStates)).card := by
        gcongr
        · exact Finset.card_image_le
        · exact Finset.card_image_le
        · exact Finset.card_image_le
    _ = _ := by simp

/-- Kuich (1997, Theorem 4.6) for concatenation of normalized `FinLinAut V`s:
`‖𝒜₁ • 𝒜₂‖ = ‖𝒜₁‖ · ‖𝒜₂‖` (`main.tex:881`). -/
theorem concat_behavior {A₁ A₂ : FinLinAut V}
    (h₁ : A₁.IsNormalized) (h₂ : A₂.IsNormalized) :
    (A₁.concat A₂).behavior = A₁.behavior * A₂.behavior := by
  let M₁ := A₁.toWeightedAutomaton.trans
  let M₂ := A₂.toWeightedAutomaton.trans
  let B : Matrix (Fin A₁.numStates) (Fin A₂.numStates) (MvPowerSeries V ℝ≥0∞) :=
    fun q₁ r₂ => A₁.toWeightedAutomaton.final q₁ * A₂.toWeightedAutomaton.init r₂
  let N := Matrix.fromBlocks M₁ B 0 M₂
  let e : Fin A₁.numStates ⊕ Fin A₂.numStates ≃ Fin (A₁.concat A₂).numStates := finSumFinEquiv
  have hM_eq : (A₁.concat A₂).toWeightedAutomaton.trans = N.submatrix e.symm e.symm :=
    Matrix.ext fun q r => by
      rw [toWeightedAutomaton_trans, Matrix.submatrix_apply]
      dsimp only [concat, N, e]
      cases hq : finSumFinEquiv.symm q <;> cases hr : finSumFinEquiv.symm r
      · exact (toWeightedAutomaton_trans A₁ _ _).symm
      · simp only [B, toWeightedAutomaton_final, toWeightedAutomaton_init]
        exact toSeries_eps_mul_of_isNormalized (h₁.2 _) (h₂.1 _)
      · simp
      · exact (toWeightedAutomaton_trans A₂ _ _).symm
  simp only [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum,
    WeightedAutomaton.behavior_eq_sum, hM_eq, ← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type]
  have hinit : ∀ x : Fin A₁.numStates ⊕ Fin A₂.numStates,
      (A₁.concat A₂).toWeightedAutomaton.init (e x) =
        (match x with | Sum.inl q₁ => A₁.init q₁ | Sum.inr _ => LinEntry.zero).toSeries := by
    intro x
    rw [toWeightedAutomaton_init]
    exact congrArg
      (fun y => (match y with | Sum.inl q₁ => A₁.init q₁ | Sum.inr _ => LinEntry.zero).toSeries)
      (finSumFinEquiv.symm_apply_apply x)
  have hfinal : ∀ x : Fin A₁.numStates ⊕ Fin A₂.numStates,
      (A₁.concat A₂).toWeightedAutomaton.final (e x) =
        (match x with | Sum.inl _ => LinEntry.zero | Sum.inr q₂ => A₂.final q₂).toSeries := by
    intro x
    rw [toWeightedAutomaton_final]
    exact congrArg
      (fun y => (match y with | Sum.inl _ => LinEntry.zero | Sum.inr q₂ => A₂.final q₂).toSeries)
      (finSumFinEquiv.symm_apply_apply x)
  have hzero_inr : ∀ q₂ : Fin A₂.numStates,
      (∑ r : Fin A₁.numStates ⊕ Fin A₂.numStates,
        (A₁.concat A₂).toWeightedAutomaton.init (e (Sum.inr q₂)) *
          matStar (N.submatrix e.symm e.symm) (e (Sum.inr q₂)) (e r) *
          (A₁.concat A₂).toWeightedAutomaton.final (e r)) = 0 := fun q₂ => by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hinit]
    simp
  simp_rw [hzero_inr, Finset.sum_const_zero, add_zero]
  have hinner : ∀ q₁ : Fin A₁.numStates,
      (∑ r : Fin A₁.numStates ⊕ Fin A₂.numStates,
        (A₁.concat A₂).toWeightedAutomaton.init (e (Sum.inl q₁)) *
          matStar (N.submatrix e.symm e.symm) (e (Sum.inl q₁)) (e r) *
          (A₁.concat A₂).toWeightedAutomaton.final (e r)) =
      ∑ r₂ : Fin A₂.numStates,
        A₁.toWeightedAutomaton.init q₁ * (matStar M₁ * B * matStar M₂) q₁ r₂ *
          A₂.toWeightedAutomaton.final r₂ := by
    intro q₁
    rw [Fintype.sum_sum_type]
    have hzero_inl : (∑ r₁ : Fin A₁.numStates,
        (A₁.concat A₂).toWeightedAutomaton.init (e (Sum.inl q₁)) *
          matStar (N.submatrix e.symm e.symm) (e (Sum.inl q₁)) (e (Sum.inl r₁)) *
          (A₁.concat A₂).toWeightedAutomaton.final (e (Sum.inl r₁))) = 0 := by
      refine Finset.sum_eq_zero fun r₁ _ => ?_
      rw [hfinal]
      simp
    rw [hzero_inl, zero_add]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [matStar_reindex e N (Sum.inl q₁) (Sum.inr r₂)]
    have hstar : matStar N (Sum.inl q₁) (Sum.inr r₂) = (matStar M₁ * B * matStar M₂) q₁ r₂ := by
      rw [matStar_blockUpperTriangular]
      rfl
    rw [hstar, hinit, hfinal, toWeightedAutomaton_init, toWeightedAutomaton_final]
  simp_rw [hinner]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.sum_mul]
  have hterm : ∀ r₂ : Fin A₂.numStates,
      A₁.toWeightedAutomaton.init q₁ * (matStar M₁ * B * matStar M₂) q₁ r₂ *
        A₂.toWeightedAutomaton.final r₂ =
      ∑ q₂ : Fin A₂.numStates, ∑ r₁ : Fin A₁.numStates,
        A₁.toWeightedAutomaton.init q₁ *
          (matStar M₁ q₁ r₁ * (A₁.toWeightedAutomaton.final r₁ * A₂.toWeightedAutomaton.init q₂) *
            matStar M₂ q₂ r₂) * A₂.toWeightedAutomaton.final r₂ := by
    intro r₂
    simp only [Matrix.mul_apply]
    simp only [B]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  have hreorder :
      (∑ r₂ : Fin A₂.numStates, ∑ q₂ : Fin A₂.numStates, ∑ r₁ : Fin A₁.numStates,
        A₁.toWeightedAutomaton.init q₁ *
          (matStar M₁ q₁ r₁ * (A₁.toWeightedAutomaton.final r₁ * A₂.toWeightedAutomaton.init q₂) *
            matStar M₂ q₂ r₂) * A₂.toWeightedAutomaton.final r₂) =
      ∑ r₁ : Fin A₁.numStates,
        (A₁.toWeightedAutomaton.init q₁ * matStar M₁ q₁ r₁ * A₁.toWeightedAutomaton.final r₁) *
          ∑ q₂ : Fin A₂.numStates, ∑ r₂ : Fin A₂.numStates,
            A₂.toWeightedAutomaton.init q₂ * matStar M₂ q₂ r₂ *
              A₂.toWeightedAutomaton.final r₂ := by
    rw [Finset.sum_comm]
    calc (∑ q₂ : Fin A₂.numStates, ∑ r₂ : Fin A₂.numStates, ∑ r₁ : Fin A₁.numStates,
            A₁.toWeightedAutomaton.init q₁ *
              (matStar M₁ q₁ r₁ * (A₁.toWeightedAutomaton.final r₁ *
                A₂.toWeightedAutomaton.init q₂) *
                matStar M₂ q₂ r₂) * A₂.toWeightedAutomaton.final r₂)
        = ∑ q₂ : Fin A₂.numStates, ∑ r₁ : Fin A₁.numStates, ∑ r₂ : Fin A₂.numStates,
            A₁.toWeightedAutomaton.init q₁ *
              (matStar M₁ q₁ r₁ * (A₁.toWeightedAutomaton.final r₁ *
                A₂.toWeightedAutomaton.init q₂) *
                matStar M₂ q₂ r₂) * A₂.toWeightedAutomaton.final r₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r₁ : Fin A₁.numStates, ∑ q₂ : Fin A₂.numStates, ∑ r₂ : Fin A₂.numStates,
            A₁.toWeightedAutomaton.init q₁ *
              (matStar M₁ q₁ r₁ * (A₁.toWeightedAutomaton.final r₁ *
                A₂.toWeightedAutomaton.init q₂) *
                matStar M₂ q₂ r₂) * A₂.toWeightedAutomaton.final r₂ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          ring
  exact hreorder

theorem concat_mass {A₁ A₂ : FinLinAut V}
    (h₁ : A₁.IsNormalized) (h₂ : A₂.IsNormalized) :
    (A₁.concat A₂).mass = A₁.mass * A₂.mass := by
  simp only [mass_eq_seriesMass]
  rw [concat_behavior h₁ h₂, seriesMass_mul]

/-! ### 4.4 Weighted Disjoint Union `𝒜₁ p⊕q 𝒜₂` (`fig:concatUnion`) -/

/-- Weighted disjoint union `𝒜₁ p⊕q 𝒜₂` (`main.tex:903, 947`, `fig:concatUnion`). -/
@[expose] def weightedUnion (A₁ A₂ : FinLinAut V) (p q : ℝ≥0) : FinLinAut V where
  numStates := A₁.numStates + A₂.numStates
  numStates_pos := Nat.add_pos_left A₁.numStates_pos _
  trans u v :=
    match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
    | Sum.inl q₁, Sum.inl r₁ => A₁.trans q₁ r₁
    | Sum.inr q₂, Sum.inr r₂ => A₂.trans q₂ r₂
    | _, _ => LinEntry.zero
  init u :=
    match finSumFinEquiv.symm u with
    | Sum.inl q₁ => (A₁.init q₁).scale p
    | Sum.inr q₂ => (A₂.init q₂).scale q
  final u :=
    match finSumFinEquiv.symm u with
    | Sum.inl q₁ => A₁.final q₁
    | Sum.inr q₂ => A₂.final q₂

theorem weightedUnion_isNormalized {A₁ A₂ : FinLinAut V}
    (h₁ : A₁.IsNormalized) (h₂ : A₂.IsNormalized) (p q : ℝ≥0) :
    (weightedUnion A₁ A₂ p q).IsNormalized := by
  constructor
  · intro u
    simp only [weightedUnion]
    cases h : finSumFinEquiv.symm u with
    | inl q₁ => exact LinEntry.isNormalized_scale p (h₁.1 q₁)
    | inr q₂ => exact LinEntry.isNormalized_scale q (h₂.1 q₂)
  · intro u
    simp only [weightedUnion]
    cases h : finSumFinEquiv.symm u with
    | inl q₁ => exact h₁.2 q₁
    | inr q₂ => exact h₂.2 q₂

@[simp] theorem weightedUnion_numStates (A₁ A₂ : FinLinAut V) (p q : ℝ≥0) :
    (weightedUnion A₁ A₂ p q).numStates = A₁.numStates + A₂.numStates := rfl

theorem weightedUnion_size (A₁ A₂ : FinLinAut V) (p q : ℝ≥0) :
    (weightedUnion A₁ A₂ p q).size = A₁.size + A₂.size := by
  classical
  unfold size
  let e : (Fin A₁.numStates ⊕ Fin A₂.numStates) × (Fin A₁.numStates ⊕ Fin A₂.numStates) ≃
      Fin (A₁.numStates + A₂.numStates) × Fin (A₁.numStates + A₂.numStates) :=
    Equiv.prodCongr finSumFinEquiv finSumFinEquiv
  let S₁ : Finset ((Fin A₁.numStates ⊕ Fin A₂.numStates) ×
      (Fin A₁.numStates ⊕ Fin A₂.numStates)) :=
    (Finset.univ.filter fun r : Fin A₁.numStates × Fin A₁.numStates =>
      (A₁.trans r.1 r.2).weight ≠ 0).image (fun r => (Sum.inl r.1, Sum.inl r.2))
  let S₂ : Finset ((Fin A₁.numStates ⊕ Fin A₂.numStates) ×
      (Fin A₁.numStates ⊕ Fin A₂.numStates)) :=
    (Finset.univ.filter fun r : Fin A₂.numStates × Fin A₂.numStates =>
      (A₂.trans r.1 r.2).weight ≠ 0).image (fun r => (Sum.inr r.1, Sum.inr r.2))
  have hcard :
      (Finset.univ.filter fun r : Fin (A₁.numStates + A₂.numStates) ×
          Fin (A₁.numStates + A₂.numStates) =>
        ((weightedUnion A₁ A₂ p q).trans r.1 r.2).weight ≠ 0).card =
      (S₁ ∪ S₂).card := by
    refine Finset.card_bij (fun r _ => e.symm r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      cases h1 : finSumFinEquiv.symm r.1 with
      | inl q₁ =>
        cases h2 : finSumFinEquiv.symm r.2 with
        | inl r₁ =>
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q₁, r₁), ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [weightedUnion, h1, h2] using hr
          · exact Prod.ext h1.symm h2.symm
        | inr r₂ => simp [weightedUnion, h1, h2] at hr
      | inr q₂ =>
        cases h2 : finSumFinEquiv.symm r.2 with
        | inl r₁ => simp [weightedUnion, h1, h2] at hr
        | inr r₂ =>
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(q₂, r₂), ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [weightedUnion, h1, h2] using hr
          · exact Prod.ext h1.symm h2.symm
    · intro r₁ _ r₂ _ h; exact e.symm.injective h
    · intro r hr
      refine ⟨e r, ?_, e.symm_apply_apply r⟩
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr ⊢
      rcases hr with ⟨⟨q₁, r₁⟩, hne, rfl⟩ | ⟨⟨q₂, r₂⟩, hne, rfl⟩
      · simpa [e, weightedUnion] using hne
      · simpa [e, weightedUnion] using hne
  change (Finset.univ.filter fun r : Fin (A₁.numStates + A₂.numStates) ×
      Fin (A₁.numStates + A₂.numStates) =>
    ((weightedUnion A₁ A₂ p q).trans r.1 r.2).weight ≠ 0).card = _
  rw [hcard, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun a b h =>
        Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))),
      Finset.card_image_of_injective _ (fun a b h =>
        Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h)))]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    cases h

theorem weightedUnion_behavior (A₁ A₂ : FinLinAut V) (p q : ℝ≥0) :
    (weightedUnion A₁ A₂ p q).behavior =
      MvPowerSeries.C (p : ℝ≥0∞) * A₁.behavior + MvPowerSeries.C (q : ℝ≥0∞) * A₂.behavior := by
  let M₁ := A₁.toWeightedAutomaton.trans
  let M₂ := A₂.toWeightedAutomaton.trans
  let N := Matrix.fromBlocks M₁ 0 0 M₂
  let e : Fin A₁.numStates ⊕ Fin A₂.numStates ≃ Fin (weightedUnion A₁ A₂ p q).numStates :=
    finSumFinEquiv
  have hM_eq : (weightedUnion A₁ A₂ p q).toWeightedAutomaton.trans = N.submatrix e.symm e.symm :=
    Matrix.ext fun u v => by
      rw [toWeightedAutomaton_trans, Matrix.submatrix_apply]
      dsimp only [weightedUnion, N, e]
      cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v
      · exact (toWeightedAutomaton_trans A₁ _ _).symm
      · simp
      · simp
      · exact (toWeightedAutomaton_trans A₂ _ _).symm
  simp only [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum,
    WeightedAutomaton.behavior_eq_sum, hM_eq, ← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type]
  have hinit : ∀ x : Fin A₁.numStates ⊕ Fin A₂.numStates,
      (weightedUnion A₁ A₂ p q).toWeightedAutomaton.init (e x) =
        (match x with
        | Sum.inl q₁ => (A₁.init q₁).scale p
        | Sum.inr q₂ => (A₂.init q₂).scale q).toSeries := by
    intro x
    rw [toWeightedAutomaton_init]
    exact congrArg
      (fun y => (match y with
        | Sum.inl q₁ => (A₁.init q₁).scale p
        | Sum.inr q₂ => (A₂.init q₂).scale q).toSeries)
      (finSumFinEquiv.symm_apply_apply x)
  have hfinal : ∀ x : Fin A₁.numStates ⊕ Fin A₂.numStates,
      (weightedUnion A₁ A₂ p q).toWeightedAutomaton.final (e x) =
        (match x with | Sum.inl q₁ => A₁.final q₁ | Sum.inr q₂ => A₂.final q₂).toSeries := by
    intro x
    rw [toWeightedAutomaton_final]
    exact congrArg
      (fun y => (match y with
        | Sum.inl q₁ => A₁.final q₁
        | Sum.inr q₂ => A₂.final q₂).toSeries)
      (finSumFinEquiv.symm_apply_apply x)
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Fintype.sum_sum_type]
    have hcross : (∑ r₂ : Fin A₂.numStates,
        (weightedUnion A₁ A₂ p q).toWeightedAutomaton.init (e (Sum.inl q₁)) *
          matStar (N.submatrix e.symm e.symm) (e (Sum.inl q₁)) (e (Sum.inr r₂)) *
          (weightedUnion A₁ A₂ p q).toWeightedAutomaton.final (e (Sum.inr r₂))) = 0 := by
      refine Finset.sum_eq_zero fun r₂ _ => ?_
      rw [matStar_reindex e N (Sum.inl q₁) (Sum.inr r₂), matStar_blockDiag]
      simp
    rw [hcross, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [matStar_reindex e N (Sum.inl q₁) (Sum.inl r₁), matStar_blockDiag,
      hinit, hfinal, toWeightedAutomaton_init, toWeightedAutomaton_final]
    dsimp only [M₁]
    simp [mul_assoc]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Fintype.sum_sum_type]
    have hcross : (∑ r₁ : Fin A₁.numStates,
        (weightedUnion A₁ A₂ p q).toWeightedAutomaton.init (e (Sum.inr q₂)) *
          matStar (N.submatrix e.symm e.symm) (e (Sum.inr q₂)) (e (Sum.inl r₁)) *
          (weightedUnion A₁ A₂ p q).toWeightedAutomaton.final (e (Sum.inl r₁))) = 0 := by
      refine Finset.sum_eq_zero fun r₁ _ => ?_
      rw [matStar_reindex e N (Sum.inr q₂) (Sum.inl r₁), matStar_blockDiag]
      simp
    rw [hcross, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [matStar_reindex e N (Sum.inr q₂) (Sum.inr r₂), matStar_blockDiag,
      hinit, hfinal, toWeightedAutomaton_init, toWeightedAutomaton_final]
    dsimp only [M₂]
    simp [mul_assoc]

theorem weightedUnion_mass (A₁ A₂ : FinLinAut V) (p q : ℝ≥0) :
    (weightedUnion A₁ A₂ p q).mass = (p : ℝ≥0∞) * A₁.mass + (q : ℝ≥0∞) * A₂.mass := by
  simp only [mass_eq_seriesMass]
  rw [weightedUnion_behavior, seriesMass_add, seriesMass_C_mul, seriesMass_C_mul]

/-! ### 4.3 Definition 5: Transition Substitution `𝒜[X/𝒜']` (`fig:transSubs`) -/

/-- List of nonzero `X`-transitions `(q, u)` in `A`. -/
noncomputable def xEdges [DecidableEq V] (A : FinLinAut V) (X : V) :
    List (Fin A.numStates × Fin A.numStates) := by
  classical
  exact (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
    (A.trans p.1 p.2).var = some X ∧ (A.trans p.1 p.2).weight ≠ 0).toList

theorem xEdges_nodup [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.xEdges X).Nodup := by
  classical
  change (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
    (A.trans p.1 p.2).var = some X ∧ (A.trans p.1 p.2).weight ≠ 0).toList.Nodup
  exact Finset.nodup_toList _

theorem mem_xEdges_iff [DecidableEq V] (A : FinLinAut V) (X : V)
    (q u : Fin A.numStates) :
    (q, u) ∈ A.xEdges X ↔ (A.trans q u).var = some X ∧ (A.trans q u).weight ≠ 0 := by
  classical
  change (q, u) ∈ (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
    (A.trans p.1 p.2).var = some X ∧ (A.trans p.1 p.2).weight ≠ 0).toList ↔ _
  simp

theorem length_xEdges_le_size [DecidableEq V] (A : FinLinAut V) (X : V) :
    (A.xEdges X).length ≤ A.size := by
  classical
  unfold xEdges size
  rw [Finset.length_toList]
  refine Finset.card_le_card (s := Finset.univ.filter
    fun p : Fin A.numStates × Fin A.numStates =>
      (A.trans p.1 p.2).var = some X ∧ (A.trans p.1 p.2).weight ≠ 0) fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.2

/-- Index equivalence `Fin m ⊕ (Fin e × Fin m') ≃ Fin (m + e * m')` for transition substitution. -/
@[expose] def transSubstEquiv (m e m' : ℕ) : Fin m ⊕ (Fin e × Fin m') ≃ Fin (m + e * m') :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finSumFinEquiv

/-- Definition 5 (`transSubst`, `main.tex:918-920`, `fig:transSubs`):
replaces every nonzero `r·X` transition `q → u` in `A` by a fresh copy of `A'` wired via
`q --(r·I'_{q'})--> (e, q')` and `(e, r') --(F'_{r'})--> u`. -/
noncomputable def transSubst [DecidableEq V] (A : FinLinAut V) (X : V) (A' : FinLinAut V) :
    FinLinAut V :=
  let edges := A.xEdges X
  let equiv := transSubstEquiv A.numStates edges.length A'.numStates
  { numStates := A.numStates + edges.length * A'.numStates
    numStates_pos := Nat.add_pos_left A.numStates_pos _
    trans := fun a b =>
      match equiv.symm a, equiv.symm b with
      | Sum.inl q, Sum.inl u =>
        if (A.trans q u).var = some X then LinEntry.zero else A.trans q u
      | Sum.inl q, Sum.inr (idx, q') =>
        let p := edges[idx.1]
        if p.1 = q then LinEntry.eps ((A.trans p.1 p.2).weight * (A'.init q').weight)
        else LinEntry.zero
      | Sum.inr (idx, r'), Sum.inl u =>
        let p := edges[idx.1]
        if p.2 = u then LinEntry.eps (A'.final r').weight
        else LinEntry.zero
      | Sum.inr (idx₁, q'), Sum.inr (idx₂, r') =>
        if idx₁ = idx₂ then A'.trans q' r' else LinEntry.zero
    init := fun a =>
      match equiv.symm a with
      | Sum.inl q => A.init q
      | Sum.inr _ => LinEntry.zero
    final := fun a =>
      match equiv.symm a with
      | Sum.inl q => A.final q
      | Sum.inr _ => LinEntry.zero }

theorem transSubst_isNormalized [DecidableEq V] {A : FinLinAut V} (hA : A.IsNormalized)
    (X : V) (A' : FinLinAut V) :
    (A.transSubst X A').IsNormalized := by
  constructor
  · intro a
    simp only [transSubst]
    cases h : (transSubstEquiv A.numStates (A.xEdges X).length A'.numStates).symm a with
    | inl q => exact hA.1 q
    | inr _ => exact Or.inl rfl
  · intro a
    simp only [transSubst]
    cases h : (transSubstEquiv A.numStates (A.xEdges X).length A'.numStates).symm a with
    | inl q => exact hA.2 q
    | inr _ => exact Or.inl rfl

theorem transSubst_numStates_le [DecidableEq V] (A : FinLinAut V) (X : V) (A' : FinLinAut V) :
    (A.transSubst X A').numStates ≤ A.numStates + A.size * A'.numStates := by
  change A.numStates + (A.xEdges X).length * A'.numStates ≤ A.numStates + A.size * A'.numStates
  have := A.length_xEdges_le_size X
  gcongr

theorem transSubst_size_le [DecidableEq V] (A : FinLinAut V) (X : V) (A' : FinLinAut V) :
    (A.transSubst X A').size ≤ A.size * (1 + A'.size + 2 * A'.numStates) := by
  classical
  let edges := A.xEdges X
  let e := transSubstEquiv A.numStates edges.length A'.numStates
  let ep := Equiv.prodCongr e e
  unfold size
  change (Finset.univ.filter fun p : Fin (A.numStates + edges.length * A'.numStates) ×
      Fin (A.numStates + edges.length * A'.numStates) =>
    ((A.transSubst X A').trans p.1 p.2).weight ≠ 0).card ≤ _
  have hcard :
      (Finset.univ.filter fun p : Fin (A.numStates + edges.length * A'.numStates) ×
          Fin (A.numStates + edges.length * A'.numStates) =>
        ((A.transSubst X A').trans p.1 p.2).weight ≠ 0).card =
      (Finset.univ.filter fun p :
          (Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates)) ×
          (Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates)) =>
        ((A.transSubst X A').trans (e p.1) (e p.2)).weight ≠ 0).card := by
    refine Finset.card_bij (fun p _ => ep.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [ep] using hp
    · intro p₁ _ p₂ _ h; exact ep.symm.injective h
    · intro p hp
      refine ⟨ep p, ?_, ep.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hcard]
  let Qsub := Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates)
  let S₁₁ : Finset (Qsub × Qsub) :=
    (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
      (A.trans p.1 p.2).weight ≠ 0).image (fun p => (Sum.inl p.1, Sum.inl p.2))
  let S₁₂ : Finset (Qsub × Qsub) :=
    (Finset.univ : Finset (Fin edges.length × Fin A'.numStates)).image
      (fun p => (Sum.inl (edges[p.1.1]).1, Sum.inr p))
  let S₂₁ : Finset (Qsub × Qsub) :=
    (Finset.univ : Finset (Fin edges.length × Fin A'.numStates)).image
      (fun p => (Sum.inr p, Sum.inl (edges[p.1.1]).2))
  let S₂₂ : Finset (Qsub × Qsub) :=
    ((Finset.univ : Finset (Fin edges.length)) ×ˢ
      (Finset.univ.filter fun p : Fin A'.numStates × Fin A'.numStates =>
        (A'.trans p.1 p.2).weight ≠ 0)).image
      (fun p => (Sum.inr (p.1, p.2.1), Sum.inr (p.1, p.2.2)))
  have hsub : (Finset.univ.filter fun p :
        (Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates)) ×
        (Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates)) =>
      ((A.transSubst X A').trans (e p.1) (e p.2)).weight ≠ 0) ⊆
      S₁₁ ∪ S₁₂ ∪ S₂₁ ∪ S₂₂ := by
    intro ⟨a, b⟩ hp
    rw [Finset.mem_filter] at hp
    replace hp := hp.2
    dsimp only [transSubst, e, edges] at hp
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
    cases a with
    | inl q =>
      cases b with
      | inl u =>
        dsimp only at hp
        have hne : (A.trans q u).weight ≠ 0 := by
          split_ifs at hp with h
          · simp at hp
          · exact hp
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(q, u), by simp [hne], rfl⟩)))
      | inr x =>
        rcases x with ⟨idx, q'⟩
        have hq : edges[idx.1].1 = q := by
          by_contra hne
          change (A.xEdges X)[idx.1].1 ≠ q at hne
          simp [hne] at hp
        subst hq
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(idx, q'), Finset.mem_univ _, rfl⟩)))
    | inr x =>
      rcases x with ⟨idx₁, q'⟩
      cases b with
      | inl u =>
        have hu : edges[idx₁.1].2 = u := by
          by_contra hne
          change (A.xEdges X)[idx₁.1].2 ≠ u at hne
          simp [hne] at hp
        subst hu
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(idx₁, q'), Finset.mem_univ _, rfl⟩))
      | inr y =>
        rcases y with ⟨idx₂, r'⟩
        have hidx : idx₁ = idx₂ := by
          by_contra hne
          simp [hne] at hp
        subst hidx
        simp only [ite_true] at hp
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(idx₁, (q', r')), by simp [hp], rfl⟩)
  have hlen : edges.length ≤
      (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
        (A.trans p.1 p.2).weight ≠ 0).card := A.length_xEdges_le_size X
  have hc11 : S₁₁.card ≤ (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
      (A.trans p.1 p.2).weight ≠ 0).card := Finset.card_image_le
  have hc12 : S₁₂.card ≤ edges.length * A'.numStates := by
    simpa using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin edges.length × Fin A'.numStates))))
  have hc21 : S₂₁.card ≤ edges.length * A'.numStates := by
    simpa using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin edges.length × Fin A'.numStates))))
  have hc22 : S₂₂.card ≤ edges.length *
      (Finset.univ.filter fun p : Fin A'.numStates × Fin A'.numStates =>
        (A'.trans p.1 p.2).weight ≠ 0).card := by
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_product]
  have h1 : (S₁₁ ∪ S₁₂ ∪ S₂₁ ∪ S₂₂).card ≤ S₁₁.card + S₁₂.card + S₂₁.card + S₂₂.card := by
    calc (S₁₁ ∪ S₁₂ ∪ S₂₁ ∪ S₂₂).card
        ≤ (S₁₁ ∪ S₁₂ ∪ S₂₁).card + S₂₂.card := Finset.card_union_le _ _
      _ ≤ (S₁₁ ∪ S₁₂).card + S₂₁.card + S₂₂.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ S₁₁.card + S₁₂.card + S₂₁.card + S₂₂.card := by gcongr; exact Finset.card_union_le _ _
  calc _ ≤ (S₁₁ ∪ S₁₂ ∪ S₂₁ ∪ S₂₂).card := Finset.card_le_card hsub
    _ ≤ S₁₁.card + S₁₂.card + S₂₁.card + S₂₂.card := h1
    _ ≤ (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
          (A.trans p.1 p.2).weight ≠ 0).card +
        edges.length * A'.numStates + edges.length * A'.numStates +
        edges.length * (Finset.univ.filter fun p : Fin A'.numStates × Fin A'.numStates =>
          (A'.trans p.1 p.2).weight ≠ 0).card := by omega
    _ ≤ (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
          (A.trans p.1 p.2).weight ≠ 0).card *
        (1 + (Finset.univ.filter fun p : Fin A'.numStates × Fin A'.numStates =>
          (A'.trans p.1 p.2).weight ≠ 0).card + 2 * A'.numStates) := by
        have hmul1 : edges.length * A'.numStates ≤
            (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
              (A.trans p.1 p.2).weight ≠ 0).card * A'.numStates := Nat.mul_le_mul_right _ hlen
        have hmul2 : edges.length *
            (Finset.univ.filter fun p : Fin A'.numStates × Fin A'.numStates =>
              (A'.trans p.1 p.2).weight ≠ 0).card ≤
            (Finset.univ.filter fun p : Fin A.numStates × Fin A.numStates =>
              (A.trans p.1 p.2).weight ≠ 0).card *
            (Finset.univ.filter fun p : Fin A'.numStates × Fin A'.numStates =>
              (A'.trans p.1 p.2).weight ≠ 0).card := Nat.mul_le_mul_right _ hlen
        nlinarith

/-- Behavior of transition substitution `𝒜[X/𝒜']` (Definition 5, `main.tex:918-929`):
when `A` and `A'` are normalized, `‖𝒜[X/𝒜']‖` equals the simultaneous power series substitution
`substVar X ‖𝒜'‖ ‖𝒜‖`. -/
theorem transSubst_behavior [DecidableEq V] {A A' : FinLinAut V}
    (hA : A.IsNormalized) (hA' : A'.IsNormalized) (X : V) :
    (A.transSubst X A').behavior = substVar X A'.behavior A.behavior := by
  let edges := A.xEdges X
  let e : Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates) ≃
      Fin (A.transSubst X A').numStates :=
    transSubstEquiv A.numStates edges.length A'.numStates
  let D : Matrix (Fin A.numStates) (Fin A.numStates) (MvPowerSeries V ℝ≥0∞) :=
    fun q u => if (A.trans q u).var = some X then 0 else (A.trans q u).toSeries
  let U : Matrix (Fin A.numStates) (Fin edges.length × Fin A'.numStates) (MvPowerSeries V ℝ≥0∞) :=
    fun q x =>
      if edges[x.1.1].1 = q then
        MvPowerSeries.C ((A.trans edges[x.1.1].1 edges[x.1.1].2).weight : ℝ≥0∞) *
          (A'.init x.2).toSeries
      else 0
  let Vmat : Matrix (Fin edges.length × Fin A'.numStates) (Fin A.numStates)
      (MvPowerSeries V ℝ≥0∞) :=
    fun x u => if edges[x.1.1].2 = u then (A'.final x.2).toSeries else 0
  let K : Matrix (Fin edges.length × Fin A'.numStates) (Fin edges.length × Fin A'.numStates)
      (MvPowerSeries V ℝ≥0∞) :=
    fun x y => if x.1 = y.1 then A'.toWeightedAutomaton.trans x.2 y.2 else 0
  let N := Matrix.fromBlocks D U Vmat K
  have hM_eq : (A.transSubst X A').toWeightedAutomaton.trans = N.submatrix e.symm e.symm :=
    Matrix.ext fun a b => by
      rw [toWeightedAutomaton_trans, Matrix.submatrix_apply]
      dsimp only [transSubst, N, e]
      cases ha : (transSubstEquiv A.numStates edges.length A'.numStates).symm a with
      | inl q =>
        cases hb : (transSubstEquiv A.numStates edges.length A'.numStates).symm b with
        | inl u =>
          rw [Matrix.fromBlocks_apply₁₁]
          dsimp only [D]
          split_ifs <;> simp
        | inr x =>
          rcases x with ⟨idx, q'⟩
          rw [Matrix.fromBlocks_apply₁₂]
          dsimp only [U]
          change (if edges[idx.1].1 = q then
            LinEntry.eps ((A.trans edges[idx.1].1 edges[idx.1].2).weight * (A'.init q').weight)
            else LinEntry.zero).toSeries = _
          split_ifs with hp
          · have heps : (LinEntry.eps (A.trans edges[idx.1].1 edges[idx.1].2).weight :
                LinEntry V).IsNormalized := Or.inr rfl
            have hser := toSeries_eps_mul_of_isNormalized heps (hA'.1 q')
            rw [LinEntry.toSeries_eps] at hser
            exact hser
          · simp
      | inr x =>
        rcases x with ⟨idx₁, q'⟩
        cases hb : (transSubstEquiv A.numStates edges.length A'.numStates).symm b with
        | inl u =>
          rw [Matrix.fromBlocks_apply₂₁]
          dsimp only [Vmat]
          change (if edges[idx₁.1].2 = u then LinEntry.eps (A'.final q').weight
            else LinEntry.zero).toSeries = _
          split_ifs with hp
          · rcases hA'.2 q' with hw | hv
            · have h0 : (A'.final q').toSeries = 0 := (LinEntry.toSeries_eq_zero_iff _).mpr hw
              simp [hw, h0]
            · rw [LinEntry.toSeries_eps, LinEntry.toSeries_eq_of_var_none hv]
          · simp
        | inr y =>
          rcases y with ⟨idx₂, r'⟩
          rw [Matrix.fromBlocks_apply₂₂]
          dsimp only [K]
          split_ifs <;> simp
  have hK_pow : ∀ n : ℕ, ∀ x y : Fin edges.length × Fin A'.numStates,
      (K ^ n) x y = if x.1 = y.1 then (A'.toWeightedAutomaton.trans ^ n) x.2 y.2 else 0 := by
    intro n
    induction n with
    | zero =>
      intro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩
      by_cases h1 : i₁ = i₂
      · subst h1
        by_cases h2 : q₁ = q₂
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    | succ n ih =>
      intro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩
      simp only [pow_succ, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      by_cases h12 : i₁ = i₂
      · subst h12
        simp only [ite_true]
        rw [Finset.sum_eq_single i₁]
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [ih (i₁, q₁) (i₁, w)]
          simp [K]
        · intro j _ hj
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [ih (i₁, q₁) (j, w)]
          simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · simp only [h12, ite_false]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun w _ => ?_
        rw [ih (i₁, q₁) (j, w)]
        by_cases h1j : i₁ = j
        · subst h1j; simp [K, h12]
        · simp [h1j]
  have hK_star : ∀ x y : Fin edges.length × Fin A'.numStates,
      matStar K x y = if x.1 = y.1 then matStar A'.toWeightedAutomaton.trans x.2 y.2 else 0 := by
    intro x y
    rw [matStar_apply]
    simp_rw [hK_pow]
    by_cases h : x.1 = y.1
    · simp only [h, ite_true, matStar_apply]
    · simp only [h, ite_false, natInfSum_zero_mvPowerSeries]
  have hSchur : D + U * matStar K * Vmat =
      A.toWeightedAutomaton.trans.map (substVar X A'.behavior) :=
    Matrix.ext fun q u => by
      simp only [Matrix.add_apply, Matrix.map_apply, toWeightedAutomaton_trans, substVar_toSeries]
      have hUKV : (U * matStar K * Vmat) q u =
          if (A.trans q u).var = some X then
            MvPowerSeries.C ((A.trans q u).weight : ℝ≥0∞) * A'.behavior
          else 0 := by
        simp only [Matrix.mul_apply]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hterm : ∀ idx : Fin edges.length,
            (∑ r' : Fin A'.numStates,
              (∑ idx' : Fin edges.length, ∑ q' : Fin A'.numStates,
                U q (idx', q') * matStar K (idx', q') (idx, r')) * Vmat (idx, r') u) =
            if edges[idx.1] = (q, u) then
              MvPowerSeries.C ((A.trans q u).weight : ℝ≥0∞) * A'.behavior
            else 0 := by
          intro idx
          have hinner : ∀ r' : Fin A'.numStates,
              (∑ idx' : Fin edges.length, ∑ q' : Fin A'.numStates,
                U q (idx', q') * matStar K (idx', q') (idx, r')) =
              ∑ q' : Fin A'.numStates,
                U q (idx, q') * matStar A'.toWeightedAutomaton.trans q' r' := by
            intro r'
            rw [Finset.sum_eq_single idx]
            · refine Finset.sum_congr rfl fun q' _ => ?_
              rw [hK_star (idx, q') (idx, r')]
              simp
            · intro idx' _ hne
              refine Finset.sum_eq_zero fun q' _ => ?_
              rw [hK_star (idx', q') (idx, r')]
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ idx) h
          simp_rw [hinner]
          by_cases hp : edges[idx.1] = (q, u)
          · have hp1 : edges[idx.1].1 = q := congrArg Prod.fst hp
            have hp2 : edges[idx.1].2 = u := congrArg Prod.snd hp
            simp only [hp, ite_true]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            rw [behavior_eq_toWeightedAutomaton]
            rw [WeightedAutomaton.behavior_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r' _ => ?_
            simp only [U, Vmat, hp1, hp2, ite_true, toWeightedAutomaton_init,
              toWeightedAutomaton_final]
            ring
          · simp only [hp, ite_false]
            by_cases hp2 : edges[idx.1].2 = u
            · have hp1 : edges[idx.1].1 ≠ q := fun h1 => hp (Prod.ext h1 hp2)
              refine Finset.sum_eq_zero fun r' _ => ?_
              simp [U, hp1]
            · refine Finset.sum_eq_zero fun r' _ => ?_
              simp [Vmat, hp2]
        simp_rw [hterm]
        by_cases hmem : (q, u) ∈ edges
        · have hv : (A.trans q u).var = some X := ((A.mem_xEdges_iff X q u).mp hmem).1
          simp only [hv, ite_true]
          let idx₀ : Fin edges.length := ⟨edges.idxOf (q, u), List.idxOf_lt_length_iff.mpr hmem⟩
          rw [Finset.sum_eq_single idx₀]
          · have hget : edges[idx₀.1] = (q, u) :=
              List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
            simp [hget]
          · intro idx _ hne
            have hget : edges[idx.1] ≠ (q, u) := by
              intro heq
              apply hne
              ext
              have hnodup : edges.idxOf (edges[idx.1]) = idx.1 :=
                List.Nodup.idxOf_getElem (A.xEdges_nodup X) idx.1 idx.2
              rw [heq] at hnodup
              exact hnodup.symm
            simp [hget]
          · intro h; exact absurd (Finset.mem_univ idx₀) h
        · have hzero : (∑ idx : Fin edges.length,
              if edges[idx.1] = (q, u) then
                MvPowerSeries.C ((A.trans q u).weight : ℝ≥0∞) * A'.behavior
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun idx _ => ?_
            have hne : edges[idx.1] ≠ (q, u) := fun heq => hmem (heq ▸ List.getElem_mem idx.2)
            simp [hne]
          rw [hzero]
          by_cases hv : (A.trans q u).var = some X
          · have hw : (A.trans q u).weight = 0 := by
              by_contra hne
              exact hmem ((A.mem_xEdges_iff X q u).mpr ⟨hv, hne⟩)
            simp [hv, hw]
          · simp [hv]
      rw [hUKV]
      dsimp only [D]
      split_ifs <;> simp
  change (A.transSubst X A').toWeightedAutomaton.behavior =
    substVar X A'.behavior A.toWeightedAutomaton.behavior
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum, substVar_finsetSum,
    hM_eq, ← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type]
  have hinit : ∀ z : Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates),
      (A.transSubst X A').toWeightedAutomaton.init (e z) =
        (match z with | Sum.inl q => A.init q | Sum.inr _ => LinEntry.zero).toSeries := by
    intro z
    rw [toWeightedAutomaton_init]
    exact congrArg
      (fun y => (match y with | Sum.inl q => A.init q | Sum.inr _ => LinEntry.zero).toSeries)
      ((transSubstEquiv A.numStates edges.length A'.numStates).symm_apply_apply z)
  have hfinal : ∀ z : Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates),
      (A.transSubst X A').toWeightedAutomaton.final (e z) =
        (match z with | Sum.inl q => A.final q | Sum.inr _ => LinEntry.zero).toSeries := by
    intro z
    rw [toWeightedAutomaton_final]
    exact congrArg
      (fun y => (match y with | Sum.inl q => A.final q | Sum.inr _ => LinEntry.zero).toSeries)
      ((transSubstEquiv A.numStates edges.length A'.numStates).symm_apply_apply z)
  have hzero_inr : ∀ x : Fin edges.length × Fin A'.numStates,
      (∑ b : Fin A.numStates ⊕ (Fin edges.length × Fin A'.numStates),
        (A.transSubst X A').toWeightedAutomaton.init (e (Sum.inr x)) *
          matStar (N.submatrix e.symm e.symm) (e (Sum.inr x)) (e b) *
          (A.transSubst X A').toWeightedAutomaton.final (e b)) = 0 := fun x => by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hinit]
    simp
  simp_rw [hzero_inr, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sum_type, substVar_finsetSum]
  have hzero_b_inr : (∑ y : Fin edges.length × Fin A'.numStates,
      (A.transSubst X A').toWeightedAutomaton.init (e (Sum.inl q)) *
        matStar (N.submatrix e.symm e.symm) (e (Sum.inl q)) (e (Sum.inr y)) *
        (A.transSubst X A').toWeightedAutomaton.final (e (Sum.inr y))) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hfinal]
    simp
  rw [hzero_b_inr, add_zero]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [matStar_reindex e N (Sum.inl q) (Sum.inl u)]
  have htl : matStar N (Sum.inl q) (Sum.inl u) =
      matStar (A.toWeightedAutomaton.trans.map (substVar X A'.behavior)) q u := by
    have hblk := congrFun (congrFun (matStar_block_topLeft D U Vmat K) q) u
    change matStar N (Sum.inl q) (Sum.inl u) = _ at hblk
    rw [hblk, hSchur]
  rw [htl, substVar_matStar, substVar_mul, substVar_mul,
    hinit, hfinal, toWeightedAutomaton_init, toWeightedAutomaton_final,
    substVar_toSeries_of_isNormalized X A'.behavior (hA.1 q),
    substVar_toSeries_of_isNormalized X A'.behavior (hA.2 u)]

theorem transSubst_mass [DecidableEq V] {A A' : FinLinAut V}
    (hA : A.IsNormalized) (hA' : A'.IsNormalized) (hA'_mass : A'.mass = 1) (X : V) :
    (A.transSubst X A').mass = A.mass := by
  simp only [mass_eq_seriesMass]
  rw [transSubst_behavior hA hA' X]
  exact seriesMass_substVar_of_mass_one X hA'_mass A.behavior

/-! ### Gadgets for `X += Y` and `X += iid(D, Y)` (`§4.3`) -/

/-- Normalized 3-state gadget `• --Y--> • --X--> •` for `X += Y` (`main.tex:914`). -/
@[expose] def twoStepAut (Y X : V) : FinLinAut V where
  numStates := 3
  numStates_pos := by decide
  trans q r :=
    if q.1 = 0 ∧ r.1 = 1 then LinEntry.ofVar 1 Y
    else if q.1 = 1 ∧ r.1 = 2 then LinEntry.ofVar 1 X
    else LinEntry.zero
  init q := if q.1 = 0 then LinEntry.eps 1 else LinEntry.zero
  final q := if q.1 = 2 then LinEntry.eps 1 else LinEntry.zero

theorem twoStepAut_isNormalized (Y X : V) : (twoStepAut Y X).IsNormalized := by
  constructor <;> intro q <;> fin_cases q <;>
    simp [twoStepAut, LinEntry.isNormalized_eps, LinEntry.isNormalized_zero]

theorem twoStepAut_numStates (Y X : V) : (twoStepAut Y X).numStates = 3 := rfl

theorem twoStepAut_size (Y X : V) : (twoStepAut Y X).size = 2 := by
  classical
  unfold size
  have heq : (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      ((twoStepAut Y X).trans p.1 p.2).weight ≠ 0) =
      {(0, 1), (1, 2)} := by
    ext ⟨q, r⟩
    fin_cases q <;> fin_cases r <;> simp [twoStepAut]
  change (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      ((twoStepAut Y X).trans p.1 p.2).weight ≠ 0).card = 2
  rw [heq]
  decide

theorem twoStepAut_behavior (Y X : V) :
    (twoStepAut Y X).behavior = MvPowerSeries.X Y * MvPowerSeries.X X := by
  let M : Matrix (Fin 3) (Fin 3) (MvPowerSeries V ℝ≥0∞) :=
    (twoStepAut Y X).toWeightedAutomaton.trans
  have hM3 : M ^ 3 = 0 := by
    have hM2 : ∀ q r : Fin 3, (M ^ 2) q r =
        if q = 0 ∧ r = 2 then MvPowerSeries.X Y * MvPowerSeries.X X else 0 := by
      intro q r
      rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases q <;> fin_cases r <;> simp [M, twoStepAut]
    refine Matrix.ext fun q r => ?_
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hM2]
    fin_cases q <;> fin_cases r <;> simp [M, twoStepAut]
  have hpow : ∀ n ≥ 3, M ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [pow_add, hM3, mul_zero]
  rw [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_natInfSum]
  ext σ
  rw [coeff_natInfSum_mvPowerSeries]
  let term : ℕ → ℝ≥0∞ := fun n => MvPowerSeries.coeff σ
    (∑ q : Fin 3, ∑ r : Fin 3,
      (twoStepAut Y X).toWeightedAutomaton.init q * (M ^ n) q r *
        (twoStepAut Y X).toWeightedAutomaton.final r)
  change (∑' n : ℕ, term n) = _
  have hzero : ∀ n ∉ Finset.range 3, term n = 0 := by
    intro n hn
    have hge : n ≥ 3 := by simp only [Finset.mem_range, not_lt] at hn; omega
    simp only [term, hpow n hge, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      map_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : term 0 = 0 := by
    simp only [term, pow_zero, Fin.sum_univ_three, Matrix.one_apply,
      toWeightedAutomaton_init, toWeightedAutomaton_final, twoStepAut]
    simp
  have h1 : term 1 = 0 := by
    simp only [term, pow_one, Fin.sum_univ_three, toWeightedAutomaton_init,
      toWeightedAutomaton_final, M, toWeightedAutomaton_trans, twoStepAut]
    simp
  have h2 : term 2 = MvPowerSeries.coeff σ (MvPowerSeries.X Y * MvPowerSeries.X X) := by
    simp only [term, sq, Matrix.mul_apply, Fin.sum_univ_three, toWeightedAutomaton_init,
      toWeightedAutomaton_final, M, toWeightedAutomaton_trans, twoStepAut]
    simp
  rw [h0, h1, h2, zero_add, zero_add]

theorem twoStepAut_mass (Y X : V) : (twoStepAut Y X).mass = 1 := by
  rw [mass_eq_seriesMass]
  rw [twoStepAut_behavior, seriesMass_mul]
  have hX : ∀ Z : V, seriesMass (MvPowerSeries.X Z : MvPowerSeries V ℝ≥0∞) = 1 := fun Z => by
    have h1 := seriesMass_toSeries (LinEntry.ofVar 1 Z)
    rw [LinEntry.toSeries_ofVar, ENNReal.coe_one, map_one, one_mul] at h1
    simpa using h1
  rw [hX Y, hX X, mul_one]

/-- Normalized gadget `• --Y--> • • 𝒜_{D_X}` for `X += iid(D, Y)` (`main.tex:929`). -/
@[expose] def iidGadget (Y X : V) (D : DistPGA) : FinLinAut V :=
  (diracPGA 1 Y).concat (D.onVar X)

theorem iidGadget_isNormalized (Y X : V) (D : DistPGA) :
    (iidGadget Y X D).IsNormalized :=
  concat_isNormalized (diracPGA_isNormalized 1 Y) (D.onVar_isNormalized X)

theorem iidGadget_behavior (Y X : V) (D : DistPGA) :
    (iidGadget Y X D).behavior = MvPowerSeries.X Y * (D.onVar X).behavior := by
  unfold iidGadget
  rw [concat_behavior (diracPGA_isNormalized 1 Y) (D.onVar_isNormalized X), diracPGA_behavior,
    pow_one]

theorem iidGadget_mass (Y X : V) (D : DistPGA) :
    (iidGadget Y X D).mass = 1 := by
  unfold iidGadget
  rw [concat_mass (diracPGA_isNormalized 1 Y) (D.onVar_isNormalized X), diracPGA_mass,
    D.onVar_mass, mul_one]

theorem iidGadget_numStates (Y X : V) (D : DistPGA) :
    (iidGadget Y X D).numStates = 2 + D.aut.numStates := rfl

theorem iidGadget_size_le (Y X : V) (D : DistPGA) :
    (iidGadget Y X D).size ≤ 1 + D.aut.size + 2 * D.aut.numStates := by
  unfold iidGadget
  have h1 := concat_size_le (diracPGA 1 Y) (D.onVar X)
  have hdirac : (diracPGA 1 Y).size = 1 := by
    classical
    unfold size
    change (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
        ((diracPGA 1 Y).trans p.1 p.2).weight ≠ 0).card = 1
    have heq : (Finset.univ.filter fun p : Fin 2 × Fin 2 =>
        ((diracPGA 1 Y).trans p.1 p.2).weight ≠ 0) = {(0, 1)} := by
      ext ⟨q, r⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [diracPGA_trans]
      fin_cases q <;> fin_cases r <;> simp
    rw [heq]; decide
  have hdsize : (D.onVar X).size = D.aut.size := size_mapVars _ _
  have hdstates : (D.onVar X).numStates = D.aut.numStates := rfl
  have hds : (diracPGA 1 Y).numStates = 2 := rfl
  rw [hdirac, hdsize, hdstates, hds] at h1
  omega

/-! ### 4.6 Normalization `norm(𝒜)` (`main.tex:1045-1056`) -/

/-- Scale every initial weight of `A` by `c ∈ ℝ₊`. -/
@[expose] def scaleInit (c : ℝ≥0) (A : FinLinAut V) : FinLinAut V where
  numStates := A.numStates
  numStates_pos := A.numStates_pos
  trans := A.trans
  init q := (A.init q).scale c
  final := A.final

theorem scaleInit_isNormalized (c : ℝ≥0) {A : FinLinAut V} (hA : A.IsNormalized) :
    (A.scaleInit c).IsNormalized :=
  ⟨fun q => LinEntry.isNormalized_scale c (hA.1 q), hA.2⟩

theorem scaleInit_behavior (c : ℝ≥0) (A : FinLinAut V) :
    (A.scaleInit c).behavior = MvPowerSeries.C (c : ℝ≥0∞) * A.behavior := by
  have hM : (A.scaleInit c).toWeightedAutomaton.trans = A.toWeightedAutomaton.trans := by
    refine Matrix.ext (m := Fin A.numStates) (n := Fin A.numStates) fun q r => ?_
    have h1 := toWeightedAutomaton_trans (A.scaleInit c) q r
    have h2 := toWeightedAutomaton_trans A q r
    rw [h1, h2]
    rfl
  simp only [behavior_eq_toWeightedAutomaton]
  rw [WeightedAutomaton.behavior_eq_sum, WeightedAutomaton.behavior_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hi1 := toWeightedAutomaton_init (A.scaleInit c) q
  have hf1 := toWeightedAutomaton_final (A.scaleInit c) r
  have hi2 := toWeightedAutomaton_init A q
  have hf2 := toWeightedAutomaton_final A r
  rw [hi1, hf1, hi2, hf2, hM]
  dsimp only [scaleInit]
  rw [LinEntry.toSeries_scale, mul_assoc (MvPowerSeries.C _), mul_assoc (MvPowerSeries.C _)]
  rfl

/-- Posterior normalization `norm(𝒜)` (`main.tex:1048-1056`): scales initial weights by `M_𝒜⁻¹`,
producing a normalized proper PGA of mass `1` whenever `0 < A.mass` and `A.mass ≠ ⊤`. -/
noncomputable def normalizePGA (A : FinLinAut V) : FinLinAut V :=
  A.scaleInit (A.mass⁻¹).toNNReal

theorem normalizePGA_isNormalized {A : FinLinAut V} (hA : A.IsNormalized) :
    A.normalizePGA.IsNormalized :=
  scaleInit_isNormalized _ hA

theorem normalizePGA_behavior {A : FinLinAut V} (hpos : 0 < A.mass) :
    A.normalizePGA.behavior = MvPowerSeries.C A.mass⁻¹ * A.behavior := by
  unfold normalizePGA
  rw [scaleInit_behavior, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hpos.ne')]

theorem normalizePGA_mass {A : FinLinAut V} (hpos : 0 < A.mass) (hfin : A.mass ≠ ⊤) :
    A.normalizePGA.mass = 1 := by
  rw [mass_eq_seriesMass]
  rw [normalizePGA_behavior hpos, seriesMass_C_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin

theorem normalizePGA_numStates (A : FinLinAut V) : A.normalizePGA.numStates = A.numStates := by
  unfold normalizePGA scaleInit
  change A.numStates = A.numStates
  rfl

theorem normalizePGA_size (A : FinLinAut V) : A.normalizePGA.size = A.size := by
  rw [size_eq_card A.normalizePGA, size_eq_card A]
  unfold normalizePGA scaleInit
  rfl

end FinLinAut

end Papers.arxiv_2509_15074
