module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2505_16955.PreliminaryAndLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen

/-!
# Continuous Coxeter Mutation Action and Topological Boundedness Below Four

Formalizes Remark (2) in Section 4 (`main.tex` lines 732--745) of `arXiv:2505.16955v3`: defines the
universal rank-3 Coxeter mutation group
`MutationGroup := Monoid.CoprodI (fun _ : Fin 3 ↦ Multiplicative (ZMod 2))` and its continuous
action on skew-symmetric `3 × 3` real matrices and $\mathbb{R}^3$, proves orbit agreement with
`Matrix.orderedMutationClass`, proves boundedness of the acyclic sublevel set $X$, shows that
$Y \setminus S$ ($S = \{(\pm 2, \pm 2, \pm 2)\}$, $|S| = 8$) has a unique bounded connected
component `cyclicBoundedRegion`, and deduces that every mutation-acyclic rank-3 real quiver with
$C(B) < 4$ is mutation-bounded with all orbit norms strictly below $2$.

## Main declarations

- `Papers.arxiv_2505_16955.MutationGroup`,
  `Papers.arxiv_2505_16955.instMulActionMutationGroupSkew`,
  `Papers.arxiv_2505_16955.instMulActionMutationGroupTriple`,
  `Papers.arxiv_2505_16955.orbit_mutationGroup_eq_orderedMutationClass`,
  `Papers.arxiv_2505_16955.continuous_smul_mutationGroup`
- `Papers.arxiv_2505_16955.acyclicMarkovSublevel`,
  `Papers.arxiv_2505_16955.cyclicMarkovSublevel`,
  `Papers.arxiv_2505_16955.markovSingularSet`,
  `Papers.arxiv_2505_16955.cyclicBoundedRegion`,
  `Papers.arxiv_2505_16955.ncard_markovSingularSet`
- `Papers.arxiv_2505_16955.isBounded_acyclicMarkovSublevel`,
  `Papers.arxiv_2505_16955.isConnected_cyclicBoundedRegion`,
  `Papers.arxiv_2505_16955.isBounded_connectedComponentIn_cyclicMarkovSublevel_diff_iff`
- `Papers.arxiv_2505_16955.quiverNorm_lt_two_of_isMutationAcyclic_of_markovConstant_lt_four`,
  `Papers.arxiv_2505_16955.isMutationBounded_of_isMutationAcyclic_of_markovConstant_lt_four`

## Source correspondence

- `main.tex` lines 732--745 (Remark 2, continuous $G = \mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2$
  action, sublevel sets $X, Y$, singular set $S$, unique bounded component of $Y \setminus S$, and
  topological boundedness for mutation-acyclic quivers with $C(Q) < 4$).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix Set
open scoped ENNReal Topology

noncomputable section

/-! ### Continuous `ℤ₂ * ℤ₂ * ℤ₂` Action and Topological Boundedness for `C < 4` -/

/-- Universal rank-3 Coxeter mutation group `ℤ₂ * ℤ₂ * ℤ₂`, realized as the coproduct of three
copies of `Multiplicative (ZMod 2)`. -/
abbrev MutationGroup := Monoid.CoprodI fun _ : Fin 3 ↦ Multiplicative (ZMod 2)

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private lemma multiplicative_zmod2_cases (m : Multiplicative (ZMod 2)) :
    m = 1 ∨ m = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases zmod2_cases (Multiplicative.toAdd m) with h | h
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · exact Or.inr (Multiplicative.toAdd.injective h)

/-- Involution on skew-symmetric `3 × 3` real matrices induced by single-step mutation at `k`. -/
def mutationStepPerm (k : Fin 3) :
    Equiv.Perm {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} where
  toFun B := ⟨B.1.orderedMatrixMutation k, skewSymm_orderedMatrixMutation B.2 k⟩
  invFun B := ⟨B.1.orderedMatrixMutation k, skewSymm_orderedMatrixMutation B.2 k⟩
  left_inv B := Subtype.ext (orderedMatrixMutation_involutive k B.1)
  right_inv B := Subtype.ext (orderedMatrixMutation_involutive k B.1)

@[simp, grind =] theorem coe_mutationStepPerm_apply (k : Fin 3)
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    (mutationStepPerm k B).1 = B.1.orderedMatrixMutation k := by rfl

/-- Homomorphism from the `k`-th `Multiplicative (ZMod 2)` factor into the permutation group of
skew-symmetric `3 × 3` real matrices. -/
def mutationFactorHom (k : Fin 3) :
    Multiplicative (ZMod 2) →*
      Equiv.Perm {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} where
  toFun m := if Multiplicative.toAdd m = 0 then 1 else mutationStepPerm k
  map_one' := rfl
  map_mul' x y := by
    rcases multiplicative_zmod2_cases x with rfl | rfl <;>
      rcases multiplicative_zmod2_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (Multiplicative.toAdd
          (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 0) = True := by
        decide
      have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0) = False := by
        decide
      simp only [h11, h1, ↓reduceIte]
      exact Equiv.ext fun B ↦ Subtype.ext (orderedMatrixMutation_involutive k B.1).symm

/-- Universal coproduct homomorphism from `MutationGroup` into the permutation group of
skew-symmetric `3 × 3` real matrices. -/
def mutationGroupHom :
    MutationGroup →* Equiv.Perm {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} :=
  Monoid.CoprodI.lift mutationFactorHom

theorem mutationGroupHom_def :
    mutationGroupHom = Monoid.CoprodI.lift mutationFactorHom := by rfl

/-- Canonical `MutationGroup` action on skew-symmetric `3 × 3` real matrices. -/
scoped instance instMulActionMutationGroupSkew :
    MulAction MutationGroup {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} where
  smul g B := mutationGroupHom g B
  one_smul B := by change mutationGroupHom 1 B = B; simp
  mul_smul g₁ g₂ B := by
    change mutationGroupHom (g₁ * g₂) B = mutationGroupHom g₁ (mutationGroupHom g₂ B)
    simp [Equiv.Perm.mul_apply]

theorem smul_mutationGroup_skew_def (g : MutationGroup)
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    g • B = mutationGroupHom g B := by rfl

/-- Canonical linear coordinate equivalence `{B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} ≃ ℝ × ℝ × ℝ`
sending `B` to `(B 0 1, B 1 2, B 0 2)`. -/
def skewQuiverEquivTriple :
    {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} ≃ ℝ × ℝ × ℝ where
  toFun B := (B.1 0 1, B.1 1 2, B.1 0 2)
  invFun v := ⟨signedQuiverMatrix v.1 v.2.1 v.2.2, skewSymm_signedQuiverMatrix v.1 v.2.1 v.2.2⟩
  left_inv B := Subtype.ext (eq_signedQuiverMatrix_of_skewSymm B.2).symm
  right_inv v := by rcases v with ⟨x, y, z⟩; simp

@[simp, grind =] theorem skewQuiverEquivTriple_apply
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    skewQuiverEquivTriple B = (B.1 0 1, B.1 1 2, B.1 0 2) := by rfl

@[simp, grind =] theorem coe_skewQuiverEquivTriple_symm (v : ℝ × ℝ × ℝ) :
    (skewQuiverEquivTriple.symm v).1 = signedQuiverMatrix v.1 v.2.1 v.2.2 := by rfl

/-- Induced `MutationGroup` action on `ℝ × ℝ × ℝ` via `skewQuiverEquivTriple`. -/
scoped instance instMulActionMutationGroupTriple : MulAction MutationGroup (ℝ × ℝ × ℝ) where
  smul g v := skewQuiverEquivTriple (g • skewQuiverEquivTriple.symm v)
  one_smul v := by
    change skewQuiverEquivTriple ((1 : MutationGroup) • skewQuiverEquivTriple.symm v) = v
    rw [one_smul, Equiv.apply_symm_apply]
  mul_smul g₁ g₂ v := by
    change skewQuiverEquivTriple ((g₁ * g₂) • skewQuiverEquivTriple.symm v) =
      skewQuiverEquivTriple (g₁ • skewQuiverEquivTriple.symm
        (skewQuiverEquivTriple (g₂ • skewQuiverEquivTriple.symm v)))
    rw [Equiv.symm_apply_apply, mul_smul]

theorem skewQuiverEquivTriple_smul (g : MutationGroup)
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    skewQuiverEquivTriple (g • B) = g • skewQuiverEquivTriple B := by
  change skewQuiverEquivTriple (g • B) =
    skewQuiverEquivTriple (g • skewQuiverEquivTriple.symm (skewQuiverEquivTriple B))
  rw [Equiv.symm_apply_apply]

/-- `k`-th involutive Coxeter generator of `MutationGroup`. -/
def mutationGen (k : Fin 3) : MutationGroup :=
  Monoid.CoprodI.of (i := k) (Multiplicative.ofAdd (1 : ZMod 2))

theorem mutationGen_def (k : Fin 3) :
    mutationGen k = Monoid.CoprodI.of (i := k) (Multiplicative.ofAdd (1 : ZMod 2)) := by rfl

@[simp, grind =] theorem coe_mutationGen_smul (k : Fin 3)
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    (mutationGen k • B).1 = B.1.orderedMatrixMutation k := by
  have h1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0) = False := by decide
  change (mutationGroupHom (Monoid.CoprodI.of (i := k) (Multiplicative.ofAdd (1 : ZMod 2))) B).1 = _
  rw [mutationGroupHom_def, Monoid.CoprodI.lift_of]
  change ((if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1
    else mutationStepPerm k) B).1 = _
  simp only [h1, ↓reduceIte, coe_mutationStepPerm_apply]

/-- Group element of `MutationGroup` realizing left-to-right iterated mutation along `w`. -/
def wordToMutationGroup : List (Fin 3) → MutationGroup
  | [] => 1
  | k :: w => wordToMutationGroup w * mutationGen k

@[simp, grind =] theorem wordToMutationGroup_nil : wordToMutationGroup [] = 1 := by rfl

@[simp, grind =] theorem wordToMutationGroup_cons (k : Fin 3) (w : List (Fin 3)) :
    wordToMutationGroup (k :: w) = wordToMutationGroup w * mutationGen k := by rfl

@[simp, grind =] theorem coe_wordToMutationGroup_smul (w : List (Fin 3))
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    (wordToMutationGroup w • B).1 = B.1.orderedMatrixAtWord w := by
  induction w generalizing B with
  | nil => rw [wordToMutationGroup_nil, one_smul, orderedMatrixAtWord_nil]
  | cons k w ih =>
    rw [wordToMutationGroup_cons, mul_smul, ih, coe_mutationGen_smul, orderedMatrixAtWord_cons]

private lemma coe_smul_mem_orderedMutationClass (g : MutationGroup)
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    (g • B).1 ∈ B.1.orderedMutationClass := by
  induction g using Monoid.CoprodI.induction_on generalizing B with
  | one => rw [one_smul]; exact B.1.self_mem_orderedMutationClass
  | of k m =>
    rcases multiplicative_zmod2_cases m with rfl | rfl
    · rw [map_one, one_smul]; exact B.1.self_mem_orderedMutationClass
    · change (mutationGen k • B).1 ∈ _
      rw [coe_mutationGen_smul]
      exact B.1.orderedMatrixMutation_mem_orderedMutationClass k
  | mul x y ihx ihy =>
    rw [mul_smul, ← orderedMutationClass_eq_of_mem (ihy B)]
    exact ihx (y • B)

/-- The `MutationGroup` orbit of a skew-symmetric `3 × 3` real matrix agrees with its
`orderedMutationClass`. -/
theorem orbit_mutationGroup_eq_orderedMutationClass
    (B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B}) :
    Subtype.val '' MulAction.orbit MutationGroup B = B.1.orderedMutationClass := by
  ext A
  refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact coe_smul_mem_orderedMutationClass g B
  · rcases mem_orderedMutationClass_iff.mp hA with ⟨w, rfl⟩
    exact ⟨wordToMutationGroup w • B, ⟨wordToMutationGroup w, rfl⟩,
      coe_wordToMutationGroup_smul w B⟩

/-- Every element of `MutationGroup` acts continuously on skew-symmetric `3 × 3` real matrices. -/
theorem continuous_smul_mutationGroup (g : MutationGroup) :
    Continuous fun B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} ↦ g • B := by
  induction g using Monoid.CoprodI.induction_on with
  | one =>
    simp only [one_smul]
    exact continuous_id
  | of k m =>
    rcases multiplicative_zmod2_cases m with rfl | rfl
    · simp only [map_one, one_smul]
      exact continuous_id
    · have heq : (fun B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} ↦ mutationGen k • B) =
          fun B ↦ ⟨B.1.orderedMatrixMutation k, skewSymm_orderedMatrixMutation B.2 k⟩ :=
        funext fun B ↦ Subtype.ext (coe_mutationGen_smul k B)
      change Continuous fun B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} ↦ mutationGen k • B
      rw [heq]
      exact Continuous.subtype_mk ((continuous_orderedMatrixMutation k).comp continuous_subtype_val)
        fun B ↦ skewSymm_orderedMatrixMutation B.2 k
  | mul x y ihx ihy =>
    have heq : (fun B : {B : Matrix (Fin 3) (Fin 3) ℝ // Bᵀ = -B} ↦ (x * y) • B) =
        (fun B ↦ x • B) ∘ (fun B ↦ y • B) := funext fun B ↦ mul_smul x y B
    rw [heq]
    exact ihx.comp ihy

private lemma continuous_skewQuiverEquivTriple : Continuous skewQuiverEquivTriple :=
  (continuous_subtype_val.matrix_elem 0 1).prodMk
    ((continuous_subtype_val.matrix_elem 1 2).prodMk (continuous_subtype_val.matrix_elem 0 2))

private lemma continuous_skewQuiverEquivTriple_symm : Continuous skewQuiverEquivTriple.symm := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have h1 : Continuous fun v : ℝ × ℝ × ℝ ↦ v.1 := continuous_fst
  have h2 : Continuous fun v : ℝ × ℝ × ℝ ↦ v.2.1 := continuous_snd.fst
  have h3 : Continuous fun v : ℝ × ℝ × ℝ ↦ v.2.2 := continuous_snd.snd
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      signedQuiverMatrix_zero_zero, signedQuiverMatrix_one_one, signedQuiverMatrix_two_two,
      signedQuiverMatrix_zero_one, signedQuiverMatrix_one_zero, signedQuiverMatrix_one_two,
      signedQuiverMatrix_two_one, signedQuiverMatrix_zero_two, signedQuiverMatrix_two_zero]
  exacts [continuous_const, h1, h3, h1.neg, continuous_const, h2, h3.neg, h2.neg, continuous_const]

/-- Every element of `MutationGroup` acts continuously on `ℝ × ℝ × ℝ`. -/
theorem continuous_smul_mutationGroup_triple (g : MutationGroup) :
    Continuous fun v : ℝ × ℝ × ℝ ↦ g • v :=
  continuous_skewQuiverEquivTriple.comp
    ((continuous_smul_mutationGroup g).comp continuous_skewQuiverEquivTriple_symm)

/-- Acyclic Markov sublevel set
`X = {v ∈ ℝ³ | v₁² + v₂² + v₃² + |v₁ v₂ v₃| ≤ 4}`. -/
def acyclicMarkovSublevel : Set (ℝ × ℝ × ℝ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 + |v.1 * v.2.1 * v.2.2| ≤ 4}

/-- Cyclic Markov sublevel set
`Y = {v ∈ ℝ³ | v₁² + v₂² + v₃² - |v₁ v₂ v₃| ≤ 4}`. -/
def cyclicMarkovSublevel : Set (ℝ × ℝ × ℝ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - |v.1 * v.2.1 * v.2.2| ≤ 4}

/-- Singular 8-point set `S = {(±2, ±2, ±2)}` of the cyclic Markov surface `C = 4`. -/
def markovSingularSet : Set (ℝ × ℝ × ℝ) :=
  {v | |v.1| = 2 ∧ |v.2.1| = 2 ∧ |v.2.2| = 2}

/-- Bounded region `{v ∈ Y \ S | max |v₁| (max |v₂| |v₃|) ≤ 2}` inside `Y \ S`. -/
def cyclicBoundedRegion : Set (ℝ × ℝ × ℝ) :=
  {v ∈ cyclicMarkovSublevel \ markovSingularSet | max |v.1| (max |v.2.1| |v.2.2|) ≤ 2}

theorem acyclicMarkovSublevel_def :
    acyclicMarkovSublevel =
      {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 + |v.1 * v.2.1 * v.2.2| ≤ 4} := by rfl

theorem cyclicMarkovSublevel_def :
    cyclicMarkovSublevel =
      {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - |v.1 * v.2.1 * v.2.2| ≤ 4} := by rfl

theorem markovSingularSet_def :
    markovSingularSet = {v | |v.1| = 2 ∧ |v.2.1| = 2 ∧ |v.2.2| = 2} := by rfl

theorem cyclicBoundedRegion_def :
    cyclicBoundedRegion =
      {v ∈ cyclicMarkovSublevel \ markovSingularSet | max |v.1| (max |v.2.1| |v.2.2|) ≤ 2} := by
  rfl

@[simp, grind =] theorem mem_acyclicMarkovSublevel_iff {v : ℝ × ℝ × ℝ} :
    v ∈ acyclicMarkovSublevel ↔
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 + |v.1 * v.2.1 * v.2.2| ≤ 4 := by rfl

@[simp, grind =] theorem mem_cyclicMarkovSublevel_iff {v : ℝ × ℝ × ℝ} :
    v ∈ cyclicMarkovSublevel ↔
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - |v.1 * v.2.1 * v.2.2| ≤ 4 := by rfl

@[simp, grind =] theorem mem_markovSingularSet_iff {v : ℝ × ℝ × ℝ} :
    v ∈ markovSingularSet ↔ |v.1| = 2 ∧ |v.2.1| = 2 ∧ |v.2.2| = 2 := by rfl

@[simp, grind =] theorem mem_cyclicBoundedRegion_iff {v : ℝ × ℝ × ℝ} :
    v ∈ cyclicBoundedRegion ↔
      v ∈ cyclicMarkovSublevel \ markovSingularSet ∧ max |v.1| (max |v.2.1| |v.2.2|) ≤ 2 := by rfl

/-- Explicit 8-element `Finset` `{-2, 2} ×ˢ ({-2, 2} ×ˢ {-2, 2})` representing `markovSingularSet`.
-/
def markovSingularFinset : Finset (ℝ × ℝ × ℝ) := by
  classical
  exact ({(-2 : ℝ), 2} : Finset ℝ) ×ˢ (({(-2 : ℝ), 2} : Finset ℝ) ×ˢ ({(-2 : ℝ), 2} : Finset ℝ))

theorem coe_markovSingularFinset :
    (markovSingularFinset : Set (ℝ × ℝ × ℝ)) = markovSingularSet := by
  classical
  ext ⟨x, y, z⟩
  simp only [markovSingularFinset, Finset.coe_product, Finset.coe_insert, Finset.coe_singleton,
    mem_prod, mem_insert_iff, mem_singleton_iff, mem_markovSingularSet_iff,
    abs_eq (by norm_num : (0 : ℝ) ≤ 2)]
  tauto

/-- The singular set `markovSingularSet = {(±2, ±2, ±2)}` has cardinality `8`. -/
theorem ncard_markovSingularSet : markovSingularSet.ncard = 8 := by
  classical
  rw [← coe_markovSingularFinset, Set.ncard_coe_finset]
  have h2 : ({(-2 : ℝ), 2} : Finset ℝ).card = 2 :=
    Finset.card_pair (by norm_num : (-2 : ℝ) ≠ 2)
  simp [markovSingularFinset, Finset.card_product, h2]

theorem markovSingularSet_subset_cyclicMarkovSublevel :
    markovSingularSet ⊆ cyclicMarkovSublevel := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  rw [mem_cyclicMarkovSublevel_iff]
  have h1 : x ^ 2 = 4 := by rw [← sq_abs, hx]; norm_num
  have h2 : y ^ 2 = 4 := by rw [← sq_abs, hy]; norm_num
  have h3 : z ^ 2 = 4 := by rw [← sq_abs, hz]; norm_num
  have hp : |x * y * z| = 8 := by rw [abs_mul, abs_mul, hx, hy, hz]; norm_num
  linarith

/-- Every point of `acyclicMarkovSublevel` has all coordinates bounded by `2` in absolute value. -/
theorem abs_le_two_of_mem_acyclicMarkovSublevel {v : ℝ × ℝ × ℝ} (hv : v ∈ acyclicMarkovSublevel) :
    |v.1| ≤ 2 ∧ |v.2.1| ≤ 2 ∧ |v.2.2| ≤ 2 := by
  rw [mem_acyclicMarkovSublevel_iff] at hv
  have habs : 0 ≤ |v.1 * v.2.1 * v.2.2| := abs_nonneg _
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2],
      by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2],
      by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1],
      by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]⟩⟩

private lemma isBounded_box_two :
    Bornology.IsBounded (Icc (-2 : ℝ) 2 ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).isBounded

/-- The acyclic Markov sublevel set `acyclicMarkovSublevel` is bounded in `ℝ × ℝ × ℝ`. -/
theorem isBounded_acyclicMarkovSublevel : Bornology.IsBounded acyclicMarkovSublevel := by
  refine isBounded_box_two.subset fun v hv ↦ ?_
  obtain ⟨h1, h2, h3⟩ := abs_le_two_of_mem_acyclicMarkovSublevel hv
  exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩

/-- `cyclicBoundedRegion` is bounded in `ℝ × ℝ × ℝ`. -/
theorem isBounded_cyclicBoundedRegion : Bornology.IsBounded cyclicBoundedRegion := by
  refine isBounded_box_two.subset fun v hv ↦ ?_
  have hm := hv.2
  rw [max_le_iff, max_le_iff] at hm
  exact ⟨abs_le.mp hm.1, abs_le.mp hm.2.1, abs_le.mp hm.2.2⟩

private lemma mid_mul_min_lt_four_of_mem_cyclicBoundedRegion {v : ℝ × ℝ × ℝ}
    (hv : v ∈ cyclicBoundedRegion) :
    midWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) *
      minWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) < 4 := by
  set B := signedQuiverMatrix v.1 v.2.1 v.2.2
  have hM : maxWeight B ≤ 2 := by simpa [B, maxWeight_def] using hv.2
  have hmn0 : 0 ≤ minWeight B := minWeight_nonneg B
  have hmd_le : midWeight B ≤ 2 := (midWeight_le_maxWeight B).trans hM
  have hmn_le : minWeight B ≤ 2 := (minWeight_le_midWeight B).trans hmd_le
  have hmn_lt : minWeight B < 2 := by
    refine lt_of_le_of_ne hmn_le fun hmn2 ↦ hv.1.2 ?_
    have hmd2 : midWeight B = 2 := le_antisymm hmd_le (hmn2 ▸ minWeight_le_midWeight B)
    have hmx2 : maxWeight B = 2 := le_antisymm hM (hmd2 ▸ midWeight_le_maxWeight B)
    rw [mem_markovSingularSet_iff]
    rcases sortedWeights_perm_cases B with
      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
      simp only [B, signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
        signedQuiverMatrix_two_zero, abs_neg] at e1 e2 e3 <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  nlinarith [midWeight_nonneg B]

private lemma four_lt_mid_mul_min_of_mem_diff_cyclicBoundedRegion {v : ℝ × ℝ × ℝ}
    (hv : v ∈ (cyclicMarkovSublevel \ markovSingularSet) \ cyclicBoundedRegion) :
    4 < midWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) *
          minWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) ∧
      8 < |v.1 * v.2.1 * v.2.2| := by
  set B := signedQuiverMatrix v.1 v.2.1 v.2.2
  have hM : 2 < maxWeight B := by
    by_contra hle
    exact hv.2 ⟨hv.1, by simpa [B, maxWeight_def] using not_lt.mp hle⟩
  have hY : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - |v.1 * v.2.1 * v.2.2| ≤ 4 := hv.1.1
  have hsq : maxWeight B ^ 2 + midWeight B ^ 2 + minWeight B ^ 2 =
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by
    simpa [B] using sum_sq_sortedWeights B
  have hpr : maxWeight B * midWeight B * minWeight B = |v.1 * v.2.1 * v.2.2| := by
    simpa [B, abs_mul] using prod_sortedWeights B
  have hineq : maxWeight B ^ 2 + (midWeight B - minWeight B) ^ 2 -
      (maxWeight B - 2) * (midWeight B * minWeight B) ≤ 4 := by linarith
  have hqr : maxWeight B + 2 ≤ midWeight B * minWeight B := by
    nlinarith [sq_nonneg (midWeight B - minWeight B)]
  exact ⟨by linarith, by nlinarith⟩

/-- `cyclicBoundedRegion` is clopen inside the punctured sublevel set
`cyclicMarkovSublevel \ markovSingularSet`. -/
theorem isClopen_preimage_cyclicBoundedRegion :
    IsClopen ((Subtype.val : ↥(cyclicMarkovSublevel \ markovSingularSet) → ℝ × ℝ × ℝ) ⁻¹'
      cyclicBoundedRegion) := by
  let f : ℝ × ℝ × ℝ → ℝ := fun v ↦
    midWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) *
      minWeight (signedQuiverMatrix v.1 v.2.1 v.2.2)
  have hf : Continuous f := by
    have ha : Continuous fun v : ℝ × ℝ × ℝ ↦ |v.1| := continuous_fst.abs
    have hb : Continuous fun v : ℝ × ℝ × ℝ ↦ |v.2.1| := continuous_snd.fst.abs
    have hc : Continuous fun v : ℝ × ℝ × ℝ ↦ |v.2.2| := continuous_snd.snd.abs
    have hmx : Continuous fun v : ℝ × ℝ × ℝ ↦ maxWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) := by
      simpa only [maxWeight_def, signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
        signedQuiverMatrix_two_zero, abs_neg] using ha.max (hb.max hc)
    have hmn : Continuous fun v : ℝ × ℝ × ℝ ↦ minWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) := by
      simpa only [minWeight_def, signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
        signedQuiverMatrix_two_zero, abs_neg] using ha.min (hb.min hc)
    have hmd : Continuous fun v : ℝ × ℝ × ℝ ↦ midWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) := by
      have heq : (fun v : ℝ × ℝ × ℝ ↦ midWeight (signedQuiverMatrix v.1 v.2.1 v.2.2)) =
          fun v ↦ |v.1| + |v.2.1| + |v.2.2| - maxWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) -
            minWeight (signedQuiverMatrix v.1 v.2.1 v.2.2) := by
        funext v; simp [midWeight_def]
      rw [heq]
      exact (((ha.add hb).add hc).sub hmx).sub hmn
    exact hmd.mul hmn
  let g : ↥(cyclicMarkovSublevel \ markovSingularSet) → ℝ := fun x ↦ f x.1
  have hg : Continuous g := hf.comp continuous_subtype_val
  have heq_lt : Subtype.val ⁻¹' cyclicBoundedRegion = {x | g x < 4} := by
    ext x
    refine ⟨fun hx ↦ mid_mul_min_lt_four_of_mem_cyclicBoundedRegion hx, fun hlt ↦ ?_⟩
    by_contra hx
    exact not_lt_of_ge hlt.le (four_lt_mid_mul_min_of_mem_diff_cyclicBoundedRegion ⟨x.2, hx⟩).1
  have heq_le : Subtype.val ⁻¹' cyclicBoundedRegion = {x | g x ≤ 4} := by
    ext x
    refine ⟨fun hx ↦ (mid_mul_min_lt_four_of_mem_cyclicBoundedRegion hx).le, fun hle ↦ ?_⟩
    by_contra hx
    exact not_lt_of_ge hle (four_lt_mid_mul_min_of_mem_diff_cyclicBoundedRegion ⟨x.2, hx⟩).1
  exact ⟨heq_le ▸ isClosed_le hg continuous_const, heq_lt ▸ isOpen_lt hg continuous_const⟩

theorem zero_mem_cyclicBoundedRegion : (0 : ℝ × ℝ × ℝ) ∈ cyclicBoundedRegion := by
  simp [cyclicBoundedRegion_def, cyclicMarkovSublevel_def, markovSingularSet_def]

theorem smul_mem_cyclicBoundedRegion {v : ℝ × ℝ × ℝ} (hv : v ∈ cyclicBoundedRegion) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • v ∈ cyclicBoundedRegion := by
  rcases v with ⟨x, y, z⟩
  have hm := hv.2
  rw [max_le_iff, max_le_iff] at hm
  have hY : x ^ 2 + y ^ 2 + z ^ 2 - |x * y * z| ≤ 4 := hv.1.1
  have hP8 : |x * y * z| ≤ 8 := by
    rw [abs_mul, abs_mul]
    have hxy : |x| * |y| ≤ 4 := by nlinarith [abs_nonneg x, abs_nonneg y]
    nlinarith [abs_nonneg z]
  have habs_t : |(t * x) * (t * y) * (t * z)| = t ^ 3 * |x * y * z| := by
    have : (t * x) * (t * y) * (t * z) = t ^ 3 * (x * y * z) := by ring
    rw [this, abs_mul, abs_of_nonneg (pow_nonneg ht0 3)]
  have hsub : (t * x) ^ 2 + (t * y) ^ 2 + (t * z) ^ 2 - |(t * x) * (t * y) * (t * z)| ≤ 4 := by
    rw [habs_t]
    have h1 : (t * x) ^ 2 + (t * y) ^ 2 + (t * z) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
    have h2 : t ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ t ^ 2 * (4 + |x * y * z|) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : |x * y * z| * (t ^ 2 * (1 - t)) ≤ 8 * (t ^ 2 * (1 - t)) :=
      mul_le_mul_of_nonneg_right hP8 (mul_nonneg (sq_nonneg t) (by linarith))
    have h4 : 4 - (4 * t ^ 2 + 8 * (t ^ 2 * (1 - t))) = 4 * (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have h5 : 0 ≤ 4 * (1 - t) ^ 2 * (1 + 2 * t) := by positivity
    linarith
  have hmax_t : max |t * x| (max |t * y| |t * z|) ≤ 2 := by
    rw [max_le_iff, max_le_iff]
    simp only [abs_mul, abs_of_nonneg ht0]
    exact ⟨by nlinarith [abs_nonneg x], by nlinarith [abs_nonneg y], by nlinarith [abs_nonneg z]⟩
  have hnotS : (t * x, t * y, t * z) ∉ markovSingularSet := by
    rintro ⟨hx2, hy2, hz2⟩
    rw [abs_mul, abs_of_nonneg ht0] at hx2 hy2 hz2
    exact hv.1.2 ⟨le_antisymm hm.1 (by nlinarith [abs_nonneg x]),
      le_antisymm hm.2.1 (by nlinarith [abs_nonneg y]),
      le_antisymm hm.2.2 (by nlinarith [abs_nonneg z])⟩
  exact ⟨⟨hsub, hnotS⟩, hmax_t⟩

/-- `cyclicBoundedRegion` is connected in `ℝ × ℝ × ℝ`. -/
theorem isConnected_cyclicBoundedRegion : IsConnected cyclicBoundedRegion := by
  refine ⟨⟨0, zero_mem_cyclicBoundedRegion⟩, isPreconnected_of_forall_pair fun a ha b hb ↦ ?_⟩
  let seg (v : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) := (fun t : ℝ ↦ t • v) '' Icc (0 : ℝ) 1
  have hseg_pre (v : ℝ × ℝ × ℝ) : IsPreconnected (seg v) :=
    isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
  have hseg_sub {v : ℝ × ℝ × ℝ} (hv : v ∈ cyclicBoundedRegion) : seg v ⊆ cyclicBoundedRegion := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact smul_mem_cyclicBoundedRegion hv ht0 ht1
  have h0_mem (v : ℝ × ℝ × ℝ) : (0 : ℝ × ℝ × ℝ) ∈ seg v :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ v⟩
  have hv_mem (v : ℝ × ℝ × ℝ) : v ∈ seg v :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ v⟩
  exact ⟨seg a ∪ seg b, union_subset (hseg_sub ha) (hseg_sub hb),
    Or.inl (hv_mem a), Or.inr (hv_mem b),
    (hseg_pre a).union 0 (h0_mem a) (h0_mem b) (hseg_pre b)⟩

/-- Every point `v ∈ cyclicBoundedRegion` has connected component in `Y \ S` equal to
`cyclicBoundedRegion`. -/
theorem connectedComponentIn_eq_cyclicBoundedRegion {v : ℝ × ℝ × ℝ}
    (hv : v ∈ cyclicBoundedRegion) :
    connectedComponentIn (cyclicMarkovSublevel \ markovSingularSet) v = cyclicBoundedRegion := by
  refine Subset.antisymm ?_
    (isConnected_cyclicBoundedRegion.isPreconnected.subset_connectedComponentIn hv fun _ h ↦ h.1)
  rw [connectedComponentIn_eq_image hv.1]
  have hsub : connectedComponent (⟨v, hv.1⟩ : ↥(cyclicMarkovSublevel \ markovSingularSet)) ⊆
      Subtype.val ⁻¹' cyclicBoundedRegion :=
    isPreconnected_connectedComponent.subset_isClopen isClopen_preimage_cyclicBoundedRegion
      ⟨⟨v, hv.1⟩, mem_connectedComponent, hv⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hsub hx

private lemma ray_mem_diff_cyclicBoundedRegion {v : ℝ × ℝ × ℝ}
    (hv : v ∈ (cyclicMarkovSublevel \ markovSingularSet) \ cyclicBoundedRegion) {s : ℝ}
    (hs : 1 ≤ s) :
    s • v ∈ (cyclicMarkovSublevel \ markovSingularSet) \ cyclicBoundedRegion := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hP8 : 8 < |v.1 * v.2.1 * v.2.2| :=
    (four_lt_mid_mul_min_of_mem_diff_cyclicBoundedRegion hv).2
  rcases v with ⟨x, y, z⟩
  have hM : 2 < max |x| (max |y| |z|) := by
    by_contra hle; exact hv.2 ⟨hv.1, not_lt.mp hle⟩
  have hMs : 2 < max |s * x| (max |s * y| |s * z|) := by
    have heq : max |s * x| (max |s * y| |s * z|) = s * max |x| (max |y| |z|) := by
      simp only [abs_mul, abs_of_nonneg hs0, mul_max_of_nonneg _ _ hs0]
    rw [heq]; nlinarith
  have hY : x ^ 2 + y ^ 2 + z ^ 2 - |x * y * z| ≤ 4 := hv.1.1
  have habs_s : |(s * x) * (s * y) * (s * z)| = s ^ 3 * |x * y * z| := by
    have : (s * x) * (s * y) * (s * z) = s ^ 3 * (x * y * z) := by ring
    rw [this, abs_mul, abs_of_nonneg (pow_nonneg hs0 3)]
  have hsub : (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 - |(s * x) * (s * y) * (s * z)| ≤ 4 := by
    rw [habs_s]
    have h1 : (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
    have h2 : s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ s ^ 2 * (4 + |x * y * z|) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    have h3 : 8 * (s ^ 2 * (s - 1)) ≤ |x * y * z| * (s ^ 2 * (s - 1)) :=
      mul_le_mul_of_nonneg_right hP8.le (mul_nonneg (sq_nonneg s) (by linarith))
    have h4 : 4 - (4 * s ^ 2 - 8 * s ^ 2 * (s - 1)) = 4 * (s - 1) ^ 2 * (2 * s + 1) := by ring
    have h5 : 0 ≤ 4 * (s - 1) ^ 2 * (2 * s + 1) := by positivity
    linarith
  have hnotS : (s * x, s * y, s * z) ∉ markovSingularSet := by
    rintro ⟨hx2, hy2, hz2⟩
    rw [hx2, hy2, hz2] at hMs
    norm_num at hMs
  exact ⟨⟨hsub, hnotS⟩, fun hB ↦ not_le_of_gt hMs hB.2⟩

/-- `cyclicBoundedRegion` is the unique bounded connected component of
`cyclicMarkovSublevel \ markovSingularSet`: for any `v ∈ cyclicMarkovSublevel \ markovSingularSet`,
its connected component in `cyclicMarkovSublevel \ markovSingularSet` is bounded if and only if it
equals `cyclicBoundedRegion`. -/
theorem isBounded_connectedComponentIn_cyclicMarkovSublevel_diff_iff {v : ℝ × ℝ × ℝ}
    (hv : v ∈ cyclicMarkovSublevel \ markovSingularSet) :
    Bornology.IsBounded (connectedComponentIn (cyclicMarkovSublevel \ markovSingularSet) v) ↔
      connectedComponentIn (cyclicMarkovSublevel \ markovSingularSet) v = cyclicBoundedRegion := by
  refine ⟨fun hbdd ↦ ?_, fun heq ↦ heq ▸ isBounded_cyclicBoundedRegion⟩
  by_cases hvB : v ∈ cyclicBoundedRegion
  · exact connectedComponentIn_eq_cyclicBoundedRegion hvB
  · exfalso
    have hvU : v ∈ (cyclicMarkovSublevel \ markovSingularSet) \ cyclicBoundedRegion := ⟨hv, hvB⟩
    let ray : Set (ℝ × ℝ × ℝ) := (fun s : ℝ ↦ s • v) '' Ici (1 : ℝ)
    have hray_pre : IsPreconnected ray :=
      isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hv_ray : v ∈ ray := ⟨1, le_rfl, one_smul ℝ v⟩
    have hray_sub : ray ⊆ cyclicMarkovSublevel \ markovSingularSet := by
      rintro _ ⟨s, hs, rfl⟩
      exact (ray_mem_diff_cyclicBoundedRegion hvU hs).1
    have hray_comp : ray ⊆ connectedComponentIn (cyclicMarkovSublevel \ markovSingularSet) v :=
      hray_pre.subset_connectedComponentIn hv_ray hray_sub
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ × ℝ)).mp
      (hbdd.subset hray_comp)
    have hM : 2 < max |v.1| (max |v.2.1| |v.2.2|) := by
      by_contra hle; exact hvB ⟨hv, not_lt.mp hle⟩
    set s := max (1 : ℝ) (|R| + 1)
    have hs1 : 1 ≤ s := le_max_left _ _
    have hs_pos : 0 ≤ s := zero_le_one.trans hs1
    have hdist : dist (s • v) 0 ≤ R := hR ⟨s, hs1, rfl⟩
    rw [dist_zero_right] at hdist
    have hc1 : s * |v.1| ≤ R := by
      rw [← abs_of_nonneg hs_pos, ← abs_mul]
      exact ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le (s • v))).trans hdist
    have hc2 : s * |v.2.1| ≤ R := by
      rw [← abs_of_nonneg hs_pos, ← abs_mul]
      exact ((Real.norm_eq_abs _).symm.trans_le
        ((norm_fst_le (s • v).2).trans (norm_snd_le (s • v)))).trans hdist
    have hc3 : s * |v.2.2| ≤ R := by
      rw [← abs_of_nonneg hs_pos, ← abs_mul]
      exact ((Real.norm_eq_abs _).symm.trans_le
        ((norm_snd_le (s • v).2).trans (norm_snd_le (s • v)))).trans hdist
    have hmax_le : s * max |v.1| (max |v.2.1| |v.2.2|) ≤ R := by
      rw [mul_max_of_nonneg _ _ hs_pos, mul_max_of_nonneg _ _ hs_pos]
      exact max_le hc1 (max_le hc2 hc3)
    have hsR : |R| + 1 ≤ s := le_max_right _ _
    have hRle : R ≤ |R| := le_abs_self R
    nlinarith

private lemma four_le_markovConstant_of_maxWeight_eq_two {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hmx : maxWeight B = 2) : 4 ≤ markovConstant B := by
  by_cases hcyc : B.IsCyclicWeightedQuiver
  · rw [markovConstant_eq_sorted_of_isCyclic hcyc, cyclicMarkov_def, hmx]
    nlinarith [sq_nonneg (midWeight B - minWeight B)]
  · have hacyc := not_isCyclicWeightedQuiver_iff.mp hcyc
    rw [markovConstant_eq_sorted_of_isAcyclic hacyc, acyclicMarkov_def, hmx]
    have hpr : 0 ≤ midWeight B * minWeight B := mul_nonneg (midWeight_nonneg B) (minWeight_nonneg B)
    nlinarith [sq_nonneg (midWeight B), sq_nonneg (minWeight B)]

private lemma triple_mem_cyclicMarkovSublevel_diff_of_markovConstant_lt_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hC : markovConstant B < 4) :
    (B 0 1, B 1 2, B 0 2) ∈ cyclicMarkovSublevel \ markovSingularSet := by
  have h20 : B 2 0 = -B 0 2 := congr_fun (congr_fun hB 0) 2
  have hsub : (B 0 1, B 1 2, B 0 2) ∈ cyclicMarkovSublevel := by
    rw [mem_cyclicMarkovSublevel_iff]
    by_cases hcyc : B.IsCyclicWeightedQuiver
    · rw [markovConstant_of_isCyclic hcyc, cyclicMarkov_def, h20] at hC
      simp only [abs_neg, sq_abs, abs_mul] at hC ⊢
      linarith
    · have hacyc := not_isCyclicWeightedQuiver_iff.mp hcyc
      rw [markovConstant_of_isAcyclic hacyc, acyclicMarkov_def, h20] at hC
      simp only [abs_neg, sq_abs, abs_mul] at hC ⊢
      have habs : 0 ≤ |B 0 1| * |B 1 2| * |B 0 2| := by positivity
      linarith
  refine ⟨hsub, fun hS ↦ ?_⟩
  rcases hS with ⟨h1, h2, h3⟩
  have hmx : maxWeight B = 2 := by simp [maxWeight_def, h20, h1, h2, h3]
  linarith [four_le_markovConstant_of_maxWeight_eq_two hmx]

private lemma isAcyclicWeightedQuiver_smul_nonneg {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hacyc : B.IsAcyclicWeightedQuiver) {t : ℝ} (ht : 0 ≤ t) :
    (t • B).IsAcyclicWeightedQuiver := by
  have htB : (t • B)ᵀ = -(t • B) := by rw [transpose_smul, hB, smul_neg]
  rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff htB]
  rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB] at hacyc
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact hacyc (Or.inl ⟨pos_of_mul_pos_right h1 ht_pos.le,
        pos_of_mul_pos_right h2 ht_pos.le, pos_of_mul_pos_right h3 ht_pos.le⟩)
    · exact hacyc (Or.inr ⟨neg_of_mul_neg_right h1 ht_pos.le,
        neg_of_mul_neg_right h2 ht_pos.le, neg_of_mul_neg_right h3 ht_pos.le⟩)

private lemma orderedMatrixAtWord_zero_left (w : List (Fin 3)) :
    (0 : Matrix (Fin 3) (Fin 3) ℝ).orderedMatrixAtWord w = 0 := by
  induction w with
  | nil => exact orderedMatrixAtWord_nil 0
  | cons k w ih => rw [orderedMatrixAtWord_cons, orderedMatrixMutation_zero, ih]

/-- Every quiver in the mutation class of a skew-symmetric mutation-acyclic rank-3 real quiver with
`markovConstant B < 4` has quiver norm strictly less than `2`, proved via continuity of the
`MutationGroup` action and uniqueness of the connected component `cyclicBoundedRegion` of `Y \ S`.
-/
theorem quiverNorm_lt_two_of_isMutationAcyclic_of_markovConstant_lt_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B < 4) :
    ∀ B' ∈ B.orderedMutationClass, B'.quiverNorm < 2 := by
  obtain ⟨B₀, hB₀_mem, hB₀_acyc⟩ := isMutationAcyclic_iff.mp hacyc
  have hB₀ : B₀ᵀ = -B₀ := skewSymm_of_mem_orderedMutationClass hB hB₀_mem
  have hC₀ : markovConstant B₀ < 4 := by
    rwa [markovConstant_of_mem_orderedMutationClass hB hB₀_mem]
  rw [← orderedMutationClass_eq_of_mem hB₀_mem]
  intro B' hB'_mem
  rcases mem_orderedMutationClass_iff.mp hB'_mem with ⟨w, rfl⟩
  let g : MutationGroup := wordToMutationGroup w
  let v₀ : ℝ × ℝ × ℝ := (B₀ 0 1, B₀ 1 2, B₀ 0 2)
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ g • (t • v₀)
  have hγ_cont : Continuous γ :=
    (continuous_smul_mutationGroup_triple g).comp (continuous_id.smul continuous_const)
  have hγ_eq : ∀ t : ℝ, γ t =
      (((t • B₀).orderedMatrixAtWord w) 0 1,
       ((t • B₀).orderedMatrixAtWord w) 1 2,
       ((t • B₀).orderedMatrixAtWord w) 0 2) := by
    intro t
    have hsmul : skewQuiverEquivTriple.symm (t • v₀) =
        ⟨t • B₀, by rw [transpose_smul, hB₀, smul_neg]⟩ := by
      apply Subtype.ext
      change signedQuiverMatrix (t * B₀ 0 1) (t * B₀ 1 2) (t * B₀ 0 2) = t • B₀
      conv_rhs => rw [eq_signedQuiverMatrix_of_skewSymm hB₀]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    change skewQuiverEquivTriple (g • skewQuiverEquivTriple.symm (t • v₀)) = _
    rw [hsmul, skewQuiverEquivTriple_apply, coe_wordToMutationGroup_smul]
  have hγ_mc : ∀ t ∈ Icc (0 : ℝ) 1, markovConstant ((t • B₀).orderedMatrixAtWord w) < 4 := by
    rintro t ⟨ht0, ht1⟩
    have htB₀ : (t • B₀)ᵀ = -(t • B₀) := by rw [transpose_smul, hB₀, smul_neg]
    rw [markovConstant_of_mem_orderedMutationClass htB₀
      ((t • B₀).orderedMatrixAtWord_mem_orderedMutationClass w),
      markovConstant_of_isAcyclic (isAcyclicWeightedQuiver_smul_nonneg hB₀ hB₀_acyc ht0),
      acyclicMarkov_def]
    rw [markovConstant_of_isAcyclic hB₀_acyc, acyclicMarkov_def] at hC₀
    have heval (i j : Fin 3) : |(t • B₀) i j| = t * |B₀ i j| := by
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
    rw [heval 0 1, heval 1 2, heval 2 0]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht3 : t ^ 3 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ |B₀ 0 1| ^ 2 + |B₀ 1 2| ^ 2 + |B₀ 2 0| ^ 2 := by positivity
    have hpr0 : 0 ≤ |B₀ 0 1| * |B₀ 1 2| * |B₀ 2 0| := by positivity
    have hexp : (t * |B₀ 0 1|) ^ 2 + (t * |B₀ 1 2|) ^ 2 + (t * |B₀ 2 0|) ^ 2 +
        (t * |B₀ 0 1|) * (t * |B₀ 1 2|) * (t * |B₀ 2 0|) =
        t ^ 2 * (|B₀ 0 1| ^ 2 + |B₀ 1 2| ^ 2 + |B₀ 2 0| ^ 2) +
          t ^ 3 * (|B₀ 0 1| * |B₀ 1 2| * |B₀ 2 0|) := by ring
    rw [hexp]
    nlinarith
  have hγ_mem : γ '' Icc (0 : ℝ) 1 ⊆ cyclicMarkovSublevel \ markovSingularSet := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hγ_eq t]
    exact triple_mem_cyclicMarkovSublevel_diff_of_markovConstant_lt_four
      (skewSymm_orderedMatrixAtWord (by rw [transpose_smul, hB₀, smul_neg]) w) (hγ_mc t ht)
  have hγ0 : γ 0 = 0 := by
    rw [hγ_eq 0, zero_smul, orderedMatrixAtWord_zero_left]
    rfl
  have h0_img : (0 : ℝ × ℝ × ℝ) ∈ γ '' Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
  have hsub_comp : γ '' Icc (0 : ℝ) 1 ⊆ cyclicBoundedRegion := by
    rw [← connectedComponentIn_eq_cyclicBoundedRegion zero_mem_cyclicBoundedRegion]
    exact (isPreconnected_Icc.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      h0_img hγ_mem
  have h1_mem : γ 1 ∈ cyclicBoundedRegion := hsub_comp ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [hγ_eq 1, one_smul] at h1_mem
  set B' := B₀.orderedMatrixAtWord w
  have hB' : B'ᵀ = -B' := skewSymm_orderedMatrixAtWord hB₀ w
  have h20 : B' 2 0 = -B' 0 2 := congr_fun (congr_fun hB' 0) 2
  have hle2 : maxWeight B' ≤ 2 := by simpa [maxWeight_def, h20] using h1_mem.2
  have hmc' : markovConstant B' < 4 := by simpa [B'] using hγ_mc 1 ⟨zero_le_one, le_rfl⟩
  rw [← maxWeight_eq_quiverNorm hB']
  exact lt_of_le_of_ne hle2 fun hmx2 ↦
    not_le_of_gt hmc' (four_le_markovConstant_of_maxWeight_eq_two hmx2)

/-- Topological boundedness theorem: every skew-symmetric mutation-acyclic rank-3 real quiver with
`markovConstant B < 4` is mutation-bounded. -/
theorem isMutationBounded_of_isMutationAcyclic_of_markovConstant_lt_four
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hacyc : B.IsMutationAcyclic)
    (hC : markovConstant B < 4) :
    B.IsMutationBounded := by
  refine isMutationBounded_iff_exists_bound.mpr ⟨2, by norm_num, fun B' hB' ↦ ?_⟩
  exact (quiverNorm_lt_two_of_isMutationAcyclic_of_markovConstant_lt_four hB hacyc hC B' hB').le

end

end Papers.arxiv_2505_16955
