module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Castro Herrejón, Frédéric Mynard, "On
   connected subsets of a convergence space", arXiv:2506.10939 (v1),
   https://arxiv.org/abs/2506.10939, DOI: https://doi.org/10.3390/ijt2030013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2506_10939.Basic
public import Papers.arxiv_2506_10939.Reciprocal
public import Papers.arxiv_2506_10939.TSubspaces
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases

/-!
# Enclosing Sets and the Sandwich Property (Section 5)

Formalization of Section 5 (*Enclosing sets*) of Bryan Castro Herrejón and Frédéric Mynard,
*On connected subsets of a convergence space* (`arXiv:2506.10939v1`):

* Definition of enclosing sets (`Encloses L S A`) and the fact that both `adherence L A`
  (`encloses_adherence`) and `adherence (reciprocalModification L) A`
  (`encloses_adherence_reciprocalModification`) enclose any connected subset `A`.
* **Lemma `lem:generalenclose`** (`encloses_iff_forall_insert`): for a nonempty connected subset
  `A ⊆ S`, `S` encloses `A` if and only if `insert p A` is connected for every `p ∈ S`.
* The enclosure operator `enclosure L A` ($e(A)$), Equation (5.1) (`encloses_iff_subset_enclosure`),
  and maximality of `enclosure L A` (`encloses_enclosure`).
* **Main Theorem** (`enclosure_eq_adherence_reciprocalModification`,
  `enclosure_eq_adherence_union_upperDualAdherence`): for a nonempty connected subset `A` of a
  Kent convergence space `(X, ξ)`,
  `e(A) = adh_ξ A ∪ adh_{ξ*} A = adh_{rξ} A`.
* **Remark `rem:enotidempotent`**: finite additivity of `enclosure` on overlapping connected sets
  (`enclosure_union`) and failure of idempotence of `enclosure` in the $T_1$ Féron-cross
  pretopology on `ℝ × ℝ` (`feronCrossLimit`) on the open triangle `{(x, y) | 0 < x < y < 1}`.
* **Corollary `cor:adhofconnectedisclosed`** (`enclosure_eq_adherence_of_isT1` and
  `encloses_closure_iff_adherence_eq_closure`): in a $T_1$ Kent convergence space, `e(A) = adh_ξ A`
  for nonempty connected `A`, and `cl_ξ A` encloses `A` if and only if `adh_ξ A = cl_ξ A`.
* The *sandwich property* (`HasSandwichProperty`: `cl_ξ A` encloses `A` for every connected
  subset `A`), its sufficiency under `S₀ ξ = T ξ`
  (`hasSandwichProperty_of_pretopologicalModification_eq_topologicalModification`), the $T_1$
  bisequence pretopology counterexample (`biseqLimit_hasSandwichProperty`) where `S₀ ξ ≠ T ξ`, and
  the non-$T_1$ triangular 3-cycle pretopology (`triCycleLimit`) having the sandwich property
  while `adh {0} = {0, 1} ≠ {0, 1, 2} = cl {0}`.
-/

namespace Papers.arxiv_2506_10939

public section

open Filter Set FilterConvergence
open scoped Topology

section EnclosingSets

variable {X : Type*}

/-- A subset `S : Set X` *encloses* a subset `A : Set X` in a convergence space `(X, L)` if every
intermediate set `B` (`A ⊆ B ⊆ S`) is `L`-connected (Castro Herrejón & Mynard, Section 5). -/
@[expose] def Encloses (L : Filter X → Set X) (S A : Set X) : Prop :=
  ∀ B : Set X, A ⊆ B → B ⊆ S → IsConnectedSubset L B

/-- Definitional unfolding of `Encloses`. -/
lemma encloses_def (L : Filter X → Set X) (S A : Set X) :
    Encloses L S A = ∀ B : Set X, A ⊆ B → B ⊆ S → IsConnectedSubset L B :=
  rfl

/-- Unfolding characterization of `Encloses`. -/
@[grind =]
lemma encloses_iff {L : Filter X → Set X} {S A : Set X} :
    Encloses L S A ↔ ∀ B : Set X, A ⊆ B → B ⊆ S → IsConnectedSubset L B :=
  Iff.rfl

/-- In a Kent convergence space `(X, L)`, the adherence `adherence L A` of any connected subset
`A` encloses `A` (by Proposition `prop:adhsandwich`). -/
theorem encloses_adherence {L : Filter X → Set X} (hL : IsKentSpace L) {A : Set X}
    (hA : IsConnectedSubset L A) :
    Encloses L (adherence L A) A :=
  fun _ hAB hBadh ↦ isConnectedSubset_of_subset_adherence hL hA hAB hBadh

/-- In a Kent convergence space `(X, L)`, the reciprocal-modification adherence
`adherence (reciprocalModification L) A` of any connected subset `A` encloses `A`. -/
theorem encloses_adherence_reciprocalModification {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} (hA : IsConnectedSubset L A) :
    Encloses L (adherence (reciprocalModification L) A) A := by
  intro B hAB hBadh
  rw [isConnectedSubset_reciprocalModification_iff hL]
  exact isConnectedSubset_of_subset_adherence (isKentSpace_reciprocalModification hL)
    ((isConnectedSubset_reciprocalModification_iff hL A).mp hA) hAB hBadh

/-- **Lemma `lem:generalenclose`** (Castro Herrejón & Mynard, Section 5): if `A` is a nonempty
subset of `S` in `(X, L)`, then `S` encloses `A` if and only if `insert p A` is connected for
every `p ∈ S`. -/
theorem encloses_iff_forall_insert {L : Filter X → Set X} {S A : Set X}
    (hAS : A ⊆ S) (hne : A.Nonempty) :
    Encloses L S A ↔ ∀ p ∈ S, IsConnectedSubset L (insert p A) := by
  refine ⟨fun henc p hpS ↦ henc (insert p A) (Set.subset_insert p A) (Set.insert_subset hpS hAS),
    fun hall B hAB hBS ↦ ?_⟩
  have hBconn : ∀ c : B, IsConnectedSubset L (insert c.1 A) := fun c ↦ hall c.1 (hBS c.2)
  have hBne : (⋂ c : B, insert c.1 A).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hne
    exact ⟨a₀, Set.mem_iInter.mpr fun c ↦ Set.mem_insert_of_mem c.1 ha₀⟩
  have hunion : (⋃ c : B, insert c.1 A) = B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Subtype.exists, exists_prop]
    refine ⟨?_, fun hxB ↦ ⟨x, hxB, Or.inl rfl⟩⟩
    rintro ⟨c, hcB, rfl | hxA⟩
    · exact hcB
    · exact hAB hxA
  rw [← hunion]
  exact isConnectedSubset_iUnion hBconn hBne

/-- The *enclosure* `enclosure L A` ($e(A)$) of a subset `A : Set X` in `(X, L)`: the set of points
`x : X` such that `insert x A` is `L`-connected (Castro Herrejón & Mynard, Section 5). -/
@[expose] def enclosure (L : Filter X → Set X) (A : Set X) : Set X :=
  {x : X | IsConnectedSubset L (insert x A)}

/-- Definitional unfolding of `enclosure`. -/
lemma enclosure_def (L : Filter X → Set X) (A : Set X) :
    enclosure L A = {x : X | IsConnectedSubset L (insert x A)} :=
  rfl

/-- Membership characterization for `enclosure`. -/
@[simp, grind =]
lemma mem_enclosure_iff {L : Filter X → Set X} {A : Set X} {x : X} :
    x ∈ enclosure L A ↔ IsConnectedSubset L (insert x A) :=
  Iff.rfl

/-- Any connected subset `A` is contained in its enclosure `enclosure L A`. -/
lemma subset_enclosure {L : Filter X → Set X} {A : Set X} (hA : IsConnectedSubset L A) :
    A ⊆ enclosure L A :=
  fun a ha ↦ by
    rw [mem_enclosure_iff, Set.insert_eq_of_mem ha]
    exact hA

/-- **Equation (5.1)** (Castro Herrejón & Mynard, Section 5): for a nonempty connected subset `A`
with `A ⊆ S`, `S` encloses `A` if and only if `S ⊆ enclosure L A`. -/
theorem encloses_iff_subset_enclosure {L : Filter X → Set X} {S A : Set X}
    (hAS : A ⊆ S) (hne : A.Nonempty) :
    Encloses L S A ↔ S ⊆ enclosure L A :=
  encloses_iff_forall_insert hAS hne

/-- The enclosure `enclosure L A` is the largest subset of `X` enclosing a nonempty connected
subset `A`. -/
theorem encloses_enclosure {L : Filter X → Set X} {A : Set X}
    (hne : A.Nonempty) (hA : IsConnectedSubset L A) :
    Encloses L (enclosure L A) A :=
  (encloses_iff_subset_enclosure (subset_enclosure hA) hne).mpr Set.Subset.rfl

/-- Without the implicit `A ⊆ S` hypothesis in Lemma `lem:generalenclose` and Equation (5.1), the
forward direction fails vacuously: in discrete `Bool`, `{true}` is vacuously enclosed by
`{false}`, yet `insert false {true} = Set.univ` is disconnected and
`{false} ⊈ enclosure _ {true}`. -/
theorem not_encloses_iff_forall_insert_of_not_subset :
    let L := @topologicalLimit Bool ⊥
    let A : Set Bool := {true}
    let S : Set Bool := {false}
    A.Nonempty ∧ IsConnectedSubset L A ∧ Encloses L S A ∧
      ¬ (∀ p ∈ S, IsConnectedSubset L (insert p A)) ∧ ¬ (S ⊆ enclosure L A) := by
  let _ : TopologicalSpace Bool := ⊥
  intro L A S
  have hdisc : ¬ IsConnected L := by
    intro hconn
    have hclopen : IsClopen L ({true} : Set Bool) := by
      refine ⟨fun F hF x hx ↦ ?_, fun F ⟨x, hxF, hx⟩ ↦ ?_⟩
      · have hle : F ≤ pure x := by simpa [L, nhds_discrete] using hx
        obtain ⟨y, hyx, hy⟩ := hF {x} (hle (Filter.mem_pure.mpr rfl))
        exact (Set.mem_singleton_iff.mp hyx ▸ hy : x ∈ ({true} : Set Bool))
      · have hxtrue : x = true := hx
        subst hxtrue
        have hle : F ≤ pure true := by simpa [L, nhds_discrete] using hxF
        exact hle (Filter.mem_pure.mpr rfl)
    rcases hconn {true} hclopen with hemp | huniv
    · exact absurd (Set.eq_empty_iff_forall_notMem.mp hemp true rfl) not_false
    · have hfalse : false ∈ ({true} : Set Bool) := huniv.symm ▸ trivial
      simp at hfalse
  refine ⟨⟨true, rfl⟩, isConnectedSubset_singleton L true, ?_, ?_, ?_⟩
  · intro B hAB hBS
    exfalso
    have ht : true ∈ S := hBS (hAB rfl)
    simp [S] at ht
  · intro h
    have hconn : IsConnectedSubset L (insert false A) := h false rfl
    have huniv : insert false A = (Set.univ : Set Bool) := by
      ext b
      cases b <;> simp [A]
    rw [huniv, isConnectedSubset_univ] at hconn
    exact hdisc hconn
  · intro hsub
    have hconn : IsConnectedSubset L (insert false A) := hsub rfl
    have huniv : insert false A = (Set.univ : Set Bool) := by
      ext b
      cases b <;> simp [A]
    rw [huniv, isConnectedSubset_univ] at hconn
    exact hdisc hconn

/-- Without `A.Nonempty` in Lemma `lem:generalenclose`, the backward direction fails: in discrete
`Bool`, every `insert p ∅ = {p}` is connected, yet `Set.univ` does not enclose `∅`. -/
theorem not_encloses_iff_forall_insert_of_empty :
    let L := @topologicalLimit Bool ⊥
    let A : Set Bool := ∅
    let S : Set Bool := Set.univ
    A ⊆ S ∧ (∀ p ∈ S, IsConnectedSubset L (insert p A)) ∧ ¬ Encloses L S A := by
  let _ : TopologicalSpace Bool := ⊥
  intro L A S
  refine ⟨Set.empty_subset _, fun p _ ↦ ?_, fun henc ↦ ?_⟩
  · simpa [A] using isConnectedSubset_singleton L p
  · have hconn : IsConnectedSubset L Set.univ := henc Set.univ (Set.empty_subset _) Set.Subset.rfl
    rw [isConnectedSubset_univ] at hconn
    exact not_encloses_iff_forall_insert_of_not_subset.2.2.2.1 fun p hp ↦ by
      simp only [Set.mem_singleton_iff] at hp
      subst hp
      have huniv : insert false ({true} : Set Bool) = Set.univ := by
        ext b
        cases b <;> simp
      rw [huniv, isConnectedSubset_univ]
      exact hconn

/-- **Main Theorem** (Castro Herrejón & Mynard, Section 5): if `A` is a nonempty connected subset
of a Kent convergence space `(X, L)`, then
`enclosure L A = adherence (reciprocalModification L) A`. -/
theorem enclosure_eq_adherence_reciprocalModification {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} (hne : A.Nonempty) (hA : IsConnectedSubset L A) :
    enclosure L A = adherence (reciprocalModification L) A := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_) ?_
  · by_contra ht_not
    rw [adherence_reciprocalModification hL A, Set.mem_union, not_or] at ht_not
    rcases ht_not with ⟨ht_adh, ht_upper⟩
    have htA : t ∉ A := fun htA ↦
      ht_adh ((forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 A htA)
    let U : Set (insert t A : Set X) := Subtype.val ⁻¹' A
    have hU_val : Subtype.val '' U = A := by
      ext x
      simp only [U, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_insert_iff,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨Or.inr hxA, hxA⟩⟩
    have hUc_val : Subtype.val '' Uᶜ = {t} := by
      ext x
      simp only [U, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Subtype.exists,
        Set.mem_insert_iff, exists_and_right, exists_eq_right, Set.mem_singleton_iff]
      refine ⟨?_, fun hxt ↦ ⟨Or.inl hxt, hxt ▸ htA⟩⟩
      rintro ⟨rfl | hxA, hxnot⟩
      · rfl
      · exact False.elim (hxnot hxA)
    have hU_closed : FilterConvergence.IsClosed (subspace L (insert t A)) U := by
      rw [isClosed_iff_adherence_subset, adherence_subspace hL.1, hU_val]
      intro a ha
      change a.1 ∈ adherence L A at ha
      rcases a.2 with hta | haA
      · exact False.elim (ht_adh (hta ▸ ha))
      · exact haA
    have hUc_closed : FilterConvergence.IsClosed (subspace L (insert t A)) Uᶜ := by
      rw [isClosed_iff_adherence_subset, adherence_subspace hL.1, hUc_val]
      intro a ha haU
      change a.1 ∈ adherence L {t} at ha
      change a.1 ∈ A at haU
      rcases ha with ⟨F, htF, haF⟩
      have hpure : pure t ≤ F := fun S hS ↦ by
        obtain ⟨y, hyS, hyt⟩ := htF S hS
        exact Set.mem_singleton_iff.mp hyt ▸ hyS
      have hapure : a.1 ∈ L (pure t) := hL.1 hpure haF
      exact ht_upper ⟨a.1, hapure, haU⟩
    have hU_clopen : IsClopen (subspace L (insert t A)) U :=
      ⟨hU_closed, isOpen_iff_isClosed_compl.mpr hUc_closed⟩
    rcases ht U hU_clopen with hEmpty | hUniv
    · obtain ⟨a₀, ha₀⟩ := hne
      have hmem : (⟨a₀, Set.mem_insert_of_mem t ha₀⟩ : (insert t A : Set X)) ∈ U := ha₀
      rw [hEmpty] at hmem
      exact hmem
    · have hmem : (⟨t, Set.mem_insert t A⟩ : (insert t A : Set X)) ∈
          (Set.univ : Set (insert t A : Set X)) := trivial
      rw [← hUniv] at hmem
      exact htA hmem
  · have hAsub : A ⊆ adherence (reciprocalModification L) A := by
      rw [adherence_reciprocalModification hL A]
      exact ((forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 A).trans Set.subset_union_left
    exact (encloses_iff_subset_enclosure hAsub hne).mp
      (encloses_adherence_reciprocalModification hL hA)

/-- **Main Theorem** (Castro Herrejón & Mynard, Section 5): if `A` is a nonempty connected subset
of a Kent convergence space `(X, L)`, then
`enclosure L A = adherence L A ∪ upperDualAdherence L A`. -/
theorem enclosure_eq_adherence_union_upperDualAdherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} (hne : A.Nonempty) (hA : IsConnectedSubset L A) :
    enclosure L A = adherence L A ∪ upperDualAdherence L A := by
  rw [enclosure_eq_adherence_reciprocalModification hL hne hA,
    adherence_reciprocalModification hL A]

/-- **Remark `rem:enotidempotent`** (first part, Castro Herrejón & Mynard, Section 5): if `A` and
`B` are nonempty connected subsets of a Kent convergence space `(X, L)` with `(A ∩ B).Nonempty`,
then `enclosure L (A ∪ B) = enclosure L A ∪ enclosure L B`. -/
theorem enclosure_union {L : Filter X → Set X} (hL : IsKentSpace L) {A B : Set X}
    (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hA : IsConnectedSubset L A) (hB : IsConnectedSubset L B) (hab : (A ∩ B).Nonempty) :
    enclosure L (A ∪ B) = enclosure L A ∪ enclosure L B := by
  have hunion_conn : IsConnectedSubset L (A ∪ B) := by
    have heq : (⋃ b : Bool, cond b A B) = A ∪ B := by
      ext x
      simp only [Set.mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, Set.mem_union]
      tauto
    have hinter : (⋂ b : Bool, cond b A B).Nonempty := by
      obtain ⟨x, hxA, hxB⟩ := hab
      refine ⟨x, Set.mem_iInter.mpr fun b ↦ ?_⟩
      cases b <;> assumption
    rw [← heq]
    exact isConnectedSubset_iUnion (fun b ↦ by cases b <;> assumption) hinter
  rw [enclosure_eq_adherence_reciprocalModification hL
      (hneA.mono Set.subset_union_left) hunion_conn,
    enclosure_eq_adherence_reciprocalModification hL hneA hA,
    enclosure_eq_adherence_reciprocalModification hL hneB hB,
    (isAdherenceOp_adherence (reciprocalModification L)).2 A B]

end EnclosingSets

section FeronCrossCounterexample

/-- Cross-shaped neighborhood ball
`B_d(p, r) = ({p.1} × (p.2 - r, p.2 + r)) ∪ ((p.1 - r, p.1 + r) × {p.2})`
for the Féron-cross pretopology on `ℝ × ℝ` (Dolecki–Mynard, Example V.6.1; Castro Herrejón &
Mynard, Remark `rem:enotidempotent`). -/
def feronCrossBall (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  ({p.1} ×ˢ Metric.ball p.2 r) ∪ (Metric.ball p.1 r ×ˢ {p.2})

/-- Principal adherence operator of the Féron-cross pretopology on `ℝ × ℝ`. -/
def feronCrossAdherence (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ r > 0, (feronCrossBall p r ∩ S).Nonempty}

private lemma mem_feronCrossBall_self {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) :
    p ∈ feronCrossBall p r :=
  Or.inl ⟨rfl, Metric.mem_ball_self hr⟩

private lemma feronCrossBall_mono {p : ℝ × ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    feronCrossBall p r₁ ⊆ feronCrossBall p r₂ :=
  Set.union_subset_union
    (Set.prod_mono_right (Metric.ball_subset_ball hr))
    (Set.prod_mono_left (Metric.ball_subset_ball hr))

/-- `feronCrossAdherence` is a Čech closure operator on `ℝ × ℝ`. -/
theorem isCechClosureOp_feronCrossAdherence :
    TopologicalSpace.IsCechClosureOp feronCrossAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨?_, fun S p hp r hr ↦ ⟨p, mem_feronCrossBall_self hr, hp⟩, fun U V ↦ Set.ext fun p ↦ ?_⟩
  · ext p
    simp only [feronCrossAdherence, Set.mem_ofPred_eq, Set.inter_empty, Set.not_nonempty_empty,
      imp_false, not_lt, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨1, zero_lt_one⟩
  · simp only [feronCrossAdherence, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ?_, fun h r hr ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      obtain ⟨⟨r₁, hr₁, hU⟩, ⟨r₂, hr₂, hV⟩⟩ := hnot
      obtain ⟨q, hqB, hqUV⟩ := h (min r₁ r₂) (lt_min hr₁ hr₂)
      rcases hqUV with hqU | hqV
      · exact Set.eq_empty_iff_forall_notMem.mp hU q
          ⟨feronCrossBall_mono (min_le_left r₁ r₂) hqB, hqU⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hV q
          ⟨feronCrossBall_mono (min_le_right r₁ r₂) hqB, hqV⟩
    · rcases h with hU | hV
      · obtain ⟨q, hqB, hqU⟩ := hU r hr
        exact ⟨q, hqB, Or.inl hqU⟩
      · obtain ⟨q, hqB, hqV⟩ := hV r hr
        exact ⟨q, hqB, Or.inr hqV⟩

/-- The Féron-cross pretopology `feronCrossLimit` on `ℝ × ℝ`
(Castro Herrejón & Mynard, Remark `rem:enotidempotent`). -/
def feronCrossLimit : Filter (ℝ × ℝ) → Set (ℝ × ℝ) :=
  adherenceLimit feronCrossAdherence

/-- `feronCrossLimit` is a pretopological space. -/
theorem isPretopologicalSpace_feronCrossLimit : IsPretopologicalSpace feronCrossLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_feronCrossAdherence

/-- The adherence operator of `feronCrossLimit` is `feronCrossAdherence`. -/
@[simp]
theorem adherence_feronCrossLimit : adherence feronCrossLimit = feronCrossAdherence :=
  adherence_adherenceLimit isCechClosureOp_feronCrossAdherence

/-- `feronCrossLimit` is `T₁`. -/
theorem isT1_feronCrossLimit : IsT1 feronCrossLimit := by
  intro p
  rw [isClosed_iff_adherence_subset, adherence_feronCrossLimit]
  intro q hq
  by_contra hqp
  have hpos : 0 < max (dist q.1 p.1) (dist q.2 p.2) := by
    rw [lt_max_iff]
    by_cases h1 : q.1 = p.1
    · right
      exact dist_pos.mpr fun h2 ↦ hqp (Prod.ext h1 h2)
    · left
      exact dist_pos.mpr h1
  obtain ⟨z, hzB, hzp⟩ := hq _ hpos
  rw [Set.mem_singleton_iff] at hzp
  subst hzp
  rcases hzB with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · rw [Set.mem_singleton_iff] at hz1
    rw [Metric.mem_ball, dist_comm] at hz2
    simp [hz1] at hz2
  · rw [Set.mem_singleton_iff] at hz2
    rw [Metric.mem_ball, dist_comm] at hz1
    simp [hz2] at hz1

private lemma isContinuous_horizMap (y₀ : ℝ) :
    IsContinuous (topologicalLimit ℝ) feronCrossLimit (fun x : ℝ ↦ (x, y₀)) := by
  rw [← isContinuousAdherence_adherence_iff isPretopologicalSpace_feronCrossLimit]
  rintro S _ ⟨x, hx, rfl⟩
  rw [adherence_feronCrossLimit]
  intro r hr
  have hxcl : x ∈ _root_.closure S := by
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    rcases hx with ⟨F, hSF, hxF⟩
    exact hSF U (mem_topologicalLimit_iff.mp hxF (hU.mem_nhds hxU))
  obtain ⟨x', hx'S, hx'x⟩ := Metric.mem_closure_iff.mp hxcl r hr
  refine ⟨(x', y₀), Or.inr ⟨Metric.mem_ball.mpr (dist_comm x x' ▸ hx'x), rfl⟩,
    ⟨x', hx'S, rfl⟩⟩

private lemma isContinuous_vertMap (x₀ : ℝ) :
    IsContinuous (topologicalLimit ℝ) feronCrossLimit (fun y : ℝ ↦ (x₀, y)) := by
  rw [← isContinuousAdherence_adherence_iff isPretopologicalSpace_feronCrossLimit]
  rintro S _ ⟨y, hy, rfl⟩
  rw [adherence_feronCrossLimit]
  intro r hr
  have hycl : y ∈ _root_.closure S := by
    rw [_root_.mem_closure_iff]
    intro U hU hyU
    rcases hy with ⟨F, hSF, hyF⟩
    exact hSF U (mem_topologicalLimit_iff.mp hyF (hU.mem_nhds hyU))
  obtain ⟨y', hy'S, hy'y⟩ := Metric.mem_closure_iff.mp hycl r hr
  refine ⟨(x₀, y'), Or.inl ⟨rfl, Metric.mem_ball.mpr (dist_comm y y' ▸ hy'y)⟩,
    ⟨y', hy'S, rfl⟩⟩

private lemma isPreconnected_Icc_real {a b : ℝ} : IsPreconnected (Set.Icc a b) := by
  have hsSup_mem : ∀ {T : Set ℝ}, T.Nonempty → BddAbove T → _root_.IsClosed T → sSup T ∈ T := by
    intro T hTne hTbdd hTcl
    suffices hmem : sSup T ∈ _root_.closure T by rwa [hTcl.closure_eq] at hmem
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hyT, hlt⟩ := exists_lt_of_lt_csSup hTne (sub_lt_self (sSup T) hε)
    refine ⟨y, hyT, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hle : y ≤ sSup T := le_csSup hTbdd hyT
    constructor <;> linarith
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro U V hU hV hcov hdisj
  by_cases hab : a ≤ b
  · by_cases haU : a ∈ U
    · left
      intro x hx
      by_contra hxU
      have hxV : x ∈ V := (hcov hx).resolve_left hxU
      let S : Set ℝ := Set.Icc a x ∩ U
      have haS : a ∈ S := ⟨Set.left_mem_Icc.mpr hx.1, haU⟩
      have hSne : S.Nonempty := ⟨a, haS⟩
      have hSbdd : BddAbove S := ⟨x, fun _ hy ↦ hy.1.2⟩
      have hcS : sSup S ∈ S := hsSup_mem hSne hSbdd (isClosed_Icc.inter hU)
      have hac : a ≤ sSup S := le_csSup hSbdd haS
      have hcx_lt : sSup S < x := lt_of_le_of_ne hcS.1.2 fun hcx ↦ hxU (hcx ▸ hcS.2)
      have hcVc : sSup S ∈ Vᶜ := fun hcV ↦
        Set.eq_empty_iff_forall_notMem.mp hdisj (sSup S)
          ⟨⟨hcS.1.1, le_trans hcS.1.2 hx.2⟩, hcS.2, hcV⟩
      obtain ⟨r, _, hball⟩ := Metric.isOpen_iff.mp hV.isOpen_compl (sSup S) hcVc
      let d : ℝ := min x (sSup S + r / 2)
      have hcd : sSup S < d := lt_min hcx_lt (by linarith)
      have hdx : d ≤ x := min_le_left _ _
      have hdIcc : d ∈ Set.Icc a b := ⟨le_trans hac (le_of_lt hcd), le_trans hdx hx.2⟩
      have hd_ball : d ∈ Metric.ball (sSup S) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : d ≤ sSup S + r / 2 := min_le_right _ _
        constructor <;> linarith
      have hdU : d ∈ U := (hcov hdIcc).resolve_right (hball hd_ball)
      have hdS : d ∈ S := ⟨⟨le_trans hac (le_of_lt hcd), hdx⟩, hdU⟩
      exact not_le_of_gt hcd (le_csSup hSbdd hdS)
    · have haV : a ∈ V := (hcov (Set.left_mem_Icc.mpr hab)).resolve_left haU
      right
      intro x hx
      by_contra hxV
      have hxU : x ∈ U := (hcov hx).resolve_right hxV
      let S : Set ℝ := Set.Icc a x ∩ V
      have haS : a ∈ S := ⟨Set.left_mem_Icc.mpr hx.1, haV⟩
      have hSne : S.Nonempty := ⟨a, haS⟩
      have hSbdd : BddAbove S := ⟨x, fun _ hy ↦ hy.1.2⟩
      have hcS : sSup S ∈ S := hsSup_mem hSne hSbdd (isClosed_Icc.inter hV)
      have hac : a ≤ sSup S := le_csSup hSbdd haS
      have hcx_lt : sSup S < x := lt_of_le_of_ne hcS.1.2 fun hcx ↦ hxV (hcx ▸ hcS.2)
      have hcUc : sSup S ∈ Uᶜ := fun hcU ↦
        Set.eq_empty_iff_forall_notMem.mp hdisj (sSup S)
          ⟨⟨hcS.1.1, le_trans hcS.1.2 hx.2⟩, hcU, hcS.2⟩
      obtain ⟨r, _, hball⟩ := Metric.isOpen_iff.mp hU.isOpen_compl (sSup S) hcUc
      let d : ℝ := min x (sSup S + r / 2)
      have hcd : sSup S < d := lt_min hcx_lt (by linarith)
      have hdx : d ≤ x := min_le_left _ _
      have hdIcc : d ∈ Set.Icc a b := ⟨le_trans hac (le_of_lt hcd), le_trans hdx hx.2⟩
      have hd_ball : d ∈ Metric.ball (sSup S) r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : d ≤ sSup S + r / 2 := min_le_right _ _
        constructor <;> linarith
      have hdV : d ∈ V := (hcov hdIcc).resolve_left (hball hd_ball)
      have hdS : d ∈ S := ⟨⟨le_trans hac (le_of_lt hcd), hdx⟩, hdV⟩
      exact not_le_of_gt hcd (le_csSup hSbdd hdS)
  · left
    intro x hx
    exact False.elim (hab (le_trans hx.1 hx.2))

private lemma clopen_horiz_segment_iff {B : Set (ℝ × ℝ)} {U : Set B}
    (hU : IsClopen (subspace feronCrossLimit B) U) {y₀ a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ x ∈ Set.Icc a b, (x, y₀) ∈ B) :
    (⟨(a, y₀), hseg a (Set.left_mem_Icc.mpr hab)⟩ : B) ∈ U ↔
      (⟨(b, y₀), hseg b (Set.right_mem_Icc.mpr hab)⟩ : B) ∈ U := by
  let H₁ : Set ℝ := {x : ℝ | ∃ h : (x, y₀) ∈ B, (⟨(x, y₀), h⟩ : B) ∈ U}
  let H₂ : Set ℝ := {x : ℝ | ∃ h : (x, y₀) ∈ B, (⟨(x, y₀), h⟩ : B) ∉ U}
  have hcl₁ : _root_.IsClosed (Set.Icc a b ∩ H₁) := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun x hx ↦ ?_) _root_.subset_closure
    have hxIcc : x ∈ Set.Icc a b :=
      isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_left hx
    have hxB : (x, y₀) ∈ B := hseg x hxIcc
    refine ⟨hxIcc, hxB, ?_⟩
    have hadh_img : (x, y₀) ∈ feronCrossAdherence (Subtype.val '' U) := by
      have hadh_sub : (x, y₀) ∈
          feronCrossAdherence ((fun t : ℝ ↦ (t, y₀)) '' (Set.Icc a b ∩ H₁)) := by
        rw [← adherence_feronCrossLimit]
        refine (isContinuous_horizMap y₀).isContinuousAdherence (Set.Icc a b ∩ H₁)
          ⟨x, ?_, rfl⟩
        rw [mem_adherence_iff]
        refine ⟨𝓝 x ⊓ 𝓟 (Set.Icc a b ∩ H₁), ?_, mem_topologicalLimit_iff.mpr inf_le_left⟩
        intro S hS
        rw [Filter.mem_inf_principal] at hS
        rcases mem_nhds_iff.mp hS with ⟨V, hVS, hV, hxV⟩
        obtain ⟨y, hyV, hyH⟩ := _root_.mem_closure_iff.mp hx V hV hxV
        exact ⟨y, hVS hyV hyH, hyH⟩
      refine (isCechClosureOp_feronCrossAdherence.mono ?_) hadh_sub
      rintro _ ⟨t, ⟨_, hB, htU⟩, rfl⟩
      exact ⟨⟨(t, y₀), hB⟩, htU, rfl⟩
    have hsub_cl : adherence (subspace feronCrossLimit B) U ⊆ U :=
      isClosed_iff_adherence_subset.mp hU.1
    rw [adherence_subspace isPretopologicalSpace_feronCrossLimit.1.1,
      adherence_feronCrossLimit] at hsub_cl
    exact hsub_cl (a := ⟨(x, y₀), hxB⟩) hadh_img
  have hcl₂ : _root_.IsClosed (Set.Icc a b ∩ H₂) := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun x hx ↦ ?_) _root_.subset_closure
    have hxIcc : x ∈ Set.Icc a b :=
      isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_left hx
    have hxB : (x, y₀) ∈ B := hseg x hxIcc
    refine ⟨hxIcc, hxB, ?_⟩
    have hadh_img : (x, y₀) ∈ feronCrossAdherence (Subtype.val '' Uᶜ) := by
      have hadh_sub : (x, y₀) ∈
          feronCrossAdherence ((fun t : ℝ ↦ (t, y₀)) '' (Set.Icc a b ∩ H₂)) := by
        rw [← adherence_feronCrossLimit]
        refine (isContinuous_horizMap y₀).isContinuousAdherence (Set.Icc a b ∩ H₂)
          ⟨x, ?_, rfl⟩
        rw [mem_adherence_iff]
        refine ⟨𝓝 x ⊓ 𝓟 (Set.Icc a b ∩ H₂), ?_, mem_topologicalLimit_iff.mpr inf_le_left⟩
        intro S hS
        rw [Filter.mem_inf_principal] at hS
        rcases mem_nhds_iff.mp hS with ⟨V, hVS, hV, hxV⟩
        obtain ⟨y, hyV, hyH⟩ := _root_.mem_closure_iff.mp hx V hV hxV
        exact ⟨y, hVS hyV hyH, hyH⟩
      refine (isCechClosureOp_feronCrossAdherence.mono ?_) hadh_sub
      rintro _ ⟨t, ⟨_, hB, htU⟩, rfl⟩
      exact ⟨⟨(t, y₀), hB⟩, htU, rfl⟩
    have hsub_cl : adherence (subspace feronCrossLimit B) Uᶜ ⊆ Uᶜ :=
      isClosed_iff_adherence_subset.mp (isOpen_iff_isClosed_compl.mp hU.2)
    rw [adherence_subspace isPretopologicalSpace_feronCrossLimit.1.1,
      adherence_feronCrossLimit] at hsub_cl
    exact hsub_cl (a := ⟨(x, y₀), hxB⟩) hadh_img
  have hcov : Set.Icc a b ⊆ (Set.Icc a b ∩ H₁) ∪ (Set.Icc a b ∩ H₂) := by
    intro x hx
    by_cases hxU : (⟨(x, y₀), hseg x hx⟩ : B) ∈ U
    · exact Or.inl ⟨hx, hseg x hx, hxU⟩
    · exact Or.inr ⟨hx, hseg x hx, hxU⟩
  have hdisj : Disjoint (Set.Icc a b ∩ H₁) (Set.Icc a b ∩ H₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hxU⟩ ⟨_, _, hxUc⟩
    exact hxUc hxU
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc_real
      (Set.Icc a b ∩ H₁) (Set.Icc a b ∩ H₂) hcl₁ hcl₂ hcov
      (Set.eq_empty_of_forall_notMem fun x ⟨_, hx1, hx2⟩ ↦ Set.disjoint_left.mp hdisj hx1 hx2) with
      hsub1 | hsub2
  · have ha := (hsub1 (Set.left_mem_Icc.mpr hab)).2.2
    have hb := (hsub1 (Set.right_mem_Icc.mpr hab)).2.2
    exact iff_of_true ha hb
  · have ha := (hsub2 (Set.left_mem_Icc.mpr hab)).2.2
    have hb := (hsub2 (Set.right_mem_Icc.mpr hab)).2.2
    exact iff_of_false ha hb

private lemma clopen_vert_segment_iff {B : Set (ℝ × ℝ)} {U : Set B}
    (hU : IsClopen (subspace feronCrossLimit B) U) {x₀ a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ y ∈ Set.Icc a b, (x₀, y) ∈ B) :
    (⟨(x₀, a), hseg a (Set.left_mem_Icc.mpr hab)⟩ : B) ∈ U ↔
      (⟨(x₀, b), hseg b (Set.right_mem_Icc.mpr hab)⟩ : B) ∈ U := by
  let V₁ : Set ℝ := {y : ℝ | ∃ h : (x₀, y) ∈ B, (⟨(x₀, y), h⟩ : B) ∈ U}
  let V₂ : Set ℝ := {y : ℝ | ∃ h : (x₀, y) ∈ B, (⟨(x₀, y), h⟩ : B) ∉ U}
  have hcl₁ : _root_.IsClosed (Set.Icc a b ∩ V₁) := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy ↦ ?_) _root_.subset_closure
    have hyIcc : y ∈ Set.Icc a b :=
      isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_left hy
    have hyB : (x₀, y) ∈ B := hseg y hyIcc
    refine ⟨hyIcc, hyB, ?_⟩
    have hadh_img : (x₀, y) ∈ feronCrossAdherence (Subtype.val '' U) := by
      have hadh_sub : (x₀, y) ∈
          feronCrossAdherence ((fun t : ℝ ↦ (x₀, t)) '' (Set.Icc a b ∩ V₁)) := by
        rw [← adherence_feronCrossLimit]
        refine (isContinuous_vertMap x₀).isContinuousAdherence (Set.Icc a b ∩ V₁)
          ⟨y, ?_, rfl⟩
        rw [mem_adherence_iff]
        refine ⟨𝓝 y ⊓ 𝓟 (Set.Icc a b ∩ V₁), ?_, mem_topologicalLimit_iff.mpr inf_le_left⟩
        intro S hS
        rw [Filter.mem_inf_principal] at hS
        rcases mem_nhds_iff.mp hS with ⟨V, hVS, hV, hyV⟩
        obtain ⟨z, hzV, hzV₁⟩ := _root_.mem_closure_iff.mp hy V hV hyV
        exact ⟨z, hVS hzV hzV₁, hzV₁⟩
      refine (isCechClosureOp_feronCrossAdherence.mono ?_) hadh_sub
      rintro _ ⟨t, ⟨_, hB, htU⟩, rfl⟩
      exact ⟨⟨(x₀, t), hB⟩, htU, rfl⟩
    have hsub_cl : adherence (subspace feronCrossLimit B) U ⊆ U :=
      isClosed_iff_adherence_subset.mp hU.1
    rw [adherence_subspace isPretopologicalSpace_feronCrossLimit.1.1,
      adherence_feronCrossLimit] at hsub_cl
    exact hsub_cl (a := ⟨(x₀, y), hyB⟩) hadh_img
  have hcl₂ : _root_.IsClosed (Set.Icc a b ∩ V₂) := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm (fun y hy ↦ ?_) _root_.subset_closure
    have hyIcc : y ∈ Set.Icc a b :=
      isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_left hy
    have hyB : (x₀, y) ∈ B := hseg y hyIcc
    refine ⟨hyIcc, hyB, ?_⟩
    have hadh_img : (x₀, y) ∈ feronCrossAdherence (Subtype.val '' Uᶜ) := by
      have hadh_sub : (x₀, y) ∈
          feronCrossAdherence ((fun t : ℝ ↦ (x₀, t)) '' (Set.Icc a b ∩ V₂)) := by
        rw [← adherence_feronCrossLimit]
        refine (isContinuous_vertMap x₀).isContinuousAdherence (Set.Icc a b ∩ V₂)
          ⟨y, ?_, rfl⟩
        rw [mem_adherence_iff]
        refine ⟨𝓝 y ⊓ 𝓟 (Set.Icc a b ∩ V₂), ?_, mem_topologicalLimit_iff.mpr inf_le_left⟩
        intro S hS
        rw [Filter.mem_inf_principal] at hS
        rcases mem_nhds_iff.mp hS with ⟨V, hVS, hV, hyV⟩
        obtain ⟨z, hzV, hzV₂⟩ := _root_.mem_closure_iff.mp hy V hV hyV
        exact ⟨z, hVS hzV hzV₂, hzV₂⟩
      refine (isCechClosureOp_feronCrossAdherence.mono ?_) hadh_sub
      rintro _ ⟨t, ⟨_, hB, htU⟩, rfl⟩
      exact ⟨⟨(x₀, t), hB⟩, htU, rfl⟩
    have hsub_cl : adherence (subspace feronCrossLimit B) Uᶜ ⊆ Uᶜ :=
      isClosed_iff_adherence_subset.mp (isOpen_iff_isClosed_compl.mp hU.2)
    rw [adherence_subspace isPretopologicalSpace_feronCrossLimit.1.1,
      adherence_feronCrossLimit] at hsub_cl
    exact hsub_cl (a := ⟨(x₀, y), hyB⟩) hadh_img
  have hcov : Set.Icc a b ⊆ (Set.Icc a b ∩ V₁) ∪ (Set.Icc a b ∩ V₂) := by
    intro y hy
    by_cases hyU : (⟨(x₀, y), hseg y hy⟩ : B) ∈ U
    · exact Or.inl ⟨hy, hseg y hy, hyU⟩
    · exact Or.inr ⟨hy, hseg y hy, hyU⟩
  have hdisj : Disjoint (Set.Icc a b ∩ V₁) (Set.Icc a b ∩ V₂) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, _, hyU⟩ ⟨_, _, hyUc⟩
    exact hyUc hyU
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc_real
      (Set.Icc a b ∩ V₁) (Set.Icc a b ∩ V₂) hcl₁ hcl₂ hcov
      (Set.eq_empty_of_forall_notMem fun y ⟨_, hy1, hy2⟩ ↦ Set.disjoint_left.mp hdisj hy1 hy2) with
      hsub1 | hsub2
  · have ha := (hsub1 (Set.left_mem_Icc.mpr hab)).2.2
    have hb := (hsub1 (Set.right_mem_Icc.mpr hab)).2.2
    exact iff_of_true ha hb
  · have ha := (hsub2 (Set.left_mem_Icc.mpr hab)).2.2
    have hb := (hsub2 (Set.right_mem_Icc.mpr hab)).2.2
    exact iff_of_false ha hb

/-- **Remark `rem:enotidempotent`** (open triangle connectedness): the open triangle
`B = {(x, y) ∈ ℝ² | 0 < x < y < 1}` is connected in the Féron-cross pretopology
`feronCrossLimit`. -/
theorem isConnectedSubset_feronCross_openTriangle :
    IsConnectedSubset feronCrossLimit {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1} := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
  intro U hU
  have h_equiv : ∀ p₁ p₂ : B, p₁ ∈ U ↔ p₂ ∈ U := by
    rintro ⟨⟨x₁, y₁⟩, hx₁, hxy₁, hy₁⟩ ⟨⟨x₂, y₂⟩, hx₂, hxy₂, hy₂⟩
    let x₀ : ℝ := min x₁ x₂
    let y₀ : ℝ := max y₁ y₂
    have hseg1 : ∀ x ∈ Set.Icc x₀ x₁, (x, y₁) ∈ B := by
      rintro x ⟨hx0, hx1⟩
      refine ⟨lt_of_lt_of_le (lt_min hx₁ hx₂) hx0, lt_of_le_of_lt hx1 hxy₁, hy₁⟩
    have hseg2 : ∀ y ∈ Set.Icc y₁ y₀, (x₀, y) ∈ B := by
      rintro y ⟨hy1, hy0⟩
      refine ⟨lt_min hx₁ hx₂, lt_of_lt_of_le (lt_of_le_of_lt (min_le_left x₁ x₂) hxy₁) hy1,
        lt_of_le_of_lt hy0 (max_lt hy₁ hy₂)⟩
    have hseg3 : ∀ x ∈ Set.Icc x₀ x₂, (x, y₀) ∈ B := by
      rintro x ⟨hx0, hx2⟩
      refine ⟨lt_of_lt_of_le (lt_min hx₁ hx₂) hx0,
        lt_of_le_of_lt hx2 (lt_of_lt_of_le hxy₂ (le_max_right y₁ y₂)), max_lt hy₁ hy₂⟩
    have hseg4 : ∀ y ∈ Set.Icc y₂ y₀, (x₂, y) ∈ B := by
      rintro y ⟨hy2, hy0⟩
      refine ⟨hx₂, lt_of_lt_of_le hxy₂ hy2, lt_of_le_of_lt hy0 (max_lt hy₁ hy₂)⟩
    have h1 := clopen_horiz_segment_iff hU (min_le_left x₁ x₂) hseg1
    have h2 := clopen_vert_segment_iff hU (le_max_left y₁ y₂) hseg2
    have h3 := clopen_horiz_segment_iff hU (min_le_right x₁ x₂) hseg3
    have h4 := clopen_vert_segment_iff hU (le_max_right y₁ y₂) hseg4
    exact h1.symm.trans (h2.trans (h3.trans h4.symm))
  have hp₀ : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ B := ⟨by norm_num, by norm_num, by norm_num⟩
  by_cases h0 : (⟨(1 / 4, 1 / 2), hp₀⟩ : B) ∈ U
  · right
    ext p
    simp only [Set.mem_univ, iff_true]
    exact (h_equiv ⟨(1 / 4, 1 / 2), hp₀⟩ p).mp h0
  · left
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hpU
    exact h0 ((h_equiv ⟨(1 / 4, 1 / 2), hp₀⟩ p).mpr hpU)

private lemma feronCrossAdherence_subset_closedTriangle {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}) :
    feronCrossAdherence S ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
  rintro ⟨x, y⟩ hp
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx
    push Not at hx
    obtain ⟨q, hqB, hqS⟩ := hp (-x) (neg_pos.mpr hx)
    have hq0 := (hS hqS).1
    rcases hqB with ⟨hq1, _⟩ | ⟨hq1, _⟩
    · rw [Set.mem_singleton_iff] at hq1
      linarith
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq1
      linarith
  · by_contra hxy
    push Not at hxy
    obtain ⟨q, hqB, hqS⟩ := hp ((x - y) / 2) (by linarith)
    have hqle := (hS hqS).2.1
    rcases hqB with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · rw [Set.mem_singleton_iff] at hq1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq2
      linarith
    · rw [Set.mem_singleton_iff] at hq2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq1
      linarith
  · by_contra hy
    push Not at hy
    obtain ⟨q, hqB, hqS⟩ := hp (y - 1) (by linarith)
    have hq1 := (hS hqS).2.2
    rcases hqB with ⟨_, hq2⟩ | ⟨_, hq2⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq2
      linarith
    · rw [Set.mem_singleton_iff] at hq2
      linarith

/-- **Remark `rem:enotidempotent`** (first enclosure computation): for the open triangle
`B = {(x, y) ∈ ℝ² | 0 < x < y < 1}` in `feronCrossLimit`,
`enclosure feronCrossLimit B = {(x, y) ∈ ℝ² | 0 ≤ x ≤ y ≤ 1} \ {(0, 0), (0, 1), (1, 1)}`. -/
theorem enclosure_feronCross_openTriangle :
    enclosure feronCrossLimit {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} \ {(0, 0), (0, 1), (1, 1)} := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
  have hne : B.Nonempty := ⟨(1 / 4, 1 / 2), by norm_num, by norm_num, by norm_num⟩
  have hconn := isConnectedSubset_feronCross_openTriangle
  rw [enclosure_eq_adherence_reciprocalModification
      isPretopologicalSpace_feronCrossLimit.1 hne hconn,
    adherence_reciprocalModification isPretopologicalSpace_feronCrossLimit.1]
  have hupper : upperDualAdherence feronCrossLimit B ⊆ B := by
    intro p ⟨q, hqp, hqB⟩
    have heq : q = p := (isT1_iff_pure_eq isPretopologicalSpace_feronCrossLimit.1.1).mp
      isT1_feronCrossLimit p q hqp
    exact heq ▸ hqB
  rw [Set.union_eq_left.mpr
    (hupper.trans ((forall_subset_adherence_iff_isCentered
      isPretopologicalSpace_feronCrossLimit.1.1).mpr
      isPretopologicalSpace_feronCrossLimit.1.2 B)), adherence_feronCrossLimit]
  refine Set.Subset.antisymm (fun p hp ↦ ?_) ?_
  · refine ⟨feronCrossAdherence_subset_closedTriangle
      (fun q hq ↦ by dsimp only [B] at hq; exact ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩)
      hp, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · obtain ⟨q, hqB, hq⟩ := hp 1 zero_lt_one
      dsimp only [B] at hq
      rcases hqB with ⟨hq1, _⟩ | ⟨_, hq2⟩
      · simp at hq1; linarith [hq.1]
      · simp at hq2; linarith [hq.1, hq.2.1]
    · obtain ⟨q, hqB, hq⟩ := hp 1 zero_lt_one
      dsimp only [B] at hq
      rcases hqB with ⟨hq1, _⟩ | ⟨_, hq2⟩
      · simp at hq1; linarith [hq.1]
      · simp at hq2; linarith [hq.2.2]
    · obtain ⟨q, hqB, hq⟩ := hp 1 zero_lt_one
      dsimp only [B] at hq
      rcases hqB with ⟨hq1, _⟩ | ⟨_, hq2⟩
      · simp at hq1; linarith [hq.2.1, hq.2.2]
      · simp at hq2; linarith [hq.2.2]
  · rintro ⟨x, y⟩ ⟨⟨hx0, hxy, hy1⟩, hnot_corner⟩ r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and]
      at hnot_corner
    rcases hnot_corner with ⟨hc00, hc01, hc11⟩
    by_cases hx_pos : 0 < x
    · by_cases hy_lt : y < 1
      · by_cases hxy_lt : x < y
        · exact ⟨(x, y), mem_feronCrossBall_self hr, hx_pos, hxy_lt, hy_lt⟩
        · have hxy_eq : x = y := le_antisymm hxy (not_lt.mp hxy_lt)
          let δ : ℝ := min (r / 2) ((1 - x) / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          refine ⟨(x, x + δ), Or.inl ⟨rfl, ?_⟩, hx_pos, by linarith, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have : δ ≤ r / 2 := min_le_left _ _
            constructor <;> linarith [hxy_eq]
          · have : δ ≤ (1 - x) / 2 := min_le_right _ _
            linarith
      · have hy_eq : y = 1 := le_antisymm hy1 (not_lt.mp hy_lt)
        have hx_lt1 : x < 1 := lt_of_le_of_ne (hy_eq ▸ hxy) fun hx1 ↦ hc11 hx1 hy_eq
        let δ : ℝ := min (r / 2) ((1 - x) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        refine ⟨(x, 1 - δ), Or.inl ⟨rfl, ?_⟩, hx_pos, ?_, by linarith⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : δ ≤ r / 2 := min_le_left _ _
          constructor <;> linarith [hy_eq]
        · have : δ ≤ (1 - x) / 2 := min_le_right _ _
          linarith
    · have hx_eq : x = 0 := le_antisymm (not_lt.mp hx_pos) hx0
      have hy_pos : 0 < y := lt_of_le_of_ne (hx_eq ▸ hxy) fun hy0 ↦ hc00 hx_eq hy0.symm
      have hy_lt1 : y < 1 := lt_of_le_of_ne hy1 fun hy1' ↦ hc01 hx_eq hy1'
      let δ : ℝ := min (r / 2) (y / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨(δ, y), Or.inr ⟨?_, rfl⟩, hδ_pos, ?_, hy_lt1⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : δ ≤ r / 2 := min_le_left _ _
        constructor <;> linarith [hx_eq]
      · have : δ ≤ y / 2 := min_le_right _ _
        linarith

/-- **Remark `rem:enotidempotent`** (second enclosure computation): applying `enclosure` a second
time to the open triangle `B = {(x, y) ∈ ℝ² | 0 < x < y < 1}` yields the full closed triangle
`{(x, y) ∈ ℝ² | 0 ≤ x ≤ y ≤ 1}`. -/
theorem enclosure_enclosure_feronCross_openTriangle :
    enclosure feronCrossLimit
      (enclosure feronCrossLimit {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
  let E : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1} \ {(0, 0), (0, 1), (1, 1)}
  have hneB : B.Nonempty := ⟨(1 / 4, 1 / 2), by norm_num, by norm_num, by norm_num⟩
  have hconnB := isConnectedSubset_feronCross_openTriangle
  have hE_eq : enclosure feronCrossLimit B = E := enclosure_feronCross_openTriangle
  have hconnE : IsConnectedSubset feronCrossLimit E := by
    rw [← hE_eq]
    exact encloses_enclosure hneB hconnB _ (subset_enclosure hconnB) Set.Subset.rfl
  have hneE : E.Nonempty := by
    rw [← hE_eq]
    exact hneB.mono (subset_enclosure hconnB)
  change enclosure feronCrossLimit (enclosure feronCrossLimit B) = _
  rw [hE_eq,
    enclosure_eq_adherence_reciprocalModification
      isPretopologicalSpace_feronCrossLimit.1 hneE hconnE,
    adherence_reciprocalModification isPretopologicalSpace_feronCrossLimit.1]
  have hupper : upperDualAdherence feronCrossLimit E ⊆ E := by
    intro p ⟨q, hqp, hqE⟩
    have heq : q = p := (isT1_iff_pure_eq isPretopologicalSpace_feronCrossLimit.1.1).mp
      isT1_feronCrossLimit p q hqp
    exact heq ▸ hqE
  rw [Set.union_eq_left.mpr
    (hupper.trans ((forall_subset_adherence_iff_isCentered
      isPretopologicalSpace_feronCrossLimit.1.1).mpr
      isPretopologicalSpace_feronCrossLimit.1.2 E)), adherence_feronCrossLimit]
  refine Set.Subset.antisymm (feronCrossAdherence_subset_closedTriangle Set.sdiff_subset) ?_
  intro p hpT r hr
  by_cases hpE : p ∈ E
  · exact ⟨p, mem_feronCrossBall_self hr, hpE⟩
  · have hcorner : p ∈ ({(0, 0), (0, 1), (1, 1)} : Set (ℝ × ℝ)) := by
      by_contra hnot
      exact hpE ⟨hpT, hnot⟩
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le_r : δ ≤ r / 2 := min_le_left _ _
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcorner
    rcases hcorner with rfl | rfl | rfl
    · refine ⟨(0, δ), Or.inl ⟨rfl, ?_⟩, ⟨le_rfl, by linarith, by linarith⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and]
        refine ⟨fun _ _ ↦ by linarith, fun _ _ ↦ by linarith, fun h01 _ ↦ by norm_num at h01⟩
    · refine ⟨(0, 1 - δ), Or.inl ⟨rfl, ?_⟩, ⟨le_rfl, by linarith, by linarith⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and]
        refine ⟨fun _ _ ↦ by linarith, fun _ _ ↦ by linarith, fun h01 _ ↦ by norm_num at h01⟩
    · refine ⟨(1 - δ, 1), Or.inr ⟨?_, rfl⟩, ⟨by linarith, by linarith, le_rfl⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and]
        refine ⟨fun h10 ↦ by linarith, fun h10 ↦ by linarith, fun _ _ ↦ by linarith⟩

/-- **Remark `rem:enotidempotent`** (non-idempotence of `enclosure`): in the $T_1$ Féron-cross
pretopology `feronCrossLimit`, `enclosure feronCrossLimit` is not idempotent. -/
theorem enclosure_feronCross_not_idempotent :
    let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
    enclosure feronCrossLimit (enclosure feronCrossLimit B) ≠ enclosure feronCrossLimit B := by
  intro B heq
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈
      enclosure feronCrossLimit (enclosure feronCrossLimit B) := by
    rw [enclosure_enclosure_feronCross_openTriangle]
    exact ⟨le_rfl, zero_le_one, le_rfl⟩
  rw [heq, enclosure_feronCross_openTriangle] at hmem
  exact hmem.2 (Or.inr (Or.inl rfl))

end FeronCrossCounterexample

section SandwichPropertyAndExamples

universe u

variable {X : Type u}

/-- **Corollary `cor:adhofconnectedisclosed`** (first part, Castro Herrejón & Mynard, Section 5):
if `(X, L)` is a $T_1$ Kent convergence space and `A` is a nonempty connected subset, then
`enclosure L A = adherence L A`. -/
theorem enclosure_eq_adherence_of_isT1 {L : Filter X → Set X}
    (hL : IsKentSpace L) (hT1 : IsT1 L) {A : Set X}
    (hne : A.Nonempty) (hA : IsConnectedSubset L A) :
    enclosure L A = adherence L A := by
  rw [enclosure_eq_adherence_reciprocalModification hL hne hA,
    adherence_reciprocalModification hL A]
  have hupper : upperDualAdherence L A ⊆ A := by
    intro t ht
    rcases ht with ⟨y, hyt, hyA⟩
    exact ((isT1_iff_pure_eq hL.1).mp hT1 t y hyt) ▸ hyA
  exact Set.union_eq_left.mpr
    (hupper.trans ((forall_subset_adherence_iff_isCentered hL.1).mpr hL.2 A))

/-- **Corollary `cor:adhofconnectedisclosed`** (second part, Castro Herrejón & Mynard, Section 5):
in a $T_1$ Kent convergence space `(X, L)`, for a nonempty connected subset `A`, `closure L A`
encloses `A` if and only if `adherence L A = closure L A`. -/
theorem encloses_closure_iff_adherence_eq_closure {L : Filter X → Set X}
    (hL : IsKentSpace L) (hT1 : IsT1 L) {A : Set X}
    (hne : A.Nonempty) (hA : IsConnectedSubset L A) :
    Encloses L (FilterConvergence.closure L A) A ↔
      adherence L A = FilterConvergence.closure L A := by
  rw [encloses_iff_subset_enclosure (subset_closure L A) hne,
    enclosure_eq_adherence_of_isT1 hL hT1 hne hA]
  refine ⟨fun hsub ↦ Set.Subset.antisymm ?_ hsub, fun heq ↦ heq.ge⟩
  have h1 : iteratedAdherence L (1 : Ordinal.{u}) A ⊆ FilterConvergence.closure L A :=
    iteratedAdherence_subset_closure L (1 : Ordinal.{u}) A
  have h1_eq : iteratedAdherence L (1 : Ordinal.{u}) A = adherence L A := by
    have h01 : (1 : Ordinal.{u}) = (0 : Ordinal.{u}) + 1 := (zero_add 1).symm
    rw [h01, iteratedAdherence_succ hL.2 (0 : Ordinal.{u}) A, iteratedAdherence_zero]
  rwa [h1_eq] at h1

/-- A convergence space `(X, L)` has the *sandwich property* if `FilterConvergence.closure L A`
encloses `A` for every `L`-connected subset `A` of `X` (Castro Herrejón & Mynard, Section 5). -/
@[expose] def HasSandwichProperty (L : Filter X → Set X) : Prop :=
  ∀ A : Set X, IsConnectedSubset L A → Encloses L (FilterConvergence.closure L A) A

/-- Definitional unfolding of `HasSandwichProperty`. -/
lemma hasSandwichProperty_def (L : Filter X → Set X) :
    HasSandwichProperty L =
      ∀ A : Set X, IsConnectedSubset L A → Encloses L (FilterConvergence.closure L A) A :=
  rfl

/-- Unfolding characterization of `HasSandwichProperty`. -/
@[grind =]
lemma hasSandwichProperty_iff {L : Filter X → Set X} :
    HasSandwichProperty L ↔
      ∀ A : Set X, IsConnectedSubset L A → Encloses L (FilterConvergence.closure L A) A :=
  Iff.rfl

/-- Any Kent convergence space `(X, L)` satisfying `S₀ L = T L` has the sandwich property
(Castro Herrejón & Mynard, Section 5). -/
theorem hasSandwichProperty_of_pretopologicalModification_eq_topologicalModification
    {L : Filter X → Set X} (hL : IsKentSpace L)
    (heq : pretopologicalModification L = topologicalModification L) :
    HasSandwichProperty L := by
  have hdef : HasTopologicalDefectOne L :=
    (hasTopologicalDefectOne_iff_pretopologicalModification_eq_topologicalModification hL).mpr heq
  intro A hA
  rw [← hdef A]
  exact encloses_adherence hL hA

/-- **Example `exa:bisequence`** (first part, Castro Herrejón & Mynard, Section 5): the
bisequence pretopology `biseqLimit` is non-topological
(`biseqLimit ≠ topologicalModification biseqLimit`, equivalently `S₀ biseqLimit ≠ T biseqLimit`). -/
theorem biseqLimit_ne_topologicalModification :
    biseqLimit ≠ topologicalModification biseqLimit := by
  intro heq
  let S : Set BiseqPoint := Set.range fun p : ℕ × ℕ ↦ biseqIsolated p.1 p.2
  have htop_cl : biseqTop ∈ FilterConvergence.closure biseqLimit S := by
    rw [FilterConvergence.mem_closure_iff]
    intro C hC hSC
    have hcol : ∀ n : ℕ, biseqCol n ∈ C := by
      intro n
      apply isClosed_iff_adherence_subset.mp hC
      rw [adherence_biseqLimit]
      right
      left
      refine ⟨n, rfl, ?_⟩
      have heqU : {k : ℕ | biseqIsolated n k ∈ C} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hSC ⟨(n, k), rfl⟩
      rw [heqU]
      exact Set.infinite_univ
    apply isClosed_iff_adherence_subset.mp hC
    rw [adherence_biseqLimit]
    right
    right
    refine ⟨rfl, ?_⟩
    have heqU : {n : ℕ | biseqCol n ∈ C} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hcol n
    rw [heqU]
    exact Set.infinite_univ
  have htop_not_adh : biseqTop ∉ adherence biseqLimit S := by
    rw [adherence_biseqLimit]
    rintro (⟨⟨n, k⟩, h⟩ | (⟨n, h, _⟩ | ⟨_, hinf⟩))
    · exact nomatch h
    · exact nomatch h
    · have hempty : {n : ℕ | biseqCol n ∈ S} = ∅ := by
        ext n
        simp only [S, Set.mem_ofPred_eq, Set.mem_range, Set.mem_empty_iff_false, iff_false,
          not_exists]
        rintro ⟨_, _⟩ h
        exact nomatch h
      rw [hempty] at hinf
      exact Set.finite_empty.not_infinite hinf
  have hadh_eq : adherence biseqLimit S = FilterConvergence.closure biseqLimit S := by
    conv_lhs => rw [heq]
    exact adherence_topologicalModification isPretopologicalSpace_biseqLimit.1 S
  exact htop_not_adh (hadh_eq ▸ htop_cl)

/-- **Example `exa:bisequence`** (second part, Castro Herrejón & Mynard, Section 5): the only
nonempty connected subsets of `biseqLimit` are singletons. -/
theorem eq_singleton_of_isConnectedSubset_biseqLimit {A : Set BiseqPoint}
    (hne : A.Nonempty) (hA : IsConnectedSubset biseqLimit A) :
    ∃ x : BiseqPoint, A = {x} := by
  by_cases hiso : ∃ n k : ℕ, biseqIsolated n k ∈ A
  · obtain ⟨n, k, hnk⟩ := hiso
    refine ⟨biseqIsolated n k, ?_⟩
    let U : Set A := {⟨biseqIsolated n k, hnk⟩}
    have hU_cl : FilterConvergence.IsClosed (subspace biseqLimit A) U := by
      have hpre : U = Subtype.val ⁻¹' ({biseqIsolated n k} : Set BiseqPoint) := by
        ext a
        simp [U, Subtype.ext_iff]
      rw [hpre]
      exact (isT1_biseqLimit (biseqIsolated n k)).subspace
        isPretopologicalSpace_biseqLimit.1.1 A
    have hUc_cl : FilterConvergence.IsClosed (subspace biseqLimit A) Uᶜ := by
      rw [isClosed_iff_adherence_subset, adherence_subspace isPretopologicalSpace_biseqLimit.1.1,
        adherence_biseqLimit]
      intro a ha haU
      change a ∈ U at haU
      rw [Set.mem_singleton_iff] at haU
      rcases ha with ha_im | (⟨m, hm, _⟩ | ⟨htop, _⟩)
      · rcases ha_im with ⟨b, hbUc, hba⟩
        exact hbUc ((Subtype.ext hba : b = a) ▸ (Set.mem_singleton_iff.mpr haU))
      · rw [haU] at hm
        exact nomatch hm
      · rw [haU] at htop
        exact nomatch htop
    rcases hA U ⟨hU_cl, isOpen_iff_isClosed_compl.mpr hUc_cl⟩ with hEmpty | hUniv
    · have hmem : (⟨biseqIsolated n k, hnk⟩ : A) ∈ U := rfl
      rw [hEmpty] at hmem
      exact False.elim hmem
    · ext x
      refine ⟨fun hxA ↦ ?_, fun hx ↦ Set.mem_singleton_iff.mp hx ▸ hnk⟩
      have hmem : (⟨x, hxA⟩ : A) ∈ (Set.univ : Set A) := trivial
      rw [← hUniv] at hmem
      exact congrArg Subtype.val hmem
  · push Not at hiso
    by_cases hcol : ∃ n : ℕ, biseqCol n ∈ A
    · obtain ⟨n, hn⟩ := hcol
      refine ⟨biseqCol n, ?_⟩
      let U : Set A := {⟨biseqCol n, hn⟩}
      have hU_cl : FilterConvergence.IsClosed (subspace biseqLimit A) U := by
        have hpre : U = Subtype.val ⁻¹' ({biseqCol n} : Set BiseqPoint) := by
          ext a
          simp [U, Subtype.ext_iff]
        rw [hpre]
        exact (isT1_biseqLimit (biseqCol n)).subspace
          isPretopologicalSpace_biseqLimit.1.1 A
      have hUc_cl : FilterConvergence.IsClosed (subspace biseqLimit A) Uᶜ := by
        rw [isClosed_iff_adherence_subset, adherence_subspace isPretopologicalSpace_biseqLimit.1.1,
          adherence_biseqLimit]
        intro a ha haU
        change a ∈ U at haU
        rw [Set.mem_singleton_iff] at haU
        rcases ha with ha_im | (⟨m, hm, hinf⟩ | ⟨htop, _⟩)
        · rcases ha_im with ⟨b, hbUc, hba⟩
          exact hbUc ((Subtype.ext hba : b = a) ▸ (Set.mem_singleton_iff.mpr haU))
        · have hempty : {k : ℕ | biseqIsolated m k ∈ Subtype.val '' Uᶜ} = ∅ := by
            ext k
            simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
              exists_eq_right, Set.mem_empty_iff_false, iff_false, not_exists]
            intro hkA _
            exact hiso m k hkA
          rw [hempty] at hinf
          exact Set.finite_empty.not_infinite hinf
        · rw [haU] at htop
          exact nomatch htop
      rcases hA U ⟨hU_cl, isOpen_iff_isClosed_compl.mpr hUc_cl⟩ with hEmpty | hUniv
      · have hmem : (⟨biseqCol n, hn⟩ : A) ∈ U := rfl
        rw [hEmpty] at hmem
        exact False.elim hmem
      · ext x
        refine ⟨fun hxA ↦ ?_, fun hx ↦ Set.mem_singleton_iff.mp hx ▸ hn⟩
        have hmem : (⟨x, hxA⟩ : A) ∈ (Set.univ : Set A) := trivial
        rw [← hUniv] at hmem
        exact congrArg Subtype.val hmem
    · push Not at hcol
      refine ⟨biseqTop, ?_⟩
      ext x
      refine ⟨fun hxA ↦ ?_, fun hx ↦ ?_⟩
      · cases x with
        | inl nk => exact False.elim (hiso nk.1 nk.2 hxA)
        | inr r =>
          cases r with
          | inl n => exact False.elim (hcol n hxA)
          | inr u => rfl
      · obtain ⟨y, hyA⟩ := hne
        have hy_top : y = biseqTop := by
          cases y with
          | inl nk => exact False.elim (hiso nk.1 nk.2 hyA)
          | inr r =>
            cases r with
            | inl n => exact False.elim (hcol n hyA)
            | inr u => rfl
        rw [Set.mem_singleton_iff.mp hx, ← hy_top]
        exact hyA

/-- **Example `exa:bisequence`** (third part, Castro Herrejón & Mynard, Section 5): the
bisequence pretopology `biseqLimit` has the sandwich property. -/
theorem biseqLimit_hasSandwichProperty : HasSandwichProperty biseqLimit := by
  intro A hA
  rcases Set.eq_empty_or_nonempty A with rfl | hne
  · have hcl0 : FilterConvergence.closure biseqLimit ∅ = ∅ :=
      Set.subset_empty_iff.mp (closure_minimal
        (isClosed_iff_adherence_subset.mpr (by rw [(isAdherenceOp_adherence biseqLimit).1]))
        (Set.empty_subset _))
    rw [hcl0]
    intro B _ hB
    rw [Set.subset_empty_iff.mp hB]
    exact isConnectedSubset_empty biseqLimit
  · obtain ⟨x, rfl⟩ := eq_singleton_of_isConnectedSubset_biseqLimit hne hA
    have hcl : FilterConvergence.closure biseqLimit ({x} : Set BiseqPoint) = {x} :=
      Set.Subset.antisymm (closure_minimal (isT1_biseqLimit x) Set.Subset.rfl)
        (subset_closure biseqLimit {x})
    rw [hcl]
    intro B hAB hBA
    rw [Set.Subset.antisymm hBA hAB]
    exact hA

/-- Čech closure operator for the triangular 3-cycle pretopology on `Fin 3` (`0 → 1 → 2 → 0`,
Castro Herrejón & Mynard, Section 5). -/
def triCycleAdherence (S : Set (Fin 3)) : Set (Fin 3) :=
  S ∪ {y : Fin 3 | (0 ∈ S ∧ y = 1) ∨ (1 ∈ S ∧ y = 2) ∨ (2 ∈ S ∧ y = 0)}

/-- `triCycleAdherence` is a Čech closure operator on `Fin 3`. -/
theorem isCechClosureOp_triCycleAdherence :
    TopologicalSpace.IsCechClosureOp triCycleAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨by ext y; simp [triCycleAdherence], fun _ _ hx ↦ Or.inl hx,
    fun U V ↦ Set.ext fun y ↦ ?_⟩
  simp only [triCycleAdherence, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Triangular 3-cycle pretopology on `Fin 3` (`0 → 1 → 2 → 0`,
Castro Herrejón & Mynard, Section 5). -/
def triCycleLimit : Filter (Fin 3) → Set (Fin 3) :=
  adherenceLimit triCycleAdherence

/-- `triCycleLimit` is a pretopological space. -/
theorem isPretopologicalSpace_triCycleLimit : IsPretopologicalSpace triCycleLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_triCycleAdherence

/-- The adherence operator of `triCycleLimit` is `triCycleAdherence`. -/
@[simp]
theorem adherence_triCycleLimit : adherence triCycleLimit = triCycleAdherence :=
  adherence_adherenceLimit isCechClosureOp_triCycleAdherence

/-- Every subset of `Fin 3` is connected in the triangular 3-cycle pretopology `triCycleLimit`
(Castro Herrejón & Mynard, Section 5). -/
theorem isConnectedSubset_triCycleLimit (A : Set (Fin 3)) :
    IsConnectedSubset triCycleLimit A := by
  intro U hU
  by_cases hEmpty : U = ∅
  · exact Or.inl hEmpty
  · right
    rw [Set.eq_univ_iff_forall]
    intro b
    by_contra hbU
    obtain ⟨a, haU⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hclU : adherence (subspace triCycleLimit A) U ⊆ U :=
      isClosed_iff_adherence_subset.mp hU.1
    have hclUc : adherence (subspace triCycleLimit A) Uᶜ ⊆ Uᶜ :=
      isClosed_iff_adherence_subset.mp (isOpen_iff_isClosed_compl.mp hU.2)
    rw [adherence_subspace isPretopologicalSpace_triCycleLimit.1.1,
      adherence_triCycleLimit] at hclU hclUc
    have ha_im : a.1 ∈ Subtype.val '' U := ⟨a, haU, rfl⟩
    have hb_im : b.1 ∈ Subtype.val '' Uᶜ := ⟨b, hbU, rfl⟩
    have hab_ne : a.1 ≠ b.1 := fun h ↦ hbU (Subtype.ext h ▸ haU)
    have hstep : b.1 ∈ triCycleAdherence (Subtype.val '' U) ∨
        a.1 ∈ triCycleAdherence (Subtype.val '' Uᶜ) := by
      rcases a with ⟨va, hva⟩
      rcases b with ⟨vb, hvb⟩
      fin_cases va <;> fin_cases vb
      · exact False.elim (hab_ne rfl)
      · exact Or.inl (Or.inr (Or.inl ⟨ha_im, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb_im, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hb_im, rfl⟩))
      · exact False.elim (hab_ne rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ha_im, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨ha_im, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb_im, rfl⟩)))
      · exact False.elim (hab_ne rfl)
    rcases hstep with hb_adh | ha_adh
    · exact hbU (hclU (a := b) hb_adh)
    · exact hclUc (a := a) ha_adh haU

/-- The triangular 3-cycle pretopology `triCycleLimit` has the sandwich property
(Castro Herrejón & Mynard, Section 5). -/
theorem triCycleLimit_hasSandwichProperty : HasSandwichProperty triCycleLimit :=
  fun _ _ B _ _ ↦ isConnectedSubset_triCycleLimit B

/-- In `triCycleLimit`, `adherence triCycleLimit {0} = {0, 1}`
(Castro Herrejón & Mynard, Section 5). -/
theorem adherence_singleton_zero_triCycleLimit :
    adherence triCycleLimit ({0} : Set (Fin 3)) = {0, 1} := by
  rw [adherence_triCycleLimit]
  ext x
  fin_cases x <;> simp [triCycleAdherence]

/-- In `triCycleLimit`, `FilterConvergence.closure triCycleLimit {0} = Set.univ`
(Castro Herrejón & Mynard, Section 5). -/
theorem closure_singleton_zero_triCycleLimit :
    FilterConvergence.closure triCycleLimit ({0} : Set (Fin 3)) = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
  rw [FilterConvergence.mem_closure_iff]
  intro C hC h0C
  have h0 : (0 : Fin 3) ∈ C := h0C rfl
  have h1 : (1 : Fin 3) ∈ C := isClosed_iff_adherence_subset.mp hC
    (by rw [adherence_triCycleLimit]; exact Or.inr (Or.inl ⟨h0, rfl⟩))
  have h2 : (2 : Fin 3) ∈ C := isClosed_iff_adherence_subset.mp hC
    (by rw [adherence_triCycleLimit]; exact Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))
  fin_cases x <;> assumption

/-- The triangular 3-cycle pretopology `triCycleLimit` is not `T₁` (witnessing that `T₁` is
necessary in Corollary `cor:adhofconnectedisclosed`). -/
theorem not_isT1_triCycleLimit : ¬ IsT1 triCycleLimit := by
  intro hT1
  have hclosed : FilterConvergence.IsClosed triCycleLimit ({0} : Set (Fin 3)) := hT1 0
  have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) :=
    isClosed_iff_adherence_subset.mp hclosed
      (by rw [adherence_singleton_zero_triCycleLimit]; simp)
  simp at hmem

end SandwichPropertyAndExamples

end

end Papers.arxiv_2506_10939
