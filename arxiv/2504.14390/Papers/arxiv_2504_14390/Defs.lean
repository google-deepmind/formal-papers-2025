module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Clique.OfAdj
public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2504_14390.Sigma2ThreeSAT

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Hall.Basic

/-!
# Defensive Domination: Graph Predicates, Hall Characterizations, and Decision Problems

Foundational definitions, Hall characterizations (Observation 1), the `k = 1` equivalence with
classical graph domination, the star-graph `K_{1, t}` separation between set and multiset defenses,
and all encoded decision problems on canonical `Cslib.Complexity` carriers under standard Lean
axioms for *A Note on the Complexity of Defensive Domination* (`arXiv:2504.14390`).

## Main definitions

* `IsAttack`, `IsSetDefense`, `SetCounters`, `IsDefensiveDominatingSet`: set defensive domination
  predicates on `SimpleGraph V`.
* `IsMultisetDefense`, `MultisetCounters`, `IsDefensiveDominatingMultiset`: multiset defensive
  domination predicates on `SimpleGraph V`.
* `setCount`, `multisetCount`: defender counts `count_D(X)` for set and multiset defenses.
* `starGraph`: the star graph `K_{1, t}` on `Option (Fin t)`.
* `dominatingSetAtMost`, `DefensiveDomInstance`, `encDefensiveDom`, `defensiveDominatingSet`,
  `kDefensiveDominatingSet`, `ADefensiveDomMultisetInstance`, `encADefensiveDomMultiset`,
  `aDefensiveDominatingMultiset`, `defensiveDominatingMultiset`, `existential2LevelSAT`,
  `existential2Level3CNF`, `DefenseCheckInstance`, `encDefenseCheck`, `goodDefense`, `badDefense`,
  `HallSetInstance`, `encHallSet`, `hallSet`, `CliqueNodeDeletionInstance`,
  `encCliqueNodeDeletion`, `cliqueNodeDeletion`: the encoded decision problems of Section 1 and
  Appendix A.

## Main results

* `isDefensiveDominatingSet_iff_hall`, `isDefensiveDominatingMultiset_iff_hall`: Observation 1
  (`defensive_domination.tex:219–224`), characterizing `k`-defensive
  domination via Hall's condition `|A| ≤ count_D(N_G[A])` for all `k`-attacks `A`.
* `isDefensiveDominatingSet_one_iff_isDominatingSet`, `kDefensiveDominatingSet_one_eq`:
  `1-DefensiveDominatingSet` coincides with `DominatingSet` (`defensive_domination.tex:175`).
* `le_card_of_isDefensiveDominatingSet_two_starGraph`,
  `exists_isDefensiveDominatingMultiset_two_starGraph`: on `K_{1, t}`, every `2`-defensive
  dominating set has size at least `t`, while `2` multiset defenders suffice
  (`defensive_domination.tex:190`).
* `existential2LevelSAT_sigmaPComplete`, `existential2Level3CNF_sigmaPComplete`: Stockmeyer–Wrathall
  `Σ₂ᵖ`-completeness of `Existential-2-Level-SAT` and `Existential-2-Level-3-CNF`
  (`defensive_domination.tex:205–209, 589–593`).
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### 1. Set and multiset defensive domination on `SimpleGraph V` -/

section GraphPredicates

variable {V : Type*}

/-- Closed neighborhood `N_G[v] = {v} ∪ N_G(v)` of a vertex `v` (`defensive_domination.tex:146`). -/
@[expose, nolint defsWithUnderscore] def closedNbrSet (G : _root_.SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

@[simp] theorem mem_closedNbrSet {G : _root_.SimpleGraph V} {u v : V} :
    v ∈ closedNbrSet G u ↔ v = u ∨ G.Adj u v := Iff.rfl

theorem self_mem_closedNbrSet (G : _root_.SimpleGraph V) (v : V) : v ∈ closedNbrSet G v :=
  Or.inl rfl

/-- Closed neighborhood finset `N_G[A] = ⋃ v ∈ A, N_G[v]` of a vertex finset `A`
(`defensive_domination.tex:147`). -/
noncomputable def closedNbrFinset [Fintype V] (G : _root_.SimpleGraph V) (A : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter fun w => ∃ a ∈ A, w ∈ closedNbrSet G a

@[simp] theorem mem_closedNbrFinset [Fintype V] {G : _root_.SimpleGraph V} {A : Finset V} {w : V} :
    w ∈ closedNbrFinset G A ↔ ∃ a ∈ A, w = a ∨ G.Adj a w := by
  classical simp only [closedNbrFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_closedNbrSet]

@[simp] theorem closedNbrFinset_empty [Fintype V] (G : _root_.SimpleGraph V) :
    closedNbrFinset G ∅ = ∅ := by
  ext w; simp only [mem_closedNbrFinset, Finset.notMem_empty, false_and, exists_false]

theorem subset_closedNbrFinset [Fintype V] (G : _root_.SimpleGraph V) (A : Finset V) :
    A ⊆ closedNbrFinset G A := fun a ha => mem_closedNbrFinset.mpr ⟨a, ha, Or.inl rfl⟩

theorem closedNbrFinset_mono [Fintype V] (G : _root_.SimpleGraph V) {A₁ A₂ : Finset V}
    (h : A₁ ⊆ A₂) : closedNbrFinset G A₁ ⊆ closedNbrFinset G A₂ := fun _ hw => by
  obtain ⟨a, ha, hadj⟩ := mem_closedNbrFinset.mp hw
  exact mem_closedNbrFinset.mpr ⟨a, h ha, hadj⟩

theorem closedNbrFinset_union [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    (A₁ A₂ : Finset V) :
    closedNbrFinset G (A₁ ∪ A₂) = closedNbrFinset G A₁ ∪ closedNbrFinset G A₂ := by
  ext w
  simp only [mem_closedNbrFinset, Finset.mem_union]
  exact ⟨fun ⟨a, ha, hw⟩ => ha.elim (fun h => .inl ⟨a, h, hw⟩) (fun h => .inr ⟨a, h, hw⟩),
    fun h => h.elim (fun ⟨a, ha, hw⟩ => ⟨a, .inl ha, hw⟩) (fun ⟨a, ha, hw⟩ => ⟨a, .inr ha, hw⟩)⟩

/-- A **`k`-attack** on `V` is a finite subset `A` of at most `k` vertices
(`defensive_domination.tex:165`). -/
@[nolint defsWithUnderscore] def IsAttack (k : ℕ) (A : Finset V) : Prop := A.card ≤ k

@[simp] theorem isAttack_iff {k : ℕ} {A : Finset V} : IsAttack k A ↔ A.card ≤ k := Iff.rfl

/-- An **`ℓ`-defense** (set setting) on `V` is a finite subset `D` of at most `ℓ` vertices
(`defensive_domination.tex:166`). -/
@[nolint defsWithUnderscore] def IsSetDefense (ℓ : ℕ) (D : Finset V) : Prop := D.card ≤ ℓ

@[simp] theorem isSetDefense_iff {ℓ : ℕ} {D : Finset V} : IsSetDefense ℓ D ↔ D.card ≤ ℓ := Iff.rfl

/-- A set defense `D` **counters** an attack `A` in `G` if there exists an injection `f : A → D`
matching each `a ∈ A` to a distinct defender `f a ∈ N_G[a]` (`defensive_domination.tex:167`). -/
@[expose] def SetCounters (G : _root_.SimpleGraph V) (D A : Finset V) : Prop :=
  ∃ f : A → D, Function.Injective f ∧ ∀ a : A, (f a : V) ∈ closedNbrSet G (a : V)

theorem setCounters_iff {G : _root_.SimpleGraph V} {D A : Finset V} :
    SetCounters G D A ↔
      ∃ f : A → D, Function.Injective f ∧ ∀ a : A, (f a : V) ∈ closedNbrSet G (a : V) :=
  Iff.rfl

@[simp] theorem setCounters_empty (G : _root_.SimpleGraph V) (D : Finset V) : SetCounters G D ∅ :=
  ⟨fun a => (Finset.notMem_empty a.1 a.2).elim,
   fun a => (Finset.notMem_empty a.1 a.2).elim,
   fun a => (Finset.notMem_empty a.1 a.2).elim⟩

/-- Any attack countered by a set defense `D` has cardinality at most `D.card`. -/
theorem SetCounters.card_le {G : _root_.SimpleGraph V} {D A : Finset V}
    (h : SetCounters G D A) : A.card ≤ D.card := by
  obtain ⟨f, hf, _⟩ := h
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Every set defense `D` counters any subset `A ⊆ D` by matching each vertex to itself. -/
theorem SetCounters.of_subset (G : _root_.SimpleGraph V) {D A : Finset V} (hAD : A ⊆ D) :
    SetCounters G D A :=
  ⟨fun a => ⟨a.1, hAD a.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h),
   fun a => self_mem_closedNbrSet G a.1⟩

/-- Enlarging a set defense preserves all countered attacks. -/
theorem SetCounters.mono_defense {G : _root_.SimpleGraph V} {D₁ D₂ A : Finset V}
    (hD : D₁ ⊆ D₂) (h : SetCounters G D₁ A) : SetCounters G D₂ A := by
  obtain ⟨f, hf, hnbr⟩ := h
  exact ⟨fun a => ⟨(f a).1, hD (f a).2⟩, fun _ _ heq => hf (Subtype.ext (Subtype.mk.inj heq)),
    hnbr⟩

/-- Restricting an attack to a subset preserves being countered. -/
theorem SetCounters.anti_attack {G : _root_.SimpleGraph V} {D A' A : Finset V}
    (hA : A' ⊆ A) (h : SetCounters G D A) : SetCounters G D A' := by
  obtain ⟨f, hf, hnbr⟩ := h
  exact ⟨fun a => f ⟨a.1, hA a.2⟩, fun _ _ heq => Subtype.ext (Subtype.mk.inj (hf heq)),
    fun a => hnbr ⟨a.1, hA a.2⟩⟩

/-- A subset `D` is a **`k`-defensive dominating set** of `G` if `D` counters every `k`-attack in
`G` (`defensive_domination.tex:168`). -/
@[expose] def IsDefensiveDominatingSet (G : _root_.SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ A : Finset V, A.card ≤ k → SetCounters G D A

theorem isDefensiveDominatingSet_iff {G : _root_.SimpleGraph V} {k : ℕ} {D : Finset V} :
    IsDefensiveDominatingSet G k D ↔ ∀ A : Finset V, A.card ≤ k → SetCounters G D A :=
  Iff.rfl

@[simp] theorem isDefensiveDominatingSet_zero (G : _root_.SimpleGraph V) (D : Finset V) :
    IsDefensiveDominatingSet G 0 D := fun A hA => by
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)]
  exact setCounters_empty G D

/-- Supersets of a `k`-defensive dominating set are `k`-defensive dominating. -/
theorem IsDefensiveDominatingSet.mono_defense {G : _root_.SimpleGraph V} {k : ℕ} {D₁ D₂ : Finset V}
    (hD : D₁ ⊆ D₂) (h : IsDefensiveDominatingSet G k D₁) : IsDefensiveDominatingSet G k D₂ :=
  fun A hA => (h A hA).mono_defense hD

/-- Decreasing the attack bound preserves `k`-defensive domination. -/
theorem IsDefensiveDominatingSet.anti_attackSize {G : _root_.SimpleGraph V} {k₁ k₂ : ℕ}
    {D : Finset V} (hk : k₁ ≤ k₂) (h : IsDefensiveDominatingSet G k₂ D) :
    IsDefensiveDominatingSet G k₁ D :=
  fun A hA => h A (hA.trans hk)

/-- The full vertex set counters every `k`-attack on a finite graph. -/
theorem isDefensiveDominatingSet_univ [Fintype V] (G : _root_.SimpleGraph V) (k : ℕ) :
    IsDefensiveDominatingSet G k Finset.univ :=
  fun A _ => SetCounters.of_subset G (Finset.subset_univ A)

/-- A **multiset `ℓ`-defense** on `V` is a multiset `D` of at most `ℓ` defenders
(`defensive_domination.tex:178, 188`). -/
@[nolint defsWithUnderscore] def IsMultisetDefense (ℓ : ℕ) (D : Multiset V) : Prop := D.card ≤ ℓ

@[simp]
theorem isMultisetDefense_iff {ℓ : ℕ} {D : Multiset V} : IsMultisetDefense ℓ D ↔ D.card ≤ ℓ :=
  Iff.rfl

/-- A multiset defense `D` **counters** an attack `A` in `G` if each `a ∈ A` can be assigned a
defender vertex `g a ∈ N_G[a]` without exceeding the multiplicity of any vertex in `D`
(`defensive_domination.tex:179`). -/
@[expose] def MultisetCounters (G : _root_.SimpleGraph V) (D : Multiset V) (A : Finset V) : Prop :=
  ∃ g : A → V, (∀ a : A, g a ∈ closedNbrSet G (a : V)) ∧ A.attach.val.map g ≤ D

theorem multisetCounters_iff {G : _root_.SimpleGraph V} {D : Multiset V} {A : Finset V} :
    MultisetCounters G D A ↔
      ∃ g : A → V, (∀ a : A, g a ∈ closedNbrSet G (a : V)) ∧ A.attach.val.map g ≤ D :=
  Iff.rfl

@[simp] theorem multisetCounters_empty (G : _root_.SimpleGraph V) (D : Multiset V) :
    MultisetCounters G D ∅ :=
  ⟨fun a => (Finset.notMem_empty a.1 a.2).elim,
   fun a => (Finset.notMem_empty a.1 a.2).elim, by simp⟩

/-- Any attack countered by a multiset defense `D` has size at most `D.card`. -/
theorem MultisetCounters.card_le {G : _root_.SimpleGraph V} {D : Multiset V} {A : Finset V}
    (h : MultisetCounters G D A) : A.card ≤ D.card := by
  obtain ⟨_, _, hle⟩ := h
  have hc := Multiset.card_le_card hle
  rwa [Multiset.card_map, ← Finset.card_def, Finset.card_attach] at hc

/-- The multiplicity of `v` in `A.attach.val.map g` equals the fiber cardinality
`Fintype.card {a : A // g a = v}`. -/
theorem count_map_attach_eq_card_subtype [DecidableEq V] (A : Finset V) (g : A → V)
    (v : V) : (A.attach.val.map g).count v = Fintype.card {a : A // g a = v} := by
  rw [Fintype.card_subtype]
  change (A.attach.val.map g).count v = (A.attach.filter fun a => g a = v).card
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

/-- Distinct-defender-copy characterization of `MultisetCounters`: `D` counters `A` iff `A` injects
into the sigma type `Σ v : V, Fin (D.count v)` of individual defenders with `(f a).1 ∈ N_G[a]`. -/
theorem multisetCounters_iff_exists_sigma_injective [DecidableEq V]
    (G : _root_.SimpleGraph V) (D : Multiset V) (A : Finset V) :
    MultisetCounters G D A ↔ ∃ f : A → Σ v : V, Fin (D.count v),
      Function.Injective f ∧ ∀ a : A, (f a).1 ∈ closedNbrSet G (a : V) := by
  constructor
  · rintro ⟨g, hg, hle⟩
    have hcnt : ∀ v : V, Fintype.card {a : A // g a = v} ≤ D.count v := fun v => by
      rw [← count_map_attach_eq_card_subtype]
      exact Multiset.count_le_of_le v hle
    let emb : ∀ v : V, {a : A // g a = v} ↪ Fin (D.count v) := fun v =>
      (Fintype.equivFin {a : A // g a = v}).toEmbedding.trans (Fin.castLEEmb (hcnt v))
    let mkCopy : (Σ v : V, {a : A // g a = v}) → Σ v : V, Fin (D.count v) :=
      fun p => ⟨p.1, emb p.1 p.2⟩
    have hmk_inj : Function.Injective mkCopy := fun ⟨v₁, _⟩ ⟨_, _⟩ heq => by
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
      exact Sigma.ext rfl (heq_of_eq ((emb v₁).injective (eq_of_heq h2)))
    exact ⟨fun a => mkCopy ⟨g a, ⟨a, rfl⟩⟩,
      fun _ _ heq => congrArg (fun p : Σ v : V, {a : A // g a = v} => p.2.1) (hmk_inj heq), hg⟩
  · rintro ⟨f, hf, hnbr⟩
    refine ⟨fun a => (f a).1, hnbr, Multiset.le_iff_count.mpr fun v => ?_⟩
    rw [count_map_attach_eq_card_subtype]
    let φ : {a : A // (f a).1 = v} → Fin (D.count v) :=
      fun x => ⟨(f x.1).2.1, lt_of_lt_of_eq (f x.1).2.2 (congrArg D.count x.2)⟩
    have hsig : ∀ {p q : Σ w : V, Fin (D.count w)}, p.1 = q.1 → p.2.1 = q.2.1 → p = q := by
      rintro ⟨v₁, _⟩ ⟨_, _⟩ rfl h2; exact congrArg (Sigma.mk v₁) (Fin.ext h2)
    have hφ_inj : Function.Injective φ := fun ⟨_, h₁⟩ ⟨_, h₂⟩ heq =>
      Subtype.ext (hf (hsig (h₁.trans h₂.symm) (congrArg Fin.val heq)))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj

/-- Enlarging a multiset defense preserves all countered attacks. -/
theorem MultisetCounters.mono_defense {G : _root_.SimpleGraph V} {D₁ D₂ : Multiset V}
    {A : Finset V} (hD : D₁ ≤ D₂) (h : MultisetCounters G D₁ A) : MultisetCounters G D₂ A := by
  obtain ⟨g, hg, hle⟩ := h
  exact ⟨g, hg, hle.trans hD⟩

/-- Restricting an attack preserves being countered by a multiset defense. -/
theorem MultisetCounters.anti_attack {G : _root_.SimpleGraph V} {D : Multiset V} {A' A : Finset V}
    (hA : A' ⊆ A) (h : MultisetCounters G D A) : MultisetCounters G D A' := by
  classical
  obtain ⟨g, hg, hle⟩ := h
  let ι : A' → A := fun a => ⟨a.1, hA a.2⟩
  have hnd : (A'.attach.val.map ι).Nodup :=
    A'.attach.nodup.map fun _ _ heq => Subtype.ext (Subtype.mk.inj heq)
  have hsub : A'.attach.val.map ι ≤ A.attach.val := Multiset.le_iff_count.mpr fun x =>
    if hx : x ∈ A'.attach.val.map ι then
      (Multiset.nodup_iff_count_le_one.mp hnd x).trans
        (Multiset.one_le_count_iff_mem.mpr (A.mem_attach x))
    else by rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
  exact ⟨g ∘ ι, fun a => hg (ι a), by
    rw [← Multiset.map_map]; exact (Multiset.map_le_map hsub).trans hle⟩

/-- A multiset `D` is a **`k`-defensive dominating multiset** of `G` if `D` counters every
`k`-attack in `G` (`defensive_domination.tex:188`). -/
@[expose] def IsDefensiveDominatingMultiset (G : _root_.SimpleGraph V) (k : ℕ) (D : Multiset V) :
    Prop :=
  ∀ A : Finset V, A.card ≤ k → MultisetCounters G D A

theorem isDefensiveDominatingMultiset_iff {G : _root_.SimpleGraph V} {k : ℕ} {D : Multiset V} :
    IsDefensiveDominatingMultiset G k D ↔
      ∀ A : Finset V, A.card ≤ k → MultisetCounters G D A :=
  Iff.rfl

@[simp] theorem isDefensiveDominatingMultiset_zero (G : _root_.SimpleGraph V) (D : Multiset V) :
    IsDefensiveDominatingMultiset G 0 D := fun A hA => by
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)]
  exact multisetCounters_empty G D

/-- Enlarging a multiset defense preserves `k`-defensive domination. -/
theorem IsDefensiveDominatingMultiset.mono_defense {G : _root_.SimpleGraph V} {k : ℕ}
    {D₁ D₂ : Multiset V} (hD : D₁ ≤ D₂) (h : IsDefensiveDominatingMultiset G k D₁) :
    IsDefensiveDominatingMultiset G k D₂ :=
  fun A hA => (h A hA).mono_defense hD

/-- Decreasing the attack size preserves multiset `k`-defensive domination. -/
theorem IsDefensiveDominatingMultiset.anti_attackSize {G : _root_.SimpleGraph V} {k₁ k₂ : ℕ}
    {D : Multiset V} (hk : k₁ ≤ k₂) (h : IsDefensiveDominatingMultiset G k₂ D) :
    IsDefensiveDominatingMultiset G k₁ D :=
  fun A hA => h A (hA.trans hk)

/-- Defender count `count_D(X) = |D ∩ X|` for a set defense `D` (`defensive_domination.tex:217`). -/
@[nolint defsWithUnderscore] noncomputable def setCount (D X : Finset V) : ℕ := by
  classical exact (D ∩ X).card

theorem setCount_eq_card_inter [DecidableEq V] (D X : Finset V) :
    setCount D X = (D ∩ X).card := by
  unfold setCount; congr!

@[simp] theorem setCount_empty_left (X : Finset V) : setCount ∅ X = 0 := by
  classical simp only [setCount_eq_card_inter, Finset.empty_inter, Finset.card_empty]

@[simp] theorem setCount_empty_right (D : Finset V) : setCount D ∅ = 0 := by
  classical simp only [setCount_eq_card_inter, Finset.inter_empty, Finset.card_empty]

theorem setCount_le_card_left (D X : Finset V) : setCount D X ≤ D.card := by
  classical rw [setCount_eq_card_inter]; exact Finset.card_le_card Finset.inter_subset_left

theorem setCount_le_card_right (D X : Finset V) : setCount D X ≤ X.card := by
  classical rw [setCount_eq_card_inter]; exact Finset.card_le_card Finset.inter_subset_right

theorem setCount_mono_left {D₁ D₂ : Finset V} (hD : D₁ ⊆ D₂) (X : Finset V) :
    setCount D₁ X ≤ setCount D₂ X := by
  classical
  rw [setCount_eq_card_inter, setCount_eq_card_inter]
  exact Finset.card_le_card (Finset.inter_subset_inter_right hD)

theorem setCount_mono_right (D : Finset V) {X₁ X₂ : Finset V} (hX : X₁ ⊆ X₂) :
    setCount D X₁ ≤ setCount D X₂ := by
  classical
  rw [setCount_eq_card_inter, setCount_eq_card_inter]
  exact Finset.card_le_card (Finset.inter_subset_inter_left hX)

theorem setCount_union_disjoint [DecidableEq V] (D : Finset V) {X₁ X₂ : Finset V}
    (hd : Disjoint X₁ X₂) : setCount D (X₁ ∪ X₂) = setCount D X₁ + setCount D X₂ := by
  rw [setCount_eq_card_inter, setCount_eq_card_inter, setCount_eq_card_inter,
    Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint
    (hd.mono Finset.inter_subset_right Finset.inter_subset_right)

/-- Defender count `count_D(X) = ∑ x ∈ X, D.count x` (counting multiplicities) for a multiset
defense `D` (`defensive_domination.tex:217`). -/
noncomputable def multisetCount (D : Multiset V) (X : Finset V) : ℕ := by
  classical exact ∑ x ∈ X, D.count x

theorem multisetCount_eq_sum [DecidableEq V] (D : Multiset V) (X : Finset V) :
    multisetCount D X = ∑ x ∈ X, D.count x := by
  unfold multisetCount
  refine Finset.sum_congr rfl fun _ _ => ?_
  congr!

@[simp] theorem multisetCount_zero (X : Finset V) : multisetCount 0 X = 0 := by
  classical simp only [multisetCount_eq_sum, Multiset.count_zero, Finset.sum_const_zero]

@[simp] theorem multisetCount_empty (D : Multiset V) : multisetCount D ∅ = 0 := by
  classical simp only [multisetCount_eq_sum, Finset.sum_empty]

@[simp] theorem multisetCount_singleton [DecidableEq V] (D : Multiset V) (v : V) :
    multisetCount D {v} = D.count v := by
  simp only [multisetCount_eq_sum, Finset.sum_singleton]

@[simp] theorem multisetCount_add (D₁ D₂ : Multiset V) (X : Finset V) :
    multisetCount (D₁ + D₂) X = multisetCount D₁ X + multisetCount D₂ X := by
  classical simp only [multisetCount_eq_sum, Multiset.count_add, Finset.sum_add_distrib]

/-- For a duplicate-free set defense `D`, `multisetCount D.val X` agrees with `setCount D X`. -/
@[simp] theorem multisetCount_coe (D X : Finset V) : multisetCount D.val X = setCount D X := by
  classical
  rw [multisetCount_eq_sum, setCount_eq_card_inter, Finset.inter_comm,
    ← Finset.filter_mem_eq_inter, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ D <;> simp [hx, Multiset.count_eq_one_of_mem D.nodup]

private theorem multisetCount_eq_card_filter [DecidableEq V] (D : Multiset V) (X : Finset V) :
    multisetCount D X = (D.filter (· ∈ X)).card := by
  induction D using Multiset.induction_on with
  | empty => simp only [multisetCount_zero, Multiset.filter_zero, Multiset.card_zero]
  | cons a s ih =>
    rw [multisetCount_eq_sum] at ih ⊢
    have hsum : ∑ x ∈ X, (a ::ₘ s).count x =
        (∑ x ∈ X, s.count x) + ∑ x ∈ X, (if a = x then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Multiset.count_cons x a s ▸ by simp [eq_comm]
    rw [hsum, ih, Multiset.filter_cons]
    by_cases ha : a ∈ X <;> simp [ha]

theorem multisetCount_le_card (D : Multiset V) (X : Finset V) : multisetCount D X ≤ D.card := by
  classical
  rw [multisetCount_eq_card_filter]
  exact Multiset.card_le_card (Multiset.filter_le _ D)

@[simp] theorem multisetCount_univ [Fintype V] (D : Multiset V) :
    multisetCount D Finset.univ = D.card := by
  classical
  rw [multisetCount_eq_card_filter, Multiset.filter_eq_self.mpr fun _ _ => Finset.mem_univ _]

theorem multisetCount_mono_left {D₁ D₂ : Multiset V} (hD : D₁ ≤ D₂) (X : Finset V) :
    multisetCount D₁ X ≤ multisetCount D₂ X := by
  classical
  rw [multisetCount_eq_sum, multisetCount_eq_sum]
  exact Finset.sum_le_sum fun x _ => Multiset.count_le_of_le x hD

theorem multisetCount_mono_right (D : Multiset V) {X₁ X₂ : Finset V} (hX : X₁ ⊆ X₂) :
    multisetCount D X₁ ≤ multisetCount D X₂ := by
  classical
  rw [multisetCount_eq_sum, multisetCount_eq_sum]
  exact Finset.sum_le_sum_of_subset hX

theorem multisetCount_union_disjoint [DecidableEq V] (D : Multiset V) {X₁ X₂ : Finset V}
    (hd : Disjoint X₁ X₂) :
    multisetCount D (X₁ ∪ X₂) = multisetCount D X₁ + multisetCount D X₂ := by
  rw [multisetCount_eq_sum, multisetCount_eq_sum, multisetCount_eq_sum, Finset.sum_union hd]

/-- Viewing a set defense `D` as a multiplicity-`1` multiset preserves countering every attack. -/
@[simp] theorem multisetCounters_coe_iff (G : _root_.SimpleGraph V) (D A : Finset V) :
    MultisetCounters G D.val A ↔ SetCounters G D A := by
  classical
  constructor
  · rintro ⟨g, hg, hle⟩
    have hmem : ∀ a : A, g a ∈ D := fun a =>
      Multiset.mem_of_le hle (Multiset.mem_map.mpr ⟨a, A.mem_attach a, rfl⟩)
    refine ⟨fun a => ⟨g a, hmem a⟩, fun a₁ a₂ heq => ?_, hg⟩
    have hgeq : g a₁ = g a₂ := Subtype.mk.inj heq
    by_contra hne
    obtain ⟨s₁, hs₁⟩ := Multiset.exists_cons_of_mem (A.mem_attach a₁)
    have hm : a₂ ∈ a₁ ::ₘ s₁ := hs₁ ▸ (A.mem_attach a₂ : a₂ ∈ A.attach.val)
    obtain ⟨s₂, rfl⟩ :=
      Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hm).resolve_left (Ne.symm hne))
    have hcnt2 : 2 ≤ (A.attach.val.map g).count (g a₁) := by
      rw [hs₁, Multiset.map_cons, Multiset.map_cons, hgeq]; simp
    have hcnt1 : D.val.count (g a₁) ≤ 1 := Multiset.nodup_iff_count_le_one.mp D.nodup (g a₁)
    have hle_cnt := Multiset.count_le_of_le (g a₁) hle
    omega
  · rintro ⟨f, hf, hnbr⟩
    let g : A → V := fun a => (f a).1
    have hnd : (A.attach.val.map g).Nodup := A.attach.nodup.map fun _ _ h => hf (Subtype.ext h)
    refine ⟨g, hnbr, Multiset.le_iff_count.mpr fun v => ?_⟩
    by_cases hv : v ∈ A.attach.val.map g
    · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hv
      exact (Multiset.nodup_iff_count_le_one.mp hnd (g a)).trans
        (Multiset.one_le_count_iff_mem.mpr (f a).2)
    · rw [Multiset.count_eq_zero_of_notMem hv]; exact Nat.zero_le _

/-- Viewing a set defense `D` as a multiset preserves `k`-defensive domination. -/
@[simp]
theorem isDefensiveDominatingMultiset_coe_iff (G : _root_.SimpleGraph V) (k : ℕ) (D : Finset V) :
    IsDefensiveDominatingMultiset G k D.val ↔ IsDefensiveDominatingSet G k D :=
  forall₂_congr fun A _ => multisetCounters_coe_iff G D A

/-- On a nonempty graph, admitting a `k`-defensive dominating multiset of size at most `ℓ` is
equivalent to admitting one of exact size `ℓ`. -/
theorem exists_card_le_isDefensiveDominatingMultiset_iff_exists_card_eq [Nonempty V]
    (G : _root_.SimpleGraph V) (k ℓ : ℕ) :
    (∃ D : Multiset V, D.card ≤ ℓ ∧ IsDefensiveDominatingMultiset G k D) ↔
      ∃ D : Multiset V, D.card = ℓ ∧ IsDefensiveDominatingMultiset G k D := by
  refine ⟨fun ⟨D, hle, hD⟩ => ?_, fun ⟨D, heq, hD⟩ => ⟨D, heq.le, hD⟩⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨D + Multiset.replicate (ℓ - D.card) v₀, ?_,
    hD.mono_defense (Multiset.le_add_right _ _)⟩
  rw [Multiset.card_add, Multiset.card_replicate]
  omega

/-- Graph isomorphisms preserve `SetCounters`. -/
theorem SetCounters.map_iso {W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) {D A : Finset V} (h : SetCounters G D A) :
    SetCounters H (D.map e.toEquiv.toEmbedding) (A.map e.toEquiv.toEmbedding) := by
  obtain ⟨f, hf, hnbr⟩ := h
  refine ⟨fun b => ⟨e (f ⟨e.symm b.1, by
      obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp b.2
      rw [← heq]; simpa using ha⟩).1,
    Finset.mem_map.mpr ⟨_, (f _).2, rfl⟩⟩, fun b₁ b₂ heq => ?_, fun b => ?_⟩
  · have h1 := e.injective (Subtype.mk.inj heq)
    have h2 := Subtype.mk.inj (hf (Subtype.ext h1))
    exact Subtype.ext (e.symm.injective h2)
  · obtain ⟨a, ha, hba⟩ := Finset.mem_map.mp b.2
    have hval : e.symm b.1 = a := by rw [← hba]; exact e.symm_apply_apply a
    have hn := hnbr ⟨e.symm b.1, hval ▸ ha⟩
    rw [mem_closedNbrSet] at hn ⊢
    rcases hn with heq | hadj
    · left; change e (f _).1 = b.1; rw [heq]; exact e.apply_symm_apply b.1
    · right
      have := e.map_adj_iff.mpr hadj
      rwa [e.apply_symm_apply b.1] at this

/-- Graph isomorphisms preserve `MultisetCounters`. -/
theorem MultisetCounters.map_iso {W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) {D : Multiset V} {A : Finset V} (h : MultisetCounters G D A) :
    MultisetCounters H (D.map e) (A.map e.toEquiv.toEmbedding) := by
  classical
  obtain ⟨g, hg, hle⟩ := h
  let back : {w // w ∈ A.map e.toEquiv.toEmbedding} → A := fun b =>
    ⟨e.symm b.1, by obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp b.2; rw [← heq]; simpa using ha⟩
  refine ⟨fun b => e (g (back b)), fun b => ?_, ?_⟩
  · have hn := hg (back b)
    rw [mem_closedNbrSet] at hn ⊢
    rcases hn with heq | hadj
    · left; change e (g (back b)) = b.1; rw [heq]; exact e.apply_symm_apply b.1
    · right
      have := e.map_adj_iff.mpr hadj
      rwa [e.apply_symm_apply b.1] at this
  · have hmap_attach : (A.map e.toEquiv.toEmbedding).attach.val.map back = A.attach.val := by
      refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun a => ?_) ?_
      · have hnd : ((A.map e.toEquiv.toEmbedding).attach.val.map back).Nodup :=
          (A.map e.toEquiv.toEmbedding).attach.nodup.map fun b₁ b₂ heq =>
            Subtype.ext (e.symm.injective (Subtype.mk.inj heq))
        by_cases hm : a ∈ (A.map e.toEquiv.toEmbedding).attach.val.map back
        · exact (Multiset.nodup_iff_count_le_one.mp hnd a).trans
            (Multiset.one_le_count_iff_mem.mpr (A.mem_attach a))
        · rw [Multiset.count_eq_zero_of_notMem hm]; exact Nat.zero_le _
      · simp only [Multiset.card_map, ← Finset.card_def, Finset.card_attach, Finset.card_map,
          le_rfl]
    have hcomp : ((A.map e.toEquiv.toEmbedding).attach.val.map fun b => e (g (back b))) =
        (A.attach.val.map g).map e := by
      rw [← hmap_attach, Multiset.map_map, Multiset.map_map]; rfl
    rw [hcomp]
    exact Multiset.map_le_map hle

/-- Graph isomorphisms preserve `IsDefensiveDominatingMultiset`. -/
theorem IsDefensiveDominatingMultiset.map_iso {W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) {k : ℕ} {D : Multiset V}
    (h : IsDefensiveDominatingMultiset G k D) :
    IsDefensiveDominatingMultiset H k (D.map e) := fun B hB => by
  let A := B.map e.symm.toEquiv.toEmbedding
  have hcard : A.card ≤ k := (Finset.card_map _).trans_le hB
  have hcnt := (h A hcard).map_iso e
  have hAB : A.map e.toEquiv.toEmbedding = B := by
    ext w
    simp only [A, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨u, hu, he1⟩, he2⟩ => by rw [← he2, ← he1]; simpa using hu,
      fun hw => ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
  rwa [hAB] at hcnt

end GraphPredicates

/-! ### 2. Hall characterizations (Observation 1), `k = 1` domination, and `K_{1, t}` separation -/

section HallAndObservations

/-- Hall's marriage characterization of `MultisetCounters` on a single attack `A`. -/
theorem multisetCounters_iff_forall_subset {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (D : Multiset V) (A : Finset V) :
    MultisetCounters G D A ↔
      ∀ A' ⊆ A, A'.card ≤ multisetCount D (closedNbrFinset G A') := by
  classical
  let E : A → Finset (Σ v : V, Fin (D.count v)) :=
    fun a => (closedNbrFinset G {a.1}).sigma fun _ => Finset.univ
  have hsigma : MultisetCounters G D A ↔
      ∃ f : A → Σ v : V, Fin (D.count v), Function.Injective f ∧ ∀ a : A, f a ∈ E a := by
    rw [multisetCounters_iff_exists_sigma_injective]
    simp only [E, Finset.mem_sigma, mem_closedNbrFinset, Finset.mem_singleton, exists_eq_left,
      mem_closedNbrSet, Finset.mem_univ, and_true]
  rw [hsigma, ← Finset.all_card_le_biUnion_card_iff_exists_injective E]
  have hbiU : ∀ T : Finset A, (T.biUnion E).card = multisetCount D
      (closedNbrFinset G (T.map ⟨Subtype.val, Subtype.val_injective⟩)) := fun T => by
    have heq : T.biUnion E =
        (closedNbrFinset G (T.map ⟨Subtype.val, Subtype.val_injective⟩)).sigma
          fun v => (Finset.univ : Finset (Fin (D.count v))) := by
      ext p
      simp only [E, Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_univ, and_true,
        mem_closedNbrFinset, Finset.mem_singleton, exists_eq_left,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, hpn⟩ => ⟨a.1, ⟨a, ha, rfl⟩, hpn⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hpn⟩ => ⟨a, ha, hpn⟩⟩
    rw [heq, Finset.card_sigma, multisetCount_eq_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.card_univ, Fintype.card_fin]
  constructor
  · intro h A' hA'
    let T : Finset A := A.attach.filter fun a => a.1 ∈ A'
    have hmap : T.map ⟨Subtype.val, Subtype.val_injective⟩ = A' := by
      ext v
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ha, heq⟩ => heq ▸ ha, fun hv => ⟨⟨v, hA' hv⟩, hv, rfl⟩⟩
    have hcard : T.card = A'.card := by rw [← hmap, Finset.card_map]
    rw [← hcard, ← hmap, ← hbiU]
    exact h T
  · intro h T
    have hle := h (T.map ⟨Subtype.val, Subtype.val_injective⟩) fun v hv => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv; exact a.2
    rwa [← hbiU, Finset.card_map] at hle

/-- Hall's marriage characterization of `SetCounters` on a single attack `A`. -/
theorem setCounters_iff_forall_subset {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (D A : Finset V) :
    SetCounters G D A ↔
      ∀ A' ⊆ A, A'.card ≤ setCount D (closedNbrFinset G A') := by
  simp only [← multisetCounters_coe_iff, multisetCounters_iff_forall_subset, multisetCount_coe]

/-- **Observation 1 (set case)** (`defensive_domination.tex:219–224`;
Ekim–Farley–Proskurowski 2020): a set defense `D` counters every `k`-attack in `G` if and only if
`|A| ≤ count_D(N_G[A])` for every `k`-attack `A`. -/
theorem isDefensiveDominatingSet_iff_hall {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (k : ℕ) (D : Finset V) :
    IsDefensiveDominatingSet G k D ↔
      ∀ A : Finset V, A.card ≤ k → A.card ≤ setCount D (closedNbrFinset G A) :=
  ⟨fun h A hA => (setCounters_iff_forall_subset G D A).mp (h A hA) A Finset.Subset.rfl,
   fun h A hA => (setCounters_iff_forall_subset G D A).mpr fun A' hA' =>
     h A' ((Finset.card_le_card hA').trans hA)⟩

/-- **Observation 1 (multiset case)** (`defensive_domination.tex:219–224`;
Ekim–Farley–Proskurowski 2020): a multiset defense `D` counters every `k`-attack in `G` if and
only if `|A| ≤ count_D(N_G[A])` for every `k`-attack `A`. -/
theorem isDefensiveDominatingMultiset_iff_hall {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (k : ℕ) (D : Multiset V) :
    IsDefensiveDominatingMultiset G k D ↔
      ∀ A : Finset V, A.card ≤ k → A.card ≤ multisetCount D (closedNbrFinset G A) :=
  ⟨fun h A hA => (multisetCounters_iff_forall_subset G D A).mp (h A hA) A Finset.Subset.rfl,
   fun h A hA => (multisetCounters_iff_forall_subset G D A).mpr fun A' hA' =>
     h A' ((Finset.card_le_card hA').trans hA)⟩

/-- A `1`-defensive dominating set is precisely a classical dominating set
(`SimpleGraph.IsDominatingSet`, `defensive_domination.tex:175`). -/
theorem isDefensiveDominatingSet_one_iff_isDominatingSet {V : Type*} (G : _root_.SimpleGraph V)
    (D : Finset V) :
    IsDefensiveDominatingSet G 1 D ↔ G.IsDominatingSet (D : Set V) := by
  rw [SimpleGraph.isDominatingSet_iff]
  constructor
  · intro h v
    obtain ⟨f, _, hnbr⟩ := h {v} (by simp)
    have hd := (f ⟨v, Finset.mem_singleton_self v⟩).2
    have hn := hnbr ⟨v, Finset.mem_singleton_self v⟩
    rw [mem_closedNbrSet] at hn
    rcases hn with heq | hadj
    · exact Or.inl (by change v ∈ D; rw [← show (f ⟨v, _⟩).1 = v from heq]; exact hd)
    · exact Or.inr ⟨_, Finset.mem_coe.mpr hd, hadj⟩
  · intro h A hA
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact setCounters_empty G D
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rcases h v with hv | ⟨d, hd, hadj⟩
      · exact ⟨fun _ => ⟨v, hv⟩, fun a₁ a₂ _ => Subsingleton.elim a₁ a₂,
          fun a => Or.inl (Finset.mem_singleton.mp a.2).symm⟩
      · exact ⟨fun _ => ⟨d, hd⟩, fun a₁ a₂ _ => Subsingleton.elim a₁ a₂,
          fun a => Or.inr ((Finset.mem_singleton.mp a.2).symm ▸ hadj)⟩

/-- The star graph `K_{1, t}` on `Option (Fin t)`, joining center `none` to every leaf `some i`. -/
@[nolint defsWithUnderscore] def starGraph (t : ℕ) : _root_.SimpleGraph (Option (Fin t)) where
  Adj u v := (u = none ∧ v.isSome = true) ∨ (u.isSome = true ∧ v = none)
  symm := ⟨fun _ _ h => h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

/-- Adjacency in `starGraph t`: center `none` is adjacent to every leaf `some i`. -/
@[simp] theorem starGraph_adj {t : ℕ} {u v : Option (Fin t)} :
    (starGraph t).Adj u v ↔ (u = none ∧ v.isSome = true) ∨ (u.isSome = true ∧ v = none) :=
  Iff.rfl

/-- Every `2`-defensive dominating set on `K_{1, t}` has at least `t` defenders
(`defensive_domination.tex:190`). -/
theorem le_card_of_isDefensiveDominatingSet_two_starGraph {t : ℕ}
    {D : Finset (Option (Fin t))} (h : IsDefensiveDominatingSet (starGraph t) 2 D) :
    t ≤ D.card := by
  by_contra hlt
  have hleaves : ((Finset.univ.filter fun i : Fin t => some i ∉ D)).card =
      t - (D.filter (·.isSome = true)).card := by
    have hpart : (Finset.univ : Finset (Fin t)).card =
        (Finset.univ.filter fun i : Fin t => some i ∈ D).card +
          (Finset.univ.filter fun i : Fin t => some i ∉ D).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hbij : (Finset.univ.filter fun i : Fin t => some i ∈ D).card =
        (D.filter (·.isSome = true)).card :=
      Finset.card_bij (fun i _ => some i)
        (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
        (fun _ _ _ _ heq => Option.some.inj heq)
        fun x hx => by
          rcases x with _ | i
          · simp at hx
          · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hx).1⟩, rfl⟩
    rw [Finset.card_univ, Fintype.card_fin, hbij] at hpart
    omega
  by_cases hc : none ∈ D
  · have hDsub : (D.filter (·.isSome = true)).card + 1 ≤ D.card := by
      have : Insert.insert none (D.filter (·.isSome = true)) ⊆ D := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact hc
        · exact (Finset.mem_filter.mp hm).1
      have hnot : none ∉ D.filter (·.isSome = true) := by simp
      simpa only [Finset.card_insert_of_notMem hnot] using Finset.card_le_card this
    have h2 : 2 ≤ (Finset.univ.filter fun i : Fin t => some i ∉ D).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hScard
    have hi : some i ∉ D := (Finset.mem_filter.mp (hSsub (Finset.mem_insert_self i {j}))).2
    have hj : some j ∉ D := (Finset.mem_filter.mp (hSsub (by simp))).2
    have hne : (some i : Option (Fin t)) ≠ some j := fun heq => hij (Option.some.inj heq)
    have hhall := (isDefensiveDominatingSet_iff_hall (starGraph t) 2 D).mp h {some i, some j}
      (by rw [Finset.card_pair hne])
    rw [Finset.card_pair hne, setCount_eq_card_inter] at hhall
    have hinter : D ∩ closedNbrFinset (starGraph t) {some i, some j} ⊆ {none} := by
      intro x hx
      obtain ⟨hxD, hxN⟩ := Finset.mem_inter.mp hx
      rcases x with _ | r
      · exact Finset.mem_singleton_self none
      · obtain ⟨a, ha, hstar⟩ := mem_closedNbrFinset.mp hxN
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases hstar with heq | hst
          · exact (hi (heq ▸ hxD)).elim
          · simp [starGraph] at hst
        · obtain rfl := Finset.mem_singleton.mp ha'
          rcases hstar with heq | hst
          · exact (hj (heq ▸ hxD)).elim
          · simp [starGraph] at hst
    have hle1 : (D ∩ closedNbrFinset (starGraph t) {some i, some j}).card ≤ 1 :=
      (Finset.card_le_card hinter).trans (by simp)
    omega
  · have hDle : (D.filter (·.isSome = true)).card ≤ D.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ.filter fun i : Fin t => some i ∉ D).card by omega)
    have hi : some i ∉ D := (Finset.mem_filter.mp hi_mem).2
    have hdom := SimpleGraph.isDominatingSet_iff.mp
      ((isDefensiveDominatingSet_one_iff_isDominatingSet (starGraph t) D).mp
        (h.anti_attackSize (by omega : 1 ≤ 2))) (some i)
    rcases hdom with hmem | ⟨s, hs, hadj⟩
    · exact hi hmem
    · rcases s with _ | r
      · exact hc hs
      · simp [starGraph] at hadj

/-- On `K_{1, t}`, placing `2` defenders at the center vertex forms a `2`-defensive dominating
multiset of size `2` (`defensive_domination.tex:190`). -/
theorem exists_isDefensiveDominatingMultiset_two_starGraph (t : ℕ) :
    ∃ D : Multiset (Option (Fin t)),
      D.card = 2 ∧ IsDefensiveDominatingMultiset (starGraph t) 2 D := by
  refine ⟨Multiset.replicate 2 none, Multiset.card_replicate 2 none, ?_⟩
  rw [isDefensiveDominatingMultiset_iff_hall]
  intro A hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact Nat.zero_le _
  · have hnone : none ∈ closedNbrFinset (starGraph t) A := by
      rw [mem_closedNbrFinset]
      refine ⟨v, hv, ?_⟩
      cases v with
      | none => exact Or.inl rfl
      | some i => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    have h2 : 2 ≤ multisetCount (Multiset.replicate 2 none)
        (closedNbrFinset (starGraph t) A) := by
      calc 2 = multisetCount (Multiset.replicate 2 none) {none} := by simp
        _ ≤ _ := multisetCount_mono_right _ (Finset.singleton_subset_iff.mpr hnone)
    exact hA.trans h2

end HallAndObservations

/-! ### 3. Encoded decision languages on `Cslib.Complexity` carriers -/

/-- **Problem 1 (`DominatingSet`)** (`defensive_domination.tex:155`): given a graph `G` and a
positive integer `ℓ`, decide whether `G` admits a dominating set of size at most `ℓ` (defined on
upstream `Cslib.Complexity.DominatingSetInstance` under `encDominatingSet`). -/
@[expose, nolint defsWithUnderscore] def dominatingSetAtMost : Set DominatingSetInstance :=
  {x | 1 ≤ x.bound ∧ ∃ D : Finset {v // v ∈ x.graph.vertices},
    D.card ≤ x.bound ∧ x.graph.induced.IsDominatingSet (D : Set {v // v ∈ x.graph.vertices})}

/-- Bridge to upstream `Cslib.Complexity.DominatingSet`: whenever `1 ≤ x.bound ≤ |V(G)|`,
`x ∈ dominatingSetAtMost ↔ x ∈ Cslib.Complexity.DominatingSet`. -/
theorem mem_dominatingSetAtMost_iff_mem_DominatingSet {x : DominatingSetInstance}
    (hpos : 1 ≤ x.bound) (hle : x.bound ≤ x.graph.vertices.toFinset.card) :
    x ∈ dominatingSetAtMost ↔ x ∈ DominatingSet := by
  rcases x with ⟨G, ℓ⟩
  rw [mem_DominatingSet_iff_exists_card_le]
  simp only [dominatingSetAtMost, Set.mem_ofPred_eq, hpos, hle, true_and]
  constructor
  · rintro ⟨D, hDcard, hdom⟩
    refine ⟨D.map (.subtype _), fun v hv => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
      fun v hv => (SimpleGraph.isDominatingSet_iff.mp hdom ⟨v, hv⟩).imp
        (Finset.mem_map_of_mem _) fun ⟨s, hs, hadj⟩ =>
          ⟨s.1, Finset.mem_map_of_mem (.subtype _) hs, hadj⟩,
      (Finset.card_map _).trans_le hDcard⟩
  · rintro ⟨S, hSV, hdom, hScard⟩
    refine ⟨S.subtype (· ∈ G.vertices), ?_, SimpleGraph.isDominatingSet_iff.mpr fun v =>
      (hdom v.1 v.2).imp (fun h => Finset.mem_coe.mpr (Finset.mem_subtype.mpr h))
        fun ⟨s, hs, hadj⟩ =>
          ⟨⟨s, hSV s hs⟩, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hs), hadj⟩⟩
    rw [← Finset.card_map (.subtype _), Finset.subtype_map, Finset.filter_eq_self.mpr hSV]
    exact hScard

/-- **Problem 3 (`k-DefensiveDominatingSet`)** (`defensive_domination.tex:173`): for external
parameter `k`, given a graph `G` and a positive integer `ℓ`, decide whether `G` admits an
`ℓ`-defense countering every `k`-attack. -/
@[expose] def kDefensiveDominatingSet (k : ℕ) : Set DominatingSetInstance :=
  {x | 1 ≤ x.bound ∧ ∃ D : Finset {v // v ∈ x.graph.vertices},
    D.card ≤ x.bound ∧ IsDefensiveDominatingSet x.graph.induced k D}

/-- `1-DefensiveDominatingSet` is identical to `DominatingSet` (`defensive_domination.tex:175`). -/
theorem kDefensiveDominatingSet_one_eq : kDefensiveDominatingSet 1 = dominatingSetAtMost := by
  ext x
  simp only [kDefensiveDominatingSet, dominatingSetAtMost, Set.mem_ofPred_eq,
    isDefensiveDominatingSet_one_iff_isDominatingSet]

/-- An instance `(graph, attackSize, defenseSize)` of `DefensiveDominatingSet` and
`DefensiveDominatingMultiset` (`defensive_domination.tex:171, 188`). -/
@[ext] structure DefensiveDomInstance where
  /-- The finite simple graph `G`. -/
  graph : Graph
  /-- Maximum attack cardinality `k`. -/
  attackSize : ℕ
  /-- Maximum defense cardinality `ℓ`. -/
  defenseSize : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `DefensiveDomInstance` as `((graph, attackSize), defenseSize)`. -/
@[expose, nolint defsWithUnderscore] def encDefensiveDom : DefensiveDomInstance ↪ List Bool where
  toFun x := encPair (encPair encGraph encNat) encNat ((x.graph, x.attackSize), x.defenseSize)
  inj' x y h := by
    have hp := (encPair (encPair encGraph encNat) encNat).injective h
    rcases x with ⟨g₁, k₁, l₁⟩; rcases y with ⟨g₂, k₂, l₂⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1.1, hp.1.2, hp.2]

@[fun_prop] theorem encDefensiveDom_graph_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DefensiveDomInstance} (hf : ComputableInPolyTime f encIn encDefensiveDom) :
    ComputableInPolyTime (fun x => (f x).graph) encIn encGraph :=
  (fst encGraph encNat).comp ((fst (encPair encGraph encNat) encNat).comp
    (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encDefensiveDom_attackSize_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DefensiveDomInstance} (hf : ComputableInPolyTime f encIn encDefensiveDom) :
    ComputableInPolyTime (fun x => (f x).attackSize) encIn encNat :=
  (snd encGraph encNat).comp ((fst (encPair encGraph encNat) encNat).comp
    (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encDefensiveDom_defenseSize_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DefensiveDomInstance} (hf : ComputableInPolyTime f encIn encDefensiveDom) :
    ComputableInPolyTime (fun x => (f x).defenseSize) encIn encNat :=
  (snd (encPair encGraph encNat) encNat).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem encDefensiveDom_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {k ℓ : γ → ℕ} (hg : ComputableInPolyTime g encIn encGraph)
    (hk : ComputableInPolyTime k encIn encNat) (hℓ : ComputableInPolyTime ℓ encIn encNat) :
    ComputableInPolyTime (fun x => DefensiveDomInstance.mk (g x) (k x) (ℓ x))
      encIn encDefensiveDom :=
  ((hg.prod hk).prod hℓ).of_enc_eq fun _ => rfl

/-- **Problem 2 (`DefensiveDominatingSet`)** (`defensive_domination.tex:171`): given a graph `G`
and positive integers `k` and `ℓ`, decide whether `G` admits an `ℓ`-defense countering every
`k`-attack in `G`. -/
@[expose, nolint defsWithUnderscore] def defensiveDominatingSet : Set DefensiveDomInstance :=
  {x | 1 ≤ x.attackSize ∧ 1 ≤ x.defenseSize ∧ ∃ D : Finset {v // v ∈ x.graph.vertices},
    D.card ≤ x.defenseSize ∧ IsDefensiveDominatingSet x.graph.induced x.attackSize D}

/-- **Problem 5 (`DefensiveDominatingMultiset`)** (`defensive_domination.tex:188`): given a graph
`G` and positive integers `k` and `ℓ`, decide whether `G` admits a multiset `ℓ`-defense countering
every `k`-attack in `G`. -/
@[expose, nolint defsWithUnderscore] def defensiveDominatingMultiset : Set DefensiveDomInstance :=
  {x | 1 ≤ x.attackSize ∧ 1 ≤ x.defenseSize ∧ ∃ D : Multiset {v // v ∈ x.graph.vertices},
    D.card ≤ x.defenseSize ∧ IsDefensiveDominatingMultiset x.graph.induced x.attackSize D}

/-- Every positive instance of `defensiveDominatingSet` is a positive instance of
`defensiveDominatingMultiset`. -/
theorem defensiveDominatingSet_subset_multiset :
    defensiveDominatingSet ⊆ defensiveDominatingMultiset := fun _ ⟨hk, hℓ, D, hcard, hD⟩ =>
  ⟨hk, hℓ, D.val, hcard, (isDefensiveDominatingMultiset_coe_iff _ _ D).mpr hD⟩

/-- An instance `(graph, attacks, lowerDefense, upperDefense, defenseSize)` of
`A-DefensiveDominatingMultiset` (`defensive_domination.tex:181`, Dereniowski–Gavenčiak–Kratochvíl
2019). -/
@[ext] structure ADefensiveDomMultisetInstance where
  /-- The input simple graph `G`. -/
  graph : Graph
  /-- Explicit family `𝒜 ⊆ 2^{V(G)}` of allowed attacks, listed as subsets of `G.vertices`. -/
  attacks : List (List ℕ)
  /-- Lower-bound multiset `D₁` of vertices of `G`, listed with multiplicity. -/
  lowerDefense : List ℕ
  /-- Upper-bound multiset `D₂` of vertices of `G`, listed with multiplicity. -/
  upperDefense : List ℕ
  /-- Positive defender budget `ℓ`. -/
  defenseSize : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `ADefensiveDomMultisetInstance`. -/
@[expose] def encADefensiveDomMultiset : ADefensiveDomMultisetInstance ↪ List Bool where
  toFun x := encPair
    (encPair (encPair encGraph (encList (encList encNat)))
      (encPair (encList encNat) (encList encNat)))
    encNat (((x.graph, x.attacks), (x.lowerDefense, x.upperDefense)), x.defenseSize)
  inj' x y h := by
    have hp := (encPair
      (encPair (encPair encGraph (encList (encList encNat)))
        (encPair (encList encNat) (encList encNat))) encNat).injective h
    rcases x with ⟨g₁, a₁, l₁, u₁, s₁⟩; rcases y with ⟨g₂, a₂, l₂, u₂, s₂⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2, hp.2]

/-- Converts a vertex list `L : List ℕ` into a multiset of declared vertices of `G` with exact
multiplicity `L.count v.1` for each `v : {v // v ∈ G.vertices}`. -/
def vertexMultisetOfList (G : Graph) : List ℕ → Multiset {v // v ∈ G.vertices}
  | [] => 0
  | a :: ls =>
    if ha : a ∈ G.vertices then ⟨a, ha⟩ ::ₘ vertexMultisetOfList G ls
    else vertexMultisetOfList G ls

@[simp] theorem vertexMultisetOfList_nil (G : Graph) : vertexMultisetOfList G [] = 0 := by
  simp [vertexMultisetOfList]

@[simp] theorem count_vertexMultisetOfList (G : Graph) (L : List ℕ) (v : {v // v ∈ G.vertices}) :
    (vertexMultisetOfList G L).count v = L.count v.1 := by
  induction L with
  | nil => rfl
  | cons a ls ih =>
    simp only [vertexMultisetOfList, List.count_cons]
    by_cases ha : a ∈ G.vertices
    · simp only [ha, ↓reduceDIte, Multiset.count_cons, ih, Subtype.ext_iff]
      by_cases hav : v.1 = a
      · simp [hav]
      · simp [hav, Ne.symm hav]
    · have hne : a ≠ v.1 := fun h => ha (h ▸ v.2)
      simp only [ha, ↓reduceDIte, ih, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- When every entry of `L` is a declared vertex of `G`, `vertexMultisetOfList G L` has exact
cardinality `L.length`. -/
theorem card_vertexMultisetOfList {G : Graph} {L : List ℕ}
    (hL : ∀ v ∈ L, v ∈ G.vertices) : (vertexMultisetOfList G L).card = L.length := by
  induction L with
  | nil => rfl
  | cons a ls ih =>
    have ha : a ∈ G.vertices := hL a List.mem_cons_self
    simp only [vertexMultisetOfList, ha, ↓reduceDIte, Multiset.card_cons, List.length_cons,
      ih fun v hv => hL v (List.mem_cons_of_mem a hv)]

/-- Input validity for `ADefensiveDomMultisetInstance`: `1 ≤ ℓ`, every attack is a subset of
`V(G)`, and `D₁, D₂` are multisets of vertices of `G`. -/
@[expose] def ADefensiveDomMultisetInstance.IsWellFormed (x : ADefensiveDomMultisetInstance) :
    Prop :=
  1 ≤ x.defenseSize ∧ (∀ A ∈ x.attacks, ∀ a ∈ A, a ∈ x.graph.vertices) ∧
    (∀ d ∈ x.lowerDefense, d ∈ x.graph.vertices) ∧
    (∀ d ∈ x.upperDefense, d ∈ x.graph.vertices)

/-- **Problem 4 (`A-DefensiveDominatingMultiset`)** (`defensive_domination.tex:181`): given a graph
`G`, a family of attacks `𝒜 ⊆ 2^{V(G)}`, multisets `D₁` and `D₂` of vertices of `G`, and a
positive integer `ℓ`, decide whether `G` admits a multiset `ℓ`-defense `D` with `D₁ ≤ D ≤ D₂`
countering every attack `A ∈ 𝒜`. -/
@[expose] def aDefensiveDominatingMultiset : Set ADefensiveDomMultisetInstance :=
  {x | x.IsWellFormed ∧ ∃ D : Multiset {v // v ∈ x.graph.vertices},
    D.card ≤ x.defenseSize ∧
      vertexMultisetOfList x.graph x.lowerDefense ≤ D ∧
      D ≤ vertexMultisetOfList x.graph x.upperDefense ∧
      ∀ A ∈ x.attacks,
        MultisetCounters x.graph.induced D (A.toFinset.subtype (· ∈ x.graph.vertices))}

/-- **Problem 6 (`Existential-2-Level-SAT`)** (`defensive_domination.tex:205`): canonical
`Σ₂ᵖ`-complete two-level quantified Boolean formula problem `Cslib.Complexity.SigmaSAT 2`. -/
@[nolint defsWithUnderscore] abbrev existential2LevelSAT : Set (QBF ℕ) := SigmaSAT 2

/-- Stockmeyer–Wrathall theorem for `Existential-2-Level-SAT` (`defensive_domination.tex:209`),
directly recalling upstream `Cslib.Complexity.SigmaSAT_sigmaPComplete`. -/
theorem existential2LevelSAT_sigmaPComplete :
    SigmaPComplete 2 encQBF existential2LevelSAT :=
  SigmaSAT_sigmaPComplete (by omega)

/-- **Problem 11 (`Existential-2-Level-3-CNF`)** (`defensive_domination.tex:590`): given a 3-CNF
formula `φ(x₁, …, x_a, y₁, …, y_b)`, decide whether `∃ x, ¬ ∃ y, φ(x, y)` holds. -/
@[nolint defsWithUnderscore] abbrev existential2Level3CNF : Set Sigma2ThreeCNF := sigma2ThreeCNF

/-- Stockmeyer–Wrathall theorem for `Existential-2-Level-3-CNF` (`defensive_domination.tex:589`),
recalling `sigma2ThreeCNF_sigmaPComplete`. -/
theorem existential2Level3CNF_sigmaPComplete :
    SigmaPComplete 2 encSigma2ThreeCNF existential2Level3CNF :=
  sigma2ThreeCNF_sigmaPComplete

/-- An instance `(graph, defense, attackSize)` of `GoodDefense` and `BadDefense`
(`defensive_domination.tex:215, 228`). -/
@[ext] structure DefenseCheckInstance where
  /-- The input simple graph `G`. -/
  graph : Graph
  /-- The subset `D ⊆ V(G)` of defenders. -/
  defense : List ℕ
  /-- Maximum attack cardinality `k`. -/
  attackSize : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `DefenseCheckInstance`. -/
@[expose, nolint defsWithUnderscore] def encDefenseCheck : DefenseCheckInstance ↪ List Bool where
  toFun x := encPair (encPair encGraph (encList encNat)) encNat
    ((x.graph, x.defense), x.attackSize)
  inj' x y h := by
    have hp := (encPair (encPair encGraph (encList encNat)) encNat).injective h
    rcases x with ⟨g₁, d₁, k₁⟩; rcases y with ⟨g₂, d₂, k₂⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1.1, hp.1.2, hp.2]

@[fun_prop] theorem encDefenseCheck_graph_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DefenseCheckInstance} (hf : ComputableInPolyTime f encIn encDefenseCheck) :
    ComputableInPolyTime (fun x => (f x).graph) encIn encGraph :=
  (fst encGraph (encList encNat)).comp
    ((fst (encPair encGraph (encList encNat)) encNat).comp (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encDefenseCheck_defense_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DefenseCheckInstance} (hf : ComputableInPolyTime f encIn encDefenseCheck) :
    ComputableInPolyTime (fun x => (f x).defense) encIn (encList encNat) :=
  (snd encGraph (encList encNat)).comp
    ((fst (encPair encGraph (encList encNat)) encNat).comp (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encDefenseCheck_attackSize_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DefenseCheckInstance} (hf : ComputableInPolyTime f encIn encDefenseCheck) :
    ComputableInPolyTime (fun x => (f x).attackSize) encIn encNat :=
  (snd (encPair encGraph (encList encNat)) encNat).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem encDefenseCheck_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {d : γ → List ℕ} {k : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hd : ComputableInPolyTime d encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => DefenseCheckInstance.mk (g x) (d x) (k x))
      encIn encDefenseCheck :=
  ((hg.prod hd).prod hk).of_enc_eq fun _ => rfl

/-- The defense subset `D ⊆ V(G)` associated with `x : DefenseCheckInstance`. -/
@[expose] def DefenseCheckInstance.defenseFinset (x : DefenseCheckInstance) :
    Finset {v // v ∈ x.graph.vertices} :=
  x.defense.toFinset.subtype (· ∈ x.graph.vertices)

/-- Input validity for `DefenseCheckInstance`: `k` is positive and `D ⊆ V(G)`. -/
@[expose] def DefenseCheckInstance.IsWellFormed (x : DefenseCheckInstance) : Prop :=
  1 ≤ x.attackSize ∧ ∀ d ∈ x.defense, d ∈ x.graph.vertices

/-- **Problem 7 (`GoodDefense`)** (`defensive_domination.tex:215`): given a graph `G`, a subset `D`
of vertices, and a positive integer `k`, decide whether `D` counters every `k`-attack in `G`. -/
@[expose, nolint defsWithUnderscore] def goodDefense : Set DefenseCheckInstance :=
  {x | x.IsWellFormed ∧ IsDefensiveDominatingSet x.graph.induced x.attackSize x.defenseFinset}

/-- **Problem 8 (`BadDefense`)** (`defensive_domination.tex:228`): given a graph `G`, a subset `D`
of vertices, and a positive integer `k`, decide whether there exists a `k`-attack `A` with
`|A| > count_D(N_G[A])`. -/
@[expose, nolint defsWithUnderscore] def badDefense : Set DefenseCheckInstance :=
  {x | x.IsWellFormed ∧ ∃ A : Finset {v // v ∈ x.graph.vertices},
    A.card ≤ x.attackSize ∧
      setCount x.defenseFinset (closedNbrFinset x.graph.induced A) < A.card}

/-- On every valid instance `(G, D, k)`, `GoodDefense` is the exact complement of `BadDefense`
(`defensive_domination.tex:226`). -/
theorem mem_goodDefense_iff_not_mem_badDefense {x : DefenseCheckInstance} (hx : x.IsWellFormed) :
    x ∈ goodDefense ↔ x ∉ badDefense := by
  simp only [goodDefense, badDefense, Set.mem_ofPred_eq, hx, true_and,
    isDefensiveDominatingSet_iff_hall, not_exists, not_and, not_lt]

/-- An instance `(graph, leftPart, rightPart, bound)` of `HallSet` (`defensive_domination.tex:229`):
a bipartite graph `G` with bipartition classes `U` and `W` and a positive integer `k`. -/
@[ext] structure HallSetInstance where
  /-- The bipartite simple graph `G`. -/
  graph : Graph
  /-- First bipartition class `U`. -/
  leftPart : List ℕ
  /-- Second bipartition class `W`. -/
  rightPart : List ℕ
  /-- Positive integer bound `k` on the Hall-violating subset `X ⊆ U`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `HallSetInstance`. -/
@[expose, nolint defsWithUnderscore] def encHallSet : HallSetInstance ↪ List Bool where
  toFun x := encPair (encPair encGraph (encPair (encList encNat) (encList encNat))) encNat
    ((x.graph, (x.leftPart, x.rightPart)), x.bound)
  inj' x y h := by
    have hp :=
      (encPair (encPair encGraph (encPair (encList encNat) (encList encNat))) encNat).injective h
    rcases x with ⟨g₁, u₁, w₁, k₁⟩; rcases y with ⟨g₂, u₂, w₂, k₂⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1.1, hp.1.2.1, hp.1.2.2, hp.2]

@[fun_prop] theorem encHallSet_graph_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → HallSetInstance} (hf : ComputableInPolyTime f encIn encHallSet) :
    ComputableInPolyTime (fun x => (f x).graph) encIn encGraph :=
  (fst encGraph (encPair (encList encNat) (encList encNat))).comp
    ((fst _ encNat).comp (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encHallSet_leftPart_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → HallSetInstance} (hf : ComputableInPolyTime f encIn encHallSet) :
    ComputableInPolyTime (fun x => (f x).leftPart) encIn (encList encNat) :=
  (fst (encList encNat) (encList encNat)).comp
    ((snd encGraph _).comp ((fst _ encNat).comp (hf.of_enc_eq fun _ => rfl)))

@[fun_prop] theorem encHallSet_rightPart_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → HallSetInstance} (hf : ComputableInPolyTime f encIn encHallSet) :
    ComputableInPolyTime (fun x => (f x).rightPart) encIn (encList encNat) :=
  (snd (encList encNat) (encList encNat)).comp
    ((snd encGraph _).comp ((fst _ encNat).comp (hf.of_enc_eq fun _ => rfl)))

@[fun_prop] theorem encHallSet_bound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → HallSetInstance} (hf : ComputableInPolyTime f encIn encHallSet) :
    ComputableInPolyTime (fun x => (f x).bound) encIn encNat :=
  (snd _ encNat).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem encHallSet_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {u w : γ → List ℕ} {k : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hw : ComputableInPolyTime w encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => HallSetInstance.mk (g x) (u x) (w x) (k x))
      encIn encHallSet :=
  ((hg.prod (hu.prod hw)).prod hk).of_enc_eq fun _ => rfl

/-- Valid bipartite instance predicate for `HallSetInstance`: `1 ≤ k`, `U` and `W` form a disjoint
partition of `V(G)`, and every edge of `G.induced` connects `U` to `W`. -/
@[expose] def HallSetInstance.IsBipartition (x : HallSetInstance) : Prop :=
  1 ≤ x.bound ∧
    (∀ u ∈ x.leftPart, u ∈ x.graph.vertices) ∧
    (∀ w ∈ x.rightPart, w ∈ x.graph.vertices) ∧
    (∀ v ∈ x.graph.vertices, v ∈ x.leftPart ∨ v ∈ x.rightPart) ∧
    (∀ v, ¬ (v ∈ x.leftPart ∧ v ∈ x.rightPart)) ∧
    ∀ u v : {v // v ∈ x.graph.vertices}, x.graph.induced.Adj u v →
      (u.1 ∈ x.leftPart ∧ v.1 ∈ x.rightPart) ∨ (u.1 ∈ x.rightPart ∧ v.1 ∈ x.leftPart)

/-- Open neighborhood `N_G(X) = N_G[X] \ X` of a vertex finset `X` (`defensive_domination.tex:147`).
-/
@[nolint defsWithUnderscore] noncomputable def openNeighborFinset {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) (X : Finset V) : Finset V := by
  classical exact closedNbrFinset G X \ X

@[simp] theorem mem_openNeighborFinset {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    {X : Finset V} {w : V} :
    w ∈ openNeighborFinset G X ↔ w ∈ closedNbrFinset G X ∧ w ∉ X := by
  classical simp only [openNeighborFinset, Finset.mem_sdiff]

@[simp] theorem openNeighborFinset_empty {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    openNeighborFinset G ∅ = ∅ := by
  ext w; simp only [mem_openNeighborFinset, closedNbrFinset_empty, Finset.notMem_empty, false_and]

/-- **Problem 9 (`HallSet`)** (`defensive_domination.tex:229`): given a bipartite graph `G` with
bipartition classes `U` and `W` and a positive integer `k`, decide whether there exists `X ⊆ U`
with `|N_G(X)| < |X| ≤ k`. -/
@[expose, nolint defsWithUnderscore] def hallSet : Set HallSetInstance :=
  {x | x.IsBipartition ∧ ∃ X : Finset {v // v ∈ x.graph.vertices},
    (∀ u ∈ X, u.1 ∈ x.leftPart) ∧ X.card ≤ x.bound ∧
      (openNeighborFinset x.graph.induced X).card < X.card}

/-- An instance `(graph, delBudget, cliqueSize)` of `CliqueNodeDeletion`
(`defensive_domination.tex:262`, Rutenburg 1986). -/
@[ext] structure CliqueNodeDeletionInstance where
  /-- The input simple graph `G`. -/
  graph : Graph
  /-- Positive vertex-deletion budget `s`. -/
  delBudget : ℕ
  /-- Positive forbidden clique size `t`. -/
  cliqueSize : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `CliqueNodeDeletionInstance`. -/
@[expose] def encCliqueNodeDeletion : CliqueNodeDeletionInstance ↪ List Bool where
  toFun x := encPair (encPair encGraph encNat) encNat ((x.graph, x.delBudget), x.cliqueSize)
  inj' x y h := by
    have hp := (encPair (encPair encGraph encNat) encNat).injective h
    rcases x with ⟨g₁, s₁, t₁⟩; rcases y with ⟨g₂, s₂, t₂⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1.1, hp.1.2, hp.2]

@[fun_prop] theorem encCliqueNodeDeletion_graph_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → CliqueNodeDeletionInstance} (hf : ComputableInPolyTime f encIn encCliqueNodeDeletion) :
    ComputableInPolyTime (fun x => (f x).graph) encIn encGraph :=
  (fst encGraph encNat).comp ((fst (encPair encGraph encNat) encNat).comp
    (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encCliqueNodeDeletion_delBudget_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → CliqueNodeDeletionInstance} (hf : ComputableInPolyTime f encIn encCliqueNodeDeletion) :
    ComputableInPolyTime (fun x => (f x).delBudget) encIn encNat :=
  (snd encGraph encNat).comp ((fst (encPair encGraph encNat) encNat).comp
    (hf.of_enc_eq fun _ => rfl))

@[fun_prop] theorem encCliqueNodeDeletion_cliqueSize_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → CliqueNodeDeletionInstance} (hf : ComputableInPolyTime f encIn encCliqueNodeDeletion) :
    ComputableInPolyTime (fun x => (f x).cliqueSize) encIn encNat :=
  (snd (encPair encGraph encNat) encNat).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem encCliqueNodeDeletion_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {s t : γ → ℕ} (hg : ComputableInPolyTime g encIn encGraph)
    (hs : ComputableInPolyTime s encIn encNat) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => CliqueNodeDeletionInstance.mk (g x) (s x) (t x))
      encIn encCliqueNodeDeletion :=
  ((hg.prod hs).prod ht).of_enc_eq fun _ => rfl

/-- **Problem 10 (`CliqueNodeDeletion`)** (`defensive_domination.tex:262`): given a graph `G` and
positive integers `s` and `t`, decide whether `G` admits a set `X` of at most `s` vertices such
that `G \ X` is `K_t`-free. -/
@[expose, nolint defsWithUnderscore] def cliqueNodeDeletion : Set CliqueNodeDeletionInstance :=
  {x | 1 ≤ x.delBudget ∧ 1 ≤ x.cliqueSize ∧ ∃ X : Finset {v // v ∈ x.graph.vertices},
    X.card ≤ x.delBudget ∧
      (x.graph.induced.induce ((X : Set {v // v ∈ x.graph.vertices})ᶜ)).CliqueFree x.cliqueSize}

/-- Characterization of `cliqueNodeDeletion` via disjoint `t`-cliques in `G.induced`. -/
theorem mem_cliqueNodeDeletion_iff_disjoint {x : CliqueNodeDeletionInstance} :
    x ∈ cliqueNodeDeletion ↔
      1 ≤ x.delBudget ∧ 1 ≤ x.cliqueSize ∧ ∃ X : Finset {v // v ∈ x.graph.vertices},
        X.card ≤ x.delBudget ∧ ∀ Q : Finset {v // v ∈ x.graph.vertices},
          Disjoint Q X → ¬ x.graph.induced.IsNClique x.cliqueSize Q := by
  simp only [cliqueNodeDeletion, Set.mem_ofPred_eq, SimpleGraph.CliqueFree]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun X =>
    and_congr_right fun _ => ?_
  constructor
  · intro hcf Q hdisj hQ
    let Q' : Finset {v : {v // v ∈ x.graph.vertices} // v ∉ (X : Set _)} :=
      Q.attach.map ⟨fun u => ⟨u.1, Finset.disjoint_left.mp hdisj u.2⟩,
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))⟩
    refine hcf Q' ⟨fun a ha b hb hab => ?_, ?_⟩
    · obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_map.mp hb
      exact hQ.isClique u₁.2 u₂.2 fun heq => hab (Subtype.ext heq)
    · rw [Finset.card_map, Finset.card_attach, hQ.card_eq]
  · intro hno Q' hQ'
    let Q : Finset {v // v ∈ x.graph.vertices} := Q'.map (.subtype _)
    have hdisj : Disjoint Q X := Finset.disjoint_left.mpr fun v hv hvX => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.2 hvX
    refine hno Q hdisj ⟨fun a ha b hb hab => ?_, ?_⟩
    · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hb
      exact hQ'.isClique hu₁ hu₂ fun heq => hab (congrArg Subtype.val heq)
    · rw [Finset.card_map, hQ'.card_eq]

/-- Characterization of `cliqueNodeDeletion` via absence of any induced subgraph isomorphic to
`K_t` in `G \ X` (`defensive_domination.tex:150, 262`). -/
theorem mem_cliqueNodeDeletion_iff_isEmpty_embedding {x : CliqueNodeDeletionInstance} :
    x ∈ cliqueNodeDeletion ↔
      1 ≤ x.delBudget ∧ 1 ≤ x.cliqueSize ∧ ∃ X : Finset {v // v ∈ x.graph.vertices},
        X.card ≤ x.delBudget ∧
          IsEmpty ((⊤ : _root_.SimpleGraph (Fin x.cliqueSize)) ↪g
            x.graph.induced.induce ((X : Set {v // v ∈ x.graph.vertices})ᶜ)) := by
  simp only [cliqueNodeDeletion, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun X =>
    and_congr_right fun _ => ?_
  constructor
  · intro hcf
    refine ⟨fun emb => hcf (Finset.univ.map emb.toEmbedding) ⟨fun a ha b hb hab => ?_, ?_⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
      exact emb.map_adj_iff.mpr (by intro heq; exact hab (congrArg emb heq))
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro ⟨hemp⟩ Q hQ
    let e : Fin x.cliqueSize ≃ Q :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ.card_eq])).symm
    exact hemp ⟨⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩, fun {i j} => by
      simp only [SimpleGraph.top_adj]
      exact ⟨fun hadj heq => (x.graph.induced.induce _).loopless.irrefl _ (heq ▸ hadj),
        fun hne => hQ.isClique (e i).2 (e j).2 fun h => hne (e.injective (Subtype.ext h))⟩⟩

/-! ### 5. Shared polynomial-time list and `Graph.ofAdj` helpers -/

/-- Deduplicates a list of natural numbers in order of first occurrence. -/
@[nolint defsWithUnderscore] def dedupNat (xs : List ℕ) : List ℕ :=
  selectDistinct xs (List.replicate xs.length true)

@[simp] theorem mem_dedupNat {xs : List ℕ} {v : ℕ} : v ∈ dedupNat xs ↔ v ∈ xs :=
  mem_selectDistinct_replicate

theorem nodup_dedupNat (xs : List ℕ) : (dedupNat xs).Nodup :=
  nodup_selectDistinct _ _

@[simp] theorem toFinset_dedupNat (xs : List ℕ) : (dedupNat xs).toFinset = xs.toFinset := by
  ext v; simp only [List.mem_toFinset, mem_dedupNat]

theorem length_dedupNat (xs : List ℕ) : (dedupNat xs).length = xs.toFinset.card :=
  length_selectDistinct_replicate xs

@[fun_prop] theorem computableInPolyTime_dedupNat {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => dedupNat (f x)) encIn (encList encNat) :=
  (computableInPolyTime_selectDistinct encNat).comp
    (hf.prod ((of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl).comp
      ((length_list encNat).comp hf)))

/-- Mapping a subtype finset to ambient values and restricting back is the identity. -/
@[simp] theorem subtype_map_subtype {α : Type*} {p : α → Prop} [DecidablePred p]
    (D : Finset {x // p x}) : (D.map (.subtype p)).subtype p = D := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, h, e⟩ => by subst e; exact h, fun h => ⟨x, hx, h, rfl⟩⟩

/-- Converting `A.toList.map Subtype.val` back to a subtype finset recovers `A`. -/
theorem toList_map_val_toFinset_subtype {α : Type*} [DecidableEq α] {p : α → Prop}
    [DecidablePred p] (A : Finset {x // p x}) :
    (A.toList.map Subtype.val).toFinset.subtype p = A := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_subtype, List.mem_toFinset, List.mem_map, Finset.mem_toList, Subtype.exists]
  exact ⟨fun ⟨_, _, h, e⟩ => by subst e; exact h, fun h => ⟨x, hx, h, rfl⟩⟩

/-- Cardinality of a duplicate-free vertex list viewed as a `G.vertices` subtype finset. -/
theorem card_subtype_toFinset_eq_length {G : Graph} {l : List ℕ}
    (hnd : l.Nodup) (hsub : ∀ v ∈ l, v ∈ G.vertices) :
    (l.toFinset.subtype (· ∈ G.vertices)).card = l.length := by
  have h1 : (l.toFinset.subtype (· ∈ G.vertices)).card = l.toFinset.card := by
    rw [← Finset.card_map (.subtype _), Finset.subtype_map,
      Finset.filter_eq_self.mpr fun v hv => hsub v (List.mem_toFinset.mp hv)]
  rw [h1, List.toFinset_card_of_nodup hnd]

/-- Cardinality of a vertex list viewed as a `G.vertices` subtype finset equals
`(dedupNat l).length`. -/
theorem card_subtype_eq_length_dedup {G : Graph} {l : List ℕ}
    (hsub : ∀ v ∈ l, v ∈ G.vertices) :
    (l.toFinset.subtype (· ∈ G.vertices)).card = (dedupNat l).length := by
  rw [← toFinset_dedupNat,
    card_subtype_toFinset_eq_length (nodup_dedupNat l) fun v hv => hsub v (mem_dedupNat.mp hv)]

/-- Filtering `List.range N` by `· < b` for `b ≤ N` equals `List.range b`. -/
theorem filter_range_lt_eq_range {b : ℕ} :
    ∀ N, b ≤ N → ((List.range N).filter fun r => decide (r < b)) = List.range b
  | 0, hN => by simp [Nat.eq_zero_of_le_zero hN]
  | N + 1, hN => by
    rcases Nat.le_iff_lt_or_eq.mp hN with hlt | heq
    · rw [List.range_succ, List.filter_append,
        filter_range_lt_eq_range N (Nat.le_of_lt_succ hlt), List.filter_singleton]
      simp [show ¬(N < b) by omega]
    · rw [← heq, List.filter_eq_self.mpr fun r hr => decide_eq_true (List.mem_range.mp hr)]

/-- Executable closed-neighborhood membership test `d ∈ N_G[A]` for a list `A` of vertices. -/
@[expose, nolint defsWithUnderscore] def inClosedNbrBool (G : Graph) (A : List ℕ) (d : ℕ) : Bool :=
  A.any fun a => decide (d = a) || G.adjBool a d

/-- For a duplicate-free defender list `D ⊆ V(G)` and attack list `A ⊆ V(G)`, `count_D(N_G[A])`
equals `(D.filter (inClosedNbrBool G A)).length`. -/
theorem setCount_closedNbr_eq_filter_length {G : Graph} {D A : List ℕ}
    (hDnd : D.Nodup) (hDV : ∀ d ∈ D, d ∈ G.vertices) (hAV : ∀ a ∈ A, a ∈ G.vertices) :
    setCount (D.toFinset.subtype (· ∈ G.vertices))
      (closedNbrFinset G.induced (A.toFinset.subtype (· ∈ G.vertices))) =
      (D.filter (inClosedNbrBool G A)).length := by
  classical
  rw [setCount_eq_card_inter, ← List.toFinset_card_of_nodup (hDnd.filter _)]
  refine Finset.card_bij (fun u _ => u.1) (fun u hu => ?_) (fun _ _ _ _ => Subtype.ext)
    fun d hd => ?_
  · obtain ⟨huD, huN⟩ := Finset.mem_inter.mp hu
    obtain ⟨a, haA, hadj⟩ := mem_closedNbrFinset.mp huN
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp
      (Finset.mem_subtype.mp huD), List.any_eq_true.mpr ⟨a.1,
        List.mem_toFinset.mp (Finset.mem_subtype.mp haA), ?_⟩⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    exact hadj.imp (congrArg Subtype.val) id
  · obtain ⟨hdD, hdN⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
    obtain ⟨a, haA, hadj⟩ := List.any_eq_true.mp hdN
    simp only [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hadj
    refine ⟨⟨d, hDV d hdD⟩, Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr
      (List.mem_toFinset.mpr hdD), mem_closedNbrFinset.mpr ⟨⟨a, hAV a haA⟩,
        Finset.mem_subtype.mpr (List.mem_toFinset.mpr haA), hadj.imp Subtype.ext id⟩⟩, rfl⟩

/-- Graph isomorphism identifying `(Graph.ofAdj vs adj).induced` with the simple graph on
`Fin vs.length` generated by a symmetric Boolean adjacency predicate `adj`. -/
@[nolint defsWithUnderscore] def ofAdjInducedIso {V : Type} (vs : List V) (adj : V → V → Bool)
    (hsym : ∀ u v, adj u v = adj v u) :
    _root_.SimpleGraph.fromRel (fun i j : Fin vs.length => adj vs[i.1] vs[j.1] = true) ≃g
      (Graph.ofAdj vs adj).induced where
  toFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  invFun u := ⟨u.1, List.mem_range.mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, Graph.induced_adj, Graph.ofAdj_adj, SimpleGraph.fromRel_adj,
      ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hne, _, _, hor⟩
      rw [hsym vs[j.1] vs[i.1], Bool.or_self] at hor
      exact ⟨hne, Or.inl hor⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, i.2, j.2, by simp [h]⟩
      · exact ⟨hne, i.2, j.2, by simp [h]⟩

/-- Membership in `dominatingSetAtMost`. -/
theorem mem_dominatingSetAtMost_iff {x : DominatingSetInstance} :
    x ∈ dominatingSetAtMost ↔ 1 ≤ x.bound ∧ ∃ D : Finset {v // v ∈ x.graph.vertices},
      D.card ≤ x.bound ∧ x.graph.induced.IsDominatingSet (D : Set {v // v ∈ x.graph.vertices}) :=
  Iff.rfl

/-- Membership in `defensiveDominatingSet`. -/
theorem mem_defensiveDominatingSet_iff {x : DefensiveDomInstance} :
    x ∈ defensiveDominatingSet ↔ 1 ≤ x.attackSize ∧ 1 ≤ x.defenseSize ∧
      ∃ D : Finset {v // v ∈ x.graph.vertices},
        D.card ≤ x.defenseSize ∧ IsDefensiveDominatingSet x.graph.induced x.attackSize D := Iff.rfl

/-- Membership in `defensiveDominatingMultiset`. -/
theorem mem_defensiveDominatingMultiset_iff {x : DefensiveDomInstance} :
    x ∈ defensiveDominatingMultiset ↔ 1 ≤ x.attackSize ∧ 1 ≤ x.defenseSize ∧
      ∃ D : Multiset {v // v ∈ x.graph.vertices}, D.card ≤ x.defenseSize ∧
        IsDefensiveDominatingMultiset x.graph.induced x.attackSize D := Iff.rfl

/-- Membership in `kDefensiveDominatingSet k`. -/
theorem mem_kDefensiveDominatingSet_iff {k : ℕ} {x : DominatingSetInstance} :
    x ∈ kDefensiveDominatingSet k ↔ 1 ≤ x.bound ∧ ∃ D : Finset {v // v ∈ x.graph.vertices},
      D.card ≤ x.bound ∧ IsDefensiveDominatingSet x.graph.induced k D := Iff.rfl

/-- Membership in `aDefensiveDominatingMultiset`. -/
theorem mem_aDefensiveDominatingMultiset_iff {x : ADefensiveDomMultisetInstance} :
    x ∈ aDefensiveDominatingMultiset ↔ x.IsWellFormed ∧ ∃ D : Multiset {v // v ∈ x.graph.vertices},
      D.card ≤ x.defenseSize ∧ vertexMultisetOfList x.graph x.lowerDefense ≤ D ∧
        D ≤ vertexMultisetOfList x.graph x.upperDefense ∧ ∀ A ∈ x.attacks,
          MultisetCounters x.graph.induced D (A.toFinset.subtype (· ∈ x.graph.vertices)) := Iff.rfl

/-- Characterization of `HallSetInstance.IsBipartition`. -/
theorem HallSetInstance.isBipartition_iff {x : HallSetInstance} :
    x.IsBipartition ↔ 1 ≤ x.bound ∧ (∀ u ∈ x.leftPart, u ∈ x.graph.vertices) ∧
      (∀ w ∈ x.rightPart, w ∈ x.graph.vertices) ∧
      (∀ v ∈ x.graph.vertices, v ∈ x.leftPart ∨ v ∈ x.rightPart) ∧
      (∀ v, ¬ (v ∈ x.leftPart ∧ v ∈ x.rightPart)) ∧
      ∀ u v : {v // v ∈ x.graph.vertices}, x.graph.induced.Adj u v →
        (u.1 ∈ x.leftPart ∧ v.1 ∈ x.rightPart) ∨ (u.1 ∈ x.rightPart ∧ v.1 ∈ x.leftPart) := Iff.rfl

/-- Membership in `hallSet`. -/
theorem mem_hallSet_iff {x : HallSetInstance} :
    x ∈ hallSet ↔ x.IsBipartition ∧ ∃ X : Finset {v // v ∈ x.graph.vertices},
      (∀ u ∈ X, u.1 ∈ x.leftPart) ∧ X.card ≤ x.bound ∧
        (openNeighborFinset x.graph.induced X).card < X.card := Iff.rfl

/-- Characterization of `DefenseCheckInstance.IsWellFormed`. -/
theorem DefenseCheckInstance.isWellFormed_iff {x : DefenseCheckInstance} :
    x.IsWellFormed ↔ 1 ≤ x.attackSize ∧ ∀ v ∈ x.defense, v ∈ x.graph.vertices := Iff.rfl

/-- Membership in `DefenseCheckInstance.defenseFinset`. -/
theorem DefenseCheckInstance.mem_defenseFinset_iff {x : DefenseCheckInstance}
    {u : {v // v ∈ x.graph.vertices}} : u ∈ x.defenseFinset ↔ u.1 ∈ x.defense := by
  simp [DefenseCheckInstance.defenseFinset]

/-- Membership in `badDefense`. -/
theorem mem_badDefense_iff {x : DefenseCheckInstance} :
    x ∈ badDefense ↔ x.IsWellFormed ∧ ∃ A : Finset {v // v ∈ x.graph.vertices},
      A.card ≤ x.attackSize ∧
        setCount x.defenseFinset (closedNbrFinset x.graph.induced A) < A.card := Iff.rfl

/-- Membership in `goodDefense`. -/
theorem mem_goodDefense_iff {x : DefenseCheckInstance} :
    x ∈ goodDefense ↔ x.IsWellFormed ∧
      IsDefensiveDominatingSet x.graph.induced x.attackSize x.defenseFinset := Iff.rfl

/-- Boolean characterization of `inClosedNbrBool`. -/
theorem inClosedNbrBool_eq_true_iff (G : Graph) (A : List ℕ) (d : ℕ) :
    inClosedNbrBool G A d = true ↔ ∃ a ∈ A, d = a ∨ G.toSimpleGraph.Adj a d := by
  simp [inClosedNbrBool, Graph.adjBool_eq_true_iff G _ _]

attribute [nolint defsWithUnderscore] DefensiveDomInstance.graph DefensiveDomInstance.attackSize
  DefensiveDomInstance.defenseSize instDecidableEqDefensiveDomInstance
  instDecidableEqDefensiveDomInstance.decEq instReprDefensiveDomInstance
  instReprDefensiveDomInstance.repr instInhabitedDefensiveDomInstance
  instInhabitedDefensiveDomInstance.default ADefensiveDomMultisetInstance.graph
  ADefensiveDomMultisetInstance.attacks ADefensiveDomMultisetInstance.lowerDefense
  ADefensiveDomMultisetInstance.upperDefense ADefensiveDomMultisetInstance.defenseSize
  instDecidableEqADefensiveDomMultisetInstance instDecidableEqADefensiveDomMultisetInstance.decEq
  instReprADefensiveDomMultisetInstance instReprADefensiveDomMultisetInstance.repr
  instInhabitedADefensiveDomMultisetInstance instInhabitedADefensiveDomMultisetInstance.default
  DefenseCheckInstance.graph DefenseCheckInstance.defense DefenseCheckInstance.attackSize
  instDecidableEqDefenseCheckInstance instDecidableEqDefenseCheckInstance.decEq
  instReprDefenseCheckInstance instReprDefenseCheckInstance.repr instInhabitedDefenseCheckInstance
  instInhabitedDefenseCheckInstance.default HallSetInstance.graph HallSetInstance.leftPart
  HallSetInstance.rightPart HallSetInstance.bound instDecidableEqHallSetInstance
  instDecidableEqHallSetInstance.decEq instReprHallSetInstance instReprHallSetInstance.repr
  instInhabitedHallSetInstance instInhabitedHallSetInstance.default CliqueNodeDeletionInstance.graph
  CliqueNodeDeletionInstance.delBudget CliqueNodeDeletionInstance.cliqueSize
  instDecidableEqCliqueNodeDeletionInstance instDecidableEqCliqueNodeDeletionInstance.decEq
  instReprCliqueNodeDeletionInstance instReprCliqueNodeDeletionInstance.repr
  instInhabitedCliqueNodeDeletionInstance instInhabitedCliqueNodeDeletionInstance.default
  closedNbrFinset SetCounters IsDefensiveDominatingSet MultisetCounters
  IsDefensiveDominatingMultiset multisetCount kDefensiveDominatingSet encADefensiveDomMultiset
  vertexMultisetOfList ADefensiveDomMultisetInstance.IsWellFormed aDefensiveDominatingMultiset
  DefenseCheckInstance.defenseFinset DefenseCheckInstance.IsWellFormed HallSetInstance.IsBipartition
  encCliqueNodeDeletion

end Papers.arxiv_2504_14390
