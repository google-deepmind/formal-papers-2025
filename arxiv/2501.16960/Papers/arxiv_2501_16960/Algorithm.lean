module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijo S. Anand, Manoj Changat, Mitre C.
   Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla, "Partitions and covers in $\Delta$
   convexity", arXiv:2501.16960v2, https://arxiv.org/abs/2501.16960. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2501_16960.Complexity

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Cubic-Time Algorithm and $\mathrm{P}$-Membership for $\Delta$-Convex $2$-Partition

This module provides a self-contained $O(n^3)$-time deterministic solver and formal
$\mathrm{P}$-membership proof (`convexPPartitionLanguage_two_inP`) for $\Delta$-convex
$2$-partition, complementing the v2 triangle-graph characterization (`Theorem 4`) and parametric
triangle-enumeration Algorithm 1 (`Theorems 5–6`) from Section 2 of `partition.tex`
(`arXiv:2501.16960v2`) formalized in `Papers.arxiv_2501_16960.TriangleGraph`.

## Main declarations

- **Line-by-line choice semantics & solver**: `IsCrossingTriangle`, `WhileTriangleSteps`,
  `WhileTriangleClosure`, `whileTriangleSteps_le_card_sub`, `ConvexTwoPartitionSpecRun`,
  `convexTwoPartition`, `convexTwoPartition_specRun`.
- **Correctness**: `isDeltaConvexPartition_pair_iff_ne_univ`,
  `ne_univ_iff_exists_isDeltaConvexPartition_of_whileTriangleClosure`,
  `convexTwoPartitionSpecRun_some_imp`, `convexTwoPartitionSpecRun_none_iff`,
  `convexTwoPartition_eq_some_imp`, `convexTwoPartition_isSome_iff`,
  `convexTwoPartition_isSome_iff_deltaPartitionNum_eq_two`.
- **Cubic-time step complexity & $\mathrm{P}$-membership**: `convexTwoPartitionCubic`,
  `convexTwoPartitionCubic_specRun`, `convexTwoPartitionCubic_steps_bounds`,
  `exists_cubic_step_bound_convexTwoPartitionCubic`, `convexPPartitionLanguage_two_inP`.
- **Concrete benchmarks with triangles**: `diamondTailGraph`, `bowtieGraph`,
  `diamondTailGraph_has_triangles_and_partition`, `k4_and_bowtieGraph_no_convex_two_partition`.

## Source correspondence

- `partition.tex` (`arXiv:2501.16960v2`, Section 2, Algorithm 1 & Theorems 5–6):
  - Parametric triangle-enumeration Algorithm 1 with $\Delta$-extreme early return and
    complexity equivalence (Theorems 5–6): `Papers.arxiv_2501_16960.TriangleGraph`.
  - Self-contained cubic-time worklist solver and formal `InP` membership for
    `convexPPartitionLanguage 2`: `convexTwoPartitionCubic`,
    `convexTwoPartitionCubic_steps_bounds`, `convexPPartitionLanguage_two_inP`.
-/

public section

namespace Papers.arxiv_2501_16960

open Computability SimpleGraph Function

/-! ### Section 1: Semantics and Solver for `Convex_2_Partition` -/

section AlgorithmSemantics

variable {V : Type*}

/-- A 3-clique `T'` of `G` crosses a vertex finset `S₁` if `1 ≤ (T' ∩ S₁).card ≤ 2`. -/
def IsCrossingTriangle (G : SimpleGraph V) [DecidableEq V] (S₁ T' : Finset V) : Prop :=
  G.IsNClique 3 T' ∧ 1 ≤ (T' ∩ S₁).card ∧ (T' ∩ S₁).card ≤ 2

/-- Definitional expansion of `IsCrossingTriangle`. -/
theorem isCrossingTriangle_def (G : SimpleGraph V) [DecidableEq V] (S₁ T' : Finset V) :
    IsCrossingTriangle G S₁ T' =
      (G.IsNClique 3 T' ∧ 1 ≤ (T' ∩ S₁).card ∧ (T' ∩ S₁).card ≤ 2) := by rfl

@[simp, grind =]
theorem isCrossingTriangle_iff {G : SimpleGraph V} [DecidableEq V] {S₁ T' : Finset V} :
    IsCrossingTriangle G S₁ T' ↔
      G.IsNClique 3 T' ∧ 1 ≤ (T' ∩ S₁).card ∧ (T' ∩ S₁).card ≤ 2 := by rfl

/-- Equivalent set-theoretic characterization of `IsCrossingTriangle`: `T'` is a triangle of `G`
that meets `S₁` and is not contained in `S₁`. -/
theorem isCrossingTriangle_iff_nonempty_not_subset {G : SimpleGraph V} [DecidableEq V]
    {S₁ T' : Finset V} :
    IsCrossingTriangle G S₁ T' ↔ G.IsNClique 3 T' ∧ (T' ∩ S₁).Nonempty ∧ ¬ T' ⊆ S₁ := by
  rw [isCrossingTriangle_iff]; refine and_congr_right fun hT ↦ ?_
  have hle3 : (T' ∩ S₁).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq hT.card_eq
  rw [← Finset.card_pos, show (0 < (T' ∩ S₁).card) ↔ 1 ≤ (T' ∩ S₁).card by omega]
  refine and_congr_right fun _ ↦ ⟨fun h2 hsub ↦ ?_, fun hnot ↦ ?_⟩
  · rw [Finset.inter_eq_left.mpr hsub, hT.card_eq] at h2; omega
  · by_contra hgt
    exact hnot (Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hT.card_eq]; omega)))

/-- Merging a crossing triangle strictly increases the cardinality of `S₁`. -/
theorem card_lt_card_union_of_isCrossingTriangle {G : SimpleGraph V} [DecidableEq V]
    {S₁ T' : Finset V} (h : IsCrossingTriangle G S₁ T') : S₁.card < (S₁ ∪ T').card := by
  rcases Finset.not_subset.mp (isCrossingTriangle_iff_nonempty_not_subset.mp h).2.2 with
    ⟨x, hxT, hxS⟩
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun heq ↦ hxS (heq ▸ Finset.mem_union_right _ hxT)⟩)

/-- Indexed multi-step execution trace of the triangle-absorption loop: `WhileTriangleSteps G k`
relates `S` to `S_end` when `k` successive crossing triangles are merged into `S`. -/
inductive WhileTriangleSteps (G : SimpleGraph V) [DecidableEq V] :
    ℕ → Finset V → Finset V → Prop where
  | refl (S : Finset V) : WhileTriangleSteps G 0 S S
  | step {k : ℕ} {S T' S_end : Finset V} :
      IsCrossingTriangle G S T' → WhileTriangleSteps G k (S ∪ T') S_end →
      WhileTriangleSteps G (k + 1) S S_end

/-- Transitivity of `WhileTriangleSteps` with additive step counts. -/
theorem WhileTriangleSteps.trans {G : SimpleGraph V} [DecidableEq V] {k₁ k₂ : ℕ}
    {S₁ S₂ S₃ : Finset V} (h₁ : WhileTriangleSteps G k₁ S₁ S₂)
    (h₂ : WhileTriangleSteps G k₂ S₂ S₃) : WhileTriangleSteps G (k₁ + k₂) S₁ S₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hcross _ ih => rw [Nat.succ_add]; exact WhileTriangleSteps.step hcross (ih h₂)

/-- Every trace `WhileTriangleSteps G k S₁ S₂` satisfies `S₁ ⊆ S₂` and `S₁.card + k ≤ S₂.card`. -/
theorem WhileTriangleSteps.subset_and_card {G : SimpleGraph V} [DecidableEq V] {k : ℕ}
    {S₁ S₂ : Finset V} (h : WhileTriangleSteps G k S₁ S₂) :
    S₁ ⊆ S₂ ∧ S₁.card + k ≤ S₂.card := by
  induction h with
  | refl S => exact ⟨Finset.Subset.refl S, by omega⟩
  | step hcross _ ih =>
    have hlt := card_lt_card_union_of_isCrossingTriangle hcross
    exact ⟨Finset.subset_union_left.trans ih.1, by omega⟩

/-- On a finite graph, any `k`-step trace of the triangle-merging loop starting from `S₁` executes
at most `Fintype.card V - S₁.card` iterations (at most `n - 3` when starting from a triangle). -/
theorem whileTriangleSteps_le_card_sub {G : SimpleGraph V} [Fintype V] [DecidableEq V] {k : ℕ}
    {S₁ S₂ : Finset V} (h : WhileTriangleSteps G k S₁ S₂) :
    k ≤ Fintype.card V - S₁.card := by
  have h1 := h.subset_and_card.2; have h2 := Finset.card_le_univ S₂; omega

/-- Terminating closure of the triangle-merging loop: `S_final` is reachable from `S₁` via
`WhileTriangleSteps` and admits no further crossing triangles. -/
def WhileTriangleClosure (G : SimpleGraph V) [DecidableEq V] (S₁ S_final : Finset V) : Prop :=
  (∃ k, WhileTriangleSteps G k S₁ S_final) ∧ ∀ T' : Finset V, ¬ IsCrossingTriangle G S_final T'

/-- Definitional expansion of `WhileTriangleClosure`. -/
theorem whileTriangleClosure_def (G : SimpleGraph V) [DecidableEq V] (S₁ S_final : Finset V) :
    WhileTriangleClosure G S₁ S_final =
      ((∃ k, WhileTriangleSteps G k S₁ S_final) ∧
        ∀ T' : Finset V, ¬ IsCrossingTriangle G S_final T') := by rfl

@[simp, grind =]
theorem whileTriangleClosure_iff {G : SimpleGraph V} [DecidableEq V] {S₁ S_final : Finset V} :
    WhileTriangleClosure G S₁ S_final ↔
      (∃ k, WhileTriangleSteps G k S₁ S_final) ∧
        ∀ T' : Finset V, ¬ IsCrossingTriangle G S_final T' := by rfl

/-- Nondeterministic input-output relation for the $\Delta$-convex $2$-partition algorithm,
covering every valid choice of singleton vertex (when triangle-free), initial triangle, and
crossing-triangle sequence. -/
inductive ConvexTwoPartitionSpecRun (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    Option (Finset V × Finset V) → Prop where
  | no_triangles (hno : ∀ T : Finset V, ¬ G.IsNClique 3 T) (v : V) :
      ConvexTwoPartitionSpecRun G (some ({v}, Finset.univ \ {v}))
  | found_partition {T S₁ : Finset V} (hT : G.IsNClique 3 T)
      (hloop : WhileTriangleClosure G T S₁) (hne : S₁ ≠ Finset.univ) :
      ConvexTwoPartitionSpecRun G (some (S₁, Finset.univ \ S₁))
  | no_partition {T S₁ : Finset V} (hT : G.IsNClique 3 T)
      (hloop : WhileTriangleClosure G T S₁) (huniv : S₁ = Finset.univ) :
      ConvexTwoPartitionSpecRun G none

private def whileLoopExec [DecidableEq V] (tris : List (Finset V)) : ℕ → Finset V → Finset V
  | 0, S₁ => S₁
  | fuel + 1, S₁ =>
    match tris.find? (fun T' ↦ decide (1 ≤ (T' ∩ S₁).card ∧ (T' ∩ S₁).card ≤ 2)) with
    | none => S₁
    | some T' => whileLoopExec tris fuel (S₁ ∪ T')

private lemma whileLoopExec_closure {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (tris : List (Finset V)) (htris : ∀ T, T ∈ tris ↔ G.IsNClique 3 T) :
    ∀ (fuel : ℕ) (S₁ : Finset V), Fintype.card V - S₁.card ≤ fuel →
      WhileTriangleClosure G S₁ (whileLoopExec tris fuel S₁)
  | 0, S₁, hfuel => by
    dsimp only [whileLoopExec]; refine ⟨⟨0, WhileTriangleSteps.refl S₁⟩, fun T' hcross ↦ ?_⟩
    have hlt := card_lt_card_union_of_isCrossingTriangle hcross
    have hle := Finset.card_le_univ (S₁ ∪ T'); omega
  | fuel + 1, S₁, hfuel => by
    unfold whileLoopExec
    cases hfind : tris.find? (fun T' ↦ decide (1 ≤ (T' ∩ S₁).card ∧ (T' ∩ S₁).card ≤ 2)) with
    | none =>
      refine ⟨⟨0, WhileTriangleSteps.refl S₁⟩, fun T' ⟨hT', hb1, hb2⟩ ↦ ?_⟩
      have hnone := List.find?_eq_none.mp hfind T' ((htris T').mpr hT')
      simp [hb1, hb2] at hnone
    | some T' =>
      have hpred := of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
      have hcross : IsCrossingTriangle G S₁ T' :=
        ⟨(htris T').mp (List.mem_of_find?_eq_some hfind), hpred.1, hpred.2⟩
      have hlt := card_lt_card_union_of_isCrossingTriangle hcross
      rcases whileLoopExec_closure tris htris fuel (S₁ ∪ T') (by omega) with ⟨⟨k, hst⟩, hterm⟩
      exact ⟨⟨k + 1, WhileTriangleSteps.step hcross hst⟩, hterm⟩

private noncomputable def allTrianglesList (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : List (Finset V) :=
  ((Finset.univ.powersetCard 3).filter (fun T ↦ G.IsNClique 3 T)).toList

private lemma mem_allTrianglesList_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V) : T ∈ allTrianglesList G ↔ G.IsNClique 3 T := by
  simp only [allTrianglesList, Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.card_eq, h⟩⟩

/-- Deterministic solver for $\Delta$-convex $2$-partition on an arbitrary finite simple graph. -/
noncomputable def convexTwoPartition (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Option (Finset V × Finset V) :=
  match allTrianglesList G with
  | [] =>
    match (Finset.univ : Finset V).toList with
    | [] => none
    | v :: _ => some ({v}, Finset.univ \ {v})
  | T :: rest =>
    let S₁ := whileLoopExec (T :: rest) (Fintype.card V) T
    if S₁ ≠ Finset.univ then some (S₁, Finset.univ \ S₁) else none

/-- For every finite simple graph of order at least `2`, `convexTwoPartition G` produces a valid
execution of `ConvexTwoPartitionSpecRun G`. -/
theorem convexTwoPartition_specRun {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    ConvexTwoPartitionSpecRun G (convexTwoPartition G) := by
  unfold convexTwoPartition
  cases hlist : allTrianglesList G with
  | nil =>
    have hno : ∀ T : Finset V, ¬ G.IsNClique 3 T := fun T hT ↦ by
      have hm := (mem_allTrianglesList_iff T).mpr hT; rw [hlist] at hm; exact List.not_mem_nil hm
    cases hv : (Finset.univ : Finset V).toList with
    | nil =>
      have hlen := congrArg List.length hv
      simp only [Finset.length_toList, Finset.card_univ, List.length_nil] at hlen; omega
    | cons v _ => exact ConvexTwoPartitionSpecRun.no_triangles hno v
  | cons T rest =>
    have htris : ∀ T' : Finset V, T' ∈ T :: rest ↔ G.IsNClique 3 T' := fun T' ↦ by
      rw [← hlist]; exact mem_allTrianglesList_iff T'
    have hT : G.IsNClique 3 T := (htris T).mp List.mem_cons_self
    have hcl : WhileTriangleClosure G T (whileLoopExec (T :: rest) (Fintype.card V) T) :=
      whileLoopExec_closure (T :: rest) htris (Fintype.card V) T (Nat.sub_le _ _)
    dsimp only; split_ifs with hne
    · exact ConvexTwoPartitionSpecRun.found_partition hT hcl hne
    · push Not at hne; exact ConvexTwoPartitionSpecRun.no_partition hT hcl hne

end AlgorithmSemantics

/-! ### Section 2: Correctness of the Worklist Solver -/

section Correctness

variable {V : Type*}

private lemma isDeltaConvexPartition_pair_iff {G : SimpleGraph V} {A B : Set V} :
    IsDeltaConvexPartition G 2 ![A, B] ↔
      IsDeltaConvex G A ∧ IsDeltaConvex G B ∧ A.Nonempty ∧ B.Nonempty ∧
        Disjoint A B ∧ A ∪ B = Set.univ := by
  rw [isDeltaConvexPartition_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨⟨hcA, hcB⟩, ⟨hnA, hnB⟩, hdisj, huniv⟩ ↦
      ⟨hcA, hcB, hnA, hnB, hdisj (by decide : (0 : Fin 2) ≠ 1), ?_⟩,
    fun ⟨hcA, hcB, hnA, hnB, hdisj, huniv⟩ ↦ ⟨⟨hcA, hcB⟩, ⟨hnA, hnB⟩, ?_, ?_⟩⟩
  · rw [← huniv]; ext x; simp [Fin.exists_fin_two]
  · intro i j hij; rw [Function.onFun]; fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  · rw [← huniv]; ext x; simp [Fin.exists_fin_two]

/-- In a triangle-free simple graph, every vertex subset is $\Delta$-convex. -/
theorem isDeltaConvex_of_forall_not_is3Clique {G : SimpleGraph V}
    (hno : ∀ T : Finset V, ¬ G.IsNClique 3 T) (S : Set V) : IsDeltaConvex G S := by
  classical
  rw [isDeltaConvex_iff_forall_triangle]
  exact fun u v w _ _ huv huw hvw ↦
    False.elim (hno {u, v, w} (G.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩))

/-- Loop-termination characterization: for a nonempty `S₁ : Finset V` admitting no crossing
triangles in `G`, `(S₁, V \ S₁)` forms a $\Delta$-convex `2`-partition if and only if
`S₁ ≠ Finset.univ`. -/
theorem isDeltaConvexPartition_pair_iff_ne_univ {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {S₁ : Finset V} (hne : S₁.Nonempty) (hterm : ∀ T' : Finset V, ¬ IsCrossingTriangle G S₁ T') :
    S₁ ≠ Finset.univ ↔ IsDeltaConvexPartition G 2 ![(S₁ : Set V), ↑(Finset.univ \ S₁)] := by
  rw [isDeltaConvexPartition_pair_iff]; constructor
  · intro hne_univ
    have hcomp_ne : (Finset.univ \ S₁).Nonempty := by
      rcases Finset.not_subset.mp (fun h ↦ hne_univ (Finset.eq_univ_iff_forall.mpr
        fun x ↦ h (Finset.mem_univ x))) with ⟨x, hxU, hxS⟩
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩
    refine ⟨?_, ?_, by exact_mod_cast hne, by exact_mod_cast hcomp_ne, ?_, ?_⟩
    · rw [isDeltaConvex_iff_forall_triangle]; intro u v w hu hv huv huw hvw; by_contra hw
      exact hterm {u, v, w} (isCrossingTriangle_iff_nonempty_not_subset.mpr
        ⟨G.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩,
          ⟨u, Finset.mem_inter.mpr ⟨by simp, hu⟩⟩, fun hs ↦ hw (hs (by simp))⟩)
    · rw [isDeltaConvex_iff_forall_triangle]; intro u v w hu hv huv huw hvw
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv ⊢
      exact fun hw ↦ hterm {u, v, w} (isCrossingTriangle_iff_nonempty_not_subset.mpr
        ⟨G.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩,
          ⟨w, Finset.mem_inter.mpr ⟨by simp, hw⟩⟩, fun hs ↦ hu (hs (by simp))⟩)
    · exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 hx1
    · ext x; simp
  · rintro ⟨-, -, -, ⟨x, hx⟩, -, -⟩ rfl; simp at hx

/-- In any $\Delta$-convex `2`-partition `U_fam` of `G`, every triangle `T` of `G` is contained
entirely in one of the two parts `U_fam 0` or `U_fam 1`. -/
theorem exists_part_superset_of_is3Clique {G : SimpleGraph V} {U_fam : Fin 2 → Set V}
    (hpart : IsDeltaConvexPartition G 2 U_fam) {T : Finset V} (hT : G.IsNClique 3 T) :
    ∃ i : Fin 2, (T : Set V) ⊆ U_fam i := by
  classical
  rcases isDeltaConvexPartition_iff.mp hpart with ⟨hconv, -, -, huniv⟩
  rcases G.is3Clique_iff.mp hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hmem : ∀ v : V, v ∈ U_fam 0 ∨ v ∈ U_fam 1 := fun v ↦ by
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ v) with ⟨i, hi⟩
    fin_cases i <;> [exact Or.inl hi; exact Or.inr hi]
  have hcl : ∀ (i : Fin 2) {x y z : V}, x ∈ U_fam i → y ∈ U_fam i →
      G.Adj x y → G.Adj x z → G.Adj y z → z ∈ U_fam i :=
    fun i _ _ _ hx hy hxy hxz hyz ↦
      isDeltaConvex_iff_forall_triangle.mp (hconv i) hx hy hxy hxz hyz
  have hset : ∀ (i : Fin 2), a ∈ U_fam i → b ∈ U_fam i → c ∈ U_fam i →
      (({a, b, c} : Finset V) : Set V) ⊆ U_fam i := fun i ha hb hc w hw ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  rcases hmem a with ha0 | ha1 <;> rcases hmem b with hb0 | hb1 <;> rcases hmem c with hc0 | hc1
  · exact ⟨0, hset 0 ha0 hb0 hc0⟩
  · exact ⟨0, hset 0 ha0 hb0 (hcl 0 ha0 hb0 hab hac hbc)⟩
  · exact ⟨0, hset 0 ha0 (hcl 0 ha0 hc0 hac hab hbc.symm) hc0⟩
  · exact ⟨1, hset 1 (hcl 1 hb1 hc1 hbc hab.symm hac.symm) hb1 hc1⟩
  · exact ⟨0, hset 0 (hcl 0 hb0 hc0 hbc hab.symm hac.symm) hb0 hc0⟩
  · exact ⟨1, hset 1 ha1 (hcl 1 ha1 hc1 hac hab hbc.symm) hc1⟩
  · exact ⟨1, hset 1 ha1 hb1 (hcl 1 ha1 hb1 hab hac hbc)⟩
  · exact ⟨1, hset 1 ha1 hb1 hc1⟩

private lemma subset_part_of_whileTriangleSteps {G : SimpleGraph V} [DecidableEq V]
    {U_fam : Fin 2 → Set V} (hpart : IsDeltaConvexPartition G 2 U_fam) {i : Fin 2}
    {k : ℕ} {S₁ S₂ : Finset V} (hsteps : WhileTriangleSteps G k S₁ S₂)
    (hsub : (S₁ : Set V) ⊆ U_fam i) : (S₂ : Set V) ⊆ U_fam i := by
  induction hsteps with
  | refl => exact hsub
  | step hcross _ ih =>
    rcases isCrossingTriangle_iff_nonempty_not_subset.mp hcross with ⟨hT', ⟨x, hx⟩, -⟩
    rcases exists_part_superset_of_is3Clique hpart hT' with ⟨j, hTj⟩
    have hji : j = i := Classical.byContradiction fun hne ↦
      Set.disjoint_left.mp ((isDeltaConvexPartition_iff.mp hpart).2.2.1 hne)
        (hTj (Finset.mem_inter.mp hx).1) (hsub (Finset.mem_inter.mp hx).2)
    subst hji; apply ih; rw [Finset.coe_union]; exact Set.union_subset hsub hTj

/-- Choice-independence of the triangle-merging loop: for ANY initial triangle `T` of `G` and ANY
terminating loop output `S₁` (`WhileTriangleClosure G T S₁`), `S₁ ≠ Finset.univ` holds if and only
if `G` admits a $\Delta$-convex `2`-partition. -/
theorem ne_univ_iff_exists_isDeltaConvexPartition_of_whileTriangleClosure {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] {T S₁ : Finset V} (hT : G.IsNClique 3 T)
    (hcl : WhileTriangleClosure G T S₁) :
    S₁ ≠ Finset.univ ↔ ∃ U_fam : Fin 2 → Set V, IsDeltaConvexPartition G 2 U_fam := by
  rcases hcl with ⟨⟨k, hsteps⟩, hterm⟩
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hT.card_eq]; omega)
  have hS₁ne : S₁.Nonempty := hTne.mono hsteps.subset_and_card.1
  refine ⟨fun hne ↦ ⟨_, (isDeltaConvexPartition_pair_iff_ne_univ hS₁ne hterm).mp hne⟩, ?_⟩
  rintro ⟨U_fam, hpart⟩
  rcases exists_part_superset_of_is3Clique hpart hT with ⟨i, hTi⟩
  have hsub := subset_part_of_whileTriangleSteps hpart hsteps hTi
  let j : Fin 2 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  rcases (isDeltaConvexPartition_iff.mp hpart).2.1 j with ⟨y, hy⟩
  exact fun huniv ↦ Set.disjoint_left.mp ((isDeltaConvexPartition_iff.mp hpart).2.2.1 hji) hy
    (hsub (by simp [huniv]))

/-- Soundness of every `some (S₁, S₂)` run of `ConvexTwoPartitionSpecRun` on graphs of order at
least `2`. -/
theorem convexTwoPartitionSpecRun_some_imp {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) {S₁ S₂ : Finset V}
    (hrun : ConvexTwoPartitionSpecRun G (some (S₁, S₂))) :
    S₂ = Finset.univ \ S₁ ∧ IsDeltaConvexPartition G 2 ![(S₁ : Set V), (S₂ : Set V)] := by
  cases hrun with
  | no_triangles hno v =>
    refine ⟨rfl, isDeltaConvexPartition_pair_iff.mpr ?_⟩; rw [Finset.coe_singleton]
    refine ⟨isDeltaConvex_singleton G v, isDeltaConvex_of_forall_not_is3Clique hno _,
      Set.singleton_nonempty v, ?_, ?_, ?_⟩
    · have hlt : ({v} : Finset V).card < (Finset.univ : Finset V).card := by simp; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, hwU, hwv⟩
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwU, hwv⟩)⟩
    · exact Set.disjoint_left.mpr fun _ hxv hx2 ↦
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_singleton.mpr hxv)
    · ext x; by_cases hx : x = v <;> simp [hx]
  | found_partition hT hloop hne =>
    have hTne := Finset.card_pos.mp (by rw [hT.card_eq]; omega)
    have hS₁ne := hTne.mono (Classical.choose_spec hloop.1).subset_and_card.1
    exact ⟨rfl, (isDeltaConvexPartition_pair_iff_ne_univ hS₁ne hloop.2).mp hne⟩

/-- Completeness/refutation characterization of `ConvexTwoPartitionSpecRun G none`: on graphs of
order at least `2`, a valid run returns `none` if and only if `G` admits no $\Delta$-convex
`2`-partition. -/
theorem convexTwoPartitionSpecRun_none_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) :
    ConvexTwoPartitionSpecRun G none ↔
      ¬ ∃ U_fam : Fin 2 → Set V, IsDeltaConvexPartition G 2 U_fam := by
  refine ⟨fun hrun hex ↦ ?_, fun hnot ↦ ?_⟩
  · cases hrun with
    | no_partition hT hloop huniv =>
      exact ((ne_univ_iff_exists_isDeltaConvexPartition_of_whileTriangleClosure hT hloop).mpr hex)
        huniv
  · classical
    have hexT : ∃ T : Finset V, G.IsNClique 3 T := by
      by_contra hno; push Not at hno
      rcases Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V) with ⟨v⟩
      exact hnot ⟨_, (convexTwoPartitionSpecRun_some_imp hcard
        (ConvexTwoPartitionSpecRun.no_triangles hno v)).2⟩
    rcases hexT with ⟨T, hT⟩
    let S₁ := whileLoopExec (allTrianglesList G) (Fintype.card V) T
    have hcl : WhileTriangleClosure G T S₁ :=
      whileLoopExec_closure (allTrianglesList G) mem_allTrianglesList_iff
        (Fintype.card V) T (Nat.sub_le _ _)
    have huniv : S₁ = Finset.univ := Classical.byContradiction fun hne ↦
      hnot ((ne_univ_iff_exists_isDeltaConvexPartition_of_whileTriangleClosure hT hcl).mp hne)
    exact ConvexTwoPartitionSpecRun.no_partition hT hcl huniv

/-- Whenever `convexTwoPartition G = some (S₁, S₂)` on a finite graph of order at least `2`,
`![↑S₁, ↑S₂]` is a $\Delta$-convex `2`-partition of `G` with `S₂ = Finset.univ \ S₁`. -/
theorem convexTwoPartition_eq_some_imp {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) {S₁ S₂ : Finset V}
    (heq : convexTwoPartition G = some (S₁, S₂)) :
    S₂ = Finset.univ \ S₁ ∧ IsDeltaConvexPartition G 2 ![(S₁ : Set V), (S₂ : Set V)] := by
  have hrun := convexTwoPartition_specRun (G := G) hcard
  rw [heq] at hrun; exact convexTwoPartitionSpecRun_some_imp hcard hrun

/-- On a finite graph of order at least `2`, `convexTwoPartition G = none` if and only if `G` has
no $\Delta$-convex `2`-partition. -/
theorem convexTwoPartition_eq_none_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    convexTwoPartition G = none ↔
      ¬ ∃ U_fam : Fin 2 → Set V, IsDeltaConvexPartition G 2 U_fam := by
  refine ⟨fun heq ↦ ?_, fun hnot ↦ ?_⟩
  · have hrun := convexTwoPartition_specRun (G := G) hcard
    rw [heq] at hrun; exact (convexTwoPartitionSpecRun_none_iff hcard).mp hrun
  · cases hout : convexTwoPartition G with
    | none => rfl
    | some _ => exact False.elim (hnot ⟨_, (convexTwoPartition_eq_some_imp hcard hout).2⟩)

/-- On a finite graph of order at least `2`, `(convexTwoPartition G).isSome = true` if and only if
`G` admits a $\Delta$-convex `2`-partition. -/
theorem convexTwoPartition_isSome_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    (convexTwoPartition G).isSome = true ↔
      ∃ U_fam : Fin 2 → Set V, IsDeltaConvexPartition G 2 U_fam := by
  cases hout : convexTwoPartition G with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact (convexTwoPartition_eq_none_iff hcard).mp hout
  | some p =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨_, (convexTwoPartition_eq_some_imp hcard hout).2⟩

/-- On a finite graph of order at least `2`, `(convexTwoPartition G).isSome = true` if and only if
`deltaPartitionNum G = 2`. -/
theorem convexTwoPartition_isSome_iff_deltaPartitionNum_eq_two {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    (convexTwoPartition G).isSome = true ↔ deltaPartitionNum G = 2 := by
  rw [convexTwoPartition_isSome_iff hcard]
  have hncard : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  refine ⟨fun ⟨U_fam, hpart⟩ ↦
    le_antisymm (hpart.deltaPartitionNum_le le_rfl)
      (two_le_deltaPartitionNum G hncard), fun h ↦ ?_⟩
  have hex := exists_isDeltaConvexPartition_deltaPartitionNum G hncard
  rw [h] at hex; exact hex.2

end Correctness

/-! ### Section 3: Genuine $O(n^3)$-Step Worklist Algorithm and $\mathrm{P}$-Membership -/

section CubicComplexity

private def allFinPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun b ↦ (List.finRange n).map fun c ↦ (b, c)

private lemma length_allFinPairs (n : ℕ) : (allFinPairs n).length = n * n := by
  unfold allFinPairs
  rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ n) (fun _ _ ↦ by simp),
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

private lemma mem_allFinPairs {n : ℕ} (b c : Fin n) : (b, c) ∈ allFinPairs n := by
  simp [allFinPairs]

private def scanPairsForVertex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) : List (Fin n × Fin n) → List (Fin n × Fin n) → ℕ → List (Fin n × Fin n) × ℕ
  | [], acc, st => (acc, st)
  | (b, c) :: ps, acc, st =>
    if decide (G.Adj a b) && decide (G.Adj a c) && decide (G.Adj b c) then
      scanPairsForVertex G a ps ((b, c) :: acc) (st + 1)
    else scanPairsForVertex G a ps acc (st + 1)

private lemma scanPairsForVertex_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) : ∀ (ps acc : List (Fin n × Fin n)) (st : ℕ),
    let res := scanPairsForVertex G a ps acc st
    res.2 = st + ps.length ∧ res.1.length ≤ acc.length + ps.length ∧
      ∀ b c : Fin n, (b, c) ∈ res.1 ↔
        (b, c) ∈ acc ∨ ((b, c) ∈ ps ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
  | [], acc, st => by simp [scanPairsForVertex]
  | (b, c) :: ps, acc, st => by
    dsimp only [scanPairsForVertex]
    by_cases hadj : G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · have hcond : (decide (G.Adj a b) && decide (G.Adj a c) && decide (G.Adj b c)) = true := by
        simp [hadj.1, hadj.2.1, hadj.2.2]
      simp only [hcond, ↓reduceIte]
      rcases scanPairsForVertex_spec G a ps ((b, c) :: acc) (st + 1) with ⟨hst, hlen, hmem⟩
      refine ⟨by simp only [List.length_cons] at hst ⊢; omega,
        by simp only [List.length_cons] at hlen ⊢; omega, fun y z ↦ ?_⟩
      rw [hmem]; simp only [List.mem_cons]; refine ⟨?_, ?_⟩
      · rintro ((heq | ha) | ⟨hps, h⟩)
        · cases heq; exact Or.inr ⟨Or.inl rfl, hadj⟩
        · exact Or.inl ha
        · exact Or.inr ⟨Or.inr hps, h⟩
      · rintro (ha | ⟨heq | hps, h⟩)
        · exact Or.inl (Or.inr ha)
        · exact Or.inl (Or.inl heq)
        · exact Or.inr ⟨hps, h⟩
    · have hcond : (decide (G.Adj a b) && decide (G.Adj a c) && decide (G.Adj b c)) = false := by
        simpa [Bool.and_eq_true, and_assoc] using hadj
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rcases scanPairsForVertex_spec G a ps acc (st + 1) with ⟨hst, hlen, hmem⟩
      refine ⟨by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega, fun y z ↦ ?_⟩
      rw [hmem]; simp only [List.mem_cons]
      refine or_congr_right ⟨fun ⟨hps, h⟩ ↦ ⟨Or.inr hps, h⟩, fun ⟨ h0, h⟩ ↦ ?_⟩
      rcases h0 with heq | hps
      · cases heq; exact False.elim (hadj h)
      · exact ⟨hps, h⟩

private def buildIncidence {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (allPs : List (Fin n × Fin n)) : List (Fin n) → Option (Fin n × Fin n × Fin n) →
      List (Fin n × List (Fin n × Fin n)) → ℕ →
      Option (Fin n × Fin n × Fin n) × List (Fin n × List (Fin n × Fin n)) × ℕ
  | [], ft, acc, st => (ft, acc, st)
  | a :: as, ft, acc, st =>
    let pRes := scanPairsForVertex G a allPs [] (st + 1)
    let ft' := match ft, pRes.1 with
      | some t, _ => some t
      | none, (b, c) :: _ => some (a, b, c)
      | none, [] => none
    buildIncidence G allPs as ft' ((a, pRes.1) :: acc) pRes.2

private lemma buildIncidence_mem_acc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (allPs : List (Fin n × Fin n)) : ∀ (xs : List (Fin n)) (ft : Option (Fin n × Fin n × Fin n))
      (ac : List (Fin n × List (Fin n × Fin n))) (st : ℕ) (q : Fin n × List (Fin n × Fin n)),
      q ∈ ac → q ∈ (buildIncidence G allPs xs ft ac st).2.1
  | [], _, _, _, _, hq => hq
  | _ :: xs, _, _, _, q, hq =>
    buildIncidence_mem_acc G allPs xs _ _ _ q (List.mem_cons_of_mem _ hq)

private lemma buildIncidence_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (as : List (Fin n)) (ft : Option (Fin n × Fin n × Fin n))
      (acc : List (Fin n × List (Fin n × Fin n))) (st : ℕ),
    let res := buildIncidence G (allFinPairs n) as ft acc st
    res.2.2 = st + as.length * (n * n + 1) ∧ res.2.1.length = acc.length + as.length ∧
      (∀ q ∈ res.2.1, q ∈ acc ∨
        (q.2.length ≤ n * n ∧
          ∀ b c : Fin n, (b, c) ∈ q.2 ↔ G.Adj q.1 b ∧ G.Adj q.1 c ∧ G.Adj b c)) ∧
      (∀ a ∈ as, ∃ pairs, (a, pairs) ∈ res.2.1) ∧
      (∀ t, res.1 = some t →
        ft = some t ∨ (G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)) ∧
      (res.1 = none →
        ft = none ∧ ∀ a ∈ as, ∀ b c : Fin n, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
  | [], ft, acc, st => by
    dsimp only [buildIncidence]
    refine ⟨by simp, by simp, fun _ hq ↦ Or.inl hq, ?_, fun _ ht ↦ Or.inl ht, fun hn ↦ ⟨hn, ?_⟩⟩
    · intro _ hm; cases hm
    · intro _ hm; cases hm
  | a :: as, ft, acc, st => by
    dsimp only [buildIncidence]
    set pRes := scanPairsForVertex G a (allFinPairs n) [] (st + 1)
    rcases scanPairsForVertex_spec G a (allFinPairs n) [] (st + 1) with ⟨hst1, hlen1, hmem1⟩
    rw [length_allFinPairs] at hst1; rw [length_allFinPairs, List.length_nil, zero_add] at hlen1
    have hp_iff : ∀ b c : Fin n, (b, c) ∈ pRes.1 ↔ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c :=
      fun b c ↦ by rw [hmem1]; simp [mem_allFinPairs]
    let ft' : Option (Fin n × Fin n × Fin n) := match ft, pRes.1 with
      | some t, _ => some t | none, (b, c) :: _ => some (a, b, c) | none, [] => none
    rcases buildIncidence_spec G as ft' ((a, pRes.1) :: acc) pRes.2 with
      ⟨hst2, hlen2, hmem2, hex2, hsome2, hnone2⟩
    refine ⟨by dsimp only [pRes] at *; rw [hst2, hst1, List.length_cons]; ring,
      by rw [hlen2, List.length_cons, List.length_cons]; omega,
      fun q hq ↦ ?_, fun a' ha' ↦ ?_, fun t ht ↦ ?_, fun hn ↦ ?_⟩
    · rcases hmem2 q hq with hacc | hnew
      · rcases List.mem_cons.mp hacc with rfl | hacc'
        · exact Or.inr ⟨hlen1, hp_iff⟩
        · exact Or.inl hacc'
      · exact Or.inr hnew
    · rcases List.mem_cons.mp ha' with heq | ha''
      · subst heq; exact ⟨pRes.1, buildIncidence_mem_acc G (allFinPairs n) as ft'
          ((a', pRes.1) :: acc) pRes.2 _ List.mem_cons_self⟩
      · exact hex2 a' ha''
    · rcases hsome2 t ht with hft' | hadj
      · cases ft with
        | some _ => exact Or.inl hft'
        | none =>
          cases hp : pRes.1 with
          | nil => simp [ft', hp] at hft'
          | cons bc _ =>
            rcases bc with ⟨b, c⟩; simp only [ft', hp, Option.some.injEq] at hft'; subst hft'
            exact Or.inr ((hp_iff b c).mp (hp ▸ List.mem_cons_self))
      · exact Or.inr hadj
    · rcases hnone2 hn with ⟨hft', hall2⟩
      have hft_nil : ft = none ∧ pRes.1 = [] := by
        cases ft with
        | some _ => simp [ft'] at hft'
        | none =>
          cases hp : pRes.1 with
          | nil => exact ⟨rfl, rfl⟩
          | cons bc _ => rcases bc with ⟨_, _⟩; simp [ft', hp] at hft'
      refine ⟨hft_nil.1, fun a' ha' b c ↦ ?_⟩
      rcases List.mem_cons.mp ha' with heq | ha''
      · subst heq; intro hadj
        have hm := (hp_iff b c).mpr hadj; rw [hft_nil.2] at hm; exact List.not_mem_nil hm
      · exact hall2 a' ha'' b c

private def lookupInc {n : ℕ} (u : Fin n) :
    List (Fin n × List (Fin n × Fin n)) → ℕ → List (Fin n × Fin n) × ℕ
  | [], st => ([], st + 1)
  | (a, pairs) :: rest, st => if u = a then (pairs, st + 1) else lookupInc u rest (st + 1)

private lemma lookupInc_spec {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ∀ (incAssoc : List (Fin n × List (Fin n × Fin n))) (st : ℕ),
    (∀ q ∈ incAssoc, q.2.length ≤ n * n ∧
      ∀ b c : Fin n, (b, c) ∈ q.2 ↔ G.Adj q.1 b ∧ G.Adj q.1 c ∧ G.Adj b c) →
    (∃ pairs, (u, pairs) ∈ incAssoc) →
    let res := lookupInc u incAssoc st
    res.2 ≤ st + incAssoc.length + 1 ∧ st ≤ res.2 ∧ res.1.length ≤ n * n ∧
      ∀ b c : Fin n, (b, c) ∈ res.1 ↔ G.Adj u b ∧ G.Adj u c ∧ G.Adj b c
  | [], _, _, ⟨_, hm⟩ => nomatch hm
  | (a, pairs) :: rest, st, hvalid, ⟨p₀, hm⟩ => by
    dsimp only [lookupInc]
    by_cases hua : u = a
    · subst hua; simp only [↓reduceIte, List.length_cons]
      have hv := hvalid (u, pairs) List.mem_cons_self; exact ⟨by omega, by omega, hv.1, hv.2⟩
    · simp only [hua, ↓reduceIte, List.length_cons]
      have hex' : ∃ p, (u, p) ∈ rest := by
        rcases List.mem_cons.mp hm with heq | hm'
        · exact False.elim (hua (congrArg Prod.fst heq))
        · exact ⟨p₀, hm'⟩
      rcases lookupInc_spec G u rest (st + 1)
        (fun q hq ↦ hvalid q (List.mem_cons_of_mem _ hq)) hex' with ⟨hhi, hlo, hlen, hiff⟩
      exact ⟨by omega, by omega, hlen, hiff⟩

private def scanIncidentPairs {n : ℕ} (x : Fin n) :
    List (Fin n × Fin n) → Finset (Fin n) → List (Fin n) → ℕ → Finset (Fin n) × List (Fin n) × ℕ
  | [], inS, q, st => (inS, q, st)
  | (y, z) :: rest, inS, q, st =>
    if y ∈ inS ∧ z ∈ inS then scanIncidentPairs x rest inS q (st + 1)
    else
      let q1 := if y ∈ inS then q else y :: q; let inS1 := insert y inS
      let q2 := if z ∈ inS1 then q1 else z :: q1
      scanIncidentPairs x rest (insert z inS1) q2 (st + 1)

private lemma pushVertex_spec {n : ℕ} {expanded inS : Finset (Fin n)} {q : List (Fin n)}
    (v : Fin n) (hnd : q.Nodup) (hdj : Disjoint q.toFinset expanded)
    (hun : inS = q.toFinset ∪ expanded) :
    (if v ∈ inS then q else v :: q).Nodup ∧
      Disjoint (if v ∈ inS then q else v :: q).toFinset expanded ∧
      insert v inS = (if v ∈ inS then q else v :: q).toFinset ∪ expanded := by
  by_cases hv : v ∈ inS
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, Finset.insert_eq_of_mem hv]
    exact ⟨hnd, hdj, hun⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    have hvq : v ∉ q := fun h ↦ hv (hun ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    have hve : v ∉ expanded := fun h ↦ hv (hun ▸ Finset.mem_union_right _ h)
    refine ⟨List.nodup_cons.mpr ⟨hvq, hnd⟩,
      by rw [List.toFinset_cons, Finset.disjoint_insert_left]; exact ⟨hve, hdj⟩, ?_⟩
    ext w; simp only [Finset.mem_insert, List.toFinset_cons, Finset.mem_union, hun]; tauto

private lemma scanIncidentPairs_spec {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n)
    (expanded : Finset (Fin n)) :
    ∀ (pairs : List (Fin n × Fin n)) (inS : Finset (Fin n)) (q : List (Fin n)) (st : ℕ),
    (∀ y z, (y, z) ∈ pairs → G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) →
    x ∈ inS → q.Nodup → Disjoint q.toFinset expanded → inS = q.toFinset ∪ expanded →
    let res := scanIncidentPairs x pairs inS q st
    res.2.2 = st + pairs.length ∧ inS ⊆ res.1 ∧ res.2.1.Nodup ∧
      Disjoint res.2.1.toFinset expanded ∧ res.1 = res.2.1.toFinset ∪ expanded ∧
      (∃ k, WhileTriangleSteps G k inS res.1) ∧ ∀ y z, (y, z) ∈ pairs → y ∈ res.1 ∧ z ∈ res.1
  | [], inS, q, st, _, _, hnd, hdj, hun =>
    ⟨by simp [scanIncidentPairs], Finset.Subset.refl _, hnd, hdj, hun,
      ⟨0, WhileTriangleSteps.refl inS⟩, fun _ _ hm ↦ nomatch hm⟩
  | (y, z) :: rest, inS, q, st, hpairs, hxin, hnd, hdj, hun => by
    dsimp only [scanIncidentPairs]; have hyz := hpairs y z List.mem_cons_self
    have hrest : ∀ y' z', (y', z') ∈ rest → G.Adj x y' ∧ G.Adj x z' ∧ G.Adj y' z' :=
      fun y' z' hm ↦ hpairs y' z' (List.mem_cons_of_mem _ hm)
    by_cases hboth : y ∈ inS ∧ z ∈ inS
    · simp only [hboth, and_self, ↓reduceIte]
      rcases scanIncidentPairs_spec G x expanded rest inS q (st + 1) hrest hxin hnd hdj hun
        with ⟨hst, hsub, hnd', hdj', hun', hsteps, hall⟩
      refine ⟨by rw [hst, List.length_cons]; omega, hsub, hnd', hdj', hun', hsteps,
        fun y' z' hm ↦ ?_⟩
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨hsub hboth.1, hsub hboth.2⟩
      · exact hall y' z' hm'
    · simp only [hboth, ↓reduceIte]
      let q1 := if y ∈ inS then q else y :: q; let inS1 := insert y inS
      let q2 := if z ∈ inS1 then q1 else z :: q1; let inS2 := insert z inS1
      have h1 := pushVertex_spec y hnd hdj hun; have h2 := pushVertex_spec z h1.1 h1.2.1 h1.2.2
      have hcross : IsCrossingTriangle G inS {x, y, z} :=
        isCrossingTriangle_iff_nonempty_not_subset.mpr
          ⟨G.is3Clique_triple_iff.mpr ⟨hyz.1, hyz.2.1, hyz.2.2⟩,
            ⟨x, Finset.mem_inter.mpr ⟨by simp, hxin⟩⟩,
            fun hsub ↦ hboth ⟨hsub (by simp), hsub (by simp)⟩⟩
      have hun_eq : inS ∪ {x, y, z} = inS2 := by
        ext w; simp only [inS2, inS1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases hw : w = x; · subst hw; tauto
        · tauto
      have hx2 : x ∈ inS2 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxin)
      rcases scanIncidentPairs_spec G x expanded rest inS2 q2 (st + 1) hrest hx2
        h2.1 h2.2.1 h2.2.2 with ⟨hst, hsub2, hnd', hdj', hun', ⟨k, hsteps⟩, hall⟩
      let outSet := (scanIncidentPairs x rest inS2 q2 (st + 1)).1
      have hsteps1 : WhileTriangleSteps G k inS2 outSet := hsteps; rw [← hun_eq] at hsteps1
      have hsub_all : inS ⊆ outSet :=
        (Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans hsub2)
      refine ⟨by dsimp only [inS2, inS1, q2, q1] at hst; rw [hst, List.length_cons]; omega,
        hsub_all, hnd', hdj', hun', ⟨k + 1, WhileTriangleSteps.step hcross hsteps1⟩,
        fun y' z' hm ↦ ?_⟩
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨hsub2 (Finset.mem_insert_of_mem (Finset.mem_insert_self y inS)),
          hsub2 (Finset.mem_insert_self z inS1)⟩
      · exact hall y' z' hm'

private lemma no_crossing_of_all_expanded {n : ℕ} {G : SimpleGraph (Fin n)} {inS : Finset (Fin n)}
    (hexp : ∀ u ∈ inS, ∀ b c : Fin n, G.Adj u b → G.Adj u c → G.Adj b c → b ∈ inS ∧ c ∈ inS) :
    ∀ T' : Finset (Fin n), ¬ IsCrossingTriangle G inS T' := by
  intro T' hcross
  rcases isCrossingTriangle_iff_nonempty_not_subset.mp hcross with ⟨hT', ⟨u, hu⟩, hnot⟩
  rcases G.is3Clique_iff.mp hT' with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hu_in : u ∈ inS := (Finset.mem_inter.mp hu).2
  have hu_abc : u = a ∨ u = b ∨ u = c := by simpa using (Finset.mem_inter.mp hu).1
  apply hnot; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hu_abc with rfl | rfl | rfl
  · have h := hexp u hu_in b c hab hac hbc
    rcases hw with rfl | rfl | rfl <;> [exact hu_in; exact h.1; exact h.2]
  · have h := hexp u hu_in a c hab.symm hbc hac
    rcases hw with rfl | rfl | rfl <;> [exact h.1; exact hu_in; exact h.2]
  · have h := hexp u hu_in a b hac.symm hbc.symm hab
    rcases hw with rfl | rfl | rfl <;> [exact h.1; exact h.2; exact hu_in]

private def propagateWorklist {n : ℕ} (incAssoc : List (Fin n × List (Fin n × Fin n))) :
    ℕ → Finset (Fin n) → List (Fin n) → ℕ → Finset (Fin n) × ℕ
  | 0, inS, _, st => (inS, st + 1)
  | _ + 1, inS, [], st => (inS, st + 1)
  | fuel + 1, inS, x :: q, st =>
    let lres := lookupInc x incAssoc (st + 1)
    let sres := scanIncidentPairs x lres.1 inS q lres.2
    propagateWorklist incAssoc fuel sres.1 sres.2.1 sres.2.2

private lemma propagateWorklist_spec {n : ℕ} (G : SimpleGraph (Fin n))
    (incAssoc : List (Fin n × List (Fin n × Fin n))) (hinc_len : incAssoc.length = n)
    (hinc_valid : ∀ q ∈ incAssoc, q.2.length ≤ n * n ∧
      ∀ b c : Fin n, (b, c) ∈ q.2 ↔ G.Adj q.1 b ∧ G.Adj q.1 c ∧ G.Adj b c)
    (hinc_ex : ∀ u : Fin n, ∃ pairs, (u, pairs) ∈ incAssoc) :
    ∀ (fuel : ℕ) (expanded inS : Finset (Fin n)) (q : List (Fin n)) (st : ℕ),
    q.Nodup → Disjoint q.toFinset expanded → inS = q.toFinset ∪ expanded →
    n - expanded.card ≤ fuel →
    (∀ u ∈ expanded, ∀ b c : Fin n, G.Adj u b → G.Adj u c → G.Adj b c → b ∈ inS ∧ c ∈ inS) →
    let res := propagateWorklist incAssoc fuel inS q st
    st ≤ res.2 ∧ res.2 ≤ st + fuel * (n * n + n + 2) + 1 ∧ WhileTriangleClosure G inS res.1
  | 0, expanded, inS, q, st, _, hdisj, hunion, hfuel, hexp => by
    cases q with
    | nil =>
      have hinS : inS = expanded := by simpa using hunion
      exact ⟨by simp [propagateWorklist], by simp [propagateWorklist],
        ⟨⟨0, WhileTriangleSteps.refl inS⟩, no_crossing_of_all_expanded (hinS ▸ hexp)⟩⟩
    | cons x _ =>
      have hxe : x ∉ expanded :=
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr List.mem_cons_self)
      have hcard : (insert x expanded).card ≤ n := by
        simpa [Finset.card_fin] using Finset.card_le_univ (insert x expanded)
      rw [Finset.card_insert_of_notMem hxe] at hcard; omega
  | fuel + 1, expanded, inS, [], st, _, _, hunion, _, hexp => by
    have hinS : inS = expanded := by simpa using hunion
    exact ⟨by simp [propagateWorklist], by simp [propagateWorklist],
      ⟨⟨0, WhileTriangleSteps.refl inS⟩, no_crossing_of_all_expanded (hinS ▸ hexp)⟩⟩
  | fuel + 1, expanded, inS, x :: q, st, hnodup, hdisj, hunion, hfuel, hexp => by
    dsimp only [propagateWorklist]; set lres := lookupInc x incAssoc (st + 1)
    rcases lookupInc_spec G x incAssoc (st + 1) hinc_valid (hinc_ex x) with
      ⟨hlk_hi, hlk_lo, hlk_len, hlk_iff⟩
    rw [hinc_len] at hlk_hi
    have hxin : x ∈ inS :=
      hunion ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)
    have hxe : x ∉ expanded :=
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr List.mem_cons_self)
    have hq_nd : q.Nodup := (List.nodup_cons.mp hnodup).2
    have hxq : x ∉ q := (List.nodup_cons.mp hnodup).1
    let exp' := insert x expanded
    have hq_disj : Disjoint q.toFinset exp' := by
      rw [Finset.disjoint_insert_right]
      exact ⟨List.mem_toFinset.not.mpr hxq, hdisj.mono_left fun w hw ↦
        List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hw))⟩
    have hunion' : inS = q.toFinset ∪ exp' := by
      ext w; simp only [exp', hunion, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    set sres := scanIncidentPairs x lres.1 inS q lres.2
    rcases scanIncidentPairs_spec G x exp' lres.1 inS q lres.2
      (fun y z hm ↦ (hlk_iff y z).mp hm) hxin hq_nd hq_disj hunion' with
      ⟨hsc_st, hsc_sub, hsc_nd, hsc_dj, hsc_un, ⟨k1, hsc_steps⟩, hsc_all⟩
    have hcard_exp : exp'.card = expanded.card + 1 := Finset.card_insert_of_notMem hxe
    have hcard_le : exp'.card ≤ n := by simpa [Finset.card_fin] using Finset.card_le_univ exp'
    have hexp' : ∀ u ∈ exp', ∀ b c : Fin n, G.Adj u b → G.Adj u c → G.Adj b c →
        b ∈ sres.1 ∧ c ∈ sres.1 := fun u hu b c hub huc hbc ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu_old
      · exact hsc_all b c ((hlk_iff b c).mpr ⟨hub, huc, hbc⟩)
      · have hold := hexp u hu_old b c hub huc hbc; exact ⟨hsc_sub hold.1, hsc_sub hold.2⟩
    rcases propagateWorklist_spec G incAssoc hinc_len hinc_valid hinc_ex fuel exp'
      sres.1 sres.2.1 sres.2.2 hsc_nd hsc_dj hsc_un (by omega) hexp' with
      ⟨hp_lo, hp_hi, ⟨⟨k2, hp_steps⟩, hp_term⟩⟩
    have hmul : (fuel + 1) * (n * n + n + 2) = n * n + n + 2 + fuel * (n * n + n + 2) := by ring
    dsimp only [lres, sres] at *
    exact ⟨by omega, by omega, ⟨⟨k1 + k2, hsc_steps.trans hp_steps⟩, hp_term⟩⟩

private def complementWithSteps {n : ℕ} (S₁ : Finset (Fin n)) :
    List (Fin n) → Finset (Fin n) → ℕ → Finset (Fin n) × ℕ
  | [], acc, st => (acc, st + 1)
  | v :: vs, acc, st =>
    if v ∈ S₁ then complementWithSteps S₁ vs acc (st + 1)
    else complementWithSteps S₁ vs (insert v acc) (st + 1)

private lemma complementWithSteps_spec {n : ℕ} (S₁ : Finset (Fin n)) :
    ∀ (vs : List (Fin n)) (acc : Finset (Fin n)) (st : ℕ),
    let res := complementWithSteps S₁ vs acc st
    res.2 = st + vs.length + 1 ∧ ∀ w : Fin n, w ∈ res.1 ↔ w ∈ acc ∨ (w ∈ vs ∧ w ∉ S₁)
  | [], acc, st => by simp [complementWithSteps]
  | v :: vs, acc, st => by
    dsimp only [complementWithSteps]
    by_cases hv : v ∈ S₁
    · simp only [hv, ↓reduceIte]
      rcases complementWithSteps_spec S₁ vs acc (st + 1) with ⟨hst, hmem⟩
      refine ⟨by simp only [List.length_cons]; omega, fun w ↦ ?_⟩
      rw [hmem]; simp only [List.mem_cons]
      exact or_congr_right ⟨fun ⟨hwv, hwn⟩ ↦ ⟨Or.inr hwv, hwn⟩,
        fun ⟨hwv, hwn⟩ ↦ ⟨hwv.resolve_left (fun heq ↦ hwn (heq ▸ hv)), hwn⟩⟩
    · simp only [hv, ↓reduceIte]
      rcases complementWithSteps_spec S₁ vs (insert v acc) (st + 1) with ⟨hst, hmem⟩
      refine ⟨by simp only [List.length_cons]; omega, fun w ↦ ?_⟩
      rw [hmem]; simp only [Finset.mem_insert, List.mem_cons]
      by_cases hw : w = v; · subst hw; simp [hv]
      · tauto

/-- Instrumented $O(n^3)$ worklist implementation of the $\Delta$-convex $2$-partition algorithm
on `SimpleGraph (Fin n)`, returning `(output, elementary_steps)` where every pair-enumeration
iteration, incidence lookup, incident-triangle inspection, and complement scan increments the step
counter. -/
def convexTwoPartitionCubic (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Option (Finset (Fin n) × Finset (Fin n)) × ℕ :=
  let enumRes := buildIncidence G (allFinPairs n) (List.finRange n) none [] 0
  match enumRes.1 with
  | none =>
    if h : 0 < n then
      let v₀ : Fin n := ⟨0, h⟩
      let compRes := complementWithSteps {v₀} (List.finRange n) ∅ (enumRes.2.2 + 1)
      (some ({v₀}, compRes.1), compRes.2 + 1)
    else (none, enumRes.2.2 + 1)
  | some (a, b, c) =>
    let propRes := propagateWorklist enumRes.2.1 n {a, b, c} [a, b, c] (enumRes.2.2 + 1)
    let compRes := complementWithSteps propRes.1 (List.finRange n) ∅ propRes.2
    if compRes.1.Nonempty then (some (propRes.1, compRes.1), compRes.2 + 1)
    else (none, compRes.2 + 1)

private lemma convexTwoPartitionCubic_core {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ConvexTwoPartitionSpecRun G (convexTwoPartitionCubic n G).1 ∧
      n ^ 3 ≤ (convexTwoPartitionCubic n G).2 ∧
      (convexTwoPartitionCubic n G).2 ≤ 5 * n ^ 3 := by
  unfold convexTwoPartitionCubic; dsimp only
  set enumRes := buildIncidence G (allFinPairs n) (List.finRange n) none [] 0
  rcases buildIncidence_spec G (List.finRange n) none [] 0 with
    ⟨hst1, hinc_len, hinc_mem, hinc_ex, hsome, hnone⟩
  simp only [List.length_nil, zero_add, List.length_finRange, List.not_mem_nil,
    List.mem_finRange, false_or] at hst1 hinc_len hinc_mem hinc_ex hsome hnone
  change enumRes.2.2 = n * (n * n + 1) at hst1; change enumRes.2.1.length = n at hinc_len
  have hn2 : 2 * n ^ 2 ≤ n ^ 3 := by nlinarith
  have hn1 : 4 * n ≤ n ^ 3 := by nlinarith
  have hn0 : 8 ≤ n ^ 3 := by nlinarith
  cases hft : enumRes.1 with
  | none =>
    have hno3 : ∀ T : Finset (Fin n), ¬ G.IsNClique 3 T := fun T hT ↦ by
      rcases G.is3Clique_iff.mp hT with ⟨a, b, c, hab, hac, hbc, _⟩
      exact (hnone hft).2 a trivial b c ⟨hab, hac, hbc⟩
    have hpos : 0 < n := by omega
    dsimp only; simp only [hpos, ↓reduceDIte]; let v₀ : Fin n := ⟨0, hpos⟩
    set compRes :=
      complementWithSteps ({v₀} : Finset (Fin n)) (List.finRange n) ∅ (enumRes.2.2 + 1)
    rcases complementWithSteps_spec ({v₀} : Finset (Fin n)) (List.finRange n) ∅
      (enumRes.2.2 + 1) with ⟨hst2, hcomp⟩
    simp only [List.length_finRange] at hst2; change compRes.2 = enumRes.2.2 + 1 + n + 1 at hst2
    have hS₂ : compRes.1 = Finset.univ \ {v₀} := by ext w; rw [hcomp]; simp
    refine ⟨?_, by nlinarith [hst1, hst2], by nlinarith [hst1, hst2]⟩
    rw [hS₂]; exact ConvexTwoPartitionSpecRun.no_triangles hno3 v₀
  | some tri =>
    rcases tri with ⟨a, b, c⟩; dsimp only
    have hadj : G.Adj a b ∧ G.Adj a c ∧ G.Adj b c :=
      (hsome (a, b, c) hft).resolve_left (fun hh ↦ nomatch hh)
    have hT : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) := G.is3Clique_triple_iff.mpr hadj
    have hnodup : [a, b, c].Nodup := by simp [hadj.1.ne, hadj.2.1.ne, hadj.2.2.ne]
    have htoFin : [a, b, c].toFinset = ({a, b, c} : Finset (Fin n)) := by ext w; simp
    set propRes := propagateWorklist enumRes.2.1 n {a, b, c} [a, b, c] (enumRes.2.2 + 1)
    rcases propagateWorklist_spec G enumRes.2.1 hinc_len hinc_mem (fun u ↦ hinc_ex u trivial) n ∅
      {a, b, c} [a, b, c] (enumRes.2.2 + 1) hnodup (Finset.disjoint_empty_right _)
      (by simp [htoFin]) (by simp) (fun _ hu ↦ nomatch hu) with ⟨hp_lo, hp_hi, hcl⟩
    change enumRes.2.2 + 1 ≤ propRes.2 at hp_lo
    change propRes.2 ≤ enumRes.2.2 + 1 + n * (n * n + n + 2) + 1 at hp_hi
    set compRes := complementWithSteps propRes.1 (List.finRange n) ∅ propRes.2
    rcases complementWithSteps_spec propRes.1 (List.finRange n) ∅ propRes.2 with ⟨hst3, hcomp⟩
    simp only [List.length_finRange] at hst3; change compRes.2 = propRes.2 + n + 1 at hst3
    have hS₂ : compRes.1 = Finset.univ \ propRes.1 := by ext w; rw [hcomp]; simp
    split_ifs with hne
    · dsimp only
      have hne_univ : propRes.1 ≠ Finset.univ := fun heq ↦ by
        rw [hS₂, heq, sdiff_self] at hne; exact Finset.not_nonempty_empty hne
      refine ⟨?_, by nlinarith [hst1, hp_lo, hp_hi, hst3],
        by nlinarith [hst1, hp_lo, hp_hi, hst3]⟩
      rw [hS₂]; exact ConvexTwoPartitionSpecRun.found_partition hT hcl hne_univ
    · dsimp only
      have huniv : propRes.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w ↦
        Classical.byContradiction fun hw ↦ hne (hS₂.symm ▸ ⟨w,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩)
      exact ⟨ConvexTwoPartitionSpecRun.no_partition hT hcl huniv,
        by nlinarith [hst1, hp_lo, hp_hi, hst3], by nlinarith [hst1, hp_lo, hp_hi, hst3]⟩

/-- Functional correctness of `convexTwoPartitionCubic` on `G : SimpleGraph (Fin n)` (`n ≥ 2`):
`(convexTwoPartitionCubic n G).1` realizes a valid `ConvexTwoPartitionSpecRun G`. -/
theorem convexTwoPartitionCubic_specRun {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ConvexTwoPartitionSpecRun G (convexTwoPartitionCubic n G).1 :=
  (convexTwoPartitionCubic_core hn G).1

/-- Genuine cubic step bounds for `convexTwoPartitionCubic`: for every `n ≥ 2` and
`G : SimpleGraph (Fin n)`, `n ^ 3 ≤ (convexTwoPartitionCubic n G).2 ≤ 5 * n ^ 3`. -/
theorem convexTwoPartitionCubic_steps_bounds {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    n ^ 3 ≤ (convexTwoPartitionCubic n G).2 ∧ (convexTwoPartitionCubic n G).2 ≤ 5 * n ^ 3 :=
  (convexTwoPartitionCubic_core hn G).2

/-- Uniform $O(n^3)$ step-complexity bound for `convexTwoPartitionCubic` over `n ≥ 2`. -/
theorem exists_cubic_step_bound_convexTwoPartitionCubic :
    ∃ C > 0, ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (convexTwoPartitionCubic n G).2 ≤ C * n ^ 3 :=
  ⟨5, by omega, fun _ hn G _ ↦ (convexTwoPartitionCubic_steps_bounds hn G).2⟩

end CubicComplexity

/-! ### Section 4: Deterministic Polynomial-Time Membership (`InP`) -/

section PolyTimeLanguage

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getD_map_range (n : ℕ) (f : ℕ → Bool) (v : Fin n) :
    ((List.range n).map f).getD v.1 false = f v.1 := by
  have hv : v.1 < ((List.range n).map f).length := by simp [v.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some,
    List.getElem_map, List.getElem_range]

private lemma encodeFinGraph_getD_pair (I : FinGraph) (u v : Fin I.1) :
    (encodeFinGraph I).getD (u.1 * I.1 + v.1) false = true ↔ I.2.Adj u v := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (idx : ℕ) (hidx : idx < L.length),
      (L.flatMap f)[idx * I.1 + v.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [v.2]) =
        (f (L[idx]'hidx))[v.1]'(by rw [hlen]; exact v.2) := by
    intro L; induction L with
    | nil => intro _ hidx; cases hidx
    | cons a as ih =>
      intro idx hidx; cases idx with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact v.2)]
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (idx + 1) * I.1 + v.1 - (f a).length = idx * I.1 + v.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih idx (Nat.lt_of_succ_lt_succ hidx)
  rw [encodeFinGraph_def]
  have hklen : u.1 * I.1 + v.1 < ((List.finRange I.1).flatMap f).length := by
    rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_finRange]; nlinarith [u.2, v.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen, Option.getD_some,
    haux (List.finRange I.1) u.1 (by simp)]; simp [f]

private noncomputable def isTriCode (q : FinGraph × ℕ) : Bool :=
  let n := q.1.1; let t := q.2; let Gbits := encodeFinGraph q.1
  let a := t / (n * n); let b := (t / n) % n; let c := t % n
  ((decide (a < n) && decide (b < n)) && decide (c < n)) &&
    ((Gbits.getD (a * n + b) false && Gbits.getD (a * n + c) false) &&
      Gbits.getD (b * n + c) false)

private lemma isTriCode_eq_true_iff (I : FinGraph) (t : ℕ) :
    isTriCode (I, t) = true ↔
      ∃ (ha : t / (I.1 * I.1) < I.1) (hb : (t / I.1) % I.1 < I.1) (hc : t % I.1 < I.1),
        I.2.Adj ⟨t / (I.1 * I.1), ha⟩ ⟨(t / I.1) % I.1, hb⟩ ∧
          I.2.Adj ⟨t / (I.1 * I.1), ha⟩ ⟨t % I.1, hc⟩ ∧
          I.2.Adj ⟨(t / I.1) % I.1, hb⟩ ⟨t % I.1, hc⟩ := by
  dsimp only [isTriCode]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨ha, hb⟩, hc⟩, ⟨hab, hac⟩, hbc⟩ ↦
      ⟨ha, hb, hc, (encodeFinGraph_getD_pair I ⟨_, ha⟩ ⟨_, hb⟩).mp hab,
        (encodeFinGraph_getD_pair I ⟨_, ha⟩ ⟨_, hc⟩).mp hac,
        (encodeFinGraph_getD_pair I ⟨_, hb⟩ ⟨_, hc⟩).mp hbc⟩,
    fun ⟨ha, hb, hc, hab, hac, hbc⟩ ↦
      ⟨⟨⟨ha, hb⟩, hc⟩, ⟨(encodeFinGraph_getD_pair I ⟨_, ha⟩ ⟨_, hb⟩).mpr hab,
        (encodeFinGraph_getD_pair I ⟨_, ha⟩ ⟨_, hc⟩).mpr hac⟩,
        (encodeFinGraph_getD_pair I ⟨_, hb⟩ ⟨_, hc⟩).mpr hbc⟩⟩

private lemma encode_triple_isTriCode {I : FinGraph} {a b c : Fin I.1}
    (hab : I.2.Adj a b) (hac : I.2.Adj a c) (hbc : I.2.Adj b c) :
    let t := (a.1 * I.1 + b.1) * I.1 + c.1
    t < I.1 * I.1 * I.1 ∧ t / (I.1 * I.1) = a.1 ∧ (t / I.1) % I.1 = b.1 ∧ t % I.1 = c.1 ∧
      isTriCode (I, t) = true := by
  let n := I.1; have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.2
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  have hbcn : b.1 * n + c.1 < n * n := by nlinarith [b.2, c.2]
  have heq1 : (a.1 * n + b.1) * n + c.1 = n * n * a.1 + (b.1 * n + c.1) := by ring
  have heq2 : (a.1 * n + b.1) * n + c.1 = n * (a.1 * n + b.1) + c.1 := by ring
  have hda : ((a.1 * n + b.1) * n + c.1) / (n * n) = a.1 := by
    rw [heq1, Nat.mul_add_div hnn, Nat.div_eq_of_lt hbcn, add_zero]
  have hdb : (((a.1 * n + b.1) * n + c.1) / n) % n = b.1 := by
    rw [heq2, Nat.mul_add_div hn, Nat.div_eq_of_lt c.2, add_zero, Nat.mul_comm a.1 n,
      Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  have hdc : ((a.1 * n + b.1) * n + c.1) % n = c.1 := by
    rw [heq2, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
  refine ⟨by nlinarith [a.2, hbcn], hda, hdb, hdc, (isTriCode_eq_true_iff I _).mpr
    ⟨hda.symm ▸ a.2, hdb.symm ▸ b.2, hdc.symm ▸ c.2, ?_⟩⟩
  rw [show (⟨_, hda.symm ▸ a.2⟩ : Fin I.1) = a from Fin.ext hda,
    show (⟨_, hdb.symm ▸ b.2⟩ : Fin I.1) = b from Fin.ext hdb,
    show (⟨_, hdc.symm ▸ c.2⟩ : Fin I.1) = c from Fin.ext hdc]
  exact ⟨hab, hac, hbc⟩

private noncomputable def isFirstTri (q : FinGraph × ℕ) : Bool :=
  isTriCode q && (List.range q.2).all (fun s ↦ !(isTriCode (q.1, s)))

private noncomputable def firstTriInit (I : FinGraph) : List Bool :=
  let n := I.1
  (List.range n).map fun v ↦ (List.range (n * n * n)).any fun t ↦ isFirstTri (I, t) &&
    ((decide (v = t / (n * n)) || decide (v = (t / n) % n)) || decide (v = t % n))

private noncomputable def propStep (p : (FinGraph × ℕ) × List Bool) : List Bool :=
  let I := p.1.1; let n := I.1; let w := p.2
  (List.range n).map fun v ↦ w.getD v false || (List.range (n * n * n)).any fun t ↦
    (isTriCode (I, t) &&
      ((w.getD (t / (n * n)) false || w.getD ((t / n) % n) false) || w.getD (t % n) false)) &&
      ((decide (v = t / (n * n)) || decide (v = (t / n) % n)) || decide (v = t % n))

private noncomputable def decideConvexTwoPartition (I : FinGraph) : Bool :=
  let n := I.1
  decide (2 ≤ n) && (!((List.range (n * n * n)).any fun t ↦ isTriCode (I, t)) ||
    (List.range n).any fun v ↦ !((iterUnary propStep firstTriInit I n).getD v false))

private abbrev BoolListEnc := (id : List Bool → List Bool)
private noncomputable abbrev G1Enc := encodeProdList encodeFinGraph unaryUnit
private noncomputable abbrev G2Enc := encodeProdList G1Enc unaryUnit
private noncomputable abbrev StepEnc := encodeProdList G1Enc BoolListEnc
private noncomputable abbrev StepUEnc := encodeProdList StepEnc unaryUnit
private noncomputable abbrev StepUUEnc := encodeProdList StepUEnc unaryUnit

private lemma poly_n0 : ComputableInPolyTime encodeFinGraph unaryUnit (fun I : FinGraph ↦ I.1) :=
  ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
    fun I ↦ by dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]

private lemma poly_isTriCode : ComputableInPolyTime G1Enc encodeBool isTriCode := by
  have hG : ComputableInPolyTime G1Enc BoolListEnc (fun q ↦ encodeFinGraph q.1) :=
    pfst.comp ((computableInPolyTime_id BoolListEnc).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime G1Enc unaryUnit (fun q ↦ q.1.1) := pfst.comp poly_n0
  have ht : ComputableInPolyTime G1Enc unaryUnit Prod.snd := psnd
  have ha := pdiv ht (pmul hn hn); have hb := pmod (pdiv ht hn) hn; have hc := pmod ht hn
  exact ((((plt ha hn).and (plt hb hn)).and (plt hc hn)).and
    (((pgetD hG (padd (pmul ha hn) hb)).and (pgetD hG (padd (pmul ha hn) hc))).and
      (pgetD hG (padd (pmul hb hn) hc)))).of_eq fun _ ↦ rfl

private lemma poly_isFirstTri : ComputableInPolyTime G1Enc encodeBool isFirstTri := by
  have hI2 : ComputableInPolyTime G2Enc encodeFinGraph (fun p ↦ p.1.1) := pfst.comp pfst
  have hs2 : ComputableInPolyTime G2Enc unaryUnit (fun p ↦ p.2) := psnd
  exact (poly_isTriCode.and ((psnd (ea := encodeFinGraph)).forall_lt
    ((hI2.prodMk hs2).comp poly_isTriCode.not))).of_eq fun _ ↦ rfl

private lemma poly_firstTriInit :
    ComputableInPolyTime encodeFinGraph BoolListEnc firstTriInit := by
  have hn1 : ComputableInPolyTime G1Enc unaryUnit (fun q ↦ q.1.1) := pfst.comp poly_n0
  have hI2 : ComputableInPolyTime G2Enc encodeFinGraph (fun p ↦ p.1.1) := pfst.comp pfst
  have hv2 : ComputableInPolyTime G2Enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have ht2 : ComputableInPolyTime G2Enc unaryUnit (fun p ↦ p.2) := psnd
  have hn2 : ComputableInPolyTime G2Enc unaryUnit (fun p ↦ p.1.1.1) := hI2.comp poly_n0
  have ha := pdiv ht2 (pmul hn2 hn2); have hb := pmod (pdiv ht2 hn2) hn2; have hc := pmod ht2 hn2
  exact (poly_n0.build_bool_list ((pmul (pmul hn1 hn1) hn1).exists_lt
    (((hI2.prodMk ht2).comp poly_isFirstTri).and
      (((peq hv2 ha).or (peq hv2 hb)).or (peq hv2 hc))))).of_eq fun _ ↦ rfl

private lemma poly_propStep : ComputableInPolyTime StepEnc BoolListEnc propStep := by
  have hI_S : ComputableInPolyTime StepEnc encodeFinGraph (fun p ↦ p.1.1) := pfst.comp pfst
  have hn_S : ComputableInPolyTime StepEnc unaryUnit (fun p ↦ p.1.1.1) := hI_S.comp poly_n0
  have hw_S : ComputableInPolyTime StepEnc BoolListEnc (fun p ↦ p.2) := psnd
  have hn_SU : ComputableInPolyTime StepUEnc unaryUnit (fun p ↦ p.1.1.1.1) := pfst.comp hn_S
  have hw_SU : ComputableInPolyTime StepUEnc BoolListEnc (fun p ↦ p.1.2) := pfst.comp hw_S
  have hv_SU : ComputableInPolyTime StepUEnc unaryUnit (fun p ↦ p.2) := psnd
  have hI_SUU : ComputableInPolyTime StepUUEnc encodeFinGraph (fun p ↦ p.1.1.1.1) :=
    pfst.comp (pfst.comp hI_S)
  have hn_SUU : ComputableInPolyTime StepUUEnc unaryUnit (fun p ↦ p.1.1.1.1.1) := pfst.comp hn_SU
  have hw_SUU : ComputableInPolyTime StepUUEnc BoolListEnc (fun p ↦ p.1.1.2) := pfst.comp hw_SU
  have hv_SUU : ComputableInPolyTime StepUUEnc unaryUnit (fun p ↦ p.1.2) := pfst.comp hv_SU
  have ht_SUU : ComputableInPolyTime StepUUEnc unaryUnit (fun p ↦ p.2) := psnd
  have ha := pdiv ht_SUU (pmul hn_SUU hn_SUU)
  have hb := pmod (pdiv ht_SUU hn_SUU) hn_SUU; have hc := pmod ht_SUU hn_SUU
  have htri := (hI_SUU.prodMk ht_SUU).comp poly_isTriCode
  have hit := ((pgetD hw_SUU ha).or (pgetD hw_SUU hb)).or (pgetD hw_SUU hc)
  have hmem := ((peq hv_SUU ha).or (peq hv_SUU hb)).or (peq hv_SUU hc)
  exact (hn_S.build_bool_list ((pgetD hw_SU hv_SU).or
    ((pmul (pmul hn_SU hn_SU) hn_SU).exists_lt ((htri.and hit).and hmem)))).of_eq fun _ ↦ rfl

private lemma length_iterUnary_propStep (I : FinGraph) :
    ∀ j, (iterUnary propStep firstTriInit I j).length = I.1
  | 0 => by simp [iterUnary_zero, firstTriInit]
  | _ + 1 => by simp [iterUnary_succ, propStep]

private lemma poly_decideConvexTwoPartition :
    ComputableInPolyTime encodeFinGraph encodeBool decideConvexTwoPartition := by
  have hiter : ComputableInPolyTime encodeFinGraph BoolListEnc
      (fun I ↦ iterUnary propStep firstTriInit I I.1) :=
    poly_n0.iterate_unary poly_firstTriInit poly_propStep Polynomial.X fun I j _ ↦ by
      rw [length_iterUnary_propStep, Polynomial.eval_X, length_encodeFinGraph]
      exact Nat.le_mul_self I.1
  have hw1 : ComputableInPolyTime G1Enc BoolListEnc
      (fun q ↦ iterUnary propStep firstTriInit q.1 q.1.1) := pfst.comp hiter
  exact ((ple (pconst 2) poly_n0).and
    (((pmul (pmul poly_n0 poly_n0) poly_n0).exists_lt poly_isTriCode).not.or
      (poly_n0.exists_lt (pgetD hw1 psnd).not))).of_eq fun _ ↦ rfl

private def boolListToFinset (n : ℕ) (w : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n ↦ w.getD v.1 false = true)

private lemma mem_boolListToFinset_iff {n : ℕ} {w : List Bool} {v : Fin n} :
    v ∈ boolListToFinset n w ↔ w.getD v.1 false = true := by simp [boolListToFinset]

private lemma eq_of_whileTriangleSteps_of_no_crossing {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {S₁ S₂ : Finset V} (h : WhileTriangleSteps G k S₁ S₂)
    (hterm : ∀ T' : Finset V, ¬ IsCrossingTriangle G S₁ T') : S₂ = S₁ := by
  cases h with
  | refl => rfl
  | step hcross _ => exact False.elim (hterm _ hcross)

private lemma whileTriangleSteps_of_finset_list {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S₀ : Finset V) : ∀ (ts : List (Finset V)), (∀ T ∈ ts, G.IsNClique 3 T ∧ (T ∩ S₀).Nonempty) →
      ∃ k, WhileTriangleSteps G k S₀ (ts.foldl (· ∪ ·) S₀)
  | [], _ => ⟨0, WhileTriangleSteps.refl S₀⟩
  | T :: ts, hts => by
    have hT := hts T List.mem_cons_self
    have hrest : ∀ T' ∈ ts, G.IsNClique 3 T' ∧ (T' ∩ (S₀ ∪ T)).Nonempty := fun T' hm ↦ by
      rcases hts T' (List.mem_cons_of_mem T hm) with ⟨hc, x, hx⟩
      exact ⟨hc, x, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩⟩
    rcases whileTriangleSteps_of_finset_list G (S₀ ∪ T) ts hrest with ⟨k, hk⟩
    by_cases hsub : T ⊆ S₀
    · rw [Finset.union_eq_left.mpr hsub] at hk
      rw [List.foldl_cons, Finset.union_eq_left.mpr hsub]; exact ⟨k, hk⟩
    · exact ⟨1 + k, (WhileTriangleSteps.step
        (isCrossingTriangle_iff_nonempty_not_subset.mpr ⟨hT.1, hT.2, hsub⟩)
        (WhileTriangleSteps.refl _)).trans hk⟩

private lemma propStep_finset_spec (I : SimpleGraph.FinGraph) (k : ℕ) (w : List Bool) :
    let S := boolListToFinset I.1 w
    let S' := boolListToFinset I.1 (propStep ((I, k), w))
    S ⊆ S' ∧ (∃ m, WhileTriangleSteps I.2 m S S') ∧
      (S' = S → ∀ T' : Finset (Fin I.1), ¬ IsCrossingTriangle I.2 S T') := by
  classical
  let S := boolListToFinset I.1 w; let S' := boolListToFinset I.1 (propStep ((I, k), w))
  have hw' : ∀ v : Fin I.1, v ∈ S' ↔
      v ∈ S ∨ ∃ T' : Finset (Fin I.1), I.2.IsNClique 3 T' ∧ (T' ∩ S).Nonempty ∧ v ∈ T' := by
    intro v; dsimp only [S']; rw [mem_boolListToFinset_iff, mem_boolListToFinset_iff]
    unfold propStep; dsimp only; rw [getD_map_range]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨t, -, ⟨htri, hit⟩, hmem⟩
      rcases (isTriCode_eq_true_iff I t).mp htri with ⟨ha, hb, hc, hab, hac, hbc⟩
      let va : Fin I.1 := ⟨t / (I.1 * I.1), ha⟩; let vb : Fin I.1 := ⟨(t / I.1) % I.1, hb⟩
      let vc : Fin I.1 := ⟨t % I.1, hc⟩
      refine ⟨{va, vb, vc}, I.2.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩, ?_, ?_⟩
      · rcases hit with (h1 | h2) | h3
        · exact ⟨va, Finset.mem_inter.mpr ⟨by simp, mem_boolListToFinset_iff.mpr h1⟩⟩
        · exact ⟨vb, Finset.mem_inter.mpr ⟨by simp, mem_boolListToFinset_iff.mpr h2⟩⟩
        · exact ⟨vc, Finset.mem_inter.mpr ⟨by simp, mem_boolListToFinset_iff.mpr h3⟩⟩
      · rcases hmem with (h1 | h2) | h3 <;> [have e : v = va := Fin.ext h1;
          have e : v = vb := Fin.ext h2; have e : v = vc := Fin.ext h3] <;> simp [e]
    · rintro ⟨T', hT', ⟨u, hu⟩, hvT⟩
      rcases I.2.is3Clique_iff.mp hT' with ⟨a, b, c, hab, hac, hbc, rfl⟩
      rcases encode_triple_isTriCode hab hac hbc with ⟨hlt, hda, hdb, hdc, htri⟩
      refine ⟨(a.1 * I.1 + b.1) * I.1 + c.1, hlt, ⟨htri, ?_⟩, ?_⟩
      · have huS := mem_boolListToFinset_iff.mp (Finset.mem_inter.mp hu).2
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu).1 with rfl | hubc
        · exact Or.inl (Or.inl (hda.symm ▸ huS))
        · rcases Finset.mem_insert.mp hubc with rfl | huc
          · exact Or.inl (Or.inr (hdb.symm ▸ huS))
          · rw [Finset.mem_singleton] at huc; subst huc; exact Or.inr (hdc.symm ▸ huS)
      · rcases Finset.mem_insert.mp hvT with rfl | hvbc
        · exact Or.inl (Or.inl hda.symm)
        · rcases Finset.mem_insert.mp hvbc with rfl | hvc
          · exact Or.inl (Or.inr hdb.symm)
          · rw [Finset.mem_singleton] at hvc; subst hvc; exact Or.inr hdc.symm
  let relTris := ((Finset.univ.powersetCard 3).filter
    (fun T' : Finset (Fin I.1) ↦ I.2.IsNClique 3 T' ∧ (T' ∩ S).Nonempty)).toList
  have hfold_eq : relTris.foldl (· ∪ ·) S = S' := by
    have hfm : ∀ (ts : List (Finset (Fin I.1))) (A : Finset (Fin I.1)) (v : Fin I.1),
        v ∈ ts.foldl (· ∪ ·) A ↔ v ∈ A ∨ ∃ T ∈ ts, v ∈ T := by
      intro ts; induction ts with
      | nil => simp
      | cons T ts ih => intro A v; rw [List.foldl_cons, ih]; simp [or_assoc]
    ext v; rw [hfm, hw']
    refine or_congr_right ⟨fun ⟨T', hm, hvT⟩ ↦ ?_, fun ⟨T', hT', hne, hvT⟩ ↦ ⟨T', ?_, hvT⟩⟩
    · simp only [relTris, Finset.mem_toList, Finset.mem_filter] at hm
      exact ⟨T', hm.2.1, hm.2.2, hvT⟩
    · simp only [relTris, Finset.mem_toList, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]; exact ⟨hT'.card_eq, hT', hne⟩
  rcases whileTriangleSteps_of_finset_list I.2 S relTris (fun T' hm ↦ by
    simp only [relTris, Finset.mem_toList, Finset.mem_filter] at hm; exact hm.2) with ⟨m, hm⟩
  rw [hfold_eq] at hm
  refine ⟨fun v hv ↦ (hw' v).mpr (Or.inl hv), ⟨m, hm⟩, fun heq T' hcross ↦ ?_⟩
  rcases isCrossingTriangle_iff_nonempty_not_subset.mp hcross with ⟨hT', hne, hnot⟩
  exact hnot fun v hvT ↦ heq ▸ (hw' v).mpr (Or.inr ⟨T', hT', hne, hvT⟩)

/-- **Convex `2`-Partition** belongs to deterministic polynomial time (`Computability.InP`) under
`SimpleGraph.encodeFinGraph`. -/
theorem convexPPartitionLanguage_two_inP :
    InP SimpleGraph.encodeFinGraph (convexPPartitionLanguage 2) := by
  classical
  suffices heq : {I : SimpleGraph.FinGraph | decideConvexTwoPartition I = true} =
      convexPPartitionLanguage 2 by
    rw [← heq]
    exact InP.of_bool_computableInPolyTime decideConvexTwoPartition poly_decideConvexTwoPartition
  ext I; change decideConvexTwoPartition I = true ↔ I ∈ convexPPartitionLanguage 2
  rw [mem_convexPPartitionLanguage_iff]; unfold decideConvexTwoPartition; dsimp only
  by_cases hn2 : 2 ≤ I.1
  · rw [decide_eq_true hn2, Bool.true_and]
    by_cases hhas : ∃ t < I.1 * I.1 * I.1, isTriCode (I, t) = true
    · have hany : ((List.range (I.1 * I.1 * I.1)).any fun t ↦ isTriCode (I, t)) = true :=
        List.any_eq_true.mpr ⟨_, List.mem_range.mpr (Nat.find_spec hhas).1,
          (Nat.find_spec hhas).2⟩
      rw [hany]; simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range,
        Bool.not_eq_true']
      let t₀ := Nat.find hhas
      have ht₀ : t₀ < I.1 * I.1 * I.1 ∧ isTriCode (I, t₀) = true := Nat.find_spec hhas
      have hmin : ∀ s < t₀, ¬ (s < I.1 * I.1 * I.1 ∧ isTriCode (I, s) = true) :=
        fun s hs ↦ Nat.find_min hhas hs
      rcases (isTriCode_eq_true_iff I t₀).mp ht₀.2 with ⟨ha, hb, hc, hab, hac, hbc⟩
      let T₀ : Finset (Fin I.1) :=
        {⟨t₀ / (I.1 * I.1), ha⟩, ⟨(t₀ / I.1) % I.1, hb⟩, ⟨t₀ % I.1, hc⟩}
      have hT₀ : I.2.IsNClique 3 T₀ := I.2.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hft_iff : ∀ t < I.1 * I.1 * I.1, isFirstTri (I, t) = true ↔ t = t₀ := by
        intro t ht; dsimp only [isFirstTri]
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
        refine ⟨fun ⟨htc, hall⟩ ↦ Classical.byContradiction fun hne ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy t t₀ with hlt | rfl | hgt
          · exact hmin t hlt ⟨ht, htc⟩
          · exact hne rfl
          · have h0 := hall t₀ hgt; rw [ht₀.2] at h0; exact Bool.noConfusion h0
        · subst h; exact ⟨ht₀.2, fun s hs ↦ Bool.eq_false_iff.mpr fun hsc ↦
            hmin s hs ⟨Nat.lt_trans hs ht₀.1, hsc⟩⟩
      have hinit_eq : boolListToFinset I.1 (firstTriInit I) = T₀ := by
        ext v; rw [mem_boolListToFinset_iff]; unfold firstTriInit; dsimp only; rw [getD_map_range]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]
        refine ⟨fun ⟨t, ht, hft, hmem⟩ ↦ ?_,
          fun hvT ↦ ⟨t₀, ht₀.1, (hft_iff t₀ ht₀.1).mpr rfl, ?_⟩⟩
        · rw [(hft_iff t ht).mp hft] at hmem
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; tauto
        · simp only [T₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hvT; tauto
      let Sseq : ℕ → Finset (Fin I.1) := fun j ↦
        boolListToFinset I.1 (iterUnary propStep firstTriInit I j)
      have hSseq0 : Sseq 0 = T₀ := by simp only [Sseq, iterUnary_zero, hinit_eq]
      have hSseqS : ∀ j, Sseq (j + 1) =
          boolListToFinset I.1 (propStep ((I, j), iterUnary propStep firstTriInit I j)) :=
        fun j ↦ by simp only [Sseq, iterUnary_succ]
      have hreach : ∀ j, ∃ m, WhileTriangleSteps I.2 m T₀ (Sseq j) := by
        intro j; induction j with
        | zero => rw [hSseq0]; exact ⟨0, WhileTriangleSteps.refl T₀⟩
        | succ j ih =>
          rcases ih with ⟨m1, hm1⟩
          rcases propStep_finset_spec I j (iterUnary propStep firstTriInit I j) with
            ⟨-, ⟨m2, hm2⟩, -⟩
          rw [hSseqS j]; exact ⟨m1 + m2, hm1.trans hm2⟩
      have hex_eq : ∃ j < I.1, Sseq (j + 1) = Sseq j := by
        by_contra hall_strict; push Not at hall_strict
        have hcard_ge : ∀ j ≤ I.1, T₀.card + j ≤ (Sseq j).card := by
          intro j; induction j with
          | zero => intro _; rw [hSseq0]; omega
          | succ j ih =>
            intro hj
            have hsub_j : Sseq j ⊆ Sseq (j + 1) := by
              rw [hSseqS j]; exact (propStep_finset_spec I j _).1
            have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub_j, (hall_strict j (by omega)).symm⟩)
            have hij := ih (by omega); omega
        have htop := hcard_ge I.1 le_rfl
        have hub : (Sseq I.1).card ≤ I.1 := by
          simpa [Finset.card_fin] using Finset.card_le_univ (Sseq I.1)
        have hTcard := hT₀.card_eq; omega
      rcases hex_eq with ⟨j₀, hj₀, hfix⟩
      have hfix' : boolListToFinset I.1
          (propStep ((I, j₀), iterUnary propStep firstTriInit I j₀)) = Sseq j₀ := by
        rw [← hSseqS j₀]; exact hfix
      have hterm_j₀ : ∀ T' : Finset (Fin I.1), ¬ IsCrossingTriangle I.2 (Sseq j₀) T' :=
        (propStep_finset_spec I j₀ _).2.2 hfix'
      have hstab : ∀ r, j₀ ≤ r → Sseq r = Sseq j₀ := by
        intro r hr; induction r with
        | zero => rw [Nat.le_zero.mp hr]
        | succ r ihr =>
          rcases Nat.eq_or_lt_of_le hr with heq | hlt
          · exact heq ▸ rfl
          · have hr_eq := ihr (Nat.le_of_lt_succ hlt)
            rcases propStep_finset_spec I r (iterUnary propStep firstTriInit I r) with
              ⟨-, ⟨mr, hmr⟩, -⟩
            have hmr' : WhileTriangleSteps I.2 mr (Sseq j₀) (Sseq (r + 1)) := by
              rw [← hr_eq, hSseqS r]; exact hmr
            exact eq_of_whileTriangleSteps_of_no_crossing hmr' hterm_j₀
      have hcl_end : WhileTriangleClosure I.2 T₀ (Sseq I.1) :=
        ⟨hreach I.1, (hstab I.1 (by omega)) ▸ hterm_j₀⟩
      rw [← ne_univ_iff_exists_isDeltaConvexPartition_of_whileTriangleClosure hT₀ hcl_end]
      refine ⟨fun ⟨v, hv, hfalse⟩ huniv ↦ ?_, fun hne_univ ↦ ?_⟩
      · have hmem : (⟨v, hv⟩ : Fin I.1) ∈ Sseq I.1 := huniv ▸ Finset.mem_univ _
        have ht := mem_boolListToFinset_iff.mp hmem; rw [hfalse] at ht; exact Bool.noConfusion ht
      · rcases Finset.not_subset.mp (fun hs ↦ hne_univ (Finset.eq_univ_iff_forall.mpr
          fun x ↦ hs (Finset.mem_univ x))) with ⟨v, -, hvnot⟩
        exact ⟨v.1, v.2, Bool.eq_false_iff.mpr fun ht ↦ hvnot (mem_boolListToFinset_iff.mpr ht)⟩
    · push Not at hhas
      have hany : ((List.range (I.1 * I.1 * I.1)).any fun t ↦ isTriCode (I, t)) = false :=
        List.any_eq_false.mpr fun t ht ↦ hhas t (List.mem_range.mp ht)
      rw [hany]; simp only [Bool.not_false, Bool.true_or, true_iff]
      have hno3 : ∀ T : Finset (Fin I.1), ¬ I.2.IsNClique 3 T := fun T hT ↦ by
        rcases I.2.is3Clique_iff.mp hT with ⟨a, b, c, hab, hac, hbc, _⟩
        rcases encode_triple_isTriCode hab hac hbc with ⟨hlt, -, -, -, htc⟩
        exact hhas _ hlt htc
      have hcard : 2 ≤ Fintype.card (Fin I.1) := by rw [Fintype.card_fin]; exact hn2
      exact ⟨_, (convexTwoPartitionSpecRun_some_imp hcard
        (ConvexTwoPartitionSpecRun.no_triangles hno3 ⟨0, by omega⟩)).2⟩
  · rw [decide_eq_false hn2, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨_, hpart⟩
    have hcard := hpart.isDeltaConvexCover.two_le_natCard le_rfl
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard; exact hn2 hcard

end PolyTimeLanguage

/-! ### Section 5: Concrete Non-Vacuity Benchmarks With Triangles -/

section Benchmarks

/-- Concrete 5-vertex test graph consisting of two edge-sharing triangles `{0, 1, 2}` and
`{1, 2, 3}` (a diamond) plus a pendant vertex `4` adjacent to `3`. -/
def diamondTailGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
    (u.1 = 3 ∧ (v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4)) ∨ (v.1 = 3 ∧ (u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 4))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Definitional expansion of `diamondTailGraph`. -/
theorem diamondTailGraph_def (u v : Fin 5) :
    diamondTailGraph.Adj u v =
      ((u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
        (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
        (u.1 = 3 ∧ (v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4)) ∨
        (v.1 = 3 ∧ (u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 4))) := by rfl

@[simp, grind =]
theorem diamondTailGraph_adj_iff (u v : Fin 5) :
    diamondTailGraph.Adj u v ↔
      (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) ∨
        (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
        (u.1 = 3 ∧ (v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4)) ∨
        (v.1 = 3 ∧ (u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 4)) := by rfl

/-- Decidable adjacency instance for `diamondTailGraph`. -/
scoped instance instDecidableRelDiamondTailAdj : DecidableRel diamondTailGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (diamondTailGraph_adj_iff u v)

/-- Concrete 5-vertex bowtie graph consisting of two vertex-sharing triangles `{0, 1, 2}` and
`{2, 3, 4}` meeting at the cut vertex `2`. -/
def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v := (u ≠ v ∧ u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (u ≠ v ∧ 2 ≤ u.1 ∧ 2 ≤ v.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hne, -⟩ | ⟨hne, -⟩ <;> exact hne rfl⟩

/-- Definitional expansion of `bowtieGraph`. -/
theorem bowtieGraph_def (u v : Fin 5) :
    bowtieGraph.Adj u v =
      ((u ≠ v ∧ u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (u ≠ v ∧ 2 ≤ u.1 ∧ 2 ≤ v.1)) := by rfl

@[simp, grind =]
theorem bowtieGraph_adj_iff (u v : Fin 5) :
    bowtieGraph.Adj u v ↔
      (u ≠ v ∧ u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (u ≠ v ∧ 2 ≤ u.1 ∧ 2 ≤ v.1) := by rfl

/-- Decidable adjacency instance for `bowtieGraph`. -/
scoped instance instDecidableRelBowtieAdj : DecidableRel bowtieGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (bowtieGraph_adj_iff u v)

/-- Benchmark with triangles and non-trivial loop propagation: `diamondTailGraph` contains the
overlapping triangles `{0, 1, 2}` and `{1, 2, 3}`, `convexTwoPartitionCubic` computes
`({0, 1, 2, 3}, {4})`, and `convexTwoPartition` succeeds with `deltaPartitionNum = 2`. -/
theorem diamondTailGraph_has_triangles_and_partition :
    diamondTailGraph.IsNClique 3 ({0, 1, 2} : Finset (Fin 5)) ∧
      diamondTailGraph.IsNClique 3 ({1, 2, 3} : Finset (Fin 5)) ∧
      (convexTwoPartitionCubic 5 diamondTailGraph).1 = some ({0, 1, 2, 3}, {4}) ∧
      (convexTwoPartition diamondTailGraph).isSome = true ∧
      deltaPartitionNum diamondTailGraph = 2 := by
  have hc : diamondTailGraph.IsNClique 3 ({0, 1, 2} : Finset (Fin 5)) ∧
      diamondTailGraph.IsNClique 3 ({1, 2, 3} : Finset (Fin 5)) ∧
      (convexTwoPartitionCubic 5 diamondTailGraph).1 = some ({0, 1, 2, 3}, {4}) := by decide
  have hrun := convexTwoPartitionCubic_specRun (by decide : 2 ≤ 5) diamondTailGraph
  rw [hc.2.2] at hrun
  have hcard : 2 ≤ Fintype.card (Fin 5) := by decide
  have hex : ∃ U_fam : Fin 2 → Set (Fin 5), IsDeltaConvexPartition diamondTailGraph 2 U_fam :=
    ⟨_, (convexTwoPartitionSpecRun_some_imp hcard hrun).2⟩
  have hisSome : (convexTwoPartition diamondTailGraph).isSome = true :=
    (convexTwoPartition_isSome_iff hcard).mpr hex
  exact ⟨hc.1, hc.2.1, hc.2.2, hisSome,
    (convexTwoPartition_isSome_iff_deltaPartitionNum_eq_two hcard).mp hisSome⟩

/-- Negative benchmarks with triangles: both the complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`)
and the non-complete planar `bowtieGraph` on `Fin 5` admit no $\Delta$-convex `2`-partition, and
`convexTwoPartition` as well as `convexTwoPartitionCubic` return `none`. -/
theorem k4_and_bowtieGraph_no_convex_two_partition :
    bowtieGraph.IsNClique 3 ({0, 1, 2} : Finset (Fin 5)) ∧
      bowtieGraph.IsNClique 3 ({2, 3, 4} : Finset (Fin 5)) ∧
      (convexTwoPartitionCubic 4 (⊤ : SimpleGraph (Fin 4))).1 = none ∧
      convexTwoPartition (⊤ : SimpleGraph (Fin 4)) = none ∧
      (convexTwoPartitionCubic 5 bowtieGraph).1 = none ∧
      convexTwoPartition bowtieGraph = none := by
  have hc : bowtieGraph.IsNClique 3 ({0, 1, 2} : Finset (Fin 5)) ∧
      bowtieGraph.IsNClique 3 ({2, 3, 4} : Finset (Fin 5)) ∧
      (convexTwoPartitionCubic 4 (⊤ : SimpleGraph (Fin 4))).1 = none ∧
      (convexTwoPartitionCubic 5 bowtieGraph).1 = none := by decide
  have hr4 := convexTwoPartitionCubic_specRun (by decide : 2 ≤ 4) (⊤ : SimpleGraph (Fin 4))
  rw [hc.2.2.1] at hr4
  have hc4 : 2 ≤ Fintype.card (Fin 4) := by decide
  have hn4 := (convexTwoPartition_eq_none_iff hc4).mpr
    ((convexTwoPartitionSpecRun_none_iff hc4).mp hr4)
  have hr5 := convexTwoPartitionCubic_specRun (by decide : 2 ≤ 5) bowtieGraph
  rw [hc.2.2.2] at hr5
  have hc5 : 2 ≤ Fintype.card (Fin 5) := by decide
  have hn5 := (convexTwoPartition_eq_none_iff hc5).mpr
    ((convexTwoPartitionSpecRun_none_iff hc5).mp hr5)
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hn4, hc.2.2.2, hn5⟩

end Benchmarks

end Papers.arxiv_2501_16960
