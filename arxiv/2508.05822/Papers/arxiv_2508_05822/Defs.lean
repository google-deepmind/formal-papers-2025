module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Sven Leyffer, and Miles
   Bakenhus, "Augmentation Algorithms for Integer Programs with Total Variation-like
   Regularization", arXiv:2508.05822 (2025-08-20), https://arxiv.org/abs/2508.05822v2.
   Copyright © 2025 Dominic Yang, Sven Leyffer, Miles Bakenhus. Retained manuscript notice:
   created by UChicago Argonne, LLC, Operator of Argonne National Laboratory, under U.S. DOE
   Contract No. DE-AC02-06CH11357, with retained U.S. Government worldwide license.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical definitions, statements, and proofs adapted and
   formalized in Lean 4; no endorsement by the original authors, Argonne National Laboratory, the
   U.S. Department of Energy, or arXiv is implied.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Optimization.IntegerProgramming.GraverBasis

/-!
# Foundations of Total Variation-Regularized Integer Programs on Digraphs

Core graph-theoretic, optimization, constraint-matrix, and relaxation definitions for integer
programs with total variation-like regularization on directed graphs (`Digraph V`) from Dominic
Yang, Sven Leyffer, and Miles Bakenhus, *"Augmentation Algorithms for Integer Programs with Total
Variation-like Regularization"* (`arXiv:2508.05822`, Sections 1–2.4):

1. **Directed arcs, cuts, characteristic vectors, and induced weak connectivity**: `Arc`,
   `charVec`, `outCut`, `inCut`, `cutBoundary`, `InducesWeaklyConnected`, weak component extraction,
   and proper-subset boundary arc existence. (Note: `CoAP_submission.tex` line 325 writes
   $\delta^+(S) = \{uv \in \mathcal{E} : u \in S\}$ omitting $v \notin S$, whereas line 474 in the
   proof of Lemma 2 explicitly clarifies $u \in S$ and $v \notin S$; we use the standard directed
   cut definition matching Lemma 2 and Theorem 8.)
2. **Separable convex total variation programs and benchmark specializations**: `intBox`,
   `tvVertexTerm`, `tvEdgeTerm`, `tvObjective`, `tvBudget`, `tvFeasibleSet`,
   `IsUnconstrainedOptimal`, `IsConstrainedOptimal`, `gridDigraph`, and convex benchmark terms for
   image reconstruction and $\ell_1$-trust-region subproblems.
3. **Constraint matrices, kernels, relaxation polyhedra, and lifted Graver augmentation**:
   `coboundaryMatrix`, `tvConstraintMatrix` ($A_{\mathrm{TV}} = [B \;\; -I]$), `tvSplitMatrix`
   ($A_{\mathrm{TV}}' = [B \;\; -I \;\; I]$), `tvRelaxationPolytope`, `tvSplitPolyhedron`,
   `tvLift`, `tvSubLower`, `tvSubUpper`, `tvSeparableTerm`, `tvSubFeasibleSet`, and
   `tvGraverAugment`.
-/

public section

namespace Papers.arxiv_2508_05822

open scoped Matrix

/-! ### Directed arcs, characteristic vectors, cuts, and induced weak connectivity -/

section ArcsCutsConnectivity
variable {V : Type*}

/-- Bundled directed arcs `(u, v)` of a digraph `D : Digraph V` satisfying `D.Adj u v`. -/
abbrev Arc (D : Digraph V) : Type _ := {e : V × V // D.Adj e.1 e.2}

/-- Every arc of a loopless digraph has distinct tail and head vertices. -/
theorem arc_ne {D : Digraph V} (hD : D.IsLoopless) (e : Arc D) : e.1.1 ≠ e.1.2 :=
  hD.ne_of_adj e.2

/-- On a finite vertex type with decidable adjacency, `Fintype.card (Arc D) = D.arcCount`. -/
theorem card_arc [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype.card (Arc D) = D.arcCount := by
  rw [D.arcCount_eq_card_filter, Fintype.card_subtype]

/-- The `{0, 1}`-valued integer characteristic vector $\chi_S : \iota \to \mathbb{Z}$ of `S`. -/
noncomputable def charVec {ι : Type*} (S : Set ι) : ι → ℤ := by
  classical exact fun i ↦ if i ∈ S then 1 else 0

lemma charVec_def {ι : Type*} (S : Set ι) : charVec S = Set.indicator S 1 := by
  ext i; classical simp [charVec, Set.indicator_apply]

@[simp, grind =] theorem charVec_apply {ι : Type*} (S : Set ι) (i : ι) [Decidable (i ∈ S)] :
    charVec S i = if i ∈ S then 1 else 0 := by
  rw [charVec_def, Set.indicator_apply, Pi.one_apply]

/-- `charVec S` evaluates to `1` on elements of `S`. -/
theorem charVec_of_mem {ι : Type*} {S : Set ι} {i : ι} (hi : i ∈ S) : charVec S i = 1 := by
  classical simp [hi]

/-- `charVec S` evaluates to `0` outside `S`. -/
theorem charVec_of_notMem {ι : Type*} {S : Set ι} {i : ι} (hi : i ∉ S) : charVec S i = 0 := by
  classical simp [hi]

/-- The characteristic vector of the empty set is the zero vector. -/
@[simp] theorem charVec_empty {ι : Type*} : charVec (∅ : Set ι) = 0 := by ext; simp

/-- The characteristic vector of `Set.univ` is the constant `1` vector. -/
@[simp] theorem charVec_univ {ι : Type*} : charVec (Set.univ : Set ι) = 1 := by ext; simp

/-- Every coordinate of `charVec S` is nonnegative. -/
theorem charVec_nonneg {ι : Type*} (S : Set ι) (i : ι) : 0 ≤ charVec S i := by
  classical rw [charVec_apply]; split_ifs <;> omega

/-- Every coordinate of `charVec S` is at most `1`. -/
theorem charVec_le_one {ι : Type*} (S : Set ι) (i : ι) : charVec S i ≤ 1 := by
  classical rw [charVec_apply]; split_ifs <;> omega

/-- `charVec S` vanishes if and only if `S` is empty. -/
@[simp] theorem charVec_eq_zero_iff {ι : Type*} {S : Set ι} : charVec S = 0 ↔ S = ∅ := by
  classical
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_,
    by rintro rfl; exact charVec_empty⟩
  have hi' := congrFun h i; simp [hi] at hi'

/-- `charVec S` is nonzero if and only if `S` is nonempty. -/
theorem charVec_ne_zero_iff_nonempty {ι : Type*} {S : Set ι} : charVec S ≠ 0 ↔ S.Nonempty := by
  rw [ne_eq, charVec_eq_zero_iff, Set.nonempty_iff_ne_empty]

/-- Pointwise dominance `charVec T ≤ charVec S` holds if and only if `T ⊆ S`. -/
theorem charVec_subset_iff {ι : Type*} {T S : Set ι} : charVec T ≤ charVec S ↔ T ⊆ S := by
  classical
  refine ⟨fun h i hiT ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hiS; have hi := h i; simp [hiT, hiS] at hi
  · by_cases hiT : i ∈ T
    · simp [hiT, h hiT]
    · rw [charVec_of_notMem hiT]; exact charVec_nonneg S i

/-- Conformal dominance `ConformalLe (charVec T) (charVec S)` holds if and only if `T ⊆ S`. -/
theorem conformalLe_charVec_iff {ι : Type*} {T S : Set ι} :
    ConformalLe (charVec T) (charVec S) ↔ T ⊆ S := by
  classical
  refine ⟨fun h i hiT ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hiS; have hi := (h i).2; simp [hiT, hiS] at hi
  · by_cases hiT : i ∈ T
    · simp [hiT, h hiT]
    · simp [hiT]

/-- `charVec` is injective on sets. -/
theorem charVec_injective {ι : Type*} : Function.Injective (charVec (ι := ι)) :=
  fun _ _ h ↦ Set.Subset.antisymm (charVec_subset_iff.mp h.le) (charVec_subset_iff.mp h.ge)

/-- Outgoing directed cut $\delta^+(S)$: arcs of `D` leaving `S` and entering `Sᶜ`. -/
def outCut (D : Digraph V) (S : Set V) : Set (Arc D) := {e | e.1.1 ∈ S ∧ e.1.2 ∉ S}

lemma outCut_def (D : Digraph V) (S : Set V) :
    outCut D S = {e | e.1.1 ∈ S ∧ e.1.2 ∉ S} := by rfl

@[simp, grind =] theorem mem_outCut_iff {D : Digraph V} {S : Set V} {e : Arc D} :
    e ∈ outCut D S ↔ e.1.1 ∈ S ∧ e.1.2 ∉ S := by rfl

/-- Incoming directed cut $\delta^-(S)$: arcs of `D` leaving `Sᶜ` and entering `S`. -/
def inCut (D : Digraph V) (S : Set V) : Set (Arc D) := {e | e.1.1 ∉ S ∧ e.1.2 ∈ S}

lemma inCut_def (D : Digraph V) (S : Set V) :
    inCut D S = {e | e.1.1 ∉ S ∧ e.1.2 ∈ S} := by rfl

@[simp, grind =] theorem mem_inCut_iff {D : Digraph V} {S : Set V} {e : Arc D} :
    e ∈ inCut D S ↔ e.1.1 ∉ S ∧ e.1.2 ∈ S := by rfl

/-- Undirected cut boundary $\delta(S) = \delta^+(S) \cup \delta^-(S)$ of `S` in `Arc D`. -/
def cutBoundary (D : Digraph V) (S : Set V) : Set (Arc D) := outCut D S ∪ inCut D S

lemma cutBoundary_def (D : Digraph V) (S : Set V) :
    cutBoundary D S = outCut D S ∪ inCut D S := by rfl

@[simp, grind =] theorem mem_cutBoundary_iff {D : Digraph V} {S : Set V} {e : Arc D} :
    e ∈ cutBoundary D S ↔ (e.1.1 ∈ S ∧ e.1.2 ∉ S) ∨ (e.1.1 ∉ S ∧ e.1.2 ∈ S) := by rfl

/-- The outgoing and incoming cuts of any vertex set `S` are disjoint. -/
theorem disjoint_outCut_inCut (D : Digraph V) (S : Set V) :
    Disjoint (outCut D S) (inCut D S) :=
  Set.disjoint_left.mpr fun _ he₁ he₂ ↦ he₂.1 he₁.1

/-- Taking the outgoing cut of `Sᶜ` recovers the incoming cut of `S`. -/
@[simp] theorem outCut_compl (D : Digraph V) (S : Set V) : outCut D Sᶜ = inCut D S := by
  ext; simp

/-- Taking the incoming cut of `Sᶜ` recovers the outgoing cut of `S`. -/
@[simp] theorem inCut_compl (D : Digraph V) (S : Set V) : inCut D Sᶜ = outCut D S := by
  ext; simp

/-- The cut boundary is invariant under complementation. -/
@[simp] theorem cutBoundary_compl (D : Digraph V) (S : Set V) :
    cutBoundary D Sᶜ = cutBoundary D S := by ext; simp [or_comm]

/-- Discrete coboundary identity: `charVec S e.1.1 - charVec S e.1.2` equals
`charVec (outCut D S) e - charVec (inCut D S) e` for every arc `e : Arc D`. -/
theorem charVec_sub_eq_outCut_sub_inCut (D : Digraph V) (S : Set V) (e : Arc D) :
    charVec S e.1.1 - charVec S e.1.2 =
      charVec (outCut D S) e - charVec (inCut D S) e := by
  classical by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]

/-- `S` induces a weakly connected subdigraph of `D` when `(D.induce S).toSimpleGraphInclusive` is
connected (and in particular nonempty). -/
def InducesWeaklyConnected (D : Digraph V) (S : Set V) : Prop :=
  (D.induce S).toSimpleGraphInclusive.Connected

lemma inducesWeaklyConnected_def (D : Digraph V) (S : Set V) :
    InducesWeaklyConnected D S = (D.induce S).toSimpleGraphInclusive.Connected := by rfl

@[simp, grind =] theorem inducesWeaklyConnected_iff {D : Digraph V} {S : Set V} :
    InducesWeaklyConnected D S ↔ (D.induce S).toSimpleGraphInclusive.Connected := by rfl

/-- Every vertex set inducing a weakly connected subdigraph is nonempty. -/
theorem InducesWeaklyConnected.nonempty {D : Digraph V} {S : Set V}
    (hS : InducesWeaklyConnected D S) : S.Nonempty :=
  (SimpleGraph.Connected.nonempty hS).elim fun ⟨v, hv⟩ ↦ ⟨v, hv⟩

/-- Every singleton vertex set `{v}` induces a weakly connected subdigraph of `D`. -/
theorem inducesWeaklyConnected_singleton (D : Digraph V) (v : V) :
    InducesWeaklyConnected D {v} :=
  { preconnected := fun x y ↦ Subsingleton.elim x y ▸ .refl _, nonempty := ⟨⟨v, rfl⟩⟩ }

end ArcsCutsConnectivity

/-! ### General problem, objectives, optimality predicates, and benchmark specializations -/

section GeneralProblemAndBenchmarks

/-- The integer box domain $\{0, 1, \dots, Q\}^V = \mathrm{Icc}\,0\,(\mathrm{const}\,Q)$. -/
def intBox (V : Type*) (Q : ℕ) : Set (V → ℤ) := Set.Icc 0 (fun _ ↦ (Q : ℤ))

lemma intBox_def (V : Type*) (Q : ℕ) : intBox V Q = Set.Icc 0 (fun _ ↦ (Q : ℤ)) := by rfl

@[simp, grind =] theorem mem_intBox_iff {V : Type*} {Q : ℕ} {x : V → ℤ} :
    x ∈ intBox V Q ↔ ∀ v : V, 0 ≤ x v ∧ x v ≤ (Q : ℤ) := by
  simp [intBox, Set.mem_Icc, Pi.le_def, forall_and]

/-- On a finite vertex type `V`, the integer box `intBox V Q` is finite. -/
theorem finite_intBox (V : Type*) [Finite V] (Q : ℕ) : (intBox V Q).Finite := by
  rw [intBox_def, ← Set.pi_univ_Icc]; exact Set.Finite.pi fun _ ↦ Set.finite_Icc 0 (Q : ℤ)

/-- The zero vector belongs to `intBox V Q` for every `Q : ℕ`. -/
theorem zero_mem_intBox (V : Type*) (Q : ℕ) : (0 : V → ℤ) ∈ intBox V Q := by simp

/-- The integer box `intBox V Q` is always nonempty. -/
theorem intBox_nonempty (V : Type*) (Q : ℕ) : (intBox V Q).Nonempty := ⟨0, zero_mem_intBox V Q⟩

section FiniteObjectives
variable {V : Type*} [Fintype V]

/-- Separable vertex fidelity term $F(x) = \sum_{v \in V} F_v(x_v)$. -/
def tvVertexTerm (F : V → ℝ → ℝ) (x : V → ℤ) : ℝ := ∑ v : V, F v (x v : ℝ)

lemma tvVertexTerm_def (F : V → ℝ → ℝ) (x : V → ℤ) :
    tvVertexTerm F x = ∑ v : V, F v (x v : ℝ) := by rfl

@[simp, grind =] theorem tvVertexTerm_apply (F : V → ℝ → ℝ) (x : V → ℤ) :
    tvVertexTerm F x = ∑ v : V, F v (x v : ℝ) := by rfl

/-- Pairwise arc-difference regularization term $G(x) = \sum_{e \in \mathcal{E}} G_e(x_u - x_v)$. -/
def tvEdgeTerm (D : Digraph V) [DecidableRel D.Adj] (G : Arc D → ℝ → ℝ) (x : V → ℤ) : ℝ :=
  ∑ e : Arc D, G e ((x e.1.1 : ℝ) - (x e.1.2 : ℝ))

lemma tvEdgeTerm_def (D : Digraph V) [DecidableRel D.Adj] (G : Arc D → ℝ → ℝ) (x : V → ℤ) :
    tvEdgeTerm D G x = ∑ e : Arc D, G e ((x e.1.1 : ℝ) - (x e.1.2 : ℝ)) := by rfl

@[simp, grind =] theorem tvEdgeTerm_apply (D : Digraph V) [DecidableRel D.Adj]
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) :
    tvEdgeTerm D G x = ∑ e : Arc D, G e ((x e.1.1 : ℝ) - (x e.1.2 : ℝ)) := by rfl

/-- Combined objective $J(x) = F(x) + G(x)$ of the total variation-regularized integer program. -/
def tvObjective (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ)
    (x : V → ℤ) : ℝ := tvVertexTerm F x + tvEdgeTerm D G x

lemma tvObjective_def (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ)
    (x : V → ℤ) : tvObjective D F G x = tvVertexTerm F x + tvEdgeTerm D G x := by rfl

@[simp, grind =] theorem tvObjective_apply (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) :
    tvObjective D F G x =
      (∑ v : V, F v (x v : ℝ)) + ∑ e : Arc D, G e ((x e.1.1 : ℝ) - (x e.1.2 : ℝ)) := by rfl

/-- Separable budget functional $H(x) = \sum_{v \in V} H_v(x_v)$. -/
def tvBudget (H : V → ℝ → ℝ) (x : V → ℤ) : ℝ := ∑ v : V, H v (x v : ℝ)

lemma tvBudget_def (H : V → ℝ → ℝ) (x : V → ℤ) :
    tvBudget H x = ∑ v : V, H v (x v : ℝ) := by rfl

@[simp, grind =] theorem tvBudget_apply (H : V → ℝ → ℝ) (x : V → ℤ) :
    tvBudget H x = ∑ v : V, H v (x v : ℝ) := by rfl

/-- Budget-constrained feasible set $\{x \in \{0, \dots, Q\}^V \mid H(x) \le \Delta\}$. -/
def tvFeasibleSet (Q : ℕ) (H : V → ℝ → ℝ) (Δ : ℝ) : Set (V → ℤ) :=
  {x ∈ intBox V Q | tvBudget H x ≤ Δ}

lemma tvFeasibleSet_def (Q : ℕ) (H : V → ℝ → ℝ) (Δ : ℝ) :
    tvFeasibleSet Q H Δ = {x ∈ intBox V Q | tvBudget H x ≤ Δ} := by rfl

@[simp, grind =] theorem mem_tvFeasibleSet_iff {Q : ℕ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ} :
    x ∈ tvFeasibleSet Q H Δ ↔ x ∈ intBox V Q ∧ tvBudget H x ≤ Δ := by rfl

/-- Every budget-constrained feasible set `tvFeasibleSet Q H Δ` on a finite vertex type is finite.
-/
theorem finite_tvFeasibleSet (Q : ℕ) (H : V → ℝ → ℝ) (Δ : ℝ) :
    (tvFeasibleSet Q H Δ).Finite := (finite_intBox V Q).subset fun _ hx ↦ hx.1

/-- Global optimality predicate for the unconstrained integer program over `intBox V Q`. -/
def IsUnconstrainedOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) : Prop :=
  x ∈ intBox V Q ∧ ∀ y ∈ intBox V Q, tvObjective D F G x ≤ tvObjective D F G y

lemma isUnconstrainedOptimal_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) :
    IsUnconstrainedOptimal D Q F G x =
      (x ∈ intBox V Q ∧ ∀ y ∈ intBox V Q, tvObjective D F G x ≤ tvObjective D F G y) := by rfl

@[simp, grind =] theorem isUnconstrainedOptimal_iff {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {x : V → ℤ} :
    IsUnconstrainedOptimal D Q F G x ↔
      x ∈ intBox V Q ∧ ∀ y ∈ intBox V Q, tvObjective D F G x ≤ tvObjective D F G y := by rfl

/-- Global optimality predicate for the budget-constrained integer program over
`tvFeasibleSet Q H Δ`. -/
def IsConstrainedOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) (x : V → ℤ) : Prop :=
  x ∈ tvFeasibleSet Q H Δ ∧ ∀ y ∈ tvFeasibleSet Q H Δ, tvObjective D F G x ≤ tvObjective D F G y

lemma isConstrainedOptimal_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ) (x : V → ℤ) :
    IsConstrainedOptimal D Q F G H Δ x =
      (x ∈ tvFeasibleSet Q H Δ ∧
        ∀ y ∈ tvFeasibleSet Q H Δ, tvObjective D F G x ≤ tvObjective D F G y) := by rfl

@[simp, grind =] theorem isConstrainedOptimal_iff {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} {H : V → ℝ → ℝ} {Δ : ℝ} {x : V → ℤ} :
    IsConstrainedOptimal D Q F G H Δ x ↔
      x ∈ tvFeasibleSet Q H Δ ∧
        ∀ y ∈ tvFeasibleSet Q H Δ, tvObjective D F G x ≤ tvObjective D F G y := by rfl

/-- Every unconstrained total variation integer program on a finite digraph admits an optimal
solution in `intBox V Q`. -/
theorem exists_isUnconstrainedOptimal (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) :
    ∃ x : V → ℤ, IsUnconstrainedOptimal D Q F G x := by
  let hfin := finite_intBox V Q
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (tvObjective D F G)
    (hfin.toFinset_nonempty.mpr (intBox_nonempty V Q))
  exact ⟨x, hfin.mem_toFinset.mp hx, fun y hy ↦ hmin y (hfin.mem_toFinset.mpr hy)⟩

/-- Whenever `tvFeasibleSet Q H Δ` is nonempty, the budget-constrained integer program admits an
optimal solution. -/
theorem exists_isConstrainedOptimal_of_nonempty (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (H : V → ℝ → ℝ) (Δ : ℝ)
    (hne : (tvFeasibleSet Q H Δ).Nonempty) :
    ∃ x : V → ℤ, IsConstrainedOptimal D Q F G H Δ x := by
  let hfin := finite_tvFeasibleSet Q H Δ
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (tvObjective D F G)
    (hfin.toFinset_nonempty.mpr hne)
  exact ⟨x, hfin.mem_toFinset.mp hx, fun y hy ↦ hmin y (hfin.mem_toFinset.mpr hy)⟩

end FiniteObjectives

/-- Directed $M \times N$ grid graph on `Fin M × Fin N` with horizontal arcs $(i, j) \to (i, j + 1)$
and vertical arcs $(i, j) \to (i + 1, j)$. -/
@[expose] def gridDigraph (M N : ℕ) : Digraph (Fin M × Fin N) where
  Adj p q := (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2)

lemma gridDigraph_def (M N : ℕ) :
    gridDigraph M N =
      ⟨fun p q ↦ (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2)⟩ := by rfl

@[simp, grind =] theorem gridDigraph_adj {M N : ℕ} (p q : Fin M × Fin N) :
    (gridDigraph M N).Adj p q ↔
      (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) := by rfl

/-- Computable decidability of adjacency in `gridDigraph M N`. -/
instance instDecidableRelGridDigraphAdj (M N : ℕ) :
    DecidableRel (gridDigraph M N).Adj :=
  fun _ _ ↦ instDecidableOr

/-- The grid digraph `gridDigraph M N` is oriented (asymmetric). -/
theorem isOriented_gridDigraph (M N : ℕ) : (gridDigraph M N).IsOriented := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ (⟨_, h1⟩ | ⟨h1, _⟩) (⟨_, h2⟩ | ⟨h2, _⟩) <;> dsimp at * <;> omega

/-- The grid digraph `gridDigraph M N` is loopless. -/
theorem isLoopless_gridDigraph (M N : ℕ) : (gridDigraph M N).IsLoopless :=
  (isOriented_gridDigraph M N).isLoopless

/-- Explicit equivalence partitioning `Arc (gridDigraph M N)` into horizontal arcs
`(i, j) → (i, j + 1)` and vertical arcs `(i, j) → (i + 1, j)`. -/
def gridArcEquiv (M N : ℕ) :
    Arc (gridDigraph M N) ≃ (Fin M × Fin (N - 1)) ⊕ (Fin (M - 1) × Fin N) where
  toFun e :=
    if h : e.1.1.1 = e.1.2.1 ∧ e.1.1.2.1 + 1 = e.1.2.2.1 then
      .inl (e.1.1.1, ⟨e.1.1.2.1, by omega⟩)
    else
      .inr (⟨e.1.1.1.1, by
        have hadj := (gridDigraph_adj e.1.1 e.1.2).mp e.2
        rcases hadj with h1 | ⟨hi, _⟩
        · exact (h h1).elim
        · omega⟩, e.1.1.2)
  invFun
    | .inl (i, j) => ⟨((i, ⟨j.1, by omega⟩), (i, ⟨j.1 + 1, by omega⟩)), .inl ⟨rfl, rfl⟩⟩
    | .inr (i, j) => ⟨((⟨i.1, by omega⟩, j), (⟨i.1 + 1, by omega⟩, j)), .inr ⟨rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩
    dsimp
    split_ifs with h
    · rcases h with ⟨rfl, hj⟩
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Fin.ext hj)))
    · have hadj' : (i₁ = i₂ ∧ j₁.1 + 1 = j₂.1) ∨ (i₁.1 + 1 = i₂.1 ∧ j₁ = j₂) :=
        (gridDigraph_adj (i₁, j₁) (i₂, j₂)).mp hadj
      rcases hadj' with h1 | ⟨hi, hj⟩
      · exact (h h1).elim
      · subst hj
        exact Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext hi) rfl))
  right_inv := by
    rintro (⟨i, j⟩ | ⟨i, j⟩) <;> dsimp <;> split_ifs with h
    · rfl
    · exact (h ⟨rfl, rfl⟩).elim
    · have := h.1; simp at this
    · rfl

/-- Arc cardinality `M * (N - 1) + (M - 1) * N` of `gridDigraph M N`. -/
theorem card_arc_gridDigraph (M N : ℕ) :
    Fintype.card (Arc (gridDigraph M N)) = M * (N - 1) + (M - 1) * N := by
  rw [Fintype.card_congr (gridArcEquiv M N), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

section BenchmarkTerms
variable {V : Type*}

/-- Quadratic data-fidelity term $(t - \hat{x}_v)^2$ of the image reconstruction problem. -/
def imageFidelityTerm (xHat : V → ℝ) (v : V) (t : ℝ) : ℝ := (t - xHat v) ^ 2

lemma imageFidelityTerm_def (xHat : V → ℝ) (v : V) (t : ℝ) :
    imageFidelityTerm xHat v t = (t - xHat v) ^ 2 := by rfl

@[simp, grind =] theorem imageFidelityTerm_apply (xHat : V → ℝ) (v : V) (t : ℝ) :
    imageFidelityTerm xHat v t = (t - xHat v) ^ 2 := by rfl

/-- `imageFidelityTerm xHat v` is convex on `ℝ`. -/
theorem convexOn_imageFidelityTerm (xHat : V → ℝ) (v : V) :
    ConvexOn ℝ Set.univ (imageFidelityTerm xHat v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, imageFidelityTerm_apply]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hnn : 0 ≤ a * (1 - a) * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * (x - xHat v) ^ 2 + (1 - a) * (y - xHat v) ^ 2 -
      (a * x + (1 - a) * y - xHat v) ^ 2 = a * (1 - a) * (x - y) ^ 2 := by ring
  linarith

/-- Weighted anisotropic total variation edge penalty $\alpha |d|$ on an arc of `D`. -/
def tvAbsEdgeTerm {D : Digraph V} (α : ℝ) (_ : Arc D) (d : ℝ) : ℝ := α * |d|

lemma tvAbsEdgeTerm_def {D : Digraph V} (α : ℝ) (e : Arc D) (d : ℝ) :
    tvAbsEdgeTerm α e d = α * |d| := by rfl

@[simp, grind =] theorem tvAbsEdgeTerm_apply {D : Digraph V} (α : ℝ) (e : Arc D) (d : ℝ) :
    tvAbsEdgeTerm α e d = α * |d| := by rfl

/-- For `0 ≤ α`, `tvAbsEdgeTerm α e` is convex on `ℝ`. -/
theorem convexOn_tvAbsEdgeTerm {D : Digraph V} {α : ℝ} (hα : 0 ≤ α) (e : Arc D) :
    ConvexOn ℝ Set.univ (tvAbsEdgeTerm α e) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, tvAbsEdgeTerm_apply]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left habs hα]

/-- Unit-slope linear budget term $H_v(t) = t$ of the image reconstruction material budget. -/
def linearBudgetTerm (_ : V) (t : ℝ) : ℝ := t

lemma linearBudgetTerm_def (v : V) (t : ℝ) : linearBudgetTerm v t = t := by rfl

@[simp, grind =] theorem linearBudgetTerm_apply (v : V) (t : ℝ) :
    linearBudgetTerm v t = t := by rfl

/-- `linearBudgetTerm v` is convex on `ℝ`. -/
theorem convexOn_linearBudgetTerm (v : V) : ConvexOn ℝ Set.univ (linearBudgetTerm v) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩

/-- Linearized vertex fidelity term $c_v t$ of the trust-region-constrained subproblem. -/
def linearFidelityTerm (c : V → ℝ) (v : V) (t : ℝ) : ℝ := c v * t

lemma linearFidelityTerm_def (c : V → ℝ) (v : V) (t : ℝ) :
    linearFidelityTerm c v t = c v * t := by rfl

@[simp, grind =] theorem linearFidelityTerm_apply (c : V → ℝ) (v : V) (t : ℝ) :
    linearFidelityTerm c v t = c v * t := by rfl

/-- `linearFidelityTerm c v` is convex on `ℝ`. -/
theorem convexOn_linearFidelityTerm (c : V → ℝ) (v : V) :
    ConvexOn ℝ Set.univ (linearFidelityTerm c v) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [smul_eq_mul, linearFidelityTerm_apply]; linarith⟩

/-- Coordinatewise $\ell_1$ trust-region term $|t - \hat{x}_v|$ centered at `xHat : V → ℤ`. -/
def l1TrustRegionTerm (xHat : V → ℤ) (v : V) (t : ℝ) : ℝ := |t - (xHat v : ℝ)|

lemma l1TrustRegionTerm_def (xHat : V → ℤ) (v : V) (t : ℝ) :
    l1TrustRegionTerm xHat v t = |t - (xHat v : ℝ)| := by rfl

@[simp, grind =] theorem l1TrustRegionTerm_apply (xHat : V → ℤ) (v : V) (t : ℝ) :
    l1TrustRegionTerm xHat v t = |t - (xHat v : ℝ)| := by rfl

/-- `l1TrustRegionTerm xHat v` is convex on `ℝ`. -/
theorem convexOn_l1TrustRegionTerm (xHat : V → ℤ) (v : V) :
    ConvexOn ℝ Set.univ (l1TrustRegionTerm xHat v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, l1TrustRegionTerm_apply]
  have hb' : b = 1 - a := by linarith
  have hsplit : a * x + b * y - (xHat v : ℝ) =
      a * (x - (xHat v : ℝ)) + b * (y - (xHat v : ℝ)) := by subst hb'; ring
  rw [hsplit]
  calc
    |a * (x - (xHat v : ℝ)) + b * (y - (xHat v : ℝ))|
        ≤ |a * (x - (xHat v : ℝ))| + |b * (y - (xHat v : ℝ))| := abs_add_le _ _
    _ = a * |x - (xHat v : ℝ)| + b * |y - (xHat v : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `l1TrustRegionTerm xHat v` vanishes at `(xHat v : ℝ)` and achieves its global minimum there. -/
theorem isMinOn_l1TrustRegionTerm (xHat : V → ℤ) (v : V) :
    l1TrustRegionTerm xHat v (xHat v : ℝ) = 0 ∧
      IsMinOn (l1TrustRegionTerm xHat v) Set.univ (xHat v : ℝ) :=
  ⟨by simp, fun _ _ ↦ by simp⟩

/-- Explicit double-sum identity for the image reconstruction objective `(3)` on `gridDigraph M N`:
`tvObjective (gridDigraph M N) (imageFidelityTerm xHat) (tvAbsEdgeTerm α) x` equals
`∑ i, ∑ j, (x_{i,j} - xHat_{i,j})^2 + α * (∑ i, ∑ j, |x_{i,j+1} - x_{i,j}| +
  ∑ i, ∑ j, |x_{i+1,j} - x_{i,j}|)`. -/
theorem tvObjective_gridDigraph_imageReconstruction (M N : ℕ) (xHat : Fin M × Fin N → ℝ)
    (α : ℝ) (x : Fin M × Fin N → ℤ) :
    tvObjective (gridDigraph M N) (imageFidelityTerm xHat) (tvAbsEdgeTerm α) x =
      (∑ i : Fin M, ∑ j : Fin N, ((x (i, j) : ℝ) - xHat (i, j)) ^ 2) +
        α * ((∑ i : Fin M, ∑ j : Fin (N - 1),
            |(x (i, ⟨j.1 + 1, by omega⟩) : ℝ) - (x (i, ⟨j.1, by omega⟩) : ℝ)|) +
          ∑ i : Fin (M - 1), ∑ j : Fin N,
            |(x (⟨i.1 + 1, by omega⟩, j) : ℝ) - (x (⟨i.1, by omega⟩, j) : ℝ)|) := by
  rw [tvObjective_apply, Fintype.sum_prod_type]
  congr 1
  let g : (Fin M × Fin (N - 1)) ⊕ (Fin (M - 1) × Fin N) → ℝ :=
    Sum.elim
      (fun p ↦ α * |(x (p.1, ⟨p.2.1 + 1, by omega⟩) : ℝ) - (x (p.1, ⟨p.2.1, by omega⟩) : ℝ)|)
      (fun p ↦ α * |(x (⟨p.1.1 + 1, by omega⟩, p.2) : ℝ) - (x (⟨p.1.1, by omega⟩, p.2) : ℝ)|)
  have heq : ∀ e : Arc (gridDigraph M N),
      tvAbsEdgeTerm α e ((x e.1.1 : ℝ) - (x e.1.2 : ℝ)) = g (gridArcEquiv M N e) := by
    rintro ⟨⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩, hadj⟩
    dsimp [gridArcEquiv, g]
    split_ifs with h
    · rcases h with ⟨rfl, hj⟩
      have hj_eq : (⟨j₁.1 + 1, by omega⟩ : Fin N) = j₂ := Fin.ext hj
      simp only [Sum.elim_inl, tvAbsEdgeTerm_apply, hj_eq, Fin.eta, abs_sub_comm]
    · have hadj' : (i₁ = i₂ ∧ j₁.1 + 1 = j₂.1) ∨ (i₁.1 + 1 = i₂.1 ∧ j₁ = j₂) :=
        (gridDigraph_adj (i₁, j₁) (i₂, j₂)).mp hadj
      rcases hadj' with h1 | ⟨hi, hj⟩
      · exact (h h1).elim
      · subst hj
        have hi_eq : (⟨i₁.1 + 1, by omega⟩ : Fin M) = i₂ := Fin.ext hi
        simp only [Sum.elim_inr, tvAbsEdgeTerm_apply, hi_eq, Fin.eta, abs_sub_comm]
  change (∑ e : Arc (gridDigraph M N), tvAbsEdgeTerm α e ((x e.1.1 : ℝ) - (x e.1.2 : ℝ))) = _
  rw [Fintype.sum_equiv (gridArcEquiv M N) _ g heq, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  dsimp [g]
  simp only [← Finset.mul_sum, ← mul_add]

/-- Explicit double-sum identity for the linear material budget constraint `(4)` on
`gridDigraph M N`. -/
theorem tvBudget_gridDigraph_linearBudget (M N : ℕ) (x : Fin M × Fin N → ℤ) :
    tvBudget linearBudgetTerm x = ∑ i : Fin M, ∑ j : Fin N, (x (i, j) : ℝ) := by
  rw [tvBudget_apply, Fintype.sum_prod_type]
  rfl

/-- Explicit formula for the trust-region subproblem objective `(5)`. -/
theorem tvObjective_trustRegion [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (c : V → ℝ)
    (α : ℝ) (x : V → ℤ) :
    tvObjective D (linearFidelityTerm c) (tvAbsEdgeTerm α) x =
      (∑ v : V, c v * (x v : ℝ)) + α * ∑ e : Arc D, |(x e.1.1 : ℝ) - (x e.1.2 : ℝ)| := by
  rw [tvObjective_apply, Finset.mul_sum]
  rfl

end BenchmarkTerms
end GeneralProblemAndBenchmarks

/-! ### Constraint matrices, relaxation polyhedra, and lifted Graver augmentation -/

section ConstraintMatricesAndRelaxations
variable {V : Type*}

/-- The discrete coboundary matrix $B \in \mathbb{Z}^{\mathcal{E} \times V}$ of `D`, with `+1` at
`e.1.1`, `-1` at `e.1.2` (when distinct from `e.1.1`), and `0` elsewhere. -/
noncomputable def coboundaryMatrix (D : Digraph V) : Matrix (Arc D) V ℤ := by
  classical exact Matrix.of fun e w ↦ if e.1.1 = w then 1 else if e.1.2 = w then -1 else 0

@[simp, grind =] theorem coboundaryMatrix_apply (D : Digraph V) (e : Arc D) (w : V)
    [Decidable (e.1.1 = w)] [Decidable (e.1.2 = w)] :
    coboundaryMatrix D e w = if e.1.1 = w then 1 else if e.1.2 = w then -1 else 0 := by
  classical dsimp [coboundaryMatrix]; split_ifs <;> rfl

lemma coboundaryMatrix_def [DecidableEq V] (D : Digraph V) :
    coboundaryMatrix D =
      Matrix.of fun e w ↦ if e.1.1 = w then 1 else if e.1.2 = w then -1 else 0 := by
  ext e w; simp only [coboundaryMatrix_apply, Matrix.of_apply]

private lemma coboundary_sum_eq_sub {R : Type*} [Ring R] [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (x : V → R) (e : Arc D) :
    ∑ w : V, (coboundaryMatrix D e w : R) * x w = x e.1.1 - x e.1.2 := by
  classical
  have hne : e.1.1 ≠ e.1.2 := arc_ne hD e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.1.2⟩),
    Finset.sum_eq_zero]
  · simp [hne, sub_eq_add_neg]
  · intro w hw; rcases Finset.mem_erase.mp hw with ⟨hw2, hw'⟩
    simp [(Finset.mem_erase.mp hw').1.symm, hw2.symm]

/-- On a loopless finite digraph, `(coboundaryMatrix D *ᵥ x) e = x e.1.1 - x e.1.2`. -/
theorem coboundaryMatrix_mulVec [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (x : V → ℤ) (e : Arc D) :
    (coboundaryMatrix D *ᵥ x) e = x e.1.1 - x e.1.2 := by
  simpa [Matrix.mulVec, dotProduct] using coboundary_sum_eq_sub hD x e

/-- Over `ℝ`, `((coboundaryMatrix D).map (Int.cast : ℤ → ℝ) *ᵥ x) e = x e.1.1 - x e.1.2`. -/
theorem coboundaryMatrix_real_mulVec [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (x : V → ℝ) (e : Arc D) :
    (((coboundaryMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ x) e = x e.1.1 - x e.1.2 := by
  simpa [Matrix.mulVec, dotProduct] using coboundary_sum_eq_sub hD x e

/-- On a loopless finite digraph, `coboundaryMatrix D *ᵥ charVec S` equals
`charVec (outCut D S) - charVec (inCut D S)`. -/
theorem coboundaryMatrix_mulVec_charVec [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (S : Set V) :
    coboundaryMatrix D *ᵥ charVec S = charVec (outCut D S) - charVec (inCut D S) := by
  ext e; rw [coboundaryMatrix_mulVec hD, Pi.sub_apply, charVec_sub_eq_outCut_sub_inCut]

/-- Augmented total variation constraint matrix $A_{\mathrm{TV}} = [B \;\; -I]$ indexed by
`Arc D × (V ⊕ Arc D)`. -/
noncomputable def tvConstraintMatrix (D : Digraph V) : Matrix (Arc D) (V ⊕ Arc D) ℤ := by
  classical exact Matrix.fromCols (coboundaryMatrix D) (-(1 : Matrix (Arc D) (Arc D) ℤ))

@[simp, grind =] theorem tvConstraintMatrix_inl (D : Digraph V) (e : Arc D) (w : V) :
    tvConstraintMatrix D e (.inl w) = coboundaryMatrix D e w := by rfl

@[simp, grind =] theorem tvConstraintMatrix_inr (D : Digraph V) (e e' : Arc D)
    [Decidable (e = e')] :
    tvConstraintMatrix D e (.inr e') = if e = e' then -1 else 0 := by
  classical change -(1 : Matrix (Arc D) (Arc D) ℤ) e e' = _
  simp only [Matrix.one_apply]; split_ifs <;> rfl

lemma tvConstraintMatrix_def [DecidableEq V] (D : Digraph V) :
    tvConstraintMatrix D =
      Matrix.fromCols (coboundaryMatrix D) (-(1 : Matrix (Arc D) (Arc D) ℤ)) := by
  ext e j; cases j
  · rfl
  · simp only [tvConstraintMatrix_inr, Matrix.fromCols_apply_inr, Matrix.neg_apply,
      Matrix.one_apply]; split_ifs <;> rfl

/-- Split total variation constraint matrix $A_{\mathrm{TV}}' = [B \;\; -I \;\; I]$ indexed by
`Arc D × (V ⊕ Arc D ⊕ Arc D)`. -/
noncomputable def tvSplitMatrix (D : Digraph V) : Matrix (Arc D) (V ⊕ Arc D ⊕ Arc D) ℤ := by
  classical
  exact Matrix.fromCols (coboundaryMatrix D)
    (Matrix.fromCols (-(1 : Matrix (Arc D) (Arc D) ℤ)) (1 : Matrix (Arc D) (Arc D) ℤ))

@[simp, grind =] theorem tvSplitMatrix_inl (D : Digraph V) (e : Arc D) (w : V) :
    tvSplitMatrix D e (.inl w) = coboundaryMatrix D e w := by rfl

@[simp, grind =] theorem tvSplitMatrix_inr_inl (D : Digraph V) (e e' : Arc D)
    [Decidable (e = e')] :
    tvSplitMatrix D e (.inr (.inl e')) = if e = e' then -1 else 0 := by
  classical change -(1 : Matrix (Arc D) (Arc D) ℤ) e e' = _
  simp only [Matrix.one_apply]; split_ifs <;> rfl

@[simp, grind =] theorem tvSplitMatrix_inr_inr (D : Digraph V) (e e' : Arc D)
    [Decidable (e = e')] :
    tvSplitMatrix D e (.inr (.inr e')) = if e = e' then 1 else 0 := by
  classical change (1 : Matrix (Arc D) (Arc D) ℤ) e e' = _
  simp only [Matrix.one_apply]; split_ifs <;> rfl

lemma tvSplitMatrix_def [DecidableEq V] (D : Digraph V) :
    tvSplitMatrix D =
      Matrix.fromCols (coboundaryMatrix D)
        (Matrix.fromCols (-(1 : Matrix (Arc D) (Arc D) ℤ)) (1 : Matrix (Arc D) (Arc D) ℤ)) := by
  ext e j; rcases j with _ | (_ | _)
  · rfl
  · simp only [tvSplitMatrix_inr_inl, Matrix.fromCols_apply_inr, Matrix.fromCols_apply_inl,
      Matrix.neg_apply, Matrix.one_apply]; split_ifs <;> rfl
  · simp only [tvSplitMatrix_inr_inr, Matrix.fromCols_apply_inr, Matrix.one_apply]

/-- Pointwise evaluation of `tvConstraintMatrix D *ᵥ z` on a loopless finite digraph. -/
theorem tvConstraintMatrix_mulVec [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (z : V ⊕ Arc D → ℤ) (e : Arc D) :
    (tvConstraintMatrix D *ᵥ z) e = z (.inl e.1.1) - z (.inl e.1.2) - z (.inr e) := by
  classical
  have h1 : (tvConstraintMatrix D *ᵥ z) e =
      (coboundaryMatrix D *ᵥ (z ∘ Sum.inl)) e - z (.inr e) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
      tvConstraintMatrix_inl, tvConstraintMatrix_inr, ite_mul, neg_one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [h1, coboundaryMatrix_mulVec hD]; rfl

/-- Characterization of the integer kernel of `tvConstraintMatrix D`: `(x, a)` lies in the kernel
if and only if `a e = x e.1.1 - x e.1.2` for every arc `e : Arc D`. -/
theorem mem_ker_tvConstraintMatrix_iff [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {z : V ⊕ Arc D → ℤ} :
    z ∈ LinearMap.ker (tvConstraintMatrix D).mulVecLin ↔
      ∀ e : Arc D, z (.inr e) = z (.inl e.1.1) - z (.inl e.1.2) := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
    tvConstraintMatrix_mulVec hD]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Pointwise evaluation of `tvSplitMatrix D *ᵥ z` on a loopless finite digraph. -/
theorem tvSplitMatrix_mulVec [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (z : V ⊕ Arc D ⊕ Arc D → ℤ) (e : Arc D) :
    (tvSplitMatrix D *ᵥ z) e =
      z (.inl e.1.1) - z (.inl e.1.2) - z (.inr (.inl e)) + z (.inr (.inr e)) := by
  classical
  have h1 : (tvSplitMatrix D *ᵥ z) e =
      (coboundaryMatrix D *ᵥ (z ∘ Sum.inl)) e - z (.inr (.inl e)) + z (.inr (.inr e)) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
      tvSplitMatrix_inl, tvSplitMatrix_inr_inl, tvSplitMatrix_inr_inr, ite_mul, neg_one_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [h1, coboundaryMatrix_mulVec hD]; rfl

/-- Characterization of the integer kernel of `tvSplitMatrix D`: `(x, a⁺, a⁻)` lies in the kernel
if and only if `x e.1.1 - x e.1.2 = a⁺ e - a⁻ e` for every arc `e : Arc D`. -/
theorem mem_ker_tvSplitMatrix_iff [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {z : V ⊕ Arc D ⊕ Arc D → ℤ} :
    z ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin ↔
      ∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e)) := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
    tvSplitMatrix_mulVec hD]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Linear-relaxation polytope $\mathcal{P}_{A_{\mathrm{TV}}}$ of the substituted problem `(7)`. -/
def tvRelaxationPolytope (D : Digraph V) (Q : ℕ) : Set ((V ⊕ Arc D) → ℝ) :=
  {z | (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr e)) ∧
    ∀ v : V, 0 ≤ z (.inl v) ∧ z (.inl v) ≤ (Q : ℝ)}

lemma tvRelaxationPolytope_def (D : Digraph V) (Q : ℕ) :
    tvRelaxationPolytope D Q =
      {z | (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr e)) ∧
        ∀ v : V, 0 ≤ z (.inl v) ∧ z (.inl v) ≤ (Q : ℝ)} := by rfl

@[simp, grind =] theorem mem_tvRelaxationPolytope_iff {D : Digraph V} {Q : ℕ}
    {z : (V ⊕ Arc D) → ℝ} :
    z ∈ tvRelaxationPolytope D Q ↔
      (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr e)) ∧
        ∀ v : V, 0 ≤ z (.inl v) ∧ z (.inl v) ≤ (Q : ℝ) := by rfl

/-- Linear-relaxation polyhedron $\mathcal{P}_{A_{\mathrm{TV}}'}$ of the split TV problem `(9)`. -/
def tvSplitPolyhedron (D : Digraph V) (Q : ℕ) : Set ((V ⊕ Arc D ⊕ Arc D) → ℝ) :=
  {z | (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e))) ∧
    (∀ v : V, 0 ≤ z (.inl v) ∧ z (.inl v) ≤ (Q : ℝ)) ∧
    ∀ e : Arc D, 0 ≤ z (.inr (.inl e)) ∧ 0 ≤ z (.inr (.inr e))}

lemma tvSplitPolyhedron_def (D : Digraph V) (Q : ℕ) :
    tvSplitPolyhedron D Q =
      {z | (∀ e : Arc D,
          z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e))) ∧
        (∀ v : V, 0 ≤ z (.inl v) ∧ z (.inl v) ≤ (Q : ℝ)) ∧
        ∀ e : Arc D, 0 ≤ z (.inr (.inl e)) ∧ 0 ≤ z (.inr (.inr e))} := by rfl

@[simp, grind =] theorem mem_tvSplitPolyhedron_iff {D : Digraph V} {Q : ℕ}
    {z : (V ⊕ Arc D ⊕ Arc D) → ℝ} :
    z ∈ tvSplitPolyhedron D Q ↔
      (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e))) ∧
        (∀ v : V, 0 ≤ z (.inl v) ∧ z (.inl v) ≤ (Q : ℝ)) ∧
        ∀ e : Arc D, 0 ≤ z (.inr (.inl e)) ∧ 0 ≤ z (.inr (.inr e)) := by rfl

end ConstraintMatricesAndRelaxations

end Papers.arxiv_2508_05822
