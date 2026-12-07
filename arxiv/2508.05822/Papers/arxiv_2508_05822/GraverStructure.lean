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

public import PaperLib.Optimization.IntegerProgramming.GraverEdges
public import Papers.arxiv_2508_05822.PolyhedralStructure

/-!
# Graver Basis Structure, Lifted Augmentation, Global Convergence, and Polyhedral Edges

Formalization of Sections 2.1–2.3 of Dominic Yang, Sven Leyffer, and Miles Bakenhus,
*"Augmentation Algorithms for Integer Programs with Total Variation-like Regularization"*
(`arXiv:2508.05822`):

1. **Weakly connected component extraction and cut boundary**:
   `inducesWeaklyConnected_image_wcc_carrier` and
   `InducesWeaklyConnected.exists_mem_cutBoundary_of_nonempty_ssubset`.
2. **Lifted problem `(7)` and Algorithm 2 (`tvGraverAugment`)**:
   `tvLift`, `tvSubLower`, `tvSubUpper`, `tvSeparableTerm`, `tvSubFeasibleSet`,
   `tvGraverAugment`, `sum_tvSeparableTerm_tvLift`, `mem_tvSubFeasibleSet_iff_tvLift`,
   `tvLift_mem_tvSubFeasibleSet_iff`, and `tvGraverAugment_isUnconstrainedOptimal`.
3. **Graver basis of $A_{\mathrm{TV}}$ (Lemma 2 and Theorem 1)**:
   `tvMajorizer_pos`, `exists_tvMajorizer_pos`, `tvMajorizer_neg`, `exists_tvMajorizer_neg`,
   `tvLift_charVec_mem_graverBasis`, `neg_tvLift_charVec_mem_graverBasis`,
   `tvLift_charVec_singleton_mem_graverBasis`, `mem_graverBasis_tvConstraintMatrix_iff`, and
   `graverBasis_tvConstraintMatrix_eq`.
4. **Connected-move optimality certificate and binary augmentation (Algorithm 1, Corollary 3,
   Theorem 4, Corollary 5)**:
   `iterateUntilFixed`, `isUnconstrainedOptimal_of_connected_moves`, `binaryAugmentStep`,
   `binaryAugmentStep_spec`, `nlAugmentRound`, `nlAugment`,
   `exists_iterate_nlAugmentRound_fixed_and_optimal`, `nlAugment_isUnconstrainedOptimal`,
   `connectedAugmentRound`, `connectedAugment`,
   `exists_iterate_connectedAugmentRound_fixed_and_optimal`, and
   `connectedAugment_isUnconstrainedOptimal`.
5. **Polyhedral edges of $\mathcal{P}_{A_{\mathrm{TV}}}$ (Remark 2 and Corollary 6)**:
   `tvRelaxationPolytope_eq_eqBoxPolyhedron`,
   `exists_graver_zsmul_of_isPolyhedronEdge_tvRelaxationPolytope`, and
   `exists_connected_charVec_zsmul_of_isPolyhedronEdge_tvRelaxationPolytope`.

## Source correspondence

- Weakly connected component extraction & proper-subset boundary arc existence:
  `inducesWeaklyConnected_image_wcc_carrier`,
  `InducesWeaklyConnected.exists_mem_cutBoundary_of_nonempty_ssubset`.
- Section 2.1:
  `tvLift`–`tvGraverAugment_isUnconstrainedOptimal`.
- Section 2.3:
  `tvMajorizer_pos`–`graverBasis_tvConstraintMatrix_eq`.
- Section 1 & Section 2.3 (`\label{cor:graver-optimality}`, Corollary 5):
  `iterateUntilFixed`–`connectedAugment_isUnconstrainedOptimal`.
- Section 2.2 & Section 2.3:
  `tvRelaxationPolytope_eq_eqBoxPolyhedron`–
  `exists_connected_charVec_zsmul_of_isPolyhedronEdge_tvRelaxationPolytope`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Weakly connected component extraction and cut boundary -/

section WeakConnectivityCuts
variable {V : Type*}

/-- For any `L : Set V` and `C : (D.induce L).WCC`, `Subtype.val '' C.carrier` is contained in `L`,
induces a weakly connected subdigraph of `D`, and has no crossing arcs within `L`. -/
theorem inducesWeaklyConnected_image_wcc_carrier (D : Digraph V) (L : Set V)
    (C : (D.induce L).WCC) :
    InducesWeaklyConnected D (Subtype.val '' C.carrier) ∧
      Subtype.val '' C.carrier ⊆ L ∧
      (∀ e ∈ outCut D (Subtype.val '' C.carrier), e.1.2 ∉ L) ∧
      (∀ e ∈ inCut D (Subtype.val '' C.carrier), e.1.1 ∉ L) := by
  let S : Set V := Subtype.val '' C.carrier
  have hout : ∀ e ∈ outCut D S, e.1.2 ∉ L := fun e he he2L ↦ by
    obtain ⟨⟨u, huC, hu_eq⟩, he2⟩ := mem_outCut_iff.mp he
    exact he2 ⟨⟨e.1.2, he2L⟩,
      Digraph.WCC.mem_carrier_of_adj_left huC (Digraph.induce_adj.mpr (hu_eq ▸ e.2)), rfl⟩
  have hin : ∀ e ∈ inCut D S, e.1.1 ∉ L := fun e he he1L ↦ by
    obtain ⟨he1, ⟨v, hvC, hv_eq⟩⟩ := mem_inCut_iff.mp he
    exact he1 ⟨⟨e.1.1, he1L⟩,
      Digraph.WCC.mem_carrier_of_adj_right hvC (Digraph.induce_adj.mpr (hv_eq ▸ e.2)), rfl⟩
  refine ⟨?_, Subtype.coe_image_subset L C.carrier, hout, hin⟩
  rw [inducesWeaklyConnected_iff]
  obtain ⟨u₀, hu₀⟩ := C.carrier_nonempty
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨u₀.1, ⟨u₀, hu₀, rfl⟩⟩⟩ }
  rcases a with ⟨a, x, hxC, rfl⟩; rcases b with ⟨b, y, hyC, rfl⟩
  obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp (hxC.trans hyC.symm)
  have hwalk : ∀ {u w : L} (p : (D.induce L).toSimpleGraphInclusive.Walk u w)
      (hu : u ∈ C.carrier) (hw : w ∈ C.carrier),
      (D.induce S).toSimpleGraphInclusive.Reachable
        ⟨u.1, ⟨u, hu, rfl⟩⟩ ⟨w.1, ⟨w, hw, rfl⟩⟩ := by
    intro u w p; induction p with
    | nil => intro _ _; exact .refl _
    | @cons u z w hadj _ ih =>
      intro hu hw
      have hz : z ∈ C.carrier := hadj.2.elim (Digraph.WCC.mem_carrier_of_adj_left hu)
        (Digraph.WCC.mem_carrier_of_adj_right hu)
      have hstep : (D.induce S).toSimpleGraphInclusive.Adj
          ⟨u.1, ⟨u, hu, rfl⟩⟩ ⟨z.1, ⟨z, hz, rfl⟩⟩ :=
        ⟨fun heq ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : S → V) heq)),
          hadj.2.imp
            (fun h1 ↦ (Digraph.induce_adj (D := D) (S := S)).mpr
              ((Digraph.induce_adj (D := D) (S := L)).mp h1))
            (fun h2 ↦ (Digraph.induce_adj (D := D) (S := S)).mpr
              ((Digraph.induce_adj (D := D) (S := L)).mp h2))⟩
      exact hstep.reachable.trans (ih hz hw)
  exact hwalk p hxC hyC

/-- Every nonempty proper subset `T` of a weakly connected vertex set `S` meets some arc of `D` with
both endpoints in `S` along `cutBoundary D T`. -/
theorem InducesWeaklyConnected.exists_mem_cutBoundary_of_nonempty_ssubset {D : Digraph V}
    {S T : Set V} (hS : InducesWeaklyConnected D S) (hTS : T ⊆ S) (hTne : T.Nonempty)
    (hTneS : T ≠ S) :
    ∃ e : Arc D, e.1.1 ∈ S ∧ e.1.2 ∈ S ∧ e ∈ cutBoundary D T := by
  let T' : Set S := Subtype.val ⁻¹' T
  obtain ⟨t, ht⟩ := hTne
  have hT'_nu : T' ≠ Set.univ := fun huniv ↦ hTneS <| Set.Subset.antisymm hTS fun s hs ↦
    show (⟨s, hs⟩ : S) ∈ T' from huniv ▸ Set.mem_univ _
  obtain ⟨u, huT, v, hvT, hadj | hadj⟩ := Digraph.exists_adj_mem_notMem_of_preconnected
    (inducesWeaklyConnected_iff.mp hS).preconnected ⟨⟨t, hTS ht⟩, ht⟩ hT'_nu
  · exact ⟨⟨(u.1, v.1), Digraph.induce_adj.mp hadj⟩, u.2, v.2,
      mem_cutBoundary_iff.mpr (.inl ⟨huT, hvT⟩)⟩
  · exact ⟨⟨(v.1, u.1), Digraph.induce_adj.mp hadj⟩, v.2, u.2,
      mem_cutBoundary_iff.mpr (.inr ⟨hvT, huT⟩)⟩

end WeakConnectivityCuts

/-! ### Lifted substitution problem `(7)` and Algorithm 2 (`tvGraverAugment`) -/

section LiftedGraverAugmentation
variable {V : Type*}

/-- Canonical lift `x ↦ (x, a)` of a vertex vector `x : V → ℤ` to `V ⊕ Arc D → ℤ` with
`a e = x e.1.1 - x e.1.2`. -/
def tvLift (D : Digraph V) (x : V → ℤ) : V ⊕ Arc D → ℤ :=
  Sum.elim x fun e ↦ x e.1.1 - x e.1.2
lemma tvLift_def (D : Digraph V) (x : V → ℤ) :
    tvLift D x = Sum.elim x fun e ↦ x e.1.1 - x e.1.2 := by rfl
@[simp, grind =] theorem tvLift_inl (D : Digraph V) (x : V → ℤ) (v : V) :
    tvLift D x (.inl v) = x v := by rfl
@[simp, grind =] theorem tvLift_inr (D : Digraph V) (x : V → ℤ) (e : Arc D) :
    tvLift D x (.inr e) = x e.1.1 - x e.1.2 := by rfl
/-- Lifting `charVec S` yields `(charVec S, charVec (outCut D S) - charVec (inCut D S))`. -/
theorem tvLift_charVec (D : Digraph V) (S : Set V) :
    tvLift D (charVec S) =
      Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)) := by
  ext j; cases j with
  | inl _ => rfl
  | inr e => simp [charVec_sub_eq_outCut_sub_inCut]
/-- Lower box bound `(0, -Q)` on the lifted variables `(x, a) : V ⊕ Arc D → ℤ`. -/
def tvSubLower (D : Digraph V) (Q : ℕ) : V ⊕ Arc D → ℤ :=
  Sum.elim (0 : V → ℤ) fun _ ↦ -(Q : ℤ)
lemma tvSubLower_def (D : Digraph V) (Q : ℕ) :
    tvSubLower D Q = Sum.elim (0 : V → ℤ) fun _ ↦ -(Q : ℤ) := by rfl
@[simp, grind =] theorem tvSubLower_inl (D : Digraph V) (Q : ℕ) (v : V) :
    tvSubLower D Q (.inl v) = 0 := by rfl
@[simp, grind =] theorem tvSubLower_inr (D : Digraph V) (Q : ℕ) (e : Arc D) :
    tvSubLower D Q (.inr e) = -(Q : ℤ) := by rfl
/-- Upper box bound `(Q, Q)` on the lifted variables `(x, a) : V ⊕ Arc D → ℤ`. -/
def tvSubUpper (D : Digraph V) (Q : ℕ) : V ⊕ Arc D → ℤ :=
  Sum.elim (fun _ ↦ (Q : ℤ)) fun _ ↦ (Q : ℤ)
lemma tvSubUpper_def (D : Digraph V) (Q : ℕ) :
    tvSubUpper D Q = Sum.elim (fun _ ↦ (Q : ℤ)) fun _ ↦ (Q : ℤ) := by rfl
@[simp, grind =] theorem tvSubUpper_inl (D : Digraph V) (Q : ℕ) (v : V) :
    tvSubUpper D Q (.inl v) = (Q : ℤ) := by rfl
@[simp, grind =] theorem tvSubUpper_inr (D : Digraph V) (Q : ℕ) (e : Arc D) :
    tvSubUpper D Q (.inr e) = (Q : ℤ) := by rfl
/-- Separable objective family `Sum.elim F G` on the lifted index `V ⊕ Arc D`. -/
def tvSeparableTerm (D : Digraph V) (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) : V ⊕ Arc D → ℝ → ℝ :=
  Sum.elim F G
lemma tvSeparableTerm_def (D : Digraph V) (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) :
    tvSeparableTerm D F G = Sum.elim F G := by rfl
@[simp, grind =] theorem tvSeparableTerm_inl (D : Digraph V) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (v : V) : tvSeparableTerm D F G (.inl v) = F v := by rfl
@[simp, grind =] theorem tvSeparableTerm_inr (D : Digraph V) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (e : Arc D) : tvSeparableTerm D F G (.inr e) = G e := by rfl

section LiftedFeasibleSet
variable [Fintype V]

/-- Feasible set of the substituted integer program `(7)` as a standard `Matrix.feasibleSet`. -/
noncomputable def tvSubFeasibleSet (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) :
    Set (V ⊕ Arc D → ℤ) :=
  (tvConstraintMatrix D).feasibleSet 0 (tvSubLower D Q) (tvSubUpper D Q)
lemma tvSubFeasibleSet_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) :
    tvSubFeasibleSet D Q =
      (tvConstraintMatrix D).feasibleSet 0 (tvSubLower D Q) (tvSubUpper D Q) := by rfl
@[simp, grind =] theorem mem_tvSubFeasibleSet_iff {D : Digraph V} [DecidableRel D.Adj] {Q : ℕ}
    {z : V ⊕ Arc D → ℤ} :
    z ∈ tvSubFeasibleSet D Q ↔
      tvConstraintMatrix D *ᵥ z = 0 ∧ tvSubLower D Q ≤ z ∧ z ≤ tvSubUpper D Q := by rfl
/-- Projected output of Algorithm 2 (`graverBestAugment`) applied to the lifted problem `(7)`. -/
noncomputable def tvGraverAugment (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (x₀ : V → ℤ) : V → ℤ :=
  (graverBestAugment (tvSubFeasibleSet D Q)
    (by rw [tvSubFeasibleSet_def]
        exact (tvConstraintMatrix D).feasibleSet_finite 0 (tvSubLower D Q) (tvSubUpper D Q))
    (tvConstraintMatrix D).graverBasis
    (fun y ↦ ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (y j)) (tvLift D x₀)) ∘ Sum.inl
lemma tvGraverAugment_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (x₀ : V → ℤ) :
    tvGraverAugment D Q F G x₀ =
      (graverBestAugment (tvSubFeasibleSet D Q)
        (by rw [tvSubFeasibleSet_def]
            exact (tvConstraintMatrix D).feasibleSet_finite 0 (tvSubLower D Q) (tvSubUpper D Q))
        (tvConstraintMatrix D).graverBasis
        (fun y ↦ ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (y j)) (tvLift D x₀)) ∘ Sum.inl := by
  rfl
/-- Evaluating the separable sum of `tvSeparableTerm D F G` on `tvLift D x` recovers
`tvObjective D F G x`. -/
theorem sum_tvSeparableTerm_tvLift (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) :
    (∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (tvLift D x j : ℝ)) = tvObjective D F G x := by
  simp [Fintype.sum_sum_type]

/-- On a loopless finite digraph, `z ∈ tvSubFeasibleSet D Q` iff `z ∘ Sum.inl ∈ intBox V Q` and
`z = tvLift D (z ∘ Sum.inl)`. -/
theorem mem_tvSubFeasibleSet_iff_tvLift {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {z : V ⊕ Arc D → ℤ} :
    z ∈ tvSubFeasibleSet D Q ↔ z ∘ Sum.inl ∈ intBox V Q ∧ z = tvLift D (z ∘ Sum.inl) := by
  have hker : tvConstraintMatrix D *ᵥ z = 0 ↔
      ∀ e : Arc D, z (.inr e) = z (.inl e.1.1) - z (.inl e.1.2) := by
    simpa [LinearMap.mem_ker] using mem_ker_tvConstraintMatrix_iff hD (z := z)
  rw [mem_tvSubFeasibleSet_iff, hker]
  constructor
  · rintro ⟨he, hlo, hhi⟩
    refine ⟨mem_intBox_iff.mpr fun v ↦
      ⟨by simpa using hlo (.inl v), by simpa using hhi (.inl v)⟩, ?_⟩
    ext k; rcases k with v | e
    · simp
    · simp [he e]
  · rintro ⟨hx, hlift⟩
    have hx' := mem_intBox_iff.mp hx
    dsimp only [Function.comp_apply] at hx'
    refine ⟨fun e ↦ by rw [hlift]; simp, fun k ↦ ?_, fun k ↦ ?_⟩
    · rcases k with v | e
      · simpa using (hx' v).1
      · rw [hlift]; simp only [tvSubLower_inr, tvLift_inr, Function.comp_apply]
        have := hx' e.1.1; have := hx' e.1.2; omega
    · rcases k with v | e
      · simpa using (hx' v).2
      · rw [hlift]; simp only [tvSubUpper_inr, tvLift_inr, Function.comp_apply]
        have := hx' e.1.1; have := hx' e.1.2; omega

/-- On a loopless finite digraph, `tvLift D x ∈ tvSubFeasibleSet D Q ↔ x ∈ intBox V Q`. -/
theorem tvLift_mem_tvSubFeasibleSet_iff {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {x : V → ℤ} :
    tvLift D x ∈ tvSubFeasibleSet D Q ↔ x ∈ intBox V Q := by
  have hcomp : tvLift D x ∘ Sum.inl = x := funext fun v ↦ tvLift_inl D x v
  rw [mem_tvSubFeasibleSet_iff_tvLift hD, hcomp]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, rfl⟩⟩

/-- Exact global optimality of `tvGraverAugment D`: on any finite loopless digraph `D` with convex
`F v` and `G e`, starting from `x₀ ∈ intBox V Q`, `tvGraverAugment D Q F G x₀` returns a globally
optimal solution in `intBox V Q` with objective at most `tvObjective D F G x₀`. -/
theorem tvGraverAugment_isUnconstrainedOptimal {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v)) (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    {x₀ : V → ℤ} (hx₀ : x₀ ∈ intBox V Q) :
    IsUnconstrainedOptimal D Q F G (tvGraverAugment D Q F G x₀) ∧
      tvObjective D F G (tvGraverAugment D Q F G x₀) ≤ tvObjective D F G x₀ := by
  have hx₀_lift : tvLift D x₀ ∈ tvSubFeasibleSet D Q :=
    (tvLift_mem_tvSubFeasibleSet_iff hD).mpr hx₀
  have hFG : ∀ j : V ⊕ Arc D, ConvexOn ℝ Set.univ (tvSeparableTerm D F G j) := by
    rintro (v | e); exacts [hF v, hG e]
  have htest : IsTestSet (tvSubFeasibleSet D Q)
      (fun y ↦ ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (y j))
      (tvConstraintMatrix D).graverBasis := by
    rw [tvSubFeasibleSet_def]
    exact (tvConstraintMatrix D).graverBasis_isTestSet_separable_convex 0
      (tvSubLower D Q) (tvSubUpper D Q) (tvSeparableTerm D F G) hFG
  let hfin : (tvSubFeasibleSet D Q).Finite := by
    rw [tvSubFeasibleSet_def]
    exact (tvConstraintMatrix D).feasibleSet_finite 0 (tvSubLower D Q) (tvSubUpper D Q)
  let z := graverBestAugment (tvSubFeasibleSet D Q) hfin (tvConstraintMatrix D).graverBasis
    (fun y ↦ ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (y j)) (tvLift D x₀)
  have hz_mem : z ∈ tvSubFeasibleSet D Q := graverBestAugment_mem _ hfin _ _ hx₀_lift
  have hz_min : ∀ y ∈ tvSubFeasibleSet D Q,
      (∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (z j : ℝ)) ≤
        ∑ j : V ⊕ Arc D, tvSeparableTerm D F G j (y j : ℝ) :=
    graverBestAugment_isMinOn _ hfin _ _ htest hx₀_lift
  obtain ⟨hxStar_box, hz_eq⟩ := (mem_tvSubFeasibleSet_iff_tvLift hD).mp hz_mem
  have haug : tvGraverAugment D Q F G x₀ = z ∘ Sum.inl := tvGraverAugment_def D Q F G x₀
  have hopt : IsUnconstrainedOptimal D Q F G (tvGraverAugment D Q F G x₀) := by
    rw [isUnconstrainedOptimal_iff, haug]
    refine ⟨hxStar_box, fun y hy ↦ ?_⟩
    have hy_lift : tvLift D y ∈ tvSubFeasibleSet D Q :=
      (tvLift_mem_tvSubFeasibleSet_iff hD).mpr hy
    have hle := hz_min (tvLift D y) hy_lift
    rwa [hz_eq, sum_tvSeparableTerm_tvLift, sum_tvSeparableTerm_tvLift] at hle
  exact ⟨hopt, (isUnconstrainedOptimal_iff.mp hopt).2 x₀ hx₀⟩

end LiftedFeasibleSet
end LiftedGraverAugmentation

/-! ### Graver basis of the augmented oriented incidence matrix $A_{\mathrm{TV}}$ -/

section GraverTV
variable {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]

/-- Positive connected-component conformal majorizer in `ker(tvConstraintMatrix D)`: any weak
component `C` of `{v | z (.inl v) = k}` at the maximum positive value `k` yields a weakly connected
vertex set `S` with `(charVec S, charVec (outCut D S) - charVec (inCut D S)) ⊑ z`. -/
theorem tvMajorizer_pos (hD : D.IsLoopless) {z : V ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvConstraintMatrix D).mulVecLin) {k : ℤ} (hk : 0 < k)
    (hmax : ∀ v : V, 0 < z (.inl v) → z (.inl v) ≤ k)
    (C : (D.induce {v : V | z (.inl v) = k}).WCC) :
    let S : Set V := Subtype.val '' C.carrier
    InducesWeaklyConnected D S ∧
      ConformalLe (Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S))) z := by
  classical
  intro S
  obtain ⟨hS_conn, hS_sub, hout_not, hin_not⟩ :=
    inducesWeaklyConnected_image_wcc_carrier D {v : V | z (.inl v) = k} C
  have hker := (mem_ker_tvConstraintMatrix_iff hD).mp hz
  have hlt_k : ∀ v : V, v ∉ {w : V | z (.inl w) = k} → z (.inl v) < k := fun v hv ↦
    (le_or_gt (z (.inl v)) 0).elim (fun _ ↦ by omega) (fun hp ↦ lt_of_le_of_ne (hmax v hp) hv)
  refine ⟨hS_conn, conformalLe_iff.mpr ?_⟩
  rintro (v | e)
  · dsimp only [Sum.elim_inl]
    by_cases hv : v ∈ S
    · rw [charVec_of_mem hv, show z (.inl v) = k from hS_sub hv, one_mul, abs_one, abs_of_pos hk]
      exact ⟨hk.le, hk⟩
    · rw [charVec_of_notMem hv]; simp
  · dsimp only [Sum.elim_inr, Pi.sub_apply]
    by_cases hout : e ∈ outCut D S
    · rw [charVec_of_mem hout,
        charVec_of_notMem (Set.disjoint_left.mp (disjoint_outCut_inCut D S) hout), sub_zero]
      have hze : 1 ≤ z (.inr e) := by
        have : z (.inl e.1.1) = k := hS_sub (mem_outCut_iff.mp hout).1
        have := hker e; have := hlt_k e.1.2 (hout_not e hout); omega
      exact ⟨by omega, by rw [abs_one, abs_of_nonneg (by omega)]; exact hze⟩
    · by_cases hin : e ∈ inCut D S
      · rw [charVec_of_notMem hout, charVec_of_mem hin, zero_sub]
        have hze : z (.inr e) ≤ -1 := by
          have : z (.inl e.1.2) = k := hS_sub (mem_inCut_iff.mp hin).2
          have := hker e; have := hlt_k e.1.1 (hin_not e hin); omega
        exact ⟨by nlinarith, by rw [abs_neg, abs_one, abs_of_neg (by omega)]; omega⟩
      · rw [charVec_of_notMem hout, charVec_of_notMem hin, sub_self]; simp
/-- Existential form of `tvMajorizer_pos` from `∃ v, 0 < z (.inl v)`. -/
theorem exists_tvMajorizer_pos (hD : D.IsLoopless) {z : V ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvConstraintMatrix D).mulVecLin) (hpos : ∃ v : V, 0 < z (.inl v)) :
    ∃ S : Set V, InducesWeaklyConnected D S ∧
      ConformalLe (Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S))) z := by
  classical
  obtain ⟨v₀, hv₀⟩ := hpos
  obtain ⟨vMax, hvMax_mem, hvMax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun v ↦ 0 < z (.inl v)) (fun v ↦ z (.inl v))
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  exact ⟨_, tvMajorizer_pos hD hz (Finset.mem_filter.mp hvMax_mem).2
    (fun v hv ↦ hvMax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
    ((D.induce {v : V | z (.inl v) = z (.inl vMax)}).toWCC ⟨vMax, rfl⟩)⟩
/-- Negative connected-component conformal majorizer in `ker(tvConstraintMatrix D)`: any weak
component `C` of `{v | z (.inl v) = k}` at the minimum negative value `k` yields a weakly connected
vertex set `S` with `-(charVec S, charVec (outCut D S) - charVec (inCut D S)) ⊑ z`. -/
theorem tvMajorizer_neg (hD : D.IsLoopless) {z : V ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvConstraintMatrix D).mulVecLin) {k : ℤ} (hk : k < 0)
    (hmin : ∀ v : V, z (.inl v) < 0 → k ≤ z (.inl v))
    (C : (D.induce {v : V | z (.inl v) = k}).WCC) :
    let S : Set V := Subtype.val '' C.carrier
    InducesWeaklyConnected D S ∧
      ConformalLe (-Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S))) z := by
  have hz' := (LinearMap.ker (tvConstraintMatrix D).mulVecLin).neg_mem hz
  have hmax' : ∀ v : V, 0 < (-z) (.inl v) → (-z) (.inl v) ≤ -k := fun v hv ↦ by
    have := hmin v (by simp only [Pi.neg_apply] at hv; omega)
    simp only [Pi.neg_apply]; omega
  have hL : {v : V | (-z) (.inl v) = -k} = {v : V | z (.inl v) = k} := by
    ext v; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega
  have hpos := tvMajorizer_pos hD hz' (k := -k) (by omega) hmax'
  rw [hL] at hpos
  obtain ⟨hconn, hconf⟩ := hpos C
  exact ⟨hconn, by simpa using hconf.neg⟩
/-- Existential form of `tvMajorizer_neg` from `∃ v, z (.inl v) < 0`. -/
theorem exists_tvMajorizer_neg (hD : D.IsLoopless) {z : V ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvConstraintMatrix D).mulVecLin) (hneg : ∃ v : V, z (.inl v) < 0) :
    ∃ S : Set V, InducesWeaklyConnected D S ∧
      ConformalLe (-Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S))) z := by
  obtain ⟨v₀, hv₀⟩ := hneg
  obtain ⟨S, hS, hconf⟩ := exists_tvMajorizer_pos hD
    ((LinearMap.ker (tvConstraintMatrix D).mulVecLin).neg_mem hz)
    ⟨v₀, by simp only [Pi.neg_apply]; omega⟩
  exact ⟨S, hS, by simpa using hconf.neg⟩
/-- Positive Graver constructor on `(tvConstraintMatrix D).graverBasis`. -/
theorem tvLift_charVec_mem_graverBasis (hD : D.IsLoopless) {S : Set V}
    (hS : InducesWeaklyConnected D S) :
    Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)) ∈
      (tvConstraintMatrix D).graverBasis := by
  let gS : V ⊕ Arc D → ℤ := Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S))
  rw [Matrix.mem_graverBasis_iff]
  obtain ⟨v₀, hv₀⟩ := hS.nonempty
  refine ⟨by
      rw [← tvLift_charVec D S, mem_ker_tvConstraintMatrix_iff hD]
      intro e; simp only [tvLift_inr, tvLift_inl],
    fun h ↦ by have := congrFun h (.inl v₀); simp [charVec_of_mem hv₀] at this,
    fun h hhK hh0 hconf ↦ ?_⟩
  have hh_ker := (mem_ker_tvConstraintMatrix_iff hD).mp hhK
  have hh_pos : ∃ v : V, 0 < h (.inl v) := by
    by_contra hall; push Not at hall; apply hh0
    have hv0 : ∀ v : V, h (.inl v) = 0 := fun v ↦ by
      obtain ⟨hmul, habs⟩ := conformalLe_iff.mp hconf (.inl v)
      dsimp only [gS, Sum.elim_inl] at hmul habs
      by_cases hv : v ∈ S
      · rw [charVec_of_mem hv, mul_one] at hmul; linarith [hall v]
      · rw [charVec_of_notMem hv, abs_zero] at habs; exact abs_nonpos_iff.mp habs
    ext k; rcases k with v | e
    exacts [hv0 v, by simp only [Pi.zero_apply]; rw [hh_ker e, hv0, hv0, sub_self]]
  obtain ⟨T, hT_conn, hT_conf⟩ := exists_tvMajorizer_pos hD hhK hh_pos
  let gT : V ⊕ Arc D → ℤ := Sum.elim (charVec T) (charVec (outCut D T) - charVec (inCut D T))
  have hTS_conf : ConformalLe gT gS := conformalLe_trans hT_conf hconf
  have hTS : T ⊆ S := conformalLe_charVec_iff.mp fun v ↦ conformalLe_iff.mp hTS_conf (.inl v)
  have hTeqS : T = S := by
    by_contra hne
    obtain ⟨e, he1, he2, he_bd⟩ :=
      hS.exists_mem_cutBoundary_of_nonempty_ssubset hTS hT_conn.nonempty hne
    have hgSe0 : gS (.inr e) = 0 := by
      dsimp only [gS, Sum.elim_inr, Pi.sub_apply]
      rw [← charVec_sub_eq_outCut_sub_inCut D S e, charVec_of_mem he1, charVec_of_mem he2, sub_self]
    have hgTe_ne : |gT (.inr e)| = 1 := by
      dsimp only [gT, Sum.elim_inr, Pi.sub_apply]
      rcases mem_cutBoundary_iff.mp he_bd with h1 | h2
      · have h1' : e ∈ outCut D T := mem_outCut_iff.mpr h1
        rw [charVec_of_mem h1',
          charVec_of_notMem (Set.disjoint_left.mp (disjoint_outCut_inCut D T) h1'), sub_zero,
            abs_one]
      · have h2' : e ∈ inCut D T := mem_inCut_iff.mpr h2
        rw [charVec_of_notMem (Set.disjoint_right.mp (disjoint_outCut_inCut D T) h2'),
          charVec_of_mem h2', zero_sub, abs_neg, abs_one]
    have habs_le := (conformalLe_iff.mp hTS_conf (.inr e)).2
    rw [hgSe0, hgTe_ne, abs_zero] at habs_le
    omega
  subst hTeqS
  exact conformalLe_antisymm hconf hT_conf
/-- Negation constructor for `(tvConstraintMatrix D).graverBasis`. -/
theorem neg_tvLift_charVec_mem_graverBasis (hD : D.IsLoopless) {S : Set V}
    (hS : InducesWeaklyConnected D S) :
    -Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)) ∈
      (tvConstraintMatrix D).graverBasis :=
  Matrix.neg_mem_graverBasis_iff.mpr (tvLift_charVec_mem_graverBasis hD hS)
/-- Singleton vertex corollary for `(tvConstraintMatrix D).graverBasis`. -/
theorem tvLift_charVec_singleton_mem_graverBasis (hD : D.IsLoopless) (v : V) :
    Sum.elim (charVec ({v} : Set V))
      (charVec (outCut D {v}) - charVec (inCut D {v})) ∈ (tvConstraintMatrix D).graverBasis :=
  tvLift_charVec_mem_graverBasis hD (inducesWeaklyConnected_singleton D v)
/-- Membership characterization of `(tvConstraintMatrix D).graverBasis` via weakly connected `S`. -/
theorem mem_graverBasis_tvConstraintMatrix_iff (hD : D.IsLoopless) {z : V ⊕ Arc D → ℤ} :
    z ∈ (tvConstraintMatrix D).graverBasis ↔ ∃ S : Set V, InducesWeaklyConnected D S ∧
      (z = Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)) ∨
        z = -Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S))) := by
  refine ⟨fun hz ↦ ?_, fun ⟨S, hS, h⟩ ↦ h.elim (fun e ↦ e ▸ tvLift_charVec_mem_graverBasis hD hS)
    fun e ↦ e ▸ neg_tvLift_charVec_mem_graverBasis hD hS⟩
  obtain ⟨hzK, hz0, hzMin⟩ := Matrix.mem_graverBasis_iff.mp hz
  have hker := (mem_ker_tvConstraintMatrix_iff hD).mp hzK
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, z (.inl v) ≠ 0 := by
    by_contra hall; push Not at hall; apply hz0
    ext k; rcases k with v | e
    exacts [hall v, by simp only [Pi.zero_apply]; rw [hker e, hall, hall, sub_self]]
  rcases lt_or_gt_of_ne hv₀ with hneg | hpos
  · obtain ⟨S, hS, hconf⟩ := exists_tvMajorizer_neg hD hzK ⟨v₀, hneg⟩
    obtain ⟨hgK, hg0, -⟩ :=
      Matrix.mem_graverBasis_iff.mp (neg_tvLift_charVec_mem_graverBasis hD hS)
    exact ⟨S, hS, Or.inr (hzMin _ hgK hg0 hconf).symm⟩
  · obtain ⟨S, hS, hconf⟩ := exists_tvMajorizer_pos hD hzK ⟨v₀, hpos⟩
    obtain ⟨hgK, hg0, -⟩ := Matrix.mem_graverBasis_iff.mp (tvLift_charVec_mem_graverBasis hD hS)
    exact ⟨S, hS, Or.inl (hzMin _ hgK hg0 hconf).symm⟩
/-- Set-equality characterization of `(tvConstraintMatrix D).graverBasis` via weakly connected `S`.
-/
theorem graverBasis_tvConstraintMatrix_eq (hD : D.IsLoopless) :
    (tvConstraintMatrix D).graverBasis = {z | ∃ S : Set V, InducesWeaklyConnected D S ∧
      (z = Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)) ∨
        z = -Sum.elim (charVec S) (charVec (outCut D S) - charVec (inCut D S)))} :=
  Set.ext fun _ ↦ mem_graverBasis_tvConstraintMatrix_iff hD

end GraverTV

/-! ### Connected-move optimality certificate and binary up/down augmentation -/

section ConnectedOptimalityAndAlgorithm1

/-- Structural iteration of `f` for at most `k` rounds, halting when `f x = x`. -/
noncomputable def iterateUntilFixed {V : Type*} (f : (V → ℤ) → (V → ℤ)) : ℕ → (V → ℤ) → (V → ℤ)
  | 0, x => x
  | k + 1, x => by classical exact if f x = x then x else iterateUntilFixed f k (f x)

variable {V : Type*} [Fintype V]

/-- Connected-subgraph optimality certificate: on a loopless finite digraph with convex `F v` and
`G e`, local optimality under feasible connected moves `x ± charVec S` implies global optimality. -/
theorem isUnconstrainedOptimal_of_connected_moves {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v)) (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    {x : V → ℤ} (hx : x ∈ intBox V Q) (hconn : ∀ S : Set V, InducesWeaklyConnected D S →
      (x + charVec S ∈ intBox V Q → tvObjective D F G x ≤ tvObjective D F G (x + charVec S)) ∧
      (x - charVec S ∈ intBox V Q → tvObjective D F G x ≤ tvObjective D F G (x - charVec S))) :
    IsUnconstrainedOptimal D Q F G x := by
  rw [isUnconstrainedOptimal_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hmin := (tvConstraintMatrix D).graverBasis_unit_step_isMinOn_separable_convex
    (φ := tvSeparableTerm D F G) (by rintro (v | e); exacts [hF v, hG e])
    (by rw [← tvSubFeasibleSet_def D Q]; exact (tvLift_mem_tvSubFeasibleSet_iff hD).mpr hx) ?_
    (tvLift D y)
    (by rw [← tvSubFeasibleSet_def D Q]; exact (tvLift_mem_tvSubFeasibleSet_iff hD).mpr hy)
  · rwa [sum_tvSeparableTerm_tvLift, sum_tvSeparableTerm_tvLift] at hmin
  · intro g hg hxg_feas
    obtain ⟨S, hS, rfl | rfl⟩ := (mem_graverBasis_tvConstraintMatrix_iff hD).mp hg
    · have hadd : tvLift D x + Sum.elim (charVec S)
          (charVec (outCut D S) - charVec (inCut D S)) = tvLift D (x + charVec S) := by
        rw [← tvLift_charVec D S]; ext k; rcases k with v | e
        · simp
        · simp; omega
      rw [hadd] at hxg_feas ⊢
      rw [sum_tvSeparableTerm_tvLift, sum_tvSeparableTerm_tvLift]
      exact (hconn S hS).1
        ((tvLift_mem_tvSubFeasibleSet_iff hD).mp (by rwa [tvSubFeasibleSet_def D Q]))
    · have hsub : tvLift D x + -Sum.elim (charVec S)
          (charVec (outCut D S) - charVec (inCut D S)) = tvLift D (x - charVec S) := by
        rw [← tvLift_charVec D S]; ext k; rcases k with v | e <;> (simp; omega)
      rw [hsub] at hxg_feas ⊢
      rw [sum_tvSeparableTerm_tvLift, sum_tvSeparableTerm_tvLift]
      exact (hconn S hS).2
        ((tvLift_mem_tvSubFeasibleSet_iff hD).mp (by rwa [tvSubFeasibleSet_def D Q]))

/-- Best feasible binary step `x ± charVec X ∈ intBox V Q` over `X ∈ allowed` if strictly improving,
or `x` otherwise. -/
noncomputable def binaryAugmentStep (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (allowed : Set (Set V)) (sign : Bool) (x : V → ℤ) : V → ℤ := by
  classical
  by_cases hx : x ∈ intBox V Q
  · let step : Set V → V → ℤ := fun X ↦ if sign then x + charVec X else x - charVec X
    let cands : Set (V → ℤ) := insert x (step '' {X ∈ allowed | step X ∈ intBox V Q})
    have hcands_sub : cands ⊆ intBox V Q := by rintro y (rfl | ⟨_, ⟨_, hX⟩, rfl⟩); exacts [hx, hX]
    let hfin := (finite_intBox V Q).subset hcands_sub
    let best := Classical.choose (Finset.exists_min_image hfin.toFinset (tvObjective D F G)
      ⟨x, hfin.mem_toFinset.mpr (Set.mem_insert x _)⟩)
    exact if tvObjective D F G best < tvObjective D F G x then best else x
  · exact x

/-- Specification of `binaryAugmentStep`: feasibility in `intBox V Q`, non-increasing objective,
strict objective decrease on non-fixed steps, and optimality over all feasible `allowed` steps. -/
theorem binaryAugmentStep_spec (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (allowed : Set (Set V)) (sign : Bool) {x : V → ℤ} (hx : x ∈ intBox V Q) :
    let y := binaryAugmentStep D Q F G allowed sign x
    let step : Set V → V → ℤ := fun X ↦ if sign then x + charVec X else x - charVec X
    y ∈ intBox V Q ∧ tvObjective D F G y ≤ tvObjective D F G x ∧
      (y ≠ x → tvObjective D F G y < tvObjective D F G x) ∧
      (y = x → ∀ X ∈ allowed, step X ∈ intBox V Q →
        tvObjective D F G x ≤ tvObjective D F G (step X)) ∧
      (∀ X ∈ allowed, step X ∈ intBox V Q →
        tvObjective D F G y ≤ tvObjective D F G (step X)) := by
  classical
  intro y step
  let cands : Set (V → ℤ) := insert x (step '' {X ∈ allowed | step X ∈ intBox V Q})
  have hcands_sub : cands ⊆ intBox V Q := by rintro z (rfl | ⟨_, ⟨_, hX⟩, rfl⟩); exacts [hx, hX]
  let hfin := (finite_intBox V Q).subset hcands_sub
  have hne : hfin.toFinset.Nonempty := ⟨x, hfin.mem_toFinset.mpr (Set.mem_insert x _)⟩
  have hchoose :=
    Classical.choose_spec (Finset.exists_min_image hfin.toFinset (tvObjective D F G) hne)
  set best := Classical.choose (Finset.exists_min_image hfin.toFinset (tvObjective D F G) hne)
  have hy_def : y = if tvObjective D F G best < tvObjective D F G x then best else x := by
    simp [y, binaryAugmentStep, hx, best, cands, step]
  have hbest_le : ∀ X ∈ allowed, step X ∈ intBox V Q →
      tvObjective D F G best ≤ tvObjective D F G (step X) := fun X hX_all hX_box ↦
    hchoose.2 _ (hfin.mem_toFinset.mpr (Set.mem_insert_of_mem x ⟨X, ⟨hX_all, hX_box⟩, rfl⟩))
  rw [hy_def]
  split_ifs with hlt
  · exact ⟨hcands_sub (hfin.mem_toFinset.mp hchoose.1), hlt.le,
      fun _ ↦ hlt, fun hbx ↦ False.elim (lt_irrefl _ (hbx ▸ hlt)), hbest_le⟩
  · push Not at hlt
    exact ⟨hx, le_rfl, fun hne' ↦ False.elim (hne' rfl),
      fun _ X hX_all hX_box ↦ hlt.trans (hbest_le X hX_all hX_box),
      fun X hX_all hX_box ↦ hlt.trans (hbest_le X hX_all hX_box)⟩

private lemma subsetAugmentRound_step {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless)
    {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v))
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) {allowed : Set (Set V)}
    (hconn_sub : ∀ S : Set V, InducesWeaklyConnected D S → S ∈ allowed) {x : V → ℤ}
    (hx : x ∈ intBox V Q) :
    let r := binaryAugmentStep D Q F G allowed false (binaryAugmentStep D Q F G allowed true x)
    r ∈ intBox V Q ∧ (r ≠ x → tvObjective D F G r < tvObjective D F G x) ∧
      (r = x → IsUnconstrainedOptimal D Q F G x) := by
  intro r
  obtain ⟨h1_box, h1_le, h1_lt, h1_eq, -⟩ := binaryAugmentStep_spec D Q F G allowed true hx
  obtain ⟨h2_box, h2_le, h2_lt, h2_eq, -⟩ := binaryAugmentStep_spec D Q F G allowed false h1_box
  refine ⟨h2_box, fun hne ↦ if h21 : r = binaryAugmentStep D Q F G allowed true x then
      h21 ▸ h1_lt fun h10 ↦ hne (h21.trans h10) else (h2_lt h21).trans_le h1_le, fun heq ↦ ?_⟩
  have h10 : binaryAugmentStep D Q F G allowed true x = x := by
    by_contra h1_ne
    have := h1_lt h1_ne
    change tvObjective D F G r ≤ _ at h2_le
    rw [heq] at h2_le
    linarith
  refine isUnconstrainedOptimal_of_connected_moves hD hF hG hx fun S hS ↦
    ⟨h1_eq h10 S (hconn_sub S hS), ?_⟩
  have hd := h2_eq (heq.trans h10.symm) S (hconn_sub S hS)
  rwa [h10] at hd

private lemma iterateUntilFixed_spec {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless)
    {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ} (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v))
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) {allowed : Set (Set V)}
    (hconn_sub : ∀ S : Set V, InducesWeaklyConnected D S → S ∈ allowed) {f : (V → ℤ) → V → ℤ}
    (hf : ∀ x, f x =
      binaryAugmentStep D Q F G allowed false (binaryAugmentStep D Q F G allowed true x)) :
    ∀ {x₀ : V → ℤ}, x₀ ∈ intBox V Q →
      let out := iterateUntilFixed f (finite_intBox V Q).toFinset.card x₀
      (IsUnconstrainedOptimal D Q F G out ∧ f out = out) ∧ ∃ K : ℕ, out = f^[K] x₀ := by
  classical
  have hstep : ∀ x ∈ intBox V Q, f x ∈ intBox V Q ∧
      (f x ≠ x → tvObjective D F G (f x) < tvObjective D F G x) ∧
      (f x = x → IsUnconstrainedOptimal D Q F G x) := fun x hx ↦
    hf x ▸ subsetAugmentRound_step hD hF hG hconn_sub hx
  have haux : ∀ (k : ℕ) {x : V → ℤ}, x ∈ intBox V Q →
      ((finite_intBox V Q).toFinset.filter
        fun z ↦ tvObjective D F G z < tvObjective D F G x).card ≤ k →
      (IsUnconstrainedOptimal D Q F G (iterateUntilFixed f k x) ∧
        f (iterateUntilFixed f k x) = iterateUntilFixed f k x) ∧
        ∃ K : ℕ, iterateUntilFixed f k x = f^[K] x := by
    intro k; induction k with
    | zero =>
      intro x hx hcard0
      have heq : f x = x := by
        by_contra hne
        have hmem : f x ∈ (finite_intBox V Q).toFinset.filter
            (fun z ↦ tvObjective D F G z < tvObjective D F G x) := Finset.mem_filter.mpr
          ⟨(finite_intBox V Q).mem_toFinset.mpr (hstep x hx).1, (hstep x hx).2.1 hne⟩
        exact absurd (Finset.card_pos.mpr ⟨f x, hmem⟩) (by omega)
      exact ⟨⟨(hstep x hx).2.2 heq, heq⟩, 0, rfl⟩
    | succ k ih =>
      intro x hx hcard
      simp only [iterateUntilFixed]
      split_ifs with heq
      · exact ⟨⟨(hstep x hx).2.2 heq, heq⟩, 0, rfl⟩
      · have hlt := (hstep x hx).2.1 heq
        have hlt_card : ((finite_intBox V Q).toFinset.filter
            fun z ↦ tvObjective D F G z < tvObjective D F G (f x)).card <
            ((finite_intBox V Q).toFinset.filter
              fun z ↦ tvObjective D F G z < tvObjective D F G x).card :=
          Finset.card_lt_card ⟨fun z hz ↦ by
              rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hlt⟩,
            fun hsub ↦ lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
              ⟨(finite_intBox V Q).mem_toFinset.mpr (hstep x hx).1, hlt⟩))).2⟩
        obtain ⟨hopt, K, hK⟩ := ih (hstep x hx).1 (by omega)
        exact ⟨hopt, K + 1, by rwa [Function.iterate_succ_apply]⟩
  exact fun _ hx₀ ↦ haux _ hx₀ (Finset.card_filter_le _ _)

/-- One outer round of binary up-then-down subset augmentation over all `X : Set V`. -/
noncomputable def nlAugmentRound (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) : V → ℤ :=
  binaryAugmentStep D Q F G Set.univ false (binaryAugmentStep D Q F G Set.univ true x)
lemma nlAugmentRound_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) : nlAugmentRound D Q F G x =
      binaryAugmentStep D Q F G Set.univ false
        (binaryAugmentStep D Q F G Set.univ true x) := by rfl
/-- Iterated binary up-then-down augmentation run until stationarity in `intBox V Q`. -/
noncomputable def nlAugment (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) : V → ℤ :=
  iterateUntilFixed (nlAugmentRound D Q F G) (finite_intBox V Q).toFinset.card x
/-- Finite-step global convergence of `nlAugmentRound` on any loopless finite digraph with convex
`F v` and `G e` starting from `x₀ ∈ intBox V Q`. -/
theorem exists_iterate_nlAugmentRound_fixed_and_optimal {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v)) (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    {x₀ : V → ℤ} (hx₀ : x₀ ∈ intBox V Q) :
    ∃ K : ℕ, (nlAugmentRound D Q F G)^[K + 1] x₀ = (nlAugmentRound D Q F G)^[K] x₀ ∧
      IsUnconstrainedOptimal D Q F G ((nlAugmentRound D Q F G)^[K] x₀) := by
  obtain ⟨⟨hopt, hfix⟩, K, hK⟩ := iterateUntilFixed_spec hD hF hG
    (f := nlAugmentRound D Q F G) (fun S _ ↦ Set.mem_univ S) (fun _ ↦ rfl) hx₀
  exact ⟨K, by rw [Function.iterate_succ_apply', ← hK, hfix], hK ▸ hopt⟩
/-- Global optimality and stationarity of the output of `nlAugment D Q F G x₀`. -/
theorem nlAugment_isUnconstrainedOptimal {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v)) (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    {x₀ : V → ℤ} (hx₀ : x₀ ∈ intBox V Q) :
    IsUnconstrainedOptimal D Q F G (nlAugment D Q F G x₀) ∧
      nlAugmentRound D Q F G (nlAugment D Q F G x₀) = nlAugment D Q F G x₀ :=
  (iterateUntilFixed_spec hD hF hG (f := nlAugmentRound D Q F G)
    (fun S _ ↦ Set.mem_univ S) (fun _ ↦ rfl) hx₀).1
/-- One outer round of up-then-down binary augmentation restricted to weakly connected subsets. -/
noncomputable def connectedAugmentRound (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (x : V → ℤ) : V → ℤ :=
  binaryAugmentStep D Q F G {S | InducesWeaklyConnected D S} false
    (binaryAugmentStep D Q F G {S | InducesWeaklyConnected D S} true x)
lemma connectedAugmentRound_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) : connectedAugmentRound D Q F G x =
      binaryAugmentStep D Q F G {S | InducesWeaklyConnected D S} false
        (binaryAugmentStep D Q F G {S | InducesWeaklyConnected D S} true x) := by rfl
/-- Iterated connected-subgraph binary augmentation run until stationarity in `intBox V Q`. -/
noncomputable def connectedAugment (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (x : V → ℤ) : V → ℤ :=
  iterateUntilFixed (connectedAugmentRound D Q F G) (finite_intBox V Q).toFinset.card x
/-- Finite-step global convergence of `connectedAugmentRound` on any loopless finite digraph with
convex `F v` and `G e` starting from `x₀ ∈ intBox V Q`. -/
theorem exists_iterate_connectedAugmentRound_fixed_and_optimal {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v)) (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    {x₀ : V → ℤ} (hx₀ : x₀ ∈ intBox V Q) :
    ∃ K : ℕ, (connectedAugmentRound D Q F G)^[K + 1] x₀ = (connectedAugmentRound D Q F G)^[K] x₀ ∧
      IsUnconstrainedOptimal D Q F G ((connectedAugmentRound D Q F G)^[K] x₀) := by
  obtain ⟨⟨hopt, hfix⟩, K, hK⟩ := iterateUntilFixed_spec hD hF hG
    (allowed := {S | InducesWeaklyConnected D S}) (f := connectedAugmentRound D Q F G)
    (fun _ hS ↦ hS) (fun _ ↦ rfl) hx₀
  exact ⟨K, by rw [Function.iterate_succ_apply', ← hK, hfix], hK ▸ hopt⟩
/-- Global optimality and stationarity of the output of `connectedAugment D Q F G x₀`. -/
theorem connectedAugment_isUnconstrainedOptimal {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {F : V → ℝ → ℝ} {G : Arc D → ℝ → ℝ}
    (hF : ∀ v : V, ConvexOn ℝ Set.univ (F v)) (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    {x₀ : V → ℤ} (hx₀ : x₀ ∈ intBox V Q) :
    IsUnconstrainedOptimal D Q F G (connectedAugment D Q F G x₀) ∧
      connectedAugmentRound D Q F G (connectedAugment D Q F G x₀) = connectedAugment D Q F G x₀ :=
  (iterateUntilFixed_spec hD hF hG (allowed := {S | InducesWeaklyConnected D S})
    (f := connectedAugmentRound D Q F G) (fun _ hS ↦ hS) (fun _ ↦ rfl) hx₀).1
end ConnectedOptimalityAndAlgorithm1

/-! ### Polyhedral edges of $\mathcal{P}_{A_{\mathrm{TV}}}$ -/

section PolyhedralEdgesTV
/-- Identification of `tvRelaxationPolytope D Q` with `eqBoxPolyhedron`. -/
theorem tvRelaxationPolytope_eq_eqBoxPolyhedron {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) (Q : ℕ) :
    tvRelaxationPolytope D Q = ((tvConstraintMatrix D).map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron
      (fun _ : Arc D ↦ ((0 : ℤ) : ℝ)) (fun j ↦ (tvSubLower D Q j : ℝ))
      (fun j ↦ (tvSubUpper D Q j : ℝ)) := by
  classical
  ext z
  rw [mem_tvRelaxationPolytope_iff, Matrix.mem_eqBoxPolyhedron_iff]
  have hmul : ∀ e : Arc D, (((tvConstraintMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z) e =
      z (.inl e.1.1) - z (.inl e.1.2) - z (.inr e) := fun e ↦ by
    rw [show (((tvConstraintMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z) e =
        (((coboundaryMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ (z ∘ Sum.inl)) e - z (.inr e) by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
        Matrix.map_apply, tvConstraintMatrix_inl, tvConstraintMatrix_inr, Int.cast_ite,
        Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul, neg_one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring,
      coboundaryMatrix_real_mulVec hD]; rfl
  simp only [funext_iff, hmul, Int.cast_zero, Pi.le_def, Sum.forall, tvSubLower_inl,
    tvSubLower_inr, tvSubUpper_inl, tvSubUpper_inr, Int.cast_neg, Int.cast_natCast]
  exact ⟨fun ⟨heq, hbox⟩ ↦ ⟨fun e ↦ by linarith [heq e],
      ⟨fun v ↦ (hbox v).1, fun e ↦ by linarith [heq e, (hbox e.1.1).1, (hbox e.1.2).2]⟩,
      ⟨fun v ↦ (hbox v).2, fun e ↦ by linarith [heq e, (hbox e.1.1).2, (hbox e.1.2).1]⟩⟩,
    fun ⟨heq, ⟨hlo_v, _⟩, ⟨hhi_v, _⟩⟩ ↦ ⟨fun e ↦ by linarith [heq e], fun v ↦ ⟨hlo_v v, hhi_v v⟩⟩⟩
/-- Every edge `z₁ - z₂` of `tvRelaxationPolytope D Q` is a positive integer multiple of an element
of `(tvConstraintMatrix D).graverBasis`. -/
theorem exists_graver_zsmul_of_isPolyhedronEdge_tvRelaxationPolytope {V : Type*}
    [Fintype V] {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless) {Q : ℕ}
    {z₁ z₂ : (V ⊕ Arc D) → ℝ} (hedge : IsPolyhedronEdge (tvRelaxationPolytope D Q) z₁ z₂) :
    ∃ g ∈ (tvConstraintMatrix D).graverBasis, ∃ q : ℕ, 0 < q ∧
      z₁ - z₂ = fun j ↦ ((q : ℤ) * g j : ℝ) := by
  rw [tvRelaxationPolytope_eq_eqBoxPolyhedron hD Q] at hedge
  obtain ⟨g, hg, q, hq, heq⟩ :=
    Matrix.IsTotallyUnimodular.exists_graverBasis_zsmul_of_isPolyhedronEdge_eqBoxPolyhedron
      (isTotallyUnimodular_tvConstraintMatrix hD) hedge
  exact ⟨g, hg, q, hq, by rw [heq]; ext j; simp [Pi.smul_apply, zsmul_eq_mul]⟩
/-- For adjacent vertices `z₁, z₂` of `tvRelaxationPolytope D Q`, `z₁ (.inl ·) - z₂ (.inl ·)` is a
nonzero integer multiple of `charVec S` for a weakly connected `S : Set V`. -/
theorem exists_connected_charVec_zsmul_of_isPolyhedronEdge_tvRelaxationPolytope
    {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless) {Q : ℕ}
    {z₁ z₂ : (V ⊕ Arc D) → ℝ} (hedge : IsPolyhedronEdge (tvRelaxationPolytope D Q) z₁ z₂) :
    ∃ S : Set V, InducesWeaklyConnected D S ∧ ∃ m : ℤ, m ≠ 0 ∧
      ∀ v : V, z₁ (.inl v) - z₂ (.inl v) = (m : ℝ) * (charVec S v : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨g, hg, q, hq, heq⟩ :=
    exists_graver_zsmul_of_isPolyhedronEdge_tvRelaxationPolytope hD hedge
  obtain ⟨S, hS, rfl | rfl⟩ := (mem_graverBasis_tvConstraintMatrix_iff hD).mp hg
  · exact ⟨S, hS, (q : ℤ), by omega, fun v ↦ by simpa using congrFun heq (.inl v)⟩
  · refine ⟨S, hS, -(q : ℤ), by omega, fun v ↦ ?_⟩
    have hv := congrFun heq (.inl v)
    simp only [Pi.sub_apply, Pi.neg_apply, Sum.elim_inl, mul_neg, Int.cast_neg] at hv ⊢
    push_cast at hv ⊢
    linarith
end PolyhedralEdgesTV

end

end Papers.arxiv_2508_05822
