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

public import Papers.arxiv_2508_05822.Defs

import PaperLib.Combinatorics.SimpleGraph.CycleSpace

/-!
# Rooted Spanning Forest Characterization of Split TV Basic Solutions

This module formalizes bases, basic solutions, nonbasic subdigraphs, and the rooted spanning
forest characterization of basic solutions for the split total variation linear relaxation from
Section 3.2 of Dominic Yang, Sven Leyffer, and Miles Bakenhus, *"Augmentation Algorithms for
Integer Programs with Total Variation-like Regularization"* (`arXiv:2508.05822`):

1. **Bases and basic solutions of the split TV linear system**:
   invertible column bases `IsTvSplitBasis`, equivalence with cardinality and triviality of kernel
   elements supported on the basis (`isTvSplitBasis_iff_card_and_unique_zero`), unique extension of
   nonbasic assignments (`IsTvSplitBasis.existsUnique_solution`), and basic / basic feasible
   solution predicates (`IsTvSplitBasicSolution`, `IsTvSplitBasicFeasibleSolution`), together with
   nonbasic vertex and arc sets (`nonbasicVertices`, `nonbasicPosArcs`, `nonbasicNegArcs`) and the
   nonbasic spanning subdigraph `nonbasicSubdigraph`.
2. **Characterization of basic solutions via rooted spanning forests (Proposition 11)**:
   the exact nonbasic cardinality identity (`IsTvSplitBasis.ncard_nonbasic_eq`), nonbasic arc
   covering `nonbasicPosArcs D B ∪ nonbasicNegArcs D B = Set.univ`
   (`IsTvSplitBasis.nonbasicPosArcs_union_nonbasicNegArcs`), unique nonbasic root per connected
   component (`IsTvSplitBasis.existsUnique_nonbasicVertex_in_component`), and orientation plus
   acyclicity of `nonbasicSubdigraph` (`IsTvSplitBasis.isOriented_nonbasicSubdigraph`,
   `IsTvSplitBasis.isAcyclic_nonbasicSubdigraph`), assembled into
   `tv_linear_basic_characterization`.

## Main declarations

- `nonbasicVertices`, `nonbasicPosArcs`, `nonbasicNegArcs`, `nonbasicSubdigraph`,
  `nonbasicSubdigraph_le`
- `IsTvSplitBasis`, `isTvSplitBasis_iff_card_and_unique_zero`,
  `IsTvSplitBasis.existsUnique_solution`, `IsTvSplitBasicSolution`,
  `IsTvSplitBasicFeasibleSolution`
- `tvSplitMatrix_real_mulVec`, `IsTvSplitBasis.ncard_nonbasic_eq`,
  `IsTvSplitBasis.nonbasicPosArcs_union_nonbasicNegArcs`,
  `IsTvSplitBasis.existsUnique_nonbasicVertex_in_component`,
  `IsTvSplitBasis.isOriented_nonbasicSubdigraph`, `IsTvSplitBasis.isAcyclic_nonbasicSubdigraph`,
  `tv_linear_basic_characterization`

## Source correspondence

Compiled source in `CoAP_submission.tex` (Section 3.2):
- Bases and nonbasic subdigraph: `IsTvSplitBasis`, `isTvSplitBasis_iff_card_and_unique_zero`,
  `IsTvSplitBasis.existsUnique_solution`, `IsTvSplitBasicSolution`,
  `IsTvSplitBasicFeasibleSolution`, `nonbasicVertices`, `nonbasicPosArcs`, `nonbasicNegArcs`,
  `nonbasicSubdigraph`.
- `\label{prop:tv-linear-basic}`: `IsTvSplitBasis.ncard_nonbasic_eq`,
  `IsTvSplitBasis.nonbasicPosArcs_union_nonbasicNegArcs`,
  `IsTvSplitBasis.existsUnique_nonbasicVertex_in_component`,
  `IsTvSplitBasis.isOriented_nonbasicSubdigraph`, `IsTvSplitBasis.isAcyclic_nonbasicSubdigraph`,
  `tv_linear_basic_characterization`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Bases, basic solutions, and nonbasic subdigraphs of the split TV system -/

section NonbasicSubdigraph
variable {V : Type*}

/-- Set $\mathcal{V}_{NB}$ of vertices whose variable `x_v` is nonbasic with respect to `B`. -/
def nonbasicVertices (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) : Set V :=
  {v | Sum.inl v ∉ B}

lemma nonbasicVertices_def (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) :
    nonbasicVertices D B = {v | Sum.inl v ∉ B} := by rfl

@[simp, grind =] theorem mem_nonbasicVertices_iff {D : Digraph V}
    {B : Set (V ⊕ Arc D ⊕ Arc D)} {v : V} : v ∈ nonbasicVertices D B ↔ Sum.inl v ∉ B := by rfl

/-- Set $\mathcal{E}^+$ of arcs whose variable $a^+_e$ is nonbasic with respect to `B`. -/
def nonbasicPosArcs (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) : Set (Arc D) :=
  {e | Sum.inr (.inl e) ∉ B}

lemma nonbasicPosArcs_def (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) :
    nonbasicPosArcs D B = {e | Sum.inr (.inl e) ∉ B} := by rfl

@[simp, grind =] theorem mem_nonbasicPosArcs_iff {D : Digraph V}
    {B : Set (V ⊕ Arc D ⊕ Arc D)} {e : Arc D} :
    e ∈ nonbasicPosArcs D B ↔ Sum.inr (.inl e) ∉ B := by rfl

/-- Set $\mathcal{E}^-$ of arcs whose variable $a^-_e$ is nonbasic with respect to `B`. -/
def nonbasicNegArcs (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) : Set (Arc D) :=
  {e | Sum.inr (.inr e) ∉ B}

lemma nonbasicNegArcs_def (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) :
    nonbasicNegArcs D B = {e | Sum.inr (.inr e) ∉ B} := by rfl

@[simp, grind =] theorem mem_nonbasicNegArcs_iff {D : Digraph V}
    {B : Set (V ⊕ Arc D ⊕ Arc D)} {e : Arc D} :
    e ∈ nonbasicNegArcs D B ↔ Sum.inr (.inr e) ∉ B := by rfl

/-- Spanning subdigraph $\mathcal{G}_{NB} = (\mathcal{V}, \mathcal{E}^+ \cap \mathcal{E}^-)$
whose arcs are precisely those for which both $a^+_e$ and $a^-_e$ are nonbasic. -/
def nonbasicSubdigraph (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) : Digraph V where
  Adj u v := ∃ h : D.Adj u v, (⟨(u, v), h⟩ : Arc D) ∈ nonbasicPosArcs D B ∩ nonbasicNegArcs D B

lemma nonbasicSubdigraph_def (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) :
    nonbasicSubdigraph D B =
      ⟨fun u v ↦ ∃ h : D.Adj u v,
        (⟨(u, v), h⟩ : Arc D) ∈ nonbasicPosArcs D B ∩ nonbasicNegArcs D B⟩ := by rfl

@[simp, grind =] theorem nonbasicSubdigraph_adj {D : Digraph V} {B : Set (V ⊕ Arc D ⊕ Arc D)}
    {u v : V} :
    (nonbasicSubdigraph D B).Adj u v ↔
      ∃ h : D.Adj u v, (⟨(u, v), h⟩ : Arc D) ∈ nonbasicPosArcs D B ∩ nonbasicNegArcs D B := by
  rfl

/-- `nonbasicSubdigraph D B` is a spanning subdigraph of `D`. -/
theorem nonbasicSubdigraph_le (D : Digraph V) (B : Set (V ⊕ Arc D ⊕ Arc D)) :
    nonbasicSubdigraph D B ≤ D := fun _ _ h ↦ h.1

end NonbasicSubdigraph

section Bases
variable {V : Type*} [Fintype V]

/-- A column subset `B : Set (V ⊕ Arc D ⊕ Arc D)` is a simplex basis for `tvSplitMatrix D` over
`ℝ` if there exists an enumeration `e : Arc D ≃ B` such that the corresponding `|E| × |E|`
real submatrix `((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)).submatrix id (Subtype.val ∘ e)` has
nonzero determinant. -/
noncomputable def IsTvSplitBasis (D : Digraph V) [DecidableRel D.Adj]
    (B : Set (V ⊕ Arc D ⊕ Arc D)) : Prop :=
  ∃ e : Arc D ≃ ↑B, by
    classical
    exact (((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)).submatrix id (Subtype.val ∘ e)).det ≠ 0

lemma isTvSplitBasis_def (D : Digraph V) [DecidableRel D.Adj]
    (B : Set (V ⊕ Arc D ⊕ Arc D)) :
    IsTvSplitBasis D B = ∃ e : Arc D ≃ ↑B, by
      classical
      exact (((tvSplitMatrix D).map (Int.cast : ℤ →
        ℝ)).submatrix id (Subtype.val ∘ e)).det ≠ 0 := by
  rfl

@[simp, grind =] theorem isTvSplitBasis_iff {D : Digraph V} [DecidableRel D.Adj]
    {B : Set (V ⊕ Arc D ⊕ Arc D)} :
    IsTvSplitBasis D B ↔ ∃ e : Arc D ≃ ↑B, by
      classical
      exact (((tvSplitMatrix D).map (Int.cast : ℤ →
        ℝ)).submatrix id (Subtype.val ∘ e)).det ≠ 0 := by
  rfl

private lemma tvSplitMatrix_real_mulVec_of_support {D : Digraph V} [DecidableRel D.Adj]
    {B : Set (V ⊕ Arc D ⊕ Arc D)} (e : Arc D ≃ ↑B) (z : (V ⊕ Arc D ⊕ Arc D) → ℝ)
    (hz : ∀ j ∉ B, z j = 0) :
    ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z =
      (((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)).submatrix id (Subtype.val ∘ e)) *ᵥ
        (fun a : Arc D ↦ z (e a).1) := by
  classical
  let A_ℝ : Matrix (Arc D) (V ⊕ Arc D ⊕ Arc D) ℝ := (tvSplitMatrix D).map (Int.cast : ℤ → ℝ)
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  let S : Finset (V ⊕ Arc D ⊕ Arc D) := (Set.toFinite B).toFinset
  have hB : ∑ j : V ⊕ Arc D ⊕ Arc D, A_ℝ r j * z j = ∑ j ∈ S, A_ℝ r j * z j := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
    have hjB : j ∉ B := fun h ↦ hj ((Set.Finite.mem_toFinset _).mpr h)
    simp [hz j hjB]
  let hcoe : S ≃ ↑B :=
    ⟨fun x ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩,
     fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr y.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum1 : ∑ j ∈ S, A_ℝ r j * z j = ∑ x : S, A_ℝ r x.1 * z x.1 :=
    (Finset.sum_coe_sort S (fun j ↦ A_ℝ r j * z j)).symm
  have hsum2 : ∑ x : S, A_ℝ r x.1 * z x.1 = ∑ y : ↑B, A_ℝ r y.1 * z y.1 :=
    Fintype.sum_equiv hcoe _ (fun y ↦ A_ℝ r y.1 * z y.1) (fun _ ↦ rfl)
  have hsum3 : ∑ y : ↑B, A_ℝ r y.1 * z y.1 = ∑ a : Arc D, A_ℝ r (e a).1 * z (e a).1 :=
    (Fintype.sum_equiv e (fun a ↦ A_ℝ r (e a).1 * z (e a).1)
      (fun y ↦ A_ℝ r y.1 * z y.1) (fun _ ↦ rfl)).symm
  change ∑ j : V ⊕ Arc D ⊕ Arc D, A_ℝ r j * z j = ∑ a : Arc D, A_ℝ r (e a).1 * z (e a).1
  rw [hB, hsum1, hsum2, hsum3]

/-- Characterization of `IsTvSplitBasis D B`: `B` is a basis if and only if
`B.ncard = Fintype.card (Arc D)` and the only vector in the real kernel of `tvSplitMatrix D`
vanishing outside `B` is `0`. -/
theorem isTvSplitBasis_iff_card_and_unique_zero {D : Digraph V} [DecidableRel D.Adj]
    {B : Set (V ⊕ Arc D ⊕ Arc D)} :
    IsTvSplitBasis D B ↔
      B.ncard = Fintype.card (Arc D) ∧
        ∀ z : (V ⊕ Arc D ⊕ Arc D) → ℝ,
          ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 → (∀ j ∉ B, z j = 0) → z = 0 := by
  classical
  let A_ℝ : Matrix (Arc D) (V ⊕ Arc D ⊕ Arc D) ℝ := (tvSplitMatrix D).map (Int.cast : ℤ → ℝ)
  constructor
  · rintro ⟨e, hdet⟩
    refine ⟨?_, fun z hAz hz_out ↦ ?_⟩
    · rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card]
    · have hsub_mul :
          (A_ℝ.submatrix id (Subtype.val ∘ e)) *ᵥ (fun a : Arc D ↦ z (e a).1) = 0 := by
        rw [← tvSplitMatrix_real_mulVec_of_support e z hz_out, hAz]
      have hbasic : (fun a : Arc D ↦ z (e a).1) = 0 :=
        Matrix.eq_zero_of_mulVec_eq_zero hdet hsub_mul
      ext j
      by_cases hj : j ∈ B
      · obtain ⟨a, ha⟩ := e.surjective ⟨j, hj⟩
        have hja : (e a).1 = j := congrArg Subtype.val ha
        simpa [hja] using congrFun hbasic a
      · exact hz_out j hj
  · rintro ⟨hcard, huniq⟩
    have hcard' : Fintype.card (Arc D) = Fintype.card ↑B := by
      have h1 : Fintype.card (Arc D) = Nat.card (Arc D) := (Nat.card_eq_fintype_card).symm
      have h2 : Fintype.card ↑B = Nat.card ↑B := (Nat.card_eq_fintype_card).symm
      rw [h1, h2, Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card]
    let e : Arc D ≃ ↑B := Fintype.equivOfCardEq hcard'
    refine ⟨e, ?_⟩
    intro hdet0
    obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let z : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦
      if hj : j ∈ B then w (e.symm ⟨j, hj⟩) else 0
    have hz_out : ∀ j ∉ B, z j = 0 := fun j hj ↦ dite_eq_right hj
    have hz_in : ∀ a : Arc D, z (e a).1 = w a := fun a ↦ by simp [z, (e a).2]
    have hAz : A_ℝ *ᵥ z = 0 := by
      rw [tvSplitMatrix_real_mulVec_of_support e z hz_out]
      have hfun : (fun a : Arc D ↦ z (e a).1) = w := funext hz_in
      rwa [hfun]
    have hz0 := huniq z hAz hz_out
    apply hw_ne; ext a; rw [← hz_in a, hz0]; rfl

/-- Unique solution property of a simplex basis `B`: given any nonbasic assignment `zNB`, there
exists a unique `z` solving `((tvSplitMatrix D).map Int.cast) *ᵥ z = 0` and agreeing with `zNB`
outside `B`. -/
theorem IsTvSplitBasis.existsUnique_solution {D : Digraph V} [DecidableRel D.Adj]
    {B : Set (V ⊕ Arc D ⊕ Arc D)} (hB : IsTvSplitBasis D B) (zNB : (V ⊕ Arc D ⊕ Arc D) → ℝ) :
    ∃! z : (V ⊕ Arc D ⊕ Arc D) → ℝ,
      ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 ∧ ∀ j ∉ B, z j = zNB j := by
  classical
  rcases hB with ⟨e, hdet⟩
  let A_ℝ : Matrix (Arc D) (V ⊕ Arc D ⊕ Arc D) ℝ := (tvSplitMatrix D).map (Int.cast : ℤ → ℝ)
  let M : Matrix (Arc D) (Arc D) ℝ := A_ℝ.submatrix id (Subtype.val ∘ e)
  let zOut : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦ if j ∈ B then 0 else zNB j
  let w : Arc D → ℝ := -(M⁻¹ *ᵥ (A_ℝ *ᵥ zOut))
  let z : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦
    if hj : j ∈ B then w (e.symm ⟨j, hj⟩) else zNB j
  have hz_out : ∀ j ∉ B, z j = zNB j := fun j hj ↦ dite_eq_right hj
  let zIn : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦
    if hj : j ∈ B then w (e.symm ⟨j, hj⟩) else 0
  have hz_split : z = zIn + zOut := by ext j; by_cases hj : j ∈ B <;> simp [z, zIn, zOut, hj]
  have hzIn_out : ∀ j ∉ B, zIn j = 0 := fun j hj ↦ dite_eq_right hj
  have hzIn_in : (fun a : Arc D ↦ zIn (e a).1) = w := by ext a; simp [zIn, (e a).2]
  have hM_mul : M *ᵥ w = -(A_ℝ *ᵥ zOut) := by
    dsimp [w]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hAz : A_ℝ *ᵥ z = 0 := by
    rw [hz_split, Matrix.mulVec_add, tvSplitMatrix_real_mulVec_of_support e zIn hzIn_out, hzIn_in,
      show A_ℝ.submatrix id (Subtype.val ∘ e) = M from rfl, hM_mul, neg_add_cancel]
  refine ⟨z, ⟨hAz, hz_out⟩, fun z' ⟨hAz', hz'_out⟩ ↦ ?_⟩
  have hdiff_ker : A_ℝ *ᵥ (z' - z) = 0 := by rw [Matrix.mulVec_sub, hAz', hAz, sub_zero]
  have hdiff_out : ∀ j ∉ B, (z' - z) j = 0 := fun j hj ↦ by simp [hz'_out j hj, hz_out j hj]
  exact sub_eq_zero.mp ((isTvSplitBasis_iff_card_and_unique_zero.mp ⟨e, hdet⟩).2
    (z' - z) hdiff_ker hdiff_out)

/-- A basic solution `(B, z)` of the split total variation system over `[0, Q]^V`, where `B` is
a basis of `tvSplitMatrix D`, `z` lies in the real kernel of `tvSplitMatrix D`, every nonbasic
vertex variable equals `0` or `Q`, and every nonbasic arc variable equals `0`. -/
def IsTvSplitBasicSolution (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (B : Set (V ⊕ Arc D ⊕ Arc D)) (z : (V ⊕ Arc D ⊕ Arc D) → ℝ) : Prop :=
  IsTvSplitBasis D B ∧
    ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 ∧
    (∀ v : V, Sum.inl v ∉ B → z (.inl v) = 0 ∨ z (.inl v) = (Q : ℝ)) ∧
    (∀ e : Arc D, Sum.inr (.inl e) ∉ B → z (.inr (.inl e)) = 0) ∧
    (∀ e : Arc D, Sum.inr (.inr e) ∉ B → z (.inr (.inr e)) = 0)

lemma isTvSplitBasicSolution_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (B : Set (V ⊕ Arc D ⊕ Arc D)) (z : (V ⊕ Arc D ⊕ Arc D) → ℝ) :
    IsTvSplitBasicSolution D Q B z =
      (IsTvSplitBasis D B ∧
        ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 ∧
        (∀ v : V, Sum.inl v ∉ B → z (.inl v) = 0 ∨ z (.inl v) = (Q : ℝ)) ∧
        (∀ e : Arc D, Sum.inr (.inl e) ∉ B → z (.inr (.inl e)) = 0) ∧
        (∀ e : Arc D, Sum.inr (.inr e) ∉ B → z (.inr (.inr e)) = 0)) := by rfl

@[simp, grind =] theorem isTvSplitBasicSolution_iff {D : Digraph V} [DecidableRel D.Adj]
    {Q : ℕ} {B : Set (V ⊕ Arc D ⊕ Arc D)} {z : (V ⊕ Arc D ⊕ Arc D) → ℝ} :
    IsTvSplitBasicSolution D Q B z ↔
      IsTvSplitBasis D B ∧
        ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 ∧
        (∀ v : V, Sum.inl v ∉ B → z (.inl v) = 0 ∨ z (.inl v) = (Q : ℝ)) ∧
        (∀ e : Arc D, Sum.inr (.inl e) ∉ B → z (.inr (.inl e)) = 0) ∧
        (∀ e : Arc D, Sum.inr (.inr e) ∉ B → z (.inr (.inr e)) = 0) := by rfl

/-- A basic feasible solution `(B, z)` of the split total variation relaxation
`tvSplitPolyhedron D Q` is a basic solution belonging to `tvSplitPolyhedron D Q`. -/
def IsTvSplitBasicFeasibleSolution (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (B : Set (V ⊕ Arc D ⊕ Arc D)) (z : (V ⊕ Arc D ⊕ Arc D) → ℝ) : Prop :=
  IsTvSplitBasicSolution D Q B z ∧ z ∈ tvSplitPolyhedron D Q

lemma isTvSplitBasicFeasibleSolution_def (D : Digraph V) [DecidableRel D.Adj] (Q : ℕ)
    (B : Set (V ⊕ Arc D ⊕ Arc D)) (z : (V ⊕ Arc D ⊕ Arc D) → ℝ) :
    IsTvSplitBasicFeasibleSolution D Q B z =
      (IsTvSplitBasicSolution D Q B z ∧ z ∈ tvSplitPolyhedron D Q) := by rfl

@[simp, grind =] theorem isTvSplitBasicFeasibleSolution_iff {D : Digraph V} [DecidableRel D.Adj]
    {Q : ℕ} {B : Set (V ⊕ Arc D ⊕ Arc D)} {z : (V ⊕ Arc D ⊕ Arc D) → ℝ} :
    IsTvSplitBasicFeasibleSolution D Q B z ↔
      IsTvSplitBasicSolution D Q B z ∧ z ∈ tvSplitPolyhedron D Q := by rfl

end Bases

/-! ### Rooted spanning forest characterization of basic solutions -/

section Proposition11
variable {V : Type*}

/-- Pointwise evaluation of `(tvSplitMatrix D).map (Int.cast : ℤ → ℝ) *ᵥ z` on a loopless
finite digraph. -/
theorem tvSplitMatrix_real_mulVec [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (z : (V ⊕ Arc D ⊕ Arc D) → ℝ) (e : Arc D) :
    (((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z) e =
      z (.inl e.1.1) - z (.inl e.1.2) - z (.inr (.inl e)) + z (.inr (.inr e)) := by
  classical
  have h1 : (((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z) e =
      (∑ w : V, ((coboundaryMatrix D).map (Int.cast : ℤ → ℝ)) e w * z (.inl w)) -
        z (.inr (.inl e)) + z (.inr (.inr e)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type,
      tvSplitMatrix_inl, tvSplitMatrix_inr_inl, tvSplitMatrix_inr_inr,
      Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul, neg_one_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [h1, show (∑ w : V, ((coboundaryMatrix D).map (Int.cast : ℤ → ℝ)) e w * z (.inl w)) =
      (((coboundaryMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ (z ∘ Sum.inl)) e from rfl,
    coboundaryMatrix_real_mulVec hD]
  rfl

/-- For any basis `B` of `tvSplitMatrix D`, the total number of nonbasic variables equals
`Fintype.card V + Fintype.card (Arc D)`. -/
theorem IsTvSplitBasis.ncard_nonbasic_eq [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    {B : Set (V ⊕ Arc D ⊕ Arc D)} (hB : IsTvSplitBasis D B) :
    (nonbasicVertices D B).ncard + (nonbasicPosArcs D B).ncard + (nonbasicNegArcs D B).ncard =
      Fintype.card V + Fintype.card (Arc D) := by
  classical
  have hcard : B.ncard = Fintype.card (Arc D) :=
    (isTvSplitBasis_iff_card_and_unique_zero.mp hB).1
  have hcompl : Bᶜ.ncard = Fintype.card (V ⊕ Arc D ⊕ Arc D) - B.ncard := by
    have hsum := B.ncard_add_ncard_compl (Set.toFinite B)
    rw [Nat.card_eq_fintype_card] at hsum
    omega
  let e : ↥Bᶜ ≃
      (↥(nonbasicVertices D B) ⊕ ↥(nonbasicPosArcs D B) ⊕ ↥(nonbasicNegArcs D B)) :=
    { toFun := fun ⟨j, hj⟩ ↦ match j with
        | .inl v => .inl ⟨v, hj⟩
        | .inr (.inl a) => .inr (.inl ⟨a, hj⟩)
        | .inr (.inr a) => .inr (.inr ⟨a, hj⟩)
      invFun := fun k ↦ match k with
        | .inl v => ⟨.inl v.1, v.2⟩
        | .inr (.inl a) => ⟨.inr (.inl a.1), a.2⟩
        | .inr (.inr a) => ⟨.inr (.inr a.1), a.2⟩
      left_inv := fun ⟨j, _⟩ ↦ by rcases j with v | (a | a) <;> rfl
      right_inv := fun k ↦ by rcases k with v | (a | a) <;> rfl }
  have hncard_bc : Bᶜ.ncard =
      (nonbasicVertices D B).ncard + (nonbasicPosArcs D B).ncard + (nonbasicNegArcs D B).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sum, Nat.card_sum,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, add_assoc]
  rw [← hncard_bc, hcompl, hcard, Fintype.card_sum, Fintype.card_sum]
  omega

/-- For any basis `B` of `tvSplitMatrix D` on a loopless digraph, every arc has at least one of
$a^+_e, a^-_e$ nonbasic: `nonbasicPosArcs D B ∪ nonbasicNegArcs D B = Set.univ`. -/
theorem IsTvSplitBasis.nonbasicPosArcs_union_nonbasicNegArcs [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {B : Set (V ⊕ Arc D ⊕ Arc D)}
    (hB : IsTvSplitBasis D B) :
    nonbasicPosArcs D B ∪ nonbasicNegArcs D B = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun e₀ ↦ ?_
  by_contra hnot
  rw [Set.mem_union, not_or, mem_nonbasicPosArcs_iff, mem_nonbasicNegArcs_iff, not_not,
    not_not] at hnot
  let z : (V ⊕ Arc D ⊕ Arc D) → ℝ := Sum.elim 0 (Sum.elim (Pi.single e₀ 1) (Pi.single e₀ 1))
  have hAz : ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 := by
    ext e
    rw [tvSplitMatrix_real_mulVec hD]
    by_cases he : e = e₀
    · subst he; simp [z]
    · simp [z, Pi.single_eq_of_ne he]
  have hz_out : ∀ j ∉ B, z j = 0 := fun j hj ↦ by
    rcases j with v | (e | e)
    · rfl
    · simp only [z, Sum.elim_inr, Sum.elim_inl]
      refine Pi.single_eq_of_ne (M := fun _ : Arc D ↦ ℝ) (fun he ↦ hj ?_) 1
      rw [he]; exact hnot.1
    · simp only [z, Sum.elim_inr]
      refine Pi.single_eq_of_ne (M := fun _ : Arc D ↦ ℝ) (fun he ↦ hj ?_) 1
      rw [he]; exact hnot.2
  have hz0 := (isTvSplitBasis_iff_card_and_unique_zero.mp hB).2 z hAz hz_out
  have h1 : z (.inr (.inl e₀)) = 0 := by rw [hz0]; rfl
  simp [z] at h1

/-- In every connected component of `(nonbasicSubdigraph D B).toSimpleGraphInclusive`, there is a
unique vertex whose `x_v` variable is nonbasic (`v ∈ nonbasicVertices D B`). -/
theorem IsTvSplitBasis.existsUnique_nonbasicVertex_in_component [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {B : Set (V ⊕ Arc D ⊕ Arc D)}
    (hB : IsTvSplitBasis D B)
    (C : (nonbasicSubdigraph D B).toSimpleGraphInclusive.ConnectedComponent) :
    ∃! v : V, v ∈ C.supp ∧ v ∈ nonbasicVertices D B := by
  classical
  have huniq := (isTvSplitBasis_iff_card_and_unique_zero.mp hB).2
  have hex : ∃ v : V, v ∈ C.supp ∧ v ∈ nonbasicVertices D B := by
    by_contra hnone
    push Not at hnone
    let x : V → ℝ := fun v ↦ if v ∈ C.supp then 1 else 0
    let aPos : Arc D → ℝ := fun e ↦ if Sum.inr (.inl e) ∈ B then x e.1.1 - x e.1.2 else 0
    let aNeg : Arc D → ℝ := fun e ↦ if Sum.inr (.inl e) ∈ B then 0 else x e.1.2 - x e.1.1
    let z : (V ⊕ Arc D ⊕ Arc D) → ℝ := Sum.elim x (Sum.elim aPos aNeg)
    have ha_diff : ∀ e : Arc D, aPos e - aNeg e = x e.1.1 - x e.1.2 := fun e ↦ by
      dsimp [aPos, aNeg]; split_ifs <;> ring
    have hAz : ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ z = 0 := by
      ext e
      rw [tvSplitMatrix_real_mulVec hD]
      dsimp [z]
      linarith [ha_diff e]
    have hz_out : ∀ j ∉ B, z j = 0 := by
      intro j hj
      rcases j with v | (e | e)
      · change x v = 0
        have hv : v ∉ C.supp := fun hmem ↦ hnone v hmem hj
        exact ite_eq_right hv
      · simp [z, aPos, hj]
      · dsimp [z, aNeg]
        by_cases hpos : Sum.inr (.inl e) ∈ B
        · exact ite_eq_left hpos
        · rw [ite_eq_right hpos]
          have hadj : (nonbasicSubdigraph D B).Adj e.1.1 e.1.2 := ⟨e.2, hpos, hj⟩
          have hreach : (nonbasicSubdigraph D B).toSimpleGraphInclusive.Adj e.1.1 e.1.2 :=
            ⟨arc_ne hD e, .inl hadj⟩
          have hcomp_eq :
              (nonbasicSubdigraph D B).toSimpleGraphInclusive.connectedComponentMk e.1.1 =
                (nonbasicSubdigraph D B).toSimpleGraphInclusive.connectedComponentMk e.1.2 :=
            SimpleGraph.ConnectedComponent.sound hreach.reachable
          have heq_supp : (e.1.1 ∈ C.supp ↔ e.1.2 ∈ C.supp) := by
            simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, hcomp_eq]
          change (if e.1.2 ∈ C.supp then (1 : ℝ) else 0) -
              (if e.1.1 ∈ C.supp then (1 : ℝ) else 0) = 0
          by_cases h1 : e.1.1 ∈ C.supp
          · rw [ite_eq_left (heq_supp.mp h1), ite_eq_left h1, sub_self]
          · rw [ite_eq_right (mt heq_supp.mpr h1), ite_eq_right h1, sub_self]
    have hz0 := huniq z hAz hz_out
    obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    have h1 : z (.inl v₀) = 0 := by rw [hz0]; rfl
    change x v₀ = 0 at h1
    rw [show x v₀ = 1 from ite_eq_left hv₀] at h1
    norm_num at h1
  obtain ⟨v₁, hv₁C, hv₁NB⟩ := hex
  refine ⟨v₁, ⟨hv₁C, hv₁NB⟩, fun v₂ ⟨hv₂C, hv₂NB⟩ ↦ ?_⟩
  by_contra hne
  let zNB : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦ if j = Sum.inl v₁ then 1 else 0
  obtain ⟨z, ⟨hAz, hz_out⟩, _⟩ := hB.existsUnique_solution zNB
  have hconst : ∀ {u w : V},
      (nonbasicSubdigraph D B).toSimpleGraphInclusive.Reachable u w → z (.inl u) = z (.inl w) := by
    intro u w ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u x w hadj _ ih =>
      have hsub : ∀ {a b : V}, (nonbasicSubdigraph D B).Adj a b → z (.inl a) = z (.inl b) := by
        intro a b ⟨hab, haPos, haNeg⟩
        let e : Arc D := ⟨(a, b), hab⟩
        have heq := congrFun hAz e
        rw [tvSplitMatrix_real_mulVec hD, Pi.zero_apply] at heq
        have hp0 : z (.inr (.inl e)) = 0 := by rw [hz_out (.inr (.inl e)) haPos]; simp [zNB]
        have hn0 : z (.inr (.inr e)) = 0 := by rw [hz_out (.inr (.inr e)) haNeg]; simp [zNB]
        linarith
      exact (hadj.2.elim hsub fun h ↦ (hsub h).symm).trans ih
  have hreach12 : (nonbasicSubdigraph D B).toSimpleGraphInclusive.Reachable v₁ v₂ := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₁C hv₂C
    exact SimpleGraph.ConnectedComponent.eq.mp (hv₁C.trans hv₂C.symm)
  have hv₁_val : z (.inl v₁) = 1 := by simp [hz_out (.inl v₁) hv₁NB, zNB]
  have hv₂_val : z (.inl v₂) = 0 := by
    rw [hz_out (.inl v₂) hv₂NB]
    exact ite_eq_right (fun h : Sum.inl v₂ = Sum.inl v₁ ↦ hne (Sum.inl.inj h))
  have heq12 := hconst hreach12
  linarith

private lemma ncard_nonbasicVertices_eq_card_connectedComponent [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {B : Set (V ⊕ Arc D ⊕ Arc D)}
    (hB : IsTvSplitBasis D B) :
    (nonbasicVertices D B).ncard =
      Nat.card (nonbasicSubdigraph D B).toSimpleGraphInclusive.ConnectedComponent := by
  classical
  let G := (nonbasicSubdigraph D B).toSimpleGraphInclusive
  have huniq : ∀ C : G.ConnectedComponent, ∃! v : V, v ∈ C.supp ∧ v ∈ nonbasicVertices D B :=
    fun C ↦ hB.existsUnique_nonbasicVertex_in_component hD C
  let f : ↥(nonbasicVertices D B) → G.ConnectedComponent := fun v ↦ G.connectedComponentMk v.1
  have hf_bij : Function.Bijective f := by
    refine ⟨fun v₁ v₂ heq ↦ ?_, fun C ↦ ?_⟩
    · have hv₁ : v₁.1 ∈ (G.connectedComponentMk v₁.1).supp := rfl
      have hv₂ : v₂.1 ∈ (G.connectedComponentMk v₁.1).supp := by
        simpa [f, SimpleGraph.ConnectedComponent.mem_supp_iff] using heq.symm
      exact Subtype.ext ((huniq (G.connectedComponentMk v₁.1)).unique ⟨hv₁, v₁.2⟩ ⟨hv₂, v₂.2⟩)
    · obtain ⟨v, ⟨hvC, hvNB⟩, _⟩ := huniq C
      refine ⟨⟨v, hvNB⟩, ?_⟩
      simpa [f, SimpleGraph.ConnectedComponent.mem_supp_iff] using hvC
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf_bij)]

private lemma ncard_nonbasicArcs_inter_eq [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {B : Set (V ⊕ Arc D ⊕ Arc D)} (hB : IsTvSplitBasis D B) :
    (nonbasicPosArcs D B ∩ nonbasicNegArcs D B).ncard =
      Fintype.card V -
        Nat.card (nonbasicSubdigraph D B).toSimpleGraphInclusive.ConnectedComponent := by
  have h1 := hB.ncard_nonbasic_eq
  have h2 := hB.nonbasicPosArcs_union_nonbasicNegArcs hD
  have hunion_card :
      (nonbasicPosArcs D B ∪ nonbasicNegArcs D B).ncard = Fintype.card (Arc D) := by
    rw [h2, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hie := Set.ncard_union_add_ncard_inter (nonbasicPosArcs D B) (nonbasicNegArcs D B)
    (Set.toFinite _) (Set.toFinite _)
  have hV := ncard_nonbasicVertices_eq_card_connectedComponent hD hB
  omega

/-- The nonbasic subdigraph `nonbasicSubdigraph D B` of any split-TV basis `B` on a loopless
digraph is oriented (asymmetric). -/
theorem IsTvSplitBasis.isOriented_nonbasicSubdigraph [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {B : Set (V ⊕ Arc D ⊕ Arc D)}
    (hB : IsTvSplitBasis D B) :
    (nonbasicSubdigraph D B).IsOriented := by
  classical
  let G := (nonbasicSubdigraph D B).toSimpleGraphInclusive
  let E := nonbasicPosArcs D B ∩ nonbasicNegArcs D B
  let π : ↥E → ↥G.edgeFinset := fun e ↦
    ⟨s(e.1.1.1, e.1.1.2), SimpleGraph.mem_edgeFinset.mpr ⟨arc_ne hD e.1, .inl ⟨e.1.2, e.2⟩⟩⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases he.2 with ⟨hadj, hmem⟩ | ⟨hadj, hmem⟩
      · exact ⟨⟨⟨(u, v), hadj⟩, hmem⟩, rfl⟩
      · exact ⟨⟨⟨(v, u), hadj⟩, hmem⟩, Subtype.ext Sym2.eq_swap⟩
  have hle_edge : G.edgeFinset.card ≤ E.ncard := by
    have hcard := Nat.card_le_card_of_surjective π hsurj
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    exact hcard
  have hcomp_le : Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent :=
    SimpleGraph.card_verts_le_card_edgeFinset_add_card_connectedComponent G
  have hE_eq : E.ncard = Fintype.card V - Nat.card G.ConnectedComponent :=
    ncard_nonbasicArcs_inter_eq hD hB
  have hcard_eq : Fintype.card ↥E = Fintype.card ↥G.edgeFinset := by
    rw [← Nat.card_eq_fintype_card (α := ↥E), Nat.card_coe_set_eq, Fintype.card_coe]
    omega
  have hinj : Function.Injective π :=
    ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hsurj, hcard_eq⟩).1
  intro u v huv hvu
  rcases huv with ⟨hadj1, hmem1⟩
  rcases hvu with ⟨hadj2, hmem2⟩
  have heq : π ⟨⟨(u, v), hadj1⟩, hmem1⟩ = π ⟨⟨(v, u), hadj2⟩, hmem2⟩ := Subtype.ext Sym2.eq_swap
  have hmk := congrArg (fun x : ↥E ↦ x.1.1) (hinj heq)
  exact hD.ne_of_adj hadj1 (Prod.ext_iff.mp hmk).1

/-- The inclusive underlying simple graph of `nonbasicSubdigraph D B` for any split-TV basis `B` on
a loopless digraph is acyclic (a spanning forest). -/
theorem IsTvSplitBasis.isAcyclic_nonbasicSubdigraph [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) {B : Set (V ⊕ Arc D ⊕ Arc D)}
    (hB : IsTvSplitBasis D B) :
    (nonbasicSubdigraph D B).toSimpleGraphInclusive.IsAcyclic := by
  classical
  let G := (nonbasicSubdigraph D B).toSimpleGraphInclusive
  let E := nonbasicPosArcs D B ∩ nonbasicNegArcs D B
  let π : ↥E → ↥G.edgeFinset := fun e ↦
    ⟨s(e.1.1.1, e.1.1.2), SimpleGraph.mem_edgeFinset.mpr ⟨arc_ne hD e.1, .inl ⟨e.1.2, e.2⟩⟩⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases he.2 with ⟨hadj, hmem⟩ | ⟨hadj, hmem⟩
      · exact ⟨⟨⟨(u, v), hadj⟩, hmem⟩, rfl⟩
      · exact ⟨⟨⟨(v, u), hadj⟩, hmem⟩, Subtype.ext Sym2.eq_swap⟩
  have hle_edge : G.edgeFinset.card ≤ E.ncard := by
    have hcard := Nat.card_le_card_of_surjective π hsurj
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    exact hcard
  have hcomp_le : Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent :=
    SimpleGraph.card_verts_le_card_edgeFinset_add_card_connectedComponent G
  have hE_eq : E.ncard = Fintype.card V - Nat.card G.ConnectedComponent :=
    ncard_nonbasicArcs_inter_eq hD hB
  have hcomp_le_V : Nat.card G.ConnectedComponent ≤ Fintype.card V := by
    rw [← ncard_nonbasicVertices_eq_card_connectedComponent hD hB, ← Nat.card_coe_set_eq,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hcyc0 : G.cyclomaticNumber = 0 := by
    rw [SimpleGraph.cyclomaticNumber_def]
    omega
  exact SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcyc0

/-- Rooted spanning forest characterization of basic solutions: for any loopless finite digraph `D`
and any basic solution `(B, z)` of the split total variation system, the four properties hold
simultaneously:
1. `(nonbasicVertices D B).ncard + (nonbasicPosArcs D B).ncard + (nonbasicNegArcs D B).ncard =
   Fintype.card V + Fintype.card (Arc D)`,
2. `nonbasicPosArcs D B ∪ nonbasicNegArcs D B = Set.univ`,
3. `nonbasicSubdigraph D B` is an oriented spanning forest (`IsOriented` and `IsAcyclic`), and
4. each connected component of `(nonbasicSubdigraph D B).toSimpleGraphInclusive` contains a unique
   nonbasic vertex in `nonbasicVertices D B`. -/
theorem tv_linear_basic_characterization [Fintype V] {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} {B : Set (V ⊕ Arc D ⊕ Arc D)} {z : (V ⊕ Arc D ⊕ Arc D) → ℝ}
    (hz : IsTvSplitBasicSolution D Q B z) :
    ((nonbasicVertices D B).ncard + (nonbasicPosArcs D B).ncard + (nonbasicNegArcs D B).ncard =
        Fintype.card V + Fintype.card (Arc D)) ∧
      (nonbasicPosArcs D B ∪ nonbasicNegArcs D B = Set.univ) ∧
      ((nonbasicSubdigraph D B).IsOriented ∧
        (nonbasicSubdigraph D B).toSimpleGraphInclusive.IsAcyclic) ∧
      (∀ C : (nonbasicSubdigraph D B).toSimpleGraphInclusive.ConnectedComponent,
        ∃! v : V, v ∈ C.supp ∧ v ∈ nonbasicVertices D B) :=
  ⟨hz.1.ncard_nonbasic_eq,
   hz.1.nonbasicPosArcs_union_nonbasicNegArcs hD,
   ⟨hz.1.isOriented_nonbasicSubdigraph hD, hz.1.isAcyclic_nonbasicSubdigraph hD⟩,
   fun C ↦ hz.1.existsUnique_nonbasicVertex_in_component hD C⟩

end Proposition11

end

end Papers.arxiv_2508_05822
