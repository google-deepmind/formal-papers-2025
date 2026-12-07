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
public import Papers.arxiv_2508_05822.GraverStructure

import Papers.arxiv_2508_05822.ForestBasis

/-!
# Graver Basis of the Split Total Variation Constraint Matrix

Formalization of Section 2.4 of Dominic Yang, Sven Leyffer, and Miles Bakenhus, *"Augmentation
Algorithms for Integer Programs with Total Variation-like Regularization"* (`arXiv:2508.05822`):

1. **Split Graver basis families and disjointness**: degenerate arc-null moves
   `tvSplitEdgeNullMove`, `tvSplitGraverSet1`, partitioned connected-subgraph moves
   `tvSplitConnectedMove`, `tvSplitGraverSet2`, and `disjoint_tvSplitGraverSet1_tvSplitGraverSet2`.
2. **Conformal majorizers and characterization of $\mathfrak{G}_{A_{\mathrm{TV}}'}$ (Lemma 7 and
   Theorem 8)**: `tvSplitMajorizer_pos`, `exists_tvSplitMajorizer_pos`, `tvSplitMajorizer_neg`,
   `exists_tvSplitMajorizer_neg`, `graverBasis_tvSplitMatrix_eq`, and the exact $2^{|\delta(S)|}$
   partition fiber cardinality `ncard_tvSplitConnectedMove_fiber`.
3. **Polyhedral edges of $\mathcal{P}_{A_{\mathrm{TV}}'}$ (Remark 2)**:
   `exists_graver_zsmul_of_isPolyhedronEdge_tvSplitPolyhedron`.

## Main declarations

- `tvSplitEdgeNullMove`, `tvSplitEdgeNullMove_def`, `tvSplitEdgeNullMove_inl`,
  `tvSplitEdgeNullMove_inr_inl`, `tvSplitEdgeNullMove_inr_inr`
- `tvSplitGraverSet1`, `tvSplitGraverSet1_def`, `mem_tvSplitGraverSet1_iff`
- `tvSplitConnectedMove`, `tvSplitConnectedMove_def`, `tvSplitConnectedMove_inl`,
  `tvSplitConnectedMove_inr_inl`, `tvSplitConnectedMove_inr_inr`
- `tvSplitGraverSet2`, `tvSplitGraverSet2_def`, `mem_tvSplitGraverSet2_iff`
- `disjoint_tvSplitGraverSet1_tvSplitGraverSet2`
- `tvSplitMajorizer_pos`, `exists_tvSplitMajorizer_pos`, `tvSplitMajorizer_neg`,
  `exists_tvSplitMajorizer_neg`
- `graverBasis_tvSplitMatrix_eq`, `ncard_tvSplitConnectedMove_fiber`
- `exists_graver_zsmul_of_isPolyhedronEdge_tvSplitPolyhedron`

## Source correspondence

- Section 2.4:
  `tvSplitEdgeNullMove`, `tvSplitGraverSet1`, `tvSplitConnectedMove`, `tvSplitGraverSet2`,
  `disjoint_tvSplitGraverSet1_tvSplitGraverSet2`, `tvSplitMajorizer_pos`,
  `exists_tvSplitMajorizer_pos`, `tvSplitMajorizer_neg`, `exists_tvSplitMajorizer_neg`,
  `graverBasis_tvSplitMatrix_eq`, `ncard_tvSplitConnectedMove_fiber`.
- Section 2.4 Remark 2 (`CoAP_submission.tex:550`):
  `exists_graver_zsmul_of_isPolyhedronEdge_tvSplitPolyhedron`.

## Formalization notes

In Section 2.4.1 (`CoAP_submission.tex` line 642, preceding `\label{thm:alt-graver-basis}`), the
count of moves $z_{S, E^+, E^-}$ for a connected subset $S \subset \mathcal{V}$ is written as
$2^{|S|}$ in place of $2^{|\delta(S)|}$ (`ncard_tvSplitConnectedMove_fiber`; see
`grid2x2_corner_splitGraver_fiber_ne_two_pow_card` in `Papers.arxiv_2508_05822.LocalGraverOpt`
for a counterexample on the $2 \times 2$ grid graph).
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Split Graver basis $\mathfrak{G}_{A_{\mathrm{TV}}'} = \mathfrak{G}_1 \cup \mathfrak{G}_2$ -/

section SplitGraverTV

/-- Degenerate arc-null move `(0, χ_e, χ_e)` in `ker_ℤ(tvSplitMatrix D)`. -/
noncomputable def tvSplitEdgeNullMove {V : Type*} (D : Digraph V) (e : Arc D) :
    V ⊕ Arc D ⊕ Arc D → ℤ :=
  Sum.elim (0 : V → ℤ)
    (Sum.elim (charVec ({e} : Set (Arc D))) (charVec ({e} : Set (Arc D))))

lemma tvSplitEdgeNullMove_def {V : Type*} (D : Digraph V) (e : Arc D) :
    tvSplitEdgeNullMove D e =
      Sum.elim (0 : V → ℤ)
        (Sum.elim (charVec ({e} : Set (Arc D))) (charVec ({e} : Set (Arc D)))) := by rfl

@[simp, grind =] theorem tvSplitEdgeNullMove_inl {V : Type*} (D : Digraph V) (e : Arc D)
    (v : V) : tvSplitEdgeNullMove D e (.inl v) = 0 := by rfl

@[simp, grind =] theorem tvSplitEdgeNullMove_inr_inl {V : Type*} (D : Digraph V)
    (e e' : Arc D) :
    tvSplitEdgeNullMove D e (.inr (.inl e')) = charVec ({e} : Set (Arc D)) e' := by rfl

@[simp, grind =] theorem tvSplitEdgeNullMove_inr_inr {V : Type*} (D : Digraph V)
    (e e' : Arc D) :
    tvSplitEdgeNullMove D e (.inr (.inr e')) = charVec ({e} : Set (Arc D)) e' := by rfl

/-- Degenerate arc-null family $\mathfrak{G}_1 = \{\pm (0, e_{uv}, e_{uv}) : uv \in \mathcal{E}\}$.
-/
def tvSplitGraverSet1 {V : Type*} (D : Digraph V) : Set (V ⊕ Arc D ⊕ Arc D → ℤ) :=
  {z | ∃ e : Arc D, z = tvSplitEdgeNullMove D e ∨ z = -tvSplitEdgeNullMove D e}

lemma tvSplitGraverSet1_def {V : Type*} (D : Digraph V) :
    tvSplitGraverSet1 D =
      {z | ∃ e : Arc D, z = tvSplitEdgeNullMove D e ∨ z = -tvSplitEdgeNullMove D e} := by rfl

@[simp, grind =] theorem mem_tvSplitGraverSet1_iff {V : Type*} {D : Digraph V}
    {z : V ⊕ Arc D ⊕ Arc D → ℤ} :
    z ∈ tvSplitGraverSet1 D ↔
      ∃ e : Arc D, z = tvSplitEdgeNullMove D e ∨ z = -tvSplitEdgeNullMove D e := by rfl

/-- Partitioned connected subgraph move $z_{S, A, B}$ in `(V ⊕ Arc D ⊕ Arc D) → ℤ`. -/
noncomputable def tvSplitConnectedMove {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) : V ⊕ Arc D ⊕ Arc D → ℤ :=
  Sum.elim (charVec S)
    (Sum.elim (charVec (outCut D S ∩ A) - charVec (inCut D S ∩ A))
      (charVec (inCut D S ∩ B) - charVec (outCut D S ∩ B)))

lemma tvSplitConnectedMove_def {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) :
    tvSplitConnectedMove D S A B = Sum.elim (charVec S)
      (Sum.elim (charVec (outCut D S ∩ A) - charVec (inCut D S ∩ A))
        (charVec (inCut D S ∩ B) - charVec (outCut D S ∩ B))) := by rfl

@[simp, grind =] theorem tvSplitConnectedMove_inl {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) (v : V) :
    tvSplitConnectedMove D S A B (.inl v) = charVec S v := by rfl

@[simp, grind =] theorem tvSplitConnectedMove_inr_inl {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) (e : Arc D) :
    tvSplitConnectedMove D S A B (.inr (.inl e)) =
      charVec (outCut D S ∩ A) e - charVec (inCut D S ∩ A) e := by rfl

@[simp, grind =] theorem tvSplitConnectedMove_inr_inr {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) (e : Arc D) :
    tvSplitConnectedMove D S A B (.inr (.inr e)) =
      charVec (inCut D S ∩ B) e - charVec (outCut D S ∩ B) e := by rfl

/-- Partitioned connected-subgraph family $\mathfrak{G}_2 = \{\pm z_{S, A, B}\}$ indexed by weakly
connected subsets `S : Set V` and bipartitions `A ⊔ B = cutBoundary D S`. -/
def tvSplitGraverSet2 {V : Type*} (D : Digraph V) : Set (V ⊕ Arc D ⊕ Arc D → ℤ) :=
  {z | ∃ (S : Set V) (A B : Set (Arc D)),
    InducesWeaklyConnected D S ∧ A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
      (z = tvSplitConnectedMove D S A B ∨ z = -tvSplitConnectedMove D S A B)}

lemma tvSplitGraverSet2_def {V : Type*} (D : Digraph V) :
    tvSplitGraverSet2 D = {z | ∃ (S : Set V) (A B : Set (Arc D)),
      InducesWeaklyConnected D S ∧ A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
        (z = tvSplitConnectedMove D S A B ∨ z = -tvSplitConnectedMove D S A B)} := by rfl

@[simp, grind =] theorem mem_tvSplitGraverSet2_iff {V : Type*} {D : Digraph V}
    {z : V ⊕ Arc D ⊕ Arc D → ℤ} :
    z ∈ tvSplitGraverSet2 D ↔ ∃ (S : Set V) (A B : Set (Arc D)),
      InducesWeaklyConnected D S ∧ A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
        (z = tvSplitConnectedMove D S A B ∨ z = -tvSplitConnectedMove D S A B) := by rfl

/-- `tvSplitGraverSet1 D` and `tvSplitGraverSet2 D` are disjoint. -/
theorem disjoint_tvSplitGraverSet1_tvSplitGraverSet2 {V : Type*} (D : Digraph V) :
    Disjoint (tvSplitGraverSet1 D) (tvSplitGraverSet2 D) := by
  refine Set.disjoint_left.mpr fun z ⟨e, he⟩ ⟨S, _, _, hS, _, _, hSAB⟩ ↦ ?_
  obtain ⟨v₀, hv₀⟩ := hS.nonempty
  have hv1 : z (.inl v₀) = 0 := by rcases he with rfl | rfl <;> simp
  rcases hSAB with rfl | rfl <;> simp [charVec_of_mem hv₀] at hv1

private lemma tvSplitConnectedMove_arc_signed {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) (e : Arc D) :
    (e ∉ A → tvSplitConnectedMove D S A B (.inr (.inl e)) = 0) ∧
    (e ∈ outCut D S → e ∈ A → tvSplitConnectedMove D S A B (.inr (.inl e)) = 1) ∧
    (e ∈ inCut D S → e ∈ A → tvSplitConnectedMove D S A B (.inr (.inl e)) = -1) ∧
    (e ∉ B → tvSplitConnectedMove D S A B (.inr (.inr e)) = 0) ∧
    (e ∈ outCut D S → e ∈ B → tvSplitConnectedMove D S A B (.inr (.inr e)) = -1) ∧
    (e ∈ inCut D S → e ∈ B → tvSplitConnectedMove D S A B (.inr (.inr e)) = 1) := by
  classical
  have hdisj := disjoint_outCut_inCut D S
  exact ⟨fun hnA ↦ by simp [show e ∉ outCut D S ∩ A from fun x ↦ hnA x.2,
      show e ∉ inCut D S ∩ A from fun x ↦ hnA x.2],
    fun ho hA ↦ by simp [show e ∈ outCut D S ∩ A from ⟨ho, hA⟩,
      show e ∉ inCut D S ∩ A from fun x ↦ Set.disjoint_left.mp hdisj ho x.1],
    fun hi hA ↦ by simp [show e ∉ outCut D S ∩ A from fun x ↦ Set.disjoint_right.mp hdisj hi x.1,
      show e ∈ inCut D S ∩ A from ⟨hi, hA⟩],
    fun hnB ↦ by simp [show e ∉ inCut D S ∩ B from fun x ↦ hnB x.2,
      show e ∉ outCut D S ∩ B from fun x ↦ hnB x.2],
    fun ho hB ↦ by simp [show e ∉ inCut D S ∩ B from fun x ↦ Set.disjoint_left.mp hdisj ho x.1,
      show e ∈ outCut D S ∩ B from ⟨ho, hB⟩],
    fun hi hB ↦ by simp [show e ∈ inCut D S ∩ B from ⟨hi, hB⟩,
      show e ∉ outCut D S ∩ B from fun x ↦ Set.disjoint_right.mp hdisj hi x.1]⟩

private lemma tvSplitConnectedMove_arc_abs {V : Type*} (D : Digraph V) (S : Set V)
    (A B : Set (Arc D)) (e : Arc D) (hbd : e ∈ cutBoundary D S) :
    (e ∈ A → |tvSplitConnectedMove D S A B (.inr (.inl e))| = 1) ∧
    (e ∈ B → |tvSplitConnectedMove D S A B (.inr (.inr e))| = 1) := by
  have hs := tvSplitConnectedMove_arc_signed D S A B e
  exact (mem_cutBoundary_iff.mp hbd).elim
    (fun h1 ↦ ⟨fun hA ↦ by rw [hs.2.1 (mem_outCut_iff.mpr h1) hA]; rfl,
      fun hB ↦ by rw [hs.2.2.2.2.1 (mem_outCut_iff.mpr h1) hB]; rfl⟩)
    (fun h2 ↦ ⟨fun hA ↦ by rw [hs.2.2.1 (mem_inCut_iff.mpr h2) hA]; rfl,
      fun hB ↦ by rw [hs.2.2.2.2.2 (mem_inCut_iff.mpr h2) hB]; rfl⟩)

private lemma conformalLe_tvSplitEdgeNullMove {V : Type*} (D : Digraph V)
    {z : V ⊕ Arc D ⊕ Arc D → ℤ} (hpm : ∀ e : Arc D, z (.inr (.inl e)) = z (.inr (.inr e)))
    {e₀ : Arc D} (hpos : 0 < z (.inr (.inl e₀))) :
    ConformalLe (tvSplitEdgeNullMove D e₀) z :=
  conformalLe_iff.mpr fun k ↦ by
    rcases k with v | (e | e)
    · simp
    · by_cases hee : e = e₀
      · subst hee
        simp only [tvSplitEdgeNullMove_inr_inl, charVec_of_mem (Set.mem_singleton e),
          one_mul, abs_one, abs_of_pos hpos]
        exact ⟨by omega, by omega⟩
      · simp [charVec_of_notMem (Set.mem_singleton_iff.not.mpr hee)]
    · by_cases hee : e = e₀
      · subst hee; rw [← hpm e]
        simp only [tvSplitEdgeNullMove_inr_inr, charVec_of_mem (Set.mem_singleton e),
          one_mul, abs_one, abs_of_pos hpos]
        exact ⟨by omega, by omega⟩
      · simp [charVec_of_notMem (Set.mem_singleton_iff.not.mpr hee)]

section FiniteSplitGraver
variable {V : Type*} [Fintype V] {D : Digraph V} [DecidableRel D.Adj]

private lemma tvSplitConnectedMove_mem_ker (hD : D.IsLoopless) {S : Set V}
    {A B : Set (Arc D)} (hAB : A ∪ B = cutBoundary D S) (hdisj : Disjoint A B) :
    tvSplitConnectedMove D S A B ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin := by
  classical
  rw [mem_ker_tvSplitMatrix_iff hD]; intro e
  have hs := tvSplitConnectedMove_arc_signed D S A B e
  rw [tvSplitConnectedMove_inl, tvSplitConnectedMove_inl, charVec_sub_eq_outCut_sub_inCut D S e]
  by_cases hout : e ∈ outCut D S
  · have hnin := Set.disjoint_left.mp (disjoint_outCut_inCut D S) hout
    rcases (hAB.symm ▸ (mem_cutBoundary_iff.mpr (.inl (mem_outCut_iff.mp hout))) : e ∈ A ∪ B)
      with heA | heB
    · rw [hs.2.1 hout heA, hs.2.2.2.1 (Set.disjoint_left.mp hdisj heA),
        charVec_of_mem hout, charVec_of_notMem hnin]
    · rw [hs.1 (Set.disjoint_right.mp hdisj heB), hs.2.2.2.2.1 hout heB,
        charVec_of_mem hout, charVec_of_notMem hnin]; rfl
  · by_cases hin : e ∈ inCut D S
    · rcases (hAB.symm ▸ (mem_cutBoundary_iff.mpr (.inr (mem_inCut_iff.mp hin))) : e ∈ A ∪ B)
        with heA | heB
      · rw [hs.2.2.1 hin heA, hs.2.2.2.1 (Set.disjoint_left.mp hdisj heA),
          charVec_of_notMem hout, charVec_of_mem hin]; rfl
      · rw [hs.1 (Set.disjoint_right.mp hdisj heB), hs.2.2.2.2.2 hin heB,
          charVec_of_notMem hout, charVec_of_mem hin]
    · have hnbd : e ∉ cutBoundary D S := fun h ↦
        (mem_cutBoundary_iff.mp h).elim
          (fun x ↦ hout (mem_outCut_iff.mpr x)) (fun x ↦ hin (mem_inCut_iff.mpr x))
      rw [hs.1 fun h ↦ hnbd (hAB ▸ Or.inl h), hs.2.2.2.1 fun h ↦ hnbd (hAB ▸ Or.inr h),
        charVec_of_notMem hout, charVec_of_notMem hin]

/-- Positive connected-component conformal majorizer in `ker(tvSplitMatrix D)`: any weak component
`C` of `{v | z (.inl v) = k}` at the maximum positive value `k` yields a weakly connected `S` and a
cut bipartition `A ⊔ B = cutBoundary D S` with `tvSplitConnectedMove D S A B ⊑ z`. -/
theorem tvSplitMajorizer_pos (hD : D.IsLoopless) {z : V ⊕ Arc D ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin) {k : ℤ} (hk : 0 < k)
    (hmax : ∀ v : V, 0 < z (.inl v) → z (.inl v) ≤ k)
    (C : (D.induce {v : V | z (.inl v) = k}).WCC) :
    let S : Set V := Subtype.val '' C.carrier
    InducesWeaklyConnected D S ∧
      ∃ A B : Set (Arc D), A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
        tvSplitConnectedMove D S A B ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin ∧
        tvSplitConnectedMove D S A B ∘ Sum.inl = charVec S ∧
        ConformalLe (tvSplitConnectedMove D S A B) z := by
  classical
  intro S
  obtain ⟨hS_conn, hS_sub, hout_not, hin_not⟩ :=
    inducesWeaklyConnected_image_wcc_carrier D {v : V | z (.inl v) = k} C
  have hker := (mem_ker_tvSplitMatrix_iff hD).mp hz
  have hlt_k : ∀ v : V, v ∉ {w : V | z (.inl w) = k} → z (.inl v) < k := fun v hv ↦
    (le_or_gt (z (.inl v)) 0).elim (fun _ ↦ by omega) (fun hp ↦ lt_of_le_of_ne (hmax v hp) hv)
  let A : Set (Arc D) :=
    {e ∈ outCut D S | 1 ≤ z (.inr (.inl e))} ∪ {e ∈ inCut D S | z (.inr (.inl e)) ≤ -1}
  let B : Set (Arc D) := cutBoundary D S \ A
  have hA_sub : A ⊆ cutBoundary D S := by
    rintro e (⟨he, _⟩ | ⟨he, _⟩)
    exacts [mem_cutBoundary_iff.mpr (.inl (mem_outCut_iff.mp he)),
      mem_cutBoundary_iff.mpr (.inr (mem_inCut_iff.mp he))]
  have hAB : A ∪ B = cutBoundary D S := Set.union_sdiff_cancel hA_sub
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  refine ⟨hS_conn, A, B, hAB, hdisj, tvSplitConnectedMove_mem_ker hD hAB hdisj, rfl,
    conformalLe_iff.mpr ?_⟩
  rintro (v | (e | e))
  · simp only [tvSplitConnectedMove_inl]
    by_cases hv : v ∈ S
    · rw [charVec_of_mem hv, show z (.inl v) = k from hS_sub hv, one_mul, abs_one, abs_of_pos hk]
      exact ⟨hk.le, hk⟩
    · rw [charVec_of_notMem hv]; simp
  · have hs := tvSplitConnectedMove_arc_signed D S A B e
    by_cases heA : e ∈ A
    · rcases heA with ⟨hout, hge1⟩ | ⟨hin, hle1⟩
      · rw [hs.2.1 hout (Or.inl ⟨hout, hge1⟩), one_mul, abs_one, abs_of_nonneg (by omega)]
        exact ⟨by omega, hge1⟩
      · rw [hs.2.2.1 hin (Or.inr ⟨hin, hle1⟩), neg_one_mul, abs_neg, abs_one,
          abs_of_neg (by omega)]
        exact ⟨by omega, by omega⟩
    · rw [hs.1 heA]; simp
  · have hs := tvSplitConnectedMove_arc_signed D S A B e
    by_cases heB : e ∈ B
    · rcases heB with ⟨hbd, hnA⟩
      rcases mem_cutBoundary_iff.mp hbd with hout | hin
      · have hout' : e ∈ outCut D S := mem_outCut_iff.mpr hout
        rw [hs.2.2.2.2.1 hout' ⟨hbd, hnA⟩]
        have hneg1 : z (.inr (.inr e)) ≤ -1 := by
          have : z (.inl e.1.1) = k := hS_sub hout.1
          have := hker e; have : ¬ 1 ≤ z (.inr (.inl e)) := fun h ↦ hnA (Or.inl ⟨hout', h⟩)
          have := hlt_k e.1.2 (hout_not e hout'); omega
        exact ⟨by nlinarith, by rw [abs_neg, abs_one, abs_of_neg (by omega)]; omega⟩
      · have hin' : e ∈ inCut D S := mem_inCut_iff.mpr hin
        rw [hs.2.2.2.2.2 hin' ⟨hbd, hnA⟩]
        have hpos1 : 1 ≤ z (.inr (.inr e)) := by
          have : z (.inl e.1.2) = k := hS_sub hin.2
          have := hker e; have : ¬ z (.inr (.inl e)) ≤ -1 := fun h ↦ hnA (Or.inr ⟨hin', h⟩)
          have := hlt_k e.1.1 (hin_not e hin'); omega
        exact ⟨by omega, by rw [abs_one, abs_of_nonneg (by omega)]; exact hpos1⟩
    · rw [hs.2.2.2.1 heB]; simp

/-- Existential form of `tvSplitMajorizer_pos` from `∃ v, 0 < z (.inl v)`. -/
theorem exists_tvSplitMajorizer_pos (hD : D.IsLoopless) {z : V ⊕ Arc D ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin) (hpos : ∃ v : V, 0 < z (.inl v)) :
    ∃ (S : Set V) (A B : Set (Arc D)), InducesWeaklyConnected D S ∧
      A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
      tvSplitConnectedMove D S A B ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin ∧
      tvSplitConnectedMove D S A B ∘ Sum.inl = charVec S ∧
      ConformalLe (tvSplitConnectedMove D S A B) z := by
  classical
  obtain ⟨v₀, hv₀⟩ := hpos
  obtain ⟨vMax, hvMax_mem, hvMax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun v ↦ 0 < z (.inl v)) (fun v ↦ z (.inl v))
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  let C := (D.induce {v : V | z (.inl v) = z (.inl vMax)}).toWCC ⟨vMax, rfl⟩
  obtain ⟨hS, A, B, hAB, hdisj, hker, hproj, hconf⟩ := tvSplitMajorizer_pos hD hz
    (Finset.mem_filter.mp hvMax_mem).2
    (fun v hv ↦ hvMax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)) C
  exact ⟨Subtype.val '' C.carrier, A, B, hS, hAB, hdisj, hker, hproj, hconf⟩

/-- Negative connected-component conformal majorizer in `ker(tvSplitMatrix D)`: any weak component
`C` of `{v | z (.inl v) = k}` at the minimum negative value `k` yields a weakly connected `S` and a
cut bipartition `A ⊔ B = cutBoundary D S` with `-tvSplitConnectedMove D S A B ⊑ z`. -/
theorem tvSplitMajorizer_neg (hD : D.IsLoopless) {z : V ⊕ Arc D ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin) {k : ℤ} (hk : k < 0)
    (hmin : ∀ v : V, z (.inl v) < 0 → k ≤ z (.inl v))
    (C : (D.induce {v : V | z (.inl v) = k}).WCC) :
    let S : Set V := Subtype.val '' C.carrier
    InducesWeaklyConnected D S ∧
      ∃ A B : Set (Arc D), A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
        -tvSplitConnectedMove D S A B ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin ∧
        (-tvSplitConnectedMove D S A B) ∘ Sum.inl = -charVec S ∧
        ConformalLe (-tvSplitConnectedMove D S A B) z := by
  have hz' := (LinearMap.ker (tvSplitMatrix D).mulVecLin).neg_mem hz
  have hmax' : ∀ v : V, 0 < (-z) (.inl v) → (-z) (.inl v) ≤ -k := fun v hv ↦ by
    have := hmin v (by simp only [Pi.neg_apply] at hv; omega)
    simp only [Pi.neg_apply]; omega
  have hL : {v : V | (-z) (.inl v) = -k} = {v : V | z (.inl v) = k} := by
    ext v; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega
  have hpos := tvSplitMajorizer_pos hD hz' (k := -k) (by omega) hmax'
  rw [hL] at hpos
  obtain ⟨hS, A, B, hAB, hdisj, hker, _, hconf⟩ := hpos C
  exact ⟨hS, A, B, hAB, hdisj, (LinearMap.ker (tvSplitMatrix D).mulVecLin).neg_mem hker,
    by ext v; rfl, by simpa using hconf.neg⟩

/-- Existential form of `tvSplitMajorizer_neg` from `∃ v, z (.inl v) < 0`. -/
theorem exists_tvSplitMajorizer_neg (hD : D.IsLoopless) {z : V ⊕ Arc D ⊕ Arc D → ℤ}
    (hz : z ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin) (hneg : ∃ v : V, z (.inl v) < 0) :
    ∃ (S : Set V) (A B : Set (Arc D)), InducesWeaklyConnected D S ∧
      A ∪ B = cutBoundary D S ∧ Disjoint A B ∧
      -tvSplitConnectedMove D S A B ∈ LinearMap.ker (tvSplitMatrix D).mulVecLin ∧
      (-tvSplitConnectedMove D S A B) ∘ Sum.inl = -charVec S ∧
      ConformalLe (-tvSplitConnectedMove D S A B) z := by
  obtain ⟨v₀, hv₀⟩ := hneg
  obtain ⟨S, A, B, hS, hAB, hdisj, hker, _, hconf⟩ :=
    exists_tvSplitMajorizer_pos hD ((LinearMap.ker (tvSplitMatrix D).mulVecLin).neg_mem hz)
      ⟨v₀, by simp only [Pi.neg_apply]; omega⟩
  exact ⟨S, A, B, hS, hAB, hdisj, (LinearMap.ker (tvSplitMatrix D).mulVecLin).neg_mem hker,
    by ext v; rfl, by simpa using hconf.neg⟩

private lemma tvSplitEdgeNullMove_mem_graverBasis (hD : D.IsLoopless) (e : Arc D) :
    tvSplitEdgeNullMove D e ∈ (tvSplitMatrix D).graverBasis := by
  classical
  rw [Matrix.mem_graverBasis_iff]
  refine ⟨by rw [mem_ker_tvSplitMatrix_iff hD]; intro _; simp,
    fun h ↦ by have := congrFun h (.inr (.inl e)); simp at this, fun h hhK hh0 hconf ↦ ?_⟩
  have hh_ker := (mem_ker_tvSplitMatrix_iff hD).mp hhK
  have hv0 : ∀ v : V, h (.inl v) = 0 := fun v ↦
    abs_nonpos_iff.mp (by simpa using (conformalLe_iff.mp hconf (.inl v)).2)
  have hpm : ∀ e' : Arc D, h (.inr (.inl e')) = h (.inr (.inr e')) := fun e' ↦ by
    have := hh_ker e'; rw [hv0, hv0, sub_self] at this; omega
  have he_other : ∀ e' : Arc D, e' ≠ e → h (.inr (.inl e')) = 0 := fun e' hne ↦
    abs_nonpos_iff.mp (by
      have := (conformalLe_iff.mp hconf (.inr (.inl e'))).2
      rwa [tvSplitEdgeNullMove_inr_inl, charVec_of_notMem (Set.mem_singleton_iff.not.mpr hne),
        abs_zero] at this)
  have he_nz : h (.inr (.inl e)) ≠ 0 := fun h0 ↦ hh0 <| funext fun k ↦ by
    rcases k with v | (e' | e')
    exacts [hv0 v, if hee : e' = e then hee ▸ h0 else he_other e' hee,
      (hpm e').symm.trans (if hee : e' = e then hee ▸ h0 else he_other e' hee)]
  obtain ⟨hmul, habs⟩ := conformalLe_iff.mp hconf (.inr (.inl e))
  simp only [tvSplitEdgeNullMove_inr_inl, charVec_of_mem (Set.mem_singleton e), mul_one,
    abs_one, abs_le] at hmul habs
  have he_eq : ∀ e' : Arc D, h (.inr (.inl e')) = charVec ({e} : Set (Arc D)) e' := fun e' ↦ by
    by_cases hee : e' = e
    · subst hee; rw [charVec_of_mem (Set.mem_singleton _)]; omega
    · rw [he_other e' hee, charVec_of_notMem (Set.mem_singleton_iff.not.mpr hee)]
  ext k; rcases k with v | (e' | e')
  exacts [hv0 v, he_eq e', (hpm e').symm.trans (he_eq e')]

private lemma tvSplitConnectedMove_mem_graverBasis (hD : D.IsLoopless) {S : Set V}
    {A B : Set (Arc D)} (hS : InducesWeaklyConnected D S) (hAB : A ∪ B = cutBoundary D S)
    (hdisj : Disjoint A B) : tvSplitConnectedMove D S A B ∈ (tvSplitMatrix D).graverBasis := by
  classical
  let g := tvSplitConnectedMove D S A B
  rw [Matrix.mem_graverBasis_iff]; obtain ⟨v₀, hv₀⟩ := hS.nonempty
  refine ⟨tvSplitConnectedMove_mem_ker hD hAB hdisj, fun h ↦ by
      have := congrFun h (.inl v₀)
      simp only [tvSplitConnectedMove_inl, charVec_of_mem hv₀, Pi.zero_apply, one_ne_zero]
        at this, fun h hhK hh0 hconf ↦ ?_⟩
  have hh_ker := (mem_ker_tvSplitMatrix_iff hD).mp hhK
  have hh_pos : ∃ v : V, 0 < h (.inl v) := by
    by_contra hall; push Not at hall; apply hh0
    have hv0 : ∀ v : V, h (.inl v) = 0 := fun v ↦ by
      obtain ⟨hmul, habs⟩ := conformalLe_iff.mp hconf (.inl v)
      simp only [tvSplitConnectedMove_inl] at hmul habs; by_cases hv : v ∈ S
      · rw [charVec_of_mem hv, mul_one] at hmul; linarith [hall v]
      · rw [charVec_of_notMem hv, abs_zero] at habs; exact abs_nonpos_iff.mp habs
    have hpm : ∀ e : Arc D, h (.inr (.inl e)) = h (.inr (.inr e)) := fun e ↦ by
      have := hh_ker e; rw [hv0, hv0, sub_self] at this; omega
    have he0 : ∀ e : Arc D, h (.inr (.inl e)) = 0 := fun e ↦ by
      have hs := tvSplitConnectedMove_arc_signed D S A B e; by_cases heA : e ∈ A
      · have habs := (conformalLe_iff.mp hconf (.inr (.inr e))).2
        rw [hs.2.2.2.1 (Set.disjoint_left.mp hdisj heA), abs_zero, ← hpm e] at habs
        exact abs_nonpos_iff.mp habs
      · have habs := (conformalLe_iff.mp hconf (.inr (.inl e))).2
        rw [hs.1 heA, abs_zero] at habs; exact abs_nonpos_iff.mp habs
    ext k; rcases k with v | (e | e); exacts [hv0 v, he0 e, (hpm e).symm.trans (he0 e)]
  obtain ⟨T, A', B', hT, hA'B', _, -, -, hT_conf⟩ := exists_tvSplitMajorizer_pos hD hhK hh_pos
  let g' := tvSplitConnectedMove D T A' B'
  have hg'_conf : ConformalLe g' g := conformalLe_trans hT_conf hconf
  have hTS : T ⊆ S := conformalLe_charVec_iff.mp fun v ↦ conformalLe_iff.mp hg'_conf (.inl v)
  have hTeqS : T = S := by
    by_contra hne; obtain ⟨e, he1, he2, he_bd⟩ :=
      hS.exists_mem_cutBoundary_of_nonempty_ssubset hTS hT.nonempty hne
    have hnbdS : e ∉ cutBoundary D S := by
      rw [mem_cutBoundary_iff]; push Not; exact ⟨fun _ ↦ he2, fun h ↦ (h he1).elim⟩
    have hs := tvSplitConnectedMove_arc_signed D S A B e
    have ha := tvSplitConnectedMove_arc_abs D T A' B' e he_bd
    rcases (hA'B'.symm ▸ he_bd : e ∈ A' ∪ B') with heA' | heB'
    · have habs := (conformalLe_iff.mp hg'_conf (.inr (.inl e))).2; dsimp only [g, g'] at habs
      rw [hs.1 fun h ↦ hnbdS (hAB ▸ Or.inl h), ha.1 heA', abs_zero] at habs; omega
    · have habs := (conformalLe_iff.mp hg'_conf (.inr (.inr e))).2; dsimp only [g, g'] at habs
      rw [hs.2.2.2.1 fun h ↦ hnbdS (hAB ▸ Or.inr h), ha.2 heB', abs_zero] at habs; omega
  subst hTeqS
  have hA'_sub_A : A' ⊆ A := fun e heA' ↦ by
    by_contra heA; have habs := (conformalLe_iff.mp hg'_conf (.inr (.inl e))).2
    dsimp only [g, g'] at habs; rw [(tvSplitConnectedMove_arc_signed D T A B e).1 heA,
      (tvSplitConnectedMove_arc_abs D T A' B' e (hA'B' ▸ Or.inl heA')).1 heA', abs_zero] at habs
    omega
  have hB'_sub_B : B' ⊆ B := fun e heB' ↦ by
    by_contra heB; have habs := (conformalLe_iff.mp hg'_conf (.inr (.inr e))).2
    dsimp only [g, g'] at habs; rw [(tvSplitConnectedMove_arc_signed D T A B e).2.2.2.1 heB,
      (tvSplitConnectedMove_arc_abs D T A' B' e (hA'B' ▸ Or.inr heB')).2 heB', abs_zero] at habs
    omega
  have hAeq : A' = A := Set.Subset.antisymm hA'_sub_A fun e heA ↦
    (hA'B'.symm ▸ hAB ▸ Or.inl heA : e ∈ A' ∪ B').resolve_right
      fun h ↦ Set.disjoint_left.mp hdisj heA (hB'_sub_B h)
  have hBeq : B' = B := Set.Subset.antisymm hB'_sub_B fun e heB ↦
    (hA'B'.symm ▸ hAB ▸ Or.inr heB : e ∈ A' ∪ B').resolve_left
      fun h ↦ Set.disjoint_right.mp hdisj heB (hA'_sub_A h)
  rw [hAeq, hBeq] at hT_conf; exact conformalLe_antisymm hconf hT_conf

/-- Exact decomposition `(tvSplitMatrix D).graverBasis = tvSplitGraverSet1 D ∪ tvSplitGraverSet2 D`
on any loopless finite digraph (Theorem 8). -/
theorem graverBasis_tvSplitMatrix_eq (hD : D.IsLoopless) :
    (tvSplitMatrix D).graverBasis = tvSplitGraverSet1 D ∪ tvSplitGraverSet2 D := by
  ext z; refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨hzK, hz0, hzMin⟩ := Matrix.mem_graverBasis_iff.mp hz
    have hker := (mem_ker_tvSplitMatrix_iff hD).mp hzK
    by_cases hv_all0 : ∀ v : V, z (.inl v) = 0
    · left
      have hpm : ∀ e : Arc D, z (.inr (.inl e)) = z (.inr (.inr e)) := fun e ↦ by
        have := hker e; rw [hv_all0, hv_all0, sub_self] at this; omega
      obtain ⟨e₀, he₀⟩ : ∃ e : Arc D, z (.inr (.inl e)) ≠ 0 := by
        by_contra hall; push Not at hall; apply hz0
        ext k; rcases k with v | (e | e); exacts [hv_all0 v, hall e, (hpm e).symm.trans (hall e)]
      rcases lt_or_gt_of_ne he₀ with hneg | hpos
      · obtain ⟨hgK, hg0, -⟩ := Matrix.mem_graverBasis_iff.mp
          (Matrix.neg_mem_graverBasis_iff.mpr (tvSplitEdgeNullMove_mem_graverBasis hD e₀))
        have hconf := (conformalLe_tvSplitEdgeNullMove D (z := -z) (e₀ := e₀)
          (fun e ↦ by simp [hpm e]) (by simp only [Pi.neg_apply]; omega)).neg
        exact ⟨e₀, Or.inr (hzMin _ hgK hg0 (by simpa using hconf)).symm⟩
      · obtain ⟨hgK, hg0, -⟩ :=
          Matrix.mem_graverBasis_iff.mp (tvSplitEdgeNullMove_mem_graverBasis hD e₀)
        exact ⟨e₀, Or.inl (hzMin _ hgK hg0 (conformalLe_tvSplitEdgeNullMove D hpm hpos)).symm⟩
    · right; push Not at hv_all0; obtain ⟨v₀, hv₀⟩ := hv_all0
      rcases lt_or_gt_of_ne hv₀ with hneg | hpos
      · obtain ⟨S, A, B, hS, hAB, hdisj, hgK, -, hconf⟩ :=
          exists_tvSplitMajorizer_neg hD hzK ⟨v₀, hneg⟩
        obtain ⟨-, hg0, -⟩ := Matrix.mem_graverBasis_iff.mp (Matrix.neg_mem_graverBasis_iff.mpr
          (tvSplitConnectedMove_mem_graverBasis hD hS hAB hdisj))
        exact ⟨S, A, B, hS, hAB, hdisj, Or.inr (hzMin _ hgK hg0 hconf).symm⟩
      · obtain ⟨S, A, B, hS, hAB, hdisj, hgK, -, hconf⟩ :=
          exists_tvSplitMajorizer_pos hD hzK ⟨v₀, hpos⟩
        obtain ⟨-, hg0, -⟩ := Matrix.mem_graverBasis_iff.mp
          (tvSplitConnectedMove_mem_graverBasis hD hS hAB hdisj)
        exact ⟨S, A, B, hS, hAB, hdisj, Or.inl (hzMin _ hgK hg0 hconf).symm⟩
  · rintro (⟨e, rfl | rfl⟩ | ⟨S, A, B, hS, hAB, hdisj, rfl | rfl⟩)
    exacts [tvSplitEdgeNullMove_mem_graverBasis hD e,
      Matrix.neg_mem_graverBasis_iff.mpr (tvSplitEdgeNullMove_mem_graverBasis hD e),
      tvSplitConnectedMove_mem_graverBasis hD hS hAB hdisj,
      Matrix.neg_mem_graverBasis_iff.mpr (tvSplitConnectedMove_mem_graverBasis hD hS hAB hdisj)]

end FiniteSplitGraver

/-- Exact partition fiber cardinality `2 ^ (cutBoundary D S).ncard` over `S : Set V`. -/
theorem ncard_tvSplitConnectedMove_fiber {V : Type*} [Finite V] (D : Digraph V) (S : Set V) :
    {z : V ⊕ Arc D ⊕ Arc D → ℤ | ∃ A B : Set (Arc D),
      A ∪ B = cutBoundary D S ∧ Disjoint A B ∧ z = tvSplitConnectedMove D S A B}.ncard =
      2 ^ (cutBoundary D S).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let bd := (cutBoundary D S).toFinset
  let φ : Finset (Arc D) → (V ⊕ Arc D ⊕ Arc D → ℤ) :=
    fun t ↦ tvSplitConnectedMove D S (t : Set (Arc D)) (cutBoundary D S \ (t : Set (Arc D)))
  have hfib_eq : {z : V ⊕ Arc D ⊕ Arc D → ℤ | ∃ A B : Set (Arc D),
      A ∪ B = cutBoundary D S ∧ Disjoint A B ∧ z = tvSplitConnectedMove D S A B} =
      ↑(bd.powerset.image φ) := by
    ext z; simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_powerset]
    refine ⟨?_, fun ⟨t, ht, h⟩ ↦ ⟨t, cutBoundary D S \ t,
      Set.union_sdiff_cancel fun _ he ↦ Set.mem_toFinset.mp (ht (Finset.mem_coe.mp he)),
      disjoint_sdiff_self_right, h.symm⟩⟩
    rintro ⟨A, B, hAB, hdisj, rfl⟩
    have hBeq : B = cutBoundary D S \ A := Set.Subset.antisymm
      (fun e heB ↦ ⟨hAB ▸ Or.inr heB, Set.disjoint_right.mp hdisj heB⟩)
      (fun e ⟨he, hnA⟩ ↦ (hAB.symm ▸ he).resolve_left hnA)
    exact ⟨A.toFinset, fun e he ↦ Set.mem_toFinset.mpr (hAB ▸ Or.inl (Set.mem_toFinset.mp he)),
      by simp [φ, Set.coe_toFinset, hBeq]⟩
  have hmem_iff : ∀ t ∈ bd.powerset, ∀ e : Arc D, e ∈ t ↔ φ t (.inr (.inl e)) ≠ 0 :=
    fun t ht e ↦ ⟨fun he h0 ↦ by
        have h1 := (tvSplitConnectedMove_arc_abs D S t (cutBoundary D S \ t) e
          (Set.mem_toFinset.mp (Finset.mem_powerset.mp ht he))).1 he
        dsimp only [φ] at h0; rw [h0, abs_zero] at h1; omega,
      fun hne ↦ by
        by_contra hn
        exact hne ((tvSplitConnectedMove_arc_signed D S t (cutBoundary D S \ t) e).1 hn)⟩
  have hinj : Set.InjOn φ ↑bd.powerset := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    ext e; rw [hmem_iff t₁ ht₁ e, hmem_iff t₂ ht₂ e, heq]
  rw [hfib_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_powerset,
    ← Set.ncard_coe_finset, Set.coe_toFinset]

/-- Section 2.4 Remark 2 (`CoAP_submission.tex:550`): every polyhedral edge `z₁ - z₂` of
`tvSplitPolyhedron D Q` is a positive integer multiple of an element of
`(tvSplitMatrix D).graverBasis`. -/
theorem exists_graver_zsmul_of_isPolyhedronEdge_tvSplitPolyhedron {V : Type*} [Fintype V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless) {Q : ℕ}
    {z₁ z₂ : (V ⊕ Arc D ⊕ Arc D) → ℝ}
    (hedge : IsPolyhedronEdge (tvSplitPolyhedron D Q) z₁ z₂) :
    ∃ g ∈ (tvSplitMatrix D).graverBasis, ∃ q : ℕ, 0 < q ∧
      z₁ - z₂ = fun j ↦ ((q : ℤ) * g j : ℝ) := by
  classical
  obtain ⟨hz₁_ext, hz₂_ext, hz_ne, hseg_ext⟩ := isPolyhedronEdge_iff.mp hedge
  have hz₁_mem : z₁ ∈ tvSplitPolyhedron D Q := extremePoints_subset hz₁_ext
  have hz₂_mem : z₂ ∈ tvSplitPolyhedron D Q := extremePoints_subset hz₂_ext
  have hz₁_int := extremePoints_tvSplitPolyhedron_subset_intPoints D Q hz₁_ext
  have hz₂_int := extremePoints_tvSplitPolyhedron_subset_intPoints D Q hz₂_ext
  rw [intPoints_def] at hz₁_int hz₂_int
  obtain ⟨u, hu_z⟩ := hz₁_int
  obtain ⟨v, hv_z⟩ := hz₂_int
  have hu_eq : ∀ e : Arc D,
      (u (.inl e.1.1) : ℝ) - (u (.inl e.1.2) : ℝ) =
        (u (.inr (.inl e)) : ℝ) - (u (.inr (.inr e)) : ℝ) := by
    simpa [← hu_z] using (mem_tvSplitPolyhedron_iff.mp hz₁_mem).1
  have hu_box : ∀ v' : V, 0 ≤ (u (.inl v') : ℝ) ∧ (u (.inl v') : ℝ) ≤ (Q : ℝ) := by
    simpa [← hu_z] using (mem_tvSplitPolyhedron_iff.mp hz₁_mem).2.1
  have hu_nn : ∀ e : Arc D, 0 ≤ (u (.inr (.inl e)) : ℝ) ∧ 0 ≤ (u (.inr (.inr e)) : ℝ) := by
    simpa [← hu_z] using (mem_tvSplitPolyhedron_iff.mp hz₁_mem).2.2
  have hv_eq : ∀ e : Arc D,
      (v (.inl e.1.1) : ℝ) - (v (.inl e.1.2) : ℝ) =
        (v (.inr (.inl e)) : ℝ) - (v (.inr (.inr e)) : ℝ) := by
    simpa [← hv_z] using (mem_tvSplitPolyhedron_iff.mp hz₂_mem).1
  have hv_box : ∀ v' : V, 0 ≤ (v (.inl v') : ℝ) ∧ (v (.inl v') : ℝ) ≤ (Q : ℝ) := by
    simpa [← hv_z] using (mem_tvSplitPolyhedron_iff.mp hz₂_mem).2.1
  have hv_nn : ∀ e : Arc D, 0 ≤ (v (.inr (.inl e)) : ℝ) ∧ 0 ≤ (v (.inr (.inr e)) : ℝ) := by
    simpa [← hv_z] using (mem_tvSplitPolyhedron_iff.mp hz₂_mem).2.2
  let w : (V ⊕ Arc D ⊕ Arc D) → ℝ := fun j ↦ max (u j : ℝ) (v j : ℝ)
  let P : Set ((V ⊕ Arc D ⊕ Arc D) → ℝ) :=
    ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)).eqBoxPolyhedron 0 0 w
  have huP : (fun j ↦ (u j : ℝ)) ∈ P := Matrix.mem_eqBoxPolyhedron_iff.mpr
    ⟨funext fun e ↦ by rw [tvSplitMatrix_real_mulVec hD, Pi.zero_apply]; linarith [hu_eq e],
      fun j ↦ by rcases j with v' | (e | e); exacts [(hu_box v').1, (hu_nn e).1, (hu_nn e).2],
      fun j ↦ le_max_left _ _⟩
  have hvP : (fun j ↦ (v j : ℝ)) ∈ P := Matrix.mem_eqBoxPolyhedron_iff.mpr
    ⟨funext fun e ↦ by rw [tvSplitMatrix_real_mulVec hD, Pi.zero_apply]; linarith [hv_eq e],
      fun j ↦ by rcases j with v' | (e | e); exacts [(hv_box v').1, (hv_nn e).1, (hv_nn e).2],
      fun j ↦ le_max_right _ _⟩
  have hP_sub : P ⊆ tvSplitPolyhedron D Q := fun z hz ↦ by
    rcases Matrix.mem_eqBoxPolyhedron_iff.mp hz with ⟨hz_mul, hz_lo, hz_hi⟩
    refine mem_tvSplitPolyhedron_iff.mpr ⟨fun e ↦ ?_, fun v' ↦ ⟨hz_lo (.inl v'), ?_⟩,
      fun e ↦ ⟨hz_lo (.inr (.inl e)), hz_lo (.inr (.inr e))⟩⟩
    · have he := congrFun hz_mul e
      rw [tvSplitMatrix_real_mulVec hD, Pi.zero_apply] at he
      linarith
    · exact le_trans (hz_hi (.inl v')) (max_le (hu_box v').2 (hv_box v').2)
  have hseg_P : IsExtreme ℝ P (segment ℝ (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ))) := by
    have hseg_eq : segment ℝ (fun j ↦ (u j : ℝ)) (fun j ↦ (v j : ℝ)) = segment ℝ z₁ z₂ := by
      rw [← hu_z, ← hv_z]; rfl
    rw [hseg_eq]
    exact hseg_ext.mono hP_sub ((Matrix.convex_eqBoxPolyhedron _ 0 0 w).segment_subset
      (by rw [← hu_z]; exact huP) (by rw [← hv_z]; exact hvP))
  obtain ⟨g, hg, q, hq, huv_eq⟩ :=
    Matrix.exists_graverBasis_zsmul_of_isExtreme_segment_eqBoxPolyhedron
      huP hvP (fun h ↦ hz_ne (by rw [← hu_z, ← hv_z]; exact congrArg _ h)) hseg_P
  refine ⟨g, hg, q, hq, funext fun j ↦ ?_⟩
  have hj := congrFun huv_eq j
  have hz₁_j : z₁ j = (u j : ℝ) := by rw [← hu_z]; rfl
  have hz₂_j : z₂ j = (v j : ℝ) := by rw [← hv_z]; rfl
  simp only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, hz₁_j, hz₂_j] at hj ⊢
  exact_mod_cast hj

end SplitGraverTV

end

end Papers.arxiv_2508_05822
