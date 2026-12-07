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
public import Papers.arxiv_2508_05822.Defs

import PaperLib.Combinatorics.Optimization.IncidenceMatrix

/-!
# Polyhedral Structure, Extreme Points, and Lifted Graver Augmentation

Formalization of Section 2.1 (Algorithm 2) and Section 2.2 (Remarks 1–2) of Dominic Yang, Sven
Leyffer, and Miles Bakenhus, *"Augmentation Algorithms for Integer Programs with Total
Variation-like Regularization"* (`arXiv:2508.05822`):

1. **Total unimodularity and full row rank**: total unimodularity of `coboundaryMatrix D`,
   `tvConstraintMatrix D`, and `tvSplitMatrix D` for loopless digraphs, together with linear
   independence of the rows of `tvConstraintMatrix D` and `tvSplitMatrix D`.
2. **Extreme-point integrality of linear relaxations (Remark 1)**: exact characterizations and
   integrality of extreme points of `tvRelaxationPolytope D Q` and `tvSplitPolyhedron D Q`, plus
   a non-extreme interior counterexample on `gridDigraph 1 2`.
3. **Polyhedral edges and Graver-best augmentation (Remark 2 & Algorithm 2)**: general Graver
   edge multiples for unimodular and totally unimodular standard-form polyhedra, general
   Graver-best augmentation optimality, and global optimality of `tvGraverAugment D`.
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Total unimodularity and full row rank of constraint matrices -/

section TotalUnimodularityAndRank
variable {V : Type*}

/-- For any loopless digraph `D`, `coboundaryMatrix D` is totally unimodular. -/
theorem isTotallyUnimodular_coboundaryMatrix {D : Digraph V} (hD : D.IsLoopless) :
    (coboundaryMatrix D).IsTotallyUnimodular := by
  classical
  have heq : coboundaryMatrix D = (-(D.incMatrix ℤ)ᵀ).submatrix Subtype.val id := by
    ext e w
    have hne : e.1.1 ≠ e.1.2 := arc_ne hD e
    have hadj : D.Adj e.1.1 e.1.2 ∧ e.1.1 ≠ e.1.2 := ⟨e.2, hne⟩
    simp only [coboundaryMatrix_apply, Matrix.submatrix_apply, Matrix.neg_apply,
      Matrix.transpose_apply, id_eq, Digraph.incMatrix_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)]
    by_cases hw1 : e.1.1 = w
    · subst hw1; simp [hne]
    · by_cases hw2 : e.1.2 = w
      · subst hw2; simp [hw1]
      · simp [hw1, hw2, Ne.symm hw1, Ne.symm hw2]
  rw [heq]
  exact (D.isTotallyUnimodular_incMatrix ℤ).transpose.neg.submatrix Subtype.val id

/-- For any loopless digraph `D`, `tvConstraintMatrix D` is totally unimodular. -/
theorem isTotallyUnimodular_tvConstraintMatrix {D : Digraph V} (hD : D.IsLoopless) :
    (tvConstraintMatrix D).IsTotallyUnimodular := by
  classical
  rw [← Matrix.transpose_isTotallyUnimodular_iff]
  have htr : (tvConstraintMatrix D)ᵀ =
      Matrix.fromRows (coboundaryMatrix D)ᵀ (-(1 : Matrix (Arc D) (Arc D) ℤ)) := by
    ext j e
    cases j with
    | inl v => simp [tvConstraintMatrix_inl]
    | inr e' =>
      simp only [Matrix.transpose_apply, tvConstraintMatrix_inr, Matrix.fromRows_apply_inr,
        Matrix.neg_apply, Matrix.one_apply, eq_comm]
      split_ifs <;> rfl
  rw [htr]
  exact (isTotallyUnimodular_coboundaryMatrix hD).transpose.fromRows_neg_one

/-- For any loopless digraph `D`, `tvSplitMatrix D` is totally unimodular. -/
theorem isTotallyUnimodular_tvSplitMatrix {D : Digraph V} (hD : D.IsLoopless) :
    (tvSplitMatrix D).IsTotallyUnimodular := by
  classical
  rw [← Matrix.transpose_isTotallyUnimodular_iff]
  let M : Matrix ((V ⊕ Arc D) ⊕ Arc D) (Arc D) ℤ :=
    Matrix.fromRows (Matrix.fromRows (coboundaryMatrix D)ᵀ (-(1 : Matrix (Arc D) (Arc D) ℤ)))
      (1 : Matrix (Arc D) (Arc D) ℤ)
  have hM : M.IsTotallyUnimodular :=
    (isTotallyUnimodular_coboundaryMatrix hD).transpose.fromRows_neg_one.fromRows_one
  have htr : (tvSplitMatrix D)ᵀ = M.submatrix (Equiv.sumAssoc V (Arc D) (Arc D)).symm id := by
    ext j e
    rcases j with v | (e' | e')
    · simp [M, tvSplitMatrix_inl]
    · simp only [Matrix.transpose_apply, tvSplitMatrix_inr_inl, M, Matrix.submatrix_apply,
        Equiv.sumAssoc_symm_apply_inr_inl, id_eq, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply, eq_comm]
      split_ifs <;> rfl
    · simp only [Matrix.transpose_apply, tvSplitMatrix_inr_inr, M, Matrix.submatrix_apply,
        Equiv.sumAssoc_symm_apply_inr_inr, id_eq, Matrix.fromRows_apply_inr, Matrix.one_apply,
        eq_comm]
  rw [htr]
  exact hM.submatrix _ _

/-- The rows of `tvConstraintMatrix D` over `ℝ` are linearly independent. -/
theorem linearIndependent_rows_tvConstraintMatrix (D : Digraph V) :
    LinearIndependent ℝ ((tvConstraintMatrix D).map (Int.cast : ℤ → ℝ)) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hsum e₀ he₀ ↦ ?_
  have heval := congrFun hsum (.inr e₀)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
    tvConstraintMatrix_inr, Pi.zero_apply] at heval
  have hsingle : (∑ e ∈ s, g e * ↑(if e = e₀ then (-1 : ℤ) else 0)) = -g e₀ := by
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by simp [hne]) (fun hnot ↦ (hnot he₀).elim)]
    simp
  linarith

/-- The rows of `tvSplitMatrix D` over `ℝ` are linearly independent. -/
theorem linearIndependent_rows_tvSplitMatrix (D : Digraph V) :
    LinearIndependent ℝ ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ)) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hsum e₀ he₀ ↦ ?_
  have heval := congrFun hsum (.inr (.inr e₀))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
    tvSplitMatrix_inr_inr, Pi.zero_apply] at heval
  have hsingle : (∑ e ∈ s, g e * ↑(if e = e₀ then (1 : ℤ) else 0)) = g e₀ := by
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by simp [hne]) (fun hnot ↦ (hnot he₀).elim)]
    simp
  linarith

end TotalUnimodularityAndRank

/-! ### Linear relaxation polyhedra, extreme points, and Remark 1 -/

section LinearRelaxationExtremePoints
variable {V : Type*}

private lemma coord_eq_of_convex_combo_zero_or_Q {x₁ x₂ : ℝ} {Q : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (h1 : 0 ≤ x₁ ∧ x₁ ≤ (Q : ℝ))
    (h2 : 0 ≤ x₂ ∧ x₂ ≤ (Q : ℝ)) (h : a * x₁ + b * x₂ = 0 ∨ a * x₁ + b * x₂ = (Q : ℝ)) :
    x₁ = a * x₁ + b * x₂ := by
  rcases h with h0 | hQ <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Exact characterization of the extreme points of `tvRelaxationPolytope D Q`: `z` is an extreme
point iff every `z (.inl v) ∈ {0, Q}` and every `z (.inr e) = z (.inl e.1.1) - z (.inl e.1.2)`. -/
theorem mem_extremePoints_tvRelaxationPolytope_iff (D : Digraph V) (Q : ℕ)
    {z : (V ⊕ Arc D) → ℝ} :
    z ∈ Set.extremePoints ℝ (tvRelaxationPolytope D Q) ↔
      (∀ v : V, z (.inl v) = 0 ∨ z (.inl v) = (Q : ℝ)) ∧
        ∀ e : Arc D, z (.inr e) = z (.inl e.1.1) - z (.inl e.1.2) := by
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hzmem, hext⟩
    rcases mem_tvRelaxationPolytope_iff.mp hzmem with ⟨heq, hbox⟩
    refine ⟨fun v₀ ↦ ?_, fun e ↦ (heq e).symm⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne0, hneQ⟩
    have hpos : 0 < z (.inl v₀) := lt_of_le_of_ne (hbox v₀).1 hne0.symm
    have hltQ : z (.inl v₀) < (Q : ℝ) := lt_of_le_of_ne (hbox v₀).2 hneQ
    classical
    let ε : ℝ := min (z (.inl v₀)) ((Q : ℝ) - z (.inl v₀)) / 2
    have hε_pos : 0 < ε := half_pos (lt_min hpos (sub_pos.mpr hltQ))
    have hε_le1 : ε ≤ z (.inl v₀) :=
      le_trans (half_le_self (le_min hpos.le (by linarith))) (min_le_left _ _)
    have hε_le2 : ε ≤ (Q : ℝ) - z (.inl v₀) :=
      le_trans (half_le_self (le_min hpos.le (by linarith))) (min_le_right _ _)
    let x₁ : V → ℝ := fun v ↦ z (.inl v) + if v = v₀ then ε else 0
    let x₂ : V → ℝ := fun v ↦ z (.inl v) - if v = v₀ then ε else 0
    let z₁ : V ⊕ Arc D → ℝ := Sum.elim x₁ fun e ↦ x₁ e.1.1 - x₁ e.1.2
    let z₂ : V ⊕ Arc D → ℝ := Sum.elim x₂ fun e ↦ x₂ e.1.1 - x₂ e.1.2
    have hz₁ : z₁ ∈ tvRelaxationPolytope D Q :=
      mem_tvRelaxationPolytope_iff.mpr ⟨fun _ ↦ rfl, fun v ↦ by
        dsimp [z₁, x₁]
        split_ifs with hv
        · subst hv; exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [(hbox v).1], by linarith [(hbox v).2]⟩⟩
    have hz₂ : z₂ ∈ tvRelaxationPolytope D Q :=
      mem_tvRelaxationPolytope_iff.mpr ⟨fun _ ↦ rfl, fun v ↦ by
        dsimp [z₂, x₂]
        split_ifs with hv
        · subst hv; exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [(hbox v).1], by linarith [(hbox v).2]⟩⟩
    have hseg : z ∈ openSegment ℝ z₁ z₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext k
        rcases k with v | e
        · dsimp [z₁, z₂, x₁, x₂]; ring
        · have he := heq e; dsimp [z₁, z₂, x₁, x₂]; linarith⟩
    have heq₁ : z₁ (.inl v₀) = z (.inl v₀) := congrFun (hext z₁ hz₁ z₂ hz₂ hseg) (.inl v₀)
    dsimp [z₁, x₁] at heq₁
    simp only [↓reduceIte] at heq₁
    linarith
  · rintro ⟨hv0Q, heq⟩
    have hzP : z ∈ tvRelaxationPolytope D Q :=
      mem_tvRelaxationPolytope_iff.mpr ⟨fun e ↦ (heq e).symm, fun v ↦
        (hv0Q v).elim (fun h0 ↦ ⟨h0.ge, h0 ▸ Nat.cast_nonneg Q⟩)
          (fun hQ ↦ ⟨hQ ▸ Nat.cast_nonneg Q, hQ.le⟩)⟩
    refine ⟨hzP, fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    rcases mem_tvRelaxationPolytope_iff.mp hz₁ with ⟨hz₁_eq, hz₁_box⟩
    rcases mem_tvRelaxationPolytope_iff.mp hz₂ with ⟨_, hz₂_box⟩
    have hvinl : ∀ v : V, z₁ (.inl v) = z (.inl v) := fun v ↦ by
      have hv := congrFun hcomb (.inl v)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
      exact hv ▸ coord_eq_of_convex_combo_zero_or_Q ha hb hab (hz₁_box v) (hz₂_box v) (hv ▸ hv0Q v)
    ext k
    rcases k with v | e
    · exact hvinl v
    · rw [← hz₁_eq e, hvinl e.1.1, hvinl e.1.2, heq e]

/-- Every extreme point (vertex) of `tvRelaxationPolytope D Q` is an integer point. -/
theorem extremePoints_tvRelaxationPolytope_subset_intPoints (D : Digraph V) (Q : ℕ) :
    Set.extremePoints ℝ (tvRelaxationPolytope D Q) ⊆ intPoints (V ⊕ Arc D) := by
  intro z hz
  obtain ⟨hv0Q, heq⟩ := (mem_extremePoints_tvRelaxationPolytope_iff D Q).mp hz
  rw [mem_intPoints_iff]
  have hvinl : ∀ v : V, ∃ k : ℤ, (k : ℝ) = z (.inl v) := fun v ↦
    (hv0Q v).elim (fun h0 ↦ ⟨0, by simp [h0]⟩) (fun hQ ↦ ⟨Q, by simp [hQ]⟩)
  rintro (v | e)
  · exact hvinl v
  · obtain ⟨k₁, hk₁⟩ := hvinl e.1.1
    obtain ⟨k₂, hk₂⟩ := hvinl e.1.2
    exact ⟨k₁ - k₂, by push_cast; rw [hk₁, hk₂, heq e]⟩

/-- Every extreme point (vertex) `z` of `tvRelaxationPolytope D Q` has `z (.inl v) ∈ {0, Q}`. -/
theorem mem_zero_or_Q_of_mem_extremePoints_tvRelaxationPolytope {D : Digraph V} {Q : ℕ}
    {z : (V ⊕ Arc D) → ℝ} (hz : z ∈ Set.extremePoints ℝ (tvRelaxationPolytope D Q)) (v : V) :
    z (.inl v) = 0 ∨ z (.inl v) = (Q : ℝ) :=
  ((mem_extremePoints_tvRelaxationPolytope_iff D Q).mp hz).1 v

/-- For `0 < M` and `0 < N`, `Set.univ` induces a weakly connected subdigraph of `gridDigraph M N`.
-/
theorem inducesWeaklyConnected_univ_gridDigraph {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    InducesWeaklyConnected (gridDigraph M N) Set.univ := by
  let G := ((gridDigraph M N).induce (Set.univ : Set (Fin M × Fin N))).toSimpleGraphInclusive
  let orig : (Set.univ : Set (Fin M × Fin N)) := ⟨(⟨0, hM⟩, ⟨0, hN⟩), trivial⟩
  have hrow : ∀ (i : Fin M) (k : ℕ) (hk : k < N),
      G.Reachable ⟨(i, ⟨0, hN⟩), trivial⟩ ⟨(i, ⟨k, hk⟩), trivial⟩ := by
    intro i k; induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk; have hk' : k < N := Nat.lt_of_succ_lt hk
      have hadj : G.Adj ⟨(i, ⟨k, hk'⟩), trivial⟩ ⟨(i, ⟨k + 1, hk⟩), trivial⟩ :=
        ⟨fun h ↦ by
            simpa using congrArg (fun x : (Set.univ : Set (Fin M × Fin N)) ↦ x.1.2.1) h,
          .inl (Digraph.induce_adj.mpr (.inl ⟨rfl, rfl⟩))⟩
      exact (ih hk').trans hadj.reachable
  have hcol : ∀ (k : ℕ) (hk : k < M), G.Reachable orig ⟨(⟨k, hk⟩, ⟨0, hN⟩), trivial⟩ := by
    intro k; induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk; have hk' : k < M := Nat.lt_of_succ_lt hk
      have hadj : G.Adj ⟨(⟨k, hk'⟩, ⟨0, hN⟩), trivial⟩ ⟨(⟨k + 1, hk⟩, ⟨0, hN⟩), trivial⟩ :=
        ⟨fun h ↦ by
            simpa using congrArg (fun x : (Set.univ : Set (Fin M × Fin N)) ↦ x.1.1.1) h,
          .inl (Digraph.induce_adj.mpr (.inr ⟨rfl, rfl⟩))⟩
      exact (ih hk').trans hadj.reachable
  have hreach : ∀ p : (Set.univ : Set (Fin M × Fin N)), G.Reachable orig p := fun ⟨⟨i, j⟩, _⟩ ↦
    (hcol i.1 i.2).trans (hrow i j.1 j.2)
  rw [inducesWeaklyConnected_iff]
  exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨orig⟩ }

/-- Non-extreme points of `tvRelaxationPolytope` on the loopless weakly connected digraph
`gridDigraph 1 2` need not take vertex coordinates in `{0, Q}`: exhibits a fractional interior
point for `Q = 1` and an integral interior point for `Q = 2`. -/
theorem exists_mem_tvRelaxationPolytope_not_zero_or_Q :
    (gridDigraph 1 2).IsLoopless ∧
      InducesWeaklyConnected (gridDigraph 1 2) Set.univ ∧
      (∃ z ∈ tvRelaxationPolytope (gridDigraph 1 2) 1,
        ∃ v : Fin 1 × Fin 2, z (.inl v) ≠ 0 ∧ z (.inl v) ≠ ((1 : ℕ) : ℝ)) ∧
      (∃ z ∈ tvRelaxationPolytope (gridDigraph 1 2) 2 ∩
          intPoints ((Fin 1 × Fin 2) ⊕ Arc (gridDigraph 1 2)),
        ∃ v : Fin 1 × Fin 2, z (.inl v) ≠ 0 ∧ z (.inl v) ≠ ((2 : ℕ) : ℝ)) := by
  refine ⟨isLoopless_gridDigraph 1 2,
    inducesWeaklyConnected_univ_gridDigraph Nat.one_pos Nat.two_pos, ?_, ?_⟩
  · refine ⟨Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0), ?_,
      (⟨0, Nat.one_pos⟩, ⟨0, Nat.two_pos⟩), by norm_num, by norm_num⟩
    exact mem_tvRelaxationPolytope_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · let zInt : (Fin 1 × Fin 2) ⊕ Arc (gridDigraph 1 2) → ℤ :=
      Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    refine ⟨fun k ↦ (zInt k : ℝ), ⟨?_, intCast_mem_intPoints zInt⟩,
      (⟨0, Nat.one_pos⟩, ⟨0, Nat.two_pos⟩), by simp [zInt], by simp [zInt]⟩
    exact mem_tvRelaxationPolytope_iff.mpr
      ⟨fun _ ↦ by simp [zInt], fun _ ↦ ⟨by simp [zInt], by simp [zInt]⟩⟩

/-- Unique minimal nonnegative splitting: under `0 ≤ aPos`, `0 ≤ aNeg`, and `d = aPos - aNeg`,
`|d| = aPos + aNeg` holds if and only if `aPos = max d 0` and `aNeg = max (-d) 0`. -/
theorem pos_neg_part_unique_of_abs_eq_add {d aPos aNeg : ℝ} (hPos : 0 ≤ aPos) (hNeg : 0 ≤ aNeg)
    (hsub : d = aPos - aNeg) :
    |d| = aPos + aNeg ↔ aPos = max d 0 ∧ aNeg = max (-d) 0 := by
  constructor
  · intro habs
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd] at habs
      rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd)]
      exact ⟨by linarith, by linarith⟩
    · push Not at hd
      rw [abs_of_neg hd] at habs
      rw [max_eq_right hd.le, max_eq_left (neg_nonneg.mpr hd.le)]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd, max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), add_zero]
    · push Not at hd
      rw [abs_of_neg hd, max_eq_right hd.le, max_eq_left (neg_nonneg.mpr hd.le), zero_add]

private lemma sub_eq_max_sub_max (d : ℝ) : d = max d 0 - max (-d) 0 := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), sub_zero]
  · rw [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd), zero_sub, neg_neg]

private lemma edge_zero_of_mem_extremePoints_tvSplitPolyhedron {D : Digraph V} {Q : ℕ}
    {z : (V ⊕ Arc D ⊕ Arc D) → ℝ} (hz : z ∈ Set.extremePoints ℝ (tvSplitPolyhedron D Q))
    (e₀ : Arc D) :
    z (.inr (.inl e₀)) = 0 ∨ z (.inr (.inr e₀)) = 0 := by
  rw [mem_extremePoints_iff_left] at hz
  rcases hz with ⟨hzmem, hext⟩
  rcases mem_tvSplitPolyhedron_iff.mp hzmem with ⟨heq, hbox, hnn⟩
  by_contra hboth
  push Not at hboth
  have hpos1 : 0 < z (.inr (.inl e₀)) := lt_of_le_of_ne (hnn e₀).1 hboth.1.symm
  have hpos2 : 0 < z (.inr (.inr e₀)) := lt_of_le_of_ne (hnn e₀).2 hboth.2.symm
  classical
  let δ : ℝ := min (z (.inr (.inl e₀))) (z (.inr (.inr e₀))) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hpos1 hpos2)
  have hδ1 : δ ≤ z (.inr (.inl e₀)) :=
    le_trans (half_le_self (le_min hpos1.le hpos2.le)) (min_le_left _ _)
  have hδ2 : δ ≤ z (.inr (.inr e₀)) :=
    le_trans (half_le_self (le_min hpos1.le hpos2.le)) (min_le_right _ _)
  let z₁ : V ⊕ Arc D ⊕ Arc D → ℝ := Sum.elim (z ∘ Sum.inl)
    (Sum.elim (fun e ↦ z (.inr (.inl e)) + if e = e₀ then δ else 0)
      (fun e ↦ z (.inr (.inr e)) + if e = e₀ then δ else 0))
  let z₂ : V ⊕ Arc D ⊕ Arc D → ℝ := Sum.elim (z ∘ Sum.inl)
    (Sum.elim (fun e ↦ z (.inr (.inl e)) - if e = e₀ then δ else 0)
      (fun e ↦ z (.inr (.inr e)) - if e = e₀ then δ else 0))
  have hz₁ : z₁ ∈ tvSplitPolyhedron D Q :=
    mem_tvSplitPolyhedron_iff.mpr ⟨fun e ↦ by dsimp [z₁]; linarith [heq e], hbox,
      fun e ↦ by
        dsimp [z₁]
        split_ifs with he
        · subst he; exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [(hnn e).1], by linarith [(hnn e).2]⟩⟩
  have hz₂ : z₂ ∈ tvSplitPolyhedron D Q :=
    mem_tvSplitPolyhedron_iff.mpr ⟨fun e ↦ by dsimp [z₂]; linarith [heq e], hbox,
      fun e ↦ by
        dsimp [z₂]
        split_ifs with he
        · subst he; exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [(hnn e).1], by linarith [(hnn e).2]⟩⟩
  have hseg : z ∈ openSegment ℝ z₁ z₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext k; rcases k with v | (e | e) <;> dsimp [z₁, z₂] <;> ring⟩
  have heq₁ : z₁ (.inr (.inl e₀)) = z (.inr (.inl e₀)) :=
    congrFun (hext z₁ hz₁ z₂ hz₂ hseg) (.inr (.inl e₀))
  dsimp [z₁] at heq₁
  simp only [↓reduceIte] at heq₁
  linarith

private lemma half_max_perturbation {d δ : ℝ} (h : (d = 0 ∧ δ = 0) ∨ |δ| ≤ |d|) :
    (1 / 2 : ℝ) * max (d + δ) 0 + (1 / 2 : ℝ) * max (d - δ) 0 = max d 0 := by
  rcases h with ⟨rfl, rfl⟩ | habs
  · simp
  · rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd, abs_le] at habs
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left hd]
      ring
    · rw [abs_of_nonpos hd, abs_le] at habs
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right hd]
      ring

private lemma vertex_zero_or_Q_of_mem_extremePoints_tvSplitPolyhedron [Finite V] {D : Digraph V}
    {Q : ℕ} {z : (V ⊕ Arc D ⊕ Arc D) → ℝ}
    (hz : z ∈ Set.extremePoints ℝ (tvSplitPolyhedron D Q))
    (hedge : ∀ e : Arc D,
      z (.inr (.inl e)) = max (z (.inl e.1.1) - z (.inl e.1.2)) 0 ∧
        z (.inr (.inr e)) = max (z (.inl e.1.2) - z (.inl e.1.1)) 0)
    (v₀ : V) :
    z (.inl v₀) = 0 ∨ z (.inl v₀) = (Q : ℝ) := by
  rw [mem_extremePoints_iff_left] at hz
  rcases hz with ⟨hzmem, hext⟩
  have hbox := (mem_tvSplitPolyhedron_iff.mp hzmem).2.1
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne0, hneQ⟩
  let c : ℝ := z (.inl v₀)
  have hc0 : 0 < c := lt_of_le_of_ne (hbox v₀).1 hne0.symm
  have hcQ : c < (Q : ℝ) := lt_of_le_of_ne (hbox v₀).2 hneQ
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let gaps : Finset ℝ := insert c (insert ((Q : ℝ) - c)
    ((Finset.univ.filter fun u : V ↦ z (.inl u) ≠ c).image fun u ↦ |z (.inl u) - c|))
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image gaps id ⟨c, Finset.mem_insert_self c _⟩
  have hm_pos : 0 < m := by
    rcases Finset.mem_insert.mp hm_mem with rfl | hm'
    · exact hc0
    · rcases Finset.mem_insert.mp hm' with rfl | hm''
      · linarith
      · rcases Finset.mem_image.mp hm'' with ⟨u, hu, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hu).2)
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_le_m : ε ≤ m := half_le_self hm_pos.le
  have hε_c : ε ≤ c := le_trans hε_le_m (hm_min c (Finset.mem_insert_self c _))
  have hε_Q : ε ≤ (Q : ℝ) - c := le_trans hε_le_m
    (hm_min ((Q : ℝ) - c) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hε_gap : ∀ u : V, z (.inl u) ≠ c → ε ≤ |z (.inl u) - c| := fun u hu ↦
    le_trans hε_le_m (hm_min |z (.inl u) - c| (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩))))
  let x₁ : V → ℝ := fun v ↦ z (.inl v) + if z (.inl v) = c then ε else 0
  let x₂ : V → ℝ := fun v ↦ z (.inl v) - if z (.inl v) = c then ε else 0
  let z₁ : V ⊕ Arc D ⊕ Arc D → ℝ := Sum.elim x₁
    (Sum.elim (fun e ↦ max (x₁ e.1.1 - x₁ e.1.2) 0) (fun e ↦ max (x₁ e.1.2 - x₁ e.1.1) 0))
  let z₂ : V ⊕ Arc D ⊕ Arc D → ℝ := Sum.elim x₂
    (Sum.elim (fun e ↦ max (x₂ e.1.1 - x₂ e.1.2) 0) (fun e ↦ max (x₂ e.1.2 - x₂ e.1.1) 0))
  have hz₁ : z₁ ∈ tvSplitPolyhedron D Q :=
    mem_tvSplitPolyhedron_iff.mpr
      ⟨fun e ↦ by simpa [z₁, neg_sub] using sub_eq_max_sub_max (x₁ e.1.1 - x₁ e.1.2),
        fun v ↦ by
          dsimp [z₁, x₁]
          split_ifs with hv
          · rw [hv]; exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith [(hbox v).1], by linarith [(hbox v).2]⟩,
        fun _ ↦ ⟨le_max_right _ 0, le_max_right _ 0⟩⟩
  have hz₂ : z₂ ∈ tvSplitPolyhedron D Q :=
    mem_tvSplitPolyhedron_iff.mpr
      ⟨fun e ↦ by simpa [z₂, neg_sub] using sub_eq_max_sub_max (x₂ e.1.1 - x₂ e.1.2),
        fun v ↦ by
          dsimp [z₂, x₂]
          split_ifs with hv
          · rw [hv]; exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith [(hbox v).1], by linarith [(hbox v).2]⟩,
        fun _ ↦ ⟨le_max_right _ 0, le_max_right _ 0⟩⟩
  have hpert : ∀ u w : V,
      let d := z (.inl u) - z (.inl w)
      let δ := (if z (.inl u) = c then ε else 0) - (if z (.inl w) = c then ε else 0)
      (d = 0 ∧ δ = 0) ∨ |δ| ≤ |d| := fun u w ↦ by
    by_cases hu : z (.inl u) = c <;> by_cases hw : z (.inl w) = c
    · left; simp [hu, hw]
    · right; simp only [hu, hw, ↓reduceIte, sub_zero, abs_of_pos hε_pos]
      rw [abs_sub_comm]; exact hε_gap w hw
    · right; simp only [hu, hw, ↓reduceIte, zero_sub, abs_neg, abs_of_pos hε_pos]
      exact hε_gap u hu
    · right; simp [hu, hw]
  have hseg : z ∈ openSegment ℝ z₁ z₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext k
      rcases k with v | (e | e)
      · dsimp [z₁, z₂, x₁, x₂]; ring
      · rw [(hedge e).1]
        have hd₁ : x₁ e.1.1 - x₁ e.1.2 = (z (.inl e.1.1) - z (.inl e.1.2)) +
            ((if z (.inl e.1.1) = c then ε else 0) -
              (if z (.inl e.1.2) = c then ε else 0)) := by
          dsimp [x₁]; ring
        have hd₂ : x₂ e.1.1 - x₂ e.1.2 = (z (.inl e.1.1) - z (.inl e.1.2)) -
            ((if z (.inl e.1.1) = c then ε else 0) -
              (if z (.inl e.1.2) = c then ε else 0)) := by
          dsimp [x₂]; ring
        dsimp [z₁, z₂]; rw [hd₁, hd₂]; exact half_max_perturbation (hpert e.1.1 e.1.2)
      · rw [(hedge e).2]
        have hd₁ : x₁ e.1.2 - x₁ e.1.1 = (z (.inl e.1.2) - z (.inl e.1.1)) +
            ((if z (.inl e.1.2) = c then ε else 0) -
              (if z (.inl e.1.1) = c then ε else 0)) := by
          dsimp [x₁]; ring
        have hd₂ : x₂ e.1.2 - x₂ e.1.1 = (z (.inl e.1.2) - z (.inl e.1.1)) -
            ((if z (.inl e.1.2) = c then ε else 0) -
              (if z (.inl e.1.1) = c then ε else 0)) := by
          dsimp [x₂]; ring
        dsimp [z₁, z₂]; rw [hd₁, hd₂]; exact half_max_perturbation (hpert e.1.2 e.1.1)⟩
  have heq₁ : z₁ (.inl v₀) = z (.inl v₀) := congrFun (hext z₁ hz₁ z₂ hz₂ hseg) (.inl v₀)
  dsimp [z₁, x₁, c] at heq₁
  simp only [↓reduceIte] at heq₁
  linarith

/-- Exact characterization of the extreme points of `tvSplitPolyhedron D Q` on a finite vertex type
`V`: `z` is an extreme point iff every `z (.inl v) ∈ {0, Q}` and the arc coordinates equal
`max (z (.inl e.1.1) - z (.inl e.1.2)) 0` and `max (z (.inl e.1.2) - z (.inl e.1.1)) 0`. -/
theorem mem_extremePoints_tvSplitPolyhedron_iff [Finite V] (D : Digraph V) (Q : ℕ)
    {z : (V ⊕ Arc D ⊕ Arc D) → ℝ} :
    z ∈ Set.extremePoints ℝ (tvSplitPolyhedron D Q) ↔
      (∀ v : V, z (.inl v) = 0 ∨ z (.inl v) = (Q : ℝ)) ∧
        ∀ e : Arc D,
          z (.inr (.inl e)) = max (z (.inl e.1.1) - z (.inl e.1.2)) 0 ∧
            z (.inr (.inr e)) = max (z (.inl e.1.2) - z (.inl e.1.1)) 0 := by
  constructor
  · intro hz
    have hedge : ∀ e : Arc D,
        z (.inr (.inl e)) = max (z (.inl e.1.1) - z (.inl e.1.2)) 0 ∧
          z (.inr (.inr e)) = max (z (.inl e.1.2) - z (.inl e.1.1)) 0 := fun e ↦ by
      have h0 := edge_zero_of_mem_extremePoints_tvSplitPolyhedron hz e
      rcases mem_tvSplitPolyhedron_iff.mp hz.1 with ⟨heq, _, hnn⟩
      have hd := heq e
      have h1 := (hnn e).1
      have h2 := (hnn e).2
      have hmp := pos_neg_part_unique_of_abs_eq_add h1 h2 hd
      rw [neg_sub] at hmp
      refine hmp.mp ?_
      rcases h0 with hp0 | hm0
      · rw [hp0] at hd ⊢; rw [abs_of_nonpos (by linarith)]; linarith
      · rw [hm0] at hd ⊢; rw [abs_of_nonneg (by linarith)]; linarith
    exact ⟨vertex_zero_or_Q_of_mem_extremePoints_tvSplitPolyhedron hz hedge, hedge⟩
  · rintro ⟨hv0Q, hedge⟩
    have hzP : z ∈ tvSplitPolyhedron D Q :=
      mem_tvSplitPolyhedron_iff.mpr
        ⟨fun e ↦ by
            rw [(hedge e).1, (hedge e).2]
            simpa [neg_sub] using sub_eq_max_sub_max (z (.inl e.1.1) - z (.inl e.1.2)),
          fun v ↦ (hv0Q v).elim (fun h0 ↦ ⟨h0.ge, h0 ▸ Nat.cast_nonneg Q⟩)
            (fun hQ ↦ ⟨hQ ▸ Nat.cast_nonneg Q, hQ.le⟩),
          fun e ↦ ⟨(hedge e).1 ▸ le_max_right _ 0, (hedge e).2 ▸ le_max_right _ 0⟩⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨hzP, fun z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    rcases mem_tvSplitPolyhedron_iff.mp hz₁ with ⟨hz₁_eq, hz₁_box, hz₁_nn⟩
    rcases mem_tvSplitPolyhedron_iff.mp hz₂ with ⟨_, hz₂_box, hz₂_nn⟩
    have hvinl : ∀ v : V, z₁ (.inl v) = z (.inl v) := fun v ↦ by
      have hv := congrFun hcomb (.inl v)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
      exact hv ▸
        coord_eq_of_convex_combo_zero_or_Q ha hb hab (hz₁_box v) (hz₂_box v) (hv ▸ hv0Q v)
    have he_eq : ∀ e : Arc D,
        z₁ (.inr (.inl e)) = z (.inr (.inl e)) ∧ z₁ (.inr (.inr e)) = z (.inr (.inr e)) :=
      fun e ↦ by
        have hd₁ := hz₁_eq e
        rw [hvinl e.1.1, hvinl e.1.2] at hd₁
        have hc_pos := congrFun hcomb (.inr (.inl e))
        have hc_neg := congrFun hcomb (.inr (.inr e))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc_pos hc_neg
        rcases le_total 0 (z (.inl e.1.1) - z (.inl e.1.2)) with hd | hd
        · have hneg0 : z (.inr (.inr e)) = 0 := by
            rw [(hedge e).2, max_eq_right (by linarith)]
          have hz1_neg0 : z₁ (.inr (.inr e)) = 0 := by
            nlinarith [(hz₁_nn e).2, (hz₂_nn e).2, hc_neg, hneg0]
          have hpos_eq : z (.inr (.inl e)) = z (.inl e.1.1) - z (.inl e.1.2) := by
            rw [(hedge e).1, max_eq_left hd]
          exact ⟨by linarith, hz1_neg0.trans hneg0.symm⟩
        · have hpos0 : z (.inr (.inl e)) = 0 := by rw [(hedge e).1, max_eq_right hd]
          have hz1_pos0 : z₁ (.inr (.inl e)) = 0 := by
            nlinarith [(hz₁_nn e).1, (hz₂_nn e).1, hc_pos, hpos0]
          have hneg_eq : z (.inr (.inr e)) = z (.inl e.1.2) - z (.inl e.1.1) := by
            rw [(hedge e).2, max_eq_left (by linarith)]
          exact ⟨hz1_pos0.trans hpos0.symm, by linarith⟩
    ext k
    rcases k with v | (e | e)
    · exact hvinl v
    · exact (he_eq e).1
    · exact (he_eq e).2

/-- Every extreme point of `tvSplitPolyhedron D Q` on a finite vertex type `V` is integral. -/
theorem extremePoints_tvSplitPolyhedron_subset_intPoints [Finite V] (D : Digraph V) (Q : ℕ) :
    Set.extremePoints ℝ (tvSplitPolyhedron D Q) ⊆ intPoints (V ⊕ Arc D ⊕ Arc D) := by
  intro z hz
  obtain ⟨hv0Q, hedge⟩ := (mem_extremePoints_tvSplitPolyhedron_iff D Q).mp hz
  rw [mem_intPoints_iff]
  have hvinl : ∀ v : V, ∃ k : ℤ, (k : ℝ) = z (.inl v) := fun v ↦
    (hv0Q v).elim (fun h0 ↦ ⟨0, by simp [h0]⟩) (fun hQ ↦ ⟨Q, by simp [hQ]⟩)
  rintro (v | (e | e))
  · exact hvinl v
  · obtain ⟨k₁, hk₁⟩ := hvinl e.1.1
    obtain ⟨k₂, hk₂⟩ := hvinl e.1.2
    exact ⟨max (k₁ - k₂) 0, by push_cast; rw [hk₁, hk₂, (hedge e).1]⟩
  · obtain ⟨k₁, hk₁⟩ := hvinl e.1.1
    obtain ⟨k₂, hk₂⟩ := hvinl e.1.2
    exact ⟨max (k₂ - k₁) 0, by push_cast; rw [hk₁, hk₂, (hedge e).2]⟩

end LinearRelaxationExtremePoints

/-! ### Polyhedral edges and exact Graver-best augmentation (Remark 2 & Algorithm 2) -/

section EdgesAndGraverAugmentation

/-- Definition 1 (`CoAP_submission.tex:370`): membership in the Graver basis `A.graverBasis`
is $\sqsubseteq$-minimality in `ker_ℤ(A) \ {0}`. -/
theorem mem_graverBasis_recall {m n : Type*} [Fintype n] {A : Matrix m n ℤ} {g : n → ℤ} :
    g ∈ A.graverBasis ↔
      g ∈ LinearMap.ker A.mulVecLin ∧ g ≠ 0 ∧
        ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 → ConformalLe h g → h = g :=
  Matrix.mem_graverBasis_iff

/-- Remark 2 (`rmk:edges-are-graver`): every edge of a unimodular standard-form polyhedron
`{x | A *ᵥ x = b ∧ 0 ≤ x}` is a positive integer multiple of an element of `A.graverBasis`. -/
theorem edges_are_graver_unimodular {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsUnimodular) {b : m → ℤ} {x y : n → ℝ}
    (hedge : IsPolyhedronEdge
      ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun i ↦ (b i : ℝ))) x y) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ x - y = (q : ℤ) • (fun j ↦ (g j : ℝ)) :=
  hA.exists_graverBasis_zsmul_of_isPolyhedronEdge_standardPolyhedron hedge

/-- Remark 2 (`rmk:edges-are-graver`, totally unimodular case): every edge of a totally unimodular
standard-form polyhedron `{x | A *ᵥ x = b ∧ 0 ≤ x}` is a positive integer multiple of an element of
`A.graverBasis`. -/
theorem edges_are_graver_totallyUnimodular {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) {b : m → ℤ} {x y : n → ℝ}
    (hedge : IsPolyhedronEdge
      ((A.map (Int.cast : ℤ → ℝ)).standardPolyhedron (fun i ↦ (b i : ℝ))) x y) :
    ∃ g ∈ A.graverBasis, ∃ q : ℕ, 0 < q ∧ x - y = (q : ℤ) • (fun j ↦ (g j : ℝ)) :=
  hA.exists_graverBasis_zsmul_of_isPolyhedronEdge_standardPolyhedron hedge

/-- Algorithm 2 (`alg:graver-augmentation`): exact global optimality of Graver-best augmentation
for separable convex objectives over `{x ∈ [l, u] | A *ᵥ x = b}`. -/
theorem graverBestAugment_isMinOn_general {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (l u : n → ℤ) (φ : n → ℝ → ℝ)
    (hφ : ∀ j, ConvexOn ℝ Set.univ (φ j)) {x : n → ℤ} (hx : x ∈ A.feasibleSet b l u) :
    let xStar := graverBestAugment (A.feasibleSet b l u) (A.feasibleSet_finite b l u)
      A.graverBasis (fun y ↦ ∑ j, φ j (y j)) x
    xStar ∈ A.feasibleSet b l u ∧
      ∀ y ∈ A.feasibleSet b l u, ∑ j, φ j (xStar j : ℝ) ≤ ∑ j, φ j (y j : ℝ) :=
  A.graverBestAugment_isMinOn_separable_convex b l u φ hφ hx

end EdgesAndGraverAugmentation

end

end Papers.arxiv_2508_05822
