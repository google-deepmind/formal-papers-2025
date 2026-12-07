module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2508_07004.Defs

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries, Strong-Component Factorization, and Cycle-Arc Deletion

This module formalizes the preliminary results of Section 2 and reusable spectral decomposition
tools for *On the Spectrum and Energy of Digraphs with Self-Loops* (`arXiv:2508.07004v2`) inside
`namespace Papers.«arxiv-2508.07004»`:

1. **Perron–Frobenius and integral roots**: `perron_frobenius_nonneg`, `perron_frobenius_pos`,
   `exists_int_eq_of_isRoot_monic`, and `exists_int_eq_of_isRoot_monic_real`.
2. **Strong-component factorization**: `charpoly_adjMatrix_eq_prod_scc`,
   `eigenvaluesC_eq_sum_scc`, `loopCount_eq_sum_scc`, and `card_eq_sum_scc`.
3. **Cycle-arc subdigraph and arc deletion**: `cycleArcSubdigraph`,
   `adj_cycleArcSubdigraph_iff_exists_cycle`, `charpoly_arc_deletion`, and
   `invariants_arc_deletion`.
4. **Trace-power, Schur Frobenius bound, and conjugate symmetry**:
   `trace_adjMatrix_pow_eq_sum_eigenvaluesC_pow`, `sum_norm_sq_eigenvaluesC_le`,
   `sum_norm_sq_eigenvaluesC_eq_iff_isStarNormal`, and `eigenvaluesC_map_conj`.

## Main declarations

- `Papers.«arxiv-2508.07004».perron_frobenius_nonneg`,
  `Papers.«arxiv-2508.07004».perron_frobenius_pos`,
  `Papers.«arxiv-2508.07004».exists_int_eq_of_isRoot_monic`
- `Papers.«arxiv-2508.07004».charpoly_adjMatrix_eq_prod_scc`,
  `Papers.«arxiv-2508.07004».eigenvaluesC_eq_sum_scc`,
  `Papers.«arxiv-2508.07004».loopCount_eq_sum_scc`
- `Papers.«arxiv-2508.07004».cycleArcSubdigraph`,
  `Papers.«arxiv-2508.07004».adj_cycleArcSubdigraph_iff_exists_cycle`,
  `Papers.«arxiv-2508.07004».charpoly_arc_deletion`,
  `Papers.«arxiv-2508.07004».invariants_arc_deletion`
- `Papers.«arxiv-2508.07004».trace_adjMatrix_pow_eq_sum_eigenvaluesC_pow`,
  `Papers.«arxiv-2508.07004».sum_norm_sq_eigenvaluesC_le`,
  `Papers.«arxiv-2508.07004».sum_norm_sq_eigenvaluesC_eq_iff_isStarNormal`,
  `Papers.«arxiv-2508.07004».eigenvaluesC_map_conj`

## Source correspondence

- `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`):
  - `\label{Perron}` (lines 356–367): `perron_frobenius_nonneg`, `perron_frobenius_pos`.
  - `\label{rationalrootsofmonic}` (lines 369–373): `exists_int_eq_of_isRoot_monic`,
    `exists_int_eq_of_isRoot_monic_real`.
  - `\label{charpoly_arc_deletion}` (lines 375–392) and strong-component polynomial product
    (lines 519–526): `cycleArcSubdigraph`, `adj_cycleArcSubdigraph_iff_exists_cycle`,
    `charpoly_arc_deletion`, `invariants_arc_deletion`, `charpoly_adjMatrix_eq_prod_scc`,
    `eigenvaluesC_eq_sum_scc`.

-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial Relation
open scoped Matrix

/-! ### 1. Perron–Frobenius and Integral Roots of Monic Polynomials -/

section Preliminaries

variable {V : Type*} [Fintype V]

/-- **Perron–Frobenius for nonnegative matrices**: for an entrywise nonnegative real matrix `A`
on a nonempty finite index type, `Matrix.perronRoot A` is nonnegative, dominates `‖μ‖` for every
complex eigenvalue `μ`, and admits a nonzero nonnegative real eigenvector. -/
theorem perron_frobenius_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ Matrix.perronRoot A ∧
    (∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → A.map Complex.ofReal *ᵥ z = μ • z →
      ‖μ‖ ≤ Matrix.perronRoot A) ∧
    (∃ v : V → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = Matrix.perronRoot A • v) := by
  obtain ⟨r, hr0, hρ, v, hv, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr0]
  refine ⟨hr_eq ▸ hr0, fun μ z hz hAz ↦ ?_, ⟨v, hv, hv0, hr_eq ▸ hAv⟩⟩
  classical
  have hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
  have hle : (‖μ‖₊ : ENNReal) ≤ _root_.spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hmem le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hle

/-- **Perron–Frobenius for positive matrices**: for an entrywise strictly positive real matrix `A`
on a nonempty finite index type, `Matrix.perronRoot A` is strictly positive, strictly dominates
`‖μ‖` for every other complex eigenvalue `μ ≠ Matrix.perronRoot A`, has algebraic multiplicity `1`,
and admits an entrywise strictly positive eigenvector. -/
theorem perron_frobenius_pos [Nonempty V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 < A i j) :
    0 < Matrix.perronRoot A ∧
    (∀ (μ : ℂ) (z : V → ℂ), z ≠ 0 → A.map Complex.ofReal *ᵥ z = μ • z →
      μ ≠ (Matrix.perronRoot A : ℂ) → ‖μ‖ < Matrix.perronRoot A) ∧
    A.charpoly.rootMultiplicity (Matrix.perronRoot A) = 1 ∧
    (∃ v : V → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = Matrix.perronRoot A • v) := by
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hA
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ (hA i j).le
  have hρ : _root_.spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hA_nn hv_pos hAv
  have hr_eq : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr_pos.le]
  have hirr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hA_nn]
    exact fun i j ↦ ⟨1, le_rfl, by simpa using hA i j⟩
  refine ⟨hr_eq ▸ hr_pos, fun μ z hz hAz hne ↦ ?_, ?_, ⟨v, hv_pos, hr_eq ▸ hAv⟩⟩
  · have hle : ‖μ‖ ≤ r := Matrix.norm_le_of_mulVec_le_smul hA_nn hv_pos hAv.le hz hAz
    rw [hr_eq]
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    rw [hr_eq]
    exact Matrix.eq_of_norm_eq_of_mulVec_eq_smul hA hv_pos hAv hz hAz heq
  · rw [hr_eq]
    exact hirr.rootMultiplicity_charpoly_eq_one hv_pos hAv

/-- **Integral root theorem**: every rational root of a monic integer polynomial is an integer. -/
theorem exists_int_eq_of_isRoot_monic {p : ℤ[X]} (hp : p.Monic) {q : ℚ}
    (hq : (p.map (algebraMap ℤ ℚ)).IsRoot q) : ∃ k : ℤ, q = k := by
  have hae : aeval q p = 0 := by simpa [aeval_def, eval₂_eq_eval_map] using hq
  obtain ⟨k, hk, -⟩ := exists_integer_of_is_root_of_monic hp hae
  exact ⟨k, hk⟩

/-- Real-cast variant of the integral root theorem for rational roots evaluated in `ℝ`. -/
theorem exists_int_eq_of_isRoot_monic_real {p : ℤ[X]} (hp : p.Monic) {q : ℚ}
    (hq : (p.map (algebraMap ℤ ℝ)).IsRoot (q : ℝ)) : ∃ k : ℤ, q = k := by
  apply exists_int_eq_of_isRoot_monic hp
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hq ⊢
  have hcast : Polynomial.eval₂ (algebraMap ℤ ℝ) (q : ℝ) p =
      ((Polynomial.eval₂ (algebraMap ℤ ℚ) q p : ℚ) : ℝ) := by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_def]
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  rw [hcast] at hq
  exact Rat.cast_injective (α := ℝ) (by simpa [Polynomial.eval₂_eq_eval_map] using hq)

end Preliminaries

/-! ### 2. Regular Spectral Radius, Strong Components, and Cycle-Arc Deletion -/

section ArcDeletion

variable {V : Type*}

/-- The spectral radius of an `r`-regular digraph on a nonempty finite vertex set equals `r`. -/
theorem spectralRadius_eq_of_isRegularOfDegree [Fintype V] [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) : spectralRadius D = r := by
  rw [spectralRadius_def]
  have hcol : D.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) =
      (r : ℝ) • Function.const V (1 : ℝ) := by
    rw [hreg.adjMatrix_mulVec_const (R := ℝ) 1]
    ext u; simp
  have hρ := Matrix.spectralRadius_eq_of_mulVec_eq_smul (adjMatrix_nonneg D) (fun _ ↦ one_pos) hcol
  rw [Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal (Nat.cast_nonneg r)]

/-- On a nonempty finite vertex set, `(spectralRadius D : ℂ)` belongs to `eigenvaluesC D`. -/
theorem spectralRadius_mem_eigenvaluesC [Fintype V] [Nonempty V] (D : Digraph V) :
    (spectralRadius D : ℂ) ∈ eigenvaluesC D := by
  classical
  obtain ⟨-, -, v, -, hv0, hAv⟩ := perron_frobenius_nonneg (adjMatrix_nonneg D)
  have hvC : (fun i : V ↦ (v i : ℂ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hmap : (D.adjMatrix ℝ).map Complex.ofReal = D.adjMatrix ℂ :=
    D.map_adjMatrix Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  have hAvC : D.adjMatrix ℂ *ᵥ (fun i : V ↦ (v i : ℂ)) =
      (spectralRadius D : ℂ) • (fun i : V ↦ (v i : ℂ)) := by
    rw [← hmap]; ext i
    have hi := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      spectralRadius_def] at hi ⊢
    exact_mod_cast hi
  exact (mem_eigenvaluesC_iff_mem_spectrum D _).mpr
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hvC, hAvC⟩)

/-- **Characteristic polynomial factorization across strong components**: `(D.adjMatrix R).charpoly`
equals the product of the characteristic polynomials of the induced strong component subdigraphs.
-/
theorem charpoly_adjMatrix_eq_prod_scc [Fintype V] [DecidableEq V] (D : Digraph V)
    [Fintype D.SCC] (R : Type*) [CommRing R] :
    (D.adjMatrix R).charpoly =
      ∏ C : D.SCC, ((D.induce (C.finset : Set V)).adjMatrix R).charpoly := by
  classical
  obtain ⟨e, -, -, he_le⟩ := D.exists_scc_equiv_fin_anti_fintype
  let b : V → OrderDual (Fin (Fintype.card D.SCC)) := fun v ↦ OrderDual.toDual (e (D.toSCC v))
  have hBT : (D.adjMatrix R).charmatrix.BlockTriangular b := by
    intro u v huv
    have hne : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ huv
    rw [Matrix.charmatrix_apply_ne _ _ _ hne]
    by_cases hadj : D.Adj u v
    · exfalso
      have hlt : e (D.toSCC u) < e (D.toSCC v) := huv
      exact hlt.not_ge (he_le (Digraph.toSCC_le_of_adj hadj))
    · simp [Digraph.adjMatrix_apply, hadj]
  rw [Matrix.charpoly, hBT.det_fintype]
  have hprod :
      (∏ k : OrderDual (Fin (Fintype.card D.SCC)),
        ((D.adjMatrix R).charmatrix.toSquareBlock b k).det) =
      ∏ C : D.SCC, ((D.adjMatrix R).charmatrix.toSquareBlock b (OrderDual.toDual (e C))).det := by
    let e' : D.SCC ≃ OrderDual (Fin (Fintype.card D.SCC)) := e.trans OrderDual.toDual
    exact (Fintype.prod_equiv e' _ _ fun _ ↦ rfl).symm
  rw [hprod]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  let φ : {v : V // b v = OrderDual.toDual (e C)} ≃ (C.finset : Set V) :=
    { toFun := fun v ↦ ⟨v.1, by
        simpa [Digraph.SCC.coe_finset, Digraph.SCC.mem_carrier] using
          e.injective (OrderDual.ofDual_inj.mp v.2)⟩
      invFun := fun v ↦ ⟨v.1, by
        have hv : D.toSCC v.1 = C := by simpa [Digraph.SCC.coe_finset] using v.2
        simp [b, hv]⟩
      left_inv := fun v ↦ Subtype.ext rfl
      right_inv := fun v ↦ Subtype.ext rfl }
  rw [← Matrix.det_reindex_self φ]
  change (((D.adjMatrix R).charmatrix.toSquareBlock b (OrderDual.toDual (e C))).reindex φ φ).det =
    ((D.induce (C.finset : Set V)).adjMatrix R).charpoly
  rw [Matrix.charpoly]
  congr 1
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.submatrix_apply,
    Matrix.of_apply]
  change (D.adjMatrix R).charmatrix u.1 v.1 =
    ((D.induce (C.finset : Set V)).adjMatrix R).charmatrix u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.charmatrix_apply_eq, Digraph.adjMatrix_apply, Digraph.induce_adj]
  · have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ huv,
      Digraph.adjMatrix_apply, Digraph.induce_adj]

/-- The complex eigenvalue multiset of `D` decomposes as the sum of the complex eigenvalue multisets
of its induced strong component subdigraphs. -/
theorem eigenvaluesC_eq_sum_scc [Fintype V] (D : Digraph V) [Fintype D.SCC] :
    eigenvaluesC D = ∑ C : D.SCC, eigenvaluesC (D.induce (C.finset : Set V)) := by
  classical
  rw [eigenvaluesC_def, charpoly_adjMatrix_eq_prod_scc D ℂ, Polynomial.roots_prod]
  · refine Finset.sum_congr rfl fun C _ ↦ (eigenvaluesC_def _).symm
  ·exact Finset.prod_ne_zero_iff.mpr fun C _ ↦ (Matrix.charpoly_monic _).ne_zero

/-- The self-loop count of `D` equals the sum of self-loop counts of its strong components. -/
theorem loopCount_eq_sum_scc [Fintype V] (D : Digraph V) [Fintype D.SCC] :
    D.loopCount = ∑ C : D.SCC, (D.induce (C.finset : Set V)).loopCount := by
  classical
  rw [loopCount_eq_trace_adjMatrix, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hpart : (∑ v : V, (D.adjMatrix ℕ) v v) =
      ∑ C : D.SCC, ∑ v ∈ C.finset, (D.adjMatrix ℕ) v v := by
    rw [← Finset.sum_biUnion ((Digraph.SCC.pairwise_disjoint_finset D).set_pairwise _),
      Digraph.SCC.biUnion_finset]
  rw [hpart]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [loopCount_eq_trace_adjMatrix, Matrix.trace]
  simp only [Matrix.diag_apply, Digraph.adjMatrix_apply, Digraph.induce_adj]
  exact (Finset.sum_attach C.finset fun v ↦ if D.Adj v v then 1 else 0).symm

/-- The subdigraph of `D` keeping precisely the arcs `(u, v)` whose endpoints belong to the same
strongly connected component of `D`. -/
def cycleArcSubdigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj u v ∧ D.toSCC u = D.toSCC v

theorem cycleArcSubdigraph_def (D : Digraph V) :
    cycleArcSubdigraph D = ⟨fun u v ↦ D.Adj u v ∧ D.toSCC u = D.toSCC v⟩ := by rfl

@[simp, grind =]
theorem cycleArcSubdigraph_adj (D : Digraph V) (u v : V) :
    (cycleArcSubdigraph D).Adj u v ↔ D.Adj u v ∧ D.toSCC u = D.toSCC v := by rfl

private lemma exists_isDirectedPathFromTo_of_reflTransGen (D : Digraph V) {v u : V}
    (hvu : ReflTransGen D.Adj v u) : ∃ P : List V, D.IsDirectedPathFromTo P v u := by
  classical
  refine ReflTransGen.head_induction_on hvu ⟨[u], D.isDirectedPath_singleton u, rfl, rfl⟩ ?_
  intro a b hab _ ih
  obtain ⟨P, hP⟩ := ih
  have hne := hP.isDirectedPath.ne_nil
  have hnd := hP.isDirectedPath.nodup
  have hch := hP.isDirectedPath.isChain
  have hhead := hP.head?_eq
  have hlast := hP.getLast?_eq
  by_cases ha : a ∈ P
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have hnd2 : (a :: l₂).Nodup := (List.nodup_append.mp hnd).2.1
    have hch2 : (a :: l₂).IsChain D.Adj := (List.isChain_append.mp hch).2.1
    have hlast2 : (a :: l₂).getLast? = some u := by
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    exact ⟨a :: l₂, ⟨⟨List.cons_ne_nil _ _, hnd2, hch2⟩, rfl, hlast2⟩⟩
  · have hch2 : (a :: P).IsChain D.Adj := by
      cases hP_eq : P with
      | nil => exact absurd hP_eq hne
      | cons x xs =>
        rw [hP_eq] at hhead hch
        have hx : x = b := by simpa using hhead
        subst hx
        exact List.isChain_cons_cons.mpr ⟨hab, hch⟩
    have hlast2 : (a :: P).getLast? = some u := by
      rw [List.getLast?_cons_of_ne_nil hne, hlast]
    exact ⟨a :: P, ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha, hnd⟩, hch2⟩, rfl, hlast2⟩⟩

private lemma reflTransGen_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {v u : V}
    (hP : D.IsDirectedPathFromTo P v u) : ReflTransGen D.Adj v u := by
  induction P generalizing v with
  | nil => exact absurd rfl hP.1.ne_nil
  | cons x xs ih =>
    have hx : x = v := by simpa using hP.2.1
    subst hx
    cases xs with
    | nil =>
      have hu : x = u := by simpa using hP.2.2
      exact hu ▸ .refl
    | cons y ys =>
      have hxy : D.Adj x y ∧ (y :: ys).IsChain D.Adj :=
        List.isChain_cons_cons.mp hP.1.isChain
      have hnd : (y :: ys).Nodup := hP.1.nodup.of_cons
      have hlast' : (y :: ys).getLast? = some u := by
        have hl := hP.2.2
        rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys)] at hl
      exact .head hxy.1 (ih ⟨⟨List.cons_ne_nil y ys, hnd, hxy.2⟩, rfl, hlast'⟩)

/-- An arc `(u, v)` belongs to `cycleArcSubdigraph D` iff it lies on a directed cycle of length at
least `1` (either a self-loop `u = v` or a simple directed cycle containing consecutive `u, v`). -/
theorem adj_cycleArcSubdigraph_iff_exists_cycle {D : Digraph V} {u v : V} :
    (cycleArcSubdigraph D).Adj u v ↔
      (u = v ∧ D.Adj u u) ∨
        (u ≠ v ∧ ∃ C : List V, D.IsDirectedCycle C ∧ C.head? = some v ∧ C.getLast? = some u) := by
  classical
  constructor
  · rintro ⟨huv, hscc⟩
    by_cases heq : u = v
    · subst heq; exact Or.inl ⟨rfl, huv⟩
    · refine Or.inr ⟨heq, ?_⟩
      have hreach : ReflTransGen D.Adj v u := (Digraph.toSCC_eq_iff.mp hscc).2
      obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen D hreach
      have hdp := hP.isDirectedPath
      refine ⟨P, ⟨hdp.ne_nil, hdp.nodup, hdp.isChain, ?_⟩, hP.head?_eq, hP.getLast?_eq⟩
      have hu_last : P.getLast hdp.ne_nil = u := by
        simpa [List.getLast?_eq_some_getLast hdp.ne_nil] using hP.getLast?_eq
      have hv_head : P.head hdp.ne_nil = v := by
        simpa [List.head?_eq_some_head hdp.ne_nil] using hP.head?_eq
      rw [hu_last, hv_head]
      exact huv
  · rintro (⟨rfl, huu⟩ | ⟨_, C, hC, hhead, hlast⟩)
    · exact ⟨huu, rfl⟩
    · have hu_last : C.getLast hC.ne_nil = u := by
        simpa [List.getLast?_eq_some_getLast hC.ne_nil] using hlast
      have hv_head : C.head hC.ne_nil = v := by
        simpa [List.head?_eq_some_head hC.ne_nil] using hhead
      have huv : D.Adj u v := by
        simpa [hu_last, hv_head] using hC.adj_getLast_head
      have hvu : ReflTransGen D.Adj v u :=
        reflTransGen_of_isDirectedPathFromTo ⟨hC.isDirectedPath, hhead, hlast⟩
      exact ⟨huv, Digraph.toSCC_eq_iff.mpr ⟨.single huv, hvu⟩⟩

/-- Deleting any subset of arcs of `D` that do not belong to any cycle preserves the characteristic
polynomial of the adjacency matrix over any commutative ring `R`. -/
theorem charpoly_arc_deletion [Fintype V] [DecidableEq V] {D D' : Digraph V}
    (hle : D' ≤ D) (hcyc : cycleArcSubdigraph D ≤ D') (R : Type*) [CommRing R] :
    (D'.adjMatrix R).charpoly = (D.adjMatrix R).charpoly := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  obtain ⟨e, -, -, he_le⟩ := D.exists_scc_equiv_fin_anti
  let b : V → OrderDual (Fin (Nat.card D.SCC)) := fun v ↦ OrderDual.toDual (e (D.toSCC v))
  have hBT (E : Digraph V) (hED : E ≤ D) : (E.adjMatrix R).charmatrix.BlockTriangular b := by
    intro u v huv
    have hne : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ huv
    rw [Matrix.charmatrix_apply_ne _ _ _ hne]
    by_cases hadj : E.Adj u v
    · exfalso
      have hlt : e (D.toSCC u) < e (D.toSCC v) := huv
      exact hlt.not_ge (he_le (Digraph.toSCC_le_of_adj (hED hadj)))
    · simp [Digraph.adjMatrix_apply, hadj]
  rw [Matrix.charpoly, Matrix.charpoly, (hBT D' hle).det_fintype, (hBT D le_rfl).det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1
  refine Matrix.ext fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  have hscc : D.toSCC u = D.toSCC v :=
    e.injective (OrderDual.ofDual_inj.mp (hu.trans hv.symm))
  have hadj_iff : D'.Adj u v ↔ D.Adj u v :=
    ⟨fun h ↦ hle h, fun h ↦ hcyc ⟨h, hscc⟩⟩
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.charmatrix_apply_eq, Digraph.adjMatrix_apply, hadj_iff]
  · simp only [Matrix.charmatrix_apply_ne _ _ _ huv, Digraph.adjMatrix_apply, hadj_iff]

/-- Deleting non-cycle arcs preserves the complex eigenvalue multiset, self-loop count, 2-cycle
count, spectral radius, and energy. -/
theorem invariants_arc_deletion [Fintype V] {D D' : Digraph V}
    (hle : D' ≤ D) (hcyc : cycleArcSubdigraph D ≤ D') :
    eigenvaluesC D' = eigenvaluesC D ∧
    D'.loopCount = D.loopCount ∧
    twoCycleCount D' = twoCycleCount D ∧
    spectralRadius D' = spectralRadius D ∧
    energy D' = energy D := by
  classical
  have hcpC : (D'.adjMatrix ℂ).charpoly = (D.adjMatrix ℂ).charpoly :=
    charpoly_arc_deletion hle hcyc ℂ
  have heig : eigenvaluesC D' = eigenvaluesC D := by
    rw [eigenvaluesC_def, eigenvaluesC_def, hcpC]
  have hloop : D'.loopCount = D.loopCount := by
    rw [loopCount_eq_card_selfLoopSet, loopCount_eq_card_selfLoopSet]
    congr 1; ext v
    simp only [mem_selfLoopSet_iff]
    exact ⟨fun h ↦ hle h, fun h ↦ hcyc ⟨h, rfl⟩⟩
  have hc2 : twoCycleCount D' = twoCycleCount D := by
    rw [twoCycleCount_def, twoCycleCount_def]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨hle h1, hle h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hscc : D.toSCC p.1 = D.toSCC p.2 := Digraph.toSCC_eq_iff.mpr ⟨.single h1, .single h2⟩
    exact ⟨hcyc ⟨h1, hscc⟩, hcyc ⟨h2, hscc.symm⟩⟩
  have hrho : spectralRadius D' = spectralRadius D := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [spectralRadius_def, spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def]
      simp [Subsingleton.elim (D'.adjMatrix ℝ) (D.adjMatrix ℝ)]
    · have hroot1 : (spectralRadius D : ℂ) ∈ eigenvaluesC D' := by
        rw [heig]; exact spectralRadius_mem_eigenvaluesC D
      have hroot2 : (spectralRadius D' : ℂ) ∈ eigenvaluesC D := by
        rw [← heig]; exact spectralRadius_mem_eigenvaluesC D'
      have hle1 : spectralRadius D ≤ spectralRadius D' := by
        have h := norm_le_spectralRadius_of_mem_eigenvaluesC hroot1
        simpa [Complex.norm_real, Real.norm_of_nonneg (spectralRadius_nonneg D)] using h
      have hle2 : spectralRadius D' ≤ spectralRadius D := by
        have h := norm_le_spectralRadius_of_mem_eigenvaluesC hroot2
        simpa [Complex.norm_real, Real.norm_of_nonneg (spectralRadius_nonneg D')] using h
      exact le_antisymm hle2 hle1
  have hE : energy D' = energy D := by rw [energy_def, energy_def, heig, hloop]
  exact ⟨heig, hloop, hc2, hrho, hE⟩

end ArcDeletion

/-! ### 3. Trace-Power, Schur Departure, and Conjugate Symmetry Bridges -/

section SpectralBridges

variable {V : Type*}

/-- For every `k : ℕ`, the trace of `(D.adjMatrix ℂ) ^ k` equals the sum of `z ^ k` over
`z ∈ eigenvaluesC D` counted with multiplicity. -/
theorem trace_adjMatrix_pow_eq_sum_eigenvaluesC_pow [Fintype V] [DecidableEq V] (D : Digraph V)
    (k : ℕ) :
    ((D.adjMatrix ℂ) ^ k).trace = ((eigenvaluesC D).map (· ^ k)).sum := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A' : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e (D.adjMatrix ℂ)
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A'
  have htr : ((D.adjMatrix ℂ) ^ k).trace = (A' ^ k).trace := by
    have hpow : A' ^ k = Matrix.reindex e e ((D.adjMatrix ℂ) ^ k) := by
      change (Matrix.reindexAlgEquiv ℂ ℂ e (D.adjMatrix ℂ)) ^ k =
        Matrix.reindexAlgEquiv ℂ ℂ e ((D.adjMatrix ℂ) ^ k)
      exact (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) (D.adjMatrix ℂ) k).symm
    rw [hpow, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (e.symm.sum_comp fun v ↦ ((D.adjMatrix ℂ) ^ k) v v).symm
  have hroots : eigenvaluesC D = A'.charpoly.roots := by
    rw [eigenvaluesC_def]
    congr 1
    exact (Matrix.charpoly_reindex e (D.adjMatrix ℂ)).symm
  rw [htr, Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT k,
    hroots, Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Multiset.map_map]
  rfl

private lemma sum_entry_norm_sq_adjMatrix [Fintype V] (D : Digraph V) :
    (∑ u : V, ∑ v : V, ‖(D.adjMatrix ℂ) u v‖ ^ 2) =
      (nonLoopArcCount D : ℝ) + (D.loopCount : ℝ) := by
  classical
  have hentry (u v : V) : ‖(D.adjMatrix ℂ) u v‖ ^ 2 = (D.adjMatrix ℝ) u v := by
    rw [Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
    split_ifs <;> simp
  simp_rw [hentry]
  have hsum := D.sum_adjMatrix ℝ
  rw [← nonLoopArcCount_add_loopCount_eq_arcCount, Nat.cast_add] at hsum
  exact hsum

/-- Schur's eigenvalue–Frobenius bound for a digraph with self-loops:
$\sum_{\lambda \in \mathrm{Spec}(D_S)} \|\lambda\|^2 \le m + \sigma$. -/
theorem sum_norm_sq_eigenvaluesC_le [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum ≤
      (nonLoopArcCount D : ℝ) + (D.loopCount : ℝ) := by
  classical
  have hnn := Matrix.normalityDepartureSq_nonneg (D.adjMatrix ℂ)
  rw [Matrix.normalityDepartureSq_def, ← eigenvaluesC_def, sum_entry_norm_sq_adjMatrix,
    sub_nonneg] at hnn
  exact hnn

/-- Equality $\sum_{\lambda \in \mathrm{Spec}(D_S)} \|\lambda\|^2 = m + \sigma$ holds if and only if
`D.adjMatrix ℂ` is normal (`IsStarNormal (D.adjMatrix ℂ)`). -/
theorem sum_norm_sq_eigenvaluesC_eq_iff_isStarNormal [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      (nonLoopArcCount D : ℝ) + (D.loopCount : ℝ) ↔
        IsStarNormal (D.adjMatrix ℂ) := by
  classical
  rw [← Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal, Matrix.normalityDepartureSq_def,
    ← eigenvaluesC_def, sum_entry_norm_sq_adjMatrix, sub_eq_zero, eq_comm]

/-- Complex conjugation permutes `eigenvaluesC D`, preserving algebraic multiplicities. -/
theorem eigenvaluesC_map_conj [Fintype V] (D : Digraph V) :
    (eigenvaluesC D).map (starRingEnd ℂ) = eigenvaluesC D := by
  classical
  let p : ℝ[X] := (D.adjMatrix ℝ).charpoly
  let q : ℂ[X] := (D.adjMatrix ℂ).charpoly
  have hpq : q = p.map (algebraMap ℝ ℂ) := by
    have hmap : (D.adjMatrix ℝ).map (algebraMap ℝ ℂ) = D.adjMatrix ℂ :=
      D.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _)
    change (D.adjMatrix ℂ).charpoly = ((D.adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ)
    rw [← hmap, Matrix.charpoly_map]
  have hq_conj : q.map (starRingEnd ℂ) = q := by
    rw [hpq, Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    rw [hcomp]
  have hmonic : q.Monic := Matrix.charpoly_monic _
  have hprod : q = (q.roots.map fun a : ℂ ↦ X - C a).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hmonic
  have hmap_prod : q.map (starRingEnd ℂ) =
      ((q.roots.map (starRingEnd ℂ)).map fun b : ℂ ↦ X - C b).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; ext a; simp
  rw [hq_conj] at hmap_prod
  rw [eigenvaluesC_def]
  change q.roots.map (starRingEnd ℂ) = q.roots
  conv_rhs => rw [hmap_prod]
  exact (Polynomial.roots_multiset_prod_X_sub_C _).symm

end SpectralBridges

end Papers.arxiv_2508_07004
