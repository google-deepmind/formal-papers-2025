module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import Papers.arxiv_2508_15677.Prelims
public import Papers.arxiv_2508_15677.SegmentDecomposition
public import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import PaperLib.Combinatorics.Graph.ArithmeticalStructure
import PaperLib.RingTheory.Iwasawa.CompletedLaurent
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Graph Matrices, Iwasawa Voltage Matrices, and Unramified Divisor Quotients

Matrix-theoretic and divisor-theoretic infrastructure for branched `ℤ_p`-towers of finite graphs:
the canonical embedding `Multiplicative ℤ_[p] →* ℤ_[p]⟦X⟧`, discrete graph Laplacians and
principal-minor positivity, ramified Iwasawa voltage matrices and determinant identities,
block-diagonal factorization over segment decompositions, and the unramified divisor quotient
isomorphism with `Matrix.intCokernel (unramifiedLaplacian Γ R)`.

## Main declarations

* `padicGroupToPowerSeries`: canonical embedding `Multiplicative ℤ_[p] →* ℤ_[p]⟦X⟧` (`1 ↦ 1 + X`),
  compatible with `levelCoordinate` and `PowerSeries.constantCoeff`.
* `adjMatrix`, `valencyMatrix`, `laplacianMatrix`, `unramifiedLaplacian`,
  `posDef_unramifiedLaplacian`, `det_unramifiedLaplacian_pos`.
* `ramifiedVoltageAdj`, `ramifiedValencyMatrix`, `modifiedDegreeMatrix`, `iwasawaMatrix`,
  `modifiedIwasawaMatrix`, `iwasawaUnramifiedMatrix`, `constantCoeff_det_iwasawaMatrix`,
  `det_iwasawaMatrix_ne_zero`.
* `segmentTower`, `segmentIdTower`, `det_iwasawaMatrix_eq_prod_segments`,
  `det_modifiedIwasawaMatrix_eq_X_pow_mul_prod_segments`,
  `det_unramifiedLaplacian_eq_prod_segments`.
* `UnramifiedDivisor`, `unramifiedPrincipalGen`, `unramifiedPrincipalDivisors`,
  `UnramifiedDivisorQuotient`, `unramifiedDivisorQuotientEquivIntCokernel`,
  `natCard_unramifiedDivisorQuotient_eq_det_unramifiedLaplacian`.

## Source correspondence

Debanjana Kundu and Katharina Mueller, "Understanding ramification of branched `ℤ_p`-covers"
(`arXiv:2508.15677`): Definition 2.7 (`main.tex:593-654`), principal minor positivity
(`main.tex:2899-2905`), Definition 6.5 and Corollary 6.7 (`main.tex:3043-3068`), and
Proposition 6.11 matrix step (`main.tex:3240-3271`).

## Formalization notes

In `arXiv:2508.15677`, the displayed formula for the ramified degree/valency matrix `D`
(`main.tex:631`) writes "`when i = j or v_i is a ramified vertex`" for the entry `1`, whereas both
"`D is a diagonal matrix`" (`main.tex:627`) and its block form (`main.tex:3077-3084`) require
`i = j ∧ v_i ∈ R`; `ramifiedValencyMatrix` uses `i = j ∧ v_i ∈ R`.
-/

public section

open Matrix PowerSeries TauCeti

namespace Papers.arxiv_2508_15677

/-! ### 1. Canonical Group-to-PowerSeries Embedding -/

section PadicGroupToPowerSeries

/-- The prime `p` lies in the maximal ideal of the `p`-adic integers `ℤ_[p]`. -/
theorem padicInt_p_mem_maximalIdeal (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
  (IsLocalRing.mem_maximalIdeal _).mpr PadicInt.p_nonunit

/-- Canonical multiplicative embedding `Multiplicative ℤ_[p] →* ℤ_[p]⟦X⟧` (`1 ↦ 1 + X`). -/
noncomputable def padicGroupToPowerSeries (p : ℕ) [Fact p.Prime] :
    Multiplicative ℤ_[p] →* ℤ_[p]⟦X⟧ :=
  ((TauCeti.Iwasawa.completedCoordinateEquiv
    (padicInt_p_mem_maximalIdeal p)).symm.toRingHom.toMonoidHom).comp
    (TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]))

/-- Unfolded definition of `padicGroupToPowerSeries`. -/
theorem padicGroupToPowerSeries_def (p : ℕ) [Fact p.Prime] :
    padicGroupToPowerSeries p = ((TauCeti.Iwasawa.completedCoordinateEquiv
      (padicInt_p_mem_maximalIdeal p)).symm.toRingHom.toMonoidHom).comp
      (TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p])) := by
  unfold padicGroupToPowerSeries; rfl

/-- `padicGroupToPowerSeries` maps `1` to `1`. -/
@[simp] theorem padicGroupToPowerSeries_one (p : ℕ) [Fact p.Prime] :
    padicGroupToPowerSeries p 1 = 1 := map_one (padicGroupToPowerSeries p)

/-- `padicGroupToPowerSeries` preserves multiplication. -/
@[simp] theorem padicGroupToPowerSeries_mul (p : ℕ) [Fact p.Prime] (g h : Multiplicative ℤ_[p]) :
    padicGroupToPowerSeries p (g * h) =
      padicGroupToPowerSeries p g * padicGroupToPowerSeries p h :=
  map_mul (padicGroupToPowerSeries p) g h

/-- `padicGroupToPowerSeries` maps the topological generator `ofAdd 1` to `1 + X`. -/
@[simp, grind =] theorem padicGroupToPowerSeries_ofAdd_one (p : ℕ) [Fact p.Prime] :
    padicGroupToPowerSeries p (Multiplicative.ofAdd 1) = 1 + PowerSeries.X := by
  rw [padicGroupToPowerSeries_def]
  exact TauCeti.Iwasawa.completedCoordinateEquiv_symm_of_ofAdd_one (padicInt_p_mem_maximalIdeal p)

/-- `padicGroupToPowerSeries` maps `ofAdd k` to `(1 + X) ^ k`. -/
@[simp, grind =] theorem padicGroupToPowerSeries_ofAdd_natCast (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicGroupToPowerSeries p (Multiplicative.ofAdd (k : ℤ_[p])) = (1 + PowerSeries.X) ^ k := by
  rw [padicGroupToPowerSeries_def]
  exact TauCeti.Iwasawa.completedCoordinateEquiv_symm_of_ofAdd_natCast
    (padicInt_p_mem_maximalIdeal p) k

/-- `levelCoordinate` at level `n` on `padicGroupToPowerSeries p g` gives `single (π_n(g)) 1`. -/
theorem levelCoordinate_padicGroupToPowerSeries (p : ℕ) [Fact p.Prime] (n : ℕ)
    (g : Multiplicative ℤ_[p]) :
    TauCeti.Iwasawa.levelCoordinate (padicInt_p_mem_maximalIdeal p) n
        (padicGroupToPowerSeries p g) = MonoidAlgebra.single (padicQuotientProj p n g) 1 := by
  rw [padicGroupToPowerSeries_def, MonoidHom.comp_apply,
    ← TauCeti.Iwasawa.towerProj_completedCoordinate,
    ← TauCeti.Iwasawa.coe_completedCoordinateEquiv]
  change TauCeti.completedGroupAlgebra.towerProj ℤ_[p] (FiniteQuotientTower.padicTower p) n
      ((TauCeti.Iwasawa.completedCoordinateEquiv (padicInt_p_mem_maximalIdeal p))
        ((TauCeti.Iwasawa.completedCoordinateEquiv (padicInt_p_mem_maximalIdeal p)).symm
          (TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) g))) = _
  rw [AlgEquiv.apply_symm_apply, TauCeti.completedGroupAlgebra.towerProj_of]
  congr 1; apply Multiplicative.toAdd.injective; rw [FiniteQuotientTower.padicTower_q_apply]; rfl

/-- Every group element maps under `padicGroupToPowerSeries p` to constant coefficient `1`. -/
@[simp, grind =] theorem constantCoeff_padicGroupToPowerSeries (p : ℕ) [Fact p.Prime]
    (g : Multiplicative ℤ_[p]) : PowerSeries.constantCoeff (padicGroupToPowerSeries p g) = 1 := by
  have h0 := levelCoordinate_padicGroupToPowerSeries p 0 g
  rw [TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff] at h0
  have hsub : Subsingleton (Multiplicative (ZMod (p ^ 0))) := layerZero_subsingleton_group p
  rw [@Subsingleton.elim _ hsub (padicQuotientProj p 0 g) 1] at h0
  exact Finsupp.single_injective (1 : Multiplicative (ZMod (p ^ 0)))
    (by simpa only [MonoidAlgebra.coeff_single] using congrArg MonoidAlgebra.coeff h0)

end PadicGroupToPowerSeries

/-! ### 2. Graph Matrices and Principal Minor Positivity -/

section GraphMatrices

/-- Integer adjacency matrix of `Γ` (`2 * #loops(u)` on diagonal, `#edges(u,v)` off diagonal). -/
noncomputable def adjMatrix (Γ : SerreGraph) [Fintype Γ.E] : Matrix Γ.V Γ.V ℤ := fun u v ↦ by
  classical exact if u = v then 2 * ((undirectedLoopsAt Γ u).card : ℤ)
    else ((undirectedEdgesBetween Γ u v).card : ℤ)

/-- Unfolded definition of `adjMatrix`. -/
theorem adjMatrix_def (Γ : SerreGraph) [Fintype Γ.E] :
    adjMatrix Γ = fun u v ↦ by
      classical exact if u = v then 2 * ((undirectedLoopsAt Γ u).card : ℤ)
        else ((undirectedEdgesBetween Γ u v).card : ℤ) := by unfold adjMatrix; rfl

/-- Diagonal entries of `adjMatrix Γ` count undirected loops with multiplicity `2`. -/
@[simp, grind =] theorem adjMatrix_apply_self (Γ : SerreGraph) [Fintype Γ.E] (u : Γ.V) :
    adjMatrix Γ u u = 2 * ((undirectedLoopsAt Γ u).card : ℤ) := by classical simp [adjMatrix_def]

/-- Off-diagonal entries of `adjMatrix Γ` count undirected edges between `u` and `v`. -/
@[simp, grind =] theorem adjMatrix_apply_of_ne (Γ : SerreGraph) [Fintype Γ.E] {u v : Γ.V}
    (h : u ≠ v) : adjMatrix Γ u v = ((undirectedEdgesBetween Γ u v).card : ℤ) := by
  classical simp [adjMatrix_def, h]

/-- The adjacency matrix `adjMatrix Γ` is symmetric. -/
theorem adjMatrix_isSymm (Γ : SerreGraph) [Fintype Γ.E] : (adjMatrix Γ).IsSymm := by
  ext u v; by_cases huv : u = v <;> [ (subst huv; rfl);
    rw [transpose_apply, adjMatrix_apply_of_ne Γ (Ne.symm huv), adjMatrix_apply_of_ne Γ huv,
      undirectedEdgesBetween_symm] ]

/-- Integer diagonal valency matrix of a Serre graph `Γ`. -/
noncomputable def valencyMatrix (Γ : SerreGraph) [Fintype Γ.E] : Matrix Γ.V Γ.V ℤ := by
  classical exact Matrix.diagonal fun v ↦ (valency Γ v : ℤ)

/-- Unfolded definition of `valencyMatrix`. -/
theorem valencyMatrix_def (Γ : SerreGraph) [Fintype Γ.E] :
    valencyMatrix Γ = by classical exact Matrix.diagonal fun v ↦ (valency Γ v : ℤ) := by
  unfold valencyMatrix; rfl

/-- Entrywise formula for `valencyMatrix Γ`. -/
@[simp, grind =] theorem valencyMatrix_apply (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (u v : Γ.V) : valencyMatrix Γ u v = if u = v then (valency Γ u : ℤ) else 0 := by
  rw [valencyMatrix_def]; by_cases huv : u = v <;> [ (subst huv; simp); simp [huv] ]

/-- Diagonal entry of `valencyMatrix Γ`. -/
@[simp] theorem valencyMatrix_apply_self (Γ : SerreGraph) [Fintype Γ.E] (u : Γ.V) :
    valencyMatrix Γ u u = (valency Γ u : ℤ) := by rw [valencyMatrix_def]; simp

/-- Off-diagonal entries of `valencyMatrix Γ` vanish. -/
theorem valencyMatrix_apply_of_ne (Γ : SerreGraph) [Fintype Γ.E] {u v : Γ.V} (h : u ≠ v) :
    valencyMatrix Γ u v = 0 := by
  classical
  rw [valencyMatrix_def]; exact diagonal_apply_ne _ h

/-- Discrete Laplacian matrix `Val(Γ) - A(Γ)` of a Serre graph `Γ`. -/
noncomputable def laplacianMatrix (Γ : SerreGraph) [Fintype Γ.E] : Matrix Γ.V Γ.V ℤ :=
  valencyMatrix Γ - adjMatrix Γ

/-- Unfolded definition of `laplacianMatrix`. -/
theorem laplacianMatrix_def (Γ : SerreGraph) [Fintype Γ.E] :
    laplacianMatrix Γ = valencyMatrix Γ - adjMatrix Γ := by unfold laplacianMatrix; rfl

/-- Entries of `laplacianMatrix Γ` coincide with `rhoCoeff Γ u v`. -/
@[simp, grind =] theorem laplacianMatrix_apply_eq_rhoCoeff (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (u v : Γ.V) : laplacianMatrix Γ u v = rhoCoeff Γ u v := by
  rw [laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply]
  by_cases huv : u = v
  · subst huv; change (if u = u then (valency Γ u : ℤ) else 0) - adjMatrix Γ u u =
      if u = u then (valency Γ u : ℤ) - 2 * ((undirectedLoopsAt Γ u).card : ℤ)
      else -((undirectedEdgesBetween Γ u u).card : ℤ); simp
  · change (if u = v then (valency Γ u : ℤ) else 0) - adjMatrix Γ u v =
      if u = v then (valency Γ v : ℤ) - 2 * ((undirectedLoopsAt Γ v).card : ℤ)
      else -((undirectedEdgesBetween Γ u v).card : ℤ); simp [huv]

/-- The Laplacian matrix `laplacianMatrix Γ` is symmetric. -/
theorem laplacianMatrix_isSymm (Γ : SerreGraph) [Fintype Γ.E] : (laplacianMatrix Γ).IsSymm := by
  classical
  rw [laplacianMatrix_def, valencyMatrix_def]; exact (isSymm_diagonal _).sub (adjMatrix_isSymm Γ)

/-- Principal submatrix of `laplacianMatrix Γ` indexed by unramified vertices `{v // v ∉ R}`. -/
noncomputable def unramifiedLaplacian (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :
    Matrix {v : Γ.V // v ∉ R} {v : Γ.V // v ∉ R} ℤ :=
  (laplacianMatrix Γ).submatrix Subtype.val Subtype.val

/-- Unfolded definition of `unramifiedLaplacian`. -/
theorem unramifiedLaplacian_def (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :
    unramifiedLaplacian Γ R = (laplacianMatrix Γ).submatrix Subtype.val Subtype.val := by
  unfold unramifiedLaplacian; rfl

/-- Entrywise formula for `unramifiedLaplacian Γ R`. -/
@[simp, grind =] theorem unramifiedLaplacian_apply (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V)
    (u v : {v : Γ.V // v ∉ R}) : unramifiedLaplacian Γ R u v = laplacianMatrix Γ u.1 v.1 := by
  rw [unramifiedLaplacian_def, Matrix.submatrix_apply]

/-- The unramified Laplacian submatrix `unramifiedLaplacian Γ R` is symmetric. -/
theorem unramifiedLaplacian_isSymm (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :
    (unramifiedLaplacian Γ R).IsSymm := by
  rw [unramifiedLaplacian_def]; exact (laplacianMatrix_isSymm Γ).submatrix Subtype.val

private def serreToGraphVertexEquiv (Γ : SerreGraph) : Γ.V ≃ Γ.toGraph.vertexSet :=
  ⟨fun v ↦ ⟨v, Γ.vertexSet_toGraph ▸ trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `laplacianMatrix Γ` agrees with the unweighted multigraph Laplacian of `Γ.toGraph`. -/
theorem laplacianMatrix_eq_weightedLaplacian (Γ : SerreGraph) [Fintype Γ.E] :
    laplacianMatrix Γ = (Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))).submatrix
      (fun v : Γ.V ↦ (⟨v, Γ.vertexSet_toGraph ▸ trivial⟩ : Γ.toGraph.vertexSet))
      (fun v : Γ.V ↦ ⟨v, Γ.vertexSet_toGraph ▸ trivial⟩) := by
  classical
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let eV := serreToGraphVertexEquiv Γ
  ext u v; rw [laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply, Matrix.submatrix_apply]
  have hEfin : Γ.toGraph.edgeSet.Finite := Set.toFinite Γ.toGraph.edgeSet
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, adjMatrix_apply_self]
    change (valency Γ u : ℤ) - 2 * ((undirectedLoopsAt Γ u).card : ℤ) =
      (Γ.toGraph.weightedLaplacian fun _ ↦ (1 : ℤ)) (eV u) (eV u)
    rw [Graph.weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ hEfin]
    have hsum : ∑ q ∈ hEfin.toFinset, (if Γ.toGraph.IsNonloopAt q u then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun q : Γ.Edge ↦ Γ.toGraph.IsNonloopAt q u).card : ℤ) := by
      rw [Finset.sum_boole]; congr 1
      refine Finset.card_bij (fun q _ ↦ q)
        (fun _ hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h ↦ h) (fun q hq ↦ ⟨q, Finset.mem_filter.mpr
          ⟨hEfin.mem_toFinset.mpr (by simp), (Finset.mem_filter.mp hq).2⟩, rfl⟩)
    have hnl : (Finset.univ.filter fun q : Γ.Edge ↦ Γ.toGraph.IsNonloopAt q u).card =
        ((incidentDarts Γ u).filter fun e ↦ Γ.tgt e ≠ u).card := by
      symm; refine Finset.card_bij (fun e _ ↦ Γ.edge e) (fun e he ↦ ?_) ?_ ?_
      · simp only [Finset.mem_filter, mem_incidentDarts] at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨Γ.tgt e, he.2, by rw [Γ.toGraph_isLink, Γ.edgeEnds_edge, he.1]⟩⟩
      · intro e₁ he₁ e₂ he₂ h
        simp only [Finset.mem_filter, mem_incidentDarts] at he₁ he₂
        exact (Γ.edge_eq_iff e₁ e₂).mp h |>.elim id fun hrev ↦
          absurd (by rw [← Γ.src_rev, ← hrev, he₁.1]) he₂.2
      · intro q hq; obtain ⟨w, hwu, hlink⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨e, rfl⟩ := Γ.edge_surjective q; rw [Γ.toGraph_isLink, Γ.edgeEnds_edge] at hlink
        rcases Sym2.eq_iff.mp hlink with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr hs, ht ▸ hwu⟩, rfl⟩
        · exact ⟨Γ.rev e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr (by simpa using ht),
            by simpa using hs ▸ hwu⟩, Γ.edge_rev e⟩
    have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops Γ u
    change _ = ∑ q ∈ hEfin.toFinset, if Γ.toGraph.IsNonloopAt q u then (1 : ℤ) else 0
    rw [hsum, hnl, valency_def]; omega
  · simp only [huv, ↓reduceIte, adjMatrix_apply_of_ne Γ huv, zero_sub]
    change -((undirectedEdgesBetween Γ u v).card : ℤ) =
      (Γ.toGraph.weightedLaplacian fun _ ↦ (1 : ℤ)) (eV u) (eV v)
    rw [Graph.weightedLaplacian_apply_of_ne _ _ (fun h ↦ huv (eV.injective h)),
      finsum_mem_eq_finite_toFinset_sum _ hEfin, Finset.sum_boole, neg_inj, Nat.cast_inj]
    refine Finset.card_bij (fun q _ ↦ q) (fun q hq ↦ Finset.mem_filter.mpr
        ⟨hEfin.mem_toFinset.mpr (by simp),
          (Γ.toGraph_isLink q u v).mpr (mem_undirectedEdgesBetween.mp hq)⟩)
      (fun _ _ _ _ h ↦ h) (fun q hq ↦ ⟨q, mem_undirectedEdgesBetween.mpr
        ((Γ.toGraph_isLink q u v).mp (Finset.mem_filter.mp hq).2), rfl⟩)

/-- The discrete Laplacian matrix of a finite Serre graph is positive semidefinite. -/
theorem posSemidef_laplacianMatrix (Γ : SerreGraph) [Finite Γ.V] [Fintype Γ.E] :
    (laplacianMatrix Γ).PosSemidef := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype Γ.toGraph.vertexSet := Fintype.ofEquiv Γ.V (serreToGraphVertexEquiv Γ)
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
  rw [laplacianMatrix_eq_weightedLaplacian Γ,
    ← Γ.toGraph.graphLaplacian_adjMatrixInt_eq_weightedLaplacian]
  exact (Matrix.posSemidef_submatrix_equiv (serreToGraphVertexEquiv Γ)).mpr
    (Matrix.posSemidef_graphLaplacian Γ.toGraph.isSymm_adjMatrixInt Γ.toGraph.adjMatrixInt_nonneg)

/-- Every unramified principal submatrix of `laplacianMatrix Γ` is positive semidefinite. -/
theorem posSemidef_unramifiedLaplacian (Γ : SerreGraph) [Finite Γ.V] [Fintype Γ.E]
    (R : Set Γ.V) : (unramifiedLaplacian Γ R).PosSemidef := by
  rw [unramifiedLaplacian_def]; exact (posSemidef_laplacianMatrix Γ).submatrix Subtype.val

/-- Every unramified principal minor of `laplacianMatrix Γ` is nonnegative. -/
theorem det_unramifiedLaplacian_nonneg (Γ : SerreGraph) [Fintype Γ.V] [DecidableEq Γ.V]
    [Fintype Γ.E] (R : Set Γ.V) [DecidablePred (· ∈ R)] :
    0 ≤ (unramifiedLaplacian Γ R).det := (posSemidef_unramifiedLaplacian Γ R).det_nonneg_of_int

/-- When `Γ` is connected and `R` is nonempty, `unramifiedLaplacian Γ R` is positive definite. -/
theorem posDef_unramifiedLaplacian (Γ : SerreGraph) [Finite Γ.V] [Fintype Γ.E]
    (R : Set Γ.V) (hconn : Γ.Connected) (hR : R.Nonempty) :
    (unramifiedLaplacian Γ R).PosDef := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let eV := serreToGraphVertexEquiv Γ
  let _ : Fintype Γ.toGraph.vertexSet := Fintype.ofEquiv Γ.V eV
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
  obtain ⟨v₀, hv₀⟩ := hR
  have hSconn : Γ.toGraph.adjMatrixInt.adjSupportGraph.Connected :=
    Γ.toGraph.connected_supportGraph_adjMatrixInt_iff.mpr (Γ.connected_toGraph_iff.mpr hconn)
  have hker : Γ.toGraph.adjMatrixInt.genLaplacian Γ.toGraph.adjMatrixInt.degreeVec *ᵥ
      (fun _ ↦ 1) = 0 := by
    rw [← Matrix.graphLaplacian_def]; exact Matrix.graphLaplacian_mulVec_one _
  have hpd₀ : ((Matrix.graphLaplacian Γ.toGraph.adjMatrixInt).submatrix
      (Subtype.val : {x : Γ.toGraph.vertexSet // x ≠ eV v₀} → _) Subtype.val).PosDef := by
    rw [Matrix.graphLaplacian_def]
    exact Matrix.posDef_submatrix_ne_genLaplacian_of_pos_kernel
      Γ.toGraph.isSymm_adjMatrixInt Γ.toGraph.adjMatrixInt_nonneg hSconn
      (Matrix.degreeVec Γ.toGraph.adjMatrixInt) (fun _ ↦ Int.zero_lt_one) hker (eV v₀)
  let emb : {v : Γ.V // v ∉ R} → {x : Γ.toGraph.vertexSet // x ≠ eV v₀} :=
    fun u ↦ ⟨eV u.1, fun h ↦ u.2 ((eV.injective h) ▸ hv₀)⟩
  have hsub_eq : unramifiedLaplacian Γ R =
      ((Matrix.graphLaplacian Γ.toGraph.adjMatrixInt).submatrix
        (Subtype.val : {x : Γ.toGraph.vertexSet // x ≠ eV v₀} → _) Subtype.val).submatrix
        emb emb := by
    ext u w; rw [unramifiedLaplacian_apply, laplacianMatrix_eq_weightedLaplacian,
      ← Γ.toGraph.graphLaplacian_adjMatrixInt_eq_weightedLaplacian]; rfl
  rw [hsub_eq]
  exact hpd₀.submatrix fun _ _ h ↦ Subtype.ext (eV.injective (congrArg Subtype.val h))

/-- When `Γ` is connected and `R` is nonempty, `(unramifiedLaplacian Γ R).det` is positive. -/
theorem det_unramifiedLaplacian_pos (Γ : SerreGraph) [Fintype Γ.V] [DecidableEq Γ.V]
    [Fintype Γ.E] (R : Set Γ.V) [DecidablePred (· ∈ R)]
    (hconn : Γ.Connected) (hR : R.Nonempty) : 0 < (unramifiedLaplacian Γ R).det := by
  have hdetQ := ((Matrix.posDef_map_intCast_field_iff (K := ℚ)).mp
    (posDef_unramifiedLaplacian Γ R hconn hR)).det_pos
  rw [show ((unramifiedLaplacian Γ R).map (Int.cast : ℤ → ℚ)).det =
      ((unramifiedLaplacian Γ R).det : ℚ) by
    simpa using ((Int.castRingHom ℚ).map_det (unramifiedLaplacian Γ R)).symm] at hdetQ
  exact_mod_cast hdetQ

end GraphMatrices

/-! ### 3. Iwasawa Voltage Matrices and Determinant Identities -/

section IwasawaMatrices

/-- Ramified voltage adjacency matrix of `T`, supported on unramified columns `j ∉ T.ramified`. -/
noncomputable def ramifiedVoltageAdj {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧ := fun i j ↦ by
  classical
  exact if j ∉ T.ramified then
    ∑ e ∈ (incidentDarts T.base j).filter (fun e ↦ T.base.tgt e = i),
      padicGroupToPowerSeries p (T.voltage.1 e) else 0

/-- Unfolded definition of `ramifiedVoltageAdj`. -/
theorem ramifiedVoltageAdj_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Fintype T.base.E] :
    ramifiedVoltageAdj T = fun i j ↦ by
      classical
      exact if j ∉ T.ramified then
        ∑ e ∈ (incidentDarts T.base j).filter (fun e ↦ T.base.tgt e = i),
          padicGroupToPowerSeries p (T.voltage.1 e) else 0 := by unfold ramifiedVoltageAdj; rfl

/-- Entrywise formula for `ramifiedVoltageAdj T`. -/
theorem ramifiedVoltageAdj_apply {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] [DecidableEq T.base.V] [DecidablePred (· ∈ T.ramified)]
    (i j : T.base.V) : ramifiedVoltageAdj T i j = if j ∉ T.ramified then
      ∑ e ∈ (incidentDarts T.base j).filter (fun e ↦ T.base.tgt e = i),
        padicGroupToPowerSeries p (T.voltage.1 e) else 0 := by
  rw [ramifiedVoltageAdj_def]; by_cases hj : j ∈ T.ramified
  · simp [hj]
  · simp only [hj, not_false_eq_true, ↓reduceIte]; congr 1; ext e; simp

/-- Column of `ramifiedVoltageAdj T` at an unramified vertex `j ∉ T.ramified`. -/
@[simp, grind =] theorem ramifiedVoltageAdj_apply_of_notMem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] [DecidableEq T.base.V] (i : T.base.V) {j : T.base.V}
    (hj : j ∉ T.ramified) : ramifiedVoltageAdj T i j =
      ∑ e ∈ (incidentDarts T.base j).filter (fun e ↦ T.base.tgt e = i),
        padicGroupToPowerSeries p (T.voltage.1 e) := by
  classical
  rw [ramifiedVoltageAdj_def]; simp only [hj, not_false_eq_true, ↓reduceIte]; congr 1; ext e; simp

/-- Column of `ramifiedVoltageAdj T` at a ramified vertex `j ∈ T.ramified` vanishes. -/
@[simp, grind =] theorem ramifiedVoltageAdj_apply_of_mem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] (i : T.base.V) {j : T.base.V} (hj : j ∈ T.ramified) :
    ramifiedVoltageAdj T i j = 0 := by classical simp [ramifiedVoltageAdj_def, hj]

/-- Ramified diagonal valency matrix `D` of `T` (`1` on `T.ramified`, valency outside). -/
noncomputable def ramifiedValencyMatrix {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧ := by
  classical
  exact Matrix.diagonal fun v ↦ if v ∈ T.ramified then 1 else (valency T.base v : ℤ_[p]⟦X⟧)

/-- Unfolded definition of `ramifiedValencyMatrix`. -/
theorem ramifiedValencyMatrix_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : ramifiedValencyMatrix T = by
      classical
      exact Matrix.diagonal fun v ↦
        if v ∈ T.ramified then 1 else (valency T.base v : ℤ_[p]⟦X⟧) := by
  unfold ramifiedValencyMatrix; rfl

/-- Entrywise formula for `ramifiedValencyMatrix T`. -/
@[simp, grind =] theorem ramifiedValencyMatrix_apply {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] [DecidableEq T.base.V] [DecidablePred (· ∈ T.ramified)] (i j : T.base.V) :
    ramifiedValencyMatrix T i j =
      if i = j then (if i ∈ T.ramified then 1 else (valency T.base i : ℤ_[p]⟦X⟧)) else 0 := by
  rw [ramifiedValencyMatrix_def]; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ T.ramified <;> simp [hi]
  · simp [hij]

/-- Diagonal entry of `ramifiedValencyMatrix T` at a ramified vertex. -/
@[simp] theorem ramifiedValencyMatrix_apply_self_of_mem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] {v : T.base.V} (hv : v ∈ T.ramified) :
    ramifiedValencyMatrix T v v = 1 := by rw [ramifiedValencyMatrix_def]; simp [hv]

/-- Diagonal entry of `ramifiedValencyMatrix T` at an unramified vertex. -/
@[simp] theorem ramifiedValencyMatrix_apply_self_of_notMem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] {v : T.base.V} (hv : v ∉ T.ramified) :
    ramifiedValencyMatrix T v v = (valency T.base v : ℤ_[p]⟦X⟧) := by
  rw [ramifiedValencyMatrix_def]; simp [hv]

/-- Off-diagonal entries of `ramifiedValencyMatrix T` vanish. -/
theorem ramifiedValencyMatrix_apply_of_ne {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] {i j : T.base.V} (h : i ≠ j) : ramifiedValencyMatrix T i j = 0 := by
  classical
  rw [ramifiedValencyMatrix_def]; exact Matrix.diagonal_apply_ne _ h

/-- Modified diagonal degree matrix `D'` of `T` (`X` on `T.ramified`, valency outside). -/
noncomputable def modifiedDegreeMatrix {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧ := by
  classical
  exact Matrix.diagonal fun v ↦
    if v ∈ T.ramified then PowerSeries.X else (valency T.base v : ℤ_[p]⟦X⟧)

/-- Unfolded definition of `modifiedDegreeMatrix`. -/
theorem modifiedDegreeMatrix_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Fintype T.base.E] :
    modifiedDegreeMatrix T = by
      classical
      exact Matrix.diagonal fun v ↦
        if v ∈ T.ramified then PowerSeries.X else (valency T.base v : ℤ_[p]⟦X⟧) := by rfl

/-- Entrywise formula for `modifiedDegreeMatrix T`. -/
@[simp, grind =] theorem modifiedDegreeMatrix_apply {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] [DecidableEq T.base.V] [DecidablePred (· ∈ T.ramified)] (i j : T.base.V) :
    modifiedDegreeMatrix T i j = if i = j then
        (if i ∈ T.ramified then PowerSeries.X else (valency T.base i : ℤ_[p]⟦X⟧)) else 0 := by
  rw [modifiedDegreeMatrix_def]; by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ T.ramified <;> simp [hi]
  · simp [hij]

/-- Diagonal entry of `modifiedDegreeMatrix T` at a ramified vertex. -/
@[simp] theorem modifiedDegreeMatrix_apply_self_of_mem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] {v : T.base.V} (hv : v ∈ T.ramified) :
    modifiedDegreeMatrix T v v = PowerSeries.X := by rw [modifiedDegreeMatrix_def T]; simp [hv]

/-- Diagonal entry of `modifiedDegreeMatrix T` at an unramified vertex. -/
@[simp] theorem modifiedDegreeMatrix_apply_self_of_notMem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] {v : T.base.V} (hv : v ∉ T.ramified) :
    modifiedDegreeMatrix T v v = (valency T.base v : ℤ_[p]⟦X⟧) := by
  rw [modifiedDegreeMatrix_def T]; simp [hv]

/-- Off-diagonal entries of `modifiedDegreeMatrix T` vanish. -/
theorem modifiedDegreeMatrix_apply_of_ne {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] {i j : T.base.V} (h : i ≠ j) : modifiedDegreeMatrix T i j = 0 := by
  classical
  rw [modifiedDegreeMatrix_def T]; exact Matrix.diagonal_apply_ne _ h

/-- The Iwasawa voltage matrix `D - A_α` of a branched `ℤ_p`-tower `T`. -/
noncomputable def iwasawaMatrix {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧ :=
  ramifiedValencyMatrix T - ramifiedVoltageAdj T

/-- Unfolded definition of `iwasawaMatrix`. -/
theorem iwasawaMatrix_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p) [Fintype T.base.E] :
    iwasawaMatrix T = ramifiedValencyMatrix T - ramifiedVoltageAdj T := by rfl

/-- Entrywise formula for `iwasawaMatrix T`. -/
@[simp, grind =] theorem iwasawaMatrix_apply {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (i j : T.base.V) :
    iwasawaMatrix T i j = ramifiedValencyMatrix T i j - ramifiedVoltageAdj T i j := by
  rw [iwasawaMatrix_def, Matrix.sub_apply]

/-- The modified Iwasawa voltage matrix `D' - B` of a branched `ℤ_p`-tower `T`. -/
noncomputable def modifiedIwasawaMatrix {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧ :=
  modifiedDegreeMatrix T - ramifiedVoltageAdj T

/-- Unfolded definition of `modifiedIwasawaMatrix`. -/
theorem modifiedIwasawaMatrix_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] :
    modifiedIwasawaMatrix T = modifiedDegreeMatrix T - ramifiedVoltageAdj T := by rfl

/-- Entrywise formula for `modifiedIwasawaMatrix T`. -/
@[simp, grind =] theorem modifiedIwasawaMatrix_apply {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] (i j : T.base.V) :
    modifiedIwasawaMatrix T i j = modifiedDegreeMatrix T i j - ramifiedVoltageAdj T i j := by
  rw [modifiedIwasawaMatrix_def, Matrix.sub_apply]

/-- Principal submatrix of `iwasawaMatrix T` on unramified vertices `{v // v ∉ T.ramified}`. -/
noncomputable def iwasawaUnramifiedMatrix {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] :
    Matrix {v : T.base.V // v ∉ T.ramified} {v : T.base.V // v ∉ T.ramified} ℤ_[p]⟦X⟧ :=
  (iwasawaMatrix T).submatrix Subtype.val Subtype.val

/-- Unfolded definition of `iwasawaUnramifiedMatrix`. -/
theorem iwasawaUnramifiedMatrix_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] :
    iwasawaUnramifiedMatrix T = (iwasawaMatrix T).submatrix Subtype.val Subtype.val := by
  unfold iwasawaUnramifiedMatrix; rfl

/-- Entrywise formula for `iwasawaUnramifiedMatrix T`. -/
@[simp, grind =] theorem iwasawaUnramifiedMatrix_apply {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] (u v : {v : T.base.V // v ∉ T.ramified}) :
    iwasawaUnramifiedMatrix T u v = iwasawaMatrix T u.1 v.1 := by
  rw [iwasawaUnramifiedMatrix_def, Matrix.submatrix_apply]

private lemma unramified_dart_ones_eq_laplacian (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] {R : Set Γ.V} (u v : {w : Γ.V // w ∉ R}) :
    (if u.1 = v.1 then (valency Γ u.1 : ℤ) else 0) -
      ((((incidentDarts Γ v.1).filter fun e ↦ Γ.tgt e = u.1).card : ℕ) : ℤ) =
    unramifiedLaplacian Γ R u v := by
  rw [unramifiedLaplacian_apply, laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply]
  by_cases huv : u.1 = v.1
  · rw [huv, adjMatrix_apply_self]; simp only [↓reduceIte, valency_def]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := incidentDarts Γ v.1) (p := fun e ↦ Γ.tgt e = v.1)
    have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops Γ v.1
    have heq : ((incidentDarts Γ v.1).filter fun e ↦ ¬ Γ.tgt e = v.1) =
        ((incidentDarts Γ v.1).filter fun e ↦ Γ.tgt e ≠ v.1) := rfl
    rw [heq] at hsplit; omega
  · simp only [huv, ↓reduceIte, adjMatrix_apply_of_ne Γ huv, zero_sub, neg_inj, Nat.cast_inj]
    rw [card_darts_between_eq_undirectedEdgesBetween Γ (Ne.symm huv), undirectedEdgesBetween_symm]

private lemma ramified_block_diagonal {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.E] [DecidableEq {v : T.base.V // ¬ v ∉ T.ramified}]
    {D : Matrix T.base.V T.base.V ℤ_[p]⟦X⟧} {c : ℤ_[p]⟦X⟧}
    (hself : ∀ {v}, v ∈ T.ramified → D v v = c) (hne : ∀ {i j}, i ≠ j → D i j = 0) :
    (∀ i, i ∉ T.ramified → ∀ j, ¬ j ∉ T.ramified → (D - ramifiedVoltageAdj T) i j = 0) ∧
      (D - ramifiedVoltageAdj T).toSquareBlockProp (fun v ↦ ¬ v ∉ T.ramified) =
        Matrix.diagonal fun _ ↦ c := by
  refine ⟨fun i hi j hj ↦ ?_, Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
  · have hjR : j ∈ T.ramified := Classical.not_not.mp hj
    have hij : i ≠ j := fun h ↦ hi (h ▸ hjR)
    rw [Matrix.sub_apply, hne hij, ramifiedVoltageAdj_apply_of_mem T i hjR, sub_zero]
  · have hiR : i ∈ T.ramified := Classical.not_not.mp hi
    have hjR : j ∈ T.ramified := Classical.not_not.mp hj
    change (D - ramifiedVoltageAdj T) i j = _
    rw [Matrix.sub_apply, ramifiedVoltageAdj_apply_of_mem T i hjR, sub_zero]
    by_cases hij : i = j
    · subst hij; have hself' : (⟨i, hi⟩ : {v // ¬ v ∉ T.ramified}) = ⟨i, hj⟩ := rfl
      rw [hself', Matrix.diagonal_apply_eq, hself hiR]
    · rw [Matrix.diagonal_apply_ne _ (fun h ↦ hij (congrArg Subtype.val h)), hne hij]

/-- `(iwasawaMatrix T).det` equals `(iwasawaUnramifiedMatrix T).det`. -/
theorem det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] :
    (iwasawaMatrix T).det = (iwasawaUnramifiedMatrix T).det := by
  obtain ⟨h0, hdiag⟩ := ramified_block_diagonal T
    (ramifiedValencyMatrix_apply_self_of_mem T) (ramifiedValencyMatrix_apply_of_ne T)
  rw [iwasawaMatrix_def, Matrix.twoBlockTriangular_det' _ (fun v ↦ v ∉ T.ramified) h0, hdiag,
    Matrix.diagonal_one, Matrix.det_one, mul_one, ← iwasawaMatrix_def]; rfl

/-- `(modifiedIwasawaMatrix T).det` equals `X ^ |R|` times `(iwasawaMatrix T).det`. -/
theorem det_modifiedIwasawaMatrix_eq_X_pow_mul {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E] :
    (modifiedIwasawaMatrix T).det =
      PowerSeries.X ^ Nat.card T.ramified * (iwasawaMatrix T).det := by
  classical
  obtain ⟨h0, hdiag⟩ := ramified_block_diagonal T
    (modifiedDegreeMatrix_apply_self_of_mem T) (modifiedDegreeMatrix_apply_of_ne T)
  rw [modifiedIwasawaMatrix_def, Matrix.twoBlockTriangular_det' _ (fun v ↦ v ∉ T.ramified) h0,
    hdiag, ← modifiedIwasawaMatrix_def]
  have h1 : (modifiedIwasawaMatrix T).toSquareBlockProp (fun v ↦ v ∉ T.ramified) =
      iwasawaUnramifiedMatrix T := by
    refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
    change modifiedIwasawaMatrix T i j = iwasawaMatrix T i j
    rw [modifiedIwasawaMatrix_apply, iwasawaMatrix_apply]; congr 1
    by_cases hij : i = j
    · subst hij; rw [modifiedDegreeMatrix_apply_self_of_notMem T hi,
        ramifiedValencyMatrix_apply_self_of_notMem T hi]
    · rw [modifiedDegreeMatrix_apply_of_ne T hij, ramifiedValencyMatrix_apply_of_ne T hij]
  have hcard : Fintype.card {v : T.base.V // ¬ v ∉ T.ramified} = Nat.card T.ramified :=
    Nat.card_eq_fintype_card.symm.trans <| Nat.card_congr
      ⟨fun x ↦ ⟨x.1, Classical.not_not.mp x.2⟩, fun x ↦ ⟨x.1, not_not_intro x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hcard,
    det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix, mul_comm]

/-- For trivial voltages, `iwasawaUnramifiedMatrix T` casts `unramifiedLaplacian` to
`ℤ_[p]⟦X⟧`. -/
theorem iwasawaUnramifiedMatrix_eq_map_of_trivial_voltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] (htriv : ∀ e, T.voltage.1 e = 1) :
    iwasawaUnramifiedMatrix T =
      (unramifiedLaplacian T.base T.ramified).map (Int.castRingHom ℤ_[p]⟦X⟧) := by
  classical
  refine Matrix.ext fun u v ↦ ?_
  rw [iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
    ramifiedVoltageAdj_apply_of_notMem T u.1 v.2, Matrix.map_apply, eq_intCast,
    ← unramified_dart_ones_eq_laplacian T.base u v, Int.cast_sub]
  congr 1
  · by_cases huv : u.1 = v.1
    · rw [huv, ramifiedValencyMatrix_apply_self_of_notMem T v.2]; simp
    · rw [ramifiedValencyMatrix_apply_of_ne T huv]; simp [huv]
  · rw [Finset.sum_congr rfl fun e _ ↦ by rw [htriv e, padicGroupToPowerSeries_one]]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.cast_natCast]

/-- For trivial voltages, `(iwasawaMatrix T).det` equals `(unramifiedLaplacian _ _).det`. -/
theorem det_iwasawaMatrix_of_trivial_voltage {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (htriv : ∀ e, T.voltage.1 e = 1) :
    (iwasawaMatrix T).det = ((unramifiedLaplacian T.base T.ramified).det : ℤ_[p]⟦X⟧) := by
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix,
    iwasawaUnramifiedMatrix_eq_map_of_trivial_voltage T htriv, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast]

/-- For trivial voltages, `(modifiedIwasawaMatrix T).det` equals
`(unramifiedLaplacian T.base T.ramified).det * X ^ |R|`. -/
theorem det_modifiedIwasawaMatrix_of_trivial_voltage {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (htriv : ∀ e, T.voltage.1 e = 1) :
    (modifiedIwasawaMatrix T).det =
      ((unramifiedLaplacian T.base T.ramified).det : ℤ_[p]⟦X⟧) *
        PowerSeries.X ^ Nat.card T.ramified := by
  rw [det_modifiedIwasawaMatrix_eq_X_pow_mul, det_iwasawaMatrix_of_trivial_voltage T htriv,
    mul_comm]

/-- The constant coefficient of `(iwasawaMatrix T).det` equals
`(unramifiedLaplacian T.base T.ramified).det` in `ℤ_[p]`. -/
theorem constantCoeff_det_iwasawaMatrix {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] :
    PowerSeries.constantCoeff (iwasawaMatrix T).det =
      ((unramifiedLaplacian T.base T.ramified).det : ℤ_[p]) := by
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix,
    RingHom.map_det (PowerSeries.constantCoeff (R := ℤ_[p]))]
  have hmat : (PowerSeries.constantCoeff (R := ℤ_[p])).mapMatrix (iwasawaUnramifiedMatrix T) =
      (Int.castRingHom ℤ_[p]).mapMatrix (unramifiedLaplacian T.base T.ramified) := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, iwasawaUnramifiedMatrix_apply,
      iwasawaMatrix_apply, ramifiedVoltageAdj_apply_of_notMem T u.1 v.2, map_sub, map_sum,
      constantCoeff_padicGroupToPowerSeries, Finset.sum_const, nsmul_eq_mul, mul_one,
      eq_intCast, ← unramified_dart_ones_eq_laplacian T.base u v, Int.cast_natCast]
    congr 1; by_cases huv : u.1 = v.1
    · rw [huv, ramifiedValencyMatrix_apply_self_of_notMem T v.2]; simp
    · rw [ramifiedValencyMatrix_apply_of_ne T huv]; simp [huv]
  rw [hmat, ← RingHom.map_det, eq_intCast]

/-- When `T.base` is connected and `T.ramified` is nonempty, `(iwasawaMatrix T).det ≠ 0`. -/
theorem det_iwasawaMatrix_ne_zero {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty) :
    (iwasawaMatrix T).det ≠ 0 := by
  classical
  intro h0; have hc := constantCoeff_det_iwasawaMatrix T; rw [h0, map_zero] at hc
  exact (det_unramifiedLaplacian_pos T.base T.ramified hconn hR).ne' (Int.cast_eq_zero.mp hc.symm)

end IwasawaMatrices

/-! ### 4. Block-Diagonal Factorization Along a Segment Decomposition -/

section SegmentFactorization

/-- `Fintype` instance on `SegmentId Γ R` when `Γ.E` is finite. -/
noncomputable instance instFintypeSegmentId (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :
    Fintype (SegmentId Γ R) := by
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have _ : Finite (SegmentId Γ R) := segmentId_finite Γ R
  exact Fintype.ofFinite (SegmentId Γ R)

/-- Restriction of a branched `ℤ_p`-tower `T` to a segment `S` of `(T.base, T.ramified)`. -/
@[expose] def segmentTower {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (S : Segment T.base T.ramified) : BranchedTower p where
  base := inducedSubgraph T.base S.verts S.edges S.mem_verts_of_mem_edges
  ramified := {u | u.1 ∈ T.ramified}
  inertiaLevel u := T.inertiaLevel u.1
  voltage := ⟨fun e ↦ T.voltage.1 e.1, fun e ↦ T.voltage.2 e.1⟩

/-- Unfolded definition of `segmentTower`. -/
theorem segmentTower_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (S : Segment T.base T.ramified) :
    segmentTower T S =
      { base := inducedSubgraph T.base S.verts S.edges S.mem_verts_of_mem_edges
        ramified := {u | u.1 ∈ T.ramified}
        inertiaLevel := fun u ↦ T.inertiaLevel u.1
        voltage := ⟨fun e ↦ T.voltage.1 e.1, fun e ↦ T.voltage.2 e.1⟩ } := rfl

/-- Base graph of `segmentTower T S`. -/
@[simp] theorem segmentTower_base {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (S : Segment T.base T.ramified) :
    (segmentTower T S).base = inducedSubgraph T.base S.verts S.edges S.mem_verts_of_mem_edges :=
  rfl

/-- Ramified-vertex membership in `segmentTower T S`. -/
@[simp] theorem mem_segmentTower_ramified {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (S : Segment T.base T.ramified) (u : (segmentTower T S).base.V) :
    u ∈ (segmentTower T S).ramified ↔ u.1 ∈ T.ramified := by rfl

/-- Decidable vertex equality on `segmentTower T S`. -/
noncomputable instance instDecidableEqSegmentTowerV {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (S : Segment T.base T.ramified) :
    DecidableEq (segmentTower T S).base.V := by classical exact inferInstance

/-- Finite vertex type on `segmentTower T S` when `T.base.V` is finite. -/
instance instFiniteSegmentTowerV {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] (S : Segment T.base T.ramified) :
    Finite (segmentTower T S).base.V := inferInstanceAs (Finite {u : T.base.V // u ∈ S.verts})

/-- `Fintype` vertex instance on `segmentTower T S` when `T.base.V` is finite. -/
noncomputable instance instFintypeSegmentTowerV {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] (S : Segment T.base T.ramified) :
    Fintype (segmentTower T S).base.V := Fintype.ofFinite _

/-- `Fintype` dart instance on `segmentTower T S` when `T.base.E` is finite. -/
noncomputable instance instFintypeSegmentTowerE {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.E] (S : Segment T.base T.ramified) :
    Fintype (segmentTower T S).base.E := by
  classical exact inferInstanceAs (Fintype {e : T.base.E // T.base.edge e ∈ S.edges})

/-- Decidable ramified-vertex membership on `segmentTower T S`. -/
noncomputable instance instDecidablePredSegmentTowerRamified {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (S : Segment T.base T.ramified) :
    DecidablePred (· ∈ (segmentTower T S).ramified) := by classical exact inferInstance

/-- Restriction of `T` to `s : SegmentId` under a weak segment decomposition. -/
noncomputable abbrev segmentIdTower {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) : BranchedTower p :=
  segmentTower T (Segment.ofId T.base T.ramified hweak s)

/-- Unfolded definition of `segmentIdTower`. -/
theorem segmentIdTower_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified)
    (s : SegmentId T.base T.ramified) :
    segmentIdTower T hweak s = segmentTower T (Segment.ofId T.base T.ramified hweak s) := rfl

private lemma exists_src_dart_of_path_ne {Γ : SerreGraph} {a b : Γ.V} (p : Γ.Path a b)
    (hne : a ≠ b) : ∃ e : Γ.E, Γ.src e = a := by
  classical
  induction p with
  | nil => exact absurd rfl hne
  | @cons x _ _ f ih => exact if hax : a = x then ⟨f.1, f.2.1.trans hax.symm⟩ else ih hax

/-- Every unramified vertex in a connected graph with a nonempty ramified set and a segment
decomposition belongs to a unique segment. -/
theorem existsUnique_segmentId_of_unramified {Γ : SerreGraph} {R : Set Γ.V}
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R)
    (u : {v : Γ.V // v ∉ R}) : ∃! s : SegmentId Γ R, u.1 ∈ segmentVerts Γ R s := by
  obtain ⟨hweak, hcov⟩ := (hasSegmentDecomposition_iff_weak_and_covered Γ R).mp hseg
  obtain ⟨r₀, hr₀⟩ := hR
  obtain ⟨p₀⟩ := (SerreGraph.preconnected_iff Γ).mp ((SerreGraph.connected_iff Γ).mp hconn).2
    u.1 r₀
  obtain ⟨e₀, he₀⟩ := exists_src_dart_of_path_ne p₀ (fun h ↦ u.2 (h ▸ hr₀))
  obtain ⟨s₀, hs₀, _⟩ := exists_unique_segmentId_of_edge hcov (Γ.edge e₀)
  have hu_mem : u.1 ∈ segmentVerts Γ R s₀ := he₀ ▸ (mem_segmentVerts_of_mem_segmentEdges hs₀).1
  exact ⟨s₀, hu_mem, fun _ hs ↦ Classical.not_not.mp fun hne ↦
    u.2 (segmentVerts_inter_subset_ramified hweak hne ⟨hs, hu_mem⟩)⟩

private lemma mem_segmentEdges_of_src_unramified {Γ : SerreGraph} {R : Set Γ.V}
    (hseg : HasSegmentDecomposition Γ R) {u : {v : Γ.V // v ∉ R}} {s : SegmentId Γ R}
    (hus : u.1 ∈ segmentVerts Γ R s) {e : Γ.E} (he : Γ.src e = u.1) :
    Γ.edge e ∈ segmentEdges Γ R s := by
  obtain ⟨hweak, hcov⟩ := (hasSegmentDecomposition_iff_weak_and_covered Γ R).mp hseg
  obtain ⟨s', hs', _⟩ := exists_unique_segmentId_of_edge hcov (Γ.edge e)
  have hu' : u.1 ∈ segmentVerts Γ R s' := he ▸ (mem_segmentVerts_of_mem_segmentEdges hs').1
  exact (Classical.not_not.mp fun hne ↦
    u.2 (segmentVerts_inter_subset_ramified hweak hne ⟨hu', hus⟩)) ▸ hs'

/-- Under a segment decomposition, `(iwasawaMatrix T).det` factors over all segments. -/
theorem det_iwasawaMatrix_eq_prod_segments {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (iwasawaMatrix T).det =
      ∏ s : SegmentId T.base T.ramified, (iwasawaMatrix (segmentIdTower T hweak s)).det := by
  intro hweak
  classical
  let segOf : {v : T.base.V // v ∉ T.ramified} → SegmentId T.base T.ramified :=
    fun u ↦ (existsUnique_segmentId_of_unramified hconn hR hseg u).choose
  have hsegOf_mem (u : {v : T.base.V // v ∉ T.ramified}) :
      u.1 ∈ segmentVerts T.base T.ramified (segOf u) :=
    (existsUnique_segmentId_of_unramified hconn hR hseg u).choose_spec.1
  have hsegOf_eq (u : {v : T.base.V // v ∉ T.ramified}) (s : SegmentId T.base T.ramified) :
      segOf u = s ↔ u.1 ∈ segmentVerts T.base T.ramified s :=
    ⟨fun h ↦ h ▸ hsegOf_mem u, fun hs ↦
      ((existsUnique_segmentId_of_unramified hconn hR hseg u).choose_spec.2 s hs).symm⟩
  let eFin := Fintype.equivFin (SegmentId T.base T.ramified)
  let _ : LinearOrder (SegmentId T.base T.ramified) := LinearOrder.lift' eFin eFin.injective
  have hbt : (iwasawaUnramifiedMatrix T).BlockTriangular segOf := fun u v hlt ↦ by
    have hne_seg : segOf u ≠ segOf v := ne_of_gt hlt
    rw [iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
      ramifiedValencyMatrix_apply_of_ne T (fun h ↦ hne_seg (congrArg segOf (Subtype.ext h))),
      ramifiedVoltageAdj_apply_of_notMem T u.1 v.2, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun e he ↦ absurd ((hsegOf_eq u (segOf v)).mpr ?_) hne_seg
    simp only [Finset.mem_filter, mem_incidentDarts] at he
    exact he.2 ▸ (mem_segmentVerts_of_mem_segmentEdges
      (mem_segmentEdges_of_src_unramified hseg (hsegOf_mem v) he.1)).2
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix, hbt.det_fintype]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  let Ts := segmentIdTower T hweak s
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix Ts]
  let φ : {u : {v : T.base.V // v ∉ T.ramified} // segOf u = s} ≃
      {x : Ts.base.V // x ∉ Ts.ramified} :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u.1, (hsegOf_eq u s).mp hu⟩, u.2⟩,
     fun ⟨⟨v, hv⟩, hvR⟩ ↦ ⟨⟨v, hvR⟩, (hsegOf_eq ⟨v, hvR⟩ s).mpr hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hblk : (iwasawaUnramifiedMatrix T).toSquareBlock segOf s =
      (iwasawaUnramifiedMatrix Ts).submatrix φ φ := by
    refine Matrix.ext fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_
    change iwasawaMatrix T u.1 w.1 = iwasawaMatrix Ts (φ ⟨u, hu⟩).1 (φ ⟨w, hw⟩).1
    rw [iwasawaMatrix_apply, iwasawaMatrix_apply, ramifiedVoltageAdj_apply_of_notMem T u.1 w.2,
      ramifiedVoltageAdj_apply_of_notMem Ts (φ ⟨u, hu⟩).1 w.2]
    have hval_eq : valency Ts.base (φ ⟨w, hw⟩).1 = valency T.base w.1 := by
      rw [valency_def, valency_def]
      refine Finset.card_bij (fun e _ ↦ e.1)
        (fun _ he ↦ mem_incidentDarts.mpr (congrArg Subtype.val (mem_incidentDarts.mp he)))
        (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦
          ⟨(⟨e, mem_segmentEdges_of_src_unramified hseg ((hsegOf_eq w s).mp hw)
              (mem_incidentDarts.mp he)⟩ : Ts.base.E),
            mem_incidentDarts.mpr (Subtype.ext (mem_incidentDarts.mp he)), rfl⟩
    have hsum_eq :
        ∑ e ∈ (incidentDarts Ts.base (φ ⟨w, hw⟩).1).filter
            (fun e ↦ Ts.base.tgt e = (φ ⟨u, hu⟩).1), padicGroupToPowerSeries p (Ts.voltage.1 e) =
        ∑ e ∈ (incidentDarts T.base w.1).filter (fun e ↦ T.base.tgt e = u.1),
          padicGroupToPowerSeries p (T.voltage.1 e) := by
      refine Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_filter, mem_incidentDarts] at he ⊢
        exact ⟨congrArg Subtype.val he.1, congrArg Subtype.val he.2⟩
      · simp only [Finset.mem_filter, mem_incidentDarts] at he
        exact ⟨(⟨e, mem_segmentEdges_of_src_unramified hseg ((hsegOf_eq w s).mp hw) he.1⟩ :
          Ts.base.E), Finset.mem_filter.mpr
            ⟨mem_incidentDarts.mpr (Subtype.ext he.1), Subtype.ext he.2⟩, rfl⟩
    congr 1
    · by_cases huw : u.1 = w.1
      · have hφeq : (φ ⟨u, hu⟩).1 = (φ ⟨w, hw⟩).1 := Subtype.ext huw
        rw [huw, hφeq, ramifiedValencyMatrix_apply_self_of_notMem T w.2,
          ramifiedValencyMatrix_apply_self_of_notMem Ts w.2, hval_eq]
      · rw [ramifiedValencyMatrix_apply_of_ne T huw, ramifiedValencyMatrix_apply_of_ne Ts
          (fun h ↦ huw (congrArg (Subtype.val : Ts.base.V → T.base.V) h))]
    · exact hsum_eq.symm
  rw [hblk]; exact Matrix.det_submatrix_equiv_self φ (iwasawaUnramifiedMatrix Ts)

/-- Under a segment decomposition, `(modifiedIwasawaMatrix T).det` factors as `X ^ |R|` times the
product of segment Iwasawa determinants. -/
theorem det_modifiedIwasawaMatrix_eq_X_pow_mul_prod_segments {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (modifiedIwasawaMatrix T).det =
      PowerSeries.X ^ Nat.card T.ramified *
        ∏ s : SegmentId T.base T.ramified, (iwasawaMatrix (segmentIdTower T hweak s)).det := by
  intro hweak
  rw [det_modifiedIwasawaMatrix_eq_X_pow_mul, det_iwasawaMatrix_eq_prod_segments T hconn hR hseg]

/-- Under a segment decomposition, `(unramifiedLaplacian T.base T.ramified).det` factors as the
product of the segment unramified Laplacian determinants. -/
theorem det_unramifiedLaplacian_eq_prod_segments {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Fintype T.base.V] [DecidableEq T.base.V] [Fintype T.base.E]
    [DecidablePred (· ∈ T.ramified)] (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (unramifiedLaplacian T.base T.ramified).det =
      ∏ s : SegmentId T.base T.ramified,
        (unramifiedLaplacian (segmentIdTower T hweak s).base
          (segmentIdTower T hweak s).ramified).det := by
  intro hweak; apply Int.cast_injective (α := ℤ_[p])
  rw [← constantCoeff_det_iwasawaMatrix T,
    det_iwasawaMatrix_eq_prod_segments T hconn hR hseg, map_prod, Int.cast_prod]
  exact Finset.prod_congr rfl fun s _ ↦ constantCoeff_det_iwasawaMatrix (segmentIdTower T hweak s)

end SegmentFactorization

/-! ### 5. Unramified Divisor Quotient -/

section UnramifiedDivisors

/-- Free abelian group on the unramified vertices `{v : Γ.V // v ∉ R}`. -/
abbrev UnramifiedDivisor (Γ : SerreGraph) (R : Set Γ.V) := {v : Γ.V // v ∉ R} →₀ ℤ

/-- Unramified principal generator `P_u` associated to an unramified vertex `u`. -/
noncomputable def unramifiedPrincipalGen (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V)
    (u : {v : Γ.V // v ∉ R}) : UnramifiedDivisor Γ R :=
  Finsupp.single u (valency Γ u.1 : ℤ) - ∑ e ∈ incidentDarts Γ u.1, by
    classical exact if h : Γ.tgt e ∉ R then Finsupp.single ⟨Γ.tgt e, h⟩ 1 else 0

/-- Unfolded definition of `unramifiedPrincipalGen`. -/
theorem unramifiedPrincipalGen_def (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V)
    (u : {v : Γ.V // v ∉ R}) :
    unramifiedPrincipalGen Γ R u = Finsupp.single u (valency Γ u.1 : ℤ) -
      ∑ e ∈ incidentDarts Γ u.1, by
        classical exact if h : Γ.tgt e ∉ R then Finsupp.single ⟨Γ.tgt e, h⟩ 1 else 0 := by
  unfold unramifiedPrincipalGen; rfl

/-- Subgroup of `UnramifiedDivisor Γ R` generated by `unramifiedPrincipalGen Γ R u` (`u ∉ R`). -/
noncomputable def unramifiedPrincipalDivisors (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :
    AddSubgroup (UnramifiedDivisor Γ R) :=
  AddSubgroup.closure (Set.range (unramifiedPrincipalGen Γ R))

/-- Unfolded definition of `unramifiedPrincipalDivisors`. -/
theorem unramifiedPrincipalDivisors_def (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :
    unramifiedPrincipalDivisors Γ R =
      AddSubgroup.closure (Set.range (unramifiedPrincipalGen Γ R)) := by
  unfold unramifiedPrincipalDivisors; rfl

/-- Quotient of `UnramifiedDivisor Γ R` by `unramifiedPrincipalDivisors Γ R`. -/
abbrev UnramifiedDivisorQuotient (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V) :=
  UnramifiedDivisor Γ R ⧸ unramifiedPrincipalDivisors Γ R

/-- Evaluating `unramifiedPrincipalGen Γ R u` at `w` gives `unramifiedLaplacian Γ R w u`. -/
@[simp, grind =] theorem unramifiedPrincipalGen_apply (Γ : SerreGraph) [Fintype Γ.E] (R : Set Γ.V)
    (u w : {v : Γ.V // v ∉ R}) :
    unramifiedPrincipalGen Γ R u w = unramifiedLaplacian Γ R w u := by
  classical
  rw [unramifiedPrincipalGen_def, Finsupp.sub_apply, Finsupp.single_apply,
    ← Finsupp.applyAddHom_apply, map_sum, ← unramified_dart_ones_eq_laplacian Γ w u]
  congr 1
  · by_cases huw : u = w
    · subst huw; simp
    · simp [huw, show w.1 ≠ u.1 from fun h ↦ huw (Subtype.ext h.symm)]
  · have hsum : ∑ e ∈ incidentDarts Γ u.1, (Finsupp.applyAddHom w)
          (by classical
              exact if h : Γ.tgt e ∉ R then Finsupp.single ⟨Γ.tgt e, h⟩ (1 : ℤ) else 0) =
        ∑ e ∈ incidentDarts Γ u.1, if Γ.tgt e = w.1 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Finsupp.applyAddHom_apply]; split_ifs with h htw htw
      · exact absurd (htw ▸ h) w.2
      · rfl
      · rw [show (⟨Γ.tgt e, h⟩ : {v : Γ.V // v ∉ R}) = w from Subtype.ext htw,
          Finsupp.single_eq_same]
      · exact Finsupp.single_eq_of_ne (fun heq ↦ htw (congrArg Subtype.val heq.symm))
    rw [hsum, Finset.sum_boole]

/-- `UnramifiedDivisorQuotient Γ R` is additively isomorphic to
`Matrix.intCokernel (unramifiedLaplacian Γ R)`. -/
noncomputable def unramifiedDivisorQuotientEquivIntCokernel (Γ : SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E] (R : Set Γ.V) [DecidablePred (· ∈ R)] :
    UnramifiedDivisorQuotient Γ R ≃+ Matrix.intCokernel (unramifiedLaplacian Γ R) := by
  let L := unramifiedLaplacian Γ R
  let eFun : UnramifiedDivisor Γ R ≃+ ({v : Γ.V // v ∉ R} → ℤ) := Finsupp.addEquivFunOnFinite
  refine QuotientAddGroup.congr (unramifiedPrincipalDivisors Γ R)
    (LinearMap.range L.mulVecLin).toAddSubgroup eFun ?_
  rw [unramifiedPrincipalDivisors_def, AddMonoidHom.map_closure]
  have hcol (u : {v : Γ.V // v ∉ R}) : eFun (unramifiedPrincipalGen Γ R u) = L.mulVecLin
      (Pi.single u 1) := by
    ext w; change unramifiedPrincipalGen Γ R u w = (L *ᵥ Pi.single u 1) w
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      unramifiedPrincipalGen_apply]
  refine AddSubgroup.closure_eq_of_le (LinearMap.range L.mulVecLin).toAddSubgroup
    (by rintro _ ⟨d, ⟨u, rfl⟩, rfl⟩; exact ⟨Pi.single u 1, (hcol u).symm⟩) ?_
  rintro y ⟨x, rfl⟩
  rw [show x = ∑ u : {v : Γ.V // v ∉ R}, x u • Pi.single u (1 : ℤ) by
    ext w; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  refine sum_mem fun u _ ↦ ?_; rw [LinearMap.map_smul, ← hcol u]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem eFun (Set.mem_range_self u)))
    (x u)

/-- When `Γ` is connected and `R` is nonempty, `Nat.card (UnramifiedDivisorQuotient Γ R)` equals
`(unramifiedLaplacian Γ R).det`. -/
theorem natCard_unramifiedDivisorQuotient_eq_det_unramifiedLaplacian (Γ : SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] [Fintype Γ.E] (R : Set Γ.V) [DecidablePred (· ∈ R)]
    (hconn : Γ.Connected) (hR : R.Nonempty) :
    (Nat.card (UnramifiedDivisorQuotient Γ R) : ℤ) = (unramifiedLaplacian Γ R).det := by
  have hpos := det_unramifiedLaplacian_pos Γ R hconn hR
  rw [Nat.card_congr (unramifiedDivisorQuotientEquivIntCokernel Γ R).toEquiv,
    Matrix.natCard_intCokernel_of_det_ne_zero hpos.ne', Int.natAbs_of_nonneg hpos.le]

end UnramifiedDivisors

end Papers.arxiv_2508_15677
