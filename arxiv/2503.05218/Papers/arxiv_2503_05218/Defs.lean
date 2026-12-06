module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Density Conditions for $k$ Vertex-Disjoint Triangles in Tripartite Graphs

This module provides the foundational definitions and basic API lemmas for the formalization of
Mingyang Guo and Klas Markström, *Density conditions for $k$ vertex-disjoint triangles in
tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`). It builds directly on canonical
`Mathlib` and `PaperLib` graph and hypergraph carriers (`SimpleGraph`,
`SimpleGraph.IsTripartiteWith`, `SimpleGraph.edgeDensity`, `SimpleGraph.turanGraph`,
`SimpleGraph.extremalNumber`, `SimpleGraph.join`, `SimpleGraph.cliqueUnion`, `Hypergraph.IsPartite`,
`Hypergraph.matchingNum`).

## Main declarations

- `HasDisjointTriangles`, `HasTriangleFactor`: existence of $k$ pairwise vertex-disjoint
  triangles (`G.IsNClique 3`) and triangle-factors (`HasDisjointTriangles G n`).
- `IsTripartiteWeight`, `weightedEdgeDensity`, `IsCyclicTriple`, `IsWeightedCyclic`:
  weighted tripartite graphs `(G, w)` and cyclic edge-density triples (`arxiv.tex:69-77`).
- `bipartiteDensity`, `IsKNCyclic`, `IsKNCyclicPrime`, `tauKN`, `tauC`: bipartite density $d(G)$,
  $(k, n)$-cyclic triples, alternative form, and thresholds $\tau_k(n), \tau_c$
  (`arxiv.tex:81-139`).
- `EdgeSeesVertex`, `EdgeSeesTriangle`, `partCrossDegree`, `bipartiteMinDegree`: edge-triangle
  seeing and bipartite minimum cross-degree (`arxiv.tex:210-212, 595`).
- `LiteralFactorDensityCond`, `FactorDensityCond`, `LiteralFactorEdgeCond`, `FactorEdgeCond`:
  literal and repaired Section 4 triangle-factor conditions (`arxiv.tex:165-173, 609-613`).
- `IsExtremalGraph`, `IsBalancedPartite`, `RSet`, `deltaTri`, `R1Set`, `R2Set`, `TMin`:
  extremal set $EX(n, F)$, balanced $r$-partite hypergraphs, and Baber--Johnson--Talbot density
  regions (`arxiv.tex:60-66, 190-202`).

## Source correspondence

Corresponds to definitions in `arxiv.tex`:
- `arxiv.tex:60-66`: `IsExtremalGraph`, `hasDisjointTriangles_iff_isContained`
- `arxiv.tex:69-82`: `IsTripartiteWeight`, `weightedEdgeDensity`, `IsCyclicTriple`,
  `IsWeightedCyclic`, `bipartiteDensity`
- `arxiv.tex:89-139, 264-289`: `IsKNCyclic`, `IsKNCyclicPrime`, `tauKN`, `tauC`
- `arxiv.tex:162-175, 595-617`: `HasTriangleFactor`, `partCrossDegree`, `bipartiteMinDegree`,
  `LiteralFactorDensityCond`, `FactorDensityCond`, `LiteralFactorEdgeCond`, `FactorEdgeCond`
- `arxiv.tex:190-212`: `RSet`, `deltaTri`, `R1Set`, `R2Set`, `TMin`, `IsBalancedPartite`,
  `EdgeSeesVertex`, `EdgeSeesTriangle`
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section TrianglesAndFactors

variable {V : Type*}

/-- `G` contains `k` pairwise vertex-disjoint triangles. -/
def HasDisjointTriangles (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ 𝓣 : Finset (Finset V), 𝓣.card = k ∧ (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧
    (𝓣 : Set (Finset V)).Pairwise Disjoint

/-- Unfolding lemma for `HasDisjointTriangles`. -/
lemma hasDisjointTriangles_def (G : SimpleGraph V) (k : ℕ) :
    HasDisjointTriangles G k ↔
      ∃ 𝓣 : Finset (Finset V), 𝓣.card = k ∧ (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧
        (𝓣 : Set (Finset V)).Pairwise Disjoint := Iff.rfl

/-- `HasDisjointTriangles` in terms of an indexed family of `Fin k` disjoint `3`-cliques. -/
theorem hasDisjointTriangles_iff_fin (G : SimpleGraph V) (k : ℕ) :
    HasDisjointTriangles G k ↔
      ∃ T : Fin k → Finset V, (∀ i, G.IsNClique 3 (T i)) ∧
        Pairwise (fun i j ↦ Disjoint (T i) (T j)) := by
  classical
  constructor
  · rintro ⟨𝓣, hcard, hcl, hdisj⟩
    let e : Fin k ≃ 𝓣 := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨fun i ↦ (e i).1, fun i ↦ hcl _ (e i).2, fun i j hij ↦ ?_⟩
    exact hdisj (e i).2 (e j).2 (fun heq ↦ hij (e.injective (Subtype.ext heq)))
  · rintro ⟨T, hcl, hdisj⟩
    have hinj : Function.Injective T := fun i j hij ↦ by
      by_contra hne
      have hne3 : (T i).Nonempty := Finset.card_pos.mp (by rw [(hcl i).card_eq]; decide)
      rcases hne3 with ⟨v, hv⟩
      exact Finset.disjoint_left.mp (hdisj hne) hv (hij ▸ hv)
    refine ⟨Finset.univ.image T, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      exact hcl i
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases Finset.mem_image.mp hS₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨j, _, rfl⟩
      exact hdisj fun heq ↦ hne (heq ▸ rfl)

/-- Every graph has `0` vertex-disjoint triangles. -/
@[simp]
theorem hasDisjointTriangles_zero (G : SimpleGraph V) : HasDisjointTriangles G 0 :=
  ⟨∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩

/-- Monotonicity of `HasDisjointTriangles` in the count `k`. -/
theorem HasDisjointTriangles.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasDisjointTriangles G k₂) : HasDisjointTriangles G k₁ := by
  rcases (hasDisjointTriangles_iff_fin G k₂).mp h with ⟨T, hcl, hdisj⟩
  exact (hasDisjointTriangles_iff_fin G k₁).mpr ⟨fun i ↦ T (Fin.castLE hk i),
    fun i ↦ hcl _, fun i j hij ↦ hdisj (Fin.castLE_injective hk |>.ne hij)⟩

/-- Monotonicity of `HasDisjointTriangles` in the graph `G`. -/
theorem HasDisjointTriangles.mono_graph {G H : SimpleGraph V} {k : ℕ} (hGH : G ≤ H)
    (h : HasDisjointTriangles G k) : HasDisjointTriangles H k := by
  rcases h with ⟨𝓣, hcard, hcl, hdisj⟩
  exact ⟨𝓣, hcard, fun T hT ↦ (hcl T hT).mono hGH, hdisj⟩

/-- Existence of a single triangle is equivalent to `HasDisjointTriangles G 1`. -/
theorem hasDisjointTriangles_one_iff (G : SimpleGraph V) :
    HasDisjointTriangles G 1 ↔ ¬ G.CliqueFree 3 := by
  simp only [hasDisjointTriangles_def, SimpleGraph.CliqueFree, not_forall, not_not]
  constructor
  · rintro ⟨𝓣, hcard, hcl, _⟩
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < 𝓣.card)
    exact ⟨T, hcl T hT⟩
  · rintro ⟨T, hT⟩
    exact ⟨{T}, Finset.card_singleton T, fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ hT,
      by simp⟩

/-- A balanced tripartite graph on parts of size `n` contains a triangle-factor if it has `n`
pairwise vertex-disjoint triangles (`arxiv.tex:162`). -/
def HasTriangleFactor (G : SimpleGraph V) (n : ℕ) : Prop :=
  HasDisjointTriangles G n

/-- Unfolding lemma for `HasTriangleFactor`. -/
@[simp]
lemma hasTriangleFactor_iff (G : SimpleGraph V) (n : ℕ) :
    HasTriangleFactor G n ↔ HasDisjointTriangles G n := Iff.rfl

end TrianglesAndFactors

section WeightedTripartiteAndDensities

variable {V : Type*}

/-- A weighting `w : V → [0, 1]` on tripartite parts `A, B, C` whose part sums equal `1`
(`arxiv.tex:69`). -/
def IsTripartiteWeight (A B C : Finset V) (w : V → ℝ) : Prop :=
  (∀ v, w v ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ a ∈ A, w a = 1 ∧ ∑ b ∈ B, w b = 1 ∧ ∑ c ∈ C, w c = 1

/-- Unfolding lemma for `IsTripartiteWeight`. -/
lemma isTripartiteWeight_def (A B C : Finset V) (w : V → ℝ) :
    IsTripartiteWeight A B C w ↔
      (∀ v, 0 ≤ w v ∧ w v ≤ 1) ∧ ∑ a ∈ A, w a = 1 ∧ ∑ b ∈ B, w b = 1 ∧ ∑ c ∈ C, w c = 1 :=
  Iff.rfl

/-- Characterization of `IsTripartiteWeight`. -/
@[simp]
lemma isTripartiteWeight_iff (A B C : Finset V) (w : V → ℝ) :
    IsTripartiteWeight A B C w ↔
      (∀ v, 0 ≤ w v ∧ w v ≤ 1) ∧ ∑ a ∈ A, w a = 1 ∧ ∑ b ∈ B, w b = 1 ∧ ∑ c ∈ C, w c = 1 :=
  Iff.rfl

/-- Uniform vertex weighting `1 / |A|`, `1 / |B|`, `1 / |C|` on a tripartite graph
(`arxiv.tex:69`). -/
noncomputable def uniformTripartiteWeight [DecidableEq V] (A B C : Finset V) (v : V) : ℝ :=
  if v ∈ A then (1 : ℝ) / A.card
  else if v ∈ B then (1 : ℝ) / B.card
  else if v ∈ C then (1 : ℝ) / C.card
  else 0

/-- Unfolding lemma for `uniformTripartiteWeight`. -/
lemma uniformTripartiteWeight_def [DecidableEq V] (A B C : Finset V) (v : V) :
    uniformTripartiteWeight A B C v =
      if v ∈ A then (1 : ℝ) / A.card
      else if v ∈ B then (1 : ℝ) / B.card
      else if v ∈ C then (1 : ℝ) / C.card
      else 0 := by rfl

/-- Evaluation of `uniformTripartiteWeight` on `A`. -/
@[simp]
lemma uniformTripartiteWeight_mem_left [DecidableEq V] {A B C : Finset V} {v : V} (hv : v ∈ A) :
    uniformTripartiteWeight A B C v = (1 : ℝ) / A.card := by
  simp [uniformTripartiteWeight_def, hv]

/-- Evaluation of `uniformTripartiteWeight` on `B` when `Disjoint A B`. -/
@[simp]
lemma uniformTripartiteWeight_mem_mid [DecidableEq V] {A B C : Finset V}
    (hAB : Disjoint A B) {v : V} (hv : v ∈ B) :
    uniformTripartiteWeight A B C v = (1 : ℝ) / B.card := by
  have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
  simp [uniformTripartiteWeight_def, hvA, hv]

/-- Evaluation of `uniformTripartiteWeight` on `C` when `Disjoint A C` and `Disjoint B C`. -/
@[simp]
lemma uniformTripartiteWeight_mem_right [DecidableEq V] {A B C : Finset V}
    (hAC : Disjoint A C) (hBC : Disjoint B C) {v : V} (hv : v ∈ C) :
    uniformTripartiteWeight A B C v = (1 : ℝ) / C.card := by
  have hvA : v ∉ A := Finset.disjoint_right.mp hAC hv
  have hvB : v ∉ B := Finset.disjoint_right.mp hBC hv
  simp [uniformTripartiteWeight_def, hvA, hvB, hv]

/-- The uniform tripartite weight is a valid `IsTripartiteWeight` when `A, B, C` are pairwise
disjoint and nonempty. -/
theorem isTripartiteWeight_uniform [DecidableEq V] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    IsTripartiteWeight A B C (uniformTripartiteWeight A B C) := by
  refine ⟨fun v ↦ ?_, ?_, ?_, ?_⟩
  · dsimp [uniformTripartiteWeight]
    split_ifs
    · exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hA.card_pos) (by positivity)⟩
    · exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hB.card_pos) (by positivity)⟩
    · exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hC.card_pos) (by positivity)⟩
    · simp
  · rw [Finset.sum_congr rfl (fun a ha ↦ uniformTripartiteWeight_mem_left ha), Finset.sum_const,
      nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne')]
  · rw [Finset.sum_congr rfl (fun b hb ↦ uniformTripartiteWeight_mem_mid hAB hb), Finset.sum_const,
      nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hB.card_pos.ne')]
  · rw [Finset.sum_congr rfl (fun c hc ↦ uniformTripartiteWeight_mem_right hAC hBC hc),
      Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hC.card_pos.ne')]

/-- Weighted bipartite edge density `∑ a ∈ X, ∑ b ∈ Y, [G.Adj a b] * w a * w b`
(`arxiv.tex:69`). -/
def weightedEdgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (w : V → ℝ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then w x * w y else 0

/-- Unfolding lemma for `weightedEdgeDensity`. -/
lemma weightedEdgeDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (w : V → ℝ) :
    weightedEdgeDensity G X Y w = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then w x * w y else 0 := by rfl

/-- Symmetry of `weightedEdgeDensity` in `X` and `Y`. -/
lemma weightedEdgeDensity_comm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (w : V → ℝ) :
    weightedEdgeDensity G X Y w = weightedEdgeDensity G Y X w := by
  simp only [weightedEdgeDensity_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [G.adj_comm, mul_comm]

/-- For a uniform tripartite weight, `weightedEdgeDensity` agrees with `G.edgeDensity` on
`(A, B)`, `(A, C)`, and `(B, C)`. -/
theorem weightedEdgeDensity_uniform_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Finset V} (w : V → ℝ)
    (hwX : ∀ x ∈ X, w x = (1 : ℝ) / X.card) (hwY : ∀ y ∈ Y, w y = (1 : ℝ) / Y.card) :
    weightedEdgeDensity G X Y w = (G.edgeDensity X Y : ℝ) := by
  rw [weightedEdgeDensity_def, SimpleGraph.edgeDensity_def, SimpleGraph.interedges_def]
  push_cast
  have hsum :
      ∑ x ∈ X, ∑ y ∈ Y, (if G.Adj x y then w x * w y else 0) =
        ∑ p ∈ X ×ˢ Y, if G.Adj p.1 p.2 then (1 : ℝ) / (X.card * Y.card) else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    split_ifs
    · rw [hwX x hx, hwY y hy]
      ring
    · rfl
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- A triple `(α, β, γ)` is *cyclic* if `αβ + γ > 1`, `βγ + α > 1`, and `γα + β > 1`
(`arxiv.tex:73-76`). -/
def IsCyclicTriple (α β γ : ℝ) : Prop :=
  α * β + γ > 1 ∧ β * γ + α > 1 ∧ γ * α + β > 1

/-- Characterization of `IsCyclicTriple`. -/
@[simp]
lemma isCyclicTriple_iff (α β γ : ℝ) :
    IsCyclicTriple α β γ ↔ α * β + γ > 1 ∧ β * γ + α > 1 ∧ γ * α + β > 1 := Iff.rfl

/-- Symmetry of `IsCyclicTriple` under swapping the first two arguments. -/
lemma IsCyclicTriple.symm_ab {α β γ : ℝ} (h : IsCyclicTriple α β γ) :
    IsCyclicTriple β α γ :=
  ⟨by linarith [h.1], by linarith [h.2.2], by linarith [h.2.1]⟩

/-- Symmetry of `IsCyclicTriple` under swapping the last two arguments. -/
lemma IsCyclicTriple.symm_bc {α β γ : ℝ} (h : IsCyclicTriple α β γ) :
    IsCyclicTriple α γ β :=
  ⟨by linarith [h.2.2], by linarith [h.2.1], by linarith [h.1]⟩

/-- Monotonicity of `IsCyclicTriple` on `[0, ∞)^3`. -/
lemma IsCyclicTriple.mono {α α' β β' γ γ' : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hα : α ≤ α') (hβ : β ≤ β') (hγ : γ ≤ γ') (h : IsCyclicTriple α β γ) :
    IsCyclicTriple α' β' γ' := by
  have hβ'0 : 0 ≤ β' := hβ0.trans hβ
  have hγ'0 : 0 ≤ γ' := hγ0.trans hγ
  have hα'0 : 0 ≤ α' := hα0.trans hα
  exact ⟨by nlinarith [h.1], by nlinarith [h.2.1], by nlinarith [h.2.2]⟩

/-- A weighted tripartite graph `(G, A, B, C, w)` is *cyclic* if its three weighted bipartite
densities form a cyclic triple (`arxiv.tex:77`). -/
def IsWeightedCyclic (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
    (w : V → ℝ) : Prop :=
  IsCyclicTriple (weightedEdgeDensity G A B w) (weightedEdgeDensity G A C w)
    (weightedEdgeDensity G B C w)

/-- Unfolding lemma for `IsWeightedCyclic`. -/
@[simp]
lemma isWeightedCyclic_iff (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
    (w : V → ℝ) :
    IsWeightedCyclic G A B C w ↔
      IsCyclicTriple (weightedEdgeDensity G A B w) (weightedEdgeDensity G A C w)
        (weightedEdgeDensity G B C w) := Iff.rfl

/-- Bipartite density `d(G) := min (d(A, B), d(A, C), d(B, C))` of a tripartite graph
(`arxiv.tex:81`). -/
def bipartiteDensity (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) : ℝ :=
  min (G.edgeDensity A B : ℝ) (min (G.edgeDensity A C : ℝ) (G.edgeDensity B C : ℝ))

/-- Unfolding lemma for `bipartiteDensity`. -/
lemma bipartiteDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) :
    bipartiteDensity G A B C =
      min (G.edgeDensity A B : ℝ) (min (G.edgeDensity A C : ℝ) (G.edgeDensity B C : ℝ)) := by rfl

lemma bipartiteDensity_le_ab (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) :
    bipartiteDensity G A B C ≤ (G.edgeDensity A B : ℝ) := min_le_left _ _

lemma bipartiteDensity_le_ac (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) :
    bipartiteDensity G A B C ≤ (G.edgeDensity A C : ℝ) :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma bipartiteDensity_le_bc (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) :
    bipartiteDensity G A B C ≤ (G.edgeDensity B C : ℝ) :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma bipartiteDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) :
    0 ≤ bipartiteDensity G A B C := by
  simp only [bipartiteDensity_def, le_min_iff]
  exact ⟨by exact_mod_cast G.edgeDensity_nonneg A B,
    by exact_mod_cast G.edgeDensity_nonneg A C, by exact_mod_cast G.edgeDensity_nonneg B C⟩

lemma bipartiteDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) :
    bipartiteDensity G A B C ≤ 1 :=
  (bipartiteDensity_le_ab G A B C).trans (by exact_mod_cast G.edgeDensity_le_one A B)

/-- `(k, n)`-cyclic triple condition (`arxiv.tex:89-115`). -/
def IsKNCyclic (k n : ℕ) (α β γ : ℝ) : Prop :=
  (0 ≤ α ∧ α ≤ 1) ∧ (0 ≤ β ∧ β ≤ 1) ∧ (0 ≤ γ ∧ γ ≤ 1) ∧ 1 ≤ k ∧ k < n ∧
    β * (α - ((k - 1 : ℕ) : ℝ) / n) + γ > 1 ∧
    α * (β - ((k - 1 : ℕ) : ℝ) / n) + γ > 1 ∧
    γ * (α - ((k - 1 : ℕ) : ℝ) / n) + β > 1 ∧
    α * (γ - ((k - 1 : ℕ) : ℝ) / n) + β > 1 ∧
    γ * (β - ((k - 1 : ℕ) : ℝ) / n) + α > 1 ∧
    β * (γ - ((k - 1 : ℕ) : ℝ) / n) + α > 1

/-- Characterization of `IsKNCyclic`. -/
@[simp]
lemma isKNCyclic_iff (k n : ℕ) (α β γ : ℝ) :
    IsKNCyclic k n α β γ ↔
      (0 ≤ α ∧ α ≤ 1) ∧ (0 ≤ β ∧ β ≤ 1) ∧ (0 ≤ γ ∧ γ ≤ 1) ∧ 1 ≤ k ∧ k < n ∧
        β * (α - ((k - 1 : ℕ) : ℝ) / n) + γ > 1 ∧
        α * (β - ((k - 1 : ℕ) : ℝ) / n) + γ > 1 ∧
        γ * (α - ((k - 1 : ℕ) : ℝ) / n) + β > 1 ∧
        α * (γ - ((k - 1 : ℕ) : ℝ) / n) + β > 1 ∧
        γ * (β - ((k - 1 : ℕ) : ℝ) / n) + α > 1 ∧
        β * (γ - ((k - 1 : ℕ) : ℝ) / n) + α > 1 := Iff.rfl

/-- Alternative form `Eq. (6)`--`Eq. (8)` of `(k, n)`-cyclic triples (`arxiv.tex:264-289`). -/
def IsKNCyclicPrime (k n : ℕ) (α β γ : ℝ) : Prop :=
  (0 ≤ α ∧ α ≤ 1) ∧ (0 ≤ β ∧ β ≤ 1) ∧ (0 ≤ γ ∧ γ ≤ 1) ∧ 1 ≤ k ∧ k < n ∧
    β * ((α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
      (γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
    α * ((β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
      (γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
    γ * ((α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
      (β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
    α * ((γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
      (β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
    γ * ((β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
      (α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
    β * ((γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
      (α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1

/-- Characterization of `IsKNCyclicPrime`. -/
@[simp]
lemma isKNCyclicPrime_iff (k n : ℕ) (α β γ : ℝ) :
    IsKNCyclicPrime k n α β γ ↔
      (0 ≤ α ∧ α ≤ 1) ∧ (0 ≤ β ∧ β ≤ 1) ∧ (0 ≤ γ ∧ γ ≤ 1) ∧ 1 ≤ k ∧ k < n ∧
        β * ((α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
          (γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
        α * ((β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
          (γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
        γ * ((α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
          (β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
        α * ((γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
          (β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
        γ * ((β * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
          (α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 ∧
        β * ((γ * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ))) +
          (α * n - ((k - 1 : ℕ) : ℝ)) / (n - ((k - 1 : ℕ) : ℝ)) > 1 := Iff.rfl

/-- Positive root `τ_k(n)` of `n x^2 + (n + 1 - k) x - n = 0` (`arxiv.tex:134`). -/
noncomputable def tauKN (k n : ℕ) : ℝ :=
  (-((n : ℝ) + 1 - (k : ℝ)) + √(((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2)) /
    (2 * (n : ℝ))

/-- Unfolding lemma for `tauKN`. -/
lemma tauKN_def (k n : ℕ) :
    tauKN k n =
      (-((n : ℝ) + 1 - (k : ℝ)) + √(((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2)) /
        (2 * (n : ℝ)) := by rfl

/-- `tauKN k n` is strictly positive whenever `0 < n`. -/
theorem tauKN_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < tauKN k n := by
  rw [tauKN_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ((n : ℝ) + 1 - (k : ℝ)) ^ 2 < ((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2 := by
    nlinarith
  have hsqrt : |((n : ℝ) + 1 - (k : ℝ))| < √(((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hle : (n : ℝ) + 1 - (k : ℝ) ≤ |((n : ℝ) + 1 - (k : ℝ))| := le_abs_self _
  exact div_pos (by linarith) (by positivity)

/-- `tauKN k n` satisfies `n x^2 + (n + 1 - k) x - n = 0` for `0 < n`. -/
theorem tauKN_root (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (tauKN k n) ^ 2 + ((n : ℝ) + 1 - (k : ℝ)) * tauKN k n - (n : ℝ) = 0 := by
  rw [tauKN_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set s := √(((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2)
  have hsq : s ^ 2 = ((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  change (n : ℝ) * ((-((n : ℝ) + 1 - (k : ℝ)) + s) / (2 * (n : ℝ))) ^ 2 +
    ((n : ℝ) + 1 - (k : ℝ)) * ((-((n : ℝ) + 1 - (k : ℝ)) + s) / (2 * (n : ℝ))) - (n : ℝ) = 0
  field_simp [hn0]
  linear_combination hsq

/-- For `k ≤ n` (`0 < n`), `tauKN k n < 1`. -/
theorem tauKN_lt_one {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) : tauKN k n < 1 := by
  have hroot := tauKN_root k hn
  have hpos := tauKN_pos k hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  by_contra! hge
  have hsq : 1 ≤ (tauKN k n) ^ 2 := by nlinarith
  have hpoly : 0 < (n : ℝ) * (tauKN k n) ^ 2 + ((n : ℝ) + 1 - (k : ℝ)) * tauKN k n - (n : ℝ) := by
    nlinarith
  linarith

/-- Limiting threshold `τ_c = (1 / 2) * (c + √((1 - c)^2 + 4) - 1)` (`arxiv.tex:139`). -/
noncomputable def tauC (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (c + √((1 - c) ^ 2 + 4) - 1)

/-- Unfolding lemma for `tauC`. -/
lemma tauC_def (c : ℝ) :
    tauC c = (1 / 2 : ℝ) * (c + √((1 - c) ^ 2 + 4) - 1) := by rfl

end WeightedTripartiteAndDensities

section SeeingDegreesAndFactorConditions

variable {V : Type*}

/-- Edge `uv` *sees* vertex `x` if `G.Adj u v`, `G.Adj u x`, and `G.Adj v x` (`arxiv.tex:210`). -/
def EdgeSeesVertex (G : SimpleGraph V) (u v x : V) : Prop :=
  G.Adj u v ∧ G.Adj u x ∧ G.Adj v x

/-- Characterization of `EdgeSeesVertex`. -/
@[simp]
lemma edgeSeesVertex_iff (G : SimpleGraph V) (u v x : V) :
    EdgeSeesVertex G u v x ↔ G.Adj u v ∧ G.Adj u x ∧ G.Adj v x := Iff.rfl

/-- Symmetry of `EdgeSeesVertex` in `u` and `v`. -/
lemma EdgeSeesVertex.symm {G : SimpleGraph V} {u v x : V} (h : EdgeSeesVertex G u v x) :
    EdgeSeesVertex G v u x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Edge `uv` *sees* a triangle `T` if it sees some vertex `x ∈ T` (`arxiv.tex:211-212`). -/
def EdgeSeesTriangle (G : SimpleGraph V) (u v : V) (T : Finset V) : Prop :=
  ∃ x ∈ T, EdgeSeesVertex G u v x

/-- Characterization of `EdgeSeesTriangle`. -/
@[simp]
lemma edgeSeesTriangle_iff (G : SimpleGraph V) (u v : V) (T : Finset V) :
    EdgeSeesTriangle G u v T ↔ ∃ x ∈ T, G.Adj u v ∧ G.Adj u x ∧ G.Adj v x := Iff.rfl

/-- Degree `d_{ij}(x)` of vertex `x` inside the induced bipartite graph `G[V_i, V_j]`
(`arxiv.tex:595`). -/
def partCrossDegree (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (V₁ V₂ : Finset V) (x : V) : ℕ :=
  if x ∈ V₁ then G.crossDegree V₂ x else if x ∈ V₂ then G.crossDegree V₁ x else 0

/-- Unfolding lemma for `partCrossDegree`. -/
lemma partCrossDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (V₁ V₂ : Finset V) (x : V) :
    partCrossDegree G V₁ V₂ x =
      if x ∈ V₁ then G.crossDegree V₂ x else if x ∈ V₂ then G.crossDegree V₁ x else 0 := by rfl

@[simp]
lemma partCrossDegree_left (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {V₁ V₂ : Finset V} {x : V} (hx : x ∈ V₁) :
    partCrossDegree G V₁ V₂ x = G.crossDegree V₂ x := by
  rw [partCrossDegree_def]
  split_ifs
  rfl

@[simp]
lemma partCrossDegree_right (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {V₁ V₂ : Finset V} (hd : Disjoint V₁ V₂) {x : V} (hx : x ∈ V₂) :
    partCrossDegree G V₁ V₂ x = G.crossDegree V₁ x := by
  have hx1 : x ∉ V₁ := Finset.disjoint_right.mp hd hx
  rw [partCrossDegree_def]
  split_ifs
  rfl

/-- Minimum bipartite degree `δ(G[V₁, V₂]) := min_{v ∈ V₁ ∪ V₂} d_{12}(v)` (`arxiv.tex:595`). -/
def bipartiteMinDegree (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (V₁ V₂ : Finset V) : ℕ :=
  if h : (V₁ ∪ V₂).Nonempty then
    ((V₁ ∪ V₂).image (partCrossDegree G V₁ V₂)).min' (Finset.image_nonempty.mpr h)
  else 0

/-- Unfolding lemma for `bipartiteMinDegree`. -/
lemma bipartiteMinDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (V₁ V₂ : Finset V) :
    bipartiteMinDegree G V₁ V₂ =
      if h : (V₁ ∪ V₂).Nonempty then
        ((V₁ ∪ V₂).image (partCrossDegree G V₁ V₂)).min' (Finset.image_nonempty.mpr h)
      else 0 := by rfl

/-- When `V₁ ∪ V₂` is nonempty, `k ≤ bipartiteMinDegree G V₁ V₂` iff every `v ∈ V₁ ∪ V₂` has
`k ≤ partCrossDegree G V₁ V₂ v`. -/
theorem le_bipartiteMinDegree_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {V₁ V₂ : Finset V} (hne : (V₁ ∪ V₂).Nonempty) (k : ℕ) :
    k ≤ bipartiteMinDegree G V₁ V₂ ↔ ∀ v ∈ V₁ ∪ V₂, k ≤ partCrossDegree G V₁ V₂ v := by
  simp only [bipartiteMinDegree_def, hne, dite_true, Finset.le_min'_iff, Finset.mem_image]
  exact ⟨fun h v hv ↦ h (partCrossDegree G V₁ V₂ v) ⟨v, hv, rfl⟩,
    fun h _ ⟨v, hv, heq⟩ ↦ heq ▸ h v hv⟩

/-- Literal inequalities `Eq. (16)` from Section 4 (`arxiv.tex:609-613`). -/
def LiteralFactorDensityCond (n : ℕ) (α β γ : ℝ) : Prop :=
  (α * n - (n - 1 : ℝ)) * (β * n - (n - 1 : ℝ)) + γ > 1 ∧
  (α * n - (n - 1 : ℝ)) * (γ * n - (n - 1 : ℝ)) + β > 1 ∧
  (β * n - (n - 1 : ℝ)) * (γ * n - (n - 1 : ℝ)) + α > 1

/-- Characterization of `LiteralFactorDensityCond`. -/
@[simp]
lemma literalFactorDensityCond_iff (n : ℕ) (α β γ : ℝ) :
    LiteralFactorDensityCond n α β γ ↔
      (α * n - (n - 1 : ℝ)) * (β * n - (n - 1 : ℝ)) + γ > 1 ∧
      (α * n - (n - 1 : ℝ)) * (γ * n - (n - 1 : ℝ)) + β > 1 ∧
      (β * n - (n - 1 : ℝ)) * (γ * n - (n - 1 : ℝ)) + α > 1 := Iff.rfl

/-- Repaired Section 4 triangle-factor density condition adding `1 - 1 / n ≤ α, β, γ` so that
every factor `ρ * n - (n - 1)` is nonnegative (`arxiv.tex:609-620`). -/
def FactorDensityCond (n : ℕ) (α β γ : ℝ) : Prop :=
  LiteralFactorDensityCond n α β γ ∧
    1 - 1 / (n : ℝ) ≤ α ∧ 1 - 1 / (n : ℝ) ≤ β ∧ 1 - 1 / (n : ℝ) ≤ γ

/-- Characterization of `FactorDensityCond`. -/
@[simp]
lemma factorDensityCond_iff (n : ℕ) (α β γ : ℝ) :
    FactorDensityCond n α β γ ↔
      LiteralFactorDensityCond n α β γ ∧
        1 - 1 / (n : ℝ) ≤ α ∧ 1 - 1 / (n : ℝ) ≤ β ∧ 1 - 1 / (n : ℝ) ≤ γ := Iff.rfl

/-- Literal inequalities `Eq. (5)` from `Theorem 1.5` (`arxiv.tex:168-170`). -/
def LiteralFactorEdgeCond (n : ℕ) (α' β' γ' δa δb δc : ℝ) : Prop :=
  α' * β' * (n : ℝ) ^ (δa + δb - 1) + γ' * (n : ℝ) ^ (δc - 1) > 1 ∧
  γ' * β' * (n : ℝ) ^ (δc + δb - 1) + α' * (n : ℝ) ^ (δa - 1) > 1 ∧
  α' * γ' * (n : ℝ) ^ (δa + δc - 1) + β' * (n : ℝ) ^ (δb - 1) > 1

/-- Characterization of `LiteralFactorEdgeCond`. -/
@[simp]
lemma literalFactorEdgeCond_iff (n : ℕ) (α' β' γ' δa δb δc : ℝ) :
    LiteralFactorEdgeCond n α' β' γ' δa δb δc ↔
      α' * β' * (n : ℝ) ^ (δa + δb - 1) + γ' * (n : ℝ) ^ (δc - 1) > 1 ∧
      γ' * β' * (n : ℝ) ^ (δc + δb - 1) + α' * (n : ℝ) ^ (δa - 1) > 1 ∧
      α' * γ' * (n : ℝ) ^ (δa + δc - 1) + β' * (n : ℝ) ^ (δb - 1) > 1 := Iff.rfl

/-- Repaired `Theorem 1.5` edge-number hypothesis adding `0 ≤ α', β', γ'` (`arxiv.tex:164-173`). -/
def FactorEdgeCond (n : ℕ) (α' β' γ' δa δb δc : ℝ) : Prop :=
  LiteralFactorEdgeCond n α' β' γ' δa δb δc ∧ 0 ≤ α' ∧ 0 ≤ β' ∧ 0 ≤ γ'

/-- Characterization of `FactorEdgeCond`. -/
@[simp]
lemma factorEdgeCond_iff (n : ℕ) (α' β' γ' δa δb δc : ℝ) :
    FactorEdgeCond n α' β' γ' δa δb δc ↔
      LiteralFactorEdgeCond n α' β' γ' δa δb δc ∧ 0 ≤ α' ∧ 0 ≤ β' ∧ 0 ≤ γ' := Iff.rfl

end SeeingDegreesAndFactorConditions

section BackgroundCarriers

/-- `G` contains `k` vertex-disjoint triangles iff `SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 3)`
is contained in `G`. -/
theorem hasDisjointTriangles_iff_isContained {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    HasDisjointTriangles G k ↔
      (SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 3)).IsContained G := by
  classical
  rw [hasDisjointTriangles_iff_fin]
  constructor
  · rintro ⟨T, hcl, hdisj⟩
    have hex : ∀ i : Fin k, ∃ f : Fin 3 → V, Function.Injective f ∧ Finset.univ.image f = T i :=
      fun i ↦ by
        obtain ⟨hclique, hcard⟩ := hcl i
        have hfin : Fintype.card (T i) = 3 := by simp [hcard]
        let eqv := (Fintype.equivFinOfCardEq hfin).symm
        refine ⟨fun a ↦ (eqv a).1, fun a b hab ↦ eqv.injective (Subtype.ext hab), ?_⟩
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (eqv a).2, fun hv ↦ ⟨eqv.symm ⟨v, hv⟩, by simp⟩⟩
    choose f hfinj hfimg using hex
    refine ⟨⟨⟨fun x ↦ f x.1 x.2, @fun x y hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
    · rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
      rw [SimpleGraph.cliqueUnion_adj] at hxy
      rcases hxy with ⟨hne, hi⟩
      dsimp only at hi
      subst hi
      have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
      exact (hcl i).1 (hfimg i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
        (hfimg i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)) ((hfinj i).ne hab)
    · rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
      change f i a = f j b at hxy
      rcases eq_or_ne i j with rfl | hne
      · have hab : a = b := hfinj i hxy
        subst hab; rfl
      · have ha : f i a ∈ T i := hfimg i ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hb : f j b ∈ T j := hfimg j ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact False.elim (Finset.disjoint_left.mp (hdisj hne) ha (hxy ▸ hb))
  · rintro ⟨f⟩
    refine ⟨fun i ↦ Finset.univ.image (fun a : Fin 3 ↦ f ⟨i, a⟩), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine ⟨fun x hx y hy hne ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun heq ↦ hne (heq ▸ rfl)
        exact f.toHom.map_rel (SimpleGraph.cliqueUnion_adj_mk_self.mpr hab)
      · rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          have heq := f.injective' h; cases heq; rfl), Finset.card_univ, Fintype.card_fin]
    · dsimp only
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨b, _, hb⟩
      exact hij (congrArg Sigma.fst (f.injective' hb.symm))

/-- `G ∈ EX(n, F)`: `G` on `Fin n` is `F`-free with `extremalNumber n F` edges
(`arxiv.tex:60`). -/
def IsExtremalGraph (n : ℕ) {W : Type*} (F : SimpleGraph W) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  G.IsExtremal F.Free

/-- Characterization of `IsExtremalGraph` via `SimpleGraph.isExtremal_free_iff`. -/
@[simp]
lemma isExtremalGraph_iff (n : ℕ) {W : Type*} (F : SimpleGraph W) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsExtremalGraph n F G ↔ F.Free G ∧ G.edgeFinset.card = SimpleGraph.extremalNumber n F := by
  simpa [IsExtremalGraph] using (SimpleGraph.isExtremal_free_iff (G := G) (H := F))

/-- An `n`-balanced `r`-partite `r`-uniform hypergraph `H` (`arxiv.tex:202`): `V(H)` partitions into
`r` pairwise disjoint parts `P i` of size `n` such that every hyperedge meets each `P i`
uniquely. -/
def IsBalancedPartite {V : Type*} (H : Hypergraph V) (r n : ℕ) : Prop :=
  ∃ P : Fin r → Finset V, Pairwise (Function.onFun Disjoint P) ∧
    (⋃ i : Fin r, (P i : Set V)) = H.vertexSet ∧ (∀ i, (P i).card = n) ∧
    ∀ e ∈ H.edgeSet, ∀ i : Fin r, ∃! v ∈ e, v ∈ (P i : Set V)

/-- Unfolding lemma for `IsBalancedPartite`. -/
lemma isBalancedPartite_def {V : Type*} (H : Hypergraph V) (r n : ℕ) :
    IsBalancedPartite H r n ↔
      ∃ P : Fin r → Finset V, Pairwise (Function.onFun Disjoint P) ∧
        (⋃ i : Fin r, (P i : Set V)) = H.vertexSet ∧ (∀ i, (P i).card = n) ∧
        ∀ e ∈ H.edgeSet, ∀ i : Fin r, ∃! v ∈ e, v ∈ (P i : Set V) := Iff.rfl

/-- Every `n`-balanced `r`-partite hypergraph satisfies `Hypergraph.IsPartite H r`. -/
theorem IsBalancedPartite.isPartite {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hb : IsBalancedPartite H r n) : H.IsPartite r := by
  rcases hb with ⟨P, hdisj, hunion, _, hedges⟩
  exact ⟨fun i ↦ (P i : Set V), fun i j hij ↦ Finset.disjoint_coe.mpr (hdisj hij),
    hunion, hedges⟩

/-- Every `n`-balanced `r`-partite hypergraph has finite vertex set and edge set. -/
theorem IsBalancedPartite.finite_vertexSet {V : Type*} {H : Hypergraph V} {r n : ℕ}
    (hb : IsBalancedPartite H r n) : H.vertexSet.Finite := by
  rcases hb with ⟨P, _, hunion, _, _⟩
  rw [← hunion]
  exact Set.finite_iUnion fun i ↦ (P i).finite_toSet

/-- Baber--Johnson--Talbot cyclic region `R` (`arxiv.tex:190`). -/
def RSet : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    IsCyclicTriple p.1 p.2.1 p.2.2}

/-- Characterization of membership in `RSet`. -/
@[simp]
lemma mem_rSet_iff (α β γ : ℝ) :
    (α, β, γ) ∈ RSet ↔
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ IsCyclicTriple α β γ := by
  simp only [RSet, Set.mem_ofPred_eq, Set.mem_Icc, and_assoc]

/-- Discriminant polynomial `Δ(α, β, γ)` (`arxiv.tex:190`). -/
def deltaTri (α β γ : ℝ) : ℝ :=
  α ^ 2 + β ^ 2 + γ ^ 2 - 2 * α * β - 2 * α * γ - 2 * β * γ + 4 * α * β * γ

/-- Unfolding lemma for `deltaTri`. -/
lemma deltaTri_def (α β γ : ℝ) :
    deltaTri α β γ =
      α ^ 2 + β ^ 2 + γ ^ 2 - 2 * α * β - 2 * α * γ - 2 * β * γ + 4 * α * β * γ := by rfl

/-- Region `R₁ = {p ∈ R | 0 ≤ Δ(p)}` (`arxiv.tex:191`). -/
def R1Set : Set (ℝ × ℝ × ℝ) :=
  {p ∈ RSet | 0 ≤ deltaTri p.1 p.2.1 p.2.2}

/-- Characterization of membership in `R1Set`. -/
@[simp]
lemma mem_r1Set_iff (α β γ : ℝ) :
    (α, β, γ) ∈ R1Set ↔ (α, β, γ) ∈ RSet ∧ 0 ≤ deltaTri α β γ := Iff.rfl

/-- Region `R₂ = R \ R₁` (`arxiv.tex:191`). -/
def R2Set : Set (ℝ × ℝ × ℝ) := RSet \ R1Set

/-- Characterization of membership in `R2Set`. -/
@[simp]
lemma mem_r2Set_iff (α β γ : ℝ) :
    (α, β, γ) ∈ R2Set ↔ (α, β, γ) ∈ RSet ∧ deltaTri α β γ < 0 := by
  simp only [R2Set, Set.mem_sdiff, mem_r1Set_iff, not_and, not_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- Finite-order normalized triangle counts `t(G) / n^3` for balanced tripartite graphs on
`Fin (3 * n)` whose bipartite edge densities are at least `(α, β, γ)`. -/
noncomputable def tripartiteTriangleDensitiesAt (n : ℕ) (α β γ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (G : SimpleGraph (Fin (3 * n))) (_ : DecidableRel G.Adj)
    (A B C : Finset (Fin (3 * n))),
    G.IsTripartiteWith A B C ∧ A.card = n ∧ B.card = n ∧ C.card = n ∧
    α ≤ (G.edgeDensity A B : ℝ) ∧ β ≤ (G.edgeDensity A C : ℝ) ∧ γ ≤ (G.edgeDensity B C : ℝ) ∧
    r = ((G.cliqueFinset 3).card : ℝ) / ((n : ℝ) ^ 3)}

/-- Characterization of membership in `tripartiteTriangleDensitiesAt`. -/
@[simp]
lemma mem_tripartiteTriangleDensitiesAt_iff (n : ℕ) (α β γ r : ℝ) :
    r ∈ tripartiteTriangleDensitiesAt n α β γ ↔
      ∃ (G : SimpleGraph (Fin (3 * n))) (_ : DecidableRel G.Adj)
        (A B C : Finset (Fin (3 * n))),
        G.IsTripartiteWith A B C ∧ A.card = n ∧ B.card = n ∧ C.card = n ∧
        α ≤ (G.edgeDensity A B : ℝ) ∧ β ≤ (G.edgeDensity A C : ℝ) ∧
        γ ≤ (G.edgeDensity B C : ℝ) ∧
        r = ((G.cliqueFinset 3).card : ℝ) / ((n : ℝ) ^ 3) :=
  Iff.rfl

/-- Asymptotic minimum triangle density `T_min(α, β, γ)` (`arxiv.tex:193`). -/
noncomputable def TMin (α β γ : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ sInf (tripartiteTriangleDensitiesAt n α β γ)) Filter.atTop

/-- Unfolding lemma for `TMin`. -/
lemma tMin_def (α β γ : ℝ) :
    TMin α β γ =
      Filter.liminf (fun n : ℕ ↦ sInf (tripartiteTriangleDensitiesAt n α β γ)) Filter.atTop := by
  rfl

end BackgroundCarriers

end Papers.arxiv_2503_05218
