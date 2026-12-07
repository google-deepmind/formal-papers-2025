module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2509_00913.UniversalSpectralBounds

import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section VI: Sparsity vs. Maximum Degree, Edge Spawning, and Conjecture 1

This module formalizes Section VI of Shetty et al., *"Do quantum linear solvers offer advantage for
networks-based system of linear equations?"* (`arXiv:2509.00913v4`), under standard Lean axioms:
1. The degree–sparsity identity $s(L(G)) = d_{\max}(G) + 1$ (`main.tex:863`).
2. The Cheeger boundary cut bound relating edge cuts $|\partial_G S|$ to algebraic connectivity
   `G.algebraicConnectivity`, together with structural criteria for slow degree growth and edge
   spawning.
3. Canonical `Prop` predicates `HasSlowDegreeGrowth`, `HasEdgeSpawning`, and the Section VI
   conjecture `EdgeSpawningConjecture` (Conjecture 1, `main.tex:878-884`).
4. Section VI illustrations (`main.tex:859, 886`, Fig. 6 and Fig. S.12(m)) for modified
   Margulis–Gabber–Galil graphs, binary hypercubes, and complete graphs (lattice and repetitive-unit
   illustrations live in `SectionVILatticeEdgeSpawning` and `SectionVIRepetitiveUnits`).

## Main declarations

* `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_eq_maxDegree_add_one`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_eq_ite_maxDegree`:
  degree–sparsity identities $s(L(G)) = d_{\max}(G) + 1$.
* `Papers.arxiv_2509_00913.card_edgeBoundaryFinset_ge_of_algebraicConnectivity`:
  Cheeger cut lower bound $a(G) |S| |S^c| / |V| \le |\partial_G S|$.
* `Papers.arxiv_2509_00913.HasSlowDegreeGrowth`,
  `Papers.arxiv_2509_00913.HasEdgeSpawning`,
  `Papers.arxiv_2509_00913.EdgeSpawningConjecture`:
  Section VI Conjecture 1 (`Prop` formulation).
* `Papers.arxiv_2509_00913.modifiedMggGraph_slowDegree_and_edgeSpawning`,
  `Papers.arxiv_2509_00913.hypercube_slowDegree_and_edgeSpawning`,
  `Papers.arxiv_2509_00913.completeGraph_edgeSpawning_not_slowDegree`:
  Section VI classifications for diffuse expanders, hypercubes, and complete graphs.

## Source correspondence

* Section VI (`main.tex:827-889`), Conjecture 1, and Figures 6 and S.12(m).

## Formalization notes

None.
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Degree–Sparsity Identity and Cheeger Edge-Boundary Cut Bound -/

section DegreeSparsityAndCheeger

/-- For any nonempty simple graph `G ≠ ⊥`, `matrixSparsity (G.lapMatrix ℝ) = G.maxDegree + 1`
(`main.tex:863`). -/
theorem matrixSparsity_lapMatrix_eq_maxDegree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    matrixSparsity (G.lapMatrix ℝ) = G.maxDegree + 1 := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra h
    push Not at h
    exact hG (SimpleGraph.ext
      (funext₂ fun u v ↦ propext ⟨fun hadj ↦ (h u v hadj).elim, False.elim⟩))
  obtain ⟨u₀, _, _⟩ := hex
  have _ : Nonempty V := ⟨u₀⟩
  rw [matrixSparsity_lapMatrix_simpleGraph_of_ne_bot G hG]
  congr 1
  refine le_antisymm (Finset.sup_le fun v _ ↦ G.degree_le_maxDegree v) ?_
  obtain ⟨v_max, hv_max⟩ := G.exists_maximal_degree_vertex
  rw [hv_max]
  exact Finset.le_sup (f := fun v : V ↦ G.degree v) (Finset.mem_univ v_max)

/-- Exact Laplacian sparsity formula in terms of `G.maxDegree` across all finite simple graphs:
`0` for `⊥` and `G.maxDegree + 1` otherwise. -/
theorem matrixSparsity_lapMatrix_eq_ite_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Decidable (G = ⊥)] :
    matrixSparsity (G.lapMatrix ℝ) = if G = ⊥ then 0 else G.maxDegree + 1 := by
  by_cases hG : G = ⊥
  · simp only [hG, ↓reduceIte]
    subst hG
    convert matrixSparsity_lapMatrix_bot (V := V)
  · simp only [hG, ↓reduceIte, matrixSparsity_lapMatrix_eq_maxDegree_add_one G hG]

/-- **Cheeger edge-boundary lower bound**: for any vertex subset `S : Finset V`,
`G.algebraicConnectivity * |S| * |Sᶜ| / |V| ≤ |G.edgeBoundaryFinset S|`. -/
theorem card_edgeBoundaryFinset_ge_of_algebraicConnectivity {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.algebraicConnectivity * (S.card : ℝ) * (Sᶜ.card : ℝ) / (Fintype.card V : ℝ) ≤
      (G.edgeBoundaryFinset S).card := by
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    exact Nat.cast_nonneg _
  by_cases hSc : Sᶜ.card = 0
  · rw [hSc, Nat.cast_zero, mul_zero, zero_div]
    exact Nat.cast_nonneg _
  let N : ℝ := Fintype.card V
  have hcard_sum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hN_pos : 0 < N := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hNS : (S.card : ℝ) + (Sᶜ.card : ℝ) = N := by
    change (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card V : ℝ)
    exact_mod_cast hcard_sum
  let u : V → ℝ := fun x ↦ if x ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ)
  have hu0 : ∑ x : V, u x = 0 := by
    rw [← Finset.sum_add_sum_compl S u]
    have h1 : ∑ x ∈ S, u x = (S.card : ℝ) * (Sᶜ.card : ℝ) := by
      calc ∑ x ∈ S, u x = ∑ _x ∈ S, (Sᶜ.card : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by simp only [u, hx, ↓reduceIte]
        _ = (S.card : ℝ) * (Sᶜ.card : ℝ) := by simp
    have h2 : ∑ x ∈ Sᶜ, u x = (Sᶜ.card : ℝ) * (-(S.card : ℝ)) := by
      calc ∑ x ∈ Sᶜ, u x = ∑ _x ∈ Sᶜ, (-(S.card : ℝ)) :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp only [u, Finset.mem_compl.mp hx, ↓reduceIte]
        _ = (Sᶜ.card : ℝ) * (-(S.card : ℝ)) := by simp
    rw [h1, h2]; ring
  have hu2 : ∑ x : V, u x ^ 2 = (S.card : ℝ) * (Sᶜ.card : ℝ) * N := by
    rw [← Finset.sum_add_sum_compl S (fun x ↦ u x ^ 2)]
    have h1 : ∑ x ∈ S, u x ^ 2 = (S.card : ℝ) * (Sᶜ.card : ℝ) ^ 2 := by
      calc ∑ x ∈ S, u x ^ 2 = ∑ _x ∈ S, (Sᶜ.card : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by simp only [u, hx, ↓reduceIte]
        _ = (S.card : ℝ) * (Sᶜ.card : ℝ) ^ 2 := by simp
    have h2 : ∑ x ∈ Sᶜ, u x ^ 2 = (Sᶜ.card : ℝ) * (S.card : ℝ) ^ 2 := by
      calc ∑ x ∈ Sᶜ, u x ^ 2 = ∑ _x ∈ Sᶜ, (S.card : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp only [u, Finset.mem_compl.mp hx, ↓reduceIte, neg_sq]
        _ = (Sᶜ.card : ℝ) * (S.card : ℝ) ^ 2 := by simp
    rw [h1, h2, ← hNS]; ring
  have hx_S : ∀ x ∈ S,
      (∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
        ((G.neighborFinset x \ S).card : ℝ) * N ^ 2 := fun x hx ↦ by
    have hcongr : (∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
        ∑ y : V, if y ∈ G.neighborFinset x \ S then N ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hadj : G.Adj x y <;> by_cases hy : y ∈ S
      · have hmem : y ∉ G.neighborFinset x \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
        simp only [hadj, hmem, ↓reduceIte, u, hx, hy, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · have hmem : y ∈ G.neighborFinset x \ S :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hadj, hy⟩
        simp only [hadj, hmem, ↓reduceIte, u, hx, hy]
        rw [← hNS]; ring
      · have hmem : y ∉ G.neighborFinset x \ S := fun h ↦
          hadj ((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp h).1)
        simp only [hadj, hmem, ↓reduceIte]
      · have hmem : y ∉ G.neighborFinset x \ S := fun h ↦
          hadj ((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp h).1)
        simp only [hadj, hmem, ↓reduceIte]
    rw [hcongr]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hx_Sc : ∀ x ∈ Sᶜ,
      (∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
        ((G.neighborFinset x \ Sᶜ).card : ℝ) * N ^ 2 := fun x hx ↦ by
    have hx' : x ∉ S := Finset.mem_compl.mp hx
    have hcongr : (∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
        ∑ y : V, if y ∈ G.neighborFinset x \ Sᶜ then N ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hadj : G.Adj x y <;> by_cases hy : y ∈ S
      · have hmem : y ∈ G.neighborFinset x \ Sᶜ := Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset x y).mpr hadj, fun hc ↦ (Finset.mem_compl.mp hc) hy⟩
        simp only [hadj, hmem, ↓reduceIte, u, hx', hy]
        rw [← hNS]; ring
      · have hmem : y ∉ G.neighborFinset x \ Sᶜ := fun h ↦
          (Finset.mem_sdiff.mp h).2 (Finset.mem_compl.mpr hy)
        simp only [hadj, hmem, ↓reduceIte, u, hx', hy, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · have hmem : y ∉ G.neighborFinset x \ Sᶜ := fun h ↦
          hadj ((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp h).1)
        simp only [hadj, hmem, ↓reduceIte]
      · have hmem : y ∉ G.neighborFinset x \ Sᶜ := fun h ↦
          hadj ((G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp h).1)
        simp only [hadj, hmem, ↓reduceIte]
    rw [hcongr]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hsum_all :
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (if G.Adj x y then (u x - u y) ^ 2 else 0) =
        ((G.edgeBoundaryFinset S).card : ℝ) * N ^ 2 := by
    rw [← Finset.sum_add_sum_compl S
      (fun x ↦ ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0)]
    rw [Finset.sum_congr rfl hx_S, Finset.sum_congr rfl hx_Sc, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_sum,
      ← G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S,
      ← G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff Sᶜ,
      G.edgeBoundaryFinset_compl S]
    ring
  have hray := G.algebraicConnectivity_mul_sum_sq_le hu0
  rw [hu2, hsum_all] at hray
  rw [div_le_iff₀ hN_pos]
  have hmul : G.algebraicConnectivity * (S.card : ℝ) * (Sᶜ.card : ℝ) * N ≤
      ((G.edgeBoundaryFinset S).card : ℝ) * N * N := by
    linarith
  exact le_of_mul_le_mul_right hmul hN_pos

end DegreeSparsityAndCheeger

/-! ### 2. Section VI Predicates, Conjecture 1, and Cut Criteria -/

section ConjectureAndCriteria

/-- Polylogarithmic maximum-degree growth (`main.tex:878-884`): `(G n).maxDegree` grows at most
polylogarithmically in the vertex count `|V n|`. -/
@[expose, nolint defsWithUnderscore] def HasSlowDegreeGrowth {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj] : Prop :=
  ∃ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    ((G n).maxDegree : ℝ) ≤ C * (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ p

/-- Definitional characterization of `HasSlowDegreeGrowth`. -/
theorem hasSlowDegreeGrowth_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj] :
    HasSlowDegreeGrowth G ↔
      ∃ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
        ((G n).maxDegree : ℝ) ≤ C * (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ p :=
  Iff.rfl

/-- Edge-spawning expansion (`main.tex:872, 878-884`): every nontrivial vertex bipartition
`(S, Sᶜ)` (`1 ≤ |S|, |Sᶜ|`) has edge cut at least `δ * min(|S|, |Sᶜ|) / (max (log |V n|) 1)^q`. -/
@[expose, nolint defsWithUnderscore] def HasEdgeSpawning {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj] :
    Prop :=
  ∃ q : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ S : Finset (V n),
    1 ≤ S.card → 1 ≤ Sᶜ.card →
    δ * (min S.card Sᶜ.card : ℝ) / (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q ≤
      ((G n).edgeBoundaryFinset S).card

/-- Definitional characterization of `HasEdgeSpawning`. -/
theorem hasEdgeSpawning_iff {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj] :
    HasEdgeSpawning G ↔
      ∃ q : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ S : Finset (V n),
        1 ≤ S.card → 1 ≤ Sᶜ.card →
        δ * (min S.card Sᶜ.card : ℝ) / (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q ≤
          ((G n).edgeBoundaryFinset S).card :=
  Iff.rfl

/-- **Section VI Conjecture 1** (`main.tex:878-884`): any connected growing graph family whose
maximum degree grows at most polylogarithmically and whose cuts exhibit edge spawning yields an
HHL quantum advantage for its Laplacian system. -/
@[expose, nolint defsWithUnderscore] def EdgeSpawningConjecture.{u} : Prop :=
  ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj],
    (∀ᶠ n in atTop, (G n).Connected ∧ Nontrivial (V n)) →
    Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop →
    HasSlowDegreeGrowth G →
    HasEdgeSpawning G →
    HasHhlAdvantage
      (fun n ↦ (systemSize ((G n).lapMatrix ℝ) : ℝ))
      (fun n ↦ (matrixSparsity ((G n).lapMatrix ℝ) : ℝ))
      (fun n ↦ finiteConditionNumber ((G n).lapMatrix ℝ))

/-- Definitional expansion of `EdgeSpawningConjecture`. -/
theorem edgeSpawningConjecture_def.{u} :
    EdgeSpawningConjecture.{u} =
      (∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
        (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj],
        (∀ᶠ n in atTop, (G n).Connected ∧ Nontrivial (V n)) →
        Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop →
        HasSlowDegreeGrowth G →
        HasEdgeSpawning G →
        HasHhlAdvantage
          (fun n ↦ (systemSize ((G n).lapMatrix ℝ) : ℝ))
          (fun n ↦ (matrixSparsity ((G n).lapMatrix ℝ) : ℝ))
          (fun n ↦ finiteConditionNumber ((G n).lapMatrix ℝ))) :=
  rfl

/-- Logical equivalence unfolding `EdgeSpawningConjecture`. -/
theorem edgeSpawningConjecture_iff.{u} :
    EdgeSpawningConjecture.{u} ↔
      ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
        (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj],
        (∀ᶠ n in atTop, (G n).Connected ∧ Nontrivial (V n)) →
        Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop →
        HasSlowDegreeGrowth G →
        HasEdgeSpawning G →
        HasHhlAdvantage
          (fun n ↦ (systemSize ((G n).lapMatrix ℝ) : ℝ))
          (fun n ↦ (matrixSparsity ((G n).lapMatrix ℝ) : ℝ))
          (fun n ↦ finiteConditionNumber ((G n).lapMatrix ℝ)) :=
  Iff.rfl

/-- Constant-bounded maximum degree implies `HasSlowDegreeGrowth`. -/
theorem hasSlowDegreeGrowth_of_le_const {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj] (d : ℕ)
    (hd : ∀ᶠ n in atTop, ∀ v : V n, (G n).degree v ≤ d) :
    HasSlowDegreeGrowth G := by
  refine ⟨0, max (d : ℝ) 1, by positivity, ?_⟩
  filter_upwards [hd] with n hdn
  rw [pow_zero, mul_one]
  exact (Nat.cast_le.mpr ((G n).maxDegree_le_of_forall_degree_le d hdn)).trans (le_max_left _ _)

/-- Inverse-polylogarithmic algebraic connectivity implies `HasEdgeSpawning` via Cheeger's
boundary cut inequality. -/
theorem hasEdgeSpawning_of_algebraicConnectivity_ge {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (q : ℕ) {a : ℝ} (ha : 0 < a)
    (hac : ∀ᶠ n in atTop,
      a / (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q ≤ (G n).algebraicConnectivity) :
    HasEdgeSpawning G := by
  refine ⟨q, a / 2, by positivity, ?_⟩
  filter_upwards [hac] with n hcn S hS₁ _
  have hsum_nat : S.card + Sᶜ.card = Fintype.card (V n) := S.card_add_card_compl
  have hN_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q := by positivity
  have hcheeg := card_edgeBoundaryFinset_ge_of_algebraicConnectivity (G n) S
  have hprod_ge :
      ((min S.card Sᶜ.card : ℕ) : ℝ) * ((Fintype.card (V n) : ℝ) / 2) ≤
        (S.card : ℝ) * (Sᶜ.card : ℝ) := by
    have hsum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card (V n) : ℝ) := by
      exact_mod_cast hsum_nat
    rcases le_total S.card Sᶜ.card with hle | hle
    · rw [min_eq_left hle]
      have hlr : (S.card : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast hle
      have hhalf : (Fintype.card (V n) : ℝ) / 2 ≤ (Sᶜ.card : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
    · rw [min_eq_right hle]
      have hlr : (Sᶜ.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle
      have hhalf : (Fintype.card (V n) : ℝ) / 2 ≤ (S.card : ℝ) := by linarith
      calc (Sᶜ.card : ℝ) * ((Fintype.card (V n) : ℝ) / 2)
          ≤ (Sᶜ.card : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
        _ = (S.card : ℝ) * (Sᶜ.card : ℝ) := mul_comm _ _
  have hdiv_ge : ((min S.card Sᶜ.card : ℕ) : ℝ) / 2 ≤
      (S.card : ℝ) * (Sᶜ.card : ℝ) / (Fintype.card (V n) : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    calc ((min S.card Sᶜ.card : ℕ) : ℝ) / 2 * (Fintype.card (V n) : ℝ)
        = ((min S.card Sᶜ.card : ℕ) : ℝ) * ((Fintype.card (V n) : ℝ) / 2) := by ring
      _ ≤ (S.card : ℝ) * (Sᶜ.card : ℝ) := hprod_ge
  have hac_nn : 0 ≤ (G n).algebraicConnectivity := (div_nonneg ha.le hM_pos.le).trans hcn
  have hnum : (a / 2) * (min S.card Sᶜ.card : ℝ) /
      (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q ≤
      (G n).algebraicConnectivity * (S.card : ℝ) * (Sᶜ.card : ℝ) /
        (Fintype.card (V n) : ℝ) := by
    calc (a / 2) * (min S.card Sᶜ.card : ℝ) /
          (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q
        = (a / (max (Real.log (Fintype.card (V n) : ℝ)) 1) ^ q) *
            (((min S.card Sᶜ.card : ℕ) : ℝ) / 2) := by rw [Nat.cast_min]; ring
      _ ≤ (G n).algebraicConnectivity *
            ((S.card : ℝ) * (Sᶜ.card : ℝ) / (Fintype.card (V n) : ℝ)) :=
          mul_le_mul hcn hdiv_ge (by positivity) hac_nn
      _ = (G n).algebraicConnectivity * (S.card : ℝ) * (Sᶜ.card : ℝ) /
            (Fintype.card (V n) : ℝ) := by ring
  exact hnum.trans hcheeg

private lemma tendsto_rpow_div_log_pow_sec6 {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ δ / (Real.log x) ^ k) atTop atTop := by
  have hlo : (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ)) =o[atTop] fun x ↦ x ^ δ :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ
  have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ δ) atTop (nhds 0) :=
    hlo.tendsto_div_nhds_zero.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      rw [Real.rpow_natCast])
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ k / x ^ δ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) k) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) δ)
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  simp only [Function.comp_apply, inv_div]

/-- Balanced sublinear-cut criterion refuting `HasEdgeSpawning`: if a growing graph family
admits balanced vertex bipartitions `(S n, (S n)ᶜ)` with edge boundary `O(N^θ)` (`θ < 1`), then
it cannot exhibit edge spawning. -/
theorem not_hasEdgeSpawning_of_sublinear_cut {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (hN : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    {c₀ C : ℝ} (hc₀ : 0 < c₀) {θ : ℝ} (hθ1 : θ < 1) (S : ∀ n, Finset (V n))
    (hS₁ : ∀ᶠ n in atTop, c₀ * (Fintype.card (V n) : ℝ) ≤ ((S n).card : ℝ))
    (hS₂ : ∀ᶠ n in atTop, c₀ * (Fintype.card (V n) : ℝ) ≤ ((S n)ᶜ.card : ℝ))
    (hcut : ∀ᶠ n in atTop,
      ((G n).edgeBoundaryFinset (S n)).card ≤ C * (Fintype.card (V n) : ℝ) ^ θ) :
    ¬ HasEdgeSpawning G := by
  rintro ⟨q, δ, hδ, hbd⟩
  let C' : ℝ := max C 1
  have hC' : 0 < C' := by positivity
  have hlim : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) ^ (1 - θ) /
      (Real.log (Fintype.card (V n) : ℝ)) ^ q) atTop atTop :=
    (tendsto_rpow_div_log_pow_sec6 (sub_pos.mpr hθ1) q).comp hN
  have hev := (tendsto_atTop.mp hlim) (C' / (δ * c₀) + 1)
  have hNe := hN.eventually_gt_atTop (max (Real.exp 1) c₀⁻¹)
  have hcontra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hNe, hS₁, hS₂, hcut, hbd, hev] with n hNn hs1 hs2 hcn hbn hln
    have hNn_exp : Real.exp 1 < (Fintype.card (V n) : ℝ) := (le_max_left _ _).trans_lt hNn
    have hNn_c : c₀⁻¹ < (Fintype.card (V n) : ℝ) := (le_max_right _ _).trans_lt hNn
    have hlog1 : 1 < Real.log (Fintype.card (V n) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hNn_exp
    have hmax : max (Real.log (Fintype.card (V n) : ℝ)) 1 = Real.log (Fintype.card (V n) : ℝ) :=
      max_eq_left hlog1.le
    have hN_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := (Real.exp_pos 1).trans hNn_exp
    have hlog_pos : 0 < (Real.log (Fintype.card (V n) : ℝ)) ^ q :=
      pow_pos (zero_lt_one.trans hlog1) q
    have hcN_gt1 : 1 < c₀ * (Fintype.card (V n) : ℝ) := by
      have := mul_lt_mul_of_pos_left hNn_c hc₀
      rwa [mul_inv_cancel₀ hc₀.ne'] at this
    have hs1_pos : 1 ≤ (S n).card := by
      have hlt : (0 : ℕ) < (S n).card := by exact_mod_cast zero_lt_one.trans (hcN_gt1.trans_le hs1)
      omega
    have hs2_pos : 1 ≤ (S n)ᶜ.card := by
      have hlt : (0 : ℕ) < (S n)ᶜ.card := by exact_mod_cast zero_lt_one.trans (hcN_gt1.trans_le hs2)
      omega
    have hmin_ge : c₀ * (Fintype.card (V n) : ℝ) ≤ (min (S n).card (S n)ᶜ.card : ℝ) :=
      le_min hs1 hs2
    have hlow := hbn (S n) hs1_pos hs2_pos
    rw [hmax] at hlow
    have hlow' : (δ * c₀) * (Fintype.card (V n) : ℝ) / (Real.log (Fintype.card (V n) : ℝ)) ^ q ≤
        ((G n).edgeBoundaryFinset (S n)).card :=
      (div_le_div_of_nonneg_right (by nlinarith) hlog_pos.le).trans hlow
    have hupp : ((G n).edgeBoundaryFinset (S n)).card ≤ C' * (Fintype.card (V n) : ℝ) ^ θ :=
      hcn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    have hcomb : (δ * c₀) * (Fintype.card (V n) : ℝ) / (Real.log (Fintype.card (V n) : ℝ)) ^ q ≤
        C' * (Fintype.card (V n) : ℝ) ^ θ := hlow'.trans hupp
    have hdiv_le : (Fintype.card (V n) : ℝ) ^ (1 - θ) /
        (Real.log (Fintype.card (V n) : ℝ)) ^ q ≤ C' / (δ * c₀) := by
      have hpow_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) ^ θ := Real.rpow_pos_of_pos hN_pos θ
      have hmul_le : (δ * c₀) * (Fintype.card (V n) : ℝ) ≤
          C' * (Fintype.card (V n) : ℝ) ^ θ * (Real.log (Fintype.card (V n) : ℝ)) ^ q := by
        rwa [div_le_iff₀ hlog_pos] at hcomb
      have hrpow_id : (Fintype.card (V n) : ℝ) ^ (1 - θ) * (Fintype.card (V n) : ℝ) ^ θ =
          (Fintype.card (V n) : ℝ) := by
        rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
      rw [div_le_div_iff₀ hlog_pos (mul_pos hδ hc₀)]
      exact le_of_mul_le_mul_right (by
        rw [show (Fintype.card (V n) : ℝ) ^ (1 - θ) * (δ * c₀) * (Fintype.card (V n) : ℝ) ^ θ =
          (δ * c₀) * ((Fintype.card (V n) : ℝ) ^ (1 - θ) * (Fintype.card (V n) : ℝ) ^ θ) by ring,
          hrpow_id,
          show C' * (Real.log (Fintype.card (V n) : ℝ)) ^ q * (Fintype.card (V n) : ℝ) ^ θ =
            C' * (Fintype.card (V n) : ℝ) ^ θ * (Real.log (Fintype.card (V n) : ℝ)) ^ q by ring]
        exact hmul_le) hpow_pos
    linarith
  exact hcontra.exists.choose_spec

/-- Vertex-boundary bound on edge cuts: if every edge leaving `S` starts in `B ⊆ S`, and vertices
in `B` have degree at most `d`, then `(G.edgeBoundaryFinset S).card ≤ B.card * d`. -/
theorem card_edgeBoundaryFinset_le_of_vertexBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S B : Finset V) (hB : B ⊆ S)
    (hcross : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u ∈ B) {d : ℕ} (hd : ∀ u ∈ B, G.degree u ≤ d) :
    (G.edgeBoundaryFinset S).card ≤ B.card * d := by
  rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S]
  have hzero : ∀ u ∈ S \ B, (G.neighborFinset u \ S).card = 0 := by
    intro u hu
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro v hv
    by_contra hvS
    exact (Finset.mem_sdiff.mp hu).2
      (hcross u (Finset.mem_sdiff.mp hu).1 v hvS ((G.mem_neighborFinset u v).mp hv))
  calc ∑ u ∈ S, (G.neighborFinset u \ S).card
      = ∑ u ∈ B, (G.neighborFinset u \ S).card + ∑ u ∈ S \ B, (G.neighborFinset u \ S).card :=
          (Finset.sum_sdiff hB).symm.trans (add_comm _ _)
    _ = ∑ u ∈ B, (G.neighborFinset u \ S).card := by
          rw [Finset.sum_eq_zero hzero, add_zero]
    _ ≤ ∑ u ∈ B, G.degree u :=
          Finset.sum_le_sum fun u _ ↦
            (Finset.card_le_card Finset.sdiff_subset).trans_eq (G.card_neighborFinset_eq_degree u)
    _ ≤ ∑ _u ∈ B, d := Finset.sum_le_sum fun u hu ↦ hd u hu
    _ = B.card * d := by simp

end ConjectureAndCriteria

/-! ### 3. Section VI Illustrations: Diffuse, Complete, Grids, and Lattices -/

section SectionVIIllustrations

/-- **Section VI (`modifiedMggGraph`, `main.tex:859, 872`)**: exhibits both slow degree growth
(`d_max ≤ 8`) and edge spawning (`a(G) ≥ 1/200`). -/
theorem modifiedMggGraph_slowDegree_and_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ modifiedMggGraph (n + 2)) ∧
      HasEdgeSpawning (fun n ↦ modifiedMggGraph (n + 2)) := by
  refine ⟨hasSlowDegreeGrowth_of_le_const _ 8 (Eventually.of_forall fun n ↦
      degree_modifiedMggGraph_le (n + 2)),
    hasEdgeSpawning_of_algebraicConnectivity_ge _ 0 (by norm_num : (0 : ℝ) < 1 / 200)
      (Eventually.of_forall fun n ↦ ?_)⟩
  rw [pow_zero, div_one]
  exact algebraicConnectivity_modifiedMggGraph_ge (by omega)

/-- **Section VI (`generalizedHypercube 2 (n + 1)`, `main.tex:859, 872`)**: exhibits both slow
degree growth (`d_max = n + 1 = log₂ N`) and edge spawning (`a(G) ≥ 2`). -/
theorem hypercube_slowDegree_and_edgeSpawning :
    HasSlowDegreeGrowth (fun n ↦ generalizedHypercube 2 (n + 1)) ∧
      HasEdgeSpawning (fun n ↦ generalizedHypercube 2 (n + 1)) := by
  constructor
  · refine ⟨1, (Real.log 2)⁻¹, inv_pos.mpr (Real.log_pos (by norm_num)),
        Eventually.of_forall fun n ↦ ?_⟩
    have hdeg : (generalizedHypercube 2 (n + 1)).maxDegree = n + 1 := by
      change (SimpleGraph.uniformHammingGraph (n + 1) 2).maxDegree = n + 1
      rw [SimpleGraph.maxDegree_uniformHammingGraph (n + 1) (by decide)]; omega
    rw [hdeg, pow_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_eq : Real.log ((2 ^ (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc ((n + 1 : ℕ) : ℝ)
        = (Real.log 2)⁻¹ * (Real.log ((2 ^ (n + 1) : ℕ) : ℝ)) := by
          rw [hlog_eq, mul_comm _ (Real.log 2), ← mul_assoc, inv_mul_cancel₀ hlog2.ne', one_mul]
      _ ≤ (Real.log 2)⁻¹ * max (Real.log ((2 ^ (n + 1) : ℕ) : ℝ)) 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_pos.mpr hlog2).le
  · refine hasEdgeSpawning_of_algebraicConnectivity_ge _ 0 (by norm_num : (0 : ℝ) < 2)
      (Eventually.of_forall fun n ↦ ?_)
    rw [pow_zero, div_one]
    let G := generalizedHypercube 2 (n + 1)
    have hconn : G.Connected := SimpleGraph.connected_uniformHammingGraph (n + 1) (by decide)
    have hnt : Nontrivial (Fin (n + 1) → Fin 2) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    have ha_pos : 0 < G.algebraicConnectivity :=
      (@algebraicConnectivity_pos_iff_connected _ _ hnt G).mpr hconn
    have ha_mem : G.algebraicConnectivity ∈ nonzeroAbsSpectrum (G.lapMatrix ℝ) := by
      refine ⟨G.algebraicConnectivity, ⟨?_, ha_pos.ne'⟩, abs_of_pos ha_pos⟩
      rw [mem_spectrum_lapMatrix_iff_exists_ascLapEigenvalue]
      exact ⟨⟨1, Fintype.one_lt_card⟩, G.ascLapEigenvalue_one_eq_algebraicConnectivity⟩
    rw [nonzeroAbsSpectrum_lapMatrix_generalizedHypercube (by decide)] at ha_mem
    obtain ⟨k, hk1, _, hka⟩ := ha_mem
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp [G] at hka
    linarith

/-- **Section VI (`completeGraph`, `main.tex:886`)**: exhibits edge spawning (`|∂S| = |S||Sᶜ|`),
violates slow degree growth (`d_max = N - 1`), and has no HHL advantage. -/
theorem completeGraph_edgeSpawning_not_slowDegree :
    HasEdgeSpawning (fun n ↦ (⊤ : SimpleGraph (Fin (n + 2)))) ∧
      ¬ HasSlowDegreeGrowth (fun n ↦ (⊤ : SimpleGraph (Fin (n + 2)))) ∧
      HasNoHhlAdvantage
        (fun n ↦ (systemSize ((⊤ : SimpleGraph (Fin (n + 2))).lapMatrix ℝ) : ℝ))
        (fun n ↦ (matrixSparsity ((⊤ : SimpleGraph (Fin (n + 2))).lapMatrix ℝ) : ℝ))
        (fun n ↦ finiteConditionNumber ((⊤ : SimpleGraph (Fin (n + 2))).lapMatrix ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨0, 1, one_pos, Eventually.of_forall fun n S hS₁ hS₂ ↦ ?_⟩
    rw [pow_zero, div_one, one_mul, SimpleGraph.card_edgeBoundaryFinset_top S]
    exact_mod_cast (show min S.card Sᶜ.card ≤ S.card * Sᶜ.card by
      rcases le_total S.card Sᶜ.card with hle | hle
      · rw [min_eq_left hle]; exact Nat.le_mul_of_pos_right _ hS₂
      · rw [min_eq_right hle]; exact Nat.le_mul_of_pos_left _ hS₁)
  · intro ⟨p, C, hC, hbd⟩
    have hN_tend : Tendsto (fun n : ℕ ↦ (Fintype.card (Fin (n + 2)) : ℝ)) atTop atTop := by
      simp_rw [Fintype.card_fin]
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hlim : Tendsto (fun n : ℕ ↦ (Fintype.card (Fin (n + 2)) : ℝ) ^ (1 : ℝ) /
        (Real.log (Fintype.card (Fin (n + 2)) : ℝ)) ^ p) atTop atTop :=
      (tendsto_rpow_div_log_pow_sec6 one_pos p).comp hN_tend
    have hcontra : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hbd, hN_tend.eventually_gt_atTop (max 4 (Real.exp 1)),
        (tendsto_atTop.mp hlim) (2 * C + 1)] with n hdn hNn hln
      have _ : Nontrivial (Fin (n + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      rw [SimpleGraph.maxDegree_top, Fintype.card_fin] at hdn
      rw [Fintype.card_fin] at hNn hln
      have hlog1 : 1 < Real.log ((n + 2 : ℕ) : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) ((le_max_right _ _).trans_lt hNn)
      rw [max_eq_left hlog1.le] at hdn
      have hn4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := (le_max_left _ _).trans hNn.le
      have hhalf : ((n + 2 : ℕ) : ℝ) / 2 ≤ ((n + 2 - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
      have hlogp : 0 < (Real.log ((n + 2 : ℕ) : ℝ)) ^ p := pow_pos (zero_lt_one.trans hlog1) p
      have hdiv : ((n + 2 : ℕ) : ℝ) ^ (1 : ℝ) / (Real.log ((n + 2 : ℕ) : ℝ)) ^ p ≤ 2 * C := by
        rw [Real.rpow_one, div_le_iff₀ hlogp]
        calc ((n + 2 : ℕ) : ℝ)
            ≤ 2 * ((n + 2 - 1 : ℕ) : ℝ) := by linarith
          _ ≤ 2 * (C * (Real.log ((n + 2 : ℕ) : ℝ)) ^ p) := by linarith
          _ = 2 * C * (Real.log ((n + 2 : ℕ) : ℝ)) ^ p := by ring
      linarith
    exact hcontra.exists.choose_spec
  · have hN_eq : (fun n ↦ (systemSize ((⊤ : SimpleGraph (Fin (n + 2))).lapMatrix ℝ) : ℝ)) =
        fun n ↦ (systemSize ((generalizedHypercube (n + 2) 1).lapMatrix ℝ) : ℝ) := by
      ext n
      rw [systemSize_eq_card, Fintype.card_fin, systemSize_lapMatrix_generalizedHypercube, pow_one]
    have hs_eq : (fun n ↦ (matrixSparsity ((⊤ : SimpleGraph (Fin (n + 2))).lapMatrix ℝ) : ℝ)) =
        fun n ↦ (matrixSparsity ((generalizedHypercube (n + 2) 1).lapMatrix ℝ) : ℝ) := by
      ext n
      have _ : Nontrivial (Fin (n + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hne : (⊤ : SimpleGraph (Fin (n + 2))) ≠ ⊥ := fun hbot ↦ by
        have hadj : (⊤ : SimpleGraph (Fin (n + 2))).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          simp
        rw [hbot] at hadj; exact hadj
      rw [matrixSparsity_lapMatrix_eq_maxDegree_add_one _ hne, SimpleGraph.maxDegree_top,
        Fintype.card_fin, matrixSparsity_lapMatrix_generalizedHypercube (by omega) (by decide)]
      congr 1; omega
    have hκ_eq : (fun n ↦ finiteConditionNumber ((⊤ : SimpleGraph (Fin (n + 2))).lapMatrix ℝ)) =
        fun n ↦ finiteConditionNumber ((generalizedHypercube (n + 2) 1).lapMatrix ℝ) := by
      ext n
      have _ : Nontrivial (Fin (n + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hconn : (⊤ : SimpleGraph (Fin (n + 2))).Connected :=
        { nonempty := ⟨⟨0, by omega⟩⟩
          preconnected := fun u v ↦ by
            by_cases huv : u = v
            · subst huv; exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable huv }
      rw [finiteConditionNumber_lapMatrix_of_connected _ hconn, SimpleGraph.maxLapEigenvalue_top,
        SimpleGraph.algebraicConnectivity_top, div_self (by rw [Fintype.card_fin]; positivity),
        finiteConditionNumber_lapMatrix_generalizedHypercube (by omega) (by decide),
        Nat.cast_one]
    rw [hN_eq, hs_eq, hκ_eq]
    exact completeGraph_advantage.1

end SectionVIIllustrations

end Papers.arxiv_2509_00913

end
