module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2509_00913.NetworkLinearSystems

/-!
# Surveyed Turán, Harary, Tree, Spectral Expander, and Random Graph Families (Section S.5.A)

Formalizes Sections S.5.A.1 (8–10, 14–15) and S.5.A.2 of Shetty et al. (`arXiv:2509.00913v1`)
under standard Lean axioms: Turán $T(N, 2)$, Harary $H_{3, n}$ and $H_{n+1, n}$, balanced and
binomial trees, Ramanujan / spectral expanders, and random / geometric graph models.

## Main declarations

* `Papers.arxiv_2509_00913.degree_turanGraph_two`,
  `Papers.arxiv_2509_00913.turanGraph_two_connected_and_sparsity`,
  `Papers.arxiv_2509_00913.eigenvalue_turanGraph_two_lapMatrix`,
  `Papers.arxiv_2509_00913.turanGraph_two_spectral_and_condition`:
  Turán bipartite graph $T(N, 2)$ spectrum, sparsity, and $\kappa \le 3$ (Section S.5.A.1 (8)).
* `Papers.arxiv_2509_00913.harary3Graph`,
  `Papers.arxiv_2509_00913.harary3Graph_eq_hararyGraph_of_even`,
  `Papers.arxiv_2509_00913.harary3Graph_structure`,
  `Papers.arxiv_2509_00913.harary3Graph_even_spectral_bounds`,
  `Papers.arxiv_2509_00913.hararyEdgeGraph`,
  `Papers.arxiv_2509_00913.hararyEdgeGraph_structure`,
  `Papers.arxiv_2509_00913.hararyEdgeGraph_spectral_bounds`:
  Harary $H_{3, n}$ and $H_{n+1, n}$ graphs and quadratic $\kappa$ lower bounds
  (Section S.5.A.1 (9)–(10)).
* `Papers.arxiv_2509_00913.balancedBinaryTree`,
  `Papers.arxiv_2509_00913.balancedTernaryTree`,
  `Papers.arxiv_2509_00913.balancedBinaryTree_structure`,
  `Papers.arxiv_2509_00913.balancedTernaryTree_structure`,
  `Papers.arxiv_2509_00913.balancedTrees_spectral_bounds`,
  `Papers.arxiv_2509_00913.binomialTree`,
  `Papers.arxiv_2509_00913.binomialTree_isTree_and_counts`,
  `Papers.arxiv_2509_00913.binomialTree_degree_and_sparsity`,
  `Papers.arxiv_2509_00913.binomialTree_spectral_bounds`:
  balanced binary/ternary trees and binomial trees $B_n$ (Section S.5.A.1 (14)–(15)).
* `Papers.arxiv_2509_00913.maxLapEigenvalue_le_of_isSpectralExpander`,
  `Papers.arxiv_2509_00913.spectralExpander_laplacian_bounds`,
  `Papers.arxiv_2509_00913.ramanujanSix_matrixSparsity_and_condition`,
  `Papers.arxiv_2509_00913.exists_constant_sparsity_and_condition_expander_family`,
  `Papers.arxiv_2509_00913.binomialRandom_sparsity_and_complete`,
  `Papers.arxiv_2509_00913.inhomogeneousRandomMeasure_bridges`,
  `Papers.arxiv_2509_00913.newmanWattsStrogatz_ae_bounds`,
  `Papers.arxiv_2509_00913.geometricGraph_sparsity_and_scaling`:
  Ramanujan / spectral expanders, Erdős–Rényi, inhomogeneous random partition,
  Newman–Watts–Strogatz, and random geometric graph bridges (Section S.5.A.2).

## Source correspondence

* Sections S.5.A.1 (items (8)–(10), (14)–(15)) and S.5.A.2, Table II, and Table III.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2509_00913
open SimpleGraph

/-! ### 1. Local Spectral, Cut-Rayleigh, and Sparsity Helpers -/

private lemma two_le_maxLapEigenvalue_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) : 2 ≤ G.maxLapEigenvalue := by
  classical
  have hne := G.ne_of_adj huv; let y : V → ℝ := Pi.single u 1 - Pi.single v 1
  have hy : y ⬝ᵥ y = 2 := by
    have h (x) : y x * y x = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
      by_cases hu : x = u <;> by_cases hv : x = v <;> simp [y, hu, hv, hne, hne.symm]
    simp [dotProduct, h, Finset.sum_add_distrib]; norm_num
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {(u, v), (v, u)}) (t := Finset.univ)
    (f := fun p : V × V ↦ if G.Adj p.1 p.2 then (y p.1 - y p.2) ^ 2 else 0)
    (Finset.subset_univ _) fun _ _ _ ↦ by split_ifs <;> positivity
  rw [Finset.sum_pair (fun h ↦ hne (congrArg Prod.fst h)), Fintype.sum_prod_type] at hsub
  have hq : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) =
      (∑ x, ∑ w, if G.Adj x w then (y x - y w) ^ 2 else 0) / 2 :=
    (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans (G.lapMatrix_toLinearMap₂' ℝ y)
  have h4 : (if G.Adj u v then (y u - y v) ^ 2 else 0) +
      (if G.Adj v u then (y v - y u) ^ 2 else 0) = 8 := by
    simp [y, huv, huv.symm, hne, hne.symm]; norm_num
  have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue y; rw [hy] at hray; linarith

private lemma matrixSparsity_lapMatrix_le_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    matrixSparsity (G.lapMatrix ℝ) ≤ d + 1 := by
  rw [matrixSparsity_le_iff]; intro v; rw [rowNonzeros_lapMatrix_simpleGraph]
  split_ifs; exacts [Nat.zero_le _, Nat.add_le_add_right (hd v) 1]

private lemma matrixSparsity_lapMatrix_eq_of_le_of_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d)
    (v₀ : V) (hv₀ : G.degree v₀ = d) (hd1 : 1 ≤ d) : matrixSparsity (G.lapMatrix ℝ) = d + 1 :=
  le_antisymm (matrixSparsity_lapMatrix_le_of_degree_le G hd) (le_matrixSparsity_of_exists _
    ⟨v₀, by rw [rowNonzeros_lapMatrix_simpleGraph, hv₀, ite_eq_right_iff.mpr fun h ↦ by omega]⟩)

private lemma finiteConditionNumber_ge_of_adj_of_ac_le {V : Type*} [Fintype V] [DecidableEq V]
    (hnt : Nontrivial V) {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) {B : ℝ} (hac : G.algebraicConnectivity ≤ B) :
    2 / B ≤ finiteConditionNumber (G.lapMatrix ℝ) := by
  rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt G _ hG]
  exact div_le_div₀ (by linarith [two_le_maxLapEigenvalue_of_adj G hadj])
    (two_le_maxLapEigenvalue_of_adj G hadj)
    ((@SimpleGraph.algebraicConnectivity_pos_iff_connected _ _ hnt G).mpr hG) hac

private lemma algebraicConnectivity_le_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : 0 < S.card)
    (hSc : 0 < Sᶜ.card) : G.algebraicConnectivity ≤ (Fintype.card V : ℝ) *
      (∑ u ∈ S, ((G.neighborFinset u \ S).card : ℝ)) / ((S.card : ℝ) * (Sᶜ.card : ℝ)) := by
  let N : ℝ := Fintype.card V
  have hN : (S.card : ℝ) + (Sᶜ.card : ℝ) = N := by
    dsimp [N]; exact_mod_cast Finset.card_add_card_compl S
  let u : V → ℝ := fun x ↦ if x ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ)
  have hu_sum : ∑ x : V, u x = 0 := by
    simp [u, Finset.sum_ite, Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]; ring
  have hu_sq : u ⬝ᵥ u = (S.card : ℝ) * (Sᶜ.card : ℝ) * N := by
    simp [dotProduct, u, apply_ite (fun z ↦ z * z), Finset.sum_ite,
      Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
    linear_combination (S.card : ℝ) * (Sᶜ.card : ℝ) * hN
  have hterm (x y : V) : (if G.Adj x y then (u x - u y) ^ 2 else 0) =
      (if x ∈ S then if y ∈ G.neighborFinset x \ S then N ^ 2 else 0 else 0) +
      (if y ∈ S then if x ∈ G.neighborFinset y \ S then N ^ 2 else 0 else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [u, hx, hy]
    · by_cases hxy : G.Adj x y
      · simp only [u, hx, hy, hxy, G.mem_neighborFinset, Finset.mem_sdiff, ↓reduceIte,
          not_false_eq_true, and_self, add_zero, ← hN]; ring
      · simp [hx, hy, hxy, G.mem_neighborFinset]
    · by_cases hxy : G.Adj x y
      · simp only [u, hx, hy, hxy, hxy.symm, G.mem_neighborFinset, Finset.mem_sdiff,
          ↓reduceIte, not_false_eq_true, and_self, zero_add, ← hN]; ring
      · simp [hx, hy, hxy, G.mem_neighborFinset, show ¬G.Adj y x from fun h ↦ hxy h.symm]
    · simp [u, hx, hy]
  have hcut : ∑ x : V, ∑ y : V,
      (if x ∈ S then if y ∈ G.neighborFinset x \ S then N ^ 2 else 0 else 0) =
      N ^ 2 * ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) := by
    have hin : ∀ x : V, (∑ y : V, if x ∈ S then
        if y ∈ G.neighborFinset x \ S then N ^ 2 else 0 else 0) =
        if x ∈ S then ((G.neighborFinset x \ S).card : ℝ) * N ^ 2 else 0 := fun x ↦ by
      split_ifs
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hin, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_comm _ (N ^ 2)]
  have hquad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
      N ^ 2 * ∑ x ∈ S, ((G.neighborFinset x \ S).card : ℝ) := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y ↦
      if y ∈ S then if x ∈ G.neighborFinset y \ S then N ^ 2 else 0 else 0), hcut]; ring
  have hray := (G.lapMatrix_rayleigh_sandwich hu_sum).1; rw [hu_sq, hquad] at hray
  have hN_pos : 0 < N := by
    linarith [(Nat.cast_pos.mpr hS : (0 : ℝ) < S.card), (Nat.cast_nonneg Sᶜ.card : (0 : ℝ) ≤ _)]
  exact (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr hSc))).mpr (by nlinarith)

private lemma algebraicConnectivity_le_of_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (u₀ v₀ : V) (hu₀ : u₀ ∈ S)
    (hv₀ : v₀ ∉ S) (hadj : G.Adj u₀ v₀)
    (hbridge : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u = u₀ ∧ v = v₀) :
    G.algebraicConnectivity ≤ (Fintype.card V : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ)) := by
  classical
  have hac := algebraicConnectivity_le_cut G S (Finset.card_pos.mpr ⟨u₀, hu₀⟩)
    (Finset.card_pos.mpr ⟨v₀, Finset.mem_compl.mpr hv₀⟩)
  have hsum : ∑ u ∈ S, ((G.neighborFinset u \ S).card : ℝ) = 1 := by
    rw [Finset.sum_eq_single u₀ (fun u hu hne ↦ by
      have hemp : G.neighborFinset u \ S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hne (hbridge u hu w (Finset.mem_sdiff.mp hw).2
          ((G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hw).1)).1
      rw [hemp]; simp) (fun h ↦ absurd hu₀ h)]
    have hsing : G.neighborFinset u₀ \ S = {v₀} := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun ⟨hw1, hw2⟩ ↦ (hbridge u₀ hu₀ w hw2 ((G.mem_neighborFinset u₀ w).mp hw1)).2,
        fun h ↦ h ▸ ⟨(G.mem_neighborFinset u₀ v₀).mpr hadj, hv₀⟩⟩
    rw [hsing, Finset.card_singleton, Nat.cast_one]
  rwa [hsum, mul_one] at hac

/-! ### 2. Turán Graph $T(N, 2)$ (`S.5.A.1 (8)`) -/

private lemma card_fin_filter_mod_two (N : ℕ) :
    (Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 0).card = (N + 1) / 2 ∧
    (Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 1).card = N / 2 := by
  have h1 : (Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 1).card = N / 2 := by
    symm; rw [← Fintype.card_fin (N / 2), ← Finset.card_univ]
    exact Finset.card_bij (fun i _ ↦ ⟨2 * i.val + 1, by omega⟩)
      (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun w hw ↦ ⟨⟨w.val / 2, by have := (Finset.mem_filter.mp hw).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hw).2; dsimp; omega)⟩)
  have htot := Finset.card_add_card_compl (Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 1)
  have hc : (Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 0) =
      (Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 1)ᶜ := by ext w; simp
  rw [Fintype.card_fin] at htot; exact ⟨by rw [hc]; omega, h1⟩

private lemma turanGraph_two_neighborFinset (N : ℕ) (v : Fin N) :
    (turanGraph N 2).neighborFinset v =
      Finset.univ.filter (fun w : Fin N ↦ w.val % 2 = if v.val % 2 = 0 then 1 else 0) := by
  ext w; simp only [mem_neighborFinset, turanGraph_adj, Finset.mem_filter, Finset.mem_univ,
    true_and]; split_ifs <;> omega

/-- Exact vertex degree in `SimpleGraph.turanGraph N 2` (`S.5.A.1 (8)`). -/
theorem degree_turanGraph_two (N : ℕ) (v : Fin N) :
    (turanGraph N 2).degree v = if v.val % 2 = 0 then N / 2 else (N + 1) / 2 := by
  rw [← card_neighborFinset_eq_degree, turanGraph_two_neighborFinset]
  split_ifs; exacts [(card_fin_filter_mod_two N).2, (card_fin_filter_mod_two N).1]

/-- For `2 ≤ N`, `turanGraph N 2` is connected and has Laplacian sparsity `(N + 1) / 2 + 1`. -/
theorem turanGraph_two_connected_and_sparsity {N : ℕ} (hN : 2 ≤ N) :
    (turanGraph N 2).Connected ∧
    matrixSparsity ((turanGraph N 2).lapMatrix ℝ) = (N + 1) / 2 + 1 := by
  let v₀ : Fin N := ⟨0, by omega⟩; let v₁ : Fin N := ⟨1, by omega⟩
  have hr (x : Fin N) : (turanGraph N 2).Reachable x v₁ := by
    by_cases hx : x.val % 2 = 0
    · exact Adj.reachable (by rw [turanGraph_adj]; dsimp [v₁]; omega)
    · exact (Adj.reachable (show (turanGraph N 2).Adj x v₀ by
        rw [turanGraph_adj]; dsimp [v₀]; omega)).trans
        (Adj.reachable (by simp [turanGraph_adj, v₀, v₁]))
  exact ⟨{ nonempty := ⟨v₀⟩, preconnected := fun u v ↦ (hr u).trans (hr v).symm },
    matrixSparsity_lapMatrix_eq_of_le_of_exists (turanGraph N 2)
      (fun v ↦ by rw [degree_turanGraph_two]; split_ifs <;> omega)
      v₁ (by simp [degree_turanGraph_two, v₁]) (by omega)⟩

/-- Every nonzero eigenvalue `μ` of `(turanGraph N 2).lapMatrix ℝ` lies in `{N/2, (N+1)/2, N}`. -/
theorem eigenvalue_turanGraph_two_lapMatrix (N : ℕ) {x : Fin N → ℝ} {μ : ℝ} (hx : x ≠ 0)
    (hμ : μ ≠ 0) (heig : (turanGraph N 2).lapMatrix ℝ *ᵥ x = μ • x) :
    μ = ((N / 2 : ℕ) : ℝ) ∨ μ = (((N + 1) / 2 : ℕ) : ℝ) ∨ μ = (N : ℝ) := by
  let F₀ := Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 0
  let F₁ := Finset.univ.filter fun w : Fin N ↦ w.val % 2 = 1
  let S₀ := ∑ w ∈ F₀, x w; let S₁ := ∑ w ∈ F₁, x w
  have hrow (v : Fin N) : (if v.val % 2 = 0 then ((N / 2 : ℕ) : ℝ) * x v - S₁
      else (((N + 1) / 2 : ℕ) : ℝ) * x v - S₀) = μ * x v := by
    have hv := congrFun heig v; rw [lapMatrix_mulVec_apply, degree_turanGraph_two,
      turanGraph_two_neighborFinset, Pi.smul_apply, smul_eq_mul] at hv
    split_ifs at hv ⊢ <;> exact hv
  have hsum₀ : ((N / 2 : ℕ) : ℝ) * S₀ - (((N + 1) / 2 : ℕ) : ℝ) * S₁ = μ * S₀ := by
    have h := Finset.sum_congr (s₁ := F₀) rfl fun v hv ↦ by
      simpa [(Finset.mem_filter.mp hv).2] using hrow v
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      (card_fin_filter_mod_two N).1, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hsum₁ : (((N + 1) / 2 : ℕ) : ℝ) * S₁ - ((N / 2 : ℕ) : ℝ) * S₀ = μ * S₁ := by
    have h := Finset.sum_congr (s₁ := F₁) rfl fun v hv ↦ by
      simpa [show v.val % 2 ≠ 0 by have := (Finset.mem_filter.mp hv).2; omega] using hrow v
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      (card_fin_filter_mod_two N).2, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hS : S₀ + S₁ = 0 := (mul_eq_zero.mp (by linarith : μ * (S₀ + S₁) = 0)).resolve_left hμ
  have hNc : ((N / 2 : ℕ) : ℝ) + (((N + 1) / 2 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast (by omega : N / 2 + (N + 1) / 2 = N)
  rcases mul_eq_zero.mp (show ((N : ℝ) - μ) * S₀ = 0 by
      have : μ * S₀ = (N : ℝ) * S₀ := by
        rw [← hsum₀, show S₁ = -S₀ by linarith]; linear_combination S₀ * hNc
      linarith) with hNμ | hS₀
  · exact Or.inr (Or.inr (by linarith))
  · obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
    have hv := hrow v₀; rw [hS₀, show S₁ = 0 by linarith, sub_zero, sub_zero] at hv
    by_cases hv0' : v₀.val % 2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv0' h] at hv
      exact Or.inl (mul_right_cancel₀ hv₀ hv).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0'] at hv
      exact Or.inr (Or.inl (mul_right_cancel₀ hv₀ hv).symm)

/-- Spectral and condition-number bounds for `turanGraph N 2` (`2 ≤ N`). -/
theorem turanGraph_two_spectral_and_condition {N : ℕ} (hN : 2 ≤ N) :
    ((N / 2 : ℕ) : ℝ) ≤ (turanGraph N 2).algebraicConnectivity ∧
    (3 ≤ N → (turanGraph N 2).algebraicConnectivity = ((N / 2 : ℕ) : ℝ)) ∧
    (turanGraph N 2).maxLapEigenvalue = (N : ℝ) ∧
    (3 ≤ N →
      finiteConditionNumber ((turanGraph N 2).lapMatrix ℝ) = (N : ℝ) / ((N / 2 : ℕ) : ℝ)) ∧
    (Even N → 4 ≤ N → finiteConditionNumber ((turanGraph N 2).lapMatrix ℝ) = 2) ∧
    finiteConditionNumber ((turanGraph N 2).lapMatrix ℝ) ≤ 3 := by
  have hnt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hlo : ((N / 2 : ℕ) : ℝ) ≤ (turanGraph N 2).algebraicConnectivity := by
    obtain ⟨u, hu1, _, heig⟩ := exists_unit_eigenvector_algebraicConnectivity (turanGraph N 2)
    have hpos := (algebraicConnectivity_pos_iff_connected (turanGraph N 2)).mpr
      (turanGraph_two_connected_and_sparsity hN).1
    rcases eigenvalue_turanGraph_two_lapMatrix N (fun h0 ↦ by simp [h0] at hu1) hpos.ne' heig
      with h | h | h <;> [exact h.ge; (rw [h]; exact_mod_cast (by omega : N / 2 ≤ (N + 1) / 2));
        (rw [h]; exact_mod_cast Nat.div_le_self N 2)]
  have ha3 (h3 : 3 ≤ N) : (turanGraph N 2).algebraicConnectivity = ((N / 2 : ℕ) : ℝ) := by
    refine le_antisymm ?_ hlo
    let v₀ : Fin N := ⟨0, by omega⟩; let v₂ : Fin N := ⟨2, by omega⟩
    let z : Fin N → ℝ := Pi.single v₀ 1 - Pi.single v₂ 1
    have hv02 : v₀ ≠ v₂ := by simp [Fin.ext_iff, v₀, v₂]
    have hz_ne : z ≠ 0 := fun h0 ↦ by have h := congrFun h0 v₀; simp [z, hv02] at h
    have hz_eig : (turanGraph N 2).lapMatrix ℝ *ᵥ z = ((N / 2 : ℕ) : ℝ) • z := by
      ext v; rw [lapMatrix_mulVec_apply, degree_turanGraph_two, Pi.smul_apply, smul_eq_mul]
      have hiff : v₀ ∈ (turanGraph N 2).neighborFinset v ↔
          v₂ ∈ (turanGraph N 2).neighborFinset v := by simp [turanGraph_adj, v₀, v₂]
      rw [show ∑ w ∈ (turanGraph N 2).neighborFinset v, z w = 0 by
        simp [z, Finset.sum_sub_distrib, Finset.sum_pi_single', hiff], sub_zero]
      by_cases hv : v = v₀ <;> [subst hv; by_cases hv' : v = v₂ <;> [subst hv'; skip]] <;>
        simp [z, v₀, v₂, *]
    exact algebraicConnectivity_le_of_eigenvector (turanGraph N 2) hz_ne
      (by simp [z, Finset.sum_sub_distrib]) hz_eig
  have hmax : (turanGraph N 2).maxLapEigenvalue = (N : ℝ) := by
    refine le_antisymm ((maxLapEigenvalue_le_card (turanGraph N 2)).trans_eq (by simp)) ?_
    let y : Fin N → ℝ :=
      fun v ↦ if v.val % 2 = 0 then ((N / 2 : ℕ) : ℝ) else -(((N + 1) / 2 : ℕ) : ℝ)
    have hNc : ((N / 2 : ℕ) : ℝ) + (((N + 1) / 2 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : N / 2 + (N + 1) / 2 = N)
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 ⟨0, by omega⟩
      simp only [y, Pi.zero_apply, Nat.zero_mod, ↓reduceIte, Nat.cast_eq_zero] at h; omega
    have hy_eig : (turanGraph N 2).lapMatrix ℝ *ᵥ y = (N : ℝ) • y := by
      ext v; rw [lapMatrix_mulVec_apply, degree_turanGraph_two, turanGraph_two_neighborFinset,
        Pi.smul_apply, smul_eq_mul]
      by_cases hv : v.val % 2 = 0 <;> simp only [hv, ↓reduceIte, y]
      · rw [Finset.sum_eq_card_nsmul (b := -(((N + 1) / 2 : ℕ) : ℝ)) fun w hw ↦ by
          simp [(Finset.mem_filter.mp hw).2], (card_fin_filter_mod_two N).2, nsmul_eq_mul, ← hNc]
        ring
      · rw [Finset.sum_eq_card_nsmul (b := ((N / 2 : ℕ) : ℝ)) fun w hw ↦ by
          simp [(Finset.mem_filter.mp hw).2], (card_fin_filter_mod_two N).1, nsmul_eq_mul, ← hNc]
        ring
    exact le_maxLapEigenvalue_of_eigenvector (turanGraph N 2) hy_ne hy_eig
  have hκ : finiteConditionNumber ((turanGraph N 2).lapMatrix ℝ) =
      (N : ℝ) / (turanGraph N 2).algebraicConnectivity := by
    rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt _ _
      (turanGraph_two_connected_and_sparsity hN).1, hmax]
  have h3 (h : 3 ≤ N) :
      finiteConditionNumber ((turanGraph N 2).lapMatrix ℝ) = (N : ℝ) / ((N / 2 : ℕ) : ℝ) := by
    rw [hκ, ha3 h]
  refine ⟨hlo, ha3, hmax, h3, fun ⟨k, hk⟩ h4 ↦ ?_, ?_⟩
  · subst hk; rw [h3 (by omega), show (k + k) / 2 = k by omega]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hk0]; ring
  · have hpos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hκ]; exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hpos hlo).trans
      ((div_le_iff₀ hpos).mpr (by exact_mod_cast (by omega : N ≤ 3 * (N / 2))))

/-! ### 3. Harary Graphs $H_{3, n}$ and $H_{n+1, n}$ (`S.5.A.1 (9)–(10)`) -/

private lemma card_fin_Ico (n a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).card = b - a := by
  rw [← Fintype.card_fin (b - a), ← Finset.card_univ]; symm
  exact Finset.card_bij (fun i _ ↦ ⟨a + i.val, by omega⟩)
    (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun x hx ↦ ⟨⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have h1 (a b : Fin n) : (n - b.val + a.val) % n = 1 ↔ (b.val + 1) % n = a.val := by
    have ha := a.isLt; have hb := b.isLt; by_cases hlt : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; by_cases hle : b.val ≤ a.val
      · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show b.val + 1 = n by omega, Nat.mod_self]; by_cases ha1 : 1 + a.val < n
      · rw [show n - b.val + a.val = 1 + a.val by omega, Nat.mod_eq_of_lt ha1]; omega
      · rw [show n - b.val + a.val = n by omega, Nat.mod_self]; omega
  exact (or_congr (h1 u v) (h1 v u)).trans or_comm

private lemma connected_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  have hreach (k : ℕ) : ∀ u : Fin n, u.val = k → (cycleGraph n).Reachable ⟨0, by omega⟩ u := by
    induction k with
    | zero => intro u hu; rw [show u = ⟨0, by omega⟩ from Fin.ext hu]
    | succ k ih =>
      intro u hu
      let p : Fin n := ⟨k, by omega⟩
      have hadj : (cycleGraph n).Adj p u := (cycleGraph_adj_iff_val (by omega)).mpr
        (Or.inl (by dsimp [p]; rw [← hu, Nat.mod_eq_of_lt u.isLt]))
      exact (ih p rfl).trans hadj.reachable
  exact { nonempty := ⟨⟨0, by omega⟩⟩
          preconnected := fun u v ↦ (hreach u.val u rfl).symm.trans (hreach v.val v rfl) }

private lemma cyclic_supergraph_spectral_bounds {n c K : ℕ} (hn : 4 ≤ n) (hc : 0 < c)
    (hK : 0 < K) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hsub : cycleGraph n ≤ G)
    (S B₁ B₂ : Finset (Fin n)) (hS0 : 0 < S.card) (hSc0 : 0 < Sᶜ.card)
    (hnS : n ≤ c * S.card) (hSc : n ≤ 2 * Sᶜ.card) (hB : B₁.card + B₂.card ≤ K)
    (h : ∀ u ∈ S, ∀ v, G.Adj u v → v ∉ S →
      ((v.val + 1) % n = u.val ∧ u ∈ B₁) ∨ ((u.val + 1) % n = v.val ∧ u ∈ B₂)) :
    G.algebraicConnectivity ≤ (2 * c * K : ℝ) / (n : ℝ) ∧
    (n : ℝ) / (c * K : ℝ) ≤ finiteConditionNumber (G.lapMatrix ℝ) := by
  have hpt (u : Fin n) (hu : u ∈ S) : ((G.neighborFinset u \ S).card : ℝ) ≤
      (if u ∈ B₁ then 1 else 0) + (if u ∈ B₂ then 1 else 0) := by
    let v₁ : Fin n := ⟨(u.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    let v₂ : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    let A₁ : Finset (Fin n) := if u ∈ B₁ then {v₁} else ∅
    let A₂ : Finset (Fin n) := if u ∈ B₂ then {v₂} else ∅
    have hsub' : G.neighborFinset u \ S ⊆ A₁ ∪ A₂ := by
      intro v hv; obtain ⟨hva, hvn⟩ := Finset.mem_sdiff.mp hv
      rcases h u hu v ((G.mem_neighborFinset u v).mp hva) hvn with ⟨h1, hu1⟩ | ⟨h2, hu2⟩
      · have hv1 : v = v₁ := Fin.ext (by
          dsimp [v₁]; have := v.isLt; by_cases hv_lt : v.val + 1 < n
          · rw [Nat.mod_eq_of_lt hv_lt] at h1
            rw [show u.val + n - 1 = v.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]
          · rw [show v.val + 1 = n by omega, Nat.mod_self] at h1
            rw [show u.val + n - 1 = v.val by omega, Nat.mod_eq_of_lt this])
        simp [A₁, hu1, hv1]
      · have hv2 : v = v₂ := Fin.ext h2.symm; simp [A₂, hu2, hv2]
    exact_mod_cast ((Finset.card_le_card hsub').trans (Finset.card_union_le A₁ A₂)).trans
      (add_le_add (by dsimp [A₁]; split_ifs <;> simp) (by dsimp [A₂]; split_ifs <;> simp))
  have hcut : ∑ u ∈ S, ((G.neighborFinset u \ S).card : ℝ) ≤ (K : ℝ) := by
    refine (Finset.sum_le_sum hpt).trans ?_; rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (add_le_add (Finset.card_le_card Finset.inter_subset_right)
      (Finset.card_le_card Finset.inter_subset_right)).trans hB
  have hac0 := algebraicConnectivity_le_cut G S hS0 hSc0; rw [Fintype.card_fin] at hac0
  have hposN : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcS : (n : ℝ) ≤ (c : ℝ) * (S.card : ℝ) := by exact_mod_cast hnS
  have h2Sc : (n : ℝ) ≤ 2 * (Sᶜ.card : ℝ) := by exact_mod_cast hSc
  have hn2 : (n : ℝ) * (n : ℝ) ≤ (2 * (c : ℝ)) * ((S.card : ℝ) * (Sᶜ.card : ℝ)) := by
    nlinarith
  have hmul : (n : ℝ) * (n : ℝ) * (K : ℝ) ≤
      (2 * (c : ℝ)) * ((S.card : ℝ) * (Sᶜ.card : ℝ)) * (K : ℝ) :=
    mul_le_mul_of_nonneg_right hn2 (Nat.cast_nonneg K)
  have hfin :
      (n : ℝ) * (K : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ)) ≤ (2 * c * K : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hS0) (Nat.cast_pos.mpr hSc0)) hposN]
    linarith
  have hac : G.algebraicConnectivity ≤ (2 * c * K : ℝ) / (n : ℝ) :=
    hac0.trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcut hposN.le)
        (by positivity)).trans hfin)
  have hadj : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := hsub ((cycleGraph_adj_iff_val (by omega)).mpr
    (Or.inl (by change (0 + 1) % n = 1; rw [Nat.mod_eq_of_lt (by omega)])))
  have hres := finiteConditionNumber_ge_of_adj_of_ac_le (Fin.nontrivial_iff_two_le.mpr (by omega))
    ((connected_cycleGraph (by omega)).mono hsub) hadj hac
  have hcK0 : ((c : ℝ) * (K : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Nat.cast_ne_zero.mpr hK.ne')
  exact ⟨hac, by rwa [show 2 / ((2 * (c : ℝ) * (K : ℝ)) / (n : ℝ)) = (n : ℝ) / (c * K : ℝ) by
    field_simp [hcK0]] at hres⟩

/-- Harary graph $H_{3, n}$ on `Fin n` (`5 ≤ n`, Section S.5.A.1 (9)). -/
@[expose, nolint defsWithUnderscore] def harary3Graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((cycleGraph n).Adj u v ∨
    if n % 2 = 0 then v.val = (u.val + n / 2) % n
    else (u.val = 0 ∧ (v.val = n / 2 ∨ v.val = n / 2 + 1)) ∨
      (v.val = 0 ∧ (u.val = n / 2 ∨ u.val = n / 2 + 1)) ∨
      (1 ≤ u.val ∧ u.val < n / 2 ∧ v.val = u.val + n / 2 + 1) ∨
      (1 ≤ v.val ∧ v.val < n / 2 ∧ u.val = v.val + n / 2 + 1))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun hc ↦ Or.inl hc.symm) fun hch ↦ by
    right; split_ifs at hch ⊢ with heven
    · rw [hch, Nat.mod_add_mod, add_assoc, show n / 2 + n / 2 = n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt u.isLt]
    · rcases hch with h | h | h | h <;> [exact Or.inr (Or.inl h); exact Or.inl h;
        exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `harary3Graph`. -/
@[simp, grind =]
theorem harary3Graph_adj {n : ℕ} {u v : Fin n} :
    (harary3Graph n).Adj u v ↔ u ≠ v ∧ ((cycleGraph n).Adj u v ∨
      if n % 2 = 0 then v.val = (u.val + n / 2) % n
      else (u.val = 0 ∧ (v.val = n / 2 ∨ v.val = n / 2 + 1)) ∨
        (v.val = 0 ∧ (u.val = n / 2 ∨ u.val = n / 2 + 1)) ∨
        (1 ≤ u.val ∧ u.val < n / 2 ∧ v.val = u.val + n / 2 + 1) ∨
        (1 ≤ v.val ∧ v.val < n / 2 ∧ u.val = v.val + n / 2 + 1)) := Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableRelHarary3GraphAdj (n : ℕ) : DecidableRel (harary3Graph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ harary3Graph_adj

/-- For even `n ≥ 4`, `harary3Graph n` equals `SimpleGraph.hararyGraph 3 n` (for odd `n`,
`SimpleGraph.hararyGraph 3 n` is nearly 3-regular with `⌊3n/2⌋` edges, whereas `harary3Graph n`
uses Harary's 3-connected `⌈3n/2⌉`-edge `H_{3, n}` construction in Section S.5.A.1 (9)). -/
theorem harary3Graph_eq_hararyGraph_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    harary3Graph n = SimpleGraph.hararyGraph 3 n := by
  obtain ⟨k, rfl⟩ := heven
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have hmod2 : (k + k) % 2 = 0 := by omega
  have hsub (a b : ℕ) (ha : a < k + k) (hb : b < k + k) :
      (a + (k + k) - b) % (k + k) = if b ≤ a then a - b else a + (k + k) - b := by
    split_ifs with hle
    · rw [show a + (k + k) - b = (a - b) + (k + k) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hadd (a : ℕ) (ha : a < k + k) :
      (a + k) % (k + k) = if a < k then a + k else a - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show a + k = (a - k) + (k + k) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have h1 (a : ℕ) (ha : a < k + k) :
      (a + 1) % (k + k) = if a + 1 < k + k then a + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show a + 1 = k + k by omega, Nat.mod_self]
  have hcyc : (u ≠ v ∧ ((u + 1) % (k + k) = v ∨ (v + 1) % (k + k) = u)) ↔
      (1 ≤ min ((u + (k + k) - v) % (k + k)) ((v + (k + k) - u) % (k + k)) ∧
        min ((u + (k + k) - v) % (k + k)) ((v + (k + k) - u) % (k + k)) ≤ 3 / 2) := by
    simp only [le_min_iff, min_le_iff]
    rw [show (3 : ℕ) / 2 = 1 by decide, h1 u hu, h1 v hv, hsub u v hu hv, hsub v u hv hu]
    split_ifs <;> constructor
    all_goals first
      | (rintro ⟨_, h | h⟩ <;>
          exact ⟨⟨by omega, by omega⟩, if hA : _ then Or.inl hA else Or.inr (by omega)⟩)
      | (rintro ⟨⟨_, _⟩, h | h⟩ <;>
          exact ⟨by omega, if hA : _ then Or.inl hA else Or.inr (by omega)⟩)
  have hchd : (u ≠ v ∧ v = (u + (k + k) / 2) % (k + k)) ↔
      (3 % 2 = 1 ∧ (u < (k + k) / 2 ∧ v = u + (k + k) / 2 ∨
        v < (k + k) / 2 ∧ u = v + (k + k) / 2)) := by
    rw [show (k + k) / 2 = k by omega, show (3 : ℕ) % 2 = 1 by decide, hadd u hu]
    by_cases hlt : u < k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact ⟨fun ⟨_, hv'⟩ ↦ ⟨rfl, Or.inl ⟨hlt, hv'⟩⟩,
        fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, hv'⟩ ↦ ⟨by omega, hv'⟩) fun ⟨_, hu'⟩ ↦ by omega⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      exact ⟨fun ⟨_, hv'⟩ ↦ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩,
        fun ⟨_, h⟩ ↦ h.elim (fun ⟨h', _⟩ ↦ absurd h' hlt) fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [harary3Graph_adj, SimpleGraph.hararyGraph_adj, cycleGraph_adj_iff_val (by omega)]
  dsimp only
  simp only [hmod2, ↓reduceIte, ne_eq, Fin.mk.injEq, and_or_left, hcyc, hchd]

private lemma harary3Graph_even_neighborFinset {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (u : Fin n) :
    let d : Fin n := ⟨(u.val + n / 2) % n, Nat.mod_lt _ (by omega)⟩
    (harary3Graph n).neighborFinset u = insert d ((cycleGraph n).neighborFinset u) ∧
      d ∉ (cycleGraph n).neighborFinset u := by
  intro d; obtain ⟨k, rfl⟩ := heven; have hmod : (k + k) % 2 = 0 := by omega
  have hmod_lt (x : ℕ) (hx : x < 2 * (k + k)) :
      x % (k + k) = if x < k + k then x else x - (k + k) := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show x = (x - (k + k)) + (k + k) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hd_val : d.val = if u.val < k then u.val + k else u.val - k := by
    have := u.isLt; dsimp [d]; rw [show (k + k) / 2 = k by omega, hmod_lt _ (by omega)]
    split_ifs <;> omega
  have hdu : d ≠ u := fun h ↦ by
    have hv := congrArg Fin.val h; rw [hd_val] at hv; split_ifs at hv <;> omega
  have hnot : ¬ (cycleGraph (k + k)).Adj u d := by
    have := u.isLt; rw [cycleGraph_adj_iff_val (by omega), hd_val, hmod_lt _ (by omega),
      hmod_lt _ (by split_ifs <;> omega)]; split_ifs <;> omega
  refine ⟨?_, by simpa [mem_neighborFinset] using hnot⟩
  ext v; simp only [mem_neighborFinset, harary3Graph_adj,
    ite_eq_left_iff.mpr fun h ↦ absurd hmod h, Finset.mem_insert]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim Or.inr fun hch ↦ Or.inl (Fin.ext hch),
    fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨hdu.symm, Or.inr rfl⟩)
      fun hcyc ↦ ⟨(cycleGraph _).ne_of_adj hcyc, Or.inl hcyc⟩⟩

/-- Connectivity, degree, and sparsity bounds for `harary3Graph n` (`5 ≤ n`). -/
theorem harary3Graph_structure {n : ℕ} (hn : 5 ≤ n) :
    (harary3Graph n).Connected ∧ (∀ u : Fin n, (harary3Graph n).degree u ≤ 4) ∧
    matrixSparsity ((harary3Graph n).lapMatrix ℝ) ≤ 5 ∧
    (Even n → (∀ u : Fin n, (harary3Graph n).degree u = 3) ∧
      matrixSparsity ((harary3Graph n).lapMatrix ℝ) = 4) := by
  have hev_deg (heven : Even n) (u : Fin n) : (harary3Graph n).degree u = 3 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨hnb, hnot⟩ := harary3Graph_even_neighborFinset (by omega) heven u
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot,
      card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
  have hdeg : ∀ u : Fin n, (harary3Graph n).degree u ≤ 4 := by
    intro u; by_cases hev : Even n; · exact (hev_deg hev u).le.trans (by decide)
    have hmod : n % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hev (Nat.even_iff.mpr h)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; let k := (m + 3) / 2
    let a₁ : Fin (m + 3) := ⟨if u.val = 0 then k else if u.val < k then u.val + k + 1
      else if u.val = k ∨ u.val = k + 1 then 0 else u.val - (k + 1), by
        have := u.isLt; dsimp [k]; split_ifs <;> omega⟩
    let a₂ : Fin (m + 3) := if u.val = 0 then ⟨k + 1, by omega⟩ else a₁
    have hsub : (harary3Graph (m + 3)).neighborFinset u ⊆
        {a₁, a₂} ∪ (cycleGraph (m + 3)).neighborFinset u := by
      intro v hv; rw [mem_neighborFinset, harary3Graph_adj] at hv
      rcases hv.2 with hc | hch
      · exact Finset.mem_union_right _ ((mem_neighborFinset _ _ _).mpr hc)
      · rw [ite_eq_right_iff.mpr (by omega)] at hch
        refine Finset.mem_union_left _ ?_; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hch with ⟨_, h | h⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          first
          | (right; apply Fin.ext; dsimp [a₂, a₁]; split_ifs <;> omega)
          | (left; apply Fin.ext; dsimp [a₁]; split_ifs <;> omega)
    have hcyc : ((cycleGraph (m + 3)).neighborFinset u).card = 2 := by
      rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_insert_le _ _).trans (by simp)) hcyc.le))
  exact ⟨(connected_cycleGraph (by omega)).mono fun _ _ h ↦ ⟨(cycleGraph n).ne_of_adj h, Or.inl h⟩,
    hdeg, matrixSparsity_lapMatrix_le_of_degree_le _ hdeg, fun hev ↦ ⟨hev_deg hev,
      matrixSparsity_lapMatrix_eq_of_le_of_exists _ (fun v ↦ (hev_deg hev v).le)
        ⟨0, by omega⟩ (hev_deg hev _) (by decide)⟩⟩

/-- Quarter-cut spectral & condition-number bounds for even `harary3Graph n` (`6 ≤ n`). -/
theorem harary3Graph_even_spectral_bounds {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    (harary3Graph n).algebraicConnectivity ≤ 24 / (n : ℝ) ∧
    (n : ℝ) / 12 ≤ finiteConditionNumber ((harary3Graph n).lapMatrix ℝ) := by
  obtain ⟨k, rfl⟩ := heven
  let S₁ : Finset (Fin (k + k)) := Finset.univ.filter fun x ↦ 0 ≤ x.val ∧ x.val < k / 2
  let S₂ : Finset (Fin (k + k)) := Finset.univ.filter fun x ↦ k ≤ x.val ∧ x.val < k + k / 2
  let S := S₁ ∪ S₂
  have hScard : S.card = 2 * (k / 2) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ _ _ ↦ by omega),
      card_fin_Ico (k + k) 0 (k / 2) (by omega) (by omega),
      card_fin_Ico (k + k) k (k + k / 2) (by omega) (by omega)]; omega
  have hSc_add := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hSc_add
  let B₁ : Finset (Fin (k + k)) := {⟨0, by omega⟩, ⟨k, by omega⟩}
  let B₂ : Finset (Fin (k + k)) := {⟨k / 2 - 1, by omega⟩, ⟨k + k / 2 - 1, by omega⟩}
  have hB₁ : B₁.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hB₂ : B₂.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hres := cyclic_supergraph_spectral_bounds (n := k + k) (c := 3) (K := 4) (by omega)
    (by decide) (by decide) (harary3Graph (k + k))
    (fun _ _ h ↦ ⟨(cycleGraph _).ne_of_adj h, Or.inl h⟩)
    S B₁ B₂ (by omega) (by omega) (by omega) (by omega) (by omega) fun u hu v hva hvn ↦ ?_
  · rw [show (2 * ((3 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 24 by norm_num,
      show (((3 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = 12 by norm_num] at hres; exact hres
  · simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le] at hu hvn
    obtain ⟨hnb, _⟩ := harary3Graph_even_neighborFinset (by omega) (Even.add_self k) u
    have hmem : v ∈ (harary3Graph (k + k)).neighborFinset u := (mem_neighborFinset _ _ _).mpr hva
    rw [hnb, Finset.mem_insert] at hmem
    rcases hmem with hv_eq | hv_cyc
    · exfalso; apply hvn; rw [hv_eq]; dsimp; rw [show (k + k) / 2 = k by omega]
      rcases hu with h | ⟨h1, h2⟩
      · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left; rw [show u.val + k = (u.val - k) + (k + k) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    · rw [mem_neighborFinset, cycleGraph_adj_iff_val (by omega)] at hv_cyc
      rcases hv_cyc with h2 | h1
      · right; refine ⟨h2, ?_⟩
        simp only [B₂, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        rw [← h2, Nat.mod_eq_of_lt (by omega)] at hvn; omega
      · left; refine ⟨h1, ?_⟩
        simp only [B₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        by_cases hv_lt : v.val + 1 < k + k
        · rw [Nat.mod_eq_of_lt hv_lt] at h1; omega
        · have := v.isLt; rw [show v.val + 1 = k + k by omega, Nat.mod_self] at h1; omega

/-- Edge-Harary graph $H_{n+1, n}$ on `Fin n` (`4 ≤ n`, Section S.5.A.1 (10)). -/
@[expose, nolint defsWithUnderscore] def hararyEdgeGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (cycleGraph n).Adj u v ∨
    (u ≠ v ∧ ((u.val = 0 ∧ v.val = n / 2) ∨ (v.val = 0 ∧ u.val = n / 2)))
  symm := ⟨fun _ _ h ↦ h.elim (fun hc ↦ Or.inl hc.symm)
    fun ⟨hne, h'⟩ ↦ Or.inr ⟨hne.symm, h'.symm⟩⟩
  loopless := ⟨fun u h ↦ h.elim ((cycleGraph n).loopless.irrefl u) fun ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `hararyEdgeGraph`. -/
@[simp, grind =]
theorem hararyEdgeGraph_adj {n : ℕ} {u v : Fin n} :
    (hararyEdgeGraph n).Adj u v ↔ (cycleGraph n).Adj u v ∨
      (u ≠ v ∧ ((u.val = 0 ∧ v.val = n / 2) ∨ (v.val = 0 ∧ u.val = n / 2))) := Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableRelHararyEdgeGraphAdj (n : ℕ) : DecidableRel (hararyEdgeGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ hararyEdgeGraph_adj

/-- For `4 ≤ n`, `hararyEdgeGraph n` is connected, has `n + 1` edges, degree `≤ 3`, and
Laplacian sparsity `4`. -/
theorem hararyEdgeGraph_structure {n : ℕ} (hn : 4 ≤ n) :
    (hararyEdgeGraph n).Connected ∧ (hararyEdgeGraph n).edgeFinset.card = n + 1 ∧
    (∀ u : Fin n, (hararyEdgeGraph n).degree u ≤ 3) ∧
    matrixSparsity ((hararyEdgeGraph n).lapMatrix ℝ) = 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let u₀ : Fin (m + 3) := ⟨0, by omega⟩; let v₀ : Fin (m + 3) := ⟨(m + 3) / 2, by omega⟩
  have hnot_cyc : ¬ (cycleGraph (m + 3)).Adj u₀ v₀ := by
    rw [cycleGraph_adj_iff_val (by omega)]
    change ¬ ((0 + 1) % (m + 3) = (m + 3) / 2 ∨ ((m + 3) / 2 + 1) % (m + 3) = 0)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hne0 : u₀ ≠ v₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [u₀, v₀] at hv; omega
  have hedge : (hararyEdgeGraph (m + 3)).edgeFinset.card = m + 3 + 1 := by
    have hcyc : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
      have := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
      have hd : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
        simp [cycleGraph_degree_three_le, mul_comm]
      omega
    have hset : (hararyEdgeGraph (m + 3)).edgeFinset =
        insert s(u₀, v₀) (cycleGraph (m + 3)).edgeFinset := by
      ext e; induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, hararyEdgeGraph_adj, Finset.mem_insert,
          Sym2.eq_iff]
        refine ⟨fun h ↦ h.elim Or.inr (fun ⟨_, h'⟩ ↦ h'.elim
          (fun ⟨ha, hb⟩ ↦ Or.inl (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩))
          (fun ⟨hb, ha⟩ ↦ Or.inl (Or.inr ⟨Fin.ext ha, Fin.ext hb⟩))), ?_⟩
        rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hc)
        exacts [Or.inr ⟨hne0, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨hne0.symm, Or.inr ⟨rfl, rfl⟩⟩, Or.inl hc]
    rw [hset, Finset.card_insert_of_notMem (by rw [mem_edgeFinset, mem_edgeSet]; exact hnot_cyc),
      hcyc]
  have hdeg : ∀ u : Fin (m + 3), (hararyEdgeGraph (m + 3)).degree u ≤ 3 := by
    intro u; rw [← card_neighborFinset_eq_degree]
    have hsub : (hararyEdgeGraph (m + 3)).neighborFinset u ⊆
        insert (if u.val = 0 then v₀ else u₀) ((cycleGraph (m + 3)).neighborFinset u) := by
      intro v hv; rw [mem_neighborFinset, hararyEdgeGraph_adj] at hv; rw [Finset.mem_insert]
      rcases hv with hcyc | ⟨_, ⟨hu0, hvh⟩ | ⟨hv0, _⟩⟩
      · exact Or.inr ((cycleGraph (m + 3)).mem_neighborFinset u v |>.mpr hcyc)
      · exact Or.inl (by simp [hu0, v₀, Fin.ext_iff, hvh])
      · exact Or.inl (by simp [show u.val ≠ 0 by omega, u₀, Fin.ext_iff, hv0])
    have hcyc : ((cycleGraph (m + 3)).neighborFinset u).card = 2 := by
      rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  have hdeg0 : (hararyEdgeGraph (m + 3)).degree u₀ = 3 := by
    have hnb0 : (hararyEdgeGraph (m + 3)).neighborFinset u₀ =
        insert v₀ ((cycleGraph (m + 3)).neighborFinset u₀) := by
      ext w; simp only [mem_neighborFinset, hararyEdgeGraph_adj, Finset.mem_insert]
      refine ⟨fun h ↦ h.elim Or.inr (fun ⟨_, h'⟩ ↦ Or.inl (Fin.ext (by
        rcases h' with ⟨_, hb⟩ | ⟨_, ha⟩ <;> dsimp [u₀, v₀] at * <;> omega))),
        fun h ↦ h.elim (fun hw ↦ hw ▸ Or.inr ⟨hne0, Or.inl ⟨rfl, rfl⟩⟩) Or.inl⟩
    rw [← card_neighborFinset_eq_degree, hnb0, Finset.card_insert_of_notMem
      (by rw [mem_neighborFinset]; exact hnot_cyc), card_neighborFinset_eq_degree,
      cycleGraph_degree_three_le]
  exact ⟨(connected_cycleGraph (by omega)).mono fun _ _ h ↦ Or.inl h, hedge, hdeg,
    matrixSparsity_lapMatrix_eq_of_le_of_exists _ hdeg u₀ hdeg0 (by decide)⟩

/-- Half-cut spectral and condition-number bounds for `hararyEdgeGraph n` (`4 ≤ n`). -/
theorem hararyEdgeGraph_spectral_bounds {n : ℕ} (hn : 4 ≤ n) :
    (hararyEdgeGraph n).algebraicConnectivity ≤ 24 / (n : ℝ) ∧
    (n : ℝ) / 12 ≤ finiteConditionNumber ((hararyEdgeGraph n).lapMatrix ℝ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun x ↦ 1 ≤ x.val ∧ x.val < n / 2
  have hScard : S.card = n / 2 - 1 := card_fin_Ico n 1 (n / 2) (by omega) (by omega)
  have hSc_add := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hSc_add
  let B₁ : Finset (Fin n) := {⟨1, by omega⟩}; let B₂ : Finset (Fin n) := {⟨n / 2 - 1, by omega⟩}
  have hB : B₁.card + B₂.card ≤ 2 := by simp [B₁, B₂]
  have hres := cyclic_supergraph_spectral_bounds (n := n) (c := 6) (K := 2) hn (by decide)
    (by decide) (hararyEdgeGraph n) (fun _ _ h ↦ Or.inl h) S B₁ B₂ (by omega) (by omega)
    (by omega) (by omega) hB fun u hu v hva hvn ↦ ?_
  · rw [show (2 * ((6 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 24 by norm_num,
      show (((6 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 12 by norm_num] at hres; exact hres
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hvn
    rw [hararyEdgeGraph_adj] at hva
    rcases hva with hcyc | ⟨_, ⟨hu0, _⟩ | ⟨_, hu0⟩⟩
    · rw [cycleGraph_adj_iff_val (by omega)] at hcyc; rcases hcyc with h2 | h1
      · right; refine ⟨h2, Finset.mem_singleton.mpr (Fin.ext ?_)⟩
        rw [← h2, Nat.mod_eq_of_lt (by omega)] at hvn; dsimp [B₂]; omega
      · left; refine ⟨h1, Finset.mem_singleton.mpr (Fin.ext ?_)⟩
        by_cases hv_lt : v.val + 1 < n
        · rw [Nat.mod_eq_of_lt hv_lt] at h1; dsimp [B₁]; omega
        · have := v.isLt; rw [show v.val + 1 = n by omega, Nat.mod_self] at h1
          dsimp [B₁]; omega
    all_goals omega

/-! ### 4. Balanced Binary and Ternary Trees (`S.5.A.1 (14)`) -/

/-- Canonical balanced binary tree of height `n` (`N = 2 ^ (n + 1) - 1`, S.5.A.1 (14)). -/
@[expose, nolint defsWithUnderscore]
def balancedBinaryTree (n : ℕ) : SimpleGraph (BalancedTreeVertex n (fun _ ↦ 2)) :=
  balancedTree n (fun _ ↦ 2)

/-- Canonical balanced ternary tree of height `n` (`N = (3 ^ (n + 1) - 1) / 2`, S.5.A.1 (14)). -/
@[expose, nolint defsWithUnderscore]
def balancedTernaryTree (n : ℕ) : SimpleGraph (BalancedTreeVertex n (fun _ ↦ 3)) :=
  balancedTree n (fun _ ↦ 3)

@[nolint defsWithUnderscore]
instance instDecidableRelBalancedBinaryTreeAdj (n : ℕ) :
    DecidableRel (balancedBinaryTree n).Adj := instDecidableRelBalancedTreeAdj n (fun _ ↦ 2)

@[nolint defsWithUnderscore]
instance instDecidableRelBalancedTernaryTreeAdj (n : ℕ) :
    DecidableRel (balancedTernaryTree n).Adj := instDecidableRelBalancedTreeAdj n (fun _ ↦ 3)

private lemma levelCard_const (n : ℕ) (r : ℕ+) {k : ℕ} (hk : k ≤ n) :
    levelCard n (fun _ ↦ r) k = (r : ℕ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [levelCard_succ_of_lt (by omega : k < n), ih (by omega), pow_succ]

private lemma balancedTree_const_structure (n : ℕ) (r : ℕ+) (hr : 2 ≤ (r : ℕ)) :
    (balancedTree n (fun _ ↦ r)).IsTree ∧
    ((r : ℕ) - 1) * Fintype.card (BalancedTreeVertex n (fun _ ↦ r)) = (r : ℕ) ^ (n + 1) - 1 ∧
    (∀ v, (balancedTree n (fun _ ↦ r)).degree v ≤ (r : ℕ) + 1) ∧
    matrixSparsity ((balancedTree n (fun _ ↦ r)).lapMatrix ℝ) ≤ (r : ℕ) + 2 ∧
    (2 ≤ n → matrixSparsity ((balancedTree n (fun _ ↦ r)).lapMatrix ℝ) = (r : ℕ) + 2) := by
  have hcard : ((r : ℕ) - 1) * Fintype.card (BalancedTreeVertex n (fun _ ↦ r)) =
      (r : ℕ) ^ (n + 1) - 1 := by
    rw [card_balancedTreeVertex_eq_sum_range, Finset.sum_congr rfl fun k hk ↦
      levelCard_const n r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have h1 : 1 ≤ (r : ℕ) ^ (n + 1) := Nat.one_le_pow _ _ r.pos
    have h2 : 1 ≤ (r : ℕ) := r.pos; zify [h1, h2]; rw [mul_geom_sum ((r : ℕ) : ℤ) (n + 1)]
  have hdeg : ∀ v, (balancedTree n (fun _ ↦ r)).degree v ≤ (r : ℕ) + 1 := by
    intro v; rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (BalancedTreeVertex 0 (fun _ ↦ r)) :=
        ⟨fun a b ↦ BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by omega), by
          have ha : a.idx.val < 1 := by simpa [Fin.eq_zero a.level] using a.idx.isLt
          have hb : b.idx.val < 1 := by simpa [Fin.eq_zero b.level] using b.idx.isLt
          omega⟩⟩
      rw [degree_eq_zero_of_subsingleton]; omega
    · obtain ⟨h0, hj, hl⟩ := ((balancedTree_isTree n _).isBalancedTree_iff_degree (l := n) hn
        (fun _ ↦ r)).mp (IsTree.isBalancedTree_balancedTree n _)
      by_cases hv0 : (balancedTree n (fun _ ↦ r)).vertexLength (balancedTreeRoot n _) v = 0
      · rw [(balancedTree_isTree n _).vertexLength_eq_zero_iff.mp hv0, h0]; omega
      · by_cases hvn : (balancedTree n (fun _ ↦ r)).vertexLength (balancedTreeRoot n _) v = n
        · rw [hl v hvn]; omega
        · rw [hj ⟨_, lt_of_le_of_ne ((IsTree.isBalancedTree_balancedTree n _).1 v) hvn⟩ v
            (Nat.pos_of_ne_zero hv0) rfl]
  refine ⟨balancedTree_isTree n _, hcard, hdeg, matrixSparsity_lapMatrix_le_of_degree_le _ hdeg,
    fun h2 ↦ ?_⟩
  obtain ⟨_, hj, _⟩ := ((balancedTree_isTree n _).isBalancedTree_iff_degree (l := n) (by omega)
    (fun _ ↦ r)).mp (IsTree.isBalancedTree_balancedTree n _)
  let v₁ : BalancedTreeVertex n (fun _ ↦ r) :=
    ⟨⟨1, by omega⟩, ⟨0, by rw [levelCard_const n r (by omega)]; exact pow_pos r.pos 1⟩⟩
  exact matrixSparsity_lapMatrix_eq_of_le_of_exists _ hdeg v₁
    (hj ⟨1, by omega⟩ v₁ (by simp) (by simp [v₁])) (by omega)

/-- `balancedBinaryTree n` is a tree with `2 ^ (n + 1) - 1` vertices, degree `≤ 3`, and
Laplacian sparsity `≤ 4` (`= 4` when `2 ≤ n`). -/
theorem balancedBinaryTree_structure (n : ℕ) :
    (balancedBinaryTree n).IsTree ∧
    Fintype.card (BalancedTreeVertex n (fun _ ↦ 2)) = 2 ^ (n + 1) - 1 ∧
    (∀ v, (balancedBinaryTree n).degree v ≤ 3) ∧
    matrixSparsity ((balancedBinaryTree n).lapMatrix ℝ) ≤ 4 ∧
    (2 ≤ n → matrixSparsity ((balancedBinaryTree n).lapMatrix ℝ) = 4) := by
  have h := balancedTree_const_structure n 2 (by decide)
  simp only [PNat.val_ofNat, Nat.reduceSub, one_mul, Nat.reduceAdd] at h
  dsimp [balancedBinaryTree]
  exact ⟨h.1, h.2.1, h.2.2.1, by convert h.2.2.2.1, fun h2 ↦ by convert h.2.2.2.2 h2⟩

/-- `balancedTernaryTree n` is a tree with `2 * |V| = 3 ^ (n + 1) - 1`, degree `≤ 4`, and
Laplacian sparsity `≤ 5` (`= 5` when `2 ≤ n`). -/
theorem balancedTernaryTree_structure (n : ℕ) :
    (balancedTernaryTree n).IsTree ∧
    2 * Fintype.card (BalancedTreeVertex n (fun _ ↦ 3)) = 3 ^ (n + 1) - 1 ∧
    (∀ v, (balancedTernaryTree n).degree v ≤ 4) ∧
    matrixSparsity ((balancedTernaryTree n).lapMatrix ℝ) ≤ 5 ∧
    (2 ≤ n → matrixSparsity ((balancedTernaryTree n).lapMatrix ℝ) = 5) := by
  have h := balancedTree_const_structure n 3 (by decide)
  simp only [PNat.val_ofNat, Nat.reduceSub, Nat.reduceAdd] at h
  dsimp [balancedTernaryTree]
  exact ⟨h.1, h.2.1, h.2.2.1, by convert h.2.2.2.1, fun h2 ↦ by convert h.2.2.2.2 h2⟩

private lemma balancedTree_const_spectral_bounds {n : ℕ} (hn : 1 ≤ n) (r : ℕ+)
    (hr : 2 ≤ (r : ℕ)) :
    (balancedTree n (fun _ ↦ r)).algebraicConnectivity ≤ 2 / ∑ k ∈ Finset.range n, ((r : ℝ)) ^ k ∧
    ∑ k ∈ Finset.range n, ((r : ℝ)) ^ k ≤
      finiteConditionNumber ((balancedTree n (fun _ ↦ r)).lapMatrix ℝ) := by
  let c : Fin n → ℕ+ := fun _ ↦ r; let V := BalancedTreeVertex n c; let G := balancedTree n c
  let S : Finset V := Finset.univ.filter fun v ↦
    1 ≤ v.level.val ∧ v.idx.val < (r : ℕ) ^ (v.level.val - 1)
  have hS_card : S.card = ∑ k ∈ Finset.range n, (r : ℕ) ^ k := by
    have hsig : Fintype.card (Σ k : Fin n, Fin ((r : ℕ) ^ k.val)) =
        ∑ k ∈ Finset.range n, (r : ℕ) ^ k := by simp [Fintype.card_sigma, Fin.sum_univ_eq_sum_range]
    rw [← hsig, ← Finset.card_univ]; symm
    exact Finset.card_bij (fun (p : Σ k : Fin n, Fin ((r : ℕ) ^ k.val)) _ ↦
        ⟨⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val, by
          rw [levelCard_const n r (Nat.succ_le_of_lt p.1.isLt)]
          exact p.2.isLt.trans_le (Nat.pow_le_pow_right r.pos (Nat.le_succ _))⟩⟩)
      (fun p _ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by simp, by simp⟩)
      (fun ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ h ↦ by
        have hv := BalancedTreeVertex.ext_iff_val.mp h
        have h1 : k₁ = k₂ := Fin.ext (by have := congrArg Fin.val hv.1; dsimp at this; omega)
        subst h1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hv.2)))
      (fun v hv ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv; have := v.level.isLt
        exact ⟨⟨⟨v.level.val - 1, by omega⟩, ⟨v.idx.val, hv.2⟩⟩, Finset.mem_univ _,
          BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by dsimp; omega), rfl⟩⟩)
  let c₀ : V := ⟨⟨1, by omega⟩, ⟨0, by rw [levelCard_const n r hn]; exact pow_pos r.pos 1⟩⟩
  let rt : V := balancedTreeRoot n c
  have hNV : Fintype.card V ≤ 2 * Sᶜ.card := by
    have hcardV : Fintype.card V = ∑ k ∈ Finset.range (n + 1), (r : ℕ) ^ k := by
      rw [card_balancedTreeVertex_eq_sum_range]
      exact Finset.sum_congr rfl fun k hk ↦
        levelCard_const n r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have h2S : 2 * S.card ≤ Fintype.card V := by
      rw [hS_card, hcardV, Finset.sum_range_succ', Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum fun k _ ↦ by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ hr) (Nat.le_add_right _ 1)
    have hadd := Finset.card_add_card_compl S; omega
  have hstep : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = c₀ ∧ w = rt := by
    intro u hu w hw_not hadj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw_not
    rcases balancedTree_adj_iff.mp hadj with ⟨hl, hdiv⟩ | ⟨hl, hdiv⟩
    · exfalso; apply hw_not
      have hpow : (r : ℕ) ^ (w.level.val - 1) = (r : ℕ) ^ (u.level.val - 1) * (r : ℕ) := by
        rw [← pow_succ, show u.level.val - 1 + 1 = w.level.val - 1 by omega]
      exact ⟨by omega, hpow ▸ (Nat.div_lt_iff_lt_mul r.pos).mp (hdiv.symm ▸ hu.2)⟩
    · by_cases hw0 : w.level.val = 0
      · have hui : u.idx.val = 0 := by
          have : u.idx.val < (r : ℕ) ^ 0 := (show u.level.val - 1 = 0 by omega) ▸ hu.2
          simpa using this
        have hwi : w.idx.val = 0 := by
          have := w.idx.isLt; have : levelCard n c w.level.val = 1 := by rw [hw0, levelCard_zero]
          omega
        exact ⟨BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by dsimp [c₀]; omega), hui⟩,
          BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hw0, hwi⟩⟩
      · exfalso; apply hw_not
        have hpow : (r : ℕ) ^ (u.level.val - 1) = (r : ℕ) * (r : ℕ) ^ (w.level.val - 1) := by
          rw [← pow_succ', show w.level.val - 1 + 1 = u.level.val - 1 by omega]
        refine ⟨by omega, ?_⟩; dsimp [c] at hdiv; rw [← hdiv]
        exact Nat.div_lt_of_lt_mul (hpow ▸ hu.2)
  have hadj0 : G.Adj c₀ rt := balancedTree_adj_iff.mpr (Or.inr ⟨by simp [c₀, rt], by simp [c₀, rt]⟩)
  have hac := algebraicConnectivity_le_of_bridge G S c₀ rt (by simp [S, c₀]) (by simp [S, rt])
    hadj0 hstep
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c₀, by simp [S, c₀]⟩)
  have hSc_pos : (0 : ℝ) < Sᶜ.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨rt, Finset.mem_compl.mpr (by simp [S, rt])⟩)
  have hdiv : (Fintype.card V : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ)) ≤ 2 / (S.card : ℝ) := by
    have hNV' : (Fintype.card V : ℝ) ≤ 2 * (Sᶜ.card : ℝ) := by exact_mod_cast hNV
    rw [div_le_div_iff₀ (mul_pos hS_pos hSc_pos) hS_pos]; nlinarith
  have hac_bd : G.algebraicConnectivity ≤ 2 / ∑ k ∈ Finset.range n, ((r : ℝ)) ^ k :=
    hac.trans (hdiv.trans_eq (by rw [hS_card]; push_cast; rfl))
  have hκ := finiteConditionNumber_ge_of_adj_of_ac_le ⟨⟨c₀, rt, G.ne_of_adj hadj0⟩⟩
    (balancedTree_isTree n _).connected hadj0 hac_bd
  exact ⟨hac_bd, by rwa [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num)] at hκ⟩

/-- Spectral & condition-number bounds for `balancedBinaryTree n` and `balancedTernaryTree n`. -/
theorem balancedTrees_spectral_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((balancedBinaryTree n).algebraicConnectivity ≤ 2 / ((2 : ℝ) ^ n - 1) ∧
      (2 : ℝ) ^ n - 1 ≤ finiteConditionNumber ((balancedBinaryTree n).lapMatrix ℝ)) ∧
    ((balancedTernaryTree n).algebraicConnectivity ≤ 4 / ((3 : ℝ) ^ n - 1) ∧
      ((3 : ℝ) ^ n - 1) / 2 ≤ finiteConditionNumber ((balancedTernaryTree n).lapMatrix ℝ)) := by
  have h2 := balancedTree_const_spectral_bounds hn 2 (by decide)
  have h3 := balancedTree_const_spectral_bounds hn 3 (by decide)
  have hg2 : ∑ k ∈ Finset.range n, ((2 : ℝ)) ^ k = (2 : ℝ) ^ n - 1 := by
    have := mul_geom_sum (2 : ℝ) n; linarith
  have hg3 : ∑ k ∈ Finset.range n, ((3 : ℝ)) ^ k = ((3 : ℝ) ^ n - 1) / 2 := by
    have := mul_geom_sum (3 : ℝ) n; linarith
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at h2 h3; rw [hg2] at h2; rw [hg3] at h3
  exact ⟨h2, ⟨h3.1.trans_eq (by field_simp; ring), h3.2⟩⟩

/-! ### 5. Binomial Tree $B_n$ (`S.5.A.1 (15)`) -/

/-- Canonical root of the binomial tree of order `n`: the all-`false` tuple `Fin n → Bool`. -/
@[expose, nolint defsWithUnderscore]
def binomialTreeRoot (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Set of `true` coordinates of a vertex `x : Fin n → Bool`. -/
@[expose, nolint defsWithUnderscore]
def binomialTreeTrueSet {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ x k = true

/-- Nonemptiness of `binomialTreeTrueSet x` when `x ≠ binomialTreeRoot n`. -/
lemma binomialTreeTrueSet_nonempty {n : ℕ} {x : Fin n → Bool}
    (hx : x ≠ binomialTreeRoot n) : (binomialTreeTrueSet x).Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; apply hx; ext k
  have hk : k ∉ binomialTreeTrueSet x := by rw [hne]; simp
  simp only [binomialTreeTrueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact Bool.eq_false_iff.mpr hk

/-- Parent pointer in $B_n$ (`Fin n → Bool`): flips the smallest `k` with `x k = true`. -/
@[expose, nolint defsWithUnderscore]
def binomialTreeParent {n : ℕ} (x : Fin n → Bool) (hx : x ≠ binomialTreeRoot n) : Fin n → Bool :=
  Function.update x ((binomialTreeTrueSet x).min' (binomialTreeTrueSet_nonempty hx)) false

private lemma card_binomialTreeTrueSet_parent {n : ℕ} (x : Fin n → Bool)
    (hx : x ≠ binomialTreeRoot n) :
    (binomialTreeTrueSet (binomialTreeParent x hx)).card + 1 = (binomialTreeTrueSet x).card := by
  let k₀ := (binomialTreeTrueSet x).min' (binomialTreeTrueSet_nonempty hx)
  have hmem (y : Fin n → Bool) (j : Fin n) : j ∈ binomialTreeTrueSet y ↔ y j = true := by
    simp [binomialTreeTrueSet]
  have her : binomialTreeTrueSet (binomialTreeParent x hx) = (binomialTreeTrueSet x).erase k₀ := by
    ext j; rw [Finset.mem_erase, hmem, hmem]; dsimp [binomialTreeParent]
    by_cases hj : j = k₀ <;> [subst hj; skip] <;> simp [*, k₀]
  rw [her, Finset.card_erase_add_one (Finset.min'_mem _ _)]

/-- Binomial tree $B_n$ on `Fin n → Bool` (`N = 2^n` vertices, Section S.5.A.1 (15)). -/
@[expose, nolint defsWithUnderscore]
def binomialTree (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := (∃ hx : x ≠ binomialTreeRoot n, binomialTreeParent x hx = y) ∨
    (∃ hy : y ≠ binomialTreeRoot n, binomialTreeParent y hy = x)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hx, h⟩ | ⟨hx, h⟩ <;>
      have hc := card_binomialTreeTrueSet_parent x hx <;> rw [h] at hc <;> omega⟩

/-- Adjacency characterization for `binomialTree`. -/
@[simp, grind =]
theorem binomialTree_adj {n : ℕ} {x y : Fin n → Bool} :
    (binomialTree n).Adj x y ↔ (∃ hx : x ≠ binomialTreeRoot n, binomialTreeParent x hx = y) ∨
      (∃ hy : y ≠ binomialTreeRoot n, binomialTreeParent y hy = x) := Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableRelBinomialTreeAdj (n : ℕ) : DecidableRel (binomialTree n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ binomialTree_adj

/-- `binomialTree n` is a connected tree on `2 ^ n` vertices with `2 ^ n - 1` edges. -/
theorem binomialTree_isTree_and_counts (n : ℕ) :
    (binomialTree n).Connected ∧ Fintype.card (Fin n → Bool) = 2 ^ n ∧
    (binomialTree n).edgeFinset.card + 1 = 2 ^ n ∧ (binomialTree n).IsTree := by
  have hconn : (binomialTree n).Connected := by
    have hreach : ∀ m : ℕ, ∀ x : Fin n → Bool, (binomialTreeTrueSet x).card = m →
        (binomialTree n).Reachable x (binomialTreeRoot n) := by
      intro m; induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro x _; by_cases hx : x = binomialTreeRoot n
        · exact hx ▸ Reachable.refl _
        · exact (Adj.reachable (Or.inl ⟨hx, rfl⟩)).trans
            (ih _ (by linarith [card_binomialTreeTrueSet_parent x hx]) _ rfl)
    exact ⟨fun x y ↦ (hreach _ x rfl).trans (hreach _ y rfl).symm⟩
  have hcardV : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hedges : (binomialTree n).edgeFinset.card + 1 = 2 ^ n := by
    have hbij : (Finset.univ.erase (binomialTreeRoot n)).card =
        (binomialTree n).edgeFinset.card := by
      refine Finset.card_bij (fun x hx ↦ s(x, binomialTreeParent x (Finset.mem_erase.mp hx).1))
        (fun x hx ↦ by rw [mem_edgeFinset]; exact Or.inl ⟨(Finset.mem_erase.mp hx).1, rfl⟩)
        (fun x hx y hy hxy ↦ by
          rw [Sym2.eq_iff] at hxy; rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · have hcx := h2 ▸ card_binomialTreeTrueSet_parent x (Finset.mem_erase.mp hx).1
            have hcy := h1 ▸ card_binomialTreeTrueSet_parent y (Finset.mem_erase.mp hy).1; omega)
        (fun e he ↦ by
          induction e using Sym2.inductionOn with
          | _ a b =>
            rw [mem_edgeFinset, mem_edgeSet, binomialTree_adj] at he
            rcases he with ⟨ha, hab⟩ | ⟨hb, hba⟩
            · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, by rw [hab]⟩
            · exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, by rw [hba, Sym2.eq_swap]⟩)
    rw [← hbij, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, hcardV]
  exact ⟨hconn, hcardV, hedges, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      hedges, hcardV]⟩⟩

private lemma binomialTree_adj_update_root (n : ℕ) (k : Fin n) :
    (binomialTree n).Adj (Function.update (binomialTreeRoot n) k true) (binomialTreeRoot n) := by
  let x := Function.update (binomialTreeRoot n) k true
  have hne : x ≠ binomialTreeRoot n := fun h ↦ by
    have hk := congrFun h k; simp [x, binomialTreeRoot] at hk
  rw [binomialTree_adj]; left; refine ⟨hne, ?_⟩
  have hset : binomialTreeTrueSet x = {k} := by
    ext j; by_cases hj : j = k <;> simp [binomialTreeTrueSet, x, binomialTreeRoot, hj]
  ext j; dsimp [binomialTreeParent]; rw [show (binomialTreeTrueSet x).min' _ = k by simp [hset]]
  by_cases hj : j = k <;> simp [binomialTreeRoot, hj]

/-- Degree and Laplacian sparsity of `binomialTree n`: `degree ≤ n`, root degree `n`, and
sparsity `n + 1` for `1 ≤ n`. -/
theorem binomialTree_degree_and_sparsity (n : ℕ) :
    (∀ y : Fin n → Bool, (binomialTree n).degree y ≤ n) ∧
    (binomialTree n).degree (binomialTreeRoot n) = n ∧
    (1 ≤ n → matrixSparsity ((binomialTree n).lapMatrix ℝ) = n + 1) := by
  have hle : ∀ y : Fin n → Bool, (binomialTree n).degree y ≤ n := by
    intro y; rw [← card_neighborFinset_eq_degree]
    have hsub : (binomialTree n).neighborFinset y ⊆
        Finset.univ.image (fun k : Fin n ↦ Function.update y k (!(y k))) := by
      intro z hz; rw [mem_neighborFinset, binomialTree_adj] at hz
      rcases hz with ⟨hy, rfl⟩ | ⟨hz, hyz⟩
      · let k₀ := (binomialTreeTrueSet y).min' (binomialTreeTrueSet_nonempty hy)
        have hyk : y k₀ = true :=
          (Finset.mem_filter.mp (Finset.min'_mem (binomialTreeTrueSet y) _)).2
        exact Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, by simp [binomialTreeParent, k₀, hyk]⟩
      · let k₀ := (binomialTreeTrueSet z).min' (binomialTreeTrueSet_nonempty hz)
        have hzk : z k₀ = true :=
          (Finset.mem_filter.mp (Finset.min'_mem (binomialTreeTrueSet z) _)).2
        refine Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, ?_⟩
        rw [← hyz]; ext j; by_cases hj : j = k₀ <;> simp [binomialTreeParent, k₀, hj, hzk]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hroot : (binomialTree n).degree (binomialTreeRoot n) = n := by
    refine le_antisymm (hle _) ?_; rw [← card_neighborFinset_eq_degree]
    let f : Fin n → Fin n → Bool := fun k ↦ Function.update (binomialTreeRoot n) k true
    have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
      have hk := congrFun h k₁; by_contra hne
      simp [f, Function.update_of_ne hne, binomialTreeRoot] at hk
    have hcard := Finset.card_le_card (s := Finset.univ.image f)
      (t := (binomialTree n).neighborFinset (binomialTreeRoot n)) fun z hz ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
        exact (mem_neighborFinset _ _ _).mpr (binomialTree_adj_update_root n k).symm
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact ⟨hle, hroot, fun hn ↦ matrixSparsity_lapMatrix_eq_of_le_of_exists _ hle _ hroot hn⟩

/-- Exponential $\Omega(N)$ condition-number and Fiedler bounds for `binomialTree n` (`1 ≤ n`). -/
theorem binomialTree_spectral_bounds {n : ℕ} (hn : 1 ≤ n) :
    (binomialTree n).algebraicConnectivity ≤ 4 / (2 : ℝ) ^ n ∧
    (2 : ℝ) ^ (n - 1) ≤ finiteConditionNumber ((binomialTree n).lapMatrix ℝ) := by
  let kLast : Fin n := ⟨n - 1, by omega⟩
  let rt := binomialTreeRoot n; let eLast := Function.update rt kLast true
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ x kLast = true
  have hcard_eq : S.card = Sᶜ.card := Finset.card_bij (fun x _ ↦ Function.update x kLast false)
    (fun _ _ ↦ by simp [S])
    (fun x hx y hy h ↦ by
      ext j; by_cases hj : j = kLast
      · subst hj; exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      · have := congrFun h j; simpa [Function.update_of_ne hj] using this)
    (fun y hy ↦ ⟨Function.update y kLast true, by simp [S], by
      ext j; by_cases hj : j = kLast
      · subst hj; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S]
          at hy
        simp [Bool.eq_false_iff.mpr hy]
      · simp [Function.update_of_ne hj]⟩)
  have hpowN : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hScard : S.card = 2 ^ (n - 1) ∧ Sᶜ.card = 2 ^ (n - 1) := by
    have hadd := Finset.card_add_card_compl S
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hpowN] at hadd; omega
  have hcut : ∀ a ∈ S, ∀ b ∉ S, (binomialTree n).Adj a b → a = eLast ∧ b = rt := by
    rintro a ha b hb (⟨ha0, rfl⟩ | ⟨hb0, hba⟩)
    · have ha_true : a kLast = true := (Finset.mem_filter.mp ha).2
      have hb_false : binomialTreeParent a ha0 kLast = false := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hb
        exact Bool.eq_false_iff.mpr hb
      let k₀ := (binomialTreeTrueSet a).min' (binomialTreeTrueSet_nonempty ha0)
      have hk_eq : kLast = k₀ := by
        by_contra hnk
        have : binomialTreeParent a ha0 kLast = a kLast := by
          dsimp [binomialTreeParent]; exact Function.update_of_ne hnk false a
        rw [ha_true, hb_false] at this; exact Bool.false_ne_true this
      have ha_eq : a = eLast := by
        ext j; by_cases hj : j = kLast
        · subst hj; simp [eLast, ha_true]
        · have hj_lt : j < k₀ := by
            rw [← hk_eq]; change j.val < kLast.val; have := j.isLt
            have : j.val ≠ kLast.val := fun h ↦ hj (Fin.ext h); dsimp [kLast] at *; omega
          have hnot : j ∉ binomialTreeTrueSet a :=
            fun hm ↦ not_lt.mpr (Finset.min'_le _ _ hm) hj_lt
          simp only [binomialTreeTrueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp [eLast, hj, rt, binomialTreeRoot, Bool.eq_false_iff.mpr hnot]
      refine ⟨ha_eq, ?_⟩
      ext j; change Function.update a k₀ false j = rt j; rw [← hk_eq, ha_eq]
      by_cases hj : j = kLast <;> simp [eLast, rt, binomialTreeRoot, hj]
    · exfalso; apply hb; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_true : a kLast = true := (Finset.mem_filter.mp ha).2
      rw [← hba] at ha_true; dsimp [binomialTreeParent] at ha_true
      by_cases hk : kLast = (binomialTreeTrueSet b).min' (binomialTreeTrueSet_nonempty hb0)
      · rw [hk, Function.update_self] at ha_true; exact absurd ha_true Bool.false_ne_true
      · rwa [Function.update_of_ne hk] at ha_true
  have hac := algebraicConnectivity_le_of_bridge (binomialTree n) S eLast rt (by simp [S, eLast])
    (by simp [S, rt, binomialTreeRoot]) (binomialTree_adj_update_root n kLast) hcut
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hScard.1, hScard.2] at hac
  have hpowR : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by exact_mod_cast hpowN
  have hac_bd : (binomialTree n).algebraicConnectivity ≤ 4 / (2 : ℝ) ^ n :=
    hac.trans_eq (by push_cast; rw [hpowR]; field_simp; ring)
  have hne : eLast ≠ rt := fun h ↦ by
    have hk := congrFun h kLast; simp [eLast, rt, binomialTreeRoot] at hk
  have hκ := finiteConditionNumber_ge_of_adj_of_ac_le ⟨⟨eLast, rt, hne⟩⟩
    (binomialTree_isTree_and_counts n).1 (binomialTree_adj_update_root n kLast) hac_bd
  exact ⟨hac_bd, by rwa [show 2 / (4 / (2 : ℝ) ^ n) = (2 : ℝ) ^ (n - 1) by
    rw [hpowR]; field_simp; ring] at hκ⟩

/-! ### 6. Spectral Expanders, Ramanujan Graphs, and Random Graph Models (`S.5.A.2`) -/

section ExpandersAndRandomModels
open ProbabilityTheory MeasureTheory

private lemma dotProduct_lapMatrix_bounds_of_isSpectralExpander {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) {u : V → ℝ} (hu : ∑ v : V, u v = 0) :
    ((d : ℝ) - μ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) ∧
      u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) ≤ ((d : ℝ) + μ) * (u ⬝ᵥ u) := by
  have hbil := hG.toDigraph_isSpectralExpander.bilinear_bound_real hu hu
  have hadj : ∑ a : V, ∑ b : V, G.toDigraph.adjMatrix ℝ a b * u a * u b =
      u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    classical rw [Digraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj a b <;> simp [h]
  have hsqrt : Real.sqrt (∑ a : V, u a ^ 2) * Real.sqrt (∑ b : V, u b ^ 2) = u ⬝ᵥ u := by
    rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp [dotProduct, sq]
  rw [mul_assoc, hadj, hsqrt] at hbil
  have hquad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = (d : ℝ) * (u ⬝ᵥ u) - u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    have hL : G.lapMatrix ℝ *ᵥ u = (d : ℝ) • u - G.adjMatrix ℝ *ᵥ u := by
      ext v; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lapMatrix_mulVec_apply,
        adjMatrix_mulVec_apply, hG.isRegularOfDegree.degree_eq v]
    rw [hL, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have habs := abs_le.mp hbil; rw [hquad]; constructor <;> linarith

/-- Spectral-gap upper bound `G.maxLapEigenvalue ≤ d + μ` and degree bound `≤ 2 * d`. -/
theorem maxLapEigenvalue_le_of_isSpectralExpander {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) :
    G.maxLapEigenvalue ≤ (d : ℝ) + μ ∧ G.maxLapEigenvalue ≤ 2 * (d : ℝ) := by
  classical
  refine ⟨?_, maxLapEigenvalue_le_two_mul_of_forall_degree_le G
    fun v ↦ (hG.isRegularOfDegree.degree_eq v).le⟩
  let _ : Nonempty V := hG.nonempty; let hH := G.isHermitian_lapMatrix ℝ
  let i₀ : V :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) ⟨0, Fintype.card_pos⟩
  let y : V → ℝ := ⇑(hH.eigenvectorBasis i₀); let z : V → ℝ := Matrix.centeringProj V *ᵥ y
  have hy1 : y ⬝ᵥ y = 1 := by
    have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 i₀]; simp
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
  have hymax : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = G.maxLapEigenvalue := by
    rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hy1, mul_one,
      maxLapEigenvalue_def]
    split_ifs with h
    · simp [Matrix.IsHermitian.eigenvalues, i₀]
    · exact absurd Fintype.card_pos h
  have hq_eq : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
    calc y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y)
        = y ⬝ᵥ ((Matrix.centeringProj V * (G.lapMatrix ℝ * Matrix.centeringProj V)) *ᵥ y) := by
            rw [G.lapMatrix_mul_centeringProj, G.centeringProj_mul_lapMatrix]
      _ = (y ᵥ* (Matrix.centeringProj V)ᵀ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
            simp only [z, ← Matrix.mulVec_mulVec, (Matrix.isSymm_centeringProj V).eq,
              Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by rw [Matrix.vecMul_transpose]
  have hhi := (dotProduct_lapMatrix_bounds_of_isSpectralExpander hG
    (Matrix.sum_centeringProj_mulVec V y)).2
  have hzz : z ⬝ᵥ z ≤ y ⬝ᵥ y := by
    simpa [dotProduct, sq] using Matrix.sum_sq_centeringProj_mulVec_le V y
  calc G.maxLapEigenvalue = z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := hymax.symm.trans hq_eq
    _ ≤ ((d : ℝ) + μ) * (z ⬝ᵥ z) := hhi
    _ ≤ ((d : ℝ) + μ) * (y ⬝ᵥ y) :=
        mul_le_mul_of_nonneg_left hzz (add_nonneg (Nat.cast_nonneg d) hG.nonneg)
    _ = (d : ℝ) + μ := by rw [hy1, mul_one]

/-- Spectral-gap algebraic connectivity, sparsity, and condition-number bounds (`S.5.A.2 (1)`). -/
theorem spectralExpander_laplacian_bounds {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) :
    (d : ℝ) - μ ≤ G.algebraicConnectivity ∧
    (0 < d → matrixSparsity (G.lapMatrix ℝ) = d + 1) ∧
    (μ < (d : ℝ) →
      finiteConditionNumber (G.lapMatrix ℝ) ≤ ((d : ℝ) + μ) / ((d : ℝ) - μ) ∧
      finiteConditionNumber (G.lapMatrix ℝ) ≤ (2 * (d : ℝ)) / ((d : ℝ) - μ)) := by
  have ha : (d : ℝ) - μ ≤ G.algebraicConnectivity := by
    obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    simpa [heig, dotProduct_comm, dotProduct_smul, hdot] using
      (dotProduct_lapMatrix_bounds_of_isSpectralExpander hG hu0).1
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨ha, fun hd ↦ matrixSparsity_lapMatrix_eq_of_le_of_exists G
    (fun v ↦ (hG.isRegularOfDegree.degree_eq v).le) v₀ (hG.isRegularOfDegree.degree_eq v₀) hd,
    fun hμd ↦ ?_⟩
  rw [finiteConditionNumber_lapMatrix_of_connected G hG.connected]
  have hpos : 0 < (d : ℝ) - μ := sub_pos.mpr hμd
  exact ⟨div_le_div₀ (add_nonneg (Nat.cast_nonneg d) hG.nonneg)
      (maxLapEigenvalue_le_of_isSpectralExpander hG).1 hpos ha,
    div_le_div₀ (by positivity) (maxLapEigenvalue_le_of_isSpectralExpander hG).2 hpos ha⟩

/-- Specialization to `6`-regular Ramanujan graphs (`μ = 2 * √5 < 6`, Section S.5.A.2 (1)). -/
theorem ramanujanSix_matrixSparsity_and_condition {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsSpectralExpander 6 (2 * Real.sqrt 5)) :
    matrixSparsity (G.lapMatrix ℝ) = 7 ∧
      finiteConditionNumber (G.lapMatrix ℝ) ≤ (6 + 2 * Real.sqrt 5) / (6 - 2 * Real.sqrt 5) := by
  have hlt : 2 * Real.sqrt 5 < (6 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hb := spectralExpander_laplacian_bounds hG
  exact ⟨hb.2.1 (by decide), by simpa using (hb.2.2 hlt).1⟩

/-- Existence of constant-sparsity/condition-number expander families (`S.5.A.2 (1)`). -/
theorem exists_constant_sparsity_and_condition_expander_family {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (d : ℕ), 1 ≤ d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, ((1 - δ) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) ∧ 2 ≤ n ∧
        ∃ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
          matrixSparsity (G.lapMatrix ℝ) = d + 1 ∧
          finiteConditionNumber (G.lapMatrix ℝ) ≤ (1 + ε) / (1 - ε) := by
  obtain ⟨d, hd, N₁, hfam⟩ := exists_isSpectralExpander_family hε0 hδ0 hδ1
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) / (1 - δ))
  refine ⟨d, hd, max N₁ K, fun N hN ↦ ?_⟩
  obtain ⟨n, ⟨hn_lo, hn_hi⟩, G, hG⟩ := hfam N ((le_max_left _ _).trans hN)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hNK : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
  have h2K : 2 < (1 - δ) * (K : ℝ) := (div_lt_iff₀ h1δ).mp hK |>.trans_eq (mul_comm _ _)
  have hn2 : 2 ≤ n := by exact_mod_cast (by nlinarith : (2 : ℝ) < (n : ℝ)).le
  refine ⟨n, ⟨hn_lo, hn_hi⟩, hn2, G, fun [DecidableRel G.Adj] ↦ ?_⟩
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb := spectralExpander_laplacian_bounds hG
  have hrat : ((d : ℝ) + ε * (d : ℝ)) / ((d : ℝ) - ε * (d : ℝ)) = (1 + ε) / (1 - ε) := by
    field_simp [hd_pos.ne']
  exact ⟨hb.2.1 hd, (hb.2.2 (by nlinarith : ε * (d : ℝ) < (d : ℝ))).1.trans_eq hrat⟩

/-- Erdős–Rényi model `binomialRandomMeasure` (`S.5.A.2 (5)`): coincides with `G(V, p)`, satisfies
`matrixSparsity ≤ |V|`, and at `p = 1` a.s. has `sparsity = |V|` and `κ = 1`. -/
theorem binomialRandom_sparsity_and_complete {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] (p : unitInterval) :
    binomialRandomMeasure V p = G(V, p) ∧
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      matrixSparsity (G.lapMatrix ℝ) ≤ Fintype.card V) ∧
    (∀ᵐ G ∂binomialRandomMeasure V 1, ∀ [DecidableRel G.Adj],
      matrixSparsity (G.lapMatrix ℝ) = Fintype.card V ∧
      finiteConditionNumber (G.lapMatrix ℝ) = 1) := by
  refine ⟨binomialRandomMeasure_eq_binomialRandom V p,
    fun G _ ↦ matrixSparsity_le_card_col (G.lapMatrix ℝ), ?_⟩
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure V 1,
    ae_iff_inhomogeneousRandomMeasure]
  intro G hG _
  have htop : G = ⊤ := by
    ext u v; refine ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ ?_⟩; by_contra hnot
    have := (inhomogeneousWeight_pos_iff.mp hG).2 s(u, v)
      (by simpa using huv) (by simpa [mem_edgeSet] using hnot)
    norm_num at this
  subst htop
  have hconn : (⊤ : SimpleGraph V).Connected := ⟨fun u v ↦ by
    by_cases h : u = v <;> [exact h ▸ Reachable.refl _; exact Adj.reachable h]⟩
  have hdeg (v : V) : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree,
      show (⊤ : SimpleGraph V).neighborFinset v = {v}ᶜ by ext w; simp [ne_comm],
      Finset.card_compl, Finset.card_singleton]
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V); have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hsp : matrixSparsity ((⊤ : SimpleGraph V).lapMatrix ℝ) = Fintype.card V := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V)] using
      matrixSparsity_lapMatrix_eq_of_le_of_exists (⊤ : SimpleGraph V)
        (fun v ↦ (hdeg v).le) v₀ (hdeg v₀) (by omega)
  have hκ : finiteConditionNumber ((⊤ : SimpleGraph V).lapMatrix ℝ) = 1 := by
    rw [finiteConditionNumber_lapMatrix_of_connected (⊤ : SimpleGraph V) hconn,
      maxLapEigenvalue_top, algebraicConnectivity_top,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact ⟨hsp, hκ⟩

/-- Inhomogeneous random graph bridges (`S.5.A.2 (6), (10)`): constant probabilities recover
`binomialRandomMeasure` / `G(V, q)`, expected edge count equals `∑ p e`, and support-degree bounds
guarantee almost sure Laplacian sparsity `≤ d + 1`. -/
theorem inhomogeneousRandomMeasure_bridges {V : Type*} [Fintype V] [DecidableEq V]
    (q : unitInterval) (p : Sym2 V → unitInterval) (allowed : Finset (Sym2 V))
    (hzero : ∀ e, ¬ e.IsDiag → e ∉ allowed → p e = 0) {d : ℕ}
    (hdeg : ∀ v : V, (allowed.filter fun e ↦ v ∈ e).card ≤ d) :
    (inhomogeneousRandomMeasure V (fun _ ↦ q) = binomialRandomMeasure V q ∧
      inhomogeneousRandomMeasure V (fun _ ↦ q) = G(V, q)) ∧
    (∫ G, (G.edgeSet.ncard : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) ∧
    (∀ᵐ G ∂(inhomogeneousRandomMeasure V p), ∀ [DecidableRel G.Adj],
      matrixSparsity (G.lapMatrix ℝ) ≤ d + 1) := by
  refine ⟨⟨inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure V q,
      inhomogeneousRandomMeasure_const_eq_binomialRandom V q⟩,
    integral_ncard_edgeSet_inhomogeneousRandomMeasure p, ?_⟩
  filter_upwards [ae_edgeSet_subset_inhomogeneousRandomMeasure hzero] with G hG _
  refine matrixSparsity_lapMatrix_le_of_degree_le G fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn (fun w ↦ s(v, w))
    (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hG _ (G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)), Sym2.mem_mk_left v w⟩))
    (fun w₁ hw₁ w₂ _ heq ↦ ?_)).trans (hdeg v)
  have hne : v ≠ w₁ := G.ne_of_adj ((G.mem_neighborFinset v w₁).mp (Finset.mem_coe.mp hw₁))
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩ <;> [exact h; exact absurd h2.symm hne]

/-- Newman–Watts–Strogatz model (`S.5.A.2 (3)`): superposing shortcuts on `cycleGraph n` (`3 ≤ n`)
yields almost surely connected graphs with `2 - 2 cos(2π/n) ≤ a(G)` and `3 ≤ s(L(G))`. -/
theorem newmanWattsStrogatz_ae_bounds {n : ℕ} (hn : 3 ≤ n) (p : Sym2 (Fin n) → unitInterval) :
    ∀ᵐ G ∂(inhomogeneousSupRandomMeasure (cycleGraph n) p),
      G.Connected ∧ 2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ≤ G.algebraicConnectivity ∧
      ∀ [DecidableRel G.Adj], 3 ≤ matrixSparsity (G.lapMatrix ℝ) := by
  filter_upwards [ae_le_inhomogeneousSupRandomMeasure (cycleGraph n) p] with G hle
  refine ⟨(connected_cycleGraph hn).mono hle, ?_, fun [DecidableRel G.Adj] ↦ ?_⟩
  · rw [← algebraicConnectivity_cycleGraph hn]; exact algebraicConnectivity_mono hle
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; subst hm
    have hsp : matrixSparsity ((cycleGraph (m + 3)).lapMatrix ℝ) = 3 :=
      matrixSparsity_lapMatrix_eq_of_le_of_exists (cycleGraph (m + 3))
        (fun v ↦ (@cycleGraph_degree_three_le m v).le) ⟨0, by omega⟩
        (@cycleGraph_degree_three_le m ⟨0, by omega⟩) (by decide)
    exact hsp.symm.trans_le (matrixSparsity_lapMatrix_le_of_le hle)

/-- Random geometric graph bridges (`S.5.A.2 (11)`): threshold monotonicity of `matrixSparsity`,
positive scaling invariance of `matrixSparsity` and `finiteConditionNumber`, and `0` below `0`. -/
theorem geometricGraph_sparsity_and_scaling {V E : Type*} [Fintype V] [DecidableEq V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : V → E) :
    (∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
      matrixSparsity ((geometricGraph Ψ r₁).lapMatrix ℝ) ≤
        matrixSparsity ((geometricGraph Ψ r₂).lapMatrix ℝ)) ∧
    (∀ {c : ℝ}, 0 < c → ∀ r : ℝ,
      matrixSparsity ((geometricGraph (fun v ↦ c • Ψ v) (c * r)).lapMatrix ℝ) =
        matrixSparsity ((geometricGraph Ψ r).lapMatrix ℝ) ∧
      finiteConditionNumber ((geometricGraph (fun v ↦ c • Ψ v) (c * r)).lapMatrix ℝ) =
        finiteConditionNumber ((geometricGraph Ψ r).lapMatrix ℝ)) ∧
    (∀ {r : ℝ}, r < 0 → matrixSparsity ((geometricGraph Ψ r).lapMatrix ℝ) = 0) := by
  have hlap : ∀ (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      G₁ = G₂ → G₁.lapMatrix ℝ = G₂.lapMatrix ℝ := fun G₁ G₂ _ _ hG ↦ by subst hG; congr! 1
  refine ⟨fun {_ _} hr ↦ matrixSparsity_lapMatrix_le_of_le (geometricGraph_mono Ψ hr),
    fun {c} hc r ↦ ?_, fun {r} hr ↦ ?_⟩
  · have hM := hlap _ _ (geometricGraph_smul Ψ hc r)
    exact ⟨congrArg matrixSparsity hM, congrArg finiteConditionNumber hM⟩
  · rw [hlap _ _ (geometricGraph_eq_bot_of_neg Ψ hr)]; exact matrixSparsity_lapMatrix_bot

end ExpandersAndRandomModels

end Papers.arxiv_2509_00913

end
