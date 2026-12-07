module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Aldo Procacci, "On the
   independent set polynomial of graphs and claw-free graphs", arXiv:2505.22766 (v2),
   https://arxiv.org/abs/2505.22766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FernandezProcacci
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Free Regions for the Independence Polynomial of Claw-Free Graphs

This module formalizes the Fernández–Procacci criterion (Theorem 1.1), its univariate
specialization (Corollary 2.1), the triangle-free specialization, the claw-free zero-free disk
and root bounds in terms of the maximum neighborhood independent-pair count `Φ` (Theorem 2.2),
the Mantel-based maximum-degree bound (Corollary 2.3), and the parameter comparison with the
Leake–Ryder bound from Paula M. S. Fialho and Aldo Procacci, *"On the independent set polynomial
of graphs and claw-free graphs"* (arXiv:2505.22766v2), under standard Lean axioms.

It also includes the counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`) demonstrating that when
`Φ = 0`, the closed-disk bound `|z| ≤ 1 / (Δ + 1 + 2 √Φ)` fails on the boundary `z = -1/2`
whereas the open-disk bound holds unconditionally and the smallest-root inequality remains sharp.
-/

public section

namespace Papers.arxiv_2505_22766

/-! ## Fernández–Procacci Criterion and Univariate Specialization -/

/-- The Fernández–Procacci theorem: for any finite simple graph `G` and nonnegative vertex
weights `μ`, the multivariate independence polynomial `G.mvIndependenceEval z` has no zeros in
the closed polydisc `‖z v‖ ≤ G.fpRadius μ v`, and is strictly positive at `-G.fpRadius μ`. -/
theorem fernandez_procacci {V : Type*} [Fintype V] (G : SimpleGraph V) {μ : V → ℝ}
    (hμ : ∀ v, 0 ≤ μ v) :
    (∀ z : V → ℂ, (∀ v, ‖z v‖ ≤ G.fpRadius μ v) → G.mvIndependenceEval z ≠ 0) ∧
      0 < G.mvIndependenceEval (fun v ↦ -G.fpRadius μ v) :=
  ⟨fun _ hz ↦ G.mvIndependenceEval_ne_zero_of_norm_le_fpRadius hμ hz,
    G.mvIndependenceEval_neg_fpRadius_pos hμ⟩

/-- Univariate Fernández–Procacci zero-free criterion: for any `μ > 0`, the univariate
independence polynomial `G.independencePolynomial` has no zeros at `z ∈ ℂ` satisfying
`‖z‖ ≤ μ / (μ + G.fpNeighborhoodSum (fun _ ↦ μ) v)` for every vertex `v`. -/
theorem univariate_zero_free_of_fp {V : Type*} [Fintype V] (G : SimpleGraph V) {μ : ℝ}
    (hμ : 0 < μ) {z : ℂ}
    (hz : ∀ v : V, ‖z‖ ≤ μ / (μ + G.fpNeighborhoodSum (fun _ ↦ μ) v)) :
    Polynomial.aeval z G.independencePolynomial ≠ 0 := by
  rw [← G.mvIndependenceEval_const z]
  refine (fernandez_procacci G (μ := fun _ ↦ μ) (fun _ ↦ hμ.le)).1 (fun _ ↦ z) fun v ↦ ?_
  rw [SimpleGraph.fpRadius_def]
  exact hz v

/-- Minimum-form univariate Fernández–Procacci zero-free criterion on a nonempty finite graph:
for `μ > 0`, `G.independencePolynomial` is zero-free on the closed disk of radius
`min_{v ∈ V} μ / (μ + φ_v(μ))`. -/
theorem univariate_zero_free_of_fp_inf' {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {μ : ℝ} (hμ : 0 < μ) {z : ℂ}
    (hz : ‖z‖ ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun v : V ↦ μ / (μ + G.fpNeighborhoodSum (fun _ ↦ μ) v))) :
    Polynomial.aeval z G.independencePolynomial ≠ 0 :=
  univariate_zero_free_of_fp G hμ fun v ↦
    hz.trans (Finset.inf'_le (fun u : V ↦ μ / (μ + G.fpNeighborhoodSum (fun _ ↦ μ) u))
      (Finset.mem_univ v))

/-! ## Triangle-Free Specialization -/

private lemma isIndepSet_neighborSet_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) (v : V) : G.IsIndepSet (G.neighborSet v) := by
  intro u hu w hw huw hadj
  classical
  have huv : v ≠ u := G.ne_of_adj hu
  have hwv : v ≠ w := G.ne_of_adj hw
  refine hG {v, u, w} ?_
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      (first | exact absurd rfl hxy | exact hu | exact hu.symm
             | exact hw | exact hw.symm | exact hadj | exact hadj.symm)
  · rw [Finset.card_insert_of_notMem (by simp [huv, hwv]), Finset.card_pair huw]

private lemma sum_powerset_pow_card {V : Type*} (s : Finset V) (μ : ℝ) :
    ∑ S ∈ s.powerset, μ ^ S.card = (1 + μ) ^ s.card := by
  classical
  rw [show (1 + μ) ^ s.card = ∏ _ ∈ s, (μ + 1) by rw [Finset.prod_const, add_comm],
    Finset.prod_add]
  exact Finset.sum_congr rfl fun S _ ↦ by simp

/-- In a triangle-free graph, every neighborhood is an independent set, so the constant-weight
Fernández–Procacci neighborhood sum at `v` equals `(1 + μ) ^ G.degree v`. -/
theorem fpNeighborhoodSum_const_of_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) (μ : ℝ) (v : V) :
    G.fpNeighborhoodSum (fun _ ↦ μ) v = (1 + μ) ^ G.degree v := by
  classical
  rw [G.fpNeighborhoodSum_const μ v]
  have hfilt :
      (G.neighborFinset v).powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) =
        (G.neighborFinset v).powerset := by
    rw [Finset.filter_eq_self]
    intro S hS
    exact (isIndepSet_neighborSet_of_cliqueFree_three hG v).mono fun u hu ↦
      (G.mem_neighborFinset v u).mp (Finset.mem_powerset.mp hS hu)
  rw [hfilt, sum_powerset_pow_card, G.card_neighborFinset_eq_degree]

/-- The Shearer radius `r_Δ = (Δ - 1)^(Δ - 1) / Δ^Δ` for graphs of maximum degree `Δ`. -/
noncomputable def shearerRadius (Δ : ℕ) : ℝ :=
  ((Δ - 1 : ℝ) ^ (Δ - 1)) / (Δ : ℝ) ^ Δ

/-- Definitional unfolding of `shearerRadius`. -/
theorem shearerRadius_def (Δ : ℕ) :
    shearerRadius Δ = ((Δ - 1 : ℝ) ^ (Δ - 1)) / (Δ : ℝ) ^ Δ := by
  unfold shearerRadius
  rfl

/-- The Fernández–Procacci zero-free disk radius `r_Δ / (1 + r_Δ)` obtained for triangle-free
graphs of maximum degree `Δ`. -/
noncomputable def triangleFreeFPRadius (Δ : ℕ) : ℝ :=
  shearerRadius Δ / (1 + shearerRadius Δ)

/-- Definitional unfolding of `triangleFreeFPRadius`. -/
theorem triangleFreeFPRadius_def (Δ : ℕ) :
    triangleFreeFPRadius Δ = shearerRadius Δ / (1 + shearerRadius Δ) := by
  unfold triangleFreeFPRadius
  rfl

/-- For `Δ ≥ 2`, the Fernández–Procacci radius `μ / (μ + (1 + μ)^Δ)` attains
`triangleFreeFPRadius Δ` at `μ = 1 / (Δ - 1)`. -/
theorem triangleFreeFPRadius_eq_at_opt {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (1 / ((Δ : ℝ) - 1)) /
        (1 / ((Δ : ℝ) - 1) + (1 + 1 / ((Δ : ℝ) - 1)) ^ Δ) =
      triangleFreeFPRadius Δ := by
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have hΔ1_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Δ := Nat.ofNat_le_cast.mpr hΔ
    linarith
  have hadd : (1 : ℝ) + 1 / ((Δ : ℝ) - 1) = (Δ : ℝ) / ((Δ : ℝ) - 1) := by
    field_simp
    ring
  have hpow : ((Δ : ℝ) - 1) ^ Δ = ((Δ : ℝ) - 1) * ((Δ : ℝ) - 1) ^ (Δ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Δ)]
  have hratio : (1 / ((Δ : ℝ) - 1)) / ((1 + 1 / ((Δ : ℝ) - 1)) ^ Δ) = shearerRadius Δ := by
    rw [hadd, div_pow, shearerRadius_def, hpow]
    field_simp
  have hden_pos : 0 < (1 + 1 / ((Δ : ℝ) - 1)) ^ Δ := by positivity
  rw [triangleFreeFPRadius_def, ← hratio]
  field_simp
  ring

/-- For `Δ ≥ 2` and any `μ > 0`, `μ / (μ + (1 + μ)^Δ) ≤ triangleFreeFPRadius Δ`. -/
theorem div_add_one_add_pow_le_triangleFreeFPRadius {Δ : ℕ} (hΔ : 2 ≤ Δ) {μ : ℝ} (hμ : 0 < μ) :
    μ / (μ + (1 + μ) ^ Δ) ≤ triangleFreeFPRadius Δ := by
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have hΔ1_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Δ := Nat.ofNat_le_cast.mpr hΔ
    linarith
  set t : ℝ := (((Δ : ℝ) - 1) * μ - 1) / (Δ : ℝ)
  have ht_ge : (-2 : ℝ) ≤ t := by
    have h1 : (-1 : ℝ) ≤ t := (le_div_iff₀ hΔ_pos).mpr (by nlinarith)
    linarith
  have hbern : 1 + (Δ : ℝ) * t ≤ (1 + t) ^ Δ := one_add_mul_le_pow ht_ge Δ
  have h1t : 1 + t = (((Δ : ℝ) - 1) / (Δ : ℝ)) * (1 + μ) := by simp only [t]; field_simp; ring
  have h1dt : 1 + (Δ : ℝ) * t = ((Δ : ℝ) - 1) * μ := by simp only [t]; field_simp; ring
  have hpow : ((Δ : ℝ) - 1) ^ Δ = ((Δ : ℝ) - 1) * ((Δ : ℝ) - 1) ^ (Δ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Δ)]
  rw [h1dt, h1t, mul_pow, div_pow, hpow] at hbern
  have hle_sh : μ / (1 + μ) ^ Δ ≤ shearerRadius Δ := by
    rw [shearerRadius_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := mul_le_mul_of_nonneg_right hbern (by positivity : (0 : ℝ) ≤ (Δ : ℝ) ^ Δ)
    have hsimp :
        ((Δ : ℝ) - 1) * ((Δ : ℝ) - 1) ^ (Δ - 1) / (Δ : ℝ) ^ Δ * (1 + μ) ^ Δ * (Δ : ℝ) ^ Δ =
          ((Δ : ℝ) - 1) * (((Δ : ℝ) - 1) ^ (Δ - 1) * (1 + μ) ^ Δ) := by
      field_simp
    exact le_of_mul_le_mul_left (by linarith) hΔ1_pos
  have hsh_nonneg : 0 ≤ shearerRadius Δ := by rw [shearerRadius_def]; positivity
  have hrew : μ / (μ + (1 + μ) ^ Δ) = (μ / (1 + μ) ^ Δ) / (1 + μ / (1 + μ) ^ Δ) := by
    have hne : (1 + μ) ^ Δ ≠ 0 := by positivity
    field_simp
    ring
  rw [triangleFreeFPRadius_def, hrew, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Triangle-free specialization of the univariate Fernández–Procacci criterion: if `G` is
triangle-free with maximum degree `Δ ≥ 2`, then `G.independencePolynomial` is zero-free on the
closed disk `‖z‖ ≤ triangleFreeFPRadius G.maxDegree`. -/
theorem univariate_zero_free_triangleFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hΔ : 2 ≤ G.maxDegree) {z : ℂ}
    (hz : ‖z‖ ≤ triangleFreeFPRadius G.maxDegree) :
    Polynomial.aeval z G.independencePolynomial ≠ 0 := by
  have hΔ1_pos : (0 : ℝ) < (G.maxDegree : ℝ) - 1 := by
    have : (2 : ℝ) ≤ G.maxDegree := Nat.ofNat_le_cast.mpr hΔ
    linarith
  set μ : ℝ := 1 / ((G.maxDegree : ℝ) - 1)
  have hμ : 0 < μ := by positivity
  refine univariate_zero_free_of_fp G hμ fun v ↦ ?_
  rw [fpNeighborhoodSum_const_of_cliqueFree_three hG μ v]
  have hpow_le : (1 + μ) ^ G.degree v ≤ (1 + μ) ^ G.maxDegree :=
    pow_le_pow_right₀ (by linarith) (G.degree_le_maxDegree v)
  have hle :
      μ / (μ + (1 + μ) ^ G.maxDegree) ≤ μ / (μ + (1 + μ) ^ G.degree v) :=
    div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
  linarith [triangleFreeFPRadius_eq_at_opt hΔ]

/-! ## Neighborhood Independent-Pair Counts in Claw-Free Graphs -/

/-- The finset of 2-element independent subsets contained in the open neighborhood of `v`. -/
noncomputable def neighborIndepPairs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset (Finset V) := by
  classical
  exact ((G.neighborFinset v).powersetCard 2).filter fun S : Finset V ↦ G.IsIndepSet (S : Set V)

/-- Definitional unfolding of `neighborIndepPairs`. -/
theorem neighborIndepPairs_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [DecidableRel G.Adj] [DecidablePred fun S : Finset V ↦ G.IsIndepSet (S : Set V)] :
    neighborIndepPairs G v =
      ((G.neighborFinset v).powersetCard 2).filter
        (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) := by
  classical
  unfold neighborIndepPairs
  ext S
  simp [Finset.mem_powersetCard, Finset.subset_iff]

/-- Membership characterization for `neighborIndepPairs`. -/
@[simp]
theorem mem_neighborIndepPairs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (S : Finset V) :
    S ∈ neighborIndepPairs G v ↔
      (S : Set V) ⊆ G.neighborSet v ∧ S.card = 2 ∧ G.IsIndepSet (S : Set V) := by
  classical
  rw [neighborIndepPairs_def]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    SimpleGraph.mem_neighborFinset, Set.subset_def, Finset.mem_coe, SimpleGraph.mem_neighborSet]
  tauto

/-- The number `s_v` of independent pairs of vertices in the open neighborhood of `v`. -/
noncomputable def indepPairCount {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (neighborIndepPairs G v).card

/-- Definitional unfolding of `indepPairCount`. -/
theorem indepPairCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    indepPairCount G v = (neighborIndepPairs G v).card := by
  unfold indepPairCount
  rfl

/-- The maximum number `Φ = max_{v ∈ V} s_v` of independent pairs in the open neighborhood of
any vertex of `G`. -/
noncomputable def maxNeighborIndepPairs {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (indepPairCount G)

/-- Definitional unfolding of `maxNeighborIndepPairs`. -/
theorem maxNeighborIndepPairs_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxNeighborIndepPairs G = Finset.univ.sup (indepPairCount G) := by
  unfold maxNeighborIndepPairs
  rfl

/-- Every vertex's neighborhood independent-pair count is bounded by `maxNeighborIndepPairs G`. -/
theorem indepPairCount_le_maxNeighborIndepPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : indepPairCount G v ≤ maxNeighborIndepPairs G := by
  rw [maxNeighborIndepPairs_def]
  exact Finset.le_sup (f := indepPairCount G) (Finset.mem_univ v)

/-- In a claw-free graph, every independent subset of the neighborhood of `v` has size at
most `2`. -/
theorem card_le_two_of_isIndepSet_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) {v : V} {S : Finset V}
    (hS_sub : S ⊆ G.neighborFinset v) (hS_indep : G.IsIndepSet (S : Set V)) :
    S.card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hlt
  have ht_nbr : (t : Set V) ⊆ G.neighborSet v := fun u hu ↦
    (G.mem_neighborFinset v u).mp (hS_sub (ht_sub hu))
  have ht_indep : G.IsNIndepSet 3 t := by
    rw [SimpleGraph.isNIndepSet_iff]
    exact ⟨hS_indep.mono (Finset.coe_subset.mpr ht_sub), ht_card⟩
  exact (SimpleGraph.isClawFree_iff G).mp hG v t ht_nbr ht_indep

/-- In a claw-free graph, the constant-weight Fernández–Procacci neighborhood sum is quadratic:
`φ_v(μ) = 1 + d_v μ + s_v μ²`. -/
theorem fpNeighborhoodSum_const_eq_of_isClawFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) (μ : ℝ) (v : V) :
    G.fpNeighborhoodSum (fun _ ↦ μ) v =
      1 + (G.degree v : ℝ) * μ + (indepPairCount G v : ℝ) * μ ^ 2 := by
  classical
  rw [G.fpNeighborhoodSum_const μ v]
  set F : Finset (Finset V) :=
    (G.neighborFinset v).powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
  have hmaps : ∀ S ∈ F, S.card ∈ Finset.range 3 := fun S hS ↦ by
    have hS' := Finset.mem_filter.mp hS
    have hle := card_le_two_of_isIndepSet_neighborFinset hG (Finset.mem_powerset.mp hS'.1) hS'.2
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : F.filter (fun S ↦ S.card = 0) = {∅} := by
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; simp [SimpleGraph.isIndepSet_iff]⟩
  have h1 : F.filter (fun S ↦ S.card = 1) = (G.neighborFinset v).powersetCard 1 := by
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨⟨hsub, by simp [SimpleGraph.isIndepSet_iff]⟩, Finset.card_singleton u⟩
  have h2 : F.filter (fun S ↦ S.card = 2) = neighborIndepPairs G v := by
    ext S
    rw [neighborIndepPairs_def]
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    tauto
  rw [h0, h1, h2]
  have hsum0 : ∑ S ∈ ({∅} : Finset (Finset V)), μ ^ S.card = 1 := by simp
  have hsum1 : ∑ S ∈ (G.neighborFinset v).powersetCard 1, μ ^ S.card = (G.degree v : ℝ) * μ := by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2, pow_one],
      Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hsum2 : ∑ S ∈ neighborIndepPairs G v, μ ^ S.card = (indepPairCount G v : ℝ) * μ ^ 2 := by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [((mem_neighborIndepPairs G v S).mp hS).2.1],
      Finset.sum_const, nsmul_eq_mul, indepPairCount_def]
  rw [hsum0, hsum1, hsum2]

/-- Denominator upper bound in a claw-free graph for `μ ≥ 0`:
`μ + φ_v(μ) ≤ 1 + (Δ + 1) μ + Φ μ²`. -/
theorem add_fpNeighborhoodSum_const_le_of_isClawFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) {μ : ℝ} (hμ : 0 ≤ μ) (v : V) :
    μ + G.fpNeighborhoodSum (fun _ ↦ μ) v ≤
      1 + ((G.maxDegree : ℝ) + 1) * μ + (maxNeighborIndepPairs G : ℝ) * μ ^ 2 := by
  rw [fpNeighborhoodSum_const_eq_of_isClawFree hG μ v]
  have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
  have hpair : (indepPairCount G v : ℝ) ≤ maxNeighborIndepPairs G :=
    Nat.cast_le.mpr (indepPairCount_le_maxNeighborIndepPairs G v)
  have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
  nlinarith

/-- Upper bound on the constant-weight Fernández–Procacci neighborhood sum in a claw-free graph:
for `μ ≥ 0`, `φ_v(μ) ≤ 1 + (Δ + 1) μ + Φ μ²`. -/
theorem fpNeighborhoodSum_const_le_of_isClawFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) {μ : ℝ} (hμ : 0 ≤ μ) (v : V) :
    G.fpNeighborhoodSum (fun _ ↦ μ) v ≤
      1 + ((G.maxDegree : ℝ) + 1) * μ + (maxNeighborIndepPairs G : ℝ) * μ ^ 2 := by
  linarith [add_fpNeighborhoodSum_const_le_of_isClawFree hG hμ v]

/-! ## Zero-Free Disk and Smallest-Root Bounds for Claw-Free Graphs -/

/-- Closed-disk zero-free region for claw-free graphs with `Φ > 0`:
`G.independencePolynomial` has no zeros for `‖z‖ ≤ 1 / (Δ + 1 + 2 √Φ)`. -/
theorem clawFree_zero_free_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) (hΦ : 0 < maxNeighborIndepPairs G) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs G))) :
    Polynomial.aeval z G.independencePolynomial ≠ 0 := by
  set Φ : ℝ := (maxNeighborIndepPairs G : ℝ)
  have hΦ_pos : 0 < Φ := Nat.cast_pos.mpr hΦ
  have hsqrt_pos : 0 < Real.sqrt Φ := Real.sqrt_pos.mpr hΦ_pos
  set μ : ℝ := 1 / Real.sqrt Φ
  have hμ : 0 < μ := by positivity
  refine univariate_zero_free_of_fp G hμ fun v ↦ ?_
  have hden_le := add_fpNeighborhoodSum_const_le_of_isClawFree hG hμ.le v
  have hden_pos : 0 < μ + G.fpNeighborhoodSum (fun _ ↦ μ) v :=
    add_pos hμ (G.fpNeighborhoodSum_pos (fun _ ↦ hμ.le) v)
  have hquad_eq :
      1 + ((G.maxDegree : ℝ) + 1) * μ + Φ * μ ^ 2 =
        μ * ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt Φ) := by
    have hsq : Real.sqrt Φ ^ 2 = Φ := Real.sq_sqrt hΦ_pos.le
    simp only [μ]
    field_simp
    nlinarith
  have hopt_eq :
      μ / (1 + ((G.maxDegree : ℝ) + 1) * μ + Φ * μ ^ 2) =
        1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt Φ) := by
    rw [hquad_eq]
    have hden' : (G.maxDegree : ℝ) + 1 + 2 * Real.sqrt Φ ≠ 0 := by positivity
    field_simp
  calc ‖z‖
      ≤ 1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt Φ) := hz
    _ = μ / (1 + ((G.maxDegree : ℝ) + 1) * μ + Φ * μ ^ 2) := hopt_eq.symm
    _ ≤ μ / (μ + G.fpNeighborhoodSum (fun _ ↦ μ) v) :=
        div_le_div_of_nonneg_left hμ.le hden_pos hden_le

/-- Open-disk zero-free region for any claw-free graph (including the case `Φ = 0`):
`G.independencePolynomial` has no zeros for `‖z‖ < 1 / (Δ + 1 + 2 √Φ)`. -/
theorem clawFree_zero_free_open {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) {z : ℂ}
    (hz : ‖z‖ < 1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs G))) :
    Polynomial.aeval z G.independencePolynomial ≠ 0 := by
  by_cases hΦ : maxNeighborIndepPairs G = 0
  · rw [hΦ, Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero] at hz
    have hmul_lt : ‖z‖ * ((G.maxDegree : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hz
    set ε : ℝ := 1 - ‖z‖ * ((G.maxDegree : ℝ) + 1)
    have hε : 0 < ε := sub_pos.mpr hmul_lt
    set μ : ℝ := (‖z‖ + 1) / ε
    have hμ : 0 < μ := div_pos (by positivity) hε
    refine univariate_zero_free_of_fp G hμ fun v ↦ ?_
    have hden_le := add_fpNeighborhoodSum_const_le_of_isClawFree hG hμ.le v
    rw [hΦ, Nat.cast_zero, zero_mul, add_zero] at hden_le
    have hden_pos : 0 < μ + G.fpNeighborhoodSum (fun _ ↦ μ) v :=
      add_pos hμ (G.fpNeighborhoodSum_pos (fun _ ↦ hμ.le) v)
    have hlin : ‖z‖ ≤ μ / (1 + ((G.maxDegree : ℝ) + 1) * μ) := by
      rw [le_div_iff₀ (by positivity)]
      have hμε : μ * ε = ‖z‖ + 1 := div_mul_cancel₀ _ hε.ne'
      nlinarith
    exact hlin.trans (div_le_div_of_nonneg_left hμ.le hden_pos hden_le)
  · exact clawFree_zero_free_closed hG (Nat.pos_of_ne_zero hΦ) hz.le

/-- Upper bound on the largest (closest to `0`) negative real root of the independence polynomial
of a nonempty claw-free graph: `λ₁(G) ≤ -(1 / (Δ + 1 + 2 √Φ))`. -/
theorem clawFree_smallestRealIndepRoot_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) :
    G.smallestRealIndepRoot ≤
      -(1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs G))) :=
  G.smallestRealIndepRoot_le_neg_of_zeroFree_open fun _ hz ↦ clawFree_zero_free_open hG hz

/-- Strict upper bound on `λ₁(G)` for a nonempty claw-free graph with `Φ > 0`:
`λ₁(G) < -(1 / (Δ + 1 + 2 √Φ))`. -/
theorem clawFree_smallestRealIndepRoot_lt {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) (hΦ : 0 < maxNeighborIndepPairs G) :
    G.smallestRealIndepRoot <
      -(1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs G))) :=
  G.smallestRealIndepRoot_lt_neg_of_zeroFree_closed fun _ hz ↦ clawFree_zero_free_closed hG hΦ hz

/-- Boundary counterexample when `Φ = 0`: on `K₂ = (⊤ : SimpleGraph (Fin 2))`, the graph is
claw-free with `Δ = 1` and `Φ = 0`, and `z = -1/2` lies on the boundary of the closed disk
`|z| ≤ 1 / (Δ + 1 + 2 √Φ) = 1/2` while satisfying `Z_{K₂}(-1/2) = 0`. -/
theorem top_fin_two_clawFree_closed_disk_counterexample :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    K₂.IsClawFree ∧
      K₂.maxDegree = 1 ∧
      maxNeighborIndepPairs K₂ = 0 ∧
      ‖(-(1 / 2 : ℝ) : ℂ)‖ ≤
        1 / ((K₂.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs K₂)) ∧
      Polynomial.aeval (-(1 / 2 : ℝ) : ℂ) K₂.independencePolynomial = 0 := by
  intro K₂
  have hcf : K₂.IsClawFree := by
    rw [SimpleGraph.isClawFree_iff]
    intro v t _ ht
    rw [SimpleGraph.isNIndepSet_iff] at ht
    have hcard : t.card = 3 := ht.2
    have hle : t.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ t
    simp at hle
    omega
  have hΔ : K₂.maxDegree = 1 := by decide
  have hΦ : maxNeighborIndepPairs K₂ = 0 := by
    rw [maxNeighborIndepPairs_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ ?_)
    rw [indepPairCount_def]
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_))
    intro S hS
    obtain ⟨hsub, hcard, _⟩ := (mem_neighborIndepPairs K₂ v S).mp hS
    have hle : S.card ≤ (K₂.neighborFinset v).card :=
      Finset.card_le_card fun u hu ↦ (K₂.mem_neighborFinset v u).mpr (hsub hu)
    have hdeg : (K₂.neighborFinset v).card = 1 := by fin_cases v <;> decide
    omega
  have hnorm :
      ‖(-(1 / 2 : ℝ) : ℂ)‖ ≤
        1 / ((K₂.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs K₂)) := by
    rw [hΔ, hΦ, norm_neg, Complex.norm_real]
    norm_num
  have hroot : Polynomial.aeval (-(1 / 2 : ℝ) : ℂ) K₂.independencePolynomial = 0 := by
    rw [← K₂.mvIndependenceEval_const, SimpleGraph.mvIndependenceEval_top_fin_two]
    push_cast
    ring
  exact ⟨hcf, hΔ, hΦ, hnorm, hroot⟩

/-! ## Mantel Bound and Maximum-Degree Root Bound -/

/-- The number of independent pairs in `G.neighborSet v` equals the number of edges in the
complement of the induced subgraph on `G.neighborSet v`. -/
theorem indepPairCount_eq_card_edgeFinset_compl_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    indepPairCount G v = ((G.induce (G.neighborSet v))ᶜ).edgeFinset.card := by
  classical
  let H : SimpleGraph (G.neighborSet v) := (G.induce (G.neighborSet v))ᶜ
  symm
  rw [indepPairCount_def]
  refine Finset.card_bij
    (fun e _ ↦ Sym2.lift ⟨fun (x y : G.neighborSet v) ↦ ({x.1, y.1} : Finset V),
      fun x y ↦ Finset.pair_comm x.1 y.1⟩ e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      have hne : x.1 ≠ y.1 := fun h ↦ hadj.1 (Subtype.ext h)
      rw [Sym2.lift_mk, mem_neighborIndepPairs]
      refine ⟨?_, Finset.card_pair hne, ?_⟩
      · intro u hu
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl <;> [exact x.2; exact y.2]
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact hadj.2 | exact fun h ↦ hadj.2 h.symm
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [Sym2.lift_mk] at heq
        have hx₁ : x₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        have hy₁ : y₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hne₁ : x₁.1 ≠ y₁.1 := fun h ↦
          (SimpleGraph.mem_edgeFinset.mp he₁).1 (Subtype.ext h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
        rcases hx₁ with hx | hx <;> rcases hy₁ with hy | hy
        · exact absurd (hx.trans hy.symm) hne₁
        · rw [Subtype.ext hx, Subtype.ext hy]
        · rw [Subtype.ext hx, Subtype.ext hy, Sym2.eq_swap]
        · exact absurd (hx.trans hy.symm) hne₁
  · intro S hS
    obtain ⟨hsub, hcard, hindep⟩ := (mem_neighborIndepPairs G v S).mp hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ G.neighborSet v := hsub (by simp)
    have hb : b ∈ G.neighborSet v := hsub (by simp)
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨fun h ↦ hab (congrArg Subtype.val h), hindep (by simp) (by simp) hab⟩

/-- In a claw-free graph, the complement of the induced subgraph on `G.neighborSet v` is
triangle-free, so Mantel's theorem gives `s_v ≤ d_v² / 4`. -/
theorem indepPairCount_le_sq_div_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) (v : V) :
    indepPairCount G v ≤ G.degree v ^ 2 / 4 := by
  classical
  let H : SimpleGraph (G.neighborSet v) := (G.induce (G.neighborSet v))ᶜ
  have hH_cf : H.CliqueFree 3 := by
    intro t ht
    rw [SimpleGraph.isNClique_iff] at ht
    let s : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hs_sub : (s : Set V) ⊆ G.neighborSet v := by
      rintro _ hu
      simp only [s, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at hu
      rcases hu with ⟨x, _, rfl⟩
      exact x.2
    have hs_indep : G.IsIndepSet (s : Set V) := by
      intro a ha b hb hab
      simp only [s, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      exact (ht.1 hx hy fun h ↦ hab (congrArg Subtype.val h)).2
    have hs_nindep : G.IsNIndepSet 3 s := by
      rw [SimpleGraph.isNIndepSet_iff]
      exact ⟨hs_indep, by simp [s, ht.2]⟩
    exact (SimpleGraph.isClawFree_iff G).mp hG v s hs_sub hs_nindep
  rw [indepPairCount_eq_card_edgeFinset_compl_induce G v, ← G.card_neighborSet_eq_degree]
  exact H.mantel_card_edgeFinset_le hH_cf

/-- Natural-number form of the Mantel bound on `Φ` in a claw-free graph:
`4 * maxNeighborIndepPairs G ≤ G.maxDegree ^ 2`. -/
theorem four_mul_maxNeighborIndepPairs_le_sq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) :
    4 * maxNeighborIndepPairs G ≤ G.maxDegree ^ 2 := by
  have hle : maxNeighborIndepPairs G ≤ G.maxDegree ^ 2 / 4 := by
    rw [maxNeighborIndepPairs_def]
    refine Finset.sup_le fun v _ ↦ (indepPairCount_le_sq_div_four hG v).trans ?_
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (G.degree_le_maxDegree v) 2)
  exact (Nat.mul_le_mul_left 4 hle).trans (Nat.mul_div_le (G.maxDegree ^ 2) 4)

/-- Real-valued Mantel bound on the maximum neighborhood independent-pair count `Φ` of a
claw-free graph: `(maxNeighborIndepPairs G : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 / 4`. -/
theorem maxNeighborIndepPairs_le_sq_div_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) :
    (maxNeighborIndepPairs G : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 / 4 := by
  have hnat : (4 * maxNeighborIndepPairs G : ℝ) ≤ (G.maxDegree ^ 2 : ℝ) := by
    exact_mod_cast four_mul_maxNeighborIndepPairs_le_sq hG
  linarith

/-- Maximum-degree smallest-root bound for nonempty claw-free graphs:
`λ₁(G) ≤ -(1 / (2 Δ + 1))`. -/
theorem clawFree_smallestRealIndepRoot_le_inv_two_mul_maxDegree_add_one {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsClawFree) :
    G.smallestRealIndepRoot ≤ -(1 / (2 * (G.maxDegree : ℝ) + 1)) := by
  have hΦ : (maxNeighborIndepPairs G : ℝ) ≤ ((G.maxDegree : ℝ) / 2) ^ 2 := by
    linarith [maxNeighborIndepPairs_le_sq_div_four hG]
  have hsqrt : Real.sqrt (maxNeighborIndepPairs G : ℝ) ≤ (G.maxDegree : ℝ) / 2 :=
    (Real.sqrt_le_sqrt hΦ).trans_eq (Real.sqrt_sq (by positivity))
  have hinv :
      1 / (2 * (G.maxDegree : ℝ) + 1) ≤
        1 / ((G.maxDegree : ℝ) + 1 + 2 * Real.sqrt (maxNeighborIndepPairs G : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  linarith [clawFree_smallestRealIndepRoot_le hG]

/-! ## Parameter Comparison with the Leake–Ryder Bound -/

/-- Exact comparison between the maximum-degree bound `-(1 / (2 Δ + 1))` and the Leake–Ryder
bound `-(1 / (4 max(ω - 1, δ)))`: the maximum-degree bound is strictly weaker (larger) if and
only if `ω ≤ Δ / 2 + 1` and `δ ≤ Δ / 2`. -/
theorem bdelta_gt_lery_iff (Δ ω δ : ℕ) (hm : 0 < max (ω - 1) δ) :
    -(1 / (2 * (Δ : ℝ) + 1)) > -(1 / (4 * (max (ω - 1) δ : ℝ))) ↔
      (ω : ℝ) ≤ (Δ : ℝ) / 2 + 1 ∧ (δ : ℝ) ≤ (Δ : ℝ) / 2 := by
  have hmax : (max (ω - 1) δ : ℝ) = ((max (ω - 1) δ : ℕ) : ℝ) := by
    by_cases hω : ω = 0
    · subst hω
      have hδ : (1 : ℝ) ≤ δ := by exact_mod_cast (by omega : 1 ≤ δ)
      simp [max_eq_right (by linarith : (-1 : ℝ) ≤ δ)]
    · rw [Nat.cast_max, Nat.cast_sub (by omega : 1 ≤ ω), Nat.cast_one]
  rw [hmax]
  have hm_pos : (0 : ℝ) < ((max (ω - 1) δ : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have h4m_pos : (0 : ℝ) < 4 * ((max (ω - 1) δ : ℕ) : ℝ) := by positivity
  have h2Δ_pos : (0 : ℝ) < 2 * (Δ : ℝ) + 1 := by positivity
  have hlhs :
      -(1 / (2 * (Δ : ℝ) + 1)) > -(1 / (4 * ((max (ω - 1) δ : ℕ) : ℝ))) ↔
        4 * max (ω - 1) δ < 2 * Δ + 1 := by
    constructor
    · intro h
      have hinv : 1 / (2 * (Δ : ℝ) + 1) < 1 / (4 * ((max (ω - 1) δ : ℕ) : ℝ)) := by linarith
      rw [div_lt_div_iff₀ h2Δ_pos h4m_pos] at hinv
      exact_mod_cast (by linarith : (4 * ((max (ω - 1) δ : ℕ) : ℝ)) < (2 * (Δ : ℝ) + 1))
    · intro h
      have hreal : (4 * ((max (ω - 1) δ : ℕ) : ℝ)) < (2 * (Δ : ℝ) + 1) := by exact_mod_cast h
      have hinv : 1 / (2 * (Δ : ℝ) + 1) < 1 / (4 * ((max (ω - 1) δ : ℕ) : ℝ)) :=
        (div_lt_div_iff₀ h2Δ_pos h4m_pos).mpr (by linarith)
      linarith
  rw [hlhs, show (4 * max (ω - 1) δ < 2 * Δ + 1 ↔ 2 * (ω - 1) ≤ Δ ∧ 2 * δ ≤ Δ) by omega]
  constructor
  · rintro ⟨hω, hδ⟩
    have hωr : (2 * ω : ℝ) ≤ (Δ + 2 : ℝ) := by exact_mod_cast (by omega : 2 * ω ≤ Δ + 2)
    have hδr : (2 * δ : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hδ
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hω, hδ⟩
    have hωn : 2 * ω ≤ Δ + 2 := by exact_mod_cast (by linarith : (2 * ω : ℝ) ≤ (Δ + 2 : ℝ))
    have hδn : 2 * δ ≤ Δ := by exact_mod_cast (by linarith : (2 * δ : ℝ) ≤ (Δ : ℝ))
    omega

end Papers.arxiv_2505_22766
