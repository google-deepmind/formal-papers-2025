module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Asensio, Yuval Filmus, Ignacio
   García-Marco, Kolja Knauer, "Sensitivity and Hamming graphs", arXiv:2505.08951v1,
   https://arxiv.org/abs/2505.08951v1, DOI: https://doi.org/10.1002/jgt.70034. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Combinatorics.SimpleGraph.Domination.Hamming

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
import PaperLib.Combinatorics.BooleanFunction.Tribes

/-!
# Core Definitions and Lifting API for Sensitivity and Hamming Partitions

This module sets up the core graph-theoretic definitions, partition structures, and coordinate-block
summation lifts for Sara Asensio, Yuval Filmus, Ignacio García-Marco, and Kolja Knauer,
*Sensitivity and Hamming Graphs* (`arXiv:2505.08951v1`):

1. **Graph sensitivity $\sigma(G)$ and exact hypercube evaluation**: `graphSensitivity`, induced
   degree isomorphism invariance, and $\sigma(Q_n) = \lceil \sqrt{n} \rceil$ (`n ≥ 1`).
2. **$m$-part Hamming partitions**: `HammingPartition`, coloring equivalence `equivColoring`,
   maximum degree `HammingPartition.maxDegree`, imbalance `HammingPartition.imbalance`, global
   upper bound `imbalance_le_two_mul_pred_mul_pow`, and sensitivity lower bound for imbalanced
   partitions.
3. **Coordinate-block summation lifts**: `hammingLiftMap`, `liftSubgraph`, `liftPartition`, exact
   lifted vertex cardinalities, ceiling/floor complement arithmetic, induced maximum-degree lifting
   bounds, and imbalance scaling.

## Main declarations

- `Papers.arxiv_2505_08951.graphSensitivity`,
  `Papers.arxiv_2505_08951.graphSensitivity_hypercubeGraph`.
- `Papers.arxiv_2505_08951.HammingPartition`,
  `Papers.arxiv_2505_08951.HammingPartition.equivColoring`,
  `Papers.arxiv_2505_08951.HammingPartition.maxDegree`,
  `Papers.arxiv_2505_08951.HammingPartition.imbalance`,
  `Papers.arxiv_2505_08951.HammingPartition.imbalance_le_two_mul_pred_mul_pow`,
  `Papers.arxiv_2505_08951.HammingPartition.graphSensitivity_le_maxDegree_of_imbalance_pos`.
- `Papers.arxiv_2505_08951.hammingLiftMap`, `Papers.arxiv_2505_08951.liftSubgraph`,
  `Papers.arxiv_2505_08951.liftPartition`, `Papers.arxiv_2505_08951.card_liftSubgraph`,
  `Papers.arxiv_2505_08951.ceil_div_eq_add_pred_div`,
  `Papers.arxiv_2505_08951.floor_natCast_div_eq_div`,
  `Papers.arxiv_2505_08951.sub_ceil_div_eq_floor_mul_pred_div`,
  `Papers.arxiv_2505_08951.maxDegree_induce_liftSubgraph_le_div`,
  `Papers.arxiv_2505_08951.maxDegree_induce_liftSubgraph_le`,
  `Papers.arxiv_2505_08951.imbalance_liftPartition`.

## Source correspondence

Sections 1–2 of `main2.tex`: `main2.tex:67-83` (graph sensitivity,
$\sigma(Q_n) = \lceil \sqrt{n} \rceil$, $m$-part partitions, $\Delta(\Pi)$, and $\iota(\Pi)$) and
`main2.tex:320-333` (Lemma 2.3 coordinate-block summation lift).
-/

public section

namespace Papers.arxiv_2505_08951

open _root_.SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Graph Sensitivity $\sigma(G)$ and Exact Hypercube Evaluation -/

/-- The sensitivity $\sigma(G)$ of a finite simple graph `G`: the minimum maximum degree among all
induced subgraphs `G.induce (S : Set V)` on vertex subsets `S` with `G.indepNum < S.card`. -/
noncomputable def graphSensitivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact sInf ((((Finset.univ : Finset (Finset V)).filter
    fun S ↦ G.indepNum < S.card).image fun S : Finset V ↦
      (G.induce (S : Set V)).maxDegree : Finset ℕ) : Set ℕ)

private lemma maxDegree_congr_decidableRel {W : Type*} [fW : Fintype W] (H : SimpleGraph W)
    (inst₁ inst₂ : DecidableRel H.Adj) :
    @SimpleGraph.maxDegree W H fW inst₁ = @SimpleGraph.maxDegree W H fW inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

/-- Definitional expansion of `graphSensitivity` over subsets with `G.indepNum < S.card`. -/
theorem graphSensitivity_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphSensitivity G = sInf ((fun S : Finset V ↦ (G.induce (S : Set V)).maxDegree) ''
      {S : Finset V | G.indepNum < S.card}) := by
  classical
  rw [graphSensitivity]; congr 1; ext k
  simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_ofPred_eq]
  exact exists_congr fun S ↦ and_congr_right fun _ ↦ by
    rw [maxDegree_congr_decidableRel (G.induce (S : Set V))]

/-- Upper-bound `graphSensitivity G` by `(G.induce S).maxDegree` when `G.indepNum < S.card`. -/
theorem graphSensitivity_le_of_indepNum_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : G.indepNum < S.card) :
    graphSensitivity G ≤ (G.induce (S : Set V)).maxDegree := by
  rw [graphSensitivity_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower-bound criterion for `graphSensitivity G` over subsets with `G.indepNum < S.card`. -/
theorem le_graphSensitivity_of_forall {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hex : ∃ S : Finset V, G.indepNum < S.card)
    (h : ∀ S : Finset V, G.indepNum < S.card → k ≤ (G.induce (S : Set V)).maxDegree) :
    k ≤ graphSensitivity G := by
  obtain ⟨S₀, hS₀⟩ := hex; rw [graphSensitivity_def]
  refine le_csInf ⟨(G.induce (S₀ : Set V)).maxDegree, S₀, hS₀, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩; exact h S hS

/-- Every non-edgeless finite simple graph `G ≠ ⊥` has a subset `S` with `G.indepNum < S.card`. -/
theorem exists_indepNum_lt_card_of_ne_bot {V : Type*} [Finite V] {G : SimpleGraph V}
    (hne : G ≠ ⊥) : ∃ S : Finset V, G.indepNum < S.card := by
  let _ := Fintype.ofFinite V; obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨Finset.univ, lt_of_le_of_ne (hI.card_eq ▸ I.card_le_univ) fun heq ↦ ?_⟩
  have hI_univ := Finset.eq_univ_of_card I ((hI.card_eq.trans heq).trans Finset.card_univ)
  exact hne (eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦
    hI.isIndepSet (by simp [hI_univ]) (by simp [hI_univ]) (G.ne_of_adj hadj) hadj)

/-- Graph isomorphisms preserve the maximum degree of induced subgraphs on finsets. -/
theorem maxDegree_induce_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) :
    (H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)).maxDegree =
      (G.induce (S : Set V)).maxDegree :=
  (Iso.maxDegree_eq ⟨⟨fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
    fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp y.2; simpa [← hxe] using hx⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
    fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩, e.map_rel_iff⟩).symm

/-- Graph isomorphisms preserve `graphSensitivity`. -/
theorem graphSensitivity_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphSensitivity G = graphSensitivity H := by
  classical
  rw [graphSensitivity_def G, graphSensitivity_def H]; congr 1; ext k
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨S, hS, hk⟩ ↦ ⟨S.map e.toEquiv.toEmbedding,
      by simpa [← Iso.indepNum_eq e] using hS, by rw [maxDegree_induce_map_iso e S, hk]⟩,
    fun ⟨T, hT, hk⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding,
      by simpa [Iso.indepNum_eq e] using hT, by rw [maxDegree_induce_map_iso e.symm T, hk]⟩⟩

/-- For every `n ≥ 1`, `graphSensitivity (hypercubeGraph n) = ⌈√n⌉` (combining Huang's lower
bound and the Chung–Füredi–Graham–Seymour construction). -/
theorem graphSensitivity_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    graphSensitivity (hypercubeGraph n) = Nat.ceil (Real.sqrt (n : ℝ)) := by
  obtain ⟨S₀, hcard₀, hdeg₀, -⟩ := exists_card_gt_half_maxDegree_induce_hypercubeGraph_le hn
  have hind₀ : (hypercubeGraph n).indepNum < S₀.card := by
    rw [indepNum_hypercubeGraph hn, hcard₀]; omega
  refine le_antisymm ((graphSensitivity_le_of_indepNum_lt hind₀).trans hdeg₀)
    (le_graphSensitivity_of_forall ⟨S₀, hind₀⟩ fun S hS ↦ ?_)
  rw [indepNum_hypercubeGraph hn] at hS
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  exact ceil_sqrt_le_maxDegree_induce_hypercubeGraph (S := S) (by omega)

/-! ### 2. $m$-Part Partitions of $H(n, m)$, Maximum Degree, and Imbalance -/

/-- A partition $\Pi = (V_0, \ldots, V_{m-1})$ of the vertex set `Fin n → Fin m` of $H(n, m)$ into
$m$ pairwise disjoint finsets covering `Finset.univ` (allowing empty parts). -/
@[ext]
structure HammingPartition (n m : ℕ) where
  /-- The $m$ vertex parts of the partition. -/
  parts : Fin m → Finset (Fin n → Fin m)
  /-- Distinct parts are disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)
  /-- The union of all $m$ parts covers `Finset.univ`. -/
  biUnion_parts : Finset.univ.biUnion parts = Finset.univ

namespace HammingPartition

/-- Construct a `HammingPartition n m` from its associated vertex coloring via fiber preimages. -/
def ofColoring {n m : ℕ} (c : (Fin n → Fin m) → Fin m) : HammingPartition n m where
  parts i := Finset.univ.filter fun x ↦ c x = i
  pairwise_disjoint _ _ hij := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hij (h₁.symm.trans h₂)
  biUnion_parts := Finset.eq_univ_iff_forall.mpr fun x ↦
    Finset.mem_biUnion.mpr ⟨c x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

@[simp, grind =]
lemma ofColoring_parts {n m : ℕ} (c : (Fin n → Fin m) → Fin m) (i : Fin m) :
    (ofColoring c).parts i = Finset.univ.filter fun x ↦ c x = i := by
  rfl

@[grind =]
lemma mem_ofColoring_parts_iff {n m : ℕ} {c : (Fin n → Fin m) → Fin m} {i : Fin m}
    {x : Fin n → Fin m} : x ∈ (ofColoring c).parts i ↔ c x = i := by
  simp

/-- Every vertex `x : Fin n → Fin m` belongs to a unique part of `P : HammingPartition n m`. -/
theorem existsUnique_mem_parts {n m : ℕ} (P : HammingPartition n m) (x : Fin n → Fin m) :
    ∃! i : Fin m, x ∈ P.parts i := by
  obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (P.biUnion_parts ▸ Finset.mem_univ x)
  exact ⟨i, hxi, fun j hxj ↦ by_contra fun hij ↦
    Finset.disjoint_left.mp (P.pairwise_disjoint hij) hxj hxi⟩

/-- Extract the unique part index `i : Fin m` containing `x` in `P : HammingPartition n m`. -/
noncomputable def toColoring {n m : ℕ} (P : HammingPartition n m) (x : Fin n → Fin m) : Fin m :=
  (existsUnique_mem_parts P x).choose

@[simp, grind =]
lemma mem_parts_iff_toColoring_eq {n m : ℕ} (P : HammingPartition n m) (x : Fin n → Fin m)
    (i : Fin m) : x ∈ P.parts i ↔ P.toColoring x = i := by
  have hspec := (existsUnique_mem_parts P x).choose_spec
  change x ∈ P.parts i ↔ (existsUnique_mem_parts P x).choose = i
  exact ⟨fun hx ↦ (hspec.2 i hx).symm, fun h ↦ h ▸ hspec.1⟩

/-- Canonical equivalence between `HammingPartition n m` and `(Fin n → Fin m) → Fin m`. -/
noncomputable def equivColoring (n m : ℕ) :
    HammingPartition n m ≃ ((Fin n → Fin m) → Fin m) where
  toFun := toColoring
  invFun := ofColoring
  left_inv P := by ext i x; simp
  right_inv c := by
    ext x; exact congrArg Fin.val ((mem_parts_iff_toColoring_eq (ofColoring c) x (c x)).mp
      (mem_ofColoring_parts_iff.mpr rfl))

@[simp, grind =]
lemma equivColoring_apply {n m : ℕ} (P : HammingPartition n m) (x : Fin n → Fin m) :
    equivColoring n m P x = P.toColoring x := by rfl

@[simp, grind =]
lemma equivColoring_symm_apply {n m : ℕ} (c : (Fin n → Fin m) → Fin m) :
    (equivColoring n m).symm c = ofColoring c := by rfl

/-- The cardinalities of the $m$ parts of `P : HammingPartition n m` sum to $m^n$. -/
@[simp]
theorem sum_card_parts {n m : ℕ} (P : HammingPartition n m) :
    ∑ i : Fin m, (P.parts i).card = m ^ n := by
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P.parts :=
    fun _ _ _ _ hij ↦ P.pairwise_disjoint hij
  rw [← Finset.card_biUnion hdisj, P.biUnion_parts, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- The maximum degree $\Delta(\Pi)$ of an $m$-part partition `P : HammingPartition n m`. -/
noncomputable def maxDegree {n m : ℕ} (P : HammingPartition n m) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin m)).sup fun i ↦
    ((uniformHammingGraph n m).induce (P.parts i : Set (Fin n → Fin m))).maxDegree

/-- Definitional expansion of `HammingPartition.maxDegree`. -/
theorem maxDegree_def {n m : ℕ} (P : HammingPartition n m) :
    P.maxDegree = (Finset.univ : Finset (Fin m)).sup fun i ↦
      ((uniformHammingGraph n m).induce (P.parts i : Set (Fin n → Fin m))).maxDegree := by rfl

theorem maxDegree_le_iff {n m d : ℕ} {P : HammingPartition n m} :
    P.maxDegree ≤ d ↔ ∀ i : Fin m,
      ((uniformHammingGraph n m).induce (P.parts i : Set (Fin n → Fin m))).maxDegree ≤ d := by
  rw [maxDegree_def, Finset.sup_le_iff]; simp

/-- Characterization of `P.maxDegree ≤ d` for `ofColoring c` via monochromatic neighbors. -/
theorem maxDegree_ofColoring_le_iff {n m d : ℕ} {c : (Fin n → Fin m) → Fin m} :
    (ofColoring c).maxDegree ≤ d ↔ ∀ x : Fin n → Fin m,
      (((uniformHammingGraph n m).neighborFinset x).filter (fun y ↦ c y = c x)).card ≤ d := by
  rw [maxDegree_le_iff]
  simp_rw [PaperLib.SimpleGraph.maxDegree_induce_le_iff (uniformHammingGraph n m), ofColoring_parts]
  refine ⟨fun h x ↦ ?_, fun h i x hx ↦ ?_⟩
  · have hinter : (uniformHammingGraph n m).neighborFinset x ∩
        Finset.univ.filter (fun y ↦ c y = c x) =
      ((uniformHammingGraph n m).neighborFinset x).filter (fun y ↦ c y = c x) := by ext y; simp
    exact hinter ▸ h (c x) x (by simp)
  · have hcx : c x = i := (Finset.mem_filter.mp hx).2
    have hinter : (uniformHammingGraph n m).neighborFinset x ∩
        Finset.univ.filter (fun y ↦ c y = i) =
      ((uniformHammingGraph n m).neighborFinset x).filter (fun y ↦ c y = c x) := by
      ext y; simp [hcx]
    exact hinter ▸ h x

/-- The imbalance $\iota(\Pi) := \sum_i ||V_i| - m^{n-1}|$ of `P : HammingPartition n m`. -/
def imbalance {n m : ℕ} (P : HammingPartition n m) : ℕ :=
  ∑ i : Fin m, Int.natAbs (((P.parts i).card : ℤ) - (m : ℤ) ^ (n - 1))

/-- Definitional expansion of `HammingPartition.imbalance`. -/
theorem imbalance_def {n m : ℕ} (P : HammingPartition n m) :
    P.imbalance = ∑ i : Fin m, Int.natAbs (((P.parts i).card : ℤ) - (m : ℤ) ^ (n - 1)) := by rfl

/-- Real-cast expansion of `HammingPartition.imbalance` as $\sum_i ||V_i| - m^{n-1}|$. -/
theorem imbalance_cast_real {n m : ℕ} (P : HammingPartition n m) :
    (P.imbalance : ℝ) = ∑ i : Fin m, |((P.parts i).card : ℝ) - (m : ℝ) ^ (n - 1)| := by
  rw [imbalance_def P, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl

/-- Twice the total deficit of parts below $m^{n-1}$ equals `P.imbalance` when `1 ≤ n`. -/
theorem imbalance_eq_two_mul_sum_under {n m : ℕ} (hn : 1 ≤ n) (P : HammingPartition n m) :
    (P.imbalance : ℤ) = 2 * ∑ i ∈ (Finset.univ : Finset (Fin m)).filter
      (fun i ↦ ¬ ((m : ℤ) ^ (n - 1) ≤ ((P.parts i).card : ℤ))),
      ((m : ℤ) ^ (n - 1) - ((P.parts i).card : ℤ)) := by
  set M : ℤ := (m : ℤ) ^ (n - 1)
  set Pos := (Finset.univ : Finset (Fin m)).filter fun i ↦ M ≤ ((P.parts i).card : ℤ)
  set Neg := (Finset.univ : Finset (Fin m)).filter fun i ↦ ¬ (M ≤ ((P.parts i).card : ℤ))
  have hsum_tot : ∑ i : Fin m, (((P.parts i).card : ℤ) - M) = 0 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, P.sum_card_parts, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_succ', Nat.sub_add_cancel hn]
    push_cast; ring
  rw [imbalance_def, Nat.cast_sum]; simp_rw [Int.natCast_natAbs]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m ↦ M ≤ ((P.parts i).card : ℤ))]
  have hP_eq : ∑ i ∈ Pos, |((P.parts i).card : ℤ) - M| = ∑ i ∈ Pos, (((P.parts i).card : ℤ) - M) :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (by linarith [(Finset.mem_filter.mp hi).2])
  have hN_eq : ∑ i ∈ Neg, |((P.parts i).card : ℤ) - M| = ∑ i ∈ Neg, (M - ((P.parts i).card : ℤ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [abs_of_neg (by linarith [not_le.mp (Finset.mem_filter.mp hi).2])]; ring
  have hsplit_tot := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m ↦ M ≤ ((P.parts i).card : ℤ)) (fun i ↦ ((P.parts i).card : ℤ) - M)).trans
    hsum_tot
  have hneg_sum : ∑ i ∈ Neg, (((P.parts i).card : ℤ) - M) =
      -∑ i ∈ Neg, (M - ((P.parts i).card : ℤ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ i ∈ Pos, |((P.parts i).card : ℤ) - M|) +
    (∑ i ∈ Neg, |((P.parts i).card : ℤ) - M|) = _; rw [hP_eq, hN_eq]; linarith

/-- Sharp global upper bound `P.imbalance ≤ 2 * (m - 1) * m ^ (n - 1)` for `1 ≤ n` and `1 ≤ m`. -/
theorem imbalance_le_two_mul_pred_mul_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P : HammingPartition n m) : P.imbalance ≤ 2 * (m - 1) * m ^ (n - 1) := by
  set M : ℤ := (m : ℤ) ^ (n - 1)
  set Pos := (Finset.univ : Finset (Fin m)).filter fun i ↦ M ≤ ((P.parts i).card : ℤ)
  set Neg := (Finset.univ : Finset (Fin m)).filter fun i ↦ ¬ (M ≤ ((P.parts i).card : ℤ))
  have hPos_ne : Pos.Nonempty := by_contra fun hP0 ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hP0
    have hlt : ∀ i : Fin m, (P.parts i).card < m ^ (n - 1) := fun i ↦ by
      have hi : i ∉ Pos := by simp [hP0]
      simp only [Pos, M, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      exact_mod_cast hi
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ hlt i
    rw [P.sum_card_parts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← pow_succ', Nat.sub_add_cancel hn] at hsum_lt; exact lt_irrefl _ hsum_lt
  have hNeg_card : Neg.card ≤ m - 1 := by
    have hcard_add : Pos.card + Neg.card = m := by
      simpa [Pos, Neg] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ M ≤ ((P.parts i).card : ℤ))
    have := Finset.card_pos.mpr hPos_ne; omega
  have hle_int : (P.imbalance : ℤ) ≤ ((2 * (m - 1) * m ^ (n - 1) : ℕ) : ℤ) := by
    rw [imbalance_eq_two_mul_sum_under hn P]
    have hsum_le : ∑ i ∈ Neg, (M - ((P.parts i).card : ℤ)) ≤ ∑ _i ∈ Neg, M :=
      Finset.sum_le_sum fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℤ) (P.parts i).card]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard_mul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℤ).mpr hNeg_card)
      (by positivity : 0 ≤ M)
    have hrhs : ((2 * (m - 1) * m ^ (n - 1) : ℕ) : ℤ) = 2 * ((m - 1 : ℕ) : ℤ) * M := by dsimp [M]
    change 2 * ∑ i ∈ Neg, (M - ((P.parts i).card : ℤ)) ≤ _; linarith
  exact_mod_cast hle_int

/-- Every imbalanced $m$-part partition `P` (`0 < P.imbalance`) of $H(n, m)$ (`1 ≤ n`, `1 ≤ m`)
satisfies `graphSensitivity (uniformHammingGraph n m) ≤ P.maxDegree`. -/
theorem graphSensitivity_le_maxDegree_of_imbalance_pos {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (P : HammingPartition n m) (himb : 0 < P.imbalance) :
    graphSensitivity (uniformHammingGraph n m) ≤ P.maxDegree := by
  have hex : ∃ i : Fin m, m ^ (n - 1) < (P.parts i).card := by
    by_contra hall; push Not at hall
    have hsum_eq : ∑ i : Fin m, (P.parts i).card = ∑ _i : Fin m, m ^ (n - 1) := by
      rw [P.sum_card_parts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← pow_succ', Nat.sub_add_cancel hn]
    have heq_all := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hall i).mp hsum_eq
    have himb0 : P.imbalance = 0 := by
      rw [imbalance_def]; exact Finset.sum_eq_zero fun i hi ↦ by
        rw [heq_all i hi, Nat.cast_pow, sub_self, Int.natAbs_zero]
    omega
  obtain ⟨i, hi⟩ := hex
  have hind : (uniformHammingGraph n m).indepNum < (P.parts i).card := by
    rwa [indepNum_uniformHammingGraph hn hm]
  refine (graphSensitivity_le_of_indepNum_lt hind).trans ?_; rw [maxDegree_def]
  exact Finset.le_sup (f := fun j : Fin m ↦
    ((uniformHammingGraph n m).induce (P.parts j : Set (Fin n → Fin m))).maxDegree)
    (Finset.mem_univ i)

end HammingPartition

/-! ### 3. Coordinate-Block Summation Lift for Subgraphs and Partitions -/

/-- The `Fin.val` of a finite sum in `Fin m` equals the sum of `Fin.val` reduced modulo `m`. -/
theorem fin_val_sum_mod {α : Type*} (s : Finset α) {m : ℕ} [NeZero m] (f : α → Fin m) :
    (∑ a ∈ s, f a).1 = (∑ a ∈ s, (f a).1) % m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Fin.val_add, ih, Nat.add_mod_mod]

/-- Residue-class block-summation map $\sigma : H(n, m) \to H(n', m)$ (`1 ≤ m`) sending `x` to
`r ↦ (∑_{j % n' = r} x_j) mod m`. -/
def hammingLiftMap {n n' m : ℕ} (hm : 1 ≤ m) (x : Fin n → Fin m) (r : Fin n') : Fin m :=
  ⟨(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r.1), (x j).1) % m, Nat.mod_lt _ hm⟩

/-- Definitional expansion of `hammingLiftMap`. -/
theorem hammingLiftMap_def {n n' m : ℕ} (hm : 1 ≤ m) (x : Fin n → Fin m) (r : Fin n') :
    hammingLiftMap hm x r =
      ⟨(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r.1), (x j).1) % m,
        Nat.mod_lt _ hm⟩ := by
  rfl

private lemma hammingLiftMap_eq_sum {n n' m : ℕ} (hm : 1 ≤ m) [NeZero m]
    (x : Fin n → Fin m) (r : Fin n') :
    hammingLiftMap hm x r = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r.1), x j := by
  apply Fin.ext; rw [hammingLiftMap_def, fin_val_sum_mod]

/-- Lift a vertex subset `S' ⊆ V(H(n', m))` to its preimage under `hammingLiftMap`. -/
def liftSubgraph (n : ℕ) {n' m : ℕ} (hm : 1 ≤ m)
    (S' : Finset (Fin n' → Fin m)) : Finset (Fin n → Fin m) :=
  Finset.univ.filter fun x ↦ hammingLiftMap hm x ∈ S'

@[simp, grind =]
lemma mem_liftSubgraph_iff {n n' m : ℕ} {hm : 1 ≤ m} {S' : Finset (Fin n' → Fin m)}
    {x : Fin n → Fin m} : x ∈ liftSubgraph n hm S' ↔ hammingLiftMap hm x ∈ S' := by
  simp [liftSubgraph]

/-- Lift an $m$-part partition `P'` of $H(n', m)$ to an $m$-part partition of $H(n, m)`. -/
def liftPartition (n : ℕ) {n' m : ℕ} (hm : 1 ≤ m)
    (P' : HammingPartition n' m) : HammingPartition n m where
  parts i := liftSubgraph n hm (P'.parts i)
  pairwise_disjoint _ _ hij := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦
    Finset.disjoint_left.mp (P'.pairwise_disjoint hij) h₁ h₂
  biUnion_parts := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp
      (P'.biUnion_parts ▸ Finset.mem_univ (hammingLiftMap hm x))
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_liftSubgraph_iff.mpr hmem⟩

@[simp, grind =]
lemma liftPartition_parts (n : ℕ) {n' m : ℕ} (hm : 1 ≤ m)
    (P' : HammingPartition n' m) (i : Fin m) :
    (liftPartition n hm P').parts i = liftSubgraph n hm (P'.parts i) := by rfl

private lemma hammingLiftMap_eq_pivot_add {n n' m : ℕ} (hm : 1 ≤ m) [NeZero m] (hnn' : n' ≤ n)
    (x : Fin n → Fin m) (r : Fin n') :
    hammingLiftMap hm x r = x ⟨r.1, lt_of_lt_of_le r.2 hnn'⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n' ≤ j.1 ∧ j.1 % n' = r.1), x j := by
  rw [hammingLiftMap_eq_sum]; set r₀ : Fin n := ⟨r.1, lt_of_lt_of_le r.2 hnn'⟩
  have hr₀_mem : r₀ ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r.1) := by
    simp [r₀, Nat.mod_eq_of_lt r.2]
  rw [← Finset.add_sum_erase _ _ hr₀_mem]; congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hne, hmod⟩ ↦ ⟨by_contra fun hlt ↦
      hne (Fin.ext ((Nat.mod_eq_of_lt (not_le.mp hlt)).symm.trans hmod)), hmod⟩,
    fun ⟨hge, hmod⟩ ↦ ⟨fun heq ↦ not_le_of_gt r.2 (by rw [heq] at hge; exact hge), hmod⟩⟩

private lemma card_fiber_hammingLiftMap {n n' m : ℕ} (hm : 1 ≤ m) (hnn' : n' ≤ n)
    (x' : Fin n' → Fin m) :
    (Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = x').card =
      m ^ (n - n') := by
  let _ : NeZero m := ⟨by omega⟩
  let addHead (c : Fin n' → Fin m) (x : Fin n → Fin m) (j : Fin n) : Fin m :=
    if hj : j.1 < n' then x j + c ⟨j.1, hj⟩ else x j
  have hadd_lift : ∀ (c : Fin n' → Fin m) (x : Fin n → Fin m),
      hammingLiftMap hm (addHead c x) = hammingLiftMap hm x + c := fun c x ↦ by
    ext r; rw [hammingLiftMap_eq_pivot_add hm hnn', Pi.add_apply,
      hammingLiftMap_eq_pivot_add hm hnn']
    have hpiv : addHead c x ⟨r.1, lt_of_lt_of_le r.2 hnn'⟩ =
        x ⟨r.1, lt_of_lt_of_le r.2 hnn'⟩ + c r := by simp [addHead, r.2]
    have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n' ≤ j.1 ∧ j.1 % n' = r.1),
        addHead c x j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n' ≤ j.1 ∧ j.1 % n' = r.1), x j :=
      Finset.sum_congr rfl fun j hj ↦
        dite_eq_right_of_eq_false (eq_false (not_lt.mpr (Finset.mem_filter.mp hj).2.1))
    rw [hpiv, htail, add_right_comm]
  have hadd_add : ∀ (c₁ c₂ : Fin n' → Fin m) (x : Fin n → Fin m),
      addHead c₁ (addHead c₂ x) = addHead (c₁ + c₂) x := fun c₁ c₂ x ↦ funext fun j ↦ by
    dsimp [addHead]; split_ifs with hj
    · rw [add_assoc, add_comm (c₂ _)]
    · rfl
  have h0 : ∀ z : Fin n → Fin m, addHead 0 z = z := fun z ↦ funext fun j ↦ by
    dsimp [addHead]; split_ifs <;> simp
  have hfiber_eq : ∀ y' : Fin n' → Fin m,
      (Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = y').card =
      (Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = x').card := fun y' ↦ by
    refine Finset.card_bij (fun x _ ↦ addHead (x' - y') x) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [hadd_lift, hx.2, add_sub_cancel]⟩
    · intro x₁ _ x₂ _ h
      simpa [hadd_add, sub_add_sub_cancel', h0] using congrArg (addHead (y' - x')) h
    · intro z hz; rw [Finset.mem_filter] at hz
      refine ⟨addHead (y' - x') z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hadd_lift, hz.2, add_sub_cancel]⟩, ?_⟩
      rw [hadd_add, sub_add_sub_cancel', sub_self, h0]
  have hbi : (Finset.univ : Finset (Fin n → Fin m)) = Finset.univ.biUnion
      (fun y' : Fin n' → Fin m ↦ Finset.univ.filter fun x ↦ hammingLiftMap hm x = y') := by
    ext x; simp
  have hdisj : (↑(Finset.univ : Finset (Fin n' → Fin m)) : Set (Fin n' → Fin m)).PairwiseDisjoint
      (fun y' ↦ Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = y') :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  set F := Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = x'
  have hmul : m ^ n' * F.card = m ^ n' * m ^ (n - n') := by
    calc m ^ n' * F.card = ∑ _y' : Fin n' → Fin m, F.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      _ = ∑ y' : Fin n' → Fin m,
            (Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = y').card :=
          Finset.sum_congr rfl fun y' _ ↦ (hfiber_eq y').symm
      _ = (Finset.univ : Finset (Fin n → Fin m)).card :=
          (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hbi.symm)
      _ = m ^ n' * m ^ (n - n') := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le hnn']
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hm n') hmul

/-- Exact vertex count of a lifted subgraph: for `1 ≤ m` and `n' ≤ n`,
`(liftSubgraph n hm S').card = S'.card * m ^ (n - n')`. -/
theorem card_liftSubgraph {n n' m : ℕ} (hm : 1 ≤ m) (hnn' : n' ≤ n)
    (S' : Finset (Fin n' → Fin m)) : (liftSubgraph n hm S').card = S'.card * m ^ (n - n') := by
  have hbi : liftSubgraph n hm S' =
      S'.biUnion (fun x' ↦ Finset.univ.filter fun x ↦ hammingLiftMap hm x = x') := by
    ext x; simp [liftSubgraph]
  have hdisj : (S' : Set (Fin n' → Fin m)).PairwiseDisjoint
      (fun x' ↦ Finset.univ.filter fun x : Fin n → Fin m ↦ hammingLiftMap hm x = x') :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hbi, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun x' _ ↦ card_fiber_hammingLiftMap hm hnn' x',
    Finset.sum_const, smul_eq_mul]

/-- Exact ceiling-division identity `⌈(n : ℝ) / d⌉₊ = (n + d - 1) / d` for `1 ≤ d`. -/
theorem ceil_div_eq_add_pred_div {n d : ℕ} (hd : 1 ≤ d) :
    Nat.ceil ((n : ℝ) / (d : ℝ)) = (n + d - 1) / d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (show d - 1 < d by omega)]
  · set q := (n + d - 1) / d
    have hq_eq : q = (n - 1) / d + 1 := by
      dsimp only [q]; rw [show n + d - 1 = (n - 1) + d by omega, Nat.add_div_right _ hd]
    have hlow : d * (q - 1) < n := by
      have hdiv := Nat.div_mul_le_self (n - 1) d; rw [hq_eq, Nat.add_sub_cancel, mul_comm]; omega
    have hhigh : n ≤ d * q := by
      have hdiv := Nat.div_add_mod (n - 1) d; have hmod := Nat.mod_lt (n - 1) hd
      rw [hq_eq, mul_add, mul_one]; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hq_pos : 1 ≤ q := hq_eq ▸ Nat.succ_pos _
    refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hd_pos, mul_comm]; exact_mod_cast hlow
    · rw [div_le_iff₀ hd_pos, mul_comm]; exact_mod_cast hhigh

/-- Exact floor-division identity `⌊(a : ℝ) / b⌋₊ = a / b` for natural numbers (`1 ≤ b`). -/
theorem floor_natCast_div_eq_div (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    Nat.floor ((a : ℝ) / (b : ℝ)) = a / b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
  · rw [le_div_iff₀ hb_pos]; exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb_pos]; have hdiv := Nat.div_add_mod a b; have hmod := Nat.mod_lt a hb
    exact_mod_cast (show a < (a / b + 1) * b by nlinarith)

/-- Arithmetic complement identity for coordinate lifting: for `1 ≤ d`,
`n - ⌈n / d⌉ = ⌊n (d - 1) / d⌋ = (n * (d - 1)) / d`. -/
theorem sub_ceil_div_eq_floor_mul_pred_div (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    n - Nat.ceil ((n : ℝ) / (d : ℝ)) = Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) ∧
    Nat.floor (((n * (d - 1) : ℕ) : ℝ) / (d : ℝ)) = (n * (d - 1)) / d := by
  have hfloor := floor_natCast_div_eq_div (n * (d - 1)) hd
  refine ⟨?_, hfloor⟩; rw [ceil_div_eq_add_pred_div hd, hfloor]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (show d - 1 < d by omega)]
  · set q := (n + d - 1) / d; set r := (n + d - 1) % d
    have hdiv : d * q + r = n + d - 1 := Nat.div_add_mod (n + d - 1) d
    have hr_lt : r < d := Nat.mod_lt _ hd
    have hq_le_n : q ≤ n := by
      have hqe : q = (n - 1) / d + 1 := by
        dsimp only [q]; rw [show n + d - 1 = (n - 1) + d by omega, Nat.add_div_right _ hd]
      have := Nat.div_le_self (n - 1) d; omega
    have hrew : n * (d - 1) = (d - 1 - r) + (n - q) * d := by
      have hz : ((n * (d - 1) : ℕ) : ℤ) = (((d - 1 - r) + (n - q) * d : ℕ) : ℤ) := by
        have hdz : (((d * q + r : ℕ) : ℤ)) = ((n + d - 1 : ℕ) : ℤ) := by exact_mod_cast hdiv
        push_cast [Nat.cast_sub hd, Nat.cast_sub (show 1 ≤ n + d by omega),
          Nat.cast_sub (show r ≤ d - 1 by omega), Nat.cast_sub hq_le_n] at hdz ⊢; linarith
      exact_mod_cast hz
    rw [hrew, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]

private lemma hammingLiftMap_update {n n' m : ℕ} (hm : 1 ≤ m) [NeZero m] (hn' : 1 ≤ n')
    (x : Fin n → Fin m) (j₀ : Fin n) (a : Fin m) :
    hammingLiftMap hm (Function.update x j₀ a) =
      Function.update (hammingLiftMap hm x) ⟨j₀.1 % n', Nat.mod_lt _ hn'⟩
        (hammingLiftMap hm x ⟨j₀.1 % n', Nat.mod_lt _ hn'⟩ + (a - x j₀)) := by
  set r₀ : Fin n' := ⟨j₀.1 % n', Nat.mod_lt _ hn'⟩; ext r; rw [hammingLiftMap_eq_sum]
  by_cases hrr : r = r₀
  · subst hrr; rw [Function.update_self, hammingLiftMap_eq_sum]
    have hj₀ : j₀ ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r₀.1) := by simp [r₀]
    rw [← Finset.add_sum_erase _ _ hj₀, ← Finset.add_sum_erase _ (fun j ↦ x j) hj₀,
      Function.update_self]
    have herase : (∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r₀.1)).erase j₀,
        Function.update x j₀ a j) =
      ∑ j ∈ (Finset.univ.filter (fun j : Fin n ↦ j.1 % n' = r₀.1)).erase j₀, x j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [herase, add_right_comm, add_sub_cancel]
  · rw [Function.update_of_ne hrr, hammingLiftMap_eq_sum]
    refine congrArg Fin.val (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hne : j ≠ j₀ := fun h ↦ hrr (Fin.ext (by subst h; exact (Finset.mem_filter.mp hj).2.symm))
    simp [hne]

/-- Natural-division form of the maximum-degree bound for lifted subgraphs: for `1 ≤ m` and
`1 ≤ n'`, `Δ(H(n, m)[liftSubgraph n hm S']) ≤ ((n + n' - 1) / n') * Δ(H(n', m)[S'])`. -/
theorem maxDegree_induce_liftSubgraph_le_div {n n' m : ℕ} (hm : 1 ≤ m) (hn' : 1 ≤ n')
    (S' : Finset (Fin n' → Fin m)) :
    ((uniformHammingGraph n m).induce (liftSubgraph n hm S' : Set (Fin n → Fin m))).maxDegree ≤
      ((n + n' - 1) / n') * ((uniformHammingGraph n' m).induce
        (S' : Set (Fin n' → Fin m))).maxDegree := by
  let _ : NeZero m := ⟨by omega⟩
  set q := (n + n' - 1) / n'
  set d' := ((uniformHammingGraph n' m).induce (S' : Set (Fin n' → Fin m))).maxDegree
  rw [maxDegree_induce_le_iff (uniformHammingGraph n m)]; intro x hx
  have hx' : hammingLiftMap hm x ∈ S' := mem_liftSubgraph_iff.mp hx
  set N := (uniformHammingGraph n m).neighborFinset x ∩ liftSubgraph n hm S'
  set N' := (uniformHammingGraph n' m).neighborFinset (hammingLiftMap hm x) ∩ S'
  have hsub : N ⊆ N'.biUnion (fun y' ↦ N.filter fun y ↦ hammingLiftMap hm y = y') := by
    intro y hy; obtain ⟨hadj, hyS⟩ := Finset.mem_inter.mp hy
    rw [mem_neighborFinset, uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
      piHammingGraph_adj_iff_exists_update] at hadj
    obtain ⟨j₀, a, ha, rfl⟩ := hadj
    have hadj' : (uniformHammingGraph n' m).Adj (hammingLiftMap hm x)
        (hammingLiftMap hm (Function.update x j₀ a)) := by
      rw [hammingLiftMap_update hm hn']
      exact adj_uniformHammingGraph_update (hammingLiftMap hm x) _ fun heq ↦
        ha (sub_eq_zero.mp (add_left_cancel (heq.trans (add_zero _).symm)))
    exact Finset.mem_biUnion.mpr ⟨hammingLiftMap hm (Function.update x j₀ a),
      Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj', mem_liftSubgraph_iff.mp hyS⟩,
      Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hfiber_le : ∀ y' ∈ N', (N.filter fun y ↦ hammingLiftMap hm y = y').card ≤ q := by
    intro y' hy'
    obtain ⟨r₀, hne_r₀, _⟩ := uniformHammingGraph_adj.mp
      ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hy').1)
    let F := N.filter fun y ↦ hammingLiftMap hm y = y'
    have hex_coord : ∀ y ∈ F, ∃ j : Fin n,
        j.1 % n' = r₀.1 ∧ y = Function.update x j (x j + (y' r₀ - hammingLiftMap hm x r₀)) := by
      intro y hyF; obtain ⟨hyN, hly⟩ := Finset.mem_filter.mp hyF
      have hadj := (mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hyN).1
      rw [uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
        piHammingGraph_adj_iff_exists_update] at hadj
      obtain ⟨j, a, _, rfl⟩ := hadj
      have hupd := (hammingLiftMap_update hm hn' x j a).symm.trans hly
      set rj : Fin n' := ⟨j.1 % n', Nat.mod_lt _ hn'⟩
      have hrj_eq : rj = r₀ := by_contra fun hne_rj ↦ hne_r₀ (by
        have hval := congrFun hupd r₀; rwa [Function.update_of_ne (Ne.symm hne_rj)] at hval)
      have hval_r₀ := congrFun hupd rj; rw [Function.update_self, hrj_eq] at hval_r₀
      exact ⟨j, congrArg Fin.val hrj_eq, congrArg (Function.update x j)
        (by rw [← eq_sub_of_add_eq' hval_r₀, add_sub_cancel])⟩
    choose coordFn hcoord using hex_coord
    let quotMap : {y : Fin n → Fin m // y ∈ F} → Fin q := fun y ↦
      ⟨(coordFn y.1 y.2).1 / n', by
        have hj_lt := (coordFn y.1 y.2).2
        have hq_eq : q = (n - 1) / n' + 1 := by
          dsimp only [q]; rw [show n + n' - 1 = (n - 1) + n' by omega, Nat.add_div_right _ hn']
        have hle : (coordFn y.1 y.2).1 / n' ≤ (n - 1) / n' := Nat.div_le_div_right (by omega)
        omega⟩
    have hquot_inj : Function.Injective quotMap := fun y₁ y₂ hq ↦ by
      have hdiv₁ := Nat.div_add_mod (coordFn y₁.1 y₁.2).1 n'
      have hdiv₂ := Nat.div_add_mod (coordFn y₂.1 y₂.2).1 n'
      have hqe : (coordFn y₁.1 y₁.2).1 / n' = (coordFn y₂.1 y₂.2).1 / n' := congrArg Fin.val hq
      have hjeq : coordFn y₁.1 y₁.2 = coordFn y₂.1 y₂.2 :=
        Fin.ext (by rw [← hdiv₁, ← hdiv₂, hqe, (hcoord y₁.1 y₁.2).1, (hcoord y₂.1 y₂.2).1])
      apply Subtype.ext; rw [(hcoord y₁.1 y₁.2).2, (hcoord y₂.1 y₂.2).2, hjeq]
    rw [← Fintype.card_coe]
    exact (Fintype.card_le_of_injective quotMap hquot_inj).trans_eq (Fintype.card_fin q)
  calc N.card ≤ (N'.biUnion (fun y' ↦ N.filter fun y ↦ hammingLiftMap hm y = y')).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y' ∈ N', (N.filter fun y ↦ hammingLiftMap hm y = y').card := Finset.card_biUnion_le
    _ ≤ ∑ _y' ∈ N', q := Finset.sum_le_sum hfiber_le
    _ = q * N'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ q * d' := Nat.mul_le_mul_left q
      (card_neighborFinset_inter_le_maxDegree_induce (uniformHammingGraph n' m) hx')

/-- Ceiling-form maximum-degree bound for lifted subgraphs: for `1 ≤ m` and `1 ≤ n'`,
`Δ(H(n, m)[liftSubgraph n hm S']) ≤ ⌈(n : ℝ) / n'⌉₊ * Δ(H(n', m)[S'])`. -/
theorem maxDegree_induce_liftSubgraph_le {n n' m : ℕ} (hm : 1 ≤ m) (hn' : 1 ≤ n')
    (S' : Finset (Fin n' → Fin m)) :
    ((uniformHammingGraph n m).induce (liftSubgraph n hm S' : Set (Fin n → Fin m))).maxDegree ≤
      Nat.ceil ((n : ℝ) / (n' : ℝ)) *
        ((uniformHammingGraph n' m).induce (S' : Set (Fin n' → Fin m))).maxDegree := by
  rw [ceil_div_eq_add_pred_div hn']; exact maxDegree_induce_liftSubgraph_le_div hm hn' S'

/-- Exact imbalance scaling under `liftPartition`: for `1 ≤ m`, `1 ≤ n'`, and `n' ≤ n`,
`(liftPartition n hm P').imbalance = m ^ (n - n') * P'.imbalance`. -/
theorem imbalance_liftPartition {n n' m : ℕ} (hm : 1 ≤ m) (hn' : 1 ≤ n') (hnn' : n' ≤ n)
    (P' : HammingPartition n' m) :
    (liftPartition n hm P').imbalance = m ^ (n - n') * P'.imbalance := by
  rw [HammingPartition.imbalance_def, HammingPartition.imbalance_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [liftPartition_parts, card_liftSubgraph hm hnn']
  have hpow : (m : ℤ) ^ (n - 1) = (m : ℤ) ^ (n - n') * (m : ℤ) ^ (n' - 1) := by
    rw [← pow_add, show n - n' + (n' - 1) = n - 1 by omega]
  have hdiff : ((((P'.parts i).card * m ^ (n - n') : ℕ) : ℤ) - (m : ℤ) ^ (n - 1)) =
      (m : ℤ) ^ (n - n') * (((P'.parts i).card : ℤ) - (m : ℤ) ^ (n' - 1)) := by
    rw [hpow]; push_cast; ring
  rw [hdiff, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

end Papers.arxiv_2505_08951
