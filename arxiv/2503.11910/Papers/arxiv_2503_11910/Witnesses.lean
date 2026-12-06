module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Tulchinskii, Daria Voronkova, Ilya
   Trofimov, Evgeny Burnaev, Serguei Barannikov, "RTD-Lite: Scalable Topological Analysis for
   Comparing Weighted Graphs in Learning Tasks", arXiv:2503.11910 (v1),
   https://arxiv.org/abs/2503.11910v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_11910.Homology

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Simplicial Filtrations, Point-Cloud Loss, Intended-Domain Witnesses, and Endpoint Counterexamples

Formalizes the remaining mathematical constructions of Tulchinskii et al. (arXiv:2503.11910v1)
and establishes joint intended-domain non-vacuity and sharp endpoint counterexamples:

- **Appendix B**: the clique-complex simplicial filtration
  `sublevelCliqueComplex G α := (sublevelGraph G α).cliqueComplex` associated with the sublevel
  graph family $G^{\le \alpha}$, its scale monotonicity, and its 1-skeleton identity
  `oneSkeleton_sublevelCliqueComplex`.
- **Section 3.3, Section 3.4 & Section 5.3**: `0.9`-quantile-aligned
  RTD-Lite discrepancy `rtdlNormalized`, symmetric RTD-Lite discrepancy `symmRtdLite`, and the
  quantile-normalized RTD-Lite autoencoder training loss functional `rtdLiteAutoencoderLoss` on
  finite point clouds in `EuclideanSpace ℝ (Fin d)`, together with positive scale invariance of
  the RTD-Lite regularizer.
- **Concrete intended-domain witnesses (`Fin 3`)**: two complete connected weighted graphs `graphA`
  and `graphB` realized as metric point clouds on `Fin 3` with aligned `0.9`-quantiles (`= 4`)
  such that `rtdLiteSum > 0`, nontrivial closing-edge permutation, positive kernel dimension at
  intermediate scales, and verified Proposition 1, Proposition 2, Equation (1), and Appendix H,
  Lemma H.1.
- **Compiling endpoint counterexamples (`README.md#formalization-notes`)**: on the same
  connected metric-graph pair `(graphA, graphB)` satisfying all standing assumptions of the paper
  (including identical `0.9`-quantiles), Lemma H.1 fails at the right endpoint $\alpha = a_{t(e)}$
  under closed intervals $[c_e, a_{t(e)}]$ (both with and without zero-length bars) and fails at
  the left endpoint $\alpha = c_e$ under open intervals $(c_e, a_{t(e)})$.

## Main declarations

- `Papers.arxiv_2503_11910.sublevelCliqueComplex`,
  `Papers.arxiv_2503_11910.sublevelCliqueComplex_mono`,
  `Papers.arxiv_2503_11910.oneSkeleton_sublevelCliqueComplex`.
- `Papers.arxiv_2503_11910.rtdl`, `Papers.arxiv_2503_11910.rtdlNormalized`,
  `Papers.arxiv_2503_11910.symmRtdLite`, `Papers.arxiv_2503_11910.rtdLiteAutoencoderLoss`,
  `Papers.arxiv_2503_11910.rtdLiteAutoencoderLoss_scale_latent`.
- `Papers.arxiv_2503_11910.cloudA`, `Papers.arxiv_2503_11910.cloudB`,
  `Papers.arxiv_2503_11910.graphA`, `Papers.arxiv_2503_11910.graphB`,
  `Papers.arxiv_2503_11910.sortedMSTA`, `Papers.arxiv_2503_11910.sortedMSTC`.
- `Papers.arxiv_2503_11910.witness_main_theorems_fin_three`: joint intended-domain witness.
- `Papers.arxiv_2503_11910.counterexample_appendix_lemma_closed_intervals`,
  `Papers.arxiv_2503_11910.counterexample_appendix_lemma_open_intervals`: compiling endpoint
  disproofs for `README.md#formalization-notes`.

## Source correspondence

- `main.tex` (arXiv:2503.11910v1):
  - Section 3.1–3.3 & Section 5.3: `rtdl`, `rtdlNormalized`,
    `symmRtdLite`, `rtdLiteAutoencoderLoss`, `rtdLiteAutoencoderLoss_scale_latent`.
  - Appendix B: `sublevelCliqueComplex`,
    `sublevelCliqueComplex_mono`, `oneSkeleton_sublevelCliqueComplex`.
  - Appendix H, Lemma H.1: `witness_main_theorems_fin_three`,
    `counterexample_appendix_lemma_closed_intervals`,
    `counterexample_appendix_lemma_open_intervals`.

## Formalization Notes

- Documents and proves the endpoint counterexamples for closed `[c_e, a_{t(e)}]` vs. open
  `(c_e, a_{t(e)})` intervals in Appendix H, Lemma H.1 (`README.md#formalization-notes`).
- `rtdLiteAutoencoderLoss` carries explicit `Function.Injective` hypotheses on `X` and `Z`
  (via `ofPointCloud`), matching `main.tex:951` that $A^{\le 0}$ and $C^{\le 0}$ are edgeless.
-/

public section

namespace Papers.arxiv_2503_11910

open SimpleGraph PaperLib.SimpleGraph Finset

/-! ### Sublevel Clique-Complex Filtration -/

section SimplicialFiltration

variable {V : Type*}

/-- The Whitney clique abstract simplicial complex associated with the threshold subgraph
$G^{\le \alpha}$, containing a $k$-simplex for every $(k + 1)$-clique of $G^{\le \alpha}$. -/
def sublevelCliqueComplex (G : WeightedGraph V) (α : ℝ) : AbstractSimplicialComplex V :=
  (sublevelGraph G α).cliqueComplex

/-- Monotonicity of the simplicial filtration `α ↦ sublevelCliqueComplex G α`: for `α ≤ β`, every
simplex of `sublevelCliqueComplex G α` is a simplex of `sublevelCliqueComplex G β`. -/
theorem sublevelCliqueComplex_mono (G : WeightedGraph V) {α β : ℝ} (h : α ≤ β) :
    sublevelCliqueComplex G α ≤ sublevelCliqueComplex G β :=
  AbstractSimplicialComplex.gcOneSkeletonCliqueComplex.monotone_u (sublevelGraph_mono G h)

/-- Simplicial inclusion map `sublevelCliqueComplex G α → sublevelCliqueComplex G β` for `α ≤ β`. -/
def sublevelCliqueComplexInclusion [DecidableEq V] (G : WeightedGraph V) {α β : ℝ} (h : α ≤ β) :
    PreAbstractSimplicialComplex.SimplicialMap
      (sublevelCliqueComplex G α).toPreAbstractSimplicialComplex
      (sublevelCliqueComplex G β).toPreAbstractSimplicialComplex :=
  Hom.cliqueComplexMap (Hom.ofLE (sublevelGraph_mono G h))

/-- The `1`-skeleton of `sublevelCliqueComplex G α` recovers `sublevelGraph G α` exactly. -/
@[simp]
theorem oneSkeleton_sublevelCliqueComplex (G : WeightedGraph V) (α : ℝ) :
    (sublevelCliqueComplex G α).oneSkeleton = sublevelGraph G α :=
  SimpleGraph.oneSkeleton_cliqueComplex (sublevelGraph G α)

end SimplicialFiltration

/-! ### Quantile-Normalized RTDL, Symmetrized RTDL, and Autoencoder Loss -/

section PointCloudLoss

/-- Canonical RTD-Lite scalar discrepancy `RTDL(A, B) = s_A - s_C` of two weighted graphs `A, B`
on a finite vertex type `V` with `A` connected, obtained from their minimum spanning tree
weights. -/
noncomputable def rtdl {V : Type*} [Fintype V] (A B : WeightedGraph V)
    (hA : A.graph.Connected) : ℝ :=
  let hC := auxGraph_connected_left (B := B) hA
  let T_A := (exists_isSortedMST A hA).choose
  let T_C := (exists_isSortedMST (auxGraph A B) hC).choose
  rtdLiteSumOnly A B (mstEdgeFinset T_A) (mstEdgeFinset T_C)

/-- `rtdl A B hA` agrees with `rtdLiteSum hT_C hT_A` for every choice of sorted MSTs `T_C` of
`auxGraph A B` and `T_A` of `A`. -/
theorem rtdl_eq_rtdLiteSum {V : Type*} [Fintype V] {A B : WeightedGraph V}
    (hA : A.graph.Connected) {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) :
    rtdl A B hA = rtdLiteSum hT_C hT_A := by
  have hC := auxGraph_connected_left (B := B) hA
  have hT_A0 := (exists_isSortedMST A hA).choose_spec
  have hT_C0 := (exists_isSortedMST (auxGraph A B) hC).choose_spec
  exact (rtdLiteSum_eq_rtdLiteSumOnly_of_isMinSpanningTree hT_C hT_A hT_A0.isMST hT_C0.isMST).symm

/-- Nonnegativity of `rtdl A B hA`. -/
theorem rtdl_nonneg {V : Type*} [Fintype V] (A B : WeightedGraph V) (hA : A.graph.Connected) :
    0 ≤ rtdl A B hA := by
  have hC := auxGraph_connected_left (B := B) hA
  rw [rtdl_eq_rtdLiteSum hA (exists_isSortedMST (auxGraph A B) hC).choose_spec
    (exists_isSortedMST A hA).choose_spec]
  exact rtdLiteSum_nonneg _ _

/-- Self-indiscernibility: `rtdl A A hA = 0` because `auxGraph A A = A`. -/
theorem rtdl_self {V : Type*} [Fintype V] (A : WeightedGraph V) (hA : A.graph.Connected) :
    rtdl A A hA = 0 := by
  have hAA : auxGraph A A = A := by
    ext u v
    · simp
    · by_cases h : A.graph.Adj u v
      · rw [auxGraph_weight_of_both h h, min_self]
      · have hn : ¬ (auxGraph A A).graph.Adj u v := by simp [h]
        rw [(auxGraph A A).weight_eq_zero_of_not_adj hn, A.weight_eq_zero_of_not_adj h]
  obtain ⟨T_A, hT_A⟩ := exists_isSortedMST A hA
  have hT_C : IsSortedMST (auxGraph A A) T_A := hAA.symm ▸ hT_A
  rw [rtdl_eq_rtdLiteSum hA hT_C hT_A, rtdLiteSum_eq_rtdLiteSumOnly, rtdLiteSumOnly_def, hAA,
    sub_self]

/-- Helper: `rtdl` depends only on the two weighted graphs `A` and `B` (proof-irrelevant in
`hA`). -/
private theorem rtdl_congr {V : Type*} [Fintype V] {A₁ A₂ B₁ B₂ : WeightedGraph V}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hc₁ : A₁.graph.Connected) (hc₂ : A₂.graph.Connected) :
    rtdl A₁ B₁ hc₁ = rtdl A₂ B₂ hc₂ := by
  subst hA; subst hB; rfl

/-- Helper: `normalizeByQuantile` depends only on the weighted graph `G`. -/
private theorem normalizeByQuantile_congr {V : Type*} [Fintype V] {G₁ G₂ : WeightedGraph V}
    (hG : G₁ = G₂) (hne₁ : G₁.graph ≠ ⊥) (hne₂ : G₂.graph ≠ ⊥) :
    normalizeByQuantile G₁ hne₁ = normalizeByQuantile G₂ hne₂ := by
  subst hG; rfl

/-- Helper: any connected simple graph on a finite vertex type with at least `2` vertices has at
least one edge (`G ≠ ⊥`). -/
theorem Connected.ne_bot_of_two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) : G ≠ ⊥ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  intro hbot
  have hreach : (⊥ : SimpleGraph V).Reachable u v := hbot ▸ hG.preconnected u v
  rw [reachable_bot] at hreach
  exact huv hreach

/-- Quantile-normalized RTD-Lite discrepancy of two connected weighted graphs `A, B` on a finite
vertex type `V` with `2 ≤ Fintype.card V`: divides both `A` and `B` by their empirical
`0.9`-quantiles (`normalizeByQuantile`) before computing `rtdl`. -/
noncomputable def rtdlNormalized {V : Type*} [Fintype V] (A B : WeightedGraph V)
    (hA : A.graph.Connected) (hB : B.graph.Connected) (hcard : 2 ≤ Fintype.card V) : ℝ :=
  rtdl (normalizeByQuantile A (Connected.ne_bot_of_two_le_card hA hcard))
    (normalizeByQuantile B (Connected.ne_bot_of_two_le_card hB hcard))
    (by rw [normalizeByQuantile_graph]; exact hA)

/-- Nonnegativity of `rtdlNormalized`. -/
theorem rtdlNormalized_nonneg {V : Type*} [Fintype V] (A B : WeightedGraph V)
    (hA : A.graph.Connected) (hB : B.graph.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 ≤ rtdlNormalized A B hA hB hcard :=
  rtdl_nonneg _ _ _

/-- Self-indiscernibility of `rtdlNormalized`. -/
@[simp]
theorem rtdlNormalized_self {V : Type*} [Fintype V] (A : WeightedGraph V)
    (hA : A.graph.Connected) (hcard : 2 ≤ Fintype.card V) :
    rtdlNormalized A A hA hA hcard = 0 :=
  rtdl_self _ _

/-- Independent positive scale invariance of `rtdlNormalized`: rescaling `A` by `c₁ > 0` and `B`
by `c₂ > 0` leaves `rtdlNormalized` unchanged. -/
theorem rtdlNormalized_scaleGraph {V : Type*} [Fintype V] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (A B : WeightedGraph V) (hA : A.graph.Connected) (hB : B.graph.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    rtdlNormalized (scaleGraph hc₁ A) (scaleGraph hc₂ B)
        (by rw [scaleGraph_graph]; exact hA) (by rw [scaleGraph_graph]; exact hB) hcard =
      rtdlNormalized A B hA hB hcard :=
  rtdl_congr
    (normalizeByQuantile_scaleGraph hc₁ A (Connected.ne_bot_of_two_le_card hA hcard))
    (normalizeByQuantile_scaleGraph hc₂ B (Connected.ne_bot_of_two_le_card hB hcard))
    _ _

/-- In particular, `rtdlNormalized` between `A` and any positively rescaled copy `scaleGraph hc A`
vanishes identically (`= 0`). -/
theorem rtdlNormalized_scaleGraph_self {V : Type*} [Fintype V] {c : ℝ} (hc : 0 < c)
    (A : WeightedGraph V) (hA : A.graph.Connected) (hcard : 2 ≤ Fintype.card V) :
    rtdlNormalized A (scaleGraph hc A) hA (by rw [scaleGraph_graph]; exact hA) hcard = 0 := by
  have heq := rtdl_congr (rfl : normalizeByQuantile A
        (Connected.ne_bot_of_two_le_card hA hcard) = _)
    (normalizeByQuantile_scaleGraph hc A (Connected.ne_bot_of_two_le_card hA hcard))
    (by rw [normalizeByQuantile_graph]; exact hA)
    (by rw [normalizeByQuantile_graph]; exact hA)
  exact heq.trans (rtdl_self _ _)

/-- Symmetrized RTD-Lite discrepancy $\frac{1}{2}(\mathrm{RTDL}(A, B) + \mathrm{RTDL}(B, A))$ for
pre-aligned connected weighted graphs `A, B`. -/
noncomputable def symmRtdLite {V : Type*} [Fintype V] (A B : WeightedGraph V)
    (hA : A.graph.Connected) (hB : B.graph.Connected) : ℝ :=
  (rtdl A B hA + rtdl B A hB) / 2

/-- Symmetry of `symmRtdLite`. -/
theorem symmRtdLite_comm {V : Type*} [Fintype V] (A B : WeightedGraph V)
    (hA : A.graph.Connected) (hB : B.graph.Connected) :
    symmRtdLite A B hA hB = symmRtdLite B A hB hA := by
  unfold symmRtdLite; ring

/-- Positively scaling an injective point cloud `x : V → E` in a real normed space by `c > 0`
scales all edge weights of `ofPointCloud` by `c`. -/
theorem ofPointCloud_smul {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) {x : V → E} (hx : Function.Injective x) :
    ofPointCloud (fun i ↦ c • x i)
        (fun _ _ h ↦ hx (smul_right_injective E hc.ne' h)) =
      scaleGraph hc (ofPointCloud x hx) := by
  ext u v
  · rfl
  · change dist (c • x u) (c • x v) = c * dist (x u) (x v)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]

/-- Quantile-normalized RTD-Lite autoencoder training loss:
$$\frac{1}{n}\sum_{i=1}^n \|X_i - X_{\mathrm{rec}, i}\|_2^2 +
  \frac{\lambda}{2n}\bigl(\mathrm{RTDL}_{\mathrm{norm}}(A_X, A_Z) +
    \mathrm{RTDL}_{\mathrm{norm}}(A_Z, A_X)\bigr)$$
for input point cloud `X`, reconstruction `X_rec` in `EuclideanSpace ℝ (Fin d_in)`, and latent
representation `Z` in `EuclideanSpace ℝ (Fin d_lat)` on `n ≥ 2` samples (`Fin n`), where both
pairwise-distance graphs are normalized by their empirical `0.9`-quantiles (`rtdlNormalized`). -/
noncomputable def rtdLiteAutoencoderLoss {n d_in d_lat : ℕ} (hn : 2 ≤ n)
    (X X_rec : Fin n → EuclideanSpace ℝ (Fin d_in)) (hX : Function.Injective X)
    (Z : Fin n → EuclideanSpace ℝ (Fin d_lat)) (hZ : Function.Injective Z)
    (lam : ℝ) : ℝ :=
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  let A_X := ofPointCloud X hX
  let A_Z := ofPointCloud Z hZ
  have hconnX : A_X.graph.Connected := by rw [ofPointCloud_graph]; exact connected_top
  have hconnZ : A_Z.graph.Connected := by rw [ofPointCloud_graph]; exact connected_top
  (1 / (n : ℝ)) * (∑ i : Fin n, ‖X i - X_rec i‖ ^ 2) +
    (lam / (2 * (n : ℝ))) *
      (rtdlNormalized A_X A_Z hconnX hconnZ hcard +
        rtdlNormalized A_Z A_X hconnZ hconnX hcard)

/-- When `0 ≤ lam`, `rtdLiteAutoencoderLoss` is nonnegative. -/
theorem rtdLiteAutoencoderLoss_nonneg {n d_in d_lat : ℕ} (hn : 2 ≤ n)
    (X X_rec : Fin n → EuclideanSpace ℝ (Fin d_in)) (hX : Function.Injective X)
    (Z : Fin n → EuclideanSpace ℝ (Fin d_lat)) (hZ : Function.Injective Z)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ rtdLiteAutoencoderLoss hn X X_rec hX Z hZ lam := by
  unfold rtdLiteAutoencoderLoss
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · refine mul_nonneg (div_nonneg hlam (by positivity)) ?_
    exact add_nonneg (rtdlNormalized_nonneg _ _ _ _ _) (rtdlNormalized_nonneg _ _ _ _ _)

/-- Latent positive-scaling invariance of `rtdLiteAutoencoderLoss`: uniformly rescaling the latent
point cloud `Z` by any `c > 0` leaves `rtdLiteAutoencoderLoss` unchanged. -/
theorem rtdLiteAutoencoderLoss_scale_latent {n d_in d_lat : ℕ} (hn : 2 ≤ n)
    (X X_rec : Fin n → EuclideanSpace ℝ (Fin d_in)) (hX : Function.Injective X)
    (Z : Fin n → EuclideanSpace ℝ (Fin d_lat)) (hZ : Function.Injective Z)
    {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    rtdLiteAutoencoderLoss hn X X_rec hX (fun i ↦ c • Z i)
        (fun _ _ h ↦ hZ (smul_right_injective _ hc.ne' h)) lam =
      rtdLiteAutoencoderLoss hn X X_rec hX Z hZ lam := by
  have hnorm : ∀ (hne₁ : (ofPointCloud (fun i ↦ c • Z i)
      (fun _ _ h ↦ hZ (smul_right_injective _ hc.ne' h))).graph ≠ ⊥)
      (hne₂ : (ofPointCloud Z hZ).graph ≠ ⊥),
      normalizeByQuantile (ofPointCloud (fun i ↦ c • Z i)
        (fun _ _ h ↦ hZ (smul_right_injective _ hc.ne' h))) hne₁ =
        normalizeByQuantile (ofPointCloud Z hZ) hne₂ := fun hne₁ hne₂ ↦
    (normalizeByQuantile_congr (ofPointCloud_smul hc hZ) hne₁
      (by rw [scaleGraph_graph]; exact hne₂)).trans
      (normalizeByQuantile_scaleGraph hc (ofPointCloud Z hZ) hne₂)
  unfold rtdLiteAutoencoderLoss rtdlNormalized
  dsimp only
  congr 2
  exact congrArg₂ (· + ·) (rtdl_congr rfl (hnorm _ _) _ _) (rtdl_congr (hnorm _ _) rfl _ _)

end PointCloudLoss

/-! ### Concrete Intended-Domain Witness and Endpoint Counterexamples on `Fin 3` -/

section ConcreteWitness

/-- Point cloud `P_A` in `ℝ` (`Fin 3 → ℝ`) at coordinates `0, 2, 4`: pairwise distances are
`d(0, 1) = 2`, `d(1, 2) = 2`, `d(0, 2) = 4`. -/
def cloudA : Fin 3 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 4

/-- Point cloud `P_B` in `ℝ` (`Fin 3 → ℝ`) at coordinates `0, 4, 1`: pairwise distances are
`d(0, 2) = 1`, `d(1, 2) = 3`, `d(0, 1) = 4`. Both distance multisets `{1, 3, 4}` and `{2, 2, 4}`
have empirical `0.9`-quantile equal to `4`. -/
def cloudB : Fin 3 → ℝ
  | 0 => 0
  | 1 => 4
  | 2 => 1

/-- `cloudA` is injective on `Fin 3`. -/
theorem cloudA_injective : Function.Injective cloudA := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cloudA]

/-- `cloudB` is injective on `Fin 3`. -/
theorem cloudB_injective : Function.Injective cloudB := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cloudB]

/-- Complete connected weighted graph `graphA` on `Fin 3` with weights `a_{01} = 2`, `a_{12} = 2`,
`a_{02} = 4`. -/
def graphA : WeightedGraph (Fin 3) := ofPointCloud cloudA cloudA_injective

/-- Complete connected weighted graph `graphB` on `Fin 3` with weights `b_{02} = 1`, `b_{12} = 3`,
`b_{01} = 4`. -/
def graphB : WeightedGraph (Fin 3) := ofPointCloud cloudB cloudB_injective

/-- `graphA` is connected. -/
theorem graphA_connected : graphA.graph.Connected := connected_top

/-- `graphB` is connected. -/
theorem graphB_connected : graphB.graph.Connected := connected_top

private lemma graphA_weight_01 : edgeWeight graphA s(0, 1) = 2 := by
  simp [graphA, cloudA, Real.dist_eq]

private lemma graphA_weight_12 : edgeWeight graphA s(1, 2) = 2 := by
  simp [graphA, cloudA, Real.dist_eq]; norm_num

private lemma graphA_weight_02 : edgeWeight graphA s(0, 2) = 4 := by
  simp [graphA, cloudA, Real.dist_eq]

private lemma aux_weight_02 : edgeWeight (auxGraph graphA graphB) s(0, 2) = 1 := by
  have hA : graphA.graph.Adj 0 2 := by simp [graphA]
  have hB : graphB.graph.Adj 0 2 := by simp [graphB]
  change (auxGraph graphA graphB).weight 0 2 = 1
  rw [auxGraph_weight_of_both hA hB]
  simp [graphA, graphB, cloudA, cloudB, Real.dist_eq]

private lemma aux_weight_01 : edgeWeight (auxGraph graphA graphB) s(0, 1) = 2 := by
  have hA : graphA.graph.Adj 0 1 := by simp [graphA]
  have hB : graphB.graph.Adj 0 1 := by simp [graphB]
  change (auxGraph graphA graphB).weight 0 1 = 2
  rw [auxGraph_weight_of_both hA hB]
  simp [graphA, graphB, cloudA, cloudB, Real.dist_eq]
  norm_num

private lemma aux_weight_12 : edgeWeight (auxGraph graphA graphB) s(1, 2) = 2 := by
  have hA : graphA.graph.Adj 1 2 := by simp [graphA]
  have hB : graphB.graph.Adj 1 2 := by simp [graphB]
  change (auxGraph graphA graphB).weight 1 2 = 2
  rw [auxGraph_weight_of_both hA hB]
  simp [graphA, graphB, cloudA, cloudB, Real.dist_eq]
  norm_num

/-- Both `graphA` and `graphB` have identical empirical `0.9`-quantile equal to `4`, so they satisfy
the paper's standing `0.9`-quantile alignment assumption verbatim (`edgeQuantile graphA =
edgeQuantile graphB = 4`). -/
theorem edgeQuantile_graphA_eq_graphB :
    edgeQuantile graphA = 4 ∧ edgeQuantile graphB = 4 := by
  have hedges : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
  have hsum_apply : ∀ (G : WeightedGraph (Fin 3)) (s : Finset (Sym2 (Fin 3))) (S : Set ℝ),
      MeasurableSet S →
      (∑ e ∈ s, MeasureTheory.Measure.dirac (edgeWeight G e)) S =
        ∑ e ∈ s, MeasureTheory.Measure.dirac (edgeWeight G e) S := by
    intro G s S hS
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have hprob : ∀ (G : WeightedGraph (Fin 3)), G.graph = ⊤ →
      MeasureTheory.IsProbabilityMeasure (edgeWeightMeasure G) := by
    intro G htop
    let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
    refine ⟨?_⟩
    have hc : G.graph.edgeFinset.card = 3 := by
      have heq : G.graph.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
        ext e; simp [htop]
      rw [heq, hedges]; decide
    rw [edgeWeightMeasure_def, smul_apply, hsum_apply _ _ _ MeasurableSet.univ]
    simp only [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
      nsmul_eq_mul, mul_one, smul_eq_mul, hc]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hquant4 : ∀ (G : WeightedGraph (Fin 3)), G.graph = ⊤ →
      edgeWeight G s(0, 1) ≤ 4 → edgeWeight G s(0, 2) ≤ 4 → edgeWeight G s(1, 2) ≤ 4 →
      (edgeWeight G s(0, 2) = 4 ∧ edgeWeight G s(0, 1) < 4 ∧ edgeWeight G s(1, 2) < 4 ∨
       edgeWeight G s(0, 1) = 4 ∧ edgeWeight G s(0, 2) < 4 ∧ edgeWeight G s(1, 2) < 4) →
      edgeQuantile G = 4 := by
    intro G htop h01 h02 h12 hmax
    let _ : Fintype G.graph.edgeSet := Fintype.ofFinite _
    have _ := hprob G htop
    have hef : G.graph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
      rw [← hedges]; ext e; simp [htop]
    apply le_antisymm
    · rw [edgeQuantile_def, MeasureTheory.Measure.quantile_le_iff _ (by norm_num) (by norm_num),
        ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def, edgeWeightMeasure_def,
        smul_apply, hsum_apply _ _ _ measurableSet_Iic, hef]
      have hsub1 : s(0, 1) ∉ ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have hsub2 : s(0, 2) ∉ ({s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      rw [Finset.card_insert_of_notMem hsub1, Finset.card_insert_of_notMem hsub2,
        Finset.card_singleton, Finset.sum_insert hsub1, Finset.sum_insert hsub2,
        Finset.sum_singleton, MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
        MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
        MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (Set.mem_Iic.mpr h01),
        Set.indicator_of_mem (Set.mem_Iic.mpr h02),
        Set.indicator_of_mem (Set.mem_Iic.mpr h12)]
      simp only [Pi.one_apply, smul_eq_mul]
      norm_num
    · refine le_of_forall_lt fun x hx ↦ ?_
      rw [edgeQuantile_def, MeasureTheory.Measure.lt_quantile_iff _ (by norm_num) (by norm_num),
        ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def, edgeWeightMeasure_def,
        smul_apply, hsum_apply _ _ _ measurableSet_Iic, hef]
      have hsub1 : s(0, 1) ∉ ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have hsub2 : s(0, 2) ∉ ({s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      rw [Finset.card_insert_of_notMem hsub1, Finset.card_insert_of_notMem hsub2,
        Finset.card_singleton, Finset.sum_insert hsub1, Finset.sum_insert hsub2,
        Finset.sum_singleton, MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
        MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic,
        MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic]
      have hind_le : ∀ y : ℝ, (Set.Iic x).indicator (1 : ℝ → ENNReal) y ≤ 1 := by
        intro y; by_cases hy : y ∈ Set.Iic x <;> simp [hy]
      have hne_top : (3 : ENNReal)⁻¹ * 2 ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (by norm_num)
      have hval : ((3 : ENNReal)⁻¹ * 2).toReal = 2 / 3 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv]; norm_num
      rcases hmax with ⟨heq4, _, _⟩ | ⟨heq4, _, _⟩
      · have hnot : edgeWeight G s(0, 2) ∉ Set.Iic x := by simp [heq4]; linarith
        rw [Set.indicator_of_notMem hnot]
        have hsum_le : ((Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(0, 1)) +
            (0 + (Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(1, 2)))) ≤ 2 := by
          rw [zero_add]
          exact (add_le_add (hind_le _) (hind_le _)).trans (by norm_num)
        have hcard3 : ((1 + 1 + 1 : ℕ) : ENNReal) = 3 := by norm_num
        rw [hcard3]
        simp only [smul_eq_mul]
        have hmul_le : ((3 : ENNReal)⁻¹ *
            ((Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(0, 1)) +
              (0 + (Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(1, 2))))).toReal ≤
            ((3 : ENNReal)⁻¹ * 2).toReal :=
          ENNReal.toReal_mono hne_top (mul_le_mul_right hsum_le _)
        linarith
      · have hnot : edgeWeight G s(0, 1) ∉ Set.Iic x := by simp [heq4]; linarith
        rw [Set.indicator_of_notMem hnot]
        have hsum_le : (0 + ((Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(0, 2)) +
            (Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(1, 2)))) ≤ 2 := by
          rw [zero_add]
          exact (add_le_add (hind_le _) (hind_le _)).trans (by norm_num)
        have hcard3 : ((1 + 1 + 1 : ℕ) : ENNReal) = 3 := by norm_num
        rw [hcard3]
        simp only [smul_eq_mul]
        have hmul_le : ((3 : ENNReal)⁻¹ *
            (0 + ((Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(0, 2)) +
              (Set.Iic x).indicator (1 : ℝ → ENNReal) (edgeWeight G s(1, 2))))).toReal ≤
            ((3 : ENNReal)⁻¹ * 2).toReal :=
          ENNReal.toReal_mono hne_top (mul_le_mul_right hsum_le _)
        linarith
  have hB02 : edgeWeight graphB s(0, 2) = 1 := by
    simp [graphB, cloudB, Real.dist_eq]
  have hB12 : edgeWeight graphB s(1, 2) = 3 := by
    simp [graphB, cloudB, Real.dist_eq]; norm_num
  have hB01 : edgeWeight graphB s(0, 1) = 4 := by
    simp [graphB, cloudB, Real.dist_eq]
  refine ⟨hquant4 graphA rfl (by linarith [graphA_weight_01]) (by linarith [graphA_weight_02])
      (by linarith [graphA_weight_12]) (Or.inl ⟨graphA_weight_02, by linarith [graphA_weight_01],
        by linarith [graphA_weight_12]⟩),
    hquant4 graphB rfl (by linarith [hB01]) (by linarith [hB02]) (by linarith [hB12])
      (Or.inr ⟨hB01, by linarith [hB02], by linarith [hB12]⟩)⟩

/-- Sorted MST `T_A = [s(0, 1), s(1, 2)]` of `graphA` (weights `2, 2`). -/
def sortedMSTA : Fin (Fintype.card (Fin 3) - 1) → Sym2 (Fin 3)
  | ⟨0, _⟩ => s(0, 1)
  | ⟨1, _⟩ => s(1, 2)

/-- Sorted MST `T_C = [s(0, 2), s(0, 1)]` of `auxGraph graphA graphB` (weights `1, 2`). -/
def sortedMSTC : Fin (Fintype.card (Fin 3) - 1) → Sym2 (Fin 3)
  | ⟨0, _⟩ => s(0, 2)
  | ⟨1, _⟩ => s(0, 1)

/-- `sortedMSTA` is a sorted minimum spanning tree of `graphA`. -/
theorem isSortedMST_sortedMSTA : IsSortedMST graphA sortedMSTA := by
  have himg : mstEdgeFinset sortedMSTA = optSpanningTreeFinThree := by
    ext e
    simp only [mem_mstEdgeFinset, mem_optSpanningTreeFinThree_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hi' : i < 2 := hi
      interval_cases i <;> simp [sortedMSTA]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ h
    have hi' : i < 2 := hi; have hj' : j < 2 := hj
    interval_cases i <;> interval_cases j <;> simp_all [sortedMSTA]
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i ≤ j := Fin.mk_le_mk.mp hij
    have hi' : i < 2 := hi; have hj' : j < 2 := hj
    interval_cases i
    · interval_cases j
      · dsimp only [sortedMSTA]; rw [graphA_weight_01]
      · dsimp only [sortedMSTA]; rw [graphA_weight_01, graphA_weight_12]
    · interval_cases j
      · dsimp only [sortedMSTA]; rw [graphA_weight_12]
  · rw [himg]
    have hST : graphA.graph.IsSpanningTree (optSpanningTreeFinThree : Set (Sym2 (Fin 3))) :=
      isSpanningTree_optSpanningTreeFinThree
    refine ⟨hST, (spanning_tree_min_cost_iff_cycle_optimality (edgeWeight graphA)
      hST.1 hST.2).mpr ?_⟩
    intro u v huv p _ f hf
    have hedge := edgeSet_fromEdgeSet_of_subset hST.1
    have hf_mem : f ∈ optSpanningTreeFinThree :=
      Finset.mem_coe.mp (hedge ▸ p.edges_subset_edgeSet hf)
    have hfle : edgeWeight graphA f ≤ 2 := by
      rcases mem_optSpanningTreeFinThree_iff.mp hf_mem with rfl | rfl
      · linarith [graphA_weight_01]
      · linarith [graphA_weight_12]
    have huv_ge : 4 ≤ edgeWeight graphA s(u, v) := by
      obtain ⟨h1, h2⟩ := huv
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp h1
      fin_cases u <;> fin_cases v <;> dsimp only at hadj h2 ⊢
      · exact absurd rfl hadj
      · exact absurd (by simp : s((0 : Fin 3), 1) ∈ optSpanningTreeFinThree) h2
      · change 4 ≤ edgeWeight graphA s(0, 2); linarith [graphA_weight_02]
      · exact absurd (by simp [Sym2.eq_swap] : s((1 : Fin 3), 0) ∈ optSpanningTreeFinThree) h2
      · exact absurd rfl hadj
      · exact absurd (by simp : s((1 : Fin 3), 2) ∈ optSpanningTreeFinThree) h2
      · change 4 ≤ edgeWeight graphA s(2, 0)
        have hsym : s((2 : Fin 3), 0) = s(0, 2) := Sym2.eq_swap
        rw [hsym]; linarith [graphA_weight_02]
      · exact absurd (by simp [Sym2.eq_swap] : s((2 : Fin 3), 1) ∈ optSpanningTreeFinThree) h2
      · exact absurd rfl hadj
    linarith

/-- `sortedMSTC` is a sorted minimum spanning tree of `auxGraph graphA graphB`. -/
theorem isSortedMST_sortedMSTC : IsSortedMST (auxGraph graphA graphB) sortedMSTC := by
  have htop : (auxGraph graphA graphB).graph = ⊤ := by simp [graphA, graphB]
  have himg : mstEdgeFinset sortedMSTC = suboptSpanningTreeFinThree := by
    ext e
    simp only [mem_mstEdgeFinset, mem_suboptSpanningTreeFinThree_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      have hi' : i < 2 := hi
      interval_cases i <;> simp [sortedMSTC, Or.comm]
    · rintro (rfl | rfl)
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ h
    have hi' : i < 2 := hi; have hj' : j < 2 := hj
    interval_cases i <;> interval_cases j <;> simp_all [sortedMSTC]
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i ≤ j := Fin.mk_le_mk.mp hij
    have hi' : i < 2 := hi; have hj' : j < 2 := hj
    interval_cases i
    · interval_cases j
      · dsimp only [sortedMSTC]; rw [aux_weight_02]
      · dsimp only [sortedMSTC]; rw [aux_weight_02, aux_weight_01]; norm_num
    · interval_cases j
      · dsimp only [sortedMSTC]; rw [aux_weight_01]
  · rw [himg]
    have hST : (auxGraph graphA graphB).graph.IsSpanningTree
        (suboptSpanningTreeFinThree : Set (Sym2 (Fin 3))) := by
      rw [htop]; exact isSpanningTree_suboptSpanningTreeFinThree
    refine ⟨hST, (spanning_tree_min_cost_iff_cycle_optimality
      (edgeWeight (auxGraph graphA graphB)) hST.1 hST.2).mpr ?_⟩
    intro u v huv p _ f hf
    have hedge := edgeSet_fromEdgeSet_of_subset hST.1
    have hf_mem : f ∈ suboptSpanningTreeFinThree :=
      Finset.mem_coe.mp (hedge ▸ p.edges_subset_edgeSet hf)
    have hfle : edgeWeight (auxGraph graphA graphB) f ≤ 2 := by
      rcases mem_suboptSpanningTreeFinThree_iff.mp hf_mem with rfl | rfl
      · linarith [aux_weight_01]
      · linarith [aux_weight_02]
    have huv_ge : 2 ≤ edgeWeight (auxGraph graphA graphB) s(u, v) := by
      obtain ⟨h1, h2⟩ := huv
      rw [htop] at h1
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp h1
      fin_cases u <;> fin_cases v <;> dsimp only at hadj h2 ⊢
      · exact absurd rfl hadj
      · exact absurd (by simp : s((0 : Fin 3), 1) ∈ suboptSpanningTreeFinThree) h2
      · exact absurd (by simp : s((0 : Fin 3), 2) ∈ suboptSpanningTreeFinThree) h2
      · exact absurd (by simp [Sym2.eq_swap] : s((1 : Fin 3), 0) ∈ suboptSpanningTreeFinThree) h2
      · exact absurd rfl hadj
      · change 2 ≤ edgeWeight (auxGraph graphA graphB) s(1, 2); linarith [aux_weight_12]
      · exact absurd (by simp [Sym2.eq_swap] : s((2 : Fin 3), 0) ∈ suboptSpanningTreeFinThree) h2
      · change 2 ≤ edgeWeight (auxGraph graphA graphB) s(2, 1)
        have hsym : s((2 : Fin 3), 1) = s(1, 2) := Sym2.eq_swap
        rw [hsym]; linarith [aux_weight_12]
      · exact absurd rfl hadj
    linarith

/-- Explicit evaluation of `closingIdx` on `(graphA, graphB)`:
- `T_C 0 = s(0, 2)` (weight `1`) closes when `T_A 1 = s(1, 2)` is added after `T_A 0 = s(0, 1)`,
  so `closingIdx 0 = 1` (producing the nontrivial bar `[1, 2)` of length `1`).
- `T_C 1 = s(0, 1)` (weight `2`) closes immediately when `T_A 0 = s(0, 1)` is added,
  so `closingIdx 1 = 0` (producing the zero-length bar `[2, 2)` of length `0`). -/
theorem closingIdx_graphA_graphB :
    closingIdx isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    closingIdx isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
  have h1 : closingIdx isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨1, by decide⟩ =
      ⟨0, by decide⟩ := by
    rw [closingIdx_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [tempGraph_zero]
      exact not_endsReachable_subForestGraph isSortedMST_sortedMSTC ⟨1, by decide⟩
    · change EndsReachable (tempGraph sortedMSTC sortedMSTA ⟨1, by decide⟩ 1) s(0, 1)
      rw [endsReachable_mk]
      refine Adj.reachable ?_
      rw [tempGraph_adj]
      refine ⟨Or.inr ⟨⟨0, by decide⟩, by decide, rfl⟩, by decide⟩
  refine ⟨?_, h1⟩
  have hbij := closingIdx_injective isSortedMST_sortedMSTC isSortedMST_sortedMSTA
  generalize hc0 :
      closingIdx isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨0, by decide⟩ = idx0
  obtain ⟨m, hm⟩ := idx0
  have hm_lt : m < 2 := hm
  interval_cases m
  · exfalso
    have heq : closingIdx isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨0, by decide⟩ =
        closingIdx isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨1, by decide⟩ :=
      hc0.trans h1.symm
    exact absurd (hbij heq) (by decide)
  · rfl

/-- Explicit barcode pairs of `(graphA, graphB)`: `(1, 2)` and `(2, 2)`, with `RTDL = 1`. -/
theorem rtdLiteBarcode_graphA_graphB :
    rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨0, by decide⟩ = (1, 2) ∧
    rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨1, by decide⟩ = (2, 2) ∧
    rtdLiteSum isSortedMST_sortedMSTC isSortedMST_sortedMSTA = 1 := by
  obtain ⟨hc0, hc1⟩ := closingIdx_graphA_graphB
  have hb0 : rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨0, by decide⟩ =
      (1, 2) := by
    rw [rtdLiteBarcode_apply, closingEdge_apply, hc0]
    dsimp only [sortedMSTC, sortedMSTA]
    rw [aux_weight_02, graphA_weight_12]
  have hb1 : rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA ⟨1, by decide⟩ =
      (2, 2) := by
    rw [rtdLiteBarcode_apply, closingEdge_apply, hc1]
    dsimp only [sortedMSTC, sortedMSTA]
    rw [aux_weight_01, graphA_weight_01]
  refine ⟨hb0, hb1, ?_⟩
  rw [rtdLiteSum_def]
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3) - 1))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  rw [closingEdge_apply, hc0, closingEdge_apply, hc1]
  dsimp only [sortedMSTC, sortedMSTA]
  rw [aux_weight_02, graphA_weight_12, aux_weight_01, graphA_weight_01]
  norm_num

/-- **Joint Intended-Domain Non-Vacuity Witness**: `graphA` and `graphB` are connected metric
point-cloud graphs on `Fin 3` with identical `0.9`-quantiles (`= 4`), nontrivial positive
`rtdLiteSum = 1`, non-identity closing bijection, short-exact homology sequence, and positive
kernel dimension `dim_ℝ ker(r_{0, 3/2}) = 1`. -/
theorem witness_main_theorems_fin_three :
    graphA.graph.Connected ∧ graphB.graph.Connected ∧
    edgeQuantile graphA = edgeQuantile graphB ∧
    rtdLiteSum isSortedMST_sortedMSTC isSortedMST_sortedMSTA = 1 ∧
    rtdLiteSumOnly graphA graphB (mstEdgeFinset sortedMSTA) (mstEdgeFinset sortedMSTC) = 1 ∧
    (sublevelShortComplex ℝ graphA graphB (3 / 2)).ShortExact ∧
    Module.finrank ℝ (LinearMap.ker (r0 ℝ graphA graphB (3 / 2))) = 1 := by
  obtain ⟨hqA, hqB⟩ := edgeQuantile_graphA_eq_graphB
  obtain ⟨hb0, hb1, hsum⟩ := rtdLiteBarcode_graphA_graphB
  refine ⟨graphA_connected, graphB_connected, hqA.trans hqB.symm, hsum, ?_,
    sublevelShortComplex_shortExact ℝ graphA graphB (3 / 2), ?_⟩
  · rw [← rtdLiteSum_eq_rtdLiteSumOnly isSortedMST_sortedMSTC isSortedMST_sortedMSTA, hsum]
  · rw [finrank_ker_r0_eq_card_halfOpen ℝ isSortedMST_sortedMSTC isSortedMST_sortedMSTA (3 / 2)]
    have hfilt : (Finset.univ.filter fun idx : Fin (Fintype.card (Fin 3) - 1) ↦
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1 ≤ 3 / 2 ∧
          3 / 2 < (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2) =
        {⟨0, by decide⟩} := by
      ext ⟨i, hi⟩
      have hi' : i < 2 := hi
      interval_cases i
      · have h0 : (⟨0, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨0, by decide⟩ := rfl
        rw [Finset.mem_filter, h0, hb0]; norm_num
      · have h1 : (⟨1, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨1, by decide⟩ := rfl
        rw [Finset.mem_filter, h1, hb1]
        have hne : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3) - 1)) ≠ ⟨0, by decide⟩ := by decide
        simp [hne]
    rw [hfilt, Finset.card_singleton]

/-- Endpoint counterexample for closed barcode intervals `[c_e, a_{t(e)}]` on `(graphA, graphB)` at
threshold `α = 2`: `graphA` and `graphB` are connected metric point-cloud graphs on `Fin 3` with
equal `0.9`-quantiles (`= 4`), `dim_ℝ ker(r_{0, 2}) = 0`, whereas `1` positive-length closed
interval (`[1, 2]`) and `2` raw closed intervals (`[1, 2]` and `[2, 2]`) contain `α = 2`. -/
theorem counterexample_appendix_lemma_closed_intervals :
    graphA.graph.Connected ∧ graphB.graph.Connected ∧
    edgeQuantile graphA = edgeQuantile graphB ∧
    Module.finrank ℝ (LinearMap.ker (r0 ℝ graphA graphB 2)) = 0 ∧
    (Finset.univ.filter fun idx ↦
      (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1 <
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2 ∧
      2 ∈ Set.Icc
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2).card = 1 ∧
    (Finset.univ.filter fun idx ↦
      2 ∈ Set.Icc
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2).card = 2 := by
  obtain ⟨hqA, hqB⟩ := edgeQuantile_graphA_eq_graphB
  obtain ⟨hb0, hb1, _⟩ := rtdLiteBarcode_graphA_graphB
  refine ⟨graphA_connected, graphB_connected, hqA.trans hqB.symm, ?_, ?_, ?_⟩
  · rw [finrank_ker_r0_eq_card_halfOpen ℝ isSortedMST_sortedMSTC isSortedMST_sortedMSTA 2]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, hi⟩ _
    have hi' : i < 2 := hi
    interval_cases i
    · have h0 : (⟨0, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨0, by decide⟩ := rfl
      rw [h0, hb0]; norm_num
    · have h1 : (⟨1, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨1, by decide⟩ := rfl
      rw [h1, hb1]; norm_num
  · have hfilt : (Finset.univ.filter fun idx : Fin (Fintype.card (Fin 3) - 1) ↦
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1 <
          (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2 ∧
        (2 : ℝ) ∈ Set.Icc
          (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1
          (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2) =
        {⟨0, by decide⟩} := by
      ext ⟨i, hi⟩
      have hi' : i < 2 := hi
      interval_cases i
      · have h0 : (⟨0, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨0, by decide⟩ := rfl
        rw [Finset.mem_filter, h0, hb0]; simp
      · have h1 : (⟨1, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨1, by decide⟩ := rfl
        rw [Finset.mem_filter, h1, hb1]
        have hne : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3) - 1)) ≠ ⟨0, by decide⟩ := by decide
        simp [hne]
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.univ.filter fun idx : Fin (Fintype.card (Fin 3) - 1) ↦
        (2 : ℝ) ∈ Set.Icc
          (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1
          (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2) =
        Finset.univ := by
      ext ⟨i, hi⟩
      have hi' : i < 2 := hi
      interval_cases i
      · have h0 : (⟨0, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨0, by decide⟩ := rfl
        rw [Finset.mem_filter, h0, hb0]; simp
      · have h1 : (⟨1, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨1, by decide⟩ := rfl
        rw [Finset.mem_filter, h1, hb1]; simp
    rw [hfilt]; decide

/-- Endpoint counterexample for open barcode intervals `(c_e, a_{t(e)})` on `(graphA, graphB)` at
threshold `α = 1`: `graphA` and `graphB` are connected metric point-cloud graphs on `Fin 3` with
equal `0.9`-quantiles (`= 4`), `dim_ℝ ker(r_{0, 1}) = 1`, whereas `0` open intervals
`(c_e, a_{t(e)})` contain `α = 1`. -/
theorem counterexample_appendix_lemma_open_intervals :
    graphA.graph.Connected ∧ graphB.graph.Connected ∧
    edgeQuantile graphA = edgeQuantile graphB ∧
    Module.finrank ℝ (LinearMap.ker (r0 ℝ graphA graphB 1)) = 1 ∧
    (Finset.univ.filter fun idx ↦
      1 ∈ Set.Ioo
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2).card = 0 := by
  obtain ⟨hqA, hqB⟩ := edgeQuantile_graphA_eq_graphB
  obtain ⟨hb0, hb1, _⟩ := rtdLiteBarcode_graphA_graphB
  refine ⟨graphA_connected, graphB_connected, hqA.trans hqB.symm, ?_, ?_⟩
  · rw [finrank_ker_r0_eq_card_halfOpen ℝ isSortedMST_sortedMSTC isSortedMST_sortedMSTA 1]
    have hfilt : (Finset.univ.filter fun idx : Fin (Fintype.card (Fin 3) - 1) ↦
        (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).1 ≤ 1 ∧
          1 < (rtdLiteBarcode isSortedMST_sortedMSTC isSortedMST_sortedMSTA idx).2) =
        {⟨0, by decide⟩} := by
      ext ⟨i, hi⟩
      have hi' : i < 2 := hi
      interval_cases i
      · have h0 : (⟨0, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨0, by decide⟩ := rfl
        rw [Finset.mem_filter, h0, hb0]; simp
      · have h1 : (⟨1, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨1, by decide⟩ := rfl
        rw [Finset.mem_filter, h1, hb1]
        have hne : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3) - 1)) ≠ ⟨0, by decide⟩ := by decide
        simp [hne]
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, hi⟩ _
    have hi' : i < 2 := hi
    interval_cases i
    · have h0 : (⟨0, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨0, by decide⟩ := rfl
      rw [h0, hb0]; simp
    · have h1 : (⟨1, hi⟩ : Fin (Fintype.card (Fin 3) - 1)) = ⟨1, by decide⟩ := rfl
      rw [h1, hb1]; simp

end ConcreteWitness

end Papers.arxiv_2503_11910
