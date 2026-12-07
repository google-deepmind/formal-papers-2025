module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Probability.Quantile

/-!
# Stochastic Block Models and Sequential Multiple Testing Definitions

Canonical definitions for the stochastic block model (SBM), assortative block-probability
matrices, block-induced adjacency matrices, population and empirical scaled adjacency matrices,
critical quantiles, and the sequential multiple testing (SMT) procedure.

## Main declarations

* `Papers.arxiv_2507_15471.IsBlockProbMatrix`: symmetric block-wise edge probability matrix
  with entries in `[0, 1]`.
* `Papers.arxiv_2507_15471.IsAssortative`: strict within-block edge dominance
  `G k k > G k k'` for `k ≠ k'`.
* `Papers.arxiv_2507_15471.sbmEdgeProb`, `Papers.arxiv_2507_15471.sbmMeasure`: canonical
  generative SBM probability measure on `SimpleGraph (Fin n)` via
  `SimpleGraph.inhomogeneousRandomMeasure`.
* `Papers.arxiv_2507_15471.sbmPmf`: generative Bernoulli probability mass function of an
  undirected hollow simple graph under `(g, G)`.
* `Papers.arxiv_2507_15471.sbmLogLikelihood`: SBM log-likelihood over unordered node pairs.
* `Papers.arxiv_2507_15471.IsBalancedPartition`: community size balancedness (`Assumption A1`).
* `Papers.arxiv_2507_15471.IsConsistentCommunityEstimator`: exact community recovery in
  probability.
* `Papers.arxiv_2507_15471.blockSubgraph`, `Papers.arxiv_2507_15471.blockAdjMatrix`,
  `Papers.arxiv_2507_15471.complBlockAdjMatrix`: induced block subgraph, adjacency matrix,
  and loopless complement adjacency matrix.
* `Papers.arxiv_2507_15471.scaledAdjMatrix`, `Papers.arxiv_2507_15471.estScaledAdjMatrix`,
  `Papers.arxiv_2507_15471.estComplScaledAdjMatrix`: population and plug-in scaled adjacency
  matrices.
* `Papers.arxiv_2507_15471.estBlockProbMatrix`: empirical block edge-density matrix.
* `Papers.arxiv_2507_15471.secondEigenvalue`: second largest real eigenvalue `λ₂(M)` of a
  real Hermitian matrix `M`.
* `Papers.arxiv_2507_15471.blockTestStat`, `Papers.arxiv_2507_15471.smtTestStat`,
  `Papers.arxiv_2507_15471.smtEstimateK`: block and global SMT statistics and sequential
  community-count estimator using `MeasureTheory.Measure.quantile`.
* `Papers.arxiv_2507_15471.corrThresholdGraph`: thresholded correlation network from
  single-cell expression matrices (Section 5).

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  `\label{prelim}`, Section 5 Eq. (15).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_15471

/-! ### Stochastic Block Model and Assortativity -/

/-- A symmetric `K × K` matrix whose entries lie in `[0, 1]`, representing block-wise edge
probabilities in a stochastic block model. -/
def IsBlockProbMatrix {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  G.IsSymm ∧ ∀ k k' : Fin K, G k k' ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding lemma for `IsBlockProbMatrix`. -/
theorem isBlockProbMatrix_iff {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) :
    IsBlockProbMatrix G ↔ G.IsSymm ∧ ∀ k k' : Fin K, G k k' ∈ Set.Icc (0 : ℝ) 1 := by
  unfold IsBlockProbMatrix; rfl

/-- A block probability matrix `G` is *assortative* if within-block edge probabilities are
strictly greater than between-block edge probabilities. -/
def IsAssortative {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  ∀ k k' : Fin K, k ≠ k' → G k k' < G k k

/-- Unfolding lemma for `IsAssortative`. -/
theorem isAssortative_iff {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) :
    IsAssortative G ↔ ∀ k k' : Fin K, k ≠ k' → G k k' < G k k := by
  unfold IsAssortative; rfl

/-- Edge-probability assignment `Sym2 (Fin n) → unitInterval` induced by block membership `g`
and block probability matrix `G`. -/
noncomputable def sbmEdgeProb {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (hG : IsBlockProbMatrix G) : Sym2 (Fin n) → unitInterval :=
  Sym2.lift
    ⟨fun i j ↦ ⟨G (g i) (g j),
      (((isBlockProbMatrix_iff G).mp hG).2 (g i) (g j)).1,
      (((isBlockProbMatrix_iff G).mp hG).2 (g i) (g j)).2⟩,
    fun i j ↦ Subtype.ext ((((isBlockProbMatrix_iff G).mp hG).1.apply (g i) (g j)).symm)⟩

/-- Definitional expansion of `sbmEdgeProb`. -/
theorem sbmEdgeProb_def {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (hG : IsBlockProbMatrix G) :
    sbmEdgeProb g G hG =
      Sym2.lift
        ⟨fun i j ↦ ⟨G (g i) (g j),
          (((isBlockProbMatrix_iff G).mp hG).2 (g i) (g j)).1,
          (((isBlockProbMatrix_iff G).mp hG).2 (g i) (g j)).2⟩,
        fun i j ↦ Subtype.ext ((((isBlockProbMatrix_iff G).mp hG).1.apply (g i) (g j)).symm)⟩ := by
  unfold sbmEdgeProb; rfl

/-- Evaluation of `sbmEdgeProb` on an unordered pair `s(i, j)`. -/
@[simp]
theorem sbmEdgeProb_mk {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (hG : IsBlockProbMatrix G) (i j : Fin n) :
    ((sbmEdgeProb g G hG s(i, j) : unitInterval) : ℝ) = G (g i) (g j) := by
  rw [sbmEdgeProb_def]
  rfl

/-- Canonical generative SBM probability measure on `SimpleGraph (Fin n)` defined via
`SimpleGraph.inhomogeneousRandomMeasure` (Section 2.1, Eq. 1). -/
noncomputable def sbmMeasure {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (hG : IsBlockProbMatrix G) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sbmEdgeProb g G hG)

/-- Definitional expansion of `sbmMeasure`. -/
theorem sbmMeasure_def {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (hG : IsBlockProbMatrix G) :
    sbmMeasure g G hG = SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sbmEdgeProb g G hG) := by
  unfold sbmMeasure; rfl

/-- Any `sbmMeasure g G hG` is a probability measure on `SimpleGraph (Fin n)`. -/
instance instIsProbabilityMeasureSbmMeasure {n K : ℕ} (g : Fin n → Fin K)
    (G : Matrix (Fin K) (Fin K) ℝ) (hG : IsBlockProbMatrix G) :
    IsProbabilityMeasure (sbmMeasure g G hG) := by
  rw [sbmMeasure_def]
  infer_instance

/-- Exact Bernoulli probability mass function `P_{g, G}(A)` of an undirected hollow simple graph
`A` on `Fin n` generated from a stochastic block model `(g, G)` with `K` communities. -/
noncomputable def sbmPmf {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] : ℝ :=
  ∏ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (if A.Adj ij.1 ij.2 then G (g ij.1) (g ij.2) else 1 - G (g ij.1) (g ij.2))

/-- Definitional expansion of `sbmPmf`. -/
theorem sbmPmf_def {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    sbmPmf g G A =
      ∏ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (if A.Adj ij.1 ij.2 then G (g ij.1) (g ij.2) else 1 - G (g ij.1) (g ij.2)) := by
  unfold sbmPmf; rfl

/-- Log-likelihood of a simple graph `A` under SBM parameters `(g, G)` (summing over ordered
pairs `i < j`). -/
noncomputable def sbmLogLikelihood {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] : ℝ :=
  ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (if A.Adj ij.1 ij.2 then Real.log (G (g ij.1) (g ij.2))
      else Real.log (1 - G (g ij.1) (g ij.2)))

/-- Definitional expansion of `sbmLogLikelihood`. -/
theorem sbmLogLikelihood_def {n K : ℕ} (g : Fin n → Fin K) (G : Matrix (Fin K) (Fin K) ℝ)
    (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    sbmLogLikelihood g G A =
      ∑ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (if A.Adj ij.1 ij.2 then Real.log (G (g ij.1) (g ij.2))
          else Real.log (1 - G (g ij.1) (g ij.2))) := by
  unfold sbmLogLikelihood; rfl

/-- Community size balancedness (`Assumption A1`): every block `k : Fin K` has size bounded
between `c₁ * (n / K)` and `c₂ * (n / K)` for positive constants `0 < c₁ ≤ c₂`. -/
def IsBalancedPartition {n K : ℕ} (c₁ c₂ : ℝ) (g : Fin n → Fin K) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ k : Fin K,
      c₁ * ((n : ℝ) / (K : ℝ)) ≤ (Finset.univ.filter (fun i : Fin n ↦ g i = k)).card ∧
        ((Finset.univ.filter (fun i : Fin n ↦ g i = k)).card : ℝ) ≤ c₂ * ((n : ℝ) / (K : ℝ))

/-- Unfolding lemma for `IsBalancedPartition`. -/
theorem isBalancedPartition_iff {n K : ℕ} (c₁ c₂ : ℝ) (g : Fin n → Fin K) :
    IsBalancedPartition c₁ c₂ g ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ k : Fin K,
          c₁ * ((n : ℝ) / (K : ℝ)) ≤ (Finset.univ.filter (fun i : Fin n ↦ g i = k)).card ∧
            ((Finset.univ.filter (fun i : Fin n ↦ g i = k)).card : ℝ) ≤
              c₂ * ((n : ℝ) / (K : ℝ)) := by
  unfold IsBalancedPartition; rfl

/-- Consistency of a sequence of community membership estimators `gHat n` along a sequence of
SBMs `(g n, G n)`: the probability of exact recovery converges to `1`. -/
def IsConsistentCommunityEstimator {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (K : ℕ → ℕ)
    (g : ∀ n, Fin (n + 1) → Fin (K n))
    (gHat : ∀ n, Ω n → Fin (n + 1) → Fin (K n)) : Prop :=
  Tendsto (fun n : ℕ ↦ (P n).real {ω | gHat n ω = g n}) atTop (nhds 1)

/-- Unfolding lemma for `IsConsistentCommunityEstimator`. -/
theorem isConsistentCommunityEstimator_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (K : ℕ → ℕ)
    (g : ∀ n, Fin (n + 1) → Fin (K n))
    (gHat : ∀ n, Ω n → Fin (n + 1) → Fin (K n)) :
    IsConsistentCommunityEstimator P K g gHat ↔
      Tendsto (fun n : ℕ ↦ (P n).real {ω | gHat n ω = g n}) atTop (nhds 1) := by
  unfold IsConsistentCommunityEstimator; rfl

/-! ### Block Subgraphs and Scaled Adjacency Matrices -/

/-- Induced simple subgraph of `A` on the vertex subset `{v : Fin n | g v = k}`. -/
def blockSubgraph {n K : ℕ} (A : SimpleGraph (Fin n)) (g : Fin n → Fin K) (k : Fin K) :
    SimpleGraph {v : Fin n // g v = k} :=
  A.comap Subtype.val

/-- Decidable adjacency for `blockSubgraph`. -/
instance instDecidableRelBlockSubgraphAdj {n K : ℕ} (A : SimpleGraph (Fin n))
    [DecidableRel A.Adj] (g : Fin n → Fin K) (k : Fin K) :
    DecidableRel (blockSubgraph A g k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (A.Adj u.1 v.1))

/-- Adjacency characterization for `blockSubgraph`. -/
@[simp]
theorem blockSubgraph_adj {n K : ℕ} (A : SimpleGraph (Fin n)) (g : Fin n → Fin K) (k : Fin K)
    (u v : {v : Fin n // g v = k}) :
    (blockSubgraph A g k).Adj u v ↔ A.Adj u.1 v.1 := by
  unfold blockSubgraph; rfl

/-- Real adjacency matrix `A_*^{(k)}` of the induced subgraph on community `k`. -/
def blockAdjMatrix {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (g : Fin n → Fin K) (k : Fin K) :
    Matrix {v : Fin n // g v = k} {v : Fin n // g v = k} ℝ :=
  (blockSubgraph A g k).adjMatrix ℝ

/-- Entry formula for `blockAdjMatrix`. -/
@[simp]
theorem blockAdjMatrix_apply {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (g : Fin n → Fin K) (k : Fin K) (u v : {v : Fin n // g v = k}) :
    blockAdjMatrix A g k u v = if A.Adj u.1 v.1 then 1 else 0 := by
  simp [blockAdjMatrix, SimpleGraph.adjMatrix_apply]

/-- Real adjacency matrix of the loopless complement `(blockSubgraph A g k)ᶜ` on community `k`. -/
def complBlockAdjMatrix {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (g : Fin n → Fin K) (k : Fin K) :
    Matrix {v : Fin n // g v = k} {v : Fin n // g v = k} ℝ :=
  (blockSubgraph A g k)ᶜ.adjMatrix ℝ

/-- Entry formula for `complBlockAdjMatrix`. -/
@[simp]
theorem complBlockAdjMatrix_apply {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (g : Fin n → Fin K) (k : Fin K) (u v : {v : Fin n // g v = k}) :
    complBlockAdjMatrix A g k u v = if u ≠ v ∧ ¬ A.Adj u.1 v.1 then 1 else 0 := by
  simp [complBlockAdjMatrix, SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]

/-- Population scaled adjacency matrix `M^{(i)}` of an `N`-vertex graph `H` with edge
probability `p`: entries are `(N * p * (1 - p))⁻¹/²` on edges and `0` on non-edges. -/
noncomputable def scaledAdjMatrix {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if H.Adj u v then 1 / Real.sqrt ((Fintype.card V : ℝ) * p * (1 - p)) else 0

/-- Definitional expansion of `scaledAdjMatrix`. -/
theorem scaledAdjMatrix_def {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) :
    scaledAdjMatrix H p = Matrix.of fun u v ↦
      if H.Adj u v then 1 / Real.sqrt ((Fintype.card V : ℝ) * p * (1 - p)) else 0 := by
  unfold scaledAdjMatrix; rfl

/-- Entry evaluation of `scaledAdjMatrix`. -/
@[simp]
theorem scaledAdjMatrix_apply {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) (u v : V) :
    scaledAdjMatrix H p u v =
      if H.Adj u v then 1 / Real.sqrt ((Fintype.card V : ℝ) * p * (1 - p)) else 0 := by
  unfold scaledAdjMatrix; rfl

/-- Any `scaledAdjMatrix` of an undirected simple graph over `ℝ` is Hermitian. -/
theorem isHermitian_scaledAdjMatrix {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) :
    (scaledAdjMatrix H p).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, scaledAdjMatrix_apply, H.adj_comm]

/-- Empirical block edge-density matrix `Ĝ(k, k')` computed from estimated assignments `gHat`
(Algorithm 1, Step 5). -/
noncomputable def estBlockProbMatrix {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k k' ↦
    let num : ℝ := (Finset.univ.filter (fun p : Fin n × Fin n ↦
      gHat p.1 = k ∧ gHat p.2 = k' ∧ A.Adj p.1 p.2)).card
    let den : ℝ := (Finset.univ.filter (fun p : Fin n × Fin n ↦
      gHat p.1 = k ∧ gHat p.2 = k')).card
    num / den

/-- Definitional expansion of `estBlockProbMatrix`. -/
theorem estBlockProbMatrix_def {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) :
    estBlockProbMatrix A gHat = Matrix.of fun k k' ↦
      ((Finset.univ.filter (fun p : Fin n × Fin n ↦
        gHat p.1 = k ∧ gHat p.2 = k' ∧ A.Adj p.1 p.2)).card : ℝ) /
      ((Finset.univ.filter (fun p : Fin n × Fin n ↦
        gHat p.1 = k ∧ gHat p.2 = k')).card : ℝ) := by
  unfold estBlockProbMatrix; rfl

/-- Entry evaluation of `estBlockProbMatrix`. -/
@[simp]
theorem estBlockProbMatrix_apply {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k k' : Fin K) :
    estBlockProbMatrix A gHat k k' =
      ((Finset.univ.filter (fun p : Fin n × Fin n ↦
        gHat p.1 = k ∧ gHat p.2 = k' ∧ A.Adj p.1 p.2)).card : ℝ) /
      ((Finset.univ.filter (fun p : Fin n × Fin n ↦
        gHat p.1 = k ∧ gHat p.2 = k')).card : ℝ) := by
  rw [estBlockProbMatrix_def, Matrix.of_apply]

/-- Estimated scaled adjacency matrix `M̂^{(k)}` on estimated block `k`. -/
noncomputable def estScaledAdjMatrix {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) :
    Matrix {v : Fin n // gHat v = k} {v : Fin n // gHat v = k} ℝ :=
  scaledAdjMatrix (blockSubgraph A gHat k) (estBlockProbMatrix A gHat k k)

/-- Definitional expansion of `estScaledAdjMatrix`. -/
theorem estScaledAdjMatrix_def {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) :
    estScaledAdjMatrix A gHat k =
      scaledAdjMatrix (blockSubgraph A gHat k) (estBlockProbMatrix A gHat k k) := by
  unfold estScaledAdjMatrix; rfl

/-- Entry evaluation of `estScaledAdjMatrix`. -/
@[simp]
theorem estScaledAdjMatrix_apply {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) (u v : {v : Fin n // gHat v = k}) :
    estScaledAdjMatrix A gHat k u v =
      if A.Adj u.1 v.1 then
        1 / Real.sqrt ((Fintype.card {v : Fin n // gHat v = k} : ℝ) *
          estBlockProbMatrix A gHat k k * (1 - estBlockProbMatrix A gHat k k))
      else 0 := by
  simp [estScaledAdjMatrix_def]

/-- Every `estScaledAdjMatrix` is Hermitian. -/
theorem isHermitian_estScaledAdjMatrix {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) :
    (estScaledAdjMatrix A gHat k).IsHermitian :=
  isHermitian_scaledAdjMatrix _ _

/-- Estimated scaled adjacency matrix `M̂_c^{(k)}` of the complement graph on estimated
block `k`. -/
noncomputable def estComplScaledAdjMatrix {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) :
    Matrix {v : Fin n // gHat v = k} {v : Fin n // gHat v = k} ℝ :=
  scaledAdjMatrix (blockSubgraph A gHat k)ᶜ (estBlockProbMatrix A gHat k k)

/-- Definitional expansion of `estComplScaledAdjMatrix`. -/
theorem estComplScaledAdjMatrix_def {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) :
    estComplScaledAdjMatrix A gHat k =
      scaledAdjMatrix (blockSubgraph A gHat k)ᶜ (estBlockProbMatrix A gHat k k) := by
  unfold estComplScaledAdjMatrix; rfl

/-- Entry evaluation of `estComplScaledAdjMatrix`. -/
@[simp]
theorem estComplScaledAdjMatrix_apply {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) (u v : {v : Fin n // gHat v = k}) :
    estComplScaledAdjMatrix A gHat k u v =
      if u ≠ v ∧ ¬ A.Adj u.1 v.1 then
        1 / Real.sqrt ((Fintype.card {v : Fin n // gHat v = k} : ℝ) *
          estBlockProbMatrix A gHat k k * (1 - estBlockProbMatrix A gHat k k))
      else 0 := by
  simp [estComplScaledAdjMatrix_def, SimpleGraph.compl_adj]

/-- Every `estComplScaledAdjMatrix` is Hermitian. -/
theorem isHermitian_estComplScaledAdjMatrix {n K : ℕ} (A : SimpleGraph (Fin n))
    [DecidableRel A.Adj] (gHat : Fin n → Fin K) (k : Fin K) :
    (estComplScaledAdjMatrix A gHat k).IsHermitian :=
  isHermitian_scaledAdjMatrix _ _

/-! ### Second Eigenvalue and Sequential Multiple Testing Statistics -/

/-- Second largest real eigenvalue `λ₂(M)` (0-indexed index `1`, padded with `0` if dimension
`< 2`) of a real Hermitian matrix `M`. -/
noncomputable def secondEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) : ℝ :=
  if h : 1 < Fintype.card V then hM.eigenvalues₀ ⟨1, h⟩ else 0

/-- Definitional expansion of `secondEigenvalue`. -/
theorem secondEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    secondEigenvalue M hM = if h : 1 < Fintype.card V then hM.eigenvalues₀ ⟨1, h⟩ else 0 := by
  unfold secondEigenvalue; rfl

/-- Evaluation of `secondEigenvalue` when `1 < Fintype.card V`. -/
@[simp]
theorem secondEigenvalue_of_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (h : 1 < Fintype.card V) :
    secondEigenvalue M hM = hM.eigenvalues₀ ⟨1, h⟩ := by
  rw [secondEigenvalue_def, dite_eq_left h]

/-- Block-level SMT test statistic `T^{(i)}_{n, K}` (Algorithm 1, Step 6), selecting between
the block scaled adjacency matrix (`p̂_{ii} ≤ 1/2`) and its complement (`p̂_{ii} > 1/2`). -/
noncomputable def blockTestStat {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) : ℝ :=
  let N_k : ℝ := Fintype.card {v : Fin n // gHat v = k}
  let p_k : ℝ := estBlockProbMatrix A gHat k k
  let mu_k : ℝ := N_k * p_k
  if p_k ≤ 1 / 2 then
    N_k ^ ((2 : ℝ) / 3) *
      (secondEigenvalue (estScaledAdjMatrix A gHat k)
        (isHermitian_estScaledAdjMatrix A gHat k) - 2 - 1 / mu_k)
  else
    N_k ^ ((2 : ℝ) / 3) *
      (secondEigenvalue (estComplScaledAdjMatrix A gHat k)
        (isHermitian_estComplScaledAdjMatrix A gHat k) - 2 - 1 / (N_k - mu_k))

/-- Definitional expansion of `blockTestStat`. -/
theorem blockTestStat_def {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) :
    blockTestStat A gHat k =
      let N_k : ℝ := Fintype.card {v : Fin n // gHat v = k}
      let p_k : ℝ := estBlockProbMatrix A gHat k k
      let mu_k : ℝ := N_k * p_k
      if p_k ≤ 1 / 2 then
        N_k ^ ((2 : ℝ) / 3) *
          (secondEigenvalue (estScaledAdjMatrix A gHat k)
            (isHermitian_estScaledAdjMatrix A gHat k) - 2 - 1 / mu_k)
      else
        N_k ^ ((2 : ℝ) / 3) *
          (secondEigenvalue (estComplScaledAdjMatrix A gHat k)
            (isHermitian_estComplScaledAdjMatrix A gHat k) - 2 - 1 / (N_k - mu_k)) := by
  unfold blockTestStat; rfl

/-- Evaluation of `blockTestStat` in the sparse/moderate density branch `p̂_{kk} ≤ 1 / 2`. -/
theorem blockTestStat_of_le {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) (hp : estBlockProbMatrix A gHat k k ≤ 1 / 2) :
    blockTestStat A gHat k =
      (Fintype.card {v : Fin n // gHat v = k} : ℝ) ^ ((2 : ℝ) / 3) *
        (secondEigenvalue (estScaledAdjMatrix A gHat k)
          (isHermitian_estScaledAdjMatrix A gHat k) - 2 -
          1 / ((Fintype.card {v : Fin n // gHat v = k} : ℝ) * estBlockProbMatrix A gHat k k)) := by
  rw [blockTestStat_def, ite_eq_left hp]

/-- Evaluation of `blockTestStat` in the dense complement branch `1 / 2 < p̂_{kk}`. -/
theorem blockTestStat_of_gt {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k : Fin K) (hp : 1 / 2 < estBlockProbMatrix A gHat k k) :
    blockTestStat A gHat k =
      (Fintype.card {v : Fin n // gHat v = k} : ℝ) ^ ((2 : ℝ) / 3) *
        (secondEigenvalue (estComplScaledAdjMatrix A gHat k)
          (isHermitian_estComplScaledAdjMatrix A gHat k) - 2 -
          1 / ((Fintype.card {v : Fin n // gHat v = k} : ℝ) -
            (Fintype.card {v : Fin n // gHat v = k} : ℝ) * estBlockProbMatrix A gHat k k)) := by
  rw [blockTestStat_def, ite_eq_right (not_le.mpr hp)]

/-- Global SMT test statistic `T_{n, K} = max_{k ∈ Fin K} T^{(k)}_{n, K}` (Eq. 7). -/
noncomputable def smtTestStat {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) : ℝ :=
  if hK : 0 < K then
    Finset.sup' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k : Fin K ↦ blockTestStat A gHat k)
  else 0

/-- Definitional expansion of `smtTestStat`. -/
theorem smtTestStat_def {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) :
    smtTestStat A gHat =
      if hK : 0 < K then
        Finset.sup' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
          (fun k : Fin K ↦ blockTestStat A gHat k)
      else 0 := by
  unfold smtTestStat; rfl

/-- For `K = 1`, `smtTestStat` equals the unique block test statistic at `0 : Fin 1`. -/
@[simp]
theorem smtTestStat_fin_one {n : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin 1) :
    smtTestStat A gHat = blockTestStat A gHat 0 := by
  rw [smtTestStat_def, dite_eq_left Nat.zero_lt_one]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by rw [Fin.eq_zero k]) ?_
  exact Finset.le_sup' (fun k : Fin 1 ↦ blockTestStat A gHat k) (Finset.mem_univ 0)

/-- Sequential multiple testing estimator `K̂ = inf {k ≥ 1 : T_{n, k} ≤ μTW.quantile (1 - α / k)}`
(Algorithm 1 & Eq. 12), returning `0` if no `k ≥ 1` accepts. -/
noncomputable def smtEstimateK (μTW : Measure ℝ) (T : ℕ → ℝ) (α : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ T k ≤ μTW.quantile (1 - α / (k : ℝ)) then
    Nat.find h
  else 0

/-- Evaluation of `smtEstimateK` when an accepting community count `k ≥ 1` exists. -/
theorem smtEstimateK_eq_find (μTW : Measure ℝ) (T : ℕ → ℝ) (α : ℝ)
    (h : ∃ k : ℕ, 1 ≤ k ∧ T k ≤ μTW.quantile (1 - α / (k : ℝ))) :
    smtEstimateK μTW T α = Nat.find h := by
  classical
  unfold smtEstimateK
  rw [dite_eq_left h]

/-- Evaluation of `smtEstimateK` when no `k ≥ 1` satisfies the acceptance threshold. -/
theorem smtEstimateK_eq_zero (μTW : Measure ℝ) (T : ℕ → ℝ) (α : ℝ)
    (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ T k ≤ μTW.quantile (1 - α / (k : ℝ))) :
    smtEstimateK μTW T α = 0 := by
  classical
  unfold smtEstimateK
  rw [dite_eq_right h]

/-! ### Correlation Thresholding Network Construction (Section 5) -/

/-- Simple graph extracted from a symmetric correlation matrix `R` by thresholding off-diagonal
entries strictly above `κ` (Section 5, Eq. 15). -/
def corrThresholdGraph {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.IsSymm) (κ : ℝ) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ κ < R i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [← Matrix.IsSymm.apply hR]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `corrThresholdGraph`. -/
@[simp]
theorem corrThresholdGraph_adj {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.IsSymm) (κ : ℝ)
    (i j : Fin n) :
    (corrThresholdGraph R hR κ).Adj i j ↔ i ≠ j ∧ κ < R i j := by
  unfold corrThresholdGraph; rfl

end Papers.arxiv_2507_15471
