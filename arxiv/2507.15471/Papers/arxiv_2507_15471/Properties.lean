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

public import Papers.arxiv_2507_15471.Measures
public import Mathlib.Probability.Moments.Variance

/-!
# Structural and Concentration Properties of SBM and SMT

Deterministic and concentration results for the stochastic block model (SBM) and the sequential
multiple testing (SMT) procedure proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2507_15471.sbmPmf_nonneg`: nonnegativity of the SBM probability mass function
  for any block probability matrix.
* `Papers.arxiv_2507_15471.sbmPmf_singleBlock_eq`: reduction of the single-community SBM PMF
  to the homogeneous Erdős–Rényi formula.
* `Papers.arxiv_2507_15471.sbmLogLikelihood_eq_log_sbmPmf`: identity between `sbmLogLikelihood`
  and `Real.log (sbmPmf g G A)` when block probabilities lie in `(0, 1)`.
* `Papers.arxiv_2507_15471.edgeSum`, `Papers.arxiv_2507_15471.integral_edgeSum`,
  `Papers.arxiv_2507_15471.variance_edgeSum`,
  `Papers.arxiv_2507_15471.measureReal_edgeSum_sub_ge_le`: exact mean, variance, and Chebyshev
  concentration for linear edge statistics, plus `estBlockProbMatrix_fin_one_eq`.
* `Papers.arxiv_2507_15471.compl_blockSubgraph_eq`,
  `Papers.arxiv_2507_15471.scaledAdjMatrix_one_sub`,
  `Papers.arxiv_2507_15471.isBlockProbMatrix_estBlockProbMatrix`: complement subgraph duality,
  variance normalization symmetry, and empirical block-matrix bounds.
* `Papers.arxiv_2507_15471.secondEigenvalue_abs_sub_le_norm`,
  `Papers.arxiv_2507_15471.abs_secondEigenvalue_estScaledAdjMatrix_sub_le`: Weyl perturbation
  bounds for `secondEigenvalue` and plug-in vs. population scaled adjacency matrices (Section 3.1).
* `Papers.arxiv_2507_15471.isBalancedPartition_card_pos`,
  `Papers.arxiv_2507_15471.smtTestStat_le_iff`, `Papers.arxiv_2507_15471.smtEstimateK_spec`,
  `Papers.arxiv_2507_15471.smtEstimateK_min`,
  `Papers.arxiv_2507_15471.smtEstimateK_eq_one_of_le`,
  `Papers.arxiv_2507_15471.corrThresholdGraph_anti`: balancedness, SMT acceptance, and
  correlation thresholding monotonicity.
* `Papers.arxiv_2507_15471.exists_nondegenerate_assortative_sbm`: non-vacuity witness for the
  standing SBM hypotheses (`IsAssortative`, `IsBalancedPartition`).

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Section 2, Algorithm 1, and
  Section 3, Section 5 Eq. (15).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2507_15471

/-! ### SBM Probability Mass Function Properties -/

/-- For any block probability matrix `G`, the SBM probability mass function `sbmPmf g G A` is
nonnegative. -/
theorem sbmPmf_nonneg {n K : ℕ} (g : Fin n → Fin K) {G : Matrix (Fin K) (Fin K) ℝ}
    (hG : IsBlockProbMatrix G) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    0 ≤ sbmPmf g G A := by
  have hG' := (isBlockProbMatrix_iff G).mp hG
  rw [sbmPmf_def]
  refine Finset.prod_nonneg fun ij _ ↦ ?_
  split_ifs
  · exact (hG'.2 (g ij.1) (g ij.2)).1
  · linarith [(hG'.2 (g ij.1) (g ij.2)).2]

/-- For a single community (`K = 1`), `sbmPmf` reduces to the homogeneous Erdős–Rényi product
formula with edge probability `p = G 0 0`. -/
theorem sbmPmf_singleBlock_eq {n : ℕ} (G : Matrix (Fin 1) (Fin 1) ℝ) (p : ℝ) (hp : G 0 0 = p)
    (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    sbmPmf (fun _ : Fin n ↦ (0 : Fin 1)) G A =
      ∏ ij ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (if A.Adj ij.1 ij.2 then p else 1 - p) := by
  rw [sbmPmf_def]
  refine Finset.prod_congr rfl fun ij _ ↦ ?_
  simp only [hp]

/-- When all block-wise edge probabilities lie in `(0, 1)`, `sbmLogLikelihood g G A` equals
`Real.log (sbmPmf g G A)`. -/
theorem sbmLogLikelihood_eq_log_sbmPmf {n K : ℕ} (g : Fin n → Fin K)
    {G : Matrix (Fin K) (Fin K) ℝ} (hG : ∀ k k' : Fin K, G k k' ∈ Set.Ioo (0 : ℝ) 1)
    (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    sbmLogLikelihood g G A = Real.log (sbmPmf g G A) := by
  rw [sbmLogLikelihood_def, sbmPmf_def, Real.log_prod fun ij _ ↦ ?_]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    split_ifs <;> rfl
  · split_ifs
    · exact (hG (g ij.1) (g ij.2)).1.ne'
    · linarith [(hG (g ij.1) (g ij.2)).2]

/-! ### Linear Edge Sums, Variance, and Chebyshev Concentration -/

/-- Weighted sum of non-diagonal edge indicators of a simple graph `A`. -/
noncomputable def edgeSum {V : Type*} [Fintype V] [DecidableEq V] (f : Sym2 V → ℝ)
    (A : SimpleGraph V) : ℝ :=
  ∑ e ∈ SimpleGraph.nonDiagSym2Finset V,
    ({G : SimpleGraph V | e ∈ G.edgeSet}).indicator (fun _ ↦ f e) A

/-- Definitional expansion of `edgeSum`. -/
theorem edgeSum_def {V : Type*} [Fintype V] [DecidableEq V] (f : Sym2 V → ℝ)
    (A : SimpleGraph V) :
    edgeSum f A = ∑ e ∈ SimpleGraph.nonDiagSym2Finset V,
      ({G : SimpleGraph V | e ∈ G.edgeSet}).indicator (fun _ ↦ f e) A := by
  unfold edgeSum; rfl

/-- Exact expectation of `edgeSum f` under `SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem integral_edgeSum {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : Sym2 V → ℝ) :
    ∫ A, edgeSum f A ∂(SimpleGraph.inhomogeneousRandomMeasure V p) =
      ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, f e * (p e : ℝ) := by
  classical
  simp_rw [edgeSum_def]
  rw [integral_finsetSum _ fun e _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hmeas : MeasurableSet {G : SimpleGraph V | e ∈ G.edgeSet} := MeasurableSet.of_discrete
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_comm,
    SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem p
      (SimpleGraph.mem_nonDiagSym2Finset_iff.mp he)]

/-- Exact variance of `edgeSum f` under `SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem variance_edgeSum {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : Sym2 V → ℝ) :
    Var[edgeSum f; SimpleGraph.inhomogeneousRandomMeasure V p] =
      ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, (f e) ^ 2 * (p e : ℝ) * (1 - (p e : ℝ)) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V p
  let X : Sym2 V → SimpleGraph V → ℝ := fun e A ↦
    ({G : SimpleGraph V | e ∈ G.edgeSet}).indicator (fun _ ↦ f e) A
  have hmem : ∀ e ∈ SimpleGraph.nonDiagSym2Finset V, MemLp (X e) 2 μ :=
    fun _ _ ↦ MemLp.of_discrete
  have hvar : Var[edgeSum f; μ] =
      ∑ e₁ ∈ SimpleGraph.nonDiagSym2Finset V,
        ∑ e₂ ∈ SimpleGraph.nonDiagSym2Finset V, cov[X e₁, X e₂; μ] := by
    have hed : edgeSum f = fun A ↦ ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, X e A := by
      ext A; simp [edgeSum_def, X]
    rw [hed]
    exact ProbabilityTheory.variance_fun_sum' hmem
  rw [hvar]
  have hind := iIndepFun_edgeIndicator_inhomogeneousRandomMeasure p
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [Finset.sum_eq_single e₁]
  · rw [covariance_self (hmem e₁ he₁).aemeasurable, variance_eq_sub (hmem e₁ he₁)]
    have he₁_nd : ¬ e₁.IsDiag := SimpleGraph.mem_nonDiagSym2Finset_iff.mp he₁
    have hm : MeasurableSet {G : SimpleGraph V | e₁ ∈ G.edgeSet} := MeasurableSet.of_discrete
    have hE1 : ∫ A, X e₁ A ∂μ = f e₁ * (p e₁ : ℝ) := by
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm,
        SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem p he₁_nd]
    have hE2 : μ[X e₁ ^ 2] = (f e₁) ^ 2 * (p e₁ : ℝ) := by
      have hsq : (X e₁ ^ 2 : SimpleGraph V → ℝ) =
          fun A ↦ ({G : SimpleGraph V | e₁ ∈ G.edgeSet}).indicator (fun _ ↦ (f e₁) ^ 2) A := by
        ext A
        by_cases hA : e₁ ∈ A.edgeSet <;> simp [X, hA]
      rw [hsq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm,
        SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem p he₁_nd]
    rw [hE1, hE2]
    ring
  · intro e₂ he₂ hne
    have hind12 := hind.indepFun (i := ⟨e₁, SimpleGraph.mem_nonDiagSym2Finset_iff.mp he₁⟩)
      (j := ⟨e₂, SimpleGraph.mem_nonDiagSym2Finset_iff.mp he₂⟩) (by simp [hne.symm])
    have hind' : IndepFun (X e₁) (X e₂) μ := by
      have hX1 : X e₁ = (fun t ↦ f e₁ * t) ∘
          (fun A ↦ ({G : SimpleGraph V | e₁ ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A) := by
        ext A; by_cases hA : e₁ ∈ A.edgeSet <;> simp [X, hA]
      have hX2 : X e₂ = (fun t ↦ f e₂ * t) ∘
          (fun A ↦ ({G : SimpleGraph V | e₂ ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A) := by
        ext A; by_cases hA : e₂ ∈ A.edgeSet <;> simp [X, hA]
      rw [hX1, hX2]
      exact hind12.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    exact hind'.covariance_eq_zero (hmem e₁ he₁) (hmem e₂ he₂)
  · intro hnot; exact absurd he₁ hnot

/-- Chebyshev concentration inequality for `edgeSum f` under `inhomogeneousRandomMeasure V p`. -/
theorem measureReal_edgeSum_sub_ge_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : Sym2 V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).real
        {A : SimpleGraph V |
          ε ≤ |edgeSum f A - ∑ e ∈ SimpleGraph.nonDiagSym2Finset V, f e * (p e : ℝ)|} ≤
      (∑ e ∈ SimpleGraph.nonDiagSym2Finset V, (f e) ^ 2 * (p e : ℝ) * (1 - (p e : ℝ))) / ε ^ 2 := by
  rw [← integral_edgeSum p f, ← variance_edgeSum p f, measureReal_def]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := SimpleGraph.inhomogeneousRandomMeasure V p) (X := edgeSum f) MemLp.of_discrete hε
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]

/-- For `K = 1` (`gHat : Fin n → Fin 1`), the empirical density `estBlockProbMatrix A gHat 0 0`
equals `edgeSum (fun _ ↦ 2 / (n : ℝ) ^ 2) A`. -/
theorem estBlockProbMatrix_fin_one_eq {n : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin 1) :
    estBlockProbMatrix A gHat 0 0 = edgeSum (fun _ : Sym2 (Fin n) ↦ 2 / (n : ℝ) ^ 2) A := by
  classical
  rw [estBlockProbMatrix_apply, edgeSum_def]
  have hden : (Finset.univ.filter (fun p : Fin n × Fin n ↦ gHat p.1 = 0 ∧ gHat p.2 = 0)).card =
      n ^ 2 := by
    have hU : Finset.univ.filter (fun p : Fin n × Fin n ↦ gHat p.1 = 0 ∧ gHat p.2 = 0) =
        Finset.univ := by
      ext p; simp [Fin.eq_zero]
    rw [hU, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [hden, Nat.cast_pow]
  have hnum : (Finset.univ.filter
      (fun p : Fin n × Fin n ↦ gHat p.1 = 0 ∧ gHat p.2 = 0 ∧ A.Adj p.1 p.2)).card =
      2 * (SimpleGraph.nonDiagSym2Finset (Fin n) |>.filter (fun e ↦ e ∈ A.edgeSet)).card := by
    let P_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ A.Adj p.1 p.2)
    let P_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ A.Adj p.1 p.2)
    have hU : Finset.univ.filter
        (fun p : Fin n × Fin n ↦ gHat p.1 = 0 ∧ gHat p.2 = 0 ∧ A.Adj p.1 p.2) =
        P_lt ∪ P_gt := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.eq_zero, Finset.mem_union,
        P_lt, P_gt]
      constructor
      · intro hp
        rcases lt_or_gt_of_ne (A.ne_of_adj hp) with h | h
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    have hdisj : Disjoint P_lt P_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2.1.asymm (Finset.mem_filter.mp hp2).2.1
    have hsym : P_lt.card = P_gt.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_lt, P_gt] at hp ⊢
        exact ⟨hp.1, hp.2.symm⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_gt] at hq
        exact ⟨(q.2, q.1), by simp [P_lt, hq.1, hq.2.symm], rfl⟩
    have hbij : P_lt.card =
        (SimpleGraph.nonDiagSym2Finset (Fin n) |>.filter (fun e ↦ e ∈ A.edgeSet)).card := by
      refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_lt,
          SimpleGraph.mem_nonDiagSym2Finset_iff, SimpleGraph.mem_edgeSet] at hp ⊢
        exact ⟨by simp [hp.1.ne], hp.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_lt] at hp₁ hp₂
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ hp₁.1) (not_lt.mpr (h2 ▸ hp₂.1.le))
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff] at he
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases lt_or_gt_of_ne (A.ne_of_adj he.2) with huv | hvu
        · exact ⟨(u, v), by simp [P_lt, huv, he.2], rfl⟩
        · exact ⟨(v, u), by simp [P_lt, hvu, he.2.symm], Sym2.eq_swap⟩
    rw [hU, Finset.card_union_of_disjoint hdisj, ← hsym, two_mul, hbij]
  rw [hnum, Nat.cast_mul, Nat.cast_ofNat]
  have hsum : (∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
      ({G : SimpleGraph (Fin n) | e ∈ G.edgeSet}).indicator (fun _ ↦ 2 / (n : ℝ) ^ 2) A) =
      ((SimpleGraph.nonDiagSym2Finset (Fin n) |>.filter (fun e ↦ e ∈ A.edgeSet)).card : ℝ) *
        (2 / (n : ℝ) ^ 2) := by
    trans ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
        if e ∈ A.edgeSet then 2 / (n : ℝ) ^ 2 else 0
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ A.edgeSet <;> simp [he]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  ring

/-! ### Complement Block Subgraphs, Scaling Invariance, and Weyl Bounds -/

/-- Taking the loopless complement of the `k`-th induced block subgraph of `A` coincides with
taking the `k`-th induced block subgraph of the complement graph `Aᶜ` (Section 2.4). -/
theorem compl_blockSubgraph_eq {n K : ℕ} (A : SimpleGraph (Fin n)) (g : Fin n → Fin K)
    (k : Fin K) :
    (blockSubgraph A g k)ᶜ = blockSubgraph Aᶜ g k := by
  ext u v
  simp only [SimpleGraph.compl_adj, blockSubgraph_adj, ne_eq, Subtype.ext_iff]

/-- Replacing edge probability `p` by `1 - p` leaves `scaledAdjMatrix H p` unchanged. -/
theorem scaledAdjMatrix_one_sub {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) :
    scaledAdjMatrix H (1 - p) = scaledAdjMatrix H p := by
  ext u v
  simp only [scaledAdjMatrix_apply]
  split_ifs
  · congr 2
    ring
  · rfl

/-- The empirical block edge-density matrix `estBlockProbMatrix A gHat` is symmetric. -/
theorem estBlockProbMatrix_isSymm {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) :
    (estBlockProbMatrix A gHat).IsSymm := by
  ext k k'
  simp only [Matrix.transpose_apply, estBlockProbMatrix_def, Matrix.of_apply]
  have hnum :
      (Finset.univ.filter (fun p : Fin n × Fin n ↦
        gHat p.1 = k' ∧ gHat p.2 = k ∧ A.Adj p.1 p.2)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦
        gHat p.1 = k ∧ gHat p.2 = k' ∧ A.Adj p.1 p.2)).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩
  have hden :
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ gHat p.1 = k' ∧ gHat p.2 = k)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ gHat p.1 = k ∧ gHat p.2 = k')).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2, hp.1⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq.2, hq.1⟩
  rw [hnum, hden]

/-- Every entry of the empirical block edge-density matrix `estBlockProbMatrix A gHat` lies in
`[0, 1]`. -/
theorem estBlockProbMatrix_mem_Icc {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (k k' : Fin K) :
    estBlockProbMatrix A gHat k k' ∈ Set.Icc (0 : ℝ) 1 := by
  rw [estBlockProbMatrix_def, Matrix.of_apply]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩

/-- The empirical block edge-density matrix `estBlockProbMatrix A gHat` satisfies
`IsBlockProbMatrix`. -/
theorem isBlockProbMatrix_estBlockProbMatrix {n K : ℕ} (A : SimpleGraph (Fin n))
    [DecidableRel A.Adj] (gHat : Fin n → Fin K) :
    IsBlockProbMatrix (estBlockProbMatrix A gHat) :=
  (isBlockProbMatrix_iff _).mpr
    ⟨estBlockProbMatrix_isSymm A gHat, estBlockProbMatrix_mem_Icc A gHat⟩

/-- Weyl's operator-norm perturbation bound for the second largest eigenvalue `secondEigenvalue`. -/
theorem secondEigenvalue_abs_sub_le_norm {V : Type*} [Fintype V] [DecidableEq V]
    {M₁ M₂ : Matrix V V ℝ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    |secondEigenvalue M₁ hM₁ - secondEigenvalue M₂ hM₂| ≤ ‖M₁ - M₂‖ := by
  by_cases h : 1 < Fintype.card V
  · rw [secondEigenvalue_of_one_lt M₁ hM₁ h, secondEigenvalue_of_one_lt M₂ hM₂ h]
    exact hM₁.abs_eigenvalues₀_sub_le_norm hM₂ ⟨1, h⟩
  · rw [secondEigenvalue_def, dite_eq_right h, secondEigenvalue_def, dite_eq_right h,
      sub_self, abs_zero]
    exact norm_nonneg _

/-- Weyl's entrywise perturbation bound comparing the second eigenvalue of the plug-in scaled
adjacency matrix `estScaledAdjMatrix A gHat k` to that of
`scaledAdjMatrix (blockSubgraph A gHat k) p` (Section 3.1). -/
theorem abs_secondEigenvalue_estScaledAdjMatrix_sub_le {n K : ℕ} (A : SimpleGraph (Fin n))
    [DecidableRel A.Adj] (gHat : Fin n → Fin K) (k : Fin K) (p : ℝ) :
    |secondEigenvalue (estScaledAdjMatrix A gHat k)
        (isHermitian_estScaledAdjMatrix A gHat k) -
      secondEigenvalue (scaledAdjMatrix (blockSubgraph A gHat k) p)
        (isHermitian_scaledAdjMatrix _ p)| ≤
      (Fintype.card {v : Fin n // gHat v = k} : ℝ) *
        |1 / Real.sqrt ((Fintype.card {v : Fin n // gHat v = k} : ℝ) *
              estBlockProbMatrix A gHat k k * (1 - estBlockProbMatrix A gHat k k)) -
          1 / Real.sqrt ((Fintype.card {v : Fin n // gHat v = k} : ℝ) * p * (1 - p))| := by
  by_cases h : 1 < Fintype.card {v : Fin n // gHat v = k}
  · rw [secondEigenvalue_of_one_lt _ _ h, secondEigenvalue_of_one_lt _ _ h]
    refine (isHermitian_estScaledAdjMatrix A gHat k).abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_scaledAdjMatrix _ p) (fun u v ↦ ?_) ⟨1, h⟩
    rw [estScaledAdjMatrix_def, scaledAdjMatrix_apply, scaledAdjMatrix_apply, Real.norm_eq_abs]
    split_ifs
    · exact le_rfl
    · rw [sub_self, abs_zero]
      exact abs_nonneg _
  · rw [secondEigenvalue_def, dite_eq_right h, secondEigenvalue_def, dite_eq_right h,
      sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-! ### Balancedness and Sequential Multiple Testing Properties -/

/-- Under `Assumption A1` (`IsBalancedPartition`), when `0 < n` and `0 < K`, every community
`k : Fin K` is nonempty. -/
theorem isBalancedPartition_card_pos {n K : ℕ} {c₁ c₂ : ℝ} {g : Fin n → Fin K}
    (hbal : IsBalancedPartition c₁ c₂ g) (hn : 0 < n) (hK : 0 < K) (k : Fin K) :
    0 < (Finset.univ.filter (fun i : Fin n ↦ g i = k)).card := by
  have hbal' := (isBalancedPartition_iff c₁ c₂ g).mp hbal
  have hpos : 0 < c₁ * ((n : ℝ) / (K : ℝ)) :=
    mul_pos hbal'.1 (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hK))
  have hle := (hbal'.2.2 k).1
  exact Nat.cast_pos.mp (lt_of_lt_of_le hpos hle)

/-- For `0 < K`, the global SMT test statistic `smtTestStat A gHat` is at most `t` if and only if
every block test statistic `blockTestStat A gHat k` is at most `t`. -/
theorem smtTestStat_le_iff {n K : ℕ} (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (gHat : Fin n → Fin K) (hK : 0 < K) (t : ℝ) :
    smtTestStat A gHat ≤ t ↔ ∀ k : Fin K, blockTestStat A gHat k ≤ t := by
  rw [smtTestStat_def, dite_eq_left hK]
  exact ⟨fun h k ↦ le_trans (Finset.le_sup' _ (Finset.mem_univ k)) h,
    fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

/-- If there exists `k ≥ 1` where the SMT test accepts, then `K̂ = smtEstimateK μTW T α`
satisfies `1 ≤ K̂` and `T K̂ ≤ μTW.quantile (1 - α / K̂)`. -/
theorem smtEstimateK_spec (μTW : Measure ℝ) (T : ℕ → ℝ) (α : ℝ)
    (h : ∃ k : ℕ, 1 ≤ k ∧ T k ≤ μTW.quantile (1 - α / (k : ℝ))) :
    1 ≤ smtEstimateK μTW T α ∧
      T (smtEstimateK μTW T α) ≤ μTW.quantile (1 - α / (smtEstimateK μTW T α : ℝ)) := by
  classical
  rw [smtEstimateK_eq_find μTW T α h]
  exact Nat.find_spec h

/-- Sequential minimality of `K̂`: for any `m` with `1 ≤ m < smtEstimateK μTW T α`, the test at
`m` rejects (`μTW.quantile (1 - α / m) < T m`). -/
theorem smtEstimateK_min (μTW : Measure ℝ) (T : ℕ → ℝ) (α : ℝ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < smtEstimateK μTW T α) :
    μTW.quantile (1 - α / (m : ℝ)) < T m := by
  classical
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ T k ≤ μTW.quantile (1 - α / (k : ℝ))
  · rw [smtEstimateK_eq_find μTW T α h] at hmlt
    have hnot := Nat.find_min h hmlt
    push Not at hnot
    exact hnot hm1
  · rw [smtEstimateK_eq_zero μTW T α h] at hmlt
    exact absurd hmlt (Nat.not_lt_zero m)

/-- If the first test `k = 1` accepts (`T 1 ≤ μTW.quantile (1 - α)`), then `smtEstimateK` equals
`1`. -/
theorem smtEstimateK_eq_one_of_le (μTW : Measure ℝ) (T : ℕ → ℝ) (α : ℝ)
    (h1 : T 1 ≤ μTW.quantile (1 - α)) :
    smtEstimateK μTW T α = 1 := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ T k ≤ μTW.quantile (1 - α / (k : ℝ)) :=
    ⟨1, le_rfl, by simpa using h1⟩
  have hspec := smtEstimateK_spec μTW T α hex
  by_contra hne
  have hgt : 1 < smtEstimateK μTW T α := lt_of_le_of_ne hspec.1 (Ne.symm hne)
  have hrej := smtEstimateK_min μTW T α le_rfl hgt
  simp only [Nat.cast_one, div_one] at hrej
  linarith

/-- Increasing the correlation threshold `κ₁ ≤ κ₂` shrinks the thresholded correlation graph
(`Section 5`, Eq. 15). -/
theorem corrThresholdGraph_anti {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.IsSymm)
    {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    corrThresholdGraph R hR κ₂ ≤ corrThresholdGraph R hR κ₁ := by
  intro i j hij
  rw [corrThresholdGraph_adj] at hij ⊢
  exact ⟨hij.1, lt_of_le_of_lt hκ hij.2⟩

/-- Non-vacuity witness for the standing SBM assumptions: for every `1 ≤ m`, there exists a
nonempty balanced (`c₁ = c₂ = 1`) assortative `2`-community SBM on `2 * m` vertices with all edge
probabilities in `(0, 1)`. -/
theorem exists_nondegenerate_assortative_sbm (m : ℕ) (hm : 1 ≤ m) :
    0 < 2 * m ∧
      ∃ (g : Fin (2 * m) → Fin 2) (G : Matrix (Fin 2) (Fin 2) ℝ),
        IsBlockProbMatrix G ∧ IsAssortative G ∧ IsBalancedPartition 1 1 g ∧
          ∀ k k', G k k' ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨by omega, ?_⟩
  let g : Fin (2 * m) → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun k k' ↦ if k = k' then (4 / 5 : ℝ) else 1 / 5
  refine ⟨g, G, (isBlockProbMatrix_iff _).mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [G]
  · rw [isAssortative_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [G]
  · refine (isBalancedPartition_iff 1 1 g).mpr ⟨one_pos, le_rfl, fun k ↦ ?_⟩
    have hcard : (Finset.univ.filter (fun i : Fin (2 * m) ↦ g i = k)).card = m := by
      fin_cases k
      · trans (Finset.range m).card
        · refine Finset.card_bij (fun (i : Fin (2 * m)) _ ↦ i.1 / 2) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi₁ hi₂
            exact Fin.ext (by omega)
          · intro q hq
            have hqm := Finset.mem_range.mp hq
            exact ⟨⟨2 * q, by omega⟩, by simp [g], by simp⟩
        · exact Finset.card_range m
      · trans (Finset.range m).card
        · refine Finset.card_bij (fun (i : Fin (2 * m)) _ ↦ i.1 / 2) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff] at hi₁ hi₂
            exact Fin.ext (by omega)
          · intro q hq
            have hqm := Finset.mem_range.mp hq
            exact ⟨⟨2 * q + 1, by omega⟩, by simp [g], by simp; omega⟩
        · exact Finset.card_range m
    rw [hcard]
    simp only [Nat.cast_mul, Nat.cast_ofNat, one_mul,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨le_rfl, le_rfl⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [G]

end Papers.arxiv_2507_15471
