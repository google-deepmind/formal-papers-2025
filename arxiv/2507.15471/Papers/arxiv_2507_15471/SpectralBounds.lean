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

public import Papers.arxiv_2507_15471.Properties
public import PaperLib.Probability.RandomMatrixUniversality.SpectralEdgeBound
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Spectral Edge Bounds, Rank-One Interlacing, and Anti-Concentration Helpers

Deterministic Hermitian eigenvalue identities, rank-one plus PSD Weyl bounds, degree-bounded
adjacency operator bounds, Wigner spectral edge bounds for inhomogeneous random graphs (using
`ProbabilityTheory.exists_N0_spectral_edge_bound` under standard Lean axioms), and refutation
criteria for convergence in distribution.

## Main results

* `Papers.arxiv_2507_15471.eigenvalues₀_map_ofReal`: ordered eigenvalues of `M.map Complex.ofReal`
  coincide with those of the real symmetric matrix `M`.
* `Papers.arxiv_2507_15471.eigenvalues₀_smul_add_smul_one`: affine spectral rescaling
  `eigenvalues₀ (c • M + b • 1) = c * eigenvalues₀ M + b` for `0 ≤ c`.
* `Papers.arxiv_2507_15471.eigenvalues₀_reindex`: invariance of `eigenvalues₀` under matrix
  reindexing by a finite equivalence.
* `Papers.arxiv_2507_15471.secondEigenvalue_le_of_rank_one_sub_psd`: rank-1 + PSD Weyl bound
  `secondEigenvalue M ≤ c * λ₁(W) - b` when `M = c • W + R - Q - b • 1`.
* `Papers.arxiv_2507_15471.l2_opNorm_adjMatrix_le_one_of_deg_le_one`: matching-graph operator
  norm bound `‖H.adjMatrix ℝ‖ ≤ 1` when all degrees are `≤ 1`.
* `Papers.arxiv_2507_15471.centeredWignerMatrix`,
  `Papers.arxiv_2507_15471.exists_N0_spectral_edge_bound_inhomogeneous`: sharp two-sided Wigner
  edge bound `|λ_k| ≤ 2 + N^(-2/3 + ε)` for centered inhomogeneous random graphs.
* `Papers.arxiv_2507_15471.not_tendstoInDistribution_of_tendsto_prob_atBot`: divergence to `-∞`
  in probability refutes `TendstoInDistribution` to any probability measure.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2507_15471

/-! ### Deterministic Eigenvalue and Operator-Norm Bounds -/

private lemma eigenvalues₀_eq_of_charpoly_roots_real {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {μ : Fin (Fintype.card V) → ℝ} (hanti : Antitone μ)
    (hroots : M.charpoly.roots = Multiset.map μ Finset.univ.val) :
    hM.eigenvalues₀ = μ := by
  have h1 := hM.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map, show (RCLike.re ∘ μ) = μ from funext fun _ ↦ rfl] at h1
  refine List.ofFn_inj.mp (h1.symm.trans ?_)
  rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

private lemma eigenvalues₀_eq_of_charpoly_roots_complex {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} (hM : M.IsHermitian) {μ : Fin (Fintype.card V) → ℝ} (hanti : Antitone μ)
    (hroots : M.charpoly.roots = Multiset.map (fun k ↦ (μ k : ℂ)) Finset.univ.val) :
    hM.eigenvalues₀ = μ := by
  have h1 := hM.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.map_map,
    show (RCLike.re ∘ fun k ↦ (μ k : ℂ)) = μ from funext fun _ ↦ rfl] at h1
  refine List.ofFn_inj.mp (h1.symm.trans ?_)
  rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

/-- Mapping a real symmetric matrix to `ℂ` via `Complex.ofReal` preserves `eigenvalues₀`. -/
theorem eigenvalues₀_map_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (hMC : (M.map Complex.ofReal).IsHermitian) :
    hMC.eigenvalues₀ = hM.eigenvalues₀ := by
  refine eigenvalues₀_eq_of_charpoly_roots_complex hMC hM.eigenvalues₀_antitone ?_
  have hcp : (M.map Complex.ofReal).charpoly = Polynomial.map Complex.ofRealHom M.charpoly :=
    Matrix.charpoly_map M Complex.ofRealHom
  rw [hcp, hM.splits_charpoly.roots_map, hM.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
  rfl

/-- Affine scaling `c • M + b • 1` with `0 ≤ c` scales and shifts all ordered eigenvalues `λ_k(M)`
to `c * λ_k(M) + b`. -/
theorem eigenvalues₀_smul_add_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (b : ℝ)
    (hCM : (c • M + b • (1 : Matrix V V ℝ)).IsHermitian) :
    hCM.eigenvalues₀ = fun k ↦ c * hM.eigenvalues₀ k + b := by
  refine eigenvalues₀_eq_of_charpoly_roots_real hCM
    (fun _ _ hij ↦ add_le_add (mul_le_mul_of_nonneg_left (hM.eigenvalues₀_antitone hij) hc) le_rfl)
    ?_
  have hdiag : c • M + b • (1 : Matrix V V ℝ) =
      Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ c * hM.eigenvalues i + b) := by
    conv_lhs =>
      rw [hM.spectral_theorem, ← map_smul,
        ← map_one (Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary),
        ← map_smul, ← map_add]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hchar : (c • M + b • (1 : Matrix V V ℝ)).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (c * hM.eigenvalues i + b)) := by
    rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  rw [hchar, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  rw [show Multiset.map (fun i : V ↦ c * hM.eigenvalues i + b) Finset.univ.val =
      Multiset.map (fun k ↦ c * hM.eigenvalues₀ k + b) (Multiset.map e Finset.univ.val) by
      rw [Multiset.map_map]; rfl]
  exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv e))

/-- Reindexing a real symmetric matrix by `e : V ≃ W` preserves its decreasingly ordered
eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_reindex {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hMe : (Matrix.reindex e e M).IsHermitian) :
    ∀ k : Fin (Fintype.card W),
      hMe.eigenvalues₀ k = hM.eigenvalues₀ (Fin.cast (Fintype.card_congr e).symm k) := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  let μ : Fin (Fintype.card W) → ℝ := fun k ↦ hM.eigenvalues₀ (Fin.cast hcard.symm k)
  have heq : hMe.eigenvalues₀ = μ := by
    refine eigenvalues₀_eq_of_charpoly_roots_real hMe
      (fun _ _ hij ↦ hM.eigenvalues₀_antitone hij) ?_
    rw [Matrix.charpoly_reindex, hM.roots_charpoly_eq_eigenvalues₀]
    have hmap :
        Multiset.map (RCLike.ofReal ∘ hM.eigenvalues₀)
            (Finset.univ : Finset (Fin (Fintype.card V))).val =
          Multiset.map μ (Multiset.map (Fin.cast hcard)
            (Finset.univ : Finset (Fin (Fintype.card V))).val) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      simp [μ, Function.comp_apply]
    rw [hmap]
    congr 1
    exact congr_arg Finset.val
      (Finset.map_univ_equiv (finCongr hcard : Fin (Fintype.card V) ≃ Fin (Fintype.card W)))
  exact fun k ↦ congr_fun heq k

/-- Scaling invariance of `secondEigenvalue` under positive scalar multiplication. -/
theorem secondEigenvalue_smul_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hcM : (c • M).IsHermitian) :
    secondEigenvalue (c • M) hcM = c * secondEigenvalue M hM := by
  by_cases hV : 1 < Fintype.card V
  · rw [secondEigenvalue_of_one_lt _ _ hV, secondEigenvalue_of_one_lt _ _ hV]
    have h := eigenvalues₀_smul_add_smul_one hM hc.le 0 (by simpa using hcM)
    simpa using congr_fun h ⟨1, hV⟩
  · rw [secondEigenvalue_def, dite_eq_right hV, secondEigenvalue_def, dite_eq_right hV, mul_zero]

/-- Reindexing invariance of `secondEigenvalue`. -/
theorem secondEigenvalue_reindex {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hMe : (Matrix.reindex e e M).IsHermitian) :
    secondEigenvalue (Matrix.reindex e e M) hMe = secondEigenvalue M hM := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  by_cases hV : 1 < Fintype.card V
  · have hW : 1 < Fintype.card W := hcard ▸ hV
    rw [secondEigenvalue_of_one_lt _ _ hW, secondEigenvalue_of_one_lt _ _ hV,
      eigenvalues₀_reindex e hM hMe ⟨1, hW⟩]
    rfl
  · have hW : ¬ 1 < Fintype.card W := hcard ▸ hV
    rw [secondEigenvalue_def, dite_eq_right hW, secondEigenvalue_def, dite_eq_right hV]

/-- Rank-1 plus negative-PSD Weyl bound: if `M = c • W + R - Q - b • 1` with `0 ≤ c`,
`R.rank ≤ 1`, and `Q.PosSemidef`, then `secondEigenvalue M ≤ c * λ₁(W) - b`. -/
theorem secondEigenvalue_le_of_rank_one_sub_psd {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 1 < Fintype.card V) {M W R Q : Matrix V V ℝ}
    (hM : M.IsHermitian) (hW : W.IsHermitian) (hQ : Q.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (hR_rank : R.rank ≤ 1) (hQ_psd : Q.PosSemidef)
    (heq : M = c • W + R - Q - b • (1 : Matrix V V ℝ)) :
    secondEigenvalue M hM ≤ c * hW.eigenvalues₀ ⟨0, by omega⟩ - b := by
  let B : Matrix V V ℝ := c • W + (-b) • (1 : Matrix V V ℝ)
  have hB : B.IsHermitian :=
    (hW.smul (star_trivial c)).add (Matrix.isHermitian_one.smul (star_trivial (-b)))
  let D : Matrix V V ℝ := B - Q
  have hD : D.IsHermitian := hB.sub hQ
  have hMD : M - D = R := by
    rw [heq]
    simp only [D, B, neg_smul]
    abel
  have hstep1 : secondEigenvalue M hM ≤ hD.eigenvalues₀ ⟨0, by omega⟩ := by
    rw [secondEigenvalue_of_one_lt M hM hV]
    refine hM.eigenvalues₀_le_of_rank_sub_le hD (r := 1) (by rw [hMD]; exact hR_rank) ?_
    simp
  have hB_eq : D + Q = B := sub_add_cancel B Q
  have hstep2 : hD.eigenvalues₀ ⟨0, by omega⟩ ≤ hB.eigenvalues₀ ⟨0, by omega⟩ := by
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hlow := hD.le_eigenvalues₀_add hQ (i := ⟨0, by omega⟩) (j := last) (k := ⟨0, by omega⟩)
      (by simp [last]; omega)
    have hQnn : 0 ≤ hQ.eigenvalues₀ last := hQ_psd.eigenvalues₀_nonneg last
    have hBQ : (hD.add hQ).eigenvalues₀ ⟨0, by omega⟩ = hB.eigenvalues₀ ⟨0, by omega⟩ := by
      congr 1
    linarith
  have hB_eig : hB.eigenvalues₀ ⟨0, by omega⟩ = c * hW.eigenvalues₀ ⟨0, by omega⟩ - b := by
    have h := congr_fun (eigenvalues₀_smul_add_smul_one hW hc (-b) hB) ⟨0, by omega⟩
    simpa [B, sub_eq_add_neg] using h
  linarith

/-- Symmetric outer product `(c : ℝ) • Matrix.vecMulVec u u` is Hermitian. -/
theorem isHermitian_smul_vecMulVec {V : Type*} (c : ℝ) (u : V → ℝ) :
    (c • Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Any scaled outer product `c • Matrix.vecMulVec u u` has rank at most `1`. -/
theorem rank_smul_vecMulVec_le_one {V : Type*} [Fintype V] (c : ℝ) (u : V → ℝ) :
    (c • Matrix.vecMulVec u u).rank ≤ 1 := by
  have heq : c • Matrix.vecMulVec u u = Matrix.vecMulVec (fun i ↦ c * u i) u := by
    ext i j
    simp [Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ u

/-- Nonnegatively scaled outer product `c • Matrix.vecMulVec u u` (`0 ≤ c`) is positive
semidefinite over `ℝ`. -/
theorem posSemidef_smul_vecMulVec {V : Type*} [Finite V] {c : ℝ} (hc : 0 ≤ c) (u : V → ℝ) :
    (c • Matrix.vecMulVec u u).PosSemidef := by
  let _ := Fintype.ofFinite V
  simpa using (Matrix.posSemidef_vecMulVec_self_star u).smul hc

/-- Uniform bound on `secondEigenvalue` by the Euclidean operator norm `‖M‖`. -/
theorem secondEigenvalue_le_l2_opNorm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    secondEigenvalue M hM ≤ ‖M‖ := by
  have h := secondEigenvalue_abs_sub_le_norm hM (Matrix.isHermitian_zero (n := V) (α := ℝ))
  have h0 : secondEigenvalue (0 : Matrix V V ℝ) Matrix.isHermitian_zero = 0 := by
    by_cases hV : 1 < Fintype.card V
    · rw [secondEigenvalue_of_one_lt _ _ hV]
      have hz := (Matrix.isHermitian_zero (n := V) (α := ℝ)).eigenvalues_eq_zero_iff.mpr rfl
      have := congr_fun hz (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨1, hV⟩)
      simpa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using this
    · rw [secondEigenvalue_def, dite_eq_right hV]
  rw [h0, sub_zero, sub_zero] at h
  exact (le_abs_self _).trans h

/-- If every vertex in a finite simple graph `H` has degree at most `1`, then the Euclidean
operator norm of its real adjacency matrix is at most `1`. -/
theorem l2_opNorm_adjMatrix_le_one_of_deg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ u v₁ v₂ : V, H.Adj u v₁ → H.Adj u v₂ → v₁ = v₂) :
    ‖H.adjMatrix ℝ‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H.adjMatrix ℝ) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ u : V,
        ((H.adjMatrix ℝ).mulVec x.ofLp u) ^ 2 =
          ∑ v : V, if H.Adj u v then (x.ofLp v) ^ 2 else 0 := by
      intro u
      change (∑ v : V, H.adjMatrix ℝ u v * x.ofLp v) ^ 2 = _
      by_cases hex : ∃ v : V, H.Adj u v
      · obtain ⟨v₀, hv₀⟩ := hex
        have huniq : ∀ v : V, H.Adj u v → v = v₀ := fun v hv ↦ hdeg u v v₀ hv hv₀
        rw [Finset.sum_eq_single v₀
          (fun v _ hne ↦ by simp [SimpleGraph.adjMatrix_apply, mt (huniq v) hne])
          (fun h ↦ absurd (Finset.mem_univ v₀) h)]
        rw [Finset.sum_eq_single v₀
          (fun v _ hne ↦ by simp [mt (huniq v) hne])
          (fun h ↦ absurd (Finset.mem_univ v₀) h)]
        simp [SimpleGraph.adjMatrix_apply, hv₀]
      · push Not at hex
        have h1 : ∑ v : V, H.adjMatrix ℝ u v * x.ofLp v = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by simp [SimpleGraph.adjMatrix_apply, hex v]
        have h2 : ∑ v : V, (if H.Adj u v then (x.ofLp v) ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by simp [hex v]
        rw [h1, h2, zero_pow two_ne_zero]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hexu : ∃ u : V, H.Adj u v
    · obtain ⟨u₀, hu₀⟩ := hexu
      have huniq : ∀ u : V, H.Adj u v → u = u₀ :=
        fun u hu ↦ hdeg v u u₀ hu.symm hu₀.symm
      rw [Finset.sum_eq_single u₀
        (fun u _ hne ↦ by simp [mt (huniq u) hne])
        (fun h ↦ absurd (Finset.mem_univ u₀) h)]
      simp [hu₀]
    · push Not at hexu
      rw [Finset.sum_eq_zero fun u _ ↦ by simp [hexu u]]
      exact sq_nonneg _
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-! ### Spectral Edge Bounds for Centered Inhomogeneous Random Graphs -/

/-- Centered and variance-normalized real symmetric Wigner matrix associated to an inhomogeneous
random graph law `q N` and scaling parameter `scaleVar N`. -/
noncomputable def centeredWignerMatrix (q : ∀ N, Sym2 (Fin N) → unitInterval)
    (scaleVar : ℕ → ℝ) (N : ℕ) (A : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 0
    else ((if A.Adj i j then (1 : ℝ) else 0) - (q N s(i, j) : ℝ)) /
      Real.sqrt ((N : ℝ) * scaleVar N)

/-- Entry formula for `centeredWignerMatrix` with arbitrary `DecidableRel A.Adj`. -/
theorem centeredWignerMatrix_apply (q : ∀ N, Sym2 (Fin N) → unitInterval) (scaleVar : ℕ → ℝ)
    (N : ℕ) (A : SimpleGraph (Fin N)) [DecidableRel A.Adj] (i j : Fin N) :
    centeredWignerMatrix q scaleVar N A i j =
      if i = j then 0
      else ((if A.Adj i j then (1 : ℝ) else 0) - (q N s(i, j) : ℝ)) /
        Real.sqrt ((N : ℝ) * scaleVar N) := by
  classical
  unfold centeredWignerMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

/-- `centeredWignerMatrix` is always real symmetric (Hermitian). -/
theorem isHermitian_centeredWignerMatrix (q : ∀ N, Sym2 (Fin N) → unitInterval)
    (scaleVar : ℕ → ℝ) (N : ℕ) (A : SimpleGraph (Fin N)) :
    (centeredWignerMatrix q scaleVar N A).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, centeredWignerMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, SimpleGraph.adj_comm, Sym2.eq_swap]

private lemma memLp_two_of_bound_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} (hm : Measurable f) {C : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ C) :
    MemLp f 2 P :=
  MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all P hb)

/-- Sharp two-sided spectral edge bound for bounded real symmetric random matrices satisfying the
generalized Wigner conditions, packaged from `ProbabilityTheory.exists_N0_spectral_edge_bound`
under standard Lean axioms. -/
theorem exists_N0_spectral_edge_bound_real {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    (hHerm : ∀ N ω, (H N ω).IsHermitian)
    (hMeas : ∀ N (i j : Fin N), Measurable fun ω ↦ H N ω i j)
    (hIndep : ∀ N,
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ H N ω p.1.1 p.1.2)
        (P N))
    {c₁ c₂ c₃ C : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hMean : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, ∫ ω, H N ω i j ∂(P N) = 0)
    (hRow : ∀ N : ℕ, 1 ≤ N → ∀ i : Fin N,
      |∑ j : Fin N, ∫ ω, (H N ω i j) ^ 2 ∂(P N) - 1| ≤ c₃ / (N : ℝ))
    (hLower : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i ≠ j →
      c₁ / (N : ℝ) ≤ ∫ ω, (H N ω i j) ^ 2 ∂(P N))
    (hUpper : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      ∫ ω, (H N ω i j) ^ 2 ∂(P N) ≤ c₂ / (N : ℝ))
    (hBound : ∀ N : ℕ, 1 ≤ N → ∀ ω (i j : Fin N), |Real.sqrt N * H N ω i j| ≤ C)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      (P N).real {ω | ∃ k : Fin (Fintype.card (Fin N)),
        2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) < |(hHerm N ω).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-D) := by
  let HC : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ := fun N ω ↦ (H N ω).map Complex.ofReal
  have hHermC : ∀ N ω, (HC N ω).IsHermitian := fun N ω ↦ by
    ext i j
    simpa [HC] using congr_arg Complex.ofReal ((hHerm N ω).apply i j)
  have hMeasC : ∀ N (i j : Fin N), Measurable fun ω ↦ HC N ω i j :=
    fun N i j ↦ Complex.continuous_ofReal.measurable.comp (hMeas N i j)
  have hIndepC : ∀ N,
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ HC N ω p.1.1 p.1.2)
        (P N) :=
    fun N ↦ (hIndep N).comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable)
  have hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (HC N) (P N) c₁ c₂ c₃ := by
    intro N hN1
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
    have hnorm_sq : ∀ i j, (fun ω ↦ ‖HC N ω i j‖ ^ 2) = fun ω ↦ (H N ω i j) ^ 2 :=
      fun i j ↦ funext fun ω ↦ by simp [HC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hmem2 : ∀ i j : Fin N, MemLp (fun ω ↦ HC N ω i j) 2 (P N) := by
      intro i j
      refine memLp_two_of_bound_real (hMeasC N i j) (C := C / Real.sqrt N) fun ω ↦ ?_
      have hb := hBound N hN1 ω i j
      rw [abs_mul, abs_of_pos hsqrt_pos] at hb
      simpa [HC, Complex.norm_real, Real.norm_eq_abs] using (le_div_iff₀' hsqrt_pos).mpr hb
    refine (isAsymptoticWignerMatrix_def _ _ _ _ _).mpr
      ⟨hc₁, hc₁₂, hc₃, hHermC N, hMeasC N, hIndepC N, hmem2, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [HC, Matrix.map_apply]
      rw [integral_complex_ofReal, hMean N hN1 i j, Complex.ofReal_zero]
    · intro i
      simp_rw [hnorm_sq i]
      exact hRow N hN1 i
    · intro i j hij
      simp_rw [hnorm_sq i j]
      exact hLower N hN1 i j hij
    · intro i j
      simp_rw [hnorm_sq i j]
      exact hUpper N hN1 i j
  let M : ℝ := max 1 C
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hmom : HasUniformMoments HC P (fun p ↦ M ^ p) := by
    rw [hasUniformMoments_def]
    intro p _
    refine ⟨pow_pos hM_pos p, fun N hN1 i j ↦ ?_⟩
    have hmeas' : Measurable (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * HC N ω i j) :=
      (measurable_const.mul (hMeasC N i j))
    have hb : ∀ ω, ‖((Real.sqrt N : ℝ) : ℂ) * HC N ω i j‖ ≤ M := fun ω ↦ by
      have h1 : ‖((Real.sqrt N : ℝ) : ℂ) * HC N ω i j‖ = |Real.sqrt N * H N ω i j| := by
        simp [HC, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rw [h1]
      exact (hBound N hN1 ω i j).trans (le_max_right 1 C)
    refine ⟨MemLp.of_bound hmeas'.aestronglyMeasurable M (ae_of_all (P N) hb), ?_⟩
    calc ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * HC N ω i j‖ ^ p ∂(P N)
        ≤ ∫ _ : Ω N, M ^ p ∂(P N) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (norm_nonneg _) p)
            (integrable_const _) (ae_of_all _ fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hb ω) p)
      _ = M ^ p := by simp
  obtain ⟨N₀, hN₀⟩ := ProbabilityTheory.exists_N0_spectral_edge_bound hW hmom hε hD
  refine ⟨N₀, fun N hN hN1 ↦ ?_⟩
  have hbd := hN₀ N hN hN1
  have heq : {ω | ∃ k : Fin (Fintype.card (Fin N)),
      2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) < |(hHerm N ω).eigenvalues₀ k|} =
      {ω | ∃ k : Fin (Fintype.card (Fin N)),
        2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) < |((hW N hN1).isHermitian ω).eigenvalues₀ k|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ ?_
    have heig := eigenvalues₀_map_ofReal (hHerm N ω) ((hW N hN1).isHermitian ω)
    rw [congr_fun heig k]
  rwa [heq]

/-- Sharp two-sided spectral edge bound for `centeredWignerMatrix q scaleVar` under
`SimpleGraph.inhomogeneousRandomMeasure (Fin N) (q N)`. -/
theorem exists_N0_spectral_edge_bound_inhomogeneous
    (q : ∀ N, Sym2 (Fin N) → unitInterval) (scaleVar : ℕ → ℝ)
    (hs_pos : ∀ N, 1 ≤ N → 0 < scaleVar N)
    {c₁ c₂ c₃ C : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hC : 0 ≤ C)
    (hBoundScale : ∀ N : ℕ, 1 ≤ N → 1 / Real.sqrt (scaleVar N) ≤ C)
    (hLower : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i ≠ j →
      c₁ ≤ (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / scaleVar N)
    (hUpper : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i ≠ j →
      (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / scaleVar N ≤ c₂)
    (hRow : ∀ N : ℕ, 1 ≤ N → ∀ i : Fin N,
      |(∑ j : Fin N,
          if i = j then 0
          else (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / ((N : ℝ) * scaleVar N)) - 1| ≤
        c₃ / (N : ℝ))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      (SimpleGraph.inhomogeneousRandomMeasure (Fin N) (q N)).real
        {A | ∃ k : Fin (Fintype.card (Fin N)),
          2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
            |(isHermitian_centeredWignerMatrix q scaleVar N A).eigenvalues₀ k|} ≤
        (N : ℝ) ^ (-D) := by
  classical
  let P := fun N ↦ SimpleGraph.inhomogeneousRandomMeasure (Fin N) (q N)
  have hMeas : ∀ N (i j : Fin N),
      Measurable fun A ↦ centeredWignerMatrix q scaleVar N A i j :=
    fun _ _ _ ↦ Measurable.of_discrete
  have hIndep : ∀ N,
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
        fun A ↦ centeredWignerMatrix q scaleVar N A p.1.1 p.1.2) (P N) := by
    intro N
    let gOff : Fin N → Fin N → ℝ → ℝ :=
      fun i j t ↦ (t - (q N s(i, j) : ℝ)) / Real.sqrt ((N : ℝ) * scaleVar N)
    have hbase := iIndepFun_upper_of_inhomogeneousRandomMeasure (q N) gOff
      (fun _ _ ↦ by fun_prop) (fun _ ↦ 0)
    refine hbase.congr fun p ↦ ae_of_all _ fun A ↦ ?_
    dsimp only
    rw [centeredWignerMatrix_apply]
    by_cases hlt : p.1.1 < p.1.2
    · have hne : p.1.1 ≠ p.1.2 := hlt.ne
      rw [ite_eq_left hlt, ite_eq_right hne]
      have hind : ({G : SimpleGraph (Fin N) | s(p.1.1, p.1.2) ∈ G.edgeSet}).indicator
          (fun _ ↦ (1 : ℝ)) A = if A.Adj p.1.1 p.1.2 then 1 else 0 := by
        by_cases hA : A.Adj p.1.1 p.1.2 <;> simp [SimpleGraph.mem_edgeSet, hA]
      rw [hind]
    · have heq : p.1.1 = p.1.2 := le_antisymm p.2 (not_lt.mp hlt)
      rw [ite_eq_right hlt, ite_eq_left heq]
  have hentry_int : ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
      ∫ A, centeredWignerMatrix q scaleVar N A i j ∂(P N) = 0 ∧
        ∫ A, (centeredWignerMatrix q scaleVar N A i j) ^ 2 ∂(P N) =
          if i = j then 0
          else (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / ((N : ℝ) * scaleVar N) := by
    intro N hN1 i j
    by_cases hij : i = j
    · subst hij
      simp [centeredWignerMatrix_apply]
    · have hs_den_pos : 0 < (N : ℝ) * scaleVar N := mul_pos (Nat.cast_pos.mpr hN1) (hs_pos N hN1)
      let E : Set (SimpleGraph (Fin N)) := {G | s(i, j) ∈ G.edgeSet}
      let X : SimpleGraph (Fin N) → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
      let p : ℝ := (q N s(i, j) : ℝ)
      have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
      have hp_edge : (P N).real E = p :=
        SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem (q N) (by simp [hij])
      have hEX : ∫ A, X A ∂(P N) = p := by
        rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, hp_edge]
      have hH_eq : (fun A ↦ centeredWignerMatrix q scaleVar N A i j) =
          fun A ↦ (X A - p) / Real.sqrt ((N : ℝ) * scaleVar N) := by
        ext A
        rw [centeredWignerMatrix_apply, ite_eq_right hij]
        by_cases hA : A.Adj i j <;> simp [X, E, p, SimpleGraph.mem_edgeSet, hA]
      have hmean : ∫ A, centeredWignerMatrix q scaleVar N A i j ∂(P N) = 0 := by
        rw [hH_eq, integral_div, integral_sub Integrable.of_finite (integrable_const p), hEX]
        simp
      have hsq_eq : (fun A ↦ (X A - p) ^ 2) = fun A ↦ (1 - 2 * p) * X A + p ^ 2 := by
        ext A
        by_cases hA : A ∈ E
        · simp only [X, Set.indicator_of_mem hA]; ring
        · simp only [X, Set.indicator_of_notMem hA]; ring
      have hvar : ∫ A, (centeredWignerMatrix q scaleVar N A i j) ^ 2 ∂(P N) =
          p * (1 - p) / ((N : ℝ) * scaleVar N) := by
        have hHsq : (fun A ↦ (centeredWignerMatrix q scaleVar N A i j) ^ 2) =
            fun A ↦ (X A - p) ^ 2 / ((N : ℝ) * scaleVar N) := by
          ext A
          have h1 := congrFun hH_eq A
          rw [h1, div_pow, Real.sq_sqrt hs_den_pos.le]
        rw [hHsq, integral_div, hsq_eq,
          integral_add (Integrable.of_finite.const_mul _) (integrable_const _),
          integral_const_mul, hEX, integral_const, probReal_univ, one_smul]
        ring
      exact ⟨hmean, by rw [ite_eq_right hij]; exact hvar⟩
  refine exists_N0_spectral_edge_bound_real (C := C) (isHermitian_centeredWignerMatrix q scaleVar)
    hMeas hIndep hc₁ hc₁₂ hc₃
    (fun N hN1 i j ↦ (hentry_int N hN1 i j).1)
    (fun N hN1 i ↦ by
      have hrow_eq : ∑ j : Fin N, ∫ A, (centeredWignerMatrix q scaleVar N A i j) ^ 2 ∂(P N) =
          ∑ j : Fin N,
            if i = j then 0
            else (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / ((N : ℝ) * scaleVar N) :=
        Finset.sum_congr rfl fun j _ ↦ (hentry_int N hN1 i j).2
      rw [hrow_eq]
      exact hRow N hN1 i)
    (fun N hN1 i j hij ↦ by
      rw [(hentry_int N hN1 i j).2, ite_eq_right hij]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      rw [show (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / ((N : ℝ) * scaleVar N) =
          ((q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / scaleVar N) / N by ring]
      exact div_le_div_of_nonneg_right (hLower N hN1 i j hij) hN_pos.le)
    (fun N hN1 i j ↦ by
      rw [(hentry_int N hN1 i j).2]
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact (div_nonneg hc₁.le (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_right hc₁₂ (Nat.cast_nonneg _))
      · rw [ite_eq_right hij]
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        rw [show (q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / ((N : ℝ) * scaleVar N) =
            ((q N s(i, j) : ℝ) * (1 - (q N s(i, j) : ℝ)) / scaleVar N) / N by ring]
        exact div_le_div_of_nonneg_right (hUpper N hN1 i j hij) hN_pos.le)
    (fun N hN1 A i j ↦ by
      rw [centeredWignerMatrix_apply]
      by_cases hij : i = j
      · rw [ite_eq_left hij, mul_zero, abs_zero]
        exact hC
      · rw [ite_eq_right hij]
        have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hs_pos' : 0 < scaleVar N := hs_pos N hN1
        have hsqrt_N_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
        have hsqrt_s_pos : 0 < Real.sqrt (scaleVar N) := Real.sqrt_pos.mpr hs_pos'
        rw [Real.sqrt_mul hN_nn]
        have hcancel : Real.sqrt N *
            (((if A.Adj i j then (1 : ℝ) else 0) - (q N s(i, j) : ℝ)) /
              (Real.sqrt N * Real.sqrt (scaleVar N))) =
            ((if A.Adj i j then (1 : ℝ) else 0) - (q N s(i, j) : ℝ)) /
              Real.sqrt (scaleVar N) := by
          field_simp [hsqrt_N_pos.ne', hsqrt_s_pos.ne']
        rw [hcancel, abs_div, abs_of_pos hsqrt_s_pos]
        have hnum : |(if A.Adj i j then (1 : ℝ) else 0) - (q N s(i, j) : ℝ)| ≤ 1 := by
          have hq0 : 0 ≤ (q N s(i, j) : ℝ) := (q N s(i, j)).2.1
          have hq1 : (q N s(i, j) : ℝ) ≤ 1 := (q N s(i, j)).2.2
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        calc |(if A.Adj i j then (1 : ℝ) else 0) - (q N s(i, j) : ℝ)| / Real.sqrt (scaleVar N)
            ≤ 1 / Real.sqrt (scaleVar N) := div_le_div_of_nonneg_right hnum hsqrt_s_pos.le
          _ ≤ C := hBoundScale N hN1)
    hε hD

/-! ### Anti-Concentration Refutation Criterion for Convergence in Distribution -/

/-- If a sequence of real random variables `X n` diverges to `-∞` in probability (for every
threshold `t : ℝ`, `(P n).real {ω | X n ω ≤ t} → 1`), then `X` cannot converge in distribution
to any probability law `(ν, Z)`. -/
theorem not_tendstoInDistribution_of_tendsto_prob_atBot
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ}
    (h_atBot : ∀ t : ℝ, Tendsto (fun n ↦ (P n).real {ω | X n ω ≤ t}) atTop (𝓝 1))
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] (Z : Ω' → ℝ) :
    ¬ TendstoInDistribution X atTop Z P ν := by
  intro htend
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(P n).map (X n), inferInstance⟩
  let μlim : ProbabilityMeasure ℝ := ⟨ν.map Z, inferInstance⟩
  have htend_pm : Tendsto μs atTop (𝓝 μlim) := htend.tendsto
  have hmass_one : ∀ k : ℕ, (μlim : Measure ℝ) (Set.Iic (-(k : ℝ))) = 1 := by
    intro k
    have hclosed : IsClosed (Set.Iic (-(k : ℝ))) := isClosed_Iic
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend_pm hclosed
    have h_meas_eq : ∀ n : ℕ, (μs n : Measure ℝ) (Set.Iic (-(k : ℝ))) =
        ENNReal.ofReal ((P n).real {ω | X n ω ≤ -(k : ℝ)}) := by
      intro n
      calc (μs n : Measure ℝ) (Set.Iic (-(k : ℝ)))
          = (P n) (X n ⁻¹' Set.Iic (-(k : ℝ))) :=
            Measure.map_apply_of_aemeasurable (htend.forall_aemeasurable n) hclosed.measurableSet
        _ = ENNReal.ofReal ((P n).real {ω | X n ω ≤ -(k : ℝ)}) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            rfl
    have h_lim_one :
        Tendsto (fun n ↦ ENNReal.ofReal ((P n).real {ω | X n ω ≤ -(k : ℝ)})) atTop (𝓝 1) := by
      simpa only [ENNReal.ofReal_one, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 1).comp (h_atBot (-(k : ℝ)))
    simp_rw [h_meas_eq] at hport
    rw [h_lim_one.limsup_eq] at hport
    exact le_antisymm prob_le_one hport
  have hiInter : (⋂ k : ℕ, Set.Iic (-(k : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact ⟨k, by linarith⟩
  have hzero : Tendsto (fun k : ℕ ↦ (μlim : Measure ℝ) (Set.Iic (-(k : ℝ)))) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := (μlim : Measure ℝ))
      (s := fun k : ℕ ↦ Set.Iic (-(k : ℝ)))
      (fun k ↦ (isClosed_Iic.measurableSet).nullMeasurableSet)
      (fun i j hij ↦
        Set.Iic_subset_Iic.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hij)))
      ⟨0, measure_ne_top _ _⟩
    simpa [Function.comp_def, hiInter] using ht
  have hone : Tendsto (fun k : ℕ ↦ (μlim : Measure ℝ) (Set.Iic (-(k : ℝ)))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun k ↦ (hmass_one k).symm)
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

end Papers.arxiv_2507_15471
