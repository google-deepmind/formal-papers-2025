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

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Papers.arxiv_2509_00913.ConditionAndSparsity
public import Papers.arxiv_2509_00913.QuantumLinearSolvers

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Generalized Hypercube Superfamily $G_a^m$: Spectrum, Condition Number, and Quantum Advantage

This module formalizes Section V, Figure 5 (`gHCG.png`), Remarks 1–2, Claims 1–2, and the
complete-graph graduation comparison from Table III of Shetty et al., *"Do quantum linear solvers
offer advantage for networks-based system of linear equations?"* (`arXiv:2509.00913v4`).

We define $G_a^m$ directly on `SimpleGraph.uniformHammingGraph m a` and prove its exact Laplacian
spectrum $\{k a \mid 0 \le k \le m\}$ via commuting coordinate-averaging and orthogonal projection
operators, yielding the exact finite condition number $\kappa(L(G_a^m)) = m$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2509_00913.generalizedHypercube`,
  `Papers.arxiv_2509_00913.card_generalizedHypercube_vertex`,
  `Papers.arxiv_2509_00913.systemSize_lapMatrix_generalizedHypercube`,
  `Papers.arxiv_2509_00913.isRegularOfDegree_generalizedHypercube`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_generalizedHypercube`,
  `Papers.arxiv_2509_00913.generalizedHypercubeOneIsoTop`,
  `Papers.arxiv_2509_00913.generalizedHypercubeTwoIsoHypercube`,
  `Papers.arxiv_2509_00913.generalizedHypercube_four_seven_matrixSparsity`:
  definition, regularity, system size $a^m$, Laplacian sparsity $am - m + 1$, complete/hypercube
  identifications, and Figure 5 cell `(4, 7)` verification.
* `Papers.arxiv_2509_00913.coordAvgOp`, `Papers.arxiv_2509_00913.coordProjOp`,
  `Papers.arxiv_2509_00913.toLin'_lapMatrix_generalizedHypercube`,
  `Papers.arxiv_2509_00913.subsetProj`, `Papers.arxiv_2509_00913.sum_subsetProj_eq_one`,
  `Papers.arxiv_2509_00913.toLin'_lapMatrix_mul_subsetProj`,
  `Papers.arxiv_2509_00913.testEigvec`,
  `Papers.arxiv_2509_00913.mem_spectrum_lapMatrix_generalizedHypercube_iff`,
  `Papers.arxiv_2509_00913.nonzeroAbsSpectrum_lapMatrix_generalizedHypercube`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_generalizedHypercube`:
  commuting projector decomposition of $L(G_a^m)$, exact spectrum $\{k a \mid 0 \le k \le m\}$,
  and exact finite condition number $\kappa(L(G_a^m)) = m$.
* `Papers.arxiv_2509_00913.generalizedHypercube_row_hhlRuntimeRatio_tendsto`,
  `Papers.arxiv_2509_00913.generalizedHypercube_row_hasHhlAdvantage`,
  `Papers.arxiv_2509_00913.generalizedHypercube_row_one_hhlRuntimeRatio_lt_one`,
  `Papers.arxiv_2509_00913.generalizedHypercube_row_one_hasNoHhlAdvantage`,
  `Papers.arxiv_2509_00913.generalizedHypercube_row_one_cksOneRuntimeRatio_tendsto`,
  `Papers.arxiv_2509_00913.generalizedHypercube_row_one_dreamQlsRuntimeRatio_tendsto`,
  `Papers.arxiv_2509_00913.generalizedHypercube_col_hhlRuntimeRatio_tendsto`,
  `Papers.arxiv_2509_00913.generalizedHypercube_col_hasHhlAdvantage`:
  Claim 1 (rows $m \ge 2$), the $m = 1$ complete-graph exception and CKS(1)/Dream QLS graduation,
  and Claim 2 (columns $a \ge 2$).

## Source correspondence

* Section V, Figure 5 (`gHCG.png`), Remarks 1–2, Claim 1, Claim 2, and Table III.
-/

public section

namespace Papers.arxiv_2509_00913

/-! ### 1. The Generalized Hypercube $G_a^m$, Sparsity, and Graph Identifications -/

section GeneralizedHypercubeGraph

/-- The generalized hypercube $G_a^m$ on vertex set `Fin m → Fin a` (`a^m` vertices), where two
tuples are adjacent if and only if their Hamming distance is `1`. -/
@[expose, nolint defsWithUnderscore]
def generalizedHypercube (a m : ℕ) : SimpleGraph (Fin m → Fin a) :=
  SimpleGraph.uniformHammingGraph m a

/-- Definitional expansion of `generalizedHypercube` as a `SimpleGraph` structure. -/
theorem generalizedHypercube_def (a m : ℕ) : generalizedHypercube a m =
    { Adj := fun x y ↦ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
      symm := ⟨fun _ _ ⟨i, hne, heq⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (heq j hj).symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩ } :=
  SimpleGraph.uniformHammingGraph_def m a

/-- Identification of `generalizedHypercube a m` with `SimpleGraph.uniformHammingGraph m a`. -/
theorem generalizedHypercube_eq_uniformHammingGraph (a m : ℕ) :
    generalizedHypercube a m = SimpleGraph.uniformHammingGraph m a := rfl

/-- Decidable adjacency instance for `generalizedHypercube a m`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelGeneralizedHypercubeAdj (a m : ℕ) :
    DecidableRel (generalizedHypercube a m).Adj :=
  SimpleGraph.instDecidableRelUniformHammingGraphAdj m a

/-- Adjacency characterization for `generalizedHypercube a m`. -/
@[simp, grind =]
theorem generalizedHypercube_adj {a m : ℕ} {x y : Fin m → Fin a} :
    (generalizedHypercube a m).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j :=
  SimpleGraph.uniformHammingGraph_adj

/-- Adjacency in `generalizedHypercube a m` is equivalent to unit Hamming distance. -/
theorem generalizedHypercube_adj_iff_hammingDist_eq_one {a m : ℕ} {x y : Fin m → Fin a} :
    (generalizedHypercube a m).Adj x y ↔ hammingDist x y = 1 :=
  SimpleGraph.uniformHammingGraph_adj_iff_hammingDist_eq_one

/-- The vertex count of `generalizedHypercube a m` is $N = a^m$. -/
theorem card_generalizedHypercube_vertex (a m : ℕ) :
    Fintype.card (Fin m → Fin a) = a ^ m := by
  simp

/-- The system size of the Laplacian matrix of `generalizedHypercube a m` is $a^m$. -/
theorem systemSize_lapMatrix_generalizedHypercube (a m : ℕ) :
    systemSize ((generalizedHypercube a m).lapMatrix ℝ) = a ^ m := by
  simp [systemSize_eq_card]

/-- Every vertex of `generalizedHypercube a m` has degree `m * (a - 1)`. -/
@[simp]
theorem degree_generalizedHypercube (a m : ℕ) (x : Fin m → Fin a) :
    (generalizedHypercube a m).degree x = m * (a - 1) :=
  (SimpleGraph.degree_uniformHammingGraph x).trans (Nat.mul_comm _ _)

/-- `generalizedHypercube a m` is regular of degree `m * (a - 1)`. -/
theorem isRegularOfDegree_generalizedHypercube (a m : ℕ) :
    (generalizedHypercube a m).IsRegularOfDegree (m * (a - 1)) :=
  fun x ↦ degree_generalizedHypercube a m x

/-- For `2 ≤ a` and `1 ≤ m`, every row of `(generalizedHypercube a m).lapMatrix ℝ` has exactly
`a * m - m + 1` nonzero entries. -/
theorem rowNonzeros_lapMatrix_generalizedHypercube {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m)
    (x : Fin m → Fin a) :
    rowNonzeros ((generalizedHypercube a m).lapMatrix ℝ) x = a * m - m + 1 := by
  classical
  rw [rowNonzeros_def]
  have hdeg_pos : 0 < (generalizedHypercube a m).degree x := by
    rw [degree_generalizedHypercube]
    exact Nat.mul_pos hm (by omega)
  have hfilt :
      Finset.univ.filter (fun y ↦ ((generalizedHypercube a m).lapMatrix ℝ) x y ≠ 0) =
        insert x ((generalizedHypercube a m).neighborFinset x) := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_univ, true_and]
    by_cases hxy : x = y
    · subst hxy
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
        sub_zero, ne_eq, Nat.cast_eq_zero, true_or, iff_true]
      exact hdeg_pos.ne'
    · simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ hxy, SimpleGraph.adjMatrix_apply, zero_sub, neg_ne_zero,
        ne_eq, Ne.symm hxy, false_or]
      split_ifs with hadj
      · simp only [one_ne_zero, not_false_eq_true, true_iff]
        exact generalizedHypercube_adj.mp hadj
      · simp only [not_true_eq_false, false_iff]
        exact fun h ↦ hadj (generalizedHypercube_adj.mpr h)
  rw [hfilt, Finset.card_insert_of_notMem ((generalizedHypercube a m).notMem_neighborFinset_self x),
    SimpleGraph.card_neighborFinset_eq_degree, degree_generalizedHypercube,
    Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm m a]

/-- Exact Laplacian matrix sparsity of `generalizedHypercube a m` for `2 ≤ a` and `1 ≤ m`:
$s(L(G_a^m)) = am - m + 1$. -/
theorem matrixSparsity_lapMatrix_generalizedHypercube {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) :
    matrixSparsity ((generalizedHypercube a m).lapMatrix ℝ) = a * m - m + 1 := by
  let _ : Nonempty (Fin m → Fin a) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  exact matrixSparsity_eq_of_const ((generalizedHypercube a m).lapMatrix ℝ)
    (rowNonzeros_lapMatrix_generalizedHypercube ha hm)

/-- Remark 1: $G_a^1$ is isomorphic to the complete graph $K_a$
(`⊤ : SimpleGraph (Fin a)`). -/
@[expose, nolint defsWithUnderscore] def generalizedHypercubeOneIsoTop (a : ℕ) :
    generalizedHypercube a 1 ≃g (⊤ : SimpleGraph (Fin a)) :=
  SimpleGraph.hammingGraphUniqueIsoTop (Fin 1) (Fin a)

/-- Remark 2: $G_2^m$ is isomorphic to the binary hypercube graph $Q_m$
(`SimpleGraph.hypercubeGraph m`). -/
@[expose, nolint defsWithUnderscore] def generalizedHypercubeTwoIsoHypercube (m : ℕ) :
    generalizedHypercube 2 m ≃g SimpleGraph.hypercubeGraph m :=
  SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph m

/-- Figure 5 (`gHCG.png`) cell `(a = 4, m = 7)` verification: the exact Laplacian sparsity is
`4 * 7 - 7 + 1 = 22` (whereas Figure 5 prints `23`). -/
theorem generalizedHypercube_four_seven_matrixSparsity :
    matrixSparsity ((generalizedHypercube 4 7).lapMatrix ℝ) = 22 := by
  simpa using matrixSparsity_lapMatrix_generalizedHypercube (a := 4) (m := 7)
    (by decide) (by decide)

/-- Explicit inequality witnessing the Figure 5 (`gHCG.png`) `(4, 7)` typo (`22 ≠ 23`). -/
theorem generalizedHypercube_four_seven_matrixSparsity_ne_twentythree :
    matrixSparsity ((generalizedHypercube 4 7).lapMatrix ℝ) ≠ 23 := by
  rw [generalizedHypercube_four_seven_matrixSparsity]
  decide

end GeneralizedHypercubeGraph

/-! ### 2. Commuting Coordinate Projectors, Exact Spectrum, and Condition Number $\kappa = m$ -/

section LaplacianSpectrum

/-- Coordinate-averaging linear operator on `(Fin m → Fin a) → ℝ` along coordinate `r : Fin m`:
$(A_r f)(x) = a^{-1} \sum_{c \in \mathrm{Fin}\,a} f(x[r \mapsto c])$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coordAvgOp (a m : ℕ) (r : Fin m) :
    ((Fin m → Fin a) → ℝ) →ₗ[ℝ] ((Fin m → Fin a) → ℝ) where
  toFun f x := (a : ℝ)⁻¹ * ∑ c : Fin a, f (Function.update x r c)
  map_add' f g := funext fun x ↦ by
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' k f := funext fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- Evaluation formula for `coordAvgOp`. -/
@[simp]
theorem coordAvgOp_apply (a m : ℕ) (r : Fin m) (f : (Fin m → Fin a) → ℝ)
    (x : Fin m → Fin a) :
    coordAvgOp a m r f x = (a : ℝ)⁻¹ * ∑ c : Fin a, f (Function.update x r c) := rfl

/-- Complementary orthogonal coordinate-projection operator $P_r = I - A_r$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coordProjOp (a m : ℕ) (r : Fin m) :
    ((Fin m → Fin a) → ℝ) →ₗ[ℝ] ((Fin m → Fin a) → ℝ) :=
  1 - coordAvgOp a m r

/-- Definitional expansion of `coordProjOp`. -/
theorem coordProjOp_def (a m : ℕ) (r : Fin m) :
    coordProjOp a m r = 1 - coordAvgOp a m r := rfl

/-- Evaluation formula for `coordProjOp`. -/
@[simp]
theorem coordProjOp_apply (a m : ℕ) (r : Fin m) (f : (Fin m → Fin a) → ℝ)
    (x : Fin m → Fin a) :
    coordProjOp a m r f x = f x - (a : ℝ)⁻¹ * ∑ c : Fin a, f (Function.update x r c) := rfl

/-- For `1 ≤ a`, `coordAvgOp a m r` is idempotent. -/
theorem coordAvgOp_mul_self {a m : ℕ} (ha : 1 ≤ a) (r : Fin m) :
    coordAvgOp a m r * coordAvgOp a m r = coordAvgOp a m r := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  change coordAvgOp a m r (coordAvgOp a m r f) x = coordAvgOp a m r f x
  simp only [coordAvgOp_apply, Function.update_idem]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

/-- For `1 ≤ a`, `coordProjOp a m r` is idempotent. -/
theorem coordProjOp_mul_self {a m : ℕ} (ha : 1 ≤ a) (r : Fin m) :
    coordProjOp a m r * coordProjOp a m r = coordProjOp a m r := by
  rw [coordProjOp_def, sub_mul, mul_sub, mul_sub, one_mul, mul_one, coordAvgOp_mul_self ha r]
  abel

/-- For `1 ≤ a`, `coordProjOp a m r` and `coordAvgOp a m r` are orthogonal: $P_r A_r = 0$. -/
theorem coordProjOp_mul_coordAvgOp {a m : ℕ} (ha : 1 ≤ a) (r : Fin m) :
    coordProjOp a m r * coordAvgOp a m r = 0 := by
  rw [coordProjOp_def, sub_mul, one_mul, coordAvgOp_mul_self ha r, sub_self]

/-- For `1 ≤ a`, `coordAvgOp a m r` and `coordProjOp a m r` are orthogonal: $A_r P_r = 0$. -/
theorem coordAvgOp_mul_coordProjOp {a m : ℕ} (ha : 1 ≤ a) (r : Fin m) :
    coordAvgOp a m r * coordProjOp a m r = 0 := by
  rw [coordProjOp_def, mul_sub, mul_one, coordAvgOp_mul_self ha r, sub_self]

/-- Coordinate-averaging operators pairwise commute. -/
theorem commute_coordAvgOp (a m : ℕ) (r s : Fin m) :
    Commute (coordAvgOp a m r) (coordAvgOp a m s) := by
  rcases eq_or_ne r s with rfl | hrs
  · exact Commute.refl _
  · refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
    simp only [mul_apply_eq_comp, coordAvgOp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Function.update_comm hrs]

/-- Coordinate-projection operators pairwise commute. -/
theorem commute_coordProjOp (a m : ℕ) (r s : Fin m) :
    Commute (coordProjOp a m r) (coordProjOp a m s) := by
  rw [coordProjOp_def, coordProjOp_def]
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (commute_coordAvgOp a m r s))

/-- Every `coordProjOp` commutes with every `coordAvgOp`. -/
theorem commute_coordProjOp_coordAvgOp (a m : ℕ) (r s : Fin m) :
    Commute (coordProjOp a m r) (coordAvgOp a m s) := by
  rw [coordProjOp_def]
  exact (Commute.one_left _).sub_left (commute_coordAvgOp a m r s)

private lemma neighborFinset_generalizedHypercube_eq_biUnion (a m : ℕ) (x : Fin m → Fin a) :
    (generalizedHypercube a m).neighborFinset x =
      Finset.univ.biUnion fun r : Fin m ↦
        (Finset.univ.erase (x r)).image (Function.update x r) := by
  refine Finset.ext fun y ↦ ?_
  rw [SimpleGraph.mem_neighborFinset, generalizedHypercube_eq_uniformHammingGraph,
    SimpleGraph.uniformHammingGraph_eq_hammingGraph, SimpleGraph.hammingGraph_eq_piHammingGraph,
    SimpleGraph.piHammingGraph_adj_iff_exists_update]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
    and_true]
  exact ⟨fun ⟨r, c, hc, hy⟩ ↦ ⟨r, c, hc, hy.symm⟩, fun ⟨r, c, hc, hy⟩ ↦ ⟨r, c, hc, hy.symm⟩⟩

private lemma pairwiseDisjoint_update_image (a m : ℕ) (x : Fin m → Fin a) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun r ↦ (Finset.univ.erase (x r)).image (Function.update x r)) := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨c₂, -, h₂⟩ := Finset.mem_image.mp hy₂
  have hval := congrFun h₂ r₁
  simp only [Function.update_self, Function.update_of_ne hne] at hval
  exact (Finset.mem_erase.mp hc₁).1 hval.symm

/-- For `1 ≤ a`, the linear operator of the Laplacian matrix of `generalizedHypercube a m` equals
$a \sum_{r=1}^m P_r$. -/
theorem toLin'_lapMatrix_generalizedHypercube {a m : ℕ} (ha : 1 ≤ a) :
    Matrix.toLin' ((generalizedHypercube a m).lapMatrix ℝ) =
      (a : ℝ) • ∑ r : Fin m, coordProjOp a m r := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [Matrix.toLin'_apply, SimpleGraph.lapMatrix_mulVec_apply',
    neighborFinset_generalizedHypercube_eq_biUnion,
    Finset.sum_biUnion (pairwiseDisjoint_update_image a m x)]
  rw [LinearMap.smul_apply, Pi.smul_apply, LinearMap.sum_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_image (f := fun y ↦ f x - f y)
    (fun c₁ _ c₂ _ h ↦ Function.update_injective x r h)]
  have herase :
      ∑ c ∈ Finset.univ.erase (x r), (f x - f (Function.update x r c)) =
        ∑ c : Fin a, (f x - f (Function.update x r c)) := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun c : Fin a ↦ f x - f (Function.update x r c)) (Finset.mem_univ (x r))
    rw [Function.update_eq_self, sub_self, zero_add] at hadd
    exact hadd
  rw [herase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, coordProjOp_apply, mul_sub, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]

/-- Commuting product projector $P_S = \left(\prod_{r \in S} P_r\right)
\left(\prod_{r \notin S} A_r\right)$ indexed by a coordinate subset $S \subseteq \mathrm{Fin}\,m$.
-/
@[expose, nolint defsWithUnderscore] noncomputable def subsetProj (a m : ℕ) (S : Finset (Fin m)) :
    ((Fin m → Fin a) → ℝ) →ₗ[ℝ] ((Fin m → Fin a) → ℝ) :=
  S.noncommProd (coordProjOp a m) (fun r _ s _ _ ↦ commute_coordProjOp a m r s) *
    Sᶜ.noncommProd (coordAvgOp a m) (fun r _ s _ _ ↦ commute_coordAvgOp a m r s)

/-- Definitional expansion of `subsetProj`. -/
theorem subsetProj_def (a m : ℕ) (S : Finset (Fin m)) :
    subsetProj a m S =
      S.noncommProd (coordProjOp a m) (fun r _ s _ _ ↦ commute_coordProjOp a m r s) *
        Sᶜ.noncommProd (coordAvgOp a m) (fun r _ s _ _ ↦ commute_coordAvgOp a m r s) := rfl

private lemma commute_coordProjOp_subsetProj (a m : ℕ) (r : Fin m) (S : Finset (Fin m)) :
    Commute (coordProjOp a m r) (subsetProj a m S) := by
  rw [subsetProj_def]
  refine Commute.mul_right ?_ ?_
  · exact Finset.noncommProd_commute _ _ _ _ fun s _ ↦ commute_coordProjOp a m r s
  · exact Finset.noncommProd_commute _ _ _ _ fun s _ ↦ commute_coordProjOp_coordAvgOp a m r s

private lemma sum_noncommProd_powerset_eq_one {ι R : Type*} [DecidableEq ι] [Ring R]
    (p q : ι → R)
    (hpq : ∀ i, p i + q i = 1)
    (hpp : ∀ i j, Commute (p i) (p j))
    (hqq : ∀ i j, Commute (q i) (q j))
    (hpq_comm : ∀ i j, Commute (p i) (q j)) :
    ∀ s : Finset ι,
      ∑ t ∈ s.powerset,
        t.noncommProd p (fun i _ j _ _ ↦ hpp i j) *
          (s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) = 1 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff]
    have hp0 : (∅ : Finset ι).noncommProd p (fun i _ j _ _ ↦ hpp i j) = 1 :=
      Finset.noncommProd_empty p (fun i _ j _ _ ↦ hpp i j)
    have hq0 : (∅ : Finset ι).noncommProd q (fun i _ j _ _ ↦ hqq i j) = 1 :=
      Finset.noncommProd_empty q (fun i _ j _ _ ↦ hqq i j)
    rw [hp0, hq0, mul_one]
  | @insert r s hrs ih =>
    rw [Finset.sum_powerset_insert hrs]
    have h1 :
        ∑ t ∈ s.powerset,
          t.noncommProd p (fun i _ j _ _ ↦ hpp i j) *
            (insert r s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) =
          q r * ∑ t ∈ s.powerset,
            t.noncommProd p (fun i _ j _ _ ↦ hpp i j) *
              (s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hrt : r ∉ t := fun hr ↦ hrs (Finset.mem_powerset.mp ht hr)
      have hrs_diff : r ∉ s \ t := fun hr ↦ hrs (Finset.sdiff_subset hr)
      have hdiff : insert r s \ t = insert r (s \ t) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hyt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hyt⟩
        · rintro (rfl | ⟨hy, hyt⟩)
          · exact ⟨Or.inl rfl, hrt⟩
          · exact ⟨Or.inr hy, hyt⟩
      have hcomm : Commute (q r) (t.noncommProd p (fun i _ j _ _ ↦ hpp i j)) :=
        Finset.noncommProd_commute _ _ _ _ fun i _ ↦ (hpq_comm i r).symm
      have hq_ins :
          (insert r s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) =
            q r * (s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) :=
        (Finset.noncommProd_congr hdiff (fun _ _ ↦ rfl) (fun i _ j _ _ ↦ hqq i j)).trans
          (Finset.noncommProd_insert_of_notMem (s \ t) r q
            (fun i _ j _ _ ↦ hqq i j) hrs_diff)
      rw [hq_ins, ← mul_assoc]
      exact (congrArg (· * (s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j)) hcomm.symm.eq).trans
        (mul_assoc _ _ _)
    have h2 :
        ∑ t ∈ s.powerset,
          (insert r t).noncommProd p (fun i _ j _ _ ↦ hpp i j) *
            (insert r s \ insert r t).noncommProd q (fun i _ j _ _ ↦ hqq i j) =
          p r * ∑ t ∈ s.powerset,
            t.noncommProd p (fun i _ j _ _ ↦ hpp i j) *
              (s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hrt : r ∉ t := fun hr ↦ hrs (Finset.mem_powerset.mp ht hr)
      have hdiff : insert r s \ insert r t = s \ t := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hyt⟩
          · exact (hyt (Or.inl rfl)).elim
          · exact ⟨hy, fun h ↦ hyt (Or.inr h)⟩
        · rintro ⟨hy, hyt⟩
          refine ⟨Or.inr hy, ?_⟩
          rintro (rfl | h)
          · exact hrs hy
          · exact hyt h
      have hp_ins :
          (insert r t).noncommProd p (fun i _ j _ _ ↦ hpp i j) =
            p r * t.noncommProd p (fun i _ j _ _ ↦ hpp i j) :=
        Finset.noncommProd_insert_of_notMem t r p (fun i _ j _ _ ↦ hpp i j) hrt
      have hq_diff :
          (insert r s \ insert r t).noncommProd q (fun i _ j _ _ ↦ hqq i j) =
            (s \ t).noncommProd q (fun i _ j _ _ ↦ hqq i j) :=
        Finset.noncommProd_congr hdiff (fun _ _ ↦ rfl) (fun i _ j _ _ ↦ hqq i j)
      rw [hp_ins, hq_diff, mul_assoc]
    rw [h1, h2, ih, mul_one, mul_one, add_comm, hpq r]

/-- Resolution of the identity: the subset projectors `subsetProj a m S` sum to `1`. -/
theorem sum_subsetProj_eq_one (a m : ℕ) :
    ∑ S : Finset (Fin m), subsetProj a m S = 1 := by
  have hsum := sum_noncommProd_powerset_eq_one (coordProjOp a m) (coordAvgOp a m)
    (fun r ↦ by rw [coordProjOp_def, sub_add_cancel])
    (commute_coordProjOp a m)
    (commute_coordAvgOp a m)
    (commute_coordProjOp_coordAvgOp a m)
    Finset.univ
  rw [Finset.powerset_univ] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun S _ ↦ ?_) hsum
  rw [subsetProj_def, Finset.compl_eq_univ_sdiff]

/-- For `1 ≤ a`, the Laplacian operator of `generalizedHypercube a m` commutes with every
`subsetProj a m S`. -/
theorem commute_toLin'_lapMatrix_subsetProj {a m : ℕ} (ha : 1 ≤ a) (S : Finset (Fin m)) :
    Commute (Matrix.toLin' ((generalizedHypercube a m).lapMatrix ℝ)) (subsetProj a m S) := by
  rw [toLin'_lapMatrix_generalizedHypercube ha]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun r _ ↦ ?_) _
  exact commute_coordProjOp_subsetProj a m r S

private lemma coordProjOp_mul_subsetProj_of_mem {a m : ℕ} (ha : 1 ≤ a) {r : Fin m}
    {S : Finset (Fin m)} (hr : r ∈ S) :
    coordProjOp a m r * subsetProj a m S = subsetProj a m S := by
  rw [subsetProj_def, ← mul_assoc]
  rw [← Finset.mul_noncommProd_erase S hr (coordProjOp a m)
    (fun i _ j _ _ ↦ commute_coordProjOp a m i j)]
  rw [← mul_assoc, coordProjOp_mul_self ha r]

private lemma coordProjOp_mul_subsetProj_of_notMem {a m : ℕ} (ha : 1 ≤ a) {r : Fin m}
    {S : Finset (Fin m)} (hr : r ∉ S) :
    coordProjOp a m r * subsetProj a m S = 0 := by
  have hrc : r ∈ Sᶜ := Finset.mem_compl.mpr hr
  have hcomm : Commute (coordProjOp a m r)
      (S.noncommProd (coordProjOp a m) (fun i _ j _ _ ↦ commute_coordProjOp a m i j)) :=
    Finset.noncommProd_commute _ _ _ _ fun i _ ↦ commute_coordProjOp a m r i
  rw [subsetProj_def, ← mul_assoc, hcomm.eq, mul_assoc]
  rw [← Finset.mul_noncommProd_erase Sᶜ hrc (coordAvgOp a m)
    (fun i _ j _ _ ↦ commute_coordAvgOp a m i j)]
  rw [← mul_assoc (coordProjOp a m r), coordProjOp_mul_coordAvgOp ha r, zero_mul, mul_zero]

/-- Eigenprojection identity: $L(G_a^m) P_S = (|S| \cdot a) P_S$ for `1 ≤ a`. -/
theorem toLin'_lapMatrix_mul_subsetProj {a m : ℕ} (ha : 1 ≤ a) (S : Finset (Fin m)) :
    Matrix.toLin' ((generalizedHypercube a m).lapMatrix ℝ) * subsetProj a m S =
      (S.card * a : ℝ) • subsetProj a m S := by
  rw [toLin'_lapMatrix_generalizedHypercube ha, Algebra.smul_mul_assoc, Finset.sum_mul]
  have hsplit :
      ∑ r : Fin m, coordProjOp a m r * subsetProj a m S =
        ∑ r ∈ S, coordProjOp a m r * subsetProj a m S +
          ∑ r ∈ Sᶜ, coordProjOp a m r * subsetProj a m S :=
    (Finset.sum_add_sum_compl S _).symm
  have hS : ∑ r ∈ S, coordProjOp a m r * subsetProj a m S = (S.card : ℝ) • subsetProj a m S := by
    rw [Finset.sum_congr rfl fun r hr ↦ coordProjOp_mul_subsetProj_of_mem ha hr,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hSc : ∑ r ∈ Sᶜ, coordProjOp a m r * subsetProj a m S = 0 :=
    Finset.sum_eq_zero fun r hr ↦ coordProjOp_mul_subsetProj_of_notMem ha (Finset.mem_compl.mp hr)
  rw [hsplit, hS, hSc, add_zero, smul_smul, mul_comm (a : ℝ) (S.card : ℝ)]

/-- Explicit eigenvector of `(generalizedHypercube a m).lapMatrix ℝ` for eigenvalue `k * a`
(`k ≤ m`, `2 ≤ a`): `+1` on coordinate `0`, `-1` on coordinate `1`, and `0` elsewhere on the first
`k` coordinates, and `1` on the remaining coordinates. -/
@[expose, nolint defsWithUnderscore] def testEigvec (a m k : ℕ) (x : Fin m → Fin a) : ℝ :=
  ∏ r : Fin m,
    if r.val < k then
      (if (x r).val = 0 then 1 else if (x r).val = 1 then -1 else 0)
    else 1

private lemma testEigvec_ne_zero {a m k : ℕ} (ha : 2 ≤ a) :
    testEigvec a m k ≠ 0 := by
  intro h0
  let x₀ : Fin m → Fin a := fun _ ↦ ⟨0, by omega⟩
  have hx := congrFun h0 x₀
  have hx_eq : testEigvec a m k x₀ = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp [x₀]
  rw [hx_eq, Pi.zero_apply] at hx
  exact one_ne_zero hx

private lemma coordAvgOp_testEigvec_of_lt {a m k : ℕ} (ha : 2 ≤ a) {s : Fin m}
    (hs : s.val < k) :
    coordAvgOp a m s (testEigvec a m k) = 0 := by
  ext x
  simp only [coordAvgOp_apply, Pi.zero_apply, mul_eq_zero]
  right
  let f : Fin m → Fin a → ℝ := fun r c ↦
    if r.val < k then (if c.val = 0 then 1 else if c.val = 1 then -1 else 0) else 1
  let P : ℝ := ∏ r ∈ Finset.univ.erase s, f r (x r)
  have hterm : ∀ c : Fin a, testEigvec a m k (Function.update x s c) = f s c * P := by
    intro c
    simp only [testEigvec]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp only [Function.update_self, f, P]
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  simp_rw [hterm, ← Finset.sum_mul]
  let c₀ : Fin a := ⟨0, by omega⟩
  let c₁ : Fin a := ⟨1, by omega⟩
  have h01 : c₀ ≠ c₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [c₀, c₁] at hv
  have hsum : ∑ c : Fin a, f s c = 0 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun c : Fin a ↦ f s c) (Finset.mem_univ c₀)
    have hc₁_mem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase c₀) (fun c : Fin a ↦ f s c) hc₁_mem
    have hfc₀ : f s c₀ = 1 := by simp [f, hs, c₀]
    have hfc₁ : f s c₁ = -1 := by simp [f, hs, c₁]
    have hrest : ∑ c ∈ (Finset.univ.erase c₀).erase c₁, f s c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc1 : c ≠ c₁ := (Finset.mem_erase.mp hc).1
      have hc0 : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hv0 : c.val ≠ 0 := fun hv ↦ hc0 (Fin.ext hv)
      have hv1 : c.val ≠ 1 := fun hv ↦ hc1 (Fin.ext hv)
      simp [f, hs, hv0, hv1]
    rw [← h1, ← h2, hfc₀, hfc₁, hrest]
    ring
  rw [hsum, zero_mul]

private lemma coordAvgOp_testEigvec_of_not_lt {a m k : ℕ} (ha : 2 ≤ a) {s : Fin m}
    (hs : ¬ s.val < k) :
    coordAvgOp a m s (testEigvec a m k) = testEigvec a m k := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x
  simp only [coordAvgOp_apply]
  have hconst : ∀ c : Fin a, testEigvec a m k (Function.update x s c) = testEigvec a m k x := by
    intro c
    simp only [testEigvec]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      simp [hs]
    · rw [Function.update_of_ne hrs]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

private lemma card_filter_lt_eq {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun s : Fin m ↦ s.val < k).card = k := by
  refine (Finset.card_bij (fun (s : Fin m) _ ↦ s.val) ?_ ?_ ?_).trans (Finset.card_range k)
  · intro s hs
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  · intro s₁ _ s₂ _ h
    exact Fin.ext h
  · intro b hb
    have hbk : b < k := Finset.mem_range.mp hb
    exact ⟨⟨b, hbk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk⟩, rfl⟩

private lemma toLin'_lapMatrix_testEigvec {a m k : ℕ} (ha : 2 ≤ a) (hk : k ≤ m) :
    Matrix.toLin' ((generalizedHypercube a m).lapMatrix ℝ) (testEigvec a m k) =
      ((k : ℝ) * a) • testEigvec a m k := by
  rw [toLin'_lapMatrix_generalizedHypercube (by omega)]
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  have hsum :
      ∑ r : Fin m, coordProjOp a m r (testEigvec a m k) =
        (k : ℝ) • testEigvec a m k := by
    ext x
    simp only [Finset.sum_apply, coordProjOp_apply, Pi.smul_apply, smul_eq_mul]
    have hterm :
        ∀ r : Fin m,
          testEigvec a m k x - (a : ℝ)⁻¹ * ∑ c : Fin a,
              testEigvec a m k (Function.update x r c) =
            if r.val < k then testEigvec a m k x else 0 := by
      intro r
      change testEigvec a m k x - coordAvgOp a m r (testEigvec a m k) x = _
      by_cases hr : r.val < k
      · rw [coordAvgOp_testEigvec_of_lt ha hr, Pi.zero_apply, sub_zero]
        exact (ite_eq_left_iff.mpr fun h ↦ (h hr).elim).symm
      · rw [coordAvgOp_testEigvec_of_not_lt ha hr, sub_self]
        exact (ite_eq_right_iff.mpr fun h ↦ (hr h).elim).symm
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_lt_eq hk, nsmul_eq_mul]
  rw [hsum, smul_smul, mul_comm (a : ℝ) (k : ℝ)]

private lemma mem_spectrum_matrix_iff_exists_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ v : V → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, eq_comm]

/-- Exact Laplacian spectrum of `generalizedHypercube a m` for `2 ≤ a`:
$\sigma(L(G_a^m)) = \{k a \mid 0 \le k \le m\}$. -/
theorem mem_spectrum_lapMatrix_generalizedHypercube_iff {a m : ℕ} (ha : 2 ≤ a) (μ : ℝ) :
    μ ∈ spectrum ℝ ((generalizedHypercube a m).lapMatrix ℝ) ↔
      ∃ k ≤ m, μ = (k : ℝ) * a := by
  rw [mem_spectrum_matrix_iff_exists_mulVec]
  constructor
  · rintro ⟨v, hv0, hLv⟩
    have hv_sum : ∑ S : Finset (Fin m), subsetProj a m S v = v := by
      have h1 := DFunLike.congr_fun (sum_subsetProj_eq_one a m) v
      simp only [LinearMap.sum_apply, one_apply_eq_self] at h1
      exact h1
    have hex : ∃ S : Finset (Fin m), subsetProj a m S v ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_eq_zero fun S _ ↦ hall S] at hv_sum
      exact hv0 hv_sum.symm
    obtain ⟨S, hSv⟩ := hex
    have hcomm := DFunLike.congr_fun (commute_toLin'_lapMatrix_subsetProj (by omega) S).eq v
    have hmul := DFunLike.congr_fun (toLin'_lapMatrix_mul_subsetProj (by omega) S) v
    simp only [mul_apply_eq_comp, Matrix.toLin'_apply, LinearMap.smul_apply] at hcomm hmul
    rw [hLv, map_smul] at hcomm
    have heq : (S.card * a : ℝ) • subsetProj a m S v = μ • subsetProj a m S v := by
      rw [← hmul, hcomm]
    have hcoeff : (S.card * a : ℝ) = μ := (smul_left_injective ℝ hSv) heq
    exact ⟨S.card, S.card_le_univ.trans_eq (Fintype.card_fin m), hcoeff.symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨testEigvec a m k, testEigvec_ne_zero ha, ?_⟩
    simpa only [Matrix.toLin'_apply] using toLin'_lapMatrix_testEigvec ha hk

/-- Nonzero absolute eigenvalues of `(generalizedHypercube a m).lapMatrix ℝ` for `2 ≤ a`. -/
theorem nonzeroAbsSpectrum_lapMatrix_generalizedHypercube {a : ℕ} (ha : 2 ≤ a) (m : ℕ) :
    nonzeroAbsSpectrum ((generalizedHypercube a m).lapMatrix ℝ) =
      {x | ∃ k, 1 ≤ k ∧ k ≤ m ∧ x = (k : ℝ) * a} := by
  rw [nonzeroAbsSpectrum_def]
  ext x
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  constructor
  · rintro ⟨μ, ⟨hμ, hμ0⟩, rfl⟩
    obtain ⟨k, hk, rfl⟩ := (mem_spectrum_lapMatrix_generalizedHypercube_iff ha μ).mp hμ
    have hk0 : k ≠ 0 := by
      intro h
      subst h
      simp at hμ0
    exact ⟨k, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0), hk,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) ha_pos.le)⟩
  · rintro ⟨k, hk1, hk, rfl⟩
    refine ⟨(k : ℝ) * a, ⟨(mem_spectrum_lapMatrix_generalizedHypercube_iff ha _).mpr
      ⟨k, hk, rfl⟩, mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha_pos.ne'⟩, ?_⟩
    exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) ha_pos.le)

/-- **Exact finite condition number** of the generalized hypercube Laplacian: for `2 ≤ a` and
`1 ≤ m`, $\kappa(L(G_a^m)) = m$. -/
theorem finiteConditionNumber_lapMatrix_generalizedHypercube {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) :
    finiteConditionNumber ((generalizedHypercube a m).lapMatrix ℝ) = m := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hspec := nonzeroAbsSpectrum_lapMatrix_generalizedHypercube ha m
  have hlow_mem : (a : ℝ) ∈ nonzeroAbsSpectrum ((generalizedHypercube a m).lapMatrix ℝ) := by
    rw [hspec]
    exact ⟨1, le_rfl, hm, by simp⟩
  have hhigh_mem : ((m : ℝ) * a) ∈
      nonzeroAbsSpectrum ((generalizedHypercube a m).lapMatrix ℝ) := by
    rw [hspec]
    exact ⟨m, hm, le_rfl, rfl⟩
  have hbounds : ∀ x ∈ nonzeroAbsSpectrum ((generalizedHypercube a m).lapMatrix ℝ),
      (a : ℝ) ≤ x ∧ x ≤ (m : ℝ) * a := by
    intro x hx
    rw [hspec] at hx
    obtain ⟨k, hk1, hkm, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · calc (a : ℝ) = (1 : ℝ) * a := (one_mul _).symm
        _ ≤ (k : ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) ha_pos.le
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) ha_pos.le
  rw [finiteConditionNumber_eq_div_of_bounds hlow_mem hhigh_mem hbounds,
    mul_div_cancel_right₀ _ ha_pos.ne']

/-- Parameter bridge (Section V): $\mathrm{log}_a(\mathcal{N}) = m$ for `2 ≤ a`. -/
theorem logb_systemSize_lapMatrix_generalizedHypercube {a m : ℕ} (ha : 2 ≤ a) :
    Real.logb a (systemSize ((generalizedHypercube a m).lapMatrix ℝ) : ℝ) = m := by
  rw [systemSize_lapMatrix_generalizedHypercube]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast ha), mul_one]

/-- Parameter bridge (Section V): $\kappa(L(G_a^m)) = \mathrm{log}_a(\mathcal{N})$ for `2 ≤ a`,
`1 ≤ m`. -/
theorem finiteConditionNumber_lapMatrix_generalizedHypercube_eq_logb {a m : ℕ}
    (ha : 2 ≤ a) (hm : 1 ≤ m) :
    finiteConditionNumber ((generalizedHypercube a m).lapMatrix ℝ) =
      Real.logb a (systemSize ((generalizedHypercube a m).lapMatrix ℝ) : ℝ) := by
  rw [finiteConditionNumber_lapMatrix_generalizedHypercube ha hm,
    logb_systemSize_lapMatrix_generalizedHypercube ha]

/-- Parameter bridge (Section V): $s(L(G_a^m)) = (a - 1)\,\mathrm{log}_a(\mathcal{N}) + 1$ for
`2 ≤ a`, `1 ≤ m`. -/
theorem matrixSparsity_lapMatrix_generalizedHypercube_eq_logb {a m : ℕ}
    (ha : 2 ≤ a) (hm : 1 ≤ m) :
    (matrixSparsity ((generalizedHypercube a m).lapMatrix ℝ) : ℝ) =
      ((a : ℝ) - 1) * Real.logb a (systemSize ((generalizedHypercube a m).lapMatrix ℝ) : ℝ) +
        1 := by
  rw [matrixSparsity_lapMatrix_generalizedHypercube ha hm,
    logb_systemSize_lapMatrix_generalizedHypercube ha]
  have hm_le : m ≤ a * m := Nat.le_mul_of_pos_left m (by omega)
  rw [Nat.cast_add, Nat.cast_sub hm_le]
  push_cast
  ring

/-- Parameter bridge (Section V): $s(L(G_a^m)) = m \mathcal{N}^{1/m} - m + 1$ for `2 ≤ a`,
`1 ≤ m`. -/
theorem matrixSparsity_lapMatrix_generalizedHypercube_eq_rpow {a m : ℕ}
    (ha : 2 ≤ a) (hm : 1 ≤ m) :
    (matrixSparsity ((generalizedHypercube a m).lapMatrix ℝ) : ℝ) =
      m * (systemSize ((generalizedHypercube a m).lapMatrix ℝ) : ℝ) ^ ((1 : ℝ) / m) - m + 1 := by
  rw [matrixSparsity_lapMatrix_generalizedHypercube ha hm,
    systemSize_lapMatrix_generalizedHypercube]
  have hm_le : m ≤ a * m := Nat.le_mul_of_pos_left m (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_sub hm_le]
  push_cast
  rw [← Real.rpow_natCast (a : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg a),
    mul_one_div_cancel hm_ne, Real.rpow_one]
  ring

end LaplacianSpectrum

/-! ### 3. Claim 1 (Rows $m \ge 2$), the $m = 1$ Exception, and Claim 2 (Columns $a \ge 2$) -/

section AdvantageClaims

private lemma tendsto_rpow_div_log_pow_atTop (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ k)
      Filter.atTop Filter.atTop := by
  have hlo : (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ)) =o[Filter.atTop] fun x ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) Filter.atTop (nhds 0) := by
    refine hlo.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast, Real.rpow_one]
  have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < (Real.log x) ^ k / x := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) k) (zero_lt_one.trans hx)
  have hinv : Filter.Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ k) Filter.atTop Filter.atTop := by
    have hnhds : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) Filter.atTop
        (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, hpos⟩
    refine (tendsto_inv_nhdsGT_zero.comp hnhds).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x _
    simp only [Function.comp_apply, inv_div]
  exact hinv.comp tendsto_natCast_atTop_atTop

private lemma tendsto_exp_mul_div_pow_atTop {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (b * n) / (n : ℝ) ^ k) Filter.atTop Filter.atTop := by
  have hlo : (fun x : ℝ ↦ x ^ k) =o[Filter.atTop] fun x ↦ Real.exp (b * x) :=
    isLittleO_pow_exp_pos_mul_atTop k hb
  have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < x ^ k / Real.exp (b * x) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_pos (pow_pos hx k) (Real.exp_pos _)
  have hnhds : Filter.Tendsto (fun x : ℝ ↦ x ^ k / Real.exp (b * x)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlo.tendsto_div_nhds_zero, hpos⟩
  have hinv : Filter.Tendsto (fun x : ℝ ↦ Real.exp (b * x) / x ^ k)
      Filter.atTop Filter.atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hnhds).congr' ?_
    filter_upwards with x
    simp only [Function.comp_apply, inv_div]
  exact hinv.comp tendsto_natCast_atTop_atTop

/-- **Claim 1** (fixed row `m ≥ 2`, varying `a ≥ 2`): the HHL runtime ratio on
`(generalizedHypercube (a + 2) m).lapMatrix ℝ` diverges to $+\infty$ as $a \to \infty$, with a
polynomial-in-$\mathcal{N}$ lower bound $\Omega(\mathcal{N}^{1/m} / \log^2 \mathcal{N})$. -/
theorem generalizedHypercube_row_hhlRuntimeRatio_tendsto {m : ℕ} (hm : 2 ≤ m) :
    let L := fun a : ℕ ↦ (generalizedHypercube (a + 2) m).lapMatrix ℝ
    Filter.Tendsto
      (fun a : ℕ ↦ hhlRuntimeRatio (systemSize (L a) : ℝ) (matrixSparsity (L a) : ℝ)
        (finiteConditionNumber (L a)))
      Filter.atTop Filter.atTop := by
  intro L
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let c : ℝ := ((m : ℝ) ^ 3 * (m : ℝ) ^ (5 / 2 : ℝ))⁻¹
  have hc : 0 < c := by positivity
  have hbase : Filter.Tendsto
      (fun a : ℕ ↦ c * (((a + 2 : ℕ) : ℝ) / (Real.log ((a + 2 : ℕ) : ℝ)) ^ 2))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_rpow_div_log_pow_atTop 2).comp (Filter.tendsto_add_atTop_nat 2))
  refine Filter.tendsto_atTop_mono' _ ?_ hbase
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp (Real.exp 1) + 1))
  filter_upwards [Filter.eventually_ge_atTop A] with a ha
  let b : ℕ := a + 2
  have hb2 : 2 ≤ b := by omega
  have hbA : Real.exp (Real.exp 1) + 1 ≤ (b : ℝ) := hA b (by omega)
  have hb_exp : Real.exp (Real.exp 1) < (b : ℝ) := by linarith
  have hb_gt1 : (1 : ℝ) < b := lt_trans (by
    have h1 : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
    exact lt_trans h1 (Real.exp_lt_exp.mpr h1)) hb_exp
  have hb_pos : (0 : ℝ) < b := zero_lt_one.trans hb_gt1
  have hlog_b_gt : Real.exp 1 < Real.log (b : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hb_exp
  have hlog_b_pos : 0 < Real.log (b : ℝ) := lt_trans (Real.exp_pos 1) hlog_b_gt
  have hN_eq : (systemSize (L a) : ℝ) = (b : ℝ) ^ m := by
    change (systemSize ((generalizedHypercube b m).lapMatrix ℝ) : ℝ) = (b : ℝ) ^ m
    rw [systemSize_lapMatrix_generalizedHypercube, Nat.cast_pow]
  have hs_eq : (matrixSparsity (L a) : ℝ) = (b : ℝ) * m - m + 1 := by
    dsimp [L, b]; rw [matrixSparsity_lapMatrix_generalizedHypercube hb2 (by omega)]
    have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
    rw [Nat.cast_add, Nat.cast_sub hbm, Nat.cast_mul, Nat.cast_one]
  have hκ_eq : finiteConditionNumber (L a) = (m : ℝ) := by
    dsimp [L, b]; exact finiteConditionNumber_lapMatrix_generalizedHypercube hb2 (by omega)
  change c * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2) ≤
    hhlRuntimeRatio (systemSize (L a) : ℝ) (matrixSparsity (L a) : ℝ) (finiteConditionNumber (L a))
  rw [hN_eq, hs_eq, hκ_eq]
  have hlog_pow : Real.log ((b : ℝ) ^ m) = (m : ℝ) * Real.log (b : ℝ) := by rw [Real.log_pow]
  have hlog_N_gt : Real.exp 1 < Real.log ((b : ℝ) ^ m) := by
    rw [hlog_pow]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact lt_of_lt_of_le hlog_b_gt (le_mul_of_one_le_left hlog_b_pos.le hm1)
  have hloglog_ge : 1 ≤ Real.log (Real.log ((b : ℝ) ^ m)) := by
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) hlog_N_gt).le
  have hs_le : (b : ℝ) * m - m + 1 ≤ (b : ℝ) * m := by
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
  have hs_pos : 0 < (b : ℝ) * m - m + 1 := by
    have hb_real : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
  have hpow_ge : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have hNs : (b : ℝ) / m ≤ (b : ℝ) ^ m / ((b : ℝ) * m - m + 1) := by
    rw [div_le_div_iff₀ hm_pos hs_pos]
    calc (b : ℝ) * ((b : ℝ) * m - m + 1) ≤ (b : ℝ) * ((b : ℝ) * m) :=
          mul_le_mul_of_nonneg_left hs_le hb_pos.le
      _ = (b : ℝ) ^ 2 * m := by ring
      _ ≤ (b : ℝ) ^ m * m := mul_le_mul_of_nonneg_right hpow_ge hm_pos.le
  rw [hhlRuntimeRatio_def]
  have hrew :
      ((b : ℝ) ^ m / Real.log ((b : ℝ) ^ m)) *
          (Real.log (Real.log ((b : ℝ) ^ m)) /
            (Real.log ((b : ℝ) ^ m) * (m : ℝ) ^ (5 / 2 : ℝ) * ((b : ℝ) * m - m + 1))) =
        ((b : ℝ) ^ m / ((b : ℝ) * m - m + 1)) * Real.log (Real.log ((b : ℝ) ^ m)) /
          ((m : ℝ) ^ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
    rw [hlog_pow]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hlog_ne : Real.log (b : ℝ) ≠ 0 := hlog_b_pos.ne'
    have hs_ne : (b : ℝ) * m - m + 1 ≠ 0 := hs_pos.ne'
    have hrpow_ne : (m : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    field_simp
  rw [hrew]
  calc c * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2)
      = ((b : ℝ) / m) * 1 / ((m : ℝ) ^ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
        simp only [c]; field_simp
    _ ≤ ((b : ℝ) ^ m / ((b : ℝ) * m - m + 1)) * Real.log (Real.log ((b : ℝ) ^ m)) /
          ((m : ℝ) ^ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hNs hloglog_ge zero_le_one (div_nonneg (pow_nonneg hb_pos.le m) hs_pos.le)

/-- **Claim 1**: every row `m ≥ 2` of the generalized hypercube superfamily
`a ↦ generalizedHypercube (a + 2) m` is a good graph family (`HasHhlAdvantage`). -/
theorem generalizedHypercube_row_hasHhlAdvantage {m : ℕ} (hm : 2 ≤ m) :
    let L := fun a : ℕ ↦ (generalizedHypercube (a + 2) m).lapMatrix ℝ
    HasHhlAdvantage
      (fun a ↦ (systemSize (L a) : ℝ))
      (fun a ↦ (matrixSparsity (L a) : ℝ))
      (fun a ↦ finiteConditionNumber (L a)) := by
  intro L
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨1 / (2 * (m : ℝ)), by positivity, ?_⟩
  let c : ℝ := ((m : ℝ) ^ 3 * (m : ℝ) ^ (5 / 2 : ℝ))⁻¹
  have hc : 0 < c := by positivity
  have hlo :
      (fun x : ℝ ↦ (Real.log x) ^ ((2 : ℕ) : ℝ)) =o[Filter.atTop] fun x ↦ x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (by norm_num)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ c * (x ^ (1 / 2 : ℝ) / (Real.log x) ^ 2))
      Filter.atTop Filter.atTop := by
    have hz : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) :=
      hlo.tendsto_div_nhds_zero.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x _
        rw [Real.rpow_natCast])
    have hp : ∀ᶠ x : ℝ in Filter.atTop, 0 < (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (pow_pos (Real.log_pos hx) 2) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    refine Filter.Tendsto.const_mul_atTop hc
      ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hp⟩)).congr' ?_)
    filter_upwards with x; simp only [Function.comp_apply, inv_div]
  have hlim_nat := hlim.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)).eventually_ge_atTop
      (Real.exp (Real.exp 1) + 1))
  filter_upwards [Filter.eventually_ge_atTop A, (Filter.tendsto_atTop.mp hlim_nat) 1] with a ha hla
  let b : ℕ := a + 2
  have hb2 : 2 ≤ b := by omega
  have hb_exp : Real.exp (Real.exp 1) < (b : ℝ) := by have := hA a ha; dsimp at this; linarith
  have hb_gt1 : (1 : ℝ) < b := lt_trans (by
    have h1 : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
    exact lt_trans h1 (Real.exp_lt_exp.mpr h1)) hb_exp
  have hb_pos : (0 : ℝ) < b := zero_lt_one.trans hb_gt1
  have hlog_b_gt : Real.exp 1 < Real.log (b : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hb_exp
  have hlog_b_pos : 0 < Real.log (b : ℝ) := lt_trans (Real.exp_pos 1) hlog_b_gt
  have hN_eq : (systemSize (L a) : ℝ) = (b : ℝ) ^ m := by
    change (systemSize ((generalizedHypercube b m).lapMatrix ℝ) : ℝ) = (b : ℝ) ^ m
    rw [systemSize_lapMatrix_generalizedHypercube, Nat.cast_pow]
  have hs_eq : (matrixSparsity (L a) : ℝ) = (b : ℝ) * m - m + 1 := by
    dsimp [L, b]; rw [matrixSparsity_lapMatrix_generalizedHypercube hb2 (by omega)]
    have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
    rw [Nat.cast_add, Nat.cast_sub hbm, Nat.cast_mul, Nat.cast_one]
  have hκ_eq : finiteConditionNumber (L a) = (m : ℝ) := by
    dsimp [L, b]; exact finiteConditionNumber_lapMatrix_generalizedHypercube hb2 (by omega)
  rw [hN_eq, hs_eq, hκ_eq]
  have hpow_rpow : ((b : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) = (b : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_mul hb_pos.le]
    congr 1; have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'; field_simp
  rw [hpow_rpow]
  have hlog_pow : Real.log ((b : ℝ) ^ m) = (m : ℝ) * Real.log (b : ℝ) := by rw [Real.log_pow]
  have hlog_N_gt : Real.exp 1 < Real.log ((b : ℝ) ^ m) := by
    rw [hlog_pow]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact lt_of_lt_of_le hlog_b_gt (le_mul_of_one_le_left hlog_b_pos.le hm1)
  have hloglog_ge : 1 ≤ Real.log (Real.log ((b : ℝ) ^ m)) := by
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hlog_N_gt).le
  have hs_le : (b : ℝ) * m - m + 1 ≤ (b : ℝ) * m := by
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
  have hs_pos : 0 < (b : ℝ) * m - m + 1 := by
    have hb_real : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
  have hNs : (b : ℝ) / m ≤ (b : ℝ) ^ m / ((b : ℝ) * m - m + 1) := by
    rw [div_le_div_iff₀ hm_pos hs_pos]
    calc (b : ℝ) * ((b : ℝ) * m - m + 1) ≤ (b : ℝ) * ((b : ℝ) * m) :=
          mul_le_mul_of_nonneg_left hs_le hb_pos.le
      _ = (b : ℝ) ^ 2 * m := by ring
      _ ≤ (b : ℝ) ^ m * m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) hm_pos.le
  have hratio_ge : c * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2) ≤
      hhlRuntimeRatio ((b : ℝ) ^ m) ((b : ℝ) * m - m + 1) (m : ℝ) := by
    rw [hhlRuntimeRatio_def]
    have hrew :
        ((b : ℝ) ^ m / Real.log ((b : ℝ) ^ m)) *
            (Real.log (Real.log ((b : ℝ) ^ m)) /
              (Real.log ((b : ℝ) ^ m) * (m : ℝ) ^ (5 / 2 : ℝ) * ((b : ℝ) * m - m + 1))) =
          ((b : ℝ) ^ m / ((b : ℝ) * m - m + 1)) * Real.log (Real.log ((b : ℝ) ^ m)) /
            ((m : ℝ) ^ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
      rw [hlog_pow]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hlog_ne : Real.log (b : ℝ) ≠ 0 := hlog_b_pos.ne'
      have hs_ne : (b : ℝ) * m - m + 1 ≠ 0 := hs_pos.ne'
      have hrpow_ne : (m : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp
    rw [hrew]
    calc c * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2)
        = ((b : ℝ) / m) * 1 /
            ((m : ℝ) ^ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
          simp only [c]; field_simp
      _ ≤ ((b : ℝ) ^ m / ((b : ℝ) * m - m + 1)) * Real.log (Real.log ((b : ℝ) ^ m)) /
            ((m : ℝ) ^ 2 * (m : ℝ) ^ (5 / 2 : ℝ) * (Real.log (b : ℝ)) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hNs hloglog_ge zero_le_one
            (div_nonneg (pow_nonneg hb_pos.le m) hs_pos.le)
  have hb_split : (b : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) = (b : ℝ) := by
    rw [← Real.rpow_add hb_pos]; norm_num
  have hla' : 1 ≤ c * ((b : ℝ) ^ (1 / 2 : ℝ) / (Real.log (b : ℝ)) ^ 2) := hla
  have halg : (b : ℝ) ^ (1 / 2 : ℝ) * (c * ((b : ℝ) ^ (1 / 2 : ℝ) / (Real.log (b : ℝ)) ^ 2)) =
      c * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2) := by
    rw [show (b : ℝ) ^ (1 / 2 : ℝ) * (c * ((b : ℝ) ^ (1 / 2 : ℝ) / (Real.log (b : ℝ)) ^ 2)) =
      c * (((b : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ)) / (Real.log (b : ℝ)) ^ 2) by ring,
      hb_split]
  calc (b : ℝ) ^ (1 / 2 : ℝ)
      ≤ (b : ℝ) ^ (1 / 2 : ℝ) * (c * ((b : ℝ) ^ (1 / 2 : ℝ) / (Real.log (b : ℝ)) ^ 2)) :=
        le_mul_of_one_le_right (Real.rpow_pos_of_pos hb_pos _).le hla'
    _ = c * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2) := halg
    _ ≤ hhlRuntimeRatio ((b : ℝ) ^ m) ((b : ℝ) * m - m + 1) (m : ℝ) := hratio_ge

/-- **Row $m = 1$ exception** ($K_a$, Remark 1, Table III): for all
`a : ℕ`, the HHL runtime ratio satisfies `hhlRuntimeRatio a a 1 < 1`. -/
theorem generalizedHypercube_row_one_hhlRuntimeRatio_lt_one (a : ℕ) :
    hhlRuntimeRatio (a : ℝ) (a : ℝ) 1 < 1 := by
  rw [hhlRuntimeRatio_def, Real.one_rpow, mul_one]
  rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
  · have ha_eq : a = 0 := by omega
    simp [ha_eq]
  · simp
  · have ha_gt1 : (1 : ℝ) < a := by exact_mod_cast ha2
    have ha0 : (a : ℝ) ≠ 0 := (zero_lt_one.trans ha_gt1).ne'
    have ht_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
    have ht_ne : Real.log (a : ℝ) ≠ 0 := ht_pos.ne'
    have hrew :
        ((a : ℝ) / Real.log (a : ℝ)) *
            (Real.log (Real.log (a : ℝ)) / (Real.log (a : ℝ) * (a : ℝ))) =
          Real.log (Real.log (a : ℝ)) / (Real.log (a : ℝ)) ^ 2 := by
      field_simp
    rw [hrew, div_lt_one (sq_pos_of_pos ht_pos)]
    by_cases ht1 : 1 ≤ Real.log (a : ℝ)
    · have hlog_le : Real.log (Real.log (a : ℝ)) ≤ Real.log (a : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos ht_pos
      have hsq : Real.log (a : ℝ) ≤ (Real.log (a : ℝ)) ^ 2 := by nlinarith
      linarith
    · push Not at ht1
      have hlog_neg : Real.log (Real.log (a : ℝ)) < 0 := Real.log_neg ht_pos ht1
      exact hlog_neg.trans (sq_pos_of_pos ht_pos)

/-- **Row $m = 1$ exception**: the complete-graph row `a ↦ generalizedHypercube (a + 2) 1` (`m = 1`)
offers no HHL advantage (`HasNoHhlAdvantage`). -/
theorem generalizedHypercube_row_one_hasNoHhlAdvantage :
    let L := fun a : ℕ ↦ (generalizedHypercube (a + 2) 1).lapMatrix ℝ
    HasNoHhlAdvantage
      (fun a ↦ (systemSize (L a) : ℝ))
      (fun a ↦ (matrixSparsity (L a) : ℝ))
      (fun a ↦ finiteConditionNumber (L a)) := by
  intro L
  rw [hasNoHhlAdvantage_iff]
  intro δ hδ
  refine Filter.Eventually.of_forall fun a ↦ ?_
  have hN : (systemSize (L a) : ℝ) = ((a + 2 : ℕ) : ℝ) := by
    change (systemSize ((generalizedHypercube (a + 2) 1).lapMatrix ℝ) : ℝ) = _
    rw [systemSize_lapMatrix_generalizedHypercube, pow_one]
  have hs : (matrixSparsity (L a) : ℝ) = ((a + 2 : ℕ) : ℝ) := by
    dsimp [L]; rw [matrixSparsity_lapMatrix_generalizedHypercube (by omega) (by decide)]
    congr 1; omega
  have hκ : finiteConditionNumber (L a) = 1 := by
    dsimp [L]; rw [finiteConditionNumber_lapMatrix_generalizedHypercube (by omega) (by decide)]
    norm_num
  rw [hN, hs, hκ]
  have hlt1 : hhlRuntimeRatio ((a + 2 : ℕ) : ℝ) ((a + 2 : ℕ) : ℝ) 1 < 1 :=
    generalizedHypercube_row_one_hhlRuntimeRatio_lt_one (a + 2)
  have h1le : (1 : ℝ) ≤ (((a + 2 : ℕ) : ℝ)) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a + 2)) hδ.le
  exact hlt1.trans_le h1le

/-- **Graduation under CKS(1) / AQC(1)** (Table III): for the complete-graph row `m = 1`,
`cksOneRuntimeRatio` on `(generalizedHypercube (a + 2) 1).lapMatrix ℝ` diverges to `atTop` as
`a → ∞`. -/
theorem generalizedHypercube_row_one_cksOneRuntimeRatio_tendsto :
    let L := fun a : ℕ ↦ (generalizedHypercube (a + 2) 1).lapMatrix ℝ
    Filter.Tendsto
      (fun a : ℕ ↦ cksOneRuntimeRatio (systemSize (L a) : ℝ) (matrixSparsity (L a) : ℝ)
        (finiteConditionNumber (L a)))
      Filter.atTop Filter.atTop := by
  intro L
  have hbase : Filter.Tendsto
      (fun a : ℕ ↦ (1 / 2 : ℝ) * (((a + 2 : ℕ) : ℝ) / (Real.log ((a + 2 : ℕ) : ℝ)) ^ 2))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_div_log_pow_atTop 2).comp (Filter.tendsto_add_atTop_nat 2))
  refine Filter.tendsto_atTop_mono' _ ?_ hbase
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)).eventually_ge_atTop
      (Real.exp (Real.exp 1) + 1))
  filter_upwards [Filter.eventually_ge_atTop A] with a ha
  let b : ℕ := a + 2
  have hb_exp : Real.exp (Real.exp 1) < (b : ℝ) := by have := hA a ha; dsimp at this; linarith
  have hb_gt1 : (1 : ℝ) < b := lt_trans (by
    have h1 : (1 : ℝ) < Real.exp 1 := by simp [Real.one_lt_exp_iff]
    exact lt_trans h1 (Real.exp_lt_exp.mpr h1)) hb_exp
  have hb_pos : (0 : ℝ) < b := zero_lt_one.trans hb_gt1
  have hlog_gt : Real.exp 1 < Real.log (b : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hb_exp
  have hlog_gt1 : 1 < Real.log (b : ℝ) := lt_trans (by simp [Real.one_lt_exp_iff]) hlog_gt
  have hlog_pos : 0 < Real.log (b : ℝ) := zero_lt_one.trans hlog_gt1
  have hlog_lt_b : Real.log (b : ℝ) < (b : ℝ) :=
    (Real.log_le_sub_one_of_pos hb_pos).trans_lt (by linarith)
  have hloglog_ge : 1 ≤ Real.log (Real.log (b : ℝ)) := by
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) hlog_gt).le
  have hprod_gt1 : 1 < Real.log (b : ℝ) * (b : ℝ) := by nlinarith
  have hprod_pos : 0 < Real.log (b : ℝ) * (b : ℝ) := zero_lt_one.trans hprod_gt1
  have hlog_prod_pos : 0 < Real.log (Real.log (b : ℝ) * (b : ℝ)) := Real.log_pos hprod_gt1
  have hlog_prod_le : Real.log (Real.log (b : ℝ) * (b : ℝ)) ≤ 2 * Real.log (b : ℝ) := by
    have hle : Real.log (b : ℝ) * (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    calc Real.log (Real.log (b : ℝ) * (b : ℝ))
        ≤ Real.log ((b : ℝ) ^ 2) := Real.log_le_log hprod_pos hle
      _ = 2 * Real.log (b : ℝ) := by rw [Real.log_pow]; norm_num
  have hN : (systemSize (L a) : ℝ) = (b : ℝ) := by
    change (systemSize ((generalizedHypercube b 1).lapMatrix ℝ) : ℝ) = (b : ℝ)
    rw [systemSize_lapMatrix_generalizedHypercube, pow_one]
  have hs : (matrixSparsity (L a) : ℝ) = (b : ℝ) := by
    dsimp [L, b]; rw [matrixSparsity_lapMatrix_generalizedHypercube (by omega) (by decide)]
    congr 1; omega
  have hκ : finiteConditionNumber (L a) = 1 := by
    dsimp [L, b]; rw [finiteConditionNumber_lapMatrix_generalizedHypercube (by omega) (by decide)]
    norm_num
  change (1 / 2 : ℝ) * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2) ≤
    cksOneRuntimeRatio (systemSize (L a) : ℝ) (matrixSparsity (L a) : ℝ)
      (finiteConditionNumber (L a))
  rw [hN, hs, hκ, cksOneRuntimeRatio_def, Real.sqrt_one, one_mul, mul_one]
  have hratio : 1 / (2 * Real.log (b : ℝ)) ≤
      Real.log (Real.log (b : ℝ)) / Real.log (Real.log (b : ℝ) * (b : ℝ)) :=
    calc 1 / (2 * Real.log (b : ℝ))
        ≤ 1 / Real.log (Real.log (b : ℝ) * (b : ℝ)) :=
          one_div_le_one_div_of_le hlog_prod_pos hlog_prod_le
      _ ≤ Real.log (Real.log (b : ℝ)) / Real.log (Real.log (b : ℝ) * (b : ℝ)) :=
          div_le_div_of_nonneg_right hloglog_ge hlog_prod_pos.le
  calc (1 / 2 : ℝ) * ((b : ℝ) / (Real.log (b : ℝ)) ^ 2)
      = ((b : ℝ) / Real.log (b : ℝ)) * (1 / (2 * Real.log (b : ℝ))) := by ring
    _ ≤ ((b : ℝ) / Real.log (b : ℝ)) *
          (Real.log (Real.log (b : ℝ)) / Real.log (Real.log (b : ℝ) * (b : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (div_nonneg hb_pos.le hlog_pos.le)

/-- **Graduation under Dream QLS** (Table III): for the complete-graph row `m = 1`,
`dreamQlsRuntimeRatio` on `(generalizedHypercube (a + 2) 1).lapMatrix ℝ` diverges to `atTop` as
`a → ∞`. -/
theorem generalizedHypercube_row_one_dreamQlsRuntimeRatio_tendsto :
    let L := fun a : ℕ ↦ (generalizedHypercube (a + 2) 1).lapMatrix ℝ
    Filter.Tendsto
      (fun a : ℕ ↦ dreamQlsRuntimeRatio (systemSize (L a) : ℝ) (matrixSparsity (L a) : ℝ)
        (finiteConditionNumber (L a)))
      Filter.atTop Filter.atTop := by
  intro L
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
    simpa [pow_one] using tendsto_rpow_div_log_pow_atTop 1
  have hbase : Filter.Tendsto (fun a : ℕ ↦ ((a + 2 : ℕ) : ℝ) / Real.log ((a + 2 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := h1.comp (Filter.tendsto_add_atTop_nat 2)
  refine Filter.tendsto_atTop_mono (fun a ↦ ?_) hbase
  let b : ℕ := a + 2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb_gt1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 2 ≤ b)
  have hsqrt : 1 ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.mpr hb1
  have hdiv_nonneg : 0 ≤ (b : ℝ) / Real.log (b : ℝ) :=
    div_nonneg (by positivity) (Real.log_pos hb_gt1).le
  have hN : (systemSize (L a) : ℝ) = (b : ℝ) := by
    change (systemSize ((generalizedHypercube b 1).lapMatrix ℝ) : ℝ) = (b : ℝ)
    rw [systemSize_lapMatrix_generalizedHypercube, pow_one]
  have hs : (matrixSparsity (L a) : ℝ) = (b : ℝ) := by
    dsimp [L, b]; rw [matrixSparsity_lapMatrix_generalizedHypercube (by omega) (by decide)]
    congr 1; omega
  have hκ : finiteConditionNumber (L a) = 1 := by
    dsimp [L, b]; rw [finiteConditionNumber_lapMatrix_generalizedHypercube (by omega) (by decide)]
    norm_num
  change (b : ℝ) / Real.log (b : ℝ) ≤
    dreamQlsRuntimeRatio (systemSize (L a) : ℝ) (matrixSparsity (L a) : ℝ)
      (finiteConditionNumber (L a))
  rw [hN, hs, hκ, dreamQlsRuntimeRatio_def, Real.sqrt_one, div_one]
  exact le_mul_of_one_le_right hdiv_nonneg hsqrt

/-- **Claim 2** (fixed column `a ≥ 2`, varying `m ≥ 1`): the HHL runtime ratio on
`(generalizedHypercube a (m + 1)).lapMatrix ℝ` diverges to $+\infty$ as $m \to \infty$. -/
theorem generalizedHypercube_col_hhlRuntimeRatio_tendsto {a : ℕ} (ha : 2 ≤ a) :
    let L := fun m : ℕ ↦ (generalizedHypercube a (m + 1)).lapMatrix ℝ
    Filter.Tendsto
      (fun m : ℕ ↦ hhlRuntimeRatio (systemSize (L m) : ℝ) (matrixSparsity (L m) : ℝ)
        (finiteConditionNumber (L m)))
      Filter.atTop Filter.atTop := by
  intro L
  have ha_gt1 : (1 : ℝ) < a := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < a := zero_lt_one.trans ha_gt1
  let L_a : ℝ := Real.log (a : ℝ)
  have hLa_pos : 0 < L_a := Real.log_pos ha_gt1
  let c : ℝ := (L_a ^ 2 * a)⁻¹
  have hc : 0 < c := by positivity
  have hbase : Filter.Tendsto
      (fun m : ℕ ↦ c * (Real.exp (L_a * ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 6))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_exp_mul_div_pow_atTop hLa_pos 6).comp (Filter.tendsto_add_atTop_nat 1))
  refine Filter.tendsto_atTop_mono' _ ?_ hbase
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).const_mul_atTop
      hLa_pos).eventually_ge_atTop (Real.exp 1 + 1))
  filter_upwards [Filter.eventually_ge_atTop M] with m hm
  let k : ℕ := m + 1
  have hk1 : 1 ≤ k := by omega
  have hk1_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hLa_k_gt : Real.exp 1 < (k : ℝ) * L_a := by
    have := hM m hm; dsimp at this; linarith [mul_comm L_a (k : ℝ)]
  have hN_eq : (systemSize (L m) : ℝ) = (a : ℝ) ^ k := by
    change (systemSize ((generalizedHypercube a k).lapMatrix ℝ) : ℝ) = (a : ℝ) ^ k
    rw [systemSize_lapMatrix_generalizedHypercube, Nat.cast_pow]
  have hs_eq : (matrixSparsity (L m) : ℝ) = (a : ℝ) * k - k + 1 := by
    dsimp [L, k]; rw [matrixSparsity_lapMatrix_generalizedHypercube ha hk1]
    have hak : k ≤ a * k := Nat.le_mul_of_pos_left k (by omega)
    rw [Nat.cast_add, Nat.cast_sub hak, Nat.cast_mul, Nat.cast_one]
  have hκ_eq : finiteConditionNumber (L m) = (k : ℝ) := by
    dsimp [L, k]; exact finiteConditionNumber_lapMatrix_generalizedHypercube ha hk1
  change c * (Real.exp (L_a * (k : ℝ)) / (k : ℝ) ^ 6) ≤
    hhlRuntimeRatio (systemSize (L m) : ℝ) (matrixSparsity (L m) : ℝ) (finiteConditionNumber (L m))
  rw [hN_eq, hs_eq, hκ_eq]
  have hlog_pow : Real.log ((a : ℝ) ^ k) = (k : ℝ) * L_a := by rw [Real.log_pow]
  have hloglog_ge : 1 ≤ Real.log (Real.log ((a : ℝ) ^ k)) := by
    rw [hlog_pow, ← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) hLa_k_gt).le
  have hs_le : (a : ℝ) * k - k + 1 ≤ (a : ℝ) * k := by linarith
  have hs_pos : 0 < (a : ℝ) * k - k + 1 := by
    have ha_real : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have hrpow_le : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (k : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (k : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hk1_real (by norm_num)
  have hden_le :
      (Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1) ≤
        (L_a ^ 2 * a) * (k : ℝ) ^ 6 := by
    rw [hlog_pow]
    calc ((k : ℝ) * L_a) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)
        ≤ ((k : ℝ) * L_a) ^ 2 * (k : ℝ) ^ 3 * ((a : ℝ) * k) := by gcongr
      _ = (L_a ^ 2 * a) * (k : ℝ) ^ 6 := by ring
  have hden_pos : 0 < (Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) *
      ((a : ℝ) * k - k + 1) := by
    rw [hlog_pow]; positivity
  have hexp_eq : (a : ℝ) ^ k = Real.exp (L_a * k) := by
    conv_lhs => rw [← Real.exp_log ha_pos, ← Real.exp_nat_mul, mul_comm]
  have hnum : Real.exp (L_a * k) ≤ (a : ℝ) ^ k * Real.log (Real.log ((a : ℝ) ^ k)) := by
    rw [← hexp_eq]; exact le_mul_of_one_le_right (pow_nonneg ha_pos.le k) hloglog_ge
  rw [hhlRuntimeRatio_def]
  have hrew :
      ((a : ℝ) ^ k / Real.log ((a : ℝ) ^ k)) *
          (Real.log (Real.log ((a : ℝ) ^ k)) /
            (Real.log ((a : ℝ) ^ k) * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1))) =
        (a : ℝ) ^ k * Real.log (Real.log ((a : ℝ) ^ k)) /
          ((Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)) := by
    have hlog_ne : Real.log ((a : ℝ) ^ k) ≠ 0 := by
      rw [hlog_pow]; exact (mul_pos hk_pos hLa_pos).ne'
    have hs_ne : (a : ℝ) * k - k + 1 ≠ 0 := hs_pos.ne'
    have hrpow_ne : (k : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    field_simp
  rw [hrew]
  calc c * (Real.exp (L_a * k) / (k : ℝ) ^ 6)
      = Real.exp (L_a * k) / ((L_a ^ 2 * a) * (k : ℝ) ^ 6) := by simp only [c]; ring
    _ ≤ Real.exp (L_a * k) /
          ((Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le
    _ ≤ (a : ℝ) ^ k * Real.log (Real.log ((a : ℝ) ^ k)) /
          ((Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le

/-- **Claim 2**: every column `a ≥ 2` of the generalized hypercube superfamily
`m ↦ generalizedHypercube a (m + 1)` is a good graph family (`HasHhlAdvantage`). -/
theorem generalizedHypercube_col_hasHhlAdvantage {a : ℕ} (ha : 2 ≤ a) :
    let L := fun m : ℕ ↦ (generalizedHypercube a (m + 1)).lapMatrix ℝ
    HasHhlAdvantage
      (fun m ↦ (systemSize (L m) : ℝ))
      (fun m ↦ (matrixSparsity (L m) : ℝ))
      (fun m ↦ finiteConditionNumber (L m)) := by
  intro L
  refine ⟨1 / 2, by norm_num, ?_⟩
  have ha_gt1 : (1 : ℝ) < a := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < a := zero_lt_one.trans ha_gt1
  let L_a : ℝ := Real.log (a : ℝ)
  have hLa_pos : 0 < L_a := Real.log_pos ha_gt1
  let c : ℝ := (L_a ^ 2 * a)⁻¹
  have hc : 0 < c := by positivity
  have hbase : Filter.Tendsto
      (fun m : ℕ ↦ c * (Real.exp ((L_a / 2) * ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 6))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_exp_mul_div_pow_atTop (half_pos hLa_pos) 6).comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).const_mul_atTop
      hLa_pos).eventually_ge_atTop (Real.exp 1 + 1))
  filter_upwards [Filter.eventually_ge_atTop M, (Filter.tendsto_atTop.mp hbase) 1] with m hm hlim
  let k : ℕ := m + 1
  have hk1 : 1 ≤ k := by omega
  have hk1_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hLa_k_gt : Real.exp 1 < (k : ℝ) * L_a := by
    have := hM m hm; dsimp at this; linarith [mul_comm L_a (k : ℝ)]
  have hN_eq : (systemSize (L m) : ℝ) = (a : ℝ) ^ k := by
    change (systemSize ((generalizedHypercube a k).lapMatrix ℝ) : ℝ) = (a : ℝ) ^ k
    rw [systemSize_lapMatrix_generalizedHypercube, Nat.cast_pow]
  have hs_eq : (matrixSparsity (L m) : ℝ) = (a : ℝ) * k - k + 1 := by
    dsimp [L, k]; rw [matrixSparsity_lapMatrix_generalizedHypercube ha hk1]
    have hak : k ≤ a * k := Nat.le_mul_of_pos_left k (by omega)
    rw [Nat.cast_add, Nat.cast_sub hak, Nat.cast_mul, Nat.cast_one]
  have hκ_eq : finiteConditionNumber (L m) = (k : ℝ) := by
    dsimp [L, k]; exact finiteConditionNumber_lapMatrix_generalizedHypercube ha hk1
  rw [hN_eq, hs_eq, hκ_eq]
  have hlog_pow : Real.log ((a : ℝ) ^ k) = (k : ℝ) * L_a := by rw [Real.log_pow]
  have hloglog_ge : 1 ≤ Real.log (Real.log ((a : ℝ) ^ k)) := by
    rw [hlog_pow, ← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) hLa_k_gt).le
  have hs_le : (a : ℝ) * k - k + 1 ≤ (a : ℝ) * k := by linarith
  have hs_pos : 0 < (a : ℝ) * k - k + 1 := by
    have ha_real : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have hrpow_le : (k : ℝ) ^ (5 / 2 : ℝ) ≤ (k : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (k : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hk1_real (by norm_num)
  have hden_le :
      (Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1) ≤
        (L_a ^ 2 * a) * (k : ℝ) ^ 6 := by
    rw [hlog_pow]
    calc ((k : ℝ) * L_a) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)
        ≤ ((k : ℝ) * L_a) ^ 2 * (k : ℝ) ^ 3 * ((a : ℝ) * k) := by gcongr
      _ = (L_a ^ 2 * a) * (k : ℝ) ^ 6 := by ring
  have hden_pos : 0 < (Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) *
      ((a : ℝ) * k - k + 1) := by
    rw [hlog_pow]; positivity
  have hexp_eq : (a : ℝ) ^ k = Real.exp (L_a * k) := by
    conv_lhs => rw [← Real.exp_log ha_pos, ← Real.exp_nat_mul, mul_comm]
  have hexp_half : ((a : ℝ) ^ k) ^ (1 / 2 : ℝ) = Real.exp ((L_a / 2) * (k : ℝ)) := by
    rw [hexp_eq, ← Real.exp_mul]; congr 1; ring
  have hnum : Real.exp (L_a * k) ≤ (a : ℝ) ^ k * Real.log (Real.log ((a : ℝ) ^ k)) := by
    rw [← hexp_eq]; exact le_mul_of_one_le_right (pow_nonneg ha_pos.le k) hloglog_ge
  have hratio_ge : c * (Real.exp (L_a * k) / (k : ℝ) ^ 6) ≤
      hhlRuntimeRatio ((a : ℝ) ^ k) ((a : ℝ) * k - k + 1) (k : ℝ) := by
    rw [hhlRuntimeRatio_def]
    have hrew :
        ((a : ℝ) ^ k / Real.log ((a : ℝ) ^ k)) *
            (Real.log (Real.log ((a : ℝ) ^ k)) /
              (Real.log ((a : ℝ) ^ k) * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1))) =
          (a : ℝ) ^ k * Real.log (Real.log ((a : ℝ) ^ k)) /
            ((Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)) := by
      have hlog_ne : Real.log ((a : ℝ) ^ k) ≠ 0 := by
        rw [hlog_pow]; exact (mul_pos hk_pos hLa_pos).ne'
      have hs_ne : (a : ℝ) * k - k + 1 ≠ 0 := hs_pos.ne'
      have hrpow_ne : (k : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      field_simp
    rw [hrew]
    calc c * (Real.exp (L_a * k) / (k : ℝ) ^ 6)
        = Real.exp (L_a * k) / ((L_a ^ 2 * a) * (k : ℝ) ^ 6) := by simp only [c]; ring
      _ ≤ Real.exp (L_a * k) /
            ((Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le
      _ ≤ (a : ℝ) ^ k * Real.log (Real.log ((a : ℝ) ^ k)) /
            ((Real.log ((a : ℝ) ^ k)) ^ 2 * (k : ℝ) ^ (5 / 2 : ℝ) * ((a : ℝ) * k - k + 1)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  have hlim' : 1 ≤ c * (Real.exp ((L_a / 2) * (k : ℝ)) / (k : ℝ) ^ 6) := hlim
  have hexp_split : Real.exp ((L_a / 2) * (k : ℝ)) * Real.exp ((L_a / 2) * (k : ℝ)) =
      Real.exp (L_a * (k : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have halg :
      Real.exp ((L_a / 2) * (k : ℝ)) * (c * (Real.exp ((L_a / 2) * (k : ℝ)) / (k : ℝ) ^ 6)) =
        c * (Real.exp (L_a * (k : ℝ)) / (k : ℝ) ^ 6) := by
    rw [show Real.exp ((L_a / 2) * (k : ℝ)) *
        (c * (Real.exp ((L_a / 2) * (k : ℝ)) / (k : ℝ) ^ 6)) =
      c * ((Real.exp ((L_a / 2) * (k : ℝ)) * Real.exp ((L_a / 2) * (k : ℝ))) / (k : ℝ) ^ 6) by
        ring, hexp_split]
  rw [hexp_half]
  calc Real.exp ((L_a / 2) * (k : ℝ))
      ≤ Real.exp ((L_a / 2) * (k : ℝ)) *
          (c * (Real.exp ((L_a / 2) * (k : ℝ)) / (k : ℝ) ^ 6)) :=
        le_mul_of_one_le_right (Real.exp_pos _).le hlim'
    _ = c * (Real.exp (L_a * (k : ℝ)) / (k : ℝ) ^ 6) := halg
    _ ≤ hhlRuntimeRatio ((a : ℝ) ^ k) ((a : ℝ) * k - k + 1) (k : ℝ) := hratio_ge

end AdvantageClaims

end Papers.arxiv_2509_00913

end
