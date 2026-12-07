module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2510_03638.ParametricLP
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Standard-Form Linear Programming Regularity and Density

This module formalizes the standard-form linear programming theory from Appendix E of
Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of Implicit Models:
Rich Equilibria and Test-Time Scaling"* (`arXiv:2510.03638v4`), under standard Lean axioms:

1. **Optimal basis theorem (`exists_optimal_bfs_complementary_dual`)**: every feasible, bounded,
   full-row-rank standard-form LP admits an optimal basic feasible solution together with a
   complementary dual multiplier (`eq:lp-complementary`, `eq:lp-regularity`).
2. **Standard-form LP regularity (`thm_lp_regular`, Theorem E.1)**: global uniqueness of optimal
   primal solutions and local Lipschitz continuity of the standard-form LP solution map on the
   nondegenerate strictly complementary locus `stdLPRegularSet` (`eq:lp-nondegenerate`, `eq:lp-sc`).
3. **Density of regular standard-form LPs (`thm_lp_dense`, Theorem E.2)**: `stdLPRegularSet` is a
   dense subset of `stdLPFeasibleBoundedSet`.
4. **Intended-domain witness (`stdLPWitness`, `stdLPWitness_mem_regularSet`)**: concrete
   nondegenerate 2-variable standard-form LP in `stdLPRegularSet 1 2`.

## Source correspondence

* Appendix E (`sec:app-lp`): `StdLPParam`, `stdLPFeasibleBoundedSet`, `IsStdLPBasis`,
  `IsStdLPPrimalDualOptimal` (`eq:lp-complementary`), `IsStdLPOptimalBFS` (`eq:lp-regularity`),
  `stdLPRegularSet` (`eq:lp-nondegenerate`, `eq:lp-sc`), `exists_optimal_bfs_complementary_dual`,
  `thm_lp_regular` (`thm:lp-regular`), `thm_lp_dense` (`thm:lp-dense`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_03638

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace NNReal Topology

/-! ### 1. Standard-Form LP Carriers and Optimal Basis Theorem -/

section StandardFormLP

/-- Euclidean parameter space for standard-form LP `(A, b, c)` equipped with the `L²` product norm
on `ℝ^{m × n} × ℝ^m × ℝ^n`. -/
abbrev StdLPParam (m n : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin m × Fin n) ×
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))

/-- Extract the constraint matrix `A ∈ ℝ^{m × n}` from a standard-form LP parameter tuple. -/
def stdLPMatrix {m n : ℕ} (x : StdLPParam m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (WithLp.ofLp x).1 (i, j)

/-- Extract the right-hand side `b ∈ ℝ^m` from a standard-form LP parameter tuple. -/
def stdLPRhs {m n : ℕ} (x : StdLPParam m n) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.ofLp (WithLp.ofLp x).2).1

/-- Extract the objective cost `c ∈ ℝ^n` from a standard-form LP parameter tuple. -/
def stdLPCost {m n : ℕ} (x : StdLPParam m n) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.ofLp (WithLp.ofLp x).2).2

/-- Construct a standard-form LP parameter tuple from `(A, b, c)`. -/
def mkStdLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) : StdLPParam m n :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2), WithLp.toLp 2 (b, c))

@[simp] lemma stdLPMatrix_mkStdLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    stdLPMatrix (mkStdLPParam A b c) = A := rfl

@[simp] lemma stdLPRhs_mkStdLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    stdLPRhs (mkStdLPParam A b c) = b := rfl

@[simp] lemma stdLPCost_mkStdLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin n)) :
    stdLPCost (mkStdLPParam A b c) = c := rfl

/-- Domain of feasible, bounded, full-row-rank standard-form LP instances. -/
def stdLPFeasibleBoundedSet (m n : ℕ) : Set (StdLPParam m n) :=
  {x | LinearIndependent ℝ (fun i : Fin m ↦ stdLPMatrix x i) ∧
    (∃ y : Fin n → ℝ, LinearProgramming.IsPrimalFeasible (stdLPMatrix x) (stdLPRhs x) y) ∧
    BddBelow (((stdLPCost x).ofLp ⬝ᵥ ·) ''
      {y : Fin n → ℝ | LinearProgramming.IsPrimalFeasible (stdLPMatrix x) (stdLPRhs x) y})}

/-- A basis `B ⊆ Fin n` of size `m` for `A`: `|B| = m` and the column submatrix `A[:, B]` is
linearly independent. -/
def IsStdLPBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Finset (Fin n)) : Prop :=
  B.card = m ∧ LinearIndependent ℝ (fun j : ↥B ↦ fun i : Fin m ↦ A i j.1)

/-- Primal–dual complementary KKT optimality conditions for a standard-form LP `(A, b, c)`. -/
def IsStdLPPrimalDualOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (y : Fin n → ℝ) (z : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible A b y ∧
    c = Aᵀ *ᵥ z + s ∧ (∀ j : Fin n, 0 ≤ s j) ∧ (∀ j : Fin n, y j * s j = 0)

/-- Optimal basic feasible solution `(y, z, s)` with respect to a basis `B` and complementary dual.
-/
def IsStdLPOptimalBFS {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (B : Finset (Fin n))
    (y : Fin n → ℝ) (z : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  IsStdLPBasis A B ∧ IsStdLPPrimalDualOptimal A b c y z s ∧
    (∀ j ∉ B, y j = 0) ∧ (∀ j ∈ B, s j = 0)

/-- Regular standard-form LP subset: instances admitting a nondegenerate (`y_B > 0`) and strictly
complementary (`s_N > 0`) optimal basic feasible solution `(y, z, s)` with respect to a basis `B`.
-/
def stdLPRegularSet (m n : ℕ) : Set (StdLPParam m n) :=
  {x ∈ stdLPFeasibleBoundedSet m n |
    ∃ (B : Finset (Fin n)) (y : Fin n → ℝ) (z : Fin m → ℝ) (s : Fin n → ℝ),
      IsStdLPOptimalBFS (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) B y z s ∧
        (∀ j ∈ B, 0 < y j) ∧ (∀ j ∉ B, 0 < s j)}

/-- Primal solution map `x ↦ y_*` on standard-form LPs (chosen via `Classical.epsilon` on primal
optimal vectors; uniquely determined on `stdLPRegularSet`). -/
noncomputable def stdLPSolutionMap {m n : ℕ} (x : StdLPParam m n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Classical.epsilon fun y : Fin n → ℝ ↦
    LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) y)

private lemma isStdLPPrimalDualOptimal_isPrimalOptimal {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c y : Fin n → ℝ} {z : Fin m → ℝ}
    {s : Fin n → ℝ} (h : IsStdLPPrimalDualOptimal A b c y z s) :
    LinearProgramming.IsPrimalOptimal A b c y := by
  have hs : s = LinearProgramming.dualSlack A c z := by
    ext j
    have hj := congrFun h.2.1 j
    simp only [Pi.add_apply] at hj
    simp only [LinearProgramming.dualSlack_apply]
    linarith
  have hz : LinearProgramming.IsDualFeasible A c z :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ hs ▸ h.2.2.1 j
  exact LinearProgramming.isPrimalOptimal_of_complementary_slackness h.1 hz fun j ↦ by
    rw [← hs, mul_comm]; exact h.2.2.2 j

/-- Global uniqueness of the primal optimal solution for any nondegenerate strictly complementary
standard-form LP. -/
theorem unique_isPrimalOptimal_of_regular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {B : Finset (Fin n)}
    {y : Fin n → ℝ} {z : Fin m → ℝ} {s : Fin n → ℝ}
    (hbfs : IsStdLPOptimalBFS A b c B y z s) (hsc : ∀ j ∉ B, 0 < s j) :
    LinearProgramming.IsPrimalOptimal A b c y ∧
      ∀ y' : Fin n → ℝ, LinearProgramming.IsPrimalOptimal A b c y' → y' = y := by
  have hopt : LinearProgramming.IsPrimalOptimal A b c y :=
    isStdLPPrimalDualOptimal_isPrimalOptimal hbfs.2.1
  refine ⟨hopt, fun y' hy' ↦ ?_⟩
  have hval : c ⬝ᵥ y' = c ⬝ᵥ y := le_antisymm (hy'.2 y hopt.1) (hopt.2 y' hy'.1)
  have hdot : s ⬝ᵥ y' = 0 := by
    have h1 : s ⬝ᵥ y = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [mul_comm]; exact hbfs.2.1.2.2.2 j
    have h2 : c ⬝ᵥ (y' - y) = s ⬝ᵥ (y' - y) := by
      rw [hbfs.2.1.2.1, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ z), Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_sub, hy'.1.1, hbfs.2.1.1.1, sub_self,
        zero_dotProduct, zero_add]
    have h3 : c ⬝ᵥ (y' - y) = 0 := by rw [dotProduct_sub, hval, sub_self]
    have h4 : s ⬝ᵥ (y' - y) = s ⬝ᵥ y' := by rw [dotProduct_sub, h1, sub_zero]
    linarith
  have hy'_N : ∀ j ∉ B, y' j = 0 := fun j hj ↦ by
    have hterm : s j * y' j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hbfs.2.1.2.2.1 k) (hy'.1.2 k)).mp hdot j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left (hsc j hj).ne'
  have hdiff_B : ∑ j : ↥B, (y' j.1 - y j.1) • (fun i : Fin m ↦ A i j.1) = 0 := by
    ext i
    have hAi : (A *ᵥ (y' - y)) i = 0 := by
      rw [Matrix.mulVec_sub, hy'.1.1, hbfs.2.1.1.1, sub_self]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hcoe : ∑ j : ↥B, (y' j.1 - y j.1) * A i j.1 =
        ∑ j ∈ B, (y' j - y j) * A i j :=
      Finset.sum_coe_sort B fun j ↦ (y' j - y j) * A i j
    rw [hcoe]
    have hsub : ∑ j ∈ B, (y' j - y j) * A i j = ∑ j : Fin n, A i j * (y' j - y j) := by
      rw [← Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by
        rw [hy'_N j hj, hbfs.2.2.1 j hj, sub_self, mul_zero]]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simpa [Matrix.mulVec, dotProduct] using hsub.trans hAi
  have h0 := (Fintype.linearIndependent_iff.mp hbfs.1.2) (fun j : ↥B ↦ y' j.1 - y j.1) hdiff_B
  ext j
  by_cases hj : j ∈ B
  · exact sub_eq_zero.mp (h0 ⟨j, hj⟩)
  · rw [hy'_N j hj, hbfs.2.2.1 j hj]

/-- Carathéodory minimal-support reduction: any feasible, bounded standard-form LP has a primal
optimal solution whose positive support indexes linearly independent columns of `A`. -/
private lemma exists_isPrimalOptimal_linearIndependent_support {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    (hfeas : ∃ y, LinearProgramming.IsPrimalFeasible A b y)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {y | LinearProgramming.IsPrimalFeasible A b y})) :
    ∃ y : Fin n → ℝ, LinearProgramming.IsPrimalOptimal A b c y ∧
      LinearIndependent ℝ (fun j : ↥(Finset.univ.filter fun j : Fin n ↦ 0 < y j) ↦
        fun i : Fin m ↦ A i j.1) := by
  classical
  obtain ⟨y₀, z₀, hy₀, hz₀, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  let supp : (Fin n → ℝ) → Finset (Fin n) := fun y ↦ Finset.univ.filter fun j ↦ 0 < y j
  have hex : ∃ k : ℕ, ∃ y : Fin n → ℝ,
      LinearProgramming.IsPrimalOptimal A b c y ∧ (supp y).card = k :=
    ⟨(supp y₀).card, y₀, hy₀, rfl⟩
  let kMin := Nat.find hex
  obtain ⟨y, hy_opt, hy_card⟩ := Nat.find_spec hex
  refine ⟨y, hy_opt, ?_⟩
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨α, hα_sum, j₀, hj₀_ne⟩ := hdep
  let d : Fin n → ℝ := fun j ↦ if hj : j ∈ supp y then α ⟨j, hj⟩ else 0
  have hex_pos : ∃ d' : Fin n → ℝ, (∀ j ∉ supp y, d' j = 0) ∧ A *ᵥ d' = 0 ∧
      ∃ j ∈ supp y, 0 < d' j := by
    have hAd : A *ᵥ d = 0 := by
      ext i
      have hi := congrFun hα_sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (supp y))
        fun j _ hj ↦ by simp [d, hj]]
      rw [← Finset.sum_coe_sort (supp y) fun j ↦ A i j * d j]
      convert hi using 1
      refine Finset.sum_congr rfl fun j _ ↦ by simp [d, j.2, mul_comm]
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact ⟨-d, fun j hj ↦ by simp [d, hj], by rw [Matrix.mulVec_neg, hAd, neg_zero],
        j₀.1, j₀.2, by simp [d, hlt]⟩
    · exact ⟨d, fun j hj ↦ by simp [d, hj], hAd, j₀.1, j₀.2, by simp [d, hgt]⟩
  obtain ⟨d', hd'_supp, hAd', j₁, hj₁_supp, hd'₁⟩ := hex_pos
  let P : Finset (Fin n) := (supp y).filter fun j ↦ 0 < d' j
  have hP_ne : P.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁_supp, hd'₁⟩⟩
  let t : ℝ := P.inf' hP_ne fun j ↦ y j / d' j
  obtain ⟨jStar, hjStar_P, ht_eq⟩ := Finset.exists_mem_eq_inf' hP_ne fun j ↦ y j / d' j
  have hjStar_supp : jStar ∈ supp y := (Finset.mem_filter.mp hjStar_P).1
  have hd'Star : 0 < d' jStar := (Finset.mem_filter.mp hjStar_P).2
  have hyStar : 0 < y jStar := (Finset.mem_filter.mp hjStar_supp).2
  have ht_pos : 0 < t := by dsimp only [t]; rw [ht_eq]; exact div_pos hyStar hd'Star
  let y' : Fin n → ℝ := y - t • d'
  have hy'_feas : LinearProgramming.IsPrimalFeasible A b y' := by
    refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAd', smul_zero, sub_zero, hy_opt.1.1],
      fun j ↦ ?_⟩
    change 0 ≤ y j - t * d' j
    by_cases hjs : j ∈ supp y
    · by_cases hdj : 0 < d' j
      · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨hjs, hdj⟩
        have hle : t ≤ y j / d' j := Finset.inf'_le (fun k ↦ y k / d' k) hjP
        have := (le_div_iff₀ hdj).mp hle
        linarith
      · have hyj : 0 < y j := (Finset.mem_filter.mp hjs).2
        nlinarith [not_lt.mp hdj]
    · rw [hd'_supp j hjs, mul_zero, sub_zero]; exact hy_opt.1.2 j
  have hcd' : c ⬝ᵥ d' = 0 := by
    have hval_eq : b ⬝ᵥ z₀ = c ⬝ᵥ y :=
      le_antisymm (LinearProgramming.weak_duality hy_opt.1 hz₀.1)
        ((hy_opt.2 y₀ hy₀.1).trans_eq hEq)
    have hcs : ∀ j : Fin n, LinearProgramming.dualSlack A c z₀ j * y j = 0 :=
      (LinearProgramming.complementary_slackness_iff hy_opt.1 hz₀.1).mp hval_eq.symm
    have hs_d' : LinearProgramming.dualSlack A c z₀ ⬝ᵥ d' = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hjs : j ∈ supp y
        · have hyj : 0 < y j := (Finset.mem_filter.mp hjs).2
          have hs0 := (mul_eq_zero.mp (hcs j)).resolve_right hyj.ne'
          rw [hs0, zero_mul]
        · rw [hd'_supp j hjs, mul_zero]
    rw [← LinearProgramming.transpose_mulVec_add_dualSlack A c z₀, add_dotProduct, hs_d', add_zero,
      dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAd', zero_dotProduct]
  have hy'_opt : LinearProgramming.IsPrimalOptimal A b c y' :=
    ⟨hy'_feas, fun x hx ↦ by
      have hcy' : c ⬝ᵥ y' = c ⬝ᵥ y := by
        rw [dotProduct_sub, dotProduct_smul, hcd', smul_zero, sub_zero]
      rw [hcy']; exact hy_opt.2 x hx⟩
  have hsub : supp y' ⊂ supp y := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨jStar, hjStar_supp, ?_⟩
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      change y jStar - t * d' jStar ≤ 0
      dsimp only [t]; rw [ht_eq, div_mul_cancel₀ _ hd'Star.ne', sub_self]
    · intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hnot
      have hy0 : y j = 0 := le_antisymm (not_lt.mp hnot) (hy_opt.1.2 j)
      have hjs : j ∉ supp y := by simp [supp, hy0]
      have : y' j = 0 := by change y j - t * d' j = 0; rw [hy0, hd'_supp j hjs, mul_zero, sub_zero]
      linarith
  have hlt_card : (supp y').card < kMin :=
    calc (supp y').card < (supp y).card := Finset.card_lt_card hsub
      _ = kMin := hy_card
  exact Nat.find_min hex hlt_card ⟨y', hy'_opt, rfl⟩

private lemma finrank_range_toEuclideanLin {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = Matrix.rank M := by
  rw [Matrix.rank]
  let e₁ := (WithLp.linearEquiv 2 ℝ (Fin c → ℝ)).symm
  let e₂ := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have hcomp : M.toEuclideanLin = e₂.toLinearMap.comp (M.mulVecLin.comp e₁.symm.toLinearMap) := by
    ext v i; rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

/-- Any real matrix with linearly independent rows induces a surjective Euclidean linear map. -/
lemma surjective_toEuclideanLin_of_linearIndependent {r c : ℕ}
    {M : Matrix (Fin r) (Fin c) ℝ} (hrows : LinearIndependent ℝ (fun i : Fin r ↦ M i)) :
    Function.Surjective M.toEuclideanLin := by
  have hker : LinearMap.ker Mᵀ.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hsum : ∑ i : Fin r, v i • M i = 0 := by
      ext j; have hj := congrFun (congrArg WithLp.ofLp hv) j
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
    have h0 := (Fintype.linearIndependent_iff.mp hrows) (fun i ↦ v i) hsum
    apply WithLp.ofLp_injective 2; ext i; exact h0 i
  have h1 : Module.finrank ℝ (LinearMap.range Mᵀ.toEuclideanLin) = r := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Mᵀ.toEuclideanLin
    rwa [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hrk
  have hfr : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = r := by
    rw [finrank_range_toEuclideanLin, ← Matrix.rank_transpose, ← finrank_range_toEuclideanLin, h1]
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (by rw [hfr, finrank_euclideanSpace_fin])

/-- Every standard-form LP `(A, b, c) ∈ stdLPFeasibleBoundedSet m n` admits arbitrarily close
regular instances `(A, b', c') ∈ stdLPRegularSet m n` with the same matrix `A`. -/
private lemma exists_close_regular_same_matrix {m n : ℕ} {x : StdLPParam m n}
    (hx : x ∈ stdLPFeasibleBoundedSet m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Finset (Fin n)) (b' : EuclideanSpace ℝ (Fin m)) (c' : EuclideanSpace ℝ (Fin n))
      (y' : Fin n → ℝ) (z' : Fin m → ℝ) (s' : Fin n → ℝ),
      dist b' (stdLPRhs x) < ε ∧ dist c' (stdLPCost x) < ε ∧
      IsStdLPOptimalBFS (stdLPMatrix x) b' c' B y' z' s' ∧
      (∀ j ∈ B, 0 < y' j) ∧ (∀ j ∉ B, 0 < s' j) := by
  classical
  set A := stdLPMatrix x; set b := stdLPRhs x; set c := stdLPCost x
  obtain ⟨hrows, ⟨y₀, hy₀⟩, hbdd⟩ := hx
  obtain ⟨yOpt, zOpt, hyOpt, hzOpt, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨y₀, hy₀⟩ hbdd
  let col : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  let smallSubsets : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ S.card < m
  have hproper : ∀ S ∈ smallSubsets,
      Submodule.span ℝ (col '' (S : Set (Fin n))) ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :=
    fun S hS htop ↦ by
      have hcard : S.card < m := (Finset.mem_filter.mp hS).2
      have hfin : Module.finrank ℝ (Submodule.span ℝ (col '' (S : Set (Fin n)))) ≤ S.card := by
        refine (finrank_span_le_card (R := ℝ) (col '' (S : Set (Fin n)))).trans ?_
        rw [Set.toFinset_image]; exact Finset.card_image_le.trans (by simp)
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin; omega
  have hsurj : Function.Surjective A.toEuclideanLin :=
    surjective_toEuclideanLin_of_linearIndependent hrows
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let R : ℝ := ‖A.toEuclideanLin ones‖ + 1
  have hR_pos : 0 < R := by positivity
  let t₀ : ℝ := ε / (2 * R)
  have ht₀_pos : 0 < t₀ := by positivity
  let yCenter : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 yOpt + t₀ • ones
  let bCenter : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin yCenter
  have hbCenter_dist : dist bCenter b < ε / 2 := by
    rw [dist_eq_norm]
    have hdiff : bCenter - b = t₀ • A.toEuclideanLin ones := by
      have h1 : A.toEuclideanLin (WithLp.toLp 2 yOpt) = b := by
        apply WithLp.ofLp_injective 2; exact hyOpt.1.1
      change A.toEuclideanLin (WithLp.toLp 2 yOpt + t₀ • ones) - b = _
      rw [map_add, map_smul, h1, add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
    dsimp [t₀]
    have hlt : ‖A.toEuclideanLin ones‖ < R := by dsimp [R]; linarith
    calc ε / (2 * R) * ‖A.toEuclideanLin ones‖ < ε / (2 * R) * R := by gcongr
      _ = ε / 2 := by field_simp [hR_pos.ne']
  have hopen : IsOpenMap A.toEuclideanLin.toContinuousLinearMap :=
    A.toEuclideanLin.toContinuousLinearMap.isOpenMap hsurj
  have hnhds : A.toEuclideanLin '' Metric.ball yCenter t₀ ∈ 𝓝 bCenter :=
    (hopen _ Metric.isOpen_ball).mem_nhds ⟨yCenter, Metric.mem_ball_self ht₀_pos, rfl⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨b', hb'_dist, hb'_notMem⟩ := exists_dist_lt_notMem_submodules smallSubsets
    (fun S ↦ Submodule.span ℝ (col '' (S : Set (Fin n)))) hproper bCenter
    (ε := min η (ε / 2)) (lt_min hη_pos (half_pos hε))
  have hb'_close : dist b' b < ε := by
    calc dist b' b ≤ dist b' bCenter + dist bCenter b := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hb'_dist.trans_le (min_le_right _ _)) hbCenter_dist
      _ = ε := add_halves ε
  have hb'_feas : ∃ y : Fin n → ℝ, LinearProgramming.IsPrimalFeasible A b' y := by
    obtain ⟨y, hy_ball, hAy⟩ := hη_sub (hb'_dist.trans_le (min_le_left _ _))
    refine ⟨y.ofLp, congrArg WithLp.ofLp hAy, fun j ↦ ?_⟩
    have hcoord : |y j - yCenter j| < t₀ := by
      have hle : |y j - yCenter j| ≤ ‖y - yCenter‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - yCenter) j
      exact hle.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball)
    have hyc : yCenter j = yOpt j + t₀ := by simp [yCenter, ones]
    have hopt_nn : 0 ≤ yOpt j := hyOpt.1.2 j
    linarith [(abs_lt.mp hcoord).1]
  have hb'_bdd : BddBelow ((c.ofLp ⬝ᵥ ·) '' {y | LinearProgramming.IsPrimalFeasible A b' y}) :=
    ⟨b'.ofLp ⬝ᵥ zOpt, by rintro _ ⟨y, hy, rfl⟩; exact LinearProgramming.weak_duality hy hzOpt.1⟩
  obtain ⟨y', hy'_opt, hli⟩ := exists_isPrimalOptimal_linearIndependent_support hb'_feas hb'_bdd
  let B : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < y' j
  have hB_ge : m ≤ B.card := by
    by_contra hlt
    have hS : B ∈ smallSubsets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩
    apply hb'_notMem B hS
    have hb'_eq : b' = ∑ j ∈ B, y' j • col j := by
      apply WithLp.ofLp_injective 2; ext i
      have hAi := congrFun hy'_opt.1.1 i
      rw [← hAi, Matrix.mulVec, dotProduct,
        ← Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by
          have hy0 : y' j = 0 := le_antisymm (not_lt.mp (by simpa [B] using hj)) (hy'_opt.1.2 j)
          rw [hy0, mul_zero]]
      simp [col, mul_comm]
    rw [hb'_eq]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hB_le : B.card ≤ m := by
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at h
    exact h
  have hB_card : B.card = m := le_antisymm hB_le hB_ge
  obtain ⟨z', hz'_opt, hEq'⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hy'_opt
  let s₀ : Fin n → ℝ := LinearProgramming.dualSlack A c z'
  have hs₀_nn : ∀ j, 0 ≤ s₀ j := fun j ↦ hz'_opt.1.dualSlack_nonneg j
  have hs₀_B : ∀ j ∈ B, s₀ j = 0 := fun j hj ↦ by
    have hcs := (LinearProgramming.complementary_slackness_iff hy'_opt.1 hz'_opt.1).mp hEq'.symm j
    exact (mul_eq_zero.mp hcs).resolve_right (Finset.mem_filter.mp hj).2.ne'
  let δc : ℝ := ε / (2 * (Real.sqrt (n : ℝ) + 1))
  have hδc_pos : 0 < δc := by positivity
  let s' : Fin n → ℝ := fun j ↦ if j ∈ B then 0 else s₀ j + δc
  let c' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Aᵀ *ᵥ z' + s')
  have hc'_close : dist c' c < ε := by
    rw [dist_eq_norm]
    have hsq : ‖c' - c‖ ^ 2 ≤ (n : ℝ) * δc ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      calc ∑ j : Fin n, (c' j - c j) ^ 2
          ≤ ∑ _j : Fin n, δc ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hdiff : c' j - c j = if j ∈ B then 0 else δc := by
              change (Aᵀ *ᵥ z') j + s' j - c j = _
              by_cases hj : j ∈ B
              · have hs0 := hs₀_B j hj
                simp only [s₀, LinearProgramming.dualSlack_apply] at hs0
                simp [s', hj]; linarith
              · simp only [s', s₀, hj, ↓reduceIte, LinearProgramming.dualSlack_apply]; ring
            rw [hdiff]
            split_ifs
            · rw [zero_pow two_ne_zero]; exact sq_nonneg δc
            · exact le_rfl
        _ = (n : ℝ) * δc ^ 2 := by simp
    have hle : ‖c' - c‖ ≤ Real.sqrt (n : ℝ) * δc := by
      have : (Real.sqrt (n : ℝ) * δc) ^ 2 = (n : ℝ) * δc ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hnn : 0 ≤ Real.sqrt (n : ℝ) * δc := mul_nonneg (Real.sqrt_nonneg _) hδc_pos.le
      nlinarith [norm_nonneg (c' - c)]
    have hlt1 : Real.sqrt (n : ℝ) * δc < (Real.sqrt (n : ℝ) + 1) * δc := by nlinarith
    have hlt2 : (Real.sqrt (n : ℝ) + 1) * δc = ε / 2 := by
      dsimp [δc]; field_simp [(by positivity : (0 : ℝ) < Real.sqrt (n : ℝ) + 1).ne']
    linarith
  refine ⟨B, b', c', y', z', s', hb'_close, hc'_close, ⟨⟨hB_card, hli⟩,
    ⟨hy'_opt.1, rfl, fun j ↦ by
      dsimp [s']; split_ifs
      · exact le_rfl
      · linarith [hs₀_nn j],
    fun j ↦ by
      by_cases hj : j ∈ B
      · simp [s', hj]
      · have hy0 : y' j = 0 := le_antisymm (not_lt.mp (by simpa [B] using hj)) (hy'_opt.1.2 j)
        rw [hy0, zero_mul]⟩,
    fun j hj ↦ le_antisymm (not_lt.mp (by simpa [B] using hj)) (hy'_opt.1.2 j),
    fun j hj ↦ by simp [s', hj]⟩,
    fun j hj ↦ (Finset.mem_filter.mp hj).2,
    fun j hj ↦ by simp only [s', hj, ↓reduceIte]; linarith [hs₀_nn j]⟩

/-- Any square matrix over `ℝ` with linearly independent columns has unit determinant. -/
lemma isUnit_det_of_linearIndependent_cols {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (h : LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin k ↦ M i j)) : IsUnit M.det := by
  refine (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
  intro v₁ v₂ hv
  have hsum : ∑ j : Fin k, (v₁ j - v₂ j) • (fun i : Fin k ↦ M i j) = 0 := by
    ext i; have hsub : (M *ᵥ (v₁ - v₂)) i = 0 := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, congrFun hv i, sub_self]
    rw [Matrix.mulVec, dotProduct] at hsub
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hsub]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h0 := (Fintype.linearIndependent_iff.mp h) (fun j ↦ v₁ j - v₂ j) hsum
  ext j; exact sub_eq_zero.mp (h0 j)

/-- Existence of an optimal basic feasible solution with a complementary dual for every feasible,
bounded, full-row-rank standard-form LP. -/
theorem exists_optimal_bfs_complementary_dual {m n : ℕ} {x : StdLPParam m n}
    (hx : x ∈ stdLPFeasibleBoundedSet m n) :
    ∃ (B : Finset (Fin n)) (y : Fin n → ℝ) (z : Fin m → ℝ) (s : Fin n → ℝ),
      IsStdLPOptimalBFS (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) B y z s := by
  classical
  have hseq : ∀ k : ℕ, ∃ (B : Finset (Fin n)) (b' : EuclideanSpace ℝ (Fin m))
      (c' : EuclideanSpace ℝ (Fin n)) (y' : Fin n → ℝ) (z' : Fin m → ℝ) (s' : Fin n → ℝ),
      dist b' (stdLPRhs x) < (1 : ℝ) / (k + 1) ∧ dist c' (stdLPCost x) < (1 : ℝ) / (k + 1) ∧
      IsStdLPOptimalBFS (stdLPMatrix x) b' c' B y' z' s' := fun k ↦ by
    obtain ⟨B, b', c', y', z', s', hb, hc, hbfs, -, -⟩ :=
      exists_close_regular_same_matrix hx (by positivity : (0 : ℝ) < 1 / (k + 1))
    exact ⟨B, b', c', y', z', s', hb, hc, hbfs⟩
  choose Bk bk ck yk zk sk hbk hck hbfsk using hseq
  obtain ⟨B, hB_inf⟩ := Finite.exists_infinite_fiber Bk
  have hB_freq : ∀ N : ℕ, ∃ k ≥ N, Bk k = B := fun N ↦ by
    by_contra h; push Not at h
    have hsub : Bk ⁻¹' {B} ⊆ ↑(Finset.range N) := fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_of_not_ge fun hge ↦ h k hge hk
    exact Set.infinite_coe_iff.mp hB_inf ((Finset.range N).finite_toSet.subset hsub)
  obtain ⟨k₀, -, hk₀⟩ := hB_freq 0
  have hbasis : IsStdLPBasis (stdLPMatrix x) B := hk₀ ▸ (hbfsk k₀).1
  let eB : Fin m ≃ ↥B := (B.equivFin.trans (finCongr hbasis.1)).symm
  let AB : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i l ↦ stdLPMatrix x i (eB l).1
  have hAB_unit : IsUnit AB.det :=
    isUnit_det_of_linearIndependent_cols (hbasis.2.comp eB eB.injective)
  let invB : Matrix (Fin m) (Fin m) ℝ := AB⁻¹
  let y : Fin n → ℝ := fun j ↦
    if hj : j ∈ B then (invB *ᵥ (stdLPRhs x).ofLp) (eB.symm ⟨j, hj⟩) else 0
  let cB : Fin m → ℝ := fun l ↦ (stdLPCost x) (eB l).1
  let z : Fin m → ℝ := ABᵀ⁻¹ *ᵥ cB
  let s : Fin n → ℝ := LinearProgramming.dualSlack (stdLPMatrix x) (stdLPCost x) z
  have hy_eq : ∀ k, Bk k = B → ∀ l : Fin m,
      yk k (eB l).1 = (invB *ᵥ (bk k).ofLp) l := fun k hk l ↦ by
    have hAk : AB *ᵥ (fun l' : Fin m ↦ yk k (eB l').1) = (bk k).ofLp := by
      ext i
      rw [← congrFun (hbfsk k).2.1.1.1 i, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by
        rw [(hbfsk k).2.2.1 j (hk.symm ▸ hj), mul_zero]]
      exact sum_equiv_finset eB (fun j ↦ stdLPMatrix x i j * yk k j)
    have hmul : invB *ᵥ (bk k).ofLp = fun l' : Fin m ↦ yk k (eB l').1 := by
      rw [← hAk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul AB hAB_unit, Matrix.one_mulVec]
    exact (congrFun hmul l).symm
  have hz_eq : ∀ k, Bk k = B → zk k = ABᵀ⁻¹ *ᵥ (fun l : Fin m ↦ (ck k) (eB l).1) := fun k hk ↦ by
    have hAz : ABᵀ *ᵥ zk k = fun l : Fin m ↦ (ck k) (eB l).1 := by
      ext l; have h1 := congrFun (hbfsk k).2.1.2.1 (eB l).1
      simp only [Pi.add_apply, (hbfsk k).2.2.2 (eB l).1 (hk.symm ▸ (eB l).2), add_zero] at h1
      simpa [AB, Matrix.mulVec, dotProduct] using h1.symm
    have hdetT : IsUnit ABᵀ.det := by rwa [Matrix.det_transpose]
    rw [← hAz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul ABᵀ hdetT, Matrix.one_mulVec]
  have hlim_nn : ∀ {E : Type} [PseudoMetricSpace E] (f : E → ℝ) (u : ℕ → E) (u₀ : E),
      Continuous f → (∀ k, dist (u k) u₀ < (1 : ℝ) / (k + 1)) →
      (∀ k, Bk k = B → 0 ≤ f (u k)) → 0 ≤ f u₀ := by
    intro E _ f u u₀ hf hu hnn
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (-f u₀) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    obtain ⟨k, hkN, hkB⟩ := hB_freq N
    have hdist : dist (u k) u₀ < δ := (hu k).trans (by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
      have h1 : (1 : ℝ) < δ * (N : ℝ) := (inv_lt_iff_one_lt_mul₀' hδ_pos).mp hN
      have h2 : (N : ℝ) ≤ k := by exact_mod_cast hkN
      nlinarith)
    have hneg := hδ hdist
    rw [Real.dist_eq, abs_lt] at hneg
    linarith [hnn k hkB]
  have hy_nn : ∀ j : Fin n, 0 ≤ y j := fun j ↦ by
    by_cases hj : j ∈ B
    · rw [show y j = (invB *ᵥ (stdLPRhs x).ofLp) (eB.symm ⟨j, hj⟩) by simp [y, hj]]
      exact hlim_nn (fun b' : EuclideanSpace ℝ (Fin m) ↦ (invB *ᵥ b'.ofLp) (eB.symm ⟨j, hj⟩))
        bk (stdLPRhs x)
        ((PiLp.continuous_apply 2 _ _).comp invB.toEuclideanLin.toContinuousLinearMap.continuous)
        hbk fun k hkB ↦ by
          have hnn := (hbfsk k).2.1.1.2 (eB (eB.symm ⟨j, hj⟩)).1
          rwa [hy_eq k hkB] at hnn
    · simp [y, hj]
  have hs_nn : ∀ j : Fin n, 0 ≤ s j := fun j ↦ by
    let evalS : EuclideanSpace ℝ (Fin n) → ℝ := fun c' ↦
      c' j - ((stdLPMatrix x)ᵀ *ᵥ (ABᵀ⁻¹ *ᵥ fun l : Fin m ↦ c' (eB l).1)) j
    have hcont : Continuous evalS := by
      have h2 : Continuous (fun c' : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (fun l : Fin m ↦ c' (eB l).1) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :=
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun l ↦ PiLp.continuous_apply 2 _ (eB l).1)
      refine (PiLp.continuous_apply 2 _ j).sub ?_
      convert (PiLp.continuous_apply 2 _ j).comp
        (((stdLPMatrix x)ᵀ * ABᵀ⁻¹).toEuclideanLin.toContinuousLinearMap.continuous.comp h2) using 1
      funext c'; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    exact hlim_nn evalS ck (stdLPCost x) hcont hck fun k hkB ↦ by
      have h1 := congrFun (hbfsk k).2.1.2.1 j
      rw [hz_eq k hkB] at h1; simp only [Pi.add_apply] at h1
      have hsk_eq : evalS (ck k) = sk k j := by dsimp [evalS]; linarith
      rw [hsk_eq]; exact (hbfsk k).2.1.2.2.1 j
  have hAy : stdLPMatrix x *ᵥ y = (stdLPRhs x).ofLp := by
    ext i
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by
      simp [y, hj]]
    rw [← sum_equiv_finset eB (fun j ↦ stdLPMatrix x i j * y j)]
    have heq : ∑ l : Fin m, stdLPMatrix x i (eB l).1 * y (eB l).1 =
        (AB *ᵥ (invB *ᵥ (stdLPRhs x).ofLp)) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [AB, y, (eB l).2]
    rw [heq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AB hAB_unit, Matrix.one_mulVec]
  have hs_B : ∀ j ∈ B, s j = 0 := fun j hj ↦ by
    have hdetT : IsUnit ABᵀ.det := by rwa [Matrix.det_transpose]
    have hAz : ABᵀ *ᵥ z = cB := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv ABᵀ hdetT, Matrix.one_mulVec]
    have hl := congrFun hAz (eB.symm ⟨j, hj⟩)
    simp only [s, LinearProgramming.dualSlack_apply]
    have heq : ((stdLPMatrix x)ᵀ *ᵥ z) j = (ABᵀ *ᵥ z) (eB.symm ⟨j, hj⟩) := by
      simp [AB, Matrix.mulVec, dotProduct]
    rw [heq, hl]; simp [cB]
  exact ⟨B, y, z, s, hbasis, ⟨⟨hAy, hy_nn⟩, by simp [s], hs_nn, fun j ↦ by
    by_cases hj : j ∈ B
    · rw [hs_B j hj, mul_zero]
    · simp [y, hj]⟩, fun j hj ↦ by simp [y, hj], hs_B⟩

/-! ### 2. Standard-Form LP Regularity and Density (Theorems E.1 and E.2) -/

private def stdLPConstraint (m n : ℕ) (i : Fin (m + n))
    (p : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hi : i.val < m then ∑ j : Fin n, p.1 (⟨i.val, hi⟩, j) * p.2 j
  else -p.2 ⟨i.val - m, by omega⟩

private lemma stdLPConstraint_eq_inner_lt {m n : ℕ} (i : Fin (m + n)) (hi : i.val < m) :
    stdLPConstraint m n i = fun p ↦
      ⟪(WithLp.toLp 2 fun j : Fin n ↦ p.1 ((⟨i.val, hi⟩ : Fin m), j)), p.2⟫_ℝ := by
  funext p; simp [stdLPConstraint, hi, PiLp.inner_apply, mul_comm]

private lemma stdLPConstraint_eq_inner_ge {m n : ℕ} (i : Fin (m + n)) (hi : ¬ i.val < m) :
    stdLPConstraint m n i = fun p ↦
      ⟪(WithLp.toLp 2 fun j : Fin n ↦
        if j = ⟨i.val - m, by omega⟩ then (-1 : ℝ) else 0), p.2⟫_ℝ := by
  funext p; simp only [stdLPConstraint, hi, ↓reduceDIte, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real]
  rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma contDiff_stdLPConstraint (m n : ℕ) (i : Fin (m + n)) :
    ContDiff ℝ 2 (stdLPConstraint m n i) := by
  by_cases hi : i.val < m
  · rw [stdLPConstraint_eq_inner_lt i hi]; exact contDiff_inner_fst (contDiff_rowProj _)
  · rw [stdLPConstraint_eq_inner_ge i hi]; exact contDiff_inner_fst contDiff_const

private lemma nlpGradY_stdLPConstraint_lt {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin (m + n)) (hi : i.val < m) :
    nlpGradY (stdLPConstraint m n i) w y =
      WithLp.toLp 2 (fun j : Fin n ↦ w ((⟨i.val, hi⟩ : Fin m), j)) := by
  rw [stdLPConstraint_eq_inner_lt i hi]; exact nlpGradY_inner_fst (contDiff_rowProj _) w y

private lemma nlpGradY_stdLPConstraint_ge {m n : ℕ}
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin (m + n)) (hi : ¬ i.val < m) :
    nlpGradY (stdLPConstraint m n i) w y =
      WithLp.toLp 2 (fun j : Fin n ↦ if j = ⟨i.val - m, by omega⟩ then (-1 : ℝ) else 0) := by
  rw [stdLPConstraint_eq_inner_ge i hi]; exact nlpGradY_inner_fst contDiff_const w y


private def stdLPToTheta {m n : ℕ} (x : StdLPParam m n) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m × Fin n) ×
      EuclideanSpace ℝ (Fin (m + n)) :=
  (stdLPCost x, (WithLp.ofLp x).1,
    WithLp.toLp 2 fun i ↦ if hi : i.val < m then (stdLPRhs x) ⟨i.val, hi⟩ else 0)

private lemma dist_stdLPToTheta_le {m n : ℕ} (x₁ x₂ : StdLPParam m n) :
    dist (stdLPToTheta x₁) (stdLPToTheta x₂) ≤ dist x₁ x₂ := by
  have hA : dist (stdLPToTheta x₁).2.1 (stdLPToTheta x₂).2.1 ≤ dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_ofLp_fst_le (x₁ - x₂)
  have hbc : ‖(WithLp.ofLp (x₁ - x₂)).2‖ ≤ ‖x₁ - x₂‖ := norm_ofLp_snd_le (x₁ - x₂)
  have hc : dist (stdLPToTheta x₁).1 (stdLPToTheta x₂).1 ≤ dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_ofLp_snd_le (WithLp.ofLp (x₁ - x₂)).2).trans hbc
  have hb : dist (stdLPToTheta x₁).2.2 (stdLPToTheta x₂).2.2 ≤ dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : ‖(stdLPToTheta x₁).2.2 - (stdLPToTheta x₂).2.2‖ = ‖stdLPRhs x₁ - stdLPRhs x₂‖ := by
      have hsq : ‖(stdLPToTheta x₁).2.2 - (stdLPToTheta x₂).2.2‖ ^ 2 =
          ‖stdLPRhs x₁ - stdLPRhs x₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
          Fin.sum_univ_add]
        have hzero : ∑ k : Fin n, ((stdLPToTheta x₁).2.2 (Fin.natAdd m k) -
            (stdLPToTheta x₂).2.2 (Fin.natAdd m k)) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [stdLPToTheta]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [stdLPToTheta, i.isLt]
      nlinarith [norm_nonneg ((stdLPToTheta x₁).2.2 - (stdLPToTheta x₂).2.2),
        norm_nonneg (stdLPRhs x₁ - stdLPRhs x₂)]
    rw [heq]
    exact (norm_ofLp_fst_le (WithLp.ofLp (x₁ - x₂)).2).trans hbc
  exact max_le hc (max_le hA hb)

private lemma sum_smul_nlpGradY_stdLPConstraint {m n : ℕ} (x : StdLPParam m n)
    (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin (m + n))) (j : Fin n) :
    (∑ i : Fin (m + n),
      lam i • nlpGradY (stdLPConstraint m n i) (stdLPToTheta x).2.1 y) j =
      ((stdLPMatrix x)ᵀ *ᵥ fun i ↦ lam (Fin.castAdd n i)) j - lam (Fin.natAdd m j) := by
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_add]
  have h1 : ∑ i : Fin m, (lam (Fin.castAdd n i) •
      nlpGradY (stdLPConstraint m n (Fin.castAdd n i)) (stdLPToTheta x).2.1 y).ofLp j =
      ((stdLPMatrix x)ᵀ *ᵥ fun i ↦ lam (Fin.castAdd n i)) j := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nlpGradY_stdLPConstraint_lt _ _ (Fin.castAdd n i) i.isLt]
    simp [stdLPToTheta, stdLPMatrix, mul_comm]
  have h2 : ∑ k : Fin n, (lam (Fin.natAdd m k) •
      nlpGradY (stdLPConstraint m n (Fin.natAdd m k)) (stdLPToTheta x).2.1 y).ofLp j =
      -lam (Fin.natAdd m j) := by
    rw [Finset.sum_eq_single j]
    · rw [nlpGradY_stdLPConstraint_ge _ _ (Fin.natAdd m j) (by simp)]; simp
    · intro k _ hkj
      rw [nlpGradY_stdLPConstraint_ge _ _ (Fin.natAdd m k) (by simp)]
      have : j ≠ k := hkj.symm; simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, h2]; ring

private lemma isNLPKKTPoint_of_stdLP {m n : ℕ} {x : StdLPParam m n}
    {y : Fin n → ℝ} {z : Fin m → ℝ} {s : Fin n → ℝ}
    (hpd : IsStdLPPrimalDualOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) y z s) :
    IsNLPKKTPoint m (fun _ ↦ 0) (stdLPConstraint m n)
      (stdLPToTheta x).1 (stdLPToTheta x).2.1 (stdLPToTheta x).2.2
      (WithLp.toLp 2 y)
      (WithLp.toLp 2 fun i : Fin (m + n) ↦
        if hi : i.val < m then -z ⟨i.val, hi⟩ else s ⟨i.val - m, by omega⟩) := by
  let lam : EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 fun i ↦
    if hi : i.val < m then -z ⟨i.val, hi⟩ else s ⟨i.val - m, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; ext j
    rw [nlpGradY_zero, add_zero]
    change (stdLPCost x) j + (∑ i : Fin (m + n),
        lam i • nlpGradY (stdLPConstraint m n i) (stdLPToTheta x).2.1 (WithLp.toLp 2 y)) j = 0
    rw [sum_smul_nlpGradY_stdLPConstraint]
    have hl1 : (fun i : Fin m ↦ lam (Fin.castAdd n i)) = -z := by ext i; simp [lam, i.isLt]
    have hl2 : lam (Fin.natAdd m j) = s j := by simp [lam]
    rw [hl1, Matrix.mulVec_neg, Pi.neg_apply, hl2]
    have hc := congrFun hpd.2.1 j
    simp only [Pi.add_apply] at hc
    change (stdLPCost x) j = ((stdLPMatrix x)ᵀ *ᵥ z) j + s j at hc
    linarith
  · intro i hi
    simp only [stdLPConstraint, stdLPToTheta, hi, ↓reduceDIte]
    simpa [stdLPMatrix, Matrix.mulVec, dotProduct] using congrFun hpd.1.1 ⟨i.val, hi⟩
  · intro i hir
    have hnot : ¬ i.val < m := not_lt_of_ge hir
    simp only [stdLPConstraint, stdLPToTheta, hnot, ↓reduceDIte, sub_zero]
    exact ⟨by linarith [hpd.1.2 ⟨i.val - m, by omega⟩],
      hpd.2.2.1 ⟨i.val - m, by omega⟩,
      by linarith [hpd.2.2.2 ⟨i.val - m, by omega⟩]⟩

private lemma isStdLPPrimalDualOptimal_of_isNLPKKTPoint {m n : ℕ} {x : StdLPParam m n}
    {y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin (m + n))}
    (hk : IsNLPKKTPoint m (fun _ ↦ 0) (stdLPConstraint m n)
      (stdLPToTheta x).1 (stdLPToTheta x).2.1 (stdLPToTheta x).2.2 y lam) :
    IsStdLPPrimalDualOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x)
      y.ofLp (fun i ↦ -lam (Fin.castAdd n i)) (fun j ↦ lam (Fin.natAdd m j)) := by
  let z : Fin m → ℝ := fun i ↦ -lam (Fin.castAdd n i)
  let s : Fin n → ℝ := fun j ↦ lam (Fin.natAdd m j)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i
    simpa [stdLPConstraint, stdLPToTheta, i.isLt, stdLPMatrix, Matrix.mulVec, dotProduct] using
      hk.2.1 (Fin.castAdd n i) i.isLt
  · intro j
    have h1 := (hk.2.2 (Fin.natAdd m j) (by simp)).1
    simp only [stdLPConstraint, stdLPToTheta, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right m j.val),
      ↓reduceDIte, Nat.add_sub_cancel_left] at h1
    linarith
  · ext j
    have hst := congrFun (congrArg WithLp.ofLp hk.1) j
    rw [nlpGradY_zero, add_zero] at hst
    change (stdLPCost x) j + (∑ i : Fin (m + n),
        lam i • nlpGradY (stdLPConstraint m n i) (stdLPToTheta x).2.1 y) j = 0 at hst
    rw [sum_smul_nlpGradY_stdLPConstraint] at hst
    have hl1 : (fun i : Fin m ↦ lam (Fin.castAdd n i)) = -z := by ext i; simp [z]
    rw [hl1, Matrix.mulVec_neg, Pi.neg_apply] at hst
    change (stdLPCost x) j = ((stdLPMatrix x)ᵀ *ᵥ z) j + s j
    dsimp only [s]; linarith
  · intro j; exact (hk.2.2 (Fin.natAdd m j) (by simp)).2.1
  · intro j
    have hcs := (hk.2.2 (Fin.natAdd m j) (by simp)).2.2
    simp only [stdLPConstraint, stdLPToTheta, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right m j.val),
      ↓reduceDIte, Nat.add_sub_cancel_left, sub_zero] at hcs
    linarith

private lemma stdLP_active_sets {m n : ℕ} {xBar : StdLPParam m n}
    {B : Finset (Fin n)} {yBar : Fin n → ℝ} {zBar : Fin m → ℝ} {sBar : Fin n → ℝ}
    (hbfs : IsStdLPOptimalBFS (stdLPMatrix xBar) (stdLPRhs xBar) (stdLPCost xBar) B yBar zBar sBar)
    (hnd : ∀ j ∈ B, 0 < yBar j) (hsc : ∀ j ∉ B, 0 < sBar j) :
    let wBar := (stdLPToTheta xBar).2.1
    let uBar := (stdLPToTheta xBar).2.2
    let yBarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 yBar
    let lamBar : EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 fun i ↦
      if hi : i.val < m then -zBar ⟨i.val, hi⟩ else sBar ⟨i.val - m, by omega⟩
    nlpActiveI2 m (stdLPConstraint m n) wBar uBar yBarE lamBar = ∅ ∧
    (∀ i : Fin m, Fin.castAdd n i ∈ nlpActiveI1 m (stdLPConstraint m n) wBar uBar yBarE lamBar) ∧
    (∀ j : Fin n, Fin.natAdd m j ∈ nlpActiveI1 m (stdLPConstraint m n) wBar uBar yBarE lamBar ↔
      j ∉ B) := by
  classical
  dsimp only
  set wBar := (stdLPToTheta xBar).2.1
  set uBar := (stdLPToTheta xBar).2.2
  set yBarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 yBar
  set lamBar : EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 fun i ↦
    if hi : i.val < m then -zBar ⟨i.val, hi⟩ else sBar ⟨i.val - m, by omega⟩
  refine ⟨?_, fun i ↦ by simp [i.isLt], fun j ↦ ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi2
    simp only [mem_nlpActiveI2_iff] at hi2
    have hnot : ¬ i.val < m := not_lt_of_ge hi2.1
    let j : Fin n := ⟨i.val - m, by omega⟩
    have hy0 : yBar j = 0 := by
      simpa [stdLPConstraint, uBar, stdLPToTheta, yBarE, hnot, j] using hi2.2.1
    have hs0 : sBar j = 0 := by simpa [lamBar, hnot, j] using hi2.2.2
    by_cases hj : j ∈ B
    · exact (hnd j hj).ne' hy0
    · exact (hsc j hj).ne' hs0
  · simp only [mem_nlpActiveI1_iff, Fin.val_natAdd,
      not_lt.mpr (Nat.le_add_right m j.val), false_or, Nat.le_add_right, true_and,
      stdLPConstraint, uBar, stdLPToTheta, lamBar, yBarE, ↓reduceDIte, Nat.add_sub_cancel_left,
      neg_eq_zero]
    exact ⟨fun ⟨hy0, _⟩ hjB ↦ (hnd j hjB).ne' hy0, fun hjN ↦ ⟨hbfs.2.2.1 j hjN, hsc j hjN⟩⟩

private lemma stdLP_licq_and_sosc {m n : ℕ} {xBar : StdLPParam m n}
    {B : Finset (Fin n)} {yBar : Fin n → ℝ} {zBar : Fin m → ℝ} {sBar : Fin n → ℝ}
    (hbfs : IsStdLPOptimalBFS (stdLPMatrix xBar) (stdLPRhs xBar) (stdLPCost xBar) B yBar zBar sBar)
    (hnd : ∀ j ∈ B, 0 < yBar j) (hsc : ∀ j ∉ B, 0 < sBar j) :
    let wBar := (stdLPToTheta xBar).2.1
    let uBar := (stdLPToTheta xBar).2.2
    let yBarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 yBar
    let lamBar : EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 fun i ↦
      if hi : i.val < m then -zBar ⟨i.val, hi⟩ else sBar ⟨i.val - m, by omega⟩
    LinearIndependent ℝ
      (fun i : ↥(nlpActiveI1 m (stdLPConstraint m n) wBar uBar yBarE lamBar ∪
          nlpActiveI2 m (stdLPConstraint m n) wBar uBar yBarE lamBar) ↦
        nlpGradY (stdLPConstraint m n i.1) wBar yBarE) ∧
    (∀ y' : EuclideanSpace ℝ (Fin n), y' ≠ 0 →
      (∀ i ∈ nlpActiveI1 m (stdLPConstraint m n) wBar uBar yBarE lamBar,
        ⟪y', nlpGradY (stdLPConstraint m n i) wBar yBarE⟫_ℝ = 0) →
      0 < ⟪y', nlpLagrangianHessY (fun _ ↦ 0) (stdLPConstraint m n) wBar yBarE lamBar y'⟫_ℝ) := by
  classical
  dsimp only
  obtain ⟨hI2_empty, hI1_lt, hI1_ge⟩ := stdLP_active_sets hbfs hnd hsc
  set wBar := (stdLPToTheta xBar).2.1
  set uBar := (stdLPToTheta xBar).2.2
  set yBarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 yBar
  set lamBar : EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 fun i ↦
    if hi : i.val < m then -zBar ⟨i.val, hi⟩ else sBar ⟨i.val - m, by omega⟩
  set I1 := nlpActiveI1 m (stdLPConstraint m n) wBar uBar yBarE lamBar
  refine ⟨?_, ?_⟩
  · rw [hI2_empty, Finset.union_empty, Fintype.linearIndependent_iff]
    intro α hα
    have hα_lt : ∀ (i : Fin m) (hi : Fin.castAdd n i ∈ I1), α ⟨Fin.castAdd n i, hi⟩ = 0 := by
      have hB_lin : ∀ j ∈ B, ∑ i : Fin m,
          α ⟨Fin.castAdd n i, hI1_lt i⟩ * stdLPMatrix xBar i j = 0 := by
        intro j hjB
        have hj := congrFun (congrArg WithLp.ofLp hα) j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hj
        let f : Fin (m + n) → ℝ := fun idx ↦
          if hidx : idx ∈ I1 then
            α ⟨idx, hidx⟩ * (nlpGradY (stdLPConstraint m n idx) wBar yBarE).ofLp j
          else 0
        have h1 : ∑ i : ↥I1, α i * (nlpGradY (stdLPConstraint m n i.1) wBar yBarE).ofLp j =
            ∑ idx : Fin (m + n), f idx := by
          have hs1 : ∑ i : ↥I1, α i * (nlpGradY (stdLPConstraint m n i.1) wBar yBarE).ofLp j =
              ∑ i : ↥I1, f i.1 := Finset.sum_congr rfl fun idx _ ↦ by simp [f, idx.2]
          rw [hs1, Finset.sum_coe_sort I1 f]
          exact Finset.sum_subset (Finset.subset_univ I1) fun idx _ hnot ↦ by simp [f, hnot]
        rw [h1, Fin.sum_univ_add] at hj
        have h2 : ∑ k : Fin n, f (Fin.natAdd m k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
          dsimp [f]
          split_ifs with hk
          · have hkN : k ∉ B := (hI1_ge k).mp hk
            rw [nlpGradY_stdLPConstraint_ge wBar yBarE (Fin.natAdd m k) (by simp)]
            have hjk : j ≠ k := fun heq ↦ hkN (heq ▸ hjB)
            simp [hjk]
          · rfl
        rw [h2, add_zero] at hj
        rw [← hj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_mem : Fin.castAdd n i ∈ I1 := hI1_lt i
        dsimp only [f]
        split_ifs
        rw [nlpGradY_stdLPConstraint_lt wBar yBarE (Fin.castAdd n i) i.isLt]
        rfl
      let eB : Fin m ≃ ↥B := (B.equivFin.trans (finCongr hbfs.1.1)).symm
      let AB : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i l ↦ stdLPMatrix xBar i (eB l).1
      have hAB_unit : IsUnit AB.det :=
        isUnit_det_of_linearIndependent_cols (hbfs.1.2.comp eB eB.injective)
      have hker : ABᵀ *ᵥ (fun i : Fin m ↦ α ⟨Fin.castAdd n i, hI1_lt i⟩) = 0 := by
        ext l
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hB_lin (eB l).1 (eB l).2]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hdetT : IsUnit ABᵀ.det := by rwa [Matrix.det_transpose]
      have hinjT : Function.Injective ABᵀ.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdetT)
      have hv0 := hinjT (hker.trans (Matrix.mulVec_zero _).symm)
      intro i hi; exact congrFun hv0 i
    have hα_lt' : ∀ (u : ↥I1), u.1.val < m → α u = 0 := fun ⟨u, hu⟩ hlt ↦ by
      have heq : (⟨u, hu⟩ : ↥I1) = ⟨Fin.castAdd n ⟨u.val, hlt⟩, hI1_lt ⟨u.val, hlt⟩⟩ :=
        Subtype.ext (Fin.ext rfl)
      rw [heq]
      exact hα_lt ⟨u.val, hlt⟩ _
    intro ⟨idx, hidx⟩
    by_cases hlt : idx.val < m
    · exact hα_lt' ⟨idx, hidx⟩ hlt
    · let j : Fin n := ⟨idx.val - m, by omega⟩
      have hj := congrFun (congrArg WithLp.ofLp hα) j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hj
      have hsum : ∑ i : ↥I1, α i * (nlpGradY (stdLPConstraint m n i.1) wBar yBarE).ofLp j =
          -α ⟨idx, hidx⟩ := by
        rw [Finset.sum_eq_single ⟨idx, hidx⟩]
        · rw [nlpGradY_stdLPConstraint_ge wBar yBarE idx hlt]; simp [j]
        · intro i _ hine
          by_cases hilt : i.1.val < m
          · rw [hα_lt' i hilt, zero_mul]
          · rw [nlpGradY_stdLPConstraint_ge wBar yBarE i.1 hilt]
            have hne : j ≠ ⟨i.1.val - m, by omega⟩ := fun heq ↦ hine <| Subtype.ext <| Fin.ext <| by
              have hval : j.val = (⟨i.1.val - m, by omega⟩ : Fin n).val := congrArg Fin.val heq
              have h1 : j.val = idx.val - m := rfl
              have h2 : (⟨i.1.val - m, by omega⟩ : Fin n).val = i.1.val - m := rfl
              have h3 : (⟨idx, hidx⟩ : ↥I1).1.val = idx.val := rfl
              rw [h1, h2] at hval
              rw [h3]
              omega
            simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      linarith
  · intro y' hy'_ne horth
    exfalso; apply hy'_ne; apply WithLp.ofLp_injective 2
    have hy'_N : ∀ j ∉ B, y' j = 0 := fun j hjN ↦ by
      have h0 := horth (Fin.natAdd m j) ((hI1_ge j).mpr hjN)
      rw [nlpGradY_stdLPConstraint_ge wBar yBarE (Fin.natAdd m j) (by simp), PiLp.inner_apply,
        Finset.sum_eq_single j] at h0
      · simpa using h0
      · intro k _ hkj; simp [hkj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsum : ∑ j : ↥B, y' j.1 • (fun i : Fin m ↦ stdLPMatrix xBar i j.1) = 0 := by
      ext i
      have h0 := horth (Fin.castAdd n i) (hI1_lt i)
      rw [nlpGradY_stdLPConstraint_lt wBar yBarE (Fin.castAdd n i) i.isLt, PiLp.inner_apply] at h0
      simp only [RCLike.inner_apply, RCLike.conj_to_real] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcoe : ∑ j : ↥B, y' j.1 * stdLPMatrix xBar i j.1 =
          ∑ j ∈ B, y' j * stdLPMatrix xBar i j :=
        Finset.sum_coe_sort B fun j ↦ y' j * stdLPMatrix xBar i j
      rw [hcoe, Finset.sum_subset (Finset.subset_univ B) fun j _ hj ↦ by rw [hy'_N j hj, zero_mul],
        ← h0]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (y'.ofLp j) (stdLPMatrix xBar i j)
    have h0 := (Fintype.linearIndependent_iff.mp hbfs.1.2) (fun j : ↥B ↦ y' j.1) hsum
    ext j
    by_cases hj : j ∈ B
    · exact h0 ⟨j, hj⟩
    · exact hy'_N j hj

/-- Standard-form LP regularity: every `x ∈ stdLPRegularSet m n` admits a unique optimal solution
`y_* = stdLPSolutionMap x`, and `stdLPSolutionMap` is locally Lipschitz on `stdLPRegularSet m n`.
-/
theorem thm_lp_regular (m n : ℕ) :
    (∀ x ∈ stdLPRegularSet m n,
      LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x)
        (stdLPSolutionMap x).ofLp ∧
      ∀ y : Fin n → ℝ,
        LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) y →
          y = (stdLPSolutionMap x).ofLp) ∧
    LocallyLipschitzOn (stdLPRegularSet m n) (stdLPSolutionMap (m := m) (n := n)) := by
  classical
  have huniq : ∀ x ∈ stdLPRegularSet m n,
      LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x)
        (stdLPSolutionMap x).ofLp ∧
      ∀ y : Fin n → ℝ,
        LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) y →
          y = (stdLPSolutionMap x).ofLp := by
    intro x hx
    obtain ⟨-, B, yBar, zBar, sBar, hbfs, -, hsc⟩ := hx
    obtain ⟨hopt, hun⟩ := unique_isPrimalOptimal_of_regular hbfs hsc
    have hsol_opt : LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x)
        (stdLPSolutionMap x).ofLp :=
      Classical.epsilon_spec (p := fun y : Fin n → ℝ ↦
        LinearProgramming.IsPrimalOptimal (stdLPMatrix x) (stdLPRhs x) (stdLPCost x) y) ⟨yBar, hopt⟩
    have hsol_eq : (stdLPSolutionMap x).ofLp = yBar := hun _ hsol_opt
    exact ⟨hsol_opt, fun y hy ↦ (hun y hy).trans hsol_eq.symm⟩
  refine ⟨huniq, ?_⟩
  intro xBar hxBar
  obtain ⟨-, B, yBar, zBar, sBar, hbfs, hnd, hsc⟩ := hxBar
  have hkkt := isNLPKKTPoint_of_stdLP hbfs.2.1
  obtain ⟨hlicq, hsosc⟩ := stdLP_licq_and_sosc hbfs hnd hsc
  obtain ⟨δ, hδ_pos, r_z, -, L_lip, hL_nn, sol, -, hsol_kkt, -, hsol_lip⟩ :=
    lemma_lp_regular m (contDiff_const (c := (0 : ℝ))) (contDiff_stdLPConstraint m n) hkkt
      hlicq hsosc
  refine ⟨Real.toNNReal L_lip, stdLPRegularSet m n ∩ Metric.closedBall xBar δ,
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds xBar hδ_pos)),
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have heq_sol : ∀ x ∈ stdLPRegularSet m n ∩ Metric.closedBall xBar δ,
      stdLPSolutionMap x = (sol (stdLPToTheta x)).1 := fun x hx ↦ by
    have hθ : stdLPToTheta x ∈ Metric.closedBall (stdLPToTheta xBar) δ := by
      rw [Metric.mem_closedBall]
      exact (dist_stdLPToTheta_le x xBar).trans (Metric.mem_closedBall.mp hx.2)
    have hpd := isStdLPPrimalDualOptimal_of_isNLPKKTPoint (hsol_kkt (stdLPToTheta x) hθ).2.2
    have hy_opt := isStdLPPrimalDualOptimal_isPrimalOptimal hpd
    exact (WithLp.ofLp_injective 2 ((huniq x hx.1).2 (sol (stdLPToTheta x)).1.ofLp hy_opt)).symm
  rw [heq_sol x₁ hx₁, heq_sol x₂ hx₂, Real.coe_toNNReal L_lip hL_nn]
  have hθ₁ : stdLPToTheta x₁ ∈ Metric.closedBall (stdLPToTheta xBar) δ :=
    (dist_stdLPToTheta_le x₁ xBar).trans (Metric.mem_closedBall.mp hx₁.2)
  have hθ₂ : stdLPToTheta x₂ ∈ Metric.closedBall (stdLPToTheta xBar) δ :=
    (dist_stdLPToTheta_le x₂ xBar).trans (Metric.mem_closedBall.mp hx₂.2)
  calc dist (sol (stdLPToTheta x₁)).1 (sol (stdLPToTheta x₂)).1
      ≤ dist (sol (stdLPToTheta x₁)) (sol (stdLPToTheta x₂)) := le_max_left _ _
    _ ≤ L_lip * dist (stdLPToTheta x₁) (stdLPToTheta x₂) := hsol_lip _ hθ₁ _ hθ₂
    _ ≤ L_lip * dist x₁ x₂ := mul_le_mul_of_nonneg_left (dist_stdLPToTheta_le x₁ x₂) hL_nn

/-- Density of regular standard-form LPs: `stdLPRegularSet m n` is contained in and dense in
`stdLPFeasibleBoundedSet m n`. -/
theorem thm_lp_dense (m n : ℕ) :
    stdLPRegularSet m n ⊆ stdLPFeasibleBoundedSet m n ∧
      stdLPFeasibleBoundedSet m n ⊆ closure (stdLPRegularSet m n) := by
  refine ⟨fun _ hx ↦ hx.1, fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨B, y, z, s, hbfs⟩ := exists_optimal_bfs_complementary_dual hx
  let A := stdLPMatrix x
  let b := stdLPRhs x
  let c := stdLPCost x
  let eB : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j ∈ B then (1 : ℝ) else 0
  let eN : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j ∈ B then (0 : ℝ) else 1
  let M : ℝ := ‖A.toEuclideanLin eB‖ + ‖eN‖ + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := ε / (2 * M)
  have ht_pos : 0 < t := by positivity
  let yk : Fin n → ℝ := fun j ↦ y j + t * eB j
  let sk : Fin n → ℝ := fun j ↦ s j + t * eN j
  let bk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ yk)
  let ck : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Aᵀ *ᵥ z + sk)
  let xk : StdLPParam m n := mkStdLPParam A bk ck
  have hxk_pd : IsStdLPPrimalDualOptimal A bk ck yk z sk := by
    refine ⟨⟨rfl, fun j ↦ add_nonneg (hbfs.2.1.1.2 j) (mul_nonneg ht_pos.le (by
        dsimp [eB]; split_ifs <;> norm_num))⟩, rfl,
      fun j ↦ add_nonneg (hbfs.2.1.2.2.1 j) (mul_nonneg ht_pos.le (by
        dsimp [eN]; split_ifs <;> norm_num)),
      fun j ↦ ?_⟩
    by_cases hj : j ∈ B
    · have hs0 : sk j = 0 := by simp [sk, eN, hj, hbfs.2.2.2 j hj]
      rw [hs0, mul_zero]
    · have hy0 : yk j = 0 := by simp [yk, eB, hj, hbfs.2.2.1 j hj]
      rw [hy0, zero_mul]
  have hxk_opt := isStdLPPrimalDualOptimal_isPrimalOptimal hxk_pd
  have hxk_reg : xk ∈ stdLPRegularSet m n := by
    refine ⟨⟨hx.1, ⟨yk, hxk_opt.1⟩,
        ⟨ck.ofLp ⬝ᵥ yk, by rintro _ ⟨y', hy', rfl⟩; exact hxk_opt.2 y' hy'⟩⟩,
      B, yk, z, sk, ⟨hbfs.1, hxk_pd, fun j hj ↦ by simp [yk, eB, hj, hbfs.2.2.1 j hj],
        fun j hj ↦ by simp [sk, eN, hj, hbfs.2.2.2 j hj]⟩,
      fun j hj ↦ by simp only [yk, eB, hj, ↓reduceIte, mul_one]; linarith [hbfs.2.1.1.2 j],
      fun j hj ↦ by simp only [sk, eN, hj, ↓reduceIte, mul_one]; linarith [hbfs.2.1.2.2.1 j]⟩
  refine ⟨xk, hxk_reg, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hdiffA : (WithLp.ofLp (xk - x)).1 = 0 := by
    apply WithLp.ofLp_injective 2; ext ⟨i, j⟩
    change A i j - A i j = 0; exact sub_self _
  have hdiffb : bk - b = t • A.toEuclideanLin eB := by
    apply WithLp.ofLp_injective 2; ext i
    have hAy : (A *ᵥ y) i = b i := congrFun hbfs.2.1.1.1 i
    have h1 : (A *ᵥ yk) i = (A *ᵥ y) i + t * (A *ᵥ eB.ofLp) i := by
      have : yk = y + t • eB.ofLp := rfl
      rw [this, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
    change (A *ᵥ yk) i - b i = t * (A *ᵥ eB.ofLp) i
    linarith
  have hdiffc : ck - c = t • eN := by
    apply WithLp.ofLp_injective 2; ext j
    have hc := congrFun hbfs.2.1.2.1 j
    simp only [Pi.add_apply] at hc
    change ((Aᵀ *ᵥ z) j + (s j + t * eN j)) - c j = t * eN j
    linarith
  have hnorm_sq : ‖xk - x‖ ^ 2 = ‖bk - b‖ ^ 2 + ‖ck - c‖ ^ 2 := by
    have h1 : ‖xk - x‖ ^ 2 = ‖(WithLp.ofLp (xk - x)).1‖ ^ 2 + ‖(WithLp.ofLp (xk - x)).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (xk - x)
    have h2 : ‖(WithLp.ofLp (xk - x)).2‖ ^ 2 = ‖bk - b‖ ^ 2 + ‖ck - c‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.ofLp (xk - x)).2
    rw [h1, hdiffA, norm_zero, zero_pow two_ne_zero, zero_add, h2]
  have hnorm_le : ‖xk - x‖ ≤ ‖bk - b‖ + ‖ck - c‖ := by
    nlinarith [norm_nonneg (xk - x), norm_nonneg (bk - b), norm_nonneg (ck - c)]
  have hnb : ‖bk - b‖ = t * ‖A.toEuclideanLin eB‖ := by
    rw [hdiffb, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hnc : ‖ck - c‖ = t * ‖eN‖ := by
    rw [hdiffc, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hlt : t * (‖A.toEuclideanLin eB‖ + ‖eN‖) < ε := by
    have h1 : ‖A.toEuclideanLin eB‖ + ‖eN‖ < M := by dsimp [M]; linarith
    calc t * (‖A.toEuclideanLin eB‖ + ‖eN‖) < t * M := by gcongr
      _ = ε / 2 := by dsimp [t]; field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  linarith


/-- Concrete nondegenerate 2-variable standard-form LP witness
`min y₀ + 2 y₁` subject to `y₀ + y₁ = 1, y ≥ 0`, with unique optimal BFS `y_* = (1, 0)`. -/
def stdLPWitness : StdLPParam 1 2 :=
  mkStdLPParam (Matrix.of ![![1, 1]]) (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1, 2])

/-- Intended-domain verification that `stdLPWitness` belongs to `stdLPRegularSet 1 2` with unique
optimal solution `(1, 0)`. -/
theorem stdLPWitness_mem_regularSet :
    stdLPWitness ∈ stdLPRegularSet 1 2 ∧
      stdLPSolutionMap stdLPWitness = WithLp.toLp 2 ![1, 0] := by
  have hmem : stdLPWitness ∈ stdLPRegularSet 1 2 := by
    have hbfs : IsStdLPOptimalBFS (stdLPMatrix stdLPWitness) (stdLPRhs stdLPWitness)
        (stdLPCost stdLPWitness) {0} ![1, 0] ![1] ![0, 1] := by
      refine ⟨⟨rfl, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro α hα u
        have h0 := congrFun hα 0
        rw [Subsingleton.elim u default]
        simpa [stdLPWitness] using h0
      · ext i; fin_cases i; simp [stdLPWitness, Matrix.mulVec, dotProduct]
      · intro j; fin_cases j <;> norm_num
      · ext j; fin_cases j <;> simp [stdLPWitness]; norm_num
      · intro j; fin_cases j <;> norm_num
      · intro j; fin_cases j <;> norm_num
      · intro j hj; fin_cases j
        · exact False.elim (hj (Finset.mem_singleton_self 0))
        · rfl
      · intro j hj; have hj0 := Finset.mem_singleton.mp hj; subst hj0; rfl
    have hopt := isStdLPPrimalDualOptimal_isPrimalOptimal hbfs.2.1
    refine ⟨⟨?_, ⟨![1, 0], hopt.1⟩, ⟨(stdLPCost stdLPWitness).ofLp ⬝ᵥ ![1, 0],
        by rintro _ ⟨y', hy', rfl⟩; exact hopt.2 y' hy'⟩⟩,
      {0}, ![1, 0], ![1], ![0, 1], hbfs,
      fun j hj ↦ by have hj0 := Finset.mem_singleton.mp hj; subst hj0; norm_num,
      fun j hj ↦ by
        fin_cases j
        · exact False.elim (hj (Finset.mem_singleton_self 0))
        · norm_num⟩
    rw [Fintype.linearIndependent_iff]; intro α hα i; fin_cases i
    simpa [stdLPWitness] using congrFun hα 0
  refine ⟨hmem, ?_⟩
  apply WithLp.ofLp_injective 2
  refine ((thm_lp_regular 1 2).1 stdLPWitness hmem).2 ![1, 0] ?_ |>.symm
  refine ⟨⟨by ext i; fin_cases i; simp [stdLPWitness, Matrix.mulVec, dotProduct],
      fun j ↦ by fin_cases j <;> norm_num⟩, fun y' hy' ↦ ?_⟩
  have h0 := congrFun hy'.1 0
  simp only [stdLPWitness, stdLPMatrix_mkStdLPParam, stdLPRhs_mkStdLPParam, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at h0
  simp only [stdLPWitness, stdLPCost_mkStdLPParam, dotProduct, Fin.sum_univ_two]
  have hy1 := hy'.2 1
  dsimp at h0 hy1 ⊢; linarith


end StandardFormLP

end Papers.arxiv_2510_03638
