module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2508_03826.Automata
public import Papers.arxiv_2508_03826.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Total Weight of Linear CRAs via Linear Systems

Formalization of Section 4.2 (`subsec:total-weight`, `main.tex:371-518`) of Smayan Agarwal,
Shobhit Singh, and Aalok Thakkar, *Identity Testing for Stochastic Languages* (`arXiv:2508.03826`).

## Main definitions

- `Papers.arxiv_2508_03826.LinearCRA.stepMatrix`: the block transition operator on `Q × X`
  encoding the linear system `s_q = μ_q + ∑_a A_{q,a}ᵀ s_{δ(q,a)}`.
- `Papers.arxiv_2508_03826.LinearCRA.IsTotalWeightSol` and
  `Papers.arxiv_2508_03826.LinearCRA.IsNonemptyWeightSol`: the `Σ*` and `Σ⁺` linear systems.
- `Papers.arxiv_2508_03826.countAsCRA`: the running example (`ex:count-as`, `main.tex:458-471`).
- `Papers.arxiv_2508_03826.LinearCRA.prodDFA`: synchronized product of a linear CRA and a DFA
  (`main.tex:506-516`).
- `Papers.arxiv_2508_03826.gaussElim`: explicit Gaussian elimination over any field with exact
  operation counter bounded by `3 * n ^ 3`.

## Main results

- `Papers.arxiv_2508_03826.linearSystem_unique_not_implies_summable` and
  `Papers.arxiv_2508_03826.linearSystem_sum_nonempty_shift_counterexample`: counterexamples
  witnessing the two missing hypotheses in the literal statement of `thm:linear-system-convergence`
  (non-negativity of the solution `s ≥ 0` and the empty-word shift `μ_{q₀}ᵀ x₀`).
- `Papers.arxiv_2508_03826.nonnegLinearCRA_totalWeight_of_unique_nonneg_solution` and
  `Papers.arxiv_2508_03826.nonnegLinearCRA_totalWeight_nonempty_system`: sharp repaired versions
  of `thm:linear-system-convergence`.
- `Papers.arxiv_2508_03826.countAsCRA_hasSum_of_two_lt` and
  `Papers.arxiv_2508_03826.countAsCRA_four_isStochastic`: full verification of `ex:count-as`.
- `Papers.arxiv_2508_03826.regularWeight_gaussElim_cubic`: synchronized product + Gaussian
  elimination computing `∑_{w ∈ R} ⟦A⟧(w)` in `≤ 3 * (|Q| * |X| * |Q_R|) ^ 3` field operations
  (`main.tex:501-517`).
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators Matrix
open Filter Topology

public section

section LinearSystem

variable {A Q X : Type*}

/-- Flattened finalization vector `(q, i) ↦ μ_q(i)` on `Q × X`. -/
def LinearCRA.finFlat (M : LinearCRA A Q X) : Q × X → ℝ :=
  fun p ↦ M.finVec p.1 p.2

/-- Block linear operator `B` on `Q × X` satisfying
`(B *ᵥ s) (q, i) = ∑ a, ((M.updMat q a)ᵀ *ᵥ s (M.δ q a)) i` (`eq:total-weight`, `main.tex:489`). -/
def LinearCRA.stepMatrix [Fintype A] [DecidableEq Q] (M : LinearCRA A Q X) :
    Matrix (Q × X) (Q × X) ℝ :=
  Matrix.of fun p r ↦ ∑ a : A, if M.δ p.1 a = r.1 then (M.updMat p.1 a)ᵀ p.2 r.2 else 0

/-- Matrix-vector action of `LinearCRA.stepMatrix`. -/
theorem LinearCRA.stepMatrix_mulVec [Fintype A] [Fintype Q] [Fintype X] [DecidableEq Q]
    (M : LinearCRA A Q X) (v : Q × X → ℝ) (q : Q) (i : X) :
    (M.stepMatrix *ᵥ v) (q, i) =
      ∑ a : A, ((M.updMat q a)ᵀ *ᵥ fun j ↦ v (M.δ q a, j)) i := by
  simp only [Matrix.mulVec, dotProduct, LinearCRA.stepMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  trans ∑ a : A, ∑ q' : Q, ∑ j : X,
      (if M.δ q a = q' then (M.updMat q a)ᵀ i j else 0) * v (q', j)
  · trans ∑ q' : Q, ∑ a : A, ∑ j : X,
        (if M.δ q a = q' then (M.updMat q a)ᵀ i j else 0) * v (q', j)
    · refine Finset.sum_congr rfl fun q' _ ↦ ?_
      exact Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    trans ∑ q' : Q, if M.δ q a = q' then ∑ j : X, (M.updMat q a)ᵀ i j * v (q', j) else 0
    · refine Finset.sum_congr rfl fun q' _ ↦ ?_
      split_ifs <;> simp
    · simp

/-- Non-negativity of `LinearCRA.stepMatrix` for a non-negative linear CRA. -/
theorem LinearCRA.stepMatrix_nonneg [Fintype A] [DecidableEq Q] (M : LinearCRA A Q X)
    (hupd : ∀ q a i j, 0 ≤ M.updMat q a i j) (p r : Q × X) :
    0 ≤ M.stepMatrix p r := by
  unfold LinearCRA.stepMatrix
  refine Finset.sum_nonneg fun a _ ↦ ?_
  split_ifs
  · exact (hupd p.1 a r.2 p.2 : 0 ≤ M.updMat p.1 a r.2 p.2)
  · exact le_rfl

/-- Non-negativity of all powers `M.stepMatrix ^ n` for a non-negative linear CRA. -/
theorem LinearCRA.stepMatrix_pow_nonneg [Fintype A] [Fintype Q] [Fintype X]
    [DecidableEq Q] [DecidableEq X] (M : LinearCRA A Q X)
    (hupd : ∀ q a i j, 0 ≤ M.updMat q a i j) (n : ℕ) (p r : Q × X) :
    0 ≤ (M.stepMatrix ^ n) p r := by
  induction n generalizing p r with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (M.stepMatrix_nonneg hupd p k) (ih k r)

/-- Key length-slice identity: the sum of `M.semanticsListFrom q x` over all words of length `n`
equals `dotProduct (fun i ↦ ((M.stepMatrix ^ n) *ᵥ M.finFlat) (q, i)) x`. -/
theorem LinearCRA.sum_semanticsListFrom_length [Fintype A] [Fintype Q] [Fintype X]
    [DecidableEq Q] [DecidableEq X] (M : LinearCRA A Q X) (n : ℕ) (q : Q) (x : X → ℝ) :
    ∑ w : Fin n → A, M.semanticsListFrom q x (List.ofFn w) =
      dotProduct (fun i ↦ ((M.stepMatrix ^ n) *ᵥ M.finFlat) (q, i)) x := by
  induction n generalizing q x with
  | zero =>
    simp [LinearCRA.finFlat]
  | succ n ih =>
    let e : A × (Fin n → A) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ ↦ A)
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    have hstep : ∀ (a : A) (v : Fin n → A),
        M.semanticsListFrom q x (List.ofFn (e (a, v))) =
          M.semanticsListFrom (M.δ q a) (M.updMat q a *ᵥ x) (List.ofFn v) := by
      intro a v
      have hlist : List.ofFn (e (a, v)) = a :: List.ofFn v := by
        simp [e, List.ofFn_succ]
      rw [hlist, LinearCRA.semanticsListFrom_cons]
    simp_rw [hstep, ih]
    trans ∑ a : A, dotProduct ((M.updMat q a)ᵀ *ᵥ
        fun j ↦ ((M.stepMatrix ^ n) *ᵥ M.finFlat) (M.δ q a, j)) x
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    · simp only [dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, pow_succ', ← Matrix.mulVec_mulVec, M.stepMatrix_mulVec]

/-- The `Σ*` fixed-point system `s_q = μ_q + ∑_a A_{q,a}ᵀ s_{δ(q,a)}`
(`eq:total-weight`, `thm:linear-system-convergence`, `main.tex:489`). -/
def LinearCRA.IsTotalWeightSol [Fintype A] [Fintype X] (M : LinearCRA A Q X)
    (s : Q → X → ℝ) : Prop :=
  ∀ q, s q = M.finVec q + ∑ a : A, (M.updMat q a)ᵀ *ᵥ s (M.δ q a)

/-- Characterization of `LinearCRA.IsTotalWeightSol`. -/
theorem LinearCRA.isTotalWeightSol_iff [Fintype A] [Fintype X] {M : LinearCRA A Q X}
    {s : Q → X → ℝ} :
    M.IsTotalWeightSol s ↔ ∀ q, s q = M.finVec q + ∑ a : A, (M.updMat q a)ᵀ *ᵥ s (M.δ q a) :=
  Iff.rfl

/-- Matrix-vector reformulation of `IsTotalWeightSol`:
`s` solves the system iff `(1 - M.stepMatrix) *ᵥ uncurry s = M.finFlat`. -/
theorem LinearCRA.isTotalWeightSol_iff_matrix [Fintype A] [Fintype Q] [Fintype X]
    [DecidableEq Q] [DecidableEq X] {M : LinearCRA A Q X} {s : Q → X → ℝ} :
    M.IsTotalWeightSol s ↔
      (1 - M.stepMatrix) *ᵥ Function.uncurry s = M.finFlat := by
  constructor
  · intro hs
    ext ⟨q, i⟩
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Function.uncurry_apply_pair,
      M.stepMatrix_mulVec, LinearCRA.finFlat]
    have hqi := congrFun (hs q) i
    simp only [Pi.add_apply, Finset.sum_apply] at hqi
    linarith
  · intro hm q
    ext i
    have hqi := congrFun hm (q, i)
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Function.uncurry_apply_pair,
      M.stepMatrix_mulVec, LinearCRA.finFlat] at hqi
    simp only [Pi.add_apply, Finset.sum_apply]
    linarith

/-- The direct `Σ⁺` shifted fixed-point system
`t_q = ∑_a A_{q,a}ᵀ (μ_{δ(q,a)} + t_{δ(q,a)})`, whose solution gives `∑_{w ∈ Σ⁺} ⟦A_{q,x}⟧(w)`
directly without the empty-word offset `μ_qᵀ x`. -/
def LinearCRA.IsNonemptyWeightSol [Fintype A] [Fintype X] (M : LinearCRA A Q X)
    (t : Q → X → ℝ) : Prop :=
  ∀ q, t q = ∑ a : A, (M.updMat q a)ᵀ *ᵥ (M.finVec (M.δ q a) + t (M.δ q a))

/-- Characterization of `LinearCRA.IsNonemptyWeightSol`. -/
theorem LinearCRA.isNonemptyWeightSol_iff [Fintype A] [Fintype X] {M : LinearCRA A Q X}
    {t : Q → X → ℝ} :
    M.IsNonemptyWeightSol t ↔
      ∀ q, t q = ∑ a : A, (M.updMat q a)ᵀ *ᵥ (M.finVec (M.δ q a) + t (M.δ q a)) :=
  Iff.rfl

/-- Shifting by `M.finVec` establishes a bijection between `IsNonemptyWeightSol` and
`IsTotalWeightSol`. -/
theorem LinearCRA.isNonemptyWeightSol_iff_add_finVec [Fintype A] [Fintype X]
    {M : LinearCRA A Q X} {t : Q → X → ℝ} :
    M.IsNonemptyWeightSol t ↔ M.IsTotalWeightSol (fun q ↦ M.finVec q + t q) := by
  constructor
  · intro ht q
    dsimp only
    rw [ht q]
  · intro hs q
    have hq := hs q
    simpa [add_left_inj] using hq

/-- Matrix-vector reformulation of `IsNonemptyWeightSol`:
`t` solves the `Σ⁺` system iff `(1 - M.stepMatrix) *ᵥ uncurry t = M.stepMatrix *ᵥ M.finFlat`. -/
theorem LinearCRA.isNonemptyWeightSol_iff_matrix [Fintype A] [Fintype Q] [Fintype X]
    [DecidableEq Q] [DecidableEq X] {M : LinearCRA A Q X} {t : Q → X → ℝ} :
    M.IsNonemptyWeightSol t ↔
      (1 - M.stepMatrix) *ᵥ Function.uncurry t = M.stepMatrix *ᵥ M.finFlat := by
  rw [M.isNonemptyWeightSol_iff_add_finVec, M.isTotalWeightSol_iff_matrix]
  have hfun : Function.uncurry (fun q ↦ M.finVec q + t q) = M.finFlat + Function.uncurry t := by
    ext ⟨q, i⟩; rfl
  rw [hfun, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor <;> intro h <;> ext p <;> have hp := congrFun h p <;>
    simp only [Pi.add_apply, Pi.sub_apply] at hp ⊢ <;> linarith

/-- **Repaired Theorem (`thm:linear-system-convergence`, `main.tex:485-497`)**:
for a non-negative linear CRA `M`, if `s` is the unique solution to `IsTotalWeightSol` and
satisfies `s q i ≥ 0` for all `q, i`, then the length-sliced `Σ*` sum converges to `s_{q₀}ᵀ x₀`
and the `Σ⁺` sum converges to `(s_{q₀} - μ_{q₀})ᵀ x₀`. -/
theorem nonnegLinearCRA_totalWeight_of_unique_nonneg_solution
    [Fintype A] [Finite Q] [Fintype X]
    (M : LinearCRA A Q X) (hM : M.IsNonneg) (s : Q → X → ℝ)
    (hs : M.IsTotalWeightSol s) (huniq : ∀ s', M.IsTotalWeightSol s' → s' = s)
    (hs_nn : ∀ q i, 0 ≤ s q i) :
    HasSum (fun n : ℕ ↦ ∑ w : Fin n → A, M.semanticsList (List.ofFn w))
      (dotProduct (s M.q₀) M.x₀) ∧
    HasSum M.semantics (dotProduct (s M.q₀ - M.finVec M.q₀) M.x₀) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  rw [LinearCRA.isNonneg_iff] at hM
  rcases hM with ⟨hx₀, hupd, hfin⟩
  set B : Matrix (Q × X) (Q × X) ℝ := M.stepMatrix
  set μ : Q × X → ℝ := M.finFlat
  set v : Q × X → ℝ := Function.uncurry s
  have hB_nn : ∀ p r, 0 ≤ B p r := M.stepMatrix_nonneg hupd
  have hBpow_nn : ∀ n p r, 0 ≤ (B ^ n) p r := M.stepMatrix_pow_nonneg hupd
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p ↦ hfin p.1 p.2
  have hv_nn : ∀ p, 0 ≤ v p := fun p ↦ hs_nn p.1 p.2
  have hv_eq : v = μ + B *ᵥ v := by
    have hm := M.isTotalWeightSol_iff_matrix.mp hs
    ext p
    have hp := congrFun hm p
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hp
    simp only [Pi.add_apply]
    linarith
  have hiter : ∀ N : ℕ, v = (∑ n ∈ Finset.range N, (B ^ n) *ᵥ μ) + (B ^ N) *ᵥ v := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have htail : (B ^ N) *ᵥ v = (B ^ N) *ᵥ μ + (B ^ (N + 1)) *ᵥ v := by
        conv_lhs => rw [hv_eq]
        rw [Matrix.mulVec_add, pow_succ, Matrix.mulVec_mulVec]
      rw [← htail, ← ih]
  have hterm_nn : ∀ n p, 0 ≤ ((B ^ n) *ᵥ μ) p := fun n p ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hBpow_nn n p r) (hμ_nn r)
  have hrem_nn : ∀ N p, 0 ≤ ((B ^ N) *ᵥ v) p := fun N p ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hBpow_nn N p r) (hv_nn r)
  have hsumm : ∀ p : Q × X, Summable (fun n : ℕ ↦ ((B ^ n) *ᵥ μ) p) := by
    intro p
    refine summable_of_sum_range_le (c := v p) (fun n ↦ hterm_nn n p) fun N ↦ ?_
    have hp := congrFun (hiter N) p
    simp only [Pi.add_apply, Finset.sum_apply] at hp
    linarith [hrem_nn N p]
  let u : Q × X → ℝ := fun p ↦ ∑' n : ℕ, ((B ^ n) *ᵥ μ) p
  have hu_hasSum : ∀ p, HasSum (fun n : ℕ ↦ ((B ^ n) *ᵥ μ) p) (u p) :=
    fun p ↦ (hsumm p).hasSum
  have hu_sol : M.IsTotalWeightSol (Function.curry u) := by
    rw [M.isTotalWeightSol_iff_matrix]
    have heq_u : u = μ + B *ᵥ u := by
      ext p
      have htend1 : Tendsto (fun N ↦ ∑ n ∈ Finset.range (N + 1), ((B ^ n) *ᵥ μ) p)
          atTop (𝓝 (u p)) :=
        ((hu_hasSum p).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have htend2 : Tendsto (fun N ↦ μ p + (B *ᵥ (∑ n ∈ Finset.range N, (B ^ n) *ᵥ μ)) p)
          atTop (𝓝 (μ p + (B *ᵥ u) p)) := by
        have hsumB := (hasSum_sum (s := Finset.univ) fun r _ ↦
          (hu_hasSum r).mul_left (B p r)).tendsto_sum_nat
        refine tendsto_const_nhds.add (hsumB.congr fun N ↦ ?_)
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      have hrel : ∀ N, ∑ n ∈ Finset.range (N + 1), ((B ^ n) *ᵥ μ) p =
          μ p + (B *ᵥ (∑ n ∈ Finset.range N, (B ^ n) *ᵥ μ)) p := by
        intro N
        have hvec : ∑ n ∈ Finset.range (N + 1), (B ^ n) *ᵥ μ =
            μ + B *ᵥ (∑ n ∈ Finset.range N, (B ^ n) *ᵥ μ) := by
          rw [Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, add_comm]
          congr 1
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [pow_succ', Matrix.mulVec_mulVec]
        simpa [Finset.sum_apply, Pi.add_apply] using congrFun hvec p
      simp_rw [hrel] at htend1
      exact tendsto_nhds_unique htend1 htend2
    ext p
    have hp := congrFun heq_u p
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Function.uncurry_curry]
    simp only [Pi.add_apply] at hp
    linarith
  have hu_eq_v : u = v := by
    have hcur := huniq (Function.curry u) hu_sol
    ext ⟨q, i⟩
    exact congrFun (congrFun hcur q) i
  have hs_hasSum : ∀ q i, HasSum (fun n : ℕ ↦ ((B ^ n) *ᵥ μ) (q, i)) (s q i) := by
    intro q i
    simpa [hu_eq_v, v] using hu_hasSum (q, i)
  have hstar : HasSum (fun n : ℕ ↦ ∑ w : Fin n → A, M.semanticsList (List.ofFn w))
      (dotProduct (s M.q₀) M.x₀) := by
    have hfn : (fun n : ℕ ↦ ∑ w : Fin n → A, M.semanticsList (List.ofFn w)) =
        fun n ↦ ∑ i : X, ((B ^ n) *ᵥ μ) (M.q₀, i) * M.x₀ i := by
      ext n
      simpa [LinearCRA.semanticsList_eq_semanticsListFrom, dotProduct, B, μ] using
        M.sum_semanticsListFrom_length n M.q₀ M.x₀
    rw [hfn]
    simpa [dotProduct] using
      hasSum_sum (s := Finset.univ) fun i _ ↦ (hs_hasSum M.q₀ i).mul_right (M.x₀ i)
  refine ⟨hstar, ?_⟩
  have hshift : HasSum (fun n : ℕ ↦ ∑ w : Fin (n + 1) → A, M.semantics (NonemptyWord.ofFn w))
      (dotProduct (s M.q₀ - M.finVec M.q₀) M.x₀) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hstar
    have h0 : ∑ w : Fin 0 → A, M.semanticsList (List.ofFn w) = dotProduct (M.finVec M.q₀) M.x₀ := by
      simp [LinearCRA.semanticsList_eq_semanticsListFrom]
    have hsub : dotProduct (s M.q₀) M.x₀ - ∑ i ∈ Finset.range 1,
        ∑ w : Fin i → A, M.semanticsList (List.ofFn w) =
        dotProduct (s M.q₀ - M.finVec M.q₀) M.x₀ := by
      rw [Finset.sum_range_one, h0, sub_dotProduct]
    rw [hsub] at h1
    refine h1.congr_fun fun n ↦ ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    exact (M.semanticsList_eq_semantics (NonemptyWord.ofFn w)).symm
  have hnonneg : ∀ w : NonemptyWord A, 0 ≤ M.semantics w :=
    fun w ↦ M.semantics_nonneg (LinearCRA.isNonneg_iff.mpr ⟨hx₀, hupd, hfin⟩) w
  exact (hasSum_nonemptyWord_iff_sigma hnonneg).mpr hshift

/-- Direct `Σ⁺` formulation of `thm:linear-system-convergence`: if `t ≥ 0` is the unique solution
to `M.IsNonemptyWeightSol t`, then `HasSum M.semantics (dotProduct (t M.q₀) M.x₀)`. -/
theorem nonnegLinearCRA_totalWeight_nonempty_system
    [Fintype A] [Finite Q] [Fintype X]
    (M : LinearCRA A Q X) (hM : M.IsNonneg) (t : Q → X → ℝ)
    (ht : M.IsNonemptyWeightSol t) (huniq : ∀ t', M.IsNonemptyWeightSol t' → t' = t)
    (ht_nn : ∀ q i, 0 ≤ t q i) :
    HasSum M.semantics (dotProduct (t M.q₀) M.x₀) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let s : Q → X → ℝ := fun q ↦ M.finVec q + t q
  have hs : M.IsTotalWeightSol s := M.isNonemptyWeightSol_iff_add_finVec.mp ht
  have hs_uniq : ∀ s', M.IsTotalWeightSol s' → s' = s := by
    intro s' hs'
    have ht' : M.IsNonemptyWeightSol (fun q ↦ s' q - M.finVec q) := by
      rw [M.isNonemptyWeightSol_iff_add_finVec]
      simpa [add_sub_cancel] using hs'
    have hteq := huniq _ ht'
    ext q i
    have := congrFun (congrFun hteq q) i
    simp only [Pi.sub_apply] at this
    simp only [s, Pi.add_apply]
    linarith
  have hfin : ∀ q i, 0 ≤ M.finVec q i := (LinearCRA.isNonneg_iff.mp hM).2.2
  have hs_nn : ∀ q i, 0 ≤ s q i := fun q i ↦ add_nonneg (hfin q i) (ht_nn q i)
  have hres := (nonnegLinearCRA_totalWeight_of_unique_nonneg_solution M hM s hs hs_uniq hs_nn).2
  simpa [s] using hres

/-- Forward soundness of the linear system: if a linear CRA's semantics converges from every
`(q, e_i)` over `Σ⁺`, then `t_q(i) := ∑'_{w ∈ Σ⁺} ⟦A_{q,e_i}⟧(w)` solves `IsNonemptyWeightSol`
and `s_q(i) := μ_q(i) + t_q(i)` solves `IsTotalWeightSol`, with
`HasSum M.semantics (dotProduct (t M.q₀) M.x₀)`. -/
theorem linearCRA_tsum_isSol [Fintype A] [Fintype X] [DecidableEq X]
    (M : LinearCRA A Q X)
    (hsumm : ∀ q i, Summable (fun w : NonemptyWord A ↦ M.semanticsFrom q (Pi.single i 1) w)) :
    let t : Q → X → ℝ := fun q i ↦ ∑' w : NonemptyWord A, M.semanticsFrom q (Pi.single i 1) w
    M.IsNonemptyWeightSol t ∧
      M.IsTotalWeightSol (fun q ↦ M.finVec q + t q) ∧
      HasSum M.semantics (dotProduct (t M.q₀) M.x₀) := by
  intro t
  have hlin_vec : ∀ (q' : Q) (l' : List A) (c : ℝ) (u v : X → ℝ),
      M.runVec q' (c • u) l' = c • M.runVec q' u l' ∧
      M.runVec q' (u + v) l' = M.runVec q' u l' + M.runVec q' v l' := by
    intro q' l'
    induction l' generalizing q' with
    | nil => intro c u v; simp
    | cons b l' ihl =>
      intro c u v
      simp only [LinearCRA.runVec_cons, Matrix.mulVec_smul, Matrix.mulVec_add]
      exact ⟨(ihl (M.δ q' b) c (M.updMat q' b *ᵥ u) 0).1,
        (ihl (M.δ q' b) 1 (M.updMat q' b *ᵥ u) (M.updMat q' b *ᵥ v)).2⟩
  have hsum_run : ∀ (q' : Q) (l' : List A) (f : X → X → ℝ),
      M.runVec q' (∑ i : X, f i) l' = ∑ i : X, M.runVec q' (f i) l' := by
    intro q' l' f
    refine Finset.induction_on Finset.univ ?_ ?_
    · have hzero : ∀ (q'' : Q) (l'' : List A), M.runVec q'' 0 l'' = 0 := by
        intro q'' l''
        induction l'' generalizing q'' with
        | nil => simp
        | cons b l'' ih0 => simp [ih0]
      simpa using hzero q' l'
    · intro a s ha ihs
      rw [Finset.sum_insert ha, Finset.sum_insert ha, (hlin_vec q' l' 1 _ _).2, ihs]
  have hlin_run : ∀ (q : Q) (l : List A) (x : X → ℝ),
      M.runVec q x l = ∑ i : X, x i • M.runVec q (Pi.single i 1) l := by
    intro q l x
    have hx : x = ∑ i : X, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [hsum_run]
    refine Finset.sum_congr rfl fun i _ ↦ (hlin_vec q l (x i) (Pi.single i 1) 0).1
  have hsem_lin : ∀ (q : Q) (x : X → ℝ) (w : NonemptyWord A),
      M.semanticsFrom q x w = ∑ i : X, x i * M.semanticsFrom q (Pi.single i 1) w := by
    intro q x w
    rw [M.semanticsFrom_eq, hlin_run q w.toList x]
    simp only [M.semanticsFrom_eq, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hhasSum_from : ∀ (q : Q) (x : X → ℝ),
      HasSum (fun w : NonemptyWord A ↦ M.semanticsFrom q x w) (dotProduct (t q) x) := by
    intro q x
    simp_rw [hsem_lin q x]
    have h := hasSum_sum (s := Finset.univ) fun i _ ↦ (hsumm q i).hasSum.mul_left (x i)
    simpa [dotProduct, t, mul_comm] using h
  have ht_sol : M.IsNonemptyWeightSol t := by
    intro q
    ext i
    classical
    let toW : A ⊕ (A × NonemptyWord A) → NonemptyWord A :=
      Sum.elim NonemptyWord.singleton fun p ↦ ⟨p.1 :: p.2.toList, List.cons_ne_nil _ _⟩
    let invW : NonemptyWord A → A ⊕ (A × NonemptyWord A) := fun w ↦
      match h : w.toList with
      | [a] => Sum.inl a
      | a :: b :: rest => Sum.inr (a, ⟨b :: rest, List.cons_ne_nil _ _⟩)
      | [] => absurd h w.nonempty
    let e : A ⊕ (A × NonemptyWord A) ≃ NonemptyWord A :=
      { toFun := toW
        invFun := invW
        left_inv := by
          rintro (a | ⟨a, ⟨l, hl⟩⟩)
          · simp [toW, invW, NonemptyWord.toList_singleton]
          · rcases List.exists_cons_of_ne_nil hl with ⟨b, rest, rfl⟩
            simp [toW, invW]
        right_inv := by
          rintro ⟨l, hl⟩
          rcases List.exists_cons_of_ne_nil hl with ⟨a, rest, rfl⟩
          cases rest with
          | nil =>
            ext
            simp [toW, invW]
          | cons b rest' =>
            ext
            simp [toW, invW] }
    have hfull : HasSum (fun u : A ⊕ (A × NonemptyWord A) ↦
        M.semanticsFrom q (Pi.single i 1) (e u)) (t q i) :=
      (Equiv.hasSum_iff e).mpr (hsumm q i).hasSum
    have hleft : HasSum (fun a : A ↦ M.semanticsFrom q (Pi.single i 1) (e (Sum.inl a)))
        (∑ a : A, ((M.updMat q a)ᵀ *ᵥ M.finVec (M.δ q a)) i) := by
      have heq : ∑ a : A, M.semanticsFrom q (Pi.single i 1) (e (Sum.inl a)) =
          ∑ a : A, ((M.updMat q a)ᵀ *ᵥ M.finVec (M.δ q a)) i := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [M.semanticsFrom_eq]
        simp [e, toW, NonemptyWord.toList_singleton, Matrix.mulVec, dotProduct, mul_comm]
      rw [← heq]
      exact hasSum_fintype _
    have hright : HasSum (fun p : A × NonemptyWord A ↦
        M.semanticsFrom q (Pi.single i 1) (e (Sum.inr p)))
        (∑ a : A, ((M.updMat q a)ᵀ *ᵥ t (M.δ q a)) i) := by
      have hslice : ∀ a : A, HasSum (fun w : NonemptyWord A ↦
          M.semanticsFrom q (Pi.single i 1) (e (Sum.inr (a, w))))
          (((M.updMat q a)ᵀ *ᵥ t (M.δ q a)) i) := by
        intro a
        have hstep : ∀ w : NonemptyWord A,
            M.semanticsFrom q (Pi.single i 1) (e (Sum.inr (a, w))) =
              M.semanticsFrom (M.δ q a) (M.updMat q a *ᵥ Pi.single i 1) w := by
          intro w
          rw [M.semanticsFrom_eq, M.semanticsFrom_eq]
          simp [e, toW]
        simp_rw [hstep]
        have h := hhasSum_from (M.δ q a) (M.updMat q a *ᵥ Pi.single i 1)
        have hval : dotProduct (t (M.δ q a)) (M.updMat q a *ᵥ Pi.single i 1) =
            ((M.updMat q a)ᵀ *ᵥ t (M.δ q a)) i := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          simp [dotProduct, Pi.single_apply]
        rwa [hval] at h
      have hslice_ext : ∀ a : A, HasSum
          (fun p : A × NonemptyWord A ↦
            if p.1 = a then M.semanticsFrom q (Pi.single i 1) (e (Sum.inr p)) else 0)
          (((M.updMat q a)ᵀ *ᵥ t (M.δ q a)) i) := by
        intro a
        have hinj : Function.Injective (fun w : NonemptyWord A ↦ (a, w)) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        have h1 := (hasSum_extend_zero hinj).mpr (hslice a)
        refine h1.congr_fun fun ⟨a', w⟩ ↦ ?_
        by_cases ha : a' = a
        · subst ha
          rw [hinj.extend_apply]
          simp
        · rw [Function.extend_apply' _ _ _ (by rintro ⟨_, h⟩; exact ha (Prod.mk.inj h).1.symm)]
          simp [ha]
      have hsum_prod := hasSum_sum (s := Finset.univ) fun a _ ↦ hslice_ext a
      refine hsum_prod.congr_fun fun p ↦ ?_
      simp
    have hsum_l : HasSum (fun u : A ⊕ (A × NonemptyWord A) ↦
        Sum.elim (fun a ↦ M.semanticsFrom q (Pi.single i 1) (e (Sum.inl a))) (fun _ ↦ 0) u)
        (∑ a : A, ((M.updMat q a)ᵀ *ᵥ M.finVec (M.δ q a)) i) := by
      have h := (hasSum_extend_zero (Sum.inl_injective (α := A)
        (β := A × NonemptyWord A))).mpr hleft
      refine h.congr_fun fun u ↦ ?_
      cases u with
      | inl a => rw [Sum.inl_injective.extend_apply]; rfl
      | inr p =>
        rw [Function.extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases h)]
        rfl
    have hsum_r : HasSum (fun u : A ⊕ (A × NonemptyWord A) ↦
        Sum.elim (fun _ ↦ 0) (fun p ↦ M.semanticsFrom q (Pi.single i 1) (e (Sum.inr p))) u)
        (∑ a : A, ((M.updMat q a)ᵀ *ᵥ t (M.δ q a)) i) := by
      have h := (hasSum_extend_zero (Sum.inr_injective (α := A)
        (β := A × NonemptyWord A))).mpr hright
      refine h.congr_fun fun u ↦ ?_
      cases u with
      | inl a =>
        rw [Function.extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases h)]
        rfl
      | inr p => rw [Sum.inr_injective.extend_apply]; rfl
    have hsum_both : HasSum (fun u : A ⊕ (A × NonemptyWord A) ↦
        M.semanticsFrom q (Pi.single i 1) (e u))
        ((∑ a : A, ((M.updMat q a)ᵀ *ᵥ M.finVec (M.δ q a)) i) +
          ∑ a : A, ((M.updMat q a)ᵀ *ᵥ t (M.δ q a)) i) := by
      refine (hsum_l.add hsum_r).congr_fun fun u ↦ ?_
      cases u <;> simp
    have heq := hfull.unique hsum_both
    simp only [Finset.sum_apply, Matrix.mulVec_add, Pi.add_apply, Finset.sum_add_distrib]
    exact heq
  refine ⟨ht_sol, M.isNonemptyWeightSol_iff_add_finVec.mp ht_sol, ?_⟩
  exact (hhasSum_from M.q₀ M.x₀).congr_fun fun w ↦ M.semantics_eq_semanticsFrom w

end LinearSystem

section CountAsExampleAndCounterexamples

/-- The running linear CRA example (`ex:count-as`, `fig:count-as`, `main.tex:458-471`) over
`Σ = Bool` (`true` = `a`, `false` = `b`) parameterized by `k : ℝ`. -/
noncomputable def countAsCRA (k : ℝ) : LinearCRA Bool Unit (Fin 2) where
  q₀ := ()
  x₀ := ![0, 1]
  δ _ _ := ()
  updMat _ a := if a then !![k⁻¹, k⁻¹; 0, k⁻¹] else !![k⁻¹, 0; 0, k⁻¹]
  finVec _ := ![1, 0]

/-- `countAsCRA k` is non-negative whenever `0 ≤ k`. -/
theorem countAsCRA_isNonneg {k : ℝ} (hk : 0 ≤ k) : (countAsCRA k).IsNonneg := by
  rw [LinearCRA.isNonneg_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [countAsCRA]
  · intro _ a i j
    cases a <;> fin_cases i <;> fin_cases j <;> simp [countAsCRA, inv_nonneg.mpr hk]
  · intro _ i; fin_cases i <;> simp [countAsCRA]

private lemma countAsCRA_runVec_general (k : ℝ) (l : List Bool) (x y : ℝ) :
    (countAsCRA k).runVec () ![x, y] l =
      ![(x + (l.count true : ℝ) * y) * (k⁻¹) ^ l.length, y * (k⁻¹) ^ l.length] := by
  induction l generalizing x y with
  | nil => simp
  | cons a l ih =>
    simp only [LinearCRA.runVec_cons, List.length_cons, pow_succ]
    have hq : (countAsCRA k).δ () a = () := rfl
    rw [hq]
    cases a
    · have hstep : (countAsCRA k).updMat () false *ᵥ ![x, y] = ![k⁻¹ * x, k⁻¹ * y] := by
        ext i; fin_cases i <;> simp [countAsCRA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hstep, ih]
      ext i
      fin_cases i <;> simp <;> ring
    · have hstep : (countAsCRA k).updMat () true *ᵥ ![x, y] = ![k⁻¹ * (x + y), k⁻¹ * y] := by
        ext i
        fin_cases i
        · simp [countAsCRA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [countAsCRA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hstep, ih]
      ext i
      fin_cases i <;> simp <;> ring

/-- Exact semantics of `countAsCRA k` (`main.tex:461`):
`⟦countAsCRA k⟧(w) = count_a(w) / k^|w|`. -/
theorem countAsCRA_semantics (k : ℝ) (w : NonemptyWord Bool) :
    (countAsCRA k).semantics w = (w.toList.count true : ℝ) / k ^ w.length := by
  rw [LinearCRA.semantics_eq]
  have hq : (countAsCRA k).runState () w.toList = () := rfl
  have hq0 : (countAsCRA k).q₀ = () := rfl
  have hx0 : (countAsCRA k).x₀ = ![0, 1] := rfl
  have hlen : w.length = w.toList.length := rfl
  rw [hq0, hq, hx0, countAsCRA_runVec_general]
  simp only [countAsCRA, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_add, mul_one, one_mul, zero_mul, add_zero, hlen, inv_pow, div_eq_mul_inv]

/-- Explicit closed-form solution of the `ex:count-as` linear system for every `k ≠ 0` and
`k ≠ 2` (`main.tex:466-470`): `s₁ = k / (k - 2)` and `s₂ = k / (k - 2)²`. -/
theorem countAsCRA_unique_sol {k : ℝ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    let s : Unit → Fin 2 → ℝ := fun _ ↦ ![k / (k - 2), k / (k - 2) ^ 2]
    (countAsCRA k).IsTotalWeightSol s ∧ ∀ s', (countAsCRA k).IsTotalWeightSol s' → s' = s := by
  intro s
  have hkm2 : k - 2 ≠ 0 := sub_ne_zero.mpr hk2
  have hsol_iff : ∀ s' : Unit → Fin 2 → ℝ,
      (countAsCRA k).IsTotalWeightSol s' ↔
        s' () 0 = 1 + 2 * k⁻¹ * s' () 0 ∧ s' () 1 = k⁻¹ * s' () 0 + 2 * k⁻¹ * s' () 1 := by
    intro s'
    rw [LinearCRA.isTotalWeightSol_iff]
    constructor
    · intro h
      have h0 := congrFun (h ()) 0
      have h1 := congrFun (h ()) 1
      simp only [countAsCRA, Pi.add_apply, Fintype.sum_bool, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ite_true, Bool.false_eq_true, ite_false] at h0 h1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩ ⟨⟩
      ext i
      fin_cases i <;>
        · simp [countAsCRA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linarith
  constructor
  · rw [hsol_iff]
    constructor <;> · simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  · intro s' hs'
    rw [hsol_iff] at hs'
    rcases hs' with ⟨h0, h1⟩
    have hs0 : s' () 0 = k / (k - 2) := by
      have hmul : (k - 2) * s' () 0 = k := by
        have := congrArg (k * ·) h0
        field_simp at this
        linarith
      rw [eq_div_iff hkm2]
      linarith
    have hs1 : s' () 1 = k / (k - 2) ^ 2 := by
      rw [hs0] at h1
      have hmul : (k - 2) ^ 2 * s' () 1 = k := by
        have := congrArg (k * (k - 2) * ·) h1
        field_simp at this
        linarith
      rw [eq_div_iff (pow_ne_zero 2 hkm2)]
      linarith
    ext ⟨⟩ i
    fin_cases i
    · simpa [s] using hs0
    · simpa [s] using hs1

/-- Exact total weight of `countAsCRA k` for `k > 2` (`ex:count-as`, `main.tex:465`):
`∑_{w ∈ Bool⁺} ⟦countAsCRA k⟧(w) = k / (k - 2)²`. -/
theorem countAsCRA_hasSum_of_two_lt {k : ℝ} (hk : 2 < k) :
    HasSum (countAsCRA k).semantics (k / (k - 2) ^ 2) := by
  have hk0 : k ≠ 0 := by linarith
  have hk2 : k ≠ 2 := by linarith
  have hkm2 : 0 < k - 2 := by linarith
  rcases countAsCRA_unique_sol hk0 hk2 with ⟨hs, huniq⟩
  have hs_nn : ∀ (q : Unit) (i : Fin 2), 0 ≤ ![k / (k - 2), k / (k - 2) ^ 2] i := by
    intro _ i
    fin_cases i
    · exact div_nonneg (by linarith) hkm2.le
    · exact div_nonneg (by linarith) (sq_nonneg _)
  have h := (nonnegLinearCRA_totalWeight_of_unique_nonneg_solution (countAsCRA k)
    (countAsCRA_isNonneg (by linarith)) _ hs huniq hs_nn).2
  simpa [countAsCRA, dotProduct, Fin.sum_univ_two] using h

/-- For `k = 4`, `countAsCRA 4` induces a stochastic language (`ex:count-as`, `main.tex:470`). -/
theorem countAsCRA_four_isStochastic : IsStochasticLanguage (countAsCRA 4).semantics := by
  rw [isStochasticLanguage_iff]
  refine ⟨fun w ↦ (countAsCRA 4).semantics_nonneg (countAsCRA_isNonneg (by norm_num)) w, ?_⟩
  have h := countAsCRA_hasSum_of_two_lt (k := 4) (by norm_num)
  norm_num at h
  exact h

/-- Divergence of `countAsCRA k` for `0 < k ≤ 2` (`ex:count-as`, `main.tex:465, 470`). -/
theorem countAsCRA_not_summable_of_le_two {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 2) :
    ¬ Summable (countAsCRA k).semantics := by
  intro hsumm
  have hsum_len : Summable (fun n : ℕ ↦
      ∑ w : Fin (n + 1) → Bool, (countAsCRA k).semantics (NonemptyWord.ofFn w)) := by
    have hnn : ∀ w : NonemptyWord Bool, 0 ≤ (countAsCRA k).semantics w :=
      fun w ↦ (countAsCRA k).semantics_nonneg (countAsCRA_isNonneg hk0.le) w
    exact ((hasSum_nonemptyWord_iff_sigma hnn).mp hsumm.hasSum).summable
  have hge : ∀ n : ℕ, (1 / 2 : ℝ) ≤
      ∑ w : Fin (n + 1) → Bool, (countAsCRA k).semantics (NonemptyWord.ofFn w) := by
    intro n
    have hcnt : ∑ w : Fin (n + 1) → Bool, ((List.ofFn w).count true : ℝ) =
        ((n + 1 : ℕ) : ℝ) * 2 ^ n := by
      have hcount_eq : ∀ w : Fin (n + 1) → Bool,
          ((List.ofFn w).count true : ℝ) =
            ∑ i : Fin (n + 1), if w i = true then (1 : ℝ) else 0 := by
        intro w
        have hnat : (List.ofFn w).count true = ∑ i : Fin (n + 1), if w i = true then 1 else 0 := by
          clear * -
          induction n with
          | zero =>
            simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_succ, Finset.univ_eq_empty,
              Finset.sum_empty, add_zero]
            cases w 0 <;> simp
          | succ n ih =>
            rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih (fun i ↦ w i.succ)]
            cases w 0 <;> simp [add_comm]
        exact_mod_cast hnat
      simp_rw [hcount_eq]
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin (n + 1),
          ∑ w : Fin (n + 1) → Bool, (if w i = true then (1 : ℝ) else 0) = 2 ^ n := by
        intro i
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hbij : (Finset.univ.filter fun w : Fin (n + 1) → Bool ↦ w i = true).card = 2 ^ n := by
          let e : { w : Fin (n + 1) → Bool // w i = true } ≃
              ({ j : Fin (n + 1) // j ≠ i } → Bool) :=
            { toFun := fun w j ↦ w.1 j.1
              invFun := fun f ↦
                ⟨fun j ↦ if h : j = i then true else f ⟨j, h⟩, by simp⟩
              left_inv := by
                intro w; ext j
                by_cases h : j = i
                · subst h; simp [w.2]
                · simp [h]
              right_inv := by
                intro f; ext j; simp [j.2] }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
          simp
        exact_mod_cast hbij
      simp [hcoord]
    have hval : ∑ w : Fin (n + 1) → Bool, (countAsCRA k).semantics (NonemptyWord.ofFn w) =
        ((n + 1 : ℕ) : ℝ) * 2 ^ n / k ^ (n + 1) := by
      have hrew : ∀ w : Fin (n + 1) → Bool,
          (countAsCRA k).semantics (NonemptyWord.ofFn w) =
            ((List.ofFn w).count true : ℝ) / k ^ (n + 1) := by
        intro w
        simpa [NonemptyWord.toList_ofFn, NonemptyWord.length_ofFn] using
          countAsCRA_semantics k (NonemptyWord.ofFn w)
      simp_rw [hrew, ← Finset.sum_div, hcnt]
    rw [hval, le_div_iff₀ (pow_pos hk0 _)]
    have hkpow : k ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_left₀ hk0.le hk2 _
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpow2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  have htend := hsum_len.tendsto_atTop_zero
  have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge)
  norm_num at hle0

/-- **Counterexample 1 to literal `thm:linear-system-convergence` (`main.tex:485-495`)**:
a non-negative linear CRA (`countAsCRA 1`) with `μ_{q₀}ᵀ x₀ = 0` whose linear system
`s_q = μ_q + ∑_a A_{q,a}ᵀ s_{δ(q,a)}` has a **unique** solution (`s₁ = -1, s₂ = 1`), yet
`∑_{w ∈ Σ⁺} ⟦A⟧(w)` diverges! Thus uniqueness of the solution alone does not imply convergence;
non-negativity `s ≥ 0` is essential. -/
theorem linearSystem_unique_not_implies_summable :
    ∃ (M : LinearCRA Bool Unit (Fin 2)) (s : Unit → Fin 2 → ℝ),
      M.IsNonneg ∧
      dotProduct (M.finVec M.q₀) M.x₀ = 0 ∧
      M.IsTotalWeightSol s ∧
      (∀ s', M.IsTotalWeightSol s' → s' = s) ∧
      ¬ Summable M.semantics := by
  refine ⟨countAsCRA 1, fun _ ↦ ![-1, 1], countAsCRA_isNonneg (by norm_num), ?_, ?_, ?_, ?_⟩
  · simp [countAsCRA, dotProduct, Fin.sum_univ_two]
  · have h := (countAsCRA_unique_sol (k := 1) (by norm_num) (by norm_num)).1
    norm_num at h
    exact h
  · intro s' hs'
    have h := (countAsCRA_unique_sol (k := 1) (by norm_num) (by norm_num)).2 s' hs'
    norm_num at h
    exact h
  · exact countAsCRA_not_summable_of_le_two (by norm_num) (by norm_num)

/-- **Counterexample 2 to literal `thm:linear-system-convergence` (`main.tex:485-495`)**:
even for a convergent non-negative linear CRA with a unique non-negative solution `s ≥ 0` to
`s_q = μ_q + ∑_a A_{q,a}ᵀ s_{δ(q,a)}`, the quantity `s_{q₀}ᵀ x₀` equals the `Σ*` sum
`μ_{q₀}ᵀ x₀ + ∑_{w ∈ Σ⁺} ⟦A⟧(w)`, not the `Σ⁺` sum `∑_{w ∈ Σ⁺} ⟦A⟧(w)`.
Concretely, `A = [1/2], x₀ = [1], μ = [1]` has unique non-negative solution `s = 2`, while
`∑_{w ∈ Σ⁺} ⟦A⟧(w) = ∑_{n ≥ 1} (1/2)^n = 1 ≠ 2`. -/
theorem linearSystem_sum_nonempty_shift_counterexample :
    ∃ (M : LinearCRA Unit Unit Unit) (s : Unit → Unit → ℝ),
      M.IsNonneg ∧
      M.IsTotalWeightSol s ∧
      (∀ s', M.IsTotalWeightSol s' → s' = s) ∧
      (∀ q i, 0 ≤ s q i) ∧
      HasSum M.semantics 1 ∧
      dotProduct (s M.q₀) M.x₀ = 2 := by
  let M : LinearCRA Unit Unit Unit :=
    { q₀ := ()
      x₀ := fun _ ↦ 1
      δ := fun _ _ ↦ ()
      updMat := fun _ _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      finVec := fun _ _ ↦ 1 }
  let s : Unit → Unit → ℝ := fun _ _ ↦ 2
  have hnn : M.IsNonneg := LinearCRA.isNonneg_iff.mpr
    ⟨fun _ ↦ by norm_num, fun _ _ _ _ ↦ by simp [M], fun _ _ ↦ by norm_num⟩
  have hsol : M.IsTotalWeightSol s := by
    intro ⟨⟩; ext ⟨⟩
    simp [M, s, Matrix.mulVec, dotProduct]
    norm_num
  have huniq : ∀ s', M.IsTotalWeightSol s' → s' = s := by
    intro s' hs'
    ext ⟨⟩ ⟨⟩
    have h0 := congrFun (hs' ()) ()
    have h0' : s' () () = 1 + (1 / 2 : ℝ) * s' () () := by
      simpa [M, Matrix.mulVec, dotProduct, Function.swap] using h0
    simp only [s]
    linarith
  have hhas : HasSum M.semantics 1 := by
    have h := (nonnegLinearCRA_totalWeight_of_unique_nonneg_solution M hnn s hsol huniq
      (fun _ _ ↦ by norm_num)).2
    have hval : dotProduct (s M.q₀ - M.finVec M.q₀) M.x₀ = 1 := by
      simp [M, s, dotProduct]; norm_num
    rwa [hval] at h
  refine ⟨M, s, hnn, hsol, huniq, fun _ _ ↦ by norm_num, hhas, ?_⟩
  simp [M, s, dotProduct]

end CountAsExampleAndCounterexamples

section SynchronizedProductAndGaussianElimination

variable {A Q X Q_R : Type*}

/-- Synchronized product `M × B` of a linear CRA `M` and a `DFA` `B` (`main.tex:506-513`). -/
def LinearCRA.prodDFA (M : LinearCRA A Q X) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)] : LinearCRA A (Q × Q_R) X where
  q₀ := (M.q₀, B.start)
  x₀ := M.x₀
  δ p a := (M.δ p.1 a, B.step p.2 a)
  updMat p a := M.updMat p.1 a
  finVec p := if p.2 ∈ B.accept then M.finVec p.1 else 0

/-- Synchronized product preserves non-negativity. -/
theorem LinearCRA.prodDFA_isNonneg (M : LinearCRA A Q X) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)] (hM : M.IsNonneg) :
    (M.prodDFA B).IsNonneg := by
  rw [LinearCRA.isNonneg_iff] at hM ⊢
  refine ⟨hM.1, fun p a i j ↦ hM.2.1 p.1 a i j, fun p i ↦ ?_⟩
  unfold LinearCRA.prodDFA
  dsimp only
  split_ifs
  · exact hM.2.2 p.1 i
  · exact le_rfl

private lemma LinearCRA.prodDFA_runState (M : LinearCRA A Q X) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)] (q : Q) (r : Q_R) (l : List A) :
    (M.prodDFA B).runState (q, r) l = (M.runState q l, B.evalFrom r l) := by
  induction l generalizing q r with
  | nil => simp
  | cons a l ih =>
    simp only [LinearCRA.runState_cons, DFA.evalFrom_cons]
    exact ih (M.δ q a) (B.step r a)

private lemma LinearCRA.prodDFA_runVec [Fintype X] (M : LinearCRA A Q X) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)] (q : Q) (r : Q_R) (x : X → ℝ) (l : List A) :
    (M.prodDFA B).runVec (q, r) x l = M.runVec q x l := by
  induction l generalizing q r x with
  | nil => simp
  | cons a l ih =>
    simp only [LinearCRA.runVec_cons]
    exact ih (M.δ q a) (B.step r a) (M.updMat q a *ᵥ x)

/-- Semantics of the synchronized product `M.prodDFA B` (`main.tex:508-512`):
`⟦M × B⟧(w) = ⟦M⟧(w)` if `w ∈ L(B)` and `0` otherwise. -/
theorem LinearCRA.semantics_prodDFA [Fintype X] (M : LinearCRA A Q X) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)] (w : NonemptyWord A) :
    (M.prodDFA B).semantics w = if B.eval w.toList ∈ B.accept then M.semantics w else 0 := by
  rw [LinearCRA.semantics_eq, LinearCRA.semantics_eq]
  change dotProduct ((M.prodDFA B).finVec ((M.prodDFA B).runState (M.q₀, B.start) w.toList))
      ((M.prodDFA B).runVec (M.q₀, B.start) M.x₀ w.toList) = _
  rw [M.prodDFA_runState, M.prodDFA_runVec]
  simp only [LinearCRA.prodDFA, DFA.eval]
  split_ifs with h <;> simp [h]

/-- Total weight of `M` restricted to the regular language accepted by `B` equals the total
weight of the synchronized product `M.prodDFA B` (`main.tex:515-516`). -/
theorem LinearCRA.hasSum_regular_iff_prodDFA [Fintype X] (M : LinearCRA A Q X) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)] (c : ℝ) :
    HasSum (fun w : { w : NonemptyWord A // w.toList ∈ B.accepts } ↦ M.semantics w.1) c ↔
      HasSum (M.prodDFA B).semantics c := by
  have hfun : (M.prodDFA B).semantics =
      Function.extend (Subtype.val : { w : NonemptyWord A // w.toList ∈ B.accepts } → _)
        (fun w ↦ M.semantics w.1) 0 := by
    ext w
    rw [M.semantics_prodDFA]
    by_cases h : w.toList ∈ B.accepts
    · have hev : B.eval w.toList ∈ B.accept := B.mem_accepts.mp h
      simp only [hev, ↓reduceIte]
      have hw : w = (⟨w, h⟩ : { u : NonemptyWord A // u.toList ∈ B.accepts }).1 := rfl
      conv_rhs => rw [hw]
      rw [Subtype.val_injective.extend_apply]
    · have hev : B.eval w.toList ∉ B.accept := fun h' ↦ h (B.mem_accepts.mpr h')
      simp only [hev, ↓reduceIte]
      have hnot : ¬∃ u : { u : NonemptyWord A // u.toList ∈ B.accepts }, u.1 = w := by
        rintro ⟨⟨u, hu⟩, rfl⟩; exact h hu
      rw [Function.extend_apply' _ _ _ hnot]
      rfl
  rw [hfun]
  exact (hasSum_extend_zero Subtype.val_injective).symm

/-- Recursive Gaussian elimination with pivoting over an arbitrary field `K`, returning
`(solution, arithmetic_operation_count)`. -/
def gaussElim {K : Type*} [Field K] [DecidableEq K] :
    ∀ n : ℕ, Matrix (Fin n) (Fin n) K → (Fin n → K) → Option (Fin n → K) × ℕ
  | 0, _, _ => (some Fin.elim0, 0)
  | n + 1, A, b =>
    if h : ∃ i : Fin (n + 1), A i 0 ≠ 0 then
      let p : Fin (n + 1) := Fin.find (fun i : Fin (n + 1) ↦ A i 0 ≠ 0) h
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 p
      let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.submatrix A σ id
      let b' : Fin (n + 1) → K := b ∘ σ
      let piv : K := A' 0 0
      let fac : Fin n → K := fun i ↦ A' i.succ 0 / piv
      let A_sub : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun i j ↦ A' i.succ j.succ - fac i * A' 0 j.succ
      let b_sub : Fin n → K := fun i ↦ b' i.succ - fac i * b' 0
      let elimOps : ℕ := 2 * n * n + 3 * n
      let recRes := gaussElim n A_sub b_sub
      match recRes.1 with
      | none => (none, recRes.2 + elimOps)
      | some x_sub =>
        let x0 : K := (b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j) / piv
        (some (Fin.cons x0 x_sub), recRes.2 + elimOps + (2 * n + 1))
    else
      (none, 0)

/-- Cubic arithmetic-operation upper bound `≤ 3 * n ^ 3` for `gaussElim` (`main.tex:516`). -/
theorem gaussElim_ops_le_cubic {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (gaussElim n A b).2 ≤ 3 * n ^ 3 := by
  induction n with
  | zero => simp [gaussElim]
  | succ n ih =>
    unfold gaussElim
    by_cases hfind : ∃ i : Fin (n + 1), A i 0 ≠ 0
    · simp only [hfind, ↓reduceDIte]
      set p : Fin (n + 1) := Fin.find (fun i : Fin (n + 1) ↦ A i 0 ≠ 0) hfind
      set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.submatrix A (Equiv.swap 0 p) id
      set b' : Fin (n + 1) → K := b ∘ Equiv.swap 0 p
      set fac : Fin n → K := fun i ↦ A' i.succ 0 / A' 0 0
      set A_sub : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun i j ↦ A' i.succ j.succ - fac i * A' 0 j.succ
      set b_sub : Fin n → K := fun i ↦ b' i.succ - fac i * b' 0
      have hrec := ih A_sub b_sub
      cases hsub : (gaussElim n A_sub b_sub).1 with
      | none =>
        dsimp only
        nlinarith
      | some x_sub =>
        dsimp only
        nlinarith
    · simp [hfind]

private lemma elim_step_iff {K : Type*} [Field K] {n : ℕ}
    (A' : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (b' : Fin (n + 1) → K)
    (hpiv : A' 0 0 ≠ 0) (x0 : K) (x_sub : Fin n → K) :
    let fac : Fin n → K := fun i ↦ A' i.succ 0 / A' 0 0
    let A_sub : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦ A' i.succ j.succ - fac i * A' 0 j.succ
    let b_sub : Fin n → K := fun i ↦ b' i.succ - fac i * b' 0
    A' *ᵥ Fin.cons x0 x_sub = b' ↔
      (A_sub *ᵥ x_sub = b_sub ∧ x0 = (b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j) / A' 0 0) := by
  intro fac A_sub b_sub
  have hrow0 : (A' *ᵥ Fin.cons x0 x_sub) 0 = b' 0 ↔
      x0 = (b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j) / A' 0 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · intro h
      rw [eq_div_iff hpiv]
      linear_combination h
    · intro h
      rw [h, mul_div_cancel₀ _ hpiv]
      ring
  constructor
  · intro h
    have hx0 : x0 = (b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j) / A' 0 0 :=
      hrow0.mp (congrFun h 0)
    refine ⟨?_, hx0⟩
    ext i
    have hi := congrFun h i.succ
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hi
    simp only [A_sub, b_sub, fac, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have h0 : A' 0 0 * x0 = b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j := by
      rw [hx0, mul_div_cancel₀ _ hpiv]
    have h1 : A' i.succ 0 / A' 0 0 * (A' 0 0 * x0) = A' i.succ 0 * x0 := by
      field_simp
    linear_combination hi - A' i.succ 0 / A' 0 0 * h0 + h1
  · rintro ⟨hsub, hx0⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · exact hrow0.mpr hx0
    · intro k
      have hk := congrFun hsub k
      simp only [A_sub, b_sub, fac, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hk
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have h0 : A' 0 0 * x0 = b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j := by
        rw [hx0, mul_div_cancel₀ _ hpiv]
      have h1 : A' k.succ 0 / A' 0 0 * (A' 0 0 * x0) = A' k.succ 0 * x0 := by
        field_simp
      linear_combination hk + A' k.succ 0 / A' 0 0 * h0 - h1

/-- Exactness of `gaussElim`: for any nonsingular matrix `A` (`IsUnit A.det`), `gaussElim n A b`
returns `some x` satisfying `A *ᵥ x = b`. -/
theorem gaussElim_spec_of_isUnit {K : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det) (b : Fin n → K) :
    ∃ x, (gaussElim n A b).1 = some x ∧ A *ᵥ x = b := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hmul := congrArg (A⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA] using hmul
  clear hA
  induction n with
  | zero =>
    exact ⟨Fin.elim0, by simp [gaussElim], by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    have hcol : ∃ i : Fin (n + 1), A i 0 ≠ 0 := by
      by_contra h
      push Not at h
      have hzero : A *ᵥ Pi.single 0 (1 : K) = A *ᵥ 0 := by
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, h i]
      have hcontra := congrFun (hinj hzero) 0
      simp at hcontra
    set p : Fin (n + 1) := Fin.find (fun i : Fin (n + 1) ↦ A i 0 ≠ 0) hcol
    have hp : A p 0 ≠ 0 := Fin.find_spec hcol
    set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 p
    set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.submatrix A σ id
    set b' : Fin (n + 1) → K := b ∘ σ
    have hpiv : A' 0 0 ≠ 0 := by
      simpa [A', σ, Matrix.submatrix_apply] using hp
    set fac : Fin n → K := fun i ↦ A' i.succ 0 / A' 0 0
    set A_sub : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦ A' i.succ j.succ - fac i * A' 0 j.succ
    set b_sub : Fin n → K := fun i ↦ b' i.succ - fac i * b' 0
    have hswap_iff : ∀ (v : Fin (n + 1) → K) (rhs : Fin (n + 1) → K),
        A *ᵥ v = rhs ↔ A' *ᵥ v = rhs ∘ σ := by
      intro v rhs
      constructor
      · intro h; ext i; exact congrFun h (σ i)
      · intro h; ext i
        have hi := congrFun h (σ.symm i)
        simpa [A', Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using hi
    have hinj_sub : Function.Injective A_sub.mulVec := by
      intro u v huv
      have hdiff : A_sub *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      let d0 : K := (0 - ∑ j : Fin n, A' 0 j.succ * (u - v) j) / A' 0 0
      have hA'0 : A' *ᵥ Fin.cons d0 (u - v) = 0 := by
        refine (elim_step_iff A' 0 hpiv d0 (u - v)).mpr ⟨?_, rfl⟩
        ext i
        simpa [A_sub, fac] using congrFun hdiff i
      have hA0 : A *ᵥ Fin.cons d0 (u - v) = A *ᵥ 0 := by
        rw [Matrix.mulVec_zero, hswap_iff]
        exact hA'0
      have hcons0 := hinj hA0
      ext j
      have hj := congrFun hcons0 j.succ
      simp only [Fin.cons_succ, Pi.zero_apply, Pi.sub_apply] at hj
      exact sub_eq_zero.mp hj
    rcases ih A_sub b_sub hinj_sub with ⟨x_sub, hrec, hx_sub⟩
    let x0 : K := (b' 0 - ∑ j : Fin n, A' 0 j.succ * x_sub j) / A' 0 0
    refine ⟨Fin.cons x0 x_sub, ?_, ?_⟩
    · unfold gaussElim
      simp only [hcol, ↓reduceDIte]
      change (match (gaussElim n A_sub b_sub).1 with
        | none => (none, (gaussElim n A_sub b_sub).2 + (2 * n * n + 3 * n))
        | some xs =>
          (some (Fin.cons (α := fun _ : Fin (n + 1) ↦ K)
            ((b' 0 - ∑ j : Fin n, A' 0 j.succ * xs j) / A' 0 0) xs),
            (gaussElim n A_sub b_sub).2 + (2 * n * n + 3 * n) + (2 * n + 1))).1 = _
      rw [hrec]
    · rw [hswap_iff]
      exact (elim_step_iff A' b' hpiv x0 x_sub).mpr ⟨hx_sub, rfl⟩

/-- **Regular-Language Weight Theorem (`main.tex:501-517`)**:
given a finite non-negative linear CRA `M` and a finite `DFA` `B` accepting a regular language
`R`, when the synchronized-product linear system `(1 - (M × B).stepMatrix)` is nonsingular and
its unique solution `s` is non-negative, Gaussian elimination on the `n`-dimensional reindexed
system (`n = |Q| * |X| * |Q_R|`) computes `s` in at most `3 * (|Q| * |X| * |Q_R|) ^ 3` field
operations and yields the exact regular-language weight `∑_{w ∈ R} ⟦M⟧(w)`. -/
theorem regularWeight_gaussElim_cubic
    [Fintype A] [Fintype Q] [Fintype X] [Fintype Q_R]
    [DecidableEq Q] [DecidableEq X] [DecidableEq Q_R]
    (M : LinearCRA A Q X) (hM : M.IsNonneg) (B : DFA A Q_R)
    [DecidablePred (· ∈ B.accept)]
    (e : ((Q × Q_R) × X) ≃ Fin (Fintype.card Q * Fintype.card X * Fintype.card Q_R))
    (hdet : IsUnit
      (Matrix.reindex e e (1 - (M.prodDFA B).stepMatrix)).det)
    (hsol_nn : ∀ s : Q × Q_R → X → ℝ, (M.prodDFA B).IsTotalWeightSol s → ∀ q i, 0 ≤ s q i) :
    let n := Fintype.card Q * Fintype.card X * Fintype.card Q_R
    let A_mat := Matrix.reindex e e (1 - (M.prodDFA B).stepMatrix)
    let b_vec := (M.prodDFA B).finFlat ∘ e.symm
    ∃ x : Fin n → ℝ,
      (gaussElim n A_mat b_vec).1 = some x ∧
      (gaussElim n A_mat b_vec).2 ≤ 3 * n ^ 3 ∧
      HasSum (fun w : { w : NonemptyWord A // w.toList ∈ B.accepts } ↦ M.semantics w.1)
        (dotProduct (fun i ↦ x (e ((M.q₀, B.start), i)) - (M.prodDFA B).finVec (M.q₀, B.start) i)
          M.x₀) := by
  intro n A_mat b_vec
  rcases gaussElim_spec_of_isUnit n A_mat hdet b_vec with ⟨x, hge, hAx⟩
  refine ⟨x, hge, gaussElim_ops_le_cubic n A_mat b_vec, ?_⟩
  let s : Q × Q_R → X → ℝ := fun q i ↦ x (e (q, i))
  have hunc_s : Function.uncurry s = x ∘ e := by ext ⟨q, i⟩; rfl
  have hs : (M.prodDFA B).IsTotalWeightSol s := by
    rw [(M.prodDFA B).isTotalWeightSol_iff_matrix, hunc_s]
    ext p
    have hp := congrFun hAx (e p)
    simp only [A_mat, b_vec, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Function.comp_apply, Equiv.symm_apply_apply] at hp
    exact hp
  have huniq : ∀ s', (M.prodDFA B).IsTotalWeightSol s' → s' = s := by
    intro s' hs'
    have hm := (M.prodDFA B).isTotalWeightSol_iff_matrix.mp hs'
    have hAx' : A_mat *ᵥ (Function.uncurry s' ∘ e.symm) = b_vec := by
      ext k
      have hk := congrFun hm (e.symm k)
      have hcomp : (Function.uncurry s' ∘ e.symm) ∘ e = Function.uncurry s' := by
        ext p; simp
      simpa [A_mat, b_vec, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, hcomp] using hk
    have hmul : A_mat *ᵥ (Function.uncurry s' ∘ e.symm) = A_mat *ᵥ x := hAx'.trans hAx.symm
    have heq := congrArg (A_mat⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at heq
    ext q i
    have hqi := congrFun heq (e (q, i))
    simpa [s] using hqi
  have hprod := (nonnegLinearCRA_totalWeight_of_unique_nonneg_solution (M.prodDFA B)
    (M.prodDFA_isNonneg B hM) s hs huniq (hsol_nn s hs)).2
  exact (M.hasSum_regular_iff_prodDFA B _).mpr hprod

end SynchronizedProductAndGaussianElimination

end

end Papers.arxiv_2508_03826
