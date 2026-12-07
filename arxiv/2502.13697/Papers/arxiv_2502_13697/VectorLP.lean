module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, Dominikus Noll, "Linear
   programming for finite-horizon vector-valued Markov decision processes", arXiv:2502.13697,
   https://arxiv.org/abs/2502.13697v3, DOI: https://doi.org/10.61208/pjo-2025-028. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2502_13697.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Standard-Form Vector Linear Programming Theory

General standard-form LP and vector LP (vLP) theory over `lpFeasibleSet A b = {x | A *ᵥ x = b ∧
0 ≤ x}` used in Mifrani and Noll's finite-horizon vMDP framework:

1. Standard-form polyhedron convexity, closedness, bridge to `TauCeti.polyhedron`, active-constraint
   and column-independence extreme-point characterizations, vertex finiteness, and support bound.
2. LP bases (`IsLPBasis`), submatrices (`basisSubmatrix`, `nonbasicSubmatrix`), basis inverse
   (`basisEquiv`, `basisInv`), `basicSolution`, `IsBasicFeasibleFor`, `IsBFS`, `IsNonDegenerateBFS`,
   and the BFS ↔ extreme point equivalence under full row rank.
3. Scalar LP optimal vertex attainment, boundedness-to-attainment via strong LP duality, and
   Lemma 4.1 existence of efficient solutions, extreme points, and BFS.
4. Evans–Steuer Corollary 1.4 positive-weight scalarization equivalence via Fourier–Motzkin duality.
5. Evans–Steuer Lemma 2.4 auxiliary LP efficiency test (Theorem 7.2 `\label{thm_cor22}` and
   Remark 7.3) via `reducedObjMatrix`, `tableauMatrix`, `evansSteuerAuxFeasible`, and
   `evansSteuerNondegObjSet`.
6. KKT reduced-cost optimality conditions (`(\ref{KKT})`) via `reducedCostVec` for both
   non-degenerate and arbitrary (possibly degenerate) basic feasible solutions.

## Main declarations

- `lpFeasibleSet`, `convex_lpFeasibleSet`, `isClosed_lpFeasibleSet`,
  `lpFeasibleSet_eq_tauCeti_polyhedron`, `mem_extremePoints_lpFeasibleSet_iff`,
  `mem_extremePoints_lpFeasibleSet_iff_linearIndependent`, `finite_extremePoints_lpFeasibleSet`,
  `card_support_le_of_mem_extremePoints`.
- `IsLPBasis`, `basisSubmatrix`, `nonbasicSubmatrix`, `IsLPBasis.bijective_mulVecLin`,
  `basisEquiv`, `basisInv`, `basicSolution`, `IsBasicFeasibleFor`, `IsBFS`, `IsNonDegenerateBFS`,
  `IsBFS.mem_extremePoints`, `mem_extremePoints_iff_isBFS`.
- `exists_extremePoint_maximizing_of_maximizing`, `exists_isBFS_maximizing_of_maximizing`,
  `exists_isMaxOn_of_bddAbove`, `exists_isEfficientSol_vLP`, `exists_efficient_extremePoint_vLP`,
  `exists_efficient_isBFS_vLP`.
- `isEfficientSol_vLP_of_pos_weight`, `isEfficientSol_vLP_iff_exists_pos_weight`.
- `reducedObjMatrix`, `tableauMatrix`, `evansSteuerAuxFeasible`, `evansSteuerAuxFeasible_zero`,
  `evansSteuerAuxObjSet`, `bddAbove_evansSteuerAuxObjSet_iff_isGreatest_zero`,
  `isEfficientSol_vLP_iff_evansSteuerAux_bddAbove`, `evansSteuerNondegObjSet`,
  `isEfficientSol_vLP_iff_evansSteuerNondeg_bddAbove`.
- `reducedCostVec`, `reducedCostVec_eq`, `isMaxOn_of_reducedCostVec_nonneg`,
  `isMaxOn_iff_reducedCostVec_nonneg_of_nondegenerate`, `isMaxOn_iff_exists_degenerateKKT`.

## Source correspondence

Corresponds to Section 4 (Lemma 4.1 `\label{existence}`, Evans–Steuer Corollary 1.4, and LP
basis terminology) and Section 7 (Theorem 7.2 `\label{thm_cor22}`, Remark 7.3, and KKT condition
`(\ref{KKT})`) of `pjo-sample_1_.tex` (`arXiv:2502.13697`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_13697

/-! ### Private Helpers -/

private lemma exists_pos_step_nonneg {n : Type*} [Finite n] {x d : n → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hd : ∀ j, x j = 0 → 0 ≤ d j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 0 ≤ x j + t * d j := by
  classical
  have := Fintype.ofFinite n
  let S : ℝ := ∑ j : n, if 0 < x j then |d j| / x j else 0
  have hterm : ∀ j : n, 0 ≤ (if 0 < x j then |d j| / x j else 0) := fun j ↦ by
    split_ifs with h
    · exact div_nonneg (abs_nonneg _) h.le
    · exact le_rfl
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hterm j
  refine ⟨(1 + S)⁻¹, inv_pos.mpr (by linarith), fun j ↦ ?_⟩
  rcases (hx j).eq_or_lt with hxj | hxj
  · rw [← hxj, zero_add]; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (hd j hxj.symm)
  · have hle : |d j| / x j ≤ S := by
      simpa [S, hxj] using Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ j)
    rw [div_le_iff₀ hxj] at hle
    have hmul : (1 + S)⁻¹ * |d j| ≤ x j := by
      rw [inv_mul_le_iff₀ (by linarith)]; nlinarith [hxj.le, abs_nonneg (d j)]
    have hneg : -(1 + S)⁻¹ * |d j| ≤ (1 + S)⁻¹ * d j := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (d j))
        (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 + S))
      linarith
    linarith

private lemma transpose_mulVec_dotProduct {p n : Type*} [Fintype p] [Fintype n]
    (M : Matrix p n ℝ) (u : p → ℝ) (x : n → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-! ### 1. Standard-Form Polyhedron and Extreme Points -/

section StandardPolyhedron

variable {m n : Type*}

/-- The standard-form linear programming feasible polyhedron `{x | A *ᵥ x = b ∧ 0 ≤ x}`. -/
def lpFeasibleSet [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | LinearProgramming.IsPrimalFeasible A b x}

/-- Definitional equality for `lpFeasibleSet`. -/
theorem lpFeasibleSet_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    lpFeasibleSet A b = {x | LinearProgramming.IsPrimalFeasible A b x} := by rfl

/-- Membership characterization for `lpFeasibleSet`. -/
@[simp]
theorem mem_lpFeasibleSet_iff [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ lpFeasibleSet A b ↔ A *ᵥ x = b ∧ ∀ j, 0 ≤ x j := by
  rw [lpFeasibleSet_def, Set.mem_ofPred_eq, LinearProgramming.isPrimalFeasible_iff]

/-- Bridge expressing `lpFeasibleSet A b` as a `TauCeti.polyhedron` over `m ⊕ m ⊕ n`. -/
theorem lpFeasibleSet_eq_tauCeti_polyhedron [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    lpFeasibleSet A b =
      TauCeti.polyhedron
        (Sum.elim (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin)
          (Sum.elim (fun i ↦ -(LinearMap.proj i ∘ₗ A.mulVecLin))
            (fun j ↦ (LinearMap.proj j : Module.Dual ℝ (n → ℝ)))))
        (Sum.elim b (Sum.elim (-b) 0)) := by
  ext x
  rw [mem_lpFeasibleSet_iff, TauCeti.mem_polyhedron, Sum.forall, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.coe_comp, Function.comp_apply,
    Matrix.mulVecLin_apply, LinearMap.coe_proj, Function.eval, LinearMap.neg_apply, Pi.neg_apply,
    Pi.zero_apply, neg_le_neg_iff]
  exact ⟨fun ⟨hAx, hx0⟩ ↦ ⟨fun i ↦ (congrFun hAx i).ge, fun i ↦ (congrFun hAx i).le, hx0⟩,
    fun ⟨hge, hle, hx0⟩ ↦ ⟨funext fun i ↦ le_antisymm (hle i) (hge i), hx0⟩⟩

/-- Every standard-form LP feasible set is convex. -/
theorem convex_lpFeasibleSet [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (lpFeasibleSet A b) := by
  rw [lpFeasibleSet_eq_tauCeti_polyhedron]; exact TauCeti.convex_polyhedron

/-- Every standard-form LP feasible set is closed in the product topology on `n → ℝ`. -/
theorem isClosed_lpFeasibleSet [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (lpFeasibleSet A b) := by
  have heq : lpFeasibleSet A b =
      (⋂ i : m, {x : n → ℝ | (A *ᵥ x) i = b i}) ∩ (⋂ j : n, {x : n → ℝ | 0 ≤ x j}) := by
    ext x; simp [funext_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_)
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : n → ℝ ↦ (A *ᵥ x) i) = ℓ := by ext x; simp [ℓ, Matrix.mulVec, dotProduct]
  exact isClosed_eq (hℓ ▸ ℓ.continuous) continuous_const

/-- Active-constraint characterization of extreme points of `lpFeasibleSet A b`. -/
theorem mem_extremePoints_lpFeasibleSet_iff [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ↔
      LinearProgramming.IsPrimalFeasible A b x ∧
        ∀ w : n → ℝ, A *ᵥ w = 0 → (∀ j, x j = 0 → w j = 0) → w = 0 := by
  rw [lpFeasibleSet_eq_tauCeti_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff,
    ← lpFeasibleSet_eq_tauCeti_polyhedron, lpFeasibleSet_def, Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ forall_congr' fun w ↦ ?_
  have hact :
      (∀ r ∈ TauCeti.activeSet
          (Sum.elim (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin)
            (Sum.elim (fun i ↦ -(LinearMap.proj i ∘ₗ A.mulVecLin))
              (fun j ↦ (LinearMap.proj j : Module.Dual ℝ (n → ℝ)))))
          (Sum.elim b (Sum.elim (-b) 0)) x,
        Sum.elim (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin)
          (Sum.elim (fun i ↦ -(LinearMap.proj i ∘ₗ A.mulVecLin))
            (fun j ↦ (LinearMap.proj j : Module.Dual ℝ (n → ℝ)))) r w = 0) ↔
        A *ᵥ w = 0 ∧ ∀ j, x j = 0 → w j = 0 := by
    rw [Sum.forall, Sum.forall]
    simp only [TauCeti.mem_activeSet, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_comp,
      Function.comp_apply, Matrix.mulVecLin_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.neg_apply, Pi.neg_apply, Pi.zero_apply, neg_inj, neg_eq_zero, funext_iff]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨fun i ↦ h1 i (congrFun hx.mulVec_eq i), h3⟩,
      fun ⟨hAw, hsupp⟩ ↦ ⟨fun i _ ↦ hAw i, fun i _ ↦ hAw i, hsupp⟩⟩
  rw [hact, and_imp]

/-- Column linear-independence characterization of extreme points of `lpFeasibleSet A b`. -/
theorem mem_extremePoints_lpFeasibleSet_iff_linearIndependent [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ↔
      LinearProgramming.IsPrimalFeasible A b x ∧
        LinearIndependent ℝ (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.1) := by
  classical
  rw [mem_extremePoints_lpFeasibleSet_iff, Fintype.linearIndependent_iff]
  refine and_congr_right fun _ ↦ ⟨fun hker g hg j ↦ ?_, fun hli w hAw hsupp ↦ ?_⟩
  · let w : n → ℝ := fun k ↦ if hk : x k ≠ 0 then g ⟨k, hk⟩ else 0
    have hAw : A *ᵥ w = 0 := funext fun i ↦ by
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun k : n ↦ x k ≠ 0)]
      have h0 : ∑ k : {k : n // ¬ x k ≠ 0}, A i k.1 * w k.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [w, k.2]
      rw [h0, add_zero]
      trans ∑ k : {k : n // x k ≠ 0}, g k * A i k.1
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [w, k.2, mul_comm]
      · exact hi
    simpa [w, j.2] using congrFun (hker w hAw fun k hk ↦ by simp [w, hk]) j.1
  · have hg : ∑ j : {j : n // x j ≠ 0}, w j.1 • (fun i : m ↦ A i j.1) = 0 := funext fun i ↦ by
      have hi := congrFun hAw i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      rw [← Fintype.sum_subtype_add_sum_subtype (fun k : n ↦ x k ≠ 0)] at hi
      have h0 : ∑ k : {k : n // ¬ x k ≠ 0}, A i k.1 * w k.1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hsupp k.1 (Classical.not_not.mp k.2)]
      rw [h0, add_zero] at hi
      simpa [Finset.sum_apply, mul_comm] using hi
    ext j
    by_cases hxj : x j = 0
    · exact hsupp j hxj
    · exact hli (fun k ↦ w k.1) hg ⟨j, hxj⟩

/-- Every standard-form LP feasible polyhedron has finitely many extreme points. -/
theorem finite_extremePoints_lpFeasibleSet [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (Set.extremePoints ℝ (lpFeasibleSet A b)).Finite := by
  classical
  let supp : Set.extremePoints ℝ (lpFeasibleSet A b) → Finset n :=
    fun x ↦ Finset.univ.filter fun j ↦ x.1 j ≠ 0
  have hinj : Function.Injective supp := fun x y hxy ↦ Subtype.ext <| by
    obtain ⟨hx_feas, hx_ker⟩ := mem_extremePoints_lpFeasibleSet_iff.mp x.2
    obtain ⟨hy_feas, _⟩ := mem_extremePoints_lpFeasibleSet_iff.mp y.2
    refine sub_eq_zero.mp (hx_ker (x.1 - y.1)
      (by rw [Matrix.mulVec_sub, hx_feas.mulVec_eq, hy_feas.mulVec_eq, sub_self]) fun j hxj ↦ ?_)
    have hmem : j ∉ supp x := by simp [supp, hxj]
    rw [hxy] at hmem
    have hyj : y.1 j = 0 := by simpa [supp] using hmem
    simp [hxj, hyj]
  have : Finite (Set.extremePoints ℝ (lpFeasibleSet A b)) := Finite.of_injective supp hinj
  exact Set.toFinite _

/-- Every extreme point of `lpFeasibleSet A b` has at most `Fintype.card m` nonzero coordinates. -/
theorem card_support_le_of_mem_extremePoints [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} [DecidablePred fun j ↦ x j ≠ 0]
    (hx : x ∈ Set.extremePoints ℝ (lpFeasibleSet A b)) :
    (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ Fintype.card m := by
  have hli := (mem_extremePoints_lpFeasibleSet_iff_linearIndependent.mp hx).2
  have hle := hli.fintype_card_le_finrank
  rwa [Module.finrank_pi, Fintype.card_subtype] at hle

end StandardPolyhedron

/-! ### 2. LP Bases, Basic Solutions, and Basic Feasible Solutions -/

section LPBasis

variable {m n : Type*}

/-- A subset `B : Finset n` is an LP basis for `A : Matrix m n ℝ` if `|B| = |m|` and the columns
of `A` indexed by `B` are linearly independent over `ℝ`. -/
def IsLPBasis [Fintype m] (A : Matrix m n ℝ) (B : Finset n) : Prop :=
  B.card = Fintype.card m ∧ LinearIndependent ℝ (fun j : B ↦ fun i : m ↦ A i j.1)

/-- Definitional equality for `IsLPBasis`. -/
theorem isLPBasis_def [Fintype m] (A : Matrix m n ℝ) (B : Finset n) :
    IsLPBasis A B =
      (B.card = Fintype.card m ∧ LinearIndependent ℝ (fun j : B ↦ fun i : m ↦ A i j.1)) := by rfl

/-- Characterization of `IsLPBasis`. -/
theorem isLPBasis_iff [Fintype m] {A : Matrix m n ℝ} {B : Finset n} :
    IsLPBasis A B ↔
      B.card = Fintype.card m ∧ LinearIndependent ℝ (fun j : B ↦ fun i : m ↦ A i j.1) := by rfl

/-- The `m × B` basic submatrix `A_B` formed by the columns of `A` in `B`. -/
def basisSubmatrix (A : Matrix m n ℝ) (B : Finset n) : Matrix m B ℝ :=
  A.submatrix id Subtype.val

/-- Definitional equality for `basisSubmatrix`. -/
theorem basisSubmatrix_def (A : Matrix m n ℝ) (B : Finset n) :
    basisSubmatrix A B = A.submatrix id Subtype.val := by rfl

/-- Entrywise evaluation of `basisSubmatrix`. -/
@[simp]
theorem basisSubmatrix_apply (A : Matrix m n ℝ) (B : Finset n) (i : m) (j : B) :
    basisSubmatrix A B i j = A i j.1 := by rfl

/-- The `m × N` nonbasic submatrix `A_N` formed by the columns of `A` outside `B`. -/
def nonbasicSubmatrix (A : Matrix m n ℝ) (B : Finset n) : Matrix m {j : n // j ∉ B} ℝ :=
  A.submatrix id Subtype.val

/-- Definitional equality for `nonbasicSubmatrix`. -/
theorem nonbasicSubmatrix_def (A : Matrix m n ℝ) (B : Finset n) :
    nonbasicSubmatrix A B = A.submatrix id Subtype.val := by rfl

/-- Entrywise evaluation of `nonbasicSubmatrix`. -/
@[simp]
theorem nonbasicSubmatrix_apply (A : Matrix m n ℝ) (B : Finset n) (i : m)
    (j : {j : n // j ∉ B}) :
    nonbasicSubmatrix A B i j = A i j.1 := by rfl

/-- For an LP basis `B`, multiplication by `basisSubmatrix A B` is a bijection. -/
theorem IsLPBasis.bijective_mulVecLin [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) :
    Function.Bijective (basisSubmatrix A B).mulVecLin := by
  have hinj : Function.Injective (basisSubmatrix A B).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine funext (Fintype.linearIndependent_iff.mp hB.2 v (funext fun i ↦ ?_))
    have hi := congrFun hv i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, basisSubmatrix_apply,
      Pi.zero_apply] at hi
    simpa [Finset.sum_apply, mul_comm] using hi
  have hfin : Module.finrank ℝ (B → ℝ) = Module.finrank ℝ (m → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, hB.1]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Linear equivalence `(B → ℝ) ≃ₗ[ℝ] (m → ℝ)` induced by `basisSubmatrix A B`. -/
noncomputable def basisEquiv [Fintype m] {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    (B → ℝ) ≃ₗ[ℝ] (m → ℝ) :=
  LinearEquiv.ofBijective (basisSubmatrix A B).mulVecLin hB.bijective_mulVecLin

/-- Applying `basisEquiv hB` is left multiplication by `basisSubmatrix A B`. -/
theorem basisEquiv_apply [Fintype m] {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B)
    (v : B → ℝ) :
    basisEquiv hB v = basisSubmatrix A B *ᵥ v := by rfl

/-- Right-inverse identity `A_B *ᵥ (basisEquiv hB).symm v = v`. -/
@[simp]
theorem basisSubmatrix_mulVec_basisEquiv_symm [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (v : m → ℝ) :
    basisSubmatrix A B *ᵥ (basisEquiv hB).symm v = v :=
  (basisEquiv hB).apply_symm_apply v

/-- Left-inverse identity `(basisEquiv hB).symm (A_B *ᵥ v) = v`. -/
@[simp]
theorem basisEquiv_symm_mulVec [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (v : B → ℝ) :
    (basisEquiv hB).symm (basisSubmatrix A B *ᵥ v) = v :=
  (basisEquiv hB).symm_apply_apply v

/-- The inverse matrix `A_B⁻¹ : Matrix B m ℝ` of `basisSubmatrix A B`. -/
noncomputable def basisInv [Fintype m] {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    Matrix B m ℝ :=
  let _ := Classical.decEq m
  Matrix.of fun j i ↦ (basisEquiv hB).symm (Pi.single i 1) j

/-- Multiplying a vector by `basisInv hB` agrees with `(basisEquiv hB).symm`. -/
@[simp]
theorem basisInv_mulVec_eq_symm [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (v : m → ℝ) :
    basisInv hB *ᵥ v = (basisEquiv hB).symm v := by
  classical
  ext j
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, basisInv, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Right-inverse matrix identity `A_B * A_B⁻¹ = 1`. -/
@[simp]
theorem basisSubmatrix_mul_basisInv [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    basisSubmatrix A B * basisInv hB = 1 := by
  ext i k
  have h := congrFun (show (basisSubmatrix A B * basisInv hB) *ᵥ Pi.single k (1 : ℝ) =
      Pi.single k 1 by
    rw [← Matrix.mulVec_mulVec, basisInv_mulVec_eq_symm,
      basisSubmatrix_mulVec_basisEquiv_symm]) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h

/-- Left-inverse matrix identity `A_B⁻¹ * A_B = 1`. -/
@[simp]
theorem basisInv_mul_basisSubmatrix [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    basisInv hB * basisSubmatrix A B = 1 := by
  ext j k
  have h := congrFun (show (basisInv hB * basisSubmatrix A B) *ᵥ Pi.single k (1 : ℝ) =
      Pi.single k 1 by
    rw [← Matrix.mulVec_mulVec, basisInv_mulVec_eq_symm, basisEquiv_symm_mulVec]) j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h

private lemma basisSubmatrix_transpose_mulVec_basisInv_transpose [Fintype m]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) (w : B → ℝ) :
    (basisSubmatrix A B)ᵀ *ᵥ ((basisInv hB)ᵀ *ᵥ w) = w := by
  classical
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, basisInv_mul_basisSubmatrix,
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma basisInv_transpose_mulVec_basisSubmatrix_transpose [Fintype m]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) (v : m → ℝ) :
    (basisInv hB)ᵀ *ᵥ ((basisSubmatrix A B)ᵀ *ᵥ v) = v := by
  classical
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, basisSubmatrix_mul_basisInv,
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma mulVec_eq_basic_add_nonbasic {p : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix p n ℝ) (B : Finset n) (x : n → ℝ) :
    M *ᵥ x =
      M.submatrix id (Subtype.val : B → n) *ᵥ (fun j : B ↦ x j.1) +
        M.submatrix id (Subtype.val : {j : n // j ∉ B} → n) *ᵥ
          (fun j : {j : n // j ∉ B} ↦ x j.1) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id_eq]
  convert (Fintype.sum_subtype_add_sum_subtype (· ∈ B) (fun j : n ↦ M i j * x j)).symm

/-- The basic solution `x = (A_B⁻¹ b, 0)` associated with an LP basis `B`. -/
noncomputable def basicSolution [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (b : m → ℝ) : n → ℝ :=
  fun j ↦ @dite ℝ (j ∈ B) (Classical.propDecidable _) (fun hj ↦ (basisInv hB *ᵥ b) ⟨j, hj⟩)
    (fun _ ↦ 0)

/-- Basic coordinates of `basicSolution hB b` equal `A_B⁻¹ *ᵥ b`. -/
@[simp]
theorem basicSolution_apply_of_mem [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (b : m → ℝ) {j : n} (hj : j ∈ B) :
    basicSolution hB b j = (basisInv hB *ᵥ b) ⟨j, hj⟩ := by
  simp [basicSolution, hj]

/-- Nonbasic coordinates of `basicSolution hB b` vanish. -/
@[simp]
theorem basicSolution_apply_of_notMem [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (b : m → ℝ) {j : n} (hj : j ∉ B) :
    basicSolution hB b j = 0 := by
  simp [basicSolution, hj]

/-- Every basic solution satisfies `A *ᵥ basicSolution hB b = b`. -/
@[simp]
theorem mulVec_basicSolution [Fintype m] [Fintype n] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) (b : m → ℝ) :
    A *ᵥ basicSolution hB b = b := by
  classical
  rw [mulVec_eq_basic_add_nonbasic A B (basicSolution hB b)]
  have hBpart : (fun j : B ↦ basicSolution hB b j.1) = basisInv hB *ᵥ b :=
    funext fun j ↦ basicSolution_apply_of_mem hB b j.2
  have hNpart : (fun j : {j : n // j ∉ B} ↦ basicSolution hB b j.1) = 0 :=
    funext fun j ↦ basicSolution_apply_of_notMem hB b j.2
  rw [hBpart, hNpart, Matrix.mulVec_zero, add_zero]
  change basisSubmatrix A B *ᵥ (basisInv hB *ᵥ b) = b
  rw [basisInv_mulVec_eq_symm, basisSubmatrix_mulVec_basisEquiv_symm]

/-- Uniqueness of the basic solution: any solution of `A *ᵥ x = b` vanishing outside `B` equals
`basicSolution hB b`. -/
theorem eq_basicSolution_of_mulVec_eq_of_support_subset [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) {b : m → ℝ} {x : n → ℝ}
    (hx : A *ᵥ x = b) (hsupp : ∀ j ∉ B, x j = 0) :
    x = basicSolution hB b := by
  classical
  have hBmul : basisSubmatrix A B *ᵥ (fun j : B ↦ x j.1) = b := by
    have hsplit := mulVec_eq_basic_add_nonbasic A B x
    have hN : (fun j : {j : n // j ∉ B} ↦ x j.1) = 0 := funext fun j ↦ hsupp j.1 j.2
    rw [hx, hN, Matrix.mulVec_zero, add_zero] at hsplit
    exact hsplit.symm
  have hBval : (fun j : B ↦ x j.1) = basisInv hB *ᵥ b := by
    rw [← hBmul, basisInv_mulVec_eq_symm, basisEquiv_symm_mulVec]
  ext j
  by_cases hj : j ∈ B
  · rw [basicSolution_apply_of_mem hB b hj]; exact congrFun hBval ⟨j, hj⟩
  · rw [basicSolution_apply_of_notMem hB b hj, hsupp j hj]

/-- `x` is a basic feasible solution of `A *ᵥ x = b, x ≥ 0` associated with basis `B`. -/
def IsBasicFeasibleFor [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (x : n → ℝ) : Prop :=
  ∃ hB : IsLPBasis A B, x = basicSolution hB b ∧ ∀ j, 0 ≤ x j

/-- Definitional equality for `IsBasicFeasibleFor`. -/
theorem isBasicFeasibleFor_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (x : n → ℝ) :
    IsBasicFeasibleFor A b B x =
      (∃ hB : IsLPBasis A B, x = basicSolution hB b ∧ ∀ j, 0 ≤ x j) := by rfl

/-- Characterization of `IsBasicFeasibleFor`. -/
theorem isBasicFeasibleFor_iff [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    {x : n → ℝ} :
    IsBasicFeasibleFor A b B x ↔
      ∃ hB : IsLPBasis A B, x = basicSolution hB b ∧ ∀ j, 0 ≤ x j := by rfl

/-- Extract the underlying LP basis proof from `IsBasicFeasibleFor`. -/
theorem IsBasicFeasibleFor.isLPBasis [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    {x : n → ℝ} (hx : IsBasicFeasibleFor A b B x) : IsLPBasis A B := by exact hx.1

/-- Every basic feasible solution for `B` belongs to `lpFeasibleSet A b`. -/
theorem IsBasicFeasibleFor.mem_lpFeasibleSet [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {x : n → ℝ}
    (hx : IsBasicFeasibleFor A b B x) :
    x ∈ lpFeasibleSet A b := by
  obtain ⟨hB, rfl, hnonneg⟩ := hx
  rw [mem_lpFeasibleSet_iff]
  exact ⟨mulVec_basicSolution hB b, hnonneg⟩

/-- `x` is a basic feasible solution (BFS) of `A *ᵥ x = b, x ≥ 0`. -/
def IsBFS [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  ∃ B, IsBasicFeasibleFor A b B x

/-- Definitional equality for `IsBFS`. -/
theorem isBFS_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsBFS A b x = (∃ B, IsBasicFeasibleFor A b B x) := by rfl

/-- Characterization of `IsBFS`. -/
theorem isBFS_iff [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsBFS A b x ↔ ∃ B, IsBasicFeasibleFor A b B x := by rfl

/-- Every basic feasible solution belongs to `lpFeasibleSet A b`. -/
theorem IsBFS.mem_lpFeasibleSet [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (hx : IsBFS A b x) : x ∈ lpFeasibleSet A b := by
  obtain ⟨_, hB⟩ := hx; exact hB.mem_lpFeasibleSet

/-- `x` is a non-degenerate basic feasible solution for basis `B` (`0 < x j` for all `j ∈ B`). -/
def IsNonDegenerateBFS [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (x : n → ℝ) : Prop :=
  IsBasicFeasibleFor A b B x ∧ ∀ j ∈ B, 0 < x j

/-- Definitional equality for `IsNonDegenerateBFS`. -/
theorem isNonDegenerateBFS_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (B : Finset n)
    (x : n → ℝ) :
    IsNonDegenerateBFS A b B x = (IsBasicFeasibleFor A b B x ∧ ∀ j ∈ B, 0 < x j) := by rfl

/-- Characterization of `IsNonDegenerateBFS`. -/
theorem isNonDegenerateBFS_iff [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n}
    {x : n → ℝ} :
    IsNonDegenerateBFS A b B x ↔ IsBasicFeasibleFor A b B x ∧ ∀ j ∈ B, 0 < x j := by rfl

/-- Every non-degenerate BFS is a basic feasible solution for its basis `B`. -/
theorem IsNonDegenerateBFS.isBasicFeasibleFor [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {B : Finset n} {x : n → ℝ} (hx : IsNonDegenerateBFS A b B x) :
    IsBasicFeasibleFor A b B x := by exact hx.1

/-- Every non-degenerate BFS belongs to `lpFeasibleSet A b`. -/
theorem IsNonDegenerateBFS.mem_lpFeasibleSet [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {x : n → ℝ}
    (hx : IsNonDegenerateBFS A b B x) : x ∈ lpFeasibleSet A b :=
  hx.isBasicFeasibleFor.mem_lpFeasibleSet

/-- Every basic feasible solution is an extreme point of `lpFeasibleSet A b`. -/
theorem IsBFS.mem_extremePoints [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (hx : IsBFS A b x) :
    x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) := by
  obtain ⟨B, hB, rfl, hnonneg⟩ := hx
  rw [mem_extremePoints_lpFeasibleSet_iff]
  refine ⟨⟨mulVec_basicSolution hB b, hnonneg⟩, fun w hAw hsupp ↦ ?_⟩
  rw [eq_basicSolution_of_mulVec_eq_of_support_subset hB hAw fun j hj ↦
    hsupp j (basicSolution_apply_of_notMem hB b hj)]
  ext j; by_cases hj : j ∈ B <;> simp [hj]

private lemma exists_basis_extension [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hsurj : Function.Surjective A.mulVecLin)
    (S : Finset n) (hli : LinearIndependent ℝ (fun j : S ↦ fun i : m ↦ A i j.1)) :
    ∃ B : Finset n, S ⊆ B ∧ IsLPBasis A B := by
  classical
  suffices hstep : ∀ d : ℕ, ∀ T : Finset n, Fintype.card m - T.card = d →
      LinearIndependent ℝ (fun j : T ↦ fun i : m ↦ A i j.1) →
      ∃ B : Finset n, T ⊆ B ∧ IsLPBasis A B from
    hstep (Fintype.card m - S.card) S rfl hli
  intro d
  induction d with
  | zero =>
    intro T hd hTli
    have hTle := hTli.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at hTle
    exact ⟨T, Finset.Subset.refl T, by omega, hTli⟩
  | succ d ih =>
    intro T hd hTli
    let v : n → (m → ℝ) := fun j i ↦ A i j
    let W : Submodule ℝ (m → ℝ) := Submodule.span ℝ (T.image v : Set (m → ℝ))
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
      have hfin := finrank_span_le_card (R := ℝ) (s := (T.image v : Set (m → ℝ)))
      have hcard : (↑(T.image v) : Set (m → ℝ)).toFinset.card ≤ T.card := by
        simpa using Finset.card_image_le (f := v) (s := T)
      have hfin' := hfin.trans hcard
      rw [show Submodule.span ℝ (T.image v : Set (m → ℝ)) = ⊤ from htop, finrank_top,
        Module.finrank_pi] at hfin'
      omega
    have hex : ∃ j : n, v j ∉ W := by
      by_contra hall; push Not at hall; apply hW_ne_top; rw [eq_top_iff]; intro y _
      obtain ⟨z, rfl⟩ := hsurj y
      have hz : A.mulVecLin z = ∑ j : n, z j • v j := funext fun i ↦ by
        simp [v, Matrix.mulVec, dotProduct, mul_comm]
      rw [hz]; exact Submodule.sum_mem W fun j _ ↦ W.smul_mem (z j) (hall j)
    obtain ⟨j₀, hj₀W⟩ := hex
    have hj₀T : j₀ ∉ T := fun h ↦ hj₀W (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem v h)))
    let T' : Finset n := insert j₀ T
    have hT'li : LinearIndependent ℝ (fun j : T' ↦ v j.1) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsplit : c ⟨j₀, Finset.mem_insert_self j₀ T⟩ • v j₀ +
          ∑ j : T, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • v j.1 = 0 := by
        rw [← hc]
        have hcoe : ∑ j : T', c j • v j.1 =
            ∑ k ∈ T', (if hk : k ∈ T' then c ⟨k, hk⟩ else 0) • v k := by
          rw [← Finset.sum_coe_sort T']; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        rw [hcoe, Finset.sum_insert hj₀T]
        simp only [T', Finset.mem_insert_self, ↓reduceDIte]
        congr 1; rw [← Finset.sum_coe_sort T]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.mem_insert_of_mem j.2]
      have hc0 : c ⟨j₀, Finset.mem_insert_self j₀ T⟩ = 0 := by
        by_contra hne; apply hj₀W
        have h1 : v j₀ = (-(c ⟨j₀, Finset.mem_insert_self j₀ T⟩)⁻¹) •
            ∑ j : T, c ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • v j.1 := by
          have := eq_neg_of_add_eq_zero_left hsplit
          rw [← inv_smul_smul₀ hne (v j₀), this, smul_neg, neg_smul]
        rw [h1]; refine W.smul_mem _ (Submodule.sum_mem W fun j _ ↦ W.smul_mem _ ?_)
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v j.2))
      rw [hc0, zero_smul, zero_add] at hsplit
      have hcT := Fintype.linearIndependent_iff.mp hTli
        (fun j : T ↦ c ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hsplit
      rintro ⟨j, hj⟩; rcases Finset.mem_insert.mp hj with rfl | hjT
      · exact hc0
      · exact hcT ⟨j, hjT⟩
    obtain ⟨B, hT'B, hB⟩ := ih T' (by rw [Finset.card_insert_of_notMem hj₀T]; omega) hT'li
    exact ⟨B, (Finset.subset_insert j₀ T).trans hT'B, hB⟩

/-- **Fundamental BFS ↔ Extreme Point Equivalence**: under full row rank
(`Function.Surjective A.mulVecLin`), the extreme points of `lpFeasibleSet A b` coincide with
basic feasible solutions `IsBFS A b`. -/
theorem mem_extremePoints_iff_isBFS [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hsurj : Function.Surjective A.mulVecLin) :
    x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ↔ IsBFS A b x := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.mem_extremePoints⟩
  obtain ⟨hfeas, hli⟩ := mem_extremePoints_lpFeasibleSet_iff_linearIndependent.mp hx
  let S : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
  let e : S ≃ {j : n // x j ≠ 0} := Equiv.subtypeEquivRight fun j ↦ by simp [S]
  obtain ⟨B, hSB, hB⟩ := exists_basis_extension hsurj S (hli.comp e e.injective)
  exact ⟨B, hB, eq_basicSolution_of_mulVec_eq_of_support_subset hB hfeas.mulVec_eq fun j hj ↦
    by by_contra hne; exact hj (hSB (by simp [S, hne])), hfeas.nonneg⟩

end LPBasis

/-! ### 3. Scalar LP Optimal Vertex Attainment and Lemma 4.1 -/

section AttainmentAndExistence

variable {m n : Type*}

/-- If `w ⬝ᵥ ·` attains its maximum on `lpFeasibleSet A b`, then it attains its maximum at an
extreme point of `lpFeasibleSet A b`. -/
theorem exists_extremePoint_maximizing_of_maximizing [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {w x₀ : n → ℝ}
    (hx₀ : x₀ ∈ lpFeasibleSet A b)
    (hmax : ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x₀) :
    ∃ x ∈ Set.extremePoints ℝ (lpFeasibleSet A b),
      ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x := by
  classical
  suffices h : ∀ k : ℕ, ∀ x : n → ℝ, (Finset.univ.filter fun j ↦ x j ≠ 0).card = k →
      x ∈ lpFeasibleSet A b → (∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x) →
      ∃ xStar ∈ Set.extremePoints ℝ (lpFeasibleSet A b),
        ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ xStar from h _ x₀ rfl hx₀ hmax
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hcard hx hx_max
    by_cases hex : x ∈ Set.extremePoints ℝ (lpFeasibleSet A b)
    · exact ⟨x, hex, hx_max⟩
    · rw [mem_extremePoints_lpFeasibleSet_iff] at hex
      have hfeas : LinearProgramming.IsPrimalFeasible A b x := hx
      have hnotker : ¬ ∀ d : n → ℝ, A *ᵥ d = 0 → (∀ j, x j = 0 → d j = 0) → d = 0 :=
        fun hk ↦ hex ⟨hfeas, hk⟩
      push Not at hnotker
      obtain ⟨d₀, hAd₀, hsupp₀, hd₀ne⟩ := hnotker
      obtain ⟨j₁, hj₁ne⟩ := Function.ne_iff.mp hd₀ne
      let d : n → ℝ := if d₀ j₁ < 0 then d₀ else -d₀
      have hAd : A *ᵥ d = 0 := by
        dsimp only [d]; split_ifs
        · exact hAd₀
        · rw [Matrix.mulVec_neg, hAd₀, neg_zero]
      have hsupp : ∀ j, x j = 0 → d j = 0 := fun j hxj ↦ by
        dsimp only [d]; split_ifs
        · exact hsupp₀ j hxj
        · simp [hsupp₀ j hxj]
      have hneg_ex : ∃ j, d j < 0 := ⟨j₁, by
        dsimp only [d]; split_ifs with hlt
        · exact hlt
        · exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hlt) hj₁ne.symm)⟩
      have hwd : w ⬝ᵥ d = 0 := by
        obtain ⟨t₁, ht₁, hpos₁⟩ := exists_pos_step_nonneg hfeas.nonneg fun j hxj ↦ (hsupp j hxj).ge
        obtain ⟨t₂, ht₂, hpos₂⟩ := exists_pos_step_nonneg hfeas.nonneg (d := -d) fun j hxj ↦ by
          simp [hsupp j hxj]
        have hle₁ := hx_max (x + t₁ • d) (by
          rw [mem_lpFeasibleSet_iff]
          exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hfeas.mulVec_eq, hAd, smul_zero,
            add_zero], hpos₁⟩)
        have hle₂ := hx_max (x + t₂ • (-d)) (by
          rw [mem_lpFeasibleSet_iff]
          exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, hfeas.mulVec_eq,
            hAd, neg_zero, smul_zero, add_zero], hpos₂⟩)
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle₁ hle₂
        rw [dotProduct_neg] at hle₂; nlinarith
      let Sneg : Finset n := Finset.univ.filter fun j ↦ d j < 0
      obtain ⟨j₀, hj₀mem, hj₀min⟩ := Sneg.exists_min_image (fun j ↦ x j / (-d j))
        (by obtain ⟨j, hj⟩ := hneg_ex; exact ⟨j, by simp [Sneg, hj]⟩)
      have hdj₀ : d j₀ < 0 := (Finset.mem_filter.mp hj₀mem).2
      have hneg_dj₀ : 0 < -d j₀ := neg_pos.mpr hdj₀
      let t : ℝ := x j₀ / (-d j₀)
      let x₁ : n → ℝ := x + t • d
      have hx₁_feas : x₁ ∈ lpFeasibleSet A b := by
        rw [mem_lpFeasibleSet_iff]
        refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hfeas.mulVec_eq, hAd, smul_zero,
          add_zero], fun j ↦ ?_⟩
        simp only [x₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hdj : d j < 0
        · have hmul : t * (-d j) ≤ x j :=
            (le_div_iff₀ (neg_pos.mpr hdj)).mp (hj₀min j (by simp [Sneg, hdj]))
          linarith
        · exact add_nonneg (hfeas.nonneg j)
            (mul_nonneg (div_nonneg (hfeas.nonneg j₀) hneg_dj₀.le) (not_lt.mp hdj))
      have hx₁_max : ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x₁ := fun y hy ↦ by
        simpa [x₁, dotProduct_add, dotProduct_smul, hwd] using hx_max y hy
      have hssub : (Finset.univ.filter fun j ↦ x₁ j ≠ 0) ⊂
          (Finset.univ.filter fun j ↦ x j ≠ 0) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j₀, by simp [show x j₀ ≠ 0 from fun h0 ↦ hdj₀.ne (hsupp j₀ h0)], ?_⟩
          have hx₁j₀ : x₁ j₀ = 0 := by
            simp only [x₁, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have : x j₀ / (-d j₀) * d j₀ = -x j₀ := by field_simp [hdj₀.ne]
            linarith
          simp [hx₁j₀]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact fun hxj ↦ hj (by simp [x₁, hxj, hsupp j hxj])
      exact ih _ (hcard ▸ Finset.card_lt_card hssub) x₁ rfl hx₁_feas hx₁_max

/-- Under full row rank, if `w ⬝ᵥ ·` attains its maximum on `lpFeasibleSet A b`, then it attains
its maximum at a basic feasible solution. -/
theorem exists_isBFS_maximizing_of_maximizing [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {w x₀ : n → ℝ}
    (hsurj : Function.Surjective A.mulVecLin)
    (hx₀ : x₀ ∈ lpFeasibleSet A b)
    (hmax : ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x₀) :
    ∃ x, IsBFS A b x ∧ ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x := by
  obtain ⟨x, hx, hxmax⟩ := exists_extremePoint_maximizing_of_maximizing hx₀ hmax
  exact ⟨x, (mem_extremePoints_iff_isBFS hsurj).mp hx, hxmax⟩

/-- If `lpFeasibleSet A b` is nonempty and `w ⬝ᵥ ·` is bounded above on it, then `w ⬝ᵥ ·` attains
its maximum on `lpFeasibleSet A b`. -/
theorem exists_isMaxOn_of_bddAbove [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {w : n → ℝ}
    (hne : (lpFeasibleSet A b).Nonempty)
    (hbdd : BddAbove ((w ⬝ᵥ ·) '' lpFeasibleSet A b)) :
    ∃ x ∈ lpFeasibleSet A b, ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x := by
  have := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  have hbddBelow :
      BddBelow (((-w) ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A b x}) :=
    ⟨-M, by rintro _ ⟨x, hx, rfl⟩; change -M ≤ (-w) ⬝ᵥ x; rw [neg_dotProduct]
            exact neg_le_neg (hM ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, _, hxopt, _, _⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨x₀, hx₀⟩ hbddBelow
  refine ⟨x, hxopt.isPrimalFeasible, fun y hy ↦ ?_⟩
  have hle := hxopt.le_dotProduct hy
  rwa [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle

/-- **Positive-weight scalarization (sufficiency, Evans–Steuer Corollary 1.4)**: any maximizer of
`(Cᵀ *ᵥ p) ⬝ᵥ ·` over `lpFeasibleSet A b` for `p > 0` is efficient for the standard-form vLP. -/
theorem isEfficientSol_vLP_of_pos_weight [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ} {x : n → ℝ} {p : Fin k → ℝ}
    (hx : x ∈ lpFeasibleSet A b) (hp : ∀ i, 0 < p i)
    (hmax : ∀ y ∈ lpFeasibleSet A b, (Cᵀ *ᵥ p) ⬝ᵥ y ≤ (Cᵀ *ᵥ p) ⬝ᵥ x) :
    IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x := by
  rw [isEfficientSol_iff]
  refine ⟨hx, fun y hy hle ↦ ?_⟩
  have hdiff : ∑ i : Fin k, p i * ((C *ᵥ y) i - (C *ᵥ x) i) ≤ 0 := by
    have heq : ∑ i : Fin k, p i * ((C *ᵥ y) i - (C *ᵥ x) i) =
        (Cᵀ *ᵥ p) ⬝ᵥ y - (Cᵀ *ᵥ p) ⬝ᵥ x := by
      rw [transpose_mulVec_dotProduct, transpose_mulVec_dotProduct]
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [heq]; exact sub_nonpos.mpr (hmax y hy)
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ p i * ((C *ᵥ y) i - (C *ᵥ x) i) := fun i _ ↦
    mul_nonneg (hp i).le (sub_nonneg.mpr (hle i))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    (le_antisymm hdiff (Finset.sum_nonneg hnonneg))
  ext i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (hp i).ne')

/-- **Lemma 4.1**: a nonempty bounded-above standard-form vLP admits an
efficient extreme point. -/
theorem exists_efficient_extremePoint_vLP [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ}
    (hne : (lpFeasibleSet A b).Nonempty)
    (hbdd : ∃ u : Fin k → ℝ, ∀ x ∈ lpFeasibleSet A b, C *ᵥ x ≤ u) :
    ∃ x ∈ Set.extremePoints ℝ (lpFeasibleSet A b),
      IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x := by
  obtain ⟨u, hu⟩ := hbdd
  let p : Fin k → ℝ := fun _ ↦ 1
  have hbdd_w : BddAbove (((Cᵀ *ᵥ p) ⬝ᵥ ·) '' lpFeasibleSet A b) :=
    ⟨∑ i : Fin k, u i, by
      rintro _ ⟨x, hx, rfl⟩; change (Cᵀ *ᵥ p) ⬝ᵥ x ≤ ∑ i : Fin k, u i
      rw [transpose_mulVec_dotProduct]; simp only [dotProduct, p, one_mul]
      exact Finset.sum_le_sum fun i _ ↦ hu x hx i⟩
  obtain ⟨x₀, hx₀, hmax₀⟩ := exists_isMaxOn_of_bddAbove hne hbdd_w
  obtain ⟨x, hx, hmax⟩ := exists_extremePoint_maximizing_of_maximizing hx₀ hmax₀
  exact ⟨x, hx, isEfficientSol_vLP_of_pos_weight hx.1 (fun _ ↦ zero_lt_one) hmax⟩

/-- **Lemma 4.1**: a nonempty bounded-above standard-form vLP admits an
efficient solution. -/
theorem exists_isEfficientSol_vLP [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ}
    (hne : (lpFeasibleSet A b).Nonempty)
    (hbdd : ∃ u : Fin k → ℝ, ∀ x ∈ lpFeasibleSet A b, C *ᵥ x ≤ u) :
    ∃ x ∈ lpFeasibleSet A b, IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x := by
  obtain ⟨x, hx, heff⟩ := exists_efficient_extremePoint_vLP hne hbdd
  exact ⟨x, hx.1, heff⟩

/-- Under full row rank, a nonempty bounded-above standard-form vLP admits an efficient BFS. -/
theorem exists_efficient_isBFS_vLP [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ}
    (hsurj : Function.Surjective A.mulVecLin)
    (hne : (lpFeasibleSet A b).Nonempty)
    (hbdd : ∃ u : Fin k → ℝ, ∀ x ∈ lpFeasibleSet A b, C *ᵥ x ≤ u) :
    ∃ x, IsBFS A b x ∧ IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x := by
  obtain ⟨x, hx, heff⟩ := exists_efficient_extremePoint_vLP hne hbdd
  exact ⟨x, (mem_extremePoints_iff_isBFS hsurj).mp hx, heff⟩

end AttainmentAndExistence

/-! ### 4. Evans–Steuer Corollary 1.4 (Positive-Weight Scalarization) -/

section EvansSteuerScalarization

variable {m n : Type*}

/-- **Evans–Steuer Corollary 1.4**: `x` is an efficient solution of `V-max {C *ᵥ x | A *ᵥ x = b,
x ≥ 0}` if and only if `x` is feasible and maximizes `(Cᵀ *ᵥ p) ⬝ᵥ ·` over `lpFeasibleSet A b` for
some strictly positive weight vector `p : Fin k → ℝ`. -/
theorem isEfficientSol_vLP_iff_exists_pos_weight [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ} {x : n → ℝ} :
    IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x ↔
      x ∈ lpFeasibleSet A b ∧
        ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧
          ∀ y ∈ lpFeasibleSet A b, (Cᵀ *ᵥ p) ⬝ᵥ y ≤ (Cᵀ *ᵥ p) ⬝ᵥ x := by
  refine ⟨fun heff ↦ ?_, fun ⟨hx, p, hp, hmax⟩ ↦ isEfficientSol_vLP_of_pos_weight hx hp hmax⟩
  classical
  have := Fintype.ofFinite m
  rw [isEfficientSol_iff] at heff
  obtain ⟨hx, hmax_eff⟩ := heff
  refine ⟨hx, ?_⟩
  obtain ⟨hAx, hx0⟩ := mem_lpFeasibleSet_iff.mp hx
  let Z := {j : n // x j = 0}
  let D : Matrix ((m ⊕ m) ⊕ Z ⊕ Fin k ⊕ Unit) n ℝ := Matrix.of fun r j ↦
    match r with
    | .inl (.inl i) => A i j
    | .inl (.inr i) => -A i j
    | .inr (.inl z) => if z.1 = j then (-1 : ℝ) else 0
    | .inr (.inr (.inl l)) => -C l j
    | .inr (.inr (.inr ())) => -(∑ l : Fin k, C l j)
  let rhs : (m ⊕ m) ⊕ Z ⊕ Fin k ⊕ Unit → ℝ :=
    Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (fun _ ↦ (-1 : ℝ))))
  have hno : ¬ ∃ d : n → ℝ, D *ᵥ d ≤ rhs := by
    rintro ⟨d, hd⟩
    have hAd : A *ᵥ d = 0 := funext fun i ↦ by
      have h1 : (A *ᵥ d) i ≤ 0 := by
        simpa [D, rhs, Matrix.mulVec, dotProduct] using hd (.inl (.inl i))
      have h2 := hd (.inl (.inr i))
      simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Pi.zero_apply,
        neg_mul, Finset.sum_neg_distrib] at h2
      have h2' : 0 ≤ (A *ᵥ d) i := by simpa [Matrix.mulVec, dotProduct] using neg_nonpos.mp h2
      exact le_antisymm h1 h2'
    have hdZ : ∀ j, x j = 0 → 0 ≤ d j := fun j hxj ↦ by
      have h := hd (.inr (.inl ⟨j, hxj⟩))
      simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl,
        Pi.zero_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h
      linarith
    have hCd : ∀ l : Fin k, 0 ≤ (C *ᵥ d) l := fun l ↦ by
      have h := hd (.inr (.inr (.inl l)))
      simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl,
        Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at h
      exact neg_nonpos.mp h
    have hsumCd : 1 ≤ ∑ l : Fin k, (C *ᵥ d) l := by
      have h := hd (.inr (.inr (.inr ())))
      simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, Finset.sum_mul] at h
      rw [Finset.sum_comm] at h
      have h' : -(∑ l : Fin k, (C *ᵥ d) l) ≤ -1 := by simpa [Matrix.mulVec, dotProduct] using h
      linarith
    obtain ⟨t, ht_pos, ht_nonneg⟩ := exists_pos_step_nonneg hx0 hdZ
    have hy_mem : x + t • d ∈ lpFeasibleSet A b := by
      rw [mem_lpFeasibleSet_iff]
      exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAx, hAd, smul_zero, add_zero],
        ht_nonneg⟩
    have hCeq := hmax_eff (x + t • d) hy_mem fun l ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ht_pos.le (hCd l)]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hCeq
    have hCd0 : C *ᵥ d = 0 := (smul_eq_zero.mp (add_eq_left.mp hCeq)).resolve_left ht_pos.ne'
    simp [hCd0] at hsumCd
    linarith
  obtain ⟨w, hw0, hDw, hwrhs⟩ : ∃ w, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ rhs < 0 := by
    by_contra h; exact hno ((D.exists_mulVec_le_iff_not_exists_dual rhs).mpr h)
  let α : ℝ := w (.inr (.inr (.inr ())))
  have hα_pos : 0 < α := by
    have : w ⬝ᵥ rhs = -α := by simp [rhs, α, dotProduct, Fintype.sum_sum_type]
    linarith
  let p : Fin k → ℝ := fun l ↦ w (.inr (.inr (.inl l))) + α
  let u : m → ℝ := fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))
  let s : n → ℝ := fun j ↦ if hj : x j = 0 then w (.inr (.inl ⟨j, hj⟩)) else 0
  have hs0 : ∀ j : n, 0 ≤ s j := fun j ↦ by
    dsimp only [s]; split_ifs with hj
    · exact hw0 (.inr (.inl ⟨j, hj⟩))
    · exact le_rfl
  have hsx : s ⬝ᵥ x = 0 := Finset.sum_eq_zero fun j _ ↦ by
    dsimp only [s]; split_ifs with hj <;> simp [hj]
  have hCp : Cᵀ *ᵥ p = Aᵀ *ᵥ u - s := funext fun j ↦ by
    have hj := congrFun hDw j
    simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, neg_mul, Pi.zero_apply, Finset.sum_neg_distrib,
      Finset.sum_mul] at hj
    have hA_eq : (Aᵀ *ᵥ u) j =
        (∑ i : m, A i j * w (.inl (.inl i))) - ∑ i : m, A i j * w (.inl (.inr i)) := by
      simp [u, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hZ_eq : (∑ z : Z, (if z.1 = j then (-1 : ℝ) else 0) * w (.inr (.inl z))) = -s j := by
      by_cases hxj : x j = 0
      · rw [Finset.sum_eq_single ⟨j, hxj⟩]
        · simp [s, hxj]
        · intro z _ hne; simp [show z.1 ≠ j from fun h ↦ hne (Subtype.ext h)]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · simp [s, hxj, show ∀ z : Z, z.1 ≠ j from fun z h ↦ hxj (h ▸ z.2)]
    have hC_eq : (Cᵀ *ᵥ p) j =
        (∑ l : Fin k, C l j * w (.inr (.inr (.inl l)))) + ∑ l : Fin k, C l j * α := by
      simp [p, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    simp only [Pi.sub_apply, hA_eq, hC_eq]; rw [hZ_eq] at hj
    change (∑ i : m, A i j * w (.inl (.inl i))) + (-(∑ i : m, A i j * w (.inl (.inr i)))) +
      (-s j + (-(∑ l : Fin k, C l j * w (.inr (.inr (.inl l)))) +
        -(∑ l : Fin k, C l j * α))) = 0 at hj
    linarith
  refine ⟨p, fun l ↦ by
    have hwl : 0 ≤ w (.inr (.inr (.inl l))) := hw0 _
    dsimp only [p]; linarith, fun y hy ↦ ?_⟩
  obtain ⟨hAy, hy0⟩ := mem_lpFeasibleSet_iff.mp hy
  have hdiff : (Cᵀ *ᵥ p) ⬝ᵥ y - (Cᵀ *ᵥ p) ⬝ᵥ x = -(s ⬝ᵥ y) := by
    rw [← dotProduct_sub, hCp, sub_dotProduct, transpose_mulVec_dotProduct, Matrix.mulVec_sub,
      hAy, hAx, sub_self, dotProduct_zero, zero_sub, dotProduct_sub, hsx, sub_zero]
  have hsy : 0 ≤ s ⬝ᵥ y := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs0 j) (hy0 j)
  linarith

end EvansSteuerScalarization

/-! ### 5. Evans–Steuer Lemma 2.4 Auxiliary LP Test -/

section EvansSteuerAuxLP

variable {m n : Type*}

/-- The reduced objective matrix `R = C_B A_B⁻¹ A_N - C_N` associated with LP basis `B`. -/
noncomputable def reducedObjMatrix [Fintype m] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) :
    Matrix (Fin k) {j : n // j ∉ B} ℝ :=
  C.submatrix id (Subtype.val : B → n) * basisInv hB * nonbasicSubmatrix A B -
    C.submatrix id (Subtype.val : {j : n // j ∉ B} → n)

/-- Definitional equality for `reducedObjMatrix`. -/
theorem reducedObjMatrix_def [Fintype m] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) :
    reducedObjMatrix C hB =
      C.submatrix id (Subtype.val : B → n) * basisInv hB * nonbasicSubmatrix A B -
        C.submatrix id (Subtype.val : {j : n // j ∉ B} → n) := by rfl

/-- The simplex tableau matrix `Y = -A_B⁻¹ A_N` associated with LP basis `B`. -/
noncomputable def tableauMatrix [Fintype m] {A : Matrix m n ℝ} {B : Finset n}
    (hB : IsLPBasis A B) : Matrix B {j : n // j ∉ B} ℝ :=
  -(basisInv hB * nonbasicSubmatrix A B)

/-- Definitional equality for `tableauMatrix`. -/
theorem tableauMatrix_def [Fintype m] {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) :
    tableauMatrix hB = -(basisInv hB * nonbasicSubmatrix A B) := by rfl

private noncomputable def basicDir [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B)
    (u : {j : n // j ∉ B} → ℝ) : n → ℝ :=
  fun j ↦ if hj : j ∈ B then (tableauMatrix hB *ᵥ u) ⟨j, hj⟩ else u ⟨j, hj⟩

private lemma mulVec_basicDir [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {B : Finset n} (hB : IsLPBasis A B) (u : {j : n // j ∉ B} → ℝ) :
    A *ᵥ basicDir hB u = 0 := by
  rw [mulVec_eq_basic_add_nonbasic A B (basicDir hB u)]
  have hBpart : (fun i : B ↦ basicDir hB u i.1) = tableauMatrix hB *ᵥ u :=
    funext fun i ↦ by simp [basicDir, i.2]
  have hNpart : (fun j : {j : n // j ∉ B} ↦ basicDir hB u j.1) = u :=
    funext fun j ↦ by simp [basicDir, j.2]
  rw [hBpart, hNpart, tableauMatrix_def, Matrix.neg_mulVec, Matrix.mulVec_neg]
  change -(basisSubmatrix A B *ᵥ ((basisInv hB * nonbasicSubmatrix A B) *ᵥ u)) +
      nonbasicSubmatrix A B *ᵥ u = 0
  rw [← Matrix.mulVec_mulVec, basisInv_mulVec_eq_symm, basisSubmatrix_mulVec_basisEquiv_symm,
    neg_add_cancel]

private lemma mulVec_C_basicDir [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
    {A : Matrix m n ℝ} {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B)
    (u : {j : n // j ∉ B} → ℝ) :
    C *ᵥ basicDir hB u = -(reducedObjMatrix C hB *ᵥ u) := by
  rw [mulVec_eq_basic_add_nonbasic C B (basicDir hB u)]
  have hBpart : (fun i : B ↦ basicDir hB u i.1) = tableauMatrix hB *ᵥ u :=
    funext fun i ↦ by simp [basicDir, i.2]
  have hNpart : (fun j : {j : n // j ∉ B} ↦ basicDir hB u j.1) = u :=
    funext fun j ↦ by simp [basicDir, j.2]
  rw [hBpart, hNpart, tableauMatrix_def, reducedObjMatrix_def, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

private lemma basic_sub_eq_tableauMatrix_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} (hB : IsLPBasis A B) {y : n → ℝ}
    (hy : A *ᵥ y = b) :
    (fun i : B ↦ y i.1 - basicSolution hB b i.1) =
      tableauMatrix hB *ᵥ (fun j : {j : n // j ∉ B} ↦ y j.1) := by
  have hsplit := mulVec_eq_basic_add_nonbasic A B y
  rw [hy] at hsplit
  have hsub : basisSubmatrix A B *ᵥ (fun i : B ↦ y i.1) =
      b - nonbasicSubmatrix A B *ᵥ (fun j : {j : n // j ∉ B} ↦ y j.1) :=
    eq_sub_of_add_eq hsplit.symm
  have hyB : (fun i : B ↦ y i.1) =
      basisInv hB *ᵥ b - basisInv hB *ᵥ (nonbasicSubmatrix A B *ᵥ
        (fun j : {j : n // j ∉ B} ↦ y j.1)) := by
    have h1 := congrArg (basisInv hB *ᵥ ·) hsub
    rwa [basisInv_mulVec_eq_symm, basisEquiv_symm_mulVec, Matrix.mulVec_sub] at h1
  ext i
  rw [basicSolution_apply_of_mem hB b i.2, tableauMatrix_def, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec]
  have hi := congrFun hyB i
  simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢
  linarith

private lemma obj_sub_eq_neg_reducedObjMatrix_mulVec [Fintype m] [Fintype n] [DecidableEq n]
    {k : ℕ} {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} (C : Matrix (Fin k) n ℝ)
    (hB : IsLPBasis A B) {y : n → ℝ} (hy : A *ᵥ y = b) :
    C *ᵥ y - C *ᵥ basicSolution hB b =
      -(reducedObjMatrix C hB *ᵥ (fun j : {j : n // j ∉ B} ↦ y j.1)) := by
  rw [← Matrix.mulVec_sub, mulVec_eq_basic_add_nonbasic C B (y - basicSolution hB b)]
  have hBpart : (fun i : B ↦ (y - basicSolution hB b) i.1) =
      tableauMatrix hB *ᵥ (fun j : {j : n // j ∉ B} ↦ y j.1) :=
    basic_sub_eq_tableauMatrix_mulVec hB hy
  have hNpart : (fun j : {j : n // j ∉ B} ↦ (y - basicSolution hB b) j.1) =
      (fun j : {j : n // j ∉ B} ↦ y j.1) := by ext j; simp [j.2]
  rw [hBpart, hNpart, tableauMatrix_def, reducedObjMatrix_def, Matrix.sub_mulVec, Matrix.neg_mulVec,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Feasibility predicate for the Evans–Steuer auxiliary LP (Theorem 7.2 / Lemma 2.4). -/
def evansSteuerAuxFeasible [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (x : n → ℝ)
    (u : {j : n // j ∉ B} → ℝ) (v : Fin k → ℝ) (s : {i : B // x i.1 = 0} → ℝ) : Prop :=
  let _ := Fintype.ofFinite {j : n // j ∉ B}
  reducedObjMatrix C hB *ᵥ u + v = 0 ∧
    (∀ i : {i : B // x i.1 = 0}, (tableauMatrix hB *ᵥ u) i.1 - s i = 0) ∧
    (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ s i)

/-- Definitional equality for `evansSteuerAuxFeasible`. -/
theorem evansSteuerAuxFeasible_def [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (x : n → ℝ)
    (u : {j : n // j ∉ B} → ℝ) (v : Fin k → ℝ) (s : {i : B // x i.1 = 0} → ℝ) :
    evansSteuerAuxFeasible C hB x u v s =
      (let _ := Fintype.ofFinite {j : n // j ∉ B};
        reducedObjMatrix C hB *ᵥ u + v = 0 ∧
          (∀ i : {i : B // x i.1 = 0}, (tableauMatrix hB *ᵥ u) i.1 - s i = 0) ∧
          (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ s i)) := by rfl

/-- Characterization of `evansSteuerAuxFeasible` for any `Fintype` instance on `{j : n // j ∉ B}`.
-/
theorem evansSteuerAuxFeasible_iff [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} {C : Matrix (Fin k) n ℝ} {hB : IsLPBasis A B} {x : n → ℝ}
    {u : {j : n // j ∉ B} → ℝ} {v : Fin k → ℝ} {s : {i : B // x i.1 = 0} → ℝ}
    [Fintype {j : n // j ∉ B}] :
    evansSteuerAuxFeasible C hB x u v s ↔
      reducedObjMatrix C hB *ᵥ u + v = 0 ∧
        (∀ i : {i : B // x i.1 = 0}, (tableauMatrix hB *ᵥ u) i.1 - s i = 0) ∧
        (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ s i) := by
  rw [evansSteuerAuxFeasible_def]; congr!

/-- The origin `(0, 0, 0)` is always feasible for the Evans–Steuer auxiliary LP. -/
theorem evansSteuerAuxFeasible_zero [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (x : n → ℝ) :
    evansSteuerAuxFeasible C hB x 0 0 0 := by
  have := Fintype.ofFinite {j : n // j ∉ B}
  rw [evansSteuerAuxFeasible_iff]
  simp

/-- Objective value set `{∑ j, v j | evansSteuerAuxFeasible C hB x u v s}` of the auxiliary LP. -/
def evansSteuerAuxObjSet [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (x : n → ℝ) : Set ℝ :=
  {z : ℝ | ∃ u v s, evansSteuerAuxFeasible C hB x u v s ∧ z = ∑ j, v j}

/-- Definitional equality for `evansSteuerAuxObjSet`. -/
theorem evansSteuerAuxObjSet_def [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (x : n → ℝ) :
    evansSteuerAuxObjSet C hB x =
      {z : ℝ | ∃ u v s, evansSteuerAuxFeasible C hB x u v s ∧ z = ∑ j, v j} := by rfl

/-- Membership characterization for `evansSteuerAuxObjSet`. -/
@[simp]
theorem mem_evansSteuerAuxObjSet_iff [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} {C : Matrix (Fin k) n ℝ} {hB : IsLPBasis A B} {x : n → ℝ} {z : ℝ} :
    z ∈ evansSteuerAuxObjSet C hB x ↔
      ∃ u v s, evansSteuerAuxFeasible C hB x u v s ∧ z = ∑ j, v j := by rfl

/-- By positive homogeneity and feasibility of `(0, 0, 0)`, `evansSteuerAuxObjSet` is bounded above
if and only if `0` is its greatest element. -/
theorem bddAbove_evansSteuerAuxObjSet_iff_isGreatest_zero [Fintype m] [Finite n] {k : ℕ}
    {A : Matrix m n ℝ} {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B)
    (x : n → ℝ) :
    BddAbove (evansSteuerAuxObjSet C hB x) ↔ IsGreatest (evansSteuerAuxObjSet C hB x) 0 := by
  have := Fintype.ofFinite {j : n // j ∉ B}
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨⟨0, 0, 0, evansSteuerAuxFeasible_zero C hB x, by simp⟩, ?_⟩,
    fun h ↦ h.bddAbove⟩
  rintro z ⟨u, v, s, hfeas, rfl⟩
  by_contra hpos
  have hz : 0 < ∑ j : Fin k, v j := not_le.mp hpos
  let t : ℝ := (max M 0 + 1) / (∑ j : Fin k, v j)
  have ht : 0 ≤ t := div_nonneg (by linarith [le_max_right M 0]) hz.le
  rw [evansSteuerAuxFeasible_iff] at hfeas
  obtain ⟨hR, hY, hu, hv, hs⟩ := hfeas
  have hmem : t * ∑ j : Fin k, v j ∈ evansSteuerAuxObjSet C hB x := by
    refine ⟨t • u, t • v, t • s, ?_, by simp [Finset.mul_sum]⟩
    rw [evansSteuerAuxFeasible_iff]
    exact ⟨by rw [Matrix.mulVec_smul, ← smul_add, hR, smul_zero],
      fun i ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_sub, hY i, mul_zero],
      fun j ↦ mul_nonneg ht (hu j), fun i ↦ mul_nonneg ht (hv i), fun i ↦ mul_nonneg ht (hs i)⟩
  have hle := hM hmem
  have hval : t * ∑ j : Fin k, v j = max M 0 + 1 := div_mul_cancel₀ _ hz.ne'
  linarith [le_max_left M 0]

/-- **Evans–Steuer Lemma 2.4 / Theorem 7.2**: a BFS `x` with basis `B` is
efficient if and only if `evansSteuerAuxObjSet C hx.isLPBasis x` is bounded above. -/
theorem isEfficientSol_vLP_iff_evansSteuerAux_bddAbove [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {C : Matrix (Fin k) n ℝ} {x : n → ℝ}
    (hx : IsBasicFeasibleFor A b B x) :
    IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x ↔
      BddAbove (evansSteuerAuxObjSet C hx.isLPBasis x) := by
  classical
  obtain ⟨hB, rfl, hnonneg⟩ := hx
  constructor
  · intro heff
    rw [isEfficientSol_iff] at heff
    refine ⟨0, ?_⟩
    rintro z ⟨u, v, s, hfeas, rfl⟩
    rw [evansSteuerAuxFeasible_iff] at hfeas
    obtain ⟨hR, hY, hu, hv, hs⟩ := hfeas
    have hAd : A *ᵥ basicDir hB u = 0 := mulVec_basicDir hB u
    have hCd : C *ᵥ basicDir hB u = v := by
      rw [mulVec_C_basicDir, eq_neg_of_add_eq_zero_right hR]
    have hd_zero : ∀ j, basicSolution hB b j = 0 → 0 ≤ basicDir hB u j := fun j hxj ↦ by
      by_cases hj : j ∈ B
      · simp only [basicDir, hj, ↓reduceDIte]
        linarith [hY ⟨⟨j, hj⟩, hxj⟩, hs ⟨⟨j, hj⟩, hxj⟩]
      · simp only [basicDir, hj, ↓reduceDIte]; exact hu ⟨j, hj⟩
    obtain ⟨t, ht_pos, ht_nonneg⟩ := exists_pos_step_nonneg hnonneg hd_zero
    have hy_mem : basicSolution hB b + t • basicDir hB u ∈ lpFeasibleSet A b := by
      rw [mem_lpFeasibleSet_iff]
      exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_basicSolution, hAd, smul_zero,
        add_zero], ht_nonneg⟩
    have hCeq := heff.2 _ hy_mem fun l ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hCd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg ht_pos.le (hv l)]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hCd] at hCeq
    have hv0 : v = 0 := (smul_eq_zero.mp (add_eq_left.mp hCeq)).resolve_left ht_pos.ne'
    simp [hv0]
  · intro hbdd
    have hgreat := (bddAbove_evansSteuerAuxObjSet_iff_isGreatest_zero C hB _).mp hbdd
    rw [isEfficientSol_iff]
    refine ⟨by rw [mem_lpFeasibleSet_iff]; exact ⟨mulVec_basicSolution hB b, hnonneg⟩,
      fun y hy hle ↦ ?_⟩
    obtain ⟨hAy, hy0⟩ := mem_lpFeasibleSet_iff.mp hy
    let u : {j : n // j ∉ B} → ℝ := fun j ↦ y j.1
    let v : Fin k → ℝ := C *ᵥ y - C *ᵥ basicSolution hB b
    let s : {i : B // basicSolution hB b i.1 = 0} → ℝ := fun i ↦ y i.1.1
    have hfeas : evansSteuerAuxFeasible C hB (basicSolution hB b) u v s := by
      rw [evansSteuerAuxFeasible_iff]
      refine ⟨?_, ?_, fun j ↦ hy0 j.1, fun l ↦ sub_nonneg.mpr (hle l), fun i ↦ hy0 i.1.1⟩
      · change reducedObjMatrix C hB *ᵥ u + (C *ᵥ y - C *ᵥ basicSolution hB b) = 0
        rw [obj_sub_eq_neg_reducedObjMatrix_mulVec C hB hAy, add_neg_cancel]
      · intro i
        have htab := congrFun (basic_sub_eq_tableauMatrix_mulVec hB hAy) i.1
        change (tableauMatrix hB *ᵥ u) i.1 - y i.1.1 = 0
        rw [← htab, i.2, sub_zero, sub_self]
    have hv_nonneg : ∀ l ∈ (Finset.univ : Finset (Fin k)), 0 ≤ v l := fun l _ ↦
      sub_nonneg.mpr (hle l)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hv_nonneg).mp
      (le_antisymm (hgreat.2 ⟨u, v, s, hfeas, rfl⟩) (Finset.sum_nonneg hv_nonneg))
    ext l; exact sub_eq_zero.mp (hall l (Finset.mem_univ l))

/-- Objective value set for the non-degenerate Evans–Steuer auxiliary LP (Remark 7.3). -/
noncomputable def evansSteuerNondegObjSet [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) : Set ℝ :=
  let _ := Fintype.ofFinite {j : n // j ∉ B}
  {z : ℝ | ∃ (u : {j : n // j ∉ B} → ℝ) (v : Fin k → ℝ),
    reducedObjMatrix C hB *ᵥ u + v = 0 ∧ (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧ z = ∑ j, v j}

/-- Definitional equality for `evansSteuerNondegObjSet`. -/
theorem evansSteuerNondegObjSet_def [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) :
    evansSteuerNondegObjSet C hB =
      (let _ := Fintype.ofFinite {j : n // j ∉ B};
        {z : ℝ | ∃ (u : {j : n // j ∉ B} → ℝ) (v : Fin k → ℝ),
          reducedObjMatrix C hB *ᵥ u + v = 0 ∧ (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧
            z = ∑ j, v j}) := by rfl

/-- Membership characterization for `evansSteuerNondegObjSet`. -/
theorem mem_evansSteuerNondegObjSet_iff [Fintype m] [Finite n] {k : ℕ} {A : Matrix m n ℝ}
    {B : Finset n} {C : Matrix (Fin k) n ℝ} {hB : IsLPBasis A B} {z : ℝ}
    [Fintype {j : n // j ∉ B}] :
    z ∈ evansSteuerNondegObjSet C hB ↔
      ∃ (u : {j : n // j ∉ B} → ℝ) (v : Fin k → ℝ),
        reducedObjMatrix C hB *ᵥ u + v = 0 ∧ (∀ j, 0 ≤ u j) ∧ (∀ i, 0 ≤ v i) ∧
          z = ∑ j, v j := by
  rw [evansSteuerNondegObjSet_def, Set.mem_ofPred_eq]; congr!

/-- **Remark 7.3 (Non-degenerate Evans–Steuer Auxiliary LP Test)**: for a non-degenerate BFS `x`
with basis `B`, efficiency is equivalent to boundedness of `evansSteuerNondegObjSet`. -/
theorem isEfficientSol_vLP_iff_evansSteuerNondeg_bddAbove [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {C : Matrix (Fin k) n ℝ} {x : n → ℝ}
    (hx : IsNonDegenerateBFS A b B x) :
    IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x ↔
      BddAbove (evansSteuerNondegObjSet C hx.isBasicFeasibleFor.isLPBasis) := by
  classical
  rw [isEfficientSol_vLP_iff_evansSteuerAux_bddAbove hx.isBasicFeasibleFor]
  have hEq : evansSteuerAuxObjSet C hx.isBasicFeasibleFor.isLPBasis x =
      evansSteuerNondegObjSet C hx.isBasicFeasibleFor.isLPBasis := by
    ext z
    rw [mem_evansSteuerAuxObjSet_iff, mem_evansSteuerNondegObjSet_iff]
    constructor
    · rintro ⟨u, v, s, hfeas, rfl⟩
      rw [evansSteuerAuxFeasible_iff] at hfeas
      exact ⟨u, v, hfeas.1, hfeas.2.2.1, hfeas.2.2.2.1, rfl⟩
    · rintro ⟨u, v, hR, hu, hv, rfl⟩
      refine ⟨u, v, fun i ↦ False.elim ((hx.2 i.1.1 i.1.2).ne' i.2), ?_, rfl⟩
      rw [evansSteuerAuxFeasible_iff]
      exact ⟨hR, fun i ↦ False.elim ((hx.2 i.1.1 i.1.2).ne' i.2), hu, hv,
        fun i ↦ False.elim ((hx.2 i.1.1 i.1.2).ne' i.2)⟩
  rw [hEq]

end EvansSteuerAuxLP

/-! ### 6. KKT Reduced-Cost Optimality Conditions -/

section KKTReducedCost

variable {m n : Type*}

/-- The reduced-cost vector `Rᵀ *ᵥ p` for weight vector `p : Fin k → ℝ` at basis `B`. -/
noncomputable def reducedCostVec [Fintype m] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (p : Fin k → ℝ) :
    {j : n // j ∉ B} → ℝ :=
  (reducedObjMatrix C hB)ᵀ *ᵥ p

/-- Definitional equality for `reducedCostVec`. -/
theorem reducedCostVec_def [Fintype m] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (p : Fin k → ℝ) :
    reducedCostVec C hB p = (reducedObjMatrix C hB)ᵀ *ᵥ p := by rfl

/-- Explicit KKT formula `(\ref{KKT})`:
`reducedCostVec C hB p = A_Nᵀ *ᵥ (A_B⁻ᵀ *ᵥ (C_Bᵀ *ᵥ p)) - C_Nᵀ *ᵥ p`. -/
theorem reducedCostVec_eq [Fintype m] {k : ℕ} {A : Matrix m n ℝ} {B : Finset n}
    (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B) (p : Fin k → ℝ) :
    reducedCostVec C hB p =
      (nonbasicSubmatrix A B)ᵀ *ᵥ
        ((basisInv hB)ᵀ *ᵥ ((C.submatrix id (Subtype.val : B → n))ᵀ *ᵥ p)) -
        (C.submatrix id (Subtype.val : {j : n // j ∉ B} → n))ᵀ *ᵥ p := by
  rw [reducedCostVec_def, reducedObjMatrix_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Sufficiency of nonnegative reduced costs (`(\ref{KKT})`) for maximizing `(Cᵀ *ᵥ p) ⬝ᵥ ·` at a
basic feasible solution `x`. -/
theorem isMaxOn_of_reducedCostVec_nonneg [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {C : Matrix (Fin k) n ℝ}
    {p : Fin k → ℝ} {x : n → ℝ} (hx : IsBasicFeasibleFor A b B x)
    (hrc : ∀ j, 0 ≤ reducedCostVec C hx.isLPBasis p j) :
    ∀ y ∈ lpFeasibleSet A b, (Cᵀ *ᵥ p) ⬝ᵥ y ≤ (Cᵀ *ᵥ p) ⬝ᵥ x := by
  classical
  obtain ⟨hB, rfl, _⟩ := hx
  intro y hy
  obtain ⟨hAy, hy0⟩ := mem_lpFeasibleSet_iff.mp hy
  have hdiff : (Cᵀ *ᵥ p) ⬝ᵥ y - (Cᵀ *ᵥ p) ⬝ᵥ basicSolution hB b =
      -(reducedCostVec C hB p ⬝ᵥ (fun j : {j : n // j ∉ B} ↦ y j.1)) := by
    rw [transpose_mulVec_dotProduct, transpose_mulVec_dotProduct, ← dotProduct_sub,
      obj_sub_eq_neg_reducedObjMatrix_mulVec C hB hAy, dotProduct_neg,
      ← transpose_mulVec_dotProduct, ← reducedCostVec_def]
  have hnonneg : 0 ≤ reducedCostVec C hB p ⬝ᵥ (fun j : {j : n // j ∉ B} ↦ y j.1) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hrc j) (hy0 j.1)
  linarith

/-- Necessity and sufficiency of `(\ref{KKT})` for a non-degenerate BFS `x` with basis `B`. -/
theorem isMaxOn_iff_reducedCostVec_nonneg_of_nondegenerate [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {C : Matrix (Fin k) n ℝ}
    {p : Fin k → ℝ} {x : n → ℝ} (hx : IsNonDegenerateBFS A b B x) :
    (∀ y ∈ lpFeasibleSet A b, (Cᵀ *ᵥ p) ⬝ᵥ y ≤ (Cᵀ *ᵥ p) ⬝ᵥ x) ↔
      ∀ j, 0 ≤ reducedCostVec C hx.isBasicFeasibleFor.isLPBasis p j := by
  classical
  refine ⟨fun hmax j₀ ↦ ?_, isMaxOn_of_reducedCostVec_nonneg hx.isBasicFeasibleFor⟩
  obtain ⟨⟨hB, rfl, hnonneg⟩, hpos⟩ := hx
  let u : {j : n // j ∉ B} → ℝ := Pi.single j₀ 1
  have hd_zero : ∀ j, basicSolution hB b j = 0 → 0 ≤ basicDir hB u j := fun j hxj ↦ by
    by_cases hj : j ∈ B
    · exact False.elim ((hpos j hj).ne' hxj)
    · simp only [basicDir, hj, ↓reduceDIte, u]
      by_cases hjj₀ : (⟨j, hj⟩ : {j : n // j ∉ B}) = j₀
      · simp [hjj₀]
      · simp [Pi.single_eq_of_ne hjj₀]
  obtain ⟨t, ht_pos, ht_nonneg⟩ := exists_pos_step_nonneg hnonneg hd_zero
  let y : n → ℝ := basicSolution hB b + t • basicDir hB u
  have hy_mem : y ∈ lpFeasibleSet A b := by
    rw [mem_lpFeasibleSet_iff]
    exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_basicSolution, mulVec_basicDir,
      smul_zero, add_zero], ht_nonneg⟩
  have hAy : A *ᵥ y = b := (mem_lpFeasibleSet_iff.mp hy_mem).1
  have hyN : (fun j : {j : n // j ∉ B} ↦ y j.1) = t • u := by ext j; simp [y, basicDir, j.2]
  have hdiff : (Cᵀ *ᵥ p) ⬝ᵥ y - (Cᵀ *ᵥ p) ⬝ᵥ basicSolution hB b =
      -(t * reducedCostVec C hB p j₀) := by
    rw [transpose_mulVec_dotProduct, transpose_mulVec_dotProduct, ← dotProduct_sub,
      obj_sub_eq_neg_reducedObjMatrix_mulVec C hB hAy, dotProduct_neg,
      ← transpose_mulVec_dotProduct, ← reducedCostVec_def, hyN, dotProduct_smul, smul_eq_mul]
    simp [u, dotProduct, Pi.single_apply]
  have hle := hmax y hy_mem
  nlinarith

/-- Exact KKT optimality characterization for an arbitrary (possibly degenerate) basic feasible
solution `x` with basis `B`. -/
theorem isMaxOn_iff_exists_degenerateKKT [Fintype m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {B : Finset n} {C : Matrix (Fin k) n ℝ}
    {p : Fin k → ℝ} {x : n → ℝ} (hx : IsBasicFeasibleFor A b B x) :
    (∀ y ∈ lpFeasibleSet A b, (Cᵀ *ᵥ p) ⬝ᵥ y ≤ (Cᵀ *ᵥ p) ⬝ᵥ x) ↔
      ∃ lamB : B → ℝ, (∀ i, 0 ≤ lamB i) ∧ (∀ i, 0 < x i.1 → lamB i = 0) ∧
        ∀ j, 0 ≤ ((nonbasicSubmatrix A B)ᵀ *ᵥ
          ((basisInv hx.isLPBasis)ᵀ *ᵥ
            ((C.submatrix id (Subtype.val : B → n))ᵀ *ᵥ p + lamB)) -
          (C.submatrix id (Subtype.val : {j : n // j ∉ B} → n))ᵀ *ᵥ p) j := by
  classical
  obtain ⟨hB, rfl, hnonneg⟩ := hx
  let c : n → ℝ := Cᵀ *ᵥ p
  have hcB : (C.submatrix id (Subtype.val : B → n))ᵀ *ᵥ p = fun i : B ↦ c i.1 := rfl
  have hcN : (C.submatrix id (Subtype.val : {j : n // j ∉ B} → n))ᵀ *ᵥ p =
      fun j : {j : n // j ∉ B} ↦ c j.1 := rfl
  have hfeas : LinearProgramming.IsPrimalFeasible A b (basicSolution hB b) :=
    ⟨mulVec_basicSolution hB b, hnonneg⟩
  constructor
  · intro hmax
    have hxopt : LinearProgramming.IsPrimalOptimal A b (-c) (basicSolution hB b) :=
      ⟨hfeas, fun y hy ↦ by
        rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff]; exact hmax y hy⟩
    obtain ⟨μ, hμ, hgap⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxopt
    have hcs := (LinearProgramming.complementary_slackness_iff hfeas hμ).mp hgap.symm
    let lamB : B → ℝ := fun i ↦ LinearProgramming.dualSlack A (-c) μ i.1
    refine ⟨lamB, fun i ↦ hμ.dualSlack_nonneg i.1,
      fun i hi ↦ (mul_eq_zero.mp (hcs i.1)).resolve_right hi.ne', fun j ↦ ?_⟩
    have hB_eq : (basisSubmatrix A B)ᵀ *ᵥ (-μ) = (fun i : B ↦ c i.1) + lamB := by
      ext i
      simp only [lamB, LinearProgramming.dualSlack_apply, Matrix.mulVec_neg, Pi.neg_apply,
        Pi.add_apply]
      change -(Aᵀ *ᵥ μ) i.1 = c i.1 + (-c i.1 - (Aᵀ *ᵥ μ) i.1); ring
    have hμ_eq : -μ = (basisInv hB)ᵀ *ᵥ ((fun i : B ↦ c i.1) + lamB) := by
      rw [← hB_eq, basisInv_transpose_mulVec_basisSubmatrix_transpose]
    rw [hcB, hcN, ← hμ_eq]
    have hge := hμ.dualSlack_nonneg j.1
    simp only [LinearProgramming.dualSlack_apply, Pi.neg_apply] at hge
    change 0 ≤ ((Aᵀ *ᵥ (-μ)) j.1) - c j.1
    rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith
  · rintro ⟨lamB, hlam0, hlamcs, hrc⟩
    let μ : m → ℝ := -((basisInv hB)ᵀ *ᵥ ((fun i : B ↦ c i.1) + lamB))
    have hAt : ∀ j (hj : j ∈ B), (Aᵀ *ᵥ μ) j = -(c j + lamB ⟨j, hj⟩) := fun j hj ↦ by
      have h1 := congrFun (basisSubmatrix_transpose_mulVec_basisInv_transpose hB
        ((fun i : B ↦ c i.1) + lamB)) ⟨j, hj⟩
      have h2 : (Aᵀ *ᵥ μ) j = -(((basisSubmatrix A B)ᵀ *ᵥ ((basisInv hB)ᵀ *ᵥ
          ((fun i : B ↦ c i.1) + lamB))) ⟨j, hj⟩) := by
        simp only [μ, Matrix.mulVec_neg, Pi.neg_apply]; rfl
      rw [h2, h1]; rfl
    have hμ : LinearProgramming.IsDualFeasible A (-c) μ := by
      rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
      intro j
      by_cases hj : j ∈ B
      · rw [LinearProgramming.dualSlack_apply, Pi.neg_apply, hAt j hj]; linarith [hlam0 ⟨j, hj⟩]
      · have hNj := hrc ⟨j, hj⟩; rw [hcB, hcN] at hNj
        have heq : (Aᵀ *ᵥ μ) j =
            -((nonbasicSubmatrix A B)ᵀ *ᵥ ((basisInv hB)ᵀ *ᵥ ((fun i : B ↦ c i.1) + lamB)))
              ⟨j, hj⟩ := by simp [μ, Matrix.mulVec_neg]; rfl
        rw [LinearProgramming.dualSlack_apply, Pi.neg_apply, heq]
        simp only [Pi.sub_apply] at hNj; linarith
    have hcs : ∀ j, LinearProgramming.dualSlack A (-c) μ j * basicSolution hB b j = 0 := fun j ↦ by
      by_cases hj : j ∈ B
      · rcases (hnonneg j).eq_or_lt with hx0 | hxpos
        · simp [← hx0]
        · have hslack : LinearProgramming.dualSlack A (-c) μ j = lamB ⟨j, hj⟩ := by
            rw [LinearProgramming.dualSlack_apply, Pi.neg_apply, hAt j hj]; ring
          rw [hslack, hlamcs ⟨j, hj⟩ hxpos, zero_mul]
      · simp [hj]
    have hxopt := LinearProgramming.isPrimalOptimal_of_complementary_slackness hfeas hμ hcs
    intro y hy
    have hle := hxopt.le_dotProduct hy
    rwa [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle

end KKTReducedCost

end Papers.arxiv_2502_13697
