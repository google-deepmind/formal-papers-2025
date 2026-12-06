module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Fredes, Jean-François Marckert, "A
   combinatorial perspective on the Kemeny constant and more", arXiv:2510.26207,
   https://arxiv.org/abs/2510.26207. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.QuasiPower
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Core Definitions, Adjugate Invariant Measure, and Kemeny Polynomials (`arXiv:2510.26207`)

Foundational definitions and preliminary algebraic/probabilistic results for the formalization of
Luis Fredes and Jean-François Marckert, *A combinatorial perspective on the Kemeny constant and
more* (`Main.tex`):

1. **Kernel & irreducibility bridge**: `transitionKernel` associating a
   row-stochastic real matrix `M` (`IsStochasticMatrix M`) to a finite-state
   Markov kernel via `Matrix.rowStochastic.toKernel`, multi-step transition singleton masses
   (`transitionKernel_pow_apply_singleton`), and exact irreducibility equivalence
   (`isIrreducible_transitionKernel_iff`).
2. **Deleted submatrices and minor polynomials**: `submatrixErase`
   ($\mathsf{M}^{(v)}$), the minor polynomials `minorDetPoly`
   ($\pi_v(x) = \det(\mathrm{Id}_{d-1} - x\mathsf{M}^{(v)})$),
   their real and complex evaluations `minorDet` / `minorDetC`, diagonal adjugate identities
   (`adjugate_one_sub_smul_diag`), and entire complex analyticity (`analyticOnNhd_minorDetC`).
3. **Adjugate invariant measure and strict positivity**: `stationaryDetMeasure`
   ($\pi_v = \det(\mathrm{Id}_{d-1} - \mathsf{M}^{(v)})$), partition sum `detPartitionSum`
   ($\mathbf{Z}$), stationary probability vector `stationaryDetProb` ($\rho$), column constancy of
   $\mathrm{Adj}(\mathrm{Id}_d - \mathsf{M})$ (`adjugate_one_sub_eq_stationaryDetMeasure`),
   strict positivity `minorDet_pos_of_mem_Icc` for all $x \in [0, 1]$, and uniqueness/kernel
   invariance of $\rho$.
4. **Kemeny polynomial $\mathbf{K}^{\ge 0}(X)$**: `detOneSubPoly`
   ($\det(\mathrm{Id}_d - X\mathsf{M})$) and `kemenyPoly`
   ($\mathbf{K}^{\ge 0}(X) = \det(\mathrm{Id}_d - X\mathsf{M}) / (1 - X)$), degree
   characterization (`natDegree_kemenyPoly_eq_iff`), and evaluation at $x = 1$ via Jacobi's
   adjugate formula (`kemenyPoly_eval_one`).
5. **Hitting times, PGFs, and Kemeny series**: `hittingTimeGe`
   ($\tau_v^{\ge t}$), natural projection `hittingTimeGeNat`, almost-sure finiteness for
   irreducible chains (`ae_hittingTimeGe_ne_top`), law `hittingLaw`, PGF `hittingPgf`
   ($\mathsf{G}_{u,v}^{\ge t}$), real mean hitting times `meanHittingTimeReal` bridged to
   `Kernel.meanHittingTime` and `Kernel.meanReturnTime`, weighted sums `kemenyWeightedSum`
   ($Q^{\ge t}(u)$) / `stationaryHittingMean`, and the complex series `kemenySeries`
   ($\mathbf{K}_u^{\ge t}(x)$).

## Main declarations

* `transitionKernel`, `transitionKernel_pow_apply_singleton`,
  `isIrreducible_transitionKernel_iff`.
* `submatrixErase`, `minorDetPoly`,
  `minorDet`, `minorDetC`,
  `natDegree_minorDetPoly_le`, `adjugate_one_sub_smul_diag`,
  `analyticOnNhd_minorDetC`.
* `stationaryDetMeasure`, `detPartitionSum`,
  `stationaryDetProb`,
  `adjugate_one_sub_eq_stationaryDetMeasure`,
  `isStationaryMeasure_stationaryDetMeasure`,
  `minorDet_pos_of_mem_Icc`, `stationaryDetProb_pos`,
  `isProbDist_stationaryDetProb`,
  `isStationaryMeasure_stationaryDetProb`,
  `stationaryDetProb_eq_of_isStationaryMeasure`,
  `invariant_probVecMeasure_stationaryDetProb`.
* `detOneSubPoly`, `kemenyPoly`,
  `detOneSubPoly_eval_one`, `one_sub_X_dvd_detOneSubPoly`,
  `one_sub_X_mul_kemenyPoly`, `natDegree_kemenyPoly_le`,
  `natDegree_kemenyPoly_eq_iff`, `kemenyPoly_aeval_eq_div`,
  `kemenyPoly_eval_one`.
* `hittingTimeGe`, `hittingTimeGeNat`,
  `ae_hittingTimeGe_ne_top`, `hittingLaw`,
  `hittingPgf`, `meanHittingTimeReal`,
  `meanHittingTimeReal_zero_eq_toReal_meanHittingTime`,
  `meanHittingTimeReal_one_self_eq_toReal_meanReturnTime`,
  `kemenyWeightedSum`, `stationaryHittingMean`,
  `kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean`,
  `kemenySeries`.

## Source correspondence

Corresponds to `Main.tex` (introduction, and `\label{pro:qdt}` $(i)$ extended to $[0, 1]$):
* Adjugate invariant measure and `\label{cor:hsg}`: `stationaryDetMeasure`, `detPartitionSum`,
  `stationaryDetProb`, `adjugate_one_sub_eq_stationaryDetMeasure`,
  `isStationaryMeasure_stationaryDetMeasure`, `stationaryDetProb_eq_of_isStationaryMeasure`,
  `invariant_probVecMeasure_stationaryDetProb`.
* Hitting times $\tau_v^{\ge t}$ and `\label{eq:qsqdd}`: `hittingTimeGe`,
  `hittingTimeGeNat`, `ae_hittingTimeGe_ne_top`, `hittingLaw`, `hittingPgf`,
  `meanHittingTimeReal`.
* Weighted sums $Q^{\ge t}(u)$ and `\label{eq:Kut}` / `\label{eq:JF}`:
  `kemenyWeightedSum`, `stationaryHittingMean`, `kemenySeries`.
* Minor polynomials $\pi_u(x)$ and `\label{theo:laK}`$(ii)$ / `\label{eq:laK}`:
  `submatrixErase`, `minorDetPoly`, `minorDet`, `minorDetC`, `detOneSubPoly`, `kemenyPoly`,
  `natDegree_kemenyPoly_eq_iff`, `kemenyPoly_eval_one`.
* Positivity of $\pi_v(x)$ on $[0, 1]$ (`\label{pro:qdt}`$(i)$): `minorDet_pos_of_mem_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2510_26207

/-! ### 1. Kernel and irreducibility bridge -/

section KernelBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma map_coe_nnreal_pow (A : Matrix V V ℝ≥0) (n : ℕ) :
    (A ^ n).map ((↑) : ℝ≥0 → ℝ) = (A.map ((↑) : ℝ≥0 → ℝ)) ^ n := by
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The Markov kernel on `V` associated with a real row-stochastic matrix `M`, constructed via
`Matrix.rowStochastic.toKernel`. -/
noncomputable def transitionKernel {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) : Kernel V V :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun u v ↦ (⟨M u v, hM.nonneg u v⟩ : ℝ≥0),
      Matrix.mem_rowStochastic_iff_sum.2
        ⟨fun u v ↦ NNReal.coe_le_coe.mp (hM.nonneg u v), fun u ↦
          NNReal.coe_injective (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hM.row_sum u)⟩⟩

/-- Unfolding formula for `transitionKernel`. -/
theorem transitionKernel_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    transitionKernel hM = Matrix.rowStochastic.toKernel
      ⟨Matrix.of fun u v ↦ (⟨M u v, hM.nonneg u v⟩ : ℝ≥0),
        Matrix.mem_rowStochastic_iff_sum.2
          ⟨fun u v ↦ NNReal.coe_le_coe.mp (hM.nonneg u v), fun u ↦
            NNReal.coe_injective
              (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hM.row_sum u)⟩⟩ := rfl

/-- The transition kernel of a row-stochastic matrix is a Markov kernel. -/
instance isMarkovKernel_transitionKernel {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    IsMarkovKernel (transitionKernel hM) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- Single-step transition probability mass of `transitionKernel`. -/
@[simp, grind =]
theorem transitionKernel_apply_singleton {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (u v : V) : transitionKernel hM u {v} = ENNReal.ofReal (M u v) := by
  rw [transitionKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (hM.nonneg u v)]
  rfl

/-- Multi-step transition probability mass of `transitionKernel` equals the
corresponding entry of the matrix power `M ^ n`. -/
theorem transitionKernel_pow_apply_singleton {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (n : ℕ) (u v : V) : ((transitionKernel hM) ^ n) u {v} = ENNReal.ofReal ((M ^ n) u v) := by
  let S : Matrix.rowStochastic ℝ≥0 V :=
    ⟨Matrix.of fun u v ↦ (⟨M u v, hM.nonneg u v⟩ : ℝ≥0),
      Matrix.mem_rowStochastic_iff_sum.2
        ⟨fun u v ↦ NNReal.coe_le_coe.mp (hM.nonneg u v), fun u ↦
          NNReal.coe_injective (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hM.row_sum u)⟩⟩
  change ((Matrix.rowStochastic.toKernel S) ^ n) u {v} = ENNReal.ofReal ((M ^ n) u v)
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow]
  have hmap : S.val.map ((↑) : ℝ≥0 → ℝ) = M := by ext i j; rfl
  have hentry : (((S.val ^ n) u v : ℝ≥0) : ℝ) = (M ^ n) u v := by
    simpa [hmap] using congrFun (congrFun (map_coe_nnreal_pow S.val n) u) v
  rw [← hentry, ENNReal.ofReal_coe_nnreal]

/-- Counting-measure irreducibility of `transitionKernel` is equivalent to
matrix irreducibility `Matrix.IsIrreducible` of `M`. -/
theorem isIrreducible_transitionKernel_iff {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (transitionKernel hM).IsIrreducible Measure.count ↔ M.IsIrreducible := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches,
    Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hM.nonneg]
  have hpos : ∀ i : V, ∃ j : V, 0 < M i j := fun i ↦ by
    have hsum : 0 < ∑ j : V, M i j := by rw [hM.row_sum i]; exact zero_lt_one
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦ hM.nonneg i j).mp hsum
    exact ⟨j, hj⟩
  have hsc : (∀ x y : V, (transitionKernel hM).Reaches x y) ↔
      M.supportDigraph.IsStronglyConnected := by
    change _ ↔ ∀ x y : V, Relation.ReflTransGen M.supportDigraph.Adj x y
    refine forall₂_congr fun x y ↦ ?_
    rw [Kernel.reaches_def, Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hM.nonneg]
    refine exists_congr fun n ↦ ?_
    rw [transitionKernel_pow_apply_singleton, ENNReal.ofReal_pos]
  exact ⟨fun h ↦ ⟨hsc.mp h, hpos⟩, fun ⟨h, _⟩ ↦ hsc.mpr h⟩

end KernelBridge

/-! ### 2. Deleted submatrices and minor polynomials -/

section DeletedSubmatrices

/-- Principal submatrix of `M` obtained by deleting the row and column indexed by `v`. -/
def submatrixErase {V R : Type*} (M : Matrix V V R) (v : V) :
    Matrix {y : V // y ≠ v} {y : V // y ≠ v} R :=
  M.submatrix Subtype.val Subtype.val

/-- Unfolding formula for `submatrixErase`. -/
theorem submatrixErase_def {V R : Type*} (M : Matrix V V R) (v : V) :
    submatrixErase M v = M.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `submatrixErase`. -/
@[simp, grind =]
theorem submatrixErase_apply {V R : Type*} (M : Matrix V V R) (v : V) (i j : {y : V // y ≠ v}) :
    submatrixErase M v i j = M i.1 j.1 := rfl

/-- `submatrixErase` coincides with `Matrix.submatrixClass` on `{v}ᶜ`. -/
theorem submatrixErase_eq_submatrixClass {V R : Type*} (M : Matrix V V R) (v : V) :
    submatrixErase M v = Matrix.submatrixClass M ({v}ᶜ : Set V) := rfl

/-- Entrywise mapping commutes with `submatrixErase`. -/
@[simp, grind =]
theorem submatrixErase_map {V R S : Type*} (M : Matrix V V R) (v : V) (f : R → S) :
    (submatrixErase M v).map f = submatrixErase (M.map f) v := rfl

private lemma submatrixErase_one {V R : Type*} [DecidableEq V] [Zero R] [One R] (v : V) :
    submatrixErase (1 : Matrix V V R) v = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, Subtype.coe_injective.ne_iff]

private lemma submatrixErase_sub {V R : Type*} [Sub R] (A B : Matrix V V R) (v : V) :
    submatrixErase (A - B) v = submatrixErase A v - submatrixErase B v := rfl

private lemma submatrixErase_smul {V R S : Type*} [SMul S R] (c : S) (A : Matrix V V R) (v : V) :
    submatrixErase (c • A) v = c • submatrixErase A v := rfl

private lemma det_updateRow_single_self {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (v : V) :
    (A.updateRow v (Pi.single v 1)).det = (submatrixErase A v).det := by
  let m := Fintype.card {y : V // y ≠ v}
  let e' : Fin m ≃ {y : V // y ≠ v} := (Fintype.equivFin {y : V // y ≠ v}).symm
  let e : Fin (m + 1) ≃ V :=
    ⟨Fin.cases v fun i ↦ (e' i).1, fun x ↦ if hx : x = v then 0 else (e'.symm ⟨x, hx⟩).succ,
      fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(e' j).2]) i,
      fun x ↦ by by_cases hx : x = v <;> simp [hx]⟩
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := (A.updateRow v (Pi.single v 1)).submatrix e e
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow v (Pi.single v 1))]
  change B.det = _
  rw [Matrix.det_succ_row_zero B]
  have h0 : ∀ j : Fin (m + 1), j ≠ 0 → B 0 j = 0 := fun j hj ↦ by
    simp [B, show e 0 = v from rfl, show e j ≠ v from fun h ↦ hj (e.injective h)]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [h0 j hj]) (by simp),
    show B 0 0 = 1 by simp [B, e],
    show B.submatrix Fin.succ (Fin.succAbove 0) = (submatrixErase A v).submatrix e' e' from
      Matrix.ext fun i j ↦ by simp [B, e, Matrix.updateRow_ne (e' i).2],
    Matrix.det_submatrix_equiv_self e']
  simp

private lemma adjugate_diag_eq_det_submatrixErase {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (A : Matrix V V R) (v : V) :
    A.adjugate v v = (submatrixErase A v).det := by
  rw [Matrix.adjugate_apply, det_updateRow_single_self]

private lemma natDegree_prod_le_of_le_one {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, add_comm]
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma one_sub_X_smul_map_C_entry {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ)
    (i j : ι) :
    ((1 : Matrix ι ι ℝ[X]) - (Polynomial.X : ℝ[X]) • A.map Polynomial.C) i j =
      Polynomial.C ((1 : Matrix ι ι ℝ) i j) - Polynomial.C (A i j) * Polynomial.X := by
  by_cases hij : i = j
  · simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_one]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_zero]
    ring

private lemma natDegree_det_one_sub_X_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ((1 : Matrix ι ι ℝ[X]) - (Polynomial.X : ℝ[X]) • A.map Polynomial.C).det.natDegree ≤
      Fintype.card ι := by
  rw [Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  have hsign : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
      ∏ i : ι, ((1 : Matrix ι ι ℝ[X]) -
        (Polynomial.X : ℝ[X]) • A.map Polynomial.C) (σ i) i).natDegree
      ≤ (∏ i : ι, ((1 : Matrix ι ι ℝ[X]) -
        (Polynomial.X : ℝ[X]) • A.map Polynomial.C) (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsign.trans ?_
  simpa only [Finset.card_univ] using natDegree_prod_le_of_le_one Finset.univ _ fun i _ ↦ by
    rw [one_sub_X_smul_map_C_entry A (σ i) i]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)

end DeletedSubmatrices

section MinorPolynomials

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The minor polynomial $\pi_v(x) = \det(\mathrm{Id}_{d-1} - x \mathsf{M}^{(v)}) \in
\mathbb{R}[X]$ associated to state `v`. -/
noncomputable def minorDetPoly (M : Matrix V V ℝ) (v : V) : Polynomial ℝ :=
  ((1 : Matrix {y : V // y ≠ v} {y : V // y ≠ v} ℝ[X]) -
    (Polynomial.X : ℝ[X]) • (submatrixErase M v).map Polynomial.C).det

/-- Real evaluation $\det(\mathrm{Id}_{d-1} - x \mathsf{M}^{(v)})$ of the `v`-th minor
polynomial. -/
noncomputable def minorDet (M : Matrix V V ℝ) (v : V) (x : ℝ) : ℝ :=
  (1 - x • submatrixErase M v).det

/-- Complex evaluation $\det(\mathrm{Id}_{d-1} - z \mathsf{M}^{(v)})$ of the `v`-th minor
polynomial. -/
noncomputable def minorDetC (M : Matrix V V ℝ) (v : V) (z : ℂ) : ℂ :=
  (1 - z • (submatrixErase M v).map Complex.ofReal).det

/-- Unfolding formula for `minorDetPoly`. -/
theorem minorDetPoly_def (M : Matrix V V ℝ) (v : V) :
    minorDetPoly M v = ((1 : Matrix {y : V // y ≠ v} {y : V // y ≠ v} ℝ[X]) -
      (Polynomial.X : ℝ[X]) • (submatrixErase M v).map Polynomial.C).det := rfl

/-- Unfolding formula for `minorDet`. -/
theorem minorDet_def (M : Matrix V V ℝ) (v : V) (x : ℝ) :
    minorDet M v x = (1 - x • submatrixErase M v).det := rfl

/-- Unfolding formula for `minorDetC`. -/
theorem minorDetC_def (M : Matrix V V ℝ) (v : V) (z : ℂ) :
    minorDetC M v z = (1 - z • (submatrixErase M v).map Complex.ofReal).det := rfl

/-- Evaluating `minorDetPoly M v` at a real scalar `x` recovers `minorDet M v x`. -/
@[simp, grind =]
theorem minorDetPoly_eval (M : Matrix V V ℝ) (v : V) (x : ℝ) :
    (minorDetPoly M v).eval x = minorDet M v x := by
  rw [minorDetPoly_def, minorDet_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, mul_comm x]

/-- Evaluating `minorDetPoly M v` at a complex scalar `z` via `Polynomial.aeval` recovers
`minorDetC M v z`. -/
@[simp, grind =]
theorem minorDetPoly_aeval (M : Matrix V V ℝ) (v : V) (z : ℂ) :
    Polynomial.aeval z (minorDetPoly M v) = minorDetC M v z := by
  rw [minorDetPoly_def, minorDetC_def, ← AlgHom.coe_toRingHom (Polynomial.aeval z), RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, mul_comm z]

/-- Casting `minorDet M v x` to `ℂ` yields `minorDetC M v (x : ℂ)`. -/
@[simp, grind =]
theorem minorDet_ofReal (M : Matrix V V ℝ) (v : V) (x : ℝ) :
    (minorDet M v x : ℂ) = minorDetC M v (x : ℂ) := by
  rw [minorDet_def, minorDetC_def, ← Complex.coe_algebraMap, RingHom.map_det (algebraMap ℝ ℂ)]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Evaluating `minorDet M v` at `0` gives `1`. -/
@[simp, grind =]
theorem minorDet_zero (M : Matrix V V ℝ) (v : V) : minorDet M v 0 = 1 := by
  simp [minorDet_def]

/-- Evaluating `minorDetC M v` at `0` gives `1`. -/
@[simp, grind =]
theorem minorDetC_zero (M : Matrix V V ℝ) (v : V) : minorDetC M v 0 = 1 := by
  simp [minorDetC_def]

/-- Evaluating `minorDetPoly M v` at `0` gives `1`. -/
theorem minorDetPoly_eval_zero (M : Matrix V V ℝ) (v : V) : (minorDetPoly M v).eval 0 = 1 := by
  simp

/-- The minor polynomial `minorDetPoly M v` has degree at most `Fintype.card V - 1`. -/
theorem natDegree_minorDetPoly_le (M : Matrix V V ℝ) (v : V) :
    (minorDetPoly M v).natDegree ≤ Fintype.card V - 1 := by
  rw [minorDetPoly_def]
  have hcard : Fintype.card {y : V // y ≠ v} = Fintype.card V - 1 := by
    change Fintype.card {y : V // ¬ y = v} = Fintype.card V - 1
    rw [Fintype.card_subtype_compl]
    simp
  exact (natDegree_det_one_sub_X_smul_le (submatrixErase M v)).trans_eq hcard

/-- Diagonal entry `(1 - x • M).adjugate v v` equals `minorDet M v x`. -/
theorem adjugate_one_sub_smul_diag (M : Matrix V V ℝ) (x : ℝ) (v : V) :
    (1 - x • M).adjugate v v = minorDet M v x := by
  rw [adjugate_diag_eq_det_submatrixErase, submatrixErase_sub, submatrixErase_one,
    submatrixErase_smul, minorDet_def]

/-- Complex diagonal entry `(1 - z • M.map Complex.ofReal).adjugate v v` equals
`minorDetC M v z`. -/
theorem adjugate_one_sub_smul_diag_complex (M : Matrix V V ℝ) (z : ℂ) (v : V) :
    (1 - z • M.map Complex.ofReal).adjugate v v = minorDetC M v z := by
  rw [adjugate_diag_eq_det_submatrixErase, submatrixErase_sub, submatrixErase_one,
    submatrixErase_smul, ← submatrixErase_map, minorDetC_def]

/-- Polynomial diagonal entry `(1 - Polynomial.X • M.map Polynomial.C).adjugate v v` equals
`minorDetPoly M v`. -/
theorem adjugate_one_sub_smul_diag_poly (M : Matrix V V ℝ) (v : V) :
    ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).adjugate v v =
      minorDetPoly M v := by
  rw [adjugate_diag_eq_det_submatrixErase, submatrixErase_sub, submatrixErase_one,
    submatrixErase_smul, ← submatrixErase_map, minorDetPoly_def]

private lemma analyticOnNhd_aeval_polynomial (p : Polynomial ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ Polynomial.aeval z p) Set.univ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z : ℂ ↦ Polynomial.aeval z (p + q)) =
        (fun z : ℂ ↦ Polynomial.aeval z p) + fun z : ℂ ↦ Polynomial.aeval z q :=
      funext fun z ↦ map_add _ _ _
    rw [heq]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    exact analyticOnNhd_const.mul (analyticOnNhd_id.pow n)

/-- `minorDetC M v` is entire (complex-analytic on `Set.univ`). -/
theorem analyticOnNhd_minorDetC (M : Matrix V V ℝ) (v : V) :
    AnalyticOnNhd ℂ (minorDetC M v) Set.univ := by
  have heq : minorDetC M v = fun z ↦ Polynomial.aeval z (minorDetPoly M v) := by
    ext z; exact (minorDetPoly_aeval M v z).symm
  rw [heq]
  exact analyticOnNhd_aeval_polynomial (minorDetPoly M v)

/-- `minorDetC M v` is complex-differentiable everywhere on `ℂ`. -/
theorem differentiable_minorDetC (M : Matrix V V ℝ) (v : V) :
    Differentiable ℂ (minorDetC M v) :=
  fun z ↦ (analyticOnNhd_minorDetC M v z (Set.mem_univ z)).differentiableAt

end MinorPolynomials

/-! ### 3. Adjugate invariant measure and strict positivity -/

section StationaryDetMeasure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unnormalized adjugate invariant weight
$\pi_v = \det(\mathrm{Id}_{d-1} - \mathsf{M}^{(v)})$ associated to state `v`. -/
noncomputable def stationaryDetMeasure (M : Matrix V V ℝ) (v : V) : ℝ :=
  minorDet M v 1

/-- Unfolding formula for `stationaryDetMeasure`. -/
theorem stationaryDetMeasure_def (M : Matrix V V ℝ) (v : V) :
    stationaryDetMeasure M v = minorDet M v 1 := rfl

/-- The partition sum $\mathbf{Z} = \sum_{v \in V} \pi_v$ of the adjugate invariant weights. -/
noncomputable def detPartitionSum (M : Matrix V V ℝ) : ℝ :=
  ∑ v : V, stationaryDetMeasure M v

/-- Unfolding formula for `detPartitionSum`. -/
theorem detPartitionSum_def (M : Matrix V V ℝ) :
    detPartitionSum M = ∑ v : V, stationaryDetMeasure M v := rfl

/-- The normalized stationary probability vector $\rho_u = \pi_u / \mathbf{Z}$. -/
noncomputable def stationaryDetProb (M : Matrix V V ℝ) (u : V) : ℝ :=
  stationaryDetMeasure M u / detPartitionSum M

/-- Unfolding formula for `stationaryDetProb`. -/
theorem stationaryDetProb_def (M : Matrix V V ℝ) (u : V) :
    stationaryDetProb M u = stationaryDetMeasure M u / detPartitionSum M := rfl

private lemma one_sub_mulVec_one_eq_zero {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (1 - M) *ᵥ (1 : V → ℝ) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, hM.row_sum i]

private lemma det_one_sub_eq_zero [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (1 - M).det = 0 := by
  obtain ⟨k⟩ := ‹Nonempty V›
  have hsum : ∀ i, ∑ j, (1 - M) i j • (1 : ℝ) = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (one_sub_mulVec_one_eq_zero hM) i
  simpa using Matrix.det_smul_eq_zero_of_sum_smul_eq_zero (1 - M) hsum k

/-- For a nonempty irreducible row-stochastic matrix `M`, every column `v` of `(1 - M).adjugate`
is constant and equals `stationaryDetMeasure M v`. -/
theorem adjugate_one_sub_eq_stationaryDetMeasure [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    ∀ u v : V, (1 - M).adjugate u v = stationaryDetMeasure M v := by
  have hdet0 : (1 - M).det = 0 := det_one_sub_eq_zero hM
  have hmul : (1 - M) * (1 - M).adjugate = 0 := by
    rw [Matrix.mul_adjugate, hdet0, zero_smul]
  have hM1 : M *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [one_smul]
    ext i
    simp [Matrix.mulVec, dotProduct, hM.row_sum i]
  intro u v
  let w : V → ℝ := fun i ↦ (1 - M).adjugate i v
  have hw0 : (1 - M) *ᵥ w = 0 := by
    ext i
    simpa [w, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul i) v
  have hw : M *ᵥ w = (1 : ℝ) • w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw0
    rw [one_smul]
    exact hw0.symm
  obtain ⟨c, hc⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) hM1 hw
  have huv : (1 - M).adjugate u v = (1 - M).adjugate v v := by
    change w u = w v
    simp [hc]
  rw [huv, stationaryDetMeasure_def, ← adjugate_one_sub_smul_diag M 1 v, one_smul]

/-- The adjugate weight vector `stationaryDetMeasure M` is a stationary measure for `M`. -/
theorem isStationaryMeasure_stationaryDetMeasure [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    IsStationaryMeasure M (stationaryDetMeasure M) := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hmul : (1 - M).adjugate * (1 - M) = 0 := by
    rw [Matrix.adjugate_mul, det_one_sub_eq_zero hM, zero_smul]
  rw [isStationaryMeasure_iff]
  ext w
  have h0 : ∑ v : V, (1 - M).adjugate u₀ v * (1 - M) v w = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hmul u₀) w
  have h1 : ∑ v : V, stationaryDetMeasure M v * (1 - M) v w = 0 := by
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h0
    rw [adjugate_one_sub_eq_stationaryDetMeasure hM hIrr u₀ v]
  have hsub : stationaryDetMeasure M w - (stationaryDetMeasure M ᵥ* M) w = 0 := by
    simpa [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
      Matrix.vecMul, dotProduct, eq_comm] using h1
  exact (sub_eq_zero.mp hsub).symm

/-- For every $x \in [0, 1]$ and every state $v \in V$, the minor determinant $\pi_v(x)$ is
strictly positive. -/
theorem minorDet_pos_of_mem_Icc {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 < minorDet M v x := by
  have hsub : M.IsRowSubstochastic :=
    Matrix.IsRowSubstochastic.of_mem_rowStochastic
      ((isStochasticMatrix_iff_mem_rowStochastic M).mp hM)
  have hsc := hIrr.isStronglyConnected_supportDigraph
  intro x hx v
  have : Nonempty V := ⟨v⟩
  have hper : Matrix.perronRoot (submatrixErase M v) < 1 := by
    rw [submatrixErase_eq_submatrixClass]
    exact Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub ({v}ᶜ : Set V)
      fun i _ ↦ ⟨v, Set.notMem_compl_iff.mpr rfl, hsc i v⟩
  have hne : ∀ y ∈ Set.Icc (0 : ℝ) 1, minorDet M v y ≠ 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    · have hunit_inv : IsUnit (y⁻¹ • (1 : Matrix {z : V // z ≠ v} {z : V // z ≠ v} ℝ) -
          submatrixErase M v) :=
        Matrix.isUnit_smul_one_sub_of_perronRoot_lt
          (hper.trans_le ((one_le_inv₀ hy0).mpr hy.2))
      have hdet_inv : (y⁻¹ • (1 : Matrix {z : V // z ≠ v} {z : V // z ≠ v} ℝ) -
          submatrixErase M v).det ≠ 0 :=
        (Matrix.isUnit_iff_isUnit_det _).mp hunit_inv |>.ne_zero
      have hfac : (1 - y • submatrixErase M v) =
          y • (y⁻¹ • (1 : Matrix {z : V // z ≠ v} {z : V // z ≠ v} ℝ) - submatrixErase M v) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
      rw [minorDet_def, hfac, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hy0.ne') hdet_inv
  by_contra! hle
  have hlt : minorDet M v x < 0 := lt_of_le_of_ne hle (hne x hx)
  have hcont : ContinuousOn (fun y : ℝ ↦ minorDet M v y) (Set.Icc 0 x) := by
    have heq : (fun y : ℝ ↦ minorDet M v y) = fun y ↦ (minorDetPoly M v).eval y := by
      ext y; exact (minorDetPoly_eval M v y).symm
    rw [heq]
    exact (minorDetPoly M v).continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (minorDet M v x) (minorDet M v 0) := by
    rw [minorDet_zero]; exact ⟨hlt.le, zero_le_one⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx.1 hcont h0_mem
  exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hfc

/-- Each adjugate weight `stationaryDetMeasure M v` is strictly positive. -/
theorem stationaryDetMeasure_pos {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (v : V) : 0 < stationaryDetMeasure M v :=
  minorDet_pos_of_mem_Icc hM hIrr 1 ⟨zero_le_one, le_rfl⟩ v

/-- The partition sum `detPartitionSum M` is strictly positive on nonempty `V`. -/
theorem detPartitionSum_pos [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) : 0 < detPartitionSum M :=
  Finset.sum_pos (fun v _ ↦ stationaryDetMeasure_pos hM hIrr v) Finset.univ_nonempty

/-- Each stationary probability weight `stationaryDetProb M u` is strictly positive. -/
theorem stationaryDetProb_pos {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) : 0 < stationaryDetProb M u := by
  have : Nonempty V := ⟨u⟩
  exact div_pos (stationaryDetMeasure_pos hM hIrr u) (detPartitionSum_pos hM hIrr)

/-- The normalized adjugate vector `stationaryDetProb M` is a probability distribution on `V`. -/
theorem isProbDist_stationaryDetProb [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) : IsProbDist (stationaryDetProb M) := by
  refine isProbDist_iff.mpr ⟨fun u ↦ (stationaryDetProb_pos hM hIrr u).le, ?_⟩
  simp only [stationaryDetProb_def, ← Finset.sum_div, ← detPartitionSum_def]
  exact div_self (detPartitionSum_pos hM hIrr).ne'

/-- The normalized adjugate distribution `stationaryDetProb M` is stationary for `M`. -/
theorem isStationaryMeasure_stationaryDetProb [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    IsStationaryMeasure M (stationaryDetProb M) := by
  rw [isStationaryMeasure_iff]
  have hprob : stationaryDetProb M = (detPartitionSum M)⁻¹ • stationaryDetMeasure M := by
    ext u; rw [stationaryDetProb_def, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hprob, Matrix.smul_vecMul,
    (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_stationaryDetMeasure hM hIrr)]

/-- Any stationary probability distribution `ρ` for an irreducible row-stochastic matrix `M`
coincides with `stationaryDetProb M`. -/
theorem stationaryDetProb_eq_of_isStationaryMeasure [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) {ρ : V → ℝ}
    (hρ : IsProbDist ρ) (hStat : IsStationaryMeasure M ρ) :
    stationaryDetProb M = ρ := by
  have hρ_ne : ρ ≠ 0 := fun h ↦ by
    have hsum := hρ.sum_eq_one
    simp [h] at hsum
  have hprob := isProbDist_stationaryDetProb hM hIrr
  have huniq := Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq hIrr
    (stationaryDetProb_pos hM hIrr) hprob.sum_eq_one
    ((isStationaryMeasure_iff _ _).mp (isStationaryMeasure_stationaryDetProb hM hIrr))
    hρ_ne ((isStationaryMeasure_iff _ _).mp hStat)
  simpa [hρ.sum_eq_one] using huniq.2.symm

/-- The probability measure associated with `stationaryDetProb M` is invariant under
`transitionKernel hM`. -/
theorem invariant_probVecMeasure_stationaryDetProb [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) :
    (transitionKernel hM).Invariant
      (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure := by
  rw [transitionKernel_def, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  have hstat := congrFun
    ((isStationaryMeasure_iff _ _).mp (isStationaryMeasure_stationaryDetProb hM hIrr)) j
  simp only [Matrix.vecMul, dotProduct, IsProbDist.toPMF_apply, NNReal.coe_sum, NNReal.coe_mul,
    ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal (stationaryDetProb_pos hM hIrr _).le]
  exact hstat

end StationaryDetMeasure

/-! ### 4. Characteristic polynomial `detOneSubPoly` and Kemeny polynomial `kemenyPoly` -/

section KemenyPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The polynomial $\det(\mathrm{Id}_d - X \mathsf{M}) \in \mathbb{R}[X]$. -/
noncomputable def detOneSubPoly (M : Matrix V V ℝ) : Polynomial ℝ :=
  ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).det

/-- Unfolding formula for `detOneSubPoly`. -/
theorem detOneSubPoly_def (M : Matrix V V ℝ) :
    detOneSubPoly M = ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).det :=
  rfl

/-- Evaluating `detOneSubPoly M` at `x : ℝ` gives `(1 - x • M).det`. -/
@[simp, grind =]
theorem detOneSubPoly_eval (M : Matrix V V ℝ) (x : ℝ) :
    (detOneSubPoly M).eval x = (1 - x • M).det := by
  rw [detOneSubPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, mul_comm x]

/-- Evaluating `detOneSubPoly M` at `z : ℂ` gives `(1 - z • M.map Complex.ofReal).det`. -/
@[simp, grind =]
theorem detOneSubPoly_aeval (M : Matrix V V ℝ) (z : ℂ) :
    Polynomial.aeval z (detOneSubPoly M) = (1 - z • M.map Complex.ofReal).det := by
  rw [detOneSubPoly_def, ← AlgHom.coe_toRingHom (Polynomial.aeval z), RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, mul_comm z]

/-- Evaluating `detOneSubPoly M` at `0` yields `1`. -/
theorem detOneSubPoly_eval_zero (M : Matrix V V ℝ) : (detOneSubPoly M).eval 0 = 1 := by
  simp

/-- The Kemeny polynomial
$\mathbf{K}^{\ge 0}(X) = \det(\mathrm{Id}_d - X\mathsf{M}) / (1 - X) \in \mathbb{R}[X]$. -/
noncomputable def kemenyPoly (M : Matrix V V ℝ) : Polynomial ℝ :=
  detOneSubPoly M / (1 - Polynomial.X)

/-- Unfolding formula for `kemenyPoly`. -/
theorem kemenyPoly_def (M : Matrix V V ℝ) :
    kemenyPoly M = detOneSubPoly M / (1 - Polynomial.X) := rfl

/-- Evaluating `detOneSubPoly M` at `1` gives `0` for any nonempty row-stochastic matrix `M`. -/
theorem detOneSubPoly_eval_one [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (detOneSubPoly M).eval 1 = 0 := by
  rw [detOneSubPoly_eval, one_smul]
  exact det_one_sub_eq_zero hM

/-- The linear polynomial `1 - Polynomial.X` divides `detOneSubPoly M`. -/
theorem one_sub_X_dvd_detOneSubPoly [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (1 - Polynomial.X) ∣ detOneSubPoly M := by
  have hdvd : Polynomial.X - Polynomial.C (1 : ℝ) ∣ detOneSubPoly M :=
    Polynomial.dvd_iff_isRoot.mpr (detOneSubPoly_eval_one hM)
  rw [show (1 : Polynomial ℝ) - Polynomial.X = -(Polynomial.X - Polynomial.C 1) by simp]
  exact neg_dvd.mpr hdvd

/-- Polynomial factorization `(1 - Polynomial.X) * kemenyPoly M = detOneSubPoly M`. -/
theorem one_sub_X_mul_kemenyPoly [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (1 - Polynomial.X) * kemenyPoly M = detOneSubPoly M := by
  have hne : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := by
    intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp at h1
  rw [kemenyPoly_def]
  exact EuclideanDomain.mul_div_cancel' hne (one_sub_X_dvd_detOneSubPoly hM)

private lemma coeff_prod_card_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Finset.prod_insert has]
    set P := ∏ i ∈ s, f i
    have hP_deg : P.natDegree ≤ s.card := natDegree_prod_le_of_le_one s f fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have ha_eq : f a = Polynomial.C ((f a).coeff 1) * Polynomial.X +
        Polynomial.C ((f a).coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (hf a (Finset.mem_insert_self a s))
    have hC0_deg : (Polynomial.C ((f a).coeff 0) * P).natDegree < s.card + 1 := by
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_C, zero_add]
      exact Nat.lt_succ_of_le hP_deg
    conv_lhs => rw [ha_eq]
    rw [add_mul, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt hC0_deg, add_zero, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma coeff_detOneSubPoly_card (M : Matrix V V ℝ) :
    (detOneSubPoly M).coeff (Fintype.card V) = (-1) ^ Fintype.card V * M.det := by
  rw [detOneSubPoly_def, Matrix.det_apply']
  change (Polynomial.lcoeff ℝ (Fintype.card V))
    (∑ σ : Equiv.Perm V, ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
      ∏ i : V, ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C) (σ i) i) = _
  rw [map_sum, Matrix.det_apply', Finset.mul_sum]
  simp_rw [Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : (∏ i : V,
      ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C) (σ i) i).coeff
      (Finset.univ : Finset V).card = ∏ i : V, (-M (σ i) i) := by
    refine (coeff_prod_card_eq Finset.univ
        (fun i : V ↦ ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C) (σ i) i)
        fun i _ ↦ ?_).trans ?_
    · rw [one_sub_X_smul_map_C_entry M (σ i) i]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : σ i = i
      · simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, Polynomial.coeff_sub, Polynomial.coeff_one, one_ne_zero,
          zero_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      · simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, zero_sub, Polynomial.coeff_neg,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
  have hsign : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : V,
      ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C) (σ i) i).coeff
      (Fintype.card V) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : V, (-M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]
      simp only [Units.val_one, Int.cast_one, one_mul, ← Finset.card_univ, hprod]
    · rw [h]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Polynomial.coeff_neg, ← Finset.card_univ, hprod]
  rw [hsign]
  simp only [Finset.prod_neg, Finset.card_univ]
  ring

private lemma kemenyPoly_ne_zero [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    kemenyPoly M ≠ 0 := by
  intro h
  have h1 := one_sub_X_mul_kemenyPoly hM
  rw [h, mul_zero] at h1
  have hev := congrArg (Polynomial.eval 0) h1
  simp at hev

private lemma one_add_natDegree_kemenyPoly [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) :
    1 + (kemenyPoly M).natDegree = (detOneSubPoly M).natDegree := by
  have h1X : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := by
    intro h; have h0 := congrArg (Polynomial.eval 0) h; simp at h0
  have h1X_deg : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  rw [← h1X_deg, ← Polynomial.natDegree_mul h1X (kemenyPoly_ne_zero hM),
    one_sub_X_mul_kemenyPoly hM]

/-- The Kemeny polynomial `kemenyPoly M` has degree at most `Fintype.card V - 1`. -/
theorem natDegree_kemenyPoly_le [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (kemenyPoly M).natDegree ≤ Fintype.card V - 1 := by
  have hdeg : (detOneSubPoly M).natDegree ≤ Fintype.card V :=
    natDegree_det_one_sub_X_smul_le M
  have hadd := one_add_natDegree_kemenyPoly hM
  omega

/-- The Kemeny polynomial `kemenyPoly M` attains degree `Fintype.card V - 1` if and only if
`M.det ≠ 0`. -/
theorem natDegree_kemenyPoly_eq_iff [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (kemenyPoly M).natDegree = Fintype.card V - 1 ↔ M.det ≠ 0 := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hadd := one_add_natDegree_kemenyPoly hM
  have hdeg_le : (detOneSubPoly M).natDegree ≤ Fintype.card V :=
    natDegree_det_one_sub_X_smul_le M
  have hiff1 : (kemenyPoly M).natDegree = Fintype.card V - 1 ↔
      (detOneSubPoly M).natDegree = Fintype.card V := by omega
  have hiff2 : (detOneSubPoly M).natDegree = Fintype.card V ↔
      (detOneSubPoly M).coeff (Fintype.card V) ≠ 0 := by
    refine ⟨fun h h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hne : detOneSubPoly M ≠ 0 := fun hz ↦ by
        have hev := congrArg (Polynomial.eval 0) hz; simp at hev
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (by simpa [Polynomial.leadingCoeff, h] using h0)
    · exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero h0)
  rw [hiff1, hiff2, coeff_detOneSubPoly_card, mul_ne_zero_iff]
  simp

/-- For every complex `z ≠ 1`, `Polynomial.aeval z (kemenyPoly M)` equals
`(1 - z • M.map Complex.ofReal).det / (1 - z)`. -/
theorem kemenyPoly_aeval_eq_div [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {z : ℂ} (hz : z ≠ 1) :
    Polynomial.aeval z (kemenyPoly M) = (1 - z • M.map Complex.ofReal).det / (1 - z) := by
  have heq := congrArg (Polynomial.aeval z) (one_sub_X_mul_kemenyPoly hM)
  rw [map_mul, map_sub, map_one, Polynomial.aeval_X, detOneSubPoly_aeval] at heq
  exact (eq_div_iff (sub_ne_zero.mpr hz.symm)).mpr (by rw [mul_comm]; exact heq)

private lemma hasDerivAt_eval_polynomial (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun t : ℝ ↦ (p + q).eval t) = (fun t : ℝ ↦ p.eval t) + fun t : ℝ ↦ q.eval t :=
      funext fun t ↦ Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow n x).const_mul a

/-- Evaluating `kemenyPoly M` at `1` recovers the adjugate partition sum `detPartitionSum M`,
proved via Jacobi's formula `Matrix.fderiv_det_apply_adjugate` at `1 - M` in direction `-M`. -/
theorem kemenyPoly_eval_one [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    (kemenyPoly M).eval 1 = detPartitionSum M := by
  have hpoly : (detOneSubPoly M).derivative.eval 1 = -(kemenyPoly M).eval 1 := by
    have hder := congrArg Polynomial.derivative (one_sub_X_mul_kemenyPoly hM)
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub] at hder
    have hev := congrArg (Polynomial.eval 1) hder
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
    linarith
  have hhas1 : HasDerivAt (fun t : ℝ ↦ (1 - t • M).det)
      ((detOneSubPoly M).derivative.eval 1) 1 := by
    have heq : (fun t : ℝ ↦ (1 - t • M).det) = fun t ↦ (detOneSubPoly M).eval t := by
      ext t; exact (detOneSubPoly_eval M t).symm
    rw [heq]
    exact hasDerivAt_eval_polynomial (detOneSubPoly M) 1
  have hderiv_eq : (detOneSubPoly M).derivative.eval 1 = ((1 - M).adjugate * (-M)).trace := by
    let L : Matrix V V ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun H ↦ ((1 - M).adjugate * H).trace
        map_add' := fun H₁ H₂ ↦ by rw [mul_add, Matrix.trace_add]
        map_smul' := fun c H ↦ by simp [Matrix.trace_smul] }
    have hfd := (Matrix.differentiable_det (1 - M)).hasFDerivAt.congr_fderiv
      (g' := ⟨L, (continuous_const.matrix_mul continuous_id).matrix_trace⟩)
      (ContinuousLinearMap.ext fun H ↦ Matrix.fderiv_det_apply_adjugate (1 - M) H)
    have hhas2 := hfd.comp_hasDerivAt_of_eq (1 : ℝ)
      ((hasDerivAt_const (1 : ℝ) (1 : Matrix V V ℝ)).sub
        ((hasDerivAt_id (1 : ℝ)).smul_const M)) (by simp)
    have huniq := hhas1.unique hhas2
    simp only [zero_sub, one_smul] at huniq
    exact huniq.trans rfl
  have hadj_mul : (1 - M).adjugate * (-M) = -(1 - M).adjugate := by
    have h0 : (1 - M).adjugate * (1 - M) = 0 := by
      rw [Matrix.adjugate_mul, det_one_sub_eq_zero hM, zero_smul]
    calc (1 - M).adjugate * (-M)
        = (1 - M).adjugate * (1 - M) - (1 - M).adjugate := by
          rw [mul_sub, Matrix.mul_one, mul_neg]; abel
      _ = -(1 - M).adjugate := by rw [h0, zero_sub]
  rw [hadj_mul, Matrix.trace_neg] at hderiv_eq
  have htr : (1 - M).adjugate.trace = detPartitionSum M := by
    rw [Matrix.trace, detPartitionSum_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.diag_apply, stationaryDetMeasure_def, ← adjugate_one_sub_smul_diag M 1 v, one_smul]
  linarith [hpoly, hderiv_eq, htr]

end KemenyPolynomial

/-! ### 5. Hitting times, PGFs, mean hitting times, and Kemeny series -/

section HittingTimesAndSeries

/-- The first hitting time $\tau_v^{\ge t} = \inf\{k \ge t : \omega_k = v\}$ along a path
$\omega : \mathbb{N} \to V$, valued in `WithTop ℕ`. -/
noncomputable def hittingTimeGe {V : Type*} (t : ℕ) (v : V) (ω : ℕ → V) : WithTop ℕ :=
  hittingAfter (fun k ω ↦ ω k) {v} t ω

/-- Unfolding formula for `hittingTimeGe`. -/
theorem hittingTimeGe_def {V : Type*} (t : ℕ) (v : V) (ω : ℕ → V) :
    hittingTimeGe t v ω = hittingAfter (fun k ω ↦ ω k) {v} t ω := rfl

/-- The natural-number projection of `hittingTimeGe t v ω`, defaulting to `0` at `⊤`. -/
noncomputable def hittingTimeGeNat {V : Type*} (t : ℕ) (v : V) (ω : ℕ → V) : ℕ :=
  (hittingTimeGe t v ω).untopD 0

/-- Unfolding formula for `hittingTimeGeNat`. -/
theorem hittingTimeGeNat_def {V : Type*} (t : ℕ) (v : V) (ω : ℕ → V) :
    hittingTimeGeNat t v ω = (hittingTimeGe t v ω).untopD 0 := rfl

section HittingMeasurability

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]

/-- `hittingTimeGe t v` is measurable on path space `ℕ → V`. -/
@[fun_prop]
theorem measurable_hittingTimeGe (t : ℕ) (v : V) :
    Measurable (hittingTimeGe t v) :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := t)
    (measurableSet_singleton v)).measurable'

/-- `hittingTimeGeNat t v` is measurable on path space `ℕ → V`. -/
@[fun_prop]
theorem measurable_hittingTimeGeNat (t : ℕ) (v : V) :
    Measurable (hittingTimeGeNat t v) :=
  (measurable_of_countable (fun x : WithTop ℕ ↦ x.untopD 0)).comp (measurable_hittingTimeGe t v)

end HittingMeasurability

private lemma hittingAfter_eq_add_shift {V : Type*} (v : V) (t : ℕ) (ω : ℕ → V) :
    hittingAfter (fun k ω ↦ ω k) {v} t ω =
      (t : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) {v} 0 ((shift V)^[t] ω) := by
  induction t generalizing ω with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 = 1 + t by omega]
    have hstep : hittingAfter (fun k ω ↦ ω k) {v} (1 + t) ω =
        1 + hittingAfter (fun k ω ↦ ω k) {v} t (shift V ω) := by
      apply WithTop.eq_of_forall_le_coe_iff
      intro m
      cases m with
      | zero =>
        have hL : ¬ hittingAfter (fun k ω ↦ ω k) {v} (1 + t) ω ≤ WithTop.some 0 := by
          rw [hittingAfter_le_iff (i := 0)]
          rintro ⟨j, ⟨hj1, hj0⟩, -⟩
          omega
        have hR : ¬ ((1 : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) {v} t (shift V ω) ≤
            WithTop.some 0) := by
          induction hittingAfter (fun k ω ↦ ω k) {v} t (shift V ω) using WithTop.recTopCoe with
          | top => simp
          | coe k =>
            intro hk
            have hk' : 1 + k ≤ 0 := WithTop.coe_le_coe.mp hk
            omega
        exact iff_of_false hL hR
      | succ k =>
        have hR : ((1 : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) {v} t (shift V ω) ≤
            WithTop.some (k + 1)) ↔
            (hittingAfter (fun k ω ↦ ω k) {v} t (shift V ω) ≤ WithTop.some k) := by
          induction hittingAfter (fun k ω ↦ ω k) {v} t (shift V ω) using WithTop.recTopCoe with
          | top => simp
          | coe j =>
            exact WithTop.coe_le_coe.trans
              ((show 1 + j ≤ k + 1 ↔ j ≤ k by omega).trans WithTop.coe_le_coe.symm)
        refine Iff.trans ?_ hR.symm
        rw [hittingAfter_le_iff (i := k + 1), hittingAfter_le_iff (i := k)]
        refine ⟨fun ⟨j, ⟨hj1, hjk⟩, hjv⟩ ↦ ⟨j - 1, ⟨by omega, by omega⟩, ?_⟩,
          fun ⟨j, ⟨hj1, hjk⟩, hjv⟩ ↦ ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩⟩
        · simpa [shift_apply, Nat.sub_add_cancel (by omega : 1 ≤ j)] using hjv
        · simpa [shift_apply] using hjv
    rw [hstep, ih (shift V ω), show 1 + t = t + 1 by omega, Function.iterate_succ_apply,
      Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm]

section IrreducibleHitting

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- For an irreducible finite Markov chain, every hitting time `hittingTimeGe t v` is almost
surely finite from any starting state `u`. -/
theorem ae_hittingTimeGe_ne_top {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) (transitionKernel hM), hittingTimeGe t v ω ≠ ⊤ := by
  have hirrK : (transitionKernel hM).IsIrreducible Measure.count :=
    (isIrreducible_transitionKernel_iff hM).mpr hIrr
  have hrec : (transitionKernel hM).IsRecurrent v := Kernel.isRecurrent_of_finite v
  have hshift : ∀ᵐ w ∂(markovChainLaw (Measure.dirac u) (transitionKernel hM)).map (shift V)^[t],
      hittingAfter (fun k w ↦ w k) {v} 0 w ≠ ⊤ := by
    rw [Measure.markovChainLaw_map_shift_iterate]
    exact hrec.ae_hittingAfter_ne_top_of_isIrreducible _ v
  have hE : MeasurableSet {w : ℕ → V | hittingAfter (fun k w ↦ w k) {v} 0 w ≠ ⊤} :=
    TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton v) 0
  rw [ae_map_iff (measurable_shift_iterate t).aemeasurable hE] at hshift
  filter_upwards [hshift] with ω hω
  rw [hittingTimeGe_def, hittingAfter_eq_add_shift]
  simpa using hω

/-- The probability distribution on `ℕ` of the hitting time `hittingTimeGeNat t v` starting from
state `u`. -/
noncomputable def hittingLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) : Measure ℕ :=
  (markovChainLaw (Measure.dirac u) (transitionKernel hM)).map (hittingTimeGeNat t v)

/-- Unfolding formula for `hittingLaw`. -/
theorem hittingLaw_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (t : ℕ) (u v : V) :
    hittingLaw hM t u v =
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)).map (hittingTimeGeNat t v) := rfl

/-- `hittingLaw hM t u v` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_hittingLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) : IsProbabilityMeasure (hittingLaw hM t u v) := by
  rw [hittingLaw_def]
  infer_instance

/-- Under irreducibility, the singleton mass `hittingLaw hM t u v {k}` equals the path-law
probability that `hittingTimeGe t v ω = k`. -/
theorem hittingLaw_apply_singleton {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) (k : ℕ) :
    hittingLaw hM t u v {k} =
      markovChainLaw (Measure.dirac u) (transitionKernel hM)
        {ω | hittingTimeGe t v ω = (k : WithTop ℕ)} := by
  rw [hittingLaw_def, Measure.map_apply (measurable_hittingTimeGeNat t v)
    (measurableSet_singleton k)]
  refine measure_congr (Filter.Eventually.set_eq ?_)
  filter_upwards [ae_hittingTimeGe_ne_top hM hIrr t u v] with ω hω
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
  have huntop : hittingTimeGeNat t v ω = n := by rw [hittingTimeGeNat_def, ← hn]; rfl
  change hittingTimeGeNat t v ω = k ↔ hittingTimeGe t v ω = (k : WithTop ℕ)
  rw [huntop, ← hn]
  exact WithTop.coe_eq_coe.symm

/-- Real-valued singleton probability `(hittingLaw hM t u v).real {k}`. -/
theorem hittingLaw_real_singleton {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) (k : ℕ) :
    (hittingLaw hM t u v).real {k} =
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)).real
        {ω | hittingTimeGe t v ω = (k : WithTop ℕ)} := by
  simp only [measureReal_def, hittingLaw_apply_singleton hM hIrr t u v k]

/-- For an irreducible chain, `hittingLaw hM t u v {k} = 0` whenever `k < t`. -/
theorem hittingLaw_apply_eq_zero_of_lt {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {t k : ℕ} (hk : k < t) (u v : V) :
    hittingLaw hM t u v {k} = 0 := by
  rw [hittingLaw_apply_singleton hM hIrr t u v k]
  have hempty : {ω : ℕ → V | hittingTimeGe t v ω = (k : WithTop ℕ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq
    have hle := le_hittingAfter (u := fun k (ω : ℕ → V) ↦ ω k) (s := {v}) (n := t) ω
    rw [← hittingTimeGe_def, heq] at hle
    have hle' : t ≤ k := WithTop.coe_le_coe.mp hle
    omega
  rw [hempty, measure_empty]

/-- Starting at `u` with `t = 0`, the hitting time of `u` is almost surely `0`, so
`hittingLaw hM 0 u u = Measure.dirac 0`. -/
theorem hittingLaw_zero_self {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (u : V) :
    hittingLaw hM 0 u u = Measure.dirac 0 := by
  have hae : (fun ω : ℕ → V ↦ hittingTimeGeNat 0 u ω) =ᵐ[
      markovChainLaw (Measure.dirac u) (transitionKernel hM)] fun _ ↦ 0 := by
    filter_upwards [(transitionKernel hM).ae_eval_zero_eq_self u] with ω hω0
    have hhit : hittingTimeGe 0 u ω = 0 :=
      le_antisymm (hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω0))
        (le_hittingAfter ω)
    simp [hittingTimeGeNat_def, hhit]
  rw [hittingLaw_def, Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- The complex probability generating function $\mathsf{G}_{u,v}^{\ge t}(x) =
\mathbb{E}_u[x^{\tau_v^{\ge t}}]$ of the hitting time `hittingLaw hM t u v`. -/
noncomputable def hittingPgf {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) (x : ℂ) : ℂ :=
  Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) x

/-- Unfolding formula for `hittingPgf`. -/
theorem hittingPgf_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) (x : ℂ) :
    hittingPgf hM t u v x = Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) x := rfl

/-- Evaluating `hittingPgf` at `1` gives `1`. -/
@[simp]
theorem hittingPgf_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (t : ℕ) (u v : V) :
    hittingPgf hM t u v 1 = 1 :=
  Combinatorics.Analytic.complexPgf_one (hittingLaw hM t u v)

/-- Evaluating `hittingPgf` at `t = 0` and `u = v` gives `1`. -/
@[simp]
theorem hittingPgf_zero_self {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (u : V) (x : ℂ) :
    hittingPgf hM 0 u u x = 1 := by
  rw [hittingPgf_def, Combinatorics.Analytic.complexPgf_def, hittingLaw_zero_self]
  rw [tsum_eq_single 0]
  · simp [measureReal_def]
  · intro k hk
    simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton k), hk]

/-- The real-valued mean hitting time $\mathbb{E}_u[\tau_v^{\ge t}]$ defined as the Bochner
integral of `(k : ℝ)` under `hittingLaw hM t u v`. -/
noncomputable def meanHittingTimeReal {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂(hittingLaw hM t u v)

/-- Unfolding formula for `meanHittingTimeReal`. -/
theorem meanHittingTimeReal_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) :
    meanHittingTimeReal hM t u v = ∫ k : ℕ, (k : ℝ) ∂(hittingLaw hM t u v) := rfl

private lemma meanHittingTimeReal_eq_toReal_lintegral {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    meanHittingTimeReal hM t u v =
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) {v} t ω)
        ∂markovChainLaw (Measure.dirac u) (transitionKernel hM)).toReal := by
  rw [meanHittingTimeReal_def,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k) (Measurable.of_discrete.aestronglyMeasurable)]
  congr 1
  simp_rw [ENNReal.ofReal_natCast]
  rw [hittingLaw_def, MeasureTheory.lintegral_map (measurable_of_countable _)
    (measurable_hittingTimeGeNat t v)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_hittingTimeGe_ne_top hM hIrr t u v] with ω hω
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
  have huntop : hittingTimeGeNat t v ω = n := by rw [hittingTimeGeNat_def, ← hn]; rfl
  have hto : ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) {v} t ω) = (n : ℝ≥0∞) := by
    rw [← hittingTimeGe_def, ← hn]
    exact ENat.toENNReal_coe n
  rw [huntop, hto]

/-- At `t = 0`, `meanHittingTimeReal hM 0 u v` equals
`((transitionKernel hM).meanHittingTime u v).toReal`. -/
theorem meanHittingTimeReal_zero_eq_toReal_meanHittingTime {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u v : V) :
    meanHittingTimeReal hM 0 u v = ((transitionKernel hM).meanHittingTime u v).toReal := by
  rw [meanHittingTimeReal_eq_toReal_lintegral hM hIrr 0 u v, Kernel.meanHittingTime_def,
    Kernel.meanSetHittingTime_def]

/-- At `t = 1` and `v = u`, `meanHittingTimeReal hM 1 u u` equals
`((transitionKernel hM).meanReturnTime u).toReal`. -/
theorem meanHittingTimeReal_one_self_eq_toReal_meanReturnTime {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) :
    meanHittingTimeReal hM 1 u u = ((transitionKernel hM).meanReturnTime u).toReal := by
  rw [meanHittingTimeReal_eq_toReal_lintegral hM hIrr 1 u u, Kernel.meanReturnTime_def]

/-- The unnormalized Kemeny weighted sum
$Q^{\ge t}(u) = \sum_{v \in V} \mathbb{E}_u[\tau_v^{\ge t}] \pi_v$. -/
noncomputable def kemenyWeightedSum {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u : V) : ℝ :=
  ∑ v : V, meanHittingTimeReal hM t u v * stationaryDetMeasure M v

/-- Unfolding formula for `kemenyWeightedSum`. -/
theorem kemenyWeightedSum_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (t : ℕ) (u : V) :
    kemenyWeightedSum hM t u = ∑ v : V, meanHittingTimeReal hM t u v * stationaryDetMeasure M v :=
  rfl

/-- The stationary-weighted mean hitting time
$\mathbb{E}_u[\tau_X^{\ge t}] = \sum_{v \in V} \mathbb{E}_u[\tau_v^{\ge t}] \rho_v$. -/
noncomputable def stationaryHittingMean {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u : V) : ℝ :=
  ∑ v : V, meanHittingTimeReal hM t u v * stationaryDetProb M v

/-- Unfolding formula for `stationaryHittingMean`. -/
theorem stationaryHittingMean_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u : V) :
    stationaryHittingMean hM t u = ∑ v : V, meanHittingTimeReal hM t u v * stationaryDetProb M v :=
  rfl

/-- Scaling relation $Q^{\ge t}(u) = \mathbf{Z} \cdot \mathbb{E}_u[\tau_X^{\ge t}]$ for
irreducible row-stochastic matrices. -/
theorem kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (t : ℕ) (u : V) :
    kemenyWeightedSum hM t u = detPartitionSum M * stationaryHittingMean hM t u := by
  have : Nonempty V := ⟨u⟩
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  rw [kemenyWeightedSum_def, stationaryHittingMean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [stationaryDetProb_def]
  field_simp [hZ]

/-- The complex Kemeny generating series
$\mathbf{K}_u^{\ge t}(x) = \sum_{v \in V} \mathsf{G}_{u,v}^{\ge t}(x) \pi_v(x)$. -/
noncomputable def kemenySeries {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u : V) (x : ℂ) : ℂ :=
  ∑ v : V, hittingPgf hM t u v x * minorDetC M v x

/-- Unfolding formula for `kemenySeries`. -/
theorem kemenySeries_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u : V) (x : ℂ) :
    kemenySeries hM t u x = ∑ v : V, hittingPgf hM t u v x * minorDetC M v x := rfl

end IrreducibleHitting

end HittingTimesAndSeries

end Papers.arxiv_2510_26207
