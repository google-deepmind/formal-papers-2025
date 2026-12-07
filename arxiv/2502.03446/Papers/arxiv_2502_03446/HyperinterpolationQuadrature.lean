module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "Cheap
   and stable quadrature on polyhedral elements", arXiv:2502.03446 (v1),
   https://arxiv.org/abs/2502.03446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Hyperinterpolation-Based Product-Like Quadrature and Stability

Formalization of Section 2 (first part) of Sommariva and Vianello, *"Cheap and stable
quadrature on polyhedral elements"* (`arXiv:2502.03446v1`). All results are proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2502_03446.IsOrthonormalMvPolyBasis`,
  `Papers.arxiv_2502_03446.basisOfIsOrthonormalMvPolyBasis`,
  `Papers.arxiv_2502_03446.card_eq_choose_of_isOrthonormalMvPolyBasis`,
  `Papers.arxiv_2502_03446.card_eq_choose_n_of_isOrthonormalMvPolyBasis`:
  $L^2(\mu)$-orthonormal polynomial bases of $\mathbb{P}_n^d$ and their cardinality
  $N = \binom{n+d}{d} = \binom{n+d}{n}$.
* `Papers.arxiv_2502_03446.IsPosMvPolyQuadRule`,
  `Papers.arxiv_2502_03446.IsMinimalMvPolyQuadRule`,
  `Papers.arxiv_2502_03446.isFiniteMeasure_of_isPosMvPolyQuadRule`:
  positive quadrature rules exact on $\mathbb{P}_m^d$ (and minimal rules with $\nu = N$).
* `Papers.arxiv_2502_03446.hyperinterpMoment`,
  `Papers.arxiv_2502_03446.hyperinterpProjPoly`,
  `Papers.arxiv_2502_03446.hyperinterpWeight`:
  product-like moments $m_j$, $L^2(\mu)$-orthogonal projection polynomial, and quadrature
  weights $w_i$.
* `Papers.arxiv_2502_03446.integral_mul_eval_eq_sum_hyperinterpWeight`:
  product-like exactness on $\mathbb{P}_n^d$.
* `Papers.arxiv_2502_03446.choose_le_card_of_isPosMvPolyQuadRule`:
  Möller's lower bound $\nu \ge N$ for positive quadrature rules exact on $\mathbb{P}_{2n}^d$.
* `Papers.arxiv_2502_03446.tendsto_sum_abs_hyperinterpWeight`:
  asymptotic stability $\lim_{n \to \infty} \sum_i |w_i| = \int_K |h| \, d\mu$.
* `Papers.arxiv_2502_03446.exists_bound_sum_abs_hyperinterpWeight`,
  `Papers.arxiv_2502_03446.tendsto_stabilityRatio_of_ae_nonneg`:
  uniform boundedness of $\sum_i |w_i|$ and unit limit of the stability ratio when
  $h \ge 0$ almost everywhere.
* Non-degenerate 1D Gauss–Legendre witness (`isOrthonormalMvPolyBasis_unitInterval_degOne`,
  `isMinimalMvPolyQuadRule_unitInterval_gaussTwo`).

## Source correspondence

`main.tex`, Section 2 (lines 98–121):
* Orthonormal basis & dimension formula (line 101): `IsOrthonormalMvPolyBasis`,
  `card_eq_choose_of_isOrthonormalMvPolyBasis`, `card_eq_choose_n_of_isOrthonormalMvPolyBasis`.
* Theorem 2.1 (lines 103–118):
  - Eqs. (1)–(2): `hyperinterpMoment`, `hyperinterpProjPoly`, `hyperinterpWeight`,
    `integral_mul_eval_eq_sum_hyperinterpWeight`.
  - Eq. (3): `tendsto_sum_abs_hyperinterpWeight`.
* Post-Theorem 2.1 remarks (line 120):
  - Möller's bound $\nu \ge N$ and minimal rule: `choose_le_card_of_isPosMvPolyQuadRule`,
    `IsMinimalMvPolyQuadRule`.
  - Uniform bound & stability ratio $\to 1$: `exists_bound_sum_abs_hyperinterpWeight`,
    `sum_hyperinterpWeight_eq_integral`, `tendsto_stabilityRatio_of_ae_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_03446

/-! ### Orthonormal polynomial bases of $\mathbb{P}_n^d$ -/

section OrthonormalBasis

/-- An $L^2(\mu)$-orthonormal polynomial basis `φ : ι → MvPolynomial (Fin d) ℝ` of the space
$\mathbb{P}_n^d$ of $d$-variate polynomials of total degree at most `n`. -/
def IsOrthonormalMvPolyBasis (d n : ℕ) {ι : Type*} (μ : Measure (Fin d → ℝ))
    (φ : ι → MvPolynomial (Fin d) ℝ) : Prop :=
  let _ := Classical.decEq ι
  (∀ j : ι, φ j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) ∧
  MvPolynomial.restrictTotalDegree (Fin d) ℝ n ≤ Submodule.span ℝ (Set.range φ) ∧
  (∀ j k : ι,
    Integrable (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) μ) ∧
  (∀ j k : ι,
    ∫ x, MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k) ∂μ = if j = k then 1 else 0)

theorem isOrthonormalMvPolyBasis_def (d n : ℕ) {ι : Type*}
    (μ : Measure (Fin d → ℝ)) (φ : ι → MvPolynomial (Fin d) ℝ) :
    IsOrthonormalMvPolyBasis d n μ φ ↔
      let _ := Classical.decEq ι
      (∀ j : ι, φ j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) ∧
      MvPolynomial.restrictTotalDegree (Fin d) ℝ n ≤ Submodule.span ℝ (Set.range φ) ∧
      (∀ j k : ι,
        Integrable (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) μ) ∧
      (∀ j k : ι,
        ∫ x, MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k) ∂μ =
          if j = k then 1 else 0) :=
  Iff.rfl

@[grind =]
theorem isOrthonormalMvPolyBasis_iff (d n : ℕ) {ι : Type*} [DecidableEq ι]
    (μ : Measure (Fin d → ℝ)) (φ : ι → MvPolynomial (Fin d) ℝ) :
    IsOrthonormalMvPolyBasis d n μ φ ↔
      (∀ j : ι, φ j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) ∧
      MvPolynomial.restrictTotalDegree (Fin d) ℝ n ≤ Submodule.span ℝ (Set.range φ) ∧
      (∀ j k : ι,
        Integrable (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) μ) ∧
      (∀ j k : ι,
        ∫ x, MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k) ∂μ =
          if j = k then 1 else 0) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun j k ↦ ?_⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun j k ↦ ?_⟩⟩
  · have hjk := h.2.2.2 j k
    by_cases h_eq : j = k <;> simpa [h_eq] using hjk
  · have hjk := h.2.2.2 j k
    by_cases h_eq : j = k <;> simpa [h_eq] using hjk

section OrthonormalProps

variable {d n : ℕ} {ι : Type*} {μ : Measure (Fin d → ℝ)}
  {φ : ι → MvPolynomial (Fin d) ℝ}

theorem IsOrthonormalMvPolyBasis.mem_restrictTotalDegree
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) (j : ι) :
    φ j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n :=
  hφ.1 j

theorem IsOrthonormalMvPolyBasis.le_span (hφ : IsOrthonormalMvPolyBasis d n μ φ) :
    MvPolynomial.restrictTotalDegree (Fin d) ℝ n ≤ Submodule.span ℝ (Set.range φ) :=
  hφ.2.1

theorem IsOrthonormalMvPolyBasis.integrable_mul (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (j k : ι) :
    Integrable (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) μ :=
  hφ.2.2.1 j k

theorem IsOrthonormalMvPolyBasis.integral_mul_eq_ite [DecidableEq ι]
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) (j k : ι) :
    ∫ x, MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k) ∂μ = if j = k then 1 else 0 := by
  rw [isOrthonormalMvPolyBasis_iff] at hφ
  exact hφ.2.2.2 j k

theorem IsOrthonormalMvPolyBasis.integral_mul_self (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (j : ι) :
    ∫ x, MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ j) ∂μ = 1 := by
  classical
  simpa using hφ.integral_mul_eq_ite j j

theorem IsOrthonormalMvPolyBasis.integral_mul_ne (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    {j k : ι} (hjk : j ≠ k) :
    ∫ x, MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k) ∂μ = 0 := by
  classical
  simpa [hjk] using hφ.integral_mul_eq_ite j k

/-- Elements of an orthonormal polynomial basis of $\mathbb{P}_n^d$ are linearly independent
in `MvPolynomial.restrictTotalDegree (Fin d) ℝ n`. -/
theorem linearIndependent_of_isOrthonormalMvPolyBasis
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) :
    LinearIndependent ℝ
      (fun j : ι ↦ (⟨φ j, hφ.mem_restrictTotalDegree j⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) ℝ n)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc k hk
  have hsum : (∑ j ∈ s, c j • φ j) = 0 := by
    have hc' := congrArg Subtype.val hc
    simpa [Submodule.coe_sum] using hc'
  have heval : ∀ x : Fin d → ℝ,
      (∑ j ∈ s, c j * (MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k))) = 0 := by
    intro x
    have hx := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦
      MvPolynomial.eval x p * MvPolynomial.eval x (φ k)) hsum
    simp only [MvPolynomial.eval_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, Finset.sum_mul, map_zero, zero_mul] at hx
    simpa [mul_assoc] using hx
  have hint := congrArg (fun f : (Fin d → ℝ) → ℝ ↦ ∫ x, f x ∂μ) (funext heval)
  rw [integral_finsetSum _ fun j _ ↦ (hφ.integrable_mul j k).const_mul (c j)] at hint
  simp only [integral_const_mul, hφ.integral_mul_eq_ite, integral_zero] at hint
  simpa [hk] using hint

/-- An orthonormal polynomial basis of $\mathbb{P}_n^d$ is a `Module.Basis` of
`MvPolynomial.restrictTotalDegree (Fin d) ℝ n`. -/
def basisOfIsOrthonormalMvPolyBasis (hφ : IsOrthonormalMvPolyBasis d n μ φ) :
    Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :=
  Module.Basis.mk (linearIndependent_of_isOrthonormalMvPolyBasis hφ) <| by
    intro p _
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hφ.le_span p.2)
    have hp : p = c.sum fun j a ↦ a • ⟨φ j, hφ.mem_restrictTotalDegree j⟩ := by
      apply Subtype.ext
      simpa [Finsupp.sum, Submodule.coe_sum] using hc.symm
    rw [hp]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp, grind =]
theorem basisOfIsOrthonormalMvPolyBasis_apply (hφ : IsOrthonormalMvPolyBasis d n μ φ) (j : ι) :
    (basisOfIsOrthonormalMvPolyBasis hφ j : MvPolynomial (Fin d) ℝ) = φ j := by
  simp [basisOfIsOrthonormalMvPolyBasis]

/-- Any orthonormal polynomial basis of $\mathbb{P}_n^d$ has cardinality $\binom{n + d}{d}$. -/
theorem card_eq_choose_of_isOrthonormalMvPolyBasis [Fintype ι]
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) :
    Fintype.card ι = (n + d).choose d := by
  rw [← Module.finrank_eq_card_basis (basisOfIsOrthonormalMvPolyBasis hφ),
    TauCeti.finrank_restrictTotalDegree (Fin d) ℝ n, Fintype.card_fin]

/-- Any orthonormal polynomial basis of $\mathbb{P}_n^d$ has cardinality $\binom{n + d}{n}$. -/
theorem card_eq_choose_n_of_isOrthonormalMvPolyBasis [Fintype ι]
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) :
    Fintype.card ι = (n + d).choose n := by
  rw [card_eq_choose_of_isOrthonormalMvPolyBasis hφ, Nat.choose_symm_add]

/-- Every $p \in \mathbb{P}_n^d$ lies in $L^2(\mu)$ when $\mu$ admits an orthonormal polynomial
basis of $\mathbb{P}_n^d$. -/
theorem memLp_eval_of_isOrthonormalMvPolyBasis (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    MemLp (fun x ↦ MvPolynomial.eval x p) 2 μ := by
  have hbasis : ∀ j : ι, MemLp (fun x ↦ MvPolynomial.eval x (φ j)) 2 μ := fun j ↦ by
    rw [memLp_two_iff_integrable_sq (MvPolynomial.continuous_eval (φ j)).aestronglyMeasurable]
    simpa only [sq] using hφ.integrable_mul j j
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hφ.le_span hp)
  have hfun : (fun x ↦ MvPolynomial.eval x p) =
      ∑ j ∈ c.support, c j • (fun x ↦ MvPolynomial.eval x (φ j)) := by
    ext x
    rw [← hc]
    simp [Finsupp.sum, Finset.sum_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
  rw [hfun]
  exact memLp_finsetSum' _ fun j _ ↦ (hbasis j).const_smul (c j)

/-- A measure admitting an orthonormal polynomial basis of $\mathbb{P}_n^d$ is finite. -/
theorem isFiniteMeasure_of_isOrthonormalMvPolyBasis
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) : IsFiniteMeasure μ := by
  have hone : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
    exact Nat.zero_le n
  have hsq : Integrable (fun _ : Fin d → ℝ ↦ (1 : ℝ)) μ := by
    simpa [one_pow] using (memLp_eval_of_isOrthonormalMvPolyBasis hφ hone).integrable_sq
  exact (integrable_const_iff.mp hsq).resolve_left one_ne_zero

end OrthonormalProps

end OrthonormalBasis

/-! ### Positive and minimal multivariate polynomial quadrature rules -/

section QuadRule

/-- A positive quadrature rule `(P, u)` on `K ⊆ Fin d → ℝ` for `μ` that is exact on
$\mathbb{P}_m^d$. -/
def IsPosMvPolyQuadRule (d m : ℕ) {κ : Type*} [Fintype κ] (K : Set (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (P : κ → Fin d → ℝ) (u : κ → ℝ) : Prop :=
  (∀ i : κ, P i ∈ K) ∧
  (∀ i : κ, 0 < u i) ∧
  ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
    Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
    ∑ i : κ, u i * MvPolynomial.eval (P i) p = ∫ x, MvPolynomial.eval x p ∂μ

theorem isPosMvPolyQuadRule_def (d m : ℕ) {κ : Type*} [Fintype κ] (K : Set (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (P : κ → Fin d → ℝ) (u : κ → ℝ) :
    IsPosMvPolyQuadRule d m K μ P u ↔
      (∀ i : κ, P i ∈ K) ∧
      (∀ i : κ, 0 < u i) ∧
      ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
        Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
        ∑ i : κ, u i * MvPolynomial.eval (P i) p = ∫ x, MvPolynomial.eval x p ∂μ :=
  Iff.rfl

@[grind =]
theorem isPosMvPolyQuadRule_iff (d m : ℕ) {κ : Type*} [Fintype κ] (K : Set (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (P : κ → Fin d → ℝ) (u : κ → ℝ) :
    IsPosMvPolyQuadRule d m K μ P u ↔
      (∀ i : κ, P i ∈ K) ∧
      (∀ i : κ, 0 < u i) ∧
      ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
        Integrable (fun x ↦ MvPolynomial.eval x p) μ ∧
        ∑ i : κ, u i * MvPolynomial.eval (P i) p = ∫ x, MvPolynomial.eval x p ∂μ :=
  Iff.rfl

/-- A positive quadrature rule exact on $\mathbb{P}_{2n}^d$ is *minimal* if its number of nodes
equals $\binom{n + d}{n}$. -/
def IsMinimalMvPolyQuadRule (d n : ℕ) {κ : Type*} [Fintype κ] (K : Set (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (P : κ → Fin d → ℝ) (u : κ → ℝ) : Prop :=
  IsPosMvPolyQuadRule d (2 * n) K μ P u ∧ Fintype.card κ = (n + d).choose n

theorem isMinimalMvPolyQuadRule_def (d n : ℕ) {κ : Type*} [Fintype κ] (K : Set (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (P : κ → Fin d → ℝ) (u : κ → ℝ) :
    IsMinimalMvPolyQuadRule d n K μ P u ↔
      IsPosMvPolyQuadRule d (2 * n) K μ P u ∧ Fintype.card κ = (n + d).choose n :=
  Iff.rfl

@[grind =]
theorem isMinimalMvPolyQuadRule_iff (d n : ℕ) {κ : Type*} [Fintype κ] (K : Set (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (P : κ → Fin d → ℝ) (u : κ → ℝ) :
    IsMinimalMvPolyQuadRule d n K μ P u ↔
      IsPosMvPolyQuadRule d (2 * n) K μ P u ∧ Fintype.card κ = (n + d).choose n :=
  Iff.rfl

section QuadRuleProps

variable {d m : ℕ} {κ : Type*} [Fintype κ] {K : Set (Fin d → ℝ)}
  {μ : Measure (Fin d → ℝ)} {P : κ → Fin d → ℝ} {u : κ → ℝ}

theorem IsPosMvPolyQuadRule.mem_set (hQ : IsPosMvPolyQuadRule d m K μ P u) (i : κ) :
    P i ∈ K :=
  hQ.1 i

theorem IsPosMvPolyQuadRule.weight_pos (hQ : IsPosMvPolyQuadRule d m K μ P u) (i : κ) :
    0 < u i :=
  hQ.2.1 i

theorem IsPosMvPolyQuadRule.integrable_eval (hQ : IsPosMvPolyQuadRule d m K μ P u)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    Integrable (fun x ↦ MvPolynomial.eval x p) μ :=
  (hQ.2.2 p hp).1

theorem IsPosMvPolyQuadRule.sum_eq_integral (hQ : IsPosMvPolyQuadRule d m K μ P u)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    ∑ i : κ, u i * MvPolynomial.eval (P i) p = ∫ x, MvPolynomial.eval x p ∂μ :=
  (hQ.2.2 p hp).2

/-- A measure admitting a positive polynomial quadrature rule exact on $\mathbb{P}_m^d$ is
finite. -/
theorem isFiniteMeasure_of_isPosMvPolyQuadRule (hQ : IsPosMvPolyQuadRule d m K μ P u) :
    IsFiniteMeasure μ := by
  have hone : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
    exact Nat.zero_le m
  have hint : Integrable (fun _ : Fin d → ℝ ↦ (1 : ℝ)) μ := by
    simpa using hQ.integrable_eval hone
  exact (integrable_const_iff.mp hint).resolve_left one_ne_zero

/-- The sum of weights of a positive quadrature rule exact on $\mathbb{P}_m^d$ equals
$\mu(\mathrm{univ})$. -/
theorem sum_weights_eq_measureReal_of_isPosMvPolyQuadRule
    (hQ : IsPosMvPolyQuadRule d m K μ P u) :
    ∑ i : κ, u i = μ.real Set.univ := by
  have hone : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
    exact Nat.zero_le m
  simpa using hQ.sum_eq_integral hone

end QuadRuleProps

end QuadRule

/-! ### Moments, orthogonal projection polynomial, and product-like weights -/

section HyperinterpDefs

variable {d : ℕ} {ι κ : Type*} (μ : Measure (Fin d → ℝ)) (φ : ι → MvPolynomial (Fin d) ℝ)
  (P : κ → Fin d → ℝ) (u : κ → ℝ) (h : (Fin d → ℝ) → ℝ)

/-- The $\mu$-moment $m_j = \int \phi_j(x)\, h(x)\, d\mu(x)$ of `h` against the basis polynomial
`φ j`. -/
def hyperinterpMoment (j : ι) : ℝ :=
  ∫ x, MvPolynomial.eval x (φ j) * h x ∂μ

theorem hyperinterpMoment_def (j : ι) :
    hyperinterpMoment μ φ h j = ∫ x, MvPolynomial.eval x (φ j) * h x ∂μ := by rfl

@[simp, grind =]
theorem hyperinterpMoment_apply (j : ι) :
    hyperinterpMoment μ φ h j = ∫ x, MvPolynomial.eval x (φ j) * h x ∂μ := by rfl

/-- The $L^2(\mu)$-orthogonal projection polynomial $\sum_j m_j \phi_j$ of `h` onto the span
of `φ`. -/
def hyperinterpProjPoly [Fintype ι] : MvPolynomial (Fin d) ℝ :=
  ∑ j : ι, MvPolynomial.C (hyperinterpMoment μ φ h j) * φ j

theorem hyperinterpProjPoly_def [Fintype ι] :
    hyperinterpProjPoly μ φ h = ∑ j : ι, MvPolynomial.C (hyperinterpMoment μ φ h j) * φ j := by
  rfl

@[simp, grind =]
theorem hyperinterpProjPoly_apply [Fintype ι] :
    hyperinterpProjPoly μ φ h = ∑ j : ι, MvPolynomial.C (hyperinterpMoment μ φ h j) * φ j := by
  rfl

/-- The product-like hyperinterpolation quadrature weight
$w_i = u_i \sum_j \phi_j(P_i)\, m_j$. -/
def hyperinterpWeight [Fintype ι] (i : κ) : ℝ :=
  u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * hyperinterpMoment μ φ h j

theorem hyperinterpWeight_def [Fintype ι] (i : κ) :
    hyperinterpWeight μ φ P u h i =
      u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * hyperinterpMoment μ φ h j := by rfl

@[simp, grind =]
theorem hyperinterpWeight_apply [Fintype ι] (i : κ) :
    hyperinterpWeight μ φ P u h i =
      u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * hyperinterpMoment μ φ h j := by rfl

/-- Product-like weights evaluate the orthogonal projection polynomial at the quadrature nodes:
$w_i = u_i\, (\mathcal{L}_n h)(P_i)$. -/
theorem hyperinterpWeight_eq_mul_eval_hyperinterpProjPoly [Fintype ι] (i : κ) :
    hyperinterpWeight μ φ P u h i = u i * MvPolynomial.eval (P i) (hyperinterpProjPoly μ φ h) := by
  simp [hyperinterpWeight_apply, hyperinterpProjPoly_apply, mul_comm]

theorem hyperinterpProjPoly_mem_restrictTotalDegree {n : ℕ} [Fintype ι]
    (hφ : ∀ j : ι, φ j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    hyperinterpProjPoly μ φ h ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
  rw [hyperinterpProjPoly_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using
    (MvPolynomial.restrictTotalDegree (Fin d) ℝ n).smul_mem (hyperinterpMoment μ φ h j) (hφ j)

end HyperinterpDefs

/-! ### Product-like exactness and Möller's lower bound -/

section ExactnessAndMoller

private lemma integrable_eval_mul_of_mem_restrictTotalDegree {d n : ℕ} {ι : Type*}
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) {h : (Fin d → ℝ) → ℝ} (hh : MemLp h 2 μ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    Integrable (fun x ↦ MvPolynomial.eval x p * h x) μ :=
  (memLp_eval_of_isOrthonormalMvPolyBasis hφ hp).integrable_mul hh

private lemma poly_eq_sum_repr {d n : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    p = ∑ j : ι, MvPolynomial.C ((basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨p, hp⟩ j) * φ j := by
  have hb : (⟨p, hp⟩ : MvPolynomial.restrictTotalDegree (Fin d) ℝ n) =
      ∑ j : ι, (basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨p, hp⟩ j •
        basisOfIsOrthonormalMvPolyBasis hφ j :=
    ((basisOfIsOrthonormalMvPolyBasis hφ).sum_repr ⟨p, hp⟩).symm
  have hb' := congrArg Subtype.val hb
  simpa only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    basisOfIsOrthonormalMvPolyBasis_apply] using hb'

private lemma hyperinterpProjPoly_eq_self {d n : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    hyperinterpProjPoly μ φ (fun x ↦ MvPolynomial.eval x p) = p := by
  classical
  let c : ι → ℝ := fun k ↦ (basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨p, hp⟩ k
  have hp_eq : p = ∑ k : ι, MvPolynomial.C (c k) * φ k := poly_eq_sum_repr hφ hp
  have hm : ∀ j : ι, hyperinterpMoment μ φ (fun x ↦ MvPolynomial.eval x p) j = c j := by
    intro j
    rw [hyperinterpMoment_apply]
    have hfun : (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x p) =
        fun x ↦ ∑ k : ι, c k * (MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) := by
      ext x
      conv_lhs => rw [hp_eq]
      simp [Finset.mul_sum, mul_left_comm]
    rw [hfun, integral_finsetSum _ fun k _ ↦ (hφ.integrable_mul j k).const_mul (c k)]
    simp [integral_const_mul, hφ.integral_mul_eq_ite]
  rw [hyperinterpProjPoly_apply]
  calc
    ∑ j : ι, MvPolynomial.C (hyperinterpMoment μ φ (fun x ↦ MvPolynomial.eval x p) j) * φ j
      = ∑ j : ι, MvPolynomial.C (c j) * φ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hm j]
    _ = p := hp_eq.symm

private lemma repr_hyperinterpProjPoly_eq_moment {d n : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) (f : (Fin d → ℝ) → ℝ) (j : ι) :
    (basisOfIsOrthonormalMvPolyBasis hφ).repr
        ⟨hyperinterpProjPoly μ φ f,
          hyperinterpProjPoly_mem_restrictTotalDegree μ φ f
            (fun k ↦ hφ.mem_restrictTotalDegree k)⟩ j =
      hyperinterpMoment μ φ f j := by
  classical
  have hrep : (⟨hyperinterpProjPoly μ φ f,
      hyperinterpProjPoly_mem_restrictTotalDegree μ φ f
        (fun k ↦ hφ.mem_restrictTotalDegree k)⟩ :
      MvPolynomial.restrictTotalDegree (Fin d) ℝ n) =
      ∑ k : ι, hyperinterpMoment μ φ f k • basisOfIsOrthonormalMvPolyBasis hφ k := by
    apply Subtype.ext
    simp [hyperinterpProjPoly_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hrep, map_sum]
  simp only [map_smul, (basisOfIsOrthonormalMvPolyBasis hφ).repr_self]
  change (∑ k : ι, hyperinterpMoment μ φ f k • Finsupp.single k (1 : ℝ)) j = _
  rw [Finset.sum_apply']
  simp [Finsupp.single_apply]

private lemma basis_repr_support_eq {d n : ℕ} {ι : Type*}
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (p : MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    let b := basisOfIsOrthonormalMvPolyBasis hφ
    let r : ι →₀ ℝ := b.repr p
    p = ∑ k ∈ r.support, r k • b k ∧
      (p : MvPolynomial (Fin d) ℝ) = ∑ k ∈ r.support, MvPolynomial.C (r k) * φ k := by
  classical
  intro b r
  have hp_sum : p = ∑ k ∈ r.support, r k • b k := by
    have hrep := (b.linearCombination_repr p).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
  refine ⟨hp_sum, ?_⟩
  have hval := congrArg Subtype.val hp_sum
  simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def,
    MvPolynomial.algebraMap_eq] at hval
  simpa only [b, basisOfIsOrthonormalMvPolyBasis_apply] using hval

private lemma hyperinterpMoment_eval_eq_repr {d n : ℕ} {ι : Type*}
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) {g : MvPolynomial (Fin d) ℝ}
    (hg : g ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) (j : ι) :
    hyperinterpMoment μ φ (fun x ↦ MvPolynomial.eval x g) j =
      (basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨g, hg⟩ j := by
  classical
  let r : ι →₀ ℝ := (basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨g, hg⟩
  have hg_eq : g = ∑ k ∈ r.support, MvPolynomial.C (r k) * φ k :=
    (basis_repr_support_eq hφ ⟨g, hg⟩).2
  have hfun : (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x g) =
      fun x ↦ ∑ k ∈ r.support, r k * (MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) := by
    ext x; conv_lhs => rw [hg_eq]
    simp [Finset.mul_sum, mul_left_comm]
  rw [hyperinterpMoment_apply, hfun,
    integral_finsetSum _ fun k _ ↦ (hφ.integrable_mul j k).const_mul (r k)]
  simp only [integral_const_mul, hφ.integral_mul_eq_ite, mul_ite, mul_one, mul_zero]
  by_cases hj : j ∈ r.support
  · simp [hj, r]
  · simp [hj, Finsupp.notMem_support_iff.mp hj, r]

private lemma integral_mul_hyperinterpProjPoly {d n : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) (h : (Fin d → ℝ) → ℝ) :
    ∀ g ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n,
      Integrable (fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ h * g)) μ ∧
      ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ h * g) ∂μ =
        ∑ j : ι, hyperinterpMoment μ φ h j *
          hyperinterpMoment μ φ (fun x ↦ MvPolynomial.eval x g) j := by
  classical
  intro g hg
  let c : ι → ℝ := fun k ↦ (basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨g, hg⟩ k
  have hg_eq : g = ∑ k : ι, MvPolynomial.C (c k) * φ k := poly_eq_sum_repr hφ hg
  have hproj_mul :
      (fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ h * g)) =
        fun x ↦ ∑ j : ι, ∑ k : ι,
          (hyperinterpMoment μ φ h j * c k) *
            (MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) := by
    ext x
    conv_lhs => rw [MvPolynomial.eval_mul, hyperinterpProjPoly_apply, hg_eq]
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_jk : ∀ j k : ι,
      Integrable (fun x ↦ (hyperinterpMoment μ φ h j * c k) *
        (MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k))) μ :=
    fun j k ↦ (hφ.integrable_mul j k).const_mul _
  have hint : Integrable (fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ h * g)) μ := by
    rw [hproj_mul]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k
  refine ⟨hint, ?_⟩
  rw [hproj_mul, integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
  simp only [integral_const_mul, hφ.integral_mul_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hyperinterpMoment_eval_eq_repr hφ hg j]

/-- **Product-like exactness of hyperinterpolation quadrature**: if `φ` is an orthonormal
polynomial basis of $\mathbb{P}_n^d$ for `μ`, `(P, u)` is a positive quadrature rule exact on
$\mathbb{P}_{2n}^d$, and `h ∈ L²(μ)`, then `h * eval · f` is `μ`-integrable and
`∫ x, h x * eval x f ∂μ = ∑ i, hyperinterpWeight μ φ P u h i * eval (P i) f`
for every `f ∈ ℙ_n^d`. -/
theorem integral_mul_eval_eq_sum_hyperinterpWeight {d n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    {h : (Fin d → ℝ) → ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u)
    (hh : MemLp h 2 μ) {f : MvPolynomial (Fin d) ℝ}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    Integrable (fun x ↦ h x * MvPolynomial.eval x f) μ ∧
      ∫ x, h x * MvPolynomial.eval x f ∂μ =
        ∑ i : κ, hyperinterpWeight μ φ P u h i * MvPolynomial.eval (P i) f := by
  have hint : Integrable (fun x ↦ h x * MvPolynomial.eval x f) μ :=
    hh.integrable_mul (memLp_eval_of_isOrthonormalMvPolyBasis hφ hf)
  refine ⟨hint, ?_⟩
  let c : ι → ℝ := fun j ↦ (basisOfIsOrthonormalMvPolyBasis hφ).repr ⟨f, hf⟩ j
  have hf_eq : f = ∑ j : ι, MvPolynomial.C (c j) * φ j := poly_eq_sum_repr hφ hf
  have hlhs_fun : (fun x ↦ h x * MvPolynomial.eval x f) =
      fun x ↦ ∑ j : ι, c j * (MvPolynomial.eval x (φ j) * h x) := by
    ext x
    conv_lhs => rw [hf_eq]
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs : ∫ x, h x * MvPolynomial.eval x f ∂μ =
      ∑ j : ι, c j * hyperinterpMoment μ φ h j := by
    have hint_j : ∀ j ∈ Finset.univ,
        Integrable (fun x ↦ c j * (MvPolynomial.eval x (φ j) * h x)) μ :=
      fun j _ ↦ (integrable_eval_mul_of_mem_restrictTotalDegree hφ hh
        (hφ.mem_restrictTotalDegree j)).const_mul (c j)
    rw [hlhs_fun, integral_finsetSum _ hint_j]
    simp only [integral_const_mul, hyperinterpMoment_apply]
  have hprod_mem :
      hyperinterpProjPoly μ φ h * f ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n) := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hproj_deg : (hyperinterpProjPoly μ φ h).totalDegree ≤ n :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        (hyperinterpProjPoly_mem_restrictTotalDegree μ φ h (fun j ↦ hφ.mem_restrictTotalDegree j))
    have hf_deg : f.totalDegree ≤ n := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hf
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hrhs_quad :
      ∑ i : κ, hyperinterpWeight μ φ P u h i * MvPolynomial.eval (P i) f =
        ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ h * f) ∂μ := by
    calc
      ∑ i : κ, hyperinterpWeight μ φ P u h i * MvPolynomial.eval (P i) f
        = ∑ i : κ, u i * MvPolynomial.eval (P i) (hyperinterpProjPoly μ φ h * f) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hyperinterpWeight_eq_mul_eval_hyperinterpProjPoly, MvPolynomial.eval_mul, mul_assoc]
      _ = ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ h * f) ∂μ :=
            hQ.sum_eq_integral hprod_mem
  rw [hlhs, hrhs_quad, (integral_mul_hyperinterpProjPoly hφ h f hf).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hyperinterpMoment_eval_eq_repr hφ hf j, mul_comm]

/-- **Möller's lower bound**: any positive quadrature rule on `K` exact on $\mathbb{P}_{2n}^d$
for a measure `μ` admitting an orthonormal polynomial basis of $\mathbb{P}_n^d$ uses at least
$\binom{n + d}{n} = \binom{n + d}{d}$ nodes. -/
theorem choose_le_card_of_isPosMvPolyQuadRule {d n : ℕ} {ι κ : Type*}
    [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u) :
    (n + d).choose n ≤ Fintype.card κ := by
  classical
  let E : MvPolynomial.restrictTotalDegree (Fin d) ℝ n →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun p i ↦ MvPolynomial.eval (P i) p.1
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun r p ↦ by ext i; simp }
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hsq_mem : p.1 * p.1 ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n) := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hp_deg : p.1.totalDegree ≤ n := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.2
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hsum_zero : ∑ i : κ, u i * MvPolynomial.eval (P i) (p.1 * p.1) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : MvPolynomial.eval (P i) p.1 = 0 := congrFun hp i
      simp [MvPolynomial.eval_mul, hi]
    have hint_zero : ∫ x, MvPolynomial.eval x (p.1 * p.1) ∂μ = 0 := by
      rw [← hQ.sum_eq_integral hsq_mem, hsum_zero]
    let r : ι →₀ ℝ := (basisOfIsOrthonormalMvPolyBasis hφ).repr p
    obtain ⟨hp_sum, hp_eq⟩ := basis_repr_support_eq hφ p
    have hfun : (fun x ↦ MvPolynomial.eval x (p.1 * p.1)) =
        fun x ↦ ∑ j ∈ r.support, ∑ k ∈ r.support, (r j * r k) *
          (MvPolynomial.eval x (φ j) * MvPolynomial.eval x (φ k)) := by
      ext x
      conv_lhs => rw [MvPolynomial.eval_mul, hp_eq]
      simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_sq : ∫ x, MvPolynomial.eval x (p.1 * p.1) ∂μ = ∑ j ∈ r.support, r j ^ 2 := by
      rw [hfun, integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ (hφ.integrable_mul j k).const_mul (r j * r k)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ (hφ.integrable_mul j k).const_mul (r j * r k)]
      simp only [integral_const_mul, hφ.integral_mul_eq_ite]
      simp [hj, sq]
    have hcsq_zero : ∑ j ∈ r.support, r j ^ 2 = 0 := hint_sq.symm.trans hint_zero
    have hc_zero : ∀ j ∈ r.support, r j = 0 := fun j hj ↦ by
      have hsq_j : r j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (r k)).mp hcsq_zero j hj
      exact sq_eq_zero_iff.mp hsq_j
    rw [hp_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hc_zero j hj, zero_smul]
  have hfin := E.finrank_le_finrank_of_injective hE_inj
  rw [TauCeti.finrank_restrictTotalDegree (Fin d) ℝ n, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card] at hfin
  rwa [Nat.choose_symm_add]

/-- Variant of Möller's lower bound expressed with $\binom{n + d}{d}$. -/
theorem choose_d_le_card_of_isPosMvPolyQuadRule {d n : ℕ} {ι κ : Type*}
    [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u) :
    (n + d).choose d ≤ Fintype.card κ := by
  rw [← Nat.choose_symm_add]
  exact choose_le_card_of_isPosMvPolyQuadRule hφ hQ

end ExactnessAndMoller

/-! ### Asymptotic stability -/

section Stability

private lemma hyperinterpMoment_sub {d : ℕ} {ι : Type*} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : ∀ j : ι, Integrable (fun x ↦ MvPolynomial.eval x (φ j) * h₁ x) μ)
    (hh₂ : ∀ j : ι, Integrable (fun x ↦ MvPolynomial.eval x (φ j) * h₂ x) μ)
    (j : ι) :
    hyperinterpMoment μ φ (h₁ - h₂) j =
      hyperinterpMoment μ φ h₁ j - hyperinterpMoment μ φ h₂ j := by
  simp only [hyperinterpMoment_apply, Pi.sub_apply, mul_sub]
  exact integral_sub (hh₁ j) (hh₂ j)

private lemma hyperinterpProjPoly_sub {d : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ} {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hh₁ : ∀ j : ι, Integrable (fun x ↦ MvPolynomial.eval x (φ j) * h₁ x) μ)
    (hh₂ : ∀ j : ι, Integrable (fun x ↦ MvPolynomial.eval x (φ j) * h₂ x) μ) :
    hyperinterpProjPoly μ φ (h₁ - h₂) =
      hyperinterpProjPoly μ φ h₁ - hyperinterpProjPoly μ φ h₂ := by
  simp only [hyperinterpProjPoly_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hyperinterpMoment_sub hh₁ hh₂ j, map_sub, sub_mul]

private lemma integral_sq_hyperinterpProjPoly_le {d n : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  have hproj_mem :
      hyperinterpProjPoly μ φ f ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n :=
    hyperinterpProjPoly_mem_restrictTotalDegree μ φ f (fun j ↦ hφ.mem_restrictTotalDegree j)
  have hproj_lp : MemLp (fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) 2 μ :=
    memLp_eval_of_isOrthonormalMvPolyBasis hφ hproj_mem
  have hint_f2 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hint_p2 : Integrable (fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2) μ :=
    hproj_lp.integrable_sq
  have hint_fp : Integrable (fun x ↦ f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) μ :=
    hf.integrable_mul hproj_lp
  have hdiff_nonneg :
      0 ≤ ∫ x, (f x - MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hdiff_eq :
      ∫ x, (f x - MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) ^ 2 ∂μ =
        ∫ x, f x ^ 2 ∂μ - 2 * ∫ x, f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ∂μ +
          ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2 ∂μ := by
    calc
      ∫ x, (f x - MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) ^ 2 ∂μ
        = ∫ x, (f x ^ 2 - 2 * (f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) +
            MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2) ∂μ := by
            congr 1; ext x; ring
      _ = ∫ x, (f x ^ 2 - 2 * (f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f))) ∂μ +
            ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2 ∂μ :=
            integral_add (hint_f2.sub (hint_fp.const_mul 2)) hint_p2
      _ = ∫ x, f x ^ 2 ∂μ -
            2 * ∫ x, f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ∂μ +
            ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2 ∂μ := by
            rw [integral_sub hint_f2 (hint_fp.const_mul 2), integral_const_mul]
  have hfp_eq :
      ∫ x, f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ∂μ =
        ∑ j : ι, hyperinterpMoment μ φ f j ^ 2 := by
    have hfun : (fun x ↦ f x * MvPolynomial.eval x (hyperinterpProjPoly μ φ f)) =
        fun x ↦ ∑ j : ι, hyperinterpMoment μ φ f j * (MvPolynomial.eval x (φ j) * f x) := by
      ext x
      rw [hyperinterpProjPoly_apply, MvPolynomial.eval_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
      ring
    rw [hfun, integral_finsetSum _ fun j _ ↦
      (integrable_eval_mul_of_mem_restrictTotalDegree hφ hf
        (hφ.mem_restrictTotalDegree j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hyperinterpMoment_apply, sq]
  have hp2_eq :
      ∫ x, MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2 ∂μ =
        ∑ j : ι, hyperinterpMoment μ φ f j ^ 2 := by
    have hfun : (fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ f) ^ 2) =
        fun x ↦ MvPolynomial.eval x (hyperinterpProjPoly μ φ f * hyperinterpProjPoly μ φ f) := by
      ext x; rw [MvPolynomial.eval_mul, sq]
    rw [hfun, (integral_mul_hyperinterpProjPoly hφ f (hyperinterpProjPoly μ φ f) hproj_mem).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hyperinterpMoment_eval_eq_repr hφ hproj_mem j,
      repr_hyperinterpProjPoly_eq_moment hφ f j, sq]
  linarith

private lemma abs_sum_abs_weight_sub_sum_abs_eval_le {d n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    {h : (Fin d → ℝ) → ℝ} (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u) (hh : MemLp h 2 μ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n) :
    |(∑ i : κ, |hyperinterpWeight μ φ P u h i|) -
        (∑ i : κ, u i * |MvPolynomial.eval (P i) p|)| ≤
      Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) := by
  have hp_lp : MemLp (fun x ↦ MvPolynomial.eval x p) 2 μ :=
    memLp_eval_of_isOrthonormalMvPolyBasis hφ hp
  have hint_h : ∀ j : ι, Integrable (fun x ↦ MvPolynomial.eval x (φ j) * h x) μ :=
    fun j ↦ integrable_eval_mul_of_mem_restrictTotalDegree hφ hh (hφ.mem_restrictTotalDegree j)
  have hint_p : ∀ j : ι,
      Integrable (fun x ↦ MvPolynomial.eval x (φ j) * MvPolynomial.eval x p) μ :=
    fun j ↦ integrable_eval_mul_of_mem_restrictTotalDegree hφ hp_lp (hφ.mem_restrictTotalDegree j)
  let errPoly : MvPolynomial (Fin d) ℝ := hyperinterpProjPoly μ φ h - p
  have herrPoly_eq : errPoly = hyperinterpProjPoly μ φ (h - fun x ↦ MvPolynomial.eval x p) := by
    change hyperinterpProjPoly μ φ h - p = _
    rw [hyperinterpProjPoly_sub hint_h hint_p, hyperinterpProjPoly_eq_self hφ hp]
  have herrPoly_mem : errPoly ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n :=
    Submodule.sub_mem _
      (hyperinterpProjPoly_mem_restrictTotalDegree μ φ h (fun j ↦ hφ.mem_restrictTotalDegree j))
      hp
  have herrPoly_sq_mem :
      errPoly * errPoly ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n) := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hdeg : errPoly.totalDegree ≤ n :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp herrPoly_mem
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have htri : |(∑ i : κ, |hyperinterpWeight μ φ P u h i|) -
        (∑ i : κ, u i * |MvPolynomial.eval (P i) p|)| ≤
      ∑ i : κ, u i * |MvPolynomial.eval (P i) errPoly| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hyperinterpWeight_eq_mul_eval_hyperinterpProjPoly]
    rw [abs_mul, abs_of_pos (hQ.weight_pos i), ← mul_sub, abs_mul, abs_of_pos (hQ.weight_pos i)]
    refine mul_le_mul_of_nonneg_left ?_ (hQ.weight_pos i).le
    have habs :
        abs (abs (MvPolynomial.eval (P i) (hyperinterpProjPoly μ φ h)) -
            abs (MvPolynomial.eval (P i) p)) ≤
          abs (MvPolynomial.eval (P i) (hyperinterpProjPoly μ φ h) - MvPolynomial.eval (P i) p) :=
      abs_abs_sub_abs_le_abs_sub _ _
    simpa [errPoly] using habs
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun i ↦ Real.sqrt (u i)) (fun i ↦ Real.sqrt (u i) * |MvPolynomial.eval (P i) errPoly|)
  have hsq1 : (∑ i : κ, Real.sqrt (u i) * (Real.sqrt (u i) * |MvPolynomial.eval (P i) errPoly|)) =
      ∑ i : κ, u i * |MvPolynomial.eval (P i) errPoly| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hQ.weight_pos i).le]
  have hsq2 : (∑ i : κ, Real.sqrt (u i) ^ 2) = μ.real Set.univ := by
    have h1 : (∑ i : κ, Real.sqrt (u i) ^ 2) = ∑ i : κ, u i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hQ.weight_pos i).le
    rw [h1, sum_weights_eq_measureReal_of_isPosMvPolyQuadRule hQ]
  have hsq3 : (∑ i : κ, (Real.sqrt (u i) * |MvPolynomial.eval (P i) errPoly|) ^ 2) =
      ∫ x, MvPolynomial.eval x errPoly ^ 2 ∂μ := by
    have h1 : (∑ i : κ, (Real.sqrt (u i) * |MvPolynomial.eval (P i) errPoly|) ^ 2) =
        ∑ i : κ, u i * MvPolynomial.eval (P i) (errPoly * errPoly) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hQ.weight_pos i).le, sq_abs, MvPolynomial.eval_mul, sq]
    rw [h1, hQ.sum_eq_integral herrPoly_sq_mem]
    simp_rw [MvPolynomial.eval_mul, sq]
  have hquad_le :
      (∑ i : κ, u i * |MvPolynomial.eval (P i) errPoly|) ^ 2 ≤
        μ.real Set.univ * ∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ := by
    rw [hsq1, hsq2, hsq3] at hcs
    have hbessel := integral_sq_hyperinterpProjPoly_le hφ (hh.sub hp_lp)
    rw [← herrPoly_eq] at hbessel
    exact hcs.trans (mul_le_mul_of_nonneg_left hbessel MeasureTheory.measureReal_nonneg)
  have hsqrt_le :
      ∑ i : κ, u i * |MvPolynomial.eval (P i) errPoly| ≤
        Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) := by
    rw [← Real.sqrt_mul MeasureTheory.measureReal_nonneg]
    exact Real.le_sqrt_of_sq_le hquad_le
  exact htri.trans hsqrt_le

private lemma exists_mvPolynomial_unif_near_of_isCompact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (f : C(K, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : K, |MvPolynomial.eval x.1 p - f x| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let evalK : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(K, ℝ) :=
    { toFun := fun r ↦ ⟨fun x : K ↦ MvPolynomial.eval x.1 r,
        (MvPolynomial.continuous_eval r).comp continuous_subtype_val⟩
      map_one' := by ext x; simp
      map_mul' := fun r s ↦ by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun r s ↦ by ext x; simp
      commutes' := fun r ↦ by ext x; simp }
  let A : Subalgebra ℝ C(K, ℝ) := evalK.range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : Fin d → ℝ) ≠ (y : Fin d → ℝ) := fun heq ↦ hxy (Subtype.ext heq)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    refine ⟨(evalK (MvPolynomial.X k) : K → ℝ),
      ⟨evalK (MvPolynomial.X k), ⟨MvPolynomial.X k, rfl⟩, rfl⟩, ?_⟩
    simpa [evalK] using hk
  obtain ⟨gA, hgA_norm⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep f δ hδ
  obtain ⟨p, hp_eq⟩ := gA.2
  refine ⟨p, fun x ↦ ?_⟩
  have h1 := (ContinuousMap.norm_coe_le_norm (gA.1 - f) x).trans_lt hgA_norm
  have hgx : (gA.1 : K → ℝ) x = MvPolynomial.eval x.1 p := by
    rw [← hp_eq]; rfl
  simpa [Real.norm_eq_abs, hgx] using h1

private lemma exists_mvPolynomial_l2_near_of_compact_support {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ] (hsupp : μ Kᶜ = 0)
    {h : (Fin d → ℝ) → ℝ} (hh : MemLp h 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial (Fin d) ℝ,
      Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := μ.comap Subtype.val
  have hmap : Measure.map (Subtype.val : K → Fin d → ℝ) μK = μ := by
    rw [map_comap_subtype_coe hK.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem hsupp
  have hhK : MemLp (h ∘ (Subtype.val : K → Fin d → ℝ)) 2 μK := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe hK.measurableSet).memLp_map_measure_iff] at hh
    exact hh
  have hdense : DenseRange (ContinuousMap.toLp (E := ℝ) 2 μK ℝ) :=
    ContinuousMap.toLp_denseRange ℝ μK ℝ ENNReal.ofNat_ne_top
  obtain ⟨g, hg_dist⟩ := hdense.exists_dist_lt (hhK.toLp _) (half_pos hδ)
  let δ_poly : ℝ := (δ / 2) / (Real.sqrt (μ.real Set.univ) + 1)
  have hδ_poly : 0 < δ_poly := by positivity
  obtain ⟨p, hp_unif⟩ := exists_mvPolynomial_unif_near_of_isCompact hK g hδ_poly
  refine ⟨p, ?_⟩
  let pK : C(K, ℝ) :=
    ⟨fun x : K ↦ MvPolynomial.eval x.1 p,
      (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
  have hp_memK : MemLp (fun x : K ↦ MvPolynomial.eval x.1 p) 2 μK := pK.memLp (p := 2) (μ := μK) ℝ
  have hp_lp : MemLp (fun x ↦ MvPolynomial.eval x p) 2 μ := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe hK.measurableSet).memLp_map_measure_iff]
    exact hp_memK
  have hdist_gp : dist (ContinuousMap.toLp (E := ℝ) 2 μK ℝ g) (hp_memK.toLp _) < δ / 2 := by
    rw [dist_eq_norm]
    have hdiff_eq :
        ContinuousMap.toLp (E := ℝ) 2 μK ℝ g - hp_memK.toLp _ =
          ((g - pK).memLp (p := 2) (μ := μK) ℝ).toLp _ := by
      ext1
      have hc1 := g.coeFn_toLp (p := 2) (𝕜 := ℝ) μK
      have hc2 := hp_memK.coeFn_toLp
      have hc3 := ((g - pK).memLp (p := 2) (μ := μK) ℝ).coeFn_toLp
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp (E := ℝ) 2 μK ℝ g) (hp_memK.toLp _),
        hc1, hc2, hc3] with x hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2, h3, ContinuousMap.coe_sub, Pi.sub_apply]
      rfl
    rw [hdiff_eq, Lp.norm_toLp]
    have hle : eLpNorm (⇑(g - pK)) 2 μK ≤
        ENNReal.ofReal (δ_poly * Real.sqrt (μ.real Set.univ)) := by
      have hbound : ∀ x : K, ‖(g - pK) x‖ ≤ δ_poly := fun x ↦ by
        simpa [Real.norm_eq_abs, abs_sub_comm, pK] using (hp_unif x).le
      have hmem := ((g - pK).memLp (p := 2) (μ := μK) ℝ).aestronglyMeasurable
      have hmono : eLpNorm (⇑(g - pK)) 2 μK ≤ eLpNorm (fun _ : K ↦ δ_poly) 2 μK :=
        eLpNorm_mono_real hmem hbound
      have hconst : eLpNorm (fun _ : K ↦ δ_poly) 2 μK ≤
          ENNReal.ofReal (δ_poly * Real.sqrt (μ.real Set.univ)) := by
        rw [eLpNorm_const' (μ := μK) δ_poly two_ne_zero ENNReal.ofNat_ne_top]
        have hμK_univ : μK Set.univ = μ K := by
          have hpre : (Subtype.val : K → Fin d → ℝ) ⁻¹' K = Set.univ := by ext x; simp
          rw [← hpre, ← Measure.map_apply continuous_subtype_val.measurable hK.measurableSet, hmap]
        have hμK_le : μK Set.univ ≤ μ Set.univ := hμK_univ ▸ measure_mono (Set.subset_univ K)
        have hsqrt : (μK Set.univ) ^ (2 : ℝ)⁻¹ ≤
            ENNReal.ofReal (Real.sqrt (μ.real Set.univ)) := by
          rw [Real.sqrt_eq_rpow]
          have hle_univ : (μK Set.univ) ^ (1 / 2 : ℝ) ≤ (μ Set.univ) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hμK_le (by norm_num)
          rw [← MeasureTheory.ofReal_measureReal (μ := μ) (s := Set.univ)] at hle_univ
          rw [← ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg (by norm_num)]
          simpa [one_div] using hle_univ
        have h12 : (1 : ℝ) / ENNReal.toReal 2 = (2 : ℝ)⁻¹ := by norm_num
        rw [h12, Real.eNorm_eq_ofReal_abs, abs_of_pos hδ_poly]
        exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq
          (ENNReal.ofReal_mul hδ_poly.le).symm
      exact hmono.trans hconst
    have htoReal : (eLpNorm (⇑(g - pK)) 2 μK).toReal ≤
        δ_poly * Real.sqrt (μ.real Set.univ) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    refine htoReal.trans_lt ?_
    dsimp [δ_poly]
    have hpos_den : 0 < Real.sqrt (μ.real Set.univ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_den]
    nlinarith [Real.sqrt_nonneg (μ.real Set.univ)]
  have hdist_hp : dist (hhK.toLp _) (hp_memK.toLp _) < δ := by
    calc
      dist (hhK.toLp _) (hp_memK.toLp _)
        ≤ dist (hhK.toLp _) (ContinuousMap.toLp (E := ℝ) 2 μK ℝ g) +
            dist (ContinuousMap.toLp (E := ℝ) 2 μK ℝ g) (hp_memK.toLp _) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (by simpa [dist_comm] using hg_dist) hdist_gp
      _ = δ := add_halves δ
  have hdist_eq :
      dist (hhK.toLp _) (hp_memK.toLp _) =
        Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    have heLp : eLpNorm (h ∘ (Subtype.val : K → Fin d → ℝ) -
        fun x : K ↦ MvPolynomial.eval x.1 p) 2 μK =
        eLpNorm (fun x ↦ h x - MvPolynomial.eval x p) 2 μ := by
      rw [← hmap, (MeasurableEmbedding.subtype_coe hK.measurableSet).eLpNorm_map_measure]
      rfl
    have hsub_lp : MemLp (fun x ↦ h x - MvPolynomial.eval x p) 2 μ := hh.sub hp_lp
    rw [heLp, hsub_lp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    have hsq_eq : ∫ a, |h a - MvPolynomial.eval a p| ^ (2 : ℝ) ∂μ =
        ∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by norm_cast; exact sq_abs _)
    rw [hsq_eq, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rwa [← hdist_eq]

/-- **Asymptotic stability of hyperinterpolation quadrature**: if `K ⊆ Fin d → ℝ` is compact,
`μ` is supported on `K` (`μ Kᶜ = 0`), `h ∈ L²(μ)`, and for each degree `n`, `φ n` is an
orthonormal polynomial basis of $\mathbb{P}_n^d$ and `(P n, u n)` is a positive quadrature rule
on `K` exact on $\mathbb{P}_{2n}^d$, then `∑ i, |w_i| → ∫ x, |h x| ∂μ` as `n → ∞`. -/
theorem tendsto_sum_abs_hyperinterpWeight {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {μ : Measure (Fin d → ℝ)} (hsupp : μ Kᶜ = 0)
    {h : (Fin d → ℝ) → ℝ} (hh : MemLp h 2 μ) {ι κ : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin d) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis d n μ (φ n))
    {P : ∀ n, κ n → Fin d → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule d (2 * n) K μ (P n) (u n)) :
    Filter.Tendsto
      (fun n ↦ ∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|)
      Filter.atTop (nhds (∫ x, |h x| ∂μ)) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_isPosMvPolyQuadRule (hQ 0)
  by_cases hM : μ.real Set.univ = 0
  · have hμ_zero : μ = 0 := by
      have huniv : μ Set.univ = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
        simp [← Measure.real_def, hM]
      exact Measure.measure_univ_eq_zero.mp huniv
    have hzero : ∀ n, ∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i| = 0 := by
      intro n
      have hsum_u : ∑ i : κ n, u n i = 0 := by
        rw [sum_weights_eq_measureReal_of_isPosMvPolyQuadRule (hQ n), hM]
      have hκ_empty : IsEmpty (κ n) := by
        refine ⟨fun i ↦ ?_⟩
        have hle : u n i ≤ ∑ j : κ n, u n j :=
          Finset.single_le_sum (fun j _ ↦ (hQ n).weight_pos j |>.le) (Finset.mem_univ i)
        linarith [(hQ n).weight_pos i, hsum_u]
      simp
    simp_rw [hzero, hμ_zero, integral_zero_measure]
    exact tendsto_const_nhds
  have hM_pos : 0 < μ.real Set.univ :=
    lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hM)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := μ.real Set.univ
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  let δ₁ : ℝ := ε / (4 * Real.sqrt M)
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨p, hp_err⟩ := exists_mvPolynomial_l2_near_of_compact_support hK hsupp hh hδ₁
  let δ₂ : ℝ := ε / (4 * M)
  have hδ₂ : 0 < δ₂ := by positivity
  let absP : C(K, ℝ) :=
    ⟨fun x : K ↦ |MvPolynomial.eval x.1 p|,
      ((MvPolynomial.continuous_eval p).comp continuous_subtype_val).abs⟩
  obtain ⟨q, hq_unifK⟩ := exists_mvPolynomial_unif_near_of_isCompact hK absP hδ₂
  have hq_unif : ∀ x ∈ K, |MvPolynomial.eval x q - (|MvPolynomial.eval x p|)| < δ₂ :=
    fun x hx ↦ hq_unifK ⟨x, hx⟩
  refine ⟨max p.totalDegree q.totalDegree, fun n hn ↦ ?_⟩
  have hp_mem : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact le_trans (le_max_left _ _) hn
  have hq_mem : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n) := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (le_max_right p.totalDegree q.totalDegree).trans (hn.trans (by omega))
  have hp_lp : MemLp (fun x ↦ MvPolynomial.eval x p) 2 μ :=
    memLp_eval_of_isOrthonormalMvPolyBasis (hφ n) hp_mem
  have hq_int : Integrable (fun x ↦ MvPolynomial.eval x q) μ :=
    (hQ n).integrable_eval hq_mem
  have hp_abs_int : Integrable (fun x ↦ |MvPolynomial.eval x p|) μ :=
    (hp_lp.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl |>.abs
  have hh_abs_int : Integrable (fun x ↦ |h x|) μ :=
    (hh.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl |>.abs
  have hstep1 :
      |(∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|) -
          (∑ i : κ n, u n i * |MvPolynomial.eval (P n i) p|)| < ε / 4 := by
    have hle := abs_sum_abs_weight_sub_sum_abs_eval_le (hφ n) (hQ n) hh hp_mem
    have hlt : Real.sqrt M * Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) <
        Real.sqrt M * δ₁ :=
      mul_lt_mul_of_pos_left hp_err hsqrtM_pos
    have hprod : Real.sqrt M * δ₁ = ε / 4 := by
      dsimp [δ₁]; field_simp [hsqrtM_pos.ne']
    exact hle.trans_lt (hprod ▸ hlt)
  have hstep2 :
      |(∑ i : κ n, u n i * |MvPolynomial.eval (P n i) p|) -
          (∑ i : κ n, u n i * MvPolynomial.eval (P n i) q)| ≤ M * δ₂ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i : κ n,
          |u n i * (|MvPolynomial.eval (P n i) p|) - u n i * MvPolynomial.eval (P n i) q|
        = ∑ i : κ n,
            u n i * |MvPolynomial.eval (P n i) q - (|MvPolynomial.eval (P n i) p|)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_pos ((hQ n).weight_pos i), abs_sub_comm]
      _ ≤ ∑ i : κ n, u n i * δ₂ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hq_unif (P n i) ((hQ n).mem_set i)).le
              ((hQ n).weight_pos i).le
      _ = M * δ₂ := by
            rw [← Finset.sum_mul, sum_weights_eq_measureReal_of_isPosMvPolyQuadRule (hQ n)]
  have hstep3 :
      |∫ x, MvPolynomial.eval x q ∂μ - ∫ x, |MvPolynomial.eval x p| ∂μ| ≤ M * δ₂ := by
    rw [← integral_sub hq_int hp_abs_int]
    refine abs_integral_le_integral_abs.trans ?_
    have hae : ∀ᵐ x ∂μ, |MvPolynomial.eval x q - (|MvPolynomial.eval x p|)| ≤ δ₂ := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      exact (hq_unif x (by simpa using hx)).le
    have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const δ₂) hae
    simpa [integral_const, smul_eq_mul, mul_comm] using hmono
  have hstep4 :
      |∫ x, |MvPolynomial.eval x p| ∂μ - ∫ x, |h x| ∂μ| < ε / 4 := by
    rw [← integral_sub hp_abs_int hh_abs_int]
    have hsub_lp : MemLp (fun x ↦ h x - MvPolynomial.eval x p) 2 μ := hh.sub hp_lp
    have hle1 : |∫ x, |MvPolynomial.eval x p| - (|h x|) ∂μ| ≤
        ∫ x, |h x - MvPolynomial.eval x p| ∂μ := by
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono (hp_abs_int.sub hh_abs_int).abs
        ((hsub_lp.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl).abs fun x ↦ ?_
      rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub _ _
    have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (f := fun x ↦ h x - MvPolynomial.eval x p) (g := fun _ ↦ (1 : ℝ))
      (by simpa using hsub_lp) (by simpa using memLp_const (1 : ℝ))
    have hle2 : ∫ x, |h x - MvPolynomial.eval x p| ∂μ ≤
        Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) * Real.sqrt M := by
      simpa [Real.norm_eq_abs, one_div, Real.sqrt_eq_rpow, integral_const, smul_eq_mul, M,
        MeasureTheory.measureReal_nonneg] using hcs
    have hlt : Real.sqrt (∫ x, (h x - MvPolynomial.eval x p) ^ 2 ∂μ) * Real.sqrt M <
        δ₁ * Real.sqrt M := mul_lt_mul_of_pos_right hp_err hsqrtM_pos
    have hprod : δ₁ * Real.sqrt M = ε / 4 := by dsimp [δ₁]; field_simp [hsqrtM_pos.ne']
    exact (hle1.trans hle2).trans_lt (hprod ▸ hlt)
  have hMδ₂ : M * δ₂ = ε / 4 := by
    dsimp [δ₂]
    calc
      M * (ε / (4 * M)) = (M / M) * (ε / 4) := by ring
      _ = 1 * (ε / 4) := by rw [div_self hM_pos.ne']
      _ = ε / 4 := one_mul _
  have hquad_q : ∑ i : κ n, u n i * MvPolynomial.eval (P n i) q = ∫ x, MvPolynomial.eval x q ∂μ :=
    (hQ n).sum_eq_integral hq_mem
  rw [Real.dist_eq]
  let S₁ : ℝ := ∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|
  let S₂ : ℝ := ∑ i : κ n, u n i * |MvPolynomial.eval (P n i) p|
  let I₁ : ℝ := ∫ x, MvPolynomial.eval x q ∂μ
  let I₂ : ℝ := ∫ x, |MvPolynomial.eval x p| ∂μ
  let I₃ : ℝ := ∫ x, |h x| ∂μ
  have htri4 : |S₁ - I₃| ≤ |S₁ - S₂| + |S₂ - I₁| + |I₁ - I₂| + |I₂ - I₃| := by
    calc
      |S₁ - I₃| = |(S₁ - S₂) + (S₂ - I₁) + (I₁ - I₂) + (I₂ - I₃)| := by ring_nf
      _ ≤ |(S₁ - S₂) + (S₂ - I₁) + (I₁ - I₂)| + |I₂ - I₃| := abs_add_le _ _
      _ ≤ |(S₁ - S₂) + (S₂ - I₁)| + |I₁ - I₂| + |I₂ - I₃| := by gcongr; exact abs_add_le _ _
      _ ≤ |S₁ - S₂| + |S₂ - I₁| + |I₁ - I₂| + |I₂ - I₃| := by gcongr; exact abs_add_le _ _
  change |S₁ - I₃| < ε
  have hstep1' : |S₁ - S₂| < ε / 4 := hstep1
  have hstep2' : |S₂ - I₁| ≤ M * δ₂ := by
    change |(∑ i : κ n, u n i * |MvPolynomial.eval (P n i) p|) -
        ∫ x, MvPolynomial.eval x q ∂μ| ≤ M * δ₂
    rw [← hquad_q]; exact hstep2
  have hstep3' : |I₁ - I₂| ≤ M * δ₂ := hstep3
  have hstep4' : |I₂ - I₃| < ε / 4 := hstep4
  linarith [htri4, hstep1', hstep2', hstep3', hstep4', hMδ₂]

end Stability

/-! ### Boundedness of absolute weights and stability ratio for nonnegative integrands -/

section Remarks

/-- The sequence `∑ i, |w_i|` of absolute quadrature weights is uniformly bounded in `n`. -/
theorem exists_bound_sum_abs_hyperinterpWeight {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {μ : Measure (Fin d → ℝ)} (hsupp : μ Kᶜ = 0)
    {h : (Fin d → ℝ) → ℝ} (hh : MemLp h 2 μ) {ι κ : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin d) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis d n μ (φ n))
    {P : ∀ n, κ n → Fin d → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule d (2 * n) K μ (P n) (u n)) :
    ∃ M ≥ 0, ∀ n : ℕ, ∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i| ≤ M := by
  let a : ℕ → ℝ := fun n ↦ ∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hlim := Metric.tendsto_atTop.mp
    (tendsto_sum_abs_hyperinterpWeight hK hsupp hh hφ hQ) 1 zero_lt_one
  obtain ⟨N, hN⟩ := hlim
  let tailBound : ℝ := (∫ x, |h x| ∂μ) + 1
  let headBound : ℝ := ∑ k ∈ Finset.range N, a k
  refine ⟨max headBound (max tailBound 0), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro n
  by_cases hn : n < N
  · have hle : a n ≤ headBound :=
      Finset.single_le_sum (fun k _ ↦ ha_nonneg k) (Finset.mem_range.mpr hn)
    exact hle.trans (le_max_left _ _)
  · have hdist := hN n (Nat.le_of_not_lt hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hle : a n ≤ tailBound := by linarith
    exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- The sum of hyperinterpolation weights `∑ i, w_i` equals `∫ x, h x ∂μ` at every degree `n`. -/
theorem sum_hyperinterpWeight_eq_integral {d n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    {h : (Fin d → ℝ) → ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u)
    (hh : MemLp h 2 μ) :
    Integrable h μ ∧ ∑ i : κ, hyperinterpWeight μ φ P u h i = ∫ x, h x ∂μ := by
  have hone : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
    exact Nat.zero_le n
  obtain ⟨hint, heq⟩ := integral_mul_eval_eq_sum_hyperinterpWeight hφ hQ hh hone
  simp only [map_one, mul_one] at hint heq
  exact ⟨hint, heq.symm⟩

/-- When `0 ≤ᵐ[μ] h`, `|∑ i, w_i| = ∫ x, |h x| ∂μ` for every degree `n`. -/
theorem abs_sum_hyperinterpWeight_eq_integral_abs_of_ae_nonneg {d n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    {h : (Fin d → ℝ) → ℝ}
    (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u)
    (hh : MemLp h 2 μ) (hnn : 0 ≤ᵐ[μ] h) :
    |∑ i : κ, hyperinterpWeight μ φ P u h i| = ∫ x, |h x| ∂μ := by
  rw [(sum_hyperinterpWeight_eq_integral hφ hQ hh).2,
    abs_of_nonneg (integral_nonneg_of_ae hnn)]
  exact integral_congr_ae (hnn.mono fun x hx ↦ (abs_of_nonneg hx).symm)

/-- When `0 ≤ᵐ[μ] h`, the stability ratio `(∑ i, |w_i|) / |∑ i, w_i|` equals
`(∑ i, |w_i|) / ∫ x, |h x| ∂μ`. -/
theorem stabilityRatio_eq_div_integral_abs_of_ae_nonneg {d n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {K : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {P : κ → Fin d → ℝ} {u : κ → ℝ}
    {h : (Fin d → ℝ) → ℝ} (hφ : IsOrthonormalMvPolyBasis d n μ φ)
    (hQ : IsPosMvPolyQuadRule d (2 * n) K μ P u) (hh : MemLp h 2 μ) (hnn : 0 ≤ᵐ[μ] h) :
    (∑ i : κ, |hyperinterpWeight μ φ P u h i|) / |∑ i : κ, hyperinterpWeight μ φ P u h i| =
      (∑ i : κ, |hyperinterpWeight μ φ P u h i|) / ∫ x, |h x| ∂μ := by
  rw [abs_sum_hyperinterpWeight_eq_integral_abs_of_ae_nonneg hφ hQ hh hnn]

/-- When `0 ≤ᵐ[μ] h` and `0 < ∫ x, h x ∂μ`, the stability ratio `(∑ i, |w_i|) / |∑ i, w_i|`
converges to `1` as `n → ∞`. -/
theorem tendsto_stabilityRatio_of_ae_nonneg {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {μ : Measure (Fin d → ℝ)} (hsupp : μ Kᶜ = 0)
    {h : (Fin d → ℝ) → ℝ} (hh : MemLp h 2 μ) (hnn : 0 ≤ᵐ[μ] h)
    (hpos : 0 < ∫ x, h x ∂μ) {ι κ : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    {φ : ∀ n, ι n → MvPolynomial (Fin d) ℝ}
    (hφ : ∀ n, IsOrthonormalMvPolyBasis d n μ (φ n))
    {P : ∀ n, κ n → Fin d → ℝ} {u : ∀ n, κ n → ℝ}
    (hQ : ∀ n, IsPosMvPolyQuadRule d (2 * n) K μ (P n) (u n)) :
    Filter.Tendsto
      (fun n ↦ (∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|) /
        |∑ i : κ n, hyperinterpWeight μ (φ n) (P n) (u n) h i|)
      Filter.atTop (nhds 1) := by
  have habs_eq : ∫ x, |h x| ∂μ = ∫ x, h x ∂μ :=
    integral_congr_ae (hnn.mono fun x hx ↦ abs_of_nonneg hx)
  have hden_pos : 0 < ∫ x, |h x| ∂μ := habs_eq ▸ hpos
  have hrw :
      (fun n ↦ (∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|) /
        |∑ i : κ n, hyperinterpWeight μ (φ n) (P n) (u n) h i|) =
        fun n ↦ (∑ i : κ n, |hyperinterpWeight μ (φ n) (P n) (u n) h i|) / ∫ x, |h x| ∂μ :=
    funext fun n ↦ stabilityRatio_eq_div_integral_abs_of_ae_nonneg (hφ n) (hQ n) hh hnn
  rw [hrw]
  exact (div_self hden_pos.ne') ▸
    (tendsto_sum_abs_hyperinterpWeight hK hsupp hh hφ hQ).div_const
      (∫ x, |h x| ∂μ)

end Remarks

/-! ### Non-degenerate 1D sanity witness -/

section Witness

/-- Reference interval `[0, 1]` in `Fin 1 → ℝ`. -/
def unitIntervalBox : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Lebesgue measure restricted to `[0, 1]` in `Fin 1 → ℝ`. -/
def unitIntervalMeasure : Measure (Fin 1 → ℝ) :=
  (volume : Measure (Fin 1 → ℝ)).restrict unitIntervalBox

/-- Orthonormal shifted Legendre basis `{1, √3 (2x - 1)}` of $\mathbb{P}_1^1$ on `[0, 1]`. -/
def unitIntervalLegBasis (j : Fin 2) : MvPolynomial (Fin 1) ℝ :=
  if j = 0 then 1 else MvPolynomial.C (Real.sqrt 3) * (MvPolynomial.C 2 * MvPolynomial.X 0 - 1)

/-- Nodes `1/2 ± 1/(2√3)` of the 2-point Gauss–Legendre rule on `[0, 1]`. -/
def unitIntervalGaussNodes (i : Fin 2) : Fin 1 → ℝ :=
  fun _ ↦ if i = 0 then 1 / 2 - 1 / (2 * Real.sqrt 3) else 1 / 2 + 1 / (2 * Real.sqrt 3)

/-- Uniform weights `1/2` of the 2-point Gauss–Legendre rule on `[0, 1]`. -/
def unitIntervalGaussWeights (_ : Fin 2) : ℝ := 1 / 2

private lemma integral_unitIntervalMeasure_eq_interval {f : ℝ → ℝ} :
    ∫ x : Fin 1 → ℝ, f (x 0) ∂unitIntervalMeasure = ∫ t in (0 : ℝ)..1, f t := by
  have hemb : MeasurableEmbedding (MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
  have hpres : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre :
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' unitIntervalBox = Set.Icc (0 : ℝ) 1 := by
    ext t; simp [unitIntervalBox]
  have heq : ∫ x in unitIntervalBox, f (x 0) ∂volume = ∫ t in Set.Icc (0 : ℝ) 1, f t ∂volume := by
    rw [← hpres.setIntegral_preimage_emb hemb (fun x : Fin 1 → ℝ ↦ f (x 0)) unitIntervalBox, hpre]
    rfl
  rw [unitIntervalMeasure, heq, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integrable_unitIntervalMeasure_continuous {f : (Fin 1 → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f unitIntervalMeasure := by
  have hcomp : IsCompact unitIntervalBox := by
    let hhomeo : (Fin 1 → ℝ) ≃ₜ ℝ := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph
    have hpre : unitIntervalBox = hhomeo ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x; simp [hhomeo, unitIntervalBox]
    rw [hpre]
    exact hhomeo.isClosedEmbedding.isCompact_preimage isCompact_Icc
  exact hf.continuousOn.integrableOn_compact hcomp

private lemma eval_fin_one_decomp {m : ℕ} {p : MvPolynomial (Fin 1) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ m) :
    ∃ c : Fin (m + 1) → ℝ,
      p = ∑ k : Fin (m + 1), MvPolynomial.C (c k) * MvPolynomial.X 0 ^ (k : ℕ) := by
  classical
  have hmem : p ∈ Submodule.span ℝ
      (Set.range fun k : Fin (m + 1) ↦ MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ (k : ℕ)) := by
    rw [← p.support_sum_monomial_coeff]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hdeg : s 0 ≤ m := by
      have htot : p.totalDegree ≤ m := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp
      have hsum : s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ s.sum fun _ e ↦ e) hs
      simpa [Finsupp.sum_fintype] using hsum.trans htot
    have hs_eq : s = Finsupp.single (0 : Fin 1) (s 0) :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    have hmon : MvPolynomial.monomial s (p.coeff s) =
        p.coeff s • (MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ (s 0)) := by
      nth_rw 1 [hs_eq]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s 0, Nat.lt_succ_of_le hdeg⟩, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  exact ⟨c, by rw [← hc]; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]⟩

private lemma integral_unitIntervalMeasure_quad (a b c : ℝ) :
    ∫ x : Fin 1 → ℝ, (a + b * x 0 + c * x 0 ^ 2) ∂unitIntervalMeasure =
      a + b / 2 + c / 3 := by
  rw [integral_unitIntervalMeasure_eq_interval (f := fun t ↦ a + b * t + c * t ^ 2),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  norm_num [integral_pow]; ring

/-- **Sanity witness**: `unitIntervalLegBasis` is an orthonormal polynomial basis of
$\mathbb{P}_1^1$ for Lebesgue measure on `[0, 1]`. -/
theorem isOrthonormalMvPolyBasis_unitInterval_degOne :
    IsOrthonormalMvPolyBasis 1 1 unitIntervalMeasure unitIntervalLegBasis := by
  rw [isOrthonormalMvPolyBasis_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> rw [MvPolynomial.mem_restrictTotalDegree]
    · simp [unitIntervalLegBasis]
    · dsimp [unitIntervalLegBasis]
      refine (MvPolynomial.totalDegree_mul (MvPolynomial.C (Real.sqrt 3)) _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add
        (MvPolynomial.C (2 : ℝ) * MvPolynomial.X (0 : Fin 1)) (-1)).trans ?_
      have hneg1 : (-1 : MvPolynomial (Fin 1) ℝ).totalDegree = 0 := by
        rw [← map_one (MvPolynomial.C (R := ℝ)), ← map_neg (MvPolynomial.C (R := ℝ)),
          MvPolynomial.totalDegree_C]
      rw [hneg1, Nat.max_zero]
      exact (MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (MvPolynomial.X 0)).trans
        (by simp)
  · intro p hp
    obtain ⟨c, rfl⟩ := eval_fin_one_decomp (m := 1) hp
    rw [Fin.sum_univ_two]
    have h0 : MvPolynomial.C (c 0) * MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ 0 ∈
        Submodule.span ℝ (Set.range unitIntervalLegBasis) := by
      have hC : MvPolynomial.C (c 0) * MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ 0 =
          c 0 • unitIntervalLegBasis 0 := by
        simp [unitIntervalLegBasis, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hC]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have h1 : MvPolynomial.C (c 1) * MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ 1 ∈
        Submodule.span ℝ (Set.range unitIntervalLegBasis) := by
      have hX0 : MvPolynomial.X (R := ℝ) (0 : Fin 1) =
          (1 / 2 : ℝ) • unitIntervalLegBasis 0 +
            (1 / (2 * Real.sqrt 3)) • unitIntervalLegBasis 1 := by
        simp only [unitIntervalLegBasis, ↓reduceIte, Fin.isValue, Fin.reduceEq,
          MvPolynomial.smul_eq_C_mul]
        have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        have hc2 : 1 / (2 * Real.sqrt 3) * Real.sqrt 3 = 1 / 2 := by field_simp [hs3_ne]
        rw [← mul_assoc, ← MvPolynomial.C_mul, hc2, mul_sub, mul_one, ← mul_assoc,
          ← MvPolynomial.C_mul]; norm_num
      rw [pow_one, ← MvPolynomial.smul_eq_C_mul, hX0]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    exact Submodule.add_mem _ h0 h1
  · intro j k
    exact integrable_unitIntervalMeasure_continuous
      ((MvPolynomial.continuous_eval _).mul (MvPolynomial.continuous_eval _))
  · intro j k
    fin_cases j <;> fin_cases k <;> dsimp
    · rw [show (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x (unitIntervalLegBasis 0) *
          MvPolynomial.eval x (unitIntervalLegBasis 0)) =
          fun x ↦ 1 + 0 * x 0 + 0 * x 0 ^ 2 by ext x; simp [unitIntervalLegBasis],
        integral_unitIntervalMeasure_quad]; norm_num
    · rw [show (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x (unitIntervalLegBasis 0) *
          MvPolynomial.eval x (unitIntervalLegBasis 1)) =
          fun x ↦ (-Real.sqrt 3) + (2 * Real.sqrt 3) * x 0 + 0 * x 0 ^ 2 by
          ext x; simp [unitIntervalLegBasis]; ring, integral_unitIntervalMeasure_quad]; norm_num
    · rw [show (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x (unitIntervalLegBasis 1) *
          MvPolynomial.eval x (unitIntervalLegBasis 0)) =
          fun x ↦ (-Real.sqrt 3) + (2 * Real.sqrt 3) * x 0 + 0 * x 0 ^ 2 by
          ext x; simp [unitIntervalLegBasis]; ring, integral_unitIntervalMeasure_quad]; norm_num
    · have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hfn : (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval x (unitIntervalLegBasis 1) *
          MvPolynomial.eval x (unitIntervalLegBasis 1)) =
          fun x ↦ 3 + (-12) * x 0 + 12 * x 0 ^ 2 := by
        ext x; simp [unitIntervalLegBasis]
        linear_combination (2 * x 0 - 1) ^ 2 * hs3
      rw [hfn, integral_unitIntervalMeasure_quad]; norm_num

/-- **Sanity witness**: the 2-point Gauss–Legendre rule on `[0, 1]` is a minimal positive
quadrature rule for `ℙ_2^1` with respect to Lebesgue measure. -/
theorem isMinimalMvPolyQuadRule_unitInterval_gaussTwo :
    IsMinimalMvPolyQuadRule 1 1 unitIntervalBox unitIntervalMeasure
      unitIntervalGaussNodes unitIntervalGaussWeights := by
  rw [isMinimalMvPolyQuadRule_iff, isPosMvPolyQuadRule_iff]
  refine ⟨⟨?_, fun _ ↦ by dsimp [unitIntervalGaussWeights]; norm_num, ?_⟩, by decide⟩
  · intro i
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
    have hinv : 1 / (2 * Real.sqrt 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> dsimp [unitIntervalGaussNodes] <;> linarith
  · intro p hp
    refine ⟨integrable_unitIntervalMeasure_continuous (MvPolynomial.continuous_eval p), ?_⟩
    obtain ⟨c, rfl⟩ := eval_fin_one_decomp (m := 2) hp
    have heval_pt : ∀ x : Fin 1 → ℝ, MvPolynomial.eval x
        (∑ k : Fin (2 + 1), MvPolynomial.C (c k) * MvPolynomial.X 0 ^ (k : ℕ)) =
        c 0 + c 1 * x 0 + c 2 * x 0 ^ 2 := fun x ↦ by simp [Fin.sum_univ_three]
    simp_rw [heval_pt]; rw [Fin.sum_univ_two]
    dsimp [unitIntervalGaussWeights, unitIntervalGaussNodes]
    have hs3_sq : (2 * Real.sqrt 3) ^ 2 = 12 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq_sum :
        (1 / 2 - 1 / (2 * Real.sqrt 3)) ^ 2 + (1 / 2 + 1 / (2 * Real.sqrt 3)) ^ 2 = 2 / 3 := by
      rw [show (1 / 2 - 1 / (2 * Real.sqrt 3)) ^ 2 + (1 / 2 + 1 / (2 * Real.sqrt 3)) ^ 2 =
        1 / 2 + 2 / ((2 * Real.sqrt 3) ^ 2) by ring, hs3_sq]; norm_num
    rw [show 1 / 2 * (c 0 + c 1 * (1 / 2 - 1 / (2 * √3)) + c 2 * (1 / 2 - 1 / (2 * √3)) ^ 2) +
        1 / 2 * (c 0 + c 1 * (1 / 2 + 1 / (2 * √3)) + c 2 * (1 / 2 + 1 / (2 * √3)) ^ 2) =
        c 0 + c 1 / 2 + (c 2 / 2) *
          ((1 / 2 - 1 / (2 * √3)) ^ 2 + (1 / 2 + 1 / (2 * √3)) ^ 2) by ring,
      hsq_sum, show c 0 + c 1 / 2 + c 2 / 2 * (2 / 3) = c 0 + c 1 / 2 + c 2 / 3 by ring,
      integral_unitIntervalMeasure_quad]

end Witness
end Papers.arxiv_2502_03446
end
