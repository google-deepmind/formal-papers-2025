module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonathan Efroni, Ben Kretzu, Daniel Jiang,
   Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich, "Aligned Multi Objective Optimization",
   arXiv:2502.14096 (v2), https://arxiv.org/abs/2502.14096v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Core Definitions and Matrix Eigenvalue API (`arXiv:2502.14096v2`)

Canonical formalization of the problem setup, extremal Hessian eigenvalue API, structural
curvature parameters, and weight-optimizer specifications from Yonathan Efroni, Ben Kretzu,
Daniel Jiang, Jalaj Bhandari, Zheqing (Bill) Zhu, and Karen Ullrich,
*"Aligned Multi Objective Optimization"* (`arXiv:2502.14096v2`).

## Main declarations

* `Papers.arxiv_2502_14096.weightedObjective`, `Papers.arxiv_2502_14096.InMinWeightSimplex`.
* `Papers.arxiv_2502_14096.minEigenvalue`, `Papers.arxiv_2502_14096.maxEigenvalue`,
  `Papers.arxiv_2502_14096.weyl_eigenvalue_perturbation`,
  `Papers.arxiv_2502_14096.abs_minEigenvalue_sub_le_opNorm`,
  `Papers.arxiv_2502_14096.opNorm_le_of_abs_quad`.
* `Papers.arxiv_2502_14096.IsCommonMinimizer`,
  `Papers.arxiv_2502_14096.pointMaxMinEigenvalue`,
  `Papers.arxiv_2502_14096.globalAdaptiveStrongConvex`,
  `Papers.arxiv_2502_14096.localStrongConvex`,
  `Papers.arxiv_2502_14096.epsApproxSolutionSet`,
  `Papers.arxiv_2502_14096.epsLocalStrongConvex`.
* `Papers.arxiv_2502_14096.weightedGDStep`, `Papers.arxiv_2502_14096.IsCamooWeight`,
  `Papers.arxiv_2502_14096.pamooObj`, `Papers.arxiv_2502_14096.IsPamooWeight`,
  `Papers.arxiv_2502_14096.pamooIndivObj`, `Papers.arxiv_2502_14096.IsPamooIndivWeight`.

## Source correspondence

Read against `main_paper.tex` and `appendix.tex`
(`arXiv:2502.14096v2`):

* `\label{eq:aligned_functions}`: `IsCommonMinimizer`.
* `\label{alg:Weighted-GD}`: `weightedGDStep`.
* `\label{def:mu_global}`, `\label{eq:mu_global_definition}`: `globalAdaptiveStrongConvex`.
* `\label{alg:AMOOO}`: `InMinWeightSimplex`, `IsCamooWeight`.
* `\label{def:mu_local}`, `\label{eq:mu_local_definition}`: `localStrongConvex`.
* `\label{alg:PAMOO}`: `pamooObj`, `IsPamooWeight`, `pamooIndivObj`, `IsPamooIndivWeight`.
* `\label{eq:Ce_set}`, `\label{def:epsilon_app_solution_set}`: `epsApproxSolutionSet`.
* `\label{def:mulocaleps}`, `\label{eq:mu_mulocaleps_definition}`: `epsLocalStrongConvex`.
* `\label{thm:weyls}`: `weyl_eigenvalue_perturbation`, `abs_minEigenvalue_sub_le_opNorm`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies elsewhere in
`arXiv:2502.14096v2`.
-/

@[expose] public section

open Filter InnerProductSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

/-! ### 1. Weighted objectives, restricted simplex, and extremal eigenvalues -/

section BasicDefs

variable {m n : ℕ}

/-- Scalarized multi-objective function `f_w(x) = ∑ i, w i * f i x`. -/
def weightedObjective (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, w i * f i x

lemma weightedObjective_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedObjective f w x = ∑ i : Fin m, w i * f i x := rfl

@[simp, grind =]
theorem weightedObjective_apply (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (w : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedObjective f w x = ∑ i : Fin m, w i * f i x := rfl

/-- Restricted probability simplex
`Δ_{m, wmin} = { w : Fin m → ℝ | (∀ i, wmin ≤ w i) ∧ ∑ i, w i = 1 }`. -/
def InMinWeightSimplex (m : ℕ) (wmin : ℝ) : Set (Fin m → ℝ) :=
  { w | (∀ i : Fin m, wmin ≤ w i) ∧ ∑ i : Fin m, w i = 1 }

lemma inMinWeightSimplex_def (m : ℕ) (wmin : ℝ) :
    InMinWeightSimplex m wmin = { w | (∀ i : Fin m, wmin ≤ w i) ∧ ∑ i : Fin m, w i = 1 } := rfl

@[simp, grind =]
theorem mem_inMinWeightSimplex {m : ℕ} {wmin : ℝ} {w : Fin m → ℝ} :
    w ∈ InMinWeightSimplex m wmin ↔ (∀ i : Fin m, wmin ≤ w i) ∧ ∑ i : Fin m, w i = 1 :=
  Iff.rfl

/-- Every vector in `InMinWeightSimplex m wmin` with `0 ≤ wmin` is a probability distribution. -/
theorem InMinWeightSimplex.isProbDist {wmin : ℝ} (hwmin : 0 ≤ wmin) {w : Fin m → ℝ}
    (hw : w ∈ InMinWeightSimplex m wmin) : ProbabilityTheory.IsProbDist w :=
  ⟨fun i ↦ hwmin.trans (hw.1 i), hw.2⟩

/-- Smallest eigenvalue `λ_min(A)` of a real symmetric `n × n` matrix (`[NeZero n]`),
defaulting to `0` if `A` is not Hermitian. -/
noncomputable def minEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : A.IsHermitian then
    h.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  else 0

/-- Largest eigenvalue `λ_max(A)` of a real symmetric `n × n` matrix (`[NeZero n]`),
defaulting to `0` if `A` is not Hermitian. -/
noncomputable def maxEigenvalue {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : A.IsHermitian then
    h.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩
  else 0

/-- Evaluation of `minEigenvalue` on a real Hermitian matrix. -/
theorem minEigenvalue_eq {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    minEigenvalue A =
      hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [minEigenvalue, dite_eq_left_of_eq_true (eq_true hA)]

/-- Evaluation of `maxEigenvalue` on a real Hermitian matrix. -/
theorem maxEigenvalue_eq {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    maxEigenvalue A = hA.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩ := by
  rw [maxEigenvalue, dite_eq_left_of_eq_true (eq_true hA)]

/-- Ordering `minEigenvalue A ≤ maxEigenvalue A` for any real symmetric matrix. -/
theorem minEigenvalue_le_maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : minEigenvalue A ≤ maxEigenvalue A := by
  rw [minEigenvalue_eq hA, maxEigenvalue_eq hA]
  exact hA.eigenvalues₀_antitone (Fin.zero_le _)

private lemma exists_unit_inner_toEuclideanLin_eq_eigenvalues₀ {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ k := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨b k, b.orthonormal.1 k, ?_⟩
  have heig : B.toEuclideanLin (b k) = hB.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]

/-- Lower Rayleigh quotient bound `minEigenvalue A * ‖v‖ ^ 2 ≤ ⟪v, A v⟫`. -/
theorem minEigenvalue_mul_norm_sq_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue A * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [minEigenvalue_eq hA]
  simpa only [Fintype.card_fin] using hA.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v

/-- Upper Rayleigh quotient bound `⟪v, A v⟫ ≤ maxEigenvalue A * ‖v‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ maxEigenvalue A * ‖v‖ ^ 2 := by
  rw [maxEigenvalue_eq hA]
  simpa only [Fintype.card_fin] using hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v

/-- Upper bound `maxEigenvalue A ≤ β` from a global quadratic bound `⟪v, A v⟫ ≤ β * ‖v‖ ^ 2`. -/
theorem maxEigenvalue_le_of_forall {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {β : ℝ}
    (hβ : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, A.toEuclideanLin v⟫_ℝ ≤ β * ‖v‖ ^ 2) :
    maxEigenvalue A ≤ β := by
  obtain ⟨u₀, hu₀_norm, hquad⟩ :=
    exists_unit_inner_toEuclideanLin_eq_eigenvalues₀ hA ⟨0, by simpa using NeZero.pos n⟩
  have hle := hβ u₀
  rw [hquad, hu₀_norm, one_pow, mul_one] at hle
  rwa [maxEigenvalue_eq hA]

/-- Lower bound `μ ≤ minEigenvalue A` from a global quadratic bound `μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫`. -/
theorem le_minEigenvalue_of_forall {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {μ : ℝ}
    (hμ : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    μ ≤ minEigenvalue A := by
  obtain ⟨uLast, hu_norm, hquad⟩ := exists_unit_inner_toEuclideanLin_eq_eigenvalues₀ hA
    ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hle := hμ uLast
  rw [hquad, hu_norm, one_pow, mul_one] at hle
  rwa [minEigenvalue_eq hA]

/-- Weyl's eigenvalue perturbation theorem for real symmetric `n × n` matrices: for every ordered
eigenvalue index `j`, `|λ_j(A) - λ_j(A + Δ)| ≤ ‖Δ‖` in the spectral operator norm. -/
theorem weyl_eigenvalue_perturbation {n : ℕ} {A Δ : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hΔ : Δ.IsHermitian) (j : Fin (Fintype.card (Fin n))) :
    |hA.eigenvalues₀ j - (hA.add hΔ).eigenvalues₀ j| ≤ ‖Δ‖ := by
  have h := hA.abs_eigenvalues₀_sub_le_norm (hA.add hΔ) j
  simpa [sub_add_cancel_left, norm_neg] using h

/-- Weyl's inequality specialized to `minEigenvalue`:
`|minEigenvalue A - minEigenvalue B| ≤ ‖A - B‖` in the spectral operator norm. -/
theorem abs_minEigenvalue_sub_le_opNorm {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |minEigenvalue A - minEigenvalue B| ≤ ‖A - B‖ := by
  rw [minEigenvalue_eq hA, minEigenvalue_eq hB]
  exact hA.abs_eigenvalues₀_sub_le_norm hB _

/-- Spectral operator-norm bound for real symmetric matrices: `‖M‖ ≤ c` whenever
`|⟪v, M v⟫| ≤ c * ‖v‖ ^ 2` for all `v`. -/
theorem opNorm_le_of_abs_quad {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), |⟪v, M.toEuclideanLin v⟫_ℝ| ≤ c * ‖v‖ ^ 2) :
    ‖M‖ ≤ c := by
  have hmax : maxEigenvalue M ≤ c :=
    maxEigenvalue_le_of_forall hM fun w ↦ (abs_le.mp (hbound w)).2
  have hneg : -c ≤ minEigenvalue M :=
    le_minEigenvalue_of_forall hM fun w ↦ by nlinarith [abs_le.mp (hbound w)]
  rw [hM.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc]
  intro i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k : Fin (Fintype.card (Fin n)) := e.symm i
  have hik : hM.eigenvalues i = hM.eigenvalues₀ k := by
    rw [← hM.eigenvalues_apply_equivOfCardEq k]
    congr 1
    exact (e.apply_symm_apply i).symm
  have h_low : minEigenvalue M ≤ hM.eigenvalues₀ k := by
    rw [minEigenvalue_eq hM]
    refine hM.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    dsimp
    have hklt : (k : ℕ) < n := by simpa only [Fintype.card_fin] using k.isLt
    omega
  have h_up : hM.eigenvalues₀ k ≤ maxEigenvalue M := by
    rw [maxEigenvalue_eq hM]
    exact hM.eigenvalues₀_antitone (Fin.zero_le k)
  rw [hik, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BasicDefs

/-! ### 2. AMOO and `ε`-AAMOO structural quantities and algorithms -/

section StructuralDefs

variable {m n : ℕ}

/-- Alignment condition for multi-objective optimization: `xStar` simultaneously minimizes every
component objective `f i` on `ℝ^n`. -/
def IsCommonMinimizer (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin m, IsMinOn (f i) Set.univ xStar

lemma isCommonMinimizer_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCommonMinimizer f xStar = ∀ i : Fin m, IsMinOn (f i) Set.univ xStar := rfl

@[simp, grind =]
theorem isCommonMinimizer_iff (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCommonMinimizer f xStar ↔ ∀ i : Fin m, IsMinOn (f i) Set.univ xStar := Iff.rfl

/-- Pointwise optimal weighted curvature `sup_{w ∈ Δ_m} λ_min(∑ i, w i • ∇² f_i(x))` at `x`. -/
noncomputable def pointMaxMinEigenvalue [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup { μ : ℝ | ∃ w : Fin m → ℝ, ProbabilityTheory.IsProbDist w ∧
    μ ≤ minEigenvalue (∑ i : Fin m, w i • Optimization.hessianMat (f i) x) }

lemma pointMaxMinEigenvalue_def [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pointMaxMinEigenvalue f x =
      sSup { μ : ℝ | ∃ w : Fin m → ℝ, ProbabilityTheory.IsProbDist w ∧
        μ ≤ minEigenvalue (∑ i : Fin m, w i • Optimization.hessianMat (f i) x) } := rfl

/-- Global adaptive strong convexity parameter `μ_G = inf_{x ∈ ℝ^n} pointMaxMinEigenvalue f x`. -/
noncomputable def globalAdaptiveStrongConvex [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (Set.range (pointMaxMinEigenvalue f))

lemma globalAdaptiveStrongConvex_def [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    globalAdaptiveStrongConvex f = sInf (Set.range (pointMaxMinEigenvalue f)) := rfl

/-- Local strong convexity parameter `μ_L = pointMaxMinEigenvalue f xStar` at a common minimizer
`xStar`. -/
noncomputable def localStrongConvex [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pointMaxMinEigenvalue f xStar

lemma localStrongConvex_def [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    localStrongConvex f xStar = pointMaxMinEigenvalue f xStar := rfl

@[simp, grind =]
theorem localStrongConvex_eq_pointMaxMinEigenvalue [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    localStrongConvex f xStar = pointMaxMinEigenvalue f xStar := rfl

/-- Set `𝒞_ε` of `ε`-approximate solutions: points `x` within function-value gap `ε` of the
global minimum of every objective `f i`. -/
def epsApproxSolutionSet (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { x | ∀ i : Fin m, ∃ xStarI : EuclideanSpace ℝ (Fin n),
    IsMinOn (f i) Set.univ xStarI ∧ f i x - f i xStarI ≤ ε }

lemma epsApproxSolutionSet_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    epsApproxSolutionSet f ε = { x | ∀ i : Fin m, ∃ xStarI : EuclideanSpace ℝ (Fin n),
      IsMinOn (f i) Set.univ xStarI ∧ f i x - f i xStarI ≤ ε } := rfl

@[simp, grind =]
theorem mem_epsApproxSolutionSet {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ epsApproxSolutionSet f ε ↔ ∀ i : Fin m, ∃ xStarI : EuclideanSpace ℝ (Fin n),
      IsMinOn (f i) Set.univ xStarI ∧ f i x - f i xStarI ≤ ε := Iff.rfl

/-- `ε`-local strong convexity parameter `μ_L^ε = sup_{x ∈ 𝒞_ε} pointMaxMinEigenvalue f x`. -/
noncomputable def epsLocalStrongConvex [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) : ℝ :=
  sSup (pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε)

lemma epsLocalStrongConvex_def [NeZero n]
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    epsLocalStrongConvex f ε = sSup (pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε) := rfl

/-- Single weighted gradient-descent step `x⁺ = x - η • ∇ f_w(x)`. -/
noncomputable def weightedGDStep (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - η • gradient (weightedObjective f w) x

lemma weightedGDStep_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedGDStep f η w x = x - η • gradient (weightedObjective f w) x := rfl

@[simp, grind =]
theorem weightedGDStep_apply (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedGDStep f η w x = x - η • gradient (weightedObjective f w) x := rfl

/-- Curvature-aligned weight optimality condition (`CAMOO`) at iterate `x` over the restricted
simplex `Δ_{m, wmin}`. -/
def IsCamooWeight [NeZero n] (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (wmin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) : Prop :=
  w ∈ InMinWeightSimplex m wmin ∧
    IsMaxOn (fun u ↦ minEigenvalue (∑ i : Fin m, u i • Optimization.hessianMat (f i) x))
      (InMinWeightSimplex m wmin) w

lemma isCamooWeight_def [NeZero n] (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (wmin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    IsCamooWeight f wmin x w = (w ∈ InMinWeightSimplex m wmin ∧
      IsMaxOn (fun u ↦ minEigenvalue (∑ i : Fin m, u i • Optimization.hessianMat (f i) x))
        (InMinWeightSimplex m wmin) w) := rfl

@[simp, grind =]
theorem isCamooWeight_iff [NeZero n] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {wmin : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ} :
    IsCamooWeight f wmin x w ↔ w ∈ InMinWeightSimplex m wmin ∧
      IsMaxOn (fun u ↦ minEigenvalue (∑ i : Fin m, u i • Optimization.hessianMat (f i) x))
        (InMinWeightSimplex m wmin) w := Iff.rfl

/-- Reference-point `PAMOO` quadratic dual objective
`2 * (f_w(x) - f_w(xRef)) - ‖∇ f_w(x)‖^2`. -/
noncomputable def pamooObj (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xRef x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) : ℝ :=
  2 * (weightedObjective f w x - weightedObjective f w xRef) -
    ‖gradient (weightedObjective f w) x‖ ^ 2

lemma pamooObj_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xRef x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    pamooObj f xRef x w =
      2 * (weightedObjective f w x - weightedObjective f w xRef) -
        ‖gradient (weightedObjective f w) x‖ ^ 2 := rfl

@[simp, grind =]
theorem pamooObj_apply (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xRef x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    pamooObj f xRef x w =
      2 * (weightedObjective f w x - weightedObjective f w xRef) -
        ‖gradient (weightedObjective f w) x‖ ^ 2 := rfl

/-- Nonnegative maximizer condition for reference-point `PAMOO` at iterate `x` relative to
`xRef`. -/
def IsPamooWeight (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xRef x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ w i) ∧
    IsMaxOn (pamooObj f xRef x) { u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i } w

lemma isPamooWeight_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xRef x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    IsPamooWeight f xRef x w = ((∀ i : Fin m, 0 ≤ w i) ∧
      IsMaxOn (pamooObj f xRef x) { u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i } w) := rfl

@[simp, grind =]
theorem isPamooWeight_iff {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xRef x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ} :
    IsPamooWeight f xRef x w ↔ (∀ i : Fin m, 0 ≤ w i) ∧
      IsMaxOn (pamooObj f xRef x) { u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i } w := Iff.rfl

/-- Per-objective-minimum `PAMOO` quadratic dual objective using individual minimizers
`xStar i` for each component `f i`. -/
noncomputable def pamooIndivObj (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (w : Fin m → ℝ) : ℝ :=
  2 * (∑ i : Fin m, w i * (f i x - f i (xStar i))) -
    ‖gradient (weightedObjective f w) x‖ ^ 2

lemma pamooIndivObj_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (w : Fin m → ℝ) :
    pamooIndivObj f xStar x w =
      2 * (∑ i : Fin m, w i * (f i x - f i (xStar i))) -
        ‖gradient (weightedObjective f w) x‖ ^ 2 := rfl

@[simp, grind =]
theorem pamooIndivObj_apply (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (w : Fin m → ℝ) :
    pamooIndivObj f xStar x w =
      2 * (∑ i : Fin m, w i * (f i x - f i (xStar i))) -
        ‖gradient (weightedObjective f w) x‖ ^ 2 := rfl

/-- Nonnegative maximizer condition for per-objective-minimum `PAMOO` weights. -/
def IsPamooIndivWeight (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (w : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ w i) ∧
    IsMaxOn (pamooIndivObj f xStar x) { u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i } w

lemma isPamooIndivWeight_def (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (w : Fin m → ℝ) :
    IsPamooIndivWeight f xStar x w = ((∀ i : Fin m, 0 ≤ w i) ∧
      IsMaxOn (pamooIndivObj f xStar x) { u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i } w) := rfl

@[simp, grind =]
theorem isPamooIndivWeight_iff {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : Fin m → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {w : Fin m → ℝ} :
    IsPamooIndivWeight f xStar x w ↔ (∀ i : Fin m, 0 ≤ w i) ∧
      IsMaxOn (pamooIndivObj f xStar x) { u : Fin m → ℝ | ∀ i : Fin m, 0 ≤ u i } w := Iff.rfl

end StructuralDefs

end Papers.arxiv_2502_14096
