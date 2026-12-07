module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kehan Long, Jorge Cortés, Nikolay Atanasov,
   "Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov
   Functions", arXiv:2505.10947 (v4), https://arxiv.org/abs/2505.10947. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Core Definitions for Generalized Lyapunov Stability Certification

Shared definitions and foundational API for the formalization of *Certifying Stability of
Reinforcement Learning Policies using Generalized Lyapunov Functions* (`arXiv:2505.10947v4`),
built on canonical `Mathlib` and `PaperLib` carriers:

- Closed-loop discrete-time map `closedLoopMap`.
- Classical Lyapunov function predicate `IsLyapunovFunction` and generalized $M$-step Lyapunov
  function predicate `IsGeneralizedLyapunovFunction` (with state-dependent non-negative weights).
- Local and global discrete-time exponential stability predicates
  `IsDiscreteExponentiallyStableIn`, `IsDiscreteGloballyExponentiallyStableIn`, and
  `IsDiscreteGloballyExponentiallyStable`, together with their equivalence to
  `Matrix.IsSchurStable` for linear systems (both on `Fin n → ℝ` and on
  `EuclideanSpace ℝ (Fin n)`).
- Sublevel set `sublevelSet` and generalized multi-step residual `generalizedResidual` (while
  reusing `Dynamics.discreteBasin` from `PaperLib.Dynamics.MonotoneMap.OrthantOrder` for the
  region of attraction).
- Normalized constant weights `normalizedWeights`, tail-sum weights `classicalLyapunovWeight`,
  and the general finite-horizon telescoping identity `sum_classicalLyapunovWeight_sub`.

## Main declarations

- `Papers.arxiv_2505_10947.closedLoopMap`
- `Papers.arxiv_2505_10947.IsLyapunovFunction`
- `Papers.arxiv_2505_10947.IsGeneralizedLyapunovFunction`
- `Papers.arxiv_2505_10947.IsDiscreteExponentiallyStableIn`
- `Papers.arxiv_2505_10947.IsDiscreteGloballyExponentiallyStableIn`
- `Papers.arxiv_2505_10947.IsDiscreteGloballyExponentiallyStable`
- `Papers.arxiv_2505_10947.sublevelSet`
- `Papers.arxiv_2505_10947.generalizedResidual`
- `Papers.arxiv_2505_10947.normalizedWeights`
- `Papers.arxiv_2505_10947.classicalLyapunovWeight`
- `Papers.arxiv_2505_10947.sum_classicalLyapunovWeight_sub`
- `Papers.arxiv_2505_10947.isDiscreteGloballyExponentiallyStable_mulVec_iff_isSchurStable`
- `Papers.arxiv_2505_10947.isDiscreteGloballyExponentiallyStable_euclidean_iff_isSchurStable`

## Source correspondence

Compiled source `main.tex` (`arXiv:2505.10947v4`):
- Eq. (3): `closedLoopMap`.
- Definition 2.1 (Eqs. (4a)–(4b)): `IsLyapunovFunction`.
- Definition 4.1 (Eqs. (8)–(9)): `IsGeneralizedLyapunovFunction`.
- Definition 6.1: canonical `Dynamics.discreteBasin`
  (`PaperLib.Dynamics.MonotoneMap.OrthantOrder`).
- Eqs. (14), (18): `sublevelSet`, `generalizedResidual`.
- Appendix B: `normalizedWeights`, `classicalLyapunovWeight`, `sum_classicalLyapunovWeight_sub`.
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology

/-! ### Closed-loop discrete-time dynamics -/

section ClosedLoop

variable {E U : Type*}

/-- The closed-loop map $x \mapsto f(x, \pi(x))$ associated to discrete-time dynamics
$f : E \to U \to E$ and feedback policy $\pi : E \to U$. -/
def closedLoopMap (f : E → U → E) (π : E → U) (x : E) : E :=
  f x (π x)

/-- Definitional unfolding of `closedLoopMap`. -/
theorem closedLoopMap_def (f : E → U → E) (π : E → U) :
    closedLoopMap f π = fun x ↦ f x (π x) := by rfl

@[simp]
theorem closedLoopMap_apply (f : E → U → E) (π : E → U) (x : E) :
    closedLoopMap f π x = f x (π x) := by rfl

/-- The origin is a fixed point of `closedLoopMap f π` when `π 0 = 0` and `f 0 0 = 0`. -/
theorem closedLoopMap_zero [Zero E] [Zero U] {f : E → U → E} {π : E → U}
    (hπ : π 0 = 0) (hf : f 0 0 = 0) : closedLoopMap f π 0 = 0 := by
  simp [hπ, hf]

/-- Forward iterates of a map fixing `0` fix `0`. -/
theorem iterate_zero_of_map_zero [Zero E] {g : E → E} (hg : g 0 = 0) (k : ℕ) :
    g^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hg]

/-- If `g` maps `X` into `X`, then so does every iterate `g^[k]`. -/
theorem mapsTo_iterate_of_mapsTo {g : E → E} {X : Set E} (hX : Set.MapsTo g X X) (k : ℕ) :
    Set.MapsTo (g^[k]) X X :=
  hX.iterate k

end ClosedLoop

/-! ### Classical and generalized Lyapunov functions -/

section LyapunovDefs

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- A continuous function $V : E \to \mathbb{R}$ is a **classical Lyapunov function** on
$X \subseteq E$ for the closed-loop map $g : E \to E$ if $V(0) = 0$, $V(x) > 0$ for all
$x \in X \setminus \{0\}$, and $V(g(x)) < V(x)$ for all $x \in X \setminus \{0\}$. -/
def IsLyapunovFunction (g : E → E) (X : Set E) (V : E → ℝ) : Prop :=
  ContinuousOn V X ∧
    V 0 = 0 ∧
    (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
    (∀ x ∈ X, x ≠ 0 → V (g x) < V x)

/-- Definitional unfolding of `IsLyapunovFunction`. -/
theorem isLyapunovFunction_def (g : E → E) (X : Set E) (V : E → ℝ) :
    IsLyapunovFunction g X V =
      (ContinuousOn V X ∧ V 0 = 0 ∧ (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ X, x ≠ 0 → V (g x) < V x)) := by rfl

@[simp]
theorem isLyapunovFunction_iff {g : E → E} {X : Set E} {V : E → ℝ} :
    IsLyapunovFunction g X V ↔
      ContinuousOn V X ∧ V 0 = 0 ∧ (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ X, x ≠ 0 → V (g x) < V x) := by exact Iff.rfl

/-- A classical Lyapunov function is nonnegative on its domain `X`. -/
theorem IsLyapunovFunction.nonneg {g : E → E} {X : Set E} {V : E → ℝ}
    (hV : IsLyapunovFunction g X V) {x : E} (hx : x ∈ X) : 0 ≤ V x := by
  by_cases h0 : x = 0
  · subst h0; exact le_of_eq hV.2.1.symm
  · exact le_of_lt (hV.2.2.1 x hx h0)

/-- A continuous function $V : E \to \mathbb{R}$ is a **generalized $M$-step Lyapunov function**
on $X \subseteq E$ for $g : E \to E$ with state-dependent non-negative weights
$\sigma : E \to \mathrm{Fin}\,M \to \mathbb{R}$ if $M > 0$, $V(0) = 0$, $V(x) > 0$ on
$X \setminus \{0\}$, $\sum_{i=0}^{M-1} \sigma(x)_i \ge M$ on $X$, and
$\frac{1}{M}\sum_{i=0}^{M-1} \sigma(x)_i V(g^{i+1}(x)) < V(x)$ for all $x \in X \setminus \{0\}$. -/
def IsGeneralizedLyapunovFunction (g : E → E) (X : Set E) (M : ℕ)
    (σ : E → Fin M → ℝ) (V : E → ℝ) : Prop :=
  0 < M ∧
    ContinuousOn V X ∧
    V 0 = 0 ∧
    (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
    (∀ x ∈ X, ∀ i : Fin M, 0 ≤ σ x i) ∧
    (∀ x ∈ X, (M : ℝ) ≤ ∑ i : Fin M, σ x i) ∧
    (∀ x ∈ X, x ≠ 0 →
      (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) < V x)

/-- Definitional unfolding of `IsGeneralizedLyapunovFunction`. -/
theorem isGeneralizedLyapunovFunction_def (g : E → E) (X : Set E) (M : ℕ)
    (σ : E → Fin M → ℝ) (V : E → ℝ) :
    IsGeneralizedLyapunovFunction g X M σ V =
      (0 < M ∧ ContinuousOn V X ∧ V 0 = 0 ∧
        (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ X, ∀ i : Fin M, 0 ≤ σ x i) ∧
        (∀ x ∈ X, (M : ℝ) ≤ ∑ i : Fin M, σ x i) ∧
        (∀ x ∈ X, x ≠ 0 →
          (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) < V x)) := by rfl

@[simp]
theorem isGeneralizedLyapunovFunction_iff {g : E → E} {X : Set E} {M : ℕ}
    {σ : E → Fin M → ℝ} {V : E → ℝ} :
    IsGeneralizedLyapunovFunction g X M σ V ↔
      0 < M ∧ ContinuousOn V X ∧ V 0 = 0 ∧
        (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ X, ∀ i : Fin M, 0 ≤ σ x i) ∧
        (∀ x ∈ X, (M : ℝ) ≤ ∑ i : Fin M, σ x i) ∧
        (∀ x ∈ X, x ≠ 0 →
          (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) < V x) := by exact Iff.rfl

/-- A generalized Lyapunov function is nonnegative on its domain `X`. -/
theorem IsGeneralizedLyapunovFunction.nonneg {g : E → E} {X : Set E} {M : ℕ}
    {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hV : IsGeneralizedLyapunovFunction g X M σ V) {x : E} (hx : x ∈ X) : 0 ≤ V x := by
  by_cases h0 : x = 0
  · subst h0; exact le_of_eq hV.2.2.1.symm
  · exact le_of_lt (hV.2.2.2.1 x hx h0)

/-- Classical Lyapunov functions are exactly generalized Lyapunov functions with horizon `M = 1`
and unit weight `σ = 1`. -/
theorem isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one
    (g : E → E) (X : Set E) (V : E → ℝ) :
    IsLyapunovFunction g X V ↔
      IsGeneralizedLyapunovFunction g X 1 (fun _ _ ↦ (1 : ℝ)) V := by
  simp [IsLyapunovFunction, IsGeneralizedLyapunovFunction]

end LyapunovDefs

/-! ### Generalized residual and sublevel sets -/

section ResidualAndSublevel

variable {E : Type*}

/-- Generalized multi-step Lyapunov residual
$F(x) = \frac{1}{M}\sum_{i=0}^{M-1} \sigma(x)_i V(g^{i+1}(x)) - (1 - \bar{\alpha}) V(x)$. -/
noncomputable def generalizedResidual (g : E → E) (M : ℕ) (σ : E → Fin M → ℝ) (V : E → ℝ)
    (αbar : ℝ) (x : E) : ℝ :=
  (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) - (1 - αbar) * V x

/-- Definitional unfolding of `generalizedResidual`. -/
theorem generalizedResidual_def (g : E → E) (M : ℕ) (σ : E → Fin M → ℝ) (V : E → ℝ)
    (αbar : ℝ) :
    generalizedResidual g M σ V αbar =
      fun x ↦ (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) - (1 - αbar) * V x := by rfl

@[simp]
theorem generalizedResidual_apply (g : E → E) (M : ℕ) (σ : E → Fin M → ℝ) (V : E → ℝ)
    (αbar : ℝ) (x : E) :
    generalizedResidual g M σ V αbar x =
      (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) - (1 - αbar) * V x := by rfl

/-- The closed sublevel set $\mathcal{S} = \{x \in E \mid V(x) \le \rho\}$. -/
def sublevelSet (V : E → ℝ) (ρ : ℝ) : Set E :=
  {x : E | V x ≤ ρ}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def (V : E → ℝ) (ρ : ℝ) :
    sublevelSet V ρ = {x : E | V x ≤ ρ} := by rfl

@[simp]
theorem mem_sublevelSet_iff {V : E → ℝ} {ρ : ℝ} {x : E} :
    x ∈ sublevelSet V ρ ↔ V x ≤ ρ := by exact Iff.rfl

end ResidualAndSublevel

/-! ### Constant-weight normalization and tail-sum telescoping weights -/

section WeightAlgebra

/-- Normalize non-negative constant weights $\sigma_1, \dots, \sigma_M$ with
$\sum_{i=1}^M \sigma_i \ge M$ to $\tilde{\sigma}_i = \frac{M}{\sum_j \sigma_j} \sigma_i$, so that
$\sum_{i=1}^M \tilde{\sigma}_i = M$. -/
noncomputable def normalizedWeights (M : ℕ) (σ : Fin M → ℝ) (i : Fin M) : ℝ :=
  ((M : ℝ) / ∑ j : Fin M, σ j) * σ i

/-- Definitional unfolding of `normalizedWeights`. -/
theorem normalizedWeights_def (M : ℕ) (σ : Fin M → ℝ) :
    normalizedWeights M σ = fun i ↦ ((M : ℝ) / ∑ j : Fin M, σ j) * σ i := by rfl

@[simp]
theorem normalizedWeights_apply (M : ℕ) (σ : Fin M → ℝ) (i : Fin M) :
    normalizedWeights M σ i = ((M : ℝ) / ∑ j : Fin M, σ j) * σ i := by rfl

/-- Normalized weights are non-negative when `0 < M`, `0 ≤ σ i`, and `M ≤ ∑ j, σ j`. -/
theorem normalizedWeights_nonneg {M : ℕ} {σ : Fin M → ℝ}
    (hM : 0 < M) (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_sum : (M : ℝ) ≤ ∑ j, σ j) (i : Fin M) :
    0 ≤ normalizedWeights M σ i := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hSpos : 0 < ∑ j, σ j := lt_of_lt_of_le hMpos hσ_sum
  exact mul_nonneg (div_nonneg hMpos.le hSpos.le) (hσ_nn i)

/-- The sum of normalized weights equals `M` whenever `0 < M` and `M ≤ ∑ j, σ j`. -/
theorem sum_normalizedWeights {M : ℕ} {σ : Fin M → ℝ}
    (hM : 0 < M) (hσ_sum : (M : ℝ) ≤ ∑ j, σ j) :
    ∑ i : Fin M, normalizedWeights M σ i = (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hSne : ∑ j : Fin M, σ j ≠ 0 := (lt_of_lt_of_le hMpos hσ_sum).ne'
  simp only [normalizedWeights_apply, ← Finset.mul_sum]
  exact div_mul_cancel₀ (M : ℝ) hSne

/-- Tail-sum weights $a_j = \frac{1}{M}\sum_{i=j}^{M-1} \sigma_i$ (corresponding to
$\frac{1}{M}\sum_{i=j+1}^M \sigma_i$ in 1-indexed notation) used in the explicit construction of
a classical Lyapunov function from a constant-weight generalized Lyapunov function. -/
noncomputable def classicalLyapunovWeight (M : ℕ) (σ : Fin M → ℝ) (j : Fin M) : ℝ :=
  (∑ i : Fin M with j ≤ i, σ i) / (M : ℝ)

/-- Definitional unfolding of `classicalLyapunovWeight`. -/
theorem classicalLyapunovWeight_def (M : ℕ) (σ : Fin M → ℝ) :
    classicalLyapunovWeight M σ = fun j ↦ (∑ i : Fin M with j ≤ i, σ i) / (M : ℝ) := by rfl

@[simp]
theorem classicalLyapunovWeight_apply (M : ℕ) (σ : Fin M → ℝ) (j : Fin M) :
    classicalLyapunovWeight M σ j = (∑ i : Fin M with j ≤ i, σ i) / (M : ℝ) := by rfl

/-- Each tail-sum weight `classicalLyapunovWeight M σ j` is non-negative when `σ` is
non-negative. -/
theorem classicalLyapunovWeight_nonneg {M : ℕ} {σ : Fin M → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (j : Fin M) : 0 ≤ classicalLyapunovWeight M σ j := by
  rw [classicalLyapunovWeight_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hσ i) (Nat.cast_nonneg M)

/-- The leading weight `a_0` equals `(∑ i, σ i) / M`. -/
theorem classicalLyapunovWeight_zero {M : ℕ} (hM : 0 < M) (σ : Fin M → ℝ) :
    classicalLyapunovWeight M σ ⟨0, hM⟩ = (∑ i : Fin M, σ i) / (M : ℝ) := by
  rw [classicalLyapunovWeight_apply]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp [Fin.le_def]

/-- When `∑ i, σ i = M` and `0 < M`, the leading weight `a_0` equals `1`. -/
theorem classicalLyapunovWeight_zero_eq_one {M : ℕ} (hM : 0 < M) {σ : Fin M → ℝ}
    (hsum : ∑ i : Fin M, σ i = (M : ℝ)) :
    classicalLyapunovWeight M σ ⟨0, hM⟩ = 1 := by
  rw [classicalLyapunovWeight_zero hM, hsum, div_self (Nat.cast_ne_zero.mpr hM.ne')]

/-- General telescoping identity for tail-sum weights: for any real sequence `v : ℕ → ℝ`,
`∑ j : Fin M, a_j * v (j + 1) - ∑ j : Fin M, a_j * v j`
equals `(∑ i : Fin M, σ i * v (i + 1)) / M - ((∑ i : Fin M, σ i) / M) * v 0`. -/
theorem sum_classicalLyapunovWeight_sub (M : ℕ) (σ : Fin M → ℝ) (v : ℕ → ℝ) :
    (∑ j : Fin M, classicalLyapunovWeight M σ j * v (j.1 + 1)) -
      (∑ j : Fin M, classicalLyapunovWeight M σ j * v j.1) =
    (∑ i : Fin M, σ i * v (i.1 + 1)) / (M : ℝ) -
      ((∑ i : Fin M, σ i) / (M : ℝ)) * v 0 := by
  rw [← Finset.sum_sub_distrib]
  have h1 :
      ∑ j : Fin M,
          (classicalLyapunovWeight M σ j * v (j.1 + 1) -
            classicalLyapunovWeight M σ j * v j.1) =
        (∑ j : Fin M, ∑ i : Fin M with j ≤ i, σ i * (v (j.1 + 1) - v j.1)) / (M : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, classicalLyapunovWeight_apply, div_mul_eq_mul_div, Finset.sum_mul]
  rw [h1]
  have hswap :
      ∑ j : Fin M, ∑ i : Fin M with j ≤ i, σ i * (v (j.1 + 1) - v j.1) =
        ∑ i : Fin M, ∑ j : Fin M with j ≤ i, σ i * (v (j.1 + 1) - v j.1) := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hinner :
      ∀ i : Fin M,
        (∑ j : Fin M with j ≤ i, σ i * (v (j.1 + 1) - v j.1)) =
          σ i * (v (i.1 + 1) - v 0) := by
    intro i
    rw [← Finset.mul_sum]
    congr 1
    have hbij :
        ∑ j : Fin M with j ≤ i, (v (j.1 + 1) - v j.1) =
          ∑ k ∈ Finset.range (i.1 + 1), (v (k + 1) - v k) := by
      refine Finset.sum_bij (fun (j : Fin M) _ ↦ j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        have hklt : k < i.1 + 1 := Finset.mem_range.mp hk
        refine ⟨⟨k, lt_of_le_of_lt (Nat.le_of_lt_succ hklt) i.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_of_lt_succ hklt
    rw [hbij, Finset.sum_range_sub v (i.1 + 1)]
  simp_rw [hinner, mul_sub]
  rw [Finset.sum_sub_distrib, sub_div, ← Finset.sum_mul, mul_div_right_comm]

end WeightAlgebra

/-! ### Discrete-time exponential stability and Schur-stability equivalence -/

section ExponentialStability

variable {E : Type*} [NormedAddCommGroup E]

/-- A point `xstar : E` is **discrete-time locally exponentially stable relative to `X`** under
`g : E → E` if there exist $\delta, C > 0$ and $\rho \in (0, 1)$ such that every $x \in X$ with
$\|x - x^\star\| < \delta$ satisfies $\|g^k(x) - x^\star\| \le C \rho^k \|x - x^\star\|$ for all
$k \in \mathbb{N}$. -/
def IsDiscreteExponentiallyStableIn (g : E → E) (X : Set E) (xstar : E) : Prop :=
  ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ x ∈ X, ‖x - xstar‖ < δ → ∀ k : ℕ, ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖

/-- Definitional unfolding of `IsDiscreteExponentiallyStableIn`. -/
theorem isDiscreteExponentiallyStableIn_def (g : E → E) (X : Set E) (xstar : E) :
    IsDiscreteExponentiallyStableIn g X xstar =
      (∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ x ∈ X, ‖x - xstar‖ < δ → ∀ k : ℕ,
          ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖) := by rfl

@[simp]
theorem isDiscreteExponentiallyStableIn_iff {g : E → E} {X : Set E} {xstar : E} :
    IsDiscreteExponentiallyStableIn g X xstar ↔
      ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ x ∈ X, ‖x - xstar‖ < δ → ∀ k : ℕ,
          ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖ := by exact Iff.rfl

/-- A point `xstar : E` is **discrete-time globally exponentially stable on `X`** under
`g : E → E` if there exist $C > 0$ and $\rho \in (0, 1)$ such that
$\|g^k(x) - x^\star\| \le C \rho^k \|x - x^\star\|$ for all $x \in X$ and $k \in \mathbb{N}$. -/
def IsDiscreteGloballyExponentiallyStableIn (g : E → E) (X : Set E) (xstar : E) : Prop :=
  ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ x ∈ X, ∀ k : ℕ, ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖

/-- Definitional unfolding of `IsDiscreteGloballyExponentiallyStableIn`. -/
theorem isDiscreteGloballyExponentiallyStableIn_def (g : E → E) (X : Set E) (xstar : E) :
    IsDiscreteGloballyExponentiallyStableIn g X xstar =
      (∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ x ∈ X, ∀ k : ℕ, ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖) := by rfl

@[simp]
theorem isDiscreteGloballyExponentiallyStableIn_iff {g : E → E} {X : Set E} {xstar : E} :
    IsDiscreteGloballyExponentiallyStableIn g X xstar ↔
      ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ x ∈ X, ∀ k : ℕ, ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖ := by exact Iff.rfl

/-- Global discrete-time exponential stability on the whole space `Set.univ`. -/
def IsDiscreteGloballyExponentiallyStable (g : E → E) (xstar : E) : Prop :=
  IsDiscreteGloballyExponentiallyStableIn g Set.univ xstar

/-- Definitional unfolding of `IsDiscreteGloballyExponentiallyStable`. -/
theorem isDiscreteGloballyExponentiallyStable_def (g : E → E) (xstar : E) :
    IsDiscreteGloballyExponentiallyStable g xstar =
      IsDiscreteGloballyExponentiallyStableIn g Set.univ xstar := by rfl

@[simp]
theorem isDiscreteGloballyExponentiallyStable_iff {g : E → E} {xstar : E} :
    IsDiscreteGloballyExponentiallyStable g xstar ↔
      ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ x : E, ∀ k : ℕ, ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖ := by
  simp [isDiscreteGloballyExponentiallyStable_def]

/-- Global exponential stability on `X` implies local exponential stability on `X`. -/
theorem IsDiscreteGloballyExponentiallyStableIn.isDiscreteExponentiallyStableIn
    {g : E → E} {X : Set E} {xstar : E}
    (h : IsDiscreteGloballyExponentiallyStableIn g X xstar) :
    IsDiscreteExponentiallyStableIn g X xstar := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := h
  exact ⟨1, zero_lt_one, C, hC, ρ, hρ, fun x hx _ k ↦ hbound x hx k⟩

/-- Local exponential stability relative to `X` implies local asymptotic stability relative to
`X`. -/
theorem IsDiscreteExponentiallyStableIn.isDiscreteLocallyAsymptoticallyStableIn
    {g : E → E} {X : Set E} {xstar : E}
    (h : IsDiscreteExponentiallyStableIn g X xstar) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn g X xstar := by
  obtain ⟨δ₀, hδ₀, C, hC, ρ, hρ, hbound⟩ := h
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ?_, δ₀, hδ₀, fun x hx hxn ↦ ?_⟩
  · refine ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC), fun x hx hxn k ↦ ?_⟩
    have hltδ : ‖x - xstar‖ < δ₀ := lt_of_lt_of_le hxn (min_le_left _ _)
    have hltε : ‖x - xstar‖ < ε / C := lt_of_lt_of_le hxn (min_le_right _ _)
    have hρk : ρ ^ k ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
    calc
      ‖g^[k] x - xstar‖ ≤ C * ρ ^ k * ‖x - xstar‖ := hbound x hx hltδ k
      _ ≤ C * 1 * ‖x - xstar‖ := by gcongr
      _ = C * ‖x - xstar‖ := by ring
      _ < C * (ε / C) := by gcongr
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hbound x hx hxn k) ?_
    have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
    have hlim : Tendsto (fun k : ℕ ↦ C * ρ ^ k * ‖x - xstar‖) atTop (𝓝 (C * 0 * ‖x - xstar‖)) :=
      (hpow.const_mul C).mul_const ‖x - xstar‖
    simpa using hlim

/-- Global exponential stability on `X` implies global asymptotic stability on `X`. -/
theorem IsDiscreteGloballyExponentiallyStableIn.isDiscreteGloballyAsymptoticallyStableIn
    {g : E → E} {X : Set E} {xstar : E}
    (h : IsDiscreteGloballyExponentiallyStableIn g X xstar) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn g X xstar := by
  have hloc := h.isDiscreteExponentiallyStableIn.isDiscreteLocallyAsymptoticallyStableIn
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := h
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨(Dynamics.isDiscreteLyapunovStableIn_iff_norm).mp hloc.isDiscreteLyapunovStableIn,
    fun x hx ↦ ?_⟩
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hbound x hx k) ?_
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
  have hlim : Tendsto (fun k : ℕ ↦ C * ρ ^ k * ‖x - xstar‖) atTop (𝓝 (C * 0 * ‖x - xstar‖)) :=
    (hpow.const_mul C).mul_const ‖x - xstar‖
  simpa using hlim

end ExponentialStability

/-! ### Linear systems: equivalence of Schur stability and global exponential stability -/

section LinearSchurBridge

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma iterate_mulVec_eq (A : Matrix n n ℝ) (k : ℕ) (x : n → ℝ) :
    (fun v : n → ℝ ↦ A *ᵥ v)^[k] x = (A ^ k) *ᵥ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, Matrix.mulVec_mulVec]

private lemma iterate_euclidean_mulVec_eq (A : Matrix n n ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ n) :
    (fun v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))^[k] x =
      WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, Matrix.mulVec_mulVec]

/-- For a linear discrete-time system on `EuclideanSpace ℝ n`, global exponential stability of
the origin is equivalent to `Matrix.IsSchurStable A`. -/
theorem isDiscreteGloballyExponentiallyStable_euclidean_iff_isSchurStable
    {A : Matrix n n ℝ} :
    IsDiscreteGloballyExponentiallyStable
        (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) 0 ↔
      A.IsSchurStable := by
  rw [isDiscreteGloballyExponentiallyStable_iff,
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
  constructor
  · rintro ⟨C, hC, ρ, hρ, hbound⟩
    refine ⟨C, hC, ρ, hρ, fun k x ↦ ?_⟩
    have h := hbound (WithLp.toLp 2 x) k
    simpa only [sub_zero, iterate_euclidean_mulVec_eq] using h
  · rintro ⟨M, hM, γ, hγ, hbound⟩
    refine ⟨M, hM, γ, hγ, fun x k ↦ ?_⟩
    simpa only [sub_zero, iterate_euclidean_mulVec_eq] using hbound k x.ofLp

/-- For a linear discrete-time system on `n → ℝ` (with the `ℓ∞` product norm), global
exponential stability of the origin is equivalent to `Matrix.IsSchurStable A`. -/
theorem isDiscreteGloballyExponentiallyStable_mulVec_iff_isSchurStable
    {A : Matrix n n ℝ} :
    IsDiscreteGloballyExponentiallyStable (fun x : n → ℝ ↦ A *ᵥ x) 0 ↔ A.IsSchurStable := by
  rw [← isDiscreteGloballyExponentiallyStable_euclidean_iff_isSchurStable,
    isDiscreteGloballyExponentiallyStable_iff, isDiscreteGloballyExponentiallyStable_iff]
  by_cases hne : Nonempty n
  · have hc : (0 : ℝ) < Real.sqrt (Fintype.card n) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hle_eucl : ∀ v : n → ℝ, ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := fun v ↦ by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 v) i
    have heucl_le : ∀ v : n → ℝ, ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card n) * ‖v‖ := by
      intro v
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ i : n, ‖v i‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by
        calc
          ∑ i : n, ‖v i‖ ^ 2 ≤ ∑ _i : n, ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              gcongr
              exact norm_le_pi_norm v i
          _ = (Fintype.card n : ℝ) * ‖v‖ ^ 2 := by simp
      calc
        Real.sqrt (∑ i : n, ‖v i‖ ^ 2)
            ≤ Real.sqrt ((Fintype.card n : ℝ) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (Fintype.card n) * Real.sqrt (‖v‖ ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg _) _
        _ = Real.sqrt (Fintype.card n) * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    constructor
    · rintro ⟨C, hC, ρ, hρ, hbound⟩
      refine ⟨Real.sqrt (Fintype.card n) * C, mul_pos hc hC, ρ, hρ, fun x k ↦ ?_⟩
      simp only [sub_zero, iterate_euclidean_mulVec_eq]
      have hb := hbound x.ofLp k
      simp only [sub_zero, iterate_mulVec_eq] at hb
      calc
        ‖WithLp.toLp 2 ((A ^ k) *ᵥ x.ofLp)‖
            ≤ Real.sqrt (Fintype.card n) * ‖(A ^ k) *ᵥ x.ofLp‖ := heucl_le _
        _ ≤ Real.sqrt (Fintype.card n) * (C * ρ ^ k * ‖x.ofLp‖) := by gcongr
        _ ≤ Real.sqrt (Fintype.card n) * (C * ρ ^ k * ‖x‖) := by
            have hCρ : 0 ≤ C * ρ ^ k := mul_nonneg hC.le (pow_nonneg hρ.1.le k)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hle_eucl x.ofLp) hCρ) hc.le
        _ = Real.sqrt (Fintype.card n) * C * ρ ^ k * ‖x‖ := by ring
    · rintro ⟨C, hC, ρ, hρ, hbound⟩
      refine ⟨C * Real.sqrt (Fintype.card n), mul_pos hC hc, ρ, hρ, fun x k ↦ ?_⟩
      simp only [sub_zero, iterate_mulVec_eq]
      have hb := hbound (WithLp.toLp 2 x) k
      simp only [sub_zero, iterate_euclidean_mulVec_eq] at hb
      calc
        ‖(A ^ k) *ᵥ x‖ ≤ ‖WithLp.toLp 2 ((A ^ k) *ᵥ x)‖ := hle_eucl _
        _ ≤ C * ρ ^ k * ‖WithLp.toLp 2 x‖ := hb
        _ ≤ C * ρ ^ k * (Real.sqrt (Fintype.card n) * ‖x‖) := by
            have hCρ : 0 ≤ C * ρ ^ k := mul_nonneg hC.le (pow_nonneg hρ.1.le k)
            exact mul_le_mul_of_nonneg_left (heucl_le x) hCρ
        _ = C * Real.sqrt (Fintype.card n) * ρ ^ k * ‖x‖ := by ring
  · have : IsEmpty n := not_nonempty_iff.mp hne
    constructor <;> intro _
    · exact ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun x k ↦ by
        rw [Subsingleton.elim ((fun v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ v.ofLp))^[k] x) 0,
          Subsingleton.elim x 0]; simp⟩
    · exact ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun x k ↦ by
        rw [Subsingleton.elim ((fun v : n → ℝ ↦ A *ᵥ v)^[k] x) 0, Subsingleton.elim x 0]; simp⟩

end LinearSchurBridge

end Papers.arxiv_2505_10947
