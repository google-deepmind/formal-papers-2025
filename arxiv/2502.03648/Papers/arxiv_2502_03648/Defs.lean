module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# Core Definitions for Cyclic DDEs with Time-Variable Delay

Phase spaces $\mathcal{C}_{\mathbb{K}}$, $\mathcal{C}_{\mathbb{K}}^1$, and
$\mathcal{C}_{\mathbb{K}, L_0}$, solution segments, unidirectional cyclic delay differential
equations with standing hypotheses `(H_1)`--`(H_5)`, the sign-change counting functional
$\mathrm{sc}$, the discrete Lyapunov functional $V^\pm$, and the regularity subsets
$\mathcal{R}_a$.

## Main declarations

- `KSet`, `PhaseSpace`, `extendByZero`, `IsC1Segment`, `segDeriv`, `c1Norm`, `IsLipSegment`:
  domain $\mathbb{K} = [-r, 0] \cup \{1, \dots, N\}$ and phase spaces.
- `coord`, `nextCoord`, `segment`: coordinate accessors and solution segments $x_t$.
- `CyclicDDE`, `CyclicDDE.IsContinuousC1`, `CyclicDDE.HasFeedback`, `CyclicDDE.IsValidDelay`,
  `CyclicDDE.IsLinearlyBounded`, `CyclicDDE.HasUniformLipIterates`, `IsSolOn`, `IsEntireSol`:
  unidirectional cyclic DDE systems and their solutions.
- `IsAltSeq`, `signChanges`, `vPlus`, `vMinus`, `lyapunovV`, `truncKSet`, `signChangesAt`,
  `lyapunovVAt`: sign-change count and discrete Lyapunov functional.
- `SZero`, `SEnd`, `SStar`, `SN`, `SMid`, `RegularSet`: regularity subsets $\mathcal{R}_a$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 1 (`\eqref{eq:x_unidir}`, `\ref{f-cont}`--`\ref{delay-prop}`): `CyclicDDE`,
    `CyclicDDE.IsContinuousC1`, `CyclicDDE.HasFeedback`, `CyclicDDE.IsValidDelay`.
  - Section 2.1 (`\eqref{eq:segments}`, `\eqref{N+1-notation}`): `KSet`, `PhaseSpace`,
    `IsC1Segment`, `c1Norm`, `segment`, `nextCoord`, `IsSolOn`, `IsEntireSol`.
  - Section 2.2 (`\eqref{def:sc}`): `signChanges`, `vPlus`, `vMinus`, `lyapunovV`,
    `signChangesAt`, `lyapunovVAt`, `SZero`, `SEnd`, `SStar`, `SN`, `SMid`, `RegularSet`.
  - Section 3.2 (`\ref{f-lin-bounded}`, `\ref{eta-iterates-Lip}`): `CyclicDDE.IsLinearlyBounded`,
    `CyclicDDE.HasUniformLipIterates`.
  - Section 4.2: `IsLipSegment`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

/-! ### Phase space $\mathbb{K}$, $\mathcal{C}_{\mathbb{K}}$, and $\mathcal{C}_{\mathbb{K}}^1$ -/

section PhaseSpace

/-- The domain $\mathbb{K} = [-r, 0] \cup \{1, \dots, N\} \subset \mathbb{R}$. -/
def KSet (r : ℝ) (N : ℕ) : Set ℝ :=
  Icc (-r) 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N

/-- Definitional unfolding of `KSet`. -/
lemma KSet_def (r : ℝ) (N : ℕ) :
    KSet r N = Icc (-r) 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N := rfl

/-- $\mathbb{K}$ is compact in $\mathbb{R}$. -/
theorem isCompact_KSet (r : ℝ) (N : ℕ) : IsCompact (KSet r N) :=
  isCompact_Icc.union ((Set.finite_Icc 1 N).image _).isCompact

/-- Compactness typeclass instance on the subtype `KSet r N`. -/
instance instCompactSpaceKSet (r : ℝ) (N : ℕ) : CompactSpace (KSet r N) :=
  isCompact_iff_compactSpace.mp (isCompact_KSet r N)

/-- The phase space $\mathcal{C}_{\mathbb{K}} = C(\mathbb{K}, \mathbb{R})$ with supremum norm. -/
abbrev PhaseSpace (r : ℝ) (N : ℕ) := C(KSet r N, ℝ)

/-- Every point of $[-r, 0]$ belongs to $\mathbb{K}$. -/
lemma mem_KSet_of_mem_Icc {r : ℝ} {N : ℕ} {s : ℝ} (hs : s ∈ Icc (-r) 0) :
    s ∈ KSet r N :=
  Or.inl hs

/-- Every integer $k \in \{1, \dots, N\}$ belongs to $\mathbb{K}$. -/
lemma mem_KSet_of_nat_mem_Icc {r : ℝ} {N k : ℕ} (hk : k ∈ Icc 1 N) :
    (k : ℝ) ∈ KSet r N :=
  Or.inr ⟨k, hk, rfl⟩

/-- Every point of $[a, 0]$ belongs to $\mathbb{K}$ when $-r \le a$. -/
lemma mem_KSet_of_mem_Icc_sub {r a : ℝ} {N : ℕ} (ha : -r ≤ a) {s : ℝ} (hs : s ∈ Icc a 0) :
    s ∈ KSet r N :=
  Or.inl ⟨ha.trans hs.1, hs.2⟩

/-- Positive natural numbers do not lie in $[-r, 0]$. -/
lemma not_mem_Icc_of_nat_pos {r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ∉ Icc (-r) 0 := by
  simp only [mem_Icc, not_and_or, not_le]
  right
  exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)

/-- Zero extension of $\varphi \in \mathcal{C}_{\mathbb{K}}$ from $\mathbb{K}$ to $\mathbb{R}$. -/
noncomputable def extendByZero (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (s : ℝ) : ℝ := by
  classical
  exact if h : s ∈ KSet r N then φ ⟨s, h⟩ else 0

/-- Evaluation of `extendByZero` on $\mathbb{K}$. -/
@[simp]
lemma extendByZero_of_mem {r : ℝ} {N : ℕ} (φ : PhaseSpace r N) {s : ℝ} (hs : s ∈ KSet r N) :
    extendByZero r N φ s = φ ⟨s, hs⟩ := by
  classical
  exact dite_eq_left hs

/-- Evaluation of `extendByZero` outside $\mathbb{K}$. -/
@[simp]
lemma extendByZero_of_not_mem {r : ℝ} {N : ℕ} (φ : PhaseSpace r N) {s : ℝ} (hs : s ∉ KSet r N) :
    extendByZero r N φ s = 0 := by
  classical
  exact dite_eq_right hs

/-- Evaluation of `extendByZero` on the zero element of $\mathcal{C}_{\mathbb{K}}$. -/
@[simp]
lemma extendByZero_zero (r : ℝ) (N : ℕ) (s : ℝ) :
    extendByZero r N 0 s = 0 := by
  by_cases hs : s ∈ KSet r N <;> simp [hs]

/-- `extendByZero` is linear in $\varphi$. -/
lemma extendByZero_sub {r : ℝ} {N : ℕ} (φ ψ : PhaseSpace r N) (s : ℝ) :
    extendByZero r N (φ - ψ) s = extendByZero r N φ s - extendByZero r N ψ s := by
  by_cases hs : s ∈ KSet r N <;> simp [hs]

/-- Pointwise bound on `extendByZero` by the supremum norm $\|\varphi\|$. -/
lemma abs_extendByZero_le_norm {r : ℝ} {N : ℕ} (φ : PhaseSpace r N) (s : ℝ) :
    |extendByZero r N φ s| ≤ ‖φ‖ := by
  by_cases hs : s ∈ KSet r N
  · rw [extendByZero_of_mem φ hs, ← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm φ ⟨s, hs⟩
  · rw [extendByZero_of_not_mem φ hs, abs_zero]
    exact norm_nonneg φ

/-- Membership in $\mathcal{C}_{\mathbb{K}}^1$: $\varphi|_{[-r, 0]}$ is $C^1$. -/
def IsC1Segment (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) : Prop :=
  ContDiffOn ℝ 1 (extendByZero r N φ) (Icc (-r) 0)

/-- Definitional unfolding of `IsC1Segment`. -/
lemma isC1Segment_def (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) :
    IsC1Segment r N φ ↔ ContDiffOn ℝ 1 (extendByZero r N φ) (Icc (-r) 0) := Iff.rfl

/-- Derivative $\dot\varphi(s)$ on $[-r, 0]$ (one-sided at endpoints $-r$ and $0$). -/
noncomputable def segDeriv (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (s : ℝ) : ℝ :=
  derivWithin (extendByZero r N φ) (Icc (-r) 0) s

/-- Definitional unfolding of `segDeriv`. -/
lemma segDeriv_def (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (s : ℝ) :
    segDeriv r N φ s = derivWithin (extendByZero r N φ) (Icc (-r) 0) s := rfl

/-- The $\mathcal{C}_{\mathbb{K}}^1$-norm $\|\varphi\|_1 = \|\varphi\| + \sup_{s \in [-r, 0]}
|\dot\varphi(s)|$. -/
noncomputable def c1Norm (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) : ℝ :=
  ‖φ‖ + sSup ((fun s ↦ |segDeriv r N φ s|) '' Icc (-r) 0)

/-- Definitional unfolding of `c1Norm`. -/
lemma c1Norm_def (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) :
    c1Norm r N φ = ‖φ‖ + sSup ((fun s ↦ |segDeriv r N φ s|) '' Icc (-r) 0) := rfl

/-- Membership in $\mathcal{C}_{\mathbb{K}, L_0}$: $\varphi|_{[-r, 0]}$ is $L_0$-Lipschitz. -/
def IsLipSegment (r : ℝ) (N : ℕ) (L₀ : ℝ) (φ : PhaseSpace r N) : Prop :=
  ∀ s₁ ∈ Icc (-r) 0, ∀ s₂ ∈ Icc (-r) 0,
    |extendByZero r N φ s₁ - extendByZero r N φ s₂| ≤ L₀ * |s₁ - s₂|

/-- Definitional unfolding of `IsLipSegment`. -/
lemma isLipSegment_def (r : ℝ) (N : ℕ) (L₀ : ℝ) (φ : PhaseSpace r N) :
    IsLipSegment r N L₀ φ ↔
      ∀ s₁ ∈ Icc (-r) 0, ∀ s₂ ∈ Icc (-r) 0,
        |extendByZero r N φ s₁ - extendByZero r N φ s₂| ≤ L₀ * |s₁ - s₂| := Iff.rfl

end PhaseSpace

/-! ### Solution segments and cyclic DDE systems -/

section CyclicSystem

/-- Safe natural-indexed coordinate accessor $x^i(t)$ for $0 \le i \le N$. -/
def coord (N : ℕ) (x : Fin (N + 1) → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if h : i ≤ N then x ⟨i, Nat.lt_succ_of_le h⟩ t else 0

/-- Definitional unfolding of `coord`. -/
lemma coord_def (N : ℕ) (x : Fin (N + 1) → ℝ → ℝ) (i : ℕ) (t : ℝ) :
    coord N x i t = if h : i ≤ N then x ⟨i, Nat.lt_succ_of_le h⟩ t else 0 := rfl

/-- Evaluation of `coord` on valid indices $i \le N$. -/
@[simp]
lemma coord_of_le {N i : ℕ} (x : Fin (N + 1) → ℝ → ℝ) (h : i ≤ N) (t : ℝ) :
    coord N x i t = x ⟨i, Nat.lt_succ_of_le h⟩ t :=
  dite_eq_left h

/-- Shifted coordinate $x^{i+1}(t)$ with cyclic wraparound $x^{N+1}(t) = x^0(\eta(t))$. -/
def nextCoord (N : ℕ) (η : ℝ → ℝ) (x : Fin (N + 1) → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  if i < N then coord N x (i + 1) t else coord N x 0 (η t)

/-- Definitional unfolding of `nextCoord`. -/
lemma nextCoord_def (N : ℕ) (η : ℝ → ℝ) (x : Fin (N + 1) → ℝ → ℝ) (i : ℕ) (t : ℝ) :
    nextCoord N η x i t = if i < N then coord N x (i + 1) t else coord N x 0 (η t) := rfl

/-- Evaluation of `nextCoord` for $i < N$. -/
@[simp]
lemma nextCoord_of_lt {N i : ℕ} (η : ℝ → ℝ) (x : Fin (N + 1) → ℝ → ℝ) (hi : i < N) (t : ℝ) :
    nextCoord N η x i t = coord N x (i + 1) t :=
  ite_eq_left hi

/-- Evaluation of `nextCoord` at $i = N$. -/
@[simp]
lemma nextCoord_last (N : ℕ) (η : ℝ → ℝ) (x : Fin (N + 1) → ℝ → ℝ) (t : ℝ) :
    nextCoord N η x N t = coord N x 0 (η t) :=
  ite_eq_right (lt_irrefl N)

/-- Continuity on $\mathbb{K}$ of the piecewise segment evaluation function. -/
lemma continuousOn_segment_aux {r : ℝ} (N : ℕ) (x : Fin (N + 1) → ℝ → ℝ) (t : ℝ)
    (hx : ContinuousOn (coord N x 0) (Icc (t - r) t)) :
    ContinuousOn (fun s : ℝ ↦ if s ≤ 0 then coord N x 0 (t + s) else coord N x ⌊s⌋₊ t)
      (KSet r N) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ if s ≤ 0 then coord N x 0 (t + s) else coord N x ⌊s⌋₊ t)
      (Icc (-r) 0) := by
    have hcomp : ContinuousOn (fun s : ℝ ↦ coord N x 0 (t + s)) (Icc (-r) 0) :=
      hx.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hcomp.congr fun s hs ↦ ite_eq_left hs.2
  have h2 : ContinuousOn (fun s : ℝ ↦ if s ≤ 0 then coord N x 0 (t + s) else coord N x ⌊s⌋₊ t)
      ((fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N) := by
    intro s hs
    rw [ContinuousWithinAt, (((Set.finite_Icc 1 N).image _).isDiscrete.nhdsWithin s hs)]
    exact tendsto_pure_nhds _ _
  exact (ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc
    ((Set.finite_Icc 1 N).image _).isClosed).mono Subset.rfl

/-- Solution segment $x_t \in \mathcal{C}_{\mathbb{K}}$ defined by $x_t(s) = x^0(t + s)$ for
$s \in [-r, 0]$ and $x_t(k) = x^k(t)$ for $k \in \{1, \dots, N\}$. -/
noncomputable def segment (r : ℝ) (N : ℕ) (x : Fin (N + 1) → ℝ → ℝ) (t : ℝ) :
    PhaseSpace r N := by
  classical
  exact if h : 0 < r ∧ ContinuousOn (coord N x 0) (Icc (t - r) t) then
    ⟨fun s ↦ if s.1 ≤ 0 then coord N x 0 (t + s.1) else coord N x ⌊s.1⌋₊ t,
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_segment_aux N x t h.2)⟩
  else
    0

/-- Evaluation of $x_t$ on $[-r, 0]$. -/
lemma segment_apply_Icc {r : ℝ} (hr : 0 < r) (N : ℕ) {x : Fin (N + 1) → ℝ → ℝ} {t : ℝ}
    (hx : ContinuousOn (coord N x 0) (Icc (t - r) t)) {s : ℝ} (hs : s ∈ Icc (-r) 0) :
    extendByZero r N (segment r N x t) s = coord N x 0 (t + s) := by
  classical
  have hcond : 0 < r ∧ ContinuousOn (coord N x 0) (Icc (t - r) t) := ⟨hr, hx⟩
  rw [extendByZero_of_mem _ (mem_KSet_of_mem_Icc hs), segment, dite_eq_left hcond]
  exact ite_eq_left hs.2

/-- Evaluation of $x_t$ at $k \in \{1, \dots, N\}$. -/
lemma segment_apply_nat {r : ℝ} (hr : 0 < r) (N : ℕ) {x : Fin (N + 1) → ℝ → ℝ} {t : ℝ}
    (hx : ContinuousOn (coord N x 0) (Icc (t - r) t)) {k : ℕ} (hk : k ∈ Icc 1 N) :
    extendByZero r N (segment r N x t) k = coord N x k t := by
  classical
  have hcond : 0 < r ∧ ContinuousOn (coord N x 0) (Icc (t - r) t) := ⟨hr, hx⟩
  rw [extendByZero_of_mem _ (mem_KSet_of_nat_mem_Icc hk), segment, dite_eq_left hcond]
  have hpos : ¬ ((k : ℝ) ≤ 0) :=
    not_le.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1))
  simp [hpos]

/-- Unidirectional cyclic system of delay differential equations with time-variable delay. -/
structure CyclicDDE (N : ℕ) where
  /-- Right-hand side nonlinearities $f^0, \dots, f^N(t, u, v)$. -/
  f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ
  /-- Delayed time function $\eta(t) = t - \tau(t)$. -/
  η : ℝ → ℝ
  /-- Feedback sign $\delta \in \{1, -1\}$. -/
  δ : ℝ
  /-- Upper bound $r > 0$ on the delay $\tau(t) = t - \eta(t)$. -/
  r : ℝ

/-- Time-variable delay $\tau(t) = t - \eta(t)$. -/
def CyclicDDE.delay {N : ℕ} (sys : CyclicDDE N) (t : ℝ) : ℝ :=
  t - sys.η t

/-- Definitional unfolding of `CyclicDDE.delay`. -/
lemma CyclicDDE.delay_def {N : ℕ} (sys : CyclicDDE N) (t : ℝ) :
    sys.delay t = t - sys.η t := rfl

/-- Hypothesis `(H_1)`: each $f^i$ is continuous in $t$ and $C^1$ in $(u, v)$. -/
def CyclicDDE.IsContinuousC1 {N : ℕ} (sys : CyclicDDE N) : Prop :=
  ∀ i : Fin (N + 1),
    Continuous (fun p : ℝ × ℝ × ℝ ↦ sys.f i p.1 p.2.1 p.2.2) ∧
    (∀ t u v : ℝ, DifferentiableAt ℝ (fun u' ↦ sys.f i t u' v) u) ∧
    (∀ t u v : ℝ, DifferentiableAt ℝ (fun v' ↦ sys.f i t u v') v) ∧
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun u' ↦ sys.f i p.1 u' p.2.2) p.2.1) ∧
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deriv (fun v' ↦ sys.f i p.1 p.2.1 v') p.2.2)

/-- Hypothesis `(H_2)`: cyclic feedback sign conditions on $f^0, \dots, f^N$ with
$\delta \in \{\pm 1\}$. -/
def CyclicDDE.HasFeedback {N : ℕ} (sys : CyclicDDE N) : Prop :=
  (sys.δ = 1 ∨ sys.δ = -1) ∧
  (∀ (i : Fin (N + 1)), i.val < N → ∀ t v : ℝ,
    (v ≠ 0 → 0 < v * sys.f i t 0 v) ∧ 0 < deriv (fun v' ↦ sys.f i t 0 v') 0) ∧
  (∀ t v : ℝ,
    (v ≠ 0 → 0 < sys.δ * v * sys.f (Fin.last N) t 0 v) ∧
    0 < sys.δ * deriv (fun v' ↦ sys.f (Fin.last N) t 0 v') 0)

/-- Hypothesis `(H_3)`: $\eta$ is continuous and strictly increasing with
$0 < t - \eta(t) \le r$. -/
def CyclicDDE.IsValidDelay {N : ℕ} (sys : CyclicDDE N) : Prop :=
  0 < sys.r ∧ Continuous sys.η ∧ StrictMono sys.η ∧
    ∀ t : ℝ, 0 < sys.delay t ∧ sys.delay t ≤ sys.r

/-- Hypothesis `(H_4)`: linear growth bound $|f^i(t, u, v)| \le C(|u| + |v|)$ on bounded sets. -/
def CyclicDDE.IsLinearlyBounded {N : ℕ} (sys : CyclicDDE N) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C > 0, ∀ (i : Fin (N + 1)) (t u v : ℝ),
    |u| ≤ M → |v| ≤ M → |sys.f i t u v| ≤ C * (|u| + |v|)

/-- Hypothesis `(H_5)`: uniform Lipschitz bound on all iterates $\eta^k$ ($k \in \mathbb{N}$). -/
def CyclicDDE.HasUniformLipIterates {N : ℕ} (sys : CyclicDDE N) : Prop :=
  ∃ L > 0, ∀ (k : ℕ) (t₁ t₂ : ℝ), |sys.η^[k] t₁ - sys.η^[k] t₂| ≤ L * |t₁ - t₂|

/-- Solution of `sys` on an interval $I \subseteq \mathbb{R}$. -/
structure IsSolOn {N : ℕ} (sys : CyclicDDE N) (I : Set ℝ) (x : Fin (N + 1) → ℝ → ℝ) : Prop where
  /-- The time domain $I$ is an interval. -/
  interval_ordConnected : I.OrdConnected
  /-- The interval $I$ has nonempty interior. -/
  interval_nonempty_interior : (interior I).Nonempty
  /-- $x^0$ is continuous on all history intervals $[t - r, t]$ for $t \in I$. -/
  continuousOn_coord0 : ContinuousOn (coord N x 0) {s : ℝ | ∃ t ∈ I, s ∈ Icc (t - sys.r) t}
  /-- Each coordinate $x^i$ is $C^1$ on $I$. -/
  contDiffOn_coord : ∀ i : Fin (N + 1), ContDiffOn ℝ 1 (x i) I
  /-- Each coordinate $x^i$ satisfies $\dot x^i(t) = f^i(t, x^i(t), x^{i+1}(t))$ on $I$. -/
  hasDerivWithinAt : ∀ (i : Fin (N + 1)) (t : ℝ), t ∈ I →
    HasDerivWithinAt (x i) (sys.f i t (x i t) (nextCoord N sys.η x i.val t)) I t

/-- Entire solution of `sys` on $\mathbb{R}$. -/
def IsEntireSol {N : ℕ} (sys : CyclicDDE N) (x : Fin (N + 1) → ℝ → ℝ) : Prop :=
  IsSolOn sys univ x

/-- Continuity of $x^0$ on $[t - r, t]$ extracted from `IsSolOn`. -/
lemma IsSolOn.continuousOn_Icc {N : ℕ} {sys : CyclicDDE N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSolOn sys I x) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (coord N x 0) (Icc (t - sys.r) t) :=
  hx.continuousOn_coord0.mono fun _ hs ↦ ⟨t, ht, hs⟩

end CyclicSystem

/-! ### Sign changes, Lyapunov functional $V$, and regularity sets $\mathcal{R}_a$ -/

section LyapunovFunctional

/-- Strict sign-alternating sequence $\theta_k < \theta_{k-1} < \dots < \theta_0$ in $A$. -/
def IsAltSeq (φ : ℝ → ℝ) (A : Set ℝ) (k : ℕ) (θ : Fin (k + 1) → ℝ) : Prop :=
  (∀ i : Fin (k + 1), θ i ∈ A) ∧
  (∀ i : Fin k, θ i.succ < θ i.castSucc) ∧
  (∀ i : Fin k, φ (θ i.succ) * φ (θ i.castSucc) < 0)

/-- Number of sign changes $\mathrm{sc}(\varphi, A) \in \mathbb{N} \cup \{\infty\}$ with
$\sup \emptyset = 0$. -/
noncomputable def signChanges (φ : ℝ → ℝ) (A : Set ℝ) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ (k : ℕ) (θ : Fin (k + 1) → ℝ), n = k ∧ IsAltSeq φ A k θ}

/-- Definitional unfolding of `signChanges`. -/
lemma signChanges_def (φ : ℝ → ℝ) (A : Set ℝ) :
    signChanges φ A =
      sSup {n : ℕ∞ | ∃ (k : ℕ) (θ : Fin (k + 1) → ℝ), n = k ∧ IsAltSeq φ A k θ} := rfl

/-- Even-rounded Lyapunov functional $V^+(\varphi, A)$ used when $\delta = 1$. -/
noncomputable def vPlus (n : ℕ∞) : ℕ∞ :=
  match n with
  | ⊤ => ⊤
  | (k : ℕ) => if Even k then (k : ℕ∞) else ((k + 1 : ℕ) : ℕ∞)

/-- Odd-rounded Lyapunov functional $V^-(\varphi, A)$ used when $\delta = -1$. -/
noncomputable def vMinus (n : ℕ∞) : ℕ∞ :=
  match n with
  | ⊤ => ⊤
  | (k : ℕ) => if Odd k then (k : ℕ∞) else ((k + 1 : ℕ) : ℕ∞)

/-- Discrete Lyapunov functional $V(\varphi, A)$ selected according to $\delta \in \{1, -1\}$. -/
noncomputable def lyapunovV (δ : ℝ) (φ : ℝ → ℝ) (A : Set ℝ) : ℕ∞ :=
  if δ = 1 then vPlus (signChanges φ A) else vMinus (signChanges φ A)

/-- Definitional unfolding of `lyapunovV`. -/
lemma lyapunovV_def (δ : ℝ) (φ : ℝ → ℝ) (A : Set ℝ) :
    lyapunovV δ φ A = if δ = 1 then vPlus (signChanges φ A) else vMinus (signChanges φ A) := rfl

/-- Truncated domain $[a, 0] \cup \{1, \dots, N\}$ for $a \in [-r, 0)$. -/
def truncKSet (a : ℝ) (N : ℕ) : Set ℝ :=
  Icc a 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N

/-- Definitional unfolding of `truncKSet`. -/
lemma truncKSet_def (a : ℝ) (N : ℕ) :
    truncKSet a N = Icc a 0 ∪ (fun k : ℕ ↦ (k : ℝ)) '' Icc 1 N := rfl

/-- Sign changes $\mathrm{sc}(\varphi, a) = \mathrm{sc}(\varphi, [a, 0] \cup \{1, \dots, N\})$. -/
noncomputable def signChangesAt (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (a : ℝ) : ℕ∞ :=
  signChanges (extendByZero r N φ) (truncKSet a N)

/-- Definitional unfolding of `signChangesAt`. -/
lemma signChangesAt_def (r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (a : ℝ) :
    signChangesAt r N φ a = signChanges (extendByZero r N φ) (truncKSet a N) := rfl

/-- Discrete Lyapunov functional $V(\varphi, a) = V(\varphi, [a, 0] \cup \{1, \dots, N\})$. -/
noncomputable def lyapunovVAt (δ r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (a : ℝ) : ℕ∞ :=
  lyapunovV δ (extendByZero r N φ) (truncKSet a N)

/-- Definitional unfolding of `lyapunovVAt`. -/
lemma lyapunovVAt_def (δ r : ℝ) (N : ℕ) (φ : PhaseSpace r N) (a : ℝ) :
    lyapunovVAt δ r N φ a = lyapunovV δ (extendByZero r N φ) (truncKSet a N) := rfl

/-- Regularity set $\mathcal{S}^0$ (incorporating $\delta$ when $N = 0$). -/
def SZero (δ r : ℝ) (N : ℕ) (a : ℝ) : Set (PhaseSpace r N) :=
  {φ | IsC1Segment r N φ ∧ (extendByZero r N φ 0 = 0 →
    0 < (if 1 ≤ N then (1 : ℝ) else δ) * segDeriv r N φ 0 *
      extendByZero r N φ (if 1 ≤ N then (1 : ℝ) else a))}

/-- Regularity set $\mathcal{S}_a$ at the delayed endpoint $a$. -/
def SEnd (δ r : ℝ) (N : ℕ) (a : ℝ) : Set (PhaseSpace r N) :=
  {φ | IsC1Segment r N φ ∧ (extendByZero r N φ a = 0 →
    δ * extendByZero r N φ (N : ℝ) * segDeriv r N φ a < 0)}

/-- Regularity set $\mathcal{S}^*_a$ requiring simple zeros on $[a, 0]$. -/
def SStar (r : ℝ) (N : ℕ) (a : ℝ) : Set (PhaseSpace r N) :=
  {φ | IsC1Segment r N φ ∧ ∀ s ∈ Icc a 0, extendByZero r N φ s = 0 → segDeriv r N φ s ≠ 0}

/-- Regularity set $\mathcal{S}^N_a$ at the $N$-th coordinate (active when $N \ge 1$). -/
def SN (δ r : ℝ) (N : ℕ) (a : ℝ) : Set (PhaseSpace r N) :=
  {φ | IsC1Segment r N φ ∧ (1 ≤ N → extendByZero r N φ (N : ℝ) = 0 →
    δ * extendByZero r N φ ((N - 1 : ℕ) : ℝ) * extendByZero r N φ a < 0)}

/-- Regularity set $\mathcal{S}^i$ at intermediate discrete coordinates $1 \le i \le N - 1$. -/
def SMid (r : ℝ) (N : ℕ) (i : ℕ) : Set (PhaseSpace r N) :=
  {φ | IsC1Segment r N φ ∧ (1 ≤ i → i + 1 ≤ N → extendByZero r N φ (i : ℝ) = 0 →
    extendByZero r N φ ((i - 1 : ℕ) : ℝ) * extendByZero r N φ ((i + 1 : ℕ) : ℝ) < 0)}

/-- Regularity subset $\mathcal{R}_a \subset \mathcal{C}_{\mathbb{K}}^1 \setminus \{0\}$ on which
$V(\cdot, a)$ is continuous in the $\mathcal{C}_{\mathbb{K}}^1$ topology. -/
def RegularSet (δ r : ℝ) (N : ℕ) (a : ℝ) : Set (PhaseSpace r N) :=
  SEnd δ r N a ∩ SZero δ r N a ∩ SN δ r N a ∩ SStar r N a ∩ (⋂ i ∈ Icc 1 (N - 1), SMid r N i)

/-- Definitional unfolding of `RegularSet`. -/
lemma RegularSet_def (δ r : ℝ) (N : ℕ) (a : ℝ) :
    RegularSet δ r N a =
      SEnd δ r N a ∩ SZero δ r N a ∩ SN δ r N a ∩ SStar r N a ∩
        (⋂ i ∈ Icc 1 (N - 1), SMid r N i) := rfl

end LyapunovFunctional

end Papers.arxiv_2502_03648
