module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ConverseControlBarrier

/-!
# Control Barrier Functions, Extended CBFs, Safety Filters, and Converse Safety Theorems

Formalization of Section II (Background) of Anil Alan and Bart De Schutter, "Uniform Feasibility
For Smoothed Backup Control Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) by reusing the canonical `Dynamics.*` theory
from `PaperLib.Optimization.Control.ConverseControlBarrier`:

1. **Regular values, Lie derivatives, and barrier safe sets**: `RegularValue`, `lieDeriv`,
   `lieDeriv_eq_fderiv`, `safeSet`, `isClosed_safeSet`, `interior_safeSet_eq`, and
   `frontier_safeSet_eq`.
2. **Comparison functions and (extended) Control Barrier Functions**: `IsClassKKLiteral`,
   `IsClassKK`, `IsCBF`, `IsECBF`, `IsECBFLiteral`, together with controller-sufficiency,
   supremum-characterization (`isCBF_iff_sSup`, `isECBF_iff_sSup`), compact-input attainment
   (`exists_mem_ge_of_isCompact_of_isCBF`), and `IsCBF.isECBF` comparison APIs.
3. **Safety, strict safety, direct sufficiency, and safety filters**: `IsSafe`, `IsStrictlySafe`,
   `IsStrictlySafe.isSafe`, `isForwardInvariant_of_isCBF`, `isLocalSafe_of_isCBF`,
   `isForwardInvariant_of_isECBF`, `isLocalSafe_of_isECBF`, `cbfSafetyFilterSet`,
   `ecbfSafetyFilterSet`, `IsCBFSafetyFilterMinimizer`, `isCBFSafetyFilterMinimizer_sq_iff`,
   `IsECBFSafetyFilterMinimizer`, `isECBFSafetyFilterMinimizer_sq_iff`,
   `existsUnique_cbfSafetyFilterMinimizer`, `existsUnique_ecbfSafetyFilterMinimizer`,
   `isForwardInvariant_of_cbfSafetyFilter`, and `isForwardInvariant_of_ecbfSafetyFilter`.
4. **Converse safety theorems**: `converse_compact_controller` and `converse_compact` (compact
   safe sets admit a class-$\mathcal{K}$ CBF) and `converse_general` (general closed safe sets in
   finite-dimensional Euclidean spaces admit a class-$\mathcal{K}_\infty\mathcal{K}$ extended
   CBF).

## Main declarations

* `Papers.arxiv_2511_13499.RegularValue`, `Papers.arxiv_2511_13499.lieDeriv`,
  `Papers.arxiv_2511_13499.lieDeriv_eq_fderiv`, `Papers.arxiv_2511_13499.safeSet`,
  `Papers.arxiv_2511_13499.interior_safeSet_eq`, `Papers.arxiv_2511_13499.frontier_safeSet_eq`.
* `Papers.arxiv_2511_13499.IsClassKKLiteral`, `Papers.arxiv_2511_13499.IsClassKK`,
  `Papers.arxiv_2511_13499.IsCBF`, `Papers.arxiv_2511_13499.isCBF_iff_sSup`,
  `Papers.arxiv_2511_13499.exists_mem_ge_of_isCompact_of_isCBF`,
  `Papers.arxiv_2511_13499.IsECBF`, `Papers.arxiv_2511_13499.isECBF_iff_sSup`,
  `Papers.arxiv_2511_13499.IsECBFLiteral`, `Papers.arxiv_2511_13499.IsCBF.isECBF`.
* `Papers.arxiv_2511_13499.IsSafe`, `Papers.arxiv_2511_13499.IsStrictlySafe`,
  `Papers.arxiv_2511_13499.IsStrictlySafe.isSafe`,
  `Papers.arxiv_2511_13499.isForwardInvariant_of_isCBF`,
  `Papers.arxiv_2511_13499.isLocalSafe_of_isCBF`,
  `Papers.arxiv_2511_13499.isForwardInvariant_of_isECBF`,
  `Papers.arxiv_2511_13499.isLocalSafe_of_isECBF`,
  `Papers.arxiv_2511_13499.cbfSafetyFilterSet`,
  `Papers.arxiv_2511_13499.ecbfSafetyFilterSet`,
  `Papers.arxiv_2511_13499.IsCBFSafetyFilterMinimizer`,
  `Papers.arxiv_2511_13499.isCBFSafetyFilterMinimizer_sq_iff`,
  `Papers.arxiv_2511_13499.IsECBFSafetyFilterMinimizer`,
  `Papers.arxiv_2511_13499.isECBFSafetyFilterMinimizer_sq_iff`,
  `Papers.arxiv_2511_13499.existsUnique_cbfSafetyFilterMinimizer`,
  `Papers.arxiv_2511_13499.existsUnique_ecbfSafetyFilterMinimizer`,
  `Papers.arxiv_2511_13499.isForwardInvariant_of_cbfSafetyFilter`,
  `Papers.arxiv_2511_13499.isForwardInvariant_of_ecbfSafetyFilter`.
* `Papers.arxiv_2511_13499.converse_compact_controller`,
  `Papers.arxiv_2511_13499.converse_compact`, `Papers.arxiv_2511_13499.converse_general`.

## Source correspondence

- Source file: `ECC2025.tex` (`arXiv:2511.13499v2`), Section II (lines 180–270) and Definition 3
  (lines 381–388).
- Notation (`RegularValue`, `lieDeriv`, `IsClassKK`): Section II.A (lines 184–195).
- Definitions (`IsCBF`, `IsECBF`), direct safety sufficiency and safety filter (lines 234–252,
  Eq. (5) lines 244–252), and converse safety (`converse_compact`, `converse_general`):
  Eq. (2) (lines 206–211), Theorem 1 (lines 254–257), and Theorem 2 (lines 259–263).
- Strict safety (`IsStrictlySafe`): Definition 3 (lines 381–388).

## Formalization Notes

- **Class-$\mathcal{K}_\infty\mathcal{K}$ second-argument condition**: the literal requirement
  `∀ r ≥ 0, ODE.IsClassK (fun s ↦ γ r s)` forces `s ↦ γ 0 s` to be strictly increasing while
  `γ 0 s = 0` for all `s ≥ 0` (`not_exists_isClassKKLiteral`). Relaxing to `r > 0` still leaves
  `γ r 0 = 0` for `r > 0`, which refutes the converse eCBF statement at `x = 0`
  (`counterexample_converse_literal_eCBF`). Requiring `MonotoneOn (fun s ↦ γ r s) (Ici 0)` for
  `r ≥ 0` and `StrictMonoOn (fun s ↦ γ r s) (Ici 0)` for `r > 0` (without `γ r 0 = 0` for
  `r > 0`) gives the standard definition `IsClassKK` under which `converse_general` holds.
-/

public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_13499

/-! ## 1. Safe Sets, Regular Values, and Lie Derivatives -/

section SafeSet

variable {E : Type*}

/-- Safe set `S = {x | 0 ≤ h x}` defined by a scalar barrier function `h : E → ℝ`. -/
public abbrev safeSet := @Dynamics.safeSet

/-- Defining equality for `safeSet`. -/
theorem safeSet_def (h : E → ℝ) : safeSet h = {x | 0 ≤ h x} := rfl

/-- Membership characterization for `safeSet`. -/
theorem mem_safeSet_iff {h : E → ℝ} {x : E} : x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- For a continuous function `h : E → ℝ`, the safe set `safeSet h` is closed. -/
theorem isClosed_safeSet [TopologicalSpace E] {h : E → ℝ} (hh : Continuous h) :
    IsClosed (safeSet h) :=
  Dynamics.isClosed_safeSet hh

end SafeSet

section LieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lie derivative of `h : E → ℝ` along vector `v : E` at `x : E`, defined via
`Dynamics.lieDeriv (fun _ ↦ v) h x`. -/
public noncomputable abbrev lieDeriv (h : E → ℝ) (v : E) (x : E) : ℝ :=
  Dynamics.lieDeriv (fun _ ↦ v) h x

/-- Characterization of `lieDeriv` in terms of the Fréchet derivative `fderiv ℝ h x v`. -/
theorem lieDeriv_eq_fderiv (h : E → ℝ) (v x : E) :
    lieDeriv h v x = fderiv ℝ h x v := rfl

end LieDeriv

section RegularAndLie

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Regular value predicate: `y : ℝ` is a regular value of `h : E → ℝ` if `gradient h x ≠ 0`
for every `x` satisfying `h x = y`. -/
public abbrev RegularValue := @Dynamics.IsRegularValue

/-- Defining equality for `RegularValue`. -/
theorem regularValue_def (h : E → ℝ) (y : ℝ) :
    RegularValue h y = (∀ x, h x = y → gradient h x ≠ 0) := rfl

/-- Characterization of `RegularValue`. -/
theorem regularValue_iff {h : E → ℝ} {y : ℝ} :
    RegularValue h y ↔ ∀ x, h x = y → gradient h x ≠ 0 := Iff.rfl

/-- At a regular value `y` of `h`, any point `x` with `h x = y` has nonzero gradient. -/
theorem RegularValue.ne_zero {h : E → ℝ} {y : ℝ} (hreg : RegularValue h y) {x : E}
    (hx : h x = y) : gradient h x ≠ 0 :=
  Dynamics.IsRegularValue.ne_zero hreg hx

/-- Defining equality for `lieDeriv` in terms of `gradient h x`. -/
theorem lieDeriv_def (h : E → ℝ) (v x : E) :
    lieDeriv h v x = ⟪gradient h x, v⟫ :=
  Dynamics.lieDeriv_eq_inner_gradient (fun _ ↦ v) h x

omit [FiniteDimensional ℝ E] in
/-- Continuity of `x ↦ lieDeriv h (F x) x` on `S` when `h` is `C¹` and `F` is continuous on
`S`. -/
theorem continuousOn_lieDeriv {h : E → ℝ} {F : E → E} {S : Set E}
    (hh : ContDiff ℝ 1 h) (hF : ContinuousOn F S) :
    ContinuousOn (fun x ↦ lieDeriv h (F x) x) S :=
  Dynamics.continuousOn_lieDeriv hh hF

/-- When `h` is `C¹` and `0` is a regular value of `h`, the interior of `safeSet h` is
`{x | 0 < h x}`. -/
theorem interior_safeSet_eq {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) :
    interior (safeSet h) = {x | 0 < h x} :=
  Dynamics.interior_safeSet_eq hh hreg

/-- When `h` is `C¹` and `0` is a regular value of `h`, the frontier of `safeSet h` is
`{x | h x = 0}`. -/
theorem frontier_safeSet_eq {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) :
    frontier (safeSet h) = {x | h x = 0} :=
  Dynamics.frontier_safeSet_eq hh hreg

end RegularAndLie

/-! ## 2. Class $\mathcal{K}_\infty\mathcal{K}$, CBFs, and Extended CBFs -/

section ComparisonAndCBF

/-- Literal class-$\mathcal{K}_\infty\mathcal{K}$ predicate: jointly continuous on
`[0, ∞) × [0, ∞)`, class $\mathcal{K}_\infty$ in the first argument for all `s ≥ 0`, and class
$\mathcal{K}$ in the second argument for all `r ≥ 0`. (In fact uninhabited; see
`not_exists_isClassKKLiteral`.) -/
@[expose] def IsClassKKLiteral (γ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
    (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
    (∀ r ≥ 0, ODE.IsClassK (fun s ↦ γ r s))

/-- Defining equality for `IsClassKKLiteral`. -/
theorem isClassKKLiteral_def (γ : ℝ → ℝ → ℝ) :
    IsClassKKLiteral γ = (ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r ≥ 0, ODE.IsClassK (fun s ↦ γ r s))) := rfl

/-- Characterization of `IsClassKKLiteral`. -/
@[grind =]
theorem isClassKKLiteral_iff {γ : ℝ → ℝ → ℝ} :
    IsClassKKLiteral γ ↔ ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r ≥ 0, ODE.IsClassK (fun s ↦ γ r s)) := Iff.rfl

/-- Standard class-$\mathcal{K}_\infty\mathcal{K}$ predicate: jointly continuous on
`[0, ∞) × [0, ∞)`, class $\mathcal{K}_\infty$ in the first argument for all `s ≥ 0`, monotone
nondecreasing in the second argument on `[0, ∞)` for `r ≥ 0`, and strictly increasing in the
second argument on `[0, ∞)` for `r > 0`. -/
public abbrev IsClassKK := @Dynamics.IsClassKK

/-- Defining equality for `IsClassKK`. -/
theorem isClassKK_def (γ : ℝ → ℝ → ℝ) :
    IsClassKK γ = (ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r ≥ 0, MonotoneOn (fun s ↦ γ r s) (Ici 0)) ∧
      (∀ r > 0, StrictMonoOn (fun s ↦ γ r s) (Ici 0))) := rfl

/-- Characterization of `IsClassKK`. -/
theorem isClassKK_iff {γ : ℝ → ℝ → ℝ} :
    IsClassKK γ ↔ ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
      (∀ s ≥ 0, ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r ≥ 0, MonotoneOn (fun s ↦ γ r s) (Ici 0)) ∧
      (∀ r > 0, StrictMonoOn (fun s ↦ γ r s) (Ici 0)) := Iff.rfl

namespace IsClassKK
variable {γ : ℝ → ℝ → ℝ}

/-- Joint continuity of a class-$\mathcal{K}_\infty\mathcal{K}$ function on
`[0, ∞) × [0, ∞)`. -/
theorem continuousOn (hγ : IsClassKK γ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
  Dynamics.IsClassKK.continuousOn hγ

/-- Class-$\mathcal{K}_\infty$ property in the first argument for `s ≥ 0`. -/
theorem isClassKInf_left (hγ : IsClassKK γ) {s : ℝ} (hs : 0 ≤ s) :
    ODE.IsClassKInf (fun r ↦ γ r s) :=
  Dynamics.IsClassKK.isClassKInf_left hγ hs

/-- Monotonicity in the second argument on `[0, ∞)` for `r ≥ 0`. -/
theorem monotoneOn_right (hγ : IsClassKK γ) {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun s ↦ γ r s) (Ici 0) :=
  Dynamics.IsClassKK.monotoneOn_right hγ hr

/-- Strict monotonicity in the second argument on `[0, ∞)` for `r > 0`. -/
theorem strictMonoOn_right (hγ : IsClassKK γ) {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun s ↦ γ r s) (Ici 0) :=
  Dynamics.IsClassKK.strictMonoOn_right hγ hr

/-- Vanishing at `r = 0` for every `s ≥ 0`. -/
theorem map_zero_left (hγ : IsClassKK γ) {s : ℝ} (hs : 0 ≤ s) : γ 0 s = 0 :=
  Dynamics.IsClassKK.map_zero_left hγ hs

/-- Nonnegativity on `[0, ∞) × [0, ∞)`. -/
theorem nonneg (hγ : IsClassKK γ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ γ r s :=
  Dynamics.IsClassKK.nonneg hγ hr hs

/-- Strict positivity for `r > 0` and `s ≥ 0`. -/
theorem pos (hγ : IsClassKK γ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : 0 < γ r s :=
  Dynamics.IsClassKK.pos hγ hr hs

end IsClassKK

section BarrierPredicates

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Control Barrier Function (CBF) predicate for `h : E → ℝ` with respect to dynamics
`f : E → U → E` and input constraint set `Uset : Set U`, formulated via `ε`-slackened witness
inputs so as to avoid totalized `sSup` junk values. -/
public abbrev IsCBF := @Dynamics.IsCBF

/-- Defining equality for `IsCBF`. -/
theorem isCBF_def (f : E → U → E) (Uset : Set U) (h : E → ℝ) :
    IsCBF f Uset h = (ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -α (h x) - ε < lieDeriv h (f x u) x) := rfl

/-- Characterization of `IsCBF`. -/
theorem isCBF_iff {f : E → U → E} {Uset : Set U} {h : E → ℝ} :
    IsCBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -α (h x) - ε < lieDeriv h (f x u) x := Iff.rfl

/-- A `C¹` barrier `h` admitting a class-$\mathcal{K}$ gain `α` and an admissible controller
`k : E → U` satisfying `-α (h x) ≤ lieDeriv h (f x (k x)) x` on `safeSet h` is a CBF. -/
theorem IsCBF.of_controller {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {α : ℝ → ℝ} (hα : ODE.IsClassK α)
    (k : E → U) (hk_mem : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hk_lie : ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv h (f x (k x)) x) :
    IsCBF f Uset h :=
  Dynamics.IsCBF.of_controller hh hα k hk_mem hk_lie

/-- Supremum consequence of `IsCBF`: whenever the Lie derivative values over `Uset` are bounded
above at each `x ∈ safeSet h`, the CBF inequality holds with `sSup`. -/
theorem IsCBF.le_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hcbf : IsCBF f Uset h)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv h (f x u) x) '' Uset)) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h,
      -α (h x) ≤ sSup ((fun u ↦ lieDeriv h (f x u) x) '' Uset) :=
  Dynamics.IsCBF.le_sSup hcbf hbdd

/-- Equivalence between `IsCBF` and the supremum formulation when `Uset` is nonempty and the Lie
derivative image is bounded above on `safeSet h`. -/
theorem isCBF_iff_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hU : Uset.Nonempty)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv h (f x u) x) '' Uset)) :
    IsCBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h,
      -α (h x) ≤ sSup ((fun u ↦ lieDeriv h (f x u) x) '' Uset) :=
  Dynamics.isCBF_iff_sSup hU hbdd

/-- When the input constraint set `Uset` is compact and nonempty and `u ↦ f x u` is continuous on
`Uset` for each `x ∈ safeSet h`, a CBF admits a class-$\mathcal{K}$ gain `α` such that the Lie
derivative supremum is attained at an explicit input `u ∈ Uset` without `ε`-slack. -/
theorem exists_mem_ge_of_isCompact_of_isCBF {U : Type*} [TopologicalSpace U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} (hcbf : IsCBF f Uset h)
    (hU_comp : IsCompact Uset) (hU_ne : Uset.Nonempty)
    (hf_cont : ∀ x ∈ safeSet h, ContinuousOn (fun u ↦ f x u) Uset) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h, ∃ u ∈ Uset, -α (h x) ≤ lieDeriv h (f x u) x :=
  Dynamics.exists_mem_ge_of_isCompact_of_isCBF hcbf hU_comp hU_ne hf_cont

/-- Extended Control Barrier Function (eCBF) predicate using the repaired class `IsClassKK`. -/
public abbrev IsECBF := @Dynamics.IsECBF

/-- Defining equality for `IsECBF`. -/
theorem isECBF_def (f : E → U → E) (Uset : Set U) (h : E → ℝ) :
    IsECBF f Uset h = (ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv h (f x u) x) := rfl

/-- Characterization of `IsECBF`. -/
theorem isECBF_iff {f : E → U → E} {Uset : Set U} {h : E → ℝ} :
    IsECBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv h (f x u) x := Iff.rfl

/-- Literal extended CBF predicate using `IsClassKKLiteral` (which is uninhabited). -/
@[expose] def IsECBFLiteral (f : E → U → E) (Uset : Set U) (h : E → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ γ, IsClassKKLiteral γ ∧
    ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv h (f x u) x

/-- Defining equality for `IsECBFLiteral`. -/
theorem isECBFLiteral_def (f : E → U → E) (Uset : Set U) (h : E → ℝ) :
    IsECBFLiteral f Uset h = (ContDiff ℝ 1 h ∧ ∃ γ, IsClassKKLiteral γ ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv h (f x u) x) := rfl

/-- Characterization of `IsECBFLiteral`. -/
@[grind =]
theorem isECBFLiteral_iff {f : E → U → E} {Uset : Set U} {h : E → ℝ} :
    IsECBFLiteral f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ γ, IsClassKKLiteral γ ∧
      ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv h (f x u) x := Iff.rfl

/-- A `C¹` barrier `h` admitting a class-$\mathcal{K}_\infty\mathcal{K}$ gain `γ` and an
admissible controller `k : E → U` satisfying `-γ (h x) ‖x‖ ≤ lieDeriv h (f x (k x)) x` on
`safeSet h` is an extended CBF. -/
theorem IsECBF.of_controller {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) {γ : ℝ → ℝ → ℝ} (hγ : IsClassKK γ)
    (k : E → U) (hk_mem : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hk_lie : ∀ x ∈ safeSet h, -γ (h x) ‖x‖ ≤ lieDeriv h (f x (k x)) x) :
    IsECBF f Uset h :=
  Dynamics.IsECBF.of_controller hh hγ k hk_mem hk_lie

/-- Supremum consequence of `IsECBF`. -/
theorem IsECBF.le_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hecbf : IsECBF f Uset h)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv h (f x u) x) '' Uset)) :
    ∃ γ, IsClassKK γ ∧ ∀ x ∈ safeSet h,
      -γ (h x) ‖x‖ ≤ sSup ((fun u ↦ lieDeriv h (f x u) x) '' Uset) :=
  Dynamics.IsECBF.le_sSup hecbf hbdd

/-- Equivalence between `IsECBF` and the supremum formulation when `Uset` is nonempty and
the Lie derivative image is bounded above on `safeSet h`. -/
theorem isECBF_iff_sSup {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hU : Uset.Nonempty)
    (hbdd : ∀ x ∈ safeSet h, BddAbove ((fun u ↦ lieDeriv h (f x u) x) '' Uset)) :
    IsECBF f Uset h ↔ ContDiff ℝ 1 h ∧ ∃ γ, IsClassKK γ ∧ ∀ x ∈ safeSet h,
      -γ (h x) ‖x‖ ≤ sSup ((fun u ↦ lieDeriv h (f x u) x) '' Uset) :=
  Dynamics.isECBF_iff_sSup hU hbdd

/-- Every CBF is an extended CBF. -/
theorem IsCBF.isECBF {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hcbf : IsCBF f Uset h) : IsECBF f Uset h :=
  Dynamics.IsCBF.isECBF hcbf

end BarrierPredicates

end ComparisonAndCBF

/-! ## 3. Safety, Strict Safety, Direct Sufficiency, and Safety Filters -/

section SafetyDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local forward safety of `S : Set E` for the closed-loop ODE `ẋ = F x`: every initial state
`x₀ ∈ S` admits a local forward trajectory on some `[0, δ)` (`δ > 0`) remaining in `S`. -/
public abbrev IsSafe := @Dynamics.IsLocalSafe

/-- Defining equality for `IsSafe`. -/
theorem isSafe_def (F : E → E) (S : Set E) :
    IsSafe F S = (∀ x₀ ∈ S, ∃ δ > (0 : ℝ), ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ico 0 δ, HasDerivWithinAt x (F (x t)) (Ici 0) t ∧ x t ∈ S) := rfl

/-- Characterization of `IsSafe`. -/
theorem isSafe_iff {F : E → E} {S : Set E} :
    IsSafe F S ↔ ∀ x₀ ∈ S, ∃ δ > (0 : ℝ), ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ico 0 δ, HasDerivWithinAt x (F (x t)) (Ici 0) t ∧ x t ∈ S := Iff.rfl

/-- Strict safety of `S : Set E` for `ẋ = F x`: every initial state `x₀ ∈ S` admits a global
forward ODE solution on `[0, ∞)` in `Set.univ`, and every such global solution satisfies
`x t ∈ interior S` for all `t > 0`. -/
public abbrev IsStrictlySafe := @Dynamics.IsStrictlySafe

/-- Defining equality for `IsStrictlySafe`. -/
theorem isStrictlySafe_def (F : E → E) (S : Set E) :
    IsStrictlySafe F S = (∀ x₀ ∈ S, (∃ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x) ∧
      ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x → ∀ t > (0 : ℝ), x t ∈ interior S) := rfl

/-- Characterization of `IsStrictlySafe`. -/
theorem isStrictlySafe_iff {F : E → E} {S : Set E} :
    IsStrictlySafe F S ↔ ∀ x₀ ∈ S, (∃ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x) ∧
      ∀ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x → ∀ t > (0 : ℝ), x t ∈ interior S :=
  Iff.rfl

/-- Strict safety implies safety. -/
theorem IsStrictlySafe.isSafe {F : E → E} {S : Set E} (hss : IsStrictlySafe F S) :
    IsSafe F S :=
  Dynamics.IsStrictlySafe.isLocalSafe hss

end SafetyDefs

section DirectSufficiencyAndSafetyFilter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Direct CBF forward invariance**: if `h` is `C¹` with regular value `0`, `α` is
class-$\mathcal{K}$, and `k` is a feedback controller whose closed-loop vector field
`F x = f x (k x)` is locally Lipschitz and satisfies `-α (h x) ≤ lieDeriv h (f x (k x)) x` on
`safeSet h`, then `safeSet h` is forward invariant under `F`. -/
theorem isForwardInvariant_of_isCBF {U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) (hα : ODE.IsClassK α)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv h (f x (k x)) x) :
    ODE.IsForwardInvariant (fun x ↦ f x (k x)) (safeSet h) :=
  Dynamics.isForwardInvariant_of_isCBF hh hreg hα hF hk_lie

/-- **Direct CBF local safety**: under the hypotheses of `isForwardInvariant_of_isCBF`,
`safeSet h` is locally safe under `x ↦ f x (k x)`. -/
theorem isLocalSafe_of_isCBF {U : Type*} {f : E → U → E} {h : E → ℝ} {α : ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) (hα : ODE.IsClassK α)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv h (f x (k x)) x) :
    IsSafe (fun x ↦ f x (k x)) (safeSet h) :=
  Dynamics.isLocalSafe_of_isCBF hh hreg hα hF hk_lie

/-- **Direct extended CBF forward invariance**: if `h` is `C¹` with regular value `0`, `γ` is
class-$\mathcal{K}_\infty\mathcal{K}$, and `k` is a feedback controller whose closed-loop vector
field `F x = f x (k x)` is locally Lipschitz and satisfies
`-γ (h x) ‖x‖ ≤ lieDeriv h (f x (k x)) x` on `safeSet h`, then `safeSet h` is forward invariant
under `F`. -/
theorem isForwardInvariant_of_isECBF {U : Type*} {f : E → U → E} {h : E → ℝ} {γ : ℝ → ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) (hγ : IsClassKK γ)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -γ (h x) ‖x‖ ≤ lieDeriv h (f x (k x)) x) :
    ODE.IsForwardInvariant (fun x ↦ f x (k x)) (safeSet h) :=
  Dynamics.isForwardInvariant_of_isECBF hh hreg hγ hF hk_lie

/-- **Direct extended CBF local safety**: under the hypotheses of `isForwardInvariant_of_isECBF`,
`safeSet h` is locally safe under `x ↦ f x (k x)`. -/
theorem isLocalSafe_of_isECBF {U : Type*} {f : E → U → E} {h : E → ℝ} {γ : ℝ → ℝ → ℝ}
    {k : E → U} (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) (hγ : IsClassKK γ)
    (hF : LocallyLipschitz (fun x ↦ f x (k x)))
    (hk_lie : ∀ x ∈ safeSet h, -γ (h x) ‖x‖ ≤ lieDeriv h (f x (k x)) x) :
    IsSafe (fun x ↦ f x (k x)) (safeSet h) :=
  Dynamics.isLocalSafe_of_isECBF hh hreg hγ hF hk_lie

/-- Admissible CBF safety-filter constraint set at state `x`:
`{u ∈ Uset | -α (h x) ≤ lieDeriv h (f x u) x}`. -/
public abbrev cbfSafetyFilterSet := @Dynamics.cbfSafetyFilterSet

omit [FiniteDimensional ℝ E] in
/-- Defining equality for `cbfSafetyFilterSet`. -/
theorem cbfSafetyFilterSet_def {U : Type*} (f : E → U → E) (Uset : Set U) (h : E → ℝ)
    (α : ℝ → ℝ) (x : E) :
    cbfSafetyFilterSet f Uset h α x = {u ∈ Uset | -α (h x) ≤ lieDeriv h (f x u) x} := rfl

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `cbfSafetyFilterSet`. -/
theorem mem_cbfSafetyFilterSet_iff {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    {α : ℝ → ℝ} {x : E} {u : U} :
    u ∈ cbfSafetyFilterSet f Uset h α x ↔ u ∈ Uset ∧ -α (h x) ≤ lieDeriv h (f x u) x :=
  Iff.rfl

/-- Admissible extended CBF safety-filter constraint set at state `x`:
`{u ∈ Uset | -γ (h x) ‖x‖ ≤ lieDeriv h (f x u) x}`. -/
public abbrev ecbfSafetyFilterSet := @Dynamics.ecbfSafetyFilterSet

omit [FiniteDimensional ℝ E] in
/-- Defining equality for `ecbfSafetyFilterSet`. -/
theorem ecbfSafetyFilterSet_def {U : Type*} (f : E → U → E) (Uset : Set U) (h : E → ℝ)
    (γ : ℝ → ℝ → ℝ) (x : E) :
    ecbfSafetyFilterSet f Uset h γ x = {u ∈ Uset | -γ (h x) ‖x‖ ≤ lieDeriv h (f x u) x} := rfl

omit [FiniteDimensional ℝ E] in
/-- Membership characterization for `ecbfSafetyFilterSet`. -/
theorem mem_ecbfSafetyFilterSet_iff {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    {γ : ℝ → ℝ → ℝ} {x : E} {u : U} :
    u ∈ ecbfSafetyFilterSet f Uset h γ x ↔ u ∈ Uset ∧ -γ (h x) ‖x‖ ≤ lieDeriv h (f x u) x :=
  Iff.rfl

/-- CBF safety filter minimizer predicate: `u* ∈ cbfSafetyFilterSet f Uset h α x` and
`‖u* - k_des x‖ ≤ ‖u - k_des x‖` for every `u ∈ cbfSafetyFilterSet f Uset h α x`. -/
public abbrev IsCBFSafetyFilterMinimizer := @Dynamics.IsCBFSafetyFilterMinimizer

omit [FiniteDimensional ℝ E] in
/-- Characterization of `IsCBFSafetyFilterMinimizer`. -/
theorem isCBFSafetyFilterMinimizer_iff {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {α : ℝ → ℝ} {k_des : E → U}
    {x : E} {uStar : U} :
    IsCBFSafetyFilterMinimizer f Uset h α k_des x uStar ↔
      uStar ∈ cbfSafetyFilterSet f Uset h α x ∧
        ∀ u ∈ cbfSafetyFilterSet f Uset h α x, ‖uStar - k_des x‖ ≤ ‖u - k_des x‖ :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Squared-norm characterization of `IsCBFSafetyFilterMinimizer`: `u*` minimizes `‖u - k_des x‖`
over `cbfSafetyFilterSet f Uset h α x` if and only if it minimizes `‖u - k_des x‖ ^ 2`. -/
theorem isCBFSafetyFilterMinimizer_sq_iff {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {α : ℝ → ℝ} {k_des : E → U}
    {x : E} {uStar : U} :
    IsCBFSafetyFilterMinimizer f Uset h α k_des x uStar ↔
      uStar ∈ cbfSafetyFilterSet f Uset h α x ∧
        ∀ u ∈ cbfSafetyFilterSet f Uset h α x, ‖uStar - k_des x‖ ^ 2 ≤ ‖u - k_des x‖ ^ 2 := by
  rw [isCBFSafetyFilterMinimizer_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Extended CBF safety filter minimizer predicate: `u* ∈ ecbfSafetyFilterSet f Uset h γ x` and
`‖u* - k_des x‖ ≤ ‖u - k_des x‖` for every `u ∈ ecbfSafetyFilterSet f Uset h γ x`. -/
public abbrev IsECBFSafetyFilterMinimizer := @Dynamics.IsECBFSafetyFilterMinimizer

omit [FiniteDimensional ℝ E] in
/-- Characterization of `IsECBFSafetyFilterMinimizer`. -/
theorem isECBFSafetyFilterMinimizer_iff {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {γ : ℝ → ℝ → ℝ} {k_des : E → U}
    {x : E} {uStar : U} :
    IsECBFSafetyFilterMinimizer f Uset h γ k_des x uStar ↔
      uStar ∈ ecbfSafetyFilterSet f Uset h γ x ∧
        ∀ u ∈ ecbfSafetyFilterSet f Uset h γ x, ‖uStar - k_des x‖ ≤ ‖u - k_des x‖ :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Squared-norm characterization of `IsECBFSafetyFilterMinimizer`: `u*` minimizes `‖u - k_des x‖`
over `ecbfSafetyFilterSet f Uset h γ x` if and only if it minimizes `‖u - k_des x‖ ^ 2`. -/
theorem isECBFSafetyFilterMinimizer_sq_iff {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {γ : ℝ → ℝ → ℝ} {k_des : E → U}
    {x : E} {uStar : U} :
    IsECBFSafetyFilterMinimizer f Uset h γ k_des x uStar ↔
      uStar ∈ ecbfSafetyFilterSet f Uset h γ x ∧
        ∀ u ∈ ecbfSafetyFilterSet f Uset h γ x, ‖uStar - k_des x‖ ^ 2 ≤ ‖u - k_des x‖ ^ 2 := by
  rw [isECBFSafetyFilterMinimizer_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

omit [FiniteDimensional ℝ E] in
/-- Existence and uniqueness of the QP safety filter minimizer in a Hilbert space `U` for
control-affine dynamics `f x u = f₀ x + g x u` and closed convex `Uset`. -/
theorem existsUnique_cbfSafetyFilterMinimizer
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) {Uset : Set U} (hU_closed : IsClosed Uset)
    (hU_conv : Convex ℝ Uset) (h : E → ℝ) (α : ℝ → ℝ) (k_des : E → U) (x : E)
    (hne : (cbfSafetyFilterSet (fun y u ↦ f₀ y + g y u) Uset h α x).Nonempty) :
    ∃! uStar, IsCBFSafetyFilterMinimizer (fun y u ↦ f₀ y + g y u) Uset h α k_des x uStar :=
  Dynamics.existsUnique_cbfSafetyFilterMinimizer f₀ g hU_closed hU_conv h α k_des x hne

omit [FiniteDimensional ℝ E] in
/-- Existence and uniqueness of the extended CBF safety-filter minimizer in a Hilbert space `U`
for control-affine dynamics `f x u = f₀ x + g x u` and closed convex `Uset`. -/
theorem existsUnique_ecbfSafetyFilterMinimizer
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f₀ : E → E) (g : E → U →L[ℝ] E) {Uset : Set U} (hU_closed : IsClosed Uset)
    (hU_conv : Convex ℝ Uset) (h : E → ℝ) (γ : ℝ → ℝ → ℝ) (k_des : E → U) (x : E)
    (hne : (ecbfSafetyFilterSet (fun y u ↦ f₀ y + g y u) Uset h γ x).Nonempty) :
    ∃! uStar, IsECBFSafetyFilterMinimizer (fun y u ↦ f₀ y + g y u) Uset h γ k_des x uStar :=
  existsUnique_cbfSafetyFilterMinimizer f₀ g hU_closed hU_conv h (fun _ ↦ γ (h x) ‖x‖)
    k_des x hne

/-- Any locally Lipschitz CBF safety-filter controller `k_SF` renders `safeSet h` forward
invariant. -/
theorem isForwardInvariant_of_cbfSafetyFilter {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {α : ℝ → ℝ} {k_des k_SF : E → U}
    (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) (hα : ODE.IsClassK α)
    (hF : LocallyLipschitz (fun x ↦ f x (k_SF x)))
    (hk_SF : ∀ x ∈ safeSet h, IsCBFSafetyFilterMinimizer f Uset h α k_des x (k_SF x)) :
    ODE.IsForwardInvariant (fun x ↦ f x (k_SF x)) (safeSet h) :=
  Dynamics.isForwardInvariant_of_cbfSafetyFilter hh hreg hα hF hk_SF

/-- Any locally Lipschitz extended CBF safety-filter controller `k_SF` renders `safeSet h`
forward invariant. -/
theorem isForwardInvariant_of_ecbfSafetyFilter {U : Type*} [SeminormedAddCommGroup U]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {γ : ℝ → ℝ → ℝ} {k_des k_SF : E → U}
    (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0) (hγ : IsClassKK γ)
    (hF : LocallyLipschitz (fun x ↦ f x (k_SF x)))
    (hk_SF : ∀ x ∈ safeSet h, IsECBFSafetyFilterMinimizer f Uset h γ k_des x (k_SF x)) :
    ODE.IsForwardInvariant (fun x ↦ f x (k_SF x)) (safeSet h) :=
  Dynamics.isForwardInvariant_of_ecbfSafetyFilter hh hreg hγ hF hk_SF

end DirectSufficiencyAndSafetyFilter

/-! ## 4. Converse Safety Theorems -/

section ConverseSafety

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Controller-witnessed converse safety theorem for compact safe sets**: if `safeSet h` is
compact, `h` is `C¹` with regular value `0`, and there is an admissible feedback controller `k`
whose closed-loop vector field `x ↦ f x (k x)` is continuous on `safeSet h` and renders `safeSet h`
safe, then there exists a class-$\mathcal{K}$ gain `α` satisfying
`-α (h x) ≤ lieDeriv h (f x (k x)) x` on `safeSet h`. -/
theorem converse_compact_controller {U : Type*} {f : E → U → E} {h : E → ℝ}
    (hcomp : IsCompact (safeSet h)) (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0)
    (k : E → U) (hFcont : ContinuousOn (fun x ↦ f x (k x)) (safeSet h))
    (hsafe : IsSafe (fun x ↦ f x (k x)) (safeSet h)) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet h, -α (h x) ≤ lieDeriv h (f x (k x)) x :=
  Dynamics.converse_compact_controller hcomp hh hreg k hFcont hsafe

/-- **Converse safety theorem for compact safe sets**: if `safeSet h` is compact, `h` is `C¹` with
regular value `0`, and there is an admissible feedback controller `k` whose closed-loop vector field
`x ↦ f x (k x)` is continuous on `safeSet h` and renders `safeSet h` safe, then `h` is a CBF. -/
theorem converse_compact {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hcomp : IsCompact (safeSet h)) (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0)
    (k : E → U) (hk : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hFcont : ContinuousOn (fun x ↦ f x (k x)) (safeSet h))
    (hsafe : IsSafe (fun x ↦ f x (k x)) (safeSet h)) :
    IsCBF f Uset h :=
  Dynamics.converse_compact hcomp hh hreg k hk hFcont hsafe

/-- **Converse safety theorem for general (possibly unbounded) safe sets**: if `h` is `C¹` with
regular value `0`, and there is an admissible feedback controller `k` whose closed-loop vector field
`x ↦ f x (k x)` is continuous on `safeSet h` and renders `safeSet h` safe, then `h` is an extended
CBF with a repaired `IsClassKK` comparison function. -/
theorem converse_general {U : Type*} {f : E → U → E} {Uset : Set U} {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hreg : RegularValue h 0)
    (k : E → U) (hk : ∀ x ∈ safeSet h, k x ∈ Uset)
    (hFcont : ContinuousOn (fun x ↦ f x (k x)) (safeSet h))
    (hsafe : IsSafe (fun x ↦ f x (k x)) (safeSet h)) :
    IsECBF f Uset h :=
  Dynamics.converse_general hh hreg k hk hFcont hsafe

end ConverseSafety

end Papers.arxiv_2511_13499
