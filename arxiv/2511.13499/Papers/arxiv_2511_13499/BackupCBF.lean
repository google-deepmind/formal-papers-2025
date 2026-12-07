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

public import Papers.arxiv_2511_13499.BackupFlow
public import Papers.arxiv_2511_13499.CompactSoftMin

/-!
# Discretized and Smoothed Backup Control Barrier Functions

Formalization of Section IV (`Connection to the BCBF Framework`,
`ECC2025.tex`, lines 774–934: Eq. (49) line 783, Eq. (51) line 796,
Eq. (53) line 846, Assumption 2 line 849, Corollary 1
line 867, and linear-gain recipe lines 922–926), together with Section II.C Eqs. (8)–(9)
(lines 299–311), of Anil Alan and Bart De Schutter, "Uniform Feasibility For Smoothed Backup
Control Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Discretized backup subconstraints and barriers (`ECC2025.tex`, Section II.C Eqs. (8)–(9)
   lines 299–311, Section IV Eqs. (49)–(51), lines 781–798)**:
   `uniformTimeGrid` ($\tau_i$), `backupSubconstraint` ($b_i$), `discreteBackupBarrier`
   ($\hat{b}$), `discreteBackupSafeSet` ($\hat{\mathcal{B}}$), `smoothedBackupBarrier`
   ($\tilde{b}_\theta$), and `smoothedBackupSafeSet`.
2. **Structural properties (`ECC2025.tex`, lines 806 and 879–897)**:
   `discreteBackupSafeSet_subset_backwardReachableSet` ($\hat{\mathcal{B}} \subseteq
   \mathcal{B}_N$), `discreteBackupSafeSet_eq_backwardReachableSet_of_subset_interior`,
   `isCompact_discreteBackupSafeSet`, `contDiff_backupSubconstraint`, and
   `lieDeriv_backupSubconstraint`.
3. **Backup-reachable boundary and Assumption 2 (`ECC2025.tex`, Eq. (53) line 846,
   Assumption 2 line 849)**:
   `backupReachableBoundary` ($\mathcal{C} = \partial \mathcal{S} \cap \mathcal{B}_N$),
   `BackupBoundaryCondition` ($\forall y \in \mathcal{C},\; L_{F_b} h(y) > 0$), and
   `backupFilterSet`.
4. **Repaired Corollary 1 (`ECC2025.tex`, line 867) and linear-gain safety-filter
   feasibility (lines 922–926)**:
   `isCBF_smoothedBackupBarrier_of_closedLoopC1`, `isCBF_smoothedBackupBarrier_of_regularValue`,
   `isCBF_smoothedBackupBarrier`, `linearCBF_smoothedBackupBarrier_of_regularValue`,
   `feasibleControlSet_nonempty_of_isCBF`, and
   `feasibleControlSet_nonempty_of_isCompact_of_isCBF`.

## Main declarations

* `Papers.arxiv_2511_13499.uniformTimeGrid`, `Papers.arxiv_2511_13499.backupSubconstraint`,
  `Papers.arxiv_2511_13499.discreteBackupBarrier`,
  `Papers.arxiv_2511_13499.discreteBackupSafeSet`,
  `Papers.arxiv_2511_13499.smoothedBackupBarrier`,
  `Papers.arxiv_2511_13499.smoothedBackupSafeSet`.
* `Papers.arxiv_2511_13499.discreteBackupSafeSet_subset_backwardReachableSet`,
  `Papers.arxiv_2511_13499.discreteBackupSafeSet_eq_backwardReachableSet_of_subset_interior`,
  `Papers.arxiv_2511_13499.isCompact_discreteBackupSafeSet`,
  `Papers.arxiv_2511_13499.contDiff_backupSubconstraint`,
  `Papers.arxiv_2511_13499.lieDeriv_backupSubconstraint`.
* `Papers.arxiv_2511_13499.backupReachableBoundary`,
  `Papers.arxiv_2511_13499.BackupBoundaryCondition`,
  `Papers.arxiv_2511_13499.backupFilterSet`.
* `Papers.arxiv_2511_13499.isCBF_smoothedBackupBarrier_of_closedLoopC1`,
  `Papers.arxiv_2511_13499.isCBF_smoothedBackupBarrier_of_regularValue`,
  `Papers.arxiv_2511_13499.isCBF_smoothedBackupBarrier`,
  `Papers.arxiv_2511_13499.linearCBF_smoothedBackupBarrier_of_regularValue`,
  `Papers.arxiv_2511_13499.feasibleControlSet_nonempty_of_isCBF`,
  `Papers.arxiv_2511_13499.feasibleControlSet_nonempty_of_isCompact_of_isCBF`.

## Source correspondence

* Source file: `ECC2025.tex` (`arXiv:2511.13499v2`).
* Section II.C (Eqs. (8)–(9), lines 299–311) and
  Section IV (lines 774–934, Eqs. (49)–(51) lines 781–798, Eq. (53) line 846,
  Assumption 2 line 849, Corollary 1 line 867, linear-gain recipe lines 922–926): all
  declarations in this module.

## Formalization Notes

Corollary 1 (`ECC2025.tex`, lines 866–919) inherits the Section III.B
conditions (`CompactSoftMin`): (i) strict safety of $\mathcal{S}_b$ alone yields
$L_{F_b} h_b(y) \ge 0$ rather than $L_{F_b} h_b(y) > 0$ on $\partial \mathcal{S}_b$, so strict
positivity $L_{F_b} h_b > 0$ on $\partial \mathcal{S}_b$ is explicitly included; (ii) $0$ is
required to be a regular value of $h$ (`RegularValue h 0`, as well as $h_b$) so that
$h(\phi(x, \tau_i)) = 0$ implies $\phi(x, \tau_i) \in \partial \mathcal{S}$; and (iii) Lemma 2's
flow $\phi$ is formalized as a global two-sided flow `IsFlowOn F_b T ϕ` on `[-T, T]` so that
`semigroup_backwardSet` and `C¹` pullback apply. In addition, the Section IV linear-gain recipe
(`ECC2025.tex`, lines 922–926) invokes the repaired gain threshold `gammaStarRepaired` from
`CompactSoftMin` (Eq. (40), lines 616–619). See `BackupCBFWitness` for both the 2D
double-integrator witnesses and the 1D `RegularValue h 0` counterexample.
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace Metric Set Topology

/-! ## 1. Discretized Backup Subconstraints and Barriers -/

section DiscreteBackupDefs

/-- Uniform time grid $\tau_i = T \cdot \frac{i}{N - 1}$ for `i : Fin N` (`ECC2025.tex`,
Section II.C line 298 and Section IV line 793). -/
public noncomputable abbrev uniformTimeGrid := Dynamics.uniformTimeGrid

/-- Defining equality for `uniformTimeGrid`. -/
theorem uniformTimeGrid_def (T : ℝ) (N : ℕ) (i : Fin N) :
    uniformTimeGrid T N i = T * ((i : ℝ) / ((N - 1 : ℕ) : ℝ)) :=
  Dynamics.uniformTimeGrid_def T N i

/-- Evaluation rule for `uniformTimeGrid`. -/
theorem uniformTimeGrid_apply (T : ℝ) (N : ℕ) (i : Fin N) :
    uniformTimeGrid T N i = T * ((i : ℝ) / ((N - 1 : ℕ) : ℝ)) :=
  Dynamics.uniformTimeGrid_apply T N i

/-- At index `0 : Fin N`, the uniform time grid evaluates to `0`. -/
theorem uniformTimeGrid_zero (T : ℝ) (N : ℕ) [NeZero N] :
    uniformTimeGrid T N 0 = 0 := by
  simp

/-- For `2 ≤ N`, the final index `⟨N - 1, _⟩` of `uniformTimeGrid T N` equals `T`. -/
theorem uniformTimeGrid_last (T : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    uniformTimeGrid T N ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = T := by
  have hden : (((N - 1 : ℕ) : ℝ)) ≠ 0 := by
    have hpos : 0 < N - 1 := by omega
    exact Nat.cast_ne_zero.mpr hpos.ne'
  simp [div_self hden]

/-- Every grid time `uniformTimeGrid T N i` lies in `[0, T]` when `0 ≤ T`. -/
theorem uniformTimeGrid_mem_Icc {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (i : Fin N) :
    uniformTimeGrid T N i ∈ Icc 0 T :=
  Dynamics.uniformTimeGrid_mem_Icc hT i

/-- Every grid time `uniformTimeGrid T N i` lies in `[-T, T]` when `0 ≤ T`. -/
theorem uniformTimeGrid_mem_Icc_neg {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (i : Fin N) :
    uniformTimeGrid T N i ∈ Icc (-T) T :=
  Dynamics.uniformTimeGrid_mem_Icc_neg hT i

/-- Discretized backup subconstraint $b_i(x)$ (`ECC2025.tex`, Eqs. (9) and (50)): evaluates
`h_b (ϕ x T)` at the terminal index `i.val + 1 = N` and `h (ϕ x (uniformTimeGrid T N i))`
otherwise. -/
public noncomputable abbrev backupSubconstraint := @Dynamics.backupSubconstraint

/-- Defining equality for `backupSubconstraint`. -/
theorem backupSubconstraint_def {E : Type*} {N : ℕ} (h h_b : E → ℝ) (ϕ : E → ℝ → E)
    (T : ℝ) (i : Fin N) (x : E) :
    backupSubconstraint h h_b ϕ T i x =
      if i.val + 1 = N then h_b (ϕ x T) else h (ϕ x (uniformTimeGrid T N i)) :=
  Dynamics.backupSubconstraint_def h h_b ϕ T i x

/-- Evaluation rule for `backupSubconstraint`. -/
theorem backupSubconstraint_apply {E : Type*} {N : ℕ} (h h_b : E → ℝ) (ϕ : E → ℝ → E)
    (T : ℝ) (i : Fin N) (x : E) :
    backupSubconstraint h h_b ϕ T i x =
      if i.val + 1 = N then h_b (ϕ x T) else h (ϕ x (uniformTimeGrid T N i)) :=
  Dynamics.backupSubconstraint_apply h h_b ϕ T i x

/-- Terminal-index evaluation of `backupSubconstraint`. -/
theorem backupSubconstraint_of_last {E : Type*} {N : ℕ} (h h_b : E → ℝ) (ϕ : E → ℝ → E)
    (T : ℝ) {i : Fin N} (hi : i.val + 1 = N) (x : E) :
    backupSubconstraint h h_b ϕ T i x = h_b (ϕ x T) := by
  simp [hi]

/-- Interior-slice evaluation of `backupSubconstraint` when `i.val + 1 ≠ N`. -/
theorem backupSubconstraint_of_ne {E : Type*} {N : ℕ} (h h_b : E → ℝ) (ϕ : E → ℝ → E)
    (T : ℝ) {i : Fin N} (hi : i.val + 1 ≠ N) (x : E) :
    backupSubconstraint h h_b ϕ T i x = h (ϕ x (uniformTimeGrid T N i)) := by
  simp [hi]

/-- Discretized nonsmooth backup barrier $\hat{b}(x) = \min_{i \in \mathrm{Fin}\,N} b_i(x)$
(`ECC2025.tex`, Eqs. (8) and (49)). -/
public noncomputable abbrev discreteBackupBarrier := @Dynamics.discreteBackupBarrier

/-- Defining equality for `discreteBackupBarrier`. -/
theorem discreteBackupBarrier_def {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) [NeZero N] (x : E) :
    discreteBackupBarrier h h_b ϕ T N x =
      pointwiseMin (backupSubconstraint (N := N) h h_b ϕ T) x :=
  Dynamics.discreteBackupBarrier_def h h_b ϕ T N x

/-- Evaluation rule for `discreteBackupBarrier`. -/
theorem discreteBackupBarrier_apply {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) [NeZero N] (x : E) :
    discreteBackupBarrier h h_b ϕ T N x =
      pointwiseMin (backupSubconstraint (N := N) h h_b ϕ T) x :=
  Dynamics.discreteBackupBarrier_apply h h_b ϕ T N x

/-- Discretized backup safe set $\hat{\mathcal{B}} = \{x \mid \hat{b}(x) \ge 0\}$
(`ECC2025.tex`, Eqs. (8) and (49)). -/
public noncomputable abbrev discreteBackupSafeSet := @Dynamics.discreteBackupSafeSet

/-- Defining equality for `discreteBackupSafeSet`. -/
theorem discreteBackupSafeSet_def {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) [NeZero N] :
    discreteBackupSafeSet h h_b ϕ T N =
      safeSet (discreteBackupBarrier h h_b ϕ T N) :=
  Dynamics.discreteBackupSafeSet_def h h_b ϕ T N

/-- Membership characterization for `discreteBackupSafeSet`. -/
theorem mem_discreteBackupSafeSet_iff {E : Type*}
    {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {N : ℕ} [NeZero N] {x : E} :
    x ∈ discreteBackupSafeSet h h_b ϕ T N ↔
      ∀ i : Fin N, 0 ≤ backupSubconstraint h h_b ϕ T i x :=
  Dynamics.mem_discreteBackupSafeSet_iff

/-- Soft-min smoothed backup control barrier function $\tilde{b}_\theta(x)$
(`ECC2025.tex`, Eq. (51)). -/
public noncomputable abbrev smoothedBackupBarrier := @Dynamics.smoothedBackupBarrier

/-- Defining equality for `smoothedBackupBarrier`. -/
theorem smoothedBackupBarrier_def {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) (θ : ℝ) (x : E) :
    smoothedBackupBarrier h h_b ϕ T N θ x =
      softMin (backupSubconstraint (N := N) h h_b ϕ T) θ x :=
  Dynamics.smoothedBackupBarrier_def h h_b ϕ T N θ x

/-- Evaluation rule for `smoothedBackupBarrier`. -/
theorem smoothedBackupBarrier_apply {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) (θ : ℝ) (x : E) :
    smoothedBackupBarrier h h_b ϕ T N θ x =
      softMin (backupSubconstraint (N := N) h h_b ϕ T) θ x :=
  Dynamics.smoothedBackupBarrier_apply h h_b ϕ T N θ x

/-- Smoothed backup safe set $\{x \mid \tilde{b}_\theta(x) \ge 0\}$. -/
public noncomputable abbrev smoothedBackupSafeSet := @Dynamics.smoothedBackupSafeSet

/-- Defining equality for `smoothedBackupSafeSet`. -/
theorem smoothedBackupSafeSet_def {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) (θ : ℝ) :
    smoothedBackupSafeSet h h_b ϕ T N θ =
      safeSet (smoothedBackupBarrier h h_b ϕ T N θ) :=
  Dynamics.smoothedBackupSafeSet_def h h_b ϕ T N θ

/-- Membership characterization for `smoothedBackupSafeSet`. -/
theorem mem_smoothedBackupSafeSet_iff {E : Type*}
    {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {N : ℕ} {θ : ℝ} {x : E} :
    x ∈ smoothedBackupSafeSet h h_b ϕ T N θ ↔
      0 ≤ smoothedBackupBarrier h h_b ϕ T N θ x :=
  Dynamics.mem_smoothedBackupSafeSet_iff

/-- For `θ > 0`, `smoothedBackupSafeSet` is an inner approximation of `discreteBackupSafeSet`. -/
theorem smoothedBackupSafeSet_subset_discreteBackupSafeSet {E : Type*}
    {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {N : ℕ} [NeZero N] {θ : ℝ} (hθ : 0 < θ) :
    smoothedBackupSafeSet h h_b ϕ T N θ ⊆ discreteBackupSafeSet h h_b ϕ T N :=
  softMinSet_subset_pointwiseSafeSet hθ (backupSubconstraint (N := N) h h_b ϕ T)

end DiscreteBackupDefs

/-! ## 2. Structural Properties of Discretized Backup Subconstraints and Safe Sets -/

section StructuralProperties

/-- Inclusion $\hat{\mathcal{B}} \subseteq \mathcal{B}_N$ (`ECC2025.tex`, line 806). -/
theorem discreteBackupSafeSet_subset_backwardReachableSet {E : Type*}
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) (N : ℕ) [NeZero N] :
    discreteBackupSafeSet h h_b ϕ T N ⊆ backwardReachableSet h_b ϕ T :=
  Dynamics.discreteBackupSafeSet_subset_terminalBackwardSet h h_b ϕ T N

/-- When `backwardReachableSet h_b ϕ T ⊆ interior (safeSet h)`, the discretized backup safe set
coincides with `backwardReachableSet h_b ϕ T`. -/
theorem discreteBackupSafeSet_eq_backwardReachableSet_of_subset_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {N : ℕ} [NeZero N]
    (hT : 0 ≤ T) (hF : ContDiff ℝ 1 F_b) (hhb : ContDiff ℝ 1 h_b)
    (hcomp : IsCompact (safeSet h_b)) (hreg : RegularValue h_b 0)
    (hϕ : IsFlowOn F_b T ϕ) (hss : IsStrictlySafe F_b (safeSet h_b))
    (hsub : backwardReachableSet h_b ϕ T ⊆ interior (safeSet h)) :
    discreteBackupSafeSet h h_b ϕ T N = backwardReachableSet h_b ϕ T :=
  Dynamics.discreteBackupSafeSet_eq_terminalBackwardSet_of_subset_interior
    hT hF hhb hcomp hreg hϕ hss hsub

/-- Continuity of each discretized backup subconstraint `backupSubconstraint h h_b ϕ T i` when
`h`, `h_b`, and the time-slice flow maps are continuous. -/
theorem continuous_backupSubconstraint {E : Type*} [TopologicalSpace E] {N : ℕ}
    {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hh : Continuous h) (hhb : Continuous h_b)
    (hϕT : Continuous (fun x ↦ ϕ x T))
    (hϕi : ∀ i : Fin N, Continuous (fun x ↦ ϕ x (uniformTimeGrid T N i))) (i : Fin N) :
    Continuous (backupSubconstraint h h_b ϕ T i) := by
  by_cases hi : i.val + 1 = N
  · have heq : backupSubconstraint h h_b ϕ T i = fun x ↦ h_b (ϕ x T) :=
      funext (backupSubconstraint_of_last h h_b ϕ T hi)
    rw [heq]
    exact hhb.comp hϕT
  · have heq : backupSubconstraint h h_b ϕ T i = fun x ↦ h (ϕ x (uniformTimeGrid T N i)) :=
      funext (backupSubconstraint_of_ne h h_b ϕ T hi)
    rw [heq]
    exact hh.comp (hϕi i)

/-- **Compactness of $\hat{\mathcal{B}}$ (`ECC2025.tex`, lines 879–882)**: under the hypotheses of
Lemma 2 (`semigroup_backwardSet`) and continuity of `h`, the discretized backup safe set
`discreteBackupSafeSet h h_b ϕ T N` is compact. -/
theorem isCompact_discreteBackupSafeSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {N : ℕ} [NeZero N]
    (hT : 0 ≤ T) (hF : ContDiff ℝ 1 F_b) (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hcomp : IsCompact (safeSet h_b)) (hreg : RegularValue h_b 0)
    (hϕ : IsFlowOn F_b T ϕ) (hss : IsStrictlySafe F_b (safeSet h_b)) :
    IsCompact (discreteBackupSafeSet h h_b ϕ T N) :=
  Dynamics.isCompact_discreteBackupSafeSet hT hF hh hhb hcomp hreg hϕ hss

/-- **`C¹` regularity of all discretized backup subconstraints (`ECC2025.tex`, lines 885–888)**:
for `0 ≤ T`, `F_b, h, h_b ∈ C¹`, and a two-sided flow `ϕ` on `[-T, T]`, each
`backupSubconstraint h h_b ϕ T i` is `C¹`. -/
theorem contDiff_backupSubconstraint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hF : ContDiff ℝ 1 F_b) (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hϕ : IsFlowOn F_b T ϕ) (i : Fin N) :
    ContDiff ℝ 1 (backupSubconstraint h h_b ϕ T i) :=
  Dynamics.contDiff_backupSubconstraint hT hF hh hhb hϕ i

/-- **Lie derivative of `backupSubconstraint` along `F_b` (`ECC2025.tex`, Eq. (55))**:
pushes forward `L_{F_b} b_i(x)` to `L_{F_b} h_b(ϕ x T)` when `i.val + 1 = N` and to
`L_{F_b} h(ϕ x (uniformTimeGrid T N i))` when `i.val + 1 ≠ N`. -/
theorem lieDeriv_backupSubconstraint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hT : 0 < T) (hF : ContDiff ℝ 1 F_b) (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hϕ : IsFlowOn F_b T ϕ) (i : Fin N) (x : E) :
    lieDeriv (backupSubconstraint h h_b ϕ T i) (F_b x) x =
      if i.val + 1 = N then lieDeriv h_b (F_b (ϕ x T)) (ϕ x T)
      else lieDeriv h (F_b (ϕ x (uniformTimeGrid T N i))) (ϕ x (uniformTimeGrid T N i)) :=
  Dynamics.lieDeriv_backupSubconstraint hT hF hh hhb hϕ i x

end StructuralProperties

/-! ## 3. Backup-Reachable Boundary, Assumption 2, and Safety Filter Set -/

section BackupBoundary

/-- Backup-reachable boundary $\mathcal{C} = \partial \mathcal{S} \cap \mathcal{B}_N$
(`ECC2025.tex`, Eq. (53) line 846). -/
public abbrev backupReachableBoundary := @Dynamics.backupReachableBoundary

/-- Defining equality for `backupReachableBoundary`. -/
theorem backupReachableBoundary_def {E : Type*} [TopologicalSpace E]
    (h h_b : E → ℝ) (ϕ : E → ℝ → E) (T : ℝ) :
    backupReachableBoundary h h_b ϕ T =
      frontier (safeSet h) ∩ backwardReachableSet h_b ϕ T :=
  Dynamics.backupReachableBoundary_def h h_b ϕ T

/-- Membership characterization for `backupReachableBoundary`. -/
theorem mem_backupReachableBoundary_iff {E : Type*} [TopologicalSpace E]
    {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ} {y : E} :
    y ∈ backupReachableBoundary h h_b ϕ T ↔
      y ∈ frontier (safeSet h) ∧ y ∈ backwardReachableSet h_b ϕ T :=
  Dynamics.mem_backupReachableBoundary_iff

/-- Assumption 2 (`ECC2025.tex`, line 849): strict positivity of the Lie
derivative $L_{F_b} h(y) > 0$ at every point $y \in \mathcal{C} = \partial \mathcal{S} \cap
\mathcal{B}_N$. -/
public abbrev BackupBoundaryCondition := @Dynamics.BackupBoundaryCondition

/-- Defining equality for `BackupBoundaryCondition`. -/
theorem backupBoundaryCondition_def {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h h_b : E → ℝ) (F_b : E → E) (ϕ : E → ℝ → E) (T : ℝ) :
    BackupBoundaryCondition h h_b F_b ϕ T =
      (∀ y ∈ backupReachableBoundary h h_b ϕ T, 0 < lieDeriv h (F_b y) y) := rfl

/-- Characterization of `BackupBoundaryCondition`. -/
theorem backupBoundaryCondition_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h h_b : E → ℝ} {F_b : E → E} {ϕ : E → ℝ → E} {T : ℝ} :
    BackupBoundaryCondition h h_b F_b ϕ T ↔
      ∀ y ∈ backupReachableBoundary h h_b ϕ T, 0 < lieDeriv h (F_b y) y := Iff.rfl

/-- Safety-filter constraint set `{u ∈ Uset | -α (b x) ≤ lieDeriv b (f x u) x}`. -/
public abbrev backupFilterSet := @Dynamics.backupFilterSet

/-- Defining equality for `backupFilterSet`. -/
theorem backupFilterSet_def {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (Uset : Set U) (b : E → ℝ) (α : ℝ → ℝ) (x : E) :
    backupFilterSet f Uset b α x =
      {u ∈ Uset | -α (b x) ≤ lieDeriv b (f x u) x} := rfl

/-- Membership characterization for `backupFilterSet`. -/
theorem mem_backupFilterSet_iff {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → U → E} {Uset : Set U} {b : E → ℝ} {α : ℝ → ℝ} {x : E} {u : U} :
    u ∈ backupFilterSet f Uset b α x ↔
      u ∈ Uset ∧ -α (b x) ≤ lieDeriv b (f x u) x :=
  Dynamics.mem_backupFilterSet_iff

end BackupBoundary

/-! ## 4. Repaired Corollary 1 and Safety-Filter Feasibility -/

section RepairedCorollary1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Lifting a CBF certificate for an autonomous closed-loop vector field `x ↦ f x (k x)` to the
open-loop control system `(f, Uset)` whenever `k` takes values in `Uset` on `safeSet b`. -/
theorem IsCBF.of_feedback {U : Type*} {f : E → U → E} {Uset : Set U} {k : E → U} {b : E → ℝ}
    (hcbf : IsCBF (fun x (_ : Unit) ↦ f x (k x)) univ b)
    (hk_mem : ∀ x ∈ safeSet b, k x ∈ Uset) :
    IsCBF f Uset b := by
  rcases hcbf with ⟨hb_c1, α, hα, hspec⟩
  refine ⟨hb_c1, α, hα, fun x hx ε hε ↦ ?_⟩
  obtain ⟨_, _, hlt⟩ := hspec x hx ε hε
  exact ⟨k x, hk_mem x hx, hlt⟩

omit [FiniteDimensional ℝ E] in
private lemma flow_mem_backwardReachableSet
    {F_b : E → E} {h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hF : ContDiff ℝ 1 F_b) (hϕ : IsFlowOn F_b T ϕ)
    (hss_B : IsStrictlySafe F_b (backwardReachableSet h_b ϕ T))
    {x : E} (hx : x ∈ backwardReachableSet h_b ϕ T) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ϕ x τ ∈ backwardReachableSet h_b ϕ T := by
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · simpa only [hϕ.apply_zero x] using hx
  · obtain ⟨⟨z, hz_sol⟩, hz_int⟩ := hss_B x hx
    exact (ODE.eqOn_Icc_of_locallyLipschitzOn hF.locallyLipschitz.locallyLipschitzOn
      (hϕ.isLocalForwardODESol hT x) (hz_sol.restrict_Icc hT)) hτ ▸
      interior_subset (hz_int z hz_sol τ hτ_pos)

private lemma strictLieBoundaryOnZeroSet_backupSubconstraint
    {N : ℕ} [NeZero N] {F_b : E → E} {h h_b : E → ℝ} {ϕ : E → ℝ → E} {T : ℝ}
    (hT : 0 < T) (hF : ContDiff ℝ 1 F_b) (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hreg : RegularValue h 0) (hreg_b : RegularValue h_b 0)
    (hϕ : IsFlowOn F_b T ϕ) (hss_B : IsStrictlySafe F_b (backwardReachableSet h_b ϕ T))
    (hbdry_b : ∀ y ∈ frontier (safeSet h_b), 0 < lieDeriv h_b (F_b y) y)
    (hbc : BackupBoundaryCondition h h_b F_b ϕ T) :
    StrictLieBoundaryOnZeroSet (backupSubconstraint (N := N) h h_b ϕ T) F_b := by
  rw [strictLieBoundaryOnZeroSet_iff]
  intro x hx0 i hi
  have hx_BN : x ∈ backwardReachableSet h_b ϕ T :=
    discreteBackupSafeSet_subset_backwardReachableSet h h_b ϕ T N hx0.ge
  have hbi0 : backupSubconstraint h h_b ϕ T i x = 0 :=
    ((mem_activeSet_iff (backupSubconstraint (N := N) h h_b ϕ T) x i).mp hi).trans hx0
  rw [lieDeriv_backupSubconstraint hT hF hh hhb hϕ i x]
  by_cases hlast : i.val + 1 = N
  · simp only [hlast, ↓reduceIte]
    refine hbdry_b (ϕ x T) ?_
    rw [frontier_safeSet_eq hhb hreg_b]
    simpa [hlast] using hbi0
  · simp only [hlast, ↓reduceIte]
    refine hbc (ϕ x (uniformTimeGrid T N i)) ⟨?_,
      flow_mem_backwardReachableSet hT.le hF hϕ hss_B hx_BN (uniformTimeGrid_mem_Icc hT.le i)⟩
    rw [frontier_safeSet_eq hh hreg]
    simpa [hlast] using hbi0

/-- **Repaired Corollary 1 (`ECC2025.tex`, line 867, closed-loop `C¹` formulation)**:
matches `ECC2025.tex:868` directly (`F_b, h, h_b ∈ C¹`) by assuming
`ContDiff ℝ 1 (fun x ↦ f x (k_b x))` without requiring a normed vector space structure on `U` or
separate `C¹` regularity of `f` and `k_b`. -/
theorem isCBF_smoothedBackupBarrier_of_closedLoopC1 {U : Type*}
    {N : ℕ} (hN : 2 ≤ N)
    {f : E → U → E} {Uset : Set U} {k_b : E → U} {h h_b : E → ℝ}
    {ϕ : E → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hF_c1 : ContDiff ℝ 1 (fun x ↦ f x (k_b x)))
    (hkb_mem : ∀ x ∈ @discreteBackupSafeSet E h h_b ϕ T N ⟨by omega⟩, k_b x ∈ Uset)
    (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hcomp_b : IsCompact (safeSet h_b))
    (hreg : RegularValue h 0) (hreg_b : RegularValue h_b 0)
    (hϕ : IsFlowOn (fun x ↦ f x (k_b x)) T ϕ)
    (hss_b : IsStrictlySafe (fun x ↦ f x (k_b x)) (safeSet h_b))
    (hbdry_b : ∀ y ∈ frontier (safeSet h_b), 0 < lieDeriv h_b (f y (k_b y)) y)
    (hbc : BackupBoundaryCondition h h_b (fun x ↦ f x (k_b x)) ϕ T) :
    ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF f Uset (smoothedBackupBarrier h h_b ϕ T N θ) := by
  have _ : NeZero N := ⟨by omega⟩
  have hss_B : IsStrictlySafe (fun x ↦ f x (k_b x)) (backwardReachableSet h_b ϕ T) :=
    (semigroup_backwardSet hT.le hF_c1 hhb hcomp_b hreg_b hϕ hss_b).2
  have hstrict :
      StrictLieBoundaryOnZeroSet (backupSubconstraint (N := N) h h_b ϕ T)
        (fun x ↦ f x (k_b x)) :=
    strictLieBoundaryOnZeroSet_backupSubconstraint hT hF_c1 hh hhb hreg hreg_b hϕ hss_B
      hbdry_b hbc
  obtain ⟨θ₀, hθ₀, hθ_cbf⟩ := isCBF_softMin_compact_openLoop hF_c1.locallyLipschitz
    (contDiff_backupSubconstraint hT.le hF_c1 hh hhb hϕ)
    (isCompact_discreteBackupSafeSet hT.le hF_c1 hh hhb hcomp_b hreg_b hϕ hss_b)
    hkb_mem hstrict
  exact ⟨θ₀ + 1, by linarith, fun θ hθ ↦ hθ_cbf θ (by linarith)⟩

/-- **Repaired Corollary 1 (`ECC2025.tex`, line 867, regular-value formulation)**:
for `2 ≤ N`, `0 < T`, `C¹` dynamics `f`, `C¹` backup controller `k_b` mapping
`discreteBackupSafeSet h h_b ϕ T N` into `Uset`, `C¹` barriers `h, h_b` with `safeSet h_b` compact
and `0` a regular value of both `h` and `h_b`, a two-sided flow `ϕ` of `F_b(x) = f(x, k_b(x))` on
`[-T, T]`, strict safety of `F_b` w.r.t. `safeSet h_b` with `L_{F_b} h_b > 0` on `∂ S_b`, and
`BackupBoundaryCondition h h_b F_b ϕ T`, there exists `θ_star > 0` such that
`smoothedBackupBarrier h h_b ϕ T N θ` is a CBF for `(f, Uset)` for every `θ ≥ θ_star`. -/
theorem isCBF_smoothedBackupBarrier_of_regularValue {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} (hN : 2 ≤ N)
    {f : E → U → E} {Uset : Set U} {k_b : E → U} {h h_b : E → ℝ}
    {ϕ : E → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1 (fun p : E × U ↦ f p.1 p.2))
    (hkb : ContDiff ℝ 1 k_b)
    (hkb_mem : ∀ x ∈ @discreteBackupSafeSet E h h_b ϕ T N ⟨by omega⟩, k_b x ∈ Uset)
    (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hcomp_b : IsCompact (safeSet h_b))
    (hreg : RegularValue h 0) (hreg_b : RegularValue h_b 0)
    (hϕ : IsFlowOn (fun x ↦ f x (k_b x)) T ϕ)
    (hss_b : IsStrictlySafe (fun x ↦ f x (k_b x)) (safeSet h_b))
    (hbdry_b : ∀ y ∈ frontier (safeSet h_b), 0 < lieDeriv h_b (f y (k_b y)) y)
    (hbc : BackupBoundaryCondition h h_b (fun x ↦ f x (k_b x)) ϕ T) :
    ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF f Uset (smoothedBackupBarrier h h_b ϕ T N θ) := by
  have _ : NeZero N := ⟨by omega⟩
  exact Dynamics.isCBF_smoothedBackupBarrier_of_regularValue hT hf hkb hkb_mem hh hhb
    hcomp_b hreg hreg_b hϕ hss_b hbdry_b hbc

/-- **Repaired Corollary 1 (`ECC2025.tex`, line 867, zero-level Lie derivative formulation)**:
derives `RegularValue h_b 0`, `IsStrictlySafe F_b (safeSet h_b)`, and strict boundary positivity
on `∂ S_b` automatically from `∀ y, h_b y = 0 → 0 < lieDeriv h_b (f y (k_b y)) y`. -/
theorem isCBF_smoothedBackupBarrier {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {N : ℕ} (hN : 2 ≤ N)
    {f : E → U → E} {Uset : Set U} {k_b : E → U} {h h_b : E → ℝ}
    {ϕ : E → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ 1 (fun p : E × U ↦ f p.1 p.2))
    (hkb : ContDiff ℝ 1 k_b)
    (hkb_mem : ∀ x ∈ @discreteBackupSafeSet E h h_b ϕ T N ⟨by omega⟩, k_b x ∈ Uset)
    (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hcomp_b : IsCompact (safeSet h_b))
    (hreg : RegularValue h 0)
    (hϕ : IsFlowOn (fun x ↦ f x (k_b x)) T ϕ)
    (hpos_b : ∀ y : E, h_b y = 0 → 0 < lieDeriv h_b (f y (k_b y)) y)
    (hbc : BackupBoundaryCondition h h_b (fun x ↦ f x (k_b x)) ϕ T) :
    ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF f Uset (smoothedBackupBarrier h h_b ϕ T N θ) := by
  have _ : NeZero N := ⟨by omega⟩
  exact Dynamics.isCBF_smoothedBackupBarrier hT hf hkb hkb_mem hh hhb hcomp_b hreg hϕ
    hpos_b hbc

omit [FiniteDimensional ℝ E] in
/-- **Uniform feasibility of the CBF safety-filter constraint (`ECC2025.tex`, Eq. (5))**:
if `b` is a CBF for `(f, Uset)`, then there exists a class-$\mathcal{K}$ gain `α` such that for
every state `x ∈ safeSet b` and every slack `ε > 0`, the feasible control set
`{u ∈ Uset | -α (b x) - ε < lieDeriv b (f x u) x}` is nonempty. -/
theorem feasibleControlSet_nonempty_of_isCBF {U : Type*}
    {f : E → U → E} {Uset : Set U} {b : E → ℝ} (hcbf : IsCBF f Uset b) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet b, ∀ ε > 0,
      {u ∈ Uset | -α (b x) - ε < lieDeriv b (f x u) x}.Nonempty :=
  Dynamics.feasibleControlSet_nonempty_of_isCBF hcbf

omit [FiniteDimensional ℝ E] in
/-- **Exact feasibility of the CBF safety-filter constraint for compact input sets
(`ECC2025.tex`, Eq. (5))**: when `Uset` is compact and nonempty and `u ↦ f x u` is continuous on
`Uset` for each `x ∈ safeSet b`, a CBF admits a class-$\mathcal{K}$ gain `α` such that the
unslackened feasible control set `{u ∈ Uset | -α (b x) ≤ lieDeriv b (f x u) x}` is nonempty. -/
theorem feasibleControlSet_nonempty_of_isCompact_of_isCBF {U : Type*} [TopologicalSpace U]
    {f : E → U → E} {Uset : Set U} {b : E → ℝ} (hcbf : IsCBF f Uset b)
    (hU_comp : IsCompact Uset) (hU_ne : Uset.Nonempty)
    (hf_cont : ∀ x ∈ safeSet b, ContinuousOn (fun u ↦ f x u) Uset) :
    ∃ α, ODE.IsClassK α ∧ ∀ x ∈ safeSet b,
      {u ∈ Uset | -α (b x) ≤ lieDeriv b (f x u) x}.Nonempty :=
  Dynamics.feasibleControlSet_nonempty_of_isCompact_of_isCBF hcbf hU_comp hU_ne hf_cont

/-- **Linear-gain recipe and a priori safety-filter feasibility for smoothed backup CBFs
(`ECC2025.tex`, lines 922–926 and Eq. (40))**: under the hypotheses of
`isCBF_smoothedBackupBarrier_of_closedLoopC1`, there exist `ε, M, r, d > 0` such that for all
`θ > thetaStarCompact N ε r M d` and all `γ > 0` with
`gammaStarRepaired N ε θ (softMinNegRateBound (backupSubconstraint (N := N) h h_b ϕ T)
(fun x ↦ f x (k_b x)) θ) ≤ γ`, `s ↦ γ * s` is class $\mathcal{K}$ and `k_b x` witnesses
nonemptiness of `backupFilterSet f Uset (smoothedBackupBarrier h h_b ϕ T N θ) (fun s ↦ γ * s) x`
for every `x ∈ smoothedBackupSafeSet h h_b ϕ T N θ`. -/
theorem linearCBF_smoothedBackupBarrier_of_regularValue {U : Type*}
    {N : ℕ} (hN : 2 ≤ N)
    {f : E → U → E} {Uset : Set U} {k_b : E → U} {h h_b : E → ℝ}
    {ϕ : E → ℝ → E} {T : ℝ} (hT : 0 < T)
    (hF_c1 : ContDiff ℝ 1 (fun x ↦ f x (k_b x)))
    (hkb_mem : ∀ x ∈ @discreteBackupSafeSet E h h_b ϕ T N ⟨by omega⟩, k_b x ∈ Uset)
    (hh : ContDiff ℝ 1 h) (hhb : ContDiff ℝ 1 h_b)
    (hcomp_b : IsCompact (safeSet h_b))
    (hreg : RegularValue h 0) (hreg_b : RegularValue h_b 0)
    (hϕ : IsFlowOn (fun x ↦ f x (k_b x)) T ϕ)
    (hss_b : IsStrictlySafe (fun x ↦ f x (k_b x)) (safeSet h_b))
    (hbdry_b : ∀ y ∈ frontier (safeSet h_b), 0 < lieDeriv h_b (f y (k_b y)) y)
    (hbc : BackupBoundaryCondition h h_b (fun x ↦ f x (k_b x)) ϕ T) :
    ∃ ε M r d : ℝ, 0 < ε ∧ 0 < M ∧ 0 < r ∧ 0 < d ∧
      ∀ θ > thetaStarCompact N ε r M d, ∀ γ > (0 : ℝ),
        gammaStarRepaired N ε θ
          (softMinNegRateBound (backupSubconstraint (N := N) h h_b ϕ T)
            (fun x ↦ f x (k_b x)) θ) ≤ γ →
        ODE.IsClassK (fun s ↦ γ * s) ∧
          ∀ x ∈ smoothedBackupSafeSet h h_b ϕ T N θ,
            k_b x ∈ backupFilterSet f Uset (smoothedBackupBarrier h h_b ϕ T N θ)
              (fun s ↦ γ * s) x ∧
            (backupFilterSet f Uset (smoothedBackupBarrier h h_b ϕ T N θ)
              (fun s ↦ γ * s) x).Nonempty := by
  have _ : NeZero N := ⟨by omega⟩
  let b : Fin N → E → ℝ := backupSubconstraint (N := N) h h_b ϕ T
  let F_b : E → E := fun x ↦ f x (k_b x)
  have hb_c1 : ∀ i : Fin N, ContDiff ℝ 1 (b i) :=
    contDiff_backupSubconstraint hT.le hF_c1 hh hhb hϕ
  have hcomp_B : IsCompact {x : E | 0 ≤ pointwiseMin b x} :=
    isCompact_discreteBackupSafeSet hT.le hF_c1 hh hhb hcomp_b hreg_b hϕ hss_b
  have hss_B : IsStrictlySafe F_b (backwardReachableSet h_b ϕ T) :=
    (semigroup_backwardSet hT.le hF_c1 hhb hcomp_b hreg_b hϕ hss_b).2
  have hstrict : StrictLieBoundaryOnZeroSet b F_b :=
    strictLieBoundaryOnZeroSet_backupSubconstraint hT hF_c1 hh hhb hreg hreg_b hϕ hss_B
      hbdry_b hbc
  obtain ⟨ε, M, r, d, hε, hM, hr, hd, hbounds⟩ :=
    exists_epsTube_partitionBounds hcomp_B hb_c1 hF_c1.continuous hstrict
  refine ⟨ε, M, r, d, hε, hM, hr, hd, fun θ hθ γ hγ_pos hγ_ge ↦ ?_⟩
  refine ⟨(linearCBF_ineq_of_partitionBounds hF_c1.continuous hb_c1 hcomp_B hε hM hr hd
      hbounds hθ hγ_pos hγ_ge).1, ?_⟩
  exact feasible_linear_cbfSafetyFilter_of_partitionBounds hF_c1.continuous hb_c1 hcomp_B
    hkb_mem hε hM hr hd hbounds hθ hγ_pos hγ_ge

end RepairedCorollary1

end Papers.arxiv_2511_13499
