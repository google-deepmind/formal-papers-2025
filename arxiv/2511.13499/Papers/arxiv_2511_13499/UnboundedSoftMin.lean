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

public import Papers.arxiv_2511_13499.CompactSoftMin
public import PaperLib.Optimization.Control.UnboundedSoftMin

/-!
# Uniform Extended CBF Thresholds for Soft-Min Barriers on Unbounded Sets

Formalization of Section III.C (`General Case`, Assumption 1, Remark 5, and
Theorem 4) of Anil Alan and Bart De Schutter, "Uniform Feasibility
For Smoothed Backup Control Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Core/tail tube decomposition**: `coreTube` and `tailTube` (`ECC2025.tex`, line 642),
   membership lemmas, `coreTube_union_tailTube`, and `isCompact_coreTube`.
2. **Tail growth assumptions & exponential domination**: `UnboundedTailAssumption`
   (`ECC2025.tex`, Assumption 1), `TailExponentialDomination` (repairing Eq. (46)),
   `tailExponentialDomination_of_p_eq_zero`, and `tailExponentialDomination_of_superlog_gap`.
3. **Unique-active-index tail condition**: `tailGap_of_unique_active` and its tail-tube
   corollary `tailGap_of_unique_active_tailTube` (Remark 5, lines 695–703).
4. **Repaired Theorem 4**: `isECBF_softMin_general`, its $p = 0$
   specialization `isECBF_softMin_general_of_p_eq_zero`, the feedback lifting lemma
   `IsECBF.of_feedback`, and the open-loop control system corollary
   `isECBF_softMin_general_openLoop`.

## Main declarations

* `Papers.arxiv_2511_13499.coreTube`, `Papers.arxiv_2511_13499.tailTube`,
  `Papers.arxiv_2511_13499.coreTube_union_tailTube`,
  `Papers.arxiv_2511_13499.isCompact_coreTube`.
* `Papers.arxiv_2511_13499.UnboundedTailAssumption`,
  `Papers.arxiv_2511_13499.TailExponentialDomination`,
  `Papers.arxiv_2511_13499.tailExponentialDomination_of_p_eq_zero`,
  `Papers.arxiv_2511_13499.tailExponentialDomination_of_superlog_gap`.
* `Papers.arxiv_2511_13499.tailGap_of_unique_active`,
  `Papers.arxiv_2511_13499.tailGap_of_unique_active_tailTube`.
* `Papers.arxiv_2511_13499.isECBF_softMin_general`,
  `Papers.arxiv_2511_13499.isECBF_softMin_general_of_p_eq_zero`,
  `Papers.arxiv_2511_13499.IsECBF.of_feedback`,
  `Papers.arxiv_2511_13499.isECBF_softMin_general_openLoop`.

## Source correspondence

* Source file: `ECC2025.tex`.
* Section III.C (lines 636–770, Remark 5 lines 695–703): `coreTube`, `tailTube`,
  `UnboundedTailAssumption`,
  `tailGap_of_unique_active`, `tailGap_of_unique_active_tailTube`, `isECBF_softMin_general`,
  `isECBF_softMin_general_openLoop`.

## Formalization Notes

1. **Tail domination repair (Eq. (46), lines 739–744, `TailExponentialDomination`)**:
   on the tail $\|x\| > R$, $(1 + \|x\|)^p \le (1 + R)^p$ reverses direction when $p > 0$, so
   `isECBF_softMin_general` includes `TailExponentialDomination A` (which holds automatically when
   $p = 0$ via `tailExponentialDomination_of_p_eq_zero`, or when $\eta(r) / \log(1 + r) \to \infty$
   via `tailExponentialDomination_of_superlog_gap`).
2. **Remark 5 sphere boundary (`R` vs. `R + 1`)**: `tailGap_of_unique_active` takes the
   unique-active hypothesis on $\{x \in T_\varepsilon \mid \|x\| \ge R\}$ so that the minimum
   gap over the compact annulus $\{x \in T_\varepsilon \mid R \le \|x\| \le R_1\}$ stays
   strictly positive; `tailGap_of_unique_active_tailTube` takes the literal `tailTube h ε R`
   hypothesis ($R < \|x\|$) and concludes the $\eta$ bound on `tailTube h ε (R + 1)`.
3. **Counterexample and joint witness**: see `Papers.arxiv_2511_13499.UnboundedCounterexamples`
   for `counterexample_unbounded_slow_gap` and `witness_unboundedSoftMin_fin2`.
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace Metric Set Topology

/-! ## 1. Core and Tail Decomposition of the $\varepsilon$-Tube -/

section CoreAndTail

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]

/-- Compact core region $T_\varepsilon \cap B_R = \{x \in T_\varepsilon \mid \|x\| \le R\}$
(`ECC2025.tex`, Section III.C, line 642). -/
public noncomputable abbrev coreTube := @Dynamics.coreTube

/-- Defining equality for `coreTube`. -/
theorem coreTube_def (h : Fin N → E → ℝ) (ε R : ℝ) :
    coreTube h ε R = epsTube h ε ∩ Metric.closedBall 0 R :=
  Dynamics.coreTube_def h ε R

/-- Membership characterization for `coreTube`. -/
theorem mem_coreTube_iff {h : Fin N → E → ℝ} {ε R : ℝ} {x : E} :
    x ∈ coreTube h ε R ↔ x ∈ epsTube h ε ∧ ‖x‖ ≤ R :=
  Dynamics.mem_coreTube_iff

/-- Unbounded tail region
$T_\varepsilon \cap B_R^{\mathrm{c}} = \{x \in T_\varepsilon \mid \|x\| > R\}$
(`ECC2025.tex`, Section III.C, line 642). -/
public noncomputable abbrev tailTube := @Dynamics.tailTube

/-- Defining equality for `tailTube`. -/
theorem tailTube_def (h : Fin N → E → ℝ) (ε R : ℝ) :
    tailTube h ε R = epsTube h ε ∩ (Metric.closedBall 0 R)ᶜ :=
  Dynamics.tailTube_def h ε R

/-- Membership characterization for `tailTube`. -/
theorem mem_tailTube_iff {h : Fin N → E → ℝ} {ε R : ℝ} {x : E} :
    x ∈ tailTube h ε R ↔ x ∈ epsTube h ε ∧ R < ‖x‖ :=
  Dynamics.mem_tailTube_iff

/-- Decomposition
$T_\varepsilon = (T_\varepsilon \cap B_R) \cup (T_\varepsilon \cap B_R^{\mathrm{c}})$
(`ECC2025.tex`, Section III.C, line 642). -/
theorem coreTube_union_tailTube (h : Fin N → E → ℝ) (ε R : ℝ) :
    coreTube h ε R ∪ tailTube h ε R = epsTube h ε :=
  Dynamics.coreTube_union_tailTube h ε R

/-- Disjointness of `coreTube` and `tailTube`. -/
theorem disjoint_coreTube_tailTube (h : Fin N → E → ℝ) (ε R : ℝ) :
    Disjoint (coreTube h ε R) (tailTube h ε R) :=
  Dynamics.disjoint_coreTube_tailTube h ε R

/-- In a finite-dimensional normed space, `coreTube h ε R` is compact whenever each `h i` is
continuous. -/
theorem isCompact_coreTube [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : Fin N → E → ℝ}
    (hh : ∀ i, Continuous (h i)) (ε R : ℝ) :
    IsCompact (coreTube h ε R) :=
  Dynamics.isCompact_coreTube hh ε R

end CoreAndTail

/-! ## 2. Unbounded Tail Assumptions and Exponential Domination -/

section TailAssumptions

/-- Growth and radial-separation conditions on the tail region $T_\varepsilon \cap B_R^{\mathrm{c}}$
(`ECC2025.tex`, Assumption 1, lines 661–678). -/
public abbrev UnboundedTailAssumption := @Dynamics.UnboundedTailAssumption

section Domination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}

/-- Uniform exponential domination of polynomial growth $(1 + r)^p$ by $e^{-\theta_0 \eta(r)}$
on $[R, \infty)$ for some $\theta_0 > 0$, repairing Eq. (46) of
`ECC2025.tex`. -/
public abbrev TailExponentialDomination := @Dynamics.TailExponentialDomination

/-- Defining equality for `TailExponentialDomination`. -/
theorem tailExponentialDomination_def (A : UnboundedTailAssumption h F) :
    TailExponentialDomination A =
      (∃ θ₀ > (0 : ℝ), ∃ B : ℝ, ∀ r ≥ A.R,
        (1 + r) ^ A.p * Real.exp (-θ₀ * A.η r) ≤ B) :=
  Dynamics.tailExponentialDomination_def A

/-- Characterization of `TailExponentialDomination`. -/
theorem tailExponentialDomination_iff {A : UnboundedTailAssumption h F} :
    TailExponentialDomination A ↔
      ∃ θ₀ > (0 : ℝ), ∃ B : ℝ, ∀ r ≥ A.R,
        (1 + r) ^ A.p * Real.exp (-θ₀ * A.η r) ≤ B :=
  Dynamics.tailExponentialDomination_iff

/-- When $p = 0$ (uniformly bounded inactive Lie derivatives on the tail),
`TailExponentialDomination` holds automatically. -/
theorem tailExponentialDomination_of_p_eq_zero {A : UnboundedTailAssumption h F}
    (hp : A.p = 0) : TailExponentialDomination A :=
  Dynamics.tailExponentialDomination_of_p_eq_zero hp

/-- When $\eta(r) / \log(1 + r) \to \infty$ as $r \to \infty$, `TailExponentialDomination` holds
for every $p \ge 0$. -/
theorem tailExponentialDomination_of_superlog_gap {A : UnboundedTailAssumption h F}
    (hsuper : Tendsto (fun r ↦ A.η r / Real.log (1 + r)) atTop atTop) :
    TailExponentialDomination A :=
  Dynamics.tailExponentialDomination_of_superlog_gap hsuper

end Domination

end TailAssumptions

/-! ## 3. Unique-Active-Index Condition on the Tail (Remark 5) -/

section UniqueActiveTail

variable {E : Type*} [NormedAddCommGroup E]

/-- **Remark 5 (`ECC2025.tex`, lines 695–703)**: if a single constraint index $i^*$ is uniquely
active throughout $\{x \in T_\varepsilon \mid \|x\| \ge R\}$ and every gap $h_j(x) - h_{i^*}(x)$
($j \ne i^*$) tends to $+\infty$ as $\|x\| \to \infty$ along the tail, then there exists a
nondecreasing function $\eta : [R, \infty) \to \mathbb{R}_{>0}$ with $\eta(r) \to \infty$
satisfying Assumption 1(a). -/
theorem tailGap_of_unique_active [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] {h : Fin N → E → ℝ}
    (hh : ∀ i, Continuous (h i)) {ε R : ℝ} (hR : 0 < R) (iStar : Fin N)
    (huniq : ∀ x ∈ epsTube h ε, R ≤ ‖x‖ → activeSet h x = {iStar})
    (hcoercive : ∀ j ≠ iStar, ∀ M : ℝ, ∃ R₁ : ℝ,
      ∀ x ∈ tailTube h ε R, R₁ ≤ ‖x‖ → M ≤ h j x - h iStar x) :
    ∃ η : ℝ → ℝ,
      (∀ r ≥ R, 0 < η r) ∧
      MonotoneOn η (Set.Ici R) ∧
      Tendsto η atTop atTop ∧
      ∀ x ∈ tailTube h ε R, ∀ j ∈ inactiveSet h x, η ‖x‖ ≤ gap h j x :=
  Dynamics.tailGap_of_unique_active hh hR iStar huniq hcoercive

/-- **Remark 5 (`ECC2025.tex`, lines 695–703, literal `tailTube` formulation)**: if `iStar` is
uniquely active on `tailTube h ε R` (`R < ‖x‖`) and every off-index gap $h_j(x) - h_{i^*}(x)$
is radially coercive along `tailTube h ε R`, then the conclusion of `tailGap_of_unique_active`
holds on `tailTube h ε (R + 1)`. -/
theorem tailGap_of_unique_active_tailTube [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] {h : Fin N → E → ℝ}
    (hh : ∀ i, Continuous (h i)) {ε R : ℝ} (hR : 0 ≤ R) (iStar : Fin N)
    (huniq : ∀ x ∈ tailTube h ε R, activeSet h x = {iStar})
    (hcoercive : ∀ j ≠ iStar, ∀ M : ℝ, ∃ R₁ : ℝ,
      ∀ x ∈ tailTube h ε R, R₁ ≤ ‖x‖ → M ≤ h j x - h iStar x) :
    ∃ η : ℝ → ℝ,
      (∀ r ≥ R + 1, 0 < η r) ∧
      MonotoneOn η (Set.Ici (R + 1)) ∧
      Tendsto η atTop atTop ∧
      ∀ x ∈ tailTube h ε (R + 1), ∀ j ∈ inactiveSet h x, η ‖x‖ ≤ gap h j x :=
  Dynamics.tailGap_of_unique_active_tailTube hh hR iStar huniq hcoercive

end UniqueActiveTail

/-! ## 4. Repaired Theorem 4 for General Unbounded Safe Sets -/

section UnboundedThreshold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Repaired Theorem 4**: on a general (possibly unbounded) safe set
with `C¹` constraints `h i`, locally Lipschitz closed-loop vector field `F`, strictly positive
active Lie derivatives on `{x | pointwiseMin h x = 0}`, and `A : UnboundedTailAssumption h F`
satisfying `TailExponentialDomination A`, there exists `θ_star > 0` such that for all
`θ > θ_star`, `softMin h θ` is an extended CBF. -/
theorem isECBF_softMin_general {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hpos : StrictLieBoundaryOnZeroSet h F)
    (A : UnboundedTailAssumption h F)
    (hdom : TailExponentialDomination A) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsECBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) :=
  Dynamics.isECBF_softMin_general hF hh hpos A hdom

/-- Specialization of `isECBF_softMin_general` to $p = 0$ (uniformly bounded inactive Lie
derivatives on the tail). -/
theorem isECBF_softMin_general_of_p_eq_zero {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hpos : StrictLieBoundaryOnZeroSet h F)
    (A : UnboundedTailAssumption h F) (hp : A.p = 0) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsECBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) :=
  Dynamics.isECBF_softMin_general_of_p_eq_zero hF hh hpos A hp

end UnboundedThreshold

section FeedbackLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lifting a closed-loop extended CBF certificate under feedback `k : E → U` to the open-loop
control system `(f, Uset)` whenever `k` maps `safeSet b` into `Uset`. -/
theorem IsECBF.of_feedback {U : Type*} {f : E → U → E} {Uset : Set U} {k : E → U} {b : E → ℝ}
    (hclosed : IsECBF (fun x (_ : Unit) ↦ f x (k x)) univ b)
    (hk_mem : ∀ x ∈ safeSet b, k x ∈ Uset) :
    IsECBF f Uset b :=
  Dynamics.IsECBF.of_feedback hclosed hk_mem

end FeedbackLift

section UnboundedThresholdOpenLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 4 (`ECC2025.tex`, lines 706–710, open-loop control system Eq. (1))**: on a
general (possibly unbounded) safe set with `C¹` constraints `h i`, an admissible feedback controller
`k : E → U` mapping `safeSet (pointwiseMin h)` into `Uset` with `F x = f x (k x)` locally
Lipschitz, strictly positive active Lie derivatives on `{x | pointwiseMin h x = 0}`, and
`A : UnboundedTailAssumption h F` satisfying `TailExponentialDomination A`, there exists
`θ_star > 0` such that for all `θ > θ_star`, `softMin h θ` is an extended CBF for `(f, Uset)`. -/
theorem isECBF_softMin_general_openLoop {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U}
    {h : Fin N → E → ℝ}
    (hF : LocallyLipschitz (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hpos : StrictLieBoundaryOnZeroSet h (fun x ↦ f x (k x)))
    (A : UnboundedTailAssumption h (fun x ↦ f x (k x)))
    (hdom : TailExponentialDomination A) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsECBF f Uset (softMin h θ) :=
  Dynamics.isECBF_softMin_general_openLoop hF hh hk_mem hpos A hdom

end UnboundedThresholdOpenLoop

end Papers.arxiv_2511_13499
