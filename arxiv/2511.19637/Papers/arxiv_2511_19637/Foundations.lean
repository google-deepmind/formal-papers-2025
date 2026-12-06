module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage

import Mathlib.Tactic.Abel

/-!
# Foundations, Problem Setting, and Conjecture for Extended Douglas–Rachford Splitting

Formalization under standard Lean axioms of the preliminaries, problem setting, fixed-point
characterization, unconditional convergence region definitions, and open conjecture from Sections 2,
3, and 7 of Max Nilsson, Anton Åkerman, and Pontus Giselsson,
"Extending Douglas-Rachford Splitting for Convex Optimization" (`arXiv:2511.19637v2`).

## Main declarations

- **Function and operator classes**: `inGamma0_zero`, `inGamma0_charIndicator_singleton`,
  `isMaximalMonotone_subdifferential_of_inGamma0`,
  `resolvent_subdifferential_eq_proximalOp_of_inGamma0`, `maximalMonotoneSet`,
  `closedProperConvexSet`, `subdifferentialOpSet`, `subdifferentialOpSet_subset_maximalMonotoneSet`,
  `argminSet`, `mem_argminSet_iff_forall_le`, `mem_argminSet_iff_isMinOn`,
  `argminSet_eq_zeroSet_subdifferential`.
- **Bregman-type distance**: `subgradientBregman`, `coe_subgradientBregman`,
  `subgradientBregman_three_point`, `subgradientBregman_two_point`, `subgradientBregman_nonneg`,
  `resolvent_subdifferential_mem_effectiveDomain`.
- **Extended Douglas–Rachford splitting and fixed points**: `edrX1`, `edrX2`, `edrStep`,
  `edrZSeq`, `edrX1Seq`, `edrX2Seq`, `edrTripleSeq`, `tripleToPiLp`, `edrPiLpSeq`,
  `extendedDRFix`, `mem_fixedPoints_edrStep_iff`,
  `mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix`.
- **Unconditional convergence, parameter regions, and conjecture**: `TendstoWeakTriple`,
  `ConvergesUnconditionally`, `uncondConvRegion`, `paramRegionS1`, `paramRegionS2`,
  `ryuMonotoneRegion`, `mem_paramRegionS1_union_paramRegionS2_iff`,
  `paramRegionS1_inter_paramRegionS2_eq_ryuMonotoneRegion`,
  `lt_four_mul_div_of_mem_union`, `ReversedMixedUnconditionalConvergenceConjecture`.

## Source correspondence

Anchored to `sections/`:
- `2_Preliminaries.tex`:
  - Eq. (6): `maximalMonotoneSet`, `closedProperConvexSet`,
    `subdifferentialOpSet`, `subdifferentialOpSet_subset_maximalMonotoneSet`, `argminSet`.
  - Definition 2.1: `subgradientBregman`, `coe_subgradientBregman`.
  - Lemma 2.1: `subgradientBregman_three_point`.
  - Lemma 2.2: `subgradientBregman_two_point`.
  - Lemma 2.3: `subgradientBregman_nonneg`.
- `3_Problem_setting.tex`:
  - Algorithm 1: `edrX1`, `edrX2`, `edrStep`, `edrZSeq`, `edrX1Seq`, `edrX2Seq`,
    `edrTripleSeq`, `edrPiLpSeq`.
  - Definition 3.1: `extendedDRFix`.
  - Proposition 3.1: `mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix`.
  - Definition 3.2 and definitions of $S(\mathcal{C})$ and $S^{(i)}$:
    `TendstoWeakTriple`, `ConvergesUnconditionally`, `uncondConvRegion`,
    `paramRegionS1`, `paramRegionS2`, `ryuMonotoneRegion`,
    `mem_paramRegionS1_union_paramRegionS2_iff`,
    `paramRegionS1_inter_paramRegionS2_eq_ryuMonotoneRegion`.
- `7_Conclusions.tex`:
  - Conjecture 7.1: `ReversedMixedUnconditionalConvergenceConjecture`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Closed Proper Convex Functions and Operator Classes -/

section FunctionAndOperatorClasses

/-- The identically zero function $f \equiv 0$ belongs to $\Gamma_0(H)$. -/
theorem inGamma0_zero {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H] :
    VariationalAnalysis.InGamma0 (0 : H → EReal) := by
  refine VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, lowerSemicontinuous_const, ?_⟩
  intro p hp q hq a b ha hb _
  simp only [Pi.zero_apply, Set.mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

/-- On a $T_1$ topological vector space, the indicator $\iota_{\{x_0\}}$ of a singleton belongs
to $\Gamma_0(H)$. -/
theorem inGamma0_charIndicator_singleton {H : Type*} [TopologicalSpace H] [T1Space H]
    [AddCommMonoid H] [Module ℝ H] (x₀ : H) :
    VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator ({x₀} : Set H)) :=
  VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨⟨x₀, Set.mem_singleton x₀⟩, isClosed_singleton, convex_singleton x₀⟩

/-- The subdifferential $\partial f$ of a function $f \in \Gamma_0(H)$ on a real Hilbert space
is maximally monotone. -/
theorem isMaximalMonotone_subdifferential_of_inGamma0 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) f) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous

/-- For $f \in \Gamma_0(H)$ on a real Hilbert space and $\alpha > 0$, the resolvent
$J_{\alpha \partial f}$ agrees with the proximal operator $\mathrm{prox}_{\alpha f}$. -/
theorem resolvent_subdifferential_eq_proximalOp_of_inGamma0 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {α : ℝ} (hα : 0 < α) (z : H) :
    MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) f) α z =
      VariationalAnalysis.proximalOp f ⟨α, hα.le⟩ z :=
  MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hα z

/-- The set $\mathcal{A}$ of all maximally monotone operators on $H$. -/
@[expose] def maximalMonotoneSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Set (H → Set H) := {A | MonotoneOperator.IsMaximalMonotone A}
/-- Definitional unfolding of `maximalMonotoneSet`. -/
theorem maximalMonotoneSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    maximalMonotoneSet H = {A | MonotoneOperator.IsMaximalMonotone A} := rfl
/-- Membership characterization for `maximalMonotoneSet`. -/
@[simp, grind =]
theorem mem_maximalMonotoneSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} :
    A ∈ maximalMonotoneSet H ↔ MonotoneOperator.IsMaximalMonotone A := Iff.rfl

/-- The set $\mathcal{F}$ of all closed, proper, and convex functions $f : H \to \mathbb{R} \cup
\{+\infty\}$, i.e. $\Gamma_0(H)$. -/
@[expose] def closedProperConvexSet (H : Type*) [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H] :
    Set (H → EReal) := {f | VariationalAnalysis.InGamma0 f}
/-- Definitional unfolding of `closedProperConvexSet`. -/
theorem closedProperConvexSet_def (H : Type*) [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H] :
    closedProperConvexSet H = {f | VariationalAnalysis.InGamma0 f} := rfl
/-- Membership characterization for `closedProperConvexSet`. -/
@[simp, grind =]
theorem mem_closedProperConvexSet_iff {H : Type*} [TopologicalSpace H] [AddCommMonoid H]
    [SMul ℝ H] {f : H → EReal} :
    f ∈ closedProperConvexSet H ↔ VariationalAnalysis.InGamma0 f := Iff.rfl

/-- The set $\partial\mathcal{F}$ of subdifferential operators of closed proper convex functions
on $H$. -/
@[expose] def subdifferentialOpSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Set (H → Set H) :=
  {A | ∃ f ∈ closedProperConvexSet H, A = TauCeti.subdifferential (innerₗ H) f}
/-- Definitional unfolding of `subdifferentialOpSet`. -/
theorem subdifferentialOpSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    subdifferentialOpSet H =
      {A | ∃ f ∈ closedProperConvexSet H, A = TauCeti.subdifferential (innerₗ H) f} := rfl
/-- Membership characterization for `subdifferentialOpSet`. -/
@[simp, grind =]
theorem mem_subdifferentialOpSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} :
    A ∈ subdifferentialOpSet H ↔
      ∃ f : H → EReal, VariationalAnalysis.InGamma0 f ∧
        A = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

/-- Every subdifferential operator of a closed proper convex function on a real Hilbert space is
maximally monotone: $\partial\mathcal{F} \subseteq \mathcal{A}$. -/
theorem subdifferentialOpSet_subset_maximalMonotoneSet (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    subdifferentialOpSet H ⊆ maximalMonotoneSet H := by
  rintro A ⟨f, hf, rfl⟩; exact isMaximalMonotone_subdifferential_of_inGamma0 hf

/-- The set of global minimizers $\mathrm{Argmin}_{x \in H} f(x) = \{x \mid f(x) =
\inf_{z \in H} f(z)\}$. -/
@[expose] def argminSet {H : Type*} (f : H → EReal) : Set H := {x | f x = ⨅ z, f z}
/-- Definitional unfolding of `argminSet`. -/
theorem argminSet_def {H : Type*} (f : H → EReal) : argminSet f = {x | f x = ⨅ z, f z} := rfl
/-- Membership characterization for `argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {H : Type*} {f : H → EReal} {x : H} :
    x ∈ argminSet f ↔ f x = ⨅ z, f z := Iff.rfl
/-- A point belongs to `argminSet f` if and only if it globally minimizes `f`. -/
theorem mem_argminSet_iff_forall_le {H : Type*} {f : H → EReal} {x : H} :
    x ∈ argminSet f ↔ ∀ z : H, f x ≤ f z :=
  ⟨fun h z ↦ h ▸ iInf_le f z, fun h ↦ le_antisymm (le_iInf h) (iInf_le f x)⟩
/-- Equivalence between `argminSet f` and `IsMinOn f Set.univ`. -/
theorem mem_argminSet_iff_isMinOn {H : Type*} {f : H → EReal} {x : H} :
    x ∈ argminSet f ↔ IsMinOn f Set.univ x :=
  mem_argminSet_iff_forall_le.trans isMinOn_univ_iff.symm

/-- For a closed proper convex function $f$, global minimizers coincide with zeros of
$\partial f$. -/
theorem argminSet_eq_zeroSet_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) :
    argminSet f = MonotoneOperator.zeroSet (TauCeti.subdifferential (innerₗ H) f) := by
  ext x
  rw [mem_argminSet_iff_isMinOn, MonotoneOperator.mem_zeroSet_iff,
    VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hf.isProperPotential]

end FunctionAndOperatorClasses

/-! ### Bregman-Type Distance and Preliminary Identities -/

section BregmanDistance

/-- The effective domain $\{x \mid f(x) \ne +\infty\}$ of an extended-real function
$f : H \to \mathbb{R} \cup \{+\infty\}$. -/
@[expose] def funEffectiveDomain {H : Type*} (f : H → EReal) : Set H := {x | f x ≠ ⊤}
/-- Definitional unfolding of `funEffectiveDomain`. -/
theorem funEffectiveDomain_def {H : Type*} (f : H → EReal) :
    funEffectiveDomain f = {x | f x ≠ ⊤} := rfl
/-- Membership characterization for `funEffectiveDomain`. -/
@[simp, grind =]
theorem mem_funEffectiveDomain_iff {H : Type*} {f : H → EReal} {x : H} :
    x ∈ funEffectiveDomain f ↔ f x ≠ ⊤ := Iff.rfl

/-- The Bregman-type distance $D_f(x, y, u) := f(x) - f(y) - \langle u, x - y \rangle$ for
$x, y, u \in H$. Intended for $x, y \in \mathrm{dom}\, f$ with $f > -\infty$. -/
@[expose]
noncomputable def subgradientBregman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x y u : H) : ℝ :=
  (f x).toReal - (f y).toReal - ⟪u, x - y⟫_ℝ
/-- Definitional unfolding of `subgradientBregman`. -/
theorem subgradientBregman_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x y u : H) :
    subgradientBregman f x y u = (f x).toReal - (f y).toReal - ⟪u, x - y⟫_ℝ := rfl
/-- Vanishing of `subgradientBregman` on equal base points: $D_f(x, x, u) = 0$. -/
@[simp]
theorem subgradientBregman_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x u : H) : subgradientBregman f x x u = 0 := by
  simp [subgradientBregman_def]

/-- Domain-guarded `EReal` agreement: when $f(x)$ and $f(y)$ are finite real values,
`(subgradientBregman f x y u : EReal)` equals $f(x) - f(y) - \langle u, x - y \rangle$. -/
theorem coe_subgradientBregman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {x y : H} (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥)
    (hy_top : f y ≠ ⊤) (hy_bot : f y ≠ ⊥) (u : H) :
    ((subgradientBregman f x y u : ℝ) : EReal) = f x - f y - (⟪u, x - y⟫_ℝ : EReal) := by
  rw [subgradientBregman_def, EReal.coe_sub, EReal.coe_sub,
    EReal.coe_toReal hx_top hx_bot, EReal.coe_toReal hy_top hy_bot]

/-- Unconditional real-representative three-point identity for `subgradientBregman`. -/
theorem subgradientBregman_three_point_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (x y z u v : H) :
    subgradientBregman f z y v - subgradientBregman f x y v =
      subgradientBregman f z x u + ⟪u - v, z - x⟫_ℝ := by
  have hsub : ⟪v, z - y⟫_ℝ - ⟪v, x - y⟫_ℝ = ⟪v, z - x⟫_ℝ := by
    rw [← inner_sub_right, show z - y - (x - y) = z - x by abel]
  simp only [subgradientBregman_def, inner_sub_left]; linarith

/-- Three-point identity for the Bregman-type distance on $(\mathrm{dom}\, f)^3$:
$D_f(z, y, v) - D_f(x, y, v) = D_f(z, x, u) + \langle u - v, z - x \rangle$. -/
theorem subgradientBregman_three_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hbot : ∀ w, f w ≠ ⊥) {x y z : H}
    (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) (hz : f z ≠ ⊤) (u v : H) :
    subgradientBregman f z y v - subgradientBregman f x y v =
      subgradientBregman f z x u + ⟪u - v, z - x⟫_ℝ := by
  rw [← EReal.coe_eq_coe_iff, EReal.coe_sub, EReal.coe_add,
    coe_subgradientBregman hz (hbot z) hy (hbot y) v,
    coe_subgradientBregman hx (hbot x) hy (hbot y) v,
    coe_subgradientBregman hz (hbot z) hx (hbot x) u,
    ← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hy (hbot y),
    ← EReal.coe_toReal hz (hbot z)]
  simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have hsub : ⟪v, z - y⟫_ℝ - ⟪v, x - y⟫_ℝ = ⟪v, z - x⟫_ℝ := by
    rw [← inner_sub_right, show z - y - (x - y) = z - x by abel]
  rw [inner_sub_left]; linarith

/-- Unconditional real-representative two-point identity for `subgradientBregman`. -/
theorem subgradientBregman_two_point_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x y u v : H) :
    subgradientBregman f x y v + subgradientBregman f y x u = ⟪u - v, x - y⟫_ℝ := by
  have h := subgradientBregman_three_point_eq f x y y u v
  rw [subgradientBregman_self, zero_sub, show y - x = -(x - y) by abel, inner_neg_right] at h
  linarith

/-- Two-point identity for the Bregman-type distance on $(\mathrm{dom}\, f)^2$:
$D_f(x, y, v) + D_f(y, x, u) = \langle u - v, x - y \rangle$. -/
theorem subgradientBregman_two_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hbot : ∀ w, f w ≠ ⊥) {x y : H} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) (u v : H) :
    subgradientBregman f x y v + subgradientBregman f y x u = ⟪u - v, x - y⟫_ℝ := by
  have h := subgradientBregman_three_point hbot hx hy hy u v
  rw [subgradientBregman_self, zero_sub, show y - x = -(x - y) by abel, inner_neg_right] at h
  linarith

/-- Nonnegativity of $D_f(x, y, u)$ when $x \in \mathrm{dom}\, f$ and $u \in \partial f(y)$. -/
theorem subgradientBregman_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hbot : ∀ w, f w ≠ ⊥) {x y u : H} (hx : f x ≠ ⊤)
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) f y) :
    0 ≤ subgradientBregman f x y u := by
  have hle := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)).mp hu x hx
  rw [innerₗ_apply_apply, real_inner_comm] at hle
  rw [subgradientBregman_def]; linarith

/-- Nonnegativity of $D_f(x, y, u)$ from $u \in \partial f(y)$ and $x \in \mathrm{dom}\, f$
without an external non-bottom hypothesis. -/
theorem subgradientBregman_nonneg_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x y u : H} (hx : f x ≠ ⊤)
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) f y) :
    0 ≤ subgradientBregman f x y u :=
  subgradientBregman_nonneg (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu) hx hu

/-- Any point $x$ where $\partial f(x)$ is nonempty lies in the effective domain of $f$ and has
finite value $f(x)$. -/
theorem mem_effectiveDomain_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x u : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) f x) :
    f x ≠ ⊤ ∧ f x ≠ ⊥ :=
  ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu,
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hu⟩

/-- The resolvent of $\partial f$ always lands in the effective domain of $f$: for
$f \in \Gamma_0(H)$ and $\alpha > 0$, $J_{\alpha \partial f}(z) \in \mathrm{dom}\, f$ and
$f(J_{\alpha \partial f}(z)) \ne -\infty$. -/
theorem resolvent_subdifferential_mem_effectiveDomain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    {α : ℝ} (hα : 0 < α) (z : H) :
    let x := MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) f) α z
    x ∈ funEffectiveDomain f ∧ f x ≠ ⊥ :=
  mem_effectiveDomain_of_mem_subdifferential
    ((isMaximalMonotone_subdifferential_of_inGamma0 hf).sub_resolvent_mem hα z)

end BregmanDistance

/-! ### Extended Douglas–Rachford Algorithm and Fixed-Point Characterization -/

section ExtendedDRAlgorithm

/-- First resolvent step $x_1(z) = J_{\alpha A}(z)$ of the extended Douglas–Rachford method. -/
@[expose] noncomputable def edrX1 {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (α : ℝ) (z : H) : H :=
  MonotoneOperator.resolvent A α z
/-- Definitional unfolding of `edrX1`. -/
theorem edrX1_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (A : H → Set H) (α : ℝ) (z : H) :
    edrX1 A α z = MonotoneOperator.resolvent A α z := rfl

/-- Second resolvent step $x_2(z) = J_{\beta B}\!\left(\left(1 + \frac{\beta}{\alpha}\right)
J_{\alpha A}(z) - \frac{\beta}{\alpha} z\right)$ of the extended Douglas–Rachford method. -/
@[expose] noncomputable def edrX2 {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (α β : ℝ) (z : H) : H :=
  MonotoneOperator.resolvent B β ((1 + β / α) • edrX1 A α z - (β / α) • z)
/-- Definitional unfolding of `edrX2`. -/
theorem edrX2_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (α β : ℝ) (z : H) :
    edrX2 A B α β z =
      MonotoneOperator.resolvent B β ((1 + β / α) • edrX1 A α z - (β / α) • z) := rfl

/-- One-step state update $z^+ = z + \theta(x_2(z) - x_1(z))$ of the extended Douglas–Rachford
method. -/
@[expose] noncomputable def edrStep {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (α β θ : ℝ) (z : H) : H :=
  z + θ • (edrX2 A B α β z - edrX1 A α z)
/-- Definitional unfolding of `edrStep`. -/
theorem edrStep_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (α β θ : ℝ) (z : H) :
    edrStep A B α β θ z = z + θ • (edrX2 A B α β z - edrX1 A α z) := rfl

/-- State sequence $(z^k)_{k \in \mathbb{N}}$ generated by the extended Douglas–Rachford method
from initial point $z^0$. -/
@[expose] noncomputable def edrZSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : H :=
  (edrStep A B α β θ)^[k] z₀
/-- Definitional unfolding of `edrZSeq`. -/
theorem edrZSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrZSeq A B z₀ α β θ k = (edrStep A B α β θ)^[k] z₀ := rfl
/-- Initial iterate of `edrZSeq` at $k = 0$. -/
@[simp] theorem edrZSeq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) : edrZSeq A B z₀ α β θ 0 = z₀ := rfl
/-- Recurrence relation for `edrZSeq` via `edrStep`. -/
@[simp] theorem edrZSeq_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrZSeq A B z₀ α β θ (k + 1) = edrStep A B α β θ (edrZSeq A B z₀ α β θ k) :=
  Function.iterate_succ_apply' (edrStep A B α β θ) k z₀

/-- First shadow sequence $(x_1^k)_{k \in \mathbb{N}}$ of the extended Douglas–Rachford method. -/
@[expose] noncomputable def edrX1Seq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : H :=
  edrX1 A α (edrZSeq A B z₀ α β θ k)
/-- Definitional unfolding of `edrX1Seq`. -/
theorem edrX1Seq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrX1Seq A B z₀ α β θ k = edrX1 A α (edrZSeq A B z₀ α β θ k) := rfl
/-- Evaluation of `edrX1Seq` in terms of `MonotoneOperator.resolvent`. -/
theorem edrX1Seq_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrX1Seq A B z₀ α β θ k = MonotoneOperator.resolvent A α (edrZSeq A B z₀ α β θ k) := rfl

/-- Second shadow sequence $(x_2^k)_{k \in \mathbb{N}}$ of the extended Douglas–Rachford method.
-/
@[expose] noncomputable def edrX2Seq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : H :=
  edrX2 A B α β (edrZSeq A B z₀ α β θ k)
/-- Definitional unfolding of `edrX2Seq`. -/
theorem edrX2Seq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrX2Seq A B z₀ α β θ k = edrX2 A B α β (edrZSeq A B z₀ α β θ k) := rfl
/-- Evaluation of `edrX2Seq` in terms of `MonotoneOperator.resolvent`. -/
theorem edrX2Seq_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrX2Seq A B z₀ α β θ k =
      MonotoneOperator.resolvent B β
        ((1 + β / α) • edrX1Seq A B z₀ α β θ k - (β / α) • edrZSeq A B z₀ α β θ k) := rfl

/-- Explicit recurrence $z^{k+1} = z^k + \theta(x_2^k - x_1^k)$ for `edrZSeq`. -/
theorem edrZSeq_succ_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrZSeq A B z₀ α β θ (k + 1) =
      edrZSeq A B z₀ α β θ k + θ • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) :=
  edrZSeq_succ A B z₀ α β θ k

/-- Triple sequence $\bigl((x_1^k, x_2^k, z^k)\bigr)_{k \in \mathbb{N}}$ in $H \times H \times H$
generated by the extended Douglas–Rachford method. -/
@[expose] noncomputable def edrTripleSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : H × H × H :=
  (edrX1Seq A B z₀ α β θ k, edrX2Seq A B z₀ α β θ k, edrZSeq A B z₀ α β θ k)
/-- Definitional unfolding of `edrTripleSeq`. -/
theorem edrTripleSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrTripleSeq A B z₀ α β θ k =
      (edrX1Seq A B z₀ α β θ k, edrX2Seq A B z₀ α β θ k, edrZSeq A B z₀ α β θ k) := rfl

/-- Embedding of a triple `(x₁, x₂, z) : H × H × H` into the $\ell^2$ Hilbert product
`PiLp 2 (fun _ : Fin 3 ↦ H)`. -/
@[expose] def tripleToPiLp {H : Type*} (x₁ x₂ z : H) : PiLp 2 (fun _ : Fin 3 ↦ H) :=
  WithLp.toLp 2 ![x₁, x₂, z]
/-- Definitional unfolding of `tripleToPiLp`. -/
theorem tripleToPiLp_def {H : Type*} (x₁ x₂ z : H) :
    tripleToPiLp x₁ x₂ z = WithLp.toLp 2 ![x₁, x₂, z] := rfl
/-- First coordinate evaluation of `tripleToPiLp`. -/
@[simp] theorem tripleToPiLp_zero {H : Type*} (x₁ x₂ z : H) : tripleToPiLp x₁ x₂ z 0 = x₁ := rfl
/-- Second coordinate evaluation of `tripleToPiLp`. -/
@[simp] theorem tripleToPiLp_one {H : Type*} (x₁ x₂ z : H) : tripleToPiLp x₁ x₂ z 1 = x₂ := rfl
/-- Third coordinate evaluation of `tripleToPiLp`. -/
@[simp] theorem tripleToPiLp_two {H : Type*} (x₁ x₂ z : H) : tripleToPiLp x₁ x₂ z 2 = z := rfl

/-- Realization of `edrTripleSeq` in the Hilbert product space `PiLp 2 (fun _ : Fin 3 ↦ H)`. -/
@[expose] noncomputable def edrPiLpSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : PiLp 2 (fun _ : Fin 3 ↦ H) :=
  tripleToPiLp (edrX1Seq A B z₀ α β θ k) (edrX2Seq A B z₀ α β θ k) (edrZSeq A B z₀ α β θ k)
/-- Definitional unfolding of `edrPiLpSeq`. -/
theorem edrPiLpSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrPiLpSeq A B z₀ α β θ k =
      tripleToPiLp (edrX1Seq A B z₀ α β θ k) (edrX2Seq A B z₀ α β θ k)
        (edrZSeq A B z₀ α β θ k) := rfl

/-- The fixed-point set $\mathrm{Fix}(A, B, \alpha, \beta)$ of the extended Douglas–Rachford
method in $H^3$: triples $(x^\star, x^\star, z^\star)$ with $x^\star = J_{\alpha A}(z^\star) =
J_{\beta B}\!\left(\left(1 + \frac{\beta}{\alpha}\right) x^\star -
\frac{\beta}{\alpha} z^\star\right)$. -/
@[expose] def extendedDRFix {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (α β : ℝ) : Set (H × H × H) :=
  {p | ∃ xStar zStar : H, p = (xStar, xStar, zStar) ∧
    xStar = MonotoneOperator.resolvent A α zStar ∧
    xStar = MonotoneOperator.resolvent B β ((1 + β / α) • xStar - (β / α) • zStar)}
/-- Definitional unfolding of `extendedDRFix`. -/
theorem extendedDRFix_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (α β : ℝ) :
    extendedDRFix A B α β =
      {p | ∃ xStar zStar : H, p = (xStar, xStar, zStar) ∧
        xStar = MonotoneOperator.resolvent A α zStar ∧
        xStar = MonotoneOperator.resolvent B β ((1 + β / α) • xStar - (β / α) • zStar)} := rfl
/-- Membership characterization for `extendedDRFix`. -/
@[simp, grind =]
theorem mem_extendedDRFix_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H → Set H} {α β : ℝ} {p : H × H × H} :
    p ∈ extendedDRFix A B α β ↔
      p.1 = p.2.1 ∧ p.1 = MonotoneOperator.resolvent A α p.2.2 ∧
        p.1 = MonotoneOperator.resolvent B β ((1 + β / α) • p.1 - (β / α) • p.2.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨xStar, zStar, rfl, hx₁, hx₂⟩; exact ⟨rfl, hx₁, hx₂⟩
  · rcases p with ⟨x₁, x₂, z⟩
    rintro ⟨h12, hx₁, hx₂⟩
    dsimp only at h12 hx₁ hx₂; subst h12
    exact ⟨x₁, z, rfl, hx₁, hx₂⟩

/-- For $\theta \ne 0$, fixed points of `edrStep A B α β θ` correspond precisely to elements of
`extendedDRFix A B α β`. -/
theorem mem_fixedPoints_edrStep_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H → Set H} {α β θ : ℝ} (hθ : θ ≠ 0) {zStar : H} :
    zStar ∈ Function.fixedPoints (edrStep A B α β θ) ↔
      (edrX1 A α zStar, edrX1 A α zStar, zStar) ∈ extendedDRFix A B α β := by
  rw [Function.mem_fixedPoints_iff, edrStep_def, add_eq_left, smul_eq_zero,
    or_iff_right hθ, sub_eq_zero, mem_extendedDRFix_iff]
  simp only [edrX1_def, edrX2_def, true_and, eq_comm]

/-- Every triple `(xStar, xStar, zStar) ∈ extendedDRFix A B α β` yields a fixed point `zStar`
of `edrStep A B α β θ` for all $\theta \in \mathbb{R}$. -/
theorem isFixedPt_edrStep_of_mem_extendedDRFix {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H → Set H} {α β θ : ℝ} {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix A B α β) :
    zStar ∈ Function.fixedPoints (edrStep A B α β θ) := by
  rw [mem_extendedDRFix_iff] at hfix
  rcases hfix with ⟨-, hx₁, hx₂⟩
  have h1 : edrX1 A α zStar = xStar := hx₁.symm
  have h2 : edrX2 A B α β zStar = xStar := by rw [edrX2_def, h1]; exact hx₂.symm
  rw [Function.mem_fixedPoints_iff, edrStep_def, h1, h2, sub_self, smul_zero, add_zero]

/-- Explicit subdifferential/operator-inclusion characterization of `extendedDRFix` for maximally
monotone operators $A, B$ and $\alpha, \beta > 0$. -/
theorem mem_extendedDRFix_iff_mem_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar zStar : H} :
    (xStar, xStar, zStar) ∈ extendedDRFix A B α β ↔
      α⁻¹ • (zStar - xStar) ∈ A xStar ∧ α⁻¹ • (xStar - zStar) ∈ B xStar := by
  simp only [mem_extendedDRFix_iff, true_and]
  rw [hA.eq_resolvent_iff_mem hα, hB.eq_resolvent_iff_mem hβ]
  have heq : β⁻¹ • (((1 + β / α) • xStar - (β / α) • zStar) - xStar) = α⁻¹ • (xStar - zStar) := by
    have h1 : ((1 + β / α) • xStar - (β / α) • zStar) - xStar = (β / α) • (xStar - zStar) := by
      rw [add_smul, one_smul, smul_sub]; abel
    rw [h1, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hβ.ne']
  rw [heq]

/-- **Fixed-point encoding of the monotone inclusion** $0 \in A(x^\star) + B(x^\star)$:
for maximally monotone $A, B$ on a real Hilbert space and $\alpha, \beta > 0$,
$x^\star \in \mathrm{zer}(A + B)$ if and only if there exists $z^\star \in H$ such that
$(x^\star, x^\star, z^\star) \in \mathrm{Fix}(A, B, \alpha, \beta)$. -/
theorem mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (xStar : H) :
    xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) ↔
      ∃ zStar : H, (xStar, xStar, zStar) ∈ extendedDRFix A B α β := by
  simp_rw [mem_extendedDRFix_iff_mem_sub hA hB hα hβ]
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv
    refine ⟨xStar + α • u, ?_, ?_⟩
    · simpa [add_sub_cancel_left, inv_smul_smul₀ hα.ne'] using hu
    · have hsub : α⁻¹ • (xStar - (xStar + α • u)) = -u := by
        rw [sub_add_cancel_left, smul_neg, inv_smul_smul₀ hα.ne']
      rw [hsub, ← hv_eq]; exact hv
  · rintro ⟨zStar, hu, hv⟩
    refine ⟨α⁻¹ • (zStar - xStar), hu, α⁻¹ • (xStar - zStar), hv, ?_⟩
    rw [← smul_add, show (zStar - xStar) + (xStar - zStar) = 0 by abel, smul_zero]

/-- Equivalence between `zeroSet (opAdd A B)` nonemptiness and `Function.fixedPoints (edrStep ...)`
nonemptiness for maximally monotone $A, B$ and $\alpha, \beta > 0$, $\theta \ne 0$. -/
theorem nonempty_zeroSet_opAdd_iff_nonempty_fixedPoints_edrStep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ ≠ 0) :
    (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty ↔
      (Function.fixedPoints (edrStep A B α β θ)).Nonempty := by
  constructor
  · rintro ⟨xStar, hxStar⟩
    obtain ⟨zStar, hzStar⟩ :=
      (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix hA hB hα hβ xStar).mp hxStar
    exact ⟨zStar, isFixedPt_edrStep_of_mem_extendedDRFix hzStar⟩
  · rintro ⟨zStar, hzStar⟩
    rw [mem_fixedPoints_edrStep_iff hθ] at hzStar
    exact ⟨edrX1 A α zStar,
      (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix hA hB hα hβ _).mpr ⟨zStar, hzStar⟩⟩

end ExtendedDRAlgorithm

/-! ### Unconditional Convergence, Parameter Regions, and Conjecture -/

section UnconditionalConvergenceAndRegions

/-- Weak convergence of a sequence of triples `v : ℕ → H × H × H` to `vStar : H × H × H` in
the $\ell^2$ product Hilbert space $H^3$. -/
@[expose] def TendstoWeakTriple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H × H × H) (vStar : H × H × H) : Prop :=
  Tendsto
    (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
      (tripleToPiLp (v k).1 (v k).2.1 (v k).2.2))
    atTop
    (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
      (tripleToPiLp vStar.1 vStar.2.1 vStar.2.2)))
/-- Definitional unfolding of `TendstoWeakTriple`. -/
theorem tendstoWeakTriple_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H × H × H) (vStar : H × H × H) :
    TendstoWeakTriple v vStar =
      Tendsto
        (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
          (tripleToPiLp (v k).1 (v k).2.1 (v k).2.2))
        atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
          (tripleToPiLp vStar.1 vStar.2.1 vStar.2.2))) := rfl
/-- Weak convergence of triples in $H^3$ holds if and only if each of the three coordinates
converges weakly in $H$. -/
@[simp, grind =]
theorem tendstoWeakTriple_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ℕ → H × H × H} {vStar : H × H × H} :
    TendstoWeakTriple v vStar ↔
      Tendsto (fun k ↦ toWeakSpace ℝ H (v k).1) atTop (𝓝 (toWeakSpace ℝ H vStar.1)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (v k).2.1) atTop (𝓝 (toWeakSpace ℝ H vStar.2.1)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (v k).2.2) atTop (𝓝 (toWeakSpace ℝ H vStar.2.2)) := by
  rw [tendstoWeakTriple_def, MonotoneOperator.tendsto_toWeakSpace_piLp_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

/-- Unconditional weak convergence of the extended Douglas–Rachford method for parameters
$(\alpha, \beta, \theta)$ over an operator-pair class $\mathcal{C}$:
$(\alpha, \beta, \theta) \in \mathbb{R}_{++}^2 \times (\mathbb{R} \setminus \{0\})$ and for
every $z^0 \in H$ and every $(A, B) \in \mathcal{C}$ with $\mathrm{zer}(A + B) \neq \varnothing$,
the sequence $((x_1^k, x_2^k, z^k))_{k \in \mathbb{N}}$ converges weakly in $H^3$ to some
fixed point $(x^\star, x^\star, z^\star) \in \mathrm{Fix}(A, B, \alpha, \beta)$. -/
@[expose] def ConvergesUnconditionally {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set ((H → Set H) × (H → Set H))) (α β θ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ θ ≠ 0 ∧
    ∀ z₀ : H, ∀ A B : H → Set H, (A, B) ∈ C →
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty →
      ∃ xStar zStar : H, (xStar, xStar, zStar) ∈ extendedDRFix A B α β ∧
        TendstoWeakTriple (edrTripleSeq A B z₀ α β θ) (xStar, xStar, zStar)
/-- Definitional unfolding of `ConvergesUnconditionally`. -/
theorem convergesUnconditionally_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set ((H → Set H) × (H → Set H))) (α β θ : ℝ) :
    ConvergesUnconditionally C α β θ =
      (0 < α ∧ 0 < β ∧ θ ≠ 0 ∧
        ∀ z₀ : H, ∀ A B : H → Set H, (A, B) ∈ C →
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty →
          ∃ xStar zStar : H, (xStar, xStar, zStar) ∈ extendedDRFix A B α β ∧
            TendstoWeakTriple (edrTripleSeq A B z₀ α β θ) (xStar, xStar, zStar)) := rfl
/-- Characterization of `ConvergesUnconditionally` in terms of coordinatewise weak convergence of
`(edrX1Seq, edrX2Seq, edrZSeq)`. -/
theorem convergesUnconditionally_iff_coord {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set ((H → Set H) × (H → Set H))} {α β θ : ℝ} :
    ConvergesUnconditionally C α β θ ↔
      0 < α ∧ 0 < β ∧ θ ≠ 0 ∧
        ∀ z₀ : H, ∀ A B : H → Set H, (A, B) ∈ C →
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty →
          ∃ xStar zStar : H, (xStar, xStar, zStar) ∈ extendedDRFix A B α β ∧
            Tendsto (fun k ↦ toWeakSpace ℝ H (edrX1Seq A B z₀ α β θ k)) atTop
              (𝓝 (toWeakSpace ℝ H xStar)) ∧
            Tendsto (fun k ↦ toWeakSpace ℝ H (edrX2Seq A B z₀ α β θ k)) atTop
              (𝓝 (toWeakSpace ℝ H xStar)) ∧
            Tendsto (fun k ↦ toWeakSpace ℝ H (edrZSeq A B z₀ α β θ k)) atTop
              (𝓝 (toWeakSpace ℝ H zStar)) := by
  simp only [convergesUnconditionally_def, tendstoWeakTriple_iff, edrTripleSeq_def]
/-- Characterization of `ConvergesUnconditionally` using weak convergence of `edrPiLpSeq` in
`PiLp 2 (fun _ : Fin 3 ↦ H)`. -/
theorem convergesUnconditionally_iff_piLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set ((H → Set H) × (H → Set H))} {α β θ : ℝ} :
    ConvergesUnconditionally C α β θ ↔
      0 < α ∧ 0 < β ∧ θ ≠ 0 ∧
        ∀ z₀ : H, ∀ A B : H → Set H, (A, B) ∈ C →
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty →
          ∃ xStar zStar : H, (xStar, xStar, zStar) ∈ extendedDRFix A B α β ∧
            Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
              (edrPiLpSeq A B z₀ α β θ k)) atTop
              (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 3 ↦ H))
                (tripleToPiLp xStar xStar zStar))) := Iff.rfl

/-- The unconditional convergence parameter region $S(\mathcal{C}) \subseteq \mathbb{R}^3$
for an operator-pair class $\mathcal{C}$. -/
@[expose] def uncondConvRegion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set ((H → Set H) × (H → Set H))) : Set (ℝ × ℝ × ℝ) :=
  {p | ConvergesUnconditionally C p.1 p.2.1 p.2.2}
/-- Definitional unfolding of `uncondConvRegion`. -/
theorem uncondConvRegion_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set ((H → Set H) × (H → Set H))) :
    uncondConvRegion C = {p | ConvergesUnconditionally C p.1 p.2.1 p.2.2} := rfl
/-- Membership characterization for `uncondConvRegion`. -/
@[simp, grind =]
theorem mem_uncondConvRegion_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set ((H → Set H) × (H → Set H))} {p : ℝ × ℝ × ℝ} :
    p ∈ uncondConvRegion C ↔ ConvergesUnconditionally C p.1 p.2.1 p.2.2 := Iff.rfl
/-- Antitonicity of `uncondConvRegion`: enlarging the operator-pair class shrinks the region of
unconditional convergence. -/
theorem uncondConvRegion_anti {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C₁ C₂ : Set ((H → Set H) × (H → Set H))} (hC : C₁ ⊆ C₂) :
    uncondConvRegion C₂ ⊆ uncondConvRegion C₁ := by
  intro ⟨α, β, θ⟩ ⟨hα, hβ, hθ, hconv⟩
  exact ⟨hα, hβ, hθ, fun z₀ A B hAB hzer ↦ hconv z₀ A B (hC hAB) hzer⟩

/-- Parameter region $S^{(1)} = \{(\alpha, \beta, \theta) \in \mathbb{R}_{++}^3 \mid
\alpha/\beta \in (0, 1],\, \theta \in (0, 2\alpha/\beta)\}$. -/
@[expose] def paramRegionS1 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 / p.2.1 ≤ 1 ∧ p.2.2 < 2 * (p.1 / p.2.1)}
/-- Definitional unfolding of `paramRegionS1`. -/
theorem paramRegionS1_def :
    paramRegionS1 =
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 / p.2.1 ≤ 1 ∧ p.2.2 < 2 * (p.1 / p.2.1)} := rfl
/-- Membership characterization for `paramRegionS1`. -/
@[simp, grind =]
theorem mem_paramRegionS1_iff {p : ℝ × ℝ × ℝ} :
    p ∈ paramRegionS1 ↔
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 / p.2.1 ≤ 1 ∧ p.2.2 < 2 * (p.1 / p.2.1) := Iff.rfl

/-- Parameter region $S^{(2)} = \{(\alpha, \beta, \theta) \in \mathbb{R}_{++}^3 \mid
\alpha/\beta \in [1, \infty),\, \theta \in (0, 2)\}$. -/
@[expose] def paramRegionS2 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 1 ≤ p.1 / p.2.1 ∧ p.2.2 < 2}
/-- Definitional unfolding of `paramRegionS2`. -/
theorem paramRegionS2_def :
    paramRegionS2 =
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 1 ≤ p.1 / p.2.1 ∧ p.2.2 < 2} := rfl
/-- Membership characterization for `paramRegionS2`. -/
@[simp, grind =]
theorem mem_paramRegionS2_iff {p : ℝ × ℝ × ℝ} :
    p ∈ paramRegionS2 ↔
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 1 ≤ p.1 / p.2.1 ∧ p.2.2 < 2 := Iff.rfl

/-- The Douglas–Rachford monotone-inclusion region $\mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$. -/
@[expose] def ryuMonotoneRegion : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 = p.2.1 ∧ p.2.2 ∈ Set.Ioo 0 2}
/-- Definitional unfolding of `ryuMonotoneRegion`. -/
theorem ryuMonotoneRegion_def :
    ryuMonotoneRegion = {p | 0 < p.1 ∧ p.1 = p.2.1 ∧ p.2.2 ∈ Set.Ioo 0 2} := rfl
/-- Membership characterization for `ryuMonotoneRegion`. -/
@[simp, grind =]
theorem mem_ryuMonotoneRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ ryuMonotoneRegion ↔ 0 < p.1 ∧ p.1 = p.2.1 ∧ p.2.2 ∈ Set.Ioo 0 2 := Iff.rfl

/-- Equivalence between $S^{(1)} \cup S^{(2)}$ and $\{(\alpha, \beta, \theta) \in \mathbb{R}_{++}^3
\mid \theta < \min\{2, 2\alpha/\beta\}\}$. -/
theorem mem_paramRegionS1_union_paramRegionS2_iff {p : ℝ × ℝ × ℝ} :
    p ∈ paramRegionS1 ∪ paramRegionS2 ↔
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < min 2 (2 * (p.1 / p.2.1)) := by
  simp only [Set.mem_union, mem_paramRegionS1_iff, mem_paramRegionS2_iff, lt_min_iff]
  constructor
  · rintro (⟨h1, h2, h3, hle, hlt⟩ | ⟨h1, h2, h3, hge, hlt⟩)
    · exact ⟨h1, h2, h3, hlt.trans_le (by linarith), hlt⟩
    · exact ⟨h1, h2, h3, hlt, hlt.trans_le (by linarith)⟩
  · rintro ⟨h1, h2, h3, hlt2, hlt2r⟩
    rcases le_total (p.1 / p.2.1) 1 with hle | hge
    · exact Or.inl ⟨h1, h2, h3, hle, hlt2r⟩
    · exact Or.inr ⟨h1, h2, h3, hge, hlt2⟩

/-- Intersection of $S^{(1)}$ and $S^{(2)}$ equals the classical Douglas–Rachford region
$\mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$. -/
theorem paramRegionS1_inter_paramRegionS2_eq_ryuMonotoneRegion :
    paramRegionS1 ∩ paramRegionS2 = ryuMonotoneRegion := by
  ext ⟨α, β, θ⟩
  simp only [Set.mem_inter_iff, mem_paramRegionS1_iff, mem_paramRegionS2_iff,
    mem_ryuMonotoneRegion_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hα, hβ, hθ, hle, _⟩, ⟨_, _, _, hge, hlt2⟩⟩
    exact ⟨hα, (div_eq_one_iff_eq hβ.ne').mp (le_antisymm hle hge), hθ, hlt2⟩
  · rintro ⟨hα, rfl, hθ, hlt2⟩
    have hdiv : α / α = 1 := div_self hα.ne'
    exact ⟨⟨hα, hα, hθ, hdiv.le, by linarith⟩, ⟨hα, hα, hθ, hdiv.ge, hlt2⟩⟩

/-- On $S^{(1)} \cup S^{(2)}$, we always have $\theta < 4\alpha/\beta$ (so $4\alpha/\beta - \theta
> 0$). -/
theorem lt_four_mul_div_of_mem_union {p : ℝ × ℝ × ℝ}
    (hp : p ∈ paramRegionS1 ∪ paramRegionS2) : p.2.2 < 4 * (p.1 / p.2.1) := by
  rcases hp with ⟨h1, h2, _, _, hlt⟩ | ⟨_, _, _, hge, hlt⟩
  · have hpos : 0 < p.1 / p.2.1 := div_pos h1 h2; linarith
  · linarith

/-- On $S^{(1)} \cup S^{(2)}$, $\theta \ne 4\alpha/\beta$. -/
theorem ne_four_mul_div_of_mem_union {p : ℝ × ℝ × ℝ}
    (hp : p ∈ paramRegionS1 ∪ paramRegionS2) : p.2.2 ≠ 4 * (p.1 / p.2.1) :=
  (lt_four_mul_div_of_mem_union hp).ne

/-- **Reversed mixed unconditional convergence conjecture**: on any nontrivial real Hilbert space
($\dim H \ge 1$), over $\mathcal{A} \times \partial\mathcal{F}$ (with a general maximally
monotone operator first and a subdifferential second), the extended Douglas–Rachford method
converges unconditionally on the exact same parameter region $S^{(1)} \cup S^{(2)}$ as over
$\partial\mathcal{F} \times \partial\mathcal{F}$, i.e.,
$S(\mathcal{A} \times \partial\mathcal{F}) = S(\partial\mathcal{F} \times \partial\mathcal{F}) =
S^{(1)} \cup S^{(2)}$. -/
@[expose] def ReversedMixedUnconditionalConvergenceConjecture (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : Prop :=
  CompleteSpace H → Nontrivial H →
    uncondConvRegion (maximalMonotoneSet H ×ˢ subdifferentialOpSet H) =
        uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ∧
      uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) =
        paramRegionS1 ∪ paramRegionS2
/-- Definitional unfolding of `ReversedMixedUnconditionalConvergenceConjecture`. -/
theorem reversedMixedUnconditionalConvergenceConjecture_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ReversedMixedUnconditionalConvergenceConjecture H =
      (CompleteSpace H → Nontrivial H →
        uncondConvRegion (maximalMonotoneSet H ×ˢ subdifferentialOpSet H) =
            uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ∧
          uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) =
            paramRegionS1 ∪ paramRegionS2) := rfl
/-- Equivalence characterizing `ReversedMixedUnconditionalConvergenceConjecture`. -/
@[simp, grind =]
theorem reversedMixedUnconditionalConvergenceConjecture_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ReversedMixedUnconditionalConvergenceConjecture H ↔
      (CompleteSpace H → Nontrivial H →
        uncondConvRegion (maximalMonotoneSet H ×ˢ subdifferentialOpSet H) =
            uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) ∧
          uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) =
            paramRegionS1 ∪ paramRegionS2) := Iff.rfl

/-- Inclusion chain for the unconditional convergence regions across operator classes on any real
Hilbert space: $S(\mathcal{A} \times \mathcal{A}) \subseteq S(\mathcal{A} \times
\partial\mathcal{F}) \subseteq S(\partial\mathcal{F} \times \partial\mathcal{F})$. -/
theorem uncondConvRegion_inclusions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    uncondConvRegion (maximalMonotoneSet H ×ˢ maximalMonotoneSet H) ⊆
        uncondConvRegion (maximalMonotoneSet H ×ˢ subdifferentialOpSet H) ∧
      uncondConvRegion (maximalMonotoneSet H ×ˢ subdifferentialOpSet H) ⊆
        uncondConvRegion (subdifferentialOpSet H ×ˢ subdifferentialOpSet H) :=
  ⟨uncondConvRegion_anti
      (Set.prod_mono Subset.rfl (subdifferentialOpSet_subset_maximalMonotoneSet H)),
    uncondConvRegion_anti
      (Set.prod_mono (subdifferentialOpSet_subset_maximalMonotoneSet H) Subset.rfl)⟩

end UnconditionalConvergenceAndRegions

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- The point `(1, 2, 1 / 2)` witnesses that $S^{(1)}$ strictly extends the classical
Douglas–Rachford region. -/
theorem mem_paramRegionS1_sdiff_ryuMonotoneRegion :
    ((1 : ℝ), (2 : ℝ), (1 / 2 : ℝ)) ∈ paramRegionS1 \ ryuMonotoneRegion := by
  simp only [Set.mem_sdiff, mem_paramRegionS1_iff, mem_ryuMonotoneRegion_iff]; norm_num

/-- The point `(2, 1, 3 / 2)` witnesses that $S^{(2)}$ strictly extends the classical
Douglas–Rachford region. -/
theorem mem_paramRegionS2_sdiff_ryuMonotoneRegion :
    ((2 : ℝ), (1 : ℝ), (3 / 2 : ℝ)) ∈ paramRegionS2 \ ryuMonotoneRegion := by
  simp only [Set.mem_sdiff, mem_paramRegionS2_iff, mem_ryuMonotoneRegion_iff]; norm_num

/-- On any nontrivial real inner product space, the Hilbert norm `fun x ↦ (‖x‖ : EReal)` is
in $\Gamma_0(H)$ and attains strictly positive `subgradientBregman`. -/
theorem exists_nontrivial_inGamma0_subgradientBregman_pos (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → EReal) (v : H), VariationalAnalysis.InGamma0 f ∧
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f 0 ∧
      0 < subgradientBregman f v 0 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : H → EReal := fun x ↦ (‖x‖ : EReal)
  have hf_conv_on : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (norm_add_le _ _).trans_eq <| by
      simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
  have hf_epi : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
    convert hf_conv_on.convex_epigraph using 1; ext ⟨x, r⟩; simp [f, EReal.coe_le_coe_iff]
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, hf_epi⟩
  have hsub : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) norm]; intro x; simp [norm_nonneg]
  have hbreg : 0 < subgradientBregman f v 0 0 := by
    simp only [subgradientBregman_def, f, EReal.toReal_coe, norm_zero, sub_zero, inner_zero_left]
    exact norm_pos_iff.mpr hv
  exact ⟨f, v, hf, hsub, hbreg⟩

/-- On any nontrivial real Hilbert space and any $\alpha, \beta > 0$, there exists a pair of closed
proper convex functions `(0, ι_{v})` ($v \ne 0$) whose subdifferential sum has a nonzero zero `v`
and a corresponding nontrivial fixed point in `extendedDRFix`. -/
theorem exists_nontrivial_extendedDRFix (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    ∃ (f g : H → EReal) (v zStar : H),
      f ∈ closedProperConvexSet H ∧ g ∈ closedProperConvexSet H ∧
      v ≠ 0 ∧ v ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g)) ∧
      (v, v, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g) α β := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : H → EReal := 0
  let g : H → EReal := VariationalAnalysis.charIndicator ({v} : Set H)
  have hf : f ∈ closedProperConvexSet H := inGamma0_zero
  have hg : g ∈ closedProperConvexSet H := inGamma0_charIndicator_singleton v
  have hv_f : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) f v := by simp [f]
  have hv_g : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) g v := by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    exact ⟨Set.mem_singleton v, fun z _ ↦ by simp⟩
  have hv_zer : v ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g)) := ⟨0, hv_f, 0, hv_g, add_zero 0⟩
  obtain ⟨zStar, hzStar⟩ := (mem_zeroSet_opAdd_iff_exists_mem_extendedDRFix
    (isMaximalMonotone_subdifferential_of_inGamma0 hf)
    (isMaximalMonotone_subdifferential_of_inGamma0 hg) hα hβ v).mp hv_zer
  exact ⟨f, g, v, zStar, hf, hg, hv, hv_zer, hzStar⟩

end NonVacuity

end Papers.arxiv_2511_19637

end
