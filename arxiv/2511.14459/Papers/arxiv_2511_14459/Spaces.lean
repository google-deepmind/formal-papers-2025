module

/- Source paper attribution (adapted work):
Alberto Domínguez Corella and Vladimir M. Veliov, "Hölder Regularity in Bang-Bang Type Affine
Optimal Control Problems", arXiv:2511.14459v1 (2025-11-18; LNCS 13127, 2022, pp. 306-313,
DOI: 10.1007/978-3-030-97549-4_35), https://arxiv.org/abs/2511.14459v1.
Copyright © 2022–2025 Alberto Domínguez Corella and Vladimir M. Veliov.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Geometry.Convex.Polytope.EdgeDirections
public import PaperLib.Optimization.MetricRegularity.HolderSubregularity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spaces, Bang-Bang Control Metric, and Affine Optimal Control Setup (`arXiv:2511.14459`)

This module formalizes the foundational objects of Alberto Domínguez Corella and Vladimir M.
Veliov, *Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems*
(`arXiv:2511.14459`, `Sozopol_rev1.tex`), Sections 1 and 2:

  - **Affine optimal control problem data and Assumption 1** (`AffineControlProblem`,
  `AffineControlProblem.SatisfiesAssumption1`): state space
  $\mathbb{R}^n = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$,
  control space $\mathbb{R}^m = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;m)$,
  compact convex polytope control set $U \subset \mathbb{R}^m$, affine dynamics
  $f(t, x, u) = a(t, x) + B(t, x) u$, affine running cost
  $g(t, x, u) = w(t, x) + \langle s(t, x), u \rangle$, terminal cost $l(x)$, and Hamiltonian
  $H(t, x, u, p) = g(t, x, u) + \langle p, f(t, x, u) \rangle$.
- **Admissible controls $\mathcal{U}$ and bang-bang shift-invariant metric $d^*$**
  (`AdmissibleControl`, `offZeroSet`, `bangBangDist`, `metricSpaceAdmissibleControl`):
  equivalence classes of a.e. strongly measurable functions $u : [0, T] \to U$ modulo a.e. equality
  on $[0, T]$, equipped with the metric
  \[
    d^*(u_1, u_2) := \inf\bigl\{\varepsilon > 0 \mid u_1(t) = u_2(t) \text{ for a.e. }
      t \in \Sigma(\varepsilon)\bigr\}
  \]
  where $\Sigma(\varepsilon) = [0, T] \setminus (Z + [-\varepsilon, \varepsilon])$ when
  $Z \neq \emptyset$, and the discrete $\{0, T\}$-valued metric when $Z = \emptyset$. We prove the
  full `MetricSpace` axioms on `AdmissibleControl T U Z`, including exact shift-invariance and the
  $L^1$ comparison bound $\|u_1 - u_2\|_{L^1} \le 2 (\mathrm{diam}\;U) |Z| d^*(u_1, u_2)$ when $Z$
  is finite.
- **Absolutely continuous Sobolev space $W^{1,1}([0, T]; \mathbb{R}^n)$** (`W11Interval`):
  canonical carrier of curves $x : \mathbb{R} \to \mathbb{R}^n$ that are absolutely continuous on
  $[0, T]$ (clamped outside $[0, T]$ so equality on $[0, T]$ gives extensionality), equipped with
  the genuine $W^{1,1}$ norm $\|x\|_{1,1} = \int_0^T \|x(t)\|\,dt + \int_0^T \|\dot x(t)\|\,dt$
  and `metricSpaceW11Interval`.
- **Product spaces $\mathcal{Y}$ and $\mathcal{Z}$, normal cone $N_{\mathcal{U}}(u)$, and
  optimality map $\Phi : \mathcal{Y} \rightrightarrows \mathcal{Z}$** (`StateAdjointControl`,
  `ResidualSpace`, `controlNormalCone`, `optimalityMap`, `switchingFunOfPair`).

## Main declarations

- `Papers.«arxiv-2511.14459».offZeroSet`, `Papers.«arxiv-2511.14459».bangBangDist`,
  `Papers.«arxiv-2511.14459».AdmissibleControl`,
  `Papers.«arxiv-2511.14459».metricSpaceAdmissibleControl`,
  `Papers.«arxiv-2511.14459».l1Dist`, `Papers.«arxiv-2511.14459».l1Dist_le_mul_bangBangDist`.
- `Papers.«arxiv-2511.14459».W11Interval`, `Papers.«arxiv-2511.14459».W11Interval.w11Norm`,
  `Papers.«arxiv-2511.14459».metricSpaceW11Interval`.
- `Papers.«arxiv-2511.14459».StateAdjointControl`, `Papers.«arxiv-2511.14459».ResidualSpace`,
  `Papers.«arxiv-2511.14459».controlNormalCone`,
  `Papers.«arxiv-2511.14459».AffineControlProblem`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.hamiltonian`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.switchingFunOfPair`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.optimalityMap`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.SatisfiesAssumption1`,
  `Papers.«arxiv-2511.14459».AffineControlProblem.SatisfiesAssumption3`.

## Source correspondence

- `Sozopol_rev1.tex` (`arXiv:2511.14459`):
  - Lines 173–233 (Eqs. (1)–(2), Assumption 1, Eqs. (3)–(8)):
    `AffineControlProblem`, `SatisfiesAssumption1`, `hamiltonian`, `optimalityMap`.
  - Lines 284–357: `offZeroSet`, `bangBangDist`, `AdmissibleControl`, `W11Interval`,
    `StateAdjointControl`, `ResidualSpace`, `controlNormalCone`, `switchingFunOfPair`,
    `SatisfiesAssumption3`, `switchingZeroSet`.

## Formalization notes

Note that in the codomain formula for $\mathcal{Z}$ (line 300), the fifth
factor is printed as $L^\infty([0, T]; \mathbb{R}^n)$ while the fifth component of $\Phi$
(lines 231, 312–315) takes values in $L^\infty([0, T]; \mathbb{R}^m)$ (`m` = control dimension);
we use the mathematically consistent control dimension `m` (`EuclideanSpace ℝ (Fin m)`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_14459

/-! ### 1. Bang-Bang Control Metric $d^*$ on Admissible Controls $\mathcal{U}$ -/

section BangBangMetric

variable {m : ℕ}

/-- The complement $\Sigma(\varepsilon) := [0, T] \setminus (Z + [-\varepsilon, \varepsilon])$ of
the closed $\varepsilon$-thickening of $Z \subseteq [0, T]$ inside $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def offZeroSet (T : ℝ) (Z : Set ℝ) (ε : ℝ) : Set ℝ :=
  Icc (0 : ℝ) T \ (Z + Icc (-ε) ε)

/-- Definitional unfolding of `offZeroSet`. -/
theorem offZeroSet_def (T : ℝ) (Z : Set ℝ) (ε : ℝ) :
    offZeroSet T Z ε = Icc (0 : ℝ) T \ (Z + Icc (-ε) ε) := rfl

/-- Membership characterization for `offZeroSet`. -/
@[simp, grind =]
theorem mem_offZeroSet_iff {T : ℝ} {Z : Set ℝ} {ε t : ℝ} :
    t ∈ offZeroSet T Z ε ↔ t ∈ Icc (0 : ℝ) T ∧ ∀ z ∈ Z, ε < |t - z| := by
  simp only [offZeroSet_def, Set.mem_sdiff, Set.mem_add, mem_Icc, not_exists, not_and]
  constructor
  · rintro ⟨ht, hnot⟩
    refine ⟨ht, fun z hz ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hmem : t - z ∈ Icc (-ε) ε := abs_le.mp hle
    exact hnot z hz (t - z) hmem (add_sub_cancel z t)
  · rintro ⟨ht, hgt⟩
    refine ⟨ht, fun z hz y hy hzy ↦ ?_⟩
    have hle : |t - z| ≤ ε := by
      have : t - z = y := by linarith
      rw [this]; exact abs_le.mpr hy
    linarith [hgt z hz]

/-- Monotonicity of `offZeroSet` in the radius: larger `ε` yields a smaller complement. -/
theorem offZeroSet_antitone {T : ℝ} {Z : Set ℝ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    offZeroSet T Z ε₂ ⊆ offZeroSet T Z ε₁ := fun _ ht ↦
  mem_offZeroSet_iff.mpr ⟨(mem_offZeroSet_iff.mp ht).1,
    fun z hz ↦ lt_of_le_of_lt h ((mem_offZeroSet_iff.mp ht).2 z hz)⟩

/-- When $Z = \emptyset$, `offZeroSet T ∅ ε = [0, T]` for every `ε`. -/
@[simp]
theorem offZeroSet_empty (T ε : ℝ) : offZeroSet T ∅ ε = Icc (0 : ℝ) T := by
  ext t; simp

/-- When $Z \neq \emptyset$ and $\varepsilon \ge T \ge 0$ with $Z \subseteq [0, T]$,
`offZeroSet T Z ε = ∅`. -/
theorem offZeroSet_eq_empty_of_ge {T : ℝ} {Z : Set ℝ} (hZne : Z.Nonempty)
    (hZsub : Z ⊆ Icc (0 : ℝ) T) {ε : ℝ} (hε : T ≤ ε) :
    offZeroSet T Z ε = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  rcases mem_offZeroSet_iff.mp ht with ⟨ht0T, hgt⟩
  obtain ⟨z, hz⟩ := hZne
  have hz0T : z ∈ Icc (0 : ℝ) T := hZsub hz
  have habs : |t - z| ≤ T := abs_sub_le_iff.mpr ⟨by linarith [ht0T.2, hz0T.1],
    by linarith [ht0T.1, hz0T.2]⟩
  linarith [hgt z hz]

/-- `offZeroSet T Z ε` is measurable whenever $Z$ is closed (or finite) — in fact for any $Z$,
when $Z$ is closed and bounded (hence compact), $Z + [-\varepsilon, \varepsilon]$ is compact,
hence closed, hence measurable. More generally, for arbitrary $Z \subseteq \mathbb{R}$,
`Z + Icc (-ε) ε` is an $F_\sigma$ set when `ε > 0` (actually for any $Z$ and $\varepsilon > 0$,
`Z + Ioo (-ε) ε` is open; for closed `Z` with `Z ⊆ [0, T]`, `Z + Icc (-ε) ε` is compact). -/
theorem isCompact_add_Icc_of_isCompact {Z : Set ℝ} (hZ : IsCompact Z) (ε : ℝ) :
    IsCompact (Z + Icc (-ε) ε) :=
  hZ.add isCompact_Icc

theorem measurableSet_offZeroSet_of_isCompact {T : ℝ} {Z : Set ℝ} (hZ : IsCompact Z) (ε : ℝ) :
    MeasurableSet (offZeroSet T Z ε) :=
  measurableSet_Icc.diff (isCompact_add_Icc_of_isCompact hZ ε).isClosed.measurableSet

/-- **Admissible control space $\mathcal{U}$**: equivalence classes (modulo a.e. equality on
`[0, T]`) of a.e. strongly measurable functions $u : \mathbb{R} \to \mathbb{R}^m$ taking values in
$U \subseteq \mathbb{R}^m$ for a.e. $t \in [0, T]$. The parameter `Z : Set ℝ` fixes the reference
switching-zero set defining the bang-bang metric $d^*$ on $\mathcal{U}$. -/
@[ext]
structure AdmissibleControl (T : ℝ) (U : Set (EuclideanSpace ℝ (Fin m))) (Z : Set ℝ) where
  /-- Underlying `MeasureTheory.AEEqFun` equivalence class on `volume.restrict (Icc 0 T)`. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Icc (0 : ℝ) T)] EuclideanSpace ℝ (Fin m)
  /-- Almost-everywhere membership in the control set `U` on `[0, T]`. -/
  ae_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), toAEEqFun t ∈ U

/-- Canonical strongly measurable representative of an admissible control. -/
@[expose, nolint defsWithUnderscore]
def AdmissibleControl.rep {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (u : AdmissibleControl T U Z) : ℝ → EuclideanSpace ℝ (Fin m) :=
  u.toAEEqFun

/-- Definitional unfolding of `AdmissibleControl.rep`. -/
theorem AdmissibleControl.rep_def {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (u : AdmissibleControl T U Z) : u.rep = u.toAEEqFun := rfl

theorem AdmissibleControl.aestronglyMeasurable_rep {T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ} (u : AdmissibleControl T U Z) :
    AEStronglyMeasurable u.rep (volume.restrict (Icc (0 : ℝ) T)) :=
  u.toAEEqFun.aestronglyMeasurable

theorem AdmissibleControl.ae_mem_rep {T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ} (u : AdmissibleControl T U Z) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), u.rep t ∈ U :=
  u.ae_mem

/-- Construct an `AdmissibleControl` from an `AEStronglyMeasurable` function into `U`. -/
@[expose, nolint defsWithUnderscore]
def AdmissibleControl.mkOfFun {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), u t ∈ U) :
    AdmissibleControl T U Z where
  toAEEqFun := AEEqFun.mk u hu_meas
  ae_mem := by
    filter_upwards [AEEqFun.coeFn_mk u hu_meas, hu_mem] with t ht hmem
    rwa [ht]

theorem AdmissibleControl.rep_mkOfFun_ae {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), u t ∈ U) :
    (AdmissibleControl.mkOfFun (Z := Z) u hu_meas hu_mem).rep =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      u :=
  AEEqFun.coeFn_mk u hu_meas

/-- Two admissible controls are equal iff their representatives agree a.e. on `[0, T]`. -/
theorem AdmissibleControl.eq_iff_ae_eq {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    {u₁ u₂ : AdmissibleControl T U Z} :
    u₁ = u₂ ↔ u₁.rep =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂.rep := by
  constructor
  · rintro rfl; exact EventuallyEq.rfl
  · intro h
    ext1
    exact AEEqFun.ext h

/-- Constant admissible control taking value `v ∈ U`. -/
@[expose, nolint defsWithUnderscore]
def AdmissibleControl.const (T : ℝ) {U : Set (EuclideanSpace ℝ (Fin m))} (Z : Set ℝ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ U) : AdmissibleControl T U Z :=
  AdmissibleControl.mkOfFun (fun _ ↦ v) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ hv)

/-- **The bang-bang metric $d^*$** on measurable functions $u_1, u_2 : \mathbb{R} \to \mathbb{R}^m$
with respect to a fixed set $Z \subseteq [0, T]$ (Section 2, lines 289–294):
- If $Z = \emptyset$: $d^*(u_1, u_2) = 0$ if $u_1 = u_2$ a.e. on $[0, T]$, and $T$ otherwise.
- If $Z \neq \emptyset$:
  $d^*(u_1, u_2) = \inf\{\varepsilon > 0 \mid u_1(t) = u_2(t)$ a.e. on $\Sigma(\varepsilon)\}$. -/
@[expose, nolint defsWithUnderscore]
def bangBangDist (T : ℝ) (Z : Set ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let _ := Classical.propDecidable
  if Z = ∅ then
    if u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂ then 0 else max T 0
  else
    sInf {ε : ℝ | 0 < ε ∧ ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₂ t}

/-- Definitional unfolding of `bangBangDist`. -/
theorem bangBangDist_def (T : ℝ) (Z : Set ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u₁ u₂ =
      let _ := Classical.propDecidable
      if Z = ∅ then
        if u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂ then 0 else max T 0
      else
        sInf {ε : ℝ | 0 < ε ∧ ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₂ t} := rfl

/-- The feasible radius set entering the infimum defining `bangBangDist`. -/
private def bangBangRadiusSet (T : ℝ) (Z : Set ℝ)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₂ t}

private lemma bddBelow_bangBangRadiusSet (T : ℝ) (Z : Set ℝ)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    BddBelow (bangBangRadiusSet T Z u₁ u₂) :=
  ⟨0, fun _ hε ↦ hε.1.le⟩

private lemma nonempty_bangBangRadiusSet {T : ℝ} (hT : 0 < T) {Z : Set ℝ}
    (hZne : Z.Nonempty) (hZsub : Z ⊆ Icc (0 : ℝ) T)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    (bangBangRadiusSet T Z u₁ u₂).Nonempty := by
  refine ⟨T, hT, ?_⟩
  rw [offZeroSet_eq_empty_of_ge hZne hZsub le_rfl]
  simp

private lemma bangBangDist_of_eq_empty {T : ℝ} {Z : Set ℝ} (hZ : Z = ∅)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u₁ u₂ =
      let _ := Classical.propDecidable
      if u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂ then 0 else max T 0 := by
  rw [bangBangDist_def, hZ]
  simp

private lemma bangBangDist_of_eq_empty_ae {T : ℝ} {Z : Set ℝ} (hZ : Z = ∅)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (h : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂) :
    bangBangDist T Z u₁ u₂ = 0 := by
  classical
  rw [bangBangDist_of_eq_empty hZ]; dsimp only; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma bangBangDist_of_eq_empty_not_ae {T : ℝ} {Z : Set ℝ} (hZ : Z = ∅)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (h : ¬ (u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂)) :
    bangBangDist T Z u₁ u₂ = max T 0 := by
  classical
  rw [bangBangDist_of_eq_empty hZ]; dsimp only; exact ite_eq_right_iff.mpr fun hy ↦ absurd hy h

private lemma bangBangDist_of_ne_empty (T : ℝ) {Z : Set ℝ} (hZ : Z ≠ ∅)
    (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u₁ u₂ = sInf (bangBangRadiusSet T Z u₁ u₂) := by
  rw [bangBangDist_def]
  change (if Z = ∅ then _ else sInf (bangBangRadiusSet T Z u₁ u₂)) = _
  simp [hZ]

theorem bangBangDist_nonneg (T : ℝ) (Z : Set ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ bangBangDist T Z u₁ u₂ := by
  classical
  by_cases hZ : Z = ∅
  · by_cases h : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂
    · rw [bangBangDist_of_eq_empty_ae hZ h]
    · rw [bangBangDist_of_eq_empty_not_ae hZ h]; exact le_max_right T 0
  · rw [bangBangDist_of_ne_empty T hZ]
    exact Real.sInf_nonneg fun _ hε ↦ hε.1.le

theorem bangBangDist_self (T : ℝ) (Z : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u u = 0 := by
  classical
  by_cases hZ : Z = ∅
  · exact bangBangDist_of_eq_empty_ae hZ EventuallyEq.rfl
  · rw [bangBangDist_of_ne_empty T hZ]
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ hε ↦ hε.1.le)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    exact csInf_le (bddBelow_bangBangRadiusSet T Z u u) ⟨hδ, Eventually.of_forall fun _ ↦ rfl⟩

theorem bangBangDist_comm (T : ℝ) (Z : Set ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u₁ u₂ = bangBangDist T Z u₂ u₁ := by
  classical
  by_cases hZ : Z = ∅
  · by_cases h12 : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂
    · rw [bangBangDist_of_eq_empty_ae hZ h12, bangBangDist_of_eq_empty_ae hZ h12.symm]
    · have h21 : ¬ (u₂ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₁) := fun h ↦ h12 h.symm
      rw [bangBangDist_of_eq_empty_not_ae hZ h12, bangBangDist_of_eq_empty_not_ae hZ h21]
  · rw [bangBangDist_of_ne_empty T hZ, bangBangDist_of_ne_empty T hZ]
    congr 1
    ext ε
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.mono fun _ ht ↦ ht.symm,
      fun h ↦ h.mono fun _ ht ↦ ht.symm⟩

theorem bangBangDist_congr_ae {T : ℝ} {Z : Set ℝ} {u₁ v₁ u₂ v₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (h1 : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v₁)
    (h2 : u₂ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v₂) :
    bangBangDist T Z u₁ u₂ = bangBangDist T Z v₁ v₂ := by
  classical
  by_cases hZ : Z = ∅
  · by_cases hu : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂
    · rw [bangBangDist_of_eq_empty_ae hZ hu,
        bangBangDist_of_eq_empty_ae hZ (h1.symm.trans (hu.trans h2))]
    · have hv : ¬ (v₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v₂) :=
        fun h ↦ hu (h1.trans (h.trans h2.symm))
      rw [bangBangDist_of_eq_empty_not_ae hZ hu, bangBangDist_of_eq_empty_not_ae hZ hv]
  · rw [bangBangDist_of_ne_empty T hZ, bangBangDist_of_ne_empty T hZ]
    congr 1
    ext ε
    refine and_congr_right fun _ ↦ ?_
    have hsub : offZeroSet T Z ε ⊆ Icc (0 : ℝ) T := sdiff_subset
    have h1' : u₁ =ᵐ[volume.restrict (offZeroSet T Z ε)] v₁ :=
      ae_restrict_of_ae_restrict_of_subset hsub h1
    have h2' : u₂ =ᵐ[volume.restrict (offZeroSet T Z ε)] v₂ :=
      ae_restrict_of_ae_restrict_of_subset hsub h2
    exact ⟨fun h ↦ by filter_upwards [h1', h, h2'] with t a b c; exact a.symm.trans (b.trans c),
      fun h ↦ by filter_upwards [h1', h, h2'] with t a b c; exact a.trans (b.trans c.symm)⟩

/-- **Shift invariance of `bangBangDist`**: $d^*(u_1 + w, u_2 + w) = d^*(u_1, u_2)$. -/
theorem bangBangDist_add_right (T : ℝ) (Z : Set ℝ)
    (u₁ u₂ w : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z (fun t ↦ u₁ t + w t) (fun t ↦ u₂ t + w t) = bangBangDist T Z u₁ u₂ := by
  classical
  have hiff : ∀ (μ : Measure ℝ),
      ((fun t ↦ u₁ t + w t) =ᵐ[μ] (fun t ↦ u₂ t + w t)) ↔ (u₁ =ᵐ[μ] u₂) := fun μ ↦
    ⟨fun h ↦ h.mono fun t ht ↦ add_right_cancel ht,
      fun h ↦ h.mono fun t ht ↦ congrArg (· + w t) ht⟩
  by_cases hZ : Z = ∅
  · by_cases hu : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂
    · rw [bangBangDist_of_eq_empty_ae hZ ((hiff _).mpr hu), bangBangDist_of_eq_empty_ae hZ hu]
    · have hw : ¬ ((fun t ↦ u₁ t + w t) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
          (fun t ↦ u₂ t + w t)) := fun h ↦ hu ((hiff _).mp h)
      rw [bangBangDist_of_eq_empty_not_ae hZ hw, bangBangDist_of_eq_empty_not_ae hZ hu]
  · rw [bangBangDist_of_ne_empty T hZ, bangBangDist_of_ne_empty T hZ]
    congr 1
    ext ε
    exact and_congr_right fun _ ↦ hiff _

/-- Upper bound for `bangBangDist` when $u_1 = u_2$ a.e. on $\Sigma(\varepsilon)$ for
$\varepsilon > 0$. -/
theorem bangBangDist_le_of_ae_eq_offZeroSet {T : ℝ} {Z : Set ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₂ t) :
    bangBangDist T Z u₁ u₂ ≤ ε := by
  classical
  by_cases hZ : Z = ∅
  · rw [hZ, offZeroSet_empty] at h
    rw [bangBangDist_of_eq_empty_ae hZ h]
    exact hε.le
  · rw [bangBangDist_of_ne_empty T hZ]
    exact csInf_le (bddBelow_bangBangRadiusSet T Z u₁ u₂) ⟨hε, h⟩

/-- Upper bound for `bangBangDist` including the $\varepsilon = 0$ case: if $u_1 = u_2$ a.e. on
$\Sigma(\varepsilon)$ for $\varepsilon \ge 0$, then $d^*(u_1, u_2) \le \varepsilon$. -/
theorem bangBangDist_le_of_ae_eq_offZeroSet_nonneg {T : ℝ} {Z : Set ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₂ t) :
    bangBangDist T Z u₁ u₂ ≤ ε := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    have hsub : offZeroSet T Z δ ⊆ offZeroSet T Z 0 := offZeroSet_antitone hδ.le
    exact bangBangDist_le_of_ae_eq_offZeroSet hδ
      (ae_restrict_of_ae_restrict_of_subset hsub h)
  · exact bangBangDist_le_of_ae_eq_offZeroSet hpos h

/-- **Ultrametric triangle inequality for `bangBangDist`**: when $Z \subseteq [0, T]$,
$d^*(u_1, u_3) \le \max(d^*(u_1, u_2), d^*(u_2, u_3)) \le d^*(u_1, u_2) + d^*(u_2, u_3)$. -/
theorem bangBangDist_triangle_max {T : ℝ} (hT : 0 < T) {Z : Set ℝ}
    (hZsub : Z ⊆ Icc (0 : ℝ) T) (u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u₁ u₃ ≤ max (bangBangDist T Z u₁ u₂) (bangBangDist T Z u₂ u₃) := by
  classical
  by_cases hZ : Z = ∅
  · by_cases h13 : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₃
    · rw [bangBangDist_of_eq_empty_ae hZ h13]
      exact le_max_of_le_left (bangBangDist_nonneg T Z u₁ u₂)
    · rw [bangBangDist_of_eq_empty_not_ae hZ h13]
      by_cases h12 : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂
      · have h23 : ¬ (u₂ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₃) := fun h ↦ h13 (h12.trans h)
        rw [bangBangDist_of_eq_empty_not_ae hZ h23]
        exact le_max_right _ _
      · rw [bangBangDist_of_eq_empty_not_ae hZ h12]
        exact le_max_left _ _
  · have hZne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ
    have hne12 := nonempty_bangBangRadiusSet hT hZne hZsub u₁ u₂
    have hne23 := nonempty_bangBangRadiusSet hT hZne hZsub u₂ u₃
    have hd12 := bangBangDist_of_ne_empty T hZ u₁ u₂
    have hd23 := bangBangDist_of_ne_empty T hZ u₂ u₃
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlt12 : sInf (bangBangRadiusSet T Z u₁ u₂) < bangBangDist T Z u₁ u₂ + δ := by
      rw [← hd12]; linarith
    have hlt23 : sInf (bangBangRadiusSet T Z u₂ u₃) < bangBangDist T Z u₂ u₃ + δ := by
      rw [← hd23]; linarith
    obtain ⟨ε₁, ⟨hε₁_pos, hε₁_ae⟩, hε₁_lt⟩ := exists_lt_of_csInf_lt hne12 hlt12
    obtain ⟨ε₂, ⟨hε₂_pos, hε₂_ae⟩, hε₂_lt⟩ := exists_lt_of_csInf_lt hne23 hlt23
    let ε : ℝ := max ε₁ ε₂
    have hε_pos : 0 < ε := lt_of_lt_of_le hε₁_pos (le_max_left _ _)
    have h12' : ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₂ t :=
      ae_restrict_of_ae_restrict_of_subset (offZeroSet_antitone (le_max_left _ _)) hε₁_ae
    have h23' : ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₂ t = u₃ t :=
      ae_restrict_of_ae_restrict_of_subset (offZeroSet_antitone (le_max_right _ _)) hε₂_ae
    have h13_ae : ∀ᵐ t ∂volume.restrict (offZeroSet T Z ε), u₁ t = u₃ t := by
      filter_upwards [h12', h23'] with t h1 h2; exact h1.trans h2
    have h13 : bangBangDist T Z u₁ u₃ ≤ ε :=
      bangBangDist_le_of_ae_eq_offZeroSet hε_pos h13_ae
    have hε_le : ε ≤ max (bangBangDist T Z u₁ u₂) (bangBangDist T Z u₂ u₃) + δ := by
      refine max_le ?_ ?_
      · linarith [le_max_left (bangBangDist T Z u₁ u₂) (bangBangDist T Z u₂ u₃)]
      · linarith [le_max_right (bangBangDist T Z u₁ u₂) (bangBangDist T Z u₂ u₃)]
    exact h13.trans hε_le

theorem bangBangDist_triangle {T : ℝ} (hT : 0 < T) {Z : Set ℝ}
    (hZsub : Z ⊆ Icc (0 : ℝ) T) (u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ (Fin m)) :
    bangBangDist T Z u₁ u₃ ≤ bangBangDist T Z u₁ u₂ + bangBangDist T Z u₂ u₃ :=
  (bangBangDist_triangle_max hT hZsub u₁ u₂ u₃).trans
    (max_le (le_add_of_nonneg_right (bangBangDist_nonneg T Z u₂ u₃))
      (le_add_of_nonneg_left (bangBangDist_nonneg T Z u₁ u₂)))

/-- **Definiteness of `bangBangDist`**: if $Z \subseteq [0, T]$ is compact with Lebesgue measure $0$
(in particular if $Z$ is finite), then $d^*(u_1, u_2) = 0$ implies $u_1 = u_2$ a.e. on $[0, T]$. -/
theorem ae_eq_of_bangBangDist_eq_zero {T : ℝ} (hT : 0 < T) {Z : Set ℝ}
    (hZcomp : IsCompact Z) (hZsub : Z ⊆ Icc (0 : ℝ) T) (hZnull : volume Z = 0)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)} (h0 : bangBangDist T Z u₁ u₂ = 0) :
    u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u₂ := by
  classical
  by_cases hZ : Z = ∅
  · rw [bangBangDist_of_eq_empty hZ] at h0
    dsimp only at h0
    split_ifs at h0 with h12
    · exact h12
    · have : 0 < max T 0 := lt_of_lt_of_le hT (le_max_left T 0)
      linarith
  · have hZne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ
    have hne := nonempty_bangBangRadiusSet hT hZne hZsub u₁ u₂
    have hinf0 : sInf (bangBangRadiusSet T Z u₁ u₂) = 0 := by
      rwa [bangBangDist_of_ne_empty T hZ] at h0
    have hstep : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (offZeroSet T Z (1 / ((k : ℝ) + 1))),
        u₁ t = u₂ t := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : sInf (bangBangRadiusSet T Z u₁ u₂) < 1 / ((k : ℝ) + 1) := by linarith
      obtain ⟨ε, ⟨_, hε_ae⟩, hε_lt⟩ := exists_lt_of_csInf_lt hne hlt
      exact ae_restrict_of_ae_restrict_of_subset (offZeroSet_antitone hε_lt.le) hε_ae
    have hunion : (⋃ k : ℕ, offZeroSet T Z (1 / ((k : ℝ) + 1))) = Icc (0 : ℝ) T \ Z := by
      ext t
      simp only [mem_iUnion, mem_offZeroSet_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨k, ht0T, hgt⟩
        refine ⟨ht0T, fun htZ ↦ ?_⟩
        have := hgt t htZ
        rw [sub_self, abs_zero] at this
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      · rintro ⟨ht0T, htZ⟩
        have hpos : 0 < infDist t Z :=
          (hZcomp.isClosed.notMem_iff_infDist_pos hZne).mp htZ
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        refine ⟨k, ht0T, fun z hz ↦ ?_⟩
        have hle : infDist t Z ≤ dist t z := infDist_le_dist_of_mem hz
        rw [Real.dist_eq] at hle
        exact lt_of_lt_of_le hk hle
    have hmeas_k : ∀ k : ℕ, MeasurableSet (offZeroSet T Z (1 / ((k : ℝ) + 1))) := fun k ↦
      measurableSet_offZeroSet_of_isCompact hZcomp _
    have hae_union : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T \ Z), u₁ t = u₂ t := by
      rw [← hunion, ae_restrict_iff' (MeasurableSet.iUnion hmeas_k)]
      have hcount : ∀ᵐ t, ∀ k : ℕ, t ∈ offZeroSet T Z (1 / ((k : ℝ) + 1)) → u₁ t = u₂ t := by
        rw [ae_all_iff]
        intro k
        exact (ae_restrict_iff' (hmeas_k k)).mp (hstep k)
      filter_upwards [hcount] with t ht htU
      obtain ⟨k, hk⟩ := mem_iUnion.mp htU
      exact ht k hk
    have hdiff_ae : (Icc (0 : ℝ) T \ Z : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) T :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hZnull)
    rwa [Measure.restrict_congr_set hdiff_ae] at hae_union

/-- **Metric space structure on `AdmissibleControl T U Z`** for any `T > 0` and compact null set
`Z ⊆ [0, T]` (in particular, any finite switching-zero set `Z ⊆ [0, T]`). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def metricSpaceAdmissibleControl {T : ℝ} (hT : 0 < T) {U : Set (EuclideanSpace ℝ (Fin m))}
    {Z : Set ℝ} (hZcomp : IsCompact Z) (hZsub : Z ⊆ Icc (0 : ℝ) T) (hZnull : volume Z = 0) :
    MetricSpace (AdmissibleControl T U Z) where
  dist u₁ u₂ := bangBangDist T Z u₁.rep u₂.rep
  dist_self u := bangBangDist_self T Z u.rep
  dist_comm u₁ u₂ := bangBangDist_comm T Z u₁.rep u₂.rep
  dist_triangle u₁ u₂ u₃ := bangBangDist_triangle hT hZsub u₁.rep u₂.rep u₃.rep
  eq_of_dist_eq_zero {u₁ u₂} h :=
    AdmissibleControl.eq_iff_ae_eq.mpr
      (ae_eq_of_bangBangDist_eq_zero hT hZcomp hZsub hZnull h)

/-- The $L^1([0, T]; \mathbb{R}^m)$ distance between two measurable controls. -/
@[expose, nolint defsWithUnderscore]
def l1Dist (T : ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ t in Icc (0 : ℝ) T, ‖u₁ t - u₂ t‖

/-- Definitional unfolding of `l1Dist`. -/
theorem l1Dist_def (T : ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    l1Dist T u₁ u₂ = ∫ t in Icc (0 : ℝ) T, ‖u₁ t - u₂ t‖ := rfl

theorem l1Dist_nonneg (T : ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ l1Dist T u₁ u₂ :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _

theorem l1Dist_comm (T : ℝ) (u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)) :
    l1Dist T u₁ u₂ = l1Dist T u₂ u₁ := by
  simp only [l1Dist_def, norm_sub_rev]

theorem l1Dist_congr_ae {T : ℝ} {u₁ v₁ u₂ v₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (h1 : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v₁)
    (h2 : u₂ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v₂) :
    l1Dist T u₁ u₂ = l1Dist T v₁ v₂ := by
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h1,
    (ae_restrict_iff' measurableSet_Icc).mp h2] with t h1t h2t ht
  rw [h1t ht, h2t ht]

/-- **Comparison between $L^1$ distance and the bang-bang metric $d^*$**: for any bounded set $U$
with $\forall x, y \in U,\; \|x - y\| \le D$ and any finite set $Z \subseteq [0, T]$,
$\|u_1 - u_2\|_{L^1([0, T])} \le C \, d^*(u_1, u_2)$ with $C = 2 D |Z|$ when $Z \neq \emptyset$
and $C = D$ when $Z = \emptyset$. -/
theorem l1Dist_le_mul_bangBangDist {T : ℝ} (hT : 0 < T) {U : Set (EuclideanSpace ℝ (Fin m))}
    {D : ℝ} (hD : 0 ≤ D) (hUdiam : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ D)
    {Z : Set ℝ} (hZfin : Z.Finite) (hZsub : Z ⊆ Icc (0 : ℝ) T)
    (u₁ u₂ : AdmissibleControl T U Z) :
    l1Dist T u₁.rep u₂.rep ≤
      (if Z = ∅ then D else 2 * D * (hZfin.toFinset.card : ℝ)) *
        bangBangDist T Z u₁.rep u₂.rep := by
  classical
  have hint : IntegrableOn (fun t ↦ ‖u₁.rep t - u₂.rep t‖) (Icc (0 : ℝ) T) := by
    refine (integrableOn_const (C := D) (hs := measure_Icc_lt_top.ne)).mono'
      (u₁.aestronglyMeasurable_rep.sub u₂.aestronglyMeasurable_rep).norm ?_
    filter_upwards [u₁.ae_mem_rep, u₂.ae_mem_rep] with t h1 h2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hUdiam _ h1 _ h2
  by_cases hZ : Z = ∅
  · rw [bangBangDist_of_eq_empty hZ]
    dsimp only
    simp only [hZ, ↓reduceIte]
    split_ifs with h12
    · rw [mul_zero, l1Dist_def]
      have hzero : (fun t ↦ ‖u₁.rep t - u₂.rep t‖) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [h12] with t ht
        simp [ht]
      rw [integral_congr_ae hzero, integral_zero]
    · rw [max_eq_left hT.le, l1Dist_def]
      calc ∫ t in Icc (0 : ℝ) T, ‖u₁.rep t - u₂.rep t‖
          ≤ ∫ _ in Icc (0 : ℝ) T, D := by
            refine integral_mono_ae hint
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
            filter_upwards [u₁.ae_mem_rep, u₂.ae_mem_rep] with t h1 h2
            exact hUdiam _ h1 _ h2
        _ = D * T := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hT.le, mul_comm]
  · simp only [hZ, ↓reduceIte]
    have hZne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ
    have hne := nonempty_bangBangRadiusSet hT hZne hZsub u₁.rep u₂.rep
    have hstep : ∀ ε ∈ bangBangRadiusSet T Z u₁.rep u₂.rep,
        l1Dist T u₁.rep u₂.rep ≤ 2 * D * (hZfin.toFinset.card : ℝ) * ε := by
      rintro ε ⟨hε_pos, hε_ae⟩
      let S : Set ℝ := Z + Icc (-ε) ε
      have hS_meas : MeasurableSet S :=
        (isCompact_add_Icc_of_isCompact hZfin.isCompact ε).isClosed.measurableSet
      have hvolS : volume S ≤ ENNReal.ofReal (2 * ε * (hZfin.toFinset.card : ℝ)) := by
        have hS_eq : S = ⋃ z ∈ hZfin.toFinset, Icc (z - ε) (z + ε) := by
          ext t
          simp only [S, Set.mem_add, mem_Icc, mem_iUnion, Finite.mem_toFinset]
          constructor
          · rintro ⟨z, hz, y, hy, rfl⟩
            exact ⟨z, hz, by linarith [hy.1], by linarith [hy.2]⟩
          · rintro ⟨z, hz, ht1, ht2⟩
            exact ⟨z, hz, t - z, ⟨by linarith, by linarith⟩, by ring⟩
        rw [hS_eq]
        calc volume (⋃ z ∈ hZfin.toFinset, Icc (z - ε) (z + ε))
            ≤ ∑ z ∈ hZfin.toFinset, volume (Icc (z - ε) (z + ε)) := measure_biUnion_finset_le _ _
          _ = ∑ _z ∈ hZfin.toFinset, ENNReal.ofReal (2 * ε) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Real.volume_Icc]; ring_nf
          _ = (hZfin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * ε) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (2 * ε * (hZfin.toFinset.card : ℝ)) := by
              rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * ε),
                ENNReal.ofReal_natCast, mul_comm]
      have hsplit : l1Dist T u₁.rep u₂.rep =
          (∫ t in Icc (0 : ℝ) T ∩ S, ‖u₁.rep t - u₂.rep t‖) +
            ∫ t in offZeroSet T Z ε, ‖u₁.rep t - u₂.rep t‖ := by
        rw [l1Dist_def, offZeroSet_def]
        have hun : Icc (0 : ℝ) T ∩ S ∪ Icc (0 : ℝ) T \ S = Icc (0 : ℝ) T :=
          inter_union_sdiff _ _
        have hdisj : Disjoint (Icc (0 : ℝ) T ∩ S) (Icc (0 : ℝ) T \ S) :=
          disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        rw [← setIntegral_union hdisj (measurableSet_Icc.diff hS_meas)
          (hint.mono_set inter_subset_left) (hint.mono_set sdiff_subset), hun]
      have hoff0 : (∫ t in offZeroSet T Z ε, ‖u₁.rep t - u₂.rep t‖) = 0 := by
        have hz : (fun t ↦ ‖u₁.rep t - u₂.rep t‖) =ᵐ[volume.restrict (offZeroSet T Z ε)]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [hε_ae] with t ht
          simp [ht]
        rw [integral_congr_ae hz, integral_zero]
      rw [hsplit, hoff0, add_zero]
      have hmeas_inter_fin : volume (Icc (0 : ℝ) T ∩ S) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
      have hvolS_ne_top : volume S ≠ ⊤ := (hvolS.trans_lt ENNReal.ofReal_lt_top).ne
      have hvol_le1 : (volume (Icc (0 : ℝ) T ∩ S)).toReal ≤ (volume S).toReal :=
        ENNReal.toReal_mono hvolS_ne_top (measure_mono inter_subset_right)
      have hvol_le2 : (volume S).toReal ≤
          (ENNReal.ofReal (2 * ε * (hZfin.toFinset.card : ℝ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolS
      calc ∫ t in Icc (0 : ℝ) T ∩ S, ‖u₁.rep t - u₂.rep t‖
          ≤ ∫ _ in Icc (0 : ℝ) T ∩ S, D := by
            refine integral_mono_ae (hint.mono_set inter_subset_left)
              (integrableOn_const (hs := hmeas_inter_fin)) ?_
            have hsub : Icc (0 : ℝ) T ∩ S ⊆ Icc (0 : ℝ) T := inter_subset_left
            have h1 := ae_restrict_of_ae_restrict_of_subset hsub u₁.ae_mem_rep
            have h2 := ae_restrict_of_ae_restrict_of_subset hsub u₂.ae_mem_rep
            filter_upwards [h1, h2] with t ht1 ht2
            exact hUdiam _ ht1 _ ht2
        _ = (volume (Icc (0 : ℝ) T ∩ S)).toReal * D := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ (volume S).toReal * D := mul_le_mul_of_nonneg_right hvol_le1 hD
        _ ≤ (ENNReal.ofReal (2 * ε * (hZfin.toFinset.card : ℝ))).toReal * D :=
            mul_le_mul_of_nonneg_right hvol_le2 hD
        _ = 2 * D * (hZfin.toFinset.card : ℝ) * ε := by
            rw [ENNReal.toReal_ofReal (by positivity)]; ring
    have hd_eq := bangBangDist_of_ne_empty T hZ u₁.rep u₂.rep
    by_cases hC0 : 2 * D * (hZfin.toFinset.card : ℝ) = 0
    · obtain ⟨ε, hε⟩ := hne
      have hle := hstep ε hε
      rw [hC0, zero_mul] at hle ⊢
      exact hle
    · have hCpos : 0 < 2 * D * (hZfin.toFinset.card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hC0)
      rw [hd_eq]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlt : sInf (bangBangRadiusSet T Z u₁.rep u₂.rep) <
          sInf (bangBangRadiusSet T Z u₁.rep u₂.rep) + δ / (2 * D * (hZfin.toFinset.card : ℝ)) :=
        lt_add_of_pos_right _ (div_pos hδ hCpos)
      obtain ⟨ε, hε, hε_lt⟩ := exists_lt_of_csInf_lt hne hlt
      calc l1Dist T u₁.rep u₂.rep
          ≤ 2 * D * (hZfin.toFinset.card : ℝ) * ε := hstep ε hε
        _ ≤ 2 * D * (hZfin.toFinset.card : ℝ) *
              (sInf (bangBangRadiusSet T Z u₁.rep u₂.rep) +
                δ / (2 * D * (hZfin.toFinset.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hε_lt.le hCpos.le
        _ = 2 * D * (hZfin.toFinset.card : ℝ) * sInf (bangBangRadiusSet T Z u₁.rep u₂.rep) + δ := by
            rw [mul_add, mul_div_cancel₀ _ hCpos.ne']

end BangBangMetric

/-! ### 2. Sobolev Space $W^{1,1}([0, T]; \mathbb{R}^n)$ -/

section W11Space

variable {n : ℕ}

/-- **The Sobolev space $W^{1,1}([0, T]; \mathbb{R}^n)$**: absolutely continuous functions
$x : [0, T] \to \mathbb{R}^n$ (extended canonically to $\mathbb{R}$ by clamping outside $[0, T]$
so equality of underlying functions on $\mathbb{R}$ coincides with equality on $[0, T]$), equipped
with the $W^{1,1}$ norm $\|x\|_{1,1} = \int_0^T \|x(t)\|\,dt + \int_0^T \|\dot x(t)\|\,dt$. -/
@[ext]
structure W11Interval (T : ℝ) (n : ℕ) where
  /-- Continuous representative on `[0, T]` extended constantly outside `[0, T]`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Absolute continuity on `[0, T]`. -/
  ac : AbsolutelyContinuousOnInterval toFun 0 T
  /-- Canonical clamping outside `[0, T]` for extensionality on `[0, T]`. -/
  eq_zero_of_le : ∀ t ≤ 0, toFun t = toFun 0
  /-- Canonical clamping above `T` for extensionality on `[0, T]`. -/
  eq_T_of_ge : ∀ t ≥ T, toFun t = toFun T

@[nolint defsWithUnderscore]
instance (T : ℝ) (n : ℕ) : CoeFun (W11Interval T n) (fun _ ↦ ℝ → EuclideanSpace ℝ (Fin n)) where
  coe x := x.toFun

/-- Construct a `W11Interval T n` from any function that is `AbsolutelyContinuousOnInterval` on
`[0, T]` (with `0 ≤ T`), clamping it outside `[0, T]`. -/
@[expose, nolint defsWithUnderscore]
def W11Interval.ofAC {T : ℝ} (hT : 0 ≤ T) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : AbsolutelyContinuousOnInterval x 0 T) : W11Interval T n where
  toFun t := x (projIcc 0 T hT t)
  ac := hx.congr fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    rw [projIcc_of_mem hT ht]
  eq_zero_of_le t ht := by rw [projIcc_of_le_left hT ht, projIcc_left]
  eq_T_of_ge t ht := by rw [projIcc_of_right_le hT ht, projIcc_right]

@[simp]
theorem W11Interval.ofAC_apply_of_mem {T : ℝ} (hT : 0 ≤ T) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : AbsolutelyContinuousOnInterval x 0 T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    W11Interval.ofAC hT x hx t = x t := by
  change x (projIcc 0 T hT t) = x t
  rw [projIcc_of_mem hT ht]

theorem W11Interval.continuousOn {T : ℝ} (x : W11Interval T n) (hT : 0 ≤ T) :
    ContinuousOn x (Icc (0 : ℝ) T) := by
  simpa [uIcc_of_le hT] using x.ac.continuousOn

theorem W11Interval.integrableOn_val {T : ℝ} (hT : 0 ≤ T) (x : W11Interval T n) :
    IntegrableOn x (Icc (0 : ℝ) T) :=
  (x.continuousOn hT).integrableOn_Icc

theorem W11Interval.integrableOn_deriv {T : ℝ} (hT : 0 ≤ T) (x : W11Interval T n) :
    IntegrableOn (deriv x) (Icc (0 : ℝ) T) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
    x.ac.intervalIntegrable_deriv_of_finiteDimensional

theorem W11Interval.ae_hasDerivAt {T : ℝ} (hT : 0 ≤ T) (x : W11Interval T n) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt x (deriv x t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [x.ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht htIcc
  exact (ht (uIcc_of_le hT ▸ htIcc)).hasDerivAt

theorem W11Interval.integral_deriv_eq_sub {T : ℝ} (hT : 0 ≤ T) (x : W11Interval T n)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ∫ s in a..b, deriv x s = x b - x a := by
  have hsub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact uIcc_subset_Icc ha hb
  exact (x.ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional

/-- Extensionality on `[0, T]` for `W11Interval T n`: equality on `[0, T]` implies equality. -/
theorem W11Interval.ext_Icc {T : ℝ} (hT : 0 ≤ T) {x y : W11Interval T n}
    (h : ∀ t ∈ Icc (0 : ℝ) T, x t = y t) : x = y := by
  apply W11Interval.ext
  funext t
  rcases le_or_gt t 0 with hle | hgt
  · rw [x.eq_zero_of_le t hle, y.eq_zero_of_le t hle]
    exact h 0 (left_mem_Icc.mpr hT)
  · rcases le_or_gt t T with hleT | hgtT
    · exact h t ⟨hgt.le, hleT⟩
    · rw [x.eq_T_of_ge t hgtT.le, y.eq_T_of_ge t hgtT.le]
      exact h T (right_mem_Icc.mpr hT)

@[nolint defsWithUnderscore]
instance (T : ℝ) (n : ℕ) : Zero (W11Interval T n) where
  zero :=
    { toFun := 0
      ac := (LipschitzWith.const
        (0 : EuclideanSpace ℝ (Fin n))).lipschitzOnWith.absolutelyContinuousOnInterval
      eq_zero_of_le := fun _ _ ↦ rfl
      eq_T_of_ge := fun _ _ ↦ rfl }

@[nolint defsWithUnderscore]
instance (T : ℝ) (n : ℕ) : Add (W11Interval T n) where
  add x y :=
    { toFun := x.toFun + y.toFun
      ac := x.ac.add y.ac
      eq_zero_of_le := fun t ht ↦ by simp [x.eq_zero_of_le t ht, y.eq_zero_of_le t ht]
      eq_T_of_ge := fun t ht ↦ by simp [x.eq_T_of_ge t ht, y.eq_T_of_ge t ht] }

@[nolint defsWithUnderscore]
instance (T : ℝ) (n : ℕ) : Neg (W11Interval T n) where
  neg x :=
    { toFun := -x.toFun
      ac := x.ac.neg
      eq_zero_of_le := fun t ht ↦ by simp [x.eq_zero_of_le t ht]
      eq_T_of_ge := fun t ht ↦ by simp [x.eq_T_of_ge t ht] }

@[nolint defsWithUnderscore]
instance (T : ℝ) (n : ℕ) : Sub (W11Interval T n) where
  sub x y :=
    { toFun := x.toFun - y.toFun
      ac := x.ac.sub y.ac
      eq_zero_of_le := fun t ht ↦ by simp [x.eq_zero_of_le t ht, y.eq_zero_of_le t ht]
      eq_T_of_ge := fun t ht ↦ by simp [x.eq_T_of_ge t ht, y.eq_T_of_ge t ht] }

@[simp] theorem W11Interval.zero_apply (T : ℝ) (n : ℕ) (t : ℝ) : (0 : W11Interval T n) t = 0 := rfl
@[simp] theorem W11Interval.add_apply {T : ℝ} (x y : W11Interval T n) (t : ℝ) :
    (x + y) t = x t + y t := rfl
@[simp] theorem W11Interval.neg_apply {T : ℝ} (x : W11Interval T n) (t : ℝ) :
    (-x) t = -x t := rfl
@[simp] theorem W11Interval.sub_apply {T : ℝ} (x y : W11Interval T n) (t : ℝ) :
    (x - y) t = x t - y t := rfl

/-- The $W^{1,1}([0, T]; \mathbb{R}^n)$ norm:
$\|x\|_{1,1} = \int_0^T \|x(t)\|\,dt + \int_0^T \|\dot x(t)\|\,dt$. -/
@[expose, nolint defsWithUnderscore]
def W11Interval.w11Norm {T : ℝ} (x : W11Interval T n) : ℝ :=
  (∫ t in Icc (0 : ℝ) T, ‖x t‖) + ∫ t in Icc (0 : ℝ) T, ‖deriv x t‖

/-- Definitional unfolding of `W11Interval.w11Norm`. -/
theorem W11Interval.w11Norm_def {T : ℝ} (x : W11Interval T n) :
    x.w11Norm = (∫ t in Icc (0 : ℝ) T, ‖x t‖) + ∫ t in Icc (0 : ℝ) T, ‖deriv x t‖ := rfl

theorem W11Interval.w11Norm_nonneg {T : ℝ} (x : W11Interval T n) : 0 ≤ x.w11Norm := by
  rw [x.w11Norm_def]
  exact add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)

@[simp]
theorem W11Interval.w11Norm_zero (T : ℝ) (n : ℕ) : (0 : W11Interval T n).w11Norm = 0 := by
  simp [W11Interval.w11Norm_def, show ((0 : W11Interval T n) : ℝ → EuclideanSpace ℝ (Fin n)) = 0
    from rfl]

theorem W11Interval.w11Norm_neg {T : ℝ} (x : W11Interval T n) : (-x).w11Norm = x.w11Norm := by
  rw [W11Interval.w11Norm_def, W11Interval.w11Norm_def]
  have h1 : ∀ t, ‖(-x) t‖ = ‖x t‖ := fun t ↦ norm_neg (x t)
  have h2 : ∀ t, ‖deriv (-x) t‖ = ‖deriv x t‖ := fun t ↦ by
    change ‖deriv (fun s ↦ -x s) t‖ = ‖deriv x t‖
    rw [deriv.fun_neg, norm_neg]
  simp_rw [h1, h2]

theorem W11Interval.w11Norm_add_le {T : ℝ} (hT : 0 ≤ T) (x y : W11Interval T n) :
    (x + y).w11Norm ≤ x.w11Norm + y.w11Norm := by
  rw [W11Interval.w11Norm_def, W11Interval.w11Norm_def, W11Interval.w11Norm_def]
  have hval : (∫ t in Icc (0 : ℝ) T, ‖(x + y) t‖) ≤
      (∫ t in Icc (0 : ℝ) T, ‖x t‖) + ∫ t in Icc (0 : ℝ) T, ‖y t‖ := by
    rw [← integral_add (x.integrableOn_val hT).norm (y.integrableOn_val hT).norm]
    exact setIntegral_mono_on ((x + y).integrableOn_val hT).norm
      ((x.integrableOn_val hT).norm.add (y.integrableOn_val hT).norm) measurableSet_Icc
      fun t _ ↦ norm_add_le (x t) (y t)
  have hder : (∫ t in Icc (0 : ℝ) T, ‖deriv (x + y) t‖) ≤
      (∫ t in Icc (0 : ℝ) T, ‖deriv x t‖) + ∫ t in Icc (0 : ℝ) T, ‖deriv y t‖ := by
    rw [← integral_add (x.integrableOn_deriv hT).norm (y.integrableOn_deriv hT).norm]
    refine setIntegral_mono_ae_restrict ((x + y).integrableOn_deriv hT).norm
      ((x.integrableOn_deriv hT).norm.add (y.integrableOn_deriv hT).norm) ?_
    filter_upwards [x.ae_hasDerivAt hT, y.ae_hasDerivAt hT] with t hx hy
    have hxy : HasDerivAt (fun s ↦ (x + y) s) (deriv x t + deriv y t) t := hx.add hy
    rw [hxy.deriv]
    exact norm_add_le _ _
  linarith

theorem W11Interval.eq_zero_of_w11Norm_eq_zero {T : ℝ} (hT : 0 < T) {x : W11Interval T n}
    (h : x.w11Norm = 0) : x = 0 := by
  rw [W11Interval.w11Norm_def] at h
  have h1nn : 0 ≤ ∫ t in Icc (0 : ℝ) T, ‖x t‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have h2nn : 0 ≤ ∫ t in Icc (0 : ℝ) T, ‖deriv x t‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have h1 : (∫ t in Icc (0 : ℝ) T, ‖x t‖) = 0 := by linarith
  have hae : (fun t ↦ ‖x t‖) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (x.integrableOn_val hT.le).norm).mp h1
  have h0_ae : x.toFun =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    hae.mono fun t ht ↦ norm_eq_zero.mp ht
  have heqOn :=
    Measure.eqOn_Icc_of_ae_eq volume hT.ne h0_ae (x.continuousOn hT.le) continuousOn_const
  exact W11Interval.ext_Icc hT.le fun t ht ↦ heqOn ht

/-- `MetricSpace` on `W11Interval T n` induced by the genuine $W^{1,1}$ norm
`d(x, y) = ‖x - y‖_{1,1}` when `T > 0`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def metricSpaceW11Interval {T : ℝ} (hT : 0 < T) (n : ℕ) : MetricSpace (W11Interval T n) where
  dist x y := (x - y).w11Norm
  dist_self x := by
    have : x - x = 0 := by apply W11Interval.ext; funext t; exact sub_self (x t)
    rw [this, W11Interval.w11Norm_zero]
  dist_comm x y := by
    have : x - y = -(y - x) := by apply W11Interval.ext; funext t; exact (neg_sub (y t) (x t)).symm
    rw [this, W11Interval.w11Norm_neg]
  dist_triangle x y z := by
    have : x - z = (x - y) + (y - z) := by
      apply W11Interval.ext; funext t; exact (sub_add_sub_cancel (x t) (y t) (z t)).symm
    rw [this]
    exact W11Interval.w11Norm_add_le hT.le (x - y) (y - z)
  eq_of_dist_eq_zero {x y} h := by
    have h0 := W11Interval.eq_zero_of_w11Norm_eq_zero hT h
    apply W11Interval.ext
    funext t
    have ht : x t - y t = 0 := congrArg (fun w : W11Interval T n ↦ w t) h0
    exact sub_eq_zero.mp ht

/-- Pointwise bound on `W11Interval`: for any `t ∈ [0, T]`,
$\|x(t)\| \le \|x(0)\| + \int_0^T \|\dot x(s)\|\,ds$. -/
theorem W11Interval.norm_apply_le_initial_add_deriv {T : ℝ} (hT : 0 ≤ T) (x : W11Interval T n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖x t‖ ≤ ‖x 0‖ + ∫ s in Icc (0 : ℝ) T, ‖deriv x s‖ := by
  have hftc := x.integral_deriv_eq_sub hT (left_mem_Icc.mpr hT) ht
  have heq : x t = x 0 + ∫ s in (0 : ℝ)..t, deriv x s := by rw [hftc]; abel
  calc ‖x t‖ ≤ ‖x 0‖ + ‖∫ s in (0 : ℝ)..t, deriv x s‖ := by rw [heq]; exact norm_add_le _ _
    _ ≤ ‖x 0‖ + ∫ s in (0 : ℝ)..t, ‖deriv x s‖ := by
        gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ‖x 0‖ + ∫ s in Icc (0 : ℝ) T, ‖deriv x s‖ := by
        gcongr
        rw [intervalIntegral.integral_of_le ht.1]
        exact setIntegral_mono_set (x.integrableOn_deriv hT).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallySubset

/-- Supremum bound from $W^{1,1}$ norm: for `T > 0` and `t ∈ [0, T]`,
$\|x(t)\| \le \max(T^{-1}, 1) \|x\|_{1,1}$. -/
theorem W11Interval.norm_apply_le_mul_w11Norm {T : ℝ} (hT : 0 < T) (x : W11Interval T n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖x t‖ ≤ max T⁻¹ 1 * x.w11Norm := by
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, ‖x t‖ ≤ ‖x s‖ + ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖ := by
    intro s hs
    have hftc := x.integral_deriv_eq_sub hT.le hs ht
    have heq : x t = x s + ∫ r in s..t, deriv x r := by rw [hftc]; abel
    calc ‖x t‖ ≤ ‖x s‖ + ‖∫ r in s..t, deriv x r‖ := by rw [heq]; exact norm_add_le _ _
      _ ≤ ‖x s‖ + ∫ r in uIoc s t, ‖deriv x r‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ‖x s‖ + ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖ := by
          have hmono := setIntegral_mono_set (x.integrableOn_deriv hT.le).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)).eventuallySubset
          linarith
  have hint_const : IntegrableOn (fun _ : ℝ ↦ ‖x t‖) (Icc (0 : ℝ) T) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_rhs : IntegrableOn (fun s ↦ ‖x s‖ + ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖)
      (Icc (0 : ℝ) T) volume :=
    (x.integrableOn_val hT.le).norm.add
      (integrableOn_const (C := ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖) (hs := measure_Icc_lt_top.ne))
  have havg : T * ‖x t‖ ≤
      (∫ s in Icc (0 : ℝ) T, ‖x s‖) + T * ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖ := by
    have hmono := setIntegral_mono_on hint_const hint_rhs measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT.le, integral_add (x.integrableOn_val hT.le).norm
        (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT.le] at hmono
    exact hmono
  have hdiv : ‖x t‖ ≤ T⁻¹ * (∫ s in Icc (0 : ℝ) T, ‖x s‖) + ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖ := by
    have := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hT.le)
    rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hT.ne', one_mul] at this
    exact this
  have hnn1 : 0 ≤ ∫ s in Icc (0 : ℝ) T, ‖x s‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hnn2 : 0 ≤ ∫ r in Icc (0 : ℝ) T, ‖deriv x r‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  rw [W11Interval.w11Norm_def, mul_add]
  linarith [mul_le_mul_of_nonneg_right (le_max_left T⁻¹ 1) hnn1,
    mul_le_mul_of_nonneg_right (le_max_right T⁻¹ 1) hnn2]

end W11Space

/-! ### 3. Product Metric Spaces $\mathcal{Y}$ and $\mathcal{Z}$, and Normal Cone -/

section ProductSpaces

variable {n m : ℕ}

/-- **Domain space**
$\mathcal{Y} = W^{1,1}([0, T]; \mathbb{R}^n) \times W^{1,1}([0, T]; \mathbb{R}^n) \times
\mathcal{U}$ with the sum metric
$d_{\mathcal{Y}}((x_1, p_1, u_1), (x_2, p_2, u_2)) = \|x_1 - x_2\|_{1,1} + \|p_1 - p_2\|_{1,1}
+ d^*(u_1, u_2)$ (Section 2, lines 299, 304). -/
@[ext]
structure StateAdjointControl (T : ℝ) (n m : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (Z : Set ℝ) where
  /-- State trajectory $x \in W^{1,1}([0, T]; \mathbb{R}^n)$. -/
  state : W11Interval T n
  /-- Adjoint (costate) trajectory $p \in W^{1,1}([0, T]; \mathbb{R}^n)$. -/
  adjoint : W11Interval T n
  /-- Admissible control $u \in \mathcal{U}$. -/
  control : AdmissibleControl T U Z

/-- **Domain metric $d_{\mathcal{Y}}$**:
$d_{\mathcal{Y}}(y_1, y_2) = \|x_1 - x_2\|_{1,1} + \|p_1 - p_2\|_{1,1} + d^*(u_1, u_2)$. -/
@[expose, nolint defsWithUnderscore]
def stateAdjointControlDist {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (y₁ y₂ : StateAdjointControl T n m U Z) : ℝ :=
  (y₁.state - y₂.state).w11Norm + (y₁.adjoint - y₂.adjoint).w11Norm +
    bangBangDist T Z y₁.control.rep y₂.control.rep

theorem stateAdjointControlDist_def {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (y₁ y₂ : StateAdjointControl T n m U Z) :
    stateAdjointControlDist y₁ y₂ =
      (y₁.state - y₂.state).w11Norm + (y₁.adjoint - y₂.adjoint).w11Norm +
        bangBangDist T Z y₁.control.rep y₂.control.rep := rfl

/-- `MetricSpace` on `StateAdjointControl T n m U Z` with the paper sum metric $d_{\mathcal{Y}}$. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def metricSpaceStateAdjointControl {T : ℝ} (hT : 0 < T) {U : Set (EuclideanSpace ℝ (Fin m))}
    {Z : Set ℝ} (hZcomp : IsCompact Z) (hZsub : Z ⊆ Icc (0 : ℝ) T) (hZnull : volume Z = 0) :
    MetricSpace (StateAdjointControl T n m U Z) where
  dist := stateAdjointControlDist
  dist_self y := by
    let _ := metricSpaceW11Interval hT n
    let _ := metricSpaceAdmissibleControl hT (U := U) hZcomp hZsub hZnull
    change dist y.state y.state + dist y.adjoint y.adjoint + dist y.control y.control = 0
    simp
  dist_comm y₁ y₂ := by
    let _ := metricSpaceW11Interval hT n
    let _ := metricSpaceAdmissibleControl hT (U := U) hZcomp hZsub hZnull
    change dist y₁.state y₂.state + dist y₁.adjoint y₂.adjoint + dist y₁.control y₂.control =
      dist y₂.state y₁.state + dist y₂.adjoint y₁.adjoint + dist y₂.control y₁.control
    rw [dist_comm y₁.state, dist_comm y₁.adjoint, dist_comm y₁.control]
  dist_triangle y₁ y₂ y₃ := by
    let _ := metricSpaceW11Interval hT n
    let _ := metricSpaceAdmissibleControl hT (U := U) hZcomp hZsub hZnull
    change dist y₁.state y₃.state + dist y₁.adjoint y₃.adjoint + dist y₁.control y₃.control ≤
      (dist y₁.state y₂.state + dist y₁.adjoint y₂.adjoint + dist y₁.control y₂.control) +
      (dist y₂.state y₃.state + dist y₂.adjoint y₃.adjoint + dist y₂.control y₃.control)
    linarith [dist_triangle y₁.state y₂.state y₃.state,
      dist_triangle y₁.adjoint y₂.adjoint y₃.adjoint,
      dist_triangle y₁.control y₂.control y₃.control]
  eq_of_dist_eq_zero {y₁ y₂} h := by
    let _ := metricSpaceW11Interval hT n
    let _ := metricSpaceAdmissibleControl hT (U := U) hZcomp hZsub hZnull
    change dist y₁.state y₂.state + dist y₁.adjoint y₂.adjoint + dist y₁.control y₂.control = 0 at h
    have h1 : dist y₁.state y₂.state = 0 := by
      linarith [dist_nonneg (x := y₁.state) (y := y₂.state),
        dist_nonneg (x := y₁.adjoint) (y := y₂.adjoint),
        dist_nonneg (x := y₁.control) (y := y₂.control)]
    have h2 : dist y₁.adjoint y₂.adjoint = 0 := by
      linarith [dist_nonneg (x := y₁.state) (y := y₂.state),
        dist_nonneg (x := y₁.adjoint) (y := y₂.adjoint),
        dist_nonneg (x := y₁.control) (y := y₂.control)]
    have h3 : dist y₁.control y₂.control = 0 := by
      linarith [dist_nonneg (x := y₁.state) (y := y₂.state),
        dist_nonneg (x := y₁.adjoint) (y := y₂.adjoint),
        dist_nonneg (x := y₁.control) (y := y₂.control)]
    exact StateAdjointControl.ext (eq_of_dist_eq_zero h1) (eq_of_dist_eq_zero h2)
      (eq_of_dist_eq_zero h3)

/-- **Codomain residual space**
$\mathcal{Z} = L^1([0, T]; \mathbb{R}^n) \times \mathbb{R}^n \times L^1([0, T]; \mathbb{R}^n)
\times \mathbb{R}^n \times L^\infty([0, T]; \mathbb{R}^m)$
equipped with the exact paper sum norm
$d_{\mathcal{Z}}(\xi, \eta, \pi, \zeta, \rho) = \|\xi\|_1 + \|\eta\| + \|\pi\|_1 + \|\zeta\| +
\|\rho\|_\infty$ (Section 2, lines 300, 307). -/
@[ext]
structure ResidualSpace (T : ℝ) (n m : ℕ) where
  /-- State ODE residual $\xi \in L^1([0, T]; \mathbb{R}^n)$. -/
  xi : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) T))
  /-- Initial state residual $\eta \in \mathbb{R}^n$. -/
  eta : EuclideanSpace ℝ (Fin n)
  /-- Adjoint ODE residual $\pi \in L^1([0, T]; \mathbb{R}^n)$. -/
  pi : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) T))
  /-- Terminal adjoint residual $\zeta \in \mathbb{R}^n$. -/
  zeta : EuclideanSpace ℝ (Fin n)
  /-- Control optimality residual $\rho \in L^\infty([0, T]; \mathbb{R}^m)$. -/
  rho : Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc (0 : ℝ) T))

@[nolint defsWithUnderscore]
instance (T : ℝ) (n m : ℕ) : Zero (ResidualSpace T n m) where
  zero := ⟨0, 0, 0, 0, 0⟩

@[nolint defsWithUnderscore]
instance (T : ℝ) (n m : ℕ) : Add (ResidualSpace T n m) where
  add z₁ z₂ :=
    ⟨z₁.xi + z₂.xi, z₁.eta + z₂.eta, z₁.pi + z₂.pi, z₁.zeta + z₂.zeta, z₁.rho + z₂.rho⟩

@[nolint defsWithUnderscore]
instance (T : ℝ) (n m : ℕ) : Neg (ResidualSpace T n m) where
  neg z := ⟨-z.xi, -z.eta, -z.pi, -z.zeta, -z.rho⟩

@[nolint defsWithUnderscore]
instance (T : ℝ) (n m : ℕ) : Sub (ResidualSpace T n m) where
  sub z₁ z₂ :=
    ⟨z₁.xi - z₂.xi, z₁.eta - z₂.eta, z₁.pi - z₂.pi, z₁.zeta - z₂.zeta, z₁.rho - z₂.rho⟩

/-- Sum norm on `ResidualSpace`:
$\|(\xi, \eta, \pi, \zeta, \rho)\|_{\mathcal{Z}} = \|\xi\|_1 + \|\eta\| + \|\pi\|_1 + \|\zeta\| +
\|\rho\|_\infty$. -/
@[expose, nolint defsWithUnderscore]
def ResidualSpace.resNorm {T : ℝ} (z : ResidualSpace T n m) : ℝ :=
  ‖z.xi‖ + ‖z.eta‖ + ‖z.pi‖ + ‖z.zeta‖ + ‖z.rho‖

theorem ResidualSpace.resNorm_def {T : ℝ} (z : ResidualSpace T n m) :
    z.resNorm = ‖z.xi‖ + ‖z.eta‖ + ‖z.pi‖ + ‖z.zeta‖ + ‖z.rho‖ := rfl

@[simp]
theorem ResidualSpace.resNorm_zero (T : ℝ) (n m : ℕ) : (0 : ResidualSpace T n m).resNorm = 0 := by
  change ‖(0 : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) T)))‖ +
    ‖(0 : EuclideanSpace ℝ (Fin n))‖ +
    ‖(0 : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) T)))‖ +
    ‖(0 : EuclideanSpace ℝ (Fin n))‖ +
    ‖(0 : Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc (0 : ℝ) T)))‖ = 0
  simp

/-- `MetricSpace` on `ResidualSpace T n m` with the exact paper sum metric $d_{\mathcal{Z}}$. -/
@[nolint defsWithUnderscore]
instance instMetricSpaceResidualSpace (T : ℝ) (n m : ℕ) : MetricSpace (ResidualSpace T n m) where
  dist z₁ z₂ := (z₁ - z₂).resNorm
  dist_self z := by
    change ‖z.xi - z.xi‖ + ‖z.eta - z.eta‖ + ‖z.pi - z.pi‖ + ‖z.zeta - z.zeta‖ +
      ‖z.rho - z.rho‖ = 0
    simp
  dist_comm z₁ z₂ := by
    change ‖z₁.xi - z₂.xi‖ + ‖z₁.eta - z₂.eta‖ + ‖z₁.pi - z₂.pi‖ + ‖z₁.zeta - z₂.zeta‖ +
      ‖z₁.rho - z₂.rho‖ =
      ‖z₂.xi - z₁.xi‖ + ‖z₂.eta - z₁.eta‖ + ‖z₂.pi - z₁.pi‖ + ‖z₂.zeta - z₁.zeta‖ +
      ‖z₂.rho - z₁.rho‖
    simp only [norm_sub_rev]
  dist_triangle z₁ z₂ z₃ := by
    change ‖z₁.xi - z₃.xi‖ + ‖z₁.eta - z₃.eta‖ + ‖z₁.pi - z₃.pi‖ + ‖z₁.zeta - z₃.zeta‖ +
      ‖z₁.rho - z₃.rho‖ ≤
      (‖z₁.xi - z₂.xi‖ + ‖z₁.eta - z₂.eta‖ + ‖z₁.pi - z₂.pi‖ + ‖z₁.zeta - z₂.zeta‖ +
        ‖z₁.rho - z₂.rho‖) +
      (‖z₂.xi - z₃.xi‖ + ‖z₂.eta - z₃.eta‖ + ‖z₂.pi - z₃.pi‖ + ‖z₂.zeta - z₃.zeta‖ +
        ‖z₂.rho - z₃.rho‖)
    linarith [norm_sub_le_norm_sub_add_norm_sub z₁.xi z₂.xi z₃.xi,
      norm_sub_le_norm_sub_add_norm_sub z₁.eta z₂.eta z₃.eta,
      norm_sub_le_norm_sub_add_norm_sub z₁.pi z₂.pi z₃.pi,
      norm_sub_le_norm_sub_add_norm_sub z₁.zeta z₂.zeta z₃.zeta,
      norm_sub_le_norm_sub_add_norm_sub z₁.rho z₂.rho z₃.rho]
  eq_of_dist_eq_zero {z₁ z₂} h := by
    change ‖z₁.xi - z₂.xi‖ + ‖z₁.eta - z₂.eta‖ + ‖z₁.pi - z₂.pi‖ + ‖z₁.zeta - z₂.zeta‖ +
      ‖z₁.rho - z₂.rho‖ = 0 at h
    have h1 : ‖z₁.xi - z₂.xi‖ = 0 := by
      linarith [norm_nonneg (z₁.xi - z₂.xi), norm_nonneg (z₁.eta - z₂.eta),
        norm_nonneg (z₁.pi - z₂.pi), norm_nonneg (z₁.zeta - z₂.zeta),
        norm_nonneg (z₁.rho - z₂.rho)]
    have h2 : ‖z₁.eta - z₂.eta‖ = 0 := by
      linarith [norm_nonneg (z₁.xi - z₂.xi), norm_nonneg (z₁.eta - z₂.eta),
        norm_nonneg (z₁.pi - z₂.pi), norm_nonneg (z₁.zeta - z₂.zeta),
        norm_nonneg (z₁.rho - z₂.rho)]
    have h3 : ‖z₁.pi - z₂.pi‖ = 0 := by
      linarith [norm_nonneg (z₁.xi - z₂.xi), norm_nonneg (z₁.eta - z₂.eta),
        norm_nonneg (z₁.pi - z₂.pi), norm_nonneg (z₁.zeta - z₂.zeta),
        norm_nonneg (z₁.rho - z₂.rho)]
    have h4 : ‖z₁.zeta - z₂.zeta‖ = 0 := by
      linarith [norm_nonneg (z₁.xi - z₂.xi), norm_nonneg (z₁.eta - z₂.eta),
        norm_nonneg (z₁.pi - z₂.pi), norm_nonneg (z₁.zeta - z₂.zeta),
        norm_nonneg (z₁.rho - z₂.rho)]
    have h5 : ‖z₁.rho - z₂.rho‖ = 0 := by
      linarith [norm_nonneg (z₁.xi - z₂.xi), norm_nonneg (z₁.eta - z₂.eta),
        norm_nonneg (z₁.pi - z₂.pi), norm_nonneg (z₁.zeta - z₂.zeta),
        norm_nonneg (z₁.rho - z₂.rho)]
    exact ResidualSpace.ext (sub_eq_zero.mp (norm_eq_zero.mp h1))
      (sub_eq_zero.mp (norm_eq_zero.mp h2)) (sub_eq_zero.mp (norm_eq_zero.mp h3))
      (sub_eq_zero.mp (norm_eq_zero.mp h4)) (sub_eq_zero.mp (norm_eq_zero.mp h5))

@[simp]
theorem ResidualSpace.dist_zero_eq_resNorm {T : ℝ} (z : ResidualSpace T n m) :
    dist z 0 = z.resNorm := by
  change ‖z.xi - 0‖ + ‖z.eta - 0‖ + ‖z.pi - 0‖ + ‖z.zeta - 0‖ + ‖z.rho - 0‖ = _
  simp [ResidualSpace.resNorm_def]

/-- **Control-space normal cone $N_{\mathcal{U}}(u) \subseteq L^\infty([0, T]; \mathbb{R}^m)$**
(Section 2, lines 313–317): $v \in N_{\mathcal{U}}(u)$ iff $v(t) \in N_U(u(t))$ for a.e.
$t \in [0, T]$. -/
@[expose, nolint defsWithUnderscore]
def controlNormalCone {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (u : AdmissibleControl T U Z) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc (0 : ℝ) T))) :=
  {v | ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    v t ∈ VariationalAnalysis.convexNormalCone U (u.rep t)}

theorem controlNormalCone_def {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    (u : AdmissibleControl T U Z) :
    controlNormalCone u = {v | ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      v t ∈ VariationalAnalysis.convexNormalCone U (u.rep t)} := rfl

@[simp, grind =]
theorem mem_controlNormalCone_iff {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ}
    {u : AdmissibleControl T U Z}
    {v : Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc (0 : ℝ) T))} :
    v ∈ controlNormalCone u ↔
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        v t ∈ VariationalAnalysis.convexNormalCone U (u.rep t) := Iff.rfl

/-- Integral variational inequality for `v ∈ controlNormalCone u`: for every admissible control
`u' ∈ 𝒰`, $\int_0^T \langle v(t), u'(t) - u(t) \rangle\,dt \le 0$. -/
theorem integral_inner_le_zero_of_mem_controlNormalCone {T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Z : Set ℝ} {u u' : AdmissibleControl T U Z}
    {v : Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc (0 : ℝ) T))}
    (hv : v ∈ controlNormalCone u) :
    ∫ t in Icc (0 : ℝ) T, ⟪v t, u'.rep t - u.rep t⟫ ≤ 0 := by
  have hnonpos : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ⟪v t, u'.rep t - u.rep t⟫ ≤ 0 := by
    filter_upwards [hv, u'.ae_mem_rep] with t hvt hu't
    exact hvt.2 (u'.rep t) hu't
  exact integral_nonpos_of_ae hnonpos

end ProductSpaces

/-! ### 4. Affine Optimal Control Problem, Hamiltonian, Optimality Map, and Assumptions 1–3 -/

section AffineProblem

/-- **Affine optimal control problem** (Section 1, equations `(1)`–`(2)`, lines 173–187):
minimizing $l(x(T)) + \int_0^T [w(t, x(t)) + \langle s(t, x(t)), u(t) \rangle]\,dt$
subject to $\dot x(t) = a(t, x(t)) + B(t, x(t)) u(t)$, $x(0) = x_0$, $u(t) \in U$. -/
structure AffineControlProblem (n m : ℕ) where
  /-- Time horizon $T > 0$. -/
  T : ℝ
  /-- Positivity of the time horizon $T > 0$. -/
  hT : 0 < T
  /-- Initial state $x_0 \in \mathbb{R}^n$. -/
  x0 : EuclideanSpace ℝ (Fin n)
  /-- Control constraint set $U \subseteq \mathbb{R}^m$. -/
  U : Set (EuclideanSpace ℝ (Fin m))
  /-- Drift vector field $a : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$. -/
  a : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Control matrix field $B : \mathbb{R} \times \mathbb{R}^n \to
  \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$. -/
  B : ℝ → EuclideanSpace ℝ (Fin n) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
  /-- State running cost $w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$. -/
  w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Control running cost coefficient $s : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^m$. -/
  s : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Terminal cost $l : \mathbb{R}^n \to \mathbb{R}$. -/
  l : EuclideanSpace ℝ (Fin n) → ℝ

namespace AffineControlProblem

variable {n m : ℕ} (P : AffineControlProblem n m)

/-- Affine state dynamics $f(t, x, u) = a(t, x) + B(t, x) u$. -/
@[expose, nolint defsWithUnderscore]
def dynamics (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  P.a t x + P.B t x u

/-- Definitional unfolding of `AffineControlProblem.dynamics`. -/
theorem dynamics_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    P.dynamics t x u = P.a t x + P.B t x u := rfl

/-- Affine running cost $g(t, x, u) = w(t, x) + \langle s(t, x), u \rangle$. -/
@[expose, nolint defsWithUnderscore]
def runningCost (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.w t x + ⟪P.s t x, u⟫

/-- Definitional unfolding of `AffineControlProblem.runningCost`. -/
theorem runningCost_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    P.runningCost t x u = P.w t x + ⟪P.s t x, u⟫ := rfl

/-- Pontryagin Hamiltonian $H(t, x, u, p) = g(t, x, u) + \langle p, f(t, x, u) \rangle$. -/
@[expose, nolint defsWithUnderscore]
def hamiltonian (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.runningCost t x u + ⟪p, P.dynamics t x u⟫

/-- Definitional unfolding of `AffineControlProblem.hamiltonian`. -/
theorem hamiltonian_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    P.hamiltonian t x u p = P.runningCost t x u + ⟪p, P.dynamics t x u⟫ := rfl

/-- State gradient $\nabla_x H(t, x, u, p)$ via the Hilbert-space Riesz gradient `gradient`. -/
@[expose, nolint defsWithUnderscore]
def gradXHamiltonian (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ P.hamiltonian t y u p) x

/-- Definitional unfolding of `AffineControlProblem.gradXHamiltonian`. -/
theorem gradXHamiltonian_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    P.gradXHamiltonian t x u p = gradient (fun y ↦ P.hamiltonian t y u p) x := rfl

/-- Control gradient $\nabla_u H(t, x, p) = B(t, x)^\top p + s(t, x)$ (switching function). -/
@[expose, nolint defsWithUnderscore]
def gradUHamiltonian (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  (P.B t x).adjoint p + P.s t x

/-- Definitional unfolding of `AffineControlProblem.gradUHamiltonian`. -/
theorem gradUHamiltonian_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    P.gradUHamiltonian t x p = (P.B t x).adjoint p + P.s t x := rfl

/-- The switching function along any trajectory pair $(x, p)$:
$t \mapsto B(t, x(t))^\top p(t) + s(t, x(t))$. -/
@[expose, nolint defsWithUnderscore]
def switchingFunOfPair (x p : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  P.gradUHamiltonian t (x t) (p t)

/-- Definitional unfolding of `AffineControlProblem.switchingFunOfPair`. -/
theorem switchingFunOfPair_def (x p : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    P.switchingFunOfPair x p t = P.gradUHamiltonian t (x t) (p t) := rfl

/-- Terminal cost gradient $\nabla l(x)$. -/
@[expose, nolint defsWithUnderscore]
def gradL (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient P.l x

/-- Definitional unfolding of `AffineControlProblem.gradL`. -/
theorem gradL_def (x : EuclideanSpace ℝ (Fin n)) :
    P.gradL x = gradient P.l x := rfl

/-- Exact identity $\nabla_u H(t, x, u, p) = B(t, x)^\top p + s(t, x)$. -/
theorem hasGradientAt_hamiltonian_u (t : ℝ) (x p : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun v ↦ P.hamiltonian t x v p) (P.gradUHamiltonian t x p) u := by
  have heq : (fun v ↦ P.hamiltonian t x v p) =
      fun v ↦ (P.w t x + ⟪p, P.a t x⟫) + ⟪P.gradUHamiltonian t x p, v⟫ := by
    ext v
    simp only [hamiltonian, runningCost, dynamics, gradUHamiltonian, inner_add_right,
      inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
    (P.gradUHamiltonian t x p)).hasFDerivAt).const_add (P.w t x + ⟪p, P.a t x⟫)

/-- **The optimality map $\Phi : \mathcal{Y} \rightrightarrows \mathcal{Z}$** (Section 1, eq. `(8)`,
lines 224–233): $z = (\xi, \eta, \pi, \zeta, \rho) \in \Phi(x, p, u)$ iff
1. $\xi(t) = -\dot x(t) + f(t, x(t), u(t))$ a.e. on $[0, T]$,
2. $\eta = x(0) - x_0$,
3. $\pi(t) = \dot p(t) + \nabla_x H(t, x(t), u(t), p(t))$ a.e. on $[0, T]$,
4. $\zeta = p(T) - \nabla l(x(T))$,
5. $\rho - \nabla_u H(\cdot, x, p) \in N_{\mathcal{U}}(u)$ (i.e.,
   $\rho(t) - \nabla_u H(t, x(t), p(t)) \in N_U(u(t))$ a.e. on $[0, T]$). -/
@[expose, nolint defsWithUnderscore]
def optimalityMap {Z : Set ℝ} (y : StateAdjointControl P.T n m P.U Z) :
    Set (ResidualSpace P.T n m) :=
  {z |
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      z.xi t = -deriv y.state t + P.dynamics t (y.state t) (y.control.rep t)) ∧
    z.eta = y.state 0 - P.x0 ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      z.pi t = deriv y.adjoint t +
        P.gradXHamiltonian t (y.state t) (y.control.rep t) (y.adjoint t)) ∧
    z.zeta = y.adjoint P.T - P.gradL (y.state P.T) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      z.rho t - P.gradUHamiltonian t (y.state t) (y.adjoint t) ∈
        VariationalAnalysis.convexNormalCone P.U (y.control.rep t))}

theorem optimalityMap_def {Z : Set ℝ} (y : StateAdjointControl P.T n m P.U Z) :
    P.optimalityMap y =
      {z |
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          z.xi t = -deriv y.state t + P.dynamics t (y.state t) (y.control.rep t)) ∧
        z.eta = y.state 0 - P.x0 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          z.pi t = deriv y.adjoint t +
            P.gradXHamiltonian t (y.state t) (y.control.rep t) (y.adjoint t)) ∧
        z.zeta = y.adjoint P.T - P.gradL (y.state P.T) ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          z.rho t - P.gradUHamiltonian t (y.state t) (y.adjoint t) ∈
            VariationalAnalysis.convexNormalCone P.U (y.control.rep t))} := rfl

@[simp, grind =]
theorem mem_optimalityMap_iff {Z : Set ℝ} {y : StateAdjointControl P.T n m P.U Z}
    {z : ResidualSpace P.T n m} :
    z ∈ P.optimalityMap y ↔
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
        z.xi t = -deriv y.state t + P.dynamics t (y.state t) (y.control.rep t)) ∧
      z.eta = y.state 0 - P.x0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
        z.pi t = deriv y.adjoint t +
          P.gradXHamiltonian t (y.state t) (y.control.rep t) (y.adjoint t)) ∧
      z.zeta = y.adjoint P.T - P.gradL (y.state P.T) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
        z.rho t - P.gradUHamiltonian t (y.state t) (y.adjoint t) ∈
          VariationalAnalysis.convexNormalCone P.U (y.control.rep t)) := Iff.rfl

/-- **Assumption 1** (Section 1, lines 190–202):
- $U$ is a nonempty convex compact polytope (`Convex.IsPolytope P.U` and `P.U.Nonempty`).
- $a, B, w, s$ are measurable in $t$ for every $x$, bounded in $t \in [0, T]$ at $x = 0$ (hence
  locally uniformly in $x$ via Lipschitz), and differentiable in $x$ for every $t \in [0, T]$, and
  $l$ is differentiable.
- $a, B, w, s, l$ and their first derivatives in $x$ are globally Lipschitz in $x$, uniformly in
  $t \in [0, T]$ (which yields uniform Lipschitz continuity of $f, g, l$ and their $x$-derivatives
  uniformly in $(t, u) \in [0, T] \times U$ because $U$ is compact). -/
structure SatisfiesAssumption1 : Prop where
  /-- $U$ is a nonempty compact convex polytope. -/
  polytope_U : Convex.IsPolytope P.U
  /-- $U$ is nonempty. -/
  nonempty_U : P.U.Nonempty
  /-- Uniform Lipschitz constant $L \ge 0$ for $a, B, w, s, l$ and their $x$-derivatives. -/
  lip_exists : ∃ L ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ),
    -- Measurability in `t` on `[0, T]` for fixed `x`:
    (∀ x, AEStronglyMeasurable (fun t ↦ P.a t x) (volume.restrict (Icc (0 : ℝ) P.T))) ∧
    (∀ x, AEStronglyMeasurable (fun t ↦ P.B t x) (volume.restrict (Icc (0 : ℝ) P.T))) ∧
    (∀ x, AEStronglyMeasurable (fun t ↦ P.w t x) (volume.restrict (Icc (0 : ℝ) P.T))) ∧
    (∀ x, AEStronglyMeasurable (fun t ↦ P.s t x) (volume.restrict (Icc (0 : ℝ) P.T))) ∧
    -- Boundedness in `t ∈ [0, T]` at `x = 0` (hence locally uniformly in `x` via Lipschitz):
    (∀ t ∈ Icc (0 : ℝ) P.T,
      ‖P.a t 0‖ ≤ M ∧ ‖P.B t 0‖ ≤ M ∧ |P.w t 0| ≤ M ∧ ‖P.s t 0‖ ≤ M) ∧
    -- Differentiability in `x` on `[0, T]`:
    (∀ t ∈ Icc (0 : ℝ) P.T,
      Differentiable ℝ (P.a t) ∧ Differentiable ℝ (P.B t) ∧
      Differentiable ℝ (P.w t) ∧ Differentiable ℝ (P.s t)) ∧
    Differentiable ℝ P.l ∧
    -- Uniform Lipschitz bounds in `x` for `a, B, w, s, l` and their `x`-derivatives:
    (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖) ∧
    (∀ x₁ x₂,
      |P.l x₁ - P.l x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.gradL x₁ - P.gradL x₂‖ ≤ L * ‖x₁ - x₂‖)

/-- The **switching zero set**
$\hat Z := \{s \in [0, T] \mid \exists e \in E(U),\; \langle \hat\sigma(s), e \rangle = 0\}$
(Section 2, line 354). -/
@[expose, nolint defsWithUnderscore]
def switchingZeroSet (σHat : ℝ → EuclideanSpace ℝ (Fin m)) : Set ℝ :=
  {s ∈ Icc (0 : ℝ) P.T | ∃ e ∈ Convex.polytopeEdgeDirs P.U, ⟪σHat s, e⟫ = 0}

theorem switchingZeroSet_def (σHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.switchingZeroSet σHat =
      {s ∈ Icc (0 : ℝ) P.T | ∃ e ∈ Convex.polytopeEdgeDirs P.U, ⟪σHat s, e⟫ = 0} := rfl

@[simp, grind =]
theorem mem_switchingZeroSet_iff {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ} :
    s ∈ P.switchingZeroSet σHat ↔
      s ∈ Icc (0 : ℝ) P.T ∧ ∃ e ∈ Convex.polytopeEdgeDirs P.U, ⟪σHat s, e⟫ = 0 := Iff.rfl

theorem switchingZeroSet_subset_Icc (σHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.switchingZeroSet σHat ⊆ Icc (0 : ℝ) P.T :=
  fun _ hs ↦ hs.1

/-- **Assumption 3** (Section 2, lines 343–350): there exist $\tau > 0$ and $\mu > 0$ such that
whenever $s \in [0, T]$ satisfies $\langle \hat\sigma(s), e \rangle = 0$ for some
$e \in E(U)$, one has $|\langle \hat\sigma(t), e \rangle| \ge \mu |t - s|^\nu$ for all
$t \in [s - \tau, s + \tau] \cap [0, T]$. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesAssumption3 (σHat : ℝ → EuclideanSpace ℝ (Fin m)) (ν : ℝ) : Prop :=
  ∃ τ > (0 : ℝ), ∃ μ > (0 : ℝ),
    ∀ s ∈ Icc (0 : ℝ) P.T, ∀ e ∈ Convex.polytopeEdgeDirs P.U,
      ⟪σHat s, e⟫ = 0 →
      ∀ t ∈ Icc (0 : ℝ) P.T, |t - s| ≤ τ → μ * |t - s| ^ ν ≤ |⟪σHat t, e⟫|

theorem satisfiesAssumption3_def (σHat : ℝ → EuclideanSpace ℝ (Fin m)) (ν : ℝ) :
    P.SatisfiesAssumption3 σHat ν =
      (∃ τ > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ s ∈ Icc (0 : ℝ) P.T, ∀ e ∈ Convex.polytopeEdgeDirs P.U,
          ⟪σHat s, e⟫ = 0 →
          ∀ t ∈ Icc (0 : ℝ) P.T, |t - s| ≤ τ → μ * |t - s| ^ ν ≤ |⟪σHat t, e⟫|) := rfl

@[simp, grind =]
theorem satisfiesAssumption3_iff {σHat : ℝ → EuclideanSpace ℝ (Fin m)} {ν : ℝ} :
    P.SatisfiesAssumption3 σHat ν ↔
      ∃ τ > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ s ∈ Icc (0 : ℝ) P.T, ∀ e ∈ Convex.polytopeEdgeDirs P.U,
          ⟪σHat s, e⟫ = 0 →
          ∀ t ∈ Icc (0 : ℝ) P.T, |t - s| ≤ τ → μ * |t - s| ^ ν ≤ |⟪σHat t, e⟫| := Iff.rfl

end AffineControlProblem

end AffineProblem

attribute [nolint defsWithUnderscore]
  AdmissibleControl.toAEEqFun W11Interval.toFun
  StateAdjointControl.state StateAdjointControl.adjoint StateAdjointControl.control
  ResidualSpace.xi ResidualSpace.eta ResidualSpace.pi ResidualSpace.zeta ResidualSpace.rho
  AffineControlProblem.T AffineControlProblem.x0 AffineControlProblem.U AffineControlProblem.a
  AffineControlProblem.B AffineControlProblem.w AffineControlProblem.s AffineControlProblem.l

end Papers.arxiv_2511_14459
