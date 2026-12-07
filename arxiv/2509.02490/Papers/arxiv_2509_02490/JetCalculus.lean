module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Basic.Real.Basic

/-!
# Finite-Order Jet Spaces, Local Operators, and Variationality Predicates

Foundational finite-order jet bundle and local-functional infrastructure for the inverse calculus
of variations framework in von Blanckenburg, Giulini, and Schwartz (`arXiv:2509.02490v2`,
`trace-free_Einstein_not_variational.tex`).

## Main declarations

* `JetFiber`, `jetProlong`, `jetZeroProj`, `jetDomain`: finite-order jet fibers over normed
  spaces `E` and `V`, together with prolongation, linearity, and smoothness lemmas.
* `LocalLagrangian`, `LocalDiffOp`, `LocalLagrangian.eval`, `LocalDiffOp.eval`,
  `LocalDiffOp.linearize`: smooth finite-order local Lagrangians and differential operators.
* `IsSmoothFieldOn`, `IsCompactSupportVariation`, `HasVariationalDerivativeOn`,
  `IsLocallyVariationalOn`: admissible fields, compactly supported variations, first variations,
  and local variationality.
* `ScalingRay`, `IsLocallyVariationalAlongRay`: scaling rays (`a ∈ ℝ ∪ {±∞} \ {1}`) and
  ray-localized variationality.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 208--211 and 271--286:
  local functionals, local differential operators, and scaling rays.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Interval

noncomputable section

/-! ### 1. Finite-Order Jet Spaces on Normed Spaces -/

section JetAndOperators

variable (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `k`-th order jet fiber `(j : Fin (k + 1)) → (E [×j]→L[ℝ] V)` over `E` with fiber `V`. -/
abbrev JetFiber (k : ℕ) : Type _ := (j : Fin (k + 1)) → (E [×j.1]→L[ℝ] V)

/-- The `k`-th order jet prolongation `x ↦ (j ↦ iteratedFDeriv ℝ j.1 y x)`. -/
def jetProlong (k : ℕ) (y : E → V) (x : E) : JetFiber E V k := fun j ↦ iteratedFDeriv ℝ j.1 y x

theorem jetProlong_def (k : ℕ) (y : E → V) (x : E) :
    jetProlong E V k y x = fun (j : Fin (k + 1)) ↦ iteratedFDeriv ℝ j.1 y x := by rfl

@[simp] theorem jetProlong_apply (k : ℕ) (y : E → V) (x : E) (j : Fin (k + 1)) :
    jetProlong E V k y x j = iteratedFDeriv ℝ j.1 y x := by rfl

/-- The continuous linear projection extracting the order-0 value in `V` from `JetFiber E V k`. -/
def jetZeroProj (k : ℕ) : JetFiber E V k →L[ℝ] V :=
  (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (k + 1) ↦ E [×j.1]→L[ℝ] V) 0)

theorem jetZeroProj_def (k : ℕ) : jetZeroProj E V k =
    (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (k + 1) ↦ E [×j.1]→L[ℝ] V) 0) := by
  rfl

@[simp] theorem jetZeroProj_apply (k : ℕ) (v : JetFiber E V k) :
    jetZeroProj E V k v = continuousMultilinearCurryFin0 ℝ E V (v 0) := by rfl

theorem jetZeroProj_jetProlong (k : ℕ) (y : E → V) (x : E) :
    jetZeroProj E V k (jetProlong E V k y x) = y x := by
  rw [jetZeroProj_apply, jetProlong_apply]; simp

/-- The subset of `JetFiber E V k` whose order-0 field component lies in `W : Set V`. -/
def jetDomain (W : Set V) (k : ℕ) : Set (JetFiber E V k) := jetZeroProj E V k ⁻¹' W

theorem jetDomain_def (W : Set V) (k : ℕ) : jetDomain E V W k = jetZeroProj E V k ⁻¹' W := by rfl

@[simp] theorem mem_jetDomain_iff {W : Set V} {k : ℕ} {v : JetFiber E V k} :
    v ∈ jetDomain E V W k ↔ jetZeroProj E V k v ∈ W := by rfl

theorem isOpen_jetDomain {W : Set V} (hW : IsOpen W) (k : ℕ) : IsOpen (jetDomain E V W k) :=
  hW.preimage (jetZeroProj E V k).continuous

/-- A smooth local Lagrangian density of order at most `k` on `Ω ×ˢ jetDomain E V W k`. -/
@[ext] structure LocalLagrangian (Ω : Set E) (W : Set V) (k : ℕ) where
  /-- Pointwise value `L(x, j^k y(x))` on `E × JetFiber E V k`. -/
  toFun : E × JetFiber E V k → ℝ
  /-- Smoothness on `Ω ×ˢ jetDomain E V W k`. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (Ω ×ˢ jetDomain E V W k)

/-- A smooth local differential operator of order at most `m` valued in `V`, defined on
`Ω ×ˢ jetDomain E V W m`. -/
@[ext] structure LocalDiffOp (Ω : Set E) (W : Set V) (m : ℕ) where
  /-- Pointwise value `P(x, j^m y(x))` on `E × JetFiber E V m`. -/
  toFun : E × JetFiber E V m → V
  /-- Smoothness on `Ω ×ˢ jetDomain E V W m`. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (Ω ×ˢ jetDomain E V W m)

variable {E V}

theorem jetProlong_add {k : ℕ} {y η : E → V} {x : E}
    (hy : ContDiffAt ℝ k y x) (hη : ContDiffAt ℝ k η x) :
    jetProlong E V k (fun z ↦ y z + η z) x = jetProlong E V k y x + jetProlong E V k η x := by
  ext j v; have hj : (j.1 : ℕ∞ω) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  change jetProlong E V k (y + η) x j v = (jetProlong E V k y x + jetProlong E V k η x) j v
  simp only [jetProlong_apply, Pi.add_apply, add_apply]
  rw [iteratedFDeriv_add_apply (hy.of_le hj) (hη.of_le hj), add_apply]

theorem jetProlong_const_smul_fun {k : ℕ} (c : ℝ) {y : E → V} {x : E} (hy : ContDiffAt ℝ k y x) :
    jetProlong E V k (fun z ↦ c • y z) x = c • jetProlong E V k y x := by
  ext j v; have hj : (j.1 : ℕ∞ω) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  simp only [jetProlong_apply, Pi.smul_apply, smul_apply]
  rw [iteratedFDeriv_const_smul_apply' (a := c) (hy.of_le hj), smul_apply]

theorem jetProlong_smul {k : ℕ} (c : ℝ) {y : E → V} {x : E} (hy : ContDiffAt ℝ k y x) :
    jetProlong E V k (c • y) x = c • jetProlong E V k y x := jetProlong_const_smul_fun c hy

theorem jetProlong_zero (k : ℕ) (x : E) : jetProlong E V k (fun _ ↦ (0 : V)) x = 0 := by
  ext j v; simp

theorem jetProlong_congr_of_eventuallyEq {k : ℕ} {y₁ y₂ : E → V} {x : E} (h : y₁ =ᶠ[𝓝 x] y₂) :
    jetProlong E V k y₁ x = jetProlong E V k y₂ x := by
  ext j v; exact DFunLike.congr_fun ((h.iteratedFDeriv ℝ j.1).eq_of_nhds) v

theorem jetProlong_eq_zero_of_notMem_tsupport {k : ℕ} {η : E → V} {x : E} (hx : x ∉ tsupport η) :
    jetProlong E V k η x = 0 :=
  (jetProlong_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)).trans
    (jetProlong_zero k x)

theorem contDiffOn_jetProlong {k : ℕ} {n : ℕ∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {y : E → V} (hy : ContDiffOn ℝ (((k : ℕ∞) + n : ℕ∞) : ℕ∞ω) y Ω) :
    ContDiffOn ℝ n (jetProlong E V k y) Ω := by
  rw [contDiffOn_pi]; intro j
  rw [show (fun x ↦ jetProlong E V k y x j) = fun x ↦ iteratedFDeriv ℝ j.1 y x from
    funext fun _ ↦ by rfl]; intro x hx
  have hj0 : (j.1 : ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  have hj : (n : ℕ∞ω) + j.1 ≤ (((k : ℕ∞) + n : ℕ∞) : ℕ∞ω) := by
    rw [add_comm]; exact_mod_cast add_le_add_left hj0 n
  exact ((hy.contDiffAt (hΩ.mem_nhds hx)).iteratedFDeriv_right hj).contDiffWithinAt

theorem contDiffOn_jetProlong_infty {Ω : Set E} (hΩ : IsOpen Ω) {k : ℕ}
    {y : E → V} (hy : ContDiffOn ℝ ∞ y Ω) : ContDiffOn ℝ ∞ (jetProlong E V k y) Ω :=
  contDiffOn_jetProlong hΩ ((show (((k : ℕ∞) + (⊤ : ℕ∞) : ℕ∞) : ℕ∞ω) = ∞ by simp) ▸ hy)

/-! ### 2. Local Lagrangians, Local Differential Operators, and First Variation -/

/-- Evaluate a local Lagrangian `L` on a field `y : E → V` at `x : E`. -/
def LocalLagrangian.eval {Ω : Set E} {W : Set V} {k : ℕ}
    (L : LocalLagrangian E V Ω W k) (y : E → V) (x : E) : ℝ := L.toFun (x, jetProlong E V k y x)

theorem LocalLagrangian.eval_def {Ω : Set E} {W : Set V} {k : ℕ}
    (L : LocalLagrangian E V Ω W k) (y : E → V) (x : E) :
    L.eval y x = L.toFun (x, jetProlong E V k y x) := by rfl

@[simp] theorem LocalLagrangian.eval_apply {Ω : Set E} {W : Set V} {k : ℕ}
    (L : LocalLagrangian E V Ω W k) (y : E → V) (x : E) :
    L.eval y x = L.toFun (x, jetProlong E V k y x) := by rfl

/-- Evaluate a local differential operator `P` on a field `y : E → V` at `x : E`. -/
def LocalDiffOp.eval {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y : E → V) (x : E) : V := P.toFun (x, jetProlong E V m y x)

theorem LocalDiffOp.eval_def {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y : E → V) (x : E) :
    P.eval y x = P.toFun (x, jetProlong E V m y x) := by rfl

@[simp] theorem LocalDiffOp.eval_apply {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y : E → V) (x : E) :
    P.eval y x = P.toFun (x, jetProlong E V m y x) := by rfl

/-- The linearization `(D P)[y](η)` of `P` at `y` in direction `η`, via the partial Fréchet
derivative in the jet fiber variable. -/
def LocalDiffOp.linearize {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y η : E → V) (x : E) : V :=
  fderiv ℝ (fun v : JetFiber E V m ↦ P.toFun (x, v)) (jetProlong E V m y x) (jetProlong E V m η x)

theorem LocalDiffOp.linearize_def {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y η : E → V) (x : E) :
    P.linearize y η x = fderiv ℝ (fun v : JetFiber E V m ↦ P.toFun (x, v))
      (jetProlong E V m y x) (jetProlong E V m η x) := by rfl

@[simp] theorem LocalDiffOp.linearize_apply {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y η : E → V) (x : E) :
    P.linearize y η x = fderiv ℝ (fun v : JetFiber E V m ↦ P.toFun (x, v))
      (jetProlong E V m y x) (jetProlong E V m η x) := by rfl

/-- A field `y : E → V` is smooth and takes values in `W` on `Ω`. -/
def IsSmoothFieldOn (Ω : Set E) (W : Set V) (y : E → V) : Prop :=
  ContDiffOn ℝ ∞ y Ω ∧ ∀ x ∈ Ω, y x ∈ W

theorem isSmoothFieldOn_def (Ω : Set E) (W : Set V) (y : E → V) :
    IsSmoothFieldOn Ω W y ↔ ContDiffOn ℝ ∞ y Ω ∧ ∀ x ∈ Ω, y x ∈ W := by rfl

@[simp] theorem isSmoothFieldOn_iff {Ω : Set E} {W : Set V} {y : E → V} :
    IsSmoothFieldOn Ω W y ↔ ContDiffOn ℝ ∞ y Ω ∧ ∀ x ∈ Ω, y x ∈ W := by rfl

theorem IsSmoothFieldOn.contDiffOn {Ω : Set E} {W : Set V} {y : E → V}
    (hy : IsSmoothFieldOn Ω W y) : ContDiffOn ℝ ∞ y Ω := (isSmoothFieldOn_iff.mp hy).1

theorem IsSmoothFieldOn.mem {Ω : Set E} {W : Set V} {y : E → V}
    (hy : IsSmoothFieldOn Ω W y) {x : E} (hx : x ∈ Ω) : y x ∈ W :=
  (isSmoothFieldOn_iff.mp hy).2 x hx

/-- A variation `η : E → V` is smooth and compactly supported inside `Ω`. -/
def IsCompactSupportVariation (Ω : Set E) (η : E → V) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω

theorem isCompactSupportVariation_def (Ω : Set E) (η : E → V) :
    IsCompactSupportVariation Ω η ↔
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω := by rfl

@[simp] theorem isCompactSupportVariation_iff {Ω : Set E} {η : E → V} :
    IsCompactSupportVariation Ω η ↔
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω := by rfl

theorem IsCompactSupportVariation.contDiff {Ω : Set E} {η : E → V}
    (hη : IsCompactSupportVariation Ω η) : ContDiff ℝ ∞ η :=
  (isCompactSupportVariation_iff.mp hη).1

theorem IsCompactSupportVariation.hasCompactSupport {Ω : Set E} {η : E → V}
    (hη : IsCompactSupportVariation Ω η) : HasCompactSupport η :=
  (isCompactSupportVariation_iff.mp hη).2.1

theorem IsCompactSupportVariation.tsupport_subset {Ω : Set E} {η : E → V}
    (hη : IsCompactSupportVariation Ω η) : tsupport η ⊆ Ω :=
  (isCompactSupportVariation_iff.mp hη).2.2

theorem IsCompactSupportVariation.add {Ω : Set E} {ξ ζ : E → V}
    (hξ : IsCompactSupportVariation Ω ξ) (hζ : IsCompactSupportVariation Ω ζ) :
    IsCompactSupportVariation Ω (fun z ↦ ξ z + ζ z) := by
  rw [isCompactSupportVariation_iff] at hξ hζ ⊢
  exact ⟨hξ.1.add hζ.1, hξ.2.1.add hζ.2.1, (closure_mono (Function.support_add ξ ζ)).trans
    (closure_union.subset.trans (union_subset hξ.2.2 hζ.2.2))⟩

theorem IsCompactSupportVariation.smul {Ω : Set E} (c : ℝ) {η : E → V}
    (hη : IsCompactSupportVariation Ω η) : IsCompactSupportVariation Ω (fun z ↦ c • η z) := by
  rw [isCompactSupportVariation_iff] at hη ⊢
  exact ⟨hη.1.const_smul c, hη.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ : E ↦ c) η).trans hη.2.2⟩

theorem IsSmoothFieldOn.add_variation {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {y η : E → V} (hy : IsSmoothFieldOn Ω W y) (hη : IsCompactSupportVariation Ω η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, IsSmoothFieldOn Ω W (fun z ↦ y z + ε • η z) := by
  let F : ℝ × E → V := fun p ↦ y p.2 + p.1 • η p.2
  have hF_cont : ContinuousOn F (univ ×ˢ Ω) :=
    (hy.contDiffOn.continuousOn.comp continuousOn_snd mapsTo_snd_prod).add
      (continuousOn_fst.smul (hη.contDiff.continuous.comp continuous_snd).continuousOn)
  obtain ⟨u, _, hu_open, _, h0u, hK_sub, hu_sub⟩ := generalized_tube_lemma
    (s := {(0 : ℝ)}) isCompact_singleton hη.hasCompactSupport
    (hF_cont.isOpen_inter_preimage (isOpen_univ.prod hΩ) hW) (by
      rintro ⟨ε, x⟩ ⟨hε, hx⟩; rw [mem_singleton_iff] at hε; subst hε
      exact ⟨⟨trivial, hη.tsupport_subset hx⟩, by simpa [F] using hy.mem (hη.tsupport_subset hx)⟩)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hu_open 0 (h0u (mem_singleton 0))
  refine ⟨ε₀, hε₀, fun ε hε ↦ isSmoothFieldOn_iff.mpr
    ⟨hy.contDiffOn.add (hη.contDiff.contDiffOn.const_smul ε), fun x hx ↦ ?_⟩⟩
  by_cases hxt : x ∈ tsupport η
  · exact (@hu_sub (ε, x) ⟨hball hε, hK_sub hxt⟩).2
  · simpa [image_eq_zero_of_notMem_tsupport hxt] using hy.mem hx

theorem LocalLagrangian.contDiffOn_eval {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} {k : ℕ}
    (L : LocalLagrangian E V Ω W k) {y : E → V} (hy : IsSmoothFieldOn Ω W y) :
    ContDiffOn ℝ ∞ (L.eval y) Ω :=
  L.contDiffOn.comp (contDiffOn_id.prodMk (contDiffOn_jetProlong_infty hΩ hy.contDiffOn))
    fun x hx ↦ ⟨hx, by simp [mem_jetDomain_iff, hy.mem hx]⟩

theorem LocalDiffOp.contDiffOn_eval {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) {y : E → V} (hy : IsSmoothFieldOn Ω W y) :
    ContDiffOn ℝ ∞ (P.eval y) Ω :=
  P.contDiffOn.comp (contDiffOn_id.prodMk (contDiffOn_jetProlong_infty hΩ hy.contDiffOn))
    fun x hx ↦ ⟨hx, by simp [mem_jetDomain_iff, hy.mem hx]⟩

theorem LocalDiffOp.hasDerivAt_eval_add_smul {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {m : ℕ} (P : LocalDiffOp E V Ω W m) {y η : E → V} {x : E} (hx : x ∈ Ω)
    (hy : ContDiffAt ℝ m y x) (hη : ContDiffAt ℝ m η x) {ε₀ : ℝ} (hε₀ : y x + ε₀ • η x ∈ W) :
    HasDerivAt (fun ε : ℝ ↦ P.eval (fun z ↦ y z + ε • η z) x)
      (P.linearize (fun z ↦ y z + ε₀ • η z) η x) ε₀ := by
  have hmem : (x, jetProlong E V m (fun z ↦ y z + ε₀ • η z) x) ∈ Ω ×ˢ jetDomain E V W m :=
    ⟨hx, by simp [mem_jetDomain_iff, hε₀]⟩
  have hslice : HasFDerivAt (fun w : JetFiber E V m ↦ P.toFun (x, w))
      (fderiv ℝ (fun w : JetFiber E V m ↦ P.toFun (x, w))
        (jetProlong E V m (fun z ↦ y z + ε₀ • η z) x))
      (jetProlong E V m y x + ε₀ • jetProlong E V m η x) := by
    rw [← jetProlong_const_smul_fun ε₀ hη, ← jetProlong_add hy (hη.const_smul ε₀)]
    exact (((P.contDiffOn.contDiffAt ((hΩ.prod (isOpen_jetDomain E V hW m)).mem_nhds
      hmem)).differentiableAt (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right x _)).differentiableAt.hasFDerivAt
  have hd_line : HasDerivAt (fun ε : ℝ ↦ jetProlong E V m y x + ε • jetProlong E V m η x)
      (jetProlong E V m η x) ε₀ := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ jetProlong E V m y x) 0 ε₀ :=
      hasDerivAt_const ε₀ (jetProlong E V m y x)
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε • jetProlong E V m η x)
        ((1 : ℝ) • jetProlong E V m η x) ε₀ :=
      (hasDerivAt_id' ε₀).smul_const (jetProlong E V m η x)
    have h3 : HasDerivAt (fun ε : ℝ ↦ jetProlong E V m y x + ε • jetProlong E V m η x)
        (0 + (1 : ℝ) • jetProlong E V m η x) ε₀ := HasDerivAt.add h1 h2
    rwa [zero_add, one_smul] at h3
  refine (hslice.comp_hasDerivAt ε₀ hd_line).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ ?_)
  simp only [Function.comp_apply, LocalDiffOp.eval_apply]
  rw [jetProlong_add hy (hη.const_smul ε), jetProlong_const_smul_fun ε hη]

theorem LocalDiffOp.linearize_eq_deriv_smul {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {m : ℕ} (P : LocalDiffOp E V Ω W m) {y η : E → V} {x : E} (hx : x ∈ Ω)
    (hy : ContDiffAt ℝ m y x) (hη : ContDiffAt ℝ m η x) (hyW : y x ∈ W) :
    P.linearize y η x = deriv (fun ε : ℝ ↦ P.eval (fun z ↦ y z + ε • η z) x) 0 := by
  simpa using
    (P.hasDerivAt_eval_add_smul hΩ hW hx hy hη (ε₀ := 0) (by simpa using hyW)).deriv.symm

theorem LocalDiffOp.linearize_congr_of_eventuallyEq {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) {y₁ y₂ η₁ η₂ : E → V} {x : E}
    (hy : y₁ =ᶠ[𝓝 x] y₂) (hη : η₁ =ᶠ[𝓝 x] η₂) : P.linearize y₁ η₁ x = P.linearize y₂ η₂ x := by
  simp only [LocalDiffOp.linearize_apply, jetProlong_congr_of_eventuallyEq hy,
    jetProlong_congr_of_eventuallyEq hη]

theorem LocalDiffOp.linearize_eq_zero_of_notMem_tsupport {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y : E → V) {η : E → V} {x : E} (hx : x ∉ tsupport η) :
    P.linearize y η x = 0 := by
  simp [LocalDiffOp.linearize_apply, jetProlong_eq_zero_of_notMem_tsupport hx]

theorem LocalDiffOp.linearize_smul_right {Ω : Set E} {W : Set V} {m : ℕ}
    (P : LocalDiffOp E V Ω W m) (y : E → V) (c : ℝ) {η : E → V} {x : E}
    (hη : ContDiffAt ℝ m η x) : P.linearize y (fun z ↦ c • η z) x = c • P.linearize y η x := by
  simp [LocalDiffOp.linearize_apply, jetProlong_const_smul_fun c hη]

theorem LocalDiffOp.contDiffOn_linearize {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {m : ℕ} (P : LocalDiffOp E V Ω W m) {y η : E → V} (hy : IsSmoothFieldOn Ω W y)
    (hη : ContDiff ℝ ∞ η) : ContDiffOn ℝ ∞ (P.linearize y η) Ω := by
  have hopen : IsOpen (Ω ×ˢ jetDomain E V W m) := hΩ.prod (isOpen_jetDomain E V hW m)
  have hfderiv : ContDiffOn ℝ ∞ (fun p : E × JetFiber E V m ↦
      (fderiv ℝ P.toFun p).comp (ContinuousLinearMap.inr ℝ E (JetFiber E V m)))
      (Ω ×ˢ jetDomain E V W m) :=
    ContDiffOn.clm_comp (fun p hp ↦ ((P.contDiffOn.contDiffAt
      (hopen.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt) contDiffOn_const
  refine ((hfderiv.comp (contDiffOn_id.prodMk (contDiffOn_jetProlong_infty hΩ hy.contDiffOn))
    fun x hx ↦ ⟨hx, by simp [mem_jetDomain_iff, hy.mem hx]⟩).clm_apply
    ((contDiffOn_jetProlong_infty isOpen_univ hη.contDiffOn).mono (subset_univ Ω))).congr
    fun x hx ↦ ?_
  have hinr : HasFDerivAt (fun v : JetFiber E V m ↦ P.toFun (x, v))
      ((fderiv ℝ P.toFun (x, jetProlong E V m y x)).comp
        (ContinuousLinearMap.inr ℝ E (JetFiber E V m))) (jetProlong E V m y x) :=
    ((P.contDiffOn.contDiffAt (hopen.mem_nhds
      ⟨hx, by simp [mem_jetDomain_iff, hy.mem hx]⟩)).differentiableAt (by simp)).hasFDerivAt.comp
      _ (hasFDerivAt_prodMk_right x (jetProlong E V m y x))
  simp [LocalDiffOp.linearize_apply, hinr.fderiv]

theorem LocalDiffOp.continuousOn_linearize_uncurry {Ω : Set E} (hΩ : IsOpen Ω)
    {W : Set V} (hW : IsOpen W) {m : ℕ} (P : LocalDiffOp E V Ω W m)
    {α : Type*} [TopologicalSpace α] {s : Set α} {x : α → E} {y v : α → E → V}
    (hx : ContinuousOn x s) (hxΩ : MapsTo x s Ω)
    (hy_jp : ContinuousOn (fun a ↦ jetProlong E V m (y a) (x a)) s)
    (hv_jp : ContinuousOn (fun a ↦ jetProlong E V m (v a) (x a)) s)
    (hy_W : ∀ a ∈ s, y a (x a) ∈ W) :
    ContinuousOn (fun a ↦ P.linearize (y a) (v a) (x a)) s := by
  have hopen : IsOpen (Ω ×ˢ jetDomain E V W m) := hΩ.prod (isOpen_jetDomain E V hW m)
  have hbase_mem : MapsTo (fun a ↦ (x a, jetProlong E V m (y a) (x a))) s
      (Ω ×ˢ jetDomain E V W m) :=
    fun a ha ↦ ⟨hxΩ ha, by simpa [mem_jetDomain_iff] using hy_W a ha⟩
  have hfd_cont : ContinuousOn (fderiv ℝ P.toFun) (Ω ×ˢ jetDomain E V W m) :=
    fun p hp ↦ ((P.contDiffOn.contDiffAt (hopen.mem_nhds hp)).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt
  refine ((hfd_cont.comp (hx.prodMk hy_jp) hbase_mem).clm_apply
    ((continuousOn_const (c := (0 : E))).prodMk hv_jp)).congr fun a ha ↦ ?_
  have hinr : HasFDerivAt (fun w : JetFiber E V m ↦ P.toFun (x a, w))
      ((fderiv ℝ P.toFun (x a, jetProlong E V m (y a) (x a))).comp
        (ContinuousLinearMap.inr ℝ E (JetFiber E V m))) (jetProlong E V m (y a) (x a)) :=
    ((P.contDiffOn.contDiffAt (hopen.mem_nhds (hbase_mem ha))).differentiableAt
      (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right (x a) (jetProlong E V m (y a) (x a)))
  simp [LocalDiffOp.linearize_apply, hinr.fderiv]

end JetAndOperators

/-! ### 3. Variational Derivatives and Scaling Rays -/

section VariationalDefinitions

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasureSpace E]

/-- `P` is the variational derivative of `L` on `Ω ×ˢ jetDomain E V W _` if for every smooth field
`y` taking values in `W` on `Ω` and compactly supported variation `η` inside `Ω`,
`ε ↦ ∫ x in Ω, (L.eval (y + ε • η) x - L.eval y x)` has derivative `∫ x in Ω, ⟪P.eval y x, η x⟫_ℝ`
at `0`. -/
def HasVariationalDerivativeOn (Ω : Set E) (W : Set V) {k m : ℕ}
    (L : LocalLagrangian E V Ω W k) (P : LocalDiffOp E V Ω W m) : Prop :=
  ∀ (y η : E → V), IsSmoothFieldOn Ω W y → IsCompactSupportVariation Ω η →
    HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω, (L.eval (fun z ↦ y z + ε • η z) x - L.eval y x))
      (∫ x in Ω, ⟪P.eval y x, η x⟫_ℝ) 0

theorem hasVariationalDerivativeOn_def (Ω : Set E) (W : Set V) {k m : ℕ}
    (L : LocalLagrangian E V Ω W k) (P : LocalDiffOp E V Ω W m) :
    HasVariationalDerivativeOn Ω W L P ↔
      ∀ (y η : E → V), IsSmoothFieldOn Ω W y → IsCompactSupportVariation Ω η →
        HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω, (L.eval (fun z ↦ y z + ε • η z) x - L.eval y x))
          (∫ x in Ω, ⟪P.eval y x, η x⟫_ℝ) 0 := by rfl

/-- `P` is locally variational on `Ω ×ˢ jetDomain E V W m` if there exist `k : ℕ` and
`L : LocalLagrangian E V Ω W k` with `HasVariationalDerivativeOn Ω W L P`. -/
def IsLocallyVariationalOn (Ω : Set E) (W : Set V) {m : ℕ} (P : LocalDiffOp E V Ω W m) : Prop :=
  ∃ (k : ℕ) (L : LocalLagrangian E V Ω W k), HasVariationalDerivativeOn Ω W L P

theorem isLocallyVariationalOn_def (Ω : Set E) (W : Set V) {m : ℕ} (P : LocalDiffOp E V Ω W m) :
    IsLocallyVariationalOn Ω W P ↔
      ∃ (k : ℕ) (L : LocalLagrangian E V Ω W k), HasVariationalDerivativeOn Ω W L P := by rfl

end VariationalDefinitions

/-- Lower integration limit along a scaling ray `u ↦ u • y` for the extended Vainberg--Tonti
Lagrangian, covering all nontrivial endpoints `a ∈ ℝ ∪ {-∞, +∞} \ {1}`:
* `below a ha` (`a < 1`): `u ∈ (a, 1]` with `∫_a^1`,
* `above a ha` (`1 < a`): `u ∈ [1, a)` with `∫_a^1 = -∫_1^a`,
* `negInf` (`a = -∞`): `u ∈ (-∞, 1]` with `∫_{-∞}^1`,
* `posInf` (`a = +∞`): `u ∈ [1, ∞)` with `∫_∞^1 = -∫_1^∞`. -/
inductive ScalingRay
  | below (a : ℝ) (ha : a < 1)
  | above (a : ℝ) (ha : 1 < a)
  | negInf
  | posInf

namespace ScalingRay

/-- The classical Vainberg--Tonti scaling ray with lower endpoint `a = 0 < 1`. -/
def zero : ScalingRay := below 0 zero_lt_one

/-- The interval of scaling parameters `u` between `a` and `1` (closed at `1`, open at `a`). -/
def interval : ScalingRay → Set ℝ
  | below a _ => Ioc a 1
  | above a _ => Ico 1 a
  | negInf => Iic 1
  | posInf => Ici 1

@[simp] theorem interval_below (a : ℝ) (ha : a < 1) : (below a ha).interval = Ioc a 1 := by rfl
@[simp] theorem interval_above (a : ℝ) (ha : 1 < a) : (above a ha).interval = Ico 1 a := by rfl
@[simp] theorem interval_negInf : ScalingRay.negInf.interval = Iic 1 := by rfl
@[simp] theorem interval_posInf : ScalingRay.posInf.interval = Ici 1 := by rfl
@[simp] theorem interval_zero : ScalingRay.zero.interval = Ioc 0 1 := by rfl

theorem pos_of_mem_below {a : ℝ} {ha : a < 1} (ha0 : 0 ≤ a) {u : ℝ}
    (hu : u ∈ (ScalingRay.below a ha).interval) : 0 < u :=
  lt_of_le_of_lt ha0 hu.1

theorem pos_of_mem_above {a : ℝ} {ha : 1 < a} {u : ℝ}
    (hu : u ∈ (ScalingRay.above a ha).interval) : 0 < u :=
  lt_of_lt_of_le zero_lt_one hu.1

theorem pos_of_mem_zero {u : ℝ} (hu : u ∈ ScalingRay.zero.interval) : 0 < u := hu.1

theorem pos_of_mem_posInf {u : ℝ} (hu : u ∈ ScalingRay.posInf.interval) : 0 < u :=
  lt_of_lt_of_le zero_lt_one hu

theorem one_mem_interval (a : ScalingRay) : (1 : ℝ) ∈ a.interval := by
  cases a with
  | below _ ha => exact ⟨ha, le_rfl⟩
  | above _ ha => exact ⟨le_rfl, ha⟩
  | negInf => exact le_rfl
  | posInf => exact le_rfl

/-- Orientation sign of `∫_a^1`: `+1` when `a < 1` or `a = -∞`, and `-1` when `a > 1` or
`a = +∞`. -/
def sign : ScalingRay → ℝ
  | below _ _ => 1
  | above _ _ => -1
  | negInf => 1
  | posInf => -1

@[simp] theorem sign_below (a : ℝ) (ha : a < 1) : (below a ha).sign = 1 := by rfl
@[simp] theorem sign_above (a : ℝ) (ha : 1 < a) : (above a ha).sign = -1 := by rfl
@[simp] theorem sign_negInf : ScalingRay.negInf.sign = 1 := by rfl
@[simp] theorem sign_posInf : ScalingRay.posInf.sign = -1 := by rfl
@[simp] theorem sign_zero : ScalingRay.zero.sign = 1 := by rfl

theorem abs_sign (a : ScalingRay) : |a.sign| = 1 := by cases a <;> simp

/-- The filter at the lower endpoint `a` of the scaling ray (`𝓝[>] a`, `𝓝[<] a`, `atBot`, or
`atTop`). -/
def tendstoFilter : ScalingRay → Filter ℝ
  | below a _ => 𝓝[>] a
  | above a _ => 𝓝[<] a
  | negInf => atBot
  | posInf => atTop

@[simp] theorem tendstoFilter_below (a : ℝ) (ha : a < 1) :
    (below a ha).tendstoFilter = 𝓝[>] a := by rfl
@[simp] theorem tendstoFilter_above (a : ℝ) (ha : 1 < a) :
    (above a ha).tendstoFilter = 𝓝[<] a := by rfl
@[simp] theorem tendstoFilter_negInf : ScalingRay.negInf.tendstoFilter = atBot := by rfl
@[simp] theorem tendstoFilter_posInf : ScalingRay.posInf.tendstoFilter = atTop := by rfl
@[simp] theorem tendstoFilter_zero : ScalingRay.zero.tendstoFilter = 𝓝[>] 0 := by rfl

/-- The oriented integral `∫_a^1 f(u) du` along the scaling ray `a`. -/
def orientedIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ScalingRay) (f : ℝ → F) : F := a.sign • ∫ u in a.interval, f u

theorem orientedIntegral_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ScalingRay) (f : ℝ → F) :
    a.orientedIntegral f = a.sign • ∫ u in a.interval, f u := by rfl

@[simp] theorem orientedIntegral_below {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (ha : a < 1) (f : ℝ → F) :
    (below a ha).orientedIntegral f = ∫ u in Ioc a 1, f u := by
  rw [orientedIntegral_def, sign_below, interval_below, one_smul]

@[simp] theorem orientedIntegral_above {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (ha : 1 < a) (f : ℝ → F) :
    (above a ha).orientedIntegral f = -∫ u in Ico 1 a, f u := by
  rw [orientedIntegral_def, sign_above, interval_above, neg_one_smul]

@[simp] theorem orientedIntegral_negInf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ScalingRay.negInf.orientedIntegral f = ∫ u in Iic 1, f u := by
  rw [orientedIntegral_def, sign_negInf, interval_negInf, one_smul]

@[simp] theorem orientedIntegral_posInf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ScalingRay.posInf.orientedIntegral f = -∫ u in Ici 1, f u := by
  rw [orientedIntegral_def, sign_posInf, interval_posInf, neg_one_smul]

@[simp] theorem orientedIntegral_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ScalingRay.zero.orientedIntegral f = ∫ u in Ioc 0 1, f u := by
  rw [orientedIntegral_def, sign_zero, interval_zero, one_smul]

theorem measurableSet_interval (a : ScalingRay) : MeasurableSet a.interval := by
  cases a <;> simp [measurableSet_Ioc, measurableSet_Ico, measurableSet_Iic, measurableSet_Ici]

end ScalingRay

section Rays

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Localized variationality of `P` along the scaling ray of `y₀`: there exists a local Lagrangian
`L` whose first variation at every perturbed scaled field `fun z ↦ u • y₀ z + ξ z`
(`u ∈ a.interval`, `ξ` compactly supported in `Ω`, values in `W` on `Ω`) matches `P`. -/
def IsLocallyVariationalAlongRay (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y₀ : E → V) : Prop :=
  ∃ (k : ℕ) (L : LocalLagrangian E V Ω W k),
    ∀ (u : ℝ) (ξ η : E → V), u ∈ a.interval → IsCompactSupportVariation Ω ξ →
      (∀ x ∈ Ω, u • y₀ x + ξ x ∈ W) → IsCompactSupportVariation Ω η →
      HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω,
          (L.eval (fun z ↦ u • y₀ z + ξ z + ε • η z) x - L.eval (fun z ↦ u • y₀ z + ξ z) x))
        (∫ x in Ω, ⟪P.eval (fun z ↦ u • y₀ z + ξ z) x, η x⟫_ℝ) 0

theorem isLocallyVariationalAlongRay_def (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y₀ : E → V) :
    IsLocallyVariationalAlongRay Ω W a P y₀ ↔
      ∃ (k : ℕ) (L : LocalLagrangian E V Ω W k),
        ∀ (u : ℝ) (ξ η : E → V), u ∈ a.interval → IsCompactSupportVariation Ω ξ →
          (∀ x ∈ Ω, u • y₀ x + ξ x ∈ W) → IsCompactSupportVariation Ω η →
          HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω,
              (L.eval (fun z ↦ u • y₀ z + ξ z + ε • η z) x - L.eval (fun z ↦ u • y₀ z + ξ z) x))
            (∫ x in Ω, ⟪P.eval (fun z ↦ u • y₀ z + ξ z) x, η x⟫_ℝ) 0 := by rfl

theorem IsLocallyVariationalOn.isLocallyVariationalAlongRay {Ω : Set E} {W : Set V} {m : ℕ}
    {P : LocalDiffOp E V Ω W m} (hP : IsLocallyVariationalOn Ω W P) (a : ScalingRay)
    {y₀ : E → V} (hy₀ : ContDiffOn ℝ ∞ y₀ Ω) : IsLocallyVariationalAlongRay Ω W a P y₀ := by
  obtain ⟨k, L, hL⟩ := (isLocallyVariationalOn_def Ω W P).mp hP
  refine (isLocallyVariationalAlongRay_def Ω W a P y₀).mpr ⟨k, L, fun u ξ η _ hξ hW hη ↦ ?_⟩
  exact (hasVariationalDerivativeOn_def Ω W L P).mp hL _ η
    (isSmoothFieldOn_iff.mpr ⟨(hy₀.const_smul u).add hξ.contDiff.contDiffOn, hW⟩) hη

end Rays

end

end Papers.arxiv_2509_02490
