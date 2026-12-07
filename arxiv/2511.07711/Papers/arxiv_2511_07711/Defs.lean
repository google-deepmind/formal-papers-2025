module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Arenas-Uribe, Hasan A. Poonawala,
   Jesse B. Hoagg, "Geometric Conditions for Lossless Convexification in Linear Optimal Control
   with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous",
   arXiv:2511.07711 (v3), https://arxiv.org/abs/2511.07711v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linter.Style

/-!
# Definitions for Lossless Convexification with Discrete-Valued Inputs

Core definitions, API lemmas, and normality predicates for the Lagrange-form and Mayer-form
optimal control formulations in `main.tex` (`arXiv:2511.07711v3`):

- **Cost functionals and epigraphs**: the $\ell^1$ norm `l1Norm` (reusing canonical
  `EuclideanSpace.l1Norm`), epigraph sets `epigraphSet`, and polyhedral convexity
  `IsPolyhedralConvexFun` built directly on `TauCeti.IsConvexPolyhedron`.
- **Augmented and relaxed input sets**: extremal cost bounds `minCost` ($\underline{u}$) and
  `maxCost` ($\bar{u}$), the discrete augmented set `augmentedInputSet` ($\mathcal{U}_e$), its
  zero-lower-bounded source variant `augmentedInputSetNonneg`, the relaxed augmented set
  `relaxedAugmentedSet` ($\tilde{\mathcal{U}}_e$), and Assumption (A1) (`AssumptionA1`).
- **LTV dynamics, augmented epigraph dynamics, Hamiltonians, and normality**: `ltvDrift`,
  `augmentedDrift`, `lagrangeHamiltonian` ($H_1$) and `mayerHamiltonian` ($H_2$) via
  `Dynamics.pontryaginHamiltonian`, adjoint equations `IsLtvAdjoint` and `IsAugmentedLtvAdjoint`,
  and the normality predicates separating literal, Mayer, normal-extremal, and Lagrange normality.

## Main declarations

- `l1Norm`, `epigraphSet`, `IsPolyhedralConvexFun`, `minCost`, `maxCost`.
- `augmentedInputSet`, `augmentedInputSetNonneg`, `relaxedAugmentedSet`, `AssumptionA1`.
- `ltvDrift`, `augmentedDrift`, `lagrangeHamiltonian`, `mayerHamiltonian`.
- `IsLtvAdjoint`, `IsAugmentedLtvAdjoint`, `IsMayerStronglyNormal`,
  `IsMayerNormalExtremalStronglyNormal`, `IsStandardMayerStronglyNormal`,
  `IsLagrangeStronglyNormal`.

## Source correspondence

`main.tex` (`arXiv:2511.07711v3`, Sections 2–4):
- Section 2: `minCost`, `maxCost`, `epigraphSet`,
  `IsPolyhedralConvexFun`, `relaxedAugmentedSet`,
  `AssumptionA1`, `l1Norm`.
- Section 3: `augmentedInputSet`, `augmentedInputSetNonneg`,
  `ltvDrift`, `augmentedDrift`, `lagrangeHamiltonian`, `mayerHamiltonian`, `IsLtvAdjoint`,
  `IsAugmentedLtvAdjoint`.
- Section 4: `IsMayerStronglyNormal`,
  `IsMayerNormalExtremalStronglyNormal`, `IsStandardMayerStronglyNormal`,
  `IsLagrangeStronglyNormal`.

## Formalization notes

- In `main.tex` (line 206), $\mathcal{U}_e$ uses $[0, \bar{u}]$
  instead of $[\underline{u}, \bar{u}]$; `augmentedInputSet` uses $[\underline{u}, \bar{u}]$, while
  `augmentedInputSetNonneg` preserves the literal $[0, \bar{u}]$ set for comparison and
  counterexamples.
- `IsMayerStronglyNormal` captures the literal $\mathbb{R}^{n+1} \setminus \{0\}$ quantifier of
  Definition 1 (`main.tex:368`, which fails on abnormal directions such as $(0, 1)$ when $\psi = 0$
  and $|\mathcal{U}| \ge 2$); `IsMayerNormalExtremalStronglyNormal`,
  `IsStandardMayerStronglyNormal`, and `IsLagrangeStronglyNormal` distinguish normal-extremal,
  Mayer, and Lagrange normality.
- In `main.tex` (lines 130, 133), $\underline{u}$ is defined as
  $\min_{u \in \mathcal{U}} \psi(u)$ rather than $\min_{u \in \mathrm{conv}(\mathcal{U})} \psi(u)$,
  requiring $\underline{u} \le \psi(u)$ on $\mathrm{conv}(\mathcal{U})$ in Lemma 3 and Theorem 1.
-/

public section

namespace Papers.arxiv_2511_07711

open Set Finset
open scoped Matrix

/-! ### 1. L1 norm, epigraphs, and polyhedral convex functions -/

section CostAndEpigraph

/-- The $\ell^1$ norm $\|u\|_1 = \sum_{i} |u_i|$ on `EuclideanSpace ℝ (Fin m)`, reusing canonical
`EuclideanSpace.l1Norm`. -/
@[nolint defsWithUnderscore]
abbrev l1Norm {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  EuclideanSpace.l1Norm u

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    l1Norm u = EuclideanSpace.l1Norm u := rfl

/-- Global convexity of `l1Norm` on `EuclideanSpace ℝ (Fin m)`. -/
theorem l1Norm_convexOn {m : ℕ} : ConvexOn ℝ Set.univ (l1Norm (m := m)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simpa only [l1Norm, smul_eq_mul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha,
    abs_of_nonneg hb] using EuclideanSpace.l1Norm_add_le (a • u) (b • v)

/-- Real epigraph $\mathrm{epi}(\psi) = \{(u, \mu) \in U \times \mathbb{R} \mid \psi(u) \le \mu\}$.
-/
@[expose, nolint defsWithUnderscore]
def epigraphSet {U : Type*} (ψ : U → ℝ) : Set (U × ℝ) :=
  {p | ψ p.1 ≤ p.2}

/-- Definitional unfolding of `epigraphSet`. -/
theorem epigraphSet_def {U : Type*} (ψ : U → ℝ) :
    epigraphSet ψ = {p | ψ p.1 ≤ p.2} := rfl

/-- Membership criterion for `epigraphSet`. -/
@[simp, grind =]
lemma mem_epigraphSet_iff {U : Type*} {ψ : U → ℝ} {p : U × ℝ} :
    p ∈ epigraphSet ψ ↔ ψ p.1 ≤ p.2 := Iff.rfl

/-- A real-valued function $\psi : U \to \mathbb{R}$ is **polyhedral convex** if its epigraph
$\mathrm{epi}(\psi) \subseteq U \times \mathbb{R}$ is a convex polyhedron in the sense of
`TauCeti.IsConvexPolyhedron`. -/
@[expose, nolint defsWithUnderscore]
def IsPolyhedralConvexFun {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    (ψ : U → ℝ) : Prop :=
  TauCeti.IsConvexPolyhedron (epigraphSet ψ)

/-- Definitional unfolding of `IsPolyhedralConvexFun`. -/
theorem isPolyhedralConvexFun_def {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    (ψ : U → ℝ) :
    IsPolyhedralConvexFun ψ = TauCeti.IsConvexPolyhedron (epigraphSet ψ) := rfl

/-- Unfolding equivalence for `IsPolyhedralConvexFun`. -/
@[simp, grind =]
lemma isPolyhedralConvexFun_iff {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    {ψ : U → ℝ} :
    IsPolyhedralConvexFun ψ ↔ TauCeti.IsConvexPolyhedron (epigraphSet ψ) := Iff.rfl

/-- Every polyhedral convex function `ψ : U → ℝ` is globally convex (`ConvexOn ℝ Set.univ ψ`). -/
theorem IsPolyhedralConvexFun.convexOn {U : Type*} [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] {ψ : U → ℝ} (hψ : IsPolyhedralConvexFun ψ) :
    ConvexOn ℝ Set.univ ψ := by
  have hconv : Convex ℝ (epigraphSet ψ) := hψ.convex
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hu : (u, ψ u) ∈ epigraphSet ψ := mem_epigraphSet_iff.mpr le_rfl
  have hv : (v, ψ v) ∈ epigraphSet ψ := mem_epigraphSet_iff.mpr le_rfl
  have hmem := hconv hu hv ha hb hab
  simpa only [mem_epigraphSet_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hmem

/-- Every polyhedral convex function `ψ : U → ℝ` on a finite-dimensional real normed space is
automatically continuous on all of `U`. -/
theorem IsPolyhedralConvexFun.continuous {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] {ψ : U → ℝ} (hψ : IsPolyhedralConvexFun ψ) :
    Continuous ψ :=
  continuousOn_univ.mp (hψ.convexOn.continuousOn isOpen_univ)

/-- `l1Norm` is a polyhedral convex function on `EuclideanSpace ℝ (Fin m)`, represented by the
$2^m$ sign linear inequalities $\sum_i s_i u_i - \mu \le 0$. -/
theorem l1Norm_isPolyhedralConvexFun {m : ℕ} : IsPolyhedralConvexFun (l1Norm (m := m)) := by
  let g : (Fin m → Bool) → (EuclideanSpace ℝ (Fin m) × ℝ →ᴬ[ℝ] ℝ) := fun s ↦
    { toFun := fun p ↦ (∑ i : Fin m, (if s i then (1 : ℝ) else -1) * p.1 i) - p.2
      linear :=
        { toFun := fun p ↦ (∑ i : Fin m, (if s i then (1 : ℝ) else -1) * p.1 i) - p.2
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, PiLp.add_apply, Prod.snd_add, mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun c p ↦ by
            simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, Prod.smul_snd,
              RingHom.id_apply]
            have hs : (∑ i : Fin m, (if s i then (1 : ℝ) else -1) * (c * p.1 i)) =
                c * ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * p.1 i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            rw [hs]; ring }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Prod.fst_add, PiLp.add_apply, Prod.snd_add, mul_add,
          Finset.sum_add_distrib, LinearMap.coe_mk, AddHom.coe_mk]
        ring
      cont := by
        refine Continuous.sub (continuous_finsetSum _ fun i _ ↦ ?_) continuous_snd
        exact continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst) }
  rw [isPolyhedralConvexFun_iff, show epigraphSet (l1Norm (m := m)) =
      {p : EuclideanSpace ℝ (Fin m) × ℝ | ∀ s : Fin m → Bool, g s p ≤ 0} from ?_]
  · exact TauCeti.isConvexPolyhedron_setOf_forall g
  · ext ⟨u, μ⟩
    simp only [mem_epigraphSet_iff, l1Norm, EuclideanSpace.l1Norm_def, Set.mem_ofPred_eq, g,
      ContinuousAffineMap.coe_mk, AffineMap.coe_mk, sub_nonpos]
    constructor
    · intro hle s
      calc
        ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * u i
            ≤ ∑ i : Fin m, |u i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> simp [neg_le_abs, le_abs_self]
        _ ≤ μ := hle
    · intro h
      let s : Fin m → Bool := fun i ↦ decide (0 ≤ u i)
      have hs := h s
      have heq : ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * u i = ∑ i : Fin m, |u i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 ≤ u i
        · simp [s, hi, abs_of_nonneg hi]
        · simp [s, hi, abs_of_neg (lt_of_not_ge hi)]
      linarith

/-- Any affine function `u ↦ c₀ + inner ℝ w u` on a real inner product space is polyhedral
convex. -/
theorem affine_isPolyhedralConvexFun {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (c₀ : ℝ) (w : U) : IsPolyhedralConvexFun (fun u : U ↦ c₀ + inner ℝ w u) := by
  let g : U × ℝ →ᴬ[ℝ] ℝ :=
    { toFun := fun p ↦ c₀ + inner ℝ w p.1 - p.2
      linear :=
        { toFun := fun p ↦ inner ℝ w p.1 - p.2
          map_add' := fun p q ↦ by simp [inner_add_right]; ring
          map_smul' := fun c p ↦ by simp [inner_smul_right]; ring }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, inner_add_right, LinearMap.coe_mk,
          AddHom.coe_mk]
        ring
      cont := (continuous_const.add (continuous_const.inner continuous_fst)).sub continuous_snd }
  rw [isPolyhedralConvexFun_iff, show epigraphSet (fun u : U ↦ c₀ + inner ℝ w u) =
      {p : U × ℝ | g p ≤ 0} from by
    ext ⟨u, μ⟩; simp [g]]
  exact TauCeti.isConvexPolyhedron_setOf_le g

end CostAndEpigraph

/-! ### 2. Cost extrema, augmented input sets, and Assumption (A1) -/

section AugmentedInputSets

/-- Minimum cost $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ over a finite nonempty
input set $\mathcal{U}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def minCost {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) : ℝ :=
  Uset.inf' hU ψ

/-- Maximum cost $\bar{u} = \max_{u \in \mathcal{U}} \psi(u)$ over a finite nonempty
input set $\mathcal{U}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxCost {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) : ℝ :=
  Uset.sup' hU ψ

/-- Definitional unfolding of `minCost`. -/
theorem minCost_def {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    minCost Uset hU ψ = Uset.inf' hU ψ := rfl

/-- Definitional unfolding of `maxCost`. -/
theorem maxCost_def {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    maxCost Uset hU ψ = Uset.sup' hU ψ := rfl

/-- `minCost` bounds $\psi(u)$ from below for every $u \in \mathcal{U}$. -/
lemma minCost_le {U : Type*} {Uset : Finset U} (hU : Uset.Nonempty) {ψ : U → ℝ} {u : U}
    (hu : u ∈ Uset) : minCost Uset hU ψ ≤ ψ u :=
  Finset.inf'_le ψ hu

/-- `maxCost` bounds $\psi(u)$ from above for every $u \in \mathcal{U}$. -/
lemma le_maxCost {U : Type*} {Uset : Finset U} (hU : Uset.Nonempty) {ψ : U → ℝ} {u : U}
    (hu : u ∈ Uset) : ψ u ≤ maxCost Uset hU ψ :=
  Finset.le_sup' ψ hu

/-- `minCost Uset hU ψ ≤ maxCost Uset hU ψ`. -/
lemma minCost_le_maxCost {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    minCost Uset hU ψ ≤ maxCost Uset hU ψ := by
  have ⟨u₀, hu₀⟩ := hU
  exact (minCost_le hU hu₀).trans (le_maxCost hU hu₀)

/-- For any convex function $\psi : U \to \mathbb{R}$, $\psi(u) \le \bar{u}$ on all of
$\mathrm{conv}(\mathcal{U})$. -/
lemma convexHull_le_maxCost {U : Type*} [AddCommGroup U] [Module ℝ U] {Uset : Finset U}
    (hU : Uset.Nonempty) {ψ : U → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {u : U}
    (hu : u ∈ convexHull ℝ (Uset : Set U)) :
    ψ u ≤ maxCost Uset hU ψ := by
  have hconv_sub : Convex ℝ {v : U | ψ v ≤ maxCost Uset hU ψ} := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    calc
      ψ (a • x + b • y) ≤ a * ψ x + b * ψ y := hψ.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      _ ≤ a * maxCost Uset hU ψ + b * maxCost Uset hU ψ := by gcongr
      _ = maxCost Uset hU ψ := by rw [← add_mul, hab, one_mul]
  have hsub : (Uset : Set U) ⊆ {v : U | ψ v ≤ maxCost Uset hU ψ} := fun v hv ↦
    le_maxCost hU (Finset.mem_coe.mp hv)
  exact convexHull_min hsub hconv_sub hu

/-- Augmented discrete input set
$\mathcal{U}_e = \{(u, \mu) \in U \times \mathbb{R} \mid u \in \mathcal{U},\,
\underline{u} \le \mu \le \bar{u},\, \psi(u) \le \mu\}$ using the consistent lower bound
$\underline{u}$. -/
@[expose, nolint defsWithUnderscore]
def augmentedInputSet {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    Set (U × ℝ) :=
  {p | p.1 ∈ Uset ∧ minCost Uset hU ψ ≤ p.2 ∧ p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2}

/-- Definitional unfolding of `augmentedInputSet`. -/
theorem augmentedInputSet_def {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    augmentedInputSet Uset hU ψ =
      {p | p.1 ∈ Uset ∧ minCost Uset hU ψ ≤ p.2 ∧ p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2} :=
  rfl

/-- Membership characterization for `augmentedInputSet`. -/
@[simp, grind =]
lemma mem_augmentedInputSet_iff {U : Type*} {Uset : Finset U} {hU : Uset.Nonempty}
    {ψ : U → ℝ} {p : U × ℝ} :
    p ∈ augmentedInputSet Uset hU ψ ↔
      p.1 ∈ Uset ∧ minCost Uset hU ψ ≤ p.2 ∧ p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2 :=
  Iff.rfl

/-- Literal source augmented discrete input set
$\mathcal{U}_e^{\mathrm{lit}} = \{(u, \mu) \in U \times \mathbb{R} \mid u \in \mathcal{U},\,
0 \le \mu \le \bar{u},\, \psi(u) \le \mu\}$ (matching `main.tex:206`). -/
@[expose, nolint defsWithUnderscore]
def augmentedInputSetNonneg {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    Set (U × ℝ) :=
  {p | p.1 ∈ Uset ∧ 0 ≤ p.2 ∧ p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2}

/-- Definitional unfolding of `augmentedInputSetNonneg`. -/
theorem augmentedInputSetNonneg_def {U : Type*} (Uset : Finset U) (hU : Uset.Nonempty)
    (ψ : U → ℝ) :
    augmentedInputSetNonneg Uset hU ψ =
      {p | p.1 ∈ Uset ∧ 0 ≤ p.2 ∧ p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2} :=
  rfl

/-- Membership characterization for `augmentedInputSetNonneg`. -/
@[simp, grind =]
lemma mem_augmentedInputSetNonneg_iff {U : Type*} {Uset : Finset U} {hU : Uset.Nonempty}
    {ψ : U → ℝ} {p : U × ℝ} :
    p ∈ augmentedInputSetNonneg Uset hU ψ ↔
      p.1 ∈ Uset ∧ 0 ≤ p.2 ∧ p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2 :=
  Iff.rfl

/-- When $\psi \ge 0$ on $\mathcal{U}$ (`0 ≤ minCost`), `augmentedInputSetNonneg` agrees with
`augmentedInputSet`. -/
lemma augmentedInputSetNonneg_eq_augmentedInputSet {U : Type*} {Uset : Finset U}
    (hU : Uset.Nonempty) {ψ : U → ℝ} (hnonneg : ∀ u ∈ Uset, 0 ≤ ψ u) :
    augmentedInputSetNonneg Uset hU ψ = augmentedInputSet Uset hU ψ := by
  ext ⟨u, μ⟩
  simp only [mem_augmentedInputSetNonneg_iff, mem_augmentedInputSet_iff]
  refine and_congr_right fun hu ↦ ?_
  have hmin_le : minCost Uset hU ψ ≤ ψ u := minCost_le hU hu
  have h0_le : 0 ≤ ψ u := hnonneg u hu
  exact ⟨fun ⟨_, hmax, hψ⟩ ↦ ⟨hmin_le.trans hψ, hmax, hψ⟩,
    fun ⟨_, hmax, hψ⟩ ↦ ⟨h0_le.trans hψ, hmax, hψ⟩⟩

/-- Relaxed convex augmented input set
$\tilde{\mathcal{U}}_e = (\mathrm{conv}(\mathcal{U}) \times [\underline{u}, \bar{u}]) \cap
\mathrm{epi}(\psi)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def relaxedAugmentedSet {U : Type*} [AddCommGroup U] [Module ℝ U] (Uset : Finset U)
    (hU : Uset.Nonempty) (ψ : U → ℝ) : Set (U × ℝ) :=
  (convexHull ℝ (Uset : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ)) ∩
    epigraphSet ψ

/-- Definitional unfolding of `relaxedAugmentedSet`. -/
theorem relaxedAugmentedSet_def {U : Type*} [AddCommGroup U] [Module ℝ U] (Uset : Finset U)
    (hU : Uset.Nonempty) (ψ : U → ℝ) :
    relaxedAugmentedSet Uset hU ψ =
      (convexHull ℝ (Uset : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ)) ∩
        epigraphSet ψ := rfl

/-- Membership characterization for `relaxedAugmentedSet`. -/
@[simp, grind =]
lemma mem_relaxedAugmentedSet_iff {U : Type*} [AddCommGroup U] [Module ℝ U] {Uset : Finset U}
    {hU : Uset.Nonempty} {ψ : U → ℝ} {p : U × ℝ} :
    p ∈ relaxedAugmentedSet Uset hU ψ ↔
      p.1 ∈ convexHull ℝ (Uset : Set U) ∧ minCost Uset hU ψ ≤ p.2 ∧
        p.2 ≤ maxCost Uset hU ψ ∧ ψ p.1 ≤ p.2 := by
  simp only [relaxedAugmentedSet_def, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
    mem_epigraphSet_iff]
  tauto

/-- Inclusion $\mathcal{U}_e \subseteq \tilde{\mathcal{U}}_e$. -/
lemma augmentedInputSet_subset_relaxedAugmentedSet {U : Type*} [AddCommGroup U] [Module ℝ U]
    (Uset : Finset U) (hU : Uset.Nonempty) (ψ : U → ℝ) :
    augmentedInputSet Uset hU ψ ⊆ relaxedAugmentedSet Uset hU ψ := by
  intro p hp
  rw [mem_augmentedInputSet_iff] at hp
  rw [mem_relaxedAugmentedSet_iff]
  exact ⟨subset_convexHull ℝ (Uset : Set U) hp.1, hp.2⟩

/-- For every $u \in \mathcal{U}$, the lifted point $(u, \psi(u))$ belongs to both
$\mathcal{U}_e$ and $\tilde{\mathcal{U}}_e$. -/
lemma graph_mem_augmentedInputSet {U : Type*} {Uset : Finset U} (hU : Uset.Nonempty) (ψ : U → ℝ)
    {u : U} (hu : u ∈ Uset) :
    (u, ψ u) ∈ augmentedInputSet Uset hU ψ :=
  ⟨hu, minCost_le hU hu, le_maxCost hU hu, le_rfl⟩

/-- For every $u \in \mathcal{U}$, $(u, \psi(u)) \in \tilde{\mathcal{U}}_e$. -/
lemma graph_mem_relaxedAugmentedSet {U : Type*} [AddCommGroup U] [Module ℝ U] {Uset : Finset U}
    (hU : Uset.Nonempty) (ψ : U → ℝ) {u : U} (hu : u ∈ Uset) :
    (u, ψ u) ∈ relaxedAugmentedSet Uset hU ψ :=
  augmentedInputSet_subset_relaxedAugmentedSet Uset hU ψ (graph_mem_augmentedInputSet hU ψ hu)

/-- Nonemptiness of `relaxedAugmentedSet`. -/
lemma relaxedAugmentedSet_nonempty {U : Type*} [AddCommGroup U] [Module ℝ U] (Uset : Finset U)
    (hU : Uset.Nonempty) (ψ : U → ℝ) :
    (relaxedAugmentedSet Uset hU ψ).Nonempty := by
  have ⟨u₀, hu₀⟩ := hU
  exact ⟨(u₀, ψ u₀), graph_mem_relaxedAugmentedSet hU ψ hu₀⟩

/-- Geometric vertex-preservation Assumption (A1):
$\mathrm{ex}(\tilde{\mathcal{U}}_e) = \{(u, \psi(u)) \mid u \in \mathcal{U}\}$. -/
@[expose, nolint defsWithUnderscore]
def AssumptionA1 {U : Type*} [AddCommGroup U] [Module ℝ U] (Uset : Finset U)
    (hU : Uset.Nonempty) (ψ : U → ℝ) : Prop :=
  (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ = (fun u ↦ (u, ψ u)) '' (Uset : Set U)

/-- Definitional unfolding of `AssumptionA1`. -/
theorem assumptionA1_def {U : Type*} [AddCommGroup U] [Module ℝ U] (Uset : Finset U)
    (hU : Uset.Nonempty) (ψ : U → ℝ) :
    AssumptionA1 Uset hU ψ =
      ((relaxedAugmentedSet Uset hU ψ).extremePoints ℝ = (fun u ↦ (u, ψ u)) '' (Uset : Set U)) :=
  rfl

/-- Characterization of `AssumptionA1`. -/
@[simp, grind =]
lemma assumptionA1_iff {U : Type*} [AddCommGroup U] [Module ℝ U] {Uset : Finset U}
    {hU : Uset.Nonempty} {ψ : U → ℝ} :
    AssumptionA1 Uset hU ψ ↔
      (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ = (fun u ↦ (u, ψ u)) '' (Uset : Set U) :=
  Iff.rfl

end AugmentedInputSets

/-! ### 3. Linear time-varying dynamics, Hamiltonians, and normality predicates -/

section DynamicsAndNormality

/-- Vector field $f(t, x, u) = A(t)x + B(t)u$ of the linear time-varying system on
`EuclideanSpace ℝ (Fin n)` with controls in `EuclideanSpace ℝ (Fin m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ltvDrift {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A t *ᵥ x.ofLp + B t *ᵥ u.ofLp)

/-- Definitional unfolding of `ltvDrift`. -/
theorem ltvDrift_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    ltvDrift A B t x u = WithLp.toLp 2 (A t *ᵥ x.ofLp + B t *ᵥ u.ofLp) := rfl

/-- Coordinatewise evaluation of `ltvDrift`. -/
@[simp, grind =]
lemma ltvDrift_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (ltvDrift A B t x u) i = (A t *ᵥ x.ofLp) i + (B t *ᵥ u.ofLp) i := rfl

/-- Augmented vector field $\hat{f}(t, (x, x_c), (u, \mu)) = (A(t)x + B(t)u, \mu)$ on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def augmentedDrift {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (xhat : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
    (uhat : EuclideanSpace ℝ (Fin m) × ℝ) : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
  WithLp.toLp 2 (ltvDrift A B t xhat.ofLp.1 uhat.1, uhat.2)

/-- Definitional unfolding of `augmentedDrift`. -/
theorem augmentedDrift_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (xhat : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
    (uhat : EuclideanSpace ℝ (Fin m) × ℝ) :
    augmentedDrift A B t xhat uhat =
      WithLp.toLp 2 (ltvDrift A B t xhat.ofLp.1 uhat.1, uhat.2) := rfl

/-- First and second components of `augmentedDrift`. -/
@[simp, grind =]
lemma augmentedDrift_ofLp {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (xhat : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
    (uhat : EuclideanSpace ℝ (Fin m) × ℝ) :
    (augmentedDrift A B t xhat uhat).ofLp = (ltvDrift A B t xhat.ofLp.1 uhat.1, uhat.2) := rfl

/-- Lagrange-form Pontryagin Hamiltonian $H_1(t, x, u, p) = \psi(u) + \langle p, A(t)x + B(t)u
\rangle$ instantiated via `Dynamics.pontryaginHamiltonian`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lagrangeHamiltonian {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Dynamics.pontryaginHamiltonian (ltvDrift A B) (fun _ _ v ↦ ψ v) t x p u

/-- Definitional unfolding of `lagrangeHamiltonian`. -/
theorem lagrangeHamiltonian_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    lagrangeHamiltonian A B ψ t x p u =
      Dynamics.pontryaginHamiltonian (ltvDrift A B) (fun _ _ v ↦ ψ v) t x p u := rfl

/-- Explicit inner-product expansion of `lagrangeHamiltonian`. -/
@[simp, grind =]
lemma lagrangeHamiltonian_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    lagrangeHamiltonian A B ψ t x p u = ψ u + inner ℝ p (ltvDrift A B t x u) := rfl

/-- Splitting `lagrangeHamiltonian` into state and control parts. -/
lemma lagrangeHamiltonian_split {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    lagrangeHamiltonian A B ψ t x p u =
      inner ℝ p (WithLp.toLp 2 (A t *ᵥ x.ofLp)) +
        (ψ u + inner ℝ p (WithLp.toLp 2 (B t *ᵥ u.ofLp))) := by
  rw [lagrangeHamiltonian_apply, ltvDrift_def,
    show WithLp.toLp 2 (A t *ᵥ x.ofLp + B t *ᵥ u.ofLp) =
      WithLp.toLp 2 (A t *ᵥ x.ofLp) + WithLp.toLp 2 (B t *ᵥ u.ofLp) from rfl,
    inner_add_right]
  ring

/-- Mayer-form Pontryagin Hamiltonian $H_2(t, \hat{x}, \hat{u}, p, p_c) =
\langle p, A(t)x + B(t)u\rangle + p_c \mu$ via `Dynamics.pontryaginHamiltonian`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mayerHamiltonian {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (xhat phat : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
    (uhat : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (augmentedDrift A B) (fun _ _ _ ↦ 0) t xhat phat uhat

/-- Definitional unfolding of `mayerHamiltonian`. -/
theorem mayerHamiltonian_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (xhat phat : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
    (uhat : EuclideanSpace ℝ (Fin m) × ℝ) :
    mayerHamiltonian A B t xhat phat uhat =
      Dynamics.pontryaginHamiltonian (augmentedDrift A B) (fun _ _ _ ↦ 0) t xhat phat uhat :=
  rfl

/-- Explicit inner-product expansion of `mayerHamiltonian`. -/
@[simp, grind =]
lemma mayerHamiltonian_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (xc : ℝ) (p : EuclideanSpace ℝ (Fin n)) (pc : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, pc)) (u, μ) =
      inner ℝ p (ltvDrift A B t x u) + pc * μ := by
  simp only [mayerHamiltonian_def, Dynamics.pontryaginHamiltonian_apply, zero_add,
    augmentedDrift_def, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Splitting `mayerHamiltonian` into state and control-epigraph parts. -/
lemma mayerHamiltonian_split {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (xc : ℝ) (p : EuclideanSpace ℝ (Fin n)) (pc : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, pc)) (u, μ) =
      inner ℝ p (WithLp.toLp 2 (A t *ᵥ x.ofLp)) +
        (inner ℝ p (WithLp.toLp 2 (B t *ᵥ u.ofLp)) + pc * μ) := by
  rw [mayerHamiltonian_apply, ltvDrift_def,
    show WithLp.toLp 2 (A t *ᵥ x.ofLp + B t *ᵥ u.ofLp) =
      WithLp.toLp 2 (A t *ᵥ x.ofLp) + WithLp.toLp 2 (B t *ᵥ u.ofLp) from rfl,
    inner_add_right]
  ring

/-- Co-state ODE solution predicate $\dot{p}(t) = -A(t)^\top p(t)$ on $[0, t_f]$ for an LTV
system. -/
@[expose, nolint defsWithUnderscore]
def IsLtvAdjoint {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn p (Set.Icc 0 tf) ∧
    ∀ t ∈ Set.Icc 0 tf, HasDerivAt p (WithLp.toLp 2 (-((A t)ᵀ *ᵥ (p t).ofLp))) t

/-- Definitional unfolding of `IsLtvAdjoint`. -/
theorem isLtvAdjoint_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLtvAdjoint A tf p = (ContinuousOn p (Set.Icc 0 tf) ∧
      ∀ t ∈ Set.Icc 0 tf, HasDerivAt p (WithLp.toLp 2 (-((A t)ᵀ *ᵥ (p t).ofLp))) t) := rfl

/-- Characterization of `IsLtvAdjoint`. -/
@[simp, grind =]
lemma isLtvAdjoint_iff {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {tf : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLtvAdjoint A tf p ↔ ContinuousOn p (Set.Icc 0 tf) ∧
      ∀ t ∈ Set.Icc 0 tf, HasDerivAt p (WithLp.toLp 2 (-((A t)ᵀ *ᵥ (p t).ofLp))) t := Iff.rfl

/-- Augmented co-state ODE solution predicate $(\dot{p}(t), \dot{p}_c(t)) = (-A(t)^\top p(t), 0)$
on $[0, t_f]$. -/
@[expose, nolint defsWithUnderscore]
def IsAugmentedLtvAdjoint {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin n)) (pc : ℝ → ℝ) : Prop :=
  IsLtvAdjoint A tf p ∧ ContinuousOn pc (Set.Icc 0 tf) ∧
    ∀ t ∈ Set.Icc 0 tf, HasDerivAt pc 0 t

/-- Definitional unfolding of `IsAugmentedLtvAdjoint`. -/
theorem isAugmentedLtvAdjoint_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (tf : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin n)) (pc : ℝ → ℝ) :
    IsAugmentedLtvAdjoint A tf p pc = (IsLtvAdjoint A tf p ∧ ContinuousOn pc (Set.Icc 0 tf) ∧
      ∀ t ∈ Set.Icc 0 tf, HasDerivAt pc 0 t) := rfl

/-- Characterization of `IsAugmentedLtvAdjoint`. -/
@[simp, grind =]
lemma isAugmentedLtvAdjoint_iff {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {tf : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin n)} {pc : ℝ → ℝ} :
    IsAugmentedLtvAdjoint A tf p pc ↔ IsLtvAdjoint A tf p ∧ ContinuousOn pc (Set.Icc 0 tf) ∧
      ∀ t ∈ Set.Icc 0 tf, HasDerivAt pc 0 t := Iff.rfl

/-- For an augmented adjoint solution `(p, pc)` on `[0, tf]`, `pc` is constant on `[0, tf]`. -/
lemma IsAugmentedLtvAdjoint.pc_eq_const {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {tf : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin n)} {pc : ℝ → ℝ}
    (hadj : IsAugmentedLtvAdjoint A tf p pc) {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    pc t = pc 0 :=
  constant_of_has_deriv_right_zero hadj.2.1
    (fun s hs ↦ (hadj.2.2 s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

/-- Control-level uniqueness of a minimizer of $f$ on a set $K$. -/
@[expose, nolint defsWithUnderscore]
def HasUniqueMinOn {α : Type*} (f : α → ℝ) (K : Set α) : Prop :=
  ∃ u ∈ K, IsMinOn f K u ∧ ∀ v ∈ K, IsMinOn f K v → v = u

/-- Definitional unfolding of `HasUniqueMinOn`. -/
theorem hasUniqueMinOn_def {α : Type*} (f : α → ℝ) (K : Set α) :
    HasUniqueMinOn f K = (∃ u ∈ K, IsMinOn f K u ∧ ∀ v ∈ K, IsMinOn f K v → v = u) := rfl

/-- Characterization of `HasUniqueMinOn`. -/
@[simp, grind =]
lemma hasUniqueMinOn_iff {α : Type*} {f : α → ℝ} {K : Set α} :
    HasUniqueMinOn f K ↔ ∃ u ∈ K, IsMinOn f K u ∧ ∀ v ∈ K, IsMinOn f K v → v = u := Iff.rfl

/-- Literal Definition 1 (`def:normality`): $(\hat{A}, \hat{B})$ is strongly normal with respect to
$K \subseteq \mathbb{R}^m \times \mathbb{R}$ if for every nonzero initial augmented co-state
$(p_0, p_{c0}) \neq 0$ and every augmented adjoint solution $(p, p_c)$ starting at $(p_0, p_{c0})$,
the Mayer Hamiltonian minimizer over $K$ is unique for all but finitely many $t \in [0, t_f]$. -/
@[expose, nolint defsWithUnderscore]
def IsMayerStronglyNormal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tf : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin m) × ℝ)) : Prop :=
  ∀ (p₀ : EuclideanSpace ℝ (Fin n)) (pc₀ : ℝ), (p₀ ≠ 0 ∨ pc₀ ≠ 0) →
    ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)) (pc : ℝ → ℝ),
      IsAugmentedLtvAdjoint A tf p pc → p 0 = p₀ → pc 0 = pc₀ →
      ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
        HasUniqueMinOn (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) +
          pc t * uhat.2) K

/-- Definitional unfolding of `IsMayerStronglyNormal`. -/
theorem isMayerStronglyNormal_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tf : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin m) × ℝ)) :
    IsMayerStronglyNormal A B tf K =
      (∀ (p₀ : EuclideanSpace ℝ (Fin n)) (pc₀ : ℝ), (p₀ ≠ 0 ∨ pc₀ ≠ 0) →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)) (pc : ℝ → ℝ),
          IsAugmentedLtvAdjoint A tf p pc → p 0 = p₀ → pc 0 = pc₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) +
              pc t * uhat.2) K) := rfl

/-- Characterization of `IsMayerStronglyNormal`. -/
@[simp, grind =]
lemma isMayerStronglyNormal_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {tf : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin m) × ℝ)} :
    IsMayerStronglyNormal A B tf K ↔
      ∀ (p₀ : EuclideanSpace ℝ (Fin n)) (pc₀ : ℝ), (p₀ ≠ 0 ∨ pc₀ ≠ 0) →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)) (pc : ℝ → ℝ),
          IsAugmentedLtvAdjoint A tf p pc → p 0 = p₀ → pc 0 = pc₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) +
              pc t * uhat.2) K := Iff.rfl

/-- Repaired normal-extremal Mayer strong normality ($p_c \equiv 1$ and $p_0 \neq 0$) of
$(\hat{A}, \hat{B})$ with respect to $K \subseteq \mathbb{R}^m \times \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsMayerNormalExtremalStronglyNormal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tf : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin m) × ℝ)) : Prop :=
  ∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
    ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
      IsLtvAdjoint A tf p → p 0 = p₀ →
      ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
        HasUniqueMinOn (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) +
          uhat.2) K

/-- Definitional unfolding of `IsMayerNormalExtremalStronglyNormal`. -/
theorem isMayerNormalExtremalStronglyNormal_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tf : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin m) × ℝ)) :
    IsMayerNormalExtremalStronglyNormal A B tf K =
      (∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
          IsLtvAdjoint A tf p → p 0 = p₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) +
              uhat.2) K) := rfl

/-- Characterization of `IsMayerNormalExtremalStronglyNormal`. -/
@[simp, grind =]
lemma isMayerNormalExtremalStronglyNormal_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {tf : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin m) × ℝ)} :
    IsMayerNormalExtremalStronglyNormal A B tf K ↔
      ∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
          IsLtvAdjoint A tf p → p 0 = p₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) +
              uhat.2) K := Iff.rfl

/-- Standard Mayer-form strong normality of $(A, B)$ with respect to $W \subseteq \mathbb{R}^m$:
uniqueness of $\arg\min_{u \in W} p(t)^\top B(t) u$ off a finite set for every $p_0 \neq 0$. -/
@[expose, nolint defsWithUnderscore]
def IsStandardMayerStronglyNormal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tf : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
    ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
      IsLtvAdjoint A tf p → p 0 = p₀ →
      ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
        HasUniqueMinOn (fun u ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp))) W

/-- Definitional unfolding of `IsStandardMayerStronglyNormal`. -/
theorem isStandardMayerStronglyNormal_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (tf : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin m))) :
    IsStandardMayerStronglyNormal A B tf W =
      (∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
          IsLtvAdjoint A tf p → p 0 = p₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun u ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp))) W) := rfl

/-- Characterization of `IsStandardMayerStronglyNormal`. -/
@[simp, grind =]
lemma isStandardMayerStronglyNormal_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {tf : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin m))} :
    IsStandardMayerStronglyNormal A B tf W ↔
      ∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
          IsLtvAdjoint A tf p → p 0 = p₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun u ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp))) W := Iff.rfl

/-- Lagrange-form strong normality of $(A, B, \psi)$ with respect to $W \subseteq \mathbb{R}^m$:
uniqueness of $\arg\min_{u \in W} (p(t)^\top B(t) u + \psi(u))$ off a finite set for every
$p_0 \neq 0$ (matching the proof of Lemma 3 in the source). -/
@[expose, nolint defsWithUnderscore]
def IsLagrangeStronglyNormal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
    ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
      IsLtvAdjoint A tf p → p 0 = p₀ →
      ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
        HasUniqueMinOn (fun u ↦ ψ u + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp))) W

/-- Definitional unfolding of `IsLagrangeStronglyNormal`. -/
theorem isLagrangeStronglyNormal_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin m))) :
    IsLagrangeStronglyNormal A B ψ tf W =
      (∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
          IsLtvAdjoint A tf p → p 0 = p₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun u ↦ ψ u + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp))) W) :=
  rfl

/-- Characterization of `IsLagrangeStronglyNormal`. -/
@[simp, grind =]
lemma isLagrangeStronglyNormal_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {tf : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin m))} :
    IsLagrangeStronglyNormal A B ψ tf W ↔
      ∀ (p₀ : EuclideanSpace ℝ (Fin n)), p₀ ≠ 0 →
        ∀ (p : ℝ → EuclideanSpace ℝ (Fin n)),
          IsLtvAdjoint A tf p → p 0 = p₀ →
          ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 tf \ (S : Set ℝ),
            HasUniqueMinOn (fun u ↦ ψ u + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp))) W :=
  Iff.rfl

end DynamicsAndNormality

end Papers.arxiv_2511_07711
