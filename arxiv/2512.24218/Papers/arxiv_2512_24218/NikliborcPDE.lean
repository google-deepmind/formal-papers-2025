module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2512_24218.Defs
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2512_24218.JacobiIntegrability
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Nikliborc PDE-ODE Equivalence and Higher-Order Regularity Bootstrap

Equivalence between the existence of a `C^1` solution `u : V → ℝ` to the first-order system
`∇ u(x) = f(x, u(x))`, `u(x*) = y*` on an open star-convex domain `V` centered at `x*`, and
global existence on `[0, 1]` along every ray `t ↦ (1 - t) • x* + t • x` (`x ∈ V`) of the
parametrized radial ODE `ċ(t) = ⟪f((1 - t) • x* + t • x, c(t)), x - x*⟫`, `c(0) = y*`, for a
locally Lipschitz Nikliborc-integrable right-hand side `f`, together with uniqueness
`u(x) = c(1; x)` and the `C^k → C^{k+1}` regularity bootstrap (`arXiv:2512.24218v3`).

## Main declarations

- `TotalDiffEq.IsNikliborcPDESolution`, `TotalDiffEq.isNikliborcPDESolution_def`,
  `TotalDiffEq.isNikliborcPDESolution_iff`: `C^1` solution predicate for
  `∇ u(x) = f(x, u(x))`, `u(x*) = y*` on `V`.
- `TotalDiffEq.IsRadialODESolutionOnUnit`, `TotalDiffEq.isRadialODESolutionOnUnit_def`,
  `TotalDiffEq.isRadialODESolutionOnUnit_iff`: radial ODE solution predicate on `[0, 1]`.
- `TotalDiffEq.eqOn_Icc_of_isRadialODESolutionOnUnit`: uniqueness on `[0, 1]` of radial ODE
  solutions via Gronwall's inequality.
- `TotalDiffEq.isRadialODESolutionOnUnit_comp_ray_of_isNikliborcPDESolution`: restriction of a
  PDE solution along rays solves the radial ODE on `[0, 1]`.
- `TotalDiffEq.eqOn_of_isNikliborcPDESolution`: uniqueness of PDE solutions on open star-convex
  domains.
- `TotalDiffEq.isNikliborcPDESolution_of_forall_exists_isRadialODESolutionOnUnit`: backward
  existence via Friedrichs mollifiers, radial variational Gronwall estimates, and uniform
  derivative convergence.
- `TotalDiffEq.exists_isNikliborcPDESolution_iff`,
  `TotalDiffEq.eq_one_of_isNikliborcPDESolution`: full PDE-ODE equivalence and value formula.
- `TotalDiffEq.contDiffOn_succ_of_isNikliborcPDESolution`,
  `TotalDiffEq.contDiffOn_succ_of_isNikliborcPDESolution_enat`: `C^k → C^{k+1}` regularity
  bootstrap.
- Radial ODE cutoff/flow helpers (`TotalDiffEq.cutoff_smul_bounds`,
  `TotalDiffEq.exists_id_cutoff`, `TotalDiffEq.radialODEFlowVec`,
  `TotalDiffEq.radialODEFlowVec_def`, `TotalDiffEq.radialODEFlowVec_apply`,
  `TotalDiffEq.lipschitzWith_radialODEFlowVec`, `TotalDiffEq.contDiff_radialODEFlowVec`,
  `TotalDiffEq.radialODEFlow_snd_fst`, `TotalDiffEq.radialODEFlow_fst`).

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.2, `\label{KEY}` (`\label{PDE}`, lines 233-243): equivalence between
  existence of a solution to `∇ u(x) = f(x, u(x))`, `u(x*) = y*` on open star-convex `V` and
  existence on `[0, 1]` of the radial ODE solution `c(t; x)` for all `x ∈ V`, with uniqueness
  `u(x) = c(1; x)`.
- Section 3.2, line 245: higher-regularity bootstrap
  `ContDiffOn ℝ k f U → ContDiffOn ℝ (k + 1) u V`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. PDE and Radial ODE Solution Predicates, Forward Direction, and Uniqueness -/

section DefinitionsAndUniqueness

/-- A `C^1` solution `u : V → ℝ` to the Nikliborc system `∇ u(x) = f(x, u(x))` with initial
value `u(x*) = y*`. -/
def IsNikliborcPDESolution {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (V : Set (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContDiffOn ℝ 1 u V ∧ u xStar = yStar ∧ (∀ x ∈ V, (x, u x) ∈ U) ∧
    (∀ x ∈ V, gradient u x = f (x, u x))

/-- Unfolding formula for `TotalDiffEq.IsNikliborcPDESolution`. -/
theorem isNikliborcPDESolution_def {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (V : Set (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsNikliborcPDESolution U f V xStar yStar u ↔
      ContDiffOn ℝ 1 u V ∧ u xStar = yStar ∧ (∀ x ∈ V, (x, u x) ∈ U) ∧
        (∀ x ∈ V, gradient u x = f (x, u x)) := by
  rfl

@[simp, grind =]
theorem isNikliborcPDESolution_iff {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {V : Set (EuclideanSpace ℝ (Fin m))}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsNikliborcPDESolution U f V xStar yStar u ↔
      ContDiffOn ℝ 1 u V ∧ u xStar = yStar ∧ (∀ x ∈ V, (x, u x) ∈ U) ∧
        (∀ x ∈ V, gradient u x = f (x, u x)) := by
  rfl

/-- A solution `γ : ℝ → ℝ` on `[0, 1]` to the radial ODE
`γ'(t) = ⟪f((1 - t) • x* + t • x, γ(t)), x - x*⟫`, `γ(0) = y*`. -/
def IsRadialODESolutionOnUnit {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (xStar x : EuclideanSpace ℝ (Fin m)) (yStar : ℝ)
    (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 = yStar ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • xStar + t • x, γ t) ∈ U) ∧
    (∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt γ (⟪f ((1 - t) • xStar + t • x, γ t), x - xStar⟫) (Ici t) t)

/-- Unfolding formula for `TotalDiffEq.IsRadialODESolutionOnUnit`. -/
theorem isRadialODESolutionOnUnit_def {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (xStar x : EuclideanSpace ℝ (Fin m)) (yStar : ℝ)
    (γ : ℝ → ℝ) :
    IsRadialODESolutionOnUnit U f xStar x yStar γ ↔
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = yStar ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • xStar + t • x, γ t) ∈ U) ∧
        (∀ t ∈ Ico (0 : ℝ) 1,
          HasDerivWithinAt γ (⟪f ((1 - t) • xStar + t • x, γ t), x - xStar⟫) (Ici t) t) := by
  rfl

@[simp, grind =]
theorem isRadialODESolutionOnUnit_iff {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {xStar x : EuclideanSpace ℝ (Fin m)} {yStar : ℝ}
    {γ : ℝ → ℝ} :
    IsRadialODESolutionOnUnit U f xStar x yStar γ ↔
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = yStar ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • xStar + t • x, γ t) ∈ U) ∧
        (∀ t ∈ Ico (0 : ℝ) 1,
          HasDerivWithinAt γ (⟪f ((1 - t) • xStar + t • x, γ t), x - xStar⟫) (Ici t) t) := by
  rfl

/-- Uniqueness on `[0, 1]` of solutions to the radial ODE when `f` is locally Lipschitz on open
`U`. -/
theorem eqOn_Icc_of_isRadialODESolutionOnUnit {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitzOn U f)
    {xStar x : EuclideanSpace ℝ (Fin m)} {yStar : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : IsRadialODESolutionOnUnit U f xStar x yStar γ₁)
    (hγ₂ : IsRadialODESolutionOnUnit U f xStar x yStar γ₂) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  let path (γ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin m) × ℝ :=
    ((1 - t) • xStar + t • x, γ t)
  have hray_cont : Continuous fun t : ℝ ↦ (1 - t) • xStar + t • x := by fun_prop
  have hK₁ : IsCompact (path γ₁ '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (hray_cont.continuousOn.prodMk hγ₁.1)
  have hK₂ : IsCompact (path γ₂ '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (hray_cont.continuousOn.prodMk hγ₂.1)
  let K : Set (EuclideanSpace ℝ (Fin m) × ℝ) := (path γ₁ '' Icc 0 1) ∪ (path γ₂ '' Icc 0 1)
  have hKU : K ⊆ U := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hγ₁.2.2.1 t ht
    · exact hγ₂.2.2.1 t ht
  obtain ⟨L, hL⟩ := (locallyLipschitzOn_iff_forall_isCompact hU).1 hf K hKU (hK₁.union hK₂)
  let s : ℝ → Set ℝ := fun t ↦ {y : ℝ | ((1 - t) • xStar + t • x, y) ∈ K}
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith (L * ‖x - xStar‖₊)
        (fun y : ℝ ↦ ⟪f ((1 - t) • xStar + t • x, y), x - xStar⟫) (s t) := by
    intro t _
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.dist_eq, ← inner_sub_left]
    calc |⟪f ((1 - t) • xStar + t • x, y₁) - f ((1 - t) • xStar + t • x, y₂), x - xStar⟫|
        ≤ ‖f ((1 - t) • xStar + t • x, y₁) - f ((1 - t) • xStar + t • x, y₂)‖ * ‖x - xStar‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (L : ℝ) * dist ((1 - t) • xStar + t • x, y₁) ((1 - t) • xStar + t • x, y₂) *
            ‖x - xStar‖ := by
          gcongr
          rw [← dist_eq_norm]
          exact hL.dist_le_mul _ hy₁ _ hy₂
      _ = (L * ‖x - xStar‖₊ : ℝ≥0) * dist y₁ y₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          push_cast
          ring
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right hLip hγ₁.1 hγ₁.2.2.2
    (fun r hr ↦ Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩)
    hγ₂.1 hγ₂.2.2.2 (fun r hr ↦ Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩)
    (hγ₁.2.1.trans hγ₂.2.1.symm) ht

/-- Forward direction of Lemma 2: if `u` solves the Nikliborc PDE on an open star-convex set `V`
centered at `x*`, then for every `x ∈ V` the restriction `t ↦ u((1 - t) • x* + t • x)` solves
the radial ODE on `[0, 1]`. -/
theorem isRadialODESolutionOnUnit_comp_ray_of_isNikliborcPDESolution {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {V : Set (EuclideanSpace ℝ (Fin m))} (hVopen : IsOpen V)
    {xStar x : EuclideanSpace ℝ (Fin m)} (hVstar : StarConvex ℝ xStar V)
    {yStar : ℝ} {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : IsNikliborcPDESolution U f V xStar yStar u) (hx : x ∈ V) :
    IsRadialODESolutionOnUnit U f xStar x yStar (fun t : ℝ ↦ u ((1 - t) • xStar + t • x)) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • xStar + t • x ∈ V := fun t ht ↦
    hVstar hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  refine ⟨hu.1.continuousOn.comp (by fun_prop) hseg, ?_, ?_, ?_⟩
  · simp [hu.2.1]
  · intro t ht
    exact hu.2.2.1 _ (hseg t ht)
  · intro t ht
    have hxtV : (1 - t) • xStar + t • x ∈ V := hseg t (Ico_subset_Icc_self ht)
    have hudiff : DifferentiableAt ℝ u ((1 - t) • xStar + t • x) :=
      ((hu.1.differentiableOn one_ne_zero) _ hxtV).differentiableAt (hVopen.mem_nhds hxtV)
    have hgrad : HasFDerivAt u (toDual ℝ (EuclideanSpace ℝ (Fin m)) (f ((1 - t) • xStar + t • x,
        u ((1 - t) • xStar + t • x)))) ((1 - t) • xStar + t • x) := by
      rw [← hu.2.2.2 _ hxtV]
      exact hudiff.hasGradientAt.hasFDerivAt
    have hray : HasDerivAt (fun s : ℝ ↦ (1 - s) • xStar + s • x) (x - xStar) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • xStar) ((-1 : ℝ) • xStar) t :=
        ((hasDerivAt_id t).const_sub 1).smul_const xStar
      have h2 : HasDerivAt (fun s : ℝ ↦ s • x) ((1 : ℝ) • x) t :=
        (hasDerivAt_id t).smul_const x
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    exact ((hgrad.comp_hasDerivAt t hray).congr_deriv (by simp)).hasDerivWithinAt

/-- Uniqueness of solutions to the Nikliborc PDE on an open star-convex domain `V`. -/
theorem eqOn_of_isNikliborcPDESolution {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitzOn U f)
    {V : Set (EuclideanSpace ℝ (Fin m))} (hVopen : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin m)} (hVstar : StarConvex ℝ xStar V)
    {yStar : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu₁ : IsNikliborcPDESolution U f V xStar yStar u₁)
    (hu₂ : IsNikliborcPDESolution U f V xStar yStar u₂) :
    EqOn u₁ u₂ V := by
  intro x hx
  have h1 := isRadialODESolutionOnUnit_comp_ray_of_isNikliborcPDESolution hVopen hVstar hu₁ hx
  have h2 := isRadialODESolutionOnUnit_comp_ray_of_isNikliborcPDESolution hVopen hVstar hu₂ hx
  have heq := eqOn_Icc_of_isRadialODESolutionOnUnit hU hf h1 h2 (right_mem_Icc.2 zero_le_one)
  simpa using heq

end DefinitionsAndUniqueness

/-! ### 2. Backward Direction of Lemma 2 and Full PDE-ODE Equivalence -/

section BackwardDirection

private lemma ray_eq_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xStar x : E) (t : ℝ) :
    (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by
  rw [sub_smul, one_smul, smul_sub]; abel

private lemma gronwallBound_zero_nonneg {K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (ht : 0 ≤ t) : 0 ≤ gronwallBound 0 K ε t := by
  conv_lhs => rw [← gronwallBound_x0 0 K ε]
  exact gronwallBound_mono le_rfl hε hK ht

private lemma dist_fst_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.1 q.1 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_left _ _

private lemma dist_snd_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.2 q.2 ≤ dist p q := by
  rw [Prod.dist_eq]; exact le_max_right _ _

private lemma hasDerivAt_proj_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {d : E × F} {t : ℝ}
    (hγ : HasDerivAt γ d t) : HasDerivAt (fun r ↦ (γ r).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hγ

private lemma hasDerivAt_proj_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → E × F} {d : E × F} {t : ℝ}
    (hγ : HasDerivAt γ d t) : HasDerivAt (fun r ↦ (γ r).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hγ

/-- Global Lipschitz and norm bounds for `p ↦ χ p • g p` given a bounded cutoff `χ` supported
inside `W₀` and a map `g` that is Lipschitz and bounded on `W₀`. -/
theorem cutoff_smul_bounds {E F : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W₀ : Set E} {χ : E → ℝ} {Lχ Lg : ℝ≥0} {B : ℝ} {g : E → F}
    (hχLip : LipschitzWith Lχ χ) (hχ_range : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχW₀ : tsupport χ ⊆ W₀) (hgLip : LipschitzOnWith Lg g W₀)
    (hgB : ∀ p ∈ W₀, ‖g p‖ ≤ B) (hB : 0 ≤ B) :
    LipschitzWith (Lg + Lχ * B.toNNReal) (fun p ↦ χ p • g p) ∧
      ∀ p, ‖χ p • g p‖ ≤ B := by
  have hB' : (B.toNNReal : ℝ) = B := Real.coe_toNNReal B hB
  have hχ_abs (p : E) : |χ p| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hχ_range p).1], (hχ_range p).2⟩
  have hone (p q : E) (hp : p ∈ tsupport χ) (hq : q ∉ tsupport χ) :
      ‖χ p • g p - χ q • g q‖ ≤ ((Lg + Lχ * B.toNNReal : ℝ≥0) : ℝ) * dist p q := by
    have hdiff_χ : |χ p - χ q| ≤ (Lχ : ℝ) * dist p q := Real.dist_eq .. ▸ hχLip.dist_le_mul p q
    calc ‖χ p • g p - χ q • g q‖ = |χ p - χ q| * ‖g p‖ := by
          rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, sub_zero, sub_zero,
            norm_smul, Real.norm_eq_abs]
      _ ≤ ((Lχ : ℝ) * dist p q) * B := by gcongr; exact hgB p (hχW₀ hp)
      _ ≤ ((Lg + Lχ * B.toNNReal : ℝ≥0) : ℝ) * dist p q := by
          push_cast; rw [hB']; nlinarith [Lg.coe_nonneg, dist_nonneg (x := p) (y := q)]
  refine ⟨LipschitzWith.of_dist_le_mul fun p q ↦ ?_, fun p ↦ ?_⟩
  · rw [dist_eq_norm]
    by_cases hp : p ∈ tsupport χ <;> by_cases hq : q ∈ tsupport χ
    · have h1 : χ p • g p - χ q • g q = χ p • (g p - g q) + (χ p - χ q) • g q := by
        rw [smul_sub, sub_smul]; abel
      have hdiff_χ : |χ p - χ q| ≤ (Lχ : ℝ) * dist p q := Real.dist_eq .. ▸ hχLip.dist_le_mul p q
      have hdiff_g : ‖g p - g q‖ ≤ (Lg : ℝ) * dist p q := by
        rw [← dist_eq_norm]
        exact hgLip.dist_le_mul p (hχW₀ hp) q (hχW₀ hq)
      calc ‖χ p • g p - χ q • g q‖
          ≤ ‖χ p • (g p - g q)‖ + ‖(χ p - χ q) • g q‖ := by
              simpa only [h1] using norm_add_le (χ p • (g p - g q)) ((χ p - χ q) • g q)
        _ = |χ p| * ‖g p - g q‖ + |χ p - χ q| * ‖g q‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ((Lg : ℝ) * dist p q) + ((Lχ : ℝ) * dist p q) * B := by
              gcongr; exacts [hχ_abs p, hgB q (hχW₀ hq)]
        _ = ((Lg + Lχ * B.toNNReal : ℝ≥0) : ℝ) * dist p q := by push_cast; rw [hB']; ring
    · exact hone p q hp hq
    · simpa only [norm_sub_rev, dist_comm q p] using hone q p hq hp
    · simp only [image_eq_zero_of_notMem_tsupport hp, image_eq_zero_of_notMem_tsupport hq,
        zero_smul, sub_self, norm_zero]
      positivity
  · by_cases hp : p ∈ tsupport χ
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hχ_abs p) (hgB p (hχW₀ hp)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · simp [image_eq_zero_of_notMem_tsupport hp, hB]

/-- Smooth compactly supported cutoff of the identity on `EuclideanSpace ℝ (Fin m)` equal to the
identity on `closedBall 0 R`. -/
theorem exists_id_cutoff {m : ℕ} (R : ℝ) :
    ∃ (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (Lφ : ℝ≥0) (Bφ : ℝ),
      ContDiff ℝ ∞ φ ∧ 0 ≤ Bφ ∧ LipschitzWith Lφ φ ∧ (∀ w, ‖φ w‖ ≤ Bφ) ∧
        ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R, φ w = w := by
  obtain ⟨χv, hχv_cd, -, hχv_int, hχv_cpt, -⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun w ↦ χv w • w
  have hφ_cd : ContDiff ℝ ∞ φ := hχv_cd.smul contDiff_id
  have hφ_cpt : HasCompactSupport φ := hχv_cpt.smul_right
  obtain ⟨Lφ, hφ_lip⟩ := hφ_cd.lipschitzWith_of_hasCompactSupport hφ_cpt (by simp)
  obtain ⟨Bφ₀, hBφ₀⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
  refine ⟨φ, Lφ, max Bφ₀ 0, hφ_cd, le_max_right _ _, hφ_lip,
    fun w ↦ (hBφ₀ w).trans (le_max_left _ _), fun w hw ↦ ?_⟩
  have h1 : χv w = 1 := interior_subset (hχv_int hw)
  simp [φ, h1]

private lemma abs_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a₁ a₂ b₁ b₂ : E} {Ba Bb da db : ℝ}
    (ha₁ : ‖a₁‖ ≤ Ba) (hbb : ‖b₂‖ ≤ Bb) (hda : ‖a₁ - a₂‖ ≤ da) (hdb : ‖b₁ - b₂‖ ≤ db) :
    |⟪a₁, b₁⟫ - ⟪a₂, b₂⟫| ≤ Ba * db + Bb * da := by
  have hsplit : ⟪a₁, b₁⟫ - ⟪a₂, b₂⟫ = ⟪a₁, b₁ - b₂⟫ + ⟪a₁ - a₂, b₂⟫ := by
    rw [inner_sub_right, inner_sub_left]; ring
  calc |⟪a₁, b₁⟫ - ⟪a₂, b₂⟫|
      ≤ ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ :=
        (hsplit ▸ abs_add_le _ _).trans
          (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _ ≤ Ba * db + da * Bb :=
        add_le_add (mul_le_mul ha₁ hdb (norm_nonneg _) ((norm_nonneg _).trans ha₁))
          (mul_le_mul hda hbb (norm_nonneg _) ((norm_nonneg _).trans hda))
    _ = Ba * db + Bb * da := by ring

/-- Autonomous ODE vector field `(x, w, y) ↦ (w, 0, ⟪F (x, y), φ w⟫)` lifting the radial ODE
along rays `t ↦ x* + t • w`. -/
def radialODEFlowVec {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ :=
  fun s ↦ (s.2.1, 0, ⟪F (s.1, s.2.2), φ s.2.1⟫)

/-- Unfolding formula for `TotalDiffEq.radialODEFlowVec`. -/
theorem radialODEFlowVec_def {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    radialODEFlowVec F φ = fun s ↦ (s.2.1, 0, ⟪F (s.1, s.2.2), φ s.2.1⟫) := by
  unfold radialODEFlowVec; rfl

@[simp, grind =]
theorem radialODEFlowVec_apply {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) :
    radialODEFlowVec F φ s = (s.2.1, 0, ⟪F (s.1, s.2.2), φ s.2.1⟫) := by
  unfold radialODEFlowVec; rfl

/-- Global Lipschitz estimate for `TotalDiffEq.radialODEFlowVec`. -/
theorem lipschitzWith_radialODEFlowVec {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {LF Lφ : ℝ≥0} {BF Bφ : ℝ}
    (hFLip : LipschitzWith LF F) (hFB : ∀ p, ‖F p‖ ≤ BF) (hBF : 0 ≤ BF)
    (hφLip : LipschitzWith Lφ φ) (hφB : ∀ w, ‖φ w‖ ≤ Bφ) (hBφ : 0 ≤ Bφ) :
    LipschitzWith (max 1 (BF.toNNReal * Lφ + Bφ.toNNReal * LF)) (radialODEFlowVec F φ) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  let K : ℝ≥0 := max 1 (BF.toNNReal * Lφ + Bφ.toNNReal * LF)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_max_left 1 _
  have hK2 : BF * (Lφ : ℝ) + Bφ * (LF : ℝ) ≤ K := by
    have hle : ((BF.toNNReal * Lφ + Bφ.toNNReal * LF : ℝ≥0) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right (1 : ℝ≥0) _
    simpa only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hBF,
      Real.coe_toNNReal _ hBφ] using hle
  have hw_dist : dist s₁.2.1 s₂.2.1 ≤ dist s₁ s₂ :=
    (dist_fst_le s₁.2 s₂.2).trans (dist_snd_le s₁ s₂)
  have hp_dist : dist (s₁.1, s₁.2.2) (s₂.1, s₂.2.2) ≤ dist s₁ s₂ := by
    rw [Prod.dist_eq]
    exact max_le (dist_fst_le s₁ s₂) ((dist_snd_le s₁.2 s₂.2).trans (dist_snd_le s₁ s₂))
  have h3 : dist ⟪F (s₁.1, s₁.2.2), φ s₁.2.1⟫ ⟪F (s₂.1, s₂.2.2), φ s₂.2.1⟫ ≤
      (K : ℝ) * dist s₁ s₂ := by
    rw [Real.dist_eq]
    have hinner := abs_inner_sub_inner_le (hFB (s₁.1, s₁.2.2)) (hφB s₂.2.1)
      ((dist_eq_norm (F (s₁.1, s₁.2.2)) (F (s₂.1, s₂.2.2))).symm ▸
        hFLip.dist_le_mul (s₁.1, s₁.2.2) (s₂.1, s₂.2.2))
      ((dist_eq_norm (φ s₁.2.1) (φ s₂.2.1)).symm ▸ hφLip.dist_le_mul s₁.2.1 s₂.2.1)
    calc |⟪F (s₁.1, s₁.2.2), φ s₁.2.1⟫ - ⟪F (s₂.1, s₂.2.2), φ s₂.2.1⟫|
        ≤ BF * ((Lφ : ℝ) * dist s₁ s₂) + Bφ * ((LF : ℝ) * dist s₁ s₂) := hinner.trans (by gcongr)
      _ = (BF * (Lφ : ℝ) + Bφ * (LF : ℝ)) * dist s₁ s₂ := by ring
      _ ≤ (K : ℝ) * dist s₁ s₂ := by gcongr
  dsimp only [radialODEFlowVec]
  rw [Prod.dist_eq, Prod.dist_eq, dist_self]
  refine max_le (hw_dist.trans ?_) (max_le (by positivity) h3)
  calc dist s₁ s₂ = 1 * dist s₁ s₂ := (one_mul _).symm
    _ ≤ (K : ℝ) * dist s₁ s₂ := by gcongr

/-- Smoothness transfer for `TotalDiffEq.radialODEFlowVec`. -/
theorem contDiff_radialODEFlowVec {m : ℕ} {n : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ n F) (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (radialODEFlowVec F φ) :=
  (contDiff_snd.fst).prodMk (contDiff_const.prodMk
    ((hF.comp (contDiff_fst.prodMk contDiff_snd.snd)).inner ℝ (hφ.comp contDiff_snd.fst)))

/-- The middle velocity coordinate along `ODE.globalSolution (radialODEFlowVec F φ)` stays
constant equal to `w`. -/
theorem radialODEFlow_snd_fst {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} (hLip : LipschitzWith K (radialODEFlowVec F φ))
    (xStar w : EuclideanSpace ℝ (Fin m)) (yStar t : ℝ) :
    (ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar) t).2.1 = w := by
  let σ := ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar)
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ (σ r).2.1) 0 s := fun s ↦ by
    have h := hasDerivAt_proj_fst (hasDerivAt_proj_snd
      (ODE.hasDerivAt_globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar) s))
    simpa [σ, radialODEFlowVec_apply] using h
  simpa [σ] using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- The spatial coordinate along `ODE.globalSolution (radialODEFlowVec F φ)` follows the linear ray
`t ↦ xStar + t • w`. -/
theorem radialODEFlow_fst {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} (hLip : LipschitzWith K (radialODEFlowVec F φ))
    (xStar w : EuclideanSpace ℝ (Fin m)) (yStar t : ℝ) :
    (ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar) t).1 = xStar + t • w := by
  let σ := ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar)
  have hline : ∀ s : ℝ, HasDerivAt (fun r ↦ xStar + r • w) w s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const w).const_add xStar
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ (σ r).1 - (xStar + r • w)) 0 s := fun s ↦ by
    have h1 := hasDerivAt_proj_fst
      (ODE.hasDerivAt_globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar) s)
    rw [radialODEFlowVec_apply, radialODEFlow_snd_fst] at h1
    exact (h1.fun_sub (hline s)).congr_deriv (sub_self w)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have h0 : (σ 0).1 - (xStar + (0 : ℝ) • w) = 0 := by simp [σ]
  rwa [h0, sub_eq_zero] at hconst

private lemma radialODEFlow_rescaling {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {LF K : ℝ≥0} (hFLip : LipschitzWith LF F)
    (hLip : LipschitzWith K (radialODEFlowVec F φ))
    (xStar w : EuclideanSpace ℝ (Fin m)) (yStar s t : ℝ)
    (hφw : φ w = w) (hφsw : φ (s • w) = s • w) :
    (ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, s • w, yStar) t).2.2 =
      (ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar) (s * t)).2.2 := by
  let σ_sw := ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, s • w, yStar)
  let σ_w := ODE.globalSolution (radialODEFlowVec F φ) hLip (xStar, w, yStar)
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun r ↦ ((σ_sw r).1, (σ_sw r).2.2)
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun r ↦ ((σ_w (s * r)).1, (σ_w (s * r)).2.2)
  let v : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun q ↦ (s • w, ⟪F q, s • w⟫)
  have hvLip : LipschitzWith (LF * ‖s • w‖₊) v := by
    refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, ← inner_sub_left]
    calc |⟪F q₁ - F q₂, s • w⟫| ≤ ‖F q₁ - F q₂‖ * ‖s • w‖ := abs_real_inner_le_norm _ _
      _ ≤ ((LF : ℝ) * dist q₁ q₂) * ‖s • w‖ := by
          gcongr; exact (dist_eq_norm (F q₁) (F q₂)) ▸ hFLip.dist_le_mul q₁ q₂
      _ = ((LF * ‖s • w‖₊ : ℝ≥0) : ℝ) * dist q₁ q₂ := by push_cast; ring
  have hγ₁ : ∀ r : ℝ, HasDerivAt γ₁ (v (γ₁ r)) r := fun r ↦ by
    have hd := ODE.hasDerivAt_globalSolution (radialODEFlowVec F φ) hLip (xStar, s • w, yStar) r
    have hmid := radialODEFlow_snd_fst hLip xStar (s • w) yStar r
    have h1 := hasDerivAt_proj_fst hd
    have h2 := hasDerivAt_proj_snd (hasDerivAt_proj_snd hd)
    rw [radialODEFlowVec_apply, hmid] at h1
    rw [radialODEFlowVec_apply, hmid, hφsw] at h2
    exact h1.prodMk h2
  have hγ₂ : ∀ r : ℝ, HasDerivAt γ₂ (v (γ₂ r)) r := fun r ↦ by
    have hd := (ODE.hasDerivAt_globalSolution (radialODEFlowVec F φ) hLip
      (xStar, w, yStar) (s * r)).scomp r ((hasDerivAt_id r).const_mul s)
    have hmid := radialODEFlow_snd_fst hLip xStar w yStar (s * r)
    have h1 := hasDerivAt_proj_fst hd
    have h2 := hasDerivAt_proj_snd (hasDerivAt_proj_snd hd)
    have hmul : s * ⟪F ((σ_w (s * r)).1, (σ_w (s * r)).2.2), φ w⟫ =
        ⟪F ((σ_w (s * r)).1, (σ_w (s * r)).2.2), s • w⟫ := by rw [hφw, ← inner_smul_right]
    rw [radialODEFlowVec_apply, hmid, mul_one] at h1 h2
    dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rw [hmul] at h2
    exact h1.prodMk h2
  have huniq := congrFun (ODE_solution_unique_univ (v := fun _ q ↦ v q)
    (s := fun _ ↦ univ) (t₀ := 0) (fun _ ↦ hvLip.lipschitzOnWith)
    (fun r ↦ ⟨hγ₁ r, trivial⟩) (fun r ↦ ⟨hγ₂ r, trivial⟩)
    (by simp [γ₁, γ₂, σ_sw, σ_w])) t
  have huniq2 := congrArg (Prod.snd : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) huniq
  simpa [γ₁, γ₂] using huniq2

private lemma gronwallBound_zero_mul (K a b t : ℝ) :
    gronwallBound 0 K (a * b) t = b * gronwallBound 0 K a t := by
  by_cases hK : K = 0 <;> simp [gronwallBound, hK] <;> ring

private lemma euclidean_eq_sum_smul_eVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, v i • eVec i := by
  ext j; simp [eVec_apply]

private lemma norm_fderiv_sub_toDual_le_of_radialIntegral {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    {F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {LF : ℝ≥0} (hu : ContDiff ℝ ∞ u) (hF : ContDiff ℝ ∞ F) (hFLip : LipschitzWith LF F)
    {B : Set (EuclideanSpace ℝ (Fin m))} (hB : IsOpen B)
    {xStar : EuclideanSpace ℝ (Fin m)} {R δ_nik : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ_nik)
    (hBx : ∀ x ∈ B, ‖x - xStar‖ ≤ R)
    (hinteg : ∀ x ∈ B, ∀ t ∈ Icc (0 : ℝ) 1,
      u (xStar + t • (x - xStar)) = u xStar +
        ∫ τ in (0 : ℝ)..t, ⟪F (xStar + τ • (x - xStar), u (xStar + τ • (x - xStar))),
          x - xStar⟫)
    (hnik : ∀ x ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin m,
      |nikliborcEntry F (xStar + t • (x - xStar), u (xStar + t • (x - xStar))) i j -
        nikliborcEntry F (xStar + t • (x - xStar), u (xStar + t • (x - xStar))) j i| ≤ δ_nik) :
    ∀ x ∈ B, ‖fderiv ℝ u x - toDual ℝ (EuclideanSpace ℝ (Fin m)) (F (x, u x))‖ ≤
      gronwallBound 0 ((LF : ℝ) * R) ((m : ℝ) ^ 2 * R * δ_nik) 1 := by
  intro x hx
  let z : EuclideanSpace ℝ (Fin m) := x - xStar
  have hzR : ‖z‖ ≤ R := hBx x hx
  have hu_diff : Differentiable ℝ u := hu.differentiable (by simp)
  have hF_diff : Differentiable ℝ F := hF.differentiable (by simp)
  have hrad : ∀ t ∈ Ico (0 : ℝ) 1,
      fderiv ℝ u (xStar + t • z) z = ⟪F (xStar + t • z, u (xStar + t • z)), z⟫ := fun t ht ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ xStar + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add xStar
    have hL : HasDerivWithinAt (fun s ↦ u (xStar + s • z))
        (fderiv ℝ u (xStar + t • z) z) (Ici t) t :=
      ((hu_diff _).hasFDerivAt.comp_hasDerivAt t hray).hasDerivWithinAt
    have hcont : Continuous fun τ : ℝ ↦ ⟪F (xStar + τ • z, u (xStar + τ • z)), z⟫ :=
      (hF.continuous.comp ((by fun_prop : Continuous fun τ : ℝ ↦ xStar + τ • z).prodMk
        (hu.continuous.comp (by fun_prop)))).inner continuous_const
    have hR' : HasDerivWithinAt
        (fun s ↦ u xStar + ∫ τ in (0 : ℝ)..s, ⟪F (xStar + τ • z, u (xStar + τ • z)), z⟫)
        ⟪F (xStar + t • z, u (xStar + t • z)), z⟫ (Ici t) t :=
      ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add _).hasDerivWithinAt
    have hev : (fun s ↦ u (xStar + s • z)) =ᶠ[𝓝[Ici t] t]
        (fun s ↦ u xStar + ∫ τ in (0 : ℝ)..s, ⟪F (xStar + τ • z, u (xStar + τ • z)), z⟫) :=
      eventually_of_mem (Icc_mem_nhdsGE ht.2) fun s hs ↦ hinteg x hx s ⟨ht.1.trans hs.1, hs.2⟩
    exact (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t)
      (hL.congr_of_eventuallyEq hev.symm
        (by simpa only [z] using (hinteg x hx t (Ico_subset_Icc_self ht)).symm))
      hR'
  refine ContinuousLinearMap.opNorm_le_bound _ (gronwallBound_zero_nonneg
    (mul_nonneg LF.coe_nonneg hR) (mul_nonneg (mul_nonneg (sq_nonneg _) hR) hδ) zero_le_one)
    fun w ↦ ?_
  let P : ℝ × ℝ → EuclideanSpace ℝ (Fin m) := fun q ↦ xStar + q.2 • (z + q.1 • w)
  let G : ℝ × ℝ → ℝ := fun q ↦ ⟪F (P q, u (P q)), z + q.1 • w⟫
  have hP_cd : ContDiff ℝ ∞ P :=
    contDiff_const.add (contDiff_snd.smul (contDiff_const.add (contDiff_fst.smul contDiff_const)))
  have hG_cd : ContDiff ℝ ∞ G :=
    (hF.comp (hP_cd.prodMk (hu.comp hP_cd))).inner ℝ
      (contDiff_const.add (contDiff_fst.smul contDiff_const))
  let ψ : ℝ → ℝ := fun τ ↦
    ⟪fderiv ℝ F (xStar + τ • z, u (xStar + τ • z))
        (τ • w, τ • fderiv ℝ u (xStar + τ • z) w), z⟫ +
      ⟪F (xStar + τ • z, u (xStar + τ • z)), w⟫
  have hvar : ∀ t ∈ Icc (0 : ℝ) 1,
      t * fderiv ℝ u (xStar + t • z) w = ∫ τ in (0 : ℝ)..t, ψ τ := fun t ht ↦ by
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • w ∈ B :=
      (by fun_prop : ContinuousAt (fun s : ℝ ↦ x + s • w) 0).tendsto.eventually
        (by simpa using hB.mem_nhds hx)
    have hev : (fun s ↦ u (P (s, t))) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ u xStar + ∫ τ in (0 : ℝ)..t, G (s, τ)) := by
      filter_upwards [hnear] with s hsB
      simpa only [P, G, show z + s • w = (x + s • w) - xStar by simp only [z]; abel] using
        hinteg (x + s • w) hsB t ht
    have hdir : HasDerivAt (fun s : ℝ ↦ z + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hP_drv (τ : ℝ) : HasDerivAt (fun s ↦ P (s, τ)) (τ • w) 0 := by
      simpa [P] using (hdir.const_smul τ).const_add xStar
    have hu_drv (τ : ℝ) :
        HasDerivAt (fun s ↦ u (P (s, τ))) (τ • fderiv ℝ u (xStar + τ • z) w) 0 := by
      have hc := (hu_diff _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hP_drv τ)
      rw [show P (0, τ) = xStar + τ • z by simp [P]] at hc
      rw [map_smul] at hc
      exact hc
    have hL : HasDerivAt (fun s ↦ u (P (s, t))) (t * fderiv ℝ u (xStar + t • z) w) 0 := by
      simpa only [smul_eq_mul] using hu_drv t
    have hR' := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (x₀ := 0) (a := 0) (b := t)
      isOpen_univ (hG_cd.of_le (by simp)).contDiffOn (subset_univ _)).2.const_add (u xStar)
    rw [(hL.congr_of_eventuallyEq hev.symm).unique hR']
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hPτ : P (0, τ) = xStar + τ • z := by simp [P]
    have hG_diff : HasDerivAt (fun s ↦ G (s, τ)) (fderiv ℝ G (0, τ) (1, 0)) 0 :=
      ((hG_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) τ))
    have hF_τ : HasDerivAt (fun s ↦ F (P (s, τ), u (P (s, τ))))
        (fderiv ℝ F (xStar + τ • z, u (xStar + τ • z))
          (τ • w, τ • fderiv ℝ u (xStar + τ • z) w)) 0 := by
      have hc := (hF_diff _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hP_drv τ) (hu_drv τ))
      rwa [hPτ] at hc
    have hG_comp := hF_τ.inner ℝ hdir
    simp only [zero_smul, add_zero, hPτ] at hG_comp
    exact (hG_diff.unique hG_comp).trans (add_comm _ _)
  let D : ℝ → ℝ := fun t ↦ t * (fderiv ℝ u (xStar + t • z) w -
    ⟪F (xStar + t • z, u (xStar + t • z)), w⟫)
  have hray_cont : Continuous fun τ : ℝ ↦ xStar + τ • z := by fun_prop
  have hu_cd1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hgraph : Continuous fun τ : ℝ ↦ (xStar + τ • z, u (xStar + τ • z)) :=
    hray_cont.prodMk (hu.continuous.comp hray_cont)
  have hψ_cont : Continuous ψ :=
    ((((hF.continuous_fderiv (by simp)).comp hgraph).clm_apply
      ((continuous_id.smul continuous_const).prodMk
        (continuous_id.smul ((hu_cd1.comp hray_cont).clm_apply continuous_const)))).inner
      continuous_const).add ((hF.continuous.comp hgraph).inner continuous_const)
  have hD_cont : ContinuousOn D (Icc 0 1) :=
    (continuous_id.mul (((hu_cd1.comp hray_cont).clm_apply continuous_const).sub
      ((hF.continuous.comp hgraph).inner continuous_const))).continuousOn
  have hD_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt D
      (⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z)) (0, D t), z⟫ +
        t * (⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z))
            (w, ⟪F (xStar + t • z, u (xStar + t • z)), w⟫), z⟫ -
          ⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z))
            (z, ⟪F (xStar + t • z, u (xStar + t • z)), z⟫), w⟫)) (Ici t) t := fun t ht ↦ by
    have hI : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, ψ τ) (ψ t) (Ici t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable _ _)
        (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt).hasDerivWithinAt
    have hev : (fun s ↦ s * fderiv ℝ u (xStar + s • z) w) =ᶠ[𝓝[Ici t] t]
        (fun s ↦ ∫ τ in (0 : ℝ)..s, ψ τ) :=
      eventually_of_mem (Icc_mem_nhdsGE ht.2) fun s hs ↦ hvar s ⟨ht.1.trans hs.1, hs.2⟩
    have h1 := hI.congr_of_eventuallyEq hev (hvar t (Ico_subset_Icc_self ht))
    have hray : HasDerivAt (fun s : ℝ ↦ xStar + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add xStar
    have hu_ray : HasDerivAt (fun s ↦ u (xStar + s • z)) (fderiv ℝ u (xStar + t • z) z) t :=
      (hu_diff _).hasFDerivAt.comp_hasDerivAt t hray
    have hF_ray : HasDerivAt (fun s ↦ F (xStar + s • z, u (xStar + s • z)))
        (fderiv ℝ F (xStar + t • z, u (xStar + t • z)) (z, fderiv ℝ u (xStar + t • z) z)) t :=
      (hF_diff _).hasFDerivAt.comp_hasDerivAt t (hray.prodMk hu_ray)
    have h2 : HasDerivWithinAt (fun s ↦ s * ⟪F (xStar + s • z, u (xStar + s • z)), w⟫)
        (1 * ⟪F (xStar + t • z, u (xStar + t • z)), w⟫ +
          t * ⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z))
            (z, fderiv ℝ u (xStar + t • z) z), w⟫) (Ici t) t :=
      (((hasDerivAt_id t).mul (hF_ray.inner ℝ (hasDerivAt_const t w))).congr_deriv
        (by simp)).hasDerivWithinAt
    refine ((h1.sub h2).congr (fun s ↦ by simp [D, mul_sub])
      (by simp [D, mul_sub])).congr_deriv ?_
    have hsplit_arg : (t • w, t • fderiv ℝ u (xStar + t • z) w) =
        t • (w, ⟪F (xStar + t • z, u (xStar + t • z)), w⟫) + (0, D t) := by
      ext <;> simp [D, mul_sub]
    dsimp only [ψ]
    rw [hsplit_arg, map_add, map_smul, inner_add_left, real_inner_smul_left, hrad t ht]
    simp only [one_mul]; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z)) (0, D t), z⟫ +
        t * (⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z))
            (w, ⟪F (xStar + t • z, u (xStar + t • z)), w⟫), z⟫ -
          ⟪fderiv ℝ F (xStar + t • z, u (xStar + t • z))
            (z, ⟪F (xStar + t • z, u (xStar + t • z)), z⟫), w⟫)‖ ≤
      ((LF : ℝ) * R) * ‖D t‖ + ((m : ℝ) ^ 2 * R * δ_nik * ‖w‖) := fun t ht ↦ by
    let p : EuclideanSpace ℝ (Fin m) × ℝ := (xStar + t • z, u (xStar + t • z))
    let A := fderiv ℝ F p
    have hAnorm : ‖A‖ ≤ (LF : ℝ) := norm_fderiv_le_of_lipschitz ℝ hFLip
    have hterm1 : |⟪A (0, D t), z⟫| ≤ ((LF : ℝ) * R) * ‖D t‖ := by
      have h0D : ‖((0 : EuclideanSpace ℝ (Fin m)), D t)‖ = ‖D t‖ := by simp [Prod.norm_def]
      calc |⟪A (0, D t), z⟫| ≤ ‖A (0, D t)‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖((0 : EuclideanSpace ℝ (Fin m)), D t)‖) * ‖z‖ := by
            gcongr; exact A.le_opNorm _
        _ ≤ ((LF : ℝ) * ‖D t‖) * R := by rw [h0D]; gcongr
        _ = ((LF : ℝ) * R) * ‖D t‖ := by ring
    let B : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun a b ↦ ⟪A (a, ⟪F p, a⟫), b⟫
    have hB_eq (i j : Fin m) : B (eVec i) (eVec j) = nikliborcEntry F p j i := by
      have hsplit : (eVec i, ⟪F p, eVec i⟫) = (eVec i, (0 : ℝ)) +
          F p i • ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) := by ext <;> simp
      dsimp only [B]
      rw [hsplit, map_add, map_smul, inner_add_left, real_inner_smul_left, inner_eVec_right,
        inner_eVec_right, nikliborcEntry_def, mul_comm (F p i)]
    have hB_bilin (a b : EuclideanSpace ℝ (Fin m)) :
        B a b = ∑ i : Fin m, ∑ j : Fin m, a i * b j * B (eVec i) (eVec j) := by
      have harg : (a, ⟪F p, a⟫) = ∑ i : Fin m, a i • (eVec i, ⟪F p, eVec i⟫) := by
        apply Prod.ext
        · rw [Prod.fst_sum]
          conv_lhs => rw [euclidean_eq_sum_smul_eVec a]
          simp
        · rw [Prod.snd_sum]
          conv_lhs => rw [euclidean_eq_sum_smul_eVec a, inner_sum]
          simp [inner_smul_right]
      have h1 : B a b = ∑ i : Fin m, a i * B (eVec i) b := by
        dsimp only [B]
        rw [harg, map_sum, sum_inner]
        simp only [map_smul, real_inner_smul_left]
      have h2 (c : EuclideanSpace ℝ (Fin m)) : B c b = ∑ j : Fin m, b j * B c (eVec j) := by
        dsimp only [B]
        conv_lhs => rw [euclidean_eq_sum_smul_eVec b]
        rw [inner_sum]
        simp only [inner_smul_right]
      rw [h1]; simp_rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hB_exp : B w z - B z w = ∑ i : Fin m, ∑ j : Fin m,
        w i * z j * (nikliborcEntry F p j i - nikliborcEntry F p i j) := by
      rw [hB_bilin w z, hB_bilin z w]
      conv_lhs => rhs; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_sub_distrib, hB_eq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm2 : |t * (B w z - B z w)| ≤ (m : ℝ) ^ 2 * R * δ_nik * ‖w‖ := by
      have ht_abs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
      have hB_le : |B w z - B z w| ≤ (m : ℝ) ^ 2 * R * δ_nik * ‖w‖ := by
        rw [hB_exp]
        calc |∑ i : Fin m, ∑ j : Fin m,
              w i * z j * (nikliborcEntry F p j i - nikliborcEntry F p i j)|
            ≤ ∑ i : Fin m, ∑ j : Fin m,
                |w i * z j * (nikliborcEntry F p j i - nikliborcEntry F p i j)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖w‖ * R * δ_nik := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              have hwi : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i
              have hzj : |z j| ≤ R := (PiLp.norm_apply_le z j).trans hzR
              have hnik_ij := hnik x hx t (Ico_subset_Icc_self ht) j i
              gcongr
          _ = (m : ℝ) ^ 2 * R * δ_nik * ‖w‖ := by simp [sq]; ring
      rw [abs_mul]
      calc |t| * |B w z - B z w| ≤ 1 * ((m : ℝ) ^ 2 * R * δ_nik * ‖w‖) := by gcongr
        _ = (m : ℝ) ^ 2 * R * δ_nik * ‖w‖ := one_mul _
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hD_cont hD_deriv
    (by simp [D]) hbound 1 (right_mem_Icc.2 zero_le_one)
  have hD1 : ‖D 1‖ = |(fderiv ℝ u x - toDual ℝ (EuclideanSpace ℝ (Fin m)) (F (x, u x))) w| := by
    simp [D, z, toDual_apply_apply]
  rw [hD1, sub_zero, gronwallBound_zero_mul, mul_comm] at hgron
  simpa [Real.norm_eq_abs] using hgron

private lemma hasFDerivAt_local_of_forall_radialODE {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) (hint : IsNikliborcIntegrable U f)
    {V : Set (EuclideanSpace ℝ (Fin m))} (hVopen : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ}
    (hex : ∀ x ∈ V, ∃ γ : ℝ → ℝ, IsRadialODESolutionOnUnit U f xStar x yStar γ)
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu_def : ∀ x (hx : x ∈ V), u x = (Classical.choose (hex x hx)) 1)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ V) :
    ∃ r₀ > 0, ball x₀ r₀ ⊆ V ∧
      ∀ x ∈ ball x₀ r₀, HasFDerivAt u
        (toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))) x := by
  let γ₀ := Classical.choose (hex x₀ hx₀)
  have hγ₀ := Classical.choose_spec (hex x₀ hx₀)
  let K₀ : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    (fun t : ℝ ↦ ((1 - t) • xStar + t • x₀, γ₀ t)) '' Icc 0 1
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • xStar + t • x₀).continuousOn.prodMk hγ₀.1)
  have hK₀_sub : K₀ ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hγ₀.2.2.1 t ht
  obtain ⟨W₀, L, C, fApprox, hW₀_open, hK₀_W₀, hW₀_cl, hC_nn, hfApprox⟩ :=
    exists_smooth_approx_of_isNikliborcIntegrable hU hf hint hK₀_comp hK₀_sub
  obtain ⟨χ, hχ_cd, hχ_range, hχ_int, hχ_cpt, hχ_tsupp⟩ :=
    hK₀_comp.exists_contDiff_cutoff hW₀_open hK₀_W₀
  let W_in : Set (EuclideanSpace ℝ (Fin m) × ℝ) := interior (χ ⁻¹' {1})
  have hW_in_open : IsOpen W_in := isOpen_interior
  have hχ_one_Win : ∀ p ∈ W_in, χ p = 1 := fun _ hp ↦ interior_subset hp
  have hW_in_sub : W_in ⊆ W₀ := fun p hp ↦ hχ_tsupp <| subset_tsupport χ <| by
    simp [hχ_one_Win p hp]
  have hχ_mem (p) : χ p ∈ Icc (0 : ℝ) 1 := hχ_range (mem_range_self p)
  obtain ⟨Lχ, hχ_lip⟩ := hχ_cd.lipschitzWith_of_hasCompactSupport hχ_cpt (by simp)
  have htsupp_U : tsupport χ ⊆ U := hχ_tsupp.trans (subset_closure.trans hW₀_cl)
  obtain ⟨Lf, hfLip_ts⟩ := (hf.mono htsupp_U).exists_lipschitzOnWith_of_compact hχ_cpt
  obtain ⟨Bf₀, hBf₀⟩ := hχ_cpt.exists_bound_of_continuousOn ((hf.continuousOn.mono htsupp_U).norm)
  let Bf : ℝ := max Bf₀ 0
  have hf_bound_ts : ∀ p ∈ tsupport χ, ‖f p‖ ≤ Bf := fun p hp ↦ by
    have h1 : ‖f p‖ ≤ Bf₀ := by simpa only [Real.norm_eq_abs, abs_norm] using hBf₀ p hp
    exact h1.trans (le_max_left _ _)
  let Bg : ℝ := Bf + C
  have hBg_nn : 0 ≤ Bg := add_nonneg (le_max_right _ _) hC_nn
  let Lg : ℝ≥0 := max Lf L
  let Lcut : ℝ≥0 := Lg + Lχ * Bg.toNNReal
  let fCut₀ : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) := fun p ↦ χ p • f p
  let fCut : ℝ → EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun ε p ↦ χ p • fApprox ε p
  obtain ⟨hfCut₀_lip, hfCut₀_bound⟩ := cutoff_smul_bounds hχ_lip hχ_mem subset_rfl
    (hfLip_ts.weaken (le_max_left Lf L))
    (fun p hp ↦ (hf_bound_ts p hp).trans (le_add_of_nonneg_right hC_nn)) hBg_nn
  have hfCut_bounds : ∀ ε ∈ Ioo (0 : ℝ) 1,
      LipschitzWith Lcut (fCut ε) ∧ ∀ p, ‖fCut ε p‖ ≤ Bg := fun ε hε ↦ by
    have hε_data := hfApprox ε hε
    refine cutoff_smul_bounds hχ_lip hχ_mem subset_rfl
      ((hε_data.2.1.mono hχ_tsupp).weaken (le_max_right Lf L)) (fun p hp ↦ ?_) hBg_nn
    calc ‖fApprox ε p‖ = ‖(fApprox ε p - f p) + f p‖ := by simp
      _ ≤ ‖fApprox ε p - f p‖ + ‖f p‖ := norm_add_le _ _
      _ ≤ C * ε + Bf := add_le_add (hε_data.2.2.1 p (hχ_tsupp hp)) (hf_bound_ts p hp)
      _ ≤ C * 1 + Bf := by gcongr; exact hε.2.le
      _ = Bg := by ring
  let Rv : ℝ := ‖x₀ - xStar‖ + 2
  have hRv_pos : 0 < Rv := by positivity
  obtain ⟨φ, Lφ, Bφ, hφ_cd, hBφ_nn, hφ_lip, hφ_bound, hφ_eq⟩ := exists_id_cutoff (m := m) Rv
  let LG : ℝ≥0 := max 1 (Bg.toNNReal * Lφ + Bφ.toNNReal * Lcut)
  let G₀ := radialODEFlowVec fCut₀ φ
  have hG₀_lip : LipschitzWith LG G₀ :=
    lipschitzWith_radialODEFlowVec hfCut₀_lip hfCut₀_bound hBg_nn hφ_lip hφ_bound hBφ_nn
  let G := fun ε ↦ radialODEFlowVec (fCut ε) φ
  have hG_lip : ∀ ε ∈ Ioo (0 : ℝ) 1, LipschitzWith LG (G ε) := fun ε hε ↦
    lipschitzWith_radialODEFlowVec (hfCut_bounds ε hε).1 (hfCut_bounds ε hε).2 hBg_nn
      hφ_lip hφ_bound hBφ_nn
  let flow₀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :=
    ODE.globalSolution G₀ hG₀_lip (xStar, x - xStar, yStar) t
  have hflow₀_x₀ : ∀ t ∈ Icc (0 : ℝ) 1, (flow₀ x₀ t).2.2 = γ₀ t := fun t ht ↦ by
    let η₀ : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ :=
      fun s ↦ ((1 - s) • xStar + s • x₀, x₀ - xStar, γ₀ s)
    have hη₀_cont : ContinuousOn η₀ (Icc 0 1) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) • xStar + s • x₀).continuousOn).prodMk
        (continuousOn_const.prodMk hγ₀.1)
    have hη₀_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt η₀ (G₀ (η₀ s)) (Ici s) s := by
      intro s hs
      have hray : HasDerivAt (fun r : ℝ ↦ (1 - r) • xStar + r • x₀) (x₀ - xStar) s := by
        have h1 := ((hasDerivAt_id s).const_sub 1).smul_const xStar
        have h2 := (hasDerivAt_id s).smul_const x₀
        exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
      have hχ1 : χ ((1 - s) • xStar + s • x₀, γ₀ s) = 1 :=
        hχ_one_Win _ (hχ_int ⟨s, Ico_subset_Icc_self hs, rfl⟩)
      have hφ1 : φ (x₀ - xStar) = x₀ - xStar :=
        hφ_eq _ (mem_closedBall_zero_iff.2 (by linarith [hRv_pos]))
      have hG0_val : G₀ (η₀ s) =
          (x₀ - xStar, 0, ⟪f ((1 - s) • xStar + s • x₀, γ₀ s), x₀ - xStar⟫) := by
        simp only [G₀, η₀, radialODEFlowVec_apply, fCut₀, hχ1, hφ1, one_smul]
      rw [hG0_val]
      exact hray.hasDerivWithinAt.prodMk
        ((hasDerivAt_const s (x₀ - xStar)).hasDerivWithinAt.prodMk (hγ₀.2.2.2 s hs))
    have hγ₀_init : γ₀ 0 = yStar := hγ₀.2.1
    exact congrArg (fun p ↦ p.2.2) (ODE_solution_unique (v := fun _ q ↦ G₀ q) (fun _ ↦ hG₀_lip)
      (ODE.continuous_globalSolution_apply G₀ hG₀_lip (xStar, x₀ - xStar, yStar)).continuousOn
      (fun s _ ↦ (ODE.hasDerivAt_globalSolution G₀ hG₀_lip
        (xStar, x₀ - xStar, yStar) s).hasDerivWithinAt)
      hη₀_cont hη₀_deriv (by ext <;> simp [η₀, hγ₀_init]) ht)
  have hflow₀_cont : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      ((1 - p.2) • xStar + p.2 • p.1, (flow₀ p.1 p.2).2.2) := by
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (1 - p.2) • xStar + p.2 • p.1 := by fun_prop
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (p.2, (xStar, p.1 - xStar, yStar)) := by fun_prop
    exact h1.prodMk (continuous_snd.comp (continuous_snd.comp
      ((ODE.continuous_globalSolution G₀ hG₀_lip).comp h2)))
  have hnear_x₀ : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t) • xStar + t • x, (flow₀ x t).2.2) ∈ W_in := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have hmem : ((1 - t) • xStar + t • x₀, (flow₀ x₀ t).2.2) ∈ W_in := by
      rw [hflow₀_x₀ t ht]; exact hχ_int ⟨t, ht, rfl⟩
    exact (hflow₀_cont.continuousAt (x := (x₀, t))).eventually (hW_in_open.mem_nhds hmem)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_mem⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hnear_x₀ (hVopen.mem_nhds hx₀))
  let r₀ : ℝ := min 1 (ρ₀ / 2)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (half_pos hρ₀_pos)
  have hclosed_sub : closedBall x₀ r₀ ⊆ ball x₀ ρ₀ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hρ₀_pos))
  have hclosed_V : closedBall x₀ r₀ ⊆ V := fun x hx ↦ (hρ₀_mem (hclosed_sub hx)).2
  have hnorm_rv : ∀ y ∈ closedBall x₀ r₀, ‖y - xStar‖ ≤ Rv := fun y hy ↦ by
    have hy1 : ‖y - x₀‖ ≤ 1 := by
      simpa [dist_eq_norm] using closedBall_subset_closedBall (min_le_left _ _) hy
    calc ‖y - xStar‖ ≤ ‖y - x₀‖ + ‖x₀ - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Rv := by linarith [hRv_pos]
  let K_flow : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ ((1 - p.2) • xStar + p.2 • p.1, (flow₀ p.1 p.2).2.2)) ''
      (closedBall x₀ r₀ ×ˢ Icc 0 1)
  have hK_flow_comp : IsCompact K_flow :=
    ((isCompact_closedBall x₀ r₀).prod isCompact_Icc).image_of_continuousOn hflow₀_cont.continuousOn
  have hK_flow_sub : K_flow ⊆ W_in := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact (hρ₀_mem (hclosed_sub hx)).1 t ht
  obtain ⟨r_pad, hr_pad_pos, hr_pad_sub⟩ :=
    hK_flow_comp.exists_thickening_subset_open hW_in_open hK_flow_sub
  have hflow₀_eq_u : ∀ x ∈ closedBall x₀ r₀, (flow₀ x 1).2.2 = u x := fun x hx ↦ by
    have hxV : x ∈ V := hclosed_V hx
    have hsol : IsRadialODESolutionOnUnit U f xStar x yStar (fun t ↦ (flow₀ x t).2.2) := by
      refine ⟨?_, by simp [flow₀], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (continuous_snd.comp (continuous_snd.comp
          (ODE.continuous_globalSolution_apply G₀ hG₀_lip (xStar, x - xStar, yStar)))).continuousOn
      · exact hW₀_cl (subset_closure (hW_in_sub (hK_flow_sub ⟨(x, t), ⟨hx, ht⟩, rfl⟩)))
      · have hχ1 := hχ_one_Win _ (hK_flow_sub ⟨(x, t), ⟨hx, Ico_subset_Icc_self ht⟩, rfl⟩)
        have hφ1 := hφ_eq _ (mem_closedBall_zero_iff.2 (hnorm_rv x hx))
        have hfst : (flow₀ x t).1 = (1 - t) • xStar + t • x := by
          simpa [flow₀, ray_eq_add_smul] using radialODEFlow_fst hG₀_lip xStar (x - xStar) yStar t
        have hmid : (flow₀ x t).2.1 = x - xStar :=
          radialODEFlow_snd_fst hG₀_lip xStar (x - xStar) yStar t
        have hd := hasDerivAt_proj_snd (hasDerivAt_proj_snd
          (ODE.hasDerivAt_globalSolution G₀ hG₀_lip (xStar, x - xStar, yStar) t))
        change HasDerivAt (fun s ↦ (flow₀ x s).2.2) (G₀ (flow₀ x t)).2.2 t at hd
        dsimp only [G₀] at hd
        rw [radialODEFlowVec_apply, hfst, hmid, hφ1] at hd
        simp only [fCut₀, hχ1, one_smul] at hd
        exact hd.hasDerivWithinAt
    have heq := eqOn_Icc_of_isRadialODESolutionOnUnit hU hf hsol
      (Classical.choose_spec (hex x hxV)) (right_mem_Icc.2 zero_le_one)
    rwa [hu_def x hxV]
  let M₁ : ℝ := gronwallBound 0 (LG : ℝ) (C * Bφ) 1
  have hM₁_nn : 0 ≤ M₁ :=
    gronwallBound_zero_nonneg LG.coe_nonneg (mul_nonneg hC_nn hBφ_nn) zero_le_one
  let ε₁ : ℝ := min 1 (r_pad / (M₁ + 1))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hr_pad_pos (by positivity))
  let M₂ : ℝ := gronwallBound 0 ((Lcut : ℝ) * Rv) ((m : ℝ) ^ 2 * Rv * C) 1
  have hM₂_nn : 0 ≤ M₂ := gronwallBound_zero_nonneg (mul_nonneg Lcut.coe_nonneg hRv_pos.le)
    (mul_nonneg (mul_nonneg (sq_nonneg _) hRv_pos.le) hC_nn) zero_le_one
  refine ⟨r₀, hr₀_pos, ball_subset_closedBall.trans hclosed_V, ?_⟩
  let εseq : ℕ → ℝ := fun k ↦ (ε₁ / 2) / ((k : ℝ) + 1)
  have hεseq_mem : ∀ k : ℕ, εseq k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    refine ⟨div_pos (half_pos hε₁_pos) (by positivity), ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc εseq k ≤ ε₁ / 2 := div_le_self (half_pos hε₁_pos).le hk1
      _ < ε₁ := half_lt_self hε₁_pos
      _ ≤ 1 := min_le_left _ _
  have hεseq_lt : ∀ k : ℕ, M₁ * εseq k < r_pad := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlt : εseq k < r_pad / (M₁ + 1) :=
      ((div_le_self (half_pos hε₁_pos).le hk1).trans_lt (half_lt_self hε₁_pos)).trans_le
        (min_le_right _ _)
    calc M₁ * εseq k < (M₁ + 1) * εseq k :=
          mul_lt_mul_of_pos_right (lt_add_one M₁) (hεseq_mem k).1
      _ < (M₁ + 1) * (r_pad / (M₁ + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = r_pad := mul_div_cancel₀ _ (by positivity)
  let flow (k : ℕ) (w : EuclideanSpace ℝ (Fin m)) (t : ℝ) :=
    ODE.globalSolution (G (εseq k)) (hG_lip (εseq k) (hεseq_mem k)) (xStar, w, yStar) t
  let uApp (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := (flow k (x - xStar) 1).2.2
  have huApp_cd : ∀ k : ℕ, ContDiff ℝ ∞ (uApp k) := fun k ↦ by
    have hfCut_cd : ContDiff ℝ ∞ (fCut (εseq k)) :=
      hχ_cd.smul ((hfApprox (εseq k) (hεseq_mem k)).1)
    have hGcd : ContDiff ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) (G (εseq k)) := by
      simpa using contDiff_radialODEFlowVec hfCut_cd hφ_cd
    have hsol_cd := ODE.contDiff_globalSolution_apply (G (εseq k))
      (hG_lip (εseq k) (hεseq_mem k)) (n := ⊤) hGcd 1
    have hcomp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦
        (xStar, x - xStar, yStar)) :=
      contDiff_const.prodMk ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
    exact contDiff_snd.snd.comp (hsol_cd.comp hcomp)
  have hdist_flow : ∀ k : ℕ, ∀ x ∈ closedBall x₀ r₀, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (flow k (x - xStar) t) (flow₀ x t) ≤ M₁ * εseq k := fun k x _ t ht ↦ by
    have happrox : ∀ s, dist (G (εseq k) s) (G₀ s) ≤ (C * Bφ) * εseq k := fun s ↦ by
      simp only [G, G₀, radialODEFlowVec_apply]
      rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
        max_eq_right dist_nonneg, Real.dist_eq, ← inner_sub_left]
      have hcut_diff : ‖fCut (εseq k) (s.1, s.2.2) - fCut₀ (s.1, s.2.2)‖ ≤ C * εseq k := by
        by_cases hs : (s.1, s.2.2) ∈ tsupport χ
        · have hχs : |χ (s.1, s.2.2)| ≤ 1 :=
            abs_le.2 ⟨by linarith [(hχ_mem (s.1, s.2.2)).1], (hχ_mem (s.1, s.2.2)).2⟩
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          calc |χ (s.1, s.2.2)| * ‖fApprox (εseq k) (s.1, s.2.2) - f (s.1, s.2.2)‖
              ≤ 1 * (C * εseq k) := by
                gcongr; exact (hfApprox (εseq k) (hεseq_mem k)).2.2.1 _ (hχ_tsupp hs)
            _ = C * εseq k := one_mul _
        · simp only [fCut, fCut₀, image_eq_zero_of_notMem_tsupport hs, zero_smul, sub_self,
            norm_zero]
          positivity
      calc |⟪fCut (εseq k) (s.1, s.2.2) - fCut₀ (s.1, s.2.2), φ s.2.1⟫|
          ≤ ‖fCut (εseq k) (s.1, s.2.2) - fCut₀ (s.1, s.2.2)‖ * ‖φ s.2.1‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (C * εseq k) * Bφ := by gcongr; exact hφ_bound _
        _ = (C * Bφ) * εseq k := by ring
    have hgr := dist_le_of_approx_trajectories_ODE (v := fun _ q ↦ G₀ q) (K := LG)
      (a := 0) (b := 1) (f := flow k (x - xStar)) (g := flow₀ x)
      (f' := fun r ↦ G (εseq k) (flow k (x - xStar) r)) (g' := fun r ↦ G₀ (flow₀ x r))
      (εf := (C * Bφ) * εseq k) (εg := 0) (δ := 0) (fun _ ↦ hG₀_lip)
      (ODE.continuous_globalSolution_apply (G (εseq k)) (hG_lip (εseq k) (hεseq_mem k))
        (xStar, x - xStar, yStar)).continuousOn
      (fun r _ ↦ (ODE.hasDerivAt_globalSolution (G (εseq k))
        (hG_lip (εseq k) (hεseq_mem k)) (xStar, x - xStar, yStar) r).hasDerivWithinAt)
      (fun r _ ↦ happrox _)
      (ODE.continuous_globalSolution_apply G₀ hG₀_lip (xStar, x - xStar, yStar)).continuousOn
      (fun r _ ↦ (ODE.hasDerivAt_globalSolution G₀ hG₀_lip
        (xStar, x - xStar, yStar) r).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (by simp [flow, flow₀]) t ht
    rw [add_zero, sub_zero, gronwallBound_zero_mul] at hgr
    calc dist (flow k (x - xStar) t) (flow₀ x t)
        ≤ εseq k * gronwallBound 0 (LG : ℝ) (C * Bφ) t := hgr
      _ ≤ εseq k * M₁ := mul_le_mul_of_nonneg_left
          (gronwallBound_mono le_rfl (mul_nonneg hC_nn hBφ_nn) LG.coe_nonneg ht.2)
          (hεseq_mem k).1.le
      _ = M₁ * εseq k := mul_comm _ _
  have huApp_diff : ∀ k : ℕ, ∀ x ∈ closedBall x₀ r₀, |uApp k x - u x| ≤ M₁ * εseq k :=
    fun k x hx ↦ by
      have hd2 : |(flow k (x - xStar) 1).2.2 - (flow₀ x 1).2.2| ≤
          dist (flow k (x - xStar) 1) (flow₀ x 1) :=
        Real.dist_eq .. ▸ (dist_snd_le _ _).trans (dist_snd_le _ _)
      rw [← hflow₀_eq_u x hx]
      exact hd2.trans (hdist_flow k x hx 1 (right_mem_Icc.2 zero_le_one))
  have hflow_eq : ∀ k : ℕ, ∀ y ∈ closedBall x₀ r₀, ∀ s ∈ Icc (0 : ℝ) 1,
      uApp k (xStar + s • (y - xStar)) = (flow k (y - xStar) s).2.2 := by
    intro k y hy s hs
    have hwy := hnorm_rv y hy
    have hφsw : φ (s • (y - xStar)) = s • (y - xStar) := by
      refine hφ_eq _ (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hwy
    simpa [uApp, flow, mul_one] using radialODEFlow_rescaling (hfCut_bounds (εseq k)
      (hεseq_mem k)).1 (hG_lip (εseq k) (hεseq_mem k)) xStar (y - xStar) yStar s 1
      (hφ_eq _ (mem_closedBall_zero_iff.2 hwy)) hφsw
  have hball_win : ∀ k : ℕ, ∀ x ∈ ball x₀ r₀, ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t) • xStar + t • x, uApp k ((1 - t) • xStar + t • x)) ∈ W_in := by
    intro k x hx t ht
    have hxc := ball_subset_closedBall hx
    rw [ray_eq_add_smul, hflow_eq k x hxc t ht, ← ray_eq_add_smul]
    refine hr_pad_sub (mem_thickening_iff.2 ⟨_, ⟨(x, t), ⟨hxc, ht⟩, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have hd2 : |(flow k (x - xStar) t).2.2 - (flow₀ x t).2.2| ≤
        dist (flow k (x - xStar) t) (flow₀ x t) :=
      Real.dist_eq .. ▸ (dist_snd_le _ _).trans (dist_snd_le _ _)
    exact (hd2.trans (hdist_flow k x hxc t ht)).trans_lt (hεseq_lt k)
  have hderiv_unif : ∀ k : ℕ, ∀ x ∈ ball x₀ r₀,
      ‖fderiv ℝ (uApp k) x - toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))‖ ≤
        (M₂ + C + (Lcut : ℝ) * M₁) * εseq k := by
    intro k x hx
    have hnik_bound := norm_fderiv_sub_toDual_le_of_radialIntegral (u := uApp k)
      (F := fCut (εseq k)) (huApp_cd k) (hχ_cd.smul (hfApprox (εseq k) (hεseq_mem k)).1)
      (hfCut_bounds (εseq k) (hεseq_mem k)).1 isOpen_ball (xStar := xStar) (R := Rv)
      (δ_nik := C * εseq k) hRv_pos.le (mul_nonneg hC_nn (hεseq_mem k).1.le)
      (fun y hy ↦ hnorm_rv y (ball_subset_closedBall hy))
      (fun y hy t ht ↦ by
        have hyc := ball_subset_closedBall hy
        have hφw := hφ_eq _ (mem_closedBall_zero_iff.2 (hnorm_rv y hyc))
        have hderiv_seg : ∀ τ ∈ Ioo (0 : ℝ) t,
            HasDerivAt (fun r ↦ (flow k (y - xStar) r).2.2)
              ⟪fCut (εseq k) (xStar + τ • (y - xStar), uApp k (xStar + τ • (y - xStar))),
                y - xStar⟫ τ := fun τ hτ ↦ by
          have hd := hasDerivAt_proj_snd (hasDerivAt_proj_snd
            (ODE.hasDerivAt_globalSolution (G (εseq k))
              (hG_lip (εseq k) (hεseq_mem k)) (xStar, y - xStar, yStar) τ))
          change HasDerivAt (fun r ↦ (flow k (y - xStar) r).2.2)
            (G (εseq k) (flow k (y - xStar) τ)).2.2 τ at hd
          have hfst : (flow k (y - xStar) τ).1 = xStar + τ • (y - xStar) :=
            radialODEFlow_fst (hG_lip (εseq k) (hεseq_mem k)) xStar (y - xStar) yStar τ
          have hmid : (flow k (y - xStar) τ).2.1 = y - xStar :=
            radialODEFlow_snd_fst (hG_lip (εseq k) (hεseq_mem k)) xStar (y - xStar) yStar τ
          have hval := hflow_eq k y hyc τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
          dsimp only [G] at hd
          rw [radialODEFlowVec_apply, hfst, hmid, hφw, ← hval] at hd
          exact hd
        have hint_cont : ContinuousOn (fun τ : ℝ ↦
            ⟪fCut (εseq k) (xStar + τ • (y - xStar), uApp k (xStar + τ • (y - xStar))),
              y - xStar⟫) (Icc 0 t) :=
          (((hχ_cd.smul (hfApprox (εseq k) (hεseq_mem k)).1).continuous.comp
            ((by fun_prop : Continuous fun τ : ℝ ↦ xStar + τ • (y - xStar)).prodMk
              ((huApp_cd k).continuous.comp (by fun_prop)))).inner continuous_const).continuousOn
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (continuous_snd.comp (continuous_snd.comp (ODE.continuous_globalSolution_apply
            (G (εseq k)) (hG_lip (εseq k) (hεseq_mem k))
            (xStar, y - xStar, yStar)))).continuousOn
          hderiv_seg ((hint_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)
        have hflow_0 : (flow k (y - xStar) 0).2.2 = yStar := by simp [flow]
        have h0' : uApp k xStar = yStar := by
          have h0eq := hflow_eq k y hyc 0 (left_mem_Icc.2 zero_le_one)
          simpa [hflow_0] using h0eq
        have hflow_t : uApp k (xStar + t • (y - xStar)) = (flow k (y - xStar) t).2.2 :=
          hflow_eq k y hyc t ht
        change _ = (flow k (y - xStar) t).2.2 - (flow k (y - xStar) 0).2.2 at hFTC
        linarith [hFTC, hflow_0, h0', hflow_t])
      (fun y hy t ht i j ↦ by
        let p : EuclideanSpace ℝ (Fin m) × ℝ :=
          (xStar + t • (y - xStar), uApp k (xStar + t • (y - xStar)))
        have hp_in : p ∈ W_in := by
          simp only [p, ← ray_eq_add_smul]; exact hball_win k y hy t ht
        have hev : fCut (εseq k) =ᶠ[𝓝 p] fApprox (εseq k) := by
          filter_upwards [hW_in_open.mem_nhds hp_in] with q hq
          simp [fCut, hχ_one_Win q hq]
        have hnik_eq (a b : Fin m) :
            nikliborcEntry (fCut (εseq k)) p a b = nikliborcEntry (fApprox (εseq k)) p a b := by
          simp only [nikliborcEntry_def, hev.fderiv_eq, hev.self_of_nhds]
        rw [hnik_eq i j, hnik_eq j i]
        exact (hfApprox (εseq k) (hεseq_mem k)).2.2.2 p (hW_in_sub hp_in) i j)
      x hx
    have hx_in : (x, uApp k x) ∈ W_in := by
      simpa using hball_win k x hx 1 (right_mem_Icc.2 zero_le_one)
    have h1 : ‖fderiv ℝ (uApp k) x - toDual ℝ (EuclideanSpace ℝ (Fin m))
        (fApprox (εseq k) (x, uApp k x))‖ ≤ M₂ * εseq k := by
      have hmul_assoc : (m : ℝ) ^ 2 * Rv * (C * εseq k) = ((m : ℝ) ^ 2 * Rv * C) * εseq k := by
        ring
      rw [hmul_assoc, gronwallBound_zero_mul, mul_comm (εseq k),
        show fCut (εseq k) (x, uApp k x) = fApprox (εseq k) (x, uApp k x) by
          simp [fCut, hχ_one_Win _ hx_in]] at hnik_bound
      exact hnik_bound
    have h2 : ‖toDual ℝ (EuclideanSpace ℝ (Fin m)) (fApprox (εseq k) (x, uApp k x)) -
        toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, uApp k x))‖ ≤ C * εseq k := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact (hfApprox (εseq k) (hεseq_mem k)).2.2.1 _ (hW_in_sub hx_in)
    have hx_u_in : (x, u x) ∈ W_in := by
      have hc := ball_subset_closedBall hx
      simpa [hflow₀_eq_u x hc] using hK_flow_sub ⟨(x, 1), ⟨hc, right_mem_Icc.2 zero_le_one⟩, rfl⟩
    have h3 : ‖toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, uApp k x)) -
        toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))‖ ≤ (Lcut : ℝ) * (M₁ * εseq k) := by
      rw [← map_sub, LinearIsometryEquiv.norm_map,
        show f (x, uApp k x) = fCut₀ (x, uApp k x) by simp [fCut₀, hχ_one_Win _ hx_in],
        show f (x, u x) = fCut₀ (x, u x) by simp [fCut₀, hχ_one_Win _ hx_u_in], ← dist_eq_norm]
      refine (hfCut₀_lip.dist_le_mul (x, uApp k x) (x, u x)).trans ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      gcongr; exact huApp_diff k x (ball_subset_closedBall hx)
    calc ‖fderiv ℝ (uApp k) x - toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))‖
        ≤ ‖fderiv ℝ (uApp k) x -
            toDual ℝ (EuclideanSpace ℝ (Fin m)) (fApprox (εseq k) (x, uApp k x))‖ +
          ‖toDual ℝ (EuclideanSpace ℝ (Fin m)) (fApprox (εseq k) (x, uApp k x)) -
            toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))‖ :=
          norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (uApp k) x)
            (toDual ℝ (EuclideanSpace ℝ (Fin m)) (fApprox (εseq k) (x, uApp k x)))
            (toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x)))
      _ ≤ ‖fderiv ℝ (uApp k) x -
            toDual ℝ (EuclideanSpace ℝ (Fin m)) (fApprox (εseq k) (x, uApp k x))‖ +
          (‖toDual ℝ (EuclideanSpace ℝ (Fin m)) (fApprox (εseq k) (x, uApp k x)) -
            toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, uApp k x))‖ +
          ‖toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, uApp k x)) -
            toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))‖) := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M₂ * εseq k + (C * εseq k + (Lcut : ℝ) * (M₁ * εseq k)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = (M₂ + C + (Lcut : ℝ) * M₁) * εseq k := by ring
  have hε_lim : Tendsto εseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_pt : ∀ x ∈ ball x₀ r₀, Tendsto (fun k ↦ uApp k x) atTop (𝓝 (u x)) := fun x hx ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using huApp_diff k x (ball_subset_closedBall hx)) ?_)
    simpa using tendsto_const_nhds.mul hε_lim
  have hderiv_lim : TendstoUniformlyOn (fun k x ↦ fderiv ℝ (uApp k) x)
      (fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x))) atTop (ball x₀ r₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hconst_lim : Tendsto (fun k ↦ (M₂ + C + (Lcut : ℝ) * M₁) * εseq k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hε_lim
    filter_upwards [(Metric.tendsto_nhds.1 hconst_lim) δ hδ] with k hk x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    rw [dist_eq_norm, norm_sub_rev]
    exact (hderiv_unif k x hx).trans_lt hk
  exact fun x hx ↦ hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hderiv_lim
    (fun k y _ ↦ ((huApp_cd k).differentiable (by simp) y).hasFDerivAt) hu_pt hx

/-- **Backward direction of Lemma 2 (`\label{KEY}`, `LI4.tex` lines 233-243):** if `f` is locally
Lipschitz and Nikliborc-integrable on an open set `U`, `V` is open and star-convex centered at
`x*`, and the radial ODE has a solution on `[0, 1]` for every `x ∈ V`, then there exists a `C^1`
solution `u` to `∇ u(x) = f(x, u(x))`, `u(x*) = y*` on `V`. -/
theorem isNikliborcPDESolution_of_forall_exists_isRadialODESolutionOnUnit {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) (hint : IsNikliborcIntegrable U f)
    {V : Set (EuclideanSpace ℝ (Fin m))} (hVopen : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin m)} (hVstar : StarConvex ℝ xStar V) {yStar : ℝ}
    (hex : ∀ x ∈ V, ∃ γ : ℝ → ℝ, IsRadialODESolutionOnUnit U f xStar x yStar γ) :
    ∃ u : EuclideanSpace ℝ (Fin m) → ℝ, IsNikliborcPDESolution U f V xStar yStar u := by
  classical
  by_cases hVne : V.Nonempty
  · by_cases hm : m = 0
    · subst hm
      refine ⟨fun _ ↦ yStar, contDiff_const.contDiffOn, rfl, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
      · obtain ⟨γ, hγ⟩ := hex x hx
        have hx_eq : x = xStar := by ext i; exact Fin.elim0 i
        simpa [hx_eq, hγ.2.1] using hγ.2.2.1 0 (left_mem_Icc.2 zero_le_one)
      · ext i; exact Fin.elim0 i
    · let u : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun x ↦ if hx : x ∈ V then (Classical.choose (hex x hx)) 1 else yStar
      have hu_def : ∀ x (hx : x ∈ V), u x = (Classical.choose (hex x hx)) 1 :=
        fun x hx ↦ dite_eq_left hx
      have hxStarV : xStar ∈ V := by
        obtain ⟨x₁, hx₁⟩ := hVne
        simpa using hVstar hx₁ zero_le_one le_rfl (add_zero 1)
      have hu_xStar : u xStar = yStar := by
        have hγStar := Classical.choose_spec (hex xStar hxStarV)
        have hconst : IsRadialODESolutionOnUnit U f xStar xStar yStar (fun _ ↦ yStar) := by
          refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
          · have hray : (1 - t) • xStar + t • xStar = xStar := by
              rw [← add_smul, sub_add_cancel, one_smul]
            simpa [hray, hγStar.2.1] using hγStar.2.2.1 0 (left_mem_Icc.2 zero_le_one)
          · simpa using (hasDerivAt_const t yStar).hasDerivWithinAt (s := Ici t)
        rw [hu_def xStar hxStarV]
        exact eqOn_Icc_of_isRadialODESolutionOnUnit hU hf hγStar hconst
          (right_mem_Icc.2 zero_le_one)
      have hu_mem : ∀ x ∈ V, (x, u x) ∈ U := fun x hx ↦ by
        simpa [hu_def x hx] using (Classical.choose_spec (hex x hx)).2.2.1 1
          (right_mem_Icc.2 zero_le_one)
      choose r hr_pos _ hfd using fun x₀ hx₀ ↦
        hasFDerivAt_local_of_forall_radialODE hU hf hint hVopen hex hu_def hx₀
      have hdiffV : DifferentiableOn ℝ u V := fun x hx ↦
        ((hfd x hx x (mem_ball_self (hr_pos x hx))).differentiableAt).differentiableWithinAt
      have hfd_eq : ∀ x ∈ V, fderiv ℝ u x =
          toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x)) := fun x hx ↦
        (hfd x hx x (mem_ball_self (hr_pos x hx))).fderiv
      have hgrad_eq : ∀ x ∈ V, gradient u x = f (x, u x) := fun x hx ↦ by
        rw [gradient, hfd_eq x hx, LinearIsometryEquiv.symm_apply_apply]
      have hfd_cont : ContinuousOn (fderiv ℝ u) V :=
        ((toDual ℝ (EuclideanSpace ℝ (Fin m))).continuous.comp_continuousOn
          (hf.continuousOn.comp (continuousOn_id.prodMk hdiffV.continuousOn) hu_mem)).congr
          hfd_eq
      have hc1 : ContDiffOn ℝ 1 u V := by
        simpa using (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (0 : ℕ∞ω))
          hVopen).2 ⟨hdiffV, by simp, contDiffOn_zero.2 hfd_cont⟩
      exact ⟨u, hc1, hu_xStar, hu_mem, hgrad_eq⟩
  · have hV0 : V = ∅ := Set.not_nonempty_iff_eq_empty.1 hVne
    refine ⟨fun _ ↦ yStar, ?_, rfl, ?_, ?_⟩ <;> simp [hV0]

/-- **Lemma 2 (`\label{KEY}`, `LI4.tex` lines 233-243):** full equivalence between the existence of
a `C^1` solution `u` to the Nikliborc PDE `∇ u(x) = f(x, u(x))`, `u(x*) = y*` on an open
star-convex domain `V` centered at `x*` and the existence on `[0, 1]` of a radial ODE solution
for every `x ∈ V`. -/
theorem exists_isNikliborcPDESolution_iff {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) (hint : IsNikliborcIntegrable U f)
    {V : Set (EuclideanSpace ℝ (Fin m))} (hVopen : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin m)} (hVstar : StarConvex ℝ xStar V) {yStar : ℝ} :
    (∃ u : EuclideanSpace ℝ (Fin m) → ℝ, IsNikliborcPDESolution U f V xStar yStar u) ↔
      ∀ x ∈ V, ∃ γ : ℝ → ℝ, IsRadialODESolutionOnUnit U f xStar x yStar γ :=
  ⟨fun ⟨_u, hu⟩ _ hx ↦
    ⟨_, isRadialODESolutionOnUnit_comp_ray_of_isNikliborcPDESolution hVopen hVstar hu hx⟩,
   isNikliborcPDESolution_of_forall_exists_isRadialODESolutionOnUnit hU hf hint hVopen hVstar⟩

/-- Value representation `u(x) = γ(1)` for any solution `u` to the Nikliborc PDE and any radial
ODE solution `γ` along the ray from `x*` to `x ∈ V` (`LI4.tex` line 242). -/
theorem eq_one_of_isNikliborcPDESolution {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f)
    {V : Set (EuclideanSpace ℝ (Fin m))} (hVopen : IsOpen V)
    {xStar x : EuclideanSpace ℝ (Fin m)} (hVstar : StarConvex ℝ xStar V) {yStar : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : IsNikliborcPDESolution U f V xStar yStar u)
    (hx : x ∈ V) {γ : ℝ → ℝ} (hγ : IsRadialODESolutionOnUnit U f xStar x yStar γ) :
    u x = γ 1 := by
  have h1 := isRadialODESolutionOnUnit_comp_ray_of_isNikliborcPDESolution hVopen hVstar hu hx
  have heq := eqOn_Icc_of_isRadialODESolutionOnUnit hU hf h1 hγ (right_mem_Icc.2 zero_le_one)
  simpa using heq

end BackwardDirection

/-! ### 3. Regularity Bootstrap (`C^k → C^{k+1}`) -/

section RegularityBootstrap

/-- **Higher-regularity bootstrap (`LI4.tex` line 245):** if `u` solves `∇ u(x) = f(x, u(x))` on an
open set `V` and `f` is `C^k` (`k : ℕ`) on open `U`, then `u` is `C^{k+1}` on `V`. -/
theorem contDiffOn_succ_of_isNikliborcPDESolution {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (_hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : IsNikliborcPDESolution U f V xStar yStar u)
    {k : ℕ} (hf : ContDiffOn ℝ k f U) :
    ContDiffOn ℝ (k + 1) u V := by
  induction k with
  | zero => simpa using hu.1
  | succ k ih =>
    have hu_k1 := ih (hf.of_le (by exact_mod_cast Nat.le_succ k))
    have hdiffV : DifferentiableOn ℝ u V := hu.1.differentiableOn one_ne_zero
    have hfd_eq : ∀ x ∈ V, fderiv ℝ u x =
        toDual ℝ (EuclideanSpace ℝ (Fin m)) (f (x, u x)) := fun x hx ↦ by
      rw [← hu.2.2.2 x hx, toDual_gradient]
    have hfd_cd : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ u) V :=
      ((toDual ℝ (EuclideanSpace ℝ (Fin m))).contDiff.comp_contDiffOn
        (hf.comp (contDiffOn_id.prodMk (by exact_mod_cast hu_k1)) hu.2.2.1)).congr hfd_eq
    have hsucc := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := ((k + 1 : ℕ) : ℕ∞ω))
      hV).2 ⟨hdiffV, by simp, hfd_cd⟩
    exact_mod_cast hsucc

/-- `ℕ∞`-order regularity bootstrap: if `f` is `C^r` (`r : ℕ∞`) on `U`, then any Nikliborc PDE
solution `u` on open `V` is `C^{r+1}` on `V`. -/
theorem contDiffOn_succ_of_isNikliborcPDESolution_enat {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {V : Set (EuclideanSpace ℝ (Fin m))} (hV : IsOpen V)
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : IsNikliborcPDESolution U f V xStar yStar u)
    {r : ℕ∞} (hf : ContDiffOn ℝ r f U) :
    ContDiffOn ℝ (r + 1) u V := by
  induction r using ENat.recTopCoe with
  | top =>
    have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    rw [htop, contDiffOn_infty]
    exact fun k ↦ (contDiffOn_succ_of_isNikliborcPDESolution hU hV hu
      (hf.of_le (by simp))).of_le (by exact_mod_cast Nat.le_succ k)
  | coe k =>
    exact_mod_cast contDiffOn_succ_of_isNikliborcPDESolution hU hV hu (by exact_mod_cast hf)

end RegularityBootstrap

end TotalDiffEq

end Papers.arxiv_2512_24218
