module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Functional-Analytic and Convex-Analytic Tools

This module formalizes in Lean with standard axioms the functional-analytic and convex-analytic
foundations developed in Appendices I and III of Nico Tauchnitz's monograph *Steuerungsprobleme mit
freiem rechten Endpunkt* (`arXiv:2503.07134`). Piecewise-continuous spaces ($PC$, $PC_1$) and the
uncompiled proof sketch of the implicit function theorem are omitted.

## Main declarations

* `completeSpace_of_isClosed`, `completeSpace_submodule_of_isClosed`: closed subsets and closed
  submodules of complete metric/normed spaces are complete.
* `BoundedFun`, `BoundedFun.instNormedAddCommGroup`, `BoundedFun.instNormedSpace`,
  `BoundedFun.instCompleteSpace`, `BoundedFun.norm_def`, `BoundedFun.norm_apply_le`,
  `BoundedFun.norm_le_iff`: Banach space $B(I, E)$ of bounded functions on $I \subseteq \mathbb{R}$.
* `BoundedContinuousFunction.toBoundedFun`, `isClosed_range_toBoundedFun`,
  `completeSpace_boundedContinuousFunction`: isometric embedding $C_b(I, E) \hookrightarrow B(I, E)$
  and completeness.
* `continuousMapToBCF`, `continuousMapToBoundedFun`, `isClosed_range_continuousMapToBoundedFun`,
  `completeSpace_continuousMap_Icc`: isometric embedding of $C([a, b], E)$ and completeness.
* `LimitContinuousFun`, `LimitContinuousFun.limAtInf`, `LimitContinuousFun.tendsto_limAtInf`,
  `halfLineCompactEquiv`, `limitContinuousFunEquivC`, `LimitContinuousFun.instCompleteSpace`:
  $C_{\lim}([0, \infty), E) \simeq C([0, 1], E)$ and completeness.
* `weissinger_fixed_point`, `banach_fixed_point_of_weissinger`: Weissinger fixed-point theorem
  and Banach's contraction principle.
* `continuous_tfae_normed`, `linearMap_continuous_tfae`, `linearMap_continuous_iff_bounded`,
  `opNorm_eq_sInf`, `opNorm_eq_sSup_unitClosedBall`, `opNorm_eq_sSup_sphere`,
  `opNorm_eq_sSup_ratio`: continuity criteria for linear maps and operator norm formulas.
* `hasFDerivAt_iff_tendstoUniformlyOn_diffQuot`, `hasFDerivAt_iff_uniform_diffQuot`,
  `hasFDerivAt_iff_remainder`, `contDiffAt_one_iff_hasFDerivAt`,
  `contDiffOn_one_iff_hasFDerivAt`, `IsRegularAt`, `isRegularAt_iff`, `implicit_function_c1`:
  Fréchet differentiability characterizations, regularity, and the $C^1$ implicit function theorem.
* `supporting_hyperplane_frontier_convex`, `epigraph`, `convexOn_iff_convex_epigraph`,
  `convexOn_iff_jensen`, `convexOn_continuousAt_iff_bddAbove_nhds`: supporting hyperplanes,
  epigraph/Jensen convexity, and continuity of locally bounded-above convex functions.

## Source correspondence

* Appendix I (`LemmaBanachraum`, `I-Hilfsmittel.tex:32-34`): `completeSpace_of_isClosed`,
  `completeSpace_submodule_of_isClosed`.
* Appendix I (`B(I, ℝ)`, `I-Hilfsmittel.tex:42-55`): `BoundedFun`, `BoundedFun.ext`,
  `BoundedFun.coe_mk`, `BoundedFun.mk_apply`, `BoundedFun.const_apply`, `BoundedFun.zero_apply`,
  `BoundedFun.add_apply`, `BoundedFun.neg_apply`, `BoundedFun.sub_apply`, `BoundedFun.smul_apply`,
  `BoundedFun.norm_def`, `BoundedFun.norm_apply_le`, `BoundedFun.norm_le_iff`,
  `BoundedFun.norm_le_iff_of_nonempty`, `BoundedFun.norm_eq_iSup`, `BoundedFun.dist_eq_norm`,
  `BoundedFun.dist_apply_le`, `BoundedFun.instCompleteSpace`.
* Appendix I (`C_b(I, ℝ)`, `I-Hilfsmittel.tex:56-65`): `BoundedContinuousFunction.toBoundedFun`,
  `BoundedContinuousFunction.toBoundedFun_apply`, `isClosed_range_toBoundedFun`,
  `completeSpace_boundedContinuousFunction`.
* Appendix I (`C([a, b], ℝ)`, `I-Hilfsmittel.tex:66-69`): `continuousMapToBCF`,
  `continuousMapToBCF_apply`, `continuousMapToBCF_symm_apply`, `continuousMapToBoundedFun`,
  `continuousMapToBoundedFun_apply`, `isClosed_range_continuousMapToBoundedFun`,
  `completeSpace_continuousMap_Icc`.
* Appendix I (`C_{\lim}([0, \infty), ℝ)`, `I-Hilfsmittel.tex:70-77`): `LimitContinuousFun`,
  `LimitContinuousFun.ext`, `LimitContinuousFun.coe_toBCF`, `LimitContinuousFun.mk_apply`,
  `LimitContinuousFun.limAtInf`, `LimitContinuousFun.tendsto_limAtInf`,
  `LimitContinuousFun.limAtInf_eq_of_tendsto`, `LimitContinuousFun.zero_apply`,
  `LimitContinuousFun.add_apply`, `LimitContinuousFun.neg_apply`,
  `LimitContinuousFun.sub_apply`, `LimitContinuousFun.smul_apply`,
  `LimitContinuousFun.norm_toBCF`, `LimitContinuousFun.dist_toBCF`,
  `LimitContinuousFun.norm_apply_le`, `LimitContinuousFun.norm_le_iff`,
  `LimitContinuousFun.limAtInf_zero`, `LimitContinuousFun.limAtInf_add`,
  `LimitContinuousFun.limAtInf_sub`, `LimitContinuousFun.limAtInf_smul`, `halfLineCompactEquiv`,
  `halfLineCompactEquiv_apply`, `halfLineCompactEquiv_symm_apply`,
  `tendsto_halfLineCompact_atTop`, `limitContinuousFunEquivC`,
  `limitContinuousFunEquivC_symm_apply`, `limitContinuousFunEquivC_apply_of_lt_one`,
  `limitContinuousFunEquivC_apply_one`, `LimitContinuousFun.instCompleteSpace`.
* Appendix I (`SatzWeissinger`, `I-Hilfsmittel.tex:99-126`): `weissinger_fixed_point`.
* Appendix I (Banach fixed-point theorem, `I-Hilfsmittel.tex:128-135`):
  `banach_fixed_point_of_weissinger`.
* Appendix I (`LemmaOperatornorm`, `I-Hilfsmittel.tex:143-188`): `continuous_tfae_normed`,
  `linearMap_continuous_tfae`, `linearMap_continuous_iff_bounded`, `opNorm_eq_sInf`,
  `opNorm_eq_sSup_unitClosedBall`, `opNorm_eq_sSup_sphere`, `opNorm_eq_sSup_ratio`.
* Appendix I (Fréchet differentiability and `SatzImpliziteFunktionen`, `I-Hilfsmittel.tex:196-242`):
  `hasFDerivAt_iff_tendstoUniformlyOn_diffQuot`, `hasFDerivAt_iff_uniform_diffQuot`,
  `hasFDerivAt_iff_remainder`, `contDiffAt_one_iff_hasFDerivAt`,
  `contDiffOn_one_iff_hasFDerivAt`, `IsRegularAt`, `isRegularAt_iff`, `implicit_function_c1`.
* Appendix III (`Trennungssatz`, `III-KonvexeFunktionen.tex:8-14`):
  `supporting_hyperplane_frontier_convex`.
* Appendix III (`III-KonvexeFunktionen.tex:16-30`): `epigraph`, `mem_epigraph_iff`,
  `convexOn_iff_convex_epigraph`, `convexOn_iff_jensen`.
* Appendix III (`SatzStetigkeitKonvexerFunktionen`, `III-KonvexeFunktionen.tex:32-60`):
  `convexOn_continuousAt_iff_bddAbove_nhds`.

## Formalization notes

None (the minor typographical slip $M \subset \mathbb{R}$ for $M \subseteq \mathbb{R}^n$ in the
separation statement of Appendix III is quietly read in finite-dimensional real inner-product
spaces).
-/

public section

namespace Papers.arxiv_2503_07134

open Filter Metric Set
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

/-! ### Closed Subspaces of Banach Spaces -/

/-- A closed subset of a complete metric space is complete as a subtype. -/
theorem completeSpace_of_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} (hs : IsClosed s) : CompleteSpace s :=
  hs.completeSpace_coe

/-- A closed submodule of a Banach space is complete. -/
theorem completeSpace_submodule_of_isClosed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (U : Submodule ℝ X) (hU : IsClosed (U : Set X)) :
    CompleteSpace U :=
  hU.completeSpace_coe

/-! ### Bounded Functions `B(I, E)` -/

/-- The space of norm-bounded functions from `I : Set ℝ` into `E`, equipped with the supremum
norm. -/
structure BoundedFun (I : Set ℝ) (E : Type*) [Norm E] where
  /-- The underlying function on the domain `I`. -/
  toFun : ↥I → E
  /-- Existence of a uniform bound on pointwise norms over `I`. -/
  bounded' : ∃ C : ℝ, ∀ t : ↥I, ‖toFun t‖ ≤ C

namespace BoundedFun

section Basic

variable {I : Set ℝ} {E : Type*} [Norm E]

instance instFunLike : FunLike (BoundedFun I E) ↥I E where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; congr

@[ext]
theorem ext {f g : BoundedFun I E} (h : ∀ t : ↥I, f t = g t) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : ↥I → E) (hf : ∃ C : ℝ, ∀ t : ↥I, ‖f t‖ ≤ C) :
    ((⟨f, hf⟩ : BoundedFun I E) : ↥I → E) = f := rfl

@[simp]
theorem mk_apply (f : ↥I → E) (hf : ∃ C : ℝ, ∀ t : ↥I, ‖f t‖ ≤ C) (t : ↥I) :
    (⟨f, hf⟩ : BoundedFun I E) t = f t := rfl

end Basic

section Group

variable {I : Set ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Constant function in `BoundedFun I E`. -/
def const (I : Set ℝ) (c : E) : BoundedFun I E := ⟨fun _ ↦ c, ⟨‖c‖, fun _ ↦ le_rfl⟩⟩

@[simp]
theorem const_apply (c : E) (t : ↥I) : const I c t = c := by
  dsimp [const]

instance instZero : Zero (BoundedFun I E) := ⟨⟨0, ⟨0, fun _ ↦ by simp⟩⟩⟩

@[simp]
theorem zero_apply (t : ↥I) : (0 : BoundedFun I E) t = 0 := rfl

instance instAdd : Add (BoundedFun I E) where
  add f g := ⟨f + g, let ⟨C₁, h₁⟩ := f.bounded'; let ⟨C₂, h₂⟩ := g.bounded';
    ⟨C₁ + C₂, fun t ↦ (norm_add_le (f.toFun t) (g.toFun t)).trans (add_le_add (h₁ t) (h₂ t))⟩⟩

@[simp]
theorem add_apply (f g : BoundedFun I E) (t : ↥I) : (f + g) t = f t + g t := rfl

instance instNeg : Neg (BoundedFun I E) where
  neg f := ⟨-f, let ⟨C, h⟩ := f.bounded'; ⟨C, fun t ↦ (norm_neg (f.toFun t)).le.trans (h t)⟩⟩

@[simp]
theorem neg_apply (f : BoundedFun I E) (t : ↥I) : (-f) t = -f t := rfl

instance instSub : Sub (BoundedFun I E) where
  sub f g := ⟨f - g, let ⟨C₁, h₁⟩ := f.bounded'; let ⟨C₂, h₂⟩ := g.bounded';
    ⟨C₁ + C₂, fun t ↦ (norm_sub_le (f.toFun t) (g.toFun t)).trans (add_le_add (h₁ t) (h₂ t))⟩⟩

@[simp]
theorem sub_apply (f g : BoundedFun I E) (t : ↥I) : (f - g) t = f t - g t := rfl

instance instAddCommGroup : AddCommGroup (BoundedFun I E) where
  add := (· + ·); zero := 0; neg := (-·); sub := (· - ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ ↦ add_assoc ..; zero_add _ := ext fun _ ↦ zero_add ..
  add_zero _ := ext fun _ ↦ add_zero ..; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel ..
  add_comm _ _ := ext fun _ ↦ add_comm ..; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg ..
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl; zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedFun I E) where
  __ := instAddCommGroup
  norm f := sInf { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖f t‖ ≤ C }
  dist f g := sInf { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖f t - g t‖ ≤ C }
  dist_self f := le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun _ ↦ by simp⟩)
    (Real.sInf_nonneg fun _ h ↦ h.1)
  dist_comm f g := by simp only [norm_sub_rev]
  dist_triangle f g h := by
    have bdd : ∀ u v : BoundedFun I E,
        { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖u t - v t‖ ≤ C }.Nonempty := fun u v ↦
      let ⟨C₁, h₁⟩ := u.bounded'; let ⟨C₂, h₂⟩ := v.bounded'
      ⟨max 0 (C₁ + C₂), le_max_left _ _, fun t ↦
        (norm_sub_le (u t) (v t)).trans ((add_le_add (h₁ t) (h₂ t)).trans (le_max_right _ _))⟩
    refine csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨add_nonneg (Real.sInf_nonneg fun _ hx ↦ hx.1)
      (Real.sInf_nonneg fun _ hx ↦ hx.1), fun t ↦ ?_⟩
    have h1 : ‖f t - g t‖ ≤ sInf { C : ℝ | 0 ≤ C ∧ ∀ s : ↥I, ‖f s - g s‖ ≤ C } :=
      le_csInf (bdd f g) fun _ hx ↦ hx.2 t
    have h2 : ‖g t - h t‖ ≤ sInf { C : ℝ | 0 ≤ C ∧ ∀ s : ↥I, ‖g s - h s‖ ≤ C } :=
      le_csInf (bdd g h) fun _ hx ↦ hx.2 t
    exact (norm_sub_le_norm_sub_add_norm_sub (f t) (g t) (h t)).trans (add_le_add h1 h2)
  eq_of_dist_eq_zero {f g} hfg := by
    ext t
    rw [← sub_eq_zero, ← norm_eq_zero]
    let ⟨C₁, h₁⟩ := f.bounded'; let ⟨C₂, h₂⟩ := g.bounded'
    have hne : { C : ℝ | 0 ≤ C ∧ ∀ s : ↥I, ‖f s - g s‖ ≤ C }.Nonempty :=
      ⟨max 0 (C₁ + C₂), le_max_left _ _, fun s ↦
        (norm_sub_le (f s) (g s)).trans ((add_le_add (h₁ s) (h₂ s)).trans (le_max_right _ _))⟩
    have hle : ‖f t - g t‖ ≤ sInf { C : ℝ | 0 ≤ C ∧ ∀ s : ↥I, ‖f s - g s‖ ≤ C } :=
      le_csInf hne fun _ hx ↦ hx.2 t
    rw [hfg] at hle
    exact le_antisymm hle (norm_nonneg _)
  dist_eq f g := by
    congr 1
    ext C
    simp [neg_add_eq_sub, norm_sub_rev]

/-- Definition of the supremum norm on `BoundedFun I E`. -/
theorem norm_def (f : BoundedFun I E) :
    ‖f‖ = sInf { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖f t‖ ≤ C } := rfl

private theorem norm_set_nonempty (f : BoundedFun I E) :
    { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖f t‖ ≤ C }.Nonempty :=
  let ⟨C, hC⟩ := f.bounded'
  ⟨max 0 C, le_max_left _ _, fun t ↦ (hC t).trans (le_max_right _ _)⟩

/-- Pointwise norm boundedness by the supremum norm in `BoundedFun I E`. -/
theorem norm_apply_le (f : BoundedFun I E) (t : ↥I) : ‖f t‖ ≤ ‖f‖ :=
  le_csInf f.norm_set_nonempty fun _ h ↦ h.2 t

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` in `BoundedFun I E`. -/
theorem norm_le_iff {f : BoundedFun I E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ t : ↥I, ‖f t‖ ≤ C :=
  ⟨fun hf t ↦ (f.norm_apply_le t).trans hf,
    fun hf ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC, hf⟩⟩

/-- Characterization of `‖f‖ ≤ C` over a nonempty domain `I` in `BoundedFun I E`. -/
theorem norm_le_iff_of_nonempty [hI : Nonempty ↥I] {f : BoundedFun I E} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ t : ↥I, ‖f t‖ ≤ C := by
  refine ⟨fun hf t ↦ (f.norm_apply_le t).trans hf, fun hf ↦ ?_⟩
  obtain ⟨t₀⟩ := hI
  exact (norm_le_iff ((norm_nonneg (f t₀)).trans (hf t₀))).2 hf

/-- Supremum formula for the norm in `BoundedFun I E`. -/
theorem norm_eq_iSup (f : BoundedFun I E) : ‖f‖ = ⨆ t : ↥I, ‖f t‖ := by
  cases isEmpty_or_nonempty ↥I with
  | inl _ =>
    rw [iSup_of_empty', Real.sSup_empty]
    exact le_antisymm ((norm_le_iff le_rfl).2 fun t ↦ isEmptyElim t)
      (Real.sInf_nonneg fun _ h ↦ h.1)
  | inr _ =>
    refine le_antisymm ?_ (ciSup_le f.norm_apply_le)
    refine norm_le_iff_of_nonempty.2 (le_ciSup ⟨‖f‖, ?_⟩)
    rintro _ ⟨t, rfl⟩
    exact f.norm_apply_le t

/-- Distance in `BoundedFun I E` is the norm of the difference. -/
theorem dist_eq_norm (f g : BoundedFun I E) : dist f g = ‖f - g‖ := by
  change sInf { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖f t - g t‖ ≤ C } =
    sInf { C : ℝ | 0 ≤ C ∧ ∀ t : ↥I, ‖(f - g) t‖ ≤ C }
  rfl

/-- Pointwise distance is bounded by the supremum distance in `BoundedFun I E`. -/
theorem dist_apply_le (f g : BoundedFun I E) (t : ↥I) : dist (f t) (g t) ≤ dist f g := by
  rw [_root_.dist_eq_norm, dist_eq_norm]
  exact (f - g).norm_apply_le t

end Group

section Space

variable {I : Set ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instSMulReal : SMul ℝ (BoundedFun I E) where
  smul c f := ⟨fun t ↦ c • f.toFun t, let ⟨C, h⟩ := f.bounded';
    ⟨|c| * C, fun t ↦ by
      calc ‖c • f.toFun t‖ = |c| * ‖f.toFun t‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |c| * C := mul_le_mul_of_nonneg_left (h t) (abs_nonneg c)⟩⟩

@[simp]
theorem smul_apply (c : ℝ) (f : BoundedFun I E) (t : ↥I) : (c • f) t = c • f t := rfl

instance instModuleReal : Module ℝ (BoundedFun I E) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f ↦ (f : ↥I → E), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedFun I E) where
  norm_smul_le c f := by
    refine (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).2 fun t ↦ ?_
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (f.norm_apply_le t) (norm_nonneg c)

end Space

section Complete

variable {I : Set ℝ} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- `BoundedFun I E` is complete whenever `E` is complete. -/
noncomputable instance instCompleteSpace : CompleteSpace (BoundedFun I E) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hpt : ∀ t : ↥I, CauchySeq fun n ↦ f n t := fun t ↦ by
      rw [Metric.cauchySeq_iff] at hf ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
      exact ⟨N, fun m hm n hn ↦ (dist_apply_le (f m) (f n) t).trans_lt (hN m hm n hn)⟩
    choose g hg using fun t ↦ cauchySeq_tendsto_of_complete (hpt t)
    have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ↥I, dist (f n t) (g t) ≤ ε := by
      intro ε hε
      rw [Metric.cauchySeq_iff] at hf
      obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn t ↦ ?_⟩
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 (hg t)) (ε / 2) (half_pos hε)
      have h1 : dist (f n t) (f (max N M) t) < ε / 2 :=
        (dist_apply_le (f n) (f (max N M)) t).trans_lt (hN n hn (max N M) (le_max_left _ _))
      have h2 : dist (f (max N M) t) (g t) < ε / 2 := hM (max N M) (le_max_right _ _)
      linarith [dist_triangle (f n t) (f (max N M) t) (g t)]
    obtain ⟨N₀, hN₀⟩ := hunif 1 one_pos
    let gbf : BoundedFun I E :=
      { toFun := g
        bounded' := ⟨‖f N₀‖ + 1, fun t ↦ by
          have htri : ‖g t‖ ≤ ‖f N₀ t‖ + ‖g t - f N₀ t‖ := by
            simpa using norm_add_le (f N₀ t) (g t - f N₀ t)
          have hdiff : ‖g t - f N₀ t‖ ≤ 1 := by
            rw [← _root_.dist_eq_norm, dist_comm]; exact hN₀ N₀ le_rfl t
          linarith [(f N₀).norm_apply_le t]⟩ }
    refine ⟨gbf, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : dist (f n) gbf ≤ ε / 2 := by
      rw [dist_eq_norm, norm_le_iff (half_pos hε).le]
      intro t; rw [sub_apply, ← _root_.dist_eq_norm]; exact hN n hn t
    exact hle.trans_lt (half_lt_self hε)

end Complete

end BoundedFun

/-! ### Bounded Continuous Functions `C_b(I, E)` and `C([a, b], E)` -/

section BoundedContinuous

variable {I : Set ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical linear isometric embedding of `C_b(I, E)` into `B(I, E)`. -/
noncomputable def BoundedContinuousFunction.toBoundedFun :
    (↥I →ᵇ E) →ₗᵢ[ℝ] BoundedFun I E where
  toFun f := ⟨f, ⟨‖f‖, f.norm_coe_le_norm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := (_root_.BoundedContinuousFunction.norm_eq f).symm

@[simp]
theorem BoundedContinuousFunction.toBoundedFun_apply (f : ↥I →ᵇ E) (t : ↥I) :
    BoundedContinuousFunction.toBoundedFun f t = f t := by
  dsimp [BoundedContinuousFunction.toBoundedFun]

/-- The image of `C_b(I, E)` under the isometric embedding into `B(I, E)` is closed. -/
theorem isClosed_range_toBoundedFun :
    IsClosed (Set.range (BoundedContinuousFunction.toBoundedFun :
      (↥I →ᵇ E) → BoundedFun I E)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f g hf hfg
  choose seq hseq using hf
  have hcont : Continuous g := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hfg) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδ_bound⟩ :=
      Metric.continuous_iff.1 (seq N).continuous t₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hdistN : dist (f N) g < ε / 3 := hN N le_rfl
    have h1 : dist (g t) (seq N t) < ε / 3 := by
      have hle : dist (g t) (seq N t) ≤ dist (f N) g := by
        rw [dist_comm]
        simpa [← hseq N] using BoundedFun.dist_apply_le (f N) g t
      exact hle.trans_lt hdistN
    have h2 : dist (seq N t) (seq N t₀) < ε / 3 := hδ_bound t ht
    have h3 : dist (seq N t₀) (g t₀) < ε / 3 := by
      have hle : dist (seq N t₀) (g t₀) ≤ dist (f N) g := by
        simpa [← hseq N] using BoundedFun.dist_apply_le (f N) g t₀
      exact hle.trans_lt hdistN
    linarith [dist_triangle4 (g t) (seq N t) (seq N t₀) (g t₀)]
  refine ⟨_root_.BoundedContinuousFunction.ofNormedAddCommGroup g hcont ‖g‖ g.norm_apply_le, ?_⟩
  ext t
  simp

/-- Completeness of `C_b(I, E)` when `E` is complete, proved via its closed range in `B(I, E)`. -/
theorem completeSpace_boundedContinuousFunction [CompleteSpace E] :
    CompleteSpace (↥I →ᵇ E) := by
  let ι := (BoundedContinuousFunction.toBoundedFun : (↥I →ᵇ E) →ₗᵢ[ℝ] BoundedFun I E)
  exact (completeSpace_iff_isComplete_range ι.isometry.isUniformInducing).2
    isClosed_range_toBoundedFun.isComplete

end BoundedContinuous

section CompactInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear isometric equivalence between `C([a, b], E)` and `C_b([a, b], E)`. -/
noncomputable def continuousMapToBCF (a b : ℝ) :
    C(Icc a b, E) ≃ₗᵢ[ℝ] (Icc a b →ᵇ E) :=
  ContinuousMap.linearIsometryBoundedOfCompact (Icc a b) E ℝ

@[simp]
theorem continuousMapToBCF_apply (a b : ℝ) (f : C(Icc a b, E)) (t : Icc a b) :
    continuousMapToBCF a b f t = f t := by
  dsimp [continuousMapToBCF]

@[simp]
theorem continuousMapToBCF_symm_apply (a b : ℝ) (f : Icc a b →ᵇ E) (t : Icc a b) :
    (continuousMapToBCF a b).symm f t = f t := by
  dsimp [continuousMapToBCF]

/-- Linear isometric embedding of `C([a, b], E)` into `B([a, b], E)`. -/
noncomputable def continuousMapToBoundedFun (a b : ℝ) :
    C(Icc a b, E) →ₗᵢ[ℝ] BoundedFun (Icc a b) E :=
  BoundedContinuousFunction.toBoundedFun.comp (continuousMapToBCF a b).toLinearIsometry

@[simp]
theorem continuousMapToBoundedFun_apply (a b : ℝ) (f : C(Icc a b, E)) (t : Icc a b) :
    continuousMapToBoundedFun a b f t = f t := by
  simp [continuousMapToBoundedFun]

/-- The image of `C([a, b], E)` in `B([a, b], E)` is closed. -/
theorem isClosed_range_continuousMapToBoundedFun (a b : ℝ) :
    IsClosed (Set.range (continuousMapToBoundedFun a b :
      C(Icc a b, E) → BoundedFun (Icc a b) E)) := by
  have hrange : Set.range (continuousMapToBoundedFun a b :
      C(Icc a b, E) → BoundedFun (Icc a b) E) =
      Set.range (BoundedContinuousFunction.toBoundedFun :
        (Icc a b →ᵇ E) → BoundedFun (Icc a b) E) := by
    ext f
    simp only [Set.mem_range, continuousMapToBoundedFun, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨continuousMapToBCF a b g, hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨(continuousMapToBCF a b).symm g, by simpa using hg⟩⟩
  rw [hrange]
  exact isClosed_range_toBoundedFun

/-- Completeness of `C([a, b], E)` when `E` is complete. -/
theorem completeSpace_continuousMap_Icc [CompleteSpace E] (a b : ℝ) :
    CompleteSpace C(Icc a b, E) := by
  let ι := (continuousMapToBoundedFun a b : C(Icc a b, E) →ₗᵢ[ℝ] BoundedFun (Icc a b) E)
  exact (completeSpace_iff_isComplete_range ι.isometry.isUniformInducing).2
    (isClosed_range_continuousMapToBoundedFun a b).isComplete

end CompactInterval

/-! ### Continuous Functions on `[0, ∞)` with a Limit at Infinity -/

/-- The space `C_lim([0, ∞), E)` of bounded continuous functions on `[0, ∞)` admitting a finite
limit as `t → +∞`, equipped with the supremum norm. -/
structure LimitContinuousFun (E : Type*) [NormedAddCommGroup E] where
  /-- The underlying bounded continuous function on `[0, ∞)`. -/
  toBCF : Ici (0 : ℝ) →ᵇ E
  /-- Existence of a limit as `t → +∞`. -/
  exists_tendsto : ∃ l : E, Tendsto toBCF atTop (𝓝 l)

namespace LimitContinuousFun

section Basic

variable {E : Type*} [NormedAddCommGroup E]

instance instFunLike : FunLike (LimitContinuousFun E) (Ici (0 : ℝ)) E where
  coe f := f.toBCF
  coe_injective f g h := by
    obtain ⟨f₀, _⟩ := f; obtain ⟨g₀, _⟩ := g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : LimitContinuousFun E} (h : ∀ t : Ici (0 : ℝ), f t = g t) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toBCF (f : LimitContinuousFun E) : (f.toBCF : Ici (0 : ℝ) → E) = f := rfl

@[simp]
theorem mk_apply (f : Ici (0 : ℝ) →ᵇ E) (hf : ∃ l : E, Tendsto f atTop (𝓝 l))
    (t : Ici (0 : ℝ)) :
    (⟨f, hf⟩ : LimitContinuousFun E) t = f t := rfl

/-- The limit of `f ∈ C_lim([0, ∞), E)` as `t → +∞`. -/
noncomputable def limAtInf (f : LimitContinuousFun E) : E :=
  Classical.choose f.exists_tendsto

/-- `f t` converges to `f.limAtInf` as `t → +∞`. -/
theorem tendsto_limAtInf (f : LimitContinuousFun E) : Tendsto f atTop (𝓝 f.limAtInf) :=
  Classical.choose_spec f.exists_tendsto

/-- Uniqueness of the limit at infinity in `C_lim([0, ∞), E)`. -/
theorem limAtInf_eq_of_tendsto {f : LimitContinuousFun E} {l : E}
    (h : Tendsto f atTop (𝓝 l)) : f.limAtInf = l :=
  tendsto_nhds_unique f.tendsto_limAtInf h

noncomputable instance instZero : Zero (LimitContinuousFun E) :=
  ⟨⟨0, ⟨0, tendsto_const_nhds⟩⟩⟩

@[simp]
theorem zero_apply (t : Ici (0 : ℝ)) : (0 : LimitContinuousFun E) t = 0 := rfl

noncomputable instance instAdd : Add (LimitContinuousFun E) where
  add f g := ⟨f.toBCF + g.toBCF, ⟨f.limAtInf + g.limAtInf,
    f.tendsto_limAtInf.add g.tendsto_limAtInf⟩⟩

@[simp]
theorem add_apply (f g : LimitContinuousFun E) (t : Ici (0 : ℝ)) : (f + g) t = f t + g t := rfl

noncomputable instance instNeg : Neg (LimitContinuousFun E) where
  neg f := ⟨-f.toBCF, ⟨-f.limAtInf, f.tendsto_limAtInf.neg⟩⟩

@[simp]
theorem neg_apply (f : LimitContinuousFun E) (t : Ici (0 : ℝ)) : (-f) t = -f t := rfl

noncomputable instance instSub : Sub (LimitContinuousFun E) where
  sub f g := ⟨f.toBCF - g.toBCF, ⟨f.limAtInf - g.limAtInf,
    f.tendsto_limAtInf.sub g.tendsto_limAtInf⟩⟩

@[simp]
theorem sub_apply (f g : LimitContinuousFun E) (t : Ici (0 : ℝ)) : (f - g) t = f t - g t := rfl

noncomputable instance instAddCommGroup : AddCommGroup (LimitContinuousFun E) where
  add := (· + ·); zero := 0; neg := (-·); sub := (· - ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ ↦ add_assoc ..; zero_add _ := ext fun _ ↦ zero_add ..
  add_zero _ := ext fun _ ↦ add_zero ..; neg_add_cancel _ := ext fun _ ↦ neg_add_cancel ..
  add_comm _ _ := ext fun _ ↦ add_comm ..; sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg ..
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl; zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LimitContinuousFun E) where
  __ := instAddCommGroup
  norm f := ‖f.toBCF‖; dist f g := dist f.toBCF g.toBCF
  dist_self f := dist_self f.toBCF; dist_comm f g := dist_comm f.toBCF g.toBCF
  dist_triangle f g h := dist_triangle f.toBCF g.toBCF h.toBCF
  eq_of_dist_eq_zero {f g} h := by ext t; exact DFunLike.congr_fun (eq_of_dist_eq_zero h) t
  dist_eq f g := by
    change dist f.toBCF g.toBCF = ‖-f.toBCF + g.toBCF‖
    exact dist_eq_norm_neg_add f.toBCF g.toBCF

/-- The norm on `C_lim([0, ∞), E)` agrees with the supremum norm of `toBCF`. -/
@[simp]
theorem norm_toBCF (f : LimitContinuousFun E) : ‖f.toBCF‖ = ‖f‖ := rfl

/-- Distance in `C_lim([0, ∞), E)` agrees with distance of `toBCF`. -/
@[simp]
theorem dist_toBCF (f g : LimitContinuousFun E) : dist f.toBCF g.toBCF = dist f g := rfl

/-- Pointwise norm boundedness in `C_lim([0, ∞), E)`. -/
theorem norm_apply_le (f : LimitContinuousFun E) (t : Ici (0 : ℝ)) : ‖f t‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm t

/-- Characterization of `‖f‖ ≤ C` in `C_lim([0, ∞), E)`. -/
theorem norm_le_iff {f : LimitContinuousFun E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ t : Ici (0 : ℝ), ‖f t‖ ≤ C :=
  _root_.BoundedContinuousFunction.norm_le hC

@[simp]
theorem limAtInf_zero : (0 : LimitContinuousFun E).limAtInf = 0 :=
  limAtInf_eq_of_tendsto (f := (0 : LimitContinuousFun E)) tendsto_const_nhds

@[simp]
theorem limAtInf_add (f g : LimitContinuousFun E) :
    (f + g).limAtInf = f.limAtInf + g.limAtInf :=
  limAtInf_eq_of_tendsto (f.tendsto_limAtInf.add g.tendsto_limAtInf)

@[simp]
theorem limAtInf_sub (f g : LimitContinuousFun E) :
    (f - g).limAtInf = f.limAtInf - g.limAtInf :=
  limAtInf_eq_of_tendsto (f.tendsto_limAtInf.sub g.tendsto_limAtInf)

end Basic

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable instance instSMulReal : SMul ℝ (LimitContinuousFun E) where
  smul c f := ⟨c • f.toBCF, ⟨c • f.limAtInf, tendsto_const_nhds.smul f.tendsto_limAtInf⟩⟩

@[simp]
theorem smul_apply (c : ℝ) (f : LimitContinuousFun E) (t : Ici (0 : ℝ)) : (c • f) t = c • f t := rfl

@[simp]
theorem limAtInf_smul (c : ℝ) (f : LimitContinuousFun E) : (c • f).limAtInf = c • f.limAtInf :=
  limAtInf_eq_of_tendsto (tendsto_const_nhds.smul f.tendsto_limAtInf)

noncomputable instance instModuleReal : Module ℝ (LimitContinuousFun E) :=
  Function.Injective.module ℝ
    { toFun := toBCF, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ext fun t ↦ DFunLike.congr_fun h t) (fun _ _ ↦ rfl)

noncomputable instance instNormedSpace : NormedSpace ℝ (LimitContinuousFun E) where
  norm_smul_le c f := norm_smul_le c f.toBCF

end Space

end LimitContinuousFun

section Compactification

/-- The homeomorphism `t ↦ t / (1 + t)` identifying `[0, ∞)` with `[0, 1)`. -/
noncomputable def halfLineCompactEquiv : Ici (0 : ℝ) ≃ₜ Ico (0 : ℝ) 1 where
  toFun t := ⟨t.1 / (1 + t.1), by
    have ht : 0 ≤ t.1 := mem_Ici.1 t.2
    have hden : 0 < 1 + t.1 := by linarith
    exact ⟨div_nonneg ht hden.le, (div_lt_one hden).2 (by linarith)⟩⟩
  invFun s := ⟨s.1 / (1 - s.1), div_nonneg (mem_Ico.1 s.2).1 (sub_pos.2 (mem_Ico.1 s.2).2).le⟩
  left_inv t := by
    ext
    have ht : 0 ≤ t.1 := mem_Ici.1 t.2
    have hden : 1 + t.1 ≠ 0 := by linarith
    change (t.1 / (1 + t.1)) / (1 - t.1 / (1 + t.1)) = t.1
    have h1 : 1 - t.1 / (1 + t.1) = 1 / (1 + t.1) := by field_simp [hden]; ring
    rw [h1]
    field_simp [hden]
  right_inv s := by
    ext
    have hden : 1 - s.1 ≠ 0 := sub_ne_zero.2 (mem_Ico.1 s.2).2.ne'
    change (s.1 / (1 - s.1)) / (1 + s.1 / (1 - s.1)) = s.1
    have h1 : 1 + s.1 / (1 - s.1) = 1 / (1 - s.1) := by field_simp [hden]; ring
    rw [h1]
    field_simp [hden]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.div (continuous_const.add continuous_subtype_val) fun t ↦ ?_
    have ht : 0 ≤ t.1 := mem_Ici.1 t.2
    change 1 + t.1 ≠ 0
    linarith
  continuous_invFun :=
    (continuous_subtype_val.div (continuous_const.sub continuous_subtype_val) fun s ↦
      sub_ne_zero.2 (mem_Ico.1 s.2).2.ne').subtype_mk _

@[simp]
theorem halfLineCompactEquiv_apply (t : Ici (0 : ℝ)) :
    (halfLineCompactEquiv t : ℝ) = t.1 / (1 + t.1) := by
  dsimp [halfLineCompactEquiv]

@[simp]
theorem halfLineCompactEquiv_symm_apply (s : Ico (0 : ℝ) 1) :
    (halfLineCompactEquiv.symm s : ℝ) = s.1 / (1 - s.1) := by
  dsimp [halfLineCompactEquiv]

/-- The compactification `t ↦ t / (1 + t)` converges to `1` in `[0, 1]` as `t → +∞`. -/
theorem tendsto_halfLineCompact_atTop :
    Tendsto (fun t : Ici (0 : ℝ) ↦ (⟨(halfLineCompactEquiv t : ℝ),
      (mem_Ico.1 (halfLineCompactEquiv t).2).1,
      (mem_Ico.1 (halfLineCompactEquiv t).2).2.le⟩ : Icc (0 : ℝ) 1))
      atTop (𝓝 ⟨1, zero_le_one, le_rfl⟩) := by
  rw [tendsto_subtype_rng]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨⟨N, Nat.cast_nonneg N⟩, fun t ht ↦ ?_⟩
  have ht' : (N : ℝ) ≤ t.1 := ht
  have ht0 : 0 ≤ t.1 := mem_Ici.1 t.2
  have hden : 0 < 1 + t.1 := by linarith
  have h1 : (halfLineCompactEquiv t : ℝ) - 1 = -(1 / (1 + t.1)) := by
    rw [halfLineCompactEquiv_apply]
    field_simp [hden.ne']
    ring
  rw [Real.dist_eq, h1, abs_neg, abs_of_pos (one_div_pos.2 hden)]
  have hinv : 1 / ε < 1 + t.1 := lt_of_lt_of_le hN (by linarith)
  exact (div_lt_iff₀ hden).2 (by
    calc 1 = ε * (1 / ε) := (mul_one_div_cancel hε.ne').symm
    _ < ε * (1 + t.1) := mul_lt_mul_of_pos_left hinv hε)

/-- Linear isometric equivalence `C_lim([0, ∞), E) ≃ₗᵢ[ℝ] C([0, 1], E)` induced by the
compactification `t ↦ t / (1 + t)`. -/
noncomputable def limitContinuousFunEquivC {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    LimitContinuousFun E ≃ₗᵢ[ℝ] C(Icc (0 : ℝ) 1, E) :=
  LinearIsometryEquiv.symm
    { toFun := fun g ↦
        let φ : Ici (0 : ℝ) → Icc (0 : ℝ) 1 := fun t ↦
          ⟨(halfLineCompactEquiv t : ℝ), (mem_Ico.1 (halfLineCompactEquiv t).2).1,
            (mem_Ico.1 (halfLineCompactEquiv t).2).2.le⟩
        let hφc : Continuous φ :=
          (continuous_subtype_val.comp halfLineCompactEquiv.continuous).subtype_mk _
        { toBCF := _root_.BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ g (φ t))
            (g.continuous.comp hφc) ‖g‖ fun t ↦ g.norm_coe_le_norm (φ t)
          exists_tendsto := ⟨g ⟨1, zero_le_one, le_rfl⟩,
            (g.continuous.tendsto ⟨1, zero_le_one, le_rfl⟩).comp
              tendsto_halfLineCompact_atTop⟩ }
      invFun := fun f ↦
        ⟨fun u ↦ if hu : u.1 < 1 then
            f (halfLineCompactEquiv.symm ⟨u.1, (mem_Icc.1 u.2).1, hu⟩)
          else f.limAtInf, by
          rw [continuous_iff_continuousAt]
          intro u
          by_cases hu : u.1 < 1
          · have hopen : IsOpen { v : Icc (0 : ℝ) 1 | v.1 < 1 } :=
              isOpen_Iio.preimage continuous_subtype_val
            have hcont_sub : Continuous (fun v : { v : Icc (0 : ℝ) 1 // v.1 < 1 } ↦
                f ⟨v.1.1 / (1 - v.1.1),
                  div_nonneg (mem_Icc.1 v.1.2).1 (sub_nonneg.2 (mem_Icc.1 v.1.2).2)⟩) := by
              refine f.toBCF.continuous.comp (Continuous.subtype_mk ?_ _)
              exact (continuous_subtype_val.comp continuous_subtype_val).div
                (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))
                fun v ↦ sub_ne_zero.2 v.2.ne'
            have hcon : ContinuousOn (fun v : Icc (0 : ℝ) 1 ↦
                f ⟨v.1 / (1 - v.1),
                  div_nonneg (mem_Icc.1 v.2).1 (sub_nonneg.2 (mem_Icc.1 v.2).2)⟩)
                { v : Icc (0 : ℝ) 1 | v.1 < 1 } :=
              continuousOn_iff_continuous_domRestrict.2 hcont_sub
            exact (hcon.congr fun v hv ↦ by
              exact dite_eq_left hv).continuousAt (hopen.mem_nhds hu)
          · have hu1 : u.1 = 1 := le_antisymm (mem_Icc.1 u.2).2 (not_lt.1 hu)
            rw [Metric.continuousAt_iff]
            intro ε hε
            obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 f.tendsto_limAtInf) ε hε
            have hT0 : 0 ≤ T.1 := mem_Ici.1 T.2
            let δ : ℝ := 1 / (1 + T.1)
            refine ⟨δ, by positivity, fun v hv ↦ ?_⟩
            have hv_dist : |v.1 - 1| < δ := by
              simpa [Subtype.dist_eq, Real.dist_eq, hu1] using hv
            rw [dite_eq_right hu]
            by_cases hv1 : v.1 < 1
            · have h1v : 0 < 1 - v.1 := sub_pos.2 hv1
              have h1v_lt : 1 - v.1 < δ := by
                have : |v.1 - 1| = 1 - v.1 := by rw [abs_sub_comm, abs_of_pos h1v]
                linarith
              have harg : T.1 ≤ v.1 / (1 - v.1) := by
                rw [le_div_iff₀ h1v]
                have hpos1 : 0 < 1 + T.1 := by linarith
                have hTdelta : T.1 * δ + δ = 1 := by
                  dsimp [δ]; field_simp [hpos1.ne']; ring
                have hle1 : T.1 * (1 - v.1) ≤ T.1 * δ := mul_le_mul_of_nonneg_left h1v_lt.le hT0
                linarith
              rw [dite_eq_left hv1]
              exact hT ⟨v.1 / (1 - v.1), div_nonneg (mem_Icc.1 v.2).1 h1v.le⟩ harg
            · rw [dite_eq_right hv1]
              simpa using hε⟩
      left_inv := fun g ↦ by
        ext u
        by_cases hu : u.1 < 1
        · change (if hu' : u.1 < 1 then _ else _) = g u
          rw [dite_eq_left hu]
          exact DFunLike.congr_arg g (Subtype.ext (congrArg (fun z : Ico (0 : ℝ) 1 ↦ z.1)
            (halfLineCompactEquiv.apply_symm_apply ⟨u.1, (mem_Icc.1 u.2).1, hu⟩)))
        · have hueq : u = ⟨1, zero_le_one, le_rfl⟩ :=
            Subtype.ext (le_antisymm (mem_Icc.1 u.2).2 (not_lt.1 hu))
          change (if hu' : u.1 < 1 then _ else _) = g u
          rw [dite_eq_right hu, hueq]
          exact LimitContinuousFun.limAtInf_eq_of_tendsto
            ((g.continuous.tendsto ⟨1, zero_le_one, le_rfl⟩).comp
              tendsto_halfLineCompact_atTop)
      right_inv := fun f ↦ by
        ext t
        have hlt : (halfLineCompactEquiv t : ℝ) < 1 := (mem_Ico.1 (halfLineCompactEquiv t).2).2
        change (if hu' : (halfLineCompactEquiv t : ℝ) < 1 then _ else _) = f t
        rw [dite_eq_left hlt]
        have heq : (⟨(halfLineCompactEquiv t : ℝ),
            (mem_Ico.1 (halfLineCompactEquiv t).2).1, hlt⟩ : Ico (0 : ℝ) 1) =
            halfLineCompactEquiv t := rfl
        rw [heq, halfLineCompactEquiv.symm_apply_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun g ↦ by
        let φ : Ici (0 : ℝ) → Icc (0 : ℝ) 1 := fun t ↦
          ⟨(halfLineCompactEquiv t : ℝ), (mem_Ico.1 (halfLineCompactEquiv t).2).1,
            (mem_Ico.1 (halfLineCompactEquiv t).2).2.le⟩
        let b : LimitContinuousFun E :=
          { toBCF := _root_.BoundedContinuousFunction.ofNormedAddCommGroup (fun s ↦ g (φ s))
              (g.continuous.comp
                ((continuous_subtype_val.comp halfLineCompactEquiv.continuous).subtype_mk _))
              ‖g‖ fun s ↦ g.norm_coe_le_norm (φ s)
            exists_tendsto := ⟨g ⟨1, zero_le_one, le_rfl⟩,
              (g.continuous.tendsto ⟨1, zero_le_one, le_rfl⟩).comp
                tendsto_halfLineCompact_atTop⟩ }
        change ‖b‖ = ‖g‖
        refine le_antisymm ?_ ?_
        · rw [LimitContinuousFun.norm_le_iff (norm_nonneg g)]
          intro t
          exact g.norm_coe_le_norm (φ t)
        · rw [ContinuousMap.norm_le _ (norm_nonneg b)]
          intro u
          by_cases hu : u.1 < 1
          · let t := halfLineCompactEquiv.symm ⟨u.1, (mem_Icc.1 u.2).1, hu⟩
            have htu : φ t = u := Subtype.ext (congrArg (fun z : Ico (0 : ℝ) 1 ↦ z.1)
              (halfLineCompactEquiv.apply_symm_apply ⟨u.1, (mem_Icc.1 u.2).1, hu⟩))
            refine le_trans ?_ (LimitContinuousFun.norm_apply_le b t)
            change ‖g u‖ ≤ ‖g (φ t)‖
            rw [htu]
          · have hu1 : u = ⟨1, zero_le_one, le_rfl⟩ :=
              Subtype.ext (le_antisymm (mem_Icc.1 u.2).2 (not_lt.1 hu))
            rw [hu1]
            have htend : Tendsto (fun t ↦ ‖g (φ t)‖) atTop
                (𝓝 ‖g ⟨1, zero_le_one, le_rfl⟩‖) :=
              continuous_norm.continuousAt.tendsto.comp
                ((g.continuous.tendsto ⟨1, zero_le_one, le_rfl⟩).comp
                  tendsto_halfLineCompact_atTop)
            refine le_of_tendsto htend (Eventually.of_forall fun t ↦ ?_)
            exact LimitContinuousFun.norm_apply_le b t }

@[simp]
theorem limitContinuousFunEquivC_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : C(Icc (0 : ℝ) 1, E)) (t : Ici (0 : ℝ)) :
    limitContinuousFunEquivC.symm g t = g ⟨t.1 / (1 + t.1), by
      have ht : 0 ≤ t.1 := mem_Ici.1 t.2
      have hden : 0 < 1 + t.1 := by linarith
      exact ⟨div_nonneg ht hden.le, ((div_lt_one hden).2 (by linarith)).le⟩⟩ := by
  dsimp [limitContinuousFunEquivC]; rfl

@[simp]
theorem limitContinuousFunEquivC_apply_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : LimitContinuousFun E) (u : Icc (0 : ℝ) 1) (hu : u.1 < 1) :
    limitContinuousFunEquivC f u = f (halfLineCompactEquiv.symm ⟨u.1, (mem_Icc.1 u.2).1, hu⟩) := by
  change (if hu' : u.1 < 1 then
      f (halfLineCompactEquiv.symm ⟨u.1, (mem_Icc.1 u.2).1, hu'⟩) else f.limAtInf) = _
  exact dite_eq_left hu

@[simp]
theorem limitContinuousFunEquivC_apply_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : LimitContinuousFun E) :
    limitContinuousFunEquivC f 1 = f.limAtInf := by
  change (if hu' : (1 : ℝ) < 1 then
      f (halfLineCompactEquiv.symm ⟨1, zero_le_one, hu'⟩) else f.limAtInf) = f.limAtInf
  exact dite_eq_right (lt_irrefl (1 : ℝ))

/-- `C_lim([0, ∞), E)` is a complete space whenever `E` is complete. -/
noncomputable instance LimitContinuousFun.instCompleteSpace {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] : CompleteSpace (LimitContinuousFun E) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hcbcf : CauchySeq (fun n ↦ (f n).toBCF) :=
      (isometry_iff_dist_eq (f := (LimitContinuousFun.toBCF : LimitContinuousFun E → _))).2
        (fun _ _ ↦ rfl) |>.uniformContinuous.comp_cauchySeq hf
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcbcf
    have hclim : CauchySeq (fun n ↦ (f n).limAtInf) := by
      rw [Metric.cauchySeq_iff] at hf ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle : dist (f m).limAtInf (f n).limAtInf ≤ dist (f m) (f n) :=
        le_of_tendsto ((f m).tendsto_limAtInf.dist (f n).tendsto_limAtInf)
          (Eventually.of_forall fun t ↦ _root_.BoundedContinuousFunction.dist_coe_le_dist t)
      exact hle.trans_lt (hN m hm n hn)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hclim
    have hgl : Tendsto g atTop (𝓝 l) := by
      rw [Metric.tendsto_atTop] at hg hl ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hg (ε / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hl (ε / 3) (by positivity)
      obtain ⟨T, hT⟩ :=
        (Metric.tendsto_atTop.1 (f (max N₁ N₂)).tendsto_limAtInf) (ε / 3) (by positivity)
      refine ⟨T, fun t ht ↦ ?_⟩
      have h1 : dist (g t) (f (max N₁ N₂) t) < ε / 3 := by
        have := _root_.BoundedContinuousFunction.dist_coe_le_dist
          (f := (f (max N₁ N₂)).toBCF) (g := g) t
        rw [dist_comm] at this; exact this.trans_lt (hN₁ _ (le_max_left _ _))
      have h2 : dist (f (max N₁ N₂) t) (f (max N₁ N₂)).limAtInf < ε / 3 := hT t ht
      have h3 : dist (f (max N₁ N₂)).limAtInf l < ε / 3 := hN₂ _ (le_max_right _ _)
      linarith [dist_triangle4 (g t) (f (max N₁ N₂) t) (f (max N₁ N₂)).limAtInf l]
    exact ⟨⟨g, ⟨l, hgl⟩⟩, Metric.tendsto_atTop.2 fun ε hε ↦ (Metric.tendsto_atTop.1 hg) ε hε⟩

end Compactification

/-! ### Weissinger and Banach Fixed-Point Theorems -/

section FixedPoint

/-- **Weissinger's fixed-point theorem** on a nonempty closed subset `M` of a complete metric
space `X`: if `A` maps `M` into `M` and `A^[n]` is `a n`-Lipschitz on `M` for `n ≥ 1` with
`Summable a`, then `A` has a unique fixed point `x ∈ M`, every orbit starting in `M` converges to
`x`, and `dist x (A^[n] x₀) ≤ (∑' k, a (n + k)) * dist (A x₀) x₀` for all `x₀ ∈ M` and `n ≥ 1`. -/
theorem weissinger_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X]
    {M : Set X} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {a : ℕ → ℝ} (ha_nonneg : ∀ n ≥ 1, 0 ≤ a n) (ha_sum : Summable a)
    {A : X → X} (hAM : MapsTo A M M)
    (hLip : ∀ n ≥ 1, ∀ x ∈ M, ∀ y ∈ M, dist (A^[n] x) (A^[n] y) ≤ a n * dist x y) :
    ∃ x ∈ M, A x = x ∧ (∀ y ∈ M, A y = y → y = x) ∧
      (∀ x₀ ∈ M, Tendsto (fun n ↦ A^[n] x₀) atTop (𝓝 x) ∧
        ∀ n ≥ 1, dist x (A^[n] x₀) ≤ (∑' k : ℕ, a (n + k)) * dist (A x₀) x₀) := by
  have hmem_iter : ∀ x₀ ∈ M, ∀ n : ℕ, A^[n] x₀ ∈ M := fun x₀ hx₀ n ↦ hAM.iterate n hx₀
  have hstep_le : ∀ x₀ ∈ M, ∀ n ≥ 1,
      dist (A^[n + 1] x₀) (A^[n] x₀) ≤ a n * dist (A x₀) x₀ := by
    intro x₀ hx₀ n hn
    rw [Function.iterate_succ_apply]
    exact hLip n hn (A x₀) (hAM hx₀) x₀ hx₀
  have horbit_cauchy : ∀ x₀ ∈ M, CauchySeq fun n ↦ A^[n] x₀ := by
    intro x₀ hx₀
    refine cauchySeq_of_summable_dist ?_
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      ((ha_sum.comp_injective (add_left_injective 1)).mul_right (dist (A x₀) x₀))
    rw [Nat.succ_eq_add_one, dist_comm]
    exact hstep_le x₀ hx₀ (n + 1) (Nat.le_add_left 1 n)
  have hconv_of : ∀ x₀ ∈ M, ∃ x ∈ M, A x = x ∧ Tendsto (fun n ↦ A^[n] x₀) atTop (𝓝 x) := by
    intro x₀ hx₀
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (horbit_cauchy x₀ hx₀)
    have hxM : x ∈ M := hM_closed.mem_of_tendsto hx (Eventually.of_forall (hmem_iter x₀ hx₀))
    have hAx_lim : Tendsto (fun n ↦ A (A^[n] x₀)) atTop (𝓝 (A x)) := by
      rw [Metric.tendsto_atTop] at hx ⊢
      intro ε hε
      by_cases ha1 : a 1 = 0
      · obtain ⟨N, _⟩ := hx 1 one_pos
        refine ⟨N, fun n _ ↦ ?_⟩
        have hle := hLip 1 le_rfl (A^[n] x₀) (hmem_iter x₀ hx₀ n) x hxM
        rw [ha1, zero_mul] at hle
        exact hle.trans_lt hε
      · have ha1_pos : 0 < a 1 := lt_of_le_of_ne (ha_nonneg 1 le_rfl) (Ne.symm ha1)
        obtain ⟨N, hN⟩ := hx (ε / a 1) (div_pos hε ha1_pos)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hle := hLip 1 le_rfl (A^[n] x₀) (hmem_iter x₀ hx₀ n) x hxM
        calc dist (A (A^[n] x₀)) (A x) ≤ a 1 * dist (A^[n] x₀) x := by simpa using hle
        _ < a 1 * (ε / a 1) := mul_lt_mul_of_pos_left (hN n hn) ha1_pos
        _ = ε := mul_div_cancel₀ _ ha1_pos.ne'
    have hshift : Tendsto (fun n ↦ A (A^[n] x₀)) atTop (𝓝 x) := by
      simpa only [Function.comp_def, Function.iterate_succ_apply'] using
        hx.comp (tendsto_add_atTop_nat 1)
    exact ⟨x, hxM, tendsto_nhds_unique hAx_lim hshift, hx⟩
  have huniq : ∀ x ∈ M, A x = x → ∀ y ∈ M, A y = y → y = x := by
    intro x hxM hAx y hyM hAy
    have hle : ∀ n ≥ 1, dist y x ≤ a n * dist y x := fun n hn ↦ by
      simpa [Function.iterate_fixed hAx n, Function.iterate_fixed hAy n] using
        hLip n hn y hyM x hxM
    have hmul_zero : Tendsto (fun n ↦ a n * dist y x) atTop (𝓝 0) := by
      simpa using ha_sum.tendsto_atTop_zero.mul tendsto_const_nhds
    exact eq_of_dist_eq_zero (le_antisymm
      (ge_of_tendsto hmul_zero (eventually_atTop.2 ⟨1, hle⟩)) dist_nonneg)
  obtain ⟨x₀, hx₀⟩ := hM_ne
  obtain ⟨x, hxM, hAx, _⟩ := hconv_of x₀ hx₀
  refine ⟨x, hxM, hAx, huniq x hxM hAx, fun z hzM ↦ ?_⟩
  obtain ⟨xz, hxzM, hAxz, htz⟩ := hconv_of z hzM
  rw [huniq x hxM hAx xz hxzM hAxz] at htz
  refine ⟨htz, fun n hn ↦ ?_⟩
  have hpartial : ∀ l : ℕ,
      dist (A^[l + n] z) (A^[n] z) ≤ (∑ k ∈ Finset.range l, a (n + k)) * dist (A z) z := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, add_mul]
      have htri := dist_triangle (A^[l + 1 + n] z) (A^[l + n] z) (A^[n] z)
      have hstep : dist (A^[l + 1 + n] z) (A^[l + n] z) ≤ a (n + l) * dist (A z) z := by
        rw [show l + 1 + n = l + n + 1 by ring, show l + n = n + l by ring]
        exact hstep_le z hzM (n + l) (Nat.le_trans hn (Nat.le_add_right n l))
      linarith
  have hlhs : Tendsto (fun l ↦ dist (A^[l + n] z) (A^[n] z)) atTop (𝓝 (dist x (A^[n] z))) :=
    (htz.comp (tendsto_add_atTop_nat n)).dist tendsto_const_nhds
  have hrhs : Tendsto (fun l ↦ (∑ k ∈ Finset.range l, a (n + k)) * dist (A z) z) atTop
      (𝓝 ((∑' k : ℕ, a (n + k)) * dist (A z) z)) := by
    simpa only [Function.comp_def, add_comm n] using
      ((ha_sum.comp_injective (add_left_injective n)).hasSum.tendsto_sum_nat).mul
        tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hpartial)

/-- **Banach's fixed-point theorem** derived as a specialization of `weissinger_fixed_point`
with `a n = q ^ n` for `q ∈ [0, 1)`. -/
theorem banach_fixed_point_of_weissinger {X : Type*} [MetricSpace X] [CompleteSpace X]
    {M : Set X} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    {A : X → X} (hAM : MapsTo A M M)
    (hLip : ∀ x ∈ M, ∀ y ∈ M, dist (A x) (A y) ≤ q * dist x y) :
    ∃ x ∈ M, A x = x ∧ (∀ y ∈ M, A y = y → y = x) ∧
      (∀ x₀ ∈ M, Tendsto (fun n ↦ A^[n] x₀) atTop (𝓝 x) ∧
        ∀ n ≥ 1, dist x (A^[n] x₀) ≤ (q ^ n / (1 - q)) * dist (A x₀) x₀) := by
  have hLip_iter : ∀ n : ℕ, ∀ x ∈ M, ∀ y ∈ M, dist (A^[n] x) (A^[n] y) ≤ q ^ n * dist x y := by
    intro n
    induction n with
    | zero => intro x _ y _; simp
    | succ n ih =>
      intro x hx y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hLip _ (hAM.iterate n hx) _ (hAM.iterate n hy)).trans
        (mul_le_mul_of_nonneg_left (ih x hx y hy) hq.1)
  obtain ⟨x, hxM, hAx, huniq, hconv⟩ := weissinger_fixed_point hM_ne hM_closed
    (fun n _ ↦ pow_nonneg hq.1 n) (summable_geometric_of_lt_one hq.1 hq.2) hAM
    (fun n _ ↦ hLip_iter n)
  refine ⟨x, hxM, hAx, huniq, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨htend, herr⟩ := hconv x₀ hx₀
  refine ⟨htend, fun n hn ↦ ?_⟩
  have htsum : (∑' k : ℕ, q ^ (n + k)) = q ^ n / (1 - q) := by
    simp_rw [pow_add, tsum_mul_left, tsum_geometric_of_lt_one hq.1 hq.2, div_eq_mul_inv]
  simpa only [htsum] using herr n hn

end FixedPoint

/-! ### Continuous Linear Maps and Operator Norm -/

section OperatorNorm

/-- Equivalence of (i) sequential continuity, (ii) the `ε`-`δ` criterion with `≤`,
(iii) openness of preimages of open sets, and `Continuous` for maps between normed spaces. -/
theorem continuous_tfae_normed {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : X → Y) :
    List.TFAE
      [∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)),
       ∀ x₀ : X, ∀ ε > 0, ∃ δ > 0, ∀ x : X, ‖x - x₀‖ ≤ δ → ‖f x - f x₀‖ ≤ ε,
       ∀ O : Set Y, IsOpen O → IsOpen (f ⁻¹' O),
       Continuous f] := by
  tfae_have 1 → 4 := fun h ↦ continuous_iff_seqContinuous.2 fun u x hx ↦ h u x hx
  tfae_have 4 → 3 := fun h O hO ↦ hO.preimage h
  tfae_have 3 → 2 := by
    intro h x₀ ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 (continuous_def.2 h) x₀ ε hε
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    rw [← dist_eq_norm]
    exact (hball x (by rw [dist_eq_norm]; linarith)).le
  tfae_have 2 → 1 := by
    intro h u x hx
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h x (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hx δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hbound (u n) (by rw [← dist_eq_norm]; exact (hN n hn).le)).trans_lt (half_lt_self hε)
  tfae_finish

/-- Equivalence of continuity everywhere, continuity at `0`, and boundedness for a real linear
map between normed spaces. -/
theorem linearMap_continuous_tfae {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) :
    List.TFAE
      [Continuous T,
       ContinuousAt T 0,
       ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, ‖T x‖ ≤ K * ‖x‖] := by
  tfae_have 1 → 2 := fun h ↦ h.continuousAt
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 h 1 one_pos
    refine ⟨2 / δ, by positivity, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      let y : X := (δ / (2 * ‖x‖)) • x
      have hy_lt : dist y 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hy_norm : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx_pos.ne']
        linarith
      have hTy : ‖T y‖ < 1 := by simpa [dist_zero_right] using hball hy_lt
      have hTy_eq : ‖T y‖ = (δ / (2 * ‖x‖)) * ‖T x‖ := by
        dsimp [y]
        rw [T.map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hTy_eq] at hTy
      calc ‖T x‖ ≤ 1 / (δ / (2 * ‖x‖)) := (le_div_iff₀ (by positivity)).2 (by linarith)
      _ = (2 / δ) * ‖x‖ := by field_simp [hδ.ne', hx_pos.ne']
  tfae_have 3 → 1 := fun ⟨K, _, hK⟩ ↦ (T.mkContinuous K hK).continuous
  tfae_finish

/-- A real linear map between normed spaces is continuous if and only if it is bounded. -/
theorem linearMap_continuous_iff_bounded {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) :
    Continuous T ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, ‖T x‖ ≤ K * ‖x‖ :=
  (linearMap_continuous_tfae T).out 1 3

/-- Infimum characterization of the operator norm. -/
theorem opNorm_eq_sInf {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    ‖T‖ = sInf { K : ℝ | 0 ≤ K ∧ ∀ x : X, ‖T x‖ ≤ K * ‖x‖ } :=
  T.norm_def

/-- Supremum over the closed unit ball characterization of the operator norm. -/
theorem opNorm_eq_sSup_unitClosedBall {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    ‖T‖ = sSup ((fun x : X ↦ ‖T x‖) '' closedBall 0 1) :=
  T.sSup_unitClosedBall_eq_norm.symm

/-- Supremum over the unit sphere characterization of the operator norm. -/
theorem opNorm_eq_sSup_sphere {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    ‖T‖ = sSup ((fun x : X ↦ ‖T x‖) '' sphere 0 1) :=
  T.sSup_sphere_eq_norm.symm

/-- Supremum of `‖T x‖ / ‖x‖` over nonzero vectors equals the operator norm. -/
theorem opNorm_eq_sSup_ratio {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial X] (T : X →L[ℝ] Y) :
    ‖T‖ = sSup ((fun x : X ↦ ‖T x‖ / ‖x‖) '' { x : X | x ≠ 0 }) := by
  symm
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨‖T x₀‖ / ‖x₀‖, ⟨x₀, hx₀, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact T.ratio_le_opNorm x
  · intro r hr
    rw [← T.sSup_sphere_eq_norm] at hr
    obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup
      ((NormedSpace.sphere_nonempty.2 zero_le_one).image _) hr
    have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hxne : x ≠ 0 := fun h0 ↦ by simp [h0] at hxnorm
    exact ⟨‖T x‖ / ‖x‖, ⟨x, hxne, rfl⟩, by simpa [hxnorm] using hrx⟩

end OperatorNorm

/-! ### Fréchet Differentiability and Implicit Function Theorem -/

section FrechetAndIFT

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Explicit `ε`-`λ₀` uniform difference-quotient characterization of Fréchet differentiability. -/
theorem hasFDerivAt_iff_uniform_diffQuot {F : X → Y} {T : X →L[ℝ] Y} {x₀ : X} :
    HasFDerivAt F T x₀ ↔
      ∀ ε > 0, ∃ lam₀ > 0, ∀ lam : ℝ, 0 < lam → lam < lam₀ → ∀ x : X, ‖x‖ ≤ 1 →
        ‖lam⁻¹ • (F (x₀ + lam • x) - F x₀) - T x‖ ≤ ε := by
  constructor
  · intro hf ε hε
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hf
    obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.1 (hf hε)
    refine ⟨δ, hδ, fun lam hlam_pos hlam_lt x hx ↦ ?_⟩
    have hnorm : ‖lam • x‖ < δ := by
      calc ‖lam • x‖ = lam * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
      _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hx hlam_pos.le
      _ < δ := by simpa using hlam_lt
    have h1 := hbound (y := lam • x) (by simpa [dist_zero_right] using hnorm)
    have heq : lam⁻¹ • (F (x₀ + lam • x) - F x₀) - T x =
        lam⁻¹ • (F (x₀ + lam • x) - F x₀ - T (lam • x)) := by
      calc lam⁻¹ • (F (x₀ + lam • x) - F x₀) - T x
          = lam⁻¹ • (F (x₀ + lam • x) - F x₀) - lam⁻¹ • T (lam • x) := by
              rw [T.map_smul, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
        _ = lam⁻¹ • (F (x₀ + lam • x) - F x₀ - T (lam • x)) := (smul_sub _ _ _).symm
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_pos.le)]
    calc lam⁻¹ * ‖F (x₀ + lam • x) - F x₀ - T (lam • x)‖ ≤ lam⁻¹ * (ε * ‖lam • x‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam_pos.le)
    _ = ε * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        field_simp [hlam_pos.ne']
    _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left hx hε.le
  · intro h
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨lam₀, hlam₀, hbound⟩ := h c hc
    refine Metric.eventually_nhds_iff.2 ⟨lam₀, hlam₀, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      let x : X := ‖y‖⁻¹ • y
      have hx_norm : ‖x‖ = 1 := by
        dsimp [x]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hsmul : ‖y‖ • x = y := by
        dsimp [x]
        rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
      have heq : F (x₀ + y) - F x₀ - T y =
          ‖y‖ • (‖y‖⁻¹ • (F (x₀ + ‖y‖ • x) - F x₀) - T x) := by
        rw [hsmul, smul_sub, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul, ← T.map_smul, hsmul]
      rw [heq, norm_smul, Real.norm_of_nonneg hy_pos.le, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hbound ‖y‖ hy_pos hy x hx_norm.le) hy_pos.le

/-- Uniform difference-quotient characterization of Fréchet differentiability along `λ → 0⁺`. -/
theorem hasFDerivAt_iff_tendstoUniformlyOn_diffQuot {F : X → Y} {T : X →L[ℝ] Y} {x₀ : X} :
    HasFDerivAt F T x₀ ↔
      TendstoUniformlyOn (fun (lam : ℝ) (x : X) ↦ lam⁻¹ • (F (x₀ + lam • x) - F x₀))
        T (𝓝[>] (0 : ℝ)) (closedBall (0 : X) 1) := by
  rw [hasFDerivAt_iff_uniform_diffQuot, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨lam₀, hlam₀, hbound⟩ := h (ε / 2) (half_pos hε)
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hlam₀) fun lam hlam x hx ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact (hbound lam hlam.1 hlam.2 x (mem_closedBall_zero_iff.1 hx)).trans_lt (half_lt_self hε)
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h ε hε)
    refine ⟨δ, hδ, fun lam hlam_pos hlam_lt x hx ↦ ?_⟩
    have hmem : lam ∈ ball (0 : ℝ) δ ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hlam_pos.le]; exact hlam_lt,
        hlam_pos⟩
    have hlt := hball hmem x (mem_closedBall_zero_iff.2 hx)
    rw [dist_eq_norm, norm_sub_rev] at hlt
    exact hlt.le

/-- Remainder characterization of Fréchet differentiability. -/
theorem hasFDerivAt_iff_remainder {F : X → Y} {T : X →L[ℝ] Y} {x₀ : X} :
    HasFDerivAt F T x₀ ↔
      ∃ r : X → Y, (∀ h : X, F (x₀ + h) = F x₀ + T h + r h) ∧
        Tendsto (fun h : X ↦ ‖r h‖ / ‖h‖) (𝓝[≠] (0 : X)) (𝓝 0) := by
  constructor
  · intro hf
    refine ⟨fun h ↦ F (x₀ + h) - F x₀ - T h, fun h ↦ ?_, ?_⟩
    · dsimp only
      rw [sub_sub, add_sub_cancel]
    · have hadd : Tendsto (fun h : X ↦ x₀ + h) (𝓝 (0 : X)) (𝓝 x₀) := by
        simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id : Tendsto id (𝓝 (0 : X)) (𝓝 0))
      have ht := (hasFDerivAt_iff_tendsto.1 hf).comp hadd
      simp only [Function.comp_def, add_sub_cancel_left] at ht
      simpa [div_eq_inv_mul] using ht.mono_left nhdsWithin_le_nhds
  · rintro ⟨r, hEq, hr⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hr (Metric.ball_mem_nhds 0 hc))
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun h hh ↦ ?_⟩
    have hdiff : F (x₀ + h) - F x₀ - T h = r h := by
      rw [hEq h, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    rw [hdiff]
    by_cases hh0 : h = 0
    · have hr0 : r 0 = 0 := by
        have h0 := hEq 0
        rw [add_zero, map_zero, add_zero] at h0
        exact left_eq_add.1 h0
      simp [hh0, hr0]
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.2 hh0
      have hdiv : ‖r h‖ / ‖h‖ < c := by
        simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] using
          hball ⟨hh, hh0⟩
      exact ((div_lt_iff₀ hhpos).1 hdiv).le

/-- Characterization of `C¹` at a point: existence of an open neighborhood on which `F` is
differentiable and `fderiv ℝ F` is continuous. -/
theorem contDiffAt_one_iff_hasFDerivAt {F : X → Y} {x₀ : X} :
    ContDiffAt ℝ 1 F x₀ ↔
      ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ (∀ x ∈ U, DifferentiableAt ℝ F x) ∧
        ContinuousOn (fderiv ℝ F) U := by
  rw [contDiffAt_one_iff]
  constructor
  · rintro ⟨f', u, hu, hcont, hderiv⟩
    obtain ⟨U, hUu, hUopen, hx₀U⟩ := _root_.mem_nhds_iff.1 hu
    refine ⟨U, hUopen, hx₀U, fun x hx ↦ (hderiv x (hUu hx)).differentiableAt,
      (hcont.mono hUu).congr fun x hx ↦ (hderiv x (hUu hx)).fderiv⟩
  · rintro ⟨U, hUopen, hx₀U, hdiff, hcont⟩
    exact ⟨fderiv ℝ F, U, hUopen.mem_nhds hx₀U, hcont, fun x hx ↦ (hdiff x hx).hasFDerivAt⟩

/-- Characterization of `C¹` on an open set `U`. -/
theorem contDiffOn_one_iff_hasFDerivAt {F : X → Y} {U : Set X} (hU : IsOpen U) :
    ContDiffOn ℝ 1 F U ↔
      (∀ x ∈ U, DifferentiableAt ℝ F x) ∧ ContinuousOn (fderiv ℝ F) U := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  simp only [Nat.cast_zero, WithTop.zero_ne_top, false_implies, true_and, contDiffOn_zero]
  exact ⟨fun ⟨hd, hc⟩ ↦ ⟨fun x hx ↦ (hd x hx).differentiableAt (hU.mem_nhds hx), hc⟩,
    fun ⟨hd, hc⟩ ↦ ⟨fun x hx ↦ (hd x hx).differentiableWithinAt, hc⟩⟩

/-- A map `F : X → Y` is regular at `x₀` if it is Fréchet differentiable at `x₀` and its
Fréchet derivative at `x₀` is surjective. -/
def IsRegularAt (F : X → Y) (x₀ : X) : Prop :=
  DifferentiableAt ℝ F x₀ ∧ Function.Surjective (fderiv ℝ F x₀)

/-- Characterization of `IsRegularAt` in terms of `HasFDerivAt` and full range `Set.univ`. -/
theorem isRegularAt_iff {F : X → Y} {x₀ : X} :
    IsRegularAt F x₀ ↔ ∃ T : X →L[ℝ] Y, HasFDerivAt F T x₀ ∧ Set.range T = Set.univ := by
  constructor
  · rintro ⟨hd, hsurj⟩
    exact ⟨fderiv ℝ F x₀, hd.hasFDerivAt, Set.range_eq_univ.2 hsurj⟩
  · rintro ⟨T, hT, hrange⟩
    refine ⟨hT.differentiableAt, ?_⟩
    rw [hT.fderiv]
    exact Set.range_eq_univ.1 hrange

/-- **Implicit function theorem ($C^1$)** on Banach spaces: if `F : X × Y → Z` is `C¹` on a
neighborhood `G` of `(x₀, y₀)` with `F (x₀, y₀) = 0` and partial derivative
`F_y(x₀, y₀) : Y →L[ℝ] Z` a linear homeomorphism (`IsInvertible`), then there exist an open
neighborhood `U` of `x₀` and a `C¹` map `y : X → Y` on `U` satisfying `y x₀ = y₀`, `(x, y x) ∈ G`,
`F (x, y x) = 0`, invertibility of `F_y(x, y x)`, and
`fderiv ℝ y x = -(F_y(x, y x))⁻¹ ∘L F_x(x, y x)` for all `x ∈ U`. -/
theorem implicit_function_c1 [CompleteSpace X] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : X × Y → Z} {G : Set (X × Y)} {x₀ : X} {y₀ : Y}
    (hG : G ∈ 𝓝 (x₀, y₀)) (hF : ContDiffOn ℝ 1 F G) (hF0 : F (x₀, y₀) = 0)
    (hFy : (fderiv ℝ F (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible) :
    ∃ (U : Set X) (y : X → Y), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 y U ∧ y x₀ = y₀ ∧
      (∀ x ∈ U, (x, y x) ∈ G) ∧ (∀ x ∈ U, F (x, y x) = 0) ∧
      (∀ x ∈ U, (fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible) ∧
      (∀ x ∈ U, fderiv ℝ y x =
        -(fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inr ℝ X Y).inverse ∘L
          (fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inl ℝ X Y)) := by
  let G₀ : Set (X × Y) := interior G
  have hG₀_open : IsOpen G₀ := isOpen_interior
  have h₀ : (x₀, y₀) ∈ G₀ := mem_interior_iff_mem_nhds.2 hG
  have hF₀ : ContDiffOn ℝ 1 F G₀ := hF.mono interior_subset
  obtain ⟨U₁, hU₁_open, hx₀U₁, hy₁⟩ :=
    hF₀.exists_isOpen_contDiffOn_implicitFunction hG₀_open h₀ one_ne_zero hFy
  let y : X → Y := (hF₀.contDiffAt (hG₀_open.mem_nhds h₀)).implicitFunction one_ne_zero hFy
  have hy₀ : y x₀ = y₀ :=
    (hF₀.contDiffAt (hG₀_open.mem_nhds h₀)).implicitFunction_apply_self one_ne_zero hFy
  have hev_eq : ∀ᶠ x in 𝓝 x₀, F (x, y x) = 0 := by
    simpa [hF0] using
      (hF₀.contDiffAt (hG₀_open.mem_nhds h₀)).eventually_apply_implicitFunction one_ne_zero hFy
  have hy_cont : ContinuousAt y x₀ := hy₁.continuousOn.continuousAt (hU₁_open.mem_nhds hx₀U₁)
  have hpair_cont : ContinuousAt (fun x ↦ (x, y x)) x₀ := continuousAt_id.prodMk hy_cont
  have hpair_tend : Tendsto (fun x ↦ (x, y x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
    simpa [hy₀] using hpair_cont.tendsto
  have hev_mem : ∀ᶠ x in 𝓝 x₀, (x, y x) ∈ G₀ := hpair_tend (hG₀_open.mem_nhds h₀)
  have hfderiv_cont : ContinuousAt (fderiv ℝ F) (x₀, y₀) :=
    ((contDiffOn_one_iff_hasFDerivAt hG₀_open).1 hF₀).2.continuousAt (hG₀_open.mem_nhds h₀)
  have hcomp_cont : Continuous (fun S : X × Y →L[ℝ] Z ↦ S ∘L ContinuousLinearMap.inr ℝ X Y) :=
    continuous_id.clm_comp continuous_const
  have hev_inv : ∀ᶠ x in 𝓝 x₀,
      (fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible :=
    (hcomp_cont.continuousAt.tendsto.comp (hfderiv_cont.tendsto.comp hpair_tend)).eventually
      hFy.eventually_nhds
  have hev_all : ∀ᶠ x in 𝓝 x₀,
      x ∈ U₁ ∧ (x, y x) ∈ G₀ ∧ F (x, y x) = 0 ∧
        (fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible :=
    Filter.inter_mem (hU₁_open.mem_nhds hx₀U₁)
      (Filter.inter_mem hev_mem (Filter.inter_mem hev_eq hev_inv))
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := _root_.mem_nhds_iff.1 hev_all
  refine ⟨U, y, hU_open, hx₀U, hy₁.mono (fun x hx ↦ (hU_sub hx).1), hy₀,
    fun x hx ↦ interior_subset (hU_sub hx).2.1, fun x hx ↦ (hU_sub hx).2.2.1,
    fun x hx ↦ (hU_sub hx).2.2.2, fun x hx ↦ ?_⟩
  have hconst : (fun z ↦ F (z, y z)) =ᶠ[𝓝 x] fun _ ↦ (0 : Z) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx) fun z hz ↦ (hU_sub hz).2.2.1
  have hderiv_zero : HasFDerivAt (fun z ↦ F (z, y z)) (0 : X →L[ℝ] Z) x :=
    (hasFDerivAt_const (0 : Z) x).congr_of_eventuallyEq hconst
  have hF_diff : DifferentiableAt ℝ F (x, y x) :=
    ((contDiffOn_one_iff_hasFDerivAt hG₀_open).1 hF₀).1 _ (hU_sub hx).2.1
  have hy_diff : DifferentiableAt ℝ y x :=
    ((contDiffOn_one_iff_hasFDerivAt hU₁_open).1 hy₁).1 x (hU_sub hx).1
  have hzero : fderiv ℝ F (x, y x) ∘L (ContinuousLinearMap.id ℝ X).prod (fderiv ℝ y x) = 0 :=
    (hF_diff.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk hy_diff.hasFDerivAt)).unique hderiv_zero
  let Fx : X →L[ℝ] Z := fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inl ℝ X Y
  let Fy : Y →L[ℝ] Z := fderiv ℝ F (x, y x) ∘L ContinuousLinearMap.inr ℝ X Y
  have hlin : Fx + Fy ∘L fderiv ℝ y x = 0 := by
    ext v
    have hv := DFunLike.congr_fun hzero v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hv
    have hsplit : (v, fderiv ℝ y x v) =
        ContinuousLinearMap.inl ℝ X Y v + ContinuousLinearMap.inr ℝ X Y (fderiv ℝ y x v) := by
      ext <;> simp
    rw [hsplit, (fderiv ℝ F (x, y x)).map_add] at hv
    simpa [Fx, Fy] using hv
  have hFy_eq : Fy ∘L fderiv ℝ y x = -Fx := eq_neg_of_add_eq_zero_right hlin
  calc
    fderiv ℝ y x = (Fy.inverse ∘L Fy) ∘L fderiv ℝ y x := by
      rw [(hU_sub hx).2.2.2.inverse_comp_self, ContinuousLinearMap.id_comp]
    _ = Fy.inverse ∘L (Fy ∘L fderiv ℝ y x) := ContinuousLinearMap.comp_assoc _ _ _
    _ = Fy.inverse ∘L (-Fx) := by rw [hFy_eq]
    _ = -Fy.inverse ∘L Fx := by ext v; simp

end FrechetAndIFT

/-! ### Convex Sets and Convex Functions -/

section Convexity

/-- **Supporting hyperplane theorem** at a frontier point of a closed convex set in a
finite-dimensional real inner-product space (in particular `EuclideanSpace ℝ (Fin n)`). -/
theorem supporting_hyperplane_frontier_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E}
    (hM_conv : Convex ℝ M) (hM_closed : IsClosed M) {x₀ : E} (hx₀ : x₀ ∈ frontier M) :
    ∃ a : E, a ≠ 0 ∧ ∀ x ∈ M, ⟪a, x₀⟫ ≤ ⟪a, x⟫ := by
  have hx₀_not_int : x₀ ∉ interior M := hx₀.2
  have hseq_not : ∀ k : ℕ, ∃ y : E, dist y x₀ < (1 : ℝ) / ((k : ℝ) + 1) ∧ y ∉ M := by
    intro k
    by_contra hsub
    push Not at hsub
    exact hx₀_not_int (mem_interior.2 ⟨ball x₀ (1 / ((k : ℝ) + 1)), fun y hy ↦ hsub y hy,
      isOpen_ball, mem_ball_self (by positivity)⟩)
  choose y hy_dist hy_not using hseq_not
  have hy_tend : Tendsto y atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ (hy_dist k).trans_le ?_⟩
    have hcast : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact (one_div_le_one_div_of_le (by positivity) hcast).trans hK.le
  have hsep : ∀ k : ℕ, ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ M, ⟪u, y k⟫ < ⟪u, x⟫ := by
    intro k
    obtain ⟨f, s, hfs1, hfs2⟩ := geometric_hahn_banach_point_closed hM_conv hM_closed (hy_not k)
    let w : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfw : ∀ z : E, f z = ⟪w, z⟫ := fun z ↦ (InnerProductSpace.toDual_symm_apply).symm
    have hx₀M : x₀ ∈ M := by rw [← hM_closed.closure_eq]; exact hx₀.1
    have hw_ne : w ≠ 0 := by
      intro hw
      have h1 : ⟪w, y k⟫ < s := by simpa [hfw] using hfs1
      have h2 : s < ⟪w, x₀⟫ := by simpa [hfw] using hfs2 x₀ hx₀M
      simp [hw] at h1 h2
      linarith
    refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw_ne, fun x hx ↦ ?_⟩
    have h1 : ⟪w, y k⟫ < s := by simpa [hfw] using hfs1
    have h2 : s < ⟪w, x⟫ := by simpa [hfw] using hfs2 x hx
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_lt_mul_of_pos_left (h1.trans h2) (inv_pos.2 (norm_pos_iff.2 hw_ne))
  choose u hu_norm hu_lt using hsep
  obtain ⟨a, ha_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    fun k ↦ mem_sphere_zero_iff_norm.2 (hu_norm k)
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ha_mem
  refine ⟨a, fun ha0 ↦ by simp [ha0] at ha_norm, fun x hx ↦ ?_⟩
  exact le_of_tendsto_of_tendsto (hφ_tend.inner (hy_tend.comp hφ_mono.tendsto_atTop))
    (hφ_tend.inner tendsto_const_nhds) (Eventually.of_forall fun k ↦ (hu_lt (φ k) x hx).le)

/-- Epigraph of `f` on `X`, ordered as pairs `(α, x) ∈ ℝ × E` with `x ∈ X` and `f x ≤ α`. -/
def epigraph {E : Type*} (X : Set E) (f : E → ℝ) : Set (ℝ × E) :=
  { p | p.2 ∈ X ∧ f p.2 ≤ p.1 }

/-- Membership characterization for `epigraph`. -/
@[simp]
theorem mem_epigraph_iff {E : Type*} {X : Set E} {f : E → ℝ} {p : ℝ × E} :
    p ∈ epigraph X f ↔ p.2 ∈ X ∧ f p.2 ≤ p.1 := Iff.rfl

/-- A function is convex on `X` if and only if its epigraph is a convex subset of `ℝ × E`. -/
theorem convexOn_iff_convex_epigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {f : E → ℝ} :
    ConvexOn ℝ X f ↔ Convex ℝ (epigraph X f) := by
  constructor
  · intro hf p hp q hq a b ha hb hab
    refine ⟨hf.1 hp.1 hq.1 ha hb hab, ?_⟩
    have hj := hf.2 hp.1 hq.1 ha hb hab
    simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hj ⊢
    exact hj.trans (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
      (mul_le_mul_of_nonneg_left hq.2 hb))
  · intro hepi
    refine ⟨fun x hx y hy a b ha hb hab ↦
        (hepi (x := (f x, x)) ⟨hx, le_rfl⟩ (y := (f y, y)) ⟨hy, le_rfl⟩ ha hb hab).1, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa only [mem_epigraph_iff, Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add,
      smul_eq_mul] using
      (hepi (x := (f x, x)) ⟨hx, le_rfl⟩ (y := (f y, y)) ⟨hy, le_rfl⟩ ha hb hab).2

/-- Jensen's inequality characterization of convexity on `X`. -/
theorem convexOn_iff_jensen {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {f : E → ℝ} :
    ConvexOn ℝ X f ↔ Convex ℝ X ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ lam ∈ Icc (0 : ℝ) 1,
        f (lam • x + (1 - lam) • y) ≤ lam * f x + (1 - lam) * f y := by
  constructor
  · intro hf
    exact ⟨hf.1, fun x hx y hy lam hlam ↦ hf.2 hx hy hlam.1 (sub_nonneg.2 hlam.2) (by ring)⟩
  · rintro ⟨hX, hj⟩
    refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simpa only [smul_eq_mul] using hj x hx y hy a ⟨ha, by linarith⟩

/-- A convex function on an open set `X` is continuous at `x₀ ∈ X` if and only if it is bounded
above on some neighborhood of `x₀`. -/
theorem convexOn_continuousAt_iff_bddAbove_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (hX : IsOpen X) {f : E → ℝ} (hf : ConvexOn ℝ X f)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    ContinuousAt f x₀ ↔ ∃ U ∈ 𝓝 x₀, BddAbove (f '' U) := by
  constructor
  · intro hcont
    refine ⟨f ⁻¹' Iio (f x₀ + 1), hcont.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)),
      ⟨f x₀ + 1, ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.le
  · rintro ⟨U, hU, M, hM⟩
    have hbdd : (𝓝 x₀).IsBoundedUnder (· ≤ ·) f :=
      ⟨M, Filter.eventually_map.2 (Filter.eventually_of_mem hU fun x hx ↦
        hM (mem_image_of_mem f hx))⟩
    have hcontOn : ContinuousOn f X := by
      have htfae : (∃ x₀ ∈ X, (𝓝 x₀).IsBoundedUnder (· ≤ ·) f) ↔ ContinuousOn f X :=
        (hf.continuousOn_tfae hX ⟨x₀, hx₀⟩).out 4 2
      exact htfae.mp ⟨x₀, hx₀, hbdd⟩
    exact hcontOn.continuousAt (hX.mem_nhds hx₀)

end Convexity

end Papers.arxiv_2503_07134

end
