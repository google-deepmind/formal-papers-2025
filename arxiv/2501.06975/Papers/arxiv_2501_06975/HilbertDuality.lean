module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_06975.Defs

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Rockafellar

/-!
# Hilbert-Space Convex Duality, One-Dimensional Construction, and 2D FOC

Formalization of Sections 2.2–2.3 of *Monotone Curve Estimation via Convex Duality*
(`arXiv:2501.06975v2`): Proposition `classicconvex` and Case-1 note 1 with sharp repairs,
Remark `construction2`, 2D duality loss, `\eqref{foc2}`, the Moreau envelope identity
$(f + q)^* = f^* \square q$, and Case-1 note 2a with its sharp repair under mutual conjugacy.

## Main declarations

- `Papers.arxiv_2501_06975.isSetMonotone_contactSetH`, `isMaximalMonotone_subdifferential`,
  `isMutuallyConjugate_iff_isMaximalMonotone_contactSetH`,
  `isMaximalMonotone_contactSetH_iff_diagSumH_eq_univ`,
  `classicconvex_not_contained_in_contactSetH`,
  `exists_isProperLscConvex_subset_contactSetH_of_isCyclicallyMonotone`,
  `exists_isProperLscConvex_subset_contactSetH_real`.
- `Papers.arxiv_2501_06975.construction2`.
- `Papers.arxiv_2501_06975.mem_subdifferential_add_quadHalf_iff`, `foc2_mem_subdifferential`,
  `foc2_eq_curveFromTuple`, `fenchelConjugate_add_quadHalf`,
  `exists_isInDuality_two_proximal_not_lossH_zero`, `bijOn_curveFromTuple_zeroSetGamma_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

/-! ### Private `EReal` and Hilbert-space duality helpers -/

section Helpers

private lemma coe_add_coe_sub_coe {a b : ℝ} {u : EReal} :
    (u + (b : EReal)) - (a : EReal) = (u - (a : EReal)) + (b : EReal) := by
  cases u using EReal.rec with | bot => simp | top => simp | coe r => norm_cast; ring

private lemma add_coe_cancel_right {u v : EReal} {c : ℝ}
    (h : u + (c : EReal) = v + (c : EReal)) : u = v := by
  have h' := congrArg (· + ((-c : ℝ) : EReal)) h
  rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
    add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h'

private lemma coe_real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma eq_proximalMap_one_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : IsProperLscConvex f)
    {x s : H} :
    x = TauCeti.proximalMap f 1 s ↔ s - x ∈ TauCeti.subdifferential (innerₗ H) f x := by
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf.isProper hf.convex_epigraph
      hf.lowerSemicontinuous one_pos,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf.isProper hf.convex_epigraph
      one_pos, NNReal.coe_one, inv_one, one_smul]

private lemma fenchelConjugate_le_of_dualityH {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} (hfg : IsDualityH f g) :
    TauCeti.fenchelConjugate (innerₗ H) f ≤ g := by
  rw [isDualityH_def] at hfg; intro y
  refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
  rw [innerₗ_apply_apply]
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · simp [hfx]
  · rw [EReal.sub_le_iff_le_add (.inl (hfg.1.ne_bot x)) (.inl hfx), add_comm]
    exact hfg.2.2 x y

private lemma exists_coe_of_mem_contactSetH {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} (hf : IsProperLscConvex f)
    (hg : IsProperLscConvex g) {x y : H} (hmem : (x, y) ∈ contactSetH f g) :
    ∃ a b : ℝ, f x = (a : EReal) ∧ g y = (b : EReal) ∧ a + b = ⟪x, y⟫_ℝ := by
  rw [mem_contactSetH_iff] at hmem
  have hfx_top : f x ≠ ⊤ := fun ht ↦
    EReal.top_ne_coe _ ((EReal.top_add_of_ne_bot (hg.ne_bot y)).symm.trans (ht ▸ hmem))
  have hgy_top : g y ≠ ⊤ := fun ht ↦
    EReal.top_ne_coe _ ((EReal.add_top_of_ne_bot (hf.ne_bot x)).symm.trans (ht ▸ hmem))
  refine ⟨(f x).toReal, (g y).toReal, (EReal.coe_toReal hfx_top (hf.ne_bot x)).symm,
    (EReal.coe_toReal hgy_top (hg.ne_bot y)).symm, ?_⟩
  rw [← EReal.coe_eq_coe_iff, EReal.coe_add, EReal.coe_toReal hfx_top (hf.ne_bot x),
    EReal.coe_toReal hgy_top (hg.ne_bot y)]
  exact hmem

private lemma eq_add_const_of_subdifferential_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ₁ φ₂ : H → EReal}
    (h₁ : IsProperLscConvex φ₁) (h₂ : IsProperLscConvex φ₂)
    (heq : TauCeti.subdifferential (innerₗ H) φ₁ = TauCeti.subdifferential (innerₗ H) φ₂) :
    ∃ C : ℝ, ∀ x : H, φ₁ x = φ₂ x + (C : EReal) := by
  have hprox : ∀ x : H, TauCeti.proximalMap φ₁ 1 x = TauCeti.proximalMap φ₂ 1 x := fun x ↦ by
    rw [eq_proximalMap_one_iff h₂, ← heq, ← eq_proximalMap_one_iff h₁]
  let d : H → ℝ := TauCeti.moreauEnvelope φ₁ 1 - TauCeti.moreauEnvelope φ₂ 1
  have hd_has : ∀ x : H, HasFDerivAt d 0 x := fun x ↦ by
    have hg1 := (TauCeti.hasGradientAt_moreauEnvelope h₁.isProper h₁.convex_epigraph
      h₁.lowerSemicontinuous one_pos x).hasFDerivAt
    have hg2 := (TauCeti.hasGradientAt_moreauEnvelope h₂.isProper h₂.convex_epigraph
      h₂.lowerSemicontinuous one_pos x).hasFDerivAt
    simp only [NNReal.coe_one, inv_one, one_smul] at hg1 hg2
    rw [hprox x] at hg1; simpa only [sub_self] using hg1.sub hg2
  let C : ℝ := d 0
  have hmy : TauCeti.moreauYosida φ₁ 1 = fun x ↦ TauCeti.moreauYosida φ₂ 1 x + (C : EReal) := by
    funext x
    rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida h₁.isProper h₁.convex_epigraph
        h₁.lowerSemicontinuous one_pos x,
      ← TauCeti.coe_moreauEnvelope_eq_moreauYosida h₂.isProper h₂.convex_epigraph
        h₂.lowerSemicontinuous one_pos x, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hc := is_const_of_fderiv_eq_zero (fun z ↦ (hd_has z).differentiableAt)
      (fun z ↦ (hd_has z).fderiv) x 0
    change TauCeti.moreauEnvelope φ₁ 1 x - TauCeti.moreauEnvelope φ₂ 1 x = C at hc; linarith
  let q : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  have hq_conj : ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) q y = q y := fun y ↦ by
    rw [TauCeti.fenchelConjugate_half_mul_norm_sq one_pos y]; norm_num [q]
  have hconj : TauCeti.fenchelConjugate (innerₗ H) φ₁ =
      fun y ↦ TauCeti.fenchelConjugate (innerₗ H) φ₂ y + ((-C : ℝ) : EReal) := by
    funext y
    have hmy_conj := congrArg (fun u ↦ TauCeti.fenchelConjugate (innerₗ H) u y) hmy
    have hmy_ic : ∀ φ : H → EReal, TauCeti.moreauYosida φ 1 = TauCeti.infimalConv φ q :=
      fun φ ↦ funext fun x ↦ by
        rw [TauCeti.moreauYosida_eq_infimalConv φ one_pos x]
        congr 2; funext z; congr 1; simp; ring
    rw [TauCeti.fenchelConjugate_add_const, hmy_ic φ₁, hmy_ic φ₂,
      TauCeti.fenchelConjugate_infimalConv (innerₗ H) h₁.isProper (TauCeti.isProper_coe _) y,
      TauCeti.fenchelConjugate_infimalConv (innerₗ H) h₂.isProper (TauCeti.isProper_coe _) y,
      hq_conj y, coe_add_coe_sub_coe] at hmy_conj
    simpa only [sub_eq_add_neg, EReal.coe_neg] using add_coe_cancel_right hmy_conj
  refine ⟨C, fun x ↦ ?_⟩
  have hfm₁ := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    h₁.convex_epigraph h₁.lowerSemicontinuous h₁.ne_bot
  have hfm₂ := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    h₂.convex_epigraph h₂.lowerSemicontinuous h₂.ne_bot
  have hstep := congrFun (congrArg (TauCeti.fenchelConjugate (innerₗ H)) hconj) x
  rw [hfm₁, TauCeti.fenchelConjugate_add_const, congrFun hfm₂ x] at hstep
  simpa only [sub_eq_add_neg, EReal.coe_neg, neg_neg] using hstep

end Helpers

/-! ### Section 2.2: Proposition `classicconvex` and Sharp Repairs -/

section ClassicConvex

/-- The Legendre–Fenchel conjugate of a functional in $\mathcal{A}(H)$ belongs to $\mathcal{A}(H)$
on any Hilbert space $H$. -/
theorem isProperLscConvex_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : IsProperLscConvex f) :
    IsProperLscConvex (TauCeti.fenchelConjugate (innerₗ H) f) :=
  isProperLscConvex_iff.mpr
    ⟨TauCeti.isProper_fenchelConjugate_innerₗ hf.isProper hf.convex_epigraph
        hf.lowerSemicontinuous,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f⟩

/-- For any duality pair `(f, g)` (`IsDualityH f g`), `contactSetH f g` is monotone. -/
theorem isSetMonotone_contactSetH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H → EReal} (hfg : IsDualityH f g) :
    MonotoneOperator.IsSetMonotone (toSetOp (contactSetH f g)) := by
  rw [isDualityH_def] at hfg; intro x₁ x₂ y₁ y₂ hy₁ hy₂; rw [mem_toSetOp_iff] at hy₁ hy₂
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := exists_coe_of_mem_contactSetH hfg.1 hfg.2.1 hy₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := exists_coe_of_mem_contactSetH hfg.1 hfg.2.1 hy₂
  have h12 : ⟪x₁, y₂⟫_ℝ ≤ a₁ + b₂ := by
    have h := hfg.2.2 x₁ y₂; rwa [ha₁, hb₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have h21 : ⟪x₂, y₁⟫_ℝ ≤ a₂ + b₁ := by
    have h := hfg.2.2 x₂ y₁; rwa [ha₂, hb₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith

/-- The contact set $\Gamma_{f, f^*}$ coincides with the graph of $\partial f$. -/
theorem contactSetH_fenchelConjugate_eq_graph_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) :
    contactSetH f (TauCeti.fenchelConjugate (innerₗ H) f) =
      MonotoneOperator.graph (TauCeti.subdifferential (innerₗ H) f) := by
  ext ⟨x, y⟩; rw [mem_contactSetH_iff, MonotoneOperator.mem_graph_iff,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply]

/-- Viewing `contactSetH f (f^*)` as a set-valued operator recovers `TauCeti.subdifferential`. -/
theorem toSetOp_contactSetH_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) :
    toSetOp (contactSetH f (TauCeti.fenchelConjugate (innerₗ H) f)) =
      TauCeti.subdifferential (innerₗ H) f := by
  funext x; ext y; rw [mem_toSetOp_iff, mem_contactSetH_iff,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply]

/-- For $f \in \mathcal{A}(H)$ on a Hilbert space, $(\partial f^*)^{-1} = \partial f$. -/
theorem opInv_subdifferential_fenchelConjugate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : IsProperLscConvex f) :
    MonotoneOperator.opInv
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f)) =
      TauCeti.subdifferential (innerₗ H) f := by
  funext x; ext y
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot
  rw [MonotoneOperator.mem_opInv_iff, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, hfm, innerₗ_apply_apply,
    innerₗ_apply_apply, add_comm, real_inner_comm]

/-- Rockafellar's maximal monotonicity theorem: $\partial f$ is maximally monotone for any
$f \in \mathcal{A}(H)$ on a Hilbert space $H$. -/
theorem isMaximalMonotone_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : IsProperLscConvex f) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) f) :=
  (MonotoneOperator.isSetMonotone_subdifferential f).isMaximalMonotone_of_surjective_id_add
    fun y ↦ ⟨TauCeti.proximalMap f 1 y, by
      simpa using TauCeti.smul_sub_proximalMap_mem_subdifferential hf.isProper hf.convex_epigraph
        hf.lowerSemicontinuous one_pos y⟩

private lemma toSetOp_contactSetH_subset_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f g : H → EReal} (hfg : IsDualityH f g) (x : H) :
    toSetOp (contactSetH f g) x ⊆ TauCeti.subdifferential (innerₗ H) f x := by
  have hfg' := (isDualityH_def f g).mp hfg
  intro y hy; rw [mem_toSetOp_iff, mem_contactSetH_iff] at hy
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply]
  have hfy : (⟪x, y⟫_ℝ : EReal) ≤ f x + TauCeti.fenchelConjugate (innerₗ H) f y := by
    have h := TauCeti.le_add_fenchelConjugate (innerₗ H) (hfg'.1.ne_bot x)
      (TauCeti.fenchelConjugate_ne_bot (innerₗ H) hfg'.1.exists_ne_top.choose_spec y)
    rwa [innerₗ_apply_apply] at h
  exact le_antisymm (hy ▸ add_le_add le_rfl (fenchelConjugate_le_of_dualityH hfg y)) hfy

private lemma toSetOp_contactSetH_eq_subdifferential_of_isMaximal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal} (hfg : IsDualityH f g)
    (hmax : MonotoneOperator.IsMaximalMonotone (toSetOp (contactSetH f g))) :
    toSetOp (contactSetH f g) = TauCeti.subdifferential (innerₗ H) f := by
  funext x; ext y
  exact ⟨fun hy ↦ toSetOp_contactSetH_subset_subdifferential hfg x hy, fun hy ↦
    hmax.mem_of_monotone fun x' y' hy' ↦ (MonotoneOperator.isSetMonotone_subdifferential f)
      hy (toSetOp_contactSetH_subset_subdifferential hfg x' hy')⟩

private lemma isDualityH_swap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H → EReal} (hfg : IsDualityH f g) : IsDualityH g f := by
  rw [isDualityH_def] at hfg ⊢
  exact ⟨hfg.2.1, hfg.1, fun x y ↦ by rw [real_inner_comm, add_comm]; exact hfg.2.2 y x⟩

private lemma opInv_toSetOp_contactSetH {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g : H → EReal) :
    MonotoneOperator.opInv (toSetOp (contactSetH f g)) = toSetOp (contactSetH g f) := by
  funext y; ext x
  simp only [MonotoneOperator.mem_opInv_iff, mem_toSetOp_iff, mem_contactSetH_iff, add_comm,
    real_inner_comm]

/-- Part of Proposition `classicconvex`: for `(f, g)` in duality, `f` and `g` are mutually
conjugate if and only if `contactSetH f g` is maximally monotone. -/
theorem isMutuallyConjugate_iff_isMaximalMonotone_contactSetH {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → EReal} (hfg : IsDualityH f g) :
    IsMutuallyConjugate f g ↔ MonotoneOperator.IsMaximalMonotone (toSetOp (contactSetH f g)) := by
  have hfg' := (isDualityH_def f g).mp hfg
  constructor
  · intro hmc; rw [isMutuallyConjugate_def] at hmc
    rw [← hmc.1, toSetOp_contactSetH_fenchelConjugate]
    exact isMaximalMonotone_subdifferential hfg'.1
  · intro hmax
    have hA_eq := toSetOp_contactSetH_eq_subdifferential_of_isMaximal hfg hmax
    have hB_eq := toSetOp_contactSetH_eq_subdifferential_of_isMaximal (isDualityH_swap hfg)
      (by rw [← opInv_toSetOp_contactSetH f g]; exact hmax.opInv)
    have hsub_eq : TauCeti.subdifferential (innerₗ H) g =
        TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) := by
      rw [← hB_eq, ← opInv_toSetOp_contactSetH f g, hA_eq]
      symm; simpa using congrArg MonotoneOperator.opInv
        (opInv_subdifferential_fenchelConjugate hfg'.1)
    obtain ⟨C, hC⟩ := eq_add_const_of_subdifferential_eq hfg'.2.1
      (isProperLscConvex_fenchelConjugate hfg'.1) hsub_eq
    obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hmax.graph_nonempty
    rw [MonotoneOperator.mem_graph_iff] at hp₀
    have hp₀_f := toSetOp_contactSetH_subset_subdifferential hfg x₀ hp₀
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply] at hp₀_f
    rw [mem_toSetOp_iff] at hp₀
    obtain ⟨a₀, b₀, ha₀, hb₀, _⟩ := exists_coe_of_mem_contactSetH hfg'.1 hfg'.2.1 hp₀
    rw [mem_contactSetH_iff] at hp₀
    have hC_zero : C = 0 := by
      have hsum : TauCeti.fenchelConjugate (innerₗ H) f y₀ + (a₀ : EReal) =
          (b₀ : EReal) + (a₀ : EReal) := by
        rw [add_comm _ (a₀ : EReal), add_comm (b₀ : EReal), ← ha₀, ← hb₀, hp₀_f, hp₀]
      have hfstar := add_coe_cancel_right hsum
      have h0 := hC y₀
      rw [hb₀, hfstar, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h0; linarith
    have hg_eq : TauCeti.fenchelConjugate (innerₗ H) f = g := by
      funext y; rw [hC y, hC_zero, EReal.coe_zero, add_zero]
    rw [isMutuallyConjugate_def]
    exact ⟨hg_eq, hg_eq ▸ TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hfg'.1.convex_epigraph hfg'.1.lowerSemicontinuous hfg'.1.ne_bot⟩

/-- Minty surjectivity part of Proposition `classicconvex`: `contactSetH f g` is maximally
monotone if and only if its diagonal image `diagSumH (contactSetH f g)` is all of `H`. -/
theorem isMaximalMonotone_contactSetH_iff_diagSumH_eq_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → EReal} (hfg : IsDualityH f g) :
    MonotoneOperator.IsMaximalMonotone (toSetOp (contactSetH f g)) ↔
      diagSumH (contactSetH f g) = Set.univ := by
  constructor
  · intro hmax; refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨x, hx⟩ := hmax.surjective_id_add z
    rw [mem_diagSumH_iff]; exact ⟨(x, z - x), mem_toSetOp_iff.mp hx, add_sub_cancel x z⟩
  · intro hdiag
    refine (isSetMonotone_contactSetH hfg).isMaximalMonotone_of_surjective_id_add fun z ↦ ?_
    have hz : z ∈ diagSumH (contactSetH f g) := by rw [hdiag]; trivial
    rw [mem_diagSumH_iff] at hz; obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hz
    exact ⟨x, by simpa [mem_toSetOp_iff, add_sub_cancel_left] using hxy⟩

/-- Combined equivalences of Proposition `classicconvex`. -/
theorem classicconvex_tfae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → EReal} (hfg : IsDualityH f g) :
    List.TFAE [
      IsMutuallyConjugate f g,
      MonotoneOperator.IsMaximalMonotone (toSetOp (contactSetH f g)),
      diagSumH (contactSetH f g) = Set.univ] := by
  refine List.tfae_of_forall
    (b := MonotoneOperator.IsMaximalMonotone (toSetOp (contactSetH f g))) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isMutuallyConjugate_iff_isMaximalMonotone_contactSetH hfg
  · exact Iff.rfl
  · exact (isMaximalMonotone_contactSetH_iff_diagSumH_eq_univ hfg).symm

/-- **Case-1 Formalization Note 1**: there exists a monotone set $\Gamma \subset (\mathbb{R}^2)^2$
(the graph of the $\pi/2$ rotation) that is not contained in $\Gamma_{f, f^*}$ for any
$f \in \mathcal{A}(\mathbb{R}^2)$. -/
theorem classicconvex_not_contained_in_contactSetH :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      MonotoneOperator.IsSetMonotone (toSetOp Γ) ∧
        ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EReal,
          IsProperLscConvex f ∧
            Γ ⊆ contactSetH f (TauCeti.fenchelConjugate (innerₗ _) f) := by
  refine ⟨MonotoneOperator.graph (MonotoneOperator.ofFun MonotoneOperator.rot90Fun), ?_, ?_⟩
  · have htop : toSetOp (MonotoneOperator.graph
        (MonotoneOperator.ofFun MonotoneOperator.rot90Fun)) =
        MonotoneOperator.ofFun MonotoneOperator.rot90Fun := by
      funext x; ext y; simp [mem_toSetOp_iff, MonotoneOperator.mem_graph_iff]
    rw [htop]; exact MonotoneOperator.isMaximalMonotone_ofFun_rot90Fun.isSetMonotone
  · rintro ⟨f, -, hsub⟩
    rw [contactSetH_fenchelConjugate_eq_graph_subdifferential] at hsub
    exact MonotoneOperator.not_isCyclicallyMonotone_ofFun_rot90Fun fun k _ x u hu ↦
      (MonotoneOperator.isCyclicallyMonotone_subdifferential f).isKCyclicallyMonotone k x u
        fun i ↦ MonotoneOperator.mem_graph_iff (p := (x i, u i)).mp
          (hsub (MonotoneOperator.mem_graph_iff (p := (x i, u i)).mpr (hu i)))

private lemma sum_inner_sub_perm_nonneg_aux :
    ∀ (N : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {A : H → Set H} (_ : MonotoneOperator.IsCyclicallyMonotone A)
      {α : Type*} [Finite α] (s : Finset α) (_ : s.card = N)
      (x y : α → H) (_ : ∀ a ∈ s, y a ∈ A (x a))
      (τ : Equiv.Perm α) (_ : ∀ a ∈ s, τ a ∈ s),
      0 ≤ ∑ a ∈ s, ⟪x a - x (τ a), y a⟫_ℝ := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro H _ _ A hA α _ s hcard x y hy τ hinv
    classical
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    · have hex : ∃ k : ℕ, 0 < k ∧ (τ ^ k) a₀ = a₀ := by
        obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (τ ^ k) a₀)
        wlog hlt : m < n generalizing m n
        · exact this n m hmn.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)
        refine ⟨n - m, Nat.sub_pos_of_lt hlt, (τ ^ m).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
      let p : ℕ := Nat.find hex
      have hp : 0 < p ∧ (τ ^ p) a₀ = a₀ := Nat.find_spec hex
      let u : Fin p → α := fun i ↦ (τ ^ i.val) a₀
      have hu_inj : Function.Injective u := fun i j hij ↦ by
        wlog hle : i.val ≤ j.val generalizing i j
        · exact (this j i hij.symm (le_of_not_ge hle)).symm
        by_contra hne
        have hlt : i.val < j.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
        have hpow : (τ ^ i.val) ((τ ^ (j.val - i.val)) a₀) = (τ ^ i.val) a₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hij.symm
        exact Nat.find_min hex (by omega) ⟨by omega, (τ ^ i.val).injective hpow⟩
      have hu_step : ∀ i : Fin p, τ (u i) = u (MonotoneOperator.cyclicNext i) := fun i ↦ by
        rw [MonotoneOperator.cyclicNext_def]
        dsimp only [u]
        by_cases hlt : i.val + 1 < p
        · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
        · have hp_eq : p = i.val + 1 := by omega
          have hmod : (i.val + 1) % p = 0 := by rw [← hp_eq, Nat.mod_self]
          simp only [hmod, pow_zero, Equiv.Perm.one_apply]
          rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hp_eq, hp.2]
      have hu_mem : ∀ i : Fin p, u i ∈ s := by
        have hpow_mem : ∀ k : ℕ, (τ ^ k) a₀ ∈ s := fun k ↦ by
          induction k with
          | zero => simpa using ha₀
          | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv _ ihk
        exact fun i ↦ hpow_mem i.val
      let S : Finset α := Finset.univ.image u
      have hS_sub : S ⊆ s := Finset.image_subset_iff.mpr fun i _ ↦ hu_mem i
      have hS_inv : ∀ a, a ∈ S ↔ τ a ∈ S := by
        have hfwd : ∀ a ∈ S, τ a ∈ S := fun a ha ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
          rw [hu_step i]; exact Finset.mem_image_of_mem u (Finset.mem_univ _)
        have hmap : S.image τ = S := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hfwd) (by rw [Finset.card_image_of_injective S τ.injective])
        intro a; exact ⟨hfwd a, fun hτa ↦ by
          rw [← hmap, Finset.mem_image] at hτa
          obtain ⟨a', ha', ha'eq⟩ := hτa; exact (τ.injective ha'eq) ▸ ha'⟩
      have hS_sum : 0 ≤ ∑ a ∈ S, ⟪x a - x (τ a), y a⟫_ℝ := by
        rw [Finset.sum_image (f := fun a ↦ ⟪x a - x (τ a), y a⟫_ℝ) (fun i _ j _ h ↦ hu_inj h)]
        simpa [hu_step] using hA.isKCyclicallyMonotone p (fun i ↦ x (u i)) (fun i ↦ y (u i))
          (fun i ↦ hy (u i) (hu_mem i))
      have ha₀_S : a₀ ∈ S :=
        Finset.mem_image.mpr ⟨⟨0, hp.1⟩, Finset.mem_univ _, by simp [u]⟩
      have hcard_lt : (s \ S).card < N := by
        have hsum := Finset.card_sdiff_add_card_inter s S
        rw [Finset.inter_eq_right.mpr hS_sub, hcard] at hsum
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a₀, ha₀_S⟩; omega
      have hcomp := ih (s \ S).card hcard_lt hA (s \ S) rfl x y
        (fun a ha ↦ hy a (Finset.mem_sdiff.mp ha).1) τ
        (fun a ha ↦ Finset.mem_sdiff.mpr ⟨hinv a (Finset.mem_sdiff.mp ha).1,
          fun hτ ↦ (Finset.mem_sdiff.mp ha).2 ((hS_inv a).mpr hτ)⟩)
      rw [← Finset.sum_sdiff hS_sub]; exact add_nonneg hcomp hS_sum

private lemma tauCeti_isCyclicallyMonotone_of_monotoneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Γ : Set (H × H)}
    (hΓ : MonotoneOperator.IsCyclicallyMonotone (toSetOp Γ)) :
    TauCeti.IsCyclicallyMonotone (TauCeti.pairingCost (innerₗ H)) Γ := by
  rw [TauCeti.isCyclicallyMonotone_pairingCost_iff]
  intro n x y hmem σ
  have hnonneg := sum_inner_sub_perm_nonneg_aux n hΓ Finset.univ (Finset.card_fin n) x y
    (fun i _ ↦ (mem_toSetOp_iff.mpr (hmem i))) σ.symm (fun _ _ ↦ Finset.mem_univ _)
  have hswap : ∑ i : Fin n, ⟪x (σ.symm i), y i⟫_ℝ = ∑ i : Fin n, ⟪x i, y (σ i)⟫_ℝ :=
    Fintype.sum_equiv σ.symm (fun i ↦ ⟪x (σ.symm i), y i⟫_ℝ) (fun j ↦ ⟪x j, y (σ j)⟫_ℝ)
      fun i ↦ by simp
  simp only [inner_sub_left, Finset.sum_sub_distrib, hswap] at hnonneg
  simp only [innerₗ_apply_apply]; linarith

/-- **Sharp Repair A**: every cyclically monotone set $\Gamma$ in a Hilbert space $H$ is
contained in $\Gamma_{f, f^*}$ for some $f \in \mathcal{A}(H)$. -/
theorem exists_isProperLscConvex_subset_contactSetH_of_isCyclicallyMonotone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : Set (H × H)} (hΓ : MonotoneOperator.IsCyclicallyMonotone (toSetOp Γ)) :
    ∃ f : H → EReal, IsProperLscConvex f ∧
      Γ ⊆ contactSetH f (TauCeti.fenchelConjugate (innerₗ H) f) := by
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · refine ⟨fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal), ?_, Set.empty_subset _⟩
    rw [isProperLscConvex_iff]
    exact ⟨TauCeti.isProper_half_norm_sq, TauCeti.lowerSemicontinuous_half_norm_sq,
      TauCeti.convex_epigraph_half_norm_sq⟩
  · obtain ⟨g, hg⟩ :=
      (tauCeti_isCyclicallyMonotone_of_monotoneOp hΓ).exists_fenchelConjugate_subset_subdifferential
    have hflip : (innerₗ H).flip = innerₗ H := by
      ext x y; simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
    let f : H → EReal := TauCeti.fenchelConjugate (innerₗ H) g
    have hf_sub : Γ ⊆ {p | p.2 ∈ TauCeti.subdifferential (innerₗ H) f p.1} := by
      simpa only [f, hflip] using hg
    have hp₀_mem : p₀.2 ∈ TauCeti.subdifferential (innerₗ H) f p₀.1 := hf_sub hp₀
    refine ⟨f, isProperLscConvex_iff.mpr
      ⟨TauCeti.isProper_iff.mpr
          ⟨fun x ↦ TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hp₀_mem x,
           ⟨p₀.1, TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hp₀_mem⟩⟩,
        TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g,
        TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g⟩, ?_⟩
    rw [contactSetH_fenchelConjugate_eq_graph_subdifferential]; exact hf_sub

private lemma sum_real_perm_sub_nonneg :
    ∀ (N : ℕ) {α : Type*} (s : Finset α) (_ : s.card = N)
      (x u : α → ℝ) (_ : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ (x a - x b) * (u a - u b))
      (σ : Equiv.Perm α) (_ : ∀ a ∈ s, σ a ∈ s),
      0 ≤ ∑ a ∈ s, (x a - x (σ a)) * u a := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α s hcard x u hmono σ hinv
    classical
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨a₁, ha₁_s, ha₁⟩ := Finset.exists_min_image s x hne
      let Smin : Finset α := s.filter fun a ↦ x a = x a₁
      obtain ⟨m, hm_mem, hm_min⟩ :=
        Finset.exists_min_image Smin u ⟨a₁, Finset.mem_filter.mpr ⟨ha₁_s, rfl⟩⟩
      have hm_s : m ∈ s := (Finset.mem_filter.mp hm_mem).1
      have hm_x : ∀ a ∈ s, x m ≤ x a := fun a ha ↦ by
        rw [(Finset.mem_filter.mp hm_mem).2]; exact ha₁ a ha
      have hm_u : ∀ a ∈ s, x a = x m → u m ≤ u a := fun a has ha ↦ hm_min a
        (Finset.mem_filter.mpr ⟨has, ha.trans (Finset.mem_filter.mp hm_mem).2⟩)
      have hsymm_s : ∀ a ∈ s, σ.symm a ∈ s := by
        have hmap : s.image σ = s := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hinv) (by rw [Finset.card_image_of_injective s σ.injective])
        intro a ha; rw [← hmap, Finset.mem_image] at ha
        obtain ⟨b, hb, rfl⟩ := ha; simpa using hb
      let τ : Equiv.Perm α := Equiv.swap m (σ m) * σ
      have hτm : τ m = m := by simp [τ]
      have hdiff_step : 0 ≤ (x (σ m) - x m) * (u (σ.symm m) - u m) := by
        refine mul_nonneg (sub_nonneg.mpr (hm_x (σ m) (hinv m hm_s))) ?_
        rcases eq_or_lt_of_le (hm_x (σ.symm m) (hsymm_s m hm_s)) with heq | hlt
        · exact sub_nonneg.mpr (hm_u _ (hsymm_s m hm_s) heq.symm)
        · exact nonneg_of_mul_nonneg_right (hmono (σ.symm m) (hsymm_s m hm_s) m hm_s)
            (sub_pos.mpr hlt)
      have hsum_diff :
          (∑ a ∈ s, (x a - x (σ a)) * u a) - (∑ a ∈ s, (x a - x (τ a)) * u a) =
            (x (σ m) - x m) * (u (σ.symm m) - u m) := by
        by_cases hfix : σ m = m
        · have hτeq : τ = σ := by ext a; simp [τ, hfix]
          rw [hτeq, sub_self, hfix, sub_self, zero_mul]
        · let p : α := σ.symm m
          have hp_s : p ∈ s := hsymm_s m hm_s
          have hpm : p ≠ m := fun h ↦ hfix (by simpa [p, h] using σ.apply_symm_apply m)
          have hother : ∀ a : α, a ≠ m → a ≠ p → τ a = σ a := fun a ham hap ↦ by
            have h1 : σ a ≠ m := fun h ↦ hap (σ.symm_apply_eq.mpr h.symm |>.symm)
            have h2 : σ a ≠ σ m := fun h ↦ ham (σ.injective h)
            simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hτp : τ p = σ m := by simp [τ, p]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_subset
            (Finset.insert_subset_iff.mpr ⟨hm_s, Finset.singleton_subset_iff.mpr hp_s⟩)
            (fun a _ ha ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
              rw [hother a ha.1 ha.2, sub_self]),
            Finset.sum_pair hpm.symm, hτm, hτp, show σ p = m from σ.apply_symm_apply m]
          ring
      have hτ_inv : ∀ a ∈ s.erase m, τ a ∈ s.erase m := fun a ha ↦ by
        rw [Finset.mem_erase] at ha ⊢
        refine ⟨fun h ↦ ha.1 (τ.injective (h.trans hτm.symm)), ?_⟩
        dsimp only [τ, Equiv.Perm.mul_apply]
        rcases eq_or_ne (σ a) m with h1 | h1
        · rw [h1, Equiv.swap_apply_left]; exact hinv m hm_s
        · rcases eq_or_ne (σ a) (σ m) with h2 | h2
          · rw [h2, Equiv.swap_apply_right]; exact hm_s
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hinv a ha.2
      have hrec := ih (s.erase m).card (hcard ▸ Finset.card_erase_lt_of_mem hm_s)
        (s.erase m) rfl x u (fun a ha b hb ↦ hmono a (Finset.mem_of_mem_erase ha) b
          (Finset.mem_of_mem_erase hb)) τ hτ_inv
      have hsplit : ∑ a ∈ s, (x a - x (τ a)) * u a = ∑ a ∈ s.erase m, (x a - x (τ a)) * u a := by
        rw [← Finset.add_sum_erase s (fun a ↦ (x a - x (τ a)) * u a) hm_s,
          hτm, sub_self, zero_mul, zero_add]
      linarith

/-- On `ℝ`, every monotone set-valued operator is cyclically monotone. -/
theorem isCyclicallyMonotone_real_of_isSetMonotone {Γ : Set (ℝ × ℝ)}
    (hΓ : MonotoneOperator.IsSetMonotone (toSetOp Γ)) :
    MonotoneOperator.IsCyclicallyMonotone (toSetOp Γ) := by
  intro k hk x u hu
  have hmono : ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ, 0 ≤ (x a - x b) * (u a - u b) :=
    fun a _ b _ ↦ by simpa only [coe_real_inner_eq_mul] using hΓ (hu a) (hu b)
  let σ : Equiv.Perm (Fin k) :=
    Equiv.ofBijective MonotoneOperator.cyclicNext (MonotoneOperator.cyclicNext_bijective k)
  have hperm := sum_real_perm_sub_nonneg k Finset.univ (Finset.card_fin k) x u hmono σ
    (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [coe_real_inner_eq_mul]
  change 0 ≤ ∑ a : Fin k, (x a - x (σ a)) * u a
  exact hperm

/-- **Sharp Repair B (`H = ℝ`)**: every monotone set $\Gamma \subset \mathbb{R}^2$ is
contained in $\Gamma_{f, f^*}$ for some $f \in \mathcal{A}(\mathbb{R})$. -/
theorem exists_isProperLscConvex_subset_contactSetH_real {Γ : Set (ℝ × ℝ)}
    (hΓ : ∀ a ∈ Γ, ∀ b ∈ Γ, 0 ≤ (b.2 - a.2) * (b.1 - a.1)) :
    ∃ f : ℝ → EReal, IsProperLscConvex f ∧
      Γ ⊆ contactSetH f (TauCeti.fenchelConjugate (innerₗ ℝ) f) := by
  have hmono : MonotoneOperator.IsSetMonotone (toSetOp Γ) := by
    rw [isSetMonotone_toSetOp_iff]; intro a ha b hb; rw [coe_real_inner_eq_mul]; exact hΓ a ha b hb
  exact exists_isProperLscConvex_subset_contactSetH_of_isCyclicallyMonotone
    (isCyclicallyMonotone_real_of_isSetMonotone hmono)

end ClassicConvex

/-! ### Section 2.2: Remark `construction2` -/

section Construction2

private lemma mem_subdifferential_of_hasDerivAt_strictMono {f γ : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (γ x) x) (hγ : StrictMono γ) (x y : ℝ) :
    y ∈ TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ (f t : EReal)) x ↔ y = γ x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, coe_real_inner_eq_mul]
  constructor
  · intro h
    have hright : y ≤ γ x := by
      refine ge_of_tendsto ((hf x).tendsto_slope_zero_right) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hle := h (x + t); simp only [add_sub_cancel_left] at hle; rw [smul_eq_mul]
      calc y = t⁻¹ * (t * y) := by field_simp [ht.ne']
        _ ≤ t⁻¹ * (f (x + t) - f x) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
    have hleft : γ x ≤ y := by
      refine le_of_tendsto ((hf x).tendsto_slope_zero_left) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hle := h (x + t); simp only [add_sub_cancel_left] at hle; rw [smul_eq_mul]
      calc t⁻¹ * (f (x + t) - f x) ≤ t⁻¹ * (t * y) :=
            mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.mpr ht.le)
        _ = y := by field_simp [ht.ne]
    exact le_antisymm hright hleft
  · rintro rfl x'
    rcases lt_trichotomy x x' with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f γ hlt
        (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
      have hγ_lt : γ x < γ c := hγ hc.1
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; nlinarith [sub_pos.mpr hlt]
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f γ hgt
        (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
      have hγ_lt : γ c < γ x := hγ hc.2
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hslope; nlinarith [sub_pos.mpr hgt]

/-- **Remark `construction2`**: for a continuous, strictly increasing, surjective function
$\gamma : \mathbb{R} \to \mathbb{R}$, setting $f(x) = \int_0^x \gamma(u)\,du$ and
$g(y) = \int_{\gamma(0)}^y \gamma^{-1}(u)\,du$ yields mutually conjugate $C^1$ convex functions
$f, g \in \mathcal{A}(\mathbb{R})$ satisfying $f(x) + g(y) \ge xy$ with equality iff
$y = \gamma(x)$. -/
theorem construction2 {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_mono : StrictMono γ)
    (hγ_surj : Function.Surjective γ) :
    let γInv : ℝ → ℝ := (Equiv.ofBijective γ ⟨hγ_mono.injective, hγ_surj⟩).symm
    let f : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, γ u
    let g : ℝ → ℝ := fun y ↦ ∫ u in (γ 0)..y, γInv u
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
      ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
      IsProperLscConvex (fun x ↦ (f x : EReal)) ∧
      IsProperLscConvex (fun y ↦ (g y : EReal)) ∧
      (∀ x y : ℝ, x * y ≤ f x + g y) ∧
      (∀ x y : ℝ, f x + g y = x * y ↔ y = γ x) ∧
      IsMutuallyConjugate (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) := by
  intro γInv f g
  let e : ℝ ≃ ℝ := Equiv.ofBijective γ ⟨hγ_mono.injective, hγ_surj⟩
  let eOrd : ℝ ≃o ℝ := { toEquiv := e, map_rel_iff' := fun {a b} ↦ hγ_mono.le_iff_le }
  have hγInv_cont : Continuous γInv := eOrd.symm.continuous
  have hγInv_mono : StrictMono γInv := eOrd.symm.strictMono
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (γ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hγ_cont.intervalIntegrable _ _)
      hγ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hγ_cont.continuousAt
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (γInv y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hγInv_cont.intervalIntegrable _ _)
      hγInv_cont.stronglyMeasurable.stronglyMeasurableAtFilter hγInv_cont.continuousAt
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_deriv x).differentiableAt
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg_deriv y).differentiableAt
  have hf_deriv_eq : deriv f = γ := funext fun x ↦ (hf_deriv x).deriv
  have hg_deriv_eq : deriv g = γInv := funext fun y ↦ (hg_deriv y).deriv
  have hf_conv : ConvexOn ℝ Set.univ f :=
    MonotoneOn.convexOn_of_deriv convex_univ hf_diff.continuous.continuousOn
      hf_diff.differentiableOn (by rw [hf_deriv_eq]; exact hγ_mono.monotone.monotoneOn _)
  have hg_conv : ConvexOn ℝ Set.univ g :=
    MonotoneOn.convexOn_of_deriv convex_univ hg_diff.continuous.continuousOn
      hg_diff.differentiableOn (by rw [hg_deriv_eq]; exact hγInv_mono.monotone.monotoneOn _)
  have hf_proper := isProperLscConvex_coe hf_conv hf_diff.continuous
  have hg_proper := isProperLscConvex_coe hg_conv hg_diff.continuous
  have hf_sub := mem_subdifferential_of_hasDerivAt_strictMono hf_deriv hγ_mono
  have hg_sub := mem_subdifferential_of_hasDerivAt_strictMono hg_deriv hγInv_mono
  have hsub_eq : TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ (g t : EReal)) =
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ (f t : EReal))) := by
    have hop : TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ (g t : EReal)) =
        MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ (f t : EReal))) := by
      funext y; ext x; rw [MonotoneOperator.mem_opInv_iff, hg_sub, hf_sub]
      exact eq_comm.trans (e.symm_apply_eq (x := y) (y := x))
    have hconj := congrArg MonotoneOperator.opInv (opInv_subdifferential_fenchelConjugate hf_proper)
    simpa only [MonotoneOperator.opInv_opInv] using hop.trans hconj.symm
  obtain ⟨C, hC⟩ := eq_add_const_of_subdifferential_eq hg_proper
    (isProperLscConvex_fenchelConjugate hf_proper) hsub_eq
  have hf0 : f 0 = 0 := intervalIntegral.integral_same
  have hg0 : g (γ 0) = 0 := intervalIntegral.integral_same
  have h0_sub : γ 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ (f t : EReal)) 0 :=
    (hf_sub 0 (γ 0)).mpr rfl
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
    coe_real_inner_eq_mul, zero_mul, hf0, EReal.coe_zero, zero_add] at h0_sub
  have hC_zero : C = 0 := by
    have h0 := hC (γ 0); rw [hg0, h0_sub, EReal.coe_zero, zero_add] at h0
    exact EReal.coe_eq_zero.mp h0.symm
  have hconj_fg : TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (f x : EReal)) =
      fun y ↦ (g y : EReal) := by
    funext y; rw [hC y, hC_zero, EReal.coe_zero, add_zero]
  have hmc : IsMutuallyConjugate (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) := by
    rw [isMutuallyConjugate_def]; refine ⟨hconj_fg, ?_⟩; rw [← hconj_fg]
    exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hf_proper.convex_epigraph hf_proper.lowerSemicontinuous hf_proper.ne_bot
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hf_diff, by rwa [hf_deriv_eq]⟩,
    contDiff_one_iff_deriv.mpr ⟨hg_diff, by rwa [hg_deriv_eq]⟩,
    hf_conv, hg_conv, hf_proper, hg_proper, ?_, ?_, hmc⟩
  · intro x y
    have hfy := TauCeti.le_add_fenchelConjugate (innerₗ ℝ) (f := fun t ↦ (f t : EReal))
      (hf_proper.ne_bot x) ((isProperLscConvex_fenchelConjugate hf_proper).ne_bot y)
    rwa [innerₗ_apply_apply, coe_real_inner_eq_mul, hconj_fg, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hfy
  · intro x y
    have hfy_eq : (g y : EReal) = TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ (f t : EReal)) y :=
      congrFun hconj_fg.symm y
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, hfy_eq, ← coe_real_inner_eq_mul]
    simpa only [innerₗ_apply_apply] using (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ ℝ) (f := fun t ↦ (f t : EReal)) (x := x) (y := y)).symm.trans (hf_sub x y)

end Construction2

/-! ### Section 2.3: 2D Loss, FOC (`\eqref{foc2}`), Moreau Envelope, and Formalization Note 2a -/

section TwoDFocAndMoreau

private lemma multiCost_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    multiCost x = x.ofLp 0 * x.ofLp 1 := by
  rw [multiCost_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private lemma diagSum_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    diagSum x = x.ofLp 0 + x.ofLp 1 := by
  rw [diagSum_def, Fin.sum_univ_two]

private lemma lossH_fin_two (f : Fin 2 → ℝ → EReal) (x : EuclideanSpace ℝ (Fin 2)) :
    lossH f x = f 0 (x.ofLp 0) + f 1 (x.ofLp 1) + ((-(x.ofLp 0 * x.ofLp 1) : ℝ) : EReal) := by
  rw [lossH_def, Fin.sum_univ_two, multiCost_fin_two]

/-- Forward implication for quadratic-lift subdifferentials: $y \in \partial f(x)$ implies
$x + y \in \partial(f + q)(x)$ without requiring convexity of $f$. -/
theorem add_mem_subdifferential_add_quadHalf {f : ℝ → EReal} {x y : ℝ}
    (hy : y ∈ TauCeti.subdifferential (innerₗ ℝ) f x) :
    x + y ∈ TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ f t + (quadHalf t : EReal)) x := by
  rw [TauCeti.mem_subdifferential_iff] at hy ⊢; rcases hy with ⟨hbot, htop, hle⟩
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨hbot, EReal.coe_ne_bot _⟩,
    EReal.add_ne_top htop (EReal.coe_ne_top _), fun x' ↦ ?_⟩
  have hle' := hle x'; rw [innerₗ_apply_apply, coe_real_inner_eq_mul] at hle' ⊢
  have hq : ((quadHalf x + (x' - x) * x : ℝ) : EReal) ≤ (quadHalf x' : EReal) :=
    EReal.coe_le_coe_iff.mpr (by rw [quadHalf_def, quadHalf_def]; nlinarith [sq_nonneg (x' - x)])
  calc f x + (quadHalf x : EReal) + (((x' - x) * (x + y) : ℝ) : EReal)
      = (f x + (((x' - x) * y : ℝ) : EReal)) + ((quadHalf x + (x' - x) * x : ℝ) : EReal) := by
        rw [EReal.coe_add, show (x' - x) * (x + y) = (x' - x) * y + (x' - x) * x by ring,
          EReal.coe_add]; ac_rfl
    _ ≤ f x' + (quadHalf x' : EReal) := add_le_add hle' hq

/-- Equivalence of subdifferentials under the quadratic lift $g = f + q$ on $\mathbb{R}$
for epigraph-convex extended-real functions $f$. -/
theorem mem_subdifferential_add_quadHalf_iff {f : ℝ → EReal}
    (hf : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2}) {x y : ℝ} :
    y ∈ TauCeti.subdifferential (innerₗ ℝ) f x ↔
      x + y ∈ TauCeti.subdifferential (innerₗ ℝ) (fun t ↦ f t + (quadHalf t : EReal)) x := by
  refine ⟨add_mem_subdifferential_add_quadHalf, fun h ↦ ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  have hbot : f x ≠ ⊥ :=
    (EReal.add_ne_bot_iff.mp (TauCeti.ne_bot_of_mem_subdifferential (innerₗ ℝ) h)).1
  have htop : f x ≠ ⊤ := fun ht ↦
    TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) h (by rw [ht, EReal.top_add_coe])
  refine ⟨hbot, htop, fun x' ↦ ?_⟩
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · simp [hx']
  have hx'_bot : f x' ≠ ⊥ :=
    (EReal.add_ne_bot_iff.mp (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ ℝ) h x')).1
  set a : ℝ := (f x).toReal; set b : ℝ := (f x').toReal
  have ha : f x = (a : EReal) := (EReal.coe_toReal htop hbot).symm
  have hb : f x' = (b : EReal) := (EReal.coe_toReal hx' hx'_bot).symm
  rw [innerₗ_apply_apply, coe_real_inner_eq_mul, ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hineq : ∀ ε : ℝ, 0 < ε → (x' - x) * y ≤ (b - a) + ε := fun ε hε ↦ by
    let D : ℝ := (x' - x) ^ 2 / 2 + 1
    have hD : 0 < D := by dsimp [D]; positivity
    let t : ℝ := min 1 (ε / D)
    have ht_pos : 0 < t := lt_min one_pos (div_pos hε hD)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    let z : ℝ := (1 - t) * x + t * x'
    have hfz_le : f z ≤ (((1 - t) * a + t * b : ℝ) : EReal) := by
      have hmem := @hf (x, a) (by simp [ha]) (x', b) (by simp [hb]) (1 - t) t
        (sub_nonneg.mpr ht_le_one) ht_pos.le (by ring)
      simpa [z, smul_eq_mul, ← EReal.coe_add, ← EReal.coe_mul] using hmem
    have hsub_z := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) h z
    rw [innerₗ_apply_apply, coe_real_inner_eq_mul, ha] at hsub_z
    have hsub_real : a + quadHalf x + (z - x) * (x + y) ≤ (1 - t) * a + t * b + quadHalf z := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add, EReal.coe_add]
      exact hsub_z.trans (add_le_add hfz_le le_rfl)
    have hz_sub : z - x = t * (x' - x) := by dsimp [z]; ring
    have hq_eq : quadHalf z = quadHalf x + t * (x' - x) * x + t ^ 2 * ((x' - x) ^ 2 / 2) := by
      rw [show z = x + t * (x' - x) by linarith, quadHalf_def, quadHalf_def]; ring
    rw [hz_sub, hq_eq] at hsub_real
    have hdiv : (x' - x) * y ≤ (b - a) + t * ((x' - x) ^ 2 / 2) :=
      le_of_mul_le_mul_left (by linarith) ht_pos
    have htD : t * ((x' - x) ^ 2 / 2) ≤ ε := calc
      t * ((x' - x) ^ 2 / 2) ≤ t * D := mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) ht_pos.le
      _ ≤ (ε / D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = ε := div_mul_cancel₀ ε hD.ne'
    linarith
  linarith [le_of_forall_pos_le_add hineq]

/-- Coordinate form of `mem_subdifferential_add_quadHalf_iff` for `quadLift f i`. -/
theorem add_mem_subdifferential_quadLift_iff {k : ℕ} {f : Fin k → ℝ → EReal} {i : Fin k}
    (hf : Convex ℝ {p : ℝ × ℝ | f i p.1 ≤ p.2}) {x y : ℝ} :
    y ∈ TauCeti.subdifferential (innerₗ ℝ) (f i) x ↔
      x + y ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) x := by
  rw [show quadLift f i = fun t ↦ f i t + (quadHalf t : EReal) from funext (quadLift_apply f i)]
  exact mem_subdifferential_add_quadHalf_iff hf

/-- First-order condition `\eqref{foc2}`: if `f` is in duality (`k = 2`) and `lossH f x = 0`,
then `x.ofLp 1 ∈ ∂(f 0)(x.ofLp 0)` and `x.ofLp 0 ∈ ∂(f 1)(x.ofLp 1)`. -/
theorem foc2_mem_subdifferential {f : Fin 2 → ℝ → EReal} (hf : IsInDuality f)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : lossH f x = 0) :
    x.ofLp 1 ∈ TauCeti.subdifferential (innerₗ ℝ) (f 0) (x.ofLp 0) ∧
      x.ofLp 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (f 1) (x.ofLp 1) := by
  rw [isInDuality_def] at hf; rw [lossH_eq_zero_iff, Fin.sum_univ_two, multiCost_fin_two] at hx
  have hbot0 := (hf.1 0).ne_bot (x.ofLp 0); have hbot1 := (hf.1 1).ne_bot (x.ofLp 1)
  have htop0 : f 0 (x.ofLp 0) ≠ ⊤ := fun ht ↦
    EReal.top_ne_coe _ ((EReal.top_add_of_ne_bot hbot1).symm.trans (ht ▸ hx))
  have htop1 : f 1 (x.ofLp 1) ≠ ⊤ := fun ht ↦
    EReal.top_ne_coe _ ((EReal.add_top_of_ne_bot hbot0).symm.trans (ht ▸ hx))
  set a : ℝ := (f 0 (x.ofLp 0)).toReal; set b : ℝ := (f 1 (x.ofLp 1)).toReal
  have ha : f 0 (x.ofLp 0) = (a : EReal) := (EReal.coe_toReal htop0 hbot0).symm
  have hb : f 1 (x.ofLp 1) = (b : EReal) := (EReal.coe_toReal htop1 hbot1).symm
  have hab : a + b = x.ofLp 0 * x.ofLp 1 := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, ← ha, ← hb]; exact hx
  have hcoord : ∀ {φ ψ : ℝ → EReal} {u v c d : ℝ},
      IsProperLscConvex φ → (∀ s : ℝ, ((s * v : ℝ) : EReal) ≤ φ s + ψ v) →
      φ u = (c : EReal) → ψ v = (d : EReal) → c + d = u * v →
      v ∈ TauCeti.subdifferential (innerₗ ℝ) φ u := by
    intro φ ψ u v c d hφ hbound hφu hψv huv
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hφ.ne_bot u, fun ht ↦ EReal.coe_ne_top c (ht ▸ hφu).symm, fun t ↦ ?_⟩
    rcases eq_or_ne (φ t) ⊤ with ht | ht
    · simp [ht]
    have hu := hbound t
    rw [← EReal.coe_toReal ht (hφ.ne_bot t), hψv, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    rw [← EReal.coe_toReal ht (hφ.ne_bot t), hφu, innerₗ_apply_apply, coe_real_inner_eq_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  refine ⟨hcoord (hf.1 0) (fun s ↦ ?_) ha hb hab, hcoord (hf.1 1) (fun s ↦ ?_) hb ha (by linarith)⟩
  · have hu := hf.2 (WithLp.toLp 2 ![s, x.ofLp 1])
    rwa [lossH_nonneg_iff, Fin.sum_univ_two, multiCost_fin_two] at hu
  · have hu := hf.2 (WithLp.toLp 2 ![x.ofLp 0, s])
    rw [lossH_nonneg_iff, Fin.sum_univ_two, multiCost_fin_two] at hu
    simpa [mul_comm, add_comm] using hu

/-- Diagonal-sum subdifferential consequence of `\eqref{foc2}`: if `f` is in duality (`k = 2`)
and `lossH f x = 0`, then `diagSum x ∈ ∂(quadLift f i)(x.ofLp i)` for `i = 0, 1`. -/
theorem foc2_diagSum_mem_subdifferential_quadLift {f : Fin 2 → ℝ → EReal} (hf : IsInDuality f)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : lossH f x = 0) (i : Fin 2) :
    diagSum x ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i) := by
  have hfoc := foc2_mem_subdifferential hf hx
  have hconv := fun j ↦ ((isInDuality_def f).mp hf).1 j |>.convex_epigraph
  rw [diagSum_fin_two]; fin_cases i
  · exact (add_mem_subdifferential_quadLift_iff (hconv 0)).mp hfoc.1
  · rw [add_comm]; exact (add_mem_subdifferential_quadLift_iff (hconv 1)).mp hfoc.2

/-- Proximal-curve consequence of `\eqref{foc2}`: if `f` is in duality (`k = 2`) and
`lossH f x = 0`, then `x = curveFromTuple f (diagSum x)`. -/
theorem foc2_eq_curveFromTuple {f : Fin 2 → ℝ → EReal} (hf : IsInDuality f)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : lossH f x = 0) :
    x = curveFromTuple f (diagSum x) := by
  have hf' := (isInDuality_def f).mp hf; have hfoc := foc2_mem_subdifferential hf hx; ext i
  rw [curveFromTuple_apply_ofLp, eq_proximalMap_one_iff (hf'.1 i), diagSum_fin_two]
  fin_cases i
  · simpa [add_sub_cancel_left] using hfoc.1
  · simpa [add_sub_cancel_right] using hfoc.2

/-- Conjugate identity on `ℝ`: $(f + q)^*(s) = s^2 / 2 - \mathrm{env}_1 f(s)$ for any
$f \in \mathcal{A}(\mathbb{R})$. -/
theorem fenchelConjugate_add_quadHalf {f : ℝ → EReal} (hf : IsProperLscConvex f) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ f t + (quadHalf t : EReal)) s =
      ((‖s‖ ^ 2 / 2 - TauCeti.moreauEnvelope f 1 s : ℝ) : EReal) := by
  have hmy : ((TauCeti.moreauEnvelope f 1 s : ℝ) : EReal) =
      ⨅ t : ℝ, (f t + (((s - t) ^ 2 / 2 : ℝ) : EReal)) := by
    rw [TauCeti.coe_moreauEnvelope_eq_moreauYosida hf.isProper hf.convex_epigraph
      hf.lowerSemicontinuous one_pos s, TauCeti.moreauYosida_eq_infimalConv f one_pos s,
      TauCeti.infimalConv_apply]
    exact iInf_congr fun t ↦ by simp [Real.norm_eq_abs]
  have hterm : ∀ t : ℝ, (((innerₗ ℝ) t s : ℝ) : EReal) - (f t + (quadHalf t : EReal)) =
      ((s ^ 2 / 2 : ℝ) : EReal) - (f t + (((s - t) ^ 2 / 2 : ℝ) : EReal)) := fun t ↦ by
    rw [innerₗ_apply_apply, coe_real_inner_eq_mul, quadHalf_def]
    cases hft : f t using EReal.rec with
    | bot => exact absurd hft (hf.ne_bot t)
    | top => simp
    | coe v =>
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_eq_coe_iff]; ring
  rw [TauCeti.fenchelConjugate_apply]; simp_rw [hterm]
  rw [Real.norm_eq_abs, sq_abs, EReal.coe_sub]
  refine le_antisymm (iSup_le fun t ↦ EReal.sub_le_sub le_rfl (hmy ▸ iInf_le _ t)) ?_
  rw [EReal.coe_sub_le_comm, hmy]
  exact le_iInf fun t ↦ EReal.coe_sub_le_comm.mp (le_iSup (fun u ↦
    ((s ^ 2 / 2 : ℝ) : EReal) - (f u + (((s - u) ^ 2 / 2 : ℝ) : EReal))) t)

/-- Moreau envelope conjugation identity on `ℝ`:
$(f + q)^*(s) = \mathrm{env}_1(f^*)(s) = s^2 / 2 - \mathrm{env}_1 f(s)$. -/
theorem fenchelConjugate_add_quadHalf_eq_moreauEnvelope_fenchelConjugate
    {f : ℝ → EReal} (hf : IsProperLscConvex f) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ f t + (quadHalf t : EReal)) s =
      (TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) f) 1 s : EReal) := by
  rw [fenchelConjugate_add_quadHalf hf s, EReal.coe_eq_coe_iff]
  have hsum := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate_one
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous s
  linarith

/-- Infimal convolution representation $(f + q)^* = f^* \square q$ on $\mathbb{R}$. -/
theorem fenchelConjugate_add_quadHalf_eq_infimalConv {f : ℝ → EReal} (hf : IsProperLscConvex f) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ f t + (quadHalf t : EReal)) =
      TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ ℝ) f)
        (fun z : ℝ ↦ (quadHalf z : EReal)) := by
  funext s; have hfc := isProperLscConvex_fenchelConjugate hf
  rw [fenchelConjugate_add_quadHalf_eq_moreauEnvelope_fenchelConjugate hf s,
    TauCeti.coe_moreauEnvelope_eq_moreauYosida hfc.isProper hfc.convex_epigraph
      hfc.lowerSemicontinuous one_pos s,
    TauCeti.moreauYosida_eq_infimalConv _ one_pos s]
  congr 1; funext z; simp

/-- Regularity, convexity, derivative $\mathrm{prox}_f$, monotonicity, and $1$-Lipschitzness of
the Moreau envelope $g^* = f^* \square q$ on $\mathbb{R}$. -/
theorem convex_differentiable_deriv_fenchelConjugate_add_quadHalf {f : ℝ → EReal}
    (hf : IsProperLscConvex f) :
    let gStar : ℝ → ℝ := fun s ↦
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ f t + (quadHalf t : EReal)) s).toReal
    ConvexOn ℝ Set.univ gStar ∧ Differentiable ℝ gStar ∧
      (∀ s : ℝ, HasDerivAt gStar (TauCeti.proximalMap f 1 s) s) ∧
      deriv gStar = TauCeti.proximalMap f 1 ∧
      Monotone (TauCeti.proximalMap f 1) ∧
      LipschitzWith 1 (TauCeti.proximalMap f 1) := by
  intro gStar; have hfc := isProperLscConvex_fenchelConjugate hf
  have hgStar_eq : gStar = TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) f) 1 := by
    funext s; dsimp [gStar]
    rw [fenchelConjugate_add_quadHalf_eq_moreauEnvelope_fenchelConjugate hf s, EReal.toReal_coe]
  rw [hgStar_eq]
  have hconv := TauCeti.convexOn_moreauEnvelope hfc.isProper hfc.convex_epigraph
    hfc.lowerSemicontinuous one_pos
  have hdiff := TauCeti.differentiable_moreauEnvelope hfc.isProper hfc.convex_epigraph
    hfc.lowerSemicontinuous one_pos
  have hhas : ∀ s : ℝ,
      HasDerivAt (TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) f) 1)
        (TauCeti.proximalMap f 1 s) s := fun s ↦ by
    have hg := (TauCeti.hasGradientAt_moreauEnvelope hfc.isProper hfc.convex_epigraph
      hfc.lowerSemicontinuous one_pos s).hasFDerivAt.hasDerivAt
    have hmoreau := TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one
      hf.isProper hf.convex_epigraph hf.lowerSemicontinuous s
    have hgrad_eq : ((InnerProductSpace.toDual ℝ ℝ)
        (((1 : ℝ≥0) : ℝ)⁻¹ •
          (s - TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) f) 1 s))) 1 =
        TauCeti.proximalMap f 1 s := by
      simp only [NNReal.coe_one, inv_one, one_smul, InnerProductSpace.toDual_apply_apply,
        coe_real_inner_eq_mul, mul_one]; linarith
    simpa [innerSL] using hgrad_eq ▸ hg
  have hderiv : deriv (TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) f) 1) =
      TauCeti.proximalMap f 1 := funext fun s ↦ (hhas s).deriv
  have hmono : Monotone (TauCeti.proximalMap f 1) := fun x y hxy ↦ by
    have hmonoOn := hconv.monotoneOn_deriv fun z _ ↦ hdiff z
    rw [hderiv] at hmonoOn; exact hmonoOn (Set.mem_univ x) (Set.mem_univ y) hxy
  exact ⟨hconv, hdiff, hhas, hderiv, hmono,
    TauCeti.lipschitzWith_proximalMap hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
      one_pos⟩

/-- **Case-1 Formalization Note 2a**: the reverse implication of `\eqref{foc2}` fails under
`IsInDuality` alone: taking $f_0(t) = t^2/2 + 1$ and $f_1(t) = t^2/2$ at $\mathbf{x} = 0$
satisfies duality position and both lifted subdifferential and proximal inclusions, yet
$H(0; f_0, f_1) = 1 \ne 0$. -/
theorem exists_isInDuality_two_proximal_not_lossH_zero :
    ∃ f : Fin 2 → ℝ → EReal, ∃ x : EuclideanSpace ℝ (Fin 2),
      IsInDuality f ∧
      (∀ i : Fin 2,
        diagSum x ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i)) ∧
      (∀ i : Fin 2, x.ofLp i = TauCeti.proximalMap (f i) 1 (diagSum x)) ∧
      lossH f x ≠ 0 := by
  let f₀ : ℝ → ℝ := fun t ↦ quadHalf t + 1
  let f : Fin 2 → ℝ → EReal := ![fun t ↦ (f₀ t : EReal), fun t ↦ (quadHalf t : EReal)]
  have hq_cont : Continuous quadHalf := by
    rw [show quadHalf = fun t : ℝ ↦ t ^ 2 / 2 from funext quadHalf_def]
    exact (continuous_id.pow 2).div_const 2
  have hf₀_proper : IsProperLscConvex (f 0) :=
    isProperLscConvex_coe (quadHalf_convexOn.add_const 1) (hq_cont.add continuous_const)
  have hf₁_proper : IsProperLscConvex (f 1) := isProperLscConvex_coe quadHalf_convexOn hq_cont
  have hdual : IsInDuality f := by
    rw [isInDuality_def]
    refine ⟨fun i ↦ by fin_cases i <;> [exact hf₀_proper; exact hf₁_proper], fun y ↦ ?_⟩
    rw [lossH_nonneg_iff, Fin.sum_univ_two, multiCost_fin_two]
    change ((y.ofLp 0 * y.ofLp 1 : ℝ) : EReal) ≤
      ((quadHalf (y.ofLp 0) + 1 : ℝ) : EReal) + ((quadHalf (y.ofLp 1) : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, quadHalf_def, quadHalf_def]
    nlinarith [sq_nonneg (y.ofLp 0 - y.ofLp 1)]
  have hsub : ∀ i : Fin 2, diagSum (0 : EuclideanSpace ℝ (Fin 2)) ∈
      TauCeti.subdifferential (innerₗ ℝ) (quadLift f i)
        ((0 : EuclideanSpace ℝ (Fin 2)).ofLp i) := fun i ↦ by
    rw [diagSum_zero]; fin_cases i
    · have hql : quadLift f 0 = fun t ↦ ((t ^ 2 + 1 : ℝ) : EReal) := by
        funext t; simp [quadLift_apply, f, f₀, ← EReal.coe_add]; ring_nf
      change (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f 0) 0
      rw [hql, TauCeti.mem_subdifferential_coe_iff]
      intro t; simp only [innerₗ_apply_apply, coe_real_inner_eq_mul, mul_zero, add_zero]
      nlinarith [sq_nonneg t]
    · have hql : quadLift f 1 = fun t ↦ ((t ^ 2 : ℝ) : EReal) := by
        funext t; simp [quadLift_apply, f, ← EReal.coe_add]
      change (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f 1) 0
      rw [hql, TauCeti.mem_subdifferential_coe_iff]
      intro t; simp only [innerₗ_apply_apply, coe_real_inner_eq_mul, mul_zero, add_zero]
      nlinarith [sq_nonneg t]
  refine ⟨f, 0, hdual, hsub, fun i ↦ ?_, ?_⟩
  · have hprop : IsProperLscConvex (f i) := by fin_cases i <;> [exact hf₀_proper; exact hf₁_proper]
    rw [eq_proximalMap_one_iff hprop, add_mem_subdifferential_quadLift_iff hprop.convex_epigraph]
    simpa [add_sub_cancel] using hsub i
  · rw [lossH_fin_two]; simp [f, f₀]

/-- Two mutually conjugate proper LSC convex functions on `ℝ` form a 2D duality tuple. -/
theorem isInDuality_of_isMutuallyConjugate_two {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hf₁ : IsProperLscConvex (f 1))
    (hmc : IsMutuallyConjugate (f 0) (f 1)) : IsInDuality f := by
  rw [isMutuallyConjugate_def] at hmc; rw [isInDuality_def]
  refine ⟨fun i ↦ by fin_cases i <;> [exact hf₀; exact hf₁], fun x ↦ ?_⟩
  rw [lossH_nonneg_iff, Fin.sum_univ_two, multiCost_fin_two]
  have hfy := TauCeti.le_add_fenchelConjugate (innerₗ ℝ) (hf₀.ne_bot (x.ofLp 0))
    (hmc.1.symm ▸ hf₁.ne_bot (x.ofLp 1))
  rwa [hmc.1, innerₗ_apply_apply, coe_real_inner_eq_mul] at hfy

/-- **Sharp Repair for Formalization Note 2a**: under mutual conjugacy of `(f 0, f 1)`,
$H(x; f) = 0$ is equivalent to $s(x) \in \partial g_i(x_i)$ for both $i = 0, 1$. -/
theorem lossH_eq_zero_iff_mem_subdifferential_quadLift {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hf₁ : IsProperLscConvex (f 1))
    (hmc : IsMutuallyConjugate (f 0) (f 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    lossH f x = 0 ↔
      ∀ i : Fin 2,
        diagSum x ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i) := by
  have hmc' := (isMutuallyConjugate_def (f 0) (f 1)).mp hmc
  refine ⟨foc2_diagSum_mem_subdifferential_quadLift
    (isInDuality_of_isMutuallyConjugate_two hf₀ hf₁ hmc), fun hsub ↦ ?_⟩
  have h0 := (add_mem_subdifferential_quadLift_iff hf₀.convex_epigraph).mpr
    (by simpa [diagSum_fin_two] using hsub 0)
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, hmc'.1,
    innerₗ_apply_apply, coe_real_inner_eq_mul] at h0
  rwa [lossH_eq_zero_iff, Fin.sum_univ_two, multiCost_fin_two]

/-- Equivalence between `∀ i, diagSum x ∈ ∂(quadLift f i)(x.ofLp i)` and
`x = curveFromTuple f (diagSum x)`. -/
theorem mem_subdifferential_quadLift_iff_eq_curveFromTuple {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hf₁ : IsProperLscConvex (f 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 2,
      diagSum x ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i)) ↔
        x = curveFromTuple f (diagSum x) := by
  have hprop : ∀ i : Fin 2, IsProperLscConvex (f i) :=
    fun i ↦ by fin_cases i <;> [exact hf₀; exact hf₁]
  rw [PiLp.ext_iff]; simp_rw [curveFromTuple_apply_ofLp]
  refine forall_congr' fun i ↦ ?_
  rw [eq_proximalMap_one_iff (hprop i),
    add_mem_subdifferential_quadLift_iff (hprop i).convex_epigraph, add_sub_cancel]

/-- Under mutual conjugacy of `(f 0, f 1)`, $H(x; f) = 0 \iff x = \gamma_f(s(x))$. -/
theorem lossH_eq_zero_iff_eq_curveFromTuple {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hf₁ : IsProperLscConvex (f 1))
    (hmc : IsMutuallyConjugate (f 0) (f 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    lossH f x = 0 ↔ x = curveFromTuple f (diagSum x) :=
  (lossH_eq_zero_iff_mem_subdifferential_quadLift hf₀ hf₁ hmc x).trans
    (mem_subdifferential_quadLift_iff_eq_curveFromTuple hf₀ hf₁ x)

/-- Under mutual conjugacy, the diagonal sum of $\gamma_f(s)$ is $s$. -/
theorem diagSum_curveFromTuple_of_isMutuallyConjugate {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hmc : IsMutuallyConjugate (f 0) (f 1)) (s : ℝ) :
    diagSum (curveFromTuple f s) = s := by
  rw [diagSum_fin_two, curveFromTuple_apply_ofLp, curveFromTuple_apply_ofLp,
    ← ((isMutuallyConjugate_def (f 0) (f 1)).mp hmc).1]
  exact TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one
    hf₀.isProper hf₀.convex_epigraph hf₀.lowerSemicontinuous s

/-- Under mutual conjugacy, $\gamma_f(s) \in \Gamma_f$ for every $s \in \mathbb{R}$. -/
theorem curveFromTuple_mem_zeroSetGamma_of_isMutuallyConjugate {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hf₁ : IsProperLscConvex (f 1))
    (hmc : IsMutuallyConjugate (f 0) (f 1)) (s : ℝ) :
    curveFromTuple f s ∈ zeroSetGamma f := by
  rw [mem_zeroSetGamma_iff, lossH_eq_zero_iff_eq_curveFromTuple hf₀ hf₁ hmc,
    diagSum_curveFromTuple_of_isMutuallyConjugate hf₀ hmc s]

/-- Under mutual conjugacy of `(f 0, f 1)`, `curveFromTuple f : ℝ → zeroSetGamma f` and
`diagSum : zeroSetGamma f → ℝ` are mutually inverse bijections. -/
theorem bijOn_curveFromTuple_zeroSetGamma_two {f : Fin 2 → ℝ → EReal}
    (hf₀ : IsProperLscConvex (f 0)) (hf₁ : IsProperLscConvex (f 1))
    (hmc : IsMutuallyConjugate (f 0) (f 1)) :
    Set.BijOn (curveFromTuple f) Set.univ (zeroSetGamma f) ∧
      Set.BijOn diagSum (zeroSetGamma f) Set.univ ∧
      (∀ s : ℝ, diagSum (curveFromTuple f s) = s) ∧
      ∀ x ∈ zeroSetGamma f, curveFromTuple f (diagSum x) = x := by
  have hright := diagSum_curveFromTuple_of_isMutuallyConjugate hf₀ hmc
  have hmem := curveFromTuple_mem_zeroSetGamma_of_isMutuallyConjugate hf₀ hf₁ hmc
  have hleft : ∀ x ∈ zeroSetGamma f, curveFromTuple f (diagSum x) = x := fun x hx ↦
    ((mem_zeroSetGamma_iff.mp hx |>
      (lossH_eq_zero_iff_eq_curveFromTuple hf₀ hf₁ hmc x).mp)).symm
  refine ⟨⟨fun s _ ↦ hmem s, fun s₁ _ s₂ _ hs ↦ ?_, fun x hx ↦ ⟨diagSum x, Set.mem_univ _,
      hleft x hx⟩⟩,
    ⟨fun _ _ ↦ Set.mem_univ _, fun x₁ hx₁ x₂ hx₂ hs ↦ ?_,
      fun s _ ↦ ⟨curveFromTuple f s, hmem s, hright s⟩⟩,
    hright, hleft⟩
  · have := congrArg diagSum hs; rwa [hright s₁, hright s₂] at this
  · rw [← hleft x₁ hx₁, ← hleft x₂ hx₂, hs]

end TwoDFocAndMoreau

end Papers.arxiv_2501_06975

end
end
