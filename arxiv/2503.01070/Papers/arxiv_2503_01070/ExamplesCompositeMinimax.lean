module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara,
   Jean-Christophe Pesquet, "An adaptive forward-backward-forward splitting algorithm for
   solving pseudo-monotone inclusions", arXiv:2503.01070 (v1), https://arxiv.org/abs/2503.01070v1,
   DOI: https://doi.org/10.1287/moor.2025.0931. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2503_01070.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Composite Minimization, Saddle-Point Minimax, and QCQP Instances of AFBF Splitting

Formalization of Section 3 examples from `arXiv:2503.01070v1`, instantiating
`IsAFBFStandingSplitting` and characterizing zeros as global minimizers and saddle points under
standard Lean axioms.

## Main declarations

- **Composite minimization**: `compositeSubdiffOp`, `isGeneralizedLipschitzOn_composite`,
  `hasResolventProjGrowth_compositeSubdiffOp`, `isAFBFStandingSplitting_compositeThreeTerms`,
  `isAFBFStandingSplitting_compositeThreeTerms_exact`, `mem_zeroSet_composite_iff_isMinOn`.
- **General minimax**: `minimaxOpA`, `minimaxOpB`, `minimaxOpC`, `isMaximalMonotone_minimaxOpC`,
  `resolvent_minimaxOpC`, `nearestPointProj_prodLp`, `lipschitz_minimaxOpB`,
  `isMonotoneOperator_minimaxOpB`, `isSaddlePointOn_minimax_of_mem_zeroSet`.
- **Single-constraint minimax**: `minimaxCaseAOpA`, `minimaxCaseAOpC`, `norm_smul_grad_sub_sq_le`,
  `abs_apply_sub_sq_le`, `isGeneralizedLipschitzOn_minimaxCaseAOpA`,
  `hasResolventProjGrowth_minimaxCaseAOpC`, `isAFBFStandingSplitting_minimaxCaseA`.
- **Multi-constraint minimax**: `partialNonnegOrthant`, `minimaxCaseBOpA`, `minimaxCaseBOpC`,
  `minimaxCaseBMaxGradSq`, `minimaxCaseBRho`, `norm_sum_smul_grad_sub_sq_le`,
  `sum_abs_apply_sub_sq_le`, `isGeneralizedLipschitzOn_minimaxCaseBOpA`,
  `hasResolventProjGrowth_minimaxCaseBOpC`, `isAFBFStandingSplitting_minimaxCaseB`.
- **Convex QCQP**: `qcqpFun`, `qcqpGrad`, `hasLipschitzGrad_qcqpFun`, `convexOn_univ_qcqpFun`,
  `qcqpOpA`, `qcqpOpB`, `qcqpOpC`, `isAFBFStandingSplitting_qcqp`,
  `isAFBFStandingSplitting_qcqp_exact`, `isMinOn_qcqp_of_mem_zeroSet`,
  `exists_nontrivial_qcqp_isAFBFStandingSplitting`.

## Source correspondence

Anchored to `MOR_feb25_vers1.tex` (`arXiv:2503.01070v1`):
Example 1, Eq. (9) (`CompositeThreeTerms`),
Example 2, Eq. (10)–(12) (`GeneralMinimax`),
Eq. (13)–(17) (`MinimaxCaseA`),
Eq. (19)–(23) (`MinimaxCaseB`), Remark 2, Eq. (24) (`ConvexQCQP`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_01070

open Filter Finset MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace NNReal

/-! ### Private Geometry and Calculus Helpers -/

section PrivateHelpers

private lemma isMonotoneOperator_of_convexOn_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {grad : H → H} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (grad x)) x) : IsMonotoneOperator grad := fun x y ↦ by
  have h1 := hf.add_inner_le_of_hasFDerivAt (hd x) y
  have h2 := hf.add_inner_le_of_hasFDerivAt (hd y) x
  rw [show y - x = -(x - y) by abel, inner_neg_right] at h1; rw [inner_sub_left]; linarith

private lemma norm_add_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _; rw [norm_add_sq_real, norm_sub_sq_real] at *; linarith

private lemma abs_add_sq_le (a b : ℝ) : |a + b| ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rw [sq_abs]; nlinarith [sq_nonneg (a - b)]

private lemma isClosed_prodLp_set {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] {S₁ : Set H₁} {S₂ : Set H₂} (h₁ : IsClosed S₁) (h₂ : IsClosed S₂) :
    IsClosed {z : WithLp 2 (H₁ × H₂) | z.fst ∈ S₁ ∧ z.snd ∈ S₂} :=
  (h₁.preimage (WithLp.continuous_fst 2 H₁ H₂)).inter
    (h₂.preimage (WithLp.continuous_snd 2 H₁ H₂))

private lemma convex_prodLp_set {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] {S₁ : Set H₁} {S₂ : Set H₂}
    (h₁ : Convex ℝ S₁) (h₂ : Convex ℝ S₂) :
    Convex ℝ {z : WithLp 2 (H₁ × H₂) | z.fst ∈ S₁ ∧ z.snd ∈ S₂} :=
  fun _ ⟨hx₁, hx₂⟩ _ ⟨hy₁, hy₂⟩ _ _ ha hb hab ↦ ⟨h₁ hx₁ hy₁ ha hb hab, h₂ hx₂ hy₂ ha hb hab⟩

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X] :
    ∀ (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ s.sup' hs (f · x)) := by
  classical
  intro s; induction s using Finset.induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    intro hs f hf; rcases s.eq_empty_or_nonempty with rfl | hse
    · exact (funext fun x ↦ Finset.sup'_singleton (f := (f · x)) :
        (fun x ↦ (insert a (∅ : Finset ι)).sup' hs (f · x)) = f a) ▸ hf a (mem_insert_self a ∅)
    · exact (funext fun x ↦ Finset.sup'_insert hse _ :
        (fun x ↦ (insert a s).sup' hs (f · x)) = fun x ↦ max (f a x) (s.sup' hse (f · x))) ▸
        (hf a (mem_insert_self a s)).max (ih hse f fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isSetMonotone_threeOpSum_on_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {A B : H → H} {C : H → Set H}
    (hdom : effectiveDomain C ⊆ S) (hA : ∀ ⦃x y : H⦄, x ∈ S → y ∈ S → 0 ≤ ⟪x - y, A x - A y⟫_ℝ)
    (hB : IsMonotoneOperator B) (hC : IsSetMonotone C) : IsSetMonotone (threeOpSum A B C) := by
  rintro x y u v hu hv; rw [mem_threeOpSum_iff] at hu hv
  obtain ⟨cx, hcx, rfl⟩ := hu; obtain ⟨cy, hcy, rfl⟩ := hv
  rw [show (A x + B x + cx) - (A y + B y + cy) = (A x - A y) + (B x - B y) + (cx - cy) by abel,
    inner_add_right, inner_add_right]
  exact add_nonneg (add_nonneg (hA (hdom (mem_effectiveDomain_iff.mpr ⟨cx, hcx⟩))
    (hdom (mem_effectiveDomain_iff.mpr ⟨cy, hcy⟩))) (by rw [real_inner_comm]; exact hB x y))
    (hC hcx hcy)

end PrivateHelpers

/-! ### Composite Three-Function Minimization -/

section CompositeThreeTerms
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Generalized Lipschitz bound for globally $(\nu, L_f)$-Hölder `gradF` with $\mu = 2\nu$. -/
theorem isGeneralizedLipschitzOn_composite {ν Lf : ℝ} {f : H₁ → ℝ} {gradF : H₁ → H₁}
    (hf : HasHolderGradOn ν Lf f gradF Set.univ) (D : Set H₁) (θ β : ℝ) :
    IsGeneralizedLipschitzOn D gradF (fun _ ↦ Lf ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) (2 * ν) θ β :=
  isGeneralizedLipschitzOn_of_holder θ β fun _ _ _ _ ↦ hf.norm_sub_le (mem_univ _) (mem_univ _)

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Composite subdifferential operator $C(x) = N_D(x) + L^*(\partial h_2(L x))$. -/
noncomputable def compositeSubdiffOp (D : Set H₁) (L : H₁ →L[ℝ] H₂) (h₂ : H₂ → EReal)
    (x : H₁) : Set H₁ :=
  opAdd (VariationalAnalysis.convexNormalCone D)
    (fun z ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L z)) x
/-- Definitional unfolding of `compositeSubdiffOp`. -/
theorem compositeSubdiffOp_def (D : Set H₁) (L : H₁ →L[ℝ] H₂) (h₂ : H₂ → EReal) (x : H₁) :
    compositeSubdiffOp D L h₂ x = opAdd (VariationalAnalysis.convexNormalCone D)
      (fun z ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L z)) x :=
  by rfl
/-- Membership characterization for `compositeSubdiffOp`. -/
@[simp, grind =] theorem mem_compositeSubdiffOp_iff {D : Set H₁} {L : H₁ →L[ℝ] H₂}
    {h₂ : H₂ → EReal} {x w : H₁} :
    w ∈ compositeSubdiffOp D L h₂ x ↔ ∃ n ∈ VariationalAnalysis.convexNormalCone D x,
      ∃ v ∈ TauCeti.subdifferential (innerₗ H₂) h₂ (L x),
        n + ContinuousLinearMap.adjoint L v = w := by
  simp only [compositeSubdiffOp_def, mem_opAdd_iff, Set.mem_image]
  exact ⟨fun ⟨n, hn, _, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨n, hn, v, hv, h⟩,
    fun ⟨n, hn, v, hv, h⟩ ↦ ⟨n, hn, _, ⟨v, hv, rfl⟩, h⟩⟩

section CompositeContext
variable {D : Set H₁} (L : H₁ →L[ℝ] H₂) {h₂ : H₂ → EReal} {Lh₂ : ℝ}
  (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2})
  (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤})
  (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh₂ * ‖y₁ - y₂‖)
include hh₂_bot hh₂_conv hdom hlip

/-- The effective domain of `compositeSubdiffOp D L h₂` is $D$. -/
theorem effectiveDomain_compositeSubdiffOp (hLh₂ : 0 ≤ Lh₂) :
    effectiveDomain (compositeSubdiffOp D L h₂) = D :=
  effectiveDomain_convexNormalCone_opAdd_adjoint_subdifferential L hh₂_bot hh₂_conv hdom hLh₂ hlip

/-- Maximal monotonicity of `compositeSubdiffOp D L h₂`. -/
theorem isMaximalMonotone_compositeSubdiffOp (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hLh₂ : 0 ≤ Lh₂) : IsMaximalMonotone (compositeSubdiffOp D L h₂) :=
  isMaximalMonotone_convexNormalCone_opAdd_adjoint_subdifferential hD_ne hD_closed hD_conv L
    hh₂_bot hh₂_conv hdom hLh₂ hlip

/-- Resolvent-projection growth for `compositeSubdiffOp` with $\zeta=1$, $\tau=L_{h_2}\|L\|$. -/
theorem hasResolventProjGrowth_compositeSubdiffOp (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hLh₂ : 0 ≤ Lh₂) :
    HasResolventProjGrowth (compositeSubdiffOp D L h₂) 1 (Lh₂ * ‖L‖) := by
  rw [hasResolventProjGrowth_iff]
  intro u w γ hγ
  rw [effectiveDomain_compositeSubdiffOp L hh₂_bot hh₂_conv hdom hlip hLh₂, one_mul]
  exact norm_nearestPointProj_sub_resolvent_indicator_add_comp_le hD_ne hD_closed hD_conv L
    hh₂_bot hh₂_conv hdom hLh₂ hlip u w hγ

/-- Standing splitting assumptions for composite minimization ($\tau \ge L_{h_2}\|L\|$). -/
theorem isAFBFStandingSplitting_compositeThreeTerms {ν Lf Lg τ : ℝ} {f g : H₁ → ℝ}
    {gradF gradG : H₁ → H₁} (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hf_conv : ConvexOn ℝ Set.univ f) (hν_pos : 0 < ν)
    (hf : HasHolderGradOn ν Lf f gradF Set.univ) (hg_conv : ConvexOn ℝ Set.univ g)
    (hLg_pos : 0 < Lg) (hg : TauCeti.HasLipschitzGrad Lg g gradG) (hLh₂ : 0 ≤ Lh₂)
    (hτ_pos : 0 < τ) (hτ : Lh₂ * ‖L‖ ≤ τ) :
    IsAFBFStandingSplitting gradF gradG (compositeSubdiffOp D L h₂) Lg 1 τ (2 * ν) 2 2
      (fun _ ↦ Lf ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) :=
  have hdom_eq := effectiveDomain_compositeSubdiffOp L hh₂_bot hh₂_conv hdom hlip hLh₂
  have hmax := isMaximalMonotone_compositeSubdiffOp L hh₂_bot hh₂_conv hdom hlip hD_ne hD_closed
    hD_conv hLh₂
  { dom_nonempty := hdom_eq.symm ▸ hD_ne, dom_closed := hdom_eq.symm ▸ hD_closed
    dom_convex := hdom_eq.symm ▸ hD_conv, maximalMonotone_C := hmax
    continuousOn_A := (hf.continuousOn_grad hν_pos).mono (subset_univ _)
    pos_LB := hLg_pos, lipschitz_B := fun x _ y _ ↦ hg.lipschitz x y
    pos_ζ := zero_lt_one, pos_τ := hτ_pos
    resolvent_growth := (hasResolventProjGrowth_compositeSubdiffOp L hh₂_bot hh₂_conv hdom hlip
      hD_ne hD_closed hD_conv hLh₂).mono le_rfl hτ
    pos_μ := by linarith, μ_le_two := by linarith [hf.nu_le_one]
    two_le_θ := le_rfl, two_le_β := le_rfl
    gen_lipschitz_A := isGeneralizedLipschitzOn_composite hf _ 2 2
    pseudoMonotone_sum := isSetPseudoMonotone_threeOpSum_of_isSetMonotone
      (isMonotoneOperator_of_convexOn_hasFDerivAt hf_conv fun x ↦ hf.hasFDerivAt (mem_univ x))
      (isMonotoneOperator_of_convexOn_hasFDerivAt hg_conv hg.hasFDerivAt) hmax.isSetMonotone }

/-- Exact standing splitting assumptions for composite minimization ($\tau = L_{h_2}\|L\|$). -/
theorem isAFBFStandingSplitting_compositeThreeTerms_exact {ν Lf Lg : ℝ} {f g : H₁ → ℝ}
    {gradF gradG : H₁ → H₁} (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hL_ne : L ≠ 0) (hf_conv : ConvexOn ℝ Set.univ f) (hν_pos : 0 < ν)
    (hf : HasHolderGradOn ν Lf f gradF Set.univ) (hg_conv : ConvexOn ℝ Set.univ g)
    (hLg_pos : 0 < Lg) (hg : TauCeti.HasLipschitzGrad Lg g gradG) (hLh₂_pos : 0 < Lh₂) :
    IsAFBFStandingSplitting gradF gradG (compositeSubdiffOp D L h₂) Lg 1 (Lh₂ * ‖L‖)
      (2 * ν) 2 2 (fun _ ↦ Lf ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) :=
  isAFBFStandingSplitting_compositeThreeTerms L hh₂_bot hh₂_conv hdom hlip hD_ne hD_closed hD_conv
    hf_conv hν_pos hf hg_conv hLg_pos hg hLh₂_pos.le (mul_pos hLh₂_pos (norm_pos_iff.mpr hL_ne))
    le_rfl

/-- First-order optimality equivalence for composite three-function minimization over $D$. -/
theorem mem_zeroSet_composite_iff_isMinOn {ν Lf Lg : ℝ} {f g : H₁ → ℝ} {gradF gradG : H₁ → H₁}
    (hD_conv : Convex ℝ D) (hf_conv : ConvexOn ℝ Set.univ f) (hν_pos : 0 < ν)
    (hf : HasHolderGradOn ν Lf f gradF Set.univ) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg : TauCeti.HasLipschitzGrad Lg g gradG) (hLh₂ : 0 ≤ Lh₂) {xBar : H₁} :
    xBar ∈ zeroSet (threeOpSum gradF gradG (compositeSubdiffOp D L h₂)) ↔
      xBar ∈ D ∧ IsMinOn (fun x ↦ f x + g x + (h₂ (L x)).toReal) D xBar := by
  constructor
  · intro hzero; rw [mem_zeroSet_threeOpSum_iff, mem_compositeSubdiffOp_iff] at hzero
    obtain ⟨n, hn, v, hv, hsum⟩ := hzero
    obtain ⟨hxBar, hn_in⟩ := VariationalAnalysis.mem_convexNormalCone_iff.mp hn
    refine ⟨hxBar, fun x hx ↦ ?_⟩
    have hh₂_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hv
      (hdom ⟨x, hx, rfl⟩)
    rw [innerₗ_apply_apply, ← map_sub, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm] at hh₂_sub
    have h0 := congrArg (⟪·, x - xBar⟫_ℝ) (show gradF xBar + gradG xBar + n +
      ContinuousLinearMap.adjoint L v = 0 by rw [add_assoc _ n, hsum]; abel)
    simp only [inner_add_left, inner_zero_left] at h0
    change f xBar + g xBar + (h₂ (L xBar)).toReal ≤ f x + g x + (h₂ (L x)).toReal
    linarith [hf_conv.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt (mem_univ xBar)) x,
      hg_conv.add_inner_le_of_hasFDerivAt (hg.hasFDerivAt xBar) x, hh₂_sub, hn_in x hx]
  · rintro ⟨hxBar, hmin⟩; rw [mem_zeroSet_threeOpSum_iff]
    let rTil := domainLipschitzExt Lh₂ h₂; let rComp : H₁ → ℝ := fun x ↦ rTil (L x)
    have hLx : ∃ y, h₂ y ≠ ⊤ := ⟨L xBar, hdom ⟨xBar, hxBar, rfl⟩⟩
    have hr_conv := convexOn_univ_domainLipschitzExt hLx hh₂_bot hh₂_conv hLh₂ hlip
    have hrComp_conv : ConvexOn ℝ Set.univ rComp := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simpa only [rComp, map_add, map_smul] using hr_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have hr_cont : Continuous rTil := (LipschitzWith.of_dist_le' (K := Lh₂) fun y₁ y₂ ↦ by
      simpa only [rTil, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
        abs_domainLipschitzExt_sub_le hLx hLh₂ hlip y₁ y₂).continuous
    have hfg_d : ∀ y : H₁, HasFDerivAt (f + g) (innerSL ℝ (gradF y + gradG y)) y := fun y ↦ by
      simpa only [map_add] using (hf.hasFDerivAt (mem_univ y)).add (hg.hasFDerivAt y)
    have hfg_strict : HasStrictFDerivAt (f + g) (innerSL ℝ (gradF xBar + gradG xBar)) xBar :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hfg_d)
        ((innerSL ℝ).continuous.continuousAt.comp ((continuousOn_univ.mp
          (hf.continuousOn_grad hν_pos)).add hg.continuous_grad).continuousAt)
    have hmin_Φ : IsMinOn (rComp + (f + g)) D xBar := fun x hx ↦ by
      have h3 : f xBar + g xBar + (h₂ (L xBar)).toReal ≤ f x + g x + (h₂ (L x)).toReal := hmin hx
      change rTil (L xBar) + (f xBar + g xBar) ≤ rTil (L x) + (f x + g x); dsimp only [rTil]
      rw [domainLipschitzExt_eq_toReal hLh₂ hlip (hdom ⟨xBar, hxBar, rfl⟩),
        domainLipschitzExt_eq_toReal hLh₂ hlip (hdom ⟨x, hx, rfl⟩)]; linarith
    obtain ⟨v, hv_sub, hnv⟩ := (VariationalAnalysis.isMinOn_iff_exists_neg_mem_convexNormalCone
      hD_conv (hrComp_conv.add (hf_conv.add hg_conv))
      ((hr_cont.comp L.continuous).continuousAt.add (hfg_d xBar).continuousAt) hxBar).mp hmin_Φ
    rw [VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hfg_strict] at hv_sub
    obtain ⟨w, hw, _, rfl, hv_eq⟩ := Set.mem_add.mp hv_sub
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hrComp_conv
      (hr_cont.comp L.continuous).continuousAt] at hw
    have hmem_sum : -(gradF xBar + gradG xBar) ∈
        TauCeti.subdifferential (innerₗ H₁) (fun x ↦ indicatorEReal D x + h₂ (L x)) xBar := by
      rw [indicatorEReal_add_comp_eq_domainLipschitzExt D L hh₂_bot hdom hLh₂ hlip]
      refine (TauCeti.mem_subdifferential_iff (innerₗ H₁)).mpr ⟨by simp [hxBar], by simp [hxBar],
        fun z ↦ ?_⟩
      by_cases hz : z ∈ D
      · rw [indicatorEReal_of_mem hxBar, indicatorEReal_of_mem hz, zero_add, zero_add,
          ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply]
        have hn_le := (VariationalAnalysis.mem_convexNormalCone_iff.mp hnv).2 z hz
        have hw_le := hw z
        rw [show -(gradF xBar + gradG xBar) = -v + w by rw [← hv_eq]; abel, inner_add_right,
          real_inner_comm (-v) (z - xBar), real_inner_comm w (z - xBar)]; linarith
      · rw [indicatorEReal_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    rwa [compositeSubdiffOp_def, ← subdifferential_indicatorEReal_add_comp_eq_opAdd ⟨xBar, hxBar⟩
      hD_conv L hh₂_bot hh₂_conv hdom hLh₂ hlip]
end CompositeContext
end CompositeThreeTerms

/-! ### General Minimax Problem Operators -/

section GeneralMinimaxDefs
variable {H₁ H₂ : Type*}
/-- Coupling operator $A(x, y) = (\nabla_x F(x, y), -\nabla_y F(x, y))$ on `WithLp 2`. -/
def minimaxOpA [Neg H₂] (gradFx : H₁ → H₂ → H₁) (gradFy : H₁ → H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (gradFx z.fst z.snd, -gradFy z.fst z.snd)
/-- Definitional unfolding of `minimaxOpA`. -/
theorem minimaxOpA_def [Neg H₂] (gradFx : H₁ → H₂ → H₁) (gradFy : H₁ → H₂ → H₂) :
    minimaxOpA gradFx gradFy = fun z ↦ WithLp.toLp 2 (gradFx z.fst z.snd, -gradFy z.fst z.snd) :=
  by rfl
/-- Pointwise evaluation of `minimaxOpA`. -/
@[simp, grind =] theorem minimaxOpA_apply [Neg H₂] (gradFx : H₁ → H₂ → H₁) (gradFy : H₁ → H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    minimaxOpA gradFx gradFy z = WithLp.toLp 2 (gradFx z.fst z.snd, -gradFy z.fst z.snd) := by rfl
/-- Separable smooth gradient operator $B(x, y) = (\nabla \varphi_1(x), \nabla \psi_1(y))$. -/
def minimaxOpB (gradPhi1 : H₁ → H₁) (gradPsi1 : H₂ → H₂) (z : WithLp 2 (H₁ × H₂)) :
    WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (gradPhi1 z.fst, gradPsi1 z.snd)
/-- Definitional unfolding of `minimaxOpB`. -/
theorem minimaxOpB_def (gradPhi1 : H₁ → H₁) (gradPsi1 : H₂ → H₂) :
    minimaxOpB gradPhi1 gradPsi1 = fun z ↦ WithLp.toLp 2 (gradPhi1 z.fst, gradPsi1 z.snd) := by rfl
/-- Pointwise evaluation of `minimaxOpB`. -/
@[simp, grind =] theorem minimaxOpB_apply (gradPhi1 : H₁ → H₁) (gradPsi1 : H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    minimaxOpB gradPhi1 gradPsi1 z = WithLp.toLp 2 (gradPhi1 z.fst, gradPsi1 z.snd) := by rfl
/-- Product set-valued operator $C(x, y) = C_1(x) \times C_2(y)$ on `WithLp 2 (H₁ × H₂)`. -/
def minimaxOpC (C₁ : H₁ → Set H₁) (C₂ : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    Set (WithLp 2 (H₁ × H₂)) := {w | w.fst ∈ C₁ z.fst ∧ w.snd ∈ C₂ z.snd}
/-- Definitional unfolding of `minimaxOpC`. -/
theorem minimaxOpC_def (C₁ : H₁ → Set H₁) (C₂ : H₂ → Set H₂) (z : WithLp 2 (H₁ × H₂)) :
    minimaxOpC C₁ C₂ z = {w | w.fst ∈ C₁ z.fst ∧ w.snd ∈ C₂ z.snd} := by rfl
/-- Membership characterization for `minimaxOpC`. -/
@[simp, grind =] theorem mem_minimaxOpC_iff {C₁ : H₁ → Set H₁} {C₂ : H₂ → Set H₂}
    {z w : WithLp 2 (H₁ × H₂)} :
    w ∈ minimaxOpC C₁ C₂ z ↔ w.fst ∈ C₁ z.fst ∧ w.snd ∈ C₂ z.snd := Iff.rfl
/-- Effective domain of `minimaxOpC C₁ C₂` is the product of the component effective domains. -/
theorem effectiveDomain_minimaxOpC (C₁ : H₁ → Set H₁) (C₂ : H₂ → Set H₂) :
    effectiveDomain (minimaxOpC C₁ C₂) =
      {z : WithLp 2 (H₁ × H₂) | z.fst ∈ effectiveDomain C₁ ∧ z.snd ∈ effectiveDomain C₂} := by
  ext z; simp only [mem_effectiveDomain_iff, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw₁, hw₂⟩ ↦ ⟨⟨w.fst, hw₁⟩, ⟨w.snd, hw₂⟩⟩,
    fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦ ⟨WithLp.toLp 2 (w₁, w₂), hw₁, hw₂⟩⟩
/-- Membership characterization for `effectiveDomain (minimaxOpC C₁ C₂)`. -/
theorem mem_effectiveDomain_minimaxOpC_iff {C₁ : H₁ → Set H₁} {C₂ : H₂ → Set H₂}
    {z : WithLp 2 (H₁ × H₂)} :
    z ∈ effectiveDomain (minimaxOpC C₁ C₂) ↔
      z.fst ∈ effectiveDomain C₁ ∧ z.snd ∈ effectiveDomain C₂ := by
  rw [effectiveDomain_minimaxOpC]; rfl
end GeneralMinimaxDefs

section GeneralMinimax
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
/-- Exact product Lipschitz modulus $\max(L_1, L_2)$ for `minimaxOpB` on `WithLp 2 (H₁ × H₂)`. -/
theorem lipschitz_minimaxOpB {L₁ L₂ : ℝ} {gradPhi1 : H₁ → H₁} {gradPsi1 : H₂ → H₂}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (h₁ : ∀ x x', ‖gradPhi1 x - gradPhi1 x'‖ ≤ L₁ * ‖x - x'‖)
    (h₂ : ∀ y y', ‖gradPsi1 y - gradPsi1 y'‖ ≤ L₂ * ‖y - y'‖) (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖minimaxOpB gradPhi1 gradPsi1 z₁ - minimaxOpB gradPhi1 gradPsi1 z₂‖ ≤
      max L₁ L₂ * ‖z₁ - z₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_trans hL₁ (le_max_left L₁ L₂)) (norm_nonneg _)),
    mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [minimaxOpB_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  have hp1 : ‖gradPhi1 z₁.fst - gradPhi1 z₂.fst‖ ^ 2 ≤ max L₁ L₂ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (h₁ z₁.fst z₂.fst) 2).trans <| by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₁ (le_max_left L₁ L₂) 2)
        (sq_nonneg _)
  have hp2 : ‖gradPsi1 z₁.snd - gradPsi1 z₂.snd‖ ^ 2 ≤ max L₁ L₂ ^ 2 * ‖z₁.snd - z₂.snd‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (h₂ z₁.snd z₂.snd) 2).trans <| by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₂ (le_max_right L₁ L₂) 2)
        (sq_nonneg _)
  linarith
variable [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂]
/-- Product monotonicity of `minimaxOpC C₁ C₂`. -/
theorem isSetMonotone_minimaxOpC {C₁ : H₁ → Set H₁} {C₂ : H₂ → Set H₂}
    (h₁ : IsSetMonotone C₁) (h₂ : IsSetMonotone C₂) : IsSetMonotone (minimaxOpC C₁ C₂) := by
  rintro z₁ z₂ w₁ w₂ ⟨h₁₁, h₁₂⟩ ⟨h₂₁, h₂₂⟩; rw [WithLp.prod_inner_apply]
  exact add_nonneg (h₁ h₁₁ h₂₁) (h₂ h₁₂ h₂₂)
/-- Maximal monotonicity of `minimaxOpC C₁ C₂` from maximal monotonicity of $C_1$ and $C_2$. -/
theorem isMaximalMonotone_minimaxOpC {C₁ : H₁ → Set H₁} {C₂ : H₂ → Set H₂}
    (h₁ : IsMaximalMonotone C₁) (h₂ : IsMaximalMonotone C₂) :
    IsMaximalMonotone (minimaxOpC C₁ C₂) := by
  refine ⟨isSetMonotone_minimaxOpC h₁.isSetMonotone h₂.isSetMonotone, fun z u h ↦ ?_⟩
  have hu₁ : u.fst ∈ C₁ z.fst := by
    by_contra hnot₁
    have hex : ∃ y₁ v₁, v₁ ∈ C₁ y₁ ∧ ⟪z.fst - y₁, u.fst - v₁⟫_ℝ < 0 := by
      by_contra! hall; exact hnot₁ (h₁.mem_of_monotone fun y₁ v₁ hv₁ ↦ hall y₁ v₁ hv₁)
    obtain ⟨y₁, v₁, hv₁, hlt₁⟩ := hex
    have hu₂ : u.snd ∈ C₂ z.snd := h₂.mem_of_monotone fun y₂ v₂ hv₂ ↦ by
      have h12 := h (y := .toLp 2 (y₁, y₂)) (v := .toLp 2 (v₁, v₂)) ⟨hv₁, hv₂⟩
      rw [WithLp.prod_inner_apply] at h12; simp at h12; linarith
    have h12 := h (y := .toLp 2 (y₁, z.snd)) (v := .toLp 2 (v₁, u.snd)) ⟨hv₁, hu₂⟩
    rw [WithLp.prod_inner_apply] at h12; simp at h12; linarith
  refine ⟨hu₁, h₂.mem_of_monotone fun y₂ v₂ hv₂ ↦ ?_⟩
  have h12 := h (y := .toLp 2 (z.fst, y₂)) (v := .toLp 2 (u.fst, v₂)) ⟨hu₁, hv₂⟩
  rw [WithLp.prod_inner_apply] at h12; simpa using h12
/-- Coordinatewise resolvent formula for `minimaxOpC C₁ C₂`. -/
theorem resolvent_minimaxOpC [CompleteSpace H₁] [CompleteSpace H₂] {C₁ : H₁ → Set H₁}
    {C₂ : H₂ → Set H₂} (h₁ : IsMaximalMonotone C₁) (h₂ : IsMaximalMonotone C₂)
    {γ : ℝ} (hγ : 0 < γ) (z : WithLp 2 (H₁ × H₂)) :
    resolvent (minimaxOpC C₁ C₂) γ z =
      WithLp.toLp 2 (resolvent C₁ γ z.fst, resolvent C₂ γ z.snd) := by
  symm; rw [(isMaximalMonotone_minimaxOpC h₁ h₂).eq_resolvent_iff_mem hγ, mem_minimaxOpC_iff]
  exact ⟨h₁.sub_resolvent_mem hγ z.fst, h₂.sub_resolvent_mem hγ z.snd⟩
/-- Coordinatewise nearest-point projection onto a product closed convex set. -/
theorem nearestPointProj_prodLp [CompleteSpace H₁] [CompleteSpace H₂] {S₁ : Set H₁} {S₂ : Set H₂}
    (h₁_ne : S₁.Nonempty) (h₁_closed : IsClosed S₁) (h₁_conv : Convex ℝ S₁)
    (h₂_ne : S₂.Nonempty) (h₂_closed : IsClosed S₂) (h₂_conv : Convex ℝ S₂)
    (z : WithLp 2 (H₁ × H₂)) :
    Metric.nearestPointProj {w : WithLp 2 (H₁ × H₂) | w.fst ∈ S₁ ∧ w.snd ∈ S₂} z =
      WithLp.toLp 2 (Metric.nearestPointProj S₁ z.fst, Metric.nearestPointProj S₂ z.snd) := by
  let S : Set (WithLp 2 (H₁ × H₂)) := {w | w.fst ∈ S₁ ∧ w.snd ∈ S₂}
  have hS_ne : S.Nonempty := let ⟨x, hx⟩ := h₁_ne; let ⟨y, hy⟩ := h₂_ne; ⟨.toLp 2 (x, y), hx, hy⟩
  have hS_cl := isClosed_prodLp_set h₁_closed h₂_closed
  have hS_cv := convex_prodLp_set h₁_conv h₂_conv
  rw [← resolvent_convexNormalCone_eq_nearestPointProj hS_ne hS_cl hS_cv zero_lt_one z]; symm
  rw [(isMaximalMonotone_convexNormalCone hS_ne hS_cl hS_cv).eq_resolvent_iff_mem zero_lt_one,
    inv_one, one_smul, VariationalAnalysis.convexNormalCone_prodLp]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  exact ⟨VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      h₁_ne h₁_closed h₁_conv _,
    VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj h₂_ne h₂_closed h₂_conv _⟩
/-- Monotonicity of `minimaxOpB gradPhi1 gradPsi1` from monotonicity of its components. -/
theorem isMonotoneOperator_minimaxOpB {gradPhi1 : H₁ → H₁} {gradPsi1 : H₂ → H₂}
    (h₁ : IsMonotoneOperator gradPhi1) (h₂ : IsMonotoneOperator gradPsi1) :
    IsMonotoneOperator (minimaxOpB gradPhi1 gradPsi1) := fun z₁ z₂ ↦ by
  rw [WithLp.prod_inner_apply]; exact add_nonneg (h₁ z₁.fst z₂.fst) (h₂ z₁.snd z₂.snd)

/-- Saddle-point characterization for zeros of the minimax three-operator inclusion. -/
theorem isSaddlePointOn_minimax_of_mem_zeroSet {F : H₁ → H₂ → ℝ} {gradFx : H₁ → H₂ → H₁}
    {gradFy : H₁ → H₂ → H₂} {φ₁ : H₁ → ℝ} {gradPhi1 : H₁ → H₁} {ψ₁ : H₂ → ℝ}
    {gradPsi1 : H₂ → H₂} {φ₂ : H₁ → EReal} {ψ₂ : H₂ → EReal} {zBar : WithLp 2 (H₁ × H₂)}
    (hzero : zBar ∈ zeroSet (threeOpSum (minimaxOpA gradFx gradFy)
      (minimaxOpB gradPhi1 gradPsi1) (minimaxOpC (TauCeti.subdifferential (innerₗ H₁) φ₂)
        (TauCeti.subdifferential (innerₗ H₂) ψ₂))))
    (hF_conv : ConvexOn ℝ Set.univ (fun x ↦ F x zBar.snd))
    (hFx_deriv : HasFDerivAt (fun x ↦ F x zBar.snd)
      (innerSL ℝ (gradFx zBar.fst zBar.snd)) zBar.fst)
    (hF_conc : ConcaveOn ℝ Set.univ (fun y ↦ F zBar.fst y))
    (hFy_deriv : HasFDerivAt (fun y ↦ F zBar.fst y)
      (innerSL ℝ (gradFy zBar.fst zBar.snd)) zBar.snd)
    (hφ₁_conv : ConvexOn ℝ Set.univ φ₁)
    (hφ₁_deriv : HasFDerivAt φ₁ (innerSL ℝ (gradPhi1 zBar.fst)) zBar.fst)
    (hψ₁_conv : ConvexOn ℝ Set.univ ψ₁)
    (hψ₁_deriv : HasFDerivAt ψ₁ (innerSL ℝ (gradPsi1 zBar.snd)) zBar.snd) :
    zBar.fst ∈ {x | φ₂ x ≠ ⊤} ∧ zBar.snd ∈ {y | ψ₂ y ≠ ⊤} ∧
      IsSaddlePointOn {x | φ₂ x ≠ ⊤} {y | ψ₂ y ≠ ⊤}
        (fun x y ↦ F x y + φ₁ x + (φ₂ x).toReal - (ψ₁ y + (ψ₂ y).toReal))
        zBar.fst zBar.snd := by
  rw [mem_zeroSet_threeOpSum_iff, mem_minimaxOpC_iff] at hzero; obtain ⟨hx_sub, hy_sub⟩ := hzero
  refine ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hx_sub,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hy_sub, fun x hx y hy ↦ ?_⟩
  have h1 := hF_conv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ gradFx zBar.fst zBar.snd)
    hFx_deriv x
  have h2 := hφ₁_conv.add_inner_le_of_hasFDerivAt hφ₁_deriv x
  have h3 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hx_sub hx
  have h4 := hF_conc.neg.add_inner_le_of_hasFDerivAt (g := fun _ ↦ -gradFy zBar.fst zBar.snd)
    (by simpa only [map_neg] using hFy_deriv.neg) y
  have h5 := hψ₁_conv.add_inner_le_of_hasFDerivAt hψ₁_deriv y
  have h6 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hy_sub hy
  simp only [innerₗ_apply_apply, Pi.neg_apply, WithLp.neg_fst, WithLp.neg_snd, WithLp.add_fst,
    WithLp.add_snd, minimaxOpA_apply, minimaxOpB_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    inner_neg_left, inner_add_right, inner_neg_right, neg_add_rev, neg_neg] at h3 h4 h6
  rw [real_inner_comm (gradPhi1 zBar.fst), real_inner_comm (gradFx zBar.fst zBar.snd)] at h3
  rw [real_inner_comm (gradPsi1 zBar.snd), real_inner_comm (gradFy zBar.fst zBar.snd)] at h6
  change F zBar.fst y + φ₁ zBar.fst + (φ₂ zBar.fst).toReal - (ψ₁ y + (ψ₂ y).toReal) ≤
    F x zBar.snd + φ₁ x + (φ₂ x).toReal - (ψ₁ zBar.snd + (ψ₂ zBar.snd).toReal); linarith

private lemma hasResolventProjGrowth_composite_prod_normalCone [CompleteSpace H₁]
    [CompleteSpace H₂] {D : Set H₁} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {t₂ : H₁ → EReal} (ht₂_bot : ∀ x, t₂ x ≠ ⊥)
    (ht₂_conv : Convex ℝ {q : H₁ × ℝ | t₂ q.1 ≤ q.2}) (hdom : D ⊆ {x | t₂ x ≠ ⊤})
    {Lt₂ : ℝ} (hLt₂ : 0 ≤ Lt₂)
    (ht₂_lip : ∀ x₁ x₂, t₂ x₁ ≠ ⊤ → t₂ x₂ ≠ ⊤ →
      |(t₂ x₁).toReal - (t₂ x₂).toReal| ≤ Lt₂ * ‖x₁ - x₂‖)
    {K : Set H₂} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    HasResolventProjGrowth (minimaxOpC (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H₁) t₂)
      (VariationalAnalysis.convexNormalCone K)) (Real.sqrt 2) (Real.sqrt 2 * Lt₂) := by
  have hdom' : (ContinuousLinearMap.id ℝ H₁) '' D ⊆ {x | t₂ x ≠ ⊤} := by simpa using hdom
  let C := minimaxOpC (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H₁) t₂)
    (VariationalAnalysis.convexNormalCone K)
  have hdom_eq : effectiveDomain C = {z : WithLp 2 (H₁ × H₂) | z.fst ∈ D ∧ z.snd ∈ K} := by
    rw [effectiveDomain_minimaxOpC,
      effectiveDomain_compositeSubdiffOp _ ht₂_bot ht₂_conv hdom' ht₂_lip hLt₂,
      effectiveDomain_convexNormalCone]
  have hdom_ne : (effectiveDomain C).Nonempty := by
    rw [hdom_eq]; obtain ⟨x, hx⟩ := hD_ne; obtain ⟨y, hy⟩ := hK_ne; exact ⟨.toLp 2 (x, y), hx, hy⟩
  refine (hasResolventProjGrowth_iff_forall_mem hdom_ne
    (hdom_eq.symm ▸ isClosed_prodLp_set hD_closed hK_closed)
    (hdom_eq.symm ▸ convex_prodLp_set hD_conv hK_conv)).mpr fun q hq u γ hγ ↦ ?_
  rw [hdom_eq] at hq
  rw [show C = minimaxOpC _ _ from rfl, resolvent_minimaxOpC
    (isMaximalMonotone_compositeSubdiffOp _ ht₂_bot ht₂_conv hdom' ht₂_lip hD_ne hD_closed hD_conv
      hLt₂) (isMaximalMonotone_convexNormalCone hK_ne hK_closed hK_conv) hγ]
  have hid_le : Lt₂ * ‖ContinuousLinearMap.id ℝ H₁‖ ≤ Lt₂ :=
    mul_le_of_le_one_right hLt₂ ContinuousLinearMap.norm_id_le
  have hp₁' : ‖q.fst - resolvent (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H₁) t₂) γ
      (q.fst - γ • u.fst)‖ ≤ γ * (‖u.fst‖ + Lt₂) :=
    (norm_sub_resolvent_indicator_add_comp_le_of_mem hD_closed hD_conv
      (ContinuousLinearMap.id ℝ H₁) ht₂_bot ht₂_conv hdom' hLt₂ ht₂_lip hq.1 u.fst hγ).trans
      (mul_le_mul_of_nonneg_left (by linarith) hγ.le)
  have hp₁_sq : ‖q.fst - resolvent (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H₁) t₂) γ
      (q.fst - γ • u.fst)‖ ^ 2 ≤ 2 * γ ^ 2 * ‖u.fst‖ ^ 2 + 2 * γ ^ 2 * Lt₂ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hp₁' 2; nlinarith [sq_nonneg (γ * (‖u.fst‖ - Lt₂))]
  have hp₂ : ‖q.snd - resolvent (VariationalAnalysis.convexNormalCone K) γ
      (q.snd - γ • u.snd)‖ ≤ γ * ‖u.snd‖ := by
    rw [resolvent_convexNormalCone_eq_nearestPointProj hK_ne hK_closed hK_conv hγ, norm_sub_rev]
    simpa [norm_smul, Real.norm_of_nonneg hγ.le] using
      norm_nearestPointProj_sub_le_of_mem hK_closed hK_conv hq.2 (q.snd - γ • u.snd)
  have hp₂_sq := pow_le_pow_left₀ (norm_nonneg _) hp₂ 2; rw [mul_pow] at hp₂_sq
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ.le (by positivity)),
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.smul_fst, WithLp.smul_snd]
  have hsq2 : (γ * (Real.sqrt 2 * ‖u‖ + Real.sqrt 2 * Lt₂)) ^ 2 =
      2 * γ ^ 2 * ‖u‖ ^ 2 + 4 * γ ^ 2 * ‖u‖ * Lt₂ + 2 * γ ^ 2 * Lt₂ ^ 2 := by
    ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
  rw [hsq2, WithLp.prod_norm_sq_eq_of_L2 u]
  nlinarith [sq_nonneg γ, sq_nonneg ‖u.snd‖, show 0 ≤ 4 * γ ^ 2 * ‖u‖ * Lt₂ by positivity]

end GeneralMinimax

/-! ### Minimax Case (a): Single Inequality Coupling $F(x, y) = y \, g(x)$ -/

section MinimaxCaseA
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Coupling operator $A(x, y) = (y \nabla g(x), -g(x))$ on `WithLp 2 (H × ℝ)`. -/
def minimaxCaseAOpA (gradG : H → H) (g : H → ℝ) : WithLp 2 (H × ℝ) → WithLp 2 (H × ℝ) :=
  minimaxOpA (fun x y ↦ y • gradG x) (fun x _ ↦ g x)
/-- Definitional unfolding of `minimaxCaseAOpA`. -/
theorem minimaxCaseAOpA_def (gradG : H → H) (g : H → ℝ) :
    minimaxCaseAOpA gradG g = fun z ↦ WithLp.toLp 2 (z.snd • gradG z.fst, -g z.fst) := by rfl
/-- Pointwise evaluation of `minimaxCaseAOpA`. -/
@[simp, grind =] theorem minimaxCaseAOpA_apply (gradG : H → H) (g : H → ℝ)
    (z : WithLp 2 (H × ℝ)) :
    minimaxCaseAOpA gradG g z = WithLp.toLp 2 (z.snd • gradG z.fst, -g z.fst) := by rfl
/-- Product operator $C(x, y) = (N_D(x) + \partial t_2(x)) \times N_{[0, \infty)}(y)$. -/
noncomputable def minimaxCaseAOpC [CompleteSpace H] (D : Set H) (t₂ : H → EReal) :
    WithLp 2 (H × ℝ) → Set (WithLp 2 (H × ℝ)) :=
  minimaxOpC (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H) t₂)
    (VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)))
/-- Definitional unfolding of `minimaxCaseAOpC`. -/
theorem minimaxCaseAOpC_def [CompleteSpace H] (D : Set H) (t₂ : H → EReal) :
    minimaxCaseAOpC D t₂ = minimaxOpC (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H) t₂)
      (VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ))) := by rfl
/-- Membership characterization for `minimaxCaseAOpC`. -/
@[simp, grind =] theorem mem_minimaxCaseAOpC_iff [CompleteSpace H] {D : Set H} {t₂ : H → EReal}
    {z w : WithLp 2 (H × ℝ)} :
    w ∈ minimaxCaseAOpC D t₂ z ↔
      w.fst ∈ compositeSubdiffOp D (ContinuousLinearMap.id ℝ H) t₂ z.fst ∧
        w.snd ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) z.snd := Iff.rfl
/-- Exact algebraic monotonicity identity for `minimaxCaseAOpA` via convex tangent residuals. -/
theorem inner_minimaxCaseAOpA_sub_eq (gradG : H → H) (g : H → ℝ) (z₁ z₂ : WithLp 2 (H × ℝ)) :
    ⟪minimaxCaseAOpA gradG g z₁ - minimaxCaseAOpA gradG g z₂, z₁ - z₂⟫_ℝ =
      z₁.snd * (g z₂.fst - g z₁.fst - ⟪gradG z₁.fst, z₂.fst - z₁.fst⟫_ℝ) +
        z₂.snd * (g z₁.fst - g z₂.fst - ⟪gradG z₂.fst, z₁.fst - z₂.fst⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  simp only [minimaxCaseAOpA_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst,
    WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, inner_sub_left, real_inner_smul_left,
    RCLike.inner_apply, conj_trivial]
  rw [show ⟪gradG z₁.fst, z₂.fst - z₁.fst⟫_ℝ = -⟪gradG z₁.fst, z₁.fst - z₂.fst⟫_ℝ by
    rw [show z₂.fst - z₁.fst = -(z₁.fst - z₂.fst) by abel, inner_neg_right]]; ring
/-- Squared-norm decomposition of `minimaxCaseAOpA gradG g z₁ - minimaxCaseAOpA gradG g z₂`. -/
theorem norm_sq_minimaxCaseAOpA_sub_eq (gradG : H → H) (g : H → ℝ) (z₁ z₂ : WithLp 2 (H × ℝ)) :
    ‖minimaxCaseAOpA gradG g z₁ - minimaxCaseAOpA gradG g z₂‖ ^ 2 =
      ‖z₁.snd • gradG z₁.fst - z₂.snd • gradG z₂.fst‖ ^ 2 + |g z₂.fst - g z₁.fst| ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [minimaxCaseAOpA_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, Real.norm_eq_abs, neg_sub_neg]
/-- Product-term squared-norm bound $\|y_1 \nabla g(x_1) - y_2 \nabla g(x_2)\|^2$. -/
theorem norm_smul_grad_sub_sq_le {ν Lg : ℝ} {g : H → ℝ} {gradG : H → H}
    (hg : HasHolderGradOn ν Lg g gradG Set.univ) (x₁ x₂ : H) (y₁ y₂ : ℝ) :
    ‖y₁ • gradG x₁ - y₂ • gradG x₂‖ ^ 2 ≤ 2 * ‖gradG x₁‖ ^ 2 * |y₁ - y₂| ^ 2 +
      4 * Lg ^ 2 * |y₁| ^ 2 * ‖x₁ - x₂‖ ^ (2 * ν) +
      4 * Lg ^ 2 * |y₁ - y₂| ^ 2 * ‖x₁ - x₂‖ ^ (2 * ν) := by
  have h1 := norm_add_sq_le ((y₁ - y₂) • gradG x₁) (y₂ • (gradG x₁ - gradG x₂))
  rw [show (y₁ - y₂) • gradG x₁ + y₂ • (gradG x₁ - gradG x₂) = y₁ • gradG x₁ - y₂ • gradG x₂ by
    rw [sub_smul, smul_sub]; abel, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at h1
  have hhold_sq : ‖gradG x₁ - gradG x₂‖ ^ 2 ≤ Lg ^ 2 * ‖x₁ - x₂‖ ^ (2 * ν) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg.norm_sub_le (mem_univ x₂) (mem_univ x₁)) 2
    rwa [mul_pow, ← Real.rpow_natCast (‖x₁ - x₂‖ ^ ν) 2, ← Real.rpow_mul (norm_nonneg _),
      show ν * ((2 : ℕ) : ℝ) = 2 * ν by norm_num; ring] at hsq
  have hy2 : y₂ ^ 2 ≤ 2 * y₁ ^ 2 + 2 * (y₁ - y₂) ^ 2 := by
    nlinarith [abs_add_sq_le y₁ (y₂ - y₁), sq_abs (y₁ + (y₂ - y₁)), sq_abs (y₂ - y₁)]
  have hterm2 : 2 * (y₂ ^ 2 * ‖gradG x₁ - gradG x₂‖ ^ 2) ≤
      2 * ((2 * y₁ ^ 2 + 2 * (y₁ - y₂) ^ 2) * (Lg ^ 2 * ‖x₁ - x₂‖ ^ (2 * ν))) := by gcongr
  simp only [sq_abs]; linarith
/-- Objective difference square bound $|g(x_2) - g(x_1)|^2$ for $(\nu, L_g)$-Hölder $\nabla g$. -/
theorem abs_apply_sub_sq_le {ν Lg : ℝ} {g : H → ℝ} {gradG : H → H}
    (hg : HasHolderGradOn ν Lg g gradG Set.univ) (x₁ x₂ : H) :
    |g x₂ - g x₁| ^ 2 ≤ 2 * ‖gradG x₁‖ ^ 2 * ‖x₁ - x₂‖ ^ 2 +
      4 * Lg ^ 2 * ‖x₁ - x₂‖ ^ (2 + 2 * ν) := by
  have h1 := abs_add_sq_le ⟪gradG x₁, x₂ - x₁⟫_ℝ (g x₂ - g x₁ - ⟪gradG x₁, x₂ - x₁⟫_ℝ)
  rw [add_sub_cancel] at h1
  have hcs_sq : ⟪gradG x₁, x₂ - x₁⟫_ℝ ^ 2 ≤ ‖gradG x₁‖ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    rw [← sq_abs]; simpa only [mul_pow, norm_sub_rev x₁ x₂] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradG x₁) (x₂ - x₁)) 2
  have hrem_sq : (g x₂ - g x₁ - ⟪gradG x₁, x₂ - x₁⟫_ℝ) ^ 2 ≤
      (Lg / (1 + ν)) ^ 2 * ‖x₁ - x₂‖ ^ (2 + 2 * ν) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_sub_inner_le_of_hasHolderGradOn_univ hg x₁ x₂) 2
    rwa [sq_abs, mul_pow, ← Real.rpow_natCast (‖x₂ - x₁‖ ^ (1 + ν)) 2,
      ← Real.rpow_mul (norm_nonneg _), norm_sub_rev x₂ x₁,
      show (1 + ν) * ((2 : ℕ) : ℝ) = 2 + 2 * ν by norm_num; ring] at hs
  have hcoef : 2 * (Lg / (1 + ν)) ^ 2 ≤ 4 * Lg ^ 2 := by
    have := div_le_self (sq_nonneg Lg) (by nlinarith [hg.nu_nonneg] : (1 : ℝ) ≤ (1 + ν) ^ 2)
    rw [div_pow]; linarith [sq_nonneg Lg]
  have h2 : 2 * (g x₂ - g x₁ - ⟪gradG x₁, x₂ - x₁⟫_ℝ) ^ 2 ≤
      4 * Lg ^ 2 * ‖x₁ - x₂‖ ^ (2 + 2 * ν) :=
    (mul_le_mul_of_nonneg_left hrem_sq zero_le_two).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (norm_nonneg _) _)
  linarith
/-- Generalized Lipschitz bound for `minimaxCaseAOpA` ($\mu=2\nu, \theta=2, \beta=2+2\nu$). -/
theorem isGeneralizedLipschitzOn_minimaxCaseAOpA {ν Lg : ℝ} {g : H → ℝ} {gradG : H → H}
    (hν_pos : 0 < ν) (hg : HasHolderGradOn ν Lg g gradG Set.univ) (S : Set (WithLp 2 (H × ℝ))) :
    IsGeneralizedLipschitzOn S (minimaxCaseAOpA gradG g)
      (fun z ↦ 4 * Lg ^ 2 * |z.snd| ^ 2) (fun z ↦ 2 * ‖gradG z.fst‖ ^ 2)
      (fun _ ↦ 4 * Lg ^ 2) (2 * ν) 2 (2 + 2 * ν) := by
  have hc1 : Continuous (WithLp.fst : WithLp 2 (H × ℝ) → H) := WithLp.continuous_fst 2 H ℝ
  have hc2 : Continuous (WithLp.snd : WithLp 2 (H × ℝ) → ℝ) := WithLp.continuous_snd 2 H ℝ
  have hcg : Continuous gradG := continuousOn_univ.mp (hg.continuousOn_grad hν_pos)
  rw [isGeneralizedLipschitzOn_iff]
  refine ⟨by fun_prop, by fun_prop, continuous_const, fun _ ↦ by positivity,
    fun _ ↦ by positivity, fun _ ↦ by positivity, fun z₁ _ z₂ _ ↦ ?_⟩
  rw [norm_sq_minimaxCaseAOpA_sub_eq]
  have h29 := norm_smul_grad_sub_sq_le hg z₁.fst z₂.fst z₁.snd z₂.snd
  have h30 := abs_apply_sub_sq_le hg z₁.fst z₂.fst
  have hnorm_sq : ‖z₁.fst - z₂.fst‖ ^ 2 + |z₁.snd - z₂.snd| ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hx_le : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hnorm_sq]
    linarith [sq_nonneg |z₁.snd - z₂.snd|]
  have hpow2 : ‖z₁.fst - z₂.fst‖ ^ (2 + 2 * ν) =
      ‖z₁.fst - z₂.fst‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 * ν) := by
    rw [← Real.rpow_two ‖z₁.fst - z₂.fst‖, ← Real.rpow_add' (norm_nonneg _) (by linarith)]
  have hmul_z : ‖z₁ - z₂‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 * ν) ≤ ‖z₁ - z₂‖ ^ (2 + 2 * ν) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx_le (by linarith))
      (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_two ‖z₁ - z₂‖, ← Real.rpow_add' (norm_nonneg _) (by linarith)]
  have hsplit : 4 * Lg ^ 2 * |z₁.snd - z₂.snd| ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 * ν) +
      4 * Lg ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 + 2 * ν) =
      4 * Lg ^ 2 * (‖z₁ - z₂‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 * ν)) := by
    rw [hpow2, ← hnorm_sq]; ring
  have hgrad_sum : 2 * ‖gradG z₁.fst‖ ^ 2 * |z₁.snd - z₂.snd| ^ 2 +
      2 * ‖gradG z₁.fst‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ 2 =
      2 * ‖gradG z₁.fst‖ ^ 2 * ‖z₁ - z₂‖ ^ 2 := by rw [← hnorm_sq]; ring
  rw [Real.rpow_two]
  have hlin : ‖z₁.snd • gradG z₁.fst - z₂.snd • gradG z₂.fst‖ ^ 2 + |g z₂.fst - g z₁.fst| ^ 2 ≤
      4 * Lg ^ 2 * |z₁.snd| ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 * ν) +
        2 * ‖gradG z₁.fst‖ ^ 2 * ‖z₁ - z₂‖ ^ 2 +
        4 * Lg ^ 2 * (‖z₁ - z₂‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ (2 * ν)) := by
    linarith [h29, h30, hsplit, hgrad_sum]
  exact hlin.trans (by gcongr)
section CaseAComplete
variable [CompleteSpace H] {D : Set H} {t₂ : H → EReal} {Lt₂ : ℝ}
  (ht₂_bot : ∀ x, t₂ x ≠ ⊥) (ht₂_conv : Convex ℝ {q : H × ℝ | t₂ q.1 ≤ q.2})
  (hdom : D ⊆ {x | t₂ x ≠ ⊤})
  (ht₂_lip : ∀ x₁ x₂, t₂ x₁ ≠ ⊤ → t₂ x₂ ≠ ⊤ →
    |(t₂ x₁).toReal - (t₂ x₂).toReal| ≤ Lt₂ * ‖x₁ - x₂‖)
include ht₂_bot ht₂_conv hdom ht₂_lip
/-- Effective domain of `minimaxCaseAOpC D t₂` is $D \times [0, \infty)$. -/
theorem effectiveDomain_minimaxCaseAOpC (hLt₂ : 0 ≤ Lt₂) :
    effectiveDomain (minimaxCaseAOpC D t₂) = {z : WithLp 2 (H × ℝ) | z.fst ∈ D ∧ 0 ≤ z.snd} := by
  have hdom' : (ContinuousLinearMap.id ℝ H) '' D ⊆ {x | t₂ x ≠ ⊤} := by simpa using hdom
  rw [minimaxCaseAOpC_def, effectiveDomain_minimaxOpC,
    effectiveDomain_compositeSubdiffOp _ ht₂_bot ht₂_conv hdom' ht₂_lip hLt₂,
    effectiveDomain_convexNormalCone]; rfl
/-- Maximal monotonicity of `minimaxCaseAOpC D t₂`. -/
theorem isMaximalMonotone_minimaxCaseAOpC (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hLt₂ : 0 ≤ Lt₂) : IsMaximalMonotone (minimaxCaseAOpC D t₂) := by
  have hdom' : (ContinuousLinearMap.id ℝ H) '' D ⊆ {x | t₂ x ≠ ⊤} := by simpa using hdom
  exact isMaximalMonotone_minimaxOpC
    (isMaximalMonotone_compositeSubdiffOp _ ht₂_bot ht₂_conv hdom' ht₂_lip hD_ne hD_closed hD_conv
      hLt₂) (isMaximalMonotone_convexNormalCone ⟨0, le_rfl⟩ isClosed_Ici (convex_Ici 0))
/-- Resolvent growth for `minimaxCaseAOpC` with $\zeta = \sqrt{2}$, $\tau = \sqrt{2} L_{t_2}$. -/
theorem hasResolventProjGrowth_minimaxCaseAOpC (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hLt₂ : 0 ≤ Lt₂) :
    HasResolventProjGrowth (minimaxCaseAOpC D t₂) (Real.sqrt 2) (Real.sqrt 2 * Lt₂) :=
  hasResolventProjGrowth_composite_prod_normalCone hD_ne hD_closed hD_conv ht₂_bot ht₂_conv
    hdom hLt₂ ht₂_lip ⟨0, le_rfl⟩ isClosed_Ici (convex_Ici 0)

/-- Standing splitting assumptions for the single-constraint minimax problem. -/
theorem isAFBFStandingSplitting_minimaxCaseA {ν Lg Lφ₁ Lψ₁ LB : ℝ} {g φ₁ : H → ℝ}
    {gradG gradPhi1 : H → H} {ψ₁ gradPsi1 : ℝ → ℝ} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hg_conv : ConvexOn ℝ Set.univ g) (hν_pos : 0 < ν)
    (hg : HasHolderGradOn ν Lg g gradG Set.univ) (hφ₁_conv : ConvexOn ℝ Set.univ φ₁)
    (hφ₁_lip : TauCeti.HasLipschitzGrad Lφ₁ φ₁ gradPhi1) (hψ₁_conv : ConvexOn ℝ Set.univ ψ₁)
    (hψ₁_lip : TauCeti.HasLipschitzGrad Lψ₁ ψ₁ gradPsi1) (hLB_pos : 0 < LB)
    (hLB_ge : max Lφ₁ Lψ₁ ≤ LB) (hLt₂_pos : 0 < Lt₂) :
    IsAFBFStandingSplitting (minimaxCaseAOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
      (minimaxCaseAOpC D t₂) LB (Real.sqrt 2) (Real.sqrt 2 * Lt₂) (2 * ν) 2 (2 + 2 * ν)
      (fun z ↦ 4 * Lg ^ 2 * |z.snd| ^ 2) (fun z ↦ 2 * ‖gradG z.fst‖ ^ 2)
      (fun _ ↦ 4 * Lg ^ 2) :=
  have hdom_eq := effectiveDomain_minimaxCaseAOpC ht₂_bot ht₂_conv hdom ht₂_lip hLt₂_pos.le
  have hmax := isMaximalMonotone_minimaxCaseAOpC ht₂_bot ht₂_conv hdom ht₂_lip hD_ne hD_closed
    hD_conv hLt₂_pos.le
  have hcg := continuousOn_univ.mp (hg.continuousOn_grad hν_pos)
  have hcont_g : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg.hasFDerivAt (mem_univ x)).continuousAt
  { dom_nonempty := by rw [hdom_eq]; obtain ⟨x, hx⟩ := hD_ne; exact ⟨.toLp 2 (x, 0), hx, le_rfl⟩
    dom_closed := hdom_eq.symm ▸ isClosed_prodLp_set hD_closed isClosed_Ici
    dom_convex := hdom_eq.symm ▸ convex_prodLp_set hD_conv (convex_Ici 0)
    maximalMonotone_C := hmax
    continuousOn_A := ((WithLp.prod_continuous_toLp 2 H ℝ).comp
      (((WithLp.continuous_snd 2 H ℝ).smul (hcg.comp (WithLp.continuous_fst 2 H ℝ))).prodMk
        (hcont_g.comp (WithLp.continuous_fst 2 H ℝ)).neg)).continuousOn
    pos_LB := hLB_pos
    lipschitz_B := fun z₁ _ z₂ _ ↦
      (lipschitz_minimaxOpB hφ₁_lip.nonneg hψ₁_lip.nonneg hφ₁_lip.lipschitz hψ₁_lip.lipschitz
        z₁ z₂).trans (mul_le_mul_of_nonneg_right hLB_ge (norm_nonneg _))
    pos_ζ := Real.sqrt_pos.mpr zero_lt_two
    pos_τ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hLt₂_pos
    resolvent_growth := hasResolventProjGrowth_minimaxCaseAOpC ht₂_bot ht₂_conv hdom ht₂_lip
      hD_ne hD_closed hD_conv hLt₂_pos.le
    pos_μ := by linarith, μ_le_two := by linarith [hg.nu_le_one]
    two_le_θ := le_rfl, two_le_β := by linarith
    gen_lipschitz_A := isGeneralizedLipschitzOn_minimaxCaseAOpA hν_pos hg _
    pseudoMonotone_sum := (isSetMonotone_threeOpSum_on_dom
      (S := {z : WithLp 2 (H × ℝ) | 0 ≤ z.snd}) (by rw [hdom_eq]; exact fun _ h ↦ h.2)
      (fun z₁ z₂ hz₁ hz₂ ↦ by
        rw [real_inner_comm, inner_minimaxCaseAOpA_sub_eq]
        have h1 := hg_conv.add_inner_le_of_hasFDerivAt (hg.hasFDerivAt (mem_univ z₁.fst)) z₂.fst
        have h2 := hg_conv.add_inner_le_of_hasFDerivAt (hg.hasFDerivAt (mem_univ z₂.fst)) z₁.fst
        exact add_nonneg (mul_nonneg hz₁ (by linarith)) (mul_nonneg hz₂ (by linarith)))
      (isMonotoneOperator_minimaxOpB (isMonotoneOperator_of_convexOn_hasFDerivAt hφ₁_conv
        hφ₁_lip.hasFDerivAt) (isMonotoneOperator_of_convexOn_hasFDerivAt hψ₁_conv
        hψ₁_lip.hasFDerivAt)) hmax.isSetMonotone).isSetPseudoMonotone }

end CaseAComplete
end MinimaxCaseA

/-! ### Minimax Case (b): Multi-Constraint Coupling $F(x, y) = \sum_{i=1}^m y_i g_i(x)$ -/

section MinimaxCaseB

/-- Partial nonnegative orthant $[0, \infty)^{\bar{m}} \times \mathbb{R}^{m - \bar{m}}$. -/
def partialNonnegOrthant (m mBar : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | ∀ i : Fin m, i.val < mBar → 0 ≤ y i}
/-- Definitional unfolding of `partialNonnegOrthant`. -/
theorem partialNonnegOrthant_def (m mBar : ℕ) :
    partialNonnegOrthant m mBar = {y | ∀ i : Fin m, i.val < mBar → 0 ≤ y i} := by rfl
/-- Membership characterization for `partialNonnegOrthant`. -/
@[simp, grind =] theorem mem_partialNonnegOrthant_iff {m mBar : ℕ}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ partialNonnegOrthant m mBar ↔ ∀ i : Fin m, i.val < mBar → 0 ≤ y i := Iff.rfl
/-- Zero belongs to `partialNonnegOrthant m mBar`. -/
theorem zero_mem_partialNonnegOrthant (m mBar : ℕ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ partialNonnegOrthant m mBar := fun _ _ ↦ le_rfl
/-- `partialNonnegOrthant m mBar` is nonempty. -/
theorem nonempty_partialNonnegOrthant (m mBar : ℕ) :
    (partialNonnegOrthant m mBar).Nonempty := ⟨0, zero_mem_partialNonnegOrthant m mBar⟩
/-- `partialNonnegOrthant m mBar` is closed. -/
theorem isClosed_partialNonnegOrthant (m mBar : ℕ) : IsClosed (partialNonnegOrthant m mBar) := by
  rw [show partialNonnegOrthant m mBar =
    ⋂ i : Fin m, ⋂ (_ : i.val < mBar), {y : EuclideanSpace ℝ (Fin m) | 0 ≤ y i} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)
/-- `partialNonnegOrthant m mBar` is convex. -/
theorem convex_partialNonnegOrthant (m mBar : ℕ) : Convex ℝ (partialNonnegOrthant m mBar) :=
  fun _ hx _ hy _ _ ha hb _ i hi ↦ add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))

/-- Explicit KKT normal-cone characterization for `partialNonnegOrthant m mBar`. -/
theorem mem_convexNormalCone_partialNonnegOrthant_iff {m mBar : ℕ}
    {y v : EuclideanSpace ℝ (Fin m)} :
    v ∈ VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar) y ↔
      (∀ i : Fin m, i.val < mBar → 0 ≤ y i) ∧
        (∀ i : Fin m, i.val < mBar → v i ≤ 0 ∧ v i * y i = 0) ∧
        (∀ i : Fin m, mBar ≤ i.val → v i = 0) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]; constructor
  · rintro ⟨hy, hv⟩; refine ⟨hy, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hpos : v i ≤ 0 := by
        have h1 := hv (y + EuclideanSpace.single i (1 : ℝ)) fun j hj ↦ by
          simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> linarith [hy j hj]
        simpa [EuclideanSpace.inner_single_right] using h1
      have h0 : 0 ≤ v i * y i := by
        have h1 := hv (y - EuclideanSpace.single i (y i)) fun j hj ↦ by
          simp only [PiLp.sub_apply, PiLp.single_apply]; split_ifs with hji
          · rw [hji, sub_self]
          · simpa using hy j hj
        rw [sub_sub_cancel_left, inner_neg_right, EuclideanSpace.inner_single_right] at h1
        simp only [starRingEnd_apply, star_trivial, Left.neg_nonpos_iff] at h1; linarith
      exact ⟨hpos, le_antisymm (mul_nonpos_of_nonpos_of_nonneg hpos (hy i hi)) h0⟩
    · have hle : v i * v i ≤ 0 := by
        have h1 := hv (y + EuclideanSpace.single i (v i)) fun j hj ↦ by
          simp only [PiLp.add_apply, PiLp.single_apply, ite_eq_right_iff.mpr fun heq ↦
            absurd heq (Fin.ext_iff.ne.mpr (Nat.ne_of_lt (lt_of_lt_of_le hj hi))), add_zero]
          exact hy j hj
        simpa [EuclideanSpace.inner_single_right] using h1
      exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  · rintro ⟨hy, hlt, hge⟩; refine ⟨hy, fun y' hy' ↦ ?_⟩
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    by_cases hi : i.val < mBar
    · obtain ⟨hvi, hcomp⟩ := hlt i hi; nlinarith [hy' i hi]
    · simp [hge i (Nat.le_of_not_lt hi)]

/-- Multi-constraint coupling operator $A(x,y) = (\sum_i y_i \nabla g_i(x), -(g_i(x))_i)$. -/
noncomputable def minimaxCaseBOpA {H : Type*} [SMul ℝ H] [AddCommMonoid H] {m : ℕ}
    (gradG : Fin m → H → H) (g : Fin m → H → ℝ) :
    WithLp 2 (H × EuclideanSpace ℝ (Fin m)) → WithLp 2 (H × EuclideanSpace ℝ (Fin m)) :=
  minimaxOpA (fun x y ↦ ∑ i : Fin m, y i • gradG i x) (fun x _ ↦ WithLp.toLp 2 fun i ↦ g i x)
/-- Definitional unfolding of `minimaxCaseBOpA`. -/
theorem minimaxCaseBOpA_def {H : Type*} [SMul ℝ H] [AddCommMonoid H] {m : ℕ}
    (gradG : Fin m → H → H) (g : Fin m → H → ℝ) :
    minimaxCaseBOpA gradG g = fun z ↦
      WithLp.toLp 2 (∑ i : Fin m, z.snd i • gradG i z.fst,
        -(WithLp.toLp 2 fun i ↦ g i z.fst)) := by rfl
/-- Pointwise evaluation of `minimaxCaseBOpA`. -/
@[simp, grind =] theorem minimaxCaseBOpA_apply {H : Type*} [SMul ℝ H] [AddCommMonoid H] {m : ℕ}
    (gradG : Fin m → H → H) (g : Fin m → H → ℝ)
    (z : WithLp 2 (H × EuclideanSpace ℝ (Fin m))) :
    minimaxCaseBOpA gradG g z =
      WithLp.toLp 2 (∑ i : Fin m, z.snd i • gradG i z.fst,
        -(WithLp.toLp 2 fun i ↦ g i z.fst)) := by rfl

/-- Multi-constraint product operator $(N_D + \partial t_2) \times N_{K_{m,\bar{m}}}$. -/
noncomputable def minimaxCaseBOpC {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (D : Set H) (t₂ : H → EReal) (m mBar : ℕ) :
    WithLp 2 (H × EuclideanSpace ℝ (Fin m)) → Set (WithLp 2 (H × EuclideanSpace ℝ (Fin m))) :=
  minimaxOpC (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H) t₂)
    (VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar))
/-- Definitional unfolding of `minimaxCaseBOpC`. -/
theorem minimaxCaseBOpC_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (D : Set H) (t₂ : H → EReal) (m mBar : ℕ) :
    minimaxCaseBOpC D t₂ m mBar =
      minimaxOpC (compositeSubdiffOp D (ContinuousLinearMap.id ℝ H) t₂)
        (VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar)) := by rfl
/-- Membership characterization for `minimaxCaseBOpC`. -/
@[simp, grind =] theorem mem_minimaxCaseBOpC_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} {t₂ : H → EReal} {m mBar : ℕ}
    {z w : WithLp 2 (H × EuclideanSpace ℝ (Fin m))} :
    w ∈ minimaxCaseBOpC D t₂ m mBar z ↔
      w.fst ∈ compositeSubdiffOp D (ContinuousLinearMap.id ℝ H) t₂ z.fst ∧
        w.snd ∈ VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar) z.snd :=
  Iff.rfl

/-- Maximum squared gradient norm $\max_{1 \le i \le m} \|\nabla g_i(x)\|^2$ for `NeZero m`. -/
def minimaxCaseBMaxGradSq {H : Type*} [NormedAddCommGroup H] {m : ℕ} [NeZero m]
    (gradG : Fin m → H → H) (x : H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖gradG i x‖ ^ 2
/-- Definitional unfolding of `minimaxCaseBMaxGradSq`. -/
theorem minimaxCaseBMaxGradSq_def {H : Type*} [NormedAddCommGroup H] {m : ℕ} [NeZero m]
    (gradG : Fin m → H → H) (x : H) :
    minimaxCaseBMaxGradSq gradG x =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖gradG i x‖ ^ 2 := by rfl
/-- Pointwise evaluation of `minimaxCaseBMaxGradSq`. -/
@[simp, grind =] theorem minimaxCaseBMaxGradSq_apply {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    [NeZero m] (gradG : Fin m → H → H) (x : H) :
    minimaxCaseBMaxGradSq gradG x =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖gradG i x‖ ^ 2 := by rfl

/-- Scale $\rho(x, y) = 2 \max(m \max_i \|\nabla g_i(x)\|^2, (\sum_i L_{g_i} |y_i|)^2)$. -/
noncomputable def minimaxCaseBRho {H : Type*} [NormedAddCommGroup H] {m : ℕ} [NeZero m]
    (gradG : Fin m → H → H) (Lg : Fin m → ℝ) (x : H) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  2 * max ((m : ℝ) * minimaxCaseBMaxGradSq gradG x) ((∑ i : Fin m, Lg i * |y i|) ^ 2)
/-- Definitional unfolding of `minimaxCaseBRho`. -/
theorem minimaxCaseBRho_def {H : Type*} [NormedAddCommGroup H] {m : ℕ} [NeZero m]
    (gradG : Fin m → H → H) (Lg : Fin m → ℝ) (x : H) (y : EuclideanSpace ℝ (Fin m)) :
    minimaxCaseBRho gradG Lg x y =
      2 * max ((m : ℝ) * minimaxCaseBMaxGradSq gradG x) ((∑ i : Fin m, Lg i * |y i|) ^ 2) := by rfl
/-- Pointwise evaluation of `minimaxCaseBRho`. -/
@[simp, grind =] theorem minimaxCaseBRho_apply {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    [NeZero m] (gradG : Fin m → H → H) (Lg : Fin m → ℝ) (x : H)
    (y : EuclideanSpace ℝ (Fin m)) :
    minimaxCaseBRho gradG Lg x y =
      2 * max ((m : ℝ) * minimaxCaseBMaxGradSq gradG x) ((∑ i : Fin m, Lg i * |y i|) ^ 2) := by rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact algebraic monotonicity identity for `minimaxCaseBOpA` via tangent residuals. -/
theorem inner_minimaxCaseBOpA_sub_eq {m : ℕ} (gradG : Fin m → H → H) (g : Fin m → H → ℝ)
    (z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin m))) :
    ⟪minimaxCaseBOpA gradG g z₁ - minimaxCaseBOpA gradG g z₂, z₁ - z₂⟫_ℝ =
      ∑ i : Fin m,
        (z₁.snd i * (g i z₂.fst - g i z₁.fst - ⟪gradG i z₁.fst, z₂.fst - z₁.fst⟫_ℝ) +
          z₂.snd i * (g i z₁.fst - g i z₂.fst - ⟪gradG i z₂.fst, z₁.fst - z₂.fst⟫_ℝ)) := by
  rw [WithLp.prod_inner_apply]
  simp only [minimaxCaseBOpA_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst,
    WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.inner_apply, PiLp.neg_apply,
    PiLp.sub_apply, RCLike.inner_apply, conj_trivial, inner_sub_left, sum_inner,
    real_inner_smul_left]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ⟪gradG i z₁.fst, z₂.fst - z₁.fst⟫_ℝ = -⟪gradG i z₁.fst, z₁.fst - z₂.fst⟫_ℝ by
    rw [show z₂.fst - z₁.fst = -(z₁.fst - z₂.fst) by abel, inner_neg_right]]; ring

private lemma inner_minimaxCaseBOpA_sub_nonneg {m mBar : ℕ} {g : Fin m → H → ℝ}
    {gradG : Fin m → H → H} (hg_conv : ∀ i : Fin m, i.val < mBar → ConvexOn ℝ Set.univ (g i))
    (hg_aff : ∀ i : Fin m, mBar ≤ i.val → ∃ (l : H) (r : ℝ), ∀ x, g i x = ⟪l, x⟫_ℝ - r)
    (hg_deriv : ∀ i x, HasFDerivAt (g i) (innerSL ℝ (gradG i x)) x)
    {z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin m))}
    (hz₁ : z₁.snd ∈ partialNonnegOrthant m mBar) (hz₂ : z₂.snd ∈ partialNonnegOrthant m mBar) :
    0 ≤ ⟪z₁ - z₂, minimaxCaseBOpA gradG g z₁ - minimaxCaseBOpA gradG g z₂⟫_ℝ := by
  rw [real_inner_comm, inner_minimaxCaseBOpA_sub_eq]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i.val < mBar
  · have h1 := (hg_conv i hi).add_inner_le_of_hasFDerivAt (hg_deriv i z₁.fst) z₂.fst
    have h2 := (hg_conv i hi).add_inner_le_of_hasFDerivAt (hg_deriv i z₂.fst) z₁.fst
    exact add_nonneg (mul_nonneg (hz₁ i hi) (by linarith)) (mul_nonneg (hz₂ i hi) (by linarith))
  · obtain ⟨l, r, haff⟩ := hg_aff i (Nat.le_of_not_lt hi)
    have hres (x₁ x₂ : H) : g i x₂ - g i x₁ - ⟪gradG i x₁, x₂ - x₁⟫_ℝ = 0 := by
      have hd_aff : HasFDerivAt (g i) (innerSL ℝ l) x₁ := by
        rw [funext haff]; simpa using ((innerSL ℝ l).hasFDerivAt.sub_const r :
          HasFDerivAt (fun x ↦ ⟪l, x⟫_ℝ - r) (innerSL ℝ l) x₁)
      have hu := DFunLike.congr_fun ((hg_deriv i x₁).unique hd_aff) (x₂ - x₁)
      simp only [innerSL_apply_apply] at hu; rw [hu, haff x₂, haff x₁, inner_sub_right]; ring
    rw [hres z₁.fst z₂.fst, hres z₂.fst z₁.fst]; simp

private lemma continuous_minimaxCaseBOpA {m : ℕ} {Lg : Fin m → ℝ} {g : Fin m → H → ℝ}
    {gradG : Fin m → H → H} (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (g i) (gradG i)) :
    Continuous (minimaxCaseBOpA gradG g) :=
  let E := EuclideanSpace ℝ (Fin m)
  (WithLp.prod_continuous_toLp 2 H E).comp (Continuous.prodMk
    (continuous_finsetSum Finset.univ fun i _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp (WithLp.continuous_snd 2 H E)).smul
        ((hg i).continuous_grad.comp (WithLp.continuous_fst 2 H E)))
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      (continuous_pi fun i ↦ (hg i).continuous.comp (WithLp.continuous_fst 2 H E))).neg)

/-- Squared-norm decomposition of `minimaxCaseBOpA gradG g z₁ - minimaxCaseBOpA gradG g z₂`. -/
theorem norm_sq_minimaxCaseBOpA_sub_eq {m : ℕ} (gradG : Fin m → H → H) (g : Fin m → H → ℝ)
    (z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin m))) :
    ‖minimaxCaseBOpA gradG g z₁ - minimaxCaseBOpA gradG g z₂‖ ^ 2 =
      ‖∑ i : Fin m, (z₁.snd i • gradG i z₁.fst - z₂.snd i • gradG i z₂.fst)‖ ^ 2 +
        ∑ i : Fin m, |g i z₂.fst - g i z₁.fst| ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
  simp only [minimaxCaseBOpA_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, PiLp.sub_apply, neg_sub_neg, Finset.sum_sub_distrib, sq_abs]

/-- Multi-constraint coupling squared-norm bound via `minimaxCaseBRho` and $\sum_i L_{g_i}^2$. -/
theorem norm_sum_smul_grad_sub_sq_le {m : ℕ} [NeZero m] {Lg : Fin m → ℝ}
    {g : Fin m → H → ℝ} {gradG : Fin m → H → H}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (g i) (gradG i))
    (z₁ z₂ : WithLp 2 (H × EuclideanSpace ℝ (Fin m))) :
    ‖∑ i : Fin m, (z₁.snd i • gradG i z₁.fst - z₂.snd i • gradG i z₂.fst)‖ ^ 2 ≤
      2 * minimaxCaseBRho gradG Lg z₁.fst z₁.snd * ‖z₁ - z₂‖ ^ 2 +
        2 * (∑ i : Fin m, Lg i ^ 2) * ‖z₁ - z₂‖ ^ 4 := by
  set x₁ := z₁.fst; set y₁ := z₁.snd; set x₂ := z₂.fst; set y₂ := z₂.snd
  set maxG := minimaxCaseBMaxGradSq gradG x₁; set ρ := minimaxCaseBRho gradG Lg x₁ y₁
  have hρ_half : ρ / 2 = max ((m : ℝ) * maxG) ((∑ i : Fin m, Lg i * |y₁ i|) ^ 2) := by
    dsimp only [ρ, minimaxCaseBRho]; ring
  have hm_le : Real.sqrt ((m : ℝ) * maxG) ≤ Real.sqrt (ρ / 2) :=
    Real.sqrt_le_sqrt (hρ_half ▸ le_max_left _ _)
  have hy_le : ∑ i : Fin m, Lg i * |y₁ i| ≤ Real.sqrt (ρ / 2) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg i).nonneg (abs_nonneg _))]
    exact Real.sqrt_le_sqrt (hρ_half ▸ le_max_right _ _)
  have hterm_le (i : Fin m) : ‖y₁ i • gradG i x₁ - y₂ i • gradG i x₂‖ ≤
      Real.sqrt maxG * |y₁ i - y₂ i| +
        (Lg i * |y₁ i| * ‖x₁ - x₂‖ + Lg i * |y₂ i - y₁ i| * ‖x₁ - x₂‖) := by
    have htri : ‖y₁ i • gradG i x₁ - y₂ i • gradG i x₂‖ ≤
        |y₁ i - y₂ i| * ‖gradG i x₁‖ + |y₂ i| * ‖gradG i x₁ - gradG i x₂‖ := by
      rw [show y₁ i • gradG i x₁ - y₂ i • gradG i x₂ =
        (y₁ i - y₂ i) • gradG i x₁ + y₂ i • (gradG i x₁ - gradG i x₂) by
          rw [sub_smul, smul_sub]; abel]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le ((y₁ i - y₂ i) • gradG i x₁) (y₂ i • (gradG i x₁ - gradG i x₂))
    have hg_sq : ‖gradG i x₁‖ ≤ Real.sqrt maxG := by
      rw [← Real.sqrt_sq (norm_nonneg (gradG i x₁))]
      exact Real.sqrt_le_sqrt (Finset.le_sup' (f := fun j ↦ ‖gradG j x₁‖ ^ 2) (Finset.mem_univ i))
    have hy2_abs : |y₂ i| ≤ |y₁ i| + |y₂ i - y₁ i| := by
      simpa only [add_sub_cancel] using abs_add_le (y₁ i) (y₂ i - y₁ i)
    have h1 := mul_le_mul_of_nonneg_left hg_sq (abs_nonneg (y₁ i - y₂ i))
    have h2 := mul_le_mul hy2_abs ((hg i).lipschitz x₁ x₂) (norm_nonneg (gradG i x₁ - gradG i x₂))
      (add_nonneg (abs_nonneg (y₁ i)) (abs_nonneg (y₂ i - y₁ i)))
    linarith [(hg i).nonneg]
  have hnorm_sum : ‖∑ i : Fin m, (y₁ i • gradG i x₁ - y₂ i • gradG i x₂)‖ ≤
      Real.sqrt maxG * (∑ i : Fin m, |y₁ i - y₂ i|) + (∑ i : Fin m, Lg i * |y₁ i|) * ‖x₁ - x₂‖ +
        (∑ i : Fin m, Lg i * |y₂ i - y₁ i|) * ‖x₁ - x₂‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq (by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]; ring))
  have hcs_ones : ∑ i : Fin m, |y₁ i - y₂ i| ≤ Real.sqrt m * ‖y₁ - y₂‖ := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg m), EuclideanSpace.real_norm_sq_eq]
    simpa only [PiLp.sub_apply, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] using Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ |y₁ i - y₂ i|))
  have hcs_Lg : (∑ i : Fin m, Lg i * |y₂ i - y₁ i|) ^ 2 ≤
      (∑ i : Fin m, Lg i ^ 2) * ‖y₁ - y₂‖ ^ 2 := by
    simpa only [sq_abs, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, abs_sub_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Lg (fun i ↦ |y₂ i - y₁ i|)
  set A : ℝ := Real.sqrt (ρ / 2) * (‖y₁ - y₂‖ + ‖x₁ - x₂‖)
  set B : ℝ := (∑ i : Fin m, Lg i * |y₂ i - y₁ i|) * ‖x₁ - x₂‖
  have hA_ge : Real.sqrt maxG * (∑ i : Fin m, |y₁ i - y₂ i|) +
      (∑ i : Fin m, Lg i * |y₁ i|) * ‖x₁ - x₂‖ ≤ A := by
    have h1 : Real.sqrt maxG * (∑ i : Fin m, |y₁ i - y₂ i|) ≤ Real.sqrt (ρ / 2) * ‖y₁ - y₂‖ :=
      (mul_le_mul_of_nonneg_left hcs_ones (Real.sqrt_nonneg _)).trans <| by
        rw [← mul_assoc, mul_comm (Real.sqrt maxG), ← Real.sqrt_mul (Nat.cast_nonneg m)]
        exact mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hy_le (norm_nonneg (x₁ - x₂)); dsimp only [A]; linarith
  have hS_sq : ‖∑ i : Fin m, (y₁ i • gradG i x₁ - y₂ i • gradG i x₂)‖ ^ 2 ≤
      2 * A ^ 2 + 2 * B ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hnorm_sum.trans (add_le_add hA_ge le_rfl)) 2).trans
      (by nlinarith [sq_nonneg (A - B)])
  have hnorm_z : ‖z₁ - z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    simpa only [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)
  have hA_sq : 2 * A ^ 2 ≤ 2 * ρ * ‖z₁ - z₂‖ ^ 2 := by
    have hxy_sq : (‖y₁ - y₂‖ + ‖x₁ - x₂‖) ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
      rw [hnorm_z]; nlinarith [sq_nonneg (‖y₁ - y₂‖ - ‖x₁ - x₂‖)]
    have hρ_nn : 0 ≤ ρ / 2 := le_trans (sq_nonneg _) (hρ_half ▸ le_max_right _ _)
    have : 2 * A ^ 2 = ρ * (‖y₁ - y₂‖ + ‖x₁ - x₂‖) ^ 2 := by
      dsimp only [A]; rw [mul_pow, Real.sq_sqrt hρ_nn]; ring
    nlinarith [mul_le_mul_of_nonneg_left hxy_sq (by linarith : 0 ≤ ρ)]
  have hB_sq : 2 * B ^ 2 ≤ 2 * (∑ i : Fin m, Lg i ^ 2) * ‖z₁ - z₂‖ ^ 4 := by
    have h1 : (∑ i : Fin m, Lg i * |y₂ i - y₁ i|) ^ 2 ≤ (∑ i : Fin m, Lg i ^ 2) * ‖z₁ - z₂‖ ^ 2 :=
      hcs_Lg.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x₁ - x₂‖])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hmul : B ^ 2 ≤ ((∑ i : Fin m, Lg i ^ 2) * ‖z₁ - z₂‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
      dsimp only [B]; rw [mul_pow]
      exact mul_le_mul h1 (by linarith [sq_nonneg ‖y₁ - y₂‖]) (sq_nonneg _) (by positivity)
    linarith
  linarith

/-- Objective difference squared sum bound $\sum_i |g_i(x_2) - g_i(x_1)|^2$. -/
theorem sum_abs_apply_sub_sq_le {m : ℕ} {Lg : Fin m → ℝ} {g : Fin m → H → ℝ}
    {gradG : Fin m → H → H} (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (g i) (gradG i))
    (x₁ x₂ : H) :
    ∑ i : Fin m, |g i x₂ - g i x₁| ^ 2 ≤
      2 * (∑ i : Fin m, ‖gradG i x₁‖ ^ 2) * ‖x₁ - x₂‖ ^ 2 +
        ((1 / 2 : ℝ) * ∑ i : Fin m, Lg i ^ 2) * ‖x₁ - x₂‖ ^ 4 := by
  have hterm (i : Fin m) : |g i x₂ - g i x₁| ^ 2 ≤
      2 * ‖gradG i x₁‖ ^ 2 * ‖x₁ - x₂‖ ^ 2 + ((1 / 2 : ℝ) * Lg i ^ 2) * ‖x₁ - x₂‖ ^ 4 := by
    have h1 := abs_add_sq_le ⟪gradG i x₁, x₂ - x₁⟫_ℝ (g i x₂ - g i x₁ - ⟪gradG i x₁, x₂ - x₁⟫_ℝ)
    rw [add_sub_cancel] at h1
    have hcs_sq : ⟪gradG i x₁, x₂ - x₁⟫_ℝ ^ 2 ≤ ‖gradG i x₁‖ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
      rw [← sq_abs]; simpa only [mul_pow, norm_sub_rev x₁ x₂] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradG i x₁) (x₂ - x₁)) 2
    have hrem_sq := pow_le_pow_left₀ (abs_nonneg _) ((hg i).abs_sub_sub_inner_le x₁ x₂) 2
    rw [sq_abs, norm_sub_rev x₂ x₁] at hrem_sq; linarith [hrem_sq]
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum])

/-- Generalized Lipschitz regularity of `minimaxCaseBOpA` with $\mu = 2$, $\theta = 4$. -/
theorem isGeneralizedLipschitzOn_minimaxCaseBOpA {m : ℕ} [NeZero m] {Lg : Fin m → ℝ}
    {g : Fin m → H → ℝ} {gradG : Fin m → H → H}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (g i) (gradG i))
    (S : Set (WithLp 2 (H × EuclideanSpace ℝ (Fin m)))) (β : ℝ) :
    IsGeneralizedLipschitzOn S (minimaxCaseBOpA gradG g)
      (fun z ↦ 2 * (minimaxCaseBRho gradG Lg z.fst z.snd + ∑ i : Fin m, ‖gradG i z.fst‖ ^ 2))
      (fun _ ↦ (5 / 2 : ℝ) * ∑ i : Fin m, Lg i ^ 2) (fun _ ↦ 0) 2 4 β := by
  let E := EuclideanSpace ℝ (Fin m)
  have hcsup : Continuous (fun x : H ↦ minimaxCaseBMaxGradSq gradG x) :=
    continuous_finset_sup' Finset.univ Finset.univ_nonempty (fun i x ↦ ‖gradG i x‖ ^ 2)
      fun i _ ↦ (hg i).continuous_grad.norm.pow 2
  have hcrho : Continuous (fun z : WithLp 2 (H × E) ↦ minimaxCaseBRho gradG Lg z.fst z.snd) := by
    simp only [minimaxCaseBRho_def]
    exact continuous_const.mul
      ((continuous_const.mul (hcsup.comp (WithLp.continuous_fst 2 H E))).max
        ((continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
            (WithLp.continuous_snd 2 H E)).abs).pow 2))
  have hca : Continuous (fun z : WithLp 2 (H × E) ↦
      2 * (minimaxCaseBRho gradG Lg z.fst z.snd + ∑ i : Fin m, ‖gradG i z.fst‖ ^ 2)) :=
    continuous_const.mul (hcrho.add (continuous_finsetSum Finset.univ fun i _ ↦
      ((hg i).continuous_grad.comp (WithLp.continuous_fst 2 H E)).norm.pow 2))
  rw [isGeneralizedLipschitzOn_iff]
  refine ⟨hca, continuous_const, continuous_const,
    fun z ↦ mul_nonneg zero_le_two (add_nonneg (mul_nonneg zero_le_two
      (le_trans (sq_nonneg _) (le_max_right _ _))) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    fun _ ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    fun _ ↦ le_rfl, fun z₁ _ z₂ _ ↦ ?_⟩
  rw [norm_sq_minimaxCaseBOpA_sub_eq]
  have hx_le : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    have hnz := WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)
    rw [WithLp.sub_fst, WithLp.sub_snd] at hnz
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnz]; linarith [sq_nonneg ‖z₁.snd - z₂.snd‖]
  have h33_z := (sum_abs_apply_sub_sq_le hg z₁.fst z₂.fst).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_le 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_le 4) (by positivity)))
  norm_cast; linarith [norm_sum_smul_grad_sub_sq_le hg z₁ z₂]

section CaseBComplete
variable [CompleteSpace H] {D : Set H} {t₂ : H → EReal} {m mBar : ℕ} {Lt₂ : ℝ}
  (ht₂_bot : ∀ x, t₂ x ≠ ⊥) (ht₂_conv : Convex ℝ {q : H × ℝ | t₂ q.1 ≤ q.2})
  (hdom : D ⊆ {x | t₂ x ≠ ⊤})
  (ht₂_lip : ∀ x₁ x₂, t₂ x₁ ≠ ⊤ → t₂ x₂ ≠ ⊤ →
    |(t₂ x₁).toReal - (t₂ x₂).toReal| ≤ Lt₂ * ‖x₁ - x₂‖)
include ht₂_bot ht₂_conv hdom ht₂_lip
/-- Effective domain of `minimaxCaseBOpC D t₂ m mBar`. -/
theorem effectiveDomain_minimaxCaseBOpC (hLt₂ : 0 ≤ Lt₂) :
    effectiveDomain (minimaxCaseBOpC D t₂ m mBar) =
      {z : WithLp 2 (H × EuclideanSpace ℝ (Fin m)) |
        z.fst ∈ D ∧ z.snd ∈ partialNonnegOrthant m mBar} := by
  have hdom' : (ContinuousLinearMap.id ℝ H) '' D ⊆ {x | t₂ x ≠ ⊤} := by simpa using hdom
  rw [minimaxCaseBOpC_def, effectiveDomain_minimaxOpC,
    effectiveDomain_compositeSubdiffOp _ ht₂_bot ht₂_conv hdom' ht₂_lip hLt₂,
    effectiveDomain_convexNormalCone]
/-- Maximal monotonicity of `minimaxCaseBOpC D t₂ m mBar`. -/
theorem isMaximalMonotone_minimaxCaseBOpC (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hLt₂ : 0 ≤ Lt₂) :
    IsMaximalMonotone (minimaxCaseBOpC D t₂ m mBar) := by
  have hdom' : (ContinuousLinearMap.id ℝ H) '' D ⊆ {x | t₂ x ≠ ⊤} := by simpa using hdom
  exact isMaximalMonotone_minimaxOpC
    (isMaximalMonotone_compositeSubdiffOp _ ht₂_bot ht₂_conv hdom' ht₂_lip hD_ne hD_closed hD_conv
      hLt₂)
    (isMaximalMonotone_convexNormalCone (nonempty_partialNonnegOrthant m mBar)
      (isClosed_partialNonnegOrthant m mBar) (convex_partialNonnegOrthant m mBar))
/-- Resolvent growth for `minimaxCaseBOpC` with $\zeta = \sqrt{2}$, $\tau = \sqrt{2} L_{t_2}$. -/
theorem hasResolventProjGrowth_minimaxCaseBOpC (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (hLt₂ : 0 ≤ Lt₂) :
    HasResolventProjGrowth (minimaxCaseBOpC D t₂ m mBar) (Real.sqrt 2) (Real.sqrt 2 * Lt₂) :=
  hasResolventProjGrowth_composite_prod_normalCone hD_ne hD_closed hD_conv ht₂_bot ht₂_conv
    hdom hLt₂ ht₂_lip (nonempty_partialNonnegOrthant m mBar)
    (isClosed_partialNonnegOrthant m mBar) (convex_partialNonnegOrthant m mBar)
/-- Standing splitting assumptions for the multi-constraint minimax problem. -/
theorem isAFBFStandingSplitting_minimaxCaseB [NeZero m] {Lg : Fin m → ℝ} {Lφ₁ Lψ₁ LB : ℝ}
    {g : Fin m → H → ℝ} {gradG : Fin m → H → H} {φ₁ : H → ℝ} {gradPhi1 : H → H}
    {ψ₁ : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradPsi1 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hg_conv : ∀ i : Fin m, i.val < mBar → ConvexOn ℝ Set.univ (g i))
    (hg_aff : ∀ i : Fin m, mBar ≤ i.val → ∃ (l : H) (r : ℝ), ∀ x, g i x = ⟪l, x⟫_ℝ - r)
    (hg_lip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (g i) (gradG i))
    (hφ₁_conv : ConvexOn ℝ Set.univ φ₁) (hφ₁_lip : TauCeti.HasLipschitzGrad Lφ₁ φ₁ gradPhi1)
    (hψ₁_conv : ConvexOn ℝ Set.univ ψ₁) (hψ₁_lip : TauCeti.HasLipschitzGrad Lψ₁ ψ₁ gradPsi1)
    (hLB_pos : 0 < LB) (hLB_ge : max Lφ₁ Lψ₁ ≤ LB) (hLt₂_pos : 0 < Lt₂) :
    IsAFBFStandingSplitting (minimaxCaseBOpA gradG g) (minimaxOpB gradPhi1 gradPsi1)
      (minimaxCaseBOpC D t₂ m mBar) LB (Real.sqrt 2) (Real.sqrt 2 * Lt₂) 2 4 4
      (fun z ↦ 2 * (minimaxCaseBRho gradG Lg z.fst z.snd + ∑ i : Fin m, ‖gradG i z.fst‖ ^ 2))
      (fun _ ↦ (5 / 2 : ℝ) * ∑ i : Fin m, Lg i ^ 2) (fun _ ↦ 0) :=
  have hdom_eq := effectiveDomain_minimaxCaseBOpC (m := m) (mBar := mBar) ht₂_bot ht₂_conv hdom
    ht₂_lip hLt₂_pos.le
  have hmax := isMaximalMonotone_minimaxCaseBOpC ht₂_bot ht₂_conv hdom ht₂_lip hD_ne hD_closed
    hD_conv hLt₂_pos.le
  { dom_nonempty := by
      rw [hdom_eq]; obtain ⟨x, hx⟩ := hD_ne
      exact ⟨.toLp 2 (x, 0), hx, zero_mem_partialNonnegOrthant m mBar⟩
    dom_closed :=
      hdom_eq.symm ▸ isClosed_prodLp_set hD_closed (isClosed_partialNonnegOrthant m mBar)
    dom_convex := hdom_eq.symm ▸ convex_prodLp_set hD_conv (convex_partialNonnegOrthant m mBar)
    maximalMonotone_C := hmax
    continuousOn_A := (continuous_minimaxCaseBOpA hg_lip).continuousOn
    pos_LB := hLB_pos
    lipschitz_B := fun z₁ _ z₂ _ ↦
      (lipschitz_minimaxOpB hφ₁_lip.nonneg hψ₁_lip.nonneg hφ₁_lip.lipschitz hψ₁_lip.lipschitz
        z₁ z₂).trans (mul_le_mul_of_nonneg_right hLB_ge (norm_nonneg _))
    pos_ζ := Real.sqrt_pos.mpr zero_lt_two
    pos_τ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hLt₂_pos
    resolvent_growth := hasResolventProjGrowth_minimaxCaseBOpC ht₂_bot ht₂_conv hdom ht₂_lip
      hD_ne hD_closed hD_conv hLt₂_pos.le
    pos_μ := by norm_num, μ_le_two := le_rfl, two_le_θ := by norm_num, two_le_β := by norm_num
    gen_lipschitz_A := isGeneralizedLipschitzOn_minimaxCaseBOpA hg_lip _ 4
    pseudoMonotone_sum := (isSetMonotone_threeOpSum_on_dom
      (S := {z : WithLp 2 (H × EuclideanSpace ℝ (Fin m)) | z.snd ∈ partialNonnegOrthant m mBar})
      (by rw [hdom_eq]; exact fun _ h ↦ h.2)
      (fun _ _ hz₁ hz₂ ↦ inner_minimaxCaseBOpA_sub_nonneg hg_conv hg_aff
        (fun i x ↦ (hg_lip i).hasFDerivAt x) hz₁ hz₂)
      (isMonotoneOperator_minimaxOpB (isMonotoneOperator_of_convexOn_hasFDerivAt hφ₁_conv
        hφ₁_lip.hasFDerivAt) (isMonotoneOperator_of_convexOn_hasFDerivAt hψ₁_conv
        hψ₁_lip.hasFDerivAt)) hmax.isSetMonotone).isSetPseudoMonotone }

end CaseBComplete
end MinimaxCaseB

/-! ### Convex Quadratically Constrained Quadratic Programming (QCQP) -/

section ConvexQCQP
/-- Convex quadratic form $\frac{1}{2}\langle x, M x \rangle + \langle l, x \rangle - r$. -/
noncomputable def qcqpFun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪l, x⟫_ℝ - r
/-- Definitional unfolding of `qcqpFun`. -/
theorem qcqpFun_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    qcqpFun M l r = fun x ↦ (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪l, x⟫_ℝ - r := by rfl
/-- Pointwise evaluation of `qcqpFun`. -/
@[simp, grind =] theorem qcqpFun_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (l : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpFun M l r x = (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪l, x⟫_ℝ - r := by rfl
/-- Gradient $M x + l$ of `qcqpFun M l r` on $\mathbb{R}^n$. -/
noncomputable def qcqpGrad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  M.toEuclideanLin x + l
/-- Definitional unfolding of `qcqpGrad`. -/
theorem qcqpGrad_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : EuclideanSpace ℝ (Fin n)) :
    qcqpGrad M l = fun x ↦ M.toEuclideanLin x + l := by rfl
/-- Pointwise evaluation of `qcqpGrad`. -/
@[simp, grind =] theorem qcqpGrad_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (l : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpGrad M l x = M.toEuclideanLin x + l := by rfl
private lemma inner_toEuclideanLin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM x y).symm
/-- Global Lipschitz-gradient smoothness of `qcqpFun` with operator-norm modulus $\|M\|$. -/
theorem hasLipschitzGrad_qcqpFun {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (l : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TauCeti.HasLipschitzGrad ‖M.toEuclideanLin.toContinuousLinearMap‖
      (qcqpFun M l r) (qcqpGrad M l) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    M.toEuclideanLin.toContinuousLinearMap
  refine ⟨norm_nonneg T, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hquad : HasFDerivAt (fun z ↦ ⟪z, T z⟫_ℝ) (innerSL ℝ ((2 : ℝ) • T x)) x :=
      ((hasFDerivAt_id x).inner (𝕜 := ℝ) T.hasFDerivAt).congr_fderiv <| by
        ext v; simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
          real_inner_smul_left]
        change ⟪x, M.toEuclideanLin v⟫_ℝ + ⟪v, M.toEuclideanLin x⟫_ℝ =
          2 * ⟪M.toEuclideanLin x, v⟫_ℝ
        rw [inner_toEuclideanLin_symm hM x v, real_inner_comm v]; ring
    have hlin : HasFDerivAt (fun z ↦ ⟪l, z⟫_ℝ - r) (innerSL ℝ l) x := by
      simpa using ((innerSL ℝ l).hasFDerivAt.sub_const r :
        HasFDerivAt (fun z ↦ ⟪l, z⟫_ℝ - r) (innerSL ℝ l) x)
    refine (((hquad.const_mul (1 / 2 : ℝ)).add hlin).congr_of_eventuallyEq (Eventually.of_forall
      fun z ↦ by
        simp only [Pi.add_apply, qcqpFun_apply, T, LinearMap.coe_toContinuousLinearMap']
        ring)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, qcqpGrad_apply, inner_add_left]
    change (1 / 2 : ℝ) * (2 * ⟪M.toEuclideanLin x, v⟫_ℝ) + ⟪l, v⟫_ℝ = _; ring
  · change ‖(T x + l) - (T y + l)‖ ≤ ‖T‖ * ‖x - y‖
    rw [show (T x + l) - (T y + l) = T (x - y) by rw [map_sub]; abel]
    exact T.le_opNorm (x - y)
private lemma qcqpFun_tangent_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (l : EuclideanSpace ℝ (Fin n)) (r : ℝ) (z w : EuclideanSpace ℝ (Fin n)) :
    qcqpFun M l r z + ⟪qcqpGrad M l z, w - z⟫_ℝ ≤ qcqpFun M l r w := by
  have hpsd : 0 ≤ ⟪w - z, M.toEuclideanLin (w - z)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa only [star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      using hM.dotProduct_mulVec_nonneg (WithLp.ofLp (w - z))
  have hdiff : qcqpFun M l r w - qcqpFun M l r z - ⟪qcqpGrad M l z, w - z⟫_ℝ =
      (1 / 2 : ℝ) * ⟪w - z, M.toEuclideanLin (w - z)⟫_ℝ := by
    simp only [qcqpFun_apply, qcqpGrad_apply, inner_add_left, inner_sub_right, map_sub,
      inner_sub_left]
    rw [inner_toEuclideanLin_symm hM.isHermitian z w, real_inner_comm (M.toEuclideanLin z) w,
      real_inner_comm (M.toEuclideanLin z) z]; ring
  linarith
/-- Global convexity of `qcqpFun M l r` when $M$ is positive semidefinite. -/
theorem convexOn_univ_qcqpFun {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (l : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ConvexOn ℝ Set.univ (qcqpFun M l r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin n) := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (qcqpFun_tangent_le hM l r z x) ha
  have hy := mul_le_mul_of_nonneg_left (qcqpFun_tangent_le hM l r z y) hb
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]; dsimp only [z]; abel
  have hin : a * ⟪qcqpGrad M l z, x - z⟫_ℝ + b * ⟪qcqpGrad M l z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have heq : a * qcqpFun M l r z + b * qcqpFun M l r z = qcqpFun M l r z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith
/-- Primal-dual coupling operator $A$ for convex QCQP. -/
noncomputable def qcqpOpA {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (l : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  minimaxCaseBOpA (fun i ↦ qcqpGrad (Q i) (l i)) (fun i ↦ qcqpFun (Q i) (l i) (r i))
/-- Definitional unfolding of `qcqpOpA`. -/
theorem qcqpOpA_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (l : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    qcqpOpA Q l r =
      minimaxCaseBOpA (fun i ↦ qcqpGrad (Q i) (l i)) (fun i ↦ qcqpFun (Q i) (l i) (r i)) := by rfl
/-- Pointwise evaluation of `qcqpOpA`. -/
@[simp, grind =] theorem qcqpOpA_apply {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (l : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    qcqpOpA Q l r z =
      WithLp.toLp 2 (∑ i : Fin m, z.snd i • ((Q i).toEuclideanLin z.fst + l i),
        -(WithLp.toLp 2 fun i ↦ (1 / 2 : ℝ) * ⟪z.fst, (Q i).toEuclideanLin z.fst⟫_ℝ +
          ⟪l i, z.fst⟫_ℝ - r i)) := by rfl
/-- Objective-gradient operator $B(x, y) = (Q_0 x + b, 0)$ for convex QCQP. -/
noncomputable def qcqpOpB {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  minimaxOpB (qcqpGrad Q₀ b) (fun _ ↦ 0)
/-- Definitional unfolding of `qcqpOpB`. -/
theorem qcqpOpB_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    qcqpOpB Q₀ b = minimaxOpB (qcqpGrad Q₀ b) (fun _ : EuclideanSpace ℝ (Fin m) ↦ 0) := by rfl
/-- Pointwise evaluation of `qcqpOpB`. -/
@[simp, grind =] theorem qcqpOpB_apply {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    qcqpOpB (m := m) Q₀ b z = WithLp.toLp 2 (Q₀.toEuclideanLin z.fst + b, 0) := by rfl
/-- Primal-dual orthant normal-cone operator $C$ for convex QCQP. -/
noncomputable def qcqpOpC (n m mBar : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  minimaxOpC (VariationalAnalysis.convexNormalCone (partialNonnegOrthant n n))
    (VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar))
/-- Definitional unfolding of `qcqpOpC`. -/
theorem qcqpOpC_def (n m mBar : ℕ) :
    qcqpOpC n m mBar =
      minimaxOpC (VariationalAnalysis.convexNormalCone (partialNonnegOrthant n n))
        (VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar)) := by rfl
/-- Membership characterization for `qcqpOpC`. -/
@[simp, grind =] theorem mem_qcqpOpC_iff {n m mBar : ℕ}
    {z w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    w ∈ qcqpOpC n m mBar z ↔
      w.fst ∈ VariationalAnalysis.convexNormalCone (partialNonnegOrthant n n) z.fst ∧
        w.snd ∈ VariationalAnalysis.convexNormalCone (partialNonnegOrthant m mBar) z.snd :=
  Iff.rfl
private lemma qcqpOpC_eq_convexNormalCone (n m mBar : ℕ) :
    qcqpOpC n m mBar = VariationalAnalysis.convexNormalCone
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
        z.fst ∈ partialNonnegOrthant n n ∧ z.snd ∈ partialNonnegOrthant m mBar} := by
  funext z; ext w
  exact (VariationalAnalysis.convexNormalCone_prodLp (partialNonnegOrthant n n)
    (partialNonnegOrthant m mBar) z w).symm
/-- Effective domain of `qcqpOpC n m mBar` is the primal-dual partial nonnegative orthant. -/
theorem effectiveDomain_qcqpOpC (n m mBar : ℕ) :
    effectiveDomain (qcqpOpC n m mBar) =
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
        z.fst ∈ partialNonnegOrthant n n ∧ z.snd ∈ partialNonnegOrthant m mBar} := by
  rw [qcqpOpC_eq_convexNormalCone, effectiveDomain_convexNormalCone]
/-- Maximal monotonicity of `qcqpOpC n m mBar`. -/
theorem isMaximalMonotone_qcqpOpC (n m mBar : ℕ) : IsMaximalMonotone (qcqpOpC n m mBar) :=
  isMaximalMonotone_minimaxOpC
    (isMaximalMonotone_convexNormalCone (nonempty_partialNonnegOrthant n n)
      (isClosed_partialNonnegOrthant n n) (convex_partialNonnegOrthant n n))
    (isMaximalMonotone_convexNormalCone (nonempty_partialNonnegOrthant m mBar)
      (isClosed_partialNonnegOrthant m mBar) (convex_partialNonnegOrthant m mBar))
/-- Resolvent-projection linear growth for `qcqpOpC` with $\zeta = 1$ and $\tau \ge 0$. -/
theorem hasResolventProjGrowth_qcqpOpC (n m mBar : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasResolventProjGrowth (qcqpOpC n m mBar) 1 τ := by
  let S : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
    {z | z.fst ∈ partialNonnegOrthant n n ∧ z.snd ∈ partialNonnegOrthant m mBar}
  have hS_ne : S.Nonempty :=
    ⟨.toLp 2 (0, 0), zero_mem_partialNonnegOrthant n n, zero_mem_partialNonnegOrthant m mBar⟩
  rw [qcqpOpC_eq_convexNormalCone]
  exact hasResolventProjGrowth_convexNormalCone hS_ne
    (isClosed_prodLp_set (isClosed_partialNonnegOrthant n n)
      (isClosed_partialNonnegOrthant m mBar))
    (convex_prodLp_set (convex_partialNonnegOrthant n n) (convex_partialNonnegOrthant m mBar))
    le_rfl hτ
section QCQPStanding
variable {n m mBar : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ} {Q : Fin m → Matrix (Fin n) (Fin n) ℝ}
  (hQ₀ : Q₀.PosSemidef) (hQ : ∀ i : Fin m, (Q i).PosSemidef)
  (hQ_eq : ∀ i : Fin m, mBar ≤ i.val → Q i = 0)
include hQ₀ hQ hQ_eq
/-- Standing splitting assumptions for convex QCQP with $L_B \ge \|Q_0\|$ and $\tau > 0$. -/
theorem isAFBFStandingSplitting_qcqp [NeZero m] (b : EuclideanSpace ℝ (Fin n))
    (l : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) {LB τ : ℝ} (hLB_pos : 0 < LB)
    (hLB_ge : ‖Q₀.toEuclideanLin.toContinuousLinearMap‖ ≤ LB) (hτ_pos : 0 < τ) :
    IsAFBFStandingSplitting (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar) LB 1 τ 2 4 4
      (fun z ↦ 2 * (minimaxCaseBRho (fun i ↦ qcqpGrad (Q i) (l i))
        (fun i ↦ ‖(Q i).toEuclideanLin.toContinuousLinearMap‖) z.fst z.snd +
          ∑ i : Fin m, ‖qcqpGrad (Q i) (l i) z.fst‖ ^ 2))
      (fun _ ↦ (5 / 2 : ℝ) * ∑ i : Fin m, ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (fun _ ↦ 0) :=
  let Lg : Fin m → ℝ := fun i ↦ ‖(Q i).toEuclideanLin.toContinuousLinearMap‖
  have hg_lip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (Lg i) (qcqpFun (Q i) (l i) (r i))
      (qcqpGrad (Q i) (l i)) := fun i ↦ hasLipschitzGrad_qcqpFun (hQ i).isHermitian (l i) (r i)
  have hQ₀_lip := hasLipschitzGrad_qcqpFun hQ₀.isHermitian b 0
  have hmono_sum : IsSetMonotone (threeOpSum (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar)) :=
    isSetMonotone_threeOpSum_on_dom (S := {z | z.snd ∈ partialNonnegOrthant m mBar})
      (by rw [effectiveDomain_qcqpOpC]; exact fun _ hz ↦ hz.2)
      (fun _ _ hz₁ hz₂ ↦ inner_minimaxCaseBOpA_sub_nonneg
        (fun i _ ↦ convexOn_univ_qcqpFun (hQ i) (l i) (r i))
        (fun i hi ↦ ⟨l i, r i, fun x ↦ by simp [hQ_eq i hi]⟩)
        (fun i x ↦ (hg_lip i).hasFDerivAt x) hz₁ hz₂)
      (isMonotoneOperator_minimaxOpB (isMonotoneOperator_of_convexOn_hasFDerivAt
        (convexOn_univ_qcqpFun hQ₀ b 0) hQ₀_lip.hasFDerivAt) (fun _ _ ↦ by simp))
      (isMaximalMonotone_qcqpOpC n m mBar).isSetMonotone
  { dom_nonempty := by
      rw [effectiveDomain_qcqpOpC]
      exact ⟨.toLp 2 (0, 0), zero_mem_partialNonnegOrthant n n,
        zero_mem_partialNonnegOrthant m mBar⟩
    dom_closed := (effectiveDomain_qcqpOpC n m mBar).symm ▸ isClosed_prodLp_set
      (isClosed_partialNonnegOrthant n n) (isClosed_partialNonnegOrthant m mBar)
    dom_convex := (effectiveDomain_qcqpOpC n m mBar).symm ▸ convex_prodLp_set
      (convex_partialNonnegOrthant n n) (convex_partialNonnegOrthant m mBar)
    maximalMonotone_C := isMaximalMonotone_qcqpOpC n m mBar
    continuousOn_A := (continuous_minimaxCaseBOpA hg_lip).continuousOn
    pos_LB := hLB_pos
    lipschitz_B := fun z₁ _ z₂ _ ↦ by
      have hB := lipschitz_minimaxOpB (gradPsi1 := fun _ : EuclideanSpace ℝ (Fin m) ↦ 0)
        hQ₀_lip.nonneg le_rfl hQ₀_lip.lipschitz (fun _ _ ↦ by simp) z₁ z₂
      rw [max_eq_left hQ₀_lip.nonneg] at hB
      exact hB.trans (mul_le_mul_of_nonneg_right hLB_ge (norm_nonneg _))
    pos_ζ := zero_lt_one, pos_τ := hτ_pos
    resolvent_growth := hasResolventProjGrowth_qcqpOpC n m mBar hτ_pos.le
    pos_μ := by norm_num, μ_le_two := le_rfl, two_le_θ := by norm_num, two_le_β := by norm_num
    gen_lipschitz_A := isGeneralizedLipschitzOn_minimaxCaseBOpA hg_lip _ 4
    pseudoMonotone_sum := hmono_sum.isSetPseudoMonotone }
/-- Exact-$L_B$ specialization of `isAFBFStandingSplitting_qcqp` when $Q_0 \ne 0$. -/
theorem isAFBFStandingSplitting_qcqp_exact [NeZero m] (hQ₀_ne : Q₀ ≠ 0)
    (b : EuclideanSpace ℝ (Fin n)) (l : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    {τ : ℝ} (hτ_pos : 0 < τ) :
    IsAFBFStandingSplitting (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar)
      ‖Q₀.toEuclideanLin.toContinuousLinearMap‖ 1 τ 2 4 4
      (fun z ↦ 2 * (minimaxCaseBRho (fun i ↦ qcqpGrad (Q i) (l i))
        (fun i ↦ ‖(Q i).toEuclideanLin.toContinuousLinearMap‖) z.fst z.snd +
          ∑ i : Fin m, ‖qcqpGrad (Q i) (l i) z.fst‖ ^ 2))
      (fun _ ↦ (5 / 2 : ℝ) * ∑ i : Fin m, ‖(Q i).toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (fun _ ↦ 0) :=
  have hT_ne : Q₀.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ hQ₀_ne <|
    Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ by simpa using DFunLike.congr_fun h0 x)
  isAFBFStandingSplitting_qcqp hQ₀ hQ hQ_eq b l r (norm_pos_iff.mpr hT_ne) le_rfl hτ_pos
/-- KKT optimality for convex QCQP: every zero yields a primal-feasible global minimizer. -/
theorem isMinOn_qcqp_of_mem_zeroSet {b : EuclideanSpace ℝ (Fin n)} (c₀ : ℝ)
    {l : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {zBar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hzero : zBar ∈ zeroSet (threeOpSum (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC n m mBar))) :
    let F : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | (∀ j : Fin n, 0 ≤ x j) ∧
        (∀ i : Fin m, i.val < mBar → qcqpFun (Q i) (l i) (r i) x ≤ 0) ∧
        (∀ i : Fin m, mBar ≤ i.val → qcqpFun (Q i) (l i) (r i) x = 0)}
    zBar.fst ∈ F ∧ IsMinOn (fun x ↦ qcqpFun Q₀ b (-c₀) x) F zBar.fst := by
  intro F; rw [mem_zeroSet_threeOpSum_iff, mem_qcqpOpC_iff] at hzero
  obtain ⟨hx_nc, hy_nc⟩ := hzero
  obtain ⟨hx_nn, hx_in⟩ := VariationalAnalysis.mem_convexNormalCone_iff.mp hx_nc
  have hval : (-(qcqpOpA Q l r zBar + qcqpOpB Q₀ b zBar)).snd =
      WithLp.toLp 2 (fun i ↦ qcqpFun (Q i) (l i) (r i) zBar.fst) := by
    ext i; simp [WithLp.neg_snd, WithLp.add_snd]
  obtain ⟨hy_nn, hy_ineq, hy_eq⟩ :=
    mem_convexNormalCone_partialNonnegOrthant_iff.mp (hval ▸ hy_nc)
  refine ⟨⟨fun j ↦ hx_nn j (Fin.is_lt j), fun i hi ↦ (hy_ineq i hi).1, hy_eq⟩, fun x hx ↦ ?_⟩
  let gL := qcqpGrad Q₀ b zBar.fst + ∑ i : Fin m, zBar.snd i • qcqpGrad (Q i) (l i) zBar.fst
  have h0_tan := qcqpFun_tangent_le hQ₀ b (-c₀) zBar.fst x
  have hsum_tan : ∑ i : Fin m, zBar.snd i * ⟪qcqpGrad (Q i) (l i) zBar.fst, x - zBar.fst⟫_ℝ ≤
      ∑ i : Fin m, zBar.snd i *
        (qcqpFun (Q i) (l i) (r i) x - qcqpFun (Q i) (l i) (r i) zBar.fst) :=
    Finset.sum_le_sum fun i _ ↦ by
      by_cases hi : i.val < mBar
      · exact mul_le_mul_of_nonneg_left
          (by linarith [qcqpFun_tangent_le (hQ i) (l i) (r i) zBar.fst x]) (hy_nn i hi)
      · refine le_of_eq ?_; simp [hQ_eq i (Nat.le_of_not_lt hi), inner_sub_right, mul_sub]
  have hnx : 0 ≤ ⟪gL, x - zBar.fst⟫_ℝ := by
    have h1 := hx_in x (fun j _ ↦ hx.1 j)
    have hfst : (-(qcqpOpA Q l r zBar + qcqpOpB Q₀ b zBar)).fst = -gL := by
      simp [gL, WithLp.neg_fst, WithLp.add_fst]; abel
    rw [hfst, inner_neg_left] at h1; linarith
  have hgL_exp : ⟪gL, x - zBar.fst⟫_ℝ = ⟪qcqpGrad Q₀ b zBar.fst, x - zBar.fst⟫_ℝ +
      ∑ i : Fin m, zBar.snd i * ⟪qcqpGrad (Q i) (l i) zBar.fst, x - zBar.fst⟫_ℝ := by
    simp only [gL, inner_add_left, sum_inner, real_inner_smul_left]
  have hcomp0 : ∑ i : Fin m, zBar.snd i * qcqpFun (Q i) (l i) (r i) zBar.fst = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.val < mBar
      · rw [mul_comm]; exact (hy_ineq i hi).2
      · have h0 : qcqpFun (Q i) (l i) (r i) zBar.fst = 0 := hy_eq i (Nat.le_of_not_lt hi)
        rw [h0, mul_zero]
  have hfeas_le : ∑ i : Fin m, zBar.snd i * qcqpFun (Q i) (l i) (r i) x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by
      by_cases hi : i.val < mBar
      · exact mul_nonpos_of_nonneg_of_nonpos (hy_nn i hi) (hx.2.1 i hi)
      · rw [hx.2.2 i (Nat.le_of_not_lt hi), mul_zero]
  have hsum_diff : ∑ i : Fin m, zBar.snd i *
      (qcqpFun (Q i) (l i) (r i) x - qcqpFun (Q i) (l i) (r i) zBar.fst) ≤ 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  change qcqpFun Q₀ b (-c₀) zBar.fst ≤ qcqpFun Q₀ b (-c₀) x; linarith
end QCQPStanding
/-- Non-vacuity witness for `IsAFBFStandingSplitting` on convex QCQP ($n=m=2, \bar{m}=1$). -/
theorem exists_nontrivial_qcqp_isAFBFStandingSplitting :
    ∃ (Q₀ : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (l : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (r : Fin 2 → ℝ)
      (a bf cf : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ)
      (zBar x₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      Q₀ ≠ 0 ∧
      IsAFBFStandingSplitting (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC 2 2 1)
        ‖Q₀.toEuclideanLin.toContinuousLinearMap‖ 1 1 2 4 4 a bf cf ∧
      zBar ∈ zeroSet (threeOpSum (qcqpOpA Q l r) (qcqpOpB Q₀ b) (qcqpOpC 2 2 1)) ∧
      x₀ ∈ effectiveDomain (qcqpOpC 2 2 1) ∧ x₀ ≠ zBar := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![1, 0], 0]
  let l : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![0, 1]]
  let r : Fin 2 → ℝ := ![1 / 2, 1]
  let zBar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    .toLp 2 (.toLp 2 ![1, 1], .toLp 2 ![1, 1])
  have hQ_psd : ∀ i : Fin 2, (Q i).PosSemidef := fun i ↦ by
    fin_cases i
    · refine Matrix.posSemidef_diagonal_iff.mpr fun j ↦ ?_; fin_cases j <;> norm_num
    · exact Matrix.PosSemidef.zero
  refine ⟨Q₀, b, Q, l, r, _, _, _, zBar, 0, one_ne_zero,
    isAFBFStandingSplitting_qcqp_exact Matrix.PosSemidef.one hQ_psd
      (fun i hi ↦ by fin_cases i <;> [contradiction; rfl]) one_ne_zero b l r zero_lt_one,
    ?_, ?_, ?_⟩
  · rw [mem_zeroSet_threeOpSum_iff, mem_qcqpOpC_iff]
    have hA1 : (qcqpOpA Q l r zBar + qcqpOpB Q₀ b zBar).fst = 0 := by
      ext j; fin_cases j <;>
        simp [zBar, Q, l, Q₀, b, Fin.sum_univ_two, Matrix.mulVec_diagonal] <;> norm_num
    have hA2 : (qcqpOpA Q l r zBar + qcqpOpB Q₀ b zBar).snd = 0 := by
      ext i; fin_cases i <;>
        simp [zBar, Q, l, r, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, Matrix.mulVec_diagonal]
    refine ⟨?_, ?_⟩
    · rw [WithLp.neg_fst, hA1, neg_zero]
      exact VariationalAnalysis.zero_mem_convexNormalCone fun j _ ↦ by fin_cases j <;> simp [zBar]
    · rw [WithLp.neg_snd, hA2, neg_zero]
      exact VariationalAnalysis.zero_mem_convexNormalCone fun i hi ↦ by
        fin_cases i <;> [simp [zBar]; contradiction]
  · rw [effectiveDomain_qcqpOpC]
    exact ⟨zero_mem_partialNonnegOrthant 2 2, zero_mem_partialNonnegOrthant 2 1⟩
  · intro h
    have h0 := congr_arg
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦ z.fst 0) h
    simp [zBar] at h0

end ConvexQCQP
end Papers.arxiv_2503_01070
