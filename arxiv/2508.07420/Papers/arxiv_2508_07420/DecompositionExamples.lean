module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2508_07420.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remark 2.1, Canonical Splitting API, and Concrete Nonlinearities (`arXiv:2508.07420`, §§2.2, 5)

This module (re-exported by `Papers.arxiv_2508_07420.Decomposition`) formalizes the structural
dichotomy of Remark 2.1 (`rem:Aprop`) together with its canonical-splitting specialization and
non-convex-$b$ counterexample, the $C^2$ convexity criterion for Assumption `(B.1)`, the canonical
transition-splitting predicate `IsCanonicalSplitting`, and the regularity and counterexample
properties of three concrete diffusion nonlinearities (`pmeThreeHalvesPhi`, `pmeQuadPhi`, `toyPhi`)
from Javed, Mitra, and Pop (`arXiv:2508.07420v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.deriv_B_eq_deriv_Phi_mul_deriv_b`,
  `deriv_B_zero_pos_of_hasDerivWithinAt_pos`, `convexOn_B_near_zero_of_convexOn`,
  `pos_deriv_B_zero_or_convexOn_B_near_zero`: chain rule and right-neighborhood convexity dichotomy
  for splitting pairs.
* `Papers.arxiv_2508_07420.IsCanonicalSplitting`,
  `pos_deriv_B_zero_or_convexOn_B_near_zero_of_canonical`, `rem_2_1_nonconvex_b_counterexample`:
  canonical transition-point splitting API, automatic Remark 2.1 dichotomy for canonical splittings,
  and counterexample for general non-convex `(A.1b)` splittings when $\Phi'(0^+) = 0$.
* `Papers.arxiv_2508_07420.hasExtraRegularity_of_contDiff_convex`: $C^2$ convexity sufficient
  condition for `HasExtraRegularity`.
* `Papers.arxiv_2508_07420.pmeThreeHalvesPhi`,
  `not_lipschitzOnWith_deriv_of_eq_pmeThreeHalvesPhi`,
  `not_lipschitzWith_deriv_of_eq_pmeThreeHalvesPhi`: porous-medium nonlinearity
  $\Phi(u) = [u]_+^{3/2}$ and endpoint counterexample to unaugmented Lemma 2.4.
* `Papers.arxiv_2508_07420.pmeQuadPhi`, `toyPhi`, `paperToySmallB`, `paperToyCapB`: quadratic
  porous-medium and doubly-degenerate saturating model nonlinearities and explicit splittings.

## Source correspondence

* `main.tex:436-440` in `arXiv:2508.07420v1`: Remark 2.1 on positivity of
  $B'(0)$ versus local convexity of $B$ near $0^+$.
* `main.tex:455-484` in `arXiv:2508.07420v1`:
  Assumption `(B.1)`, canonical transition-point structure, and endpoint regularity of Lemma 2.4.
* `main.tex:1702-1709, 1810-1833` in `arXiv:2508.07420v1`:
  porous medium equation and doubly-degenerate saturating model nonlinearities.

## Formalization Notes

* In `arXiv:2508.07420v1`, Remark 2.1 (`main.tex:436-440`) concludes from
  `(A.1a)` and `(A.1b)` that when $\Phi'(0^+) = 0$, $B = \Phi \circ b$ is convex in a right
  neighborhood of $0$. Composition with an increasing convex $\Phi$ requires local convexity of $b$
  near $0^+$; this holds automatically for canonical splittings satisfying $b(s) = s$ on $[0, u^*]$
  (`pos_deriv_B_zero_or_convexOn_B_near_zero_of_canonical`), whereas general `(A.1b)` splittings can
  fail right-neighborhood convexity of $B$ (`rem_2_1_nonconvex_b_counterexample`).
* In `arXiv:2508.07420v1`, Lemma 2.4 (`main.tex:469-484`) requires
  additional endpoint regularity beyond `(A.1a)` and `(B.1)` to obtain global Lipschitz continuity
  of $B'$, as witnessed by $\Phi(u) = [u]_+^{3/2}$ (`pmeThreeHalvesPhi`,
  `not_lipschitzWith_deriv_of_eq_pmeThreeHalvesPhi`).
-/

public section

namespace Papers.arxiv_2508_07420

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Admissible-Interval Helpers, Remark 2.1, and Smooth Convexity Criterion -/

theorem isOpen_admissibleOpen (ω : EReal) : IsOpen (admissibleOpen ω) := by
  induction ω using EReal.rec with
  | bot => rw [show admissibleOpen ⊥ = ∅ by ext u; simp [not_lt_bot]]; exact isOpen_empty
  | coe r => rw [show admissibleOpen r = Ioo 0 r by ext u; simp]; exact isOpen_Ioo
  | top => rw [show admissibleOpen ⊤ = Ioi 0 by ext u; simp [EReal.coe_lt_top]]; exact isOpen_Ioi

private theorem convex_admissibleOpen (ω : EReal) : Convex ℝ (admissibleOpen ω) := by
  induction ω using EReal.rec with
  | bot => rw [show admissibleOpen ⊥ = ∅ by ext u; simp [not_lt_bot]]; exact convex_empty
  | coe r => rw [show admissibleOpen r = Ioo 0 r by ext u; simp]; exact convex_Ioo 0 r
  | top => rw [show admissibleOpen ⊤ = Ioi 0 by ext u; simp [EReal.coe_lt_top]]; exact convex_Ioi 0

private theorem eventually_lt_omega_of_lt {ω : EReal} {x : ℝ} (hx : (x : EReal) < ω) :
    ∀ᶠ y : ℝ in 𝓝 x, (y : EReal) < ω := by
  induction ω using EReal.rec with
  | bot => exact absurd hx not_lt_bot
  | coe r =>
    filter_upwards [Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hx)] with y hy
    exact EReal.coe_lt_coe_iff.mpr hy
  | top => exact Eventually.of_forall EReal.coe_lt_top

private theorem lipschitzOnWith_congr {K : ℝ≥0} {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) (h : ∀ x ∈ s, g x = f x) : LipschitzOnWith K g s := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
  intro x hx y hy; rw [h x hx, h y hy]; exact hf x hx y hy

private theorem locallyLipschitz_of_hasDerivAt_open {f f' : ℝ → ℝ} {U : Set ℝ}
    (hconv : Convex ℝ U) (hf' : ContinuousOn f' U) (hd : ∀ x ∈ U, HasDerivAt f (f' x) x)
    {K : Set ℝ} (hKU : K ⊆ U) (hK : IsCompact K) : ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, by rw [lipschitzOnWith_iff_dist_le_mul]; simp⟩
  · have hIcc : Icc (sInf K) (sSup K) ⊆ U :=
      hconv.ordConnected.out (hKU (hK.sInf_mem hKne)) (hKU (hK.sSup_mem hKne))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf'.mono hIcc)
    refine ⟨Real.toNNReal (max M 0), ((convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hd x (hIcc hx)).differentiableAt) fun x hx ↦ ?_).mono fun x hx ↦
        ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hd x (hIcc hx)).deriv,
      Real.coe_toNNReal _ (le_max_right M 0)]
    exact (hM x hx).trans (le_max_left M 0)

theorem IsDiffusionPhi.strictMonoOn_admissibleHalfOpen {ω : EReal} {Φ : ℝ → ℝ}
    (hΦ : IsDiffusionPhi ω Φ) : StrictMonoOn Φ (admissibleHalfOpen ω) := by
  intro u hu v hv huv; rw [mem_admissibleHalfOpen_iff] at hu hv
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · have hw_om : ((v / 2 : ℝ) : EReal) < ω :=
      (EReal.coe_lt_coe_iff.mpr (half_lt_self huv)).trans hv.2
    exact (hΦ.map_zero.trans_le (hΦ.nonneg_on (v / 2)
      (mem_admissibleHalfOpen_iff.mpr ⟨(half_pos huv).le, hw_om⟩))).trans_lt
      (hΦ.strictMonoOn (mem_admissibleOpen_iff.mpr ⟨half_pos huv, hw_om⟩)
        (mem_admissibleOpen_iff.mpr ⟨huv, hv.2⟩) (half_lt_self huv))
  · exact hΦ.strictMonoOn (mem_admissibleOpen_iff.mpr ⟨hu_pos, hu.2⟩)
      (mem_admissibleOpen_iff.mpr ⟨hu_pos.trans huv, hv.2⟩) huv

theorem IsDiffusionPhi.continuousOn_Icc {ω : EReal} {Φ : ℝ → ℝ} (hΦ : IsDiffusionPhi ω Φ)
    {c : ℝ} (hcω : (c : EReal) < ω) : ContinuousOn Φ (Icc 0 c) :=
  (hΦ.locallyLipschitz_on (Icc 0 c) (fun _ hu ↦ mem_admissibleHalfOpen_iff.mpr
    ⟨hu.1, (EReal.coe_le_coe_iff.mpr hu.2).trans_lt hcω⟩) isCompact_Icc).choose_spec.continuousOn

/-- Chain rule $B'(s) = \Phi'(b(s)) b'(s)$ for a splitting pair $(b, B)$ at $s > 0$ with
$b(s) < \omega$. -/
theorem deriv_B_eq_deriv_Phi_mul_deriv_b {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) {s : ℝ} (hs : 0 < s) (hb_lt : (b s : EReal) < ω)
    (hΦ : DifferentiableAt ℝ Φ (b s)) : deriv B s = deriv Φ (b s) * deriv b s := by
  have hev_eq : B =ᶠ[𝓝 s] Φ ∘ b := by
    filter_upwards [Ioi_mem_nhds hs, hsplit.contDiff_b.continuous.continuousAt.eventually
      (eventually_lt_omega_of_lt hb_lt)] with t ht hbt using hsplit.comp_eq_of_lt t ht.le hbt
  rw [hev_eq.deriv_eq]; exact deriv_comp s hΦ (hsplit.contDiff_b.differentiable one_ne_zero s)

/-- For any splitting pair $(b, B)$ of $\Phi$, if $\Phi$ has a positive right derivative
$\alpha > 0$ at $0$, then $B'(0) > 0$. -/
theorem deriv_B_zero_pos_of_hasDerivWithinAt_pos {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B)
    {α : ℝ} (hα_pos : 0 < α) (hα : HasDerivWithinAt Φ α (Ici 0) 0) : 0 < deriv B 0 := by
  by_contra hnot
  have hB0 : deriv B 0 = 0 := le_antisymm (not_lt.mp hnot) (hsplit.deriv_B_nonneg 0)
  have hb0 : deriv b 0 = 1 :=
    le_antisymm (hsplit.deriv_b_le_one 0) (by linarith [hsplit.deriv_sum_ge_one 0, hB0])
  have hdb : HasDerivWithinAt b 1 (Ici 0) 0 := by
    have hd := (hsplit.contDiff_b.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt
      (s := Ici 0)
    rwa [hb0] at hd
  have hmaps : MapsTo b (Ici 0) (Ici 0) := fun s hs ↦ by
    rw [mem_Ici, ← hsplit.b_zero]; exact hsplit.monotone_b hs
  have hα' : HasDerivWithinAt Φ α (Ici 0) (b 0) := by rwa [hsplit.b_zero]
  have hb0_lt : (b 0 : EReal) < ω := by
    rw [hsplit.b_zero]
    exact (mem_admissibleHalfOpen_iff.mp (zero_mem_admissibleHalfOpen hΦ.omega_cases)).2
  have hev_om := hsplit.contDiff_b.continuous.continuousAt.eventually
    (eventually_lt_omega_of_lt hb0_lt)
  have hev_eq : B =ᶠ[𝓝[≥] (0 : ℝ)] Φ ∘ b := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_om] with s hs hbt
      using hsplit.comp_eq_of_lt s hs hbt
  have hB_α : HasDerivWithinAt B (α * 1) (Ici 0) 0 :=
    (hα'.comp 0 hdb hmaps).congr_of_eventuallyEq hev_eq
      (by simp [hsplit.B_zero, hsplit.b_zero, hΦ.map_zero])
  have hB_0 : HasDerivWithinAt B 0 (Ici 0) 0 := by
    have hd := (hsplit.contDiff_B.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt
      (s := Ici 0)
    rwa [hB0] at hd
  linarith [(hB_α.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hB_0.derivWithin (uniqueDiffWithinAt_Ici 0))]

/-- For any splitting pair $(b, B)$ of $\Phi$, if both $\Phi$ and $b$ are convex on right
neighborhoods of $0$, then $B$ is convex on a right neighborhood of $0$. -/
theorem convexOn_B_near_zero_of_convexOn {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B)
    {δ : ℝ} (hδ : 0 < δ) (hsub : Ico (0 : ℝ) δ ⊆ admissibleHalfOpen ω)
    (hconv_Φ : ConvexOn ℝ (Ico 0 δ) Φ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hconv_b : ConvexOn ℝ (Ico 0 δ₁) b) : ∃ δ' > 0, ConvexOn ℝ (Ico (0 : ℝ) δ') B := by
  let δ' := min δ δ₁
  have hmaps : ∀ z ∈ Ico (0 : ℝ) δ', b z ∈ Ico (0 : ℝ) δ := fun z hz ↦ by
    have hbz_nn : 0 ≤ b z := by rw [← hsplit.b_zero]; exact hsplit.monotone_b hz.1
    have habs := hsplit.abs_b_le z
    rw [abs_of_nonneg hbz_nn, abs_of_nonneg hz.1] at habs
    exact ⟨hbz_nn, habs.trans_lt (hz.2.trans_le (min_le_left δ δ₁))⟩
  refine ⟨δ', lt_min hδ hδ₁, convex_Ico 0 δ', fun x hx y hy a c ha hc hac ↦ ?_⟩
  have hcomb_mem : a • x + c • y ∈ Ico (0 : ℝ) δ' := convex_Ico 0 δ' hx hy ha hc hac
  have hb_ineq := hconv_b.2 ⟨hx.1, hx.2.trans_le (min_le_right δ δ₁)⟩
    ⟨hy.1, hy.2.trans_le (min_le_right δ δ₁)⟩ ha hc hac
  have hmono := hΦ.strictMonoOn_admissibleHalfOpen.monotoneOn (hsub (hmaps _ hcomb_mem))
    (hsub (convex_Ico 0 δ (hmaps x hx) (hmaps y hy) ha hc hac)) hb_ineq
  rw [hsplit.comp_eq_of_lt _ hcomb_mem.1
      (mem_admissibleHalfOpen_iff.mp (hsub (hmaps _ hcomb_mem))).2,
    hsplit.comp_eq_of_lt _ hx.1 (mem_admissibleHalfOpen_iff.mp (hsub (hmaps x hx))).2,
    hsplit.comp_eq_of_lt _ hy.1 (mem_admissibleHalfOpen_iff.mp (hsub (hmaps y hy))).2]
  exact hmono.trans (hconv_Φ.2 (hmaps x hx) (hmaps y hy) ha hc hac)

/-- For a diffusion nonlinearity $\Phi$ and a splitting pair $(b, B)$ with $b$ convex on a right
neighborhood of $0$, either $B'(0) > 0$ or $B$ is convex on a right neighborhood of $0$. -/
theorem pos_deriv_B_zero_or_convexOn_B_near_zero {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hb_conv : ConvexOn ℝ (Ico 0 δ₁) b) :
    0 < deriv B 0 ∨ ∃ δ' > 0, ConvexOn ℝ (Ico (0 : ℝ) δ') B :=
  hΦ.zero_regularity.elim
    (fun ⟨_, hα_pos, hα⟩ ↦ Or.inl (deriv_B_zero_pos_of_hasDerivWithinAt_pos hΦ hsplit hα_pos hα))
    fun ⟨_, hδ, hsub, hconv⟩ ↦
      Or.inr (convexOn_B_near_zero_of_convexOn hΦ hsplit hδ hsub hconv hδ₁ hb_conv)

/-- Any convex function $\Phi \in C^2([0, \omega))$ attaining unit derivative $\Phi'(u^*) = 1$ at
$u^* \in (0, \omega)$ satisfies `HasExtraRegularity ω Φ uStar`. -/
theorem hasExtraRegularity_of_contDiff_convex {ω : EReal} {Φ : ℝ → ℝ} {uStar : ℝ}
    (hC2 : ContDiffOn ℝ 2 Φ (admissibleHalfOpen ω))
    (hconv : ConvexOn ℝ (admissibleHalfOpen ω) Φ)
    (huStar : uStar ∈ admissibleOpen ω) (hderiv : deriv Φ uStar = 1) :
    HasExtraRegularity ω Φ uStar := by
  have hC2_open := hC2.mono (admissibleOpen_subset_admissibleHalfOpen ω)
  have hdiff_at : ∀ x ∈ admissibleOpen ω, DifferentiableAt ℝ Φ x := fun x hx ↦
    (hC2_open.contDiffAt ((isOpen_admissibleOpen ω).mem_nhds hx)).differentiableAt (by norm_num)
  have hmono := (hconv.subset (admissibleOpen_subset_admissibleHalfOpen ω)
    (convex_admissibleOpen ω)).monotoneOn_deriv hdiff_at
  have hd1 : ContDiffOn ℝ 1 (deriv Φ) (admissibleOpen ω) :=
    hC2_open.deriv_of_isOpen (isOpen_admissibleOpen ω) (by norm_num)
  have hd2 : ContDiffOn ℝ 0 (deriv (deriv Φ)) (admissibleOpen ω) :=
    hd1.deriv_of_isOpen (isOpen_admissibleOpen ω) (by norm_num)
  refine
    { uStar_mem := huStar
      differentiableOn := hC2_open.differentiableOn (by norm_num)
      locallyLipschitz_deriv := fun K hK hK_comp ↦
        locallyLipschitz_of_hasDerivAt_open (convex_admissibleOpen ω) hd2.continuousOn
          (fun x hx ↦ ((hd1.contDiffAt ((isOpen_admissibleOpen ω).mem_nhds hx)).differentiableAt
            one_ne_zero).hasDerivAt) hK hK_comp
      deriv_le_one := fun u hu0 hu_lt ↦
        (hmono (mem_admissibleOpen_iff.mpr ⟨hu0, (EReal.coe_lt_coe_iff.mpr hu_lt).trans
          (mem_admissibleOpen_iff.mp huStar).2⟩) huStar hu_lt.le).trans_eq hderiv
      deriv_at_uStar := hderiv
      deriv_ge_one := fun u hu_gt hu_om ↦
        hderiv.symm.le.trans (hmono huStar (mem_admissibleOpen_iff.mpr
          ⟨(mem_admissibleOpen_iff.mp huStar).1.trans hu_gt, hu_om⟩) hu_gt.le) }

/-! ### Canonical Transition-Splitting API -/

/-- **Canonical transition-point splitting property**: $b(s) = s$ for $s \le u^*$ and
$B(s) = B(u^*) + s - u^*$ for $s \ge u^*$. -/
def IsCanonicalSplitting (uStar : ℝ) (b B : ℝ → ℝ) : Prop :=
  (∀ s ≤ uStar, b s = s) ∧ (∀ s ≥ uStar, B s = B uStar + s - uStar)

@[simp]
theorem isCanonicalSplitting_iff {uStar : ℝ} {b B : ℝ → ℝ} :
    IsCanonicalSplitting uStar b B ↔
      (∀ s ≤ uStar, b s = s) ∧ (∀ s ≥ uStar, B s = B uStar + s - uStar) := by
  unfold IsCanonicalSplitting; rfl

namespace IsCanonicalSplitting

theorem b_eq_of_le {uStar : ℝ} {b B : ℝ → ℝ} (h : IsCanonicalSplitting uStar b B)
    {s : ℝ} (hs : s ≤ uStar) : b s = s := h.1 s hs

theorem B_eq_of_ge {uStar : ℝ} {b B : ℝ → ℝ} (h : IsCanonicalSplitting uStar b B)
    {s : ℝ} (hs : uStar ≤ s) : B s = B uStar + s - uStar := h.2 s hs

theorem deriv_b_eq_one_of_le {uStar : ℝ} {b B : ℝ → ℝ} (h : IsCanonicalSplitting uStar b B)
    (hb : ContDiff ℝ 1 b) {s : ℝ} (hs : s ≤ uStar) : deriv b s = 1 := by
  have hlt : ∀ t < uStar, deriv b t = 1 := fun t ht ↦ by
    have hev : b =ᶠ[𝓝 t] id := by filter_upwards [Iio_mem_nhds ht] with r hr using h.1 r hr.le
    rw [hev.deriv_eq]; simp
  rcases lt_or_eq_of_le hs with hlt_s | rfl
  · exact hlt s hlt_s
  · exact tendsto_nhds_unique
      ((hb.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_const_nhds (f := 𝓝[<] s)).congr' (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun t (ht : t < s) ↦ (hlt t ht).symm)))

theorem deriv_B_eq_one_of_ge {uStar : ℝ} {b B : ℝ → ℝ} (h : IsCanonicalSplitting uStar b B)
    (hB : ContDiff ℝ 1 B) {s : ℝ} (hs : uStar ≤ s) : deriv B s = 1 := by
  have hgt : ∀ t > uStar, deriv B t = 1 := fun t ht ↦ by
    have hev : B =ᶠ[𝓝 t] fun r ↦ B uStar + r - uStar := by
      filter_upwards [Ioi_mem_nhds ht] with r hr using h.2 r hr.le
    rw [hev.deriv_eq]; exact (((hasDerivAt_id t).const_add (B uStar)).sub_const uStar).deriv
  rcases eq_or_lt_of_le hs with rfl | hgt_s
  · exact tendsto_nhds_unique
      ((hB.continuous_deriv le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_const_nhds (f := 𝓝[>] uStar)).congr' (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun t (ht : uStar < t) ↦ (hgt t ht).symm)))
  · exact hgt s hgt_s

theorem diffQuot_b_eq_one_of_le {uStar : ℝ} {b B : ℝ → ℝ} (h : IsCanonicalSplitting uStar b B)
    (hb : ContDiff ℝ 1 b) {s₁ s₂ : ℝ} (hs₁ : s₁ ≤ uStar) (hs₂ : s₂ ≤ uStar) :
    diffQuot b s₁ s₂ = 1 := by
  by_cases hEq : s₁ = s₂
  · subst hEq; rw [diffQuot_self]; exact h.deriv_b_eq_one_of_le hb hs₁
  · rw [diffQuot_of_ne b hEq, h.1 s₁ hs₁, h.1 s₂ hs₂, div_self (sub_ne_zero.mpr hEq)]

theorem diffQuot_B_eq_one_of_ge {uStar : ℝ} {b B : ℝ → ℝ} (h : IsCanonicalSplitting uStar b B)
    (hB : ContDiff ℝ 1 B) {s₁ s₂ : ℝ} (hs₁ : uStar ≤ s₁) (hs₂ : uStar ≤ s₂) :
    diffQuot B s₁ s₂ = 1 := by
  by_cases hEq : s₁ = s₂
  · subst hEq; rw [diffQuot_self]; exact h.deriv_B_eq_one_of_ge hB hs₁
  · rw [diffQuot_of_ne B hEq, h.2 s₁ hs₁, h.2 s₂ hs₂,
      show B uStar + s₁ - uStar - (B uStar + s₂ - uStar) = s₁ - s₂ by ring,
      div_self (sub_ne_zero.mpr hEq)]

end IsCanonicalSplitting

/-- For a diffusion nonlinearity $\Phi$ and a canonical splitting pair $(b, B)$ with positive
transition point $u^* > 0$, either $B'(0) > 0$ or $B$ is convex on a right neighborhood of $0$. -/
theorem pos_deriv_B_zero_or_convexOn_B_near_zero_of_canonical {ω : EReal} {Φ b B : ℝ → ℝ}
    {uStar : ℝ} (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B) (huStar : 0 < uStar)
    (hcanon : IsCanonicalSplitting uStar b B) :
    0 < deriv B 0 ∨ ∃ δ' > 0, ConvexOn ℝ (Ico (0 : ℝ) δ') B := by
  refine pos_deriv_B_zero_or_convexOn_B_near_zero hΦ hsplit huStar ⟨convex_Ico 0 uStar,
    fun x hx y hy a c ha hc hac ↦ ?_⟩
  have hcomb : a • x + c • y ∈ Ico (0 : ℝ) uStar := convex_Ico 0 uStar hx hy ha hc hac
  rw [hcanon.b_eq_of_le hcomb.2.le, hcanon.b_eq_of_le hx.2.le, hcanon.b_eq_of_le hy.2.le]

/-! ### Counterexample to Remark 2.1 (`rem:Aprop`) for Non-Convex $b$ -/

private noncomputable def remCounterPhi (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, max (0 : ℝ) (min (2 * t) 1)

private theorem hasDerivAt_remCounterPhi (u : ℝ) :
    HasDerivAt remCounterPhi (max 0 (min (2 * u) 1)) u :=
  ((continuous_const.max ((continuous_const.mul continuous_id).min
    continuous_const)).integral_hasStrictDerivAt 0 u).hasDerivAt

private theorem isDiffusionPhi_remCounterPhi : IsDiffusionPhi ⊤ remCounterPhi := by
  have hc : Continuous remCounterPhi :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_remCounterPhi u).continuousAt
  have hmono_all : Monotone remCounterPhi :=
    monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_remCounterPhi u).differentiableAt) fun u ↦ by
      rw [(hasDerivAt_remCounterPhi u).deriv]; exact le_max_left 0 _
  refine
    { omega_cases := Or.inr rfl
      nonneg_on := fun u hu ↦ by
        have h0 : remCounterPhi 0 = 0 := intervalIntegral.integral_same
        exact h0 ▸ hmono_all (mem_admissibleHalfOpen_iff.mp hu).1
      locallyLipschitz_on := fun _ _ hK ↦
        locallyLipschitz_of_hasDerivAt_open convex_univ
          (continuous_const.max ((continuous_const.mul continuous_id).min
            continuous_const)).continuousOn
          (fun u _ ↦ hasDerivAt_remCounterPhi u) (subset_univ _) hK
      ae_differentiable_on := Eventually.of_forall fun u ↦
        (hasDerivAt_remCounterPhi u).differentiableAt
      strictMonoOn := by
        have hsm := strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hc.continuousOn fun x hx ↦ by
          rw [interior_Ioi, mem_Ioi] at hx; rw [(hasDerivAt_remCounterPhi x).deriv]
          exact lt_max_of_lt_right (lt_min (by positivity) one_pos)
        exact fun _ hu _ hv huv ↦ hsm (mem_admissibleOpen_iff.mp hu).1
          (mem_admissibleOpen_iff.mp hv).1 huv
      map_zero := intervalIntegral.integral_same
      zero_regularity := Or.inr ⟨1, one_pos,
        fun u hu ↦ mem_admissibleHalfOpen_iff.mpr ⟨hu.1, EReal.coe_lt_top u⟩,
        MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) hc.continuousOn
          (fun x _ ↦ (hasDerivAt_remCounterPhi x).differentiableAt.differentiableWithinAt)
          fun x _ y _ hxy ↦ by
            rw [(hasDerivAt_remCounterPhi x).deriv, (hasDerivAt_remCounterPhi y).deriv]
            exact max_le_max_left 0 (min_le_min_right 1 (by linarith))⟩ }

private noncomputable def remCounterG (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 / 4 then 1 - t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 else 1

private theorem remCounterG_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    remCounterG t = 1 - t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 := by
  unfold remCounterG; exact ite_eq_left ⟨ht.1, ht.2⟩

private theorem remCounterG_of_not_mem {t : ℝ} (ht : ¬ (0 < t ∧ t < 1 / 4)) :
    remCounterG t = 1 := by
  unfold remCounterG; exact ite_eq_right ht

private theorem remCounterG_bounds (t : ℝ) :
    3 / 4 ≤ remCounterG t ∧ remCounterG t ≤ 1 ∧
      |remCounterG t - 1| ≤ |t| ∧ |remCounterG t - 1| ≤ |t - 1 / 4| := by
  unfold remCounterG
  split_ifs with ht
  · obtain ⟨ht1, ht2⟩ := ht
    have hsin0 : 0 ≤ Real.sin (1 / t ^ 2) ^ 2 := sq_nonneg _
    have hsin1 : Real.sin (1 / t ^ 2) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (1 / t ^ 2), sq_nonneg (Real.cos (1 / t ^ 2))]
    have h14 : 0 < 1 - 4 * t := by linarith
    have hprod_nn : 0 ≤ t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 := by positivity
    have hprod_le_t : t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 ≤ t :=
      (mul_le_of_le_one_right (by positivity) hsin1).trans (by nlinarith)
    have hprod_le_q : t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 ≤ 1 / 4 - t :=
      (mul_le_of_le_one_right (by positivity) hsin1).trans (by nlinarith)
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [show 1 - t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 - 1 =
          -(t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2) by ring,
        abs_neg, abs_of_nonneg hprod_nn, abs_of_pos ht1]
      exact hprod_le_t
    · rw [show 1 - t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2 - 1 =
          -(t * (1 - 4 * t) * Real.sin (1 / t ^ 2) ^ 2) by ring,
        abs_neg, abs_of_nonneg hprod_nn, abs_of_neg (by linarith : t - 1 / 4 < 0)]
      linarith
  · refine ⟨by norm_num, le_rfl, ?_, ?_⟩ <;> simp

private theorem continuous_remCounterG : Continuous remCounterG := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact (continuousAt_const (y := (1 : ℝ))).congr (by
      filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
      exact (remCounterG_of_not_mem fun h ↦ hx.not_gt h.1).symm)
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    have hb := (remCounterG_bounds x).2.2.1
    rw [remCounterG_of_not_mem (t := 0) (fun h ↦ h.1.false), Real.dist_eq]
    exact hb.trans_lt (by simpa [Real.dist_eq] using hx)
  · rcases lt_trichotomy t (1 / 4) with hlt4 | rfl | hgt4
    · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x * (1 - 4 * x) * Real.sin (1 / x ^ 2) ^ 2) t :=
        continuousAt_const.sub (((continuousAt_id.mul
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).mul
          ((Real.continuous_sin.continuousAt.comp
            (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hgt.ne'))).pow 2)))
      exact hc.congr (by
        filter_upwards [Ioo_mem_nhds hgt hlt4] with x hx using (remCounterG_of_mem_Ioo hx).symm)
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε, hε, fun x hx ↦ ?_⟩
      have hb := (remCounterG_bounds x).2.2.2
      rw [remCounterG_of_not_mem (t := 1 / 4) (fun h ↦ h.2.ne rfl), Real.dist_eq]
      exact hb.trans_lt (by rwa [Real.dist_eq] at hx)
    · exact (continuousAt_const (y := (1 : ℝ))).congr (by
        filter_upwards [Ioi_mem_nhds hgt4] with x (hx : 1 / 4 < x)
        exact (remCounterG_of_not_mem fun h ↦ hx.not_gt h.2).symm)

private noncomputable def remCounterSmallB (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, remCounterG t

private theorem hasDerivAt_remCounterSmallB (s : ℝ) :
    HasDerivAt remCounterSmallB (remCounterG s) s :=
  (continuous_remCounterG.integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem remCounterSmallB_bounds :
    remCounterSmallB 0 = 0 ∧
      (∀ s ≥ 0, (3 / 4 : ℝ) * s ≤ remCounterSmallB s ∧ remCounterSmallB s ≤ s) ∧
      ∀ x y, x ≤ y → remCounterSmallB y - remCounterSmallB x ≤ y - x := by
  have h0 : remCounterSmallB 0 = 0 := intervalIntegral.integral_same
  have hd_lin : ∀ s, HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) * x) (3 / 4) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul (3 / 4 : ℝ)
  have hd_low : ∀ s, HasDerivAt (fun x ↦ remCounterSmallB x - (3 / 4 : ℝ) * x)
      (remCounterG s - 3 / 4) s :=
    fun s ↦ (hasDerivAt_remCounterSmallB s).sub (hd_lin s)
  have hm_low := monotone_of_deriv_nonneg (fun s ↦ (hd_low s).differentiableAt) fun s ↦ by
    rw [(hd_low s).deriv]; linarith [(remCounterG_bounds s).1]
  have hd_up : ∀ s, HasDerivAt (fun x ↦ x - remCounterSmallB x) (1 - remCounterG s) s :=
    fun s ↦ (hasDerivAt_id s).sub (hasDerivAt_remCounterSmallB s)
  have hm_up := monotone_of_deriv_nonneg (fun s ↦ (hd_up s).differentiableAt) fun s ↦ by
    rw [(hd_up s).deriv]; linarith [(remCounterG_bounds s).2.1]
  refine ⟨h0, fun s hs ↦ ⟨?_, ?_⟩, fun x y hxy ↦ ?_⟩
  · have h := hm_low hs; dsimp only at h; linarith
  · have h := hm_up hs; dsimp only at h; linarith
  · have h := hm_up hxy; dsimp only at h; linarith

private noncomputable def remCounterCapB (s : ℝ) : ℝ :=
  if s < 0 then (1 / 2 : ℝ) * (s - Real.arctan s) else remCounterPhi (remCounterSmallB s)

private noncomputable def remCounterCapBDeriv (s : ℝ) : ℝ :=
  if s < 0 then s ^ 2 / (2 * (1 + s ^ 2))
  else max 0 (min (2 * remCounterSmallB s) 1) * remCounterG s

private theorem hasDerivAt_remCounterCapB (s : ℝ) :
    HasDerivAt remCounterCapB (remCounterCapBDeriv s) s := by
  have hd_neg : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r - Real.arctan r))
      (x ^ 2 / (2 * (1 + x ^ 2))) x := fun x ↦ by
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    have hd := ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).const_mul (1 / 2 : ℝ)
    exact (show (1 / 2 : ℝ) * (1 - 1 / (1 + x ^ 2)) = x ^ 2 / (2 * (1 + x ^ 2)) by
      field_simp; ring) ▸ hd
  have hd_pos : ∀ x : ℝ, HasDerivAt (fun r ↦ remCounterPhi (remCounterSmallB r))
      (max 0 (min (2 * remCounterSmallB x) 1) * remCounterG x) x :=
    fun x ↦ (hasDerivAt_remCounterPhi (remCounterSmallB x)).comp x (hasDerivAt_remCounterSmallB x)
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : remCounterCapB =ᶠ[𝓝 s] fun r ↦ (1 / 2 : ℝ) * (r - Real.arctan r) := by
      filter_upwards [Iio_mem_nhds hlt] with r (hr : r < 0)
      unfold remCounterCapB; exact ite_eq_left hr
    simpa [remCounterCapBDeriv, hlt] using (hd_neg s).congr_of_eventuallyEq hev
  · have hb0 : remCounterSmallB 0 = 0 := remCounterSmallB_bounds.1
    have hphi0 : remCounterPhi 0 = 0 := intervalIntegral.integral_same
    have hB0 : remCounterCapB 0 = 0 := by
      unfold remCounterCapB; rw [ite_eq_right (lt_irrefl 0), hb0, hphi0]
    have hd0 : remCounterCapBDeriv 0 = 0 := by simp [remCounterCapBDeriv, hb0]
    rw [hd0]
    have hL : HasDerivWithinAt remCounterCapB 0 (Iic 0) 0 := by
      have h := (hd_neg 0).hasDerivWithinAt (s := Iic 0)
      rw [show (0 : ℝ) ^ 2 / (2 * (1 + (0 : ℝ) ^ 2)) = 0 by norm_num] at h
      exact h.congr (fun x hx ↦ (lt_or_eq_of_le hx).elim
        (fun hlt ↦ by unfold remCounterCapB; exact ite_eq_left hlt)
        fun hEq ↦ by simp [hEq, hB0]) (by simp [hB0])
    have hR : HasDerivWithinAt remCounterCapB 0 (Ici 0) 0 := by
      have h := (hd_pos 0).hasDerivWithinAt (s := Ici 0)
      rw [hb0, show max (0 : ℝ) (min (2 * 0) 1) * remCounterG 0 = 0 by simp] at h
      exact h.congr
        (fun x (hx : 0 ≤ x) ↦ by unfold remCounterCapB; exact ite_eq_right (not_lt.mpr hx))
        (by unfold remCounterCapB; exact ite_eq_right (lt_irrefl 0))
    have hu := hL.union hR; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · have hev : remCounterCapB =ᶠ[𝓝 s] fun r ↦ remCounterPhi (remCounterSmallB r) := by
      filter_upwards [Ioi_mem_nhds hgt] with r (hr : 0 < r)
      unfold remCounterCapB; exact ite_eq_right (not_lt.mpr hr.le)
    simpa [remCounterCapBDeriv, not_lt.mpr hgt.le] using (hd_pos s).congr_of_eventuallyEq hev

private theorem isSplittingPair_remCounter :
    IsSplittingPair ⊤ remCounterPhi remCounterSmallB remCounterCapB := by
  obtain ⟨hb0, hb_bounds, _⟩ := remCounterSmallB_bounds
  have hCb : ContDiff ℝ 1 remCounterSmallB := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_remCounterSmallB s).differentiableAt,
      by rw [show deriv remCounterSmallB = remCounterG from
        funext fun s ↦ (hasDerivAt_remCounterSmallB s).deriv]; exact continuous_remCounterG⟩
  have hcont_dB : Continuous remCounterCapBDeriv := by
    have hcL : Continuous (fun s : ℝ ↦ s ^ 2 / (2 * (1 + s ^ 2))) :=
      (continuous_pow 2).div (continuous_const.mul (continuous_const.add (continuous_pow 2)))
        fun s ↦ by positivity
    have hcR : Continuous (fun s : ℝ ↦ max 0 (min (2 * remCounterSmallB s) 1) * remCounterG s) :=
      (continuous_const.max ((continuous_const.mul hCb.continuous).min continuous_const)).mul
        continuous_remCounterG
    rw [continuous_iff_continuousAt]; intro s
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · exact hcL.continuousAt.congr (by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
        unfold remCounterCapBDeriv; exact (ite_eq_left hx).symm)
    · have hwL : ContinuousWithinAt remCounterCapBDeriv (Iic 0) 0 :=
        hcL.continuousWithinAt.congr (fun x hx ↦ (lt_or_eq_of_le hx).elim
          (fun h ↦ by unfold remCounterCapBDeriv; exact ite_eq_left h)
          fun h ↦ by simp [h, remCounterCapBDeriv, hb0]) (by simp [remCounterCapBDeriv, hb0])
      have hwR : ContinuousWithinAt remCounterCapBDeriv (Ici 0) 0 :=
        hcR.continuousWithinAt.congr
          (fun x (hx : 0 ≤ x) ↦ by unfold remCounterCapBDeriv; exact ite_eq_right (not_lt.mpr hx))
          (by unfold remCounterCapBDeriv; exact ite_eq_right (lt_irrefl 0))
      have hu := hwL.union hwR; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
    · exact hcR.continuousAt.congr (by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x)
        unfold remCounterCapBDeriv; exact (ite_eq_right (not_lt.mpr hx.le)).symm)
  have hCB : ContDiff ℝ 1 remCounterCapB := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_remCounterCapB s).differentiableAt,
      by rwa [show deriv remCounterCapB = remCounterCapBDeriv from
        funext fun s ↦ (hasDerivAt_remCounterCapB s).deriv]⟩
  have hB'_bounds : ∀ s, 0 ≤ deriv remCounterCapB s ∧ deriv remCounterCapB s ≤ 1 := fun s ↦ by
    rw [(hasDerivAt_remCounterCapB s).deriv]; unfold remCounterCapBDeriv
    split_ifs with hs
    · refine ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩
    · have hg := remCounterG_bounds s
      exact ⟨mul_nonneg (le_max_left 0 _) (by linarith [hg.1]),
        (mul_le_of_le_one_right (le_max_left 0 _) hg.2.1).trans
          (max_le zero_le_one (min_le_right _ _))⟩
  refine
    { contDiff_b := hCb
      contDiff_B := hCB
      b_zero := hb0
      B_zero := by
        unfold remCounterCapB; rw [ite_eq_right (lt_irrefl 0), hb0]
        exact intervalIntegral.integral_same
      deriv_b_nonneg := fun s ↦ by
        rw [(hasDerivAt_remCounterSmallB s).deriv]; linarith [(remCounterG_bounds s).1]
      deriv_b_le_one := fun s ↦ by
        rw [(hasDerivAt_remCounterSmallB s).deriv]; exact (remCounterG_bounds s).2.1
      deriv_B_nonneg := fun s ↦ (hB'_bounds s).1
      deriv_B_le_one := fun s ↦ (hB'_bounds s).2
      deriv_sum_ge_one := fun s ↦ by
        by_cases hmid : 0 < s ∧ s < 1 / 4
        · have hbs := hb_bounds s hmid.1.le
          have hg := remCounterG_bounds s
          have h1m : 1 - s ≤ remCounterG s := by
            have habs := hg.2.2.1; rw [abs_of_pos hmid.1, abs_le] at habs; linarith [habs.1]
          rw [(hasDerivAt_remCounterSmallB s).deriv, (hasDerivAt_remCounterCapB s).deriv]
          simp only [remCounterCapBDeriv, not_lt.mpr hmid.1.le, ↓reduceIte,
            min_eq_left (by linarith [hbs.2, hmid.2] : 2 * remCounterSmallB s ≤ 1),
            max_eq_right (by linarith [hbs.1, hmid.1] : 0 ≤ 2 * remCounterSmallB s)]
          nlinarith [hbs.1, hg.1]
        · rw [(hasDerivAt_remCounterSmallB s).deriv, remCounterG_of_not_mem hmid]
          linarith [(hB'_bounds s).1]
      b_le_omega := fun _ _ ↦ le_top
      comp_eq_of_lt := fun s hs _ ↦ by unfold remCounterCapB; exact ite_eq_right (not_lt.mpr hs)
      ge_of_eq_omega := fun _ _ hEq ↦ absurd hEq (EReal.coe_ne_top _) }

/-- Existence of an admissible diffusion nonlinearity $\Phi$ and a non-canonical splitting pair
$(b, B)$ with $B'(0) = 0$ such that $B$ fails to be convex on $[0, \delta')$ for every
$\delta' > 0$. -/
theorem rem_2_1_nonconvex_b_counterexample :
    ∃ (Φ b B : ℝ → ℝ), IsDiffusionPhi ⊤ Φ ∧ IsSplittingPair ⊤ Φ b B ∧
      deriv B 0 = 0 ∧ ¬ (∃ δ' > 0, ConvexOn ℝ (Ico (0 : ℝ) δ') B) := by
  refine ⟨remCounterPhi, remCounterSmallB, remCounterCapB, isDiffusionPhi_remCounterPhi,
    isSplittingPair_remCounter, ?_, ?_⟩
  · rw [(hasDerivAt_remCounterCapB 0).deriv]; simp [remCounterCapBDeriv, remCounterSmallB_bounds.1]
  · rintro ⟨δ', hδ', hconv⟩
    have hmono := hconv.monotoneOn_deriv fun x _ ↦
      (hasDerivAt_remCounterCapB x).differentiableAt
    let η := min δ' (min (1 / 8 : ℝ) (3 / (4 * Real.pi)))
    have hη_pos : 0 < η := lt_min hδ' (lt_min (by positivity) (div_pos (by positivity)
      (mul_pos (by positivity) Real.pi_pos)))
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 / η ^ 2) / Real.pi)
    let C := Real.pi / 2 + ((2 * k : ℕ) : ℝ) * Real.pi
    let A := ((2 * k + 1 : ℕ) : ℝ) * Real.pi
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hCA : C < A := by dsimp [C, A]; push_cast; linarith [Real.pi_pos]
    have hA_pos : 0 < A := hC_pos.trans hCA
    have hk_lt_C : 1 / η ^ 2 < C := by
      have hk' : 1 / η ^ 2 < (k : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hk
      refine hk'.trans_le ?_
      dsimp [C]; push_cast
      nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    let x := 1 / Real.sqrt A
    let y := 1 / Real.sqrt C
    have hx_pos : 0 < x := div_pos one_pos (Real.sqrt_pos.mpr hA_pos)
    have hy_pos : 0 < y := div_pos one_pos (Real.sqrt_pos.mpr hC_pos)
    have hxy : x < y := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hC_pos)
      (Real.sqrt_lt_sqrt hC_pos.le hCA)
    have hy_lt_η : y < η := by
      have hsq : 1 / η < Real.sqrt C := by
        rw [← Real.sqrt_sq (div_pos one_pos hη_pos).le, div_pow, one_pow]
        exact Real.sqrt_lt_sqrt (by positivity) hk_lt_C
      have h1 : 1 < Real.sqrt C * η := (div_lt_iff₀ hη_pos).mp hsq
      exact (div_lt_iff₀ (Real.sqrt_pos.mpr hC_pos)).mpr (by linarith)
    have hy_δ : y < δ' := hy_lt_η.trans_le (min_le_left _ _)
    have hy_8 : y < 1 / 8 := hy_lt_η.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy_pi : y < 3 / (4 * Real.pi) :=
      hy_lt_η.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hx2 : x ^ 2 = 1 / A := by dsimp [x]; rw [div_pow, one_pow, Real.sq_sqrt hA_pos.le]
    have hy2 : y ^ 2 = 1 / C := by dsimp [y]; rw [div_pow, one_pow, Real.sq_sqrt hC_pos.le]
    have hgx : remCounterG x = 1 := by
      have hsin0 : Real.sin (1 / x ^ 2) = 0 := by
        rw [hx2, one_div_one_div]
        simpa [A] using Real.sin_add_nat_mul_pi 0 (2 * k + 1)
      rw [remCounterG_of_mem_Ioo ⟨hx_pos, by linarith⟩, hsin0]; ring
    have hgy : remCounterG y = 1 - y * (1 - 4 * y) := by
      have hsin1 : Real.sin (1 / y ^ 2) ^ 2 = 1 := by
        rw [hy2, one_div_one_div, show C = Real.pi / 2 + ((2 * k : ℕ) : ℝ) * Real.pi from rfl,
          Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, ← pow_mul,
          mul_comm (2 * k) 2, pow_mul]
        norm_num
      rw [remCounterG_of_mem_Ioo ⟨hy_pos, by linarith⟩, hsin1]; ring
    obtain ⟨_, hb_bounds, hb_lip⟩ := remCounterSmallB_bounds
    have hbx := hb_bounds x hx_pos.le
    have hby := hb_bounds y hy_pos.le
    have hdBx : deriv remCounterCapB x = 2 * remCounterSmallB x := by
      rw [(hasDerivAt_remCounterCapB x).deriv]
      simp [remCounterCapBDeriv, not_lt.mpr hx_pos.le, hgx,
        min_eq_left (by linarith [hbx.2] : 2 * remCounterSmallB x ≤ 1),
        max_eq_right (by linarith [hbx.1] : 0 ≤ 2 * remCounterSmallB x)]
    have hdBy : deriv remCounterCapB y = 2 * remCounterSmallB y * (1 - y * (1 - 4 * y)) := by
      rw [(hasDerivAt_remCounterCapB y).deriv]
      simp [remCounterCapBDeriv, not_lt.mpr hy_pos.le, hgy,
        min_eq_left (by linarith [hby.2] : 2 * remCounterSmallB y ≤ 1),
        max_eq_right (by linarith [hby.1] : 0 ≤ 2 * remCounterSmallB y)]
    have hdiff_sq : (y - x) * (y + x) = x ^ 2 * y ^ 2 * (Real.pi / 2) := by
      have hAC : A - C = Real.pi / 2 := by dsimp [A, C]; push_cast; ring
      rw [show (y - x) * (y + x) = y ^ 2 - x ^ 2 by ring, hx2, hy2, ← hAC]
      have hneA := hA_pos.ne'; have hneC := hC_pos.ne'; field_simp
    have hyx_lt : y - x < (Real.pi / 2) * y ^ 3 := by
      have h1 : (y - x) * y < (y - x) * (y + x) :=
        mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hxy)
      have h2 : x ^ 2 * y ^ 2 * (Real.pi / 2) < y ^ 2 * y ^ 2 * (Real.pi / 2) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ hxy hx_pos.le two_ne_zero) (sq_pos_of_pos hy_pos))
          (half_pos Real.pi_pos)
      have h3 : (y - x) * y < ((Real.pi / 2) * y ^ 3) * y := by
        linarith [h1, hdiff_sq, h2, show y ^ 2 * y ^ 2 * (Real.pi / 2) =
          ((Real.pi / 2) * y ^ 3) * y by ring]
      exact lt_of_mul_lt_mul_right h3 hy_pos.le
    have hpi_y : (Real.pi / 2) * y < 3 / 8 := by
      have hmul := mul_lt_mul_of_pos_left hy_pi (half_pos Real.pi_pos)
      have hpi_ne := Real.pi_pos.ne'
      exact hmul.trans_eq (by field_simp; ring)
    have hstep1 : (Real.pi / 2) * y ^ 3 < (3 / 8 : ℝ) * y ^ 2 := by
      rw [show (Real.pi / 2) * y ^ 3 = ((Real.pi / 2) * y) * y ^ 2 by ring]
      exact mul_lt_mul_of_pos_right hpi_y (sq_pos_of_pos hy_pos)
    have hstep2 : (3 / 8 : ℝ) * y ^ 2 ≤ remCounterSmallB y * (y * (1 - 4 * y)) := by
      have hhalf : 1 / 2 ≤ 1 - 4 * y := by linarith
      have hm1 : (3 / 4 : ℝ) * y * (y * (1 / 2)) ≤ remCounterSmallB y * (y * (1 - 4 * y)) :=
        mul_le_mul hby.1 (mul_le_mul_of_nonneg_left hhalf hy_pos.le) (by positivity)
          (by linarith [hby.1])
      linarith [show (3 / 4 : ℝ) * y * (y * (1 / 2)) = (3 / 8 : ℝ) * y ^ 2 by ring]
    have hle_mono := hmono ⟨hx_pos.le, hxy.trans hy_δ⟩ ⟨hy_pos.le, hy_δ⟩ hxy.le
    rw [hdBx, hdBy] at hle_mono
    linarith [hb_lip x y hxy.le, hyx_lt, hstep1, hstep2]

/-! ### 1. Porous-Medium Counterexample $\Phi(u) = [u]_+^{3/2}$ to Unrepaired Lemma 2.4 -/

private theorem hasDerivAt_zero_of_Iic_Ici {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hneg : ∀ x < 0, f x = 0) {g : ℝ → ℝ} (hpos : ∀ x ≥ 0, f x = g x)
    (hdg : HasDerivAt g 0 0) : HasDerivAt f 0 0 := by
  have h1 : HasDerivWithinAt f 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hf0) (hneg x)) hf0
  have h2 : HasDerivWithinAt f 0 (Ici 0) 0 :=
    hdg.hasDerivWithinAt.congr (fun x (hx : 0 ≤ x) ↦ hpos x hx) (hpos 0 le_rfl)
  have hu := h1.union h2; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- Porous-medium nonlinearity $\Phi(u) = [u]_+^{3/2}$ with exponent $m = 3 / 2 > 1$. -/
noncomputable def pmeThreeHalvesPhi (u : ℝ) : ℝ :=
  if 0 ≤ u then u ^ ((3 : ℝ) / 2) else 0

theorem pmeThreeHalvesPhi_def (u : ℝ) :
    pmeThreeHalvesPhi u = if 0 ≤ u then u ^ ((3 : ℝ) / 2) else 0 := by
  unfold pmeThreeHalvesPhi; rfl

@[simp]
theorem pmeThreeHalvesPhi_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    pmeThreeHalvesPhi u = u ^ ((3 : ℝ) / 2) := by
  rw [pmeThreeHalvesPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

theorem pmeThreeHalvesPhi_of_neg {u : ℝ} (hu : u < 0) : pmeThreeHalvesPhi u = 0 := by
  rw [pmeThreeHalvesPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]

private theorem hasDerivAt_pmeThreeHalvesPhi (u : ℝ) :
    HasDerivAt pmeThreeHalvesPhi ((3 / 2 : ℝ) * Real.sqrt u) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : pmeThreeHalvesPhi =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy using pmeThreeHalvesPhi_of_neg hy
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [Real.sqrt_zero, mul_zero]
    have hd0 := Real.hasDerivAt_rpow_const (x := 0) (p := (3 : ℝ) / 2) (Or.inr (by norm_num))
    rw [show (3 : ℝ) / 2 * (0 : ℝ) ^ ((3 : ℝ) / 2 - 1) = 0 by norm_num] at hd0
    exact hasDerivAt_zero_of_Iic_Ici (by simp) (fun _ ↦ pmeThreeHalvesPhi_of_neg)
      (fun _ ↦ pmeThreeHalvesPhi_of_nonneg) hd0
  · have hev : pmeThreeHalvesPhi =ᶠ[𝓝 u] fun y ↦ y ^ ((3 : ℝ) / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy using pmeThreeHalvesPhi_of_nonneg hy.le
    have hrpow := Real.hasDerivAt_rpow_const (x := u) (p := (3 : ℝ) / 2) (Or.inl hgt.ne')
    have hexp : (3 : ℝ) / 2 * u ^ ((3 : ℝ) / 2 - 1) = (3 / 2 : ℝ) * Real.sqrt u := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact hexp ▸ hrpow.congr_of_eventuallyEq hev

theorem deriv_pmeThreeHalvesPhi (u : ℝ) :
    deriv pmeThreeHalvesPhi u = (3 / 2 : ℝ) * Real.sqrt u := (hasDerivAt_pmeThreeHalvesPhi u).deriv

/-- The porous-medium nonlinearity $\Phi(u) = [u]_+^{3/2}$ satisfies
`IsDiffusionPhi ⊤ pmeThreeHalvesPhi`. -/
theorem isDiffusionPhi_pmeThreeHalvesPhi : IsDiffusionPhi ⊤ pmeThreeHalvesPhi := by
  have hc : Continuous pmeThreeHalvesPhi :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pmeThreeHalvesPhi u).continuousAt
  refine
    { omega_cases := Or.inr rfl
      nonneg_on := fun u hu ↦ by
        rw [mem_admissibleHalfOpen_iff] at hu
        rw [pmeThreeHalvesPhi_of_nonneg hu.1]; exact Real.rpow_nonneg hu.1 _
      locallyLipschitz_on := fun _ _ hK ↦
        locallyLipschitz_of_hasDerivAt_open convex_univ
          (continuous_const.mul Real.continuous_sqrt).continuousOn
          (fun u _ ↦ hasDerivAt_pmeThreeHalvesPhi u) (subset_univ _) hK
      ae_differentiable_on := Eventually.of_forall fun u ↦
        (hasDerivAt_pmeThreeHalvesPhi u).differentiableAt
      strictMonoOn := by
        have hsm := strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hc.continuousOn fun x hx ↦ by
          rw [interior_Ioi, mem_Ioi] at hx; rw [deriv_pmeThreeHalvesPhi]
          exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hx)
        exact fun _ hu _ hv huv ↦ hsm (mem_admissibleOpen_iff.mp hu).1
          (mem_admissibleOpen_iff.mp hv).1 huv
      map_zero := by simp
      zero_regularity := Or.inr ⟨1, one_pos,
        fun u hu ↦ mem_admissibleHalfOpen_iff.mpr ⟨hu.1, EReal.coe_lt_top u⟩,
        MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) hc.continuousOn
          (fun x _ ↦ (hasDerivAt_pmeThreeHalvesPhi x).differentiableAt.differentiableWithinAt)
          fun _ _ _ _ hxy ↦ by
            rw [deriv_pmeThreeHalvesPhi, deriv_pmeThreeHalvesPhi]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (by norm_num)⟩ }

/-- The porous-medium nonlinearity $\Phi(u) = [u]_+^{3/2}$ satisfies
`HasExtraRegularity ⊤ pmeThreeHalvesPhi (4 / 9)`. -/
theorem hasExtraRegularity_pmeThreeHalvesPhi :
    HasExtraRegularity ⊤ pmeThreeHalvesPhi (4 / 9 : ℝ) := by
  have h49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  refine
    { uStar_mem := mem_admissibleOpen_iff.mpr ⟨by positivity, EReal.coe_lt_top _⟩
      differentiableOn := fun u _ ↦
        (hasDerivAt_pmeThreeHalvesPhi u).differentiableAt.differentiableWithinAt
      locallyLipschitz_deriv := fun K hK hK_comp ↦ by
        rw [show deriv pmeThreeHalvesPhi = fun x ↦ (3 / 2 : ℝ) * Real.sqrt x from
          funext deriv_pmeThreeHalvesPhi]
        exact locallyLipschitz_of_hasDerivAt_open (convex_Ioi 0)
          (continuousOn_const.mul (continuousOn_const.div
            (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun x (hx : 0 < x) ↦
              mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne'))
          (fun x (hx : 0 < x) ↦ (Real.hasDerivAt_sqrt hx.ne').const_mul (3 / 2 : ℝ))
          (fun x hx ↦ (mem_admissibleOpen_iff.mp (hK hx)).1) hK_comp
      deriv_le_one := fun u _ hult ↦ by
        rw [deriv_pmeThreeHalvesPhi]; linarith [Real.sqrt_le_sqrt hult.le]
      deriv_at_uStar := by rw [deriv_pmeThreeHalvesPhi, h49]; norm_num
      deriv_ge_one := fun u hugt _ ↦ by
        rw [deriv_pmeThreeHalvesPhi]; linarith [Real.sqrt_le_sqrt hugt.le] }

/-- Any function $B : \mathbb{R} \to \mathbb{R}$ agreeing with $\Phi(u) = [u]_+^{3/2}$ on
$[0, 4 / 9]$ fails to have a Lipschitz derivative on $(0, 4 / 9)$. -/
theorem not_lipschitzOnWith_deriv_of_eq_pmeThreeHalvesPhi {B : ℝ → ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) (4 / 9), B s = pmeThreeHalvesPhi s) :
    ¬ ∃ K : ℝ≥0, LipschitzOnWith K (deriv B) (Ioo 0 (4 / 9)) := by
  rintro ⟨K, hLip⟩
  set D : ℝ := (K : ℝ) + 2
  have hD : 2 ≤ D := by linarith [K.coe_nonneg]
  have hD_ne : D ≠ 0 := by positivity
  set c : ℝ := 1 / (4 * D ^ 2) with hc_def
  have h4c_lt : 4 * c < 4 / 9 := by
    have h4c_eq : 4 * c = 1 / D ^ 2 := by rw [hc_def]; field_simp
    linarith [h4c_eq, one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 4)
      (by nlinarith : (4 : ℝ) ≤ D ^ 2)]
  have hderiv_on : ∀ t ∈ Ioo (0 : ℝ) (4 / 9), deriv B t = (3 / 2 : ℝ) * Real.sqrt t := fun t ht ↦ by
    have hev : B =ᶠ[𝓝 t] pmeThreeHalvesPhi := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using hB r ⟨hr.1.le, hr.2.le⟩
    rw [hev.deriv_eq, deriv_pmeThreeHalvesPhi]
  have hc_pos : 0 < c := by positivity
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip (4 * c) ⟨by positivity, h4c_lt⟩
    c ⟨hc_pos, by linarith⟩
  rw [hderiv_on (4 * c) ⟨by positivity, h4c_lt⟩, hderiv_on c ⟨hc_pos, by linarith⟩,
    show Real.sqrt (4 * c) = 2 * Real.sqrt c by
      rw [Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)],
    Real.dist_eq, Real.dist_eq,
    show (3 / 2 : ℝ) * (2 * Real.sqrt c) - (3 / 2 : ℝ) * Real.sqrt c =
      (3 / 2 : ℝ) * Real.sqrt c by ring,
    show 4 * c - c = 3 * c by ring,
    abs_of_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hc_pos)), abs_of_pos (by positivity),
    show Real.sqrt c = 1 / (2 * D) by
      rw [show c = (1 / (2 * D)) ^ 2 by rw [hc_def]; field_simp [hD_ne]; ring,
        Real.sqrt_sq (by positivity)], hc_def] at hdist
  have hmul := mul_le_mul_of_nonneg_right hdist (by positivity : 0 ≤ 4 * D ^ 2)
  have hL : ((3 / 2 : ℝ) * (1 / (2 * D))) * (4 * D ^ 2) = 3 * D := by field_simp [hD_ne]; ring
  have hR : ((K : ℝ) * (3 * (1 / (4 * D ^ 2)))) * (4 * D ^ 2) = 3 * (K : ℝ) := by
    field_simp [hD_ne]
  linarith

/-- Corollary: no global Lipschitz bound holds on $B'$ for $\Phi(u) = [u]_+^{3/2}$. -/
theorem not_lipschitzWith_deriv_of_eq_pmeThreeHalvesPhi {B : ℝ → ℝ}
    (hB : ∀ s ∈ Icc (0 : ℝ) (4 / 9), B s = pmeThreeHalvesPhi s) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (deriv B) := fun ⟨K, hLip⟩ ↦
  not_lipschitzOnWith_deriv_of_eq_pmeThreeHalvesPhi hB ⟨K, hLip.lipschitzOnWith⟩

/-! ### 2. Quadratic Porous Medium Equation $\Phi(u) = [u]_+^2$ (Section 5.1) -/

/-- Quadratic porous-medium nonlinearity $\Phi(u) = [u]_+^2$. -/
noncomputable def pmeQuadPhi (u : ℝ) : ℝ := if 0 ≤ u then u ^ 2 else 0

theorem pmeQuadPhi_def (u : ℝ) : pmeQuadPhi u = if 0 ≤ u then u ^ 2 else 0 := by
  unfold pmeQuadPhi; rfl

@[simp]
theorem pmeQuadPhi_of_nonneg {u : ℝ} (hu : 0 ≤ u) : pmeQuadPhi u = u ^ 2 := by
  rw [pmeQuadPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

theorem pmeQuadPhi_of_neg {u : ℝ} (hu : u < 0) : pmeQuadPhi u = 0 := by
  rw [pmeQuadPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]

private theorem hasDerivAt_pmeQuadPhi (u : ℝ) : HasDerivAt pmeQuadPhi (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : pmeQuadPhi =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy using pmeQuadPhi_of_neg hy
    rw [max_eq_right hlt.le, mul_zero]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero]
    exact hasDerivAt_zero_of_Iic_Ici (by simp) (fun _ ↦ pmeQuadPhi_of_neg)
      (fun _ ↦ pmeQuadPhi_of_nonneg) (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  · have hev : pmeQuadPhi =ᶠ[𝓝 u] fun y ↦ y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy using pmeQuadPhi_of_nonneg hy.le
    rw [max_eq_left hgt.le]
    exact (show HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u) u by simpa using hasDerivAt_pow 2 u)
      |>.congr_of_eventuallyEq hev

theorem deriv_pmeQuadPhi (u : ℝ) : deriv pmeQuadPhi u = 2 * max u 0 :=
  (hasDerivAt_pmeQuadPhi u).deriv

/-- The quadratic porous-medium nonlinearity $\Phi(u) = [u]_+^2$ satisfies
`IsDiffusionPhi ⊤ pmeQuadPhi`. -/
theorem isDiffusionPhi_pmeQuadPhi : IsDiffusionPhi ⊤ pmeQuadPhi := by
  have hc : Continuous pmeQuadPhi :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_pmeQuadPhi u).continuousAt
  refine
    { omega_cases := Or.inr rfl
      nonneg_on := fun u hu ↦ by
        rw [mem_admissibleHalfOpen_iff] at hu; rw [pmeQuadPhi_of_nonneg hu.1]; positivity
      locallyLipschitz_on := fun _ _ hK ↦
        locallyLipschitz_of_hasDerivAt_open convex_univ
          (continuous_const.mul (continuous_id.max continuous_const)).continuousOn
          (fun u _ ↦ hasDerivAt_pmeQuadPhi u) (subset_univ _) hK
      ae_differentiable_on := Eventually.of_forall fun u ↦
        (hasDerivAt_pmeQuadPhi u).differentiableAt
      strictMonoOn := fun u hu v hv huv ↦ by
        rw [mem_admissibleOpen_iff] at hu hv
        rw [pmeQuadPhi_of_nonneg hu.1.le, pmeQuadPhi_of_nonneg hv.1.le]; nlinarith [hu.1, hv.1]
      map_zero := by simp
      zero_regularity := Or.inr ⟨1, one_pos,
        fun u hu ↦ mem_admissibleHalfOpen_iff.mpr ⟨hu.1, EReal.coe_lt_top u⟩,
        MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) hc.continuousOn
          (fun x _ ↦ (hasDerivAt_pmeQuadPhi x).differentiableAt.differentiableWithinAt)
          fun _ _ _ _ hxy ↦ by
            rw [deriv_pmeQuadPhi, deriv_pmeQuadPhi]
            exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) (by norm_num)⟩ }

/-- $\Phi(u) = [u]_+^2$ satisfies global $2$-Lipschitz continuity of $\Phi'$. -/
theorem lipschitzWith_deriv_pmeQuadPhi : LipschitzWith 2 (deriv pmeQuadPhi) := by
  rw [show deriv pmeQuadPhi = fun u ↦ 2 * max u 0 from funext deriv_pmeQuadPhi,
    lipschitzWith_iff_dist_le_mul]
  intro x y; rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos two_pos]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_left hy]
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _

theorem lipschitzOnWith_deriv_pmeQuadPhi :
    LipschitzOnWith 2 (deriv pmeQuadPhi) (Ioo 0 (1 / 2)) :=
  lipschitzWith_deriv_pmeQuadPhi.lipschitzOnWith

/-- The quadratic porous-medium nonlinearity $\Phi(u) = [u]_+^2$ satisfies
`HasExtraRegularity ⊤ pmeQuadPhi (1 / 2)`. -/
theorem hasExtraRegularity_pmeQuadPhi : HasExtraRegularity ⊤ pmeQuadPhi (1 / 2 : ℝ) where
  uStar_mem := mem_admissibleOpen_iff.mpr ⟨by positivity, EReal.coe_lt_top _⟩
  differentiableOn := fun u _ ↦
    (hasDerivAt_pmeQuadPhi u).differentiableAt.differentiableWithinAt
  locallyLipschitz_deriv := fun _ _ _ ↦ ⟨2, lipschitzWith_deriv_pmeQuadPhi.lipschitzOnWith⟩
  deriv_le_one := fun u hu0 hult ↦ by rw [deriv_pmeQuadPhi, max_eq_left hu0.le]; linarith
  deriv_at_uStar := by rw [deriv_pmeQuadPhi, max_eq_left (by positivity)]; norm_num
  deriv_ge_one := fun u hugt _ ↦ by rw [deriv_pmeQuadPhi, max_eq_left (by linarith)]; linarith

/-- Inverse-slope Lipschitz estimate for $\Phi(u) = [u]_+^2$ on $(1 / 2, \infty)$. -/
theorem abs_inv_deriv_sub_le_pmeQuadPhi {u v : ℝ} (hu : 1 / 2 < u) (hv : 1 / 2 < v) :
    |1 / deriv pmeQuadPhi u - 1 / deriv pmeQuadPhi v| ≤
      (2 : ℝ) * |pmeQuadPhi u - pmeQuadPhi v| := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  rw [deriv_pmeQuadPhi, max_eq_left hu0.le, deriv_pmeQuadPhi, max_eq_left hv0.le,
    pmeQuadPhi_of_nonneg hu0.le, pmeQuadPhi_of_nonneg hv0.le,
    show 1 / (2 * u) - 1 / (2 * v) = (v - u) / (2 * u * v) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < 2 * u * v), abs_sub_comm v u,
    div_le_iff₀ (by positivity : 0 < 2 * u * v),
    show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < u + v)]
  have huv : 1 / 4 < u * v := by nlinarith
  nlinarith [abs_nonneg (u - v), show (1 : ℝ) ≤ 2 * (u + v) * (2 * u * v) by nlinarith]

/-! ### 3. Doubly-Degenerate Saturating Toy Model $\Phi(u) = 1 - \sqrt{1 - u^2}$ (Section 5.2) -/

/-- Doubly-degenerate saturating nonlinearity $\Phi(u) = 1 - \sqrt{1 - u^2}$ on $[0, 1)$. -/
noncomputable def toyPhi (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u < 1 then 1 - Real.sqrt (1 - u ^ 2) else 1

theorem toyPhi_def (u : ℝ) :
    toyPhi u = if u ≤ 0 then 0 else if u < 1 then 1 - Real.sqrt (1 - u ^ 2) else 1 := by
  unfold toyPhi; rfl

@[simp]
theorem toyPhi_of_mem_Ico {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    toyPhi u = 1 - Real.sqrt (1 - u ^ 2) := by
  rw [toyPhi_def]; rcases eq_or_lt_of_le hu.1 with rfl | hpos
  · simp
  · simp [not_le.mpr hpos, hu.2]

/-- Closed-form piecewise degenerate splitting component $b(s)$ for `toyPhi` with transition point
$1 / \sqrt{2}$ and saturation point $\sqrt{2}$. -/
noncomputable def paperToySmallB (s : ℝ) : ℝ :=
  if s ≤ 1 / Real.sqrt 2 then s
  else if s ≤ Real.sqrt 2 then Real.sqrt (1 - (Real.sqrt 2 - s) ^ 2) else 1

theorem paperToySmallB_def (s : ℝ) :
    paperToySmallB s = if s ≤ 1 / Real.sqrt 2 then s
      else if s ≤ Real.sqrt 2 then Real.sqrt (1 - (Real.sqrt 2 - s) ^ 2) else 1 := by
  unfold paperToySmallB; rfl

/-- Closed-form piecewise coercive splitting component $B(s)$ on $[0, \infty)$ for `toyPhi` with
transition point $1 / \sqrt{2}$. -/
noncomputable def paperToyCapB (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 / Real.sqrt 2 then 1 - Real.sqrt (1 - s ^ 2)
  else s + 1 - Real.sqrt 2

theorem paperToyCapB_def (s : ℝ) :
    paperToyCapB s = if s ≤ 0 then 0 else if s ≤ 1 / Real.sqrt 2 then 1 - Real.sqrt (1 - s ^ 2)
      else s + 1 - Real.sqrt 2 := by unfold paperToyCapB; rfl

theorem toy_uStar_facts :
    0 < Real.sqrt 2 ∧ (1 / Real.sqrt 2) ^ 2 = 1 / 2 ∧ 1 / Real.sqrt 2 < 1 ∧
      2 / Real.sqrt 2 = Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨hpos, by rw [div_pow, one_pow, Real.sq_sqrt two_pos.le], ?_,
    by rw [div_eq_iff hpos.ne', Real.mul_self_sqrt two_pos.le]⟩
  rw [div_lt_one hpos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

private theorem hasDerivAt_one_sub_sqrt_sq {u : ℝ} (hu : 0 < 1 - u ^ 2) :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.sqrt (1 - x ^ 2)) (u / Real.sqrt (1 - u ^ 2)) u := by
  have hd_sq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub 1
  have hd := ((Real.hasDerivAt_sqrt hu.ne').comp u hd_sq).const_sub 1
  have hne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  exact (show -(1 / (2 * Real.sqrt (1 - u ^ 2)) * -(2 * u)) = u / Real.sqrt (1 - u ^ 2) by
    field_simp) ▸ hd

private theorem hasDerivAt_toyPhi_on_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt toyPhi (u / Real.sqrt (1 - u ^ 2)) u := by
  have hev : toyPhi =ᶠ[𝓝 u] fun x ↦ 1 - Real.sqrt (1 - x ^ 2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx using toyPhi_of_mem_Ico ⟨hx.1.le, hx.2⟩
  exact (hasDerivAt_one_sub_sqrt_sq (by nlinarith [hu.1, hu.2])).congr_of_eventuallyEq hev

theorem deriv_toyPhi_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv toyPhi u = u / Real.sqrt (1 - u ^ 2) := (hasDerivAt_toyPhi_on_Ioo hu).deriv

private theorem hasDerivAt_toySlope {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ x / Real.sqrt (1 - x ^ 2))
      (1 / (Real.sqrt (1 - u ^ 2) * (1 - u ^ 2))) u := by
  have h1m : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1m
  have hd_sq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub 1
  have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      (-u / Real.sqrt (1 - u ^ 2)) u := by
    have h := (Real.hasDerivAt_sqrt h1m.ne').comp u hd_sq
    have hne : Real.sqrt (1 - u ^ 2) ≠ 0 := hsq_pos.ne'
    exact (show 1 / (2 * Real.sqrt (1 - u ^ 2)) * -(2 * u) = -u / Real.sqrt (1 - u ^ 2) by
      field_simp) ▸ h
  have hd_div := ((hasDerivAt_id u).div hd_sqrt hsq_pos.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have hsimp : (1 * Real.sqrt (1 - u ^ 2) - u * (-u / Real.sqrt (1 - u ^ 2))) /
      Real.sqrt (1 - u ^ 2) ^ 2 = 1 / (Real.sqrt (1 - u ^ 2) * (1 - u ^ 2)) := by
    have hsq2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1m.le
    rw [hsq2]; have hne1 := hsq_pos.ne'; have hne2 := h1m.ne'; field_simp; nlinarith [hsq2]
  exact hsimp ▸ hd_div

/-- The saturating nonlinearity `toyPhi` satisfies `IsDiffusionPhi 1 toyPhi`. -/
theorem isDiffusionPhi_toyPhi : IsDiffusionPhi 1 toyPhi where
  omega_cases := Or.inl rfl
  nonneg_on := fun u hu ↦ by
    rw [mem_admissibleHalfOpen_iff] at hu
    rw [toyPhi_of_mem_Ico ⟨hu.1, EReal.coe_lt_coe_iff.mp hu.2⟩]
    have hle := Real.sqrt_le_sqrt (by nlinarith [EReal.coe_lt_coe_iff.mp hu.2] : 1 - u ^ 2 ≤ 1)
    rw [Real.sqrt_one] at hle; linarith
  locallyLipschitz_on := fun K hK hK_comp ↦ by
    have hsub : K ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [(mem_admissibleHalfOpen_iff.mp (hK hx)).1],
        EReal.coe_lt_coe_iff.mp (mem_admissibleHalfOpen_iff.mp (hK hx)).2⟩
    have hc_deriv : ContinuousOn (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2)) (Ioo (-1) 1) :=
      continuousOn_id.div ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)
        fun x hx ↦ (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'
    obtain ⟨L, hL⟩ := locallyLipschitz_of_hasDerivAt_open (convex_Ioo (-1) 1) hc_deriv
      (fun x hx ↦ hasDerivAt_one_sub_sqrt_sq (by nlinarith [hx.1, hx.2])) hsub hK_comp
    exact ⟨L, lipschitzOnWith_congr hL fun x hx ↦
      toyPhi_of_mem_Ico ⟨(mem_admissibleHalfOpen_iff.mp (hK hx)).1,
        EReal.coe_lt_coe_iff.mp (mem_admissibleHalfOpen_iff.mp (hK hx)).2⟩⟩
  ae_differentiable_on := by
    have hmeas : MeasurableSet (admissibleOpen 1) := by
      convert measurableSet_Ioo (a := (0 : ℝ)) (b := 1); ext x
      simp only [mem_admissibleOpen_iff, mem_Ioo]
      exact and_congr_right fun _ ↦ EReal.coe_lt_coe_iff (x := x) (y := 1)
    refine (ae_restrict_mem hmeas).mono fun u hu ↦ ?_
    rw [mem_admissibleOpen_iff] at hu
    exact (hasDerivAt_toyPhi_on_Ioo ⟨hu.1, EReal.coe_lt_coe_iff.mp hu.2⟩).differentiableAt
  strictMonoOn := fun u hu v hv huv ↦ by
    rw [mem_admissibleOpen_iff] at hu hv
    rw [toyPhi_of_mem_Ico ⟨hu.1.le, EReal.coe_lt_coe_iff.mp hu.2⟩,
      toyPhi_of_mem_Ico ⟨hv.1.le, EReal.coe_lt_coe_iff.mp hv.2⟩]
    have hv1 : v < 1 := EReal.coe_lt_coe_iff.mp hv.2
    linarith [Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [hu.1, hv.1] : 1 - v ^ 2 < 1 - u ^ 2)]
  map_zero := by simp
  zero_regularity := by
    refine Or.inr ⟨1 / 2, by positivity, fun u hu ↦ mem_admissibleHalfOpen_iff.mpr
      ⟨hu.1, EReal.coe_lt_coe_iff.mpr (by linarith [hu.2])⟩, ?_⟩
    have hcont : ContinuousOn toyPhi (Ico 0 (1 / 2)) :=
      (continuous_const.sub ((continuous_const.sub (continuous_pow 2)).sqrt)).continuousOn.congr
        fun x hx ↦ toyPhi_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩
    refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 (1 / 2)) hcont (fun x hx ↦ ?_) ?_
    · rw [interior_Ico] at hx
      exact (hasDerivAt_toyPhi_on_Ioo ⟨hx.1, by linarith [hx.2]⟩)
        |>.differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy; rw [interior_Ico] at hx hy
      rw [deriv_toyPhi_of_mem_Ioo ⟨hx.1, by linarith [hx.2]⟩,
        deriv_toyPhi_of_mem_Ioo ⟨hy.1, by linarith [hy.2]⟩]
      exact (div_le_div_of_nonneg_right hxy (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left hy.1.le (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2]))
          (Real.sqrt_le_sqrt (by nlinarith [hx.1, hy.1])))

/-- $\Phi'$ is $3$-Lipschitz on $(0, 1 / \sqrt{2})$ for `toyPhi`. -/
theorem lipschitzOnWith_deriv_toyPhi :
    LipschitzOnWith 3 (deriv toyPhi) (Ioo 0 (1 / Real.sqrt 2)) := by
  obtain ⟨_, hsq, hu_lt1, _⟩ := toy_uStar_facts
  have hg_lip : LipschitzOnWith 3 (fun x ↦ x / Real.sqrt (1 - x ^ 2))
      (Ioo 0 (1 / Real.sqrt 2)) := by
    refine (convex_Ioo 0 (1 / Real.sqrt 2)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hasDerivAt_toySlope ⟨by linarith [hx.1], hx.2.trans hu_lt1⟩).differentiableAt)
      fun x hx ↦ ?_
    have hdx := (hasDerivAt_toySlope (u := x) ⟨by linarith [hx.1], hx.2.trans hu_lt1⟩).deriv
    have h1mx2 : 1 / 2 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hsq]
    have hpos : 0 < Real.sqrt (1 - x ^ 2) * (1 - x ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, hdx, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hpos), div_le_iff₀ hpos]
    have hprod_sq : (1 : ℝ) ≤ (3 * (Real.sqrt (1 - x ^ 2) * (1 - x ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [hpos]
  exact lipschitzOnWith_congr hg_lip fun x hx ↦ deriv_toyPhi_of_mem_Ioo ⟨hx.1, hx.2.trans hu_lt1⟩

/-- The saturating nonlinearity `toyPhi` satisfies
`HasExtraRegularity 1 toyPhi (1 / Real.sqrt 2)`. -/
theorem hasExtraRegularity_toyPhi : HasExtraRegularity 1 toyPhi (1 / Real.sqrt 2) := by
  obtain ⟨hsq2_pos, hu_sq, hu_lt1, _⟩ := toy_uStar_facts
  refine
    { uStar_mem := mem_admissibleOpen_iff.mpr ⟨by positivity, EReal.coe_lt_coe_iff.mpr hu_lt1⟩
      differentiableOn := fun u hu ↦ by
        rw [mem_admissibleOpen_iff] at hu
        exact (hasDerivAt_toyPhi_on_Ioo ⟨hu.1, EReal.coe_lt_coe_iff.mp hu.2⟩)
          |>.differentiableAt.differentiableWithinAt
      locallyLipschitz_deriv := fun K hK hK_comp ↦ by
        have hsub : K ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
          ⟨by linarith [(mem_admissibleOpen_iff.mp (hK hx)).1],
            EReal.coe_lt_coe_iff.mp (mem_admissibleOpen_iff.mp (hK hx)).2⟩
        have hc_d2 : ContinuousOn
            (fun x : ℝ ↦ 1 / (Real.sqrt (1 - x ^ 2) * (1 - x ^ 2))) (Ioo (-1) 1) :=
          continuousOn_const.div (((continuous_const.sub (continuous_pow 2)).sqrt.mul
            (continuous_const.sub (continuous_pow 2))).continuousOn) fun x hx ↦
              mul_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'
                (by nlinarith [hx.1, hx.2])
        obtain ⟨L, hL⟩ := locallyLipschitz_of_hasDerivAt_open (convex_Ioo (-1) 1) hc_d2
          (fun x hx ↦ hasDerivAt_toySlope hx) hsub hK_comp
        exact ⟨L, lipschitzOnWith_congr hL fun x hx ↦ deriv_toyPhi_of_mem_Ioo
          ⟨(mem_admissibleOpen_iff.mp (hK hx)).1,
            EReal.coe_lt_coe_iff.mp (mem_admissibleOpen_iff.mp (hK hx)).2⟩⟩
      deriv_le_one := fun u hu0 hult ↦ by
        rw [deriv_toyPhi_of_mem_Ioo ⟨hu0, hult.trans hu_lt1⟩,
          div_le_one (Real.sqrt_pos.mpr (by nlinarith [hu0, hult, hu_sq]))]
        conv_lhs => rw [← Real.sqrt_sq hu0.le]
        exact Real.sqrt_le_sqrt (by nlinarith [hu0, hult, hu_sq])
      deriv_at_uStar := by
        rw [deriv_toyPhi_of_mem_Ioo ⟨by positivity, hu_lt1⟩, hu_sq,
          show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by linarith [hu_sq],
          Real.sqrt_sq (by positivity), div_self (by positivity)]
      deriv_ge_one := fun u hugt huom ↦ by
        have hu1 : u < 1 := EReal.coe_lt_coe_iff.mp huom
        have hu0 : 0 < u := by linarith [div_pos one_pos hsq2_pos]
        have hu2 : 1 / 2 < u ^ 2 := by nlinarith [hugt, hu_sq, div_pos one_pos hsq2_pos]
        rw [deriv_toyPhi_of_mem_Ioo ⟨hu0, hu1⟩, one_le_div (Real.sqrt_pos.mpr (by nlinarith))]
        conv_rhs => rw [← Real.sqrt_sq hu0.le]
        exact Real.sqrt_le_sqrt (by linarith) }

/-- Inverse-slope Lipschitz bound for `toyPhi` on $(1 / \sqrt{2}, 1)$. -/
theorem abs_inv_deriv_sub_le_toyPhi {u v : ℝ} (hu : 1 / Real.sqrt 2 < u) (hu1 : u < 1)
    (hv : 1 / Real.sqrt 2 < v) (hv1 : v < 1) :
    |1 / deriv toyPhi u - 1 / deriv toyPhi v| ≤ (3 : ℝ) * |toyPhi u - toyPhi v| := by
  obtain ⟨hsq2_pos, hu_sq, hu_lt1, _⟩ := toy_uStar_facts
  have hinv_id : ∀ w, 1 / Real.sqrt 2 < w → w < 1 →
      Real.sqrt (1 - w ^ 2) ∈ Ioo 0 (1 / Real.sqrt 2) ∧
        1 / deriv toyPhi w = deriv toyPhi (Real.sqrt (1 - w ^ 2)) := fun w hw hw1 ↦ by
    have hw0 : 0 < w := by linarith [div_pos one_pos hsq2_pos]
    have hw2 : 1 / 2 < w ^ 2 := by nlinarith [hw, hu_sq, div_pos one_pos hsq2_pos]
    let t := Real.sqrt (1 - w ^ 2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
    have ht_lt : t < 1 / Real.sqrt 2 := by
      have hsq_half : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
        rw [← hu_sq, Real.sqrt_sq (by positivity)]
      rw [hsq_half]; exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    refine ⟨⟨ht_pos, ht_lt⟩, ?_⟩
    rw [deriv_toyPhi_of_mem_Ioo ⟨hw0, hw1⟩, deriv_toyPhi_of_mem_Ioo ⟨ht_pos, ht_lt.trans hu_lt1⟩,
      show 1 - t ^ 2 = w ^ 2 by linarith [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - w ^ 2)],
      Real.sqrt_sq hw0.le, one_div_div]
  obtain ⟨htu, hequ⟩ := hinv_id u hu hu1
  obtain ⟨htv, heqv⟩ := hinv_id v hv hv1
  rw [hequ, heqv]
  have hlip := lipschitzOnWith_iff_dist_le_mul.mp lipschitzOnWith_deriv_toyPhi _ htu _ htv
  rw [toyPhi_of_mem_Ico ⟨by linarith [div_pos one_pos hsq2_pos], hu1⟩,
    toyPhi_of_mem_Ico ⟨by linarith [div_pos one_pos hsq2_pos], hv1⟩]
  simpa [Real.dist_eq, NNReal.coe_ofNat, abs_sub_comm] using hlip

private theorem toyPhi_le_one_of_mem {y : ℝ} (hy : y ∈ toyPhi '' admissibleHalfOpen 1) : y ≤ 1 := by
  rcases hy with ⟨u, hu, rfl⟩; rw [mem_admissibleHalfOpen_iff] at hu
  rw [toyPhi_of_mem_Ico ⟨hu.1, EReal.coe_lt_coe_iff.mp hu.2⟩]
  linarith [Real.sqrt_nonneg (1 - u ^ 2)]

theorem bddAbove_toyPhi : BddAbove (toyPhi '' admissibleHalfOpen 1) :=
  ⟨1, fun _ ↦ toyPhi_le_one_of_mem⟩

theorem sSup_toyPhi : sSup (toyPhi '' admissibleHalfOpen 1) = 1 := by
  refine le_antisymm (csSup_le ⟨0, 0, zero_mem_admissibleHalfOpen (Or.inl rfl), by simp⟩
    fun _ ↦ toyPhi_le_one_of_mem) ?_
  by_contra hlt; push Not at hlt
  set S := sSup (toyPhi '' admissibleHalfOpen 1)
  have hS_nn : 0 ≤ S := le_csSup_of_le bddAbove_toyPhi
    ⟨0, zero_mem_admissibleHalfOpen (Or.inl rfl), rfl⟩ (by simp)
  set ε := (1 - S) / 2 with hε_def
  have hε : 0 < ε ∧ ε < 1 := ⟨by rw [hε_def]; linarith, by rw [hε_def]; linarith⟩
  let u := Real.sqrt (1 - ε ^ 2)
  have hu1 : u < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hval : toyPhi u = 1 - ε := by
    rw [toyPhi_of_mem_Ico ⟨Real.sqrt_nonneg _, hu1⟩, Real.sq_sqrt (by nlinarith),
      show 1 - (1 - ε ^ 2) = ε ^ 2 by ring, Real.sqrt_sq hε.1.le]
  linarith [le_csSup bddAbove_toyPhi ⟨u, mem_admissibleHalfOpen_iff.mpr
    ⟨Real.sqrt_nonneg _, EReal.coe_lt_coe_iff.mpr hu1⟩, rfl⟩, hε_def]

theorem tendsto_deriv_toyPhi_one : Tendsto (deriv toyPhi) (𝓝[<] (1 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  set M := max B 1; have hM : 1 ≤ M := le_max_right B 1
  set δ := min (1 / 2 : ℝ) (1 / (8 * M ^ 2))
  filter_upwards [Ioo_mem_nhdsLT (by linarith [show 0 < δ by positivity] : 1 - δ < 1)] with u hu
  have hu_half : 1 / 2 < u := by linarith [hu.1, min_le_left (1 / 2 : ℝ) (1 / (8 * M ^ 2))]
  rw [deriv_toyPhi_of_mem_Ioo ⟨by positivity, hu.2⟩]
  have h1mu2 : 1 - u ^ 2 ≤ (1 / (2 * M)) ^ 2 := by
    have h2 : (1 - u) * (1 + u) ≤ δ * 2 :=
      mul_le_mul (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [hu.2]) (by positivity)
    have h3 : δ * 2 ≤ (1 / (2 * M)) ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (1 / (8 * M ^ 2)))
        zero_le_two).trans_eq (by ring)
    linarith [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
  have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hu.2])
  refine (le_max_left B 1).trans ((le_div_iff₀ hsq_pos).mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt h1mu2).trans_eq (Real.sqrt_sq (by positivity))) (by positivity : 0 ≤ M)
  linarith [show M * (1 / (2 * M)) = 1 / 2 by field_simp]

end Papers.arxiv_2508_07420
