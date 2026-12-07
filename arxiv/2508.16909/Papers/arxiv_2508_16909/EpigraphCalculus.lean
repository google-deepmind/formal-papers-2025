module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16909.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Epigraph Gauss–Green Integration by Parts and One-Sided Profile Calculus

Shared analytical calculus on unbounded epigraph domains $\{(x, y) \mid x \ge 0,\; y > g(x)\}$ for
curved wedges and axisymmetric cones under standard Lean axioms: planar and radial Gauss–Green
integration-by-parts identities for compactly supported $C^1$ test functions, boundary Lebesgue and
circular-Lebesgue nullity, and one-sided derivative and monotonicity lemmas for $C^2([0, \infty))$
body profiles.

## Main declarations

* Epigraph & radial Gauss–Green formulas: `integral_epigraph_partialR`,
  `integral_epigraph_partialY`, `integral_epigraph_partialX`, `integral_epigraph_mul_partialX`,
  `integral_epigraph_mul_partialR_add`, `volume_epigraphBoundary_eq_zero`,
  `circularLebesgue_epigraphBoundary_eq_zero`.
* Profile calculus on $[0, \infty)$: `rpow_three_halves`, `hasDerivWithinAt_intervalIntegral_Ici`,
  `continuousOn_intervalIntegral_Ici`, `tendsto_div_nhdsGT_zero`, `hasDerivWithinAt_bSlope`,
  `continuousOn_bCurv`, `b_nonneg`, `b_pos`.

## Source correspondence

Corresponds to `arXiv:2508.16909v2` (`Main-v6.tex`):
- Section 3.1 (`Main-v6.tex:534–566`): `\label{eq for zlsh}`, `\label{eq for zlsh1}`,
  `\label{2.14}`.
- Section 4.3 (`Main-v6.tex:1259–1294`): `\label{derive of w_ab0}`, `\label{gaussgreenf}`,
  `\label{chainrule}`.
- Appendix B (`Main-v6.tex:1760–1787`): `\label{B.3}`, `\label{B.4}`, `\label{A.5}`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### 1. Planar and radial epigraph Gauss–Green integration by parts -/

section EpigraphGaussGreen

private lemma uniqueDiffOn_halfPlane : UniqueDiffOn ℝ halfPlane :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

private lemma partialX_eq_fderivWithin_halfPlane {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ halfPlane) {p : ℝ × ℝ} (hp : p ∈ halfPlane) :
    partialX Φ p = fderivWithin ℝ Φ halfPlane p (1, 0) := by
  have hf := (hΦ.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hg : HasDerivAt (fun x ↦ (x, p.2)) (1, 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  have hmaps : MapsTo (fun x ↦ (x, p.2)) univ halfPlane := fun _ _ ↦ ⟨mem_univ _, hp.2⟩
  exact HasDerivAt.deriv <| hasDerivWithinAt_univ.mp <|
    (hf.comp_hasDerivWithinAt p.1 hg.hasDerivWithinAt hmaps).congr (fun _ _ ↦ rfl) rfl

private lemma partialR_eq_fderivWithin_halfPlane {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ halfPlane) {p : ℝ × ℝ} (hp : p ∈ halfPlane) :
    partialR Φ p = fderivWithin ℝ Φ halfPlane p (0, 1) := by
  have hf := (hΦ.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hg : HasDerivWithinAt (fun r ↦ (p.1, r)) (0, 1) (Ici 0) p.2 :=
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)).hasDerivWithinAt
  have hmaps : MapsTo (fun r ↦ (p.1, r)) (Ici 0) halfPlane := fun _ hr ↦ ⟨mem_univ _, hr⟩
  exact ((hf.comp_hasDerivWithinAt p.2 hg hmaps).congr (fun _ _ ↦ rfl) rfl).derivWithin
    (uniqueDiffOn_Ici 0 p.2 hp.2)

private lemma continuousOn_partialX_halfPlane {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ halfPlane) :
    ContinuousOn (partialX Φ) halfPlane :=
  ((hΦ.continuousOn_fderivWithin uniqueDiffOn_halfPlane le_rfl).clm_apply
    continuousOn_const).congr fun _ hp ↦ partialX_eq_fderivWithin_halfPlane hΦ hp

private lemma continuousOn_partialR_halfPlane {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ halfPlane) :
    ContinuousOn (partialR Φ) halfPlane :=
  ((hΦ.continuousOn_fderivWithin uniqueDiffOn_halfPlane le_rfl).clm_apply
    continuousOn_const).congr fun _ hp ↦ partialR_eq_fderivWithin_halfPlane hΦ hp

private lemma eventuallyEq_zero_of_notMem_tsupport {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport Φ) : Φ =ᶠ[𝓝 p] 0 :=
  Filter.eventually_of_mem ((isClosed_tsupport Φ).isOpen_compl.mem_nhds hp) fun _ hq ↦
    image_eq_zero_of_notMem_tsupport hq

/-- Outside the topological support of `Φ`, `partialX Φ` vanishes. -/
theorem partialX_eq_zero_of_notMem_tsupport {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport Φ) : partialX Φ p = 0 := by
  have hev : (fun x ↦ Φ (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (eventuallyEq_zero_of_notMem_tsupport hp)
  exact ((hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq hev).deriv

/-- Outside the topological support of `Φ` on `halfPlane`, `partialR Φ` vanishes. -/
theorem partialR_eq_zero_of_notMem_tsupport {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp2 : 0 ≤ p.2) (hp : p ∉ tsupport Φ) : partialR Φ p = 0 := by
  have hev : (fun r ↦ Φ (p.1, r)) =ᶠ[𝓝[Ici 0] p.2] 0 :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (eventuallyEq_zero_of_notMem_tsupport hp)).filter_mono nhdsWithin_le_nhds
  exact ((hasDerivWithinAt_const p.2 (Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev
    (image_eq_zero_of_notMem_tsupport hp)).derivWithin (uniqueDiffOn_Ici 0 p.2 hp2)

/-- Every compactly supported function on $\mathbb{R}^2$ vanishes outside $[-R, R]^2$ for some
$R > 0$. -/
theorem exists_support_radius {Φ : ℝ × ℝ → ℝ} (hΦc : HasCompactSupport Φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : ℝ × ℝ, (R ≤ |p.1| ∨ R ≤ |p.2|) → p ∉ tsupport Φ := by
  obtain ⟨R₀, hR₀⟩ := hΦc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R₀ 0 + 1, by positivity, fun p hp hmem ↦ ?_⟩
  have hbd : max |p.1| |p.2| ≤ R₀ := by
    have h := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    exact h
  rcases hp with h1 | h2
  · linarith [le_max_left |p.1| |p.2|, le_max_left R₀ 0]
  · linarith [le_max_right |p.1| |p.2|, le_max_left R₀ 0]

/-- Truncation of an integral over $[0, \infty)$ to $[0, R]$ when the integrand vanishes for
$x \ge R$. -/
theorem setIntegral_Ici_eq_intervalIntegral {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ x ≥ R, f x = 0) : ∫ x in Ici (0 : ℝ), f x = ∫ x in (0 : ℝ)..R, f x := by
  have hind : (Ici (0 : ℝ)).indicator f = (Icc 0 R).indicator f := by
    ext x
    by_cases hx0 : 0 ≤ x
    · by_cases hxR : x ≤ R
      · simp [hx0, hxR]
      · simp [hx0, hxR, hf x (le_of_not_ge hxR)]
    · simp [hx0]
  rw [← integral_indicator measurableSet_Ici, hind, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hR]

private lemma integrableOn_epigraphDomain_of_support {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {F Φ : ℝ × ℝ → ℝ} (hF : ContinuousOn F halfPlane)
    (hΦc : HasCompactSupport Φ) (hzero : ∀ p ∈ halfPlane, p ∉ tsupport Φ → F p = 0) :
    IntegrableOn F (epigraphDomain g) volume := by
  set K := tsupport Φ ∩ epigraphClosed g
  have hK : IsCompact K := hΦc.inter_right (isClosed_epigraphClosed hg)
  have hK_sub : K ⊆ halfPlane := fun p hp ↦ mem_halfPlane.mpr ((hgnn p.1 hp.2.1).trans hp.2.2)
  have hFK : IntegrableOn F (K ∩ epigraphDomain g) volume :=
    ((hF.mono hK_sub).integrableOn_compact hK).mono_set inter_subset_left
  have hind : (K ∩ epigraphDomain g).indicator F = (epigraphDomain g).indicator F := by
    ext p
    by_cases hp : p ∈ epigraphDomain g
    · by_cases hts : p ∈ tsupport Φ
      · have hpK : p ∈ K := ⟨hts, hp.1, hp.2.le⟩
        simp [hp, hpK]
      · have hpH : p ∈ halfPlane := mem_halfPlane.mpr ((hgnn p.1 hp.1).trans hp.2.le)
        have hpK : p ∉ K := fun h ↦ hts h.1
        simp [hp, hpK, hzero p hpH hts]
    · simp [hp]
  have hm := measurableSet_epigraphDomain hg
  rw [← integrable_indicator_iff hm, ← hind]
  exact (integrable_indicator_iff (hK.measurableSet.inter hm)).mpr hFK

private lemma integral_epigraphDomain_shear {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F (epigraphDomain g) volume) :
    ∫ p in epigraphDomain g, F p = ∫ x in Ici (0 : ℝ), ∫ η in Ici (0 : ℝ), F (x, g x + η) := by
  have hind : Integrable ((epigraphDomain g).indicator F) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_epigraphDomain hg)).mpr hF
  rw [← integral_indicator (measurableSet_epigraphDomain hg), Measure.volume_eq_prod,
    integral_prod _ hind, ← integral_indicator measurableSet_Ici]
  refine congrArg (integral volume) (funext fun x ↦ ?_)
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem hx, ← integral_add_left_eq_self _ (g x), integral_Ici_eq_integral_Ioi,
      ← integral_indicator measurableSet_Ioi]
    refine congrArg (integral volume) (funext fun η ↦ ?_)
    by_cases hη : 0 < η
    · have hm : (x, g x + η) ∈ epigraphDomain g := ⟨hx, by linarith⟩
      simp [hm, mem_Ioi.mpr hη]
    · have hm : (x, g x + η) ∉ epigraphDomain g := fun h ↦
        hη (by linarith [mem_epigraphDomain.mp h |>.2])
      simp [hm, show η ∉ Ioi (0 : ℝ) from hη]
  · rw [indicator_of_notMem hx]
    have h0 : (fun y ↦ (epigraphDomain g).indicator F (x, y)) = 0 :=
      funext fun y ↦ indicator_of_notMem (fun h ↦ hx (mem_epigraphDomain.mp h).1) _
    simp [h0]

/-- One-sided chain rule for `t ↦ Φ (t, g t + η)` on $[0, \infty)$ for a function $C^1$ on
`halfPlane`. -/
theorem hasDerivWithinAt_comp_shear {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ halfPlane)
    {x η : ℝ} (hx : 0 ≤ x) (hη : 0 ≤ η) :
    HasDerivWithinAt (fun t ↦ Φ (t, g t + η))
      (partialX Φ (x, g x + η) + derivWithin g (Ici 0) x * partialR Φ (x, g x + η))
      (Ici 0) x := by
  set p : ℝ × ℝ := (x, g x + η)
  have hp : p ∈ halfPlane := mem_halfPlane.mpr (add_nonneg (hgnn x hx) hη)
  have hf := (hΦ.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hgd : HasDerivWithinAt (fun t ↦ (t, g t + η)) (1, derivWithin g (Ici 0) x) (Ici 0) x :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_id x (Ici 0))
      (((hg.differentiableOn one_ne_zero x hx).hasDerivWithinAt).add_const η)
  have hmaps : MapsTo (fun t ↦ (t, g t + η)) (Ici 0) halfPlane :=
    fun t ht ↦ mem_halfPlane.mpr (add_nonneg (hgnn t ht) hη)
  have hcomp := (hf.comp_hasDerivWithinAt x hgd hmaps).congr (fun _ _ ↦ rfl) rfl
  have hlin : fderivWithin ℝ Φ halfPlane p (1, derivWithin g (Ici 0) x) =
      partialX Φ p + derivWithin g (Ici 0) x * partialR Φ p := by
    rw [show ((1 : ℝ), derivWithin g (Ici 0) x) = (1, 0) + derivWithin g (Ici 0) x • (0, 1) by
        ext <;> simp,
      map_add, map_smul, smul_eq_mul, partialX_eq_fderivWithin_halfPlane hΦ hp,
      partialR_eq_fderivWithin_halfPlane hΦ hp]
  exact hlin ▸ hcomp

private lemma hasDerivWithinAt_comp_vert {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ halfPlane)
    {x y₀ η : ℝ} (hy : 0 ≤ y₀ + η) :
    HasDerivWithinAt (fun t ↦ Φ (x, y₀ + t)) (partialR Φ (x, y₀ + η)) (Ioi η) η := by
  have hp : (x, y₀ + η) ∈ halfPlane := mem_halfPlane.mpr hy
  have hf := (hΦ.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have hd : HasDerivWithinAt (fun t ↦ (x, y₀ + t)) (0, 1) (Ioi η) η :=
    (HasDerivAt.prodMk (hasDerivAt_const η x)
      ((hasDerivAt_id η).const_add y₀)).hasDerivWithinAt
  have hm : MapsTo (fun t ↦ (x, y₀ + t)) (Ioi η) halfPlane :=
    fun t ht ↦ mem_halfPlane.mpr (by linarith [mem_Ioi.mp ht])
  exact (partialR_eq_fderivWithin_halfPlane hΦ hp).symm ▸
    (hf.comp_hasDerivWithinAt η hd hm).congr (fun _ _ ↦ rfl) rfl

/-- Gauss–Green vertical integration-by-parts formula on `epigraphDomain g` for the one-sided
derivative `partialR Φ` of a compactly supported test function that is $C^1$ on `halfPlane`. -/
theorem integral_epigraph_partialR {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ halfPlane)
    (hΦc : HasCompactSupport Φ) :
    ∫ p in epigraphDomain g, partialR Φ p = -∫ x in Ici (0 : ℝ), Φ (x, g x) := by
  have hint := integrableOn_epigraphDomain_of_support hg.continuousOn hgnn
    (continuousOn_partialR_halfPlane hΦ) hΦc fun p hp hts ↦
      partialR_eq_zero_of_notMem_tsupport hp.2 hts
  rw [integral_epigraphDomain_shear hg.continuousOn hint, ← integral_neg]
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hΦc
  refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
  have hgR : ∀ η ≥ R, (x, g x + η) ∉ tsupport Φ := fun η hη ↦
    hRsupp _ <| Or.inr <| (hη.trans (by linarith [hgnn x hx])).trans (le_abs_self _)
  rw [setIntegral_Ici_eq_intervalIntegral hR.le fun η hη ↦
    partialR_eq_zero_of_notMem_tsupport (by linarith [hgnn x hx, hR]) (hgR η hη)]
  have hmaps : MapsTo (fun η ↦ (x, g x + η)) (Icc 0 R) halfPlane :=
    fun η hη ↦ mem_halfPlane.mpr (add_nonneg (hgnn x hx) hη.1)
  have hcont : ContinuousOn (fun η ↦ Φ (x, g x + η)) (Icc 0 R) :=
    hΦ.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id)) hmaps
  have hcont' : ContinuousOn (fun η ↦ partialR Φ (x, g x + η)) (Icc 0 R) :=
    (continuousOn_partialR_halfPlane hΦ).comp
      (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id)) hmaps
  have hderiv : ∀ η ∈ Ioo 0 R,
      HasDerivWithinAt (fun t ↦ Φ (x, g x + t)) (partialR Φ (x, g x + η)) (Ioi η) η :=
    fun η hη ↦ hasDerivWithinAt_comp_vert hΦ (by linarith [hgnn x hx, hη.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR.le hcont hderiv
      (hcont'.intervalIntegrable_of_Icc hR.le),
    image_eq_zero_of_notMem_tsupport (hgR R le_rfl), add_zero, zero_sub]

/-- Gauss–Green vertical integration-by-parts formula on `epigraphDomain g` for `partialY Φ` of a
compactly supported $C^1(\mathbb{R}^2)$ test function. -/
theorem integral_epigraph_partialY {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦc : HasCompactSupport Φ) :
    ∫ p in epigraphDomain g, partialY Φ p = -∫ x in Ici (0 : ℝ), Φ (x, g x) := by
  rw [← integral_epigraph_partialR hg hgnn hΦ.contDiffOn hΦc]
  exact setIntegral_congr_fun (measurableSet_epigraphDomain hg.continuousOn) fun p hp ↦
    (partialR_eq_partialY_of_contDiff hΦ ((hgnn p.1 hp.1).trans hp.2.le)).symm

/-- Gauss–Green horizontal integration-by-parts formula on `epigraphDomain g` for `partialX Φ` when
`g 0 = 0` and `g ≥ 0` on $[0, \infty)$. -/
theorem integral_epigraph_partialX {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0)) (hg0 : g 0 = 0)
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ halfPlane)
    (hΦc : HasCompactSupport Φ) :
    ∫ p in epigraphDomain g, partialX Φ p =
      (∫ x in Ici (0 : ℝ), derivWithin g (Ici 0) x * Φ (x, g x)) -
        ∫ y in Ici (0 : ℝ), Φ (0, y) := by
  have hint := integrableOn_epigraphDomain_of_support hg.continuousOn hgnn
    (continuousOn_partialX_halfPlane hΦ) hΦc fun _ _ hts ↦
      partialX_eq_zero_of_notMem_tsupport hts
  rw [integral_epigraphDomain_shear hg.continuousOn hint]
  obtain ⟨R, hR, hRsupp⟩ := exists_support_radius hΦc
  have hts_out : ∀ x ≥ 0, ∀ η ≥ 0, (R ≤ x ∨ R ≤ η) → (x, g x + η) ∉ tsupport Φ := by
    intro x hx η hη h
    refine hRsupp _ (h.imp (fun hxR ↦ hxR.trans (le_abs_self x)) fun hηR ↦ ?_)
    exact (hηR.trans (by linarith [hgnn x hx])).trans (le_abs_self _)
  have hcut_x : ∫ x in Ici (0 : ℝ), ∫ η in Ici (0 : ℝ), partialX Φ (x, g x + η) =
      ∫ x in (0 : ℝ)..R, ∫ η in (0 : ℝ)..R, partialX Φ (x, g x + η) := by
    rw [setIntegral_Ici_eq_intervalIntegral hR.le]
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hR.le] at hx
      exact setIntegral_Ici_eq_intervalIntegral hR.le fun η hη ↦
        partialX_eq_zero_of_notMem_tsupport (hts_out x hx.1 η (hR.le.trans hη) (Or.inr hη))
    · intro x hx
      have h0 : ∀ η ∈ Ici (0 : ℝ), partialX Φ (x, g x + η) = 0 := fun η hη ↦
        partialX_eq_zero_of_notMem_tsupport (hts_out x (hR.le.trans hx) η hη (Or.inl hx))
      rw [setIntegral_congr_fun measurableSet_Ici h0, integral_zero]
  rw [hcut_x]
  set Q : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 R
  have hQ_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hg_cont : ContinuousOn g (Icc 0 R) := hg.continuousOn.mono Icc_subset_Ici_self
  have hgd_cont : ContinuousOn (derivWithin g (Ici 0)) (Icc 0 R) :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self
  have hshear_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, g q.1 + q.2)) Q :=
    continuousOn_fst.prodMk
      ((hg_cont.comp continuousOn_fst fun _ hq ↦ (mem_prod.mp hq).1).add continuousOn_snd)
  have hshear_maps : MapsTo (fun q : ℝ × ℝ ↦ (q.1, g q.1 + q.2)) Q halfPlane :=
    fun q hq ↦ mem_halfPlane.mpr (add_nonneg (hgnn q.1 (mem_prod.mp hq).1.1) (mem_prod.mp hq).2.1)
  set F1 : ℝ → ℝ → ℝ := fun x η ↦
    partialX Φ (x, g x + η) + derivWithin g (Ici 0) x * partialR Φ (x, g x + η)
  set F2 : ℝ → ℝ → ℝ := fun x η ↦ derivWithin g (Ici 0) x * partialR Φ (x, g x + η)
  have hF2_cont : ContinuousOn F2.uncurry Q :=
    (hgd_cont.comp continuousOn_fst fun _ hq ↦ (mem_prod.mp hq).1).mul
      ((continuousOn_partialR_halfPlane hΦ).comp hshear_cont hshear_maps)
  have hF1_cont : ContinuousOn F1.uncurry Q :=
    ((continuousOn_partialX_halfPlane hΦ).comp hshear_cont hshear_maps).add hF2_cont
  have hIoc_sub : uIoc 0 R ×ˢ uIoc 0 R ⊆ Q := by
    rw [uIoc_of_le hR.le]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hF1_int : IntegrableOn F1.uncurry (uIoc 0 R ×ˢ uIoc 0 R) volume :=
    (hF1_cont.integrableOn_compact hQ_compact).mono_set hIoc_sub
  have hF2_int : IntegrableOn F2.uncurry (uIoc 0 R ×ˢ uIoc 0 R) volume :=
    (hF2_cont.integrableOn_compact hQ_compact).mono_set hIoc_sub
  have hsub_eq : ∫ x in (0 : ℝ)..R, ∫ η in (0 : ℝ)..R, partialX Φ (x, g x + η) =
      (∫ x in (0 : ℝ)..R, ∫ η in (0 : ℝ)..R, F1 x η) -
        ∫ x in (0 : ℝ)..R, ∫ η in (0 : ℝ)..R, F2 x η := by
    simp_rw [intervalIntegral.integral_of_le hR.le]
    have hi1 : Integrable F1.uncurry
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn,
        ← uIoc_of_le hR.le]
    have hi2 : Integrable F2.uncurry
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn,
        ← uIoc_of_le hR.le]
    have hsub := integral_integral_sub hi1 hi2
    dsimp only [Function.uncurry] at hsub
    rw [← hsub]
    simp [F1, F2]
  have hterm1 : ∫ x in (0 : ℝ)..R, ∫ η in (0 : ℝ)..R, F1 x η =
      -∫ y in Ici (0 : ℝ), Φ (0, y) := by
    rw [intervalIntegral_intervalIntegral_swap hF1_int,
      setIntegral_Ici_eq_intervalIntegral hR.le fun y hy ↦
        image_eq_zero_of_notMem_tsupport (hRsupp _ (Or.inr (hy.trans (le_abs_self y)))),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hR.le] at hη
    have hmaps : MapsTo (fun x ↦ (x, g x + η)) (Icc 0 R) halfPlane :=
      fun x hx ↦ mem_halfPlane.mpr (add_nonneg (hgnn x hx.1) hη.1)
    have hcont : ContinuousOn (fun x ↦ Φ (x, g x + η)) (Icc 0 R) :=
      hΦ.continuousOn.comp
        (continuousOn_id.prodMk (hg_cont.add continuousOn_const)) hmaps
    have hF1x_cont : ContinuousOn (fun x ↦ F1 x η) (Icc 0 R) :=
      hF1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hη⟩
    have hderiv : ∀ x ∈ Ioo 0 R,
        HasDerivWithinAt (fun t ↦ Φ (t, g t + η)) (F1 x η) (Ioi x) x := fun x hx ↦
      (hasDerivWithinAt_comp_shear hg hgnn hΦ hx.1.le hη.1).mono
        (Ioi_subset_Ici_iff.mpr hx.1.le)
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR.le hcont hderiv
        (hF1x_cont.intervalIntegrable_of_Icc hR.le),
      image_eq_zero_of_notMem_tsupport (hts_out R hR.le η hη.1 (Or.inl le_rfl)),
      hg0, zero_add, zero_sub]
  have hterm2 : ∫ x in (0 : ℝ)..R, ∫ η in (0 : ℝ)..R, F2 x η =
      -∫ x in Ici (0 : ℝ), derivWithin g (Ici 0) x * Φ (x, g x) := by
    rw [setIntegral_Ici_eq_intervalIntegral hR.le fun x hx ↦ by
        have hts0 := hts_out x (hR.le.trans hx) 0 le_rfl (Or.inl hx)
        rw [add_zero] at hts0
        rw [image_eq_zero_of_notMem_tsupport hts0, mul_zero],
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hR.le] at hx
    have hmaps : MapsTo (fun η ↦ (x, g x + η)) (Icc 0 R) halfPlane :=
      fun η hη ↦ mem_halfPlane.mpr (add_nonneg (hgnn x hx.1) hη.1)
    have hcont : ContinuousOn (fun η ↦ Φ (x, g x + η)) (Icc 0 R) :=
      hΦ.continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id)) hmaps
    have hcont' : ContinuousOn (fun η ↦ partialR Φ (x, g x + η)) (Icc 0 R) :=
      (continuousOn_partialR_halfPlane hΦ).comp
        (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id)) hmaps
    have hderiv : ∀ η ∈ Ioo 0 R,
        HasDerivWithinAt (fun t ↦ Φ (x, g x + t)) (partialR Φ (x, g x + η)) (Ioi η) η :=
      fun η hη ↦ hasDerivWithinAt_comp_vert hΦ (by linarith [hgnn x hx.1, hη.1])
    simp only [F2, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR.le hcont hderiv
        (hcont'.intervalIntegrable_of_Icc hR.le),
      image_eq_zero_of_notMem_tsupport (hts_out x hx.1 R hR.le (Or.inr le_rfl)),
      add_zero, zero_sub, mul_neg]
  rw [hsub_eq, hterm1, hterm2]
  ring

/-- Radial Gauss–Green identity for $r\,\partial_x \varphi(x, r)$ on `epigraphDomain g`. -/
theorem integral_epigraph_mul_partialX {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0)) (hg0 : g 0 = 0)
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ p in epigraphDomain g, p.2 * partialX φ p =
      (∫ x in Ici (0 : ℝ), g x * derivWithin g (Ici 0) x * φ (x, g x)) -
        ∫ r in Ici (0 : ℝ), r * φ (0, r) := by
  set Φ : ℝ × ℝ → ℝ := fun p ↦ p.2 * φ p
  have hΦ : ContDiff ℝ 1 Φ := contDiff_snd.mul hφ
  have hΦc : HasCompactSupport Φ := hφc.mul_left
  have hpX (p : ℝ × ℝ) : partialX Φ p = p.2 * partialX φ p := by
    simp [partialX_def, Φ]
  simp_rw [← hpX]
  rw [integral_epigraph_partialX hg hg0 hgnn hΦ.contDiffOn hΦc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by dsimp only [Φ]; ring

/-- Radial Gauss–Green identity for $r\,\partial_r \varphi(x, r) + \varphi(x, r)$ on
`epigraphDomain g`. -/
theorem integral_epigraph_mul_partialR_add {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ici 0))
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ p in epigraphDomain g, (p.2 * partialR φ p + φ p) =
      -∫ x in Ici (0 : ℝ), g x * φ (x, g x) := by
  set Φ : ℝ × ℝ → ℝ := fun p ↦ p.2 * φ p
  have hΦ : ContDiff ℝ 1 Φ := contDiff_snd.mul hφ
  have hΦc : HasCompactSupport Φ := hφc.mul_left
  have hpY : ∀ p ∈ epigraphDomain g, p.2 * partialR φ p + φ p = partialY Φ p := by
    intro p hp
    rw [partialR_eq_partialY_of_contDiff hφ ((hgnn p.1 hp.1).trans hp.2.le)]
    have hd : HasDerivAt (fun y ↦ φ (p.1, y)) (partialY φ p) p.2 := by
      rw [partialY_eq_fderiv hφ]
      exact ((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hm := (hasDerivAt_id p.2).mul hd
    rw [one_mul, add_comm] at hm
    exact hm.deriv.symm
  rw [setIntegral_congr_fun (measurableSet_epigraphDomain hg.continuousOn) hpY,
    integral_epigraph_partialY hg hgnn hΦ hΦc]

/-- Every continuous graph boundary `epigraphBoundary g` on $[0, \infty)$ has zero two-dimensional
Lebesgue measure. -/
theorem volume_epigraphBoundary_eq_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    volume (epigraphBoundary g) = 0 := by
  have hm := measurableSet_epigraphBoundary hg
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  convert lintegral_zero with x
  exact measure_mono_null (show Prod.mk x ⁻¹' epigraphBoundary g ⊆ {g x} from fun _ hy ↦ hy.2)
    Real.volume_singleton

/-- Every continuous graph boundary `epigraphBoundary g` on $[0, \infty)$ has zero circular
Lebesgue measure. -/
theorem circularLebesgue_epigraphBoundary_eq_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    circularLebesgue (epigraphBoundary g) = 0 :=
  withDensity_absolutelyContinuous _ _ <|
    Measure.restrict_le_self.absolutelyContinuous (volume_epigraphBoundary_eq_zero hg)

end EpigraphGaussGreen

/-! ### 2. One-sided profile calculus on $[0, \infty)$ -/

section ProfileCalculus

/-- Algebraic identity $z^{3/2} = z \sqrt{z}$ for $z > 0$. -/
theorem rpow_three_halves {z : ℝ} (hz : 0 < z) :
    z ^ ((3 : ℝ) / 2) = z * Real.sqrt z := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- One-sided Fundamental Theorem of Calculus for `u ↦ ∫ t in 0..u, f t` on $[0, \infty)$. -/
theorem hasDerivWithinAt_intervalIntegral_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (f x) (Ici 0) x := by
  set g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg : Continuous g := hf.comp_continuous (continuous_id.max continuous_const)
    fun t ↦ le_max_right t 0
  have hd : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have heq : ∀ u ∈ Ici (0 : ℝ), (∫ t in (0 : ℝ)..u, f t) = ∫ t in (0 : ℝ)..u, g t := by
    intro u hu
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hu] at ht
    simp [g, max_eq_left ht.1]
  simpa [g, max_eq_left hx] using hd.hasDerivWithinAt.congr heq (heq x hx)

/-- Continuity of `u ↦ ∫ t in 0..u, f t` on $[0, \infty)$ for continuous `f` on $[0, \infty)$. -/
theorem continuousOn_intervalIntegral_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (Ici 0) :=
  fun _ hx ↦ (hasDerivWithinAt_intervalIntegral_Ici hf hx).continuousWithinAt

/-- Right-hand difference-quotient limit $\lim_{x \to 0^+} f(x)/x = f'(0^+)$ when $f(0) = 0$. -/
theorem tendsto_div_nhdsGT_zero {f : ℝ → ℝ} {f' : ℝ} (hf0 : f 0 = 0)
    (hd : HasDerivWithinAt f f' (Ici 0) 0) :
    Tendsto (fun x ↦ f x / x) (𝓝[>] 0) (𝓝 f') := by
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
    (hd.mono Ioi_subset_Ici_self)
  exact hsl.congr fun x ↦ by simp [slope_def_field, hf0]

/-- One-sided derivative of `bSlope b` on $[0, \infty)$ equals `bCurv b x` for $C^2([0, \infty))$
profiles. -/
theorem hasDerivWithinAt_bSlope {b : ℝ → ℝ} (hb : ContDiffOn ℝ 2 b (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : HasDerivWithinAt (bSlope b) (bCurv b x) (Ici 0) x := by
  have hd1 : ContDiffOn ℝ 1 (bSlope b) (Ici 0) :=
    hb.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  exact derivWithin_bSlope b x ▸ (hd1.differentiableOn one_ne_zero x hx).hasDerivWithinAt

/-- Continuity of `bCurv b` on $[0, \infty)$ for $C^2([0, \infty))$ profiles. -/
theorem continuousOn_bCurv {b : ℝ → ℝ} (hb : ContDiffOn ℝ 2 b (Ici 0)) :
    ContinuousOn (bCurv b) (Ici 0) := by
  have hd1 : ContDiffOn ℝ 1 (bSlope b) (Ici 0) :=
    hb.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  exact (hd1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).congr
    fun x _ ↦ (derivWithin_bSlope b x).symm

/-- A $C^1([0, \infty))$ profile starting at `b 0 = 0` with nonnegative slope is nonnegative on
$[0, \infty)$. -/
theorem b_nonneg {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (hb0 : b 0 = 0)
    (hb_nn : ∀ x ≥ 0, 0 ≤ bSlope b x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ b x := by
  have hmono : MonotoneOn b (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hb.continuousOn
      ((hb.differentiableOn one_ne_zero).mono interior_subset) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hb_nn t ht.le
  simpa [hb0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

/-- A $C^1([0, \infty))$ profile starting at `b 0 = 0` with strictly positive slope is strictly
positive for all $x > 0$. -/
theorem b_pos {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (hb0 : b 0 = 0)
    (hb_pos : ∀ x ≥ 0, 0 < bSlope b x) {x : ℝ} (hx : 0 < x) : 0 < b x := by
  have hmono : StrictMonoOn b (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hb.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hb_pos t ht.le
  simpa [hb0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

end ProfileCalculus

end Papers.arxiv_2508_16909
end

