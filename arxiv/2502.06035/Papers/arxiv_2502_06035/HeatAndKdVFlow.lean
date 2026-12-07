module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
import Papers.arxiv_2502_06035.CurveEvolution
import Papers.arxiv_2502_06035.LightConeGeometry
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light-Cone Heat Flow, Li-Yau Harnack Inequality, and Third-Order KdV Curvature Flow

This module formalizes the shrinking-circle heat-flow solution, the light-cone heat flow evolution
equations, monotonicity of the spatial minimum of `k = -k_g`, the Li-Yau differential Harnack
inequality, and the third-order non-stretching KdV curvature flow together with its first three
periodic conservation laws under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.shrinkingCircle_isLightConeHeatFlow`,
  `Papers.arxiv_2502_06035.shrinkingCircle_isClosedLightConeHeatFlow`,
  `Papers.arxiv_2502_06035.shrinkingCircle_neg_kg_pos`: shrinking circular curves
  `(√(-t), √(-t) cos θ, √(-t) sin θ)` on `(-∞, 0)` solving the light-cone heat flow with
  `k_g = 1 / (2 t)`.
* `Papers.arxiv_2502_06035.heatFlow_deriv_g_div`,
  `Papers.arxiv_2502_06035.heatFlow_deriv_kg`,
  `Papers.arxiv_2502_06035.heatFlow_deriv_g_div_neg_kg`,
  `Papers.arxiv_2502_06035.heatFlow_deriv_neg_kg`,
  `Papers.arxiv_2502_06035.heatFlow_deriv_arcDeriv`: metric, curvature, and commutator
  evolution equations for the light-cone heat flow.
* `Papers.arxiv_2502_06035.closedHeatFlow_neg_kg_bddBelow_and_exists_min`,
  `Papers.arxiv_2502_06035.closedHeatFlow_inf_neg_kg_monotoneOn`: monotonicity of
  `t ↦ ⨅ p, -kg p t` along closed light-cone heat flows.
* `Papers.arxiv_2502_06035.harnackQuantity_arcDeriv2_eq`,
  `Papers.arxiv_2502_06035.heatFlow_deriv_neg_kg_eq_harnackQuantity`,
  `Papers.arxiv_2502_06035.heatFlow_harnackDifferential_eq`,
  `Papers.arxiv_2502_06035.heatFlow_harnackQuantity_deriv`,
  `Papers.arxiv_2502_06035.closedHeatFlow_harnackQuantity_ge`,
  `Papers.arxiv_2502_06035.closedHeatFlow_harnack_inequality`: evolution equation for the
  Harnack quantity `Q` and the Li-Yau Harnack inequality on closed light-cone heat flows.
* `Papers.arxiv_2502_06035.nonstretching_curveFlow_U_add_arcDeriv_W_eq_zero`,
  `Papers.arxiv_2502_06035.thirdOrderFlow_deriv_g`,
  `Papers.arxiv_2502_06035.thirdOrderFlow_deriv_kg`,
  `Papers.arxiv_2502_06035.thirdOrderFlow_deriv_integral_g`,
  `Papers.arxiv_2502_06035.thirdOrderFlow_deriv_integral_kg`,
  `Papers.arxiv_2502_06035.thirdOrderFlow_deriv_integral_kg_sq`,
  `Papers.arxiv_2502_06035.thirdOrderFlow_unitSpeed_conservation_laws`,
  `Papers.arxiv_2502_06035.unitCircle_isThirdOrderCurvatureFlow`: third-order KdV curvature flow
  equations, periodic conservation laws, and a unit-speed periodic witness.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 1 (Example 1.1 at lines 241–250, Theorem 1.2 at
  lines 255–260, and equations (1.2) and (1.3) at lines 236–238 and 263–265), Section 3.1
  (equation (3.3) at lines 737–739, Lemma 3.2 at lines 740–743, and the proof of Theorem 1.2 at
  lines 744–789), and Section 3.2 (third-order KdV flow and periodic conservation laws at lines
  790–807).

## Formalization Notes

* Lemma 3.2 (`cfc250204.tex:740-743`) and Theorem 1.2 (`cfc250204.tex:255-260`) are stated in the
  source text without explicitly specifying closedness, while the Section 3.1 proofs rely on the
  compact maximum principle (`cfc250204.tex:740-789`). Both `closedHeatFlow_inf_neg_kg_monotoneOn`
  and `closedHeatFlow_harnack_inequality` make this closedness / spatial `L`-periodicity
  assumption explicit via `IsClosedLightConeHeatFlow` (modeling closed curves on `AddCircle L`).
-/

public section

namespace Papers.arxiv_2502_06035

open MeasureTheory Real Set
open scoped ContDiff Interval Topology

/-! ### 1. Calculus, periodicity, and parabolic extremum helpers -/

private theorem IsLightConeCurveFlow.mono {I₁ I₂ J₁ J₂ : Set ℝ}
    {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I₂ J₂ r T Y g kg U W) (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂) :
    IsLightConeCurveFlow I₁ J₁ r T Y g kg U W :=
  let hsub : I₁ ×ˢ J₁ ⊆ I₂ ×ˢ J₂ := prod_mono hI hJ
  { contDiffOn_r := hf.contDiffOn_r.mono hsub
    contDiffOn_T := hf.contDiffOn_T.mono hsub
    contDiffOn_Y := hf.contDiffOn_Y.mono hsub
    contDiffOn_g := hf.contDiffOn_g.mono hsub
    contDiffOn_kg := hf.contDiffOn_kg.mono hsub
    contDiffOn_U := hf.contDiffOn_U.mono hsub
    contDiffOn_W := hf.contDiffOn_W.mono hsub
    mem_cone := fun p hp t ht ↦ hf.mem_cone p (hI hp) t (hJ ht)
    g_pos := fun p hp t ht ↦ hf.g_pos p (hI hp) t (hJ ht)
    inner_T_self := fun p hp t ht ↦ hf.inner_T_self p (hI hp) t (hJ ht)
    inner_Y_self := fun p hp t ht ↦ hf.inner_Y_self p (hI hp) t (hJ ht)
    inner_r_T := fun p hp t ht ↦ hf.inner_r_T p (hI hp) t (hJ ht)
    inner_T_Y := fun p hp t ht ↦ hf.inner_T_Y p (hI hp) t (hJ ht)
    inner_r_Y := fun p hp t ht ↦ hf.inner_r_Y p (hI hp) t (hJ ht)
    deriv_p_r := fun p hp t ht ↦ hf.deriv_p_r p (hI hp) t (hJ ht)
    deriv_p_T := fun p hp t ht ↦ hf.deriv_p_T p (hI hp) t (hJ ht)
    deriv_p_Y := fun p hp t ht ↦ hf.deriv_p_Y p (hI hp) t (hJ ht)
    deriv_t_r := fun p hp t ht ↦ hf.deriv_t_r p (hI hp) t (hJ ht) }

private theorem hasDerivAt_fst_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ interior I) (ht : t ∈ J) :
    HasDerivAt (fun q ↦ f q t) (deriv (fun q ↦ f q t) p) p := by
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ f q t) I :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq, ht⟩)
  exact ((hcomp.contDiffAt (mem_interior_iff_mem_nhds.mp hp)).differentiableAt
    (by simp)).hasDerivAt

private theorem hasDerivAt_snd_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ I) (ht : t ∈ interior J) :
    HasDerivAt (fun τ ↦ f p τ) (deriv (fun τ ↦ f p τ) t) t := by
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ ↦ f p τ) J :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun τ hτ ↦ ⟨hp, hτ⟩)
  exact ((hcomp.contDiffAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
    (by simp)).hasDerivAt

private theorem hasDerivAt_fst_arcDeriv {I J : Set ℝ} {g f : ℝ → ℝ → ℝ} {p t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ interior I) (ht : t ∈ J) (hg : g p t ≠ 0) :
    HasDerivAt (fun q ↦ f q t) (g p t * arcDeriv g f p t) p := by
  have h := hasDerivAt_fst_of_contDiffOn hf hp ht
  convert h using 1
  simp only [arcDeriv_apply, smul_eq_mul]
  field_simp [hg]

private theorem continuous_fst_slice {J : Set ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (univ ×ˢ J)) (ht : t ∈ J) :
    Continuous (fun p ↦ f p t) :=
  continuousOn_univ.mp <|
    hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, ht⟩

private theorem contDiffOn_deriv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E} (v : ℝ × ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) x v)
      (interior I ×ˢ interior J) := by
  have hopen : IsOpen (interior I ×ˢ interior J) := isOpen_interior.prod isOpen_interior
  have hf_int : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (interior I ×ˢ interior J) :=
    hf.mono (prod_mono interior_subset interior_subset)
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry f)) (interior I ×ˢ interior J) :=
    fun x hx ↦ ((hf_int.contDiffAt (hopen.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).contDiffWithinAt
  exact (ContinuousLinearMap.apply ℝ E v).contDiff.comp_contDiffOn hfd

private theorem contDiffOn_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p t ↦ deriv (fun q ↦ f q t) p))
      (interior I ×ˢ interior J) := by
  have hopen : IsOpen (interior I ×ˢ interior J) := isOpen_interior.prod isOpen_interior
  have hf_int := hf.mono (prod_mono interior_subset interior_subset)
  refine (contDiffOn_deriv_dir ((1 : ℝ), (0 : ℝ)) hf).congr fun x hx ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) x :=
    (hf_int.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hpath : HasDerivAt (fun q : ℝ ↦ (q, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x.1 hpath).deriv

private theorem contDiffOn_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p t ↦ deriv (fun τ ↦ f p τ) t))
      (interior I ×ˢ interior J) := by
  have hopen : IsOpen (interior I ×ˢ interior J) := isOpen_interior.prod isOpen_interior
  have hf_int := hf.mono (prod_mono interior_subset interior_subset)
  refine (contDiffOn_deriv_dir ((0 : ℝ), (1 : ℝ)) hf).congr fun x hx ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) x :=
    (hf_int.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hpath : HasDerivAt (fun τ : ℝ ↦ (x.1, τ)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x.2 hpath).deriv

private theorem contDiffOn_arcDeriv_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (I ×ˢ J))
    (hg0 : ∀ p ∈ I, ∀ t ∈ J, g p t ≠ 0)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (arcDeriv g f)) (I ×ˢ J) := by
  have hginv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹) (I ×ˢ J) :=
    hg.inv fun x hx ↦ hg0 x.1 hx.1 x.2 hx.2
  have hfp : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p t ↦ deriv (fun q ↦ f q t) p)) (I ×ˢ J) := by
    simpa only [hI.interior_eq, hJ.interior_eq] using contDiffOn_deriv_fst hf
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹ • deriv (fun q ↦ f q x.2) x.1) (I ×ˢ J) :=
    hginv.smul hfp
  refine hprod.congr fun x _ ↦ ?_
  simp only [Function.uncurry, arcDeriv_apply]

private theorem contDiffOn_arcDeriv_univ_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : Set ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E}
    (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ J))
    (hg0 : ∀ p, ∀ t ∈ J, g p t ≠ 0)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (univ ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (arcDeriv g f)) (univ ×ˢ J) := by
  have hud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ J) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hJ
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fderivWithin ℝ (Function.uncurry f) (univ ×ˢ J)) (univ ×ˢ J) :=
    hf.fderivWithin hud (by simp)
  have heval : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry f) (univ ×ˢ J) x (1, 0)) (univ ×ˢ J) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd
  have hfp : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p t ↦ deriv (fun q ↦ f q t) p)) (univ ×ˢ J) := by
    refine heval.congr fun x hx ↦ ?_
    rcases x with ⟨p, t⟩
    have hfdw := (hf.differentiableOn (by simp) (p, t) hx).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun q : ℝ ↦ (q, t)) (1, (0 : ℝ)) univ p :=
      ((hasDerivAt_id p).prodMk (hasDerivAt_const p t)).hasDerivWithinAt
    have hmaps : MapsTo (fun q : ℝ ↦ (q, t)) univ (univ ×ˢ J) := fun _ _ ↦ ⟨trivial, hx.2⟩
    exact ((hfdw.comp_hasDerivWithinAt p hpath hmaps).hasDerivAt Filter.univ_mem).deriv
  have hginv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹) (univ ×ˢ J) :=
    hg.inv fun x hx ↦ hg0 x.1 x.2 hx.2
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹ • deriv (fun q ↦ f q x.2) x.1) (univ ×ˢ J) :=
    hginv.smul hfp
  refine hprod.congr fun x _ ↦ ?_
  simp only [Function.uncurry, arcDeriv_apply]

private theorem arcDeriv_neg {g a : ℝ → ℝ → ℝ} {p t : ℝ} :
    arcDeriv g (fun q τ ↦ -a q τ) p t = -arcDeriv g a p t := by
  simp only [arcDeriv_apply, smul_eq_mul, deriv.fun_neg]
  ring

private theorem periodic_arcDeriv {g f : ℝ → ℝ → ℝ} {P t : ℝ}
    (hg : Function.Periodic (fun p ↦ g p t) P) (hf : Function.Periodic (fun p ↦ f p t) P) :
    Function.Periodic (fun p ↦ arcDeriv g f p t) P := by
  intro p
  have hcomp : (fun q ↦ f (q + P) t) = fun q ↦ f q t := funext hf
  have hder : deriv (fun q ↦ f q t) (p + P) = deriv (fun q ↦ f q t) p := by
    have h := deriv_comp_add_const (fun q ↦ f q t) P p
    rw [hcomp] at h
    exact h.symm
  simp only [arcDeriv_apply, smul_eq_mul, hg p, hder]

private theorem exists_mem_Icc_eq_of_periodic {h : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hper : Function.Periodic h L) (p : ℝ) : ∃ q ∈ Icc 0 L, h q = h p := by
  let n : ℤ := ⌊p / L⌋
  refine ⟨p - n * L, ⟨?_, ?_⟩, ?_⟩
  · have hmul : (n : ℝ) * L ≤ p := (le_div_iff₀ hL).mp (Int.floor_le (p / L))
    linarith
  · have hmul : p < ((n : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (p / L))
    linarith
  · have h1 := hper.int_mul n (p - n * L)
    have hsub : p - (n : ℝ) * L + (n : ℝ) * L = p := by ring
    rw [hsub] at h1
    exact h1.symm

private theorem periodic_bddBelow_and_exists_eq_iInf {h : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hcont : Continuous h) (hper : Function.Periodic h L) :
    BddBelow (Set.range h) ∧ ∃ p ∈ Icc 0 L, h p = ⨅ q, h q := by
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hcont.continuousOn
  have hlb : ∀ q, h p₀ ≤ h q := by
    intro q
    obtain ⟨q', hq'_mem, hq'_eq⟩ := exists_mem_Icc_eq_of_periodic hL hper q
    rw [← hq'_eq]
    exact hp₀_min hq'_mem
  have hbdd : BddBelow (Set.range h) := ⟨h p₀, by rintro _ ⟨q, rfl⟩; exact hlb q⟩
  exact ⟨hbdd, p₀, hp₀_mem, le_antisymm (le_ciInf hlb) (ciInf_le hbdd p₀)⟩

private theorem contDiff_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ fderiv ℝ f y 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hf.fderiv_right (m := (⊤ : ℕ∞))
      (by simp))
  have heq : (fun y : ℝ ↦ fderiv ℝ f y 1) = deriv f := by
    ext y
    exact ((hf.differentiable (by simp) y).hasFDerivAt.hasDerivAt).deriv.symm
  rwa [heq] at hfd

private theorem arcDeriv_spatial_min {J : Set ℝ} {g f : ℝ → ℝ → ℝ} {p t : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ J))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (univ ×ˢ J))
    (ht : t ∈ J) (hg_pos : 0 < g p t) (hmin : ∀ q, f p t ≤ f q t) :
    arcDeriv g f p t = 0 ∧ 0 ≤ arcDeriv g (arcDeriv g f) p t := by
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ f q t) := contDiffOn_univ.mp <|
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, ht⟩
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ g q t) := contDiffOn_univ.mp <|
    hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, ht⟩
  have hloc : IsLocalMin (fun q ↦ f q t) p := Filter.Eventually.of_forall hmin
  have hfp0 : deriv (fun q ↦ f q t) p = 0 := hloc.deriv_eq_zero
  have hf'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (fun q ↦ f q t)) := contDiff_deriv_of_contDiff hf_cd
  have hfpp : 0 ≤ deriv (deriv (fun q ↦ f q t)) p := by
    by_contra hlt
    push Not at hlt
    have hfd : HasDerivAt (deriv (fun q ↦ f q t)) (deriv (deriv (fun q ↦ f q t)) p) p :=
      (hf'_cd.differentiable (by simp) p).hasDerivAt
    have hslope : Filter.Tendsto
        (fun s ↦ s⁻¹ * (deriv (fun q ↦ f q t) (p + s) - deriv (fun q ↦ f q t) p))
        (𝓝[>] 0) (𝓝 (deriv (deriv (fun q ↦ f q t)) p)) := by
      simpa [smul_eq_mul] using hfd.tendsto_slope_zero_right
    have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv (fun q ↦ f q t) (p + s) < 0 := by
      filter_upwards [hslope.eventually (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs hpos
      rw [hfp0, sub_zero] at hs
      have hinv : 0 < s⁻¹ := inv_pos.mpr hpos
      nlinarith
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev_neg
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun q ↦ f q t)
      (deriv (fun q ↦ f q t)) (by linarith : p < p + δ / 2) hf_cd.continuous.continuousOn
      fun y _ ↦ (hf_cd.differentiable (by simp) y).hasDerivAt
    have hc_neg : deriv (fun q ↦ f q t) c < 0 := by
      have h1 := hδ ⟨sub_pos.mpr hc_mem.1, by linarith [hc_mem.2]⟩
      have hEq : p + (c - p) = c := by ring
      rwa [hEq] at h1
    have hnonneg : 0 ≤ (f (p + δ / 2) t - f p t) / (p + δ / 2 - p) :=
      div_nonneg (sub_nonneg.mpr (hmin (p + δ / 2))) (by linarith)
    linarith
  refine ⟨by simp [arcDeriv_apply, hfp0], ?_⟩
  have hginv_d : DifferentiableAt ℝ (fun q ↦ (g q t)⁻¹) p :=
    (hg_cd.differentiable (by simp) p).inv hg_pos.ne'
  have hfp_d : DifferentiableAt ℝ (fun q ↦ deriv (fun x ↦ f x t) q) p :=
    hf'_cd.differentiable (by simp) p
  have hmul : deriv (fun q ↦ arcDeriv g f q t) p =
      (g p t)⁻¹ * deriv (deriv (fun x ↦ f x t)) p := by
    have hfun : (fun q ↦ arcDeriv g f q t) =
        (fun q ↦ (g q t)⁻¹ * deriv (fun x ↦ f x t) q) := by
      ext q; simp [arcDeriv_apply]
    rw [hfun, deriv_fun_mul hginv_d hfp_d, hfp0, mul_zero, zero_add]
  rw [arcDeriv_apply, smul_eq_mul, hmul]
  positivity

private theorem deriv_nonpos_of_left_min {h : ℝ → ℝ} {d t₁ t₂ : ℝ}
    (hd : HasDerivAt h d t₂) (ht : t₁ < t₂) (hmin : ∀ τ ∈ Ioo t₁ t₂, h t₂ ≤ h τ) :
    d ≤ 0 := by
  have hslope : Filter.Tendsto (fun s ↦ s⁻¹ * (h (t₂ + s) - h t₂)) (𝓝[<] 0) (𝓝 d) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero_left
  have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), s⁻¹ * (h (t₂ + s) - h t₂) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ht)] with s hs
    have hnum : 0 ≤ h (t₂ + s) - h t₂ :=
      sub_nonneg.mpr (hmin (t₂ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hinv : s⁻¹ ≤ 0 := (inv_neg''.mpr hs.2).le
    nlinarith
  exact le_of_tendsto hslope hev

private theorem hasDerivAt_intervalIntegral_of_contDiffOn {J : Set ℝ} {Φ : ℝ → ℝ → ℝ}
    {P t : ℝ} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (univ ×ˢ J))
    (ht : t ∈ interior J) :
    HasDerivAt (fun τ ↦ ∫ p in (0 : ℝ)..P, Φ p τ)
      (∫ p in (0 : ℝ)..P, deriv (fun τ ↦ Φ p τ) t) t := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
  set r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hcball : Metric.closedBall t r ⊆ interior J :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball
  have hΦt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p τ ↦ deriv (fun σ ↦ Φ p σ) τ))
      (univ ×ˢ interior J) := by
    simpa only [interior_univ] using contDiffOn_deriv_snd hΦ
  have hK_sub : uIcc 0 P ×ˢ Metric.closedBall t r ⊆ (univ : Set ℝ) ×ˢ interior J :=
    prod_mono (subset_univ _) hcball
  obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_uIcc.prod (isCompact_closedBall t r)).exists_isMaxOn
    ⟨(0, t), left_mem_uIcc, Metric.mem_closedBall_self hr_pos.le⟩
    (hΦt_cd.continuousOn.mono hK_sub).norm
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun p ↦ Φ p τ) (volume.restrict (uIoc 0 P)) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with τ hτ
    exact (continuous_fst_slice hΦ (interior_subset hτ)).aestronglyMeasurable
  have h_bound : ∀ᵐ p ∂volume, p ∈ uIoc 0 P → ∀ τ ∈ Metric.ball t r,
      ‖deriv (fun σ ↦ Φ p σ) τ‖ ≤ ‖deriv (fun σ ↦ Φ x₀.1 σ) x₀.2‖ :=
    Filter.Eventually.of_forall fun p hp τ hτ ↦
      isMaxOn_iff.mp hx₀_max (p, τ) ⟨uIoc_subset_uIcc hp, Metric.ball_subset_closedBall hτ⟩
  have h_diff : ∀ᵐ p ∂volume, p ∈ uIoc 0 P → ∀ τ ∈ Metric.ball t r,
      HasDerivAt (fun σ ↦ Φ p σ) (deriv (fun σ ↦ Φ p σ) τ) τ :=
    Filter.Eventually.of_forall fun p _ τ hτ ↦
      hasDerivAt_snd_of_contDiffOn hΦ (p := p) trivial (hcball (Metric.ball_subset_closedBall hτ))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hr_pos) hF_meas
    ((continuous_fst_slice hΦ (interior_subset ht)).intervalIntegrable 0 P)
    (continuous_fst_slice hΦt_cd ht).aestronglyMeasurable
    h_bound intervalIntegrable_const h_diff).2

private theorem constCircle_polar_identities {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    polarTangent (fun _ ↦ c) θ = vec3 0 (-sin θ) (cos θ) ∧
      polarNullNormal (fun _ ↦ c) θ = (2 * c)⁻¹ • vec3 (-1) (cos θ) (sin θ) ∧
      polarCurvature (fun _ ↦ c) θ = -(1 / (2 * c ^ 2)) := by
  have h0 : deriv (fun _ : ℝ ↦ c) θ = 0 := deriv_const θ c
  have h00 : deriv (deriv (fun _ : ℝ ↦ c)) θ = 0 := by
    have : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := funext fun x ↦ deriv_const x c
    rw [this]; exact deriv_const θ 0
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [polarTangent_apply, h0, vec3_zero, vec3_one, vec3_two] <;>
      field_simp [hc.ne']
  · ext i; fin_cases i <;>
      simp [polarNullNormal_apply, h0, vec3_zero, vec3_one, vec3_two]
  · simp only [polarCurvature_apply, h0, h00]
    field_simp [hc.ne']
    ring

/-! ### 2. Shrinking circular solution of the light-cone heat flow -/

/-- The shrinking circular curves `r(θ, t) = (√(-t), √(-t) cos θ, √(-t) sin θ)` on `(-∞, 0)`
solve the light-cone heat flow `∂_t r = k_g r` with speed `g = √(-t)` and curvature
`k_g = 1 / (2 t)`. -/
theorem shrinkingCircle_isLightConeHeatFlow :
    IsLightConeCurveFlow univ (Iio 0)
      (fun θ t ↦ lightConePolar √(-t) θ)
      (fun θ _ ↦ vec3 0 (-sin θ) (cos θ))
      (fun θ t ↦ (2 * √(-t))⁻¹ • vec3 (-1) (cos θ) (sin θ))
      (fun _ t ↦ √(-t))
      (fun _ t ↦ 1 / (2 * t))
      (fun _ t ↦ 1 / (2 * t))
      (fun _ _ ↦ 0) := by
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ √(-x.2)) (univ ×ˢ Iio 0) := by
    intro x hx
    have hx2 : x.2 < 0 := hx.2
    exact ((Real.contDiffAt_sqrt (by linarith)).comp x contDiffAt_snd.neg).contDiffWithinAt
  have hcos_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ cos x.1) (univ ×ˢ Iio 0) :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffOn
  have hsin_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ sin x.1) (univ ×ˢ Iio 0) :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hkg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (1 : ℝ) / (2 * x.2)) (univ ×ˢ Iio 0) :=
    contDiffOn_const.div (contDiffOn_const.mul contDiff_snd.contDiffOn)
      fun x hx ↦ mul_ne_zero two_ne_zero (ne_of_lt hx.2)
  have hkg_eq : ∀ t : ℝ, t < 0 → -(1 / (2 * √(-t) ^ 2)) = 1 / (2 * t) := by
    intro t ht
    rw [Real.sq_sqrt (neg_pos.mpr ht).le]
    field_simp [ht.ne]
  have hframe : ∀ θ : ℝ, ∀ t ∈ Iio (0 : ℝ),
      lorentzInner3 (vec3 0 (-sin θ) (cos θ)) (vec3 0 (-sin θ) (cos θ)) = 1 ∧
      lorentzInner3 ((2 * √(-t))⁻¹ • vec3 (-1) (cos θ) (sin θ))
        ((2 * √(-t))⁻¹ • vec3 (-1) (cos θ) (sin θ)) = 0 ∧
      lorentzInner3 (lightConePolar √(-t) θ) (vec3 0 (-sin θ) (cos θ)) = 0 ∧
      lorentzInner3 (vec3 0 (-sin θ) (cos θ))
        ((2 * √(-t))⁻¹ • vec3 (-1) (cos θ) (sin θ)) = 0 ∧
      lorentzInner3 (lightConePolar √(-t) θ)
        ((2 * √(-t))⁻¹ • vec3 (-1) (cos θ) (sin θ)) = 1 := by
    intro θ t ht
    have hpos : 0 < √(-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have hid := constCircle_polar_identities hpos θ
    have hrel := polarFrame_inner_relations (ψ := fun _ ↦ √(-t)) (θ := θ) hpos.ne'
    simpa only [hid.1, hid.2.1] using hrel
  refine
    { contDiffOn_r := ?_
      contDiffOn_T := ?_
      contDiffOn_Y := ?_
      contDiffOn_g := hsqrt_cd
      contDiffOn_kg := hkg_cd
      contDiffOn_U := hkg_cd
      contDiffOn_W := contDiffOn_const
      mem_cone := fun θ _ t ht ↦
        lightConePolar_mem_rightLightCone (Real.sqrt_pos.mpr (neg_pos.mpr ht)) θ
      g_pos := fun _ _ t ht ↦ Real.sqrt_pos.mpr (neg_pos.mpr ht)
      inner_T_self := fun θ _ t ht ↦ (hframe θ t ht).1
      inner_Y_self := fun θ _ t ht ↦ (hframe θ t ht).2.1
      inner_r_T := fun θ _ t ht ↦ (hframe θ t ht).2.2.1
      inner_T_Y := fun θ _ t ht ↦ (hframe θ t ht).2.2.2.1
      inner_r_Y := fun θ _ t ht ↦ (hframe θ t ht).2.2.2.2
      deriv_p_r := fun θ _ t ht ↦ ?_
      deriv_p_T := fun θ _ t ht ↦ ?_
      deriv_p_Y := fun θ _ t ht ↦ ?_
      deriv_t_r := fun θ _ t ht ↦ ?_ }
  · refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hsqrt_cd.congr fun x _ ↦ lightConePolar_zero _ _
    · exact (hsqrt_cd.mul hcos_cd).congr fun x _ ↦ lightConePolar_one _ _
    · exact (hsqrt_cd.mul hsin_cd).congr fun x _ ↦ lightConePolar_two _ _
  · refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_const.congr fun x _ ↦ vec3_zero _ _ _
    · exact hsin_cd.neg.congr fun x _ ↦ vec3_one _ _ _
    · exact hcos_cd.congr fun x _ ↦ vec3_two _ _ _
  · have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (2 * √(-x.2))⁻¹) (univ ×ˢ Iio 0) :=
      (contDiffOn_const.mul hsqrt_cd).inv fun x hx ↦
        mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hx.2)).ne'
    have hvec : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ vec3 (-1) (cos x.1) (sin x.1))
        (univ ×ˢ Iio 0) := by
      refine contDiffOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact contDiffOn_const.congr fun x _ ↦ vec3_zero _ _ _
      · exact hcos_cd.congr fun x _ ↦ vec3_one _ _ _
      · exact hsin_cd.congr fun x _ ↦ vec3_two _ _ _
    exact hinv.smul hvec
  · have hpos : 0 < √(-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have hd := hasDerivAt_lightConePolar_polarTangent (ψ := fun _ ↦ √(-t)) (θ := θ)
      (differentiableAt_const _) hpos.ne'
    rw [(constCircle_polar_identities hpos θ).1] at hd
    exact hd.deriv
  · have hpos : 0 < √(-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have hdd : DifferentiableAt ℝ (deriv (fun _ : ℝ ↦ √(-t))) θ := by
      have : deriv (fun _ : ℝ ↦ √(-t)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ deriv_const x _
      rw [this]; exact differentiableAt_const _
    have hd := polarTangent_hasDerivAt (ψ := fun _ ↦ √(-t)) (θ := θ)
      (differentiableAt_const _) hdd hpos.ne'
    have hfun : polarTangent (fun _ ↦ √(-t)) = fun q ↦ vec3 0 (-sin q) (cos q) :=
      funext fun q ↦ (constCircle_polar_identities hpos q).1
    have hid := constCircle_polar_identities hpos θ
    rw [hfun, hid.2.1, hid.2.2, hkg_eq t ht] at hd
    exact hd.deriv
  · have hpos : 0 < √(-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have hdd : DifferentiableAt ℝ (deriv (fun _ : ℝ ↦ √(-t))) θ := by
      have : deriv (fun _ : ℝ ↦ √(-t)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ deriv_const x _
      rw [this]; exact differentiableAt_const _
    have hd := polarNullNormal_hasDerivAt (ψ := fun _ ↦ √(-t)) (θ := θ)
      (differentiableAt_const _) hdd hpos.ne'
    have hfun : polarNullNormal (fun _ ↦ √(-t)) =
        fun q ↦ (2 * √(-t))⁻¹ • vec3 (-1) (cos q) (sin q) :=
      funext fun q ↦ (constCircle_polar_identities hpos q).2.1
    have hid := constCircle_polar_identities hpos θ
    rw [hfun, hid.1, hid.2.2, hkg_eq t ht] at hd
    exact hd.deriv
  · have ht0 : t < 0 := ht
    have hsq : √(-t) ^ 2 = -t := Real.sq_sqrt (neg_pos.mpr ht0).le
    have hpos : 0 < √(-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht0)
    have hdt : HasDerivAt (fun τ ↦ √(-τ)) (1 / (2 * t) * √(-t)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun τ ↦ √(-τ)) (1 / (2 * √(-t)) * (-1)) t :=
        (Real.hasDerivAt_sqrt (by linarith : -t ≠ 0)).comp t h1
      have hval : 1 / (2 * √(-t)) * (-1) = 1 / (2 * t) * √(-t) := by
        field_simp [ht0.ne, hpos.ne']
        linarith [hsq]
      rwa [hval] at h2
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · simpa [lightConePolar_zero] using hdt
    · simpa [lightConePolar_one, mul_assoc] using hdt.mul_const (cos θ)
    · simpa [lightConePolar_two, mul_assoc] using hdt.mul_const (sin θ)

/-- On every interval `[t₀, T_max)` with `t₀ < T_max ≤ 0`, the shrinking circular curves define a
closed `2 π`-periodic light-cone heat flow. -/
theorem shrinkingCircle_isClosedLightConeHeatFlow {t₀ T_max : ℝ}
    (ht₀ : t₀ < T_max) (hT : T_max ≤ 0) :
    IsClosedLightConeHeatFlow (2 * π) t₀ T_max
      (fun θ t ↦ lightConePolar √(-t) θ)
      (fun θ _ ↦ vec3 0 (-sin θ) (cos θ))
      (fun θ t ↦ (2 * √(-t))⁻¹ • vec3 (-1) (cos θ) (sin θ))
      (fun _ t ↦ √(-t))
      (fun _ t ↦ 1 / (2 * t)) :=
  { period_pos := Real.two_pi_pos
    time_lt := ht₀
    flow := shrinkingCircle_isLightConeHeatFlow.mono Subset.rfl
      fun _ ht ↦ lt_of_lt_of_le ht.2 hT
    periodic_r := fun _ _ θ ↦ by
      ext i; fin_cases i <;>
        simp [lightConePolar_zero, lightConePolar_one, lightConePolar_two,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
    periodic_g := fun _ _ _ ↦ rfl
    periodic_kg := fun _ _ _ ↦ rfl }

/-- Along the shrinking circular heat flow on `[t₀, T_max)` with `T_max ≤ 0`, the reversed
curvature `k = -k_g = -1 / (2 t)` is strictly positive. -/
theorem shrinkingCircle_neg_kg_pos {t₀ T_max : ℝ} (hT : T_max ≤ 0)
    (p : ℝ) {t : ℝ} (ht : t ∈ Ico t₀ T_max) :
    0 < -((fun _ τ ↦ (1 : ℝ) / (2 * τ)) p t) := by
  have ht0 : t < 0 := lt_of_lt_of_le ht.2 hT
  have hneg : 0 < -t := neg_pos.mpr ht0
  have hEq : -(1 / (2 * t)) = 1 / (2 * (-t)) := by field_simp [ht0.ne]
  rw [hEq]
  positivity

/-! ### 3. Light-cone heat flow evolution equations and minimum-curvature monotonicity -/

/-- Logarithmic metric evolution equation `g_t / g = k_g` along the light-cone heat flow. -/
theorem heatFlow_deriv_g_div {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0)) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ g p τ) t / g p t = kg p t := by
  simpa [arcDeriv_apply] using curveFlow_deriv_g_div hf hp ht

/-- Curvature evolution equation `(k_g)_t = (k_g)_{ss} - 2 k_g²` along the light-cone heat flow. -/
theorem heatFlow_deriv_kg {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0)) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ kg p τ) t = arcDeriv g (arcDeriv g kg) p t - 2 * kg p t ^ 2 := by
  rw [curveFlow_deriv_kg hf hp ht]
  ring

/-- Metric evolution equation `g_t / g = -k` in terms of `k = -k_g` along the light-cone heat
flow. -/
theorem heatFlow_deriv_g_div_neg_kg {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0)) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ g p τ) t / g p t = -(-kg p t) := by
  rw [heatFlow_deriv_g_div hf hp ht, neg_neg]

/-- Reversed curvature evolution equation `k_t = k_{ss} + 2 k²` for `k = -k_g` along the light-cone
heat flow. -/
theorem heatFlow_deriv_neg_kg {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0)) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ -kg p τ) t =
      arcDeriv g (arcDeriv g (fun q τ ↦ -kg q τ)) p t + 2 * (-kg p t) ^ 2 := by
  rw [deriv.fun_neg, heatFlow_deriv_kg hf hp ht]
  have h1 : arcDeriv g (fun q τ ↦ -kg q τ) = fun q τ ↦ -arcDeriv g kg q τ := by
    ext q τ; exact arcDeriv_neg
  rw [h1, arcDeriv_neg]
  ring

/-- Commutation relation `∂_t (f_s) = (f_t)_s + k • f_s` (`[∂_t, ∂_s] = k ∂_s`) for `k = -k_g`
along the light-cone heat flow. -/
theorem heatFlow_deriv_arcDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0)) {f : ℝ → ℝ → E}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    {p t : ℝ} (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ arcDeriv g f p τ) t =
      arcDeriv g (fun q τ ↦ deriv (fun σ ↦ f q σ) τ) p t + (-kg p t) • arcDeriv g f p t := by
  have hW : arcDeriv g (fun _ _ ↦ (0 : ℝ)) p t = 0 := by simp [arcDeriv_apply]
  rw [curveFlow_deriv_arcDeriv hf hf_cd hp ht, hW, add_zero, sub_eq_add_neg, neg_smul]

/-- At every time slice of a closed light-cone heat flow, the reversed curvature `k = -k_g` is
bounded below and attains its spatial infimum. -/
theorem closedHeatFlow_neg_kg_bddBelow_and_exists_min {L t₀ T_max : ℝ}
    {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (h : IsClosedLightConeHeatFlow L t₀ T_max r T Y g kg) {t : ℝ} (ht : t ∈ Ico t₀ T_max) :
    BddBelow (Set.range (fun p ↦ -kg p t)) ∧ ∃ p, -kg p t = ⨅ q, -kg q t := by
  have hcont : Continuous (fun p ↦ -kg p t) :=
    continuous_fst_slice (f := fun p τ ↦ -kg p τ) h.flow.contDiffOn_kg.neg ht
  have hper : Function.Periodic (fun p ↦ -kg p t) L := fun p ↦ by
    simp [h.periodic_kg t ht p]
  obtain ⟨hbdd, p, _, hp_eq⟩ := periodic_bddBelow_and_exists_eq_iInf h.period_pos hcont hper
  exact ⟨hbdd, p, hp_eq⟩

/-- Lemma 3.2 (`cfc250204.tex:740-743`): along any closed light-cone heat flow on `[t₀, T_max)`
(making the spatial `L`-periodicity / closedness needed by the compact maximum principle
explicit via `IsClosedLightConeHeatFlow`), the spatial minimum curvature `t ↦ ⨅ p, -kg p t` is
nondecreasing. -/
theorem closedHeatFlow_inf_neg_kg_monotoneOn {L t₀ T_max : ℝ}
    {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (h : IsClosedLightConeHeatFlow L t₀ T_max r T Y g kg) :
    MonotoneOn (fun t ↦ ⨅ p, -kg p t) (Ico t₀ T_max) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · exact le_rfl
  let k : ℝ → ℝ → ℝ := fun p t ↦ -kg p t
  have hk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (univ ×ˢ Ico t₀ T_max) :=
    h.flow.contDiffOn_kg.neg
  have hk_per : ∀ t ∈ Ico t₀ T_max, Function.Periodic (fun p ↦ k p t) L :=
    fun t ht p ↦ by simp [k, h.periodic_kg t ht p]
  have hsub : Icc t₁ t₂ ⊆ Ico t₀ T_max :=
    fun t ht ↦ ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩
  have hpoint : ∀ p : ℝ, ∀ ε > 0, (⨅ q, k q t₁) ≤ k p t₂ + ε * (t₂ - t₁) := by
    intro p ε hε
    let F : ℝ → ℝ → ℝ := fun q t ↦ k q t + ε * (t - t₁)
    have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 L ×ˢ Icc t₁ t₂) :=
      (hk_cd.continuousOn.mono (prod_mono (subset_univ _) hsub)).add
        (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
    obtain ⟨⟨pStar, tStar⟩, hmem, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(0, t₁), left_mem_Icc.mpr h.period_pos.le, left_mem_Icc.mpr hlt.le⟩ hF_cont
    have htStar_eq : tStar = t₁ := by
      by_contra hne
      have htStar_gt : t₁ < tStar := lt_of_le_of_ne hmem.2.1 (Ne.symm hne)
      have htStar_int : tStar ∈ interior (Ico t₀ T_max) := by
        rw [interior_Ico]
        exact ⟨lt_of_le_of_lt ht₁.1 htStar_gt, lt_of_le_of_lt hmem.2.2 ht₂.2⟩
      have hmin_space : ∀ q, k pStar tStar ≤ k q tStar := by
        intro q
        obtain ⟨q', hq'_mem, hq'_eq⟩ :=
          exists_mem_Icc_eq_of_periodic h.period_pos (hk_per tStar (hsub hmem.2)) q
        have hle := isMinOn_iff.mp hmin (q', tStar) ⟨hq'_mem, hmem.2⟩
        simp only [Function.uncurry, F, hq'_eq] at hle
        linarith
      have hsp := arcDeriv_spatial_min h.flow.contDiffOn_g hk_cd (hsub hmem.2)
        (h.flow.g_pos pStar trivial tStar (hsub hmem.2)) hmin_space
      have hFt_hd : HasDerivAt (fun τ ↦ F pStar τ) (deriv (fun τ ↦ k pStar τ) tStar + ε) tStar :=
        (hasDerivAt_snd_of_contDiffOn hk_cd (p := pStar) trivial htStar_int).add
          (by simpa using ((hasDerivAt_id tStar).sub_const t₁).const_mul ε)
      have hFt_nonpos : deriv (fun τ ↦ k pStar τ) tStar + ε ≤ 0 :=
        deriv_nonpos_of_left_min hFt_hd htStar_gt fun τ hτ ↦
          isMinOn_iff.mp hmin (pStar, τ) ⟨hmem.1, ⟨hτ.1.le, le_trans hτ.2.le hmem.2.2⟩⟩
      have hk_evo := heatFlow_deriv_neg_kg h.flow (by simp : pStar ∈ interior (univ : Set ℝ))
        htStar_int
      have hsq : 0 ≤ k pStar tStar ^ 2 := sq_nonneg _
      have hk_ge : 0 ≤ deriv (fun τ ↦ k pStar τ) tStar := by
        dsimp only [k] at hsp hsq ⊢
        linarith [hk_evo, hsp.2, hsq]
      linarith
    obtain ⟨p', hp'_mem, hp'_eq⟩ := exists_mem_Icc_eq_of_periodic h.period_pos (hk_per t₂ ht₂) p
    have hF_le : F pStar tStar ≤ F p' t₂ :=
      isMinOn_iff.mp hmin (p', t₂) ⟨hp'_mem, right_mem_Icc.mpr hlt.le⟩
    have hinf_le : (⨅ q, k q t₁) ≤ k pStar t₁ :=
      ciInf_le (closedHeatFlow_neg_kg_bddBelow_and_exists_min h ht₁).1 pStar
    simp only [F, htStar_eq, sub_self, mul_zero, add_zero, hp'_eq] at hF_le
    linarith
  refine le_ciInf fun p ↦ ?_
  by_contra hnot
  push Not at hnot
  have hε : 0 < ((⨅ q, k q t₁) - k p t₂) / (2 * (t₂ - t₁)) :=
    div_pos (sub_pos.mpr hnot) (mul_pos two_pos (sub_pos.mpr hlt))
  have h1 := hpoint p _ hε
  have hsimp : ((⨅ q, k q t₁) - k p t₂) / (2 * (t₂ - t₁)) * (t₂ - t₁) =
      ((⨅ q, k q t₁) - k p t₂) / 2 := by
    field_simp [(sub_pos.mpr hlt).ne']
  rw [hsimp] at h1
  linarith

/-! ### 4. Li-Yau Harnack inequality for the light-cone heat flow -/

/-- Algebraic identity `k_{ss} = k Q + k_s² / k - k²` expressing the second arc-length derivative
in terms of the Harnack quantity `Q`. -/
theorem harnackQuantity_arcDeriv2_eq {g k : ℝ → ℝ → ℝ} {p t : ℝ} (hk : k p t ≠ 0) :
    arcDeriv g (arcDeriv g k) p t =
      k p t * harnackQuantity g k p t + arcDeriv g k p t ^ 2 / k p t - k p t ^ 2 := by
  rw [harnackQuantity_apply]
  field_simp [hk]
  ring

/-- Along the light-cone heat flow, `k_t = k Q + k_s² / k + k²` for `k = -k_g` whenever
`k_g ≠ 0`. -/
theorem heatFlow_deriv_neg_kg_eq_harnackQuantity {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0))
    {p t : ℝ} (hp : p ∈ interior I) (ht : t ∈ interior J) (hkg : kg p t ≠ 0) :
    deriv (fun τ ↦ -kg p τ) t =
      (-kg p t) * harnackQuantity g (fun q τ ↦ -kg q τ) p t +
        arcDeriv g (fun q τ ↦ -kg q τ) p t ^ 2 / (-kg p t) + (-kg p t) ^ 2 := by
  rw [heatFlow_deriv_neg_kg hf hp ht,
    harnackQuantity_arcDeriv2_eq (g := g) (k := fun q τ ↦ -kg q τ) (neg_ne_zero.mpr hkg)]
  ring

/-- Factorization `harnackDifferential g k t₀ p t = k (Q + 1 / (2 (t - t₀)))` along the light-cone
heat flow for `t ≠ t₀`. -/
theorem heatFlow_harnackDifferential_eq {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0))
    {t₀ p t : ℝ} (hp : p ∈ interior I) (ht : t ∈ interior J) (ht₀ : t ≠ t₀)
    (hkg : kg p t ≠ 0) :
    harnackDifferential g (fun q τ ↦ -kg q τ) t₀ p t =
      (-kg p t) * (harnackQuantity g (fun q τ ↦ -kg q τ) p t + 1 / (2 * (t - t₀))) := by
  have hden : 2 * (t - t₀) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht₀)
  have hk : -kg p t ≠ 0 := neg_ne_zero.mpr hkg
  rw [harnackDifferential_apply, heatFlow_deriv_neg_kg_eq_harnackQuantity hf hp ht hkg]
  field_simp [hden, hk]
  ring

/-- Evolution equation `Q_t = Q_{ss} + 2 (k_s / k) Q_s + 2 Q² + k_s² / k` for the Harnack quantity
`Q` of `k = -k_g` along the light-cone heat flow. -/
theorem heatFlow_harnackQuantity_deriv {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (hf : IsLightConeCurveFlow I J r T Y g kg kg (fun _ _ ↦ 0))
    (hk_ne : ∀ q ∈ interior I, ∀ τ ∈ interior J, -kg q τ ≠ 0)
    {p t : ℝ} (hp : p ∈ interior I) (ht : t ∈ interior J) :
    let k : ℝ → ℝ → ℝ := fun q τ ↦ -kg q τ
    let Q : ℝ → ℝ → ℝ := harnackQuantity g k
    deriv (fun τ ↦ Q p τ) t =
      arcDeriv g (arcDeriv g Q) p t +
        2 * (arcDeriv g k p t / k p t) * arcDeriv g Q p t +
        2 * Q p t ^ 2 + arcDeriv g k p t ^ 2 / k p t := by
  intro k Q
  let I' : Set ℝ := interior I
  let J' : Set ℝ := interior J
  have hI' : IsOpen I' := isOpen_interior
  have hJ' : IsOpen J' := isOpen_interior
  have hf' := hf.mono interior_subset interior_subset
  let ks : ℝ → ℝ → ℝ := arcDeriv g k
  let kss : ℝ → ℝ → ℝ := arcDeriv g ks
  let Qs : ℝ → ℝ → ℝ := arcDeriv g Q
  let Qss : ℝ → ℝ → ℝ := arcDeriv g Qs
  have hg_ne : ∀ q ∈ I', ∀ τ ∈ J', g q τ ≠ 0 := fun q hq τ hτ ↦ (hf'.g_pos q hq τ hτ).ne'
  have hk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (I' ×ˢ J') := hf'.contDiffOn_kg.neg
  have hks_cd := contDiffOn_arcDeriv_open hI' hJ' hf'.contDiffOn_g hg_ne hk_cd
  have hkss_cd := contDiffOn_arcDeriv_open hI' hJ' hf'.contDiffOn_g hg_ne hks_cd
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Q) (I' ×ˢ J') := by
    have h1 := hkss_cd.div hk_cd fun x hx ↦ hk_ne x.1 hx.1 x.2 hx.2
    have h2 := (hks_cd.pow 2).div (hk_cd.pow 2) fun x hx ↦ pow_ne_zero 2 (hk_ne x.1 hx.1 x.2 hx.2)
    refine ((h1.sub h2).add hk_cd).congr fun x _ ↦ ?_
    simp only [Function.uncurry, Q, harnackQuantity_apply, Pi.div_apply]
  have hQs_cd := contDiffOn_arcDeriv_open hI' hJ' hf'.contDiffOn_g hg_ne hQ_cd
  have hp' : p ∈ interior I' := by simpa [I', interior_interior] using hp
  have ht' : t ∈ interior J' := by simpa [J', interior_interior] using ht
  have hkst_all : ∀ q ∈ I', deriv (fun τ ↦ ks q τ) t =
      Qs q t * k q t + 3 * Q q t * ks q t + ks q t ^ 3 / k q t ^ 2 + k q t * ks q t := by
    intro q hq
    have hq' : q ∈ interior I' := by simpa [I', interior_interior] using hq
    have hg0 : g q t ≠ 0 := hg_ne q hq t ht
    have hk0 : k q t ≠ 0 := hk_ne q hq t ht
    have hev : (fun x ↦ deriv (fun σ ↦ k x σ) t) =ᶠ[𝓝 q]
        (fun x ↦ k x t * Q x t + ks x t ^ 2 / k x t + k x t ^ 2) := by
      filter_upwards [hI'.mem_nhds hq] with x hx
      exact heatFlow_deriv_neg_kg_eq_harnackQuantity hf'
        (by simpa [I', interior_interior] using hx) ht' (neg_ne_zero.mp (hk_ne x hx t ht))
    have hkd := hasDerivAt_fst_arcDeriv hk_cd hq' ht hg0
    have hksd := hasDerivAt_fst_arcDeriv hks_cd hq' ht hg0
    have hQd := hasDerivAt_fst_arcDeriv hQ_cd hq' ht hg0
    have hd_rhs := ((hkd.fun_mul hQd).fun_add ((hksd.fun_pow 2).fun_div hkd hk0)).fun_add
      (hkd.fun_pow 2)
    rw [heatFlow_deriv_arcDeriv hf' hk_cd hq' ht', arcDeriv_apply, hev.deriv_eq,
      hd_rhs.deriv, smul_eq_mul, smul_eq_mul]
    dsimp only [ks, kss, Qs, Qss]
    rw [show arcDeriv g (arcDeriv g k) q t =
        k q t * Q q t + arcDeriv g k q t ^ 2 / k q t - k q t ^ 2 from
      harnackQuantity_arcDeriv2_eq hk0]
    change (g q t)⁻¹ * _ + k q t * arcDeriv g k q t = _
    generalize arcDeriv g Q q t = Qsv
    generalize arcDeriv g k q t = ksv
    generalize Q q t = Qv
    generalize k q t = kv at hk0 ⊢
    generalize g q t = gv at hg0 ⊢
    norm_num
    field_simp [hg0, hk0]
    ring
  have hksst : deriv (fun τ ↦ kss p τ) t =
      k p t * Qss p t + 4 * Qs p t * ks p t + 3 * k p t * Q p t ^ 2 +
        (6 * ks p t ^ 2 / k p t - k p t ^ 2) * Q p t +
        ks p t ^ 4 / k p t ^ 3 - 2 * k p t ^ 3 := by
    have hg0 : g p t ≠ 0 := hg_ne p hp t ht
    have hk0 : k p t ≠ 0 := hk_ne p hp t ht
    have hev : (fun x ↦ deriv (fun σ ↦ ks x σ) t) =ᶠ[𝓝 p]
        (fun x ↦ Qs x t * k x t + 3 * Q x t * ks x t +
          ks x t ^ 3 / k x t ^ 2 + k x t * ks x t) := by
      filter_upwards [hI'.mem_nhds hp] with x hx
      exact hkst_all x hx
    have hkd := hasDerivAt_fst_arcDeriv hk_cd hp' ht hg0
    have hksd := hasDerivAt_fst_arcDeriv hks_cd hp' ht hg0
    have hQd := hasDerivAt_fst_arcDeriv hQ_cd hp' ht hg0
    have hQsd := hasDerivAt_fst_arcDeriv hQs_cd hp' ht hg0
    have hd_rhs := (((hQsd.fun_mul hkd).fun_add ((hQd.const_mul 3).fun_mul hksd)).fun_add
      ((hksd.fun_pow 3).fun_div (hkd.fun_pow 2) (pow_ne_zero 2 hk0))).fun_add (hkd.fun_mul hksd)
    rw [heatFlow_deriv_arcDeriv hf' hks_cd hp' ht', arcDeriv_apply, hev.deriv_eq,
      hd_rhs.deriv, smul_eq_mul, smul_eq_mul]
    dsimp only [ks, kss, Qs, Qss]
    rw [show arcDeriv g (arcDeriv g k) p t =
        k p t * Q p t + arcDeriv g k p t ^ 2 / k p t - k p t ^ 2 from
      harnackQuantity_arcDeriv2_eq hk0]
    change (g p t)⁻¹ * _ + k p t * _ = _
    generalize arcDeriv g (arcDeriv g Q) p t = Qssv
    generalize arcDeriv g Q p t = Qsv
    generalize arcDeriv g k p t = ksv
    generalize Q p t = Qv
    generalize k p t = kv at hk0 ⊢
    generalize g p t = gv at hg0 ⊢
    norm_num
    field_simp [hg0, hk0]
    ring
  have hk0 : k p t ≠ 0 := hk_ne p hp t ht
  have hkt_hd := hasDerivAt_snd_of_contDiffOn hk_cd hp ht'
  have hkst_hd := hasDerivAt_snd_of_contDiffOn hks_cd hp ht'
  have hksst_hd := hasDerivAt_snd_of_contDiffOn hkss_cd hp ht'
  have hQt_hd := ((hksst_hd.fun_div hkt_hd hk0).fun_sub
    ((hkst_hd.fun_pow 2).fun_div (hkt_hd.fun_pow 2) (pow_ne_zero 2 hk0))).fun_add hkt_hd
  have hQ_eq : (fun τ ↦ Q p τ) =
      (fun τ ↦ kss p τ / k p τ - ks p τ ^ 2 / k p τ ^ 2 + k p τ) := by
    ext τ; simp [Q, harnackQuantity_apply, ks, kss]
  have hkt_eq : deriv (fun τ ↦ k p τ) t =
      k p t * Q p t + ks p t ^ 2 / k p t + k p t ^ 2 :=
    heatFlow_deriv_neg_kg_eq_harnackQuantity hf' hp' ht' (neg_ne_zero.mp hk0)
  rw [hQ_eq, hQt_hd.deriv, hksst, hkst_all p hp, hkt_eq]
  dsimp only [ks, kss, Qs, Qss]
  rw [show arcDeriv g (arcDeriv g k) p t =
      k p t * Q p t + arcDeriv g k p t ^ 2 / k p t - k p t ^ 2 from
    harnackQuantity_arcDeriv2_eq hk0]
  generalize arcDeriv g (arcDeriv g Q) p t = Qssv
  generalize arcDeriv g Q p t = Qsv
  generalize arcDeriv g k p t = ksv
  generalize Q p t = Qv
  generalize k p t = kv at hk0 ⊢
  norm_num
  field_simp [hk0]
  ring

/-- Lower bound `Q(p, t) ≥ -1 / (2 (t - t₀))` on `ℝ × (t₀, T_max)` for the Harnack quantity along
a closed light-cone heat flow with `k = -k_g > 0`. -/
theorem closedHeatFlow_harnackQuantity_ge {L t₀ T_max : ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (h : IsClosedLightConeHeatFlow L t₀ T_max r T Y g kg)
    (hk_pos : ∀ p, ∀ t ∈ Ico t₀ T_max, 0 < -kg p t) :
    ∀ p, ∀ t ∈ Ioo t₀ T_max,
      -1 / (2 * (t - t₀)) ≤ harnackQuantity g (fun q τ ↦ -kg q τ) p t := by
  let k : ℝ → ℝ → ℝ := fun q τ ↦ -kg q τ
  let Q : ℝ → ℝ → ℝ := harnackQuantity g k
  have hJ_ud : UniqueDiffOn ℝ (Ico t₀ T_max) := uniqueDiffOn_Ico t₀ T_max
  have hg_ne : ∀ p, ∀ t ∈ Ico t₀ T_max, g p t ≠ 0 :=
    fun p t ht ↦ (h.flow.g_pos p trivial t ht).ne'
  have hk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (univ ×ˢ Ico t₀ T_max) :=
    h.flow.contDiffOn_kg.neg
  have hks_cd := contDiffOn_arcDeriv_univ_prod hJ_ud h.flow.contDiffOn_g hg_ne hk_cd
  have hkss_cd := contDiffOn_arcDeriv_univ_prod hJ_ud h.flow.contDiffOn_g hg_ne hks_cd
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Q) (univ ×ˢ Ico t₀ T_max) := by
    have h1 := hkss_cd.div hk_cd fun x hx ↦ (hk_pos x.1 x.2 hx.2).ne'
    have h2 := (hks_cd.pow 2).div (hk_cd.pow 2) fun x hx ↦ pow_ne_zero 2 (hk_pos x.1 x.2 hx.2).ne'
    refine ((h1.sub h2).add hk_cd).congr fun x _ ↦ ?_
    simp only [Function.uncurry, Q, harnackQuantity_apply, Pi.div_apply]
  have hQ_per : ∀ t ∈ Ico t₀ T_max, Function.Periodic (fun p ↦ Q p t) L := by
    intro t ht
    have hk_p : Function.Periodic (fun p ↦ k p t) L := fun p ↦ by simp [k, h.periodic_kg t ht p]
    have hks_p := periodic_arcDeriv (h.periodic_g t ht) hk_p
    have hkss_p := periodic_arcDeriv (h.periodic_g t ht) hks_p
    intro p
    simp only [Q, harnackQuantity_apply, hk_p p, hks_p p, hkss_p p]
  have ht₀_mem : t₀ ∈ Ico t₀ T_max := left_mem_Ico.mpr h.time_lt
  obtain ⟨hbdd0, _, _, _⟩ := periodic_bddBelow_and_exists_eq_iInf h.period_pos
    (continuous_fst_slice hQ_cd ht₀_mem) (hQ_per t₀ ht₀_mem)
  set m₀ : ℝ := ⨅ p, Q p t₀
  have hm₀_le : ∀ p, m₀ ≤ Q p t₀ := fun p ↦ ciInf_le hbdd0 p
  intro p₁ t₁ ht₁
  have hbarrier : ∀ c : ℝ, 1 < c → -c / (2 * (t₁ - t₀)) ≤ Q p₁ t₁ := by
    intro c hc
    have hc_pos : 0 < c := by linarith
    set M : ℝ := max (-m₀) 0 + 1
    have hM_pos : 0 < M := by positivity
    set δ : ℝ := c / (2 * M)
    have hδ_pos : 0 < δ := by positivity
    let q : ℝ → ℝ := fun t ↦ -c / (2 * (t - t₀ + δ))
    let F : ℝ → ℝ → ℝ := fun p t ↦ Q p t - q t
    have hsub : Icc t₀ t₁ ⊆ Ico t₀ T_max := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
    have hq_pos : ∀ t ∈ Icc t₀ t₁, 0 < t - t₀ + δ := fun t ht ↦ by linarith [ht.1]
    have hq_cont : ContinuousOn q (Icc t₀ t₁) :=
      continuousOn_const.div (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add
        continuousOn_const)) fun t ht ↦ mul_ne_zero two_ne_zero (hq_pos t ht).ne'
    have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 L ×ˢ Icc t₀ t₁) :=
      (hQ_cd.continuousOn.mono (prod_mono (subset_univ _) hsub)).sub
        (hq_cont.comp continuousOn_snd fun _ hx ↦ hx.2)
    have hF_pos0 : ∀ p, 0 < F p t₀ := by
      intro p
      have hq0 : q t₀ = -M := by
        simp only [q, sub_self, zero_add, δ]
        field_simp [hM_pos.ne', hc_pos.ne']
      have hM_ge : -m₀ < M := by linarith [le_max_left (-m₀) 0]
      have hp0 : m₀ ≤ Q p t₀ := hm₀_le p
      simp only [F, hq0]
      linarith
    have hF_pos_all : ∀ p ∈ Icc 0 L, ∀ t ∈ Icc t₀ t₁, 0 < F p t := by
      by_contra hnot
      push Not at hnot
      obtain ⟨p_bad, hp_bad, t_bad, ht_bad, hF_bad⟩ := hnot
      let K : Set (ℝ × ℝ) := (Icc 0 L ×ˢ Icc t₀ t₁) ∩ Function.uncurry F ⁻¹' Iic 0
      have hK_closed : IsClosed K :=
        hF_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
      have hK_comp : IsCompact K :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed inter_subset_left
      let S : Set ℝ := Prod.snd '' K
      have hS_comp : IsCompact S := hK_comp.image continuous_snd
      have hS_ne : S.Nonempty := ⟨t_bad, (p_bad, t_bad), ⟨⟨hp_bad, ht_bad⟩, hF_bad⟩, rfl⟩
      set tStar : ℝ := sInf S
      obtain ⟨⟨pStar, tStar'⟩, ⟨⟨hpStar_mem, htStar_mem⟩, hFStar_le⟩, htStar_eq⟩ :=
        hS_comp.sInf_mem hS_ne
      dsimp only at htStar_eq
      subst htStar_eq
      have hFStar_le' : F pStar tStar ≤ 0 := hFStar_le
      have htStar_gt : t₀ < tStar := by
        refine lt_of_le_of_ne htStar_mem.1 fun heq ↦ ?_
        rw [← heq] at hFStar_le'
        linarith [hF_pos0 pStar]
      have htStar_int : tStar ∈ interior (Ico t₀ T_max) := by
        rw [interior_Ico]
        exact ⟨htStar_gt, lt_of_le_of_lt htStar_mem.2 ht₁.2⟩
      have hF_pos_lt : ∀ p, ∀ τ ∈ Ico t₀ tStar, 0 < F p τ := by
        intro p τ hτ
        by_contra hle
        push Not at hle
        have hτ_mem : τ ∈ Icc t₀ t₁ := ⟨hτ.1, le_trans hτ.2.le htStar_mem.2⟩
        obtain ⟨p', hp'_mem, hp'_eq⟩ :=
          exists_mem_Icc_eq_of_periodic h.period_pos (hQ_per τ (hsub hτ_mem)) p
        have hmemK : (p', τ) ∈ K :=
          ⟨⟨hp'_mem, hτ_mem⟩, by
            simpa only [mem_preimage, mem_Iic, Function.uncurry, F, hp'_eq] using hle⟩
        have hmemS : τ ∈ S := ⟨(p', τ), hmemK, rfl⟩
        linarith [csInf_le hS_comp.bddBelow hmemS, hτ.2]
      have hF_nonneg_tStar : ∀ p, 0 ≤ F p tStar := by
        intro p
        have hslice : ContinuousOn (fun τ ↦ F p τ) (Icc t₀ tStar) :=
          (hQ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun τ (hτ : τ ∈ Icc t₀ tStar) ↦ ⟨trivial, hsub ⟨hτ.1, le_trans hτ.2 htStar_mem.2⟩⟩).sub
            (hq_cont.mono fun τ hτ ↦ ⟨hτ.1, le_trans hτ.2 htStar_mem.2⟩)
        have htend : Filter.Tendsto (fun τ ↦ F p τ) (𝓝[Ioo t₀ tStar] tStar) (𝓝 (F p tStar)) :=
          (hslice tStar (right_mem_Icc.mpr htStar_gt.le)).mono_left
            (nhdsWithin_mono tStar Ioo_subset_Icc_self)
        have hne_f : (𝓝[Ioo t₀ tStar] tStar).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htStar_gt.ne]
          exact right_mem_Icc.mpr htStar_gt.le
        exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun τ hτ ↦
          (hF_pos_lt p τ ⟨hτ.1.le, hτ.2⟩).le)
      have hFStar_eq0 : F pStar tStar = 0 := le_antisymm hFStar_le' (hF_nonneg_tStar pStar)
      have hQStar_eq : Q pStar tStar = q tStar := sub_eq_zero.mp hFStar_eq0
      have hmin_space : ∀ p, Q pStar tStar ≤ Q p tStar := fun p ↦ by
        have := hF_nonneg_tStar p
        simp only [F] at this
        linarith
      have hsp := arcDeriv_spatial_min h.flow.contDiffOn_g hQ_cd (hsub htStar_mem)
        (h.flow.g_pos pStar trivial tStar (hsub htStar_mem)) hmin_space
      have hQt_hd := hasDerivAt_snd_of_contDiffOn hQ_cd (p := pStar) trivial htStar_int
      have hden_pos : 0 < tStar - t₀ + δ := hq_pos tStar htStar_mem
      have hqt_hd : HasDerivAt q (c / (2 * (tStar - t₀ + δ) ^ 2)) tStar := by
        have h1 : HasDerivAt (fun τ ↦ 2 * (τ - t₀ + δ)) 2 tStar := by
          simpa using (((hasDerivAt_id tStar).sub_const t₀).add_const δ).const_mul 2
        have h2 := (hasDerivAt_const tStar (-c)).div h1 (mul_ne_zero two_ne_zero hden_pos.ne')
        convert h2 using 1
        field_simp [hden_pos.ne']
        ring
      have hFt_nonpos : deriv (fun τ ↦ Q pStar τ) tStar - c / (2 * (tStar - t₀ + δ) ^ 2) ≤ 0 := by
        refine deriv_nonpos_of_left_min (hQt_hd.fun_sub hqt_hd) htStar_gt fun τ hτ ↦ ?_
        change F pStar tStar ≤ F pStar τ
        rw [hFStar_eq0]
        exact (hF_pos_lt pStar τ ⟨hτ.1.le, hτ.2⟩).le
      have hQ_pde := heatFlow_harnackQuantity_deriv h.flow
        (fun x _ τ hτ ↦ (hk_pos x τ (interior_subset hτ)).ne')
        (by simp : pStar ∈ interior (univ : Set ℝ)) htStar_int
      have hk_p : 0 < k pStar tStar := hk_pos pStar tStar (hsub htStar_mem)
      have hks_nonneg : 0 ≤ arcDeriv g k pStar tStar ^ 2 / k pStar tStar := by positivity
      have hq_sq : 2 * q tStar ^ 2 = c ^ 2 / (2 * (tStar - t₀ + δ) ^ 2) := by
        simp only [q]
        field_simp [hden_pos.ne']
      have hstrict : c / (2 * (tStar - t₀ + δ) ^ 2) < c ^ 2 / (2 * (tStar - t₀ + δ) ^ 2) :=
        div_lt_div_of_pos_right (by nlinarith) (by positivity)
      change deriv (fun τ ↦ Q pStar τ) tStar =
        arcDeriv g (arcDeriv g Q) pStar tStar +
          2 * (arcDeriv g k pStar tStar / k pStar tStar) * arcDeriv g Q pStar tStar +
          2 * Q pStar tStar ^ 2 + arcDeriv g k pStar tStar ^ 2 / k pStar tStar at hQ_pde
      have hsp1 : arcDeriv g Q pStar tStar = 0 := hsp.1
      have hsp2 : 0 ≤ arcDeriv g (arcDeriv g Q) pStar tStar := hsp.2
      rw [hsp1, mul_zero, add_zero, hQStar_eq, hq_sq] at hQ_pde
      linarith [hsp2, hks_nonneg, hstrict, hFt_nonpos]
    obtain ⟨p₁', hp₁'_mem, hp₁'_eq⟩ :=
      exists_mem_Icc_eq_of_periodic h.period_pos (hQ_per t₁ (hsub (right_mem_Icc.mpr ht₁.1.le))) p₁
    have hpos1 := hF_pos_all p₁' hp₁'_mem t₁ (right_mem_Icc.mpr ht₁.1.le)
    simp only [F, hp₁'_eq, q] at hpos1
    have ht1_pos : 0 < t₁ - t₀ := sub_pos.mpr ht₁.1
    have hdiv : 1 / (2 * (t₁ - t₀ + δ)) < 1 / (2 * (t₁ - t₀)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hmul := mul_lt_mul_of_pos_left hdiv hc_pos
    linarith [show -c / (2 * (t₁ - t₀)) = -(c * (1 / (2 * (t₁ - t₀)))) by ring,
      show -c / (2 * (t₁ - t₀ + δ)) = -(c * (1 / (2 * (t₁ - t₀ + δ)))) by ring]
  by_contra hlt
  push Not at hlt
  have ht1_pos : 0 < t₁ - t₀ := sub_pos.mpr ht₁.1
  set c : ℝ := 1 + (-1 / (2 * (t₁ - t₀)) - Q p₁ t₁) * (t₁ - t₀)
  have hc_gt : 1 < c := by
    have : 0 < (-1 / (2 * (t₁ - t₀)) - Q p₁ t₁) * (t₁ - t₀) := mul_pos (sub_pos.mpr hlt) ht1_pos
    linarith
  have h1 := hbarrier c hc_gt
  have h2 : -c / (2 * (t₁ - t₀)) = (-1 / (2 * (t₁ - t₀)) + Q p₁ t₁) / 2 := by
    simp only [c]
    field_simp [ht1_pos.ne']
    ring
  linarith

/-- Theorem 1.2 (`thm-hk`, `cfc250204.tex:255-260`): Li-Yau differential Harnack inequality.
Along any closed light-cone heat flow on `[t₀, T_max)` (making the spatial `L`-periodicity /
closedness needed by the compact maximum principle explicit via `IsClosedLightConeHeatFlow`)
with `k = -k_g > 0`, `k_t - k_s² / k - k² + k / (2 (t - t₀)) ≥ 0` on `ℝ × (t₀, T_max)`. -/
theorem closedHeatFlow_harnack_inequality {L t₀ T_max : ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (h : IsClosedLightConeHeatFlow L t₀ T_max r T Y g kg)
    (hk_pos : ∀ p, ∀ t ∈ Ico t₀ T_max, 0 < -kg p t) :
    ∀ p, ∀ t ∈ Ioo t₀ T_max,
      0 ≤ harnackDifferential g (fun q τ ↦ -kg q τ) t₀ p t := by
  intro p t ht
  have ht_int : t ∈ interior (Ico t₀ T_max) := by rwa [interior_Ico]
  have hk_p : 0 < -kg p t := hk_pos p t ⟨ht.1.le, ht.2⟩
  rw [heatFlow_harnackDifferential_eq h.flow (by simp : p ∈ interior (univ : Set ℝ)) ht_int
    ht.1.ne' (neg_ne_zero.mp hk_p.ne')]
  have hQ := closedHeatFlow_harnackQuantity_ge h hk_pos p t ht
  have hsum : 0 ≤ harnackQuantity g (fun q τ ↦ -kg q τ) p t + 1 / (2 * (t - t₀)) := by
    linarith [show -1 / (2 * (t - t₀)) = -(1 / (2 * (t - t₀))) by ring]
  exact mul_nonneg hk_p.le hsum

/-! ### 5. Third-order curvature flow (KdV) and periodic conservation laws -/

/-- Along a non-stretching curve flow (`g_t = 0`), the velocity potentials satisfy
`U + W_s = 0`. -/
theorem nonstretching_curveFlow_U_add_arcDeriv_W_eq_zero {I J : Set ℝ}
    {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J)
    (hgt : deriv (fun τ ↦ g p τ) t = 0) :
    U p t + arcDeriv g W p t = 0 := by
  rw [curveFlow_deriv_g hf hp ht] at hgt
  exact (mul_eq_zero.mp hgt).resolve_left
    (hf.g_pos p (interior_subset hp) t (interior_subset ht)).ne'

/-- The third-order curvature flow `∂_t r = (k_g)_s r - k_g T` is non-stretching (`g_t = 0`). -/
theorem thirdOrderFlow_deriv_g {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsThirdOrderCurvatureFlow I J r T Y g kg) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ g p τ) t = 0 := by
  rw [isThirdOrderCurvatureFlow_iff] at hf
  rw [curveFlow_deriv_g hf hp ht, arcDeriv_neg, add_neg_cancel, mul_zero]

/-- Along the third-order curvature flow `∂_t r = (k_g)_s r - k_g T`, the light-cone curvature
solves the Korteweg-de Vries equation `(k_g)_t = (k_g)_{sss} - 3 k_g (k_g)_s`. -/
theorem thirdOrderFlow_deriv_kg {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ}
    (hf : IsThirdOrderCurvatureFlow I J r T Y g kg) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ kg p τ) t =
      arcDeriv g (arcDeriv g (arcDeriv g kg)) p t - 3 * kg p t * arcDeriv g kg p t := by
  rw [isThirdOrderCurvatureFlow_iff] at hf
  rw [curveFlow_deriv_kg hf hp ht]
  ring

/-- Conservation of total arc-length `∫_0^P g(p, t) dp` along a spatially periodic third-order
curvature flow. -/
theorem thirdOrderFlow_deriv_integral_g {J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (hf : IsThirdOrderCurvatureFlow univ J r T Y g kg)
    {P t : ℝ} (ht : t ∈ interior J) :
    deriv (fun τ ↦ ∫ p in (0 : ℝ)..P, g p τ) t = 0 := by
  have hflow := isThirdOrderCurvatureFlow_iff.mp hf
  rw [(hasDerivAt_intervalIntegral_of_contDiffOn hflow.contDiffOn_g ht).deriv]
  have h0 : (fun p ↦ deriv (fun τ ↦ g p τ) t) = fun _ ↦ 0 := by
    ext p; exact thirdOrderFlow_deriv_g hf (by simp) ht
  rw [h0, intervalIntegral.integral_zero]

/-- Conservation of total curvature `∫_0^P k_g(p, t) g(p, t) dp` along a spatially periodic
third-order curvature flow. -/
theorem thirdOrderFlow_deriv_integral_kg {J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (hf : IsThirdOrderCurvatureFlow univ J r T Y g kg)
    {P : ℝ} (hg_per : ∀ τ ∈ J, Function.Periodic (fun p ↦ g p τ) P)
    (hkg_per : ∀ τ ∈ J, Function.Periodic (fun p ↦ kg p τ) P)
    {t : ℝ} (ht : t ∈ interior J) :
    deriv (fun τ ↦ ∫ p in (0 : ℝ)..P, kg p τ * g p τ) t = 0 := by
  have hflow := isThirdOrderCurvatureFlow_iff.mp hf
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p τ ↦ kg p τ * g p τ)) (univ ×ˢ J) :=
    hflow.contDiffOn_kg.mul hflow.contDiffOn_g
  rw [(hasDerivAt_intervalIntegral_of_contDiffOn hΦ_cd ht).deriv]
  have hf' := hflow.mono Subset.rfl interior_subset
  have hg_ne : ∀ p ∈ (univ : Set ℝ), ∀ τ ∈ interior J, g p τ ≠ 0 :=
    fun p _ τ hτ ↦ (hflow.g_pos p trivial τ (interior_subset hτ)).ne'
  have hkgs_cd := contDiffOn_arcDeriv_open isOpen_univ isOpen_interior hf'.contDiffOn_g hg_ne
    hf'.contDiffOn_kg
  have hkgss_cd := contDiffOn_arcDeriv_open isOpen_univ isOpen_interior hf'.contDiffOn_g hg_ne
    hkgs_cd
  let F : ℝ → ℝ := fun p ↦ arcDeriv g (arcDeriv g kg) p t - (3 / 2 : ℝ) * kg p t ^ 2
  have hF_deriv : ∀ p, HasDerivAt F (deriv (fun τ ↦ kg p τ * g p τ) t) p := by
    intro p
    have hp_int : p ∈ interior (univ : Set ℝ) := by simp
    have hg0 : g p t ≠ 0 := hg_ne p trivial t ht
    have h1 := hasDerivAt_fst_arcDeriv hkgss_cd hp_int ht hg0
    have h2 := hasDerivAt_fst_arcDeriv hf'.contDiffOn_kg hp_int ht hg0
    have hF := h1.sub ((h2.pow 2).const_mul (3 / 2 : ℝ))
    have hkt_hd := hasDerivAt_snd_of_contDiffOn hflow.contDiffOn_kg (p := p) trivial ht
    have hgt_hd := hasDerivAt_snd_of_contDiffOn hflow.contDiffOn_g (p := p) trivial ht
    have hΦt : deriv (fun τ ↦ kg p τ * g p τ) t = deriv (fun τ ↦ kg p τ) t * g p t := by
      rw [(hkt_hd.fun_mul hgt_hd).deriv, thirdOrderFlow_deriv_g hf hp_int ht, mul_zero, add_zero]
    convert hF using 1
    rw [hΦt, thirdOrderFlow_deriv_kg hf hp_int ht]
    norm_num
    ring
  have hΦt_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p τ ↦ deriv (fun σ ↦ kg p σ * g p σ) τ)) (univ ×ˢ interior J) := by
    simpa only [interior_univ] using contDiffOn_deriv_snd hΦ_cd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hF_deriv p)
    ((continuous_fst_slice hΦt_cd ht).intervalIntegrable 0 P)]
  have htJ : t ∈ J := interior_subset ht
  have hkgss_per := periodic_arcDeriv (hg_per t htJ) (periodic_arcDeriv (hg_per t htJ)
    (hkg_per t htJ))
  have h1 := hkgss_per 0
  have h2 := hkg_per t htJ 0
  simp only [zero_add] at h1 h2
  simp only [F, h1, h2, sub_self]

/-- Conservation of the quadratic curvature energy `∫_0^P k_g(p, t)² g(p, t) dp` along a spatially
periodic third-order curvature flow. -/
theorem thirdOrderFlow_deriv_integral_kg_sq {J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg : ℝ → ℝ → ℝ} (hf : IsThirdOrderCurvatureFlow univ J r T Y g kg)
    {P : ℝ} (hg_per : ∀ τ ∈ J, Function.Periodic (fun p ↦ g p τ) P)
    (hkg_per : ∀ τ ∈ J, Function.Periodic (fun p ↦ kg p τ) P)
    {t : ℝ} (ht : t ∈ interior J) :
    deriv (fun τ ↦ ∫ p in (0 : ℝ)..P, kg p τ ^ 2 * g p τ) t = 0 := by
  have hflow := isThirdOrderCurvatureFlow_iff.mp hf
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p τ ↦ kg p τ ^ 2 * g p τ))
      (univ ×ˢ J) :=
    (hflow.contDiffOn_kg.pow 2).mul hflow.contDiffOn_g
  rw [(hasDerivAt_intervalIntegral_of_contDiffOn hΦ_cd ht).deriv]
  have hf' := hflow.mono Subset.rfl interior_subset
  have hg_ne : ∀ p ∈ (univ : Set ℝ), ∀ τ ∈ interior J, g p τ ≠ 0 :=
    fun p _ τ hτ ↦ (hflow.g_pos p trivial τ (interior_subset hτ)).ne'
  have hkgs_cd := contDiffOn_arcDeriv_open isOpen_univ isOpen_interior hf'.contDiffOn_g hg_ne
    hf'.contDiffOn_kg
  have hkgss_cd := contDiffOn_arcDeriv_open isOpen_univ isOpen_interior hf'.contDiffOn_g hg_ne
    hkgs_cd
  let F : ℝ → ℝ := fun p ↦
    2 * kg p t * arcDeriv g (arcDeriv g kg) p t - arcDeriv g kg p t ^ 2 - 2 * kg p t ^ 3
  have hF_deriv : ∀ p, HasDerivAt F (deriv (fun τ ↦ kg p τ ^ 2 * g p τ) t) p := by
    intro p
    have hp_int : p ∈ interior (univ : Set ℝ) := by simp
    have hg0 : g p t ≠ 0 := hg_ne p trivial t ht
    have hk_d := hasDerivAt_fst_arcDeriv hf'.contDiffOn_kg hp_int ht hg0
    have hks_d := hasDerivAt_fst_arcDeriv hkgs_cd hp_int ht hg0
    have hkss_d := hasDerivAt_fst_arcDeriv hkgss_cd hp_int ht hg0
    have hF := (((hk_d.const_mul 2).fun_mul hkss_d).fun_sub (hks_d.fun_pow 2)).fun_sub
      ((hk_d.fun_pow 3).const_mul 2)
    have hkt_hd := hasDerivAt_snd_of_contDiffOn hflow.contDiffOn_kg (p := p) trivial ht
    have hgt_hd := hasDerivAt_snd_of_contDiffOn hflow.contDiffOn_g (p := p) trivial ht
    have hΦt : deriv (fun τ ↦ kg p τ ^ 2 * g p τ) t =
        2 * kg p t * deriv (fun τ ↦ kg p τ) t * g p t := by
      rw [((hkt_hd.fun_pow 2).fun_mul hgt_hd).deriv, thirdOrderFlow_deriv_g hf hp_int ht]
      norm_num
    convert hF using 1
    rw [hΦt, thirdOrderFlow_deriv_kg hf hp_int ht]
    norm_num
    ring
  have hΦt_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p τ ↦ deriv (fun σ ↦ kg p σ ^ 2 * g p σ) τ)) (univ ×ˢ interior J) := by
    simpa only [interior_univ] using contDiffOn_deriv_snd hΦ_cd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hF_deriv p)
    ((continuous_fst_slice hΦt_cd ht).intervalIntegrable 0 P)]
  have htJ : t ∈ J := interior_subset ht
  have hkgs_per := periodic_arcDeriv (hg_per t htJ) (hkg_per t htJ)
  have hkgss_per := periodic_arcDeriv (hg_per t htJ) hkgs_per
  have h1 := hkg_per t htJ 0
  have h2 := hkgs_per 0
  have h3 := hkgss_per 0
  simp only [zero_add] at h1 h2 h3
  simp only [F, h1, h2, h3, sub_self]

/-- Unit-speed specialization of the first three conservation laws along a spatially `P`-periodic
third-order curvature flow: `d/dt ∫_0^P 1 ds = 0`, `d/dt ∫_0^P k_g ds = 0`, and
`d/dt ∫_0^P k_g² ds = 0`. -/
theorem thirdOrderFlow_unitSpeed_conservation_laws {J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {kg : ℝ → ℝ → ℝ} (hf : IsThirdOrderCurvatureFlow univ J r T Y (fun _ _ ↦ 1) kg)
    {P : ℝ} (hkg_per : ∀ τ ∈ J, Function.Periodic (fun s ↦ kg s τ) P)
    {t : ℝ} (ht : t ∈ interior J) :
    deriv (fun _ : ℝ ↦ ∫ _ in (0 : ℝ)..P, (1 : ℝ)) t = 0 ∧
      deriv (fun τ ↦ ∫ s in (0 : ℝ)..P, kg s τ) t = 0 ∧
      deriv (fun τ ↦ ∫ s in (0 : ℝ)..P, kg s τ ^ 2) t = 0 := by
  have hg_per : ∀ τ ∈ J, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) P := fun _ _ _ ↦ rfl
  refine ⟨thirdOrderFlow_deriv_integral_g hf ht, ?_, ?_⟩
  · simpa only [mul_one] using thirdOrderFlow_deriv_integral_kg hf hg_per hkg_per ht
  · simpa only [mul_one] using thirdOrderFlow_deriv_integral_kg_sq hf hg_per hkg_per ht

/-- Rotating unit circle `r(s, t) = (1, cos (s + t / 2), sin (s + t / 2))` on `LC*`: an explicit
globally defined, `2 π`-periodic, unit-speed solution of the third-order curvature flow with
`k_g = -1 / 2`. -/
theorem unitCircle_isThirdOrderCurvatureFlow :
    IsThirdOrderCurvatureFlow univ univ
      (fun s t ↦ lightConePolar 1 (s + t / 2))
      (fun s t ↦ vec3 0 (-sin (s + t / 2)) (cos (s + t / 2)))
      (fun s t ↦ (2 : ℝ)⁻¹ • vec3 (-1) (cos (s + t / 2)) (sin (s + t / 2)))
      (fun _ _ ↦ 1)
      (fun _ _ ↦ -(1 / 2 : ℝ)) := by
  rw [isThirdOrderCurvatureFlow_iff]
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ x.1 + x.2 / 2) :=
    contDiff_fst.add (contDiff_snd.div_const 2)
  have hcos : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ cos (x.1 + x.2 / 2)) (univ ×ˢ univ) :=
    (Real.contDiff_cos.comp harg).contDiffOn
  have hsin : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ sin (x.1 + x.2 / 2)) (univ ×ˢ univ) :=
    (Real.contDiff_sin.comp harg).contDiffOn
  have hU0 : arcDeriv (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ -(1 / 2 : ℝ)) = fun _ _ ↦ 0 := by
    ext p t; simp [arcDeriv_apply]
  have hframe : ∀ θ : ℝ,
      lorentzInner3 (vec3 0 (-sin θ) (cos θ)) (vec3 0 (-sin θ) (cos θ)) = 1 ∧
      lorentzInner3 ((2 : ℝ)⁻¹ • vec3 (-1) (cos θ) (sin θ))
        ((2 : ℝ)⁻¹ • vec3 (-1) (cos θ) (sin θ)) = 0 ∧
      lorentzInner3 (lightConePolar 1 θ) (vec3 0 (-sin θ) (cos θ)) = 0 ∧
      lorentzInner3 (vec3 0 (-sin θ) (cos θ))
        ((2 : ℝ)⁻¹ • vec3 (-1) (cos θ) (sin θ)) = 0 ∧
      lorentzInner3 (lightConePolar 1 θ)
        ((2 : ℝ)⁻¹ • vec3 (-1) (cos θ) (sin θ)) = 1 := by
    intro θ
    have hid := constCircle_polar_identities zero_lt_one θ
    have hrel := polarFrame_inner_relations (ψ := fun _ ↦ (1 : ℝ)) (θ := θ) one_ne_zero
    simpa only [hid.1, hid.2.1, mul_one] using hrel
  rw [hU0]
  refine
    { contDiffOn_r := ?_
      contDiffOn_T := ?_
      contDiffOn_Y := ?_
      contDiffOn_g := contDiffOn_const
      contDiffOn_kg := contDiffOn_const
      contDiffOn_U := contDiffOn_const
      contDiffOn_W := contDiffOn_const
      mem_cone := fun s _ t _ ↦ lightConePolar_mem_rightLightCone zero_lt_one (s + t / 2)
      g_pos := fun _ _ _ _ ↦ zero_lt_one
      inner_T_self := fun s _ t _ ↦ (hframe (s + t / 2)).1
      inner_Y_self := fun s _ t _ ↦ (hframe (s + t / 2)).2.1
      inner_r_T := fun s _ t _ ↦ (hframe (s + t / 2)).2.2.1
      inner_T_Y := fun s _ t _ ↦ (hframe (s + t / 2)).2.2.2.1
      inner_r_Y := fun s _ t _ ↦ (hframe (s + t / 2)).2.2.2.2
      deriv_p_r := fun s _ t _ ↦ ?_
      deriv_p_T := fun s _ t _ ↦ ?_
      deriv_p_Y := fun s _ t _ ↦ ?_
      deriv_t_r := fun s _ t _ ↦ ?_ }
  · refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_const.congr fun x _ ↦ lightConePolar_zero _ _
    · exact hcos.congr fun x _ ↦ by
        change lightConePolar 1 (x.1 + x.2 / 2) 1 = cos (x.1 + x.2 / 2)
        rw [lightConePolar_one, one_mul]
    · exact hsin.congr fun x _ ↦ by
        change lightConePolar 1 (x.1 + x.2 / 2) 2 = sin (x.1 + x.2 / 2)
        rw [lightConePolar_two, one_mul]
  · refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_const.congr fun x _ ↦ vec3_zero _ _ _
    · exact hsin.neg.congr fun x _ ↦ vec3_one _ _ _
    · exact hcos.congr fun x _ ↦ vec3_two _ _ _
  · have hvec : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : ℝ × ℝ ↦ vec3 (-1) (cos (x.1 + x.2 / 2)) (sin (x.1 + x.2 / 2))) (univ ×ˢ univ) := by
      refine contDiffOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact contDiffOn_const.congr fun x _ ↦ vec3_zero _ _ _
      · exact hcos.congr fun x _ ↦ vec3_one _ _ _
      · exact hsin.congr fun x _ ↦ vec3_two _ _ _
    exact hvec.const_smul (2 : ℝ)⁻¹
  · have hd := hasDerivAt_lightConePolar_polarTangent (ψ := fun _ ↦ (1 : ℝ)) (θ := s + t / 2)
      (differentiableAt_const _) one_ne_zero
    rw [(constCircle_polar_identities zero_lt_one (s + t / 2)).1] at hd
    have ha : HasDerivAt (fun q ↦ q + t / 2) 1 s := by
      simpa using (hasDerivAt_id s).add_const (t / 2)
    have hcomp := (hd.scomp s ha).deriv
    simpa [Function.comp_def] using hcomp
  · have hdd : DifferentiableAt ℝ (deriv (fun _ : ℝ ↦ (1 : ℝ))) (s + t / 2) := by
      have : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ deriv_const x _
      rw [this]; exact differentiableAt_const _
    have hd := polarTangent_hasDerivAt (ψ := fun _ ↦ (1 : ℝ)) (θ := s + t / 2)
      (differentiableAt_const _) hdd one_ne_zero
    have hfun : polarTangent (fun _ ↦ (1 : ℝ)) = fun q ↦ vec3 0 (-sin q) (cos q) :=
      funext fun q ↦ (constCircle_polar_identities zero_lt_one q).1
    have hid := constCircle_polar_identities zero_lt_one (s + t / 2)
    rw [hfun, hid.2.1, hid.2.2] at hd
    have ha : HasDerivAt (fun q ↦ q + t / 2) 1 s := by
      simpa using (hasDerivAt_id s).add_const (t / 2)
    have hcomp := (hd.scomp s ha).deriv
    simpa [Function.comp_def, mul_one, one_pow] using hcomp
  · have hdd : DifferentiableAt ℝ (deriv (fun _ : ℝ ↦ (1 : ℝ))) (s + t / 2) := by
      have : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ deriv_const x _
      rw [this]; exact differentiableAt_const _
    have hd := polarNullNormal_hasDerivAt (ψ := fun _ ↦ (1 : ℝ)) (θ := s + t / 2)
      (differentiableAt_const _) hdd one_ne_zero
    have hfun : polarNullNormal (fun _ ↦ (1 : ℝ)) =
        fun q ↦ (2 : ℝ)⁻¹ • vec3 (-1) (cos q) (sin q) :=
      funext fun q ↦ by simpa [mul_one] using (constCircle_polar_identities zero_lt_one q).2.1
    have hid := constCircle_polar_identities zero_lt_one (s + t / 2)
    rw [hfun, hid.1, hid.2.2] at hd
    have ha : HasDerivAt (fun q ↦ q + t / 2) 1 s := by
      simpa using (hasDerivAt_id s).add_const (t / 2)
    have hcomp := (hd.scomp s ha).deriv
    simpa [Function.comp_def, mul_one, one_pow] using hcomp
  · have hd := hasDerivAt_lightConePolar_polarTangent (ψ := fun _ ↦ (1 : ℝ)) (θ := s + t / 2)
      (differentiableAt_const _) one_ne_zero
    rw [(constCircle_polar_identities zero_lt_one (s + t / 2)).1] at hd
    have ha : HasDerivAt (fun τ ↦ s + τ / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_add s
    have hcomp := (hd.scomp t ha).deriv
    simpa [Function.comp_def, smul_smul] using hcomp

end Papers.arxiv_2502_06035
