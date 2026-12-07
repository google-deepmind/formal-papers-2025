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
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curve Evolution and Killing Flows on the Light-Cone

This module formalizes the general curve evolution equations and Lemma 3.1 of Yun Yang,
*Geometric flows and space-periodic solitons on the light-cone* (`arXiv:2502.06035v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.curveFlow_normal_component_eq_zero`: tangency (`V = 0`) of any
  smooth curve flow lying on `LC*`.
* `Papers.arxiv_2502_06035.curveFlow_deriv_g`, `Papers.arxiv_2502_06035.curveFlow_deriv_g_div`,
  `Papers.arxiv_2502_06035.curveFlow_deriv_T`, `Papers.arxiv_2502_06035.curveFlow_deriv_Y`,
  `Papers.arxiv_2502_06035.curveFlow_deriv_arcDeriv`,
  `Papers.arxiv_2502_06035.curveFlow_deriv_kg`: metric, Frenet frame, commutator, and curvature
  evolution equations along a curve flow on `LC*`.
* `Papers.arxiv_2502_06035.curveFlow_deriv_Y_printed_counterexample`: explicit smooth curve flow
  witnessing the printed `W_s` typo in the `Y_t` equation of Section 3.
* `Papers.arxiv_2502_06035.preservesMetricAndCurvature_iff_killing_eqns`: Lemma 3.1
  characterizing Killing vector fields along a curve on `LC*`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 3
  (evolution equations (3.1)–(3.2) and Lemma 3.1 `lem-kf-c` at lines 684–725).

## Formalization Notes

* In Section 3, the displayed null-normal evolution equation prints
  `Y_t = -(W_s + W k_g) T - U Y`, whereas differentiating `⟨Y, T⟩_L = 0` yields
  `Y_t = -(U_s + W k_g) T - U Y`. Both the corrected formula (`curveFlow_deriv_Y`) and an explicit
  counterexample to the printed formula (`curveFlow_deriv_Y_printed_counterexample`) are proved
  here.
-/

public section

namespace Papers.arxiv_2502_06035

open MeasureTheory Real Set
open scoped ContDiff Interval Topology

/-! ### 1. Lorentzian frame algebra and multivariable calculus helpers -/

private theorem lorentzInner3_symm (u v : Fin 3 → ℝ) :
    lorentzInner3 u v = lorentzInner3 v u := by
  simp only [lorentzInner3_apply]
  ring

private theorem lorentzInner3_add_left (u v w : Fin 3 → ℝ) :
    lorentzInner3 (u + v) w = lorentzInner3 u w + lorentzInner3 v w := by
  simp only [lorentzInner3_apply, Pi.add_apply]
  ring

private theorem lorentzInner3_add_right (u v w : Fin 3 → ℝ) :
    lorentzInner3 u (v + w) = lorentzInner3 u v + lorentzInner3 u w := by
  simp only [lorentzInner3_apply, Pi.add_apply]
  ring

private theorem lorentzInner3_sub_left (u v w : Fin 3 → ℝ) :
    lorentzInner3 (u - v) w = lorentzInner3 u w - lorentzInner3 v w := by
  simp only [lorentzInner3_apply, Pi.sub_apply]
  ring

private theorem lorentzInner3_sub_right (u v w : Fin 3 → ℝ) :
    lorentzInner3 u (v - w) = lorentzInner3 u v - lorentzInner3 u w := by
  simp only [lorentzInner3_apply, Pi.sub_apply]
  ring

private theorem lorentzInner3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 (c • u) v = c * lorentzInner3 u v := by
  simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem lorentzInner3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 u (c • v) = c * lorentzInner3 u v := by
  simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem hasDerivAt_lorentzInner3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ lorentzInner3 (u τ) (v τ))
      (lorentzInner3 u' (v t) + lorentzInner3 (u t) v') t := by
  have hu0 : HasDerivAt (fun τ ↦ u τ 0) (u' 0) t := (hasDerivAt_pi.mp hu) 0
  have hu1 : HasDerivAt (fun τ ↦ u τ 1) (u' 1) t := (hasDerivAt_pi.mp hu) 1
  have hu2 : HasDerivAt (fun τ ↦ u τ 2) (u' 2) t := (hasDerivAt_pi.mp hu) 2
  have hv0 : HasDerivAt (fun τ ↦ v τ 0) (v' 0) t := (hasDerivAt_pi.mp hv) 0
  have hv1 : HasDerivAt (fun τ ↦ v τ 1) (v' 1) t := (hasDerivAt_pi.mp hv) 1
  have hv2 : HasDerivAt (fun τ ↦ v τ 2) (v' 2) t := (hasDerivAt_pi.mp hv) 2
  have h := ((hu0.neg.mul hv0).add (hu1.mul hv1)).add (hu2.mul hv2)
  convert h using 1
  · ext τ
    simp [lorentzInner3_apply]
  · simp only [lorentzInner3_apply, Pi.neg_apply]
    ring

private theorem lightConeFrame_decomp {r T Y v : Fin 3 → ℝ}
    (hrr : lorentzInner3 r r = 0) (hTT : lorentzInner3 T T = 1) (hYY : lorentzInner3 Y Y = 0)
    (hrT : lorentzInner3 r T = 0) (hTY : lorentzInner3 T Y = 0) (hrY : lorentzInner3 r Y = 1) :
    v = lorentzInner3 v Y • r + lorentzInner3 v T • T + lorentzInner3 v r • Y := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match j with
    | 0 => r i
    | 1 => T i
    | 2 => Y i
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    minkowski12Sign j *
      match i with
      | 0 => Y j
      | 1 => T j
      | 2 => r j
  have hCB : C * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.isValue, minkowski12Sign_zero, minkowski12Sign_one, minkowski12Sign_two]
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hrY
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hTY
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hYY
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hrT
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hTT
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hTY
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hrr
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hrT
    · simpa [lorentzInner3_apply, mul_comm, mul_left_comm, mul_assoc] using hrY
  have hBC : B * C = 1 := mul_eq_one_comm.mp hCB
  have hv : B.mulVec (C.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]
  ext i
  have hvi := congr_fun hv i
  simp only [B, C, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    minkowski12Sign_zero, minkowski12Sign_one, minkowski12Sign_two] at hvi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lorentzInner3_apply]
  linarith

private theorem hasDerivAt_fst_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ interior I) (ht : t ∈ J) :
    HasDerivAt (fun q ↦ f q t) (deriv (fun q ↦ f q t) p) p := by
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ f q t) I :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq, ht⟩)
  exact (hcomp.contDiffAt (mem_interior_iff_mem_nhds.mp hp)).differentiableAt
    (by simp) |>.hasDerivAt

private theorem hasDerivAt_snd_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ I) (ht : t ∈ interior J) :
    HasDerivAt (fun τ ↦ f p τ) (deriv (fun τ ↦ f p τ) t) t := by
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ ↦ f p τ) J :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun τ hτ ↦ ⟨hp, hτ⟩)
  exact (hcomp.contDiffAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
    (by simp) |>.hasDerivAt

private theorem deriv_fst_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {p t : ℝ} (hdiff : DifferentiableAt ℝ (Function.uncurry f) (p, t)) :
    deriv (fun q ↦ f q t) p = fderiv ℝ (Function.uncurry f) (p, t) (1, 0) := by
  have hpath : HasDerivAt (fun q : ℝ ↦ (q, t)) (1, (0 : ℝ)) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p t)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p hpath).deriv

private theorem deriv_snd_eq_fderiv_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {p t : ℝ} (hdiff : DifferentiableAt ℝ (Function.uncurry f) (p, t)) :
    deriv (fun τ ↦ f p τ) t = fderiv ℝ (Function.uncurry f) (p, t) (0, 1) := by
  have hpath : HasDerivAt (fun τ : ℝ ↦ (p, τ)) ((0 : ℝ), 1) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hpath).deriv

private theorem contDiffOn_deriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p t ↦ deriv (fun q ↦ f q t) p))
      (interior I ×ˢ interior J) := by
  have hopen : IsOpen (interior I ×ˢ interior J) := isOpen_interior.prod isOpen_interior
  have hsub : interior I ×ˢ interior J ⊆ I ×ˢ J :=
    prod_mono interior_subset interior_subset
  have hf_int : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (interior I ×ˢ interior J) :=
    hf.mono hsub
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry f)) (interior I ×ˢ interior J) := by
    intro x hx
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) x :=
      hf_int.contDiffAt (hopen.mem_nhds hx)
    exact (hca.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have heval : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) x (1, 0)) (interior I ×ˢ interior J) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd
  refine heval.congr fun x hx ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) x :=
    (hf_int.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  exact deriv_fst_eq_fderiv_uncurry hdiff

private theorem contDiffOn_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p t ↦ deriv (fun τ ↦ f p τ) t))
      (interior I ×ˢ interior J) := by
  have hopen : IsOpen (interior I ×ˢ interior J) := isOpen_interior.prod isOpen_interior
  have hsub : interior I ×ˢ interior J ⊆ I ×ˢ J :=
    prod_mono interior_subset interior_subset
  have hf_int : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (interior I ×ˢ interior J) :=
    hf.mono hsub
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry f)) (interior I ×ˢ interior J) := by
    intro x hx
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) x :=
      hf_int.contDiffAt (hopen.mem_nhds hx)
    exact (hca.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  have heval : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) x (0, 1)) (interior I ×ˢ interior J) :=
    (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfd
  refine heval.congr fun x hx ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) x :=
    (hf_int.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  exact deriv_snd_eq_fderiv_uncurry hdiff

private theorem contDiffOn_deriv_fst_univ_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : Set ℝ} {f : ℝ → ℝ → E} (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (univ ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun p t ↦ deriv (fun q ↦ f q t) p))
      (univ ×ˢ J) := by
  have hud : UniqueDiffOn ℝ (univ ×ˢ J) := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hJ
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fderivWithin ℝ (Function.uncurry f) (univ ×ˢ J)) (univ ×ˢ J) :=
    hf.fderivWithin hud (by simp)
  have heval : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry f) (univ ×ˢ J) x (1, 0)) (univ ×ˢ J) :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd
  refine heval.congr fun x hx ↦ ?_
  rcases x with ⟨p, t⟩
  have hfdw : HasFDerivWithinAt (Function.uncurry f)
      (fderivWithin ℝ (Function.uncurry f) (univ ×ˢ J) (p, t)) (univ ×ˢ J) (p, t) :=
    (hf.differentiableOn (by simp) (p, t) hx).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun q : ℝ ↦ (q, t)) (1, (0 : ℝ)) univ p :=
    ((hasDerivAt_id p).prodMk (hasDerivAt_const p t)).hasDerivWithinAt
  have hmaps : MapsTo (fun q : ℝ ↦ (q, t)) univ (univ ×ˢ J) := fun _ _ ↦ ⟨trivial, hx.2⟩
  have hcomp : HasDerivWithinAt (Function.uncurry f ∘ fun q : ℝ ↦ (q, t))
      (fderivWithin ℝ (Function.uncurry f) (univ ×ˢ J) (p, t) (1, 0)) univ p :=
    hfdw.comp_hasDerivWithinAt p hpath hmaps
  exact (hcomp.hasDerivAt Filter.univ_mem).deriv

private theorem contDiffOn_arcDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (I ×ˢ J))
    (hg0 : ∀ p ∈ I, ∀ t ∈ J, g p t ≠ 0)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (arcDeriv g f)) (interior I ×ˢ interior J) := by
  have hsub : interior I ×ˢ interior J ⊆ I ×ˢ J := prod_mono interior_subset interior_subset
  have hginv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹)
      (interior I ×ˢ interior J) :=
    (hg.mono hsub).inv fun x hx ↦ hg0 x.1 (interior_subset hx.1) x.2 (interior_subset hx.2)
  have hfp := contDiffOn_deriv_fst hf
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹ • deriv (fun q ↦ f q x.2) x.1)
      (interior I ×ˢ interior J) := hginv.smul hfp
  refine hprod.congr fun x _ ↦ ?_
  simp only [Function.uncurry, arcDeriv_apply]

private theorem contDiffOn_arcDeriv_univ_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : Set ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E}
    (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ J))
    (hg0 : ∀ p, ∀ t ∈ J, g p t ≠ 0)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (univ ×ˢ J)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (arcDeriv g f)) (univ ×ˢ J) := by
  have hginv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹) (univ ×ˢ J) :=
    hg.inv fun x hx ↦ hg0 x.1 x.2 hx.2
  have hfp := contDiffOn_deriv_fst_univ_prod hJ hf
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × ℝ ↦ (g x.1 x.2)⁻¹ • deriv (fun q ↦ f q x.2) x.1) (univ ×ˢ J) :=
    hginv.smul hfp
  refine hprod.congr fun x _ ↦ ?_
  simp only [Function.uncurry, arcDeriv_apply]

private theorem mixed_deriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ deriv (fun q ↦ f q τ) p) t = deriv (fun q ↦ deriv (fun τ ↦ f q τ) t) p := by
  have hmem : (p, t) ∈ interior I ×ˢ interior J := ⟨hp, ht⟩
  have hca : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (p, t) :=
    hf.contDiffAt (mem_interior_iff_mem_nhds.mp (by rw [interior_prod_eq]; exact hmem))
  have hf' : ∀ᶠ x in 𝓝 (p, t),
      HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) x) x := by
    have h_ev := (hca.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)
    filter_upwards [h_ev] with x hx
    exact hx.differentiableAt_one.hasFDerivAt
  have hf'' : HasFDerivAt (fderiv ℝ (Function.uncurry f))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (p, t)) (p, t) :=
    ((hca.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually_of_real hf' hf'' (1, 0) (0, 1)
  have hdiff_ev : ∀ᶠ x in 𝓝 (p, t), DifferentiableAt ℝ (Function.uncurry f) x :=
    hf'.mono fun _ hx ↦ hx.differentiableAt
  have h1 : deriv (fun τ ↦ deriv (fun q ↦ f q τ) p) t =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (p, t) (0, 1) (1, 0) := by
    have hev : (fun τ ↦ deriv (fun q ↦ f q τ) p) =ᶠ[𝓝 t]
        (fun τ ↦ fderiv ℝ (Function.uncurry f) (p, τ) (1, 0)) := by
      have hcont : ContinuousAt (fun τ : ℝ ↦ (p, τ)) t := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.eventually hdiff_ev] with τ hτ
      exact deriv_fst_eq_fderiv_uncurry hτ
    rw [hev.deriv_eq]
    have hpath : HasDerivAt (fun τ : ℝ ↦ (p, τ)) ((0 : ℝ), 1) t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    have hcomp := ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (p, t)
      hf'').comp_hasDerivAt t hpath
    exact hcomp.deriv
  have h2 : deriv (fun q ↦ deriv (fun τ ↦ f q τ) t) p =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (p, t) (1, 0) (0, 1) := by
    have hev : (fun q ↦ deriv (fun τ ↦ f q τ) t) =ᶠ[𝓝 p]
        (fun q ↦ fderiv ℝ (Function.uncurry f) (q, t) (0, 1)) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ (q, t)) p := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hcont.eventually hdiff_ev] with q hq
      exact deriv_snd_eq_fderiv_uncurry hq
    rw [hev.deriv_eq]
    have hpath : HasDerivAt (fun q : ℝ ↦ (q, t)) (1, (0 : ℝ)) p :=
      (hasDerivAt_id p).prodMk (hasDerivAt_const p t)
    have hcomp := ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (p, t)
      hf'').comp_hasDerivAt p hpath
    exact hcomp.deriv
  rw [h1, h2, hsym]

private theorem arcDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → E} {p t : ℝ}
    (hf₁ : DifferentiableAt ℝ (fun q ↦ f₁ q t) p)
    (hf₂ : DifferentiableAt ℝ (fun q ↦ f₂ q t) p) :
    arcDeriv g (fun q τ ↦ f₁ q τ + f₂ q τ) p t = arcDeriv g f₁ p t + arcDeriv g f₂ p t := by
  simp only [arcDeriv_apply, deriv_fun_add hf₁ hf₂, smul_add]

private theorem arcDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → E} {p t : ℝ}
    (hf₁ : DifferentiableAt ℝ (fun q ↦ f₁ q t) p)
    (hf₂ : DifferentiableAt ℝ (fun q ↦ f₂ q t) p) :
    arcDeriv g (fun q τ ↦ f₁ q τ - f₂ q τ) p t = arcDeriv g f₁ p t - arcDeriv g f₂ p t := by
  simp only [arcDeriv_apply, deriv_fun_sub hf₁ hf₂, smul_sub]

private theorem arcDeriv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E} {p t : ℝ} :
    arcDeriv g (fun q τ ↦ -f q τ) p t = -arcDeriv g f p t := by
  simp only [arcDeriv_apply, deriv.fun_neg, smul_neg]

private theorem arcDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g a : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (ha : DifferentiableAt ℝ (fun q ↦ a q t) p)
    (hf : DifferentiableAt ℝ (fun q ↦ f q t) p) :
    arcDeriv g (fun q τ ↦ a q τ • f q τ) p t =
      arcDeriv g a p t • f p t + a p t • arcDeriv g f p t := by
  simp only [arcDeriv_apply, deriv_fun_smul ha hf, smul_add, smul_eq_mul, smul_smul, mul_comm,
    add_comm]

private theorem arcDeriv_mul {g a b : ℝ → ℝ → ℝ} {p t : ℝ}
    (ha : DifferentiableAt ℝ (fun q ↦ a q t) p)
    (hb : DifferentiableAt ℝ (fun q ↦ b q t) p) :
    arcDeriv g (fun q τ ↦ a q τ * b q τ) p t =
      arcDeriv g a p t * b p t + a p t * arcDeriv g b p t := by
  simpa [smul_eq_mul] using arcDeriv_smul (E := ℝ) ha hb

private theorem arcDeriv_div {g a b : ℝ → ℝ → ℝ} {p t : ℝ}
    (ha : DifferentiableAt ℝ (fun q ↦ a q t) p)
    (hb : DifferentiableAt ℝ (fun q ↦ b q t) p) (hb0 : b p t ≠ 0) :
    arcDeriv g (fun q τ ↦ a q τ / b q τ) p t =
      (arcDeriv g a p t * b p t - a p t * arcDeriv g b p t) / b p t ^ 2 := by
  simp only [arcDeriv_apply, smul_eq_mul, deriv_fun_div ha hb hb0]
  ring

private theorem arcDeriv_pow {g a : ℝ → ℝ → ℝ} {p t : ℝ} (n : ℕ)
    (ha : DifferentiableAt ℝ (fun q ↦ a q t) p) :
    arcDeriv g (fun q τ ↦ a q τ ^ n) p t = n * a p t ^ (n - 1) * arcDeriv g a p t := by
  simp only [arcDeriv_apply, smul_eq_mul, deriv_fun_pow ha]
  ring

private theorem arcDeriv_const_mul {g a : ℝ → ℝ → ℝ} {c p t : ℝ} :
    arcDeriv g (fun q τ ↦ c * a q τ) p t = c * arcDeriv g a p t := by
  simp only [arcDeriv_apply, smul_eq_mul, deriv_const_mul_field]
  ring

private theorem deriv_arcDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ → E} {p t : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (I ×ˢ J))
    (hg0 : g p t ≠ 0)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ arcDeriv g f p τ) t =
      arcDeriv g (fun q τ ↦ deriv (fun σ ↦ f q σ) τ) p t -
        (deriv (fun τ ↦ g p τ) t / g p t) • arcDeriv g f p t := by
  have hgt : HasDerivAt (fun τ ↦ g p τ) (deriv (fun τ ↦ g p τ) t) t :=
    hasDerivAt_snd_of_contDiffOn hg (interior_subset hp) ht
  have hginv : HasDerivAt (fun τ ↦ (g p τ)⁻¹) (-(deriv (fun τ ↦ g p τ) t / g p t ^ 2)) t := by
    convert hgt.fun_inv hg0 using 1
    ring
  have hfp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun q τ ↦ deriv (fun x ↦ f x τ) q))
      (interior I ×ˢ interior J) := contDiffOn_deriv_fst hf
  have hfp_t : HasDerivAt (fun τ ↦ deriv (fun q ↦ f q τ) p)
      (deriv (fun τ ↦ deriv (fun q ↦ f q τ) p) t) t := by
    have hmem_t : t ∈ interior (interior J) := by simpa [interior_interior] using ht
    exact hasDerivAt_snd_of_contDiffOn hfp_cd hp hmem_t
  have hprod : HasDerivAt (fun τ ↦ (g p τ)⁻¹ • deriv (fun q ↦ f q τ) p)
      ((-(deriv (fun τ ↦ g p τ) t / g p t ^ 2)) • deriv (fun q ↦ f q t) p +
        (g p t)⁻¹ • deriv (fun τ ↦ deriv (fun q ↦ f q τ) p) t) t := by
    convert hginv.fun_smul hfp_t using 1
    rw [add_comm]
  have hderiv : deriv (fun τ ↦ arcDeriv g f p τ) t =
      (-(deriv (fun τ ↦ g p τ) t / g p t ^ 2)) • deriv (fun q ↦ f q t) p +
        (g p t)⁻¹ • deriv (fun τ ↦ deriv (fun q ↦ f q τ) p) t := by
    simpa only [arcDeriv_apply] using hprod.deriv
  rw [hderiv, mixed_deriv_comm hf hp ht]
  simp only [arcDeriv_apply, smul_smul, neg_smul, sub_eq_add_neg, add_comm]
  congr 2
  field_simp [hg0]

/-! ### 2. Tangency, metric/frame/curvature evolution, and Lemma 3.1 (Section 3) -/

/-- Any smooth curve flow `∂_t r = U r + V Y + W T` remaining on `LC*` is tangent to `LC*`,
so its null-normal velocity component vanishes (`V = 0`). -/
theorem curveFlow_normal_component_eq_zero {J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {U V W p t : ℝ} (ht : t ∈ interior J)
    (hcone : ∀ τ ∈ J, r p τ ∈ rightLightCone)
    (hrT : lorentzInner3 (r p t) (T p t) = 0)
    (hrY : lorentzInner3 (r p t) (Y p t) = 1)
    (hdr : HasDerivAt (fun τ ↦ r p τ) (U • r p t + V • Y p t + W • T p t) t) :
    V = 0 := by
  have h0 : HasDerivAt (fun τ ↦ lorentzInner3 (r p τ) (r p τ)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
    exact (mem_rightLightCone_iff.mp (hcone τ hτ)).2
  have h1 := hasDerivAt_lorentzInner3 hdr hdr
  have heq : lorentzInner3 (U • r p t + V • Y p t + W • T p t) (r p t) +
      lorentzInner3 (r p t) (U • r p t + V • Y p t + W • T p t) = 0 := h1.unique h0
  have hrr : lorentzInner3 (r p t) (r p t) = 0 :=
    (mem_rightLightCone_iff.mp (hcone t (interior_subset ht))).2
  rw [lorentzInner3_symm _ (r p t), lorentzInner3_add_right, lorentzInner3_add_right,
    lorentzInner3_smul_right, lorentzInner3_smul_right, lorentzInner3_smul_right,
    hrr, hrY, hrT] at heq
  linarith

private theorem curveFlow_mixed_r_eq {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ}
    {g kg U W : ℝ → ℝ → ℝ} (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ g p τ) t • T p t + g p t • deriv (fun τ ↦ T p τ) t =
      (deriv (fun q ↦ U q t) p • r p t + U p t • (g p t • T p t)) +
        (deriv (fun q ↦ W q t) p • T p t +
          W p t • (g p t • (kg p t • r p t - Y p t))) := by
  have hpI : p ∈ I := interior_subset hp
  have htJ : t ∈ J := interior_subset ht
  have hgt := hasDerivAt_snd_of_contDiffOn hf.contDiffOn_g hpI ht
  have hTt := hasDerivAt_snd_of_contDiffOn hf.contDiffOn_T hpI ht
  have h_pt : deriv (fun τ ↦ deriv (fun q ↦ r q τ) p) t =
      deriv (fun τ ↦ g p τ) t • T p t + g p t • deriv (fun τ ↦ T p τ) t := by
    have hev : (fun τ ↦ deriv (fun q ↦ r q τ) p) =ᶠ[𝓝 t] (fun τ ↦ g p τ • T p τ) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
      exact hf.deriv_p_r p hpI τ hτ
    rw [hev.deriv_eq]
    simpa only [add_comm] using (hgt.fun_smul hTt).deriv
  have hUp := hasDerivAt_fst_of_contDiffOn hf.contDiffOn_U hp htJ
  have hrp : HasDerivAt (fun q ↦ r q t) (g p t • T p t) p := by
    rw [← hf.deriv_p_r p hpI t htJ]
    exact hasDerivAt_fst_of_contDiffOn hf.contDiffOn_r hp htJ
  have hWp := hasDerivAt_fst_of_contDiffOn hf.contDiffOn_W hp htJ
  have hTp : HasDerivAt (fun q ↦ T q t) (g p t • (kg p t • r p t - Y p t)) p := by
    rw [← hf.deriv_p_T p hpI t htJ]
    exact hasDerivAt_fst_of_contDiffOn hf.contDiffOn_T hp htJ
  have h_tp : deriv (fun q ↦ deriv (fun τ ↦ r q τ) t) p =
      (deriv (fun q ↦ U q t) p • r p t + U p t • (g p t • T p t)) +
        (deriv (fun q ↦ W q t) p • T p t +
          W p t • (g p t • (kg p t • r p t - Y p t))) := by
    have hev : (fun q ↦ deriv (fun τ ↦ r q τ) t) =ᶠ[𝓝 p]
        (fun q ↦ U q t • r q t + W q t • T q t) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq
      exact hf.deriv_t_r q hq t htJ
    rw [hev.deriv_eq]
    have h1 := (hUp.fun_smul hrp).fun_add (hWp.fun_smul hTp)
    simpa only [add_comm (U p t • (g p t • T p t)),
      add_comm (W p t • (g p t • (kg p t • r p t - Y p t)))] using h1.deriv
  have hcomm := mixed_deriv_comm hf.contDiffOn_r hp ht
  rw [h_pt, h_tp] at hcomm
  exact hcomm

/-- Metric evolution equation `g_t = g (U + W_s)` along a curve flow on `LC*`. -/
theorem curveFlow_deriv_g {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ g p τ) t = g p t * (U p t + arcDeriv g W p t) := by
  have hpI : p ∈ I := interior_subset hp
  have htJ : t ∈ J := interior_subset ht
  have hTt := hasDerivAt_snd_of_contDiffOn hf.contDiffOn_T hpI ht
  have hTT_t : lorentzInner3 (deriv (fun τ ↦ T p τ) t) (T p t) = 0 := by
    have hconst : HasDerivAt (fun τ ↦ lorentzInner3 (T p τ) (T p τ)) 0 t := by
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
      exact hf.inner_T_self p hpI τ hτ
    have heq := (hasDerivAt_lorentzInner3 hTt hTt).unique hconst
    rw [lorentzInner3_symm (T p t)] at heq
    linarith
  have hinner := congr_arg (fun v ↦ lorentzInner3 v (T p t)) (curveFlow_mixed_r_eq hf hp ht)
  simp only [lorentzInner3_add_left, lorentzInner3_sub_left, lorentzInner3_smul_left,
    hf.inner_T_self p hpI t htJ, hf.inner_r_T p hpI t htJ,
    lorentzInner3_symm (Y p t) (T p t), hf.inner_T_Y p hpI t htJ, hTT_t] at hinner
  have hgne : g p t ≠ 0 := (hf.g_pos p hpI t htJ).ne'
  rw [arcDeriv_apply, smul_eq_mul]
  field_simp [hgne]
  linarith

/-- Logarithmic metric evolution equation `g_t / g = U + W_s` (equation (3.1)). -/
theorem curveFlow_deriv_g_div {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ g p τ) t / g p t = U p t + arcDeriv g W p t := by
  have hgne : g p t ≠ 0 := (hf.g_pos p (interior_subset hp) t (interior_subset ht)).ne'
  rw [curveFlow_deriv_g hf hp ht, mul_div_cancel_left₀ _ hgne]

/-- Tangent evolution equation `T_t = (U_s + W k_g) r - W Y` along a curve flow on `LC*`. -/
theorem curveFlow_deriv_T {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ T p τ) t =
      (arcDeriv g U p t + W p t * kg p t) • r p t - W p t • Y p t := by
  have hgne : g p t ≠ 0 := (hf.g_pos p (interior_subset hp) t (interior_subset ht)).ne'
  have hcomm := curveFlow_mixed_r_eq hf hp ht
  rw [curveFlow_deriv_g hf hp ht] at hcomm
  ext i
  have hi := congr_fun hcomm i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, arcDeriv_apply] at hi ⊢
  apply mul_left_cancel₀ hgne
  have hgW : g p t * (U p t + (g p t)⁻¹ * deriv (fun q ↦ W q t) p) =
      g p t * U p t + deriv (fun q ↦ W q t) p := by
    field_simp [hgne]
  have hgU : g p t * ((g p t)⁻¹ * deriv (fun q ↦ U q t) p) = deriv (fun q ↦ U q t) p := by
    field_simp [hgne]
  rw [hgW] at hi
  linear_combination hi - hgU * r p t i

/-- Null-normal evolution equation `Y_t = -(U_s + W k_g) T - U Y` along a curve flow on `LC*`. -/
theorem curveFlow_deriv_Y {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ Y p τ) t =
      -(arcDeriv g U p t + W p t * kg p t) • T p t - U p t • Y p t := by
  have hpI : p ∈ I := interior_subset hp
  have htJ : t ∈ J := interior_subset ht
  have hrt : HasDerivAt (fun τ ↦ r p τ) (U p t • r p t + W p t • T p t) t := by
    rw [← hf.deriv_t_r p hpI t htJ]
    exact hasDerivAt_snd_of_contDiffOn hf.contDiffOn_r hpI ht
  have hTt : HasDerivAt (fun τ ↦ T p τ)
      ((arcDeriv g U p t + W p t * kg p t) • r p t - W p t • Y p t) t := by
    rw [← curveFlow_deriv_T hf hp ht]
    exact hasDerivAt_snd_of_contDiffOn hf.contDiffOn_T hpI ht
  have hYt := hasDerivAt_snd_of_contDiffOn hf.contDiffOn_Y hpI ht
  have hYY_t : lorentzInner3 (deriv (fun τ ↦ Y p τ) t) (Y p t) = 0 := by
    have hconst : HasDerivAt (fun τ ↦ lorentzInner3 (Y p τ) (Y p τ)) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
      exact hf.inner_Y_self p hpI τ hτ
    have heq := (hasDerivAt_lorentzInner3 hYt hYt).unique hconst
    rw [lorentzInner3_symm (Y p t)] at heq
    linarith
  have hYT_t : lorentzInner3 (deriv (fun τ ↦ Y p τ) t) (T p t) =
      -(arcDeriv g U p t + W p t * kg p t) := by
    have hconst : HasDerivAt (fun τ ↦ lorentzInner3 (Y p τ) (T p τ)) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
      rw [lorentzInner3_symm]
      exact hf.inner_T_Y p hpI τ hτ
    have heq := (hasDerivAt_lorentzInner3 hYt hTt).unique hconst
    rw [lorentzInner3_sub_right, lorentzInner3_smul_right, lorentzInner3_smul_right,
      lorentzInner3_symm (Y p t) (r p t), hf.inner_r_Y p hpI t htJ,
      hf.inner_Y_self p hpI t htJ] at heq
    linarith
  have hYr_t : lorentzInner3 (deriv (fun τ ↦ Y p τ) t) (r p t) = -U p t := by
    have hconst : HasDerivAt (fun τ ↦ lorentzInner3 (Y p τ) (r p τ)) 0 t := by
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
      rw [lorentzInner3_symm]
      exact hf.inner_r_Y p hpI τ hτ
    have heq := (hasDerivAt_lorentzInner3 hYt hrt).unique hconst
    rw [lorentzInner3_add_right, lorentzInner3_smul_right, lorentzInner3_smul_right,
      lorentzInner3_symm (Y p t) (r p t), hf.inner_r_Y p hpI t htJ,
      lorentzInner3_symm (Y p t) (T p t), hf.inner_T_Y p hpI t htJ] at heq
    linarith
  have hrr : lorentzInner3 (r p t) (r p t) = 0 :=
    (mem_rightLightCone_iff.mp (hf.mem_cone p hpI t htJ)).2
  have hdecomp := lightConeFrame_decomp hrr (hf.inner_T_self p hpI t htJ)
    (hf.inner_Y_self p hpI t htJ) (hf.inner_r_T p hpI t htJ) (hf.inner_T_Y p hpI t htJ)
    (hf.inner_r_Y p hpI t htJ) (v := deriv (fun τ ↦ Y p τ) t)
  rw [hYY_t, hYT_t, hYr_t] at hdecomp
  simpa [zero_smul, zero_add, neg_smul, sub_eq_add_neg] using hdecomp

/-- Counterexample to the printed null-normal evolution equation `Y_t = -(W_s + W k_g) T - U Y`
in Section 3 of the paper: for `r(p, t) = lightConePolar (exp (t sin p)) p` with `U(p, t) = sin p`
and `W = 0`, at `(p, t) = (0, 0)` we have `U_s = 1 ≠ 0 = W_s` and hence `Y_t(0, 0) = -T(0, 0) ≠ 0`.
-/
theorem curveFlow_deriv_Y_printed_counterexample :
    ∃ (r T Y : ℝ → ℝ → Fin 3 → ℝ) (g kg U W : ℝ → ℝ → ℝ),
      IsLightConeCurveFlow univ univ r T Y g kg U W ∧
      deriv (fun τ ↦ Y 0 τ) 0 ≠
        -(arcDeriv g W 0 0 + W 0 0 * kg 0 0) • T 0 0 - U 0 0 • Y 0 0 := by
  let ψ : ℝ → ℝ → ℝ := fun p t ↦ Real.exp (t * Real.sin p)
  let a : ℝ → ℝ → ℝ := fun p t ↦ t * Real.cos p
  let r : ℝ → ℝ → Fin 3 → ℝ := fun p t ↦ lightConePolar (ψ p t) p
  let T : ℝ → ℝ → Fin 3 → ℝ := fun p t ↦
    vec3 (a p t) (a p t * Real.cos p - Real.sin p) (a p t * Real.sin p + Real.cos p)
  let Y : ℝ → ℝ → Fin 3 → ℝ := fun p t ↦
    (2 * ψ p t)⁻¹ • vec3
      (-(1 + a p t ^ 2))
      ((1 - a p t ^ 2) * Real.cos p + 2 * a p t * Real.sin p)
      (-(2 * a p t) * Real.cos p + (1 - a p t ^ 2) * Real.sin p)
  let g : ℝ → ℝ → ℝ := ψ
  let kg : ℝ → ℝ → ℝ := fun p t ↦ -(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2)
  let U : ℝ → ℝ → ℝ := fun p _ ↦ Real.sin p
  let W : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hψ_pos : ∀ p t, 0 < ψ p t := fun p t ↦ Real.exp_pos _
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ) :=
    (contDiff_snd.mul (Real.contDiff_sin.comp contDiff_fst)).exp
  have ha_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a) :=
    contDiff_snd.mul (Real.contDiff_cos.comp contDiff_fst)
  have hcos_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ Real.cos x.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ Real.sin x.1) :=
    Real.contDiff_sin.comp contDiff_fst
  have hflow : IsLightConeCurveFlow univ univ r T Y g kg U W := by
    refine
      { contDiffOn_r := ?_
        contDiffOn_T := ?_
        contDiffOn_Y := ?_
        contDiffOn_g := hψ_cd.contDiffOn
        contDiffOn_kg := ?_
        contDiffOn_U := hsin_cd.contDiffOn
        contDiffOn_W := contDiff_const.contDiffOn
        mem_cone := fun p _ t _ ↦ ?_
        g_pos := fun p _ t _ ↦ hψ_pos p t
        inner_T_self := fun p _ t _ ↦ ?_
        inner_Y_self := fun p _ t _ ↦ ?_
        inner_r_T := fun p _ t _ ↦ ?_
        inner_T_Y := fun p _ t _ ↦ ?_
        inner_r_Y := fun p _ t _ ↦ ?_
        deriv_p_r := fun p _ t _ ↦ ?_
        deriv_p_T := fun p _ t _ ↦ ?_
        deriv_p_Y := fun p _ t _ ↦ ?_
        deriv_t_r := fun p _ t _ ↦ ?_ }
    · refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
      fin_cases i
      · exact contDiffOn_univ.mp (hψ_cd.contDiffOn.congr fun x _ ↦
          lightConePolar_zero (ψ x.1 x.2) x.1)
      · exact contDiffOn_univ.mp ((hψ_cd.mul hcos_cd).contDiffOn.congr fun x _ ↦
          lightConePolar_one (ψ x.1 x.2) x.1)
      · exact contDiffOn_univ.mp ((hψ_cd.mul hsin_cd).contDiffOn.congr fun x _ ↦
          lightConePolar_two (ψ x.1 x.2) x.1)
    · refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
      fin_cases i
      · exact contDiffOn_univ.mp (ha_cd.contDiffOn.congr fun x _ ↦ vec3_zero _ _ _)
      · exact contDiffOn_univ.mp (((ha_cd.mul hcos_cd).sub hsin_cd).contDiffOn.congr fun x _ ↦
          vec3_one _ _ _)
      · exact contDiffOn_univ.mp (((ha_cd.mul hsin_cd).add hcos_cd).contDiffOn.congr fun x _ ↦
          vec3_two _ _ _)
    · have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ (2 * ψ x.1 x.2)⁻¹) :=
        (contDiff_const.mul hψ_cd).inv fun x ↦ mul_ne_zero two_ne_zero (hψ_pos x.1 x.2).ne'
      refine (hinv.smul (contDiff_pi.mpr fun i ↦ ?_)).contDiffOn
      fin_cases i
      · exact contDiffOn_univ.mp (((contDiff_const (c := (1 : ℝ))).add
          (ha_cd.pow 2)).neg.contDiffOn.congr fun x _ ↦ vec3_zero _ _ _)
      · exact contDiffOn_univ.mp ((((contDiff_const (c := (1 : ℝ))).sub (ha_cd.pow 2)).mul
          hcos_cd |>.add ((contDiff_const (c := (2 : ℝ))).mul ha_cd |>.mul
          hsin_cd)).contDiffOn.congr fun x _ ↦ vec3_one _ _ _)
      · exact contDiffOn_univ.mp ((((contDiff_const (c := (2 : ℝ))).mul ha_cd).neg.mul
          hcos_cd |>.add (((contDiff_const (c := (1 : ℝ))).sub (ha_cd.pow 2)).mul
          hsin_cd)).contDiffOn.congr fun x _ ↦ vec3_two _ _ _)
    · have hnum : ContDiff ℝ (⊤ : ℕ∞)
          (fun x : ℝ × ℝ ↦ -(1 + a x.1 x.2 ^ 2 + 2 * x.2 * Real.sin x.1)) :=
        ((contDiff_const.add (ha_cd.pow 2)).add
          ((contDiff_const.mul contDiff_snd).mul hsin_cd)).neg
      have hden : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ 2 * ψ x.1 x.2 ^ 2) :=
        contDiff_const.mul (hψ_cd.pow 2)
      exact (hnum.div hden fun x ↦ by have := hψ_pos x.1 x.2; positivity).contDiffOn
    · refine mem_rightLightCone_iff.mpr
        ⟨by simpa only [r, lightConePolar_zero] using hψ_pos p t, ?_⟩
      simp only [r, lightConePolar_zero, lightConePolar_one, lightConePolar_two,
        lorentzInner3_apply]
      nlinarith [Real.sin_sq_add_cos_sq p]
    · simp only [T, vec3_zero, vec3_one, vec3_two, lorentzInner3_apply]
      nlinarith [Real.sin_sq_add_cos_sq p]
    · simp only [Y, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
        lorentzInner3_apply]
      have hne : ψ p t ≠ 0 := (hψ_pos p t).ne'
      field_simp [hne]
      linear_combination (a p t ^ 2 + 1) ^ 2 * Real.sin_sq_add_cos_sq p
    · simp only [r, T, lightConePolar_zero, lightConePolar_one, lightConePolar_two,
        vec3_zero, vec3_one, vec3_two, lorentzInner3_apply]
      linear_combination (ψ p t * a p t) * Real.sin_sq_add_cos_sq p
    · simp only [T, Y, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two,
        lorentzInner3_apply]
      have hne : ψ p t ≠ 0 := (hψ_pos p t).ne'
      field_simp [hne]
      linear_combination (-a p t * (1 + a p t ^ 2)) * Real.sin_sq_add_cos_sq p
    · simp only [r, Y, Pi.smul_apply, smul_eq_mul, lightConePolar_zero, lightConePolar_one,
        lightConePolar_two, vec3_zero, vec3_one, vec3_two, lorentzInner3_apply]
      have hne : ψ p t ≠ 0 := (hψ_pos p t).ne'
      field_simp [hne]
      linear_combination (1 - a p t ^ 2) * Real.sin_sq_add_cos_sq p
    · have hψp : HasDerivAt (fun q ↦ ψ q t) (a p t * ψ p t) p := by
        have h := ((Real.hasDerivAt_sin p).const_mul t).exp
        simpa [ψ, a, mul_comm, mul_left_comm, mul_assoc] using h
      have hrp : HasDerivAt (fun q ↦ r q t) (g p t • T p t) p := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simpa [r, g, T, lightConePolar_zero, vec3_zero, mul_comm] using hψp
        · have h := hψp.fun_mul (Real.hasDerivAt_cos p)
          convert h using 1
          · ext q; simp [r, lightConePolar_one]
          · simp only [g, T, Pi.smul_apply, smul_eq_mul]
            change g p t * vec3 (a p t) (a p t * Real.cos p - Real.sin p)
                (a p t * Real.sin p + Real.cos p) 1 = _
            rw [vec3_one]
            ring
        · have h := hψp.fun_mul (Real.hasDerivAt_sin p)
          convert h using 1
          · ext q; simp [r, lightConePolar_two]
          · simp only [g, T, Pi.smul_apply, smul_eq_mul]
            change g p t * vec3 (a p t) (a p t * Real.cos p - Real.sin p)
                (a p t * Real.sin p + Real.cos p) 2 = _
            rw [vec3_two]
            ring
      exact hrp.deriv
    · have hap : HasDerivAt (fun q ↦ a q t) (-(t * Real.sin p)) p := by
        simpa [a, mul_neg] using (Real.hasDerivAt_cos p).const_mul t
      have hTp : HasDerivAt (fun q ↦ T q t) (g p t • (kg p t • r p t - Y p t)) p := by
        rw [hasDerivAt_pi]
        intro i
        have hne : ψ p t ≠ 0 := (hψ_pos p t).ne'
        fin_cases i
        · convert hap using 1
          · ext q; simp [T, vec3_zero]
          · simp only [g, kg, r, Y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            change ψ p t * ((-(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2)) *
              lightConePolar (ψ p t) p 0 - (2 * ψ p t)⁻¹ * vec3 (-(1 + a p t ^ 2))
                ((1 - a p t ^ 2) * Real.cos p + 2 * a p t * Real.sin p)
                (-(2 * a p t) * Real.cos p + (1 - a p t ^ 2) * Real.sin p) 0) = _
            rw [lightConePolar_zero, vec3_zero]
            field_simp [hne]
            ring
        · have h := (hap.fun_mul (Real.hasDerivAt_cos p)).fun_sub (Real.hasDerivAt_sin p)
          convert h using 1
          · ext q; simp [T, vec3_one]
          · simp only [g, kg, r, Y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            change ψ p t * ((-(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2)) *
              lightConePolar (ψ p t) p 1 - (2 * ψ p t)⁻¹ * vec3 (-(1 + a p t ^ 2))
                ((1 - a p t ^ 2) * Real.cos p + 2 * a p t * Real.sin p)
                (-(2 * a p t) * Real.cos p + (1 - a p t ^ 2) * Real.sin p) 1) = _
            rw [lightConePolar_one, vec3_one]
            field_simp [hne]
            ring
        · have h := (hap.fun_mul (Real.hasDerivAt_sin p)).fun_add (Real.hasDerivAt_cos p)
          convert h using 1
          · ext q; simp [T, vec3_two]
          · simp only [g, kg, r, Y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            change ψ p t * ((-(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2)) *
              lightConePolar (ψ p t) p 2 - (2 * ψ p t)⁻¹ * vec3 (-(1 + a p t ^ 2))
                ((1 - a p t ^ 2) * Real.cos p + 2 * a p t * Real.sin p)
                (-(2 * a p t) * Real.cos p + (1 - a p t ^ 2) * Real.sin p) 2) = _
            rw [lightConePolar_two, vec3_two]
            field_simp [hne]
            ring
      exact hTp.deriv
    · have hψp : HasDerivAt (fun q ↦ ψ q t) (a p t * ψ p t) p := by
        have h := ((Real.hasDerivAt_sin p).const_mul t).exp
        simpa [ψ, a, mul_comm, mul_left_comm, mul_assoc] using h
      have hap : HasDerivAt (fun q ↦ a q t) (-(t * Real.sin p)) p := by
        simpa [a, mul_neg] using (Real.hasDerivAt_cos p).const_mul t
      have hne : ψ p t ≠ 0 := (hψ_pos p t).ne'
      have hinvp : HasDerivAt (fun q ↦ (2 * ψ q t)⁻¹) (-(a p t / (2 * ψ p t))) p := by
        have h := (hψp.const_mul 2).fun_inv (by have := hψ_pos p t; positivity)
        convert h using 1
        field_simp [hne]
      have hYp : HasDerivAt (fun q ↦ Y q t) ((-(g p t * kg p t)) • T p t) p := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · have h0 := ((hap.fun_pow 2).const_add 1).fun_neg
          convert hinvp.fun_mul h0 using 1
          · ext q; simp [Y, vec3_zero]
          · simp only [g, kg, T, Pi.smul_apply, smul_eq_mul]
            change -(ψ p t * (-(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2))) *
              vec3 (a p t) (a p t * Real.cos p - Real.sin p)
                (a p t * Real.sin p + Real.cos p) 0 = _
            rw [vec3_zero]
            field_simp [hne]
            ring
        · have h1 := (((hap.fun_pow 2).const_sub 1).fun_mul (Real.hasDerivAt_cos p)).fun_add
            ((hap.const_mul 2).fun_mul (Real.hasDerivAt_sin p))
          convert hinvp.fun_mul h1 using 1
          · ext q; simp [Y, vec3_one]
          · simp only [g, kg, T, Pi.smul_apply, smul_eq_mul]
            change -(ψ p t * (-(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2))) *
              vec3 (a p t) (a p t * Real.cos p - Real.sin p)
                (a p t * Real.sin p + Real.cos p) 1 = _
            rw [vec3_one]
            field_simp [hne]
            ring
        · have h2 := (((hap.const_mul 2).fun_neg).fun_mul (Real.hasDerivAt_cos p)).fun_add
            (((hap.fun_pow 2).const_sub 1).fun_mul (Real.hasDerivAt_sin p))
          convert hinvp.fun_mul h2 using 1
          · ext q; simp [Y, vec3_two]
          · simp only [g, kg, T, Pi.smul_apply, smul_eq_mul]
            change -(ψ p t * (-(1 + a p t ^ 2 + 2 * t * Real.sin p) / (2 * ψ p t ^ 2))) *
              vec3 (a p t) (a p t * Real.cos p - Real.sin p)
                (a p t * Real.sin p + Real.cos p) 2 = _
            rw [vec3_two]
            field_simp [hne]
            ring
      exact hYp.deriv
    · have hψt : HasDerivAt (fun τ ↦ ψ p τ) (Real.sin p * ψ p t) t := by
        have h := ((hasDerivAt_id t).mul_const (Real.sin p)).exp
        simpa [ψ, mul_comm] using h
      have hrt : HasDerivAt (fun τ ↦ r p τ) (U p t • r p t + W p t • T p t) t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simpa [r, U, W, lightConePolar_zero] using hψt
        · simpa [r, U, W, lightConePolar_one, mul_assoc] using hψt.mul_const (Real.cos p)
        · simpa [r, U, W, lightConePolar_two, mul_assoc] using hψt.mul_const (Real.sin p)
      exact hrt.deriv
  refine ⟨r, T, Y, g, kg, U, W, hflow, ?_⟩
  have hYt := curveFlow_deriv_Y hflow (p := 0) (t := 0) (by simp) (by simp)
  rw [hYt]
  intro hcontra
  have h2 := congr_fun hcontra 2
  have hUs : arcDeriv g U 0 0 = 1 := by
    simp [arcDeriv_apply, g, ψ, U, Real.deriv_sin]
  have hWs : arcDeriv g W 0 0 = 0 := by
    simp [arcDeriv_apply, W]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hUs, hWs, U, W, T, a,
    vec3_two, Real.sin_zero, Real.cos_zero] at h2
  norm_num at h2

/-- Commutator formula `[∂_t, ∂_s] f = -(U + W_s) f_s` along a curve flow on `LC*`. -/
theorem curveFlow_deriv_arcDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {f : ℝ → ℝ → E}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (I ×ˢ J))
    {p t : ℝ} (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ arcDeriv g f p τ) t =
      arcDeriv g (fun q τ ↦ deriv (fun σ ↦ f q σ) τ) p t -
        (U p t + arcDeriv g W p t) • arcDeriv g f p t := by
  have hgne : g p t ≠ 0 := (hf.g_pos p (interior_subset hp) t (interior_subset ht)).ne'
  rw [deriv_arcDeriv_of_contDiffOn hf.contDiffOn_g hgne hf_cd hp ht,
    curveFlow_deriv_g_div hf hp ht]

/-- Curvature evolution equation `(k_g)_t = U_{ss} - 2 k_g U + W (k_g)_s` (equation (3.2)). -/
theorem curveFlow_deriv_kg {I J : Set ℝ} {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) {p t : ℝ}
    (hp : p ∈ interior I) (ht : t ∈ interior J) :
    deriv (fun τ ↦ kg p τ) t =
      arcDeriv g (arcDeriv g U) p t - 2 * kg p t * U p t + W p t * arcDeriv g kg p t := by
  have hpI : p ∈ I := interior_subset hp
  have htJ : t ∈ J := interior_subset ht
  have hgne : g p t ≠ 0 := (hf.g_pos p hpI t htJ).ne'
  have hTs_eq : ∀ q ∈ I, ∀ τ ∈ J, arcDeriv g T q τ = kg q τ • r q τ - Y q τ := by
    intro q hq τ hτ
    rw [arcDeriv_apply, hf.deriv_p_T q hq τ hτ, smul_smul,
      inv_mul_cancel₀ (hf.g_pos q hq τ hτ).ne', one_smul]
  have hkg_eq : ∀ τ ∈ J, kg p τ = lorentzInner3 (arcDeriv g T p τ) (Y p τ) := by
    intro τ hτ
    rw [hTs_eq p hpI τ hτ, lorentzInner3_sub_left, lorentzInner3_smul_left,
      hf.inner_r_Y p hpI τ hτ, hf.inner_Y_self p hpI τ hτ]
    ring
  have hTs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (arcDeriv g T))
      (interior I ×ˢ interior J) :=
    contDiffOn_arcDeriv hf.contDiffOn_g (fun q hq τ hτ ↦ (hf.g_pos q hq τ hτ).ne') hf.contDiffOn_T
  have hTs_t : HasDerivAt (fun τ ↦ arcDeriv g T p τ) (deriv (fun τ ↦ arcDeriv g T p τ) t) t := by
    have ht_int : t ∈ interior (interior J) := by simpa [interior_interior] using ht
    exact hasDerivAt_snd_of_contDiffOn hTs_cd hp ht_int
  have hYt : HasDerivAt (fun τ ↦ Y p τ) (deriv (fun τ ↦ Y p τ) t) t :=
    hasDerivAt_snd_of_contDiffOn hf.contDiffOn_Y hpI ht
  have hkgt : deriv (fun τ ↦ kg p τ) t =
      lorentzInner3 (deriv (fun τ ↦ arcDeriv g T p τ) t) (Y p t) +
        lorentzInner3 (arcDeriv g T p t) (deriv (fun τ ↦ Y p τ) t) := by
    have hev : (fun τ ↦ kg p τ) =ᶠ[𝓝 t] (fun τ ↦ lorentzInner3 (arcDeriv g T p τ) (Y p τ)) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ
      exact hkg_eq τ hτ
    rw [hev.deriv_eq]
    exact (hasDerivAt_lorentzInner3 hTs_t hYt).deriv
  have hT_t_s : arcDeriv g (fun q τ ↦ deriv (fun σ ↦ T q σ) τ) p t =
      (arcDeriv g (arcDeriv g U) p t + arcDeriv g W p t * kg p t +
          W p t * arcDeriv g kg p t) • r p t +
        (arcDeriv g U p t + 2 * W p t * kg p t) • T p t -
        arcDeriv g W p t • Y p t := by
    have hev : (fun q ↦ deriv (fun σ ↦ T q σ) t) =ᶠ[𝓝 p]
        (fun q ↦ (arcDeriv g U q t + W q t * kg q t) • r q t - W q t • Y q t) := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      exact curveFlow_deriv_T hf hq ht
    have hEq : arcDeriv g (fun q τ ↦ deriv (fun σ ↦ T q σ) τ) p t =
        arcDeriv g (fun q τ ↦ (arcDeriv g U q τ + W q τ * kg q τ) • r q τ - W q τ • Y q τ)
          p t := by
      simp only [arcDeriv_apply, hev.deriv_eq]
    rw [hEq]
    have hUs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (arcDeriv g U))
        (interior I ×ˢ interior J) :=
      contDiffOn_arcDeriv hf.contDiffOn_g (fun q hq τ hτ ↦ (hf.g_pos q hq τ hτ).ne')
        hf.contDiffOn_U
    have hUs_d : DifferentiableAt ℝ (fun q ↦ arcDeriv g U q t) p := by
      have hp_int : p ∈ interior (interior I) := by simpa [interior_interior] using hp
      exact (hasDerivAt_fst_of_contDiffOn hUs_cd hp_int ht).differentiableAt
    have hW_d : DifferentiableAt ℝ (fun q ↦ W q t) p :=
      (hasDerivAt_fst_of_contDiffOn hf.contDiffOn_W hp htJ).differentiableAt
    have hkg_d : DifferentiableAt ℝ (fun q ↦ kg q t) p :=
      (hasDerivAt_fst_of_contDiffOn hf.contDiffOn_kg hp htJ).differentiableAt
    have hr_d : DifferentiableAt ℝ (fun q ↦ r q t) p :=
      (hasDerivAt_fst_of_contDiffOn hf.contDiffOn_r hp htJ).differentiableAt
    have hY_d : DifferentiableAt ℝ (fun q ↦ Y q t) p :=
      (hasDerivAt_fst_of_contDiffOn hf.contDiffOn_Y hp htJ).differentiableAt
    have hWkg_d : DifferentiableAt ℝ (fun q ↦ W q t * kg q t) p :=
      hW_d.fun_mul hkg_d
    have h1 : DifferentiableAt ℝ (fun q ↦ (arcDeriv g U q t + W q t * kg q t) • r q t) p :=
      (hUs_d.fun_add hWkg_d).fun_smul hr_d
    have h2 : DifferentiableAt ℝ (fun q ↦ W q t • Y q t) p := hW_d.fun_smul hY_d
    have h3 : DifferentiableAt ℝ (fun q ↦ arcDeriv g U q t + W q t * kg q t) p :=
      hUs_d.fun_add hWkg_d
    rw [arcDeriv_sub h1 h2, arcDeriv_smul h3 hr_d,
      arcDeriv_add hUs_d hWkg_d, arcDeriv_mul hW_d hkg_d,
      arcDeriv_smul hW_d hY_d]
    have hrs : arcDeriv g r p t = T p t := by
      rw [arcDeriv_apply, hf.deriv_p_r p hpI t htJ, smul_smul, inv_mul_cancel₀ hgne, one_smul]
    have hYs : arcDeriv g Y p t = (-kg p t) • T p t := by
      rw [arcDeriv_apply, hf.deriv_p_Y p hpI t htJ, smul_smul]
      congr 1
      field_simp [hgne]
    rw [hrs, hYs]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hkgt, curveFlow_deriv_arcDeriv hf hf.contDiffOn_T hp ht, hT_t_s,
    hTs_eq p hpI t htJ, curveFlow_deriv_Y hf hp ht]
  simp only [lorentzInner3_add_left, lorentzInner3_sub_left, lorentzInner3_smul_left,
    lorentzInner3_sub_right, lorentzInner3_smul_right,
    hf.inner_r_Y p hpI t htJ, hf.inner_T_Y p hpI t htJ, hf.inner_Y_self p hpI t htJ,
    hf.inner_r_T p hpI t htJ, lorentzInner3_symm (Y p t) (T p t)]
  ring

/-- Lemma 3.1: on open domains `I, J`, a flow `∂_t r = U r + W T` on `LC*`
preserves both the metric (`g_t = 0`) and light-cone curvature (`(k_g)_t = 0`) if and only if
`U + W_s = 0` and `U_{ss} - 2 k_g U + W (k_g)_s = 0`. -/
theorem preservesMetricAndCurvature_iff_killing_eqns {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J)
    {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg U W : ℝ → ℝ → ℝ}
    (hf : IsLightConeCurveFlow I J r T Y g kg U W) :
    PreservesMetricAndCurvature I J g kg ↔
      (∀ p ∈ I, ∀ t ∈ J, U p t + arcDeriv g W p t = 0) ∧
      (∀ p ∈ I, ∀ t ∈ J,
        arcDeriv g (arcDeriv g U) p t - 2 * kg p t * U p t + W p t * arcDeriv g kg p t = 0) := by
  rw [preservesMetricAndCurvature_iff]
  refine and_congr ?_ ?_
  · constructor <;> intro h p hp t ht
    · have hgt := h p hp t ht
      rw [curveFlow_deriv_g hf (hI.interior_eq.symm ▸ hp) (hJ.interior_eq.symm ▸ ht)] at hgt
      exact (mul_eq_zero.mp hgt).resolve_left (hf.g_pos p hp t ht).ne'
    · rw [curveFlow_deriv_g hf (hI.interior_eq.symm ▸ hp) (hJ.interior_eq.symm ▸ ht),
        h p hp t ht, mul_zero]
  · constructor <;> intro h p hp t ht
    · rw [← curveFlow_deriv_kg hf (hI.interior_eq.symm ▸ hp) (hJ.interior_eq.symm ▸ ht)]
      exact h p hp t ht
    · rw [curveFlow_deriv_kg hf (hI.interior_eq.symm ▸ hp) (hJ.interior_eq.symm ▸ ht)]
      exact h p hp t ht

end Papers.arxiv_2502_06035
