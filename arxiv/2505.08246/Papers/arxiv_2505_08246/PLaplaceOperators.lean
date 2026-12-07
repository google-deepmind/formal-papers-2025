module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit
   Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization
   of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications",
   arXiv:2505.08246, https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit Giloni,
Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization of Diffusion
Models through p-Laplace Analysis: Estimators, Bounds and Applications", arXiv:2505.08246 (v2),
https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2025-2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, Disclaimer
of Warranties and Limitation of Liability, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Score Field, Classical `p`-Laplace Operator, `p`-Dirichlet Energy, and Ball/Sphere Geometry

This module formalizes the differential operators, `(p - 1)`-homogeneity, `p`-Dirichlet energy
integration-by-parts identities, and `d`-dimensional ball/sphere geometric measures from
Sections 1 and 3.4 of Brokman et al., *Identifying Memorization of Diffusion Models through
`p`-Laplace Analysis: Estimators, Bounds and Applications* (`arXiv:2505.08246v2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2505_08246`:

* `scoreField`, `scoreField_eq_smul_gradient`
* `pLaplaceField`, `pLaplace`, `pLaplace_log_eq_pLaplaceField_scoreField`
* `pLaplaceVec_smul_real`, `fderivDivergence_const_smul`, `pLaplaceField_smul`, `pLaplace_smul`
* `inner_pLaplaceVec_self_of_pos`, `euclideanPDirichletEnergy`, `euclideanPDirichletEnergy_nonneg`,
  `euclideanPDirichletEnergy_eq_integral_inner_pLaplaceVec`,
  `euclideanPDirichletEnergy_eq_integral_neg_pLaplace_mul`,
  `integral_neg_pLaplace_mul_self_nonneg`
* `ballVolume`, `sphereSurfaceArea`, `outwardUnitNormal`, `norm_outwardUnitNormal_of_mem_sphere`,
  `ballVolume_eq_pi_rpow_div_gamma`, `ballVolume_pos`,
  `sphereSurfaceArea_eq_two_mul_pi_rpow_div_gamma`, `sphereSurfaceArea_pos`,
  `sphereSurfaceArea_div_ballVolume`

## Source correspondence

* `jmiv_submission.tex`, Section 1 Eqs. (1)–(3)
  `\label{eq:pDirichletEnergy}`, `\label{eq:homogeneity}`
  (lines 178–194).
* `jmiv_submission.tex`, Section 3.4 Eqs. (8)–(9)
  `\label{eq:gradient_approx}`, `\label{eq:p_laplacian}` and ball/sphere measure formulas
  (lines 343–371).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2505_08246

/-! ### Sections 1 & 3.4: Score field, classical `p`-Laplace operator, and `(p - 1)`-homogeneity -/

/-- The score vector field `s(x) = ∇ log p(x)` of a density function `pDens : ℝ^d → ℝ`
(Section 3.2 line 273 and Section 3.4 Eq. (8) `\label{eq:gradient_approx}`). -/
def scoreField {d : ℕ} (pDens : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ (fun y ↦ Real.log (pDens y)) x

/-- Definitional unfolding of `scoreField`. -/
theorem scoreField_def {d : ℕ} (pDens : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scoreField pDens x = ∇ (fun y ↦ Real.log (pDens y)) x := by rfl

/-- At any point `x` where `pDens x > 0` and `pDens` is differentiable, the score field satisfies
`scoreField pDens x = (pDens x)⁻¹ • ∇ pDens x`. -/
theorem scoreField_eq_smul_gradient {d : ℕ} {pDens : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : 0 < pDens x) (hd : DifferentiableAt ℝ pDens x) :
    scoreField pDens x = (pDens x)⁻¹ • ∇ pDens x := by
  have hlog : HasFDerivAt (fun y ↦ Real.log (pDens y)) ((pDens x)⁻¹ • fderiv ℝ pDens x) x :=
    hd.hasFDerivAt.log hp.ne'
  rw [scoreField, gradient, gradient, hlog.fderiv, map_smul]

/-- The `p`-Laplace divergence operator applied directly to a vector field `s : ℝ^d → ℝ^d`,
`Δ_p s(x) = div (‖s(x)‖^{p - 2} s(x))` (Section 3.4 Eq. (9) `\label{eq:p_laplacian}`). -/
def pLaplaceField {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderivDivergence (fun y ↦ pLaplaceVec p (s y)) x

/-- Definitional unfolding of `pLaplaceField`. -/
theorem pLaplaceField_def {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pLaplaceField p s x = fderivDivergence (fun y ↦ pLaplaceVec p (s y)) x := by rfl

/-- For `p = 2`, `pLaplaceField 2 s` reduces to the classical divergence `fderivDivergence s`. -/
@[simp] theorem pLaplaceField_two {d : ℕ}
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pLaplaceField 2 s x = fderivDivergence s x := by
  simp [pLaplaceField]

/-- The classical scalar `p`-Laplace operator `Δ_p u(x) = div (‖∇u(x)‖^{p - 2} ∇u(x))` on `ℝ^d`
(Section 1 Eq. (2) `\label{eq:pLaplacian}`). -/
def pLaplace {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pLaplaceField p (∇ u) x

/-- Definitional unfolding of `pLaplace` in terms of `pLaplaceField`. -/
theorem pLaplace_def {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pLaplace p u x = pLaplaceField p (∇ u) x := by rfl

/-- Unfolding of `pLaplace` as the divergence of `y ↦ pLaplaceVec p (∇ u y)`. -/
theorem pLaplace_eq_fderivDivergence {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pLaplace p u x = fderivDivergence (fun y ↦ pLaplaceVec p (∇ u y)) x := by rfl

/-- Reformulation of the `p`-Laplace of the log-density `u(x) = log p(x)` in terms of the score
field `s(x) = ∇ log p(x)` (Section 3.4 Eqs. (8)–(9) `\label{eq:gradient_approx}`). -/
theorem pLaplace_log_eq_pLaplaceField_scoreField {d : ℕ} (p : ℝ)
    (pDens : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pLaplace p (fun y ↦ Real.log (pDens y)) x = pLaplaceField p (scoreField pDens) x := by rfl

/-- Full real `(p - 1)`-homogeneity of the vector `p`-Laplace nonlinearity `pLaplaceVec p`:
`J_p(a • ξ) = (a * |a| ^ (p - 2)) • J_p(ξ)` for all `p, a ∈ ℝ` and `ξ ∈ E`. -/
theorem pLaplaceVec_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p a : ℝ) (ξ : E) :
    pLaplaceVec p (a • ξ) = (a * |a| ^ (p - 2)) • pLaplaceVec p ξ := by
  rw [pLaplaceVec_def, pLaplaceVec_def, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg a) (norm_nonneg ξ), smul_smul, smul_smul]
  congr 1; ring

/-- Constant scalar multiplication pulls out of `fderivDivergence` unconditionally. -/
theorem fderivDivergence_const_smul {d : ℕ} (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderivDivergence (fun y ↦ c • F y) x = c * fderivDivergence F x := by
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hd : DifferentiableAt ℝ (fun y ↦ F y j) x
    · rw [fderiv_const_mul hd]; rfl
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ c * F y j) x := fun h ↦
        hd (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp

/-- Constant scalar multiplication pulls out of `gradient` unconditionally. -/
theorem gradient_const_mul {d : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ a * u y) x = a • ∇ u x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [gradient]
  · by_cases hd : DifferentiableAt ℝ u x
    · rw [gradient, gradient, fderiv_const_mul hd, map_smul]
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ a * u y) x := fun h ↦
        hd (by simpa [inv_mul_cancel_left₀ ha] using h.const_mul a⁻¹)
      rw [gradient_eq_zero_of_not_differentiableAt hd,
        gradient_eq_zero_of_not_differentiableAt hnd, smul_zero]

/-- Real `(p - 1)`-homogeneity of the vector-field `p`-Laplace operator `pLaplaceField`:
`Δ_p(a • s)(x) = a |a|^{p - 2} Δ_p s(x)` for all `p, a ∈ ℝ`. -/
theorem pLaplaceField_smul {d : ℕ} (p a : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    pLaplaceField p (fun y ↦ a • s y) x = a * |a| ^ (p - 2) * pLaplaceField p s x := by
  simp only [pLaplaceField, pLaplaceVec_smul_real, fderivDivergence_const_smul]

/-- Real `(p - 1)`-homogeneity of the scalar `p`-Laplace operator (Section 1 Eq. (3)
`\label{eq:homogeneity}`, line 193):
`Δ_p(a u)(x) = a |a|^{p - 2} Δ_p u(x)` for all `p, a ∈ ℝ`. -/
theorem pLaplace_smul {d : ℕ} (p a : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pLaplace p (fun y ↦ a * u y) x = a * |a| ^ (p - 2) * pLaplace p u x := by
  have hgrad : ∇ (fun y ↦ a * u y) = fun y ↦ a • ∇ u y :=
    funext fun y ↦ gradient_const_mul a u y
  rw [pLaplace, hgrad, pLaplaceField_smul, pLaplace]

/-! ### Section 1 Eq. (1): `p`-Dirichlet energy and integration by parts -/

/-- Diagonal inner product identity `⟪pLaplaceVec p ξ, ξ⟫ = ‖ξ‖ ^ p` for all `0 < p`
(including `p = 1`). -/
theorem inner_pLaplaceVec_self_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 0 < p) (ξ : E) :
    ⟪pLaplaceVec p ξ, ξ⟫_ℝ = ‖ξ‖ ^ p := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Real.zero_rpow hp.ne']
  · rw [pLaplaceVec_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hξ)]
    congr 1; push_cast; ring

/-- The `p`-Dirichlet energy `J_p(u) = (1 / p) ∫ ‖∇u(x)‖^p dx` of a scalar function `u : ℝ^d → ℝ`
(Section 1 Eq. (1) `\label{eq:pDirichletEnergy}`). -/
def euclideanPDirichletEnergy {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / p) * ∫ x, ‖∇ u x‖ ^ p

/-- Definitional unfolding of `euclideanPDirichletEnergy`. -/
theorem euclideanPDirichletEnergy_def {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclideanPDirichletEnergy p u = (1 / p) * ∫ x, ‖∇ u x‖ ^ p := by rfl

/-- Non-negativity of the `p`-Dirichlet energy `J_p(u) ≥ 0` for `0 < p` (Section 1 line 190). -/
theorem euclideanPDirichletEnergy_nonneg {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ euclideanPDirichletEnergy p u :=
  mul_nonneg (one_div_nonneg.mpr hp.le)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (∇ u x)) p)

/-- Second equality of Section 1 Eq. (1) `\label{eq:pDirichletEnergy}`: for `0 < p` (including
`p = 1`), `J_p(u) = (1 / p) ∫ ⟪‖∇u(x)‖^{p - 2} ∇u(x), ∇u(x)⟫ dx`. -/
theorem euclideanPDirichletEnergy_eq_integral_inner_pLaplaceVec {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclideanPDirichletEnergy p u = (1 / p) * ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ u x⟫_ℝ := by
  simp_rw [euclideanPDirichletEnergy, inner_pLaplaceVec_self_of_pos hp]

/-- Product rule for the divergence of a scalar multiple `y ↦ u y • V y` on `ℝ^d`:
`div(u V)(x) = ⟪V(x), ∇u(x)⟫ + u(x) div V(x)`. -/
theorem fderivDivergence_smul {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hV : DifferentiableAt ℝ V x) :
    fderivDivergence (fun y ↦ u y • V y) x =
      ⟪V x, ∇ u x⟫_ℝ + u x * fderivDivergence V x := by
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ u y * V y j) x
          (EuclideanSpace.single j 1) =
        (∇ u x) j * V x j +
          u x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hVj : HasFDerivAt (fun y ↦ V y j) (fderiv ℝ (fun y ↦ V y j) x) x :=
      (qj.differentiableAt.comp x hV).hasFDerivAt
    have hu' : fderiv ℝ u x (EuclideanSpace.single j 1) = (∇ u x) j := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    rw [(hu.hasFDerivAt.fun_mul hVj).fderiv]
    simp [hu']; ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Continuity of `fderivDivergence F` for any `C^1` vector field `F : ℝ^d → ℝ^d`. -/
theorem continuous_fderivDivergence_of_contDiff {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_fderivDivergence_eq_zero_of_hasCompactSupport {d : ℕ} [NeZero d]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    Integrable (fderivDivergence F) ∧ ∫ x, fderivDivergence F x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + 1)) ℝ
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e (F (e.symm u))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hF.comp e.symm.contDiff)
  have hfc : HasCompactSupport f := by
    change HasCompactSupport ((e ∘ F) ∘ e.toHomeomorph.symm)
    exact (hc.comp_left (map_zero e)).comp_homeomorph e.toHomeomorph.symm
  obtain ⟨hfi, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
  have hdiv_eq : ∀ u : Fin (n + 1) → ℝ,
      (∑ j : Fin (n + 1), fderiv ℝ f u (Pi.single j 1) j) = fderivDivergence F (e.symm u) := by
    intro u; rw [fderivDivergence_apply]
    have hfd : DifferentiableAt ℝ f u := hf.differentiable one_ne_zero u
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f u)) u :=
      pj.hasFDerivAt.comp u hfd.hasFDerivAt
    let qj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hF_j : DifferentiableAt ℝ (qj ∘ F) (e.symm u) :=
      (qj.contDiff.comp hF).differentiable one_ne_zero (e.symm u)
    have hchain : HasFDerivAt (pj ∘ f)
        ((fderiv ℝ (qj ∘ F) (e.symm u)).comp e.symm.toContinuousLinearMap) u :=
      hF_j.hasFDerivAt.comp u e.symm.hasFDerivAt
    have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
    have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
    simpa [pj, qj, Function.comp_def, ContinuousLinearMap.comp_apply, hsingle] using happ
  let me : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have hmp : MeasurePreserving me volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  have hme_eq : ∀ u : Fin (n + 1) → ℝ, me u = e.symm u := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrable_comp_emb me.measurableEmbedding]
    exact hfi.congr (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, hme_eq, hdiv_eq])
  · rw [← hmp.integral_comp me.measurableEmbedding]
    simpa only [Function.comp_def, hme_eq, ← hdiv_eq] using hfz

/-- Global integration by parts on `ℝ^d` (`d ≥ 1`) for a compactly supported `C^1` scalar field `u`
and a `C^1` vector field `V`: `∫ ⟪V(x), ∇u(x)⟫ dx = ∫ (-div V(x)) u(x) dx`. -/
theorem integral_inner_gradient_eq_integral_neg_fderivDivergence_mul {d : ℕ} [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) (hV : ContDiff ℝ 1 V) :
    ∫ x, ⟪V x, ∇ u x⟫_ℝ = ∫ x, (-fderivDivergence V x) * u x := by
  have hprod_c1 : ContDiff ℝ 1 (fun x ↦ u x • V x) := hu.smul hV
  have hprod_cs : HasCompactSupport (fun x ↦ u x • V x) := huc.smul_right
  obtain ⟨_, hzero⟩ := integral_fderivDivergence_eq_zero_of_hasCompactSupport hprod_c1 hprod_cs
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hu.continuous_fderiv one_ne_zero)
  have hgrad_cs : HasCompactSupport (∇ u) := by
    refine HasCompactSupport.of_support_subset_isCompact huc fun x hx ↦ ?_
    by_contra hnot
    exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
  have hint1 : Integrable (fun x ↦ ⟪V x, ∇ u x⟫_ℝ) :=
    (hV.continuous.inner hgrad_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgrad_cs fun x hx ↦
        subset_tsupport (∇ u) (fun h0 ↦ hx (by simp [h0])))
  have hint2 : Integrable (fun x ↦ u x * fderivDivergence V x) :=
    (hu.continuous.mul (continuous_fderivDivergence_of_contDiff hV)).integrable_of_hasCompactSupport
      huc.mul_right
  have hpt : (fun x ↦ fderivDivergence (fun y ↦ u y • V y) x) =
      fun x ↦ ⟪V x, ∇ u x⟫_ℝ + u x * fderivDivergence V x :=
    funext fun x ↦ fderivDivergence_smul (hu.differentiable one_ne_zero x)
      (hV.differentiable one_ne_zero x)
  rw [hpt, integral_add hint1 hint2] at hzero
  have hmul : (fun x ↦ (-fderivDivergence V x) * u x) =
      fun x ↦ -(u x * fderivDivergence V x) := funext fun x ↦ by ring
  rw [hmul, integral_neg]
  linarith

/-- Third and fourth equalities of Section 1 Eq. (1) `\label{eq:pDirichletEnergy}` (lines 181–182):
for `0 < p` and a compactly supported `C^1` function `u : ℝ^d → ℝ` with `C^1` flux
`x ↦ pLaplaceVec p (∇ u x)`, `J_p(u) = (1 / p) ∫ (-Δ_p u(x)) u(x) dx`. -/
theorem euclideanPDirichletEnergy_eq_integral_neg_pLaplace_mul {d : ℕ} [NeZero d] {p : ℝ}
    (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (hJ : ContDiff ℝ 1 (fun x ↦ pLaplaceVec p (∇ u x))) :
    euclideanPDirichletEnergy p u = (1 / p) * ∫ x, (-pLaplace p u x) * u x := by
  rw [euclideanPDirichletEnergy_eq_integral_inner_pLaplaceVec hp,
    integral_inner_gradient_eq_integral_neg_fderivDivergence_mul hu huc hJ]
  rfl

/-- Positive semi-definiteness of `-Δ_p` (Section 1 line 190): for `0 < p` and a compactly
supported `C^1` function `u : ℝ^d → ℝ` with `C^1` flux `x ↦ pLaplaceVec p (∇ u x)`,
`0 ≤ ∫ (-Δ_p u(x)) u(x) dx`. -/
theorem integral_neg_pLaplace_mul_self_nonneg {d : ℕ} [NeZero d] {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hJ : ContDiff ℝ 1 (fun x ↦ pLaplaceVec p (∇ u x))) :
    0 ≤ ∫ x, (-pLaplace p u x) * u x := by
  simp only [pLaplace_eq_fderivDivergence]
  rw [← integral_inner_gradient_eq_integral_neg_fderivDivergence_mul hu huc hJ]
  exact integral_nonneg fun x ↦ by
    rw [inner_pLaplaceVec_self_of_pos hp]
    exact Real.rpow_nonneg (norm_nonneg (∇ u x)) p

/-! ### Section 3.4: `d`-Dimensional ball volume, sphere surface measure, and Gamma formulas -/

/-- The Lebesgue volume `|B_R(x_0)|` of the `d`-dimensional open ball `B_R(x_0) ⊂ ℝ^d`
(Section 3.4 lines 358, 365). -/
def ballVolume {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  (volume (ball x₀ R)).toReal

/-- Definitional unfolding of `ballVolume`. -/
theorem ballVolume_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ballVolume x₀ R = (volume (ball x₀ R)).toReal := by rfl

/-- The `(d - 1)`-dimensional surface area `|∂B_R(x_0)|` of the sphere `∂B_R(x_0) ⊂ ℝ^d`
(Section 3.4 line 370). -/
def sphereSurfaceArea {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  (μHE[d - 1] (sphere x₀ R)).toReal

/-- Definitional unfolding of `sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    sphereSurfaceArea x₀ R = (μHE[d - 1] (sphere x₀ R)).toReal := by rfl

/-- The outward unit normal vector `n(y) = ‖y - x_0‖⁻¹ • (y - x_0)` to `∂B_R(x_0)` at `y`
(Section 3.4 line 362). -/
def outwardUnitNormal {d : ℕ} (x₀ y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖y - x₀‖⁻¹ • (y - x₀)

/-- Definitional unfolding of `outwardUnitNormal`. -/
theorem outwardUnitNormal_def {d : ℕ} (x₀ y : EuclideanSpace ℝ (Fin d)) :
    outwardUnitNormal x₀ y = ‖y - x₀‖⁻¹ • (y - x₀) := by rfl

/-- At every point `y ∈ ∂B_R(x_0)` with `R > 0`, `outwardUnitNormal x₀ y` has unit Euclidean
norm. -/
theorem norm_outwardUnitNormal_of_mem_sphere {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ sphere x₀ R) :
    ‖outwardUnitNormal x₀ y‖ = 1 := by
  rw [mem_sphere_iff_norm] at hy
  rw [outwardUnitNormal, norm_smul, Real.norm_eq_abs, hy, abs_of_pos (inv_pos.mpr hR),
    inv_mul_cancel₀ hR.ne']

/-- Exact Gamma formula for the volume of a `d`-dimensional ball of radius `R > 0`
(Section 3.4 line 365): `|B_R(x_0)| = (π^{d / 2} / Γ(d / 2 + 1)) R^d`. -/
theorem ballVolume_eq_pi_rpow_div_gamma {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    ballVolume x₀ R = (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) * R ^ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have hball : ball x₀ R = parallelepiped (EuclideanSpace.basisFun (Fin 0) ℝ) := by
      ext y; simp [parallelepiped, Subsingleton.elim y 0, Subsingleton.elim x₀ 0, hR]
    simp [ballVolume, hball, OrthonormalBasis.volume_parallelepiped, Real.Gamma_one]
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [ballVolume, EuclideanSpace.volume_ball (Fin d) x₀ R, Fintype.card_fin,
      ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (pow_nonneg hR.le d),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR.le d)
        (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) d)
          (Real.Gamma_nonneg_of_nonneg (by positivity)))),
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le,
      show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
    ring

/-- The volume `|B_R(x_0)|` of a `d`-dimensional ball of positive radius `R > 0` is strictly
positive. -/
theorem ballVolume_pos {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    0 < ballVolume x₀ R := by
  rw [ballVolume_eq_pi_rpow_div_gamma x₀ hR]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  exact mul_pos (div_pos hpi hG) (pow_pos hR d)

/-- Exact Gamma formula for the surface area of a sphere of radius `R > 0` in `ℝ^d` (`d ≥ 1`)
(Section 3.4 line 370): `|∂B_R(x_0)| = (2 π^{d / 2} / Γ(d / 2)) R^{d - 1}`. -/
theorem sphereSurfaceArea_eq_two_mul_pi_rpow_div_gamma {d : ℕ} [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    sphereSurfaceArea x₀ R =
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) * R ^ (d - 1) := by
  let Ed := EuclideanSpace ℝ (Fin d)
  have hfin : finrank ℝ Ed = d := finrank_euclideanSpace_fin
  have h1 := TauCeti.euclideanHausdorffMeasure_sphere (E := Ed) x₀ hR
  have h2 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := Ed)
  have h3 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := Ed)
  rw [← h2, h3, hfin] at h1
  have hpos : 0 ≤ 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    have hd : (0 : ℝ) < (d : ℝ) / 2 := by
      have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      positivity
    have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd
    have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    exact (div_pos (mul_pos zero_lt_two hpi) hG).le
  rw [sphereSurfaceArea, h1, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul hpos,
    ENNReal.toReal_ofReal (mul_nonneg hpos (pow_nonneg hR.le _))]

/-- The surface area `|∂B_R(x_0)|` of a sphere of positive radius `R > 0` in `ℝ^d` (`d ≥ 1`) is
strictly positive. -/
theorem sphereSurfaceArea_pos {d : ℕ} [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    0 < sphereSurfaceArea x₀ R := by
  rw [sphereSurfaceArea_eq_two_mul_pi_rpow_div_gamma x₀ hR]
  have hd : (0 : ℝ) < (d : ℝ) / 2 := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  exact mul_pos (div_pos (mul_pos zero_lt_two hpi) hG) (pow_pos hR (d - 1))

/-- The surface-to-volume ratio of a `d`-dimensional ball of radius `R > 0` (`d ≥ 1`) is
`|∂B_R(x_0)| / |B_R(x_0)| = d / R`. -/
theorem sphereSurfaceArea_div_ballVolume {d : ℕ} [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    sphereSurfaceArea x₀ R / ballVolume x₀ R = (d : ℝ) / R := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd2_pos
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hRpow : R ^ d = R ^ (d - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  rw [sphereSurfaceArea_eq_two_mul_pi_rpow_div_gamma x₀ hR,
    ballVolume_eq_pi_rpow_div_gamma x₀ hR, Real.Gamma_add_one hd2_pos.ne', hRpow]
  have hRpow_ne : R ^ (d - 1) ≠ 0 := pow_ne_zero _ hR.ne'
  field_simp

end Papers.arxiv_2505_08246

end
