module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Interval-Integral Calculus Helpers

Parametric differentiation helpers under interval integrals for `C²` curves and dual pairings,
supporting Section 6.1 of Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- `hasDerivAt_const_add_smul`, `hasDerivAt_clm_apply_const`, `hasDerivAt_clm_apply_fun`,
  `hasDerivAt_intervalIntegral_of_continuous`, `hasDerivAt_integral_transported_inner`,
  `hasDerivAt_integral_dual_transport`.
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2507_13836

section CalculusHelpers

/-- Scalar-line derivative of `x ↦ a + x • b` in a real normed space. -/
theorem hasDerivAt_const_add_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a b : G) (ε : ℝ) : HasDerivAt (fun x : ℝ ↦ a + x • b) b ε := by
  simpa using (hasDerivAt_const ε a).fun_add ((hasDerivAt_id ε).smul_const b)

/-- Derivative of applying a differentiable curve of continuous linear maps to a fixed vector. -/
theorem hasDerivAt_clm_apply_const {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ → E →L[ℝ] G} {c' : E →L[ℝ] G} {ε : ℝ} (hc : HasDerivAt c c' ε) (u : E) :
    HasDerivAt (fun x ↦ c x u) (c' u) ε := by
  simpa using (hc.hasFDerivAt.clm_apply (hasFDerivAt_const u ε)).hasDerivAt

/-- Product rule for applying a differentiable curve of continuous linear maps to a differentiable
vector-valued curve. -/
theorem hasDerivAt_clm_apply_fun {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ → E →L[ℝ] G} {c' : E →L[ℝ] G} {u : ℝ → E} {u' : E} {ε : ℝ}
    (hc : HasDerivAt c c' ε) (hu : HasDerivAt u u' ε) :
    HasDerivAt (fun x ↦ c x (u x)) (c ε u' + c' (u ε)) ε := by
  simpa using (hc.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt

private theorem transportedCurve_deriv_properties {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → E →L[ℝ] E} {γ δγ φ : ℝ → E}
    (hP : ContDiff ℝ 2 P) (hγ : ContDiff ℝ 2 γ)
    (hδγ : ContDiff ℝ 2 δγ) (hφ : ContDiff ℝ 2 φ) :
    ∃ (dψdt d2ψdεdt : ℝ → ℝ → E),
      Continuous dψdt.uncurry ∧ Continuous d2ψdεdt.uncurry ∧
      (∀ ε t, deriv (fun s ↦ P (γ s + ε • δγ s) (φ s)) t = dψdt ε t) ∧
      (∀ ε t, HasDerivAt (fun x ↦ dψdt x t) (d2ψdεdt ε t) ε) ∧
      (∀ t, d2ψdεdt 0 t = deriv (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) t) := by
  let dψdt : ℝ → ℝ → E := fun ε t ↦
    fderiv ℝ P (γ t + ε • δγ t) (deriv γ t + ε • deriv δγ t) (φ t) +
      P (γ t + ε • δγ t) (deriv φ t)
  let d2ψdεdt : ℝ → ℝ → E := fun ε t ↦
    fderiv ℝ (fderiv ℝ P) (γ t + ε • δγ t) (δγ t) (deriv γ t + ε • deriv δγ t) (φ t) +
      fderiv ℝ P (γ t + ε • δγ t) (deriv δγ t) (φ t) +
      fderiv ℝ P (γ t + ε • δγ t) (δγ t) (deriv φ t)
  have hcCont : Continuous (fun p : ℝ × ℝ ↦ γ p.2 + p.1 • δγ p.2) :=
    (hγ.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδγ.continuous.comp continuous_snd))
  have hdcCont : Continuous (fun p : ℝ × ℝ ↦ deriv γ p.2 + p.1 • deriv δγ p.2) :=
    ((hγ.continuous_deriv one_le_two).comp continuous_snd).add
      (continuous_fst.smul ((hδγ.continuous_deriv one_le_two).comp continuous_snd))
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hdψCont : Continuous dψdt.uncurry :=
    (((hDP.continuous.comp hcCont).clm_apply hdcCont).clm_apply
      (hφ.continuous.comp continuous_snd)).add
      ((hP.continuous.comp hcCont).clm_apply
        ((hφ.continuous_deriv one_le_two).comp continuous_snd))
  have hd2ψCont : Continuous d2ψdεdt.uncurry :=
    ((((((hDP.continuous_fderiv one_ne_zero).comp hcCont).clm_apply
        (hδγ.continuous.comp continuous_snd)).clm_apply hdcCont).clm_apply
        (hφ.continuous.comp continuous_snd)).add
      (((hDP.continuous.comp hcCont).clm_apply
        ((hδγ.continuous_deriv one_le_two).comp continuous_snd)).clm_apply
        (hφ.continuous.comp continuous_snd))).add
      (((hDP.continuous.comp hcCont).clm_apply (hδγ.continuous.comp continuous_snd)).clm_apply
        ((hφ.continuous_deriv one_le_two).comp continuous_snd))
  have hdψ : ∀ ε t, deriv (fun s ↦ P (γ s + ε • δγ s) (φ s)) t = dψdt ε t := fun ε t ↦ by
    have hct := (hγ.differentiable (by simp) t).hasDerivAt.fun_add
      ((hδγ.differentiable (by simp) t).hasDerivAt.const_smul ε)
    have hPt := (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hct
    simpa [dψdt, add_comm] using
      (hasDerivAt_clm_apply_fun hPt (hφ.differentiable (by simp) t).hasDerivAt).deriv
  have hd2ψ : ∀ ε t, HasDerivAt (fun x ↦ dψdt x t) (d2ψdεdt ε t) ε := fun ε t ↦ by
    have hcx := hasDerivAt_const_add_smul (γ t) (δγ t) ε
    have hDPx : HasDerivAt (fun x ↦ fderiv ℝ P (γ t + x • δγ t))
        (fderiv ℝ (fderiv ℝ P) (γ t + ε • δγ t) (δγ t)) ε :=
      (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hcx
    have hTerm12 := hasDerivAt_clm_apply_const
      (hasDerivAt_clm_apply_fun hDPx (hasDerivAt_const_add_smul (deriv γ t) (deriv δγ t) ε)) (φ t)
    have hPx : HasDerivAt (fun x ↦ P (γ t + x • δγ t))
        (fderiv ℝ P (γ t + ε • δγ t) (δγ t)) ε :=
      (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε hcx
    have h123 := hTerm12.fun_add (hasDerivAt_clm_apply_const hPx (deriv φ t))
    convert h123 using 1; simp [d2ψdεdt]; abel
  have hSymm : ∀ t, d2ψdεdt 0 t = deriv (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) t := fun t ↦ by
    have hDPt : HasDerivAt (fun s ↦ fderiv ℝ P (γ s))
        (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t)) t :=
      (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt
    have h12 := hasDerivAt_clm_apply_fun hDPt (hδγ.differentiable (by simp) t).hasDerivAt
    have h123 : HasDerivAt (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) _ t :=
      hasDerivAt_clm_apply_fun h12 (hφ.differentiable (by simp) t).hasDerivAt
    have hSchwarz : fderiv ℝ (fderiv ℝ P) (γ t) (δγ t) (deriv γ t) =
        fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t) (δγ t) :=
      (hP.contDiffAt.isSymmSndFDerivAt (by simp)).eq (δγ t) (deriv γ t)
    rw [h123.deriv]
    simp [d2ψdεdt, hSchwarz]
    abel
  exact ⟨dψdt, d2ψdεdt, hdψCont, hd2ψCont, hdψ, hd2ψ, hSymm⟩

/-- Leibniz differentiation under the interval integral at `ε = 0` for jointly continuous
integrands `G` and parameter derivatives `G'`. -/
theorem hasDerivAt_intervalIntegral_of_continuous {a b : ℝ} {G G' : ℝ → ℝ → ℝ}
    (hG : Continuous G.uncurry) (hG' : Continuous G'.uncurry)
    (hderiv : ∀ ε t, HasDerivAt (fun x ↦ G x t) (G' ε t) ε) :
    HasDerivAt (fun ε ↦ ∫ t in a..b, G ε t) (∫ t in a..b, G' 0 t) (0 : ℝ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc a b) hG'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun ε ↦
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
      exact hC (ε, t) ⟨⟨hε.1.le, hε.2.le⟩, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ε _ ↦ hderiv ε t)).2

/-- Derivative at `ε = 0` of the weighted inner-product integral along a projection-transported
test curve `s ↦ P (v s + ε • δv s) (φv s)`. -/
theorem hasDerivAt_integral_transported_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (hab : a ≠ b) {σ : ℝ → ℝ}
    {P : E → E →L[ℝ] E} {v δv φv : ℝ → E} (hσ : Continuous σ) (hP : ContDiff ℝ 2 P)
    (hv : ContDiff ℝ 2 v) (hδv : ContDiff ℝ 2 δv) (hφv : ContDiff ℝ 2 φv)
    (hPφ : ∀ t ∈ Set.uIcc a b, P (v t) (φv t) = φv t) :
    HasDerivAt
      (fun ε ↦ ∫ t in a..b, σ t * ⟪deriv (fun s ↦ v s + ε • δv s) t,
          deriv (fun s ↦ P (v s + ε • δv s) (φv s)) t⟫_ℝ)
      ((∫ t in a..b, σ t * ⟪deriv δv t, deriv φv t⟫_ℝ) +
        ∫ t in a..b, σ t * ⟪deriv v t, deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t⟫_ℝ)
      (0 : ℝ) := by
  obtain ⟨dψdt, d2ψdεdt, hdψCont, hd2ψCont, hdψ, hd2ψ, hSymm⟩ :=
    transportedCurve_deriv_properties hP hv hδv hφv
  let G : ℝ → ℝ → ℝ := fun ε t ↦ σ t * ⟪deriv v t + ε • deriv δv t, dψdt ε t⟫_ℝ
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    σ t * (⟪deriv v t + ε • deriv δv t, d2ψdεdt ε t⟫_ℝ + ⟪deriv δv t, dψdt ε t⟫_ℝ)
  have hdvCont : Continuous (fun q : ℝ × ℝ ↦ deriv v q.2 + q.1 • deriv δv q.2) :=
    ((hv.continuous_deriv one_le_two).comp continuous_snd).add
      (continuous_fst.smul ((hδv.continuous_deriv one_le_two).comp continuous_snd))
  have hIntDeriv :=
    hasDerivAt_intervalIntegral_of_continuous (a := a) (b := b) (G := G) (G' := G')
      ((hσ.comp continuous_snd).mul (hdvCont.inner hdψCont))
      ((hσ.comp continuous_snd).mul ((hdvCont.inner hd2ψCont).add
        (((hδv.continuous_deriv one_le_two).comp continuous_snd).inner hdψCont)))
      (fun ε t ↦ ((hasDerivAt_const_add_smul (deriv v t) (deriv δv t) ε).inner ℝ
        (hd2ψ ε t)).const_mul (σ t))
  have hFunEq : (fun ε ↦ ∫ t in a..b, σ t * ⟪deriv (fun s ↦ v s + ε • δv s) t,
      deriv (fun s ↦ P (v s + ε • δv s) (φv s)) t⟫_ℝ) = fun ε ↦ ∫ t in a..b, G ε t := by
    ext ε; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdv : deriv (fun s ↦ v s + ε • δv s) t = deriv v t + ε • deriv δv t :=
      ((hv.differentiable (by simp) t).hasDerivAt.fun_add
        ((hδv.differentiable (by simp) t).hasDerivAt.const_smul ε)).deriv
    rw [hdv, hdψ ε t]
  have hCompP : Differentiable ℝ (fun s ↦ P (v s) (φv s)) := fun s ↦
    ((hP.differentiable (by simp) _).comp s (hv.differentiable (by simp) s)).clm_apply
      (hφv.differentiable (by simp) s)
  have hdPφ : ∀ t ∈ Set.uIcc a b, dψdt 0 t = deriv φv t := fun t ht ↦ by
    rw [← hdψ 0 t]; simp only [zero_smul, add_zero]
    have huniq := (uniqueDiffOn_Icc (min_lt_max.mpr hab)).uniqueDiffWithinAt ht
    rw [← (hCompP t).hasDerivAt.hasDerivWithinAt.derivWithin huniq,
      ← (hφv.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin huniq]
    exact derivWithin_congr hPφ (hPφ t ht)
  have hI1 : IntervalIntegrable (fun t ↦ σ t * ⟪deriv δv t, deriv φv t⟫_ℝ)
      MeasureTheory.volume a b :=
    (hσ.mul ((hδv.continuous_deriv one_le_two).inner
      (hφv.continuous_deriv one_le_two))).intervalIntegrable a b
  have hI2 : IntervalIntegrable
      (fun t ↦ σ t * ⟪deriv v t, deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t⟫_ℝ)
      MeasureTheory.volume a b := by
    have hSymmCont : Continuous (fun t ↦ deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t) := by
      have hEq : (fun t ↦ deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t) = d2ψdεdt 0 := by
        ext t; exact (hSymm t).symm
      rw [hEq]; exact hd2ψCont.comp (continuous_const.prodMk continuous_id)
    exact (hσ.mul ((hv.continuous_deriv one_le_two).inner hSymmCont)).intervalIntegrable a b
  have hEqOn : Set.EqOn (G' 0)
      (fun t ↦ σ t * ⟪deriv δv t, deriv φv t⟫_ℝ +
        σ t * ⟪deriv v t, deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t⟫_ℝ)
      (Set.uIcc a b) := fun t ht ↦ by
    simp only [G', zero_smul, add_zero]; rw [hSymm t, hdPφ t ht]; ring
  rw [hFunEq]; convert hIntDeriv using 1; symm
  rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_add hI1 hI2]

/-- Derivative at `ε = 0` of the dual pairing integral along a projection-transported test curve
`t ↦ P (γ t + ε • δγ t) (φ t)`. -/
theorem hasDerivAt_integral_dual_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {α α' : ℝ → ℝ → StrongDual ℝ E}
    {P : E → E →L[ℝ] E} {γ δγ φ : ℝ → E}
    (hα : Continuous α.uncurry) (hα' : Continuous α'.uncurry)
    (hdα : ∀ ε t, HasDerivAt (fun x ↦ α x t) (α' ε t) ε)
    (hP : ContDiff ℝ 2 P) (hγ : ContDiff ℝ 2 γ) (hδγ : ContDiff ℝ 2 δγ) (hφ : ContDiff ℝ 2 φ)
    (hPφ : ∀ t ∈ Set.uIcc a b, P (γ t) (φ t) = φ t) :
    HasDerivAt
      (fun ε ↦ ∫ t in a..b, α ε t (P (γ t + ε • δγ t) (φ t)))
      ((∫ t in a..b, α' 0 t (φ t)) + ∫ t in a..b, α 0 t (fderiv ℝ P (γ t) (δγ t) (φ t)))
      (0 : ℝ) := by
  let G : ℝ → ℝ → ℝ := fun ε t ↦ α ε t (P (γ t + ε • δγ t) (φ t))
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    α ε t (fderiv ℝ P (γ t + ε • δγ t) (δγ t) (φ t)) + α' ε t (P (γ t + ε • δγ t) (φ t))
  have hcCont : Continuous (fun q : ℝ × ℝ ↦ γ q.2 + q.1 • δγ q.2) :=
    (hγ.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδγ.continuous.comp continuous_snd))
  have hψCont : Continuous (fun q : ℝ × ℝ ↦ P (γ q.2 + q.1 • δγ q.2) (φ q.2)) :=
    (hP.continuous.comp hcCont).clm_apply (hφ.continuous.comp continuous_snd)
  have hIntDeriv :=
    hasDerivAt_intervalIntegral_of_continuous (a := a) (b := b) (G := G) (G' := G')
      (hα.clm_apply hψCont)
      ((hα.clm_apply ((((hP.continuous_fderiv (by simp)).comp hcCont).clm_apply
        (hδγ.continuous.comp continuous_snd)).clm_apply (hφ.continuous.comp continuous_snd))).add
        (hα'.clm_apply hψCont))
      (fun ε t ↦ hasDerivAt_clm_apply_fun (hdα ε t) (hasDerivAt_clm_apply_const
        ((hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε
          (hasDerivAt_const_add_smul (γ t) (δγ t) ε)) (φ t)))
  have hI1 : IntervalIntegrable (fun t ↦ α' 0 t (φ t)) MeasureTheory.volume a b :=
    ((hα'.comp (continuous_const.prodMk continuous_id)).clm_apply
      hφ.continuous).intervalIntegrable a b
  have hI2 : IntervalIntegrable (fun t ↦ α 0 t (fderiv ℝ P (γ t) (δγ t) (φ t)))
      MeasureTheory.volume a b :=
    ((hα.comp (continuous_const.prodMk continuous_id)).clm_apply
      ((((hP.continuous_fderiv (by simp)).comp hγ.continuous).clm_apply
        hδγ.continuous).clm_apply hφ.continuous)).intervalIntegrable a b
  have hEqOn : Set.EqOn (G' 0)
      (fun t ↦ α' 0 t (φ t) + α 0 t (fderiv ℝ P (γ t) (δγ t) (φ t))) (Set.uIcc a b) :=
    fun t ht ↦ by simp only [G', zero_smul, add_zero]; rw [hPφ t ht, add_comm]
  convert hIntDeriv using 1; symm
  rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_add hI1 hI2]

end CalculusHelpers

end Papers.arxiv_2507_13836
