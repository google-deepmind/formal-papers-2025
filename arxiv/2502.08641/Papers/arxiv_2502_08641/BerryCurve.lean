module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.AnalyticApparatus

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Berry Phase Along Analytic Curves (Section 3.5)

This file formalizes Berry phase equivalence along analytic curves (`eq:oden`, `eq:odekn1`) from
Section 3.5 of Hanwen Zhang, *"Constructing optimal Wannier functions via potential theory:
isolated single band for matrix models"* (`arXiv:2502.08641v3`):

* `katoCurve_mul_berryPhase_eq_hasBerryTransport`: multiplying a Kato parallel-transport solution
  along an analytic curve `γ : ℝ → U` by `exp (-i ∫_{t₀}^t ⟨A(γ), γ'⟩)` solves the
  Berry-connection-modified parallel-transport ODE along `γ` and agrees with any solution of
  `HasBerryTransport M A u U` sharing the initial condition.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

section BerryPhaseCurve

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private theorem deriv_comp_curve_mulVec {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : AnalyticOnNhd ℝ γ I) {t : ℝ} (ht : t ∈ I)
    (v : n → ℂ) :
    deriv (M.projector ∘ γ) t *ᵥ v =
      (deriv γ t 0 : ℂ) • (kDerivX M.projector (γ t) *ᵥ v) +
        (deriv γ t 1 : ℂ) • (kDerivY M.projector (γ t) *ᵥ v) := by
  have hγ_diff : DifferentiableAt ℝ γ t := (hγ t ht).differentiableAt
  have hP_diff : DifferentiableAt ℝ M.projector (γ t) :=
    (M.projector_analyticOnNhd (γ t) trivial).differentiableAt
  have hcomp : HasDerivAt (M.projector ∘ γ) (fderiv ℝ M.projector (γ t) (deriv γ t)) t :=
    hP_diff.hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt
  have hdec : deriv γ t =
      deriv γ t 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        deriv γ t 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  rw [show deriv (M.projector ∘ γ) t = fderiv ℝ M.projector (γ t) (deriv γ t) from hcomp.deriv]
  conv_lhs =>
    rw [hdec, map_add, map_smul, map_smul]
    change (deriv γ t 0 • kDerivX M.projector (γ t) +
      deriv γ t 1 • kDerivY M.projector (γ t)) *ᵥ v
  ext i
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]

private theorem hasDerivAt_hasBerryTransport_comp {I : Set ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : AnalyticOnNhd ℝ γ I) (hγU : ∀ t ∈ I, γ t ∈ U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_diff : ∀ t ∈ I, DifferentiableAt ℝ u (γ t))
    (hbt : HasBerryTransport M A u U) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (u ∘ γ)
      (deriv (M.projector ∘ γ) t *ᵥ u (γ t) -
        (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • u (γ t)) t := by
  have hγ_diff : DifferentiableAt ℝ γ t := (hγ t ht).differentiableAt
  have hcomp : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t :=
    (hu_diff t ht).hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt
  have hdec : deriv γ t =
      deriv γ t 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        deriv γ t 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  have hu_dec : fderiv ℝ u (γ t) (deriv γ t) =
      (deriv γ t 0 : ℂ) • kDerivX u (γ t) + (deriv γ t 1 : ℂ) • kDerivY u (γ t) := by
    conv_lhs => rw [hdec, map_add, map_smul, map_smul, ← kDerivX_def, ← kDerivY_def]
    ext i; simp [Complex.real_smul]
  obtain ⟨_, hx, hy⟩ := (hasBerryTransport_iff M A u U).mp hbt (γ t) (hγU t ht)
  have hA_inn : (⟪A (γ t), deriv γ t⟫ : ℂ) =
      (deriv γ t 0 : ℂ) * (A (γ t) 0 : ℂ) + (deriv γ t 1 : ℂ) * (A (γ t) 1 : ℂ) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  refine hcomp.congr_deriv ?_
  rw [hu_dec, hx, hy, deriv_comp_curve_mulVec M hγ ht (u (γ t)), hA_inn]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Berry phase equivalence along an analytic curve `γ : ℝ → U` (`eq:oden`, `eq:odekn1`):
multiplying a Kato parallel-transport solution `v` along `γ` by `exp (-i ∫_{t₀}^t ⟨A(γ), γ'⟩)`
solves the Berry-connection-modified parallel-transport ODE along `γ`, and agrees with any
solution of `HasBerryTransport M A u U` sharing the initial condition `u (γ t₀) = u₀`. -/
theorem katoCurve_mul_berryPhase_eq_hasBerryTransport
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {U : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : AnalyticOnNhd ℝ γ I) (hγU : ∀ t ∈ I, γ t ∈ U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContinuousOn A U)
    {u₀ : n → ℂ} {v : ℝ → n → ℂ} (hv₀ : v t₀ = u₀)
    (hv_ode : ∀ t ∈ I, HasDerivAt v (deriv (M.projector ∘ γ) t *ᵥ v t) t) :
    let w : ℝ → n → ℂ :=
      fun t ↦ Complex.exp (-Complex.I * (∫ s in t₀..t, ⟪A (γ s), deriv γ s⟫ : ℂ)) • v t
    w t₀ = u₀ ∧
      (∀ t ∈ I, HasDerivAt w
        (deriv (M.projector ∘ γ) t *ᵥ w t -
          (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • w t) t) ∧
      (∀ w' : ℝ → n → ℂ, w' t₀ = u₀ →
        (∀ t ∈ I, HasDerivAt w'
          (deriv (M.projector ∘ γ) t *ᵥ w' t -
            (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • w' t) t) →
        Set.EqOn w' w I) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2) → n → ℂ,
        (∀ t ∈ I, DifferentiableAt ℝ u (γ t)) → HasBerryTransport M A u U → u (γ t₀) = u₀ →
        Set.EqOn (u ∘ γ) w I) := by
  classical
  intro w
  have hγ_der_ana : AnalyticOnNhd ℝ (deriv γ) I := fun t ht ↦ by
    have h1 : AnalyticAt ℝ (fun s ↦ fderiv ℝ γ s 1) t :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1 : ℝ)).analyticAt _).comp
        (hγ t ht).fderiv
    refine h1.congr ?_
    filter_upwards [hI_open.mem_nhds ht] with s hs
    exact (hγ s hs).differentiableAt.hasDerivAt.deriv.symm
  have hinn_cont : ContinuousOn (fun s ↦ ⟪A (γ s), deriv γ s⟫) I :=
    (hA.comp hγ.continuousOn hγU).inner hγ_der_ana.continuousOn
  have hP_cont : ContinuousOn (deriv (M.projector ∘ γ)) I := by
    have hPγ_ana : AnalyticOnNhd ℝ (M.projector ∘ γ) I :=
      fun t ht ↦ (M.projector_analyticOnNhd (γ t) trivial).comp (hγ t ht)
    have hcd : ContDiffOn ℝ 1 (fun t ↦ fderiv ℝ (M.projector ∘ γ) t 1) I :=
      ((hPγ_ana.contDiffOn (n := 2) hI_open.uniqueDiffOn).fderiv_of_isOpen hI_open
        (by norm_num)).clm_apply contDiffOn_const
    exact hcd.continuousOn.congr fun t ht ↦
      (hPγ_ana t ht).differentiableAt.hasDerivAt.deriv.symm
  let Q : ℝ → Matrix n n ℂ := fun t ↦
    deriv (M.projector ∘ γ) t - (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • 1
  have hQ_cont : ContinuousOn Q I :=
    hP_cont.sub (((Complex.continuous_ofReal.comp_continuousOn hinn_cont).const_mul Complex.I).smul
      continuousOn_const)
  have hQ_mulVec : ∀ (t : ℝ) (z : n → ℂ),
      Q t *ᵥ z = deriv (M.projector ∘ γ) t *ᵥ z - (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • z :=
    fun t z ↦ by simp [Q, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hw0 : w t₀ = u₀ := by simp [w, hv₀]
  have hw_ode : ∀ t ∈ I, HasDerivAt w
      (deriv (M.projector ∘ γ) t *ᵥ w t -
        (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • w t) t := by
    intro t ht
    have hinn_c : ContinuousOn (fun s ↦ (⟪A (γ s), deriv γ s⟫ : ℂ)) I :=
      Complex.continuous_ofReal.comp_continuousOn hinn_cont
    have hftc : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, (⟪A (γ s), deriv γ s⟫ : ℂ))
        (⟪A (γ t), deriv γ t⟫ : ℂ) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hinn_c.mono (hI_conv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
        ⟨I, hI_open.mem_nhds ht, hinn_c.aestronglyMeasurable hI_open.measurableSet⟩
        (hinn_c.continuousAt (hI_open.mem_nhds ht))
    have hexp : HasDerivAt
        (fun τ ↦ Complex.exp (-Complex.I * (∫ s in t₀..τ, ⟪A (γ s), deriv γ s⟫ : ℂ)))
        ((-Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) *
          Complex.exp (-Complex.I * (∫ s in t₀..t, ⟪A (γ s), deriv γ s⟫ : ℂ))) t :=
      ((hftc.const_mul (-Complex.I)).cexp).congr_deriv (by simp [mul_comm])
    refine (hexp.smul (hv_ode t ht)).congr_deriv ?_
    ext i
    simp only [w, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw_uniq : ∀ w' : ℝ → n → ℂ, w' t₀ = u₀ →
      (∀ t ∈ I, HasDerivAt w'
        (deriv (M.projector ∘ γ) t *ᵥ w' t -
          (Complex.I * (⟪A (γ t), deriv γ t⟫ : ℂ)) • w' t) t) →
      Set.EqOn w' w I := fun w' hw'0 hw'_ode ↦
    ODE.eqOn_of_hasDerivAt_linearODE hI_conv ht₀ hQ_cont (hw'0.trans hw0.symm)
      (fun t ht ↦ by rw [hQ_mulVec]; exact hw'_ode t ht)
      (fun t ht ↦ by rw [hQ_mulVec]; exact hw_ode t ht)
  refine ⟨hw0, hw_ode, hw_uniq, fun u hu_diff hbt hu0 ↦ hw_uniq (u ∘ γ) hu0 fun t ht ↦
    hasDerivAt_hasBerryTransport_comp M hγ hγU hu_diff hbt ht⟩

end BerryPhaseCurve

end Papers.arxiv_2502_08641
