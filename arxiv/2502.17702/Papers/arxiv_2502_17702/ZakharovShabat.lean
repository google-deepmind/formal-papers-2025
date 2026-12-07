module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Zakharov–Shabat Operator, Symmetries, and Scattering Evolution

This module formalizes the Zakharov–Shabat (ZS) spectral problem and related deterministic
scattering identities from Kazakopoulos and Moustakas (`arXiv:2502.17702v1`).

## Main declarations

* `IsZSEigenpair`, `zsNormalization`: continuous ZS eigenvalue equations and normalization.
* `IsZSEigenpair.conj`, `isZSEigenpair_conj_iff`: involutive conjugate symmetry.
* `IsZSEigenDeriv`, `isZSEigenDeriv_const_witness`, `isZSEigenDeriv_of_hasDerivAt`,
  `isZSEigenDeriv_of_contDiffAt`: spectral derivative equation `(U - λ) Ψ' = Ψ`.
* `IsZSFirstOrderPert`, `zs_firstOrder_interval_eq`, `zs_firstOrder_dlam_eq`,
  `isZSFirstOrderPert_oneSoliton_witness`: first-order eigenvalue variation via Wronskian
  integration by parts and explicit 1-soliton amplitude-perturbation witness.
* `oneSolitonPotential`, `oneSolitonPsi1`, `oneSolitonPsi2`: explicit 1-soliton solution with
  normalization `2 * I / η` and `L²`-energy `4 * η`.
* `IsDiscreteALStep`, `IsDiscreteALEigen`, `isDiscreteALEigen_nonTrivial_witness`,
  `isDiscreteALEigen_neg_z_iff`, `discreteAL_dof_count`: discrete modified Ablowitz–Ladik `π / τ`
  symmetry and DOF balance.
* `logBDetEvol`, `logRhoDetEvol`, `totalPulseEnergy`, `soliton_count_le_of_energy_bound`,
  `measurePreserving_withDensity_exp_neg_mul_of_invariant`: deterministic propagation flow,
  soliton count bound, and energy-density invariance.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17702

open Complex Filter MeasureTheory Topology

/-! ### Continuous Zakharov–Shabat Operator and Symmetries -/

/-- Predicate asserting that `(psi1, psi2)` is a differentiable eigenfunction pair for the
continuous Zakharov–Shabat operator with potential `u` and eigenvalue `lam`. -/
def IsZSEigenpair (u : ℝ → ℂ) (lam : ℂ) (psi1 psi2 : ℝ → ℂ) : Prop :=
  Differentiable ℝ psi1 ∧ Differentiable ℝ psi2 ∧
    ∀ t : ℝ,
      I * deriv psi1 t + star (u t) * psi2 t = lam * psi1 t ∧
        -u t * psi1 t - I * deriv psi2 t = lam * psi2 t

/-- Characterizing equation for `IsZSEigenpair`. -/
theorem isZSEigenpair_iff {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ} :
    IsZSEigenpair u lam psi1 psi2 ↔
      Differentiable ℝ psi1 ∧ Differentiable ℝ psi2 ∧
        ∀ t : ℝ,
          I * deriv psi1 t + star (u t) * psi2 t = lam * psi1 t ∧
            -u t * psi1 t - I * deriv psi2 t = lam * psi2 t :=
  Iff.rfl

theorem IsZSEigenpair.differentiable_one {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ}
    (h : IsZSEigenpair u lam psi1 psi2) : Differentiable ℝ psi1 := h.1

theorem IsZSEigenpair.differentiable_two {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ}
    (h : IsZSEigenpair u lam psi1 psi2) : Differentiable ℝ psi2 := h.2.1

theorem IsZSEigenpair.eq_one {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ}
    (h : IsZSEigenpair u lam psi1 psi2) (t : ℝ) :
    I * deriv psi1 t + star (u t) * psi2 t = lam * psi1 t := (h.2.2 t).1

theorem IsZSEigenpair.eq_two {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ}
    (h : IsZSEigenpair u lam psi1 psi2) (t : ℝ) :
    -u t * psi1 t - I * deriv psi2 t = lam * psi2 t := (h.2.2 t).2

/-- Negating a Zakharov–Shabat eigenfunction pair preserves `IsZSEigenpair`. -/
theorem IsZSEigenpair.neg {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ}
    (h : IsZSEigenpair u lam psi1 psi2) :
    IsZSEigenpair u lam (fun t ↦ -psi1 t) (fun t ↦ -psi2 t) := by
  refine ⟨h.differentiable_one.neg, h.differentiable_two.neg, fun t ↦ ?_⟩
  have hd1 : deriv (fun s ↦ -psi1 s) t = -deriv psi1 t :=
    ((h.differentiable_one t).hasDerivAt.neg).deriv
  have hd2 : deriv (fun s ↦ -psi2 s) t = -deriv psi2 t :=
    ((h.differentiable_two t).hasDerivAt.neg).deriv
  rw [hd1, hd2]
  exact ⟨by linear_combination -(h.eq_one t), by linear_combination -(h.eq_two t)⟩

/-- Eigenfunction normalization constant `γ = 2 ∫ ψ₁(t) ψ₂(t) dt`. -/
noncomputable def zsNormalization (psi1 psi2 : ℝ → ℂ) : ℂ := 2 * ∫ t : ℝ, psi1 t * psi2 t

/-- Definitional unfolding of `zsNormalization`. -/
theorem zsNormalization_def (psi1 psi2 : ℝ → ℂ) :
    zsNormalization psi1 psi2 = 2 * ∫ t : ℝ, psi1 t * psi2 t := by rfl

/-- Involutive conjugate symmetry of the continuous Zakharov–Shabat operator:
if `(ψ₁, ψ₂)` is an eigenpair for `λ`, then `(ψ₂*, -ψ₁*)` is an eigenpair for `λ*`. -/
theorem IsZSEigenpair.conj {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ}
    (h : IsZSEigenpair u lam psi1 psi2) :
    IsZSEigenpair u (star lam) (fun t ↦ star (psi2 t)) (fun t ↦ -star (psi1 t)) := by
  refine ⟨fun t ↦ ((h.differentiable_two t).hasDerivAt.star).differentiableAt,
    fun t ↦ ((h.differentiable_one t).hasDerivAt.star.neg).differentiableAt, fun t ↦ ?_⟩
  have h1 := congrArg star (h.eq_one t)
  have h2 := congrArg star (h.eq_two t)
  have hd1 : deriv (fun s ↦ star (psi2 s)) t = star (deriv psi2 t) :=
    ((h.differentiable_two t).hasDerivAt.star).deriv
  have hd2 : deriv (fun s ↦ -star (psi1 s)) t = -star (deriv psi1 t) :=
    ((h.differentiable_one t).hasDerivAt.star.neg).deriv
  rw [hd1, hd2]
  simp only [star_add, star_sub, star_neg, star_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_conj] at h1 h2 ⊢
  exact ⟨by linear_combination h2, by linear_combination -h1⟩

/-- Equivalence form of the involutive conjugate symmetry of the Zakharov–Shabat operator. -/
theorem isZSEigenpair_conj_iff {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℝ → ℂ} :
    IsZSEigenpair u (star lam) (fun t ↦ star (psi2 t)) (fun t ↦ -star (psi1 t)) ↔
      IsZSEigenpair u lam psi1 psi2 := by
  refine ⟨fun h ↦ ?_, IsZSEigenpair.conj⟩
  simpa [star_star] using h.conj.neg

/-! ### Spectral Parameter Derivative Equation -/

/-- Predicate asserting that `(psi1', psi2')` solves the inhomogeneous spectral-derivative
equation `(U - λ) Ψ' = Ψ`. -/
def IsZSEigenDeriv (u : ℝ → ℂ) (lam : ℂ) (psi1 psi2 psi1' psi2' : ℝ → ℂ) : Prop :=
  Differentiable ℝ psi1' ∧ Differentiable ℝ psi2' ∧
    ∀ t : ℝ,
      I * deriv psi1' t + star (u t) * psi2' t - lam * psi1' t = psi1 t ∧
        -u t * psi1' t - I * deriv psi2' t - lam * psi2' t = psi2 t

/-- Characterizing equation for `IsZSEigenDeriv`. -/
theorem isZSEigenDeriv_iff {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 psi1' psi2' : ℝ → ℂ} :
    IsZSEigenDeriv u lam psi1 psi2 psi1' psi2' ↔
      Differentiable ℝ psi1' ∧ Differentiable ℝ psi2' ∧
        ∀ t : ℝ,
          I * deriv psi1' t + star (u t) * psi2' t - lam * psi1' t = psi1 t ∧
            -u t * psi1' t - I * deriv psi2' t - lam * psi2' t = psi2 t :=
  Iff.rfl

/-- Differentiating the Zakharov–Shabat equation with respect to `λ` when partial derivatives
in `λ` and `t` commute. -/
theorem isZSEigenDeriv_of_hasDerivAt {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℂ → ℝ → ℂ}
    {psi1' psi2' : ℝ → ℂ}
    (heig : ∀ᶠ s in 𝓝 lam, IsZSEigenpair u s (psi1 s) (psi2 s))
    (hd1 : Differentiable ℝ psi1') (hd2 : Differentiable ℝ psi2')
    (hp1 : ∀ t : ℝ, HasDerivAt (fun s ↦ psi1 s t) (psi1' t) lam)
    (hp2 : ∀ t : ℝ, HasDerivAt (fun s ↦ psi2 s t) (psi2' t) lam)
    (hdp1 : ∀ t : ℝ, HasDerivAt (fun s ↦ deriv (psi1 s) t) (deriv psi1' t) lam)
    (hdp2 : ∀ t : ℝ, HasDerivAt (fun s ↦ deriv (psi2 s) t) (deriv psi2' t) lam) :
    IsZSEigenDeriv u lam (psi1 lam) (psi2 lam) psi1' psi2' := by
  refine ⟨hd1, hd2, fun t ↦ ?_⟩
  have h1_ev := heig.mono fun s hs ↦ hs.eq_one t
  have h2_ev := heig.mono fun s hs ↦ hs.eq_two t
  have hl1 : HasDerivAt (fun s ↦ I * deriv (psi1 s) t + star (u t) * psi2 s t)
      (I * deriv psi1' t + star (u t) * psi2' t) lam :=
    ((hdp1 t).const_mul I).add ((hp2 t).const_mul (star (u t)))
  have hr1 : HasDerivAt (fun s ↦ s * psi1 s t) (psi1 lam t + lam * psi1' t) lam := by
    simpa using (hasDerivAt_id' lam).fun_mul (hp1 t)
  have hdiff1 := (hr1.congr_of_eventuallyEq h1_ev).unique hl1
  have hl2 : HasDerivAt (fun s ↦ -u t * psi1 s t - I * deriv (psi2 s) t)
      (-u t * psi1' t - I * deriv psi2' t) lam :=
    ((hp1 t).const_mul (-u t)).sub ((hdp2 t).const_mul I)
  have hr2 : HasDerivAt (fun s ↦ s * psi2 s t) (psi2 lam t + lam * psi2' t) lam := by
    simpa using (hasDerivAt_id' lam).fun_mul (hp2 t)
  have hdiff2 := (hr2.congr_of_eventuallyEq h2_ev).unique hl2
  exact ⟨by linear_combination -hdiff1, by linear_combination -hdiff2⟩

private lemma cderiv_eq_fderiv_real_one {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    deriv g z = fderiv ℝ g z 1 := by
  have h := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  simpa using (DFunLike.congr_fun h (1 : ℂ)).symm

private lemma deriv_swap_of_contDiffAt {psi : ℂ → ℝ → ℂ} {lam : ℂ}
    (hc : ∀ t : ℝ, ContDiffAt ℝ 2 (fun p : ℂ × ℝ ↦ psi p.1 p.2) (lam, t))
    (hd : ∀ t : ℝ, DifferentiableAt ℂ (fun s ↦ psi s t) lam) :
    Differentiable ℝ (fun t ↦ deriv (fun s ↦ psi s t) lam) ∧
      ∀ t : ℝ,
        fderiv ℝ (fun s ↦ deriv (psi s) t) lam 1 =
          deriv (fun t' ↦ deriv (fun s ↦ psi s t') lam) t := by
  let f : ℂ × ℝ → ℂ := fun p ↦ psi p.1 p.2
  let e1 : ℂ × ℝ := (1, 0)
  let e2 : ℂ × ℝ := (0, 1)
  have hpsi'_eq : ∀ t : ℝ, deriv (fun s ↦ psi s t) lam = fderiv ℝ f (lam, t) e1 := fun t ↦ by
    have hf : DifferentiableAt ℝ f (lam, t) := (hc t).differentiableAt (by norm_num)
    have hpair : HasFDerivAt (fun s : ℂ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) lam :=
      (hasFDerivAt_id (𝕜 := ℝ) lam).prodMk (hasFDerivAt_const (𝕜 := ℝ) t lam)
    have hcomp : HasFDerivAt (f ∘ fun s : ℂ ↦ (s, t))
        ((fderiv ℝ f (lam, t)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) lam :=
      hf.hasFDerivAt.comp lam hpair
    rw [cderiv_eq_fderiv_real_one (hd t)]
    simpa [f, e1, Function.comp_def] using DFunLike.congr_fun hcomp.fderiv (1 : ℂ)
  have hf'_at : ∀ t : ℝ, DifferentiableAt ℝ (fderiv ℝ f) (lam, t) := fun t ↦
    ((hc t).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hdiff_psi' : Differentiable ℝ (fun t ↦ deriv (fun s ↦ psi s t) lam) := fun t ↦ by
    have hpair : DifferentiableAt ℝ (fun t' : ℝ ↦ (lam, t')) t :=
      (differentiableAt_const lam).prodMk differentiableAt_id
    have hcomp : DifferentiableAt ℝ (fun t' : ℝ ↦ fderiv ℝ f (lam, t') e1) t :=
      ((hf'_at t).comp t hpair).clm_apply (differentiableAt_const e1)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall hpsi'_eq)
  refine ⟨hdiff_psi', fun t ↦ ?_⟩
  have hpair_t : HasFDerivAt (fun t' : ℝ ↦ (lam, t')) (ContinuousLinearMap.inr ℝ ℂ ℝ) t :=
    (hasFDerivAt_const (𝕜 := ℝ) lam t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  have hdt : HasDerivAt (fun t' : ℝ ↦ fderiv ℝ f (lam, t') e1)
      (fderiv ℝ (fderiv ℝ f) (lam, t) e2 e1) t := by
    have h1 := ((hf'_at t).hasFDerivAt.comp t hpair_t).clm_apply (hasFDerivAt_const e1 t)
    simpa [e2] using h1.hasDerivAt
  have hderiv_t : deriv (fun t' ↦ deriv (fun s ↦ psi s t') lam) t =
      fderiv ℝ (fderiv ℝ f) (lam, t) e2 e1 := by
    rw [show (fun t' ↦ deriv (fun s ↦ psi s t') lam) =
        fun t' ↦ fderiv ℝ f (lam, t') e1 from funext hpsi'_eq]
    exact hdt.deriv
  have hsymm : fderiv ℝ (fderiv ℝ f) (lam, t) e2 e1 =
      fderiv ℝ (fderiv ℝ f) (lam, t) e1 e2 :=
    ((hc t).isSymmSndFDerivAt (by simp)).eq e2 e1
  have hpair_s : HasFDerivAt (fun s : ℂ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) lam :=
    (hasFDerivAt_id (𝕜 := ℝ) lam).prodMk (hasFDerivAt_const (𝕜 := ℝ) t lam)
  have hds : HasFDerivAt (fun s : ℂ ↦ fderiv ℝ f (s, t) e2)
      (((ContinuousLinearMap.apply ℝ ℂ e2).comp
        (fderiv ℝ (fderiv ℝ f) (lam, t))).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) lam :=
    (((hf'_at t).hasFDerivAt.comp lam hpair_s).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) e2 lam)).congr_fderiv (by ext; simp)
  have hev_f : ∀ᶠ p in 𝓝 (lam, t), DifferentiableAt ℝ f p :=
    ((hc t).eventually (by simp : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono
      fun p hp ↦ hp.differentiableAt (by norm_num)
  have hev_s : ∀ᶠ s in 𝓝 lam, DifferentiableAt ℝ f (s, t) :=
    (ContinuousAt.prodMk continuousAt_id continuousAt_const).eventually hev_f
  have hev_eq : ∀ᶠ s in 𝓝 lam, deriv (psi s) t = fderiv ℝ f (s, t) e2 := by
    refine hev_s.mono fun s hs ↦ ?_
    have hpt : HasFDerivAt (fun t' : ℝ ↦ (s, t')) (ContinuousLinearMap.inr ℝ ℂ ℝ) t :=
      (hasFDerivAt_const (𝕜 := ℝ) s t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
    simpa [f, e2, Function.comp_def] using (hs.hasFDerivAt.comp t hpt).hasDerivAt.deriv
  have h1 := DFunLike.congr_fun (hds.congr_of_eventuallyEq hev_eq).fderiv (1 : ℂ)
  rw [hderiv_t, hsymm]
  simpa [e1] using h1

/-- Smoothness in `(λ, t)` of class `C^2` together with holomorphicity in `λ` implies the
spectral derivative equation `(U - λ) Ψ' = Ψ`, proving `∂_λ ∂_t = ∂_t ∂_λ` via symmetry
of second derivatives. -/
theorem isZSEigenDeriv_of_contDiffAt {u : ℝ → ℂ} {lam : ℂ} {psi1 psi2 : ℂ → ℝ → ℂ}
    (heig : ∀ᶠ s in 𝓝 lam, IsZSEigenpair u s (psi1 s) (psi2 s))
    (hc1 : ∀ t : ℝ, ContDiffAt ℝ 2 (fun p : ℂ × ℝ ↦ psi1 p.1 p.2) (lam, t))
    (hc2 : ∀ t : ℝ, ContDiffAt ℝ 2 (fun p : ℂ × ℝ ↦ psi2 p.1 p.2) (lam, t))
    (hd1 : ∀ t : ℝ, DifferentiableAt ℂ (fun s ↦ psi1 s t) lam)
    (hd2 : ∀ t : ℝ, DifferentiableAt ℂ (fun s ↦ psi2 s t) lam) :
    IsZSEigenDeriv u lam (psi1 lam) (psi2 lam)
      (fun t ↦ deriv (fun s ↦ psi1 s t) lam)
      (fun t ↦ deriv (fun s ↦ psi2 s t) lam) := by
  obtain ⟨hdiff1, hswap1⟩ := deriv_swap_of_contDiffAt hc1 hd1
  obtain ⟨hdiff2, hswap2⟩ := deriv_swap_of_contDiffAt hc2 hd2
  refine isZSEigenDeriv_of_hasDerivAt heig hdiff1 hdiff2
    (fun t ↦ (hd1 t).hasDerivAt) (fun t ↦ (hd2 t).hasDerivAt) ?_ ?_
  · intro t
    have hev1 : ∀ᶠ s in 𝓝 lam,
        deriv (psi1 s) t = -I * (s * psi1 s t - star (u t) * psi2 s t) :=
      heig.mono fun s hs ↦ by
        calc deriv (psi1 s) t = (-I * I) * deriv (psi1 s) t := by simp
          _ = -I * (I * deriv (psi1 s) t) := mul_assoc _ _ _
          _ = -I * (s * psi1 s t - star (u t) * psi2 s t) := by
              rw [← hs.eq_one t]; ring
    have hrhs : DifferentiableAt ℂ
        (fun s ↦ -I * (s * psi1 s t - star (u t) * psi2 s t)) lam :=
      ((differentiableAt_id.mul (hd1 t)).sub ((hd2 t).const_mul (star (u t)))).const_mul (-I)
    have hdiff_s := hrhs.congr_of_eventuallyEq hev1
    have hderiv_eq : deriv (fun s ↦ deriv (psi1 s) t) lam =
        deriv (fun t' ↦ deriv (fun s ↦ psi1 s t') lam) t := by
      rw [cderiv_eq_fderiv_real_one hdiff_s, hswap1 t]
    rw [← hderiv_eq]
    exact hdiff_s.hasDerivAt
  · intro t
    have hev2 : ∀ᶠ s in 𝓝 lam,
        deriv (psi2 s) t = I * (s * psi2 s t + u t * psi1 s t) :=
      heig.mono fun s hs ↦ by
        calc deriv (psi2 s) t = (I * (-I)) * deriv (psi2 s) t := by simp
          _ = I * (-I * deriv (psi2 s) t) := mul_assoc _ _ _
          _ = I * (s * psi2 s t + u t * psi1 s t) := by
              have h := hs.eq_two t
              have h' : -I * deriv (psi2 s) t = s * psi2 s t + u t * psi1 s t := by
                linear_combination h
              rw [h']
    have hrhs : DifferentiableAt ℂ (fun s ↦ I * (s * psi2 s t + u t * psi1 s t)) lam :=
      ((differentiableAt_id.mul (hd2 t)).add ((hd1 t).const_mul (u t))).const_mul I
    have hdiff_s := hrhs.congr_of_eventuallyEq hev2
    have hderiv_eq : deriv (fun s ↦ deriv (psi2 s) t) lam =
        deriv (fun t' ↦ deriv (fun s ↦ psi2 s t') lam) t := by
      rw [cderiv_eq_fderiv_real_one hdiff_s, hswap2 t]
    rw [← hderiv_eq]
    exact hdiff_s.hasDerivAt

/-- Concrete non-trivial witness for `IsZSEigenDeriv`: for `u = 0`, `λ = 0`, constant eigenpair
`(1, 0)`, the spectral-parameter derivative `(psi1', psi2') = (fun t ↦ -i t, 0)` satisfies
`(U - λ) Ψ' = Ψ` with `psi1' ≠ 0`. -/
theorem isZSEigenDeriv_const_witness :
    IsZSEigenDeriv (fun _ ↦ 0) (0 : ℂ) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun t : ℝ ↦ -I * (t : ℂ)) (fun _ ↦ 0) ∧
      (fun t : ℝ ↦ -I * (t : ℂ)) (1 : ℝ) ≠ 0 := by
  refine ⟨⟨(Complex.ofRealCLM.differentiable).const_mul (-I), differentiable_const 0,
      fun t ↦ ?_⟩, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ -I * (s : ℂ)) (-I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I)
    rw [hd.deriv]
    simp
  · simp [I_ne_zero]

/-! ### First-Order Eigenvalue Variation Formula -/

/-- Predicate asserting that `(dpsi1, dpsi2)` satisfies the linearized Zakharov–Shabat
perturbation system `(U - λ) δΨ + (δU - δλ) Ψ = 0`. -/
def IsZSFirstOrderPert (u du : ℝ → ℂ) (lam dlam : ℂ)
    (psi1 psi2 dpsi1 dpsi2 : ℝ → ℂ) : Prop :=
  Differentiable ℝ dpsi1 ∧ Differentiable ℝ dpsi2 ∧
    ∀ t : ℝ,
      I * deriv dpsi1 t + star (u t) * dpsi2 t - lam * dpsi1 t +
          star (du t) * psi2 t - dlam * psi1 t = 0 ∧
        -u t * dpsi1 t - I * deriv dpsi2 t - lam * dpsi2 t -
          du t * psi1 t - dlam * psi2 t = 0

/-- Characterizing equation for `IsZSFirstOrderPert`. -/
theorem isZSFirstOrderPert_iff {u du : ℝ → ℂ} {lam dlam : ℂ}
    {psi1 psi2 dpsi1 dpsi2 : ℝ → ℂ} :
    IsZSFirstOrderPert u du lam dlam psi1 psi2 dpsi1 dpsi2 ↔
      Differentiable ℝ dpsi1 ∧ Differentiable ℝ dpsi2 ∧
        ∀ t : ℝ,
          I * deriv dpsi1 t + star (u t) * dpsi2 t - lam * dpsi1 t +
              star (du t) * psi2 t - dlam * psi1 t = 0 ∧
            -u t * dpsi1 t - I * deriv dpsi2 t - lam * dpsi2 t -
              du t * psi1 t - dlam * psi2 t = 0 :=
  Iff.rfl

/-- Exact derivative identity for the perturbation Wronskian
`I * (ψ₂ δψ₁ - ψ₁ δψ₂)`. -/
theorem hasDerivAt_zsPertWronskian {u du : ℝ → ℂ} {lam dlam : ℂ}
    {psi1 psi2 dpsi1 dpsi2 : ℝ → ℂ}
    (heig : IsZSEigenpair u lam psi1 psi2)
    (hpert : IsZSFirstOrderPert u du lam dlam psi1 psi2 dpsi1 dpsi2) (t : ℝ) :
    HasDerivAt (fun s ↦ I * (psi2 s * dpsi1 s - psi1 s * dpsi2 s))
      (dlam * (2 * (psi1 t * psi2 t)) - (psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t)) t := by
  have hp1 := (heig.differentiable_one t).hasDerivAt
  have hp2 := (heig.differentiable_two t).hasDerivAt
  have hdp1 := (hpert.1 t).hasDerivAt
  have hdp2 := (hpert.2.1 t).hasDerivAt
  have hw := ((hp2.mul hdp1).sub (hp1.mul hdp2)).const_mul I
  convert hw using 1
  linear_combination -psi2 t * (hpert.2.2 t).1 - psi1 t * (hpert.2.2 t).2 +
    dpsi1 t * heig.eq_two t + dpsi2 t * heig.eq_one t

/-- Integration-by-parts identity for the first-order eigenvalue variation on `[-R, R]`. -/
theorem zs_firstOrder_interval_eq {u du : ℝ → ℂ} {lam dlam : ℂ}
    {psi1 psi2 dpsi1 dpsi2 : ℝ → ℂ}
    (heig : IsZSEigenpair u lam psi1 psi2)
    (hpert : IsZSFirstOrderPert u du lam dlam psi1 psi2 dpsi1 dpsi2) {R : ℝ}
    (hdu : IntervalIntegrable (fun t ↦ psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t)
      volume (-R) R) :
    I * ((psi2 R * dpsi1 R - psi1 R * dpsi2 R) -
        (psi2 (-R) * dpsi1 (-R) - psi1 (-R) * dpsi2 (-R))) =
      dlam * (2 * ∫ t in (-R)..R, psi1 t * psi2 t) -
        ∫ t in (-R)..R, (psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t) := by
  have hnorm_int : IntervalIntegrable (fun t ↦ psi1 t * psi2 t) volume (-R) R :=
    (heig.differentiable_one.continuous.mul
      heig.differentiable_two.continuous).intervalIntegrable (-R) R
  have hderiv_int := ((hnorm_int.const_mul 2).const_mul dlam).sub hdu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_zsPertWronskian heig hpert t) hderiv_int
  rw [intervalIntegral.integral_sub ((hnorm_int.const_mul 2).const_mul dlam) hdu,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linear_combination -hftc

/-- Full-line first-order eigenvalue variation formula `δλ = ∫ (ψ₂² δu* - ψ₁² δu) / γ`
under vanishing Wronskian boundary conditions at `±∞`. -/
theorem zs_firstOrder_dlam_eq {u du : ℝ → ℂ} {lam dlam : ℂ}
    {psi1 psi2 dpsi1 dpsi2 : ℝ → ℂ}
    (heig : IsZSEigenpair u lam psi1 psi2)
    (hpert : IsZSFirstOrderPert u du lam dlam psi1 psi2 dpsi1 dpsi2)
    (hint_norm : Integrable (fun t ↦ psi1 t * psi2 t))
    (hint_pert : Integrable (fun t ↦ psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t))
    (hbot : Tendsto (fun t ↦ psi2 t * dpsi1 t - psi1 t * dpsi2 t) atBot (𝓝 0))
    (htop : Tendsto (fun t ↦ psi2 t * dpsi1 t - psi1 t * dpsi2 t) atTop (𝓝 0))
    (hnorm : zsNormalization psi1 psi2 ≠ 0) :
    dlam = (∫ t : ℝ, (psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t)) /
      zsNormalization psi1 psi2 := by
  have hint_all := ((hint_norm.const_mul 2).const_mul dlam).sub hint_pert
  have hzero := integral_of_hasDerivAt_of_tendsto
    (fun t ↦ hasDerivAt_zsPertWronskian heig hpert t) hint_all
    (by simpa using hbot.const_mul I) (by simpa using htop.const_mul I)
  rw [integral_sub ((hint_norm.const_mul 2).const_mul dlam) hint_pert,
    integral_const_mul, integral_const_mul] at hzero
  simp only [sub_self] at hzero
  exact eq_div_of_mul_eq hnorm (by rw [zsNormalization_def]; linear_combination hzero)

/-! ### Exact 1-Soliton Analytical Witness -/

/-- Exact 1-soliton potential `u(t) = 2 η / cosh(2 η t)` of amplitude parameter `η`. -/
noncomputable def oneSolitonPotential (η t : ℝ) : ℂ := ((2 * η / Real.cosh (2 * η * t) : ℝ) : ℂ)

/-- First component `ψ₁(t) = exp(-η t) / cosh(2 η t)` of the 1-soliton ZS eigenfunction. -/
noncomputable def oneSolitonPsi1 (η t : ℝ) : ℂ :=
  ((Real.exp (-η * t) / Real.cosh (2 * η * t) : ℝ) : ℂ)

/-- Second component `ψ₂(t) = i exp(η t) / cosh(2 η t)` of the 1-soliton ZS eigenfunction. -/
noncomputable def oneSolitonPsi2 (η t : ℝ) : ℂ :=
  I * ((Real.exp (η * t) / Real.cosh (2 * η * t) : ℝ) : ℂ)

theorem oneSolitonPotential_def (η : ℝ) :
    oneSolitonPotential η = fun t ↦ ((2 * η / Real.cosh (2 * η * t) : ℝ) : ℂ) := by rfl

@[simp] theorem oneSolitonPotential_apply (η t : ℝ) :
    oneSolitonPotential η t = ((2 * η / Real.cosh (2 * η * t) : ℝ) : ℂ) := by rfl

theorem oneSolitonPsi1_def (η : ℝ) :
    oneSolitonPsi1 η = fun t ↦ ((Real.exp (-η * t) / Real.cosh (2 * η * t) : ℝ) : ℂ) := by rfl

@[simp] theorem oneSolitonPsi1_apply (η t : ℝ) :
    oneSolitonPsi1 η t = ((Real.exp (-η * t) / Real.cosh (2 * η * t) : ℝ) : ℂ) := by rfl

theorem oneSolitonPsi2_def (η : ℝ) :
    oneSolitonPsi2 η = fun t ↦ I * ((Real.exp (η * t) / Real.cosh (2 * η * t) : ℝ) : ℂ) := by rfl

@[simp] theorem oneSolitonPsi2_apply (η t : ℝ) :
    oneSolitonPsi2 η t = I * ((Real.exp (η * t) / Real.cosh (2 * η * t) : ℝ) : ℂ) := by rfl

private lemma hasDerivAt_oneSoliton_real (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * s) / Real.cosh (b * s))
      (((a * Real.exp (a * t)) * Real.cosh (b * t) -
        Real.exp (a * t) * (Real.sinh (b * t) * b)) / Real.cosh (b * t) ^ 2) t := by
  have hlin1 : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have hlin2 : HasDerivAt (fun s ↦ b * s) b t := by simpa using (hasDerivAt_id t).const_mul b
  exact (by simpa [mul_comm] using hlin1.exp :
    HasDerivAt (fun s ↦ Real.exp (a * s)) _ t).div hlin2.cosh (Real.cosh_pos _).ne'

/-- Exact 1-soliton verification: `(oneSolitonPsi1 η, oneSolitonPsi2 η)` is a ZS eigenpair
for `oneSolitonPotential η` with eigenvalue `I * η`. -/
theorem isZSEigenpair_oneSoliton (η : ℝ) :
    IsZSEigenpair (oneSolitonPotential η) (I * η) (oneSolitonPsi1 η) (oneSolitonPsi2 η) := by
  have hd1 : ∀ t, HasDerivAt (oneSolitonPsi1 η)
      ((((-η * Real.exp (-η * t)) * Real.cosh (2 * η * t) -
        Real.exp (-η * t) * (Real.sinh (2 * η * t) * (2 * η))) /
        Real.cosh (2 * η * t) ^ 2 : ℝ) : ℂ) t :=
    fun t ↦ (hasDerivAt_oneSoliton_real (-η) (2 * η) t).ofReal_comp
  have hd2 : ∀ t, HasDerivAt (oneSolitonPsi2 η)
      (I * (((η * Real.exp (η * t)) * Real.cosh (2 * η * t) -
        Real.exp (η * t) * (Real.sinh (2 * η * t) * (2 * η))) /
        Real.cosh (2 * η * t) ^ 2 : ℝ) : ℂ) t :=
    fun t ↦ ((hasDerivAt_oneSoliton_real η (2 * η) t).ofReal_comp).const_mul I
  refine ⟨fun t ↦ (hd1 t).differentiableAt, fun t ↦ (hd2 t).differentiableAt, fun t ↦ ?_⟩
  rw [(hd1 t).deriv, (hd2 t).deriv]
  set u0 : ℝ := 2 * η / Real.cosh (2 * η * t)
  set p1 : ℝ := Real.exp (-η * t) / Real.cosh (2 * η * t)
  set p2 : ℝ := Real.exp (η * t) / Real.cosh (2 * η * t)
  set d1 : ℝ := ((-η * Real.exp (-η * t)) * Real.cosh (2 * η * t) -
    Real.exp (-η * t) * (Real.sinh (2 * η * t) * (2 * η))) / Real.cosh (2 * η * t) ^ 2
  set d2 : ℝ := ((η * Real.exp (η * t)) * Real.cosh (2 * η * t) -
    Real.exp (η * t) * (Real.sinh (2 * η * t) * (2 * η))) / Real.cosh (2 * η * t) ^ 2
  have hcosh_ne : Real.cosh (2 * η * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hexp_pos : Real.exp (η * t) =
      Real.exp (-η * t) * (Real.cosh (2 * η * t) + Real.sinh (2 * η * t)) := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; ring_nf
  have hexp_neg : Real.exp (-η * t) =
      Real.exp (η * t) * (Real.cosh (2 * η * t) - Real.sinh (2 * η * t)) := by
    rw [Real.cosh_sub_sinh, ← Real.exp_add]; ring_nf
  have halg1 : d1 + u0 * p2 = η * p1 := by
    dsimp [d1, u0, p2, p1]; rw [hexp_pos]; field_simp [hcosh_ne]; ring
  have halg2 : -(u0 * p1) + d2 = -(η * p2) := by
    dsimp [d2, u0, p1, p2]; rw [hexp_neg]; field_simp [hcosh_ne]; ring
  simp only [oneSolitonPotential_apply, oneSolitonPsi1_apply, oneSolitonPsi2_apply,
    Complex.star_def, Complex.conj_ofReal]
  change I * (d1 : ℂ) + (u0 : ℂ) * (I * (p2 : ℂ)) = I * ↑η * (p1 : ℂ) ∧
    -(u0 : ℂ) * (p1 : ℂ) - I * (I * (d2 : ℂ)) = I * ↑η * (I * (p2 : ℂ))
  constructor
  · calc I * (d1 : ℂ) + (u0 : ℂ) * (I * (p2 : ℂ))
        = I * ((d1 + u0 * p2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring
      _ = I * ↑η * (p1 : ℂ) := by rw [halg1]; simp only [Complex.ofReal_mul]; ring
  · calc -(u0 : ℂ) * (p1 : ℂ) - I * (I * (d2 : ℂ))
        = ((-(u0 * p1) + d2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
          ring_nf; simp [Complex.I_sq]
      _ = ((-(η * p2) : ℝ) : ℂ) := by rw [halg2]
      _ = I * ↑η * (I * (p2 : ℂ)) := by
          simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring_nf; simp [Complex.I_sq]

private lemma integrable_inv_cosh_sq {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * η * t) ^ 2) := by
  have hdom := (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 4 * η)).const_mul 4
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * η * t) ^ 2) volume :=
    (continuous_const.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
      fun t ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  have hcosh_lb : Real.exp (2 * η * |t|) / 2 ≤ Real.cosh (2 * η * t) := by
    rw [Real.cosh_eq]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * η * t))]
    · rw [abs_of_nonpos ht]
      have hneg : 2 * η * -t = -(2 * η * t) := by ring
      rw [hneg]; linarith [Real.exp_pos (2 * η * t)]
  have hsq : Real.exp (4 * η * |t|) / 4 ≤ Real.cosh (2 * η * t) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcosh_lb 2
    have hexp2 : Real.exp (2 * η * |t|) ^ 2 = Real.exp (4 * η * |t|) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linarith [h1, hexp2]
  have hpos_den : 0 < Real.cosh (2 * η * t) ^ 2 := pow_pos (Real.cosh_pos _) 2
  rw [Real.norm_of_nonneg (by positivity), Real.exp_neg]
  calc
    1 / Real.cosh (2 * η * t) ^ 2
        ≤ 1 / (Real.exp (4 * η * |t|) / 4) := one_div_le_one_div_of_le (by positivity) hsq
    _ = 4 * (Real.exp (4 * η * |t|))⁻¹ := by ring

/-- Exact integral `∫ 1 / cosh(2 η t)² dt = 1 / η` for `η > 0`. -/
theorem integral_inv_cosh_sq {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, (1 : ℝ) / Real.cosh (2 * η * t) ^ 2 = 1 / η := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.tanh (2 * η * s) / (2 * η))
      ((1 : ℝ) / Real.cosh (2 * η * t) ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ 2 * η * s) (2 * η) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * η)
    exact (((Real.hasDerivAt_tanh (2 * η * t)).comp t hlin).div_const (2 * η)).congr_deriv
      (by field_simp [hη.ne'])
  have htop : Tendsto (fun s ↦ Real.tanh (2 * η * s) / (2 * η)) atTop (𝓝 (1 / (2 * η))) :=
    (Real.tendsto_tanh_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * η))).div_const (2 * η)
  have hbot : Tendsto (fun s ↦ Real.tanh (2 * η * s) / (2 * η)) atBot (𝓝 (-1 / (2 * η))) := by
    have h := (Real.tendsto_tanh_atBot.comp
      (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 2 * η))).div_const (2 * η)
    simpa [neg_div] using h
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_inv_cosh_sq hη) hbot htop]
  ring

/-- Exact normalization constant `γ = 2 i / η` for the 1-soliton eigenfunction (`η > 0`). -/
theorem zsNormalization_oneSoliton {η : ℝ} (hη : 0 < η) :
    zsNormalization (oneSolitonPsi1 η) (oneSolitonPsi2 η) = 2 * I / (η : ℂ) := by
  rw [zsNormalization_def]
  have hfun : (fun t ↦ oneSolitonPsi1 η t * oneSolitonPsi2 η t) =
      fun t ↦ I * (((1 : ℝ) / Real.cosh (2 * η * t) ^ 2 : ℝ) : ℂ) := by
    ext t
    have hexp : Real.exp (-η * t) * Real.exp (η * t) = 1 := by rw [← Real.exp_add]; simp
    have hc : (Real.exp (-η * t) / Real.cosh (2 * η * t)) *
        (Real.exp (η * t) / Real.cosh (2 * η * t)) = (1 : ℝ) / Real.cosh (2 * η * t) ^ 2 := by
      rw [div_mul_div_comm, hexp, ← sq]
    simpa [oneSolitonPsi1_apply, oneSolitonPsi2_apply, Complex.ofReal_mul,
      mul_left_comm, mul_assoc] using congrArg (fun x : ℝ ↦ I * (x : ℂ)) hc
  rw [hfun, integral_const_mul, integral_complex_ofReal, integral_inv_cosh_sq hη]
  push_cast; ring

/-- Non-vanishing of the 1-soliton eigenfunction normalization constant for `η > 0`. -/
theorem zsNormalization_oneSoliton_ne_zero {η : ℝ} (hη : 0 < η) :
    zsNormalization (oneSolitonPsi1 η) (oneSolitonPsi2 η) ≠ 0 := by
  rw [zsNormalization_oneSoliton hη]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hη.ne')

/-- Exact `L²`-energy `∫ |u(t)|² dt = 4 η` for the 1-soliton potential (`η > 0`), realizing
equality in the trace inequality. -/
theorem integral_normSq_oneSolitonPotential {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, Complex.normSq (oneSolitonPotential η t) = 4 * η := by
  have hfun : (fun t ↦ Complex.normSq (oneSolitonPotential η t)) =
      fun t ↦ (4 * η ^ 2) * ((1 : ℝ) / Real.cosh (2 * η * t) ^ 2) := by
    ext t; simp only [oneSolitonPotential_apply, Complex.normSq_ofReal]; ring
  rw [hfun, integral_const_mul, integral_inv_cosh_sq hη]
  field_simp [hη.ne']

/-- Concrete non-trivial unconditional non-vacuity witness for `IsZSFirstOrderPert` and
`zs_firstOrder_dlam_eq`, obtained by differentiating the 1-soliton family
`(oneSolitonPotential η, I * η, oneSolitonPsi1 η, oneSolitonPsi2 η)` with respect to `η`
at `η = 1` (`du 0 = 2 ≠ 0`, `dlam = I ≠ 0`). -/
theorem isZSFirstOrderPert_oneSoliton_witness :
    let u := oneSolitonPotential 1
    let lam : ℂ := I
    let psi1 := oneSolitonPsi1 1
    let psi2 := oneSolitonPsi2 1
    let du : ℝ → ℂ := fun t ↦
      ((2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2 : ℝ) : ℂ)
    let dlam : ℂ := I
    let dpsi1 : ℝ → ℂ := fun t ↦
      (((-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) /
        Real.cosh (2 * t) ^ 2 : ℝ) : ℂ)
    let dpsi2 : ℝ → ℂ := fun t ↦
      I * ((((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t) /
        Real.cosh (2 * t) ^ 2 : ℝ) : ℂ)
    IsZSEigenpair u lam psi1 psi2 ∧
      IsZSFirstOrderPert u du lam dlam psi1 psi2 dpsi1 dpsi2 ∧
      Integrable (fun t ↦ psi1 t * psi2 t) ∧
      Integrable (fun t ↦ psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t) ∧
      Tendsto (fun t ↦ psi2 t * dpsi1 t - psi1 t * dpsi2 t) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ psi2 t * dpsi1 t - psi1 t * dpsi2 t) atTop (𝓝 0) ∧
      zsNormalization psi1 psi2 ≠ 0 ∧
      du 0 ≠ 0 ∧ dlam ≠ 0 ∧
      dlam = (∫ t : ℝ, (psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t)) /
        zsNormalization psi1 psi2 := by
  intro u lam psi1 psi2 du dlam dpsi1 dpsi2
  have heig : IsZSEigenpair u lam psi1 psi2 := by
    simpa [u, lam, psi1, psi2] using isZSEigenpair_oneSoliton 1
  have hnorm_ne : zsNormalization psi1 psi2 ≠ 0 := by
    simpa [psi1, psi2] using zsNormalization_oneSoliton_ne_zero one_pos
  have hd_dp1 : ∀ t : ℝ, HasDerivAt dpsi1
      (((((-(1 + 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp (-t)) *
          Real.cosh (2 * t) ^ 2 -
        (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) *
          (4 * Real.cosh (2 * t) * Real.sinh (2 * t))) /
        (Real.cosh (2 * t) ^ 2) ^ 2 : ℝ) : ℂ) t := by
    intro t
    have h2t : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hc : HasDerivAt (fun s ↦ Real.cosh (2 * s)) (Real.sinh (2 * t) * 2) t := h2t.cosh
    have hs : HasDerivAt (fun s ↦ Real.sinh (2 * s)) (Real.cosh (2 * t) * 2) t := h2t.sinh
    have htc : HasDerivAt (fun s ↦ s * Real.cosh (2 * s))
        (1 * Real.cosh (2 * t) + t * (Real.sinh (2 * t) * 2)) t := (hasDerivAt_id t).mul hc
    have h2ts : HasDerivAt (fun s ↦ 2 * s * Real.sinh (2 * s))
        (2 * Real.sinh (2 * t) + 2 * t * (Real.cosh (2 * t) * 2)) t := h2t.mul hs
    have hneg_t : HasDerivAt (fun s ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hexp_neg : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t := hneg_t.exp
    have hnum : HasDerivAt
        (fun s ↦ -(s * Real.cosh (2 * s) + 2 * s * Real.sinh (2 * s)) * Real.exp (-s))
        (((-(1 + 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp (-t))) t := by
      convert (((htc.add h2ts).neg).mul hexp_neg) using 1
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    have hden : HasDerivAt (fun s ↦ Real.cosh (2 * s) ^ 2)
        (4 * Real.cosh (2 * t) * Real.sinh (2 * t)) t := by
      convert (hc.pow 2) using 1
      ring
    exact (hnum.div hden (pow_ne_zero 2 (Real.cosh_pos _).ne')).ofReal_comp
  have hd_dp2 : ∀ t : ℝ, HasDerivAt dpsi2
      (I * ((((((1 - 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp t) *
          Real.cosh (2 * t) ^ 2 -
        ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t) *
          (4 * Real.cosh (2 * t) * Real.sinh (2 * t))) /
        (Real.cosh (2 * t) ^ 2) ^ 2 : ℝ) : ℂ)) t := by
    intro t
    have h2t : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hc : HasDerivAt (fun s ↦ Real.cosh (2 * s)) (Real.sinh (2 * t) * 2) t := h2t.cosh
    have hs : HasDerivAt (fun s ↦ Real.sinh (2 * s)) (Real.cosh (2 * t) * 2) t := h2t.sinh
    have htc : HasDerivAt (fun s ↦ s * Real.cosh (2 * s))
        (1 * Real.cosh (2 * t) + t * (Real.sinh (2 * t) * 2)) t := (hasDerivAt_id t).mul hc
    have h2ts : HasDerivAt (fun s ↦ 2 * s * Real.sinh (2 * s))
        (2 * Real.sinh (2 * t) + 2 * t * (Real.cosh (2 * t) * 2)) t := h2t.mul hs
    have hnum : HasDerivAt
        (fun s ↦ (s * Real.cosh (2 * s) - 2 * s * Real.sinh (2 * s)) * Real.exp s)
        ((((1 - 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp t)) t := by
      convert ((htc.sub h2ts).mul (Real.hasDerivAt_exp t)) using 1
      simp only [Pi.sub_apply]
      ring
    have hden : HasDerivAt (fun s ↦ Real.cosh (2 * s) ^ 2)
        (4 * Real.cosh (2 * t) * Real.sinh (2 * t)) t := by
      convert (hc.pow 2) using 1
      ring
    exact ((hnum.div hden (pow_ne_zero 2 (Real.cosh_pos _).ne')).ofReal_comp).const_mul I
  have hpert : IsZSFirstOrderPert u du lam dlam psi1 psi2 dpsi1 dpsi2 := by
    refine ⟨fun t ↦ (hd_dp1 t).differentiableAt, fun t ↦ (hd_dp2 t).differentiableAt, fun t ↦ ?_⟩
    rw [(hd_dp1 t).deriv, (hd_dp2 t).deriv]
    have hcosh_ne : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hexp_pos : Real.exp t = Real.exp (-t) * (Real.cosh (2 * t) + Real.sinh (2 * t)) := by
      rw [Real.cosh_add_sinh, ← Real.exp_add]; ring_nf
    have hexp_neg : Real.exp (-t) = Real.exp t * (Real.cosh (2 * t) - Real.sinh (2 * t)) := by
      rw [Real.cosh_sub_sinh, ← Real.exp_add]; ring_nf
    have hr1 :
        ((((-(1 + 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp (-t)) *
            Real.cosh (2 * t) ^ 2 -
          (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) *
            (4 * Real.cosh (2 * t) * Real.sinh (2 * t))) /
          (Real.cosh (2 * t) ^ 2) ^ 2) +
          (2 / Real.cosh (2 * t)) *
            ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
              Real.cosh (2 * t) ^ 2) -
          (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t) /
            Real.cosh (2 * t) ^ 2) +
          (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) *
            (Real.exp t / Real.cosh (2 * t)) -
          (Real.exp (-t) / Real.cosh (2 * t)) = 0 := by
      rw [hexp_pos]
      field_simp [hcosh_ne]
      ring
    have hr2 :
        -(2 / Real.cosh (2 * t)) *
            (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t) /
              Real.cosh (2 * t) ^ 2) +
          ((((1 - 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp t) *
              Real.cosh (2 * t) ^ 2 -
            ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t) *
              (4 * Real.cosh (2 * t) * Real.sinh (2 * t))) /
            (Real.cosh (2 * t) ^ 2) ^ 2 +
          ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
            Real.cosh (2 * t) ^ 2) -
          (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) *
            (Real.exp (-t) / Real.cosh (2 * t)) +
          (Real.exp t / Real.cosh (2 * t)) = 0 := by
      rw [hexp_neg]
      field_simp [hcosh_ne]
      ring
    simp only [u, lam, psi1, psi2, du, dlam, dpsi1, dpsi2,
      oneSolitonPotential_apply, oneSolitonPsi1_apply, oneSolitonPsi2_apply,
      mul_one, one_mul, neg_mul, Complex.star_def, Complex.conj_ofReal]
    constructor
    · have h1c : I * (((((((-(1 + 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) *
            Real.exp (-t)) * Real.cosh (2 * t) ^ 2 -
          (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) *
            (4 * Real.cosh (2 * t) * Real.sinh (2 * t))) /
          (Real.cosh (2 * t) ^ 2) ^ 2) +
          (2 / Real.cosh (2 * t)) *
            ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
              Real.cosh (2 * t) ^ 2) -
          (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t) /
            Real.cosh (2 * t) ^ 2) +
          (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) *
            (Real.exp t / Real.cosh (2 * t)) -
          (Real.exp (-t) / Real.cosh (2 * t)) : ℝ) : ℂ)) = 0 := by rw [hr1]; simp
      rw [← h1c]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    · have h2c : (((-(2 / Real.cosh (2 * t)) *
            (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t) /
              Real.cosh (2 * t) ^ 2) +
          ((((1 - 3 * t) * Real.cosh (2 * t) - 2 * Real.sinh (2 * t)) * Real.exp t) *
              Real.cosh (2 * t) ^ 2 -
            ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t) *
              (4 * Real.cosh (2 * t) * Real.sinh (2 * t))) /
            (Real.cosh (2 * t) ^ 2) ^ 2 +
          ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
            Real.cosh (2 * t) ^ 2) -
          (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) *
            (Real.exp (-t) / Real.cosh (2 * t)) +
          (Real.exp t / Real.cosh (2 * t)) : ℝ) : ℂ)) = 0 := by rw [hr2]; simp
      rw [← h2c]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring_nf
      simp only [Complex.I_sq, mul_neg, mul_one, neg_mul, sub_neg_eq_add]
      ring
  have hint_norm : Integrable (fun t ↦ psi1 t * psi2 t) := by
    have hfun : (fun t ↦ psi1 t * psi2 t) =
        fun t ↦ I * (((1 : ℝ) / Real.cosh (2 * t) ^ 2 : ℝ) : ℂ) := by
      ext t
      have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      have hc : (Real.exp (-t) / Real.cosh (2 * t)) * (Real.exp t / Real.cosh (2 * t)) =
          (1 : ℝ) / Real.cosh (2 * t) ^ 2 := by rw [div_mul_div_comm, hexp, ← sq]
      simpa [psi1, psi2, oneSolitonPsi1_apply, oneSolitonPsi2_apply, Complex.ofReal_mul,
        mul_left_comm, mul_assoc] using congrArg (fun x : ℝ ↦ I * (x : ℂ)) hc
    rw [hfun]
    simpa using (integrable_inv_cosh_sq one_pos).ofReal.const_mul I
  have hcosh_lb : ∀ t : ℝ, Real.exp (2 * |t|) / 2 ≤ Real.cosh (2 * t) := by
    intro t
    rw [Real.cosh_eq]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(2 * t))]
    · rw [abs_of_nonpos ht]
      have hneg : 2 * -t = -(2 * t) := by ring
      rw [hneg]; linarith [Real.exp_pos (2 * t)]
  have hinv_cosh_sq_le : ∀ t : ℝ, 1 / Real.cosh (2 * t) ^ 2 ≤ 4 * Real.exp (-4 * |t|) := by
    intro t
    have hsq : Real.exp (4 * |t|) / 4 ≤ Real.cosh (2 * t) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hcosh_lb t) 2
      have hexp2 : Real.exp (2 * |t|) ^ 2 = Real.exp (4 * |t|) := by
        rw [← Real.exp_nat_mul]; ring_nf
      linarith [h1, hexp2]
    rw [show (-4 * |t| : ℝ) = -(4 * |t|) by ring, Real.exp_neg]
    calc 1 / Real.cosh (2 * t) ^ 2 ≤ 1 / (Real.exp (4 * |t|) / 4) :=
          one_div_le_one_div_of_le (by positivity) hsq
      _ = 4 * (Real.exp (4 * |t|))⁻¹ := by ring
  have habs_sinh : ∀ t : ℝ, |Real.sinh (2 * t)| ≤ Real.cosh (2 * t) := by
    intro t
    exact abs_le.mpr ⟨by linarith [Real.cosh_add_sinh (2 * t), Real.exp_pos (2 * t)],
      by linarith [Real.cosh_sub_sinh (2 * t), Real.exp_pos (-(2 * t))]⟩
  have hte : ∀ t : ℝ, |t| ≤ Real.exp |t| := fun t ↦ by linarith [Real.add_one_le_exp |t|]
  have hint_pert : Integrable (fun t ↦ psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t) := by
    have hsimp : (fun t ↦ psi2 t ^ 2 * star (du t) - psi1 t ^ 2 * du t) =
        fun t ↦ ((-4 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) /
          Real.cosh (2 * t) ^ 3 : ℝ) : ℂ) := by
      ext t
      have hsum : Real.exp t ^ 2 + Real.exp (-t) ^ 2 = 2 * Real.cosh (2 * t) := by
        have hexp_sq1 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
        have hexp_sq2 : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hexp_sq1, hexp_sq2, Real.cosh_eq (2 * t)]; ring
      have hcne : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos _).ne'
      have hreal : -(Real.exp t / Real.cosh (2 * t)) ^ 2 *
          (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) -
          (Real.exp (-t) / Real.cosh (2 * t)) ^ 2 *
          (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) =
          -4 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 3 := by
        rw [div_pow, div_pow, ← mul_sub_right_distrib, ← neg_add', ← add_div, hsum]
        field_simp [hcne]
        ring
      simp only [psi1, psi2, du, oneSolitonPsi1_apply, oneSolitonPsi2_apply, mul_one, one_mul,
        neg_mul, Complex.star_def, Complex.conj_ofReal]
      calc (I * ((Real.exp t / Real.cosh (2 * t) : ℝ) : ℂ)) ^ 2 *
              ((2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) /
                Real.cosh (2 * t) ^ 2 : ℝ) : ℂ) -
            ((Real.exp (-t) / Real.cosh (2 * t) : ℝ) : ℂ) ^ 2 *
              ((2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) /
                Real.cosh (2 * t) ^ 2 : ℝ) : ℂ)
          = ((-(Real.exp t / Real.cosh (2 * t)) ^ 2 *
                (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2) -
              (Real.exp (-t) / Real.cosh (2 * t)) ^ 2 *
                (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) /
                  Real.cosh (2 * t) ^ 2) : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
              Complex.ofReal_pow]
            ring_nf
            simp only [Complex.I_sq, neg_mul, one_mul]
        _ = ((-4 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) /
              Real.cosh (2 * t) ^ 3 : ℝ) : ℂ) := by rw [hreal]
      congr 1
      ring
    rw [hsimp]
    refine ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 3)).const_mul
        32).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · refine Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp ?_)
      exact (continuous_const.mul
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub
          ((continuous_const.mul continuous_id).mul (Real.continuous_sinh.comp
            (continuous_const.mul continuous_id))))).div
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 3)
        fun t ↦ pow_ne_zero 3 (Real.cosh_pos _).ne'
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_neg]
      have hcp : 0 < Real.cosh (2 * t) := Real.cosh_pos _
      rw [abs_pow, abs_of_pos hcp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hnum_le : |Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)| ≤
          (1 + 2 * |t|) * Real.cosh (2 * t) := by
        calc |Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)|
            ≤ |Real.cosh (2 * t)| + |2 * t * Real.sinh (2 * t)| := abs_sub _ _
          _ = Real.cosh (2 * t) + 2 * |t| * |Real.sinh (2 * t)| := by
              rw [abs_of_pos hcp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ Real.cosh (2 * t) + 2 * |t| * Real.cosh (2 * t) := by gcongr; exact habs_sinh t
          _ = (1 + 2 * |t|) * Real.cosh (2 * t) := by ring
      have hexp_comb : Real.exp |t| * Real.exp (-4 * |t|) = Real.exp (-3 * |t|) := by
        rw [← Real.exp_add]; ring_nf
      calc 4 * |Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)| / Real.cosh (2 * t) ^ 3
          ≤ 4 * ((1 + 2 * |t|) * Real.cosh (2 * t)) / Real.cosh (2 * t) ^ 3 := by gcongr
        _ = 4 * (1 + 2 * |t|) * (1 / Real.cosh (2 * t) ^ 2) := by
            field_simp [hcp.ne']
        _ ≤ 4 * (2 * Real.exp |t|) * (4 * Real.exp (-4 * |t|)) := by
            gcongr
            · linarith [Real.add_one_le_exp |t|]
            · exact hinv_cosh_sq_le t
        _ = 32 * Real.exp (-3 * |t|) := by rw [← hexp_comb]; ring
        _ ≤ 32 * Real.exp (-(3 * |t|)) := le_of_eq (by ring_nf)
  have hwr_eq : ∀ t : ℝ, psi2 t * dpsi1 t - psi1 t * dpsi2 t =
      -(2 * I * ((t / Real.cosh (2 * t) ^ 2 : ℝ) : ℂ)) := by
    intro t
    have hcne : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hreal : (Real.exp t / Real.cosh (2 * t)) *
        (-((t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) /
          Real.cosh (2 * t) ^ 2) -
        (Real.exp (-t) / Real.cosh (2 * t)) *
        ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
          Real.cosh (2 * t) ^ 2) =
        -2 * t / Real.cosh (2 * t) ^ 2 := by
      have hexp' : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      field_simp [hcne]
      linear_combination -(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * hexp -
        (t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * hexp'
    simp only [psi1, psi2, dpsi1, dpsi2, oneSolitonPsi1_apply, oneSolitonPsi2_apply,
      mul_one, one_mul, neg_mul]
    have hlhs :
        I * ((Real.exp t / Real.cosh (2 * t) : ℝ) : ℂ) *
            ((-((t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) /
              Real.cosh (2 * t) ^ 2 : ℝ) : ℂ) -
          ((Real.exp (-t) / Real.cosh (2 * t) : ℝ) : ℂ) * (I *
            (((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
              Real.cosh (2 * t) ^ 2 : ℝ) : ℂ)) =
          I * (((Real.exp t / Real.cosh (2 * t)) *
              (-((t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t)) /
                Real.cosh (2 * t) ^ 2) -
            (Real.exp (-t) / Real.cosh (2 * t)) *
              ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
                Real.cosh (2 * t) ^ 2) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    rw [hlhs, hreal]
    rw [show (-2 * t / Real.cosh (2 * t) ^ 2 : ℝ) = -(2 * (t / Real.cosh (2 * t) ^ 2)) by ring]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have htend_abs : Tendsto (fun t : ℝ ↦ 8 * Real.exp (-3 * |t|)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -3 * |t|) atTop atBot :=
      tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 8
  have htend_abs_bot : Tendsto (fun t : ℝ ↦ 8 * Real.exp (-3 * |t|)) atBot (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -3 * |t|) atBot atBot :=
      tendsto_abs_atBot_atTop.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 8
  have hbound_wr : ∀ t : ℝ, ‖psi2 t * dpsi1 t - psi1 t * dpsi2 t‖ ≤ 8 * Real.exp (-3 * |t|) := by
    intro t
    rw [hwr_eq t, norm_neg, norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (Real.cosh_pos _)]
    have hexp_comb : Real.exp |t| * Real.exp (-4 * |t|) = Real.exp (-3 * |t|) := by
      rw [← Real.exp_add]; ring_nf
    calc 2 * (|t| / Real.cosh (2 * t) ^ 2)
        = 2 * |t| * (1 / Real.cosh (2 * t) ^ 2) := by ring
      _ ≤ 2 * Real.exp |t| * (4 * Real.exp (-4 * |t|)) := by
            gcongr
            · exact hte t
            · exact hinv_cosh_sq_le t
      _ = 8 * Real.exp (-3 * |t|) := by rw [← hexp_comb]; ring
  have hbot : Tendsto (fun t ↦ psi2 t * dpsi1 t - psi1 t * dpsi2 t) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun t ↦ norm_nonneg _) hbound_wr htend_abs_bot)
  have htop : Tendsto (fun t ↦ psi2 t * dpsi1 t - psi1 t * dpsi2 t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun t ↦ norm_nonneg _) hbound_wr htend_abs)
  have hdu0 : du 0 ≠ 0 := by
    simp [du]
  have hdlam0 : dlam ≠ 0 := I_ne_zero
  exact ⟨heig, hpert, hint_norm, hint_pert, hbot, htop, hnorm_ne, hdu0, hdlam0,
    zs_firstOrder_dlam_eq heig hpert hint_norm hint_pert hbot htop hnorm_ne⟩

/-- Direct `IsZSFirstOrderPert` witness extracted from `isZSFirstOrderPert_oneSoliton_witness`. -/
theorem isZSFirstOrderPert_oneSoliton :
    IsZSFirstOrderPert (oneSolitonPotential 1)
      (fun t ↦ Complex.ofReal
        (2 * (Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) / Real.cosh (2 * t) ^ 2))
      I I (oneSolitonPsi1 1) (oneSolitonPsi2 1)
      (fun t ↦ Complex.ofReal
        (-(t * Real.cosh (2 * t) + 2 * t * Real.sinh (2 * t)) * Real.exp (-t) /
          Real.cosh (2 * t) ^ 2))
      (fun t ↦ I * Complex.ofReal
        ((t * Real.cosh (2 * t) - 2 * t * Real.sinh (2 * t)) * Real.exp t /
          Real.cosh (2 * t) ^ 2)) :=
  isZSFirstOrderPert_oneSoliton_witness.2.1

/-! ### Discrete Modified Ablowitz–Ladik Symmetry and Degree-of-Freedom Counting -/

/-- One step of the discrete modified Ablowitz–Ladik eigenvalue recurrence
`ψ₁(p+1) = z ψ₁(p) + q ψ₂(p)` and `ψ₂(p+1) = r ψ₁(p) + z⁻¹ ψ₂(p)`. -/
def IsDiscreteALStep (q r z psi1_p psi2_p psi1_succ psi2_succ : ℂ) : Prop :=
  psi1_succ = z * psi1_p + q * psi2_p ∧ psi2_succ = r * psi1_p + z⁻¹ * psi2_p

/-- Discrete modified Ablowitz–Ladik eigenfunction equation on `ℤ`. -/
def IsDiscreteALEigen (q r : ℤ → ℂ) (z : ℂ) (psi1 psi2 : ℤ → ℂ) : Prop :=
  ∀ p : ℤ, IsDiscreteALStep (q p) (r p) z (psi1 p) (psi2 p) (psi1 (p + 1)) (psi2 (p + 1))

theorem isDiscreteALStep_iff {q r z psi1_p psi2_p psi1_succ psi2_succ : ℂ} :
    IsDiscreteALStep q r z psi1_p psi2_p psi1_succ psi2_succ ↔
      psi1_succ = z * psi1_p + q * psi2_p ∧ psi2_succ = r * psi1_p + z⁻¹ * psi2_p := Iff.rfl

theorem isDiscreteALEigen_iff {q r : ℤ → ℂ} {z : ℂ} {psi1 psi2 : ℤ → ℂ} :
    IsDiscreteALEigen q r z psi1 psi2 ↔
      ∀ p : ℤ, IsDiscreteALStep (q p) (r p) z (psi1 p) (psi2 p) (psi1 (p + 1)) (psi2 (p + 1)) :=
  Iff.rfl

/-- Shifting the spectral parameter `λ ↦ λ + π / τ` negates the Floquet multiplier
`z = exp(-i λ τ)`. -/
theorem discreteAL_shift_eigenvalue {lam : ℂ} {τ : ℝ} (hτ : τ ≠ 0) :
    Complex.exp (-I * (lam + ((Real.pi / τ : ℝ) : ℂ)) * (τ : ℂ)) =
      -Complex.exp (-I * lam * (τ : ℂ)) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hexp : -I * (lam + ((Real.pi / τ : ℝ) : ℂ)) * (τ : ℂ) =
      (-I * lam * (τ : ℂ)) + -(Real.pi * I) := by
    push_cast; field_simp [hτc]; ring
  rw [hexp, Complex.exp_add, Complex.exp_neg_pi_mul_I]; ring

/-- Parity symmetry of the discrete modified Ablowitz–Ladik system: negating `z` corresponds
to alternating signs `((-1)^p ψ₁(p), (-1)^(p+1) ψ₂(p))`. -/
theorem isDiscreteALEigen_neg_z_iff {q r : ℤ → ℂ} {z : ℂ} {psi1 psi2 : ℤ → ℂ} :
    IsDiscreteALEigen q r (-z) (fun p ↦ (-1 : ℂ) ^ p * psi1 p)
        (fun p ↦ (-1 : ℂ) ^ (p + 1) * psi2 p) ↔
      IsDiscreteALEigen q r z psi1 psi2 := by
  refine forall_congr' fun p ↦ ?_
  have hs_ne : (-1 : ℂ) ^ p ≠ 0 := zpow_ne_zero p (by norm_num)
  have hp1 : (-1 : ℂ) ^ (p + 1) = -((-1 : ℂ) ^ p) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  have hp2 : (-1 : ℂ) ^ (p + 1 + 1) = (-1 : ℂ) ^ p := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, hp1]; ring
  simp only [isDiscreteALStep_iff, hp1, hp2, inv_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact ⟨mul_left_cancel₀ (neg_ne_zero.mpr hs_ne) (by linear_combination h1),
      mul_left_cancel₀ hs_ne (by linear_combination h2)⟩
  · exact ⟨by linear_combination -((-1 : ℂ) ^ p) * h1,
      by linear_combination (-1 : ℂ) ^ p * h2⟩

/-- Concrete non-trivial witness for `IsDiscreteALEigen` with nonzero potentials `q = r = 1`
and nowhere-vanishing eigenfunction `ψ₁(p) = ψ₂(p) = 2^p`. -/
theorem isDiscreteALEigen_nonTrivial_witness :
    IsDiscreteALEigen (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (1 : ℂ)
      (fun p ↦ (2 : ℂ) ^ p) (fun p ↦ (2 : ℂ) ^ p) := by
  intro p
  simp only [isDiscreteALStep_iff, one_mul, inv_one]
  rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one]
  exact ⟨by ring, by ring⟩

/-- Degree-of-freedom balance for discrete ZS scattering data: if `2 M` real eigenvalues split
into `N` complex quadruplets (`4 N` real) and `N_c` real pairs (`2 N_c` real), then
`2 N + N_c = M`. -/
theorem discreteAL_dof_count {M N Nc : ℕ} (h : 2 * M = 4 * N + 2 * Nc) : 2 * N + Nc = M := by omega

/-! ### Deterministic Scattering Evolution, Energy Bound, and Gaussian Invariance -/

/-- Deterministic propagation law for `log b_n(x) = log b_n(0) - 4 i λ² x`. -/
def logBDetEvol (logB0 lam x : ℂ) : ℂ := logB0 - 4 * I * lam ^ 2 * x

/-- Deterministic propagation law for `log ρ_ξ(x) = log ρ_ξ(0) - 4 i ξ² x`. -/
def logRhoDetEvol (logRho0 ξ x : ℂ) : ℂ := logRho0 - 4 * I * ξ ^ 2 * x

theorem logBDetEvol_def (logB0 lam x : ℂ) :
    logBDetEvol logB0 lam x = logB0 - 4 * I * lam ^ 2 * x := by rfl

theorem logRhoDetEvol_def (logRho0 ξ x : ℂ) :
    logRhoDetEvol logRho0 ξ x = logRho0 - 4 * I * ξ ^ 2 * x := by rfl

@[simp] theorem logBDetEvol_zero (logB0 lam : ℂ) : logBDetEvol logB0 lam 0 = logB0 := by
  simp [logBDetEvol]

theorem logBDetEvol_add (logB0 lam x₁ x₂ : ℂ) :
    logBDetEvol (logBDetEvol logB0 lam x₁) lam x₂ = logBDetEvol logB0 lam (x₁ + x₂) := by
  simp only [logBDetEvol]; ring

@[simp] theorem logRhoDetEvol_zero (logRho0 ξ : ℂ) : logRhoDetEvol logRho0 ξ 0 = logRho0 := by
  simp [logRhoDetEvol]

theorem logRhoDetEvol_add (logRho0 ξ x₁ x₂ : ℂ) :
    logRhoDetEvol (logRhoDetEvol logRho0 ξ x₁) ξ x₂ = logRhoDetEvol logRho0 ξ (x₁ + x₂) := by
  simp only [logRhoDetEvol]; ring

/-- Reflection coefficient modulus invariance under deterministic NLSE propagation for real
spectral parameter `ξ` and distance `x`. -/
theorem norm_exp_logRhoDetEvol (logRho0 : ℂ) (ξ x : ℝ) :
    ‖Complex.exp (logRhoDetEvol logRho0 (ξ : ℂ) (x : ℂ))‖ = ‖Complex.exp logRho0‖ := by
  have heq : logRhoDetEvol logRho0 (ξ : ℂ) (x : ℂ) =
      logRho0 + ((-4 * ξ ^ 2 * x : ℝ) : ℂ) * I := by simp only [logRhoDetEvol]; push_cast; ring
  rw [heq, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Total `L²` pulse energy `E(u) = ∫ |u(t)|² dt`. -/
noncomputable def totalPulseEnergy (u : ℝ → ℂ) : ℝ := ∫ t : ℝ, Complex.normSq (u t)

theorem totalPulseEnergy_def (u : ℝ → ℂ) :
    totalPulseEnergy u = ∫ t : ℝ, Complex.normSq (u t) := by rfl

/-- Exact energy identity `totalPulseEnergy (oneSolitonPotential η) = 4 η` for `η > 0`. -/
theorem totalPulseEnergy_oneSoliton {η : ℝ} (hη : 0 < η) :
    totalPulseEnergy (oneSolitonPotential η) = 4 * η :=
  integral_normSq_oneSolitonPotential hη

/-- Soliton count upper bound `N ≤ B * T / 2` from the trace-energy inequality `4 ∑ η_k ≤ E`
and average energy `E ≤ D * B * T`. -/
theorem soliton_count_le_of_energy_bound {ι : Type*} {s : Finset ι} {η : ι → ℝ}
    {E D B T : ℝ} {N : ℕ} (hD : 0 < D) (hE_lb : 4 * ∑ k ∈ s, η k ≤ E)
    (hE_ub : E ≤ D * B * T) (hN : (N : ℝ) * (D / 2) ≤ ∑ k ∈ s, η k) :
    (N : ℝ) ≤ B * T / 2 := by
  have h1 : 2 * D * (N : ℝ) ≤ D * B * T := by linarith
  nlinarith

/-- Any `μ`-measure-preserving map `T` that preserves the energy functional `E` also preserves
the Gibbs/Gaussian-weighted measure
`μ.withDensity (fun u ↦ ENNReal.ofReal (c * exp (-a * E u)))`. -/
theorem measurePreserving_withDensity_exp_neg_mul_of_invariant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : α → α} {E : α → ℝ} (hT : MeasurePreserving T μ μ)
    (hE_meas : Measurable E) (hE_inv : ∀ u, E (T u) = E u) (c a : ℝ) :
    MeasurePreserving T
      (μ.withDensity (fun u ↦ ENNReal.ofReal (c * Real.exp (-a * E u))))
      (μ.withDensity (fun u ↦ ENNReal.ofReal (c * Real.exp (-a * E u)))) := by
  let g : α → ENNReal := fun u ↦ ENNReal.ofReal (c * Real.exp (-a * E u))
  have hg_meas : Measurable g :=
    (measurable_const.mul ((measurable_const.mul hE_meas).exp)).ennreal_ofReal
  have hg_comp : g ∘ T = g := by ext u; simp [g, hE_inv u]
  refine ⟨hT.measurable, ?_⟩
  calc (μ.withDensity g).map T = (μ.withDensity (g ∘ T)).map T := by rw [hg_comp]
    _ = (μ.map T).withDensity g := Measure.map_withDensity_comp hT.measurable hg_meas
    _ = μ.withDensity g := by rw [hT.map_eq]

end Papers.arxiv_2502_17702

end
