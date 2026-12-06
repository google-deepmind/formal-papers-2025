module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.Basic
public import Papers.arxiv_2501_01795.RandomCoefficientsIBP

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Random Coefficients: Fourth-Order Fourier PDE and Characteristic Solution (Section 4)

Formalization of equations `(4.15)`–`(4.38)` of P. O. Mchedlov-Petrosyan and L. N. Davydov
(`arXiv:2501.01795v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.isRandomCoeffPDESol`,
  `Papers.arxiv_2501_01795.isRandomCoeffPDESol_implies_fourierPDE`:
  Fourth-order physical-space PDE `(4.15)` and derivation of the Fourier PDE `(4.17)`.
* `Papers.arxiv_2501_01795.QPoly`, `Papers.arxiv_2501_01795.Q0Poly`,
  `Papers.arxiv_2501_01795.GPoly`, `Papers.arxiv_2501_01795.randomCoeffUSol`:
  Characteristic solution `(4.25)`–`(4.27)` of the transport PDE `(4.20)`.
* `Papers.arxiv_2501_01795.randomCoeffFourierSol`,
  `Papers.arxiv_2501_01795.randomCoeffFourierSol_solves_pde`:
  Exact Fourier-space solution `(4.35)` and verification of `(4.17)`.
* `Papers.arxiv_2501_01795.gaussianPhysicalSol_isRandomCoeffPDESol`,
  `Papers.arxiv_2501_01795.randomCoeffFourierSol_nonvacuity`: Explicit Gaussian non-vacuity.

## Source correspondence

* Equations `(4.15)`–`(4.38)` in `main.tex` (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology

section FourierPDEAndCharacteristicSolution

/-- Solution predicate for the fourth-order averaged PDE `(4.15)` in `(x, t)` coupled with the
normalization `(4.4)` and mean-productivity definition `(4.5)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def isRandomCoeffPDESol (k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ)
    (γ : ℝ → ℝ) (fbar : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ∫ x : ℝ, fbar x t = 1) ∧
  (∀ t : ℝ, Integrable (fun x : ℝ ↦ x * fbar x t)) ∧
  (∀ t : ℝ, γ t = ∫ x : ℝ, x * fbar x t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ : ℝ ↦ fbar x τ) t) ∧
  (∀ t : ℝ, ContDiff ℝ 4 (fun x : ℝ ↦ fbar x t)) ∧
  ∀ x t : ℝ, deriv (fun τ : ℝ ↦ fbar x τ) t =
    k * (x - γ t) * fbar x t - (ν + θ₁ * t) * deriv (fun y : ℝ ↦ fbar y t) x +
      (ζ + θ₂ * t) * iteratedDeriv 2 (fun y : ℝ ↦ fbar y t) x -
      θ₃ * t * iteratedDeriv 3 (fun y : ℝ ↦ fbar y t) x +
      θ₄ * t * iteratedDeriv 4 (fun y : ℝ ↦ fbar y t) x
/-- Unfolding lemma for `isRandomCoeffPDESol`. -/
theorem isRandomCoeffPDESol_def (k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ) (γ : ℝ → ℝ) (fbar : ℝ → ℝ → ℝ) :
    isRandomCoeffPDESol k ν ζ θ₁ θ₂ θ₃ θ₄ γ fbar ↔
      (∀ t : ℝ, ∫ x : ℝ, fbar x t = 1) ∧
      (∀ t : ℝ, Integrable (fun x : ℝ ↦ x * fbar x t)) ∧
      (∀ t : ℝ, γ t = ∫ x : ℝ, x * fbar x t) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun τ : ℝ ↦ fbar x τ) t) ∧
      (∀ t : ℝ, ContDiff ℝ 4 (fun x : ℝ ↦ fbar x t)) ∧
      ∀ x t : ℝ, deriv (fun τ : ℝ ↦ fbar x τ) t =
        k * (x - γ t) * fbar x t - (ν + θ₁ * t) * deriv (fun y : ℝ ↦ fbar y t) x +
          (ζ + θ₂ * t) * iteratedDeriv 2 (fun y : ℝ ↦ fbar y t) x -
          θ₃ * t * iteratedDeriv 3 (fun y : ℝ ↦ fbar y t) x +
          θ₄ * t * iteratedDeriv 4 (fun y : ℝ ↦ fbar y t) x := Iff.rfl
/-- Frequency symbol `Ω(ω) = iθ₁ω + θ₂ω² - iθ₃ω³ - θ₄ω⁴` from `(4.18)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def Omega (θ₁ θ₂ θ₃ θ₄ : ℝ) (ω : ℂ) : ℂ :=
  I * (θ₁ : ℂ) * ω + (θ₂ : ℂ) * ω ^ 2 - I * (θ₃ : ℂ) * ω ^ 3 - (θ₄ : ℂ) * ω ^ 4
/-- Unfolding lemma for `Omega`. -/
theorem Omega_def (θ₁ θ₂ θ₃ θ₄ : ℝ) (ω : ℂ) : Omega θ₁ θ₂ θ₃ θ₄ ω =
    I * (θ₁ : ℂ) * ω + (θ₂ : ℂ) * ω ^ 2 - I * (θ₃ : ℂ) * ω ^ 3 - (θ₄ : ℂ) * ω ^ 4 := rfl
private theorem i_pows : (I : ℂ) ^ 2 = -1 ∧ (I : ℂ) ^ 3 = -I ∧
    (I : ℂ) ^ 4 = 1 ∧ (I : ℂ) ^ 5 = I ∧ (I : ℂ) ^ 6 = -1 := by
  have h2 := I_sq
  have h4 : (I : ℂ) ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; ring
  exact ⟨h2, by rw [pow_succ, h2]; ring, h4, by rw [pow_succ, h4, one_mul],
    by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h2]; ring⟩
private theorem hasDerivAt_iteratedDeriv_of_contDiff {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) {m : ℕ} (hm : m < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
  rw [iteratedDeriv_succ]
  exact (hg.differentiable_iteratedDeriv m (by exact_mod_cast hm)).differentiableAt.hasDerivAt
private theorem integrable_cexp_real_mul {g : ℝ → ℝ} {a : ℝ}
    (hg : Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (ω : ℂ) (hω : ω.im = a) :
    Integrable (fun z : ℝ ↦ Complex.exp (-I * ω * z) * (g z : ℂ)) := by
  have hg_m : AEStronglyMeasurable g volume := (hg.aestronglyMeasurable.mul
    (Continuous.rexp (by fun_prop : Continuous fun z ↦ -(a * z))).aestronglyMeasurable).congr
    (.of_forall fun z ↦ by simp only [Pi.mul_apply]; rw [mul_right_comm, ← Real.exp_add]; simp)
  refine hg.norm.mono' (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_m)) (.of_forall fun z ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-I * ω * (z : ℂ)).re = a * z by
    rw [← hω]; simp [Complex.mul_re], Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos (a * z))]
private theorem integral_cexp_mul_iteratedDeriv_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (hg_exp : ∀ (a : ℝ) (m : ℕ), m ≤ 4 →
      Integrable (fun z : ℝ ↦ Real.exp (a * z) * iteratedDeriv m g z))
    {m : ℕ} (hm : m < 4) (ω : ℂ) :
    ∫ z : ℝ, Complex.exp (-I * ω * z) * ((iteratedDeriv (m + 1) g z : ℝ) : ℂ) =
      (I * ω) * ∫ z : ℝ, Complex.exp (-I * ω * z) * ((iteratedDeriv m g z : ℝ) : ℂ) := by
  let u : ℝ → ℂ := fun z ↦ Complex.exp (-I * ω * z)
  let v : ℝ → ℂ := fun z ↦ ((iteratedDeriv m g z : ℝ) : ℂ)
  have huv := integrable_cexp_real_mul (hg_exp ω.im m hm.le) ω rfl
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun z _ ↦ ((hasDerivAt_id' z).ofReal_comp.const_mul (-I * ω)).cexp.congr_deriv
      (by dsimp [u]; ring)) (fun z _ ↦ (hasDerivAt_iteratedDeriv_of_contDiff hg hm z).ofReal_comp)
    (integrable_cexp_real_mul (hg_exp ω.im (m + 1) hm) ω rfl) ((show (fun z ↦ (-I * ω) * u z)
      * v = fun z ↦ (-I * ω) * (u * v) z from funext fun z ↦ by dsimp [u, v]; ring) ▸
      huv.const_mul _) huv
  rw [show ∫ z, u z * ((iteratedDeriv (m + 1) g z : ℝ) : ℂ) = -∫ z, (-I * ω * u z) * v z from
    hibp, ← integral_neg, show (fun z ↦ -((-I * ω * u z) * v z)) =
    fun z ↦ (I * ω) * (u z * v z) from funext fun z ↦ by ring, integral_const_mul]
/-- Fourier transform of a solution to the fourth-order PDE `(4.15)` satisfies `(4.17)`. -/
theorem isRandomCoeffPDESol_implies_fourierPDE {k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ} {γ : ℝ → ℝ}
    {fbar : ℝ → ℝ → ℝ} (hsol : isRandomCoeffPDESol k ν ζ θ₁ θ₂ θ₃ θ₄ γ fbar)
    (h_exp_t : ∀ (a τ : ℝ), Integrable (fun z : ℝ ↦ Real.exp (a * z) * fbar z τ)) {t : ℝ}
    (h_exp_deriv : ∀ (a : ℝ) (m : ℕ), m ≤ 4 →
      Integrable (fun z : ℝ ↦ Real.exp (a * z) * iteratedDeriv m (fun y ↦ fbar y t) z))
    (h_dom : ∀ a : ℝ, ∃ δ > 0, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ z : ℝ, ∀ τ ∈ Metric.ball t δ, Real.exp (a * z) * |deriv (fun s ↦ fbar z s) τ| ≤ B z)
    (ω : ℂ) :
    HasDerivAt (fun τ : ℝ ↦ fourierRep (fun z ↦ fbar z τ) ω)
      (I * (k : ℂ) * deriv (fun w : ℂ ↦ fourierRep (fun z ↦ fbar z t) w) ω -
        ((k * γ t : ℂ) + I * (ν : ℂ) * ω + (ζ : ℂ) * ω ^ 2 +
          (t : ℂ) * Omega θ₁ θ₂ θ₃ θ₄ ω) * fourierRep (fun z ↦ fbar z t) ω) t := by
  obtain ⟨_, _, _, ht_diff, hcd, hpde⟩ := (isRandomCoeffPDESol_def k ν ζ θ₁ θ₂ θ₃ θ₄ γ fbar).mp hsol
  obtain ⟨δ, hδ_pos, B, hB_int, hB_bound⟩ := h_dom ω.im
  let g : ℝ → ℝ := fun y ↦ fbar y t; let E : ℝ → ℂ := fun z ↦ Complex.exp (-I * ω * z)
  let F : ℝ → ℝ → ℂ := fun τ z ↦ E z * (fbar z τ : ℂ)
  let F' : ℝ → ℝ → ℂ := fun τ z ↦ E z * ((deriv (fun s ↦ fbar z s) τ : ℝ) : ℂ)
  let D (m : ℕ) (z : ℝ) : ℂ := ((iteratedDeriv m g z : ℝ) : ℂ)
  have h_pde z : deriv (fun s ↦ fbar z s) t = k * z * g z - k * γ t * g z -
      (ν + θ₁ * t) * iteratedDeriv 1 g z + (ζ + θ₂ * t) * iteratedDeriv 2 g z -
      θ₃ * t * iteratedDeriv 3 g z + θ₄ * t * iteratedDeriv 4 g z := by
    rw [hpde z t, iteratedDeriv_one]; ring
  have hcs : Continuous (fun z ↦ deriv (fun s ↦ fbar z s) t) := by
    have hc (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ 4) := (hcd t).continuous_iteratedDeriv m hm
    have := (hcd t).continuous; have := hc 1 (by norm_num); have := hc 2 (by norm_num)
    have := hc 3 (by norm_num); have := hc 4 (by norm_num); rw [funext h_pde]; fun_prop
  have h0 := integrable_cexp_real_mul (h_exp_t ω.im t) ω rfl
  have h_dt := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds t hδ_pos) (.of_forall fun τ ↦
      ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp (hcd τ).continuous)).aestronglyMeasurable)
    h0 ((Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp hcs)).aestronglyMeasurable (ae_of_all _ fun z τ hτ ↦ by
      dsimp [F', E]; rw [norm_mul, Complex.norm_exp, show (-I * ω * (z : ℂ)).re = ω.im * z by
        simp [Complex.mul_re], Complex.norm_real, Real.norm_eq_abs]; exact hB_bound z τ hτ)
    hB_int (ae_of_all _ fun z τ _ ↦ by
      simpa [F, F'] using (ht_diff z τ).hasDerivAt.ofReal_comp.const_mul (E z))).2).const_mul
    (2 * π : ℂ)⁻¹
  rw [show (fun τ ↦ (2 * π : ℂ)⁻¹ * ∫ z, F τ z) = fun τ ↦ fourierRep (fun z ↦ fbar z τ) ω from
    funext fun τ ↦ (fourierRep_def _ _).symm] at h_dt
  have hz0 : Integrable (fun z ↦ E z * ((z : ℂ) * (g z : ℂ))) :=
    (integrable_pow_mul_cexp_mul g (fun a ↦ h_exp_t a t) 1 ω).congr
      (.of_forall fun z ↦ by dsimp [E]; ring)
  have hm (m : ℕ) (h : m ≤ 4) := integrable_cexp_real_mul (h_exp_deriv ω.im m h) ω rfl
  have h_ibp : ∀ m ≤ 4, ∫ z, E z * D m z = (I * ω) ^ m * ∫ z, E z * (g z : ℂ) := by
    intro m; induction m with | zero => intro _; simp [E, D, iteratedDeriv_zero] | succ m ih =>
      intro h; rw [integral_cexp_mul_iteratedDeriv_succ (hcd t) h_exp_deriv h ω,
        ih (Nat.le_of_succ_le h), pow_succ']; ring
  have h_dw : I * (k : ℂ) * deriv (fun w ↦ fourierRep g w) ω =
      (k : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ z, E z * ((z : ℂ) * (g z : ℂ))) := by
    rw [(hasDerivAt_fourierRep g (fun a ↦ h_exp_t a t) ω).deriv, show (fun z : ℝ ↦
      (-I * (z : ℂ)) * E z * (g z : ℂ)) = fun z ↦ (-I) * (E z * ((z : ℂ) * (g z : ℂ))) from
      funext fun z ↦ by ring, integral_const_mul]
    linear_combination ((k : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ z, E z * ((z : ℂ) * (g z : ℂ)))) *
      (by simp [Complex.I_mul_I] : I * (-I) = 1)
  convert h_dt using 1
  let j (m : ℕ) (h : m ≤ 4) (c : ℂ) := (hm m h).const_mul c
  let j0 := (hz0.const_mul (k : ℂ)).fun_add (h0.const_mul (-(k * γ t : ℂ)))
  let j1 := (j 1 (by decide) (-((ν + θ₁ * t : ℝ) : ℂ))).fun_add
    (j 2 (by decide) ((ζ + θ₂ * t : ℝ) : ℂ))
  let j2 := (j 3 (by decide) (-((θ₃ * t : ℝ) : ℂ))).fun_add (j 4 (by decide) ((θ₄ * t : ℝ) : ℂ))
  rw [show F' t = fun z ↦ ((k : ℂ) * (E z * ((z : ℂ) * (g z : ℂ))) + -(k * γ t : ℂ) *
      (E z * (g z : ℂ))) + ((-((ν + θ₁ * t : ℝ) : ℂ) * (E z * D 1 z) + ((ζ + θ₂ * t : ℝ) : ℂ) *
      (E z * D 2 z)) + (-((θ₃ * t : ℝ) : ℂ) * (E z * D 3 z) + ((θ₄ * t : ℝ) : ℂ) * (E z * D 4 z)))
      from funext fun z ↦ by dsimp [F', E, D]; rw [h_pde z]; push_cast; ring,
    integral_add j0 (j1.fun_add j2), integral_add j1 j2, integral_add (hz0.const_mul _)
      (h0.const_mul _), integral_add (j 1 (by decide) _) (j 2 (by decide) _),
    integral_add (j 3 (by decide) _) (j 4 (by decide) _)]
  simp only [integral_const_mul]; rw [h_ibp 1 (by decide), h_ibp 2 (by decide),
    h_ibp 3 (by decide), h_ibp 4 (by decide), h_dw, fourierRep_def, Omega_def]
  dsimp only [E, g]; push_cast; ring_nf; simp only [i_pows]; ring
/-- Coupled normalization `(4.4)` and mean identity `(4.29)` in Fourier space deduced from
`isRandomCoeffPDESol`. -/
theorem isRandomCoeffPDESol_fourier_norm_and_mean {k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ} {γ : ℝ → ℝ}
    {fbar : ℝ → ℝ → ℝ} (hsol : isRandomCoeffPDESol k ν ζ θ₁ θ₂ θ₃ θ₄ γ fbar)
    (h_exp_t : ∀ (a τ : ℝ), Integrable (fun z : ℝ ↦ Real.exp (a * z) * fbar z τ)) (t : ℝ) :
    fourierRep (fun z ↦ fbar z t) 0 = (2 * π : ℂ)⁻¹ ∧
      (2 * π * I : ℂ) * deriv (fun w : ℂ ↦ fourierRep (fun z ↦ fbar z t) w) 0 =
        (γ t : ℂ) := by
  obtain ⟨h_norm, _, h_gamma, _, _, _⟩ :=
    (isRandomCoeffPDESol_def k ν ζ θ₁ θ₂ θ₃ θ₄ γ fbar).mp hsol
  refine ⟨?_, ?_⟩
  · rw [fourierRep_zero, h_norm t]; simp
  · rw [two_pi_I_mul_deriv_fourierRep_zero _ (fun a ↦ h_exp_t a t), ← h_gamma t]
/-- A normalized, mean-coupled solution of the averaged kinetic equation `(4.6)` with
`deltaPairingExact` correlator and smooth `q` satisfying `q'(0) = 0` solves `(4.15)`. -/
theorem isRandomCoeffPDESol_of_averagedEvolution {k ν ζ σ s : ℝ} {γ : ℝ → ℝ}
    {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hq1 : deriv q 0 = 0)
    {fbar : ℝ → ℝ → ℝ} (h_norm : ∀ t : ℝ, ∫ x : ℝ, fbar x t = 1)
    (h_xint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ x * fbar x t))
    (h_gamma : ∀ t : ℝ, γ t = ∫ x : ℝ, x * fbar x t)
    (ht_diff : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ : ℝ ↦ fbar x τ) t)
    (hcd : ∀ t : ℝ, ContDiff ℝ 4 (fun x : ℝ ↦ fbar x t))
    (h_eq : ∀ x t : ℝ, deriv (fun τ : ℝ ↦ fbar x τ) t =
      averagedEvolutionRHS k ν ζ σ s γ fbar
        (fun y τ ↦ deltaPairingExact σ s τ q (fun z ↦ fbar z τ) y) x t) :
    isRandomCoeffPDESol k ν ζ (theta1 σ s (iteratedDeriv 2 q 0))
      (theta2 σ s (q 0) (iteratedDeriv 2 q 0)) (theta3 σ s (q 0)) (theta4 s (q 0)) γ fbar :=
  ⟨h_norm, h_xint, h_gamma, ht_diff, hcd, fun x t ↦ by
    rw [h_eq x t, averagedEvolution_eq_randomCoeffPDE_rhs k ν ζ σ s γ hq hq1 hcd x t]⟩
/-- Polynomial `Q(ω, t)` from `(4.26)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def QPoly (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) (t : ℝ) : ℂ :=
  (k : ℂ)⁻¹ ^ 2 * (((θ₁ * k * t / 2 : ℝ) : ℂ) * ω ^ 2 +
    (-(I * (θ₁ : ℂ) / 6) - (θ₂ : ℂ) * I * (k : ℂ) * (t : ℂ) / 3) * ω ^ 3 +
    (-((θ₂ : ℂ) / 12) - ((θ₃ * k * t / 4 : ℝ) : ℂ)) * ω ^ 4 +
    (I * (θ₃ : ℂ) / 20 + (θ₄ : ℂ) * I * (k : ℂ) * (t : ℂ) / 5) * ω ^ 5 +
    ((θ₄ / 30 : ℝ) : ℂ) * ω ^ 6)
/-- Unfolding lemma for `QPoly`. -/
theorem QPoly_def (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) (t : ℝ) : QPoly θ₁ θ₂ θ₃ θ₄ k ω t =
    (k : ℂ)⁻¹ ^ 2 * (((θ₁ * k * t / 2 : ℝ) : ℂ) * ω ^ 2 +
      (-(I * (θ₁ : ℂ) / 6) - (θ₂ : ℂ) * I * (k : ℂ) * (t : ℂ) / 3) * ω ^ 3 +
      (-((θ₂ : ℂ) / 12) - ((θ₃ * k * t / 4 : ℝ) : ℂ)) * ω ^ 4 +
      (I * (θ₃ : ℂ) / 20 + (θ₄ : ℂ) * I * (k : ℂ) * (t : ℂ) / 5) * ω ^ 5 +
      ((θ₄ / 30 : ℝ) : ℂ) * ω ^ 6) := rfl
/-- Initial-time polynomial `Q₀(ω) = Q(ω, 0)` from `(4.32)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def Q0Poly (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) : ℂ := (k : ℂ)⁻¹ ^ 2 *
  (-(I * (θ₁ : ℂ) / 6) * ω ^ 3 - ((θ₂ : ℂ) / 12) * ω ^ 4 +
    (I * (θ₃ : ℂ) / 20) * ω ^ 5 + ((θ₄ / 30 : ℝ) : ℂ) * ω ^ 6)
/-- Unfolding lemma for `Q0Poly`. -/
theorem Q0Poly_def (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) : Q0Poly θ₁ θ₂ θ₃ θ₄ k ω = (k : ℂ)⁻¹ ^ 2 *
    (-(I * (θ₁ : ℂ) / 6) * ω ^ 3 - ((θ₂ : ℂ) / 12) * ω ^ 4 +
      (I * (θ₃ : ℂ) / 20) * ω ^ 5 + ((θ₄ / 30 : ℝ) : ℂ) * ω ^ 6) := rfl
/-- Characteristic exponent `G(ω, t) = Q(ω, t) + Q₀(ikt) - Q₀(ω + ikt)` from `(4.34)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def GPoly (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) (t : ℝ) : ℂ :=
  QPoly θ₁ θ₂ θ₃ θ₄ k ω t + Q0Poly θ₁ θ₂ θ₃ θ₄ k (I * (k : ℂ) * (t : ℂ)) -
    Q0Poly θ₁ θ₂ θ₃ θ₄ k (ω + I * (k : ℂ) * (t : ℂ))
/-- Unfolding lemma for `GPoly`. -/
theorem GPoly_def (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) (t : ℝ) : GPoly θ₁ θ₂ θ₃ θ₄ k ω t =
    QPoly θ₁ θ₂ θ₃ θ₄ k ω t + Q0Poly θ₁ θ₂ θ₃ θ₄ k (I * (k : ℂ) * (t : ℂ)) -
      Q0Poly θ₁ θ₂ θ₃ θ₄ k (ω + I * (k : ℂ) * (t : ℂ)) := rfl
@[simp] theorem QPoly_zero_t (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) :
    QPoly θ₁ θ₂ θ₃ θ₄ k ω 0 = Q0Poly θ₁ θ₂ θ₃ θ₄ k ω := by
  rw [QPoly_def, Q0Poly_def]; push_cast; ring
@[simp] theorem QPoly_zero_ω (θ₁ θ₂ θ₃ θ₄ k : ℝ) (t : ℝ) :
    QPoly θ₁ θ₂ θ₃ θ₄ k 0 t = 0 := by simp [QPoly_def]
@[simp] theorem Q0Poly_zero (θ₁ θ₂ θ₃ θ₄ k : ℝ) : Q0Poly θ₁ θ₂ θ₃ θ₄ k 0 = 0 := by
  simp [Q0Poly_def]
@[simp] theorem GPoly_zero_ω (θ₁ θ₂ θ₃ θ₄ k : ℝ) (t : ℝ) :
    GPoly θ₁ θ₂ θ₃ θ₄ k 0 t = 0 := by simp [GPoly_def]
@[simp] theorem GPoly_zero_t (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) :
    GPoly θ₁ θ₂ θ₃ θ₄ k ω 0 = 0 := by simp [GPoly_def]
/-- Simplified quartic-in-`ω` form of `GPoly` after canceling `(k : ℂ)⁻¹ ^ 2` when `k ≠ 0`. -/
theorem GPoly_eq_simplified (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0) (ω : ℂ) (t : ℝ) :
    GPoly θ₁ θ₂ θ₃ θ₄ k ω t =
      -I * ω * (((θ₁ / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 + ((θ₂ * k / 3 : ℝ) : ℂ) * (t : ℂ) ^ 3 +
          ((θ₃ * k ^ 2 / 4 : ℝ) : ℂ) * (t : ℂ) ^ 4 + ((θ₄ * k ^ 3 / 5 : ℝ) : ℂ) * (t : ℂ) ^ 5) -
        (ω ^ 2 / 2) * ((θ₂ : ℂ) * (t : ℂ) ^ 2 + ((θ₃ * k : ℝ) : ℂ) * (t : ℂ) ^ 3 +
          ((θ₄ * k ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 4) +
        I * ω ^ 3 * (((θ₃ / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
          ((2 * θ₄ * k / 3 : ℝ) : ℂ) * (t : ℂ) ^ 3) +
        (ω ^ 4 / 2) * ((θ₄ : ℂ) * (t : ℂ) ^ 2) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [GPoly_def, QPoly_def, Q0Poly_def, Q0Poly_def]
  push_cast; field_simp [hkC]; ring_nf; simp only [i_pows]; ring
private theorem hasDerivAt_QPoly_t (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ QPoly θ₁ θ₂ θ₃ θ₄ k ω τ) ((k : ℂ)⁻¹ ^ 2 *
      ((θ₁ * k / 2 : ℂ) * ω ^ 2 - (θ₂ * I * k / 3 : ℂ) * ω ^ 3 -
        (θ₃ * k / 4 : ℂ) * ω ^ 4 + (θ₄ * I * k / 5 : ℂ) * ω ^ 5)) t := by
  let c : ℂ := (θ₁ * k / 2 : ℂ) * ω ^ 2 - (θ₂ * I * k / 3 : ℂ) * ω ^ 3 -
    (θ₃ * k / 4 : ℂ) * ω ^ 4 + (θ₄ * I * k / 5 : ℂ) * ω ^ 5
  convert (((hasDerivAt_id' t).ofReal_comp.const_mul c).add_const (-(I * (θ₁ : ℂ) / 6) * ω ^ 3 -
    ((θ₂ : ℂ) / 12) * ω ^ 4 + (I * (θ₃ : ℂ) / 20) * ω ^ 5 + ((θ₄ : ℂ) / 30) * ω ^ 6)).const_mul
    ((k : ℂ)⁻¹ ^ 2) using 1 <;> [ext τ; (dsimp [c]; ring)]
  rw [QPoly_def]; dsimp [c]; push_cast; ring
private theorem hasDerivAt_QPoly_ω (θ₁ θ₂ θ₃ θ₄ k : ℝ) (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ QPoly θ₁ θ₂ θ₃ θ₄ k w t)
      ((k : ℂ)⁻¹ ^ 2 * (2 * ((θ₁ * k * t / 2 : ℝ) : ℂ) * ω +
        3 * (-(I * (θ₁ : ℂ) / 6) - (θ₂ : ℂ) * I * (k : ℂ) * (t : ℂ) / 3) * ω ^ 2 +
        4 * (-((θ₂ : ℂ) / 12) - ((θ₃ * k * t / 4 : ℝ) : ℂ)) * ω ^ 3 +
        5 * (I * (θ₃ : ℂ) / 20 + (θ₄ : ℂ) * I * (k : ℂ) * (t : ℂ) / 5) * ω ^ 4 +
        6 * ((θ₄ / 30 : ℝ) : ℂ) * ω ^ 5)) ω := by
  convert ((((((hasDerivAt_pow 2 ω).const_mul ((θ₁ * k * t / 2 : ℝ) : ℂ)).fun_add
    ((hasDerivAt_pow 3 ω).const_mul (-(I * (θ₁ : ℂ) / 6) - (θ₂ : ℂ) * I * k * t / 3))).fun_add
    ((hasDerivAt_pow 4 ω).const_mul (-((θ₂ : ℂ) / 12) - ((θ₃ * k * t / 4 : ℝ) : ℂ)))).fun_add
    ((hasDerivAt_pow 5 ω).const_mul (I * (θ₃ : ℂ) / 20 + (θ₄ : ℂ) * I * k * t / 5))).fun_add
    ((hasDerivAt_pow 6 ω).const_mul ((θ₄ / 30 : ℝ) : ℂ))).const_mul ((k : ℂ)⁻¹ ^ 2) using 1 <;>
    [ext w; (simp only [Nat.cast_ofNat]; ring)]
  rw [QPoly_def]
/-- Characteristic PDE identity for `QPoly`: `∂_t Q - i k ∂_ω Q = -t Ω(ω)`. -/
theorem QPoly_characteristic_pde (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0) (ω : ℂ) (t : ℝ) :
    deriv (fun τ : ℝ ↦ QPoly θ₁ θ₂ θ₃ θ₄ k ω τ) t -
        I * (k : ℂ) * deriv (fun w : ℂ ↦ QPoly θ₁ θ₂ θ₃ θ₄ k w t) ω =
      -(t : ℂ) * Omega θ₁ θ₂ θ₃ θ₄ ω := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [(hasDerivAt_QPoly_t θ₁ θ₂ θ₃ θ₄ k ω t).deriv, (hasDerivAt_QPoly_ω θ₁ θ₂ θ₃ θ₄ k ω t).deriv,
    Omega_def]; push_cast; field_simp [hkC]; ring_nf; simp only [Complex.I_sq]; ring
/-- Characteristic solution `u(ω, t) = p(ω + ikt) exp(Q(ω, t))` from `(4.27)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def randomCoeffUSol (θ₁ θ₂ θ₃ θ₄ k : ℝ) (p : ℂ → ℂ) (ω : ℂ) (t : ℝ) : ℂ :=
  p (ω + I * (k : ℂ) * (t : ℂ)) * Complex.exp (QPoly θ₁ θ₂ θ₃ θ₄ k ω t)
/-- Unfolding lemma for `randomCoeffUSol`. -/
theorem randomCoeffUSol_def (θ₁ θ₂ θ₃ θ₄ k : ℝ) (p : ℂ → ℂ) (ω : ℂ) (t : ℝ) :
    randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p ω t =
      p (ω + I * (k : ℂ) * (t : ℂ)) * Complex.exp (QPoly θ₁ θ₂ θ₃ θ₄ k ω t) := rfl
private theorem hasDerivAt_randomCoeffUSol_t (θ₁ θ₂ θ₃ θ₄ k : ℝ) {p : ℂ → ℂ} {ω : ℂ} {t : ℝ}
    (hp : DifferentiableAt ℂ p (ω + I * (k : ℂ) * (t : ℂ))) :
    HasDerivAt (fun τ : ℝ ↦ randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p ω τ)
      ((I * (k : ℂ) * deriv p (ω + I * (k : ℂ) * (t : ℂ)) +
          p (ω + I * (k : ℂ) * (t : ℂ)) * deriv (fun τ ↦ QPoly θ₁ θ₂ θ₃ θ₄ k ω τ) t) *
        Complex.exp (QPoly θ₁ θ₂ θ₃ θ₄ k ω t)) t := by
  have hp_t : HasDerivAt (fun τ : ℝ ↦ p (ω + I * (k : ℂ) * (τ : ℂ)))
      (I * (k : ℂ) * deriv p (ω + I * (k : ℂ) * (t : ℂ))) t :=
    (hp.hasDerivAt.scomp t ((((hasDerivAt_id' t).ofReal_comp.const_mul
      (I * (k : ℂ))).const_add ω).congr_deriv (mul_one _))).congr_deriv (smul_eq_mul _ _)
  have hq := (hasDerivAt_QPoly_t θ₁ θ₂ θ₃ θ₄ k ω t).differentiableAt.hasDerivAt.cexp
  simp_rw [randomCoeffUSol_def]; exact (hp_t.fun_mul hq).congr_deriv (by ring)
private theorem hasDerivAt_randomCoeffUSol_ω (θ₁ θ₂ θ₃ θ₄ k : ℝ) {p : ℂ → ℂ} {ω : ℂ} {t : ℝ}
    (hp : DifferentiableAt ℂ p (ω + I * (k : ℂ) * (t : ℂ))) :
    HasDerivAt (fun w : ℂ ↦ randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p w t)
      ((deriv p (ω + I * (k : ℂ) * (t : ℂ)) +
          p (ω + I * (k : ℂ) * (t : ℂ)) * deriv (fun w ↦ QPoly θ₁ θ₂ θ₃ θ₄ k w t) ω) *
        Complex.exp (QPoly θ₁ θ₂ θ₃ θ₄ k ω t)) ω := by
  have hp_w : HasDerivAt (fun w : ℂ ↦ p (w + I * (k : ℂ) * (t : ℂ)))
      (deriv p (ω + I * (k : ℂ) * (t : ℂ))) ω :=
    (hp.hasDerivAt.comp ω ((hasDerivAt_id' ω).add_const _)).congr_deriv (mul_one _)
  have hq := (hasDerivAt_QPoly_ω θ₁ θ₂ θ₃ θ₄ k ω t).differentiableAt.hasDerivAt.cexp
  simp_rw [randomCoeffUSol_def]; exact (hp_w.fun_mul hq).congr_deriv (by ring)
/-- Equation `(4.20)`: `randomCoeffUSol` solves `∂_t u = i k ∂_ω u - t Ω(ω) u`. -/
theorem randomCoeffUSol_solves_transport_pde (θ₁ θ₂ θ₃ θ₄ : ℝ) {k : ℝ} (hk : k ≠ 0) {p : ℂ → ℂ}
    {ω : ℂ} {t : ℝ} (hp : DifferentiableAt ℂ p (ω + I * (k : ℂ) * (t : ℂ))) :
    deriv (fun τ : ℝ ↦ randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p ω τ) t =
      I * (k : ℂ) * deriv (fun w : ℂ ↦ randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p w t) ω -
        (t : ℂ) * Omega θ₁ θ₂ θ₃ θ₄ ω * randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p ω t := by
  rw [(hasDerivAt_randomCoeffUSol_t θ₁ θ₂ θ₃ θ₄ k hp).deriv,
    (hasDerivAt_randomCoeffUSol_ω θ₁ θ₂ θ₃ θ₄ k hp).deriv, randomCoeffUSol_def]
  linear_combination (p (ω + I * (k : ℂ) * (t : ℂ)) *
    Complex.exp (QPoly θ₁ θ₂ θ₃ θ₄ k ω t)) * QPoly_characteristic_pde θ₁ θ₂ θ₃ θ₄ hk ω t
/-- Exact Fourier-space solution `F(ω, t)` from `(4.35)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def randomCoeffFourierSol (f₀ : ℝ → ℝ) (k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ)
    (ω : ℂ) (t : ℝ) : ℂ :=
  (fourierRep f₀ (ω + I * (k : ℂ) * (t : ℂ)) /
      (2 * π * fourierRep f₀ (I * (k : ℂ) * (t : ℂ)))) *
    Complex.exp (-I * ω * ((ν : ℂ) * (t : ℂ) + (ζ : ℂ) * (k : ℂ) * (t : ℂ) ^ 2) -
      (ζ : ℂ) * ω ^ 2 * (t : ℂ) + GPoly θ₁ θ₂ θ₃ θ₄ k ω t)
/-- Unfolding lemma for `randomCoeffFourierSol`. -/
theorem randomCoeffFourierSol_def (f₀ : ℝ → ℝ) (k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ) (ω : ℂ) (t : ℝ) :
    randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t =
      (fourierRep f₀ (ω + I * (k : ℂ) * (t : ℂ)) /
          (2 * π * fourierRep f₀ (I * (k : ℂ) * (t : ℂ)))) *
        Complex.exp (-I * ω * ((ν : ℂ) * (t : ℂ) + (ζ : ℂ) * (k : ℂ) * (t : ℂ) ^ 2) -
          (ζ : ℂ) * ω ^ 2 * (t : ℂ) + GPoly θ₁ θ₂ θ₃ θ₄ k ω t) := rfl
/-- Nonvanishing and first/second tilted moments via `fourierRep f₀ (I * s)` and its derivatives. -/
theorem fourierRep_I_mul_moments (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (s : ℝ)
    (hZ : ∫ z : ℝ, Real.exp (s * z) * f₀ z ≠ 0) : fourierRep f₀ (I * (s : ℂ)) ≠ 0 ∧
    I * deriv (fourierRep f₀) (I * (s : ℂ)) / fourierRep f₀ (I * (s : ℂ)) =
      (tiltedMoment f₀ 1 s : ℂ) ∧
    -(iteratedDeriv 2 (fourierRep f₀) (I * (s : ℂ))) / fourierRep f₀ (I * (s : ℂ)) =
      (tiltedMoment f₀ 2 s : ℂ) := by
  have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hF : fourierRep f₀ (I * (s : ℂ)) ≠ 0 := right_ne_zero_of_mul <| by
    rw [two_pi_mul_fourierRep_I_mul]; exact Complex.ofReal_ne_zero.mpr hZ
  refine ⟨hF, ?_, ?_⟩
  · rw [tiltedMoment_def, Complex.ofReal_div]; simp_rw [pow_one]
    rw [← I_mul_deriv_fourierRep_I_mul f₀ hf_exp s, ← two_pi_mul_fourierRep_I_mul f₀ s]
    field_simp [h2pi, hF]
  · rw [tiltedMoment_def, Complex.ofReal_div,
      ← neg_two_pi_mul_second_deriv_fourierRep_I_mul f₀ hf_exp s,
      ← two_pi_mul_fourierRep_I_mul f₀ s]; field_simp [h2pi, hF]
/-- Normalization `(4.4)`: `randomCoeffFourierSol ... 0 t = (2π)⁻¹`. -/
@[simp] theorem randomCoeffFourierSol_zero (f₀ : ℝ → ℝ) (k ν ζ θ₁ θ₂ θ₃ θ₄ t : ℝ)
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ 0 t = (2 * π : ℂ)⁻¹ := by
  have hF : fourierRep f₀ (I * (k : ℂ) * (t : ℂ)) ≠ 0 := right_ne_zero_of_mul <| by
    rw [show I * (k : ℂ) * (t : ℂ) = I * ((k * t : ℝ) : ℂ) by push_cast; ring,
      two_pi_mul_fourierRep_I_mul]; exact Complex.ofReal_ne_zero.mpr hZ
  rw [randomCoeffFourierSol_def]; simp; field_simp [hF, Real.pi_ne_zero]
/-- Initial condition at `t = 0`: `randomCoeffFourierSol ... ω 0 = fourierRep f₀ ω`. -/
@[simp] theorem randomCoeffFourierSol_t_zero (f₀ : ℝ → ℝ) (k ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ)
    (hf1 : ∫ z : ℝ, f₀ z = 1) (ω : ℂ) :
    randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω 0 = fourierRep f₀ ω := by
  rw [randomCoeffFourierSol_def]; simp [hf1]; field_simp [Real.pi_ne_zero]
/-- Exact solution `(4.35)` expressed in the `(4.28)`–`(4.33)` `randomCoeffUSol` factorization. -/
theorem randomCoeffFourierSol_eq_randomCoeffUSol_form (f₀ : ℝ → ℝ) {k : ℝ} (hk : k ≠ 0)
    (ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ) (ω : ℂ) (t : ℝ) :
    let p : ℂ → ℂ := fun y ↦ fourierRep f₀ y *
      Complex.exp (-(ν : ℂ) / (2 * (k : ℂ)) * y ^ 2 +
        (I * (ζ : ℂ) / (3 * (k : ℂ))) * y ^ 3 - Q0Poly θ₁ θ₂ θ₃ θ₄ k y)
    randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t =
      (2 * π * p (I * (k : ℂ) * (t : ℂ)))⁻¹ * randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p ω t *
        Complex.exp ((ν : ℂ) / (2 * (k : ℂ)) * ω ^ 2 -
          (I * (ζ : ℂ) / (3 * (k : ℂ))) * ω ^ 3) := by
  intro p; have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [randomCoeffFourierSol_def, randomCoeffUSol_def]; dsimp [p]
  let ikt : ℂ := I * (k : ℂ) * (t : ℂ)
  rw [← show Complex.exp (-(ν : ℂ) / (2 * k) * (ω + ikt) ^ 2 + (I * ζ / (3 * k)) * (ω + ikt) ^ 3
      - Q0Poly θ₁ θ₂ θ₃ θ₄ k (ω + ikt)) * Complex.exp (QPoly θ₁ θ₂ θ₃ θ₄ k ω t) * Complex.exp
      ((ν : ℂ) / (2 * k) * ω ^ 2 - (I * ζ / (3 * k)) * ω ^ 3) * (Complex.exp (-(ν : ℂ) / (2 * k)
      * ikt ^ 2 + (I * ζ / (3 * k)) * ikt ^ 3 - Q0Poly θ₁ θ₂ θ₃ θ₄ k ikt))⁻¹ = Complex.exp
      (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t + GPoly θ₁ θ₂ θ₃ θ₄ k ω t) from by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, GPoly_def]
    congr 1; dsimp [ikt]; field_simp [hkC]; ring_nf; simp only [i_pows]; ring,
    div_eq_mul_inv, mul_inv, mul_inv]; ring
/-- Exact Fourier-space PDE `(4.17)` verified for `randomCoeffFourierSol` `(4.35)`. -/
theorem randomCoeffFourierSol_solves_pde (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {k : ℝ} (hk : k ≠ 0) (ν ζ θ₁ θ₂ θ₃ θ₄ : ℝ) (ω : ℂ) {t : ℝ}
    (hZ : ∫ z : ℝ, Real.exp (k * t * z) * f₀ z ≠ 0) :
    let γt := tiltedMoment f₀ 1 (k * t) + ν * t + (ζ * k + θ₁ / 2) * t ^ 2 +
      (θ₂ * k / 3) * t ^ 3 + (θ₃ * k ^ 2 / 4) * t ^ 4 + (θ₄ * k ^ 3 / 5) * t ^ 5
    HasDerivAt (fun τ : ℝ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω τ)
      (I * (k : ℂ) * deriv (fun w : ℂ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ w t) ω -
        ((k * γt : ℝ) + I * (ν : ℂ) * ω + (ζ : ℂ) * ω ^ 2 +
          (t : ℂ) * Omega θ₁ θ₂ θ₃ θ₄ ω) * randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t) t ∧
    DifferentiableAt ℂ (fun w : ℂ ↦ randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ w t) ω := by
  intro γt; have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  let F := randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄; let ikt : ℂ := I * (k : ℂ) * (t : ℂ)
  let E₀ : ℂ → ℂ := fun y ↦ -(ν : ℂ) / (2 * (k : ℂ)) * y ^ 2 +
    (I * (ζ : ℂ) / (3 * (k : ℂ))) * y ^ 3 - Q0Poly θ₁ θ₂ θ₃ θ₄ k y
  let p y := fourierRep f₀ y * Complex.exp (E₀ y); let u := randomCoeffUSol θ₁ θ₂ θ₃ θ₄ k p
  let A : ℂ → ℂ := fun w ↦
    Complex.exp ((ν : ℂ) / (2 * (k : ℂ)) * w ^ 2 - (I * (ζ : ℂ) / (3 * (k : ℂ))) * w ^ 3)
  let D : ℝ → ℂ := fun τ ↦ 2 * π * p (I * (k : ℂ) * (τ : ℂ))
  have hE₀_diff y : HasDerivAt E₀ (-(ν : ℂ) / (k : ℂ) * y + (I * (ζ : ℂ) / (k : ℂ)) * y ^ 2 -
      (k : ℂ)⁻¹ ^ 2 * (-(I * (θ₁ : ℂ) / 2) * y ^ 2 - ((θ₂ : ℂ) / 3) * y ^ 3 +
        (I * (θ₃ : ℂ) / 4) * y ^ 4 + ((θ₄ : ℂ) / 5) * y ^ 5)) y := by
    convert (((hasDerivAt_pow 2 y).const_mul (-(ν : ℂ) / (2 * k))).fun_add
      ((hasDerivAt_pow 3 y).const_mul (I * ζ / (3 * k)))).fun_sub ((show Q0Poly θ₁ θ₂ θ₃ θ₄ k =
      fun w ↦ QPoly θ₁ θ₂ θ₃ θ₄ k w 0 from funext fun w ↦ (QPoly_zero_t θ₁ θ₂ θ₃ θ₄ k w).symm) ▸
      hasDerivAt_QPoly_ω θ₁ θ₂ θ₃ θ₄ k y 0) using 1
    simp only [Nat.cast_ofNat]; push_cast; field_simp [hkC]; ring
  have hp_diff y : DifferentiableAt ℂ p y :=
    (hasDerivAt_fourierRep f₀ hf_exp y).differentiableAt.mul (hE₀_diff y).cexp.differentiableAt
  have hikt : ikt = I * ((k * t : ℝ) : ℂ) := by dsimp [ikt]; push_cast; ring
  obtain ⟨hF_ne', h_m1, _⟩ := fourierRep_I_mul_moments f₀ hf_exp (k * t) hZ
  obtain ⟨hF_ne, h2pi⟩ : fourierRep f₀ ikt ≠ 0 ∧ (2 * π : ℂ) ≠ 0 :=
    ⟨by rwa [hikt], by simp [Real.pi_ne_zero]⟩
  have hD_ne : D t ≠ 0 := mul_ne_zero h2pi (mul_ne_zero hF_ne (exp_ne_zero _))
  have hD_ratio : I * (k : ℂ) * (2 * π * deriv p ikt) / D t = ((k * γt : ℝ) : ℂ) := by
    have hE₀_kt := hE₀_diff ikt; have hF_kt := hasDerivAt_fourierRep f₀ hf_exp ikt
    have hE_val : I * deriv E₀ ikt = ((ν * t + (ζ * k + θ₁ / 2) * t ^ 2 + (θ₂ * k / 3) * t ^ 3 +
        (θ₃ * k ^ 2 / 4) * t ^ 4 + (θ₄ * k ^ 3 / 5) * t ^ 5 : ℝ) : ℂ) := by
      rw [hE₀_kt.deriv]; dsimp [ikt]; push_cast; field_simp [hkC]
      ring_nf; simp only [i_pows]; ring
    dsimp [D, p]; rw [(hF_kt.fun_mul hE₀_kt.cexp).deriv, ← hE₀_kt.deriv, ← hF_kt.deriv,
      show I * k * (2 * π * (deriv (fourierRep f₀) ikt * Complex.exp (E₀ ikt) + fourierRep f₀ ikt
        * (Complex.exp (E₀ ikt) * deriv E₀ ikt))) / (2 * π * (fourierRep f₀ ikt *
        Complex.exp (E₀ ikt))) = k * (I * deriv (fourierRep f₀) ikt / fourierRep f₀ ikt +
        I * deriv E₀ ikt) by field_simp [h2pi, hF_ne, Complex.exp_ne_zero _], hE_val, hikt, h_m1]
    dsimp [γt]; push_cast; ring
  have hD_d : HasDerivAt D (I * k * (2 * π * deriv p ikt)) t :=
    ((((((hp_diff ikt).hasDerivAt.scomp t (((hasDerivAt_id' t).ofReal_comp.const_mul
      (I * (k : ℂ))).congr_deriv (mul_one _))).congr_deriv (smul_eq_mul _ _)).const_mul
      (2 * π : ℂ))).congr_deriv (by ring))
  have hDinv_d : HasDerivAt (fun τ : ℝ ↦ (D τ)⁻¹) (-((k * γt : ℝ) : ℂ) * (D t)⁻¹) t :=
    (hD_d.inv hD_ne).congr_deriv (by rw [← hD_ratio]; field_simp [hD_ne])
  have hA_d : HasDerivAt A (((ν : ℂ) / k * ω - (I * ζ / k) * ω ^ 2) * A ω) ω := by
    convert (((hasDerivAt_pow 2 ω).const_mul ((ν : ℂ) / (2 * k))).fun_sub
      ((hasDerivAt_pow 3 ω).const_mul (I * ζ / (3 * k)))).cexp using 1
    simp only [Nat.cast_ofNat]; dsimp [A]; field_simp [hkC]
  have hF_w : HasDerivAt (fun w : ℂ ↦ F w t) ((D t)⁻¹ * (deriv (fun w : ℂ ↦ u w t) ω * A ω +
      u ω t * (((ν : ℂ) / k * ω - (I * ζ / k) * ω ^ 2) * A ω))) ω := by
    rw [show (fun w ↦ F w t) = fun w ↦ (D t)⁻¹ * (u w t * A w) from funext fun w ↦ by
      dsimp [F]; rw [randomCoeffFourierSol_eq_randomCoeffUSol_form f₀ hk ν ζ θ₁ θ₂ θ₃ θ₄ w t,
        mul_assoc]]
    exact ((hasDerivAt_randomCoeffUSol_ω θ₁ θ₂ θ₃ θ₄ k
      (hp_diff (ω + ikt))).differentiableAt.hasDerivAt.fun_mul hA_d).const_mul (D t)⁻¹
  refine ⟨?_, hF_w.differentiableAt⟩
  rw [show (fun τ ↦ F ω τ) = fun τ ↦ (D τ)⁻¹ * u ω τ * A ω from funext fun τ ↦
    randomCoeffFourierSol_eq_randomCoeffUSol_form f₀ hk ν ζ θ₁ θ₂ θ₃ θ₄ ω τ]
  convert (hDinv_d.fun_mul (hasDerivAt_randomCoeffUSol_t θ₁ θ₂ θ₃ θ₄ k
    (hp_diff (ω + ikt))).differentiableAt.hasDerivAt).mul_const (A ω) using 1
  rw [hF_w.deriv, randomCoeffUSol_solves_transport_pde θ₁ θ₂ θ₃ θ₄ hk (hp_diff (ω + ikt)),
    show randomCoeffFourierSol f₀ k ν ζ θ₁ θ₂ θ₃ θ₄ ω t = (D t)⁻¹ * u ω t * A ω from
      randomCoeffFourierSol_eq_randomCoeffUSol_form f₀ hk ν ζ θ₁ θ₂ θ₃ θ₄ ω t]
  push_cast; field_simp [hkC]; ring_nf; simp only [i_pows]; ring
/-- Physical-space Gaussian non-vacuity solution of `(4.15)` for `ζ = 0`, `θ = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianPhysicalSol (α X k ν x t : ℝ) : ℝ :=
  gaussianDensity α (X + (k / (2 * α ^ 2) + ν) * t) x
/-- Unfolding lemma for `gaussianPhysicalSol`. -/
theorem gaussianPhysicalSol_def (α X k ν x t : ℝ) : gaussianPhysicalSol α X k ν x t =
    gaussianDensity α (X + (k / (2 * α ^ 2) + ν) * t) x := rfl
private theorem hasDerivAt_gaussianPhysicalSol_t (α X k ν x t : ℝ) :
    let μ : ℝ → ℝ := fun τ ↦ X + (k / (2 * α ^ 2) + ν) * τ
    HasDerivAt (fun τ ↦ gaussianPhysicalSol α X k ν x τ)
      (2 * α ^ 2 * (x - μ t) * (k / (2 * α ^ 2) + ν) * gaussianPhysicalSol α X k ν x t) t := by
  intro μ; have hμ := ((hasDerivAt_id' t).const_mul (k / (2 * α ^ 2) + ν)).const_add X
  simp_rw [gaussianPhysicalSol_def, gaussianDensity_def]
  exact ((((hμ.const_sub x).pow 2).const_mul (-α ^ 2)).exp.const_mul (α / √π)).congr_deriv
    (by dsimp [μ]; simp only [pow_one, mul_one]; ring)
/-- `gaussianPhysicalSol` satisfies `isRandomCoeffPDESol` (including `(4.4)` normalization and
`(4.5)` mean coupling) for `0 < α`. -/
theorem gaussianPhysicalSol_isRandomCoeffPDESol {α : ℝ} (hα : 0 < α) (X k ν : ℝ) :
    isRandomCoeffPDESol k ν 0 0 0 0 0 (fun t ↦ X + (k / (2 * α ^ 2) + ν) * t)
      (gaussianPhysicalSol α X k ν) := by
  let μ : ℝ → ℝ := fun t ↦ X + (k / (2 * α ^ 2) + ν) * t
  have h_eq t : (fun x ↦ gaussianPhysicalSol α X k ν x t) = fun x ↦
      (α / √π) * Real.exp (-α ^ 2 * (x - μ t) ^ 2) :=
    funext fun x ↦ by rw [gaussianPhysicalSol_def, gaussianDensity_def]
  have h_x_d x t : HasDerivAt (fun y ↦ gaussianPhysicalSol α X k ν y t)
      (-2 * α ^ 2 * (x - μ t) * gaussianPhysicalSol α X k ν x t) x := by
    rw [h_eq t]; refine (((((hasDerivAt_id' x).sub_const (μ t)).pow 2).const_mul
      (-α ^ 2)).exp.const_mul (α / √π)).congr_deriv ?_
    rw [gaussianPhysicalSol_def, gaussianDensity_def]; dsimp [μ]
    simp only [pow_one, mul_one]; ring
  have h_norm t : ∫ x : ℝ, gaussianPhysicalSol α X k ν x t = 1 := by
    simp only [gaussianPhysicalSol_def]; exact integral_gaussianDensity hα (μ t)
  have h_xint t : Integrable (fun x : ℝ ↦ x * gaussianPhysicalSol α X k ν x t) := by
    simpa only [gaussianPhysicalSol_def, pow_one, zero_mul, Real.exp_zero, mul_one] using
      integrable_pow_mul_exp_mul (gaussianDensity α (μ t))
        (integrable_exp_mul_gaussianDensity hα (μ t)) 1 0
  have h_gamma t : μ t = ∫ x : ℝ, x * gaussianPhysicalSol α X k ν x t := by
    have hm := tiltedMoment_one_gaussianDensity hα (μ t) 0
    rw [tiltedMoment_def] at hm
    simp only [pow_one, zero_mul, Real.exp_zero, mul_one, one_mul, zero_div, add_zero,
      integral_gaussianDensity hα (μ t), div_one] at hm
    simpa only [gaussianPhysicalSol_def] using hm.symm
  refine ⟨h_norm, h_xint, h_gamma,
    fun x t ↦ (hasDerivAt_gaussianPhysicalSol_t α X k ν x t).differentiableAt, fun t ↦ by
      rw [h_eq t]; exact contDiff_const.mul ((contDiff_const.mul
        ((contDiff_id.sub contDiff_const).pow 2)).exp), fun x t ↦ ?_⟩
  rw [(hasDerivAt_gaussianPhysicalSol_t α X k ν x t).deriv, (h_x_d x t).deriv]
  simp only [zero_mul, sub_zero, zero_add]; dsimp [μ]; field_simp [hα.ne']; ring
private theorem integrable_exp_mul_iteratedDeriv_gaussian {α : ℝ} (hα : 0 < α) (c₀ a : ℝ)
    (m : ℕ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z) * iteratedDeriv m (gaussianDensity α c₀) z) := by
  let E : ℝ → ℝ := fun y ↦ Real.exp (-α ^ 2 * (y - c₀) ^ 2)
  let P (L : List (ℝ × ℕ)) (y : ℝ) : ℝ := (L.map fun p ↦ p.1 * y ^ p.2).sum
  have hE z : HasDerivAt E ((2 * α ^ 2 * c₀ - 2 * α ^ 2 * z) * E z) z :=
    ((((hasDerivAt_id' z).sub_const c₀).pow 2).const_mul (-α ^ 2)).exp.congr_deriv
      (by dsimp [E]; simp only [pow_one, mul_one]; ring)
  have hP (L : List (ℝ × ℕ)) (z : ℝ) : DifferentiableAt ℝ (P L) z := by
    induction L with | nil => simp [P] | cons q _ ih =>
      exact ((differentiableAt_id.pow q.2).const_mul q.1).fun_add ih
  have h_step (L : List (ℝ × ℕ)) :
      ∃ L₁ : List (ℝ × ℕ), ∀ z : ℝ, deriv (fun y : ℝ ↦ P L y * E y) z = P L₁ z * E z := by
    induction L with | nil => exact ⟨[], fun z ↦ by simp [P]⟩ | cons p rest ihL =>
      obtain ⟨L₁, hL₁⟩ := ihL
      refine ⟨(p.1 * p.2, p.2 - 1) :: (2 * α ^ 2 * c₀ * p.1, p.2) ::
        (-2 * α ^ 2 * p.1, p.2 + 1) :: L₁, fun z ↦ ?_⟩
      have h_term : HasDerivAt (fun y : ℝ ↦ p.1 * y ^ p.2 * E y) ((p.1 * p.2 * z ^ (p.2 - 1) +
          2 * α ^ 2 * c₀ * p.1 * z ^ p.2 + (-2 * α ^ 2 * p.1) * z ^ (p.2 + 1)) * E z) z := by
        convert ((hasDerivAt_pow p.2 z).const_mul p.1).fun_mul (hE z) using 1; rw [pow_succ]; ring
      rw [show (fun y ↦ P (p :: rest) y * E y) = fun y ↦ p.1 * y ^ p.2 * E y + P rest y * E y
          from funext fun y ↦ by simp [P, add_mul],
        (h_term.fun_add ((hP rest z).fun_mul (hE z).differentiableAt).hasDerivAt).deriv, hL₁ z]
      simp only [P, List.map_cons, List.sum_cons]; ring
  have h_all : ∀ (k : ℕ) (L : List (ℝ × ℕ)), ∃ L', ∀ z : ℝ,
      iteratedDeriv k (fun y : ℝ ↦ P L y * E y) z = P L' z * E z := by
    intro k; induction k with | zero => exact fun L ↦ ⟨L, fun z ↦ by simp⟩ | succ k ih =>
      exact fun L ↦ let ⟨L₁, hL₁⟩ := h_step L; let ⟨L', hL'⟩ := ih L₁
        ⟨L', fun z ↦ by rw [iteratedDeriv_succ', funext hL₁, hL' z]⟩
  obtain ⟨L', hL'⟩ := h_all m [(α / √π, 0)]
  have hc : (α / √π) ≠ 0 := (by positivity : 0 < α / √π).ne'
  rw [show (fun z ↦ Real.exp (a * z) * iteratedDeriv m (gaussianDensity α c₀) z) =
      fun z ↦ Real.exp (a * z) * (P L' z * E z) from funext fun z ↦ by
    rw [show gaussianDensity α c₀ = fun y ↦ P [(α / √π, 0)] y * E y from funext fun y ↦ by
      simp [P, E, gaussianDensity_def], hL' z]]
  clear hL' h_all h_step hP hE
  induction L' with | nil => simp [P] | cons p rest ih =>
    simp only [P, List.map_cons, List.sum_cons, add_mul, mul_add]
    exact ((((integrable_pow_mul_exp_mul (gaussianDensity α c₀)
      (integrable_exp_mul_gaussianDensity hα c₀) p.2 a).div_const (α / √π)).const_mul
      p.1).congr (.of_forall fun z ↦ by
        dsimp [E]; rw [gaussianDensity_def]; field_simp [hc])).fun_add ih
/-- Non-vacuity witness for `isRandomCoeffPDESol_implies_fourierPDE`: `gaussianPhysicalSol`
inhabits all exponential-moment and dominated-time-derivative hypotheses. -/
theorem gaussianPhysicalSol_nonvacuity {α : ℝ} (hα : 0 < α) (X k ν t : ℝ) :
    (∀ (a τ : ℝ), Integrable (fun z : ℝ ↦ Real.exp (a * z) * gaussianPhysicalSol α X k ν z τ)) ∧
    (∀ (a : ℝ) (m : ℕ), m ≤ 4 → Integrable (fun z : ℝ ↦
      Real.exp (a * z) * iteratedDeriv m (fun y ↦ gaussianPhysicalSol α X k ν y t) z)) ∧
    (∀ a : ℝ, ∃ δ > 0, ∃ B : ℝ → ℝ, Integrable B ∧
      ∀ z : ℝ, ∀ τ ∈ Metric.ball t δ,
        Real.exp (a * z) * |deriv (fun s ↦ gaussianPhysicalSol α X k ν z s) τ| ≤ B z) := by
  let G := gaussianDensity α; let μ : ℝ → ℝ := fun τ ↦ X + (k / (2 * α ^ 2) + ν) * τ
  refine ⟨fun a τ ↦ integrable_exp_mul_gaussianDensity hα (μ τ) a, fun a m _ ↦ by
    simpa only [gaussianPhysicalSol_def] using
      integrable_exp_mul_iteratedDeriv_gaussian hα (μ t) a m, fun a ↦ ?_⟩
  let M := |X| + |k / (2 * α ^ 2) + ν| * (|t| + 1); let g0 := G 0
  let C₀ := |2 * α ^ 2 * (k / (2 * α ^ 2) + ν)|; let b1 := a + 2 * α ^ 2 * M
  let b2 := a - 2 * α ^ 2 * M
  have hi m b : Integrable (fun z ↦ |z| ^ m * Real.exp (b * z) * g0 z) :=
    (integrable_abs_pow_mul_exp_mul_abs (G 0) (integrable_exp_mul_gaussianDensity hα 0) m
      b).congr (.of_forall fun z ↦ by dsimp; rw [abs_of_nonneg (gaussianDensity_nonneg hα.le 0 z)])
  refine ⟨1, one_pos, fun z ↦ C₀ * ((|z| * Real.exp (b1 * z) * g0 z + |z| * Real.exp (b2 * z) *
      g0 z) + M * (Real.exp (b1 * z) * g0 z + Real.exp (b2 * z) * g0 z)), by
    simpa only [pow_one, pow_zero, one_mul] using (((hi 1 b1).fun_add (hi 1 b2)).fun_add
      (((hi 0 b1).fun_add (hi 0 b2)).const_mul M)).const_mul C₀, fun z τ hτ ↦ ?_⟩
  have hμ_b : |μ τ| ≤ M := (abs_add_le _ _).trans <| by
    rw [abs_mul]; dsimp [M]; gcongr
    linarith [abs_sub_abs_le_abs_sub τ t, Real.dist_eq τ t ▸ Metric.mem_ball.mp hτ]
  have hle b (hb : a * z + 2 * α ^ 2 * M * |z| ≤ b * z) :
      Real.exp (a * z) * G (μ τ) z ≤ Real.exp (b * z) * g0 z := by
    dsimp [G, g0]; rw [gaussianDensity_def, gaussianDensity_def, sub_zero, mul_left_comm,
      mul_left_comm (Real.exp (b * z)), ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have h2 : 2 * α ^ 2 * μ τ * z ≤ 2 * α ^ 2 * M * |z| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]; gcongr
    nlinarith [show 0 ≤ α ^ 2 * (μ τ) ^ 2 by positivity]
  have hnn b : 0 ≤ Real.exp (b * z) * g0 z :=
    mul_nonneg (Real.exp_pos _).le (gaussianDensity_nonneg hα.le 0 z)
  have h_ub : Real.exp (a * z) * G (μ τ) z ≤ Real.exp (b1 * z) * g0 z + Real.exp (b2 * z) * g0 z :=
    (le_total 0 z).elim
      (fun hz ↦ le_add_of_le_of_nonneg (hle b1 (by rw [abs_of_nonneg hz]; dsimp [b1]; linarith))
        (hnn _))
      (fun hz ↦ le_add_of_nonneg_of_le (hnn _)
        (hle b2 (by rw [abs_of_nonpos hz]; dsimp [b2]; linarith)))
  rw [(hasDerivAt_gaussianPhysicalSol_t α X k ν z τ).deriv, gaussianPhysicalSol_def,
    show 2 * α ^ 2 * (z - μ τ) * (k / (2 * α ^ 2) + ν) * G (μ τ) z =
      2 * α ^ 2 * (k / (2 * α ^ 2) + ν) * (z - μ τ) * G (μ τ) z by ring,
    abs_mul, abs_mul, abs_of_nonneg (gaussianDensity_nonneg hα.le (μ τ) z),
    show Real.exp (a * z) * (C₀ * |z - μ τ| * G (μ τ) z) =
      C₀ * |z - μ τ| * (Real.exp (a * z) * G (μ τ) z) by ring]
  have h1 : C₀ * |z - μ τ| * (Real.exp (a * z) * G (μ τ) z) ≤
      C₀ * (|z| + M) * (Real.exp (a * z) * G (μ τ) z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_sub z (μ τ)).trans
      (add_le_add_right hμ_b |z|)) (abs_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (gaussianDensity_nonneg hα.le (μ τ) z))
  exact (h1.trans (mul_le_mul_of_nonneg_left h_ub (by positivity))).trans_eq (by ring)
/-- Non-vacuity witness for `randomCoeffFourierSol_solves_pde` on genuine Gaussian initial data
with all four parameters `θ₁, θ₂, θ₃, θ₄` nonzero. -/
theorem randomCoeffFourierSol_nonvacuity (ω : ℂ) (t : ℝ) :
    let f₀ := gaussianDensity 1 0
    let θ₁ := theta1 1 1 (-1); let θ₂ := theta2 1 1 2 (-1)
    let θ₃ := theta3 1 1 2; let θ₄ := theta4 1 2
    let F := randomCoeffFourierSol f₀ 1 1 1 θ₁ θ₂ θ₃ θ₄
    θ₁ ≠ 0 ∧ θ₂ ≠ 0 ∧ θ₃ ≠ 0 ∧ θ₄ ≠ 0 ∧
      F 0 t = (2 * π : ℂ)⁻¹ ∧ F ω 0 = fourierRep f₀ ω ∧
      HasDerivAt (fun τ : ℝ ↦ F ω τ)
        (I * deriv (fun w ↦ F w t) ω -
          ((tiltedMoment f₀ 1 t + t + (1 + θ₁ / 2) * t ^ 2 + (θ₂ / 3) * t ^ 3 +
              (θ₃ / 4) * t ^ 4 + (θ₄ / 5) * t ^ 5 : ℝ) +
            I * ω + ω ^ 2 + (t : ℂ) * Omega θ₁ θ₂ θ₃ θ₄ ω) * F ω t) t := by
  intro f₀ θ₁ θ₂ θ₃ θ₄ F
  have hZ : ∫ z : ℝ, Real.exp (1 * t * z) * f₀ z ≠ 0 :=
    (integral_exp_mul_pos (gaussianDensity_nonneg zero_le_one 0)
      (integral_gaussianDensity one_pos 0) (integrable_exp_mul_gaussianDensity one_pos 0) _).ne'
  exact ⟨by simp [θ₁, theta1_def], by norm_num [θ₂, theta2_def], by norm_num [θ₃, theta3_def],
    by norm_num [θ₄, theta4_def], randomCoeffFourierSol_zero f₀ 1 1 1 θ₁ θ₂ θ₃ θ₄ t hZ,
    randomCoeffFourierSol_t_zero f₀ 1 1 1 θ₁ θ₂ θ₃ θ₄ (integral_gaussianDensity one_pos 0) ω,
    by simpa using (randomCoeffFourierSol_solves_pde f₀ (integrable_exp_mul_gaussianDensity
      one_pos 0) one_ne_zero 1 1 θ₁ θ₂ θ₃ θ₄ ω hZ).1⟩

end FourierPDEAndCharacteristicSolution

end Papers.arxiv_2501_01795
