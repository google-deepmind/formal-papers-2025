module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2507_06555.ContinuumLandau
public import TauCeti.MeasureTheory.Integral.NormRpow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Phases of Higher Gauge Theory, Topological Defects, and Coleman–Mermin–Wagner Theorems

Formalization of Section 4 of Kiyoharu Kawana's *Landau theory for lattice higher gauge theory
and Kramers-Wannier duality* (`arXiv:2507.06555v1`):

- **Section 4.1 (`StrongCoupling`)**: Area-law ODE $f''(z) - T_p^2 f(z) = 0$ and uniqueness of
  decaying solutions $f(z) = f(0) e^{-T_p z}$.
- **Section 4.2 (`WeakCouplingAndBF`)**: Quartic radial potential phase dichotomy, non-compact
  $\mathrm{U}(1)$ IR-divergence threshold $p + 2 < D$ via
  `TauCeti.integrableOn_norm_rpow_ball_iff`, and strict positivity of the Villain-dualized BF
  kinetic coefficient $+\frac{N^2}{8\pi^2 \lambda_2} \int dB \wedge \star dB \ge 0$ (repairing
  the $(-1)^{D-p}$ sign in compiled Eq. (94)).
- **Section 4.3 (`TopologicalDefects`)**: $\mathrm{U}(1)$ global $p$-form vortex action and
  Euler–Lagrange ODE, $\mathbb{Z}_N$ topological charge, volume-coordinate straightening, and
  $N^{1/(p+1)}$ scale elimination for the cosine potential (repairing $N^{1/p}$ in Sec. 4.3).
- **Section 4.4 (`ColemanMerminWagner`)**: Exact monopole-gas fugacity resummation
  $\exp(\xi \int \cos \varphi)$ (repairing the factor-2 mismatch in compiled Eq. (134)) and positive
  quadratic mass gap $\xi > 0$.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_06555

open Bundle Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

section StrongCoupling

/-- Strong-coupling area-law profile `c * exp (-T * z)`. -/
def areaLawProfile (c : ℂ) (T z : ℝ) : ℂ := c * Complex.exp (-((T : ℂ) * (z : ℂ)))
lemma areaLawProfile_def (c : ℂ) (T : ℝ) :
    areaLawProfile c T = fun z : ℝ ↦ c * Complex.exp (-((T : ℂ) * (z : ℂ))) := by rfl
@[simp] lemma areaLawProfile_apply (c : ℂ) (T z : ℝ) :
    areaLawProfile c T z = c * Complex.exp (-((T : ℂ) * (z : ℂ))) := by rfl

/-- Derivative of `areaLawProfile c T` at `z`. -/
theorem hasDerivAt_areaLawProfile (c : ℂ) (T z : ℝ) :
    HasDerivAt (areaLawProfile c T) (-(T : ℂ) * areaLawProfile c T z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -((T : ℂ) * (x : ℂ))) (-(T : ℂ)) z := by
    simpa [mul_neg, neg_mul] using ((hasDerivAt_id' z).ofReal_comp).const_mul (-(T : ℂ))
  simpa [areaLawProfile_def, mul_comm, mul_left_comm, mul_assoc] using h1.cexp.const_mul c

/-- `areaLawProfile c T` solves the strong-coupling ODE `f''(z) - T^2 f(z) = 0`. -/
theorem areaLawProfile_solves_ode (c : ℂ) (T z : ℝ) :
    deriv (deriv (areaLawProfile c T)) z - (T : ℂ) ^ 2 * areaLawProfile c T z = 0 := by
  have h1 : deriv (areaLawProfile c T) = fun s : ℝ ↦ -(T : ℂ) * areaLawProfile c T s :=
    funext fun s ↦ (hasDerivAt_areaLawProfile c T s).deriv
  rw [h1, ((hasDerivAt_areaLawProfile c T z).const_mul (-(T : ℂ))).deriv]; ring

private lemma exp_ode_first_integral {f : ℝ → ℂ} (α : ℂ) (hf₁ : Differentiable ℝ f)
    (hf₂ : Differentiable ℝ (deriv f)) (hode : ∀ z : ℝ, deriv (deriv f) z = α ^ 2 * f z)
    (z : ℝ) : Complex.exp (α * (z : ℂ)) * (deriv f z - α * f z) = deriv f 0 - α * f 0 := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (α * (x : ℂ)) * (deriv f x - α * f x)
  have hg : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (α * Complex.exp (α * (x : ℂ))) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id' x).ofReal_comp).const_mul α).cexp
    have hf : HasDerivAt (fun t : ℝ ↦ deriv f t - α * f t) (α * (α * f x - deriv f x)) x := by
      convert (hf₂ x).hasDerivAt.sub ((hf₁ x).hasDerivAt.const_mul α) using 1; rw [hode x]; ring
    convert he.mul hf using 1; ring
  simpa [g] using is_const_of_deriv_eq_zero (fun x ↦ (hg x).differentiableAt)
    (fun x ↦ (hg x).deriv) z 0

private lemma tendsto_cexp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ ↦ Complex.exp (-((a : ℂ) * (z : ℂ)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, show (fun z : ℝ ↦
      ‖Complex.exp (-((a : ℂ) * (z : ℂ)))‖) = fun z : ℝ ↦ Real.exp (-a * z) from funext fun z ↦
    by rw [show -((a : ℂ) * (z : ℂ)) = ((-a * z : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

/-- Any twice-differentiable solution of `f''(z) - T^2 f(z) = 0` for `0 < T` satisfying
`f(z) → 0` as `z → +∞` equals `f(0) * exp(-T * z)`. -/
theorem areaLawProfile_unique_of_tendsto_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf₁ : Differentiable ℝ f) (hf₂ : Differentiable ℝ (deriv f))
    (hode : ∀ z : ℝ, deriv (deriv f) z - (T : ℂ) ^ 2 * f z = 0)
    (hlim : Tendsto f atTop (𝓝 0)) :
    ∀ z : ℝ, f z = f 0 * Complex.exp (-((T : ℂ) * (z : ℂ))) := by
  have hTℂ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  let u₀ : ℂ := deriv f 0 + (T : ℂ) * f 0; let v₀ : ℂ := deriv f 0 - (T : ℂ) * f 0
  have h2Tf : ∀ z : ℝ, 2 * (T : ℂ) * f z =
      u₀ * Complex.exp ((T : ℂ) * (z : ℂ)) - v₀ * Complex.exp (-((T : ℂ) * (z : ℂ))) := fun z ↦ by
    have h1 := congrArg (Complex.exp ((T : ℂ) * (z : ℂ)) * ·) <| exp_ode_first_integral (-(T : ℂ))
      hf₁ hf₂ (fun w ↦ by rw [neg_sq]; exact sub_eq_zero.mp (hode w)) z
    have h2 := congrArg (Complex.exp (-((T : ℂ) * (z : ℂ))) * ·) <|
      exp_ode_first_integral (T : ℂ) hf₁ hf₂ (fun w ↦ sub_eq_zero.mp (hode w)) z
    simp only [neg_mul, sub_neg_eq_add] at h1
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at h1
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at h2
    calc 2 * (T : ℂ) * f z = (deriv f z + (T : ℂ) * f z) - (deriv f z - (T : ℂ) * f z) := by ring
      _ = _ := by rw [h1, h2]; dsimp only [u₀, v₀]; ring
  have hu₀ : u₀ = 0 := tendsto_const_nhds_iff.mp <| by
    have hfn : (fun _ : ℝ ↦ u₀) = fun z : ℝ ↦ (2 * (T : ℂ) * f z) *
        Complex.exp (-((T : ℂ) * (z : ℂ))) + v₀ * Complex.exp (-((2 * T : ℂ) * (z : ℂ))) :=
      funext fun z ↦ by
        rw [h2Tf z, sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
          mul_one, mul_assoc, ← Complex.exp_add,
          show -((T : ℂ) * (z : ℂ)) + -((T : ℂ) * (z : ℂ)) = -((2 * T : ℂ) * (z : ℂ)) by ring]
        ring
    rw [hfn]; simpa using ((hlim.const_mul _).mul (tendsto_cexp_neg_mul hT)).add
      ((tendsto_cexp_neg_mul (mul_pos two_pos hT)).const_mul v₀)
  have hv₀ : v₀ = -(2 * (T : ℂ) * f 0) := by dsimp only [v₀]; linear_combination hu₀
  intro z; have hz := h2Tf z; rw [hu₀, zero_mul, zero_sub, hv₀, neg_mul, neg_neg] at hz
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hTℂ) (by rw [hz]; ring)

end StrongCoupling

section WeakCouplingAndBF

/-- Radial quartic Landau potential `(T^2 - ωSq / g^2) r^2 + lam r^4`. -/
def quarticRadialPotential (T ωSq g lam r : ℝ) : ℝ :=
  (T ^ 2 - ωSq / g ^ 2) * r ^ 2 + lam * r ^ 4
lemma quarticRadialPotential_def (T ωSq g lam : ℝ) :
    quarticRadialPotential T ωSq g lam =
      fun r : ℝ ↦ (T ^ 2 - ωSq / g ^ 2) * r ^ 2 + lam * r ^ 4 := by rfl
@[simp] lemma quarticRadialPotential_apply (T ωSq g lam r : ℝ) :
    quarticRadialPotential T ωSq g lam r = (T ^ 2 - ωSq / g ^ 2) * r ^ 2 + lam * r ^ 4 := by rfl

/-- Phase dichotomy for `quarticRadialPotential`: for `0 < T, ωSq, g, lam` with critical coupling
`g_c = √ωSq / T > 0`, `r = 0` minimizes for `g_c ≤ g`, while for `g < g_c` the unique positive
minimizer on `r ≥ 0` is `r₀ = √((ωSq / g^2 - T^2) / (2 lam)) > 0`. -/
theorem quarticRadialPotential_phase_dichotomy {T ωSq g lam : ℝ} (hT : 0 < T) (hω : 0 < ωSq)
    (hg : 0 < g) (hlam : 0 < lam) :
    let gc := Real.sqrt ωSq / T
    0 < gc ∧
      (gc ≤ g → ∀ r : ℝ, 0 ≤ r →
        quarticRadialPotential T ωSq g lam 0 ≤ quarticRadialPotential T ωSq g lam r ∧
        (0 < r → quarticRadialPotential T ωSq g lam 0 < quarticRadialPotential T ωSq g lam r)) ∧
      (g < gc →
        let r₀ := Real.sqrt ((ωSq / g ^ 2 - T ^ 2) / (2 * lam))
        0 < r₀ ∧
          quarticRadialPotential T ωSq g lam r₀ < quarticRadialPotential T ωSq g lam 0 ∧
          ∀ r : ℝ, 0 ≤ r →
            quarticRadialPotential T ωSq g lam r₀ ≤ quarticRadialPotential T ωSq g lam r ∧
            (quarticRadialPotential T ωSq g lam r ≤ quarticRadialPotential T ωSq g lam r₀ →
              r = r₀)) := by
  intro gc; refine ⟨div_pos (Real.sqrt_pos.mpr hω) hT, fun hge r _ ↦ ?_, fun hlt ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ωSq) ((div_le_iff₀ hT).mp hge) 2
    have hquad : 0 ≤ T ^ 2 - ωSq / g ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (pow_pos hg 2)]; nlinarith [Real.sq_sqrt hω.le]
    simp only [quarticRadialPotential_apply, zero_pow two_ne_zero, zero_pow (by decide : 4 ≠ 0),
      mul_zero, add_zero]
    exact ⟨by positivity, fun hr ↦ add_pos_of_nonneg_of_pos (by positivity) (by positivity)⟩
  · have hsq := pow_lt_pow_left₀ ((lt_div_iff₀ hT).mp hlt) (mul_pos hg hT).le two_ne_zero
    intro r₀
    have ha : 0 < ωSq / g ^ 2 - T ^ 2 := by
      rw [sub_pos, lt_div_iff₀ (pow_pos hg 2)]; nlinarith [Real.sq_sqrt hω.le]
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
    have hr₀_sq : r₀ ^ 2 = (ωSq / g ^ 2 - T ^ 2) / (2 * lam) := Real.sq_sqrt (by positivity)
    have hsq_id : ∀ x : ℝ, quarticRadialPotential T ωSq g lam x -
        quarticRadialPotential T ωSq g lam r₀ = lam * (x ^ 2 - r₀ ^ 2) ^ 2 := fun x ↦ by
      rw [quarticRadialPotential_apply, quarticRadialPotential_apply, sub_sq,
        show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, hr₀_sq]; field_simp [hlam.ne']; ring
    have hval0 :
        quarticRadialPotential T ωSq g lam r₀ < quarticRadialPotential T ωSq g lam 0 := by
      have h0 := hsq_id 0; rw [zero_pow two_ne_zero, zero_sub, neg_sq] at h0
      linarith [mul_pos hlam (pow_pos (sq_pos_of_pos hr₀_pos) 2)]
    refine ⟨hr₀_pos, hval0, fun x hx ↦ ?_⟩
    have hx_id := hsq_id x
    refine ⟨by linarith [mul_nonneg hlam.le (sq_nonneg (x ^ 2 - r₀ ^ 2))], fun hle ↦ ?_⟩
    have hsq_eq : x ^ 2 = r₀ ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) hlam) (sq_nonneg _)))
    nlinarith

/-- Non-compact `U(1)` IR convergence of `∫_{|k|<R} ‖k‖⁻² d^{D-p}k` holds iff `p + 2 < D`, so
IR divergence holds iff `D ≤ p + 2`. -/
theorem noncompact_ir_integrable_iff (D p : ℕ) (hpD : p < D) {R : ℝ} (hR : 0 < R) :
    (IntegrableOn (fun k : EuclideanSpace ℝ (Fin (D - p)) ↦ ‖k‖ ^ (-2 : ℝ))
        (Metric.ball 0 R) volume ↔ p + 2 < D) ∧
      (¬ IntegrableOn (fun k : EuclideanSpace ℝ (Fin (D - p)) ↦ ‖k‖ ^ (-2 : ℝ))
        (Metric.ball 0 R) volume ↔ D ≤ p + 2) := by
  have : Nonempty (Fin (D - p)) := ⟨⟨0, Nat.sub_pos_of_lt hpD⟩⟩
  have hiff : IntegrableOn (fun k : EuclideanSpace ℝ (Fin (D - p)) ↦ ‖k‖ ^ (-2 : ℝ))
      (Metric.ball 0 R) volume ↔ p + 2 < D := by
    rw [TauCeti.integrableOn_norm_rpow_ball_iff hR, finrank_euclideanSpace_fin,
      Nat.cast_sub hpD.le]
    exact ⟨fun h ↦ by exact_mod_cast (show (p : ℝ) + 2 < D by linarith), fun h ↦ by
      have h' : (p : ℝ) + 2 < D := by exact_mod_cast h
      linarith⟩
  exact ⟨hiff, by rw [hiff, not_lt]⟩

section BFKineticPositivity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section ManifoldForms
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Inner pairing `∫_M α ∧ ⋆β` of two smooth `k`-forms on an oriented Riemannian manifold of
dimension `D = k + l`. -/
def formL2Pairing {D k l : ℕ} (o : Manifold.Orientation I M (Fin D)) (hkl : k + l = D)
    (α β : SmoothForm I M ℝ k) : ℝ := integralTopForm o
  (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) hkl
    (SmoothForm.wedge α (SmoothForm.hodgeStar o hkl β))).1

lemma formL2Pairing_def {D k l : ℕ} (o : Manifold.Orientation I M (Fin D)) (hkl : k + l = D)
    (α β : SmoothForm I M ℝ k) : formL2Pairing o hkl α β = integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) hkl
        (SmoothForm.wedge α (SmoothForm.hodgeStar o hkl β))).1 := by rfl

private lemma formL2Pairing_eq_inner {D k l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : k + l = D) (α β : SmoothForm I M ℝ k) :
    formL2Pairing o hkl α β = integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.1 x) (β.1 x) • riemannianVolumeForm o x) := by
  rw [formL2Pairing_def, ← SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hkl]

private lemma formL2Pairing_smul {D k l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : k + l = D) (a b : ℝ) (α β : SmoothForm I M ℝ k) :
    formL2Pairing o hkl (a • α) (b • β) = (a * b) * formL2Pairing o hkl α β := by
  simp only [formL2Pairing_def, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
    integralTopForm_smul]; ring

/-- Positivity and definiteness of `∫_M α ∧ ⋆α` on a compact oriented Riemannian manifold. -/
theorem formL2Pairing_self_pos_iff [CompactSpace M] {D k l : ℕ} [NeZero D]
    (o : Manifold.Orientation I M (Fin D)) (hkl : k + l = D) (α : SmoothForm I M ℝ k) :
    0 ≤ formL2Pairing o hkl α α ∧ (0 < formL2Pairing o hkl α α ↔ α ≠ 0) := by
  have hα : α ∈ compactlySupportedForms I M k := by rw [compactlySupportedForms_eq_top]; trivial
  have hnn : 0 ≤ formL2Pairing o hkl α α := by
    rw [formL2Pairing_eq_inner]
    exact RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.1
  have hzero : formL2Pairing o hkl α α = 0 ↔ α = 0 := by
    rw [formL2Pairing_eq_inner]
    exact SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl hα
  exact ⟨hnn, by rw [lt_iff_le_and_ne, ne_comm, ne_eq, ne_eq, hzero]; exact and_iff_right hnn⟩

/-- Hodge-star isometry identity `∫_M (⋆F) ∧ ⋆(⋆F) = ∫_M F ∧ ⋆F`. -/
theorem integralTopForm_wedge_hodgeStar_hodgeStar {D p q : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hq1 : (q + 1) + p = D) (hpq : p + (q + 1) = D)
    (F : SmoothForm I M ℝ (q + 1)) :
    formL2Pairing o hpq (SmoothForm.hodgeStar o hq1 F) (SmoothForm.hodgeStar o hq1 F) =
      formL2Pairing o hq1 F F := by
  rw [formL2Pairing_def, formL2Pairing_def, SmoothForm.hodgeStar_hodgeStar, map_smul, map_smul,
    Submodule.coe_smul, integralTopForm_smul]
  have hcomm : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hpq
        (SmoothForm.wedge (SmoothForm.hodgeStar o hq1 F) F) = (-1 : ℝ) ^ (p * (q + 1)) •
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hq1
        (SmoothForm.wedge F (SmoothForm.hodgeStar o hq1 F)) := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    simp only [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.cast_apply]
    rw [SmoothForm.wedge_comm]; simp only [Function.comp_def, Fin.cast_cast]
  rw [hcomm, Submodule.coe_smul, integralTopForm_smul, ← mul_assoc, ← pow_add,
    show (q + 1) * p + p * (q + 1) = 2 * ((q + 1) * p) by ring, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- Integration-by-parts identity on a compact boundaryless oriented Riemannian manifold:
`∫_M B ∧ d(⋆ dB) = (-1) ^ (q + 1) * ∫_M dB ∧ ⋆ dB` for `q + (p + 1) = D`. -/
theorem integralTopForm_wedge_mextDeriv_hodgeStar [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {D p q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hq1 : (q + 1) + p = D) (hqp : q + (p + 1) = D) (B : SmoothForm I M ℝ q) :
    integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hqp
        (SmoothForm.wedge B (mextDerivₗ I p (SmoothForm.hodgeStar o hq1 (mextDerivₗ I q B))))).1 =
      (-1 : ℝ) ^ (q + 1) * formL2Pairing o hq1 (mextDerivₗ I q B) (mextDerivₗ I q B) := by
  let dB := mextDerivₗ I q B; let starDB := SmoothForm.hodgeStar o hq1 dB
  have hcast : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
      (show q + p + 1 = D by omega) (mextDerivₗ I (q + p) (SmoothForm.wedge B starDB)) =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hq1
        (SmoothForm.wedge dB starDB) + (-1 : ℝ) ^ q • LinearEquiv.cast (R := ℝ)
        (M := fun k ↦ SmoothForm I M ℝ k) hqp (SmoothForm.wedge B (mextDerivₗ I p starDB)) := by
    rw [SmoothForm.mextDerivₗ_wedge B starDB, map_add, map_smul,
      SmoothForm.cast_cast, SmoothForm.cast_cast]
  have hint0 : integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
      (show (q + p) + 1 = D by omega)
      (mextDerivₗ I (q + p) (SmoothForm.wedge B starDB))).1 = 0 := by
    have hD : (q + p) + 1 = D := by omega
    subst hD
    exact integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o
      (by rw [exactCompactlySupportedForms_succ]
          exact Submodule.mem_map_of_mem (by rw [compactlySupportedForms_eq_top]; trivial))
  rw [hcast, Submodule.coe_add, integralTopForm_add_of_compactSpace o
      ((LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hq1 _).isSmoothForm.of_le
        (by simp))
      (((-1 : ℝ) ^ q • LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        hqp _).isSmoothForm.of_le (by simp)),
    Submodule.coe_smul, integralTopForm_smul] at hint0
  have hpow : (-1 : ℝ) ^ (q + 1) * (-1 : ℝ) ^ q = -1 := by
    rw [pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [formL2Pairing_def]
  linear_combination -((-1 : ℝ) ^ (q + 1)) * hint0 +
    (integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hqp
      (SmoothForm.wedge B (mextDerivₗ I p starDB))).1) * hpow

/-- Complexified auxiliary Villain/BF quadratic functional evaluated at `f = fR + i fI` with
BF sign `s`. -/
def villainAuxAction (N : ℕ) (lam2 s : ℝ) {D p q : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hpq : p + (q + 1) = D)
    (A fR fI : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ q) : ℂ :=
  let ΔR := A - (N : ℝ)⁻¹ • fR; let ΔI := -((N : ℝ)⁻¹ • fI)
  ⟨(lam2 / 2) * (formL2Pairing o hpq ΔR ΔR - formL2Pairing o hpq ΔI ΔI) - (s / (2 * Real.pi)) *
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        (show q + (p + 1) = D by omega) (SmoothForm.wedge B (mextDerivₗ I p fI))).1,
    lam2 * formL2Pairing o hpq ΔR ΔI + (s / (2 * Real.pi)) * integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        (show q + (p + 1) = D by omega) (SmoothForm.wedge B (mextDerivₗ I p fR))).1⟩

lemma villainAuxAction_def (N : ℕ) (lam2 s : ℝ) {D p q : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hpq : p + (q + 1) = D)
    (A fR fI : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ q) :
    villainAuxAction N lam2 s o hpq A fR fI B =
      ⟨(lam2 / 2) * (formL2Pairing o hpq (A - (N : ℝ)⁻¹ • fR) (A - (N : ℝ)⁻¹ • fR) -
          formL2Pairing o hpq (-((N : ℝ)⁻¹ • fI)) (-((N : ℝ)⁻¹ • fI))) - (s / (2 * Real.pi)) *
          integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
            (show q + (p + 1) = D by omega) (SmoothForm.wedge B (mextDerivₗ I p fI))).1,
      lam2 * formL2Pairing o hpq (A - (N : ℝ)⁻¹ • fR) (-((N : ℝ)⁻¹ • fI)) + (s / (2 * Real.pi)) *
        integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
          (show q + (p + 1) = D by omega) (SmoothForm.wedge B (mextDerivₗ I p fR))).1⟩ := by rfl

/-- Sharp BF kinetic positivity: eliminating `f_p` at `f_p / N = A_p + i c ⋆ dB` on a compact
oriented boundaryless Riemannian manifold yields `+(N^2 / (8π^2 λ₂)) ∫ dB ∧ ⋆ dB ≥ 0`
(strictly positive iff `dB ≠ 0`), with no `(-1)^(D - p)` factor. -/
theorem bf_kinetic_elim_pos [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    (N : ℕ) (hN : 0 < N) {lam2 : ℝ} (hlam : 0 < lam2) {s : ℝ} (hs : s ^ 2 = 1)
    {D p q : ℕ} (o : Manifold.Orientation I M (Fin D)) (hpq : p + (q + 1) = D)
    (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ q) :
    let hq1 : (q + 1) + p = D := by omega
    let dB := mextDerivₗ I q B
    let c := -s * (N : ℝ) * (-1 : ℝ) ^ (q + 1) / (2 * Real.pi * lam2)
    let fR := (N : ℝ) • A
    let fI := ((N : ℝ) * c) • SmoothForm.hodgeStar o hq1 dB
    let coeff := (N : ℝ) ^ 2 / (8 * Real.pi ^ 2 * lam2)
    (villainAuxAction N lam2 s o hpq A fR fI B).re = coeff * formL2Pairing o hq1 dB dB ∧
      0 ≤ coeff * formL2Pairing o hq1 dB dB ∧
      (0 < coeff * formL2Pairing o hq1 dB dB ↔ dB ≠ 0) := by
  intro hq1 dB c fR fI coeff
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hΔR : A - (N : ℝ)⁻¹ • fR = 0 := by
    simp only [fR, smul_smul, inv_mul_cancel₀ hN_ne, one_smul, sub_self]
  have hΔR0 : formL2Pairing o hpq (A - (N : ℝ)⁻¹ • fR) (A - (N : ℝ)⁻¹ • fR) = 0 := by
    rw [hΔR, ← zero_smul ℝ (0 : SmoothForm I M ℝ p), formL2Pairing_smul]; ring
  have hΔI : -((N : ℝ)⁻¹ • fI) = (-c) • SmoothForm.hodgeStar o hq1 dB := by
    simp only [fI, smul_smul, ← neg_smul]; congr 1; field_simp [hN_ne]
  have hpair_star : formL2Pairing o hpq (-((N : ℝ)⁻¹ • fI)) (-((N : ℝ)⁻¹ • fI)) =
      c ^ 2 * formL2Pairing o hq1 dB dB := by
    rw [hΔI, formL2Pairing_smul, integralTopForm_wedge_hodgeStar_hodgeStar o hq1 hpq dB]; ring
  have hqp : q + (p + 1) = D := by omega
  have hbf_star : integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
      hqp (SmoothForm.wedge B (mextDerivₗ I p fI))).1 =
      ((N : ℝ) * c * (-1 : ℝ) ^ (q + 1)) * formL2Pairing o hq1 dB dB := by
    have hsm : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hqp
          (SmoothForm.wedge B (mextDerivₗ I p fI)) = ((N : ℝ) * c) • LinearEquiv.cast (R := ℝ)
          (M := fun k ↦ SmoothForm I M ℝ k) hqp (SmoothForm.wedge B
            (mextDerivₗ I p (SmoothForm.hodgeStar o hq1 dB))) := by simp only [fI, map_smul]
    rw [hsm, Submodule.coe_smul, integralTopForm_smul,
      integralTopForm_wedge_mextDeriv_hodgeStar o hq1 hqp B]; ring
  have hre : (villainAuxAction N lam2 s o hpq A fR fI B).re =
      coeff * formL2Pairing o hq1 dB dB := by
    rw [villainAuxAction_def, hΔR0, hpair_star, hbf_star]; dsimp only [coeff, c]
    have hsign_sq : ((-1 : ℝ) ^ (q + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc (lam2 / 2) * (0 - (-s * ↑N * (-1) ^ (q + 1) / (2 * Real.pi * lam2)) ^ 2 *
          formL2Pairing o hq1 dB dB) - s / (2 * Real.pi) * (↑N * (-s * ↑N * (-1) ^ (q + 1) /
          (2 * Real.pi * lam2)) * (-1) ^ (q + 1) * formL2Pairing o hq1 dB dB)
        = (s ^ 2 * ((-1 : ℝ) ^ (q + 1)) ^ 2 * (N : ℝ) ^ 2 / (8 * Real.pi ^ 2 * lam2)) *
            formL2Pairing o hq1 dB dB := by field_simp [Real.pi_ne_zero, hlam.ne']; ring
      _ = coeff * formL2Pairing o hq1 dB dB := by
            dsimp only [coeff]; rw [hs, hsign_sq, one_mul, one_mul]
  have : NeZero D := ⟨by omega⟩; have hcoeff_pos : 0 < coeff := by dsimp only [coeff]; positivity
  obtain ⟨hnn, hpos_iff⟩ := formL2Pairing_self_pos_iff o hq1 dB
  exact ⟨hre, mul_nonneg hcoeff_pos.le hnn,
    by rw [mul_pos_iff_of_pos_left hcoeff_pos]; exact hpos_iff⟩

end ManifoldForms

/-- Imaginary part of `villainAuxAction` at the saddle `fR = N A` equals `s * bfAction`. -/
theorem bf_kinetic_elim_imag {D p q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (N : ℕ) (hN : 0 < N) (lam2 s : ℝ) (o : Manifold.Orientation I M (Fin D))
    (hpq : p + (q + 1) = D) (A fI : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ q) :
    (villainAuxAction N lam2 s o hpq A ((N : ℝ) • A) fI B).im =
      s * bfAction N o (show q + (p + 1) = D by omega) A B := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [villainAuxAction_def]
  have hΔR : A - (N : ℝ)⁻¹ • ((N : ℝ) • A) = 0 := by
    simp only [smul_smul, inv_mul_cancel₀ hN_ne, one_smul, sub_self]
  have hΔ0 : formL2Pairing o hpq (A - (N : ℝ)⁻¹ • ((N : ℝ) • A)) (-((N : ℝ)⁻¹ • fI)) = 0 := by
    rw [hΔR, ← zero_smul ℝ (0 : SmoothForm I M ℝ p),
      ← one_smul ℝ (-((N : ℝ)⁻¹ • fI)), formL2Pairing_smul]; ring
  have hsm : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        (show q + (p + 1) = D by omega) (SmoothForm.wedge B (mextDerivₗ I p ((N : ℝ) • A))) =
      (N : ℝ) • LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k)
        (show q + (p + 1) = D by omega) (SmoothForm.wedge B (mextDerivₗ I p A)) := by
    simp only [map_smul]
  dsimp only; rw [hΔ0, mul_zero, zero_add, hsm, Submodule.coe_smul, integralTopForm_smul,
    bfAction_def, bfPairing_def]; ring

end BFKineticPositivity

end WeakCouplingAndBF

section TopologicalDefects

/-- Radial integrand of the `U(1)` global `p`-form vortex energy. -/
def u1VortexEnergyIntegrand (p : ℕ) (c₂ : ℝ) (U : ℝ → ℝ) (y f f' : ℝ) : ℝ :=
  y ^ (1 - (p : ℤ)) * (f' ^ 2 / 2 + c₂ * f ^ 2 / (2 * y ^ 2) + y ^ (2 * p) * U f)
lemma u1VortexEnergyIntegrand_def (p : ℕ) (c₂ : ℝ) (U : ℝ → ℝ) :
    u1VortexEnergyIntegrand p c₂ U = fun y f f' ↦
      y ^ (1 - (p : ℤ)) * (f' ^ 2 / 2 + c₂ * f ^ 2 / (2 * y ^ 2) + y ^ (2 * p) * U f) := by rfl
@[simp] lemma u1VortexEnergyIntegrand_apply (p : ℕ) (c₂ : ℝ) (U : ℝ → ℝ) (y f f' : ℝ) :
    u1VortexEnergyIntegrand p c₂ U y f f' =
      y ^ (1 - (p : ℤ)) * (f' ^ 2 / 2 + c₂ * f ^ 2 / (2 * y ^ 2) + y ^ (2 * p) * U f) := by rfl

/-- Dimensionless `U(1)` global vortex Euler–Lagrange expression. -/
def u1VortexODE (p : ℕ) (c₂ : ℝ) (U' f : ℝ → ℝ) (y : ℝ) : ℝ :=
  y ^ (-((p : ℤ) + 1)) * deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s) y -
    c₂ * y ^ (-(2 * ((p : ℤ) + 1))) * f y - U' (f y)
lemma u1VortexODE_def (p : ℕ) (c₂ : ℝ) (U' f : ℝ → ℝ) :
    u1VortexODE p c₂ U' f = fun y ↦
      y ^ (-((p : ℤ) + 1)) * deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s) y -
        c₂ * y ^ (-(2 * ((p : ℤ) + 1))) * f y - U' (f y) := by rfl
@[simp] lemma u1VortexODE_apply (p : ℕ) (c₂ : ℝ) (U' f : ℝ → ℝ) (y : ℝ) :
    u1VortexODE p c₂ U' f y =
      y ^ (-((p : ℤ) + 1)) * deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s) y -
        c₂ * y ^ (-(2 * ((p : ℤ) + 1))) * f y - U' (f y) := by rfl

/-- At `p = 0`, `u1VortexODE` reduces to the conventional global vortex ODE. -/
theorem u1VortexODE_zero (c₂ : ℝ) (U' f : ℝ → ℝ) (y : ℝ) :
    u1VortexODE 0 c₂ U' f y =
      y⁻¹ * deriv (fun s : ℝ ↦ s * deriv f s) y - c₂ / y ^ 2 * f y - U' (f y) := by
  simp [u1VortexODE_apply, zpow_neg, div_eq_mul_inv]

/-- Pointwise Euler–Lagrange first-variation identity for the `U(1)` vortex integrand. -/
theorem u1VortexEnergy_firstVariation (p : ℕ) (c₂ : ℝ) {U f η : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hU : DifferentiableAt ℝ U (f y))
    (hf₂ : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s) y)
    (hη : DifferentiableAt ℝ η y) :
    deriv (fun ε : ℝ ↦ u1VortexEnergyIntegrand p c₂ U y (f y + ε * η y)
        (deriv f y + ε * deriv η y)) 0 =
      deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s * η s) y -
        y ^ ((p : ℤ) + 1) * u1VortexODE p c₂ (deriv U) f y * η y := by
  have hy_ne : y ≠ 0 := hy.ne'
  have hf_lin : HasDerivAt (fun ε : ℝ ↦ f y + ε * η y) (η y) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (η y)).const_add (f y)
  have hf'_lin : HasDerivAt (fun ε : ℝ ↦ deriv f y + ε * deriv η y) (deriv η y) 0 := by
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (deriv η y)).const_add (deriv f y)
  have hkin : HasDerivAt (fun ε : ℝ ↦ (deriv f y + ε * deriv η y) ^ 2 / 2)
      (deriv f y * deriv η y) 0 := by convert (hf'_lin.pow 2).div_const 2 using 1; simp; ring
  have hcent : HasDerivAt (fun ε : ℝ ↦ c₂ * (f y + ε * η y) ^ 2 / (2 * y ^ 2))
      (c₂ * f y * η y / y ^ 2) 0 := by
    convert ((hf_lin.pow 2).const_mul c₂).div_const (2 * y ^ 2) using 1; simp; ring
  have hpot : HasDerivAt (fun ε : ℝ ↦ y ^ (2 * p) * U (f y + ε * η y))
      (y ^ (2 * p) * (deriv U (f y) * η y)) 0 := by
    have hU0 : HasDerivAt U (deriv U (f y)) (f y + 0 * η y) := by simpa using hU.hasDerivAt
    simpa [Function.comp_def] using (hU0.comp 0 hf_lin).const_mul (y ^ (2 * p))
  have hL : HasDerivAt (fun ε : ℝ ↦ u1VortexEnergyIntegrand p c₂ U y (f y + ε * η y)
        (deriv f y + ε * deriv η y)) (y ^ (1 - (p : ℤ)) * (deriv f y * deriv η y +
        c₂ * f y * η y / y ^ 2 + y ^ (2 * p) * (deriv U (f y) * η y))) 0 := by
    simpa only [u1VortexEnergyIntegrand_apply] using
      ((hkin.fun_add hcent).fun_add hpot).const_mul (y ^ (1 - (p : ℤ)))
  have hprod : deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s * η s) y =
      deriv (fun s ↦ s ^ (1 - (p : ℤ)) * deriv f s) y * η y +
        y ^ (1 - (p : ℤ)) * deriv f y * deriv η y := (hf₂.hasDerivAt.mul hη.hasDerivAt).deriv
  rw [hL.deriv, hprod, u1VortexODE_apply]
  have hz1 : y ^ (1 - (p : ℤ)) * y ^ (-(2 : ℤ)) = y ^ (-((p : ℤ) + 1)) := by
    rw [← zpow_add₀ hy_ne]; congr 1; ring
  have hz2 : y ^ ((p : ℤ) + 1) * y ^ (-((p : ℤ) + 1)) = 1 := by
    rw [← zpow_add₀ hy_ne, add_neg_cancel, zpow_zero]
  have hz3 : y ^ ((p : ℤ) + 1) * y ^ (-(2 * ((p : ℤ) + 1))) = y ^ (-((p : ℤ) + 1)) := by
    rw [← zpow_add₀ hy_ne]; congr 1; ring
  have hz4 : y ^ (1 - (p : ℤ)) * y ^ (2 * p) = y ^ ((p : ℤ) + 1) := by
    rw [← zpow_natCast y (2 * p), ← zpow_add₀ hy_ne]; congr 1; omega
  have hdiv : c₂ * f y * η y / y ^ 2 = c₂ * f y * η y * y ^ (-(2 : ℤ)) := by
    rw [div_eq_mul_inv, show (y ^ 2)⁻¹ = y ^ (-(2 : ℤ)) by rw [zpow_neg]; norm_cast]
  calc y ^ (1 - (p : ℤ)) *
        (deriv f y * deriv η y + c₂ * f y * η y / y ^ 2 + y ^ (2 * p) * (deriv U (f y) * η y))
        = y ^ (1 - (p : ℤ)) * deriv f y * deriv η y + c₂ * f y * η y *
            (y ^ (1 - (p : ℤ)) * y ^ (-(2 : ℤ))) +
          (y ^ (1 - (p : ℤ)) * y ^ (2 * p)) * deriv U (f y) * η y := by rw [hdiv]; ring
    _ = deriv (fun s ↦ s ^ (1 - (p : ℤ)) * deriv f s) y * η y +
          y ^ (1 - (p : ℤ)) * deriv f y * deriv η y -
          (y ^ ((p : ℤ) + 1) * y ^ (-((p : ℤ) + 1)) *
              deriv (fun s ↦ s ^ (1 - (p : ℤ)) * deriv f s) y -
            c₂ * (y ^ ((p : ℤ) + 1) * y ^ (-(2 * ((p : ℤ) + 1)))) * f y -
            y ^ ((p : ℤ) + 1) * deriv U (f y)) * η y := by
          rw [hz1, hz4, hz2, hz3, one_mul]; ring
    _ = _ := by ring

/-- Integrated Euler–Lagrange theorem for the `U(1)` vortex on `[a, b] ⊆ (0, ∞)` with
`η a = η b = 0`. -/
theorem u1VortexEnergy_eulerLagrange_integral (p : ℕ) (c₂ : ℝ) {U f η : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hU : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ U (f y))
    (hf₁ : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ f y)
    (hf₂ : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s) y)
    (hη : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ η y)
    (hU_cont : ContinuousOn (fun y : ℝ ↦ deriv U (f y)) (Set.Icc a b))
    (hf'_cont : ContinuousOn (deriv f) (Set.Icc a b))
    (hf₂_cont : ContinuousOn (deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s)) (Set.Icc a b))
    (hη'_cont : ContinuousOn (deriv η) (Set.Icc a b))
    (hηa : η a = 0) (hηb : η b = 0) :
    ∫ y in a..b, deriv (fun ε : ℝ ↦ u1VortexEnergyIntegrand p c₂ U y (f y + ε * η y)
        (deriv f y + ε * deriv η y)) 0 =
      -∫ y in a..b, y ^ ((p : ℤ) + 1) * u1VortexODE p c₂ (deriv U) f y * η y := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun y hy ↦ (hf₁ y hy).continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn η (Set.Icc a b) :=
    fun y hy ↦ (hη y hy).continuousAt.continuousWithinAt
  have hzpow : ∀ k : ℤ, ContinuousOn (fun y : ℝ ↦ y ^ k) (Set.Icc a b) := fun k y hy ↦
    (continuousAt_zpow₀ y k (Or.inl (lt_of_lt_of_le ha hy.1).ne')).continuousWithinAt
  have hbdry_eq : Set.EqOn (deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s * η s))
      (fun y : ℝ ↦ deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s) y * η y +
        y ^ (1 - (p : ℤ)) * deriv f y * deriv η y) (Set.uIcc a b) := fun y hy ↦ by
    rw [huIcc] at hy; exact ((hf₂ y hy).hasDerivAt.mul (hη y hy).hasDerivAt).deriv
  have hbdry_int : IntervalIntegrable
      (deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s * η s)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
    exact ((hf₂_cont.fun_mul hη_cont).fun_add
      (((hzpow (1 - (p : ℤ))).fun_mul hf'_cont).fun_mul hη'_cont)).congr
      (fun y hy ↦ hbdry_eq (huIcc.symm ▸ hy))
  have hode_int : IntervalIntegrable
      (fun y : ℝ ↦ y ^ ((p : ℤ) + 1) * u1VortexODE p c₂ (deriv U) f y * η y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
    exact ((hzpow ((p : ℤ) + 1)).fun_mul ((((hzpow (-((p : ℤ) + 1))).fun_mul hf₂_cont).fun_sub
      (((hzpow (-(2 * ((p : ℤ) + 1)))).const_mul c₂).fun_mul hf_cont)).fun_sub hU_cont)).fun_mul
      hη_cont
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ deriv (fun ε : ℝ ↦ u1VortexEnergyIntegrand p c₂ U y (f y + ε * η y)
        (deriv f y + ε * deriv η y)) 0)
      (fun y : ℝ ↦ deriv (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s * η s) y -
        y ^ ((p : ℤ) + 1) * u1VortexODE p c₂ (deriv U) f y * η y) (Set.uIcc a b) := fun y hy ↦ by
    rw [huIcc] at hy
    exact u1VortexEnergy_firstVariation p c₂ (lt_of_lt_of_le ha hy.1)
      (hU y hy) (hf₂ y hy) (hη y hy)
  have hdiff_bdry : ∀ y ∈ Set.uIcc a b,
      DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (1 - (p : ℤ)) * deriv f s * η s) y := fun y hy ↦ by
    rw [huIcc] at hy; exact (hf₂ y hy).mul (hη y hy)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hbdry_int hode_int,
    intervalIntegral.integral_deriv_eq_sub hdiff_bdry hbdry_int, hηa, hηb, mul_zero, mul_zero,
    sub_zero, zero_sub]

/-- `ℤ_N` topological defect charge `(N / (2π)) * Δf`. -/
def znDefectTopCharge (N : ℕ) (Δf : ℝ) : ℝ := (N : ℝ) / (2 * Real.pi) * Δf
lemma znDefectTopCharge_def (N : ℕ) :
    znDefectTopCharge N = fun Δf : ℝ ↦ (N : ℝ) / (2 * Real.pi) * Δf := by rfl
@[simp] lemma znDefectTopCharge_apply (N : ℕ) (Δf : ℝ) :
    znDefectTopCharge N Δf = (N : ℝ) / (2 * Real.pi) * Δf := by rfl

/-- Evaluating `znDefectTopCharge` at boundary increment `2π n / N` gives `n`. -/
theorem znDefectTopCharge_eq {N : ℕ} (hN : N ≠ 0) (n : ℤ) :
    znDefectTopCharge N (2 * Real.pi * (n : ℝ) / N) = n := by
  rw [znDefectTopCharge_apply]; field_simp [Nat.cast_ne_zero.mpr hN, Real.pi_ne_zero]

/-- Radial integral of `f'(r)` from `0` to `∞` yields quantized topological charge `n` when
`f(0) = 0` and `f(r) → 2π n / N`. -/
theorem znDefectTopCharge_of_radialProfile {N : ℕ} (hN : N ≠ 0) (n : ℤ) {f f' : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' r) r) (hf' : IntegrableOn f' (Set.Ioi 0))
    (hf0 : f 0 = 0) (hfinf : Tendsto f atTop (𝓝 (2 * Real.pi * (n : ℝ) / N))) :
    znDefectTopCharge N (∫ r in Set.Ioi (0 : ℝ), f' r) = n := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hf hf' hfinf, hf0, sub_zero]
  exact znDefectTopCharge_eq hN n

/-- Dimensionless `ℤ_N` topological defect ODE `(1 / y^p) d/dy ((1 / y^p) df/dy) - U'(f)`. -/
def znDefectODE (p : ℕ) (U' f : ℝ → ℝ) (y : ℝ) : ℝ :=
  y ^ (-(p : ℤ)) * deriv (fun s : ℝ ↦ s ^ (-(p : ℤ)) * deriv f s) y - U' (f y)
lemma znDefectODE_def (p : ℕ) (U' f : ℝ → ℝ) :
    znDefectODE p U' f = fun y ↦
      y ^ (-(p : ℤ)) * deriv (fun s : ℝ ↦ s ^ (-(p : ℤ)) * deriv f s) y - U' (f y) := by rfl
@[simp] lemma znDefectODE_apply (p : ℕ) (U' f : ℝ → ℝ) (y : ℝ) :
    znDefectODE p U' f y =
      y ^ (-(p : ℤ)) * deriv (fun s : ℝ ↦ s ^ (-(p : ℤ)) * deriv f s) y - U' (f y) := by rfl

/-- Volume coordinate `s(y) = y^(p + 1) / (p + 1)` straightening `znDefectODE`. -/
def znDefectVolCoord (p : ℕ) (y : ℝ) : ℝ := y ^ (p + 1) / ((p : ℝ) + 1)
lemma znDefectVolCoord_def (p : ℕ) :
    znDefectVolCoord p = fun y : ℝ ↦ y ^ (p + 1) / ((p : ℝ) + 1) := by rfl
@[simp] lemma znDefectVolCoord_apply (p : ℕ) (y : ℝ) :
    znDefectVolCoord p y = y ^ (p + 1) / ((p : ℝ) + 1) := by rfl

private lemma hasDerivAt_znDefectVolCoord (p : ℕ) (y : ℝ) :
    HasDerivAt (znDefectVolCoord p) (y ^ p) y := by
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  rw [znDefectVolCoord_def]
  convert (hasDerivAt_pow (p + 1) y).div_const ((p : ℝ) + 1) using 1
  push_cast; field_simp [hp1]

/-- Substituting `s(y) = y^(p + 1) / (p + 1)` reduces `znDefectODE` identically to the 1D
domain-wall ODE `d²f̃/ds² - U'(f̃(s))` on `y > 0`. -/
theorem znDefectODE_volumeCoord (p : ℕ) (U' ftilde : ℝ → ℝ) {y : ℝ} (hy : 0 < y)
    (hf₁ : ∀ s > 0, DifferentiableAt ℝ ftilde (znDefectVolCoord p s))
    (hf₂ : DifferentiableAt ℝ (deriv ftilde) (znDefectVolCoord p y)) :
    znDefectODE p U' (fun s : ℝ ↦ ftilde (znDefectVolCoord p s)) y =
      deriv (deriv ftilde) (znDefectVolCoord p y) - U' (ftilde (znDefectVolCoord p y)) := by
  have hev : (fun s : ℝ ↦ s ^ (-(p : ℤ)) * deriv (fun t : ℝ ↦ ftilde (znDefectVolCoord p t)) s)
      =ᶠ[𝓝 y] fun s : ℝ ↦ deriv ftilde (znDefectVolCoord p s) := by
    filter_upwards [Ioi_mem_nhds hy] with s (hs : 0 < s)
    have h1 := ((hf₁ s hs).hasDerivAt.comp s (hasDerivAt_znDefectVolCoord p s)).deriv
    simp only [Function.comp_def] at h1
    rw [h1, mul_left_comm, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero p hs.ne'),
      mul_one]
  have hd2 := (hf₂.hasDerivAt.comp y (hasDerivAt_znDefectVolCoord p y)).deriv
  simp only [Function.comp_def] at hd2
  rw [znDefectODE_apply, hev.deriv_eq, hd2, mul_left_comm, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero p hy.ne'), mul_one]

/-- Cosine potential derivative `lam * N * sin (N * f)`. -/
def znCosPotentialDeriv (N : ℕ) (lam f : ℝ) : ℝ := lam * (N : ℝ) * Real.sin ((N : ℝ) * f)
lemma znCosPotentialDeriv_def (N : ℕ) (lam : ℝ) :
    znCosPotentialDeriv N lam = fun f ↦ lam * (N : ℝ) * Real.sin ((N : ℝ) * f) := by rfl
@[simp] lemma znCosPotentialDeriv_apply (N : ℕ) (lam f : ℝ) :
    znCosPotentialDeriv N lam f = lam * (N : ℝ) * Real.sin ((N : ℝ) * f) := by rfl

/-- Derivative of `lam * (1 - cos (N * x))` is `znCosPotentialDeriv N lam f`. -/
theorem deriv_znCosPotential (N : ℕ) (lam f : ℝ) :
    deriv (fun x : ℝ ↦ lam * (1 - Real.cos ((N : ℝ) * x))) f = znCosPotentialDeriv N lam f := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) f := by
    simpa using (hasDerivAt_id' f).const_mul (N : ℝ)
  have hcos : HasDerivAt (fun x : ℝ ↦ lam * (1 - Real.cos ((N : ℝ) * x)))
      (lam * -(-Real.sin ((N : ℝ) * f) * (N : ℝ))) f := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_cos ((N : ℝ) * f)).comp f hlin |>.const_sub 1).const_mul lam
  rw [hcos.deriv, znCosPotentialDeriv_apply]; ring

/-- Exact `N^{1/(p+1)}` scale elimination: for every `p : ℕ` (including `p = 0`), setting
`g(y) = N f(N^{-1/(p+1)} y)` eliminates `N` identically from `znDefectODE`. -/
theorem znDefectODE_scale_elim (p N : ℕ) (hN : 0 < N) (lam : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y)
    (hf₁ : ∀ s > 0, DifferentiableAt ℝ f s)
    (hf₂ : DifferentiableAt ℝ (deriv f) ((N : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) + 1)) * y)) :
    let α : ℝ := (N : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) + 1))
    let g : ℝ → ℝ := fun s ↦ (N : ℝ) * f (α * s)
    znDefectODE p (znCosPotentialDeriv 1 lam) g y =
      (N : ℝ)⁻¹ * znDefectODE p (znCosPotentialDeriv N lam) f (α * y) := by
  intro α g; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hN_pos _; have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα_pow : α ^ ((p : ℤ) + 1) = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_intCast α _]
    have hr : α ^ ((p : ℝ) + 1) = (N : ℝ)⁻¹ := by
      dsimp only [α]
      rw [← Real.rpow_mul hN_pos.le, show -(1 : ℝ) / ((p : ℝ) + 1) * ((p : ℝ) + 1) = -1 by
        field_simp [hp1], Real.rpow_neg_one]
    simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using hr
  have hNα : (N : ℝ) * α = (α ^ (p : ℤ))⁻¹ := eq_inv_of_mul_eq_one_right (by
    calc α ^ (p : ℤ) * ((N : ℝ) * α) = (N : ℝ) * (α ^ (p : ℤ) * α ^ (1 : ℤ)) := by
          rw [zpow_one]; ring
      _ = (N : ℝ) * α ^ ((p : ℤ) + 1) := by rw [← zpow_add₀ hα_ne]
      _ = 1 := by rw [hα_pow, mul_inv_cancel₀ hN_pos.ne'])
  have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ α * t) α s := fun s ↦ by
    simpa using (hasDerivAt_id' s).const_mul α
  let h : ℝ → ℝ := fun u ↦ u ^ (-(p : ℤ)) * deriv f u
  have hev : (fun s : ℝ ↦ s ^ (-(p : ℤ)) * deriv g s) =ᶠ[𝓝 y] fun s : ℝ ↦ h (α * s) := by
    filter_upwards [Ioi_mem_nhds hy] with s (hs : 0 < s)
    have hd_g : deriv g s = (N : ℝ) * (deriv f (α * s) * α) :=
      (((hf₁ (α * s) (mul_pos hα_pos hs)).hasDerivAt.comp s (hlin s)).const_mul (N : ℝ)).deriv
    dsimp only [h]; rw [hd_g, mul_zpow α s (-(p : ℤ)), zpow_neg, zpow_neg]
    calc (s ^ (p : ℤ))⁻¹ * ((N : ℝ) * (deriv f (α * s) * α))
          = ((N : ℝ) * α) * (s ^ (p : ℤ))⁻¹ * deriv f (α * s) := by ring
      _ = (α ^ (p : ℤ))⁻¹ * (s ^ (p : ℤ))⁻¹ * deriv f (α * s) := by rw [hNα]
  have hh_diff : DifferentiableAt ℝ h (α * y) :=
    (hasDerivAt_zpow (-(p : ℤ)) (α * y) (Or.inl (mul_pos hα_pos hy).ne')).differentiableAt.mul hf₂
  have hd_h : deriv (fun s : ℝ ↦ s ^ (-(p : ℤ)) * deriv g s) y = deriv h (α * y) * α := by
    rw [hev.deriv_eq]; exact (hh_diff.hasDerivAt.comp y (hlin y)).deriv
  have hyα : y ^ (-(p : ℤ)) * α = (N : ℝ)⁻¹ * (α * y) ^ (-(p : ℤ)) := by
    calc y ^ (-(p : ℤ)) * α = α ^ ((p : ℤ) + 1) * α ^ (-(p : ℤ)) * y ^ (-(p : ℤ)) := by
          rw [← zpow_add₀ hα_ne, show (p : ℤ) + 1 + -(p : ℤ) = 1 by ring, zpow_one]; ring
      _ = (N : ℝ)⁻¹ * (α * y) ^ (-(p : ℤ)) := by rw [hα_pow, mul_assoc, ← mul_zpow]
  rw [znDefectODE_apply, znDefectODE_apply, hd_h,
    ← mul_assoc (y ^ (-(p : ℤ))) (deriv h (α * y)) α,
    mul_right_comm (y ^ (-(p : ℤ))) (deriv h (α * y)) α, hyα,
    mul_assoc (N : ℝ)⁻¹ ((α * y) ^ (-(p : ℤ))) (deriv h (α * y)), mul_sub]
  congr 1; simp only [g, znCosPotentialDeriv_apply, Nat.cast_one, mul_one, one_mul]
  field_simp [hN_pos.ne']

end TopologicalDefects

section ColemanMerminWagner

/-- Exact monopole-gas fugacity resummation: the factor `1 / 2` in `(ξ / 2)^N` cancels `2` from
`e^{iφ} + e^{-iφ} = 2 cos φ`, yielding `exp (ξ ∫ cos φ)`. -/
theorem monopoleGas_fugacity_resummation {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (ξ : ℝ) {φ : α → ℝ} (hφ : AEStronglyMeasurable φ μ) :
    HasSum (fun N : ℕ ↦ ((ξ / 2 : ℂ) ^ N / N.factorial) *
        (∑ q ∈ ({-1, 1} : Finset ℤ), ∫ x, Complex.exp (Complex.I * (q : ℂ) * (φ x : ℂ)) ∂μ) ^ N)
      (Complex.exp ((ξ : ℂ) * ∫ x, Real.cos (φ x) ∂μ)) := by
  have hint_q : ∀ q : ℤ,
      Integrable (fun x ↦ Complex.exp (Complex.I * (q : ℂ) * (φ x : ℂ))) μ := fun q ↦
    Integrable.of_bound
      ((by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (r : ℂ))).comp_aestronglyMeasurable hφ)
      1 (Filter.Eventually.of_forall fun x ↦ by
        rw [show Complex.I * (q : ℂ) * (φ x : ℂ) = (((q : ℝ) * φ x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have hsum_q : (∑ q ∈ ({-1, 1} : Finset ℤ),
        ∫ x, Complex.exp (Complex.I * (q : ℂ) * (φ x : ℂ)) ∂μ) =
      2 * ((∫ x, Real.cos (φ x) ∂μ : ℝ) : ℂ) := by
    rw [Finset.sum_pair (by norm_num : (-1 : ℤ) ≠ 1), ← integral_add (hint_q (-1)) (hint_q 1)]
    have hpt : (fun x ↦ Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ x : ℂ)) +
          Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (φ x : ℂ))) =
        fun x ↦ ((2 * Real.cos (φ x) : ℝ) : ℂ) := funext fun x ↦ by
      have h2 := Complex.two_cos (φ x : ℂ); push_cast at h2 ⊢
      rw [show Complex.I * (-1 : ℂ) * (φ x : ℂ) = -(φ x : ℂ) * Complex.I by ring,
        show Complex.I * (1 : ℂ) * (φ x : ℂ) = (φ x : ℂ) * Complex.I by ring, add_comm, ← h2]
    rw [hpt, integral_complex_ofReal, integral_const_mul, Complex.ofReal_mul]; simp
  have hterm : (fun N : ℕ ↦ ((ξ / 2 : ℂ) ^ N / N.factorial) *
        (∑ q ∈ ({-1, 1} : Finset ℤ), ∫ x, Complex.exp (Complex.I * (q : ℂ) * (φ x : ℂ)) ∂μ) ^ N) =
      fun N : ℕ ↦ ((ξ : ℂ) * ((∫ x, Real.cos (φ x) ∂μ : ℝ) : ℂ)) ^ N / (N.factorial : ℂ) := by
    ext N; rw [hsum_q, div_pow, mul_pow]
    field_simp [pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0)]; ring
  rw [hterm, Complex.exp_eq_exp_ℂ]
  simpa [Nat.factorial] using
    NormedSpace.expSeries_div_hasSum_exp ((ξ : ℂ) * ((∫ x, Real.cos (φ x) ∂μ : ℝ) : ℂ))

/-- Distinctness of `exp (ξ ∫ cos φ)` and `exp (2 ξ ∫ cos φ)` whenever `ξ ≠ 0` and
`∫ cos φ ≠ 0`. -/
theorem monopoleGas_paper_factor_two_mismatch {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ξ : ℝ} (hξ : ξ ≠ 0) {φ : α → ℝ} (hint : ∫ x, Real.cos (φ x) ∂μ ≠ 0) :
    Complex.exp ((ξ : ℂ) * ∫ x, Real.cos (φ x) ∂μ) ≠
      Complex.exp (2 * (ξ : ℂ) * ∫ x, Real.cos (φ x) ∂μ) := by
  intro heq
  have hre : Real.exp (ξ * ∫ x, Real.cos (φ x) ∂μ) =
      Real.exp (2 * ξ * ∫ x, Real.cos (φ x) ∂μ) :=
    Complex.ofReal_injective (by push_cast; exact heq)
  exact mul_ne_zero hξ hint (by linarith [Real.exp_injective hre])

/-- Monopole-gas sine-Gordon potential `ξ * (1 - cos φ)`. -/
def monopolePotential (ξ φ : ℝ) : ℝ := ξ * (1 - Real.cos φ)
lemma monopolePotential_def (ξ : ℝ) :
    monopolePotential ξ = fun φ ↦ ξ * (1 - Real.cos φ) := by rfl
@[simp] lemma monopolePotential_apply (ξ φ : ℝ) :
    monopolePotential ξ φ = ξ * (1 - Real.cos φ) := by rfl

/-- Trigonometric identity `ξ * (1 - cos φ) = 2 * ξ * sin(φ / 2)^2` and non-negativity for
`0 ≤ ξ`. -/
theorem monopolePotential_eq_two_mul_sq_sin {ξ : ℝ} (hξ : 0 ≤ ξ) (φ : ℝ) :
    monopolePotential ξ φ = 2 * ξ * Real.sin (φ / 2) ^ 2 ∧ 0 ≤ monopolePotential ξ φ := by
  have h := Real.cos_two_mul_eq_one_sub (φ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
  have heq : monopolePotential ξ φ = 2 * ξ * Real.sin (φ / 2) ^ 2 := by
    rw [monopolePotential_apply, h]; ring
  exact ⟨heq, by rw [heq]; positivity⟩

/-- Polyakov mass gap generation and defect-dimension thresholds: for `ξ > 0`,
`monopolePotential ξ` has vanishing slope and strictly positive second derivative `ξ > 0` at
`φ = 0`, while point-like defects occur for `D - p - 2 = 0` (`D ≤ p + 2`, compact `U(1)`) and
`D - p - 1 = 0` (`D ≤ p + 1`, `ℤ_N`). -/
theorem monopoleQuadraticMassPos {ξ : ℝ} (hξ : 0 < ξ) (D p : ℕ) :
    deriv (monopolePotential ξ) 0 = 0 ∧
      deriv (deriv (monopolePotential ξ)) 0 = ξ ∧
      0 < deriv (deriv (monopolePotential ξ)) 0 ∧
      (D - p - 2 = 0 ↔ D ≤ p + 2) ∧
      (D - p - 1 = 0 ↔ D ≤ p + 1) := by
  have hd1 : deriv (monopolePotential ξ) = fun φ ↦ ξ * Real.sin φ := funext fun φ ↦
    (by simpa using ((Real.hasDerivAt_cos φ).const_sub 1).const_mul ξ :
      HasDerivAt (fun x : ℝ ↦ ξ * (1 - Real.cos x)) (ξ * Real.sin φ) φ).deriv
  have h1 : deriv (monopolePotential ξ) 0 = 0 := by
    rw [hd1]; dsimp only; rw [Real.sin_zero, mul_zero]
  have h2 : deriv (deriv (monopolePotential ξ)) 0 = ξ := by
    rw [hd1, ((Real.hasDerivAt_sin 0).const_mul ξ).deriv, Real.cos_zero, mul_one]
  exact ⟨h1, h2, h2.symm ▸ hξ, by omega, by omega⟩

end ColemanMerminWagner

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  areaLawProfile quarticRadialPotential formL2Pairing villainAuxAction
  u1VortexEnergyIntegrand u1VortexODE znDefectTopCharge znDefectODE
  znDefectVolCoord znCosPotentialDeriv monopolePotential

end Papers.arxiv_2507_06555
