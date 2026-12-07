module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Subalgebra
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2503_14450.CircleDiffeomorphisms

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport Vector-Field Flows, Liouville Formula, and Trigonometric Lie-Bracket Generation

This module formalizes under standard Lean axioms the transport operator $\mathcal{T}_f$,
global smooth autonomous flows on $\mathbb{T}$, Liouville's Jacobian formula, the method of
characteristics, and trigonometric Lie-bracket generation from
$\{\partial_x, \sin(x)\partial_x, \sin(2x)\partial_x\}$ for Eugenio Pozzoli and Alessandro
Scagliotti, *Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».IsSmoothPeriodicVec`,
  `Papers.«arxiv-2503.14450».transportOp`,
  `Papers.«arxiv-2503.14450».integral_inner_transportOp_skew`,
  `Papers.«arxiv-2503.14450».autFlowLift`,
  `Papers.«arxiv-2503.14450».deriv_autFlowLift_eq_exp_integral`,
  `Papers.«arxiv-2503.14450».autFlowDiffZero`,
  `Papers.«arxiv-2503.14450».hasDerivAt_halfDensity_autFlowLift`: transport operator
  $\mathcal{T}_f$, skew-symmetry, global smooth autonomous flow $\Phi_f^t$, Liouville's formula,
  and the method of characteristics PDE.
* `Papers.«arxiv-2503.14450».ctrlField`,
  `Papers.«arxiv-2503.14450».vecLieBracket`,
  `Papers.«arxiv-2503.14450».vecLieBracket_cos_sin`,
  `Papers.«arxiv-2503.14450».SmoothPeriodicVec`,
  `Papers.«arxiv-2503.14450».ctrlLieSubalgebra`,
  `Papers.«arxiv-2503.14450».cosMulVec`,
  `Papers.«arxiv-2503.14450».sinMulVec`,
  `Papers.«arxiv-2503.14450».cos_and_sin_nat_mul_mem_ctrlLieSubalgebra`: controlled vector fields
  $g_0, g_1, g_2$, vector-field Lie algebra structure,
  $[\cos(x)\partial_x, \sin(x)\partial_x] = \partial_x$, and generation of all Fourier modes
  $\cos(nx)\partial_x$ and $\sin(nx)\partial_x$.

## Source correspondence

* `main.tex`, Section 2 (lines 244–262).

## Formalization notes

None in the scope of this module.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Papers.arxiv_2503_14450

private lemma contDiff_deriv_infty' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  have hfun : deriv (fun y ↦ f (y + T)) x = deriv f (x + T) := by
    simpa using (deriv_comp_add_const (x := x) f T)
  have hper' : (fun y ↦ f (y + T)) = f := funext hper
  rw [hper'] at hfun
  exact hfun.symm

/-- Smooth $2\pi$-periodic vector field coefficient on $\mathbb{T}$. -/
@[expose] def IsSmoothPeriodicVec (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi)

/-- Explicit definition of `IsSmoothPeriodicVec`. -/
theorem isSmoothPeriodicVec_def (f : ℝ → ℝ) :
    IsSmoothPeriodicVec f = (ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi)) := rfl

/-- Characterization of `IsSmoothPeriodicVec`. -/
@[simp, grind =]
theorem isSmoothPeriodicVec_iff {f : ℝ → ℝ} :
    IsSmoothPeriodicVec f ↔ ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi) := Iff.rfl

private lemma isSmoothPeriodicVec_exists_lip {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ _τ : ℝ, ∀ x y : ℝ, ‖f x - f y‖ ≤ K * ‖x - y‖ := by
  have hper' : Function.Periodic (deriv f) (2 * Real.pi) := periodic_deriv hf.2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (contDiff_deriv_infty' hf.1).continuous.continuousOn
  have hderiv_le (z : ℝ) : ‖deriv f z‖ ≤ max B 0 := by
    have hshift : ∃ m : ℤ, z - m * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨⌊z / (2 * Real.pi)⌋, ?_⟩
      have h1 : (⌊z / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ z :=
        (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
      have h2 : z < ((⌊z / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
      constructor <;> linarith
    obtain ⟨m, hm⟩ := hshift
    have hz_eq : deriv f z = deriv f (z - m * (2 * Real.pi)) := by
      have hp := hper'.zsmul m (z - m * (2 * Real.pi))
      simp only [zsmul_eq_mul, sub_add_cancel] at hp
      exact hp
    rw [hz_eq]
    exact (hB _ hm).trans (le_max_left _ _)
  refine ⟨max B 0, le_max_right _ _, fun _ x y ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hf.1.differentiable (by simp) z)) (fun z _ ↦ hderiv_le z) (mem_univ y)
    (mem_univ x)

/-- First-order skew-symmetric transport operator
$\mathcal{T}_f \psi = f\,\partial_x\psi + \frac{1}{2} f'\,\psi$ on smooth complex functions on
$\mathbb{R}$ (lifting $2\pi$-periodic functions on $\mathbb{T}$). -/
@[expose] def transportOp (f : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (f x : ℂ) * deriv ψ x + (((1 / 2 : ℝ) * deriv f x : ℝ) : ℂ) * ψ x

/-- Explicit definition of `transportOp`. -/
theorem transportOp_def (f : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    transportOp f ψ x = (f x : ℂ) * deriv ψ x + (((1 / 2 : ℝ) * deriv f x : ℝ) : ℂ) * ψ x :=
  rfl

/-- Pointwise evaluation of `transportOp`. -/
@[simp, grind =]
theorem transportOp_apply (f : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    transportOp f ψ x = (f x : ℂ) * deriv ψ x + (((1 / 2 : ℝ) * deriv f x : ℝ) : ℂ) * ψ x :=
  rfl

/-- Formal skew-symmetry of $\mathcal{T}_f$ over a period $[0, 2\pi]$:
$\int_0^{2\pi} \langle \mathcal{T}_f \varphi, \psi \rangle_{\mathbb{C}}\,dx +
\int_0^{2\pi} \langle \varphi, \mathcal{T}_f \psi \rangle_{\mathbb{C}}\,dx = 0$
(with $\langle z, w \rangle_{\mathbb{C}} = \overline{z} w$). -/
theorem integral_inner_transportOp_skew {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f)
    {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφ_per : Function.Periodic φ (2 * Real.pi))
    (hψ_per : Function.Periodic ψ (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..2 * Real.pi, star (transportOp f φ x) * ψ x) +
      (∫ x in (0 : ℝ)..2 * Real.pi, star (φ x) * transportOp f ψ x) = 0 := by
  have hprod : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt (fun y ↦ (f y : ℂ) * star (φ y) * ψ y)
        (star (transportOp f φ x) * ψ x + star (φ x) * transportOp f ψ x) x := by
    intro x _
    have hf' : HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hf.1.differentiable (by simp) x).hasDerivAt
    have hφ' : HasDerivAt (fun y : ℝ ↦ star (φ y)) (star (deriv φ x)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x
        (hφ.differentiable (by simp) x).hasDerivAt
    have hψ' : HasDerivAt ψ (deriv ψ x) x := (hψ.differentiable (by simp) x).hasDerivAt
    have hmul := (hf'.mul hφ').mul hψ'
    refine hmul.congr_deriv ?_
    simp only [transportOp_apply, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
      Pi.mul_apply]
    push_cast
    ring
  have hint_l : IntervalIntegrable (fun x ↦ star (transportOp f φ x) * ψ x) volume 0
      (2 * Real.pi) :=
    ((Complex.continuous_conj.comp
      ((Complex.continuous_ofReal.comp hf.1.continuous).mul
        (contDiff_deriv_infty' hφ).continuous |>.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (contDiff_deriv_infty' hf.1).continuous)).mul hφ.continuous))).mul
      hψ.continuous).intervalIntegrable 0 (2 * Real.pi)
  have hint_r : IntervalIntegrable (fun x ↦ star (φ x) * transportOp f ψ x) volume 0
      (2 * Real.pi) :=
    ((Complex.continuous_conj.comp hφ.continuous).mul
      ((Complex.continuous_ofReal.comp hf.1.continuous).mul
        (contDiff_deriv_infty' hψ).continuous |>.add
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (contDiff_deriv_infty' hf.1).continuous)).mul hψ.continuous))).intervalIntegrable
      0 (2 * Real.pi)
  rw [← intervalIntegral.integral_add hint_l hint_r,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint_l.add hint_r)]
  have h2pi : f (2 * Real.pi) = f 0 := by simpa using hf.2 0
  have hφ2pi : φ (2 * Real.pi) = φ 0 := by simpa using hφ_per 0
  have hψ2pi : ψ (2 * Real.pi) = ψ 0 := by simpa using hψ_per 0
  simp [h2pi, hφ2pi, hψ2pi]

/-- Global autonomous ODE flow $\Phi_f(t, x)$ on $\mathbb{R}$ solving
$\partial_t \Phi_f(t, x) = f(\Phi_f(t, x))$, $\Phi_f(0, x) = x$. -/
@[expose] def autFlowLift (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ODE.nonautFlowGlobal (fun _ y ↦ f y) 0 x t

/-- Defining formula for `autFlowLift`. -/
theorem autFlowLift_def (f : ℝ → ℝ) (t x : ℝ) :
    autFlowLift f t x = ODE.nonautFlowGlobal (fun _ y ↦ f y) 0 x t := rfl

@[simp, grind =]
theorem autFlowLift_zero (f : ℝ → ℝ) (x : ℝ) : autFlowLift f 0 x = x :=
  ODE.nonautFlowGlobal_init (fun _ y ↦ f y) 0 x

private lemma continuous_autFlowVec {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) :
    Continuous (uncurry fun (_ : ℝ) y ↦ f y) :=
  hf.1.continuous.comp continuous_snd

/-- Time ODE along the autonomous flow: $\partial_t \Phi_f(t, x) = f(\Phi_f(t, x))$. -/
theorem hasDerivAt_autFlowLift_time {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t x : ℝ) :
    HasDerivAt (fun s ↦ autFlowLift f s x) (f (autFlowLift f t x)) t :=
  let ⟨_, _, hK⟩ := isSmoothPeriodicVec_exists_lip hf
  ODE.hasDerivAt_nonautFlowGlobal (continuous_autFlowVec hf) hK 0 x t

/-- Uniqueness of integral curves of the autonomous vector field $f$. -/
theorem eq_autFlowLift_of_hasDerivAt {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) {γ : ℝ → ℝ}
    {x₀ : ℝ} (hγ0 : γ 0 = x₀) (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) (t : ℝ) :
    γ t = autFlowLift f t x₀ :=
  let ⟨_, _, hK⟩ := isSmoothPeriodicVec_exists_lip hf
  ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_autFlowVec hf) hK hγ0 hγ t

/-- Group law in time for the autonomous flow: $\Phi_f(s, \Phi_f(t, x)) = \Phi_f(s + t, x)$. -/
theorem autFlowLift_add {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (s t x : ℝ) :
    autFlowLift f s (autFlowLift f t x) = autFlowLift f (s + t) x := by
  let γ : ℝ → ℝ := fun u ↦ autFlowLift f (u + t) x
  have hγ0 : γ 0 = autFlowLift f t x := by simp [γ]
  have hγ (u : ℝ) : HasDerivAt γ (f (γ u)) u := by
    have hc := (hasDerivAt_autFlowLift_time hf (u + t) x).comp_add_const u t
    simpa [γ] using hc
  exact (eq_autFlowLift_of_hasDerivAt hf hγ0 hγ s).symm

/-- Spatial periodicity of the autonomous flow lift: $\Phi_f(t, x + 2\pi) = \Phi_f(t, x) + 2\pi$. -/
theorem autFlowLift_add_two_pi {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t x : ℝ) :
    autFlowLift f t (x + 2 * Real.pi) = autFlowLift f t x + 2 * Real.pi := by
  let γ : ℝ → ℝ := fun s ↦ autFlowLift f s x + 2 * Real.pi
  have hγ0 : γ 0 = x + 2 * Real.pi := by simp [γ]
  have hγ (s : ℝ) : HasDerivAt γ (f (γ s)) s := by
    have hd := (hasDerivAt_autFlowLift_time hf s x).add_const (2 * Real.pi)
    refine hd.congr_deriv ?_
    simp [γ, hf.2 _]
  exact (eq_autFlowLift_of_hasDerivAt hf hγ0 hγ t).symm

/-- Spatial $C^\infty$-smoothness of $x \mapsto \Phi_f(t, x)$ for every fixed $t \in \mathbb{R}$. -/
theorem contDiff_autFlowLift_space {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t : ℝ) :
    ContDiff ℝ ∞ (autFlowLift f t) := by
  obtain ⟨K, hK_nn, hK⟩ := isSmoothPeriodicVec_exists_lip hf
  let a := min 0 t - 1
  let b := max 0 t + 1
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
  have ht : t ∈ Set.Icc a b := ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  have hfun : autFlowLift f t =
      fun x ↦ ODE.nonautFlow (fun _ y ↦ f y) a b 0 x t := funext fun x ↦
    ODE.nonautFlowGlobal_eq_nonautFlow h0 ht (continuous_autFlowVec hf).continuousOn
      (fun τ _ ↦ hK τ) x
  rw [hfun]
  have hiter (k : ℕ) :
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k f p.2) (Set.Icc a b ×ˢ Set.univ) :=
    ((hf.1.continuous_iteratedFDeriv (m := k) (by simp)).comp continuous_snd).continuousOn
  have hder_le (τ : ℝ) (_ : τ ∈ Set.Icc a b) (x : ℝ) : ‖fderiv ℝ f x‖ ≤ K := by
    have hlip : LipschitzWith K.toNNReal f := LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm]
      exact hK 0 y z
    simpa [Real.coe_toNNReal _ hK_nn] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hlip
  exact ODE.contDiff_infty_nonautFlow h0 ht (fun _ _ ↦ hf.1) hiter hder_le

private lemma autFlowLift_continuous_joint {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) :
    Continuous (fun p : ℝ × ℝ ↦ autFlowLift f p.1 p.2) := by
  obtain ⟨K, hK_nn, hK⟩ := isSmoothPeriodicVec_exists_lip hf
  have hcont_t (y : ℝ) : Continuous (fun s ↦ autFlowLift f s y) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_autFlowLift_time hf s y).continuousAt
  refine continuous_iff_continuousAt.mpr fun ⟨s₀, y₀⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hs_cont := (hcont_t y₀).continuousAt (x := s₀)
  rw [Metric.continuousAt_iff] at hs_cont
  obtain ⟨δ₁, hδ₁, hhs⟩ := hs_cont (ε / 2) (half_pos hε)
  set R := |s₀| + 1
  set δ := min δ₁ (min 1 (ε / (2 * (Real.exp (K * R) + 1))))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min one_pos (by positivity))
  refine ⟨δ, hδ, fun {p} hdist ↦ ?_⟩
  rcases p with ⟨s, y⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hs_d : dist s s₀ < δ₁ := hdist.1.trans_le (min_le_left _ _)
  have hs_1 : |s - s₀| ≤ 1 := by
    simpa only [Real.dist_eq] using
      (hdist.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hy_d : |y - y₀| < ε / (2 * (Real.exp (K * R) + 1)) := by
    simpa only [Real.dist_eq] using hdist.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs_R : |s| ≤ R := by linarith [abs_sub_abs_le_abs_sub s s₀]
  let a := min 0 s - 1
  let b := max 0 s + 1
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨by linarith [min_le_left 0 s], by linarith [le_max_left 0 s]⟩
  have hs : s ∈ Set.Icc a b := ⟨by linarith [min_le_right 0 s], by linarith [le_max_right 0 s]⟩
  have hlip : dist (autFlowLift f s y) (autFlowLift f s y₀) ≤ Real.exp (K * |s|) * |y - y₀| := by
    rw [autFlowLift_def, autFlowLift_def,
      ODE.nonautFlowGlobal_eq_nonautFlow h0 hs (continuous_autFlowVec hf).continuousOn
        (fun τ _ ↦ hK τ) y,
      ODE.nonautFlowGlobal_eq_nonautFlow h0 hs (continuous_autFlowVec hf).continuousOn
        (fun τ _ ↦ hK τ) y₀, mul_comm]
    simpa only [sub_zero, Real.dist_eq] using
      ODE.dist_nonautFlow_self_le h0 hs (continuous_autFlowVec hf).continuousOn
        (fun τ _ ↦ hK τ) y y₀
  have hterm1 : dist (autFlowLift f s y) (autFlowLift f s y₀) < ε / 2 := by
    have hexp : Real.exp (K * |s|) ≤ Real.exp (K * R) + 1 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_R hK_nn)).trans (by linarith)
    calc dist (autFlowLift f s y) (autFlowLift f s y₀)
      _ ≤ Real.exp (K * |s|) * |y - y₀| := hlip
      _ ≤ (Real.exp (K * R) + 1) * |y - y₀| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ < (Real.exp (K * R) + 1) * (ε / (2 * (Real.exp (K * R) + 1))) :=
          mul_lt_mul_of_pos_left hy_d (by positivity)
      _ = ε / 2 := by field_simp
  have htri := (dist_triangle (autFlowLift f s y) (autFlowLift f s y₀)
    (autFlowLift f s₀ y₀)).trans_lt (add_lt_add hterm1 (hhs hs_d))
  simpa [add_halves] using htri

private lemma deriv_autFlowLift_space_time_eq {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) :
    ∀ t x : ℝ,
      HasDerivAt (fun s ↦ deriv (autFlowLift f s) x)
        (deriv f (autFlowLift f t x) * deriv (autFlowLift f t) x) t ∧
      deriv (autFlowLift f t) x =
        Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)) := by
  intro t x
  obtain ⟨K, _, hK⟩ := isSmoothPeriodicVec_exists_lip hf
  have hjoint_cont : Continuous (fun p : ℝ × ℝ ↦ autFlowLift f p.1 p.2) :=
    autFlowLift_continuous_joint hf
  have hderiv_joint_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (autFlowLift f p.1) p.2) := by
    refine continuous_iff_continuousAt.mpr fun ⟨s₀, y₀⟩ ↦ ?_
    let a := min 0 s₀ - 1
    let b := max 0 s₀ + 1
    have h0 : (0 : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [min_le_left 0 s₀], by linarith [le_max_left 0 s₀]⟩
    let F_path : ℝ → C(Set.Icc a b, ℝ) := fun y ↦
      ⟨fun r : Set.Icc a b ↦ ODE.nonautFlow (fun _ z ↦ f z) a b 0 y r.1,
        (ODE.continuousOn_nonautFlow h0 (continuous_autFlowVec hf).continuousOn
          (fun τ _ ↦ hK τ) y).comp_continuous continuous_subtype_val fun r ↦ r.2⟩
    have hiter (k : ℕ) : (k : ℕ∞) ≤ (1 : ℕ∞) + 1 →
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k f p.2) (Set.Icc a b ×ˢ Set.univ) :=
      fun _ ↦ ((hf.1.continuous_iteratedFDeriv (m := k) (by simp)).comp continuous_snd).continuousOn
    have hF_smooth : ContDiff ℝ ((1 : ℕ∞) + 1) F_path :=
      ODE.contDiff_nonautFlow_path h0 (continuous_autFlowVec hf).continuousOn
        (fun _ _ ↦ hf.1.of_le (by simp)) hiter (fun τ _ ↦ hK τ)
    let D_path : ℝ → C(Set.Icc a b, ℝ) := fun y ↦ fderiv ℝ F_path y (1 : ℝ)
    have hD_cont : Continuous D_path :=
      (hF_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have hD_eval (y : ℝ) (r : Set.Icc a b) : D_path y r = deriv (autFlowLift f r.1) y := by
      let ev : C(Set.Icc a b, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM (R := ℝ) r
      have hdiff : DifferentiableAt ℝ F_path y := hF_smooth.differentiable (by simp) y
      have hev : HasDerivAt (fun z ↦ autFlowLift f r.1 z) (ev (D_path y)) y := by
        have hcomp : HasFDerivAt (fun z ↦ ev (F_path z)) (ev.comp (fderiv ℝ F_path y)) y :=
          ev.hasFDerivAt.comp y hdiff.hasFDerivAt
        have heq_fun : (fun z ↦ ev (F_path z)) = fun z ↦ autFlowLift f r.1 z := by
          ext z
          exact (ODE.nonautFlowGlobal_eq_nonautFlow h0 r.2
            (continuous_autFlowVec hf).continuousOn (fun τ _ ↦ hK τ) z).symm
        rw [heq_fun] at hcomp
        simpa [D_path, ev] using hcomp.hasDerivAt
      exact hev.deriv.symm
    have hD_joint : Continuous (fun q : Set.Icc a b × ℝ ↦ D_path q.2 q.1) :=
      ContinuousEval.continuous_eval.comp ((hD_cont.comp continuous_snd).prodMk continuous_fst)
    have hnhds : Set.Ioo (s₀ - 1) (s₀ + 1) ×ˢ Set.univ ∈ 𝓝 (s₀, y₀) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩
    have hmem_Icc (s : ℝ) (hs : s ∈ Set.Ioo (s₀ - 1) (s₀ + 1)) : s ∈ Set.Icc a b :=
      ⟨by linarith [min_le_right 0 s₀, hs.1], by linarith [le_max_right 0 s₀, hs.2]⟩
    have hmap_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ D_path p.2 (Set.projIcc a b (h0.1.trans h0.2) p.1)) (s₀, y₀) :=
      (hD_joint.comp (((continuous_projIcc (h := h0.1.trans h0.2)).comp continuous_fst).prodMk
        continuous_snd)).continuousAt
    refine hmap_cont.congr ?_
    filter_upwards [hnhds] with ⟨s, y⟩ ⟨hs, _⟩
    have hsr := hmem_Icc s hs
    rw [Set.projIcc_of_mem (h0.1.trans h0.2) hsr]
    exact hD_eval y ⟨s, hsr⟩
  have hw_eq (s : ℝ) :
      deriv (autFlowLift f s) x =
        1 + ∫ r in (0 : ℝ)..s, deriv f (autFlowLift f r x) * deriv (autFlowLift f r) x := by
    have hΦ_int (r_s : ℝ) (y : ℝ) :
        autFlowLift f r_s y = y + ∫ r in (0 : ℝ)..r_s, f (autFlowLift f r y) := by
      let a' := min 0 r_s - 1
      let b' := max 0 r_s + 1
      have h0' : (0 : ℝ) ∈ Set.Icc a' b' :=
        ⟨by linarith [min_le_left 0 r_s], by linarith [le_max_left 0 r_s]⟩
      have hr' : r_s ∈ Set.Icc a' b' :=
        ⟨by linarith [min_le_right 0 r_s], by linarith [le_max_right 0 r_s]⟩
      have heq := ODE.nonautFlow_eq_integral h0' (continuous_autFlowVec hf).continuousOn
        (fun τ _ ↦ hK τ) y hr'
      rw [← ODE.nonautFlowGlobal_eq_nonautFlow h0' hr'
        (continuous_autFlowVec hf).continuousOn (fun τ _ ↦ hK τ) y] at heq
      refine heq.trans (congrArg (y + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_))
      have hrmem : r ∈ Set.Icc a' b' := Set.uIcc_subset_Icc h0' hr' hr
      exact congrArg f (ODE.nonautFlowGlobal_eq_nonautFlow h0' hrmem
        (continuous_autFlowVec hf).continuousOn (fun τ _ ↦ hK τ) y).symm
    let G : ℝ → ℝ → ℝ := fun y r ↦ f (autFlowLift f r y)
    let G' : ℝ → ℝ → ℝ := fun y r ↦ deriv f (autFlowLift f r y) * deriv (autFlowLift f r) y
    have hG_meas (y : ℝ) : AEStronglyMeasurable (G y) (volume.restrict (Set.uIoc 0 s)) :=
      (hf.1.continuous.comp
        (hjoint_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    have hG_int : IntervalIntegrable (G x) volume 0 s :=
      (hf.1.continuous.comp
        (hjoint_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 s
    have hG'_meas : AEStronglyMeasurable (G' x) (volume.restrict (Set.uIoc 0 s)) :=
      (((contDiff_deriv_infty' hf.1).continuous.comp
        (hjoint_cont.comp (continuous_id.prodMk continuous_const))).mul
        (hderiv_joint_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    have h_diff : ∀ r ∈ Set.uIcc 0 s, ∀ y ∈ Metric.ball x 1,
        HasDerivAt (fun z ↦ G z r) (G' y r) y := fun r _ y _ ↦ by
      have h1 : HasDerivAt (autFlowLift f r) (deriv (autFlowLift f r) y) y :=
        ((contDiff_autFlowLift_space hf r).differentiable (by simp) y).hasDerivAt
      have h2 : HasDerivAt f (deriv f (autFlowLift f r y)) (autFlowLift f r y) :=
        (hf.1.differentiable (by simp) _).hasDerivAt
      exact h2.comp y h1
    have hG'_cont : Continuous (fun p : ℝ × ℝ ↦ G' p.1 p.2) :=
      (((contDiff_deriv_infty' hf.1).continuous.comp
        (hjoint_cont.comp (continuous_snd.prodMk continuous_fst))).mul
        (hderiv_joint_cont.comp (continuous_snd.prodMk continuous_fst)))
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall x 1).prod isCompact_uIcc).exists_bound_of_continuousOn
        hG'_cont.continuousOn
    have h_bound : ∀ᵐ r ∂volume, r ∈ Set.uIoc 0 s → ∀ y ∈ Metric.ball x 1, ‖G' y r‖ ≤ M :=
      Eventually.of_forall fun r hr y hy ↦
        hM (y, r) ⟨Metric.ball_subset_closedBall hy, Set.uIoc_subset_uIcc hr⟩
    have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y ↦ hG_meas y) hG_int hG'_meas h_bound
      intervalIntegrable_const
      (Eventually.of_forall fun r hr y hy ↦ h_diff r (Set.uIoc_subset_uIcc hr) y hy)).2
    have hderiv_Phi : HasDerivAt (fun y ↦ autFlowLift f s y)
        (1 + ∫ r in (0 : ℝ)..s, G' x r) x := by
      have htot := (hasDerivAt_id x).add hderiv_int
      refine htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hΦ_int s y)
    exact hderiv_Phi.deriv
  have hg_cont : Continuous (fun s ↦ deriv f (autFlowLift f s x) * deriv (autFlowLift f s) x) :=
    ((contDiff_deriv_infty' hf.1).continuous.comp
      (hjoint_cont.comp (continuous_id.prodMk continuous_const))).mul
      (hderiv_joint_cont.comp (continuous_id.prodMk continuous_const))
  have hode (s : ℝ) : HasDerivAt (fun r ↦ deriv (autFlowLift f r) x)
      (deriv f (autFlowLift f s x) * deriv (autFlowLift f s) x) s := by
    have hp := (hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (1 : ℝ)
    exact hp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hw_eq r)
  have hquot (s : ℝ) : HasDerivAt
      (fun r ↦ deriv (autFlowLift f r) x *
        Real.exp (-∫ u in (0 : ℝ)..r, deriv f (autFlowLift f u x))) 0 s := by
    have hgc : Continuous (fun u ↦ deriv f (autFlowLift f u x)) :=
      (contDiff_deriv_infty' hf.1).continuous.comp
        (hjoint_cont.comp (continuous_id.prodMk continuous_const))
    have hneg : HasDerivAt
        (fun r ↦ Real.exp (-∫ u in (0 : ℝ)..r, deriv f (autFlowLift f u x)))
        (-(deriv f (autFlowLift f s x)) *
          Real.exp (-∫ u in (0 : ℝ)..s, deriv f (autFlowLift f u x))) s := by
      simpa [mul_comm] using (hgc.integral_hasStrictDerivAt 0 s).hasDerivAt.neg.exp
    exact ((hode s).mul hneg).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hquot s).differentiableAt) (fun s ↦ (hquot s).deriv) t 0
  have h0_val : deriv (autFlowLift f 0) x *
      Real.exp (-∫ u in (0 : ℝ)..0, deriv f (autFlowLift f u x)) = 1 := by
    have h0_id : autFlowLift f 0 = id := funext (autFlowLift_zero f)
    simp [h0_id]
  rw [h0_val] at hconst
  have hfin : deriv (autFlowLift f t) x =
      Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)) := by
    calc deriv (autFlowLift f t) x
      _ = (deriv (autFlowLift f t) x *
            Real.exp (-∫ u in (0 : ℝ)..t, deriv f (autFlowLift f u x))) *
            Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = 1 * Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)) := by rw [hconst]
      _ = Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)) := one_mul _
  exact ⟨hode t, hfin⟩

/-- Variational ODE for the spatial derivative and **Liouville's Jacobian formula**:
$\partial_x \Phi_f(t, x) = \exp\!\bigl(\int_0^t f'(\Phi_f(s, x))\,ds\bigr) > 0$. -/
theorem deriv_autFlowLift_eq_exp_integral {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t x : ℝ) :
    deriv (autFlowLift f t) x =
      Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)) :=
  (deriv_autFlowLift_space_time_eq hf t x).2

/-- Global autonomous flow diffeomorphism $\Phi_f^t \in \mathrm{Diff}^0(\mathbb{T})$ for every
smooth $2\pi$-periodic vector field $f$ and every $t \in \mathbb{R}$. -/
def autFlowDiffZero {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t : ℝ) : DiffZero :=
  diffZeroOfLift (autFlowLift f t) (contDiff_autFlowLift_space hf t)
    (autFlowLift_add_two_pi hf t) (fun x ↦ by
      rw [deriv_autFlowLift_eq_exp_integral hf t x]
      exact Real.exp_pos _)

@[simp, grind =]
theorem autFlowDiffZero_coe {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t x : ℝ) :
    (autFlowDiffZero hf t).1 (x : Torus1) = (autFlowLift f t x : Torus1) :=
  diffZeroOfLift_apply_coe _ _ _ _ x

@[simp, grind =]
theorem jacobianDiffZero_autFlowDiffZero_coe {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t x : ℝ) :
    jacobianDiffZero (autFlowDiffZero hf t) (x : Torus1) = deriv (autFlowLift f t) x :=
  jacobianDiffZero_diffZeroOfLift_coe _ _ _ _ x

@[simp]
theorem autFlowDiffZero_zero {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) :
    autFlowDiffZero hf 0 = 1 := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  simp [autFlowLift_zero]

/-- One-parameter group homomorphism law $\Phi_f^{s+t} = \Phi_f^s \circ \Phi_f^t$ in
$\mathrm{Diff}^0(\mathbb{T})$. -/
theorem autFlowDiffZero_add {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (s t : ℝ) :
    autFlowDiffZero hf (s + t) = autFlowDiffZero hf s * autFlowDiffZero hf t := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change (autFlowDiffZero hf (s + t)).1 (x : Torus1) =
    (autFlowDiffZero hf s).1 ((autFlowDiffZero hf t).1 (x : Torus1))
  rw [autFlowDiffZero_coe, autFlowDiffZero_coe, autFlowDiffZero_coe, autFlowLift_add hf s t x]

/-- **Method of characteristics**: for any smooth vector field $f$, smooth periodic profile
$\psi_0 \colon \mathbb{R} \to \mathbb{C}$, and $(t, x) \in \mathbb{R}^2$, the half-density
pullback $\psi(t, x) := (\partial_x \Phi_f^t(x))^{1/2}\,\psi_0(\Phi_f^t(x))$ satisfies
$\partial_t \psi(t, x) = (\mathcal{T}_f \psi(t, \cdot))(x) =
f(x)\,\partial_x\psi(t, x) + \frac{1}{2} f'(x)\,\psi(t, x)$. -/
theorem hasDerivAt_halfDensity_autFlowLift {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f)
    {ψ₀ : ℝ → ℂ} (hψ₀ : ContDiff ℝ ∞ ψ₀) (t x : ℝ) :
    let ψ : ℝ → ℝ → ℂ := fun s y ↦
      ((deriv (autFlowLift f s) y).sqrt : ℂ) * ψ₀ (autFlowLift f s y)
    HasDerivAt (fun s ↦ ψ s x) (transportOp f (ψ t) x) t := by
  intro ψ
  have hJ_pos (y : ℝ) : 0 < deriv (autFlowLift f t) y := by
    rw [deriv_autFlowLift_eq_exp_integral hf t y]
    exact Real.exp_pos _
  have hJ_smooth : ContDiff ℝ ∞ (deriv (autFlowLift f t)) :=
    contDiff_deriv_infty' (contDiff_autFlowLift_space hf t)
  have hJ_deriv_x : HasDerivAt (fun y ↦ (deriv (autFlowLift f t) y).sqrt)
      (deriv (deriv (autFlowLift f t)) x / (2 * (deriv (autFlowLift f t) x).sqrt)) x :=
    ((hJ_smooth.differentiable (by simp) x).hasDerivAt).sqrt (hJ_pos x).ne'
  have hψ₀_comp_x : HasDerivAt (fun y ↦ ψ₀ (autFlowLift f t y))
      (deriv (autFlowLift f t) x • deriv ψ₀ (autFlowLift f t x)) x :=
    (hψ₀.differentiable (by simp) _).hasDerivAt.scomp x
      ((contDiff_autFlowLift_space hf t).differentiable (by simp) x).hasDerivAt
  have hψ_space : HasDerivAt (ψ t)
      (((deriv (deriv (autFlowLift f t)) x / (2 * (deriv (autFlowLift f t) x).sqrt) : ℝ) : ℂ) *
          ψ₀ (autFlowLift f t x) +
        ((deriv (autFlowLift f t) x).sqrt : ℂ) *
          (deriv (autFlowLift f t) x • deriv ψ₀ (autFlowLift f t x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hJ_deriv_x).mul hψ₀_comp_x
  have hflow_comm (y : ℝ) :
      f (autFlowLift f t y) = deriv (autFlowLift f t) y * f y := by
    have hcomp : (fun u ↦ autFlowLift f (u + t) y) = fun u ↦ autFlowLift f t (autFlowLift f u y) :=
      funext fun u ↦ by rw [autFlowLift_add hf t u y, add_comm]
    have hL : HasDerivAt (fun u ↦ autFlowLift f (u + t) y) (f (autFlowLift f t y)) 0 := by
      have hc := (hasDerivAt_autFlowLift_time hf (0 + t) y).comp_add_const 0 t
      simpa using hc
    have hR : HasDerivAt (fun u ↦ autFlowLift f t (autFlowLift f u y))
        (deriv (autFlowLift f t) y * f y) 0 := by
      have h1 : HasDerivAt (autFlowLift f t) (deriv (autFlowLift f t) y) y :=
        ((contDiff_autFlowLift_space hf t).differentiable (by simp) y).hasDerivAt
      have h2 := hasDerivAt_autFlowLift_time hf 0 y
      have h1' : HasDerivAt (autFlowLift f t) (deriv (autFlowLift f t) (autFlowLift f 0 y))
          (autFlowLift f 0 y) := by
        simpa [autFlowLift_zero] using h1
      have hc := h1'.scomp 0 h2
      change HasDerivAt (fun u ↦ autFlowLift f t (autFlowLift f u y))
        (f (autFlowLift f 0 y) * deriv (autFlowLift f t) (autFlowLift f 0 y)) 0 at hc
      simpa [autFlowLift_zero, mul_comm] using hc
    rw [← hcomp] at hR
    exact hL.unique hR
  have hflow_comm_deriv :
      deriv f (autFlowLift f t x) * deriv (autFlowLift f t) x =
        deriv (deriv (autFlowLift f t)) x * f x + deriv (autFlowLift f t) x * deriv f x := by
    have hL : HasDerivAt (fun y ↦ f (autFlowLift f t y))
        (deriv f (autFlowLift f t x) * deriv (autFlowLift f t) x) x :=
      (hf.1.differentiable (by simp) _).hasDerivAt.comp x
        ((contDiff_autFlowLift_space hf t).differentiable (by simp) x).hasDerivAt
    have hR : HasDerivAt (fun y ↦ deriv (autFlowLift f t) y * f y)
        (deriv (deriv (autFlowLift f t)) x * f x + deriv (autFlowLift f t) x * deriv f x) x :=
      ((hJ_smooth.differentiable (by simp) x).hasDerivAt).mul
        (hf.1.differentiable (by simp) x).hasDerivAt
    rw [show (fun y ↦ f (autFlowLift f t y)) = fun y ↦ deriv (autFlowLift f t) y * f y from
      funext hflow_comm] at hL
    exact hL.unique hR
  have hJ_time := (deriv_autFlowLift_space_time_eq hf t x).1
  have hJ_time_sqrt : HasDerivAt (fun s ↦ (deriv (autFlowLift f s) x).sqrt)
      ((deriv f (autFlowLift f t x) * deriv (autFlowLift f t) x) /
        (2 * (deriv (autFlowLift f t) x).sqrt)) t :=
    hJ_time.sqrt (hJ_pos x).ne'
  have hψ₀_time : HasDerivAt (fun s ↦ ψ₀ (autFlowLift f s x))
      (f (autFlowLift f t x) • deriv ψ₀ (autFlowLift f t x)) t :=
    (hψ₀.differentiable (by simp) _).hasDerivAt.scomp t (hasDerivAt_autFlowLift_time hf t x)
  have hψ_time := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hJ_time_sqrt).mul hψ₀_time
  refine hψ_time.congr_deriv ?_
  rw [transportOp_apply, hψ_space.deriv, hflow_comm x, hflow_comm_deriv]
  have hs_ne : (deriv (autFlowLift f t) x).sqrt ≠ 0 := (Real.sqrt_pos.mpr (hJ_pos x)).ne'
  have hsq : (deriv (autFlowLift f t) x).sqrt * (deriv (autFlowLift f t) x).sqrt =
      deriv (autFlowLift f t) x := Real.mul_self_sqrt (hJ_pos x).le
  set sJ := (deriv (autFlowLift f t) x).sqrt
  have h_num : deriv (autFlowLift f t) x = sJ * sJ := hsq.symm
  dsimp only [ψ, Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul]
  rw [show (deriv (autFlowLift f t) x).sqrt = sJ from rfl, h_num]
  push_cast
  field_simp [hs_ne]
  ring

/-- The three controlled smooth $2\pi$-periodic vector fields on $\mathbb{T}$:
`ctrlField 0 x = 1` ($\partial_x$),
`ctrlField 1 x = sin x` ($\sin(x)\partial_x$),
`ctrlField 2 x = sin (2 * x)` ($\sin(2x)\partial_x$). -/
@[expose] def ctrlField : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun x ↦ Real.sin x
  | 2 => fun x ↦ Real.sin (2 * x)

@[simp]
theorem ctrlField_zero (x : ℝ) : ctrlField 0 x = 1 := rfl

@[simp]
theorem ctrlField_one (x : ℝ) : ctrlField 1 x = Real.sin x := rfl

@[simp]
theorem ctrlField_two (x : ℝ) : ctrlField 2 x = Real.sin (2 * x) := rfl

theorem isSmoothPeriodicVec_ctrlField (i : Fin 3) : IsSmoothPeriodicVec (ctrlField i) := by
  fin_cases i
  · exact ⟨contDiff_const, fun _ ↦ rfl⟩
  · exact ⟨Real.contDiff_sin, Real.sin_periodic⟩
  · refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun x ↦ ?_⟩
    change Real.sin (2 * (x + 2 * Real.pi)) = Real.sin (2 * x)
    have h : 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.sin_add_nat_mul_two_pi]

/-- Vector-field Lie bracket $[f\partial_x, g\partial_x] = (f g' - g f')\partial_x$. -/
@[expose] def vecLieBracket (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x * deriv g x - g x * deriv f x

@[simp, grind =]
theorem vecLieBracket_apply (f g : ℝ → ℝ) (x : ℝ) :
    vecLieBracket f g x = f x * deriv g x - g x * deriv f x := rfl

/-- Skew-symmetry of `vecLieBracket`. -/
theorem vecLieBracket_self (f : ℝ → ℝ) : vecLieBracket f f = 0 := by
  ext x
  simp [vecLieBracket]

/-- Jacobi identity for `vecLieBracket` on $C^\infty$ functions. -/
theorem vecLieBracket_jacobi {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) :
    vecLieBracket f (vecLieBracket g h) + vecLieBracket g (vecLieBracket h f) +
      vecLieBracket h (vecLieBracket f g) = 0 := by
  ext x
  have hf1 : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hg1 : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hh1 : DifferentiableAt ℝ h x := hh.differentiable (by simp) x
  have hf2 : DifferentiableAt ℝ (deriv f) x := (contDiff_deriv_infty' hf).differentiable (by simp) x
  have hg2 : DifferentiableAt ℝ (deriv g) x := (contDiff_deriv_infty' hg).differentiable (by simp) x
  have hh2 : DifferentiableAt ℝ (deriv h) x := (contDiff_deriv_infty' hh).differentiable (by simp) x
  have dgh : deriv (vecLieBracket g h) x = g x * deriv (deriv h) x - h x * deriv (deriv g) x := by
    have hd := ((hg1.hasDerivAt.mul hh2.hasDerivAt).sub (hh1.hasDerivAt.mul hg2.hasDerivAt)).deriv
    change deriv (fun y ↦ g y * deriv h y - h y * deriv g y) x = _
    rw [show (fun y ↦ g y * deriv h y - h y * deriv g y) = g * deriv h - h * deriv g from rfl, hd]
    ring
  have dhf : deriv (vecLieBracket h f) x = h x * deriv (deriv f) x - f x * deriv (deriv h) x := by
    have hd := ((hh1.hasDerivAt.mul hf2.hasDerivAt).sub (hf1.hasDerivAt.mul hh2.hasDerivAt)).deriv
    change deriv (fun y ↦ h y * deriv f y - f y * deriv h y) x = _
    rw [show (fun y ↦ h y * deriv f y - f y * deriv h y) = h * deriv f - f * deriv h from rfl, hd]
    ring
  have dfg : deriv (vecLieBracket f g) x = f x * deriv (deriv g) x - g x * deriv (deriv f) x := by
    have hd := ((hf1.hasDerivAt.mul hg2.hasDerivAt).sub (hg1.hasDerivAt.mul hf2.hasDerivAt)).deriv
    change deriv (fun y ↦ f y * deriv g y - g y * deriv f y) x = _
    rw [show (fun y ↦ f y * deriv g y - g y * deriv f y) = f * deriv g - g * deriv f from rfl, hd]
    ring
  simp only [Pi.add_apply, Pi.zero_apply, vecLieBracket_apply, dgh, dhf, dfg]
  ring

/-- The explicit identity $[\cos(x)\partial_x, \sin(x)\partial_x] = \partial_x$. -/
theorem vecLieBracket_cos_sin : vecLieBracket Real.cos Real.sin = fun _ ↦ 1 := by
  ext x
  simp only [vecLieBracket_apply, Real.deriv_sin, Real.deriv_cos]
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Smooth $2\pi$-periodic vector fields on $\mathbb{T}$, bundled as a real Lie algebra under
pointwise addition/scaling and `vecLieBracket`. -/
structure SmoothPeriodicVec where
  /-- Underlying real-valued coefficient function on $\mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Smoothness of the coefficient function on $\mathbb{R}$. -/
  smooth' : ContDiff ℝ ∞ toFun
  /-- $2\pi$-periodicity of the coefficient function. -/
  periodic' : Function.Periodic toFun (2 * Real.pi)

instance : CoeFun SmoothPeriodicVec (fun _ ↦ ℝ → ℝ) where
  coe := SmoothPeriodicVec.toFun

@[ext]
theorem SmoothPeriodicVec.ext {u v : SmoothPeriodicVec} (h : ∀ x, u x = v x) : u = v := by
  cases u; cases v; simp only [SmoothPeriodicVec.mk.injEq]; exact funext h

instance : Add SmoothPeriodicVec where
  add u v := ⟨u + v, u.smooth'.add v.smooth', u.periodic'.add v.periodic'⟩

instance : Zero SmoothPeriodicVec where
  zero := ⟨0, contDiff_const, fun _ ↦ rfl⟩

instance : Neg SmoothPeriodicVec where
  neg u := ⟨-u, u.smooth'.neg, fun x ↦ by simp [u.periodic' x]⟩

instance : Sub SmoothPeriodicVec where
  sub u v := ⟨u - v, u.smooth'.sub v.smooth', u.periodic'.sub v.periodic'⟩

instance : SMul ℝ SmoothPeriodicVec where
  smul c u := ⟨fun x ↦ c * u x, contDiff_const.mul u.smooth', fun x ↦ by simp [u.periodic' x]⟩

@[simp] theorem SmoothPeriodicVec.add_apply (u v : SmoothPeriodicVec) (x : ℝ) :
    (u + v : SmoothPeriodicVec) x = u x + v x := rfl

@[simp] theorem SmoothPeriodicVec.zero_apply (x : ℝ) :
    (0 : SmoothPeriodicVec) x = 0 := rfl

@[simp] theorem SmoothPeriodicVec.neg_apply (u : SmoothPeriodicVec) (x : ℝ) :
    (-u : SmoothPeriodicVec) x = -u x := rfl

@[simp] theorem SmoothPeriodicVec.sub_apply (u v : SmoothPeriodicVec) (x : ℝ) :
    (u - v : SmoothPeriodicVec) x = u x - v x := rfl

@[simp] theorem SmoothPeriodicVec.smul_apply (c : ℝ) (u : SmoothPeriodicVec) (x : ℝ) :
    (c • u : SmoothPeriodicVec) x = c * u x := rfl

instance : AddCommGroup SmoothPeriodicVec where
  add_assoc _ _ _ := SmoothPeriodicVec.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := SmoothPeriodicVec.ext fun _ ↦ zero_add _
  add_zero _ := SmoothPeriodicVec.ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := SmoothPeriodicVec.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := SmoothPeriodicVec.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := SmoothPeriodicVec.ext fun _ ↦ sub_eq_add_neg _ _

instance : Module ℝ SmoothPeriodicVec where
  one_smul _ := SmoothPeriodicVec.ext fun _ ↦ one_mul _
  mul_smul _ _ _ := SmoothPeriodicVec.ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := SmoothPeriodicVec.ext fun _ ↦ mul_zero _
  smul_add _ _ _ := SmoothPeriodicVec.ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := SmoothPeriodicVec.ext fun _ ↦ add_mul _ _ _
  zero_smul _ := SmoothPeriodicVec.ext fun _ ↦ zero_mul _

instance : Bracket SmoothPeriodicVec SmoothPeriodicVec where
  bracket u v :=
    ⟨vecLieBracket u v,
      (u.smooth'.mul (contDiff_infty_iff_deriv.mp v.smooth').2).sub
        (v.smooth'.mul (contDiff_infty_iff_deriv.mp u.smooth').2),
      fun x ↦ by
        change u (x + 2 * Real.pi) * deriv v (x + 2 * Real.pi) -
            v (x + 2 * Real.pi) * deriv u (x + 2 * Real.pi) =
          u x * deriv v x - v x * deriv u x
        rw [u.periodic' x, v.periodic' x, periodic_deriv u.periodic' x,
          periodic_deriv v.periodic' x]⟩

@[simp] theorem SmoothPeriodicVec.lie_apply (u v : SmoothPeriodicVec) (x : ℝ) :
    (⁅u, v⁆ : SmoothPeriodicVec) x = vecLieBracket u v x := rfl

instance : LieRing SmoothPeriodicVec where
  add_lie u v w := SmoothPeriodicVec.ext fun x ↦ by
    change vecLieBracket (u + v) w x = vecLieBracket u w x + vecLieBracket v w x
    have hd : deriv (u.toFun + v.toFun) x = deriv u x + deriv v x :=
      deriv_add (u.smooth'.differentiable (by simp) x) (v.smooth'.differentiable (by simp) x)
    simp only [vecLieBracket_apply, Pi.add_apply]
    rw [hd]; ring
  lie_add u v w := SmoothPeriodicVec.ext fun x ↦ by
    change vecLieBracket u (v + w) x = vecLieBracket u v x + vecLieBracket u w x
    have hd : deriv (v.toFun + w.toFun) x = deriv v x + deriv w x :=
      deriv_add (v.smooth'.differentiable (by simp) x) (w.smooth'.differentiable (by simp) x)
    simp only [vecLieBracket_apply, Pi.add_apply]
    rw [hd]; ring
  lie_self u := SmoothPeriodicVec.ext fun x ↦ by
    change vecLieBracket u u x = 0
    simp [vecLieBracket]
  leibniz_lie u v w := SmoothPeriodicVec.ext fun x ↦ by
    have hj := congrFun (vecLieBracket_jacobi u.smooth' v.smooth' w.smooth') x
    change vecLieBracket u (vecLieBracket v w) x =
      vecLieBracket (vecLieBracket u v) w x + vecLieBracket v (vecLieBracket u w) x
    have hs1 : vecLieBracket (vecLieBracket u v) w x = -vecLieBracket w (vecLieBracket u v) x := by
      simp only [vecLieBracket_apply]; ring
    have hs2 : vecLieBracket v (vecLieBracket u w) x = -vecLieBracket v (vecLieBracket w u) x := by
      have hd : deriv (vecLieBracket u w) x = -deriv (vecLieBracket w u) x := by
        have hneg : vecLieBracket u w = -vecLieBracket w u := by
          ext y; simp [vecLieBracket_apply]
        rw [hneg, deriv.neg]
      simp only [vecLieBracket_apply]
      rw [hd]
      change v x * -deriv (vecLieBracket w u) x -
          (u x * deriv w x - w x * deriv u x) * deriv v x =
        -(v x * deriv (vecLieBracket w u) x -
          (w x * deriv u x - u x * deriv w x) * deriv v x)
      ring
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    linarith

instance : LieAlgebra ℝ SmoothPeriodicVec where
  lie_smul c u v := SmoothPeriodicVec.ext fun x ↦ by
    change vecLieBracket u (fun y ↦ c * v y) x = c * vecLieBracket u v x
    have hd : deriv (fun y ↦ c * v y) x = c * deriv v x :=
      deriv_const_mul c (v.smooth'.differentiable (by simp) x)
    simp only [vecLieBracket_apply]
    rw [hd]; ring

/-- The three controlled generators $g_0, g_1, g_2$ as elements of `SmoothPeriodicVec`. -/
def ctrlVec (i : Fin 3) : SmoothPeriodicVec :=
  ⟨ctrlField i, (isSmoothPeriodicVec_ctrlField i).1, (isSmoothPeriodicVec_ctrlField i).2⟩

@[simp] theorem ctrlVec_apply (i : Fin 3) (x : ℝ) : ctrlVec i x = ctrlField i x := by rfl

/-- The real Lie subalgebra of `SmoothPeriodicVec` generated by the three controlled fields
`{\partial_x, \sin(x)\partial_x, \sin(2x)\partial_x}`. -/
def ctrlLieSubalgebra : LieSubalgebra ℝ SmoothPeriodicVec :=
  LieSubalgebra.lieSpan ℝ SmoothPeriodicVec (Set.range ctrlVec)

/-- Every controlled generator $g_i$ ($i \in \{0, 1, 2\}$) belongs to `ctrlLieSubalgebra`. -/
@[simp] theorem ctrlVec_mem_ctrlLieSubalgebra (i : Fin 3) : ctrlVec i ∈ ctrlLieSubalgebra :=
  LieSubalgebra.subset_lieSpan (Set.mem_range_self i)

/-- Universal property of `ctrlLieSubalgebra` as the Lie subalgebra generated by `ctrlVec`. -/
theorem ctrlLieSubalgebra_le_iff (K : LieSubalgebra ℝ SmoothPeriodicVec) :
    ctrlLieSubalgebra ≤ K ↔ ∀ i : Fin 3, ctrlVec i ∈ K :=
  LieSubalgebra.lieSpan_le.trans Set.range_subset_iff

/-- Cosine Fourier mode vector field $\cos(nx)\partial_x$ in `SmoothPeriodicVec`. -/
def cosMulVec (n : ℕ) : SmoothPeriodicVec :=
  ⟨fun x ↦ Real.cos (n * x),
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id),
    fun x ↦ by
      dsimp
      rw [mul_add, mul_comm (n : ℝ) (2 * Real.pi), mul_comm (n : ℝ) x]
      simpa [mul_comm] using Real.cos_add_nat_mul_two_pi (x * n) n⟩

@[simp] theorem cosMulVec_apply (n : ℕ) (x : ℝ) : cosMulVec n x = Real.cos (n * x) := by rfl

/-- Sine Fourier mode vector field $\sin(nx)\partial_x$ in `SmoothPeriodicVec`. -/
def sinMulVec (n : ℕ) : SmoothPeriodicVec :=
  ⟨fun x ↦ Real.sin (n * x),
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id),
    fun x ↦ by
      dsimp
      rw [mul_add, mul_comm (n : ℝ) (2 * Real.pi), mul_comm (n : ℝ) x]
      simpa [mul_comm] using Real.sin_add_nat_mul_two_pi (x * n) n⟩

@[simp] theorem sinMulVec_apply (n : ℕ) (x : ℝ) : sinMulVec n x = Real.sin (n * x) := by rfl

private lemma bracket_const_cosMulVec (n : ℕ) :
    ⁅ctrlVec 0, cosMulVec n⁆ = (- (n : ℝ)) • sinMulVec n := by
  ext x
  change vecLieBracket (fun _ ↦ 1) (fun y ↦ Real.cos (n * y)) x = - (n : ℝ) * Real.sin (n * x)
  have hd : deriv (fun y ↦ Real.cos ((n : ℝ) * y)) x = -(n : ℝ) * Real.sin (n * x) := by
    have h := (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
      (by simpa using ((hasDerivAt_id x).const_mul (n : ℝ)))
    rw [show (fun y ↦ Real.cos ((n : ℝ) * y)) = Real.cos ∘ fun y ↦ (n : ℝ) * y from rfl, h.deriv]
    ring
  simp [vecLieBracket_apply, hd]

private lemma bracket_const_sinMulVec (n : ℕ) :
    ⁅ctrlVec 0, sinMulVec n⁆ = (n : ℝ) • cosMulVec n := by
  ext x
  change vecLieBracket (fun _ ↦ 1) (fun y ↦ Real.sin (n * y)) x = (n : ℝ) * Real.cos (n * x)
  have hd : deriv (fun y ↦ Real.sin ((n : ℝ) * y)) x = (n : ℝ) * Real.cos (n * x) := by
    have h := (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x
      (by simpa using ((hasDerivAt_id x).const_mul (n : ℝ)))
    rw [show (fun y ↦ Real.sin ((n : ℝ) * y)) = Real.sin ∘ fun y ↦ (n : ℝ) * y from rfl, h.deriv]
    ring
  simp [vecLieBracket_apply, hd]

private lemma bracket_sin_cos_mode (n : ℕ) (hn : 1 ≤ n) :
    ⁅sinMulVec 1, cosMulVec n⁆ =
      ((((n : ℝ) - 1) / 2 : ℝ)) • cosMulVec (n + 1) -
        ((((n : ℝ) + 1) / 2 : ℝ)) • cosMulVec (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  ext x
  change vecLieBracket (fun y ↦ Real.sin ((1 : ℕ) * y))
      (fun y ↦ Real.cos (((m + 1 : ℕ) : ℝ) * y)) x =
    ((((m + 1 : ℕ) : ℝ) - 1) / 2) * Real.cos (((m + 2 : ℕ) : ℝ) * x) -
      ((((m + 1 : ℕ) : ℝ) + 1) / 2) * Real.cos ((m : ℝ) * x)
  have hd : deriv (fun y ↦ Real.cos (((m + 1 : ℕ) : ℝ) * y)) x =
      -((m + 1 : ℕ) : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * x) := by
    have h := (Real.hasDerivAt_cos (((m + 1 : ℕ) : ℝ) * x)).comp x
      (by simpa using ((hasDerivAt_id x).const_mul ((m + 1 : ℕ) : ℝ)))
    rw [show (fun y ↦ Real.cos (((m + 1 : ℕ) : ℝ) * y)) =
        Real.cos ∘ fun y ↦ ((m + 1 : ℕ) : ℝ) * y from rfl, h.deriv]
    push_cast
    ring
  simp only [Nat.cast_one, one_mul, vecLieBracket_apply, hd, Real.deriv_sin]
  have h1 : Real.cos (((m + 2 : ℕ) : ℝ) * x) =
      Real.cos (((m + 1 : ℕ) : ℝ) * x) * Real.cos x -
        Real.sin (((m + 1 : ℕ) : ℝ) * x) * Real.sin x := by
    have ha : ((m + 2 : ℕ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
    rw [ha, Real.cos_add]
  have h2 : Real.cos ((m : ℝ) * x) =
      Real.cos (((m + 1 : ℕ) : ℝ) * x) * Real.cos x +
        Real.sin (((m + 1 : ℕ) : ℝ) * x) * Real.sin x := by
    have hb : (m : ℝ) * x = ((m + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
    rw [hb, Real.cos_sub]
  rw [h1, h2]
  ring

/-- All cosine and sine Fourier vector fields $\cos(nx)\partial_x$ and $\sin(nx)\partial_x$
($n \in \mathbb{N}$) lie in `ctrlLieSubalgebra`. -/
theorem cos_and_sin_nat_mul_mem_ctrlLieSubalgebra (n : ℕ) :
    cosMulVec n ∈ ctrlLieSubalgebra ∧ sinMulVec n ∈ ctrlLieSubalgebra := by
  have h0_mem : cosMulVec 0 ∈ ctrlLieSubalgebra := by
    have heq : cosMulVec 0 = ctrlVec 0 := by ext y; simp [cosMulVec, ctrlVec]
    rw [heq]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self 0)
  have hs0_mem : sinMulVec 0 ∈ ctrlLieSubalgebra := by
    have heq : sinMulVec 0 = 0 := by
      ext y
      change Real.sin ((0 : ℕ) * y) = 0
      simp
    rw [heq]
    exact ctrlLieSubalgebra.zero_mem
  have hs1_mem : sinMulVec 1 ∈ ctrlLieSubalgebra := by
    have heq : sinMulVec 1 = ctrlVec 1 := by ext y; simp [sinMulVec, ctrlVec]
    rw [heq]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self 1)
  have hc1_mem : cosMulVec 1 ∈ ctrlLieSubalgebra := by
    have hbr := bracket_const_sinMulVec 1
    simp only [Nat.cast_one, one_smul] at hbr
    rw [← hbr]
    exact ctrlLieSubalgebra.lie_mem (LieSubalgebra.subset_lieSpan (Set.mem_range_self 0)) hs1_mem
  have hs2_mem : sinMulVec 2 ∈ ctrlLieSubalgebra := by
    have heq : sinMulVec 2 = ctrlVec 2 := by
      ext y
      change Real.sin ((2 : ℕ) * y) = Real.sin (2 * y)
      norm_num
    rw [heq]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self 2)
  have hc2_mem : cosMulVec 2 ∈ ctrlLieSubalgebra := by
    have hbr := bracket_const_sinMulVec 2
    have hmem : ((2 : ℝ) • cosMulVec 2) ∈ ctrlLieSubalgebra := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← hbr]
      exact ctrlLieSubalgebra.lie_mem (LieSubalgebra.subset_lieSpan (Set.mem_range_self 0)) hs2_mem
    simpa [smul_smul] using ctrlLieSubalgebra.smul_mem (1 / 2 : ℝ) hmem
  have hstrong : ∀ k : ℕ, cosMulVec k ∈ ctrlLieSubalgebra ∧ sinMulVec k ∈ ctrlLieSubalgebra := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | k
      · exact ⟨h0_mem, hs0_mem⟩
      · exact ⟨hc1_mem, hs1_mem⟩
      · exact ⟨hc2_mem, hs2_mem⟩
      · have h_ck2 := (ih (k + 2) (by omega)).1
        have h_ck1 := (ih (k + 1) (by omega)).1
        have hbr := bracket_sin_cos_mode (k + 2) (by omega)
        have hbr_mem : ⁅sinMulVec 1, cosMulVec (k + 2)⁆ ∈ ctrlLieSubalgebra :=
          ctrlLieSubalgebra.lie_mem hs1_mem h_ck2
        rw [hbr] at hbr_mem
        have hlin :
            (((((k + 2 : ℕ) : ℝ) - 1) / 2 : ℝ) • cosMulVec (k + 3)) =
              (((((k + 2 : ℕ) : ℝ) - 1) / 2 : ℝ) • cosMulVec (k + 3) -
                ((((k + 2 : ℕ) : ℝ) + 1) / 2 : ℝ) • cosMulVec (k + 1)) +
              ((((k + 2 : ℕ) : ℝ) + 1) / 2 : ℝ) • cosMulVec (k + 1) := by
          abel
        have hterm_mem :
            (((((k + 2 : ℕ) : ℝ) - 1) / 2 : ℝ) • cosMulVec (k + 3)) ∈ ctrlLieSubalgebra := by
          rw [hlin]
          exact ctrlLieSubalgebra.add_mem hbr_mem (ctrlLieSubalgebra.smul_mem _ h_ck1)
        have hcoef_ne : (((((k + 2 : ℕ) : ℝ) - 1) / 2 : ℝ)) ≠ 0 := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast
          linarith
        have hc3_mem : cosMulVec (k + 3) ∈ ctrlLieSubalgebra := by
          have hs := ctrlLieSubalgebra.smul_mem
            ((((((k + 2 : ℕ) : ℝ) - 1) / 2 : ℝ))⁻¹) hterm_mem
          rwa [smul_smul, inv_mul_cancel₀ hcoef_ne, one_smul] at hs
        have hbr_sin := bracket_const_cosMulVec (k + 3)
        have hsin_term : (-((k + 3 : ℕ) : ℝ) • sinMulVec (k + 3)) ∈ ctrlLieSubalgebra := by
          rw [← hbr_sin]
          exact ctrlLieSubalgebra.lie_mem (LieSubalgebra.subset_lieSpan (Set.mem_range_self 0))
            hc3_mem
        have hs3_ne : (-((k + 3 : ℕ) : ℝ)) ≠ 0 := by push_cast; linarith
        have hs3_mem : sinMulVec (k + 3) ∈ ctrlLieSubalgebra := by
          have hs := ctrlLieSubalgebra.smul_mem ((-((k + 3 : ℕ) : ℝ))⁻¹) hsin_term
          rwa [smul_smul, inv_mul_cancel₀ hs3_ne, one_smul] at hs
        exact ⟨hc3_mem, hs3_mem⟩
  exact hstrong n

end Papers.arxiv_2503_14450
