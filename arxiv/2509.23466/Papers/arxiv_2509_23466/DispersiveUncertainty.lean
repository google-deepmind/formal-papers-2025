module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BecknerHardy.Beckner
public import PaperLib.Analysis.Fourier.BecknerHardy.HardyMultidim
public import Papers.arxiv_2509_23466.OrnsteinUhlenbeck

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Sections 1–2 Dispersive Estimates and Hardy Uncertainty for $e^{it\mathscr{L}}$

This module formalizes the dispersive helper estimates, time-reduction identities, Gaussian chirp
family, and multidimensional $L^2$ Hardy uncertainty principle for the Ornstein–Uhlenbeck
Schrödinger unitary group $e^{it\mathscr{L}}$ from Sections 1 and 2 of Nicola Garofalo,
*Dispersive equations with invariant measures* (`arXiv:2509.23466v1`), under standard Lean
axioms:

1. **Multidimensional $L^2$ Hardy uncertainty principle (Theorem 2.1)**:
   instantiation of `MeasureTheory.hardy_uncertainty_L2` on $\mathbb{R}^m$ ($m \ge 1$) for both
   real- and complex-valued functions satisfying
   $\|e^{a|\cdot|^2} h\|_{L^2(\mathbb{R}^m)} + \|e^{b|\cdot|^2} \hat{h}\|_{L^2(\mathbb{R}^m)}
   < \infty$ with $a, b > 0$ and $a b \ge \pi^2$.
2. **Time reduction and Gaussian chirp family for Proposition 1.4**:
   $2\pi$-periodicity and $t = \pi$ parity reduction of any $t \notin \pi\mathbb{Z}$ to
   $s_0 \in J^+ = (0, \pi)$, the Gaussian initial data
   $\varphi_\alpha(x) = e^{(-\alpha + 1/4)|x|^2} \in \mathscr{K}(\mathbb{R}^m)$ ($\Re \alpha > 0$),
   exact Beckner saturation when $\Im \alpha = \frac{\cot t}{4}$, strict sub-extremality when
   $\Im \alpha \ne \frac{\cot t}{4}$ and $1 \le p < 2$, and unboundedness of the $L^p \to L^{p'}$
   ratio for every $2 < p \le \infty$.
3. **Bargmann–Fourier intertwining transfer lemmas**:
   exact $L^{p'}$ dispersive norm identities, Gaussian-weighted $L^2$ transfer, and
   almost-everywhere Gaussian decay transfer from the representation formula Eq. (1.24).
4. **Critical $L^\infty$ Hardy endpoint counterexample (Proposition 1.6)**:
   explicit witness at $m = 1$, $a = b = 1/4$, $s = \pi/2$ ($a b \sin^2 s = 1/16$) showing that
   Proposition 1.6 requires strict inequality $a b \sin^2 s > 1/16$.

## Source correspondence

- `Schrodinger_OU.tex`, Sections 1 and 2, lines 529–570, 737–832
  (Propositions 1.4–1.6, Eqs. (1.26), (1.29), (1.30), Theorem 2.1, Eq. (2.19)).
-/

public section

noncomputable section

open Filter MeasureTheory Set SchwartzMap Topology
open scoped ENNReal NNReal InnerProductSpace FourierTransform

namespace Papers.arxiv_2509_23466

/-! ### 1. Multidimensional $L^2$ Hardy Uncertainty Principle (Theorem 2.1) -/

/-- Multidimensional $L^2$ Hardy uncertainty principle (complex-valued form): on $\mathbb{R}^m$
with $m \ge 1$, if $a, b > 0$ satisfy $a b \ge \pi^2$ and both $x \mapsto e^{a|x|^2} h(x)$ and
$\xi \mapsto e^{b|\xi|^2} \hat{h}(\xi)$ lie in $L^2(\mathbb{R}^m)$, then $h = 0$ almost
everywhere. -/
theorem hardyUncertaintyL2_complex {m : ℕ} (hm : 1 ≤ m)
    {h : EuclideanSpace ℝ (Fin m) → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 ≤ a * b)
    (hh : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • h x) 2 volume)
    (hFh : MemLp (fun ξ ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 h ξ) 2 volume) :
    h =ᵐ[volume] 0 := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.succ_le_iff.mp hm
  exact hardy_uncertainty_L2 hdim ha hb hab hh hFh

/-- Multidimensional $L^2$ Hardy uncertainty principle (real-valued form): on $\mathbb{R}^m$ with
$m \ge 1$, if $h : \mathbb{R}^m \to \mathbb{R}$ satisfies $e^{a|\cdot|^2} h \in L^2(\mathbb{R}^m)$
and $e^{b|\cdot|^2} \hat{h} \in L^2(\mathbb{R}^m)$ for $a, b > 0$ with $a b \ge \pi^2$, then
$h = 0$ almost everywhere. -/
theorem hardyUncertaintyL2_real {m : ℕ} (hm : 1 ≤ m)
    {h : EuclideanSpace ℝ (Fin m) → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 ≤ a * b)
    (hh : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * h x) 2 volume)
    (hFh : MemLp (fun ξ ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 (fun x ↦ (h x : ℂ)) ξ) 2 volume) :
    h =ᵐ[volume] 0 := by
  let hc : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦ (h x : ℂ)
  have hhc : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • hc x) 2 volume := by
    have hae : AEStronglyMeasurable (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • hc x) volume := by
      have h1 : AEStronglyMeasurable
          (fun x ↦ ((Real.exp (a * ‖x‖ ^ 2) * h x : ℝ) : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable
      refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [hc]
      rw [Complex.real_smul, Complex.ofReal_mul]
    refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
    refine (hh.integrable_norm_pow two_ne_zero).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [hc]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  filter_upwards [hardyUncertaintyL2_complex hm ha hb hab hhc hFh] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/-- Multidimensional $L^2$ Hardy uncertainty principle (`eLpNorm` sum-finite formulation):
if $h : \mathbb{R}^m \to \mathbb{R}$ ($m \ge 1$) is measurable and
$\|e^{a|\cdot|^2} h\|_{L^2(\mathbb{R}^m)} + \|e^{b|\cdot|^2} \hat{h}\|_{L^2(\mathbb{R}^m)} < \infty$
with $a, b > 0$ and $a b \ge \pi^2$, then $h = 0$ almost everywhere. -/
theorem hardyUncertaintyL2_of_eLpNorm_add_lt_top {m : ℕ} (hm : 1 ≤ m)
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh_meas : Measurable h) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : Real.pi ^ 2 ≤ a * b)
    (hsum : eLpNorm (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * h x) 2 volume +
      eLpNorm (fun ξ ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 (fun x ↦ (h x : ℂ)) ξ) 2 volume < ⊤) :
    h =ᵐ[volume] 0 := by
  have h1_lt : eLpNorm (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * h x) 2 volume < ⊤ :=
    le_self_add.trans_lt hsum
  have h2_lt : eLpNorm (fun ξ ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 (fun x ↦ (h x : ℂ)) ξ) 2 volume < ⊤ :=
    le_add_self.trans_lt hsum
  have h1_meas : AEStronglyMeasurable (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * h x) volume :=
    ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (a * ‖x‖ ^ 2)).mul hh_meas).aestronglyMeasurable
  have hh_mem : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) * h x) 2 volume := by
    rw [memLp_iff]
    exact h1_lt
  let hc : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦ (h x : ℂ)
  have hhc : MemLp (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • hc x) 2 volume := by
    have hae : AEStronglyMeasurable (fun x ↦ Real.exp (a * ‖x‖ ^ 2) • hc x) volume :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable h1_meas).congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [hc]; rw [Complex.real_smul, Complex.ofReal_mul])
    refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
    refine (hh_mem.integrable_norm_pow two_ne_zero).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [hc]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hc_int : Integrable hc volume := integrable_of_memLp_rexp_sq_smul ha hhc
  have h2_meas : AEStronglyMeasurable
      (fun ξ ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 hc ξ) volume :=
    ((by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (b * ‖ξ‖ ^ 2)).aestronglyMeasurable).smul
      hc_int.continuous_fourier.aestronglyMeasurable
  have hFh_mem : MemLp (fun ξ ↦ Real.exp (b * ‖ξ‖ ^ 2) • 𝓕 hc ξ) 2 volume := by
    rw [memLp_iff]
    exact h2_lt
  exact hardyUncertaintyL2_real hm ha hb hab hh_mem hFh_mem

/-! ### 2. Null-Set Equivalence and Time Reduction to $J^+ = (0, \pi)$ -/

/-- Almost-everywhere equality with respect to `ouGaussianMeasure m` implies almost-everywhere
equality with respect to Lebesgue measure `volume`. -/
theorem ae_volume_of_ae_ouGaussianMeasure {m : ℕ} {α : Type*}
    {f g : EuclideanSpace ℝ (Fin m) → α} (h : f =ᵐ[ouGaussianMeasure m] g) :
    f =ᵐ[volume] g := by
  have hdens := ouGaussianMeasure_eq_withDensity m
  have h0 : ouGaussianMeasure m {x | ¬f x = g x} = 0 := ae_iff.mp h
  rw [hdens, withDensity_apply'] at h0
  change volume {x | ¬f x = g x} = 0
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (ouGaussianDensity m x)) :=
    ENNReal.measurable_ofReal.comp (measurable_ouGaussianDensity m)
  rw [lintegral_eq_zero_iff hf_meas] at h0
  rw [Filter.EventuallyEq, ae_iff] at h0
  have huniv :
      {a | ¬ENNReal.ofReal (ouGaussianDensity m a) =
        (0 : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) a} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Set.mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (ouGaussianDensity_pos m x)).ne'
  rw [huniv, Measure.restrict_apply_univ] at h0
  exact h0

/-- Almost-everywhere equality with respect to Lebesgue measure `volume` implies almost-everywhere
equality with respect to `ouGaussianMeasure m`. -/
theorem ae_ouGaussianMeasure_of_ae_volume {m : ℕ} {α : Type*}
    {f g : EuclideanSpace ℝ (Fin m) → α} (h : f =ᵐ[volume] g) :
    f =ᵐ[ouGaussianMeasure m] g := by
  rw [ouGaussianMeasure_eq_withDensity]
  exact h.filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

private lemma ouUnitaryGroup_add_int_mul_two_pi (m : ℕ) (t : ℝ) (k : ℤ) :
    ouUnitaryGroup m (t + (k : ℝ) * (2 * Real.pi)) = ouUnitaryGroup m t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hstep : t + ((k : ℝ) + 1) * (2 * Real.pi) =
        (t + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [hstep, ouUnitaryGroup_periodic, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have hstep : t + (-(k : ℝ)) * (2 * Real.pi) =
        (t + (-(k : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi := by ring
    have hper := ouUnitaryGroup_periodic m (t + (-(k : ℝ) - 1) * (2 * Real.pi))
    rw [← hstep, ih] at hper
    exact hper.symm

/-- **Reduction of non-singular times $t \notin \pi\mathbb{Z}$ to $s_0 \in J^+ = (0, \pi)$**:
whenever $\sin t \ne 0$, there exist $s_0 \in J^+$ and a sign $\varepsilon \in \{1, -1\}$ such
that $|\sin s_0| = |\sin t|$, $\cot s_0 = \cot t$, and for every
$f_0 \in L^2(\mathbb{R}^m, d\gamma)$,
$(e^{it\mathscr{L}} f_0)(x) = (e^{is_0\mathscr{L}} f_0)(\varepsilon x)$ for almost every $x$. -/
theorem reduce_time_sin_ne_zero (m : ℕ) {t : ℝ} (ht : Real.sin t ≠ 0) :
    ∃ (s₀ : ℝ) (ε : ℝ),
      s₀ ∈ timeIntervalJPos ∧
      (ε = 1 ∨ ε = -1) ∧
      |Real.sin s₀| = |Real.sin t| ∧
      Real.cot s₀ = Real.cot t ∧
      ∀ f₀ : Lp ℂ 2 (ouGaussianMeasure m),
        ⇑(ouUnitaryGroup m t f₀) =ᵐ[volume] fun x ↦ (ouUnitaryGroup m s₀ f₀) (ε • x) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  let t₁ : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have ht_eq : t = t₁ + (k : ℝ) * (2 * Real.pi) := by dsimp only [t₁]; ring
  have ht₁_nonneg : 0 ≤ t₁ := by
    dsimp only [t₁, k]
    have hfl : (⌊t / (2 * Real.pi)⌋ : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
    have hmul : (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ t :=
      (le_div_iff₀ h2pi_pos).mp hfl
    linarith
  have ht₁_lt : t₁ < 2 * Real.pi := by
    dsimp only [t₁, k]
    have hfl : t / (2 * Real.pi) < (⌊t / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : t < ((⌊t / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi_pos).mp hfl
    linarith
  have hsin_t₁ : Real.sin t₁ = Real.sin t := by
    rw [ht_eq, Real.sin_add_int_mul_two_pi]
  have hcos_t₁ : Real.cos t₁ = Real.cos t := by
    rw [ht_eq, Real.cos_add_int_mul_two_pi]
  have hcot_t₁ : Real.cot t₁ = Real.cot t := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, hcos_t₁, hsin_t₁]
  have ht₁_ne_zero : t₁ ≠ 0 := fun h0 ↦ by simp [h0] at hsin_t₁; exact ht hsin_t₁.symm
  have ht₁_ne_pi : t₁ ≠ Real.pi := fun hpi ↦ by simp [hpi] at hsin_t₁; exact ht hsin_t₁.symm
  have hU_t₁ : ouUnitaryGroup m t = ouUnitaryGroup m t₁ := by
    rw [ht_eq, ouUnitaryGroup_add_int_mul_two_pi]
  rcases lt_trichotomy t₁ Real.pi with hlt_pi | heq_pi | hgt_pi
  · refine ⟨t₁, 1, ⟨lt_of_le_of_ne ht₁_nonneg (Ne.symm ht₁_ne_zero), hlt_pi⟩, Or.inl rfl,
      by rw [hsin_t₁], hcot_t₁, fun f₀ ↦ ?_⟩
    rw [hU_t₁]
    exact Filter.Eventually.of_forall fun x ↦ by simp
  · exact absurd heq_pi ht₁_ne_pi
  · refine ⟨t₁ - Real.pi, -1, ⟨sub_pos.mpr hgt_pi, by linarith⟩, Or.inr rfl, ?_, ?_, fun f₀ ↦ ?_⟩
    · have hsin_shift : Real.sin t₁ = -Real.sin (t₁ - Real.pi) := by
        have h : t₁ = (t₁ - Real.pi) + Real.pi := by ring
        nth_rw 1 [h]
        exact Real.sin_add_pi (t₁ - Real.pi)
      rw [← hsin_t₁, hsin_shift, abs_neg]
    · have hcot_shift : Real.cot t₁ = Real.cot (t₁ - Real.pi) := by
        have h : t₁ = (t₁ - Real.pi) + Real.pi := by ring
        nth_rw 1 [h]
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi,
          neg_div_neg_eq]
      rw [← hcot_t₁, hcot_shift]
    · rw [hU_t₁]
      have hdecomp : t₁ = Real.pi + (t₁ - Real.pi) := by ring
      have h1 : ouUnitaryGroup m t₁ f₀ =
          ouUnitaryGroup m Real.pi (ouUnitaryGroup m (t₁ - Real.pi) f₀) := by
        nth_rw 1 [hdecomp]
        rw [ouUnitaryGroup_add]
      rw [h1]
      refine ae_volume_of_ae_ouGaussianMeasure ?_
      filter_upwards [coeFn_ouUnitaryGroup_pi m (ouUnitaryGroup m (t₁ - Real.pi) f₀)] with x hx
      simpa [neg_one_smul] using hx

/-! ### 3. Gaussian Initial Data $\varphi_\alpha(x) = e^{(-\alpha + 1/4)|x|^2}$ and Chirp -/

/-- The complex Gaussian initial datum $\varphi_\alpha(x) = e^{(-\alpha + 1/4)|x|^2}$
($\Re \alpha > 0$) for the Ornstein–Uhlenbeck dispersive estimate. -/
@[expose] noncomputable def bargmannGaussianInit (m : ℕ) (α : ℂ)
    (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp ((-α + (1 / 4 : ℂ)) * (‖x‖ : ℂ) ^ 2)

/-- Unfolding formula for `bargmannGaussianInit`. -/
@[simp, grind =]
theorem bargmannGaussianInit_apply (m : ℕ) (α : ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    bargmannGaussianInit m α x = Complex.exp ((-α + (1 / 4 : ℂ)) * (‖x‖ : ℂ) ^ 2) :=
  rfl

/-- Bargmann transform of `bargmannGaussianInit m α`:
$\psi_\alpha(x) = e^{-|x|^2/4} \varphi_\alpha(x) = e^{-\alpha |x|^2}$. -/
@[simp]
theorem bargmannPsi_bargmannGaussianInit (m : ℕ) (α : ℂ) :
    bargmannPsi (bargmannGaussianInit m α) =
      fun x : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-α * (‖x‖ : ℂ) ^ 2) := by
  ext x
  rw [bargmannPsi_apply, bargmannGaussianInit_apply, Complex.real_smul, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For every $\alpha \in \mathbb{C}$ with $\Re \alpha > 0$, $\varphi_\alpha$ belongs to
$\mathscr{K}(\mathbb{R}^m)$. -/
theorem isInClassK_bargmannGaussianInit (m : ℕ) {α : ℂ} (hα : 0 < α.re) :
    IsInClassK (bargmannGaussianInit m α) := by
  let g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := SchwartzMap.gaussian hα
  have heq : bargmannGaussianInit m α =
      bargmannPhi (g : EuclideanSpace ℝ (Fin m) → ℂ) := by
    ext x
    rw [bargmannGaussianInit_apply, bargmannPhi_apply, SchwartzMap.gaussian_apply,
      Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [heq]
  exact isInClassK_bargmannPhi g

/-- The chirped Bargmann Gaussian $h_{t,\alpha}(x) = e^{i \frac{\cot t}{4} |x|^2} \psi_\alpha(x)$
appearing in Eq. (1.24) for initial datum $\varphi_\alpha$. -/
noncomputable def chirpedGaussianPhase (m : ℕ) (t : ℝ) (α : ℂ)
    (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp (Complex.I * ((Real.cot t : ℂ) / 4) * (‖x‖ : ℂ) ^ 2) *
    bargmannPsi (bargmannGaussianInit m α) x

/-- Algebraic identification of `chirpedGaussianPhase m t α` as
$x \mapsto \exp\bigl(-(\Re \alpha + i (\Im \alpha - \frac{\cot t}{4})) \|x\|^2\bigr)$. -/
theorem chirpedGaussianPhase_eq_cexp (m : ℕ) (t : ℝ) (α : ℂ)
    (x : EuclideanSpace ℝ (Fin m)) :
    chirpedGaussianPhase m t α x =
      Complex.exp (-((α.re : ℂ) + Complex.I * ((α.im - Real.cot t / 4 : ℝ) : ℂ)) *
        (‖x‖ : ℂ) ^ 2) := by
  rw [chirpedGaussianPhase, bargmannPsi_bargmannGaussianInit, ← Complex.exp_add]
  congr 1
  have hα : α = (α.re : ℂ) + (α.im : ℂ) * Complex.I := (Complex.re_add_im α).symm
  nth_rw 1 [hα]
  push_cast
  ring

/-- Equality of $L^p(\mathbb{R}^m)$ norms between `chirpedGaussianPhase m t α` and
`bargmannPsi (bargmannGaussianInit m α)` for every $p \in [1, \infty]$. -/
theorem eLpNorm_chirpedGaussianPhase_eq (m : ℕ) (t : ℝ) (α : ℂ) (p : ℝ≥0∞) :
    eLpNorm (chirpedGaussianPhase m t α) p volume =
      eLpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume := by
  have hm1 : AEStronglyMeasurable (chirpedGaussianPhase m t α) volume := by
    rw [funext (chirpedGaussianPhase_eq_cexp m t α)]
    fun_prop
  have hm2 : AEStronglyMeasurable (bargmannPsi (bargmannGaussianInit m α)) volume := by
    rw [bargmannPsi_bargmannGaussianInit]
    fun_prop
  refine eLpNorm_congr_norm_ae hm1 hm2 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [chirpedGaussianPhase, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * ((Real.cot t : ℂ) / 4) * (‖x‖ : ℂ) ^ 2)‖ = 1 := by
    have harg : Complex.I * ((Real.cot t : ℂ) / 4) * (‖x‖ : ℂ) ^ 2 =
        ((Real.cot t / 4 * ‖x‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]

/-- Bochner integrability of `chirpedGaussianPhase m t α` when $\Re \alpha > 0$. -/
theorem integrable_chirpedGaussianPhase (m : ℕ) (t : ℝ) {α : ℂ} (hα : 0 < α.re) :
    Integrable (chirpedGaussianPhase m t α) volume := by
  let b : ℂ := (α.re : ℂ) + Complex.I * ((α.im - Real.cot t / 4 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    dsimp [b]
    rw [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_zero, add_zero]
    exact hα
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin m)) (b := b) hb 0 0).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [chirpedGaussianPhase_eq_cexp, b]

/-- **Exact Beckner saturation of `chirpedGaussianPhase`** when $\Im \alpha = \frac{\cot t}{4}$
and $1 \le p \le 2$. -/
theorem eLpNorm_fourier_chirpedGaussianPhase_eq_beckner (m : ℕ) (t : ℝ) {α : ℂ}
    (hα : 0 < α.re) (him : α.im = Real.cot t / 4) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume =
      ENNReal.ofReal (becknerConst p ^ m) *
        eLpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume := by
  have hfun : chirpedGaussianPhase m t α =
      fun x : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-(α.re : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [chirpedGaussianPhase_eq_cexp, him, sub_self]
    simp
  rw [← eLpNorm_chirpedGaussianPhase_eq m t α p, hfun]
  simpa using eLpNorm_fourier_gaussian_eq_beckner (E := EuclideanSpace ℝ (Fin m)) hα hp1 hp2

/-- **Strict sub-extremality of `chirpedGaussianPhase`** when $m \ge 1$, $1 \le p < 2$, and
$\Im \alpha \ne \frac{\cot t}{4}$. -/
theorem eLpNorm_fourier_chirpedGaussianPhase_lt_beckner {m : ℕ} (hm : 1 ≤ m) (t : ℝ) {α : ℂ}
    (hα : 0 < α.re) (him : α.im ≠ Real.cot t / 4) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    eLpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume <
      ENNReal.ofReal (becknerConst p ^ m) *
        eLpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.succ_le_iff.mp hm
  have hβ : α.im - Real.cot t / 4 ≠ 0 := sub_ne_zero.mpr him
  have hfun : chirpedGaussianPhase m t α =
      fun x : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (-((α.re : ℂ) + Complex.I * ((α.im - Real.cot t / 4 : ℝ) : ℂ)) *
          (‖x‖ : ℂ) ^ 2) :=
    funext (chirpedGaussianPhase_eq_cexp m t α)
  rw [← eLpNorm_chirpedGaussianPhase_eq m t α p, hfun]
  simpa using eLpNorm_fourier_chirped_gaussian_lt_beckner
    (E := EuclideanSpace ℝ (Fin m)) hdim hα hβ hp1 hp2

/-! ### 4. Optimality in the Range $2 < p \le \infty$ (Proposition 1.4) -/

private lemma eLpNorm_cexp_neg_sq_pos (m : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < eLpNorm (fun x : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)) p volume ∧
      eLpNorm (fun x : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)) p volume < ⊤ := by
  let gS : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin m)) (b := (1 : ℂ)) (by simp)
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)) =
      (gS : EuclideanSpace ℝ (Fin m) → ℂ) := by
    ext x
    simp [gS, SchwartzMap.gaussian_apply]
  rw [heq]
  refine ⟨?_, (gS.memLp p volume).eLpNorm_lt_top⟩
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff hp] at h0
  have hval : (gS : EuclideanSpace ℝ (Fin m) → ℂ) 0 = 0 := by
    have hcont : Continuous (gS : EuclideanSpace ℝ (Fin m) → ℂ) := gS.continuous
    have hopen : IsOpen
        {x : EuclideanSpace ℝ (Fin m) | (gS : EuclideanSpace ℝ (Fin m) → ℂ) x ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    by_contra hne
    exact (hopen.measure_pos volume ⟨0, hne⟩).ne' (ae_iff.mp h0)
  simp [gS, SchwartzMap.gaussian_apply] at hval

private lemma norm_fourier_chirped_unit_gaussian (m : ℕ) (β : ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (-((1 : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2)) ξ‖ =
      (Real.pi / Real.sqrt (1 + β ^ 2)) ^ ((m : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2 / (1 + β ^ 2)) * ‖ξ‖ ^ 2) := by
  set z : ℂ := (1 : ℂ) + Complex.I * (β : ℂ)
  have hz : 0 < z.re := by simp [z]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℂ) = (m : ℂ) := by simp
  rw [fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin m)) (b := z) hz ξ,
    norm_mul, Complex.norm_exp, hfin]
  have hnorm_z : ‖z‖ = Real.sqrt (1 + β ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  have hpow_norm : ‖(Real.pi : ℂ) / z‖ ^ ((m : ℝ) / 2) =
      (Real.pi / Real.sqrt (1 + β ^ 2)) ^ ((m : ℝ) / 2) := by
    rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le, hnorm_z]
  have hcpow : ‖((Real.pi : ℂ) / z) ^ ((m : ℂ) / 2)‖ =
      ‖(Real.pi : ℂ) / z‖ ^ ((m : ℝ) / 2) := by
    rw [show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  rw [hcpow, hpow_norm]
  congr 2
  have hre_z : z.re = 1 := by simp [z]
  have hnormSq_z : Complex.normSq z = 1 + β ^ 2 := by
    rw [Complex.normSq_apply]; simp [z, sq]
  have hnum : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 = ((-Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [div_eq_mul_inv, hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.inv_re, hre_z, hnormSq_z]
  ring

/-- **Unboundedness of the $L^p \to L^{p'}$ Fourier ratio on `chirpedGaussianPhase` for
$2 < p \le \infty$**: for every $m \ge 1$, $t \in \mathbb{R}$, and $2 < p \le \infty$, there exists
no finite constant $C \ge 0$ bounding
`lpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume` by
`C * lpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume` across $\Re \alpha > 0$. -/
theorem not_exists_const_fourier_chirpedGaussian_gt_two {m : ℕ} (hm : 1 ≤ m) (t : ℝ)
    {p : ℝ≥0∞} (hp : 2 < p) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : ℂ), 0 < α.re →
        lpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume ≤
          C * lpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume := by
  rintro ⟨C, _hC_nn, hbound⟩
  have hp1 : (1 : ℝ≥0∞) < p := lt_trans (by norm_num) hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq_lt_top : p.conjExponent < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hp1)⟩
  have hq_top : p.conjExponent ≠ ⊤ := hq_lt_top.ne
  have hq_pos : 0 < p.conjExponent.toReal := by
    have hq1 : 1 ≤ p.conjExponent := (inferInstance : Fact (1 ≤ p.conjExponent)).out
    exact ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
  have hq_lt_two : p.conjExponent.toReal < 2 := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · rw [ENNReal.HolderConjugate.conjExponent_eq (h := .top_one), ENNReal.toReal_one]
      norm_num
    · have : Fact (1 ≤ p) := ⟨hp1.le⟩
      have hpq := ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      have hp_gt : 2 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).mpr hp
      have hinv_sum := hpq.inv_add_inv_eq_one
      have hinv_lt : p.toReal⁻¹ < 2⁻¹ := (inv_lt_inv₀ (by positivity) (by positivity)).mpr hp_gt
      have hq_inv_gt : 2⁻¹ < p.conjExponent.toReal⁻¹ := by linarith
      exact (inv_lt_inv₀ (by positivity) hq_pos).mp hq_inv_gt
  let g₀ : EuclideanSpace ℝ (Fin m) → ℂ := fun x ↦ Complex.exp (-(‖x‖ : ℂ) ^ 2)
  obtain ⟨hg₀_pos, hg₀_lt_top⟩ := eLpNorm_cexp_neg_sq_pos m hp0
  let N₀ : ℝ := lpNorm g₀ p volume
  have hN₀_pos : 0 < N₀ := ENNReal.toReal_pos hg₀_pos.ne' hg₀_lt_top.ne
  let q : ℝ := p.conjExponent.toReal
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_pos : 0 < (m : ℝ) * (2 - q) / (4 * q) := by
    have : 0 < 2 - q := sub_pos.mpr hq_lt_two
    positivity
  let K₀ : ℝ := Real.pi ^ ((m : ℝ) / 2 - (m : ℝ) / (2 * q)) * (q ^ (-(m : ℝ) / (2 * q)))
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hpow_unbounded : ∃ β : ℝ, 0 < β ∧
      C * N₀ < K₀ * (1 + β ^ 2) ^ ((m : ℝ) * (2 - q) / (4 * q)) := by
    let target : ℝ := max 1 ((C * N₀ + 1) / K₀)
    have htarget_pos : 0 < target := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let B : ℝ := target ^ (((m : ℝ) * (2 - q) / (4 * q))⁻¹)
    refine ⟨Real.sqrt B, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos htarget_pos _), ?_⟩
    have hB_pos : 0 < B := Real.rpow_pos_of_pos htarget_pos _
    rw [Real.sq_sqrt hB_pos.le]
    have hB_rpow : B ^ ((m : ℝ) * (2 - q) / (4 * q)) = target := by
      dsimp [B]
      rw [← Real.rpow_mul htarget_pos.le, inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one]
    have hlt_1B : target < (1 + B) ^ ((m : ℝ) * (2 - q) / (4 * q)) := by
      rw [← hB_rpow]
      exact Real.rpow_lt_rpow hB_pos.le (by linarith) hexp_pos
    have hCN_lt : C * N₀ < K₀ * target := by
      have h1 : (C * N₀ + 1) / K₀ ≤ target := le_max_right _ _
      have h2 : C * N₀ + 1 ≤ K₀ * target := by
        rw [mul_comm K₀ target]
        exact (div_le_iff₀ hK₀_pos).mp h1
      linarith
    exact hCN_lt.trans (mul_lt_mul_of_pos_left hlt_1B hK₀_pos)
  obtain ⟨β, _hβ_pos, hβ_big⟩ := hpow_unbounded
  let α : ℂ := (1 : ℂ) + Complex.I * (((β + Real.cot t / 4 : ℝ) : ℂ))
  have hα_re1 : α.re = 1 := by
    dsimp [α]
    rw [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_zero, add_zero]
  have hα_re : 0 < α.re := by linarith
  have hα_im : α.im = β + Real.cot t / 4 := by
    dsimp [α]
    rw [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul]
    ring
  have hspec := hbound α hα_re
  have hrhs_eq : lpNorm (bargmannPsi (bargmannGaussianInit m α)) p volume = N₀ := by
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin m),
        ‖bargmannPsi (bargmannGaussianInit m α) x‖ = ‖g₀ x‖ := fun x ↦ by
      rw [bargmannPsi_bargmannGaussianInit]
      dsimp [g₀]
      rw [Complex.norm_exp, Complex.norm_exp]
      congr 1
      have hα_split : α = (1 : ℂ) + (α.im : ℂ) * Complex.I := by
        have h := (Complex.re_add_im α).symm
        rw [hα_re1] at h
        exact h
      have h1 : -α * (‖x‖ : ℂ) ^ 2 =
          ((-‖x‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((-α.im * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        nth_rw 1 [hα_split]
        push_cast
        ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      simp [sq]
    have hmeas1 : AEStronglyMeasurable (bargmannPsi (bargmannGaussianInit m α)) volume := by
      rw [bargmannPsi_bargmannGaussianInit]
      fun_prop
    have hmeas2 : AEStronglyMeasurable g₀ volume := by
      dsimp [g₀]
      fun_prop
    dsimp [N₀]
    simp only [lpNorm]
    congr 1
    exact eLpNorm_congr_norm_ae hmeas1 hmeas2 (Filter.Eventually.of_forall hnorm)
  have hchirp_eq : chirpedGaussianPhase m t α =
      fun x : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (-((1 : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [chirpedGaussianPhase_eq_cexp, hα_re1, hα_im, add_sub_cancel_right]
    simp
  let s : ℝ := Real.sqrt (1 + β ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hlhs_eq : lpNorm (𝓕 (chirpedGaussianPhase m t α)) p.conjExponent volume =
      K₀ * (1 + β ^ 2) ^ ((m : ℝ) * (2 - q) / (4 * q)) := by
    rw [hchirp_eq]
    let c0 : ℝ := Real.pi ^ 2 / (1 + β ^ 2)
    have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
    have hF_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (-((1 : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2)) volume :=
      (integrable_chirpedGaussianPhase m t hα_re).congr
        (Filter.Eventually.of_forall fun x ↦ congrFun hchirp_eq x)
    have hF_meas : AEStronglyMeasurable
        (𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (-((1 : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2))) volume :=
      hF_int.continuous_fourier.aestronglyMeasurable
    rw [lpNorm_eq_integral_norm_rpow_toReal
      (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.conjExponent)).out).ne' hq_top hF_meas]
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin m) ↦
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (-((1 : ℂ) + Complex.I * (β : ℂ)) * (‖x‖ : ℂ) ^ 2)) ξ‖ ^ q) =
        fun ξ : EuclideanSpace ℝ (Fin m) ↦
          (Real.pi / s) ^ (q * ((m : ℝ) / 2)) * Real.exp (-(q * c0) * ‖ξ‖ ^ 2) := by
      ext ξ
      rw [norm_fourier_chirped_unit_gaussian m β ξ,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.rpow_mul (by positivity), mul_comm ((m : ℝ) / 2) q, ← Real.exp_mul]
      congr 2
      dsimp [c0]
      ring
    rw [hpt, integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin m))
        (mul_pos hq_pos hc0_pos),
      finrank_euclideanSpace_fin,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show q * ((m : ℝ) / 2) * p.conjExponent.toReal⁻¹ = (m : ℝ) / 2 by
        dsimp [q]; field_simp [hq_pos.ne'],
      show Real.pi / (p.conjExponent.toReal * c0) = s ^ 2 * Real.pi⁻¹ * q⁻¹ by
        dsimp [c0, q]; rw [← hs_sq]; field_simp [Real.pi_ne_zero, hq_pos.ne', hs_pos.ne'],
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
      Real.div_rpow Real.pi_pos.le hs_pos.le,
      div_eq_mul_inv (Real.pi ^ ((m : ℝ) / 2)),
      Real.inv_rpow Real.pi_pos.le, Real.inv_rpow hq_pos.le,
      ← Real.rpow_neg hs_pos.le, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg hq_pos.le]
    have hpi_comb : Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ (-((m : ℝ) / 2 * p.conjExponent.toReal⁻¹)) =
        Real.pi ^ ((m : ℝ) / 2 - (m : ℝ) / (2 * q)) := by
      rw [← Real.rpow_add Real.pi_pos]
      congr 1
      dsimp [q]
      ring
    have hs_comb : s ^ (-((m : ℝ) / 2)) * s ^ ((2 : ℕ) * ((m : ℝ) / 2 * p.conjExponent.toReal⁻¹)) =
        (1 + β ^ 2) ^ ((m : ℝ) * (2 - q) / (4 * q)) := by
      rw [← Real.rpow_add hs_pos, ← hs_sq, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      congr 1
      dsimp [q]
      field_simp [hq_pos.ne']
      ring
    have hq_exp : -((m : ℝ) / 2 * p.conjExponent.toReal⁻¹) = -(m : ℝ) / (2 * q) := by
      dsimp [q]; ring
    calc (Real.pi ^ ((m : ℝ) / 2) * s ^ (-((m : ℝ) / 2))) *
            (s ^ ((2 : ℕ) * ((m : ℝ) / 2 * p.conjExponent.toReal⁻¹)) *
              Real.pi ^ (-((m : ℝ) / 2 * p.conjExponent.toReal⁻¹)) *
              q ^ (-((m : ℝ) / 2 * p.conjExponent.toReal⁻¹)))
        = (Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ (-((m : ℝ) / 2 * p.conjExponent.toReal⁻¹))) *
            q ^ (-((m : ℝ) / 2 * p.conjExponent.toReal⁻¹)) *
            (s ^ (-((m : ℝ) / 2)) *
              s ^ ((2 : ℕ) * ((m : ℝ) / 2 * p.conjExponent.toReal⁻¹))) := by ring
      _ = K₀ * (1 + β ^ 2) ^ ((m : ℝ) * (2 - q) / (4 * q)) := by
          rw [hpi_comb, hq_exp, hs_comb]
  rw [hlhs_eq, hrhs_eq] at hspec
  linarith

/-! ### 5. Bargmann–Fourier Intertwining Transfer Lemmas -/

private lemma quasiMeasurePreserving_const_smul {m : ℕ} {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ r • x) volume volume := by
  refine ⟨(measurable_const_smul r).aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume hr]
  exact Measure.smul_absolutelyContinuous

private lemma ae_const_smul_of_pos {m : ℕ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    {P : EuclideanSpace ℝ (Fin m) → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ y ∂volume, P (α₀ • y) := by
  let c : ℝ≥0 := ⟨|(α₀ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹|, abs_nonneg _⟩
  have hc_ne : c ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]
    exact abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hα₀.ne'))
  have hc_ofReal :
      ENNReal.ofReal |(α₀ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹| = (c : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)
  have hmap := (measurableEmbedding_const_smul₀
    (α := EuclideanSpace ℝ (Fin m)) hα₀.ne').ae_map_iff (μ := volume) (p := P)
  rw [Measure.map_addHaar_smul volume hα₀.ne', hc_ofReal] at hmap
  change (∀ᵐ x ∂(c • volume), _) ↔ _ at hmap
  rw [Measure.ae_smul_measure_eq hc_ne volume] at hmap
  exact hmap.mp hP

/-- Exact $L^r(\mathbb{R}^m)$ dilation identity for `g (α⁻¹ • ·)` on `EuclideanSpace ℝ (Fin m)`
when `α > 0` and `0 < r ≤ ∞`. -/
theorem eLpNorm_comp_inv_smul {m : ℕ} {α : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin m) → ℂ} (hg : AEStronglyMeasurable g volume)
    {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin m) ↦ g (α⁻¹ • x)) r volume =
      ENNReal.ofReal (α ^ ((m : ℝ) / r.toReal)) * eLpNorm g r volume := by
  have hg_comp : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin m) ↦ g (α⁻¹ • x)) volume :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_const_smul (inv_ne_zero hα.ne'))
  let c : ℝ≥0 := ⟨|((α⁻¹) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹|, abs_nonneg _⟩
  have hc_ne : c ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]
    exact abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hα.ne')))
  have hc_ofReal :
      ENNReal.ofReal |((α⁻¹) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹| = (c : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · rw [eLpNorm_exponent_top hg_comp, eLpNorm_exponent_top hg, ENNReal.toReal_top,
      div_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      have hae_map := (measurableEmbedding_const_smul₀
        (α := EuclideanSpace ℝ (Fin m)) (inv_ne_zero hα.ne')).ae_map_iff (μ := volume)
        (p := fun y ↦ ‖g y‖ₑ ≤ eLpNormEssSup g volume)
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hα.ne'), hc_ofReal] at hae_map
      change (∀ᵐ x ∂(c • volume), _) ↔ _ at hae_map
      rw [Measure.ae_smul_measure_eq hc_ne volume] at hae_map
      exact hae_map.mp ae_le_essSup
    · refine essSup_le_of_ae_le _ ?_
      have hae_map := (measurableEmbedding_const_smul₀
        (α := EuclideanSpace ℝ (Fin m)) (inv_ne_zero hα.ne')).ae_map_iff (μ := volume)
        (p := fun y ↦ ‖g y‖ₑ ≤ eLpNormEssSup (fun x ↦ g (α⁻¹ • x)) volume)
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hα.ne'), hc_ofReal] at hae_map
      change (∀ᵐ x ∂(c • volume), _) ↔ _ at hae_map
      rw [Measure.ae_smul_measure_eq hc_ne volume] at hae_map
      exact hae_map.mpr ae_le_essSup
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr hr_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hr_top hg_comp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hr_top hg,
      Measure.lintegral_comp_inv_smul volume (fun y ↦ ‖g y‖ₑ ^ r.toReal) hα.ne',
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos hα m),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (pow_pos hα m),
      ← Real.rpow_natCast α m, ← Real.rpow_mul hα.le, mul_one_div]

private def intertwScale (s₀ : ℝ) : ℝ := 4 * Real.pi * Real.sin s₀

private lemma intertwScale_pos {s₀ : ℝ} (hs₀ : s₀ ∈ timeIntervalJPos) :
    0 < intertwScale s₀ := by
  dsimp [intertwScale]
  have hsin : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  positivity

private def intertwChirped (m : ℕ) (s₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin m) → ℂ)
    (y : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y

/-- **Dispersive $L^r$ norm identity from Eq. (1.24)**: if $s_0 \in J^+ = (0, \pi)$ and
$u, \psi$ satisfy the modulus identity of Eq. (1.24), then for every $0 < r \le \infty$,
$\|e^{-|\cdot|^2/4} u\|_{L^r(\mathbb{R}^m)} =
(4\pi \sin s_0)^{-m(1/2 - 1/r)}
\|\mathscr{F}(e^{i\frac{\cot s_0}{4}|\cdot|^2}\psi)\|_{L^r(\mathbb{R}^m)}$. -/
theorem eLpNorm_bargmannPsi_of_intertwining {m : ℕ} {s₀ : ℝ} (hs₀ : s₀ ∈ timeIntervalJPos)
    {u ψ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hu_meas : AEStronglyMeasurable (bargmannPsi u) volume)
    (hF_meas : AEStronglyMeasurable
      (𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y))
      volume)
    (hint : ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ =
      (4 * Real.pi * Real.sin s₀) ^ (-(m : ℝ) / 2) *
        ‖𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y)
          ((4 * Real.pi * Real.sin s₀)⁻¹ • x)‖)
    {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm (bargmannPsi u) r volume =
      ENNReal.ofReal ((4 * Real.pi * Real.sin s₀) ^ (-(m : ℝ) * (1 / 2 - 1 / r.toReal))) *
        eLpNorm (𝓕 (fun y ↦
          Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y)) r volume := by
  have hα₀_pos : 0 < intertwScale s₀ := intertwScale_pos hs₀
  change AEStronglyMeasurable (𝓕 (intertwChirped m s₀ ψ)) volume at hF_meas
  change eLpNorm (bargmannPsi u) r volume =
    ENNReal.ofReal ((intertwScale s₀) ^ (-(m : ℝ) * (1 / 2 - 1 / r.toReal))) *
      eLpNorm (𝓕 (intertwChirped m s₀ ψ)) r volume
  have hF_dil_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        ((intertwScale s₀) ^ (-(m : ℝ) / 2) : ℝ) •
          𝓕 (intertwChirped m s₀ ψ) ((intertwScale s₀)⁻¹ • x))
      volume :=
    (hF_meas.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_const_smul (inv_ne_zero hα₀_pos.ne'))).const_smul
      ((intertwScale s₀) ^ (-(m : ℝ) / 2) : ℝ)
  have hnorm_eq : ∀ᵐ x ∂volume,
      ‖bargmannPsi u x‖ =
        ‖((intertwScale s₀) ^ (-(m : ℝ) / 2) : ℝ) •
          𝓕 (intertwChirped m s₀ ψ) ((intertwScale s₀)⁻¹ • x)‖ := by
    filter_upwards [hint] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hα₀_pos.le _)]
    rfl
  rw [eLpNorm_congr_norm_ae hu_meas hF_dil_meas hnorm_eq]
  change eLpNorm (((intertwScale s₀) ^ (-(m : ℝ) / 2) : ℝ) •
    fun x ↦ 𝓕 (intertwChirped m s₀ ψ) ((intertwScale s₀)⁻¹ • x)) r volume = _
  rw [eLpNorm_const_smul,
    Real.eNorm_of_nonneg (Real.rpow_nonneg hα₀_pos.le _),
    eLpNorm_comp_inv_smul hα₀_pos hF_meas hr, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hα₀_pos.le _),
    ← Real.rpow_add hα₀_pos]
  congr 3
  ring

/-- **Beckner dispersive inequality from Eq. (1.24) (`eLpNorm` form)**:
for $s_0 \in J^+$, $1 \le p \le 2$, and integrable $\psi$, Eq. (1.24) implies
$\|e^{-|\cdot|^2/4} u\|_{L^{p'}(\mathbb{R}^m)} \le
B_p^m (4\pi \sin s_0)^{-m(1/2 - 1/p')} \|\psi\|_{L^p(\mathbb{R}^m)}$. -/
theorem eLpNorm_bargmannPsi_le_beckner_of_intertwining {m : ℕ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ timeIntervalJPos) {u ψ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hu_meas : AEStronglyMeasurable (bargmannPsi u) volume)
    (hψ_int : Integrable ψ volume)
    (hint : ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ =
      (4 * Real.pi * Real.sin s₀) ^ (-(m : ℝ) / 2) *
        ‖𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y)
          ((4 * Real.pi * Real.sin s₀)⁻¹ • x)‖)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (bargmannPsi u) p.conjExponent volume ≤
      ENNReal.ofReal (becknerConst p ^ m /
        (4 * Real.pi * Real.sin s₀) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm ψ p volume := by
  have hα₀_pos : 0 < intertwScale s₀ := intertwScale_pos hs₀
  have hunit : ∀ y : EuclideanSpace ℝ (Fin m),
      ‖Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)‖ = 1 := fun y ↦ by
    have harg : Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2 =
        ((Real.cot s₀ / 4 * ‖y‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hh_meas : AEStronglyMeasurable (intertwChirped m s₀ ψ) volume :=
    ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2)).aestronglyMeasurable).mul
      hψ_int.aestronglyMeasurable
  have hh_int : Integrable (intertwChirped m s₀ ψ) volume := by
    refine hψ_int.norm.mono' hh_meas (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [intertwChirped]
    rw [norm_mul, hunit y, one_mul]
  have hh_norm : eLpNorm (intertwChirped m s₀ ψ) p volume = eLpNorm ψ p volume :=
    eLpNorm_congr_norm_ae hh_meas hψ_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        change ‖Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y‖ = ‖ψ y‖
        rw [norm_mul, hunit y, one_mul])
  have hq0 : p.conjExponent ≠ 0 :=
    (zero_lt_one.trans_le (inferInstance : Fact (1 ≤ p.conjExponent)).out).ne'
  rw [eLpNorm_bargmannPsi_of_intertwining hs₀ hu_meas
    hh_int.continuous_fourier.aestronglyMeasurable hint hq0]
  have hbeck := hh_int.eLpNorm_fourier_le_beckner hp1 hp2
  rw [finrank_euclideanSpace_fin, hh_norm] at hbeck
  calc ENNReal.ofReal ((intertwScale s₀) ^ (-(m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
        eLpNorm (𝓕 (intertwChirped m s₀ ψ)) p.conjExponent volume
      ≤ ENNReal.ofReal ((intertwScale s₀) ^ (-(m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
          (ENNReal.ofReal (becknerConst p ^ m) * eLpNorm ψ p volume) := by gcongr
    _ = ENNReal.ofReal (becknerConst p ^ m /
          (intertwScale s₀) ^ ((m : ℝ) * (1 / 2 - 1 / p.conjExponent.toReal))) *
          eLpNorm ψ p volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hα₀_pos.le _)]
        congr 2
        rw [neg_mul, Real.rpow_neg hα₀_pos.le, mul_comm, ← div_eq_mul_inv]

/-- **Gaussian-weighted $L^2$ transfer from Eq. (1.24)**:
if $s_0 \in J^+$, $b > 0$, $x \mapsto e^{b|x|^2} u(x)$ lies in $L^2(\mathbb{R}^m, d\gamma)$, and
$u, \psi$ satisfy the intertwining modulus identity Eq. (1.24), then
$y \mapsto e^{(16 b \pi^2 \sin^2 s_0)|y|^2}
\mathscr{F}(e^{i\frac{\cot s_0}{4}|\cdot|^2}\psi)(y)$ lies in $L^2(\mathbb{R}^m)$. -/
theorem memLp_fourier_of_intertwining_memLp_gaussian {m : ℕ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ timeIntervalJPos) {u ψ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hF_meas : AEStronglyMeasurable
      (𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y))
      volume)
    (hint : ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ =
      (4 * Real.pi * Real.sin s₀) ^ (-(m : ℝ) / 2) *
        ‖𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y)
          ((4 * Real.pi * Real.sin s₀)⁻¹ • x)‖)
    {b : ℝ} (hu_gauss : MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) * u x) 2 (ouGaussianMeasure m)) :
    MemLp (fun y ↦ Real.exp ((16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖y‖ ^ 2) •
      𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y) y)
      2 volume := by
  have hα₀_pos : 0 < intertwScale s₀ := intertwScale_pos hs₀
  have hu_meas_g : AEStronglyMeasurable u (ouGaussianMeasure m) := by
    have h1 := ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
      (Real.exp (-b * ‖x‖ ^ 2) : ℂ)).aestronglyMeasurable).mul hu_gauss.aestronglyMeasurable
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (Real.exp (-b * ‖x‖ ^ 2) : ℂ) * ((Real.exp (b * ‖x‖ ^ 2) : ℂ) * u x) = u x
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have hu_meas_v : AEStronglyMeasurable u volume := by
    have hsm : AEStronglyMeasurable
        (fun x ↦ (ouGaussianDensity m x)⁻¹ • (ouGaussianDensity m x • u x)) volume := by
      refine ((measurable_ouGaussianDensity m).inv.aestronglyMeasurable).smul ?_
      rw [ouGaussianMeasure_eq_withDensity] at hu_meas_g
      have hwd := (aestronglyMeasurable_withDensity_iff
        (measurable_ouGaussianDensity m).real_toNNReal).mp hu_meas_g
      refine hwd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      change ((ouGaussianDensity m x).toNNReal : ℝ) • u x = ouGaussianDensity m x • u x
      rw [Real.coe_toNNReal _ (ouGaussianDensity_pos m x).le]
    refine hsm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (ouGaussianDensity m x)⁻¹ • (ouGaussianDensity m x • u x) = u x
    rw [smul_smul, inv_mul_cancel₀ (ouGaussianDensity_pos m x).ne', one_smul]
  have hu_psi_mem : MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) * bargmannPsi u x) 2 volume := by
    have hrew : (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (b * ‖x‖ ^ 2) * bargmannPsi u x) =
        (2 * Real.pi) ^ ((m : ℝ) / 4) •
          fun x ↦ Real.sqrt (ouGaussianDensity m x) • (Real.exp (b * ‖x‖ ^ 2) * u x) := by
      ext x
      rw [Pi.smul_apply, smul_smul, ouGaussianDensity_apply, Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.exp_mul,
        ← mul_assoc, ← Real.rpow_add (by positivity),
        show (m : ℝ) / 4 + -(m : ℝ) / 2 * (1 / 2) = 0 by ring,
        Real.rpow_zero, one_mul, bargmannPsi_apply, Complex.real_smul, Complex.real_smul,
        ← mul_assoc (Real.exp (b * ‖x‖ ^ 2) : ℂ),
        ← Complex.ofReal_mul, ← mul_assoc (Real.exp (-‖x‖ ^ 2 / 2 * (1 / 2)) : ℂ),
        ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    rw [hrew]
    refine MemLp.const_smul ?_ _
    have hlt : eLpNorm
        (fun x ↦ Real.sqrt (ouGaussianDensity m x) • (Real.exp (b * ‖x‖ ^ 2) * u x)) 2 volume <
        ⊤ := by
      change eLpNorm
        (fun x ↦ Real.sqrt (ouGaussianDensity m x) •
          (((fun x : EuclideanSpace ℝ (Fin m) ↦ (Real.exp (b * ‖x‖ ^ 2) : ℂ)) * u) x)) 2 volume <
        ⊤
      rw [TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume (ouGaussianDensity m)
          (measurable_ouGaussianDensity m).aemeasurable
          (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
            (Real.exp (b * ‖x‖ ^ 2) : ℂ)).aestronglyMeasurable).mul hu_meas_v),
        ← ouGaussianMeasure_eq_withDensity]
      exact hu_gauss.eLpNorm_lt_top
    rw [memLp_iff]
    exact hlt
  let β : ℝ := 16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2
  have htarget_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.exp (β * ‖y‖ ^ 2) • 𝓕 (intertwChirped m s₀ ψ) y)
      volume :=
    ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (β * ‖y‖ ^ 2)).aestronglyMeasurable).smul hF_meas
  refine (memLp_two_iff_integrable_sq_norm htarget_meas).mpr ?_
  have hsq_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖Real.exp (b * ‖x‖ ^ 2) * bargmannPsi u x‖ ^ 2)
      volume :=
    hu_psi_mem.integrable_norm_pow two_ne_zero
  have hcomp_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin m) ↦
        ‖Real.exp (b * ‖intertwScale s₀ • y‖ ^ 2) * bargmannPsi u (intertwScale s₀ • y)‖ ^ 2)
      volume := by
    have hemb := measurableEmbedding_const_smul₀ (α := EuclideanSpace ℝ (Fin m)) hα₀_pos.ne'
    change Integrable
      ((fun x : EuclideanSpace ℝ (Fin m) ↦
        ‖Real.exp (b * ‖x‖ ^ 2) * bargmannPsi u x‖ ^ 2) ∘ fun y ↦ intertwScale s₀ • y) volume
    refine hemb.integrable_map_iff.mp ?_
    rw [Measure.map_addHaar_smul volume hα₀_pos.ne']
    exact hsq_int.smul_measure ENNReal.ofReal_ne_top
  have hmap_hint := ae_const_smul_of_pos hα₀_pos hint
  have hae_scale : ∀ᵐ y ∂volume,
      ‖Real.exp (β * ‖y‖ ^ 2) • 𝓕 (intertwChirped m s₀ ψ) y‖ ^ 2 =
        (intertwScale s₀) ^ (m : ℝ) *
          ‖Real.exp (b * ‖intertwScale s₀ • y‖ ^ 2) * bargmannPsi u (intertwScale s₀ • y)‖ ^ 2 := by
    filter_upwards [hmap_hint] with y hy
    change ‖bargmannPsi u (intertwScale s₀ • y)‖ =
      (intertwScale s₀) ^ (-(m : ℝ) / 2) *
        ‖𝓕 (intertwChirped m s₀ ψ) ((intertwScale s₀)⁻¹ • (intertwScale s₀ • y))‖ at hy
    rw [inv_smul_smul₀ hα₀_pos.ne'] at hy
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, hy, norm_smul, Real.norm_of_nonneg hα₀_pos.le]
    have hexp_eq : b * (intertwScale s₀ * ‖y‖) ^ 2 = β * ‖y‖ ^ 2 := by
      dsimp [intertwScale, β]
      ring
    rw [hexp_eq, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((intertwScale s₀) ^ (-(m : ℝ) / 2)) 2, ← Real.rpow_mul hα₀_pos.le,
      show -(m : ℝ) / 2 * (2 : ℕ) = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg hα₀_pos.le]
    have hcancel : (intertwScale s₀) ^ (m : ℝ) * ((intertwScale s₀) ^ (m : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hα₀_pos _).ne'
    rw [mul_left_comm ((intertwScale s₀) ^ (m : ℝ)),
      ← mul_assoc ((intertwScale s₀) ^ (m : ℝ)), hcancel, one_mul]
  exact (hcomp_int.const_mul ((intertwScale s₀) ^ (m : ℝ))).congr
    (hae_scale.mono fun _ hy ↦ hy.symm)

/-- **Almost-everywhere Gaussian decay transfer from Eq. (1.24)**:
if $s_0 \in J^+$ and $\|e^{-|x|^2/4} u(x)\| \le C e^{-b|x|^2}$ almost everywhere, then
$\|\mathscr{F}(e^{i\frac{\cot s_0}{4}|\cdot|^2}\psi)(y)\| \le
C (4\pi \sin s_0)^{m/2} e^{-(16 b \pi^2 \sin^2 s_0)|y|^2}$ almost everywhere. -/
theorem ae_bound_fourier_of_intertwining_ae_bound {m : ℕ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ timeIntervalJPos) {u ψ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hint : ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ =
      (4 * Real.pi * Real.sin s₀) ^ (-(m : ℝ) / 2) *
        ‖𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y)
          ((4 * Real.pi * Real.sin s₀)⁻¹ • x)‖)
    {C b : ℝ} (hu_ae : ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ ≤ C * Real.exp (-b * ‖x‖ ^ 2)) :
    ∀ᵐ y ∂volume,
      ‖𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) * ψ y) y‖ ≤
        (C * (4 * Real.pi * Real.sin s₀) ^ ((m : ℝ) / 2)) *
          Real.exp (-(16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖y‖ ^ 2) := by
  have hα₀_pos : 0 < intertwScale s₀ := intertwScale_pos hs₀
  have hmap_hint := ae_const_smul_of_pos hα₀_pos hint
  have hmap_bd := ae_const_smul_of_pos hα₀_pos hu_ae
  filter_upwards [hmap_hint, hmap_bd] with y hy1 hy2
  change ‖bargmannPsi u (intertwScale s₀ • y)‖ =
    (intertwScale s₀) ^ (-(m : ℝ) / 2) *
      ‖𝓕 (intertwChirped m s₀ ψ) ((intertwScale s₀)⁻¹ • (intertwScale s₀ • y))‖ at hy1
  rw [inv_smul_smul₀ hα₀_pos.ne'] at hy1
  rw [hy1] at hy2
  have hpos_pow : 0 < (intertwScale s₀) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hα₀_pos _
  have hmul := mul_le_mul_of_nonneg_left hy2 hpos_pow.le
  rw [← mul_assoc, ← Real.rpow_add hα₀_pos, neg_div, add_neg_cancel, Real.rpow_zero, one_mul,
    norm_smul, Real.norm_of_nonneg hα₀_pos.le] at hmul
  have hexp_eq : -b * (intertwScale s₀ * ‖y‖) ^ 2 =
      -(16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖y‖ ^ 2 := by
    dsimp [intertwScale]
    ring
  rw [hexp_eq] at hmul
  calc ‖𝓕 (intertwChirped m s₀ ψ) y‖ ≤ (intertwScale s₀) ^ ((m : ℝ) / 2) *
          (C * Real.exp (-(16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖y‖ ^ 2)) := hmul
    _ = (C * (intertwScale s₀) ^ ((m : ℝ) / 2)) *
          Real.exp (-(16 * b * Real.pi ^ 2 * Real.sin s₀ ^ 2) * ‖y‖ ^ 2) := by ring

/-! ### 6. Critical $L^\infty$ Endpoint Counterexample (Proposition 1.6) -/

/-- Critical $L^\infty$ Hardy endpoint counterexample at $a b \sin^2 s = 1/16$:
for $m = 1$, $C = 1$, $a = 1/4$, $b = 1/4$, and $s = \pi/2$, one has $a b \sin^2 s = 1/16$ and
the nonzero ground-state Hermite mode $f_0 = \Phi_0 \in L^2(\mathbb{R}^1, d\gamma)$ (representing
the constant function $\varphi \equiv 1 \in \mathscr{K}(\mathbb{R}^1)$) satisfies
$e^{i(\pi/2)\mathscr{L}} f_0 = f_0 \ne 0$ and both Gaussian decay bounds Eq. (1.30)
everywhere on $\mathbb{R}^1$. -/
theorem prop_main2_critical_counterexample :
    ∃ (f₀ : Lp ℂ 2 (ouGaussianMeasure 1)) (φ : EuclideanSpace ℝ (Fin 1) → ℂ),
      IsInClassK φ ∧
      (f₀ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[ouGaussianMeasure 1] φ ∧
      f₀ ≠ 0 ∧
      ouUnitaryGroup 1 (Real.pi / 2) f₀ = f₀ ∧
      (1 / 4 : ℝ) * (1 / 4 : ℝ) * Real.sin (Real.pi / 2) ^ 2 = 1 / 16 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        ‖bargmannPsi φ x‖ ≤ 1 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        ‖bargmannPsi φ x‖ ≤ 1 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) := by
  let φ : EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ 1
  let f₀ : Lp ℂ 2 (ouGaussianMeasure 1) := ouHermiteBasis 1 0
  have hφ_eq : ouHermitePoly (0 : Fin 1 → ℕ) = φ := by
    ext x
    simp [φ, ouHermitePoly_apply]
  have hf₀_ae : (f₀ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[ouGaussianMeasure 1] φ := by
    rw [← hφ_eq]
    exact coeFn_ouHermiteBasis 1 0
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hn : ‖f₀‖ = 1 := (ouHermiteBasis 1).orthonormal.1 0
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hfixed : ouUnitaryGroup 1 (Real.pi / 2) f₀ = f₀ := by
    dsimp only [f₀]
    rw [ouUnitaryGroup_ouHermiteBasis]
    simp
  have hcrit : (1 / 4 : ℝ) * (1 / 4 : ℝ) * Real.sin (Real.pi / 2) ^ 2 = 1 / 16 := by
    rw [Real.sin_pi_div_two]
    norm_num
  have hbd : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖bargmannPsi φ x‖ ≤ 1 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := by
    intro x
    rw [bargmannPsi_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    simp only [φ, norm_one, mul_one]
    exact le_of_eq (congrArg Real.exp (by ring))
  exact ⟨f₀, φ, isInClassK_const 1 1, hf₀_ae, hf₀_ne, hfixed, hcrit, hbd, hbd⟩

/-! ### 7. Intertwining Modulus Extraction and Reflection Invariance Helpers -/

/-- Bochner integrability of $\mathrm{bargmannPsi}\,\varphi$ on $\mathbb{R}^m$ for every
$\varphi \in \mathscr{K}(\mathbb{R}^m)$. -/
theorem integrable_bargmannPsi_of_isInClassK {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ) :
    Integrable (bargmannPsi φ) volume := by
  obtain ⟨_, ψ, hψ⟩ := hφ
  exact ψ.integrable.congr (Filter.Eventually.of_forall hψ)

/-- Extraction of the pointwise modulus identity from the Bargmann–Fourier intertwining formula on
$J^+ = (0, \pi)$. -/
theorem intertwining_modulus_of_formula {m : ℕ} {s₀ : ℝ} (hs₀ : s₀ ∈ timeIntervalJPos)
    {u φ : EuclideanSpace ℝ (Fin m) → ℂ}
    (hform : bargmannPsi u =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin m) ↦
        ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (s₀ : ℂ) / 2) /
            (Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4) *
              (((Real.sin s₀) ^ ((m : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.cot s₀ : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) *
          𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦
            Complex.exp (Complex.I * ((Real.cot s₀ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
              bargmannPsi φ z)
            ((1 / (4 * Real.pi * Real.sin s₀)) • x)) :
    ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ =
      (4 * Real.pi * Real.sin s₀) ^ (-(m : ℝ) / 2) *
        ‖𝓕 (fun y ↦ Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
          bargmannPsi φ y) ((4 * Real.pi * Real.sin s₀)⁻¹ • x)‖ := by
  have hsin_pos : 0 < Real.sin s₀ := Real.sin_pos_of_pos_of_lt_pi hs₀.1 hs₀.2
  have hfun_eq :
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (Complex.I * ((Real.cot s₀ : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) *
          bargmannPsi φ z) =
      fun y : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (Complex.I * ((Real.cot s₀ : ℂ) / 4) * (‖y‖ : ℂ) ^ 2) *
          bargmannPsi φ y := by
    ext z
    congr 2
    push_cast
    ring
  filter_upwards [hform] with x hx
  rw [hx, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le _)]
  have hexp1 : ‖Complex.exp (Complex.I * (m : ℂ) * (s₀ : ℂ) / 2)‖ = 1 := by
    have harg : Complex.I * (m : ℂ) * (s₀ : ℂ) / 2 =
        (((m : ℝ) * s₀ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hexp2 : ‖Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)‖ = 1 := by
    have harg : Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4 =
        ((Real.pi * (m : ℝ) / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hexp3 : ‖Complex.exp (Complex.I * ((Real.cot s₀ : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4)‖ = 1 := by
    have harg : Complex.I * ((Real.cot s₀ : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4 =
        ((Real.cot s₀ * ‖x‖ ^ 2 / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, hexp2, hexp3, mul_one, one_mul, mul_one, hfun_eq, one_div]
  congr 1
  rw [Real.mul_rpow (by positivity) hsin_pos.le, neg_div, Real.rpow_neg (by positivity),
    Real.rpow_neg hsin_pos.le, div_eq_mul_inv]

private lemma measurePreserving_neg_ouGaussianMeasure (m : ℕ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin m) ↦ -x)
      (ouGaussianMeasure m) (ouGaussianMeasure m) := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, ouGaussianMeasure_eq_withDensity,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hemb := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin m))).measurableEmbedding
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin m)))
  have h1 : ∫⁻ x in (fun x : EuclideanSpace ℝ (Fin m) ↦ -x) ⁻¹' s,
        ENNReal.ofReal (ouGaussianDensity m x) ∂volume =
      ∫⁻ y in s, ENNReal.ofReal (ouGaussianDensity m (-y)) ∂volume := by
    rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs,
      ← hmp.lintegral_comp_emb hemb]
    congr 1 with y
    by_cases hy : y ∈ s <;> simp [hy, ouGaussianDensity_apply]
  rw [h1]
  congr 1 with y
  simp [ouGaussianDensity_apply]

/-- Reflection invariance of $L^r(\mathbb{R}^m)$ norms of `bargmannPsi` under
$x \mapsto \varepsilon x$ with $\varepsilon \in \{1, -1\}$. -/
theorem eLpNorm_bargmannPsi_comp_sign {m : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {u v : EuclideanSpace ℝ (Fin m) → ℂ} (huv : u =ᵐ[volume] fun x ↦ v (ε • x))
    (hv : AEStronglyMeasurable v volume) (r : ℝ≥0∞) :
    eLpNorm (bargmannPsi u) r volume = eLpNorm (bargmannPsi v) r volume := by
  rcases hε with rfl | rfl
  · refine eLpNorm_congr_ae ?_
    filter_upwards [huv] with x hx
    rw [bargmannPsi_apply, hx, one_smul, ← bargmannPsi_apply]
  · have hpsi : bargmannPsi u =ᵐ[volume] bargmannPsi v ∘ fun x ↦ -x := by
      filter_upwards [huv] with x hx
      rw [Function.comp_apply, bargmannPsi_apply, hx, neg_one_smul, bargmannPsi_apply, norm_neg]
    have hv_psi : AEStronglyMeasurable (bargmannPsi v) volume :=
      ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-‖x‖ ^ 2 / 4)).aestronglyMeasurable).smul hv
    rw [eLpNorm_congr_ae hpsi]
    exact eLpNorm_comp_measurePreserving hv_psi (Measure.measurePreserving_neg volume)

/-- Transfer of almost-everywhere Gaussian bounds on `bargmannPsi` across $x \mapsto \varepsilon x$
with $\varepsilon \in \{1, -1\}$. -/
theorem ae_bound_bargmannPsi_comp_sign {m : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {u v : EuclideanSpace ℝ (Fin m) → ℂ} (huv : u =ᵐ[volume] fun x ↦ v (ε • x))
    {C b : ℝ} (hu_ae : ∀ᵐ x ∂volume, ‖bargmannPsi u x‖ ≤ C * Real.exp (-b * ‖x‖ ^ 2)) :
    ∀ᵐ x ∂volume, ‖bargmannPsi v x‖ ≤ C * Real.exp (-b * ‖x‖ ^ 2) := by
  rcases hε with rfl | rfl
  · filter_upwards [huv, hu_ae] with x hx1 hx2
    rw [bargmannPsi_apply, hx1, one_smul, ← bargmannPsi_apply] at hx2
    exact hx2
  · have hneg_ae : ∀ᵐ x ∂volume, ‖bargmannPsi v (-x)‖ ≤ C * Real.exp (-b * ‖-x‖ ^ 2) := by
      filter_upwards [huv, hu_ae] with x hx1 hx2
      rw [bargmannPsi_apply, hx1, neg_one_smul] at hx2
      rw [bargmannPsi_apply, norm_neg]
      exact hx2
    have hemb := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin m))).measurableEmbedding
    have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin m)))
    have hmap := hemb.ae_map_iff (μ := volume)
      (p := fun x ↦ ‖bargmannPsi v x‖ ≤ C * Real.exp (-b * ‖x‖ ^ 2))
    change (∀ᵐ x ∂Measure.map Neg.neg volume, _) ↔ _ at hmap
    rw [hmp.map_eq] at hmap
    exact hmap.mpr hneg_ae

/-- Transfer of Gaussian-weighted $L^2(\mathbb{R}^m, d\gamma)$ membership across
$x \mapsto \varepsilon x$ with $\varepsilon \in \{1, -1\}$. -/
theorem memLp_gaussian_comp_sign {m : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {u v : EuclideanSpace ℝ (Fin m) → ℂ} (huv : u =ᵐ[volume] fun x ↦ v (ε • x))
    {b : ℝ} (hu_gauss : MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) * u x) 2 (ouGaussianMeasure m)) :
    MemLp (fun x ↦ Real.exp (b * ‖x‖ ^ 2) * v x) 2 (ouGaussianMeasure m) := by
  have huv_g : u =ᵐ[ouGaussianMeasure m] fun x ↦ v (ε • x) :=
    ae_ouGaussianMeasure_of_ae_volume huv
  rcases hε with rfl | rfl
  · refine hu_gauss.ae_eq ?_
    filter_upwards [huv_g] with x hx
    simp [hx]
  · have hneg_mem :
        MemLp ((fun x ↦ Real.exp (b * ‖x‖ ^ 2) * v x) ∘ fun x ↦ -x) 2 (ouGaussianMeasure m) := by
      refine hu_gauss.ae_eq ?_
      filter_upwards [huv_g] with x hx
      simp [hx]
    have hmp := measurePreserving_neg_ouGaussianMeasure m
    have hmeas : AEStronglyMeasurable
        (fun x ↦ Real.exp (b * ‖x‖ ^ 2) * v x) (ouGaussianMeasure m) := by
      have hc :=
        hneg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      refine hc.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp
    have hlt : eLpNorm (fun x ↦ Real.exp (b * ‖x‖ ^ 2) * v x) 2 (ouGaussianMeasure m) < ⊤ := by
      rw [← eLpNorm_comp_measurePreserving hmeas hmp]
      exact hneg_mem.eLpNorm_lt_top
    rw [memLp_iff]
    exact hlt

end Papers.arxiv_2509_23466
