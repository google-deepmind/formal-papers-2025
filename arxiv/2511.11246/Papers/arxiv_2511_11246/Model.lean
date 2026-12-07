module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Nwe Aye and Linus Carlsson,
   "Analyzing Smoothness and Dynamics in an SEIR^{T}R^{P}D Endemic Model with Distributed Delays",
   arXiv:2511.11246, https://arxiv.org/abs/2511.11246v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DistributedDelay.ErlangChain

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# $\mathrm{SEIR}^{\mathrm{T}}\mathrm{R}^{\mathrm{P}}\mathrm{D}$ Endemic Model and Well-Posedness

Formalization of Section 2, the initial/history specification of
Section 3, the total population conservation and monotonicity relations (`\eqref{eq:total}`), and
global existence and uniqueness by the method of steps for the
$\mathrm{SEIR}^{\mathrm{T}}\mathrm{R}^{\mathrm{P}}\mathrm{D}$ distributed-delay endemic model
of Tin Nwe Aye and Linus Carlsson (`arXiv:2511.11246v2`).

## Main declarations

* `Papers.arxiv_2511_11246.IsDelayDensityOn`: compactly supported nonnegative probability density
  kernels on $[a, b]$, with projection, integrability, interval-integral reduction, continuity of
  delayed convolution integrals, and compatibility with `Dynamics.IsTimeDelayKernel` and
  `Dynamics.distributedMemory` (`Papers.arxiv_2511_11246.distributedMemory_eq`,
  `Papers.arxiv_2511_11246.IsDelayDensityOn.distributedMemory_eq_intervalIntegral`).
* `Papers.arxiv_2511_11246.IsSEIRTRPDEqs`, `Papers.arxiv_2511_11246.HasSEIRTRPDHistory`,
  `Papers.arxiv_2511_11246.HasSEIRTRPDInit`: System 1 delay differential equations, constant past
  history, and initial compartment formulas.
* `Papers.arxiv_2511_11246.totalActivePop`, `Papers.arxiv_2511_11246.totalPopWithDeaths`: active
  and cumulative population totals, conservation of `totalPopWithDeaths`, and non-increasing
  monotonicity of `totalActivePop`.
* `Papers.arxiv_2511_11246.eqOn_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exists_seirtrpdSol`,
  `Papers.arxiv_2511_11246.existsUnique_seirtrpdSol`,
  `Papers.arxiv_2511_11246.exists_seirtrpdSol_constHistory`: method-of-steps global uniqueness and
  existence on $\mathbb{R}$, plus a non-vacuous uniform-density witness
  (`Papers.arxiv_2511_11246.uniformDelayDensity`,
  `Papers.arxiv_2511_11246.seirtrpdSol_uniform_witness`).

## Source correspondence

* `\eqref{eq:kernelTau}`, `\eqref{Constant:ThetaAndL}`, `\eqref{eq:kernelRho}`,
  `\eqref{Constant:Epsilon}`: `Papers.arxiv_2511_11246.IsDelayDensityOn`.
* `\label{model:mainGenNoBirthOrNaturalDeath}`: `Papers.arxiv_2511_11246.IsSEIRTRPDEqs`.
* `\eqref{eq:HS}`, `\eqref{eq:HI}`: `Papers.arxiv_2511_11246.HasSEIRTRPDHistory`.
* `\eqref{eq:Es}`, `\eqref{eq:Rs}`, `\eqref{eq:RPs}`: `Papers.arxiv_2511_11246.HasSEIRTRPDInit`.
* `\eqref{eq:total}`: `Papers.arxiv_2511_11246.totalActivePop`,
  `Papers.arxiv_2511_11246.totalPopWithDeaths`,
  `Papers.arxiv_2511_11246.IsSEIRTRPDEqs.hasDerivAt_totalActivePop`,
  `Papers.arxiv_2511_11246.IsSEIRTRPDEqs.hasDerivAt_totalPopWithDeaths`,
  `Papers.arxiv_2511_11246.IsSEIRTRPDEqs.totalPopWithDeaths_eq`,
  `Papers.arxiv_2511_11246.IsSEIRTRPDEqs.antitoneOn_totalActivePop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2511_11246

/-! ### Delay Kernel Densities -/

/-- A real function $K : \mathbb{R} \to \mathbb{R}$ is a distributed-delay probability density on
$[a, b]$ if $a \le b$, $K$ is pointwise nonnegative, $K$ vanishes outside $[a, b]$, $K$ is
Lebesgue integrable on $\mathbb{R}$, and $\int_0^\infty K(\tau)\,\mathrm{d}\tau = 1$. -/
def IsDelayDensityOn (a b : ℝ) (K : ℝ → ℝ) : Prop :=
  a ≤ b ∧ (∀ τ, 0 ≤ K τ) ∧ (∀ τ ∉ Icc a b, K τ = 0) ∧ Integrable K volume ∧
    ∫ τ in Ioi (0 : ℝ), K τ = 1

theorem isDelayDensityOn_def (a b : ℝ) (K : ℝ → ℝ) :
    IsDelayDensityOn a b K =
      (a ≤ b ∧ (∀ τ, 0 ≤ K τ) ∧ (∀ τ ∉ Icc a b, K τ = 0) ∧ Integrable K volume ∧
        ∫ τ in Ioi (0 : ℝ), K τ = 1) := rfl

@[simp, grind =]
theorem isDelayDensityOn_iff (a b : ℝ) (K : ℝ → ℝ) :
    IsDelayDensityOn a b K ↔
      a ≤ b ∧ (∀ τ, 0 ≤ K τ) ∧ (∀ τ ∉ Icc a b, K τ = 0) ∧ Integrable K volume ∧
        ∫ τ in Ioi (0 : ℝ), K τ = 1 := Iff.rfl

theorem IsDelayDensityOn.le {a b : ℝ} {K : ℝ → ℝ} (hK : IsDelayDensityOn a b K) : a ≤ b := hK.1

theorem IsDelayDensityOn.nonneg {a b : ℝ} {K : ℝ → ℝ} (hK : IsDelayDensityOn a b K) (τ : ℝ) :
    0 ≤ K τ := hK.2.1 τ

theorem IsDelayDensityOn.eq_zero_of_notMem {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) {τ : ℝ} (hτ : τ ∉ Icc a b) : K τ = 0 := hK.2.2.1 τ hτ

theorem IsDelayDensityOn.eq_zero_of_lt {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) {τ : ℝ} (hτ : τ < a) : K τ = 0 :=
  hK.eq_zero_of_notMem fun h ↦ hτ.not_ge h.1

theorem IsDelayDensityOn.eq_zero_of_gt {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) {τ : ℝ} (hτ : b < τ) : K τ = 0 :=
  hK.eq_zero_of_notMem fun h ↦ hτ.not_ge h.2

theorem IsDelayDensityOn.eq_zero_of_neg {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) {τ : ℝ} (hτ : τ < 0) : K τ = 0 :=
  hK.eq_zero_of_lt (hτ.trans_le ha)

theorem IsDelayDensityOn.integrable {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) : Integrable K volume := hK.2.2.2.1

theorem IsDelayDensityOn.integrableOn_Ioi {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) : IntegrableOn K (Ioi (0 : ℝ)) volume :=
  hK.integrable.integrableOn

theorem IsDelayDensityOn.integral_Ioi_eq_one {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) : ∫ τ in Ioi (0 : ℝ), K τ = 1 := hK.2.2.2.2

theorem IsDelayDensityOn.integral_Icc_eq_one {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) : ∫ τ in Icc a b, K τ = 1 := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun τ hτ ↦ ha.trans hτ.1
  rw [← hK.integral_Ioi_eq_one, ← integral_Ici_eq_integral_Ioi]
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ici.nullMeasurableSet hsub
    (ae_of_all _ fun τ hτ ↦ hK.eq_zero_of_notMem hτ.2)).symm

theorem IsDelayDensityOn.integral_eq_one {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) : ∫ τ : ℝ, K τ = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ))
    (fun τ hτ ↦ hK.eq_zero_of_neg ha (not_le.mp hτ)),
    integral_Ici_eq_integral_Ioi, hK.integral_Ioi_eq_one]

/-- A Borel-measurable `IsDelayDensityOn a b K` with `0 ≤ a` defines a
`Dynamics.IsTimeDelayKernel`. -/
theorem IsDelayDensityOn.isTimeDelayKernel {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) (hKm : Measurable K) :
    Dynamics.IsTimeDelayKernel K where
  measurable := hKm
  eq_zero_of_neg _ hτ := hK.eq_zero_of_neg ha hτ
  nonneg τ _ := hK.nonneg τ
  integrableOn_Ioi := hK.integrableOn_Ioi
  integral_Ioi_eq_one := hK.integral_Ioi_eq_one

/-- Multiplying a delayed continuous profile $f(t - \tau)$ by a compactly supported delay density
$K(\tau)$ yields an integrable function on $\mathbb{R}$. -/
theorem IsDelayDensityOn.integrable_mul_comp_sub {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (Icc (t - b) (t - a))) :
    Integrable (fun τ ↦ f (t - τ) * K τ) volume := by
  have hcomp : ContinuousOn (fun τ ↦ f (t - τ)) (Icc a b) :=
    hf.comp (continuous_const.sub continuous_id').continuousOn
      fun τ hτ ↦ ⟨sub_le_sub_left hτ.2 t, sub_le_sub_left hτ.1 t⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
  have hmeas : AEStronglyMeasurable (fun τ ↦ f (t - τ) * K τ) (volume.restrict (Icc a b)) :=
    (hcomp.aestronglyMeasurable measurableSet_Icc).mul
      hK.integrable.aestronglyMeasurable.restrict
  have hintOn : IntegrableOn (fun τ ↦ f (t - τ) * K τ) (Icc a b) volume := by
    refine Integrable.mono' (hK.integrable.integrableOn.const_mul (max C 0)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg τ)]
    exact mul_le_mul_of_nonneg_right ((hC τ hτ).trans (le_max_left C 0)) (hK.nonneg τ)
  have hind : (Icc a b).indicator (fun τ ↦ f (t - τ) * K τ) = fun τ ↦ f (t - τ) * K τ := by
    ext τ
    by_cases hτ : τ ∈ Icc a b
    · exact Set.indicator_of_mem hτ _
    · rw [Set.indicator_of_notMem hτ, hK.eq_zero_of_notMem hτ, mul_zero]
  rw [← hind, integrable_indicator_iff measurableSet_Icc]
  exact hintOn

/-- Interval integrability of $\tau \mapsto f(t - \tau) K(\tau)$ on any interval $[c, d]$ when $f$
is continuous on $[t - b, t - a]$. -/
theorem IsDelayDensityOn.intervalIntegrable_mul_comp_sub {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) {f : ℝ → ℝ} {t c d : ℝ}
    (hf : ContinuousOn f (Icc (t - b) (t - a))) :
    IntervalIntegrable (fun τ ↦ f (t - τ) * K τ) volume c d :=
  (hK.integrable_mul_comp_sub hf).intervalIntegrable

/-- Reducing the half-line delay convolution $\int_0^\infty f(t - \tau) K(\tau)\,\mathrm{d}\tau$
to the compact support interval $\int_a^b f(t - \tau) K(\tau)\,\mathrm{d}\tau$ when $0 \le a$. -/
theorem IsDelayDensityOn.integral_Ioi_mul_eq_intervalIntegral {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) (f : ℝ → ℝ) (t : ℝ) :
    ∫ τ in Ioi (0 : ℝ), f (t - τ) * K τ = ∫ τ in a..b, f (t - τ) * K τ := by
  rw [intervalIntegral.integral_of_le hK.le]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
    (fun τ hτ ↦ ha.trans_lt hτ.1) ?_
  filter_upwards [volume.ae_ne a] with τ hne hmem
  have hnot : τ ∉ Icc a b := by
    rintro ⟨h1, h2⟩
    exact hmem.2 ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
  rw [hK.eq_zero_of_notMem hnot, mul_zero]

/-- Rewriting `Dynamics.distributedMemory K f t` in the order $\int_0^\infty f(t - \tau) K(\tau)
\,\mathrm{d}\tau$. -/
theorem distributedMemory_eq (K f : ℝ → ℝ) (t : ℝ) :
    Dynamics.distributedMemory K f t = ∫ τ in Ioi (0 : ℝ), f (t - τ) * K τ :=
  Dynamics.distributedMemory_real_eq K f t

/-- Rewriting `Dynamics.distributedMemory K f t` for a delay density supported on $[a, b]$ with
$0 \le a$ as the compact interval integral $\int_a^b f(t - \tau) K(\tau)\,\mathrm{d}\tau$. -/
theorem IsDelayDensityOn.distributedMemory_eq_intervalIntegral {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) (f : ℝ → ℝ) (t : ℝ) :
    Dynamics.distributedMemory K f t = ∫ τ in a..b, f (t - τ) * K τ :=
  (distributedMemory_eq K f t).trans (hK.integral_Ioi_mul_eq_intervalIntegral ha f t)

/-- Continuity of the delayed integral $t \mapsto \int_0^\infty f(t - \tau) K(\tau)\,
\mathrm{d}\tau$ on $[u, v]$ when $f$ is continuous on $[u - b, v - a]$. -/
theorem IsDelayDensityOn.continuousOn_integral_mul_comp_sub {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) {f : ℝ → ℝ} {u v : ℝ}
    (hf : ContinuousOn f (Icc (u - b) (v - a))) :
    ContinuousOn (fun t ↦ ∫ τ in Ioi (0 : ℝ), f (t - τ) * K τ) (Icc u v) := by
  simp_rw [hK.integral_Ioi_mul_eq_intervalIntegral ha f]
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have huc : UniformContinuousOn f (Icc (u - b) (v - a)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have ht_cont : ContinuousOn f (Icc (t - b) (t - a)) :=
    hf.mono (Icc_subset_Icc (sub_le_sub_right ht.1 b) (sub_le_sub_right ht.2 a))
  have ht₀_cont : ContinuousOn f (Icc (t₀ - b) (t₀ - a)) :=
    hf.mono (Icc_subset_Icc (sub_le_sub_right ht₀.1 b) (sub_le_sub_right ht₀.2 a))
  have hi_t := hK.intervalIntegrable_mul_comp_sub (c := a) (d := b) ht_cont
  have hi_t₀ := hK.intervalIntegrable_mul_comp_sub (c := a) (d := b) ht₀_cont
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_t hi_t₀]
  have hbound : ∀ τ ∈ Ioc a b,
      ‖f (t - τ) * K τ - f (t₀ - τ) * K τ‖ ≤ (ε / 2) * K τ := by
    intro τ hτ
    have hmem_t : t - τ ∈ Icc (u - b) (v - a) :=
      ⟨sub_le_sub ht.1 hτ.2, sub_le_sub ht.2 hτ.1.le⟩
    have hmem_t₀ : t₀ - τ ∈ Icc (u - b) (v - a) :=
      ⟨sub_le_sub ht₀.1 hτ.2, sub_le_sub ht₀.2 hτ.1.le⟩
    have hdist_sub : dist (t - τ) (t₀ - τ) < δ := by
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hdist
    have hdiff : |f (t - τ) - f (t₀ - τ)| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ (t - τ) hmem_t (t₀ - τ) hmem_t₀ hdist_sub
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg τ)]
    exact mul_le_mul_of_nonneg_right hdiff.le (hK.nonneg τ)
  have hint_const : IntervalIntegrable (fun τ ↦ (ε / 2) * K τ) volume a b :=
    (hK.integrable.intervalIntegrable).const_mul (ε / 2)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hK.le (ae_of_all _ hbound) hint_const
  have hK_ab : ∫ τ in a..b, K τ = 1 := by
    simpa only [one_mul] using
      (hK.integral_Ioi_mul_eq_intervalIntegral ha (fun _ ↦ 1) 0).symm.trans
        (by simpa only [one_mul] using hK.integral_Ioi_eq_one)
  rw [intervalIntegral.integral_const_mul, hK_ab, mul_one, Real.norm_eq_abs] at hnorm
  linarith

/-- Global continuity of $t \mapsto \int_0^\infty f(t - \tau) K(\tau)\,\mathrm{d}\tau$ when $f$
is globally continuous and $0 \le a$. -/
theorem IsDelayDensityOn.continuous_integral_mul_comp_sub {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t ↦ ∫ τ in Ioi (0 : ℝ), f (t - τ) * K τ) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hcontOn := hK.continuousOn_integral_mul_comp_sub ha (u := t - 1) (v := t + 1) hf.continuousOn
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-! ### System 1, History, Initial Data, and Total Population -/

/-- Solution predicate for System 1: `S` and `I`
are globally continuous on $\mathbb{R}$, `E`, `RT`, `RP`, and `D` are continuous on $[0, \infty)$,
and the six compartment ODEs with distributed delays hold for all $t > 0$. -/
def IsSEIRTRPDEqs (β Φ Ψ : ℝ → ℝ) (p γ μ : ℝ) (S E I RT RP D : ℝ → ℝ) : Prop :=
  Continuous S ∧ ContinuousOn E (Ici 0) ∧ Continuous I ∧ ContinuousOn RT (Ici 0) ∧
    ContinuousOn RP (Ici 0) ∧ ContinuousOn D (Ici 0) ∧
    ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt S (-β t * I t * S t + p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t ∧
      HasDerivAt E
        (β t * I t * S t - (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ)) t ∧
      HasDerivAt I
        ((∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) - γ * I t - μ * I t) t ∧
      HasDerivAt RT (p * γ * I t - p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t ∧
      HasDerivAt RP ((1 - p) * γ * I t) t ∧
      HasDerivAt D (μ * I t) t

theorem isSEIRTRPDEqs_def (β Φ Ψ : ℝ → ℝ) (p γ μ : ℝ) (S E I RT RP D : ℝ → ℝ) :
    IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D =
      (Continuous S ∧ ContinuousOn E (Ici 0) ∧ Continuous I ∧ ContinuousOn RT (Ici 0) ∧
        ContinuousOn RP (Ici 0) ∧ ContinuousOn D (Ici 0) ∧
        ∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt S (-β t * I t * S t + p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t ∧
          HasDerivAt E
            (β t * I t * S t -
              (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ)) t ∧
          HasDerivAt I
            ((∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) -
              γ * I t - μ * I t) t ∧
          HasDerivAt RT (p * γ * I t - p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t ∧
          HasDerivAt RP ((1 - p) * γ * I t) t ∧
          HasDerivAt D (μ * I t) t) := rfl

@[simp, grind =]
theorem isSEIRTRPDEqs_iff (β Φ Ψ : ℝ → ℝ) (p γ μ : ℝ) (S E I RT RP D : ℝ → ℝ) :
    IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D ↔
      Continuous S ∧ ContinuousOn E (Ici 0) ∧ Continuous I ∧ ContinuousOn RT (Ici 0) ∧
        ContinuousOn RP (Ici 0) ∧ ContinuousOn D (Ici 0) ∧
        ∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt S (-β t * I t * S t + p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t ∧
          HasDerivAt E
            (β t * I t * S t -
              (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ)) t ∧
          HasDerivAt I
            ((∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) -
              γ * I t - μ * I t) t ∧
          HasDerivAt RT (p * γ * I t - p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t ∧
          HasDerivAt RP ((1 - p) * γ * I t) t ∧
          HasDerivAt D (μ * I t) t := Iff.rfl

section IsSEIRTRPDEqsProjections

variable {β Φ Ψ : ℝ → ℝ} {p γ μ : ℝ} {S E I RT RP D : ℝ → ℝ}

theorem IsSEIRTRPDEqs.continuous_S (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    Continuous S := h.1

theorem IsSEIRTRPDEqs.continuousOn_E (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ContinuousOn E (Ici 0) := h.2.1

theorem IsSEIRTRPDEqs.continuous_I (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    Continuous I := h.2.2.1

theorem IsSEIRTRPDEqs.continuousOn_RT (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ContinuousOn RT (Ici 0) := h.2.2.2.1

theorem IsSEIRTRPDEqs.continuousOn_RP (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ContinuousOn RP (Ici 0) := h.2.2.2.2.1

theorem IsSEIRTRPDEqs.continuousOn_D (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) :
    ContinuousOn D (Ici 0) := h.2.2.2.2.2.1

theorem IsSEIRTRPDEqs.hasDerivAt_S (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt S (-β t * I t * S t + p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t :=
  (h.2.2.2.2.2.2 t ht).1

theorem IsSEIRTRPDEqs.hasDerivAt_E (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt E
      (β t * I t * S t - (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ)) t :=
  (h.2.2.2.2.2.2 t ht).2.1

theorem IsSEIRTRPDEqs.hasDerivAt_I (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt I
      ((∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) - γ * I t - μ * I t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.1

theorem IsSEIRTRPDEqs.hasDerivAt_RT (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt RT (p * γ * I t - p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t :=
  (h.2.2.2.2.2.2 t ht).2.2.2.1

theorem IsSEIRTRPDEqs.hasDerivAt_RP (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt RP ((1 - p) * γ * I t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.2.2.1

theorem IsSEIRTRPDEqs.hasDerivAt_D (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt D (μ * I t) t :=
  (h.2.2.2.2.2.2 t ht).2.2.2.2.2

end IsSEIRTRPDEqsProjections

/-- Constant past history data (`\eqref{eq:HS}`, `\eqref{eq:HI}`): $S(s) = c_S$ and $I(s) = c_I$
for all $s \le 0$. -/
def HasSEIRTRPDHistory (cS cI : ℝ) (S I : ℝ → ℝ) : Prop :=
  (∀ s ≤ 0, S s = cS) ∧ (∀ s ≤ 0, I s = cI)

theorem hasSEIRTRPDHistory_def (cS cI : ℝ) (S I : ℝ → ℝ) :
    HasSEIRTRPDHistory cS cI S I = ((∀ s ≤ 0, S s = cS) ∧ (∀ s ≤ 0, I s = cI)) := rfl

@[simp, grind =]
theorem hasSEIRTRPDHistory_iff (cS cI : ℝ) (S I : ℝ → ℝ) :
    HasSEIRTRPDHistory cS cI S I ↔ (∀ s ≤ 0, S s = cS) ∧ (∀ s ≤ 0, I s = cI) := Iff.rfl

theorem HasSEIRTRPDHistory.S_eq {cS cI : ℝ} {S I : ℝ → ℝ}
    (h : HasSEIRTRPDHistory cS cI S I) {s : ℝ} (hs : s ≤ 0) : S s = cS := h.1 s hs

theorem HasSEIRTRPDHistory.I_eq {cS cI : ℝ} {S I : ℝ → ℝ}
    (h : HasSEIRTRPDHistory cS cI S I) {s : ℝ} (hs : s ≤ 0) : I s = cI := h.2 s hs

theorem HasSEIRTRPDHistory.S_zero {cS cI : ℝ} {S I : ℝ → ℝ}
    (h : HasSEIRTRPDHistory cS cI S I) : S 0 = cS := h.S_eq le_rfl

theorem HasSEIRTRPDHistory.I_zero {cS cI : ℝ} {S I : ℝ → ℝ}
    (h : HasSEIRTRPDHistory cS cI S I) : I 0 = cI := h.I_eq le_rfl

/-- Initial compartment data at $t = 0$ (`\eqref{eq:Es}`, `\eqref{eq:Rs}`, `\eqref{eq:RPs}`). -/
def HasSEIRTRPDInit (β₀ θ L ε M p γ cS cI : ℝ) (Φ Ψ E RT RP : ℝ → ℝ) : Prop :=
  E 0 = β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ ∧
  RT 0 = cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ ∧
  RP 0 = (1 - p) * γ * cI * ∫ τ in θ..L, Ψ τ * τ

theorem hasSEIRTRPDInit_def (β₀ θ L ε M p γ cS cI : ℝ) (Φ Ψ E RT RP : ℝ → ℝ) :
    HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP =
      (E 0 = β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ ∧
       RT 0 = cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ ∧
       RP 0 = (1 - p) * γ * cI * ∫ τ in θ..L, Ψ τ * τ) := rfl

@[simp, grind =]
theorem hasSEIRTRPDInit_iff (β₀ θ L ε M p γ cS cI : ℝ) (Φ Ψ E RT RP : ℝ → ℝ) :
    HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP ↔
      E 0 = β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ ∧
      RT 0 = cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ ∧
      RP 0 = (1 - p) * γ * cI * ∫ τ in θ..L, Ψ τ * τ := Iff.rfl

section HasSEIRTRPDInitProjections

variable {β₀ θ L ε M p γ cS cI : ℝ} {Φ Ψ E RT RP : ℝ → ℝ}

theorem HasSEIRTRPDInit.E_zero (h : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP) :
    E 0 = β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ := h.1

theorem HasSEIRTRPDInit.RT_zero (h : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP) :
    RT 0 = cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ := h.2.1

theorem HasSEIRTRPDInit.RP_zero (h : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP) :
    RP 0 = (1 - p) * γ * cI * ∫ τ in θ..L, Ψ τ * τ := h.2.2

private lemma integral_density_mul_id_nonneg {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) : 0 ≤ ∫ τ in a..b, K τ * τ :=
  intervalIntegral.integral_nonneg hK.le fun τ hτ ↦
    mul_nonneg (hK.nonneg τ) (ha.trans hτ.1)

/-- Nonnegativity of the initial compartment values $E(0)$, $R^{\mathrm{T}}(0)$, and
$R^{\mathrm{P}}(0)$ under nonnegative model parameters and delay densities on $[0, \infty)$. -/
theorem HasSEIRTRPDInit.nonneg (h : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hβ₀ : 0 ≤ β₀) (hcS : 0 ≤ cS) (hcI : 0 ≤ cI)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) :
    0 ≤ E 0 ∧ 0 ≤ RT 0 ∧ 0 ≤ RP 0 := by
  have hΨ_int := integral_density_mul_id_nonneg hΨ hθ
  have hΦ_int := integral_density_mul_id_nonneg hΦ hε
  refine ⟨?_, ?_, ?_⟩
  · rw [h.E_zero]; positivity
  · rw [h.RT_zero]; positivity
  · rw [h.RP_zero]; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity

end HasSEIRTRPDInitProjections

/-- Active living population $N(t) = S(t) + E(t) + I(t) + R^{\mathrm{T}}(t) + R^{\mathrm{P}}(t)$
(`\eqref{eq:total}`). -/
def totalActivePop (S E I RT RP : ℝ → ℝ) (t : ℝ) : ℝ :=
  S t + E t + I t + RT t + RP t

theorem totalActivePop_def (S E I RT RP : ℝ → ℝ) (t : ℝ) :
    totalActivePop S E I RT RP t = S t + E t + I t + RT t + RP t := rfl

/-- Cumulative total population including disease deaths,
$N(t) + D(t) = S(t) + E(t) + I(t) + R^{\mathrm{T}}(t) + R^{\mathrm{P}}(t) + D(t)$. -/
def totalPopWithDeaths (S E I RT RP D : ℝ → ℝ) (t : ℝ) : ℝ :=
  totalActivePop S E I RT RP t + D t

theorem totalPopWithDeaths_def (S E I RT RP D : ℝ → ℝ) (t : ℝ) :
    totalPopWithDeaths S E I RT RP D t = totalActivePop S E I RT RP t + D t := rfl

theorem totalPopWithDeaths_eq_sum (S E I RT RP D : ℝ → ℝ) (t : ℝ) :
    totalPopWithDeaths S E I RT RP D t = S t + E t + I t + RT t + RP t + D t := rfl

private lemma eq_const_on_Ici_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f 0 t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht_pos
        (hf.mono Icc_subset_Ici_self) (fun s hs ↦ hd s hs.1)
    have hslope : (f t - f 0) / (t - 0) = 0 := hc.symm
    rw [div_eq_zero_iff] at hslope
    rcases hslope with h | h
    · exact sub_eq_zero.mp h
    · linarith

section TotalPopulationTheorems

variable {β Φ Ψ : ℝ → ℝ} {p γ μ : ℝ} {S E I RT RP D : ℝ → ℝ}

/-- Rate of change of the active population along a solution of System 1:
$\frac{\mathrm{d}}{\mathrm{d}t}(S + E + I + R^{\mathrm{T}} + R^{\mathrm{P}})(t) = -\mu I(t)$. -/
theorem IsSEIRTRPDEqs.hasDerivAt_totalActivePop
    (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalActivePop S E I RT RP) (-μ * I t) t := by
  have hsum := ((((h.hasDerivAt_S ht).add (h.hasDerivAt_E ht)).add
    (h.hasDerivAt_I ht)).add (h.hasDerivAt_RT ht)).add (h.hasDerivAt_RP ht)
  refine hsum.congr_deriv ?_
  ring

/-- Conservation of cumulative population including disease deaths:
$\frac{\mathrm{d}}{\mathrm{d}t}(N(t) + D(t)) = 0$ for all $t > 0$. -/
theorem IsSEIRTRPDEqs.hasDerivAt_totalPopWithDeaths
    (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalPopWithDeaths S E I RT RP D) 0 t := by
  refine ((h.hasDerivAt_totalActivePop ht).add (h.hasDerivAt_D ht)).congr_deriv ?_
  ring

/-- For all $t \ge 0$, the cumulative total population $N(t) + D(t)$ equals its initial value
$N(0) + D(0)$. -/
theorem IsSEIRTRPDEqs.totalPopWithDeaths_eq
    (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D) {t : ℝ} (ht : 0 ≤ t) :
    totalPopWithDeaths S E I RT RP D t = totalPopWithDeaths S E I RT RP D 0 := by
  have hcont : ContinuousOn (totalPopWithDeaths S E I RT RP D) (Ici 0) :=
    ((((h.continuous_S.continuousOn.add h.continuousOn_E).add h.continuous_I.continuousOn).add
      h.continuousOn_RT).add h.continuousOn_RP).add h.continuousOn_D
  exact eq_const_on_Ici_of_hasDerivAt_zero hcont
    (fun s hs ↦ h.hasDerivAt_totalPopWithDeaths hs) ht

/-- When $\mu \ge 0$ and $I(t) \ge 0$ for $t > 0$, the active population $N(t)$ is non-increasing
on $[0, \infty)$. -/
theorem IsSEIRTRPDEqs.antitoneOn_totalActivePop
    (h : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hμ : 0 ≤ μ) (hI : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ I t) :
    AntitoneOn (totalActivePop S E I RT RP) (Ici 0) := by
  have hcont : ContinuousOn (totalActivePop S E I RT RP) (Ici 0) :=
    (((h.continuous_S.continuousOn.add h.continuousOn_E).add h.continuous_I.continuousOn).add
      h.continuousOn_RT).add h.continuousOn_RP
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -μ * I t)
    (convex_Ici 0) hcont ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.hasDerivAt_totalActivePop ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hIt : 0 ≤ I t := hI t ht
    nlinarith

end TotalPopulationTheorems

/-! ### Method-of-Steps Uniqueness -/

private lemma eq_zero_on_Icc_of_hasDerivAt_mul {a b : ℝ} (hab : a ≤ b) {P g : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc a b)) (hPa : P a = 0)
    (hg_cont : ContinuousOn g (Icc a b)) (hPd : ∀ u ∈ Ioc a b, HasDerivAt P (g u * P u) u) :
    EqOn P 0 (Icc a b) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hPa
  · have hIoc_sub : Ioc a t ⊆ Ioc a b := Ioc_subset_Ioc_right ht.2
    have hJ : ∀ s ∈ Ioc a t, P t = Real.exp (∫ u in s..t, g u) * P s := fun s hs ↦ by
      simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
        (J := Ioc a b) ordConnected_Ioc (hg_cont.mono Ioc_subset_Icc_self)
        (fun u hu ↦ (hPd u hu).hasDerivWithinAt) (hIoc_sub hs) ⟨hat, ht.2⟩
    have hne : (𝓝[Ioc a t] a).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioc hat.ne]; exact left_mem_Icc.mpr hat.le)
    have hg_int : IntervalIntegrable g volume a t :=
      (hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc hat.le
    have h_prim : ContinuousOn (fun s ↦ ∫ u in s..t, g u) (Icc a t) := by
      have h1 : ContinuousOn (fun s ↦ ∫ u in a..s, g u) (Icc a t) := by
        simpa only [uIcc_of_le hat.le] using
          intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
      have h2 : EqOn (fun s ↦ ∫ u in s..t, g u) (fun s ↦ (∫ u in a..t, g u) - ∫ u in a..s, g u)
          (Icc a t) := fun s hs ↦ by
        have hsub1 : IntervalIntegrable g volume a s :=
          hg_int.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hat.le] using hs))
        have hsub2 : IntervalIntegrable g volume s t :=
          hg_int.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hat.le] using hs))
        linarith [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
      exact (continuousOn_const.sub h1).congr h2
    have h_exp : Tendsto (fun s ↦ Real.exp (∫ u in s..t, g u)) (𝓝[Ioc a t] a)
        (𝓝 (Real.exp (∫ u in a..t, g u))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((h_prim a (left_mem_Icc.mpr hat.le)).mono_left
          (nhdsWithin_mono _ Ioc_subset_Icc_self)))
    have h_P : Tendsto P (𝓝[Ioc a t] a) (𝓝 (P a)) :=
      (hP_cont a ⟨le_rfl, hab⟩).mono_left (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_right ht.2)))
    have h_prod : Tendsto (fun s ↦ Real.exp (∫ u in s..t, g u) * P s) (𝓝[Ioc a t] a)
        (𝓝 (Real.exp (∫ u in a..t, g u) * 0)) := by
      simpa only [hPa] using h_exp.mul h_P
    rw [mul_zero] at h_prod
    have h_const : Tendsto (fun _ ↦ P t) (𝓝[Ioc a t] a) (𝓝 (P t)) := tendsto_const_nhds
    have h_eq : (fun s ↦ Real.exp (∫ u in s..t, g u) * P s) =ᶠ[𝓝[Ioc a t] a] (fun _ ↦ P t) :=
      eventually_nhdsWithin_iff.mpr (.of_forall fun s hs ↦ (hJ s hs).symm)
    exact tendsto_nhds_unique (h_const.congr' h_eq.symm) h_prod

/-- Method-of-steps uniqueness for System 1: any two solutions sharing past history for `S, I` on
$(-\infty, 0]$ and initial values for `E, RT, RP, D` at $0$ agree globally for `S, I` on
$\mathbb{R}$ and on $[0, \infty)$ for `E, RT, RP, D`. -/
theorem eqOn_of_isSEIRTRPDEqs
    {β Φ Ψ : ℝ → ℝ} {p γ μ θ L ε M : ℝ}
    {S₁ E₁ I₁ RT₁ RP₁ D₁ S₂ E₂ I₂ RT₂ RP₂ D₂ : ℝ → ℝ}
    (hβ : Continuous β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (h₁ : IsSEIRTRPDEqs β Φ Ψ p γ μ S₁ E₁ I₁ RT₁ RP₁ D₁)
    (h₂ : IsSEIRTRPDEqs β Φ Ψ p γ μ S₂ E₂ I₂ RT₂ RP₂ D₂)
    (hS0 : EqOn S₁ S₂ (Iic 0)) (hI0 : EqOn I₁ I₂ (Iic 0))
    (hE0 : E₁ 0 = E₂ 0) (hRT0 : RT₁ 0 = RT₂ 0) (hRP0 : RP₁ 0 = RP₂ 0) (hD0 : D₁ 0 = D₂ 0) :
    S₁ = S₂ ∧ I₁ = I₂ ∧
      EqOn E₁ E₂ (Ici 0) ∧ EqOn RT₁ RT₂ (Ici 0) ∧ EqOn RP₁ RP₂ (Ici 0) ∧ EqOn D₁ D₂ (Ici 0) := by
  set δ : ℝ := min θ ε
  have hδ : 0 < δ := lt_min hθ hε
  have hδθ : δ ≤ θ := min_le_left θ ε
  have hδε : δ ≤ ε := min_le_right θ ε
  have hstep : ∀ k : ℕ, EqOn S₁ S₂ (Iic ((k : ℝ) * δ)) ∧ EqOn I₁ I₂ (Iic ((k : ℝ) * δ)) := by
    intro k
    induction k with
    | zero => simpa using And.intro hS0 hI0
    | succ k ih =>
      set a : ℝ := (k : ℝ) * δ
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have hab : a ≤ b := by
        dsimp only [a, b]
        push_cast
        linarith
      have hba : b - δ = a := by
        dsimp only [a, b]
        push_cast
        ring
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hδ.le
      have hI_int_eq : ∀ t ∈ Ioc a b,
          (∫ τ in Ioi (0 : ℝ), β (t - τ) * I₁ (t - τ) * S₁ (t - τ) * Ψ τ) =
          (∫ τ in Ioi (0 : ℝ), β (t - τ) * I₂ (t - τ) * S₂ (t - τ) * Ψ τ) := by
        intro t ht
        congr 1
        ext τ
        by_cases hτ : τ ∈ Icc θ L
        · have hsub : t - τ ≤ a := by linarith [ht.2, hτ.1, hδθ, hba]
          rw [ih.2 hsub, ih.1 hsub]
        · rw [hΨ.eq_zero_of_notMem hτ, mul_zero, mul_zero]
      have hI_diff_Ioc : EqOn (I₁ - I₂) 0 (Icc a b) := by
        refine eq_zero_on_Icc_of_hasDerivAt_mul hab (g := fun _ ↦ -(γ + μ))
          (h₁.continuous_I.sub h₂.continuous_I).continuousOn
          (sub_eq_zero.mpr (ih.2 le_rfl)) continuousOn_const fun u hu ↦ ?_
        have hu0 : 0 < u := ha0.trans_lt hu.1
        refine ((h₁.hasDerivAt_I hu0).sub (h₂.hasDerivAt_I hu0)).congr_deriv ?_
        rw [hI_int_eq u hu]
        simp only [Pi.sub_apply]
        ring
      have hI_succ : EqOn I₁ I₂ (Iic b) := by
        intro t ht
        rcases le_or_gt t a with hta | hat
        · exact ih.2 hta
        · exact sub_eq_zero.mp (hI_diff_Ioc ⟨hat.le, ht⟩)
      have hS_int_eq : ∀ t ∈ Ioc a b,
          (∫ ρ in Ioi (0 : ℝ), I₁ (t - ρ) * Φ ρ) =
          (∫ ρ in Ioi (0 : ℝ), I₂ (t - ρ) * Φ ρ) := by
        intro t ht
        congr 1
        ext ρ
        by_cases hρ : ρ ∈ Icc ε M
        · have hsub : t - ρ ≤ a := by linarith [ht.2, hρ.1, hδε, hba]
          rw [ih.2 hsub]
        · rw [hΦ.eq_zero_of_notMem hρ, mul_zero, mul_zero]
      have hS_diff_Icc : EqOn (S₁ - S₂) 0 (Icc a b) := by
        refine eq_zero_on_Icc_of_hasDerivAt_mul hab (g := fun u ↦ -β u * I₁ u)
          (h₁.continuous_S.sub h₂.continuous_S).continuousOn
          (sub_eq_zero.mpr (ih.1 le_rfl))
          (hβ.neg.mul h₁.continuous_I).continuousOn fun u hu ↦ ?_
        have hu0 : 0 < u := ha0.trans_lt hu.1
        refine ((h₁.hasDerivAt_S hu0).sub (h₂.hasDerivAt_S hu0)).congr_deriv ?_
        rw [hS_int_eq u hu, hI_succ hu.2]
        simp only [Pi.sub_apply]
        ring
      have hS_succ : EqOn S₁ S₂ (Iic b) := by
        intro t ht
        rcases le_or_gt t a with hta | hat
        · exact ih.1 hta
        · exact sub_eq_zero.mp (hS_diff_Icc ⟨hat.le, ht⟩)
      exact ⟨hS_succ, hI_succ⟩
  have hS_eq : S₁ = S₂ := by
    ext t
    obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
    exact (hstep k).1 ((div_lt_iff₀ hδ).mp hk).le
  have hI_eq : I₁ = I₂ := by
    ext t
    obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
    exact (hstep k).2 ((div_lt_iff₀ hδ).mp hk).le
  subst hS_eq hI_eq
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have heq := eq_const_on_Ici_of_hasDerivAt_zero
      (h₁.continuousOn_E.sub h₂.continuousOn_E)
      (fun u hu ↦ ((h₁.hasDerivAt_E hu).sub (h₂.hasDerivAt_E hu)).congr_deriv (by ring)) ht
    exact sub_eq_zero.mp (by simpa [hE0] using heq)
  · intro t ht
    have heq := eq_const_on_Ici_of_hasDerivAt_zero
      (h₁.continuousOn_RT.sub h₂.continuousOn_RT)
      (fun u hu ↦ ((h₁.hasDerivAt_RT hu).sub (h₂.hasDerivAt_RT hu)).congr_deriv (by ring)) ht
    exact sub_eq_zero.mp (by simpa [hRT0] using heq)
  · intro t ht
    have heq := eq_const_on_Ici_of_hasDerivAt_zero
      (h₁.continuousOn_RP.sub h₂.continuousOn_RP)
      (fun u hu ↦ ((h₁.hasDerivAt_RP hu).sub (h₂.hasDerivAt_RP hu)).congr_deriv (by ring)) ht
    exact sub_eq_zero.mp (by simpa [hRP0] using heq)
  · intro t ht
    have heq := eq_const_on_Ici_of_hasDerivAt_zero
      (h₁.continuousOn_D.sub h₂.continuousOn_D)
      (fun u hu ↦ ((h₁.hasDerivAt_D hu).sub (h₂.hasDerivAt_D hu)).congr_deriv (by ring)) ht
    exact sub_eq_zero.mp (by simpa [hD0] using heq)

/-! ### Method-of-Steps Global Existence Construction -/

private noncomputable def solveLinearConstRate (k t₀ y₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-k * (t - t₀)) * (y₀ + ∫ s in t₀..t, Real.exp (k * (s - t₀)) * g s)

private lemma solveLinearConstRate_at (k t₀ y₀ : ℝ) (g : ℝ → ℝ) :
    solveLinearConstRate k t₀ y₀ g t₀ = y₀ := by
  simp [solveLinearConstRate]

private lemma continuous_solveLinearConstRate (k t₀ y₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (solveLinearConstRate k t₀ y₀ g) := by
  have hint : Continuous fun s ↦ Real.exp (k * (s - t₀)) * g s :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul hg
  have hprim : Continuous fun t ↦ ∫ s in t₀..t, Real.exp (k * (s - t₀)) * g s :=
    Differentiable.continuous fun t ↦
      (hint.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
    (continuous_const.add hprim)

private lemma hasDerivAt_solveLinearConstRate (k t₀ y₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) :
    HasDerivAt (solveLinearConstRate k t₀ y₀ g)
      (g t - k * solveLinearConstRate k t₀ y₀ g t) t := by
  have hint : Continuous fun s ↦ Real.exp (k * (s - t₀)) * g s :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul hg
  have hprim : HasDerivAt (fun r ↦ y₀ + ∫ s in t₀..r, Real.exp (k * (s - t₀)) * g s)
      (Real.exp (k * (t - t₀)) * g t) t :=
    ((hint.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add y₀
  have hexp : HasDerivAt (fun r ↦ Real.exp (-k * (r - t₀)))
      (-k * Real.exp (-k * (t - t₀))) t :=
    ((((hasDerivAt_id' t).sub_const t₀).const_mul (-k)).exp).congr_deriv (by ring)
  refine (hexp.mul hprim).congr_deriv ?_
  dsimp only [solveLinearConstRate]
  have hcancel : Real.exp (-k * (t - t₀)) * Real.exp (k * (t - t₀)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  calc (-k * Real.exp (-k * (t - t₀))) *
          (y₀ + ∫ s in t₀..t, Real.exp (k * (s - t₀)) * g s) +
        Real.exp (-k * (t - t₀)) * (Real.exp (k * (t - t₀)) * g t)
      = -k * (Real.exp (-k * (t - t₀)) *
          (y₀ + ∫ s in t₀..t, Real.exp (k * (s - t₀)) * g s)) +
          (Real.exp (-k * (t - t₀)) * Real.exp (k * (t - t₀))) * g t := by ring
    _ = g t - k * (Real.exp (-k * (t - t₀)) *
          (y₀ + ∫ s in t₀..t, Real.exp (k * (s - t₀)) * g s)) := by
        rw [hcancel]; ring

private noncomputable def solveLinearVarRate (a f : ℝ → ℝ) (t₀ y₀ : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in t₀..t, a s)) *
    (y₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, a u) * f s)

private lemma solveLinearVarRate_at (a f : ℝ → ℝ) (t₀ y₀ : ℝ) :
    solveLinearVarRate a f t₀ y₀ t₀ = y₀ := by
  simp [solveLinearVarRate]

private lemma continuous_solveLinearVarRate {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : Continuous f) (t₀ y₀ : ℝ) :
    Continuous (solveLinearVarRate a f t₀ y₀) := by
  have hP : Continuous fun t ↦ ∫ s in t₀..t, a s :=
    Differentiable.continuous fun t ↦
      (ha.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt
  have hint : Continuous fun s ↦ Real.exp (∫ u in t₀..s, a u) * f s :=
    (Real.continuous_exp.comp hP).mul hf
  have hprim : Continuous fun t ↦ ∫ s in t₀..t, Real.exp (∫ u in t₀..s, a u) * f s :=
    Differentiable.continuous fun t ↦
      (hint.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt
  exact (Real.continuous_exp.comp hP.neg).mul (continuous_const.add hprim)

private lemma hasDerivAt_solveLinearVarRate {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : Continuous f) (t₀ y₀ : ℝ) (t : ℝ) :
    HasDerivAt (solveLinearVarRate a f t₀ y₀)
      (-a t * solveLinearVarRate a f t₀ y₀ t + f t) t := by
  have hP : Continuous fun s ↦ ∫ u in t₀..s, a u :=
    Differentiable.continuous fun s ↦
      (ha.integral_hasStrictDerivAt t₀ s).hasDerivAt.differentiableAt
  have hP_deriv : HasDerivAt (fun s ↦ ∫ u in t₀..s, a u) (a t) t :=
    (ha.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hexp : HasDerivAt (fun r ↦ Real.exp (-(∫ s in t₀..r, a s)))
      (-a t * Real.exp (-(∫ s in t₀..t, a s))) t :=
    (hP_deriv.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hint : Continuous fun s ↦ Real.exp (∫ u in t₀..s, a u) * f s :=
    (Real.continuous_exp.comp hP).mul hf
  have hprim : HasDerivAt (fun r ↦ y₀ + ∫ s in t₀..r, Real.exp (∫ u in t₀..s, a u) * f s)
      (Real.exp (∫ u in t₀..t, a u) * f t) t :=
    ((hint.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add y₀
  refine (hexp.mul hprim).congr_deriv ?_
  dsimp only [solveLinearVarRate]
  have hcancel : Real.exp (-(∫ s in t₀..t, a s)) * Real.exp (∫ u in t₀..t, a u) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (-a t * Real.exp (-(∫ s in t₀..t, a s))) *
          (y₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, a u) * f s) +
        Real.exp (-(∫ s in t₀..t, a s)) * (Real.exp (∫ u in t₀..t, a u) * f t)
      = -a t * (Real.exp (-(∫ s in t₀..t, a s)) *
          (y₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, a u) * f s)) +
          (Real.exp (-(∫ s in t₀..t, a s)) * Real.exp (∫ u in t₀..t, a u)) * f t := by ring
    _ = -a t * (Real.exp (-(∫ s in t₀..t, a s)) *
          (y₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, a u) * f s)) + f t := by
        rw [hcancel, one_mul]

private lemma continuous_glue_if_le {prev next : ℝ → ℝ} {t₀ : ℝ}
    (hp : Continuous prev) (hn : Continuous next) (heq : prev t₀ = next t₀) :
    Continuous (fun t ↦ if t ≤ t₀ then prev t else next t) :=
  Continuous.if_le hp hn continuous_id continuous_const (fun t ht ↦ by simp [ht, heq])

private lemma hasDerivAt_glue_at {prev next : ℝ → ℝ} {t₀ d : ℝ}
    (heq : prev t₀ = next t₀) (hprev : HasDerivAt prev d t₀) (hnext : HasDerivAt next d t₀) :
    HasDerivAt (fun t ↦ if t ≤ t₀ then prev t else next t) d t₀ := by
  have hleft : HasDerivWithinAt (fun t ↦ if t ≤ t₀ then prev t else next t) d (Iic t₀) t₀ :=
    hprev.hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
  have hright : HasDerivWithinAt (fun t ↦ if t ≤ t₀ then prev t else next t) d (Ici t₀) t₀ := by
    refine hnext.hasDerivWithinAt.congr (fun s (hs : t₀ ≤ s) ↦ ?_) (by rw [ite_eq_left le_rfl, heq])
    rcases eq_or_lt_of_le hs with rfl | hlt
    · rw [ite_eq_left le_rfl, heq]
    · rw [ite_eq_right (not_le.mpr hlt)]
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private noncomputable def seirtrpdForceI (β Ψ S I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ

private noncomputable def seirtrpdForceS (Φ : ℝ → ℝ) (p γ : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ

private noncomputable def seirtrpdNextStep
    (β Φ Ψ : ℝ → ℝ) (p γ μ δ : ℝ) (k : ℕ) (prev : (ℝ → ℝ) × (ℝ → ℝ)) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  let t₀ := (k : ℝ) * δ
  let F_I := seirtrpdForceI β Ψ prev.1 prev.2
  let u_I := solveLinearConstRate (γ + μ) t₀ (prev.2 t₀) F_I
  let I_next := fun t ↦ if t ≤ t₀ then prev.2 t else u_I t
  let F_S := seirtrpdForceS Φ p γ prev.2
  let u_S := solveLinearVarRate (fun t ↦ β t * I_next t) F_S t₀ (prev.1 t₀)
  let S_next := fun t ↦ if t ≤ t₀ then prev.1 t else u_S t
  (S_next, I_next)

private noncomputable def seirtrpdStepSeq
    (β Φ Ψ hS hI : ℝ → ℝ) (p γ μ δ : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun t ↦ hS (min t 0), fun t ↦ hI (min t 0))
  | k + 1 => seirtrpdNextStep β Φ Ψ p γ μ δ k (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k)

private lemma seirtrpdStepSeq_le_step {β Φ Ψ hS hI : ℝ → ℝ} {p γ μ δ : ℝ}
    (k : ℕ) {t : ℝ} (ht : t ≤ (k : ℝ) * δ) :
    (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (k + 1)).1 t =
      (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k).1 t ∧
    (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (k + 1)).2 t =
      (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k).2 t := by
  simp only [seirtrpdStepSeq, seirtrpdNextStep, ite_eq_left ht, and_self]

private lemma seirtrpdStepSeq_mono {β Φ Ψ hS hI : ℝ → ℝ} {p γ μ δ : ℝ}
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ (m : ℝ) * δ) (hδ : 0 ≤ δ) :
    (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ n).1 t =
      (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ m).1 t ∧
    (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ n).2 t =
      (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ m).2 t := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have ht' : t ≤ (n : ℝ) * δ :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn') hδ)
      obtain ⟨h1, h2⟩ := seirtrpdStepSeq_le_step n ht'
      obtain ⟨ih1, ih2⟩ := ih hmn'
      exact ⟨h1.trans ih1, h2.trans ih2⟩

private lemma seirtrpdStepSeq_props
    {β Φ Ψ hS hI : ℝ → ℝ} (p γ μ : ℝ) {θ L ε M : ℝ}
    (hβ : Continuous β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hhS : ContinuousOn hS (Iic 0)) (hhI : ContinuousOn hI (Iic 0)) (k : ℕ) :
    let δ := min θ ε
    let st := seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k
    Continuous st.1 ∧ Continuous st.2 ∧
      (∀ t ≤ 0, st.1 t = hS t ∧ st.2 t = hI t) ∧
      (∀ m, k = m + 1 →
        (∀ t ∈ Ioc 0 (((m + 1 : ℕ) : ℝ) * δ),
          HasDerivAt st.2
            (seirtrpdForceI β Ψ st.1 st.2 t - γ * st.2 t - μ * st.2 t) t ∧
          HasDerivAt st.1
            (-β t * st.2 t * st.1 t + seirtrpdForceS Φ p γ st.2 t) t)) := by
  set δ := min θ ε
  have hδ : 0 < δ := lt_min hθ hε
  have hδθ : δ ≤ θ := min_le_left θ ε
  have hδε : δ ≤ ε := min_le_right θ ε
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, fun m hm ↦ by omega⟩
    · exact hhS.comp_continuous (continuous_id.min continuous_const) fun t ↦ min_le_right t 0
    · exact hhI.comp_continuous (continuous_id.min continuous_const) fun t ↦ min_le_right t 0
    · intro t ht
      simp [seirtrpdStepSeq, min_eq_left ht]
  | succ k ih =>
    rcases ih with ⟨hS_cont, hI_cont, hhist, hderiv⟩
    set prev := seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k
    set t₀ : ℝ := (k : ℝ) * δ
    set F_I := seirtrpdForceI β Ψ prev.1 prev.2
    set u_I := solveLinearConstRate (γ + μ) t₀ (prev.2 t₀) F_I
    set I_next : ℝ → ℝ := fun t ↦ if t ≤ t₀ then prev.2 t else u_I t
    set F_S := seirtrpdForceS Φ p γ prev.2
    set u_S := solveLinearVarRate (fun t ↦ β t * I_next t) F_S t₀ (prev.1 t₀)
    set S_next : ℝ → ℝ := fun t ↦ if t ≤ t₀ then prev.1 t else u_S t
    have hF_I_cont : Continuous F_I := by
      have hprod : Continuous fun t ↦ β t * prev.2 t * prev.1 t := (hβ.mul hI_cont).mul hS_cont
      exact hΨ.continuous_integral_mul_comp_sub hθ.le hprod
    have hF_S_cont : Continuous F_S :=
      continuous_const.mul (hΦ.continuous_integral_mul_comp_sub hε.le hI_cont)
    have hu_I_at : u_I t₀ = prev.2 t₀ := solveLinearConstRate_at _ _ _ _
    have hu_I_cont : Continuous u_I := continuous_solveLinearConstRate _ _ _ hF_I_cont
    have hI_next_cont : Continuous I_next :=
      continuous_glue_if_le hI_cont hu_I_cont hu_I_at.symm
    have ha_cont : Continuous fun t ↦ β t * I_next t := hβ.mul hI_next_cont
    have hu_S_at : u_S t₀ = prev.1 t₀ := solveLinearVarRate_at _ _ _ _
    have hu_S_cont : Continuous u_S := continuous_solveLinearVarRate ha_cont hF_S_cont _ _
    have hS_next_cont : Continuous S_next :=
      continuous_glue_if_le hS_cont hu_S_cont hu_S_at.symm
    have ht₀_nonneg : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg k) hδ.le
    have hS_eq_prev : ∀ t ≤ t₀, S_next t = prev.1 t := fun t ht ↦ ite_eq_left ht
    have hI_eq_prev : ∀ t ≤ t₀, I_next t = prev.2 t := fun t ht ↦ ite_eq_left ht
    have hforceI_eq : ∀ t ≤ ((k + 1 : ℕ) : ℝ) * δ,
        seirtrpdForceI β Ψ S_next I_next t = F_I t := by
      intro t ht
      dsimp only [seirtrpdForceI, F_I]
      congr 1
      ext τ
      by_cases hτ : τ ∈ Icc θ L
      · have hsub : t - τ ≤ t₀ := by
          dsimp only [t₀]
          push_cast at ht
          linarith [hτ.1, hδθ]
        rw [hI_eq_prev _ hsub, hS_eq_prev _ hsub]
      · rw [hΨ.eq_zero_of_notMem hτ, mul_zero, mul_zero]
    have hforceS_eq : ∀ t ≤ ((k + 1 : ℕ) : ℝ) * δ,
        seirtrpdForceS Φ p γ I_next t = F_S t := by
      intro t ht
      dsimp only [seirtrpdForceS, F_S]
      congr 2
      ext ρ
      by_cases hρ : ρ ∈ Icc ε M
      · have hsub : t - ρ ≤ t₀ := by
          dsimp only [t₀]
          push_cast at ht
          linarith [hρ.1, hδε]
        rw [hI_eq_prev _ hsub]
      · rw [hΦ.eq_zero_of_notMem hρ, mul_zero, mul_zero]
    refine ⟨hS_next_cont, hI_next_cont, ?_, fun m hm ↦ ?_⟩
    · intro t ht
      change S_next t = hS t ∧ I_next t = hI t
      have ht_le : t ≤ t₀ := ht.trans ht₀_nonneg
      rw [hS_eq_prev t ht_le, hI_eq_prev t ht_le]
      exact hhist t ht
    · have hk_eq : k = m := Nat.succ.inj hm
      intro t ht
      rw [← hk_eq] at ht
      have ht_bnd : t ≤ ((k + 1 : ℕ) : ℝ) * δ := ht.2
      have hu_I_deriv := fun s ↦
        hasDerivAt_solveLinearConstRate (γ + μ) t₀ (prev.2 t₀) hF_I_cont s
      have hu_S_deriv := fun s ↦
        hasDerivAt_solveLinearVarRate ha_cont hF_S_cont t₀ (prev.1 t₀) s
      have hI_deriv_t : HasDerivAt I_next
          (seirtrpdForceI β Ψ S_next I_next t - γ * I_next t - μ * I_next t) t := by
        rw [hforceI_eq t ht_bnd]
        rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · cases k with
          | zero =>
            have ht₀_z : t₀ = 0 := by simp [t₀]
            linarith [ht.1, hlt, ht₀_z]
          | succ m =>
            have ht_prev : t ∈ Ioc 0 (((m + 1 : ℕ) : ℝ) * δ) := ⟨ht.1, hlt.le⟩
            have hprev_d := (hderiv m rfl t ht_prev).1
            rw [hI_eq_prev t hlt.le]
            exact hprev_d.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hI_eq_prev s hs.le)
        · cases k with
          | zero =>
            have ht₀_z : t₀ = 0 := by simp [t₀]
            linarith [ht.1, ht₀_z]
          | succ m =>
            have ht₀_prev : t₀ ∈ Ioc 0 (((m + 1 : ℕ) : ℝ) * δ) := ⟨ht.1, le_rfl⟩
            have hprev_d := (hderiv m rfl t₀ ht₀_prev).1
            have hright_d : HasDerivAt u_I (F_I t₀ - γ * prev.2 t₀ - μ * prev.2 t₀) t₀ := by
              refine (hu_I_deriv t₀).congr_deriv ?_
              rw [show solveLinearConstRate (γ + μ) t₀ (prev.2 t₀) F_I t₀ = prev.2 t₀ from
                hu_I_at]
              ring
            rw [hI_eq_prev t₀ le_rfl]
            exact hasDerivAt_glue_at hu_I_at.symm hprev_d hright_d
        · have hI_ev : I_next =ᶠ[𝓝 t] u_I :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : t₀ < s) ↦
              ite_eq_right (not_le.mpr hs)
          have hI_val : I_next t = u_I t := ite_eq_right (not_le.mpr hgt)
          rw [hI_val]
          exact ((hu_I_deriv t).congr_deriv (by ring)).congr_of_eventuallyEq hI_ev
      have hS_deriv_t : HasDerivAt S_next
          (-β t * I_next t * S_next t + seirtrpdForceS Φ p γ I_next t) t := by
        rw [hforceS_eq t ht_bnd]
        rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · cases k with
          | zero =>
            have ht₀_z : t₀ = 0 := by simp [t₀]
            linarith [ht.1, hlt, ht₀_z]
          | succ m =>
            have ht_prev : t ∈ Ioc 0 (((m + 1 : ℕ) : ℝ) * δ) := ⟨ht.1, hlt.le⟩
            have hprev_d := (hderiv m rfl t ht_prev).2
            rw [hS_eq_prev t hlt.le, hI_eq_prev t hlt.le]
            exact hprev_d.congr_of_eventuallyEq
              (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hS_eq_prev s hs.le)
        · cases k with
          | zero =>
            have ht₀_z : t₀ = 0 := by simp [t₀]
            linarith [ht.1, ht₀_z]
          | succ m =>
            have ht₀_prev : t₀ ∈ Ioc 0 (((m + 1 : ℕ) : ℝ) * δ) := ⟨ht.1, le_rfl⟩
            have hprev_d := (hderiv m rfl t₀ ht₀_prev).2
            have hright_d : HasDerivAt u_S (-β t₀ * prev.2 t₀ * prev.1 t₀ + F_S t₀) t₀ := by
              refine (hu_S_deriv t₀).congr_deriv ?_
              rw [show solveLinearVarRate (fun t ↦ β t * I_next t) F_S t₀ (prev.1 t₀) t₀ =
                prev.1 t₀ from hu_S_at, hI_eq_prev t₀ le_rfl]
              ring
            rw [hS_eq_prev t₀ le_rfl, hI_eq_prev t₀ le_rfl]
            exact hasDerivAt_glue_at hu_S_at.symm hprev_d hright_d
        · have hS_ev : S_next =ᶠ[𝓝 t] u_S :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : t₀ < s) ↦
              ite_eq_right (not_le.mpr hs)
          have hS_val : S_next t = u_S t := ite_eq_right (not_le.mpr hgt)
          rw [hS_val]
          exact ((hu_S_deriv t).congr_deriv (by ring)).congr_of_eventuallyEq hS_ev
      exact ⟨hI_deriv_t, hS_deriv_t⟩

/-- Global existence of a solution to System 1 for any continuous past history `hS, hI` on
$(-\infty, 0]$ and prescribed initial compartment values `E₀, RT₀, RP₀, D₀` at $t = 0$. -/
theorem exists_seirtrpdSol
    {β Φ Ψ hS hI : ℝ → ℝ} {θ L ε M : ℝ} (p γ μ E₀ RT₀ RP₀ D₀ : ℝ)
    (hβ : Continuous β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hhS : ContinuousOn hS (Iic 0)) (hhI : ContinuousOn hI (Iic 0)) :
    ∃ S E I RT RP D : ℝ → ℝ,
      IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D ∧
        EqOn S hS (Iic 0) ∧ EqOn I hI (Iic 0) ∧
        E 0 = E₀ ∧ RT 0 = RT₀ ∧ RP 0 = RP₀ ∧ D 0 = D₀ := by
  set δ := min θ ε
  have hδ : 0 < δ := lt_min hθ hε
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (max t 0 / δ) + 1
  have hidx_gt : ∀ t : ℝ, t < (idx t : ℝ) * δ := fun t ↦ by
    have hlt : max t 0 / δ < (idx t : ℝ) := by
      simpa only [idx, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max t 0 / δ)
    exact (le_max_left t 0).trans_lt ((div_lt_iff₀ hδ).mp hlt)
  let S : ℝ → ℝ := fun t ↦ (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (idx t)).1 t
  let I : ℝ → ℝ := fun t ↦ (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (idx t)).2 t
  have hagree : ∀ (k : ℕ) {t : ℝ}, t ≤ (k : ℝ) * δ →
      S t = (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k).1 t ∧
      I t = (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ k).2 t := by
    intro k t htk
    dsimp only [S, I]
    rcases le_total (idx t) k with hle | hle
    · obtain ⟨h1, h2⟩ := seirtrpdStepSeq_mono (β := β) (Φ := Φ) (Ψ := Ψ) (hS := hS) (hI := hI)
        (p := p) (γ := γ) (μ := μ) hle (hidx_gt t).le hδ.le
      exact ⟨h1.symm, h2.symm⟩
    · exact seirtrpdStepSeq_mono hle htk hδ.le
  have hstep := seirtrpdStepSeq_props p γ μ hβ hθ hε hΨ hΦ hhS hhI
  have hS_cont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro t
    set k := idx t
    have hk_cont := (hstep k).1
    refine hk_cont.continuousAt.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Iio_mem_nhds (hidx_gt t)) fun s (hs : s < (k : ℝ) * δ) ↦
      (hagree k hs.le).1
  have hI_cont : Continuous I := by
    rw [continuous_iff_continuousAt]
    intro t
    set k := idx t
    have hk_cont := (hstep k).2.1
    refine hk_cont.continuousAt.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Iio_mem_nhds (hidx_gt t)) fun s (hs : s < (k : ℝ) * δ) ↦
      (hagree k hs.le).2
  have hS_hist : EqOn S hS (Iic 0) := fun t ht ↦ by
    have h0 := (hagree 0 (by simpa using ht)).1
    have hhist := (hstep 0).2.2.1 t ht
    exact h0.trans hhist.1
  have hI_hist : EqOn I hI (Iic 0) := fun t ht ↦ by
    have h0 := (hagree 0 (by simpa using ht)).2
    have hhist := (hstep 0).2.2.1 t ht
    exact h0.trans hhist.2
  have hS_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt S (-β t * I t * S t + p * γ * (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ)) t := by
    intro t ht
    set m := Nat.floor (max t 0 / δ)
    have htm : t < (((m + 1 : ℕ) : ℝ) * δ) := hidx_gt t
    have hprops := (hstep (m + 1)).2.2.2 m rfl t ⟨ht, htm.le⟩
    have hS_ev : S =ᶠ[𝓝 t] (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).1 :=
      Filter.eventually_of_mem (Iio_mem_nhds htm) fun s (hs : s < (((m + 1 : ℕ) : ℝ) * δ)) ↦
        (hagree (m + 1) hs.le).1
    have hI_t : I t = (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).2 t :=
      (hagree (m + 1) htm.le).2
    have hS_t : S t = (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).1 t :=
      (hagree (m + 1) htm.le).1
    have hforce_eq : (∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ) =
        ∫ ρ in Ioi (0 : ℝ), (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).2 (t - ρ) * Φ ρ := by
      congr 1
      ext ρ
      by_cases hρ : ρ ∈ Icc ε M
      · rw [(hagree (m + 1) (by linarith [htm, hρ.1, hε])).2]
      · rw [hΦ.eq_zero_of_notMem hρ, mul_zero, mul_zero]
    refine (hprops.2.congr_deriv ?_).congr_of_eventuallyEq hS_ev
    dsimp only [seirtrpdForceS]
    rw [hI_t, hS_t, hforce_eq]
  have hI_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt I
        ((∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) - γ * I t - μ * I t)
        t := by
    intro t ht
    set m := Nat.floor (max t 0 / δ)
    have htm : t < (((m + 1 : ℕ) : ℝ) * δ) := hidx_gt t
    have hprops := (hstep (m + 1)).2.2.2 m rfl t ⟨ht, htm.le⟩
    have hI_ev : I =ᶠ[𝓝 t] (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).2 :=
      Filter.eventually_of_mem (Iio_mem_nhds htm) fun s (hs : s < (((m + 1 : ℕ) : ℝ) * δ)) ↦
        (hagree (m + 1) hs.le).2
    have hI_t : I t = (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).2 t :=
      (hagree (m + 1) htm.le).2
    have hforce_eq : (∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ) =
        ∫ τ in Ioi (0 : ℝ),
          β (t - τ) * (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).2 (t - τ) *
            (seirtrpdStepSeq β Φ Ψ hS hI p γ μ δ (m + 1)).1 (t - τ) * Ψ τ := by
      congr 1
      ext τ
      by_cases hτ : τ ∈ Icc θ L
      · have hsub : t - τ ≤ (((m + 1 : ℕ) : ℝ) * δ) := by linarith [htm, hτ.1, hθ]
        rw [(hagree (m + 1) hsub).2, (hagree (m + 1) hsub).1]
      · rw [hΨ.eq_zero_of_notMem hτ, mul_zero, mul_zero]
    refine (hprops.1.congr_deriv ?_).congr_of_eventuallyEq hI_ev
    dsimp only [seirtrpdForceI]
    rw [hI_t, hforce_eq]
  let fE : ℝ → ℝ := fun t ↦
    β t * I t * S t - ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ
  let fRT : ℝ → ℝ := fun t ↦ p * γ * I t - p * γ * ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ
  let fRP : ℝ → ℝ := fun t ↦ (1 - p) * γ * I t
  let fD : ℝ → ℝ := fun t ↦ μ * I t
  have hfE_cont : Continuous fE :=
    ((hβ.mul hI_cont).mul hS_cont).sub
      (hΨ.continuous_integral_mul_comp_sub hθ.le ((hβ.mul hI_cont).mul hS_cont))
  have hfRT_cont : Continuous fRT :=
    (continuous_const.mul hI_cont).sub
      (continuous_const.mul (hΦ.continuous_integral_mul_comp_sub hε.le hI_cont))
  have hfRP_cont : Continuous fRP := continuous_const.mul hI_cont
  have hfD_cont : Continuous fD := continuous_const.mul hI_cont
  let E : ℝ → ℝ := fun t ↦ E₀ + ∫ s in (0 : ℝ)..t, fE s
  let RT : ℝ → ℝ := fun t ↦ RT₀ + ∫ s in (0 : ℝ)..t, fRT s
  let RP : ℝ → ℝ := fun t ↦ RP₀ + ∫ s in (0 : ℝ)..t, fRP s
  let D : ℝ → ℝ := fun t ↦ D₀ + ∫ s in (0 : ℝ)..t, fD s
  have hE_cont : Continuous E := continuous_const.add
    (Differentiable.continuous fun t ↦
      (hfE_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt)
  have hRT_cont : Continuous RT := continuous_const.add
    (Differentiable.continuous fun t ↦
      (hfRT_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt)
  have hRP_cont : Continuous RP := continuous_const.add
    (Differentiable.continuous fun t ↦
      (hfRP_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt)
  have hD_cont : Continuous D := continuous_const.add
    (Differentiable.continuous fun t ↦
      (hfD_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt)
  refine ⟨S, E, I, RT, RP, D, ?_, hS_hist, hI_hist, ?_, ?_, ?_, ?_⟩
  · refine ⟨hS_cont, hE_cont.continuousOn, hI_cont, hRT_cont.continuousOn,
      hRP_cont.continuousOn, hD_cont.continuousOn, fun t ht ↦ ?_⟩
    exact ⟨hS_deriv t ht,
      ((hfE_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add E₀),
      hI_deriv t ht,
      ((hfRT_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add RT₀),
      ((hfRP_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add RP₀),
      ((hfD_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add D₀)⟩
  · simp [E]
  · simp [RT]
  · simp [RP]
  · simp [D]

/-- Global existence and uniqueness for System 1:
any continuous past history `hS, hI` on $(-\infty, 0]$ and initial values `E₀, RT₀, RP₀, D₀` admit
a solution, and any other solution with the same history and initial values agrees identically with
`S` and `I` on $\mathbb{R}$ and with `E, RT, RP, D` on $[0, \infty)$. -/
theorem existsUnique_seirtrpdSol
    {β Φ Ψ hS hI : ℝ → ℝ} {θ L ε M : ℝ} (p γ μ E₀ RT₀ RP₀ D₀ : ℝ)
    (hβ : Continuous β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hhS : ContinuousOn hS (Iic 0)) (hhI : ContinuousOn hI (Iic 0)) :
    ∃ S E I RT RP D : ℝ → ℝ,
      (IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D ∧
        EqOn S hS (Iic 0) ∧ EqOn I hI (Iic 0) ∧
        E 0 = E₀ ∧ RT 0 = RT₀ ∧ RP 0 = RP₀ ∧ D 0 = D₀) ∧
      (∀ S' E' I' RT' RP' D',
        IsSEIRTRPDEqs β Φ Ψ p γ μ S' E' I' RT' RP' D' →
        EqOn S' hS (Iic 0) → EqOn I' hI (Iic 0) →
        E' 0 = E₀ → RT' 0 = RT₀ → RP' 0 = RP₀ → D' 0 = D₀ →
        S' = S ∧ I' = I ∧ EqOn E' E (Ici 0) ∧ EqOn RT' RT (Ici 0) ∧
          EqOn RP' RP (Ici 0) ∧ EqOn D' D (Ici 0)) := by
  obtain ⟨S, E, I, RT, RP, D, hEqs, hS, hI, hE0, hRT0, hRP0, hD0⟩ :=
    exists_seirtrpdSol p γ μ E₀ RT₀ RP₀ D₀ hβ hθ hε hΨ hΦ hhS hhI
  refine ⟨S, E, I, RT, RP, D, ⟨hEqs, hS, hI, hE0, hRT0, hRP0, hD0⟩, ?_⟩
  intro S' E' I' RT' RP' D' hEqs' hS' hI' hE0' hRT0' hRP0' hD0'
  exact eqOn_of_isSEIRTRPDEqs hβ hθ hε hΨ hΦ hEqs' hEqs
    (hS'.trans hS.symm) (hI'.trans hI.symm)
    (hE0'.trans hE0.symm) (hRT0'.trans hRT0.symm) (hRP0'.trans hRP0.symm) (hD0'.trans hD0.symm)

/-- Specialization of global existence to constant history (`\eqref{eq:HS}`, `\eqref{eq:HI}`),
the initial compartment formulas `\eqref{eq:Es}`--`\eqref{eq:RPs}`, and $D(0) = 0$. -/
theorem exists_seirtrpdSol_constHistory
    {β Φ Ψ : ℝ → ℝ} {θ L ε M : ℝ} (β₀ p γ μ cS cI : ℝ)
    (hβ : Continuous β) (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ) :
    ∃ S E I RT RP D : ℝ → ℝ,
      IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D ∧
        HasSEIRTRPDHistory cS cI S I ∧
        HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP ∧
        D 0 = 0 := by
  obtain ⟨S, E, I, RT, RP, D, hEqs, hS, hI, hE0, hRT0, hRP0, hD0⟩ :=
    exists_seirtrpdSol p γ μ
      (β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ)
      (cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ)
      ((1 - p) * γ * cI * ∫ τ in θ..L, Ψ τ * τ)
      0
      hβ hθ hε hΨ hΦ continuousOn_const continuousOn_const
  exact ⟨S, E, I, RT, RP, D, hEqs, ⟨hS, hI⟩, ⟨hE0, hRT0, hRP0⟩, hD0⟩

/-! ### Non-Vacuous Uniform-Density Witness -/

/-- Uniform probability density on the compact interval $[a, b]$: equal to $(b - a)^{-1}$ on
$[a, b]$ and $0$ elsewhere. -/
noncomputable def uniformDelayDensity (a b τ : ℝ) : ℝ :=
  Set.indicator (Icc a b) (fun _ ↦ (b - a)⁻¹) τ

theorem uniformDelayDensity_def (a b τ : ℝ) :
    uniformDelayDensity a b τ = Set.indicator (Icc a b) (fun _ ↦ (b - a)⁻¹) τ := rfl

@[simp, grind =]
theorem uniformDelayDensity_of_mem {a b τ : ℝ} (hτ : τ ∈ Icc a b) :
    uniformDelayDensity a b τ = (b - a)⁻¹ :=
  Set.indicator_of_mem hτ _

@[simp, grind =]
theorem uniformDelayDensity_of_notMem {a b τ : ℝ} (hτ : τ ∉ Icc a b) :
    uniformDelayDensity a b τ = 0 :=
  Set.indicator_of_notMem hτ _

theorem uniformDelayDensity_nonneg {a b : ℝ} (hab : a ≤ b) (τ : ℝ) :
    0 ≤ uniformDelayDensity a b τ := by
  by_cases hτ : τ ∈ Icc a b
  · rw [uniformDelayDensity_of_mem hτ]
    exact inv_nonneg.mpr (sub_nonneg.mpr hab)
  · rw [uniformDelayDensity_of_notMem hτ]

theorem measurable_uniformDelayDensity (a b : ℝ) : Measurable (uniformDelayDensity a b) :=
  measurable_const.indicator measurableSet_Icc

theorem isDelayDensityOn_uniformDelayDensity {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsDelayDensityOn a b (uniformDelayDensity a b) := by
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (b - a)⁻¹) (Icc a b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint : Integrable (uniformDelayDensity a b) volume := by
    rw [show uniformDelayDensity a b = Set.indicator (Icc a b) (fun _ ↦ (b - a)⁻¹) from rfl,
      integrable_indicator_iff measurableSet_Icc]
    exact hint_const
  refine ⟨hab.le, uniformDelayDensity_nonneg hab.le, fun _ hτ ↦ uniformDelayDensity_of_notMem hτ,
    hint, ?_⟩
  have hIoc : ∫ τ in Ioi (0 : ℝ), uniformDelayDensity a b τ =
      ∫ τ in Ioc a b, (b - a)⁻¹ := by
    have h1 : ∫ τ in Ioi (0 : ℝ), uniformDelayDensity a b τ =
        ∫ τ in Ioc a b, uniformDelayDensity a b τ := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun τ hτ ↦ ha.trans_lt hτ.1) ?_
      filter_upwards [volume.ae_ne a] with τ hne hmem
      exact uniformDelayDensity_of_notMem fun h ↦
        hmem.2 ⟨lt_of_le_of_ne h.1 (Ne.symm hne), h.2⟩
    rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
      uniformDelayDensity_of_mem (Ioc_subset_Icc_self hτ)
  rw [hIoc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le,
    mul_inv_cancel₀ (sub_pos.mpr hab).ne']

/-- Concrete non-vacuous witness for System 1 with uniform delay densities on $[1, 2]$ and
$[2, 3]$, constant contact rate $\beta \equiv 1$, positive constant history, and positive initial
compartment values. -/
theorem seirtrpdSol_uniform_witness :
    ∃ S E I RT RP D : ℝ → ℝ,
      IsSEIRTRPDEqs (fun _ ↦ 1) (uniformDelayDensity 2 3) (uniformDelayDensity 1 2)
        (9 / 10) (1 / 10) (1 / 20) S E I RT RP D ∧
      HasSEIRTRPDHistory 100 1 S I ∧
      HasSEIRTRPDInit 1 1 2 2 3 (9 / 10) (1 / 10) 100 1
        (uniformDelayDensity 2 3) (uniformDelayDensity 1 2) E RT RP ∧
      D 0 = 0 ∧ E 0 = 150 ∧ RT 0 = 9 / 40 ∧ RP 0 = 3 / 200 := by
  have hΨ := isDelayDensityOn_uniformDelayDensity (a := 1) (b := 2) zero_le_one (by norm_num)
  have hΦ := isDelayDensityOn_uniformDelayDensity (a := 2) (b := 3) (by norm_num) (by norm_num)
  obtain ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0⟩ :=
    exists_seirtrpdSol_constHistory (β := fun _ ↦ 1) 1 (9 / 10) (1 / 10) (1 / 20) 100 1
      continuous_const zero_lt_one (by norm_num) hΨ hΦ
  have hintΨ : ∫ τ in (1 : ℝ)..2, uniformDelayDensity 1 2 τ * τ = 3 / 2 := by
    have hcongr : EqOn (fun τ ↦ uniformDelayDensity 1 2 τ * τ) (fun τ ↦ τ) (uIcc 1 2) := by
      intro τ hτ
      rw [uIcc_of_le (by norm_num)] at hτ
      dsimp only
      rw [uniformDelayDensity_of_mem hτ]
      norm_num
    rw [intervalIntegral.integral_congr hcongr, integral_id]
    norm_num
  have hintΦ : ∫ ρ in (2 : ℝ)..3, uniformDelayDensity 2 3 ρ * ρ = 5 / 2 := by
    have hcongr : EqOn (fun ρ ↦ uniformDelayDensity 2 3 ρ * ρ) (fun ρ ↦ ρ) (uIcc 2 3) := by
      intro ρ hρ
      rw [uIcc_of_le (by norm_num)] at hρ
      dsimp only
      rw [uniformDelayDensity_of_mem hρ]
      norm_num
    rw [intervalIntegral.integral_congr hcongr, integral_id]
    norm_num
  refine ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0, ?_, ?_, ?_⟩
  · rw [hInit.E_zero, hintΨ]; norm_num
  · rw [hInit.RT_zero, hintΦ]; norm_num
  · rw [hInit.RP_zero, hintΨ]; norm_num

end Papers.arxiv_2511_11246
