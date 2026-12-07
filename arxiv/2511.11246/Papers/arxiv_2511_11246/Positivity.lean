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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2511_11246.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Positivity, Integral Identities, and Boundedness of the Endemic Model

Formalization of Section 3.1 and Appendix A.1 of Tin Nwe Aye and Linus Carlsson
(`arXiv:2511.11246v2`),
together with a counterexample demonstrating why `\eqref{eq:Es}` requires an additional contact-rate
history hypothesis for nonnegativity of $E(t)$ (`\ref{Thm:Non-negativity}`).

## Main declarations

* `Papers.arxiv_2511_11246.positivity_S_I_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exp_lower_bound_I`,
  `Papers.arxiv_2511_11246.exp_lower_bound_S`: strict global positivity of $S(t)$ and $I(t)$ on
  $\mathbb{R}$ via step induction of width $\min(\theta, \varepsilon)$ and exponential
  integrating-factor lower bounds (`\eqref{eqn:diffI}`).
* `Papers.arxiv_2511_11246.eq_integral_RT_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.nonneg_RT_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.RP_zero_le_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.nonneg_RP_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.eq_integral_E_of_isSEIRTRPDEqs`: exact Fubini-and-shift integral
  representations and nonnegativity of $R^{\mathrm{T}}(t)$ and $R^{\mathrm{P}}(t)$ on $[0, \infty)$.
* `Papers.arxiv_2511_11246.eq_integral_E_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.nonneg_E_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.nonneg_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.nonneg_of_isSEIRTRPDEqs_constBetaHistory`: repaired nonnegativity
  theorems for $E(t)$ and the full system under the contact-rate history hypothesis
  $\int_\theta^L \Psi(\tau) \int_{-\tau}^0 \beta(s)\,\mathrm{d}s\,\mathrm{d}\tau \le \beta_0
  \int_\theta^L \Psi(\tau)\tau\,\mathrm{d}\tau$ (and its constant-history specialization
  $\beta(s) = \beta_0$ on $[-L, 0]$).
* `Papers.arxiv_2511_11246.bounded_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.bounded_of_isSEIRTRPDEqs`: sharp $[0, N(0)]$ compartment bounds under
  the repaired hypotheses, and global boundedness of all five active compartments even without
  assuming $\beta = \beta_0$ on $[-L, 0]$.
* `Papers.arxiv_2511_11246.triKernel`, `Papers.arxiv_2511_11246.continuous_triKernel`,
  `Papers.arxiv_2511_11246.isDelayDensityOn_triKernel`,
  `Papers.arxiv_2511_11246.nonneg_bounded_triKernel_witness`,
  `Papers.arxiv_2511_11246.not_nonneg_E_without_beta_history_hyp`,
  `Papers.arxiv_2511_11246.not_forall_nonneg_E_without_beta_history_hyp`: continuous triangular
  delay kernels, an unconditional non-degenerate joint-hypothesis witness verifying both
  nonnegativity and sharp $[0, N(0)]$ boundedness, and an explicit smooth positive contact-rate
  counterexample with $E(1) < 0$ when `\eqref{eq:Es}` is used with $\beta_0 = \beta(0)$ without
  constraining $\beta$ on $[-L, 0]$ (all proved under standard Lean axioms).

## Source correspondence

* `\ref{Thm:Non-negativity}`, `\eqref{eqn:diffI}`, and Appendix `\label{app:nonNegativity}`:
  `Papers.arxiv_2511_11246.positivity_S_I_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exp_lower_bound_I`,
  `Papers.arxiv_2511_11246.exp_lower_bound_S`,
  `Papers.arxiv_2511_11246.eq_integral_RT_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.nonneg_RT_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.nonneg_RP_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.eq_integral_E_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.nonneg_E_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.nonneg_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.nonneg_of_isSEIRTRPDEqs_constBetaHistory`.
* Theorem `[Boundedness]` (`paper.tex` lines 465--485):
  `Papers.arxiv_2511_11246.bounded_of_isSEIRTRPDEqs_repaired`,
  `Papers.arxiv_2511_11246.bounded_of_isSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.nonneg_bounded_triKernel_witness`.
* Erratum 1 counterexample: `Papers.arxiv_2511_11246.triKernel`,
  `Papers.arxiv_2511_11246.not_nonneg_E_without_beta_history_hyp`,
  `Papers.arxiv_2511_11246.not_forall_nonneg_E_without_beta_history_hyp`.

## Formalization Notes

* **Statement discrepancy in `\eqref{eq:Es}` and `\ref{Thm:Non-negativity}` (`arXiv:2511.11246v2`,
  lines 354, 372--380, 446--454)**: In the proof of nonnegativity of $E(t)$, line 451 replaces
  $\int_{-\tau}^0 \beta(s) I(s) S(s)\,\mathrm{d}s$ by $\beta_0 c_I c_S \tau$ and cancels it
  against $E(0)$ in `\eqref{eq:Es}`. When $\beta$ is merely smooth and positive on $\mathbb{R}$
  without $\beta(s) = \beta_0$ on $[-L, 0]$ (or the corresponding weighted integral inequality),
  $E(t)$ can become strictly negative: for $\beta(t) = 1 + 10 t^2$, $\beta_0 = \beta(0) = 1$,
  continuous triangular kernels on $[1, 2]$ and $[2, 3]$, $p = 1/2$, $\gamma = \mu = c_S = c_I = 1$,
  and $D(0) = 0$, the exact Fubini representation yields $E(1) < 0$
  (`Papers.arxiv_2511_11246.not_nonneg_E_without_beta_history_hyp`). All five active compartments
  nonetheless remain globally bounded on $[0, \infty)$
  (`Papers.arxiv_2511_11246.bounded_of_isSEIRTRPDEqs`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology intervalIntegral

namespace Papers.arxiv_2511_11246

/-! ### Positivity of `S` and `I` and Exponential Lower Bounds -/

private lemma integral_Ioi_forceI_nonneg {β Ψ S I : ℝ → ℝ} {θ L t : ℝ}
    (hΨ : IsDelayDensityOn θ L Ψ) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hS : ∀ τ ∈ Icc θ L, 0 ≤ S (t - τ)) (hI : ∀ τ ∈ Icc θ L, 0 ≤ I (t - τ)) :
    0 ≤ ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ := by
  refine integral_nonneg fun τ ↦ ?_
  change 0 ≤ β (t - τ) * I (t - τ) * S (t - τ) * Ψ τ
  by_cases hτ : τ ∈ Icc θ L
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hβ_nonneg _) (hI τ hτ)) (hS τ hτ)) (hΨ.nonneg τ)
  · rw [hΨ.eq_zero_of_notMem hτ, mul_zero]

private lemma integral_Ioi_forceS_nonneg {Φ I : ℝ → ℝ} {ε M t : ℝ}
    (hΦ : IsDelayDensityOn ε M Φ) (hI : ∀ ρ ∈ Icc ε M, 0 ≤ I (t - ρ)) :
    0 ≤ ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * Φ ρ := by
  refine integral_nonneg fun ρ ↦ ?_
  change 0 ≤ I (t - ρ) * Φ ρ
  by_cases hρ : ρ ∈ Icc ε M
  · exact mul_nonneg (hI ρ hρ) (hΦ.nonneg ρ)
  · rw [hΦ.eq_zero_of_notMem hρ, mul_zero]

private lemma step_lower_bound_I {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L p γ μ a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hΨ : IsDelayDensityOn θ L Ψ) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hS : ∀ s ∈ Ioo a b, ∀ τ ∈ Icc θ L, 0 ≤ S (s - τ))
    (hI : ∀ s ∈ Ioo a b, ∀ τ ∈ Icc θ L, 0 ≤ I (s - τ)) :
    I a * Real.exp (-((γ + μ) * (b - a))) ≤ I b := by
  have hle := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab
    (f := I) (f' := fun s ↦ (∫ τ in Ioi (0 : ℝ), β (s - τ) * I (s - τ) * S (s - τ) * Ψ τ) -
      γ * I s - μ * I s) (q := fun _ ↦ γ + μ)
    hEqs.continuous_I.continuousOn continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hEqs.hasDerivAt_I (ha.trans_lt hs.1))
    (fun s hs ↦ by
      have hforce := integral_Ioi_forceI_nonneg hΨ hβ_nonneg (hS s hs) (hI s hs)
      linarith)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) (γ + μ)] using hle

private lemma step_lower_bound_S {β Φ Ψ S E I RT RP D : ℝ → ℝ} {ε M p γ μ a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hΦ : IsDelayDensityOn ε M Φ) (hβ_cont : Continuous β) (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hI : ∀ s ∈ Ioo a b, ∀ ρ ∈ Icc ε M, 0 ≤ I (s - ρ)) :
    S a * Real.exp (-(∫ s in a..b, β s * I s)) ≤ S b := by
  have hq : Continuous fun s ↦ β s * I s := hβ_cont.mul hEqs.continuous_I
  exact TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hab
    (f := S) (f' := fun s ↦ -β s * I s * S s + p * γ * (∫ ρ in Ioi (0 : ℝ), I (s - ρ) * Φ ρ))
    (q := fun s ↦ β s * I s)
    hEqs.continuous_S.continuousOn hq.continuousOn (hq.intervalIntegrable _ _)
    (fun s hs ↦ hEqs.hasDerivAt_S (ha.trans_lt hs.1))
    (fun s hs ↦ by
      have hforce := integral_Ioi_forceS_nonneg hΦ (hI s hs)
      have hpg : 0 ≤ p * γ * (∫ ρ in Ioi (0 : ℝ), I (s - ρ) * Φ ρ) :=
        mul_nonneg (mul_nonneg hp hγ) hforce
      linarith)

/-- Global strict positivity of `S` and `I` on `ℝ` for a solution of System 1 with continuous
nonnegative contact rate `β`, nonnegative parameters `p, γ`, delay densities `Ψ` on `[θ, L]` and
`Φ` on `[ε, M]` with `θ, ε > 0`, and positive constant past history `cS, cI > 0`. -/
theorem positivity_S_I_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ t, 0 ≤ β t)
    (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I) (hcS : 0 < cS) (hcI : 0 < cI) :
    ∀ t : ℝ, 0 < S t ∧ 0 < I t := by
  set δ : ℝ := min θ ε
  have hδ : 0 < δ := lt_min hθ hε
  have hδθ : δ ≤ θ := min_le_left θ ε
  have hδε : δ ≤ ε := min_le_right θ ε
  have hstep : ∀ k : ℕ, ∀ t ≤ (k : ℝ) * δ, 0 < S t ∧ 0 < I t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht0 : t ≤ 0 := by simpa using ht
      rw [hHist.S_eq ht0, hHist.I_eq ht0]
      exact ⟨hcS, hcI⟩
    | succ k ih =>
      set a : ℝ := (k : ℝ) * δ
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hδ.le
      have hba : b - δ = a := by
        dsimp only [a, b]
        push_cast
        ring
      have hI_succ : ∀ t ≤ b, 0 < I t := by
        intro t ht
        rcases le_or_gt t a with hta | hat
        · exact (ih t hta).2
        · have hle := step_lower_bound_I ha0 hat.le hΨ hβ_nonneg hEqs
            (fun s hs τ hτ ↦ (ih (s - τ) (by linarith [hs.2, ht, hτ.1, hδθ, hba])).1.le)
            (fun s hs τ hτ ↦ (ih (s - τ) (by linarith [hs.2, ht, hτ.1, hδθ, hba])).2.le)
          have hIa : 0 < I a := (ih a le_rfl).2
          exact (mul_pos hIa (Real.exp_pos _)).trans_le hle
      intro t ht
      rcases le_or_gt t a with hta | hat
      · exact ih t hta
      · refine ⟨?_, hI_succ t ht⟩
        have hle := step_lower_bound_S ha0 hat.le hΦ hβ_cont hp hγ hEqs
          (fun s hs ρ hρ ↦ (ih (s - ρ) (by linarith [hs.2, ht, hρ.1, hδε, hba])).2.le)
        have hSa : 0 < S a := (ih a le_rfl).1
        exact (mul_pos hSa (Real.exp_pos _)).trans_le hle
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
  exact hstep k t ((div_lt_iff₀ hδ).mp hk).le

/-- Exponential lower bound on `I t` for `t ≥ 0` (`\eqref{eqn:diffI}`):
`cI * Real.exp (-((γ + μ) * t)) ≤ I t`. -/
theorem exp_lower_bound_I
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ t, 0 ≤ β t)
    (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I) (hcS : 0 < cS) (hcI : 0 < cI)
    {t : ℝ} (ht : 0 ≤ t) :
    cI * Real.exp (-((γ + μ) * t)) ≤ I t := by
  have hpos := positivity_S_I_of_isSEIRTRPDEqs hθ hε hΨ hΦ hβ_cont hβ_nonneg hp hγ hEqs hHist
    hcS hcI
  have hle := step_lower_bound_I le_rfl ht hΨ hβ_nonneg hEqs
    (fun s _ τ _ ↦ (hpos (s - τ)).1.le) (fun s _ τ _ ↦ (hpos (s - τ)).2.le)
  simpa only [hHist.I_zero, sub_zero] using hle

/-- Exponential lower bound on `S t` for `t ≥ 0` (Appendix A.1):
`cS * Real.exp (-(∫ s in (0 : ℝ)..t, β s * I s)) ≤ S t`. -/
theorem exp_lower_bound_S
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ t, 0 ≤ β t)
    (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I) (hcS : 0 < cS) (hcI : 0 < cI)
    {t : ℝ} (ht : 0 ≤ t) :
    cS * Real.exp (-(∫ s in (0 : ℝ)..t, β s * I s)) ≤ S t := by
  have hpos := positivity_S_I_of_isSEIRTRPDEqs hθ hε hΨ hΦ hβ_cont hβ_nonneg hp hγ hEqs hHist
    hcS hcI
  have hle := step_lower_bound_S le_rfl ht hΦ hβ_cont hp hγ hEqs
    (fun s _ ρ _ ↦ (hpos (s - ρ)).2.le)
  simpa only [hHist.S_zero] using hle

/-! ### Exact Fubini-and-Shift Integral Identities and Nonnegativity of `RT`, `RP`, `E` -/

private lemma continuous_intervalIntegral_sub_right {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Continuous fun τ ↦ ∫ s in (t - τ)..t, g s := by
  have hG : Continuous fun u ↦ ∫ s in (0 : ℝ)..u, g s :=
    Differentiable.continuous fun u ↦ (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.differentiableAt
  have heq : (fun τ ↦ ∫ s in (t - τ)..t, g s) =
      fun τ ↦ (∫ s in (0 : ℝ)..t, g s) - ∫ s in (0 : ℝ)..(t - τ), g s := by
    ext τ
    have h1 : IntervalIntegrable g volume 0 (t - τ) := hg.intervalIntegrable _ _
    have h2 : IntervalIntegrable g volume (t - τ) t := hg.intervalIntegrable _ _
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [heq]
  exact continuous_const.sub (hG.comp (continuous_const.sub continuous_id))

private lemma continuous_intervalIntegral_neg_zero {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun τ ↦ ∫ s in (-τ)..0, g s := by
  simpa only [zero_sub] using continuous_intervalIntegral_sub_right hg 0

private lemma integral_interval_eq_one {a b : ℝ} {K : ℝ → ℝ}
    (hK : IsDelayDensityOn a b K) (ha : 0 ≤ a) : ∫ τ in a..b, K τ = 1 := by
  simpa only [one_mul] using
    (hK.integral_Ioi_mul_eq_intervalIntegral ha (fun _ ↦ 1) 0).symm.trans
      (by simpa only [one_mul] using hK.integral_Ioi_eq_one)

private lemma integral_diff_delay_fubini {f g K : ℝ → ℝ} {a b c t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hK : IsDelayDensityOn a b K) (hg : Continuous g)
    (hf : ContinuousOn f (Ici 0))
    (hd : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt f (c * (g s - ∫ τ in Ioi (0 : ℝ), g (s - τ) * K τ)) s) :
    f t = (f 0 - c * ∫ τ in a..b, K τ * ∫ s in (-τ)..0, g s) +
      c * ∫ τ in a..b, K τ * ∫ s in (t - τ)..t, g s := by
  set f' : ℝ → ℝ := fun s ↦ c * (g s - ∫ τ in Ioi (0 : ℝ), g (s - τ) * K τ)
  have hf'_cont : Continuous f' :=
    continuous_const.mul (hg.sub (hK.continuous_integral_mul_comp_sub ha hg))
  have hFTC : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hf.mono Icc_subset_Ici_self) (fun s hs ↦ hd s hs.1) (hf'_cont.intervalIntegrable _ _)
  have hf'_eq : ∀ s : ℝ, f' s = c * ∫ τ in a..b, (g s - g (s - τ)) * K τ := by
    intro s
    dsimp only [f']
    congr 1
    have hK_one : ∫ τ in a..b, K τ = 1 := integral_interval_eq_one hK ha
    have h1 : IntervalIntegrable (fun τ ↦ g s * K τ) volume a b :=
      hK.integrable.intervalIntegrable.const_mul (g s)
    have h2 : IntervalIntegrable (fun τ ↦ g (s - τ) * K τ) volume a b :=
      hK.intervalIntegrable_mul_comp_sub hg.continuousOn
    rw [hK.integral_Ioi_mul_eq_intervalIntegral ha g s]
    have hconst : g s = ∫ τ in a..b, g s * K τ := by
      rw [intervalIntegral.integral_const_mul, hK_one, mul_one]
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  set μ₁ : Measure ℝ := volume.restrict (Ioc 0 t)
  set μ₂ : Measure ℝ := volume.restrict (Ioc a b)
  set F : ℝ × ℝ → ℝ := fun p ↦ (g p.1 - g (p.1 - p.2)) * K p.2
  have hF_cont : Continuous fun p : ℝ × ℝ ↦ g p.1 - g (p.1 - p.2) :=
    (hg.comp continuous_fst).sub (hg.comp (continuous_fst.sub continuous_snd))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF_cont.continuousOn (s := Icc 0 t ×ˢ Icc a b))
  have hconst_int : Integrable (fun _ : ℝ ↦ max C 0) μ₁ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hK_int : Integrable K μ₂ := hK.integrable.integrableOn
  have hF_meas : AEStronglyMeasurable F (μ₁.prod μ₂) :=
    hF_cont.aestronglyMeasurable.mul hK_int.aestronglyMeasurable.comp_snd
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    refine Integrable.mono' (hconst_int.mul_prod hK_int) hF_meas ?_
    have hmem : ∀ᵐ p ∂(μ₁.prod μ₂), p ∈ Ioc 0 t ×ˢ Ioc a b := by
      dsimp only [μ₁, μ₂]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have hp_Icc : p ∈ Icc 0 t ×ˢ Icc a b := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    have hK_nn : 0 ≤ K p.2 := hK.nonneg p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
    exact mul_le_mul_of_nonneg_right ((hC p hp_Icc).trans (le_max_left C 0)) hK_nn
  have hswap : (∫ s in (0 : ℝ)..t, ∫ τ in a..b, (g s - g (s - τ)) * K τ) =
      ∫ τ in a..b, ∫ s in (0 : ℝ)..t, (g s - g (s - τ)) * K τ := by
    simp only [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hK.le]
    exact integral_integral_swap hF_int
  have hinner : ∀ τ : ℝ, (∫ s in (0 : ℝ)..t, (g s - g (s - τ)) * K τ) =
      (K τ * ∫ s in (t - τ)..t, g s) - K τ * ∫ s in (-τ)..0, g s := by
    intro τ
    have hsub1 : IntervalIntegrable g volume 0 t := hg.intervalIntegrable _ _
    have hsub2 : IntervalIntegrable (fun s ↦ g (s - τ)) volume 0 t :=
      (hg.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hsub1 hsub2,
      intervalIntegral.integral_comp_sub_right g τ, zero_sub]
    have hadj1 : (∫ s in (-τ)..0, g s) + (∫ s in (0 : ℝ)..t, g s) = ∫ s in (-τ)..t, g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    have hadj2 : (∫ s in (-τ)..(t - τ), g s) + (∫ s in (t - τ)..t, g s) =
        ∫ s in (-τ)..t, g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    have hdiff : (∫ s in (0 : ℝ)..t, g s) - ∫ s in (-τ)..(t - τ), g s =
        (∫ s in (t - τ)..t, g s) - ∫ s in (-τ)..0, g s := by linarith
    rw [hdiff]
    ring
  have hi_pos : IntervalIntegrable (fun τ ↦ K τ * ∫ s in (t - τ)..t, g s) volume a b :=
    hK.integrable.intervalIntegrable.mul_continuousOn
      (continuous_intervalIntegral_sub_right hg t).continuousOn
  have hi_neg : IntervalIntegrable (fun τ ↦ K τ * ∫ s in (-τ)..0, g s) volume a b :=
    hK.integrable.intervalIntegrable.mul_continuousOn
      (continuous_intervalIntegral_neg_zero hg).continuousOn
  have hsplit : (∫ τ in a..b, (K τ * ∫ s in (t - τ)..t, g s) - K τ * ∫ s in (-τ)..0, g s) =
      (∫ τ in a..b, K τ * ∫ s in (t - τ)..t, g s) -
        ∫ τ in a..b, K τ * ∫ s in (-τ)..0, g s :=
    intervalIntegral.integral_sub hi_pos hi_neg
  have hcomb : f t - f 0 =
      c * ((∫ τ in a..b, K τ * ∫ s in (t - τ)..t, g s) -
        ∫ τ in a..b, K τ * ∫ s in (-τ)..0, g s) := by
    calc f t - f 0 = ∫ s in (0 : ℝ)..t, f' s := hFTC.symm
      _ = ∫ s in (0 : ℝ)..t, c * ∫ τ in a..b, (g s - g (s - τ)) * K τ := by
        simp_rw [hf'_eq]
      _ = c * ∫ s in (0 : ℝ)..t, ∫ τ in a..b, (g s - g (s - τ)) * K τ :=
        intervalIntegral.integral_const_mul c _
      _ = c * ∫ τ in a..b, ∫ s in (0 : ℝ)..t, (g s - g (s - τ)) * K τ := by rw [hswap]
      _ = c * ∫ τ in a..b, ((K τ * ∫ s in (t - τ)..t, g s) - K τ * ∫ s in (-τ)..0, g s) := by
        congr 1
        exact intervalIntegral.integral_congr fun τ _ ↦ hinner τ
      _ = c * ((∫ τ in a..b, K τ * ∫ s in (t - τ)..t, g s) -
          ∫ τ in a..b, K τ * ∫ s in (-τ)..0, g s) := by rw [hsplit]
  linarith

private lemma integral_RT_history_term {Φ I : ℝ → ℝ} {ε M cI : ℝ}
    (hε : 0 ≤ ε) (hΦ : IsDelayDensityOn ε M Φ) (hI_hist : ∀ s ≤ 0, I s = cI) :
    ∫ ρ in ε..M, Φ ρ * ∫ s in (-ρ)..0, I s = cI * ∫ ρ in ε..M, Φ ρ * ρ := by
  have hcongr : EqOn (fun ρ ↦ Φ ρ * ∫ s in (-ρ)..0, I s) (fun ρ ↦ cI * (Φ ρ * ρ)) (uIcc ε M) := by
    intro ρ hρ
    rw [uIcc_of_le hΦ.le] at hρ
    have hρ0 : 0 ≤ ρ := hε.trans hρ.1
    have hI_congr : EqOn I (fun _ ↦ cI) (uIcc (-ρ) 0) := by
      intro s hs
      rw [uIcc_of_le (neg_nonpos.mpr hρ0)] at hs
      exact hI_hist s hs.2
    dsimp only
    rw [intervalIntegral.integral_congr hI_congr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

/-- Exact integral representation for `RT t` on `[0, ∞)` (`\eqref{eq:Rs}`, Appendix A.1):
`RT t = p * γ * ∫ ρ in ε..M, Φ ρ * ∫ s in (t - ρ)..t, I s`. -/
theorem eq_integral_RT_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {ε M p γ μ cS cI : ℝ}
    (hε : 0 < ε) (hΦ : IsDelayDensityOn ε M Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hRT0 : RT 0 = cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    RT t = p * γ * ∫ ρ in ε..M, Φ ρ * ∫ s in (t - ρ)..t, I s := by
  have hf := integral_diff_delay_fubini (f := RT) (g := I) (K := Φ)
    (a := ε) (b := M) (c := p * γ) hε.le ht hΦ hEqs.continuous_I hEqs.continuousOn_RT
    fun s hs ↦ (hEqs.hasDerivAt_RT hs).congr_deriv (by ring)
  have hhist_term := integral_RT_history_term hε.le hΦ (fun s hs ↦ hHist.I_eq hs)
  rw [hf, hhist_term, hRT0]
  ring

/-- Nonnegativity of `RT t` for `t ≥ 0` from its exact integral representation. -/
theorem nonneg_RT_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {ε M p γ μ cS cI : ℝ}
    (hε : 0 < ε) (hΦ : IsDelayDensityOn ε M Φ)
    (hp : 0 ≤ p) (hγ : 0 ≤ γ) (hcI : 0 ≤ cI)
    (hI : ∀ s ≥ 0, 0 ≤ I s)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hRT0 : RT 0 = cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ RT t := by
  rw [eq_integral_RT_of_isSEIRTRPDEqs hε hΦ hEqs hHist hRT0 ht]
  refine mul_nonneg (mul_nonneg hp hγ) ?_
  refine intervalIntegral.integral_nonneg hΦ.le fun ρ hρ ↦ ?_
  have hρ0 : 0 ≤ ρ := hε.le.trans hρ.1
  refine mul_nonneg (hΦ.nonneg ρ) (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ ?_)
  rcases le_total s 0 with hs0 | hs0
  · rw [hHist.I_eq hs0]; exact hcI
  · exact hI s hs0

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f' t) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0) hf ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (hd t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact hnn t ht

/-- Monotonicity of `RP` relative to `RP 0` for `t ≥ 0` when `p ≤ 1`, `0 ≤ γ`, and `0 ≤ I` on
`[0, ∞)`. -/
theorem RP_zero_le_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {p γ μ : ℝ}
    (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hI : ∀ s ≥ 0, 0 ≤ I s)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 ≤ t) :
    RP 0 ≤ RP t := by
  have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg hEqs.continuousOn_RP
    (fun s hs ↦ hEqs.hasDerivAt_RP hs)
    (fun s hs ↦ mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hγ) (hI s hs.le))
  exact hmono (mem_Ici.mpr le_rfl) ht ht

/-- Nonnegativity of `RP t` for `t ≥ 0` (Appendix A.1). -/
theorem nonneg_RP_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L p γ μ cI : ℝ}
    (hθ : 0 < θ) (hΨ : IsDelayDensityOn θ L Ψ)
    (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hcI : 0 ≤ cI)
    (hI : ∀ s ≥ 0, 0 ≤ I s)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hRP0 : RP 0 = (1 - p) * γ * cI * ∫ τ in θ..L, Ψ τ * τ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ RP t := by
  have hΨ_int : 0 ≤ ∫ τ in θ..L, Ψ τ * τ :=
    intervalIntegral.integral_nonneg hΨ.le fun τ hτ ↦ mul_nonneg (hΨ.nonneg τ) (hθ.le.trans hτ.1)
  have h0 : 0 ≤ RP 0 := by
    rw [hRP0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hγ) hcI) hΨ_int
  exact h0.trans (RP_zero_le_of_isSEIRTRPDEqs hp1 hγ hI hEqs ht)

/-- Exact integral representation for `E t` on `[0, ∞)` (`paper.tex` lines 432--445):
`E t = (E 0 - ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS)) +`
`∫ τ in θ..L, Ψ τ * ∫ s in (t - τ)..t, β s * I s * S s`. -/
theorem eq_integral_E_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hΨ : IsDelayDensityOn θ L Ψ)
    (hβ_cont : Continuous β)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    {t : ℝ} (ht : 0 ≤ t) :
    E t = (E 0 - ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS)) +
      ∫ τ in θ..L, Ψ τ * ∫ s in (t - τ)..t, β s * I s * S s := by
  have hg : Continuous fun s ↦ β s * I s * S s :=
    (hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S
  have hf := integral_diff_delay_fubini (f := E) (g := fun s ↦ β s * I s * S s)
    (K := Ψ) (a := θ) (b := L) (c := 1) hθ.le ht hΨ hg hEqs.continuousOn_E
    fun s hs ↦ (hEqs.hasDerivAt_E hs).congr_deriv (by ring)
  simp only [one_mul] at hf
  have hcongr : EqOn (fun τ ↦ Ψ τ * ∫ s in (-τ)..0, β s * I s * S s)
      (fun τ ↦ Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS)) (uIcc θ L) := by
    intro τ hτ
    rw [uIcc_of_le hΨ.le] at hτ
    have hτ0 : 0 ≤ τ := hθ.le.trans hτ.1
    dsimp only
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (neg_nonpos.mpr hτ0)] at hs
    rw [hHist.I_eq hs.2, hHist.S_eq hs.2, mul_assoc]
  rw [hf, intervalIntegral.integral_congr hcongr]

/-! ### Repaired Nonnegativity Theorem and Global Boundedness -/

/-- When `β s = β₀` on `[-L, 0]`, the weighted history integral reduces to
`β₀ * ∫ τ in θ..L, Ψ τ * τ`. -/
theorem integral_beta_history_eq_of_eqOn
    {β Ψ : ℝ → ℝ} {β₀ θ L : ℝ}
    (hθ : 0 ≤ θ) (hΨ : IsDelayDensityOn θ L Ψ)
    (hβ_hist : ∀ s ∈ Icc (-L) 0, β s = β₀) :
    ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s = β₀ * ∫ τ in θ..L, Ψ τ * τ := by
  have hcongr : EqOn (fun τ ↦ Ψ τ * ∫ s in (-τ)..0, β s) (fun τ ↦ β₀ * (Ψ τ * τ))
      (uIcc θ L) := by
    intro τ hτ
    rw [uIcc_of_le hΨ.le] at hτ
    have hτ0 : 0 ≤ τ := hθ.trans hτ.1
    have hsub : EqOn β (fun _ ↦ β₀) (uIcc (-τ) 0) := by
      intro s hs
      rw [uIcc_of_le (neg_nonpos.mpr hτ0)] at hs
      exact hβ_hist s ⟨(neg_le_neg hτ.2).trans hs.1, hs.2⟩
    dsimp only
    rw [intervalIntegral.integral_congr hsub, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

/-- Exact integral representation for `E t` on `[0, ∞)` when `β` is constant `β₀` on `[-L, 0]`
and `E 0` satisfies `\eqref{eq:Es}`. -/
theorem eq_integral_E_of_isSEIRTRPDEqs_repaired
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {β₀ θ L p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hΨ : IsDelayDensityOn θ L Ψ)
    (hβ_cont : Continuous β) (hβ_hist : ∀ s ∈ Icc (-L) 0, β s = β₀)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hE0 : E 0 = β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ)
    {t : ℝ} (ht : 0 ≤ t) :
    E t = ∫ τ in θ..L, Ψ τ * ∫ s in (t - τ)..t, β s * I s * S s := by
  have hE := eq_integral_E_of_isSEIRTRPDEqs hθ hΨ hβ_cont hEqs hHist ht
  have hcongr : EqOn (fun τ ↦ Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS))
      (fun τ ↦ (cI * cS) * (Ψ τ * ∫ s in (-τ)..0, β s)) (uIcc θ L) := by
    intro τ _
    dsimp only
    rw [intervalIntegral.integral_mul_const]
    ring
  have hhist_int : ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS) =
      (cI * cS) * (β₀ * ∫ τ in θ..L, Ψ τ * τ) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_beta_history_eq_of_eqOn hθ.le hΨ hβ_hist]
  rw [hE, hhist_int, hE0]
  ring

private lemma E_lower_bound_term_nonneg {β Ψ S I : ℝ → ℝ} {θ L cS cI : ℝ}
    (hθ : 0 < θ) (hΨ : IsDelayDensityOn θ L Ψ) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hcS : 0 ≤ cS) (hcI : 0 ≤ cI) (hS : ∀ s ≥ 0, 0 ≤ S s) (hI : ∀ s ≥ 0, 0 ≤ I s)
    (hHist : HasSEIRTRPDHistory cS cI S I) (t : ℝ) :
    0 ≤ ∫ τ in θ..L, Ψ τ * ∫ s in (t - τ)..t, β s * I s * S s := by
  refine intervalIntegral.integral_nonneg hΨ.le fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hθ.le.trans hτ.1
  refine mul_nonneg (hΨ.nonneg τ) (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ ?_)
  have hIs : 0 ≤ I s := by
    rcases le_total s 0 with hs0 | hs0
    · rw [hHist.I_eq hs0]; exact hcI
    · exact hI s hs0
  have hSs : 0 ≤ S s := by
    rcases le_total s 0 with hs0 | hs0
    · rw [hHist.S_eq hs0]; exact hcS
    · exact hS s hs0
  exact mul_nonneg (mul_nonneg (hβ_nonneg s) hIs) hSs

/-- Repaired nonnegativity of `E t` on `[0, ∞)` under the sharp weighted contact-rate history
bound `∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s ≤ β₀ * ∫ τ in θ..L, Ψ τ * τ`. -/
theorem nonneg_E_of_isSEIRTRPDEqs_repaired
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {β₀ θ L p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hΨ : IsDelayDensityOn θ L Ψ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hβ_hist : ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s ≤ β₀ * ∫ τ in θ..L, Ψ τ * τ)
    (hcS : 0 ≤ cS) (hcI : 0 ≤ cI) (hS : ∀ s ≥ 0, 0 ≤ S s) (hI : ∀ s ≥ 0, 0 ≤ I s)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hE0 : E 0 = β₀ * cI * cS * ∫ τ in θ..L, Ψ τ * τ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ E t := by
  rw [eq_integral_E_of_isSEIRTRPDEqs hθ hΨ hβ_cont hEqs hHist ht]
  have hcongr : EqOn (fun τ ↦ Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS))
      (fun τ ↦ (cI * cS) * (Ψ τ * ∫ s in (-τ)..0, β s)) (uIcc θ L) := by
    intro τ _
    dsimp only
    rw [intervalIntegral.integral_mul_const]
    ring
  have hhist_le : ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS) ≤ E 0 := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hE0]
    have hmul : (cI * cS) * (∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s) ≤
        (cI * cS) * (β₀ * ∫ τ in θ..L, Ψ τ * τ) :=
      mul_le_mul_of_nonneg_left hβ_hist (mul_nonneg hcI hcS)
    linarith
  have htail := E_lower_bound_term_nonneg hθ hΨ hβ_nonneg hcS hcI hS hI hHist t
  linarith

/-- Monotonicity of `D` relative to `D 0` for `t ≥ 0` when `0 ≤ μ` and `0 ≤ I` on `[0, ∞)`. -/
theorem D_zero_le_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {p γ μ : ℝ}
    (hμ : 0 ≤ μ) (hI : ∀ s ≥ 0, 0 ≤ I s)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 ≤ t) :
    D 0 ≤ D t := by
  have hmono := monotoneOn_Ici_of_hasDerivAt_nonneg hEqs.continuousOn_D
    (fun s hs ↦ hEqs.hasDerivAt_D hs)
    (fun s hs ↦ mul_nonneg hμ (hI s hs.le))
  exact hmono (mem_Ici.mpr le_rfl) ht ht

/-- Repaired Theorem `\ref{Thm:Non-negativity}`: under the weighted contact-rate history bound
`∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s ≤ β₀ * ∫ τ in θ..L, Ψ τ * τ`, every solution of
System 1 with constant positive history (`\eqref{eq:HS}`--`\eqref{eq:HI}`), initial values
`\eqref{eq:Es}`--`\eqref{eq:RPs}`, and `0 ≤ p ≤ 1, 0 ≤ γ, 0 ≤ μ` satisfies `0 < S t`, `0 ≤ E t`,
`0 < I t`, `0 ≤ RT t`, `0 ≤ RP t` (and `0 ≤ D t` when `0 ≤ D 0`) for all `t ≥ 0`. -/
theorem nonneg_of_isSEIRTRPDEqs_repaired
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {β₀ θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hβ_hist : ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s ≤ β₀ * ∫ τ in θ..L, Ψ τ * τ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hInit : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP)
    (hcS : 0 < cS) (hcI : 0 < cI) :
    ∀ t ≥ 0, 0 < S t ∧ 0 ≤ E t ∧ 0 < I t ∧ 0 ≤ RT t ∧ 0 ≤ RP t ∧ (0 ≤ D 0 → 0 ≤ D t) := by
  have hSI := positivity_S_I_of_isSEIRTRPDEqs hθ hε hΨ hΦ hβ_cont hβ_nonneg hp0 hγ hEqs hHist
    hcS hcI
  intro t ht
  have hS_nn : ∀ s ≥ 0, 0 ≤ S s := fun s _ ↦ (hSI s).1.le
  have hI_nn : ∀ s ≥ 0, 0 ≤ I s := fun s _ ↦ (hSI s).2.le
  refine ⟨(hSI t).1, ?_, (hSI t).2, ?_, ?_, ?_⟩
  · exact nonneg_E_of_isSEIRTRPDEqs_repaired hθ hΨ hβ_cont hβ_nonneg hβ_hist hcS.le hcI.le
      hS_nn hI_nn hEqs hHist hInit.E_zero ht
  · exact nonneg_RT_of_isSEIRTRPDEqs hε hΦ hp0 hγ hcI.le hI_nn hEqs hHist hInit.RT_zero ht
  · exact nonneg_RP_of_isSEIRTRPDEqs hθ hΨ hp1 hγ hcI.le hI_nn hEqs hInit.RP_zero ht
  · intro hD0
    exact hD0.trans (D_zero_le_of_isSEIRTRPDEqs hμ hI_nn hEqs ht)

/-- Constant contact-rate history specialization of `nonneg_of_isSEIRTRPDEqs_repaired`: when
`β s = β₀` on `[-L, 0]`, every solution of System 1 with constant positive history and initial
values `\eqref{eq:Es}`--`\eqref{eq:RPs}` satisfies `0 < S t`, `0 ≤ E t`, `0 < I t`, `0 ≤ RT t`,
`0 ≤ RP t` (and `0 ≤ D t` when `0 ≤ D 0`) for all `t ≥ 0`. -/
theorem nonneg_of_isSEIRTRPDEqs_constBetaHistory
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {β₀ θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hβ_hist : ∀ s ∈ Icc (-L) 0, β s = β₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hInit : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP)
    (hcS : 0 < cS) (hcI : 0 < cI) :
    ∀ t ≥ 0, 0 < S t ∧ 0 ≤ E t ∧ 0 < I t ∧ 0 ≤ RT t ∧ 0 ≤ RP t ∧ (0 ≤ D 0 → 0 ≤ D t) :=
  nonneg_of_isSEIRTRPDEqs_repaired hθ hε hΨ hΦ hβ_cont hβ_nonneg
    (integral_beta_history_eq_of_eqOn hθ.le hΨ hβ_hist).le
    hp0 hp1 hγ hμ hEqs hHist hInit hcS hcI

/-- Repaired Theorem `[Boundedness]`: under the hypotheses of `nonneg_of_isSEIRTRPDEqs_repaired`,
each active compartment lies in `[0, N₀]` where `N₀ = totalActivePop S E I RT RP 0`, and the
cumulative deaths satisfy `D 0 ≤ D t ≤ N₀ + D 0` for all `t ≥ 0`. -/
theorem bounded_of_isSEIRTRPDEqs_repaired
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {β₀ θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hβ_hist : ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s ≤ β₀ * ∫ τ in θ..L, Ψ τ * τ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hInit : HasSEIRTRPDInit β₀ θ L ε M p γ cS cI Φ Ψ E RT RP)
    (hcS : 0 < cS) (hcI : 0 < cI) :
    let N₀ := totalActivePop S E I RT RP 0
    ∀ t ≥ 0, S t ∈ Icc 0 N₀ ∧ E t ∈ Icc 0 N₀ ∧ I t ∈ Icc 0 N₀ ∧
      RT t ∈ Icc 0 N₀ ∧ RP t ∈ Icc 0 N₀ ∧ D 0 ≤ D t ∧ D t ≤ N₀ + D 0 := by
  intro N₀ t ht
  have hnn := nonneg_of_isSEIRTRPDEqs_repaired hθ hε hΨ hΦ hβ_cont hβ_nonneg hβ_hist hp0 hp1
    hγ hμ hEqs hHist hInit hcS hcI
  have hI_pos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ I s := fun s hs ↦ (hnn s hs.le).2.2.1.le
  have hanti := hEqs.antitoneOn_totalActivePop hμ hI_pos
  have hN_le : totalActivePop S E I RT RP t ≤ N₀ := hanti (mem_Ici.mpr le_rfl) ht ht
  rw [totalActivePop_def] at hN_le
  obtain ⟨hSt, hEt, hIt, hRTt, hRPt, _⟩ := hnn t ht
  have hcons := hEqs.totalPopWithDeaths_eq ht
  rw [totalPopWithDeaths_def, totalPopWithDeaths_def, totalActivePop_def] at hcons
  have hD_le : D t ≤ N₀ + D 0 := by
    change S t + E t + I t + RT t + RP t + D t = N₀ + D 0 at hcons
    linarith [hSt.le, hEt, hIt.le, hRTt, hRPt]
  have hD_ge : D 0 ≤ D t := D_zero_le_of_isSEIRTRPDEqs hμ (fun s hs ↦ (hnn s hs).2.2.1.le) hEqs ht
  refine ⟨⟨hSt.le, by linarith⟩, ⟨hEt, by linarith⟩, ⟨hIt.le, by linarith⟩,
    ⟨hRTt, by linarith⟩, ⟨hRPt, by linarith⟩, hD_ge, hD_le⟩

/-- Even without assuming `\eqref{eq:Es}` or any constant-`β` history condition on `[-L, 0]`,
`E t` is bounded below by `E 0 - ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS)` and all
five active compartments `S, E, I, RT, RP` are uniformly bounded on `[0, ∞)`. -/
theorem bounded_of_isSEIRTRPDEqs
    {β Φ Ψ S E I RT RP D : ℝ → ℝ} {θ L ε M p γ μ cS cI : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε)
    (hΨ : IsDelayDensityOn θ L Ψ) (hΦ : IsDelayDensityOn ε M Φ)
    (hβ_cont : Continuous β) (hβ_nonneg : ∀ s, 0 ≤ β s)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D)
    (hHist : HasSEIRTRPDHistory cS cI S I)
    (hcS : 0 < cS) (hcI : 0 < cI) :
    (∀ t ≥ 0, E 0 - ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS) ≤ E t) ∧
      ∃ B : ℝ, ∀ t ≥ 0,
        |S t| ≤ B ∧ |E t| ≤ B ∧ |I t| ≤ B ∧ |RT t| ≤ B ∧ |RP t| ≤ B := by
  have hSI := positivity_S_I_of_isSEIRTRPDEqs hθ hε hΨ hΦ hβ_cont hβ_nonneg hp0 hγ hEqs hHist
    hcS hcI
  set lE : ℝ := E 0 - ∫ τ in θ..L, Ψ τ * ∫ s in (-τ)..0, β s * (cI * cS)
  set lRT : ℝ := RT 0 - cI * p * γ * ∫ ρ in ε..M, Φ ρ * ρ
  set lRP : ℝ := RP 0
  have hE_ge : ∀ t ≥ 0, lE ≤ E t := by
    intro t ht
    rw [eq_integral_E_of_isSEIRTRPDEqs hθ hΨ hβ_cont hEqs hHist ht]
    have htail := E_lower_bound_term_nonneg hθ hΨ hβ_nonneg hcS.le hcI.le
      (fun s _ ↦ (hSI s).1.le) (fun s _ ↦ (hSI s).2.le) hHist t
    linarith
  have hRT_ge : ∀ t ≥ 0, lRT ≤ RT t := by
    intro t ht
    have hf := integral_diff_delay_fubini (f := RT) (g := I) (K := Φ)
      (a := ε) (b := M) (c := p * γ) hε.le ht hΦ hEqs.continuous_I hEqs.continuousOn_RT
      fun s hs ↦ (hEqs.hasDerivAt_RT hs).congr_deriv (by ring)
    have hhist_term := integral_RT_history_term hε.le hΦ (fun s hs ↦ hHist.I_eq hs)
    have htail : 0 ≤ p * γ * ∫ ρ in ε..M, Φ ρ * ∫ s in (t - ρ)..t, I s := by
      refine mul_nonneg (mul_nonneg hp0 hγ)
        (intervalIntegral.integral_nonneg hΦ.le fun ρ hρ ↦ ?_)
      have hρ0 : 0 ≤ ρ := hε.le.trans hρ.1
      exact mul_nonneg (hΦ.nonneg ρ)
        (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ (hSI s).2.le)
    rw [hf, hhist_term]
    linarith
  have hRP_ge : ∀ t ≥ 0, lRP ≤ RP t :=
    fun t ht ↦ RP_zero_le_of_isSEIRTRPDEqs hp1 hγ (fun s _ ↦ (hSI s).2.le) hEqs ht
  refine ⟨hE_ge, ?_⟩
  set N₀ : ℝ := totalActivePop S E I RT RP 0
  set B : ℝ := |N₀| + |lE| + |lRT| + |lRP|
  refine ⟨B, fun t ht ↦ ?_⟩
  have hanti := hEqs.antitoneOn_totalActivePop hμ fun s hs ↦ (hSI s).2.le
  have hN_le : totalActivePop S E I RT RP t ≤ N₀ := hanti (mem_Ici.mpr le_rfl) ht ht
  rw [totalActivePop_def] at hN_le
  have hSt : 0 ≤ S t := (hSI t).1.le
  have hIt : 0 ≤ I t := (hSI t).2.le
  have hEt := hE_ge t ht
  have hRTt := hRT_ge t ht
  have hRPt := hRP_ge t ht
  have hN1 := le_abs_self N₀; have hN2 := neg_abs_le N₀
  have hE1 := le_abs_self lE; have hE2 := neg_abs_le lE
  have hRT1 := le_abs_self lRT; have hRT2 := neg_abs_le lRT
  have hRP1 := le_abs_self lRP; have hRP2 := neg_abs_le lRP
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ### Continuous Triangular Delay Kernels and Erratum 1 Counterexample -/

/-- Continuous triangular probability density on `[a, b]` with peak at `m` (`a < m < b`). -/
noncomputable def triKernel (a m b τ : ℝ) : ℝ :=
  2 / (b - a) * max 0 (min ((τ - a) / (m - a)) ((b - τ) / (b - m)))

theorem triKernel_def (a m b τ : ℝ) :
    triKernel a m b τ = 2 / (b - a) * max 0 (min ((τ - a) / (m - a)) ((b - τ) / (b - m))) := rfl

@[simp, grind =]
theorem triKernel_of_notMem {a m b τ : ℝ} (ham : a < m) (hmb : m < b) (hτ : τ ∉ Icc a b) :
    triKernel a m b τ = 0 := by
  rw [triKernel_def]
  have hmin : min ((τ - a) / (m - a)) ((b - τ) / (b - m)) ≤ 0 := by
    by_cases hlt : τ < a
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le)
        (sub_pos.mpr ham).le)
    · have hgt : b < τ := lt_of_not_ge fun hle ↦ hτ ⟨not_lt.mp hlt, hle⟩
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt.le)
        (sub_pos.mpr hmb).le)
  rw [max_eq_left hmin, mul_zero]

/-- Nonnegativity of `triKernel a m b` whenever `a ≤ b`. -/
theorem triKernel_nonneg {a m b : ℝ} (hab : a ≤ b) (τ : ℝ) : 0 ≤ triKernel a m b τ := by
  rw [triKernel_def]
  exact mul_nonneg (div_nonneg zero_le_two (sub_nonneg.mpr hab)) (le_max_left _ _)

/-- Continuity of the triangular kernel `triKernel a m b` on `ℝ`. -/
theorem continuous_triKernel (a m b : ℝ) : Continuous (triKernel a m b) := by
  have h : triKernel a m b =
      fun τ ↦ 2 / (b - a) * max 0 (min ((τ - a) / (m - a)) ((b - τ) / (b - m))) :=
    funext (triKernel_def a m b)
  rw [h]
  fun_prop

/-- For `0 ≤ a < m < b`, `triKernel a m b` is a delay probability density on `[a, b]`. -/
theorem isDelayDensityOn_triKernel {a m b : ℝ} (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) :
    IsDelayDensityOn a b (triKernel a m b) := by
  have hab : a < b := ham.trans hmb
  have hint_Icc : IntegrableOn (triKernel a m b) (Icc a b) volume :=
    (continuous_triKernel a m b).continuousOn.integrableOn_Icc
  have hint : Integrable (triKernel a m b) volume := by
    have hind : (Icc a b).indicator (triKernel a m b) = triKernel a m b := by
      ext τ
      by_cases hτ : τ ∈ Icc a b
      · exact Set.indicator_of_mem hτ _
      · rw [Set.indicator_of_notMem hτ, triKernel_of_notMem ham hmb hτ]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]
    exact hint_Icc
  have hleft_congr : EqOn (triKernel a m b)
      (fun τ ↦ 2 / (b - a) / (m - a) * (τ - a)) (uIcc a m) := by
    intro τ hτ
    rw [uIcc_of_le ham.le] at hτ
    have h1 : (τ - a) / (m - a) ≤ (b - τ) / (b - m) :=
      ((div_le_one (sub_pos.mpr ham)).mpr (sub_le_sub_right hτ.2 a)).trans
        ((one_le_div (sub_pos.mpr hmb)).mpr (sub_le_sub_left hτ.2 b))
    have h0 : 0 ≤ (τ - a) / (m - a) := div_nonneg (sub_nonneg.mpr hτ.1) (sub_pos.mpr ham).le
    rw [triKernel_def, min_eq_left h1, max_eq_right h0]
    ring
  have hright_congr : EqOn (triKernel a m b)
      (fun τ ↦ 2 / (b - a) / (b - m) * (b - τ)) (uIcc m b) := by
    intro τ hτ
    rw [uIcc_of_le hmb.le] at hτ
    have h2 : (b - τ) / (b - m) ≤ (τ - a) / (m - a) :=
      ((div_le_one (sub_pos.mpr hmb)).mpr (sub_le_sub_left hτ.1 b)).trans
        ((one_le_div (sub_pos.mpr ham)).mpr (sub_le_sub_right hτ.1 a))
    have h0 : 0 ≤ (b - τ) / (b - m) := div_nonneg (sub_nonneg.mpr hτ.2) (sub_pos.mpr hmb).le
    rw [triKernel_def, min_eq_right h2, max_eq_right h0]
    ring
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hleft_int : ∫ τ in a..m, triKernel a m b τ = (m - a) / (b - a) := by
    rw [intervalIntegral.integral_congr hleft_congr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u) a, sub_self, integral_id]
    have hma : m - a ≠ 0 := (sub_pos.mpr ham).ne'
    field_simp
    ring
  have hright_int : ∫ τ in m..b, triKernel a m b τ = (b - m) / (b - a) := by
    rw [intervalIntegral.integral_congr hright_congr, intervalIntegral.integral_const_mul]
    have hsub : ∫ τ in m..b, (b - τ) = (b - m) ^ 2 / 2 := by
      have hc : (∫ τ in m..b, (b - τ)) = ∫ u in (0 : ℝ)..(b - m), u := by
        simpa only [sub_self, sub_sub_cancel] using
          (intervalIntegral.integral_comp_sub_left (fun u ↦ u) b (a := m) (b := b))
      rw [hc, integral_id]
      ring
    rw [hsub]
    have hbm : b - m ≠ 0 := (sub_pos.mpr hmb).ne'
    field_simp
  have h_ab : ∫ τ in a..b, triKernel a m b τ = 1 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_triKernel a m b).intervalIntegrable (μ := volume) a m)
      ((continuous_triKernel a m b).intervalIntegrable (μ := volume) m b)
    rw [← hadj, hleft_int, hright_int]
    field_simp
    ring
  have h_Ioi : ∫ τ in Ioi (0 : ℝ), triKernel a m b τ = 1 := by
    have hsub : ∫ τ in Ioi (0 : ℝ), triKernel a m b τ = ∫ τ in Ioc a b, triKernel a m b τ := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun τ hτ ↦ ha.trans_lt hτ.1) ?_
      filter_upwards [volume.ae_ne a] with τ hne hmem
      exact triKernel_of_notMem ham hmb fun h ↦ hmem.2 ⟨lt_of_le_of_ne h.1 (Ne.symm hne), h.2⟩
    rw [hsub, ← intervalIntegral.integral_of_le hab.le, h_ab]
  exact ⟨hab.le, triKernel_nonneg hab.le, fun _ hτ ↦ triKernel_of_notMem ham hmb hτ, hint, h_Ioi⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the repaired positivity and
boundedness theorems using smooth constant contact rate `β ≡ 1`, continuous triangular delay
densities `Ψ = triKernel 1 (3 / 2) 2` and `Φ = triKernel 2 (5 / 2) 3`, `p = 1 / 2`, `γ = 1 / 10`,
`μ = 1 / 20`, `cS = 100`, `cI = 1`, and `D 0 = 0`. -/
theorem nonneg_bounded_triKernel_witness :
    let β : ℝ → ℝ := fun _ ↦ 1
    let Ψ : ℝ → ℝ := triKernel 1 (3 / 2) 2
    let Φ : ℝ → ℝ := triKernel 2 (5 / 2) 3
    ContDiff ℝ ∞ β ∧ (∀ t, 0 < β t) ∧
      Continuous Ψ ∧ IsDelayDensityOn 1 2 Ψ ∧
      Continuous Φ ∧ IsDelayDensityOn 2 3 Φ ∧
      ∃ S E I RT RP D : ℝ → ℝ,
        IsSEIRTRPDEqs β Φ Ψ (1 / 2) (1 / 10) (1 / 20) S E I RT RP D ∧
        HasSEIRTRPDHistory 100 1 S I ∧
        HasSEIRTRPDInit 1 1 2 2 3 (1 / 2) (1 / 10) 100 1 Φ Ψ E RT RP ∧
        D 0 = 0 ∧
        (∀ t ≥ 0, 0 < S t ∧ 0 ≤ E t ∧ 0 < I t ∧ 0 ≤ RT t ∧ 0 ≤ RP t ∧ (0 ≤ D 0 → 0 ≤ D t)) ∧
        (let N₀ := totalActivePop S E I RT RP 0
         ∀ t ≥ 0, S t ∈ Icc 0 N₀ ∧ E t ∈ Icc 0 N₀ ∧ I t ∈ Icc 0 N₀ ∧
           RT t ∈ Icc 0 N₀ ∧ RP t ∈ Icc 0 N₀ ∧ D 0 ≤ D t ∧ D t ≤ N₀ + D 0) := by
  intro β Ψ Φ
  have hβ_smooth : ContDiff ℝ ∞ β := by dsimp only [β]; fun_prop
  have hβ_pos : ∀ t, 0 < β t := fun t ↦ by dsimp only [β]; positivity
  have hΨ_cont : Continuous Ψ := continuous_triKernel 1 (3 / 2) 2
  have hΦ_cont : Continuous Φ := continuous_triKernel 2 (5 / 2) 3
  have hΨ := isDelayDensityOn_triKernel (a := 1) (m := 3 / 2) (b := 2)
    zero_le_one (by norm_num) (by norm_num)
  have hΦ := isDelayDensityOn_triKernel (a := 2) (m := 5 / 2) (b := 3)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0⟩ :=
    exists_seirtrpdSol_constHistory (β := β) (β₀ := 1) (p := 1 / 2) (γ := 1 / 10)
      (μ := 1 / 20) (cS := 100) (cI := 1) hβ_smooth.continuous zero_lt_one (by norm_num) hΨ hΦ
  have hβ_hist_eq : ∀ s ∈ Icc (-2 : ℝ) 0, β s = 1 := fun _ _ ↦ rfl
  have hβ_hist_le : ∫ τ in (1 : ℝ)..2, Ψ τ * ∫ s in (-τ)..0, β s ≤
      (1 : ℝ) * ∫ τ in (1 : ℝ)..2, Ψ τ * τ :=
    (integral_beta_history_eq_of_eqOn zero_le_one hΨ hβ_hist_eq).le
  have hnn := nonneg_of_isSEIRTRPDEqs_constBetaHistory zero_lt_one (by norm_num) hΨ hΦ
    hβ_smooth.continuous (fun s ↦ (hβ_pos s).le) hβ_hist_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hEqs hHist hInit (by norm_num) zero_lt_one
  have hbnd := bounded_of_isSEIRTRPDEqs_repaired zero_lt_one (by norm_num) hΨ hΦ
    hβ_smooth.continuous (fun s ↦ (hβ_pos s).le) hβ_hist_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hEqs hHist hInit (by norm_num) zero_lt_one
  exact ⟨hβ_smooth, hβ_pos, hΨ_cont, hΨ, hΦ_cont, hΦ, S, E, I, RT, RP, D, hEqs, hHist, hInit,
    hD0, hnn, hbnd⟩

private lemma counterexample_S_int01
    {β Φ Ψ S E I RT RP D : ℝ → ℝ}
    (hβ_cont : Continuous β) (hΦ : IsDelayDensityOn 2 3 Φ)
    (hEqs : IsSEIRTRPDEqs β Φ Ψ (1 / 2) 1 1 S E I RT RP D)
    (hHist : HasSEIRTRPDHistory 1 1 S I) :
    ∫ s in (0 : ℝ)..1, β s * I s * S s = 3 / 2 - S 1 := by
  have hΦ_one : ∫ ρ in (2 : ℝ)..3, Φ ρ = 1 := integral_interval_eq_one hΦ (by norm_num)
  have hderiv_S : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ (1 / 2 : ℝ) * x - S x)
      (β s * I s * S s) s := by
    intro s hs
    have hconv : ∫ ρ in Ioi (0 : ℝ), I (s - ρ) * Φ ρ = 1 := by
      rw [hΦ.integral_Ioi_mul_eq_intervalIntegral (by norm_num) I s]
      have hI_one : EqOn (fun ρ ↦ I (s - ρ) * Φ ρ) Φ (uIcc 2 3) := by
        intro ρ hρ
        rw [uIcc_of_le (by norm_num)] at hρ
        have hsub0 : s - ρ ≤ 0 := by linarith [hs.2, hρ.1]
        dsimp only
        rw [hHist.I_eq hsub0, one_mul]
      rw [intervalIntegral.integral_congr hI_one, hΦ_one]
    have hS_d := hEqs.hasDerivAt_S hs.1
    rw [hconv] at hS_d
    refine (((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).sub hS_d).congr_deriv ?_
    ring
  have hcont_bis : Continuous (fun s ↦ β s * I s * S s) :=
    (hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S
  have hsub_cont : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * x - S x) :=
    (continuous_const.mul continuous_id').sub hEqs.continuous_S
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hsub_cont.continuousOn hderiv_S (hcont_bis.intervalIntegrable _ _)
  rw [hFTC, hHist.S_zero]
  ring

private lemma counterexample_E_one_lt_zero
    {Φ Ψ S E I RT RP D : ℝ → ℝ}
    (hΨ : IsDelayDensityOn 1 2 Ψ) (hΦ : IsDelayDensityOn 2 3 Φ)
    (hEqs : IsSEIRTRPDEqs (fun t ↦ 1 + 10 * t ^ 2) Φ Ψ (1 / 2) 1 1 S E I RT RP D)
    (hHist : HasSEIRTRPDHistory 1 1 S I)
    (hInit : HasSEIRTRPDInit ((fun t : ℝ ↦ 1 + 10 * t ^ 2) 0) 1 2 2 3 (1 / 2) 1 1 1 Φ Ψ E RT RP) :
    E 1 < 0 := by
  let β : ℝ → ℝ := fun t ↦ 1 + 10 * t ^ 2
  have hβ_cont : Continuous β := by dsimp only [β]; fun_prop
  have hβ_pos : ∀ t, 0 < β t := fun t ↦ by dsimp only [β]; positivity
  have hSI := positivity_S_I_of_isSEIRTRPDEqs zero_lt_one (by norm_num) hΨ hΦ hβ_cont
    (fun t ↦ (hβ_pos t).le) (by norm_num) zero_le_one hEqs hHist zero_lt_one zero_lt_one
  have hE1 := eq_integral_E_of_isSEIRTRPDEqs zero_lt_one hΨ hβ_cont hEqs hHist zero_le_one
  have hE0_eq : E 0 = ∫ τ in (1 : ℝ)..2, Ψ τ * τ := by
    have h0 := hInit.E_zero
    norm_num at h0
    exact h0
  have hS_int01 := counterexample_S_int01 hβ_cont hΦ hEqs hHist
  have hβ_int : ∀ u v : ℝ, ∫ s in u..v, β s = (v - u) + 10 / 3 * (v ^ 3 - u ^ 3) := by
    intro u v
    have hprim : ∀ x ∈ uIcc u v, HasDerivAt (fun y : ℝ ↦ y + 10 / 3 * y ^ 3) (β x) x := by
      intro x _
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
        simpa using (hasDerivAt_pow 3 x)
      refine ((hasDerivAt_id x).add (hp.const_mul (10 / 3 : ℝ))).congr_deriv ?_
      dsimp only [β]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hβ_cont.intervalIntegrable _ _)]
    ring
  have h_diff_congr : EqOn
      (fun τ ↦ (Ψ τ * ∫ s in (1 - τ)..1, β s * I s * S s) -
        (Ψ τ * ∫ s in (-τ)..0, β s * (1 * 1)))
      (fun τ ↦ Ψ τ * ((3 / 2 - S 1) + (-(10 / 3 : ℝ) - 9 * (τ - 1) - 10 * (τ - 1) ^ 2 - τ)))
      (uIcc 1 2) := by
    intro τ hτ
    rw [uIcc_of_le (by norm_num)] at hτ
    have hτ1 : 1 - τ ≤ 0 := by linarith [hτ.1]
    have hc : Continuous fun s ↦ β s * I s * S s :=
      (hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S
    have hsplit : (∫ s in (1 - τ)..1, β s * I s * S s) =
        (∫ s in (1 - τ)..0, β s * I s * S s) + ∫ s in (0 : ℝ)..1, β s * I s * S s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    have hneg_part : (∫ s in (1 - τ)..0, β s * I s * S s) = ∫ s in (1 - τ)..0, β s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ1] at hs
      rw [hHist.I_eq hs.2, hHist.S_eq hs.2, mul_one, mul_one]
    have hhist_part : (∫ s in (-τ)..0, β s * (1 * 1)) = ∫ s in (-τ)..0, β s := by
      simp only [mul_one]
    dsimp only
    rw [hsplit, hneg_part, hS_int01, hhist_part, hβ_int (1 - τ) 0, hβ_int (-τ) 0]
    ring
  have hΨ_one : ∫ τ in (1 : ℝ)..2, Ψ τ = 1 := integral_interval_eq_one hΨ zero_le_one
  have hi_tail : IntervalIntegrable (fun τ ↦ Ψ τ * ∫ s in (1 - τ)..1, β s * I s * S s)
      volume 1 2 := by
    have hc : Continuous fun s ↦ β s * I s * S s :=
      (hβ_cont.mul hEqs.continuous_I).mul hEqs.continuous_S
    exact hΨ.integrable.intervalIntegrable.mul_continuousOn
      (continuous_intervalIntegral_sub_right hc 1).continuousOn
  have hi_hist : IntervalIntegrable (fun τ ↦ Ψ τ * ∫ s in (-τ)..0, β s * (1 * 1)) volume 1 2 :=
    hΨ.integrable.intervalIntegrable.mul_continuousOn
      (continuous_intervalIntegral_neg_zero (hβ_cont.mul continuous_const)).continuousOn
  have hi_id : IntervalIntegrable (fun τ ↦ Ψ τ * τ) volume 1 2 :=
    hΨ.integrable.intervalIntegrable.mul_continuousOn continuousOn_id
  have hE1_eq : E 1 = ∫ τ in (1 : ℝ)..2,
      Ψ τ * ((3 / 2 - S 1) - 10 / 3 - 9 * (τ - 1) - 10 * (τ - 1) ^ 2) := by
    rw [hE1, hE0_eq]
    have hsub1 : ((∫ τ in (1 : ℝ)..2, Ψ τ * τ) -
          ∫ τ in (1 : ℝ)..2, Ψ τ * ∫ s in (-τ)..0, β s * (1 * 1)) +
          ∫ τ in (1 : ℝ)..2, Ψ τ * ∫ s in (1 - τ)..1, β s * I s * S s =
        (∫ τ in (1 : ℝ)..2, Ψ τ * τ) +
          ((∫ τ in (1 : ℝ)..2, Ψ τ * ∫ s in (1 - τ)..1, β s * I s * S s) -
            ∫ τ in (1 : ℝ)..2, Ψ τ * ∫ s in (-τ)..0, β s * (1 * 1)) := by ring
    have hi_rhs : IntervalIntegrable
        (fun τ ↦ Ψ τ * ((3 / 2 - S 1) + (-(10 / 3 : ℝ) - 9 * (τ - 1) - 10 * (τ - 1) ^ 2 - τ)))
        volume 1 2 := hΨ.integrable.intervalIntegrable.mul_continuousOn (by fun_prop)
    rw [hsub1, ← intervalIntegral.integral_sub hi_tail hi_hist,
      intervalIntegral.integral_congr h_diff_congr, ← intervalIntegral.integral_add hi_id hi_rhs]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have h_le : E 1 ≤ ∫ τ in (1 : ℝ)..2, Ψ τ * ((3 / 2 - S 1) - 10 / 3) := by
    rw [hE1_eq]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hΨ.integrable.intervalIntegrable.mul_continuousOn (by fun_prop))
      (hΨ.integrable.intervalIntegrable.mul_continuousOn continuousOn_const) fun τ hτ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [hτ.1]) (hΨ.nonneg τ)
  rw [intervalIntegral.integral_mul_const, hΨ_one, one_mul] at h_le
  linarith [(hSI 1).1]

/-- Counterexample for Erratum 1 (`\eqref{eq:Es}` / `\ref{Thm:Non-negativity}`): with smooth
strictly positive contact rate `β t = 1 + 10 * t ^ 2`, continuous triangular delay densities on
`[1, 2]` and `[2, 3]`, `p = 1 / 2`, `γ = μ = cS = cI = 1`, `β₀ = β 0 = 1`, and `D 0 = 0`, all
standing and explicit hypotheses of Theorem `\ref{Thm:Non-negativity}` hold, yet `E 1 < 0`. -/
theorem not_nonneg_E_without_beta_history_hyp :
    let β : ℝ → ℝ := fun t ↦ 1 + 10 * t ^ 2
    let Ψ : ℝ → ℝ := triKernel 1 (3 / 2) 2
    let Φ : ℝ → ℝ := triKernel 2 (5 / 2) 3
    ContDiff ℝ ∞ β ∧ (∀ t, 0 < β t) ∧
      Continuous Ψ ∧ IsDelayDensityOn 1 2 Ψ ∧
      Continuous Φ ∧ IsDelayDensityOn 2 3 Φ ∧
      ∃ S E I RT RP D : ℝ → ℝ,
        IsSEIRTRPDEqs β Φ Ψ (1 / 2) 1 1 S E I RT RP D ∧
        HasSEIRTRPDHistory 1 1 S I ∧
        HasSEIRTRPDInit (β 0) 1 2 2 3 (1 / 2) 1 1 1 Φ Ψ E RT RP ∧
        D 0 = 0 ∧ E 1 < 0 := by
  intro β Ψ Φ
  have hβ_smooth : ContDiff ℝ ∞ β := by dsimp only [β]; fun_prop
  have hβ_pos : ∀ t, 0 < β t := fun t ↦ by dsimp only [β]; positivity
  have hΨ_cont : Continuous Ψ := continuous_triKernel 1 (3 / 2) 2
  have hΦ_cont : Continuous Φ := continuous_triKernel 2 (5 / 2) 3
  have hΨ := isDelayDensityOn_triKernel (a := 1) (m := 3 / 2) (b := 2)
    zero_le_one (by norm_num) (by norm_num)
  have hΦ := isDelayDensityOn_triKernel (a := 2) (m := 5 / 2) (b := 3)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S, E, I, RT, RP, D, hEqs, hHist, hInit, hD0⟩ :=
    exists_seirtrpdSol_constHistory (β := β) (β₀ := β 0) (p := 1 / 2) (γ := 1) (μ := 1)
      (cS := 1) (cI := 1) hβ_smooth.continuous zero_lt_one (by norm_num) hΨ hΦ
  exact ⟨hβ_smooth, hβ_pos, hΨ_cont, hΨ, hΦ_cont, hΦ, S, E, I, RT, RP, D, hEqs, hHist, hInit,
    hD0, counterexample_E_one_lt_zero hΨ hΦ hEqs hHist hInit⟩

/-- Negation of the unrepaired statement of `\ref{Thm:Non-negativity}` without a contact-rate
history constraint on `[-L, 0]`, even under strict parameter inequalities. -/
theorem not_forall_nonneg_E_without_beta_history_hyp :
    ¬ ∀ (β Φ Ψ : ℝ → ℝ) (θ L ε M p γ μ cS cI : ℝ) (S E I RT RP D : ℝ → ℝ),
        ContDiff ℝ ∞ β → (∀ t, 0 < β t) → 0 < θ → θ < L → 0 < ε → ε < M →
        Continuous Ψ → IsDelayDensityOn θ L Ψ →
        Continuous Φ → IsDelayDensityOn ε M Φ →
        0 < p → p < 1 → 0 < γ → 0 < μ → 0 < cS → 0 < cI →
        IsSEIRTRPDEqs β Φ Ψ p γ μ S E I RT RP D →
        HasSEIRTRPDHistory cS cI S I →
        HasSEIRTRPDInit (β 0) θ L ε M p γ cS cI Φ Ψ E RT RP →
        D 0 = 0 →
        ∀ t > 0, 0 ≤ E t := by
  intro hall
  obtain ⟨hβ_smooth, hβ_pos, hΨ_cont, hΨ, hΦ_cont, hΦ, S, E, I, RT, RP, D,
      hEqs, hHist, hInit, hD0, hE1_neg⟩ := not_nonneg_E_without_beta_history_hyp
  have hnn := hall (fun t ↦ 1 + 10 * t ^ 2) (triKernel 2 (5 / 2) 3) (triKernel 1 (3 / 2) 2)
    1 2 2 3 (1 / 2) 1 1 1 1 S E I RT RP D hβ_smooth hβ_pos zero_lt_one one_lt_two
    (by norm_num) (by norm_num) hΨ_cont hΨ hΦ_cont hΦ (by norm_num) (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one hEqs hHist hInit hD0 1 zero_lt_one
  linarith

end Papers.arxiv_2511_11246
