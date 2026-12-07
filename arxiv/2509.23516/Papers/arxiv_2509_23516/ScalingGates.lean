module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23516.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Non-Dimensionalisation, Differentiable Resets, and Per-Link Queue Gates for NOS

This module formalizes the state-and-time non-dimensionalisation and scaling identities, the
analytic properties of the event-triggered and continuous sigmoidal resets, the surrogate-gradient
and sharpness homotopy schedules, the truncated-BPTT recovery window criterion, and the per-link
queue ODE forward invariance and capacity-gating maps of the Network-Optimised Spiking (NOS) model
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_23516.fSat_rescale`, `fSatDeriv_rescale`, `fSatDerivMax_rescale`,
  `nosUDrift_rescale`, `shotKernel_rescale`, `shotNoiseSum_rescale`: dimensional parameter and
  trajectory rescaling of excitability, recovery, and causal `expShotKernel` shot-noise sums under
  $v(t) = V \tilde v(t / T)$.
- `Papers.arxiv_2509_23516.netDrain_rescaled_sub_mul`, `netDrain_rescaled_ne_mul_of_xi_one`,
  `netDrain_rescaled_admissible_counterexample`: discrepancy of the fixed-$\xi = 1$ net drain
  under time rescaling $T \ne 1$, together with an explicit witness inside the admissible box.
- `Papers.arxiv_2509_23516.nosVDriftGen_rescale`, `nosTrajectory_rescale_iff`,
  `netDrainGen_rescale`, `threshold_proxy_rescale_iff`, `nosConstDrive_rescale`,
  `nosEqMap_rescale`, `opMargin_rescale`, `opMarginRest_rescale`: exact two-state ODE trajectory
  equivalence, scalar equilibrium and operational margin rescaling, and network-stability
  threshold invariance when the inverse-time recovery coupling scales as $\tilde\xi = \xi T$.
- `Papers.arxiv_2509_23516.contDiff_softExpResetV`, `abs_softExpResetV_sub_lt`,
  `softExpResetV_mem_Icc`, `tendsto_softExpResetV_atTop`, `discreteSoftResetV_mem_Icc`:
  smoothness, contraction toward baseline, interval invariance, and hard-reset limit of soft
  exponential resets.
- `Papers.arxiv_2509_23516.logisticSigmoid_mem_Ioo`, `logisticSigmoid_neg`,
  `strictMono_logisticSigmoid`, `tendsto_contPullback_atTop_of_lt`,
  `tendsto_contPullback_atTop_of_gt`, `fastSigmoidDeriv_mem_Ioc`, `strictAntiOn_fastSigmoidDeriv`,
  `monotoneOn_homotopySharpness_Ici`, `nosUDrift_zero_bptt_window_iff`: `Real.sigmoid`-grounded
  logistic pullback homotopy limits, fast-sigmoid surrogate bounds, sharpness schedule
  monotonicity, and `nosUDrift` BPTT recovery window.
- `Papers.arxiv_2509_23516.leakyLinkQueueDrift_eq_linkQueueDrift`,
  `leakyLinkQueue_mem_Icc_of_Icc`, `strictAntiOn_capacityFadeGate`, `strictAnti_linkLogisticGate`,
  `abs_effWeight_le`: reduction of leaky accumulator link queues, $[0, 1]$ forward invariance of
  the per-link queue ODE, and monotonicity and attenuation bounds of per-link capacity gates.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`):
  Appendix N (Equations (107)--(116)), Appendix D (Equations (16)--(18), (20)), Appendix E
  (Equations (26)--(27)), and Appendix J (Equations (43)--(47)).

## Formalization notes

See `## Formalization Notes` in `README.md` for Item 5: when $\xi$ is fixed to $1$ in both
coordinate systems while $\tilde b = b$, $\tilde a = a T$, and $\tilde\mu = \mu T$, the ratio
$\tilde a \tilde b / (\tilde a + \tilde\mu) = a b / (a + \mu)$ does not acquire a factor of $T$,
refuting $\tilde\Lambda = T \Lambda$ for $T \ne 1$ and $a b \ne 0$; rescaling $\tilde\xi = \xi T$
restores exact invariance $\tilde\Lambda_{\tilde\xi} = T \Lambda_\xi$.
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Topology

/-! ### Non-dimensionalisation and dimensional scaling -/

private theorem hasDerivAt_rescale_lhs {vTilde : ℝ → ℝ} {dVTilde t : ℝ} (V T : ℝ)
    (hv : HasDerivAt vTilde dVTilde (t / T)) :
    HasDerivAt (fun s ↦ V * vTilde (s / T)) ((V / T) * dVTilde) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := by
    simpa [one_div] using (hasDerivAt_id t).div_const T
  exact ((hv.comp t hlin).const_mul V).congr_deriv (by ring)

private theorem hasDerivAt_rescale_at_mul {vTilde : ℝ → ℝ} {dVTilde T tTilde : ℝ} (V : ℝ)
    (hT : T ≠ 0) (hv : HasDerivAt vTilde dVTilde tTilde) :
    HasDerivAt (fun s ↦ V * vTilde (s / T)) ((V / T) * dVTilde) (T * tTilde) :=
  hasDerivAt_rescale_lhs V T (by rwa [mul_div_cancel_left₀ tTilde hT])

private theorem hasDerivAt_rescale_at_mul_iff {vTilde : ℝ → ℝ} {dV T V tTilde : ℝ}
    (hT : T ≠ 0) (hV : V ≠ 0) :
    HasDerivAt (fun s ↦ V * vTilde (s / T)) dV (T * tTilde) ↔
      HasDerivAt vTilde ((T / V) * dV) tTilde := by
  constructor
  · intro hv
    have hmul : HasDerivAt (fun τ : ℝ ↦ T * τ) T tTilde := by
      simpa using (hasDerivAt_id tTilde).const_mul T
    have hcomp := ((hv.comp tTilde hmul).const_mul (1 / V)).congr_deriv
      (show (1 / V) * (dV * T) = (T / V) * dV by ring)
    have hfun : (fun y ↦ 1 / V * ((fun s ↦ V * vTilde (s / T)) ∘ HMul.hMul T) y) = vTilde := by
      ext τ
      dsimp only [Function.comp_apply]
      rw [mul_div_cancel_left₀ τ hT, ← mul_assoc, one_div_mul_cancel hV, one_mul]
    rwa [hfun] at hcomp
  · intro hv
    exact (hasDerivAt_rescale_at_mul V hT hv).congr_deriv (by field_simp)

/-- Dimensionless rescaling of bounded excitability:
$\frac{T}{V} f_{\mathrm{sat}}(V \tilde v) = f_{\mathrm{sat}}(\alpha T V, \kappa V^2, \tilde v)$
for $V \ne 0$. -/
theorem fSat_rescale {V : ℝ} (hV : V ≠ 0) (α κ T vTilde : ℝ) :
    (T / V) * fSat α κ (V * vTilde) = fSat (α * T * V) (κ * V ^ 2) vTilde := by
  rw [fSat_eq, fSat_eq, mul_div_assoc']
  have hnum : T / V * (α * (V * vTilde) ^ 2) = α * T * V * vTilde ^ 2 := by field_simp
  have hden : 1 + κ * (V * vTilde) ^ 2 = 1 + κ * V ^ 2 * vTilde ^ 2 := by ring
  rw [hnum, hden]

/-- Dimensionless rescaling of the excitability slope:
$T f'_{\mathrm{sat}}(\alpha, \kappa, V \tilde v) =
f'_{\mathrm{sat}}(\alpha T V, \kappa V^2, \tilde v)$. -/
theorem fSatDeriv_rescale (α κ T V vTilde : ℝ) :
    T * fSatDeriv α κ (V * vTilde) = fSatDeriv (α * T * V) (κ * V ^ 2) vTilde := by
  rw [fSatDeriv_eq, fSatDeriv_eq, mul_div_assoc']
  have hnum : T * (2 * α * (V * vTilde)) = 2 * (α * T * V) * vTilde := by ring
  have hden : (1 + κ * (V * vTilde) ^ 2) ^ 2 = (1 + κ * V ^ 2 * vTilde ^ 2) ^ 2 := by ring
  rw [hnum, hden]

/-- Dimensionless rescaling of the global excitability slope ceiling:
$T f'_{\mathrm{sat,max}}(\alpha, \kappa) = f'_{\mathrm{sat,max}}(\alpha T V, \kappa V^2)$ for
$V > 0$ and $\kappa \ge 0$. -/
theorem fSatDerivMax_rescale {V κ : ℝ} (hV : 0 < V) (hκ : 0 ≤ κ) (α T : ℝ) :
    T * fSatDerivMax α κ = fSatDerivMax (α * T * V) (κ * V ^ 2) := by
  rw [fSatDerivMax_eq, fSatDerivMax_eq, Real.sqrt_mul hκ (V ^ 2), Real.sqrt_sq hV.le,
    mul_div_mul_right (α * T) (Real.sqrt κ) hV.ne']
  ring

/-- Dimensionless rescaling of the recovery drift:
$\frac{T}{V}\,\mathrm{nosUDrift}(a, b, \mu, V \tilde v, V \tilde u) =
\mathrm{nosUDrift}(a T, b, \mu T, \tilde v, \tilde u)$ for $V \ne 0$. -/
theorem nosUDrift_rescale {V : ℝ} (hV : V ≠ 0) (a b μ T vTilde uTilde : ℝ) :
    (T / V) * nosUDrift a b μ (V * vTilde) (V * uTilde) =
      nosUDrift (a * T) b (μ * T) vTilde uTilde := by
  rw [nosUDrift_eq, nosUDrift_eq]; field_simp

private theorem delayedTime_rescale {T : ℝ} (hT : T ≠ 0) (tTilde τij : ℝ) :
    (T * tTilde - τij) / T = tTilde - τij / T := by field_simp

/-- Dimensionless rescaling of an individual causal exponential shot-noise arrival response
$\frac{T}{V} A \kappa_s(T \tilde t) = \bigl(\frac{T}{V} A\bigr) \tilde\kappa_s(\tilde t)$
with $\tilde\tau_s = \tau_s / T$ for $T > 0$. -/
theorem shotKernel_rescale {T : ℝ} (hT : 0 < T) (V τs A tTilde : ℝ) :
    (T / V) * (A * expShotKernel τs (T * tTilde)) =
      ((T / V) * A) * expShotKernel (τs / T) tTilde := by
  by_cases ht : 0 ≤ tTilde
  · rw [expShotKernel_of_nonneg τs (mul_nonneg hT.le ht), expShotKernel_of_nonneg (τs / T) ht]
    have hexp : -(T * tTilde) / τs = -tTilde / (τs / T) := by
      rw [div_div_eq_mul_div, neg_mul_eq_neg_mul]
      ring
    rw [hexp, mul_assoc]
  · have ht_neg : tTilde < 0 := lt_of_not_ge ht
    rw [expShotKernel_of_neg τs (mul_neg_of_pos_of_neg hT ht_neg),
      expShotKernel_of_neg (τs / T) ht_neg, mul_zero, mul_zero, mul_zero]

/-- Dimensionless rescaling of a causal shot-noise sum over a finite arrival index set in terms
of `expShotKernel` when $T > 0$. -/
theorem shotNoiseSum_rescale {ι : Type*} {T : ℝ} (hT : 0 < T) (V τs : ℝ)
    (s : Finset ι) (A tArrTilde : ι → ℝ) (tTilde : ℝ) :
    (T / V) * ∑ n ∈ s, A n * expShotKernel τs (T * tTilde - T * tArrTilde n) =
      ∑ n ∈ s, ((T / V) * A n) * expShotKernel (τs / T) (tTilde - tArrTilde n) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sub]
  exact shotKernel_rescale hT V τs (A n) (tTilde - tArrTilde n)

/-! ### Fixed-$\xi$ net-drain scaling discrepancy and repaired $\tilde\xi = \xi T$ invariance -/

/-- Exact discrepancy between the fixed-$\xi = 1$ net drain evaluated at rescaled parameters and
$T$ times the unscaled net drain: the difference equals $(1 - T)\frac{ab}{a + \mu}$. -/
theorem netDrain_rescaled_sub_mul {T a μ : ℝ} (hT : T ≠ 0) (haμ : a + μ ≠ 0) (β lam χ b : ℝ) :
    netDrain (β * T) (lam * T) (χ * T) (a * T) b (μ * T) - T * netDrain β lam χ a b μ =
      (1 - T) * (a * b / (a + μ)) := by
  rw [netDrain_eq, netDrain_eq]
  have hratio : a * T * b / (a * T + μ * T) = a * b / (a + μ) := by
    have hnum : a * T * b = T * (a * b) := by ring
    have hden : a * T + μ * T = T * (a + μ) := by ring
    rw [hnum, hden, mul_div_mul_left (a * b) (a + μ) hT]
  rw [hratio]; field_simp; ring

/-- Counterexample theorem for fixed $\xi = 1$: whenever $T \ne 0$, $T \ne 1$, $a + \mu \ne 0$,
and $a b \ne 0$, the fixed-$\xi = 1$ net drain fails to scale by $T$. -/
theorem netDrain_rescaled_ne_mul_of_xi_one {T a b μ : ℝ} (hT : T ≠ 0) (hT1 : T ≠ 1)
    (haμ : a + μ ≠ 0) (hab : a * b ≠ 0) (β lam χ : ℝ) :
    netDrain (β * T) (lam * T) (χ * T) (a * T) b (μ * T) ≠ T * netDrain β lam χ a b μ := by
  intro heq
  have hdiff := netDrain_rescaled_sub_mul hT haμ β lam χ b
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (sub_ne_zero.mpr hT1.symm) (div_ne_zero hab haμ) hdiff.symm

/-- Concrete parameter witness inside the admissible parameter box ($a = 1$, $b = 1$, $\mu = 0$,
$\beta = 0$, $\lambda = 1/5$, $\chi = 0$, $T = 2$) refuting $\tilde\Lambda = T\Lambda$ and showing
non-invariance of the fixed-$\xi = 1$ stability proxy. -/
theorem netDrain_rescaled_admissible_counterexample :
    netDrain (0 * 2) ((1 / 5 : ℝ) * 2) (0 * 2) (1 * 2) 1 (0 * 2) ≠
      2 * netDrain 0 (1 / 5) 0 1 1 0 ∧
    (1 * 1 + fSatDeriv (1 / 2) 1 0 < netDrain 0 (1 / 5) 0 1 1 0) ∧
    ¬ ((1 * 2) * 1 + fSatDeriv ((1 / 2) * 2 * 1) (1 * 1 ^ 2) 0 <
        netDrain (0 * 2) ((1 / 5 : ℝ) * 2) (0 * 2) (1 * 2) 1 (0 * 2)) := by
  rw [netDrain_eq, netDrain_eq, fSatDeriv_zero, fSatDeriv_zero]; norm_num

/-- Exact dimensional rescaling of the general $v$-drift retaining explicit inverse-time recovery
coupling $\tilde\xi = \xi T$, for $T \ne 0$ and $V \ne 0$. -/
theorem nosVDriftGen_rescale {T V : ℝ} (hT : T ≠ 0) (hV : V ≠ 0)
    (α κ β γ ξ lam χ vRestTilde ITilde vTilde uTilde : ℝ) :
    (T / V) * nosVDriftGen α κ β γ ξ lam χ (V * vRestTilde) ((V / T) * ITilde)
        (V * vTilde) (V * uTilde) =
      nosVDriftGen (α * T * V) (κ * V ^ 2) (β * T) (γ * T / V) (ξ * T) (lam * T) (χ * T)
        vRestTilde ITilde vTilde uTilde := by
  rw [nosVDriftGen_eq, nosVDriftGen_eq, ← fSat_rescale hV α κ T vTilde]; field_simp

/-- Exact trajectory-level equivalence of the two-state NOS ODEs under the dimensional
transformation $v(s) = V \tilde v(s / T)$, $u(s) = V \tilde u(s / T)$ evaluated at
$t = T \tilde t$ ($T \ne 0$, $V \ne 0$) with $\tilde\xi = \xi T$. -/
theorem nosTrajectory_rescale_iff {T V : ℝ} (hT : T ≠ 0) (hV : V ≠ 0)
    {vTilde uTilde : ℝ → ℝ}
    (α κ β γ ξ lam χ a b μ vRestTilde ITilde tTilde : ℝ) :
    (HasDerivAt (fun s ↦ V * vTilde (s / T))
        (nosVDriftGen α κ β γ ξ lam χ (V * vRestTilde) ((V / T) * ITilde)
          (V * vTilde tTilde) (V * uTilde tTilde)) (T * tTilde) ∧
      HasDerivAt (fun s ↦ V * uTilde (s / T))
        (nosUDrift a b μ (V * vTilde tTilde) (V * uTilde tTilde)) (T * tTilde)) ↔
    (HasDerivAt vTilde
        (nosVDriftGen (α * T * V) (κ * V ^ 2) (β * T) (γ * T / V) (ξ * T) (lam * T) (χ * T)
          vRestTilde ITilde (vTilde tTilde) (uTilde tTilde)) tTilde ∧
      HasDerivAt uTilde
        (nosUDrift (a * T) b (μ * T) (vTilde tTilde) (uTilde tTilde)) tTilde) := by
  rw [hasDerivAt_rescale_at_mul_iff hT hV, hasDerivAt_rescale_at_mul_iff hT hV,
    nosVDriftGen_rescale hT hV, nosUDrift_rescale hV]

/-- Repaired exact dimensional scaling of the net drain $\Lambda_\xi$ with $\tilde\xi = \xi T$:
$\tilde\Lambda_{\tilde\xi} = T \Lambda_\xi$ for $T \ne 0$ and $a + \mu \ne 0$. -/
theorem netDrainGen_rescale {T a μ : ℝ} (hT : T ≠ 0) (haμ : a + μ ≠ 0) (ξ β lam χ b : ℝ) :
    netDrainGen (ξ * T) (β * T) (lam * T) (χ * T) (a * T) b (μ * T) =
      T * netDrainGen ξ β lam χ a b μ := by
  rw [netDrainGen_eq, netDrainGen_eq]
  have hden : a * T + μ * T = (a + μ) * T := by ring
  rw [hden]; field_simp

/-- Exact dimensional invariance of the small-signal network stability threshold proxy
$g \rho(W) + f'_{\mathrm{sat}}(v^*) < \Lambda_\xi$ under $\tilde\xi = \xi T$ and $\tilde g = g T$
for $T > 0$ and $a + \mu \ne 0$. -/
theorem threshold_proxy_rescale_iff {T a μ : ℝ} (hT : 0 < T) (haμ : a + μ ≠ 0)
    (α κ ξ β lam χ b g ρW V vTilde : ℝ) :
    (g * T) * ρW + fSatDeriv (α * T * V) (κ * V ^ 2) vTilde <
        netDrainGen (ξ * T) (β * T) (lam * T) (χ * T) (a * T) b (μ * T) ↔
      g * ρW + fSatDeriv α κ (V * vTilde) < netDrainGen ξ β lam χ a b μ := by
  rw [← fSatDeriv_rescale α κ T V vTilde, netDrainGen_rescale hT.ne' haμ]
  have hmul : (g * T) * ρW + T * fSatDeriv α κ (V * vTilde) =
      T * (g * ρW + fSatDeriv α κ (V * vTilde)) := by ring
  rw [hmul, mul_lt_mul_iff_right₀ hT]

/-- Dimensionless rescaling of the effective constant drive:
$\mathrm{nosConstDrive}(\gamma T / V, \chi T, v_{\mathrm{rest}} / V, (T / V) I^*) =
\frac{T}{V}\,\mathrm{nosConstDrive}(\gamma, \chi, v_{\mathrm{rest}}, I^*)$ for $V \ne 0$. -/
theorem nosConstDrive_rescale {V : ℝ} (hV : V ≠ 0) (γ χ vRest IStar T : ℝ) :
    nosConstDrive (γ * T / V) (χ * T) (vRest / V) ((T / V) * IStar) =
      (T / V) * nosConstDrive γ χ vRest IStar := by
  rw [nosConstDrive_eq, nosConstDrive_eq]
  field_simp

/-- Dimensionless rescaling of the scalar subthreshold equilibrium map:
$\mathrm{nosEqMap}(\alpha T V, \kappa V^2, T L, (T / V) C, \tilde v) =
\frac{T}{V}\,\mathrm{nosEqMap}(\alpha, \kappa, L, C, V \tilde v)$ for $V \ne 0$. -/
theorem nosEqMap_rescale {V : ℝ} (hV : V ≠ 0) (α κ L C T vTilde : ℝ) :
    nosEqMap (α * T * V) (κ * V ^ 2) (T * L) ((T / V) * C) vTilde =
      (T / V) * nosEqMap α κ L C (V * vTilde) := by
  rw [nosEqMap_eq, nosEqMap_eq, ← fSat_rescale hV α κ T vTilde]
  field_simp

/-- Dimensionless rescaling of the quadratic small-signal operational margin
($v_{\mathrm{rest}} = 0$):
$\mathrm{opMargin}(\alpha T V, T L, \gamma T / V, (T / V) I_{\max}) =
\frac{T}{V}\,\mathrm{opMargin}(\alpha, L, \gamma, I_{\max})$ for $T \ne 0$ and $V \ne 0$. -/
theorem opMargin_rescale {T V : ℝ} (hT : T ≠ 0) (hV : V ≠ 0) (α L γ IMax : ℝ) :
    opMargin (α * T * V) (T * L) (γ * T / V) ((T / V) * IMax) =
      (T / V) * opMargin α L γ IMax := by
  rw [opMargin_eq, opMargin_eq]
  have hquad : (T * L) ^ 2 / (4 * (α * T * V)) = (T / V) * (L ^ 2 / (4 * α)) := by
    rw [show (T * L) ^ 2 / (4 * (α * T * V)) = (T ^ 2 / (T * V)) * (L ^ 2 / (4 * α)) by ring,
      show T ^ 2 / (T * V) = T / V by field_simp]
  rw [hquad]
  field_simp

/-- Dimensionless rescaling of the general quadratic small-signal operational margin:
$\mathrm{opMarginRest}(\alpha T V, T L, \gamma T / V, \chi T, v_{\mathrm{rest}} / V,
(T / V) I_{\max}) = \frac{T}{V}\,\mathrm{opMarginRest}(\alpha, L, \gamma, \chi,
v_{\mathrm{rest}}, I_{\max})$ for $T \ne 0$ and $V \ne 0$. -/
theorem opMarginRest_rescale {T V : ℝ} (hT : T ≠ 0) (hV : V ≠ 0)
    (α L γ χ vRest IMax : ℝ) :
    opMarginRest (α * T * V) (T * L) (γ * T / V) (χ * T) (vRest / V) ((T / V) * IMax) =
      (T / V) * opMarginRest α L γ χ vRest IMax := by
  rw [opMarginRest_eq, opMarginRest_eq]
  have hquad : (T * L) ^ 2 / (4 * (α * T * V)) = (T / V) * (L ^ 2 / (4 * α)) := by
    rw [show (T * L) ^ 2 / (4 * (α * T * V)) = (T ^ 2 / (T * V)) * (L ^ 2 / (4 * α)) by ring,
      show T ^ 2 / (T * V) = T / V by field_simp]
  rw [hquad]
  field_simp

/-! ### Differentiable resets, surrogate gradient homotopy, and BPTT window -/

/-- Smoothness $C^\infty$ of the event-triggered exponential soft reset map in $v$. -/
theorem contDiff_softExpResetV (c rReset dt : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (softExpResetV c rReset dt) := by
  rw [funext (softExpResetV_eq c rReset dt)]; fun_prop

/-- Exact Jacobian derivative $\frac{\partial v^+}{\partial v} = e^{-r_{\mathrm{reset}} \Delta t}$
of the exponential soft reset map. -/
theorem hasDerivAt_softExpResetV (c rReset dt v : ℝ) :
    HasDerivAt (softExpResetV c rReset dt) (Real.exp (-rReset * dt)) v := by
  rw [funext (softExpResetV_eq c rReset dt)]
  have hsub : HasDerivAt (fun x : ℝ ↦ x - c) 1 v := by simpa using (hasDerivAt_id v).sub_const c
  exact ((hsub.mul_const (Real.exp (-rReset * dt))).const_add c).congr_deriv (by ring)

/-- Zero-step identity $v^+ = v$ at $\Delta t = 0$ for the exponential soft reset. -/
@[simp]
theorem softExpResetV_dt_zero (c rReset v : ℝ) : softExpResetV c rReset 0 v = v := by
  rw [softExpResetV_eq]; simp

/-- Exact distance contraction $|v^+ - c| = e^{-r_{\mathrm{reset}} \Delta t} |v - c|$ toward the
post-event baseline $c$. -/
theorem abs_softExpResetV_sub (c rReset dt v : ℝ) :
    |softExpResetV c rReset dt v - c| = Real.exp (-rReset * dt) * |v - c| := by
  rw [softExpResetV_eq, add_sub_cancel_left, mul_comm, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Strict contraction $|v^+ - c| < |v - c|$ toward the baseline $c$ whenever
$r_{\mathrm{reset}} \Delta t > 0$ and $v \ne c$. -/
theorem abs_softExpResetV_sub_lt {c rReset dt v : ℝ} (hr : 0 < rReset * dt) (hv : v ≠ c) :
    |softExpResetV c rReset dt v - c| < |v - c| := by
  rw [abs_softExpResetV_sub]
  exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hv))
    (Real.exp_lt_one_iff.mpr (by linarith))

/-- Interval invariance of the exponential soft reset: if $c, v \in [\mathrm{lo}, \mathrm{hi}]$
and $r_{\mathrm{reset}} \Delta t \ge 0$, then $v^+ \in [\mathrm{lo}, \mathrm{hi}]$. -/
theorem softExpResetV_mem_Icc {lo hi c rReset dt v : ℝ} (hc : c ∈ Set.Icc lo hi)
    (hv : v ∈ Set.Icc lo hi) (hr : 0 ≤ rReset * dt) :
    softExpResetV c rReset dt v ∈ Set.Icc lo hi := by
  rw [softExpResetV_eq]
  have hexp_pos : 0 < Real.exp (-rReset * dt) := Real.exp_pos _
  have hexp_le : Real.exp (-rReset * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨?_, ?_⟩ <;> nlinarith [hc.1, hc.2, hv.1, hv.2]

/-- Hard-reset limit $\lim_{r_{\mathrm{reset}} \to +\infty} v^+ = c$ for $\Delta t > 0$. -/
theorem tendsto_softExpResetV_atTop {dt : ℝ} (hdt : 0 < dt) (c v : ℝ) :
    Tendsto (fun rReset ↦ softExpResetV c rReset dt v) atTop (𝓝 c) := by
  have hfun : (fun rReset ↦ softExpResetV c rReset dt v) =
      fun rReset ↦ c + (v - c) * Real.exp (-(rReset * dt)) := by
    ext rReset; rw [softExpResetV_eq, neg_mul]
  rw [hfun]
  have hlin : Tendsto (fun rReset : ℝ ↦ -(rReset * dt)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const hdt tendsto_id)
  simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul (v - c)).const_add c

/-- Interval invariance of the discrete-time gated soft reset for $s \in [0, 1]$,
$c, \tilde v \in [\mathrm{lo}, \mathrm{hi}]$, and $r_{\mathrm{reset}} \Delta t \ge 0$. -/
theorem discreteSoftResetV_mem_Icc {lo hi c rReset dt s vTilde : ℝ}
    (hs : s ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc lo hi) (hv : vTilde ∈ Set.Icc lo hi)
    (hr : 0 ≤ rReset * dt) :
    discreteSoftResetV c rReset dt s vTilde ∈ Set.Icc lo hi := by
  have hw := softExpResetV_mem_Icc hc hv hr
  rw [discreteSoftResetV_eq]
  refine ⟨?_, ?_⟩ <;> nlinarith [hs.1, hs.2, hv.1, hv.2, hw.1, hw.2]

/-- Strict $(0, 1)$ range bounds for the logistic sigmoid $\sigma_{\kappa_\sigma}(x)$ via
`Real.sigmoid`. -/
theorem logisticSigmoid_mem_Ioo (κσ x : ℝ) : logisticSigmoid κσ x ∈ Set.Ioo 0 1 := by
  rw [logisticSigmoid_eq_sigmoid]
  exact ⟨Real.sigmoid_pos (κσ * x), Real.sigmoid_lt_one (κσ * x)⟩

/-- Midpoint value $\sigma_{\kappa_\sigma}(0) = 1 / 2$ of the logistic sigmoid. -/
@[simp]
theorem logisticSigmoid_zero (κσ : ℝ) : logisticSigmoid κσ 0 = 1 / 2 := by
  rw [logisticSigmoid_eq_sigmoid, mul_zero, Real.sigmoid_zero, one_div]

/-- Smoothness $C^\infty$ of the logistic sigmoid $\sigma_{\kappa_\sigma}$ via
`contDiff_sigmoid`. -/
theorem contDiff_logisticSigmoid (κσ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (logisticSigmoid κσ) := by
  have hfun : logisticSigmoid κσ = Real.sigmoid ∘ fun x : ℝ ↦ κσ * x :=
    funext fun x ↦ logisticSigmoid_eq_sigmoid κσ x
  rw [hfun]
  exact (contDiff_sigmoid.of_le le_top).comp (by fun_prop)

/-- Reflection symmetry $\sigma_{\kappa_\sigma}(-x) = 1 - \sigma_{\kappa_\sigma}(x)$ via
`Real.sigmoid_neg`. -/
theorem logisticSigmoid_neg (κσ x : ℝ) :
    logisticSigmoid κσ (-x) = 1 - logisticSigmoid κσ x := by
  rw [logisticSigmoid_eq_sigmoid, logisticSigmoid_eq_sigmoid, mul_neg, Real.sigmoid_neg]

/-- Strict monotonicity of the logistic sigmoid $\sigma_{\kappa_\sigma}$ for $\kappa_\sigma > 0$
via `Real.sigmoid_strictMono`. -/
theorem strictMono_logisticSigmoid {κσ : ℝ} (hκ : 0 < κσ) :
    StrictMono (logisticSigmoid κσ) := fun _ _ hxy ↦ by
  rw [logisticSigmoid_eq_sigmoid, logisticSigmoid_eq_sigmoid]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hxy hκ)

private theorem tendsto_logisticSigmoid_atTop_of_neg {x : ℝ} (hx : x < 0) :
    Tendsto (fun κσ ↦ logisticSigmoid κσ x) atTop (𝓝 0) := by
  have hfun : (fun κσ ↦ logisticSigmoid κσ x) = Real.sigmoid ∘ fun κσ : ℝ ↦ -(κσ * (-x)) := by
    ext κσ; rw [Function.comp_apply, logisticSigmoid_eq_sigmoid]; ring_nf
  rw [hfun]
  have hlin : Tendsto (fun κσ : ℝ ↦ -(κσ * (-x))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (neg_pos.mpr hx) tendsto_id)
  exact Real.tendsto_sigmoid_atBot.comp hlin

private theorem tendsto_logisticSigmoid_atTop_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun κσ ↦ logisticSigmoid κσ x) atTop (𝓝 1) := by
  have hfun : (fun κσ ↦ logisticSigmoid κσ x) = Real.sigmoid ∘ fun κσ : ℝ ↦ κσ * x :=
    funext fun κσ ↦ logisticSigmoid_eq_sigmoid κσ x
  rw [hfun]
  exact Real.tendsto_sigmoid_atTop.comp (Tendsto.atTop_mul_const hx tendsto_id)

/-- Subthreshold sharpness-homotopy limit: for $v < v_{\mathrm{th}}$, the continuous pullback
vanishes as $\kappa_\sigma \to +\infty$. -/
theorem tendsto_contPullback_atTop_of_lt {v vTh : ℝ} (hv : v < vTh) (rReset c : ℝ) :
    Tendsto (fun κσ ↦ contPullback rReset κσ vTh c v) atTop (𝓝 0) := by
  have hfun : (fun κσ ↦ contPullback rReset κσ vTh c v) =
      fun κσ ↦ -rReset * logisticSigmoid κσ (v - vTh) * (v - c) :=
    funext fun κσ ↦ contPullback_eq rReset κσ vTh c v
  rw [hfun]
  simpa using ((tendsto_logisticSigmoid_atTop_of_neg (sub_neg.mpr hv)).const_mul
    (-rReset)).mul_const (v - c)

/-- Suprathreshold sharpness-homotopy limit: for $v > v_{\mathrm{th}}$, the continuous pullback
converges to $-r_{\mathrm{reset}}(v - c)$ as $\kappa_\sigma \to +\infty$. -/
theorem tendsto_contPullback_atTop_of_gt {v vTh : ℝ} (hv : vTh < v) (rReset c : ℝ) :
    Tendsto (fun κσ ↦ contPullback rReset κσ vTh c v) atTop (𝓝 (-rReset * (v - c))) := by
  have hfun : (fun κσ ↦ contPullback rReset κσ vTh c v) =
      fun κσ ↦ -rReset * logisticSigmoid κσ (v - vTh) * (v - c) :=
    funext fun κσ ↦ contPullback_eq rReset κσ vTh c v
  rw [hfun]
  simpa using ((tendsto_logisticSigmoid_atTop_of_pos (sub_pos.mpr hv)).const_mul
    (-rReset)).mul_const (v - c)

/-- Positivity and unit upper bound $0 < \widehat{\sigma}'(x) \le 1$ of the fast-sigmoid surrogate
derivative for $\alpha_{\mathrm{sg}} \ge 0$. -/
theorem fastSigmoidDeriv_mem_Ioc {αsg : ℝ} (hα : 0 ≤ αsg) (x : ℝ) :
    fastSigmoidDeriv αsg x ∈ Set.Ioc 0 1 := by
  rw [fastSigmoidDeriv_eq]
  have hbase : 1 ≤ 1 + αsg * |x| := by nlinarith [mul_nonneg hα (abs_nonneg x)]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

/-- Strict antitonicity of the fast-sigmoid surrogate derivative on $[0, +\infty)$ for
$\alpha_{\mathrm{sg}} > 0$. -/
theorem strictAntiOn_fastSigmoidDeriv {αsg : ℝ} (hα : 0 < αsg) :
    StrictAntiOn (fastSigmoidDeriv αsg) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [fastSigmoidDeriv_eq, fastSigmoidDeriv_eq, abs_of_nonneg hx0, abs_of_nonneg hy0]
  have hpos : 0 < 1 + αsg * x := by positivity
  have hlt : 1 + αsg * x < 1 + αsg * y := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Continuity of the sharpness homotopy schedule $\kappa_\sigma(t)$. -/
theorem continuous_homotopySharpness (κ0 κFinal Th : ℝ) :
    Continuous (homotopySharpness κ0 κFinal Th) := by
  rw [funext (homotopySharpness_eq κ0 κFinal Th)]
  exact continuous_const.add (continuous_const.mul (continuous_const.min
    (continuous_id.div_const Th)))

/-- Initial value $\kappa_\sigma(0) = \kappa_{\sigma,0}$ of the sharpness homotopy schedule. -/
@[simp]
theorem homotopySharpness_zero (κ0 κFinal Th : ℝ) :
    homotopySharpness κ0 κFinal Th 0 = κ0 := by
  rw [homotopySharpness_eq, zero_div, min_eq_right zero_le_one, mul_zero, add_zero]

/-- Saturated plateau value $\kappa_\sigma(t) = \kappa_{\sigma,\mathrm{final}}$ for $T_h > 0$ and
$t \ge T_h$. -/
theorem homotopySharpness_of_ge {Th t : ℝ} (hTh : 0 < Th) (ht : Th ≤ t) (κ0 κFinal : ℝ) :
    homotopySharpness κ0 κFinal Th t = κFinal := by
  rw [homotopySharpness_eq, min_eq_left ((one_le_div hTh).mpr ht)]; ring

/-- Global monotonicity of the sharpness homotopy schedule when
$\kappa_{\sigma,0} \le \kappa_{\sigma,\mathrm{final}}$ and $T_h > 0$. -/
theorem monotone_homotopySharpness {κ0 κFinal Th : ℝ} (hκ : κ0 ≤ κFinal) (hTh : 0 < Th) :
    Monotone (homotopySharpness κ0 κFinal Th) := by
  intro x y hxy
  rw [homotopySharpness_eq, homotopySharpness_eq]
  have hmin : min 1 (x / Th) ≤ min 1 (y / Th) :=
    min_le_min_left 1 (div_le_div_of_nonneg_right hxy hTh.le)
  nlinarith

/-- Monotonicity of the sharpness homotopy schedule on $[0, +\infty)$ when
$\kappa_{\sigma,0} \le \kappa_{\sigma,\mathrm{final}}$ and $T_h > 0$. -/
theorem monotoneOn_homotopySharpness_Ici {κ0 κFinal Th : ℝ} (hκ : κ0 ≤ κFinal) (hTh : 0 < Th) :
    MonotoneOn (homotopySharpness κ0 κFinal Th) (Set.Ici 0) :=
  (monotone_homotopySharpness hκ hTh).monotoneOn (Set.Ici 0)

private theorem bptt_window_exp_le_iff {a μ : ℝ} (haμ : 0 < a + μ) (cStar tBptt : ℝ) :
    Real.exp (-(a + μ) * tBptt) ≤ Real.exp (-cStar) ↔ cStar / (a + μ) ≤ tBptt := by
  rw [Real.exp_le_exp, div_le_iff₀ haμ]
  constructor <;> intro h <;> linarith

/-- Truncated-BPTT recovery window theorem on the homogeneous recovery solution of `nosUDrift`:
for $u_0 > 0$ and $a + \mu > 0$, $u(t) = u_0 e^{-(a + \mu) t}$ solves
$\dot u(t) = \mathrm{nosUDrift}(a, b, \mu, 0, u(t))$ and satisfies residual memory bound
$u(T_{\mathrm{BPTT}}) \le u_0 e^{-c_*}$ iff $T_{\mathrm{BPTT}} \ge \frac{c_*}{a + \mu}$. -/
theorem nosUDrift_zero_bptt_window_iff {a b μ u₀ : ℝ} (hu₀ : 0 < u₀) (haμ : 0 < a + μ)
    (cStar tBptt : ℝ) :
    let u : ℝ → ℝ := fun t ↦ u₀ * Real.exp (-(a + μ) * t)
    (∀ t : ℝ, HasDerivAt u (nosUDrift a b μ 0 (u t)) t) ∧
      (u tBptt ≤ u₀ * Real.exp (-cStar) ↔ cStar / (a + μ) ≤ tBptt) := by
  dsimp only
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ -(a + μ) * s) (-(a + μ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(a + μ))
    refine (hlin.exp.const_mul u₀).congr_deriv ?_
    rw [nosUDrift_linear_eq]; ring
  · rw [mul_le_mul_iff_right₀ hu₀]
    exact bptt_window_exp_le_iff haμ cStar tBptt

/-! ### Per-link queue ODEs, forward invariance, and capacity gates -/

/-- Special-case reduction of the dimensionless leaky-accumulator link-queue drift to the general
per-link queue drift with $\zeta = \tau_q^{-1}$, $\Phi(s) = \tau_q^{-1} \sigma_s(s)$, and
$\Psi \equiv 0$, for $\tau_q \ne 0$. -/
theorem leakyLinkQueueDrift_eq_linkQueueDrift {τq : ℝ} (hτq : τq ≠ 0) (σs : ℝ → ℝ) (s q : ℝ) :
    leakyLinkQueueDrift τq σs s q =
      linkQueueDrift (1 / τq) (fun x ↦ (1 / τq) * σs x) (fun _ ↦ 0) s q := by
  rw [leakyLinkQueueDrift_eq, linkQueueDrift_eq]; field_simp; ring

/-- Quantitative exponential envelope for solutions of the leaky-accumulator link-queue ODE on
$[0, T]$: if $\tau_q > 0$, $T \ge 0$, and $\sigma_s(S(t)) \in [0, 1]$ for all $t \in [0, T]$, then
$e^{-t / \tau_q} q(0) \le q(t) \le 1 - e^{-t / \tau_q}(1 - q(0))$ for all $t \in [0, T]$. -/
theorem leakyLinkQueue_bounds_of_Icc {τq T : ℝ} {q S σs : ℝ → ℝ}
    (hτq : 0 < τq) (hT : 0 ≤ T)
    (hq : ∀ t ∈ Set.Icc 0 T, HasDerivAt q (leakyLinkQueueDrift τq σs (S t) (q t)) t)
    (hσ : ∀ t ∈ Set.Icc 0 T, σs (S t) ∈ Set.Icc 0 1) :
    ∀ t ∈ Set.Icc 0 T,
      Real.exp (-t / τq) * q 0 ≤ q t ∧ q t ≤ 1 - Real.exp (-t / τq) * (1 - q 0) := by
  have hτq_ne : τq ≠ 0 := hτq.ne'
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  set f₁ : ℝ → ℝ := fun t ↦ Real.exp (t / τq) * q t
  set f₂ : ℝ → ℝ := fun t ↦ Real.exp (t / τq) * (1 - q t)
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (s / τq))
      (Real.exp (t / τq) * (1 / τq)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / τq) (1 / τq) t := by
      simpa [one_div] using (hasDerivAt_id t).div_const τq
    exact hlin.exp
  have hf₁_d : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt f₁ (Real.exp (t / τq) * σs (S t) / τq) t := fun t ht ↦ by
    refine ((hexp_d t).mul (hq t ht)).congr_deriv ?_
    rw [leakyLinkQueueDrift_eq]; field_simp; ring
  have hf₂_d : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt f₂ (Real.exp (t / τq) * (1 - σs (S t)) / τq) t := fun t ht ↦ by
    have h1q : HasDerivAt (fun s ↦ 1 - q s) (-leakyLinkQueueDrift τq σs (S t) (q t)) t := by
      simpa using (hq t ht).const_sub 1
    refine ((hexp_d t).mul h1q).congr_deriv ?_
    rw [leakyLinkQueueDrift_eq]; field_simp; ring
  have hf₁_mono : MonotoneOn f₁ (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hf₁_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf₁_d t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hσ_t := (hσ t (interior_subset ht)).1
    positivity
  have hf₂_mono : MonotoneOn f₂ (Set.Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hf₂_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf₂_d t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have hσ_t : 0 ≤ 1 - σs (S t) := sub_nonneg.mpr (hσ t (interior_subset ht)).2
    positivity
  intro t ht
  have hm₁ : f₁ 0 ≤ f₁ t := hf₁_mono h0_mem ht ht.1
  have hm₂ : f₂ 0 ≤ f₂ t := hf₂_mono h0_mem ht ht.1
  dsimp [f₁, f₂] at hm₁ hm₂
  rw [zero_div, Real.exp_zero, one_mul] at hm₁ hm₂
  have hexp_cancel : Real.exp (-t / τq) * Real.exp (t / τq) = 1 := by
    rw [← Real.exp_add]
    have hz : -t / τq + t / τq = 0 := by ring
    rw [hz, Real.exp_zero]
  have hexp_neg_pos : 0 < Real.exp (-t / τq) := Real.exp_pos _
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hm₁ hexp_neg_pos.le
    rwa [← mul_assoc, hexp_cancel, one_mul] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hm₂ hexp_neg_pos.le
    rw [← mul_assoc, hexp_cancel, one_mul] at hmul; linarith

/-- Forward invariance of the unit occupancy interval $[0, 1]$ under the leaky-accumulator
per-link queue ODE: if $\tau_q > 0$, $T \ge 0$, $q(0) \in [0, 1]$, and $\sigma_s(S(t)) \in [0, 1]$
on $[0, T]$, then $q(t) \in [0, 1]$ for all $t \in [0, T]$. -/
theorem leakyLinkQueue_mem_Icc_of_Icc {τq T : ℝ} {q S σs : ℝ → ℝ}
    (hτq : 0 < τq) (hT : 0 ≤ T)
    (hq : ∀ t ∈ Set.Icc 0 T, HasDerivAt q (leakyLinkQueueDrift τq σs (S t) (q t)) t)
    (hq0 : q 0 ∈ Set.Icc 0 1)
    (hσ : ∀ t ∈ Set.Icc 0 T, σs (S t) ∈ Set.Icc 0 1) :
    ∀ t ∈ Set.Icc 0 T, q t ∈ Set.Icc 0 1 := by
  intro t ht
  obtain ⟨hlo, hhi⟩ := leakyLinkQueue_bounds_of_Icc hτq hT hq hσ t ht
  have hexp_pos : 0 < Real.exp (-t / τq) := Real.exp_pos _
  have h1q0 : 0 ≤ 1 - q 0 := sub_nonneg.mpr hq0.2
  exact ⟨le_trans (mul_nonneg hexp_pos.le hq0.1) hlo, by linarith [mul_nonneg hexp_pos.le h1q0]⟩

/-- Empty-queue value $g(0) = 1$ of the power capacity-fade gate $(1 - x)^p$. -/
@[simp]
theorem capacityFadeGate_zero (p : ℝ) : capacityFadeGate p 0 = 1 := by
  rw [capacityFadeGate_eq, sub_zero, Real.one_rpow]

/-- Full-queue value $g(1) = 0$ of the power capacity-fade gate $(1 - x)^p$ for $p > 0$. -/
theorem capacityFadeGate_one {p : ℝ} (hp : 0 < p) : capacityFadeGate p 1 = 0 := by
  rw [capacityFadeGate_eq, sub_self, Real.zero_rpow hp.ne']

/-- Unit-interval invariance $g([0, 1]) \subseteq [0, 1]$ of the capacity-fade gate for
$p > 0$. -/
theorem mapsTo_capacityFadeGate_Icc {p : ℝ} (hp : 0 < p) :
    Set.MapsTo (capacityFadeGate p) (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hx ↦ by
  rw [capacityFadeGate_eq]
  exact ⟨Real.rpow_nonneg (by linarith [hx.2]) p,
    Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hp.le⟩

/-- Pointwise $[0, 1]$ range bound of the capacity-fade gate on $[0, 1]$ for $p > 0$. -/
theorem capacityFadeGate_mem_Icc {p x : ℝ} (hp : 0 < p) (hx : x ∈ Set.Icc 0 1) :
    capacityFadeGate p x ∈ Set.Icc 0 1 :=
  mapsTo_capacityFadeGate_Icc hp hx

/-- Strict antitonicity of the capacity-fade gate $(1 - x)^p$ on $[0, 1]$ for $p > 0$. -/
theorem strictAntiOn_capacityFadeGate {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (capacityFadeGate p) (Set.Icc 0 1) := fun _ hx _ hy _ ↦ by
  rw [capacityFadeGate_eq, capacityFadeGate_eq]
  exact Real.rpow_lt_rpow (by linarith [hy.2]) (by linarith [hx.1]) hp

/-- Algebraic equivalence between the per-link logistic gate and the reflected logistic sigmoid
$\sigma_k(\theta - x)$. -/
theorem linkLogisticGate_eq_logisticSigmoid (k θ x : ℝ) :
    linkLogisticGate k θ x = logisticSigmoid k (θ - x) := by
  rw [linkLogisticGate_eq_sigmoid, logisticSigmoid_eq_sigmoid]

/-- Strict $(0, 1)$ range bounds for the per-link logistic gate on $\mathbb{R}$. -/
theorem linkLogisticGate_mem_Ioo (k θ x : ℝ) : linkLogisticGate k θ x ∈ Set.Ioo 0 1 := by
  rw [linkLogisticGate_eq_logisticSigmoid]
  exact logisticSigmoid_mem_Ioo k (θ - x)

/-- Unit-interval mapping $g(\mathbb{R}) \subseteq [0, 1]$ of the per-link logistic gate. -/
theorem linkLogisticGate_mem_Icc (k θ x : ℝ) : linkLogisticGate k θ x ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (linkLogisticGate_mem_Ioo k θ x)

/-- Threshold midpoint value $g(\theta) = 1 / 2$ of the per-link logistic gate. -/
@[simp]
theorem linkLogisticGate_self (k θ : ℝ) : linkLogisticGate k θ θ = 1 / 2 := by
  rw [linkLogisticGate_eq_logisticSigmoid, sub_self, logisticSigmoid_zero]

/-- Smoothness $C^\infty$ of the per-link logistic gate. -/
theorem contDiff_linkLogisticGate (k θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (linkLogisticGate k θ) := by
  rw [funext (linkLogisticGate_eq_logisticSigmoid k θ)]
  exact (contDiff_logisticSigmoid k).comp (by fun_prop)

/-- Strict antitonicity of the per-link logistic gate on $\mathbb{R}$ for $k > 0$. -/
theorem strictAnti_linkLogisticGate {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    StrictAnti (linkLogisticGate k θ) := fun _ _ hxy ↦ by
  rw [linkLogisticGate_eq_logisticSigmoid, linkLogisticGate_eq_logisticSigmoid]
  exact strictMono_logisticSigmoid hk (by linarith)

/-- Entrywise magnitude attenuation $|W^{\mathrm{eff}}_{ij}| \le |W_{ij}|$ for any per-link gate
taking values in $[0, 1]$. -/
theorem abs_effWeight_le {ι : Type*} (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) (i j : ι)
    (hg : gate i j ∈ Set.Icc 0 1) :
    |effWeight W gate i j| ≤ |W i j| := by
  rw [effWeight_apply, abs_mul, abs_of_nonneg hg.1]
  exact mul_le_of_le_one_right (abs_nonneg (W i j)) hg.2

/-! ### Delayed graph-input rescaling and slow adaptation parameter bounds -/

/-- Dimensionless rescaling of the continuous-time graph-local delayed input
$\tilde I_i(\tilde t) = \frac{T}{V} I_i(T \tilde t)$ with $\tilde\tau_{ij} = \tau_{ij} / T$
for $T > 0$ (Equation (112)). -/
theorem nosGraphDelayedInput_rescale {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T) (V : ℝ)
    (W : Matrix ι ι ℝ) (g : ℝ → ℝ) (q : ι → ι → ℝ → ℝ) (S : ι → ℝ → ℝ)
    (τ : ι → ι → ℝ) (η : ι → ℝ → ℝ) (i : ι) (tTilde : ℝ) :
    nosGraphDelayedInput W g (fun r c s ↦ q r c (T * s))
        (fun j s ↦ (T / V) * S j (T * s)) (fun r c ↦ τ r c / T)
        (fun r s ↦ (T / V) * η r (T * s)) i tTilde =
      (T / V) * nosGraphDelayedInput W g q S τ η i (T * tTilde) := by
  rw [nosGraphDelayedInput_eq, nosGraphDelayedInput_eq, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdel : T * (tTilde - τ i j / T) = T * tTilde - τ i j := by
    rw [← delayedTime_rescale hT.ne', mul_div_cancel₀ _ hT.ne']
  rw [hdel]
  ring

/-- False-alarm threshold excursion bound $|v_{\mathrm{th}}(t) - v_{\mathrm{th,base}}| \le \sigma B$
when $\sigma \ge 0$ and $|\xi(t)| \le B$ (Equation (15)). -/
theorem abs_adaptThreshold_sub_le {vThBase σ ξ B : ℝ} (hσ : 0 ≤ σ) (hξ : |ξ| ≤ B) :
    |adaptThreshold vThBase σ ξ - vThBase| ≤ σ * B := by
  rw [adaptThreshold_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left hξ hσ

/-- Conservative recovery adaptation: for $\kappa_{\mathrm{adapt}}, \overline{S}_i, b, \mu \ge 0$
and $a_0 + \mu > 0$, the adapted recovery rate satisfies $a(t) \ge a_0$ and increases the net
drain $\Lambda(a(t)) \ge \Lambda(a_0)$ (Equation (15)). -/
theorem adaptRecoveryRate_ge_and_netDrain_le {β lam χ a₀ κAdapt sBar b μ : ℝ}
    (hκ : 0 ≤ κAdapt) (hs : 0 ≤ sBar) (ha₀μ : 0 < a₀ + μ) (hb : 0 ≤ b) (hμ : 0 ≤ μ) :
    a₀ ≤ adaptRecoveryRate a₀ κAdapt sBar ∧
      netDrain β lam χ a₀ b μ ≤ netDrain β lam χ (adaptRecoveryRate a₀ κAdapt sBar) b μ := by
  set a₁ : ℝ := adaptRecoveryRate a₀ κAdapt sBar
  have ha₁ : a₁ = a₀ + κAdapt * sBar := adaptRecoveryRate_eq a₀ κAdapt sBar
  have ha : a₀ ≤ a₁ := by
    rw [ha₁]
    exact le_add_of_nonneg_right (mul_nonneg hκ hs)
  refine ⟨ha, ?_⟩
  have ha₁μ : 0 < a₁ + μ := by linarith
  rw [netDrain_eq, netDrain_eq]
  have hdiff : 0 ≤ a₁ * b * (a₀ + μ) - a₀ * b * (a₁ + μ) := by
    have hid : a₁ * b * (a₀ + μ) - a₀ * b * (a₁ + μ) = (a₁ - a₀) * b * μ := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) hb) hμ
  have hdiv : a₀ * b / (a₀ + μ) ≤ a₁ * b / (a₁ + μ) :=
    (div_le_div_iff₀ ha₀μ ha₁μ).mpr (by linarith)
  linarith

end Papers.arxiv_2509_23516

end
