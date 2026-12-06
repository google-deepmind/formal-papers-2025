module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04045.VMFRenyi
public import PaperLib.InformationTheory.DifferentialPrivacy.AdvancedComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveAdvancedComposition

import Papers.arxiv_2502_04045.AdaptiveKOV
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Privacy Accounting: RDP-to-DP Conversion, VMF Convexity, and First Approach

Formalization of Proposition 4 (Eq. (8)) and Section 3.1.1 (First Approach)
of `arXiv:2502.04045v1` under standard Lean axioms (Section 3.1.2, Second Approach, is formalized
in `Papers.arxiv_2502_04045.SecondApproach`), built directly on
`PaperLib.InformationTheory.DifferentialPrivacy.Renyi`, `AdvancedComposition`,
`AdaptiveAdvancedComposition`, `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio`, and
`VMFRenyi`:

1. **Proposition 4 (Eq. (8))**: optimal conversion
   from $(\alpha, \tau)$-RDP to $(\varepsilon, \delta)$-DP, infimum over supercritical orders
   $\alpha \in (1, \infty)$, and target-$\delta$ conversion (`rdpDelta`, `rdpEps`).
2. **VMF $\delta_\alpha$ convexity and stationary order $\alpha^*$**: exact derivative of
   $\alpha \mapsto \log \delta_\alpha$ and $\alpha \mapsto \delta_\alpha$ for the von
   Mises--Fisher RDP curve `vmfTau`, strict convexity of both $\log \delta_\alpha$ and
   $\delta_\alpha$ on $(1, \infty)$, stationary-point characterization matching
   $-\varepsilon + 2\kappa I_{\nu+1}((2\alpha^* - 1)\kappa) / I_\nu((2\alpha^* - 1)\kappa)
   + \log(1 - 1/\alpha^*) = 0$, global minimality, and existence/uniqueness of $\alpha^*$ for
   $\kappa > 0$ and $\varepsilon < 2\kappa$.
3. **First Approach (Section 3.1.1)**: Poisson subsampling privacy amplification
   (Balle--Barthe--Gaboardi, 2018), repaired Kairouz--Oh--Viswanath $N$-fold composition (both
   interactive adaptive composition `firstApproach_kovComposition_adaptive` /
   `firstApproach_kovComposition_adaptiveKernel` and its non-adaptive product-measure
   specialization `firstApproach_kovComposition`), end-to-end RDP-to-DP accounting
   (with Poisson subsampling and VMF specializations), and a genuine-carrier counterexample
   refuting the paper's printed KOV formula (missing factor $N\varepsilon_s$).

## Main declarations

- `Papers.arxiv_2502_04045.rdpDelta`, `Papers.arxiv_2502_04045.rdpEps`
- `Papers.arxiv_2502_04045.prop_rdp_to_approxDP`,
  `Papers.arxiv_2502_04045.prop_rdp_to_approxDP_sInf`,
  `Papers.arxiv_2502_04045.prop_rdp_to_approxDP_targetDelta`
- `Papers.arxiv_2502_04045.vmfRdpDelta`,
  `Papers.arxiv_2502_04045.vmfRdpDeltaLogDeriv`
- `Papers.arxiv_2502_04045.hasDerivAt_log_vmfRdpDelta`,
  `Papers.arxiv_2502_04045.hasDerivAt_vmfRdpDelta`,
  `Papers.arxiv_2502_04045.strictConvexOn_log_vmfRdpDelta`,
  `Papers.arxiv_2502_04045.strictConvexOn_vmfRdpDelta`,
  `Papers.arxiv_2502_04045.deriv_vmfRdpDelta_eq_zero_iff`,
  `Papers.arxiv_2502_04045.vmfRdpDelta_lt_of_stationary`,
  `Papers.arxiv_2502_04045.existsUnique_stationary_vmfRdpDelta`
- `Papers.arxiv_2502_04045.subsampledEps`,
  `Papers.arxiv_2502_04045.firstApproach_poissonSubsampling`,
  `Papers.arxiv_2502_04045.firstApproach_kovComposition`,
  `Papers.arxiv_2502_04045.firstApproach_kovComposition_adaptiveKernel`,
  `Papers.arxiv_2502_04045.firstApproach_kovComposition_adaptive`,
  `Papers.arxiv_2502_04045.firstApproach_rdp_subsampled_kov`,
  `Papers.arxiv_2502_04045.vmfMechMeasure_isApproxDP_of_stationary`,
  `Papers.arxiv_2502_04045.vmfMechMeasure_firstApproach_subsampled_kov`,
  `Papers.arxiv_2502_04045.paperKovCompositionEps`,
  `Papers.arxiv_2502_04045.counterexample_paperKOV_missing_N_eps`

## Source correspondence

- Proposition 4 / Eq. (8): `rdpDelta`, `rdpEps`,
  `prop_rdp_to_approxDP`, `prop_rdp_to_approxDP_sInf`, `prop_rdp_to_approxDP_targetDelta`.
- Section 3.1.1 (First Approach) and Theorem 2: `strictConvexOn_vmfRdpDelta`,
  `deriv_vmfRdpDelta_eq_zero_iff`, `existsUnique_stationary_vmfRdpDelta`,
  `firstApproach_poissonSubsampling`, `firstApproach_kovComposition`,
  `firstApproach_kovComposition_adaptiveKernel`, `firstApproach_kovComposition_adaptive`,
  `firstApproach_rdp_subsampled_kov`, `vmfMechMeasure_isApproxDP_of_stationary`,
  `vmfMechMeasure_firstApproach_subsampled_kov`, `counterexample_paperKOV_missing_N_eps`.

## Formalization notes

One compiled statement in Section 3.1.1 of `arXiv:2502.04045v1` is mathematically false as
printed and is refuted here by a genuine-carrier counterexample alongside its sharp repair:

1. **KOV $N$-fold composition (Section 3.1.1, Theorem 2)**: the printed formula
   `paperKovCompositionEps` omits the factor $N \varepsilon_s$ multiplying
   $(e^{\varepsilon_s} - 1)/(e^{\varepsilon_s} + 1)$ in both sub-Gaussian branches; refuted on
   $100$-fold Boolean randomized response in `counterexample_paperKOV_missing_N_eps` and repaired
   for both interactive adaptive composition (`firstApproach_kovComposition_adaptive`,
   `firstApproach_kovComposition_adaptiveKernel`) and non-adaptive product composition
   (`firstApproach_kovComposition`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_04045

/-! ### Proposition 4: RDP-to-$(\varepsilon, \delta)$-DP Conversion -/

section RDPToDPConversion

/-- Closed-form conversion $\delta_\alpha(\tau, \varepsilon) =
\frac{e^{(\alpha - 1)(\tau - \varepsilon)}}{\alpha - 1}(1 - 1/\alpha)^\alpha$ from
$(\alpha, \tau)$-RDP to $(\varepsilon, \delta)$-DP (Canonne--Kamath--Steinke, 2022). -/
@[nolint defsWithUnderscore]
noncomputable def rdpDelta (α τ ε : ℝ) : ℝ :=
  InformationTheory.rdpToApproxDPDelta α τ ε

lemma rdpDelta_def :
    rdpDelta = fun α τ ε ↦ InformationTheory.rdpToApproxDPDelta α τ ε := by rfl

@[simp, grind =]
lemma rdpDelta_apply (α τ ε : ℝ) :
    rdpDelta α τ ε = Real.exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α := by
  rw [rdpDelta, InformationTheory.rdpToApproxDPDelta_apply]

/-- Target-$\delta$ privacy budget $\varepsilon(\alpha, \tau, \delta) =
\frac{\alpha}{\alpha - 1}\log(1 - 1/\alpha) + \tau - \frac{1}{\alpha - 1}\log((\alpha - 1)\delta)$
inverting `rdpDelta` at $\delta > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def rdpEps (α τ δ : ℝ) : ℝ :=
  InformationTheory.rdpToApproxDPEps α τ δ

lemma rdpEps_def :
    rdpEps = fun α τ δ ↦ InformationTheory.rdpToApproxDPEps α τ δ := by rfl

@[simp, grind =]
lemma rdpEps_apply (α τ δ : ℝ) :
    rdpEps α τ δ =
      α / (α - 1) * Real.log (1 - 1 / α) + τ - 1 / (α - 1) * Real.log ((α - 1) * δ) := by
  rw [rdpEps, InformationTheory.rdpToApproxDPEps_apply]

/-- Exact algebraic inversion `rdpDelta α τ (rdpEps α τ δ) = δ` for $\alpha > 1$ and $\delta > 0$.
-/
theorem rdpDelta_rdpEps {α : ℝ} (hα : 1 < α) (τ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    rdpDelta α τ (rdpEps α τ δ) = δ :=
  InformationTheory.rdpToApproxDPDelta_rdpToApproxDPEps hα τ hδ

/-- Threshold duality `rdpDelta α τ ε ≤ δ ↔ rdpEps α τ δ ≤ ε` for $\alpha > 1$ and
$\delta > 0$. -/
theorem rdpDelta_le_iff_rdpEps_le {α : ℝ} (hα : 1 < α) (τ ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    rdpDelta α τ ε ≤ δ ↔ rdpEps α τ δ ≤ ε :=
  InformationTheory.rdpToApproxDPDelta_le_iff_rdpToApproxDPEps_le hα τ ε hδ

/-- **Optimal RDP-to-$(\varepsilon, \delta)$-DP conversion** (Canonne--Kamath--Steinke, 2022):
under a symmetric adjacency relation, any $(\alpha, \tau)$-RDP probability mechanism satisfies
$(\varepsilon, \delta_\alpha)$-DP whenever $\varepsilon \ge 0$ and $\delta_\alpha < 1$. -/
theorem prop_rdp_to_approxDP {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {α τ ε : ℝ} (hRDP : isRenyiDP Adj M α τ) (hε : 0 ≤ ε)
    (hδ1 : rdpDelta α τ ε < 1) :
    isApproxDP Adj M ε (rdpDelta α τ ε) := by
  obtain ⟨hα, hτ, hIT⟩ := (isRenyiDP_iff_informationTheory Adj M α τ).1 hRDP
  rw [isApproxDP_iff_isMeasureApproxDP hSymm]
  exact ⟨hε, (InformationTheory.rdpToApproxDPDelta_pos hα τ ε).le, hδ1,
    hIT.isMeasureApproxDP hSymm hα hτ ε⟩

/-- **Infimum RDP-to-$(\varepsilon, \delta)$-DP conversion over supercritical orders**: if a
probability mechanism satisfies $(\alpha, \tau(\alpha))$-RDP for every $\alpha$ in a nonempty set
$A \subseteq (1, \infty)$ under a symmetric adjacency relation, then it satisfies
$(\varepsilon, \inf_{\alpha \in A} \delta_\alpha)$-DP whenever $\varepsilon \ge 0$ and the infimum
is strictly below $1$. -/
theorem prop_rdp_to_approxDP_sInf {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {A : Set ℝ} (hAne : A.Nonempty) {τ : ℝ → ℝ}
    (hRDP : ∀ α ∈ A, isRenyiDP Adj M α (τ α)) {ε : ℝ} (hε : 0 ≤ ε)
    (hδ1 : sInf ((fun α ↦ rdpDelta α (τ α) ε) '' A) < 1) :
    isApproxDP Adj M ε (sInf ((fun α ↦ rdpDelta α (τ α) ε) '' A)) := by
  have hA : ∀ α ∈ A, 1 < α := fun α hα ↦ ((isRenyiDP_iff_informationTheory Adj M α (τ α)).1
    (hRDP α hα)).1
  have hτ : ∀ α ∈ A, 0 ≤ τ α := fun α hα ↦ ((isRenyiDP_iff_informationTheory Adj M α (τ α)).1
    (hRDP α hα)).2.1
  have hIT : ∀ α ∈ A, InformationTheory.IsMeasureRenyiDP Adj M α (τ α) := fun α hα ↦
    ((isRenyiDP_iff_informationTheory Adj M α (τ α)).1 (hRDP α hα)).2.2
  have hδ0 : 0 ≤ sInf ((fun α ↦ rdpDelta α (τ α) ε) '' A) := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨α, hα, rfl⟩
    exact (InformationTheory.rdpToApproxDPDelta_pos (hA α hα) (τ α) ε).le
  rw [isApproxDP_iff_isMeasureApproxDP hSymm]
  exact ⟨hε, hδ0, hδ1,
    InformationTheory.IsMeasureRenyiDP.isMeasureApproxDP_sInf hSymm hAne hA hτ hIT ε⟩

/-- **Target-$\delta$ RDP-to-$(\varepsilon, \delta)$-DP conversion**: given a target
$\delta \in (0, 1)$ and an $(\alpha, \tau)$-RDP probability mechanism under symmetric adjacency,
the mechanism satisfies $(\varepsilon(\alpha, \tau, \delta), \delta)$-DP whenever
$\varepsilon(\alpha, \tau, \delta) \ge 0$. -/
theorem prop_rdp_to_approxDP_targetDelta {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {α τ δ : ℝ} (hRDP : isRenyiDP Adj M α τ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : 0 ≤ rdpEps α τ δ) :
    isApproxDP Adj M (rdpEps α τ δ) δ := by
  have hα : 1 < α := ((isRenyiDP_iff_informationTheory Adj M α τ).1 hRDP).1
  have heq : rdpDelta α τ (rdpEps α τ δ) = δ := rdpDelta_rdpEps hα τ hδ0
  have h := prop_rdp_to_approxDP hSymm hRDP hε (heq.trans_lt hδ1)
  rwa [heq] at h

end RDPToDPConversion

/-! ### VMF $\delta_\alpha$ Convexity and Optimal Order $\alpha^*$ -/

section VMFDeltaConvexity

/-- Privacy curve $\alpha \mapsto \delta_\alpha$ obtained by substituting the VMF Rényi DP curve
`vmfTau p κ α` into `rdpDelta`. -/
@[nolint defsWithUnderscore]
noncomputable def vmfRdpDelta (p : ℕ) (κ ε α : ℝ) : ℝ :=
  rdpDelta α (vmfTau p κ α) ε

lemma vmfRdpDelta_def (p : ℕ) (κ ε : ℝ) :
    vmfRdpDelta p κ ε = fun α ↦ rdpDelta α (vmfTau p κ α) ε := by rfl

@[simp, grind =]
lemma vmfRdpDelta_apply (p : ℕ) (κ ε α : ℝ) :
    vmfRdpDelta p κ ε α = rdpDelta α (vmfTau p κ α) ε := by rfl

/-- Logarithmic derivative of `vmfRdpDelta p κ ε` with respect to $\alpha$:
$-\varepsilon + 2\kappa\,\frac{I_{\nu + 1}((2\alpha - 1)\kappa)}{I_\nu((2\alpha - 1)\kappa)}
+ \log(1 - 1/\alpha)$ where $\nu = p/2 - 1$. -/
@[nolint defsWithUnderscore]
noncomputable def vmfRdpDeltaLogDeriv (p : ℕ) (κ ε α : ℝ) : ℝ :=
  -ε + 2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) + Real.log (1 - 1 / α)

lemma vmfRdpDeltaLogDeriv_def (p : ℕ) (κ ε : ℝ) :
    vmfRdpDeltaLogDeriv p κ ε = fun α ↦
      -ε + 2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) +
        Real.log (1 - 1 / α) := by rfl

@[simp, grind =]
lemma vmfRdpDeltaLogDeriv_apply (p : ℕ) (κ ε α : ℝ) :
    vmfRdpDeltaLogDeriv p κ ε α =
      -ε + 2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) +
        Real.log (1 - 1 / α) := by rfl

private lemma vmfRdpDelta_pos (p : ℕ) (κ ε : ℝ) {α : ℝ} (hα : 1 < α) :
    0 < vmfRdpDelta p κ ε α :=
  InformationTheory.rdpToApproxDPDelta_pos hα _ _

private lemma log_vmfRdpDelta_eq {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ)
    {α : ℝ} (hα : 1 < α) :
    Real.log (vmfRdpDelta p κ ε α) =
      (if κ = 0 then 0
       else Real.log ((((2 * α - 1) * κ) / 2) ^ (-((p : ℝ) / 2 - 1)) *
         Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ)) -
         Real.log ((κ / 2) ^ (-((p : ℝ) / 2 - 1)) * Real.besselI ((p : ℝ) / 2 - 1) κ)) -
      (α - 1) * ε + ((α - 1) * Real.log (α - 1) - α * Real.log α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have h1α : 0 < 1 - 1 / α := sub_pos.2 ((div_lt_one hα0).2 hα)
  have h2α : 0 < 2 * α - 1 := by linarith
  have hlog_rdp : Real.log (vmfRdpDelta p κ ε α) =
      (α - 1) * vmfTau p κ α - (α - 1) * ε +
        ((α - 1) * Real.log (α - 1) - α * Real.log α) := by
    rw [vmfRdpDelta_apply, rdpDelta_apply,
      Real.log_mul (div_pos (Real.exp_pos _) hα1).ne' (Real.rpow_pos_of_pos h1α α).ne',
      Real.log_div (Real.exp_pos _).ne' hα1.ne', Real.log_exp, Real.log_rpow h1α]
    have h1α_eq : 1 - 1 / α = (α - 1) / α := by field_simp [hα0.ne']
    rw [h1α_eq, Real.log_div hα1.ne' hα0.ne']
    ring
  rw [hlog_rdp]
  congr 2
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · simp [vmfTau_apply]
  · have hν : -1 < (p : ℝ) / 2 - 1 := by
      have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hr_pos : 0 < (2 * α - 1) * κ := mul_pos h2α hκ_pos
    have hI_r : 0 < Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) :=
      Real.besselI_pos hν hr_pos
    have hI_k : 0 < Real.besselI ((p : ℝ) / 2 - 1) κ := Real.besselI_pos hν hκ_pos
    have hrpow_r : 0 < (((2 * α - 1) * κ) / 2) ^ (-((p : ℝ) / 2 - 1)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hrpow_k : 0 < (κ / 2) ^ (-((p : ℝ) / 2 - 1)) :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [vmfTau_apply, ite_eq_right_iff.2 fun h ↦ absurd h hκ_pos.ne',
      ite_eq_right_iff.2 fun h ↦ absurd h hκ_pos.ne']
    have hlhs : (α - 1) * (((p : ℝ) / 2 - 1) / (α - 1) * Real.log (1 / (2 * α - 1)) +
        1 / (α - 1) * Real.log (Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
          Real.besselI ((p : ℝ) / 2 - 1) κ)) =
        ((p : ℝ) / 2 - 1) * Real.log (1 / (2 * α - 1)) +
          Real.log (Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) /
            Real.besselI ((p : ℝ) / 2 - 1) κ) := by
      field_simp [hα1.ne']
    rw [hlhs, Real.log_mul hrpow_r.ne' hI_r.ne', Real.log_mul hrpow_k.ne' hI_k.ne',
      Real.log_rpow (by positivity), Real.log_rpow (by positivity),
      Real.log_div hI_r.ne' hI_k.ne',
      show ((2 * α - 1) * κ) / 2 = (2 * α - 1) * (κ / 2) by ring,
      Real.log_mul h2α.ne' (by positivity), one_div, Real.log_inv]
    ring

/-- Exact derivative of $\alpha \mapsto \log \delta_\alpha$ for the VMF mechanism on
$(1, \infty)$: for every $p \ge 2$, $\kappa \ge 0$, $\varepsilon \in \mathbb{R}$, and
$\alpha > 1$, $\frac{d}{d\alpha} \log \delta_\alpha = -\varepsilon + 2\kappa\,
\frac{I_{\nu + 1}((2\alpha - 1)\kappa)}{I_\nu((2\alpha - 1)\kappa)} + \log(1 - 1/\alpha)$. -/
theorem hasDerivAt_log_vmfRdpDelta {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ)
    {α : ℝ} (hα : 1 < α) :
    HasDerivAt (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) (vmfRdpDeltaLogDeriv p κ ε α) α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have h2α : 0 < 2 * α - 1 := by linarith
  have hν : -1 < (p : ℝ) / 2 - 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let g : ℝ → ℝ := fun t ↦
    (if κ = 0 then 0
     else Real.log ((((2 * t - 1) * κ) / 2) ^ (-((p : ℝ) / 2 - 1)) *
       Real.besselI ((p : ℝ) / 2 - 1) ((2 * t - 1) * κ)) -
       Real.log ((κ / 2) ^ (-((p : ℝ) / 2 - 1)) * Real.besselI ((p : ℝ) / 2 - 1) κ)) -
    (t - 1) * ε + ((t - 1) * Real.log (t - 1) - t * Real.log t)
  have heq_nhds : (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) =ᶠ[nhds α] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with t ht
    exact log_vmfRdpDelta_eq hp hκ ε ht
  suffices hg : HasDerivAt g (vmfRdpDeltaLogDeriv p κ ε α) α from
    hg.congr_of_eventuallyEq heq_nhds
  have hd_bessel : HasDerivAt (fun t ↦
      if κ = 0 then (0 : ℝ)
      else Real.log ((((2 * t - 1) * κ) / 2) ^ (-((p : ℝ) / 2 - 1)) *
        Real.besselI ((p : ℝ) / 2 - 1) ((2 * t - 1) * κ)) -
        Real.log ((κ / 2) ^ (-((p : ℝ) / 2 - 1)) * Real.besselI ((p : ℝ) / 2 - 1) κ))
      (2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ)) α := by
    rcases hκ.eq_or_lt with rfl | hκ_pos
    · simpa using hasDerivAt_const α (0 : ℝ)
    · have hne : κ ≠ 0 := hκ_pos.ne'
      simp only [hne, ↓reduceIte]
      have hr_pos : 0 < (2 * α - 1) * κ := mul_pos h2α hκ_pos
      have hd_r : HasDerivAt (fun t ↦ (2 * t - 1) * κ) (2 * κ) α := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 α := by
          simpa using ((hasDerivAt_id α).const_mul 2).sub_const 1
        simpa using h1.mul_const κ
      have hd_phi : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ (-((p : ℝ) / 2 - 1)) *
          Real.besselI ((p : ℝ) / 2 - 1) x)
          ((((2 * α - 1) * κ) / 2) ^ (-((p : ℝ) / 2 - 1)) *
            Real.besselI (((p : ℝ) / 2 - 1) + 1) ((2 * α - 1) * κ))
          ((2 * α - 1) * κ) :=
        Real.hasDerivAt_rpow_neg_mul_besselI ((p : ℝ) / 2 - 1) hr_pos.ne'
      have hphi_pos : 0 < (((2 * α - 1) * κ) / 2) ^ (-((p : ℝ) / 2 - 1)) *
          Real.besselI ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.besselI_pos hν hr_pos)
      have hd_log_phi : HasDerivAt
          (fun x : ℝ ↦ Real.log ((x / 2) ^ (-((p : ℝ) / 2 - 1)) *
            Real.besselI ((p : ℝ) / 2 - 1) x))
          (Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * α - 1) * κ))
          ((2 * α - 1) * κ) := by
        refine (hd_phi.log hphi_pos.ne').congr_deriv ?_
        rw [Real.besselIRatio_eq_div _ hr_pos,
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by positivity) _).ne']
      refine ((hd_log_phi.comp α hd_r).sub_const _).congr_deriv ?_
      ring
  have hd_lin : HasDerivAt (fun t : ℝ ↦ (t - 1) * ε) ε α := by
    simpa using ((hasDerivAt_id α).sub_const 1).mul_const ε
  have hd_ent : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.log (t - 1) - t * Real.log t)
      (Real.log (1 - 1 / α)) α := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.log (t - 1))
        (1 * Real.log (α - 1) + (α - 1) * (1 / (α - 1))) α :=
      ((hasDerivAt_id α).sub_const 1).mul (((hasDerivAt_id α).sub_const 1).log hα1.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log α + α * (1 / α)) α :=
      (hasDerivAt_id α).mul (by simpa using (hasDerivAt_id α).log hα0.ne')
    refine (hd1.sub hd2).congr_deriv ?_
    rw [show 1 - 1 / α = (α - 1) / α by field_simp [hα0.ne'], Real.log_div hα1.ne' hα0.ne']
    field_simp [hα0.ne', hα1.ne']
    ring
  refine ((hd_bessel.sub hd_lin).add hd_ent).congr_deriv ?_
  rw [vmfRdpDeltaLogDeriv_apply]; ring

/-- Exact derivative of $\alpha \mapsto \delta_\alpha$ for the VMF mechanism on $(1, \infty)$. -/
theorem hasDerivAt_vmfRdpDelta {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ)
    {α : ℝ} (hα : 1 < α) :
    HasDerivAt (vmfRdpDelta p κ ε)
      (vmfRdpDelta p κ ε α * vmfRdpDeltaLogDeriv p κ ε α) α := by
  have heq : vmfRdpDelta p κ ε =ᶠ[nhds α] fun t ↦ Real.exp (Real.log (vmfRdpDelta p κ ε t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with t ht
    exact (Real.exp_log (vmfRdpDelta_pos p κ ε ht)).symm
  have hd := (hasDerivAt_log_vmfRdpDelta hp hκ ε hα).exp
  rw [Real.exp_log (vmfRdpDelta_pos p κ ε hα)] at hd
  exact hd.congr_of_eventuallyEq heq

/-- Strict monotonicity of the logarithmic derivative `vmfRdpDeltaLogDeriv p κ ε` on $(1, \infty)$
for every $p \ge 2$ and $\kappa \ge 0$. -/
theorem strictMonoOn_vmfRdpDeltaLogDeriv {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) :
    StrictMonoOn (vmfRdpDeltaLogDeriv p κ ε) (Set.Ioi 1) := by
  intro a ha b hb hab
  have hν : -(1 : ℝ) / 2 ≤ (p : ℝ) / 2 - 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hlog_lt : Real.log (1 - 1 / a) < Real.log (1 - 1 / b) := by
    have h1a : 0 < 1 - 1 / a := sub_pos.2 ((div_lt_one ha0).2 ha)
    have hdiv : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha0 hab
    exact Real.log_lt_log h1a (by linarith)
  have hbes_le : 2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * a - 1) * κ) ≤
      2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * b - 1) * κ) := by
    rcases hκ.eq_or_lt with rfl | hκ_pos
    · simp
    · exact mul_le_mul_of_nonneg_left
        ((Real.strictMono_besselIRatio hν (by nlinarith : (2 * a - 1) * κ < (2 * b - 1) * κ)).le)
        (by positivity)
  rw [vmfRdpDeltaLogDeriv_apply, vmfRdpDeltaLogDeriv_apply]
  linarith

/-- Strict convexity of $\alpha \mapsto \log \delta_\alpha$ for the VMF mechanism on $(1, \infty)$
for every $p \ge 2$, $\kappa \ge 0$, and $\varepsilon \in \mathbb{R}$. -/
theorem strictConvexOn_log_vmfRdpDelta {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) :
    StrictConvexOn ℝ (Set.Ioi 1) (fun α ↦ Real.log (vmfRdpDelta p κ ε α)) := by
  have hcont : ContinuousOn (fun α ↦ Real.log (vmfRdpDelta p κ ε α)) (Set.Ioi 1) :=
    fun α hα ↦ (hasDerivAt_log_vmfRdpDelta hp hκ ε hα).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv fun α ↦ Real.log (vmfRdpDelta p κ ε α))
      (interior (Set.Ioi 1)) := by
    rw [isOpen_Ioi.interior_eq]
    intro a ha b hb hab
    rw [(hasDerivAt_log_vmfRdpDelta hp hκ ε ha).deriv,
      (hasDerivAt_log_vmfRdpDelta hp hκ ε hb).deriv]
    exact strictMonoOn_vmfRdpDeltaLogDeriv hp hκ ε ha hb hab
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 1) hcont

/-- Strict convexity of $\alpha \mapsto \delta_\alpha$ for the VMF mechanism on $(1, \infty)$
for every $p \ge 2$, $\kappa \ge 0$, and $\varepsilon \in \mathbb{R}$. -/
theorem strictConvexOn_vmfRdpDelta {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ) :
    StrictConvexOn ℝ (Set.Ioi 1) (vmfRdpDelta p κ ε) := by
  have hlog := strictConvexOn_log_vmfRdpDelta hp hκ ε
  refine ⟨convex_Ioi 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y ∈ Set.Ioi (1 : ℝ) := (convex_Ioi 1) hx hy ha.le hb.le hab
  have hlt := hlog.2 hx hy hxy ha hb hab
  have hexp_lt := Real.exp_strictMono hlt
  have hexp_conv := convexOn_exp.2 (Set.mem_univ (Real.log (vmfRdpDelta p κ ε x)))
    (Set.mem_univ (Real.log (vmfRdpDelta p κ ε y))) ha.le hb.le hab
  have hstep := hexp_lt.trans_le hexp_conv
  rwa [Real.exp_log (vmfRdpDelta_pos p κ ε hcomb), Real.exp_log (vmfRdpDelta_pos p κ ε hx),
    Real.exp_log (vmfRdpDelta_pos p κ ε hy)] at hstep

/-- Stationary point characterization for the VMF privacy curve $\alpha \mapsto \delta_\alpha$:
at any $\alpha^* > 1$, $\frac{d}{d\alpha}\delta_\alpha\big|_{\alpha^*} = 0$ if and only if
$-\varepsilon + 2\kappa \frac{I_{\nu + 1}((2\alpha^* - 1)\kappa)}{I_\nu((2\alpha^* - 1)\kappa)}
+ \log(1 - 1/\alpha^*) = 0$. -/
theorem deriv_vmfRdpDelta_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ)
    {α : ℝ} (hα : 1 < α) :
    deriv (vmfRdpDelta p κ ε) α = 0 ↔ vmfRdpDeltaLogDeriv p κ ε α = 0 := by
  rw [(hasDerivAt_vmfRdpDelta hp hκ ε hα).deriv, mul_eq_zero]
  exact or_iff_right (vmfRdpDelta_pos p κ ε hα).ne'

/-- Global strict minimality of a stationary point $\alpha^* > 1$: if
`vmfRdpDeltaLogDeriv p κ ε αstar = 0`, then $\delta_{\alpha^*} < \delta_\alpha$ for every
$\alpha > 1$ with $\alpha \ne \alpha^*$. -/
theorem vmfRdpDelta_lt_of_stationary {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) (ε : ℝ)
    {αstar : ℝ} (hstar : 1 < αstar) (hzero : vmfRdpDeltaLogDeriv p κ ε αstar = 0)
    {α : ℝ} (hα : 1 < α) (hne : α ≠ αstar) :
    vmfRdpDelta p κ ε αstar < vmfRdpDelta p κ ε α := by
  have hlog_lt : Real.log (vmfRdpDelta p κ ε αstar) < Real.log (vmfRdpDelta p κ ε α) := by
    have hcont : ContinuousOn (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) (Set.Ioi 1) :=
      fun t ht ↦ (hasDerivAt_log_vmfRdpDelta hp hκ ε ht).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Set.Icc α αstar ⊆ Set.Ioi 1 := fun t ht ↦ lt_of_lt_of_le hα ht.1
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) hlt
        (hcont.mono hsub) (fun t ht ↦ (hasDerivAt_log_vmfRdpDelta hp hκ ε
          (lt_trans hα ht.1)).differentiableAt.differentiableWithinAt)
      have hc1 : 1 < c := lt_trans hα hc.1
      have hdc : deriv (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) c < 0 := by
        rw [(hasDerivAt_log_vmfRdpDelta hp hκ ε hc1).deriv, ← hzero]
        exact strictMonoOn_vmfRdpDeltaLogDeriv hp hκ ε hc1 hstar hc.2
      have hden : 0 < αstar - α := sub_pos.2 hlt
      rw [hslope] at hdc
      have hmul := mul_neg_of_neg_of_pos hdc hden
      rw [div_mul_cancel₀ _ hden.ne'] at hmul
      linarith
    · have hsub : Set.Icc αstar α ⊆ Set.Ioi 1 := fun t ht ↦ lt_of_lt_of_le hstar ht.1
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) hgt
        (hcont.mono hsub) (fun t ht ↦ (hasDerivAt_log_vmfRdpDelta hp hκ ε
          (lt_trans hstar ht.1)).differentiableAt.differentiableWithinAt)
      have hc1 : 1 < c := lt_trans hstar hc.1
      have hdc : 0 < deriv (fun t ↦ Real.log (vmfRdpDelta p κ ε t)) c := by
        rw [(hasDerivAt_log_vmfRdpDelta hp hκ ε hc1).deriv, ← hzero]
        exact strictMonoOn_vmfRdpDeltaLogDeriv hp hκ ε hstar hc1 hc.1
      have hden : 0 < α - αstar := sub_pos.2 hgt
      rw [hslope] at hdc
      have hmul := mul_pos hdc hden
      rw [div_mul_cancel₀ _ hden.ne'] at hmul
      linarith
  have hexp := Real.exp_strictMono hlog_lt
  rwa [Real.exp_log (vmfRdpDelta_pos p κ ε hstar),
    Real.exp_log (vmfRdpDelta_pos p κ ε hα)] at hexp

/-- **Existence and uniqueness of the optimal order $\alpha^*$**: for $p \ge 2$, $\kappa > 0$, and
$\varepsilon < 2\kappa$, there exists a unique $\alpha^* \in (1, \infty)$ solving the stationary
equation `vmfRdpDeltaLogDeriv p κ ε αstar = 0` (which uniquely minimizes $\delta_\alpha$ on
$(1, \infty)$). -/
theorem existsUnique_stationary_vmfRdpDelta {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ)
    {ε : ℝ} (hε : ε < 2 * κ) :
    ∃! αstar : ℝ, 1 < αstar ∧ vmfRdpDeltaLogDeriv p κ ε αstar = 0 := by
  have hν : -1 < (p : ℝ) / 2 - 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hν_half : -(1 : ℝ) / 2 ≤ (p : ℝ) / 2 - 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hcont : ContinuousOn (vmfRdpDeltaLogDeriv p κ ε) (Set.Ioi 1) := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    have h1t : 1 - 1 / t ≠ 0 := (sub_pos.2 ((div_lt_one (zero_lt_one.trans ht)).2 ht)).ne'
    have hc1 : ContinuousAt (fun x : ℝ ↦ 2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1)
        ((2 * x - 1) * κ)) t :=
      ((Real.continuous_besselIRatio hν).continuousAt.comp
        ((continuous_const.mul continuous_id |>.sub continuous_const |>.mul
          continuous_const).continuousAt)).const_mul _
    have hc2 : ContinuousAt (fun x : ℝ ↦ Real.log (1 - 1 / x)) t := by
      have hdiv : ContinuousAt (fun x : ℝ ↦ 1 - 1 / x) t :=
        ContinuousAt.sub continuousAt_const
          (ContinuousAt.div continuousAt_const continuousAt_id ht0)
      exact ContinuousAt.log hdiv h1t
    exact ((continuousAt_const.add hc1).add hc2).continuousWithinAt
  have hneg : ∃ a : ℝ, 1 < a ∧ vmfRdpDeltaLogDeriv p κ ε a < 0 := by
    let M : ℝ := max 1 (|ε| + 2 * κ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let a : ℝ := 1 / (1 - Real.exp (-M))
    have hexp_lt : Real.exp (-M) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hden_pos : 0 < 1 - Real.exp (-M) := sub_pos.2 hexp_lt
    have ha1 : 1 < a := by
      dsimp [a]
      rw [one_lt_div hden_pos]
      linarith [Real.exp_pos (-M)]
    refine ⟨a, ha1, ?_⟩
    rw [vmfRdpDeltaLogDeriv_apply]
    have h1a : 1 - 1 / a = Real.exp (-M) := by dsimp [a]; rw [one_div_one_div]; ring
    rw [h1a, Real.log_exp]
    have hbes_lt : Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * a - 1) * κ) < 1 :=
      Real.besselIRatio_lt_one hν_half _
    have hM_ge : |ε| + 2 * κ + 1 ≤ M := le_max_right _ _
    have hε_neg : -ε ≤ |ε| := neg_le_abs ε
    nlinarith
  have hpos : ∃ b : ℝ, 1 < b ∧ 0 < vmfRdpDeltaLogDeriv p κ ε b := by
    have htend_bes : Filter.Tendsto
        (fun t : ℝ ↦ 2 * κ * Real.besselIRatio ((p : ℝ) / 2 - 1) ((2 * t - 1) * κ))
        Filter.atTop (nhds (2 * κ)) := by
      have hlin : Filter.Tendsto (fun t : ℝ ↦ (2 * t - 1) * κ) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun t : ℝ ↦ 2 * t) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id
        have h2 : Filter.Tendsto (fun t : ℝ ↦ 2 * t - 1) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add h1 tendsto_const_nhds
        exact Filter.Tendsto.atTop_mul_const hκ h2
      simpa using
        ((Real.tendsto_besselIRatio_atTop ((p : ℝ) / 2 - 1)).comp hlin).const_mul (2 * κ)
    have htend_log : Filter.Tendsto (fun t : ℝ ↦ Real.log (1 - 1 / t)) Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto (fun t : ℝ ↦ 1 / t) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 - 1 / t) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      simpa only [Function.comp_def, Real.log_one] using hcomp
    have htend : Filter.Tendsto (vmfRdpDeltaLogDeriv p κ ε) Filter.atTop (nhds (-ε + 2 * κ)) := by
      simpa [vmfRdpDeltaLogDeriv_def] using
        ((tendsto_const_nhds (x := -ε)).add htend_bes).add htend_log
    have hlim_pos : 0 < -ε + 2 * κ := by linarith
    have hev1 : ∀ᶠ t : ℝ in Filter.atTop, 0 < vmfRdpDeltaLogDeriv p κ ε t :=
      htend.eventually (isOpen_Ioi.mem_nhds hlim_pos)
    have hev2 : ∀ᶠ t : ℝ in Filter.atTop, (1 : ℝ) < t :=
      Filter.eventually_gt_atTop 1
    obtain ⟨b, hb1, hb2⟩ := (hev2.and hev1).exists
    exact ⟨b, hb1, hb2⟩
  obtain ⟨a, ha1, ha_neg⟩ := hneg
  obtain ⟨b, hb1, hb_pos⟩ := hpos
  have hab : a < b := by
    by_contra hba
    have hle : b ≤ a := not_lt.1 hba
    rcases hle.eq_or_lt with rfl | hlt
    · linarith
    · have := strictMonoOn_vmfRdpDeltaLogDeriv hp hκ.le ε hb1 ha1 hlt; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi 1 := fun t ht ↦ lt_of_lt_of_le ha1 ht.1
  have hmem : (0 : ℝ) ∈ Set.Icc (vmfRdpDeltaLogDeriv p κ ε a) (vmfRdpDeltaLogDeriv p κ ε b) :=
    ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨αstar, hα_mem, hzero⟩ := intermediate_value_Icc hab.le (hcont.mono hsub) hmem
  refine ⟨αstar, ⟨lt_of_lt_of_le ha1 hα_mem.1, hzero⟩, fun y ⟨hy1, hy0⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictMonoOn_vmfRdpDeltaLogDeriv hp hκ.le ε hy1 (lt_of_lt_of_le ha1 hα_mem.1) hlt
    linarith
  · have := strictMonoOn_vmfRdpDeltaLogDeriv hp hκ.le ε (lt_of_lt_of_le ha1 hα_mem.1) hy1 hgt
    linarith

end VMFDeltaConvexity

/-! ### First Approach: Poisson Subsampling and KOV Composition -/

section FirstApproach

/-- Poisson subsampling privacy budget $\varepsilon_s(\gamma, \varepsilon) =
\log(1 + \gamma(e^\varepsilon - 1))$ (Balle--Barthe--Gaboardi, 2018). -/
@[nolint defsWithUnderscore]
noncomputable def subsampledEps (γ ε : ℝ) : ℝ :=
  InformationTheory.subsampledApproxDPEps γ ε

lemma subsampledEps_def :
    subsampledEps = fun γ ε ↦ InformationTheory.subsampledApproxDPEps γ ε := by rfl

@[simp, grind =]
lemma subsampledEps_apply (γ ε : ℝ) :
    subsampledEps γ ε = Real.log (1 + γ * (Real.exp ε - 1)) := by
  rw [subsampledEps, InformationTheory.subsampledApproxDPEps_apply]

/-- **Poisson subsampling amplification in $(\varepsilon, \delta)$-DP** (Balle--Barthe--Gaboardi,
2018, Theorem 8): if a probability mechanism $M$ satisfies $(\varepsilon, \delta)$-DP under a
symmetric adjacency relation and $\gamma \in [0, 1]$, then for any adjacent inputs $x \sim x'$,
the Poisson-subsampled mixture $(1 - \gamma) M(x') + \gamma M(x)$ and $M(x')$ are
$(\varepsilon_s, \gamma \delta)$-indistinguishable with $\varepsilon_s =
\log(1 + \gamma(e^\varepsilon - 1)) \ge 0$ and $0 \le \gamma \delta < 1$. -/
theorem firstApproach_poissonSubsampling {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {ε δ γ : ℝ} (hDP : isApproxDP Adj M ε δ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {x x' : X} (hAdj : Adj x x') :
    0 ≤ subsampledEps γ ε ∧ 0 ≤ γ * δ ∧ γ * δ < 1 ∧
      InformationTheory.IsApproxIndistinguishable (subsampledEps γ ε) (γ * δ)
        (ENNReal.ofReal (1 - γ) • M x' + ENNReal.ofReal γ • M x) (M x') := by
  obtain ⟨hε, hδ0, hδ1, hMDP⟩ := (isApproxDP_iff_isMeasureApproxDP hSymm M ε δ).1 hDP
  have hγδ1 : γ * δ < 1 := by nlinarith [hγ.1, hγ.2]
  exact ⟨InformationTheory.subsampledApproxDPEps_nonneg hγ.1 hε, mul_nonneg hγ.1 hδ0, hγδ1,
    ((InformationTheory.isMeasureApproxDP_iff.1 hMDP) hAdj).subsampled_mixture hγ hε hδ0⟩

/-- **Repaired Kairouz--Oh--Viswanath $N$-fold composition** (Kairouz--Oh--Viswanath, 2017):
under a symmetric adjacency relation, the independent $N$-fold product of $(\varepsilon_s,
\delta_s)$-DP probability mechanisms satisfies
$(\varepsilon_{\mathrm{KOV}}(N, \varepsilon_s, \tilde\delta),
1 - (1 - \delta_s)^N (1 - \tilde\delta))$-DP for every $\tilde\delta \in (0, 1)$. -/
theorem firstApproach_kovComposition {X : Type*} {N : ℕ}
    {Y : Fin N → Type*} [∀ i, MeasurableSpace (Y i)]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : ∀ i, X → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {ε_s δ_s δTilde : ℝ} (hDP : ∀ i, isApproxDP Adj (M i) ε_s δ_s)
    (hδT0 : 0 < δTilde) (hδT1 : δTilde < 1) :
    0 ≤ ε_s → 0 ≤ δ_s → δ_s < 1 →
      isApproxDP Adj (fun x ↦ Measure.pi fun i ↦ M i x)
        (InformationTheory.kovCompositionEps N ε_s δTilde)
        (InformationTheory.kovCompositionDelta N δ_s δTilde) := by
  intro hε_s hδ_s0 hδ_s1
  rw [isApproxDP_iff_isMeasureApproxDP hSymm]
  have hmem := InformationTheory.kovCompositionDelta_mem_Ico N hδ_s0 hδ_s1 hδT0.le hδT1
  refine ⟨InformationTheory.kovCompositionEps_nonneg hε_s, hmem.1, hmem.2, ?_⟩
  rw [InformationTheory.isMeasureApproxDP_iff]
  intro x x' hAdj
  exact InformationTheory.IsApproxIndistinguishable.pi_kov hε_s hδ_s1 hδT0 hδT1 fun i ↦
    (InformationTheory.isMeasureApproxDP_iff.1
      ((isApproxDP_iff_isMeasureApproxDP hSymm (M i) ε_s δ_s).1 (hDP i)).2.2.2) hAdj

/-- **Interactive adaptive Kairouz--Oh--Viswanath $N$-fold composition (Markov-kernel form)**
(Kairouz--Oh--Viswanath, 2017, Theorem 3.3): on a countably generated output space $Y$, if each
adaptive step kernel $K_i(x) : \mathrm{Kernel}(\mathrm{Fin}\,i \to Y, Y)$ is
$(\varepsilon_s, \delta_s)$-DP at every history $h : \mathrm{Fin}\,i \to Y$ under a symmetric
adjacency relation, then the $N$-step adaptive transcript
`adaptiveKernelCompose N (fun i ↦ K i x)` satisfies
$(\varepsilon_{\mathrm{KOV}}(N, \varepsilon_s, \tilde\delta),
1 - (1 - \delta_s)^N (1 - \tilde\delta))$-DP for every $\tilde\delta \in (0, 1)$. -/
theorem firstApproach_kovComposition_adaptiveKernel {X Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {N : ℕ}
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {K : (i : Fin N) → X → Kernel (Fin i → Y) Y}
    [∀ i x, IsMarkovKernel (K i x)]
    {ε_s δ_s δTilde : ℝ} (hDP : ∀ i h, isApproxDP Adj (fun x ↦ K i x h) ε_s δ_s)
    (hδT0 : 0 < δTilde) (hδT1 : δTilde < 1) :
    0 ≤ ε_s → 0 ≤ δ_s → δ_s < 1 →
      isApproxDP Adj
        (fun x ↦ PaperLib.InformationTheory.adaptiveKernelCompose N fun i ↦ K i x)
        (InformationTheory.kovCompositionEps N ε_s δTilde)
        (InformationTheory.kovCompositionDelta N δ_s δTilde) := by
  intro hε_s hδ_s0 hδ_s1
  rw [isApproxDP_iff_isMeasureApproxDP hSymm]
  have hmem := InformationTheory.kovCompositionDelta_mem_Ico N hδ_s0 hδ_s1 hδT0.le hδT1
  refine ⟨InformationTheory.kovCompositionEps_nonneg hε_s, hmem.1, hmem.2, ?_⟩
  rw [InformationTheory.isMeasureApproxDP_iff]
  intro x x' hAdj
  exact adaptiveKernelCompose_kov_indistinguishable hε_s hδ_s0 hδ_s1 hδT0 hδT1 fun i h ↦
    (InformationTheory.isMeasureApproxDP_iff.1
      ((isApproxDP_iff_isMeasureApproxDP hSymm (fun d ↦ K i d h) ε_s δ_s).1
        (hDP i h)).2.2.2) hAdj

/-- **Interactive adaptive Kairouz--Oh--Viswanath $N$-fold composition (measurable-family form)**
(Kairouz--Oh--Viswanath, 2017, Theorem 3.3): on a countably generated output space $Y$, if an
adaptive sequence of mechanisms $M_i(h, \cdot) : X \to \mathrm{Measure}\,Y$ is
$(\varepsilon_s, \delta_s)$-DP at every prefix $h : \mathrm{Fin}\,i \to Y$ under a symmetric
adjacency relation, then the $N$-step adaptive transcript
`adaptiveCompose N (fun i h ↦ M i h x) (fun i ↦ hM i x)` satisfies
$(\varepsilon_{\mathrm{KOV}}(N, \varepsilon_s, \tilde\delta),
1 - (1 - \delta_s)^N (1 - \tilde\delta))$-DP for every $\tilde\delta \in (0, 1)$. -/
theorem firstApproach_kovComposition_adaptive {X Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {N : ℕ}
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : (i : Fin N) → (Fin i → Y) → X → Measure Y}
    (hM : ∀ i x, Measurable (fun h ↦ M i h x))
    (hProb : ∀ i h x, IsProbabilityMeasure (M i h x))
    {ε_s δ_s δTilde : ℝ} (hDP : ∀ i h, isApproxDP Adj (M i h) ε_s δ_s)
    (hδT0 : 0 < δTilde) (hδT1 : δTilde < 1) :
    0 ≤ ε_s → 0 ≤ δ_s → δ_s < 1 →
      isApproxDP Adj
        (fun x ↦ PaperLib.InformationTheory.adaptiveCompose N
          (fun i h ↦ M i h x) (fun i ↦ hM i x))
        (InformationTheory.kovCompositionEps N ε_s δTilde)
        (InformationTheory.kovCompositionDelta N δ_s δTilde) := by
  intro hε_s hδ_s0 hδ_s1
  let K : (i : Fin N) → X → Kernel (Fin i → Y) Y := fun i x ↦ ⟨fun h ↦ M i h x, hM i x⟩
  have _ : ∀ i x, IsMarkovKernel (K i x) := fun i x ↦ ⟨fun h ↦ hProb i h x⟩
  have hDP_K : ∀ i h, isApproxDP Adj (fun x ↦ K i x h) ε_s δ_s := hDP
  simpa [PaperLib.InformationTheory.adaptiveCompose_def, K] using
    firstApproach_kovComposition_adaptiveKernel hSymm hDP_K hδT0 hδT1 hε_s hδ_s0 hδ_s1

/-- **End-to-end First Approach accounting**: converting $(\alpha, \tau)$-RDP to
$(\varepsilon, \delta_\alpha)$-DP via Proposition 4, amplifying by Poisson subsampling at rate
$\gamma \in [0, 1]$, and composing $N$ independent steps via repaired KOV composition yields
$(\varepsilon_{\mathrm{KOV}}(N, \varepsilon_s, \tilde\delta),
\delta_{\mathrm{KOV}}(N, \gamma \delta_\alpha, \tilde\delta))$-indistinguishability. -/
theorem firstApproach_rdp_subsampled_kov {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj)
    {M : X → Measure Y} [∀ x, IsProbabilityMeasure (M x)]
    {α τ ε γ δTilde : ℝ} (N : ℕ)
    (hRDP : isRenyiDP Adj M α τ) (hε : 0 ≤ ε) (hδ1 : rdpDelta α τ ε < 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hδT0 : 0 < δTilde) (hδT1 : δTilde < 1)
    {x x' : X} (hAdj : Adj x x') :
    InformationTheory.IsApproxIndistinguishable
      (InformationTheory.kovCompositionEps N (subsampledEps γ ε) δTilde)
      (InformationTheory.kovCompositionDelta N (γ * rdpDelta α τ ε) δTilde)
      (Measure.pi fun (_ : Fin N) ↦ ENNReal.ofReal (1 - γ) • M x' + ENNReal.ofReal γ • M x)
      (Measure.pi fun (_ : Fin N) ↦ M x') := by
  have hDP := prop_rdp_to_approxDP hSymm hRDP hε hδ1
  obtain ⟨hεs, _, hγδ1, hsub⟩ := firstApproach_poissonSubsampling hSymm hDP hγ hAdj
  have _ : IsProbabilityMeasure (ENNReal.ofReal (1 - γ) • M x' + ENNReal.ofReal γ • M x) :=
    InformationTheory.isProbabilityMeasure_subsampled_mixture hγ
  exact InformationTheory.IsApproxIndistinguishable.pi_kov hεs hγδ1 hδT0 hδT1 fun _ ↦ hsub

/-- **Optimal $(\varepsilon, \delta)$-DP guarantee for the VMF mechanism at stationary order
$\alpha^*$**: for $p \ge 2$, $\kappa \ge 0$, $\varepsilon \ge 0$, and any stationary order
$\alpha^* > 1$ satisfying `vmfRdpDeltaLogDeriv p κ ε αstar = 0` with `vmfRdpDelta p κ ε αstar < 1`,
`vmfMechMeasure p κ` satisfies $(\varepsilon, \delta_{\alpha^*})$-DP, and $\delta_{\alpha^*}$
attains $\inf_{\alpha > 1} \delta_\alpha$. -/
theorem vmfMechMeasure_isApproxDP_of_stationary {p : ℕ} (hp : 2 ≤ p) {κ ε αstar : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hstar : 1 < αstar)
    (hzero : vmfRdpDeltaLogDeriv p κ ε αstar = 0) (hδ1 : vmfRdpDelta p κ ε αstar < 1) :
    isApproxDP (fun _ _ ↦ True) (vmfMechMeasure p κ) ε (vmfRdpDelta p κ ε αstar) ∧
      sInf ((fun α ↦ vmfRdpDelta p κ ε α) '' Set.Ioi 1) = vmfRdpDelta p κ ε αstar := by
  have _ := isProbabilityMeasure_vmfMechMeasure p hκ
  have hSymm : Std.Symm (fun _ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦ True) :=
    ⟨fun _ _ h ↦ h⟩
  have hDP : isApproxDP (fun _ _ ↦ True) (vmfMechMeasure p κ) ε (vmfRdpDelta p κ ε αstar) :=
    prop_rdp_to_approxDP hSymm (isRenyiDP_vmfMechMeasure hp hκ hstar) hε hδ1
  refine ⟨hDP, le_antisymm ?_ ?_⟩
  · refine csInf_le ⟨0, ?_⟩ ⟨αstar, hstar, rfl⟩
    rintro _ ⟨α, hα, rfl⟩
    exact (vmfRdpDelta_pos p κ ε hα).le
  · refine le_csInf ⟨vmfRdpDelta p κ ε αstar, ⟨αstar, hstar, rfl⟩⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    by_cases hEq : α = αstar
    · rw [hEq]
    · exact (vmfRdpDelta_lt_of_stationary hp hκ ε hstar hzero hα hEq).le

/-- **End-to-end First Approach accounting specialized to the VMF mechanism**: for $p \ge 2$,
$\kappa \ge 0$, $\varepsilon \ge 0$, order $\alpha > 1$ with $\delta_\alpha < 1$, subsampling
rate $\gamma \in [0, 1]$, and $\tilde\delta \in (0, 1)$, the $N$-fold Poisson-subsampled VMF
mechanism satisfies $(\varepsilon_{\mathrm{KOV}}(N, \varepsilon_s, \tilde\delta),
\delta_{\mathrm{KOV}}(N, \gamma \delta_\alpha, \tilde\delta))$-indistinguishability for
every pair of unit-sphere inputs $x, x' \in \mathbb{S}^{p-1}$. -/
theorem vmfMechMeasure_firstApproach_subsampled_kov {p : ℕ} (hp : 2 ≤ p)
    {κ ε α γ δTilde : ℝ} (N : ℕ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hα : 1 < α)
    (hδ1 : vmfRdpDelta p κ ε α < 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hδT0 : 0 < δTilde) (hδT1 : δTilde < 1)
    (x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    InformationTheory.IsApproxIndistinguishable
      (InformationTheory.kovCompositionEps N (subsampledEps γ ε) δTilde)
      (InformationTheory.kovCompositionDelta N (γ * vmfRdpDelta p κ ε α) δTilde)
      (Measure.pi fun (_ : Fin N) ↦
        ENNReal.ofReal (1 - γ) • vmfMechMeasure p κ x' +
          ENNReal.ofReal γ • vmfMechMeasure p κ x)
      (Measure.pi fun (_ : Fin N) ↦ vmfMechMeasure p κ x') := by
  have _ := isProbabilityMeasure_vmfMechMeasure p hκ
  have hSymm : Std.Symm (fun _ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦ True) :=
    ⟨fun _ _ h ↦ h⟩
  exact firstApproach_rdp_subsampled_kov hSymm N (isRenyiDP_vmfMechMeasure hp hκ hα)
    hε hδ1 hγ hδT0 hδT1 trivial

/-- **Erroneous KOV composition formula printed in Section 3.1.1 of `arXiv:2502.04045v1`**:
omits the factor $N \varepsilon_s$ multiplying $(e^{\varepsilon_s} - 1) / (e^{\varepsilon_s} + 1)$
in both sub-Gaussian branches. -/
@[nolint defsWithUnderscore]
noncomputable def paperKovCompositionEps (N : ℕ) (ε_s δTilde : ℝ) : ℝ :=
  min ((N : ℝ) * ε_s)
    (min
      ((Real.exp ε_s - 1) / (Real.exp ε_s + 1) +
        ε_s * Real.sqrt (2 * (N : ℝ) *
          Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε_s ^ 2) / δTilde)))
      ((Real.exp ε_s - 1) / (Real.exp ε_s + 1) +
        ε_s * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde))))

lemma paperKovCompositionEps_def :
    paperKovCompositionEps = fun (N : ℕ) (ε_s δTilde : ℝ) ↦
      min ((N : ℝ) * ε_s) (min
        ((Real.exp ε_s - 1) / (Real.exp ε_s + 1) +
          ε_s * Real.sqrt (2 * (N : ℝ) *
            Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε_s ^ 2) / δTilde)))
        ((Real.exp ε_s - 1) / (Real.exp ε_s + 1) +
          ε_s * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde)))) := by rfl

@[simp, grind =]
lemma paperKovCompositionEps_apply (N : ℕ) (ε_s δTilde : ℝ) :
    paperKovCompositionEps N ε_s δTilde =
      min ((N : ℝ) * ε_s) (min
        ((Real.exp ε_s - 1) / (Real.exp ε_s + 1) +
          ε_s * Real.sqrt (2 * (N : ℝ) *
            Real.log (Real.exp 1 + Real.sqrt ((N : ℝ) * ε_s ^ 2) / δTilde)))
        ((Real.exp ε_s - 1) / (Real.exp ε_s + 1) +
          ε_s * Real.sqrt (2 * (N : ℝ) * Real.log (1 / δTilde)))) := by rfl

private lemma rr_real_singleton (b x : Bool) :
    (InformationTheory.randomizedResponseBool 1 b).real {x} =
      if x = b then Real.exp 1 / (Real.exp 1 + 1) else 1 / (Real.exp 1 + 1) := by
  have hden : 0 < Real.exp 1 + 1 := by linarith [Real.exp_pos 1]
  have hp0 : 0 ≤ Real.exp 1 / (Real.exp 1 + 1) := div_nonneg (Real.exp_nonneg 1) hden.le
  have hq0 : 0 ≤ 1 / (Real.exp 1 + 1) := div_nonneg zero_le_one hden.le
  rw [InformationTheory.randomizedResponseBool_apply, measureReal_def, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0]
  cases b <;> cases x <;> simp

private lemma integral_bool_rr_true (f : Bool → ℝ) :
    (∫ b, f b ∂InformationTheory.randomizedResponseBool 1 true) =
      (Real.exp 1 / (Real.exp 1 + 1)) * f true + (1 / (Real.exp 1 + 1)) * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, rr_real_singleton, ↓reduceIte, Bool.false_eq_true]

/-- **Counterexample to the printed KOV composition formula (Discrepancy #1)**: for $N = 100$,
$\varepsilon_s = 1$, $\delta_s = 0$, and $\tilde\delta = e^{-2}$, each coordinate of the
$100$-fold product of Boolean randomized response `InformationTheory.randomizedResponseBool 1`
satisfies $(1, 0)$-DP under `(· ≠ ·)`, yet the $100$-fold product fails
$(\tilde\varepsilon_{\mathrm{paper}}, e^{-2})$-DP for the paper's printed formula
`paperKovCompositionEps`. -/
theorem counterexample_paperKOV_missing_N_eps :
    isApproxDP (· ≠ ·) (InformationTheory.randomizedResponseBool 1) 1 0 ∧
      ¬ isApproxDP (· ≠ ·)
        (fun b : Bool ↦ Measure.pi fun (_ : Fin 100) ↦
          InformationTheory.randomizedResponseBool 1 b)
        (paperKovCompositionEps 100 1 (Real.exp (-2)))
        (InformationTheory.kovCompositionDelta 100 0 (Real.exp (-2))) := by
  have hSymm : Std.Symm (· ≠ · : Bool → Bool → Prop) := ⟨fun _ _ h ↦ h.symm⟩
  have hcoord : isApproxDP (· ≠ ·) (InformationTheory.randomizedResponseBool 1) 1 0 := by
    rw [isApproxDP_iff_isMeasureApproxDP hSymm]
    refine ⟨zero_le_one, le_rfl, zero_lt_one, ?_⟩
    rw [InformationTheory.isMeasureApproxDP_iff]
    exact fun b₁ b₂ _ ↦ InformationTheory.isApproxIndistinguishable_randomizedResponseBool
      zero_le_one b₁ b₂
  refine ⟨hcoord, ?_⟩
  intro hbad
  rw [InformationTheory.kovCompositionDelta_zero_delta] at hbad
  set εp : ℝ := paperKovCompositionEps 100 1 (Real.exp (-2))
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hden : 0 < Real.exp 1 + 1 := by linarith
  have hεp_lt : εp < 21 := by
    have hfrac : (Real.exp 1 - 1) / (Real.exp 1 + 1) < 1 := by
      rw [div_lt_one hden]; linarith
    have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hsqrt : Real.sqrt (2 * (100 : ℝ) * 2) = 20 := by
      rw [show (2 * (100 : ℝ) * 2) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbr3 : (Real.exp 1 - 1) / (Real.exp 1 + 1) +
        1 * Real.sqrt (2 * (100 : ℝ) * Real.log (1 / Real.exp (-2))) < 21 := by
      rw [hlog, hsqrt]; linarith
    dsimp [εp]
    rw [paperKovCompositionEps_apply]
    exact min_lt_iff.2 (Or.inr (min_lt_iff.2 (Or.inr hbr3)))
  let P : Measure (Fin 100 → Bool) :=
    Measure.pi fun (_ : Fin 100) ↦ InformationTheory.randomizedResponseBool 1 true
  let Q : Measure (Fin 100 → Bool) :=
    Measure.pi fun (_ : Fin 100) ↦ InformationTheory.randomizedResponseBool 1 false
  let p : ℝ := Real.exp 1 / (Real.exp 1 + 1)
  let q : ℝ := 1 / (Real.exp 1 + 1)
  have hp_gt : (72 : ℝ) / 100 < p := by
    dsimp [p]; rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
  have hpq_sum : p + q = 1 := by dsimp [p, q]; rw [← add_div, div_self hden.ne']
  let cnt : (Fin 100 → Bool) → ℕ := fun y ↦ (Finset.univ.filter fun i : Fin 100 ↦ y i = true).card
  let S : Set (Fin 100 → Bool) := {y | 65 ≤ cnt y}
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hbound := ((isApproxDP_iff _ _ _ _).1 hbad).2.2.2 (show (true : Bool) ≠ false by decide) S
    hS_meas
  change P.real S ≤ Real.exp εp * Q.real S + Real.exp (-2) at hbound
  -- Step 1: Lower bound P.real S ≥ 24 / 49 via Chebyshev's inequality
  let f : Bool → ℝ := fun b ↦ (if b then 1 else 0) - p
  have hf_mean : (∫ b, f b ∂InformationTheory.randomizedResponseBool 1 true) = 0 := by
    rw [integral_bool_rr_true]; dsimp [f, p]; field_simp [hden.ne']; ring
  have hf_sq : (∫ b, f b ^ 2 ∂InformationTheory.randomizedResponseBool 1 true) = p * q := by
    rw [integral_bool_rr_true]
    have ht : f true = q := by dsimp [f, p, q]; field_simp [hden.ne']; ring
    have hf : f false = -p := by dsimp [f, p]; ring
    rw [ht, hf]
    calc p * q ^ 2 + q * (-p) ^ 2 = p * q * (p + q) := by ring
      _ = p * q := by rw [hpq_sum, mul_one]
  have hvar_eq : (∫ y, (∑ i : Fin 100, f (y i)) ^ 2 ∂P) = 100 * (p * q) := by
    have hexp_sq : (fun y : Fin 100 → Bool ↦ (∑ i : Fin 100, f (y i)) ^ 2) =
        fun y ↦ ∑ i : Fin 100, ∑ j : Fin 100, f (y i) * f (y j) := by
      ext y; rw [sq, Finset.sum_mul_sum]
    rw [hexp_sq, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hinner : ∀ i : Fin 100,
        (∫ y, (∑ j : Fin 100, f (y i) * f (y j)) ∂P) = p * q := fun i ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      rw [Finset.sum_eq_single i]
      · have hprod_fn : (fun y : Fin 100 → Bool ↦ f (y i) * f (y i)) =
            fun y ↦ ∏ k : Fin 100, (if k = i then f (y k) ^ 2 else 1) := by
          ext y; rw [Finset.prod_ite_eq' Finset.univ i (fun k ↦ f (y k) ^ 2)]
          simp [sq]
        rw [hprod_fn, MeasureTheory.integral_fintype_prod_eq_prod
          (fun k b ↦ if k = i then f b ^ 2 else 1)]
        rw [Finset.prod_eq_single i]
        · simpa using hf_sq
        · intro k _ hki
          simp only [hki, ↓reduceIte]
          rw [integral_bool_rr_true]
          simpa [p, q] using hpq_sum
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji
        have hprod_fn : (fun y : Fin 100 → Bool ↦ f (y i) * f (y j)) =
            fun y ↦ ∏ k : Fin 100, (if k = i then f (y k) else if k = j then f (y k) else 1) := by
          ext y
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
          have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then f (y k) else if k = j then f (y k) else 1)) = 1 :=
            Finset.prod_eq_one fun k hk ↦ by
              have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
              have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
              simp [hki, hkj]
          simp [hrest]
        rw [hprod_fn, MeasureTheory.integral_fintype_prod_eq_prod
          (fun k b ↦ if k = i then f b else if k = j then f b else 1)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hf_mean)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hinner]
  have hsum_cnt : ∀ y : Fin 100 → Bool,
      (∑ i : Fin 100, f (y i)) = (cnt y : ℝ) - 100 * p := fun y ↦ by
    dsimp [f, cnt]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole]
    norm_cast
  have hSc_le : P.real Sᶜ ≤ 25 / 49 := by
    have h49 : 49 * P.real Sᶜ ≤ ∫ y, (∑ i : Fin 100, f (y i)) ^ 2 ∂P := by
      calc (49 : ℝ) * P.real Sᶜ
          = ∫ _y in Sᶜ, (49 : ℝ) ∂P := by simp [mul_comm]
        _ ≤ ∫ y in Sᶜ, (∑ i : Fin 100, f (y i)) ^ 2 ∂P := by
            refine setIntegral_mono_on (Integrable.of_finite).integrableOn
              (Integrable.of_finite).integrableOn hS_meas.compl fun y hy ↦ ?_
            have hlt : cnt y < 65 := not_le.1 hy
            have hcnt_le : (cnt y : ℝ) ≤ 64 := by exact_mod_cast Nat.le_of_lt_succ hlt
            rw [hsum_cnt y]
            have hdiff : (cnt y : ℝ) - 100 * p ≤ -7 := by linarith
            nlinarith
        _ ≤ ∫ y, (∑ i : Fin 100, f (y i)) ^ 2 ∂P :=
            setIntegral_le_integral Integrable.of_finite
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpq_le : p * q ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2), hpq_sum]
    rw [hvar_eq] at h49
    linarith
  have hPS_ge : (24 : ℝ) / 49 ≤ P.real S := by
    have hcompl := measureReal_compl (μ := P) hS_meas
    rw [probReal_univ] at hcompl
    linarith
  -- Step 2: Pointwise LLR ratio on S gives Q.real S ≤ exp(-30) * P.real S ≤ exp(-30)
  have hpi_single : ∀ (b : Bool) (y : Fin 100 → Bool),
      (Measure.pi fun (_ : Fin 100) ↦ InformationTheory.randomizedResponseBool 1 b).real {y} =
        ∏ i : Fin 100, (InformationTheory.randomizedResponseBool 1 b).real {y i} := fun b y ↦ by
    have hset : ({y} : Set (Fin 100 → Bool)) = Set.pi Set.univ fun i ↦ {y i} := by
      ext z; simp [funext_iff]
    rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hQ_pt : ∀ y ∈ S, Q.real {y} ≤ Real.exp (-30) * P.real {y} := fun y hy ↦ by
    rw [hpi_single false y, hpi_single true y]
    have hratio : ∀ i : Fin 100,
        (InformationTheory.randomizedResponseBool 1 false).real {y i} =
          Real.exp (if y i then -1 else 1) *
            (InformationTheory.randomizedResponseBool 1 true).real {y i} := fun i ↦ by
      rw [rr_real_singleton, rr_real_singleton]
      cases y i <;> simp [Real.exp_neg] <;> field_simp [hden.ne', (Real.exp_pos 1).ne']
    have hprod_eq :
        (∏ i : Fin 100, (InformationTheory.randomizedResponseBool 1 false).real {y i}) =
          Real.exp (∑ i : Fin 100, if y i then (-1 : ℝ) else 1) *
            ∏ i : Fin 100, (InformationTheory.randomizedResponseBool 1 true).real {y i} := by
      simp_rw [hratio, Finset.prod_mul_distrib, ← Real.exp_sum]
    rw [hprod_eq]
    have hsum_val : (∑ i : Fin 100, if y i then (-1 : ℝ) else 1) = 100 - 2 * (cnt y : ℝ) := by
      have hite : ∀ i : Fin 100, (if y i then (-1 : ℝ) else 1) =
          1 - 2 * (if y i = true then (1 : ℝ) else 0) := fun i ↦ by cases y i <;> norm_num
      simp_rw [hite]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [cnt]
    rw [hsum_val]
    have hcnt_ge : (65 : ℝ) ≤ (cnt y : ℝ) := by exact_mod_cast hy
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
      (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
  have hsum_ind : ∀ (μ : Measure (Fin 100 → Bool)), IsFiniteMeasure μ →
      μ.real S = ∑ y : Fin 100 → Bool, S.indicator (fun z ↦ μ.real {z}) y := fun μ _ ↦ by
    rw [← integral_indicator_one hS_meas, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ S <;> simp [hy, smul_eq_mul]
  have hQS_le : Q.real S ≤ Real.exp (-30) := by
    rw [hsum_ind Q inferInstance]
    have hle : (∑ y : Fin 100 → Bool, S.indicator (fun z ↦ Q.real {z}) y) ≤
        Real.exp (-30) * ∑ y : Fin 100 → Bool, S.indicator (fun z ↦ P.real {z}) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ S
      · simp only [Set.indicator_of_mem hy]; exact hQ_pt y hy
      · simp [Set.indicator_of_notMem hy]
    have hP_le1 : (∑ y : Fin 100 → Bool, S.indicator (fun z ↦ P.real {z}) y) ≤ 1 := by
      rw [← hsum_ind P inferInstance]
      exact measureReal_le_one
    exact hle.trans (by nlinarith [Real.exp_pos (-30)])
  -- Step 3: Arithmetic contradiction
  have hexp_term : Real.exp εp * Q.real S ≤ Real.exp (-9) := by
    calc Real.exp εp * Q.real S
        ≤ Real.exp 21 * Real.exp (-30) :=
          mul_le_mul (Real.exp_le_exp.2 hεp_lt.le) hQS_le measureReal_nonneg (Real.exp_nonneg 21)
      _ = Real.exp (-9) := by rw [← Real.exp_add]; norm_num
  have hexp_neg2 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num),
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith
  have hexp_neg9 : Real.exp (-9) < 1 / 7 :=
    (Real.exp_strictMono (by norm_num : (-9 : ℝ) < -2)).trans hexp_neg2
  linarith

end FirstApproach

/-! ### Concrete Witness on VMF Stationary Optimization -/

section NonVacuityWitness

/-- Concrete witness: at $p = 2$, $\kappa = 1$, and
$\varepsilon = 1 < 2$, the VMF privacy curve `vmfRdpDelta 2 1 1` is strictly convex on
$(1, \infty)$ and admits a unique stationary global minimizer $\alpha^* > 1$. -/
theorem vmfRdpDelta_witness_p2_k1_eps1 :
    StrictConvexOn ℝ (Set.Ioi 1) (vmfRdpDelta 2 1 1) ∧
      ∃! αstar : ℝ, 1 < αstar ∧ vmfRdpDeltaLogDeriv 2 1 1 αstar = 0 :=
  ⟨strictConvexOn_vmfRdpDelta le_rfl zero_le_one 1,
    existsUnique_stationary_vmfRdpDelta le_rfl zero_lt_one (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2502_04045
