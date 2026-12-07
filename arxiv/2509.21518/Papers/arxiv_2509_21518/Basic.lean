module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "Some series equivalent to
   the extended Riemann hypothesis for Dedekind zeta functions", arXiv:2509.21518 (v3),
   https://arxiv.org/abs/2509.21518. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.Meromorphic.Continuation
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# The Modified Completed Dedekind Zeta Function $\mathscr{X}_K$ and its Symmetries

This module defines the paper's completed Dedekind zeta function formula `dedekindXiFormula K`
(shown equal on $\{s \in \mathbb{C} \mid (\forall n : \mathbb{N},\, s \neq -n) \wedge s \neq 1\}$
to the canonical entire `NumberField.dedekindXi K`), the multiplicity `halfZeroOrder K` of the zero
of $\zeta_K$ at $s = 1/2$, and the reduced function $\mathscr{X}_K(s) = (s - 1/2)^{-m} \xi_K(s)$
(`scrX K`), together with its basic analytic properties, simple pole at $s = 1$, trivial-zero
orders, zero-multiplicity correspondence with $\zeta_K$, functional equations
(`dedekindZetaC_one_sub` and `scrX_one_sub`), and real-axis reality of derivatives
`iteratedDeriv_scrX_im_eq_zero`.

## Main declarations

* `Papers.arxiv_2509_21518.dedekindXiFormula`: the explicit Gamma–zeta formula for $\xi_K$ on
  $\{s \in \mathbb{C} \mid (\forall n : \mathbb{N},\, s \neq -n) \wedge s \neq 1\}$.
* `Papers.arxiv_2509_21518.halfZeroOrder`: the vanishing order $m$ of $\zeta_K$ (equivalently
  $\xi_K$) at $s = 1/2$.
* `Papers.arxiv_2509_21518.scrX`: $\mathscr{X}_K(s) = (s - 1/2)^{-m} \xi_K(s)$ extended
  holomorphically across $s = 1/2$.
* `Papers.arxiv_2509_21518.analyticAt_dedekindZetaC`,
  `Papers.arxiv_2509_21518.analyticAt_dedekindZetaC_of_ne_one`,
  `Papers.arxiv_2509_21518.analyticOnNhd_dedekindZetaC_compl_one`,
  `Papers.arxiv_2509_21518.meromorphicOrderAt_dedekindZetaC_one`,
  `Papers.arxiv_2509_21518.analyticOrderNatAt_dedekindZetaC_zero`,
  `Papers.arxiv_2509_21518.analyticOrderNatAt_dedekindZetaC_neg_even`,
  `Papers.arxiv_2509_21518.analyticOrderNatAt_dedekindZetaC_neg_odd`,
  `Papers.arxiv_2509_21518.analyticOrderNatAt_dedekindXi_eq_dedekindZetaC`,
  `Papers.arxiv_2509_21518.halfZeroOrder_eq_analyticOrderNatAt_dedekindZetaC`,
  `Papers.arxiv_2509_21518.nonzeroZeroDivisor_dedekindXi_eq`,
  `Papers.arxiv_2509_21518.nonzeroZeroDivisor_scrX_eq`: analyticity, simple pole at $s = 1$,
  trivial-zero multiplicities, and zero-multiplicity correspondence between $\zeta_K$, $\xi_K$,
  and $\mathscr{X}_K$.
* `Papers.arxiv_2509_21518.differentiable_scrX`, `Papers.arxiv_2509_21518.scrX_half_ne_zero`,
  `Papers.arxiv_2509_21518.scrX_zero_ne_zero`,
  `Papers.arxiv_2509_21518.scrX_eq_zero_iff`,
  `Papers.arxiv_2509_21518.orderLE_scrX_one`.
* `Papers.arxiv_2509_21518.dedekindZetaC_one_sub`: asymmetric functional equation
  $\zeta_K(1 - s) = |\Delta_K|^{s - 1/2} \cos(\pi s / 2)^{r_1 + r_2} \sin(\pi s / 2)^{r_2}
  2^{n(1 - s)} \pi^{-n s} \Gamma(s)^n \zeta_K(s)$ on
  $\{s \in \mathbb{C} \mid (\forall n : \mathbb{N},\, s \neq -n) \wedge s \neq 1\}$.
* `Papers.arxiv_2509_21518.scrX_one_sub`: symmetry $\mathscr{X}_K(1 - s) = \mathscr{X}_K(s)$.
* `Papers.arxiv_2509_21518.iteratedDeriv_scrX_im_eq_zero`: real-valuedness of all derivatives
  $\mathscr{X}_K^{(n)}(x)$ along $x \in \mathbb{R}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.21518v3`, dated
`2025-10-21`):

* Eq. `\eqref{DedekindFunctionalEquation}`: `dedekindZetaC_one_sub`.
* Eq. `\eqref{DedekindXi}`: `dedekindXiFormula`, `dedekindXi_eq_dedekindXiFormula`.
* Section 1 & Section 2 preliminaries (analyticity, simple pole at $s = 1$, trivial-zero
  orders, and definition of $\mathscr{X}_K$): `halfZeroOrder`, `scrX`,
  `analyticAt_dedekindZetaC`, `analyticAt_dedekindZetaC_of_ne_one`,
  `analyticOnNhd_dedekindZetaC_compl_one`, `meromorphicOrderAt_dedekindZetaC_one`,
  `analyticOrderNatAt_dedekindZetaC_zero`, `analyticOrderNatAt_dedekindZetaC_neg_even`,
  `analyticOrderNatAt_dedekindZetaC_neg_odd`, `analyticOrderNatAt_dedekindXi_eq_dedekindZetaC`,
  `halfZeroOrder_eq_analyticOrderNatAt_dedekindZetaC`, `nonzeroZeroDivisor_dedekindXi_eq`,
  `nonzeroZeroDivisor_scrX_eq`, `differentiable_scrX`, `scrX_half_ne_zero`, `scrX_zero_ne_zero`,
  `scrX_eq_zero_iff`, `orderLE_scrX_one`.
* `Lemma \ref{OmegaSymmetry}`: `even_halfZeroOrder`, `scrX_one_sub`.
* `Lemma \ref{RealXiLemma}`: `iteratedDeriv_scrX_im_eq_zero`.

## Formalization notes

None (`arXiv:2509.21518v3`).
-/

public section

open Bornology Complex Filter MeasureTheory NumberField Set TauCeti TauCeti.LFunctions Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2509_21518

section Definitions

variable (K : Type*) [Field K] [NumberField K]

/-- The explicit Gamma–zeta formula for $\xi_K(s)$:
$\frac{1}{2} s(s - 1) |\Delta_K|^{s/2} \pi^{-n s / 2} 2^{(1-s)r_2} \Gamma(s/2)^{r_1}
\Gamma(s)^{r_2} \zeta_K(s)$. -/
@[expose]
noncomputable def dedekindXiFormula (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
    (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * s / 2) *
    (2 : ℂ) ^ ((1 - s) * (InfinitePlace.nrComplexPlaces K : ℂ)) *
    Complex.Gamma (s / 2) ^ InfinitePlace.nrRealPlaces K *
    Complex.Gamma s ^ InfinitePlace.nrComplexPlaces K *
    dedekindZetaC K s

/-- Definitional unfolding of `dedekindXiFormula`. -/
theorem dedekindXiFormula_def (s : ℂ) :
    dedekindXiFormula K s =
      (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * s / 2) *
        (2 : ℂ) ^ ((1 - s) * (InfinitePlace.nrComplexPlaces K : ℂ)) *
        Complex.Gamma (s / 2) ^ InfinitePlace.nrRealPlaces K *
        Complex.Gamma s ^ InfinitePlace.nrComplexPlaces K *
        dedekindZetaC K s :=
  rfl

private lemma dedekindXi_eq_dedekindXiFormula_of_re_pos {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindXi K s = dedekindXiFormula K s := by
  rw [dedekindXi_eq_mul_dedekindZetaC hs0 hs1, dedekindXiFormula_def]
  set r₁ : ℕ := InfinitePlace.nrRealPlaces K
  set r₂ : ℕ := InfinitePlace.nrComplexPlaces K
  set n : ℕ := Module.finrank ℚ K
  have hn : n = r₁ + 2 * r₂ := (InfinitePlace.card_add_two_mul_card_eq_rank K).symm
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓℝ : Gammaℝ s ^ r₁ =
      (Real.pi : ℂ) ^ (-(r₁ : ℂ) * s / 2) * Complex.Gamma (s / 2) ^ r₁ := by
    rw [Gammaℝ_def, mul_pow, ← Complex.cpow_nat_mul]
    congr 2
    ring
  have hΓℂ : Gammaℂ s ^ r₂ =
      (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) * (Real.pi : ℂ) ^ (-(2 * (r₂ : ℂ)) * s / 2) *
        Complex.Gamma s ^ r₂ := by
    rw [Gammaℂ_def, mul_pow, mul_pow, ← Complex.cpow_nat_mul]
    have h2pi_pow : (2 * (Real.pi : ℂ)) ^ ((r₂ : ℂ) * (-s)) =
        (2 : ℂ) ^ ((r₂ : ℂ) * (-s)) * (Real.pi : ℂ) ^ ((r₂ : ℂ) * (-s)) := by
      have harg : (2 : ℂ).arg + (Real.pi : ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
        have h2a : (2 : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
        have hpa : (Real.pi : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg Real.pi_pos.le
        rw [h2a, hpa, add_zero]
        exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      exact Complex.mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le _
    rw [h2pi_pow, show (2 : ℂ) ^ r₂ = (2 : ℂ) ^ (r₂ : ℂ) from (Complex.cpow_natCast 2 r₂).symm]
    have h2_combine : (2 : ℂ) ^ (r₂ : ℂ) * (2 : ℂ) ^ ((r₂ : ℂ) * (-s)) =
        (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) := by
      rw [← Complex.cpow_add _ _ two_ne_zero]
      congr 1
      ring
    have hpi_combine : (Real.pi : ℂ) ^ ((r₂ : ℂ) * (-s)) =
        (Real.pi : ℂ) ^ (-(2 * (r₂ : ℂ)) * s / 2) := by
      congr 1
      ring
    calc (2 : ℂ) ^ (r₂ : ℂ) * ((2 : ℂ) ^ ((r₂ : ℂ) * (-s)) *
            (Real.pi : ℂ) ^ ((r₂ : ℂ) * (-s))) * Complex.Gamma s ^ r₂
        = ((2 : ℂ) ^ (r₂ : ℂ) * (2 : ℂ) ^ ((r₂ : ℂ) * (-s))) *
            (Real.pi : ℂ) ^ ((r₂ : ℂ) * (-s)) * Complex.Gamma s ^ r₂ := by ring
      _ = (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) * (Real.pi : ℂ) ^ (-(2 * (r₂ : ℂ)) * s / 2) *
            Complex.Gamma s ^ r₂ := by rw [h2_combine, hpi_combine]
  have hpi_total : (Real.pi : ℂ) ^ (-(r₁ : ℂ) * s / 2) *
      (Real.pi : ℂ) ^ (-(2 * (r₂ : ℂ)) * s / 2) =
      (Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) := by
    rw [← Complex.cpow_add _ _ hpi0]
    congr 1
    have hn_c : (n : ℂ) = (r₁ : ℂ) + 2 * (r₂ : ℂ) := by exact_mod_cast hn
    rw [hn_c]
    ring
  rw [hΓℝ, hΓℂ]
  calc (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        ((Real.pi : ℂ) ^ (-(r₁ : ℂ) * s / 2) * Complex.Gamma (s / 2) ^ r₁) *
        ((2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) * (Real.pi : ℂ) ^ (-(2 * (r₂ : ℂ)) * s / 2) *
          Complex.Gamma s ^ r₂) * dedekindZetaC K s
      = (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
          ((Real.pi : ℂ) ^ (-(r₁ : ℂ) * s / 2) *
            (Real.pi : ℂ) ^ (-(2 * (r₂ : ℂ)) * s / 2)) *
          (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) *
          Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * dedekindZetaC K s := by ring
    _ = (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
          (Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) *
          (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) *
          Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * dedekindZetaC K s := by
        rw [hpi_total]

/-- The multiplicity $m$ of the zero of $\zeta_K$ (equivalently, of $\xi_K$) at $s = 1/2$. -/
@[expose]
noncomputable def halfZeroOrder : ℕ :=
  analyticOrderNatAt (dedekindXi K) (1 / 2)

/-- Definitional unfolding of `halfZeroOrder`. -/
theorem halfZeroOrder_def :
    halfZeroOrder K = analyticOrderNatAt (dedekindXi K) (1 / 2) :=
  rfl

/-- `halfZeroOrder K = 0` iff `dedekindZetaC K (1 / 2) ≠ 0`. -/
theorem halfZeroOrder_eq_zero_iff :
    halfZeroOrder K = 0 ↔ dedekindZetaC K (1 / 2) ≠ 0 := by
  have han : AnalyticAt ℂ (dedekindXi K) (1 / 2) := differentiable_dedekindXi.analyticAt (1 / 2)
  have hne_top : analyticOrderAt (dedekindXi K) (1 / 2) ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 / 2)
      differentiable_dedekindXi.analyticAt]
    exact dedekindXi_ne_zero_fn
  rw [halfZeroOrder_def, analyticOrderNatAt, ENat.toNat_eq_zero, or_iff_left hne_top,
    han.analyticOrderAt_eq_zero, ne_eq,
    dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero (by norm_num) (by norm_num)]

/-- The modified entire completed Dedekind zeta function
$\mathscr{X}_K(s) = (s - \frac{1}{2})^{-m} \xi_K(s)$, extended across the removable singularity at
$s = 1/2$. -/
@[expose]
noncomputable def scrX (s : ℂ) : ℂ :=
  toMeromorphicNFOn (fun z : ℂ ↦ (z - 1 / 2) ^ (-(halfZeroOrder K : ℤ)) * dedekindXi K z)
    Set.univ s

/-- Definitional unfolding of `scrX`. -/
theorem scrX_def (s : ℂ) :
    scrX K s =
      toMeromorphicNFOn (fun z : ℂ ↦ (z - 1 / 2) ^ (-(halfZeroOrder K : ℤ)) * dedekindXi K z)
        Set.univ s :=
  rfl

end Definitions

section Preliminaries

variable {K : Type*} [Field K] [NumberField K]

private lemma analyticOrderAt_dedekindXi_ne_top (z : ℂ) :
    analyticOrderAt (dedekindXi K) z ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
    differentiable_dedekindXi.analyticAt]
  exact dedekindXi_ne_zero_fn

private lemma meromorphicOrderAt_dedekindXi (z : ℂ) :
    meromorphicOrderAt (dedekindXi K) z = (analyticOrderNatAt (dedekindXi K) z : WithTop ℤ) := by
  rw [(differentiable_dedekindXi.analyticAt z).meromorphicOrderAt_eq, analyticOrderNatAt,
    ← ENat.natCast_toNat (analyticOrderAt_dedekindXi_ne_top z)]
  simp

private lemma meromorphicOrderAt_scrX (z : ℂ) :
    meromorphicOrderAt (scrX K) z =
      if z = 1 / 2 then 0 else (analyticOrderNatAt (dedekindXi K) z : WithTop ℤ) := by
  set m : ℕ := halfZeroOrder K
  set q : ℂ → ℂ := fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ)) * dedekindXi K w
  have hpow_m : MeromorphicOn (fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) Set.univ :=
    fun w _ ↦ ((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow (-(m : ℤ))
  have hqm : MeromorphicOn q Set.univ :=
    hpow_m.mul fun w _ ↦ (differentiable_dedekindXi.analyticAt w).meromorphicAt
  have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) z =
      if z = 1 / 2 then (-(m : ℤ) : WithTop ℤ) else 0 := by
    by_cases hz : z = 1 / 2
    · subst hz
      rw [ite_eq_left rfl]
      have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - 1 / 2) (1 / 2) :=
        analyticAt_id.sub analyticAt_const
      rw [show (fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) = (fun w : ℂ ↦ w - 1 / 2) ^ (-(m : ℤ))
        from rfl, meromorphicOrderAt_zpow hsub_an.meromorphicAt]
      have h1 : meromorphicOrderAt (fun w : ℂ ↦ w - 1 / 2) (1 / 2) = 1 := by
        rw [hsub_an.meromorphicOrderAt_eq]
        simp
      rw [h1]
      simp
    · rw [ite_eq_right hz]
      have han : AnalyticAt ℂ (fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) z :=
        (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hz)
      have hne : (z - 1 / 2) ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ (sub_ne_zero.mpr hz)
      exact han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
  have hscrX_eq : scrX K = toMeromorphicNFOn q Set.univ := funext (scrX_def K)
  rw [hscrX_eq, meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z)]
  have hmul_ord := meromorphicOrderAt_mul
    (f := fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) (g := dedekindXi K) (x := z)
    (hpow_m z (mem_univ z))
    (differentiable_dedekindXi.analyticAt z).meromorphicAt
  change meromorphicOrderAt ((fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) * dedekindXi K) z = _
  rw [hmul_ord, hpow_ord, meromorphicOrderAt_dedekindXi z]
  split_ifs with hz
  · subst hz
    change (-(m : ℤ) : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) = 0
    norm_cast
    omega
  · simp

/-- `scrX K` is complex differentiable on all of `ℂ` (entire). -/
@[fun_prop]
theorem differentiable_scrX : Differentiable ℂ (scrX K) := fun z ↦ by
  have hnf : MeromorphicNFOn (scrX K) Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn _ Set.univ
  have han : AnalyticAt ℂ (scrX K) z :=
    (hnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
      rw [meromorphicOrderAt_scrX z]; split_ifs <;> simp)
  exact han.differentiableAt

/-- `scrX K` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_scrX : AnalyticOnNhd ℂ (scrX K) Set.univ :=
  differentiable_scrX.differentiableOn.analyticOnNhd isOpen_univ

/-- `scrX K` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_scrX : Continuous (scrX K) :=
  differentiable_scrX.continuous

/-- Away from $s = 1/2$, $\mathscr{X}_K(s) = (s - \frac{1}{2})^{-m} \xi_K(s)$. -/
theorem scrX_eq_of_ne_half {s : ℂ} (hs : s ≠ 1 / 2) :
    scrX K s = (s - 1 / 2) ^ (-(halfZeroOrder K : ℤ)) * dedekindXi K s := by
  set m : ℕ := halfZeroOrder K
  set q : ℂ → ℂ := fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ)) * dedekindXi K w
  have hq_an : AnalyticAt ℂ q s :=
    ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hs)).mul
      (differentiable_dedekindXi.analyticAt s)
  have hpow_m : MeromorphicOn (fun w : ℂ ↦ (w - 1 / 2) ^ (-(m : ℤ))) Set.univ :=
    fun w _ ↦ ((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow (-(m : ℤ))
  have hqm : MeromorphicOn q Set.univ :=
    hpow_m.mul fun w _ ↦ (differentiable_dedekindXi.analyticAt w).meromorphicAt
  have hev : scrX K =ᶠ[𝓝[≠] s] q := by
    filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)] with w hw
    exact hw
  exact ((differentiable_scrX.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hq_an.continuousAt).mp hev).eq_of_nhds

/-- Globally, $\xi_K(s) = (s - \frac{1}{2})^m \mathscr{X}_K(s)$ for all $s \in \mathbb{C}$. -/
theorem dedekindXi_eq_pow_mul_scrX (s : ℂ) :
    dedekindXi K s = (s - 1 / 2) ^ halfZeroOrder K * scrX K s := by
  have hev : dedekindXi K =ᶠ[𝓝[≠] s]
      fun z : ℂ ↦ (z - 1 / 2) ^ halfZeroOrder K * scrX K z := by
    have hne : ∀ᶠ z in 𝓝[≠] s, z ≠ 1 / 2 := by
      by_cases hs : s = 1 / 2
      · subst hs; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs)
    filter_upwards [hne] with z hz
    rw [scrX_eq_of_ne_half hz, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (sub_ne_zero.mpr hz),
      add_neg_cancel, zpow_zero, one_mul]
  have hcontR : ContinuousAt (fun z : ℂ ↦ (z - 1 / 2) ^ halfZeroOrder K * scrX K z) s :=
    ((continuousAt_id.sub continuousAt_const).pow _).mul
      differentiable_scrX.continuous.continuousAt
  have heq :=
    (differentiable_dedekindXi.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hcontR).mp hev
  exact heq.eq_of_nhds

/-- When $\zeta_K(\frac{1}{2}) \neq 0$, $\mathscr{X}_K$ coincides identically with $\xi_K$. -/
theorem scrX_eq_dedekindXi_of_ne_zero (h : dedekindZetaC K (1 / 2) ≠ 0) (s : ℂ) :
    scrX K s = dedekindXi K s := by
  have hm0 : halfZeroOrder K = 0 := (halfZeroOrder_eq_zero_iff K).mpr h
  have h1 := dedekindXi_eq_pow_mul_scrX (K := K) s
  rw [hm0, pow_zero, one_mul] at h1
  exact h1.symm

/-- Nonvanishing at the center of symmetry: $\mathscr{X}_K(\frac{1}{2}) \neq 0$. -/
theorem scrX_half_ne_zero : scrX K (1 / 2) ≠ 0 := by
  have hnf : MeromorphicNFOn (scrX K) Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn _ Set.univ
  have h0 : meromorphicOrderAt (scrX K) (1 / 2) = 0 := by
    rw [meromorphicOrderAt_scrX]; simp
  exact (hnf (mem_univ (1 / 2))).meromorphicOrderAt_eq_zero_iff.mp h0

/-- Nonvanishing at $s = 0$: $\mathscr{X}_K(0) \neq 0$. -/
theorem scrX_zero_ne_zero : scrX K 0 ≠ 0 := by
  rw [scrX_eq_of_ne_half (by norm_num)]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) dedekindXi_zero_ne_zero

/-- `scrX K` is not the identically zero function. -/
theorem scrX_ne_zero_fn : scrX K ≠ 0 :=
  fun h ↦ scrX_zero_ne_zero (congrFun h 0)

/-- The zeros of $\mathscr{X}_K$ are precisely the nontrivial zeros of $\zeta_K$ not equal to
$1/2$. -/
theorem scrX_eq_zero_iff (s : ℂ) :
    scrX K s = 0 ↔ s ≠ 1 / 2 ∧ dedekindXi K s = 0 := by
  constructor
  · intro hs
    have hne : s ≠ 1 / 2 := fun h ↦ scrX_half_ne_zero (h ▸ hs)
    refine ⟨hne, ?_⟩
    rw [dedekindXi_eq_pow_mul_scrX s, hs, mul_zero]
  · rintro ⟨hne, hξ⟩
    rw [scrX_eq_of_ne_half hne, hξ, mul_zero]

/-- Characterization of zeros of $\mathscr{X}_K$ directly via `dedekindZetaC K` in the critical
strip. -/
theorem scrX_eq_zero_iff_dedekindZetaC {s : ℂ} :
    scrX K s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ s ≠ 1 / 2 ∧ dedekindZetaC K s = 0 := by
  rw [scrX_eq_zero_iff]
  constructor
  · rintro ⟨hne, hξ⟩
    obtain ⟨hs0, hs1⟩ := re_mem_Ioo_of_dedekindXi_eq_zero hξ
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
    exact ⟨hs0, hs1, hne, (dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 hs_ne1).mp hξ⟩
  · rintro ⟨hs0, hs1, hne, hζ⟩
    have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
    exact ⟨hne, (dedekindXi_eq_zero_iff_dedekindZetaC_eq_zero hs0 hs_ne1).mpr hζ⟩

/-- The analytic vanishing order of `scrX K` at $s \neq 1/2$ equals that of `dedekindXi K`, and
is $0$ at $s = 1/2$. -/
theorem analyticOrderNatAt_scrX (s : ℂ) :
    analyticOrderNatAt (scrX K) s =
      if s = 1 / 2 then 0 else analyticOrderNatAt (dedekindXi K) s := by
  have hm := meromorphicOrderAt_scrX (K := K) s
  rw [(differentiable_scrX.analyticAt s).meromorphicOrderAt_eq] at hm
  have hne_top : analyticOrderAt (scrX K) s ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
      differentiable_scrX.analyticAt]
    exact scrX_ne_zero_fn
  rw [analyticOrderNatAt]
  by_cases hs : s = 1 / 2
  · rw [ite_eq_left hs]
    rw [hs, ite_eq_left rfl] at hm
    have h0 : analyticOrderAt (scrX K) (1 / 2) = 0 := by
      simpa using hm
    rw [hs, h0]
    rfl
  · rw [ite_eq_right hs]
    rw [ite_eq_right hs] at hm
    have hnat : ((analyticOrderAt (scrX K) s).toNat : WithTop ℤ) =
        (analyticOrderNatAt (dedekindXi K) s : WithTop ℤ) := by
      have hcast : (analyticOrderAt (scrX K) s).map Nat.cast =
          ((analyticOrderAt (scrX K) s).toNat : WithTop ℤ) := by
        rw [← ENat.natCast_toNat hne_top]
        simp
      rw [← hcast]
      exact hm
    exact_mod_cast WithTop.coe_inj.mp hnat

/-- `scrX K` has Hadamard growth order at most `1`. -/
theorem orderLE_scrX_one : TauCeti.OrderLE (scrX K) 1 := by
  have hbigO : scrX K =O[cobounded ℂ] dedekindXi K := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm (2 : ℝ)] with s hs2
    have hnorm_ge : 1 ≤ ‖s - 1 / 2‖ := by
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have htri := norm_sub_norm_le s (1 / 2 : ℂ)
      rw [hhalf] at htri
      linarith
    have hs_half : s ≠ 1 / 2 := fun h ↦ by
      rw [h, sub_self, norm_zero] at hnorm_ge
      norm_num at hnorm_ge
    rw [one_mul, scrX_eq_of_ne_half hs_half, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
    have hpow_ge : 1 ≤ ‖s - 1 / 2‖ ^ halfZeroOrder K := one_le_pow₀ hnorm_ge
    have hinv_le : (‖s - 1 / 2‖ ^ halfZeroOrder K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
    calc (‖s - 1 / 2‖ ^ halfZeroOrder K)⁻¹ * ‖dedekindXi K s‖
        ≤ 1 * ‖dedekindXi K s‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      _ = ‖dedekindXi K s‖ := one_mul _
  exact hbigO.orderLE (orderLE_dedekindXi_one K)

private lemma isPreconnected_nonPoleDomain :
    IsPreconnected {s : ℂ | (∀ n : ℕ, s ≠ -(n : ℂ)) ∧ s ≠ 1} := by
  have heq : {s : ℂ | (∀ n : ℕ, s ≠ -(n : ℂ)) ∧ s ≠ 1} =
      (insert (1 : ℂ) (Set.range fun n : ℕ ↦ -(n : ℂ)))ᶜ := by
    ext s
    simp [and_comm, eq_comm]
  rw [heq]
  exact (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
    ((Set.countable_range _).insert 1)).isPreconnected

private lemma analyticAt_const_cpow_of_ne_zero {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w : ℂ ↦ c ^ g w) z := by
  have heq : (fun w : ℂ ↦ c ^ g w) = fun w : ℂ ↦ Complex.exp (Complex.log c * g w) := by
    ext w
    rw [Complex.cpow_def_of_ne_zero hc]
  rw [heq]
  exact (analyticAt_const.mul hg).cexp'

private lemma meromorphicOrderAt_Gamma_cases (z : ℂ) :
    ∃ g : ℤ, (-1 ≤ g ∧ g ≤ 0) ∧ meromorphicOrderAt Complex.Gamma z = g := by
  by_cases hz : ∃ n : ℕ, z = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hz
    exact ⟨-1, by omega, Complex.meromorphicOrderAt_Gamma_neg_nat n⟩
  · exact ⟨0, by omega, Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat (not_exists.mp hz)⟩

private lemma meromorphicOrderAt_dedekindXi_eq (s : ℂ) :
    (analyticOrderNatAt (dedekindXi K) s : WithTop ℤ) =
      (if s = 0 ∨ s = 1 then (1 : WithTop ℤ) else 0) +
        (InfinitePlace.nrRealPlaces K : WithTop ℤ) * meromorphicOrderAt Gammaℝ s +
        (InfinitePlace.nrComplexPlaces K : WithTop ℤ) * meromorphicOrderAt Gammaℂ s +
        meromorphicOrderAt (dedekindZetaC K) s := by
  set r₁ : ℕ := InfinitePlace.nrRealPlaces K
  set r₂ : ℕ := InfinitePlace.nrComplexPlaces K
  let A : ℂ → ℂ := fun z : ℂ ↦
    (1 / 2 : ℂ) * z * (z - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)
  have hd0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hB_an (z : ℂ) :
      AnalyticAt ℂ (fun w : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (w / 2)) z :=
    analyticAt_const_cpow_of_ne_zero hd0 (analyticAt_id.div analyticAt_const (by norm_num))
  have hB_ne (z : ℂ) : (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hd0)
  have hA_an (z : ℂ) : AnalyticAt ℂ A z :=
    (((analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)).mul
      (hB_an z))
  have hA_ord :
      meromorphicOrderAt A s = if s = 0 ∨ s = 1 then (1 : WithTop ℤ) else 0 := by
    by_cases hs0 : s = 0
    · subst hs0
      rw [ite_eq_left (Or.inl rfl)]
      let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (z - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)
      have hg_an : AnalyticAt ℂ g 0 :=
        (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul (hB_an 0)
      have hg_ne : g 0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (hB_ne 0)
      have hA_eq : A = g * fun z : ℂ ↦ z - 0 := by
        ext z
        simp only [A, g, Pi.mul_apply, sub_zero]
        ring
      rw [hA_eq]
      change meromorphicOrderAt (g * fun z : ℂ ↦ z - 0) 0 = 1
      rw [meromorphicOrderAt_mul_of_ne_zero hg_an hg_ne, meromorphicOrderAt_id_sub_const]
    · by_cases hs1 : s = 1
      · subst hs1
        rw [ite_eq_left (Or.inr rfl)]
        let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z * (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)
        have hg_an : AnalyticAt ℂ g 1 :=
          (analyticAt_const.mul analyticAt_id).mul (hB_an 1)
        have hg_ne : g 1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) one_ne_zero) (hB_ne 1)
        have hA_eq : A = g * fun z : ℂ ↦ z - 1 := by
          ext z
          simp only [A, g, Pi.mul_apply]
          ring
        rw [hA_eq]
        change meromorphicOrderAt (g * fun z : ℂ ↦ z - 1) 1 = 1
        rw [meromorphicOrderAt_mul_of_ne_zero hg_an hg_ne, meromorphicOrderAt_id_sub_const]
      · rw [ite_eq_right (not_or.mpr ⟨hs0, hs1⟩)]
        have hA_ne : A s ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) (hB_ne s)
        exact (hA_an s).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hA_ne
  let R : ℂ → ℂ := A * Gammaℝ ^ r₁ * Gammaℂ ^ r₂ * dedekindZetaC K
  have hAm : Meromorphic A := fun z ↦ (hA_an z).meromorphicAt
  have hGmR : Meromorphic (Gammaℝ ^ r₁) := fun z ↦ (TauCeti.meromorphic_Gammaℝ z).pow r₁
  have hGmC : Meromorphic (Gammaℂ ^ r₂) := fun z ↦ (TauCeti.meromorphic_Gammaℂ z).pow r₂
  have hZm : Meromorphic (dedekindZetaC K) :=
    meromorphicOn_univ.mp (TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC K).meromorphicOn
  have hRm : Meromorphic R := ((hAm.mul hGmR).mul hGmC).mul hZm
  have hξm : Meromorphic (dedekindXi K) :=
    fun z ↦ (differentiable_dedekindXi.analyticAt z).meromorphicAt
  have heqOn : EqOn (dedekindXi K) R {z : ℂ | 1 < z.re} := fun z hz ↦ by
    have hz0 : 0 < z.re := zero_lt_one.trans hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    simpa [R, A, Pi.mul_apply, Pi.pow_apply, mul_assoc] using
      dedekindXi_eq_mul_dedekindZetaC (K := K) hz0 hz1
  have hev : dedekindXi K =ᶠ[𝓝[≠] s] R :=
    TauCeti.eventuallyEq_of_meromorphic_of_eqOn_halfPlane hξm hRm heqOn s
  have hR_ord :
      meromorphicOrderAt R s =
        meromorphicOrderAt A s + meromorphicOrderAt (Gammaℝ ^ r₁) s +
          meromorphicOrderAt (Gammaℂ ^ r₂) s + meromorphicOrderAt (dedekindZetaC K) s := by
    change meromorphicOrderAt (((A * Gammaℝ ^ r₁) * Gammaℂ ^ r₂) * dedekindZetaC K) s = _
    rw [meromorphicOrderAt_mul (((hAm s).mul (hGmR s)).mul (hGmC s)) (hZm s),
      meromorphicOrderAt_mul ((hAm s).mul (hGmR s)) (hGmC s),
      meromorphicOrderAt_mul (hAm s) (hGmR s)]
  have hpowR : meromorphicOrderAt (Gammaℝ ^ r₁) s =
      (r₁ : WithTop ℤ) * meromorphicOrderAt Gammaℝ s :=
    meromorphicOrderAt_pow (TauCeti.meromorphic_Gammaℝ s)
  have hpowC : meromorphicOrderAt (Gammaℂ ^ r₂) s =
      (r₂ : WithTop ℤ) * meromorphicOrderAt Gammaℂ s :=
    meromorphicOrderAt_pow (TauCeti.meromorphic_Gammaℂ s)
  calc (analyticOrderNatAt (dedekindXi K) s : WithTop ℤ)
      = meromorphicOrderAt (dedekindXi K) s := (meromorphicOrderAt_dedekindXi s).symm
    _ = meromorphicOrderAt R s := meromorphicOrderAt_congr hev
    _ = meromorphicOrderAt A s + meromorphicOrderAt (Gammaℝ ^ r₁) s +
          meromorphicOrderAt (Gammaℂ ^ r₂) s + meromorphicOrderAt (dedekindZetaC K) s := hR_ord
    _ = (if s = 0 ∨ s = 1 then (1 : WithTop ℤ) else 0) +
          (InfinitePlace.nrRealPlaces K : WithTop ℤ) * meromorphicOrderAt Gammaℝ s +
          (InfinitePlace.nrComplexPlaces K : WithTop ℤ) * meromorphicOrderAt Gammaℂ s +
          meromorphicOrderAt (dedekindZetaC K) s := by rw [hA_ord, hpowR, hpowC]

private lemma meromorphicOrderAt_dedekindZetaC_eq_int (s : ℂ) {g₁ g₂ : ℤ}
    (hg₁ : meromorphicOrderAt Gammaℝ s = g₁) (hg₂ : meromorphicOrderAt Gammaℂ s = g₂) :
    meromorphicOrderAt (dedekindZetaC K) s =
      (((analyticOrderNatAt (dedekindXi K) s : ℤ) -
        (if s = 0 ∨ s = 1 then 1 else 0) -
        (InfinitePlace.nrRealPlaces K : ℤ) * g₁ -
        (InfinitePlace.nrComplexPlaces K : ℤ) * g₂ : ℤ) : WithTop ℤ) := by
  have h := meromorphicOrderAt_dedekindXi_eq (K := K) s
  rw [hg₁, hg₂] at h
  cases hx : meromorphicOrderAt (dedekindZetaC K) s using WithTop.recTopCoe with
  | top =>
    exfalso
    rw [hx] at h
    split_ifs at h with h01
    · change ((analyticOrderNatAt (dedekindXi K) s : ℤ) : WithTop ℤ) =
        ((1 : ℤ) : WithTop ℤ) + _ + _ + ⊤ at h
      simp at h
    · change ((analyticOrderNatAt (dedekindXi K) s : ℤ) : WithTop ℤ) =
        ((0 : ℤ) : WithTop ℤ) + _ + _ + ⊤ at h
      simp at h
  | coe k =>
    rw [hx] at h
    have h_int : (analyticOrderNatAt (dedekindXi K) s : ℤ) =
        (if s = 0 ∨ s = 1 then 1 else 0) +
          (InfinitePlace.nrRealPlaces K : ℤ) * g₁ +
          (InfinitePlace.nrComplexPlaces K : ℤ) * g₂ + k := by
      split_ifs at h ⊢ <;> exact_mod_cast WithTop.coe_inj.mp h
    rw [WithTop.coe_inj]
    omega

private lemma analyticOrderNatAt_eq_of_meromorphicOrderAt_eq {f : ℂ → ℂ} {s : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f s) (hm : meromorphicOrderAt f s = ((m : ℤ) : WithTop ℤ)) :
    analyticOrderNatAt f s = m := by
  have h1 := hf.meromorphicOrderAt_eq
  rw [hm] at h1
  have hne : analyticOrderAt f s ≠ ⊤ := fun htop ↦ by simp [htop] at h1
  rw [← ENat.natCast_toNat hne] at h1
  simp only [ENat.map_natCast, WithTop.coe_inj, Nat.cast_inj] at h1
  exact h1.symm

/-- `dedekindZetaC K` is complex analytic everywhere away from $s = 1$. -/
theorem analyticAt_dedekindZetaC_of_ne_one {s : ℂ} (hs1 : s ≠ 1) :
    AnalyticAt ℂ (dedekindZetaC K) s := by
  refine (TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC K (mem_univ s)
    ).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
  obtain ⟨g₁, ⟨_, hg₁_hi⟩, hg₁_eq⟩ := meromorphicOrderAt_Gamma_cases (s / 2)
  obtain ⟨g₂, ⟨_, hg₂_hi⟩, hg₂_eq⟩ := meromorphicOrderAt_Gamma_cases s
  rw [meromorphicOrderAt_dedekindZetaC_eq_int s
    (by rw [Complex.meromorphicOrderAt_Gammaℝ, hg₁_eq])
    (by rw [Complex.meromorphicOrderAt_Gammaℂ, hg₂_eq])]
  change ((0 : ℤ) : WithTop ℤ) ≤ _
  rw [WithTop.coe_le_coe]
  by_cases hs0 : s = 0
  · subst hs0
    have h0 : meromorphicOrderAt Complex.Gamma 0 = -1 := by
      simpa using Complex.meromorphicOrderAt_Gamma_neg_nat 0
    have hg₁_0 : g₁ = -1 := by
      rw [zero_div, h0] at hg₁_eq
      exact WithTop.coe_inj.mp hg₁_eq.symm
    have hg₂_0 : g₂ = -1 := by
      rw [h0] at hg₂_eq
      exact WithTop.coe_inj.mp hg₂_eq.symm
    have hrank : 1 ≤ InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K := by
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hcard := InfinitePlace.card_add_two_mul_card_eq_rank K
      omega
    rw [hg₁_0, hg₂_0, ite_eq_left (Or.inl rfl)]
    omega
  · rw [ite_eq_right (not_or.mpr ⟨hs0, hs1⟩)]
    have h1 : (InfinitePlace.nrRealPlaces K : ℤ) * g₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hg₁_hi
    have h2 : (InfinitePlace.nrComplexPlaces K : ℤ) * g₂ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hg₂_hi
    linarith [Int.natCast_nonneg (analyticOrderNatAt (dedekindXi K) s)]

/-- `dedekindZetaC K` is complex analytic on $\mathbb{C} \setminus \{1\}$. -/
theorem analyticOnNhd_dedekindZetaC_compl_one :
    AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ :=
  fun _ hs ↦ analyticAt_dedekindZetaC_of_ne_one hs

/-- `dedekindZetaC K` is complex analytic on
$\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s),\; s \neq 1\}$. -/
theorem analyticAt_dedekindZetaC {s : ℂ} (_hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (dedekindZetaC K) s :=
  analyticAt_dedekindZetaC_of_ne_one hs1

/-- `dedekindZetaC K` has a simple pole at $s = 1$. -/
theorem meromorphicOrderAt_dedekindZetaC_one :
    meromorphicOrderAt (dedekindZetaC K) 1 = -1 := by
  have hξ1 : analyticOrderNatAt (dedekindXi K) 1 = 0 := by
    rw [analyticOrderNatAt,
      (differentiable_dedekindXi.analyticAt 1).analyticOrderAt_eq_zero.mpr
        dedekindXi_one_ne_zero]
    simp
  have hΓℝ_1 : meromorphicOrderAt Gammaℝ 1 = (0 : ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℝ]
    exact Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat fun n hn ↦ by
      have hr := congrArg Complex.re hn
      simp at hr
      linarith [show (0 : ℝ) ≤ n by positivity]
  have hΓℂ_1 : meromorphicOrderAt Gammaℂ 1 = (0 : ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℂ]
    exact Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat fun n hn ↦ by
      have hr := congrArg Complex.re hn
      simp at hr
      linarith [show (0 : ℝ) ≤ n by positivity]
  rw [meromorphicOrderAt_dedekindZetaC_eq_int 1 hΓℝ_1 hΓℂ_1, hξ1]
  norm_num

/-- At $s = 0$, `dedekindZetaC K` has a zero of order $r_1 + r_2 - 1$. -/
theorem analyticOrderNatAt_dedekindZetaC_zero :
    analyticOrderNatAt (dedekindZetaC K) 0 =
      InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K - 1 := by
  have hξ0 : analyticOrderNatAt (dedekindXi K) 0 = 0 := by
    rw [analyticOrderNatAt,
      (differentiable_dedekindXi.analyticAt 0).analyticOrderAt_eq_zero.mpr
        dedekindXi_zero_ne_zero]
    simp
  have hΓℝ_0 : meromorphicOrderAt Gammaℝ 0 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℝ, zero_div]
    simpa using Complex.meromorphicOrderAt_Gamma_neg_nat 0
  have hΓℂ_0 : meromorphicOrderAt Gammaℂ 0 = ((-1 : ℤ) : WithTop ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℂ]
    simpa using Complex.meromorphicOrderAt_Gamma_neg_nat 0
  have hrank : 1 ≤ InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K := by
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hcard := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  refine analyticOrderNatAt_eq_of_meromorphicOrderAt_eq
    (analyticAt_dedekindZetaC_of_ne_one (by norm_num)) ?_
  rw [meromorphicOrderAt_dedekindZetaC_eq_int 0 hΓℝ_0 hΓℂ_0, hξ0]
  congr 1
  simp only [true_or, ↓reduceIte, CharP.cast_eq_zero, mul_neg, mul_one, sub_neg_eq_add]
  omega

/-- At each negative even integer $s = -2(k + 1)$, `dedekindZetaC K` has a zero of order
$r_1 + r_2$. -/
theorem analyticOrderNatAt_dedekindZetaC_neg_even (k : ℕ) :
    analyticOrderNatAt (dedekindZetaC K) (-(2 * ((k + 1 : ℕ) : ℂ))) =
      InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K := by
  set s : ℂ := -(2 * ((k + 1 : ℕ) : ℂ))
  have hs_re_lt : s.re < 0 := by
    simp only [s, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, neg_lt_zero]
    positivity
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re_lt
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re_lt; linarith
  have hξs : analyticOrderNatAt (dedekindXi K) s = 0 := by
    rw [analyticOrderNatAt,
      (differentiable_dedekindXi.analyticAt s).analyticOrderAt_eq_zero.mpr
        (dedekindXi_ne_zero_of_re_le_zero hs_re_lt.le)]
    simp
  have hΓℝ_s : meromorphicOrderAt Gammaℝ s = ((-1 : ℤ) : WithTop ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℝ,
      show s / 2 = -((k + 1 : ℕ) : ℂ) by simp only [s]; ring]
    simpa using Complex.meromorphicOrderAt_Gamma_neg_nat (k + 1)
  have hΓℂ_s : meromorphicOrderAt Gammaℂ s = ((-1 : ℤ) : WithTop ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℂ,
      show s = -((2 * (k + 1) : ℕ) : ℂ) by simp only [s]; push_cast; ring]
    simpa using Complex.meromorphicOrderAt_Gamma_neg_nat (2 * (k + 1))
  refine analyticOrderNatAt_eq_of_meromorphicOrderAt_eq
    (analyticAt_dedekindZetaC_of_ne_one hs1) ?_
  rw [meromorphicOrderAt_dedekindZetaC_eq_int s hΓℝ_s hΓℂ_s, hξs,
    ite_eq_right (not_or.mpr ⟨hs0, hs1⟩)]
  congr 1
  push_cast
  ring

/-- At each negative odd integer $s = -(2k + 1)$, `dedekindZetaC K` has a zero of order $r_2$. -/
theorem analyticOrderNatAt_dedekindZetaC_neg_odd (k : ℕ) :
    analyticOrderNatAt (dedekindZetaC K) (-((2 * k + 1 : ℕ) : ℂ)) =
      InfinitePlace.nrComplexPlaces K := by
  set s : ℂ := -((2 * k + 1 : ℕ) : ℂ)
  have hs_re_lt : s.re < 0 := by
    simp only [s, Complex.neg_re, Complex.natCast_re, neg_lt_zero]
    positivity
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re_lt
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re_lt; linarith
  have hξs : analyticOrderNatAt (dedekindXi K) s = 0 := by
    rw [analyticOrderNatAt,
      (differentiable_dedekindXi.analyticAt s).analyticOrderAt_eq_zero.mpr
        (dedekindXi_ne_zero_of_re_le_zero hs_re_lt.le)]
    simp
  have hΓℝ_s : meromorphicOrderAt Gammaℝ s = (0 : ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℝ]
    refine Complex.meromorphicOrderAt_Gamma_of_ne_neg_nat fun n hn ↦ ?_
    have hr := congrArg (fun z : ℂ ↦ (2 : ℝ) * z.re) hn
    simp only [s, Complex.div_ofReal_re, Complex.neg_re, Complex.natCast_re,
      show ((2 : ℂ) : ℂ) = ((2 : ℝ) : ℂ) from rfl] at hr
    have hr2 : (2 * (k : ℝ) + 1) = 2 * (n : ℝ) := by
      push_cast at hr
      linarith
    have hn_nat : 2 * k + 1 = 2 * n := by exact_mod_cast hr2
    omega
  have hΓℂ_s : meromorphicOrderAt Gammaℂ s = ((-1 : ℤ) : WithTop ℤ) := by
    rw [Complex.meromorphicOrderAt_Gammaℂ]
    exact Complex.meromorphicOrderAt_Gamma_neg_nat (2 * k + 1)
  refine analyticOrderNatAt_eq_of_meromorphicOrderAt_eq
    (analyticAt_dedekindZetaC_of_ne_one hs1) ?_
  rw [meromorphicOrderAt_dedekindZetaC_eq_int s hΓℝ_s hΓℂ_s, hξs,
    ite_eq_right (not_or.mpr ⟨hs0, hs1⟩)]
  congr 1
  push_cast
  ring

/-- For $0 < \mathrm{Re}(s)$ and $s \neq 1$, the analytic vanishing order of $\xi_K$ at $s$
equals that of $\zeta_K$ at $s$. -/
theorem analyticOrderNatAt_dedekindXi_eq_dedekindZetaC {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    analyticOrderNatAt (dedekindXi K) s = analyticOrderNatAt (dedekindZetaC K) s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
  let P : ℂ → ℂ := fun z : ℂ ↦
    (1 / 2 : ℂ) * z * (z - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2) *
      Gammaℝ z ^ InfinitePlace.nrRealPlaces K * Gammaℂ z ^ InfinitePlace.nrComplexPlaces K
  have hev : dedekindXi K =ᶠ[𝓝 s] P * dedekindZetaC K := by
    filter_upwards [hU_open.mem_nhds ⟨hs0, hs1⟩] with z hz
    exact dedekindXi_eq_mul_dedekindZetaC hz.1 hz.2
  rw [TauCeti.analyticOrderNatAt_congr hev]
  have hd0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi0 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi0
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)) s := by
    have heq : (fun z : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (z / 2)) =
        fun z : ℂ ↦ Complex.exp (Complex.log (((discr K).natAbs : ℝ) : ℂ) * (z / 2)) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero hd0]
    rw [heq]
    exact (analyticAt_const.mul (analyticAt_id.div analyticAt_const (by norm_num))).cexp'
  have hΓℝ_an : AnalyticAt ℂ Gammaℝ s := by
    have hdiff : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := by
      intro z hz
      have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
        Complex.differentiableAt_Gamma _ fun m h ↦ by
          have hre := congrArg Complex.re h
          simp at hre
          linarith [hz.out]
      have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) z :=
        ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi0))
      have heq : Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
        funext Gammaℝ_def
      rw [heq]
      exact (hcpow.mul (hG.comp z (differentiableAt_id.div_const 2))).differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hs0
  have hΓℂ_an : AnalyticAt ℂ Gammaℂ s := by
    have hdiff : DifferentiableOn ℂ Gammaℂ {z : ℂ | 0 < z.re} := by
      intro z hz
      have hG : DifferentiableAt ℂ Complex.Gamma z :=
        Complex.differentiableAt_Gamma _ fun m h ↦ by
          have hre := congrArg Complex.re h
          simp at hre
          linarith [hz.out]
      have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ ((2 : ℂ) * (Real.pi : ℂ)) ^ (-w)) z :=
        differentiableAt_id.neg.const_cpow (Or.inl h2pi0)
      have heq : Gammaℂ =
          fun w : ℂ ↦ (2 : ℂ) * ((2 : ℂ) * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w :=
        funext Gammaℂ_def
      rw [heq]
      exact (((differentiableAt_const _).mul hcpow).mul hG).differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hs0
  have hP_an : AnalyticAt ℂ P s :=
    ((((((analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)).mul
      hcpow_an).mul (hΓℝ_an.pow _)).mul (hΓℂ_an.pow _)))
  have hs0' : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hΓℂ_ne : Gammaℂ s ≠ 0 := by
    rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi0)))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hP_ne : P s ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0') (sub_ne_zero.mpr hs1)) ?_
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl hd0)
    · exact pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs0)
    · exact pow_ne_zero _ hΓℂ_ne
  have hP_ord : analyticOrderAt P s = 0 := hP_an.analyticOrderAt_eq_zero.mpr hP_ne
  have hP_ne_top : analyticOrderAt P s ≠ ⊤ := by simp [hP_ord]
  have hζ_an : AnalyticAt ℂ (dedekindZetaC K) s := analyticAt_dedekindZetaC hs0 hs1
  have hζ_ne_top : analyticOrderAt (dedekindZetaC K) s ≠ ⊤ := by
    intro htop
    have hζ0 : dedekindZetaC K =ᶠ[𝓝 s] 0 := analyticOrderAt_eq_top.mp htop
    have hξ0 : dedekindXi K =ᶠ[𝓝 s] 0 := by
      filter_upwards [hev, hζ0] with z hz1 hz2
      simp [hz1, hz2]
    exact analyticOrderAt_dedekindXi_ne_top s (analyticOrderAt_eq_top.mpr hξ0)
  rw [analyticOrderNatAt_mul hP_an hζ_an hP_ne_top hζ_ne_top, analyticOrderNatAt, hP_ord]
  simp

/-- `halfZeroOrder K` equals the analytic vanishing order of `dedekindZetaC K` at $s = 1/2$. -/
theorem halfZeroOrder_eq_analyticOrderNatAt_dedekindZetaC :
    halfZeroOrder K = analyticOrderNatAt (dedekindZetaC K) (1 / 2) := by
  rw [halfZeroOrder_def]
  exact analyticOrderNatAt_dedekindXi_eq_dedekindZetaC (by norm_num) (by norm_num)

/-- For every $s \in \mathbb{C}$, `nonzeroZeroDivisor (dedekindXi K) s` equals the analytic
vanishing order of `dedekindZetaC K` at $s$ if $0 < \mathrm{Re}(s) < 1$, and $0$ otherwise. -/
theorem nonzeroZeroDivisor_dedekindXi_eq (s : ℂ) :
    nonzeroZeroDivisor (dedekindXi K) s =
      if 0 < s.re ∧ s.re < 1 then analyticOrderNatAt (dedekindZetaC K) s else 0 := by
  have hm : MeromorphicOn (dedekindXi K) Set.univ :=
    fun z _ ↦ (differentiable_dedekindXi.analyticAt z).meromorphicAt
  have hdiv : nonzeroZeroDivisor (dedekindXi K) s =
      if s = 0 then 0 else analyticOrderNatAt (dedekindXi K) s := by
    rw [Complex.nonzeroZeroDivisor_def, MeromorphicOn.divisor_def]
    simp [hm, mem_univ, meromorphicOrderAt_dedekindXi s]
  rw [hdiv]
  by_cases hstrip : 0 < s.re ∧ s.re < 1
  · rw [ite_eq_left hstrip]
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hstrip
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hstrip
    rw [ite_eq_right hs0]
    exact analyticOrderNatAt_dedekindXi_eq_dedekindZetaC hstrip.1 hs1
  · rw [ite_eq_right hstrip]
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [ite_eq_right hs0]
      have hξ_ne : dedekindXi K s ≠ 0 := fun h ↦ hstrip (re_mem_Ioo_of_dedekindXi_eq_zero h)
      rw [analyticOrderNatAt,
        (differentiable_dedekindXi.analyticAt s).analyticOrderAt_eq_zero.mpr hξ_ne]
      simp

/-- For every $s \in \mathbb{C}$, `nonzeroZeroDivisor (scrX K) s` equals the analytic vanishing
order of `dedekindZetaC K` at $s$ if $0 < \mathrm{Re}(s) < 1$ and $s \neq 1/2$, and $0$
otherwise. -/
theorem nonzeroZeroDivisor_scrX_eq (s : ℂ) :
    nonzeroZeroDivisor (scrX K) s =
      if 0 < s.re ∧ s.re < 1 ∧ s ≠ 1 / 2 then analyticOrderNatAt (dedekindZetaC K) s else 0 := by
  have hdiv : nonzeroZeroDivisor (scrX K) s =
      if s = 0 then 0 else analyticOrderNatAt (scrX K) s :=
    Complex.nonzeroZeroDivisor_eq_ite_analyticOrderNatAt differentiable_scrX s
  rw [hdiv, analyticOrderNatAt_scrX s]
  by_cases hhalf : s = 1 / 2
  · subst hhalf
    simp
  · have hneq : (if s = 0 then 0 else if s =
    1 / 2 then 0 else analyticOrderNatAt (dedekindXi K) s) =
        if s = 0 then 0 else analyticOrderNatAt (dedekindXi K) s := by
      rw [ite_eq_right hhalf]
    have hdivξ : nonzeroZeroDivisor (dedekindXi K) s =
        if s = 0 then 0 else analyticOrderNatAt (dedekindXi K) s := by
      have hmξ : MeromorphicOn (dedekindXi K) Set.univ :=
        fun z _ ↦ (differentiable_dedekindXi.analyticAt z).meromorphicAt
      rw [Complex.nonzeroZeroDivisor_def, MeromorphicOn.divisor_def]
      simp [hmξ, mem_univ, meromorphicOrderAt_dedekindXi s]
    rw [hneq, ← hdivξ, nonzeroZeroDivisor_dedekindXi_eq s]
    by_cases hstrip : 0 < s.re ∧ s.re < 1
    · rw [ite_eq_left hstrip, ite_eq_left ⟨hstrip.1, hstrip.2, hhalf⟩]
    · rw [ite_eq_right hstrip, ite_eq_right (fun h ↦ hstrip ⟨h.1, h.2.1⟩)]

end Preliminaries

/-- `NumberField.dedekindXi K` coincides on $\{s \in \mathbb{C} \mid (\forall n : \mathbb{N},\,
s \neq -n) \wedge s \neq 1\}$ with the paper's explicit formula `dedekindXiFormula K`. -/
theorem dedekindXi_eq_dedekindXiFormula (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (hs1 : s ≠ 1) :
    dedekindXi K s = dedekindXiFormula K s := by
  let U : Set ℂ := {z : ℂ | (∀ n : ℕ, z ≠ -(n : ℂ)) ∧ z ≠ 1}
  have hξ_an : AnalyticOnNhd ℂ (dedekindXi K) U :=
    fun z _ ↦ differentiable_dedekindXi.analyticAt z
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hF_an : AnalyticOnNhd ℂ (dedekindXiFormula K) U := by
    intro z hz
    have hz_half : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm ↦
      hz.1 (2 * m) (by rw [show z = 2 * (z / 2) by ring, hm]; push_cast; ring)
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦
        (1 / 2 : ℂ) * w * (w - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (w / 2)) z :=
      ((analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)).mul
        (analyticAt_const_cpow_of_ne_zero hd0 (analyticAt_id.div analyticAt_const (by norm_num)))
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦
        (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * w / 2)) z :=
      analyticAt_const_cpow_of_ne_zero hpi0
        ((analyticAt_const.mul analyticAt_id).div analyticAt_const (by norm_num))
    have h3 : AnalyticAt ℂ (fun w : ℂ ↦
        (2 : ℂ) ^ ((1 - w) * (InfinitePlace.nrComplexPlaces K : ℂ))) z :=
      analyticAt_const_cpow_of_ne_zero two_ne_zero
        ((analyticAt_const.sub analyticAt_id).mul analyticAt_const)
    have h4 : AnalyticAt ℂ (fun w : ℂ ↦
        Complex.Gamma (w / 2) ^ InfinitePlace.nrRealPlaces K) z :=
      (AnalyticAt.comp (g := Complex.Gamma) (f := fun w : ℂ ↦ w / 2)
        (Complex.analyticAt_Gamma hz_half)
        (analyticAt_id.div analyticAt_const (by norm_num))).pow _
    have h5 : AnalyticAt ℂ (fun w : ℂ ↦
        Complex.Gamma w ^ InfinitePlace.nrComplexPlaces K) z :=
      (Complex.analyticAt_Gamma hz.1).pow _
    have h6 : AnalyticAt ℂ (dedekindZetaC K) z := analyticAt_dedekindZetaC_of_ne_one hz.2
    refine ((((h1.mul h2).mul h3).mul h4).mul h5).mul h6 |>.congr (Eventually.of_forall fun w ↦ ?_)
    exact (dedekindXiFormula_def K w).symm
  have h2U : (2 : ℂ) ∈ U := ⟨fun n h ↦ by
    have hr := congrArg Complex.re h
    simp at hr
    linarith [show (0 : ℝ) ≤ n by positivity], by norm_num⟩
  have hev : dedekindXi K =ᶠ[𝓝 (2 : ℂ)] dedekindXiFormula K := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact dedekindXi_eq_dedekindXiFormula_of_re_pos K (zero_lt_one.trans hw)
      (fun h ↦ by simp [h] at hw)
  exact hξ_an.eqOn_of_preconnected_of_eventuallyEq hF_an isPreconnected_nonPoleDomain h2U hev
    ⟨hs, hs1⟩

section Symmetries

variable {K : Type*} [Field K] [NumberField K]

/-- Every even entire function $g(w) = g(-w)$ has even vanishing order at $0$. -/
private lemma even_analyticOrderNatAt_zero_of_neg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hne : g ≠ 0) (heven : ∀ w : ℂ, g (-w) = g w) :
    Even (analyticOrderNatAt g 0) := by
  have hder_parity : ∀ k : ℕ, Odd k → iteratedDeriv k g 0 = 0 := by
    intro k hk
    have hcomp : iteratedDeriv k (fun z : ℂ ↦ g (-z)) 0 =
        (-1 : ℂ) ^ k * iteratedDeriv k g (-0) := by
      simpa [smul_eq_mul] using iteratedDeriv_comp_neg k g 0
    have heq_fn : (fun z : ℂ ↦ g (-z)) = g := funext heven
    rw [heq_fn, neg_zero, hk.neg_one_pow] at hcomp
    have h2 : (2 : ℂ) * iteratedDeriv k g 0 = 0 := by linear_combination hcomp
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hne_top : analyticOrderAt g 0 ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hg.analyticAt]
    exact hne
  set m : ℕ := analyticOrderNatAt g 0
  have hord : analyticOrderAt g 0 = (m : ℕ∞) := by
    dsimp only [m]
    rw [analyticOrderNatAt, ENat.natCast_toNat hne_top]
  have hnz : iteratedDeriv m g 0 ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hg.analyticAt 0)).mp hord).2
  by_contra hodd
  exact hnz (hder_parity m (Nat.not_even_iff_odd.mp hodd))

/-- The vanishing order $m$ of $\zeta_K$ (equivalently $\xi_K$) at $s = 1/2$ is even. -/
theorem even_halfZeroOrder : Even (halfZeroOrder K) := by
  set g : ℂ → ℂ := fun w : ℂ ↦ dedekindXi K (1 / 2 + w)
  have hg_diff : Differentiable ℂ g :=
    differentiable_dedekindXi.comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)
  have hg_ne : g ≠ 0 := fun h ↦ dedekindXi_zero_ne_zero (K := K) (by
    have h0 : g (-1 / 2) = 0 := congrFun h (-1 / 2)
    dsimp [g] at h0
    rwa [show (1 / 2 : ℂ) + -1 / 2 = 0 by ring] at h0)
  have hg_even : ∀ w : ℂ, g (-w) = g w := fun w ↦ by
    dsimp [g]
    rw [← sub_eq_add_neg, dedekindXi_half_sub]
  have hev_g : Even (analyticOrderNatAt g 0) :=
    even_analyticOrderNatAt_zero_of_neg hg_diff hg_ne hg_even
  have hcomp : analyticOrderAt g 0 = analyticOrderAt (dedekindXi K) (1 / 2) := by
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) + w) 0 :=
      analyticAt_const.add analyticAt_id
    have h1 := analyticOrderAt_comp_of_deriv_ne_zero (f := dedekindXi K) hlin (by simp)
    simpa [g, Function.comp_def] using h1
  have hm_eq : analyticOrderNatAt g 0 = halfZeroOrder K := by
    rw [halfZeroOrder_def, analyticOrderNatAt, analyticOrderNatAt, hcomp]
  rwa [← hm_eq]

private lemma dedekindZetaC_one_sub_of_strip {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    dedekindZetaC K (1 - s) =
      (((discr K).natAbs : ℝ) : ℂ) ^ (s - 1 / 2) *
        Complex.cos (Real.pi * s / 2) ^
          (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) *
        Complex.sin (Real.pi * s / 2) ^ InfinitePlace.nrComplexPlaces K *
        (2 : ℂ) ^ ((Module.finrank ℚ K : ℂ) * (1 - s)) *
        (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * s) *
        Complex.Gamma s ^ Module.finrank ℚ K *
        dedekindZetaC K s := by
  have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
  have h1s_re : 0 < (1 - s).re := by simp; linarith
  have h1s_ne1 : 1 - s ≠ 1 := fun h ↦ hs_ne0 (by linear_combination -h)
  set r₁ : ℕ := InfinitePlace.nrRealPlaces K
  set r₂ : ℕ := InfinitePlace.nrComplexPlaces K
  set n : ℕ := Module.finrank ℚ K
  have hn : n = r₁ + 2 * r₂ := (InfinitePlace.card_add_two_mul_card_eq_rank K).symm
  have hn_c : (n : ℂ) = (r₁ : ℂ) + 2 * (r₂ : ℂ) := by exact_mod_cast hn
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hΓs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hΓ1s_ne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1s_re
  have hΓ1sh_ne : Complex.Gamma ((1 - s) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓsh1_ne : Complex.Gamma (s / 2 + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrefl_s : Complex.Gamma s * Complex.Gamma (1 - s) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
        Complex.cos ((Real.pi : ℂ) * s / 2)) := by
    have h := Complex.Gamma_mul_Gamma_one_sub s
    rw [show (Real.pi : ℂ) * s = 2 * ((Real.pi : ℂ) * s / 2) by ring,
      Complex.sin_two_mul] at h
    exact h
  have hsc_ne : 2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
      Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro h
    rw [h, div_zero] at hrefl_s
    exact mul_ne_zero hΓs_ne hΓ1s_ne hrefl_s
  have hΓs_rep : Complex.Gamma s = Complex.Gamma (1 - s) *
      (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma s ^ 2 / (Real.pi : ℂ)) := by
    apply mul_left_cancel₀ hΓ1s_ne
    calc Complex.Gamma (1 - s) * Complex.Gamma s
        = Complex.Gamma s * Complex.Gamma (1 - s) := by ring
      _ = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
            Complex.cos ((Real.pi : ℂ) * s / 2)) := hrefl_s
      _ = Complex.Gamma (1 - s) * (Complex.Gamma (1 - s) *
            (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) *
              Complex.Gamma s ^ 2 / (Real.pi : ℂ))) := by
          have hsq : Complex.Gamma (1 - s) ^ 2 * Complex.Gamma s ^ 2 =
              ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
                Complex.cos ((Real.pi : ℂ) * s / 2))) ^ 2 := by
            calc Complex.Gamma (1 - s) ^ 2 * Complex.Gamma s ^ 2
                = (Complex.Gamma s * Complex.Gamma (1 - s)) ^ 2 := by ring
              _ = _ := by rw [hrefl_s]
          calc (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
                  Complex.cos ((Real.pi : ℂ) * s / 2))
              = ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
                  Complex.cos ((Real.pi : ℂ) * s / 2))) ^ 2 *
                  (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
                    Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) := by
                field_simp [hpi0, hsc_ne]
            _ = (Complex.Gamma (1 - s) ^ 2 * Complex.Gamma s ^ 2) *
                  (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
                    Complex.cos ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) := by rw [hsq]
            _ = _ := by ring
  have hrefl_h : Complex.Gamma ((1 - s) / 2) * Complex.Gamma (s / 2 + 1 / 2) =
      (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2) := by
    have h := Complex.Gamma_mul_Gamma_one_sub ((1 - s) / 2)
    rw [show (1 : ℂ) - (1 - s) / 2 = s / 2 + 1 / 2 by ring,
      show (Real.pi : ℂ) * ((1 - s) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.sin_pi_div_two_sub] at h
    exact h
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro h
    rw [h, div_zero] at hrefl_h
    exact mul_ne_zero hΓ1sh_ne hΓsh1_ne hrefl_h
  have hdup : Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2) =
      Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((√Real.pi : ℝ) : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring] at h
    exact h
  have hΓsh_rep : Complex.Gamma (s / 2) = Complex.Gamma ((1 - s) / 2) *
      (Complex.cos ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ (1 - s) *
        ((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) * Complex.Gamma s) := by
    apply mul_right_cancel₀ hΓsh1_ne
    calc Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)
        = Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((√Real.pi : ℝ) : ℂ) := hdup
      _ = ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
            (Complex.cos ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ (1 - s) *
              ((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) * Complex.Gamma s) := by
          have h1 : ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
              (Complex.cos ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ (1 - s) *
                ((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) * Complex.Gamma s) =
              (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.cos ((Real.pi : ℂ) * s / 2)) *
                ((Real.pi : ℂ) / (Real.pi : ℂ)) *
                (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((√Real.pi : ℝ) : ℂ)) := by ring
          rw [h1, div_self hcos_ne, div_self hpi0, one_mul, one_mul]
      _ = (Complex.Gamma ((1 - s) / 2) * Complex.Gamma (s / 2 + 1 / 2)) *
            (Complex.cos ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ (1 - s) *
              ((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) * Complex.Gamma s) := by
          rw [hrefl_h]
      _ = _ := by ring
  have hd_split : (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) =
      (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
        (((discr K).natAbs : ℝ) : ℂ) ^ (s - 1 / 2) := by
    rw [← Complex.cpow_add _ _ hd0]
    congr 1
    ring
  have h2_split : (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) * ((2 : ℂ) ^ (1 - s)) ^ r₁ * (2 : ℂ) ^ r₂ =
      (2 : ℂ) ^ ((1 - (1 - s)) * (r₂ : ℂ)) * (2 : ℂ) ^ ((n : ℂ) * (1 - s)) := by
    rw [← Complex.cpow_nat_mul, show (2 : ℂ) ^ r₂ = (2 : ℂ) ^ (r₂ : ℂ) from
      (Complex.cpow_natCast 2 r₂).symm, ← Complex.cpow_add _ _ two_ne_zero,
      ← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
    congr 1
    rw [hn_c]
    ring
  have hsqrt_pi : ((√Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  have hpi_split : (Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) *
      (((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) ^ r₁ * (1 / (Real.pi : ℂ)) ^ r₂ =
      (Real.pi : ℂ) ^ (-(n : ℂ) * (1 - s) / 2) * (Real.pi : ℂ) ^ (-(n : ℂ) * s) := by
    have h1 : ((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) = (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [hsqrt_pi]
      conv_lhs => arg 2; rw [show (Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 : ℂ) by simp]
      rw [← Complex.cpow_sub _ _ hpi0]
      congr 1
      norm_num
    have h2 : (1 : ℂ) / (Real.pi : ℂ) = (Real.pi : ℂ) ^ (-1 : ℂ) := by
      rw [one_div, ← Complex.cpow_neg_one]
    rw [h1, h2, ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul,
      ← Complex.cpow_add _ _ hpi0, ← Complex.cpow_add _ _ hpi0, ← Complex.cpow_add _ _ hpi0]
    congr 1
    rw [hn_c]
    ring
  have hξ := dedekindXi_one_sub (K := K) s
  rw [dedekindXi_eq_dedekindXiFormula_of_re_pos (K := K) h1s_re h1s_ne1,
    dedekindXi_eq_dedekindXiFormula_of_re_pos (K := K) hs0 hs_ne1,
    dedekindXiFormula_def, dedekindXiFormula_def] at hξ
  change (1 / 2 : ℂ) * (1 - s) * (1 - s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
      (Real.pi : ℂ) ^ (-(n : ℂ) * (1 - s) / 2) *
      (2 : ℂ) ^ ((1 - (1 - s)) * (r₂ : ℂ)) *
      Complex.Gamma ((1 - s) / 2) ^ r₁ * Complex.Gamma (1 - s) ^ r₂ * dedekindZetaC K (1 - s) =
    (1 / 2 : ℂ) * s * (s - 1) * (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
      (Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) *
      (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) *
      Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * dedekindZetaC K s at hξ
  have hpref_eq : (1 / 2 : ℂ) * (1 - s) * (1 - s - 1) = (1 / 2 : ℂ) * s * (s - 1) := by ring
  have hpref_ne : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hs_ne0) (sub_ne_zero.mpr hs_ne1)
  rw [hpref_eq] at hξ
  have hξ' : (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
        (Real.pi : ℂ) ^ (-(n : ℂ) * (1 - s) / 2) *
        (2 : ℂ) ^ ((1 - (1 - s)) * (r₂ : ℂ)) *
        Complex.Gamma ((1 - s) / 2) ^ r₁ * Complex.Gamma (1 - s) ^ r₂ * dedekindZetaC K (1 - s) =
      (((discr K).natAbs : ℝ) : ℂ) ^ (s / 2) *
        (Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) *
        (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) *
        Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ * dedekindZetaC K s := by
    apply mul_left_cancel₀ hpref_ne
    simpa only [mul_assoc] using hξ
  have hcommon_ne : (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
      (Real.pi : ℂ) ^ (-(n : ℂ) * (1 - s) / 2) *
      (2 : ℂ) ^ ((1 - (1 - s)) * (r₂ : ℂ)) *
      Complex.Gamma ((1 - s) / 2) ^ r₁ * Complex.Gamma (1 - s) ^ r₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hd0))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi0)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
      (pow_ne_zero _ hΓ1sh_ne))
      (pow_ne_zero _ hΓ1s_ne)
  apply mul_left_cancel₀ hcommon_ne
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hξ']
  have hpow1 : (Complex.cos ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ (1 - s) *
      ((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) * Complex.Gamma s) ^ r₁ =
      Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₁ * ((2 : ℂ) ^ (1 - s)) ^ r₁ *
        (((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) ^ r₁ * Complex.Gamma s ^ r₁ := by
    rw [mul_div_assoc, mul_div_assoc, mul_pow, mul_pow, mul_pow]
  have hpow2 : (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) *
      Complex.Gamma s ^ 2 / (Real.pi : ℂ)) ^ r₂ =
      (2 : ℂ) ^ r₂ * Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₂ *
        Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₂ * (1 / (Real.pi : ℂ)) ^ r₂ *
        (Complex.Gamma s ^ r₂) ^ 2 := by
    rw [div_eq_mul_inv, ← one_div, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm 2 r₂]
    ring
  conv_lhs => rw [hd_split, hΓs_rep, hΓsh_rep, mul_pow, hpow1, mul_pow, hpow2]
  have hΓ_pow : Complex.Gamma s ^ r₁ * (Complex.Gamma s ^ r₂) ^ 2 = Complex.Gamma s ^ n := by
    rw [← pow_mul, ← pow_add, mul_comm r₂ 2, hn]
  have hcos_pow : Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₁ *
      Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₂ =
      Complex.cos ((Real.pi : ℂ) * s / 2) ^ (r₁ + r₂) := by
    rw [← pow_add]
  calc (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
        (((discr K).natAbs : ℝ) : ℂ) ^ (s - 1 / 2) *
        (Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) *
        (2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) *
        (Complex.Gamma ((1 - s) / 2) ^ r₁ *
          (Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₁ * ((2 : ℂ) ^ (1 - s)) ^ r₁ *
            (((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) ^ r₁ * Complex.Gamma s ^ r₁)) *
        (Complex.Gamma (1 - s) ^ r₂ *
          ((2 : ℂ) ^ r₂ * Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₂ *
            Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₂ * (1 / (Real.pi : ℂ)) ^ r₂ *
            (Complex.Gamma s ^ r₂) ^ 2)) *
        dedekindZetaC K s
      = (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((Real.pi : ℂ) ^ (-(n : ℂ) * s / 2) *
            (((√Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) ^ r₁ * (1 / (Real.pi : ℂ)) ^ r₂) *
          ((2 : ℂ) ^ ((1 - s) * (r₂ : ℂ)) * ((2 : ℂ) ^ (1 - s)) ^ r₁ * (2 : ℂ) ^ r₂) *
          Complex.Gamma ((1 - s) / 2) ^ r₁ * Complex.Gamma (1 - s) ^ r₂ *
          ((((discr K).natAbs : ℝ) : ℂ) ^ (s - 1 / 2) *
            (Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₁ *
              Complex.cos ((Real.pi : ℂ) * s / 2) ^ r₂) *
            Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₂ *
            (Complex.Gamma s ^ r₁ * (Complex.Gamma s ^ r₂) ^ 2) *
            dedekindZetaC K s) := by ring
    _ = (((discr K).natAbs : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((Real.pi : ℂ) ^ (-(n : ℂ) * (1 - s) / 2) * (Real.pi : ℂ) ^ (-(n : ℂ) * s)) *
          ((2 : ℂ) ^ ((1 - (1 - s)) * (r₂ : ℂ)) * (2 : ℂ) ^ ((n : ℂ) * (1 - s))) *
          Complex.Gamma ((1 - s) / 2) ^ r₁ * Complex.Gamma (1 - s) ^ r₂ *
          ((((discr K).natAbs : ℝ) : ℂ) ^ (s - 1 / 2) *
            Complex.cos ((Real.pi : ℂ) * s / 2) ^ (r₁ + r₂) *
            Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₂ *
            Complex.Gamma s ^ n *
            dedekindZetaC K s) := by rw [hpi_split, h2_split, hcos_pow, hΓ_pow]
    _ = _ := by ring

/-- **Asymmetric functional equation for $\zeta_K$** on the full non-pole domain
$\{s \in \mathbb{C} \mid (\forall n : \mathbb{N},\, s \neq -n) \wedge s \neq 1\}$:
$$\zeta_K(1 - s) = |\Delta_K|^{s - 1/2} \cos(\pi s / 2)^{r_1 + r_2} \sin(\pi s / 2)^{r_2}
  2^{n(1 - s)} \pi^{-n s} \Gamma(s)^n \zeta_K(s).$$ -/
theorem dedekindZetaC_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (hs1 : s ≠ 1) :
    dedekindZetaC K (1 - s) =
      (((discr K).natAbs : ℝ) : ℂ) ^ (s - 1 / 2) *
        Complex.cos (Real.pi * s / 2) ^
          (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) *
        Complex.sin (Real.pi * s / 2) ^ InfinitePlace.nrComplexPlaces K *
        (2 : ℂ) ^ ((Module.finrank ℚ K : ℂ) * (1 - s)) *
        (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * s) *
        Complex.Gamma s ^ Module.finrank ℚ K *
        dedekindZetaC K s := by
  let U : Set ℂ := {z : ℂ | (∀ n : ℕ, z ≠ -(n : ℂ)) ∧ z ≠ 1}
  let L : ℂ → ℂ := fun z : ℂ ↦ dedekindZetaC K (1 - z)
  let R : ℂ → ℂ := fun z : ℂ ↦
    (((discr K).natAbs : ℝ) : ℂ) ^ (z - 1 / 2) *
      Complex.cos (Real.pi * z / 2) ^
        (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) *
      Complex.sin (Real.pi * z / 2) ^ InfinitePlace.nrComplexPlaces K *
      (2 : ℂ) ^ ((Module.finrank ℚ K : ℂ) * (1 - z)) *
      (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * z) *
      Complex.Gamma z ^ Module.finrank ℚ K *
      dedekindZetaC K z
  have hL_an : AnalyticOnNhd ℂ L U := by
    intro z hz
    have h1z : 1 - z ≠ 1 := fun h ↦ hz.1 0 (by simpa using sub_eq_self.mp h)
    exact AnalyticAt.comp (g := dedekindZetaC K) (f := fun w : ℂ ↦ 1 - w)
      (analyticAt_dedekindZetaC_of_ne_one h1z) (analyticAt_const.sub analyticAt_id)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd0 : (((discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)))
  have hR_an : AnalyticOnNhd ℂ R U := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (((discr K).natAbs : ℝ) : ℂ) ^ (w - 1 / 2)) z :=
      analyticAt_const_cpow_of_ne_zero hd0 (analyticAt_id.sub analyticAt_const)
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦
        Complex.cos (Real.pi * w / 2) ^
          (InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K)) z :=
      ((Complex.differentiable_cos.comp
        (((differentiable_const (Real.pi : ℂ)).mul differentiable_id).div_const 2)).pow _
        ).analyticAt z
    have h3 : AnalyticAt ℂ (fun w : ℂ ↦
        Complex.sin (Real.pi * w / 2) ^ InfinitePlace.nrComplexPlaces K) z :=
      ((Complex.differentiable_sin.comp
        (((differentiable_const (Real.pi : ℂ)).mul differentiable_id).div_const 2)).pow _
        ).analyticAt z
    have h4 : AnalyticAt ℂ (fun w : ℂ ↦
        (2 : ℂ) ^ ((Module.finrank ℚ K : ℂ) * (1 - w))) z :=
      analyticAt_const_cpow_of_ne_zero two_ne_zero
        (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
    have h5 : AnalyticAt ℂ (fun w : ℂ ↦
        (Real.pi : ℂ) ^ (-(Module.finrank ℚ K : ℂ) * w)) z :=
      analyticAt_const_cpow_of_ne_zero hpi0 (analyticAt_const.mul analyticAt_id)
    have h6 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma w ^ Module.finrank ℚ K) z :=
      (Complex.analyticAt_Gamma hz.1).pow _
    have h7 : AnalyticAt ℂ (dedekindZetaC K) z := analyticAt_dedekindZetaC_of_ne_one hz.2
    exact ((((((h1.mul h2).mul h3).mul h4).mul h5).mul h6).mul h7).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hhalf_U : (1 / 2 : ℂ) ∈ U := ⟨fun n h ↦ by
    have hr := congrArg Complex.re h
    simp at hr
    linarith [show (0 : ℝ) ≤ n by positivity], by norm_num⟩
  have hstrip_open : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hhalf_mem : (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    simp
    norm_num
  have hev : L =ᶠ[𝓝 (1 / 2 : ℂ)] R := by
    filter_upwards [hstrip_open.mem_nhds hhalf_mem] with z hz
    exact dedekindZetaC_one_sub_of_strip hz.1 hz.2
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_nonPoleDomain hhalf_U hev
    ⟨hs, hs1⟩

/-- Functional symmetry $\mathscr{X}_K(s) = \mathscr{X}_K(1 - s)$ for all $s \in \mathbb{C}$. -/
theorem scrX_one_sub (s : ℂ) : scrX K (1 - s) = scrX K s := by
  have hev : (fun z : ℂ ↦ scrX K (1 - z)) =ᶠ[𝓝[≠] s] scrX K := by
    have hne : ∀ᶠ z : ℂ in 𝓝[≠] s, z ≠ 1 / 2 := by
      by_cases hs : s = 1 / 2
      · subst hs; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs)
    filter_upwards [hne] with z hz
    have h1z : 1 - z ≠ 1 / 2 := fun h ↦ hz (by linear_combination -h)
    rw [scrX_eq_of_ne_half h1z, scrX_eq_of_ne_half hz, dedekindXi_one_sub]
    have hneg_pow : ((1 - z - 1 / 2 : ℂ)) ^ (-(halfZeroOrder K : ℤ)) =
        (z - 1 / 2) ^ (-(halfZeroOrder K : ℤ)) := by
      have heven : Even (halfZeroOrder K) := even_halfZeroOrder (K := K)
      have hsub : (1 : ℂ) - z - 1 / 2 = -(z - 1 / 2) := by ring
      rw [hsub, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, heven.neg_pow]
    rw [hneg_pow]
  have hcontL : ContinuousAt (fun z : ℂ ↦ scrX K (1 - z)) s :=
    differentiable_scrX.continuous.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  exact ((hcontL.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    differentiable_scrX.continuous.continuousAt).mp hev).eq_of_nhds

/-- Centered symmetry $\mathscr{X}_K(\frac{1}{2} - w) = \mathscr{X}_K(\frac{1}{2} + w)$. -/
theorem scrX_half_sub (w : ℂ) : scrX K (1 / 2 - w) = scrX K (1 / 2 + w) := by
  rw [show (1 / 2 : ℂ) - w = 1 - (1 / 2 + w) by ring, scrX_one_sub]

/-- Consequently, $\mathscr{X}_K'(\frac{1}{2}) = 0$. -/
theorem deriv_scrX_half : deriv (scrX K) (1 / 2) = 0 := by
  have hfun : (fun z : ℂ ↦ scrX K (1 - z)) = scrX K := funext (scrX_one_sub (K := K))
  have h1 : deriv (fun z : ℂ ↦ scrX K (1 - z)) (1 / 2) =
      -deriv (scrX K) (1 - (1 / 2 : ℂ)) :=
    deriv_comp_const_sub (scrX K) 1 (1 / 2)
  rw [hfun, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h1
  have h2 : (2 : ℂ) * deriv (scrX K) (1 / 2) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Schwarz reflection symmetry $\mathscr{X}_K(\overline{s}) = \overline{\mathscr{X}_K(s)}$. -/
theorem scrX_conj (s : ℂ) : scrX K (conj s) = conj (scrX K s) := by
  have hcontL : Continuous (fun z : ℂ ↦ scrX K (conj z)) :=
    differentiable_scrX.continuous.comp Complex.continuous_conj
  have hcontR : Continuous (fun z : ℂ ↦ conj (scrX K z)) :=
    Complex.continuous_conj.comp differentiable_scrX.continuous
  have hev : (fun z : ℂ ↦ scrX K (conj z)) =ᶠ[𝓝[≠] s] fun z : ℂ ↦ conj (scrX K z) := by
    have hne : ∀ᶠ z : ℂ in 𝓝[≠] s, z ≠ 1 / 2 := by
      by_cases hs : s = 1 / 2
      · subst hs; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs)
    filter_upwards [hne] with z hz
    have hcz : conj z ≠ 1 / 2 := fun h ↦ hz (by
      have h1 := congrArg conj h
      simpa [map_ofNat] using h1)
    rw [scrX_eq_of_ne_half hcz, scrX_eq_of_ne_half hz, map_mul, map_zpow₀, map_sub,
      show conj (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [map_ofNat],
      dedekindXi_conj]
  exact ((hcontL.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hcontR.continuousAt).mp hev).eq_of_nhds

/-- For every $n \in \mathbb{N}$ and $s \in \mathbb{C}$,
$\mathscr{X}_K^{(n)}(\overline{s}) = \overline{\mathscr{X}_K^{(n)}(s)}$. -/
theorem iteratedDeriv_scrX_conj (n : ℕ) (s : ℂ) :
    iteratedDeriv n (scrX K) (conj s) = conj (iteratedDeriv n (scrX K) s) := by
  induction n generalizing s with
  | zero => simp [iteratedDeriv_zero, scrX_conj]
  | succ n ih =>
    have hconj_fn : conj ∘ iteratedDeriv n (scrX K) ∘ conj = iteratedDeriv n (scrX K) := by
      ext z
      simp only [Function.comp_apply, ih, Complex.conj_conj]
    rw [iteratedDeriv_succ]
    conv_lhs => rw [← hconj_fn]
    rw [deriv_conj_conj]
    simp only [Function.comp_apply, Complex.conj_conj, ← iteratedDeriv_succ]

/-- For every $n \in \mathbb{N}$ and real $x \in \mathbb{R}$, the $n$-th complex derivative
$\mathscr{X}_K^{(n)}(x)$ is real. -/
theorem iteratedDeriv_scrX_im_eq_zero (n : ℕ) (x : ℝ) :
    (iteratedDeriv n (scrX K) (x : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have h := iteratedDeriv_scrX_conj (K := K) n (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact h.symm

/-- Real-valuedness of $\mathscr{X}_K(x)$ at $x \in \mathbb{R}$. -/
theorem scrX_ofReal_im_eq_zero (x : ℝ) : (scrX K (x : ℂ)).im = 0 := by
  simpa using iteratedDeriv_scrX_im_eq_zero (K := K) 0 x

/-- `deriv (deriv (scrX K)) (1 / 2)` is real. -/
theorem deriv_deriv_scrX_half_im_eq_zero :
    (deriv (deriv (scrX K)) (1 / 2)).im = 0 := by
  have h := iteratedDeriv_scrX_im_eq_zero (K := K) 2 (1 / 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  simpa using h

end Symmetries

end Papers.arxiv_2509_21518
