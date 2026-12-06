module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.FejerKernelBounds
public import Papers.arxiv_2509_12297.FDLift
public import Papers.arxiv_2509_12297.PrimeIndicator
public import Papers.arxiv_2509_12297.PeriodicNormalizer
public import PaperLib.NumberTheory.LSeries.DirichletEta.Series

import PaperLib.Analysis.Fourier.PaleyWienerEntire
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# The Alternating Regime $q = -1$, Dirichlet Eta Bridge, and 2-Adic Geometry

Formalizes Sections 6.1--6.2 (`sec:qminus1-eta`, `subsec:struct-qminus1`) and Appendix G
(`app:q-negative`: `prop:qminus1-entire-sym`, `prop:qminus1-dirichlet`) of `arXiv:2509.12297v1`
(`fejer_kernel_lift.tex`), covering the Abel-damped alternating
regime $q = -1$.

## Main declarations

* `abelFejerSum`, `abelPrimeIndicator`, `abelSharpIndicator`, `altFejerSum`, `altPrimeIndicator`,
  `altSharpIndicator`: Abel-damped superpositions and locally uniform limits as $r \uparrow 1$,
  entirety, and imaginary-axis reflection symmetry (`prop:qminus1-entire-sym`).
* `LSeries_altFejerSum_ge_two`, `LSeries_altPrimeIndicator_ge_two`,
  `one_sub_dirichletEta_one_ne_zero`: Dirichlet series in terms of $\zeta(s)$ and $1 - \eta(s)$
  (`prop:qminus1-dirichlet`) and nonvanishing at $s = 1$ (`cor:qminus1-s1`).
* `altOp`, `evenSeq`, `LSeries_altOp`, `LSeries_fdLift_altOp`: alternation operator $\mathcal{A}$
  and 2-adic split (`prop:alternation-operator`).
* `altPrimeIndicator_eq_zero_of_prime` (`lem:qminus1-prime-zero`), `altFejerTerm_two_mul`
  (`lem:dyadic-cascade`), `altSharpIndicator_eq_zero_imp_exists_intCast`
  (`thm:qminus1-no-offinteger`), and `altPrimeIndicator_natCast_eq_zero_iff` /
  `altSharpIndicator_natCast_eq_zero_iff` (`lem:qminus1-integer-zeros`).

## Source correspondence (`arXiv:2509.12297v1`)

* Sections 6.1--6.2 (`sec:qminus1-eta`, `subsec:struct-qminus1`) and Appendix G (`app:q-negative`).

## Formalization Notes

* In Appendix G (`fejer_kernel_lift.tex` L2855), the displayed renormalization limit for
  $\mathfrak{S}(z, -1)$ omits the factor $2$ from L2847 before the series (repaired in
  `altFejerSum`, witnessed at $z = 2$ in `ErrataDetails.lean`).
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology LSeries.notation

/-! ### Alternating Abel Normalization and Definitions -/

/-- Abel-damped Fejér superposition
$\mathfrak{S}_r(z) = 2 \sum_{i \ge 2} (-r)^i \phi_i(z)$. -/
@[expose] noncomputable def abelFejerSum (r : ℝ) (z : ℂ) : ℂ :=
  2 * ∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * fejerTerm z i

/-- Definitional unfolding of `abelFejerSum`. -/
theorem abelFejerSum_def (r : ℝ) (z : ℂ) :
    abelFejerSum r z =
      2 * ∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * fejerTerm z i := rfl

/-- At `r = 0`, the Abel-damped Fejér superposition vanishes identically. -/
@[simp] theorem abelFejerSum_zero (z : ℂ) : abelFejerSum 0 z = 0 := by
  rw [abelFejerSum_def]
  have h0 : ∀ i : ℕ,
      (if i < 2 then (0 : ℂ) else (-((0 : ℝ) : ℂ)) ^ i * fejerTerm z i) = 0 := fun i ↦ by
    split_ifs with hi
    · rfl
    · simp [show i ≠ 0 by omega]
  simp_rw [h0]
  simp

/-- Abel-damped alternating prime indicator
$\mathfrak{F}_r(z) = \mathfrak{S}_r(z) - 2 e^{-\mathrm{i}\pi z}$. -/
@[expose] noncomputable def abelPrimeIndicator (r : ℝ) (z : ℂ) : ℂ :=
  abelFejerSum r z - 2 * Complex.exp (-(π : ℂ) * I * z)

/-- Definitional unfolding of `abelPrimeIndicator`. -/
theorem abelPrimeIndicator_def (r : ℝ) (z : ℂ) :
    abelPrimeIndicator r z = abelFejerSum r z - 2 * Complex.exp (-(π : ℂ) * I * z) := rfl

/-- Abel-damped tangent-matched alternating prime indicator
$\mathfrak{F}^{\sharp}_r(z, -1) =
\mathfrak{S}_r(z) - 2 e^{-\mathrm{i}\pi z}(1 + \mathrm{i}\pi S_1(z))$. -/
@[expose] noncomputable def abelSharpIndicator (r : ℝ) (z : ℂ) : ℂ :=
  abelFejerSum r z -
    2 * Complex.exp (-(π : ℂ) * I * z) * (1 + I * (π : ℂ) * periodicNormalizerC z)

/-- Definitional unfolding of `abelSharpIndicator`. -/
theorem abelSharpIndicator_def (r : ℝ) (z : ℂ) :
    abelSharpIndicator r z =
      abelFejerSum r z -
        2 * Complex.exp (-(π : ℂ) * I * z) * (1 + I * (π : ℂ) * periodicNormalizerC z) := rfl

/-- Renormalized alternating limit $\mathfrak{S}(z, -1) =
2 \sum_{i \ge 2} (-1)^i (\phi_i(z) - \phi_\infty(z)) + \phi_\infty(z)$. -/
@[expose] noncomputable def altFejerSum (z : ℂ) : ℂ :=
  2 * (∑' i : ℕ, if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm z i - fejerInf z)) +
    fejerInf z

/-- Definitional unfolding of `altFejerSum`. -/
theorem altFejerSum_def (z : ℂ) :
    altFejerSum z =
      2 * (∑' i : ℕ, if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm z i - fejerInf z)) +
        fejerInf z := rfl

/-- Alternating prime indicator
$\mathfrak{F}(z, -1) = \mathfrak{S}(z, -1) - 2 e^{-\mathrm{i}\pi z}$. -/
@[expose] noncomputable def altPrimeIndicator (z : ℂ) : ℂ :=
  altFejerSum z - 2 * Complex.exp (-(π : ℂ) * I * z)

/-- Definitional unfolding of `altPrimeIndicator`. -/
theorem altPrimeIndicator_def (z : ℂ) :
    altPrimeIndicator z = altFejerSum z - 2 * Complex.exp (-(π : ℂ) * I * z) := rfl

/-- Tangent-matched alternating prime indicator
$\mathfrak{F}^{\sharp}(z, -1) =
\mathfrak{S}(z, -1) - 2 e^{-\mathrm{i}\pi z}(1 + \mathrm{i}\pi S_1(z))$. -/
@[expose] noncomputable def altSharpIndicator (z : ℂ) : ℂ :=
  altFejerSum z -
    2 * Complex.exp (-(π : ℂ) * I * z) * (1 + I * (π : ℂ) * periodicNormalizerC z)

/-- Definitional unfolding of `altSharpIndicator`. -/
theorem altSharpIndicator_def (z : ℂ) :
    altSharpIndicator z =
      altFejerSum z -
        2 * Complex.exp (-(π : ℂ) * I * z) * (1 + I * (π : ℂ) * periodicNormalizerC z) := rfl

/-- `abelFejerSum r z` expressed as `2 * fdLift` of the damped alternating weights. -/
theorem abelFejerSum_eq_fdLift (r : ℝ) (z : ℂ) :
    abelFejerSum r z = 2 * fdLift (fun i ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) z := by
  rw [abelFejerSum_def, fdLift_def]
  congr 1
  refine tsum_congr fun i ↦ ?_
  split_ifs <;> simp

private lemma summable_norm_abelWeight_succ {r : ℝ} (hr : |r| < 1) :
    Summable (fun i : ℕ ↦ ‖(fun j : ℕ ↦ if j < 2 then (0 : ℂ) else (-(r : ℂ)) ^ j) (i + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).comp_injective Nat.succ_injective)
  dsimp only [Function.comp_apply]
  split_ifs
  · rw [norm_zero]; exact pow_nonneg (abs_nonneg r) _
  · simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Entireness of `abelFejerSum r` for `|r| < 1`. -/
theorem differentiable_abelFejerSum {r : ℝ} (hr : |r| < 1) :
    Differentiable ℂ (abelFejerSum r) := by
  have hfn : abelFejerSum r =
      fun z ↦ 2 * fdLift (fun i ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) z :=
    funext (abelFejerSum_eq_fdLift r)
  have hfd : Differentiable ℂ (fdLift (fun i ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i)) :=
    differentiable_fdLift (summable_norm_abelWeight_succ hr)
  rw [hfn]
  exact hfd.const_mul 2

/-- Entireness of `abelPrimeIndicator r` for `|r| < 1`. -/
theorem differentiable_abelPrimeIndicator {r : ℝ} (hr : |r| < 1) :
    Differentiable ℂ (abelPrimeIndicator r) := by
  have hfn : abelPrimeIndicator r =
      fun z ↦ abelFejerSum r z - 2 * Complex.exp (-(π : ℂ) * I * z) :=
    funext (abelPrimeIndicator_def r)
  rw [hfn]
  exact (differentiable_abelFejerSum hr).sub (by fun_prop)

/-- Entireness of `abelSharpIndicator r` for `|r| < 1`. -/
theorem differentiable_abelSharpIndicator {r : ℝ} (hr : |r| < 1) :
    Differentiable ℂ (abelSharpIndicator r) := by
  have hfn : abelSharpIndicator r = fun z ↦
      abelFejerSum r z -
        2 * Complex.exp (-(π : ℂ) * I * z) * (1 + I * (π : ℂ) * periodicNormalizerC z) :=
    funext (abelSharpIndicator_def r)
  rw [hfn]
  refine (differentiable_abelFejerSum hr).sub ((by fun_prop : Differentiable ℂ
      (fun z ↦ 2 * Complex.exp (-(π : ℂ) * I * z))).mul ?_)
  exact (differentiable_const 1).add
    ((differentiable_const (I * (π : ℂ))).mul differentiable_periodicNormalizerC)

/-! ### Renormalized Convergence, Entireness, and Symmetry (`prop:qminus1-entire-sym`) -/

private lemma summable_one_div_nat_sq : Summable (fun i : ℕ ↦ 1 / (i : ℝ) ^ 2) := by
  simp [one_div]

private lemma eventually_Ioo_zero_one : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo 0 1 :=
  inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin

/-- Absolute summability of the renormalized alternating series in `altFejerSum z`. -/
theorem summable_altFejerSum_term (z : ℂ) :
    Summable (fun i : ℕ ↦
      if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm z i - fejerInf z)) := by
  let C : ℝ := Real.cosh (2 * π * ‖z‖) * (Real.exp (π * ‖z‖) + 1) ^ 2 * (π * ‖z‖) ^ 2
  refine Summable.of_norm_bounded (summable_one_div_nat_sq.mul_left C) fun i ↦ ?_
  split_ifs with hi
  · rw [norm_zero]
    have hC : 0 ≤ C := by dsimp [C]; positivity
    positivity
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one_div]
    exact norm_fejerTerm_sub_fejerInf_le (norm_nonneg z) le_rfl (by omega)

private lemma summable_abel_diff_term {r : ℝ} (hr : |r| < 1) (z : ℂ) :
    Summable (fun i : ℕ ↦
      if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i * (fejerTerm z i - fejerInf z)) := by
  refine (summable_altFejerSum_term z).norm.of_norm_bounded_eventually ?_
  filter_upwards with i
  split_ifs
  · simp
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg r) hr.le)

private lemma summable_abel_inf_term {r : ℝ} (hr : |r| < 1) (z : ℂ) :
    Summable (fun i : ℕ ↦ if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i * fejerInf z) := by
  have hgeom : Summable (fun i : ℕ ↦ |r| ^ i) := summable_geometric_of_lt_one (abs_nonneg r) hr
  refine (hgeom.mul_right ‖fejerInf z‖).of_norm_bounded_eventually ?_
  filter_upwards with i
  split_ifs
  · rw [norm_zero]; positivity
  · simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]

private lemma tsum_abel_geom_ge_two {r : ℝ} (hr : |r| < 1) :
    (∑' i : ℕ, if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i) =
      (r : ℂ) ^ 2 / (1 + (r : ℂ)) := by
  have hnorm : ‖-(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  have hgeom : Summable (fun i : ℕ ↦ (-(r : ℂ)) ^ i) := summable_geometric_of_norm_lt_one hnorm
  have hs : Summable (fun i : ℕ ↦ if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i) := by
    refine hgeom.norm.of_norm_bounded_eventually ?_
    filter_upwards with i
    split_ifs <;> simp
  rw [← hs.sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2, (if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have htail : (fun i : ℕ ↦ if i + 2 < 2 then (0 : ℂ) else (-(r : ℂ)) ^ (i + 2)) =
      fun i : ℕ ↦ (r : ℂ) ^ 2 * (-(r : ℂ)) ^ i := by
    ext i
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), pow_add]
    ring
  rw [hhead, zero_add, htail, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
  ring

private lemma abelFejerSum_sub_altFejerSum {r : ℝ} (hr : |r| < 1) (z : ℂ) :
    abelFejerSum r z - altFejerSum z =
      2 * (∑' i : ℕ, if i < 2 then 0 else
        ((-(r : ℂ)) ^ i - (-1 : ℂ) ^ i) * (fejerTerm z i - fejerInf z)) +
        (2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1) * fejerInf z := by
  have hs1 := summable_abel_diff_term hr z
  have hs2 := summable_abel_inf_term hr z
  have hs3 := summable_altFejerSum_term z
  have hsplit : (∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * fejerTerm z i) =
      (∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * (fejerTerm z i - fejerInf z)) +
        (∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * fejerInf z) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> ring
  have hinf : (∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * fejerInf z) =
      (r : ℂ) ^ 2 / (1 + (r : ℂ)) * fejerInf z := by
    have hmul : (fun i : ℕ ↦ if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i * fejerInf z) =
        fun i : ℕ ↦ (if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i) * fejerInf z := by
      ext i; split_ifs <;> simp
    rw [hmul, tsum_mul_right, tsum_abel_geom_ge_two hr]
  have hdiff : (∑' i : ℕ, if i < 2 then 0 else (-(r : ℂ)) ^ i * (fejerTerm z i - fejerInf z)) -
      (∑' i : ℕ, if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm z i - fejerInf z)) =
      ∑' i : ℕ, if i < 2 then 0 else
        ((-(r : ℂ)) ^ i - (-1 : ℂ) ^ i) * (fejerTerm z i - fejerInf z) := by
    rw [← hs1.tsum_sub hs3]
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> ring
  rw [abelFejerSum_def, altFejerSum_def, hsplit, hinf, ← hdiff]
  ring

/-- Uniform convergence of `abelFejerSum r` to `altFejerSum` on every closed disk `‖z‖ ≤ R`
as `r → 1⁻`. -/
theorem tendstoUniformlyOn_abelFejerSum_closedBall {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun r : ℝ ↦ abelFejerSum r) altFejerSum (𝓝[<] 1)
      (Metric.closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C : ℝ := Real.cosh (2 * π * R) * (Real.exp (π * R) + 1) ^ 2 * (π * R) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f : ℕ → ℝ := fun i ↦ if i < 2 then 0 else C / (i : ℝ) ^ 2
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ by dsimp [f]; split_ifs <;> positivity
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nn
      (fun i ↦ by dsimp [f]; split_ifs <;> [positivity; rw [mul_one_div]])
      (summable_one_div_nat_sq.mul_left C)
  have htail_lim : Tendsto (fun N : ℕ ↦ 2 * ∑' i : ℕ, f (i + N)) atTop (𝓝 0) := by
    have ht := hf_sum.hasSum.tendsto_sum_nat
    have hdiff : Tendsto (fun N : ℕ ↦ 2 * ((∑' i : ℕ, f i) - ∑ i ∈ Finset.range N, f i))
        atTop (𝓝 (2 * ((∑' i : ℕ, f i) - ∑' i : ℕ, f i))) :=
      (tendsto_const_nhds.sub ht).const_mul 2
    rw [sub_self, mul_zero] at hdiff
    refine hdiff.congr fun N ↦ ?_
    rw [← hf_sum.sum_add_tsum_nat_add N]; ring
  have hN_ev : ∀ᶠ N : ℕ in atTop, 2 * ∑' i : ℕ, f (i + N) < ε / 3 :=
    htail_lim (gt_mem_nhds (by linarith))
  obtain ⟨N, hN, _hN_ge⟩ := (hN_ev.and (eventually_ge_atTop 2)).exists
  let S_N : ℝ := 2 * ∑ i ∈ Finset.range N, f i
  let M : ℝ := (Real.exp (π * R)) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hhead_lim : Tendsto (fun r : ℝ ↦ (1 - r ^ N) * S_N) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (((by fun_prop : Continuous fun r : ℝ ↦ (1 - r ^ N) * S_N).tendsto 1).mono_left
      nhdsWithin_le_nhds)
  have hcorr_lim : Tendsto (fun r : ℝ ↦ ‖2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1‖ * M)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hden : (1 : ℂ) + ((1 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hc : ContinuousAt (fun r : ℝ ↦ ‖2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1‖ * M) 1 := by
      fun_prop (disch := exact hden)
    have hval : ‖2 * ((1 : ℝ) : ℂ) ^ 2 / (1 + ((1 : ℝ) : ℂ)) - 1‖ * M = 0 := by norm_num
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hr_head : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (1 - r ^ N) * S_N < ε / 3 :=
    hhead_lim (gt_mem_nhds (by linarith))
  have hr_corr : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1‖ * M < ε / 3 :=
    hcorr_lim (gt_mem_nhds (by linarith))
  filter_upwards [eventually_Ioo_zero_one, hr_head, hr_corr] with r hr hr1 hr2 z hz
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
  rw [dist_comm, dist_eq_norm, abelFejerSum_sub_altFejerSum hr_abs z]
  let g : ℕ → ℂ := fun i ↦
    if i < 2 then 0 else ((-(r : ℂ)) ^ i - (-1 : ℂ) ^ i) * (fejerTerm z i - fejerInf z)
  have hg_bd : ∀ i : ℕ, ‖g i‖ ≤ (1 - r ^ i) * f i := fun i ↦ by
    dsimp [g, f]
    split_ifs with hi
    · rw [norm_zero, mul_zero]
    · have hpow_le : r ^ i ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      have hfac : (-(r : ℂ)) ^ i - (-1 : ℂ) ^ i = (-1 : ℂ) ^ i * ((r : ℂ) ^ i - 1) := by
        calc (-(r : ℂ)) ^ i - (-1 : ℂ) ^ i
          _ = ((-1 : ℂ) * (r : ℂ)) ^ i - (-1 : ℂ) ^ i := by ring_nf
          _ = (-1 : ℂ) ^ i * (r : ℂ) ^ i - (-1 : ℂ) ^ i := by rw [mul_pow]
          _ = (-1 : ℂ) ^ i * ((r : ℂ) ^ i - 1) := by ring
      have hnorm_fac : ‖(-(r : ℂ)) ^ i - (-1 : ℂ) ^ i‖ = 1 - r ^ i := by
        rw [hfac, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hsub : (r : ℂ) ^ i - 1 = ((r ^ i - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      rw [norm_mul, hnorm_fac]
      exact mul_le_mul_of_nonneg_left (norm_fejerTerm_sub_fejerInf_le hR hzR (by omega))
        (by linarith)
  have hg_sum : Summable g := ((summable_abel_diff_term hr_abs z).sub
    (summable_altFejerSum_term z)).congr fun i ↦ by dsimp [g]; split_ifs <;> ring
  have hf_le_sum : Summable (fun i : ℕ ↦ (1 - r ^ i) * f i) :=
    hf_sum.of_nonneg_of_le (fun i ↦ by
      have hpow : r ^ i ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      exact mul_nonneg (by linarith) (hf_nn i))
      (fun i ↦ mul_le_of_le_one_left (hf_nn i) (by linarith [pow_nonneg hr.1.le i]))
  have htsum_bd : 2 * ‖∑' i : ℕ, g i‖ ≤ (1 - r ^ N) * S_N + 2 * ∑' i : ℕ, f (i + N) := by
    have hnorm_g : ‖∑' i : ℕ, g i‖ ≤
        (∑ i ∈ Finset.range N, (1 - r ^ i) * f i) + ∑' i : ℕ, (1 - r ^ (i + N)) * f (i + N) := by
      rw [← hg_sum.sum_add_tsum_nat_add N]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hg_bd i)
      · exact (norm_tsum_le_tsum_norm (hg_sum.norm.comp_injective
            (add_left_injective N))).trans
          ((hg_sum.norm.comp_injective (add_left_injective N)).tsum_le_tsum
            (fun i ↦ hg_bd (i + N)) (hf_le_sum.comp_injective (add_left_injective N)))
    have hhead_le : 2 * ∑ i ∈ Finset.range N, (1 - r ^ i) * f i ≤ (1 - r ^ N) * S_N := by
      have hsum : ∑ i ∈ Finset.range N, (1 - r ^ i) * f i ≤
          ∑ i ∈ Finset.range N, (1 - r ^ N) * f i := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (hf_nn i)
        linarith [pow_le_pow_of_le_one hr.1.le hr.2.le (Finset.mem_range.mp hi).le]
      calc 2 * ∑ i ∈ Finset.range N, (1 - r ^ i) * f i
        _ ≤ 2 * ∑ i ∈ Finset.range N, (1 - r ^ N) * f i := by linarith
        _ = (1 - r ^ N) * S_N := by dsimp [S_N]; rw [← Finset.mul_sum]; ring
    have htail_le : 2 * ∑' i : ℕ, (1 - r ^ (i + N)) * f (i + N) ≤ 2 * ∑' i : ℕ, f (i + N) := by
      refine mul_le_mul_of_nonneg_left ((hf_le_sum.comp_injective
          (add_left_injective N)).tsum_le_tsum (fun i ↦ mul_le_of_le_one_left (hf_nn _)
          (by linarith [pow_nonneg hr.1.le (i + N)]))
          (hf_sum.comp_injective (add_left_injective N))) (by norm_num)
    linarith
  have hinf_bd : ‖(2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1) * fejerInf z‖ ≤
      ‖2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1‖ * M := by
    rw [norm_mul, fejerInf_def, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have him : |((π : ℂ) * z).im| ≤ π * R := by
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hzR) Real.pi_pos.le
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Complex.norm_sinc_le_exp_im ((π : ℂ) * z)).trans (Real.exp_le_exp.mpr him)) 2
  calc ‖2 * (∑' i : ℕ, g i) + (2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1) * fejerInf z‖
    _ ≤ ‖2 * ∑' i : ℕ, g i‖ + ‖(2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1) * fejerInf z‖ :=
        norm_add_le _ _
    _ = 2 * ‖∑' i : ℕ, g i‖ + ‖(2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1) * fejerInf z‖ := by
        rw [norm_mul, Complex.norm_ofNat]
    _ ≤ ((1 - r ^ N) * S_N + 2 * ∑' i : ℕ, f (i + N)) +
          ‖2 * (r : ℂ) ^ 2 / (1 + (r : ℂ)) - 1‖ * M := add_le_add htsum_bd hinf_bd
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Locally uniform convergence of `abelFejerSum r` to `altFejerSum` on `ℂ` as `r → 1⁻`
(`prop:qminus1-entire-sym`). -/
theorem tendsto_abelFejerSum_locallyUniformly :
    TendstoLocallyUniformly (fun r : ℝ ↦ abelFejerSum r) altFejerSum (𝓝[<] 1) := by
  rw [← tendstoLocallyUniformlyOn_univ]
  have huniv : (⋃ n : ℕ, Metric.ball (0 : ℂ) (n : ℝ)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    exact exists_nat_gt ‖z‖
  rw [← huniv]
  refine tendstoLocallyUniformlyOn_iUnion (fun _ ↦ Metric.isOpen_ball) fun n ↦ ?_
  exact ((tendstoUniformlyOn_abelFejerSum_closedBall n.cast_nonneg).mono
    Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn

/-- Locally uniform convergence of `abelPrimeIndicator r` to `altPrimeIndicator` on `ℂ` as
`r → 1⁻` (`prop:qminus1-entire-sym`). -/
theorem tendsto_abelPrimeIndicator_locallyUniformly :
    TendstoLocallyUniformly (fun r : ℝ ↦ abelPrimeIndicator r) altPrimeIndicator (𝓝[<] 1) := by
  have h := tendsto_abelFejerSum_locallyUniformly
  rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
  intro ε hε z₀
  obtain ⟨t, ht, hbd⟩ := h ε hε z₀
  refine ⟨t, ht, hbd.mono fun r hr y hy ↦ ?_⟩
  have hdist : dist (altPrimeIndicator y) (abelPrimeIndicator r y) =
      dist (altFejerSum y) (abelFejerSum r y) := by
    rw [dist_eq_norm, dist_eq_norm, altPrimeIndicator_def, abelPrimeIndicator_def]
    ring_nf
  rw [hdist]
  exact hr y hy

/-- Locally uniform convergence of `abelSharpIndicator r` to `altSharpIndicator` on `ℂ` as
`r → 1⁻`. -/
theorem tendsto_abelSharpIndicator_locallyUniformly :
    TendstoLocallyUniformly (fun r : ℝ ↦ abelSharpIndicator r) altSharpIndicator (𝓝[<] 1) := by
  have h := tendsto_abelFejerSum_locallyUniformly
  rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
  intro ε hε z₀
  obtain ⟨t, ht, hbd⟩ := h ε hε z₀
  refine ⟨t, ht, hbd.mono fun r hr y hy ↦ ?_⟩
  have hdist : dist (altSharpIndicator y) (abelSharpIndicator r y) =
      dist (altFejerSum y) (abelFejerSum r y) := by
    rw [dist_eq_norm, dist_eq_norm, altSharpIndicator_def, abelSharpIndicator_def]
    ring_nf
  rw [hdist]
  exact hr y hy

/-- Entireness of `altFejerSum` (`prop:qminus1-entire-sym`). -/
theorem differentiable_altFejerSum : Differentiable ℂ altFejerSum := by
  rw [← differentiableOn_univ]
  have hlim := tendstoLocallyUniformlyOn_univ.mpr tendsto_abelFejerSum_locallyUniformly
  refine hlim.differentiableOn ?_ isOpen_univ
  filter_upwards [eventually_Ioo_zero_one] with r hr
  exact (differentiable_abelFejerSum (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩)).differentiableOn

/-- Entireness of `altPrimeIndicator` (`prop:qminus1-entire-sym`). -/
theorem differentiable_altPrimeIndicator : Differentiable ℂ altPrimeIndicator := by
  have hfn : altPrimeIndicator = fun z ↦ altFejerSum z - 2 * Complex.exp (-(π : ℂ) * I * z) :=
    funext altPrimeIndicator_def
  rw [hfn]
  exact differentiable_altFejerSum.sub (by fun_prop)

/-- Entireness of `altSharpIndicator`. -/
theorem differentiable_altSharpIndicator : Differentiable ℂ altSharpIndicator := by
  have hfn : altSharpIndicator = fun z ↦
      altFejerSum z -
        2 * Complex.exp (-(π : ℂ) * I * z) * (1 + I * (π : ℂ) * periodicNormalizerC z) :=
    funext altSharpIndicator_def
  rw [hfn]
  refine differentiable_altFejerSum.sub ((by fun_prop : Differentiable ℂ
      (fun z ↦ 2 * Complex.exp (-(π : ℂ) * I * z))).mul ?_)
  exact (differentiable_const 1).add
    ((differentiable_const (I * (π : ℂ))).mul differentiable_periodicNormalizerC)

private lemma fejerTerm_conj_neg (z : ℂ) (i : ℕ) :
    starRingEnd ℂ (fejerTerm (-starRingEnd ℂ z) i) = fejerTerm z i := by
  rw [fejerTerm_def, map_div₀, map_pow, map_natCast, conj_fejerKernel_neg_conj, ← fejerTerm_def]

private lemma fejerInf_neg (z : ℂ) : fejerInf (-z) = fejerInf z := by
  rw [fejerInf_def, fejerInf_def]
  by_cases hz : z = 0
  · subst hz; simp
  · have hpi : (π : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    have hpin : (π : ℂ) * (-z) ≠ 0 := by rw [mul_neg, neg_ne_zero]; exact hpi
    rw [PaperLib.Complex.sinc_of_ne_zero hpin, PaperLib.Complex.sinc_of_ne_zero hpi, mul_neg,
      Complex.sin_neg]
    ring

private lemma fejerInf_conj_neg (z : ℂ) :
    starRingEnd ℂ (fejerInf (-starRingEnd ℂ z)) = fejerInf z := by
  rw [fejerInf_neg, fejerInf_def, fejerInf_def, map_pow]
  congr 1
  by_cases hz : z = 0
  · subst hz; simp
  · have hpi : (π : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    have hpic : (π : ℂ) * starRingEnd ℂ z ≠ 0 := fun h ↦ hpi (by
      have h0 := congrArg (starRingEnd ℂ) h; simpa using h0)
    rw [PaperLib.Complex.sinc_of_ne_zero hpic, PaperLib.Complex.sinc_of_ne_zero hpi, map_div₀,
      map_mul, Complex.conj_ofReal, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]
    simp

/-- Evenness `altFejerSum (-z) = altFejerSum z`. -/
@[simp] theorem altFejerSum_neg (z : ℂ) : altFejerSum (-z) = altFejerSum z := by
  rw [altFejerSum_def, altFejerSum_def, fejerInf_neg]
  congr 2
  refine tsum_congr fun i ↦ ?_
  split_ifs <;> [rfl; rw [fejerTerm_neg]]

/-- Conjugation symmetry `starRingEnd ℂ (altFejerSum (-starRingEnd ℂ z)) = altFejerSum z`. -/
theorem altFejerSum_conj_neg (z : ℂ) :
    starRingEnd ℂ (altFejerSum (-starRingEnd ℂ z)) = altFejerSum z := by
  rw [altFejerSum_def, altFejerSum_def, map_add, map_mul, map_ofNat, fejerInf_conj_neg]
  have hsum : starRingEnd ℂ (∑' i : ℕ, if i < 2 then 0 else
      (-1 : ℂ) ^ i * (fejerTerm (-starRingEnd ℂ z) i - fejerInf (-starRingEnd ℂ z))) =
      ∑' i : ℕ, if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm z i - fejerInf z) := by
    have hmap := ((summable_altFejerSum_term (-starRingEnd ℂ z)).hasSum.map
      Complex.conjCLE Complex.conjCLE.continuous).tsum_eq.symm
    refine hmap.trans (tsum_congr fun i ↦ ?_)
    dsimp only [Function.comp_apply, Complex.conjCLE_apply]
    split_ifs
    · exact map_zero (starRingEnd ℂ)
    · simp only [map_mul, map_pow, map_neg, map_one, map_sub, fejerTerm_conj_neg,
        fejerInf_conj_neg]
  rw [hsum]

/-- Conjugation symmetry (`prop:qminus1-entire-sym`):
$\overline{\mathfrak{F}(-\overline{z}, -1)} = \mathfrak{F}(z, -1)$ for all $z \in \mathbb{C}$. -/
theorem altPrimeIndicator_conj_neg (z : ℂ) :
    starRingEnd ℂ (altPrimeIndicator (-starRingEnd ℂ z)) = altPrimeIndicator z := by
  rw [altPrimeIndicator_def, altPrimeIndicator_def, map_sub, altFejerSum_conj_neg, map_mul,
    map_ofNat, ← Complex.exp_conj]
  congr 2
  simp [mul_assoc]

/-- Zero symmetry with respect to the imaginary axis (`prop:qminus1-entire-sym`):
$\mathfrak{F}(-\overline{z}, -1) = 0 \iff \mathfrak{F}(z, -1) = 0$. -/
theorem altPrimeIndicator_conj_neg_eq_zero_iff (z : ℂ) :
    altPrimeIndicator (-starRingEnd ℂ z) = 0 ↔ altPrimeIndicator z = 0 := by
  constructor
  · intro h; rw [← altPrimeIndicator_conj_neg z, h, map_zero]
  · intro h; simpa [h] using congrArg (starRingEnd ℂ) (altPrimeIndicator_conj_neg z)

/-- Conjugation symmetry for `altSharpIndicator`:
$\overline{\mathfrak{F}^{\sharp}(-\overline{z}, -1)} = \mathfrak{F}^{\sharp}(z, -1)$ for all
$z \in \mathbb{C}$. -/
theorem altSharpIndicator_conj_neg (z : ℂ) :
    starRingEnd ℂ (altSharpIndicator (-starRingEnd ℂ z)) = altSharpIndicator z := by
  rw [altSharpIndicator_def, altSharpIndicator_def, map_sub, altFejerSum_conj_neg, map_mul,
    map_mul, map_ofNat, ← Complex.exp_conj]
  have hexp : starRingEnd ℂ (-(π : ℂ) * I * (-starRingEnd ℂ z)) = -(π : ℂ) * I * z := by
    simp [mul_assoc]
  have hS1 : starRingEnd ℂ (periodicNormalizerC (-starRingEnd ℂ z)) =
      -periodicNormalizerC z := by
    rw [periodicNormalizerC_def, periodicNormalizerC_def, map_div₀, ← Complex.sin_conj, map_mul,
      map_mul, map_ofNat, Complex.conj_ofReal, map_neg]
    simp [mul_neg, Complex.sin_neg, neg_div]
  have hbr : starRingEnd ℂ (1 + I * (π : ℂ) * periodicNormalizerC (-starRingEnd ℂ z)) =
      1 + I * (π : ℂ) * periodicNormalizerC z := by
    rw [map_add, map_one, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, hS1]; ring
  rw [hexp, hbr]

/-- Zero symmetry of `altSharpIndicator` with respect to the imaginary axis. -/
theorem altSharpIndicator_conj_neg_eq_zero_iff (z : ℂ) :
    altSharpIndicator (-starRingEnd ℂ z) = 0 ↔ altSharpIndicator z = 0 := by
  constructor
  · intro h; rw [← altSharpIndicator_conj_neg z, h, map_zero]
  · intro h; simpa [h] using congrArg (starRingEnd ℂ) (altSharpIndicator_conj_neg z)

/-! ### Integer Evaluations and Dirichlet Series Identities
(`prop:qminus1-dirichlet`, `cor:qminus1-s1`) -/

private lemma cexp_neg_pi_mul_I_mul_natCast (n : ℕ) :
    Complex.exp (-(π : ℂ) * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show -(π : ℂ) * I * (n : ℂ) = (n : ℂ) * (-(π : ℂ) * I) by ring,
    Complex.exp_nat_mul, show -(π : ℂ) * I = -((π : ℂ) * I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma tsum_ite_lt_two_mul_fejerTerm_natCast (w : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (∑' i : ℕ, if i < 2 then 0 else w i * fejerTerm (n : ℂ) i) =
      ∑ d ∈ n.divisors with 2 ≤ d, w d := by
  have hsupp : ∀ i : ℕ, i ∉ n.divisors.filter (fun d ↦ 2 ≤ d) →
      (if i < 2 then (0 : ℂ) else w i * fejerTerm (n : ℂ) i) = 0 := fun i hi ↦ by
    split_ifs with hi2
    · rfl
    · rw [fejerTerm_natCast n (by omega)]
      have hnd : ¬ i ∣ n := fun hd ↦
        hi (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, by omega⟩)
      simp [hnd]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
  have hd2 : ¬ d < 2 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd2), fejerTerm_natCast n (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hd_dvd h), mul_one]

/-- Integer evaluation of `abelFejerSum` at $n \ge 1$. -/
theorem abelFejerSum_natCast (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    abelFejerSum r (n : ℂ) = 2 * ∑ d ∈ n.divisors with 2 ≤ d, (-(r : ℂ)) ^ d := by
  rw [abelFejerSum_def, tsum_ite_lt_two_mul_fejerTerm_natCast _ hn]

/-- At $n = 1$, `abelFejerSum r 1 = 0`. -/
@[simp] theorem abelFejerSum_one (r : ℝ) : abelFejerSum r 1 = 0 := by
  have hfilt : (Nat.divisors 1).filter (fun d ↦ 2 ≤ d) = ∅ := by decide
  rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, abelFejerSum_natCast r le_rfl, hfilt,
    Finset.sum_empty, mul_zero]

/-- Integer evaluation of `altFejerSum` at $n \ge 1$:
$\mathfrak{S}(n, -1) = 2 \sum_{d \mid n,\, d \ge 2} (-1)^d$. -/
theorem altFejerSum_natCast {n : ℕ} (hn : 1 ≤ n) :
    altFejerSum (n : ℂ) = 2 * ∑ d ∈ n.divisors with 2 ≤ d, (-1 : ℂ) ^ d := by
  have hinf : fejerInf (n : ℂ) = 0 := by
    simpa using fejerInf_intCast (n := (n : ℤ)) (Int.natCast_ne_zero.mpr (by omega))
  rw [altFejerSum_def, hinf, add_zero]
  congr 1
  simpa only [sub_zero] using
    tsum_ite_lt_two_mul_fejerTerm_natCast (fun i ↦ (-1 : ℂ) ^ i) hn

/-- At $n = 1$, `altFejerSum 1 = 0`. -/
@[simp] theorem altFejerSum_one : altFejerSum 1 = 0 := by
  have hfilt : (Nat.divisors 1).filter (fun d ↦ 2 ≤ d) = ∅ := by decide
  rw [show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, altFejerSum_natCast le_rfl, hfilt,
    Finset.sum_empty, mul_zero]

/-- Integer matching for `abelSharpIndicator` at integers $m \in \mathbb{Z}$. -/
@[simp] theorem abelSharpIndicator_intCast_eq_abelPrimeIndicator (r : ℝ) (m : ℤ) :
    abelSharpIndicator r (m : ℂ) = abelPrimeIndicator r (m : ℂ) := by
  simp [abelSharpIndicator_def, abelPrimeIndicator_def]

/-- Integer matching for `abelSharpIndicator` at natural numbers $n \in \mathbb{N}$. -/
@[simp] theorem abelSharpIndicator_natCast_eq_abelPrimeIndicator (r : ℝ) (n : ℕ) :
    abelSharpIndicator r (n : ℂ) = abelPrimeIndicator r (n : ℂ) := by
  simp [abelSharpIndicator_def, abelPrimeIndicator_def]

/-- Integer matching for `altSharpIndicator` at integers $m \in \mathbb{Z}$:
$\mathfrak{F}^{\sharp}(m, -1) = \mathfrak{F}(m, -1)$. -/
@[simp] theorem altSharpIndicator_intCast_eq_altPrimeIndicator (m : ℤ) :
    altSharpIndicator (m : ℂ) = altPrimeIndicator (m : ℂ) := by
  simp [altSharpIndicator_def, altPrimeIndicator_def]

/-- Integer matching for `altSharpIndicator` at natural numbers $n \in \mathbb{N}$:
$\mathfrak{F}^{\sharp}(n, -1) = \mathfrak{F}(n, -1)$. -/
@[simp] theorem altSharpIndicator_natCast_eq_altPrimeIndicator (n : ℕ) :
    altSharpIndicator (n : ℂ) = altPrimeIndicator (n : ℂ) := by
  simp [altSharpIndicator_def, altPrimeIndicator_def]

/-- Exact divisor-sum evaluation of `altPrimeIndicator` at integers $n \ge 2$
(`lem:qminus1-integer-zeros` first display):
$\mathfrak{F}(n, -1) = 2 \bigl(\sum_{d \mid n,\, d \ge 2} (-1)^d - (-1)^n\bigr)$. -/
theorem altPrimeIndicator_natCast {n : ℕ} (hn : 2 ≤ n) :
    altPrimeIndicator (n : ℂ) =
      2 * ((∑ d ∈ n.divisors with 2 ≤ d, (-1 : ℂ) ^ d) - (-1 : ℂ) ^ n) := by
  rw [altPrimeIndicator_def, altFejerSum_natCast (by omega), cexp_neg_pi_mul_I_mul_natCast]
  ring

private lemma LSeriesSummable_of_norm_le_card_divisors {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n.divisors.card : ℝ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s := by
  have h11 : LSeriesSummable ((C : ℂ) • ((1 : ℕ → ℂ) ⍟ 1)) s :=
    LSeriesSummable.smul (C : ℂ)
      ((LSeriesSummable_one_iff.mpr hs).convolution (LSeriesSummable_one_iff.mpr hs))
  refine h11.norm.of_norm_bounded_eventually ?_
  filter_upwards with n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hconv : ((1 : ℕ → ℂ) ⍟ 1) n = (n.divisors.card : ℂ) := by
      rw [LSeries.convolution_def]
      dsimp only
      rw [Nat.sum_divisorsAntidiagonal (f := fun d e ↦ (1 : ℕ → ℂ) d * (1 : ℕ → ℂ) e)]
      simp
    rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', norm_div, norm_div,
      Pi.smul_apply, smul_eq_mul, hconv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hf n hn) (norm_nonneg _)

/-- The Dirichlet eta function $\eta(s) = (1 - 2^{1 - s})\zeta(s)$, extended across $s = 1$ by
$\eta(1) = \log 2$. -/
@[expose] noncomputable def dirichletEta (s : ℂ) : ℂ :=
  if s = 1 then (Real.log 2 : ℂ) else (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s

/-- Definitional unfolding of `dirichletEta`. -/
theorem dirichletEta_def (s : ℂ) :
    dirichletEta s = if s = 1 then (Real.log 2 : ℂ) else (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
  rfl

/-- Value of the Dirichlet eta function at $s = 1$: $\eta(1) = \log 2$. -/
@[simp] theorem dirichletEta_one : dirichletEta 1 = (Real.log 2 : ℂ) := by simp [dirichletEta]

/-- Entireness of the Dirichlet eta function $\eta(s)$ on $\mathbb{C}$. -/
theorem differentiable_dirichletEta : Differentiable ℂ dirichletEta := by
  intro s
  by_cases hs : s = 1
  · subst hs
    have hnhd : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    refine (PaperLib.DirichletEta.differentiableOn_tsum_dirichletEtaPairTerm.differentiableAt
      hnhd).congr_of_eventuallyEq ?_
    filter_upwards [hnhd] with z hz
    rw [dirichletEta_def]; split_ifs with hz1
    · subst hz1; exact PaperLib.DirichletEta.tsum_dirichletEtaPairTerm_one.symm
    · exact (PaperLib.DirichletEta.tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta
        hz hz1).symm
  · have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) s :=
      (differentiableAt_const (1 : ℂ)).sub
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow
          (Or.inl (by norm_num)))
    refine (h1.mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hs] with z hz
    simp [dirichletEta_def, Set.mem_compl_singleton_iff.mp hz]

private lemma LSeries_neg_one_pow_add_one_eq_dirichletEta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) s = dirichletEta s := by
  have hs1 : s ≠ 1 := fun h ↦ by subst h; norm_num at hs
  have hs_sum : LSeriesSummable (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ ↦ by simp) hs
  rw [dirichletEta_def, ite_eq_right hs1,
    ← PaperLib.DirichletEta.tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hs,
    LSeries, hs_sum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  simp [PaperLib.DirichletEta.dirichletEtaTerm_def, pow_succ]

private lemma LSeries_neg_one_pow_ge_two {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if n < 2 then 0 else (-1 : ℂ) ^ n) s = 1 - dirichletEta s := by
  have hs_sum : LSeriesSummable (fun n : ℕ ↦ (-1 : ℂ) ^ n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ ↦ by simp) hs
  have hs_delta : LSeriesSummable LSeries.delta s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
    dsimp [LSeries.delta]
    split_ifs <;> norm_num
  have hcongr : LSeries (fun n : ℕ ↦ if n < 2 then 0 else (-1 : ℂ) ^ n) s =
      LSeries ((fun n : ℕ ↦ (-1 : ℂ) ^ n) + LSeries.delta) s := by
    refine LSeries_congr (fun {n} hn0 ↦ ?_) s
    rw [Pi.add_apply]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [LSeries.delta]
    · have hn2 : ¬ n < 2 := by omega
      simp [hn2, LSeries.delta, hn1]
  have hneg : (fun n : ℕ ↦ (-1 : ℂ) ^ n) = -(fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1)) := by
    ext n; simp [pow_succ]
  rw [hcongr, LSeries_add hs_sum hs_delta, hneg, LSeries_neg,
    LSeries_neg_one_pow_add_one_eq_dirichletEta hs, LSeries_delta, Pi.one_apply]
  ring

private lemma LSeries_fdLift_fejer_ge_two {f : ℕ → ℂ} {w : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hw_sum : LSeriesSummable (fun i : ℕ ↦ if i < 2 then 0 else w i) s)
    (hf_eq : ∀ n : ℕ, 1 ≤ n →
      (if n < 2 then (0 : ℂ) else f n) = 2 * ∑ d ∈ n.divisors with 2 ≤ d, w d) :
    LSeries (fun n : ℕ ↦ if n < 2 then 0 else f n) s =
      2 * riemannZeta s * LSeries (fun i : ℕ ↦ if i < 2 then 0 else w i) s := by
  let a : ℕ → ℂ := fun i ↦ if i < 2 then 0 else 2 * w i
  have ha_smul : a = (2 : ℂ) • (fun i : ℕ ↦ if i < 2 then 0 else w i) := by
    ext i; dsimp [a]; split_ifs <;> simp
  have ha_sum : LSeriesSummable a s := by rw [ha_smul]; exact hw_sum.smul 2
  have hcongr : LSeries (fun n : ℕ ↦ if n < 2 then 0 else f n) s =
      LSeries (fun n : ℕ ↦ fdLift a (n : ℂ)) s := by
    refine LSeries_congr (fun {n} hn ↦ ?_) s
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [hf_eq n hn1, fdLift_natCast_of_pos a hn1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [a]
    split_ifs with hd2 hd2' <;> first | omega | rfl
  rw [hcongr, LSeries_fdLift_natCast hs ha_sum, ha_smul, LSeries_smul]
  ring

private lemma LSeriesSummable_indicator_sub {f : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hf : LSeriesSummable (fun n : ℕ ↦ if n < 2 then 0 else f n) s) :
    LSeriesSummable (fun n : ℕ ↦
      if n < 2 then 0 else f n - 2 * Complex.exp (-(π : ℂ) * I * (n : ℂ))) s := by
  have hs_corr : LSeriesSummable (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else 2 * (-1 : ℂ) ^ n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ ↦ by split_ifs <;> simp) hs
  have hfun : ((fun n : ℕ ↦ if n < 2 then (0 : ℂ) else f n) -
      fun n : ℕ ↦ if n < 2 then (0 : ℂ) else 2 * (-1 : ℂ) ^ n) =ᶠ[atTop]
      (fun n : ℕ ↦ if n < 2 then 0 else f n - 2 * Complex.exp (-(π : ℂ) * I * (n : ℂ))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : ¬ n < 2 := by omega
    rw [Pi.sub_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn2), ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
      cexp_neg_pi_mul_I_mul_natCast]
  exact (hf.sub hs_corr).congr' s hfun

private lemma LSeries_indicator_sub {f : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hf : LSeriesSummable (fun n : ℕ ↦ if n < 2 then 0 else f n) s) :
    LSeries (fun n : ℕ ↦
        if n < 2 then 0 else f n - 2 * Complex.exp (-(π : ℂ) * I * (n : ℂ))) s =
      LSeries (fun n : ℕ ↦ if n < 2 then 0 else f n) s - 2 * (1 - dirichletEta s) := by
  have hs_corr : LSeriesSummable (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else 2 * (-1 : ℂ) ^ n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ ↦ by split_ifs <;> simp) hs
  have hcongr : LSeries (fun n : ℕ ↦
        if n < 2 then 0 else f n - 2 * Complex.exp (-(π : ℂ) * I * (n : ℂ))) s =
      LSeries ((fun n : ℕ ↦ if n < 2 then (0 : ℂ) else f n) -
        fun n : ℕ ↦ if n < 2 then (0 : ℂ) else 2 * (-1 : ℂ) ^ n) s := by
    refine LSeries_congr (fun {n} _ ↦ ?_) s
    rw [Pi.sub_apply]
    by_cases hn : n < 2
    · simp only [hn, ↓reduceIte, sub_zero]
    · simp only [hn, ↓reduceIte, cexp_neg_pi_mul_I_mul_natCast]
  have hsmul : (fun n : ℕ ↦ if n < 2 then (0 : ℂ) else 2 * (-1 : ℂ) ^ n) =
      (2 : ℂ) • (fun n : ℕ ↦ if n < 2 then 0 else (-1 : ℂ) ^ n) := by
    ext n
    by_cases hn : n < 2 <;> simp only [hn, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_zero]
  rw [hcongr, LSeries_sub hf hs_corr, hsmul, LSeries_smul, LSeries_neg_one_pow_ge_two hs]

private lemma LSeriesSummable_abelWeight_ge_two {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable (fun i : ℕ ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  split_ifs
  · norm_num
  · rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg r) (abs_lt.mpr ⟨by linarith, hr₁⟩).le

/-- Spectral Dirichlet series identity for `abelFejerSum r` when $0 < r < 1$ and
$\mathrm{Re}(s) > 1$ (`prop:qminus1-dirichlet`). -/
theorem LSeries_abelFejerSum_ge_two {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if n < 2 then 0 else abelFejerSum r (n : ℂ)) s =
      2 * riemannZeta s * LSeries (fun i : ℕ ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) s := by
  refine LSeries_fdLift_fejer_ge_two hs
    (LSeriesSummable_abelWeight_ge_two hr₀ hr₁ hs) fun n hn ↦ ?_
  split_ifs with hn2
  · have : n = 1 := by omega
    subst this
    have hfilt : (Nat.divisors 1).filter (fun d ↦ 2 ≤ d) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, mul_zero]
  · exact abelFejerSum_natCast r hn

/-- Spectral Dirichlet series identity for `abelPrimeIndicator r` when $0 < r < 1$ and
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_abelPrimeIndicator_ge_two {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if n < 2 then 0 else abelPrimeIndicator r (n : ℂ)) s =
      2 * riemannZeta s * LSeries (fun i : ℕ ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) s -
        2 * (1 - dirichletEta s) := by
  have hs_abel : LSeriesSummable (fun n : ℕ ↦ if n < 2 then 0 else abelFejerSum r (n : ℂ)) s := by
    refine LSeriesSummable_of_norm_le_card_divisors (C := 2) (by norm_num) (fun n hn ↦ ?_) hs
    split_ifs
    · simp
    · rw [abelFejerSum_natCast r hn, norm_mul, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsum_bd : ‖∑ d ∈ n.divisors with 2 ≤ d, (-(r : ℂ)) ^ d‖ ≤
          ∑ d ∈ n.divisors with 2 ≤ d, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
        rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg r) (abs_lt.mpr ⟨by linarith, hr₁⟩).le
      refine hsum_bd.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _
  have hcongr : LSeries (fun n : ℕ ↦ if n < 2 then 0 else abelPrimeIndicator r (n : ℂ)) s =
      LSeries (fun n : ℕ ↦ if n < 2 then 0 else
        abelFejerSum r (n : ℂ) - 2 * Complex.exp (-(π : ℂ) * I * (n : ℂ))) s :=
    LSeries_congr (fun {n} _ ↦ by split_ifs <;> [rfl; rw [abelPrimeIndicator_def]]) s
  rw [hcongr, LSeries_indicator_sub hs hs_abel, LSeries_abelFejerSum_ge_two hr₀ hr₁ hs]

private lemma tendsto_LSeries_abelWeight_ge_two {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun r : ℝ ↦ LSeries (fun i : ℕ ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) s)
      (𝓝[<] 1) (𝓝 (1 - dirichletEta s)) := by
  let bound : ℕ → ℝ := fun i ↦ if i < 2 then 0 else 1 / (i : ℝ) ^ s.re
  have h_sum : Summable bound := by
    have h1 : Summable (fun i : ℕ ↦ 1 / (i : ℝ) ^ s.re) := Real.summable_one_div_nat_rpow.mpr hs
    exact h1.of_nonneg_of_le (fun i ↦ by dsimp [bound]; split_ifs <;> positivity)
      (fun i ↦ by dsimp [bound]; split_ifs <;> [positivity; exact le_rfl])
  have h_lim : ∀ i : ℕ, Tendsto
      (fun r : ℝ ↦ LSeries.term (fun k : ℕ ↦ if k < 2 then 0 else (-(r : ℂ)) ^ k) s i)
      (𝓝[<] 1)
      (𝓝 (LSeries.term (fun k : ℕ ↦ if k < 2 then 0 else (-1 : ℂ) ^ k) s i)) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · simp only [LSeries.term_of_ne_zero hi0]
      split_ifs
      · simp
      · have hc : Continuous (fun r : ℝ ↦ (-(r : ℂ)) ^ i / (i : ℂ) ^ s) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h_bd : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ i : ℕ,
      ‖LSeries.term (fun k : ℕ ↦ if k < 2 then 0 else (-(r : ℂ)) ^ k) s i‖ ≤ bound i := by
    refine eventually_Ioo_zero_one.mono fun r hr i ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [bound]
    · simp only [LSeries.term_of_ne_zero hi0, bound]
      split_ifs
      · simp
      · rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hi0)]
        exact div_le_div_of_nonneg_right
          (pow_le_one₀ (abs_nonneg r) (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩).le) (by positivity)
  rw [← LSeries_neg_one_pow_ge_two hs]
  exact tendsto_tsum_of_dominated_convergence h_sum h_lim h_bd

/-- Abel limit of the Dirichlet series of `abelFejerSum r` for $\mathrm{Re}(s) > 1$
(`prop:qminus1-dirichlet`). -/
theorem tendsto_LSeries_abelFejerSum_ge_two {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun r : ℝ ↦ LSeries (fun n : ℕ ↦ if n < 2 then 0 else abelFejerSum r (n : ℂ)) s)
      (𝓝[<] 1) (𝓝 (2 * riemannZeta s * (1 - dirichletEta s))) := by
  refine ((tendsto_LSeries_abelWeight_ge_two hs).const_mul (2 * riemannZeta s)).congr' ?_
  exact eventually_Ioo_zero_one.mono fun r hr ↦ (LSeries_abelFejerSum_ge_two hr.1 hr.2 hs).symm

/-- Abel limit of the Dirichlet series of `abelPrimeIndicator r` for $\mathrm{Re}(s) > 1$
(`prop:qminus1-dirichlet`). -/
theorem tendsto_LSeries_abelPrimeIndicator_ge_two {s : ℂ} (hs : 1 < s.re) :
    Tendsto
      (fun r : ℝ ↦ LSeries (fun n : ℕ ↦ if n < 2 then 0 else abelPrimeIndicator r (n : ℂ)) s)
      (𝓝[<] 1) (𝓝 (2 * (riemannZeta s - 1) * (1 - dirichletEta s))) := by
  have hlim : Tendsto (fun r : ℝ ↦
        2 * riemannZeta s * LSeries (fun i : ℕ ↦ if i < 2 then 0 else (-(r : ℂ)) ^ i) s -
          2 * (1 - dirichletEta s))
      (𝓝[<] 1) (𝓝 (2 * riemannZeta s * (1 - dirichletEta s) - 2 * (1 - dirichletEta s))) :=
    ((tendsto_LSeries_abelWeight_ge_two hs).const_mul (2 * riemannZeta s)).sub tendsto_const_nhds
  rw [show 2 * riemannZeta s * (1 - dirichletEta s) - 2 * (1 - dirichletEta s) =
    2 * (riemannZeta s - 1) * (1 - dirichletEta s) by ring] at hlim
  refine hlim.congr' ?_
  exact eventually_Ioo_zero_one.mono fun r hr ↦
    (LSeries_abelPrimeIndicator_ge_two hr.1 hr.2 hs).symm

/-- Direct Dirichlet series summability for `altFejerSum` when $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_altFejerSum_ge_two {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ if n < 2 then 0 else altFejerSum (n : ℂ)) s := by
  refine LSeriesSummable_of_norm_le_card_divisors (C := 2) (by norm_num) (fun n hn ↦ ?_) hs
  split_ifs
  · simp
  · rw [altFejerSum_natCast hn, norm_mul, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖∑ d ∈ n.divisors with 2 ≤ d, (-1 : ℂ) ^ d‖
      _ ≤ ∑ d ∈ n.divisors with 2 ≤ d, ‖(-1 : ℂ) ^ d‖ := norm_sum_le _ _
      _ = ((n.divisors.filter (fun d ↦ 2 ≤ d)).card : ℝ) := by simp
      _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-- Direct Dirichlet series identity for `altFejerSum` (`prop:qminus1-dirichlet`):
$\sum_{n \ge 2} \mathfrak{S}(n, -1) n^{-s} = 2\zeta(s)(1 - \eta(s))$ for $\mathrm{Re}(s) > 1$. -/
theorem LSeries_altFejerSum_ge_two {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if n < 2 then 0 else altFejerSum (n : ℂ)) s =
      2 * riemannZeta s * (1 - dirichletEta s) := by
  have hw_sum : LSeriesSummable (fun i : ℕ ↦ if i < 2 then 0 else (-1 : ℂ) ^ i) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ ↦ by split_ifs <;> simp) hs
  rw [LSeries_fdLift_fejer_ge_two hs hw_sum fun n hn ↦ ?_, LSeries_neg_one_pow_ge_two hs]
  split_ifs with hn2
  · have : n = 1 := by omega
    subst this
    have hfilt : (Nat.divisors 1).filter (fun d ↦ 2 ≤ d) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, mul_zero]
  · exact altFejerSum_natCast hn

/-- Direct Dirichlet series summability for `altPrimeIndicator` when $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_altPrimeIndicator_ge_two {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ if n < 2 then 0 else altPrimeIndicator (n : ℂ)) s := by
  have h := LSeriesSummable_indicator_sub hs (LSeriesSummable_altFejerSum_ge_two hs)
  refine h.congr' s (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  split_ifs
  · rfl
  · rw [altPrimeIndicator_def]

/-- Direct Dirichlet series identity for `altPrimeIndicator` (`prop:qminus1-dirichlet`):
$\sum_{n \ge 2} \mathfrak{F}(n, -1) n^{-s} = 2(\zeta(s) - 1)(1 - \eta(s))$ for
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_altPrimeIndicator_ge_two {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if n < 2 then 0 else altPrimeIndicator (n : ℂ)) s =
      2 * (riemannZeta s - 1) * (1 - dirichletEta s) := by
  have hcongr : LSeries (fun n : ℕ ↦ if n < 2 then 0 else altPrimeIndicator (n : ℂ)) s =
      LSeries (fun n : ℕ ↦ if n < 2 then 0 else
        altFejerSum (n : ℂ) - 2 * Complex.exp (-(π : ℂ) * I * (n : ℂ))) s :=
    LSeries_congr (fun {n} _ ↦ by split_ifs <;> [rfl; rw [altPrimeIndicator_def]]) s
  rw [hcongr, LSeries_indicator_sub hs (LSeriesSummable_altFejerSum_ge_two hs),
    LSeries_altFejerSum_ge_two hs]
  ring

/-- Entireness of $s \mapsto 1 - \eta(s)$ (`cor:qminus1-s1`). -/
theorem differentiable_one_sub_dirichletEta :
    Differentiable ℂ (fun s ↦ 1 - dirichletEta s) :=
  (differentiable_const 1).sub differentiable_dirichletEta

/-- Nonvanishing at $s = 1$ (`cor:qminus1-s1`): $1 - \eta(1) = 1 - \log 2 \ne 0$. -/
theorem one_sub_dirichletEta_one_ne_zero : 1 - dirichletEta 1 ≠ 0 := by
  rw [dirichletEta_one]
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have hlog_lt : Real.log 2 < 1 :=
    (Real.log_lt_log (by positivity) h2_lt_e).trans_eq (Real.log_exp 1)
  intro h
  have hre := congrArg Complex.re h
  simp only [sub_re, one_re, Complex.ofReal_re, zero_re] at hre
  linarith

/-! ### Alternation Operator and 2-Adic Split (`prop:alternation-operator`) -/

/-- Alternation operator $(\mathcal{A} a)(n) = (-1)^n a(n)$. -/
@[expose] def altOp (a : ℕ → ℂ) (n : ℕ) : ℂ := (-1 : ℂ) ^ n * a n

/-- Definitional unfolding of `altOp`. -/
theorem altOp_def (a : ℕ → ℂ) : altOp a = fun n ↦ (-1 : ℂ) ^ n * a n := rfl

/-- Evaluation simp lemma for `altOp`. -/
@[simp] theorem altOp_apply (a : ℕ → ℂ) (n : ℕ) : altOp a n = (-1 : ℂ) ^ n * a n := rfl

/-- Even subsequence operator $m \mapsto a(2m)$. -/
@[expose] def evenSeq (a : ℕ → ℂ) (m : ℕ) : ℂ := a (2 * m)

/-- Definitional unfolding of `evenSeq`. -/
theorem evenSeq_def (a : ℕ → ℂ) : evenSeq a = fun m ↦ a (2 * m) := rfl

/-- Evaluation simp lemma for `evenSeq`. -/
@[simp] theorem evenSeq_apply (a : ℕ → ℂ) (m : ℕ) : evenSeq a m = a (2 * m) := rfl

/-- Summability invariance under `altOp`: `LSeriesSummable (altOp a) s ↔ LSeriesSummable a s`. -/
theorem LSeriesSummable_altOp_iff (a : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (altOp a) s ↔ LSeriesSummable a s := by
  rw [LSeriesSummable, LSeriesSummable, ← summable_norm_iff,
    ← summable_norm_iff (f := LSeries.term a s)]
  refine summable_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [LSeries.term_of_ne_zero hn, altOp_apply]

/-- Absolute summability of `LSeries (altOp a) s` from `LSeriesSummable a s`. -/
theorem LSeriesSummable_altOp {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    LSeriesSummable (altOp a) s :=
  (LSeriesSummable_altOp_iff a s).mpr ha

private lemma term_two_mul_eq (a : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term a s (2 * m) = (2 : ℂ) ^ (-s) * LSeries.term (evenSeq a) s m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm2 : 2 * m ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm, evenSeq_apply]
    have hpow : ((2 * m : ℕ) : ℂ) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      simpa using Complex.mul_cpow_ofReal_nonneg zero_le_two (Nat.cast_nonneg m) s
    rw [hpow, Complex.cpow_neg]
    ring

/-- Absolute summability of `LSeries (evenSeq a) s` from `LSeriesSummable a s`. -/
theorem LSeriesSummable_evenSeq {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    LSeriesSummable (evenSeq a) s := by
  have hcomp : Summable (fun m : ℕ ↦ LSeries.term a s (2 * m)) :=
    ha.comp_injective fun _ _ h ↦ by omega
  refine (hcomp.mul_left ((2 : ℂ) ^ s)).congr fun m ↦ ?_
  rw [term_two_mul_eq, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel,
    Complex.cpow_zero, one_mul]

/-- Alternation operator 2-adic split (`prop:alternation-operator`):
$\sum_{n \ge 1} (-1)^n a(n) n^{-s} = 2^{1 - s} E(s) - A(s)$. -/
theorem LSeries_altOp {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    LSeries (altOp a) s = (2 : ℂ) ^ (1 - s) * LSeries (evenSeq a) s - LSeries a s := by
  have hsum_add : LSeries (altOp a + a) s = (2 : ℂ) ^ (1 - s) * LSeries (evenSeq a) s := by
    rw [LSeries]
    have hsupp : Function.support (LSeries.term (altOp a + a) s) ⊆
        Set.range (fun m : ℕ ↦ 2 * m) := by
      intro n hn
      rw [Function.mem_support] at hn
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ⟨m, rfl⟩
      · exfalso
        apply hn
        rw [LSeries.term_of_ne_zero (by omega), Pi.add_apply, altOp_apply,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        simp
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
    rw [← hinj.tsum_eq hsupp]
    have hterm : (fun m : ℕ ↦ LSeries.term (altOp a + a) s (2 * m)) =
        fun m : ℕ ↦ (2 : ℂ) ^ (1 - s) * LSeries.term (evenSeq a) s m := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm2 : 2 * m ≠ 0 := by omega
        have hadd_term : LSeries.term (altOp a + a) s (2 * m) = 2 * LSeries.term a s (2 * m) := by
          rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm2, Pi.add_apply, altOp_apply,
            pow_mul, neg_one_sq, one_pow, one_mul]
          ring
        rw [hadd_term, term_two_mul_eq, ← mul_assoc,
          show (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) by
            rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]]
    rw [hterm, tsum_mul_left, LSeries]
  have heq : LSeries (altOp a) s + LSeries a s = (2 : ℂ) ^ (1 - s) * LSeries (evenSeq a) s := by
    rw [← LSeries_add (LSeriesSummable_altOp ha) ha, hsum_add]
  exact eq_sub_of_add_eq heq

/-- Spectral FD-lift alternation identity (`prop:alternation-operator`):
$\sum_{n \ge 1} \mathcal{T}_{\mathcal{A} a}(n) n^{-s} =
2^{1 - s} \zeta(s) E(s) - \zeta(s) A(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem LSeries_fdLift_altOp {a : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re) (ha : LSeriesSummable a s) :
    LSeries (fun n ↦ fdLift (altOp a) (n : ℂ)) s =
      (2 : ℂ) ^ (1 - s) * riemannZeta s * LSeries (evenSeq a) s -
        riemannZeta s * LSeries a s := by
  rw [LSeries_fdLift_natCast hs (LSeriesSummable_altOp ha), LSeries_altOp ha]
  ring

/-! ### Prime Zeros, Composites, Dyadic Cascade, Rigidity, and Integer Zero Classification -/

/-- Prime-zero property in the alternating regime (`lem:qminus1-prime-zero`):
$\mathfrak{F}(p, -1) = 0$ for every prime $p$. -/
theorem altPrimeIndicator_eq_zero_of_prime {p : ℕ} (hp : p.Prime) :
    altPrimeIndicator (p : ℂ) = 0 := by
  rw [altPrimeIndicator_natCast hp.two_le]
  have hfilt : (p.divisors.filter fun d ↦ 2 ≤ d) = {p} := by
    ext d
    simp only [Finset.mem_filter, hp.divisors, Finset.mem_insert, Finset.mem_singleton]
    have hp2 := hp.two_le
    omega
  rw [hfilt, Finset.sum_singleton, sub_self, mul_zero]

/-- Prime-zero property for `altSharpIndicator`: $\mathfrak{F}^{\sharp}(p, -1) = 0$ for every
prime $p$. -/
theorem altSharpIndicator_eq_zero_of_prime {p : ℕ} (hp : p.Prime) :
    altSharpIndicator (p : ℂ) = 0 := by
  rw [altSharpIndicator_natCast_eq_altPrimeIndicator, altPrimeIndicator_eq_zero_of_prime hp]

/-- Composite value at $n = 4$: $\mathfrak{S}(4, -1) = 4$. -/
theorem altFejerSum_four : altFejerSum 4 = 4 := by
  have hfilt : (Nat.divisors 4).filter (fun d ↦ 2 ≤ d) = {2, 4} := by decide
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, altFejerSum_natCast (by norm_num), hfilt]
  norm_num

/-- Composite positivity counterexample at $n = 4$ (`lem:qminus1-prime-zero`):
$\mathfrak{F}(4, -1) = 2 > 0$. -/
theorem altPrimeIndicator_four : altPrimeIndicator 4 = 2 := by
  have hfilt : (Nat.divisors 4).filter (fun d ↦ 2 ≤ d) = {2, 4} := by decide
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, altPrimeIndicator_natCast (by norm_num), hfilt]
  norm_num

/-- Composite value at $n = 8$: $\mathfrak{F}(8, -1) = 4 > 0$. -/
theorem altPrimeIndicator_eight : altPrimeIndicator 8 = 4 := by
  have hfilt : (Nat.divisors 8).filter (fun d ↦ 2 ≤ d) = {2, 4, 8} := by decide
  rw [show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num, altPrimeIndicator_natCast (by norm_num), hfilt]
  norm_num

/-- Composite value at $n = 9$: $\mathfrak{S}(9, -1) = -4$. -/
theorem altFejerSum_nine : altFejerSum 9 = -4 := by
  have hfilt : (Nat.divisors 9).filter (fun d ↦ 2 ≤ d) = {3, 9} := by decide
  rw [show (9 : ℂ) = ((9 : ℕ) : ℂ) by norm_num, altFejerSum_natCast (by norm_num), hfilt]
  norm_num

/-- Composite negativity counterexample at $n = 9$ (`lem:qminus1-prime-zero`):
$\mathfrak{F}(9, -1) = -2 < 0$, demonstrating sign changes among composites. -/
theorem altPrimeIndicator_nine : altPrimeIndicator 9 = -2 := by
  have hfilt : (Nat.divisors 9).filter (fun d ↦ 2 ≤ d) = {3, 9} := by decide
  rw [show (9 : ℂ) = ((9 : ℕ) : ℂ) by norm_num, altPrimeIndicator_natCast (by norm_num), hfilt]
  norm_num

/-- Composite value at $n = 15$: $\mathfrak{F}(15, -1) = -4 < 0$. -/
theorem altPrimeIndicator_fifteen : altPrimeIndicator 15 = -4 := by
  have hfilt : (Nat.divisors 15).filter (fun d ↦ 2 ≤ d) = {3, 5, 15} := by decide
  rw [show (15 : ℂ) = ((15 : ℕ) : ℂ) by norm_num, altPrimeIndicator_natCast (by norm_num), hfilt]
  norm_num

/-- Dyadic cosine cascade bridge (`lem:dyadic-cascade`):
$\phi_{2m}(z) = \phi_m(z)\cos^2(\pi z / (2m))$ for all $m \ge 1$ and $z \in \mathbb{C}$. -/
theorem altFejerTerm_two_mul (z : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    fejerTerm z (2 * m) = fejerTerm z m * Complex.cos ((π : ℂ) * z / (2 * m : ℂ)) ^ 2 :=
  fejerTerm_two_mul z hm

/-- Iterated dyadic cosine cascade: $\phi_{2^k m}(z) =
\phi_m(z) \prod_{j=0}^{k-1} \cos^2(\pi z / (2^{j+1} m))$ for $m \ge 1$. -/
theorem fejerTerm_two_pow_mul (z : ℂ) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    fejerTerm z (2 ^ k * m) =
      fejerTerm z m *
        ∏ j ∈ Finset.range k, Complex.cos ((π : ℂ) * z / ((2 ^ (j + 1) * m : ℕ) : ℂ)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    have hk_pos : 1 ≤ 2 ^ k * m := Nat.mul_pos (pow_pos zero_lt_two k) hm
    rw [hmul, altFejerTerm_two_mul z hk_pos, ih, Finset.prod_range_succ, mul_assoc]
    congr 2
    push_cast
    ring_nf

private lemma abelFejerSum_ofReal_im (r x : ℝ) : (abelFejerSum r (x : ℂ)).im = 0 := by
  rw [abelFejerSum_def]
  have hreal : ∀ i : ℕ, (if i < 2 then (0 : ℂ) else (-(r : ℂ)) ^ i * fejerTerm (x : ℂ) i) =
      ((if i < 2 then (0 : ℝ) else (-r) ^ i * phiReal x i : ℝ) : ℂ) := fun i ↦ by
    split_ifs
    · simp
    · rw [← ofReal_phiReal x i]; push_cast; rfl
  simp_rw [hreal]
  by_cases hs : Summable (fun i : ℕ ↦ if i < 2 then (0 : ℝ) else (-r) ^ i * phiReal x i)
  · rw [← Complex.ofReal_tsum]
    norm_cast
  · have hns : ¬ Summable (fun i : ℕ ↦
        ((if i < 2 then (0 : ℝ) else (-r) ^ i * phiReal x i : ℝ) : ℂ)) :=
      fun hc ↦ hs (Complex.summable_ofReal.mp hc)
    rw [tsum_eq_zero_of_not_summable hns, mul_zero, Complex.zero_im]

private lemma altFejerSum_ofReal_im (x : ℝ) : (altFejerSum (x : ℂ)).im = 0 := by
  rw [altFejerSum_def]
  have hinf : fejerInf (x : ℂ) = ((Real.sinc (π * x) ^ 2 : ℝ) : ℂ) := by
    rw [fejerInf_def]
    by_cases hx : x = 0
    · subst hx; simp
    · have hpi : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
      rw [PaperLib.Complex.sinc_of_ne_zero (by exact_mod_cast hpi), Real.sinc_of_ne_zero hpi]
      push_cast; rfl
  have hreal : ∀ i : ℕ,
      (if i < 2 then (0 : ℂ) else (-1 : ℂ) ^ i * (fejerTerm (x : ℂ) i - fejerInf (x : ℂ))) =
      ((if i < 2 then (0 : ℝ)
        else (-1 : ℝ) ^ i * (phiReal x i - Real.sinc (π * x) ^ 2) : ℝ) : ℂ) :=
    fun i ↦ by split_ifs <;> [simp; (rw [← ofReal_phiReal x i, hinf]; push_cast; rfl)]
  simp_rw [hreal, hinf, ← Complex.ofReal_tsum]
  norm_cast

private lemma cexp_neg_pi_mul_I_mul_ofReal (x : ℝ) :
    Complex.exp (-(π : ℂ) * I * (x : ℂ)) =
      (Real.cos (π * x) : ℂ) - I * (Real.sin (π * x) : ℂ) := by
  have h : -(π : ℂ) * I * (x : ℂ) = ((-(π * x) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma sharpCorrector_qminus1_ofReal_im (x : ℝ) :
    (2 * Complex.exp (-(π : ℂ) * I * (x : ℂ)) *
        (1 + I * (π : ℂ) * periodicNormalizerC (x : ℂ))).im =
      -2 * Real.sin (π * x) ^ 3 := by
  rw [cexp_neg_pi_mul_I_mul_ofReal, ← ofReal_periodicNormalizer, periodicNormalizer_def]
  have hpiS : (π : ℂ) * ((Real.sin (2 * π * x) / (2 * π) : ℝ) : ℂ) =
      ((Real.sin (2 * π * x) / 2 : ℝ) : ℂ) := by
    have hR : π * (Real.sin (2 * π * x) / (2 * π)) = Real.sin (2 * π * x) / 2 := by
      field_simp [Real.pi_ne_zero]
    rw [← Complex.ofReal_mul, hR]
  rw [mul_assoc (I : ℂ), hpiS]
  have him : (((Real.cos (π * x) : ℂ) - I * (Real.sin (π * x) : ℂ)) *
      (1 + I * ((Real.sin (2 * π * x) / 2 : ℝ) : ℂ))).im =
      Real.cos (π * x) * (Real.sin (2 * π * x) / 2) - Real.sin (π * x) := by
    simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.sub_re, Complex.add_re]
    ring
  have h2im : (2 * (((Real.cos (π * x) : ℂ) - I * (Real.sin (π * x) : ℂ)) *
      (1 + I * ((Real.sin (2 * π * x) / 2 : ℝ) : ℂ)))).im =
      2 * (Real.cos (π * x) * (Real.sin (2 * π * x) / 2) - Real.sin (π * x)) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, him]
  rw [mul_assoc, h2im, show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
  have hcs := Real.sin_sq_add_cos_sq (π * x)
  linear_combination (2 * Real.sin (π * x)) * hcs

/-- Real-axis imaginary part for `abelSharpIndicator` (`thm:qminus1-no-offinteger`):
$\mathrm{Im}\,\mathfrak{F}^{\sharp}_r(x, -1) = 2\sin^3(\pi x)$. -/
theorem abelSharpIndicator_im (r x : ℝ) :
    (abelSharpIndicator r (x : ℂ)).im = 2 * Real.sin (π * x) ^ 3 := by
  rw [abelSharpIndicator_def, Complex.sub_im, abelFejerSum_ofReal_im,
    sharpCorrector_qminus1_ofReal_im]
  ring

/-- Real-axis imaginary part for `altSharpIndicator` (`thm:qminus1-no-offinteger`):
$\mathrm{Im}\,\mathfrak{F}^{\sharp}(x, -1) = 2\sin^3(\pi x)$. -/
theorem altSharpIndicator_im (x : ℝ) :
    (altSharpIndicator (x : ℂ)).im = 2 * Real.sin (π * x) ^ 3 := by
  rw [altSharpIndicator_def, Complex.sub_im, altFejerSum_ofReal_im,
    sharpCorrector_qminus1_ofReal_im]
  ring

/-- Real-axis rigidity (`thm:qminus1-no-offinteger`):
if $x \in \mathbb{R}$ and $\mathfrak{F}^{\sharp}(x, -1) = 0$, then $x \in \mathbb{Z}$. -/
theorem altSharpIndicator_eq_zero_imp_exists_intCast {x : ℝ}
    (hx : altSharpIndicator (x : ℂ) = 0) : ∃ k : ℤ, x = k := by
  have him := congrArg Complex.im hx
  rw [altSharpIndicator_im, Complex.zero_im] at him
  have hsin : Real.sin (π * x) = 0 :=
    eq_zero_of_pow_eq_zero (by linarith : Real.sin (π * x) ^ 3 = 0)
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩

/-- Real-axis imaginary part for `abelPrimeIndicator` (Remark after `thm:qminus1-no-offinteger`):
$\mathrm{Im}\,\mathfrak{F}_r(x) = 2\sin(\pi x)$. -/
theorem abelPrimeIndicator_im (r x : ℝ) :
    (abelPrimeIndicator r (x : ℂ)).im = 2 * Real.sin (π * x) := by
  rw [abelPrimeIndicator_def, Complex.sub_im, abelFejerSum_ofReal_im,
    cexp_neg_pi_mul_I_mul_ofReal]
  have him : (2 * ((Real.cos (π * x) : ℂ) - I * (Real.sin (π * x) : ℂ))).im =
      -2 * Real.sin (π * x) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him]
  ring

/-- Real-axis imaginary part for `altPrimeIndicator` (Remark after `thm:qminus1-no-offinteger`):
$\mathrm{Im}\,\mathfrak{F}(x, -1) = 2\sin(\pi x)$. -/
theorem altPrimeIndicator_im (x : ℝ) :
    (altPrimeIndicator (x : ℂ)).im = 2 * Real.sin (π * x) := by
  rw [altPrimeIndicator_def, Complex.sub_im, altFejerSum_ofReal_im, cexp_neg_pi_mul_I_mul_ofReal]
  have him : (2 * ((Real.cos (π * x) : ℂ) - I * (Real.sin (π * x) : ℂ))).im =
      -2 * Real.sin (π * x) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him]
  ring

/-- Real-axis rigidity for `altPrimeIndicator` (Remark after `thm:qminus1-no-offinteger`):
if $x \in \mathbb{R}$ and $\mathfrak{F}(x, -1) = 0$, then $x \in \mathbb{Z}$. -/
theorem altPrimeIndicator_eq_zero_imp_exists_intCast {x : ℝ}
    (hx : altPrimeIndicator (x : ℂ) = 0) : ∃ k : ℤ, x = k := by
  have him := congrArg Complex.im hx
  rw [altPrimeIndicator_im, Complex.zero_im] at him
  have hsin : Real.sin (π * x) = 0 := by linarith
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  exact ⟨k, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩

private lemma divMaxPow_two_self_of_not_dvd {a : ℕ} (ha : ¬ 2 ∣ a) : a.divMaxPow 2 = a := by
  have hmul := Nat.divMaxPow_mul_pow_padicValNat 2 a
  have hv : padicValNat 2 a = 0 := by
    by_contra h0
    exact ha ((dvd_pow_self 2 h0).trans ⟨a.divMaxPow 2, by linarith⟩)
  simpa [hv] using hmul

private lemma padicValNat_two_pow_mul {j a : ℕ} (ha0 : a ≠ 0) (ha : ¬ 2 ∣ a) :
    padicValNat 2 (2 ^ j * a) = j := by
  have hdiv : (2 ^ j * a).divMaxPow 2 = a := by
    rw [Nat.divMaxPow_base_pow_mul (by norm_num : 2 ≠ 0), divMaxPow_two_self_of_not_dvd ha]
  have hmul := Nat.divMaxPow_mul_pow_padicValNat 2 (2 ^ j * a)
  rw [hdiv] at hmul
  exact Nat.pow_right_injective (by norm_num : 1 < 2)
    (mul_left_cancel₀ ha0 (hmul.trans (mul_comm (2 ^ j) a)))

/-- Alternating divisor sum via the 2-adic decomposition $n = 2^{v_2(n)} m$ ($m$ odd):
$\sum_{d \mid n} (-1)^d = (v_2(n) - 1) \tau(m)$. -/
theorem sum_divisors_neg_one_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (-1 : ℂ) ^ d =
      ((padicValNat 2 n : ℤ) - 1 : ℂ) * ((n.divMaxPow 2).divisors.card : ℂ) := by
  let k : ℕ := padicValNat 2 n
  let m : ℕ := n.divMaxPow 2
  have hm_ndvd : ¬ 2 ∣ m := Nat.not_dvd_divMaxPow (by norm_num : 1 < 2) (by omega)
  have hnm : m * 2 ^ k = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hm_ne : m ≠ 0 := by rintro hm0; rw [hm0, zero_mul] at hnm; omega
  have hsum_bij : ∑ d ∈ n.divisors, (-1 : ℂ) ^ d =
      ∑ p ∈ Finset.range (k + 1) ×ˢ m.divisors, (-1 : ℂ) ^ (2 ^ p.1 * p.2) := by
    refine Finset.sum_nbij' (fun d : ℕ ↦ (padicValNat 2 d, d.divMaxPow 2))
      (fun p : ℕ × ℕ ↦ 2 ^ p.1 * p.2) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
      rw [Nat.mem_divisors] at hd
      have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hd)).ne'
      have hd_dvd : d ∣ 2 ^ k * m := by rw [mul_comm, hnm]; exact hd.1
      have hdm : d.divMaxPow 2 ∣ d :=
        ⟨2 ^ padicValNat 2 d, (Nat.divMaxPow_mul_pow_padicValNat 2 d).symm⟩
      have h2d : 2 ^ padicValNat 2 d ∣ d :=
        ⟨d.divMaxPow 2, by rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat 2 d).symm⟩
      have hle : padicValNat 2 d ≤ k :=
        (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp
          (((Nat.prime_two.coprime_iff_not_dvd.mpr hm_ndvd).pow_left _).dvd_of_dvd_mul_right
            (h2d.trans hd_dvd))
      have hdm_ndvd : ¬ 2 ∣ d.divMaxPow 2 := Nat.not_dvd_divMaxPow (by norm_num : 1 < 2) hd_ne
      exact ⟨Nat.lt_succ_of_le hle,
        ⟨((Nat.prime_two.coprime_iff_not_dvd.mpr hdm_ndvd).symm.pow_right k).dvd_of_dvd_mul_left
          (hdm.trans hd_dvd), hm_ne⟩⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rw [← hnm, mul_comm m (2 ^ k)]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp hp.1)) hp.2.1
    · intro d _
      rw [mul_comm]
      exact Nat.divMaxPow_mul_pow_padicValNat 2 d
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hp
      have hp2_ne : p.2 ≠ 0 := (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hp.2)).ne'
      have hp2_ndvd : ¬ 2 ∣ p.2 := fun h2 ↦ hm_ndvd (h2.trans hp.2.1)
      ext
      · exact padicValNat_two_pow_mul hp2_ne hp2_ndvd
      · rw [Nat.divMaxPow_base_pow_mul (by norm_num : 2 ≠ 0),
          divMaxPow_two_self_of_not_dvd hp2_ndvd]
    · intro d _
      exact congrArg ((-1 : ℂ) ^ ·)
        (by rw [mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat 2 d).symm)
  rw [hsum_bij, Finset.sum_product, Finset.sum_range_succ']
  have hj0 : ∑ a ∈ m.divisors, (-1 : ℂ) ^ (2 ^ 0 * a) = -((m.divisors.card : ℕ) : ℂ) := by
    have hterm : ∀ a ∈ m.divisors, (-1 : ℂ) ^ (2 ^ 0 * a) = -1 := fun a ha ↦ by
      have ha_ndvd : ¬ 2 ∣ a := fun h2 ↦ hm_ndvd (h2.trans (Nat.dvd_of_mem_divisors ha))
      have ha_odd : Odd a := Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ ↦ ha_ndvd ⟨t, by omega⟩)
      rw [pow_zero, one_mul, ha_odd.neg_one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hjs : ∑ j ∈ Finset.range k, ∑ a ∈ m.divisors, (-1 : ℂ) ^ (2 ^ (j + 1) * a) =
      (k : ℂ) * ((m.divisors.card : ℕ) : ℂ) := by
    have hinner : ∀ j ∈ Finset.range k,
        ∑ a ∈ m.divisors, (-1 : ℂ) ^ (2 ^ (j + 1) * a) = ((m.divisors.card : ℕ) : ℂ) :=
      fun j _ ↦ by
        have hterm : ∀ a ∈ m.divisors, (-1 : ℂ) ^ (2 ^ (j + 1) * a) = 1 := fun a _ ↦ by
          have hev : Even (2 ^ (j + 1) * a) := by
            rw [pow_succ', mul_assoc]
            exact even_two.mul_right _
          exact hev.neg_one_pow
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hjs, hj0]
  push_cast [k, m]
  ring

private lemma card_divisors_eq_two_iff_prime (n : ℕ) : n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro hcard
    have hn0 : n ≠ 0 := by rintro rfl; simp at hcard
    have hn1 : n ≠ 1 := by rintro rfl; simp at hcard
    by_contra hnp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hp_lt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpd) fun h ↦ hnp (h ▸ hp)
    have hsub : {1, p, n} ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr hn0
      · exact Nat.mem_divisors.mpr ⟨hpd, hn0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
    have h3 : ({1, p, n} : Finset ℕ).card ≤ n.divisors.card := Finset.card_le_card hsub
    have hcard3 : ({1, p, n} : Finset ℕ).card = 3 := by
      have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
      have h1n : (1 : ℕ) ≠ n := by omega
      have hpn : p ≠ n := hp_lt.ne
      rw [Finset.card_insert_of_notMem (by simp [h1p, h1n]),
        Finset.card_insert_of_notMem (by simp [hpn]), Finset.card_singleton]
    omega
  · intro hp
    rw [hp.divisors, Finset.card_insert_of_notMem (by simp [hp.ne_one.symm]),
      Finset.card_singleton]

/-- Complete classification of integer zeros at $q = -1$ (`lem:qminus1-integer-zeros`):
for $n \ge 2$, $\mathfrak{F}^{\sharp}(n, -1) = 0 \iff n$ is prime or $v_2(n) = 1$. -/
theorem altSharpIndicator_natCast_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) :
    altSharpIndicator (n : ℂ) = 0 ↔ n.Prime ∨ padicValNat 2 n = 1 := by
  rw [altSharpIndicator_natCast_eq_altPrimeIndicator, altPrimeIndicator_natCast hn]
  have hsplit : ∑ d ∈ n.divisors with 2 ≤ d, (-1 : ℂ) ^ d =
      (∑ d ∈ n.divisors, (-1 : ℂ) ^ d) + 1 := by
    have herase : n.divisors.erase 1 = n.divisors.filter (fun d ↦ 2 ≤ d) := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hd1, hd, hn0⟩
        have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
        exact ⟨⟨hd, hn0⟩, by omega⟩
      · rintro ⟨⟨hd, hn0⟩, hd2⟩
        exact ⟨by omega, hd, hn0⟩
    have hadd := Finset.add_sum_erase n.divisors (fun d ↦ (-1 : ℂ) ^ d)
      (Nat.one_mem_divisors.mpr (by omega))
    rw [herase] at hadd
    simp only [pow_one] at hadd
    rw [← hadd]
    ring
  rw [hsplit, sum_divisors_neg_one_pow (by omega)]
  set k : ℕ := padicValNat 2 n
  set m : ℕ := n.divMaxPow 2
  have hm_ndvd : ¬ 2 ∣ m := Nat.not_dvd_divMaxPow (by norm_num : 1 < 2) (by omega)
  have hnm : m * 2 ^ k = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hnm; omega
  have hcard_pos : 0 < m.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm_pos.ne'⟩
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hk_eq : k = 0 := by omega
    have hmn : m = n := by simpa [hk_eq] using hnm
    have hn_odd : Odd n := by
      rw [← hmn]
      exact Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ ↦ hm_ndvd ⟨t, by omega⟩
    rw [hk_eq, hmn, hn_odd.neg_one_pow]
    have hval : (2 : ℂ) * ((((0 : ℕ) : ℤ) - 1 : ℂ) * (n.divisors.card : ℂ) + 1 - (-1 : ℂ)) =
        ((2 * (2 - (n.divisors.card : ℤ)) : ℤ) : ℂ) := by push_cast; ring
    rw [hval, Int.cast_eq_zero]
    have hiff : 2 * (2 - (n.divisors.card : ℤ)) = 0 ↔ n.divisors.card = 2 := by omega
    rw [hiff, card_divisors_eq_two_iff_prime]
    simp
  · have hev : Even n :=
      even_iff_two_dvd.mpr (by rw [← hnm, hk1, pow_one]; exact dvd_mul_left 2 m)
    rw [hk1, hev.neg_one_pow]
    simp
  · have h4n : 4 ∣ n := by
      rw [← hnm]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk2
      rw [ht, pow_add]
      exact (dvd_mul_right (2 ^ 2) _).trans (dvd_mul_left _ m)
    have hev : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans h4n)
    have hnp : ¬ n.Prime := fun hp ↦ by
      have h2 := (hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp hev)).resolve_left (by norm_num)
      have hn4 : 4 ≤ n := Nat.le_of_dvd (by omega) h4n
      omega
    have hk_ne : k ≠ 1 := by omega
    rw [hev.neg_one_pow]
    have hval : (2 : ℂ) * ((((k : ℤ) - 1 : ℂ) * (m.divisors.card : ℂ)) + 1 - 1) =
        ((2 * ((k : ℤ) - 1) * (m.divisors.card : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [hval, Int.cast_eq_zero]
    have hpos : 0 < 2 * ((k : ℤ) - 1) * (m.divisors.card : ℤ) := by
      have hk_gt : (0 : ℤ) < (k : ℤ) - 1 := by omega
      have hm_gt : (0 : ℤ) < (m.divisors.card : ℤ) := by exact_mod_cast hcard_pos
      positivity
    simp [hpos.ne', hnp, hk_ne]

/-- Complete classification of integer zeros for `altPrimeIndicator`
(`lem:qminus1-integer-zeros`): for $n \ge 2$,
$\mathfrak{F}(n, -1) = 0 \iff n$ is prime or $v_2(n) = 1$. -/
theorem altPrimeIndicator_natCast_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) :
    altPrimeIndicator (n : ℂ) = 0 ↔ n.Prime ∨ padicValNat 2 n = 1 := by
  rw [← altSharpIndicator_natCast_eq_altPrimeIndicator]
  exact altSharpIndicator_natCast_eq_zero_iff hn

end Papers.arxiv_2509_12297
