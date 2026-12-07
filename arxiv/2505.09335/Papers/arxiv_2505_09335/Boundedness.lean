module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Huabing Li, "Boundedness and
   norm of certain p-adic Hardy-Littlewood-Pólya-type operators", arXiv:2505.09335 (v7),
   https://arxiv.org/abs/2505.09335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09335.KernelIntegrals

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Necessary and Sufficient Boundedness Conditions for p-adic Hardy-Littlewood-Pólya Operators

This module formalizes the complete parameter characterization for $L^q_\alpha(\mathbb{Q}_p^*) \to
L^r_\beta(\mathbb{Q}_p^*)$ boundedness of the $p$-adic Hardy--Littlewood--Pólya-type integral
operator $H_{\lambda, \mu, \nu}$ when $1 \le q \le r < \infty$.

## Main declarations

* `hlp_bounded_necessity`, `hlp_bounded_necessity_alpha`: necessary conditions for
  $L^q_\alpha \to L^r_\beta$ boundedness ($1 \le q, r < \infty$), proving the scaling identity
  $\lambda = \mu + \nu + 1 + (\beta + 1)/r - (\alpha + 1)/q$ and the strict endpoint
  inequalities via power-cutoff test functions on $B_0 \setminus \{0\}$ and
  $\{\lvert x \rvert_p \ge 1\}$.
* `hlp_caseI_bound`, `hlp_caseI_bounded`: parameterized weighted off-diagonal Schur norm bound and
  boundedness for $1 < q \le r < \infty$.
* `hlp_caseII_bounded`: boundedness for $1 = q \le r < \infty$ via the pointwise kernel supremum
  bound and Minkowski's integral inequality.
* `hlp_bounded_iff`, `hlp_bounded_iff_alpha`: necessary and sufficient conditions for
  $L^q_\alpha \to L^r_\beta$ boundedness when $1 \le q \le r < \infty$.

## Source correspondence

* `HLP-p-adic.tex`, Section 2 (Lemma 2.8 at `HLP-p-adic.tex:361-501`): `hlp_bounded_necessity`,
  `hlp_bounded_necessity_alpha`.
* `HLP-p-adic.tex`, Section 1 (Theorem 1.3 at `HLP-p-adic.tex:182-198`) and Section 3
  (`HLP-p-adic.tex:504-678`): `hlp_caseI_bound`, `hlp_caseI_bounded`, `hlp_caseII_bounded`,
  `hlp_bounded_iff`, `hlp_bounded_iff_alpha`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_09335

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma prime_one_lt_real' : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma prime_pos_real' : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans prime_one_lt_real'

private lemma one_sub_prime_inv_pos' : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ prime_one_lt_real')

private lemma zpow_valuation_mul_eq_norm_rpow {y : ℚ_[p]} (hy : y ≠ 0) (s : ℝ) :
    (p : ℝ) ^ ((y.valuation : ℝ) * s) = ‖y‖ ^ (-s) := by
  rw [Padic.norm_eq_zpow_neg_valuation hy, ← Real.rpow_intCast (p : ℝ),
    ← Real.rpow_mul prime_pos_real'.le]
  congr 1
  push_cast
  ring

private lemma valuation_nonpos_of_one_le_norm {y : ℚ_[p]} (hy : (1 : ℝ) ≤ ‖y‖) :
    y.valuation ≤ 0 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hy
    linarith
  have hz : (p : ℝ) ^ (0 : ℤ) ≤ (p : ℝ) ^ (-y.valuation) := by
    simpa [Padic.norm_eq_zpow_neg_valuation hy0] using hy
  have hle := (zpow_le_zpow_iff_right₀ prime_one_lt_real').mp hz
  omega

private lemma valuation_nonneg_of_norm_le_one {y : ℚ_[p]} (hy0 : y ≠ 0) (hy : ‖y‖ ≤ 1) :
    0 ≤ y.valuation := by
  have hz : (p : ℝ) ^ (-y.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by
    simpa [Padic.norm_eq_zpow_neg_valuation hy0] using hy
  have hle := (zpow_le_zpow_iff_right₀ prime_one_lt_real').mp hz
  omega

end Helpers

/-! ### Necessity of the Parameter Conditions -/

section Necessity

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private noncomputable def testFn1 (α q ε : ℝ) : ℚ_[p] → ℝ :=
  (padicBall p 0 \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q + ε / q))

private noncomputable def testFn2 (α q ε : ℝ) : ℚ_[p] → ℝ :=
  ({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q - ε / q))

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma testFn1_nonneg {α q ε : ℝ} (x : ℚ_[p]) : 0 ≤ testFn1 p α q ε x := by
  unfold testFn1
  exact Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma testFn2_nonneg {α q ε : ℝ} (x : ℚ_[p]) : 0 ≤ testFn2 p α q ε x := by
  unfold testFn2
  exact Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x

private lemma padicHaar_ball_sdiff_zero_pos :
    0 < padicHaar p (padicBall p 0 \ {0}) := by
  refine (padicHaar_padicSphere_pos (p := p) 0).trans_le (measure_mono fun x hx ↦ ?_)
  exact ⟨padicSphere_subset_padicBall 0 hx, ne_zero_of_mem_padicSphere hx⟩

private lemma padicHaar_ge_one_pos :
    0 < padicHaar p {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} := by
  refine (padicHaar_padicSphere_pos (p := p) 0).trans_le (measure_mono fun x hx ↦ ?_)
  rw [mem_ofPred_eq, mem_padicSphere_iff.mp hx, zpow_zero]

private lemma exists_mem_of_ae_of_pos_measure {S : Set ℚ_[p]} (hS : 0 < padicHaar p S)
    {P : ℚ_[p] → Prop} (hP : ∀ᵐ y ∂(padicHaar p), P y) :
    ∃ y ∈ S, P y := by
  by_contra! h
  exact hS.ne' (measure_mono_null (fun y hy ↦ h y hy) (ae_iff.mp hP))

private lemma not_memLp_of_ae_ball_lower {r β c θ : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hle : β + r * θ ≤ -1) {g : ℚ_[p] → ℝ}
    (hg : ∀ᵐ y ∂(padicHaar p), y ∈ padicBall p 0 \ {0} → c * ‖y‖ ^ θ ≤ g y) :
    ¬ MemLp g (ENNReal.ofReal r) (weightedPadicMeasure p β) := by
  intro hmem
  rw [memLp_weightedPadicMeasure_iff p β (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le] at hmem
  have hrestrict_ae :
      ∀ᵐ y ∂((padicHaar p).restrict (padicBall p 0 \ {0})),
        ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (β + r * θ)) ≤
          ENNReal.ofReal (‖y‖ ^ β) * ‖g y‖ₑ ^ r := by
    have hmem_S : ∀ᵐ y ∂((padicHaar p).restrict (padicBall p 0 \ {0})),
        y ∈ padicBall p 0 \ {0} :=
      ae_restrict_mem (measurableSet_padicBall_sdiff_zero (p := p) 0)
    filter_upwards [hmem_S, ae_restrict_of_ae hg] with y hy hy_le
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
    have hc_le : ENNReal.ofReal (c * ‖y‖ ^ θ) ≤ ‖g y‖ₑ := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal ((hy_le hy).trans (le_abs_self _))
    have hpow : ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (r * θ)) ≤ ‖g y‖ₑ ^ r := by
      have hrpow := ENNReal.rpow_le_rpow hc_le hr.le
      rwa [ENNReal.ofReal_mul hc.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ENNReal.ofReal_rpow_of_nonneg hc.le hr.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy0.le θ) hr.le,
        ← Real.rpow_mul hy0.le, mul_comm θ r] at hrpow
    calc ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (β + r * θ))
        = ENNReal.ofReal (‖y‖ ^ β) * (ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (r * θ))) := by
          rw [Real.rpow_add hy0, ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le β)]
          ring
      _ ≤ ENNReal.ofReal (‖y‖ ^ β) * ‖g y‖ₑ ^ r := mul_le_mul_right hpow _
  have hle_int : ∫⁻ y in padicBall p 0 \ {0}, ENNReal.ofReal (c ^ r) *
      ENNReal.ofReal (‖y‖ ^ (β + r * θ)) ∂(padicHaar p) ≤
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ β) * ‖g y‖ₑ ^ r ∂(padicHaar p) :=
    (lintegral_mono_ae hrestrict_ae).trans (setLIntegral_le_lintegral _ _)
  have hmeas : Measurable (fun y : ℚ_[p] ↦ ENNReal.ofReal (‖y‖ ^ (β + r * θ))) :=
    (continuous_norm.measurable.pow_const (β + r * θ)).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas, lintegral_norm_rpow_ball_eq_top hle 0,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc r)).ne'] at hle_int
  exact hmem.2.ne (top_unique hle_int)

private lemma not_memLp_of_ae_ge_one_lower {r β c θ : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hle : -1 ≤ β + r * θ) {g : ℚ_[p] → ℝ}
    (hg : ∀ᵐ y ∂(padicHaar p), (1 : ℝ) ≤ ‖y‖ → c * ‖y‖ ^ θ ≤ g y) :
    ¬ MemLp g (ENNReal.ofReal r) (weightedPadicMeasure p β) := by
  intro hmem
  rw [memLp_weightedPadicMeasure_iff p β (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le] at hmem
  have hS_meas : MeasurableSet {y : ℚ_[p] | (1 : ℝ) ≤ ‖y‖} := by
    simpa using measurableSet_ge_zpow (p := p) 0
  have hrestrict_ae :
      ∀ᵐ y ∂((padicHaar p).restrict {y : ℚ_[p] | (1 : ℝ) ≤ ‖y‖}),
        ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (β + r * θ)) ≤
          ENNReal.ofReal (‖y‖ ^ β) * ‖g y‖ₑ ^ r := by
    filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hg] with y hy hy_le
    have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy
    have hc_le : ENNReal.ofReal (c * ‖y‖ ^ θ) ≤ ‖g y‖ₑ := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal ((hy_le hy).trans (le_abs_self _))
    have hpow : ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (r * θ)) ≤ ‖g y‖ₑ ^ r := by
      have hrpow := ENNReal.rpow_le_rpow hc_le hr.le
      rwa [ENNReal.ofReal_mul hc.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ENNReal.ofReal_rpow_of_nonneg hc.le hr.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy0.le θ) hr.le,
        ← Real.rpow_mul hy0.le, mul_comm θ r] at hrpow
    calc ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (β + r * θ))
        = ENNReal.ofReal (‖y‖ ^ β) * (ENNReal.ofReal (c ^ r) * ENNReal.ofReal (‖y‖ ^ (r * θ))) := by
          rw [Real.rpow_add hy0, ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le β)]
          ring
      _ ≤ ENNReal.ofReal (‖y‖ ^ β) * ‖g y‖ₑ ^ r := mul_le_mul_right hpow _
  have hle_int : ∫⁻ y in {y : ℚ_[p] | (1 : ℝ) ≤ ‖y‖}, ENNReal.ofReal (c ^ r) *
      ENNReal.ofReal (‖y‖ ^ (β + r * θ)) ∂(padicHaar p) ≤
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ β) * ‖g y‖ₑ ^ r ∂(padicHaar p) :=
    (lintegral_mono_ae hrestrict_ae).trans (setLIntegral_le_lintegral _ _)
  have hmeas : Measurable (fun y : ℚ_[p] ↦ ENNReal.ofReal (‖y‖ ^ (β + r * θ))) :=
    (continuous_norm.measurable.pow_const (β + r * θ)).ennreal_ofReal
  have htop : ∫⁻ y in {y : ℚ_[p] | (1 : ℝ) ≤ ‖y‖},
      ENNReal.ofReal (‖y‖ ^ (β + r * θ)) ∂(padicHaar p) = ∞ := by
    simpa using lintegral_norm_rpow_ge_eq_top (p := p) hle 0
  rw [lintegral_const_mul _ hmeas, htop,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc r)).ne'] at hle_int
  exact hmem.2.ne (top_unique hle_int)

private lemma integrable_mul_testFn1_iff_of_one_le_norm {lam mu nu α q ε : ℝ} {y : ℚ_[p]}
    (hy : (1 : ℝ) ≤ ‖y‖) :
    Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q ε x) (padicHaar p) ↔
      -1 < mu - (α + 1) / q + ε / q := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hy
    linarith
  have heq : (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q ε x) =
      (padicBall p 0 \ {0}).indicator
        (fun x : ℚ_[p] ↦ ‖y‖ ^ (nu - lam) * ‖x‖ ^ (mu - (α + 1) / q + ε / q)) := by
    ext x
    by_cases hx : x ∈ padicBall p 0 \ {0}
    · have hxy : ‖x‖ ≤ ‖y‖ := (mem_padicBall_iff.mp hx.1).trans (by simpa using hy)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      rw [Set.indicator_of_mem hx, testFn1, Set.indicator_of_mem hx,
        hlpKernel_of_norm_le hx.2 hy0 hxy]
      calc ‖x‖ ^ mu * ‖y‖ ^ (nu - lam) * ‖x‖ ^ (-(α + 1) / q + ε / q)
          = ‖y‖ ^ (nu - lam) * (‖x‖ ^ mu * ‖x‖ ^ (-(α + 1) / q + ε / q)) := by ring
        _ = ‖y‖ ^ (nu - lam) * ‖x‖ ^ (mu - (α + 1) / q + ε / q) := by
            rw [← Real.rpow_add hx_pos]; congr 2; ring
    · simp [testFn1, Set.indicator_of_notMem hx]
  have hyc : ‖y‖ ^ (nu - lam) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) (nu - lam)).ne'
  rw [heq, integrable_indicator_iff (measurableSet_padicBall_sdiff_zero (p := p) 0)]
  change Integrable (fun x : ℚ_[p] ↦ ‖y‖ ^ (nu - lam) * ‖x‖ ^ (mu - (α + 1) / q + ε / q))
      ((padicHaar p).restrict (padicBall p 0 \ {0})) ↔ _
  rw [integrable_const_mul_iff hyc.isUnit]
  exact integrableOn_norm_rpow_ball_iff _ 0

private lemma integrable_mul_testFn2_iff_of_ball {lam mu nu α q ε : ℝ} {y : ℚ_[p]}
    (hy : y ∈ padicBall p 0 \ {0}) :
    Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q ε x) (padicHaar p) ↔
      mu - lam - (α + 1) / q - ε / q < -1 := by
  have heq : (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q ε x) =
      ({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator
        (fun x : ℚ_[p] ↦ ‖y‖ ^ nu * ‖x‖ ^ (mu - lam - (α + 1) / q - ε / q)) := by
    ext x
    by_cases hx : (1 : ℝ) ≤ ‖x‖
    · have hx0 : x ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hx
        linarith
      have hyx : ‖y‖ ≤ ‖x‖ := (mem_padicBall_iff.mp hy.1).trans (by simpa using hx)
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
      rw [Set.indicator_of_mem hx, testFn2, Set.indicator_of_mem hx,
        hlpKernel_of_norm_ge hx0 hy.2 hyx]
      calc ‖x‖ ^ (mu - lam) * ‖y‖ ^ nu * ‖x‖ ^ (-(α + 1) / q - ε / q)
          = ‖y‖ ^ nu * (‖x‖ ^ (mu - lam) * ‖x‖ ^ (-(α + 1) / q - ε / q)) := by ring
        _ = ‖y‖ ^ nu * ‖x‖ ^ (mu - lam - (α + 1) / q - ε / q) := by
            rw [← Real.rpow_add hx_pos]; congr 2; ring
    · have hx' : x ∉ {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} := hx
      rw [testFn2, Set.indicator_of_notMem hx', Set.indicator_of_notMem hx', mul_zero]
  have hyc : ‖y‖ ^ nu ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy.2) nu).ne'
  have hS : {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} = {x : ℚ_[p] | (p : ℝ) ^ (0 : ℤ) ≤ ‖x‖} := by simp
  rw [heq, integrable_indicator_iff (hS ▸ measurableSet_ge_zpow (p := p) 0)]
  change Integrable (fun x : ℚ_[p] ↦ ‖y‖ ^ nu * ‖x‖ ^ (mu - lam - (α + 1) / q - ε / q))
      ((padicHaar p).restrict {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}) ↔ _
  rw [integrable_const_mul_iff hyc.isUnit, hS]
  exact integrableOn_norm_rpow_ge_iff _ 0

private lemma hlpOp_testFn1_lower_ball {lam mu nu α q ε : ℝ} (hmu : -1 < mu - (α + 1) / q + ε / q)
    {y : ℚ_[p]} (hy : y ∈ padicBall p 0 \ {0})
    (hint : Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q ε x)
      (padicHaar p)) :
    (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(mu - (α + 1) / q + ε / q + 1))) *
        ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q + ε / q) ≤
      hlpOp p lam mu nu (testFn1 p α q ε) y := by
  have hy0 : y ≠ 0 := hy.2
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hint_t : Integrable (fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn1 p α q ε (y * t)) (padicHaar p) :=
    (integrable_comp_mul_left_padicHaar_iff hy0
      (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q ε x)).mpr hint
  have hnn_t : 0 ≤ᵐ[padicHaar p] fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn1 p α q ε (y * t) :=
    .of_forall fun t ↦ mul_nonneg (hlpKernel_nonneg lam mu nu _ _) (testFn1_nonneg p (y * t))
  have hset_le : ∫ t in padicBall p 0 \ {0}, hlpKernel (p := p) lam mu nu (y * t) y *
      testFn1 p α q ε (y * t) ∂(padicHaar p) ≤
      ∫ t, hlpKernel (p := p) lam mu nu (y * t) y * testFn1 p α q ε (y * t) ∂(padicHaar p) :=
    setIntegral_le_integral hint_t hnn_t
  have hcongr : ∫ t in padicBall p 0 \ {0}, hlpKernel (p := p) lam mu nu (y * t) y *
      testFn1 p α q ε (y * t) ∂(padicHaar p) =
      ∫ t in padicBall p 0 \ {0},
        ‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) * ‖t‖ ^ (mu - (α + 1) / q + ε / q)
        ∂(padicHaar p) := by
    refine setIntegral_congr_fun (measurableSet_padicBall_sdiff_zero (p := p) 0) fun t ht ↦ ?_
    have ht0 : t ≠ 0 := ht.2
    have hyt0 : y * t ≠ 0 := mul_ne_zero hy0 ht0
    have hyt_ball : y * t ∈ padicBall p 0 := by
      rw [mem_padicBall_iff, zpow_zero, norm_mul]
      calc ‖y‖ * ‖t‖ ≤ 1 * 1 :=
            mul_le_mul (by simpa using mem_padicBall_iff.mp hy.1)
              (by simpa using mem_padicBall_iff.mp ht.1) (norm_nonneg t) zero_le_one
        _ = 1 := one_mul 1
    have hyt_mem : y * t ∈ padicBall p 0 \ {0} := ⟨hyt_ball, hyt0⟩
    have hkern : hlpKernel (p := p) lam mu nu (y * t) y = ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ mu := by
      have hmul := hlpKernel_mul_left (p := p) (lam := lam) (mu := mu) (nu := nu) (a := y)
        (x := t) (y := 1) hy0
      rw [mul_one] at hmul
      have ht1 : ‖t‖ ≤ ‖(1 : ℚ_[p])‖ := by
        rw [norm_one]
        simpa using mem_padicBall_iff.mp ht.1
      rw [hmul, hlpKernel_of_norm_le ht0 one_ne_zero ht1, norm_one, Real.one_rpow, mul_one]
    rw [hkern, testFn1, Set.indicator_of_mem hyt_mem, norm_mul,
      Real.mul_rpow hy_pos.le (norm_nonneg t)]
    have hy_rpow : ‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q + ε / q) =
        ‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    have ht_rpow : ‖t‖ ^ mu * ‖t‖ ^ (-(α + 1) / q + ε / q) =
        ‖t‖ ^ (mu - (α + 1) / q + ε / q) := by
      rw [← Real.rpow_add (norm_pos_iff.mpr ht0)]; congr 1; ring
    calc ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ mu *
          (‖y‖ ^ (-(α + 1) / q + ε / q) * ‖t‖ ^ (-(α + 1) / q + ε / q))
        = (‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q + ε / q)) *
            (‖t‖ ^ mu * ‖t‖ ^ (-(α + 1) / q + ε / q)) := by ring
      _ = ‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) *
            ‖t‖ ^ (mu - (α + 1) / q + ε / q) := by rw [hy_rpow, ht_rpow]
  have hset_eq : ∫ t in padicBall p 0 \ {0},
      ‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) * ‖t‖ ^ (mu - (α + 1) / q + ε / q)
      ∂(padicHaar p) =
      ‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(mu - (α + 1) / q + ε / q + 1)))) := by
    rw [integral_const_mul, setIntegral_norm_rpow_unitBall (p := p) hmu]
  have hle_t := (hset_eq.symm.trans hcongr.symm).trans_le hset_le
  have hmul_le := mul_le_mul_of_nonneg_left hle_t hy_pos.le
  have hlhs : (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(mu - (α + 1) / q + ε / q + 1))) *
      ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q + ε / q) =
      ‖y‖ * (‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(mu - (α + 1) / q + ε / q + 1))))) := by
    have hy_rpow : ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q + ε / q) =
        ‖y‖ * ‖y‖ ^ (mu + nu - lam - (α + 1) / q + ε / q) := by
      have hexp : mu + nu + 1 - lam - (α + 1) / q + ε / q =
          1 + (mu + nu - lam - (α + 1) / q + ε / q) := by ring
      rw [hexp, Real.rpow_add hy_pos, Real.rpow_one]
    rw [hy_rpow]; ring
  rw [hlpOp_eq_integral, integral_padicHaar_eq_norm_mul_comp_mul_left hy0, hlhs]
  exact hmul_le

private lemma hlpOp_testFn2_lower_ge_one {lam mu nu α q ε : ℝ}
    (hmu : mu - lam - (α + 1) / q - ε / q < -1) {y : ℚ_[p]} (hy : (1 : ℝ) ≤ ‖y‖)
    (hint : Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q ε x)
      (padicHaar p)) :
    (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (mu - lam - (α + 1) / q - ε / q + 1)) *
        ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q - ε / q) ≤
      hlpOp p lam mu nu (testFn2 p α q ε) y := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hint_t : Integrable (fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn2 p α q ε (y * t)) (padicHaar p) :=
    (integrable_comp_mul_left_padicHaar_iff hy0
      (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q ε x)).mpr hint
  have hnn_t : 0 ≤ᵐ[padicHaar p] fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn2 p α q ε (y * t) :=
    .of_forall fun t ↦ mul_nonneg (hlpKernel_nonneg lam mu nu _ _) (testFn2_nonneg p (y * t))
  have hS_meas : MeasurableSet {t : ℚ_[p] | (1 : ℝ) ≤ ‖t‖} := by
    simpa using measurableSet_ge_zpow (p := p) 0
  have hset_le : ∫ t in {t : ℚ_[p] | (1 : ℝ) ≤ ‖t‖}, hlpKernel (p := p) lam mu nu (y * t) y *
      testFn2 p α q ε (y * t) ∂(padicHaar p) ≤
      ∫ t, hlpKernel (p := p) lam mu nu (y * t) y * testFn2 p α q ε (y * t) ∂(padicHaar p) :=
    setIntegral_le_integral hint_t hnn_t
  have hcongr : ∫ t in {t : ℚ_[p] | (1 : ℝ) ≤ ‖t‖}, hlpKernel (p := p) lam mu nu (y * t) y *
      testFn2 p α q ε (y * t) ∂(padicHaar p) =
      ∫ t in {t : ℚ_[p] | (1 : ℝ) ≤ ‖t‖},
        ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) * ‖t‖ ^ (mu - lam - (α + 1) / q - ε / q)
        ∂(padicHaar p) := by
    refine setIntegral_congr_fun hS_meas fun t ht ↦ ?_
    have ht_pos : 0 < ‖t‖ := zero_lt_one.trans_le ht
    have ht0 : t ≠ 0 := norm_pos_iff.mp ht_pos
    have hyt_mem : (1 : ℝ) ≤ ‖y * t‖ := by
      rw [norm_mul]
      exact one_le_mul_of_one_le_of_one_le hy ht
    have hkern : hlpKernel (p := p) lam mu nu (y * t) y =
        ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ (mu - lam) := by
      have hmul := hlpKernel_mul_left (p := p) (lam := lam) (mu := mu) (nu := nu) (a := y)
        (x := t) (y := 1) hy0
      rw [mul_one] at hmul
      have h1t : ‖(1 : ℚ_[p])‖ ≤ ‖t‖ := by rw [norm_one]; exact ht
      rw [hmul, hlpKernel_of_norm_ge ht0 one_ne_zero h1t, norm_one, Real.one_rpow, mul_one]
    rw [hkern, testFn2, Set.indicator_of_mem hyt_mem, norm_mul,
      Real.mul_rpow hy_pos.le (norm_nonneg t)]
    have hy_rpow : ‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q - ε / q) =
        ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    have ht_rpow : ‖t‖ ^ (mu - lam) * ‖t‖ ^ (-(α + 1) / q - ε / q) =
        ‖t‖ ^ (mu - lam - (α + 1) / q - ε / q) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ (mu - lam) *
          (‖y‖ ^ (-(α + 1) / q - ε / q) * ‖t‖ ^ (-(α + 1) / q - ε / q))
        = (‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q - ε / q)) *
            (‖t‖ ^ (mu - lam) * ‖t‖ ^ (-(α + 1) / q - ε / q)) := by ring
      _ = ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) *
            ‖t‖ ^ (mu - lam - (α + 1) / q - ε / q) := by rw [hy_rpow, ht_rpow]
  have hset_eq : ∫ t in {t : ℚ_[p] | (1 : ℝ) ≤ ‖t‖},
      ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) * ‖t‖ ^ (mu - lam - (α + 1) / q - ε / q)
      ∂(padicHaar p) =
      ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (mu - lam - (α + 1) / q - ε / q + 1))) := by
    rw [integral_const_mul, setIntegral_norm_rpow_ge_one (p := p) hmu]
  have hle_t := (hset_eq.symm.trans hcongr.symm).trans_le hset_le
  have hmul_le := mul_le_mul_of_nonneg_left hle_t hy_pos.le
  have hlhs : (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (mu - lam - (α + 1) / q - ε / q + 1)) *
      ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q - ε / q) =
      ‖y‖ * (‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (mu - lam - (α + 1) / q - ε / q + 1)))) := by
    have hy_rpow : ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q - ε / q) =
        ‖y‖ * ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) := by
      have hexp : mu + nu + 1 - lam - (α + 1) / q - ε / q =
          1 + (mu + nu - lam - (α + 1) / q - ε / q) := by ring
      rw [hexp, Real.rpow_add hy_pos, Real.rpow_one]
    rw [hy_rpow]; ring
  rw [hlpOp_eq_integral, integral_padicHaar_eq_norm_mul_comp_mul_left hy0, hlhs]
  exact hmul_le

private lemma hlpOp_testFn1_borderline_lower {lam mu nu q r α β : ℝ} (hq : 0 < q)
    (htau : lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q)
    (halpha : α + 1 = q * (mu + 1)) {y : ℚ_[p]} (hy : (1 : ℝ) ≤ ‖y‖)
    (hint : Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q 1 x)
      (padicHaar p)) :
    (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(β + 1) / r) ≤
      hlpOp p lam mu nu (testFn1 p α q 1) y := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hv_le : y.valuation ≤ 0 := valuation_nonpos_of_one_le_norm hy
  have hmu_eq : (α + 1) / q = mu + 1 := by
    field_simp [hq.ne'] at halpha ⊢
    linarith
  have h1 : mu + nu - lam + (-(α + 1) / q + 1 / q) = -(β + 1) / r - 1 + 1 / q := by
    rw [htau, neg_div, hmu_eq]; ring
  have h2 : mu + (-(α + 1) / q + 1 / q) = -1 + 1 / q := by
    rw [neg_div, hmu_eq]; ring
  have hint_t : Integrable (fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn1 p α q 1 (y * t)) (padicHaar p) :=
    (integrable_comp_mul_left_padicHaar_iff hy0
      (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q 1 x)).mpr hint
  have hnn_t : 0 ≤ᵐ[padicHaar p] fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn1 p α q 1 (y * t) :=
    .of_forall fun t ↦ mul_nonneg (hlpKernel_nonneg lam mu nu _ _) (testFn1_nonneg p (y * t))
  have hset_le : ∫ t in padicBall p y.valuation \ {0},
      hlpKernel (p := p) lam mu nu (y * t) y * testFn1 p α q 1 (y * t) ∂(padicHaar p) ≤
      ∫ t, hlpKernel (p := p) lam mu nu (y * t) y * testFn1 p α q 1 (y * t) ∂(padicHaar p) :=
    setIntegral_le_integral hint_t hnn_t
  have hcongr : ∫ t in padicBall p y.valuation \ {0},
      hlpKernel (p := p) lam mu nu (y * t) y * testFn1 p α q 1 (y * t) ∂(padicHaar p) =
      ∫ t in padicBall p y.valuation \ {0},
        ‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) * ‖t‖ ^ (-1 + 1 / q) ∂(padicHaar p) := by
    refine setIntegral_congr_fun (measurableSet_padicBall_sdiff_zero (p := p) y.valuation)
      fun t ht ↦ ?_
    have ht0 : t ≠ 0 := ht.2
    have hyt0 : y * t ≠ 0 := mul_ne_zero hy0 ht0
    have ht_le_1 : ‖t‖ ≤ 1 := by
      have hz := mem_padicBall_iff.mp ht.1
      have hp_le : (p : ℝ) ^ y.valuation ≤ (p : ℝ) ^ (0 : ℤ) :=
        (zpow_le_zpow_iff_right₀ prime_one_lt_real').mpr hv_le
      simpa using hz.trans hp_le
    have hyt_mem : y * t ∈ padicBall p 0 \ {0} := by
      refine ⟨?_, hyt0⟩
      rw [mem_padicBall_iff, zpow_zero, norm_mul, Padic.norm_eq_zpow_neg_valuation hy0]
      have hz := mem_padicBall_iff.mp ht.1
      calc (p : ℝ) ^ (-y.valuation) * ‖t‖ ≤ (p : ℝ) ^ (-y.valuation) * (p : ℝ) ^ y.valuation :=
            mul_le_mul_of_nonneg_left hz (zpow_pos prime_pos_real' _).le
        _ = 1 := by rw [← zpow_add₀ prime_pos_real'.ne']; simp
    have hkern : hlpKernel (p := p) lam mu nu (y * t) y = ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ mu := by
      have hmul := hlpKernel_mul_left (p := p) (lam := lam) (mu := mu) (nu := nu) (a := y)
        (x := t) (y := 1) hy0
      rw [mul_one] at hmul
      have ht1 : ‖t‖ ≤ ‖(1 : ℚ_[p])‖ := by rw [norm_one]; exact ht_le_1
      rw [hmul, hlpKernel_of_norm_le ht0 one_ne_zero ht1, norm_one, Real.one_rpow, mul_one]
    rw [hkern, testFn1, Set.indicator_of_mem hyt_mem, norm_mul,
      Real.mul_rpow hy_pos.le (norm_nonneg t)]
    have hy_rpow : ‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q + 1 / q) =
        ‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) := by
      rw [← Real.rpow_add hy_pos, h1]
    have ht_rpow : ‖t‖ ^ mu * ‖t‖ ^ (-(α + 1) / q + 1 / q) = ‖t‖ ^ (-1 + 1 / q) := by
      rw [← Real.rpow_add (norm_pos_iff.mpr ht0), h2]
    calc ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ mu *
          (‖y‖ ^ (-(α + 1) / q + 1 / q) * ‖t‖ ^ (-(α + 1) / q + 1 / q))
        = (‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q + 1 / q)) *
            (‖t‖ ^ mu * ‖t‖ ^ (-(α + 1) / q + 1 / q)) := by ring
      _ = ‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) * ‖t‖ ^ (-1 + 1 / q) := by rw [hy_rpow, ht_rpow]
  have hs_gt : -1 < -1 + 1 / q := by linarith [one_div_pos.mpr hq]
  have hball := setIntegral_norm_rpow_ball (p := p) hs_gt y.valuation
  have hball_eval : ∫ t in padicBall p y.valuation \ {0}, ‖t‖ ^ (-1 + 1 / q) ∂(padicHaar p) =
      (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(1 / q)) := by
    rw [hball, show -1 + 1 / q + 1 = 1 / q by ring, zpow_valuation_mul_eq_norm_rpow hy0 (1 / q)]
    ring
  have hset_eq : ∫ t in padicBall p y.valuation \ {0},
      ‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) * ‖t‖ ^ (-1 + 1 / q) ∂(padicHaar p) =
      ‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(1 / q))) := by
    rw [integral_const_mul, hball_eval]
  have hle_t := (hset_eq.symm.trans hcongr.symm).trans_le hset_le
  have hmul_le := mul_le_mul_of_nonneg_left hle_t hy_pos.le
  have hlhs : (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(β + 1) / r) =
      ‖y‖ * (‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(1 / q)))) := by
    have hy_rpow : ‖y‖ ^ (-(β + 1) / r) =
        ‖y‖ * (‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) * ‖y‖ ^ (-(1 / q))) := by
      symm
      calc ‖y‖ * (‖y‖ ^ (-(β + 1) / r - 1 + 1 / q) * ‖y‖ ^ (-(1 / q)))
          = ‖y‖ ^ (1 : ℝ) * ‖y‖ ^ (-(β + 1) / r - 1 + 1 / q + -(1 / q)) := by
            rw [Real.rpow_one, ← Real.rpow_add hy_pos]
        _ = ‖y‖ ^ (1 + (-(β + 1) / r - 1 + 1 / q + -(1 / q))) := by
            rw [← Real.rpow_add hy_pos]
        _ = ‖y‖ ^ (-(β + 1) / r) := by congr 1; ring
    rw [hy_rpow]; ring
  rw [hlpOp_eq_integral, integral_padicHaar_eq_norm_mul_comp_mul_left hy0, hlhs]
  exact hmul_le

private lemma hlpOp_testFn2_borderline_lower {lam mu nu q r α β : ℝ} (hq : 0 < q)
    (htau : lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q)
    (halpha : q * (mu + 1 - lam) = α + 1) {y : ℚ_[p]} (hy : y ∈ padicBall p 0 \ {0})
    (hint : Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q 1 x)
      (padicHaar p)) :
    (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(β + 1) / r) ≤
      hlpOp p lam mu nu (testFn2 p α q 1) y := by
  have hy0 : y ≠ 0 := hy.2
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hv_ge : 0 ≤ y.valuation :=
    valuation_nonneg_of_norm_le_one hy0 (by simpa using mem_padicBall_iff.mp hy.1)
  have hmu_eq : (α + 1) / q = mu + 1 - lam := by
    field_simp [hq.ne'] at halpha ⊢
    linarith
  have h1 : mu + nu - lam + (-(α + 1) / q - 1 / q) = -(β + 1) / r - 1 - 1 / q := by
    rw [htau, neg_div, hmu_eq]; ring
  have h2 : mu - lam + (-(α + 1) / q - 1 / q) = -1 - 1 / q := by
    rw [neg_div, hmu_eq]; ring
  have hint_t : Integrable (fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn2 p α q 1 (y * t)) (padicHaar p) :=
    (integrable_comp_mul_left_padicHaar_iff hy0
      (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q 1 x)).mpr hint
  have hnn_t : 0 ≤ᵐ[padicHaar p] fun t ↦ hlpKernel (p := p) lam mu nu (y * t) y *
      testFn2 p α q 1 (y * t) :=
    .of_forall fun t ↦ mul_nonneg (hlpKernel_nonneg lam mu nu _ _) (testFn2_nonneg p (y * t))
  have hset_le : ∫ t in {t : ℚ_[p] | (p : ℝ) ^ y.valuation ≤ ‖t‖},
      hlpKernel (p := p) lam mu nu (y * t) y * testFn2 p α q 1 (y * t) ∂(padicHaar p) ≤
      ∫ t, hlpKernel (p := p) lam mu nu (y * t) y * testFn2 p α q 1 (y * t) ∂(padicHaar p) :=
    setIntegral_le_integral hint_t hnn_t
  have hcongr : ∫ t in {t : ℚ_[p] | (p : ℝ) ^ y.valuation ≤ ‖t‖},
      hlpKernel (p := p) lam mu nu (y * t) y * testFn2 p α q 1 (y * t) ∂(padicHaar p) =
      ∫ t in {t : ℚ_[p] | (p : ℝ) ^ y.valuation ≤ ‖t‖},
        ‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) * ‖t‖ ^ (-1 - 1 / q) ∂(padicHaar p) := by
    refine setIntegral_congr_fun (measurableSet_ge_zpow (p := p) y.valuation) fun t ht ↦ ?_
    have ht_one_le : (1 : ℝ) ≤ ‖t‖ := by
      have hp_le : (p : ℝ) ^ (0 : ℤ) ≤ (p : ℝ) ^ y.valuation :=
        (zpow_le_zpow_iff_right₀ prime_one_lt_real').mpr hv_ge
      simpa using hp_le.trans ht
    have ht_pos : 0 < ‖t‖ := zero_lt_one.trans_le ht_one_le
    have ht0 : t ≠ 0 := norm_pos_iff.mp ht_pos
    have hyt_mem : (1 : ℝ) ≤ ‖y * t‖ := by
      rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hy0]
      calc (1 : ℝ) = (p : ℝ) ^ (-y.valuation) * (p : ℝ) ^ y.valuation := by
            rw [← zpow_add₀ prime_pos_real'.ne']; simp
        _ ≤ (p : ℝ) ^ (-y.valuation) * ‖t‖ :=
            mul_le_mul_of_nonneg_left ht (zpow_pos prime_pos_real' _).le
    have hkern : hlpKernel (p := p) lam mu nu (y * t) y =
        ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ (mu - lam) := by
      have hmul := hlpKernel_mul_left (p := p) (lam := lam) (mu := mu) (nu := nu) (a := y)
        (x := t) (y := 1) hy0
      rw [mul_one] at hmul
      have h1t : ‖(1 : ℚ_[p])‖ ≤ ‖t‖ := by rw [norm_one]; exact ht_one_le
      rw [hmul, hlpKernel_of_norm_ge ht0 one_ne_zero h1t, norm_one, Real.one_rpow, mul_one]
    rw [hkern, testFn2, Set.indicator_of_mem hyt_mem, norm_mul,
      Real.mul_rpow hy_pos.le (norm_nonneg t)]
    have hy_rpow : ‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q - 1 / q) =
        ‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) := by
      rw [← Real.rpow_add hy_pos, h1]
    have ht_rpow : ‖t‖ ^ (mu - lam) * ‖t‖ ^ (-(α + 1) / q - 1 / q) = ‖t‖ ^ (-1 - 1 / q) := by
      rw [← Real.rpow_add ht_pos, h2]
    calc ‖y‖ ^ (mu + nu - lam) * ‖t‖ ^ (mu - lam) *
          (‖y‖ ^ (-(α + 1) / q - 1 / q) * ‖t‖ ^ (-(α + 1) / q - 1 / q))
        = (‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q - 1 / q)) *
            (‖t‖ ^ (mu - lam) * ‖t‖ ^ (-(α + 1) / q - 1 / q)) := by ring
      _ = ‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) * ‖t‖ ^ (-1 - 1 / q) := by rw [hy_rpow, ht_rpow]
  have hs_lt : -1 - 1 / q < -1 := by linarith [one_div_pos.mpr hq]
  have hge := setIntegral_norm_rpow_ge (p := p) hs_lt y.valuation
  have hge_eval : ∫ t in {t : ℚ_[p] | (p : ℝ) ^ y.valuation ≤ ‖t‖}, ‖t‖ ^ (-1 - 1 / q)
      ∂(padicHaar p) =
      (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (1 / q) := by
    rw [hge, show -1 - 1 / q + 1 = -(1 / q) by ring,
      zpow_valuation_mul_eq_norm_rpow hy0 (-(1 / q)), neg_neg]
    ring
  have hset_eq : ∫ t in {t : ℚ_[p] | (p : ℝ) ^ y.valuation ≤ ‖t‖},
      ‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) * ‖t‖ ^ (-1 - 1 / q) ∂(padicHaar p) =
      ‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (1 / q)) := by
    rw [integral_const_mul, hge_eval]
  have hle_t := (hset_eq.symm.trans hcongr.symm).trans_le hset_le
  have hmul_le := mul_le_mul_of_nonneg_left hle_t hy_pos.le
  have hlhs : (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (-(β + 1) / r) =
      ‖y‖ * (‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q))) * ‖y‖ ^ (1 / q))) := by
    have hy_rpow : ‖y‖ ^ (-(β + 1) / r) =
        ‖y‖ * (‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) * ‖y‖ ^ (1 / q)) := by
      symm
      calc ‖y‖ * (‖y‖ ^ (-(β + 1) / r - 1 - 1 / q) * ‖y‖ ^ (1 / q))
          = ‖y‖ ^ (1 : ℝ) * ‖y‖ ^ (-(β + 1) / r - 1 - 1 / q + 1 / q) := by
            rw [Real.rpow_one, ← Real.rpow_add hy_pos]
        _ = ‖y‖ ^ (1 + (-(β + 1) / r - 1 - 1 / q + 1 / q)) := by
            rw [← Real.rpow_add hy_pos]
        _ = ‖y‖ ^ (-(β + 1) / r) := by congr 1; ring
    rw [hy_rpow]; ring
  rw [hlpOp_eq_integral, integral_padicHaar_eq_norm_mul_comp_mul_left hy0, hlhs]
  exact hmul_le

/-- Necessity of the parameter conditions for $L^q_\alpha(\mathbb{Q}_p^*) \to
L^r_\beta(\mathbb{Q}_p^*)$ boundedness of $H_{\lambda, \mu, \nu}$ when $1 \le q, r < \infty$. -/
theorem hlp_bounded_necessity {lam mu nu q r α β : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β) :
    hlpParamCond lam mu nu q r α β := by
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < r := by linarith
  have htest1_int : ∀ ε : ℝ, 0 < ε → -1 < mu - (α + 1) / q + ε / q := by
    intro ε hε
    have hf1 : MemLp (testFn1 p α q ε) (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
      memLp_testFn1 hq_pos hε
    have hae : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q ε x)
          (padicHaar p) :=
      (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf1)
    obtain ⟨y, hy_ge, hy_int⟩ := exists_mem_of_ae_of_pos_measure p (padicHaar_ge_one_pos p) hae
    exact (integrable_mul_testFn1_iff_of_one_le_norm p hy_ge).mp hy_int
  have htest2_int : ∀ ε : ℝ, 0 < ε → mu - lam - (α + 1) / q - ε / q < -1 := by
    intro ε hε
    have hf2 : MemLp (testFn2 p α q ε) (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
      memLp_testFn2 hq_pos hε
    have hae : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q ε x)
          (padicHaar p) :=
      (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf2)
    obtain ⟨y, hy_ball, hy_int⟩ :=
      exists_mem_of_ae_of_pos_measure p (padicHaar_ball_sdiff_zero_pos p) hae
    exact (integrable_mul_testFn2_iff_of_ball p hy_ball).mp hy_int
  set tau : ℝ := mu + nu + 1 + (β + 1) / r - (α + 1) / q - lam
  have htau_ge : 0 ≤ tau := by
    by_contra! htau_lt
    set ε : ℝ := (-q * tau) / 2
    have hε : 0 < ε := by
      have hqt : 0 < -q * tau := by nlinarith
      dsimp only [ε]
      linarith
    have hmu := htest1_int ε hε
    have hf1 : MemLp (testFn1 p α q ε) (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
      memLp_testFn1 hq_pos hε
    have hae : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q ε x)
          (padicHaar p) :=
      (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf1)
    set c₁ : ℝ := (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(mu - (α + 1) / q + ε / q + 1)))
    have hc₁ : 0 < c₁ := by
      have hden : 0 < 1 - (p : ℝ) ^ (-(mu - (α + 1) / q + ε / q + 1)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real' (by linarith))
      exact div_pos one_sub_prime_inv_pos' hden
    have hlow : ∀ᵐ y ∂(padicHaar p), y ∈ padicBall p 0 \ {0} →
        c₁ * ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q + ε / q) ≤
          hlpOp p lam mu nu (testFn1 p α q ε) y := by
      filter_upwards [hae] with y hy_int hy_mem
      exact hlpOp_testFn1_lower_ball p hmu hy_mem hy_int
    have hexp : β + r * (mu + nu + 1 - lam - (α + 1) / q + ε / q) ≤ -1 := by
      have h1 : β + r * (mu + nu + 1 - lam - (α + 1) / q + ε / q) =
          -1 + r * (tau + ε / q) := by
        dsimp only [tau]
        field_simp [hr_pos.ne', hq_pos.ne']
        ring
      have h2 : tau + ε / q < 0 := by
        have heq : ε / q = -tau / 2 := by
          dsimp only [ε]
          field_simp [hq_pos.ne']
        linarith
      nlinarith
    exact not_memLp_of_ae_ball_lower p hr_pos hc₁ hexp hlow (hB.memLp hf1)
  have htau_le : tau ≤ 0 := by
    by_contra! htau_gt
    set ε : ℝ := (q * tau) / 2
    have hε : 0 < ε := by
      have hqt : 0 < q * tau := mul_pos hq_pos htau_gt
      dsimp only [ε]
      linarith
    have hmu := htest2_int ε hε
    have hf2 : MemLp (testFn2 p α q ε) (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
      memLp_testFn2 hq_pos hε
    have hae : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q ε x)
          (padicHaar p) :=
      (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf2)
    set c₂ : ℝ := (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (mu - lam - (α + 1) / q - ε / q + 1))
    have hc₂ : 0 < c₂ := by
      have hden : 0 < 1 - (p : ℝ) ^ (mu - lam - (α + 1) / q - ε / q + 1) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real' (by linarith))
      exact div_pos one_sub_prime_inv_pos' hden
    have hlow : ∀ᵐ y ∂(padicHaar p), (1 : ℝ) ≤ ‖y‖ →
        c₂ * ‖y‖ ^ (mu + nu + 1 - lam - (α + 1) / q - ε / q) ≤
          hlpOp p lam mu nu (testFn2 p α q ε) y := by
      filter_upwards [hae] with y hy_int hy_ge
      exact hlpOp_testFn2_lower_ge_one p hmu hy_ge hy_int
    have hexp : -1 ≤ β + r * (mu + nu + 1 - lam - (α + 1) / q - ε / q) := by
      have h1 : β + r * (mu + nu + 1 - lam - (α + 1) / q - ε / q) =
          -1 + r * (tau - ε / q) := by
        dsimp only [tau]
        field_simp [hr_pos.ne', hq_pos.ne']
        ring
      have h2 : 0 < tau - ε / q := by
        have heq : ε / q = tau / 2 := by
          dsimp only [ε]
          field_simp [hq_pos.ne']
        linarith
      nlinarith
    exact not_memLp_of_ae_ge_one_lower p hr_pos hc₂ hexp hlow (hB.memLp hf2)
  have hlam : lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q := by
    have htau0 : tau = 0 := le_antisymm htau_le htau_ge
    dsimp only [tau] at htau0
    linarith
  have halpha_le : α + 1 ≤ q * (mu + 1) := by
    by_contra! hgt
    set ε : ℝ := ((α + 1) - q * (mu + 1)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hmu := htest1_int ε hε
    have hq_mul := mul_lt_mul_of_pos_left hmu hq_pos
    field_simp [hq_pos.ne'] at hq_mul
    dsimp only [ε] at hq_mul
    linarith
  have halpha_ge : q * (mu + 1 - lam) ≤ α + 1 := by
    by_contra! hlt
    set ε : ℝ := (q * (mu + 1 - lam) - (α + 1)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hmu := htest2_int ε hε
    have hq_mul := mul_lt_mul_of_pos_left hmu hq_pos
    field_simp [hq_pos.ne'] at hq_mul
    dsimp only [ε] at hq_mul
    linarith
  have halpha_lt : α + 1 < q * (mu + 1) := by
    refine lt_of_le_of_ne halpha_le fun heq ↦ ?_
    have hf1 : MemLp (testFn1 p α q 1) (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
      memLp_testFn1 hq_pos one_pos
    have hae : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn1 p α q 1 x)
          (padicHaar p) :=
      (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf1)
    set c₃ : ℝ := (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q)))
    have hc₃ : 0 < c₃ := by
      have hden : 0 < 1 - (p : ℝ) ^ (-(1 / q)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real'
          (neg_neg_of_pos (one_div_pos.mpr hq_pos)))
      exact div_pos one_sub_prime_inv_pos' hden
    have hlow : ∀ᵐ y ∂(padicHaar p), (1 : ℝ) ≤ ‖y‖ →
        c₃ * ‖y‖ ^ (-(β + 1) / r) ≤ hlpOp p lam mu nu (testFn1 p α q 1) y := by
      filter_upwards [hae] with y hy_int hy_ge
      exact hlpOp_testFn1_borderline_lower p hq_pos hlam heq hy_ge hy_int
    have hexp : -1 ≤ β + r * (-(β + 1) / r) := by
      field_simp [hr_pos.ne']
      linarith
    exact not_memLp_of_ae_ge_one_lower p hr_pos hc₃ hexp hlow (hB.memLp hf1)
  have halpha_gt : q * (mu + 1 - lam) < α + 1 := by
    refine lt_of_le_of_ne halpha_ge fun heq ↦ ?_
    have hf2 : MemLp (testFn2 p α q 1) (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
      memLp_testFn2 hq_pos one_pos
    have hae : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2 p α q 1 x)
          (padicHaar p) :=
      (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf2)
    set c₄ : ℝ := (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(1 / q)))
    have hc₄ : 0 < c₄ := by
      have hden : 0 < 1 - (p : ℝ) ^ (-(1 / q)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real'
          (neg_neg_of_pos (one_div_pos.mpr hq_pos)))
      exact div_pos one_sub_prime_inv_pos' hden
    have hlow : ∀ᵐ y ∂(padicHaar p), y ∈ padicBall p 0 \ {0} →
        c₄ * ‖y‖ ^ (-(β + 1) / r) ≤ hlpOp p lam mu nu (testFn2 p α q 1) y := by
      filter_upwards [hae] with y hy_int hy_mem
      exact hlpOp_testFn2_borderline_lower p hq_pos hlam heq hy_mem hy_int
    have hexp : β + r * (-(β + 1) / r) ≤ -1 := by
      field_simp [hr_pos.ne']
      linarith
    exact not_memLp_of_ae_ball_lower p hr_pos hc₄ hexp hlow (hB.memLp hf2)
  exact (hlpParamCond_iff_alpha hq_pos hr_pos).mpr ⟨hlam, halpha_gt, halpha_lt⟩

/-- Equivalent $\alpha$-inequality form of the necessary boundedness conditions for
$H_{\lambda, \mu, \nu} \colon L^q_\alpha(\mathbb{Q}_p^*) \to L^r_\beta(\mathbb{Q}_p^*)$
($1 \le q, r < \infty$). -/
theorem hlp_bounded_necessity_alpha {lam mu nu q r α β : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β) :
    lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q ∧
      q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1) :=
  (hlpParamCond_iff_alpha (by linarith) (by linarith)).mp (hlp_bounded_necessity p hq hr hB)

end Necessity

/-! ### Sufficiency: Case I ($1 < q \le r < \infty$) -/

section CaseI

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Parameterized weighted off-diagonal Schur norm bound for $H_{\lambda, \mu, \nu}$ when
$1 < q \le r < \infty$: any splitting $(s, t)$ with $1/s + 1/t = 1$ and any shift $A \in \mathbb{R}$
satisfying the four strict open-interval inequalities yields $L^q_\alpha \to L^r_\beta$
boundedness with an explicit product bound in terms of `hlpKernelConst`. -/
theorem hlp_caseI_bound {lam mu nu q q' r α β s t A : ℝ}
    (hq : 1 < q) (hqr : q ≤ r) (hq_conj : q.HolderConjugate q')
    (hcond : hlpParamCond lam mu nu q r α β) (hst : s.HolderConjugate t)
    (hA1 : -1 / q' - mu / s < A) (hA2 : A < -1 / q' - mu / s + lam / s)
    (hA3 : -(β + 1) / r - nu - mu / s - 1 / q' + lam / s < A)
    (hA4 : A < -(β + 1) / r - nu - mu / s - 1 / q' + lam) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β ∧
      hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β ≤
        (hlpKernelConst p (mu / s * q' + A * q') (lam / s * q')) ^ (1 / q') *
          (hlpKernelConst p
            (nu / t * r + r * (nu / s + mu / s + A + 1 / q' - lam / s) + β)
            (lam / t * r)) ^ (1 / r) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hr_pos : 0 < r := hq_pos.trans_le hqr
  have hq'_pos : 0 < q' := hq_conj.symm.pos
  have hs_pos : 0 < s := hst.pos
  have ht_pos : 0 < t := hst.symm.pos
  have hq_sum : 1 / q + 1 / q' = 1 := by simpa using hq_conj.one_div_add_one_div
  have hs_sum : 1 / s + 1 / t = 1 := by simpa using hst.one_div_add_one_div
  set B : ℝ := r * (nu / s + mu / s + A + 1 / q' - lam / s)
  set a₁ : ℝ := mu / s * q' + A * q'
  set lam₁ : ℝ := lam / s * q'
  set b₂ : ℝ := nu / t * r + B + β
  set lam₂ : ℝ := lam / t * r
  have ha₁ : -1 < a₁ := by
    have hmul := mul_lt_mul_of_pos_right hA1 hq'_pos
    dsimp only [a₁]
    field_simp [hq'_pos.ne'] at hmul ⊢
    linarith
  have hlam₁ : 0 < lam₁ - a₁ - 1 := by
    have hmul := mul_lt_mul_of_pos_right hA2 hq'_pos
    dsimp only [a₁, lam₁]
    field_simp [hq'_pos.ne'] at hmul ⊢
    linarith
  have hnu_split : nu / s + nu / t = nu := by
    calc nu / s + nu / t = nu * (1 / s + 1 / t) := by ring
      _ = nu := by rw [hs_sum, mul_one]
  have hlam_split : lam / s + lam / t = lam := by
    calc lam / s + lam / t = lam * (1 / s + 1 / t) := by ring
      _ = lam := by rw [hs_sum, mul_one]
  have hb₂ : -1 < b₂ := by
    have hlt : -(β + 1) / r < nu + mu / s + A + 1 / q' - lam / s := by linarith [hA3]
    have hmul : -(β + 1) < r * (nu + mu / s + A + 1 / q' - lam / s) := by
      have := mul_lt_mul_of_pos_left hlt hr_pos
      rwa [neg_div, mul_neg, mul_div_cancel₀ _ hr_pos.ne'] at this
    have heq : b₂ = r * (nu + mu / s + A + 1 / q' - lam / s) + β := by
      dsimp only [b₂, B]
      linear_combination r * hnu_split
    linarith
  have hlam₂ : 0 < lam₂ - b₂ - 1 := by
    have hneg : -(β + 1) / r = -((β + 1) / r) := neg_div _ _
    have hlt : (β + 1) / r < lam - nu - mu / s - A - 1 / q' := by linarith [hA4, hneg]
    have hmul : β + 1 < r * (lam - nu - mu / s - A - 1 / q') := by
      have := mul_lt_mul_of_pos_left hlt hr_pos
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
    have heq : lam₂ - b₂ - 1 = r * (lam - nu - mu / s - A - 1 / q') - (β + 1) := by
      dsimp only [b₂, lam₂, B]
      linear_combination r * hlam_split - r * hnu_split
    linarith
  set C₁ : ℝ := hlpKernelConst p a₁ lam₁
  set C₂ : ℝ := hlpKernelConst p b₂ lam₂
  have hC₁_pos : 0 < C₁ := hlpKernelConst_pos ha₁ hlam₁
  have hC₂_pos : 0 < C₂ := hlpKernelConst_pos hb₂ hlam₂
  set μ_t : Measure ℚ_[p] := weightedPadicMeasure p β
  set ν_s : Measure ℚ_[p] := weightedPadicMeasure p α
  set K : ℚ_[p] → ℚ_[p] → ℝ := fun y x ↦ hlpKernel (p := p) lam (mu - α) nu x y
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ_t.prod ν_s) :=
    ((measurable_hlpKernel lam (mu - α) nu).comp measurable_swap).aestronglyMeasurable
  have hK_nn : ∀ᵐ z ∂(μ_t.prod ν_s), 0 ≤ K z.1 z.2 :=
    .of_forall fun z ↦ hlpKernel_nonneg lam (mu - α) nu z.2 z.1
  have hp_lt : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  have hconj_enn : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := hq_conj.ennrealOfReal
  have hpq_enn : ENNReal.ofReal q ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hqr
  have hδ₁ : 0 ≤ 1 / s := one_div_nonneg.mpr hs_pos.le
  have hδ₂ : 0 ≤ 1 / t := one_div_nonneg.mpr ht_pos.le
  have hδ : 1 / s + 1 / t = 1 := hs_sum
  set h₁ : ℚ_[p] → ℝ := fun x ↦ ‖x‖ ^ (A + α / s - α / q')
  set h₂ : ℚ_[p] → ℝ := fun y ↦ ‖y‖ ^ (B / r)
  have hh₁ : AEStronglyMeasurable h₁ ν_s :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hh₁_pos : ∀ᵐ x ∂ν_s, 0 < h₁ x := by
    filter_upwards [ae_ne_zero_weightedPadicMeasure p α] with x hx
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  have hh₂ : AEStronglyMeasurable h₂ μ_t :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hh₂_nn : ∀ᵐ y ∂μ_t, 0 ≤ h₂ y :=
    .of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg y) _
  have hq'_toReal : (ENNReal.ofReal q').toReal = q' := ENNReal.toReal_ofReal hq'_pos.le
  have hr_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  have hrow_id : ∀ y x : ℚ_[p],
      ‖x‖ ^ α * (K y x ^ (1 / s * (ENNReal.ofReal q').toReal) *
          h₁ x ^ (ENNReal.ofReal q').toReal) =
        hlpKernel (p := p) lam₁ a₁ (nu / s * q') x y := by
    intro y x
    have hpow_pos : 0 < 1 / s * q' := mul_pos (one_div_pos.mpr hs_pos) hq'_pos
    rw [hq'_toReal]
    rcases eq_or_ne x 0 with rfl | hx
    · dsimp only [K]
      rw [hlpKernel_zero_left, Real.zero_rpow hpow_pos.ne', zero_mul, mul_zero, hlpKernel_zero_left]
    rcases eq_or_ne y 0 with rfl | hy
    · dsimp only [K]
      rw [hlpKernel_zero_right, Real.zero_rpow hpow_pos.ne', zero_mul, mul_zero,
        hlpKernel_zero_right]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    dsimp only [K, h₁]
    rw [hlpKernel_rpow hpow_pos x y, hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy,
      ← Real.rpow_mul (norm_nonneg x)]
    have hexp_x : α + 1 / s * q' * (mu - α) + (A + α / s - α / q') * q' = a₁ := by
      dsimp only [a₁]
      field_simp [hs_pos.ne', hq'_pos.ne']
      ring
    have hexp_y : 1 / s * q' * nu = nu / s * q' := by ring
    have hexp_l : 1 / s * q' * lam = lam₁ := by
      dsimp only [lam₁]
      ring
    rw [hexp_y, hexp_l]
    calc ‖x‖ ^ α * (‖x‖ ^ (1 / s * q' * (mu - α)) * ‖y‖ ^ (nu / s * q') /
          max ‖x‖ ‖y‖ ^ lam₁ * ‖x‖ ^ ((A + α / s - α / q') * q'))
        = (‖x‖ ^ α * ‖x‖ ^ (1 / s * q' * (mu - α)) * ‖x‖ ^ ((A + α / s - α / q') * q')) *
            ‖y‖ ^ (nu / s * q') / max ‖x‖ ‖y‖ ^ lam₁ := by ring
      _ = ‖x‖ ^ a₁ * ‖y‖ ^ (nu / s * q') / max ‖x‖ ‖y‖ ^ lam₁ := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, hexp_x]
  have hrow_int : ∀ᵐ y ∂μ_t,
      Integrable (fun x ↦ K y x ^ (1 / s * (ENNReal.ofReal q').toReal) *
        h₁ x ^ (ENNReal.ofReal q').toReal) ν_s := by
    filter_upwards [ae_ne_zero_weightedPadicMeasure p β] with y hy
    rw [integrable_weightedPadicMeasure_iff p α]
    simpa only [hrow_id y] using (integrable_hlpKernel_left_general_iff hy).mpr ⟨ha₁, hlam₁⟩
  have hrow : ∀ᵐ y ∂μ_t,
      ∫ x, K y x ^ (1 / s * (ENNReal.ofReal q').toReal) *
          h₁ x ^ (ENNReal.ofReal q').toReal ∂ν_s ≤
        C₁ * h₂ y ^ (ENNReal.ofReal q').toReal := by
    filter_upwards [ae_ne_zero_weightedPadicMeasure p β] with y hy
    rw [integral_weightedPadicMeasure p α]
    simp_rw [hrow_id y]
    rw [integral_hlpKernel_left_general ha₁ hlam₁ hy, hq'_toReal]
    have hexp : a₁ + nu / s * q' + 1 - lam₁ = B / r * q' := by
      dsimp only [a₁, lam₁, B]
      field_simp [hr_pos.ne', hq'_pos.ne', hs_pos.ne']
      ring
    dsimp only [h₂, C₁]
    rw [← Real.rpow_mul (norm_nonneg y), hexp]
  have hcol_id : ∀ x y : ℚ_[p],
      ‖y‖ ^ β * (K y x ^ (1 / t * (ENNReal.ofReal r).toReal) *
          h₂ y ^ (ENNReal.ofReal r).toReal) =
        hlpKernel (p := p) lam₂ ((mu - α) / t * r) b₂ x y := by
    intro x y
    have hpow_pos : 0 < 1 / t * r := mul_pos (one_div_pos.mpr ht_pos) hr_pos
    rw [hr_toReal]
    rcases eq_or_ne x 0 with rfl | hx
    · dsimp only [K]
      rw [hlpKernel_zero_left, Real.zero_rpow hpow_pos.ne', zero_mul, mul_zero, hlpKernel_zero_left]
    rcases eq_or_ne y 0 with rfl | hy
    · dsimp only [K]
      rw [hlpKernel_zero_right, Real.zero_rpow hpow_pos.ne', zero_mul, mul_zero,
        hlpKernel_zero_right]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    dsimp only [K, h₂]
    rw [hlpKernel_rpow hpow_pos x y, hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy,
      ← Real.rpow_mul (norm_nonneg y)]
    have hexp_y : β + 1 / t * r * nu + B / r * r = b₂ := by
      dsimp only [b₂]
      field_simp [hr_pos.ne', ht_pos.ne']
      ring
    have hexp_x : 1 / t * r * (mu - α) = (mu - α) / t * r := by ring
    have hexp_l : 1 / t * r * lam = lam₂ := by
      dsimp only [lam₂]
      ring
    rw [hexp_x, hexp_l]
    calc ‖y‖ ^ β * (‖x‖ ^ ((mu - α) / t * r) * ‖y‖ ^ (1 / t * r * nu) /
          max ‖x‖ ‖y‖ ^ lam₂ * ‖y‖ ^ (B / r * r))
        = ‖x‖ ^ ((mu - α) / t * r) *
            (‖y‖ ^ β * ‖y‖ ^ (1 / t * r * nu) * ‖y‖ ^ (B / r * r)) /
            max ‖x‖ ‖y‖ ^ lam₂ := by ring
      _ = ‖x‖ ^ ((mu - α) / t * r) * ‖y‖ ^ b₂ / max ‖x‖ ‖y‖ ^ lam₂ := by
          rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos, hexp_y]
  have hcol_int : ∀ᵐ x ∂ν_s,
      Integrable (fun y ↦ K y x ^ (1 / t * (ENNReal.ofReal r).toReal) *
        h₂ y ^ (ENNReal.ofReal r).toReal) μ_t := by
    filter_upwards [ae_ne_zero_weightedPadicMeasure p α] with x hx
    rw [integrable_weightedPadicMeasure_iff p β]
    simpa only [hcol_id x] using (integrable_hlpKernel_right_general_iff hx).mpr ⟨hb₂, hlam₂⟩
  have hcol : ∀ᵐ x ∂ν_s,
      ∫ y, K y x ^ (1 / t * (ENNReal.ofReal r).toReal) *
          h₂ y ^ (ENNReal.ofReal r).toReal ∂μ_t ≤
        C₂ * h₁ x ^ (ENNReal.ofReal r).toReal := by
    filter_upwards [ae_ne_zero_weightedPadicMeasure p α] with x hx
    rw [integral_weightedPadicMeasure p β]
    simp_rw [hcol_id x]
    rw [integral_hlpKernel_right_general hb₂ hlam₂ hx, hr_toReal]
    have hlam_eq := hcond.1
    have hexp : (mu - α) / t * r + b₂ + 1 - lam₂ = (A + α / s - α / q') * r := by
      have h_s_t : 1 / s + 1 / t = 1 := hs_sum
      have h_q_q' : 1 / q + 1 / q' = 1 := hq_sum
      have h_α : α / q - α / t = α / s - α / q' := by
        linear_combination α * h_q_q' - α * h_s_t
      have hmu_st : mu / s + mu / t = mu := by
        calc mu / s + mu / t = mu * (1 / s + 1 / t) := by ring
          _ = mu := by rw [h_s_t, mul_one]
      have hr_beta : r * ((β + 1) / r) = β + 1 := mul_div_cancel₀ _ hr_pos.ne'
      have h1 : (mu - α) / t * r + b₂ + 1 - lam₂ =
          r * ((mu + nu + (β + 1) / r - lam) + A + 1 / q' - α / t) := by
        dsimp only [b₂, lam₂, B]
        linear_combination r * hmu_st + r * hnu_split - r * hlam_split - hr_beta
      have h2 : mu + nu + (β + 1) / r - lam = (α + 1) / q - 1 := by linarith
      have h3 : (α + 1) / q - 1 + A + 1 / q' - α / t = A + α / s - α / q' := by
        have hqq' : 1 / q + 1 / q' - 1 = 0 := by linarith
        linear_combination hqq' + h_α
      rw [h1, h2, h3]
      ring
    dsimp only [h₁, C₂]
    rw [← Real.rpow_mul (norm_nonneg x), hexp]
  have hop_eq : ∀ f : ℚ_[p] → ℝ,
      (fun y ↦ ∫ x, K y x * f x ∂ν_s) = hlpOp p lam mu nu f := by
    intro f
    ext y
    rw [hlpOp_eq_integral, integral_weightedPadicMeasure p α]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_padicHaar p] with x hx
    rcases eq_or_ne y 0 with rfl | hy
    · simp [K]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [K]
      rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy]
      calc ‖x‖ ^ α * (‖x‖ ^ (mu - α) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * f x)
          = (‖x‖ ^ α * ‖x‖ ^ (mu - α)) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * f x := by ring
        _ = ‖x‖ ^ mu * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * f x := by
            rw [← Real.rpow_add hx_pos, add_sub_cancel]
  have hint_eq : ∀ f : ℚ_[p] → ℝ, ∀ y : ℚ_[p],
      Integrable (fun x ↦ K y x * f x) ν_s ↔
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p) := by
    intro f y
    rw [integrable_weightedPadicMeasure_iff p α]
    refine integrable_congr ?_
    filter_upwards [ae_ne_zero_padicHaar p] with x hx
    rcases eq_or_ne y 0 with rfl | hy
    · simp [K]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [K]
      rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy]
      calc ‖x‖ ^ α * (‖x‖ ^ (mu - α) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * f x)
          = (‖x‖ ^ α * ‖x‖ ^ (mu - α)) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * f x := by ring
        _ = ‖x‖ ^ mu * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * f x := by
            rw [← Real.rpow_add hx_pos, add_sub_cancel]
  have hInt : ∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) ν_s →
      ∀ᵐ y ∂μ_t, Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p) := by
    intro f hf
    have hae := ae_integrable_integral_mul_weighted hK_meas hK_nn hp_lt hpq_enn
      ENNReal.ofReal_ne_top hδ₁ hδ₂ hδ hh₁ hh₁_pos hh₂ hh₂_nn hC₁_pos.le hC₂_pos.le
      hrow_int hrow hcol_int hcol hf
    filter_upwards [hae] with y hy
    exact (hint_eq f y).mp hy
  have hBound : ∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) ν_s →
      eLpNorm (hlpOp p lam mu nu f) (ENNReal.ofReal r) μ_t ≤
        ENNReal.ofReal (C₁ ^ (1 / q') * C₂ ^ (1 / r)) * eLpNorm f (ENNReal.ofReal q) ν_s := by
    intro f hf
    have hf_meas : AEStronglyMeasurable f ν_s := hf.aestronglyMeasurable
    have hnorm := eLpNorm_integral_mul_le_weighted hK_meas hK_nn hp_lt hpq_enn
      ENNReal.ofReal_ne_top hδ₁ hδ₂ hδ hh₁ hh₁_pos hh₂ hh₂_nn hC₁_pos.le hC₂_pos.le
      hrow_int hrow hcol_int hcol hf_meas
    simpa only [hop_eq f, hq'_toReal, hr_toReal] using hnorm
  refine ⟨?_, ?_⟩
  · rw [isHlpBounded_def]
    exact IsIntegralOpBounded.mk' (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _)
      (Real.rpow_nonneg hC₂_pos.le _)) hInt hBound
  · exact hlpOpNorm_le_of_bound p (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _)
      (Real.rpow_nonneg hC₂_pos.le _)) hBound

/-- Sufficiency of the parameter condition for $H_{\lambda, \mu, \nu} \colon L^q_\alpha \to
L^r_\beta$ when $1 < q \le r < \infty$. -/
theorem hlp_caseI_bounded {lam mu nu q r α β : ℝ} (hq : 1 < q) (hqr : q ≤ r)
    (hcond : hlpParamCond lam mu nu q r α β) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hr_pos : 0 < r := hq_pos.trans_le hqr
  have hlam_pos : 0 < lam := hcond.lam_pos hq_pos hr_pos
  have hq_conj : q.HolderConjugate q.conjExponent := .conjExponent hq
  set q' : ℝ := q.conjExponent
  have hst : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  set L₁ : ℝ := -1 / q' - mu / 2
  set L₂ : ℝ := -(β + 1) / r - nu - mu / 2 - 1 / q' + lam / 2
  set U₁ : ℝ := -1 / q' - mu / 2 + lam / 2
  set U₂ : ℝ := -(β + 1) / r - nu - mu / 2 - 1 / q' + lam
  have h11 : L₁ < U₁ := by dsimp only [L₁, U₁]; linarith
  have hq1 : -1 / q' = -(1 / q') := neg_div _ _
  have hneg : -(β + 1) / r = -((β + 1) / r) := neg_div _ _
  have h12 : L₁ < U₂ := by
    have h22 := hcond.2.2
    have hlt : (β + 1) / r < lam - nu := (div_lt_iff₀ hr_pos).mpr (by linarith)
    dsimp only [L₁, U₂]
    linarith [hlt, hneg, hq1]
  have h21 : L₂ < U₁ := by
    have h21' := hcond.2.1
    have hlt : -nu < (β + 1) / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
    dsimp only [L₂, U₁]
    linarith [hlt, hneg, hq1]
  have h22 : L₂ < U₂ := by dsimp only [L₂, U₂]; linarith
  have hLU : max L₁ L₂ < min U₁ U₂ := lt_min (max_lt h11 h21) (max_lt h12 h22)
  set A : ℝ := (max L₁ L₂ + min U₁ U₂) / 2
  have hA_gt : max L₁ L₂ < A := by dsimp only [A]; linarith
  have hA_lt : A < min U₁ U₂ := by dsimp only [A]; linarith
  exact (hlp_caseI_bound p hq hqr hq_conj hcond hst (lt_of_le_of_lt (le_max_left _ _) hA_gt)
    (lt_of_lt_of_le hA_lt (min_le_left _ _)) (lt_of_le_of_lt (le_max_right _ _) hA_gt)
    (lt_of_lt_of_le hA_lt (min_le_right _ _))).1

end CaseI

/-! ### Sufficiency: Case II ($1 = q \le r < \infty$) -/

section CaseII

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Sufficiency of the parameter condition for $H_{\lambda, \mu, \nu} \colon L^1_\alpha \to
L^r_\beta$ when $1 \le r < \infty$. -/
theorem hlp_caseII_bounded {lam mu nu r α β : ℝ} (hr : 1 ≤ r)
    (hcond : hlpParamCond lam mu nu 1 r α β) :
    IsHlpBounded p lam mu nu 1 (ENNReal.ofReal r) α β := by
  have hr_pos : 0 < r := by linarith
  have hlam_pos : 0 < lam := hcond.lam_pos one_pos hr_pos
  have hlam_eq : lam = mu + nu + (β + 1) / r - α := by
    have h1 := hcond.1
    linarith
  set L₁ : ℝ := -(nu / 2) - (β + 1) / r
  set L₂ : ℝ := (nu - lam) / 2
  set U₁ : ℝ := (lam - nu) / 2 - (β + 1) / r
  set U₂ : ℝ := nu / 2
  have h11 : L₁ < U₁ := by dsimp only [L₁, U₁]; linarith
  have h12 : L₁ < U₂ := by
    have : -nu < (β + 1) / r := (lt_div_iff₀ hr_pos).mpr (by linarith [hcond.2.1])
    dsimp only [L₁, U₂]
    linarith
  have h21 : L₂ < U₁ := by
    have : (β + 1) / r < lam - nu := (div_lt_iff₀ hr_pos).mpr (by linarith [hcond.2.2])
    dsimp only [L₂, U₁]
    linarith
  have h22 : L₂ < U₂ := by dsimp only [L₂, U₂]; linarith
  have hLU : max L₁ L₂ < min U₁ U₂ := lt_min (max_lt h11 h21) (max_lt h12 h22)
  set D : ℝ := (max L₁ L₂ + min U₁ U₂) / 2
  have hD_gt : max L₁ L₂ < D := by dsimp only [D]; linarith
  have hD_lt : D < min U₁ U₂ := by dsimp only [D]; linarith
  have hD_L1 : L₁ < D := lt_of_le_of_lt (le_max_left _ _) hD_gt
  have hD_L2 : L₂ < D := lt_of_le_of_lt (le_max_right _ _) hD_gt
  have hD_U1 : D < U₁ := lt_of_lt_of_le hD_lt (min_le_left _ _)
  have hD_U2 : D < U₂ := lt_of_lt_of_le hD_lt (min_le_right _ _)
  set a₃ : ℝ := (lam - nu) / 2 + D
  set b₃ : ℝ := D - nu / 2
  have ha₃_nonneg : 0 ≤ a₃ := by dsimp only [a₃, L₂] at hD_L2 ⊢; linarith
  have hb₃_nonpos : b₃ ≤ 0 := by dsimp only [b₃, U₂] at hD_U2 ⊢; linarith
  have hsup_pt : ∀ x y : ℚ_[p], hlpKernel (p := p) (lam / 2) a₃ 0 x y ≤ ‖y‖ ^ b₃ :=
    hlpKernel_le_rpow (by dsimp only [a₃, b₃]; ring) ha₃_nonneg hb₃_nonpos
  set b₄ : ℝ := nu / 2 * r + r * D + β
  set lam₄ : ℝ := lam / 2 * r
  have hb₄ : -1 < b₄ := by
    have hmul := mul_lt_mul_of_pos_right hD_L1 hr_pos
    dsimp only [b₄, L₁] at hmul ⊢
    field_simp [hr_pos.ne'] at hmul ⊢
    linarith
  have hlam₄ : 0 < lam₄ - b₄ - 1 := by
    have hmul := mul_lt_mul_of_pos_right hD_U1 hr_pos
    dsimp only [b₄, lam₄, U₁] at hmul ⊢
    field_simp [hr_pos.ne'] at hmul ⊢
    linarith
  set C₄ : ℝ := hlpKernelConst p b₄ lam₄
  have hC₄_pos : 0 < C₄ := hlpKernelConst_pos hb₄ hlam₄
  set C : ℝ := C₄ ^ (1 / r)
  have hC_nn : 0 ≤ C := by positivity
  set cExp : ℝ := (mu + nu - lam) / 2 - D
  have hkern_le : ∀ x y : ℚ_[p],
      hlpKernel (p := p) lam mu nu x y ≤
        ‖y‖ ^ D * (‖x‖ ^ cExp * hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y) := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsplit : hlpKernel (p := p) lam mu nu x y =
        hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y *
          hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y := by
      have hhalf : (hlpKernel (p := p) lam mu nu x y) ^ (1 / 2 : ℝ) =
          hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y := by
        rw [hlpKernel_rpow (by norm_num : (0 : ℝ) < 1 / 2) x y]
        ring_nf
      rw [← hhalf, ← Real.rpow_add (hlpKernel_pos hx hy)]
      norm_num
    have hfactor : hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y =
        hlpKernel (p := p) (lam / 2) a₃ 0 x y * (‖y‖ ^ (nu / 2) * ‖x‖ ^ cExp) := by
      rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy, Real.rpow_zero, mul_one]
      have hxp : ‖x‖ ^ a₃ * ‖x‖ ^ cExp = ‖x‖ ^ (mu / 2) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        dsimp only [a₃, cExp]
        ring
      calc ‖x‖ ^ (mu / 2) * ‖y‖ ^ (nu / 2) / max ‖x‖ ‖y‖ ^ (lam / 2)
          = (‖x‖ ^ a₃ * ‖x‖ ^ cExp) * ‖y‖ ^ (nu / 2) / max ‖x‖ ‖y‖ ^ (lam / 2) := by rw [hxp]
        _ = ‖x‖ ^ a₃ / max ‖x‖ ‖y‖ ^ (lam / 2) * (‖y‖ ^ (nu / 2) * ‖x‖ ^ cExp) := by ring
    have hle₁ : hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y ≤ ‖y‖ ^ D * ‖x‖ ^ cExp := by
      rw [hfactor]
      calc hlpKernel (p := p) (lam / 2) a₃ 0 x y * (‖y‖ ^ (nu / 2) * ‖x‖ ^ cExp)
          ≤ ‖y‖ ^ b₃ * (‖y‖ ^ (nu / 2) * ‖x‖ ^ cExp) :=
            mul_le_mul_of_nonneg_right (hsup_pt x y)
              (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg hx_pos.le _))
        _ = (‖y‖ ^ b₃ * ‖y‖ ^ (nu / 2)) * ‖x‖ ^ cExp := by ring
        _ = ‖y‖ ^ D * ‖x‖ ^ cExp := by
            rw [← Real.rpow_add hy_pos, show b₃ + nu / 2 = D by dsimp only [b₃]; ring]
    rw [hsplit]
    calc hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y *
          hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y
        ≤ (‖y‖ ^ D * ‖x‖ ^ cExp) * hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y :=
          mul_le_mul_of_nonneg_right hle₁ (hlpKernel_nonneg _ _ _ x y)
      _ = ‖y‖ ^ D * (‖x‖ ^ cExp * hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y) := by
          ring
  have hker_pt : ∀ {f : ℚ_[p] → ℝ} (x y : ℚ_[p]), 0 ≤ f x → 0 < ‖y‖ →
      ‖y‖ ^ (β / r) * (hlpKernel (p := p) lam mu nu x y * f x) ≤
        ‖y‖ ^ (β / r + D) * (‖x‖ ^ cExp *
          hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x) := by
    intro f x y hfx hy_pos
    calc ‖y‖ ^ (β / r) * (hlpKernel (p := p) lam mu nu x y * f x)
        ≤ ‖y‖ ^ (β / r) * (‖y‖ ^ D *
            (‖x‖ ^ cExp * hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y) * f x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hkern_le x y) hfx) (Real.rpow_nonneg hy_pos.le _)
      _ = (‖y‖ ^ (β / r) * ‖y‖ ^ D) * (‖x‖ ^ cExp *
            hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x) := by ring
      _ = ‖y‖ ^ (β / r + D) * (‖x‖ ^ cExp *
            hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x) := by
          rw [← Real.rpow_add hy_pos]
  have hmain : ∀ f : ℚ_[p] → ℝ, (∀ x, 0 ≤ f x) → MemLp f 1 (weightedPadicMeasure p α) →
      let F : ℚ_[p] → ℚ_[p] → ℝ≥0∞ := fun y x ↦ ENNReal.ofReal
        (‖y‖ ^ (β / r + D) * (‖x‖ ^ cExp *
          hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x))
      AEMeasurable (Function.uncurry F) ((padicHaar p).prod (padicHaar p)) ∧
        (∫⁻ y, (∫⁻ x, F y x ∂(padicHaar p)) ^ r ∂(padicHaar p)) ^ (1 / r) ≤
          ENNReal.ofReal C * eLpNorm f 1 (weightedPadicMeasure p α) := by
    intro f hf_nn hf F
    have hf_haar : AEStronglyMeasurable f (padicHaar p) :=
      (aestronglyMeasurable_weightedPadicMeasure_iff p α).mp hf.aestronglyMeasurable
    have hF_meas : AEMeasurable (Function.uncurry F) ((padicHaar p).prod (padicHaar p)) := by
      have hm1 : Measurable (fun z : ℚ_[p] × ℚ_[p] ↦ ‖z.1‖ ^ (β / r + D)) :=
        (continuous_norm.measurable.comp measurable_fst).pow_const _
      have hm2 : Measurable (fun z : ℚ_[p] × ℚ_[p] ↦ ‖z.2‖ ^ cExp) :=
        (continuous_norm.measurable.comp measurable_snd).pow_const _
      have hm3 : Measurable (fun z : ℚ_[p] × ℚ_[p] ↦
          hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) z.2 z.1) :=
        (measurable_hlpKernel (lam / 2) (mu / 2) (nu / 2)).comp measurable_swap
      have hm4 : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ f z.2)
          ((padicHaar p).prod (padicHaar p)) :=
        hf_haar.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hprod_meas : AEStronglyMeasurable
          (fun z : ℚ_[p] × ℚ_[p] ↦ ‖z.1‖ ^ (β / r + D) * (‖z.2‖ ^ cExp *
            hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) z.2 z.1 * f z.2))
          ((padicHaar p).prod (padicHaar p)) :=
        (hm1.aestronglyMeasurable.mul
          (((hm2.mul hm3).aestronglyMeasurable).mul hm4))
      exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hprod_meas).aemeasurable
    have hmink : (∫⁻ y, (∫⁻ x, F y x ∂(padicHaar p)) ^ r ∂(padicHaar p)) ^ (1 / r) ≤
        ∫⁻ x, (∫⁻ y, F y x ^ r ∂(padicHaar p)) ^ (1 / r) ∂(padicHaar p) :=
      TauCeti.lintegral_Lp_lintegral_le hF_meas hr
    have hrhs_ae : ∀ᵐ x ∂(padicHaar p),
        (∫⁻ y, F y x ^ r ∂(padicHaar p)) ^ (1 / r) =
          ENNReal.ofReal C * (ENNReal.ofReal (‖x‖ ^ α) * ‖f x‖ₑ) := by
      filter_upwards [ae_ne_zero_padicHaar p] with x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hFy_eq : ∀ y : ℚ_[p],
          F y x ^ r = ENNReal.ofReal (‖x‖ ^ cExp * f x) ^ r *
            ENNReal.ofReal (hlpKernel (p := p) lam₄ (mu / 2 * r) b₄ x y) := by
        intro y
        rcases eq_or_ne y 0 with rfl | hy
        · dsimp only [F]
          rw [hlpKernel_zero_right, mul_zero, zero_mul, mul_zero, ENNReal.ofReal_zero,
            ENNReal.zero_rpow_of_pos hr_pos, hlpKernel_zero_right, ENNReal.ofReal_zero, mul_zero]
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
          have hkern_nn : 0 ≤ hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y :=
            hlpKernel_nonneg _ _ _ x y
          have hprod_eq : ‖y‖ ^ (β / r + D) *
              (‖x‖ ^ cExp * hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x) =
              (‖x‖ ^ cExp * f x) *
                (‖y‖ ^ (β / r + D) * hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y) := by
            ring
          have hfx_nn : 0 ≤ ‖x‖ ^ cExp * f x :=
            mul_nonneg (Real.rpow_nonneg hx_pos.le _) (hf_nn x)
          have hyk_nn : 0 ≤ ‖y‖ ^ (β / r + D) *
              hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y :=
            mul_nonneg (Real.rpow_nonneg hy_pos.le _) hkern_nn
          dsimp only [F]
          rw [hprod_eq, ENNReal.ofReal_mul hfx_nn, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg hyk_nn hr_pos.le, Real.mul_rpow
            (Real.rpow_nonneg hy_pos.le _) hkern_nn, ← Real.rpow_mul hy_pos.le,
            hlpKernel_rpow hr_pos x y, hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy]
          have hexp_r : (β / r + D) * r = β + r * D := by
            field_simp [hr_pos.ne']
          have hexp_y : β + r * D + r * (nu / 2) = b₄ := by
            dsimp only [b₄]
            ring
          rw [hexp_r]
          congr 1
          calc ‖y‖ ^ (β + r * D) * (‖x‖ ^ (r * (mu / 2)) * ‖y‖ ^ (r * (nu / 2)) /
                max ‖x‖ ‖y‖ ^ (r * (lam / 2)))
              = ‖x‖ ^ (mu / 2 * r) * (‖y‖ ^ (β + r * D) * ‖y‖ ^ (r * (nu / 2))) /
                  max ‖x‖ ‖y‖ ^ lam₄ := by
                dsimp only [lam₄]
                rw [mul_comm r (mu / 2), mul_comm r (lam / 2)]
                ring
            _ = ‖x‖ ^ (mu / 2 * r) * ‖y‖ ^ b₄ / max ‖x‖ ‖y‖ ^ lam₄ := by
                rw [← Real.rpow_add hy_pos, hexp_y]
      simp_rw [hFy_eq]
      have hmeas_y : Measurable (fun y : ℚ_[p] ↦
          ENNReal.ofReal (hlpKernel (p := p) lam₄ (mu / 2 * r) b₄ x y)) :=
        (measurable_hlpKernel_right lam₄ (mu / 2 * r) b₄ x).ennreal_ofReal
      rw [lintegral_const_mul _ hmeas_y, lintegral_hlpKernel_right_general hb₄ hlam₄ hx,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
      have hfx_nn : 0 ≤ ‖x‖ ^ cExp * f x := mul_nonneg (Real.rpow_nonneg hx_pos.le _) (hf_nn x)
      have hC4_nn : 0 ≤ C₄ * ‖x‖ ^ (mu / 2 * r + b₄ + 1 - lam₄) :=
        mul_nonneg hC₄_pos.le (Real.rpow_nonneg hx_pos.le _)
      rw [ENNReal.ofReal_rpow_of_nonneg hC4_nn (one_div_nonneg.mpr hr_pos.le),
        Real.mul_rpow hC₄_pos.le (Real.rpow_nonneg hx_pos.le _),
        ← Real.rpow_mul hx_pos.le, ← ENNReal.ofReal_mul hfx_nn,
        Real.eNorm_of_nonneg (hf_nn x), ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le α),
        ← ENNReal.ofReal_mul hC_nn]
      congr 1
      have hexp_final : cExp + (mu / 2 * r + b₄ + 1 - lam₄) * (1 / r) = α := by
        dsimp only [cExp, b₄, lam₄]
        field_simp [hr_pos.ne'] at hlam_eq ⊢
        linarith
      calc ‖x‖ ^ cExp * f x * (C * ‖x‖ ^ ((mu / 2 * r + b₄ + 1 - lam₄) * (1 / r)))
          = C * ((‖x‖ ^ cExp * ‖x‖ ^ ((mu / 2 * r + b₄ + 1 - lam₄) * (1 / r))) * f x) := by ring
        _ = C * (‖x‖ ^ α * f x) := by rw [← Real.rpow_add hx_pos, hexp_final]
    have hrhs_eq : ∫⁻ x, (∫⁻ y, F y x ^ r ∂(padicHaar p)) ^ (1 / r) ∂(padicHaar p) =
        ENNReal.ofReal C * eLpNorm f 1 (weightedPadicMeasure p α) := by
      rw [lintegral_congr_ae hrhs_ae]
      have hmeas_prod : AEMeasurable (fun x : ℚ_[p] ↦ ENNReal.ofReal (‖x‖ ^ α) * ‖f x‖ₑ)
          (padicHaar p) :=
        ((continuous_norm.measurable.pow_const α).ennreal_ofReal.aemeasurable).mul hf_haar.eNorm
      rw [lintegral_const_mul'' _ hmeas_prod,
        eLpNorm_weightedPadicMeasure_eq p α one_ne_zero ENNReal.one_ne_top hf_haar]
      simp
    exact ⟨hF_meas, hmink.trans_eq hrhs_eq⟩
  refine isHlpBounded_of_nonneg p hC_nn ?_ ?_
  · intro f hf_nn hf
    let F : ℚ_[p] → ℚ_[p] → ℝ≥0∞ := fun y x ↦ ENNReal.ofReal
      (‖y‖ ^ (β / r + D) * (‖x‖ ^ cExp *
        hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x))
    obtain ⟨hF_meas, hle⟩ := hmain f hf_nn hf
    change AEMeasurable (Function.uncurry F) ((padicHaar p).prod (padicHaar p)) at hF_meas
    change (∫⁻ y, (∫⁻ x, F y x ∂(padicHaar p)) ^ r ∂(padicHaar p)) ^ (1 / r) ≤
        ENNReal.ofReal C * eLpNorm f 1 (weightedPadicMeasure p α) at hle
    have hlt_top : (∫⁻ y, (∫⁻ x, F y x ∂(padicHaar p)) ^ r ∂(padicHaar p)) ^ (1 / r) < ∞ :=
      hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
    have hint_lt_top : ∫⁻ y, (∫⁻ x, F y x ∂(padicHaar p)) ^ r ∂(padicHaar p) < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)] at hlt_top
      exact lt_irrefl ∞ hlt_top
    have hae_pow_lt : ∀ᵐ y ∂(padicHaar p), (∫⁻ x, F y x ∂(padicHaar p)) ^ r < ∞ :=
      ae_lt_top' ((hF_meas.lintegral_prod_right').pow_const r) hint_lt_top.ne
    have hf_haar : AEStronglyMeasurable f (padicHaar p) :=
      (aestronglyMeasurable_weightedPadicMeasure_iff p α).mp hf.aestronglyMeasurable
    rw [ae_weightedPadicMeasure_iff]
    filter_upwards [hae_pow_lt, ae_ne_zero_padicHaar p] with y hy_lt hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyF_lt : ∫⁻ x, F y x ∂(padicHaar p) < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hy_lt
      exact lt_irrefl ∞ hy_lt
    have hmeas_slice : AEStronglyMeasurable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x)
        (padicHaar p) :=
      (measurable_hlpKernel_left lam mu nu y).aestronglyMeasurable.mul hf_haar
    refine ⟨hmeas_slice, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hmono : ENNReal.ofReal (‖y‖ ^ (β / r)) *
        ∫⁻ x, ‖hlpKernel (p := p) lam mu nu x y * f x‖ₑ ∂(padicHaar p) ≤
        ∫⁻ x, F y x ∂(padicHaar p) := by
      rw [← lintegral_const_mul'' _ hmeas_slice.eNorm]
      refine lintegral_mono fun x ↦ ?_
      have hkf_nn : 0 ≤ hlpKernel (p := p) lam mu nu x y * f x :=
        mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf_nn x)
      rw [Real.eNorm_of_nonneg hkf_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
      exact ENNReal.ofReal_le_ofReal (hker_pt x y (hf_nn x) hy_pos)
    have hmul_lt := hmono.trans_lt hyF_lt
    have hyw_pos : ENNReal.ofReal (‖y‖ ^ (β / r)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy_pos _)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hyw_pos] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  · intro f hf_nn hf
    let F : ℚ_[p] → ℚ_[p] → ℝ≥0∞ := fun y x ↦ ENNReal.ofReal
      (‖y‖ ^ (β / r + D) * (‖x‖ ^ cExp *
        hlpKernel (p := p) (lam / 2) (mu / 2) (nu / 2) x y * f x))
    obtain ⟨_, hle⟩ := hmain f hf_nn hf
    change (∫⁻ y, (∫⁻ x, F y x ∂(padicHaar p)) ^ r ∂(padicHaar p)) ^ (1 / r) ≤
        ENNReal.ofReal C * eLpNorm f 1 (weightedPadicMeasure p α) at hle
    have hf_haar : AEStronglyMeasurable f (padicHaar p) :=
      (aestronglyMeasurable_weightedPadicMeasure_iff p α).mp hf.aestronglyMeasurable
    have hprod : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦
        hlpKernel (p := p) lam mu nu z.1 z.2 * f z.1) ((padicHaar p).prod (padicHaar p)) :=
      (aestronglyMeasurable_hlpKernel lam mu nu _ _).mul hf_haar.comp_fst
    have hTf_meas : AEStronglyMeasurable (hlpOp p lam mu nu f) (padicHaar p) :=
      hprod.prod_swap.integral_prod_right'
    rw [eLpNorm_weightedPadicMeasure_eq p β (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top hTf_meas, ENNReal.toReal_ofReal hr_pos.le]
    refine le_trans ?_ hle
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.mpr hr_pos.le)
    filter_upwards [ae_ne_zero_padicHaar p] with y hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hbeta : ENNReal.ofReal (‖y‖ ^ β) = ENNReal.ofReal (‖y‖ ^ (β / r)) ^ r := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy_pos.le _) hr_pos.le,
        ← Real.rpow_mul hy_pos.le, div_mul_cancel₀ _ hr_pos.ne']
    have henorm_le : ENNReal.ofReal (‖y‖ ^ (β / r)) * ‖hlpOp p lam mu nu f y‖ₑ ≤
        ∫⁻ x, F y x ∂(padicHaar p) := by
      have hmeas_slice : AEStronglyMeasurable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x)
          (padicHaar p) :=
        (measurable_hlpKernel_left lam mu nu y).aestronglyMeasurable.mul hf_haar
      calc ENNReal.ofReal (‖y‖ ^ (β / r)) * ‖hlpOp p lam mu nu f y‖ₑ
          ≤ ENNReal.ofReal (‖y‖ ^ (β / r)) *
              ∫⁻ x, ‖hlpKernel (p := p) lam mu nu x y * f x‖ₑ ∂(padicHaar p) := by
            gcongr
            rw [hlpOp_eq_integral]
            exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ x, ENNReal.ofReal (‖y‖ ^ (β / r)) *
              ‖hlpKernel (p := p) lam mu nu x y * f x‖ₑ ∂(padicHaar p) :=
            (lintegral_const_mul'' _ hmeas_slice.eNorm).symm
        _ ≤ ∫⁻ x, F y x ∂(padicHaar p) := by
            refine lintegral_mono fun x ↦ ?_
            have hkf_nn : 0 ≤ hlpKernel (p := p) lam mu nu x y * f x :=
              mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf_nn x)
            rw [Real.eNorm_of_nonneg hkf_nn, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
            exact ENNReal.ofReal_le_ofReal (hker_pt x y (hf_nn x) hy_pos)
    rw [hbeta, ← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    exact ENNReal.rpow_le_rpow henorm_le hr_pos.le

end CaseII

/-! ### Full Characterization for $1 \le q \le r < \infty$ -/

section MainTheorem

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Complete characterization of $L^q_\alpha(\mathbb{Q}_p^*) \to L^r_\beta(\mathbb{Q}_p^*)$
boundedness of $H_{\lambda, \mu, \nu}$ when $1 \le q \le r < \infty$. -/
theorem hlp_bounded_iff {lam mu nu q r α β : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β ↔
      hlpParamCond lam mu nu q r α β := by
  refine ⟨hlp_bounded_necessity p hq (hq.trans hqr), fun hcond ↦ ?_⟩
  rcases hq.eq_or_lt with rfl | hq_lt
  · simpa only [ENNReal.ofReal_one] using hlp_caseII_bounded p hqr hcond
  · exact hlp_caseI_bounded p hq_lt hqr hcond

/-- Equivalent $\alpha$-inequality characterization of $L^q_\alpha(\mathbb{Q}_p^*) \to
L^r_\beta(\mathbb{Q}_p^*)$ boundedness of $H_{\lambda, \mu, \nu}$ when
$1 \le q \le r < \infty$. -/
theorem hlp_bounded_iff_alpha {lam mu nu q r α β : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β ↔
      lam = mu + nu + 1 + (β + 1) / r - (α + 1) / q ∧
        q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1) :=
  (hlp_bounded_iff p hq hqr).trans (hlpParamCond_iff_alpha (by linarith) (by linarith))

end MainTheorem

end Papers.arxiv_2505_09335
