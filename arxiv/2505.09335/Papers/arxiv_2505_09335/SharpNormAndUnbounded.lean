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

public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2505_09335.Boundedness
public import Papers.arxiv_2505_09335.EndPointKernels

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp Operator Norms, $L^q_\alpha \to L^\infty$ Bounds, and Unbounded Regimes

This module completes the formalization of *Boundedness and norm of certain $p$-adic
Hardy--Littlewood--Pólya-type operators* (`arXiv:2505.09335v7`), covering:

1. **$L^q_\alpha \to L^\infty$ boundedness for $1 < q < \infty$** (Theorem 1.5,
   `HLP-p-adic.tex:218-234`, and Section 4.2, `HLP-p-adic.tex:781-818`): necessity by an
   $L^1 \to L^{q'}_\alpha$ adjoint reduction and sufficiency/norm upper bound via Hölder's
   inequality and kernel slice evaluation.
2. **Sharp $L^q_\alpha \to L^q_\beta$ operator norm for $1 \le q < \infty$** (Theorem 1.6,
   `HLP-p-adic.tex:237-256`, Section 5, `HLP-p-adic.tex:820-887`, plus Remark 1.7 at
   `HLP-p-adic.tex:257-259` for $\lambda = 1, \mu = \nu = 0, \alpha = \beta$): exact norm equality
   $C_p(\mu - (\alpha + 1)/q, \lambda)$ for $q = 1$ (via $L^1 \to L^1$ kernel norm) and $1 < q$
   (via the Schur upper bound and Fatou's lemma on exterior power-cutoff extremals).
3. **Unboundedness for $1 \le r < q \le \infty$** (Section 7, `HLP-p-adic.tex:919-965`):
   impossibility of boundedness in all three subcases $1 = r < q < \infty$ (Remark 7.1),
   $1 \le r < q = \infty$ (Remark 7.2), and $1 < r < q < \infty$ (Remark 7.3).
4. **Intended-domain non-vacuity witnesses** on $\mathbb{Q}_2$ and $\mathbb{Q}_3$ with nontrivial
   weights, exponents, and nonzero $L^q_\alpha$ functions.

## Main declarations

* `hlp_Lq_to_Linf_cond_iff`, `hlp_Lq_to_Linf_cond_conj_iff`, `hlp_bounded_Lq_to_Linf_iff`,
  `hlp_bounded_Lq_to_Linf_iff_nu`, `hlpOpNorm_Lq_to_Linf_le`: $L^q_\alpha \to L^\infty$
  characterization and norm upper bound for $1 < q < \infty$.
* `hlp_bounded_same_exp_iff`, `hlp_bounded_same_exp_iff_alpha`, `hlpOpNorm_same_exp_eq`,
  `hlpOpNorm_same_exp_eq_explicit`, `hlpOpNorm_L1_same_exp_eq`,
  `hlpOpNorm_fu_special_case_iff`, `hlpOpNorm_fu_special_case`: $L^q_\alpha \to L^q_\beta$
  characterization, sharp operator norm formula, and special case.
* `hlp_unbounded_L1_of_one_lt`, `hlp_unbounded_Linf_left`, `hlp_unbounded_Linf_to_L1`,
  `hlp_unbounded_of_lt_finite`, `hlp_unbounded_of_lt`: unboundedness for $1 \le r < q \le \infty$.
* `witness_th1_p2`, `witness_th2_p3`, `witness_th3_p3`, `witness_th4_p3`, `witness_th5_p2`:
  non-degenerate joint non-vacuity witnesses on $\mathbb{Q}_2$ and $\mathbb{Q}_3$.

## Source correspondence

* `HLP-p-adic.tex`, Section 1 (Theorem 1.5 at `218-234`, Theorem 1.6 at `237-256`, Remark 1.7 at
  `257-259`), Section 4.2 (`781-818`, noting `hlpOpNorm_Lq_to_Linf_le` uses the exact Hölder
  exponent `1 / q'` on $\mathbf{C}_8$ where display `816` prints $\mathbf{C}_8 \|f\|_{q,\alpha}$),
  Section 5 (`820-887`), and Section 7 (`919-965`, Remarks 7.1–7.3 for $1 \le r < q \le \infty$).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2505_09335

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma prime_one_lt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma prime_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans prime_one_lt
private lemma one_sub_prime_inv_pos' : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ prime_one_lt)

private lemma hlpKernel_adjoint_mul (lam mu nu α : ℝ) (x y : ℚ_[p]) :
    ‖x‖ ^ α * hlpKernel (p := p) lam nu (mu - α) y x = hlpKernel (p := p) lam mu nu x y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [hlpKernel_swap lam nu (mu - α) y x, hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy,
    show ‖x‖ ^ α * (‖x‖ ^ (mu - α) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam) =
      (‖x‖ ^ α * ‖x‖ ^ (mu - α)) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam by ring,
    ← Real.rpow_add (norm_pos_iff.mpr hx), add_sub_cancel]

private lemma hlpKernel_shift_mul (lam mu nu a b : ℝ) (x y : ℚ_[p]) :
    hlpKernel (p := p) lam (mu - a) (nu + b) x y * ‖x‖ ^ a =
      ‖y‖ ^ b * hlpKernel (p := p) lam mu nu x y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy,
    show ‖x‖ ^ (mu - a) * ‖y‖ ^ (nu + b) / max ‖x‖ ‖y‖ ^ lam * ‖x‖ ^ a =
      (‖x‖ ^ (mu - a) * ‖x‖ ^ a) * ‖y‖ ^ (nu + b) / max ‖x‖ ‖y‖ ^ lam by ring,
    ← Real.rpow_add (norm_pos_iff.mpr hx), sub_add_cancel,
    Real.rpow_add (norm_pos_iff.mpr hy), mul_comm (‖y‖ ^ nu)]; ring

private lemma tendsto_nat_mul_prime_inv_pow :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * ((p : ℝ)⁻¹) ^ N) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log (p : ℝ))
    (Real.log_pos prime_one_lt)).comp tendsto_natCast_atTop_atTop).congr' (.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_one, neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log prime_pos,
    Real.rpow_natCast, inv_pow]

private lemma tendsto_zpow_pow_neg_eps (q : ℝ) :
    Tendsto (fun N : ℕ ↦ ((p : ℝ) ^ (N : ℤ)) ^ (-(p : ℝ) ^ (-(N : ℤ)) / q)) atTop (𝓝 1) := by
  have ht_mul : Tendsto (fun N : ℕ ↦ -(Real.log (p : ℝ) / q) * ((N : ℝ) * ((p : ℝ)⁻¹) ^ N))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_nat_mul_prime_inv_pow (p := p))
  have ht_exp := (Real.continuous_exp.tendsto 0).comp ht_mul; rw [Real.exp_zero] at ht_exp
  refine ht_exp.congr' (.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos (zpow_pos prime_pos N), zpow_natCast,
    Real.log_pow, zpow_neg, zpow_natCast, inv_pow]; congr 1; ring

private lemma tendsto_one_sub_prime_pow_div {k : ℝ} :
    Tendsto (fun ε : ℝ ↦ (1 - (p : ℝ) ^ (-k * ε)) / ε) (𝓝[>] 0) (𝓝 (k * Real.log (p : ℝ))) := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ -k * ε) (-k) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).const_mul (-k) using 1 <;> simp
  have hpow : HasDerivAt (fun ε : ℝ ↦ (p : ℝ) ^ (-k * ε)) (Real.log (p : ℝ) * (-k)) 0 := by
    simpa only [mul_zero, Real.rpow_zero, mul_one] using hlin.const_rpow prime_pos
  have hsub : HasDerivAt (fun ε : ℝ ↦ 1 - (p : ℝ) ^ (-k * ε)) (k * Real.log (p : ℝ)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hpow using 1; ring
  refine hsub.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  simp only [smul_eq_mul, zero_add, mul_zero, Real.rpow_zero, sub_self, sub_zero, div_eq_inv_mul]

section MeasureBridge

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma lintegral_ofReal_eq_enorm_integral' {h : ℚ_[p] → ℝ}
    (h_nn : ∀ y, 0 ≤ h y) (h_int : Integrable h (padicHaar p)) :
    ∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p) = ‖∫ y, h y ∂(padicHaar p)‖ₑ := by
  have heq : (fun y ↦ ENNReal.ofReal (h y)) = fun y ↦ ‖h y‖ₑ :=
    funext fun y ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (h_nn y)]
  have h_fin : ∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p) < ∞ := by
    have hfi := h_int.hasFiniteIntegral; rw [HasFiniteIntegral] at hfi; simpa only [heq] using hfi
  rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg h_nn),
    integral_eq_lintegral_of_nonneg_ae (.of_forall h_nn) h_int.aestronglyMeasurable,
    ENNReal.ofReal_toReal h_fin.ne]

private lemma integrable_of_aestronglyMeasurable_of_lintegral_ofReal_lt_top' {h : ℚ_[p] → ℝ}
    (h_nn : ∀ y, 0 ≤ h y) (h_meas : AEStronglyMeasurable h (padicHaar p))
    (h_fin : ∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p) < ∞) : Integrable h (padicHaar p) := by
  refine ⟨h_meas, ?_⟩
  have heq : (fun y ↦ ‖h y‖ₑ) = fun y ↦ ENNReal.ofReal (h y) :=
    funext fun y ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (h_nn y)]
  simpa only [HasFiniteIntegral, heq] using h_fin

private noncomputable def mulWeight (θ : ℝ) (f : ℚ_[p] → ℝ) (x : ℚ_[p]) : ℝ := ‖x‖ ^ θ * f x

private lemma mulWeight_neg_mulWeight (θ : ℝ) (f : ℚ_[p] → ℝ) :
    mulWeight (p := p) θ (mulWeight (p := p) (-θ) f) =ᵐ[padicHaar p] f := by
  filter_upwards [ae_ne_zero_padicHaar p] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [mulWeight, ← mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma aestronglyMeasurable_mulWeight_iff (θ : ℝ) {f : ℚ_[p] → ℝ} :
    AEStronglyMeasurable (mulWeight (p := p) θ f) (padicHaar p) ↔
      AEStronglyMeasurable f (padicHaar p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (continuous_norm.measurable.pow_const θ).aestronglyMeasurable.mul h⟩
  have hae : mulWeight (p := p) (-θ) (mulWeight (p := p) θ f) =ᵐ[padicHaar p] f := by
    simpa only [neg_neg] using mulWeight_neg_mulWeight (-θ) f
  exact ((continuous_norm.measurable.pow_const (-θ)).aestronglyMeasurable.mul h).congr hae

private lemma eLpNorm_mulWeight_eq {α q : ℝ} (hq : 0 < q) (f : ℚ_[p] → ℝ) :
    eLpNorm (mulWeight (p := p) (α / q) f) (ENNReal.ofReal q) (padicHaar p) =
      eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  by_cases hf : AEStronglyMeasurable f (padicHaar p)
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        ((aestronglyMeasurable_mulWeight_iff (p := p) (α / q)).mpr hf),
      eLpNorm_weightedPadicMeasure_eq p α hq0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hq.le]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero_padicHaar p] with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpow : (‖x‖ ^ (α / q)) ^ q = ‖x‖ ^ α := by
      rw [← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hq.ne']
    rw [mulWeight, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      Real.eNorm_of_nonneg (Real.rpow_nonneg hx0.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx0.le _) hq.le, hpow]
  · rw [eLpNorm_of_not_aestronglyMeasurable (fun h ↦ hf
        ((aestronglyMeasurable_mulWeight_iff (p := p) (α / q)).mp h)),
      eLpNorm_of_not_aestronglyMeasurable (fun h ↦ hf
        ((aestronglyMeasurable_weightedPadicMeasure_iff p α).mp h))]

private lemma memLp_mulWeight_iff {α q : ℝ} (hq : 0 < q) (f : ℚ_[p] → ℝ) :
    MemLp (mulWeight (p := p) (α / q) f) (ENNReal.ofReal q) (padicHaar p) ↔
      MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
  simp only [memLp_iff, eLpNorm_mulWeight_eq (p := p) hq f]

private lemma ae_integrable_shift_iff (lam mu nu q r α β : ℝ) (f : ℚ_[p] → ℝ) :
    (∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam (mu - α / q) (nu + β / r) x y *
          mulWeight (p := p) (α / q) f x) (padicHaar p)) ↔
      (∀ᵐ y ∂(weightedPadicMeasure p β),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p)) := by
  rw [ae_weightedPadicMeasure_iff]
  have heq : ∀ y x : ℚ_[p],
      hlpKernel (p := p) lam (mu - α / q) (nu + β / r) x y * mulWeight (p := p) (α / q) f x =
        ‖y‖ ^ (β / r) * (hlpKernel (p := p) lam mu nu x y * f x) := fun y x ↦ by
    dsimp only [mulWeight]; rw [← mul_assoc, hlpKernel_shift_mul, mul_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, ae_ne_zero_padicHaar p] with y hy hy0
    have hyc : ‖y‖ ^ (β / r) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) _).ne'
    simpa only [heq y, integrable_const_mul_iff hyc.isUnit] using hy
  · filter_upwards [h, ae_ne_zero_padicHaar p] with y hy hy0
    simpa only [heq y] using hy.const_mul (‖y‖ ^ (β / r))

private lemma eLpNorm_shift_hlpOp_eq {lam mu nu q r α β : ℝ} (hr : 0 < r) (f : ℚ_[p] → ℝ) :
    eLpNorm (integralOp (hlpKernel (p := p) lam (mu - α / q) (nu + β / r))
        (mulWeight (p := p) (α / q) f)) (ENNReal.ofReal r) (padicHaar p) =
      eLpNorm (hlpOp p lam mu nu f) (ENNReal.ofReal r) (weightedPadicMeasure p β) := by
  have heq : integralOp (hlpKernel (p := p) lam (mu - α / q) (nu + β / r))
      (mulWeight (p := p) (α / q) f) = mulWeight (p := p) (β / r) (hlpOp p lam mu nu f) := by
    ext y; rw [integralOp_def, mulWeight, hlpOp_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [mulWeight]; rw [← mul_assoc, hlpKernel_shift_mul, mul_assoc]
  rw [heq, eLpNorm_mulWeight_eq hr]

private lemma eLpNorm_shift_back_eq {lam mu nu q r α β : ℝ} (hr : 0 < r) (g : ℚ_[p] → ℝ) :
    eLpNorm (integralOp (hlpKernel (p := p) lam (mu - α / q) (nu + β / r)) g)
        (ENNReal.ofReal r) (padicHaar p) =
      eLpNorm (hlpOp p lam mu nu (mulWeight (p := p) (-(α / q)) g))
        (ENNReal.ofReal r) (weightedPadicMeasure p β) := by
  have hcongr : integralOp (hlpKernel (p := p) lam (mu - α / q) (nu + β / r))
      (mulWeight (p := p) (α / q) (mulWeight (p := p) (-(α / q)) g)) =
      integralOp (hlpKernel (p := p) lam (mu - α / q) (nu + β / r)) g :=
    funext fun y ↦ integralOp_congr_ae _ (mulWeight_neg_mulWeight (α / q) g) y
  rw [← hcongr, eLpNorm_shift_hlpOp_eq hr]

private lemma eLpNorm_hlpOp_le_iff_integralOp_le {lam mu nu q r α β : ℝ} (hq : 0 < q) (hr : 0 < r)
    (C : ℝ) :
    (∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) →
      eLpNorm (hlpOp p lam mu nu f) (ENNReal.ofReal r) (weightedPadicMeasure p β) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α)) ↔
      (∀ g : ℚ_[p] → ℝ, MemLp g (ENNReal.ofReal q) (padicHaar p) →
        eLpNorm (integralOp (hlpKernel (p := p) lam (mu - α / q) (nu + β / r)) g)
          (ENNReal.ofReal r) (padicHaar p) ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) (padicHaar p)) := by
  refine ⟨fun h g hg ↦ ?_, fun h f hf ↦ ?_⟩
  · let f := mulWeight (p := p) (-(α / q)) g
    have hf_mem := (memLp_mulWeight_iff (p := p) hq f).mp
      (hg.ae_eq (mulWeight_neg_mulWeight (α / q) g).symm)
    rw [eLpNorm_shift_back_eq (p := p) hr g,
      ← eLpNorm_congr_ae (mulWeight_neg_mulWeight (α / q) g), eLpNorm_mulWeight_eq hq f]
    exact h f hf_mem
  · rw [← eLpNorm_shift_hlpOp_eq hr f, ← eLpNorm_mulWeight_eq hq f]
    exact h _ ((memLp_mulWeight_iff (p := p) hq f).mpr hf)

private lemma isHlpBounded_iff_isIntegralOpBounded_haar {lam mu nu q r α β : ℝ}
    (hq : 0 < q) (hr : 0 < r) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β ↔
      IsIntegralOpBounded (hlpKernel (p := p) lam (mu - α / q) (nu + β / r))
        (ENNReal.ofReal q) (ENNReal.ofReal r) (padicHaar p) (padicHaar p) := by
  rw [isHlpBounded_def, isIntegralOpBounded_def]
  constructor
  · rintro ⟨h1, C, hC, hB⟩
    refine ⟨fun g hg ↦ ?_, C, hC, (eLpNorm_hlpOp_le_iff_integralOp_le hq hr C).mp hB⟩
    let f := mulWeight (p := p) (-(α / q)) g
    have hf_mem := (memLp_mulWeight_iff (p := p) hq f).mp
      (hg.ae_eq (mulWeight_neg_mulWeight (α / q) g).symm)
    refine ⟨((ae_integrable_shift_iff lam mu nu q r α β f).mpr (h1 f hf_mem).1).mono
      fun y hy ↦ hy.congr
        (by filter_upwards [mulWeight_neg_mulWeight (α / q) g] with x hx; rw [hx]), ?_⟩
    rw [memLp_iff, eLpNorm_shift_back_eq (p := p) hr g]; exact (h1 f hf_mem).2.eLpNorm_lt_top
  · rintro ⟨h1, C, hC, hB⟩
    refine ⟨fun f hf ↦ ?_, C, hC, (eLpNorm_hlpOp_le_iff_integralOp_le hq hr C).mpr hB⟩
    have hg_mem := (memLp_mulWeight_iff (p := p) hq f).mpr hf
    have h_op : integralOp (hlpKernel (p := p) lam mu nu) f = hlpOp p lam mu nu f :=
      funext fun y ↦ (hlpOp_def p lam mu nu f y).symm
    refine ⟨(ae_integrable_shift_iff lam mu nu q r α β f).mp (h1 _ hg_mem).1, ?_⟩
    rw [memLp_iff, h_op, ← eLpNorm_shift_hlpOp_eq hr f]; exact (h1 _ hg_mem).2.eLpNorm_lt_top

private lemma hlpOpNorm_eq_integralOpNorm_haar {lam mu nu q r α β : ℝ}
    (hq : 0 < q) (hr : 0 < r) :
    hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β =
      integralOpNorm (hlpKernel (p := p) lam (mu - α / q) (nu + β / r))
        (ENNReal.ofReal q) (ENNReal.ofReal r) (padicHaar p) (padicHaar p) := by
  have h_op : ∀ u : ℚ_[p] → ℝ, integralOp (hlpKernel (p := p) lam mu nu) u = hlpOp p lam mu nu u :=
    fun u ↦ funext fun y ↦ (hlpOp_def p lam mu nu u y).symm
  rw [hlpOpNorm_def, integralOpNorm_def, integralOpNorm_def]
  congr 1; ext C; simp only [mem_ofPred_eq, h_op]
  exact and_congr_right fun _ ↦ eLpNorm_hlpOp_le_iff_integralOp_le hq hr C

end MeasureBridge

end Helpers

/-! ### Boundedness and Norm Upper Bound from $L^q_\alpha$ to $L^\infty$ ($1 < q < \infty$) -/

section LqToLinfCond

/-- Equivalence between the $\alpha$-form and $\nu$-form parameter conditions for
$L^q_\alpha \to L^\infty$ boundedness when $1 < q < \infty$. -/
theorem hlp_Lq_to_Linf_cond_iff {q : ℝ} (hq : 1 < q) (lam mu nu α : ℝ) :
    (lam = mu + nu + 1 - (α + 1) / q ∧ q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1)) ↔
      (lam = mu + nu + 1 - (α + 1) / q ∧ 0 < nu ∧ nu < lam) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  constructor <;> rintro ⟨hlam, h1, h2⟩ <;> refine ⟨hlam, ?_, ?_⟩
  · have h1' := (lt_div_iff₀ hq0).mpr (by linarith : (mu + 1 - lam) * q < α + 1); linarith
  · have h2' := (div_lt_iff₀ hq0).mpr (by linarith : α + 1 < (mu + 1) * q); linarith
  · have h1' := (lt_div_iff₀ hq0).mp (by linarith : mu + 1 - lam < (α + 1) / q); linarith
  · have h2' := (div_lt_iff₀ hq0).mp (by linarith : (α + 1) / q < mu + 1); linarith

/-- Equivalence between the $\alpha$-form parameter condition and the Hölder-conjugate $q'$-form
parameter condition for $L^q_\alpha \to L^\infty$ boundedness ($1 < q < \infty$). -/
theorem hlp_Lq_to_Linf_cond_conj_iff {q q' : ℝ} (hq : 1 < q) (hq_conj : q.HolderConjugate q')
    (lam mu nu α : ℝ) :
    (lam = mu + nu + 1 - (α + 1) / q ∧ q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1)) ↔
      (lam = mu + nu - α + (α + 1) / q' ∧
        -q' * (mu - α) < α + 1 ∧ α + 1 < q' * (lam - mu + α)) := by
  have hq'0 : 0 < q' := hq_conj.symm.pos
  have hsum : 1 / q + 1 / q' = 1 := by simpa using hq_conj.one_div_add_one_div
  have hα_split : (α + 1) / q + (α + 1) / q' = α + 1 := by
    rw [show (α + 1) / q + (α + 1) / q' = (α + 1) * (1 / q + 1 / q') by ring, hsum, mul_one]
  rw [hlp_Lq_to_Linf_cond_iff hq]
  constructor
  · rintro ⟨hlam, hnu, hnulam⟩
    have hmul2 := mul_lt_mul_of_pos_left (by linarith : (α + 1) / q' < lam - mu + α) hq'0
    rw [mul_div_cancel₀ _ hq'0.ne'] at hmul2
    have hmul1 := mul_lt_mul_of_pos_left (by linarith : -(mu - α) < (α + 1) / q') hq'0
    rw [mul_div_cancel₀ _ hq'0.ne'] at hmul1
    exact ⟨by linarith, by linarith, hmul2⟩
  · rintro ⟨hlam', h1, h2⟩
    have hlt1 : -(mu - α) < (α + 1) / q' := (lt_div_iff₀ hq'0).mpr (by linarith)
    have hlt2 : (α + 1) / q' < lam - mu + α := (div_lt_iff₀ hq'0).mpr (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩

end LqToLinfCond

section LqToLinf

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma lintegral_mul_hlpKernel_adjoint_bound {lam mu nu q α C : ℝ}
    (hB : ∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) →
      (∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p)) ∧
      eLpNorm (hlpOp p lam mu nu f) ∞ (padicHaar p) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α))
    {f g : ℚ_[p] → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_mem : MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α))
    (hg_mem : MemLp g 1 (padicHaar p)) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α * f x) *
        (∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam nu (mu - α) y x * g y) ∂(padicHaar p))
        ∂(padicHaar p) ≤
      ENNReal.ofReal C * eLpNorm g 1 (padicHaar p) *
        eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
  let μ := padicHaar p
  have hf_haar := (aestronglyMeasurable_weightedPadicMeasure_iff p α).mp hf_mem.aestronglyMeasurable
  have hg_haar := hg_mem.aestronglyMeasurable
  have hprod_aemeas : AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦
      ENNReal.ofReal (hlpKernel (p := p) lam mu nu z.1 z.2) *
        ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2)) (μ.prod μ) :=
    ((aestronglyMeasurable_hlpKernel lam mu nu μ μ).aemeasurable.ennreal_ofReal.mul
      (hf_haar.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).aemeasurable.ennreal_ofReal).mul
      (hg_haar.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aemeasurable.ennreal_ofReal
  have h_lhs_eq : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α * f x) *
        (∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam nu (mu - α) y x * g y) ∂μ) ∂μ =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam mu nu x y) *
        ENNReal.ofReal (f x) * ENNReal.ofReal (g y) ∂μ ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    have hm_y : AEMeasurable (fun y ↦
        ENNReal.ofReal (hlpKernel (p := p) lam nu (mu - α) y x * g y)) μ :=
      ((measurable_hlpKernel_left lam nu (mu - α) x).aemeasurable.mul
        hg_haar.aemeasurable).ennreal_ofReal
    rw [← lintegral_const_mul'' _ hm_y]; refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) α) (hf_nn x)),
      ← ENNReal.ofReal_mul (hlpKernel_nonneg _ _ _ _ _),
      ← ENNReal.ofReal_mul (mul_nonneg (hlpKernel_nonneg _ _ _ _ _) (hf_nn x))]
    congr 1; calc (‖x‖ ^ α * f x) * (hlpKernel (p := p) lam nu (mu - α) y x * g y)
        = (‖x‖ ^ α * hlpKernel (p := p) lam nu (mu - α) y x) * f x * g y := by ring
      _ = hlpKernel (p := p) lam mu nu x y * f x * g y := by rw [hlpKernel_adjoint_mul]
  have h_swap : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam mu nu x y) *
        ENNReal.ofReal (f x) * ENNReal.ofReal (g y) ∂μ ∂μ =
      ∫⁻ y, ENNReal.ofReal (g y) *
        (∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam mu nu x y * f x) ∂μ) ∂μ := by
    rw [lintegral_lintegral_swap hprod_aemeas]; refine lintegral_congr fun y ↦ ?_
    have hm_x : AEMeasurable (fun x ↦ ENNReal.ofReal (hlpKernel (p := p) lam mu nu x y * f x)) μ :=
      ((measurable_hlpKernel_left lam mu nu y).aemeasurable.mul hf_haar.aemeasurable).ennreal_ofReal
    rw [← lintegral_const_mul'' _ hm_x]; refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (hlpKernel_nonneg _ _ _ _ _), mul_comm (ENNReal.ofReal (g y))]
  obtain ⟨hint_f, hbound_f⟩ := hB f hf_mem
  have h_top_ae : ∀ᵐ y ∂μ, ‖hlpOp p lam mu nu f y‖ₑ ≤ eLpNorm (hlpOp p lam mu nu f) ∞ μ := by
    have hprod_f := (aestronglyMeasurable_hlpKernel lam mu nu μ μ).mul hf_haar.comp_fst
    have hHf_meas : AEStronglyMeasurable (hlpOp p lam mu nu f) μ := by
      rw [show hlpOp p lam mu nu f = integralOp (hlpKernel (p := p) lam mu nu) f from
        funext fun y ↦ (hlpOp_def p lam mu nu f y).symm]
      exact hprod_f.prod_swap.integral_prod_right'.congr (.of_forall fun _ ↦ rfl)
    rw [eLpNorm_exponent_top hHf_meas]; exact ae_le_eLpNormEssSup
  have h_ae_le : ∀ᵐ y ∂μ, ENNReal.ofReal (g y) *
      (∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam mu nu x y * f x) ∂μ) ≤
      (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α)) * ‖g y‖ₑ := by
    filter_upwards [hint_f, h_top_ae] with y hy_int hy_top
    rw [lintegral_ofReal_eq_enorm_integral'
        (fun x ↦ mul_nonneg (hlpKernel_nonneg _ _ _ _ _) (hf_nn x)) hy_int,
      ← hlpOp_eq_integral, Real.eNorm_of_nonneg (hg_nn y), mul_comm]
    gcongr; exact hy_top.trans hbound_f
  calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α * f x) *
        (∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam nu (mu - α) y x * g y) ∂μ) ∂μ
      = ∫⁻ y, ENNReal.ofReal (g y) *
          (∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam mu nu x y * f x) ∂μ) ∂μ :=
          h_lhs_eq.trans h_swap
    _ ≤ ∫⁻ y, (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α)) *
          ‖g y‖ₑ ∂μ := lintegral_mono_ae h_ae_le
    _ = ENNReal.ofReal C * eLpNorm g 1 μ *
          eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
          rw [lintegral_const_mul'' _ hg_haar.eNorm,
            ← eLpNorm_one_eq_lintegral_eNorm hg_haar]; ring

private lemma hlp_Lq_to_Linf_adjoint_bounded {lam mu nu q α : ℝ} (hq : 1 < q)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) ∞ α 0) :
    IsHlpBounded p lam nu (mu - α) 1 (ENNReal.ofReal q.conjExponent) 0 α := by
  have hconj : q.HolderConjugate q.conjExponent := .conjExponent hq
  set q' := q.conjExponent
  set M := hlpOpNorm p lam mu nu (ENNReal.ofReal q) ∞ α 0
  have hM_nn : 0 ≤ M := hlpOpNorm_nonneg p lam mu nu _ _ _ _
  have hB_opt : ∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) →
      (∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p)) ∧
      eLpNorm (hlpOp p lam mu nu f) ∞ (padicHaar p) ≤
        ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) := fun f hf ↦
    ⟨(ae_weightedPadicMeasure_iff p 0).mp (hB.ae_integrable hf), by
      simpa only [← eLpNorm_top_weightedPadicMeasure (p := p) 0] using
        eLpNorm_hlpOp_le_hlpOpNorm p hB hf⟩
  have hB_adj : ∀ g : ℚ_[p] → ℝ, (∀ y, 0 ≤ g y) → MemLp g 1 (weightedPadicMeasure p 0) →
      (∀ᵐ x ∂(weightedPadicMeasure p α),
        Integrable (fun y ↦ hlpKernel (p := p) lam nu (mu - α) y x * g y) (padicHaar p)) ∧
      eLpNorm (hlpOp p lam nu (mu - α) g) (ENNReal.ofReal q') (weightedPadicMeasure p α) ≤
        ENNReal.ofReal M * eLpNorm g 1 (weightedPadicMeasure p 0) := by
    intro g hg_nn hg_mem
    have hg1 : MemLp g 1 (padicHaar p) := by simpa using hg_mem
    let G : ℚ_[p] → ℝ≥0∞ := fun x ↦
      ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam nu (mu - α) y x * g y) ∂(padicHaar p)
    have hprod_meas := (aestronglyMeasurable_hlpKernel lam nu (mu - α) (padicHaar p)
      (padicHaar p)).mul hg1.aestronglyMeasurable.comp_fst
    have hG_meas : AEMeasurable G (padicHaar p) :=
      hprod_meas.aemeasurable.ennreal_ofReal.prod_swap.lintegral_prod_right'
    have h_sphere_null : ∀ k : ℤ,
        padicHaar p ({x : ℚ_[p] | G x = ∞} ∩ padicSphere p k) = 0 := by
      intro k
      let f_k : ℚ_[p] → ℝ := (padicSphere p k).indicator (fun _ ↦ 1)
      have hSk_fin : weightedPadicMeasure p α (padicSphere p k) ≠ ∞ := by
        rw [weightedPadicMeasure_apply p α (measurableSet_padicSphere (p := p) k),
          setLIntegral_congr_fun (measurableSet_padicSphere (p := p) k) (fun x hx ↦ by
            rw [mem_padicSphere_iff.mp hx]), setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (padicHaar_padicSphere_ne_top (p := p) k)
      have hf_k_mem := memLp_indicator_const (ENNReal.ofReal q)
        (measurableSet_padicSphere (p := p) k).nullMeasurableSet (1 : ℝ) (Or.inr hSk_fin)
      have h_est := lintegral_mul_hlpKernel_adjoint_bound hB_opt (f := f_k)
        (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hg_nn hf_k_mem hg1
      have h_eq_set : ∫⁻ x in padicSphere p k, ENNReal.ofReal (‖x‖ ^ α) * G x ∂(padicHaar p) =
          ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α * f_k x) * G x ∂(padicHaar p) := by
        rw [← lintegral_indicator (measurableSet_padicSphere (p := p) k)]
        refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ padicSphere p k <;> simp [f_k, hx]
      have h_fin_set : ∫⁻ x in padicSphere p k, ENNReal.ofReal (‖x‖ ^ α) * G x ∂(padicHaar p) ≠
          ∞ := by
        rw [h_eq_set]
        exact (h_est.trans_lt (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg1.eLpNorm_lt_top)
          hf_k_mem.eLpNorm_lt_top)).ne
      have hae_lt := ae_lt_top' (((continuous_norm.measurable.pow_const
        α).ennreal_ofReal.aemeasurable.mul hG_meas).restrict) h_fin_set
      have hsub : {x : ℚ_[p] | G x = ∞} ∩ padicSphere p k ⊆
          {x : ℚ_[p] | ¬ ENNReal.ofReal (‖x‖ ^ α) * G x < ∞} ∩ padicSphere p k := by
        rintro x ⟨hxG, hxS⟩; refine ⟨?_, hxS⟩
        have hpos : ENNReal.ofReal (‖x‖ ^ α) ≠ 0 := (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (ne_zero_of_mem_padicSphere hxS)) α)).ne'
        rw [mem_ofPred_eq, not_lt, top_le_iff, mem_ofPred_eq.mp hxG, ENNReal.mul_top hpos]
      refine measure_mono_null hsub ?_
      rw [← Measure.restrict_apply' (measurableSet_padicSphere (p := p) k)]; exact ae_iff.mp hae_lt
    have hG_lt_top : ∀ᵐ x ∂(padicHaar p), G x < ∞ := by
      rw [ae_iff]
      have hsub : {x : ℚ_[p] | ¬ G x < ∞} ⊆
          ({(0 : ℚ_[p])} ∪ ⋃ k : ℤ, {x : ℚ_[p] | G x = ∞} ∩ padicSphere p k) := by
        intro x hx; by_cases hx0 : x = 0
        · exact Or.inl hx0
        · have hxc : x ∈ ({(0 : ℚ_[p])}ᶜ : Set ℚ_[p]) := hx0
          rw [compl_zero_eq_iUnion_padicSphere] at hxc; obtain ⟨k, hk⟩ := mem_iUnion.mp hxc
          exact Or.inr (mem_iUnion.mpr ⟨k, by simpa [lt_top_iff_ne_top] using hx, hk⟩)
      exact measure_mono_null hsub
        (measure_union_null (padicHaar_singleton p 0) (measure_iUnion_null h_sphere_null))
    have hInt : ∀ᵐ x ∂(weightedPadicMeasure p α),
        Integrable (fun y ↦ hlpKernel (p := p) lam nu (mu - α) y x * g y) (padicHaar p) := by
      rw [ae_weightedPadicMeasure_iff]
      filter_upwards [hprod_meas.prodMk_right, hG_lt_top] with x hx_meas hx_lt
      exact integrable_of_aestronglyMeasurable_of_lintegral_ofReal_lt_top'
        (fun y ↦ mul_nonneg (hlpKernel_nonneg _ _ _ _ _) (hg_nn y)) hx_meas hx_lt
    have h_op_eq : ∀ᵐ x ∂(padicHaar p), ‖hlpOp p lam nu (mu - α) g x‖ₑ = G x := by
      filter_upwards [(ae_weightedPadicMeasure_iff p α).mp hInt] with x hx_int
      rw [hlpOp_eq_integral]; exact (lintegral_ofReal_eq_enorm_integral'
        (fun y ↦ mul_nonneg (hlpKernel_nonneg _ _ _ _ _) (hg_nn y)) hx_int).symm
    have hh_meas : AEStronglyMeasurable (hlpOp p lam nu (mu - α) g)
        (weightedPadicMeasure p α) :=
      (aestronglyMeasurable_weightedPadicMeasure_iff p α).mpr
        hprod_meas.prod_swap.integral_prod_right'
    have hdual : ∀ (φ : ℚ_[p] → ℝ) (s : Set ℚ_[p]), weightedPadicMeasure p α s ≠ ∞ →
        (∀ x, x ∉ s → φ x = 0) → MemLp φ ∞ (weightedPadicMeasure p α) →
        ‖∫ x, ⟪hlpOp p lam nu (mu - α) g x, φ x⟫_ℝ ∂(weightedPadicMeasure p α)‖ₑ ≤
          (ENNReal.ofReal M * eLpNorm g 1 (weightedPadicMeasure p 0)) *
            eLpNorm φ (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
      intro φ s hs hsupp hφ_top
      have hφ_q : MemLp φ (ENNReal.ofReal q) (weightedPadicMeasure p α) :=
        hφ_top.mono_exponent_of_measure_support_ne_top hsupp hs le_top
      have h_est := lintegral_mul_hlpKernel_adjoint_bound hB_opt
        (fun x ↦ norm_nonneg (φ x)) hg_nn hφ_q.norm hg1
      have h_int_eq : ∫⁻ x, ‖⟪hlpOp p lam nu (mu - α) g x, φ x⟫_ℝ‖ₑ
            ∂(weightedPadicMeasure p α) =
          ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α * ‖φ x‖) * G x ∂(padicHaar p) := by
        have h1 := ((aestronglyMeasurable_weightedPadicMeasure_iff p α).mp hh_meas).eNorm
        have h2 := ((aestronglyMeasurable_weightedPadicMeasure_iff p α).mp
          hφ_top.aestronglyMeasurable).eNorm
        have h12 : AEMeasurable (fun x ↦ ‖hlpOp p lam nu (mu - α) g x‖ₑ * ‖φ x‖ₑ) (padicHaar p) :=
          h1.mul h2
        rw [show (∫⁻ x, ‖⟪hlpOp p lam nu (mu - α) g x, φ x⟫_ℝ‖ₑ ∂(weightedPadicMeasure p α)) =
            ∫⁻ x, ‖hlpOp p lam nu (mu - α) g x‖ₑ * ‖φ x‖ₑ ∂(weightedPadicMeasure p α) from
            lintegral_congr fun x ↦ by simp [RCLike.inner_apply, eNorm_mul, mul_comm],
          lintegral_weightedPadicMeasure p α h12]
        refine lintegral_congr_ae ?_; filter_upwards [h_op_eq] with x hx
        rw [hx, ← ofReal_norm, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg x) α)]; ring
      calc ‖∫ x, ⟪hlpOp p lam nu (mu - α) g x, φ x⟫_ℝ ∂(weightedPadicMeasure p α)‖ₑ
          ≤ ∫⁻ x, ‖⟪hlpOp p lam nu (mu - α) g x, φ x⟫_ℝ‖ₑ ∂(weightedPadicMeasure p α) :=
              eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α * ‖φ x‖) * G x ∂(padicHaar p) := h_int_eq
        _ ≤ ENNReal.ofReal M * eLpNorm g 1 (padicHaar p) *
              eLpNorm (fun x ↦ ‖φ x‖) (ENNReal.ofReal q) (weightedPadicMeasure p α) := h_est
        _ = (ENNReal.ofReal M * eLpNorm g 1 (weightedPadicMeasure p 0)) *
              eLpNorm φ (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
              rw [eLpNorm_norm φ hφ_q.aestronglyMeasurable, weightedPadicMeasure_zero]
    have hconj_enn : (ENNReal.ofReal q').HolderConjugate (ENNReal.ofReal q) :=
      hconj.symm.ennrealOfReal
    exact ⟨hInt, hh_meas.eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℝ) (H := ℝ)
      ENNReal.ofReal_ne_top hdual⟩
  exact isHlpBounded_of_nonneg p hM_nn (fun g hg_nn hg ↦ (hB_adj g hg_nn hg).1)
    (fun g hg_nn hg ↦ (hB_adj g hg_nn hg).2)

private lemma hlp_Lq_to_Linf_bound_aux {lam mu nu q q' α : ℝ} (hq : 1 < q)
    (hq_conj : q.HolderConjugate q')
    (hcond : lam = mu + nu + 1 - (α + 1) / q ∧ q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1)) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) ∞ α 0 ∧
      hlpOpNorm p lam mu nu (ENNReal.ofReal q) ∞ α 0 ≤
        (hlpKernelConst p (q' * (mu - α) + α) (q' * lam)) ^ (1 / q') := by
  obtain ⟨hlam', h1, h2⟩ := (hlp_Lq_to_Linf_cond_conj_iff hq hq_conj lam mu nu α).mp hcond
  have hq'0 : 0 < q' := hq_conj.symm.pos
  have ha : -1 < q' * (mu - α) + α := by linarith
  have hlam_a : 0 < q' * lam - (q' * (mu - α) + α) - 1 := by linarith
  let C : ℝ := (hlpKernelConst p (q' * (mu - α) + α) (q' * lam)) ^ (1 / q')
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (hlpKernelConst_pos ha hlam_a).le _
  have hconj_enn : (ENNReal.ofReal q').HolderConjugate (ENNReal.ofReal q) :=
    hq_conj.symm.ennrealOfReal
  have hK_mem : ∀ {y : ℚ_[p]}, y ≠ 0 →
      MemLp (fun x ↦ hlpKernel (p := p) lam (mu - α) nu x y)
        (ENNReal.ofReal q') (weightedPadicMeasure p α) ∧
      eLpNorm (fun x ↦ hlpKernel (p := p) lam (mu - α) nu x y)
        (ENNReal.ofReal q') (weightedPadicMeasure p α) = ENNReal.ofReal C := by
    intro y hy
    have hmeas :=
      (measurable_hlpKernel_left lam (mu - α) nu y).aestronglyMeasurable (μ := padicHaar p)
    have hlin : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α) *
          ‖hlpKernel (p := p) lam (mu - α) nu x y‖ₑ ^ q' ∂(padicHaar p) =
        ENNReal.ofReal (hlpKernelConst p (q' * (mu - α) + α) (q' * lam)) := by
      have h_eq : ∀ x : ℚ_[p], ENNReal.ofReal (‖x‖ ^ α) *
            ‖hlpKernel (p := p) lam (mu - α) nu x y‖ₑ ^ q' =
          ENNReal.ofReal (hlpKernel (p := p) (q' * lam) (q' * (mu - α) + α) (q' * nu) x y) := by
        intro x; rcases eq_or_ne x 0 with rfl | hx
        · simp [ENNReal.zero_rpow_of_pos hq'0]
        have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [Real.eNorm_of_nonneg (hlpKernel_nonneg _ _ _ _ _),
          ENNReal.ofReal_rpow_of_nonneg (hlpKernel_nonneg _ _ _ _ _) hq'0.le,
          hlpKernel_rpow hq'0 x y, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le α),
          hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy]
        congr 1; rw [show ‖x‖ ^ α * (‖x‖ ^ (q' * (mu - α)) * ‖y‖ ^ (q' * nu) /
            max ‖x‖ ‖y‖ ^ (q' * lam)) = (‖x‖ ^ α * ‖x‖ ^ (q' * (mu - α))) * ‖y‖ ^ (q' * nu) /
            max ‖x‖ ‖y‖ ^ (q' * lam) by ring, ← Real.rpow_add hx0, add_comm]
      simp_rw [h_eq]; rw [lintegral_hlpKernel_left_general ha hlam_a hy]
      have hexp0 : q' * (mu - α) + α + q' * nu + 1 - q' * lam = 0 := by
        have hmul := congrArg (q' * ·) hlam'; field_simp [hq'0.ne'] at hmul; linarith
      rw [hexp0, Real.rpow_zero, mul_one]
    have heLp : eLpNorm (fun x ↦ hlpKernel (p := p) lam (mu - α) nu x y)
          (ENNReal.ofReal q') (weightedPadicMeasure p α) = ENNReal.ofReal C := by
      rw [eLpNorm_weightedPadicMeasure_eq p α (ENNReal.ofReal_pos.mpr hq'0).ne'
          ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq'0.le, hlin,
        ENNReal.ofReal_rpow_of_nonneg (hlpKernelConst_pos ha hlam_a).le
          (one_div_nonneg.mpr hq'0.le)]
    exact ⟨memLp_iff.mpr (heLp ▸ ENNReal.ofReal_lt_top), heLp⟩
  have hInt : ∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) →
      ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p) := by
    intro f hf; filter_upwards [ae_ne_zero_padicHaar p] with y hy
    have hint_w := (hK_mem hy).1.integrable_mul hf
    rw [integrable_weightedPadicMeasure_iff p α] at hint_w
    refine hint_w.congr ?_; filter_upwards [ae_ne_zero_padicHaar p] with x _
    dsimp only [Pi.mul_apply]; rw [← mul_assoc, ← hlpKernel_swap lam nu (mu - α) y x,
      hlpKernel_adjoint_mul]
  have hBound : ∀ f : ℚ_[p] → ℝ, MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) →
      eLpNorm (integralOp (hlpKernel (p := p) lam mu nu) f) ∞ (padicHaar p) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
    intro f hf
    have hf_haar := (aestronglyMeasurable_weightedPadicMeasure_iff p α).mp hf.aestronglyMeasurable
    have hprod := (aestronglyMeasurable_hlpKernel lam mu nu (padicHaar p) (padicHaar p)).mul
      hf_haar.comp_fst
    have hTf_meas : AEStronglyMeasurable (integralOp (hlpKernel (p := p) lam mu nu) f)
        (padicHaar p) := hprod.prod_swap.integral_prod_right'.congr (.of_forall fun _ ↦ rfl)
    rw [eLpNorm_exponent_top hTf_meas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_; filter_upwards [ae_ne_zero_padicHaar p] with y hy
    have h_int_eq : integralOp (hlpKernel (p := p) lam mu nu) f y =
        ∫ x, hlpKernel (p := p) lam (mu - α) nu x y * f x ∂(weightedPadicMeasure p α) := by
      rw [integralOp_def, integral_weightedPadicMeasure p α]
      refine integral_congr_ae ?_; filter_upwards [ae_ne_zero_padicHaar p] with x _
      rw [← hlpKernel_adjoint_mul lam mu nu α x y, hlpKernel_swap lam nu (mu - α) y x]; ring
    rw [h_int_eq]; exact TauCeti.enorm_integral_mul_le.trans_eq (by rw [(hK_mem hy).2])
  have hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) ∞ α 0 :=
    (isHlpBounded_top_right_iff p).mpr (IsIntegralOpBounded.mk' hC_nn hInt hBound)
  refine ⟨hB, hlpOpNorm_le_of_bound p hC_nn fun f hf ↦ ?_⟩
  have h_op : hlpOp p lam mu nu f = integralOp (hlpKernel (p := p) lam mu nu) f :=
    funext fun y ↦ hlpOp_def p lam mu nu f y
  simpa only [weightedPadicMeasure_zero, h_op] using hBound f hf

/-- Characterization of $L^q_\alpha \to L^\infty$ boundedness ($\alpha$-form) for
$1 < q < \infty$: `hlpOp p lam mu nu` is bounded from $L^q_\alpha$ to $L^\infty$ if and only if
$\lambda = \mu + \nu + 1 - (\alpha + 1)/q$ and $q(\mu + 1 - \lambda) < \alpha + 1 < q(\mu + 1)$. -/
theorem hlp_bounded_Lq_to_Linf_iff {lam mu nu q α : ℝ} (hq : 1 < q) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) ∞ α 0 ↔
      lam = mu + nu + 1 - (α + 1) / q ∧ q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1) := by
  have hconj : q.HolderConjugate q.conjExponent := .conjExponent hq
  set q' := q.conjExponent
  constructor
  · intro hB
    have hcond := hlp_bounded_necessity p le_rfl hconj.symm.lt.le
      (by simpa using hlp_Lq_to_Linf_adjoint_bounded hq hB)
    obtain ⟨h1, h2, h3⟩ := (hlpParamCond_iff_alpha one_pos hconj.symm.pos).mp hcond
    have hmul2 := mul_lt_mul_of_pos_left (by linarith : (α + 1) / q' < lam - mu + α) hconj.symm.pos
    rw [mul_div_cancel₀ _ hconj.symm.pos.ne'] at hmul2
    have hmul1 := mul_lt_mul_of_pos_left (by linarith : -(mu - α) < (α + 1) / q') hconj.symm.pos
    rw [mul_div_cancel₀ _ hconj.symm.pos.ne'] at hmul1
    exact (hlp_Lq_to_Linf_cond_conj_iff hq hconj lam mu nu α).mpr ⟨by linarith, by linarith, hmul2⟩
  · intro hcond; exact (hlp_Lq_to_Linf_bound_aux hq hconj hcond).1

/-- Characterization of $L^q_\alpha \to L^\infty$ boundedness ($\nu$-form) for $1 < q < \infty$:
`hlpOp p lam mu nu` is bounded from $L^q_\alpha$ to $L^\infty$ if and only if
$\lambda = \mu + \nu + 1 - (\alpha + 1)/q$ and $0 < \nu < \lambda$. -/
theorem hlp_bounded_Lq_to_Linf_iff_nu {lam mu nu q α : ℝ} (hq : 1 < q) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) ∞ α 0 ↔
      lam = mu + nu + 1 - (α + 1) / q ∧ 0 < nu ∧ nu < lam := by
  rw [hlp_bounded_Lq_to_Linf_iff hq, hlp_Lq_to_Linf_cond_iff hq]

/-- Operator norm upper bound for $H_{\lambda, \mu, \nu} \colon L^q_\alpha \to L^\infty$ when
$1 < q < \infty$ and $q, q'$ are Hölder conjugates. -/
theorem hlpOpNorm_Lq_to_Linf_le {lam mu nu q q' α : ℝ} (hq : 1 < q)
    (hq_conj : q.HolderConjugate q')
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) ∞ α 0) :
    hlpOpNorm p lam mu nu (ENNReal.ofReal q) ∞ α 0 ≤
      (hlpKernelConst p (q' * (mu - α) + α) (q' * lam)) ^ (1 / q') :=
  (hlp_Lq_to_Linf_bound_aux hq hq_conj ((hlp_bounded_Lq_to_Linf_iff hq).mp hB)).2

end LqToLinf

/-! ### Sharp Operator Norm for $L^q_\alpha \to L^q_\beta$ ($1 \le q < \infty$) -/

section SharpNormSameExp

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private noncomputable def testFn2Ext (α q ε : ℝ) : ℚ_[p] → ℝ :=
  ({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q - ε / q))

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma testFn2Ext_nonneg {α q ε : ℝ} (x : ℚ_[p]) : 0 ≤ testFn2Ext (p := p) α q ε x :=
  Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x

/-- Necessary and sufficient condition for $H_{\lambda, \mu, \nu} \colon L^q_\alpha \to L^q_\beta$
boundedness ($1 \le q < \infty$) in $\beta$-form. -/
theorem hlp_bounded_same_exp_iff {lam mu nu q α β : ℝ} (hq : 1 ≤ q) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β ↔
      lam = mu + nu + 1 + (β - α) / q ∧ -q * nu < β + 1 ∧ β + 1 < q * (lam - nu) :=
  (hlp_bounded_iff p hq le_rfl).trans (hlpParamCond_same_exp_iff (zero_lt_one.trans_le hq))

/-- Necessary and sufficient condition for $H_{\lambda, \mu, \nu} \colon L^q_\alpha \to L^q_\beta$
boundedness ($1 \le q < \infty$) in $\alpha$-form. -/
theorem hlp_bounded_same_exp_iff_alpha {lam mu nu q α β : ℝ} (hq : 1 ≤ q) :
    IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β ↔
      lam = mu + nu + 1 + (β - α) / q ∧ q * (mu + 1 - lam) < α + 1 ∧ α + 1 < q * (mu + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [hlp_bounded_iff_alpha p hq le_rfl]
  have hdiv : (β + 1) / q - (α + 1) / q = (β - α) / q := by field_simp [hq0.ne']; ring
  constructor <;> rintro ⟨hlam, h1, h2⟩ <;> exact ⟨by linarith, h1, h2⟩

private lemma hlpOpNorm_same_exp_upper {lam mu nu q α β : ℝ} (hq : 1 < q)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β) :
    hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β ≤
      hlpKernelConst p (mu - (α + 1) / q) lam := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcond : hlpParamCond lam mu nu q q α β := (hlp_bounded_iff p hq.le le_rfl).mp hB
  obtain ⟨hlam_a, halpha_gt, halpha_lt⟩ := (hlpParamCond_iff_alpha hq0 hq0).mp hcond
  have hq_conj : q.HolderConjugate q.conjExponent := .conjExponent hq
  set q' := q.conjExponent
  have hq'0 : 0 < q' := hq_conj.symm.pos
  have hq_sum : 1 / q + 1 / q' = 1 := by simpa using hq_conj.one_div_add_one_div
  have hinv_q' : (1 : ℝ) / q' = (q - 1) / q := by
    have hq_eq : 1 / q' = 1 - 1 / q := by linarith
    rw [hq_eq]; field_simp [hq0.ne']
  set A : ℝ := -(α + 1) / (q * q')
  have hA_eq : A = -((α + 1) / q) * (1 / q') := by dsimp only [A]; ring
  have hA1 : -1 / q' - mu / q' < A := by
    have hmul := mul_lt_mul_of_pos_right (by linarith [(div_lt_iff₀ hq0).mpr (by linarith :
      α + 1 < (mu + 1) * q)] : -1 - mu < -((α + 1) / q)) (one_div_pos.mpr hq'0)
    rw [hA_eq]; linarith [show (-1 - mu) * (1 / q') = -1 / q' - mu / q' by ring]
  have hA2 : A < -1 / q' - mu / q' + lam / q' := by
    have hmul := mul_lt_mul_of_pos_right (by linarith [(lt_div_iff₀ hq0).mpr (by linarith :
      (mu + 1 - lam) * q < α + 1)] : -((α + 1) / q) < -1 - mu + lam) (one_div_pos.mpr hq'0)
    rw [hA_eq]; linarith [show (-1 - mu + lam) * (1 / q') = -1 / q' - mu / q' + lam / q' by ring]
  have hA3 : -(β + 1) / q - nu - mu / q' - 1 / q' + lam / q' < A := by
    have hneg : -(β + 1 + q * nu) / (q * q) < 0 :=
      div_neg_of_neg_of_pos (by linarith [hcond.2.1]) (mul_pos hq0 hq0)
    have h_id : -(β + 1) / q - nu - mu / q' - 1 / q' + lam / q' - A =
        -(β + 1 + q * nu) / (q * q) := by
      have hrw : -(β + 1) / q - nu - mu / q' - 1 / q' + lam / q' - A =
          -(β + 1) / q - nu + (lam - mu - 1 + (α + 1) / q) * (1 / q') := by rw [hA_eq]; ring
      rw [hrw, hinv_q', hcond.1]; field_simp [hq0.ne']; ring
    linarith
  have hA4 : A < -(β + 1) / q - nu - mu / q' - 1 / q' + lam := by
    have hpos_div : 0 < (q * (lam - nu) - (β + 1)) / (q * q) :=
      div_pos (by linarith [hcond.2.2]) (mul_pos hq0 hq0)
    have h_id : (-(β + 1) / q - nu - mu / q' - 1 / q' + lam) - A =
        (q * (lam - nu) - (β + 1)) / (q * q) := by
      have hrw : (-(β + 1) / q - nu - mu / q' - 1 / q' + lam) - A =
          -(β + 1) / q - nu + lam + (-mu - 1 + (α + 1) / q) * (1 / q') := by rw [hA_eq]; ring
      rw [hrw, hinv_q', hcond.1]; field_simp [hq0.ne']; ring
    linarith
  have hbound := (hlp_caseI_bound p hq le_rfl hq_conj hcond hq_conj.symm hA1 hA2 hA3 hA4).2
  have he1 : mu / q' * q' + A * q' = mu - (α + 1) / q := by
    dsimp only [A]; field_simp [hq0.ne', hq'0.ne']; ring
  have he2 : nu / q * q + q * (nu / q' + mu / q' + A + 1 / q' - lam / q') + β =
      lam - (mu - (α + 1) / q) - 2 := by
    have hrw : nu / q * q + q * (nu / q' + mu / q' + A + 1 / q' - lam / q') + β =
        nu + q * ((nu + mu + 1 - lam - (α + 1) / q) * (1 / q')) + β := by
      rw [div_mul_cancel₀ _ hq0.ne', hA_eq]; ring
    rw [hrw, hinv_q', hcond.1]; field_simp [hq0.ne']; ring
  rw [he1, div_mul_cancel₀ _ hq'0.ne', he2, div_mul_cancel₀ _ hq0.ne', hlpKernelConst_symm]
    at hbound
  have ha1 : -1 < mu - (α + 1) / q := by linarith [(div_lt_iff₀ hq0).mpr (by linarith :
    α + 1 < (mu + 1) * q)]
  have hl_a : 0 < lam - (mu - (α + 1) / q) - 1 := by linarith [(lt_div_iff₀ hq0).mpr (by linarith :
    (mu + 1 - lam) * q < α + 1)]
  exact hbound.trans_eq (by
    rw [← Real.rpow_add (hlpKernelConst_pos ha1 hl_a), add_comm (1 / q') (1 / q), hq_sum,
      Real.rpow_one])

private lemma integrableOn_hlpKernel_ge_zpow {lam a : ℝ} (ha : a - lam < -1) (m : ℤ) :
    IntegrableOn (fun t : ℚ_[p] ↦ hlpKernel (p := p) lam a 0 t 1)
      {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖} (padicHaar p) := by
  let S := {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖}
  let G₁ := {t : ℚ_[p] | (p : ℝ) ^ (0 : ℤ) ≤ ‖t‖}
  let A := {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖ ∧ ‖t‖ ≤ 1}
  have hG₁_int :
      IntegrableOn (fun t : ℚ_[p] ↦ hlpKernel (p := p) lam a 0 t 1) G₁ (padicHaar p) := by
    refine (integrableOn_norm_rpow_ge_iff (p := p) (a - lam) 0).mpr ha |>.congr_fun ?_
      (measurableSet_ge_zpow (p := p) 0)
    intro t ht; have ht1 : (1 : ℝ) ≤ ‖t‖ := by simpa using ht
    dsimp only; rw [hlpKernel_of_norm_ge (norm_pos_iff.mp (zero_lt_one.trans_le ht1)) one_ne_zero
      (by simpa using ht1), Real.rpow_zero, mul_one]
  have hA_meas : MeasurableSet A :=
    (measurableSet_ge_zpow (p := p) (-m)).inter (by simpa using measurableSet_padicBall (p := p) 0)
  have hA_fin : padicHaar p A < ∞ :=
    (measure_mono (fun _ ht ↦ show _ ≤ (p : ℝ) ^ (0 : ℤ) by simpa using ht.2)).trans_lt
      (padicHaar_padicBall_ne_top (p := p) 0).lt_top
  have hA_int : IntegrableOn (fun t : ℚ_[p] ↦ hlpKernel (p := p) lam a 0 t 1) A (padicHaar p) := by
    refine Measure.integrableOn_of_bounded (M := max (((p : ℝ) ^ (-m)) ^ a) 1) hA_fin.ne
      (measurable_hlpKernel_left lam a 0 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA_meas] with t ht
    have ht_pos : 0 < ‖t‖ := (zpow_pos prime_pos (-m)).trans_le ht.1
    rw [Real.norm_of_nonneg (hlpKernel_nonneg _ _ _ _ _),
      hlpKernel_of_norm_le (norm_pos_iff.mp ht_pos) one_ne_zero (by simpa using ht.2),
      norm_one, Real.one_rpow, mul_one]
    rcases le_or_gt 0 a with ha0 | ha0
    · exact (Real.rpow_le_one ht_pos.le ht.2 ha0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (zpow_pos prime_pos (-m)) ht.1 ha0.le).trans
        (le_max_left _ _)
  exact (hA_int.union hG₁_int).mono_set fun t ht ↦ by
    by_cases ht1 : ‖t‖ ≤ 1
    · exact Or.inl ⟨ht, ht1⟩
    · exact Or.inr (by simpa [G₁] using (not_le.mp ht1).le)

private lemma hlpOp_testFn2Ext_lower_ge_zpow {lam mu nu q r α β ε : ℝ}
    (hcond : hlpParamCond lam mu nu q r α β) (m : ℤ)
    {y : ℚ_[p]} (hy : (p : ℝ) ^ m ≤ ‖y‖)
    (hint : Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2Ext (p := p) α q ε x)
      (padicHaar p)) :
    (∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖},
        hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1 ∂(padicHaar p)) *
        ‖y‖ ^ (-(β + 1) / r - ε / q) ≤
      hlpOp p lam mu nu (testFn2Ext (p := p) α q ε) y := by
  have hy_pos : 0 < ‖y‖ := (zpow_pos prime_pos m).trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hint_t := (integrable_comp_mul_left_padicHaar_iff hy0
    (fun x ↦ hlpKernel (p := p) lam mu nu x y * testFn2Ext (p := p) α q ε x)).mpr hint
  have hset_le : ∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖},
      hlpKernel (p := p) lam mu nu (y * t) y * testFn2Ext (p := p) α q ε (y * t) ∂(padicHaar p) ≤
      ∫ t, hlpKernel (p := p) lam mu nu (y * t) y *
        testFn2Ext (p := p) α q ε (y * t) ∂(padicHaar p) :=
    setIntegral_le_integral hint_t
      (.of_forall fun t ↦ mul_nonneg (hlpKernel_nonneg _ _ _ _ _) (testFn2Ext_nonneg (y * t)))
  have hcongr : ∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖},
      hlpKernel (p := p) lam mu nu (y * t) y * testFn2Ext (p := p) α q ε (y * t) ∂(padicHaar p) =
      ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) *
        ∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖},
          hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1 ∂(padicHaar p) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_ge_zpow (p := p) (-m)) fun t ht ↦ ?_
    have ht_pos : 0 < ‖t‖ := (zpow_pos prime_pos (-m)).trans_le ht
    have ht0 : t ≠ 0 := norm_pos_iff.mp ht_pos
    have hyt_mem : (1 : ℝ) ≤ ‖y * t‖ := by
      rw [norm_mul]
      calc (1 : ℝ) = (p : ℝ) ^ m * (p : ℝ) ^ (-m) := by
            rw [← zpow_add₀ prime_pos.ne', add_neg_cancel, zpow_zero]
        _ ≤ ‖y‖ * ‖t‖ := mul_le_mul hy ht (zpow_pos prime_pos (-m)).le hy_pos.le
    have hkern : hlpKernel (p := p) lam mu nu (y * t) y =
        ‖y‖ ^ (mu + nu - lam) * hlpKernel (p := p) lam mu nu t 1 := by
      simpa [mul_one] using hlpKernel_mul_left (p := p) (lam := lam) (mu := mu) (nu := nu)
        (a := y) (x := t) (y := 1) hy0
    have hkt : hlpKernel (p := p) lam mu nu t 1 * ‖t‖ ^ (-(α + 1) / q - ε / q) =
        hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1 := by
      rw [hlpKernel_of_ne_zero ht0 one_ne_zero, hlpKernel_of_ne_zero ht0 one_ne_zero, norm_one,
        Real.one_rpow, Real.one_rpow, mul_one, mul_one, ← mul_div_right_comm,
        ← Real.rpow_add ht_pos]; congr 2; ring
    have hy_rpow : ‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q - ε / q) =
        ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    rw [hkern, testFn2Ext, Set.indicator_of_mem hyt_mem, norm_mul,
      Real.mul_rpow hy_pos.le ht_pos.le,
      show ‖y‖ ^ (mu + nu - lam) * hlpKernel (p := p) lam mu nu t 1 *
          (‖y‖ ^ (-(α + 1) / q - ε / q) * ‖t‖ ^ (-(α + 1) / q - ε / q)) =
          (‖y‖ ^ (mu + nu - lam) * ‖y‖ ^ (-(α + 1) / q - ε / q)) *
            (hlpKernel (p := p) lam mu nu t 1 * ‖t‖ ^ (-(α + 1) / q - ε / q)) by ring,
      hy_rpow, hkt]
  have hy1 : ‖y‖ * ‖y‖ ^ (mu + nu - lam - (α + 1) / q - ε / q) = ‖y‖ ^ (-(β + 1) / r - ε / q) := by
    have hexp_y : 1 + (mu + nu - lam - (α + 1) / q - ε / q) = -(β + 1) / r - ε / q := by
      have hlam_eq := hcond.1; rw [neg_div]; linarith
    nth_rw 1 [← Real.rpow_one ‖y‖]; rw [← Real.rpow_add hy_pos 1 _, hexp_y]
  have hmul_le := mul_le_mul_of_nonneg_left (hcongr.symm.trans_le hset_le) hy_pos.le
  rw [hlpOp_eq_integral, integral_padicHaar_eq_norm_mul_comp_mul_left hy0]
  refine le_trans ?_ hmul_le; rw [← hy1]; exact le_of_eq (by ring)

private lemma hlpOpNorm_testFn2Ext_lower_master {lam mu nu q r α β ε : ℝ} (hq : 0 < q)
    (hr : 0 < r) (hcond : hlpParamCond lam mu nu q r α β)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β)
    (hε : 0 < ε) (m : ℤ) :
    ((p : ℝ) ^ m) ^ (-ε / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(r / q) * ε))) ^ (1 / r) *
        (∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖},
          hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1 ∂(padicHaar p)) ≤
      hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q) := by
  let f := testFn2Ext (p := p) α q ε
  have hf_mem : MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) := memLp_testFn2 hq hε
  have h_op : hlpOp p lam mu nu f = integralOp (hlpKernel (p := p) lam mu nu) f :=
    funext fun y ↦ hlpOp_def p lam mu nu f y
  have hHf_haar : AEStronglyMeasurable (hlpOp p lam mu nu f) (padicHaar p) := by
    rw [h_op]; exact (aestronglyMeasurable_weightedPadicMeasure_iff p β).mp
      (hB.memLp hf_mem).aestronglyMeasurable
  let J : ℝ := ∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-m) ≤ ‖t‖},
    hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1 ∂(padicHaar p)
  have hJ_nn : 0 ≤ J := setIntegral_nonneg (measurableSet_ge_zpow (p := p) (-m))
    fun t _ ↦ hlpKernel_nonneg _ _ _ _ _
  have h_low_lint : ENNReal.ofReal (J ^ r) *
        ∫⁻ y in {y : ℚ_[p] | (p : ℝ) ^ m ≤ ‖y‖},
          ENNReal.ofReal (‖y‖ ^ (-1 - (r / q) * ε)) ∂(padicHaar p) ≤
      eLpNorm (hlpOp p lam mu nu f) (ENNReal.ofReal r) (weightedPadicMeasure p β) ^ r := by
    rw [eLpNorm_weightedPadicMeasure_eq p β (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top hHf_haar, ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr.ne', ENNReal.rpow_one,
      ← lintegral_const_mul _ (continuous_norm.measurable.pow_const _).ennreal_ofReal]
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_mem (measurableSet_ge_zpow (p := p) m),
      ae_restrict_of_ae ((ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf_mem))]
      with y hy hy_int
    have hy0 : 0 < ‖y‖ := (zpow_pos prime_pos m).trans_le hy
    have hpt := hlpOp_testFn2Ext_lower_ge_zpow hcond m hy hy_int
    have hrhs_nn : 0 ≤ J * ‖y‖ ^ (-(β + 1) / r - ε / q) :=
      mul_nonneg hJ_nn (Real.rpow_nonneg hy0.le _)
    have hrpow := ENNReal.rpow_le_rpow (by
      rw [← ofReal_norm, Real.norm_of_nonneg (hrhs_nn.trans hpt)]
      exact ENNReal.ofReal_le_ofReal hpt :
        ENNReal.ofReal (J * ‖y‖ ^ (-(β + 1) / r - ε / q)) ≤ ‖hlpOp p lam mu nu f y‖ₑ) hr.le
    have hpow : (J * ‖y‖ ^ (-(β + 1) / r - ε / q)) ^ r =
        J ^ r * ‖y‖ ^ (-((r / q) * ε + 1) - β) := by
      rw [Real.mul_rpow hJ_nn (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le]
      congr 2; field_simp [hq.ne', hr.ne']; ring
    rw [ENNReal.ofReal_rpow_of_nonneg hrhs_nn hr.le, hpow] at hrpow
    have h_id : ENNReal.ofReal (‖y‖ ^ β) *
          ENNReal.ofReal (J ^ r * ‖y‖ ^ (-((r / q) * ε + 1) - β)) =
        ENNReal.ofReal (J ^ r * ‖y‖ ^ (-1 - (r / q) * ε)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le β)]
      congr 1; calc ‖y‖ ^ β * (J ^ r * ‖y‖ ^ (-((r / q) * ε + 1) - β))
          = J ^ r * (‖y‖ ^ β * ‖y‖ ^ (-((r / q) * ε + 1) - β)) := by ring
        _ = J ^ r * ‖y‖ ^ (-1 - (r / q) * ε) := by rw [← Real.rpow_add hy0]; ring_nf
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hJ_nn r), ← h_id]; exact mul_le_mul_right hrpow _
  rw [lintegral_norm_rpow_ge (by linarith [mul_pos (div_pos hr hq) hε]) m,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hJ_nn r)] at h_low_lint
  set M := hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β
  have hM_nn : 0 ≤ M := hlpOpNorm_nonneg p lam mu nu _ _ _ _
  have hden1 : 0 < 1 - (p : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (neg_neg_of_pos hε))
  have hden2 : 0 < 1 - (p : ℝ) ^ (-(r / q) * ε) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos
      (div_pos hr hq)) hε))
  have hfac1_nn : 0 ≤ ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q) :=
    Real.rpow_nonneg (div_nonneg one_sub_prime_inv_pos'.le hden1.le) _
  have h_rhs_pow : eLpNorm (hlpOp p lam mu nu f) (ENNReal.ofReal r) (weightedPadicMeasure p β) ^ r ≤
      ENNReal.ofReal ((M * ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q)) ^ r) := by
    have hf_norm : eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) =
        ENNReal.ofReal (((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q)) :=
      eLpNorm_testFn2 hq hε
    have h_bound := eLpNorm_hlpOp_le_hlpOpNorm p hB hf_mem
    rw [hf_norm, ← ENNReal.ofReal_mul hM_nn] at h_bound
    have hrpow := ENNReal.rpow_le_rpow h_bound hr.le
    rwa [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM_nn hfac1_nn) hr.le] at hrpow
  have hlhs_nn : 0 ≤ J ^ r * ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (-1 - (r / q) * ε + 1)) /
      (1 - (p : ℝ) ^ (-1 - (r / q) * ε + 1))) := by
    refine mul_nonneg (Real.rpow_nonneg hJ_nn r) (div_nonneg
      (mul_nonneg one_sub_prime_inv_pos'.le (Real.rpow_nonneg prime_pos.le _)) ?_)
    rw [show (-1 - (r / q) * ε + 1 : ℝ) = -(r / q) * ε by ring]; exact hden2.le
  have hr_root := Real.rpow_le_rpow hlhs_nn ((ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (mul_nonneg hM_nn hfac1_nn) r)).mp (h_low_lint.trans h_rhs_pow))
    (one_div_nonneg.mpr hr.le)
  have hrhs_simp : ((M * ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q)) ^ r) ^ (1 / r) =
      M * ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q) := by
    rw [← Real.rpow_mul (mul_nonneg hM_nn hfac1_nn), mul_one_div_cancel hr.ne', Real.rpow_one]
  have hlhs_simp : (J ^ r * ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (-1 - (r / q) * ε + 1)) /
      (1 - (p : ℝ) ^ (-1 - (r / q) * ε + 1)))) ^ (1 / r) =
      ((p : ℝ) ^ m) ^ (-ε / q) *
        ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(r / q) * ε))) ^ (1 / r) * J := by
    have hp_eq : (p : ℝ) ^ ((m : ℝ) * (-1 - (r / q) * ε + 1)) = ((p : ℝ) ^ m) ^ (-(r / q) * ε) := by
      rw [← Real.rpow_intCast (p : ℝ) m, ← Real.rpow_mul prime_pos.le]; congr 2; ring
    rw [hp_eq, show (-1 - (r / q) * ε + 1 : ℝ) = -(r / q) * ε by ring,
      show (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ m) ^ (-(r / q) * ε) / (1 - (p : ℝ) ^ (-(r / q) * ε)) =
        ((p : ℝ) ^ m) ^ (-(r / q) * ε) * ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(r / q) * ε)))
        by ring,
      Real.mul_rpow (Real.rpow_nonneg hJ_nn r) (mul_nonneg (Real.rpow_nonneg
          (zpow_pos prime_pos m).le _) (div_nonneg one_sub_prime_inv_pos'.le hden2.le)),
      Real.mul_rpow (Real.rpow_nonneg (zpow_pos prime_pos m).le _)
        (div_nonneg one_sub_prime_inv_pos'.le hden2.le),
      ← Real.rpow_mul hJ_nn, ← Real.rpow_mul (zpow_pos prime_pos m).le,
      mul_one_div_cancel hr.ne', Real.rpow_one,
      show -(r / q) * ε * (1 / r) = -ε / q by field_simp [hr.ne', hq.ne']]
    ring
  rwa [hlhs_simp, hrhs_simp] at hr_root

private lemma hlpOpNorm_same_exp_lower {lam mu nu q α β : ℝ} (hq : 1 < q)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β) :
    hlpKernelConst p (mu - (α + 1) / q) lam ≤
      hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcond : hlpParamCond lam mu nu q q α β := (hlp_bounded_iff p hq.le le_rfl).mp hB
  obtain ⟨_, halpha_gt, halpha_lt⟩ := (hlpParamCond_iff_alpha hq0 hq0).mp hcond
  set M := hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β
  have hM_nn : 0 ≤ M := hlpOpNorm_nonneg p lam mu nu _ _ _ _
  let ε : ℕ → ℝ := fun N ↦ (p : ℝ) ^ (-(N : ℤ))
  let a : ℕ → ℝ := fun N ↦ ((p : ℝ) ^ (N : ℤ)) ^ (-ε N / q)
  let fN : ℕ → ℚ_[p] → ℝ≥0∞ := fun N ↦
    ({t : ℚ_[p] | (p : ℝ) ^ (-(N : ℤ)) ≤ ‖t‖}).indicator
      (fun t ↦ ENNReal.ofReal (hlpKernel (p := p) lam (mu - (α + 1) / q - ε N / q) 0 t 1))
  have hfN_meas : ∀ N : ℕ, Measurable (fN N) := fun N ↦
    (measurable_hlpKernel_left lam _ 0 1).ennreal_ofReal.indicator
      (measurableSet_ge_zpow (p := p) (-(N : ℤ)))
  have h_le_master : ∀ N : ℕ, a N * (∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-(N : ℤ)) ≤ ‖t‖},
      hlpKernel (p := p) lam (mu - (α + 1) / q - ε N / q) 0 t 1 ∂(padicHaar p)) ≤ M := by
    intro N; have hεN : 0 < ε N := zpow_pos prime_pos _
    have hm := hlpOpNorm_testFn2Ext_lower_master hq0 hq0 hcond hB hεN (N : ℤ)
    rw [div_self hq0.ne', neg_one_mul] at hm
    have hfac_pos : 0 < ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε N))) ^ (1 / q) :=
      Real.rpow_pos_of_pos (div_pos one_sub_prime_inv_pos'
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (neg_neg_of_pos hεN)))) _
    rw [mul_assoc, mul_comm (((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε N))) ^ (1 / q)),
      ← mul_assoc] at hm
    exact le_of_mul_le_mul_right hm hfac_pos
  have h_int_eq : ∀ N : ℕ, ∫⁻ t, fN N t ∂(padicHaar p) =
      ENNReal.ofReal (∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-(N : ℤ)) ≤ ‖t‖},
        hlpKernel (p := p) lam (mu - (α + 1) / q - ε N / q) 0 t 1 ∂(padicHaar p)) := by
    intro N; have hεN : 0 < ε N := zpow_pos prime_pos _
    have hlt : mu + 1 - lam < (α + 1) / q := (lt_div_iff₀ hq0).mpr (by linarith)
    have h_int := integrableOn_hlpKernel_ge_zpow (p := p) (lam := lam)
      (a := mu - (α + 1) / q - ε N / q) (by linarith [div_pos hεN hq0]) (N : ℤ)
    rw [lintegral_indicator (measurableSet_ge_zpow (p := p) (-(N : ℤ))),
      ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun _ ↦ hlpKernel_nonneg _ _ _ _ _)]
  have h_lim_fN : ∀ᵐ t ∂(padicHaar p), liminf (fun N ↦ fN N t) atTop =
      ENNReal.ofReal (hlpKernel (p := p) lam (mu - (α + 1) / q) 0 t 1) := by
    filter_upwards [ae_ne_zero_padicHaar p] with t ht
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    have hε_tend : Tendsto ε atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (prime_pos (p := p)).le)
        (inv_lt_one_of_one_lt₀ (prime_one_lt (p := p)))).congr'
        (.of_forall fun N ↦ by simp [ε, zpow_neg, zpow_natCast, inv_pow])
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hε_tend) ‖t‖ ht_pos
    have hkern_tend : Tendsto (fun N ↦
        ENNReal.ofReal (hlpKernel (p := p) lam (mu - (α + 1) / q - ε N / q) 0 t 1)) atTop
        (𝓝 (ENNReal.ofReal (hlpKernel (p := p) lam (mu - (α + 1) / q) 0 t 1))) := by
      rw [hlpKernel_of_ne_zero ht one_ne_zero, norm_one, Real.one_rpow, mul_one]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hexp_tend : Tendsto (fun N : ℕ ↦ mu - (α + 1) / q - ε N / q) atTop
          (𝓝 (mu - (α + 1) / q)) := by simpa using tendsto_const_nhds.sub (hε_tend.div_const q)
      refine ((tendsto_const_nhds.rpow hexp_tend (Or.inl ht_pos.ne')).div_const
        ((max ‖t‖ (1 : ℝ)) ^ lam)).congr' (.of_forall fun N ↦ ?_)
      dsimp only; rw [hlpKernel_of_ne_zero ht one_ne_zero, norm_one, Real.one_rpow, mul_one]
    refine (hkern_tend.congr' ?_).liminf_eq
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hdist := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_pos prime_pos _)] at hdist
    simp only [fN, Set.indicator_of_mem (show t ∈ {t : ℚ_[p] | (p : ℝ) ^ (-(N : ℤ)) ≤ ‖t‖}
      from hdist.le)]
  have ha1 : -1 < mu - (α + 1) / q := by linarith [(div_lt_iff₀ hq0).mpr (by linarith :
    α + 1 < (mu + 1) * q)]
  have hl1 : 0 < lam - (mu - (α + 1) / q) - 1 := by linarith [(lt_div_iff₀ hq0).mpr (by linarith :
    (mu + 1 - lam) * q < α + 1)]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have ha_tend : Tendsto a atTop (𝓝 1) := tendsto_zpow_pow_neg_eps q
  have hdiv_tend : Tendsto (fun N ↦ M / a N) atTop (𝓝 M) := by
    convert (tendsto_const_nhds (x := M)).div ha_tend one_ne_zero using 1; rw [div_one]
  have hev_le : ∀ᶠ N in atTop, ∫⁻ t, fN N t ∂(padicHaar p) ≤ ENNReal.ofReal (M + δ) := by
    filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hdiv_tend) δ hδ)] with N hN
    have hN_lt : M / a N < M + δ := by linarith [(abs_lt.mp hN).2]
    rw [h_int_eq]; exact ENNReal.ofReal_le_ofReal
      (((le_div_iff₀' (Real.rpow_pos_of_pos (zpow_pos prime_pos N) _)).mpr
        (h_le_master N)).trans hN_lt.le)
  have h_fatou : ENNReal.ofReal (hlpKernelConst p (mu - (α + 1) / q) lam) ≤
      liminf (fun N ↦ ∫⁻ t, fN N t ∂(padicHaar p)) atTop := by
    rw [show ENNReal.ofReal (hlpKernelConst p (mu - (α + 1) / q) lam) =
      ∫⁻ t, ENNReal.ofReal (hlpKernel (p := p) lam (mu - (α + 1) / q) 0 t 1) ∂(padicHaar p) by
      simpa using (lintegral_hlpKernel_left (p := p) ha1 hl1 one_ne_zero).symm,
      lintegral_congr_ae (EventuallyEq.symm h_lim_fN)]
    exact lintegral_liminf_le hfN_meas
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hM_nn hδ.le)).mp
    (h_fatou.trans (Filter.liminf_le_of_frequently_le' hev_le.frequently))

/-- Exact operator norm formula for $H_{\lambda, \mu, \nu} \colon L^q_\alpha \to L^q_\beta$ when
$1 \le q < \infty$: $\|H_{\lambda, \mu, \nu}\|_{L^q_\alpha \to L^q_\beta} =
C_p(\mu - (\alpha + 1)/q, \lambda)$. -/
theorem hlpOpNorm_same_exp_eq {lam mu nu q α β : ℝ} (hq : 1 ≤ q)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β) :
    hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β =
      hlpKernelConst p (mu - (α + 1) / q) lam := by
  rcases hq.eq_or_lt with rfl | hq_lt
  · obtain ⟨hlam, h1, h2⟩ := (hlp_bounded_same_exp_iff (p := p) le_rfl).mp hB
    have hB_haar := (isHlpBounded_iff_isIntegralOpBounded_haar (p := p) one_pos one_pos).mp
      (by simpa only [ENNReal.ofReal_one] using hB)
    have hnorm := hlpOpNorm_eq_integralOpNorm_haar (p := p) (lam := lam) (mu := mu) (nu := nu)
      (q := 1) (r := 1) (α := α) (β := β) one_pos one_pos
    simp only [ENNReal.ofReal_one, div_one] at hnorm hB_haar
    rw [ENNReal.ofReal_one, hnorm, integralOpNorm_L1_self_eq
      (aestronglyMeasurable_hlpKernel lam (mu - α) (nu + β) _ _)
      (hlpKernel_nonneg lam (mu - α) (nu + β)) hB_haar]
    have hb : -1 < nu + β := by linarith
    have hl : 0 < lam - (nu + β) - 1 := by linarith
    have hg_ae : (fun x ↦ ∫ y, hlpKernel (p := p) lam (mu - α) (nu + β) x y ∂(padicHaar p)) =ᵐ[
        padicHaar p] fun _ ↦ hlpKernelConst p (nu + β) lam := by
      filter_upwards [ae_ne_zero_padicHaar p] with x hx
      rw [integral_hlpKernel_right_general hb hl hx, show (mu - α) + (nu + β) + 1 - lam = 0 by
        linarith, Real.rpow_zero, mul_one]
    have hc_nn : 0 ≤ hlpKernelConst p (nu + β) lam := (hlpKernelConst_pos hb hl).le
    rw [eLpNorm_congr_ae hg_ae, eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const (hlpKernelConst p (nu + β) lam) (padicHaar_ne_zero p), ← ofReal_norm,
      Real.norm_of_nonneg hc_nn, ENNReal.toReal_ofReal hc_nn, div_one,
      show nu + β = lam - (mu - (α + 1)) - 2 by linarith, hlpKernelConst_symm]
  · exact le_antisymm (hlpOpNorm_same_exp_upper hq_lt hB) (hlpOpNorm_same_exp_lower hq_lt hB)

/-- Explicit expanded operator norm formula for
$H_{\lambda, \mu, \nu} \colon L^q_\alpha \to L^q_\beta$ when $1 \le q < \infty$. -/
theorem hlpOpNorm_same_exp_eq_explicit {lam mu nu q α β : ℝ} (hq : 1 ≤ q)
    (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β) :
    hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal q) α β =
      (1 - (p : ℝ)⁻¹) * (1 + 1 / ((p : ℝ) ^ (mu + 1 - (α + 1) / q) - 1) +
        1 / ((p : ℝ) ^ (nu + (β + 1) / q) - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hlam, _, _⟩ := (hlp_bounded_same_exp_iff (p := p) hq).mp hB
  rw [hlpOpNorm_same_exp_eq hq hB, hlpKernelConst_def]
  have hdiv : (β - α) / q = (β + 1) / q - (α + 1) / q := by field_simp [hq0.ne']; ring
  rw [show mu - (α + 1) / q + 1 = mu + 1 - (α + 1) / q by ring,
    show lam - (mu - (α + 1) / q) - 1 = nu + (β + 1) / q by linarith]

/-- Specialization of `hlpOpNorm_same_exp_eq` at $q = 1$:
$\|H_{\lambda, \mu, \nu}\|_{L^1_\alpha \to L^1_\beta} = C_p(\mu - \alpha - 1, \lambda)$. -/
theorem hlpOpNorm_L1_same_exp_eq {lam mu nu α β : ℝ} (hB : IsHlpBounded p lam mu nu 1 1 α β) :
    hlpOpNorm p lam mu nu 1 1 α β = hlpKernelConst p (mu - α - 1) lam := by
  have h := hlpOpNorm_same_exp_eq (p := p) le_rfl (by simpa only [ENNReal.ofReal_one] using hB)
  simpa only [ENNReal.ofReal_one, div_one, sub_sub] using h

/-- Boundedness criterion for the special case $\lambda = 1, \mu = \nu = 0, \alpha = \beta$ on
$L^q_\alpha$ ($1 \le q < \infty$). -/
theorem hlpOpNorm_fu_special_case_iff {q α : ℝ} (hq : 1 ≤ q) :
    IsHlpBounded p 1 0 0 (ENNReal.ofReal q) (ENNReal.ofReal q) α α ↔ 0 < α + 1 ∧ α + 1 < q := by
  rw [hlp_bounded_same_exp_iff_alpha (p := p) hq]; norm_num

/-- Sharp norm formula for the special case $\lambda = 1, \mu = \nu = 0, \alpha = \beta$ on
$L^q_\alpha$ ($1 \le q < \infty$) whenever $0 < \alpha + 1 < q$. -/
theorem hlpOpNorm_fu_special_case {q α : ℝ} (hq : 1 ≤ q) (h0 : 0 < α + 1) (hqα : α + 1 < q) :
    IsHlpBounded p 1 0 0 (ENNReal.ofReal q) (ENNReal.ofReal q) α α ∧
      hlpOpNorm p 1 0 0 (ENNReal.ofReal q) (ENNReal.ofReal q) α α =
        (1 - (p : ℝ)⁻¹) * (1 + 1 / ((p : ℝ) ^ (1 - (α + 1) / q) - 1) +
          1 / ((p : ℝ) ^ ((α + 1) / q) - 1)) := by
  have hB := (hlpOpNorm_fu_special_case_iff (p := p) hq).mpr ⟨h0, hqα⟩
  exact ⟨hB, by simpa using hlpOpNorm_same_exp_eq_explicit (p := p) hq hB⟩

end SharpNormSameExp

/-! ### Unboundedness for All Cases $1 \le r < q \le \infty$ -/

section UnboundedCases

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Unboundedness of $H_{\lambda, \mu, \nu}$ from $L^q_\alpha$ to $L^1_\beta$ whenever
$1 < q < \infty$. -/
theorem hlp_unbounded_L1_of_one_lt {q : ℝ} (hq : 1 < q) (lam mu nu α β : ℝ) :
    ¬ IsHlpBounded p lam mu nu (ENNReal.ofReal q) 1 α β := by
  intro hB
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hB' : IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal 1) α β := by
    simpa only [ENNReal.ofReal_one] using hB
  have hB_haar := (isHlpBounded_iff_isIntegralOpBounded_haar (p := p) hq0 one_pos).mp hB'
  simp only [ENNReal.ofReal_one, div_one] at hB_haar
  have hconj : q.HolderConjugate q.conjExponent := .conjExponent hq
  set q' := q.conjExponent
  have hconj_enn : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := hconj.ennrealOfReal
  obtain ⟨hInt, hMem⟩ := (integralOp_bounded_L1_ofReal_iff (q := q) (q' := ENNReal.ofReal q')
    (aestronglyMeasurable_hlpKernel lam (mu - α / q) (nu + β) _ _)
    (hlpKernel_nonneg lam (mu - α / q) (nu + β))).mp hB_haar
  have : (ae (padicHaar p)).NeBot := ae_neBot.mpr (padicHaar_ne_zero p)
  obtain ⟨x₀, hx₀, hx₀_int⟩ := ((ae_ne_zero_padicHaar p).and hInt).exists
  obtain ⟨hb, hl⟩ := (integrable_hlpKernel_right_general_iff hx₀).mp hx₀_int
  set c := hlpKernelConst p (nu + β) lam
  have hc_pos : 0 < c := hlpKernelConst_pos hb hl
  have hae_pow : ∀ᵐ x ∂(padicHaar p),
      (c⁻¹ * ∫ y, hlpKernel (p := p) lam (mu - α / q) (nu + β) x y ∂(padicHaar p)) =
        ‖x‖ ^ (mu - α / q + (nu + β) + 1 - lam) := by
    filter_upwards [ae_ne_zero_padicHaar p] with x hx
    rw [integral_hlpKernel_right_general hb hl hx, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact not_memLp_of_ae_norm_rpow (ENNReal.ofReal_pos.mpr hconj.symm.pos).ne' ENNReal.ofReal_ne_top
    hae_pow (hMem.const_mul c⁻¹)

/-- Unboundedness of $H_{\lambda, \mu, \nu}$ from $L^\infty$ to $L^r_\beta$ whenever
$1 \le r < \infty$. -/
theorem hlp_unbounded_Linf_left {r : ℝ} (hr : 1 ≤ r) (lam mu nu α β : ℝ) :
    ¬ IsHlpBounded p lam mu nu ∞ (ENNReal.ofReal r) α β := by
  intro hB
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hf : MemLp (fun _ : ℚ_[p] ↦ (1 : ℝ)) ∞ (weightedPadicMeasure p α) :=
    (memLp_top_weightedPadicMeasure_iff p α).mpr (memLp_top_const (1 : ℝ))
  have hInt : ∀ᵐ y ∂(padicHaar p), Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y)
      (padicHaar p) := by
    simpa only [mul_one] using (ae_weightedPadicMeasure_iff p β).mp (hB.ae_integrable hf)
  have : (ae (padicHaar p)).NeBot := ae_neBot.mpr (padicHaar_ne_zero p)
  obtain ⟨y₀, hy₀, hy₀_int⟩ := ((ae_ne_zero_padicHaar p).and hInt).exists
  obtain ⟨hmu, hl⟩ := (integrable_hlpKernel_left_general_iff hy₀).mp hy₀_int
  set c := hlpKernelConst p mu lam; have hc_pos : 0 < c := hlpKernelConst_pos hmu hl
  have hae_pow : ∀ᵐ y ∂(padicHaar p),
      c⁻¹ * mulWeight (p := p) (β / r) (hlpOp p lam mu nu fun _ ↦ 1) y =
        ‖y‖ ^ (β / r + (mu + nu + 1 - lam)) := by
    filter_upwards [ae_ne_zero_padicHaar p] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hop : hlpOp p lam mu nu (fun _ ↦ 1) y = c * ‖y‖ ^ (mu + nu + 1 - lam) := by
      simpa only [hlpOp_eq_integral, mul_one] using integral_hlpKernel_left_general hmu hl hy
    calc c⁻¹ * mulWeight (p := p) (β / r) (hlpOp p lam mu nu fun _ ↦ 1) y
        = (c⁻¹ * c) * (‖y‖ ^ (β / r) * ‖y‖ ^ (mu + nu + 1 - lam)) := by
            dsimp only [mulWeight]; rw [hop]; ring
      _ = ‖y‖ ^ (β / r + (mu + nu + 1 - lam)) := by
            rw [inv_mul_cancel₀ hc_pos.ne', one_mul, ← Real.rpow_add hy0]
  exact not_memLp_of_ae_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    hae_pow (((memLp_mulWeight_iff hr0 _).mpr (hB.memLp hf)).const_mul c⁻¹)

/-- Unboundedness of $H_{\lambda, \mu, \nu}$ from $L^\infty$ to $L^1_\beta$. -/
theorem hlp_unbounded_Linf_to_L1 (lam mu nu α β : ℝ) : ¬ IsHlpBounded p lam mu nu ∞ 1 α β := by
  simpa only [ENNReal.ofReal_one] using hlp_unbounded_Linf_left (p := p) le_rfl lam mu nu α β

/-- Unboundedness of $H_{\lambda, \mu, \nu}$ from $L^q_\alpha$ to $L^r_\beta$ whenever
$1 < r < q < \infty$. -/
theorem hlp_unbounded_of_lt_finite {q r : ℝ} (hr : 1 < r) (hrq : r < q) (lam mu nu α β : ℝ) :
    ¬ IsHlpBounded p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β := by
  intro hB
  have hr0 : 0 < r := zero_lt_one.trans hr; have hq0 : 0 < q := hr0.trans hrq
  have hcond := hlp_bounded_necessity p (hr.le.trans hrq.le) hr.le hB
  obtain ⟨_, halpha_gt, _⟩ := (hlpParamCond_iff_alpha hq0 hr0).mp hcond
  have hlt_a : mu + 1 - lam < (α + 1) / q := (lt_div_iff₀ hq0).mpr (by linarith)
  set M := hlpOpNorm p lam mu nu (ENNReal.ofReal q) (ENNReal.ofReal r) α β
  let S₀ : Set ℚ_[p] := {t : ℚ_[p] | (1 : ℝ) ≤ ‖t‖}
  let c₀ : ℝ := ∫ t in S₀, hlpKernel (p := p) lam (mu - (α + 1) / q - 1 / q) 0 t 1 ∂(padicHaar p)
  have h_int1 : IntegrableOn (fun t : ℚ_[p] ↦
      hlpKernel (p := p) lam (mu - (α + 1) / q - 1 / q) 0 t 1) S₀ (padicHaar p) := by
    simpa only [S₀, neg_zero, zpow_zero] using
      integrableOn_hlpKernel_ge_zpow (p := p) (by linarith [one_div_pos.mpr hq0]) 0
  have hc₀_pos : 0 < c₀ := by
    have h_sph : ∫ t in padicSphere p 0,
        hlpKernel (p := p) lam (mu - (α + 1) / q - 1 / q) 0 t 1 ∂(padicHaar p) = 1 - (p : ℝ)⁻¹ := by
      have hcongr : Set.EqOn
          (fun t : ℚ_[p] ↦ hlpKernel (p := p) lam (mu - (α + 1) / q - 1 / q) 0 t 1)
          (fun _ ↦ 1) (padicSphere p 0) := fun t ht ↦ by
        have ht1 : ‖t‖ = 1 := by simpa using mem_padicSphere_iff.mp ht
        dsimp only; rw [hlpKernel_of_ne_zero (ne_zero_of_mem_padicSphere ht) one_ne_zero, ht1,
          norm_one, max_self, Real.one_rpow, Real.one_rpow, Real.one_rpow, mul_one, div_one]
      rw [setIntegral_congr_fun (measurableSet_padicSphere 0) hcongr, setIntegral_const,
        padicHaar_real_padicSphere, zpow_zero, mul_one, smul_eq_mul, mul_one]
    have hle := setIntegral_mono_set h_int1 (.of_forall fun _ ↦ hlpKernel_nonneg _ _ _ _ _)
      (ae_of_all _ fun t ht ↦ by
        change (1 : ℝ) ≤ ‖t‖
        rw [mem_padicSphere_iff.mp ht, zpow_zero])
    rw [h_sph] at hle; exact one_sub_prime_inv_pos'.trans_le hle
  have hc₀_le : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c₀ ≤ ∫ t in {t : ℚ_[p] | (p : ℝ) ^ (-(0 : ℤ)) ≤ ‖t‖},
        hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1 ∂(padicHaar p) := by
    intro ε hε hε1
    have h_int : IntegrableOn (fun t : ℚ_[p] ↦
        hlpKernel (p := p) lam (mu - (α + 1) / q - ε / q) 0 t 1) S₀ (padicHaar p) := by
      simpa only [S₀, neg_zero, zpow_zero] using
        integrableOn_hlpKernel_ge_zpow (p := p) (by linarith [div_pos hε hq0]) 0
    rw [show {t : ℚ_[p] | (p : ℝ) ^ (-(0 : ℤ)) ≤ ‖t‖} = S₀ by simp [S₀]]
    refine setIntegral_mono_on h_int1 h_int (by simpa [S₀] using measurableSet_ge_zpow (p := p) 0)
      fun t ht ↦ ?_
    have ht1 : (1 : ℝ) ≤ ‖t‖ := ht; have ht0 : t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ht1)
    rw [hlpKernel_of_ne_zero ht0 one_ne_zero, hlpKernel_of_ne_zero ht0 one_ne_zero, norm_one,
      Real.one_rpow, mul_one, mul_one]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1
      (by linarith [div_le_div_of_nonneg_right hε1 hq0.le]))
      (Real.rpow_nonneg (lt_sup_iff.mpr (Or.inl (zero_lt_one.trans_le ht1))).le lam)
  let F : ℝ → ℝ := fun ε ↦ (1 - (p : ℝ)⁻¹) ^ (1 / r - 1 / q) *
    ((1 - (p : ℝ) ^ (-ε)) ^ (1 / q) / (1 - (p : ℝ) ^ (-(r / q) * ε)) ^ (1 / r)) * c₀
  have hF_le : ∀ᶠ ε in 𝓝[>] 0, F ε ≤ M := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    have hm := hlpOpNorm_testFn2Ext_lower_master hq0 hr0 hcond hB hε.1 0
    have hc1 : 0 < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos'
    have hden1 : 0 < 1 - (p : ℝ) ^ (-ε) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (neg_neg_of_pos hε.1))
    have hden2 : 0 < 1 - (p : ℝ) ^ (-(r / q) * ε) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos
        (div_pos hr0 hq0)) hε.1))
    set A1 : ℝ := (1 - (p : ℝ) ^ (-ε)) ^ (1 / q)
    set A2 : ℝ := (1 - (p : ℝ) ^ (-(r / q) * ε)) ^ (1 / r)
    set Bq : ℝ := (1 - (p : ℝ)⁻¹) ^ (1 / q)
    have hA1_pos : 0 < A1 := Real.rpow_pos_of_pos hden1 _
    have hBq_pos : 0 < Bq := Real.rpow_pos_of_pos hc1 _
    rw [zpow_zero, Real.one_rpow, one_mul, Real.div_rpow hc1.le hden2.le,
      Real.div_rpow hc1.le hden1.le] at hm
    have hm_clear := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hc₀_le ε hε.1 hε.2)
      (div_nonneg (Real.rpow_nonneg hc1.le _) (Real.rpow_pos_of_pos hden2 _).le)).trans hm)
      (div_pos hA1_pos hBq_pos).le
    have hlhs_F : (1 - (p : ℝ)⁻¹) ^ (1 / r) / A2 * c₀ * (A1 / Bq) = F ε := by
      dsimp only [F]; rw [← (Real.rpow_sub hc1 (1 / r) (1 / q)).symm]; ring
    have hrhs_M : M * (Bq / A1) * (A1 / Bq) = M := by field_simp [hA1_pos.ne', hBq_pos.ne']
    linarith
  have hF_tend : Tendsto F (𝓝[>] 0) atTop := by
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos prime_one_lt
    have h1 : Tendsto (fun ε : ℝ ↦ (1 - (p : ℝ) ^ (-ε)) / ε) (𝓝[>] 0)
        (𝓝 (Real.log (p : ℝ))) := by
      simpa only [one_mul, neg_mul] using tendsto_one_sub_prime_pow_div (p := p) (k := 1)
    have h2 : Tendsto (fun ε : ℝ ↦ (1 - (p : ℝ) ^ (-(r / q) * ε)) / ε) (𝓝[>] 0)
        (𝓝 (r / q * Real.log (p : ℝ))) := by
      simpa only [neg_mul] using tendsto_one_sub_prime_pow_div (p := p) (k := r / q)
    have hratio : Tendsto (fun ε : ℝ ↦ ((1 - (p : ℝ) ^ (-ε)) / ε) ^ (1 / q) /
        ((1 - (p : ℝ) ^ (-(r / q) * ε)) / ε) ^ (1 / r)) (𝓝[>] 0)
        (𝓝 (Real.log (p : ℝ) ^ (1 / q) / (r / q * Real.log (p : ℝ)) ^ (1 / r))) :=
      (h1.rpow_const (Or.inl hlog_pos.ne')).div
        (h2.rpow_const (Or.inl (mul_pos (div_pos hr0 hq0) hlog_pos).ne'))
        (Real.rpow_pos_of_pos (mul_pos (div_pos hr0 hq0) hlog_pos) _).ne'
    have h_prod_tend : Tendsto (fun ε : ℝ ↦ (1 - (p : ℝ) ^ (-ε)) ^ (1 / q) /
        (1 - (p : ℝ) ^ (-(r / q) * ε)) ^ (1 / r)) (𝓝[>] 0) atTop := by
      refine (hratio.pos_mul_atTop (div_pos (Real.rpow_pos_of_pos hlog_pos _)
          (Real.rpow_pos_of_pos (mul_pos (div_pos hr0 hq0) hlog_pos) _))
        (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr (one_div_lt_one_div_of_lt hr0 hrq)))).congr'
        ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hden1 : 0 < 1 - (p : ℝ) ^ (-ε) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (neg_neg_of_pos hε))
      have hden2 : 0 < 1 - (p : ℝ) ^ (-(r / q) * ε) := sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos
          (div_pos hr0 hq0)) hε))
      rw [Real.div_rpow hden1.le hε.le (1 / q), Real.div_rpow hden2.le hε.le (1 / r),
        Real.rpow_sub hε]
      have hεq0 : ε ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
      have hεr0 : ε ^ (1 / r) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
      field_simp
    refine (h_prod_tend.atTop_mul_pos (mul_pos (Real.rpow_pos_of_pos one_sub_prime_inv_pos' _)
      hc₀_pos) tendsto_const_nhds).congr' (.of_forall fun ε ↦ by dsimp only [F]; ring)
  obtain ⟨ε, hε_le, hε_gt⟩ := (hF_le.and (tendsto_atTop.mp hF_tend (M + 1))).exists; linarith

/-- Unified unboundedness of $H_{\lambda, \mu, \nu}$ from $L^q_\alpha$ to $L^r_\beta$ for all
exponents $1 \le r < q \le \infty$. -/
theorem hlp_unbounded_of_lt {q r : ℝ≥0∞} (hr : 1 ≤ r) (hrq : r < q) (lam mu nu α β : ℝ) :
    ¬ IsHlpBounded p lam mu nu q r α β := by
  have hr_ne_top : r ≠ ∞ := hrq.ne_top
  have hr_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_ne_top hr
  rw [(ENNReal.ofReal_toReal hr_ne_top).symm]
  rcases eq_or_ne q ∞ with rfl | hq_ne_top
  · exact hlp_unbounded_Linf_left hr_real lam mu nu α β
  · have hrq_real : r.toReal < q.toReal := ENNReal.toReal_strict_mono hq_ne_top hrq
    rw [(ENNReal.ofReal_toReal hq_ne_top).symm]
    rcases hr_real.eq_or_lt with h1 | hr_gt
    · rw [← h1, ENNReal.ofReal_one]; exact hlp_unbounded_L1_of_one_lt (by linarith) lam mu nu α β
    · exact hlp_unbounded_of_lt_finite hr_gt hrq_real lam mu nu α β

end UnboundedCases

/-! ### Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma eLpNorm_hlpOp_unitBall_pos (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] {lam mu nu α β : ℝ} {q r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hB : IsHlpBounded p lam mu nu q r α β)
    (hf : MemLp ((padicBall p 0 \ {0}).indicator (fun _ : ℚ_[p] ↦ (1 : ℝ))) q
      (weightedPadicMeasure p α)) :
    0 < eLpNorm (hlpOp p lam mu nu ((padicBall p 0 \ {0}).indicator (fun _ : ℚ_[p] ↦ (1 : ℝ))))
      r (weightedPadicMeasure p β) := by
  let f : ℚ_[p] → ℝ := (padicBall p 0 \ {0}).indicator (fun _ ↦ (1 : ℝ))
  have hc_pos : 0 < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos'
  have h_ae_low : ∀ᵐ y ∂(weightedPadicMeasure p β),
      y ∈ padicSphere p 0 → 1 - (p : ℝ)⁻¹ ≤ hlpOp p lam mu nu f y := by
    filter_upwards [hB.ae_integrable hf] with y hy_int hy_sph
    have hy0 : y ≠ 0 := ne_zero_of_mem_padicSphere hy_sph
    have hy1 : ‖y‖ = 1 := by simpa using mem_padicSphere_iff.mp hy_sph
    have h_sph : ∫ x in padicSphere p 0, hlpKernel (p := p) lam mu nu x y * f x ∂(padicHaar p) =
        1 - (p : ℝ)⁻¹ := by
      have hcongr : Set.EqOn (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (fun _ ↦ 1)
          (padicSphere p 0) := fun x hx ↦ by
        have hx0 : x ≠ 0 := ne_zero_of_mem_padicSphere hx
        have hx1 : ‖x‖ = 1 := by simpa using mem_padicSphere_iff.mp hx
        have hxb : x ∈ padicBall p 0 \ {0} := ⟨padicSphere_subset_padicBall 0 hx, hx0⟩
        dsimp only [f]; rw [hlpKernel_of_ne_zero hx0 hy0, hx1, hy1, max_self, Real.one_rpow,
          Real.one_rpow, Real.one_rpow, mul_one, div_one, Set.indicator_of_mem hxb, mul_one]
      rw [setIntegral_congr_fun (measurableSet_padicSphere 0) hcongr, setIntegral_const,
        padicHaar_real_padicSphere, zpow_zero, mul_one, smul_eq_mul, mul_one]
    rw [← h_sph, hlpOp_eq_integral]
    exact setIntegral_le_integral hy_int (.of_forall fun x ↦ mul_nonneg (hlpKernel_nonneg _ _ _ _ _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))
  have h_sph_pos : 0 < weightedPadicMeasure p β (padicSphere p 0) := by
    rw [weightedPadicMeasure_apply p β (measurableSet_padicSphere (p := p) 0),
      setLIntegral_congr_fun (measurableSet_padicSphere (p := p) 0) (fun x hx ↦ by
        rw [mem_padicSphere_iff.mp hx, zpow_zero, Real.one_rpow, ENNReal.ofReal_one]),
      setLIntegral_const, one_mul]
    exact padicHaar_padicSphere_pos 0
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
  have hae0 : ∀ᵐ y ∂(weightedPadicMeasure p β), hlpOp p lam mu nu f y = 0 := by
    filter_upwards [(eLpNorm_eq_zero_iff hr0).mp h0] with y hy; simpa only [Pi.zero_apply] using hy
  exact h_sph_pos.ne' (measure_mono_null (fun y hy ↦ by
    rintro ⟨hlow, hzero⟩; have := hlow hy; linarith) (ae_iff.mp (h_ae_low.and hae0)))

private lemma witness_unitBall_ofReal (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] {lam mu nu α β q : ℝ} {r : ℝ≥0∞} (hq : 0 < q) (hα : -1 < α)
    (hr0 : r ≠ 0) (hB : IsHlpBounded p lam mu nu (ENNReal.ofReal q) r α β) :
    ∃ f : ℚ_[p] → ℝ, f = (padicBall p 0 \ {0}).indicator (fun _ ↦ 1) ∧
      MemLp f (ENNReal.ofReal q) (weightedPadicMeasure p α) ∧
      eLpNorm f (ENNReal.ofReal q) (weightedPadicMeasure p α) ≠ 0 ∧
      0 < eLpNorm (hlpOp p lam mu nu f) r (weightedPadicMeasure p β) := by
  have h1 : (padicBall p 0 \ {0}).indicator (fun _ : ℚ_[p] ↦ (1 : ℝ)) =
      (padicBall p 0 \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ (0 : ℝ)) := by
    ext x; simp [Real.rpow_zero]
  have hf_mem : MemLp ((padicBall p 0 \ {0}).indicator (fun _ : ℚ_[p] ↦ (1 : ℝ)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
    rw [h1, memLp_indicator_padicBall_norm_rpow_iff (p := p) hq 0]; linarith
  have hf_ne : eLpNorm ((padicBall p 0 \ {0}).indicator (fun _ : ℚ_[p] ↦ (1 : ℝ)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) ≠ 0 := by
    rw [h1, eLpNorm_indicator_padicBall_norm_rpow (p := p) hq (by linarith) 0]
    have hden := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (prime_one_lt (p := p))
      (by linarith : -(α + q * 0 + 1) < 0))
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos (mul_pos one_sub_prime_inv_pos'
      (Real.rpow_pos_of_pos prime_pos _)) hden) _)).ne'
  exact ⟨_, rfl, hf_mem, hf_ne, eLpNorm_hlpOp_unitBall_pos p hr0 hB hf_mem⟩

/-- Concrete intended-domain witness for $L^2_0 \to L^4_1$ boundedness on $\mathbb{Q}_2$
($\lambda = 1, \mu = 0, \nu = 0$). -/
theorem witness_th1_p2 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    IsHlpBounded 2 1 0 0 (ENNReal.ofReal 2) (ENNReal.ofReal 4) 0 1 ∧
      ∃ f : ℚ_[2] → ℝ, f = (padicBall 2 0 \ {0}).indicator (fun _ ↦ 1) ∧
        MemLp f (ENNReal.ofReal 2) (weightedPadicMeasure 2 0) ∧
        eLpNorm f (ENNReal.ofReal 2) (weightedPadicMeasure 2 0) ≠ 0 ∧
        0 < eLpNorm (hlpOp 2 1 0 0 f) (ENNReal.ofReal 4) (weightedPadicMeasure 2 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hB : IsHlpBounded 2 1 0 0 (ENNReal.ofReal 2) (ENNReal.ofReal 4) 0 1 := by
    rw [hlp_bounded_iff 2 (by norm_num) (by norm_num), hlpParamCond_def]; norm_num
  exact ⟨hB, witness_unitBall_ofReal 2 (by norm_num) (by norm_num)
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB⟩

/-- Concrete intended-domain witness for $L^1_{1/2} \to L^\infty$ boundedness on $\mathbb{Q}_3$
($\lambda = 1, \mu = 1, \nu = 1/2$). -/
theorem witness_th2_p3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    IsHlpBounded 3 1 1 (1 / 2) 1 ∞ (1 / 2) 0 ∧
      ∃ f : ℚ_[3] → ℝ, f = (padicBall 3 0 \ {0}).indicator (fun _ ↦ 1) ∧
        MemLp f 1 (weightedPadicMeasure 3 (1 / 2)) ∧
        eLpNorm f 1 (weightedPadicMeasure 3 (1 / 2)) ≠ 0 ∧
        0 < eLpNorm (hlpOp 3 1 1 (1 / 2) f) ∞ (weightedPadicMeasure 3 0) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]; have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  have hB : IsHlpBounded 3 1 1 (1 / 2) 1 ∞ (1 / 2) 0 := by rw [hlp_bounded_L1_to_Linf_iff]; norm_num
  have hW := witness_unitBall_ofReal 3 (α := 1 / 2) (β := 0) (q := 1) (r := ∞) one_pos
    (by norm_num) ENNReal.top_ne_zero (by simpa only [ENNReal.ofReal_one] using hB)
  exact ⟨hB, by simpa only [ENNReal.ofReal_one] using hW⟩

/-- Concrete intended-domain witness for $L^2_1 \to L^\infty$ boundedness on $\mathbb{Q}_3$
($\lambda = 3/2, \mu = 1/2, \nu = 1$). -/
theorem witness_th3_p3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    IsHlpBounded 3 (3 / 2) (1 / 2) 1 (ENNReal.ofReal 2) ∞ 1 0 ∧
      ∃ f : ℚ_[3] → ℝ, f = (padicBall 3 0 \ {0}).indicator (fun _ ↦ 1) ∧
        MemLp f (ENNReal.ofReal 2) (weightedPadicMeasure 3 1) ∧
        eLpNorm f (ENNReal.ofReal 2) (weightedPadicMeasure 3 1) ≠ 0 ∧
        0 < eLpNorm (hlpOp 3 (3 / 2) (1 / 2) 1 f) ∞ (weightedPadicMeasure 3 0) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]; have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  have hB : IsHlpBounded 3 (3 / 2) (1 / 2) 1 (ENNReal.ofReal 2) ∞ 1 0 := by
    rw [hlp_bounded_Lq_to_Linf_iff (by norm_num)]; norm_num
  exact ⟨hB, witness_unitBall_ofReal 3 (by norm_num) (by norm_num) ENNReal.top_ne_zero hB⟩

/-- Concrete intended-domain witness for $L^2_1 \to L^2_3$ boundedness and exact norm $40/39$ on
$\mathbb{Q}_3$ ($\lambda = 4, \mu = 1, \nu = 1$). -/
theorem witness_th4_p3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    IsHlpBounded 3 4 1 1 (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 3 ∧
      hlpOpNorm 3 4 1 1 (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 3 = 40 / 39 ∧
      ∃ f : ℚ_[3] → ℝ, f = (padicBall 3 0 \ {0}).indicator (fun _ ↦ 1) ∧
        MemLp f (ENNReal.ofReal 2) (weightedPadicMeasure 3 1) ∧
        eLpNorm f (ENNReal.ofReal 2) (weightedPadicMeasure 3 1) ≠ 0 ∧
        0 < eLpNorm (hlpOp 3 4 1 1 f) (ENNReal.ofReal 2) (weightedPadicMeasure 3 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]; have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  have hB : IsHlpBounded 3 4 1 1 (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 3 := by
    rw [hlp_bounded_same_exp_iff (by norm_num)]; norm_num
  have hnorm : hlpOpNorm 3 4 1 1 (ENNReal.ofReal 2) (ENNReal.ofReal 2) 1 3 = 40 / 39 := by
    rw [hlpOpNorm_same_exp_eq (by norm_num) hB, hlpKernelConst_def]; norm_num
  exact ⟨hB, hnorm, witness_unitBall_ofReal 3 (by norm_num) (by norm_num)
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB⟩

/-- Concrete intended-domain witness for $L^\infty \to L^\infty$ boundedness and exact norm $7/6$ on
$\mathbb{Q}_2$ ($\lambda = 3, \mu = 1, \nu = 1$). -/
theorem witness_th5_p2 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    IsHlpBounded 2 3 1 1 ∞ ∞ 0 0 ∧ hlpOpNorm 2 3 1 1 ∞ ∞ 0 0 = 7 / 6 ∧
      ∃ f : ℚ_[2] → ℝ, f = (padicBall 2 0 \ {0}).indicator (fun _ ↦ 1) ∧
        MemLp f ∞ (weightedPadicMeasure 2 0) ∧ eLpNorm f ∞ (weightedPadicMeasure 2 0) ≠ 0 ∧
        0 < eLpNorm (hlpOp 2 3 1 1 f) ∞ (weightedPadicMeasure 2 0) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hB : IsHlpBounded 2 3 1 1 ∞ ∞ 0 0 := by rw [hlp_bounded_Linf_to_Linf_iff]; norm_num
  have hnorm : hlpOpNorm 2 3 1 1 ∞ ∞ 0 0 = 7 / 6 := by
    rw [hlpOpNorm_Linf_to_Linf_eq hB, hlpKernelConst_def]; norm_num
  let f : ℚ_[2] → ℝ := (padicBall 2 0 \ {0}).indicator (fun _ ↦ 1)
  have hf_mem : MemLp f ∞ (weightedPadicMeasure 2 0) := by
    rw [weightedPadicMeasure_zero]
    exact memLp_top_of_bound ((measurable_const.indicator
      (measurableSet_padicBall_sdiff_zero (p := 2) 0)).aestronglyMeasurable) 1
      (.of_forall fun x ↦ by by_cases hx : x ∈ padicBall 2 0 \ {0} <;> simp [f, hx])
  have hf_ne : eLpNorm f ∞ (weightedPadicMeasure 2 0) ≠ 0 := by
    intro h0; rw [weightedPadicMeasure_zero] at h0
    have hnull : padicHaar 2 (padicSphere 2 0) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (ae_iff.mp ((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp h0))
      have hxb : x ∈ padicBall 2 0 \ {0} :=
        ⟨padicSphere_subset_padicBall 0 hx, ne_zero_of_mem_padicSphere hx⟩
      dsimp only [mem_compl_iff, mem_ofPred_eq, f]; rw [Set.indicator_of_mem hxb]; exact one_ne_zero
    exact (padicHaar_padicSphere_pos (p := 2) 0).ne' hnull
  exact ⟨hB, hnorm, _, rfl, hf_mem, hf_ne,
    eLpNorm_hlpOp_unitBall_pos 2 ENNReal.top_ne_zero hB hf_mem⟩

end NonVacuityWitnesses

end Papers.arxiv_2505_09335
