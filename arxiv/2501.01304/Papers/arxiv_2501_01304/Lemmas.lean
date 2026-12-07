/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved diffusions", arXiv:2501.01304 (v2), https://arxiv.org/abs/2501.01304v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01304.Defs

/-!
# Auxiliary Lemmas for Cutoff of Non-Negatively Curved Diffusions (`arXiv:2501.01304v2`)

Formalization of all intermediate lemmas and inequalities from Section 2 of Justin Salez,
*Cutoff for non-negatively curved diffusions* (`arXiv:2501.01304v2`):

1. **Lemma `lm:pinsker` (`lm_pinsker`)**: reverse Pinsker's inequality
   $\mathrm{Ent}(X) \le \frac{1 + \sqrt{\mathrm{Varent}(X)}}{1 - \mathrm{tv}(X)}$ whenever
   $\mathrm{tv}(X) < 1$.
2. **Lemma `lm:gap` (`lm_gap`) and propagated mixing estimate (`(gap:t)`, `tmix_le_propagated`)**:
   $\mathrm{t}_{\mathrm{mix}}(\varepsilon) \le \frac{1 + \mathrm{Ent}(X_0)}{\lambda \varepsilon}$
   and
   $\mathrm{t}_{\mathrm{mix}}(\varepsilon) \le t +
   \frac{1 + \mathrm{Ent}(X_t)}{\lambda \varepsilon}$,
   together with the varentropy window estimate
   $\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{2}{\lambda \varepsilon^2} +
   \frac{\sqrt{\mathrm{Varent}(X_{\mathrm{t}_{\mathrm{mix}}(1-\varepsilon)})}}
   {\lambda \varepsilon^2}$ (`wmix_le_varentropy_window`).
3. **Local and uniform Poincaré inequalities (`local_poincare`, `uniform_poincare`) and
   curvature-gap bound (`spectralGap_ge_curvature`)**:
   $\mathrm{Varent}(X_t) \le 2 t \, \mathbb{E}[\Gamma(\log f_t)(X_t)]$ under $CD(0, \infty)$ and
   $\mathrm{Varent}(X_t) \le \frac{1}{\kappa} \, \mathbb{E}[\Gamma(\log f_t)(X_t)]$ under
   $CD(\kappa, \infty)$, plus $\lambda \ge \kappa$ on an ergodic core.
4. **Lemma `lm:diff` (`limsup_slope_left_ent_le`, `hasDerivAt_ent`,
   `limsup_slope_left_ent_le_sq`, `limsup_slope_left_ent_le_sq_pos`)**:
   the information-theoretic differential inequality
   $\frac{d}{dt} \mathrm{Ent}(X_t) \le -\frac{\mathrm{Varent}(X_t)}{2 t}$ for all $t > 0$
   (proved unconditionally in left-Dini `EReal` form and in classical `HasDerivAt` form under
   $L^2$-continuity of $\log f_t$), together with the closed differential inequalities on
   $(\mathrm{t}_{\mathrm{mix}}(1 - \varepsilon), \infty)$.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2501_01304

/-! ### 1. Reverse Pinsker's inequality (`lm:pinsker`) and mixing-time estimates (`lm:gap`) -/

section PinskerAndGap

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_of_lp2 (μ : Measure E) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    Integrable (f : E → ℝ) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (p := 1) one_le_two)

private lemma norm_sq_eq_integral_sq {μ : Measure E} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_abs_lp2 {μ : Measure E} (u : Lp ℝ 2 μ) :
    ‖(|u| : Lp ℝ 2 μ)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral_sq,
    norm_sq_eq_integral_sq]
  exact integral_congr_ae ((Lp.coeFn_abs u).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, sq_abs])

private lemma integral_abs_lp2_le {μ : Measure E} [IsProbabilityMeasure μ] (u : Lp ℝ 2 μ) :
    ∫ x, |u x| ∂μ ≤ ‖u‖ := by
  have heq : ∫ x, |u x| ∂μ = ⟪Lp.const 2 μ (1 : ℝ), (|u| : Lp ℝ 2 μ)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), Lp.coeFn_abs u] with x hc hu
    rw [hc, Function.const_apply, hu, RCLike.inner_apply, conj_trivial, mul_one]
  have hn1 : ‖Lp.const 2 μ (1 : ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_integral_sq]
    have hi : ∫ x, Lp.const 2 μ (1 : ℝ) x ^ 2 ∂μ = ∫ _ : E, (1 : ℝ) ∂μ :=
      integral_congr_ae ((Lp.coeFn_const 2 μ (1 : ℝ)).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx, Function.const_apply, one_pow])
    rw [hi, integral_const, probReal_univ, smul_eq_mul, mul_one, one_pow]
  rw [heq]
  exact (real_inner_le_norm _ _).trans_eq (by rw [hn1, norm_abs_lp2, one_mul])

private lemma neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.exp_nonneg]
  · have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos (Real.exp_pos 1) hx_pos)
    rw [Real.log_mul (Real.exp_ne_zero 1) hx_pos.ne', Real.log_exp] at hlog
    have he : (Real.exp 1 * x)⁻¹ = Real.exp (-1) / x := by
      rw [Real.exp_neg, div_eq_mul_inv, mul_inv]
    rw [he] at hlog
    have hlog' : -Real.exp (-1) / x ≤ Real.log x := by rw [neg_div]; linarith
    simpa only [mul_div_cancel₀ _ hx_pos.ne'] using mul_le_mul_of_nonneg_left hlog' hx_pos.le

/-- **Lemma `lm:pinsker` (Reverse Pinsker's inequality, `draft.tex`, Section 2)**:
for any probability density $f$ with respect to $\mu$ with $\mathrm{tv}(X) < 1$ and finite
varentropy,
$\mathrm{Ent}(X) \le \frac{1 + \sqrt{\mathrm{Varent}(X)}}{1 - \mathrm{tv}(X)}$. -/
theorem lm_pinsker (μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ) (hf_one : ∫ x, f x ∂μ = 1)
    (hf_log2 : Integrable (fun x ↦ f x * Real.log (f x) ^ 2) μ)
    (htv : tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) μ < 1) :
    ent μ f ≤ (1 + Real.sqrt (varent μ f)) / (1 - tvDistProb (μ.withDensity
      (fun x ↦ ENNReal.ofReal (f x))) μ) := by
  rw [tvDistProb_withDensity_eq_densityTV μ] at htv ⊢
  rw [varent_def, ent_eq_densityEntropy μ hf_one]
  exact InformationTheory.densityEntropy_le_one_add_sqrt_varentropy_div_one_sub_tv
    hf_nn hf_int hf_one hf_log2 htv

/-- Along a Markov semigroup trajectory $f_s = P_{s - t} f_t$ ($s \ge t > 0$), total variation to
equilibrium is antitone in $s$. -/
theorem tvProfile_antitone_of_semigroup {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ᵐ[μ] f t)
    (hf_ev : ∀ {δ t : ℝ}, 0 < δ → δ ≤ t → P.realOperator (t - δ) (f δ) = f t) :
    AntitoneOn (tvProfile μ f) (Set.Ioi 0) := by
  intro t ht s hs hts
  rw [tvProfile_def, tvProfile_def, tvDistProb_withDensity_eq_densityTV μ,
    tvDistProb_withDensity_eq_densityTV μ,
    InformationTheory.densityTV_eq_half_integral_abs (hf_nn hs) (integrable_of_lp2 μ _),
    InformationTheory.densityTV_eq_half_integral_abs (hf_nn ht) (integrable_of_lp2 μ _),
    ← hf_ev ht hts]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub' : (fun x ↦ P.realOperator (s - t) (f t) x - 1) =ᵐ[μ]
      (P.realOperator (s - t) (f t - Lp.const 2 μ (1 : ℝ)) : E → ℝ) := by
    rw [map_sub, hM.realOperator_const (s - t) 1]
    filter_upwards [Lp.coeFn_sub (P.realOperator (s - t) (f t)) (Lp.const 2 μ (1 : ℝ)),
      Lp.coeFn_const 2 μ (1 : ℝ)] with y hy1 hy2
    rw [hy1, Pi.sub_apply, hy2, Function.const_apply]
  have hsub0 : (fun x ↦ f t x - 1) =ᵐ[μ]
      ((f t - Lp.const 2 μ (1 : ℝ) : Lp ℝ 2 μ) : E → ℝ) := by
    filter_upwards [Lp.coeFn_sub (f t) (Lp.const 2 μ (1 : ℝ)),
      Lp.coeFn_const 2 μ (1 : ℝ)] with y hy1 hy2
    rw [hy1, Pi.sub_apply, hy2, Function.const_apply]
  calc ∫ x, |P.realOperator (s - t) (f t) x - 1| ∂μ
      = ∫ x, |P.realOperator (s - t) (f t - Lp.const 2 μ (1 : ℝ)) x| ∂μ :=
        integral_congr_ae (hsub'.mono fun _ hx ↦ congrArg abs hx)
    _ ≤ ∫ x, |(f t - Lp.const 2 μ (1 : ℝ) : Lp ℝ 2 μ) x| ∂μ :=
        ProbabilityTheory.l1_contraction hS hM (s - t) (f t - Lp.const 2 μ (1 : ℝ))
    _ = ∫ x, |f t x - 1| ∂μ :=
        integral_congr_ae (hsub0.symm.mono fun _ hx ↦ congrArg abs hx)

/-- **Mixing-time estimate (`lm:gap`, `draft.tex`, Section 2)**:
for a reversible Markov process with spectral gap $\lambda > 0$ and initial $L^2$ density $f_0$,
$\mathrm{t}_{\mathrm{mix}}(\varepsilon) \le \frac{1 + \mathrm{Ent}(X_0)}{\lambda \varepsilon}$. -/
theorem lm_gap {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f₀ : Lp ℝ 2 μ} (hf₀_nn : 0 ≤ᵐ[μ] f₀) (hf₀_one : ∫ x, f₀ x ∂μ = 1)
    (hf₀_log : Integrable (fun x ↦ f₀ x * Real.log (f₀ x)) μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    tmix μ (fun t ↦ P.realOperator t f₀) ε ≤ (1 + ent μ f₀) / (lam * ε) := by
  let u : ℝ := (1 + ent μ f₀) / (lam * ε)
  have hent_nn : 0 ≤ ent μ f₀ := by
    rw [ent_def]
    exact Measure.entropy_nonneg hf₀_nn (integrable_of_lp2 μ f₀) hf₀_log
  have hu_pos : 0 < u := div_pos (by linarith) (mul_pos hlam hε0)
  have hu_mem : u ∈
      { s : ℝ | 0 < s ∧ tvProfile μ (fun t ↦ P.realOperator t f₀) s ≤ ε } := by
    refine ⟨hu_pos, ?_⟩
    have hu_eq :
        u = (1 + ∫ x, f₀ x * Real.log (f₀ x) ∂μ) / (lam * ε) := by
      dsimp [u]; rw [ent_eq_densityEntropy μ hf₀_one, InformationTheory.densityEntropy_def]
    rw [tvProfile_def, tvDistProb_def, hu_eq]
    exact ProbabilityTheory.tv_withDensity_le_of_isSpectralGap hS hM hlam hgap
      hf₀_nn hf₀_one hf₀_log ⟨hε0, hε1⟩
  rw [tmix_def]
  exact csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ hu_mem

/-- **Propagated mixing-time estimate (`(gap:t)`, `draft.tex`, Section 2)**:
for any $t > 0$ and $\varepsilon \in (0, 1)$,
$\mathrm{t}_{\mathrm{mix}}(\varepsilon)
  \le t + \frac{1 + \mathrm{Ent}(X_t)}{\lambda \varepsilon}$. -/
theorem tmix_le_propagated {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ᵐ[μ] f s)
    (hf_one : ∀ {s : ℝ}, 0 < s → ∫ x, f s x ∂μ = 1)
    (hf_log : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x)) μ)
    (hf_ev : ∀ {δ s : ℝ}, 0 < δ → δ ≤ s → P.realOperator (s - δ) (f δ) = f s)
    {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    tmix μ f ε ≤ t + (1 + ent μ (f t)) / (lam * ε) := by
  let u : ℝ := t + (1 + ent μ (f t)) / (lam * ε)
  have hent_nn : 0 ≤ ent μ (f t) := by
    rw [ent_def]
    exact Measure.entropy_nonneg (hf_nn ht) (integrable_of_lp2 μ _) (hf_log ht)
  have hu_gt_t : t < u := by
    dsimp [u]; linarith [div_pos (by linarith : 0 < 1 + ent μ (f t)) (mul_pos hlam hε0)]
  have hu_pos : 0 < u := ht.trans hu_gt_t
  have hu_mem : u ∈ { s : ℝ | 0 < s ∧ tvProfile μ f s ≤ ε } := by
    refine ⟨hu_pos, ?_⟩
    have hut_eq : u - t = (1 + ∫ x, f t x * Real.log (f t x) ∂μ) / (lam * ε) := by
      dsimp [u]
      rw [add_sub_cancel_left, ent_eq_densityEntropy μ (hf_one ht),
        InformationTheory.densityEntropy_def]
    rw [tvProfile_def, tvDistProb_def, ← hf_ev ht hu_gt_t.le, hut_eq]
    exact ProbabilityTheory.tv_withDensity_le_of_isSpectralGap hS hM hlam hgap
      (hf_nn ht) (hf_one ht) (hf_log ht) ⟨hε0, hε1⟩
  rw [tmix_def]
  exact csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ hu_mem

/-- Nonemptiness of the mixing-time level set `{ s > 0 | tvProfile μ f s ≤ η }` for `η ∈ (0, 1)`
under a positive spectral gap `lam > 0`. -/
lemma mixingLevelSet_nonempty {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ᵐ[μ] f s)
    (hf_one : ∀ {s : ℝ}, 0 < s → ∫ x, f s x ∂μ = 1)
    (hf_log : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x)) μ)
    (hf_ev : ∀ {δ s : ℝ}, 0 < δ → δ ≤ s → P.realOperator (s - δ) (f δ) = f s)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    { s : ℝ | 0 < s ∧ tvProfile μ f s ≤ η }.Nonempty := by
  let u : ℝ := 1 + (1 + ent μ (f 1)) / (lam * η)
  have hent_nn : 0 ≤ ent μ (f 1) := by
    rw [ent_def]
    exact Measure.entropy_nonneg (hf_nn zero_lt_one) (integrable_of_lp2 μ _)
      (hf_log zero_lt_one)
  have hu_gt : 1 < u := by
    dsimp [u]; linarith [div_pos (by linarith : 0 < 1 + ent μ (f 1)) (mul_pos hlam hη0)]
  refine ⟨u, zero_lt_one.trans hu_gt, ?_⟩
  have hu1_eq : u - 1 = (1 + ∫ x, f 1 x * Real.log (f 1 x) ∂μ) / (lam * η) := by
    dsimp [u]
    rw [add_sub_cancel_left, ent_eq_densityEntropy μ (hf_one zero_lt_one),
      InformationTheory.densityEntropy_def]
  rw [tvProfile_def, tvDistProb_def, ← hf_ev zero_lt_one hu_gt.le, hu1_eq]
  exact ProbabilityTheory.tv_withDensity_le_of_isSpectralGap hS hM hlam hgap
    (hf_nn zero_lt_one) (hf_one zero_lt_one) (hf_log zero_lt_one) ⟨hη0, hη1⟩

/-- Nonnegativity of `tmix μ f η`. -/
lemma tmix_nonneg (μ : Measure E) (f : ℝ → Lp ℝ 2 μ) (η : ℝ) : 0 ≤ tmix μ f η := by
  rw [tmix_def]
  exact Real.sInf_nonneg fun _ hs ↦ hs.1.le

/-- Antitonicity of `ε ↦ tmix μ f ε` on `(0, 1)`. -/
theorem tmix_antitone {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ᵐ[μ] f s)
    (hf_one : ∀ {s : ℝ}, 0 < s → ∫ x, f s x ∂μ = 1)
    (hf_log : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x)) μ)
    (hf_ev : ∀ {δ s : ℝ}, 0 < δ → δ ≤ s → P.realOperator (s - δ) (f δ) = f s) :
    AntitoneOn (tmix μ f) (Set.Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  rw [tmix_def, tmix_def]
  exact csInf_le_csInf ⟨0, fun _ hs ↦ hs.1.le⟩
    (mixingLevelSet_nonempty hS hM hlam hgap hf_nn hf_one hf_log hf_ev hε₁.1 hε₁.2)
    (fun _ hs ↦ ⟨hs.1, hs.2.trans hle⟩)

/-- For any $t > \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$ with $\varepsilon \in (0, 1)$,
we have $\mathrm{tv}(X_t) \le 1 - \varepsilon$. -/
theorem tvProfile_le_one_sub_of_tmix_lt {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ᵐ[μ] f s)
    (hf_one : ∀ {s : ℝ}, 0 < s → ∫ x, f s x ∂μ = 1)
    (hf_log : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x)) μ)
    (hf_ev : ∀ {δ s : ℝ}, 0 < δ → δ ≤ s → P.realOperator (s - δ) (f δ) = f s)
    {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht0_lt : tmix μ f (1 - ε) < t) :
    tvProfile μ f t ≤ 1 - ε := by
  have hS_ne := mixingLevelSet_nonempty hS hM hlam hgap hf_nn hf_one hf_log hf_ev
    (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1)
  rw [tmix_def] at ht0_lt
  obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne ht0_lt
  exact (tvProfile_antitone_of_semigroup hS hM hf_nn hf_ev hs.1
    (hs.1.trans hs_lt) hs_lt.le).trans hs.2

/-- At $t = \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$, the total variation distance satisfies
$\mathrm{tv}(X_t) \le 1 - \varepsilon$ whenever $t > 0$ (by right-continuity of $s \mapsto
\mathrm{tv}(X_s)$ along the semigroup trajectory). -/
theorem tvProfile_tmix_one_sub_le {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ᵐ[μ] f s)
    (hf_one : ∀ {s : ℝ}, 0 < s → ∫ x, f s x ∂μ = 1)
    (hf_log : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x)) μ)
    (hf_ev : ∀ {δ s : ℝ}, 0 < δ → δ ≤ s → P.realOperator (s - δ) (f δ) = f s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht0_pos : 0 < tmix μ f (1 - ε)) :
    tvProfile μ f (tmix μ f (1 - ε)) ≤ 1 - ε := by
  set t₀ := tmix μ f (1 - ε)
  have ht0_mem : ∀ δ : ℝ, 0 < δ → tvProfile μ f (t₀ + δ) ≤ 1 - ε := fun δ hδ ↦
    tvProfile_le_one_sub_of_tmix_lt hS hM hlam hgap hf_nn hf_one hf_log hf_ev hε0 hε1
      (by linarith)
  have hcont_t0 : ContinuousWithinAt (tvProfile μ f) (Set.Ici t₀) t₀ := by
    have hsub0 : Tendsto (fun s : ℝ ↦ s - t₀) (𝓝 t₀) (𝓝 0) := by
      simpa only [sub_self, id_eq] using
        (tendsto_id (x := 𝓝 t₀)).sub (tendsto_const_nhds (x := t₀))
    have h1 : Tendsto (fun s : ℝ ↦ P.realOperator (s - t₀) (f t₀)) (nhdsWithin t₀ (Set.Ici t₀))
        (nhds (P.realOperator 0 (f t₀))) :=
      ((P.continuous_realOperator_apply (f t₀)).continuousAt.tendsto).comp
        (hsub0.mono_left nhdsWithin_le_nhds)
    rw [P.realOperator_zero_apply] at h1
    have h1_norm : Tendsto (fun s : ℝ ↦ ‖P.realOperator (s - t₀) (f t₀) - f t₀‖)
        (nhdsWithin t₀ (Set.Ici t₀)) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h1
    refine tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm' (f := fun s : ℝ ↦ tvProfile μ f s - tvProfile μ f t₀) ?_ h1_norm)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := ht0_pos.trans_le hs
    rw [Real.norm_eq_abs, tvProfile_def, tvProfile_def,
      tvDistProb_withDensity_eq_densityTV μ, tvDistProb_withDensity_eq_densityTV μ,
      InformationTheory.densityTV_eq_half_integral_abs (hf_nn hs_pos) (integrable_of_lp2 μ _),
      InformationTheory.densityTV_eq_half_integral_abs (hf_nn ht0_pos) (integrable_of_lp2 μ _)]
    have hint_s : Integrable (fun x ↦ |f s x - 1|) μ :=
      ((integrable_of_lp2 μ (f s)).sub (integrable_const 1)).abs
    have hint_t0 : Integrable (fun x ↦ |f t₀ x - 1|) μ :=
      ((integrable_of_lp2 μ (f t₀)).sub (integrable_const 1)).abs
    have hdiff : |∫ x, |f s x - 1| ∂μ - ∫ x, |f t₀ x - 1| ∂μ| ≤
        ∫ x, |P.realOperator (s - t₀) (f t₀) x - f t₀ x| ∂μ := by
      rw [← integral_sub hint_s hint_t0]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (hint_s.sub hint_t0).norm
        ((integrable_of_lp2 μ (P.realOperator (s - t₀) (f t₀))).sub
          (integrable_of_lp2 μ (f t₀))).abs ?_)
      filter_upwards with x
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, hf_ev ht0_pos hs]
      have hsub1 : (f s x - 1) - (f t₀ x - 1) = f s x - f t₀ x := by ring
      exact (abs_abs_sub_abs_le_abs_sub (f s x - 1) (f t₀ x - 1)).trans_eq (congrArg abs hsub1)
    have hl1_eq : ∫ x, |P.realOperator (s - t₀) (f t₀) x - f t₀ x| ∂μ =
        ∫ x, |(P.realOperator (s - t₀) (f t₀) - f t₀ : Lp ℝ 2 μ) x| ∂μ :=
      integral_congr_ae ((Lp.coeFn_sub (P.realOperator (s - t₀) (f t₀)) (f t₀)).symm.mono
        fun _ hx ↦ congrArg abs hx)
    calc |(1 / 2 : ℝ) * ∫ x, |f s x - 1| ∂μ - (1 / 2 : ℝ) * ∫ x, |f t₀ x - 1| ∂μ|
        = (1 / 2 : ℝ) * |∫ x, |f s x - 1| ∂μ - ∫ x, |f t₀ x - 1| ∂μ| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      _ ≤ 1 * ∫ x, |P.realOperator (s - t₀) (f t₀) x - f t₀ x| ∂μ := by
          linarith [abs_nonneg (∫ x, |f s x - 1| ∂μ - ∫ x, |f t₀ x - 1| ∂μ)]
      _ = ∫ x, |(P.realOperator (s - t₀) (f t₀) - f t₀ : Lp ℝ 2 μ) x| ∂μ := by
          rw [one_mul, hl1_eq]
      _ ≤ ‖P.realOperator (s - t₀) (f t₀) - f t₀‖ := integral_abs_lp2_le _
  have htend_seq :
      Tendsto (fun n : ℕ ↦ t₀ + 1 / ((n : ℝ) + 1)) atTop (nhdsWithin t₀ (Set.Ici t₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦
        Set.mem_Ici.mpr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    have hconst : Tendsto (fun _ : ℕ ↦ t₀) atTop (nhds t₀) := tendsto_const_nhds
    simpa only [add_zero] using hconst.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto (hcont_t0.tendsto.comp htend_seq)
    (Eventually.of_forall fun n ↦ ht0_mem (1 / ((n : ℝ) + 1)) (by positivity))

/-- **Varentropy mixing-window estimate (`draft.tex`, Section 2, line 274)**:
for any $\varepsilon \in (0, 1/2)$ with $t_0 := \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon) > 0$,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{2}{\lambda \varepsilon^2} +
\frac{1}{\lambda \varepsilon^2} \sqrt{\mathrm{Varent}(X_{t_0})}$. -/
theorem wmix_le_varentropy_window {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ}
    (hf_nn : ∀ {s : ℝ}, 0 < s → 0 ≤ᵐ[μ] f s)
    (hf_one : ∀ {s : ℝ}, 0 < s → ∫ x, f s x ∂μ = 1)
    (hf_log : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x)) μ)
    (hf_log2 : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ f s x * Real.log (f s x) ^ 2) μ)
    (hf_ev : ∀ {δ s : ℝ}, 0 < δ → δ ≤ s → P.realOperator (s - δ) (f δ) = f s)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (ht0_pos : 0 < tmix μ f (1 - ε)) :
    wmix μ f ε ≤
      2 / (lam * ε ^ 2) + Real.sqrt (varent μ (f (tmix μ f (1 - ε)))) / (lam * ε ^ 2) := by
  set t₀ := tmix μ f (1 - ε)
  have hε1 : ε < 1 := by linarith
  have htv_t0 : tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f t₀ x))) μ ≤ 1 - ε := by
    rw [← tvProfile_def]
    exact tvProfile_tmix_one_sub_le hS hM hlam hgap hf_nn hf_one hf_log hf_ev hε0 hε1 ht0_pos
  have htv_lt1 : tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f t₀ x))) μ < 1 := by linarith
  have hpinsker := lm_pinsker μ (hf_nn ht0_pos) (integrable_of_lp2 μ _)
    (hf_one ht0_pos) (hf_log2 ht0_pos) htv_lt1
  have hent_le : ent μ (f t₀) ≤ (1 + Real.sqrt (varent μ (f t₀))) / ε :=
    hpinsker.trans (div_le_div_of_nonneg_left (by positivity) hε0 (by linarith))
  have hprop := tmix_le_propagated hS hM hlam hgap hf_nn hf_one hf_log hf_ev ht0_pos hε0 hε1
  rw [wmix_def]
  have hcalc : (1 + (1 + Real.sqrt (varent μ (f t₀))) / ε) / (lam * ε) =
      (1 + ε + Real.sqrt (varent μ (f t₀))) / (lam * ε ^ 2) := by
    field_simp [hlam.ne', hε0.ne']
    ring
  have h1 : (1 + ent μ (f t₀)) / (lam * ε) ≤
      (1 + (1 + Real.sqrt (varent μ (f t₀))) / ε) / (lam * ε) :=
    div_le_div_of_nonneg_right (by linarith) (mul_pos hlam hε0).le
  have h2 : (1 + ε + Real.sqrt (varent μ (f t₀))) / (lam * ε ^ 2) ≤
      2 / (lam * ε ^ 2) + Real.sqrt (varent μ (f t₀)) / (lam * ε ^ 2) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hlam (sq_pos_of_pos hε0)).le
  linarith

end PinskerAndGap

/-! ### 2. Local and uniform Poincaré inequalities (`(local)`, `l. 327`) and $\lambda \ge \kappa$ -/

section PoincareAndCurvatureGap

variable {E : Type*} [MeasurableSpace E]

/-- Helper: any function $h \in L^2(\mu)$ whose square also lies in $L^2(\mu)$ has
$h \log h \in L^1(\mu)$ and $h (\log h)^2 \in L^1(\mu)$ when $0 \le h$ a.e. -/
lemma integrable_mul_log_and_sq_of_sq_memLp {μ : Measure E} [IsProbabilityMeasure μ]
    {h h_sq : Lp ℝ 2 μ} (hh_nn : 0 ≤ᵐ[μ] h)
    (hh_sq : (h_sq : E → ℝ) =ᵐ[μ] fun x ↦ h x ^ 2) :
    Integrable (fun x ↦ h x * Real.log (h x)) μ ∧
      Integrable (fun x ↦ h x * Real.log (h x) ^ 2) μ := by
  have hh2_int : Integrable (fun x ↦ h x ^ 2) μ :=
    (integrable_of_lp2 μ h_sq).congr hh_sq
  have h1 : Integrable (fun x ↦ h x * Real.log (h x)) μ := by
    refine (hh2_int.add (integrable_const (Real.exp (-1)))).mono'
      ((Lp.aestronglyMeasurable h).mul (Real.measurable_log.comp_aemeasurable
        (Lp.aestronglyMeasurable h).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [hh_nn] with x hx
    rw [Pi.zero_apply] at hx
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_exp_neg_one_le_mul_log hx, sq_nonneg (h x)]
    · by_cases hx0 : h x = 0
      · rw [hx0, zero_mul]; positivity
      · have hpos : 0 < h x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hlog : Real.log (h x) ≤ h x := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
        have hmul : h x * Real.log (h x) ≤ h x ^ 2 := by nlinarith
        linarith [Real.exp_pos (-1)]
  have h2 : Integrable (fun x ↦ h x * Real.log (h x) ^ 2) μ := by
    refine ((hh2_int.const_mul 4).add (integrable_const (16 * Real.exp (-2)))).mono'
      ((Lp.aestronglyMeasurable h).mul ((Real.measurable_log.comp_aemeasurable
        (Lp.aestronglyMeasurable h).aemeasurable).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hh_nn] with x hx
    rw [Pi.zero_apply] at hx
    rw [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (mul_nonneg hx (sq_nonneg _))]
    by_cases hx0 : h x = 0
    · rw [hx0, zero_mul]; positivity
    · have hpos : 0 < h x := lt_of_le_of_ne hx (Ne.symm hx0)
      rcases le_or_gt 1 (h x) with hx1 | hx1
      · have hlog_nn : 0 ≤ Real.log (h x) := Real.log_nonneg hx1
        have hlog_le : Real.log (h x) ≤ 2 * Real.sqrt (h x) := by
          have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
          rw [Real.log_sqrt hx] at hs
          linarith
        have hsq_le : Real.log (h x) ^ 2 ≤ 4 * h x := by
          calc Real.log (h x) ^ 2 ≤ (2 * Real.sqrt (h x)) ^ 2 :=
                pow_le_pow_left₀ hlog_nn hlog_le 2
            _ = 4 * Real.sqrt (h x) ^ 2 := by ring
            _ = 4 * h x := by rw [Real.sq_sqrt hx]
        have hmul : h x * Real.log (h x) ^ 2 ≤ 4 * h x ^ 2 := by nlinarith
        linarith [Real.exp_pos (-2)]
      · have hlog_neg : Real.log (h x) < 0 := Real.log_neg hpos hx1
        have hlog_ge : -(2 * Real.exp (-1) / Real.sqrt (h x)) ≤ Real.log (h x) := by
          have hs := neg_exp_neg_one_le_mul_log (Real.sqrt_nonneg (h x))
          rw [Real.log_sqrt hx] at hs
          have hsq_pos : 0 < Real.sqrt (h x) := Real.sqrt_pos.mpr hpos
          rw [neg_le, le_div_iff₀ hsq_pos]
          linarith
        have habs_le : |Real.log (h x)| ≤ 2 * Real.exp (-1) / Real.sqrt (h x) := by
          rw [abs_of_neg hlog_neg]; linarith
        have hsq_le : Real.log (h x) ^ 2 ≤ 4 * Real.exp (-2) / h x := by
          calc Real.log (h x) ^ 2 = |Real.log (h x)| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * Real.exp (-1) / Real.sqrt (h x)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs_le 2
            _ = 4 * Real.exp (-2) / h x := by
                rw [div_pow, Real.sq_sqrt hx, mul_pow, ← Real.exp_nat_mul]
                congr 2
                · norm_num
                · simp only [Nat.cast_ofNat]; norm_num
        calc h x * Real.log (h x) ^ 2 ≤ h x * (4 * Real.exp (-2) / h x) :=
              mul_le_mul_of_nonneg_left hsq_le hx
          _ = 4 * Real.exp (-2) := mul_div_cancel₀ _ hpos.ne'
          _ ≤ 4 * h x ^ 2 + 16 * Real.exp (-2) := by
              nlinarith [sq_nonneg (h x), Real.exp_pos (-2)]
  exact ⟨h1, h2⟩

private lemma varent_eq_variance_logRealLp {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f) {t : ℝ} (ht : 0 < t) :
    varent μ (f t) =
      Var[ProbabilityTheory.logRealLp μ (f t);
        μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] := by
  rw [varent_eq_variance_infoContent μ, infoContent_def]
  exact congrArg ENNReal.toReal (ProbabilityTheory.evariance_congr
    ((ProbabilityTheory.coeFn_logRealLp (hdiff.log_memLp ht)).symm.filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))))

/-- **Local Bakry–Émery Poincaré inequality (`(local)`, `draft.tex`, Section 2)**:
for a non-negatively curved diffusion starting from a deterministic point and any $t > 0$,
$\mathrm{Varent}(X_t) \le 2 t \, \mathbb{E}[\Gamma(\log f_t)(X_t)]$. -/
theorem local_poincare {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {t : ℝ} (ht : 0 < t) :
    varent μ (f t) ≤
      2 * t * ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ := by
  rw [varent_eq_variance_logRealLp hdiff ht]
  obtain ⟨g_sq, hg_sq_dom, hg_sq⟩ := hdiff.log_sq_mem_domain ht
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Var[ProbabilityTheory.logRealLp μ (f t); μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] -
        Var[P.realOperator (t - δ) (ProbabilityTheory.logRealLp μ (f t));
          μ.withDensity (fun x ↦ ENNReal.ofReal (f δ x))] ≤
      2 * t * ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    obtain ⟨hδ_sq, _, hfδ_sq⟩ := hdiff.density_sq_mem_domain hδ.1
    have hvar :=
      ProbabilityTheory.variance_sub_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero
        hdiff.isSelfAdjoint hdiff.isMarkov hδ.1 hδ.2
        (hdiff.density_mem_domain hδ.1) (hdiff.density_nonneg hδ.1)
        (hdiff.density_integral_one hδ.1) ((Lp.memLp hδ_sq).ae_eq hfδ_sq)
        (hdiff.log_mem_domain ht) hg_sq_dom hg_sq
        (hdiff.realOperator_log_sq_mem_domain hδ.1 hδ.2)
        (hdiff.cdZero_log hδ.1 hδ.2)
    rw [hdiff.semigroup_evolve hδ.1 hδ.2.le] at hvar
    exact hvar.1.trans hvar.2
  have hlim : Tendsto
      (fun δ : ℝ ↦
        Var[ProbabilityTheory.logRealLp μ (f t); μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] -
          Var[P.realOperator (t - δ) (ProbabilityTheory.logRealLp μ (f t));
            μ.withDensity (fun x ↦ ENNReal.ofReal (f δ x))])
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Var[ProbabilityTheory.logRealLp μ (f t);
        μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] - 0)) :=
    tendsto_const_nhds.sub (hdiff.tendsto_var_deterministic ht)
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim hev

/-- **Uniform Bakry–Émery Poincaré inequality under positive curvature (`draft.tex`, Section 2,
line 327)**: for a positively curved diffusion with curvature $\kappa > 0$ and any $t > 0$,
$\mathrm{Varent}(X_t) \le \frac{1}{\kappa} \, \mathbb{E}[\Gamma(\log f_t)(X_t)]$. -/
theorem uniform_poincare {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} {κ : ℝ} (hdiff : IsPositivelyCurvedDiffusion μ P f κ)
    {t : ℝ} (ht : 0 < t) :
    varent μ (f t) ≤
      (1 / κ) * ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ := by
  rw [varent_eq_variance_logRealLp hdiff.toIsNonnegCurvedDiffusion ht]
  obtain ⟨g_sq, hg_sq_dom, hg_sq⟩ := hdiff.log_sq_mem_domain ht
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Var[ProbabilityTheory.logRealLp μ (f t); μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] -
        Var[P.realOperator (t - δ) (ProbabilityTheory.logRealLp μ (f t));
          μ.withDensity (fun x ↦ ENNReal.ofReal (f δ x))] ≤
      (1 / κ) * ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    obtain ⟨hδ_sq, _, hfδ_sq⟩ := hdiff.density_sq_mem_domain hδ.1
    have hvar := ProbabilityTheory.variance_sub_variance_le_inv_mul_integral_l2CarreDuChamp_of_cdPos
      hdiff.isSelfAdjoint hdiff.isMarkov hδ.1 hδ.2 hdiff.curvature_pos
      (hdiff.density_mem_domain hδ.1) (hdiff.density_nonneg hδ.1)
      (hdiff.density_integral_one hδ.1) ((Lp.memLp hδ_sq).ae_eq hfδ_sq)
      (hdiff.log_mem_domain ht) hg_sq_dom hg_sq
      (hdiff.realOperator_log_sq_mem_domain hδ.1 hδ.2)
      (hdiff.cdPos_log hδ.1 hδ.2)
    rw [hdiff.semigroup_evolve hδ.1 hδ.2.le] at hvar
    exact hvar.1.trans (hvar.2.1.trans hvar.2.2)
  have hlim : Tendsto
      (fun δ : ℝ ↦
        Var[ProbabilityTheory.logRealLp μ (f t); μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] -
          Var[P.realOperator (t - δ) (ProbabilityTheory.logRealLp μ (f t));
            μ.withDensity (fun x ↦ ENNReal.ofReal (f δ x))])
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Var[ProbabilityTheory.logRealLp μ (f t);
        μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))] - 0)) :=
    tendsto_const_nhds.sub (hdiff.tendsto_var_deterministic ht)
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim hev

/-- **Bakry–Émery curvature-gap inequality $\lambda \ge \kappa$ (`draft.tex`, lines 225, 337)**:
any self-adjoint Markov $C_0$-semigroup satisfying $CD(\kappa, \infty)$ ($\kappa > 0$) on a
$P$-invariant dense ergodic core has spectral gap at least $\kappa$. -/
theorem spectralGap_ge_curvature {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : ProbabilityTheory.IsSelfAdjointSemigroup P)
    (hM : ProbabilityTheory.IsMarkovL2Semigroup P)
    {κ : ℝ} (hκ : 0 < κ) (C : Set (Lp ℝ 2 μ)) (hC_dense : Dense C)
    (hC_inv : ∀ s : ℝ≥0, ∀ g ∈ C, P s g ∈ C)
    (hC_dom : ∀ g ∈ C, g ∈ P.domain ∧ ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (hC_cd : ∀ g ∈ C, ∀ s : ℝ≥0,
      ProbabilityTheory.l2CarreDuChamp P (P s g) (P s g) ≤ᵐ[μ]
        fun x ↦ Real.exp (-2 * κ * (s : ℝ)) *
          ProbabilityTheory.markovL1Op P s (ProbabilityTheory.l2CarreDuChampLp P g g) x)
    (hC_erg : ∀ g ∈ C,
      Tendsto (fun t : ℝ ↦ P.realOperator t g) atTop
        (nhds (Lp.const 2 μ (∫ x, g x ∂μ)))) :
    ProbabilityTheory.IsSpectralGap P κ :=
  ProbabilityTheory.isSpectralGap_of_cdPos_of_tendsto hS hM hκ C hC_dense hC_inv hC_dom hC_cd hC_erg

/-- Every positively curved diffusion automatically satisfies `IsSpectralGap P κ` ($\lambda \ge
\kappa$, `draft.tex`, lines 225, 337). -/
theorem IsPositivelyCurvedDiffusion.isSpectralGap {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} {κ : ℝ} (hdiff : IsPositivelyCurvedDiffusion μ P f κ) :
    ProbabilityTheory.IsSpectralGap P κ := by
  obtain ⟨C, hC_dense, hC_inv, hC_dom, hC_cd, hC_erg⟩ := hdiff.cdPos_core
  exact spectralGap_ge_curvature hdiff.isSelfAdjoint hdiff.isMarkov hdiff.curvature_pos
    C hC_dense hC_inv hC_dom hC_cd hC_erg

end PoincareAndCurvatureGap

/-! ### 3. Information-theoretic differential inequality (`lm:diff` and `(diff)`) -/

section EntropyDifferentialInequality

variable {E : Type*} [MeasurableSpace E]

/-- **Entropy dissipation identity (`draft.tex`, lines 295–296)**:
for a non-negatively curved diffusion and any $t > 0$,
$\int_E f_t \, \Gamma(\log f_t, \log f_t) \, d\mu = -\langle \log f_t, L f_t \rangle_{L^2(\mu)}$. -/
theorem integral_mul_l2CarreDuChamp_log_eq_neg_inner_generator {μ : Measure E}
    [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {t : ℝ} (ht : 0 < t) :
    ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ =
      -⟪ProbabilityTheory.logRealLp μ (f t),
        (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
          Lp ℝ 2 μ)⟫_ℝ := by
  obtain ⟨hprod, hprod_dom, hprod_eq⟩ := hdiff.density_mul_log_mem_domain ht
  have hprod_comm : (hprod : E → ℝ) =ᵐ[μ]
      fun x ↦ ProbabilityTheory.logRealLp μ (f t) x * f t x :=
    hprod_eq.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, mul_comm]
  have hae : (fun x ↦ f t x * ProbabilityTheory.l2CarreDuChamp P
      (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x) =ᵐ[μ]
      ProbabilityTheory.l2CarreDuChamp P (ProbabilityTheory.logRealLp μ (f t)) (f t) := by
    filter_upwards [hdiff.chain_rule_log ht, hdiff.density_pos ht] with x hch hpos
    rw [hch, ProbabilityTheory.l2CarreDuChamp_symm P (ProbabilityTheory.logRealLp μ (f t)) (f t)]
    field_simp [hpos.ne']
  rw [integral_congr_ae hae,
    ProbabilityTheory.integral_l2CarreDuChamp_eq_neg_inner_generator hdiff.isSelfAdjoint
      hdiff.isMarkov (hdiff.log_mem_domain ht) (hdiff.density_mem_domain ht) hprod_dom hprod_comm]

/-- Antitonicity of entropy $t \mapsto \mathrm{Ent}(X_t)$ on $(0, \infty)$ for a non-negatively
curved diffusion. -/
theorem ent_antitone {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f) :
    AntitoneOn (fun t : ℝ ↦ ent μ (f t)) (Set.Ioi 0) := by
  intro s hs t ht hst
  obtain ⟨_, _, hfs_sq⟩ := hdiff.density_sq_mem_domain hs
  obtain ⟨hfs_log, _⟩ := integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg hs) hfs_sq
  have h_eq : f t = P.realOperator (t - s) (f s) := (hdiff.semigroup_evolve hs hst).symm
  dsimp only
  rw [ent_def, ent_def, h_eq]
  exact ProbabilityTheory.entropy_realOperator_le hdiff.isSelfAdjoint hdiff.isMarkov
    (t - s) (hdiff.density_nonneg hs) hfs_log

/-- Right-continuity of entropy $t \mapsto \mathrm{Ent}(X_t)$ on $(0, \infty)$ for a
non-negatively curved diffusion. -/
theorem ent_rightContinuous {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt (fun s : ℝ ↦ ent μ (f s)) (Set.Ici t) t := by
  obtain ⟨_, _, hft_sq⟩ := hdiff.density_sq_mem_domain ht
  obtain ⟨hft_log, _⟩ := integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg ht) hft_sq
  have h0 := ProbabilityTheory.entropy_realOperator_rightContinuous hdiff.isSelfAdjoint
    hdiff.isMarkov (hdiff.density_nonneg ht) hft_log le_rfl
  have hsub : ContinuousWithinAt (fun s : ℝ ↦ s - t) (Set.Ici t) t :=
    (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ t)).continuousWithinAt
  have hcomp := h0.comp_of_eq hsub (fun _ hs ↦ Set.mem_Ici.mpr (sub_nonneg.mpr hs)) (sub_self t)
  refine hcomp.congr (fun s hs ↦ ?_) ?_
  · change ent μ (f s) = μ.entropy (P.realOperator (s - t) (f t))
    rw [ent_def, hdiff.semigroup_evolve ht hs]
  · change ent μ (f t) = μ.entropy (P.realOperator (t - t) (f t))
    rw [ent_def, sub_self, P.realOperator_zero_apply]

private lemma limsup_shift_left {t δ : ℝ} (hδt : δ < t) (A B : ℝ → EReal)
    (hAB : ∀ s ∈ Set.Ioo δ t, A s = B (s - δ)) :
    Filter.limsup A (nhdsWithin t (Set.Iio t)) =
      Filter.limsup B (nhdsWithin (t - δ) (Set.Iio (t - δ))) := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff,
    Set.mem_Iio, Real.dist_eq]
  constructor
  · rintro ⟨ε, hε, hle⟩
    refine ⟨min ε (t - δ), lt_min hε (sub_pos.mpr hδt), fun r hr hrt ↦ ?_⟩
    have hr_abs := abs_lt.mp hr
    have hmin_le : min ε (t - δ) ≤ t - δ := min_le_right _ _
    have hs_mem : r + δ ∈ Set.Ioo δ t :=
      Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
    have hABr := hAB (r + δ) hs_mem
    rw [add_sub_cancel_right] at hABr
    rw [← hABr]
    exact hle (by rw [abs_lt]; constructor <;> linarith [min_le_left ε (t - δ)]) (by linarith)
  · rintro ⟨ε, hε, hle⟩
    refine ⟨min ε (t - δ), lt_min hε (sub_pos.mpr hδt), fun s hs hst ↦ ?_⟩
    have hs_abs := abs_lt.mp hs
    have hmin_le : min ε (t - δ) ≤ t - δ := min_le_right _ _
    have hs_mem : s ∈ Set.Ioo δ t := Set.mem_Ioo.mpr ⟨by linarith, hst⟩
    rw [hAB s hs_mem]
    exact hle (by rw [abs_lt]; constructor <;> linarith [min_le_left ε (t - δ)]) (by linarith)

private lemma half_time_log_integrable {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ f s x * Real.log (f s x)) μ :=
  (integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg hs)
    (hdiff.density_sq_mem_domain hs).choose_spec.2).1

private lemma limsup_slope_left_ent_le_inner {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {t : ℝ} (ht : 0 < t) :
    Filter.limsup (fun s : ℝ ↦
        (((ent μ (f s) - ent μ (f t)) / (s - t) : ℝ) : EReal))
      (nhdsWithin t (Set.Iio t)) ≤
      ((⟪ProbabilityTheory.logRealLp μ (f t),
          (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
            Lp ℝ 2 μ)⟫_ℝ : ℝ) : EReal) := by
  let δ : ℝ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hδt : 0 < t - δ := by dsimp [δ]; linarith
  have hft_eq : P.realOperator (t - δ) (f δ) = f t :=
    hdiff.semigroup_evolve hδ (by dsimp [δ]; linarith)
  have hraw := ProbabilityTheory.limsup_slope_left_entropy_realOperator_le
    hdiff.isSelfAdjoint hdiff.isMarkov (hdiff.density_mem_domain hδ) (hdiff.density_nonneg hδ)
    (half_time_log_integrable hdiff hδ) hδt (hft_eq ▸ hdiff.density_pos ht)
    (hft_eq ▸ ProbabilityTheory.coeFn_logRealLp (hdiff.log_memLp ht))
  have hshift := limsup_shift_left (show δ < t by dsimp [δ]; linarith)
    (fun s : ℝ ↦ (((ent μ (f s) - ent μ (f t)) / (s - t) : ℝ) : EReal))
    (fun r : ℝ ↦
      (((μ.entropy (P.realOperator r (f δ)) - μ.entropy (P.realOperator (t - δ) (f δ))) /
        (r - (t - δ)) : ℝ) : EReal))
    (fun s hs ↦ by
      rw [ent_def, ent_def, hdiff.semigroup_evolve hδ hs.1.le, hft_eq, sub_sub_sub_cancel_right])
  have hgen_eq :
      (P.generator ⟨P.realOperator (t - δ) (f δ),
        P.generator_domain.symm ▸ P.realOperator_mem_domain (hdiff.density_mem_domain hδ)⟩ :
        Lp ℝ 2 μ) =
      (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ : Lp ℝ 2 μ) := by
    congr 1; exact Subtype.ext hft_eq
  rw [hgen_eq] at hraw
  rw [hshift]
  exact hraw.trans_eq (congrArg (fun u : Lp ℝ 2 μ ↦
    ((⟪ProbabilityTheory.logRealLp μ u,
        (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
          Lp ℝ 2 μ)⟫_ℝ : ℝ) : EReal)) hft_eq)

/-- **Lemma `lm:diff` (Information-theoretic differential inequality, left-Dini `EReal` form,
`draft.tex`, Section 2)**: for any non-negatively curved diffusion starting from a deterministic
state and any $t > 0$,
$\limsup_{s \to t^-} \frac{\mathrm{Ent}(X_s) - \mathrm{Ent}(X_t)}{s - t} \le
-\frac{\mathrm{Varent}(X_t)}{2 t}$. -/
theorem limsup_slope_left_ent_le {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {t : ℝ} (ht : 0 < t) :
    Filter.limsup (fun s : ℝ ↦
        (((ent μ (f s) - ent μ (f t)) / (s - t) : ℝ) : EReal))
      (nhdsWithin t (Set.Iio t)) ≤
      ((-varent μ (f t) / (2 * t) : ℝ) : EReal) := by
  have hloc := local_poincare hdiff ht
  have hdiss := integral_mul_l2CarreDuChamp_log_eq_neg_inner_generator hdiff ht
  have hbound : ⟪ProbabilityTheory.logRealLp μ (f t),
      (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
        Lp ℝ 2 μ)⟫_ℝ ≤ -varent μ (f t) / (2 * t) := by
    rw [le_div_iff₀ (mul_pos two_pos ht)]
    nlinarith
  exact (limsup_slope_left_ent_le_inner hdiff ht).trans (EReal.coe_le_coe_iff.mpr hbound)

/-- **Lemma `lm:diff` (Classical `HasDerivAt` version, `draft.tex`, Section 2)**:
when $s \mapsto \log f_s$ is continuous in $L^2(\mu)$ at $t > 0$, $s \mapsto \mathrm{Ent}(X_s)$ is
differentiable at $t$ with derivative $\langle \log f_t, L f_t \rangle_{L^2(\mu)} \le
-\frac{\mathrm{Varent}(X_t)}{2 t}$. -/
theorem hasDerivAt_ent {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {t : ℝ} (ht : 0 < t)
    (hcont_log : ContinuousAt (fun s : ℝ ↦ ProbabilityTheory.logRealLp μ (f s)) t) :
    HasDerivAt (fun s : ℝ ↦ ent μ (f s))
      ⟪ProbabilityTheory.logRealLp μ (f t),
        (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
          Lp ℝ 2 μ)⟫_ℝ t ∧
      ⟪ProbabilityTheory.logRealLp μ (f t),
        (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
          Lp ℝ 2 μ)⟫_ℝ ≤ -varent μ (f t) / (2 * t) := by
  let δ : ℝ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hδt : 0 < t - δ := by dsimp [δ]; linarith
  have hft_eq : P.realOperator (t - δ) (f δ) = f t :=
    hdiff.semigroup_evolve hδ (by dsimp [δ]; linarith)
  have hpos_nhds : ∀ᶠ r in 𝓝 (t - δ), ∀ᵐ x ∂μ, 0 < P.realOperator r (f δ) x := by
    have hev : ∀ᶠ s in 𝓝 t, δ < s := Ioi_mem_nhds (by dsimp [δ]; linarith)
    have hmap : Filter.map (fun s : ℝ ↦ s - δ) (𝓝 t) = 𝓝 (t - δ) :=
      (Homeomorph.subRight δ).map_nhds_eq t
    rw [← hmap, Filter.eventually_map]
    filter_upwards [hev] with s hs
    rw [hdiff.semigroup_evolve hδ hs.le]
    exact hdiff.density_pos (hδ.trans hs)
  have hmem_nhds : ∀ᶠ r in 𝓝 (t - δ),
      MemLp (fun x ↦ Real.log (P.realOperator r (f δ) x)) 2 μ := by
    have hev : ∀ᶠ s in 𝓝 t, δ < s := Ioi_mem_nhds (by dsimp [δ]; linarith)
    have hmap : Filter.map (fun s : ℝ ↦ s - δ) (𝓝 t) = 𝓝 (t - δ) :=
      (Homeomorph.subRight δ).map_nhds_eq t
    rw [← hmap, Filter.eventually_map]
    filter_upwards [hev] with s hs
    rw [hdiff.semigroup_evolve hδ hs.le]
    exact hdiff.log_memLp (hδ.trans hs)
  have hcont_r : ContinuousAt (fun r : ℝ ↦
      ProbabilityTheory.logRealLp μ (P.realOperator r (f δ))) (t - δ) := by
    have hφ : ContinuousAt (fun r : ℝ ↦ r + δ) (t - δ) :=
      continuousAt_id.add continuousAt_const
    have hcomp : ContinuousAt (fun r : ℝ ↦ ProbabilityTheory.logRealLp μ (f (r + δ))) (t - δ) :=
      (sub_add_cancel t δ ▸ hcont_log.tendsto).comp hφ.tendsto
    refine hcomp.congr ?_
    filter_upwards [Ioi_mem_nhds hδt] with r hr
    rw [Set.mem_Ioi] at hr
    have h1 := hdiff.semigroup_evolve hδ (by linarith : δ ≤ r + δ)
    rw [add_sub_cancel_right] at h1
    rw [h1]
  have hd_r := ProbabilityTheory.hasDerivAt_entropy_realOperator
    hdiff.isSelfAdjoint hdiff.isMarkov (hdiff.density_mem_domain hδ) (hdiff.density_nonneg hδ)
    (half_time_log_integrable hdiff hδ) hδt hpos_nhds hmem_nhds hcont_r
  have hshift : HasDerivAt (fun s : ℝ ↦ ent μ (f s))
      ⟪ProbabilityTheory.logRealLp μ (P.realOperator (t - δ) (f δ)),
        (P.generator ⟨P.realOperator (t - δ) (f δ),
          P.generator_domain.symm ▸ P.realOperator_mem_domain (hdiff.density_mem_domain hδ)⟩ :
          Lp ℝ 2 μ)⟫_ℝ t := by
    have hcomp := hd_r.comp t ((hasDerivAt_id t).sub_const δ)
    rw [mul_one] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show δ < t by dsimp [δ]; linarith)] with s hs
    dsimp only [Function.comp_def, id_eq]
    rw [ent_def, hdiff.semigroup_evolve hδ hs.le]
  have hgen_eq :
      (P.generator ⟨P.realOperator (t - δ) (f δ),
        P.generator_domain.symm ▸ P.realOperator_mem_domain (hdiff.density_mem_domain hδ)⟩ :
        Lp ℝ 2 μ) =
      (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ : Lp ℝ 2 μ) := by
    congr 1; exact Subtype.ext hft_eq
  have hinner_eq :
      ⟪ProbabilityTheory.logRealLp μ (P.realOperator (t - δ) (f δ)),
        (P.generator ⟨P.realOperator (t - δ) (f δ),
          P.generator_domain.symm ▸ P.realOperator_mem_domain (hdiff.density_mem_domain hδ)⟩ :
          Lp ℝ 2 μ)⟫_ℝ =
      ⟪ProbabilityTheory.logRealLp μ (f t),
        (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht⟩ :
          Lp ℝ 2 μ)⟫_ℝ := by
    rw [hgen_eq, hft_eq]
  rw [hinner_eq] at hshift
  have hloc := local_poincare hdiff ht
  have hdiss := integral_mul_l2CarreDuChamp_log_eq_neg_inner_generator hdiff ht
  refine ⟨hshift, ?_⟩
  rw [le_div_iff₀ (mul_pos two_pos ht)]
  nlinarith

/-- **Closed differential inequality `(diff)` (`draft.tex`, line 304)**:
for $\varepsilon \in (0, 1)$ and $t > \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$ with
$\varepsilon \, \mathrm{Ent}(X_t) > 1$,
$\limsup_{s \to t^-} \frac{\mathrm{Ent}(X_s) - \mathrm{Ent}(X_t)}{s - t} \le
-\frac{(\varepsilon \, \mathrm{Ent}(X_t) - 1)^2}{2 t}$. -/
theorem limsup_slope_left_ent_le_sq {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht0_lt : tmix μ f (1 - ε) < t) (hent_gt : 1 < ε * ent μ (f t)) :
    Filter.limsup (fun s : ℝ ↦
        (((ent μ (f s) - ent μ (f t)) / (s - t) : ℝ) : EReal))
      (nhdsWithin t (Set.Iio t)) ≤
      ((-((ε * ent μ (f t) - 1) ^ 2) / (2 * t) : ℝ) : EReal) := by
  have ht_pos : 0 < t := (tmix_nonneg μ f (1 - ε)).trans_lt ht0_lt
  obtain ⟨_, _, hft_sq⟩ := hdiff.density_sq_mem_domain ht_pos
  obtain ⟨_, hft_log2⟩ := integrable_mul_log_and_sq_of_sq_memLp
    (hdiff.density_nonneg ht_pos) hft_sq
  have htv_le := tvProfile_le_one_sub_of_tmix_lt hdiff.isSelfAdjoint hdiff.isMarkov hlam hgap
    hdiff.density_nonneg hdiff.density_integral_one
    (fun {s} hs ↦ (integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg hs)
      (hdiff.density_sq_mem_domain hs).choose_spec.2).1)
    hdiff.semigroup_evolve hε0 hε1 ht0_lt
  rw [tvProfile_def] at htv_le
  have htv_lt1 : tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))) μ < 1 := by linarith
  have hpinsker := lm_pinsker μ (hdiff.density_nonneg ht_pos)
    (integrable_of_lp2 μ _) (hdiff.density_integral_one ht_pos) hft_log2 htv_lt1
  have hent_le : ent μ (f t) ≤ (1 + Real.sqrt (varent μ (f t))) / ε :=
    hpinsker.trans (div_le_div_of_nonneg_left (by positivity) hε0 (by linarith))
  have hsq_le : (ε * ent μ (f t) - 1) ^ 2 ≤ varent μ (f t) := by
    have hmul : ε * ent μ (f t) ≤ 1 + Real.sqrt (varent μ (f t)) :=
      (le_div_iff₀' hε0).mp hent_le
    have hvar_nn : 0 ≤ varent μ (f t) := by
      rw [varent_def]; exact InformationTheory.densityVarentropy_nonneg μ _
    exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans_eq (Real.sq_sqrt hvar_nn)
  have hdiff_le := limsup_slope_left_ent_le hdiff ht_pos
  have hrhs : ((-varent μ (f t) / (2 * t) : ℝ) : EReal) ≤
      ((-((ε * ent μ (f t) - 1) ^ 2) / (2 * t) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (by linarith) (mul_pos two_pos ht_pos).le)
  exact hdiff_le.trans hrhs

/-- **Positive-curvature differential inequality (`draft.tex`, line 331)**:
for a positively curved diffusion with curvature $\kappa > 0$, $\varepsilon \in (0, 1)$, and
$t > \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$ with $\varepsilon \, \mathrm{Ent}(X_t) > 1$,
$\limsup_{s \to t^-} \frac{\mathrm{Ent}(X_s) - \mathrm{Ent}(X_t)}{s - t} \le
-\kappa (\varepsilon \, \mathrm{Ent}(X_t) - 1)^2$. -/
theorem limsup_slope_left_ent_le_sq_pos {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} {κ : ℝ} (hdiff : IsPositivelyCurvedDiffusion μ P f κ)
    {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht0_lt : tmix μ f (1 - ε) < t) (hent_gt : 1 < ε * ent μ (f t)) :
    Filter.limsup (fun s : ℝ ↦
        (((ent μ (f s) - ent μ (f t)) / (s - t) : ℝ) : EReal))
      (nhdsWithin t (Set.Iio t)) ≤
      ((-κ * (ε * ent μ (f t) - 1) ^ 2 : ℝ) : EReal) := by
  have hκ := hdiff.curvature_pos
  have hgap := hdiff.isSpectralGap
  have ht_pos : 0 < t := (tmix_nonneg μ f (1 - ε)).trans_lt ht0_lt
  obtain ⟨_, _, hft_sq⟩ := hdiff.density_sq_mem_domain ht_pos
  obtain ⟨_, hft_log2⟩ := integrable_mul_log_and_sq_of_sq_memLp
    (hdiff.density_nonneg ht_pos) hft_sq
  have htv_le := tvProfile_le_one_sub_of_tmix_lt hdiff.isSelfAdjoint hdiff.isMarkov hκ hgap
    hdiff.density_nonneg hdiff.density_integral_one
    (fun {s} hs ↦ (integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg hs)
      (hdiff.density_sq_mem_domain hs).choose_spec.2).1)
    hdiff.semigroup_evolve hε0 hε1 ht0_lt
  rw [tvProfile_def] at htv_le
  have htv_lt1 : tvDistProb (μ.withDensity (fun x ↦ ENNReal.ofReal (f t x))) μ < 1 := by linarith
  have hpinsker := lm_pinsker μ (hdiff.density_nonneg ht_pos)
    (integrable_of_lp2 μ _) (hdiff.density_integral_one ht_pos) hft_log2 htv_lt1
  have hent_le : ent μ (f t) ≤ (1 + Real.sqrt (varent μ (f t))) / ε :=
    hpinsker.trans (div_le_div_of_nonneg_left (by positivity) hε0 (by linarith))
  have hsq_le : (ε * ent μ (f t) - 1) ^ 2 ≤ varent μ (f t) := by
    have hmul : ε * ent μ (f t) ≤ 1 + Real.sqrt (varent μ (f t)) :=
      (le_div_iff₀' hε0).mp hent_le
    have hvar_nn : 0 ≤ varent μ (f t) := by
      rw [varent_def]; exact InformationTheory.densityVarentropy_nonneg μ _
    exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans_eq (Real.sq_sqrt hvar_nn)
  have hunif := uniform_poincare hdiff ht_pos
  have hdiss := integral_mul_l2CarreDuChamp_log_eq_neg_inner_generator
    hdiff.toIsNonnegCurvedDiffusion ht_pos
  have hinner_le : ⟪ProbabilityTheory.logRealLp μ (f t),
      (P.generator ⟨f t, P.generator_domain.symm ▸ hdiff.density_mem_domain ht_pos⟩ :
        Lp ℝ 2 μ)⟫_ℝ ≤ -κ * (ε * ent μ (f t) - 1) ^ 2 := by
    have h1 : κ * varent μ (f t) ≤ ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
        (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ := by
      have hm := mul_le_mul_of_nonneg_left hunif hκ.le
      have hc : κ * ((1 / κ) * ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
          (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ) =
          ∫ x, f t x * ProbabilityTheory.l2CarreDuChamp P
            (ProbabilityTheory.logRealLp μ (f t)) (ProbabilityTheory.logRealLp μ (f t)) x ∂μ := by
        field_simp [hκ.ne']
      linarith
    nlinarith
  exact (limsup_slope_left_ent_le_inner hdiff.toIsNonnegCurvedDiffusion ht_pos).trans
    (EReal.coe_le_coe_iff.mpr hinner_le)

end EntropyDifferentialInequality

end Papers.arxiv_2501_01304
