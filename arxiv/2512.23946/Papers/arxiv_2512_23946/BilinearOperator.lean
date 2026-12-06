module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.CriticalViscosity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shifted Bilinear Form $\mathcal{B}_\nu$, Coercivity, and Operator $Y_\nu$

Formalizes the shifted bilinear form $\mathcal{B}_\nu = -\mathcal{B}_k + \nu Q_k$
(`shiftedBilinearForm`, `\eqref{BilinearForm}`, Prop. 3.1(i)–(ii) `\label{PropOpe_P}`), its
coercivity and continuity on $\tilde{H}^2((-1, 1))$ for $\nu \ge \mathrm{shiftedBilinearShift}$,
the shifted fourth-order operator $Y_\nu\phi = \nu(k^2\phi - \phi'') +
\mu(\phi^{(4)} - 2k^2\phi'' + k^4\phi)$ (`opYnu`), and $Q_k\phi = -\phi'' + k^2\phi$
(Prop. 3.2 `\label{PropOpe_S}`), proving all Sobolev trace, Poincaré, and IBP bounds from
`TauCeti` under standard Lean axioms.

## Main declarations

* Sobolev estimates (`H2ZeroSlab.deriv_trace_sq_le`, `H2ZeroSlab.norm_sq_eq_integral`,
  `H2ZeroSlab.integral_deriv_sq_le_four_mul_integral_deriv2_sq`, `H4Slab.toH2Zero`).
* Forms & operators (`navierBilinearForm`, `dirichletForm`, `shiftedBilinearForm`,
  `exists_coercive_shiftedBilinearForm`, `exists_bounded_shiftedBilinearForm`, `opQ`,
  `navierBilinearForm_eq_fourthOrder_of_bc`, `opYnu`, `shiftedBilinearForm_eq_opYnu_of_bc`).

## References

* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, `Navier-revision.tex`
  (`arXiv:2512.23946v2`), Proposition 3.1 (`\label{PropOpe_P}`, `\eqref{BilinearForm}`) and
  Proposition 3.2 (`\label{PropOpe_S}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2512_23946

open MeasureTheory Set
open scoped Interval

/-! ### 1D Sobolev estimates on `H2ZeroSlab` and embedding `H4Slab.toH2Zero` -/

private lemma int_slab_eq_ii {f : ℝ → ℝ} :
    (∫ x, f x ∂slabMeasure1D) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo]
private lemma ii_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[slabMeasure1D] g) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in (-1 : ℝ)..1, g x := by
  rw [← int_slab_eq_ii, ← int_slab_eq_ii]; exact integral_congr_ae h
private lemma lp_sq_eq_ii (u : L2Slab1D) {f : ℝ → ℝ}
    (hf : f =ᵐ[slabMeasure1D] (u : ℝ → ℝ)) : ‖u‖ ^ 2 = ∫ x in (-1 : ℝ)..1, (f x) ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, int_slab_eq_ii]
  exact ii_congr_ae <| by filter_upwards [hf] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
private lemma ii_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable f volume (-1) 1 := hf.intervalIntegrable_of_Icc neg_one_lt_one_slab.le
private lemma ii_uIcc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ContinuousOn f [[-1, 1]] := by rwa [uIcc_of_le neg_one_lt_one_slab.le]
private lemma ii_mul {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) : IntervalIntegrable (fun x : ℝ ↦ f x * g x)
      volume (-1) 1 := by simpa only [Pi.mul_def] using ii_Icc (hf.mul hg)
private lemma ii_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x : ℝ ↦ (f x) ^ 2) volume (-1) 1 := by
  simpa only [Pi.pow_def] using ii_Icc (hf.pow 2)
private lemma ii_mul3 (c : ℝ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) : IntervalIntegrable (fun x : ℝ ↦ c * f x * g x)
      volume (-1) 1 := by simpa only [mul_assoc] using (ii_mul hf hg).const_mul c
private lemma ii_d2 (ϑ : H2ZeroSlab) : IntervalIntegrable (ϑ.deriv2Lp : ℝ → ℝ) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le).mpr
    ((Lp.memLp ϑ.deriv2Lp).integrable one_le_two)
private lemma ii_d2_sq (ϑ : H2ZeroSlab) :
    IntervalIntegrable (fun x : ℝ ↦ ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) volume (-1) 1 := by
  have h2 : Integrable (fun x : ℝ ↦ ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) slabMeasure1D := by
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp ϑ.deriv2Lp).integrable_norm_rpow (by norm_num) (by norm_num)
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le]
private lemma ii_d2_mul (ϑ ϱ : H2ZeroSlab) : IntervalIntegrable
    (fun x : ℝ ↦ (ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le]
  exact ((Lp.memLp ϑ.deriv2Lp).mul (Lp.memLp ϱ.deriv2Lp)).integrable le_rfl
private lemma uIcc_sub_Icc {c b : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    uIcc c b ⊆ Icc (-1 : ℝ) 1 := (uIcc_subset_uIcc (Icc_subset_uIcc hc)
  (Icc_subset_uIcc hb)).trans (uIcc_of_le neg_one_lt_one_slab.le).subset
private lemma ii_self_sq (f : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, f x * f x = ∫ x in (-1 : ℝ)..1, (f x) ^ 2 :=
  intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma ii_sq_nn (f : ℝ → ℝ) : 0 ≤ ∫ x in (-1 : ℝ)..1, (f x) ^ 2 :=
  intervalIntegral.integral_nonneg neg_one_lt_one_slab.le fun _ _ ↦ sq_nonneg _
private lemma h2_int_deriv_zero (ϑ : H2ZeroSlab) : ∫ x in (-1 : ℝ)..1, ϑ.deriv x = 0 := by
  rw [ii_congr_ae ϑ.deriv_ae_eq_derivLp]; exact H1ZeroSlab.integral_deriv_eq_zero ϑ.toH1
private lemma toH1_coe_eq (u : H2ZeroSlab) : u.toH1.1 = TauCeti.Wkp.lowerOrder 1 u.1 := by
  rw [← TauCeti.Wkp.firstOrder_one u.1]
  refine TauCeti.W1p.intervalRepresentativeL_injective neg_one_lt_one_slab ?_
  rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.firstOrder 1 u.1), H1ZeroSlab.val_ae_eq_value u.toH1,
    H2ZeroSlab.val_ae_eq_value u] with x hx1 hx2 hx3
  rw [H2ZeroSlab.val_def] at hx3; rw [TauCeti.Wkp.value_firstOrder 1 u.1] at hx1
  exact (hx2.symm.trans hx3).trans hx1
private def repD1 (θ : H2ZeroSlab) (t : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab (TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1)
    (projIcc (-1) 1 neg_one_lt_one_slab.le t)
private lemma h2_deriv_ac_deriv (θ : H2ZeroSlab) {c b : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    (∀ t ∈ Icc (-1 : ℝ) 1, repD1 θ t = θ.deriv t) ∧
      AbsolutelyContinuousOnInterval (repD1 θ) c b ∧
      ∀ᵐ t, t ∈ uIoc c b → HasDerivAt (repD1 θ) ((θ.deriv2Lp : ℝ → ℝ) t) t := by
  let w := TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1
  refine ⟨fun t ht ↦ by dsimp [repD1]; rw [projIcc_of_mem neg_one_lt_one_slab.le ht,
      θ.deriv_of_mem ht], ?_, ?_⟩
  · exact (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
      neg_one_lt_one_slab w).mono (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hb))
  · filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL neg_one_lt_one_slab w] with
      t ht hm
    rw [θ.deriv2Lp_def]; apply ht; rw [uIoc_of_le neg_one_lt_one_slab.le]
    exact ⟨(le_min hc.1 hb.1).trans_lt hm.1, hm.2.trans (max_le hc.2 hb.2)⟩
private lemma ibp_deriv2_on (θ : H2ZeroSlab) {f f' : ℝ → ℝ} {c b : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hAC : AbsolutelyContinuousOnInterval f c b)
    (hD : ∀ᵐ t, t ∈ uIoc c b → HasDerivAt f (f' t) t) :
    ∫ t in c..b, f t * (θ.deriv2Lp : ℝ → ℝ) t =
      f b * θ.deriv b - f c * θ.deriv c - ∫ t in c..b, f' t * θ.deriv t := by
  obtain ⟨hG, hAC2, hD2⟩ := h2_deriv_ac_deriv θ hc hb
  have hibp := hAC.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC2 hD hD2
  have hRHS : ∫ t in c..b, f' t * repD1 θ t = ∫ t in c..b, f' t * θ.deriv t :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hG t (uIcc_sub_Icc hc hb ht)]
  rwa [hRHS, hG b hb, hG c hc] at hibp
private lemma deriv_sq_sub_eq (ϑ : H2ZeroSlab) {c b : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    ϑ.deriv b ^ 2 - ϑ.deriv c ^ 2 = 2 * ∫ t in c..b, ϑ.deriv t * (ϑ.deriv2Lp : ℝ → ℝ) t := by
  obtain ⟨hF, hAC, hD⟩ := h2_deriv_ac_deriv ϑ hc hb
  have hibp := ibp_deriv2_on ϑ hc hb hAC hD
  rw [intervalIntegral.integral_congr (g := fun t ↦ ϑ.deriv t * (ϑ.deriv2Lp : ℝ → ℝ) t)
      (fun t ht ↦ by rw [hF t (uIcc_sub_Icc hc hb ht)]),
    intervalIntegral.integral_congr (g := fun t ↦ ϑ.deriv t * (ϑ.deriv2Lp : ℝ → ℝ) t)
      (fun _ _ ↦ mul_comm _ _), hF b hb, hF c hc] at hibp
  linarith
private lemma abs_int_sub_le {f : ℝ → ℝ} {c b : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (hf : IntervalIntegrable f volume (-1) 1) :
    |∫ t in c..b, f t| ≤ ∫ t in (-1 : ℝ)..1, |f t| := by
  wlog h : c ≤ b generalizing c b
  · rw [intervalIntegral.integral_symm, abs_neg]; exact this hb hc (le_of_not_ge h)
  exact (by simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := f) (a := c) (b := b) h :
      |∫ t in c..b, f t| ≤ ∫ t in c..b, |f t|).trans
    (intervalIntegral.integral_mono_interval hc.1 h hb.2 (.of_forall fun _ ↦ abs_nonneg _) hf.abs)

/-- Boundary derivative trace inequality on `H2ZeroSlab`. -/
theorem H2ZeroSlab.deriv_trace_sq_le (ϑ : H2ZeroSlab) {ε : ℝ} (hε : 0 < ε) :
    ϑ.deriv 1 ^ 2 + ϑ.deriv (-1) ^ 2 ≤ ε * (∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) +
      (1 + 4 / ε) * ∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2 := by
  obtain ⟨c, hc, hc_m⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ (ϑ.continuousOn_deriv.pow 2)
  have hmin := intervalIntegral.integral_mono_on neg_one_lt_one_slab.le
    intervalIntegrable_const (ii_sq ϑ.continuousOn_deriv) fun _ hx ↦ hc_m hx
  simp only [Pi.pow_apply, intervalIntegral.integral_const, smul_eq_mul] at hmin
  have hii : IntervalIntegrable (fun t : ℝ ↦ ϑ.deriv t * (ϑ.deriv2Lp : ℝ → ℝ) t) volume (-1) 1 :=
    (ii_d2 ϑ).continuousOn_mul (ii_uIcc ϑ.continuousOn_deriv)
  have h1 := deriv_sq_sub_eq ϑ hc (b := 1) (by norm_num)
  have hm1 := deriv_sq_sub_eq ϑ hc (b := -1) (by norm_num)
  have hb1 := (abs_le.mp (abs_int_sub_le hc (b := 1) (by norm_num) hii)).2
  have hbm1 := (abs_le.mp (abs_int_sub_le hc (b := -1) (by norm_num) hii)).2
  have h1i := (ii_d2_sq ϑ).const_mul ε; have h2i := (ii_sq ϑ.continuousOn_deriv).const_mul (4 / ε)
  have hyoung : 4 * ∫ x in (-1 : ℝ)..1, |ϑ.deriv x * (ϑ.deriv2Lp : ℝ → ℝ) x| ≤
      ε * (∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) +
        (4 / ε) * ∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul ε,
      ← intervalIntegral.integral_const_mul (4 / ε), ← intervalIntegral.integral_add h1i h2i]
    refine intervalIntegral.integral_mono_on neg_one_lt_one_slab.le (hii.abs.const_mul 4)
      (h1i.add h2i) fun t _ ↦ le_of_mul_le_mul_left ?_ hε
    rw [abs_mul, mul_add, show ε * ((4 / ε) * (ϑ.deriv t) ^ 2) = 4 * (ϑ.deriv t) ^ 2 by
        field_simp [hε.ne'], ← sq_abs ((ϑ.deriv2Lp : ℝ → ℝ) t), ← sq_abs (ϑ.deriv t)]
    nlinarith [sq_nonneg (ε * |(ϑ.deriv2Lp : ℝ → ℝ) t| - 2 * |ϑ.deriv t|)]
  rw [add_mul, one_mul]; linarith

/-- One-dimensional Poincaré inequality for first derivatives on `H2ZeroSlab`. -/
theorem H2ZeroSlab.integral_deriv_sq_le_four_mul_integral_deriv2_sq (ϑ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2 ≤
      4 * ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2 := by
  have hdi := ii_Icc ϑ.continuousOn_deriv
  obtain ⟨a, ha, ha_m⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ ϑ.continuousOn_deriv
  obtain ⟨b, hb, hb_m⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ ϑ.continuousOn_deriv
  have ha_le := intervalIntegral.integral_mono_on neg_one_lt_one_slab.le
    intervalIntegrable_const hdi fun _ hx ↦ ha_m hx
  have hb_ge := intervalIntegral.integral_mono_on neg_one_lt_one_slab.le
    hdi intervalIntegrable_const fun _ hx ↦ hb_m hx
  rw [intervalIntegral.integral_const, smul_eq_mul, h2_int_deriv_zero] at ha_le hb_ge
  obtain ⟨x₀, hx₀_u, hx₀_eq⟩ := intermediate_value_uIcc
    (ϑ.continuousOn_deriv.mono (uIcc_sub_Icc ha hb))
    (Icc_subset_uIcc (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (ϑ.deriv a) (ϑ.deriv b)))
  have hx₀ := uIcc_sub_Icc ha hb hx₀_u
  set I1 := ∫ t in (-1 : ℝ)..1, |(ϑ.deriv2Lp : ℝ → ℝ) t|
  set I2 := ∫ t in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) t) ^ 2
  have hI1_sq : I1 ^ 2 ≤ 2 * I2 := by
    have hnn := ii_sq_nn fun t ↦ |(ϑ.deriv2Lp : ℝ → ℝ) t| - I1 / 2
    rw [show (fun t : ℝ ↦ (|(ϑ.deriv2Lp : ℝ → ℝ) t| - I1 / 2) ^ 2) = fun t : ℝ ↦
          (((ϑ.deriv2Lp : ℝ → ℝ) t) ^ 2 - I1 * |(ϑ.deriv2Lp : ℝ → ℝ) t|) + (I1 / 2) ^ 2 by
        ext t; rw [sub_sq, sq_abs]; ring,
      intervalIntegral.integral_add ((ii_d2_sq ϑ).sub ((ii_d2 ϑ).abs.const_mul I1))
        intervalIntegrable_const, intervalIntegral.integral_sub (ii_d2_sq ϑ)
        ((ii_d2 ϑ).abs.const_mul I1), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn; linarith
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, (ϑ.deriv x) ^ 2 ≤ 2 * I2 := fun x hx ↦ by
    have hsub := ϑ.integral_deriv2_eq_deriv_sub hx₀ hx; rw [hx₀_eq, sub_zero] at hsub
    exact ((pow_le_pow_left₀ (abs_nonneg _) (hsub ▸ abs_int_sub_le hx₀ hx (ii_d2 ϑ)) 2).trans_eq'
      (sq_abs (ϑ.deriv x))).trans hI1_sq
  have hfin := intervalIntegral.integral_mono_on neg_one_lt_one_slab.le
    (ii_sq ϑ.continuousOn_deriv) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hfin; linarith

/-- Exact $H^2((-1, 1))$ squared-norm formula on `H2ZeroSlab`. -/
theorem H2ZeroSlab.norm_sq_eq_integral (ϑ : H2ZeroSlab) :
    ‖(ϑ : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ^ 2 =
      (∫ x in (-1 : ℝ)..1, (ϑ.val x) ^ 2) + (∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2) +
        (∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) := by
  have hn2 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 ϑ.1
  have hn1 : ‖TauCeti.Wkp.lowerOrder 1 ϑ.1‖ ^ 2 =
      ‖TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 ϑ.1)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ϑ.1)‖ ^ 2 := by
    simpa [TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.iteratedGradient_zero] using
      TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
        (TauCeti.Wkp.lowerOrder 1 ϑ.1)
  have hv_sq : ‖TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 ϑ.1)‖ ^ 2 =
      ∫ x in (-1 : ℝ)..1, (ϑ.val x) ^ 2 := by
    rw [← TauCeti.Wkp.firstOrder_one ϑ.1, TauCeti.Wkp.value_firstOrder 1 ϑ.1]
    exact lp_sq_eq_ii _ ϑ.val_ae_eq_value
  have hd1_sq : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ϑ.1)‖ ^ 2 =
      ∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2 := by
    rw [← toH1_coe_eq ϑ, ← H1ZeroSlab.derivLp_def ϑ.toH1]
    exact lp_sq_eq_ii _ ϑ.deriv_ae_eq_derivLp
  have hd2_sq : ‖TauCeti.Wkp.iteratedGradient 1 ϑ.1‖ ^ 2 =
      ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    change (∫ x, ‖(TauCeti.Wkp.iteratedGradient 1 ϑ.1 : ℝ → ℝ →L[ℝ] ℝ) x‖ ^ 2 ∂slabMeasure1D) = _
    rw [int_slab_eq_ii]; refine ii_congr_ae ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae ϑ.1] with x hx
    have hclm : ‖TauCeti.Wkp.iteratedGradient 1 ϑ.1 x‖ =
        |TauCeti.Wkp.iteratedGradient 1 ϑ.1 x 1| := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
        have hv : TauCeti.Wkp.iteratedGradient 1 ϑ.1 x v =
            v * TauCeti.Wkp.iteratedGradient 1 ϑ.1 x 1 := by
          simpa [smul_eq_mul, mul_one] using map_smul (TauCeti.Wkp.iteratedGradient 1 ϑ.1 x) v 1
        rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
      (by simpa using (TauCeti.Wkp.iteratedGradient 1 ϑ.1 x).le_opNorm 1)
    rw [hclm, sq_abs, ← hx, ← ϑ.deriv2Lp_def]
  rw [hn2, hn1, hv_sq, hd1_sq, hd2_sq, add_assoc]

/-- $H^2$ Poincaré bound $\|\vartheta\|_{H^2}^2 \le 13 \int_{-1}^1 (\vartheta'')^2$. -/
theorem H2ZeroSlab.norm_sq_le_thirteen_mul_integral_deriv2_sq (ϑ : H2ZeroSlab) :
    ‖(ϑ : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ^ 2 ≤
      13 * ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2 := by
  have hval := H1ZeroSlab.integral_sq_le_two_mul_integral_deriv_sq ϑ.toH1
  simp only [← H2ZeroSlab.val_def] at hval
  rw [ii_congr_ae (by filter_upwards [ϑ.deriv_ae_eq_derivLp] with x hx; rw [hx] :
    (fun x ↦ ((H1ZeroSlab.derivLp ϑ.toH1 : ℝ → ℝ) x) ^ 2) =ᵐ[slabMeasure1D]
      fun x ↦ (ϑ.deriv x) ^ 2)] at hval
  linarith [ϑ.norm_sq_eq_integral, ϑ.integral_deriv_sq_le_four_mul_integral_deriv2_sq]

/-- Embed $\phi \in H^4((-1, 1))$ with $\phi(\pm 1) = 0$ into `H2ZeroSlab`. -/
def H4Slab.toH2Zero (ϕ : H4Slab) (_hm1 : ϕ.val (-1) = 0) (_h1 : ϕ.val 1 = 0) : H2ZeroSlab :=
  H2ZeroSlab.ofDeriv2Lp (((memLp_two_iff_integrable_sq ((ϕ.continuousOn_d2.mono
    Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
      ((ϕ.continuousOn_d2.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).toLp ϕ.d2)
theorem H4Slab.deriv2Lp_toH2Zero_ae (ϕ : H4Slab) (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0) :
    ((ϕ.toH2Zero hm1 h1).deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] ϕ.d2 := by
  dsimp [H4Slab.toH2Zero]; rw [H2ZeroSlab.deriv2Lp_ofDeriv2Lp]; exact MemLp.coeFn_toLp _
private lemma h4_prim_ids (ϕ : H4Slab) (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0) :
    (∀ x ∈ Icc (-1 : ℝ) 1, H2ZeroSlab.prim1 (ϕ.toH2Zero hm1 h1) x = ϕ.d1 x - ϕ.d1 (-1)) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1,
      H2ZeroSlab.prim2 (ϕ.toH2Zero hm1 h1) x = ϕ.val x - (x + 1) * ϕ.d1 (-1)) := by
  have hp1 : ∀ x ∈ Icc (-1 : ℝ) 1,
      H2ZeroSlab.prim1 (ϕ.toH2Zero hm1 h1) x = ϕ.d1 x - ϕ.d1 (-1) := fun x hx ↦ by
    have hcongr : ∫ t in (-1 : ℝ)..x, ((ϕ.toH2Zero hm1 h1).deriv2Lp : ℝ → ℝ) t =
        ∫ t in (-1 : ℝ)..x, ϕ.d2 t := intervalIntegral.integral_congr_ae <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ϕ.deriv2Lp_toH2Zero_ae hm1 h1),
        volume.ae_ne x] with t ht hne htI
      rw [uIoc_of_le hx.1] at htI; exact ht ⟨htI.1, (lt_of_le_of_ne htI.2 hne).trans_le hx.2⟩
    rw [H2ZeroSlab.prim1_def, hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (ϕ.continuousOn_d1.mono (Icc_subset_Icc_right hx.2))
      (fun _ ht ↦ ϕ.hasDerivAt_d1 ⟨ht.1, ht.2.trans_le hx.2⟩)
      ((ϕ.continuousOn_d2.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  refine ⟨hp1, fun x hx ↦ ?_⟩
  have hd1_ii : IntervalIntegrable ϕ.d1 volume (-1) x :=
    (ϕ.continuousOn_d1.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  rw [H2ZeroSlab.prim2_def, intervalIntegral.integral_congr (g := fun s ↦ ϕ.d1 s - ϕ.d1 (-1))
      (fun s hs ↦ by rw [uIcc_of_le hx.1] at hs; exact hp1 s ⟨hs.1, hs.2.trans hx.2⟩),
    intervalIntegral.integral_sub hd1_ii intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (ϕ.continuousOn_val.mono (Icc_subset_Icc_right hx.2))
      (fun _ hs ↦ ϕ.hasDerivAt_val ⟨hs.1, hs.2.trans_le hx.2⟩) hd1_ii,
    intervalIntegral.integral_const, smul_eq_mul, hm1]; ring
theorem H4Slab.val_toH2Zero (ϕ : H4Slab) (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (ϕ.toH2Zero hm1 h1).val x = ϕ.val x := by
  rcases h4_prim_ids ϕ hm1 h1 with ⟨_, hp2⟩
  rw [H2ZeroSlab.val_apply_of_mem hx, hp2 x hx, hp2 1 (by norm_num), h1]; ring
theorem H4Slab.deriv_toH2Zero (ϕ : H4Slab) (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : (ϕ.toH2Zero hm1 h1).deriv x = ϕ.d1 x := by
  rcases h4_prim_ids ϕ hm1 h1 with ⟨hp1, hp2⟩
  rw [H2ZeroSlab.deriv_apply_of_mem hx, hp1 x hx, hp2 1 (by norm_num), h1]; ring

/-! ### Bilinear forms $\mathcal{B}_k$, Dirichlet form, and shifted coercive form -/

/-- The bilinear form $\mathcal{B}_k$ on $\tilde{H}^2((-1, 1))$ from `\eqref{BilinearForm}`. -/
def navierBilinearForm (k μ : ℝ) (Ξ : ℝ × ℝ) (ϑ ϱ : H2ZeroSlab) : ℝ :=
  Ξ.2 * ϑ.deriv 1 * ϱ.deriv 1 + Ξ.1 * ϑ.deriv (-1) * ϱ.deriv (-1) -
    μ * ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
      2 * k ^ 2 * ϑ.deriv x * ϱ.deriv x + k ^ 4 * ϑ.val x * ϱ.val x)
theorem navierBilinearForm_def (k μ : ℝ) (Ξ : ℝ × ℝ) (ϑ ϱ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ ϑ ϱ =
      Ξ.2 * ϑ.deriv 1 * ϱ.deriv 1 + Ξ.1 * ϑ.deriv (-1) * ϱ.deriv (-1) -
        μ * ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
          2 * k ^ 2 * ϑ.deriv x * ϱ.deriv x + k ^ 4 * ϑ.val x * ϱ.val x) := by rfl
theorem navierBilinearForm_symm (k μ : ℝ) (Ξ : ℝ × ℝ) (ϑ ϱ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ ϑ ϱ = navierBilinearForm k μ Ξ ϱ ϑ := by
  simp only [navierBilinearForm]; rw [intervalIntegral.integral_congr (g := fun x ↦
    (ϱ.deriv2Lp : ℝ → ℝ) x * (ϑ.deriv2Lp : ℝ → ℝ) x + 2 * k ^ 2 * ϱ.deriv x * ϑ.deriv x +
      k ^ 4 * ϱ.val x * ϑ.val x) fun _ _ ↦ by ring]; ring
private lemma h2_bulk_split (k : ℝ) (ϑ ϱ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
        2 * k ^ 2 * ϑ.deriv x * ϱ.deriv x + k ^ 4 * ϑ.val x * ϱ.val x) =
      (∫ x in (-1 : ℝ)..1, (ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x) +
        (2 * k ^ 2) * (∫ x in (-1 : ℝ)..1, ϑ.deriv x * ϱ.deriv x) +
        k ^ 4 * (∫ x in (-1 : ℝ)..1, ϑ.val x * ϱ.val x) := by
  have h2 := (ii_mul ϑ.continuousOn_deriv ϱ.continuousOn_deriv).const_mul (2 * k ^ 2)
  have h3 := (ii_mul ϑ.continuousOn_val ϱ.continuousOn_val).const_mul (k ^ 4)
  rw [← intervalIntegral.integral_const_mul (a := -1) (b := 1) (2 * k ^ 2),
    ← intervalIntegral.integral_const_mul (a := -1) (b := 1) (k ^ 4),
    ← intervalIntegral.integral_add (ii_d2_mul ϑ ϱ) h2,
    ← intervalIntegral.integral_add ((ii_d2_mul ϑ ϱ).add h2) h3]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma ii_nav_bulk (k : ℝ) (u ϱ : H2ZeroSlab) : IntervalIntegrable (fun x : ℝ ↦
    (u.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
      2 * k ^ 2 * u.deriv x * ϱ.deriv x + k ^ 4 * u.val x * ϱ.val x) volume (-1) 1 :=
  ((ii_d2_mul u ϱ).add (ii_mul3 (2 * k ^ 2) u.continuousOn_deriv ϱ.continuousOn_deriv)).add
    (ii_mul3 (k ^ 4) u.continuousOn_val ϱ.continuousOn_val)
theorem navierBilinearForm_add_left (k μ : ℝ) (Ξ : ℝ × ℝ) (ϑ₁ ϑ₂ ϱ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ (ϑ₁ + ϑ₂) ϱ =
      navierBilinearForm k μ Ξ ϑ₁ ϱ + navierBilinearForm k μ Ξ ϑ₂ ϱ := by
  have hbulk : ∫ x in (-1 : ℝ)..1, (((ϑ₁ + ϑ₂).deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
      2 * k ^ 2 * (ϑ₁ + ϑ₂).deriv x * ϱ.deriv x + k ^ 4 * (ϑ₁ + ϑ₂).val x * ϱ.val x) =
      (∫ x in (-1 : ℝ)..1, ((ϑ₁.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
        2 * k ^ 2 * ϑ₁.deriv x * ϱ.deriv x + k ^ 4 * ϑ₁.val x * ϱ.val x)) +
      ∫ x in (-1 : ℝ)..1, ((ϑ₂.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
        2 * k ^ 2 * ϑ₂.deriv x * ϱ.deriv x + k ^ 4 * ϑ₂.val x * ϱ.val x) := by
    rw [← intervalIntegral.integral_add (ii_nav_bulk k ϑ₁ ϱ) (ii_nav_bulk k ϑ₂ ϱ)]
    refine ii_congr_ae ?_; rw [H2ZeroSlab.deriv2Lp_add]
    filter_upwards [Lp.coeFn_add ϑ₁.deriv2Lp ϑ₂.deriv2Lp] with x hx
    rw [hx, Pi.add_apply, H2ZeroSlab.deriv_add, H2ZeroSlab.val_add]; ring
  simp only [navierBilinearForm]; rw [hbulk, H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_add]; ring
theorem navierBilinearForm_smul_left (k μ : ℝ) (Ξ : ℝ × ℝ) (c : ℝ) (ϑ ϱ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ (c • ϑ) ϱ = c * navierBilinearForm k μ Ξ ϑ ϱ := by
  have hbulk : ∫ x in (-1 : ℝ)..1, (((c • ϑ).deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
      2 * k ^ 2 * (c • ϑ).deriv x * ϱ.deriv x + k ^ 4 * (c • ϑ).val x * ϱ.val x) =
      c * ∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x +
        2 * k ^ 2 * ϑ.deriv x * ϱ.deriv x + k ^ 4 * ϑ.val x * ϱ.val x) := by
    rw [← intervalIntegral.integral_const_mul]; refine ii_congr_ae ?_
    rw [H2ZeroSlab.deriv2Lp_smul]; filter_upwards [Lp.coeFn_smul c ϑ.deriv2Lp] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, H2ZeroSlab.deriv_smul, H2ZeroSlab.val_smul]; ring
  simp only [navierBilinearForm]; rw [hbulk, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul]; ring
theorem navierBilinearForm_add_right (k μ : ℝ) (Ξ : ℝ × ℝ) (ϑ ϱ₁ ϱ₂ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ ϑ (ϱ₁ + ϱ₂) =
      navierBilinearForm k μ Ξ ϑ ϱ₁ + navierBilinearForm k μ Ξ ϑ ϱ₂ := by
  rw [navierBilinearForm_symm, navierBilinearForm_add_left,
    navierBilinearForm_symm _ _ _ ϱ₁, navierBilinearForm_symm _ _ _ ϱ₂]
theorem navierBilinearForm_smul_right (k μ : ℝ) (Ξ : ℝ × ℝ) (c : ℝ) (ϑ ϱ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ ϑ (c • ϱ) = c * navierBilinearForm k μ Ξ ϑ ϱ := by
  rw [navierBilinearForm_symm, navierBilinearForm_smul_left, navierBilinearForm_symm]

/-- Dirichlet bilinear form $\langle Q_k \vartheta, \varrho \rangle$ on `H2ZeroSlab`. -/
def dirichletForm (k : ℝ) (ϑ ϱ : H2ZeroSlab) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (ϑ.deriv x * ϱ.deriv x + k ^ 2 * ϑ.val x * ϱ.val x)
theorem dirichletForm_def (k : ℝ) (ϑ ϱ : H2ZeroSlab) : dirichletForm k ϑ ϱ =
    ∫ x in (-1 : ℝ)..1, (ϑ.deriv x * ϱ.deriv x + k ^ 2 * ϑ.val x * ϱ.val x) := by rfl
theorem dirichletForm_symm (k : ℝ) (ϑ ϱ : H2ZeroSlab) :
    dirichletForm k ϑ ϱ = dirichletForm k ϱ ϑ := intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma dirichletForm_split (k : ℝ) (ϑ ϱ : H2ZeroSlab) : dirichletForm k ϑ ϱ =
    (∫ x in (-1 : ℝ)..1, ϑ.deriv x * ϱ.deriv x) +
      k ^ 2 * (∫ x in (-1 : ℝ)..1, ϑ.val x * ϱ.val x) := by
  rw [dirichletForm, ← intervalIntegral.integral_const_mul (a := -1) (b := 1) (k ^ 2),
    ← intervalIntegral.integral_add (ii_mul ϑ.continuousOn_deriv ϱ.continuousOn_deriv)
      ((ii_mul ϑ.continuousOn_val ϱ.continuousOn_val).const_mul (k ^ 2))]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
theorem dirichletForm_add_left (k : ℝ) (ϑ₁ ϑ₂ ϱ : H2ZeroSlab) :
    dirichletForm k (ϑ₁ + ϑ₂) ϱ = dirichletForm k ϑ₁ ϱ + dirichletForm k ϑ₂ ϱ := by
  have hint (u : H2ZeroSlab) := (ii_mul u.continuousOn_deriv ϱ.continuousOn_deriv).add
    (ii_mul3 (k ^ 2) u.continuousOn_val ϱ.continuousOn_val)
  simp only [dirichletForm]; rw [← intervalIntegral.integral_add (hint ϑ₁) (hint ϑ₂)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [H2ZeroSlab.deriv_add, H2ZeroSlab.val_add]; ring
theorem dirichletForm_smul_left (k : ℝ) (c : ℝ) (ϑ ϱ : H2ZeroSlab) :
    dirichletForm k (c • ϑ) ϱ = c * dirichletForm k ϑ ϱ := by
  simp only [dirichletForm]; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [H2ZeroSlab.deriv_smul, H2ZeroSlab.val_smul]; ring
theorem dirichletForm_add_right (k : ℝ) (ϑ ϱ₁ ϱ₂ : H2ZeroSlab) :
    dirichletForm k ϑ (ϱ₁ + ϱ₂) = dirichletForm k ϑ ϱ₁ + dirichletForm k ϑ ϱ₂ := by
  rw [dirichletForm_symm, dirichletForm_add_left,
    dirichletForm_symm k ϱ₁ ϑ, dirichletForm_symm k ϱ₂ ϑ]
theorem dirichletForm_smul_right (k : ℝ) (c : ℝ) (ϑ ϱ : H2ZeroSlab) :
    dirichletForm k ϑ (c • ϱ) = c * dirichletForm k ϑ ϱ := by
  rw [dirichletForm_symm, dirichletForm_smul_left, dirichletForm_symm]
theorem dirichletForm_nonneg (k : ℝ) (ϑ : H2ZeroSlab) : 0 ≤ dirichletForm k ϑ ϑ :=
  intervalIntegral.integral_nonneg neg_one_lt_one_slab.le fun _ _ ↦ by
    rw [← sq, mul_assoc, ← sq]; positivity

/-- Strict positivity of `dirichletForm k ϑ ϑ` on nonzero elements for all $k \in \mathbb{R}$. -/
theorem dirichletForm_pos_of_ne_zero (k : ℝ) {ϑ : H2ZeroSlab} (hϑ : ϑ ≠ 0) :
    0 < dirichletForm k ϑ ϑ := by
  have htoH1_ne : ϑ.toH1 ≠ 0 := fun h0 ↦ hϑ <| Subtype.ext <| TauCeti.Wkp.ext_lowerOrder 1 <| by
    have h1 : (ϑ.toH1 : TauCeti.W1p volume unitIntervalOpens 2) =
        TauCeti.Wkp.firstOrder 1 (0 : TauCeti.Wkp volume unitIntervalOpens 2 2) := by
      rw [h0, Submodule.coe_zero, ← TauCeti.Wkp.firstOrderL_apply 1 0, map_zero]
    exact (toH1_coe_eq ϑ).symm.trans (h1.trans (TauCeti.Wkp.firstOrder_one 0))
  have hnorm_pos : 0 < ‖H1ZeroSlab.derivLp ϑ.toH1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (mt H1ZeroSlab.derivLp_eq_zero_iff.mp htoH1_ne))
  rw [lp_sq_eq_ii _ ϑ.deriv_ae_eq_derivLp] at hnorm_pos
  rw [dirichletForm_split, ii_self_sq _, ii_self_sq _]
  linarith [mul_nonneg (sq_nonneg k) (ii_sq_nn ϑ.val)]

/-- Shifted symmetric bilinear form $-\mathcal{B}_k + M \langle Q_k \cdot, \cdot \rangle$
(`\eqref{BilinearForm}`, Prop. 3.1(i) with shift parameter $\nu = M$). -/
def shiftedBilinearForm (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) (ϑ ϱ : H2ZeroSlab) : ℝ :=
  -navierBilinearForm k μ Ξ ϑ ϱ + M * dirichletForm k ϑ ϱ
theorem shiftedBilinearForm_def (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) (ϑ ϱ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M ϑ ϱ =
      -navierBilinearForm k μ Ξ ϑ ϱ + M * dirichletForm k ϑ ϱ := by rfl
theorem shiftedBilinearForm_symm (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) (ϑ ϱ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M ϑ ϱ = shiftedBilinearForm k μ Ξ M ϱ ϑ := by
  simp only [shiftedBilinearForm, navierBilinearForm_symm, dirichletForm_symm]
theorem shiftedBilinearForm_add_left (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) (ϑ₁ ϑ₂ ϱ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M (ϑ₁ + ϑ₂) ϱ =
      shiftedBilinearForm k μ Ξ M ϑ₁ ϱ + shiftedBilinearForm k μ Ξ M ϑ₂ ϱ := by
  simp only [shiftedBilinearForm]; rw [navierBilinearForm_add_left, dirichletForm_add_left]; ring
theorem shiftedBilinearForm_smul_left (k μ : ℝ) (Ξ : ℝ × ℝ) (M c : ℝ) (ϑ ϱ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M (c • ϑ) ϱ = c * shiftedBilinearForm k μ Ξ M ϑ ϱ := by
  simp only [shiftedBilinearForm]
  rw [navierBilinearForm_smul_left, dirichletForm_smul_left]; ring
theorem shiftedBilinearForm_add_right (k μ : ℝ) (Ξ : ℝ × ℝ) (M : ℝ) (ϑ ϱ₁ ϱ₂ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M ϑ (ϱ₁ + ϱ₂) =
      shiftedBilinearForm k μ Ξ M ϑ ϱ₁ + shiftedBilinearForm k μ Ξ M ϑ ϱ₂ := by
  rw [shiftedBilinearForm_symm, shiftedBilinearForm_add_left,
    shiftedBilinearForm_symm k μ Ξ M ϱ₁ ϑ, shiftedBilinearForm_symm k μ Ξ M ϱ₂ ϑ]
theorem shiftedBilinearForm_smul_right (k μ : ℝ) (Ξ : ℝ × ℝ) (M c : ℝ) (ϑ ϱ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ M ϑ (c • ϱ) = c * shiftedBilinearForm k μ Ξ M ϑ ϱ := by
  rw [shiftedBilinearForm_symm, shiftedBilinearForm_smul_left, shiftedBilinearForm_symm]

/-- Explicit coercivity threshold for `shiftedBilinearForm k μ Ξ M` when $\mu > 0$. -/
def shiftedBilinearShift (μ : ℝ) (Ξ : ℝ × ℝ) : ℝ :=
  (max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ) + μ / 2
theorem shiftedBilinearShift_def (μ : ℝ) (Ξ : ℝ × ℝ) : shiftedBilinearShift μ Ξ =
    (max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ) + μ / 2 := by rfl

/-- Diagonal lower bound for `shiftedBilinearForm` when `shiftedBilinearShift μ Ξ ≤ M`. -/
theorem shiftedBilinearForm_lower_bound {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) (ϑ : H2ZeroSlab) :
    (μ / 2) * (∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) +
        (μ / 2) * dirichletForm k ϑ ϑ ≤
      shiftedBilinearForm k μ Ξ M ϑ ϑ := by
  set K := max |Ξ.1| |Ξ.2| + 1; have hK : 0 < K := by positivity
  have htrace := ϑ.deriv_trace_sq_le (div_pos hμ (by positivity) : 0 < μ / (2 * K))
  have hK_bd : Ξ.2 * ϑ.deriv 1 ^ 2 + Ξ.1 * ϑ.deriv (-1) ^ 2 ≤
      K * (ϑ.deriv 1 ^ 2 + ϑ.deriv (-1) ^ 2) := by
    nlinarith [(le_abs_self Ξ.2).trans ((le_max_right |Ξ.1| |Ξ.2|).trans (by linarith :
        max |Ξ.1| |Ξ.2| ≤ K)),
      (le_abs_self Ξ.1).trans ((le_max_left |Ξ.1| |Ξ.2|).trans (by linarith :
        max |Ξ.1| |Ξ.2| ≤ K)),
      sq_nonneg (ϑ.deriv 1), sq_nonneg (ϑ.deriv (-1))]
  have hK_mul : K * (ϑ.deriv 1 ^ 2 + ϑ.deriv (-1) ^ 2) ≤
      (μ / 2) * (∫ x in (-1 : ℝ)..1, ((ϑ.deriv2Lp : ℝ → ℝ) x) ^ 2) +
        K * (1 + 8 * K / μ) * ∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left htrace hK.le).trans_eq ?_; field_simp [hK.ne', hμ.ne']; ring
  have hM_shift : K * (1 + 8 * K / μ) + μ / 2 ≤ M := hM
  have hd_rem : 0 ≤ (M - K * (1 + 8 * K / μ) - μ / 2 + 2 * μ * k ^ 2) *
      ∫ x in (-1 : ℝ)..1, (ϑ.deriv x) ^ 2 :=
    mul_nonneg (by nlinarith [sq_nonneg k]) (ii_sq_nn ϑ.deriv)
  have hv_rem : 0 ≤ ((M - μ / 2) * k ^ 2 + μ * k ^ 4) * ∫ x in (-1 : ℝ)..1, (ϑ.val x) ^ 2 :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith [show 0 ≤ K * (1 + 8 * K / μ) by positivity])
      (sq_nonneg k)) (by positivity)) (ii_sq_nn ϑ.val)
  rw [shiftedBilinearForm, navierBilinearForm, h2_bulk_split, dirichletForm_split,
    ii_self_sq _, ii_self_sq _, ii_self_sq _]; linarith

/-- Coercivity of `shiftedBilinearForm` in $H^2((-1, 1))$ for $\mu > 0$ and
`shiftedBilinearShift μ Ξ ≤ M`. -/
theorem exists_coercive_shiftedBilinearForm {k μ M : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hM : shiftedBilinearShift μ Ξ ≤ M) :
    ∃ c > 0, ∀ ϑ : H2ZeroSlab,
      c * ‖(ϑ : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ^ 2 ≤
        shiftedBilinearForm k μ Ξ M ϑ ϑ :=
  ⟨μ / 26, by positivity, fun ϑ ↦ by
    nlinarith [shiftedBilinearForm_lower_bound (k := k) hμ hM ϑ,
      ϑ.norm_sq_le_thirteen_mul_integral_deriv2_sq, dirichletForm_nonneg k ϑ]⟩

private lemma abs_int_mul_le (u v : H2ZeroSlab) {f g : ℝ → ℝ} {U V : L2Slab1D}
    (hf : f =ᵐ[slabMeasure1D] (U : ℝ → ℝ)) (hg : g =ᵐ[slabMeasure1D] (V : ℝ → ℝ))
    (hu : ‖U‖ ≤ ‖(u : TauCeti.Wkp volume unitIntervalOpens 2 2)‖)
    (hv : ‖V‖ ≤ ‖(v : TauCeti.Wkp volume unitIntervalOpens 2 2)‖) :
    |∫ x in (-1 : ℝ)..1, f x * g x| ≤ ‖u.1‖ * ‖v.1‖ := by
  have hin : ∫ x in (-1 : ℝ)..1, f x * g x = inner ℝ U V := by
    rw [MeasureTheory.L2.inner_def, int_slab_eq_ii]; refine ii_congr_ae ?_
    filter_upwards [hf, hg] with x hxf hxg
    rw [RCLike.inner_apply, conj_trivial, hxf, hxg, mul_comm]
  rw [hin]
  exact (abs_real_inner_le_norm U V).trans (mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _))

private lemma norm_d2_le (u : H2ZeroSlab) :
    ‖u.deriv2Lp‖ ≤ ‖(u : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [lp_sq_eq_ii u.deriv2Lp .rfl, u.norm_sq_eq_integral]
  linarith [ii_sq_nn u.val, ii_sq_nn u.deriv]

/-- Boundedness of `shiftedBilinearForm` in $H^2((-1, 1))$ for arbitrary $k, \mu, M, \Xi$. -/
theorem exists_bounded_shiftedBilinearForm (k μ M : ℝ) (Ξ : ℝ × ℝ) :
    ∃ C > 0, ∀ ϑ ϱ : H2ZeroSlab, |shiftedBilinearForm k μ Ξ M ϑ ϱ| ≤
      C * ‖(ϑ : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ *
        ‖(ϱ : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ := by
  let cTr : ℝ := (((1 - (-1 : ℝ))⁻¹ + 1) *
    (ENNReal.ofReal (1 - (-1 : ℝ)) ^ (1 - 1 / (2 : ENNReal).toReal)).toReal) * 2
  have htr_bd (u : H2ZeroSlab) : |u.deriv 1| ≤ cTr * ‖u.1‖ ∧ |u.deriv (-1)| ≤ cTr * ‖u.1‖ := by
    have htr' : ‖TauCeti.W1p.intervalTraceL neg_one_lt_one_slab
        (TauCeti.Wkp.derivW1pL (-1) 1 2 u.1)‖ ≤ cTr * ‖u.1‖ :=
      ((TauCeti.W1p.norm_intervalTraceL_le neg_one_lt_one_slab _).trans
        (mul_le_mul_of_nonneg_left (((TauCeti.Wkp.derivW1pL (-1) 1 2).le_opNorm u.1).trans
          (mul_le_mul_of_nonneg_right TauCeti.Wkp.norm_derivW1pL_le (norm_nonneg _)))
          (by positivity))).trans_eq (by dsimp [cTr]; ring)
    rw [TauCeti.W1p.intervalTraceL_apply,
      ← u.deriv_of_mem (left_mem_Icc.mpr neg_one_lt_one_slab.le),
      ← u.deriv_of_mem (right_mem_Icc.mpr neg_one_lt_one_slab.le), Prod.norm_def] at htr'
    exact ⟨(le_max_right _ _).trans htr', (le_max_left _ _).trans htr'⟩
  have hd1_bd (w : H2ZeroSlab) : ‖H1ZeroSlab.derivLp w.toH1‖ ≤ ‖w.1‖ := by
    rw [H1ZeroSlab.derivLp_def, toH1_coe_eq w]
    exact (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 w.1)
  refine ⟨(|Ξ.2| + |Ξ.1|) * cTr ^ 2 + |μ| * (1 + 2 * k ^ 2 + k ^ 4) + |M| * (1 + k ^ 2) + 1,
    by positivity, fun ϑ ϱ ↦ ?_⟩
  have hd2 := abs_int_mul_le ϑ ϱ .rfl .rfl (norm_d2_le ϑ) (norm_d2_le ϱ)
  have hd1 := abs_int_mul_le ϑ ϱ ϑ.deriv_ae_eq_derivLp ϱ.deriv_ae_eq_derivLp (hd1_bd ϑ) (hd1_bd ϱ)
  have hd0 := abs_int_mul_le ϑ ϱ ϑ.val_ae_eq_value ϱ.val_ae_eq_value
    (TauCeti.Wkp.norm_value_le 2 ϑ.1) (TauCeti.Wkp.norm_value_le 2 ϱ.1)
  set I2 := ∫ x in (-1 : ℝ)..1, (ϑ.deriv2Lp : ℝ → ℝ) x * (ϱ.deriv2Lp : ℝ → ℝ) x
  set I1 := ∫ x in (-1 : ℝ)..1, ϑ.deriv x * ϱ.deriv x
  set I0 := ∫ x in (-1 : ℝ)..1, ϑ.val x * ϱ.val x
  have htr (ξ x : ℝ) (h1 : |ϑ.deriv x| ≤ cTr * ‖ϑ.1‖) (h2 : |ϱ.deriv x| ≤ cTr * ‖ϱ.1‖) :
      |ξ * ϑ.deriv x * ϱ.deriv x| ≤ |ξ| * cTr ^ 2 * ‖ϑ.1‖ * ‖ϱ.1‖ := by
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hInav : |I2 + 2 * k ^ 2 * I1 + k ^ 4 * I0| ≤ (1 + 2 * k ^ 2 + k ^ 4) * ‖ϑ.1‖ * ‖ϱ.1‖ :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by
      rw [abs_mul (2 * k ^ 2), abs_mul (k ^ 4), abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ k ^ 4)]
      linarith [mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 2 * k ^ 2),
        mul_le_mul_of_nonneg_left hd0 (by positivity : 0 ≤ k ^ 4)])
  have hIdir : |I1 + k ^ 2 * I0| ≤ (1 + k ^ 2) * ‖ϑ.1‖ * ‖ϱ.1‖ := (abs_add_le _ _).trans (by
    rw [abs_mul (k ^ 2), abs_of_nonneg (sq_nonneg k)]
    linarith [mul_le_mul_of_nonneg_left hd0 (sq_nonneg k)])
  have hsh : |shiftedBilinearForm k μ Ξ M ϑ ϱ| ≤ |Ξ.2 * ϑ.deriv 1 * ϱ.deriv 1| +
      |Ξ.1 * ϑ.deriv (-1) * ϱ.deriv (-1)| + |μ| * |I2 + 2 * k ^ 2 * I1 + k ^ 4 * I0| +
        |M| * |I1 + k ^ 2 * I0| := by
    rw [shiftedBilinearForm, navierBilinearForm, h2_bulk_split, dirichletForm_split]
    refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul M]
    refine add_le_add ((abs_sub _ _).trans ?_) le_rfl; rw [abs_mul μ]
    exact add_le_add (abs_add_le _ _) le_rfl
  linarith [htr Ξ.2 1 (htr_bd ϑ).1 (htr_bd ϱ).1, htr Ξ.1 (-1) (htr_bd ϑ).2 (htr_bd ϱ).2,
    mul_le_mul_of_nonneg_left hInav (abs_nonneg μ),
    mul_le_mul_of_nonneg_left hIdir (abs_nonneg M),
    mul_nonneg (norm_nonneg ϑ.1) (norm_nonneg ϱ.1)]

/-! ### Positivity of $-\mathcal{B}_k$ on $H_0^2((-1, 1))$ and properties of $Q_k$ -/

/-- On $H_0^2((-1, 1))$, $-\mathcal{B}_k(\psi, \psi) \ge \mu \int_{-1}^1 (\psi'')^2\,dx$. -/
theorem neg_navierBilinearForm_ge_of_deriv_eq_zero {k μ : ℝ} {Ξ : ℝ × ℝ} {ψ : H2ZeroSlab}
    (hμ : 0 ≤ μ) (hm1 : ψ.deriv (-1) = 0) (h1 : ψ.deriv 1 = 0) :
    μ * ∫ x in (-1 : ℝ)..1, ((ψ.deriv2Lp : ℝ → ℝ) x) ^ 2 ≤ -navierBilinearForm k μ Ξ ψ ψ := by
  simp only [navierBilinearForm, hm1, h1, mul_zero, add_zero, zero_sub, neg_neg]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  rw [h2_bulk_split, ii_self_sq _, ii_self_sq _, ii_self_sq _]
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * k ^ 2) (ii_sq_nn ψ.deriv),
    mul_nonneg (by positivity : 0 ≤ k ^ 4) (ii_sq_nn ψ.val)]

/-- Differential operator $Q_k \phi = -\phi'' + k^2 \phi$ from Prop. 3.2 (`\label{PropOpe_S}`). -/
def opQ (k : ℝ) (ϕ : H2ZeroSlab) (x : ℝ) : ℝ := -(ϕ.deriv2Lp : ℝ → ℝ) x + k ^ 2 * ϕ.val x
theorem opQ_def (k : ℝ) (ϕ : H2ZeroSlab) (x : ℝ) :
    opQ k ϕ x = -(ϕ.deriv2Lp : ℝ → ℝ) x + k ^ 2 * ϕ.val x := by rfl
private lemma int_d2Lp_mul_val_eq (ϑ ϱ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, (ϑ.deriv2Lp : ℝ → ℝ) x * ϱ.val x =
      -∫ x in (-1 : ℝ)..1, ϑ.deriv x * ϱ.deriv x := by
  let u := ϱ.toH1.1; let v := TauCeti.Wkp.derivW1pL (-1) 1 2 ϑ.1
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    neg_one_lt_one_slab u v
  have hL : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab u
      (projIcc (-1) 1 neg_one_lt_one_slab.le t) * TauCeti.W1p.gradient v t = _ :=
    ii_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht), ← H1ZeroSlab.val_of_mem
        (Ioo_subset_Icc_self ht), ← H2ZeroSlab.val_def, ← ϑ.deriv2Lp_def, mul_comm]
  have hR : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.gradient u t * TauCeti.W1p.intervalRepresentativeL
      neg_one_lt_one_slab v (projIcc (-1) 1 neg_one_lt_one_slab.le t) = _ :=
    ii_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ϱ.deriv_ae_eq_derivLp] with t ht hϱ
      rw [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht), ← ϑ.deriv_of_mem
        (Ioo_subset_Icc_self ht), ← H1ZeroSlab.derivLp_def ϱ.toH1, ← hϱ, mul_comm]
  rw [show TauCeti.W1p.intervalTraceL neg_one_lt_one_slab u = 0 from ϱ.toH1.2, hL, hR] at hibp
  simpa using hibp
/-- Weak Dirichlet representation of $Q_k$ in $L^2((-1, 1))$ on $\tilde{H}^2((-1, 1))$. -/
theorem opQ_bilinear_eq_dirichlet {k : ℝ} (ϑ ϱ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, opQ k ϑ x * ϱ.val x =
      ∫ x in (-1 : ℝ)..1, (ϑ.deriv x * ϱ.deriv x + k ^ 2 * ϑ.val x * ϱ.val x) := by
  have h0 := ((ii_d2 ϑ).mul_continuousOn (ii_uIcc ϱ.continuousOn_val)).neg
  have h2 := ii_mul3 (k ^ 2) ϑ.continuousOn_val ϱ.continuousOn_val
  rw [show (fun x : ℝ ↦ opQ k ϑ x * ϱ.val x) =
      fun x : ℝ ↦ -((ϑ.deriv2Lp : ℝ → ℝ) x * ϱ.val x) + k ^ 2 * ϑ.val x * ϱ.val x by
      ext x; simp only [opQ]; ring,
    intervalIntegral.integral_add (f := fun x ↦ -((ϑ.deriv2Lp : ℝ → ℝ) x * ϱ.val x)) h0 h2,
    intervalIntegral.integral_neg, int_d2Lp_mul_val_eq ϑ ϱ, neg_neg,
    ← intervalIntegral.integral_add (ii_mul ϑ.continuousOn_deriv ϱ.continuousOn_deriv) h2]
theorem opQ_bilinear_eq_dirichletForm {k : ℝ} (ϑ ϱ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, opQ k ϑ x * ϱ.val x = dirichletForm k ϑ ϱ := opQ_bilinear_eq_dirichlet ϑ ϱ
/-- Symmetry of $Q_k$ in $L^2((-1, 1))$ on $\tilde{H}^2((-1, 1))$ (Proposition 3.2(1)). -/
theorem opQ_symmetric {k : ℝ} (ϑ ϱ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, opQ k ϑ x * ϱ.val x = ∫ x in (-1 : ℝ)..1, opQ k ϱ x * ϑ.val x := by
  rw [opQ_bilinear_eq_dirichlet ϑ ϱ, opQ_bilinear_eq_dirichlet ϱ ϑ]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
/-- Positivity of $Q_k$ in $L^2((-1, 1))$ (Proposition 3.2(1)). -/
theorem dirichlet_quadratic_nonneg (k : ℝ) (ϕ : H2ZeroSlab) :
    0 ≤ ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2) :=
  intervalIntegral.integral_nonneg neg_one_lt_one_slab.le fun _ _ ↦ by positivity

/-! ### Weak-strong IBP for fourth-order operators and $Y_\nu$ (Proposition 3.1(ii)–(iii)) -/

private lemma ac_ae_deriv {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hf' : ContinuousOn f' (Icc (-1 : ℝ) 1)) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t) :
    AbsolutelyContinuousOnInterval f (-1) 1 ∧
      ∀ᵐ t, t ∈ uIoc (-1 : ℝ) 1 → HasDerivAt f (f' t) t := by
  refine ⟨ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (ii_uIcc hf) countable_empty (fun t ht ↦ hd t ?_) (ii_Icc hf'), ?_⟩
  · simpa [min_eq_left neg_one_lt_one_slab.le, max_eq_right neg_one_lt_one_slab.le] using ht.1
  · filter_upwards [volume.ae_ne (1 : ℝ)] with t hne ht
    rw [uIoc_of_le neg_one_lt_one_slab.le] at ht; exact hd t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
private lemma ibp_vanish_right {f f' : ℝ → ℝ} (θ : H2ZeroSlab)
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hf' : ContinuousOn f' (Icc (-1 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t) :
    ∫ x in (-1 : ℝ)..1, f x * θ.deriv x = -∫ x in (-1 : ℝ)..1, f' x * θ.val x := by
  have ⟨hAC1, hD1⟩ := ac_ae_deriv hf hf' hd
  have ⟨hAC2, hD2⟩ := ac_ae_deriv θ.continuousOn_val θ.continuousOn_deriv fun _ ht ↦
    θ.hasDerivAt_val ht
  have hibp := hAC1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC2 hD1 hD2
  rwa [θ.val_one, θ.val_neg_one, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
private lemma int_h4_d3_mul_deriv (ϕ : H4Slab) (θ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, ϕ.d3 x * θ.deriv x =
      -∫ x in (-1 : ℝ)..1, (ϕ.d4Lp : ℝ → ℝ) x * θ.val x := by
  let g : ℝ → ℝ := ϕ.d4Lp; let f : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ x then g t * θ.deriv x else 0
  rcases isCompact_Icc.exists_bound_of_continuousOn θ.continuousOn_deriv with ⟨C, hC⟩
  have hbdd : ∀ᵐ p ∂(slabMeasure1D.prod slabMeasure1D), ‖θ.deriv p.2‖ ≤ C := by
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    exact .of_forall fun p hp ↦ hC p.2 (Ioo_subset_Icc_self hp.2)
  have hF_int : Integrable (Function.uncurry f) (slabMeasure1D.prod slabMeasure1D) :=
    (((Lp.memLp ϕ.d4Lp).integrable one_le_two |>.comp_fst (ν := slabMeasure1D)).mul_bdd
      (((intervalIntegrable_iff_integrableOn_Icc_of_le neg_one_lt_one_slab.le).mp
        (ii_Icc θ.continuousOn_deriv)).mono_set Ioo_subset_Icc_self |>.comp_snd
        (μ := slabMeasure1D)).aestronglyMeasurable hbdd |>.indicator
      (measurableSet_le measurable_fst measurable_snd)).congr (.of_forall fun _ ↦ rfl)
  have hL : (∫ x, ∫ t, f t x ∂slabMeasure1D ∂slabMeasure1D) =
      ∫ x in (-1 : ℝ)..1, (ϕ.d3 x - ϕ.d3 (-1)) * θ.deriv x := by
    rw [int_slab_eq_ii]; refine ii_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [show (∫ t in Ioo (-1 : ℝ) 1, f t x) = (∫ t in Ioc (-1 : ℝ) x, g t) * θ.deriv x by
        rw [← show Ioo (-1 : ℝ) 1 ∩ Iic x = Ioc (-1 : ℝ) x from Set.ext fun t ↦
            ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt hx.2⟩, h.2⟩⟩,
          ← setIntegral_indicator measurableSet_Iic, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun t ↦ by simp [f, Set.indicator]),
      ← intervalIntegral.integral_of_le hx.1.le, ϕ.integral_d4_eq (Ioo_subset_Icc_self hx)]
  have hR : (∫ t, ∫ x, f t x ∂slabMeasure1D ∂slabMeasure1D) =
      ∫ t in (-1 : ℝ)..1, g t * (-θ.val t) := by
    rw [int_slab_eq_ii]; refine ii_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show (∫ x in Ioo (-1 : ℝ) 1, f t x) = g t * ∫ x in Ico t 1, θ.deriv x by
        rw [← show Ioo (-1 : ℝ) 1 ∩ Ici t = Ico t 1 from Set.ext fun x ↦
            ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ht.1.trans_le h.1, h.2⟩, h.1⟩⟩,
          ← setIntegral_indicator measurableSet_Ici, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [f, Set.indicator]),
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
        (θ.continuousOn_val.mono (Icc_subset_Icc_left ht.1.le)) (fun _ hx ↦ θ.hasDerivAt_val
          ⟨ht.1.trans hx.1, hx.2⟩) ((θ.continuousOn_deriv.mono (Icc_subset_Icc_left
          ht.1.le)).intervalIntegrable_of_Icc ht.2.le), θ.val_one, zero_sub]
  have hsub : ∫ x in (-1 : ℝ)..1, (ϕ.d3 x - ϕ.d3 (-1)) * θ.deriv x =
      ∫ x in (-1 : ℝ)..1, ϕ.d3 x * θ.deriv x := by
    simp only [sub_mul]; rw [intervalIntegral.integral_sub (ii_mul ϕ.continuousOn_d3
      θ.continuousOn_deriv) ((ii_Icc θ.continuousOn_deriv).const_mul _),
      intervalIntegral.integral_const_mul, h2_int_deriv_zero, mul_zero, sub_zero]
  have hswap := integral_integral_swap hF_int; rw [hL, hR, hsub] at hswap
  simpa [mul_neg, intervalIntegral.integral_neg] using hswap.symm
private lemma navierBilinearForm_eq_fourthOrder_aux {k μ : ℝ} {Ξ : ℝ × ℝ}
    {f d1 d2 d3 d4 : ℝ → ℝ} {ϕ θ : H2ZeroSlab}
    (hf_val : ∀ x ∈ Icc (-1 : ℝ) 1, ϕ.val x = f x)
    (hf_d1 : ∀ x ∈ Icc (-1 : ℝ) 1, ϕ.deriv x = d1 x)
    (hf_d2 : (ϕ.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] d2)
    (hfC : ContinuousOn f (Icc (-1 : ℝ) 1)) (hd1C : ContinuousOn d1 (Icc (-1 : ℝ) 1))
    (hd2C : ContinuousOn d2 (Icc (-1 : ℝ) 1)) (hd3C : ContinuousOn d3 (Icc (-1 : ℝ) 1))
    (hd4_ii : IntervalIntegrable (fun x : ℝ ↦ d4 x * θ.val x) volume (-1) 1)
    (hd1_at : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt d1 (d2 t) t)
    (hd2_at : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt d2 (d3 t) t)
    (hd3_int : ∫ x in (-1 : ℝ)..1, d3 x * θ.deriv x = -∫ x in (-1 : ℝ)..1, d4 x * θ.val x)
    (hbc1 : μ * d2 1 = Ξ.2 * d1 1) (hbcm1 : μ * d2 (-1) = -Ξ.1 * d1 (-1)) :
    navierBilinearForm k μ Ξ ϕ θ =
      ∫ x in (-1 : ℝ)..1, (-μ * (d4 x - 2 * k ^ 2 * d2 x + k ^ 4 * f x)) * θ.val x := by
  have h_ibp_d2 : ∫ x in (-1 : ℝ)..1, (ϕ.deriv2Lp : ℝ → ℝ) x * (θ.deriv2Lp : ℝ → ℝ) x =
      d2 1 * θ.deriv 1 - d2 (-1) * θ.deriv (-1) + ∫ x in (-1 : ℝ)..1, d4 x * θ.val x := by
    have hL := ii_congr_ae (by filter_upwards [hf_d2] with x hx; rw [hx] :
      (fun x ↦ d2 x * (θ.deriv2Lp : ℝ → ℝ) x) =ᵐ[slabMeasure1D]
        fun x ↦ (ϕ.deriv2Lp : ℝ → ℝ) x * (θ.deriv2Lp : ℝ → ℝ) x)
    have ⟨hAC, hD⟩ := ac_ae_deriv hd2C hd3C hd2_at
    have hibp := ibp_deriv2_on θ (by norm_num) (by norm_num) hAC hD
    rw [hL, hd3_int] at hibp; linarith
  have hI1 : ∫ x in (-1 : ℝ)..1, ϕ.deriv x * θ.deriv x = _ := intervalIntegral.integral_congr
    fun _ hx ↦ by rw [hf_d1 _ ((uIcc_of_le neg_one_lt_one_slab.le).subset hx)]
  have hI0 : ∫ x in (-1 : ℝ)..1, ϕ.val x * θ.val x = _ := intervalIntegral.integral_congr
    fun _ hx ↦ by rw [hf_val _ ((uIcc_of_le neg_one_lt_one_slab.le).subset hx)]
  have hrhs : ∫ x in (-1 : ℝ)..1, (-μ * (d4 x - 2 * k ^ 2 * d2 x + k ^ 4 * f x)) * θ.val x =
      (-μ) * ((∫ x in (-1 : ℝ)..1, d4 x * θ.val x) + (-2 * k ^ 2) *
        (∫ x in (-1 : ℝ)..1, d2 x * θ.val x) + k ^ 4 * (∫ x in (-1 : ℝ)..1, f x * θ.val x)) := by
    have hf2 := (ii_mul hd2C θ.continuousOn_val).const_mul (-2 * k ^ 2)
    have hf0 := (ii_mul hfC θ.continuousOn_val).const_mul (k ^ 4)
    rw [← intervalIntegral.integral_const_mul (a := -1) (b := 1) (-2 * k ^ 2),
      ← intervalIntegral.integral_const_mul (a := -1) (b := 1) (k ^ 4),
      ← intervalIntegral.integral_add hd4_ii hf2, ← intervalIntegral.integral_add
        (hd4_ii.add hf2) hf0, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [navierBilinearForm, h2_bulk_split, hf_d1 1 (by norm_num), hf_d1 (-1) (by norm_num),
    hI1, hI0, h_ibp_d2, ibp_vanish_right θ hd1C hd2C hd1_at, hrhs]
  linear_combination -(θ.deriv 1) * hbc1 + (θ.deriv (-1)) * hbcm1

/-- Weak-strong IBP for the unshifted fourth-order form $\mathcal{B}_k$ under Navier-slip
boundary conditions. -/
theorem navierBilinearForm_eq_fourthOrder_of_bc {k μ : ℝ} {Ξ : ℝ × ℝ} {ϕ : H4Slab}
    (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0) (hbc1 : μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1)
    (hbcm1 : μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1)) (θ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ (ϕ.toH2Zero hm1 h1) θ = ∫ x in (-1 : ℝ)..1,
      (-μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x)) * θ.val x :=
  navierBilinearForm_eq_fourthOrder_aux (fun _ hx ↦ ϕ.val_toH2Zero hm1 h1 hx)
    (fun _ hx ↦ ϕ.deriv_toH2Zero hm1 h1 hx) (ϕ.deriv2Lp_toH2Zero_ae hm1 h1)
    ϕ.continuousOn_val ϕ.continuousOn_d1 ϕ.continuousOn_d2 ϕ.continuousOn_d3
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le).mpr
      ((Lp.memLp ϕ.d4Lp).integrable one_le_two)).mul_continuousOn (ii_uIcc θ.continuousOn_val))
    (fun _ ht ↦ ϕ.hasDerivAt_d1 ht) (fun _ ht ↦ ϕ.hasDerivAt_d2 ht)
    (int_h4_d3_mul_deriv ϕ θ) hbc1 hbcm1

/-- Shifted fourth-order differential operator
$Y_\nu \phi = \nu(k^2\phi - \phi'') + \mu(\phi^{(4)} - 2k^2\phi'' + k^4\phi)$
from Proposition 3.1(ii)–(iii) (`\label{PropOpe_P}`). -/
def opYnu (k μ ν : ℝ) (ϕ : H4Slab) (x : ℝ) : ℝ :=
  ν * (k ^ 2 * ϕ.val x - ϕ.d2 x) +
    μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x)

theorem opYnu_def (k μ ν : ℝ) (ϕ : H4Slab) (x : ℝ) :
    opYnu k μ ν ϕ x = ν * (k ^ 2 * ϕ.val x - ϕ.d2 x) +
      μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x) := by rfl

/-- Weak-strong representation $\mathcal{B}_\nu(\phi, \theta) = \langle Y_\nu \phi, \theta
\rangle_{L^2((-1, 1))}$ for $\phi \in H^4((-1, 1))$ satisfying `\eqref{BoundOde}`
(Proposition 3.1(ii), `\label{PropOpe_P}`). -/
theorem shiftedBilinearForm_eq_opYnu_of_bc {k μ ν : ℝ} {Ξ : ℝ × ℝ} {ϕ : H4Slab}
    (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0) (hbc1 : μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1)
    (hbcm1 : μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1)) (θ : H2ZeroSlab) :
    shiftedBilinearForm k μ Ξ ν (ϕ.toH2Zero hm1 h1) θ =
      ∫ x in (-1 : ℝ)..1, opYnu k μ ν ϕ x * θ.val x := by
  have hopQ : opQ k (ϕ.toH2Zero hm1 h1) =ᵐ[slabMeasure1D]
      fun x ↦ k ^ 2 * ϕ.val x - ϕ.d2 x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ϕ.deriv2Lp_toH2Zero_ae hm1 h1] with
      x hx hd2
    rw [opQ_def, hd2, ϕ.val_toH2Zero hm1 h1 (Ioo_subset_Icc_self hx)]; ring
  have hQ : dirichletForm k (ϕ.toH2Zero hm1 h1) θ =
      ∫ x in (-1 : ℝ)..1, (k ^ 2 * ϕ.val x - ϕ.d2 x) * θ.val x := by
    rw [dirichletForm_def, ← opQ_bilinear_eq_dirichlet]
    exact ii_congr_ae <| hopQ.mono fun x hx ↦ congrArg (· * θ.val x) hx
  have hB := navierBilinearForm_eq_fourthOrder_of_bc (k := k) (μ := μ) (Ξ := Ξ)
    hm1 h1 hbc1 hbcm1 θ
  have hd4 : IntervalIntegrable (fun x : ℝ ↦ (ϕ.d4Lp : ℝ → ℝ) x * θ.val x) volume (-1) 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le).mpr
      ((Lp.memLp ϕ.d4Lp).integrable one_le_two)).mul_continuousOn (ii_uIcc θ.continuousOn_val)
  have hlow : IntervalIntegrable
      (fun x : ℝ ↦ (-2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x) * θ.val x) volume (-1) 1 :=
    ii_mul ((ϕ.continuousOn_d2.const_mul (-2 * k ^ 2)).add
      (ϕ.continuousOn_val.const_mul (k ^ 4))) θ.continuousOn_val
  have h1_int : IntervalIntegrable (fun x : ℝ ↦
      (μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x)) * θ.val x)
      volume (-1) 1 := by
    rw [show (fun x : ℝ ↦
          (μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x)) * θ.val x) =
        fun x : ℝ ↦ μ * ((ϕ.d4Lp : ℝ → ℝ) x * θ.val x +
          (-2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x) * θ.val x) by ext x; ring]
    exact (hd4.add hlow).const_mul μ
  have h2_int : IntervalIntegrable
      (fun x : ℝ ↦ (ν * (k ^ 2 * ϕ.val x - ϕ.d2 x)) * θ.val x) volume (-1) 1 :=
    ii_mul (((ϕ.continuousOn_val.const_mul (k ^ 2)).sub ϕ.continuousOn_d2).const_mul ν)
      θ.continuousOn_val
  rw [shiftedBilinearForm_def, hB, hQ, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul (a := -1) (b := 1) ν,
    show (fun x : ℝ ↦
          -((-μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x)) * θ.val x)) =
        fun x : ℝ ↦ (μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x)) * θ.val x
        by ext x; ring,
    show (fun x : ℝ ↦ ν * ((k ^ 2 * ϕ.val x - ϕ.d2 x) * θ.val x)) =
        fun x : ℝ ↦ (ν * (k ^ 2 * ϕ.val x - ϕ.d2 x)) * θ.val x by ext x; ring,
    ← intervalIntegral.integral_add h1_int h2_int]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [opYnu_def]; ring

end Papers.arxiv_2512_23946
