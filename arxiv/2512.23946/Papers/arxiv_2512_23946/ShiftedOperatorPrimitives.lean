module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.BilinearOperator

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Primitive, Trace, and Integration Helpers for $Y_\nu$ $H^4$ Regularity

Provides integration-by-parts, double-primitive, and uniqueness helpers on $(-1, 1)$ used in
`Papers.arxiv_2512_23946.ShiftedOperatorRegularity` for Proposition 3.1(iii)
(`\label{PropOpe_P}`).

## Main declarations

* `Papers.arxiv_2512_23946.exists_wkp2_double_primitive`: double primitive in $W^{2,2}(-1, 1)$
  and twofold integration by parts against `H2ZeroSlab`.
* `Papers.arxiv_2512_23946.opYnu_h4_sol_uniq`: uniqueness of $H^4((-1, 1))$ solutions of
  $Y_\nu \phi = f$ under `\eqref{BoundOde}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter MeasureTheory Set
open scoped Distributions ENNReal InnerProductSpace Interval

private lemma int_slab_eq_ii {f : ℝ → ℝ} :
    (∫ x, f x ∂slabMeasure1D) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo]

private lemma ii_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[slabMeasure1D] g) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in (-1 : ℝ)..1, g x := by
  rw [← int_slab_eq_ii, ← int_slab_eq_ii]; exact integral_congr_ae h

private lemma ii_mul {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume (-1) 1 :=
  (hf.mul hg).intervalIntegrable_of_Icc neg_one_lt_one_slab.le

private lemma ii_lp_mul (u v : L2Slab1D) :
    IntervalIntegrable (fun x ↦ (u : ℝ → ℝ) x * (v : ℝ → ℝ) x) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le).mpr
    (((Lp.memLp u).mul (Lp.memLp v)).integrable le_rfl)

/-- Expresses the $L^2((-1, 1))$ inner product as an interval integral on $[-1, 1]$. -/
theorem l2Slab_inner_eq_ii (u v : L2Slab1D) {f g : ℝ → ℝ}
    (hf : f =ᵐ[slabMeasure1D] (u : ℝ → ℝ)) (hg : g =ᵐ[slabMeasure1D] (v : ℝ → ℝ)) :
    ⟪u, v⟫_ℝ = ∫ x in (-1 : ℝ)..1, f x * g x := by
  rw [MeasureTheory.L2.inner_def, int_slab_eq_ii]; refine ii_congr_ae ?_
  filter_upwards [hf, hg] with x hxf hxg
  rw [RCLike.inner_apply, conj_trivial, hxf, hxg, mul_comm]

/-- Membership in $L^2((-1, 1))$ from continuity on $[-1, 1]$. -/
theorem memLp_slab_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemLp f 2 slabMeasure1D :=
  (memLp_two_iff_integrable_sq ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo)).mpr ((hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Splits `navierBilinearForm` into boundary and individual integral terms. -/
theorem navierBilinearForm_split (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ θ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ ϕ θ = Ξ.2 * ϕ.deriv 1 * θ.deriv 1 +
      Ξ.1 * ϕ.deriv (-1) * θ.deriv (-1) - μ * ((∫ x in (-1 : ℝ)..1,
        (ϕ.deriv2Lp : ℝ → ℝ) x * (θ.deriv2Lp : ℝ → ℝ) x) + 2 * k ^ 2 *
        (∫ x in (-1 : ℝ)..1, ϕ.deriv x * θ.deriv x) +
        k ^ 4 * (∫ x in (-1 : ℝ)..1, ϕ.val x * θ.val x)) := by
  have h1 := (ii_mul ϕ.continuousOn_deriv θ.continuousOn_deriv).const_mul (2 * k ^ 2)
  rw [navierBilinearForm_def]; congr 2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii_lp_mul ϕ.deriv2Lp θ.deriv2Lp) h1,
    ← intervalIntegral.integral_add ((ii_lp_mul ϕ.deriv2Lp θ.deriv2Lp).add h1)
      ((ii_mul ϕ.continuousOn_val θ.continuousOn_val).const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Splits `dirichletForm` into derivative and value integral terms. -/
theorem dirichletForm_split (k : ℝ) (ϕ θ : H2ZeroSlab) :
    dirichletForm k ϕ θ = (∫ x in (-1 : ℝ)..1, ϕ.deriv x * θ.deriv x) +
      k ^ 2 * (∫ x in (-1 : ℝ)..1, ϕ.val x * θ.val x) := by
  rw [dirichletForm_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii_mul ϕ.continuousOn_deriv θ.continuousOn_deriv)
      ((ii_mul ϕ.continuousOn_val θ.continuousOn_val).const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Integration by parts $\int_{-1}^1 \vartheta'' \varrho = -\int_{-1}^1 \vartheta' \varrho'$. -/
theorem int_d2Lp_mul_val_eq (ϑ ϱ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, (ϑ.deriv2Lp : ℝ → ℝ) x * ϱ.val x =
      -∫ x in (-1 : ℝ)..1, ϑ.deriv x * ϱ.deriv x := by
  let u := ϱ.toH1.1; let v := TauCeti.Wkp.derivW1pL (-1) 1 2 ϑ.1
  have hibp :=
    TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub neg_one_lt_one_slab u v
  have hL : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab u
      (projIcc (-1) 1 neg_one_lt_one_slab.le t) * TauCeti.W1p.gradient v t = _ :=
    ii_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht),
        ← H1ZeroSlab.val_of_mem (Ioo_subset_Icc_self ht),
        ← H2ZeroSlab.val_def, ← ϑ.deriv2Lp_def, mul_comm]
  have hR : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.gradient u t * TauCeti.W1p.intervalRepresentativeL
      neg_one_lt_one_slab v (projIcc (-1) 1 neg_one_lt_one_slab.le t) = _ :=
    ii_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ϱ.deriv_ae_eq_derivLp] with t ht hϱ
      rw [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht),
        ← ϑ.deriv_of_mem (Ioo_subset_Icc_self ht), ← H1ZeroSlab.derivLp_def ϱ.toH1, ← hϱ, mul_comm]
  rw [show TauCeti.W1p.intervalTraceL neg_one_lt_one_slab u = 0 from ϱ.toH1.2, hL, hR] at hibp
  simpa using hibp

/-- Integration by parts $\int_{-1}^1 x \theta'' = \theta'(1) + \theta'(-1)$ for
$\theta \in \tilde{H}^2((-1, 1))$. -/
theorem integral_mul_deriv2_eq_deriv_add (θ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, x * (θ.deriv2Lp : ℝ → ℝ) x = θ.deriv 1 + θ.deriv (-1) := by
  let c := TauCeti.W1p.intervalCoord (a := (-1 : ℝ)) (b := 1) (p := (2 : ℝ≥0∞))
  let v := TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1
  have hibp :=
    TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub neg_one_lt_one_slab c v
  have hL : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab c
      (projIcc (-1) 1 neg_one_lt_one_slab.le t) * TauCeti.W1p.gradient v t =
      ∫ t in (-1 : ℝ)..1, t * (θ.deriv2Lp : ℝ → ℝ) t := ii_congr_ae <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [projIcc_of_mem neg_one_lt_one_slab.le ht',
      TauCeti.W1p.intervalRepresentativeL_intervalCoord neg_one_lt_one_slab ⟨t, ht'⟩,
      ← θ.deriv2Lp_def]
  have hR : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.gradient c t *
      TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab v
        (projIcc (-1) 1 neg_one_lt_one_slab.le t) = 0 := by
    rw [ii_congr_ae (g := fun t ↦ θ.deriv t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        TauCeti.W1p.gradient_intervalCoord (a := (-1 : ℝ)) (b := 1) (p := (2 : ℝ≥0∞))] with
        t ht hc
      have ht' := Ioo_subset_Icc_self ht
      rw [hc, one_mul, projIcc_of_mem neg_one_lt_one_slab.le ht', ← θ.deriv_of_mem ht'])]
    rw [ii_congr_ae θ.deriv_ae_eq_derivLp]; exact H1ZeroSlab.integral_deriv_eq_zero θ.toH1
  have htr_v : TauCeti.W1p.intervalTraceL neg_one_lt_one_slab v = (θ.deriv (-1), θ.deriv 1) := by
    rw [TauCeti.W1p.intervalTraceL_apply, ← θ.deriv_of_mem (by norm_num),
      ← θ.deriv_of_mem (by norm_num)]
  rw [hL, hR, TauCeti.W1p.intervalTraceL_intervalCoord neg_one_lt_one_slab, htr_v] at hibp
  linarith

/-- Identifies the continuous representative of `firstOrder 1 z` with a continuous a.e. equal
function on $[-1, 1]$. -/
theorem rep_firstOrder_eq {z : TauCeti.Wkp volume unitIntervalOpens 2 2}
    {g : ℝ → ℝ} (hgC : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg : (TauCeti.Wkp.value 2 z : ℝ → ℝ) =ᵐ[slabMeasure1D] g) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.firstOrder 1 z) ⟨x, hx⟩ = g x := by
  let gMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ g t.1, hgC.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.firstOrder 1 z) = gMap := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_firstOrder 1 z]
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self htI)]; rfl
  rw [hrep]; rfl

/-- Constructs a $W^{2,2}((-1, 1))$ double primitive of $g \in L^2((-1, 1))$ and integrates twice
by parts against every test function in `H2ZeroSlab`. -/
theorem exists_wkp2_double_primitive {g : ℝ → ℝ} (hg : MemLp g 2 slabMeasure1D) :
    let G₁ := fun x ↦ ∫ t in (-1 : ℝ)..x, g t
    let G₂ := fun x ↦ ∫ s in (-1 : ℝ)..x, G₁ s
    ContinuousOn G₂ (Icc (-1 : ℝ) 1) ∧ G₂ (-1) = 0 ∧
      ∃ w : TauCeti.Wkp volume unitIntervalOpens 2 2,
        TauCeti.Wkp.value 2 w =ᵐ[slabMeasure1D] G₂ ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[slabMeasure1D] g ∧
        ∀ θ : H2ZeroSlab, ∫ x in (-1 : ℝ)..1, g x * θ.val x =
          -G₂ 1 * θ.deriv 1 + ∫ x in (-1 : ℝ)..1, G₂ x * (θ.deriv2Lp : ℝ → ℝ) x := by
  intro G₁ G₂
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) volume := hg.integrable one_le_two
  have hG₁_cont : ContinuousOn G₁ (Icc (-1 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
      (by norm_num)
  have hG₁_mem : MemLp G₁ 2 slabMeasure1D := memLp_slab_of_continuousOn hG₁_cont
  have hG₁_int : IntegrableOn G₁ (Ioo (-1 : ℝ) 1) volume := hG₁_mem.integrable one_le_two
  have hG₂_cont : ContinuousOn G₂ (Icc (-1 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hG₁_int
      (by norm_num)
  have hG₂_mem : MemLp G₂ 2 slabMeasure1D := memLp_slab_of_continuousOn hG₂_cont
  have hG₂_m1 : G₂ (-1) = 0 := intervalIntegral.integral_same
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hG₂_mem hG₁_mem hg
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hG₁_int)
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int)
  refine ⟨hG₂_cont, hG₂_m1, w, hw0, hw2, fun θ ↦ ?_⟩
  let G₁Map : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ G₁ t.1, hG₁_cont.domRestrict⟩
  have hrep1 : TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.derivW1pL (-1) 1 2 w) = G₁Map := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hw1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self htI)]; rfl
  have hibp1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    neg_one_lt_one_slab θ.toH1.1 (TauCeti.Wkp.derivW1pL (-1) 1 2 w)
  have hL1 : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab θ.toH1.1
      (projIcc (-1) 1 neg_one_lt_one_slab.le t) *
      TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 w) t =
      ∫ x in (-1 : ℝ)..1, g x * θ.val x := ii_congr_ae <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, TauCeti.Wkp.gradient_derivW1pL_ae w, hw2]
      with t ht hg1 hg2
    rw [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht),
      ← H1ZeroSlab.val_of_mem (Ioo_subset_Icc_self ht), ← H2ZeroSlab.val_def, hg1, hg2, mul_comm]
  have hR1 : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.gradient θ.toH1.1 t *
      TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab (TauCeti.Wkp.derivW1pL (-1) 1 2 w)
        (projIcc (-1) 1 neg_one_lt_one_slab.le t) = ∫ x in (-1 : ℝ)..1, G₁ x * θ.deriv x :=
    ii_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, θ.deriv_ae_eq_derivLp] with t ht hθ
      rw [hrep1, projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht),
        ← H1ZeroSlab.derivLp_def θ.toH1, ← hθ, mul_comm]; rfl
  rw [show TauCeti.W1p.intervalTraceL neg_one_lt_one_slab θ.toH1.1 = 0 from θ.toH1.2,
    hL1, hR1] at hibp1
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero] at hibp1
  have hibp2 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    neg_one_lt_one_slab (TauCeti.Wkp.firstOrder 1 w) (TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1)
  have hL2 : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.firstOrder 1 w) (projIcc (-1) 1 neg_one_lt_one_slab.le t) *
      TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1) t =
      ∫ x in (-1 : ℝ)..1, G₂ x * (θ.deriv2Lp : ℝ → ℝ) x := ii_congr_ae <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht),
      rep_firstOrder_eq hG₂_cont hw0 (Ioo_subset_Icc_self ht), ← θ.deriv2Lp_def]
  have hR2 : ∫ t in (-1 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) t *
      TauCeti.W1p.intervalRepresentativeL neg_one_lt_one_slab (TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1)
        (projIcc (-1) 1 neg_one_lt_one_slab.le t) = ∫ x in (-1 : ℝ)..1, G₁ x * θ.deriv x :=
    ii_congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hw1] with t ht hw1t
      rw [TauCeti.Wkp.firstOrder_one w, hw1t,
        projIcc_of_mem neg_one_lt_one_slab.le (Ioo_subset_Icc_self ht),
        ← θ.deriv_of_mem (Ioo_subset_Icc_self ht)]
  have htr1 : TauCeti.W1p.intervalTraceL neg_one_lt_one_slab (TauCeti.Wkp.firstOrder 1 w) =
      (0, G₂ 1) := by
    rw [TauCeti.W1p.intervalTraceL_apply, rep_firstOrder_eq hG₂_cont hw0 (by norm_num),
      rep_firstOrder_eq hG₂_cont hw0 (by norm_num), hG₂_m1]
  have htr2 : TauCeti.W1p.intervalTraceL neg_one_lt_one_slab (TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1) =
      (θ.deriv (-1), θ.deriv 1) := by
    rw [TauCeti.W1p.intervalTraceL_apply, ← θ.deriv_of_mem (by norm_num),
      ← θ.deriv_of_mem (by norm_num)]
  rw [hL2, hR2, htr1, htr2] at hibp2
  dsimp only at hibp2
  linarith

/-- Uniqueness of $H^4((-1, 1))$ solutions of $Y_\nu \phi = f$ under `\eqref{BoundOde}` for
$\nu \ge \mathrm{shiftedBilinearShift}\,\mu\,\Xi$. -/
theorem opYnu_h4_sol_uniq {k μ ν : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) (hν : shiftedBilinearShift μ Ξ ≤ ν) {f : L2Slab1D} {ϕ₁ ϕ₂ : H4Slab}
    (h₁ : ϕ₁.val (-1) = 0 ∧ ϕ₁.val 1 = 0 ∧ μ * ϕ₁.d2 1 = Ξ.2 * ϕ₁.d1 1 ∧
      μ * ϕ₁.d2 (-1) = -Ξ.1 * ϕ₁.d1 (-1) ∧ (opYnu k μ ν ϕ₁ : ℝ → ℝ) =ᵐ[slabMeasure1D] f)
    (h₂ : ϕ₂.val (-1) = 0 ∧ ϕ₂.val 1 = 0 ∧ μ * ϕ₂.d2 1 = Ξ.2 * ϕ₂.d1 1 ∧
      μ * ϕ₂.d2 (-1) = -Ξ.1 * ϕ₂.d1 (-1) ∧ (opYnu k μ ν ϕ₂ : ℝ → ℝ) =ᵐ[slabMeasure1D] f) :
    ϕ₁ = ϕ₂ := by
  rcases h₁ with ⟨hm1₁, h1₁, hbc1₁, hbcm1₁, hop₁⟩; rcases h₂ with ⟨hm1₂, h1₂, hbc1₂, hbcm1₂, hop₂⟩
  let ϕd : H2ZeroSlab := ϕ₁.toH2Zero hm1₁ h1₁ - ϕ₂.toH2Zero hm1₂ h1₂
  have hdiff_zero : shiftedBilinearForm k μ Ξ ν ϕd ϕd = 0 := by
    have hA : shiftedBilinearForm k μ Ξ ν (ϕ₁.toH2Zero hm1₁ h1₁) ϕd =
        ∫ x in (-1 : ℝ)..1, (f : ℝ → ℝ) x * ϕd.val x :=
      (shiftedBilinearForm_eq_opYnu_of_bc hm1₁ h1₁ hbc1₁ hbcm1₁ ϕd).trans
        (ii_congr_ae (hop₁.mono fun _ hx ↦ congrArg (· * _) hx))
    have hB : shiftedBilinearForm k μ Ξ ν (ϕ₂.toH2Zero hm1₂ h1₂) ϕd =
        ∫ x in (-1 : ℝ)..1, (f : ℝ → ℝ) x * ϕd.val x :=
      (shiftedBilinearForm_eq_opYnu_of_bc hm1₂ h1₂ hbc1₂ hbcm1₂ ϕd).trans
        (ii_congr_ae (hop₂.mono fun _ hx ↦ congrArg (· * _) hx))
    have hsub : shiftedBilinearForm k μ Ξ ν (ϕ₁.toH2Zero hm1₁ h1₁ - ϕ₂.toH2Zero hm1₂ h1₂) ϕd =
        shiftedBilinearForm k μ Ξ ν (ϕ₁.toH2Zero hm1₁ h1₁) ϕd -
          shiftedBilinearForm k μ Ξ ν (ϕ₂.toH2Zero hm1₂ h1₂) ϕd := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (ϕ₂.toH2Zero hm1₂ h1₂),
        shiftedBilinearForm_add_left, shiftedBilinearForm_smul_left]; ring
    change shiftedBilinearForm k μ Ξ ν (ϕ₁.toH2Zero hm1₁ h1₁ - ϕ₂.toH2Zero hm1₂ h1₂) ϕd = 0
    rw [hsub, hA, hB, sub_self]
  obtain ⟨c, hc, hco⟩ := exists_coercive_shiftedBilinearForm (k := k) (Ξ := Ξ) hμ hν
  have hnorm0 : ‖(ϕd : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ = 0 := by
    have hle : c * ‖(ϕd : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ^ 2 ≤ 0 :=
      (hco ϕd).trans_eq hdiff_zero
    have hsq : ‖(ϕd : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hc
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hsub0 : ϕ₁.toH2Zero hm1₁ h1₁ = ϕ₂.toH2Zero hm1₂ h1₂ :=
    sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hnorm0))
  refine H4Slab.ext_val fun x hx ↦ ?_
  rw [← ϕ₁.val_toH2Zero hm1₁ h1₁ hx, ← ϕ₂.val_toH2Zero hm1₂ h1₂ hx, hsub0]

/-- Pointwise a.e. equality for scalar multiplication on `L2Slab1D`. -/
theorem ae_eq_smul_lp (c : ℝ) {u : L2Slab1D} {f : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[slabMeasure1D] f) :
    ((c • u : L2Slab1D) : ℝ → ℝ) =ᵐ[slabMeasure1D] fun x ↦ c * f x :=
  (Lp.coeFn_smul c u).trans (hu.mono fun _ hx ↦ by rw [Pi.smul_apply, smul_eq_mul, hx])

/-- Pointwise a.e. equality for addition on `L2Slab1D`. -/
theorem ae_eq_add_lp {u v : L2Slab1D} {f g : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[slabMeasure1D] f) (hv : (v : ℝ → ℝ) =ᵐ[slabMeasure1D] g) :
    ((u + v : L2Slab1D) : ℝ → ℝ) =ᵐ[slabMeasure1D] fun x ↦ f x + g x :=
  (Lp.coeFn_add u v).trans (by filter_upwards [hu, hv] with x h2 h3; rw [Pi.add_apply, h2, h3])

/-- Pointwise a.e. equality for subtraction on `L2Slab1D`. -/
theorem ae_eq_sub_lp {u v : L2Slab1D} {f g : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[slabMeasure1D] f) (hv : (v : ℝ → ℝ) =ᵐ[slabMeasure1D] g) :
    ((u - v : L2Slab1D) : ℝ → ℝ) =ᵐ[slabMeasure1D] fun x ↦ f x - g x :=
  (Lp.coeFn_sub u v).trans (by filter_upwards [hu, hv] with x h2 h3; rw [Pi.sub_apply, h2, h3])

/-- Orthogonal complement projection onto $\mathrm{span}\{1, x\}$ in $L^2((-1, 1))$. -/
theorem mem_span_one_id_of_orth_deriv2 {W : L2Slab1D} {A B : ℝ}
    (hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 slabMeasure1D)
    (hmem_id : MemLp (id : ℝ → ℝ) 2 slabMeasure1D)
    (hW : ∀ θ : H2ZeroSlab, ⟪W, θ.deriv2Lp⟫_ℝ = A * θ.deriv 1 + B * θ.deriv (-1)) :
    ∃ a b : ℝ, W = a • hmem_one.toLp _ + b • hmem_id.toLp _ := by
  let oneL2 := hmem_one.toLp _; let idL2 := hmem_id.toLp _
  let S₀ : Submodule ℝ L2Slab1D := Submodule.span ℝ {oneL2, idL2}
  have hW_orth : W ∈ S₀ᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro g hg
    let θ := H2ZeroSlab.ofDeriv2Lp g; have hθ_d2 := H2ZeroSlab.deriv2Lp_ofDeriv2Lp g
    have hsub : θ.deriv 1 - θ.deriv (-1) = 0 := by
      rw [← θ.integral_deriv2_eq_deriv_sub (by norm_num) (by norm_num), hθ_d2]
      simpa using (l2Slab_inner_eq_ii oneL2 g hmem_one.coeFn_toLp.symm .rfl).symm.trans
        (hg oneL2 (Submodule.subset_span (Set.mem_insert _ _)))
    have hadd : θ.deriv 1 + θ.deriv (-1) = 0 := by
      rw [← integral_mul_deriv2_eq_deriv_add θ, hθ_d2]
      simpa using (l2Slab_inner_eq_ii idL2 g hmem_id.coeFn_toLp.symm .rfl).symm.trans
        (hg idL2 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hw := hW θ
    rw [show θ.deriv 1 = 0 by linarith, show θ.deriv (-1) = 0 by linarith,
      hθ_d2, mul_zero, mul_zero, add_zero, real_inner_comm] at hw; exact hw
  have _ : FiniteDimensional ℝ S₀ := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (by
    rwa [Submodule.orthogonal_orthogonal_eq_closure,
      S₀.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq] at hW_orth : W ∈ S₀)
  exact ⟨a, b, hab.symm⟩

/-- Constant function $1$ as an element of $W^{2,2}((-1, 1))$. -/
theorem exists_one_wkp2 :
    ∃ z : TauCeti.Wkp volume unitIntervalOpens 2 2,
      (TauCeti.Wkp.value 2 z : ℝ → ℝ) =ᵐ[slabMeasure1D] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 z x 1) =ᵐ[slabMeasure1D] 0 := by
  have hd_one : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by ext; simp
  have hd2_one : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    ext; rw [iteratedDeriv_succ, iteratedDeriv_one, hd_one]; simp
  obtain ⟨z, h0, _, h2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn
    (p := (2 : ℝ≥0∞)) (a := (-1 : ℝ)) (b := 1) contDiffOn_const
    (memLp_slab_of_continuousOn continuousOn_const) (by rw [hd_one]; exact MemLp.zero)
    (by rw [hd2_one]; exact MemLp.zero)
  exact ⟨z, h0, hd2_one ▸ h2⟩

/-- Coordinate function $x \mapsto x$ as an element of $W^{2,2}((-1, 1))$. -/
theorem exists_id_wkp2 :
    ∃ z : TauCeti.Wkp volume unitIntervalOpens 2 2,
      (TauCeti.Wkp.value 2 z : ℝ → ℝ) =ᵐ[slabMeasure1D] id ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 z x 1) =ᵐ[slabMeasure1D] 0 := by
  have hd_id : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext; simp
  have hd2_id : iteratedDeriv 2 (id : ℝ → ℝ) = 0 := by
    ext; rw [iteratedDeriv_succ, iteratedDeriv_one, hd_id]; simp
  obtain ⟨z, h0, _, h2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn
    (p := (2 : ℝ≥0∞)) (a := (-1 : ℝ)) (b := 1) contDiffOn_id
    (memLp_slab_of_continuousOn continuousOn_id)
    (by rw [hd_id]; exact memLp_slab_of_continuousOn continuousOn_const)
    (by rw [hd2_id]; exact MemLp.zero)
  exact ⟨z, h0, hd2_id ▸ h2⟩

/-- Recovers the boundary equations `\eqref{BoundOde}` from the affine span representation of
$W$ via cubic test functions $(x \mp 1)(x \pm 1)^2$. -/
theorem opYnu_h4_bc_of_span {W : L2Slab1D} {u : H2ZeroSlab} {Ξ : ℝ × ℝ}
    {a b c₀ P₂_1 F₂_1 : ℝ}
    (hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 slabMeasure1D)
    (hmem_id : MemLp (id : ℝ → ℝ) 2 slabMeasure1D)
    (hab : W = a • hmem_one.toLp _ + b • hmem_id.toLp _)
    (hvar : ∀ θ : H2ZeroSlab, ⟪W, θ.deriv2Lp⟫_ℝ =
      (Ξ.2 * u.deriv 1 + c₀ * P₂_1 - F₂_1) * θ.deriv 1 + Ξ.1 * u.deriv (-1) * θ.deriv (-1)) :
    a + b - c₀ * P₂_1 + F₂_1 = Ξ.2 * u.deriv 1 ∧ b - a = Ξ.1 * u.deriv (-1) := by
  have h_bc_eq (θ : H2ZeroSlab) : (Ξ.2 * u.deriv 1 - (a + b - c₀ * P₂_1 + F₂_1)) * θ.deriv 1 +
      (Ξ.1 * u.deriv (-1) - (b - a)) * θ.deriv (-1) = 0 := by
    have hW : ⟪W, θ.deriv2Lp⟫_ℝ =
        a * (θ.deriv 1 - θ.deriv (-1)) + b * (θ.deriv 1 + θ.deriv (-1)) := by
      rw [hab, inner_add_left, inner_smul_left, inner_smul_left,
        l2Slab_inner_eq_ii (hmem_one.toLp _) _ hmem_one.coeFn_toLp.symm .rfl,
        l2Slab_inner_eq_ii (hmem_id.toLp _) _ hmem_id.coeFn_toLp.symm .rfl]
      simp only [starRingEnd_apply, star_trivial, one_mul, id_eq,
        θ.integral_deriv2_eq_deriv_sub (s := -1) (x := 1) (by norm_num) (by norm_num),
        integral_mul_deriv2_eq_deriv_add θ]
    linarith [hvar θ]
  let q (r s x : ℝ) := (x - r) * (x - s) ^ 2
  have hq_cd (r s : ℝ) : ContDiff ℝ 2 (q r s) := by dsimp [q]; fun_prop
  have hderiv_q {r s x : ℝ} (hm1 : q r s (-1) = 0) (h1 : q r s 1 = 0)
      (hx : x ∈ Icc (-1 : ℝ) 1) : (H2ZeroSlab.ofContDiff2 (hq_cd r s) hm1 h1).deriv x =
        (x - s) ^ 2 + 2 * (x - r) * (x - s) := by
    have hd : HasDerivAt (q r s) ((x - s) ^ 2 + 2 * (x - r) * (x - s)) x :=
      (((hasDerivAt_id' x).sub_const r).mul
        (((hasDerivAt_id' x).sub_const s).pow 2)).congr_deriv (by simp [Pi.pow_apply]; ring)
    rw [H2ZeroSlab.deriv_ofContDiff2 (hq_cd r s) hm1 h1 hx, hd.deriv]
  have h1 := h_bc_eq (H2ZeroSlab.ofContDiff2 (hq_cd 1 (-1)) (by norm_num [q]) (by norm_num [q]))
  have hm1 := h_bc_eq (H2ZeroSlab.ofContDiff2 (hq_cd (-1) 1) (by norm_num [q]) (by norm_num [q]))
  rw [hderiv_q _ _ (by norm_num), hderiv_q _ _ (by norm_num)] at h1 hm1
  exact ⟨by linarith, by linarith⟩

/-- Identifies `ϕ.d4Lp` from the second-order Sobolev combination `w`. -/
theorem opYnu_h4_d4Lp_eq {μ c₁ c₀ a b : ℝ} {u : H2ZeroSlab} {f uL2 : L2Slab1D}
    {oneWkp idWkp P₂_wkp F₂_wkp : TauCeti.Wkp volume unitIntervalOpens 2 2}
    (hone_d2 : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 oneWkp x 1) =ᵐ[slabMeasure1D] 0)
    (hid_d2 : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 idWkp x 1) =ᵐ[slabMeasure1D] 0)
    (hP₂_d2 : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 P₂_wkp x 1) =ᵐ[slabMeasure1D] u.val)
    (hF₂_d2 : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 F₂_wkp x 1) =ᵐ[slabMeasure1D] f)
    (huL2 : u.val =ᵐ[slabMeasure1D] (uL2 : ℝ → ℝ))
    {ϕ : H4Slab}
    (hϕ_d4 : (ϕ.d4Lp : ℝ → ℝ) =ᵐ[slabMeasure1D]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1
        (μ⁻¹ • (a • oneWkp + b • idWkp + c₁ • u.1 - c₀ • P₂_wkp + F₂_wkp)) x 1) :
    ϕ.d4Lp = μ⁻¹ • (c₁ • u.deriv2Lp - c₀ • uL2 + f) := by
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let L := ev1.compLpL 2 slabMeasure1D
  have hLz (z : TauCeti.Wkp volume unitIntervalOpens 2 2) :
      (L (TauCeti.Wkp.iteratedGradient 1 z) : ℝ → ℝ) =ᵐ[slabMeasure1D]
        fun x ↦ TauCeti.Wkp.iteratedGradient 1 z x 1 :=
    ev1.coeFn_compLpL (p := 2) (μ := slabMeasure1D) _
  have hL0 : L (TauCeti.Wkp.iteratedGradient 1 oneWkp) = 0 :=
    Lp.ext ((hLz _).trans (hone_d2.trans (Lp.coeFn_zero ℝ 2 slabMeasure1D).symm))
  have hL1 : L (TauCeti.Wkp.iteratedGradient 1 idWkp) = 0 :=
    Lp.ext ((hLz _).trans (hid_d2.trans (Lp.coeFn_zero ℝ 2 slabMeasure1D).symm))
  have hL2 : L (TauCeti.Wkp.iteratedGradient 1 u.1) = u.deriv2Lp :=
    Lp.ext ((hLz _).trans ((TauCeti.Wkp.gradient_derivW1pL_ae u.1).symm.trans
      (.of_forall fun _ ↦ by rw [u.deriv2Lp_def])))
  have hL3 : L (TauCeti.Wkp.iteratedGradient 1 P₂_wkp) = uL2 :=
    Lp.ext ((hLz _).trans (hP₂_d2.trans huL2))
  have hL4 : L (TauCeti.Wkp.iteratedGradient 1 F₂_wkp) = f := Lp.ext ((hLz _).trans hF₂_d2)
  have hAdd (x y : TauCeti.Wkp volume unitIntervalOpens 2 2) :
      L (TauCeti.Wkp.iteratedGradient 1 (x + y)) =
        L (TauCeti.Wkp.iteratedGradient 1 x) + L (TauCeti.Wkp.iteratedGradient 1 y) := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_add, map_add,
      TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  have hSub (x y : TauCeti.Wkp volume unitIntervalOpens 2 2) :
      L (TauCeti.Wkp.iteratedGradient 1 (x - y)) =
        L (TauCeti.Wkp.iteratedGradient 1 x) - L (TauCeti.Wkp.iteratedGradient 1 y) := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_sub, map_sub,
      TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  have hSmul (c : ℝ) (x : TauCeti.Wkp volume unitIntervalOpens 2 2) :
      L (TauCeti.Wkp.iteratedGradient 1 (c • x)) =
        c • L (TauCeti.Wkp.iteratedGradient 1 x) := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_smul, map_smul,
      TauCeti.Wkp.iteratedGradientL_apply]
  rw [Lp.ext (hϕ_d4.trans
    (hLz (μ⁻¹ • (a • oneWkp + b • idWkp + c₁ • u.1 - c₀ • P₂_wkp + F₂_wkp))).symm)]
  simp only [hSmul, hAdd, hSub, hL0, hL1, hL2, hL3, hL4, smul_zero, add_zero, zero_add]

end Papers.arxiv_2512_23946
