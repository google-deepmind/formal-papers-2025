module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, María Fernanda Natale,
   José Abel Semitiel, Domingo Alberto Tarzia, "Relationship among solutions for three-phase
   change problems with Robin, Dirichlet, and Neumann boundary conditions", arXiv:2502.05545,
   https://arxiv.org/abs/2502.05545. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05545.Roots

/-!
# Section 2 Source Discrepancy Counterexamples

This module formalizes rigorous counterexamples to three typographical and domain errors in
Section 2 of `BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`).

## Main declarations

- `Papers.arxiv_2502_05545.stefan1_eq_literal_ne`: counterexample to the double-minus
  right-hand side of Eq. (2.25) (where the minus sign printed on the second term should be a plus
  sign).
- `Papers.arxiv_2502_05545.xi2_typo_ratio_ne`: counterexample to the inverted diffusivity
  ratio $\sqrt{\alpha_1/\alpha_2}$ printed in Eq. (2.31).
- `Papers.arxiv_2502_05545.spurious_root_Q_eq_Pcomp_in_Ioo`: counterexample proving that
  Eq. (2.56) $Q(z) = P(\xi_2(z))$ admits a spurious root in $(0, z_0)$ when
  stated on $z \ge 0$ rather than $z > z_0$.

## Source correspondence

`BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`), Section 2:
- Eq. (2.25): `stefan1_eq_literal_ne`.
- Eq. (2.31): `xi2_typo_ratio_ne`.
- Eq. (2.56): `spurious_root_Q_eq_Pcomp_in_Ioo`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_05545

open TauCeti.Real

/-- Counterexample to the sign error in Eq. (2.25): both terms on the
printed right-hand side carry minus signs and are therefore strictly negative, whereas
$0 < \xi_1$ (the minus sign on the second term should be a plus sign). -/
theorem stefan1_eq_literal_ne {p : StefanParams} (hp : IsThreePhaseParams p)
    {ξ₂ ξ₁ : ℝ} (hξ₂ : 0 < ξ₂) (hord : ξ₂ < ξ₁) :
    ξ₁ ≠ -(p.k1 / (p.delta1 * p.alpha1 * Real.sqrt Real.pi)) *
      ((p.C - p.D) * Real.exp (-ξ₁ ^ 2) / erfc ξ₁) -
      (p.k2 / (p.delta1 * Real.sqrt (Real.pi * p.alpha1 * p.alpha2))) *
      ((p.B - p.C) * Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) := by
  have hξ₁ : 0 < ξ₁ := hξ₂.trans hord
  have hr : 0 < Real.sqrt (p.alpha1 / p.alpha2) :=
    Real.sqrt_pos.mpr (div_pos hp.alpha1_pos hp.alpha2_pos)
  have ht1 : 0 < (p.k1 / (p.delta1 * p.alpha1 * Real.sqrt Real.pi)) *
      ((p.C - p.D) * Real.exp (-ξ₁ ^ 2) / erfc ξ₁) := by
    have hk1 := hp.k1_pos; have hd1 := hp.delta1_pos; have ha1 := hp.alpha1_pos
    have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hCD : 0 < p.C - p.D := sub_pos.mpr hp.D_lt_C
    have hex := Real.exp_pos (-ξ₁ ^ 2)
    have her := erfc_pos ξ₁
    positivity
  have ht2 : 0 < (p.k2 / (p.delta1 * Real.sqrt (Real.pi * p.alpha1 * p.alpha2))) *
      ((p.B - p.C) * Real.exp (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2)) /
        (erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
          erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)))) := by
    have hk2 := hp.k2_pos; have hd1 := hp.delta1_pos
    have hsp := Real.sqrt_pos.mpr (mul_pos (mul_pos Real.pi_pos hp.alpha1_pos) hp.alpha2_pos)
    have hBC : 0 < p.B - p.C := sub_pos.mpr hp.C_lt_B
    have hex := Real.exp_pos (-ξ₁ ^ 2 * (p.alpha1 / p.alpha2))
    have hden : 0 < erf (ξ₁ * Real.sqrt (p.alpha1 / p.alpha2)) -
        erf (ξ₂ * Real.sqrt (p.alpha1 / p.alpha2)) :=
      sub_pos.mpr (strictMono_erf (mul_lt_mul_of_pos_right hord hr))
    positivity
  linarith

/-- Counterexample to the inverted diffusivity ratio $\sqrt{\alpha_1/\alpha_2}$ printed in
Eq. (2.31): whenever $\alpha_1 \ne \alpha_2$ and $z_0 < \xi_1$,
the printed expression does not satisfy
$\mathrm{erf}(\xi_2 \sqrt{\alpha_1/\alpha_2}) = H(\xi_1)$. -/
theorem xi2_typo_ratio_ne {p : StefanParams} (hp : IsThreePhaseParams p)
    (hne : p.alpha1 ≠ p.alpha2) {ξ₁ : ℝ} (hz : z0 p < ξ₁) :
    erf ((Real.sqrt (p.alpha1 / p.alpha2) * Real.erfInv (Hfun p ξ₁)) *
      Real.sqrt (p.alpha1 / p.alpha2)) ≠ Hfun p ξ₁ := by
  have hmem : Hfun p ξ₁ ∈ Ioo (-1) 1 := Hfun_mem_Ioo_of_gt_z0 hp hz
  have hpos : 0 < Real.erfInv (Hfun p ξ₁) :=
    Real.erfInv_pos_iff.mpr ⟨(Hfun_pos_iff hp ((z0_pos hp).le.trans hz.le)).mpr hz, hmem.2⟩
  intro heq
  have heq' : Real.sqrt (p.alpha1 / p.alpha2) * Real.erfInv (Hfun p ξ₁) *
      Real.sqrt (p.alpha1 / p.alpha2) = Real.erfInv (Hfun p ξ₁) := by
    apply strictMono_erf.injective
    rwa [Real.erf_erfInv hmem]
  have hsq : Real.sqrt (p.alpha1 / p.alpha2) * Real.sqrt (p.alpha1 / p.alpha2) =
      p.alpha1 / p.alpha2 := Real.mul_self_sqrt (div_pos hp.alpha1_pos hp.alpha2_pos).le
  have hratio : p.alpha1 / p.alpha2 = 1 := by
    have hmul : (p.alpha1 / p.alpha2) * Real.erfInv (Hfun p ξ₁) =
        1 * Real.erfInv (Hfun p ξ₁) := by
      calc (p.alpha1 / p.alpha2) * Real.erfInv (Hfun p ξ₁)
          = (Real.sqrt (p.alpha1 / p.alpha2) * Real.sqrt (p.alpha1 / p.alpha2)) *
              Real.erfInv (Hfun p ξ₁) := by rw [hsq]
        _ = (Real.sqrt (p.alpha1 / p.alpha2) * Real.erfInv (Hfun p ξ₁)) *
              Real.sqrt (p.alpha1 / p.alpha2) := by ring
        _ = 1 * Real.erfInv (Hfun p ξ₁) := by rw [heq', one_mul]
    exact mul_right_cancel₀ hpos.ne' hmul
  exact hne ((div_eq_one_iff_eq hp.alpha2_pos.ne').mp hratio)

/-- Counterexample showing that Eq. (2.56) $Q(z) = P(\xi_2(z))$ admits
a spurious root in $(0, z_0)$ when stated on $z \ge 0$ rather than $z > z_0$, even under the
strict parameter regime $\alpha_3 < \alpha_2$, with $H(z) \in (-1, 1)$ (so $\mathrm{erf}^{-1}$
is evaluated strictly inside its domain) and $\xi_2(z) < 0$. -/
theorem spurious_root_Q_eq_Pcomp_in_Ioo :
    ∃ p : StefanParams, ∃ q₀ : ℝ,
      IsThreePhaseParams p ∧ p.alpha3 < p.alpha2 ∧ q2 p < q₀ ∧
        ∃ z ∈ Ioo 0 (z0 p),
          Hfun p z ∈ Ioo (-1) 1 ∧ xi2Of p z < 0 ∧ Qfun p z = Pcomp p q₀ z := by
  let p0 : StefanParams :=
    { k1 := 1, k2 := 1, k3 := 1, c1 := 1, c2 := 1, c3 := 1,
      rho := 1, l1 := 1, l2 := 1, B := 2, C := 1, D := 0 }
  have hp0 : IsThreePhaseParams p0 := by
    rw [isThreePhaseParams_iff, StefanParams.alpha2_def, StefanParams.alpha3_def]
    dsimp [p0]; norm_num
  let zb : ℝ := Real.exp 1 + 1
  have hzb_pos : 0 < zb := by dsimp [zb]; positivity
  have hphi0_pos : 0 < phi p0 zb := phi_pos_of_nonneg hp0 hzb_pos.le
  let Bval : ℝ := 2 + 2 * Real.sqrt Real.pi * Real.exp (zb ^ 2) * phi p0 zb
  have hB_gt2 : 2 < Bval := by
    have hsp := Real.sqrt_pos.mpr Real.pi_pos
    have hexp := Real.exp_pos (zb ^ 2)
    dsimp [Bval]
    exact lt_add_of_pos_right 2 (by positivity)
  let pBase : StefanParams :=
    { k1 := 1, k2 := 1, k3 := 1, c1 := 1, c2 := 1, c3 := 1,
      rho := 1, l1 := 1, l2 := 1, B := Bval, C := 1, D := 0 }
  have hpBase : IsThreePhaseParams pBase := by
    rw [isThreePhaseParams_iff, StefanParams.alpha2_def, StefanParams.alpha3_def]
    dsimp [pBase]
    norm_num [hB_gt2]
    linarith
  let k3val : ℝ := 1 / (q2 pBase + 2)
  have hk3_pos : 0 < k3val := by
    have := q2_pos hpBase; dsimp [k3val]; positivity
  have hk3_lt1 : k3val < 1 := by
    have hq := q2_pos hpBase
    dsimp [k3val]; rw [div_lt_one (by positivity)]; linarith
  let p : StefanParams :=
    { k1 := 1, k2 := 1, k3 := k3val, c1 := 1, c2 := 1, c3 := 1,
      rho := 1, l1 := 1, l2 := 1, B := Bval, C := 1, D := 0 }
  have hp : IsThreePhaseParams p := by
    rw [isThreePhaseParams_iff, StefanParams.alpha2_def, StefanParams.alpha3_def]
    dsimp [p]
    refine ⟨zero_lt_one, zero_lt_one, hk3_pos, zero_lt_one, zero_lt_one, zero_lt_one,
      zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by linarith, by linarith⟩
  have ha1 : p.alpha1 = 1 := by rw [StefanParams.alpha1_def]; dsimp [p]; norm_num
  have ha2 : p.alpha2 = 1 := by rw [StefanParams.alpha2_def]; dsimp [p]; norm_num
  have ha3 : p.alpha3 = k3val := by rw [StefanParams.alpha3_def]; dsimp [p]; ring
  have hphi_eq : phi p = phi p0 := by
    ext z; rw [phi_def, phi_def, StefanParams.ste1_def, StefanParams.ste1_def]
  have hphi_base_eq : phi pBase = phi p0 := by
    ext z; rw [phi_def, phi_def, StefanParams.ste1_def, StefanParams.ste1_def]
  have hH_zb : Hfun p zb < -1 := by
    rw [Hfun_def, ha1, ha2, div_one, Real.sqrt_one, mul_one, mul_one, hphi_eq,
      StefanParams.ste2_def]
    dsimp [p]
    have hterm : 2 < ((Bval - 1) / Real.sqrt Real.pi) *
        (Real.exp (-zb ^ 2) / phi p0 zb) := by
      have hBsub : Bval - 1 = 1 + 2 * Real.sqrt Real.pi * Real.exp (zb ^ 2) * phi p0 zb := by
        dsimp [Bval]; ring
      rw [hBsub, Real.exp_neg]
      have hexp_ne : Real.exp (zb ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      have hphi_ne : phi p0 zb ≠ 0 := hphi0_pos.ne'
      have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hmul : (1 + 2 * Real.sqrt Real.pi * Real.exp (zb ^ 2) * phi p0 zb) /
          Real.sqrt Real.pi * ((Real.exp (zb ^ 2))⁻¹ / phi p0 zb) =
          2 + ((Real.exp (zb ^ 2))⁻¹ / phi p0 zb) / Real.sqrt Real.pi := by
        field_simp [hexp_ne, hphi_ne, hsp_ne]
        ring
      rw [hmul]
      have hrem : 0 < ((Real.exp (zb ^ 2))⁻¹ / phi p0 zb) / Real.sqrt Real.pi := by
        positivity
      linarith
    have herf1 : erf zb < 1 := erf_lt_one zb
    have h1eq : (1 : ℝ) * (Bval - 1) / 1 / Real.sqrt Real.pi *
        Real.sqrt (1 * 1 / (1 * 1)) * (Real.exp (-zb ^ 2 * 1) / phi p0 zb) =
        ((Bval - 1) / Real.sqrt Real.pi) * (Real.exp (-zb ^ 2) / phi p0 zb) := by
      norm_num
    linarith
  have hH0 : Hfun p 0 < -erf 1 := by
    have hmono := (strictMonoOn_Hfun hp).monotoneOn le_rfl hzb_pos.le hzb_pos.le
    linarith [erf_lt_one (1 : ℝ)]
  have herf_neg : -erf 1 ∈ Icc (Hfun p 0) (Hfun p (z0 p)) := by
    rw [Hfun_z0 hp]
    exact ⟨hH0.le, neg_nonpos.mpr (erf_nonneg zero_le_one)⟩
  obtain ⟨za, hza_mem, hHza⟩ :=
    intermediate_value_Icc (z0_pos hp).le
      ((continuousOn_Hfun hp).mono fun _ hx ↦ hx.1) herf_neg
  have hza_pos : 0 < za := by
    rcases eq_or_lt_of_le hza_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hza_lt : za < z0 p := by
    rcases eq_or_lt_of_le hza_mem.2 with rfl | hlt
    · have := erf_pos zero_lt_one; linarith [Hfun_z0 hp, hHza]
    · exact hlt
  have hzb_lt_za : zb < za := by
    by_contra hle
    push Not at hle
    have hmono := (strictMonoOn_Hfun hp).monotoneOn hza_pos.le hzb_pos.le hle
    linarith [erf_lt_one (1 : ℝ)]
  have hQ_za : Real.exp 1 + 1 < Qfun p za := by
    have hQ_lt : Qfun p zb < Qfun p za :=
      strictMonoOn_Qfun hp hzb_pos.le hza_pos.le hzb_lt_za
    have hQ_zb : zb < Qfun p zb := by
      rw [Qfun_def, ha1, ha2, div_one]
      dsimp [p]
      rw [one_mul, mul_one]
      have hexp_ge : 1 ≤ Real.exp (zb ^ 2) := by
        rw [Real.one_le_exp_iff]; exact sq_nonneg zb
      have hphi_gt : zb < phi p zb := phi_gt_id hp zb
      nlinarith
    linarith
  have hxi2_za : xi2Of p za = -1 := by
    rw [xi2Of_def, ha1, ha2, div_one, Real.sqrt_one, one_mul, hHza, ← erf_neg,
      Real.erfInv_erf]
  have hq2_eq : q2 p = q2 pBase := by
    have hHeq : Hfun p = Hfun pBase := by
      ext z; rw [Hfun_def, Hfun_def, ha1, ha2, hphi_eq, hphi_base_eq,
        StefanParams.alpha1_def, StefanParams.alpha2_def,
        StefanParams.ste2_def, StefanParams.ste2_def]
      dsimp [p, pBase]
      norm_num
    have hz0_eq : z0 p = z0 pBase :=
      z0_unique hpBase (z0_pos hp).le (by rw [← hHeq, Hfun_z0 hp])
    rw [q2_def, q2_def, hz0_eq, ha1, ha2, StefanParams.alpha1_def, StefanParams.alpha2_def]
    dsimp [p, pBase]
    ring_nf
  let q₀ : ℝ := q2 p + 1
  have hq0 : q2 p < q₀ := lt_add_one _
  have hP_za : Pcomp p q₀ za < Qfun p za := by
    rw [Pcomp_def, hxi2_za, Pfun_def, ha1, ha2, ha3, div_one]
    dsimp [p]
    have h1 : (-1 : ℝ) ^ 2 * 1 = 1 := by ring
    have h2 : -(-1 : ℝ) ^ 2 * (1 / k3val) = -(q2 pBase + 2) := by
      dsimp [k3val]; field_simp [hk3_pos.ne']
    rw [h1, h2]
    have hexp_bound : q₀ * Real.exp (-(q2 pBase + 2)) ≤ 1 / Real.exp 1 := by
      rw [show -(q2 pBase + 2) = -1 + -(q2 pBase + 1) by ring, Real.exp_add, Real.exp_neg,
        ← one_div, ← mul_assoc]
      have hle1 : q₀ * Real.exp (-(q2 pBase + 1)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        dsimp [q₀]; rw [hq2_eq]
        linarith [Real.add_one_le_exp (q2 pBase + 1)]
      calc q₀ * (1 / Real.exp 1) * Real.exp (-(q2 pBase + 1))
          = (q₀ * Real.exp (-(q2 pBase + 1))) * (1 / Real.exp 1) := by ring
        _ ≤ 1 * (1 / Real.exp 1) :=
            mul_le_mul_of_nonneg_right hle1 (one_div_nonneg.mpr (Real.exp_pos 1).le)
        _ = 1 / Real.exp 1 := one_mul _
    have hlin : Real.exp 1 * (1 + q₀ * Real.exp (-(q2 pBase + 2))) ≤
        Real.exp 1 + 1 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos 1).le
      rw [mul_one_div_cancel (Real.exp_pos 1).ne'] at hmul
      linarith
    have hconst : q₀ / 1 * Real.sqrt (1 / (1 * 1)) = q₀ := by norm_num
    rw [hconst]
    linarith
  have hP_z0 : Qfun p (z0 p) < Pcomp p q₀ (z0 p) :=
    (Qfun_z0_lt_Pcomp_z0_iff hp q₀).mpr hq0
  have hxi2_cont : ContinuousOn (xi2Of p) (Icc za (z0 p)) := by
    rw [show xi2Of p = fun z ↦ Real.sqrt (p.alpha2 / p.alpha1) * Real.erfInv (Hfun p z) from
      funext fun z ↦ xi2Of_def p z]
    refine continuousOn_const.mul (Real.continuousOn_erfInv.comp
      ((continuousOn_Hfun hp).mono fun x hx ↦ hza_pos.le.trans hx.1) fun x hx ↦ ?_)
    have hlo : -erf 1 ≤ Hfun p x :=
      hHza ▸ (strictMonoOn_Hfun hp).monotoneOn hza_pos.le (hza_pos.le.trans hx.1) hx.1
    have hhi : Hfun p x ≤ 0 :=
      Hfun_z0 hp ▸ (strictMonoOn_Hfun hp).monotoneOn (hza_pos.le.trans hx.1) (z0_pos hp).le hx.2
    exact ⟨by linarith [erf_lt_one (1 : ℝ)], by linarith⟩
  have hPcomp_cont : ContinuousOn (Pcomp p q₀) (Icc za (z0 p)) := by
    rw [show Pcomp p q₀ = Pfun p q₀ ∘ xi2Of p from funext fun z ↦ Pcomp_def p q₀ z]
    exact (continuous_Pfun p q₀).continuousOn.comp hxi2_cont (Set.mapsTo_univ _ _)
  have hcont : ContinuousOn (fun z ↦ Pcomp p q₀ z - Qfun p z) (Icc za (z0 p)) :=
    hPcomp_cont.sub (continuous_Qfun p).continuousOn
  have hmem0 : (0 : ℝ) ∈ Icc (Pcomp p q₀ za - Qfun p za) (Pcomp p q₀ (z0 p) - Qfun p (z0 p)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨zr, hzr_mem, hzr_eq⟩ := intermediate_value_Icc hza_lt.le hcont hmem0
  have hza_lt_zr : za < zr := by
    rcases eq_or_lt_of_le hzr_mem.1 with rfl | hgt
    · linarith
    · exact hgt
  have hzr_lt_z0 : zr < z0 p := by
    rcases eq_or_lt_of_le hzr_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hzr_pos : 0 < zr := hza_pos.trans hza_lt_zr
  have hH_lo : -erf 1 < Hfun p zr := by
    rw [← hHza]
    exact strictMonoOn_Hfun hp hza_pos.le hzr_pos.le hza_lt_zr
  have hH_hi : Hfun p zr < 0 := by
    rw [← Hfun_z0 hp]
    exact strictMonoOn_Hfun hp hzr_pos.le (z0_pos hp).le hzr_lt_z0
  have hH_mem : Hfun p zr ∈ Ioo (-1) 1 :=
    ⟨by linarith [erf_lt_one (1 : ℝ)], by linarith⟩
  have hxi2_neg : xi2Of p zr < 0 := by
    rw [xi2Of_def]
    have herfInv_neg : Real.erfInv (Hfun p zr) < 0 := by
      rw [← strictMono_erf.lt_iff_lt, Real.erf_erfInv hH_mem, erf_zero]
      exact hH_hi
    have hsqrt_pos : 0 < Real.sqrt (p.alpha2 / p.alpha1) :=
      Real.sqrt_pos.mpr (div_pos hp.alpha2_pos hp.alpha1_pos)
    exact mul_neg_of_pos_of_neg hsqrt_pos herfInv_neg
  refine ⟨p, q₀, hp, ?_, hq0, zr, ⟨hzr_pos, hzr_lt_z0⟩, hH_mem, hxi2_neg,
    (sub_eq_zero.mp hzr_eq).symm⟩
  rw [ha3, ha2]
  exact hk3_lt1

end Papers.arxiv_2502_05545
