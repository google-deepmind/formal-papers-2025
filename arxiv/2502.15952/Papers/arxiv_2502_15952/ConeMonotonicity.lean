module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.KKTLocal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Sided KKT Cone Monotonicity (`inn_pd_ineq`)

Formalization of Lemma `\label{inn_pd_ineq}` from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `ncf_cone_one_sided_lipschitz_two_boundedRatio`: bounded-ratio (`t₂ ≤ M * t₁`) one-sided KKT cone
  inequality for `L = 2`.
* `ncf_cone_one_sided_lipschitz_gt_two`: unconditional one-sided KKT cone inequality across all
  `0 ≤ t₁ ≤ t₂` for any real homogeneity degree `L > 2`.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{inn_pd_ineq}`: `ncf_cone_one_sided_lipschitz_two_boundedRatio`,
    `ncf_cone_one_sided_lipschitz_gt_two`.

## Formalization Notes

* Lemma `\label{inn_pd_ineq}` fails unconditionally for `L = 2` as `t₂ / t₁ → ∞`, because the
  exponent `(L - 2)` on `t` vanishes when `L = 2` while the $O(\|b\|^3)$ cross-term grows
  linearly in `t = t₂ / t₁`. `ncf_cone_one_sided_lipschitz_two_boundedRatio` records the
  bounded-ratio form (`t₂ ≤ M * t₁`) needed downstream, and
  `ncf_cone_one_sided_lipschitz_gt_two` proves the unbounded-ratio statement for all `L > 2`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section ConeMonotonicity

variable {d k n : ℕ}

/-- **Lemma `inn_pd_ineq`, 2-homogeneous bounded-ratio form (`L = 2`)**: near a
$\Delta$-second-order KKT point `w_*` and for any ray ratio bound `1 ≤ M`, there exists `γ > 0`
such that for all unit `w` with `1 - γ ≤ ⟪w, w_*⟫` and all `0 ≤ t₁ ≤ t₂ ≤ M * t₁`,
`⟪∇ N (t₁ • w) - ∇ N (t₂ • w_*), t₁ • w - t₂ • w_*⟫ ≤ 2 N(w_*) ‖t₁ • w - t₂ • w_*‖ ^ 2`. -/
theorem ncf_cone_one_sided_lipschitz_two_boundedRatio
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ γ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 → 1 - γ ≤ ⟪w, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ M * t₁ →
        ⟪∇ (neuralCorrelation H x y ℓ) (t₁ • w) -
            ∇ (neuralCorrelation H x y ℓ) (t₂ • wstar),
          t₁ • w - t₂ • wstar⟫_ℝ ≤
          2 * neuralCorrelation H x y ℓ wstar * ‖t₁ • w - t₂ • wstar‖ ^ 2 := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hN_diff := neuralCorrelation_differentiable hH x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  let ε₀ : ℝ := Δ / (2 * (2 + M))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ₀, hδ₀, hall⟩ := ncf_approx_at_second_order_kkt hH x y ℓ hkkt hε₀
  let ssq_lim : ℝ := min (1 / 2) (δ₀ ^ 2 / 2)
  have hssq_pos : 0 < ssq_lim := by positivity
  let γ : ℝ := min (1 / 2) (ssq_lim / 8)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, fun w hw hinner t₁ t₂ ht₁ ht₁₂ ht₂M ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have ht₂0 : t₂ = 0 := by linarith
    simp [ht₂0]
  · obtain ⟨hc_pos, hh_sq_le⟩ := norm_sq_tangent_le_of_inner_ge hw hwstar (min_le_left _ _) hinner
    let c : ℝ := ⟪w, wstar⟫_ℝ
    let h : EuclideanSpace ℝ (Fin k) := c⁻¹ • w - wstar
    obtain ⟨horth, hw_eq, hc_pow, _, hcle⟩ := unit_cone_decomp hw hwstar hc_pos
    set xsq : ℝ := ‖h‖ ^ 2
    have hx_nn : 0 ≤ xsq := sq_nonneg ‖h‖
    have hx_le_lim : xsq ≤ ssq_lim :=
      hh_sq_le.trans (by linarith [min_le_right (1 / 2 : ℝ) (ssq_lim / 8)])
    have hx_half : xsq ≤ 1 / 2 := hx_le_lim.trans (min_le_left _ _)
    have hh_lt_δ₀ : ‖h‖ < δ₀ := by
      have : ‖h‖ ^ 2 < δ₀ ^ 2 := by
        calc ‖h‖ ^ 2 = xsq := rfl
          _ ≤ δ₀ ^ 2 / 2 := hx_le_lim.trans (min_le_right _ _)
          _ < δ₀ ^ 2 := by linarith [sq_pos_of_pos hδ₀]
      exact lt_of_pow_lt_pow_left₀ 2 hδ₀.le this
    let t : ℝ := t₂ / t₁
    have ht_ge : 1 ≤ t := (one_le_div ht₁_pos).mpr ht₁₂
    have ht_le : t ≤ M := (div_le_iff₀ ht₁_pos).mpr ht₂M
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht_ge
    have ht₂_eq : t₂ = t₁ * t := by dsimp [t]; field_simp [ht₁_pos.ne']
    have hgrad_scale :
        ∇ N (t₁ • w) - ∇ N (t₂ • wstar) = t₁ • (∇ N w - ∇ N (t • wstar)) := by
      dsimp only [N]
      rw [euler_gradient_smul hN_hom ht₁_pos w,
        euler_gradient_smul hN_hom (lt_of_lt_of_le ht₁_pos ht₁₂) wstar,
        euler_gradient_smul hN_hom ht_pos wstar, ht₂_eq]
      simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_sub, smul_smul]
    have hvec_scale : t₁ • w - t₂ • wstar = t₁ • (w - t • wstar) := by
      rw [ht₂_eq, smul_sub, smul_smul]
    have hscale_eq :
        ⟪∇ N (t₁ • w) - ∇ N (t₂ • wstar), t₁ • w - t₂ • wstar⟫_ℝ -
          2 * N wstar * ‖t₁ • w - t₂ • wstar‖ ^ 2 =
          t₁ ^ 2 * (⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
            2 * N wstar * ‖w - t • wstar‖ ^ 2) := by
      rw [hgrad_scale, hvec_scale, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht₁_pos.le, mul_pow]
      ring
    suffices hred :
        ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ - 2 * N wstar * ‖w - t • wstar‖ ^ 2 ≤ 0 by
      have := mul_le_mul_of_nonneg_left hred (sq_nonneg t₁)
      rw [mul_zero, ← hscale_eq] at this
      exact sub_nonpos.mp this
    let lamstar : ℝ := 2 * N wstar
    have hgrad_wstar : ∇ N wstar = lamstar • wstar :=
      secondOrderKKT_gradient_eq hN_hom (hkkt.1.differentiableAt (by norm_num))
        hkkt.toFirstOrderKKT
    have hgrad_twstar : ∇ N (t • wstar) = (t * lamstar) • wstar := by
      rw [euler_gradient_smul hN_hom ht_pos wstar, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one, hgrad_wstar, smul_smul]
    have hinner_exp : ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ =
        2 * N w + t ^ 2 * lamstar - t * lamstar * c - t * ⟪∇ N w, wstar⟫_ℝ := by
      have hw_self : ⟪∇ N w, w⟫_ℝ = 2 * N w := hN_hom.inner_gradient_self (hN_diff w)
      have htw_self : ⟪∇ N (t • wstar), t • wstar⟫_ℝ = t ^ 2 * lamstar := by
        rw [hgrad_twstar, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hwstar]
        ring
      have htw_w : ⟪∇ N (t • wstar), w⟫_ℝ = t * lamstar * c := by
        rw [hgrad_twstar, real_inner_smul_left, real_inner_comm]
      have hw_tw : ⟪∇ N w, t • wstar⟫_ℝ = t * ⟪∇ N w, wstar⟫_ℝ := real_inner_smul_right _ _ _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hw_self, htw_self, htw_w, hw_tw]
      ring
    have hnorm_wt : ‖w - t • wstar‖ ^ 2 = 1 + t ^ 2 - 2 * t * c := by
      rw [norm_sub_sq_real, hw, norm_smul, Real.norm_of_nonneg ht_pos.le, hwstar, mul_one,
        real_inner_smul_right]
      dsimp [c]; ring
    have hdiff_id : ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
        2 * N wstar * ‖w - t • wstar‖ ^ 2 =
        2 * N w - lamstar - t * (⟪∇ N w, wstar⟫_ℝ - lamstar * c) := by
      rw [hinner_exp, hnorm_wt]
      dsimp [lamstar]; ring
    let B : ℝ := fderiv ℝ (fderiv ℝ N) wstar h h
    have hB_le : B ≤ (lamstar - Δ) * xsq := fderiv_two_quadratic_bound_of_orth hN_hom hkkt horth
    let r₁ : ℝ := N (wstar + h) - N wstar - (1 / 2 : ℝ) * B
    let r₂ : ℝ := ⟪∇ N (wstar + h), wstar⟫_ℝ - lamstar
    have hr₁ : |r₁| ≤ ε₀ * xsq := (hall h horth hh_lt_δ₀).1
    have hr₂ : |r₂| ≤ ε₀ * xsq := by
      have h2 := (hall h horth hh_lt_δ₀).2
      rw [show (2 - 2 : ℝ) / 2 = 0 by norm_num, zero_mul, add_zero] at h2
      simpa only [r₂, lamstar, N] using h2
    have h2Nw : 2 * N w = c ^ 2 * (lamstar + B + 2 * r₁) := by
      have hw' : w = c • (wstar + h) := hw_eq
      have hhom : N (c • (wstar + h)) = c ^ (2 : ℝ) * N (wstar + h) := hN_hom hc_pos (wstar + h)
      rw [hw', hhom, Real.rpow_two]
      dsimp only [r₁, lamstar, N]; ring
    have hGNw : ⟪∇ N w, wstar⟫_ℝ = c * (lamstar + r₂) := by
      have hw' : w = c • (wstar + h) := hw_eq
      have hgrad : ∇ N (c • (wstar + h)) = c ^ (2 - 1 : ℝ) • ∇ N (wstar + h) :=
        euler_gradient_smul hN_hom hc_pos (wstar + h)
      rw [hw', hgrad, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_inner_smul_left]
      dsimp only [r₂, N]; ring
    have hc_sq : c ^ 2 * (1 + xsq) = 1 := by
      have : c ^ 2 = (1 + xsq) ^ (-1 : ℝ) := by
        dsimp only [c]
        rw [hc_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [this, Real.rpow_neg_one, inv_mul_cancel₀ (by positivity)]
    have hc_sq_eq_inv : c ^ 2 = (1 + xsq)⁻¹ := by
      calc c ^ 2 = c ^ 2 * (1 + xsq) * (1 + xsq)⁻¹ := by
            field_simp [(by linarith only [hx_nn] : 1 + xsq ≠ 0)]
        _ = 1 * (1 + xsq)⁻¹ := by rw [hc_sq]
        _ = (1 + xsq)⁻¹ := one_mul _
    have hc_sq_ge : (2 / 3 : ℝ) ≤ c ^ 2 := by
      rw [hc_sq_eq_inv, le_inv_comm₀ (by norm_num) (by linarith only [hx_nn])]
      linarith only [hx_half]
    have hc_sq_le : c ^ 2 ≤ 1 := by
      rw [hc_sq_eq_inv]
      exact inv_le_one_of_one_le₀ (by linarith only [hx_nn])
    have hsub_id : 2 * N w - lamstar - t * (⟪∇ N w, wstar⟫_ℝ - lamstar * c) =
        c ^ 2 * (B - lamstar * xsq) + 2 * c ^ 2 * r₁ - t * c * r₂ := by
      rw [h2Nw, hGNw]
      have hid : c ^ 2 * lamstar - lamstar = -c ^ 2 * lamstar * xsq := by
        calc c ^ 2 * lamstar - lamstar
            = c ^ 2 * lamstar - (c ^ 2 * (1 + xsq)) * lamstar := by rw [hc_sq]; ring
          _ = -c ^ 2 * lamstar * xsq := by ring
      calc c ^ 2 * (lamstar + B + 2 * r₁) - lamstar -
              t * (c * (lamstar + r₂) - lamstar * c)
          = (c ^ 2 * lamstar - lamstar) + c ^ 2 * B + 2 * c ^ 2 * r₁ - t * c * r₂ := by ring
        _ = c ^ 2 * (B - lamstar * xsq) + 2 * c ^ 2 * r₁ - t * c * r₂ := by rw [hid]; ring
    have hmain_le : c ^ 2 * (B - lamstar * xsq) ≤ -(2 / 3 : ℝ) * Δ * xsq := by
      have h1 : B - lamstar * xsq ≤ -Δ * xsq := by linarith only [hB_le]
      have hneg : -Δ * xsq ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ.le) hx_nn
      calc c ^ 2 * (B - lamstar * xsq) ≤ c ^ 2 * (-Δ * xsq) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
        _ = (-Δ * xsq) * c ^ 2 := by ring
        _ ≤ (-Δ * xsq) * (2 / 3 : ℝ) := mul_le_mul_of_nonpos_left hc_sq_ge hneg
        _ = -(2 / 3 : ℝ) * Δ * xsq := by ring
    have herr_le : 2 * c ^ 2 * r₁ - t * c * r₂ ≤ (2 + M) * ε₀ * xsq := by
      have h1 : 2 * c ^ 2 * r₁ ≤ 2 * ε₀ * xsq := by
        calc 2 * c ^ 2 * r₁ ≤ 2 * c ^ 2 * |r₁| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ 2 * 1 * (ε₀ * xsq) := by gcongr
          _ = 2 * ε₀ * xsq := by ring
      have h2 : -(t * c * r₂) ≤ M * ε₀ * xsq := by
        calc -(t * c * r₂) = (t * c) * (-r₂) := (mul_neg (t * c) r₂).symm
          _ ≤ (t * c) * |r₂| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
          _ ≤ M * 1 * (ε₀ * xsq) := by gcongr
          _ = M * ε₀ * xsq := by ring
      linarith only [h1, h2]
    rw [hdiff_id, hsub_id]
    have heps_eq : (2 + M) * ε₀ = Δ / 2 := by
      dsimp [ε₀]; field_simp [(by positivity : 2 + M ≠ 0)]
    calc c ^ 2 * (B - lamstar * xsq) + 2 * c ^ 2 * r₁ - t * c * r₂
        ≤ -(2 / 3 : ℝ) * Δ * xsq + (2 + M) * ε₀ * xsq := by linarith only [hmain_le, herr_le]
      _ = -(2 / 3 : ℝ) * Δ * xsq + (Δ / 2) * xsq := by rw [heps_eq]
      _ = -(1 / 6 : ℝ) * Δ * xsq := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hΔ.le) hx_nn

private lemma a_cone_nonneg {L t : ℝ} (hL : 2 < L) (ht : 1 ≤ t) :
    0 ≤ 1 + (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2) := by
  let a : ℝ → ℝ := fun s ↦ 1 + (L - 2) * s ^ (L - 1) - (L - 1) * s ^ (L - 2)
  have ha1 : a 1 = 0 := by simp [a]; ring
  have hcont : ContinuousOn a (Icc 1 t) := by
    refine ((continuousOn_const.add (continuousOn_const.mul ?_)).sub
      (continuousOn_const.mul ?_))
    · exact continuousOn_id.rpow_const fun s hs ↦ Or.inl ((zero_lt_one.trans_le hs.1).ne')
    · exact continuousOn_id.rpow_const fun s hs ↦ Or.inl ((zero_lt_one.trans_le hs.1).ne')
  have hderiv : ∀ s ∈ Ico 1 t,
      HasDerivWithinAt a ((L - 2) * (L - 1) * (s ^ (L - 2) - s ^ (L - 3))) (Ici s) s :=
    fun s hs ↦ by
      have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs.1).ne'
      have hd1 := Real.hasDerivAt_rpow_const (x := s) (p := L - 1) (Or.inl hs0)
      have hd2 := Real.hasDerivAt_rpow_const (x := s) (p := L - 2) (Or.inl hs0)
      have hd := ((hasDerivAt_const s (1 : ℝ)).add (hd1.const_mul (L - 2))).sub
        (hd2.const_mul (L - 1))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [show L - 1 - 1 = L - 2 by ring, show L - 2 - 1 = L - 3 by ring]
      ring
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (f := fun _ ↦ (0 : ℝ)) (f' := fun _ ↦ 0) continuousOn_const
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (by linarith only [ha1]) hcont hderiv fun s hs ↦ by
      have hpow : s ^ (L - 3) ≤ s ^ (L - 2) :=
        Real.rpow_le_rpow_of_exponent_le hs.1 (by linarith only [hL])
      have h1 : 0 ≤ L - 2 := by linarith only [hL]
      have h2 : 0 ≤ L - 1 := by linarith only [hL]
      have h3 : 0 ≤ s ^ (L - 2) - s ^ (L - 3) := sub_nonneg.mpr hpow
      positivity
  exact hle ⟨ht, le_rfl⟩

private lemma gt_two_caseA
    {L lamstar Δ c xsq B e_c err0 err1 M_0 M_1 M_p M_A C_c C_eps ε₀ K_r t a_t : ℝ}
    (hL : 2 < L) (hlam_pos : 0 < lamstar) (hΔ : 0 < Δ) (hx_nn : 0 ≤ xsq)
    (hB_le : B ≤ (lamstar - Δ) * xsq) (hec : |e_c| ≤ C_c * xsq ^ 2)
    (hct : c - 1 = -(1 / 2 : ℝ) * xsq + e_c)
    (herr0_le : |err0| ≤ M_0 * xsq ^ 2 + L * ε₀ * xsq)
    (herr1_le : |err1| ≤ M_1 * xsq ^ 2 + ε₀ * xsq)
    (hKr : K_r = L / (L - 2)) (hMp : M_p = lamstar * (2 * L - 3) * K_r ^ (L - 1) * C_c)
    (hMA : M_A = M_0 + K_r * M_1 + M_p) (hMA_nn : 0 ≤ M_A)
    (hCeps : C_eps = L + K_r) (hCeps_pos : 0 < C_eps)
    (hε₀ : ε₀ ≤ (L - 2) * lamstar / (2 * C_eps))
    (hx_lim : xsq ≤ (L - 2) * lamstar / (2 * (M_A + 1)))
    (ht_ge : 1 ≤ t) (ht_small : t ≤ K_r) (ha_nn : 0 ≤ a_t) :
    lamstar * (1 - t) * a_t + (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
      t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) +
      lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1) ≤ 0 := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
  have h1mt_a : lamstar * (1 - t) * a_t ≤ 0 := by
    have h1mt : 1 - t ≤ 0 := sub_nonpos.mpr ht_ge
    have h1 : lamstar * (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le h1mt
    exact mul_nonpos_of_nonpos_of_nonneg h1 ha_nn
  have ht_pow_ge : t ≤ t ^ (L - 1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht_ge (by linarith only [hL] : (1 : ℝ) ≤ L - 1)
  have ht_pow_le : t ^ (L - 1) ≤ K_r ^ (L - 1) :=
    Real.rpow_le_rpow ht_pos.le ht_small (by linarith only [hL])
  have hmain_A :
      (-lamstar * (L / 2) * xsq + (L / 2) * B) +
        t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B) +
        lamstar * (2 * L - 3) * t ^ (L - 1) * (-(1 / 2 : ℝ) * xsq) ≤
        -(L - 2) * lamstar * xsq := by
    have hid :
        (-lamstar * (L / 2) * xsq + (L / 2) * B) +
          t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B) +
          lamstar * (2 * L - 3) * t ^ (L - 1) * (-(1 / 2 : ℝ) * xsq) =
        ((L - t * (L - 2)) / 2) * (B - lamstar * xsq) +
          (lamstar * xsq / 2) * (t - (2 * L - 3) * t ^ (L - 1)) := by ring
    rw [hid]
    have hcoeff_nn : 0 ≤ (L - t * (L - 2)) / 2 := by
      have : t * (L - 2) ≤ K_r * (L - 2) :=
        mul_le_mul_of_nonneg_right ht_small (by linarith only [hL])
      have hKrL : K_r * (L - 2) = L := by
        rw [hKr]; field_simp [(by linarith only [hL] : L - 2 ≠ 0)]
      linarith only [this, hKrL]
    have hB_lam : B - lamstar * xsq ≤ 0 := by
      linarith only [hB_le, mul_nonneg hΔ.le hx_nn]
    have hterm1 : ((L - t * (L - 2)) / 2) * (B - lamstar * xsq) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hB_lam
    have hterm2_inner : t - (2 * L - 3) * t ^ (L - 1) ≤ -2 * (L - 2) := by
      have h1 : (2 * L - 3) * t ≤ (2 * L - 3) * t ^ (L - 1) :=
        mul_le_mul_of_nonneg_left ht_pow_ge (by linarith only [hL])
      have h2 : t - (2 * L - 3) * t = -(2 * L - 4) * t := by ring
      have h3 : -(2 * L - 4) * t ≤ -(2 * L - 4) * 1 :=
        mul_le_mul_of_nonpos_left ht_ge (by linarith only [hL])
      linarith only [h1, h2, h3]
    have hterm2 : (lamstar * xsq / 2) * (t - (2 * L - 3) * t ^ (L - 1)) ≤
        -(L - 2) * lamstar * xsq := by
      calc (lamstar * xsq / 2) * (t - (2 * L - 3) * t ^ (L - 1))
          ≤ (lamstar * xsq / 2) * (-2 * (L - 2)) :=
            mul_le_mul_of_nonneg_left hterm2_inner
              (mul_nonneg (mul_nonneg hlam_pos.le hx_nn) (by norm_num))
        _ = -(L - 2) * lamstar * xsq := by ring
    linarith only [hterm1, hterm2]
  have herr_A : err0 - t * err1 + lamstar * (2 * L - 3) * t ^ (L - 1) * e_c ≤
      C_eps * ε₀ * xsq + M_A * xsq ^ 2 := by
    have hKr_nn : 0 ≤ K_r := ht_pos.le.trans ht_small
    have he0 : err0 ≤ M_0 * xsq ^ 2 + L * ε₀ * xsq := (abs_le.mp herr0_le).2
    have he1 : -(t * err1) ≤ K_r * (M_1 * xsq ^ 2 + ε₀ * xsq) := by
      calc -(t * err1) = t * (-err1) := (mul_neg t err1).symm
        _ ≤ t * |err1| := mul_le_mul_of_nonneg_left (neg_le_abs _) ht_pos.le
        _ ≤ K_r * (M_1 * xsq ^ 2 + ε₀ * xsq) := by gcongr
    have hep : lamstar * (2 * L - 3) * t ^ (L - 1) * e_c ≤ M_p * xsq ^ 2 := by
      have h2L3 : 0 ≤ 2 * L - 3 := by linarith only [hL]
      have hpos_coeff : 0 ≤ lamstar * (2 * L - 3) * t ^ (L - 1) :=
        mul_nonneg (mul_nonneg hlam_pos.le h2L3) (Real.rpow_nonneg ht_pos.le _)
      have hKr_coeff : 0 ≤ lamstar * (2 * L - 3) * K_r ^ (L - 1) :=
        mul_nonneg (mul_nonneg hlam_pos.le h2L3) (Real.rpow_nonneg hKr_nn _)
      calc lamstar * (2 * L - 3) * t ^ (L - 1) * e_c
          ≤ lamstar * (2 * L - 3) * t ^ (L - 1) * |e_c| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hpos_coeff
        _ ≤ lamstar * (2 * L - 3) * K_r ^ (L - 1) * (C_c * xsq ^ 2) := by
            have htL1 : t ^ (L - 1) ≤ K_r ^ (L - 1) := ht_pow_le
            gcongr
        _ = M_p * xsq ^ 2 := by rw [hMp]; ring
    rw [hCeps, hMA]
    linarith only [he0, he1, hep]
  have heps_A : C_eps * ε₀ * xsq ≤ ((L - 2) * lamstar / 2) * xsq := by
    have h2 : C_eps * ε₀ ≤ (L - 2) * lamstar / 2 := by
      calc C_eps * ε₀ ≤ C_eps * ((L - 2) * lamstar / (2 * C_eps)) :=
            mul_le_mul_of_nonneg_left hε₀ hCeps_pos.le
        _ = (L - 2) * lamstar / 2 := by field_simp [hCeps_pos.ne']
    exact mul_le_mul_of_nonneg_right h2 hx_nn
  have hquad_A : M_A * xsq ^ 2 ≤ ((L - 2) * lamstar / 2) * xsq := by
    have hMA1_ne : M_A + 1 ≠ 0 := by linarith only [hMA_nn]
    have h2 : M_A * xsq ≤ (L - 2) * lamstar / 2 := by
      calc M_A * xsq ≤ (M_A + 1) * xsq := mul_le_mul_of_nonneg_right (by linarith only) hx_nn
        _ ≤ (M_A + 1) * (((L - 2) * lamstar) / (2 * (M_A + 1))) :=
            mul_le_mul_of_nonneg_left hx_lim (by linarith only [hMA_nn])
        _ = (L - 2) * lamstar / 2 := by field_simp [hMA1_ne]
    calc M_A * xsq ^ 2 = (M_A * xsq) * xsq := by ring
      _ ≤ ((L - 2) * lamstar / 2) * xsq := mul_le_mul_of_nonneg_right h2 hx_nn
  calc lamstar * (1 - t) * a_t +
          (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
          t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) +
          lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1)
      = lamstar * (1 - t) * a_t +
          ((-lamstar * (L / 2) * xsq + (L / 2) * B) +
            t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B) +
            lamstar * (2 * L - 3) * t ^ (L - 1) * (-(1 / 2 : ℝ) * xsq)) +
          (err0 - t * err1 + lamstar * (2 * L - 3) * t ^ (L - 1) * e_c) := by
        rw [hct]; ring
    _ ≤ 0 + (-(L - 2) * lamstar * xsq) + (C_eps * ε₀ * xsq + M_A * xsq ^ 2) :=
        add_le_add (add_le_add h1mt_a hmain_A) herr_A
    _ ≤ 0 + (-(L - 2) * lamstar * xsq) +
          (((L - 2) * lamstar / 2) * xsq + ((L - 2) * lamstar / 2) * xsq) :=
        add_le_add le_rfl (add_le_add heps_A hquad_A)
    _ = 0 := by ring

private lemma gt_two_caseB
    {L lamstar Hop c xsq B err0 err1 M_0 M_1 M_B C_eps ε₀ K_r t a_t : ℝ}
    (hL : 2 < L) (hlam_pos : 0 < lamstar) (hHop_nn : 0 ≤ Hop) (hx_nn : 0 ≤ xsq)
    (hx_half : xsq ≤ 1 / 2) (hcle : c ≤ 1) (hB_abs : |B| ≤ Hop * xsq)
    (herr0_le : |err0| ≤ M_0 * xsq ^ 2 + L * ε₀ * xsq)
    (herr1_le : |err1| ≤ M_1 * xsq ^ 2 + ε₀ * xsq)
    (hKr : K_r = L / (L - 2)) (hKr_gt1 : 1 < K_r)
    (hMB : M_B = M_0 + (L / 2) * Hop + M_1 + ((L - 2) / 2) * Hop + lamstar * ((L - 1) / 2))
    (hM0_nn : 0 ≤ M_0) (hM1_nn : 0 ≤ M_1) (hMB_nn : 0 ≤ M_B)
    (hCeps : C_eps = L + K_r) (hCeps_pos : 0 < C_eps)
    (hε₀_nn : 0 ≤ ε₀) (hε₀ : ε₀ ≤ lamstar / (L * C_eps))
    (hx_lim : xsq ≤ (lamstar / L) / (M_B + 1))
    (ht_ge : 1 ≤ t) (ht_big : K_r < t)
    (ha_def : a_t = 1 + (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2)) :
    lamstar * (1 - t) * a_t + (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
      t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) +
      lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1) ≤ 0 := by
  have hL_pos : 0 < L := by linarith only [hL]
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
  have ht_Lm1 : t ^ (L - 1) = t ^ (L - 2) * t := by
    calc t ^ (L - 1) = t ^ ((L - 2) + 1) := by congr 1; ring
      _ = t ^ (L - 2) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (L - 2) 1
      _ = t ^ (L - 2) * t := by rw [Real.rpow_one]
  have ha_ge1 : 1 ≤ a_t := by
    rw [ha_def]
    have hsub : 0 ≤ (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2) := by
      have hlin : 1 ≤ (L - 2) * t - (L - 1) := by
        have h1 : K_r * (L - 2) = L := by
          rw [hKr]; field_simp [(by linarith only [hL] : L - 2 ≠ 0)]
        have h2 : K_r * (L - 2) ≤ t * (L - 2) :=
          mul_le_mul_of_nonneg_right ht_big.le (by linarith only [hL])
        linarith only [h1, h2]
      calc (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2)
          = (L - 2) * (t ^ (L - 2) * t) - (L - 1) * t ^ (L - 2) := by rw [ht_Lm1]
        _ = t ^ (L - 2) * ((L - 2) * t - (L - 1)) := by ring
        _ ≥ 0 := mul_nonneg (Real.rpow_nonneg ht_pos.le _) (by linarith only [hlin])
    linarith only [hsub]
  have ht_m1 : (2 / L) * t ≤ t - 1 := by
    have h1 : K_r * (L - 2) = L := by
      rw [hKr]; field_simp [(by linarith only [hL] : L - 2 ≠ 0)]
    have h2 : K_r * (L - 2) ≤ t * (L - 2) :=
      mul_le_mul_of_nonneg_right ht_big.le (by linarith only [hL])
    rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
    linarith only [h1, h2]
  have h1mt_a : lamstar * (1 - t) * a_t ≤ -(2 * lamstar / L) * t := by
    have hneg : -(t - 1) * a_t ≤ -((2 / L) * t * 1) := by
      have hpos1 : (2 / L) * t * 1 ≤ (t - 1) * a_t :=
        mul_le_mul ht_m1 ha_ge1 zero_le_one (by positivity)
      linarith only [hpos1]
    calc lamstar * (1 - t) * a_t = lamstar * (-(t - 1) * a_t) := by ring
      _ ≤ lamstar * (-((2 / L) * t * 1)) := mul_le_mul_of_nonneg_left hneg hlam_pos.le
      _ = -(2 * lamstar / L) * t := by ring
  have hc_le_zero : lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1) ≤ 0 := by
    have h1 : 0 ≤ lamstar * (2 * L - 3) * t ^ (L - 1) := by
      have : 0 ≤ 2 * L - 3 := by linarith only [hL]
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr hcle)
  have h0_simple : -lamstar * (L / 2) * xsq + (L / 2) * B + err0 ≤
      (M_0 * xsq ^ 2 + (L / 2) * Hop * xsq + L * ε₀ * xsq) * t := by
    have h1 : -lamstar * (L / 2) * xsq + (L / 2) * B + err0 ≤
        M_0 * xsq ^ 2 + (L / 2) * Hop * xsq + L * ε₀ * xsq := by
      have h1a : -lamstar * (L / 2) * xsq ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) (by positivity)) hx_nn
      have h2a : (L / 2) * B ≤ (L / 2) * Hop * xsq := by
        calc (L / 2) * B ≤ (L / 2) * |B| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          _ ≤ (L / 2) * (Hop * xsq) := by gcongr
          _ = (L / 2) * Hop * xsq := by ring
      have h3a : err0 ≤ M_0 * xsq ^ 2 + L * ε₀ * xsq := (abs_le.mp herr0_le).2
      linarith only [h1a, h2a, h3a]
    exact h1.trans (le_mul_of_one_le_right (by positivity) ht_ge)
  have h1_simple :
      t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) ≤
        (lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * Hop * xsq +
          M_1 * xsq ^ 2 + ε₀ * xsq) * t := by
    have h2a : -(((L - 2) / 2) * B) ≤ ((L - 2) / 2) * Hop * xsq := by
      have hL2_nn : 0 ≤ (L - 2) / 2 := by linarith only [hL]
      calc -(((L - 2) / 2) * B) = ((L - 2) / 2) * (-B) := (mul_neg _ B).symm
        _ ≤ ((L - 2) / 2) * |B| := mul_le_mul_of_nonneg_left (neg_le_abs _) hL2_nn
        _ ≤ ((L - 2) / 2) * (Hop * xsq) := by gcongr
        _ = ((L - 2) / 2) * Hop * xsq := by ring
    have h3a : -err1 ≤ M_1 * xsq ^ 2 + ε₀ * xsq := by linarith only [(abs_le.mp herr1_le).1]
    have hlin : lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1 ≤
        lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * Hop * xsq +
          M_1 * xsq ^ 2 + ε₀ * xsq := by linarith only [h2a, h3a]
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right hlin ht_pos.le
  have hB_bound :
      (M_0 * xsq ^ 2 + (L / 2) * Hop * xsq + L * ε₀ * xsq) +
        (lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * Hop * xsq +
          M_1 * xsq ^ 2 + ε₀ * xsq) ≤ 2 * lamstar / L := by
    have hx1 : xsq ^ 2 ≤ xsq := by
      calc xsq ^ 2 = xsq * xsq := sq xsq
        _ ≤ (1 / 2) * xsq := mul_le_mul_of_nonneg_right hx_half hx_nn
        _ ≤ xsq := by linarith only [hx_nn]
    have hM_nn : 0 ≤ M_0 + M_1 := add_nonneg hM0_nn hM1_nn
    have hquad_B : M_B * xsq ≤ lamstar / L := by
      have hMB1_ne : M_B + 1 ≠ 0 := by linarith only [hMB_nn]
      calc M_B * xsq ≤ (M_B + 1) * xsq := mul_le_mul_of_nonneg_right (by linarith only) hx_nn
        _ ≤ (M_B + 1) * ((lamstar / L) / (M_B + 1)) :=
            mul_le_mul_of_nonneg_left hx_lim (by linarith only [hMB_nn])
        _ = lamstar / L := by field_simp [hMB1_ne]
    have heps_B : (L + 1) * ε₀ * xsq ≤ lamstar / L := by
      have hL1 : L + 1 ≤ C_eps := by rw [hCeps]; linarith only [hKr_gt1]
      have h2 : C_eps * ε₀ ≤ lamstar / L := by
        calc C_eps * ε₀ ≤ C_eps * (lamstar / (L * C_eps)) :=
              mul_le_mul_of_nonneg_left hε₀ hCeps_pos.le
          _ = lamstar / L := by field_simp [hL_pos.ne', hCeps_pos.ne']
      calc (L + 1) * ε₀ * xsq ≤ C_eps * ε₀ * xsq := by gcongr
        _ ≤ (lamstar / L) * 1 := by gcongr; linarith only [hx_half]
        _ = lamstar / L := mul_one _
    have hpow_le : (M_0 + M_1) * xsq ^ 2 ≤ (M_0 + M_1) * xsq :=
      mul_le_mul_of_nonneg_left hx1 hM_nn
    have hid : (M_0 * xsq ^ 2 + (L / 2) * Hop * xsq + L * ε₀ * xsq) +
        (lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * Hop * xsq +
          M_1 * xsq ^ 2 + ε₀ * xsq) =
        (M_0 + M_1) * xsq ^ 2 +
          ((L / 2) * Hop + ((L - 2) / 2) * Hop + lamstar * ((L - 1) / 2)) * xsq +
          (L + 1) * ε₀ * xsq := by ring
    rw [hid]
    have hMB_id : M_B * xsq = (M_0 + M_1) * xsq +
        ((L / 2) * Hop + ((L - 2) / 2) * Hop + lamstar * ((L - 1) / 2)) * xsq := by
      rw [hMB]; ring
    calc (M_0 + M_1) * xsq ^ 2 +
            ((L / 2) * Hop + ((L - 2) / 2) * Hop + lamstar * ((L - 1) / 2)) * xsq +
            (L + 1) * ε₀ * xsq
        ≤ (M_0 + M_1) * xsq +
            ((L / 2) * Hop + ((L - 2) / 2) * Hop + lamstar * ((L - 1) / 2)) * xsq +
            (L + 1) * ε₀ * xsq := add_le_add (add_le_add hpow_le le_rfl) le_rfl
      _ = M_B * xsq + (L + 1) * ε₀ * xsq := by rw [← hMB_id]
      _ ≤ lamstar / L + lamstar / L := add_le_add hquad_B heps_B
      _ = 2 * lamstar / L := by ring
  have htot_t :
      (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
        t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) ≤
        (2 * lamstar / L) * t := by
    calc (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
            t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1)
        ≤ (M_0 * xsq ^ 2 + (L / 2) * Hop * xsq + L * ε₀ * xsq) * t +
            (lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * Hop * xsq +
              M_1 * xsq ^ 2 + ε₀ * xsq) * t := add_le_add h0_simple h1_simple
      _ = ((M_0 * xsq ^ 2 + (L / 2) * Hop * xsq + L * ε₀ * xsq) +
            (lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * Hop * xsq +
              M_1 * xsq ^ 2 + ε₀ * xsq)) * t := by ring
      _ ≤ (2 * lamstar / L) * t := mul_le_mul_of_nonneg_right hB_bound ht_pos.le
  calc lamstar * (1 - t) * a_t +
          (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
          t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) +
          lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1)
      = lamstar * (1 - t) * a_t +
          ((-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
            t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1)) +
          lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1) := by ring
    _ ≤ -(2 * lamstar / L) * t + (2 * lamstar / L) * t + 0 :=
        add_le_add (add_le_add h1mt_a htot_t) hc_le_zero
    _ = 0 := by ring

/-- **Lemma `inn_pd_ineq`, general `L > 2` unbounded-ratio form**: near a positive
$\Delta$-second-order KKT point `w_*`, there exists `γ > 0` such that for all unit `w` with
`1 - γ ≤ ⟪w, w_*⟫` and all `0 ≤ t₁ ≤ t₂`,
`⟪∇ N (t₁ • w) - ∇ N (t₂ • w_*), t₁ • w - t₂ • w_*⟫ ≤ L(L-1) N(w_*) t₂^{L-2} ‖t₁ w - t₂ w_*‖^2`.
-/
theorem ncf_cone_one_sided_lipschitz_gt_two
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ γ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 → 1 - γ ≤ ⟪w, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        ⟪∇ (neuralCorrelation H x y ℓ) (t₁ • w) -
            ∇ (neuralCorrelation H x y ℓ) (t₂ • wstar),
          t₁ • w - t₂ • wstar⟫_ℝ ≤
          L * (L - 1) * neuralCorrelation H x y ℓ wstar * t₂ ^ (L - 2) *
            ‖t₁ • w - t₂ • wstar‖ ^ 2 := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hN_diff := neuralCorrelation_differentiable hH x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  let lamstar : ℝ := L * N wstar
  have hL_pos : 0 < L := by linarith only [hL]
  have hlam_pos : 0 < lamstar := mul_pos hL_pos hNpos
  let Hop : ℝ := ‖fderiv ℝ (fderiv ℝ N) wstar‖
  have hHop_nn : 0 ≤ Hop := norm_nonneg _
  let K_r : ℝ := L / (L - 2)
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  have hK_r_gt1 : 1 < K_r := by
    dsimp [K_r]; rw [one_lt_div hLm2_pos]; linarith only [hL]
  have hKr_nn : 0 ≤ K_r := by dsimp [K_r]; positivity
  obtain ⟨C_c, hCc_nn, hCc⟩ := abs_one_add_rpow_sub_linear_le (-(1 / 2 : ℝ))
  obtain ⟨C_m, hCm_nn, hCm⟩ := abs_one_add_rpow_sub_linear_le (-((L - 1) / 2))
  obtain ⟨C_L, hCL_nn, hCL⟩ := abs_one_add_rpow_sub_linear_le (-(L / 2))
  obtain ⟨C_l1, hCl1_nn, hCl1⟩ := abs_one_add_rpow_sub_one_le (-((L - 1) / 2))
  obtain ⟨C_lL, hClL_nn, hClL⟩ := abs_one_add_rpow_sub_one_le (-(L / 2))
  let M_0 : ℝ := lamstar * C_L + (L / 2) * C_lL * Hop
  let M_1 : ℝ := lamstar * C_m + ((L - 2) / 2) * C_l1 * Hop
  let M_p : ℝ := lamstar * (2 * L - 3) * K_r ^ (L - 1) * C_c
  let M_A : ℝ := M_0 + K_r * M_1 + M_p
  let M_B : ℝ := M_0 + (L / 2) * Hop + M_1 + ((L - 2) / 2) * Hop + lamstar * ((L - 1) / 2)
  have h2L3_nn : 0 ≤ 2 * L - 3 := by linarith only [hL]
  have hL2_nn : 0 ≤ (L - 2) / 2 := by linarith only [hL]
  have hL1_nn : 0 ≤ (L - 1) / 2 := by linarith only [hL]
  have hM0_nn : 0 ≤ M_0 := by dsimp [M_0]; positivity
  have hM1_nn : 0 ≤ M_1 := by dsimp [M_1]; positivity
  have hMp_nn : 0 ≤ M_p := by dsimp [M_p]; positivity
  have hMA_nn : 0 ≤ M_A := by dsimp [M_A]; positivity
  have hMB_nn : 0 ≤ M_B := by dsimp [M_B]; positivity
  let C_eps : ℝ := L + K_r
  have hCeps_pos : 0 < C_eps := by positivity
  let ε₀ : ℝ := min ((L - 2) * lamstar / (2 * C_eps)) (lamstar / (L * C_eps))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ₀, hδ₀, hall⟩ := ncf_approx_at_second_order_kkt hH x y ℓ hkkt hε₀
  let ssq_lim : ℝ := min (min (1 / 2) (δ₀ ^ 2 / 2))
    (min (((L - 2) * lamstar) / (2 * (M_A + 1))) ((lamstar / L) / (M_B + 1)))
  have hssq_pos : 0 < ssq_lim := by positivity
  let γ : ℝ := min (1 / 2) (ssq_lim / 8)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, fun w hw hinner t₁ t₂ ht₁ ht₁₂ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have hgrad0 : ∇ N 0 = 0 := euler_gradient_zero_of_one_lt (by linarith only [hL]) hN_hom
    rw [zero_smul, hgrad0, zero_sub, zero_sub, inner_neg_neg, norm_neg, norm_smul,
      Real.norm_of_nonneg ht₁₂, hwstar, mul_one]
    rcases eq_or_lt_of_le ht₁₂ with rfl | ht₂_pos
    · simp
    · have hinner_t2 : ⟪∇ N (t₂ • wstar), t₂ • wstar⟫_ℝ = L * N wstar * t₂ ^ L := by
        rw [hN_hom.inner_gradient_self (hN_diff _), hN_hom ht₂_pos wstar]
        ring
      have hpow_t2 : t₂ ^ (L - 2) * t₂ ^ 2 = t₂ ^ L := by
        rw [← Real.rpow_two t₂, ← Real.rpow_add ht₂_pos]
        congr 1; ring
      rw [hinner_t2]
      have hnn : 0 ≤ L * N wstar * t₂ ^ L :=
        mul_nonneg (mul_nonneg hL_pos.le hNpos.le) (Real.rpow_nonneg ht₂_pos.le _)
      calc L * N wstar * t₂ ^ L
          = 1 * (L * N wstar * t₂ ^ L) := (one_mul _).symm
        _ ≤ (L - 1) * (L * N wstar * t₂ ^ L) :=
            mul_le_mul_of_nonneg_right (by linarith only [hL]) hnn
        _ = L * (L - 1) * N wstar * (t₂ ^ (L - 2) * t₂ ^ 2) := by rw [hpow_t2]; ring
        _ = L * (L - 1) * N wstar * t₂ ^ (L - 2) * t₂ ^ 2 := by ring
  · obtain ⟨hc_pos, hh_sq_le⟩ := norm_sq_tangent_le_of_inner_ge hw hwstar (min_le_left _ _) hinner
    let c : ℝ := ⟪w, wstar⟫_ℝ
    let h : EuclideanSpace ℝ (Fin k) := c⁻¹ • w - wstar
    obtain ⟨horth, hw_eq, hc_pow, _, hcle⟩ := unit_cone_decomp hw hwstar hc_pos
    set xsq : ℝ := ‖h‖ ^ 2
    have hx_nn : 0 ≤ xsq := sq_nonneg ‖h‖
    have hx_le_lim : xsq ≤ ssq_lim :=
      hh_sq_le.trans (by linarith [min_le_right (1 / 2 : ℝ) (ssq_lim / 8)])
    have hx_half : xsq ∈ Icc (0 : ℝ) (1 / 2 : ℝ) :=
      ⟨hx_nn, hx_le_lim.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hh_lt_δ₀ : ‖h‖ < δ₀ := by
      have : ‖h‖ ^ 2 < δ₀ ^ 2 := by
        calc ‖h‖ ^ 2 = xsq := rfl
          _ ≤ δ₀ ^ 2 / 2 := hx_le_lim.trans ((min_le_left _ _).trans (min_le_right _ _))
          _ < δ₀ ^ 2 := by linarith [sq_pos_of_pos hδ₀]
      exact lt_of_pow_lt_pow_left₀ 2 hδ₀.le this
    let t : ℝ := t₂ / t₁
    have ht_ge : 1 ≤ t := (one_le_div ht₁_pos).mpr ht₁₂
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht_ge
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht₁₂
    have ht₂_eq : t₂ = t₁ * t := by dsimp [t]; field_simp [ht₁_pos.ne']
    have hgrad_scale :
        ∇ N (t₁ • w) - ∇ N (t₂ • wstar) =
          t₁ ^ (L - 1) • (∇ N w - ∇ N (t • wstar)) := by
      dsimp only [N]
      rw [euler_gradient_smul hN_hom ht₁_pos w, euler_gradient_smul hN_hom ht₂_pos wstar,
        euler_gradient_smul hN_hom ht_pos wstar, ht₂_eq,
        Real.mul_rpow ht₁_pos.le ht_pos.le, smul_sub, smul_smul]
    have hvec_scale : t₁ • w - t₂ • wstar = t₁ • (w - t • wstar) := by
      rw [ht₂_eq, smul_sub, smul_smul]
    have ht1_L : t₁ ^ (L - 1) * t₁ = t₁ ^ L := by
      calc t₁ ^ (L - 1) * t₁ = t₁ ^ (L - 1) * t₁ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t₁ ^ ((L - 1) + 1) := (Real.rpow_add ht₁_pos (L - 1) 1).symm
        _ = t₁ ^ L := by congr 1; ring
    have ht2_pow : t₂ ^ (L - 2) * t₁ ^ 2 = t₁ ^ L * t ^ (L - 2) := by
      rw [ht₂_eq, Real.mul_rpow ht₁_pos.le ht_pos.le]
      have hid : t₁ ^ (L - 2) * t₁ ^ 2 = t₁ ^ L := by
        rw [← Real.rpow_two t₁, ← Real.rpow_add ht₁_pos]; congr 1; ring
      calc (t₁ ^ (L - 2) * t ^ (L - 2)) * t₁ ^ 2
          = (t₁ ^ (L - 2) * t₁ ^ 2) * t ^ (L - 2) := by ring
        _ = t₁ ^ L * t ^ (L - 2) := by rw [hid]
    have hscale_eq :
        ⟪∇ N (t₁ • w) - ∇ N (t₂ • wstar), t₁ • w - t₂ • wstar⟫_ℝ -
          L * (L - 1) * N wstar * t₂ ^ (L - 2) * ‖t₁ • w - t₂ • wstar‖ ^ 2 =
          t₁ ^ L * (⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
            L * (L - 1) * N wstar * t ^ (L - 2) * ‖w - t • wstar‖ ^ 2) := by
      rw [hgrad_scale, hvec_scale, real_inner_smul_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht₁_pos.le, mul_pow]
      calc t₁ ^ (L - 1) * (t₁ * ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ) -
              L * (L - 1) * N wstar * t₂ ^ (L - 2) * (t₁ ^ 2 * ‖w - t • wstar‖ ^ 2)
          = (t₁ ^ (L - 1) * t₁) * ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
              L * (L - 1) * N wstar * (t₂ ^ (L - 2) * t₁ ^ 2) * ‖w - t • wstar‖ ^ 2 := by ring
        _ = t₁ ^ L * (⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
              L * (L - 1) * N wstar * t ^ (L - 2) * ‖w - t • wstar‖ ^ 2) := by
            rw [ht1_L, ht2_pow]; ring
    suffices hred :
        ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
          L * (L - 1) * N wstar * t ^ (L - 2) * ‖w - t • wstar‖ ^ 2 ≤ 0 by
      have := mul_le_mul_of_nonneg_left hred (Real.rpow_nonneg ht₁_pos.le L)
      rw [mul_zero, ← hscale_eq] at this
      exact sub_nonpos.mp this
    have hgrad_wstar : ∇ N wstar = lamstar • wstar :=
      secondOrderKKT_gradient_eq hN_hom (hkkt.1.differentiableAt (by norm_num))
        hkkt.toFirstOrderKKT
    have hgrad_twstar : ∇ N (t • wstar) = (t ^ (L - 1) * lamstar) • wstar := by
      rw [euler_gradient_smul hN_hom ht_pos wstar, hgrad_wstar, smul_smul]
    have ht_Lm1 : t ^ (L - 1) = t ^ (L - 2) * t := by
      calc t ^ (L - 1) = t ^ ((L - 2) + 1) := by congr 1; ring
        _ = t ^ (L - 2) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (L - 2) 1
        _ = t ^ (L - 2) * t := by rw [Real.rpow_one]
    have ht_L : t ^ L = t ^ (L - 2) * t ^ 2 := by
      rw [← Real.rpow_two t, ← Real.rpow_add ht_pos]; congr 1; ring
    have hinner_exp : ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ =
        L * N w + lamstar * t ^ L - lamstar * t ^ (L - 1) * c - t * ⟪∇ N w, wstar⟫_ℝ := by
      have hw_self : ⟪∇ N w, w⟫_ℝ = L * N w := hN_hom.inner_gradient_self (hN_diff w)
      have htw_self : ⟪∇ N (t • wstar), t • wstar⟫_ℝ = lamstar * t ^ L := by
        rw [hgrad_twstar, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hwstar]
        have : t ^ (L - 1) * t = t ^ L := by
          calc t ^ (L - 1) * t = t ^ (L - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = t ^ ((L - 1) + 1) := (Real.rpow_add ht_pos (L - 1) 1).symm
            _ = t ^ L := by congr 1; ring
        calc (t ^ (L - 1) * lamstar) * (t * (1 ^ 2)) = lamstar * (t ^ (L - 1) * t) := by ring
          _ = lamstar * t ^ L := by rw [this]
      have htw_w : ⟪∇ N (t • wstar), w⟫_ℝ = lamstar * t ^ (L - 1) * c := by
        rw [hgrad_twstar, real_inner_smul_left, real_inner_comm]
        dsimp [c]; ring
      have hw_tw : ⟪∇ N w, t • wstar⟫_ℝ = t * ⟪∇ N w, wstar⟫_ℝ := real_inner_smul_right _ _ _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hw_self, htw_self, htw_w, hw_tw]
      ring
    have hnorm_wt : ‖w - t • wstar‖ ^ 2 = 1 + t ^ 2 - 2 * t * c := by
      rw [norm_sub_sq_real, hw, norm_smul, Real.norm_of_nonneg ht_pos.le, hwstar, mul_one,
        real_inner_smul_right]
      dsimp [c]; ring
    have hdiff_id :
        ⟪∇ N w - ∇ N (t • wstar), w - t • wstar⟫_ℝ -
          L * (L - 1) * N wstar * t ^ (L - 2) * ‖w - t • wstar‖ ^ 2 =
        L * N w - lamstar * ((L - 1) * t ^ (L - 2) + (L - 2) * t ^ L) -
          t * ⟪∇ N w, wstar⟫_ℝ + lamstar * (2 * L - 3) * t ^ (L - 1) * c := by
      rw [hinner_exp, hnorm_wt]
      have h1 : lamstar * (L - 1) * t ^ (L - 2) * (1 + t ^ 2 - 2 * t * c) =
          lamstar * (L - 1) * t ^ (L - 2) + lamstar * (L - 1) * t ^ L -
            2 * lamstar * (L - 1) * t ^ (L - 1) * c := by
        rw [ht_L, ht_Lm1]; ring
      dsimp [lamstar] at h1 ⊢
      linarith only [h1]
    let B : ℝ := fderiv ℝ (fderiv ℝ N) wstar h h
    have hB_le : B ≤ (lamstar - Δ) * xsq := fderiv_two_quadratic_bound_of_orth hN_hom hkkt horth
    have hB_abs : |B| ≤ Hop * xsq := abs_fderiv_two_le_opNorm_mul_sq wstar h
    let r₁ : ℝ := N (wstar + h) - N wstar - (1 / 2 : ℝ) * B
    let r₂ : ℝ := ⟪∇ N (wstar + h), wstar⟫_ℝ - (lamstar + ((L - 2) / 2 : ℝ) * B)
    have hr₁ : |r₁| ≤ ε₀ * xsq := (hall h horth hh_lt_δ₀).1
    have hr₂ : |r₂| ≤ ε₀ * xsq := (hall h horth hh_lt_δ₀).2
    have hLNw : L * N w = c ^ L * (lamstar + (L / 2) * B + L * r₁) := by
      have hw' : w = c • (wstar + h) := hw_eq
      have hhom : N (c • (wstar + h)) = c ^ L * N (wstar + h) := hN_hom hc_pos (wstar + h)
      rw [hw', hhom]
      dsimp only [r₁, lamstar, N]; ring
    have hGNw : ⟪∇ N w, wstar⟫_ℝ = c ^ (L - 1) * (lamstar + ((L - 2) / 2 : ℝ) * B + r₂) := by
      have hw' : w = c • (wstar + h) := hw_eq
      have hgrad : ∇ N (c • (wstar + h)) = c ^ (L - 1) • ∇ N (wstar + h) :=
        euler_gradient_smul hN_hom hc_pos (wstar + h)
      rw [hw', hgrad, real_inner_smul_left]
      dsimp only [r₂, N]; ring
    have hcL_eq : c ^ L = (1 + xsq) ^ (-(L / 2)) := by
      dsimp only [c]; rw [hc_pow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hcLm1_eq : c ^ (L - 1) = (1 + xsq) ^ (-((L - 1) / 2)) := by
      dsimp only [c]; rw [hc_pow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    let e_L : ℝ := c ^ L - (1 - (L / 2) * xsq)
    let e_m : ℝ := c ^ (L - 1) - (1 - ((L - 1) / 2) * xsq)
    let e_c : ℝ := c - (1 - (1 / 2 : ℝ) * xsq)
    have heL : |e_L| ≤ C_L * xsq ^ 2 := by
      dsimp [e_L]; rw [hcL_eq]; simpa [sub_eq_add_neg, neg_mul] using hCL xsq hx_half
    have hem : |e_m| ≤ C_m * xsq ^ 2 := by
      dsimp [e_m]; rw [hcLm1_eq]; simpa [sub_eq_add_neg, neg_mul] using hCm xsq hx_half
    have hec : |e_c| ≤ C_c * xsq ^ 2 := by
      dsimp [e_c, c]; rw [hc_pow]; simpa [sub_eq_add_neg, neg_mul] using hCc xsq hx_half
    have hclL : |c ^ L - 1| ≤ C_lL * xsq := by rw [hcL_eq]; exact hClL xsq hx_half
    have hcl1 : |c ^ (L - 1) - 1| ≤ C_l1 * xsq := by rw [hcLm1_eq]; exact hCl1 xsq hx_half
    have hcL_nn : 0 ≤ c ^ L := Real.rpow_nonneg hc_pos.le _
    have hcL_le1 : c ^ L ≤ 1 := Real.rpow_le_one hc_pos.le hcle (by linarith only [hL])
    have hcLm1_nn : 0 ≤ c ^ (L - 1) := Real.rpow_nonneg hc_pos.le _
    have hcLm1_le1 : c ^ (L - 1) ≤ 1 := Real.rpow_le_one hc_pos.le hcle (by linarith only [hL])
    let a_t : ℝ := 1 + (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2)
    have ha_nn : 0 ≤ a_t := a_cone_nonneg hL ht_ge
    have ha_id : (1 - t) * a_t =
        1 - (L - 1) * t ^ (L - 2) - (L - 2) * t ^ L - t + (2 * L - 3) * t ^ (L - 1) := by
      dsimp [a_t]
      have ht1 : t * t ^ (L - 2) = t ^ (L - 1) := by
        calc t * t ^ (L - 2) = t ^ (1 : ℝ) * t ^ (L - 2) := by rw [Real.rpow_one]
          _ = t ^ (1 + (L - 2)) := (Real.rpow_add ht_pos 1 (L - 2)).symm
          _ = t ^ (L - 1) := by congr 1; ring
      have ht2 : t * t ^ (L - 1) = t ^ L := by
        calc t * t ^ (L - 1) = t ^ (1 : ℝ) * t ^ (L - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (L - 1)) := (Real.rpow_add ht_pos 1 (L - 1)).symm
          _ = t ^ L := by congr 1; ring
      calc (1 - t) * (1 + (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2))
          = 1 + (L - 2) * t ^ (L - 1) - (L - 1) * t ^ (L - 2) - t -
              (L - 2) * (t * t ^ (L - 1)) + (L - 1) * (t * t ^ (L - 2)) := by ring
        _ = 1 - (L - 1) * t ^ (L - 2) - (L - 2) * t ^ L - t + (2 * L - 3) * t ^ (L - 1) := by
            rw [ht1, ht2]; ring
    let err0 : ℝ := lamstar * e_L + (c ^ L - 1) * ((L / 2) * B) + L * c ^ L * r₁
    let err1 : ℝ := lamstar * e_m + (c ^ (L - 1) - 1) * (((L - 2) / 2) * B) + c ^ (L - 1) * r₂
    have herr0_le : |err0| ≤ M_0 * xsq ^ 2 + L * ε₀ * xsq := by
      have h1 : |lamstar * e_L| ≤ lamstar * C_L * xsq ^ 2 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        calc lamstar * |e_L| ≤ lamstar * (C_L * xsq ^ 2) :=
              mul_le_mul_of_nonneg_left heL hlam_pos.le
          _ = lamstar * C_L * xsq ^ 2 := by ring
      have h2 : |(c ^ L - 1) * ((L / 2) * B)| ≤ (L / 2) * C_lL * Hop * xsq ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L / 2)]
        calc |c ^ L - 1| * ((L / 2) * |B|) ≤ (C_lL * xsq) * ((L / 2) * (Hop * xsq)) := by gcongr
          _ = (L / 2) * C_lL * Hop * xsq ^ 2 := by ring
      have h3 : |L * c ^ L * r₁| ≤ L * ε₀ * xsq := by
        rw [abs_mul, abs_mul, abs_of_pos hL_pos, abs_of_nonneg hcL_nn]
        calc L * c ^ L * |r₁| ≤ L * 1 * (ε₀ * xsq) := by gcongr
          _ = L * ε₀ * xsq := by ring
      calc |err0| ≤ |lamstar * e_L| + |(c ^ L - 1) * ((L / 2) * B)| + |L * c ^ L * r₁| := by
            dsimp [err0]
            linarith only [abs_add_le (lamstar * e_L) ((c ^ L - 1) * ((L / 2) * B)),
              abs_add_le (lamstar * e_L + (c ^ L - 1) * ((L / 2) * B)) (L * c ^ L * r₁)]
        _ ≤ lamstar * C_L * xsq ^ 2 + (L / 2) * C_lL * Hop * xsq ^ 2 + L * ε₀ * xsq := by gcongr
        _ = M_0 * xsq ^ 2 + L * ε₀ * xsq := by dsimp [M_0]; ring
    have herr1_le : |err1| ≤ M_1 * xsq ^ 2 + ε₀ * xsq := by
      have h1 : |lamstar * e_m| ≤ lamstar * C_m * xsq ^ 2 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        calc lamstar * |e_m| ≤ lamstar * (C_m * xsq ^ 2) :=
              mul_le_mul_of_nonneg_left hem hlam_pos.le
          _ = lamstar * C_m * xsq ^ 2 := by ring
      have h2 : |(c ^ (L - 1) - 1) * (((L - 2) / 2) * B)| ≤
          ((L - 2) / 2) * C_l1 * Hop * xsq ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hL2_nn]
        calc |c ^ (L - 1) - 1| * (((L - 2) / 2) * |B|)
            ≤ (C_l1 * xsq) * (((L - 2) / 2) * (Hop * xsq)) := by gcongr
          _ = ((L - 2) / 2) * C_l1 * Hop * xsq ^ 2 := by ring
      have h3 : |c ^ (L - 1) * r₂| ≤ ε₀ * xsq := by
        rw [abs_mul, abs_of_nonneg hcLm1_nn]
        calc c ^ (L - 1) * |r₂| ≤ 1 * (ε₀ * xsq) := by gcongr
          _ = ε₀ * xsq := one_mul _
      calc |err1| ≤ |lamstar * e_m| + |(c ^ (L - 1) - 1) * (((L - 2) / 2) * B)| +
              |c ^ (L - 1) * r₂| := by
            dsimp [err1]
            linarith only [abs_add_le (lamstar * e_m) ((c ^ (L - 1) - 1) * (((L - 2) / 2) * B)),
              abs_add_le (lamstar * e_m + (c ^ (L - 1) - 1) * (((L - 2) / 2) * B))
                (c ^ (L - 1) * r₂)]
        _ ≤ lamstar * C_m * xsq ^ 2 + ((L - 2) / 2) * C_l1 * Hop * xsq ^ 2 + ε₀ * xsq := by
            gcongr
        _ = M_1 * xsq ^ 2 + ε₀ * xsq := by dsimp [M_1]; ring
    have hsplit :
        L * N w - lamstar * ((L - 1) * t ^ (L - 2) + (L - 2) * t ^ L) -
          t * ⟪∇ N w, wstar⟫_ℝ + lamstar * (2 * L - 3) * t ^ (L - 1) * c =
        lamstar * (1 - t) * a_t +
          (-lamstar * (L / 2) * xsq + (L / 2) * B + err0) +
          t * (lamstar * ((L - 1) / 2) * xsq - ((L - 2) / 2) * B - err1) +
          lamstar * (2 * L - 3) * t ^ (L - 1) * (c - 1) := by
      have hcL_un : c ^ L = 1 - (L / 2) * xsq + e_L := by dsimp [e_L]; ring
      have hcLm1_un : c ^ (L - 1) = 1 - ((L - 1) / 2) * xsq + e_m := by dsimp [e_m]; ring
      have hNw_exp : L * N w = lamstar - lamstar * (L / 2) * xsq + (L / 2) * B + err0 := by
        rw [hLNw]
        calc c ^ L * (lamstar + (L / 2) * B + L * r₁)
            = (1 - (L / 2) * xsq + e_L) * lamstar + (1 + (c ^ L - 1)) * ((L / 2) * B) +
                L * c ^ L * r₁ := by rw [← hcL_un]; ring
          _ = lamstar - lamstar * (L / 2) * xsq + (L / 2) * B + err0 := by dsimp [err0]; ring
      have hGNw_exp : ⟪∇ N w, wstar⟫_ℝ =
          lamstar - lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * B + err1 := by
        rw [hGNw]
        calc c ^ (L - 1) * (lamstar + ((L - 2) / 2 : ℝ) * B + r₂)
            = (1 - ((L - 1) / 2) * xsq + e_m) * lamstar +
                (1 + (c ^ (L - 1) - 1)) * (((L - 2) / 2) * B) + c ^ (L - 1) * r₂ := by
              rw [← hcLm1_un]; ring
          _ = lamstar - lamstar * ((L - 1) / 2) * xsq + ((L - 2) / 2) * B + err1 := by
              dsimp [err1]; ring
      rw [hNw_exp, hGNw_exp]
      have ha_mul : lamstar * (1 - t) * a_t =
          lamstar * (1 - (L - 1) * t ^ (L - 2) - (L - 2) * t ^ L - t +
            (2 * L - 3) * t ^ (L - 1)) := by
        rw [mul_assoc, ha_id]
      rw [ha_mul]
      ring
    rw [hdiff_id, hsplit]
    rcases le_or_gt t K_r with ht_small | ht_big
    · exact gt_two_caseA hL hlam_pos hΔ hx_nn hB_le hec (by dsimp [e_c]; ring) herr0_le herr1_le
        rfl rfl rfl hMA_nn rfl hCeps_pos (min_le_left _ _)
        ((hx_le_lim.trans (min_le_right _ _)).trans (min_le_left _ _)) ht_ge ht_small ha_nn
    · exact gt_two_caseB hL hlam_pos hHop_nn hx_nn hx_half.2 hcle hB_abs herr0_le herr1_le
        rfl hK_r_gt1 rfl hM0_nn hM1_nn hMB_nn rfl hCeps_pos hε₀.le (min_le_right _ _)
        ((hx_le_lim.trans (min_le_right _ _)).trans (min_le_right _ _)) ht_ge ht_big rfl

end ConeMonotonicity

end Papers.arxiv_2502_15952
