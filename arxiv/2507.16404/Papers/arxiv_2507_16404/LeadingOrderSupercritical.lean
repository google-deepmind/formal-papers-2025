module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.LeadingOrder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Supercritical Leading-Order ODE Dynamics (`m > n`, `Pe⁻¹ = 0`)

Formalization of the supercritical (`1 ≤ n < m`) leading-order ODE dynamical behavior stated in
Subsection 3.1 (`main.tex`, lines 467–469) of J. Anglada Lloveras, M. Aguareles, and E. Barrabés,
*Analysis of travelling-wave equations in sorption processes* (`arXiv:2507.16404v3`):
polynomial sign structure (`leadingOrderPoly_sign_of_lt_threshold`), super-threshold monotone
dynamics (`leadingOrder_strictMono_of_ge_threshold`), sub-threshold heteroclinic and monotone
regimes around `c_star ∈ (0, 1)` (`leadingOrder_heteroclinic_to_interior_root_of_lt_threshold`,
`leadingOrder_strictMono_below_interior_root_of_lt_threshold`), and non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), lines 467–469.
-/

public section

open Filter Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2507_16404

/-! ### 1. Sign Classification of the Supercritical Equilibrium Polynomial -/

section SupercriticalPolynomialSign

/-- When `1 ≤ n < m` and `1 < 1 / q_e < m / (m - n)`, around the unique interior root
`c_star ∈ (0, 1)`, `p(u) > 0` for all `u ∈ (0, c_star)` and `p(u) < 0` for all `u ∈ (c_star, 1)`
(`main.tex`, line 468). -/
theorem leadingOrderPoly_sign_of_lt_threshold {α q_e c_star : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n)
    (hthr : 1 / q_e < (m : ℝ) / ((m : ℝ) - (n : ℝ)))
    (hc_mem : c_star ∈ Ioo (0 : ℝ) 1) (hc_root : leadingOrderPoly α q_e m n c_star = 0) :
    (∀ u ∈ Ioo 0 c_star, 0 < leadingOrderPoly α q_e m n u) ∧
      (∀ u ∈ Ioo c_star 1, leadingOrderPoly α q_e m n u < 0) := by
  obtain ⟨_, _, hc_uniq⟩ :=
    existsUnique_root_leadingOrderPoly_of_lt_threshold hα0 hα1 hq0 hq1 hn hnm hsips hthr
  have hroot_eq : ∀ x ∈ Ioo (0 : ℝ) 1, leadingOrderPoly α q_e m n x = 0 → x = c_star := fun x hx h ↦
    (hc_uniq x ⟨hx, h⟩).trans (hc_uniq c_star ⟨hc_mem, hc_root⟩).symm
  have hp_cont : Continuous (leadingOrderPoly α q_e m n) := by
    rw [funext (leadingOrderPoly_def α q_e m n)]; fun_prop
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨δ, hδ_mem, hδ_pos⟩ := exists_pos_leadingOrderPoly_of_gt hα0 hα1 hq0 hq1 hn hnm hsips
    let y : ℝ := min u (δ / 2)
    have hy0 : 0 < y := lt_min hu.1 (half_pos hδ_mem.1)
    have hy_pos := hδ_pos y ⟨hy0, (min_le_right u (δ / 2)).trans_lt (half_lt_self hδ_mem.1)⟩
    by_contra hle
    have hu_neg := lt_of_le_of_ne (not_lt.mp hle)
      (fun h0 ↦ hu.2.ne (hroot_eq u ⟨hu.1, hu.2.trans hc_mem.2⟩ h0))
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc hp_cont.continuousOn
      (by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨hu_neg.le, hy_pos.le⟩)
    rw [uIcc_of_le (min_le_left u (δ / 2))] at hz_mem
    linarith [hroot_eq z ⟨hy0.trans_le hz_mem.1, hz_mem.2.trans_lt (hu.2.trans hc_mem.2)⟩ hz_eq,
      hz_mem.2, hu.2]
  · let a : ℝ := 1 / q_e
    let r : ℝ → ℝ := fun x ↦ x ^ (m - n) * (a - x) ^ n
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let d : ℝ := (a - 1) ^ k * (((m - n : ℕ) : ℝ) * a - (m : ℝ))
    have hr_deriv1 : HasDerivAt r d 1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (m - n)) ((m - n : ℕ) : ℝ) 1 := by
        simpa using hasDerivAt_pow (m - n) (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ (a - t) ^ n) ((n : ℝ) * (a - 1) ^ (n - 1) * (-1)) 1 := by
        simpa [Function.comp_def] using
          (hasDerivAt_pow n (a - 1)).comp 1 ((hasDerivAt_id 1).const_sub a)
      convert h1.mul h2 using 1
      have hcast : ((m - n : ℕ) : ℝ) + (n : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hnm.le
      dsimp only [d]; rw [hk] at hcast ⊢; simp only [Nat.succ_sub_one, pow_succ, one_pow, one_mul]
      linear_combination (a - 1) ^ k * hcast
    have hma : ((m - n : ℕ) : ℝ) * a < (m : ℝ) := by
      rw [Nat.cast_sub hnm.le]; dsimp only [a]
      linarith [(lt_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hnm))).mp hthr]
    have hsl : Tendsto (slope r 1) (𝓝[<] 1) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.mp hr_deriv1).mono_left
        (nhdsWithin_mono 1 fun z (hz : z ∈ Iio 1) ↦ ne_of_lt hz)
    obtain ⟨y, hsl_neg, hy_mem⟩ := ((hsl.eventually (Iio_mem_nhds
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr ((one_lt_div hq0).mpr hq1)) k)
        (sub_neg.mpr hma)))).and (Ioo_mem_nhdsLT hc_mem.2)).exists
    rw [slope_def_field] at hsl_neg
    have hry_gt : r 1 < r y := by
      by_contra hle
      exact (div_nonneg_of_nonpos (sub_nonpos.mpr (not_lt.mp hle))
        (sub_neg.mpr hy_mem.2).le).not_gt hsl_neg
    have hy_neg : leadingOrderPoly α q_e m n y < 0 := by
      rw [leadingOrderPoly_eq_factored (sub_ne_zero.mpr hα1.ne') hq0.ne'
        (sub_ne_zero.mpr hq1.ne') m n hsips,
        show y ^ m = y ^ n * y ^ (m - n) by rw [← pow_add, Nat.add_sub_of_le hnm.le],
        show (1 / q_e - 1) ^ n * y ^ n - y ^ n * y ^ (m - n) * (1 / q_e - y) ^ n =
          y ^ n * (r 1 - r y) by dsimp only [r, a]; simp; ring]
      exact mul_neg_of_pos_of_neg hα0
        (mul_neg_of_pos_of_neg (pow_pos (hc_mem.1.trans hy_mem.1) n) (sub_neg.mpr hry_gt))
    intro u hu; by_contra hge
    have hu_pos := lt_of_le_of_ne (not_lt.mp hge)
      (fun h0 ↦ hu.1.ne' (hroot_eq u ⟨hc_mem.1.trans hu.1, hu.2⟩ h0.symm))
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc hp_cont.continuousOn
      (by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨hy_neg.le, hu_pos.le⟩)
    have hz_sub : z ∈ Ioo c_star 1 := ordConnected_Ioo.uIcc_subset hu hy_mem hz_mem
    linarith [hroot_eq z ⟨hc_mem.1.trans hz_sub.1, hz_sub.2⟩ hz_eq, hz_sub.1]

end SupercriticalPolynomialSign

/-! ### 2. Supercritical ODE Confinement and Asymptotic Regimes -/

section SupercriticalODEDynamics

private noncomputable def clampedRHSOn (Da α q_e : ℝ) (m n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (u : ℝ) : ℝ :=
  leadingOrderRHS Da α q_e m n (projIcc a b hab u : ℝ)

private lemma exists_lipschitzWith_clampedRHSOn (Da α q_e : ℝ) (m n : ℕ) (a b : ℝ) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedRHSOn Da α q_e m n a b hab) := by
  let dRHS : ℝ → ℝ := fun u ↦ (q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) *
    ((1 - α) * ((n : ℝ) * u ^ (n - 1)) - α * (((m : ℝ) * u ^ (m - 1)) * (1 / q_e - u) ^ n +
      u ^ m * ((n : ℝ) * (1 / q_e - u) ^ (n - 1) * (-1))))
  have hderiv : ∀ u : ℝ, HasDerivAt (leadingOrderRHS Da α q_e m n) (dRHS u) u := fun u ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 / q_e - t) ^ n)
        ((n : ℝ) * (1 / q_e - u) ^ (n - 1) * (-1)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow n (1 / q_e - u)).comp u ((hasDerivAt_id u).const_sub (1 / q_e))
    convert (((hasDerivAt_pow n u).const_mul (1 - α)).sub
      (((hasDerivAt_pow m u).const_mul α).mul hsub)).const_mul
      ((q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ))) using 1
    · ext y; rw [leadingOrderRHS_def, leadingOrderPoly_def]; rfl
    · ring
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (show ContinuousOn dRHS (Icc a b) by dsimp only [dRHS]; fun_prop)
  refine ⟨⟨max C 0, le_max_right C 0⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  set px : ℝ := (projIcc a b hab x : ℝ); set py : ℝ := (projIcc a b hab y : ℝ)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ (hderiv z).differentiableAt)
    (fun z hz ↦ by rw [(hderiv z).deriv]; exact (hC z hz).trans (le_max_left C 0))
    (convex_Icc a b) (projIcc a b hab y).2 (projIcc a b hab x).2
  have hproj_dist : |px - py| ≤ |x - y| := by
    rw [abs_le]; constructor <;> simp only [px, py, projIcc, max_def, min_def] <;>
      split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  change dist (leadingOrderRHS Da α q_e m n px) (leadingOrderRHS Da α q_e m n py) ≤
    (max C 0) * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  exact hmv.trans (mul_le_mul_of_nonneg_left hproj_dist (le_max_right C 0))

private lemma eq_of_deriv_eq_clampedRHS {v : ℝ → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v)
    (e : ℝ) {a b : ℝ} (hab : a ≤ b) (hve : v e = 0) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt G (v (G t)) (Ici t) t)
    (hGa : G a = e) : G b = e := by
  have hconst : ODE.globalSolution v hv e = fun _ ↦ e :=
    (ODE.eq_globalSolution v hv (fun t ↦ by rw [hve]; exact hasDerivAt_const t e)).symm
  let H : ℝ → ℝ := fun t ↦ ODE.globalSolution v hv e (t - a)
  have huniq : EqOn G H (Icc a b) := ODE_solution_unique (v := fun _ y ↦ v y) (K := K)
    (fun _ ↦ hv) hG_cont hG_deriv
    (fun t _ ↦ ((ODE.continuous_globalSolution_apply v hv e).comp
      (continuous_id.sub continuous_const)).continuousWithinAt)
    (fun t _ ↦ by
      simpa [Function.comp_def, mul_one] using ((ODE.hasDerivAt_globalSolution v hv e (t - a)).comp
        t ((hasDerivAt_id t).sub_const a)).hasDerivWithinAt)
    (by dsimp only [H]; rw [sub_self, ODE.globalSolution_zero]; exact hGa)
  have hb := huniq (right_mem_Icc.mpr hab); dsimp only [H] at hb; rwa [hconst] at hb

private lemma eq_const_of_isLeadingOrderSol_of_poly_eq_zero
    {Da α q_e : ℝ} (hDa : 0 < Da) (hq0 : 0 < q_e) (m n : ℕ)
    {G : ℝ → ℝ} (hG : IsLeadingOrderSol Da α q_e m n G)
    (η₀ : ℝ) (hp : leadingOrderPoly α q_e m n (G η₀) = 0) (η : ℝ) : G η = G η₀ := by
  have hG_sol := (isLeadingOrderSol_iff_deriv_eq hDa hq0 m n G).mp hG
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_sol t).continuousAt
  obtain ⟨t_min, _, ht_min⟩ :=
    isCompact_uIcc.exists_isMinOn (nonempty_uIcc (a := η₀) (b := η)) hG_cont.continuousOn
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := η₀) (b := η)) hG_cont.continuousOn
  let a := G t_min - 1; let b := G t_max + 1
  have hab : a ≤ b := by
    linarith [show G t_min ≤ G η₀ from ht_min left_mem_uIcc,
      show G η₀ ≤ G t_max from ht_max left_mem_uIcc]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedRHSOn Da α q_e m n a b hab
  let v := clampedRHSOn Da α q_e m n a b hab
  have hproj_mem : ∀ x ∈ Icc a b, (projIcc a b hab x : ℝ) = x := fun _ hx ↦
    congrArg Subtype.val (projIcc_of_mem hab hx)
  have hG_box : ∀ t ∈ uIcc η₀ η, G t ∈ Icc a b := fun t ht ↦
    ⟨by linarith [show G t_min ≤ G t from ht_min ht],
     by linarith [show G t ≤ G t_max from ht_max ht]⟩
  have hv_e : v (G η₀) = 0 := by
    dsimp only [v, clampedRHSOn]
    rw [hproj_mem _ (hG_box η₀ left_mem_uIcc), leadingOrderRHS_def, hp, mul_zero]
  rcases le_total η₀ η with hle | hlt
  · refine eq_of_deriv_eq_clampedRHS hK (G η₀) hle hv_e hG_cont.continuousOn (fun t ht ↦ ?_) rfl
    dsimp only [v, clampedRHSOn]
    rw [hproj_mem (G t) (hG_box t (by rw [uIcc_of_le hle]; exact Ico_subset_Icc_self ht))]
    exact (hG_sol t).hasDerivWithinAt
  · suffices h : (fun s ↦ G (-s)) (-η) = G η₀ by simpa using h
    refine eq_of_deriv_eq_clampedRHS hK.neg (G η₀) (by linarith : -η₀ ≤ -η)
      (by change -v (G η₀) = 0; rw [hv_e, neg_zero]) (hG_cont.comp continuous_neg).continuousOn
      (fun s hs ↦ ?_) (by change G (-(-η₀)) = G η₀; rw [neg_neg])
    have hd := (hG_sol (-s)).comp s (hasDerivAt_neg s)
    simp only [Function.comp_def, mul_neg_one] at hd
    dsimp only [Function.comp_apply, Pi.neg_apply, v, clampedRHSOn]
    rw [hproj_mem (G (-s))
      (hG_box (-s) (by rw [uIcc_of_ge hlt]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩))]
    exact hd.hasDerivWithinAt

private lemma mem_Ioo_of_isLeadingOrderSol_of_poly_zero
    {Da α q_e e₁ e₂ : ℝ} (hDa : 0 < Da) (hq0 : 0 < q_e) (m n : ℕ)
    (hp1 : leadingOrderPoly α q_e m n e₁ = 0) (hp2 : leadingOrderPoly α q_e m n e₂ = 0)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 ∈ Ioo e₁ e₂) :
    ∀ η : ℝ, F η ∈ Ioo e₁ e₂ := fun η ↦ by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).1.continuousAt
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · obtain ⟨η₁, _, hη₁⟩ := intermediate_value_uIcc hcont.continuousOn
      (by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨not_lt.mp hle, hF0.1.le⟩)
    linarith [eq_const_of_isLeadingOrderSol_of_poly_eq_zero hDa hq0 m n hF η₁ (hη₁ ▸ hp1) 0, hF0.1]
  · obtain ⟨η₂, _, hη₂⟩ := intermediate_value_uIcc hcont.continuousOn
      (Icc_subset_uIcc ⟨hF0.2.le, not_lt.mp hge⟩)
    linarith [eq_const_of_isLeadingOrderSol_of_poly_eq_zero hDa hq0 m n hF η₂ (hη₂ ▸ hp2) 0, hF0.2]

private lemma tendsto_deriv_zero_atTop_of_tendsto {H : ℝ → ℝ} {L M : ℝ}
    (hH : ∀ x : ℝ, HasDerivAt H (deriv H x) x)
    (hlim : Tendsto H atTop (𝓝 L)) (hdlim : Tendsto (deriv H) atTop (𝓝 M)) : M = 0 := by
  by_contra hne
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hdiff : Tendsto (fun k : ℕ ↦ H ((k : ℝ) + 1) - H (k : ℝ)) atTop (𝓝 0) := by
    simpa using (hlim.comp (hnat.atTop_add tendsto_const_nhds)).sub (hlim.comp hnat)
  have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (k : ℝ) ((k : ℝ) + 1), deriv H ξ = H ((k : ℝ) + 1) - H (k : ℝ) :=
    fun k ↦ by
      obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope H (lt_add_one (k : ℝ))
        (fun x _ ↦ (hH x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hH x).differentiableAt.differentiableWithinAt)
      exact ⟨ξ, hξ, by rwa [add_sub_cancel_left, div_one] at hs⟩
  choose ξ hξ_mem hξ_eq using hmvt
  exact hne (tendsto_nhds_unique (hdlim.comp (tendsto_atTop_mono (fun k ↦ (hξ_mem k).1.le) hnat))
    (hdiff.congr fun k ↦ (hξ_eq k).symm))

private lemma leadingOrder_asymptotics_of_sol
    {Da α q_e : ℝ} (hDa : 0 < Da) (hq0 : 0 < q_e) (m n : ℕ)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F)
    {L_bot L_top : ℝ} (hlim_bot : Tendsto F atBot (𝓝 L_bot))
    (hlim_top : Tendsto F atTop (𝓝 L_top)) :
    leadingOrderPoly α q_e m n L_bot = 0 ∧ leadingOrderPoly α q_e m n L_top = 0 ∧
      Tendsto (deriv F) atBot (𝓝 0) ∧ Tendsto (deriv F) atTop (𝓝 0) := by
  have hF_rhs : deriv F = fun η ↦ leadingOrderRHS Da α q_e m n (F η) := funext fun η ↦
    (((isLeadingOrderSol_iff_deriv_eq hDa hq0 m n F).mp hF) η).deriv
  have hcont : Continuous (leadingOrderRHS Da α q_e m n) := by
    rw [funext (leadingOrderRHS_def Da α q_e m n),
      funext (leadingOrderPoly_def α q_e m n)]; fun_prop
  have hd_lim_bot : Tendsto (deriv F) atBot (𝓝 (leadingOrderRHS Da α q_e m n L_bot)) :=
    hF_rhs ▸ (hcont.tendsto L_bot).comp hlim_bot
  have hd_lim_top : Tendsto (deriv F) atTop (𝓝 (leadingOrderRHS Da α q_e m n L_top)) :=
    hF_rhs ▸ (hcont.tendsto L_top).comp hlim_top
  have hm_top := tendsto_deriv_zero_atTop_of_tendsto (fun x ↦ (hF x).1) hlim_top hd_lim_top
  have hm_bot : leadingOrderRHS Da α q_e m n L_bot = 0 := by
    have hneg : ∀ x : ℝ, HasDerivAt (fun η ↦ F (-η)) (-deriv F (-x)) x := fun x ↦ by
      simpa [Function.comp_def, mul_neg_one] using (hF (-x)).1.comp x (hasDerivAt_neg x)
    have hd_neg : deriv (fun η ↦ F (-η)) = fun x ↦ -deriv F (-x) := funext fun x ↦ (hneg x).deriv
    linarith [tendsto_deriv_zero_atTop_of_tendsto (fun x ↦ (hneg x).differentiableAt.hasDerivAt)
      (hlim_bot.comp tendsto_neg_atTop_atBot)
      (hd_neg ▸ (hd_lim_bot.comp tendsto_neg_atTop_atBot).neg)]
  have hpos := (leadingOrderRHS_factor_pos hDa hq0 n).ne'
  exact ⟨(mul_eq_zero.mp (leadingOrderRHS_def Da α q_e m n L_bot ▸ hm_bot)).resolve_left hpos,
    (mul_eq_zero.mp (leadingOrderRHS_def Da α q_e m n L_top ▸ hm_top)).resolve_left hpos,
    hm_bot ▸ hd_lim_bot, hm_top ▸ hd_lim_top⟩

private lemma ciInf_ciSup_eq_of_mem_Ioo_of_poly_ne_zero
    {α q_e e₁ e₂ : ℝ} {m n : ℕ} {F : ℝ → ℝ}
    (hF_in : ∀ η : ℝ, F η ∈ Ioo e₁ e₂)
    (hp_ne : ∀ u ∈ Ioo e₁ e₂, leadingOrderPoly α q_e m n u ≠ 0)
    (hp_inf : leadingOrderPoly α q_e m n (⨅ η, F η) = 0)
    (hp_sup : leadingOrderPoly α q_e m n (⨆ η, F η) = 0) :
    (⨅ η, F η) = e₁ ∧ (⨆ η, F η) = e₂ := by
  have hbdd_b : BddBelow (range F) := ⟨e₁, by rintro _ ⟨η, rfl⟩; exact (hF_in η).1.le⟩
  have hbdd_a : BddAbove (range F) := ⟨e₂, by rintro _ ⟨η, rfl⟩; exact (hF_in η).2.le⟩
  refine ⟨le_antisymm (by_contra fun hgt ↦ hp_ne _
      ⟨not_le.mp hgt, (ciInf_le hbdd_b 0).trans_lt (hF_in 0).2⟩ hp_inf)
      (le_ciInf fun η ↦ (hF_in η).1.le),
    le_antisymm (ciSup_le fun η ↦ (hF_in η).2.le) (by_contra fun hlt ↦ hp_ne _
      ⟨(hF_in 0).1.trans_le (le_ciSup hbdd_a 0), not_le.mp hlt⟩ hp_sup)⟩

private lemma leadingOrder_dynamics_of_poly_pos
    {Da α q_e e₁ e₂ : ℝ} (hDa : 0 < Da) (hq0 : 0 < q_e) (m n : ℕ)
    (hp1 : leadingOrderPoly α q_e m n e₁ = 0) (hp2 : leadingOrderPoly α q_e m n e₂ = 0)
    (hp_pos : ∀ u ∈ Ioo e₁ e₂, 0 < leadingOrderPoly α q_e m n u)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 ∈ Ioo e₁ e₂) :
    (∀ η : ℝ, F η ∈ Ioo e₁ e₂) ∧ StrictMono F ∧ Tendsto F atBot (𝓝 e₁) ∧
      Tendsto F atTop (𝓝 e₂) ∧ Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) := by
  have hF_in := mem_Ioo_of_isLeadingOrderSol_of_poly_zero hDa hq0 m n hp1 hp2 hF hF0
  have hmono : StrictMono F := strictMono_of_deriv_pos fun ξ ↦ by
    rw [(((isLeadingOrderSol_iff_deriv_eq hDa hq0 m n F).mp hF) ξ).deriv, leadingOrderRHS_def]
    exact mul_pos (leadingOrderRHS_factor_pos hDa hq0 n) (hp_pos (F ξ) (hF_in ξ))
  have hlim_b := tendsto_atBot_ciInf hmono.monotone
    ⟨e₁, by rintro _ ⟨η, rfl⟩; exact (hF_in η).1.le⟩
  have hlim_t := tendsto_atTop_ciSup hmono.monotone
    ⟨e₂, by rintro _ ⟨η, rfl⟩; exact (hF_in η).2.le⟩
  obtain ⟨hp_b, hp_t, hd_b, hd_t⟩ := leadingOrder_asymptotics_of_sol hDa hq0 m n hF hlim_b hlim_t
  obtain ⟨hLb, hLt⟩ := ciInf_ciSup_eq_of_mem_Ioo_of_poly_ne_zero hF_in
    (fun u hu ↦ (hp_pos u hu).ne') hp_b hp_t
  exact ⟨hF_in, hmono, hLb ▸ hlim_b, hLt ▸ hlim_t, hd_b, hd_t⟩

private lemma leadingOrder_dynamics_of_poly_neg
    {Da α q_e e₁ e₂ : ℝ} (hDa : 0 < Da) (hq0 : 0 < q_e) (m n : ℕ)
    (hp1 : leadingOrderPoly α q_e m n e₁ = 0) (hp2 : leadingOrderPoly α q_e m n e₂ = 0)
    (hp_neg : ∀ u ∈ Ioo e₁ e₂, leadingOrderPoly α q_e m n u < 0)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 ∈ Ioo e₁ e₂) :
    (∀ η : ℝ, F η ∈ Ioo e₁ e₂) ∧ StrictAnti F ∧ Tendsto F atBot (𝓝 e₂) ∧
      Tendsto F atTop (𝓝 e₁) ∧ Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) := by
  have hF_in := mem_Ioo_of_isLeadingOrderSol_of_poly_zero hDa hq0 m n hp1 hp2 hF hF0
  have hanti : StrictAnti F := strictAnti_of_deriv_neg fun ξ ↦ by
    rw [(((isLeadingOrderSol_iff_deriv_eq hDa hq0 m n F).mp hF) ξ).deriv, leadingOrderRHS_def]
    exact mul_neg_of_pos_of_neg (leadingOrderRHS_factor_pos hDa hq0 n) (hp_neg (F ξ) (hF_in ξ))
  have hlim_t := tendsto_atTop_ciInf hanti.antitone
    ⟨e₁, by rintro _ ⟨η, rfl⟩; exact (hF_in η).1.le⟩
  have hlim_b := tendsto_atBot_ciSup hanti.antitone
    ⟨e₂, by rintro _ ⟨η, rfl⟩; exact (hF_in η).2.le⟩
  obtain ⟨hp_b, hp_t, hd_b, hd_t⟩ := leadingOrder_asymptotics_of_sol hDa hq0 m n hF hlim_b hlim_t
  obtain ⟨hLt, hLb⟩ := ciInf_ciSup_eq_of_mem_Ioo_of_poly_ne_zero hF_in
    (fun u hu ↦ (hp_neg u hu).ne) hp_t hp_b
  exact ⟨hF_in, hanti, hLb ▸ hlim_b, hLt ▸ hlim_t, hd_b, hd_t⟩

/-- Supercritical super-threshold regime (`main.tex`, line 469): when `1 ≤ n < m` and
`1 / q_e ≥ m / (m - n)`, every global solution `F` of `\eqref{eq:lead}` with
`F(0) = c₀ ∈ (0, 1)` satisfies `F(η) ∈ (0, 1)` for all `η ∈ ℝ`, is strictly increasing, and
connects `F(-∞) = 0` to `F(+∞) = 1` with `F'(±∞) = 0`. -/
theorem leadingOrder_strictMono_of_ge_threshold {Da α q_e c₀ : ℝ}
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n)
    (hthr : (m : ℝ) / ((m : ℝ) - (n : ℝ)) ≤ 1 / q_e)
    (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 = c₀) :
    (∀ η : ℝ, F η ∈ Ioo 0 1) ∧ StrictMono F ∧ Tendsto F atBot (𝓝 0) ∧
      Tendsto F atTop (𝓝 1) ∧ Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) :=
  leadingOrder_dynamics_of_poly_pos hDa hq0 m n (leadingOrderPoly_zero α q_e (by omega) hn)
    (leadingOrderPoly_one (sub_ne_zero.mpr hα1.ne') hq0.ne' (sub_ne_zero.mpr hq1.ne') m n hsips)
    (fun _ hu ↦
      leadingOrderPoly_pos_of_mem_Ioo_of_ge_threshold hα0 hα1 hq0 hq1 hn hnm hsips hthr hu.1 hu.2)
    hF (hF0 ▸ ⟨hc0, hc1⟩)

/-- Supercritical sub-threshold heteroclinic regime (`main.tex`, line 468): when `1 ≤ n < m` and
`1 < 1 / q_e < m / (m - n)` with interior equilibrium `c_star ∈ (0, 1)`, every global solution
`F` of `\eqref{eq:lead}` with `F(0) = c₀ ∈ (c_star, 1)` satisfies `F(η) ∈ (c_star, 1)` for all
`η ∈ ℝ`, is strictly decreasing, and forms a heteroclinic connection from `F(-∞) = 1` to
`F(+∞) = c_star` with `F'(±∞) = 0`. -/
theorem leadingOrder_heteroclinic_to_interior_root_of_lt_threshold
    {Da α q_e c_star c₀ : ℝ}
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n)
    (hthr : 1 / q_e < (m : ℝ) / ((m : ℝ) - (n : ℝ)))
    (hc_mem : c_star ∈ Ioo (0 : ℝ) 1) (hc_root : leadingOrderPoly α q_e m n c_star = 0)
    (hc0 : c_star < c₀) (hc1 : c₀ < 1)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 = c₀) :
    (∀ η : ℝ, F η ∈ Ioo c_star 1) ∧ StrictAnti F ∧ Tendsto F atBot (𝓝 1) ∧
      Tendsto F atTop (𝓝 c_star) ∧ Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) :=
  leadingOrder_dynamics_of_poly_neg hDa hq0 m n hc_root
    (leadingOrderPoly_one (sub_ne_zero.mpr hα1.ne') hq0.ne' (sub_ne_zero.mpr hq1.ne') m n hsips)
    (leadingOrderPoly_sign_of_lt_threshold hα0 hα1 hq0 hq1 hn hnm hsips hthr hc_mem hc_root).2
    hF (hF0 ▸ ⟨hc0, hc1⟩)

/-- Supercritical sub-threshold monotone regime below `c_star` (`main.tex`, line 468): when
`1 ≤ n < m` and `1 < 1 / q_e < m / (m - n)` with interior equilibrium `c_star ∈ (0, 1)`, every
global solution `F` of `\eqref{eq:lead}` with `F(0) = c₀ ∈ (0, c_star)` satisfies
`F(η) ∈ (0, c_star)` for all `η ∈ ℝ`, is strictly increasing, and connects `F(-∞) = 0` to
`F(+∞) = c_star` with `F'(±∞) = 0`. -/
theorem leadingOrder_strictMono_below_interior_root_of_lt_threshold
    {Da α q_e c_star c₀ : ℝ}
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n)
    (hthr : 1 / q_e < (m : ℝ) / ((m : ℝ) - (n : ℝ)))
    (hc_mem : c_star ∈ Ioo (0 : ℝ) 1) (hc_root : leadingOrderPoly α q_e m n c_star = 0)
    (hc0 : 0 < c₀) (hc1 : c₀ < c_star)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 = c₀) :
    (∀ η : ℝ, F η ∈ Ioo 0 c_star) ∧ StrictMono F ∧ Tendsto F atBot (𝓝 0) ∧
      Tendsto F atTop (𝓝 c_star) ∧ Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) :=
  leadingOrder_dynamics_of_poly_pos hDa hq0 m n (leadingOrderPoly_zero α q_e (by omega) hn)
    hc_root
    (leadingOrderPoly_sign_of_lt_threshold hα0 hα1 hq0 hq1 hn hnm hsips hthr hc_mem hc_root).1
    hF (hF0 ▸ ⟨hc0, hc1⟩)

end SupercriticalODEDynamics

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section SupercriticalWitnesses

/-- Concrete intended-domain witness for the supercritical super-threshold regime
(`Da = 1, m = 2, n = 1, q_e = 1 / 3, α = 1 / 3, c₀ = 1 / 2`, so `1 / q_e = 3 ≥ 2 = m / (m - n)`). -/
theorem supercritical_ge_threshold_witness :
    ∃ F : ℝ → ℝ, IsLeadingOrderSol 1 (1 / 3) (1 / 3) 2 1 F ∧ F 0 = 1 / 2 ∧
      StrictMono F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) := by
  have hsips : nonDimSipsRelation (1 / 3) (1 / 3) 1 := by rw [nonDimSipsRelation_iff]; norm_num
  obtain ⟨F, ⟨hF_sol, hF0⟩, _⟩ := existsUnique_leadingOrderIVP (Da := 1) (c₀ := 1 / 2) (m := 2)
    (n := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) hsips
    (by norm_num) (by norm_num)
  obtain ⟨_, hmono, hbot, htop, _, _⟩ := leadingOrder_strictMono_of_ge_threshold (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) hsips
    (by norm_num) (by norm_num) (by norm_num) hF_sol hF0
  exact ⟨F, hF_sol, hF0, hmono, hbot, htop⟩

/-- Concrete intended-domain witness for the supercritical sub-threshold heteroclinic regime
(`Da = 1, m = 2, n = 1, q_e = 2 / 3, α = 2 / 3`, where `1 / q_e = 3 / 2 < 2 = m / (m - n)` and
`c_star = 1 / 2` with `F(0) = 3 / 4 ∈ (1 / 2, 1)`). -/
theorem supercritical_lt_threshold_witness :
    ∃ c_star ∈ Ioo (0 : ℝ) 1, leadingOrderPoly (2 / 3) (2 / 3) 2 1 c_star = 0 ∧
      ∃ F : ℝ → ℝ, IsLeadingOrderSol 1 (2 / 3) (2 / 3) 2 1 F ∧
        StrictAnti F ∧ Tendsto F atBot (𝓝 1) ∧ Tendsto F atTop (𝓝 c_star) := by
  have hsips : nonDimSipsRelation (2 / 3) (2 / 3) 1 := by rw [nonDimSipsRelation_iff]; norm_num
  have hc_root : leadingOrderPoly (2 / 3) (2 / 3) 2 1 (1 / 2) = 0 := by
    rw [leadingOrderPoly_def]; norm_num
  obtain ⟨F, ⟨hF_sol, hF0⟩, _⟩ := existsUnique_leadingOrderIVP (Da := 1) (c₀ := 3 / 4) (m := 2)
    (n := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) hsips
    (by norm_num) (by norm_num)
  obtain ⟨_, hanti, hbot, htop, _, _⟩ := leadingOrder_heteroclinic_to_interior_root_of_lt_threshold
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    hsips (by norm_num) (by norm_num) hc_root (by norm_num) (by norm_num) hF_sol hF0
  exact ⟨1 / 2, by norm_num, hc_root, F, hF_sol, hanti, hbot, htop⟩

end SupercriticalWitnesses

end Papers.arxiv_2507_16404
