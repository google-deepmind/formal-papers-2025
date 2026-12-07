module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302v1,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02302.Defs

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exponential Tail Bound and General $L_p$ Approximation Criterion (Theorems 1–2)

Formalizes Theorems 1 and 2 from:
Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the space $L_p(T)$ of
stochastic processes from $\mathrm{Sub}_\varphi(\Omega)$ decomposable in series with independent
elements* (`arXiv:2505.02302v1`, Section 1, Theorems 1–2).

All proofs are established under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using interval Jensen's inequality, Tonelli's theorem, and Young–Fenchel duality.

## Main declarations

* `Papers.arxiv_2505_02302.theorem_1_kozachenko_kamenshchikova`: Theorem 1,
  almost-sure $L_p(\mathbb{T}, \mu)$ integrability and exponential tail bound
  `P{∫ |X(t)|^p dμ > δ} ≤ 2 exp(-φ^*((δ / c)^{1/p}))` when `0 < c` and
  `c (f(c^{1/p} p / δ^{1/p}))^p < δ`.
* `Papers.arxiv_2505_02302.theorem_1_kozachenko_kamenshchikova_zero`: degenerate `c = 0` case
  of Theorem 1.
* `Papers.arxiv_2505_02302.theorem_2_general_lp_approx`: Theorem 2 on a
  general $\sigma$-finite measure space $(\mathbb{T}, \mu)$.
* `Papers.arxiv_2505_02302.theorem_2_general_lp_approx_of_le_div_rpow`: Theorem 2 in the
  explicit inverse-Legendre form `c_N ≤ δ / u_α^p` (equation `(1)`).
* `Papers.arxiv_2505_02302.theorem_2_general_lp_approx_zero`: degenerate `c_N = 0` case of
  Theorem 2.
* `Papers.arxiv_2505_02302.theorem_2_general_lp_approx_interval`: Theorem 2 specialized to
  `L_p(0, T)` for `0 < T`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

/-! ### Orlicz density and Young–Fenchel duality helpers -/

section OrliczDensityHelpers

private lemma hasOrliczDensity_nonneg {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    (hf : HasOrliczDensity φ f) {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  by_contra! hfx
  have hint_eq : ∫ v in Set.Ioc (0 : ℝ) x, f v = φ x := by
    rw [← intervalIntegral.integral_of_le hx.le]
    exact (hf.2.2 x hx).2
  have hle : ∫ v in Set.Ioc (0 : ℝ) x, f v ≤ ∫ v in Set.Ioc (0 : ℝ) x, f x := by
    refine setIntegral_mono_on (hf.2.2 x hx).1.1 (integrableOn_const (by simp))
      measurableSet_Ioc fun v hv ↦ ?_
    exact hf.1 hv.1 hx hv.2
  rw [hint_eq, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hx.le, smul_eq_mul] at hle
  have hpos : 0 < φ x := hφ.pos_of_ne_zero hx.ne'
  nlinarith

private lemma hasOrliczDensity_integral_bounds {φ f : ℝ → ℝ} (hf : HasOrliczDensity φ f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * f a ≤ φ b - φ a ∧ φ b - φ a ≤ (b - a) * f b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha_mem : a ∈ Set.uIcc (0 : ℝ) b := Set.mem_uIcc.mpr (Or.inl ⟨ha.le, hab⟩)
  have hsub : ∫ v in a..b, f v = φ b - φ a := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf.2.2 a ha).1 ((hf.2.2 b hb).1.mono_set (Set.uIcc_subset_uIcc_right ha_mem))
    rw [(hf.2.2 a ha).2, (hf.2.2 b hb).2] at hadj
    linarith
  have hioc : ∫ v in Set.Ioc a b, f v = φ b - φ a := by
    rw [← intervalIntegral.integral_of_le hab, hsub]
  have hint_ab : IntegrableOn f (Set.Ioc a b) volume :=
    ((hf.2.2 b hb).1.mono_set (Set.uIcc_subset_uIcc_right ha_mem)).1
  have hvol : volume.real (Set.Ioc a b) = b - a := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  refine ⟨?_, ?_⟩
  · have h1 : ∫ v in Set.Ioc a b, f a ≤ ∫ v in Set.Ioc a b, f v :=
      setIntegral_mono_on (integrableOn_const (by simp)) hint_ab measurableSet_Ioc
        fun v hv ↦ hf.1 ha (lt_of_lt_of_le ha hv.1.le) hv.1.le
    rwa [setIntegral_const, hvol, smul_eq_mul, hioc] at h1
  · have h2 : ∫ v in Set.Ioc a b, f v ≤ ∫ v in Set.Ioc a b, f b :=
      setIntegral_mono_on hint_ab (integrableOn_const (by simp)) measurableSet_Ioc
        fun v hv ↦ hf.1 (lt_of_lt_of_le ha hv.1.le) hb hv.2
    rwa [setIntegral_const, hvol, smul_eq_mul, hioc] at h2

private lemma hasOrliczDensity_tendsto_atTop {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    (hf : HasOrliczDensity φ f) : Tendsto f atTop atTop := by
  have hbound : ∀ u : ℝ, 0 < u → φ u / u ≤ f (2 * u) := fun u hu ↦ by
    have hconv := hφ.2.2.1.2 (Set.mem_univ (2 * u)) (Set.mem_univ (0 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, mul_zero, add_zero, hφ.map_zero] at hconv
    have h2u : (1 / 2 : ℝ) * (2 * u) = u := by ring
    rw [h2u] at hconv
    have h2phi : 2 * φ u ≤ φ (2 * u) := by linarith
    have hib := (hasOrliczDensity_integral_bounds hf hu (b := 2 * u) (by linarith)).2
    have hib' : φ (2 * u) - φ u ≤ u * f (2 * u) := by
      calc φ (2 * u) - φ u ≤ (2 * u - u) * f (2 * u) := hib
        _ = u * f (2 * u) := by ring
    rw [div_le_iff₀ hu]
    linarith
  rw [Filter.tendsto_atTop]
  intro M
  rw [Filter.eventually_atTop]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hφ.2.2.2.2.2.2 M)
  refine ⟨max 1 (2 * K), fun x hx ↦ ?_⟩
  have hmax1 : (1 : ℝ) ≤ max 1 (2 * K) := le_max_left 1 (2 * K)
  have hmax2 : 2 * K ≤ max 1 (2 * K) := le_max_right 1 (2 * K)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hmax1.trans hx)
  have hx2_ge : K ≤ x / 2 := by linarith [hmax2.trans hx]
  have h1 : M ≤ φ (x / 2) / (x / 2) := hK (x / 2) hx2_ge
  have h2 := hbound (x / 2) (half_pos hx_pos)
  rw [mul_div_cancel₀ x two_ne_zero] at h2
  exact h1.trans h2

private lemma hasOrliczDensity_subgradient {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    (hf : HasOrliczDensity φ f) {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    f lam * y - φ y ≤ f lam * lam - φ lam := by
  rcases le_or_gt lam y with hly | hyl
  · have h1 := (hasOrliczDensity_integral_bounds hf hlam hly).1
    nlinarith
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [hφ.map_zero, mul_zero, zero_sub]
      have hphi_tendsto : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
        (hφ.1.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hid_tendsto : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun ε : ℝ ↦ (lam - ε) * f lam - (φ lam - φ ε))
          (𝓝[>] (0 : ℝ)) (𝓝 ((lam - 0) * f lam - (φ lam - φ 0))) :=
        ((tendsto_const_nhds.sub hid_tendsto).mul tendsto_const_nhds).sub
          (tendsto_const_nhds.sub hphi_tendsto)
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (lam - ε) * f lam - (φ lam - φ ε) := by
        filter_upwards [Ioo_mem_nhdsGT hlam] with ε hε
        have h2 := (hasOrliczDensity_integral_bounds hf hε.1 hε.2.le).2
        linarith
      have hlim_nonneg : 0 ≤ (lam - 0) * f lam - (φ lam - φ 0) :=
        ge_of_tendsto hlim hev
      rw [hφ.map_zero] at hlim_nonneg
      linarith
    · have h2 := (hasOrliczDensity_integral_bounds hf hy_pos hyl.le).2
      nlinarith

private lemma youngFenchel_bddAbove {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (x : ℝ) :
    BddAbove (Set.range fun y : ℝ ↦ x * y - φ y) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hφ.2.2.2.2.2.2.eventually (Filter.eventually_gt_atTop (|x| + 1)))
  let R : ℝ := max 1 M
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  refine ⟨|x| * R, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hyR : |y| ≤ R
  · have hxy : x * y ≤ |x| * R :=
      (le_abs_self (x * y)).trans ((abs_mul x y).le.trans
        (mul_le_mul_of_nonneg_left hyR (abs_nonneg x)))
    linarith [hφ.nonneg y]
  · push Not at hyR
    have habs_pos : 0 < |y| := lt_trans hR_pos hyR
    have hgeM : M ≤ |y| := le_trans (le_max_right 1 M) hyR.le
    have hdiv : |x| + 1 < φ |y| / |y| := hM |y| hgeM
    have hphi_gt : (|x| + 1) * |y| < φ |y| := (lt_div_iff₀ habs_pos).mp hdiv
    rw [hφ.eq_abs y] at hphi_gt
    have hxy : x * y ≤ |x| * |y| := (le_abs_self (x * y)).trans (abs_mul x y).le
    have hneg : x * y - φ y ≤ 0 := by nlinarith
    exact hneg.trans (mul_nonneg (abs_nonneg x) hR_pos.le)

private lemma youngFenchel_mono_nonneg {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    youngFenchel φ x ≤ youngFenchel φ y := by
  refine csSup_le ⟨0, ⟨0, by simp [hφ.map_zero]⟩⟩ ?_
  rintro _ ⟨z, rfl⟩
  rcases le_total 0 z with hz | hz
  · exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hxy hz) (φ z)).trans
      (le_csSup (youngFenchel_bddAbove hφ y) ⟨z, rfl⟩)
  · have hneg : x * z - φ z ≤ 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hx hz, hφ.nonneg z]
    exact hneg.trans ((by simp [hφ.map_zero] : y * 0 - φ 0 = 0).ge.trans
      (le_csSup (youngFenchel_bddAbove hφ y) ⟨0, rfl⟩))

private lemma youngFenchel_eq_of_hasOrliczDensity {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    (hf : HasOrliczDensity φ f) {p u₀ : ℝ} (hp : 0 < p) (hu₀ : 0 < u₀)
    (hfu : f (p / u₀) < u₀) :
    ∃ lamStar : ℝ, p / u₀ < lamStar ∧ youngFenchel φ u₀ = lamStar * u₀ - φ lamStar := by
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ f lam ≤ u₀}
  have hp_pos : 0 < p / u₀ := div_pos hp hu₀
  have hS_ne : S.Nonempty := ⟨p / u₀, hp_pos, hfu.le⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp (hasOrliczDensity_tendsto_atTop hφ hf) (u₀ + 1))
    refine ⟨max 1 M, fun lam hlam ↦ ?_⟩
    by_contra! hgt
    have h1 := hM lam (le_trans (le_max_right 1 M) hgt.le)
    linarith [hlam.2]
  let lamStar : ℝ := sSup S
  have hlt_lamStar : p / u₀ < lamStar := by
    have hcont := hf.2.1 (p / u₀) hp_pos
    have hev : ∀ᶠ x : ℝ in 𝓝[≥] (p / u₀), f x < u₀ :=
      hcont.eventually (Iio_mem_nhds hfu)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hε_lt⟩ := hev
    let x₁ : ℝ := p / u₀ + ε / 2
    have hx₁_gt : p / u₀ < x₁ := by dsimp [x₁]; linarith
    have hx₁_pos : 0 < x₁ := hp_pos.trans hx₁_gt
    have hx₁_dist : dist x₁ (p / u₀) < ε := by
      rw [Real.dist_eq, show x₁ - p / u₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    have hx₁_mem : x₁ ∈ S :=
      ⟨hx₁_pos, (hε_lt hx₁_dist (Set.mem_Ici.mpr hx₁_gt.le)).le⟩
    exact lt_of_lt_of_le hx₁_gt (le_csSup hS_bdd hx₁_mem)
  have hlamStar_pos : 0 < lamStar := lt_trans hp_pos hlt_lamStar
  refine ⟨lamStar, hlt_lamStar, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨0, ⟨0, by simp [hφ.map_zero]⟩⟩ ?_
    rintro _ ⟨z, rfl⟩
    suffices hnonneg : ∀ y : ℝ, 0 ≤ y → u₀ * y - φ y ≤ lamStar * u₀ - φ lamStar by
      rcases le_total 0 z with hz | hz
      · exact hnonneg z hz
      · have hle_abs : u₀ * z - φ z ≤ u₀ * (-z) - φ (-z) := by
          rw [hφ.even z]
          nlinarith
        exact hle_abs.trans (hnonneg (-z) (neg_nonneg.mpr hz))
    intro y hy
    rcases lt_trichotomy y lamStar with hyl | rfl | hly
    · have hex : ∀ n : ℕ, ∃ x ∈ S, lamStar - 1 / ((n : ℝ) + 1) < x := fun n ↦
        exists_lt_of_lt_csSup hS_ne (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose x hxS hx_gt using hex
      have hx_tendsto : Tendsto x atTop (𝓝 lamStar) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ ↦ lamStar - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ lamStar)
          ?_ tendsto_const_nhds (fun n ↦ (hx_gt n).le) (fun n ↦ le_csSup hS_bdd (hxS n))
        have h0 : Tendsto (fun n : ℕ ↦ lamStar - 1 / ((n : ℝ) + 1)) atTop (𝓝 (lamStar - 0)) :=
          (tendsto_const_nhds (x := lamStar)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using h0
      have hev_y : ∀ᶠ n : ℕ in atTop, y ≤ x n :=
        (hx_tendsto.eventually (Ioi_mem_nhds hyl)).mono fun _ h ↦ h.le
      have hev_bound : ∀ᶠ n : ℕ in atTop, u₀ * y - φ y ≤ u₀ * x n - φ (x n) := by
        filter_upwards [hev_y] with n hyn
        have hsub := hasOrliczDensity_subgradient hφ hf (hxS n).1 hy
        have hfx : f (x n) ≤ u₀ := (hxS n).2
        have hmul : (u₀ - f (x n)) * y ≤ (u₀ - f (x n)) * x n :=
          mul_le_mul_of_nonneg_left hyn (sub_nonneg.mpr hfx)
        linarith
      have hphi_comp : Tendsto (fun n : ℕ ↦ φ (x n)) atTop (𝓝 (φ lamStar)) :=
        (hφ.1.tendsto lamStar).comp hx_tendsto
      have hlim_rhs : Tendsto (fun n : ℕ ↦ u₀ * x n - φ (x n)) atTop
          (𝓝 (lamStar * u₀ - φ lamStar)) := by
        have h1 : Tendsto (fun n : ℕ ↦ u₀ * x n - φ (x n)) atTop
            (𝓝 (u₀ * lamStar - φ lamStar)) :=
          ((tendsto_const_nhds (x := u₀)).mul hx_tendsto).sub hphi_comp
        rwa [mul_comm u₀ lamStar] at h1
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hev_bound
    · ring_nf; exact le_rfl
    · have hlam_mem : lamStar ∈ Set.uIcc (0 : ℝ) y :=
        Set.mem_uIcc.mpr (Or.inl ⟨hlamStar_pos.le, hly.le⟩)
      have hioc : ∫ v in Set.Ioc lamStar y, f v = φ y - φ lamStar := by
        rw [← intervalIntegral.integral_of_le hly.le]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hf.2.2 lamStar hlamStar_pos).1
          ((hf.2.2 y (hlamStar_pos.trans hly)).1.mono_set (Set.uIcc_subset_uIcc_right hlam_mem))
        rw [(hf.2.2 lamStar hlamStar_pos).2, (hf.2.2 y (hlamStar_pos.trans hly)).2] at hadj
        linarith
      have hint_ly : IntegrableOn f (Set.Ioc lamStar y) volume :=
        ((hf.2.2 y (hlamStar_pos.trans hly)).1.mono_set (Set.uIcc_subset_uIcc_right hlam_mem)).1
      have hge_u0 : ∫ v in Set.Ioc lamStar y, u₀ ≤ ∫ v in Set.Ioc lamStar y, f v := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint_ly measurableSet_Ioc
          fun v hv ↦ ?_
        by_contra! hfv
        have hv_mem : v ∈ S := ⟨hlamStar_pos.trans hv.1, hfv.le⟩
        exact not_lt_of_ge (le_csSup hS_bdd hv_mem) hv.1
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hly.le), smul_eq_mul, hioc] at hge_u0
      linarith
  · exact (by ring : lamStar * u₀ - φ lamStar = u₀ * lamStar - φ lamStar) ▸
      le_csSup (youngFenchel_bddAbove hφ u₀) ⟨lamStar, rfl⟩

end OrliczDensityHelpers

/-! ### Convex majorant for Jensen's inequality -/

section JensenMajorant

private def jensenMajorant (p lamStar y₀ y : ℝ) : ℝ :=
  if y ≤ y₀ then (Real.exp p / y₀) * y else Real.exp (lamStar * y ^ (1 / p))

private def jensenMajorantDeriv (p lamStar y₀ y : ℝ) : ℝ :=
  if y ≤ y₀ then Real.exp p / y₀
  else Real.exp (lamStar * y ^ (1 / p)) * (lamStar * (1 / p) * y ^ (1 / p - 1))

private lemma jensenMajorant_exp_at_y₀ {p lamStar : ℝ} (hp : 0 < p) (hlam : 0 < lamStar) :
    Real.exp (lamStar * ((p / lamStar) ^ p) ^ (1 / p)) = Real.exp p := by
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one,
    mul_div_cancel₀ _ hlam.ne']

private lemma jensenMajorant_at_y₀ {p lamStar : ℝ} (hp : 0 < p) (hlam : 0 < lamStar) :
    jensenMajorant p lamStar ((p / lamStar) ^ p) ((p / lamStar) ^ p) = Real.exp p := by
  simp only [jensenMajorant, le_rfl, ↓reduceIte]
  have hy₀ : 0 < (p / lamStar) ^ p := by positivity
  exact div_mul_cancel₀ _ hy₀.ne'

private lemma jensenMajorant_nonneg {p lamStar y₀ y : ℝ} (hy₀ : 0 < y₀) (hy : 0 ≤ y) :
    0 ≤ jensenMajorant p lamStar y₀ y := by
  simp only [jensenMajorant]
  split_ifs
  · positivity
  · exact (Real.exp_pos _).le

private lemma jensenMajorant_le_exp {p lamStar y : ℝ} (hp : 0 < p) (hlam : 0 < lamStar)
    (hy : 0 ≤ y) :
    jensenMajorant p lamStar ((p / lamStar) ^ p) y ≤ Real.exp (lamStar * y ^ (1 / p)) := by
  let y₀ : ℝ := (p / lamStar) ^ p
  have hy₀ : 0 < y₀ := by positivity
  simp only [jensenMajorant]
  split_ifs with hle
  · set s : ℝ := lamStar * y ^ (1 / p)
    have hs_nn : 0 ≤ s := by positivity
    have hsp_le : s / p ≤ Real.exp (s / p - 1) := by linarith [Real.add_one_le_exp (s / p - 1)]
    have hrpow := Real.rpow_le_rpow (by positivity) hsp_le hp.le
    rw [← Real.exp_mul, show (s / p - 1) * p = s - p by field_simp [hp.ne']] at hrpow
    have hy_div : y / y₀ = (s / p) ^ p := by
      have hy_eq : y = (y ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hy, one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hy_eq]
      dsimp [y₀, s]
      rw [← Real.div_rpow (Real.rpow_nonneg hy _) (by positivity)]
      congr 1
      field_simp [hp.ne', hlam.ne']
    calc (Real.exp p / y₀) * y = Real.exp p * (y / y₀) := by ring
      _ = Real.exp p * (s / p) ^ p := by rw [hy_div]
      _ ≤ Real.exp p * Real.exp (s - p) := mul_le_mul_of_nonneg_left hrpow (Real.exp_pos p).le
      _ = Real.exp s := by rw [← Real.exp_add]; congr 1; ring
  · exact le_rfl

private lemma jensenMajorant_strictMonoOn {p lamStar : ℝ} (hp : 0 < p) (hlam : 0 < lamStar) :
    StrictMonoOn (jensenMajorant p lamStar ((p / lamStar) ^ p)) (Set.Ici 0) := by
  set y₀ : ℝ := (p / lamStar) ^ p
  have hy₀ : 0 < y₀ := by positivity
  have hright : StrictMonoOn (fun y : ℝ ↦ Real.exp (lamStar * y ^ (1 / p))) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact Real.exp_strictMono (mul_lt_mul_of_pos_left
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (one_div_pos.mpr hp) hx hy hxy) hlam)
  intro x hx y hy hxy
  simp only [jensenMajorant]
  split_ifs with hxy₀ hyy₀ hyy₀'
  · exact mul_lt_mul_of_pos_left hxy (div_pos (Real.exp_pos p) hy₀)
  · push Not at hyy₀
    have h1 : (Real.exp p / y₀) * x ≤ (Real.exp p / y₀) * y₀ :=
      mul_le_mul_of_nonneg_left hxy₀ (div_pos (Real.exp_pos p) hy₀).le
    rw [div_mul_cancel₀ _ hy₀.ne'] at h1
    have h2 : Real.exp p < Real.exp (lamStar * y ^ (1 / p)) := by
      rw [← jensenMajorant_exp_at_y₀ hp hlam]
      exact hright (Set.mem_Ici.mpr hy₀.le) hy hyy₀
    exact h1.trans_lt h2
  · push Not at hxy₀
    linarith
  · exact hright hx hy hxy

private lemma jensenMajorant_hasDerivAt {p lamStar : ℝ} (hp : 0 < p) (hlam : 0 < lamStar)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (jensenMajorant p lamStar ((p / lamStar) ^ p))
      (jensenMajorantDeriv p lamStar ((p / lamStar) ^ p) y) y := by
  let y₀ : ℝ := (p / lamStar) ^ p
  have hy₀ : 0 < y₀ := by positivity
  have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (Real.exp p / y₀) * x) (Real.exp p / y₀) t :=
    fun t ↦ by simpa using (hasDerivAt_id t).const_mul (Real.exp p / y₀)
  have hexp : ∀ t : ℝ, 0 < t → HasDerivAt (fun x : ℝ ↦ Real.exp (lamStar * x ^ (1 / p)))
      (Real.exp (lamStar * t ^ (1 / p)) * (lamStar * (1 / p) * t ^ (1 / p - 1))) t := by
    intro t ht
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 / p)) ((1 / p) * t ^ (1 / p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hmul : HasDerivAt (fun x : ℝ ↦ lamStar * x ^ (1 / p))
        (lamStar * (1 / p) * t ^ (1 / p - 1)) t := by
      simpa [mul_assoc] using hrpow.const_mul lamStar
    exact hmul.exp
  have hat_y₀ : Real.exp (lamStar * y₀ ^ (1 / p)) * (lamStar * (1 / p) * y₀ ^ (1 / p - 1)) =
      Real.exp p / y₀ := by
    rw [jensenMajorant_exp_at_y₀ hp hlam, Real.rpow_sub hy₀, Real.rpow_one]
    have hy₀_rpow : y₀ ^ (1 / p) = p / lamStar := by
      dsimp [y₀]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hy₀_rpow]
    field_simp [hp.ne', hlam.ne', hy₀.ne']
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · dsimp only [jensenMajorantDeriv]
    split_ifs with h1
    · refine (hlin y).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [jensenMajorant, y₀, ht.le]
    · exact absurd hlt.le h1
  · dsimp only [jensenMajorantDeriv]
    split_ifs with h1
    · have hleft : HasDerivWithinAt (jensenMajorant p lamStar y₀) (Real.exp p / y₀)
          (Set.Iic y₀) y₀ :=
        (hlin y₀).hasDerivWithinAt.congr (fun t ht ↦ by simp [jensenMajorant, Set.mem_Iic.mp ht])
          (by simp [jensenMajorant])
      have hright : HasDerivWithinAt (jensenMajorant p lamStar y₀) (Real.exp p / y₀)
          (Set.Ici y₀) y₀ := by
        rw [← hat_y₀]
        refine (hexp y₀ hy₀).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
        · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hty₀
          · rw [jensenMajorant_at_y₀ hp hlam, jensenMajorant_exp_at_y₀ hp hlam]
          · simp [jensenMajorant, not_le.mpr hty₀]
        · rw [jensenMajorant_at_y₀ hp hlam, jensenMajorant_exp_at_y₀ hp hlam]
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact absurd le_rfl h1
  · dsimp only [jensenMajorantDeriv]
    split_ifs with h1
    · exact absurd h1 (not_le.mpr hgt)
    · refine (hexp y hy).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [jensenMajorant, y₀, not_le.mpr ht]

private lemma jensenMajorant_convexOn {p lamStar : ℝ} (hp : 1 ≤ p) (hlam : 0 < lamStar) :
    ConvexOn ℝ (Set.Ici 0) (jensenMajorant p lamStar ((p / lamStar) ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let y₀ : ℝ := (p / lamStar) ^ p
  have hy₀ : 0 < y₀ := by positivity
  have hdiff : DifferentiableOn ℝ (jensenMajorant p lamStar y₀) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun y hy ↦ (jensenMajorant_hasDerivAt hp0 hlam hy).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (jensenMajorant p lamStar y₀) (Set.Ici (0 : ℝ)) := by
    intro y hy
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hy_pos
    · have hev : jensenMajorant p lamStar y₀ =ᶠ[𝓝 (0 : ℝ)] fun x ↦ (Real.exp p / y₀) * x := by
        filter_upwards [Iio_mem_nhds hy₀] with x hx
        simp [jensenMajorant, hx.le]
      exact (ContinuousAt.congr_of_eventuallyEq (by fun_prop) hev).continuousWithinAt
    · exact (jensenMajorant_hasDerivAt hp0 hlam hy_pos).continuousAt.continuousWithinAt
  let ψ : ℝ → ℝ := fun s ↦ Real.exp s * s ^ (1 - p)
  have hψ_mono : MonotoneOn ψ (Set.Ici p) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici p) ?_ ?_ ?_
    · refine Real.continuous_exp.continuousOn.mul ?_
      exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦
        Or.inl (lt_of_lt_of_le hp0 (Set.mem_Ici.mp hs)).ne'
    · rw [interior_Ici]
      intro s hs
      have hs0 : 0 < s := hp0.trans (Set.mem_Ioi.mp hs)
      exact (Real.differentiableAt_exp.mul
        (Real.differentiableAt_rpow_const_of_ne _ hs0.ne')).differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs_gt : p < s := Set.mem_Ioi.mp hs
      have hs0 : 0 < s := hp0.trans hs_gt
      have hd : HasDerivAt ψ (Real.exp s * s ^ (-p) * (s + 1 - p)) s := by
        have h1 : HasDerivAt ψ (Real.exp s * s ^ (1 - p) +
            Real.exp s * ((1 - p) * s ^ (1 - p - 1))) s :=
          (Real.hasDerivAt_exp s).mul (Real.hasDerivAt_rpow_const (Or.inl hs0.ne'))
        refine h1.congr_deriv ?_
        have hpow_eq : s ^ (1 - p) = s ^ (-p) * s := by
          rw [show (1 - p : ℝ) = -p + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
        rw [show (1 - p - 1 : ℝ) = -p by ring, hpow_eq]
        ring
      rw [hd.deriv]
      have h1 : 0 ≤ s + 1 - p := by linarith
      positivity
  have hderiv_mono : MonotoneOn (deriv (jensenMajorant p lamStar y₀))
      (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    have hcongr : Set.EqOn (deriv (jensenMajorant p lamStar y₀))
        (jensenMajorantDeriv p lamStar y₀) (Set.Ioi 0) :=
      fun y hy ↦ (jensenMajorant_hasDerivAt hp0 hlam hy).deriv
    refine MonotoneOn.congr (fun x hx y hy hxy ↦ ?_) hcongr.symm
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hformula : ∀ t : ℝ, 0 < t →
        Real.exp (lamStar * t ^ (1 / p)) * (lamStar * (1 / p) * t ^ (1 / p - 1)) =
          (lamStar ^ p / p) * ψ (lamStar * t ^ (1 / p)) := fun t ht ↦ by
      dsimp [ψ]
      rw [Real.mul_rpow hlam.le (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul ht.le, show (1 / p) * (1 - p) = 1 / p - 1 by field_simp [hp0.ne']]
      have hlam_pow : lamStar * (1 / p) = (lamStar ^ p / p) * lamStar ^ (1 - p) := by
        rw [show (1 - p : ℝ) = 1 + -p by ring, Real.rpow_add hlam, Real.rpow_one,
          Real.rpow_neg hlam.le]
        field_simp [hp0.ne', hlam.ne']
      calc Real.exp (lamStar * t ^ (1 / p)) * (lamStar * (1 / p) * t ^ (1 / p - 1))
          = Real.exp (lamStar * t ^ (1 / p)) * ((lamStar * (1 / p)) * t ^ (1 / p - 1)) := by ring
        _ = Real.exp (lamStar * t ^ (1 / p)) *
              (((lamStar ^ p / p) * lamStar ^ (1 - p)) * t ^ (1 / p - 1)) := by rw [hlam_pow]
        _ = (lamStar ^ p / p) *
              (Real.exp (lamStar * t ^ (1 / p)) * (lamStar ^ (1 - p) * t ^ (1 / p - 1))) := by ring
    have hat_y₀ : (lamStar ^ p / p) * ψ (lamStar * y₀ ^ (1 / p)) = Real.exp p / y₀ := by
      rw [← hformula y₀ hy₀, jensenMajorant_exp_at_y₀ hp0 hlam, Real.rpow_sub hy₀, Real.rpow_one]
      have hy₀_rpow : y₀ ^ (1 / p) = p / lamStar := by
        dsimp [y₀]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [hy₀_rpow]
      field_simp [hp0.ne', hlam.ne', hy₀.ne']
    have hs_ge_p : ∀ t : ℝ, y₀ ≤ t → p ≤ lamStar * t ^ (1 / p) := fun t ht ↦ by
      have hr := Real.rpow_le_rpow hy₀.le ht (one_div_nonneg.mpr hp0.le)
      have hy₀_rpow : y₀ ^ (1 / p) = p / lamStar := by
        dsimp [y₀]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [hy₀_rpow] at hr
      calc p = lamStar * (p / lamStar) := by field_simp [hlam.ne']
        _ ≤ lamStar * t ^ (1 / p) := mul_le_mul_of_nonneg_left hr hlam.le
    simp only [jensenMajorantDeriv]
    split_ifs with hxy₀ hyy₀ hyy₀'
    · exact le_rfl
    · push Not at hyy₀
      rw [hformula y hy0, ← hat_y₀]
      exact mul_le_mul_of_nonneg_left
        (hψ_mono (Set.mem_Ici.mpr (hs_ge_p y₀ le_rfl)) (Set.mem_Ici.mpr (hs_ge_p y hyy₀.le))
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hy₀.le hyy₀.le (one_div_nonneg.mpr hp0.le)) hlam.le))
        (by positivity)
    · push Not at hxy₀
      linarith
    · push Not at hxy₀ hyy₀'
      rw [hformula x hx0, hformula y hy0]
      exact mul_le_mul_of_nonneg_left
        (hψ_mono (Set.mem_Ici.mpr (hs_ge_p x hxy₀.le)) (Set.mem_Ici.mpr (hs_ge_p y hyy₀'.le))
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hx0.le hxy (one_div_nonneg.mpr hp0.le)) hlam.le))
        (by positivity)
  exact hderiv_mono.convexOn_of_deriv (convex_Ici 0) hcont hdiff

private lemma linear_le_jensenMajorant {p lamStar : ℝ} (hp : 1 ≤ p) (hlam : 0 < lamStar)
    {y : ℝ} (hy : 0 ≤ y) :
    (Real.exp p / ((p / lamStar) ^ p)) * y ≤
      jensenMajorant p lamStar ((p / lamStar) ^ p) y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set y₀ : ℝ := (p / lamStar) ^ p
  have hy₀ : 0 < y₀ := by positivity
  by_cases hle : y ≤ y₀
  · simp [jensenMajorant, y₀, hle]
  · push Not at hle
    have hconv := jensenMajorant_convexOn hp hlam
    have h0 : jensenMajorant p lamStar y₀ 0 = 0 := by simp [jensenMajorant, hy₀.le]
    have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hy_mem : y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hy
    have hslope := hconv.slope_mono_adjacent h0_mem hy_mem hy₀ hle
    rw [h0, sub_zero, sub_zero, jensenMajorant_at_y₀ hp0 hlam] at hslope
    rw [div_le_div_iff₀ hy₀ (sub_pos.mpr hle)] at hslope
    rw [div_mul_eq_mul_div, div_le_iff₀ hy₀]
    linarith

end JensenMajorant

/-! ### Sub-$\varphi$ closure and Theorem 1 -/

section Theorem1

private lemma memSubPhi_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {ξ η : Ω → ℝ} (hξ : MemSubPhi φ ξ P) (hη : MemSubPhi φ η P) :
    MemSubPhi φ (fun ω ↦ ξ ω - η ω) P := by
  let τ₁ : ℝ≥0 := ⟨tauPhi φ ξ P, tauPhi_nonneg φ ξ P⟩
  let τ₂ : ℝ≥0 := ⟨tauPhi φ η P, tauPhi_nonneg φ η P⟩
  have hMGF₁ : HasSubPhiMGF φ ⊤ ξ τ₁ P := hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 hξ.2
  have hMGF₂ : HasSubPhiMGF φ ⊤ (-η) τ₂ P :=
    (hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 hη.2).neg (fun x _ ↦ hφ.even x)
  have hint_abs : ∀ (Z : Ω → ℝ) (τ : ℝ≥0), HasSubPhiMGF φ ⊤ Z τ P → Integrable Z P := by
    intro Z τ hZ
    obtain ⟨h1, _⟩ := hZ.integrable_and_mgf_le hφ.map_zero (lam := 1) ENNReal.ofReal_lt_top
    obtain ⟨h2, _⟩ := hZ.integrable_and_mgf_le hφ.map_zero (lam := -1) ENNReal.ofReal_lt_top
    have hae : AEMeasurable Z P := by
      simpa using aemeasurable_of_aemeasurable_exp h1.1.aemeasurable
    refine (h1.add h2).mono' hae.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hle : |Z ω| ≤ Real.exp (Z ω) + Real.exp (-Z ω) := by
      rcases le_total 0 (Z ω) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.add_one_le_exp (Z ω), Real.exp_pos (-Z ω)]
      · rw [abs_of_nonpos h0]
        linarith [Real.add_one_le_exp (-Z ω), Real.exp_pos (Z ω)]
    simpa [one_mul, neg_one_mul] using hle
  have hint_ξ : Integrable ξ P := hint_abs ξ τ₁ hMGF₁
  have hint_η : Integrable η P := by
    simpa using (hint_abs (-η) τ₂ hMGF₂).neg
  have hmean : P[fun ω ↦ ξ ω - η ω] = 0 := by
    rw [integral_sub hint_ξ hint_η, hξ.1, hη.1, sub_zero]
  have hbound : subPhiENorm φ ⊤ (fun ω ↦ ξ ω - η ω) P ≤ ((τ₁ + τ₂ : ℝ≥0) : ℝ≥0∞) := by
    refine subPhiENorm_le_of_hasSubPhiMGF ?_
    by_cases hτ₁ : τ₁ = 0
    · rw [hτ₁, zero_add]
      have hMGF₁0 : HasSubPhiMGF φ ⊤ ξ 0 P := hτ₁ ▸ hMGF₁
      exact hMGF₂.congr (by
        filter_upwards [hMGF₁0.ae_eq_zero_of_zero] with ω hω
        simp [hω, sub_eq_add_neg])
    by_cases hτ₂ : τ₂ = 0
    · rw [hτ₂, add_zero]
      have hMGF₂0 : HasSubPhiMGF φ ⊤ (-η) 0 P := hτ₂ ▸ hMGF₂
      exact hMGF₁.congr (by
        filter_upwards [hMGF₂0.ae_eq_zero_of_zero] with ω hω
        have hη0 : η ω = 0 := neg_eq_zero.mp hω
        simp [hη0])
    have h1pos : 0 < τ₁ := pos_iff_ne_zero.mpr hτ₁
    have h2pos : 0 < τ₂ := pos_iff_ne_zero.mpr hτ₂
    refine ⟨fun h0 ↦ absurd h0 (add_pos h1pos h2pos).ne', fun _ lam _ ↦ ?_⟩
    set r : ℝ := ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₁ : ℝ)
    set q : ℝ := ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₂ : ℝ)
    have h1ne : (τ₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h1pos).ne'
    have h2ne : (τ₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h2pos).ne'
    have hr1 : 1 < r := (one_lt_div (NNReal.coe_pos.mpr h1pos)).mpr
      (by linarith [NNReal.coe_pos.mpr h2pos])
    have hrq_eq : 1 / r + 1 / q = 1 := by
      have hsum_ne : (τ₁ : ℝ) + (τ₂ : ℝ) ≠ 0 :=
        (add_pos (NNReal.coe_pos.mpr h1pos) (NNReal.coe_pos.mpr h2pos)).ne'
      dsimp [r, q]
      field_simp [h1ne, h2ne, hsum_ne]
    have hrq : r.HolderConjugate q :=
      Real.holderConjugate_iff.mpr ⟨hr1, by simpa only [one_div] using hrq_eq⟩
    obtain ⟨hint₁, hmgf₁⟩ := hMGF₁.2 h1pos (r * lam) ENNReal.ofReal_lt_top
    obtain ⟨hint₂, hmgf₂⟩ := hMGF₂.2 h2pos (q * lam) ENNReal.ofReal_lt_top
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P hrq
      (f := fun ω ↦ ENNReal.ofReal (Real.exp (lam * ξ ω)))
      (g := fun ω ↦ ENNReal.ofReal (Real.exp (lam * (-η ω))))
      (ENNReal.measurable_ofReal.comp_aemeasurable ((hint_ξ.1.aemeasurable.const_mul lam).exp))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((hint_η.1.aemeasurable.neg.const_mul lam).exp))
    have hpow : ∀ (s : ℝ) (Z : Ω → ℝ) (ω : Ω),
        (ENNReal.ofReal (Real.exp (lam * Z ω))) ^ s = ENNReal.ofReal (Real.exp (s * lam * Z ω)) :=
      fun s Z ω ↦ by rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (lam * ξ ω)) *
        ENNReal.ofReal (Real.exp (lam * (-η ω))) =
        ENNReal.ofReal (Real.exp (lam * (ξ ω - η ω))) := fun ω ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp_rw [Pi.mul_apply, hprod, hpow r ξ, hpow q (fun ω ↦ -η ω)] at hHolder
    dsimp only [Pi.neg_apply] at hint₂
    rw [← ofReal_integral_eq_lintegral_ofReal hint₁ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hint₂ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      at hHolder
    have hr_mul : r * lam * (τ₁ : ℝ) = lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ) := by
      rw [show r = ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₁ : ℝ) from rfl, NNReal.coe_add]
      field_simp [h1ne]
    have hq_mul : q * lam * (τ₂ : ℝ) = lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ) := by
      rw [show q = ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₂ : ℝ) from rfl, NNReal.coe_add]
      field_simp [h2ne]
    rw [hr_mul] at hmgf₁
    rw [hq_mul] at hmgf₂
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (ξ ω - η ω))) ∂P ≤
        ENNReal.ofReal (Real.exp (φ (lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ)))) :=
      hHolder.trans <| (mul_le_mul
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmgf₁) (by positivity))
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmgf₂) (by positivity))
        zero_le zero_le).trans_eq
        ((ENNReal.rpow_add_of_nonneg (1 / r) (1 / q) (by positivity) (by positivity)).symm.trans
          (by rw [hrq_eq, ENNReal.rpow_one]))
    have hint_sub : Integrable (fun ω ↦ Real.exp (lam * (ξ ω - η ω))) P :=
      ⟨((hint_ξ.1.aemeasurable.sub hint_η.1.aemeasurable).const_mul lam).exp.aestronglyMeasurable,
       by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
    exact ⟨hint_sub, by rwa [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, mgf,
      ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]⟩
  exact ⟨hmean, lt_of_le_of_lt hbound ENNReal.coe_lt_top⟩

/-- **Theorem 1 (degenerate `c = 0` case)** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`):
when `∫ t, (τ_φ(X(t)))^p dμ = 0`, the process `X` vanishes `μ × P`-a.e., so
`∫ |X(t)|^p dμ < ∞` almost surely and `P{∫ |X(t)|^p dμ > δ} = 0` for every `δ > 0`.
Established under standard Lean axioms. -/
theorem theorem_1_kozachenko_kamenshchikova_zero {𝕋 Ω : Type*} [MeasurableSpace 𝕋]
    {μ : Measure 𝕋} [SigmaFinite μ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) {X : 𝕋 → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) (μ.prod P))
    (hX_sub : ∀ t : 𝕋, MemSubPhi φ (X t) P)
    (hc_int : Integrable (fun t : 𝕋 ↦ (tauPhi φ (X t) P) ^ p) μ)
    {δ : ℝ} (hδ : 0 < δ) (hc0 : ∫ t : 𝕋, (tauPhi φ (X t) P) ^ p ∂μ = 0) :
    (∀ᵐ ω ∂P, Integrable (fun t : 𝕋 ↦ |X t ω| ^ p) μ) ∧
      P.real {ω : Ω | δ < ∫ t : 𝕋, |X t ω| ^ p ∂μ} = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hτ_ae0 : ∀ᵐ t ∂μ, tauPhi φ (X t) P = 0 := by
    have hpow := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun t ↦ Real.rpow_nonneg (tauPhi_nonneg φ (X t) P) p) hc_int).mp hc0
    filter_upwards [hpow] with t ht
    exact (Real.rpow_eq_zero (tauPhi_nonneg φ (X t) P) hp0.ne').mp ht
  have hae_prod : AEStronglyMeasurable (fun q : 𝕋 × Ω ↦ |X q.1 q.2| ^ p) (μ.prod P) := by
    have h1 : AEMeasurable (fun q : 𝕋 × Ω ↦ |Function.uncurry X q| ^ p) (μ.prod P) :=
      (Real.continuous_rpow_const hp0.le).aemeasurable.comp_aemeasurable
        hX_meas.norm.aemeasurable
    simpa [Function.uncurry] using h1.aestronglyMeasurable
  have hofReal_meas : AEMeasurable (fun q : 𝕋 × Ω ↦ ENNReal.ofReal (|X q.1 q.2| ^ p))
      (μ.prod P) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hae_prod.aemeasurable
  have hlint_prod : ∫⁻ q : 𝕋 × Ω, ENNReal.ofReal (|X q.1 q.2| ^ p) ∂(μ.prod P) = 0 := by
    rw [lintegral_prod _ hofReal_meas]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hτ_ae0] with t ht
    have hMGF := hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 (hX_sub t).2
    have hτ0 : (⟨tauPhi φ (X t) P, tauPhi_nonneg φ (X t) P⟩ : ℝ≥0) = 0 := by ext; exact ht
    rw [hτ0] at hMGF
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hMGF.ae_eq_zero_of_zero] with ω hω
    simp [hω, Real.zero_rpow hp0.ne']
  rw [lintegral_prod_symm _ hofReal_meas] at hlint_prod
  have hae_ω_lint : ∀ᵐ ω ∂P, ∫⁻ t : 𝕋, ENNReal.ofReal (|X t ω| ^ p) ∂μ = 0 :=
    (lintegral_eq_zero_iff' (AEMeasurable.lintegral_prod_left' hofReal_meas)).mp hlint_prod
  have hae_ω_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t : 𝕋 ↦ |X t ω| ^ p) μ :=
    hae_prod.prodMk_right
  have hae_int : ∀ᵐ ω ∂P, Integrable (fun t : 𝕋 ↦ |X t ω| ^ p) μ := by
    filter_upwards [hae_ω_lint, hae_ω_meas] with ω hlint hmeas
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) p), hlint]
    exact ENNReal.zero_lt_top
  refine ⟨hae_int, ?_⟩
  have hae_le : ∀ᵐ ω ∂P, ∫ t : 𝕋, |X t ω| ^ p ∂μ ≤ δ := by
    filter_upwards [hae_ω_lint, hae_ω_meas] with ω hlint hmeas
    have hint_eq : ∫ t : 𝕋, |X t ω| ^ p ∂μ = 0 := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hmeas, hlint,
        ENNReal.toReal_zero]
    linarith
  have hnull : P {ω : Ω | δ < ∫ t : 𝕋, |X t ω| ^ p ∂μ} = 0 := by
    rw [ae_iff] at hae_le
    refine measure_mono_null (fun ω hω ↦ ?_) hae_le
    simp only [Set.mem_ofPred_eq] at hω
    exact not_le.mpr hω
  simp [Measure.real, hnull]

/-- **Theorem 1**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 115–126):
if `X = {X(t), t ∈ 𝕋} ⊂ Sub_φ(Ω)` with `c = ∫_𝕋 (τ_φ(X(t)))^p dμ < ∞`, `0 < c`, `1 ≤ p`, and
`c * (f(c^{1/p} p / δ^{1/p}))^p < δ`, then `∫_𝕋 |X(t)|^p dμ < ∞` with probability `1` and
`P{∫_𝕋 |X(t)|^p dμ > δ} ≤ 2 exp(-φ^*((δ / c)^{1/p}))`.
Established under standard Lean axioms. -/
theorem theorem_1_kozachenko_kamenshchikova {𝕋 Ω : Type*} [MeasurableSpace 𝕋]
    {μ : Measure 𝕋} [SigmaFinite μ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {X : 𝕋 → Ω → ℝ} (hX_meas : AEStronglyMeasurable (Function.uncurry X) (μ.prod P))
    (hX_sub : ∀ t : 𝕋, MemSubPhi φ (X t) P)
    (hc_int : Integrable (fun t : 𝕋 ↦ (tauPhi φ (X t) P) ^ p) μ)
    {c δ : ℝ} (hc_eq : c = ∫ t : 𝕋, (tauPhi φ (X t) P) ^ p ∂μ)
    (hc_pos : 0 < c) (hδ : 0 < δ)
    (hcond : c * (f (c ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    (∀ᵐ ω ∂P, Integrable (fun t : 𝕋 ↦ |X t ω| ^ p) μ) ∧
      P.real {ω : Ω | δ < ∫ t : 𝕋, |X t ω| ^ p ∂μ} ≤
        2 * Real.exp (-youngFenchel φ ((δ / c) ^ (1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let u₀ : ℝ := (δ / c) ^ (1 / p)
  have hu₀ : 0 < u₀ := Real.rpow_pos_of_pos (div_pos hδ hc_pos) _
  have harg_eq : c ^ (1 / p) * p / δ ^ (1 / p) = p / u₀ := by
    dsimp [u₀]
    rw [Real.div_rpow hδ.le hc_pos.le]
    field_simp [hc_pos.ne', hδ.ne']
  have hfu_nonneg : 0 ≤ f (p / u₀) := hasOrliczDensity_nonneg hφ hf (div_pos hp0 hu₀)
  have hfu : f (p / u₀) < u₀ := by
    rw [harg_eq] at hcond
    have h1 : (f (p / u₀)) ^ p < δ / c := by
      rw [lt_div_iff₀' hc_pos]
      exact hcond
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hfu_nonneg p) h1 (one_div_pos.mpr hp0)
    rwa [← Real.rpow_mul hfu_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
  obtain ⟨lamStar, hlam_gt, hyoung_eq⟩ := youngFenchel_eq_of_hasOrliczDensity hφ hf hp0 hu₀ hfu
  have hlamStar_pos : 0 < lamStar := lt_trans (div_pos hp0 hu₀) hlam_gt
  let y₀ : ℝ := (p / lamStar) ^ p
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_lt : y₀ < δ / c := by
    have h1 : p / lamStar < u₀ := by
      rw [div_lt_iff₀ hlamStar_pos, mul_comm, ← div_lt_iff₀ hu₀]
      exact hlam_gt
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hp0
    have hu₀_p : u₀ ^ p = δ / c := by
      dsimp [u₀]
      rw [← Real.rpow_mul (div_nonneg hδ.le hc_pos.le), one_div_mul_cancel hp0.ne', Real.rpow_one]
    rwa [hu₀_p] at h2
  let τ : 𝕋 → ℝ := fun t ↦ tauPhi φ (X t) P
  have hτ_nn : ∀ t : 𝕋, 0 ≤ τ t := fun t ↦ tauPhi_nonneg φ (X t) P
  have hτ_meas : AEMeasurable τ μ := by
    have heq : τ = fun t ↦ ((τ t) ^ p) ^ (1 / p) := funext fun t ↦ by
      rw [one_div]
      exact (Real.rpow_rpow_inv (hτ_nn t) hp0.ne').symm
    rw [heq]
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).aemeasurable.comp_aemeasurable
      hc_int.aemeasurable
  let w : 𝕋 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((τ t) ^ p / c)
  have hw_meas : AEMeasurable w μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hc_int.1.aemeasurable.div_const c)
  let ν : Measure 𝕋 := μ.withDensity w
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hc_int.div_const c)
        (Eventually.of_forall fun t ↦ div_nonneg (Real.rpow_nonneg (hτ_nn t) p) hc_pos.le),
      integral_div, ← hc_eq, div_self hc_pos.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  let Y : 𝕋 → Ω → ℝ := fun t ω ↦ if 0 < τ t then |X t ω / τ t| ^ p else 0
  have hY_nn : ∀ t ω, 0 ≤ Y t ω := fun t ω ↦ by
    by_cases h : 0 < τ t <;> simp only [Y, h, ↓reduceIte] <;> positivity
  let G : 𝕋 → Ω → ℝ := fun t ω ↦ jensenMajorant p lamStar y₀ (Y t ω)
  let τm : 𝕋 → ℝ := hτ_meas.mk τ
  have hτm_ae : τ =ᵐ[μ] τm := hτ_meas.ae_eq_mk
  have hτm_meas : Measurable τm := hτ_meas.measurable_mk
  let invTau : 𝕋 → ℝ := fun t ↦ if 0 < τm t then (τm t)⁻¹ else 0
  have hinvTau_meas : Measurable invTau :=
    Measurable.ite (measurableSet_Ioi.preimage hτm_meas) hτm_meas.inv measurable_const
  have hY_meas_μ : AEMeasurable (Function.uncurry Y) (μ.prod P) := by
    let Ym : 𝕋 × Ω → ℝ := fun q ↦ |Function.uncurry X q * invTau q.1| ^ p
    have hYm_meas : AEMeasurable Ym (μ.prod P) :=
      (Real.continuous_rpow_const hp0.le).aemeasurable.comp_aemeasurable
        (hX_meas.aemeasurable.mul (hinvTau_meas.comp measurable_fst).aemeasurable).norm
    refine hYm_meas.congr ?_
    have hae_fst : ∀ᵐ q : 𝕋 × Ω ∂(μ.prod P), τ q.1 = τm q.1 :=
      Measure.quasiMeasurePreserving_fst.ae hτm_ae
    filter_upwards [hae_fst] with q hq
    dsimp [Ym, Y, invTau, Function.uncurry]
    rw [← hq]
    by_cases hτq : 0 < τ q.1
    · simp [hτq, div_eq_mul_inv]
    · simp [hτq, Real.zero_rpow hp0.ne']
  have hjm_meas : Measurable (jensenMajorant p lamStar y₀) :=
    Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  have hG_meas_μ : AEMeasurable (Function.uncurry G) (μ.prod P) :=
    hjm_meas.comp_aemeasurable hY_meas_μ
  have hν_ac : ν.prod P ≪ μ.prod P :=
    Measure.AbsolutelyContinuous.prod (withDensity_absolutelyContinuous μ w)
      Measure.AbsolutelyContinuous.rfl
  have hY_meas_ν : AEMeasurable (Function.uncurry Y) (ν.prod P) := hY_meas_μ.mono_ac hν_ac
  have hG_meas_ν : AEMeasurable (Function.uncurry G) (ν.prod P) := hG_meas_μ.mono_ac hν_ac
  have hG_ofReal_ν : AEMeasurable (fun q : 𝕋 × Ω ↦ ENNReal.ofReal (G q.1 q.2)) (ν.prod P) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hG_meas_ν
  have htonelli_G : ∫⁻ ω : Ω, ∫⁻ t : 𝕋, ENNReal.ofReal (G t ω) ∂ν ∂P ≤
      ENNReal.ofReal (2 * Real.exp (φ lamStar)) := by
    rw [← lintegral_prod_symm _ hG_ofReal_ν, lintegral_prod _ hG_ofReal_ν]
    have hrow : ∀ t : 𝕋, ∫⁻ ω : Ω, ENNReal.ofReal (G t ω) ∂P ≤
        ENNReal.ofReal (2 * Real.exp (φ lamStar)) := by
      intro t
      by_cases hτt : 0 < τ t
      · obtain ⟨hint_pos, hmgf_pos⟩ := mgf_le_exp_tauPhi hφ.map_zero hφ.1 (hX_sub t).2
          (lamStar / τ t)
        obtain ⟨hint_neg, hmgf_neg⟩ := mgf_le_exp_tauPhi hφ.map_zero hφ.1 (hX_sub t).2
          (-(lamStar / τ t))
        rw [div_mul_cancel₀ _ hτt.ne'] at hmgf_pos
        rw [neg_mul, div_mul_cancel₀ _ hτt.ne', hφ.even lamStar] at hmgf_neg
        have hpt : ∀ ω : Ω, ENNReal.ofReal (G t ω) ≤
            ENNReal.ofReal (Real.exp ((lamStar / τ t) * X t ω)) +
              ENNReal.ofReal (Real.exp (-(lamStar / τ t) * X t ω)) := fun ω ↦ by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hj := jensenMajorant_le_exp hp0 hlamStar_pos (hY_nn t ω)
          have hYrpow : (Y t ω) ^ (1 / p) = |X t ω| / τ t := by
            simp only [Y, hτt, ↓reduceIte]
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
              abs_div, abs_of_pos hτt]
          have harg : lamStar * (Y t ω) ^ (1 / p) = |(lamStar / τ t) * X t ω| := by
            rw [hYrpow, abs_mul, abs_of_pos (div_pos hlamStar_pos hτt)]
            ring
          change G t ω ≤ _
          rw [harg] at hj
          refine hj.trans ?_
          set z : ℝ := (lamStar / τ t) * X t ω
          have hz_neg : -z = -(lamStar / τ t) * X t ω := by dsimp [z]; ring
          rw [← hz_neg]
          rcases le_total 0 z with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-z)]
          · rw [abs_of_nonpos h0]; linarith [Real.exp_pos z]
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_add_left' (f := fun ω ↦ ENNReal.ofReal (Real.exp ((lamStar / τ t) * X t ω)))
            (ENNReal.measurable_ofReal.comp_aemeasurable hint_pos.1.aemeasurable),
          ← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          ← ofReal_integral_eq_lintegral_ofReal hint_neg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        have hsum_le : ∫ ω, Real.exp ((lamStar / τ t) * X t ω) ∂P +
            ∫ ω, Real.exp (-(lamStar / τ t) * X t ω) ∂P ≤ 2 * Real.exp (φ lamStar) := by
          change mgf (X t) P (lamStar / τ t) + mgf (X t) P (-(lamStar / τ t)) ≤ _
          linarith
        exact (add_le_add (ENNReal.ofReal_le_ofReal hmgf_pos)
          (ENNReal.ofReal_le_ofReal hmgf_neg)).trans_eq
          (by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring)
      · have hzero : ∀ ω : Ω, ENNReal.ofReal (G t ω) = 0 := fun ω ↦ by
          simp [G, Y, hτt, jensenMajorant, hy₀_pos.le]
        simp [hzero]
    calc ∫⁻ t : 𝕋, ∫⁻ ω : Ω, ENNReal.ofReal (G t ω) ∂P ∂ν
        ≤ ∫⁻ _ : 𝕋, ENNReal.ofReal (2 * Real.exp (φ lamStar)) ∂ν := lintegral_mono hrow
      _ = ENNReal.ofReal (2 * Real.exp (φ lamStar)) := by simp
  have hae_X_prod : AEStronglyMeasurable (fun q : 𝕋 × Ω ↦ |X q.1 q.2| ^ p) (μ.prod P) := by
    have h1 : AEMeasurable (fun q : 𝕋 × Ω ↦ |Function.uncurry X q| ^ p) (μ.prod P) :=
      (Real.continuous_rpow_const hp0.le).aemeasurable.comp_aemeasurable
        hX_meas.norm.aemeasurable
    simpa [Function.uncurry] using h1.aestronglyMeasurable
  let D : 𝕋 → Ω → ℝ := fun t ω ↦ |((τ t) ^ p / c) * Y t ω - |X t ω| ^ p / c|
  have hD_meas : AEMeasurable (fun q : 𝕋 × Ω ↦ ENNReal.ofReal (D q.1 q.2)) (μ.prod P) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    have h1 : AEMeasurable (fun q : 𝕋 × Ω ↦ ((τ q.1) ^ p / c) * Y q.1 q.2) (μ.prod P) :=
      ((hc_int.1.aemeasurable.div_const c).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul hY_meas_μ
    exact (h1.sub (hae_X_prod.aemeasurable.div_const c)).norm
  have hD_ae : ∀ᵐ ω ∂P, (fun t : 𝕋 ↦ ((τ t) ^ p / c) * Y t ω) =ᵐ[μ]
      (fun t : 𝕋 ↦ |X t ω| ^ p / c) := by
    have hlint_D : ∫⁻ ω : Ω, ∫⁻ t : 𝕋, ENNReal.ofReal (D t ω) ∂μ ∂P = 0 := by
      rw [← lintegral_prod_symm _ hD_meas, lintegral_prod _ hD_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
      by_cases hτt : 0 < τ t
      · refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun ω ↦ ?_)
        have hY_eq : ((τ t) ^ p / c) * Y t ω = |X t ω| ^ p / c := by
          simp only [Y, hτt, ↓reduceIte]
          rw [abs_div, abs_of_pos hτt, Real.div_rpow (abs_nonneg _) hτt.le]
          field_simp [hτt.ne', hc_pos.ne']
        simp [D, hY_eq]
      · have hτ0 : τ t = 0 := le_antisymm (not_lt.mp hτt) (hτ_nn t)
        have hMGF := hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 (hX_sub t).2
        have hτ0' : (⟨tauPhi φ (X t) P, tauPhi_nonneg φ (X t) P⟩ : ℝ≥0) = 0 := by ext; exact hτ0
        rw [hτ0'] at hMGF
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hMGF.ae_eq_zero_of_zero] with ω hω
        simp [D, Y, hτ0, hω, Real.zero_rpow hp0.ne']
    have hae_ω_D := (lintegral_eq_zero_iff' (AEMeasurable.lintegral_prod_left' hD_meas)).mp hlint_D
    have hae_ω_D_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t : 𝕋 ↦ ENNReal.ofReal (D t ω)) μ :=
      hD_meas.aestronglyMeasurable.prodMk_right
    filter_upwards [hae_ω_D, hae_ω_D_meas] with ω hω hω_meas
    have hae_t := (lintegral_eq_zero_iff' hω_meas.aemeasurable).mp hω
    filter_upwards [hae_t] with t ht
    have hD0 : D t ω = 0 := (ENNReal.ofReal_eq_zero.mp ht).antisymm (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hD0)
  have hae_G_fin : ∀ᵐ ω ∂P, ∫⁻ t : 𝕋, ENNReal.ofReal (G t ω) ∂ν < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_left' hG_ofReal_ν)
      (lt_of_le_of_lt htonelli_G ENNReal.ofReal_lt_top).ne
  have hae_G_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t : 𝕋 ↦ G t ω) ν :=
    hG_meas_ν.aestronglyMeasurable.prodMk_right
  have hae_Y_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t : 𝕋 ↦ Y t ω) ν :=
    hY_meas_ν.aestronglyMeasurable.prodMk_right
  have hae_Y_meas_μ : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t : 𝕋 ↦ Y t ω) μ :=
    hY_meas_μ.aestronglyMeasurable.prodMk_right
  have hae_X_meas : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun t : 𝕋 ↦ |X t ω| ^ p) μ :=
    hae_X_prod.prodMk_right
  have hae_good : ∀ᵐ ω ∂P, Integrable (fun t : 𝕋 ↦ |X t ω| ^ p) μ ∧
      (∫ t : 𝕋, |X t ω| ^ p ∂μ) / c = ∫ t : 𝕋, Y t ω ∂ν ∧
      Integrable (fun t : 𝕋 ↦ Y t ω) ν ∧ Integrable (fun t : 𝕋 ↦ G t ω) ν := by
    filter_upwards [hae_G_fin, hae_G_meas, hae_Y_meas, hae_Y_meas_μ, hae_X_meas, hD_ae]
      with ω hGfin hGmeas hYmeas hYmeas_μ hXmeas hDeq
    have hint_G : Integrable (fun t : 𝕋 ↦ G t ω) ν := by
      refine ⟨hGmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦
        jensenMajorant_nonneg hy₀_pos (hY_nn t ω))]
      exact hGfin
    have hint_Y : Integrable (fun t : 𝕋 ↦ Y t ω) ν := by
      have hconst_pos : 0 < Real.exp p / y₀ := div_pos (Real.exp_pos p) hy₀_pos
      have hint_scaled : Integrable (fun t : 𝕋 ↦ (Real.exp p / y₀) * Y t ω) ν := by
        refine hint_G.mono' (hYmeas.const_mul _) (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hconst_pos.le (hY_nn t ω))]
        exact linear_le_jensenMajorant hp hlamStar_pos (hY_nn t ω)
      exact (hint_scaled.const_mul (Real.exp p / y₀)⁻¹).congr
        (Eventually.of_forall fun t ↦ inv_mul_cancel_left₀ hconst_pos.ne' _)
    have hlint_eq : ∫⁻ t : 𝕋, ENNReal.ofReal (|X t ω| ^ p / c) ∂μ =
        ∫⁻ t : 𝕋, ENNReal.ofReal (Y t ω) ∂ν := by
      have hlint_ν : ∫⁻ t : 𝕋, ENNReal.ofReal (Y t ω) ∂ν =
          ∫⁻ t : 𝕋, w t * ENNReal.ofReal (Y t ω) ∂μ :=
        lintegral_withDensity_eq_lintegral_mul₀ hw_meas
          (ENNReal.measurable_ofReal.comp_aemeasurable hYmeas_μ.aemeasurable)
      rw [hlint_ν]
      refine lintegral_congr_ae ?_
      filter_upwards [hDeq] with t ht
      dsimp [w]
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (hτ_nn t) p) hc_pos.le), ht]
    have hint_Xc : Integrable (fun t : 𝕋 ↦ |X t ω| ^ p / c) μ := by
      refine ⟨(hXmeas.aemeasurable.div_const c).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hc_pos.le), hlint_eq,
        ← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ hY_nn t ω)]
      exact hint_Y.2
    have hint_X : Integrable (fun t : 𝕋 ↦ |X t ω| ^ p) μ := by
      simpa [div_mul_cancel₀ _ hc_pos.ne'] using hint_Xc.mul_const c
    have hint_val : (∫ t : 𝕋, |X t ω| ^ p ∂μ) / c = ∫ t : 𝕋, Y t ω ∂ν := by
      rw [← integral_div,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun t ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hc_pos.le)
          hint_Xc.1,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ hY_nn t ω) hint_Y.1,
        hlint_eq]
    exact ⟨hint_X, hint_val, hint_Y, hint_G⟩
  refine ⟨hae_good.mono fun _ h ↦ h.1, ?_⟩
  let Gset : Set Ω := {ω : Ω | Integrable (fun t : 𝕋 ↦ |X t ω| ^ p) μ ∧
      (∫ t : 𝕋, |X t ω| ^ p ∂μ) / c = ∫ t : 𝕋, Y t ω ∂ν ∧
      Integrable (fun t : 𝕋 ↦ Y t ω) ν ∧ Integrable (fun t : 𝕋 ↦ G t ω) ν}
  let E : Set Ω := {ω : Ω | δ < ∫ t : 𝕋, |X t ω| ^ p ∂μ}
  let E' : Set Ω := E ∩ Gset
  have hPE_le : P E ≤ P E' := by
    have hdiff0 : P (E \ Gset) = 0 :=
      measure_mono_null (fun _ hω ↦ hω.2) (ae_iff.mp hae_good)
    calc P E ≤ P (E' ∪ (E \ Gset)) := measure_mono (fun ω hω ↦ by
          by_cases hG : ω ∈ Gset
          · exact Or.inl ⟨hω, hG⟩
          · exact Or.inr ⟨hω, hG⟩)
      _ ≤ P E' + P (E \ Gset) := measure_union_le _ _
      _ = P E' := by rw [hdiff0, add_zero]
  have hconv := jensenMajorant_convexOn hp hlamStar_pos
  have hstrict := jensenMajorant_strictMonoOn hp0 hlamStar_pos
  have hE'_bound : ∀ ω ∈ E',
      ENNReal.ofReal (Real.exp (lamStar * u₀)) ≤ ∫⁻ t : 𝕋, ENNReal.ofReal (G t ω) ∂ν := by
    rintro ω ⟨hδ_lt, _, hint_val, hint_Y, hint_G⟩
    have hmem_Ici : ∀ᵐ t ∂ν, Y t ω ∈ Set.Ici (0 : ℝ) :=
      Eventually.of_forall fun t ↦ Set.mem_Ici.mpr (hY_nn t ω)
    have hjen : jensenMajorant p lamStar y₀ (∫ t : 𝕋, Y t ω ∂ν) ≤ ∫ t : 𝕋, G t ω ∂ν :=
      PaperLib.ConvexOn.map_integral_le_real hconv hmem_Ici hint_Y hint_G
    have hδc_lt : δ / c < (∫ t : 𝕋, |X t ω| ^ p ∂μ) / c :=
      div_lt_div_of_pos_right hδ_lt hc_pos
    rw [hint_val] at hδc_lt
    have hY_int_nn : 0 ≤ ∫ t : 𝕋, Y t ω ∂ν :=
      integral_nonneg fun t ↦ hY_nn t ω
    have hmono_lt := hstrict (Set.mem_Ici.mpr (div_nonneg hδ.le hc_pos.le))
      (Set.mem_Ici.mpr hY_int_nn) hδc_lt
    have hg_δc : jensenMajorant p lamStar y₀ (δ / c) = Real.exp (lamStar * u₀) := by
      simp [jensenMajorant, not_le.mpr hy₀_lt, u₀]
    rw [hg_δc] at hmono_lt
    have hG_nn : ∀ t : 𝕋, 0 ≤ G t ω := fun t ↦
      jensenMajorant_nonneg hy₀_pos (hY_nn t ω)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG_nn) hint_G.1] at hjen
    have hle_toReal : Real.exp (lamStar * u₀) ≤ (∫⁻ t : 𝕋, ENNReal.ofReal (G t ω) ∂ν).toReal :=
      hmono_lt.le.trans hjen
    have hfin_G : ∫⁻ t : 𝕋, ENNReal.ofReal (G t ω) ∂ν ≠ ⊤ := by
      have hfin := hint_G.2
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nn)] at hfin
      exact hfin.ne
    rwa [← ENNReal.ofReal_le_iff_le_toReal hfin_G] at hle_toReal
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ t : 𝕋, ENNReal.ofReal (G t ω) ∂ν
  have hmarkov : ENNReal.ofReal (Real.exp (lamStar * u₀)) * P E' ≤
      ENNReal.ofReal (2 * Real.exp (φ lamStar)) := by
    have hsub : E' ⊆ {ω : Ω | ENNReal.ofReal (Real.exp (lamStar * u₀)) ≤ F ω} :=
      fun ω hω ↦ hE'_bound ω hω
    calc ENNReal.ofReal (Real.exp (lamStar * u₀)) * P E'
        ≤ ENNReal.ofReal (Real.exp (lamStar * u₀)) *
            P {ω : Ω | ENNReal.ofReal (Real.exp (lamStar * u₀)) ≤ F ω} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω : Ω, F ω ∂P :=
          mul_meas_ge_le_lintegral₀ (AEMeasurable.lintegral_prod_left' hG_ofReal_ν) _
      _ ≤ ENNReal.ofReal (2 * Real.exp (φ lamStar)) := htonelli_G
  have hP_le : P.real E ≤ P.real E' :=
    ENNReal.toReal_mono (measure_ne_top P E') hPE_le
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hexp_pos : 0 < Real.exp (lamStar * u₀) := Real.exp_pos _
  have hdiv := (le_div_iff₀' hexp_pos).mpr htoReal
  refine hP_le.trans (hdiv.trans_eq ?_)
  rw [hyoung_eq, neg_sub, Real.exp_sub]
  ring

end Theorem1

/-! ### Theorem 2: General $L_p$ approximation criterion -/

section Theorem2

/-- **Theorem 2 (degenerate `c_N = 0` case)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`): when `c_N = 0` and `0 ≤ α`,
`ApproxInLpMeasure μ X XN p α (δ^{1/p}) P` holds unconditionally for all `δ > 0`.
Established under standard Lean axioms. -/
theorem theorem_2_general_lp_approx_zero {𝕋 Ω : Type*} [MeasurableSpace 𝕋]
    {μ : Measure 𝕋} [SigmaFinite μ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p α δ : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) (hδ : 0 < δ)
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {X XN : 𝕋 → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) (μ.prod P))
    (hXN_meas : AEStronglyMeasurable (Function.uncurry XN) (μ.prod P))
    (hX_sub : ∀ t : 𝕋, MemSubPhi φ (X t) P)
    (hXN_sub : ∀ t : 𝕋, MemSubPhi φ (XN t) P)
    (hcN_int : Integrable (fun t : 𝕋 ↦ (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p) μ)
    (hcN0 : ∫ t : 𝕋, (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p ∂μ = 0) :
    ApproxInLpMeasure μ X XN p α (δ ^ (1 / p)) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdiff_meas : AEStronglyMeasurable
      (Function.uncurry (fun t ω ↦ X t ω - XN t ω)) (μ.prod P) :=
    hX_meas.sub hXN_meas
  have hthm1 := (theorem_1_kozachenko_kamenshchikova_zero hp hφ hdiff_meas
    (fun t ↦ memSubPhi_sub hφ (hX_sub t) (hXN_sub t)) hcN_int hδ hcN0).2
  have hset_eq : {ω : Ω | δ ^ (1 / p) < (∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ) ^ (1 / p)} =
      {ω : Ω | δ < ∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hI_nn : 0 ≤ ∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ :=
      integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) p
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ Real.rpow_lt_rpow hδ.le hlt (one_div_pos.mpr hp0)⟩
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hδ.le _) hlt hp0
    rwa [← Real.rpow_mul hδ.le, ← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one] at hr
  rw [approxInLpMeasure_def, hset_eq, hthm1]
  exact hα

/-- **Theorem 2** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 131–157):
for `X, X_N ⊂ Sub_φ(Ω)` on `(𝕋, μ)` with `c_N = ∫_𝕋 (τ_φ(X(t) - X_N(t)))^p dμ`, if
`ln(2 / α) ≤ φ^*((δ / c_N)^{1/p})` and `c_N (f(c_N^{1/p} p / δ^{1/p}))^p < δ` (or `c_N = 0`), then
`X_N` approximates `X` with reliability `1 - α` and accuracy `δ^{1/p}` in `L_p(𝕋, μ)`.
Established under standard Lean axioms. -/
theorem theorem_2_general_lp_approx {𝕋 Ω : Type*} [MeasurableSpace 𝕋]
    {μ : Measure 𝕋} [SigmaFinite μ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p α δ cN : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ)
    {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {X XN : 𝕋 → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) (μ.prod P))
    (hXN_meas : AEStronglyMeasurable (Function.uncurry XN) (μ.prod P))
    (hX_sub : ∀ t : 𝕋, MemSubPhi φ (X t) P)
    (hXN_sub : ∀ t : 𝕋, MemSubPhi φ (XN t) P)
    (hcN_int : Integrable (fun t : 𝕋 ↦ (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p) μ)
    (hcN_eq : cN = ∫ t : 𝕋, (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p ∂μ)
    (hleg : Real.log (2 / α) ≤ youngFenchel φ ((δ / cN) ^ (1 / p)))
    (hcond : cN * (f (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    ApproxInLpMeasure μ X XN p α (δ ^ (1 / p)) P := by
  have hcN_nn : 0 ≤ cN := by
    rw [hcN_eq]
    exact integral_nonneg fun t ↦ Real.rpow_nonneg (tauPhi_nonneg _ _ _) p
  rcases eq_or_lt_of_le hcN_nn with hcN0 | hcN_pos
  · exact theorem_2_general_lp_approx_zero hp hα.le hδ hφ hX_meas hXN_meas hX_sub hXN_sub
      hcN_int (hcN_eq.symm.trans hcN0.symm)
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hdiff_meas : AEStronglyMeasurable
        (Function.uncurry (fun t ω ↦ X t ω - XN t ω)) (μ.prod P) :=
      hX_meas.sub hXN_meas
    have hdiff_sub : ∀ t : 𝕋, MemSubPhi φ (fun ω ↦ X t ω - XN t ω) P :=
      fun t ↦ memSubPhi_sub hφ (hX_sub t) (hXN_sub t)
    have hthm1 := (theorem_1_kozachenko_kamenshchikova hp hφ hf hdiff_meas hdiff_sub
      hcN_int hcN_eq hcN_pos hδ hcond).2
    have hset_eq : {ω : Ω | δ ^ (1 / p) < (∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ) ^ (1 / p)} =
        {ω : Ω | δ < ∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hI_nn : 0 ≤ ∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ :=
        integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) p
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ Real.rpow_lt_rpow hδ.le hlt (one_div_pos.mpr hp0)⟩
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hδ.le _) hlt hp0
      rwa [← Real.rpow_mul hδ.le, ← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne',
        Real.rpow_one, Real.rpow_one] at hr
    rw [approxInLpMeasure_def, hset_eq]
    refine hthm1.trans ?_
    have hexp_le : Real.exp (-youngFenchel φ ((δ / cN) ^ (1 / p))) ≤
        Real.exp (-Real.log (2 / α)) :=
      Real.exp_le_exp.mpr (neg_le_neg hleg)
    have h2α_pos : 0 < 2 / α := div_pos zero_lt_two hα
    calc 2 * Real.exp (-youngFenchel φ ((δ / cN) ^ (1 / p)))
        ≤ 2 * Real.exp (-Real.log (2 / α)) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
      _ = 2 * (2 / α)⁻¹ := by rw [Real.exp_neg, Real.exp_log h2α_pos]
      _ = α := by field_simp [hα.ne']

/-- **Theorem 2 (inverse Young–Fenchel form, equation `(1)`)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 136–142):
when `0 < u_α` satisfies `φ^*(u_α) = ln(2 / α)`, the bound `c_N ≤ δ / u_α^p` together with
`c_N (f(c_N^{1/p} p / δ^{1/p}))^p < δ` implies `ApproxInLpMeasure μ X XN p α (δ^{1/p}) P`.
Established under standard Lean axioms. -/
theorem theorem_2_general_lp_approx_of_le_div_rpow {𝕋 Ω : Type*} [MeasurableSpace 𝕋]
    {μ : Measure 𝕋} [SigmaFinite μ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p α δ cN uα : ℝ} (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ)
    (huα : 0 < uα)
    {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {X XN : 𝕋 → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X) (μ.prod P))
    (hXN_meas : AEStronglyMeasurable (Function.uncurry XN) (μ.prod P))
    (hX_sub : ∀ t : 𝕋, MemSubPhi φ (X t) P)
    (hXN_sub : ∀ t : 𝕋, MemSubPhi φ (XN t) P)
    (hcN_int : Integrable (fun t : 𝕋 ↦ (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p) μ)
    (hcN_eq : cN = ∫ t : 𝕋, (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p ∂μ)
    (huα_eq : youngFenchel φ uα = Real.log (2 / α))
    (hcN_le : cN ≤ δ / uα ^ p)
    (hcond : cN * (f (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    ApproxInLpMeasure μ X XN p α (δ ^ (1 / p)) P := by
  have hcN_nn : 0 ≤ cN := by
    rw [hcN_eq]
    exact integral_nonneg fun t ↦ Real.rpow_nonneg (tauPhi_nonneg _ _ _) p
  rcases eq_or_lt_of_le hcN_nn with hcN0 | hcN_pos
  · exact theorem_2_general_lp_approx_zero hp hα.le hδ hφ hX_meas hXN_meas hX_sub hXN_sub
      hcN_int (hcN_eq.symm.trans hcN0.symm)
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have huα_pow_pos : 0 < uα ^ p := Real.rpow_pos_of_pos huα p
    have huα_le : uα ≤ (δ / cN) ^ (1 / p) := by
      have h1 : uα ^ p ≤ δ / cN := by
        rw [le_div_iff₀ hcN_pos]
        have h2 := (le_div_iff₀ huα_pow_pos).mp hcN_le
        linarith
      have h2 := Real.rpow_le_rpow huα_pow_pos.le h1 (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul huα.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
    have hleg : Real.log (2 / α) ≤ youngFenchel φ ((δ / cN) ^ (1 / p)) := by
      rw [← huα_eq]
      exact youngFenchel_mono_nonneg hφ huα.le huα_le
    exact theorem_2_general_lp_approx hp hα hδ hφ hf hX_meas hXN_meas hX_sub hXN_sub
      hcN_int hcN_eq hleg hcond

/-- **Theorem 2 on `[0, T]`**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 131–144):
specialization of Theorem 2 to `L_p(0, T)` (`ApproxInLp T X XN p α (δ^{1/p}) P`) for `0 < T`.
Established under standard Lean axioms. -/
theorem theorem_2_general_lp_approx_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T p α δ cN : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ)
    {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {X XN : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hXN_meas : AEStronglyMeasurable (Function.uncurry XN)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi φ (X t) P)
    (hXN_sub : ∀ t : ℝ, MemSubPhi φ (XN t) P)
    (hcN_int : Integrable (fun t : ℝ ↦ (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T, (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p)
    (hleg : Real.log (2 / α) ≤ youngFenchel φ ((δ / cN) ^ (1 / p)))
    (hcond : cN * (f (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    ApproxInLp T X XN p α (δ ^ (1 / p)) P := by
  have hcN_eq' : cN = ∫ t : ℝ, (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p ∂
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le]
  have hres := theorem_2_general_lp_approx hp hα hδ hφ hf hX_meas hXN_meas hX_sub hXN_sub
    hcN_int hcN_eq' hleg hcond
  rw [approxInLpMeasure_def] at hres
  rw [approxInLp_def]
  simpa only [intervalIntegral.integral_of_le hT.le] using hres

end Theorem2

end Papers.arxiv_2505_02302
