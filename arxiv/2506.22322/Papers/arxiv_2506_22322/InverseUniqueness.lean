module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lung-Hui Chen, "Recovering the Topology in
   One Point Interaction Problem on Extended Non-Local Star Graphs", arXiv:2506.22322 (v1),
   https://arxiv.org/abs/2506.22322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22322.AngleUniqueness

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Inverse Spectral Uniqueness for Non-Local Potentials (Theorem 3.4)

This module formalizes the analytic residue extraction and potential-uniqueness results of
Theorem 3.4 (source label `T3.3`, `Top_Star.tex:252-310`), both off the Dirichlet poles in `ℂ` and
along the real spectral line `ℝ \setminus \bigcup_i \{\pm n\pi / l_i\}` (`Top_Star.tex:288`):
1. Taking residues of `\Phi_{aligned}^1(z) - \Phi_{aligned}^2(z)` at `z = (n + 1)\pi / l_j` under
   `PairwiseIncommensurable T.edgeLen` yields the quadratic Fourier-coefficient system
   Eq. (3.14) (`residue_relation_of_charFuncAligned_eq` and
   `residue_relation_of_charFuncAligned_eq_on_real`).
2. Unconditional uniqueness of imaginary parts `\mathrm{Im}(q_j^1) = \mathrm{Im}(q_j^2)` a.e.
   on `(0, l_j]` (`im_potential_ae_eq_of_charFuncAligned_eq` and
   `im_potential_ae_eq_of_charFuncAligned_eq_on_real`).
3. Full potential uniqueness `q_j^1 = q_j^2` a.e. on `(0, l_j]` under the sharp non-resonance
   condition (`potential_ae_eq_of_charFuncAligned_eq` and
   `potential_ae_eq_of_charFuncAligned_eq_on_real`) or under the `L²`-smallness bound
   `∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)`
   (`potential_ae_eq_of_charFuncAligned_eq_of_L2_small` and
   `potential_ae_eq_of_charFuncAligned_eq_on_real_of_L2_small`).
4. Two-configuration Theorem 3.4 corollaries (`Top_Star.tex:218, 252-255`) comparing two star
   graphs `T₁, T₂` with equal radial and extended outer edge lengths (`*_two`).
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate
open Filter Topology MeasureTheory Set

/-! ### Residue Extraction Helpers -/

private lemma complex_cos_nat_mul_pi'' (n : ℕ) :
    Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  norm_cast

private lemma tendsto_sin_mul_div_sub_sq {L : ℝ} (hL : 0 < L) (n : ℕ) :
    let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / L
    Tendsto (fun z : ℂ ↦ Complex.sin (z * L) / (z ^ 2 - z₀ ^ 2))
      (𝓝[≠] z₀)
      (𝓝 ((-1 : ℂ) ^ (n + 1) * (L : ℂ) ^ 2 / (2 * ((n + 1 : ℕ) : ℂ) * Real.pi))) := by
  intro z₀
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hz₀_ne : z₀ ≠ 0 := by
    simp only [z₀]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    positivity
  have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.sin (z * L))
      (Complex.cos (z₀ * L) * L) z₀ := by
    have hmul : HasDerivAt (fun z : ℂ ↦ z * (L : ℂ)) (L : ℂ) z₀ := by
      simpa using (hasDerivAt_id z₀).mul_const (L : ℂ)
    simpa [Function.comp_def] using (Complex.hasDerivAt_sin (z₀ * L)).comp z₀ hmul
  have hslope : Tendsto (fun z : ℂ ↦ (Complex.sin (z * L) - Complex.sin (z₀ * L)) / (z - z₀))
      (𝓝[≠] z₀) (𝓝 (Complex.cos (z₀ * L) * L)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun z ↦ ?_
    simp [slope, div_eq_inv_mul]
  have hz₀L : z₀ * (L : ℂ) = ((n + 1 : ℕ) : ℂ) * Real.pi := by
    simp only [z₀]; field_simp [hL_ne]
  have hsin_z₀L : Complex.sin (z₀ * L) = 0 := by
    rw [hz₀L, Complex.sin_nat_mul_pi]
  have hcos_z₀L : Complex.cos (z₀ * L) = (-1 : ℂ) ^ (n + 1) := by
    rw [hz₀L, complex_cos_nat_mul_pi'']
  simp only [hsin_z₀L, sub_zero, hcos_z₀L] at hslope
  have hden : Tendsto (fun z : ℂ ↦ (z + z₀)⁻¹) (𝓝[≠] z₀) (𝓝 ((z₀ + z₀)⁻¹)) := by
    refine Tendsto.inv₀ ?_ (by simpa [two_mul] using mul_ne_zero two_ne_zero hz₀_ne)
    exact (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).add tendsto_const_nhds
  have hprod := hslope.mul hden
  have hlim_eq : (-1 : ℂ) ^ (n + 1) * (L : ℂ) * (z₀ + z₀)⁻¹ =
      (-1 : ℂ) ^ (n + 1) * (L : ℂ) ^ 2 / (2 * ((n + 1 : ℕ) : ℂ) * Real.pi) := by
    simp only [z₀]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hL_ne, hn1, hpi]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  have hsq : z ^ 2 - z₀ ^ 2 = (z - z₀) * (z + z₀) := by ring
  rw [hsq, div_mul_eq_div_div, div_eq_mul_inv (Complex.sin (z * L) / (z - z₀)) (z + z₀)]

private lemma pole_ne_of_incommensurable {m : ℕ} (T : StarGraphConfig m)
    (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) (n : ℕ)
    (i : Fin m) (k : ℕ) (hik : (i, k) ≠ (j, n)) :
    (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2 ≠
      (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2 := by
  let r₀ : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / T.edgeLen j
  let r₁ : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / T.edgeLen i
  have hr₀ : 0 < r₀ := by
    have := T.edgeLen_pos j; have := Real.pi_pos; positivity
  have hr₁ : 0 < r₁ := by
    have := T.edgeLen_pos i; have := Real.pi_pos; positivity
  have hc₀ : (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) = (r₀ : ℂ) := by
    simp only [r₀]; push_cast; rfl
  have hc₁ : (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) = (r₁ : ℂ) := by
    simp only [r₁]; push_cast; rfl
  rw [hc₀, hc₁]; intro heq
  have hsq : r₀ ^ 2 = r₁ ^ 2 := by exact_mod_cast heq
  have hreq : r₀ = r₁ := by nlinarith
  have hli : T.edgeLen i ≠ 0 := (T.edgeLen_pos i).ne'
  have hlj : T.edgeLen j ≠ 0 := (T.edgeLen_pos j).ne'
  have hcross : ((n + 1 : ℕ) : ℝ) * T.edgeLen i = ((k + 1 : ℕ) : ℝ) * T.edgeLen j := by
    have h1 := (div_eq_div_iff hlj hli).mp hreq
    exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith :
      (((n + 1 : ℕ) : ℝ) * T.edgeLen i) * Real.pi = (((k + 1 : ℕ) : ℝ) * T.edgeLen j) * Real.pi)
  by_cases hij : i = j
  · subst hij
    have hnk_real : ((n + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := mul_right_cancel₀ hli hcross
    have hnk : k = n := by
      have : n + 1 = k + 1 := by exact_mod_cast hnk_real
      omega
    exact hik (Prod.ext rfl hnk)
  · have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hrat : T.edgeLen i / T.edgeLen j = (((k + 1 : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) : ℚ) := by
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_div_iff hlj hn1]; linarith
    exact hinc i j hij ⟨((k + 1 : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ), hrat.symm⟩

private lemma eventually_avoid_poles_nhdsWithin {m : ℕ} (T : StarGraphConfig m)
    (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) (n : ℕ) :
    let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
    ∀ᶠ z in 𝓝[≠] z₀, ∀ (i : Fin m) (k : ℕ),
      z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2 := by
  intro z₀; rw [eventually_all]; intro i
  let r₀ : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / T.edgeLen j
  have hr₀ : 0 < r₀ := by
    have := T.edgeLen_pos j; have := Real.pi_pos; positivity
  have hz₀_eq : z₀ = (r₀ : ℂ) := by simp only [z₀, r₀]; push_cast; rfl
  let K : ℕ := Nat.ceil ((r₀ + 2) * T.edgeLen i / Real.pi)
  have hball : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ (min (r₀ / 2) 1) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (by positivity))
  have hfin : ∀ᶠ z in 𝓝[≠] z₀, ∀ k ∈ Finset.range K,
      z ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) := by
    rw [eventually_all_finset]; intro k _
    by_cases hik : (i, k) = (j, n)
    · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩; exact eventually_mem_nhdsWithin
    · have hne : z₀ ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) := fun h ↦
        pole_ne_of_incommensurable T hinc j n i k hik (congrArg (· ^ 2) h)
      exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)
  filter_upwards [hball, hfin] with z hz_ball hz_fin k
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  rw [ne_eq, sq_eq_sq_iff_eq_or_eq_neg]
  rintro (hpos | hneg)
  · by_cases hk : k < K
    · exact hz_fin k (Finset.mem_range.mpr hk) hpos
    · push Not at hk
      let rk : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / T.edgeLen i
      have hp_eq : (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) = (rk : ℂ) := by
        simp only [rk]; push_cast; rfl
      have hK_le : (K : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ k + 1)
      have hrk_ge : r₀ + 2 ≤ rk :=
        (le_div_iff₀ (T.edgeLen_pos i)).mpr
          ((div_le_iff₀ Real.pi_pos).mp ((Nat.le_ceil _).trans hK_le))
      have hdist_ge : 2 ≤ ‖(rk : ℂ) - (r₀ : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]; linarith
      have hdist_lt : ‖z - z₀‖ < 1 := lt_of_lt_of_le hz_ball (min_le_right _ _)
      rw [hpos, hp_eq, hz₀_eq] at hdist_lt; linarith
  · have hre_lt : |(z - z₀).re| < r₀ / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) (lt_of_lt_of_le hz_ball (min_le_left _ _))
    have hz_re_pos : 0 < z.re := by
      have hsub : (z - z₀).re = z.re - r₀ := by simp [hz₀_eq]
      rw [hsub] at hre_lt; linarith [(abs_lt.mp hre_lt).1]
    have hneg_lt : (-(((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i)).re < 0 := by
      simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re, Complex.natCast_re,
        Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, neg_lt_zero]
      have := T.edgeLen_pos i; have := Real.pi_pos; positivity
    rw [hneg] at hz_re_pos; linarith

private lemma exists_denom_lower_bound {L : ℝ} (hL : 0 < L) (z₀ : ℂ) (P : ℕ → Bool)
    (hP : ∀ k : ℕ, P k = true → z₀ ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :
    ∃ c > 0, ∀ᶠ z in 𝓝 z₀, ∀ k : ℕ, P k = true →
      c * ((k + 1 : ℝ) ^ 2) ≤ ‖z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ := by
  let α : ℝ := Real.pi / L
  have hα : 0 < α := div_pos Real.pi_pos hL
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let K : ℕ := Nat.ceil (2 * R / α)
  let ck : ℕ → ℝ := fun k ↦ if P k then
    (‖z₀ ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ / 2) / ((k + 1 : ℝ) ^ 2) else 1
  have hck_pos : ∀ k : ℕ, 0 < ck k := by
    intro k; dsimp only [ck]; split_ifs with hk
    · have hnorm : 0 < ‖z₀ ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hP k hk))
      positivity
    · exact zero_lt_one
  have hex_cS : ∃ cS > 0, ∀ k ∈ Finset.range K, cS ≤ ck k := by
    induction (Finset.range K) using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s _ ih =>
      rcases ih with ⟨cS, hcS, hle⟩
      refine ⟨min (ck a) cS, lt_min (hck_pos a) hcS, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle k hks)
  rcases hex_cS with ⟨cS, hcS, hle_cS⟩
  refine ⟨min ((1 / 2) * α ^ 2) cS, lt_min (by positivity) hcS, ?_⟩
  have hball : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 := Metric.ball_mem_nhds z₀ zero_lt_one
  have hfin : ∀ᶠ z in 𝓝 z₀, ∀ k ∈ Finset.range K,
      P k = true → ck k * ((k + 1 : ℝ) ^ 2) ≤ ‖z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ := by
    rw [eventually_all_finset]; intro k _
    by_cases hk : P k = true
    · have hnorm : 0 < ‖z₀ ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hP k hk))
      have hcont : ContinuousAt
          (fun z : ℂ ↦ ‖z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖) z₀ := by fun_prop
      have hev := (continuousAt_const (y := ‖z₀ ^ 2 -
        (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ / 2)).eventually_lt hcont (half_lt_self hnorm)
      filter_upwards [hev] with z hz _
      have hck_eq : ck k * ((k + 1 : ℝ) ^ 2) =
          ‖z₀ ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ / 2 := by
        simp only [ck, hk, ite_true]; exact div_mul_cancel₀ _ (by positivity)
      rw [hck_eq]; exact hz.le
    · exact Eventually.of_forall fun _ h ↦ False.elim (hk h)
  filter_upwards [hball, hfin] with z hz_ball hz_fin k hk
  by_cases hkK : k < K
  · exact (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (hle_cS k (Finset.mem_range.mpr hkK))) (sq_nonneg _)).trans
      (hz_fin k (Finset.mem_range.mpr hkK) hk)
  · push Not at hkK
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have hzsq_norm : ‖z ^ 2‖ ≤ R ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_le_insert' z z₀]) 2
    have hK_le : (K : ℝ) ≤ (k + 1 : ℝ) := by
      have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK
      linarith
    have h2R : 2 * R ≤ α * (k + 1 : ℝ) := by
      linarith [(div_le_iff₀ hα).mp ((Nat.le_ceil _).trans hK_le)]
    have hRsq : R ^ 2 ≤ (1 / 2) * (α * (k + 1 : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (α * (k + 1 : ℝ) - 2 * R)]
    have hp_cast : (((k + 1 : ℕ) : ℂ) * Real.pi / L) = ((α * (k + 1 : ℝ) : ℝ) : ℂ) := by
      simp only [α]; push_cast; ring
    have hp_norm : ‖(((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ = (α * (k + 1 : ℝ)) ^ 2 := by
      rw [hp_cast, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hrev : ‖(((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ - ‖z ^ 2‖ ≤
        ‖z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    calc
      min ((1 / 2) * α ^ 2) cS * ((k + 1 : ℝ) ^ 2)
        ≤ ((1 / 2) * α ^ 2) * ((k + 1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = (α * (k + 1 : ℝ)) ^ 2 - (1 / 2) * (α * (k + 1 : ℝ)) ^ 2 := by ring
      _ ≤ ‖(((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ - ‖z ^ 2‖ := by linarith
      _ ≤ ‖z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2‖ := hrev

private lemma summable_div_sub_sq {L : ℝ} (hL : 0 < L) (z : ℂ)
    (hz : ∀ k : ℕ, z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)
    (num : ℕ → ℂ) (B : ℕ → ℝ) (hB_sum : Summable B)
    (hB_bound : ∀ (c : ℝ), 0 < c → ∃ C > 0, ∀ k : ℕ, ‖num k‖ / (c * ((k + 1 : ℝ) ^ 2)) ≤ C * B k) :
    Summable (fun k : ℕ ↦ num k / (z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)) := by
  obtain ⟨c, hc, hev⟩ := exists_denom_lower_bound hL z (fun _ ↦ true) (fun k _ ↦ hz k)
  obtain ⟨C, _, hCB⟩ := hB_bound c hc
  refine Summable.of_norm_bounded (hB_sum.mul_left C) fun k ↦ ?_
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (hev.self_of_nhds k rfl)).trans (hCB k)

private lemma tendsto_tsum_div_sub_sq {L : ℝ} (hL : 0 < L) (z₀ : ℂ) (P : ℕ → Bool)
    (hP : ∀ k : ℕ, P k = true → z₀ ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)
    (num : ℕ → ℂ) (B : ℕ → ℝ) (hB_sum : Summable B)
    (hB_bound : ∀ (c : ℝ), 0 < c → ∃ C > 0, ∀ k : ℕ, ‖num k‖ / (c * ((k + 1 : ℝ) ^ 2)) ≤ C * B k) :
    Tendsto
      (fun z : ℂ ↦
        ∑' k : ℕ, if P k then num k / (z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) else 0)
      (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ,
        if P k then num k / (z₀ ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) else 0)) := by
  obtain ⟨c, hc, hev⟩ := exists_denom_lower_bound hL z₀ P hP
  obtain ⟨C, _, hCB⟩ := hB_bound c hc
  refine tendsto_tsum_of_dominated_convergence (hB_sum.mul_left C) ?_ ?_
  · intro k; cases hk : P k
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [↓reduceIte]
      have hden0 : z₀ ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2 ≠ 0 :=
        sub_ne_zero.mpr (hP k hk)
      have hcont : ContinuousAt
          (fun z : ℂ ↦ num k / (z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)) z₀ := by
        fun_prop (disch := exact hden0)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds hev] with z hz k
    cases hk : P k
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
      have : 0 ≤ ‖num k‖ / (c * ((k + 1 : ℝ) ^ 2)) := by positivity
      linarith [hCB k]
    · simp only [↓reduceIte, norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hz k hk)).trans (hCB k)

private noncomputable def charTerm1 {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (i : Fin m) (z : ℂ) (k : ℕ) : ℂ :=
  let qik := fourierSineCoeff (T.edgeLen i) (Q.pot i) (k + 1)
  (qik * conj qik) / (z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2)

private noncomputable def charTerm2 {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (i : Fin m) (z : ℂ) (k : ℕ) : ℂ :=
  let qik := fourierSineCoeff (T.edgeLen i) (Q.pot i) (k + 1)
  ((-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) * qik /
    (z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2)

private noncomputable def charTerm3 {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (i : Fin m) (z : ℂ) (k : ℕ) : ℂ :=
  let qik := fourierSineCoeff (T.edgeLen i) (Q.pot i) (k + 1)
  (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) * qik /
    (z ^ 2 - (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2)

private lemma bound1_aux {L : ℝ} (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ‖fourierSineCoeff L f (k + 1) * conj (fourierSineCoeff L f (k + 1))‖ /
        (c * ((k + 1 : ℝ) ^ 2)) ≤
      (1 / c) * ‖fourierSineCoeff L f (k + 1)‖ ^ 2 := by
  rw [norm_mul, Complex.norm_conj, ← sq]
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  calc
    ‖fourierSineCoeff L f (k + 1)‖ ^ 2 / (c * ((k + 1 : ℝ) ^ 2))
      ≤ ‖fourierSineCoeff L f (k + 1)‖ ^ 2 / c :=
        div_le_div_of_nonneg_left (sq_nonneg _) hc (by nlinarith)
    _ = (1 / c) * ‖fourierSineCoeff L f (k + 1)‖ ^ 2 := by ring

private lemma bound_linear_aux {L : ℝ} (hL : 0 < L) (s : ℕ → ℂ) (hs : ∀ k, ‖s k‖ = 1)
    (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ‖(s k * ((k + 1 : ℕ) : ℂ) * Real.pi / L) * fourierSineCoeff L f (k + 1)‖ /
        (c * ((k + 1 : ℝ) ^ 2)) ≤
      (Real.pi / (L * c)) * (‖fourierSineCoeff L f (k + 1)‖ / (k + 1 : ℝ)) := by
  rw [norm_mul, norm_div, norm_mul, norm_mul, hs k, one_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  push_cast
  exact (by field_simp [hL.ne', hc.ne', hk1.ne'] :
    ((((k : ℝ) + 1) * Real.pi / L) * ‖fourierSineCoeff L f (k + 1)‖) /
      (c * (((k : ℝ) + 1) ^ 2)) =
    (Real.pi / (L * c)) * (‖fourierSineCoeff L f (k + 1)‖ / ((k : ℝ) + 1))).le

private lemma summable_charTerms_of_avoid {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (i : Fin m) (z : ℂ)
    (hz : ∀ k : ℕ, z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) :
    Summable (charTerm1 T Q i z) ∧
      Summable (charTerm2 T Q i z) ∧
      Summable (charTerm3 T Q i z) := by
  have hli := T.edgeLen_pos i
  refine ⟨summable_div_sub_sq hli z hz _ _ (summable_norm_sq_fourierSineCoeff hli (Q.memLp_pot i))
      fun c hc ↦ ⟨1 / c, by positivity, bound1_aux (Q.pot i) hc⟩,
    summable_div_sub_sq hli z hz _ _ (summable_norm_fourierSineCoeff_div hli (Q.memLp_pot i))
      fun c hc ↦ ⟨Real.pi / (T.edgeLen i * c), by positivity,
        bound_linear_aux hli (fun k ↦ (-1 : ℂ) ^ (k + 1)) (fun _ ↦ by simp) (Q.pot i) hc⟩,
    summable_div_sub_sq hli z hz _ _ (summable_norm_fourierSineCoeff_div hli (Q.memLp_pot i))
      fun c hc ↦ ⟨Real.pi / (T.edgeLen i * c), by positivity, fun k ↦ ?_⟩⟩
  simpa using bound_linear_aux hli (fun _ ↦ (1 : ℂ)) (fun _ ↦ norm_one) (Q.pot i) hc k

private lemma tendsto_tsum_charTerms_filtered {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (i : Fin m) (z₀ : ℂ) (P : ℕ → Bool)
    (hP : ∀ k : ℕ, P k = true → z₀ ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) :
    Tendsto (fun z : ℂ ↦ ∑' k : ℕ, if P k then charTerm1 T Q i z k else 0)
        (𝓝[≠] z₀) (𝓝 (∑' k : ℕ, if P k then charTerm1 T Q i z₀ k else 0)) ∧
      Tendsto (fun z : ℂ ↦ ∑' k : ℕ, if P k then charTerm2 T Q i z k else 0)
        (𝓝[≠] z₀) (𝓝 (∑' k : ℕ, if P k then charTerm2 T Q i z₀ k else 0)) ∧
      Tendsto (fun z : ℂ ↦ ∑' k : ℕ, if P k then charTerm3 T Q i z k else 0)
        (𝓝[≠] z₀) (𝓝 (∑' k : ℕ, if P k then charTerm3 T Q i z₀ k else 0)) := by
  have hli := T.edgeLen_pos i
  refine ⟨tendsto_tsum_div_sub_sq hli z₀ P hP _ _
      (summable_norm_sq_fourierSineCoeff hli (Q.memLp_pot i))
      fun c hc ↦ ⟨1 / c, by positivity, bound1_aux (Q.pot i) hc⟩,
    tendsto_tsum_div_sub_sq hli z₀ P hP _ _
      (summable_norm_fourierSineCoeff_div hli (Q.memLp_pot i))
      fun c hc ↦ ⟨Real.pi / (T.edgeLen i * c), by positivity,
        bound_linear_aux hli (fun k ↦ (-1 : ℂ) ^ (k + 1)) (fun _ ↦ by simp) (Q.pot i) hc⟩,
    tendsto_tsum_div_sub_sq hli z₀ P hP _ _
      (summable_norm_fourierSineCoeff_div hli (Q.memLp_pot i))
      fun c hc ↦ ⟨Real.pi / (T.edgeLen i * c), by positivity, fun k ↦ ?_⟩⟩
  simpa using bound_linear_aux hli (fun _ ↦ (1 : ℂ)) (fun _ ↦ norm_one) (Q.pot i) hc k

private lemma tendsto_tsum_ite_eq_of_bne {z₀ : ℂ} {n : ℕ} {g : ℂ → ℕ → ℂ}
    (h : Tendsto (fun z : ℂ ↦ ∑' k : ℕ, if decide (k ≠ n) then g z k else 0) (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ, if decide (k ≠ n) then g z₀ k else 0))) :
    Tendsto (fun z : ℂ ↦ ∑' k : ℕ, if k = n then 0 else g z k) (𝓝[≠] z₀)
      (𝓝 (∑' k : ℕ, if k = n then 0 else g z₀ k)) := by
  have hswap : ∀ z : ℂ, (∑' k : ℕ, if decide (k ≠ n) then g z k else 0) =
      ∑' k : ℕ, if k = n then 0 else g z k := fun z ↦
    tsum_congr fun k ↦ by by_cases hk : k = n <;> simp [hk]
  simpa only [hswap] using h

private lemma tendsto_integral_sin_sub_conj {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (z₀ : ℂ) :
    Tendsto (fun z : ℂ ↦ ∫ x in (0 : ℝ)..L, Complex.sin (z * ((L : ℂ) - (x : ℂ))) * conj (f x))
      (𝓝[≠] z₀)
      (𝓝 (∫ x in (0 : ℝ)..L, Complex.sin (z₀ * ((L : ℂ) - (x : ℂ))) * conj (f x))) := by
  let g : ℂ × ℝ → ℂ := fun p ↦ Complex.sin (p.1 * ((L : ℂ) - (p.2 : ℂ)))
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (by fun_prop : Continuous g).continuousOn
  let M' : ℝ := max M 0
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ M' * ‖f x‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun z ↦ ?_
    rw [uIoc_of_le hL.le]
    have hcont : Continuous (fun x : ℝ ↦ Complex.sin (z * ((L : ℂ) - (x : ℂ)))) := by fun_prop
    exact hcont.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one)] with z hz
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le hL.le] at hx
    have hmem : (z, x) ∈ Metric.closedBall z₀ 1 ×ˢ Icc (0 : ℝ) L :=
      ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hx⟩
    have hsin : ‖Complex.sin (z * ((L : ℂ) - (x : ℂ)))‖ ≤ M' :=
      (hM (z, x) hmem).trans (le_max_left M 0)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hsin (norm_nonneg _)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact (hf.integrable one_le_two).norm.const_mul M'
  · refine Eventually.of_forall fun x _ ↦ ?_
    have hcont : Continuous (fun z : ℂ ↦ Complex.sin (z * ((L : ℂ) - (x : ℂ))) * conj (f x)) := by
      fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma integral_sin_at_pole_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    (∫ x in (0 : ℝ)..L,
      Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - (x : ℂ))) * conj (f x)) =
      ((L : ℂ) / 2) * conj (fourierSineCoeff L f (n + 1)) := by
  rw [fourierSineCoeff_def, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
  have hint_g : IntervalIntegrable
      (fun x : ℝ ↦ f x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - (x : ℂ))))
      volume 0 L :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
      (hf.integrable one_le_two)).mul_continuousOn
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - (x : ℂ)))).continuousOn
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_g
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  have harg : ∀ x : ℝ,
      (((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - (x : ℂ)) =
        (((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x) : ℝ) : ℂ) := by
    intro x; push_cast; ring
  have hcongr : ∫ x in (0 : ℝ)..L,
      conj (f x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - (x : ℂ)))) =
      ∫ x in (0 : ℝ)..L,
        Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * ((L : ℂ) - (x : ℂ))) * conj (f x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [map_mul, harg x, ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.ofReal_sin, mul_comm]
  rw [hcongr]
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp [hL_ne]

private noncomputable def edgePotBracket {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (i : Fin m) (z : ℂ) : ℂ :=
  (∫ x in (0 : ℝ)..T.edgeLen i,
      Complex.sin (z * ((T.edgeLen i : ℂ) - (x : ℂ))) * conj (Q.pot i x)) +
    Complex.sin (z * T.edgeLen i) *
      ((∑' k : ℕ, charTerm1 T Q i z k) +
       (∑' k : ℕ, charTerm2 T Q i z k) +
       (∑' k : ℕ, charTerm3 T Q i z k))

private lemma finset_three_sum_sub {ι : Type*} (s : Finset ι)
    (A₁ A₂ B C S₁₁ S₁₂ S₂₁ S₂₂ S₃₁ S₃₂ sp P : ι → ℂ) :
    ((∑ i ∈ s, (A₁ i + sp i * S₁₁ i) * P i) +
      (∑ i ∈ s, (B i + sp i * S₂₁ i) * P i) +
      (∑ i ∈ s, (C i + sp i * S₃₁ i) * P i)) -
    ((∑ i ∈ s, (A₂ i + sp i * S₁₂ i) * P i) +
      (∑ i ∈ s, (B i + sp i * S₂₂ i) * P i) +
      (∑ i ∈ s, (C i + sp i * S₃₂ i) * P i)) =
    ∑ i ∈ s,
      ((A₁ i + sp i * (S₁₁ i + S₂₁ i + S₃₁ i)) -
        (A₂ i + sp i * (S₁₂ i + S₂₂ i + S₃₂ i))) * P i := by
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma charFuncAligned_sub_eq {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (z : ℂ) :
    charFuncAligned T Q₁ z - charFuncAligned T Q₂ z =
      ∑ i : Fin m, (edgePotBracket T Q₁ i z - edgePotBracket T Q₂ i z) * otherSinProd T i z :=
  finset_three_sum_sub Finset.univ _ _ _ _ _ _ _ _ _ _ _ _

private lemma tendsto_edgePotBracket_of_ne {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (hinc : PairwiseIncommensurable T.edgeLen) {i j : Fin m} (hij : i ≠ j) (n : ℕ) :
    let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
    Tendsto (fun z : ℂ ↦ edgePotBracket T Q i z * otherSinProd T i z) (𝓝[≠] z₀) (𝓝 0) := by
  intro z₀
  have hP : ∀ k : ℕ, (fun _ ↦ true) k = true →
      z₀ ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2 :=
    fun k _ ↦ pole_ne_of_incommensurable T hinc j n i k (fun h ↦ hij (Prod.mk.inj h).1)
  obtain ⟨ht1, ht2, ht3⟩ := tendsto_tsum_charTerms_filtered T Q i z₀ (fun _ ↦ true) hP
  simp only [↓reduceIte] at ht1 ht2 ht3
  have hint := tendsto_integral_sin_sub_conj (T.edgeLen_pos i) (Q.memLp_pot i) z₀
  have hsin_cont : Continuous fun z : ℂ ↦ Complex.sin (z * T.edgeLen i) := by fun_prop
  have hsin : Tendsto (fun z : ℂ ↦ Complex.sin (z * T.edgeLen i))
      (𝓝[≠] z₀) (𝓝 (Complex.sin (z₀ * T.edgeLen i))) :=
    hsin_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbrack : Tendsto (edgePotBracket T Q i) (𝓝[≠] z₀) (𝓝 (edgePotBracket T Q i z₀)) :=
    hint.add (hsin.mul ((ht1.add ht2).add ht3))
  have hprod_cont : Continuous (fun z : ℂ ↦ otherSinProd T i z) := by
    simp only [otherSinProd_def]; fun_prop
  have hprod : Tendsto (fun z : ℂ ↦ otherSinProd T i z) (𝓝[≠] z₀) (𝓝 0) := by
    have h0 : otherSinProd T i z₀ = 0 := otherSinProd_eq_zero_of_ne_at_pole T hij (n + 1 : ℕ)
    rw [← h0]; exact (hprod_cont.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using hbrack.mul hprod

private lemma tendsto_sin_mul_const_div_sub_sq {L : ℝ} (hL : 0 < L) (n : ℕ) (c lim : ℂ)
    (hlim : c * ((-1 : ℂ) ^ (n + 1) * (L : ℂ) ^ 2 / (2 * ((n + 1 : ℕ) : ℂ) * Real.pi)) = lim) :
    let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / L
    Tendsto (fun z : ℂ ↦ Complex.sin (z * L) * (c / (z ^ 2 - z₀ ^ 2))) (𝓝[≠] z₀) (𝓝 lim) := by
  intro z₀
  have hres := tendsto_sin_mul_div_sub_sq hL n
  dsimp only at hres
  have h1 := (tendsto_const_nhds (x := c)).mul hres
  rw [hlim] at h1
  refine h1.congr fun z ↦ ?_
  dsimp only [z₀]; ring

private noncomputable def bracketLimit {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (j : Fin m) (n : ℕ) : ℂ :=
  let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
  ((T.edgeLen j : ℂ) / 2) *
    (conj qjn +
      (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
        ((‖qjn‖ ^ 2 : ℝ) : ℂ) +
      (1 + (-1 : ℂ) ^ (n + 1)) * qjn)

private lemma tendsto_edgePotBracket_self {m : ℕ} (T : StarGraphConfig m) (Q : EdgePotentials T)
    (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) (n : ℕ) :
    Tendsto (edgePotBracket T Q j) (𝓝[≠] (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j))
      (𝓝 (bracketLimit T Q j n)) := by
  let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
  let qjn := fourierSineCoeff (T.edgeLen j) (Q.pot j) (n + 1)
  change Tendsto (edgePotBracket T Q j) (𝓝[≠] z₀) (𝓝 (bracketLimit T Q j n))
  have hlj_pos : 0 < T.edgeLen j := T.edgeLen_pos j
  have hlj : (T.edgeLen j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlj_pos.ne'
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hP : ∀ k : ℕ, decide (k ≠ n) = true →
      z₀ ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) ^ 2 := by
    intro k hk
    have hkn : k ≠ n := of_decide_eq_true hk
    exact pole_ne_of_incommensurable T hinc j n j k (fun h ↦ hkn (Prod.mk.inj h).2)
  obtain ⟨ht1, ht2, ht3⟩ := tendsto_tsum_charTerms_filtered T Q j z₀ (fun k ↦ decide (k ≠ n)) hP
  have hsin_cont : Continuous fun z : ℂ ↦ Complex.sin (z * T.edgeLen j) := by fun_prop
  have hsin_zero : Tendsto (fun z : ℂ ↦ Complex.sin (z * T.edgeLen j)) (𝓝[≠] z₀) (𝓝 0) := by
    have h0 : Complex.sin (z₀ * T.edgeLen j) = 0 := sin_mul_edgeLen_eq_zero_at_pole T j (n + 1 : ℕ)
    rw [← h0]; exact hsin_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htail (g : ℂ → ℕ → ℂ)
      (hg : Tendsto (fun z ↦ ∑' k, if decide (k ≠ n) then g z k else 0) (𝓝[≠] z₀)
        (𝓝 (∑' k, if decide (k ≠ n) then g z₀ k else 0))) :
      Tendsto (fun z ↦ Complex.sin (z * T.edgeLen j) * ∑' k, if k = n then 0 else g z k)
        (𝓝[≠] z₀) (𝓝 0) := by
    simpa using hsin_zero.mul (tendsto_tsum_ite_eq_of_bne hg)
  have hlead1 : Tendsto (fun z : ℂ ↦ Complex.sin (z * T.edgeLen j) * charTerm1 T Q j z n)
      (𝓝[≠] z₀)
      (𝓝 (((T.edgeLen j : ℂ) / 2) *
        ((-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖qjn‖ ^ 2 : ℝ) : ℂ)))) := by
    refine tendsto_sin_mul_const_div_sub_sq hlj_pos n (qjn * conj qjn) _ ?_
    have hsq : qjn * conj qjn = ((‖qjn‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq]; field_simp [hlj, hn1, hpi]
  have hlead2 : Tendsto (fun z : ℂ ↦ Complex.sin (z * T.edgeLen j) * charTerm2 T Q j z n)
      (𝓝[≠] z₀) (𝓝 (((T.edgeLen j : ℂ) / 2) * qjn)) := by
    refine tendsto_sin_mul_const_div_sub_sq hlj_pos n
      (((-1 : ℂ) ^ (n + 1) * ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) * qjn) _ ?_
    have hsign : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [hlj, hn1, hpi]; rw [hsign, one_mul]
  have hlead3 : Tendsto (fun z : ℂ ↦ Complex.sin (z * T.edgeLen j) * charTerm3 T Q j z n)
      (𝓝[≠] z₀) (𝓝 (((T.edgeLen j : ℂ) / 2) * ((-1 : ℂ) ^ (n + 1) * qjn))) := by
    refine tendsto_sin_mul_const_div_sub_sq hlj_pos n
      ((((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) * qjn) _ ?_
    field_simp [hlj, hn1, hpi]
  have hint : Tendsto
      (fun z : ℂ ↦ ∫ x in (0 : ℝ)..T.edgeLen j,
        Complex.sin (z * ((T.edgeLen j : ℂ) - (x : ℂ))) * conj (Q.pot j x))
      (𝓝[≠] z₀) (𝓝 (((T.edgeLen j : ℂ) / 2) * conj qjn)) := by
    have h := tendsto_integral_sin_sub_conj hlj_pos (Q.memLp_pot j) z₀
    rwa [integral_sin_at_pole_eq hlj_pos (Q.memLp_pot j) n] at h
  have hsum_lim := hint.add
    ((hlead1.add (htail _ ht1)).add ((hlead2.add (htail _ ht2)).add (hlead3.add (htail _ ht3))))
  have hlim_tot : ((T.edgeLen j : ℂ) / 2) * conj qjn +
      ((((T.edgeLen j : ℂ) / 2) *
          ((-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
            ((‖qjn‖ ^ 2 : ℝ) : ℂ)) + 0) +
        ((((T.edgeLen j : ℂ) / 2) * qjn + 0) +
          (((T.edgeLen j : ℂ) / 2) * ((-1 : ℂ) ^ (n + 1) * qjn) + 0))) =
      bracketLimit T Q j n := by dsimp only [bracketLimit, qjn]; ring
  rw [hlim_tot] at hsum_lim
  refine hsum_lim.congr' ?_
  have havoid := (eventually_avoid_poles_nhdsWithin T hinc j n).mono fun z hz ↦ hz j
  filter_upwards [havoid] with z hz
  obtain ⟨hs1, hs2, hs3⟩ := summable_charTerms_of_avoid T Q j z hz
  dsimp only [edgePotBracket]
  rw [hs1.tsum_eq_add_tsum_ite n, hs2.tsum_eq_add_tsum_ite n, hs3.tsum_eq_add_tsum_ite n]
  generalize (∑' k : ℕ, if k = n then 0 else charTerm1 T Q j z k) = t1
  generalize (∑' k : ℕ, if k = n then 0 else charTerm2 T Q j z k) = t2
  generalize (∑' k : ℕ, if k = n then 0 else charTerm3 T Q j z k) = t3
  ring

private lemma tendsto_charFuncAligned_sub {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) (n : ℕ) :
    let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
    Tendsto (fun z : ℂ ↦ charFuncAligned T Q₁ z - charFuncAligned T Q₂ z) (𝓝[≠] z₀)
      (𝓝 ((bracketLimit T Q₁ j n - bracketLimit T Q₂ j n) * otherSinProd T j z₀)) := by
  intro z₀
  have hsum_lim : Tendsto
      (fun z : ℂ ↦ ∑ i : Fin m,
        (edgePotBracket T Q₁ i z - edgePotBracket T Q₂ i z) * otherSinProd T i z)
      (𝓝[≠] z₀)
      (𝓝 (∑ i : Fin m, if i = j then
        (bracketLimit T Q₁ j n - bracketLimit T Q₂ j n) * otherSinProd T j z₀ else 0)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have hb1 := tendsto_edgePotBracket_self T Q₁ hinc i n
      have hb2 := tendsto_edgePotBracket_self T Q₂ hinc i n
      have hprod_cont : Continuous (fun z : ℂ ↦ otherSinProd T i z) := by
        simp only [otherSinProd_def]; fun_prop
      exact (hb1.sub hb2).mul ((hprod_cont.continuousAt (x := z₀)).tendsto.mono_left
        nhdsWithin_le_nhds)
    · simp only [hij, ite_false]
      have h1 := tendsto_edgePotBracket_of_ne T Q₁ hinc hij n
      have h2 := tendsto_edgePotBracket_of_ne T Q₂ hinc hij n
      have hsub : Tendsto
          (fun z : ℂ ↦ (edgePotBracket T Q₁ i z - edgePotBracket T Q₂ i z) * otherSinProd T i z)
          (𝓝[≠] z₀) (𝓝 (0 - 0)) := by simpa only [sub_mul] using h1.sub h2
      rwa [sub_self] at hsub
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum_lim
  rw [funext fun z ↦ charFuncAligned_sub_eq T Q₁ Q₂ z]
  exact hsum_lim

private lemma residue_relation_of_prod_eq_zero {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen) (j : Fin m) (n : ℕ)
    (heq0 : (bracketLimit T Q₁ j n - bracketLimit T Q₂ j n) *
      otherSinProd T j (((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j) = 0) :
    conj (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
          fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) +
      (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
        ((‖fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
         (‖fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
      (1 + (-1 : ℂ) ^ (n + 1)) *
        (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
         fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) = 0 := by
  let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
  let q₁ := fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)
  let q₂ := fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)
  have hn1_int : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hprod_ne : otherSinProd T j z₀ ≠ 0 := otherSinProd_ne_zero_at_pole T hinc j hn1_int
  have hR_sub := mul_eq_zero.mp heq0 |>.resolve_right hprod_ne
  have hpref_ne : ((T.edgeLen j : ℂ) / 2) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (T.edgeLen_pos j).ne') two_ne_zero
  have hfactor : ((T.edgeLen j : ℂ) / 2) *
      (conj (q₁ - q₂) +
        (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
          ((‖q₁‖ ^ 2 : ℝ) - (‖q₂‖ ^ 2 : ℝ)) +
        (1 + (-1 : ℂ) ^ (n + 1)) * (q₁ - q₂)) = 0 := by
    convert hR_sub using 1; dsimp only [bracketLimit, q₁, q₂]; simp only [map_sub]; ring
  exact mul_eq_zero.mp hfactor |>.resolve_left hpref_ne

/-! ### Theorem 3.4: Off-Pole Complex Spectral Uniqueness -/

/-- **Residue extraction for Theorem 3.4** (Eq. (3.14), `Top_Star.tex:256-276`):
Taking the residue of `\Phi_{aligned}^1(z) - \Phi_{aligned}^2(z)` at `z = (n + 1)\pi / l_j`
under `PairwiseIncommensurable T.edgeLen` yields Eq. (3.14). -/
theorem residue_relation_of_charFuncAligned_eq {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ z = charFuncAligned T Q₂ z)
    (j : Fin m) (n : ℕ) :
    conj (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
          fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) +
      (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
        ((‖fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
         (‖fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
      (1 + (-1 : ℂ) ^ (n + 1)) *
        (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
         fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) = 0 := by
  let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
  have hzero_ev : Tendsto (fun z : ℂ ↦ charFuncAligned T Q₁ z - charFuncAligned T Q₂ z)
      (𝓝[≠] z₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_avoid_poles_nhdsWithin T hinc j n] with z hz
    rw [hchar z hz, sub_self]
  exact residue_relation_of_prod_eq_zero T Q₁ Q₂ hinc j n
    (tendsto_nhds_unique (tendsto_charFuncAligned_sub T Q₁ Q₂ hinc j n) hzero_ev)

/-- **Theorem 3.4 (Headline imaginary-part uniqueness from `charFuncAligned`)**
(source label `T3.3`, `Top_Star.tex:252-283`):
equality of `\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)`
away from the Dirichlet poles under `PairwiseIncommensurable T.edgeLen` implies
`\mathrm{Im}(q_j^1) = \mathrm{Im}(q_j^2)` a.e. on `(0, l_j]`. -/
theorem im_potential_ae_eq_of_charFuncAligned_eq {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ z = charFuncAligned T Q₂ z)
    (j : Fin m) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 (T.edgeLen j))), (Q₁.pot j x).im = (Q₂.pot j x).im :=
  im_potential_ae_eq_of_residue_relation T Q₁ Q₂ j
    (residue_relation_of_charFuncAligned_eq T Q₁ Q₂ hinc hchar j)

/-- **Theorem 3.4 (Headline full potential uniqueness under non-resonance)**
(source label `T3.3`, `Top_Star.tex:252-310`):
equality of `\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)`
away from the Dirichlet poles under `PairwiseIncommensurable T.edgeLen` and the non-resonance
condition on edge `j` implies `q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ z = charFuncAligned T Q₂ z)
    (j : Fin m)
    (hnonres : ∀ n : ℕ,
      (2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (T.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) +
           fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)).re ≠ 0) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_residue_relation T Q₁ Q₂ j
    (residue_relation_of_charFuncAligned_eq T Q₁ Q₂ hinc hchar j) hnonres

/-- **Theorem 3.4 (Headline `L²`-smallness uniqueness from `charFuncAligned`)**
(source label `T3.3`, `Top_Star.tex:252-310`):
equality of `\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)`
away from the Dirichlet poles under `PairwiseIncommensurable T.edgeLen` and the `L²`-smallness
bound `∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)` implies `q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_of_L2_small {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ z = charFuncAligned T Q₂ z)
    (j : Fin m)
    (hsmall₁ : ∫ x in (0 : ℝ)..T.edgeLen j, ‖Q₁.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T.edgeLen j))
    (hsmall₂ : ∫ x in (0 : ℝ)..T.edgeLen j, ‖Q₂.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T.edgeLen j)) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_residue_relation_of_L2_small T Q₁ Q₂ j
    (residue_relation_of_charFuncAligned_eq T Q₁ Q₂ hinc hchar j) hsmall₁ hsmall₂

/-! ### Theorem 3.4: Real Spectral Line Uniqueness -/

/-- **Residue extraction on the real spectral line** (Eq. (3.14), `Top_Star.tex:256-288`):
Equality of `\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)` for `x ∈ ℝ` away from the Dirichlet
poles under `PairwiseIncommensurable T.edgeLen` yields Eq. (3.14). -/
theorem residue_relation_of_charFuncAligned_eq_on_real {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ x = charFuncAligned T Q₂ x)
    (j : Fin m) (n : ℕ) :
    conj (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
          fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) +
      (-1 : ℂ) ^ (n + 1) * ((T.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
        ((‖fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
         (‖fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
      (1 + (-1 : ℂ) ^ (n + 1)) *
        (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) -
         fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)) = 0 := by
  let r₀ : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / T.edgeLen j
  let z₀ : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen j
  have hz₀_eq : (r₀ : ℂ) = z₀ := by simp only [r₀, z₀]; push_cast; rfl
  have hofReal : Tendsto Complex.ofReal (𝓝[≠] r₀) (𝓝[≠] z₀) := by
    rw [← hz₀_eq]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Complex.ofReal
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx ↦ Complex.ofReal_injective.ne hx)
  have hdiff_lim : Tendsto
      (fun x : ℝ ↦ charFuncAligned T Q₁ x - charFuncAligned T Q₂ x)
      (𝓝[≠] r₀) (𝓝 _) :=
    (tendsto_charFuncAligned_sub T Q₁ Q₂ hinc j n).comp hofReal
  have hzero_ev : Tendsto
      (fun x : ℝ ↦ charFuncAligned T Q₁ x - charFuncAligned T Q₂ x)
      (𝓝[≠] r₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hofReal.eventually (eventually_avoid_poles_nhdsWithin T hinc j n)] with x hx
    rw [hchar x hx, sub_self]
  exact residue_relation_of_prod_eq_zero T Q₁ Q₂ hinc j n
    (tendsto_nhds_unique hdiff_lim hzero_ev)

/-- **Theorem 3.4 (Imaginary-part uniqueness on the real line)** (source label `T3.3`,
`Top_Star.tex:252-288`):
equality of `\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)` for `x ∈ ℝ`
away from the Dirichlet poles under `PairwiseIncommensurable T.edgeLen` implies
`\mathrm{Im}(q_j^1) = \mathrm{Im}(q_j^2)` a.e. on `(0, l_j]`. -/
theorem im_potential_ae_eq_of_charFuncAligned_eq_on_real {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ x = charFuncAligned T Q₂ x)
    (j : Fin m) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 (T.edgeLen j))), (Q₁.pot j x).im = (Q₂.pot j x).im :=
  im_potential_ae_eq_of_residue_relation T Q₁ Q₂ j
    (residue_relation_of_charFuncAligned_eq_on_real T Q₁ Q₂ hinc hchar j)

/-- **Theorem 3.4 (Full potential uniqueness on the real line under non-resonance)**
(source label `T3.3`, `Top_Star.tex:252-310`):
equality of `\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)`
for `x ∈ ℝ` away from the Dirichlet poles under `PairwiseIncommensurable T.edgeLen` and the
non-resonance condition on edge `j` implies `q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_on_real {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ x = charFuncAligned T Q₂ x)
    (j : Fin m)
    (hnonres : ∀ n : ℕ,
      (2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (T.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (fourierSineCoeff (T.edgeLen j) (Q₁.pot j) (n + 1) +
           fourierSineCoeff (T.edgeLen j) (Q₂.pot j) (n + 1)).re ≠ 0) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_residue_relation T Q₁ Q₂ j
    (residue_relation_of_charFuncAligned_eq_on_real T Q₁ Q₂ hinc hchar j) hnonres

/-- **Theorem 3.4 (`L²`-smallness uniqueness on the real line)** (source label `T3.3`,
`Top_Star.tex:252-310`): equality of `\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)` for `x ∈ ℝ`
away from the Dirichlet poles under `PairwiseIncommensurable T.edgeLen` and the `L²`-smallness
bound `∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)` implies `q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_on_real_of_L2_small {m : ℕ} (T : StarGraphConfig m)
    (Q₁ Q₂ : EdgePotentials T) (hinc : PairwiseIncommensurable T.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T.edgeLen i) ^ 2) →
      charFuncAligned T Q₁ x = charFuncAligned T Q₂ x)
    (j : Fin m)
    (hsmall₁ : ∫ x in (0 : ℝ)..T.edgeLen j, ‖Q₁.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T.edgeLen j))
    (hsmall₂ : ∫ x in (0 : ℝ)..T.edgeLen j, ‖Q₂.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T.edgeLen j)) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_residue_relation_of_L2_small T Q₁ Q₂ j
    (residue_relation_of_charFuncAligned_eq_on_real T Q₁ Q₂ hinc hchar j) hsmall₁ hsmall₂

/-! ### Theorem 3.4: Two-Configuration Corollaries -/

private lemma charFuncAligned_eq_transport {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z)
    (z : ℂ)
    (hz : ∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) :
    charFuncAligned T₁ Q₁ z =
      charFuncAligned T₁ (⟨Q₂.pot, fun j ↦ hlen ▸ Q₂.memLp_pot j⟩ : EdgePotentials T₁) z :=
  (hchar z hz).trans
    (charFuncAligned_congr_ae hlen.symm (fun j ↦ (hext j).symm)
      (fun _ ↦ Filter.EventuallyEq.rfl) z)

private lemma charFuncAligned_eq_transport_on_real {m : ℕ} {T₁ T₂ : StarGraphConfig m}
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ x = charFuncAligned T₂ Q₂ x)
    (x : ℝ)
    (hx : ∀ (i : Fin m) (k : ℕ),
      (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) :
    charFuncAligned T₁ Q₁ x =
      charFuncAligned T₁ (⟨Q₂.pot, fun j ↦ hlen ▸ Q₂.memLp_pot j⟩ : EdgePotentials T₁) x :=
  (hchar x hx).trans
    (charFuncAligned_congr_ae hlen.symm (fun j ↦ (hext j).symm)
      (fun _ ↦ Filter.EventuallyEq.rfl) x)

/-- **Two-configuration residue extraction for Theorem 3.4** (Eq. (3.14),
`Top_Star.tex:218, 252-276`): comparing two extended star graphs `T₁, T₂` with identical radial
and extended outer edge lengths under `PairwiseIncommensurable T₁.edgeLen` yields Eq. (3.14). -/
theorem residue_relation_of_charFuncAligned_eq_two {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z)
    (j : Fin m) (n : ℕ) :
    conj (fourierSineCoeff (T₁.edgeLen j) (Q₁.pot j) (n + 1) -
          fourierSineCoeff (T₂.edgeLen j) (Q₂.pot j) (n + 1)) +
      (-1 : ℂ) ^ (n + 1) * ((T₁.edgeLen j : ℂ) / (((n + 1 : ℕ) : ℂ) * Real.pi)) *
        ((‖fourierSineCoeff (T₁.edgeLen j) (Q₁.pot j) (n + 1)‖ ^ 2 : ℝ) -
         (‖fourierSineCoeff (T₂.edgeLen j) (Q₂.pot j) (n + 1)‖ ^ 2 : ℝ)) +
      (1 + (-1 : ℂ) ^ (n + 1)) *
        (fourierSineCoeff (T₁.edgeLen j) (Q₁.pot j) (n + 1) -
         fourierSineCoeff (T₂.edgeLen j) (Q₂.pot j) (n + 1)) = 0 := by
  let Q₂' : EdgePotentials T₁ := ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩
  rw [← hlen]
  exact residue_relation_of_charFuncAligned_eq T₁ Q₁ Q₂' hinc
    (charFuncAligned_eq_transport hlen hext Q₁ Q₂ hchar) j n

/-- **Two-configuration Theorem 3.4 (Imaginary-part uniqueness from `charFuncAligned`)**
(source label `T3.3`, `Top_Star.tex:218, 252-283`): equality of
`\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)` away from the Dirichlet poles on two star graphs
`T₁, T₂` with equal radial and extended outer edge lengths under
`PairwiseIncommensurable T₁.edgeLen` implies `\mathrm{Im}(q_j^1) = \mathrm{Im}(q_j^2)` a.e. on
`(0, l_j]`. -/
theorem im_potential_ae_eq_of_charFuncAligned_eq_two {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z)
    (j : Fin m) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 (T₁.edgeLen j))), (Q₁.pot j x).im = (Q₂.pot j x).im :=
  im_potential_ae_eq_of_charFuncAligned_eq T₁ Q₁
    ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩ hinc
    (charFuncAligned_eq_transport hlen hext Q₁ Q₂ hchar) j

/-- **Two-configuration Theorem 3.4 (Full potential uniqueness under non-resonance)**
(source label `T3.3`, `Top_Star.tex:218, 252-310`): equality of
`\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)` away from the Dirichlet poles on two star graphs
`T₁, T₂` with equal radial and extended outer edge lengths under
`PairwiseIncommensurable T₁.edgeLen` and the non-resonance condition on edge `j` implies
`q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_two {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z)
    (j : Fin m)
    (hnonres : ∀ n : ℕ,
      (2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (T₁.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (fourierSineCoeff (T₁.edgeLen j) (Q₁.pot j) (n + 1) +
           fourierSineCoeff (T₂.edgeLen j) (Q₂.pot j) (n + 1)).re ≠ 0) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_charFuncAligned_eq T₁ Q₁
    ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩ hinc
    (charFuncAligned_eq_transport hlen hext Q₁ Q₂ hchar) j
    (by simpa only [← hlen] using hnonres)

/-- **Two-configuration Theorem 3.4 (`L²`-smallness uniqueness from `charFuncAligned`)**
(source label `T3.3`, `Top_Star.tex:218, 252-310`): equality of
`\Phi_{aligned}^1(z) = \Phi_{aligned}^2(z)` away from the Dirichlet poles on two star graphs
`T₁, T₂` with equal radial and extended outer edge lengths under
`PairwiseIncommensurable T₁.edgeLen` and the `L²`-smallness bound
`∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)` implies `q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_of_L2_small_two {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ z : ℂ,
      (∀ (i : Fin m) (k : ℕ), z ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ z = charFuncAligned T₂ Q₂ z)
    (j : Fin m)
    (hsmall₁ : ∫ x in (0 : ℝ)..T₁.edgeLen j, ‖Q₁.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T₁.edgeLen j))
    (hsmall₂ : ∫ x in (0 : ℝ)..T₂.edgeLen j, ‖Q₂.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T₂.edgeLen j)) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_charFuncAligned_eq_of_L2_small T₁ Q₁
    ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩ hinc
    (charFuncAligned_eq_transport hlen hext Q₁ Q₂ hchar) j hsmall₁ (congrFun hlen j ▸ hsmall₂)

/-- **Two-configuration Theorem 3.4 (Imaginary-part uniqueness on the real line)**
(source label `T3.3`, `Top_Star.tex:218, 252-288`): equality of
`\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)` for `x ∈ ℝ` away from the Dirichlet poles on two
star graphs `T₁, T₂` with equal radial and extended outer edge lengths under
`PairwiseIncommensurable T₁.edgeLen` implies `\mathrm{Im}(q_j^1) = \mathrm{Im}(q_j^2)` a.e. on
`(0, l_j]`. -/
theorem im_potential_ae_eq_of_charFuncAligned_eq_on_real_two {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ x = charFuncAligned T₂ Q₂ x)
    (j : Fin m) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 (T₁.edgeLen j))), (Q₁.pot j x).im = (Q₂.pot j x).im :=
  im_potential_ae_eq_of_charFuncAligned_eq_on_real T₁ Q₁
    ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩ hinc
    (charFuncAligned_eq_transport_on_real hlen hext Q₁ Q₂ hchar) j

/-- **Two-configuration Theorem 3.4 (Full potential uniqueness on the real line under
non-resonance)** (source label `T3.3`, `Top_Star.tex:218, 252-310`): equality of
`\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)` for `x ∈ ℝ` away from the Dirichlet poles on two
star graphs `T₁, T₂` with equal radial and extended outer edge lengths under
`PairwiseIncommensurable T₁.edgeLen` and the non-resonance condition on edge `j` implies
`q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_on_real_two {m : ℕ} (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ x = charFuncAligned T₂ Q₂ x)
    (j : Fin m)
    (hnonres : ∀ n : ℕ,
      (2 + (-1 : ℝ) ^ (n + 1)) +
        (-1 : ℝ) ^ (n + 1) * (T₁.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
          (fourierSineCoeff (T₁.edgeLen j) (Q₁.pot j) (n + 1) +
           fourierSineCoeff (T₂.edgeLen j) (Q₂.pot j) (n + 1)).re ≠ 0) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_charFuncAligned_eq_on_real T₁ Q₁
    ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩ hinc
    (charFuncAligned_eq_transport_on_real hlen hext Q₁ Q₂ hchar) j
    (by simpa only [← hlen] using hnonres)

/-- **Two-configuration Theorem 3.4 (`L²`-smallness uniqueness on the real line)**
(source label `T3.3`, `Top_Star.tex:218, 252-310`): equality of
`\Phi_{aligned}^1(x) = \Phi_{aligned}^2(x)` for `x ∈ ℝ` away from the Dirichlet poles on two
star graphs `T₁, T₂` with equal radial and extended outer edge lengths under
`PairwiseIncommensurable T₁.edgeLen` and the `L²`-smallness bound
`∫_0^{l_j} ‖q_j^σ(x)‖^2 dx < π^2 / (8 l_j)` implies `q_j^1 = q_j^2` a.e. on `(0, l_j]`. -/
theorem potential_ae_eq_of_charFuncAligned_eq_on_real_of_L2_small_two {m : ℕ}
    (T₁ T₂ : StarGraphConfig m)
    (hlen : T₁.edgeLen = T₂.edgeLen) (hext : ∀ j : Fin m, T₁.extEdgeLen j = T₂.extEdgeLen j)
    (Q₁ : EdgePotentials T₁) (Q₂ : EdgePotentials T₂)
    (hinc : PairwiseIncommensurable T₁.edgeLen)
    (hchar : ∀ x : ℝ,
      (∀ (i : Fin m) (k : ℕ),
        (x : ℂ) ^ 2 ≠ (((k + 1 : ℕ) : ℂ) * Real.pi / T₁.edgeLen i) ^ 2) →
      charFuncAligned T₁ Q₁ x = charFuncAligned T₂ Q₂ x)
    (j : Fin m)
    (hsmall₁ : ∫ x in (0 : ℝ)..T₁.edgeLen j, ‖Q₁.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T₁.edgeLen j))
    (hsmall₂ : ∫ x in (0 : ℝ)..T₂.edgeLen j, ‖Q₂.pot j x‖ ^ 2 < Real.pi ^ 2 / (8 * T₂.edgeLen j)) :
    Q₁.pot j =ᵐ[volume.restrict (Ioc 0 (T₁.edgeLen j))] Q₂.pot j :=
  potential_ae_eq_of_charFuncAligned_eq_on_real_of_L2_small T₁ Q₁
    ⟨Q₂.pot, fun i ↦ hlen ▸ Q₂.memLp_pot i⟩ hinc
    (charFuncAligned_eq_transport_on_real hlen hext Q₁ Q₂ hchar) j hsmall₁
    (congrFun hlen j ▸ hsmall₂)

end

end Papers.arxiv_2506_22322
