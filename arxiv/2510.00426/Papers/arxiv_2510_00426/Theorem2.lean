module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingliang Du, Hua Wang, "Homogeneous
   fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces",
   arXiv:2510.00426v1, https://arxiv.org/abs/2510.00426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00426.Defs

import Papers.arxiv_2510_00426.OperatorBounds
import Papers.arxiv_2510_00426.WeightLemmas

/-!
# Theorem 2.5: Morrey-to-Campanato Boundedness of $T_{\Omega,\alpha}$

Formalization of Theorem 2.5 and its supporting Morrey--Campanato estimates from
Section 2 and Section 5 of Du--Wang (`arXiv:2510.00426v1`): for
$0 < \alpha < n$, $1 \le \ell < n / (n - \alpha)$, $n / (n - \alpha) < s \le \infty$,
$0 < \beta \le 1$, $s' \le p < n / \alpha$, $1 / q = 1 / p - \alpha / n$, $p / q < \kappa$,
$\Omega \in \mathfrak{D}_{s;\beta}$, and $\omega^{s'} \in A(p / s', q / s')$, with
$\gamma_* := \alpha - (1 - \kappa) n / p = n(\kappa / p - 1 / q)$ and $\tau \gamma_* < \beta$,
the modified operator $\widetilde{T}_{\Omega,\alpha}$ (and the unmodified operator
$T_{\Omega,\alpha}$ on boundedly supported functions) is bounded from
$\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ to $\mathcal{C}^{\gamma_*,\ell}(\omega^q)$.

## Main declarations

* `Papers.arxiv_2510_00426.alpha_lt_one_add_div_of_lt_div`: shows $\alpha < 1 + n / p$ is
  implied by $p < n / \alpha$ ($0 < \alpha, p$).
* `Papers.arxiv_2510_00426.gammaStar_pos_and_eq`: positivity and exponent identity
  $n(\kappa / p - 1 / q) = \alpha - (1 - \kappa) n / p > 0$.
* `Papers.arxiv_2510_00426.locallyIntegrable_of_isMuckenhouptWheeden_morrey`: local Lebesgue
  integrability for measurable functions of finite $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$
  seminorm under $\omega^{s'} \in A(p / s', q / s')$.
* `Papers.arxiv_2510_00426.modifiedHomogFracIntegral_memWeightedCampanato`: boundedness of
  $\widetilde{T}_{\Omega,\alpha} : \mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to
  \mathcal{C}^{\gamma_*,\ell}(\omega^q)$, omitting the redundant hypothesis $\alpha < 1 + n / p$
  and the unused upper bound $\kappa < 1$.
* `Papers.arxiv_2510_00426.homogFracIntegral_memWeightedCampanato_of_support`: bounded-support
  form of Theorem 2.5 for the unmodified operator $T_{\Omega,\alpha}$.

## Source correspondence

* `Yang2.tex`, Section 2 (Theorem 2.5, `Yang2.tex:245--262`) and
  Section 5 (`Yang2.tex:621--805`).

## Formalization Notes

* Theorem 2.5 (`Yang2.tex:246`) states boundedness for the unmodified integral
  $T_{\Omega,\alpha} f(x)$ on all of $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$, which diverges
  everywhere on $\mathbb{R}^n$ for $f(y) = (1 + |y|)^{-1}$ (see `README.md#formalization-notes` Item
  3 and
  `counterexample_thm2_unmodified_everywhere_divergent` in `Examples.lean`). This module proves
  global $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q) \to \mathcal{C}^{\gamma_*,\ell}(\omega^q)$
  boundedness for $\widetilde{T}_{\Omega,\alpha}$ and bounded-support boundedness for
  $T_{\Omega,\alpha}$, omitting the redundant condition $\alpha < 1 + n / p$ and unused upper
  bound $\kappa < 1$ and allowing ambient dimension $n \ge 1$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_00426

/-! ### 1. Arithmetic Remarks and Local Integrability -/

/-- When $0 < \alpha$ and $0 < p < n / \alpha$, one automatically has $\alpha < 1 + n / p$. -/
theorem alpha_lt_one_add_div_of_lt_div {n : ℕ} {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p)
    (hpnα : p < (n : ℝ) / α) :
    α < 1 + (n : ℝ) / p := by
  have hpα : p * α < (n : ℝ) := (lt_div_iff₀ hα0).mp hpnα
  have hαnp : α < (n : ℝ) / p := (lt_div_iff₀ hp0).mpr (by linarith)
  linarith

/-- Positivity and identity for the Campanato smoothness exponent
$\gamma_* = \alpha - (1 - \kappa) n / p = n(\kappa / p - 1 / q)$. -/
theorem gammaStar_pos_and_eq {n : ℕ} {α p q κ : ℝ} (hα0 : 0 < α) (hαn : α < n) (hp0 : 0 < p)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hκ : p / q < κ) :
    0 < α - (1 - κ) * (n : ℝ) / p ∧
      (n : ℝ) * (κ / p - 1 / q) = α - (1 - κ) * (n : ℝ) / p := by
  have hn0 : (0 : ℝ) < n := hα0.trans hαn
  have heq : (n : ℝ) * (κ / p - 1 / q) = α - (1 - κ) * (n : ℝ) / p := by
    rw [hq]
    field_simp [hn0.ne', hp0.ne']
    ring
  have hdiff_pos : 0 < κ / p - 1 / q := by
    have hmul := (div_lt_div_iff_of_pos_right hp0).mpr hκ
    rw [div_div, mul_comm q p, ← div_div, div_self hp0.ne'] at hmul
    linarith
  exact ⟨heq ▸ mul_pos hn0 hdiff_pos, heq⟩

/-- Every a.e. strongly measurable function with finite
$\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ seminorm under $\omega^{s'} \in A(p / s', q / s')$
($0 < \alpha < n$, $1 \le s' \le p < n / \alpha$, $1 / q = 1 / p - \alpha / n$) is locally
integrable with respect to Lebesgue measure. -/
theorem locallyIntegrable_of_isMuckenhouptWheeden_morrey {n : ℕ} {α p q s' κ : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hs'1 : 1 ≤ s') (hs'p : s' ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s') (q / s') (fun x ↦ ω x ^ s'))
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_fin : weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f < ∞) :
    LocallyIntegrable f volume := by
  classical
  have hn : 1 ≤ n := by exact_mod_cast Nat.cast_pos.mp (hα0.trans hαn)
  obtain ⟨hq0, _, _⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn hs'1 hs'p hpnα hq
  have hωq : IsWeight (fun x ↦ ω x ^ q) :=
    (isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA).2.1
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hR₀_sub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  have hK_sub : K ⊆ B := hR₀_sub.trans (Metric.ball_subset_ball (le_max_left _ _))
  refine IntegrableOn.mono_set ⟨hf_meas.restrict, ?_⟩ hK_sub
  rw [hasFiniteIntegral_iff_eNorm]
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := hf_meas.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_meas.aemeasurable.measurable_mk
  have hf₀_eq : f₀ =ᵐ[volume] f := hf_meas.aemeasurable.ae_eq_mk.symm
  let fk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    B.indicator (fun x ↦ if ‖f₀ x‖ ≤ (k : ℝ) then f₀ x else 0)
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦
    (hf₀_meas.ite (measurableSet_le hf₀_meas.norm measurable_const)
      measurable_const).indicator measurableSet_ball
  have hfk_loc : ∀ k, LocallyIntegrable (fk k) volume := fun k ↦ by
    have hfk_int : Integrable (fk k) volume := by
      refine Integrable.mono'
        ((integrableOn_const (C := (k : ℝ))
          (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))
            (r := R)).ne).integrable_indicator measurableSet_ball)
        (hfk_meas k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      dsimp only [fk]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
        split_ifs with hle
        · exact hle
        · rw [norm_zero]; exact Nat.cast_nonneg k
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, norm_zero]
    exact hfk_int.locallyIntegrable
  have hfk_le_f : ∀ k, ∀ᵐ x ∂volume, ‖fk k x‖ ≤ ‖f x‖ := fun k ↦ by
    filter_upwards [hf₀_eq] with x hx
    rw [← hx]
    dsimp only [fk]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hxB]
  have hfk_morrey_le : ∀ k,
      weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) (fk k) ≤
        weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f := fun k ↦ by
    refine weightedMorreySeminorm_le_iff.mpr fun x₀ {r} hr ↦ ?_
    have hac : (weightMeasure (fun x ↦ ω x ^ p)).restrict (Metric.ball x₀ r) ≪ volume :=
      Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    have heLp : eLpNorm (fk k) (ENNReal.ofReal p)
          ((weightMeasure (fun x ↦ ω x ^ p)).restrict (Metric.ball x₀ r)) ≤
        eLpNorm f (ENNReal.ofReal p)
          ((weightMeasure (fun x ↦ ω x ^ p)).restrict (Metric.ball x₀ r)) :=
      eLpNorm_mono_ae ((hfk_meas k).aestronglyMeasurable) (hac.ae_le (hfk_le_f k))
    refine (ENNReal.div_le_div_right heLp _).trans ?_
    rw [weightedMorreySeminorm_def]
    exact le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)
  have hfk_mem : ∀ k, MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) (fk k) :=
    fun k ↦ memWeightedMorrey_iff.mpr ⟨hfk_loc k, (hfk_morrey_le k).trans_lt hf_fin⟩
  let C_bd : ℝ≥0∞ :=
    muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
      weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
      (weightMeasure (fun x ↦ ω x ^ q) B) ^ (κ / p - 1 / q) *
      (volume B) ^ (1 - α / (n : ℝ))
  have hC_lt : C_bd < ∞ := by
    have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
    have hA_lt :
        muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
    have hν_pos := weightMeasure_ball_pos hn hωq (0 : EuclideanSpace ℝ (Fin n)) hR
    have hν_top := weightMeasure_ball_lt_top hωq (0 : EuclideanSpace ℝ (Fin n)) R
    have hν_pow : (weightMeasure (fun x ↦ ω x ^ q) B) ^ (κ / p - 1 / q) < ∞ :=
      (ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne).lt_top
    have hvol_pos : (volume B) ≠ 0 := (measure_ball_pos volume 0 hR).ne'
    have hvol_top : (volume B) ≠ ∞ := measure_ball_lt_top.ne
    have hvol_pow : (volume B) ^ (1 - α / (n : ℝ)) < ∞ :=
      (ENNReal.rpow_ne_top_of_ne_zero hvol_pos hvol_top).lt_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA_lt hf_fin) hν_pow)
      hvol_pow
  have hfk_int_le : ∀ k, ∫⁻ z in B, ‖fk k z‖ₑ ∂volume ≤ C_bd := fun k ↦ by
    have h := setLIntegral_enorm_ball_le_of_isMuckenhouptWheeden hα0 hαn hs'1 hs'p hpnα hq hω
      hA (hfk_mem k) 0 hR
    change ∫⁻ z in B, ‖fk k z‖ₑ ∂volume ≤ _ at h
    exact h.trans (by dsimp only [C_bd]; gcongr; exact hfk_morrey_le k)
  have hmono : Monotone (fun k z ↦ ‖fk k z‖ₑ) := fun k₁ k₂ hk z ↦ by
    dsimp only [fk]
    by_cases hzB : z ∈ B
    · simp only [Set.indicator_of_mem hzB]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (Nat.cast_le.mpr hk)) h2
      · simp
      · exact le_rfl
    · simp [Set.indicator_of_notMem hzB]
  have hsup_ae : (fun z ↦ ⨆ k, ‖fk k z‖ₑ) =ᵐ[volume.restrict B] fun z ↦ ‖f z‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hf₀_eq] with z hzB hzf
    rw [← hzf]
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖f₀ z‖
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · dsimp only [fk]
      rw [Set.indicator_of_mem hzB]
      split_ifs <;> simp
    · refine le_iSup_of_le k₀ ?_
      dsimp only [fk]
      rw [Set.indicator_of_mem hzB, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
  have hlim : ∫⁻ z in B, ‖f z‖ₑ ∂volume ≤ C_bd := by
    rw [← lintegral_congr_ae hsup_ae,
      lintegral_iSup' (fun k ↦ (hfk_meas k).eNorm.aemeasurable.restrict)
        (.of_forall fun _ _ _ hij ↦ hmono hij _)]
    exact iSup_le hfk_int_le
  exact hlim.trans_lt hC_lt

/-! ### 2. Morrey--Campanato Ball and Dyadic Tail Estimates -/

private lemma sobolev_conj_gt_one_and_s'_ge_one {n : ℕ} {α : ℝ} {s : ℝ≥0∞}
    (hα0 : 0 < α) (hαn : α < n) (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) < s) :
    1 < s ∧ 1 ≤ s.conjExponent.toReal := by
  have hsub_pos : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  have hq0_gt1 : 1 < (n : ℝ) / ((n : ℝ) - α) := (one_lt_div hsub_pos).mpr (by linarith)
  have hs_gt1 : 1 < s := (ENNReal.one_lt_ofReal.mpr hq0_gt1).trans hs
  have hc : s.HolderConjugate s.conjExponent := ENNReal.HolderConjugate.conjExponent hs_gt1.le
  have hne_top : s.conjExponent ≠ ∞ := hc.symm.ne_top_iff_ne_one.mpr hs_gt1.ne'
  have hs'_ge1 : (1 : ℝ≥0∞) ≤ s.conjExponent := by
    rw [ENNReal.conjExponent]; exact le_self_add
  exact ⟨hs_gt1, by simpa using ENNReal.toReal_mono hne_top hs'_ge1⟩

private lemma exponent_sobolev_conj_add_eq_zero {n : ℕ} {α : ℝ} {s : ℝ≥0∞}
    (hα0 : 0 < α) (hαn : α < n) (hs : 1 < s) :
    (n : ℝ) * (1 / s.conjExponent.toReal - α / (n : ℝ)) +
      ((n : ℝ) / s.toReal - ((n : ℝ) - α)) = 0 := by
  have hn0 : (0 : ℝ) < n := hα0.trans hαn
  by_cases hstop : s = ∞
  · subst hstop
    have hconj : (∞ : ℝ≥0∞).conjExponent = 1 := by simp [ENNReal.conjExponent]
    simp only [hconj, ENNReal.toReal_one, div_one, ENNReal.toReal_top, div_zero, zero_sub]
    field_simp [hn0.ne']
    ring
  · have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
    have hc : s.HolderConjugate s.conjExponent := ENNReal.HolderConjugate.conjExponent hs.le
    have hne_top : s.conjExponent ≠ ∞ := hc.symm.ne_top_iff_ne_one.mpr hs.ne'
    have hs'_ge1 : (1 : ℝ≥0∞) ≤ s.conjExponent := by
      rw [ENNReal.conjExponent]; exact le_self_add
    have hs'_ne0 : s.conjExponent ≠ 0 := (zero_lt_one.trans_le hs'_ge1).ne'
    have hs'_pos : 0 < s.conjExponent.toReal := ENNReal.toReal_pos hs'_ne0 hne_top
    have hsum : (s.toReal)⁻¹ + (s.conjExponent.toReal)⁻¹ = 1 := by
      have h := congrArg ENNReal.toReal hc.inv_add_inv_eq_one
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hs0) (ENNReal.inv_ne_top.mpr hs'_ne0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
      exact h
    rw [one_div] at *
    have hclear : s.conjExponent.toReal + s.toReal = s.toReal * s.conjExponent.toReal := by
      field_simp [hs_pos.ne', hs'_pos.ne'] at hsum
      linarith
    field_simp [hn0.ne', hs_pos.ne', hs'_pos.ne']
    calc ((n : ℝ) - s.conjExponent.toReal * α) * s.toReal +
          s.conjExponent.toReal * ((n : ℝ) - s.toReal * ((n : ℝ) - α))
        = (s.conjExponent.toReal + s.toReal - s.toReal * s.conjExponent.toReal) * n := by ring
      _ = s.conjExponent.toReal * s.toReal * 0 := by rw [hclear, sub_self, zero_mul, mul_zero]

private theorem term_three_div_le {n : ℕ} {α p q s' κ : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hs'1 : 1 ≤ s') (hs'p : s' ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hκ : p / q < κ)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s') (q / s') (fun x ↦ ω x ^ s')) :
    ∃ C_III : ℝ, 0 < C_III ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
              (∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume) /
                (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^
                  ((α - (1 - κ) * (n : ℝ) / p) / (n : ℝ)) ≤
            ENNReal.ofReal C_III *
              weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f := by
  have hn : 1 ≤ n := by exact_mod_cast Nat.cast_pos.mp (hα0.trans hαn)
  have hn0 : (0 : ℝ) < n := hα0.trans hαn
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have hp0 : 0 < p := hs'0.trans_le hs'p
  obtain ⟨hγ_pos, hγ_eq⟩ := gammaStar_pos_and_eq hα0 hαn hp0 hq hκ
  set γ_star : ℝ := α - (1 - κ) * (n : ℝ) / p
  have hγ_div : κ / p - 1 / q = γ_star / (n : ℝ) := by
    rw [← hγ_eq]; field_simp [hn0.ne']
  let τ : ℝ := if s' < p then 1 + (q / s') / (p / s').conjExponent else 1
  obtain ⟨hτ1, hωq_Ap⟩ :=
    isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA
  have hωq : IsWeight (fun x ↦ ω x ^ q) := hωq_Ap.1
  let A_mw : ℝ≥0∞ :=
    muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s')
  have hA_mw_lt : A_mw < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
  let B_ap : ℝ≥0∞ := muckenhouptApConst τ (fun x ↦ ω x ^ q) ^ (γ_star / (n : ℝ))
  have hB_ap_lt : B_ap < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (div_pos hγ_pos hn0).le hωq_Ap.2.ne
  let c₀ : ℝ := (4 : ℝ) ^ ((n : ℝ) * (1 - α / (n : ℝ)) + τ * γ_star)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  let C_III : ℝ := max 1 (c₀ * A_mw.toReal * B_ap.toReal)
  refine ⟨C_III, zero_lt_one.trans_le (le_max_left _ _), fun f hf x₀ {r} hr ↦ ?_⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hB0 : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hBtop : volume (Metric.ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
  have hν_pos : 0 < weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r) :=
    weightMeasure_ball_pos hn hωq x₀ hr
  have hν_top : weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r) < ∞ :=
    weightMeasure_ball_lt_top hωq x₀ r
  have hW0 :
      (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) ≠ 0 :=
    (ENNReal.rpow_pos hν_pos hν_top.ne).ne'
  have hWtop :
      (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne
  refine (ENNReal.div_le_iff hW0 hWtop).mpr ?_
  have hf_int := setLIntegral_enorm_ball_le_of_isMuckenhouptWheeden hα0 hαn hs'1 hs'p hpnα hq
    hω hA hf x₀ (by positivity : 0 < 4 * r)
  rw [hγ_div] at hf_int
  have h1α_nonneg : 0 ≤ 1 - α / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]; exact hαn.le
  have hvol_scale :
      volume (Metric.ball x₀ (4 * r)) =
        ENNReal.ofReal ((4 : ℝ) ^ n) * volume (Metric.ball x₀ r) := by
    rw [Measure.addHaar_ball_mul_of_pos volume x₀ (by norm_num : (0 : ℝ) < 4) r,
      finrank_euclideanSpace_fin, Measure.addHaar_ball_center volume x₀ r]
  have hvol_pow :
      (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
          (volume (Metric.ball x₀ (4 * r))) ^ (1 - α / (n : ℝ)) =
        ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - α / (n : ℝ)))) := by
    rw [hvol_scale, ENNReal.mul_rpow_of_nonneg _ _ h1α_nonneg,
      ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num : (0 : ℝ) < 4) n),
      ← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      mul_left_comm, ← ENNReal.rpow_add _ _ hB0 hBtop,
      show (α / (n : ℝ) - 1) + (1 - α / (n : ℝ)) = 0 by ring, ENNReal.rpow_zero, mul_one]
  have hω_scale :
      weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ (4 * r)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * τ)) * muckenhouptApConst τ (fun x ↦ ω x ^ q) *
          weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r) :=
    weightMeasure_ball_mul_le hn hτ1 hωq_Ap (by norm_num : (1 : ℝ) < 4) x₀ hr
  have hγn_nonneg : 0 ≤ γ_star / (n : ℝ) := (div_pos hγ_pos hn0).le
  have hω_pow :
      (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ (4 * r))) ^ (γ_star / (n : ℝ)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (τ * γ_star)) * B_ap *
          (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) := by
    calc (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ (4 * r))) ^ (γ_star / (n : ℝ))
        ≤ (ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * τ)) * muckenhouptApConst τ (fun x ↦ ω x ^ q) *
              weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) :=
          ENNReal.rpow_le_rpow hω_scale hγn_nonneg
      _ = (ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * τ))) ^ (γ_star / (n : ℝ)) * B_ap *
            (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hγn_nonneg,
            ENNReal.mul_rpow_of_nonneg _ _ hγn_nonneg]
      _ = ENNReal.ofReal ((4 : ℝ) ^ (τ * γ_star)) * B_ap *
            (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) := by
          congr 2
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
          congr 2
          field_simp [hn0.ne']
  have hc₀_split :
      ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - α / (n : ℝ)))) *
          ENNReal.ofReal ((4 : ℝ) ^ (τ * γ_star)) =
        ENNReal.ofReal c₀ := by
    dsimp only [c₀]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
  have hconst_le : ENNReal.ofReal c₀ * A_mw * B_ap ≤ ENNReal.ofReal C_III := by
    rw [← ENNReal.ofReal_toReal hA_mw_lt.ne, ← ENNReal.ofReal_toReal hB_ap_lt.ne,
      ← ENNReal.ofReal_mul hc₀_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hc₀_pos.le ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  let M_f := weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f
  let W := (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ))
  calc (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
          ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume
      ≤ A_mw * M_f *
          (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ (4 * r))) ^ (γ_star / (n : ℝ)) *
          ((volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
            (volume (Metric.ball x₀ (4 * r))) ^ (1 - α / (n : ℝ))) := by
          calc _ ≤ (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) * (A_mw * M_f *
                  (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ (4 * r))) ^ (γ_star / (n : ℝ)) *
                  (volume (Metric.ball x₀ (4 * r))) ^ (1 - α / (n : ℝ))) := by gcongr
            _ = _ := by ring
    _ ≤ A_mw * M_f * (ENNReal.ofReal ((4 : ℝ) ^ (τ * γ_star)) * B_ap * W) *
          ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - α / (n : ℝ)))) := by
          rw [hvol_pow]; gcongr
    _ = (ENNReal.ofReal c₀ * A_mw * B_ap) * M_f * W := by rw [← hc₀_split]; ring
    _ ≤ ENNReal.ofReal C_III * M_f * W := by gcongr

private lemma dyadicTail_geometric_bound {τ γ_star β : ℝ} (hβ1 : β ≤ 1)
    (hτγ : τ * γ_star < β) (I_Dini : ℝ≥0∞) :
    ∑' j : {j : ℕ // 2 ≤ j},
      ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
        (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
          2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini) ≤
      2 * ENNReal.ofReal ((1 - (2 : ℝ) ^ (τ * γ_star - 1))⁻¹) +
        2 * I_Dini * ENNReal.ofReal ((1 - (2 : ℝ) ^ (τ * γ_star - β))⁻¹) := by
  let r₁ : ℝ := (2 : ℝ) ^ (τ * γ_star - 1)
  let r₂ : ℝ := (2 : ℝ) ^ (τ * γ_star - β)
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos zero_lt_two _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hr₁_lt1 : r₁ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr (hτγ.trans_le hβ1))
  have hr₂_lt1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hτγ)
  have hterm : ∀ j : {j : ℕ // 2 ≤ j},
      ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
        (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
          2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini) =
      2 * (ENNReal.ofReal r₁) ^ j.1 + 2 * I_Dini * (ENNReal.ofReal r₂) ^ j.1 := fun j ↦ by
    have hj2 : 2 ≤ j.1 := j.2
    have h1 :
        ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
            ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) =
          2 * (ENNReal.ofReal r₁) ^ j.1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
        ← ENNReal.ofReal_pow hr₁_pos.le, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have hpow_pred : (2 : ℝ) ^ (j.1 - 1) = (2 : ℝ) ^ j.1 / 2 := by
        have hsub : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel (by omega)
        conv_rhs => rw [← hsub, pow_succ]
        ring
      have h2j : (2 : ℝ) ^ j.1 = (2 : ℝ) ^ (j.1 : ℝ) := (Real.rpow_natCast 2 j.1).symm
      rw [hpow_pred, one_div_div, h2j, div_eq_mul_inv,
        show (2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star)) * (2 * ((2 : ℝ) ^ (j.1 : ℝ))⁻¹) =
          2 * ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star)) * (2 : ℝ) ^ (-(j.1 : ℝ))) by
          rw [Real.rpow_neg zero_le_two]; ring,
        ← Real.rpow_add zero_lt_two,
        show (j.1 : ℝ) * (τ * γ_star) + -(j.1 : ℝ) = (j.1 : ℝ) * (τ * γ_star - 1) by ring,
        mul_comm (j.1 : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have h2 :
        ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
            (2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini) =
          2 * I_Dini * (ENNReal.ofReal r₂) ^ j.1 := by
      rw [show ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
            (2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini) =
          2 * I_Dini * (ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β))) by ring]
      congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
        ← ENNReal.ofReal_pow hr₂_pos.le]
      congr 1
      rw [one_div, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
        show (j.1 : ℝ) * (τ * γ_star) + -((j.1 : ℝ) * β) = (j.1 : ℝ) * (τ * γ_star - β) by ring,
        mul_comm (j.1 : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [mul_add, h1, h2]
  have hgeom : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∑' j : {j : ℕ // 2 ≤ j}, (ENNReal.ofReal r) ^ j.1 ≤ ENNReal.ofReal ((1 - r)⁻¹) :=
    fun {r} hr0 hr1 ↦ by
      calc ∑' j : {j : ℕ // 2 ≤ j}, (ENNReal.ofReal r) ^ j.1
          ≤ ∑' k : ℕ, (ENNReal.ofReal r) ^ k :=
            tsum_comp_le_tsum_of_injective Subtype.coe_injective _
        _ = (1 - ENNReal.ofReal r)⁻¹ := ENNReal.tsum_geometric _
        _ = ENNReal.ofReal ((1 - r)⁻¹) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0,
              ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1)]
  simp_rw [hterm, tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add (mul_le_mul_right (hgeom hr₁_pos.le hr₁_lt1) _)
    (mul_le_mul_right (hgeom hr₂_pos.le hr₂_lt1) _)

private theorem dyadicTailSum_div_le {n : ℕ} {α β p q κ : ℝ} {s : ℝ≥0∞}
    (hα0 : 0 < α) (hαn : α < n) (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) < s)
    (hβ1 : β ≤ 1) (hs'p : s.conjExponent.toReal ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hκ : p / q < κ)
    (hτγ : (if s.conjExponent.toReal < p then
        1 + (q / s.conjExponent.toReal) / (p / s.conjExponent.toReal).conjExponent else 1) *
      (α - (1 - κ) * (n : ℝ) / p) < β)
    {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s.conjExponent.toReal) (q / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal)) :
    ∃ C_IV : ℝ, 0 < C_IV ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          dyadicTailSum α β s Ω f x₀ r /
              (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^
                ((α - (1 - κ) * (n : ℝ) / p) / (n : ℝ)) ≤
            ENNReal.ofReal C_IV *
              weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f := by
  have hn : 1 ≤ n := by exact_mod_cast Nat.cast_pos.mp (hα0.trans hαn)
  have hn0 : (0 : ℝ) < n := hα0.trans hαn
  obtain ⟨hs_gt1, hs'1⟩ := sobolev_conj_gt_one_and_s'_ge_one hα0 hαn hs
  let s' : ℝ := s.conjExponent.toReal
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have hp0 : 0 < p := hs'0.trans_le hs'p
  obtain ⟨hγ_pos, hγ_eq⟩ := gammaStar_pos_and_eq hα0 hαn hp0 hq hκ
  set γ_star : ℝ := α - (1 - κ) * (n : ℝ) / p
  have hγ_div : κ / p - 1 / q = γ_star / (n : ℝ) := by
    rw [← hγ_eq]; field_simp [hn0.ne']
  let τ : ℝ := if s' < p then 1 + (q / s') / (p / s').conjExponent else 1
  have hτγ' : τ * γ_star < β := hτγ
  obtain ⟨hτ1, hωq_Ap⟩ :=
    isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA
  have hωq : IsWeight (fun x ↦ ω x ^ q) := hωq_Ap.1
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne' measure_ball_lt_top.ne
  let e₁ : ℝ := (n : ℝ) * (1 / s' - α / (n : ℝ))
  let e₂ : ℝ := (n : ℝ) / s.toReal - ((n : ℝ) - α)
  have he_sum : e₁ + e₂ = 0 := exponent_sobolev_conj_add_eq_zero hα0 hαn hs_gt1
  let A_mw : ℝ≥0∞ :=
    muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s')
  have hA_mw_lt : A_mw < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
  let B_ap : ℝ≥0∞ := muckenhouptApConst τ (fun x ↦ ω x ^ q) ^ (γ_star / (n : ℝ))
  have hB_ap_lt : B_ap < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (div_pos hγ_pos hn0).le hωq_Ap.2.ne
  let I_Dini : ℝ≥0∞ := ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
    rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume
  have hI_lt : I_Dini < ∞ := hΩ.2.2
  let K_pref : ℝ≥0∞ :=
    ENNReal.ofReal (v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁ * (2 : ℝ) ^ (τ * γ_star)) *
      A_mw * B_ap
  let S_geom : ℝ≥0∞ :=
    2 * ENNReal.ofReal ((1 - (2 : ℝ) ^ (τ * γ_star - 1))⁻¹) +
      2 * I_Dini * ENNReal.ofReal ((1 - (2 : ℝ) ^ (τ * γ_star - β))⁻¹)
  have hK_lt : K_pref < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_mw_lt) hB_ap_lt
  have hS_lt : S_geom < ∞ :=
    ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hI_lt) ENNReal.ofReal_lt_top⟩
  have hKS_lt : K_pref * S_geom < ∞ := ENNReal.mul_lt_top hK_lt hS_lt
  let C_IV : ℝ := max 1 (K_pref * S_geom).toReal
  refine ⟨C_IV, zero_lt_one.trans_le (le_max_left _ _), fun f hf x₀ {r} hr ↦ ?_⟩
  have hν_pos : 0 < weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r) :=
    weightMeasure_ball_pos hn hωq x₀ hr
  have hν_top : weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r) < ∞ :=
    weightMeasure_ball_lt_top hωq x₀ r
  let W := (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ))
  have hW0 : W ≠ 0 := (ENNReal.rpow_pos hν_pos hν_top.ne).ne'
  have hWtop : W ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne
  refine (ENNReal.div_le_iff hW0 hWtop).mpr ?_
  let M_f := weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f
  have hγn_nonneg : 0 ≤ γ_star / (n : ℝ) := (div_pos hγ_pos hn0).le
  have hterm_le : ∀ j : {j : ℕ // 2 ≤ j},
      eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
        ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂) *
        (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
          2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini) ≤
      (K_pref * M_f * W) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
            2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini)) := fun j ↦ by
    let R_j : ℝ := (2 : ℝ) ^ (j.1 + 1) * r
    have hRj_pos : 0 < R_j := by positivity
    have hball_f := eLpNorm_ball_le_of_isMuckenhouptWheeden hα0 hαn hs'1 hs'p hpnα hq hω hA hf
      x₀ hRj_pos
    rw [hγ_div] at hball_f
    have hvol_eq : volume (Metric.ball x₀ R_j) = ENNReal.ofReal (R_j ^ n * v₁) := by
      rw [Measure.addHaar_ball_of_pos volume x₀ hRj_pos, finrank_euclideanSpace_fin,
        show volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal v₁ by
          simp [v₁, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
        ← ENNReal.ofReal_mul (pow_nonneg hRj_pos.le n)]
    have hrv_pos : 0 < R_j ^ n * v₁ := mul_pos (pow_pos hRj_pos n) hv₁_pos
    have hvol_cancel :
        (volume (Metric.ball x₀ R_j)) ^ (1 / s' - α / (n : ℝ)) *
            ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂) =
          ENNReal.ofReal (v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁) := by
      rw [hvol_eq, ENNReal.ofReal_rpow_of_pos hrv_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hrv_pos.le _)]
      congr 1
      have hRj_split : R_j = 2 * ((2 : ℝ) ^ j.1 * r) := by
        dsimp only [R_j]; rw [pow_succ]; ring
      have h2jr_pos : 0 < (2 : ℝ) ^ j.1 * r := by positivity
      rw [Real.mul_rpow (pow_nonneg hRj_pos.le n) hv₁_pos.le,
        ← Real.rpow_natCast R_j n, ← Real.rpow_mul hRj_pos.le]
      change (R_j ^ e₁ * v₁ ^ (1 / s' - α / (n : ℝ))) * ((2 : ℝ) ^ j.1 * r) ^ e₂ = _
      rw [hRj_split, Real.mul_rpow (by norm_num) h2jr_pos.le]
      calc (2 ^ e₁ * ((2 : ℝ) ^ j.1 * r) ^ e₁ * v₁ ^ (1 / s' - α / (n : ℝ))) *
            ((2 : ℝ) ^ j.1 * r) ^ e₂
          = v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁ *
              (((2 : ℝ) ^ j.1 * r) ^ e₁ * ((2 : ℝ) ^ j.1 * r) ^ e₂) := by ring
        _ = v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁ := by
            rw [← Real.rpow_add h2jr_pos, he_sum, Real.rpow_zero, mul_one]
    have hlam : (1 : ℝ) < (2 : ℝ) ^ (j.1 + 1) :=
      one_lt_two.trans (by
        have hlt : (2 : ℝ) ^ 1 < (2 : ℝ) ^ (j.1 + 1) :=
          pow_lt_pow_right₀ one_lt_two (by have := j.2; omega)
        simpa using hlt)
    have hω_scale :
        weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (j.1 + 1)) ^ ((n : ℝ) * τ)) *
            muckenhouptApConst τ (fun x ↦ ω x ^ q) *
            weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r) :=
      weightMeasure_ball_mul_le hn hτ1 hωq_Ap hlam x₀ hr
    have hω_pow :
        (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j)) ^ (γ_star / (n : ℝ)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (τ * γ_star)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) * B_ap * W := by
      calc (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j)) ^ (γ_star / (n : ℝ))
          ≤ (ENNReal.ofReal (((2 : ℝ) ^ (j.1 + 1)) ^ ((n : ℝ) * τ)) *
                muckenhouptApConst τ (fun x ↦ ω x ^ q) *
                weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ)) :=
            ENNReal.rpow_le_rpow hω_scale hγn_nonneg
        _ = (ENNReal.ofReal (((2 : ℝ) ^ (j.1 + 1)) ^ ((n : ℝ) * τ))) ^ (γ_star / (n : ℝ)) *
              B_ap * W := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hγn_nonneg,
              ENNReal.mul_rpow_of_nonneg _ _ hγn_nonneg]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (τ * γ_star)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) * B_ap * W := by
            congr 2
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
              ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ (j.1 + 1))]
            congr 1
            have hpow_nat : (2 : ℝ) ^ (j.1 + 1) = (2 : ℝ) ^ (j.1 : ℝ) * 2 := by
              rw [pow_succ, Real.rpow_natCast]
            rw [show (n : ℝ) * τ * (γ_star / (n : ℝ)) = τ * γ_star by field_simp [hn0.ne'],
              hpow_nat, Real.mul_rpow (Real.rpow_nonneg zero_le_two _) zero_le_two,
              ← Real.rpow_mul zero_le_two, mul_comm]
    have hK_split :
        ENNReal.ofReal (v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁) *
            ENNReal.ofReal ((2 : ℝ) ^ (τ * γ_star)) * A_mw * B_ap = K_pref := by
      dsimp only [K_pref]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hv₁_pos.le _)
        (Real.rpow_nonneg zero_le_two _))]
    let F_j := ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
      2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini
    calc eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ R_j)) *
            ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂) * F_j
        ≤ (A_mw * M_f *
              (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j)) ^ (γ_star / (n : ℝ)) *
              (volume (Metric.ball x₀ R_j)) ^ (1 / s' - α / (n : ℝ))) *
            ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂) * F_j := by gcongr
      _ = A_mw * M_f *
            (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j)) ^ (γ_star / (n : ℝ)) *
            ENNReal.ofReal (v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁) * F_j := by
          rw [show (A_mw * M_f *
              (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j)) ^ (γ_star / (n : ℝ)) *
              (volume (Metric.ball x₀ R_j)) ^ (1 / s' - α / (n : ℝ))) *
              ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂) * F_j =
            A_mw * M_f *
              (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R_j)) ^ (γ_star / (n : ℝ)) *
              ((volume (Metric.ball x₀ R_j)) ^ (1 / s' - α / (n : ℝ)) *
                ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂)) * F_j by ring, hvol_cancel]
      _ ≤ A_mw * M_f *
            (ENNReal.ofReal ((2 : ℝ) ^ (τ * γ_star)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) * B_ap * W) *
            ENNReal.ofReal (v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ e₁) * F_j := by gcongr
      _ = (K_pref * M_f * W) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) * F_j) := by
          rw [← hK_split]; ring
  rw [dyadicTailSum_def]
  calc ∑' j : {j : ℕ // 2 ≤ j},
          eLpNorm f (ENNReal.ofReal s')
              (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
            ENNReal.ofReal ((2 ^ j.1 * r) ^ e₂) *
            (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
              2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini)
      ≤ ∑' j : {j : ℕ // 2 ≤ j},
          (K_pref * M_f * W) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
              (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
                2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini)) :=
        tsum_le_tsum hterm_le
    _ = (K_pref * M_f * W) *
          ∑' j : {j : ℕ // 2 ≤ j},
            ENNReal.ofReal ((2 : ℝ) ^ ((j.1 : ℝ) * (τ * γ_star))) *
              (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
                2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Dini) :=
        ENNReal.tsum_mul_left
    _ ≤ (K_pref * M_f * W) * S_geom :=
        mul_le_mul_right (dyadicTail_geometric_bound hβ1 hτγ' I_Dini) _
    _ = (K_pref * S_geom) * M_f * W := by ring
    _ ≤ ENNReal.ofReal C_IV * M_f * W := by
        rw [← ENNReal.ofReal_toReal hKS_lt.ne]
        exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _

private theorem dyadicTailSum_lt_top {n : ℕ} {α β p q κ : ℝ} {s : ℝ≥0∞}
    (hα0 : 0 < α) (hαn : α < n) (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) < s)
    (hβ1 : β ≤ 1) (hs'p : s.conjExponent.toReal ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hκ : p / q < κ)
    (hτγ : (if s.conjExponent.toReal < p then
        1 + (q / s.conjExponent.toReal) / (p / s.conjExponent.toReal).conjExponent else 1) *
      (α - (1 - κ) * (n : ℝ) / p) < β)
    {Ω ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s.conjExponent.toReal) (q / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal))
    (hf : MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    dyadicTailSum α β s Ω f x₀ r < ∞ := by
  have hn : 1 ≤ n := by exact_mod_cast Nat.cast_pos.mp (hα0.trans hαn)
  obtain ⟨_, hs'1⟩ := sobolev_conj_gt_one_and_s'_ge_one hα0 hαn hs
  have hωq : IsWeight (fun x ↦ ω x ^ q) :=
    (isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA).2.1
  obtain ⟨C_IV, _, htail⟩ :=
    dyadicTailSum_div_le hα0 hαn hs hβ1 hs'p hpnα hq hκ hτγ hΩ hω hA
  have hν_pos := weightMeasure_ball_pos hn hωq x₀ hr
  have hν_top := weightMeasure_ball_lt_top hωq x₀ r
  set W := (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^
    ((α - (1 - κ) * (n : ℝ) / p) / (n : ℝ))
  have hWtop : W ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne
  have hle :=
    (ENNReal.div_le_iff (ENNReal.rpow_pos hν_pos hν_top.ne).ne' hWtop).mp (htail f hf x₀ hr)
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2) hWtop.lt_top)

/-! ### 3. Main Theorem -/

/-- Boundedness of the modified homogeneous fractional integral operator
$\widetilde{T}_{\Omega,\alpha}$ from the two-weight Morrey space
$\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ to the weighted Campanato space
$\mathcal{C}^{\gamma_*,\ell}(\omega^q)$. This formulation omits the redundant upper bound
$\alpha < 1 + n / p$ (which is implied by $p < n / \alpha$; see `alpha_lt_one_add_div_of_lt_div`)
and the unused upper bound $\kappa < 1$ (since $\tau \gamma_* < \beta \le 1$ already enforces the
required growth condition). -/
theorem modifiedHomogFracIntegral_memWeightedCampanato {n : ℕ} {α β ℓ p q κ : ℝ} {s : ℝ≥0∞}
    {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hs'p : s.conjExponent.toReal ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hκ : p / q < κ)
    (hτγ : (if s.conjExponent.toReal < p then
        1 + (q / s.conjExponent.toReal) / (p / s.conjExponent.toReal).conjExponent else 1) *
      (α - (1 - κ) * (n : ℝ) / p) < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s.conjExponent.toReal) (q / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f →
        (∀ᵐ x ∂volume, Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
            (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y) volume) ∧
        MemWeightedCampanato (α - (1 - κ) * (n : ℝ) / p) ℓ (fun x ↦ ω x ^ q)
          (modifiedHomogFracIntegral Ω α f) ∧
        weightedCampanatoSeminorm (α - (1 - κ) * (n : ℝ) / p) ℓ (fun x ↦ ω x ^ q)
          (modifiedHomogFracIntegral Ω α f) ≤
          ENNReal.ofReal C *
            weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f := by
  have hn : 1 ≤ n := by exact_mod_cast Nat.cast_pos.mp (hα0.trans hαn)
  obtain ⟨_, hs'1⟩ := sobolev_conj_gt_one_and_s'_ge_one hα0 hαn hs
  have hωq : IsWeight (fun x ↦ ω x ^ q) :=
    (isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA).2.1
  obtain ⟨C_loc, C_ker, hC_loc, hC_ker, hwell⟩ :=
    modifiedHomogFracIntegral_wellDefined_and_ball_oscillation hα0 hαn hℓ1 hℓn hs.le hβ0 hΩ
  obtain ⟨C_III, _, hIII⟩ := term_three_div_le hα0 hαn hs'1 hs'p hpnα hq hκ hω hA
  obtain ⟨C_IV, _, hIV⟩ :=
    dyadicTailSum_div_le hα0 hαn hs hβ1 hs'p hpnα hq hκ hτγ hΩ hω hA
  have hΩ_lt : eLpNorm Ω s (sphereMeasure n) < ∞ := hΩ.2.1.eLpNorm_lt_top
  let C : ℝ :=
    max 1 (C_loc * (eLpNorm Ω s (sphereMeasure n)).toReal * C_III + C_ker * C_IV)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun f hf ↦ ?_⟩
  have htail_lt : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      dyadicTailSum α β s Ω f x₀ r < ∞ := fun x₀ {r} hr ↦
    dyadicTailSum_lt_top hα0 hαn hs hβ1 hs'p hpnα hq hκ hτγ hΩ hω hA hf x₀ hr
  obtain ⟨hae_int, hloc_mod, hosc_mod⟩ := hwell f hf.1 htail_lt
  set γ_star : ℝ := α - (1 - κ) * (n : ℝ) / p
  have hsem_le :
      weightedCampanatoSeminorm γ_star ℓ (fun x ↦ ω x ^ q)
          (modifiedHomogFracIntegral Ω α f) ≤
        ENNReal.ofReal C *
          weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f := by
    refine weightedCampanatoSeminorm_le_iff.mpr fun x₀ {r} hr ↦ ?_
    set W := (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ r)) ^ (γ_star / (n : ℝ))
    have hdiv_add : ∀ a b : ℝ≥0∞, (a + b) / W = a / W + b / W := fun a b ↦ by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_add]
    have hC_eq :
        ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) * ENNReal.ofReal C_III +
            ENNReal.ofReal C_ker * ENNReal.ofReal C_IV ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hΩ_lt.ne, ← ENNReal.ofReal_mul hC_loc.le,
        ← ENNReal.ofReal_mul (mul_nonneg hC_loc.le ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_mul hC_ker.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    let M_f := weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f
    calc (⨍⁻ x in Metric.ball x₀ r,
            ‖modifiedHomogFracIntegral Ω α f x -
              ⨍ y in Metric.ball x₀ r, modifiedHomogFracIntegral Ω α f y ∂volume‖ₑ ^ ℓ
            ∂volume) ^ (1 / ℓ) / W
        ≤ (ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
              ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume +
            ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r) / W :=
          ENNReal.div_le_div_right (hosc_mod x₀ hr) W
      _ = ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              ((volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
                (∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume) / W) +
            ENNReal.ofReal C_ker * (dyadicTailSum α β s Ω f x₀ r / W) := by
          simp only [hdiv_add, ENNReal.div_eq_inv_mul]; ring
      _ ≤ (ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) * ENNReal.ofReal C_III +
              ENNReal.ofReal C_ker * ENNReal.ofReal C_IV) * M_f := by
          have h1 := mul_le_mul_right (hIII f hf x₀ hr) (ENNReal.ofReal C_loc *
            eLpNorm Ω s (sphereMeasure n))
          have h2 := mul_le_mul_right (hIV f hf x₀ hr) (ENNReal.ofReal C_ker)
          calc _ ≤ ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
                    (ENNReal.ofReal C_III * M_f) +
                  ENNReal.ofReal C_ker * (ENNReal.ofReal C_IV * M_f) := add_le_add h1 h2
            _ = _ := by ring
      _ ≤ ENNReal.ofReal C * M_f := mul_le_mul_left hC_eq _
  exact ⟨hae_int, memWeightedCampanato_iff.mpr ⟨hloc_mod,
    hsem_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩, hsem_le⟩

/-- Bounded-support boundedness of the unmodified homogeneous fractional integral operator
$T_{\Omega,\alpha}$ from $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ to
$\mathcal{C}^{\gamma_*,\ell}(\omega^q)$: for every
$f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ vanishing outside some ball $B(0, R_0)$,
$T_{\Omega,\alpha} f$ is well-defined a.e., belongs to $\mathcal{C}^{\gamma_*,\ell}(\omega^q)$,
and satisfies
$\|T_{\Omega,\alpha} f\|_{\mathcal{C}^{\gamma_*,\ell}(\omega^q)} \le
C \|f\|_{\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)}$ with a constant $C > 0$ independent of $f$
and $R_0$. This formulation omits the redundant upper bound $\alpha < 1 + n / p$ and the unused
upper bound $\kappa < 1$. -/
theorem homogFracIntegral_memWeightedCampanato_of_support {n : ℕ} {α β ℓ p q κ : ℝ} {s : ℝ≥0∞}
    {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hs'p : s.conjExponent.toReal ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hκ : p / q < κ)
    (hτγ : (if s.conjExponent.toReal < p then
        1 + (q / s.conjExponent.toReal) / (p / s.conjExponent.toReal).conjExponent else 1) *
      (α - (1 - κ) * (n : ℝ) / p) < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s.conjExponent.toReal) (q / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) {R₀ : ℝ},
      (∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀, f y = 0) →
      MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f →
        (∀ᵐ x ∂volume,
          Integrable (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) volume) ∧
        MemWeightedCampanato (α - (1 - κ) * (n : ℝ) / p) ℓ (fun x ↦ ω x ^ q)
          (homogFracIntegral Ω α f) ∧
        weightedCampanatoSeminorm (α - (1 - κ) * (n : ℝ) / p) ℓ (fun x ↦ ω x ^ q)
          (homogFracIntegral Ω α f) ≤
          ENNReal.ofReal C *
            weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f := by
  have hn : 1 ≤ n := by exact_mod_cast Nat.cast_pos.mp (hα0.trans hαn)
  obtain ⟨hs_gt1, hs'1⟩ := sobolev_conj_gt_one_and_s'_ge_one hα0 hαn hs
  let s' : ℝ := s.conjExponent.toReal
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have hωq : IsWeight (fun x ↦ ω x ^ q) :=
    (isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA).2.1
  obtain ⟨C, hC, hmain⟩ :=
    modifiedHomogFracIntegral_memWeightedCampanato hα0 hαn hℓ1 hℓn hs hβ0 hβ1 hs'p hpnα hq hκ
      hτγ hΩ hω hA
  refine ⟨C, hC, fun f {R₀} hsupp hf ↦ ?_⟩
  obtain ⟨hae_mod, hmem_mod, hsem_mod⟩ := hmain f hf
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_ball : eLpNorm f (ENNReal.ofReal s')
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)) < ∞ := by
    have hball := eLpNorm_ball_le_of_isMuckenhouptWheeden hα0 hαn hs'1 hs'p hpnα hq hω hA hf
      0 hR₁_pos
    have hA_lt :
        muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
    have hν_pos : 0 < weightMeasure (fun x ↦ ω x ^ q) (Metric.ball 0 R₁) :=
      weightMeasure_ball_pos hn hωq 0 hR₁_pos
    have hν_top : weightMeasure (fun x ↦ ω x ^ q) (Metric.ball 0 R₁) < ∞ :=
      weightMeasure_ball_lt_top hωq 0 R₁
    have hν_pow : (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball 0 R₁)) ^ (κ / p - 1 / q) < ∞ :=
      (ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne).lt_top
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hvol_pos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁) ≠ 0 :=
      (measure_ball_pos volume 0 hR₁_pos).ne'
    have hvol_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁) ≠ ∞ :=
      measure_ball_lt_top.ne
    have hvol_pow :
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)) ^ (1 / s' - α / (n : ℝ)) < ∞ :=
      (ENNReal.rpow_ne_top_of_ne_zero hvol_pos hvol_top).lt_top
    exact hball.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA_lt hf.2) hν_pow) hvol_pow)
  obtain ⟨hae_T, c, hae_eq⟩ :=
    homogFracIntegral_ae_eq_modified_add_const hα0 hαn hs_gt1 hΩ.1 hΩ.2.1
      hf.1.aestronglyMeasurable hsupp hf_ball hae_mod
  obtain ⟨hloc_T, hsem_eq⟩ :=
    memWeightedCampanato_and_seminorm_of_ae_eq_add_const (α - (1 - κ) * (n : ℝ) / p)
      (zero_lt_one.trans_le hℓ1) (fun x ↦ ω x ^ q) hmem_mod.1 c hae_eq
  exact ⟨hae_T, memWeightedCampanato_iff.mpr ⟨hloc_T, hsem_eq ▸ hmem_mod.2⟩, hsem_eq ▸ hsem_mod⟩

end Papers.arxiv_2510_00426

end
