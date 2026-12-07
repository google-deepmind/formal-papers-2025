module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19743.Basic

import PaperLib.Algebra.GeneralisedGaussKuzmin.Entropy
import PaperLib.Algebra.GeneralisedGaussKuzmin.Levy

/-!
# Superoptimal Continued Fractions from Induced Nakada Systems

Formalizes Section 2.4 of S. Sanderson, *Superoptimal continued fractions* (`arXiv:2508.19743v2`):

1. **Approximation-coefficient function (`approxFunc`)**: defines `g(x, y) = y / (1 + x * y)` on
   `ℝ × ℝ` with its evaluation, range, continuity, and Borel measurability API.
2. **Approximation coefficients along Nakada orbits**: proves
   `Real.approxCoeff x (p_{n - 1} / q_{n - 1}) = approxFunc (nakadaMap^[n] (x, 0))` under the sharp
   nonvanishing-orbit guard `∀ k < n, gaussMap^[k] x ≠ 0`, derives the irrational convergent
   corollaries, and evaluates `Real.approxCoeff x ((inducedContraction Δ x).convs k)` along
   `inducedOrbit Δ (x, 0) (k + 1)`.
3. **Main superoptimality theorem**: proves that for every `C > 0` and `nakadaMeasure`-continuity
   set `Δ` satisfying `Δ ⊆ approxFunc ⁻¹' Icc 0 ε` and `0 < nakadaMeasure.real Δ ≤ 1 / C`,
   Lebesgue-almost every `x ∈ (0, 1)` enters `Δ` infinitely often and admits an
   `(ε, C)`-superoptimal induced contraction `inducedContraction Δ x`.
4. **Lévy growth and error rates for induced contractions**: proves that for every
   `nakadaMeasure`-continuity set `Δ` of positive measure and Lebesgue-almost every `x ∈ (0, 1)`,
   `Real.log ((inducedContraction Δ x).convs k).den / k → (1 / 2) * h(𝒢_Δ)`
   (`= π ^ 2 / (12 * log 2 * ν̄_G(Δ))`) and
   `Real.log |x - (inducedContraction Δ x).convs k| / k → -h(𝒢_Δ)`
   (`= -(π ^ 2 / (6 * log 2 * ν̄_G(Δ)))`), directly in terms of `kolmogorovSinaiEntropy`.
5. **Witnesses**: verifies all main-theorem and Lévy-rate hypotheses jointly on the jump strip
   `[0, 1) × [0, 1 / 2]` (`ε = 1 / 2`, `C = log 2 / log (3 / 2)`), and demonstrates sharpness of
   the nonvanishing-orbit guard at `x = 1 / 2`, `n = 2`.

## Main declarations

- **Approximation function**: `approxFunc`, `approxFunc_def`,
  `approxFunc_zero_right`, `approxFunc_zero_left`,
  `approxFunc_nonneg`, `approxFunc_le_snd`,
  `approxFunc_le_one`, `approxFunc_mem_Icc`,
  `continuousOn_approxFunc`, `measurable_approxFunc`.
- **Orbit approximation identities**:
  `approxCoeff_eq_approxFunc_iterate_nakadaMap`,
  `approxCoeff_eq_approxFunc_iterate_nakadaMap_of_irrational`,
  `approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap`,
  `approxCoeff_inducedContraction_convs`.
- **Main superoptimality theorem & Lévy-rate corollaries**:
  `ae_isSuperoptimal_inducedContraction`,
  `ae_tendsto_log_cfDenSeq_and_error_entropy`,
  `ae_tendsto_log_inducedContraction_den_and_error`,
  `ae_tendsto_log_inducedContraction_den_and_error_entropy`.
- **Witnesses**: `halfStrip_superoptimal_witness`,
  `approxCoeff_half_guard_witness`.

## Source correspondence

From `superoptimal_continued_fractions.tex`
(`\label{Superoptimal continued fractions}`):

- `\label{g}`: `approxFunc`, `approxFunc_mem_Icc`,
  `continuousOn_approxFunc`, `measurable_approxFunc`.
- `\label{Theta_and_g}`: `approxCoeff_eq_approxFunc_iterate_nakadaMap`,
  `approxCoeff_eq_approxFunc_iterate_nakadaMap_of_irrational`,
  `approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap`,
  `approxCoeff_inducedContraction_convs`.
- `\label{eps_C_so_thm}`: `ae_isSuperoptimal_inducedContraction`.
- `\eqref{levy1}`, `\eqref{levy2}`: `ae_tendsto_log_cfDenSeq_and_error_entropy`.
- Unnumbered Lévy-rate corollary (lines 379–388):
  `ae_tendsto_log_inducedContraction_den_and_error_entropy`,
  `ae_tendsto_log_inducedContraction_den_and_error`.
-/

@[expose] public section

open Filter Function GenContFract MeasureTheory Set Topology

namespace Papers.arxiv_2508_19743

/-! ### 1. The Approximation-Coefficient Function `g(x, y) = y / (1 + x * y)` -/

section ApproxFunc

/-- The approximation-coefficient function `g(x, y) = y / (1 + x * y)` on `ℝ × ℝ`
(totalized to `0` where `1 + x * y = 0`). -/
noncomputable def approxFunc (z : ℝ × ℝ) : ℝ := z.2 / (1 + z.1 * z.2)

/-- Definitional unfolding of `approxFunc`. -/
theorem approxFunc_def (z : ℝ × ℝ) : approxFunc z = z.2 / (1 + z.1 * z.2) := rfl

@[simp, grind =]
theorem approxFunc_zero_right (x : ℝ) : approxFunc (x, 0) = 0 := by simp [approxFunc_def]

@[simp, grind =]
theorem approxFunc_zero_left (y : ℝ) : approxFunc (0, y) = y := by simp [approxFunc_def]

/-- Nonnegativity of `approxFunc` on the first quadrant `{0 ≤ x, 0 ≤ y}`. -/
theorem approxFunc_nonneg {z : ℝ × ℝ} (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) : 0 ≤ approxFunc z := by
  rw [approxFunc_def]; exact div_nonneg hy (by nlinarith)

/-- Upper bound `approxFunc z ≤ z.2` on the first quadrant `{0 ≤ x, 0 ≤ y}`. -/
theorem approxFunc_le_snd {z : ℝ × ℝ} (hx : 0 ≤ z.1) (hy : 0 ≤ z.2) : approxFunc z ≤ z.2 := by
  rw [approxFunc_def]; exact div_le_self hy (by nlinarith)

/-- Unit upper bound `approxFunc z ≤ 1` on `nakadaDomain`. -/
theorem approxFunc_le_one {z : ℝ × ℝ} (hz : z ∈ nakadaDomain) : approxFunc z ≤ 1 :=
  (approxFunc_le_snd hz.1.1 hz.2.1).trans hz.2.2

/-- Range inclusion `approxFunc z ∈ [0, 1]` for every `z ∈ nakadaDomain`. -/
theorem approxFunc_mem_Icc {z : ℝ × ℝ} (hz : z ∈ nakadaDomain) : approxFunc z ∈ Icc (0 : ℝ) 1 :=
  ⟨approxFunc_nonneg hz.1.1 hz.2.1, approxFunc_le_one hz⟩

/-- Continuity of `approxFunc` on the compact unit square `[0, 1] × [0, 1]`. -/
theorem continuousOn_approxFunc : ContinuousOn approxFunc (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [funext approxFunc_def]
  exact continuous_snd.continuousOn.div
    (continuousOn_const.add (continuous_fst.continuousOn.mul continuous_snd.continuousOn))
    fun z hz ↦ by nlinarith [hz.1.1, hz.2.1]

/-- Global Borel measurability of `approxFunc`. -/
theorem measurable_approxFunc : Measurable approxFunc := by
  rw [funext approxFunc_def]
  exact measurable_snd.div (measurable_const.add (measurable_fst.mul measurable_snd))

end ApproxFunc

/-! ### 2. Approximation Coefficients Along Nakada and Induced Orbits -/

section OrbitApproximation

private lemma one_le_cfDigit_of_orbit_ne_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hgz : ∀ k < n, gaussMap^[k] x ≠ 0) : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j := by
  intro j hj1 hjn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [one_le_cfDigit_succ_iff hx k]
  exact lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 (Ne.symm (hgz k (by omega)))

/-- **Approximation coefficient along Nakada iterates**: for `x ∈ [0, 1)`, `1 ≤ n`, and
`gaussMap^[k] x ≠ 0` for all `k < n`, the approximation coefficient of the `(n - 1)`-th
convergent `p_{n - 1} / q_{n - 1}` equals `approxFunc (nakadaMap^[n] (x, 0))`. -/
theorem approxCoeff_eq_approxFunc_iterate_nakadaMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (hgz : ∀ k < n, gaussMap^[k] x ≠ 0) :
    Real.approxCoeff x ((cfNumSeqInt 0 (cfDigit x) (n - 1) : ℚ) / cfDenSeq (cfDigit x) (n - 1)) =
      approxFunc (nakadaMap^[n] (x, 0)) := by
  have hd := one_le_cfDigit_of_orbit_ne_zero hx hgz
  have hnum_eq (m : ℕ) : cfNumSeqInt 0 (cfDigit x) m = (cfNumSeq (cfDigit x) m : ℤ) := by
    rw [show (0 : ℤ) = (cfDigit x 0 : ℤ) by simp, cfNumSeqInt_natCast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hq_prev_nat : 0 < cfDenSeq (cfDigit x) m :=
    cfDenSeq_pos fun j hj1 hjn ↦ hd j hj1 (by omega)
  have hq_prev : (0 : ℝ) < cfDenSeq (cfDigit x) m := Nat.cast_pos.mpr hq_prev_nat
  have hq_pos : (0 : ℝ) < cfDenSeq (cfDigit x) (m + 1) := Nat.cast_pos.mpr (cfDenSeq_pos hd)
  have hxn_nn : 0 ≤ gaussMap^[m + 1] x := (iterate_gaussMap_mem_Ico hx (m + 1)).1
  have hden_pos :
      0 < (cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x * cfDenSeq (cfDigit x) m := by
    nlinarith
  have hmob := eq_mobius_gaussMap hx (n := m + 1) (by omega) hd
  rw [Nat.add_sub_cancel] at hmob
  have hcas : (cfNumSeq (cfDigit x) m : ℝ) * cfDenSeq (cfDigit x) (m + 1) -
      (cfNumSeq (cfDigit x) (m + 1) : ℝ) * cfDenSeq (cfDigit x) m = (-1 : ℝ) ^ (m + 1) := by
    have h0 := cfNumSeqInt_mul_cfDenSeq_sub 0 (cfDigit x) m
    rw [hnum_eq m, hnum_eq (m + 1)] at h0; exact_mod_cast h0
  have hdiff : x - (cfNumSeq (cfDigit x) m : ℝ) / cfDenSeq (cfDigit x) m =
      -((-1 : ℝ) ^ (m + 1)) /
        (((cfDenSeq (cfDigit x) (m + 1) : ℝ) + gaussMap^[m + 1] x * cfDenSeq (cfDigit x) m) *
          cfDenSeq (cfDigit x) m) := by
    rw [congrArg (· - _) hmob]; field_simp [hq_prev.ne', hden_pos.ne']; linear_combination -hcas
  rw [Real.approxCoeff_cfConvergent_eq x 0 (cfDigit x) hq_prev_nat, hnum_eq m, Int.cast_natCast,
    hdiff, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hden_pos hq_prev), approxFunc_def, iterate_nakadaMap_fst,
    iterate_nakadaMap_zero_snd_eq_div hx (n := m + 1) (by omega) hgz, Nat.add_sub_cancel]
  have hden2 :
      (1 : ℝ) + gaussMap^[m + 1] x *
        ((cfDenSeq (cfDigit x) m : ℝ) / cfDenSeq (cfDigit x) (m + 1)) ≠ 0 := by positivity
  field_simp [hq_prev.ne', hq_pos.ne', hden_pos.ne', hden2]

/-- Irrational specialization of `approxCoeff_eq_approxFunc_iterate_nakadaMap`: for every
irrational `x ∈ (0, 1)` and `1 ≤ n`, the nonvanishing-orbit guard holds automatically. -/
theorem approxCoeff_eq_approxFunc_iterate_nakadaMap_of_irrational {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    Real.approxCoeff x ((cfNumSeqInt 0 (cfDigit x) (n - 1) : ℚ) / cfDenSeq (cfDigit x) (n - 1)) =
      approxFunc (nakadaMap^[n] (x, 0)) := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  refine approxCoeff_eq_approxFunc_iterate_nakadaMap hx_ico hn fun k _ ↦ ?_
  simpa [Int.fract_eq_self.mpr hx_ico] using Irrational.iterate_gaussMap_fract_ne_zero hx_irr k

/-- Approximation coefficient of the `(n - 1)`-th regular convergent `x.convergent (n - 1)` in terms
of `approxFunc (nakadaMap^[n] (x, 0))` for irrational `x ∈ (0, 1)` and `1 ≤ n`. -/
theorem approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    Real.approxCoeff x (x.convergent (n - 1)) = approxFunc (nakadaMap^[n] (x, 0)) := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num [hx.1.le], by norm_num [hx.2]⟩
  rw [convergent_eq_cfNumSeqInt_div_cfDenSeq hx_irr, Int.fract_eq_self.mpr hx_ico, hfl]
  exact approxCoeff_eq_approxFunc_iterate_nakadaMap_of_irrational hx hx_irr hn

/-- Approximation coefficient of the `k`-th convergent of `inducedContraction Δ x` evaluated along
the induced orbit: `Real.approxCoeff x ((inducedContraction Δ x).convs k) = approxFunc (z_{k+1}^Δ)`.
-/
theorem approxCoeff_inducedContraction_convs {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    Real.approxCoeff x ((inducedContraction Δ x).convs k) =
      approxFunc (inducedOrbit Δ (x, 0) (k + 1)) := by
  rw [inducedContraction_convs hx_irr hinf k, inducedIndex_def,
    approxCoeff_convergent_eq_approxFunc_iterate_nakadaMap hx hx_irr
      (one_le_hitTimeSum_toNat_succ hinf k),
    inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf (k + 1)]

end OrbitApproximation

/-! ### 3. Superoptimality Theorem and Lévy-Rate Corollary -/

section MainTheorems

private lemma ae_mem_Ioo_irrational :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x := by
  have hrat : (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | ¬ Irrational x} = 0 := by
    have hsub : {x : ℝ | ¬ Irrational x} ⊆ Set.range (Rat.cast : ℚ → ℝ) := fun x hx ↦ by
      by_contra hnr; exact hx hnr
    refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ?_)
    exact (Measure.restrict_apply_le _ _).trans_eq ((Set.countable_range _).measure_zero volume)
  exact (ae_restrict_mem measurableSet_Ioo).and (ae_iff.mpr hrat)

private lemma entersInfinitelyOften_of_forall_hitTimeSum_ne_top {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hfin : ∀ n : ℕ, hitTimeSum Δ z n ≠ ⊤) : EntersInfinitelyOften Δ z := by
  have hstep : ∀ n : ℕ,
      inducedOrbit Δ z n = nakadaMap^[(hitTimeSum Δ z n).toNat] z ∧
        n ≤ (hitTimeSum Δ z n).toNat ∧
        (1 ≤ n → nakadaMap^[(hitTimeSum Δ z n).toNat] z ∈ Δ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨hiter, hle, _⟩
      have hfr_ne : hittingTime Δ (inducedOrbit Δ z n) ≠ ⊤ := fun htop ↦
        hfin (n + 1) (by rw [hitTimeSum_succ, htop, add_top])
      set d := (hittingTime Δ (inducedOrbit Δ z n)).toNat
      have hd_eq : hittingTime Δ (inducedOrbit Δ z n) = (d : ℕ∞) := (ENat.natCast_toNat hfr_ne).symm
      have htoNat : (hitTimeSum Δ z (n + 1)).toNat = (hitTimeSum Δ z n).toNat + d := by
        conv_lhs =>
          rw [hitTimeSum_succ, ← ENat.natCast_toNat (hfin n), hd_eq, ← Nat.cast_add,
            ENat.toNat_natCast]
      have hiter_succ :
          inducedOrbit Δ z (n + 1) = nakadaMap^[(hitTimeSum Δ z (n + 1)).toNat] z := by
        rw [inducedOrbit_succ, inducedNakadaMap_of_hittingTime_eq_nat hd_eq, hiter,
          ← Function.iterate_add_apply, add_comm, htoNat]
      refine ⟨hiter_succ, by have := (hittingTime_eq_nat_iff.mp hd_eq).1; omega, fun _ ↦ ?_⟩
      rw [← hiter_succ, inducedOrbit_succ, inducedNakadaMap_of_hittingTime_eq_nat hd_eq]
      exact (hittingTime_eq_nat_iff.mp hd_eq).2.1
  intro M
  obtain ⟨_, hle, hmem⟩ := hstep (M + 1)
  exact ⟨(hitTimeSum Δ z (M + 1)).toNat, by omega, hmem (Nat.succ_pos M)⟩

private lemma tendsto_inducedIndex_div_of_hitTimeSum {Δ : Set (ℝ × ℝ)} {x L : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0))
    (hlim : Tendsto (fun n : ℕ ↦ ((hitTimeSum Δ (x, 0) n).toNat : ℝ) / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ (inducedIndex Δ x k : ℝ) / (k : ℝ)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk_ne]
  have hsub := ((hlim.comp (tendsto_add_atTop_nat 1)).mul hratio).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [mul_one, sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  dsimp only [Function.comp_apply]
  rw [inducedIndex_def, Nat.cast_sub (one_le_hitTimeSum_toNat_succ hinf k), Nat.cast_one]
  field_simp [hk_ne, hk1_ne]

private lemma ae_inducedIndex_div_tendsto {Δ : Set (ℝ × ℝ)}
    (hΔ_fr : nakadaMeasure (frontier Δ) = 0) (hΔ_pos : 0 < nakadaMeasure.real Δ) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x ∧ EntersInfinitelyOften Δ (x, 0) ∧
        Tendsto (fun k : ℕ ↦ (inducedIndex Δ x k : ℝ) / (k : ℝ)) atTop
          (𝓝 (nakadaMeasure.real Δ)⁻¹) := by
  have hret_ae := ae_volume_Ioo_iff_ae_volume_Ico.mpr ae_tendsto_nakadaReturnTimeSum_div
  filter_upwards [ae_mem_Ioo_irrational, hret_ae] with x ⟨hx, hx_irr⟩ hret
  obtain ⟨hfin_raw, hlim_raw⟩ := hret Δ hΔ_pos hΔ_fr
  have hinf : EntersInfinitelyOften Δ (x, 0) :=
    entersInfinitelyOften_of_forall_hitTimeSum_ne_top fun n ↦
      (hitTimeSum_def Δ (x, 0) n).symm ▸ hfin_raw n
  exact ⟨hx, hx_irr, hinf,
    tendsto_inducedIndex_div_of_hitTimeSum hinf (by simpa only [hitTimeSum_def] using hlim_raw)⟩

/-- **Main superoptimality theorem**: for every `C > 0` and every `nakadaMeasure`-continuity set
`Δ : Set (ℝ × ℝ)` satisfying `Δ ⊆ approxFunc ⁻¹' Icc 0 ε` and
`0 < nakadaMeasure.real Δ ≤ 1 / C`, Lebesgue-almost every `x ∈ (0, 1)` enters `Δ` infinitely often
under `nakadaMap` and has an `(ε, C)`-superoptimal induced contraction `inducedContraction Δ x`. -/
theorem ae_isSuperoptimal_inducedContraction {ε C : ℝ} (hC : 0 < C) {Δ : Set (ℝ × ℝ)}
    (hΔ_fr : nakadaMeasure (frontier Δ) = 0) (hΔ_sub : Δ ⊆ approxFunc ⁻¹' Icc 0 ε)
    (hΔ_pos : 0 < nakadaMeasure.real Δ) (hΔ_le : nakadaMeasure.real Δ ≤ 1 / C) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      EntersInfinitelyOften Δ (x, 0) ∧ IsSuperoptimal ε C x (inducedContraction Δ x) := by
  filter_upwards [ae_inducedIndex_div_tendsto hΔ_fr hΔ_pos] with x ⟨hx, hx_irr, hinf, hlim_idx⟩
  have hlim_rcf :
      Tendsto (fun k : ℕ ↦ (rcfDenIndex x ((inducedContraction Δ x).convs k).den : ℝ) / (k : ℝ))
        atTop (𝓝 (nakadaMeasure.real Δ)⁻¹) := by
    refine hlim_idx.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [inducedContraction_convs_den hx_irr hinf k,
      rcfDenIndex_cfDenSeq_eq hx_irr (hk.trans (le_inducedIndex hinf k))]
  have happrox : ∀ k : ℕ, Real.approxCoeff x ((inducedContraction Δ x).convs k) ≤ ε := fun k ↦ by
    rw [approxCoeff_inducedContraction_convs hx hx_irr hinf k]
    exact (hΔ_sub (inducedOrbit_succ_mem hinf k)).2
  have hC_le : C ≤ (nakadaMeasure.real Δ)⁻¹ :=
    (le_inv_comm₀ hΔ_pos hC).mp (by simpa only [one_div] using hΔ_le)
  exact ⟨hinf, isSuperoptimal_of_tendsto (isGcfExpansion_inducedContraction hx_irr hinf) happrox
    hlim_rcf hC_le⟩

/-- **Lévy growth and error rates for induced contractions**: for every `nakadaMeasure`-continuity
set `Δ : Set (ℝ × ℝ)` with `0 < nakadaMeasure.real Δ` and Lebesgue-almost every `x ∈ (0, 1)`, the
orbit of `(x, 0)` enters `Δ` infinitely often and the convergents of `inducedContraction Δ x`
satisfy `Real.log ((inducedContraction Δ x).convs k).den / k → π ^ 2 / (12 * log 2 * ν̄_G(Δ))` and
`Real.log |x - (inducedContraction Δ x).convs k| / k → -(π ^ 2 / (6 * log 2 * ν̄_G(Δ)))`. -/
theorem ae_tendsto_log_inducedContraction_den_and_error {Δ : Set (ℝ × ℝ)}
    (hΔ_fr : nakadaMeasure (frontier Δ) = 0) (hΔ_pos : 0 < nakadaMeasure.real Δ) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      EntersInfinitelyOften Δ (x, 0) ∧
        Tendsto (fun k : ℕ ↦ Real.log (((inducedContraction Δ x).convs k).den : ℝ) / (k : ℝ))
          atTop (𝓝 (Real.pi ^ 2 / (12 * Real.log 2 * nakadaMeasure.real Δ))) ∧
        Tendsto (fun k : ℕ ↦ Real.log |x - ((inducedContraction Δ x).convs k : ℝ)| / (k : ℝ))
          atTop (𝓝 (-(Real.pi ^ 2 / (6 * Real.log 2 * nakadaMeasure.real Δ)))) := by
  filter_upwards [ae_inducedIndex_div_tendsto hΔ_fr hΔ_pos, ae_tendsto_log_cfDenSeq_div_Ioo,
    ae_tendsto_log_abs_sub_convergent_div_Ioo] with x ⟨hx, hx_irr, hinf, hidx_div⟩ hlevy1 hlevy2
  have hidx_top : Tendsto (inducedIndex Δ x) atTop atTop :=
    (strictMono_inducedIndex hinf).tendsto_atTop
  have hx_fr : Int.fract x = x := Int.fract_eq_self.mpr (Ioo_subset_Ico_self hx)
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num [hx.1.le], by norm_num [hx.2]⟩
  have hidx_ne {k : ℕ} (hk : 1 ≤ k) : (inducedIndex Δ x k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hk.trans (le_inducedIndex hinf k)))
  refine ⟨hinf, ?_, ?_⟩
  · have hmul := (hlevy1.comp hidx_top).mul hidx_div
    rw [show Real.pi ^ 2 / (12 * Real.log 2) * (nakadaMeasure.real Δ)⁻¹ =
        Real.pi ^ 2 / (12 * Real.log 2 * nakadaMeasure.real Δ) by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_apply]
    rw [inducedContraction_convs_den hx_irr hinf k, hx_fr, div_mul_div_cancel₀ (hidx_ne hk)]
  · have hmul := (hlevy2.comp hidx_top).mul hidx_div
    rw [show -(Real.pi ^ 2 / (6 * Real.log 2)) * (nakadaMeasure.real Δ)⁻¹ =
        -(Real.pi ^ 2 / (6 * Real.log 2 * nakadaMeasure.real Δ)) by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hconv_eq :
        ((inducedContraction Δ x).convs k : ℝ) =
          (cfNumSeq (cfDigit x) (inducedIndex Δ x k) : ℝ) /
            cfDenSeq (cfDigit x) (inducedIndex Δ x k) := by
      rw [inducedContraction_convs hx_irr hinf k, convergent_eq_cfNumSeqInt_div_cfDenSeq hx_irr,
        hx_fr, hfl, show (0 : ℤ) = (cfDigit x 0 : ℤ) by simp, cfNumSeqInt_natCast]
      push_cast; rfl
    dsimp only [Function.comp_apply]
    rw [hconv_eq, div_mul_div_cancel₀ (hidx_ne hk)]

/-- Metric-entropy form of Lévy's First and Second Theorems for the regular continued-fraction
expansion of Lebesgue-almost every `x ∈ (0, 1)`:
`Real.log q_n / n → (1 / 2) * h(G, ν_G)` and `Real.log |x - p_n / q_n| / n → -h(G, ν_G)`. -/
theorem ae_tendsto_log_cfDenSeq_and_error_entropy :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ Real.log (cfDenSeq (cfDigit x) n : ℝ) / (n : ℝ)) atTop
          (𝓝 ((1 / 2) * (kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal)) ∧
        Tendsto (fun n : ℕ ↦
            Real.log |x - (cfNumSeq (cfDigit x) n : ℝ) / cfDenSeq (cfDigit x) n| / (n : ℝ))
          atTop (𝓝 (-(kolmogorovSinaiEntropy gaussMap gaussMeasure).toReal)) := by
  have h1 := ae_volume_Ioo_iff_ae_volume_Ico.mpr ae_tendsto_log_cfDenSeq_div_eq_half_entropy
  have h2 :=
    ae_volume_Ioo_iff_ae_volume_Ico.mpr ae_tendsto_log_abs_sub_convergent_div_eq_neg_entropy
  filter_upwards [h1, h2] with x hx1 hx2
  exact ⟨hx1, hx2⟩

/-- Metric-entropy form of the Lévy growth and error rates for induced contractions: for every
`nakadaMeasure`-continuity set `Δ : Set (ℝ × ℝ)` with `0 < nakadaMeasure.real Δ` and
Lebesgue-almost every `x ∈ (0, 1)`, the orbit of `(x, 0)` enters `Δ` infinitely often and the
convergents of `inducedContraction Δ x` satisfy
`Real.log ((inducedContraction Δ x).convs k).den / k → (1 / 2) * h(𝒢_Δ, ν̄_Δ)` and
`Real.log |x - (inducedContraction Δ x).convs k| / k → -h(𝒢_Δ, ν̄_Δ)`. -/
theorem ae_tendsto_log_inducedContraction_den_and_error_entropy {Δ : Set (ℝ × ℝ)}
    (hΔ_meas : MeasurableSet Δ) (hΔ_fr : nakadaMeasure (frontier Δ) = 0)
    (hΔ_pos : 0 < nakadaMeasure.real Δ) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      EntersInfinitelyOften Δ (x, 0) ∧
        Tendsto (fun k : ℕ ↦ Real.log (((inducedContraction Δ x).convs k).den : ℝ) / (k : ℝ))
          atTop
          (𝓝 ((1 / 2) *
            (kolmogorovSinaiEntropy (inducedNakadaMap Δ) (inducedNakadaMeasure Δ)).toReal)) ∧
        Tendsto (fun k : ℕ ↦ Real.log |x - ((inducedContraction Δ x).convs k : ℝ)| / (k : ℝ))
          atTop
          (𝓝 (-(kolmogorovSinaiEntropy (inducedNakadaMap Δ)
            (inducedNakadaMeasure Δ)).toReal)) := by
  have h_ent := kolmogorovSinaiEntropy_inducedNakadaMap_toReal hΔ_meas hΔ_pos
  have hhalf :
      (1 / 2 : ℝ) * (kolmogorovSinaiEntropy (inducedNakadaMap Δ) (inducedNakadaMeasure Δ)).toReal =
        Real.pi ^ 2 / (12 * Real.log 2 * nakadaMeasure.real Δ) := by
    rw [h_ent]; ring
  have hneg :
      -(kolmogorovSinaiEntropy (inducedNakadaMap Δ) (inducedNakadaMeasure Δ)).toReal =
        -(Real.pi ^ 2 / (6 * Real.log 2 * nakadaMeasure.real Δ)) := by
    rw [h_ent]
  rw [hhalf, hneg]
  exact ae_tendsto_log_inducedContraction_den_and_error hΔ_fr hΔ_pos

end MainTheorems

/-! ### 4. Domain-Authentic Non-Vacuity and Guard-Sharpness Witnesses -/

section Witnesses

/-- **Joint intended-domain non-vacuity witness**: the jump strip
`Δ = [0, 1) × [0, 1 / 2]` satisfies every hypothesis of `ae_isSuperoptimal_inducedContraction`
and `ae_tendsto_log_inducedContraction_den_and_error` with `ε = 1 / 2` and
`C = Real.log 2 / Real.log (3 / 2)`, producing `(1 / 2, log 2 / log (3 / 2))`-superoptimal
induced contractions with Lévy rates `π ^ 2 / (12 * log (3 / 2))` and
`-(π ^ 2 / (6 * log (3 / 2)))` for Lebesgue-almost every `x ∈ (0, 1)`. -/
theorem halfStrip_superoptimal_witness :
    let Δ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)
    let C : ℝ := Real.log 2 / Real.log (3 / 2)
    0 < C ∧
      nakadaMeasure (frontier Δ) = 0 ∧
      Δ ⊆ approxFunc ⁻¹' Icc 0 (1 / 2) ∧
      nakadaMeasure.real Δ = Real.log (3 / 2) / Real.log 2 ∧
      0 < nakadaMeasure.real Δ ∧
      nakadaMeasure.real Δ ≤ 1 / C ∧
      (∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        EntersInfinitelyOften Δ (x, 0) ∧
          IsSuperoptimal (1 / 2) C x (inducedContraction Δ x) ∧
          Tendsto (fun k : ℕ ↦ Real.log (((inducedContraction Δ x).convs k).den : ℝ) / (k : ℝ))
            atTop (𝓝 (Real.pi ^ 2 / (12 * Real.log (3 / 2)))) ∧
          Tendsto (fun k : ℕ ↦ Real.log |x - ((inducedContraction Δ x).convs k : ℝ)| / (k : ℝ))
            atTop (𝓝 (-(Real.pi ^ 2 / (6 * Real.log (3 / 2)))))) := by
  set Δ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)
  set C : ℝ := Real.log 2 / Real.log (3 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hC : 0 < C := div_pos hlog2 hlog32
  have hfr : nakadaMeasure (frontier Δ) = 0 := by
    rw [nakadaMeasure_eq_zero_iff]
    refine measure_mono_null inter_subset_left ?_
    rw [frontier_prod_eq, closure_Ico zero_lt_one.ne, isClosed_Icc.closure_eq,
      frontier_Ico zero_lt_one, frontier_Icc (by norm_num)]
    refine measure_union_null ?_ ?_ <;>
      rw [Measure.volume_eq_prod, Measure.prod_prod,
        ((Set.countable_singleton _).insert 0).measure_zero volume] <;> simp
  have hsub : Δ ⊆ approxFunc ⁻¹' Icc 0 (1 / 2) := fun z hz ↦
    ⟨approxFunc_nonneg hz.1.1 hz.2.1, (approxFunc_le_snd hz.1.1 hz.2.1).trans hz.2.2⟩
  have hmeas : nakadaMeasure.real Δ = Real.log (3 / 2) / Real.log 2 := by
    rw [nakadaMeasure_real_Ico_prod_Icc zero_le_one le_rfl (by norm_num) (by norm_num)]; norm_num
  have hpos : 0 < nakadaMeasure.real Δ := hmeas ▸ div_pos hlog32 hlog2
  have hle : nakadaMeasure.real Δ ≤ 1 / C := by rw [hmeas, one_div_div]
  have hrate1 : Real.pi ^ 2 / (12 * Real.log 2 * nakadaMeasure.real Δ) =
      Real.pi ^ 2 / (12 * Real.log (3 / 2)) := by rw [hmeas]; field_simp [hlog2.ne', hlog32.ne']
  have hrate2 : -(Real.pi ^ 2 / (6 * Real.log 2 * nakadaMeasure.real Δ)) =
      -(Real.pi ^ 2 / (6 * Real.log (3 / 2))) := by rw [hmeas]; field_simp [hlog2.ne', hlog32.ne']
  refine ⟨hC, hfr, hsub, hmeas, hpos, hle, ?_⟩
  filter_upwards [ae_isSuperoptimal_inducedContraction hC hfr hsub hpos hle,
    ae_tendsto_log_inducedContraction_den_and_error hfr hpos] with x ⟨hinf, hso⟩ ⟨_, hden, herr⟩
  exact ⟨hinf, hso, hrate1 ▸ hden, hrate2 ▸ herr⟩

/-- **Guard-sharpness witness at `x = 1 / 2`, `n = 2`**: dropping the nonvanishing-orbit guard
`∀ k < n, gaussMap^[k] x ≠ 0` in `approxCoeff_eq_approxFunc_iterate_nakadaMap` fails because
`Real.approxCoeff (1 / 2) (p_1 / q_1) = 0`, whereas `approxFunc (nakadaMap^[2] (1 / 2, 0)) = 1 / 2`.
-/
theorem approxCoeff_half_guard_witness :
    Real.approxCoeff (1 / 2 : ℝ)
        ((cfNumSeqInt 0 (cfDigit (1 / 2 : ℝ)) 1 : ℚ) / cfDenSeq (cfDigit (1 / 2 : ℝ)) 1) = 0 ∧
      approxFunc (nakadaMap^[2] ((1 / 2 : ℝ), 0)) = 1 / 2 ∧
      Real.approxCoeff (1 / 2 : ℝ)
          ((cfNumSeqInt 0 (cfDigit (1 / 2 : ℝ)) 1 : ℚ) / cfDenSeq (cfDigit (1 / 2 : ℝ)) 1) ≠
        approxFunc (nakadaMap^[2] ((1 / 2 : ℝ), 0)) := by
  have hgd : gaussDigit (1 / 2 : ℝ) = 2 := by
    rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]; norm_num
  have hgm : gaussMap (1 / 2 : ℝ) = 0 := by rw [gaussMap_eq_fract_inv]; norm_num
  have hd1 : cfDigit (1 / 2 : ℝ) 1 = 2 := by
    rw [cfDigit_succ, Function.iterate_zero_apply, hgd]; rfl
  have hlhs : Real.approxCoeff (1 / 2 : ℝ)
      ((cfNumSeqInt 0 (cfDigit (1 / 2 : ℝ)) 1 : ℚ) / cfDenSeq (cfDigit (1 / 2 : ℝ)) 1) = 0 := by
    rw [cfNumSeqInt_one, cfDenSeq_one, hd1]; norm_num [Real.approxCoeff_eq_zero_iff]
  have hrhs : approxFunc (nakadaMap^[2] ((1 / 2 : ℝ), 0)) = 1 / 2 := by
    rw [Function.iterate_succ_apply, Function.iterate_one,
      nakadaMap_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0), hgm, hgd, nakadaMap_zero_left,
      approxFunc_zero_left]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end Witnesses

end Papers.arxiv_2508_19743
