module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagna Wiśniewska, "Two-boost problem for
   the Newtonian potential at the infinity", arXiv:2512.13373v2,
   https://arxiv.org/abs/2512.13373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Geometry.SymplecticFloer.LagrangianRabinowitz
public import Papers.arxiv_2512_13373.CompactPerturbation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial Confinement and Existence of Reeb Chords (`arXiv:2512.13373v2`, Section 2.2 & Section 1)

This module proves the absence of radial maxima in `T*(B(R₂) \ B(R₁))` under the high-energy
condition (`Lemma 2.8`), establishes the critical-point comparison between `H₀ - h` (`h ∈ ℋ`) and
`H - c` (`Proposition 1.2`), and deduces the existence of radially confined Hamiltonian Reeb
chords for `H = H₀ - V` (`Theorem 1.1`), handling `q₀ ≠ q₁` via
`RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne` and `q₀ = q₁` via constant chords
`η = 0`.

## Main declarations

* `Papers.arxiv_2512_13373.lem_noMax`: absence of radial maxima in `T*(B(R₂) \ B(R₁))` under
  the high-energy condition (`Lemma 2.8`).
* `Papers.arxiv_2512_13373.prop_chords`: critical-point comparison between `H₀ - h` (`h ∈ ℋ`)
  and `H - c` (`Proposition 1.2`).
* `Papers.arxiv_2512_13373.thm_existenceOfChords`: existence of radially confined Reeb chords
  for `H = H₀ - V` (`Theorem 1.1`).

## Source correspondence

* `lem:noMax` (`main2.tex:415-449`): `lem_noMax`
* `prop:chords` (`main2.tex:127-133`, `454-526`): `prop_chords`
* `thm:ExistenceOfChords` (`main2.tex:111-122`): `thm_existenceOfChords`

## Formalization notes

* `main2.tex:124` asserts `Crit⁺(𝒜^{H₀-h}_{q₀,q₁}) ≠ ∅` for arbitrary `q₀, q₁ ∈ ℝ²`, whereas
  non-emptiness of `Crit⁺` requires `q₀ ≠ q₁` (see `README.md`, `## Formalization Notes`). In
  `thm_existenceOfChords`, the case `q₀ = q₁` is resolved directly by a constant zero-time Reeb
  chord on `H⁻¹(c) ∩ T*_{q₀}ℝ²`.
* `lem_noMax`, `prop_chords`, and `thm_existenceOfChords` include the explicit positivity
  assumption `0 < R₁`, matching the paper's implicit positive-radius convention for `B(R₁)`
  (`main2.tex:112, 176, 192`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13373

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff ENNReal Interval

/-! ### Absence of Radial Maxima under High Energy (`Lemma 2.8`, `main2.tex:415-449`) -/

private lemma highEnergy_r2_bounds {a R₁ c : ℝ} (ha : 0 < a)
    (hc : HighEnergyCond a R₁ c) :
    let R₂ := (1 / (8 * a)) * (c ^ 2 + 2 * a * R₁)
    12 * a * R₁ < c ^ 2 ∧ R₁ < R₂ ∧ R₂ < c ^ 2 / (2 * a) := by
  intro R₂
  have hc_pos : 0 < c := highEnergyCond_pos ha hc
  rw [highEnergyCond_iff] at hc
  have hsqrt_gt : Real.sqrt (4 * a * (3 * R₁ + 2 * (2 * a) ^ ((1 : ℝ) / 3))) < c :=
    (max_lt_iff.mp hc).2
  have hc2_gt : 12 * a * R₁ < c ^ 2 := by
    have hsq := (Real.sqrt_lt' hc_pos).mp hsqrt_gt
    have : 0 < 8 * a * (2 * a) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  have hR : R₁ < R₂ := by
    dsimp [R₂]
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hR₂_lt : R₂ < c ^ 2 / (2 * a) := by
    dsimp [R₂]
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨hc2_gt, hR, hR₂_lt⟩

private lemma lem_noMax_angBound {a c r L R : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr0 : 0 < r) (hrR : r ≤ R) (hRlt : R < c ^ 2 / (2 * a))
    (hL : L ^ 2 / (2 * r ^ 2) + L - a / r ≤ c) :
    (c ^ 2 - 2 * a * R) / (2 * (c + R ^ 2)) ≤ c - L := by
  have hR0 : 0 < R := hr0.trans_le hrR
  set e := c - L
  have hang_eq : L = c - e := by ring
  have he_ge : e ≥ L ^ 2 / (2 * r ^ 2) - a / r := by linarith
  have hr_ne : r ≠ 0 := hr0.ne'
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hquad : e ^ 2 - 2 * (c + r ^ 2) * e + (c ^ 2 - 2 * a * r) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left he_ge (show (0 : ℝ) ≤ 2 * r ^ 2 by positivity)
    have hsimp : 2 * r ^ 2 * (L ^ 2 / (2 * r ^ 2) - a / r) =
        (c - e) ^ 2 - 2 * a * r := by
      rw [hang_eq]
      field_simp [hr_ne, hr2_ne]
    linarith
  have hnum_r : 0 < c ^ 2 - 2 * a * r := by
    have : r * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp (hrR.trans_lt hRlt)
    linarith
  have he_pos : 0 < e := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ e ^ 2 := sq_nonneg e
    have h2 : 0 ≤ -2 * (c + r ^ 2) * e := by nlinarith
    linarith
  have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he_pos
  have hpt : (c ^ 2 - 2 * a * r) / (2 * (c + r ^ 2)) ≤ e := by
    rw [div_le_iff₀' (by positivity)]
    linarith
  have hnum_R : 0 < c ^ 2 - 2 * a * R := by
    have : R * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp hRlt
    linarith
  have hmon : (c ^ 2 - 2 * a * R) / (2 * (c + R ^ 2)) ≤
      (c ^ 2 - 2 * a * r) / (2 * (c + r ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (c ^ 2 - 2 * a * r) * (2 * (c + R ^ 2)) -
        (c ^ 2 - 2 * a * R) * (2 * (c + r ^ 2)) =
        2 * (R - r) * (c ^ 2 * (R + r) + 2 * a * c - 2 * a * r * R) := by ring
    have hfac : 0 ≤ c ^ 2 * (R + r) + 2 * a * c - 2 * a * r * R := by
      have h1 : 0 ≤ c ^ 2 * R := by positivity
      have h2 : 0 ≤ r * (c ^ 2 - 2 * a * R) := mul_nonneg hr0.le hnum_R.le
      have h3 : 0 ≤ 2 * a * c := by positivity
      linarith
    nlinarith [sub_nonneg.mpr hrR]
  exact hmon.trans hpt

/-- Under `HighEnergyCond a R₁ c` and `R₂ = (c² + 2 a R₁) / (8 a)`, no point in
`H₁⁻¹(c) ∩ T*(B(R₂) \ B(R₁))` can simultaneously satisfy `{H₁, r} = 0` and `{H₁, {H₁, r}} ≤ 0`. -/
theorem lem_noMax {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hc : HighEnergyCond a R₁ c) :
    let R₂ := (1 / (8 * a)) * (c ^ 2 + 2 * a * R₁)
    (perturbedHam V R₁ R₂ c) ⁻¹' {c} ∩
      {x | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (fun y ↦ ‖y.1‖) x = 0} ∩
      {x | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
          (fun y ↦ ‖y.1‖)) x ≤ 0} ∩
      {x | R₁ < ‖x.1‖ ∧ ‖x.1‖ ≤ R₂} = ∅ := by
  intro R₂
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have ha : 0 < a := hV_spec.2.2.1
  have hc_pos : 0 < c := highEnergyCond_pos ha hc
  rw [highEnergyCond_iff] at hc
  have hcube_gt : (32 * a ^ 2) ^ ((1 : ℝ) / 3) < c := (max_lt_iff.mp hc).1
  have hsqrt_gt : Real.sqrt (4 * a * (3 * R₁ + 2 * (2 * a) ^ ((1 : ℝ) / 3))) < c :=
    (max_lt_iff.mp hc).2
  have h32 : 32 * a ^ 2 < c ^ 3 := by
    have hpow :=
      pow_lt_pow_left₀ hcube_gt (Real.rpow_nonneg (by positivity) _) (by norm_num : 3 ≠ 0)
    rw [← Real.rpow_natCast ((32 * a ^ 2) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    exact hpow
  have h4a : 4 * a < c * (2 * a) ^ ((1 : ℝ) / 3) := by
    have hpos_rhs : 0 < c * (2 * a) ^ ((1 : ℝ) / 3) :=
      mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hr3 : ((2 * a) ^ ((1 : ℝ) / 3)) ^ 3 = 2 * a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hpow : (4 * a) ^ 3 < (c * (2 * a) ^ ((1 : ℝ) / 3)) ^ 3 := by
      calc
        (4 * a) ^ 3 = 32 * a ^ 2 * (2 * a) := by ring
        _ < c ^ 3 * (2 * a) := mul_lt_mul_of_pos_right h32 (by positivity)
        _ = c ^ 3 * ((2 * a) ^ ((1 : ℝ) / 3)) ^ 3 := by rw [hr3]
        _ = (c * (2 * a) ^ ((1 : ℝ) / 3)) ^ 3 := (mul_pow _ _ _).symm
    exact lt_of_pow_lt_pow_left₀ 3 hpos_rhs.le hpow
  have hc2_gt : 12 * a * R₁ + 8 * a * (2 * a) ^ ((1 : ℝ) / 3) < c ^ 2 := by
    have hsq := (Real.sqrt_lt' hc_pos).mp hsqrt_gt
    linarith
  have h2a_rpow_pos : 0 < (2 * a) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have h12 : 12 * a * R₁ < c ^ 2 := by nlinarith
  have hR₂_ge : (7 / 4 : ℝ) * R₁ ≤ R₂ := by
    dsimp [R₂]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hR : R₁ < R₂ := by nlinarith
  have hR₂_lt : R₂ < c ^ 2 / (2 * a) := by
    dsimp [R₂]
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨⟨hxH1, hpb1⟩, hpb2⟩, ⟨hgt, hleR₂⟩⟩
  have hr_pos : 0 < ‖x.1‖ := hR₁.trans hgt
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hpr : RabinowitzFloer.planarRadialMom x = 0 := by
    rw [← poissonBracket_perturbedHam_norm hR₁ hV hR hx0 hxH1]
    exact hpb1
  have hchi1 : cutoffChi1 V c x = 1 := (rem_relHvsH1 hR₁ hV R₂).1 hxH1
  have hpol := RabinowitzFloer.planarCoriolisHam_eq_polar hx0
  rw [hpr] at hpol
  have hHc : RabinowitzFloer.planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2) +
      RabinowitzFloer.planarAngMom x - cutoffChi0 R₁ R₂ x.1 * V x.1 = c := by
    have h1 : perturbedHam V R₁ R₂ c x = c := hxH1
    rw [perturbedHam_def, perturbedPotential_def, hchi1, hpol] at h1
    linarith
  have hV_le : V x.1 ≤ a / ‖x.1‖ := (hV_spec.2.2.2 x.1 hgt).1
  have htrunc_le : cutoffChi0 R₁ R₂ x.1 * V x.1 ≤ a / ‖x.1‖ := by
    have h1 : cutoffChi0 R₁ R₂ x.1 * V x.1 ≤ V x.1 := by
      nlinarith [cutoffChi0_le_one R₁ R₂ x.1, hV_spec.2.1 x.1]
    exact h1.trans hV_le
  have hang_bound : (c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) ≤
      c - RabinowitzFloer.planarAngMom x :=
    lem_noMax_angBound ha hc_pos hr_pos hleR₂ hR₂_lt (by linarith)
  have hvir := (hV_spec.2.2.2 x.1 hgt).2
  have hdchi : -2 ≤ deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) :=
    neg_two_le_deriv_stdCutoff _
  have hR_pos : 0 < R₂ - R₁ := sub_pos.mpr hR
  have hR_ne : R₂ - R₁ ≠ 0 := hR_pos.ne'
  have hr_ne : ‖x.1‖ ≠ 0 := hr_pos.ne'
  have hr2_ne : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hr3_ne : ‖x.1‖ ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
  have htwice := poissonBracket_perturbedHam_twice_norm hR₁ hV hR hgt.le hxH1
  have hid : RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 +
        cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 =
      (2 / ‖x.1‖) * (c - RabinowitzFloer.planarAngMom x) +
        cutoffChi0 R₁ R₂ x.1 * (radialDeriv V x.1 + 2 / ‖x.1‖ * V x.1) +
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 := by
    have hmul2 : RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 =
        (2 / ‖x.1‖) * (RabinowitzFloer.planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2)) := by
      have hden : ‖x.1‖ * (2 * ‖x.1‖ ^ 2) = ‖x.1‖ ^ 3 * 2 := by ring
      rw [div_mul_div_comm, hden, mul_comm 2 (RabinowitzFloer.planarAngMom x ^ 2),
        mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hlin : RabinowitzFloer.planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2) =
        c - RabinowitzFloer.planarAngMom x + cutoffChi0 R₁ R₂ x.1 * V x.1 := by linarith
    rw [hmul2, hlin]
    ring
  have hterm2 : 0 ≤ cutoffChi0 R₁ R₂ x.1 * (radialDeriv V x.1 + 2 / ‖x.1‖ * V x.1) :=
    mul_nonneg (cutoffChi0_nonneg _ _ _) hvir
  have hterm3 : -(2 / ‖x.1‖) * (a / (R₂ - R₁)) ≤
      (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 := by
    have h1 : (-2 / (R₂ - R₁)) * V x.1 ≤
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdchi hR_pos.le) (hV_spec.2.1 x.1)
    have h2 : (-2 / (R₂ - R₁)) * (a / ‖x.1‖) ≤ (-2 / (R₂ - R₁)) * V x.1 := by
      have hneg : -2 / (R₂ - R₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hR_pos.le
      exact mul_le_mul_of_nonpos_left hV_le hneg
    have h3 : -(2 / ‖x.1‖) * (a / (R₂ - R₁)) = (-2 / (R₂ - R₁)) * (a / ‖x.1‖) := by
      field_simp [hr_ne, hR_ne]
    linarith
  have hlb : (2 / ‖x.1‖) * ((c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) - a / (R₂ - R₁)) ≤
      RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
          (fun y ↦ ‖y.1‖)) x := by
    rw [htwice, hid]
    have h1 : (2 / ‖x.1‖) * ((c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2))) ≤
        (2 / ‖x.1‖) * (c - RabinowitzFloer.planarAngMom x) :=
      mul_le_mul_of_nonneg_left hang_bound (div_nonneg two_pos.le hr_pos.le)
    linarith [show (2 / ‖x.1‖) * ((c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) - a / (R₂ - R₁)) =
      (2 / ‖x.1‖) * ((c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2))) -
        (2 / ‖x.1‖) * (a / (R₂ - R₁)) by ring]
  have halg : (2 / ‖x.1‖) * ((c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) - a / (R₂ - R₁)) =
      (c ^ 2 * (c ^ 2 - 12 * a * R₁) - 32 * a ^ 2 * c + 4 * a ^ 2 * R₁ ^ 2) /
        (16 * a * ‖x.1‖ * (c + R₂ ^ 2) * (R₂ - R₁)) := by
    have hR₂_eq : R₂ = (c ^ 2 + 2 * a * R₁) / (8 * a) := by dsimp [R₂]; ring
    have hnum1 : c ^ 2 - 2 * a * R₂ = (3 * c ^ 2 - 2 * a * R₁) / 4 := by
      rw [hR₂_eq]; field_simp [ha.ne']; ring
    have hsub1 : (c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) - a / (R₂ - R₁) =
        ((3 * c ^ 2 - 2 * a * R₁) * (R₂ - R₁) - 8 * a * (c + R₂ ^ 2)) /
          (8 * (c + R₂ ^ 2) * (R₂ - R₁)) := by
      rw [hnum1]; field_simp [hR_ne, (show c + R₂ ^ 2 ≠ 0 by positivity)]; ring
    have hnum2 : (3 * c ^ 2 - 2 * a * R₁) * (R₂ - R₁) - 8 * a * (c + R₂ ^ 2) =
        (c ^ 2 * (c ^ 2 - 12 * a * R₁) - 32 * a ^ 2 * c + 4 * a ^ 2 * R₁ ^ 2) / (4 * a) := by
      rw [hR₂_eq]; field_simp [ha.ne']; ring
    rw [hsub1, hnum2]
    field_simp [ha.ne', hr_ne, hR_ne, (show c + R₂ ^ 2 ≠ 0 by positivity)]
    ring
  have hnum_gt : 0 < c ^ 2 * (c ^ 2 - 12 * a * R₁) - 32 * a ^ 2 * c + 4 * a ^ 2 * R₁ ^ 2 := by
    have h1 : 8 * a * c ^ 2 * (2 * a) ^ ((1 : ℝ) / 3) < c ^ 2 * (c ^ 2 - 12 * a * R₁) := by
      have : 8 * a * (2 * a) ^ ((1 : ℝ) / 3) < c ^ 2 - 12 * a * R₁ := by linarith only [hc2_gt]
      nlinarith [sq_pos_of_pos hc_pos]
    have h2 : 8 * a * c ^ 2 * (2 * a) ^ ((1 : ℝ) / 3) - 32 * a ^ 2 * c =
        8 * a * c * (c * (2 * a) ^ ((1 : ℝ) / 3) - 4 * a) := by ring
    have h3 : 0 < 8 * a * c * (c * (2 * a) ^ ((1 : ℝ) / 3) - 4 * a) :=
      mul_pos (by positivity) (sub_pos.mpr h4a)
    have h4 : 0 < 4 * a ^ 2 * R₁ ^ 2 := by positivity
    linarith only [h1, h2, h3, h4]
  have hpos : 0 < (2 / ‖x.1‖) * ((c ^ 2 - 2 * a * R₂) / (2 * (c + R₂ ^ 2)) - a / (R₂ - R₁)) := by
    rw [halg]
    exact div_pos hnum_gt (by positivity)
  linarith only [hpb2, hlb, hpos]

/-! ### Critical-Point Comparison (`Proposition 1.2`) and Existence (`Theorem 1.1`) -/

private lemma rabinowitzAction_perturbedHam_eq {V : Plane → ℝ} {R₁ R₂ c : ℝ}
    {q₀ q₁ : Plane} (x : RabinowitzFloer.CotangentPathSpace Plane q₀ q₁ × ℝ) :
    RabinowitzFloer.cotangentRabinowitzAction
        (fun y ↦ RabinowitzFloer.planarCoriolisHam y - (perturbedPotential V R₁ R₂ c y + c))
        0 q₀ q₁ x =
      RabinowitzFloer.cotangentRabinowitzAction (perturbedHam V R₁ R₂ c) c q₀ q₁ x := by
  simp only [RabinowitzFloer.cotangentRabinowitzAction_def, perturbedHam_def]
  congr 2
  congr 1
  ext t
  ring

private lemma rabinowitzPosCrit_perturbedHam_eq {V : Plane → ℝ} {R₁ R₂ c : ℝ}
    {q₀ q₁ : Plane} :
    RabinowitzFloer.cotangentRabinowitzPosCrit
        (fun y ↦ RabinowitzFloer.planarCoriolisHam y - (perturbedPotential V R₁ R₂ c y + c))
        0 q₀ q₁ =
      RabinowitzFloer.cotangentRabinowitzPosCrit (perturbedHam V R₁ R₂ c) c q₀ q₁ := by
  ext x
  simp only [RabinowitzFloer.mem_cotangentRabinowitzPosCrit_iff,
    RabinowitzFloer.isCotangentRabinowitzCrit_iff, rabinowitzAction_perturbedHam_eq]

private lemma crit_perturbedHam_subset_cotangentBall_of_highEnergy
    {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hc : HighEnergyCond a R₁ c)
    {q₀ q₁ : Plane} (hq₀ : ‖q₀‖ ≤ R₁) (hq₁ : ‖q₁‖ ≤ R₁)
    {x : RabinowitzFloer.CotangentPathSpace Plane q₀ q₁ × ℝ}
    (hx : x ∈ RabinowitzFloer.cotangentRabinowitzCrit
      (perturbedHam V R₁ ((1 / (8 * a)) * (c ^ 2 + 2 * a * R₁)) c) c q₀ q₁) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x.1.1 t ∈ cotangentBall R₁ := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have ha : 0 < a := hV_spec.2.2.1
  have hc_pos : 0 < c := highEnergyCond_pos ha hc
  let R₂ := (1 / (8 * a)) * (c ^ 2 + 2 * a * R₁)
  obtain ⟨_, hR, hR₂_lt⟩ := highEnergy_r2_bounds ha hc
  have hH1_c2 : ContDiff ℝ 2 (perturbedHam V R₁ R₂ c) :=
    contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 2)
  rw [RabinowitzFloer.mem_cotangentRabinowitzCrit_iff] at hx
  have hchord := RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit
    (hH1_c2.of_le one_le_two) hx
  by_contra hnot
  push Not at hnot
  obtain ⟨t_out, ht_out, hgt_out⟩ := hnot
  rw [mem_cotangentBall_iff, not_le] at hgt_out
  obtain ⟨t₁, ht₁_Icc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp (continuous_fst.comp x.1.1.continuous)).continuousOn
  have hgt₁ : R₁ < ‖(x.1.1 t₁).1‖ := hgt_out.trans_le (hmax ht_out)
  have ht₁_ne0 : t₁ ≠ 0 := by
    rintro rfl
    rw [hchord.left_eq] at hgt₁
    linarith
  have ht₁_ne1 : t₁ ≠ 1 := by
    rintro rfl
    rw [hchord.right_eq] at hgt₁
    linarith
  have ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₁_Icc.1 ht₁_ne0.symm, lt_of_le_of_ne ht₁_Icc.2 ht₁_ne1⟩
  obtain ⟨hpb1, hpb2⟩ := poissonBracket_norm_eq_zero_and_twice_nonpos_of_isMaxOn
    hH1_c2 hchord hR₁ hq₀ ht₁ hmax hgt₁
  have hgt_R₂ : R₂ < ‖(x.1.1 t₁).1‖ := by
    by_contra hleR₂
    push Not at hleR₂
    have hmem : x.1.1 t₁ ∈ (perturbedHam V R₁ R₂ c) ⁻¹' {c} ∩
        {y | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
          (fun z ↦ ‖z.1‖) y = 0} ∩
        {y | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
          (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
            (fun z ↦ ‖z.1‖)) y ≤ 0} ∩
        {y | R₁ < ‖y.1‖ ∧ ‖y.1‖ ≤ R₂} :=
      ⟨⟨⟨hchord.level_eq ht₁_Icc, hpb1⟩, hpb2⟩, ⟨hgt₁, hleR₂⟩⟩
    rw [lem_noMax hR₁ hV hc] at hmem
    exact hmem
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₁ | ‖(x.1.1 t).1‖ ≤ R₂}
  have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht₁_Icc.1, by rw [hchord.left_eq]; linarith⟩⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_norm.comp (continuous_fst.comp
      x.1.1.continuous)) continuous_const)
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ne1 : t₀ ≠ t₁ := by
    intro h
    rw [h] at ht₀_mem
    linarith [ht₀_mem.2]
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne1
  have hgt_Ioc : ∀ t ∈ Set.Ioc t₀ t₁, R₂ < ‖(x.1.1 t).1‖ := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact ht.1.not_ge (le_csSup hS_bdd htS)
  have ht₀_ge : R₂ ≤ ‖(x.1.1 t₀).1‖ := by
    have hcont : ContinuousWithinAt (fun t ↦ ‖(x.1.1 t).1‖) (Set.Ioc t₀ t₁) t₀ :=
      (continuous_norm.comp (continuous_fst.comp x.1.1.continuous)).continuousWithinAt
    have hne_bot : (𝓝[Set.Ioc t₀ t₁] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]
      infer_instance
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hcont
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hgt_Ioc t ht).le)
  have ht₀_norm : ‖(x.1.1 t₀).1‖ = R₂ := le_antisymm ht₀_mem.2 ht₀_ge
  have hang_const : ∀ t ∈ Set.Icc t₀ t₁,
      RabinowitzFloer.planarAngMom (x.1.1 t) = RabinowitzFloer.planarAngMom (x.1.1 t₀) := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc t₀ t₁,
        HasDerivWithinAt (fun u ↦ RabinowitzFloer.planarAngMom (x.1.1 u)) 0
          (Set.Icc t₀ t₁) s := by
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans ht₁_Icc.2⟩
      have hang_diff : DifferentiableAt ℝ RabinowitzFloer.planarAngMom (x.1.1 s) :=
        (RabinowitzFloer.contDiff_planarAngMom (n := 1)).differentiable one_ne_zero (x.1.1 s)
      have hcomp := (hang_diff.hasFDerivAt.comp_hasDerivWithinAt s
        (RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord
          (hH1_c2.of_le one_le_two) hchord hs01)).mono
        (fun u (hu : u ∈ Set.Icc t₀ t₁) ↦ ⟨ht₀_mem.1.1.trans hu.1, hu.2.trans ht₁_Icc.2⟩)
      have hge_R₂ : R₂ ≤ ‖(x.1.1 s).1‖ := by
        rcases hs.1.eq_or_lt with rfl | hlt
        · exact ht₀_norm.ge
        · exact (hgt_Ioc s ⟨hlt, hs.2⟩).le
      have hzero_deriv : fderiv ℝ RabinowitzFloer.planarAngMom (x.1.1 s)
          (x.2 • RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) (x.1.1 s)) = 0 := by
        rw [map_smul, smul_eq_mul, ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv,
          poissonBracket_perturbedHam_angMom hR₁ hV hR (hR.le.trans hge_R₂)
            (hchord.level_eq hs01),
          cutoffChi0_eq_zero hR hge_R₂, neg_zero, zero_mul, mul_zero]
      rwa [hzero_deriv] at hcomp
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ RabinowitzFloer.planarAngMom (x.1.1 u)) (f' := fun _ ↦ 0) (C := 0) hd
      (fun _ _ ↦ by simp) (convex_Icc t₀ t₁) (left_mem_Icc.mpr ht₀_lt.le) ht
    simpa [sub_eq_zero] using hmv
  have ht₀_01 : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁_Icc.2⟩
  have hzero_adm : IsAdmissiblePotential (fun _ : Plane ↦ (0 : ℝ)) R₁ a := by
    rw [isAdmissiblePotential_iff]
    refine ⟨contDiff_const, fun _ ↦ le_rfl, ha, fun q _ ↦ ⟨div_nonneg ha.le (norm_nonneg q), ?_⟩⟩
    simp [radialDeriv_def]
  have ht₀_H0 : x.1.1 t₀ ∈ (totalHam (fun _ : Plane ↦ (0 : ℝ))) ⁻¹' {c} := by
    have h1 : perturbedHam V R₁ R₂ c (x.1.1 t₀) = c := hchord.level_eq ht₀_01
    change totalHam (fun _ : Plane ↦ (0 : ℝ)) (x.1.1 t₀) = c
    rw [perturbedHam_def, perturbedPotential_def, cutoffChi0_eq_zero hR ht₀_norm.ge,
      zero_mul, zero_mul, sub_zero] at h1
    simpa [totalHam_def] using h1
  have hc_repaired : Real.sqrt (2 * a * R₁) < c := by
    rw [Real.sqrt_lt' hc_pos]
    nlinarith
  have he_t₀ := (lem_energy hR₁ hzero_adm hc_repaired).1 (x.1.1 t₀) ht₀_H0
    ⟨hR.le.trans ht₀_norm.ge, ht₀_norm ▸ hR₂_lt⟩
  have hnum_pos : 0 < c ^ 2 - 2 * a * ‖(x.1.1 t₀).1‖ := by
    rw [ht₀_norm]
    have : R₂ * (2 * a) < c ^ 2 := (lt_div_iff₀ (by positivity)).mp hR₂_lt
    linarith
  have hpos_t₁ : 0 < c - RabinowitzFloer.planarAngMom (x.1.1 t₁) := by
    rw [hang_const t₁ (right_mem_Icc.mpr ht₀_lt.le)]
    exact (div_pos hnum_pos (by positivity)).trans he_t₀
  have hr₁_pos : 0 < ‖(x.1.1 t₁).1‖ := hR₁.trans hgt₁
  have hx₁0 : (x.1.1 t₁).1 ≠ 0 := norm_ne_zero_iff.mp hr₁_pos.ne'
  have hpr₁ : RabinowitzFloer.planarRadialMom (x.1.1 t₁) = 0 := by
    rw [← poissonBracket_perturbedHam_norm hR₁ hV hR hx₁0 (hchord.level_eq ht₁_Icc)]
    exact hpb1
  have hpol₁ := RabinowitzFloer.planarCoriolisHam_eq_polar hx₁0
  rw [hpr₁] at hpol₁
  have hH1_t₁ : RabinowitzFloer.planarAngMom (x.1.1 t₁) ^ 2 / (2 * ‖(x.1.1 t₁).1‖ ^ 2) =
      c - RabinowitzFloer.planarAngMom (x.1.1 t₁) := by
    have h1 : perturbedHam V R₁ R₂ c (x.1.1 t₁) = c := hchord.level_eq ht₁_Icc
    rw [perturbedHam_def, perturbedPotential_def, cutoffChi0_eq_zero hR hgt_R₂.le,
      zero_mul, zero_mul, sub_zero, hpol₁] at h1
    linarith
  have htwice₁ :=
    poissonBracket_perturbedHam_twice_norm hR₁ hV hR hgt₁.le (hchord.level_eq ht₁_Icc)
  rw [cutoffChi0_eq_zero hR hgt_R₂.le, zero_mul, add_zero] at htwice₁
  have hderiv_chi0_0 : deriv stdCutoff ((‖(x.1.1 t₁).1‖ - R₁) / (R₂ - R₁)) = 0 := by
    have hge1 : 1 ≤ (‖(x.1.1 t₁).1‖ - R₁) / (R₂ - R₁) := by
      rw [le_div_iff₀ (sub_pos.mpr hR)]
      linarith
    rw [deriv_stdCutoff, bumpKernel_eq_zero_of_one_le hge1, mul_zero]
  rw [hderiv_chi0_0, zero_div, zero_mul, add_zero] at htwice₁
  have hr₁_ne : ‖(x.1.1 t₁).1‖ ≠ 0 := hr₁_pos.ne'
  have hr₁2_ne : ‖(x.1.1 t₁).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr₁_ne
  have hr₁3_ne : ‖(x.1.1 t₁).1‖ ^ 3 ≠ 0 := pow_ne_zero 3 hr₁_ne
  have hpb2_pos : 0 < RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
      (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (fun y ↦ ‖y.1‖)) (x.1.1 t₁) := by
    rw [htwice₁]
    have hid : RabinowitzFloer.planarAngMom (x.1.1 t₁) ^ 2 / ‖(x.1.1 t₁).1‖ ^ 3 =
        (2 / ‖(x.1.1 t₁).1‖) *
          (RabinowitzFloer.planarAngMom (x.1.1 t₁) ^ 2 / (2 * ‖(x.1.1 t₁).1‖ ^ 2)) := by
      field_simp [hr₁_ne, hr₁2_ne, hr₁3_ne]
    rw [hid, hH1_t₁]
    exact mul_pos (div_pos two_pos hr₁_pos) hpos_t₁
  linarith

private lemma crit_perturbedHam_subset_cotangentBall_of_rotInv
    {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a)
    (hrot : ∀ q : Plane, R₁ ≤ ‖q‖ → angDeriv V q = 0)
    (hc : Real.sqrt (2 * a * R₁) < c)
    {q₀ q₁ : Plane} (hq₀ : ‖q₀‖ ≤ R₁) (hq₁ : ‖q₁‖ ≤ R₁)
    {x : RabinowitzFloer.CotangentPathSpace Plane q₀ q₁ × ℝ}
    (hx : x ∈ RabinowitzFloer.cotangentRabinowitzCrit (perturbedHam V R₁
      (R₁ + 2 * a / ((c ^ 2 - 2 * a * R₁) / (2 * (c + R₁ ^ 2)))) c) c q₀ q₁) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x.1.1 t ∈ cotangentBall R₁ := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have ha : 0 < a := hV_spec.2.2.1
  have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  have hnum_pos : 0 < c ^ 2 - 2 * a * R₁ := by
    have hsq := (Real.sqrt_lt' hc_pos).mp hc
    linarith
  let e := (c ^ 2 - 2 * a * R₁) / (2 * (c + R₁ ^ 2))
  have he_pos : 0 < e := div_pos hnum_pos (by positivity)
  let R₂ := R₁ + 2 * a / e
  have hR : R₁ < R₂ := by
    dsimp [R₂]
    have : 0 < 2 * a / e := by positivity
    linarith
  have hH1_c2 : ContDiff ℝ 2 (perturbedHam V R₁ R₂ c) :=
    contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 2)
  rw [RabinowitzFloer.mem_cotangentRabinowitzCrit_iff] at hx
  have hchord := RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit
    (hH1_c2.of_le one_le_two) hx
  by_contra hnot
  push Not at hnot
  obtain ⟨t_out, ht_out, hgt_out⟩ := hnot
  rw [mem_cotangentBall_iff, not_le] at hgt_out
  obtain ⟨t₁, ht₁_Icc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp (continuous_fst.comp x.1.1.continuous)).continuousOn
  have hgt₁ : R₁ < ‖(x.1.1 t₁).1‖ := hgt_out.trans_le (hmax ht_out)
  have ht₁_ne0 : t₁ ≠ 0 := by
    rintro rfl
    rw [hchord.left_eq] at hgt₁
    linarith
  have ht₁_ne1 : t₁ ≠ 1 := by
    rintro rfl
    rw [hchord.right_eq] at hgt₁
    linarith
  have ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₁_Icc.1 ht₁_ne0.symm, lt_of_le_of_ne ht₁_Icc.2 ht₁_ne1⟩
  obtain ⟨hpb1, hpb2⟩ := poissonBracket_norm_eq_zero_and_twice_nonpos_of_isMaxOn
    hH1_c2 hchord hR₁ hq₀ ht₁ hmax hgt₁
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₁ | ‖(x.1.1 t).1‖ ≤ R₁}
  have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht₁_Icc.1, by rw [hchord.left_eq]; exact hq₀⟩⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_norm.comp (continuous_fst.comp
      x.1.1.continuous)) continuous_const)
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ne1 : t₀ ≠ t₁ := by
    intro h
    rw [h] at ht₀_mem
    linarith [ht₀_mem.2]
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne1
  have hgt_Ioc : ∀ t ∈ Set.Ioc t₀ t₁, R₁ < ‖(x.1.1 t).1‖ := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact ht.1.not_ge (le_csSup hS_bdd htS)
  have ht₀_ge : R₁ ≤ ‖(x.1.1 t₀).1‖ := by
    have hcont : ContinuousWithinAt (fun t ↦ ‖(x.1.1 t).1‖) (Set.Ioc t₀ t₁) t₀ :=
      (continuous_norm.comp (continuous_fst.comp x.1.1.continuous)).continuousWithinAt
    have hne_bot : (𝓝[Set.Ioc t₀ t₁] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]
      infer_instance
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hcont
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hgt_Ioc t ht).le)
  have ht₀_norm : ‖(x.1.1 t₀).1‖ = R₁ := le_antisymm ht₀_mem.2 ht₀_ge
  have hang_const : ∀ t ∈ Set.Icc t₀ t₁,
      RabinowitzFloer.planarAngMom (x.1.1 t) = RabinowitzFloer.planarAngMom (x.1.1 t₀) := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc t₀ t₁,
        HasDerivWithinAt (fun u ↦ RabinowitzFloer.planarAngMom (x.1.1 u)) 0
          (Set.Icc t₀ t₁) s := by
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans ht₁_Icc.2⟩
      have hang_diff : DifferentiableAt ℝ RabinowitzFloer.planarAngMom (x.1.1 s) :=
        (RabinowitzFloer.contDiff_planarAngMom (n := 1)).differentiable one_ne_zero (x.1.1 s)
      have hcomp := (hang_diff.hasFDerivAt.comp_hasDerivWithinAt s
        (RabinowitzFloer.hasDerivWithinAt_of_isCotangentReebChord
          (hH1_c2.of_le one_le_two) hchord hs01)).mono
        (fun u (hu : u ∈ Set.Icc t₀ t₁) ↦ ⟨ht₀_mem.1.1.trans hu.1, hu.2.trans ht₁_Icc.2⟩)
      have hge_R₁ : R₁ ≤ ‖(x.1.1 s).1‖ := by
        rcases hs.1.eq_or_lt with rfl | hlt
        · exact ht₀_norm.ge
        · exact (hgt_Ioc s ⟨hlt, hs.2⟩).le
      have hzero_deriv : fderiv ℝ RabinowitzFloer.planarAngMom (x.1.1 s)
          (x.2 • RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) (x.1.1 s)) = 0 := by
        rw [map_smul, smul_eq_mul, ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv,
          poissonBracket_perturbedHam_angMom hR₁ hV hR hge_R₁ (hchord.level_eq hs01),
          hrot (x.1.1 s).1 hge_R₁, mul_zero, mul_zero]
      rwa [hzero_deriv] at hcomp
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ RabinowitzFloer.planarAngMom (x.1.1 u)) (f' := fun _ ↦ 0) (C := 0) hd
      (fun _ _ ↦ by simp) (convex_Icc t₀ t₁) (left_mem_Icc.mpr ht₀_lt.le) ht
    simpa [sub_eq_zero] using hmv
  have hR₁_lt : R₁ < c ^ 2 / (2 * a) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have ht₀_01 : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁_Icc.2⟩
  have ht₀_H : x.1.1 t₀ ∈ (totalHam V) ⁻¹' {c} := by
    have hmem1 : x.1.1 t₀ ∈ cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c} :=
      ⟨(mem_cotangentBall_iff R₁ _).mpr ht₀_norm.le, hchord.level_eq ht₀_01⟩
    rw [(rem_equality hR₁ hV hR).1] at hmem1
    exact hmem1.2
  have he_t₀ := (lem_energy hR₁ hV hc).1 (x.1.1 t₀) ht₀_H ⟨ht₀_norm.ge, ht₀_norm ▸ hR₁_lt⟩
  have he_t₁ : e ≤ perturbedHam V R₁ R₂ c (x.1.1 t₁) - RabinowitzFloer.planarAngMom (x.1.1 t₁) := by
    rw [hchord.level_eq ht₁_Icc, hang_const t₁ (right_mem_Icc.mpr ht₀_lt.le)]
    have hquot : e = (c ^ 2 - 2 * a * ‖(x.1.1 t₀).1‖) / (2 * (c + ‖(x.1.1 t₀).1‖ ^ 2)) := by
      rw [ht₀_norm]
    rw [hquot]
    exact he_t₀.le
  have hmem_empty : x.1.1 t₁ ∈
      {y | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (fun z ↦ ‖z.1‖) y = 0} ∩
      {y | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
          (fun z ↦ ‖z.1‖)) y ≤ 0} ∩
      {y | e ≤ perturbedHam V R₁ R₂ c y - RabinowitzFloer.planarAngMom y} ∩
      {y | R₁ < ‖y.1‖} :=
    ⟨⟨⟨hpb1, hpb2⟩, he_t₁⟩, hgt₁⟩
  rw [lem_emptySet hR₁ hV he_pos] at hmem_empty
  exact hmem_empty

/-- Comparison of positive-action critical point sets between `H₀ - h` (`h ∈ ℋ`) and `H - c`. -/
theorem prop_chords {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a)
    {q₀ q₁ : Plane} (hq₀ : ‖q₀‖ ≤ R₁) (hq₁ : ‖q₁‖ ≤ R₁) :
    (HighEnergyCond a R₁ c →
      ∃ h ∈ RabinowitzFloer.planarMagneticPerturbations,
        RabinowitzFloer.cotangentRabinowitzPosCrit
            (fun x ↦ RabinowitzFloer.planarCoriolisHam x - h x) 0 q₀ q₁ ⊆
          RabinowitzFloer.cotangentRabinowitzPosCrit (totalHam V) c q₀ q₁) ∧
    ((∀ q : Plane, R₁ ≤ ‖q‖ → angDeriv V q = 0) →
      max (sInf (Set.range V)) (Real.sqrt (2 * a * R₁)) < c →
      ∃ h ∈ RabinowitzFloer.planarMagneticPerturbations,
        RabinowitzFloer.cotangentRabinowitzPosCrit
            (fun x ↦ RabinowitzFloer.planarCoriolisHam x - h x) 0 q₀ q₁ =
          RabinowitzFloer.cotangentRabinowitzPosCrit (totalHam V) c q₀ q₁) := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have ha : 0 < a := hV_spec.2.2.1
  refine ⟨fun hc ↦ ?_, fun hrot hc ↦ ?_⟩
  · have hc_pos : 0 < c := highEnergyCond_pos ha hc
    let R₂ := (1 / (8 * a)) * (c ^ 2 + 2 * a * R₁)
    obtain ⟨_, hR, _⟩ := highEnergy_r2_bounds ha hc
    let h : PhaseSpace → ℝ := fun x ↦ perturbedPotential V R₁ R₂ c x + c
    refine ⟨h, perturbedPotential_mem_HSet hR₁ hV hR hc_pos, fun x hx ↦ ?_⟩
    rw [rabinowitzPosCrit_perturbedHam_eq] at hx
    rw [RabinowitzFloer.mem_cotangentRabinowitzPosCrit_iff] at hx ⊢
    have hcrit_mem : x ∈ RabinowitzFloer.cotangentRabinowitzCrit (perturbedHam V R₁ R₂ c) c q₀ q₁ :=
      (RabinowitzFloer.mem_cotangentRabinowitzCrit_iff _ _ _ _ x).mpr hx.1
    have hball := crit_perturbedHam_subset_cotangentBall_of_highEnergy hR₁ hV hc hq₀ hq₁ hcrit_mem
    have hcrit_H : x ∈ RabinowitzFloer.cotangentRabinowitzCrit (totalHam V) c q₀ q₁ :=
      (rem_equality hR₁ hV hR).2.2 hq₀ hq₁ ⟨hcrit_mem, hball⟩
    have hH1_c1 : ContDiff ℝ 1 (perturbedHam V R₁ R₂ c) :=
      contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 1)
    have hchord :=
      RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit hH1_c1 hx.1
    have hact_eq : RabinowitzFloer.cotangentRabinowitzAction (totalHam V) c q₀ q₁ x =
        RabinowitzFloer.cotangentRabinowitzAction (perturbedHam V R₁ R₂ c) c q₀ q₁ x := by
      simp only [RabinowitzFloer.cotangentRabinowitzAction_def]
      congr 2
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      dsimp only
      have hmem : x.1.1 t ∈ cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c} :=
        ⟨hball t ht, hchord.level_eq ht⟩
      rw [(rem_equality hR₁ hV hR).2.1 hmem]
    exact ⟨(RabinowitzFloer.mem_cotangentRabinowitzCrit_iff _ _ _ _ x).mp hcrit_H, hact_eq ▸ hx.2⟩
  · have hc_sqrt : Real.sqrt (2 * a * R₁) < c := (max_lt_iff.mp hc).2
    have hc_pos : 0 < c := (Real.sqrt_nonneg _).trans_lt hc_sqrt
    have hnum_pos : 0 < c ^ 2 - 2 * a * R₁ := by
      have hsq := (Real.sqrt_lt' hc_pos).mp hc_sqrt
      linarith
    let e := (c ^ 2 - 2 * a * R₁) / (2 * (c + R₁ ^ 2))
    have he_pos : 0 < e := div_pos hnum_pos (by positivity)
    let R₂ := R₁ + 2 * a / e
    have hR : R₁ < R₂ := by
      dsimp [R₂]
      have : 0 < 2 * a / e := by positivity
      linarith
    let h : PhaseSpace → ℝ := fun x ↦ perturbedPotential V R₁ R₂ c x + c
    refine ⟨h, perturbedPotential_mem_HSet hR₁ hV hR hc_pos, ?_⟩
    rw [rabinowitzPosCrit_perturbedHam_eq]
    ext x
    rw [RabinowitzFloer.mem_cotangentRabinowitzPosCrit_iff,
      RabinowitzFloer.mem_cotangentRabinowitzPosCrit_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hcrit_mem :
          x ∈ RabinowitzFloer.cotangentRabinowitzCrit (perturbedHam V R₁ R₂ c) c q₀ q₁ :=
        (RabinowitzFloer.mem_cotangentRabinowitzCrit_iff _ _ _ _ x).mpr hx.1
      have hball :=
        crit_perturbedHam_subset_cotangentBall_of_rotInv hR₁ hV hrot hc_sqrt hq₀ hq₁ hcrit_mem
      have hcrit_H : x ∈ RabinowitzFloer.cotangentRabinowitzCrit (totalHam V) c q₀ q₁ :=
        (rem_equality hR₁ hV hR).2.2 hq₀ hq₁ ⟨hcrit_mem, hball⟩
      have hH1_c1 : ContDiff ℝ 1 (perturbedHam V R₁ R₂ c) :=
        contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 1)
      have hchord :=
        RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit hH1_c1 hx.1
      have hact_eq : RabinowitzFloer.cotangentRabinowitzAction (totalHam V) c q₀ q₁ x =
          RabinowitzFloer.cotangentRabinowitzAction (perturbedHam V R₁ R₂ c) c q₀ q₁ x := by
        simp only [RabinowitzFloer.cotangentRabinowitzAction_def]
        congr 2
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        dsimp only
        have hmem : x.1.1 t ∈ cotangentBall R₁ ∩ (perturbedHam V R₁ R₂ c) ⁻¹' {c} :=
          ⟨hball t ht, hchord.level_eq ht⟩
        rw [(rem_equality hR₁ hV hR).2.1 hmem]
      exact ⟨(RabinowitzFloer.mem_cotangentRabinowitzCrit_iff _ _ _ _ x).mp hcrit_H,
        hact_eq ▸ hx.2⟩
    · have hH_c1 : ContDiff ℝ 1 (totalHam V) :=
        (contDiff_totalHam hV_spec.1).of_le (WithTop.coe_le_coe.mpr le_top)
      have hchord_H :=
        RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit hH_c1 hx.1
      have hball := prop_rotBound hR₁ hV hrot hc_sqrt hq₀ hq₁ hchord_H
      have hH1_c1 : ContDiff ℝ 1 (perturbedHam V R₁ R₂ c) :=
        contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 1)
      have hchord_H1 :
          RabinowitzFloer.IsCotangentReebChord (perturbedHam V R₁ R₂ c) c q₀ q₁ x.1.1 x.2 := by
        rw [RabinowitzFloer.isCotangentReebChord_iff]
        refine ⟨hchord_H.left_eq, hchord_H.right_eq, fun t ht ↦ ?_, ?_⟩
        · have hxB : ‖(x.1.1 t).1‖ ≤ R₁ := (mem_cotangentBall_iff R₁ _).mp (hball t ht)
          have hxH : totalHam V (x.1.1 t) = c := hchord_H.level_eq ht
          have hchi1 : cutoffChi1 V c (x.1.1 t) = 1 := (rem_relHvsH1 hR₁ hV R₂).2.1 hxH
          rw [perturbedHam_def, perturbedPotential_def, cutoffChi0_eq_one hR hxB,
            hchi1, one_mul, one_mul]
          rw [totalHam_def] at hxH
          exact hxH
        · refine hchord_H.hasWeakLineDerivOn.congr_ae_deriv
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
          dsimp only
          have ht_icc := Ioo_subset_Icc_self ht
          rw [cotangentHamVecField_perturbedHam_eq_totalHam hR₁ hV hR
            (hball t ht_icc) (hchord_H.level_eq ht_icc)]
      have hact_eq : RabinowitzFloer.cotangentRabinowitzAction (perturbedHam V R₁ R₂ c) c q₀ q₁ x =
          RabinowitzFloer.cotangentRabinowitzAction (totalHam V) c q₀ q₁ x := by
        simp only [RabinowitzFloer.cotangentRabinowitzAction_def]
        congr 2
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        dsimp only
        have hxB : ‖(x.1.1 t).1‖ ≤ R₁ := (mem_cotangentBall_iff R₁ _).mp (hball t ht)
        have hxH : totalHam V (x.1.1 t) = c := hchord_H.level_eq ht
        have hchi1 : cutoffChi1 V c (x.1.1 t) = 1 := (rem_relHvsH1 hR₁ hV R₂).2.1 hxH
        rw [perturbedHam_def, perturbedPotential_def, cutoffChi0_eq_one hR hxB,
          hchi1, one_mul, one_mul, totalHam_def]
      exact ⟨RabinowitzFloer.isCotangentRabinowitzCrit_of_isCotangentReebChord hH1_c1 hchord_H1,
        hact_eq ▸ hx.2⟩

private lemma exists_const_reebChord_of_self {V : Plane → ℝ} {R₁ a c : ℝ}
    (hV : IsAdmissiblePotential V R₁ a) (hc : 0 < c) {q₀ : Plane} (hq₀ : ‖q₀‖ ≤ R₁) :
    ∃ (v : RabinowitzFloer.CotangentW12Path Plane) (η : ℝ),
      RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₀ v η ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ∈ cotangentBall R₁ := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  let φ : ℝ → ℝ := fun s ↦ 1 / 2 * s ^ 2 + s * q₀ 1 - V q₀
  have hφ_eq : ∀ s : ℝ,
      totalHam V (q₀, InnerProductSpace.toDual ℝ Plane (s • mkPlane 1 0)) = φ s := fun s ↦ by
    rw [totalHam_def, RabinowitzFloer.planarCoriolisHam_eq_coords,
      RabinowitzFloer.planarMomVec_toDual]
    simp only [PiLp.smul_apply, smul_eq_mul, mkPlane_apply_zero, mkPlane_apply_one, mul_one,
      mul_zero]
    dsimp only [φ]
    ring
  have hφ_cont : Continuous φ :=
    (((continuous_const.mul (continuous_pow 2)).add (continuous_id.mul continuous_const)).sub
      continuous_const)
  let s_hi : ℝ := 2 * |q₀ 1| + 2 * (c + V q₀) + 2
  have hs_hi_nonneg : 0 ≤ s_hi := by
    have hV0 := hV_spec.2.1 q₀
    dsimp only [s_hi]
    positivity
  have hφ_lo : φ 0 ≤ c := by
    have hV0 := hV_spec.2.1 q₀
    dsimp only [φ]
    linarith
  have hφ_hi : c ≤ φ s_hi := by
    have hV0 := hV_spec.2.1 q₀
    have habs : -(s_hi * |q₀ 1|) ≤ s_hi * q₀ 1 := by
      have h1 := neg_abs_le (q₀ 1)
      nlinarith
    have hfac1 : 1 ≤ 1 / 2 * s_hi - |q₀ 1| := by
      dsimp only [s_hi]
      linarith
    have hfac2 : c + V q₀ + 1 ≤ 1 / 2 * s_hi - |q₀ 1| := by
      dsimp only [s_hi]
      linarith
    have hs_ge2 : 2 ≤ s_hi := by
      dsimp only [s_hi]
      linarith [abs_nonneg (q₀ 1)]
    have hmul : 2 * (c + V q₀ + 1) ≤ s_hi * (1 / 2 * s_hi - |q₀ 1|) := by
      nlinarith
    have hid : 1 / 2 * s_hi ^ 2 - s_hi * |q₀ 1| = s_hi * (1 / 2 * s_hi - |q₀ 1|) := by ring
    dsimp only [φ]
    linarith
  obtain ⟨s₀, _, hs₀⟩ :=
    intermediate_value_Icc hs_hi_nonneg hφ_cont.continuousOn ⟨hφ_lo, hφ_hi⟩
  let p₀ : StrongDual ℝ Plane := InnerProductSpace.toDual ℝ Plane (s₀ • mkPlane 1 0)
  have hp₀ : totalHam V (q₀, p₀) = c := (hφ_eq s₀).trans hs₀
  refine ⟨RabinowitzFloer.CotangentW12Path.const (q₀, p₀), 0,
    RabinowitzFloer.isCotangentReebChord_const_zero hp₀, fun t _ ↦ ?_⟩
  rw [mem_cotangentBall_iff, RabinowitzFloer.CotangentW12Path.const_apply]
  exact hq₀

/-- Existence of radially confined Hamiltonian Reeb chords for `H = H₀ - V` at high energy or
when `V` is rotationally invariant outside `B(R₁)`. -/
theorem thm_existenceOfChords
    {V : Plane → ℝ} {R₁ a c : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a)
    {q₀ q₁ : Plane} (hq₀ : ‖q₀‖ ≤ R₁) (hq₁ : ‖q₁‖ ≤ R₁)
    (hcase : HighEnergyCond a R₁ c ∨
      (Real.sqrt (2 * a * R₁) < c ∧ ∀ q : Plane, R₁ ≤ ‖q‖ → angDeriv V q = 0)) :
    ∃ (v : RabinowitzFloer.CotangentW12Path Plane) (η : ℝ),
      RabinowitzFloer.IsCotangentReebChord (totalHam V) c q₀ q₁ v η ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ∈ cotangentBall R₁ := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have ha : 0 < a := hV_spec.2.2.1
  have hH_c1 : ContDiff ℝ 1 (totalHam V) :=
    (contDiff_totalHam hV_spec.1).of_le (WithTop.coe_le_coe.mpr le_top)
  rcases eq_or_ne q₀ q₁ with rfl | hqq
  · have hc_pos : 0 < c := by
      rcases hcase with hc | ⟨hc, _⟩
      · exact highEnergyCond_pos ha hc
      · exact (Real.sqrt_nonneg _).trans_lt hc
    exact exists_const_reebChord_of_self hV hc_pos hq₀
  · rcases hcase with hc | ⟨hc, hrot⟩
    · have hc_pos : 0 < c := highEnergyCond_pos ha hc
      let R₂ := (1 / (8 * a)) * (c ^ 2 + 2 * a * R₁)
      obtain ⟨_, hR, _⟩ := highEnergy_r2_bounds ha hc
      let h : PhaseSpace → ℝ := fun x ↦ perturbedPotential V R₁ R₂ c x + c
      obtain ⟨x, hx⟩ := RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne
        (perturbedPotential_mem_HSet hR₁ hV hR hc_pos) hqq
      rw [rabinowitzPosCrit_perturbedHam_eq, RabinowitzFloer.mem_cotangentRabinowitzPosCrit_iff]
        at hx
      have hcrit_mem :
          x ∈ RabinowitzFloer.cotangentRabinowitzCrit (perturbedHam V R₁ R₂ c) c q₀ q₁ :=
        (RabinowitzFloer.mem_cotangentRabinowitzCrit_iff _ _ _ _ x).mpr hx.1
      have hball :=
        crit_perturbedHam_subset_cotangentBall_of_highEnergy hR₁ hV hc hq₀ hq₁ hcrit_mem
      have hcrit_H : x ∈ RabinowitzFloer.cotangentRabinowitzCrit (totalHam V) c q₀ q₁ :=
        (rem_equality hR₁ hV hR).2.2 hq₀ hq₁ ⟨hcrit_mem, hball⟩
      rw [RabinowitzFloer.mem_cotangentRabinowitzCrit_iff] at hcrit_H
      exact ⟨x.1.1, x.2,
        RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit hH_c1 hcrit_H, hball⟩
    · have hinf : sInf (Set.range V) = 0 := sInf_range_eq_zero_of_isAdmissiblePotential hR₁ hV
      have hmax_lt : max (sInf (Set.range V)) (Real.sqrt (2 * a * R₁)) < c := by
        rw [hinf]
        exact max_lt ((Real.sqrt_nonneg _).trans_lt hc) hc
      obtain ⟨h, hh, heq⟩ := (prop_chords hR₁ hV hq₀ hq₁).2 hrot hmax_lt
      obtain ⟨x, hx⟩ := RabinowitzFloer.exists_posCrit_planarCoriolis_sub_of_ne hh hqq
      rw [heq, RabinowitzFloer.mem_cotangentRabinowitzPosCrit_iff] at hx
      have hchord :=
        RabinowitzFloer.isCotangentReebChord_of_isCotangentRabinowitzCrit hH_c1 hx.1
      exact ⟨x.1.1, x.2, hchord, prop_rotBound hR₁ hV hrot hc hq₀ hq₁ hchord⟩

end Papers.arxiv_2512_13373

end
