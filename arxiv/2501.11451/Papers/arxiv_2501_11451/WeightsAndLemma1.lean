module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11451.Defs

import PaperLib.Analysis.RadonTransform.RectangleChord
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ray-Driven and Pixel-Driven Weight Properties and Lemma 1

This module establishes the properties of `sBar`, `sUnder`, `kappa`, and `rayWeight`, identifies
`realRadonTransform (d.pixelBasis i j)` with
$\delta_x^2 \omega_\delta^{\mathrm{rd}}(\phi, x_{ij} \cdot \vartheta_\phi - s)$, proves Lemma 1
(exactness of the ray-driven forward operator on disk-supported pixel functions, full-plane
exactness, and a counterexample without the disk-support hypothesis), and proves the partition of
unity and linear interpolation properties of `pixelWeight`.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace BigOperators

/-! ### Part 1: Properties of `sBar`, `sUnder`, `kappa`, and `rayWeight` -/

theorem sUnder_nonneg (d : Discretization) (φ : ℝ) : 0 ≤ sUnder d φ := by
  rw [sUnder_def]; exact mul_nonneg (by linarith [d.δx_pos]) (abs_nonneg _)

theorem sUnder_le_sBar (d : Discretization) (φ : ℝ) : sUnder d φ ≤ sBar d φ := by
  rw [sUnder_def, sBar_def]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [d.δx_pos])
  rw [abs_le]; constructor <;> linarith [abs_nonneg (Real.cos φ), abs_nonneg (Real.sin φ)]

theorem sBar_le_sqrt_two_div_two (d : Discretization) (φ : ℝ) :
    sBar d φ ≤ Real.sqrt 2 / 2 * d.δx := by
  rw [sBar_def]
  have hsum : |Real.cos φ| + |Real.sin φ| ≤ Real.sqrt 2 := by
    have hsq : (|Real.cos φ| + |Real.sin φ|) ^ 2 ≤ 2 := by
      have h1 : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
        rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      have h2 := two_mul_le_add_sq |Real.cos φ| |Real.sin φ|
      nlinarith
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  nlinarith [d.δx_pos]

private lemma inv_sqrt_two_le_max_abs_cos_sin (φ : ℝ) :
    (Real.sqrt 2)⁻¹ ≤ max |Real.cos φ| |Real.sin φ| := by
  have hpy : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hmax_sq : (1 : ℝ) / 2 ≤ (max |Real.cos φ| |Real.sin φ|) ^ 2 := by
    rcases le_total |Real.cos φ| |Real.sin φ| with h | h
    · rw [max_eq_right h]; have := sq_le_sq' (by linarith [abs_nonneg (Real.cos φ)]) h; linarith
    · rw [max_eq_left h]; have := sq_le_sq' (by linarith [abs_nonneg (Real.sin φ)]) h; linarith
  have hsq_inv : ((Real.sqrt 2)⁻¹) ^ 2 ≤ (max |Real.cos φ| |Real.sin φ|) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; simpa [one_div] using hmax_sq
  exact (abs_le_of_sq_le_sq' hsq_inv (le_max_of_le_left (abs_nonneg _))).2

theorem kappa_pos (φ : ℝ) : 0 < kappa φ := by
  rw [kappa_def, inv_pos]
  exact lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (inv_sqrt_two_le_max_abs_cos_sin φ)

theorem kappa_le_sqrt_two (φ : ℝ) : kappa φ ≤ Real.sqrt 2 := by
  rw [kappa_def]
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  simpa [inv_inv] using inv_anti₀ hpos (inv_sqrt_two_le_max_abs_cos_sin φ)

theorem rayWeight_neg (d : Discretization) (φ t : ℝ) :
    rayWeight d φ (-t) = rayWeight d φ t := by
  simp only [rayWeight_def d, abs_neg]

theorem rayWeight_nonneg (d : Discretization) (φ t : ℝ) : 0 ≤ rayWeight d φ t := by
  have hdx := d.δx_pos
  rw [rayWeight_def]
  refine mul_nonneg (by positivity) ?_
  split_ifs with h1 h2 h3
  · exact div_nonneg (sub_nonneg.mpr h1.2.le) (by positivity)
  · exact (kappa_pos φ).le
  · norm_num
  · exact le_rfl

private lemma sin_eq_zero_iff_of_mem_Ico {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) :
    Real.sin φ = 0 ↔ φ = 0 := by
  constructor
  · intro hsin
    rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hk_eq : k = 0 := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) * Real.pi := hk ▸ hφ.1
      have h1 : (k : ℝ) * Real.pi < (1 : ℝ) * Real.pi := by simpa [one_mul] using hk ▸ hφ.2
      have hk0 : (0 : ℤ) ≤ k := Int.cast_nonneg_iff.mp (nonneg_of_mul_nonneg_left h0 Real.pi_pos)
      have hk1 : k < 1 := (Int.cast_lt (R := ℝ)).mp
        (by simpa only [Int.cast_one] using lt_of_mul_lt_mul_right h1 Real.pi_pos.le)
      omega
    rw [hk_eq, Int.cast_zero, zero_mul] at hk; exact hk.symm
  · rintro rfl; exact Real.sin_zero

private lemma cos_eq_zero_iff_of_mem_Ico {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) :
    Real.cos φ = 0 ↔ φ = Real.pi / 2 := by
  constructor
  · intro hcos
    rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
    have hk_eq : k = 0 := by
      have h0 : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := hk ▸ hφ.1
      have h1 : (2 * (k : ℝ) + 1) * Real.pi / 2 < Real.pi := hk ▸ hφ.2
      have h0' : (0 : ℤ) ≤ 2 * k + 1 := by
        exact_mod_cast (show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by nlinarith [Real.pi_pos])
      have h1' : 2 * k + 1 < (2 : ℤ) := by
        exact_mod_cast (show 2 * (k : ℝ) + 1 < 2 by nlinarith [Real.pi_pos])
      omega
    rw [hk_eq, Int.cast_zero, mul_zero, zero_add, one_mul] at hk; exact hk
  · rintro rfl; exact Real.cos_pi_div_two

private lemma sBar_sub_sUnder_eq_min {d : Discretization} (φ : ℝ) :
    sBar d φ - sUnder d φ = d.δx * min |Real.cos φ| |Real.sin φ| := by
  rw [sBar_def, sUnder_def]
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

private lemma rayWeight_linear_at_sUnder {d : Discretization} {φ : ℝ}
    (hc : Real.cos φ ≠ 0) (hs : Real.sin φ ≠ 0) :
    (sBar d φ - sUnder d φ) / (d.δx * |Real.cos φ * Real.sin φ|) = kappa φ := by
  rw [sBar_sub_sUnder_eq_min, kappa_def, abs_mul]
  have hc' : 0 < |Real.cos φ| := abs_pos.mpr hc
  have hs' : 0 < |Real.sin φ| := abs_pos.mpr hs
  have hdx : d.δx ≠ 0 := d.δx_ne_zero
  rcases le_total |Real.cos φ| |Real.sin φ| with h | h
  · rw [min_eq_left h, max_eq_right h]; field_simp [hdx, hc'.ne', hs'.ne']
  · rw [min_eq_right h, max_eq_left h]; field_simp [hdx, hc'.ne', hs'.ne']

private lemma rayWeight_linear_le_kappa {d : Discretization} {φ t : ℝ} (ht : sUnder d φ ≤ |t|) :
    (sBar d φ - |t|) / (d.δx * |Real.cos φ * Real.sin φ|) ≤ kappa φ := by
  by_cases hcs : Real.cos φ = 0 ∨ Real.sin φ = 0
  · rcases hcs with hc | hs
    · simp only [hc, zero_mul, abs_zero, mul_zero, div_zero]; exact (kappa_pos φ).le
    · simp only [hs, mul_zero, abs_zero, mul_zero, div_zero]; exact (kappa_pos φ).le
  · push Not at hcs
    have hdenom : 0 < d.δx * |Real.cos φ * Real.sin φ| :=
      mul_pos d.δx_pos (abs_pos.mpr (mul_ne_zero hcs.1 hcs.2))
    exact (div_le_div_of_nonneg_right (by linarith) hdenom.le).trans
      (rayWeight_linear_at_sUnder hcs.1 hcs.2).le

theorem rayWeight_le_kappa_div (d : Discretization) (φ t : ℝ) :
    rayWeight d φ t ≤ kappa φ / d.δx := by
  rw [rayWeight_def, one_div, mul_comm (d.δx)⁻¹, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ d.δx_pos.le
  split_ifs with h1 h2 h3
  · exact rayWeight_linear_le_kappa h1.1
  · exact le_rfl
  · have hk1 : (1 : ℝ) ≤ kappa φ := by
      rw [kappa_def]
      exact (one_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
        (inv_sqrt_two_le_max_abs_cos_sin φ))).mpr
        (max_le (Real.abs_cos_le_one φ) (Real.abs_sin_le_one φ))
    linarith
  · exact (kappa_pos φ).le

theorem rayWeight_le_sqrt_two_div (d : Discretization) (φ t : ℝ) :
    rayWeight d φ t ≤ Real.sqrt 2 / d.δx :=
  (rayWeight_le_kappa_div d φ t).trans
    (div_le_div_of_nonneg_right (kappa_le_sqrt_two φ) d.δx_pos.le)

theorem rayWeight_eq_zero_of_sBar_lt (d : Discretization) (φ : ℝ) {t : ℝ}
    (ht : sBar d φ < |t|) : rayWeight d φ t = 0 := by
  rw [rayWeight_def]
  have h1 : ¬ (sUnder d φ ≤ |t| ∧ |t| < sBar d φ) := fun h ↦ not_lt.mpr h.2.le ht
  have h2 : ¬ (|t| < sUnder d φ) := fun h ↦ not_lt.mpr (h.le.trans (sUnder_le_sBar d φ)) ht
  have h3 : ¬ ((φ = 0 ∨ φ = Real.pi / 2) ∧ |t| = sBar d φ) := fun h ↦ ht.ne' h.2
  simp [h1, h2, h3]

private lemma rayWeight_zero_eq (d : Discretization) (t : ℝ) :
    rayWeight d 0 t =
      if |t| < d.δx / 2 then 1 / d.δx else if |t| = d.δx / 2 then 1 / (2 * d.δx) else 0 := by
  have hsB : sBar d 0 = d.δx / 2 := by simp [sBar_def]
  have hsU : sUnder d 0 = d.δx / 2 := by simp [sUnder_def]
  have hk0 : kappa 0 = 1 := by simp [kappa_def]
  have hnot : ¬ (d.δx / 2 ≤ |t| ∧ |t| < d.δx / 2) := fun h ↦ not_lt.mpr h.1 h.2
  rw [rayWeight_def, hsB, hsU, hk0]; simp only [hnot, ↓reduceIte, true_or, true_and]
  split_ifs <;> ring

private lemma rayWeight_pi_div_two_eq (d : Discretization) (t : ℝ) :
    rayWeight d (Real.pi / 2) t =
      if |t| < d.δx / 2 then 1 / d.δx else if |t| = d.δx / 2 then 1 / (2 * d.δx) else 0 := by
  have hsB : sBar d (Real.pi / 2) = d.δx / 2 := by simp [sBar_def]
  have hsU : sUnder d (Real.pi / 2) = d.δx / 2 := by simp [sUnder_def]
  have hkpi : kappa (Real.pi / 2) = 1 := by simp [kappa_def]
  have hnot : ¬ (d.δx / 2 ≤ |t| ∧ |t| < d.δx / 2) := fun h ↦ not_lt.mpr h.1 h.2
  rw [rayWeight_def, hsB, hsU, hkpi]; simp only [hnot, ↓reduceIte, or_true, true_and]
  split_ifs <;> ring

private lemma axis_step_antitone {c x y : ℝ} (hc : 0 < c) (hxy : x ≤ y) :
    (if y < c then 1 / (2 * c) else if y = c then 1 / (4 * c) else 0) ≤
      (if x < c then 1 / (2 * c) else if x = c then 1 / (4 * c) else 0) := by
  rcases lt_trichotomy y c with hy_lt | rfl | hy_gt
  · have hx_lt : x < c := hxy.trans_lt hy_lt; simp [hy_lt, hx_lt]
  · simp only [lt_irrefl, ↓reduceIte]
    rcases eq_or_lt_of_le hxy with rfl | hx_lt
    · simp
    · simp only [hx_lt, ↓reduceIte]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · simp only [not_lt.mpr hy_gt.le, hy_gt.ne', ↓reduceIte]; split_ifs <;> positivity

private lemma rayWeight_oblique_eq (d : Discretization) {φ : ℝ}
    (hcos : Real.cos φ ≠ 0) (hsin : Real.sin φ ≠ 0) (t : ℝ) :
    rayWeight d φ t =
      (1 / d.δx) * min (kappa φ)
        (max 0 ((sBar d φ - |t|) / (d.δx * |Real.cos φ * Real.sin φ|))) := by
  have hnot0 : ¬ (φ = 0 ∨ φ = Real.pi / 2) := by
    rintro (rfl | rfl)
    · exact hsin Real.sin_zero
    · exact hcos Real.cos_pi_div_two
  have hdenom : 0 < d.δx * |Real.cos φ * Real.sin φ| :=
    mul_pos d.δx_pos (abs_pos.mpr (mul_ne_zero hcos hsin))
  rw [rayWeight_def]; simp only [hnot0, false_and, ↓reduceIte]; congr 1
  rcases lt_or_ge |t| (sUnder d φ) with hU | hU
  · have hnot : ¬ (sUnder d φ ≤ |t| ∧ |t| < sBar d φ) := fun h ↦ not_lt.mpr h.1 hU
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hU))]
    have hle : kappa φ ≤ (sBar d φ - |t|) / (d.δx * |Real.cos φ * Real.sin φ|) := by
      rw [← rayWeight_linear_at_sUnder hcos hsin]
      exact div_le_div_of_nonneg_right (by linarith) hdenom.le
    rw [max_eq_right ((kappa_pos φ).le.trans hle), min_eq_left hle]
  · rcases lt_or_ge |t| (sBar d φ) with hB | hB
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hU, hB⟩)),
        max_eq_right (div_nonneg (by linarith) hdenom.le),
        min_eq_right (rayWeight_linear_le_kappa hU)]
    · have hnot1 : ¬ (sUnder d φ ≤ |t| ∧ |t| < sBar d φ) := fun h ↦ not_lt.mpr hB h.2
      have hnot2 : ¬ (|t| < sUnder d φ) := fun h ↦ not_lt.mpr (hB.trans' (sUnder_le_sBar d φ)) h
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h)),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenom.le),
        min_eq_right (kappa_pos φ).le]

theorem rayWeight_antitoneOn_Ici (d : Discretization) {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) :
    AntitoneOn (rayWeight d φ) (Ici 0) := by
  have hdx := d.δx_pos
  intro x hx y hy hxy
  have hax : |x| = x := abs_of_nonneg hx
  have hay : |y| = y := abs_of_nonneg hy
  rcases eq_or_ne (Real.sin φ) 0 with hsin | hsin
  · obtain rfl := (sin_eq_zero_iff_of_mem_Ico hφ).mp hsin
    rw [rayWeight_zero_eq, rayWeight_zero_eq, hax, hay]
    simpa [show 2 * (d.δx / 2) = d.δx by ring, show 4 * (d.δx / 2) = 2 * d.δx by ring] using
      axis_step_antitone (c := d.δx / 2) (by linarith) hxy
  · rcases eq_or_ne (Real.cos φ) 0 with hcos | hcos
    · obtain rfl := (cos_eq_zero_iff_of_mem_Ico hφ).mp hcos
      rw [rayWeight_pi_div_two_eq, rayWeight_pi_div_two_eq, hax, hay]
      simpa [show 2 * (d.δx / 2) = d.δx by ring, show 4 * (d.δx / 2) = 2 * d.δx by ring] using
        axis_step_antitone (c := d.δx / 2) (by linarith) hxy
    · rw [rayWeight_oblique_eq d hcos hsin x, rayWeight_oblique_eq d hcos hsin y, hax, hay]
      have hdenom : 0 < d.δx * |Real.cos φ * Real.sin φ| :=
        mul_pos hdx (abs_pos.mpr (mul_ne_zero hcos hsin))
      exact mul_le_mul_of_nonneg_left (min_le_min_left _ (max_le_max_left _
        (div_le_div_of_nonneg_right (by linarith) hdenom.le))) (by positivity)

/-! ### Part 2: Chord-length identity for `pixelBasis` and unit integral of `rayWeight` -/

private noncomputable def pixelShiftEquiv (d : Discretization) (i j : Fin d.Nx) :
    (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  planarEuclideanEquiv.toHomeomorph.trans (Homeomorph.addRight (d.pixelCenter i j))

private lemma pixelShiftEquiv_preimage_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    pixelShiftEquiv d i j ⁻¹' d.pixelSquare i j =
      planarCenteredRect (d.δx / 2) (d.δx / 2) := by
  ext ⟨x, y⟩; simp [pixelShiftEquiv, d.mem_pixelSquare_iff, mem_planarCenteredRect_iff]

private lemma pixelShiftEquiv_preimage_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    pixelShiftEquiv d i j ⁻¹' d.pixelOpenSquare i j =
      planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
  ext ⟨x, y⟩; simp [pixelShiftEquiv, d.mem_pixelOpenSquare_iff, mem_planarCenteredOpenRect_iff]

private lemma measurePreserving_pixelShiftEquiv (d : Discretization) (i j : Fin d.Nx) :
    MeasurePreserving (pixelShiftEquiv d i j) volume volume :=
  (measurePreserving_add_right volume (d.pixelCenter i j)).comp
    measurePreserving_planarEuclideanEquiv

private lemma measurableSet_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    MeasurableSet (d.pixelSquare i j) := by
  have heq : (d.pixelSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =
      (pixelShiftEquiv d i j).symm ⁻¹' planarCenteredRect (d.δx / 2) (d.δx / 2) := by
    rw [← pixelShiftEquiv_preimage_pixelSquare d i j]; ext x; simp
  rw [heq]
  exact ((isClosed_planarCenteredRect (d.δx / 2) (d.δx / 2)).preimage
    (pixelShiftEquiv d i j).symm.continuous).measurableSet

private lemma measurableSet_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    MeasurableSet (d.pixelOpenSquare i j) := by
  have heq : (d.pixelOpenSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =
      (pixelShiftEquiv d i j).symm ⁻¹' planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
    rw [← pixelShiftEquiv_preimage_pixelOpenSquare d i j]; ext x; simp
  have hopen : IsOpen (planarCenteredOpenRect (d.δx / 2) (d.δx / 2)) := by
    rw [planarCenteredOpenRect_eq_prod]; exact isOpen_Ioo.prod isOpen_Ioo
  rw [heq]; exact (hopen.preimage (pixelShiftEquiv d i j).symm.continuous).measurableSet

private lemma pixelOpenSquare_subset_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    d.pixelOpenSquare i j ⊆ d.pixelSquare i j := by
  intro x hx; rw [d.mem_pixelOpenSquare_iff] at hx; rw [d.mem_pixelSquare_iff]
  exact ⟨hx.1.le, hx.2.le⟩

private lemma frontier_pixelSquare_eq (d : Discretization) (i j : Fin d.Nx) :
    frontier (d.pixelSquare i j) = d.pixelSquare i j \ d.pixelOpenSquare i j := by
  let e := pixelShiftEquiv d i j
  have h1 : (d.pixelSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm ⁻¹' planarCenteredRect (d.δx / 2) (d.δx / 2) := by
    rw [← pixelShiftEquiv_preimage_pixelSquare d i j]; ext x; simp [e]
  have h2 : (d.pixelOpenSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm ⁻¹' planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
    rw [← pixelShiftEquiv_preimage_pixelOpenSquare d i j]; ext x; simp [e]
  have hfront : frontier (planarCenteredRect (d.δx / 2) (d.δx / 2)) =
      planarCenteredRect (d.δx / 2) (d.δx / 2) \ planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
    rw [frontier, (isClosed_planarCenteredRect (d.δx / 2) (d.δx / 2)).closure_eq,
      planarCenteredRect_eq_prod, planarCenteredOpenRect_eq_prod, interior_prod_eq, interior_Icc]
  rw [h1, h2, ← e.symm.preimage_frontier, hfront, Set.preimage_sdiff]

private lemma pixelBasis_eq_half_add (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d.pixelBasis i j x =
      (1 / 2 : ℝ) * ((d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x +
        (d.pixelOpenSquare i j).indicator (fun _ ↦ (1 : ℝ)) x) := by
  rw [d.pixelBasis_apply, frontier_pixelSquare_eq]
  by_cases hsq : x ∈ d.pixelSquare i j <;> by_cases hop : x ∈ d.pixelOpenSquare i j
  · have hnot : x ∉ d.pixelSquare i j \ d.pixelOpenSquare i j := fun h ↦ h.2 hop
    simp [hsq, hop, hnot]; norm_num
  · have hmem : x ∈ d.pixelSquare i j \ d.pixelOpenSquare i j := ⟨hsq, hop⟩
    simp [hsq, hop, hmem]; norm_num
  · exact absurd (pixelOpenSquare_subset_pixelSquare d i j hop) hsq
  · have hnot : x ∉ d.pixelSquare i j \ d.pixelOpenSquare i j := fun h ↦ hsq h.1
    simp [hsq, hop, hnot]

private lemma linePoint_sub_pixelCenter_eq (d : Discretization) (i j : Fin d.Nx) (φ s t : ℝ) :
    let p := s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ
    let u₀ := -(d.pixelCenter i j).ofLp 0 * Real.sin φ +
      (d.pixelCenter i j).ofLp 1 * Real.cos φ
    ((s • unitDir φ + t • unitPerp φ) - d.pixelCenter i j).ofLp 0 =
        (planarRadonLinePoint φ p (t - u₀)).1 ∧
      ((s • unitDir φ + t • unitPerp φ) - d.pixelCenter i j).ofLp 1 =
        (planarRadonLinePoint φ p (t - u₀)).2 := by
  dsimp only; rw [inner_eq_coord]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_ofLp_zero,
    unitDir_ofLp_one, unitPerp_ofLp_zero, unitPerp_ofLp_one, planarRadonLinePoint_fst,
    planarRadonLinePoint_snd]
  have hpy := Real.cos_sq_add_sin_sq φ
  constructor
  · linear_combination ((d.pixelCenter i j).ofLp 0) * hpy
  · linear_combination ((d.pixelCenter i j).ofLp 1) * hpy

private lemma indicator_line_shift_eq (d : Discretization) (i j : Fin d.Nx) (φ s : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (R : Set (ℝ × ℝ))
    (hSR : ∀ t : ℝ, s • unitDir φ + t • unitPerp φ ∈ S ↔
      planarRadonLinePoint φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ)
        (t - (-(d.pixelCenter i j).ofLp 0 * Real.sin φ +
          (d.pixelCenter i j).ofLp 1 * Real.cos φ)) ∈ R) :
    (fun t : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (s • unitDir φ + t • unitPerp φ)) =
      fun t : ℝ ↦ R.indicator (fun _ ↦ (1 : ℝ))
        (planarRadonLinePoint φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ)
          (t - (-(d.pixelCenter i j).ofLp 0 * Real.sin φ +
            (d.pixelCenter i j).ofLp 1 * Real.cos φ))) := by
  ext t; classical
  by_cases h : s • unitDir φ + t • unitPerp φ ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hSR t).mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hSR t).mpr h)]

private lemma mem_pixelSquare_line_iff (d : Discretization) (i j : Fin d.Nx) (φ s t : ℝ) :
    s • unitDir φ + t • unitPerp φ ∈ d.pixelSquare i j ↔
      planarRadonLinePoint φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ)
        (t - (-(d.pixelCenter i j).ofLp 0 * Real.sin φ +
          (d.pixelCenter i j).ofLp 1 * Real.cos φ)) ∈
        planarCenteredRect (d.δx / 2) (d.δx / 2) := by
  have h := linePoint_sub_pixelCenter_eq d i j φ s t
  rw [d.mem_pixelSquare_iff, mem_planarCenteredRect_iff, ← PiLp.sub_apply, ← PiLp.sub_apply,
    h.1, h.2]

private lemma mem_pixelOpenSquare_line_iff (d : Discretization) (i j : Fin d.Nx) (φ s t : ℝ) :
    s • unitDir φ + t • unitPerp φ ∈ d.pixelOpenSquare i j ↔
      planarRadonLinePoint φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ)
        (t - (-(d.pixelCenter i j).ofLp 0 * Real.sin φ +
          (d.pixelCenter i j).ofLp 1 * Real.cos φ)) ∈
        planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
  have h := linePoint_sub_pixelCenter_eq d i j φ s t
  rw [d.mem_pixelOpenSquare_iff, mem_planarCenteredOpenRect_iff, ← PiLp.sub_apply, ← PiLp.sub_apply,
    h.1, h.2]

private lemma integrable_pixelSquare_line (d : Discretization) (i j : Fin d.Nx) (φ s : ℝ) :
    Integrable (fun t : ℝ ↦
      (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) (s • unitDir φ + t • unitPerp φ)) volume := by
  have ha : 0 ≤ d.δx / 2 := by linarith [d.δx_pos]
  rw [indicator_line_shift_eq d i j φ s _ _ (mem_pixelSquare_line_iff d i j φ s)]
  exact (integrable_planarRadonLinePoint_indicator_planarCenteredRect ha ha 1 φ _).comp_sub_right _

private lemma integrable_pixelOpenSquare_line (d : Discretization) (i j : Fin d.Nx) (φ s : ℝ) :
    Integrable (fun t : ℝ ↦
      (d.pixelOpenSquare i j).indicator (fun _ ↦ (1 : ℝ))
        (s • unitDir φ + t • unitPerp φ)) volume := by
  rw [indicator_line_shift_eq d i j φ s _ _ (mem_pixelOpenSquare_line_iff d i j φ s)]
  exact (integrable_planarRadonLinePoint_indicator_planarCenteredOpenRect
    (d.δx / 2) (d.δx / 2) 1 φ _).comp_sub_right _

theorem integrable_pixelBasis_line (d : Discretization) (i j : Fin d.Nx) (φ s : ℝ) :
    Integrable (fun t : ℝ ↦ d.pixelBasis i j (s • unitDir φ + t • unitPerp φ)) volume := by
  simp_rw [pixelBasis_eq_half_add]
  exact ((integrable_pixelSquare_line d i j φ s).add
    (integrable_pixelOpenSquare_line d i j φ s)).const_mul (1 / 2)

private lemma integral_pixelSquare_line (d : Discretization) (i j : Fin d.Nx) (φ s : ℝ) :
    (∫ t : ℝ, (d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ))
        (s • unitDir φ + t • unitPerp φ)) =
      planarRadonTransform (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2))
        (fun _ ↦ (1 : ℝ))) φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ) := by
  rw [planarRadonTransform_apply, indicator_line_shift_eq d i j φ s _ _
    (mem_pixelSquare_line_iff d i j φ s)]
  exact integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ (planarCenteredRect (d.δx / 2) (d.δx / 2)).indicator (fun _ ↦ (1 : ℝ))
      (planarRadonLinePoint φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ) u)) _

private lemma integral_pixelOpenSquare_line (d : Discretization) (i j : Fin d.Nx) (φ s : ℝ) :
    (∫ t : ℝ, (d.pixelOpenSquare i j).indicator (fun _ ↦ (1 : ℝ))
        (s • unitDir φ + t • unitPerp φ)) =
      planarRadonTransform (Set.indicator (planarCenteredOpenRect (d.δx / 2) (d.δx / 2))
        (fun _ ↦ (1 : ℝ))) φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ) := by
  rw [planarRadonTransform_apply, indicator_line_shift_eq d i j φ s _ _
    (mem_pixelOpenSquare_line_iff d i j φ s)]
  exact integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ (planarCenteredOpenRect (d.δx / 2) (d.δx / 2)).indicator (fun _ ↦ (1 : ℝ))
      (planarRadonLinePoint φ (s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ) u)) _

private lemma axis_chord_avg_eq {dx u : ℝ} (hdx : dx ≠ 0) :
    (1 / 2 : ℝ) * ((if u ≤ dx / 2 then 2 * (dx / 2) * 1 else 0) +
        (if u < dx / 2 then 2 * (dx / 2) * 1 else 0)) =
      dx ^ 2 * (if u < dx / 2 then 1 / dx else if u = dx / 2 then 1 / (2 * dx) else 0) := by
  rcases lt_trichotomy u (dx / 2) with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt.le)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    field_simp [hdx]; ring
  · have hnot : ¬ (dx / 2 < dx / 2) := lt_irrefl _
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    field_simp [hdx]; ring
  · have hnot1 : ¬ (u ≤ dx / 2) := not_le.mpr hgt
    have hnot2 : ¬ (u < dx / 2) := not_lt.mpr hgt.le
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt.ne' h))]
    ring

private lemma openRect_radon_of_preimage {a p : ℝ} (ha : 0 < a) (φ : ℝ)
    (hpre : planarRadonLinePoint φ p ⁻¹' planarCenteredOpenRect a a =
      if |p| < a then Ioo (-a) a else ∅) :
    planarRadonTransform (Set.indicator (planarCenteredOpenRect a a) (fun _ ↦ (1 : ℝ))) φ p =
      if |p| < a then 2 * a * 1 else 0 := by
  split_ifs at hpre ⊢ with hp
  · rw [planarRadonTransform_indicator_of_preimage_eq_Ioo 1 hpre (by linarith)]; ring
  · exact planarRadonTransform_indicator_of_preimage_eq_empty 1 hpre

theorem realRadonTransform_pixelBasis (d : Discretization) (i j : Fin d.Nx)
    {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) (s : ℝ) :
    realRadonTransform (d.pixelBasis i j) (unitCircleMap φ) s =
      d.δx ^ 2 * rayWeight d φ (⟪d.pixelCenter i j, unitDir φ⟫_ℝ - s) := by
  have hdx := d.δx_pos
  have ha : 0 ≤ d.δx / 2 := by linarith
  rw [realRadonTransform_apply]
  simp_rw [← unitDir_def, ← unitPerp_def, pixelBasis_eq_half_add]
  rw [integral_const_mul, integral_add (integrable_pixelSquare_line d i j φ s)
    (integrable_pixelOpenSquare_line d i j φ s), integral_pixelSquare_line,
    integral_pixelOpenSquare_line]
  set t₀ : ℝ := ⟪d.pixelCenter i j, unitDir φ⟫_ℝ - s
  have habs_p : |s - ⟪d.pixelCenter i j, unitDir φ⟫_ℝ| = |t₀| := by
    rw [← abs_neg]; congr 1; ring
  rcases eq_or_ne (Real.sin φ) 0 with hsin | hsin
  · obtain rfl := (sin_eq_zero_iff_of_mem_Ico hφ).mp hsin
    rw [planarRadonTransform_indicator_planarCenteredRect_of_sin_eq_zero ha Real.sin_zero,
      openRect_radon_of_preimage (by linarith) 0
        (preimage_planarRadonLinePoint_planarCenteredOpenRect_of_sin_eq_zero Real.sin_zero _ _ _),
      habs_p, rayWeight_zero_eq]
    exact axis_chord_avg_eq hdx.ne'
  · rcases eq_or_ne (Real.cos φ) 0 with hcos | hcos
    · obtain rfl := (cos_eq_zero_iff_of_mem_Ico hφ).mp hcos
      rw [planarRadonTransform_indicator_planarCenteredRect_of_cos_eq_zero ha Real.cos_pi_div_two,
        openRect_radon_of_preimage (by linarith) (Real.pi / 2)
          (preimage_planarRadonLinePoint_planarCenteredOpenRect_of_cos_eq_zero
            Real.cos_pi_div_two _ _ _), habs_p, rayWeight_pi_div_two_eq]
      exact axis_chord_avg_eq hdx.ne'
    · rw [planarRadonTransform_indicator_planarCenteredOpenRect hsin hcos,
        planarRadonTransform_indicator_planarCenteredRect_of_ne_zero ha ha hsin hcos,
        habs_p, rayWeight_oblique_eq d hcos hsin t₀]
      have hmin : min (2 * (d.δx / 2) / |Real.sin φ|) (2 * (d.δx / 2) / |Real.cos φ|) =
          d.δx * kappa φ := by
        rw [kappa_eq_min_inv hcos hsin]
        have hc' : 0 < |Real.cos φ| := abs_pos.mpr hcos
        have hs' : 0 < |Real.sin φ| := abs_pos.mpr hsin
        rcases le_total |Real.cos φ| |Real.sin φ| with h | h
        · rw [min_eq_left (div_le_div_of_nonneg_left (by linarith) hc' h),
            min_eq_right (inv_anti₀ hc' h)]; ring
        · rw [min_eq_right (div_le_div_of_nonneg_left (by linarith) hs' h),
            min_eq_left (inv_anti₀ hs' h)]; ring
      have hlin : (d.δx / 2 * |Real.cos φ| + d.δx / 2 * |Real.sin φ| - |t₀|) /
          (|Real.sin φ| * |Real.cos φ|) =
          d.δx * ((sBar d φ - |t₀|) / (d.δx * |Real.cos φ * Real.sin φ|)) := by
        rw [sBar_def, abs_mul]
        have hc' : |Real.cos φ| ≠ 0 := abs_ne_zero.mpr hcos
        have hs' : |Real.sin φ| ≠ 0 := abs_ne_zero.mpr hsin
        field_simp [hdx.ne', hc', hs']
      set L : ℝ := (sBar d φ - |t₀|) / (d.δx * |Real.cos φ * Real.sin φ|)
      have hmax0 : max (0 : ℝ) (d.δx * min (kappa φ) L) =
          d.δx * min (kappa φ) (max 0 L) := by
        calc max (0 : ℝ) (d.δx * min (kappa φ) L)
            = max (d.δx * 0) (d.δx * min (kappa φ) L) := by rw [mul_zero]
          _ = d.δx * max 0 (min (kappa φ) L) := (mul_max_of_nonneg _ _ hdx.le).symm
          _ = d.δx * min (max 0 (kappa φ)) (max 0 L) := by rw [max_min_distrib_left]
          _ = d.δx * min (kappa φ) (max 0 L) := by rw [max_eq_right (kappa_pos φ).le]
      rw [hmin, hlin, ← mul_min_of_nonneg _ _ hdx.le, hmax0]
      field_simp [hdx.ne']; ring

private lemma ae_rayWeight_shift_eq_planarRadonTransform (d : Discretization)
    {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) :
    let i : Fin d.Nx := ⟨0, d.hNx⟩
    let c₀ := ⟪d.pixelCenter i i, unitDir φ⟫_ℝ
    (fun s : ℝ ↦ d.δx ^ 2 * rayWeight d φ (s - c₀)) =ᵐ[volume]
      fun s : ℝ ↦ planarRadonTransform
        (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2)) (fun _ ↦ (1 : ℝ)))
        φ (s - c₀) := by
  dsimp only
  set i : Fin d.Nx := ⟨0, d.hNx⟩
  set c₀ : ℝ := ⟪d.pixelCenter i i, unitDir φ⟫_ℝ
  have hdx := d.δx_pos
  have ha : 0 ≤ d.δx / 2 := by linarith
  have hnull : volume ({c₀ + d.δx / 2, c₀ - d.δx / 2} : Set ℝ) = 0 :=
    Set.Finite.measure_zero (by simp) volume
  refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun s hs ↦ ?_
  dsimp only
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  have hne : |s - c₀| ≠ d.δx / 2 := by
    intro habs
    rcases (abs_eq (by linarith : 0 ≤ d.δx / 2)).mp habs with h1 | h2
    · exact hs.1 (by linarith)
    · exact hs.2 (by linarith)
  have haxis : ∀ {ψ : ℝ},
      planarRadonTransform (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2))
        (fun _ ↦ (1 : ℝ))) ψ (s - c₀) = (if |s - c₀| ≤ d.δx / 2 then 2 * (d.δx / 2) * 1 else 0) →
      rayWeight d ψ (s - c₀) = (if |s - c₀| < d.δx / 2 then 1 / d.δx
        else if |s - c₀| = d.δx / 2 then 1 / (2 * d.δx) else 0) →
      d.δx ^ 2 * rayWeight d ψ (s - c₀) =
        planarRadonTransform (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2))
          (fun _ ↦ (1 : ℝ))) ψ (s - c₀) := by
    intro ψ hR hW; rw [hR, hW]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, hlt.le, ↓reduceIte]; field_simp [hdx.ne']
    · have hnot1 : ¬ |s - c₀| < d.δx / 2 := not_lt.mpr hgt.le
      have hnot2 : ¬ |s - c₀| ≤ d.δx / 2 := not_le.mpr hgt
      simp only [hnot1, hnot2, hne, ↓reduceIte, mul_zero]
  rcases eq_or_ne (Real.sin φ) 0 with hsin | hsin
  · obtain rfl := (sin_eq_zero_iff_of_mem_Ico hφ).mp hsin
    exact haxis
      (planarRadonTransform_indicator_planarCenteredRect_of_sin_eq_zero ha Real.sin_zero
        (d.δx / 2) 1 (s - c₀))
      (rayWeight_zero_eq d _)
  · rcases eq_or_ne (Real.cos φ) 0 with hcos | hcos
    · obtain rfl := (cos_eq_zero_iff_of_mem_Ico hφ).mp hcos
      exact haxis
        (planarRadonTransform_indicator_planarCenteredRect_of_cos_eq_zero ha
          Real.cos_pi_div_two (d.δx / 2) 1 (s - c₀))
        (rayWeight_pi_div_two_eq d _)
    · have hrad := realRadonTransform_pixelBasis d i i hφ s
      rw [realRadonTransform_apply] at hrad
      simp_rw [← unitDir_def, ← unitPerp_def, pixelBasis_eq_half_add] at hrad
      rw [integral_const_mul, integral_add (integrable_pixelSquare_line d i i φ s)
        (integrable_pixelOpenSquare_line d i i φ s), integral_pixelSquare_line,
        integral_pixelOpenSquare_line,
        planarRadonTransform_indicator_planarCenteredOpenRect hsin hcos, ← two_mul, ← mul_assoc,
        one_div_mul_cancel two_ne_zero, one_mul,
        show ⟪d.pixelCenter i i, unitDir φ⟫_ℝ - s = -(s - c₀) by ring, rayWeight_neg] at hrad
      exact hrad.symm

theorem integrable_rayWeight (d : Discretization) {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) :
    Integrable (rayWeight d φ) volume := by
  have ha : 0 ≤ d.δx / 2 := by linarith [d.δx_pos]
  let i : Fin d.Nx := ⟨0, d.hNx⟩
  let c₀ : ℝ := ⟪d.pixelCenter i i, unitDir φ⟫_ℝ
  have hG : Integrable (planarRadonTransform
      (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2)) (fun _ ↦ (1 : ℝ))) φ) volume :=
    integrable_planarRadonTransform (integrable_indicator_planarCenteredRect ha ha 1) φ
  have hshift1 : Integrable (fun s : ℝ ↦ rayWeight d φ (s - c₀)) volume := by
    refine (((hG.comp_sub_right c₀).congr
      (ae_rayWeight_shift_eq_planarRadonTransform d hφ).symm).const_mul (d.δx ^ 2)⁻¹).congr
      (.of_forall fun s ↦ ?_)
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 d.δx_ne_zero), one_mul]
  simpa using hshift1.comp_add_right c₀

theorem integral_rayWeight (d : Discretization) {φ : ℝ} (hφ : φ ∈ Ico 0 Real.pi) :
    ∫ t : ℝ, rayWeight d φ t = 1 := by
  have hdx := d.δx_pos
  have ha : 0 ≤ d.δx / 2 := by linarith
  let i : Fin d.Nx := ⟨0, d.hNx⟩
  let c₀ : ℝ := ⟪d.pixelCenter i i, unitDir φ⟫_ℝ
  have hG_int : (∫ s : ℝ, planarRadonTransform
      (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2)) (fun _ ↦ (1 : ℝ))) φ s) =
      d.δx ^ 2 := by
    rw [integral_planarRadonTransform_indicator_planarCenteredRect ha ha 1 φ]; ring
  calc ∫ t : ℝ, rayWeight d φ t
      = ∫ s : ℝ, rayWeight d φ (s - c₀) := (integral_sub_right_eq_self _ c₀).symm
    _ = (d.δx ^ 2)⁻¹ * ∫ s : ℝ, d.δx ^ 2 * rayWeight d φ (s - c₀) := by
        rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hdx.ne'), one_mul]
    _ = (d.δx ^ 2)⁻¹ * ∫ s : ℝ, planarRadonTransform
          (Set.indicator (planarCenteredRect (d.δx / 2) (d.δx / 2)) (fun _ ↦ (1 : ℝ)))
          φ (s - c₀) := by
        congr 1; exact integral_congr_ae (ae_rayWeight_shift_eq_planarRadonTransform d hφ)
    _ = (d.δx ^ 2)⁻¹ * d.δx ^ 2 := by rw [integral_sub_right_eq_self _ c₀, hG_int]
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hdx.ne')

/-! ### Part 3: Lemma 1 Part 1 (`equ_lemma_exact_on_U`,
  tag `(\mathrm{exact}^{\mathrm{rd}})`) and Counterexample -/

theorem lemma1_ray_exact_fullPlane (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    (q : Fin d.Nphi) (p : Fin d.Ns) :
    realRadonTransform (d.pixelFunc c) (unitCircleMap (d.phi q)) (d.detCenter p) =
      ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
        rayWeight d (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          (d.δx ^ 2 * c i j) := by
  have hφ : d.phi q ∈ Ico 0 Real.pi := ⟨d.hphi_nonneg q, d.hphi_lt_pi q⟩
  have hint_j : ∀ i : Fin d.Nx,
      Integrable (fun t : ℝ ↦ ∑ j : Fin d.Nx, c i j *
        d.pixelBasis i j (d.detCenter p • unitDir (d.phi q) + t • unitPerp (d.phi q))) volume :=
    fun i ↦ MeasureTheory.integrable_finsetSum Finset.univ
      fun j _ ↦ (integrable_pixelBasis_line d i j (d.phi q) (d.detCenter p)).const_mul (c i j)
  rw [realRadonTransform_apply]
  simp_rw [← unitDir_def, ← unitPerp_def, d.pixelFunc_apply]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint_j i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun j _ ↦ (integrable_pixelBasis_line d i j (d.phi q) (d.detCenter p)).const_mul (c i j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  have hrad := realRadonTransform_pixelBasis d i j hφ (d.detCenter p)
  rw [realRadonTransform_apply] at hrad
  simp_rw [← unitDir_def, ← unitPerp_def] at hrad
  rw [hrad]; ring

private lemma mem_detPixel_detCenter_iff (d : Discretization) (p p' : Fin d.Ns) :
    d.detCenter p ∈ d.detPixel p' ↔ p' = p := by
  have hds := d.δs_pos
  rw [d.detPixel_def, mem_Ico, d.detCenter_def, d.detCenter_def]
  constructor
  · rintro ⟨hlo, hhi⟩
    ring_nf at hlo hhi
    have h1 : (p' : ℝ) * d.δs < ((p : ℝ) + 1) * d.δs := by
      have : (p' : ℝ) * d.δs < (p : ℝ) * d.δs + d.δs := by linarith
      linarith
    have h2 : (p : ℝ) * d.δs < ((p' : ℝ) + 1) * d.δs := by
      have : (p : ℝ) * d.δs < (p' : ℝ) * d.δs + d.δs := by linarith
      linarith
    have h1' : p'.1 < p.1 + 1 := by
      exact_mod_cast (lt_of_mul_lt_mul_right h1 hds.le)
    have h2' : p.1 < p'.1 + 1 := by
      exact_mod_cast (lt_of_mul_lt_mul_right h2 hds.le)
    exact Fin.ext (by omega)
  · rintro rfl; constructor <;> linarith

private lemma mem_anglePixel_phi_iff (d : Discretization) (q q' : Fin d.Nphi) :
    d.phi q ∈ d.anglePixel q' ↔ q' = q := by
  rw [d.anglePixel_def, d.rawAnglePixel_def, mem_image]
  constructor
  · rintro ⟨θ, ⟨hlo, hhi⟩, hwrap⟩
    rw [Discretization.wrapPi_def] at hwrap
    split_ifs at hwrap with hneg hge
    · by_cases hq0 : q'.1 = 0
      · rw [d.angleLeft_def] at hlo; split_ifs at hlo
        have hlast : d.phi q ≤ d.phi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩ :=
          d.hphi_strictMono.monotone (Fin.mk_le_mk.mpr (by have := q.2; omega))
        linarith [d.hphi_nonneg q', d.hphi_lt_pi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩]
      · rw [d.angleLeft_def] at hlo; split_ifs at hlo
        have hprev_lt : q'.1 - 1 < d.Nphi := by have := q'.2; omega
        linarith [d.hphi_nonneg ⟨q'.1 - 1, hprev_lt⟩, d.hphi_nonneg q', d.hphi_lt_pi q]
    · by_cases hqn : q'.1 + 1 < d.Nphi
      · rw [d.angleRight_def] at hhi; split_ifs at hhi
        linarith [d.hphi_lt_pi ⟨q'.1 + 1, hqn⟩, d.hphi_lt_pi q']
      · rw [d.angleRight_def] at hhi; split_ifs at hhi
        have hfirst : d.phi ⟨0, d.hNphi⟩ ≤ d.phi q :=
          d.hphi_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        linarith [d.hphi_nonneg q, d.hphi_lt_pi q']
    · subst hwrap
      rcases lt_trichotomy q' q with hlt | rfl | hgt
      · have hqn : q'.1 + 1 < d.Nphi := lt_of_le_of_lt (Fin.lt_def.mp hlt) q.2
        rw [d.angleRight_def] at hhi; split_ifs at hhi
        have h1 : d.phi ⟨q'.1 + 1, hqn⟩ ≤ d.phi q :=
          d.hphi_strictMono.monotone (Fin.mk_le_mk.mpr (Fin.lt_def.mp hlt))
        linarith [d.hphi_strictMono hlt]
      · rfl
      · have hq0 : q'.1 ≠ 0 := by have := Fin.lt_def.mp hgt; omega
        rw [d.angleLeft_def] at hlo; split_ifs at hlo
        · contradiction
        · have hprev_lt : q'.1 - 1 < d.Nphi := by have := q'.2; omega
          have h1 : d.phi q ≤ d.phi ⟨q'.1 - 1, hprev_lt⟩ :=
            d.hphi_strictMono.monotone (Fin.mk_le_mk.mpr (by have := Fin.lt_def.mp hgt; omega))
          linarith [d.hphi_strictMono hgt]
  · rintro hqq'; subst q'
    refine ⟨d.phi q, ⟨?_, ?_⟩, ?_⟩
    · rw [d.angleLeft_def]; split_ifs with hq0
      · linarith [d.hphi_nonneg q, d.hphi_lt_pi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩]
      · have hprev_lt : q.1 - 1 < d.Nphi := by have := q.2; omega
        have : (⟨q.1 - 1, hprev_lt⟩ : Fin d.Nphi) < q := Fin.mk_lt_mk.mpr (by omega)
        linarith [d.hphi_strictMono this]
    · rw [d.angleRight_def]; split_ifs with hqn
      · have : q < ⟨q.1 + 1, hqn⟩ := Fin.mk_lt_mk.mpr (by omega)
        linarith [d.hphi_strictMono this]
      · linarith [d.hphi_nonneg ⟨0, d.hNphi⟩, d.hphi_lt_pi q]
    · rw [Discretization.wrapPi_def]
      split_ifs <;> linarith [d.hphi_nonneg q, d.hphi_lt_pi q]

private lemma convRadonFun_at_grid_point (d : Discretization) (ω : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Fin d.Nphi) (p : Fin d.Ns) :
    convRadonFun d ω f (d.phi q, d.detCenter p) =
      ∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
        ω (d.phi q) (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) *
          ∫ x in d.pixelSquare i j, f x ∂diskMeasure := by
  rw [convRadonFun_apply, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · have hmem : (d.phi q, d.detCenter p) ∈ d.anglePixel q ×ˢ d.detPixel p :=
        ⟨(mem_anglePixel_phi_iff d q q).mpr rfl, (mem_detPixel_detCenter_iff d p p).mpr rfl⟩
      simp [hmem]
    · intro p' _ hp'
      have hnot : (d.phi q, d.detCenter p) ∉ d.anglePixel q ×ˢ d.detPixel p' :=
        fun h ↦ hp' ((mem_detPixel_detCenter_iff d p p').mp h.2)
      simp [hnot]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro q' _ hq'
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    have hnot : (d.phi q, d.detCenter p) ∉ d.anglePixel q' ×ˢ d.detPixel p' :=
      fun h ↦ hq' ((mem_anglePixel_phi_iff d q q').mp h.1)
    simp [hnot]
  · intro hq; exact absurd (Finset.mem_univ q) hq

private lemma index_eq_of_pixel_overlap (d : Discretization) {i i' : Fin d.Nx} {z : ℝ}
    (h1 : |z - (((i : ℝ) + 1 / 2) * d.δx - 1)| < d.δx / 2)
    (h2 : |z - (((i' : ℝ) + 1 / 2) * d.δx - 1)| ≤ d.δx / 2) : i = i' := by
  have hdx := d.δx_pos
  rw [abs_lt] at h1; rw [abs_le] at h2
  have hlt1 : ((i : ℝ) - (i' : ℝ)) * d.δx < 1 * d.δx := by linarith
  have hlt2 : ((i' : ℝ) - (i : ℝ)) * d.δx < 1 * d.δx := by linarith
  have h1' : (i : ℝ) - (i' : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 hdx.le
  have h2' : (i' : ℝ) - (i : ℝ) < 1 := lt_of_mul_lt_mul_right hlt2 hdx.le
  have ha : i.1 < i'.1 + 1 := by
    exact_mod_cast (show (i : ℝ) < (i' : ℝ) + 1 by linarith)
  have hb : i'.1 < i.1 + 1 := by
    exact_mod_cast (show (i' : ℝ) < (i : ℝ) + 1 by linarith)
  exact Fin.ext (by omega)

private lemma pixelOpenSquare_disjoint (d : Discretization) {i j i' j' : Fin d.Nx}
    (hij : (i, j) ≠ (i', j')) : Disjoint (d.pixelOpenSquare i j) (d.pixelSquare i' j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [d.mem_pixelOpenSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one] at hx
  rw [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one] at hx'
  exact hij (Prod.ext (index_eq_of_pixel_overlap d hx.1 hx'.1)
    (index_eq_of_pixel_overlap d hx.2 hx'.2))

private lemma pixelFunc_eq_on_pixelOpenSquare (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    (i j : Fin d.Nx) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ d.pixelOpenSquare i j) :
    d.pixelFunc c x = c i j := by
  have hzero : ∀ {i' j' : Fin d.Nx}, (i', j') ≠ (i, j) → d.pixelBasis i' j' x = 0 := by
    intro i' j' hij
    have hdisj : x ∉ d.pixelSquare i' j' :=
      Set.disjoint_left.mp (pixelOpenSquare_disjoint d hij.symm) hx
    rw [pixelBasis_eq_half_add, Set.indicator_of_notMem hdisj,
      Set.indicator_of_notMem (fun h ↦ hdisj (pixelOpenSquare_subset_pixelSquare d i' j' h))]
    norm_num
  rw [d.pixelFunc_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · have h1 : d.pixelBasis i j x = 1 := by
        rw [pixelBasis_eq_half_add,
          Set.indicator_of_mem (pixelOpenSquare_subset_pixelSquare d i j hx),
          Set.indicator_of_mem hx]
        norm_num
      rw [h1, mul_one]
    · intro j' _ hj'; rw [hzero (fun h ↦ hj' (Prod.mk.inj h).2), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by rw [hzero (fun h ↦ hi' (Prod.mk.inj h).1), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma volume_pixelSquare_diff_open (d : Discretization) (i j : Fin d.Nx) :
    volume (d.pixelSquare i j \ d.pixelOpenSquare i j) = 0 := by
  have ha : 0 ≤ d.δx / 2 := by linarith [d.δx_pos]
  have hpre : (pixelShiftEquiv d i j) ⁻¹' (d.pixelSquare i j \ d.pixelOpenSquare i j) =
      planarCenteredRect (d.δx / 2) (d.δx / 2) \
        planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
    rw [Set.preimage_sdiff, pixelShiftEquiv_preimage_pixelSquare,
      pixelShiftEquiv_preimage_pixelOpenSquare]
  have hnull : NullMeasurableSet (d.pixelSquare i j \ d.pixelOpenSquare i j) volume :=
    ((measurableSet_pixelSquare d i j).diff (measurableSet_pixelOpenSquare d i j)).nullMeasurableSet
  rw [← (measurePreserving_pixelShiftEquiv d i j).measure_preimage hnull, hpre]
  have hsub : planarCenteredOpenRect (d.δx / 2) (d.δx / 2) ⊆
      planarCenteredRect (d.δx / 2) (d.δx / 2) := fun _ ⟨hx, hy⟩ ↦ ⟨hx.le, hy.le⟩
  have hmeas : MeasurableSet (planarCenteredOpenRect (d.δx / 2) (d.δx / 2)) := by
    rw [planarCenteredOpenRect_eq_prod]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_open : volume (planarCenteredOpenRect (d.δx / 2) (d.δx / 2)) =
      ENNReal.ofReal (4 * (d.δx / 2) * (d.δx / 2)) := by
    rw [planarCenteredOpenRect_eq_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  rw [measure_sdiff hsub hmeas.nullMeasurableSet (by rw [hvol_open]; exact ENNReal.ofReal_ne_top),
    volume_planarCenteredRect ha ha, hvol_open, tsub_self]

private lemma volume_real_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    volume.real (d.pixelSquare i j) = d.δx ^ 2 := by
  have ha : 0 ≤ d.δx / 2 := by linarith [d.δx_pos]
  rw [Measure.real_def,
    ← (measurePreserving_pixelShiftEquiv d i j).measure_preimage
      (measurableSet_pixelSquare d i j).nullMeasurableSet,
    pixelShiftEquiv_preimage_pixelSquare, volume_planarCenteredRect ha ha,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma setIntegral_pixelFunc_diskMeasure (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    (hsupp : ∀ i j, c i j ≠ 0 → d.pixelSquare i j ⊆ Metric.closedBall 0 1) (i j : Fin d.Nx) :
    ∫ x in d.pixelSquare i j, d.pixelFunc c x ∂diskMeasure = d.δx ^ 2 * c i j := by
  have hae_open : ∀ᵐ x ∂diskMeasure, x ∈ d.pixelSquare i j → d.pixelFunc c x = c i j := by
    have hnull : diskMeasure (d.pixelSquare i j \ d.pixelOpenSquare i j) = 0 := by
      rw [diskMeasure_def]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans
        (volume_pixelSquare_diff_open d i j).le) zero_le
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun x hx hsq ↦ ?_
    exact pixelFunc_eq_on_pixelOpenSquare d c i j (by by_contra hnot; exact hx ⟨hsq, hnot⟩)
  rw [setIntegral_congr_ae (measurableSet_pixelSquare d i j) hae_open, setIntegral_const,
    smul_eq_mul]
  by_cases hcij : c i j = 0
  · simp [hcij]
  · have hsub := hsupp i j hcij
    have hrest : diskMeasure.restrict (d.pixelSquare i j) =
        volume.restrict (d.pixelSquare i j) := by
      rw [diskMeasure_def, Measure.restrict_restrict (measurableSet_pixelSquare d i j)]
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      constructor
      · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
      · refine measure_mono_null (fun x hx ↦ ?_) volume_sphere_zero
        rcases hx with ⟨hsq, hnot⟩
        have hnotb : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
          fun hb ↦ hnot ⟨hsq, hb⟩
        rw [Metric.mem_sphere, dist_zero_right]
        exact le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hsq)
          (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hnotb))
    have hreal : diskMeasure.real (d.pixelSquare i j) = d.δx ^ 2 := by
      rw [Measure.real_def, ← Measure.restrict_apply_univ, hrest, Measure.restrict_apply_univ,
        ← Measure.real_def, volume_real_pixelSquare]
    rw [hreal, mul_comm]

theorem lemma1_ray_exact_on_disk (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ)
    (hsupp : ∀ i j, c i j ≠ 0 → d.pixelSquare i j ⊆ Metric.closedBall 0 1)
    (q : Fin d.Nphi) (p : Fin d.Ns) :
    radonFun (d.pixelFunc c) (d.phi q, d.detCenter p) =
      rayRadonFun d (d.pixelFunc c) (d.phi q, d.detCenter p) := by
  have hrad_eq : radonFun (d.pixelFunc c) (d.phi q, d.detCenter p) =
      realRadonTransform (d.pixelFunc c) (unitCircleMap (d.phi q)) (d.detCenter p) := by
    rw [radonFun_apply, radonDiskFun_apply, realRadonTransform_apply, realRadonTransform_apply]
    set s := d.detCenter p
    set ω := unitCircleMap (d.phi q)
    have hnull : volume ({Real.sqrt (1 - s ^ 2), -Real.sqrt (1 - s ^ 2)} : Set ℝ) = 0 :=
      Set.Finite.measure_zero (by simp) volume
    refine integral_congr_ae (Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun t ht ↦ ?_)
    dsimp only
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    have hω : ‖ω.1‖ = 1 := by simp
    have hnsq : ‖s • ω.1 + t • perpUnit2 ω.1‖ ^ 2 = s ^ 2 + t ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_right, norm_smul,
        norm_smul, norm_perpUnit2, hω, RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_one, mul_one, sq_abs, sq_abs]; ring
    rcases lt_trichotomy (s ^ 2 + t ^ 2) 1 with hlt | heq | hgt
    · have hnorm : ‖s • ω.1 + t • perpUnit2 ω.1‖ < 1 := by
        nlinarith [norm_nonneg (s • ω.1 + t • perpUnit2 ω.1)]
      exact Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hnorm) _
    · exfalso
      have habs : |t| = Real.sqrt (1 - s ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, show t ^ 2 = 1 - s ^ 2 by linarith]
      rcases (abs_eq (Real.sqrt_nonneg _)).mp habs with h1 | h2
      · exact ht.1 h1
      · exact ht.2 h2
    · have hnorm : 1 < ‖s • ω.1 + t • perpUnit2 ω.1‖ := by
        nlinarith [norm_nonneg (s • ω.1 + t • perpUnit2 ω.1)]
      have hnotb : s • ω.1 + t • perpUnit2 ω.1 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hnorm.not_gt
      have hnotcb :
          s • ω.1 + t • perpUnit2 ω.1 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hnorm.not_ge
      rw [Set.indicator_of_notMem hnotb, d.pixelFunc_apply]
      symm; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hcij : c i j = 0
      · simp [hcij]
      · have hnot_sq : s • ω.1 + t • perpUnit2 ω.1 ∉ d.pixelSquare i j :=
          fun hm ↦ hnotcb (hsupp i j hcij hm)
        have h0 : d.pixelBasis i j (s • ω.1 + t • perpUnit2 ω.1) = 0 := by
          rw [pixelBasis_eq_half_add, Set.indicator_of_notMem hnot_sq,
            Set.indicator_of_notMem
              (fun hm ↦ hnot_sq (pixelOpenSquare_subset_pixelSquare d i j hm))]
          norm_num
        rw [h0, mul_zero]
  rw [hrad_eq, lemma1_ray_exact_fullPlane, rayRadonFun_def, convRadonFun_at_grid_point]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_pixelFunc_diskMeasure d c hsupp i j]

private lemma closure_pixelOpenSquare_eq (d : Discretization) (i j : Fin d.Nx) :
    closure (d.pixelOpenSquare i j) = d.pixelSquare i j := by
  let e := pixelShiftEquiv d i j
  have h1 : (d.pixelSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm ⁻¹' planarCenteredRect (d.δx / 2) (d.δx / 2) := by
    rw [← pixelShiftEquiv_preimage_pixelSquare d i j]; ext x; simp [e]
  have h2 : (d.pixelOpenSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =
      e.symm ⁻¹' planarCenteredOpenRect (d.δx / 2) (d.δx / 2) := by
    rw [← pixelShiftEquiv_preimage_pixelOpenSquare d i j]; ext x; simp [e]
  have hhalf : 0 < d.δx / 2 := by linarith [d.δx_pos]
  rw [h1, h2, ← e.symm.preimage_closure, closure_planarCenteredOpenRect hhalf hhalf]

private lemma exists_pixelFunc_of_mem_discreteImageSpace (d : Discretization)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : f ∈ d.discreteImageSpace) :
    ∃ c : Fin d.Nx → Fin d.Nx → ℝ, f = d.pixelFunc c := by
  rw [d.discreteImageSpace_def, Submodule.mem_span_range_iff_exists_fun] at hf
  rcases hf with ⟨a, rfl⟩
  refine ⟨fun i j ↦ a (i, j), ?_⟩
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d.pixelFunc_apply, Fintype.sum_prod_type]

private lemma pixelFunc_mem_discreteImageSpace (d : Discretization)
    (c : Fin d.Nx → Fin d.Nx → ℝ) :
    d.pixelFunc c ∈ d.discreteImageSpace := by
  rw [d.discreteImageSpace_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ij ↦ c ij.1 ij.2, ?_⟩
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d.pixelFunc_apply, Fintype.sum_prod_type]

/-- Lemma 1, Part 1 on $U_\delta$: for any $f \in U_\delta$ with $\mathrm{supp}(f) \subseteq
\overline{B(0, 1)}$, the ray-driven forward operator agrees with the continuous Radon transform at
every grid point $(\phi_q, s_p)$. -/
theorem lemma1_ray_exact_discreteImageSpace_on_disk (d : Discretization)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : f ∈ d.discreteImageSpace)
    (hsupp : Function.support f ⊆ Metric.closedBall 0 1) :
    ∀ (q : Fin d.Nphi) (p : Fin d.Ns),
      radonFun f (d.phi q, d.detCenter p) = rayRadonFun d f (d.phi q, d.detCenter p) := by
  rcases exists_pixelFunc_of_mem_discreteImageSpace d hf with ⟨c, rfl⟩
  have hsupp_c : ∀ i j, c i j ≠ 0 → d.pixelSquare i j ⊆ Metric.closedBall 0 1 := by
    intro i j hcij
    have hopen : d.pixelOpenSquare i j ⊆ Metric.closedBall 0 1 := by
      intro x hx
      refine hsupp ?_
      rw [Function.mem_support, pixelFunc_eq_on_pixelOpenSquare d c i j hx]
      exact hcij
    rw [← closure_pixelOpenSquare_eq d i j]
    exact closure_minimal hopen Metric.isClosed_closedBall
  exact fun q p ↦ lemma1_ray_exact_on_disk d c hsupp_c q p

private noncomputable def counterexampleDiscretization : Discretization where
  Nx := 2
  hNx := by decide
  Ns := 2
  hNs := by decide
  Nphi := 1
  hNphi := by decide
  phi := fun _ ↦ 0
  hphi_strictMono := fun a b hab ↦ absurd hab (by omega)
  hphi_nonneg := fun _ ↦ le_rfl
  hphi_lt_pi := fun _ ↦ Real.pi_pos

private lemma diskMeasure_real_halfPlane_le :
    diskMeasure.real {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 < 0} ≤ Real.pi / 2 := by
  let Hneg : Set (EuclideanSpace ℝ (Fin 2)) := {x | x.ofLp 0 < 0}
  let Hpos : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x.ofLp 0}
  have hmeas_neg : MeasurableSet Hneg :=
    measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const
  have hmeas_pos : MeasurableSet Hpos :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  let flip : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).toMeasurableEquiv
  let pme := planarEuclideanEquiv.toHomeomorph.toMeasurableEquiv
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    pme.symm.trans (flip.trans pme)
  have hpme : MeasurePreserving pme volume volume := measurePreserving_planarEuclideanEquiv
  have he_mp : MeasurePreserving e volume volume :=
    hpme.comp (((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).comp
      hpme.symm)
  have he_pre : e ⁻¹' (Hpos ∩ Metric.ball 0 1) = Hneg ∩ Metric.ball 0 1 := by
    ext x
    have hx0 : (e x).ofLp 0 = -x.ofLp 0 := by
      simp [e, pme, flip, planarEuclideanEquiv_symm_apply]
    have hx1 : (e x).ofLp 1 = x.ofLp 1 := by
      simp [e, pme, flip, planarEuclideanEquiv_symm_apply]
    have hnorm : ‖e x‖ = ‖x‖ := by
      have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [hx0, hx1]
      nlinarith [norm_nonneg (e x), norm_nonneg x]
    simp [Hneg, Hpos, Metric.mem_ball, dist_zero_right, hnorm, hx0]
  have heq_meas : diskMeasure Hpos = diskMeasure Hneg := by
    rw [diskMeasure_def, Measure.restrict_apply hmeas_pos, Measure.restrict_apply hmeas_neg,
      ← he_mp.measure_preimage_equiv, he_pre]
  have heq_real : diskMeasure.real Hpos = diskMeasure.real Hneg := by
    rw [Measure.real_def, Measure.real_def, heq_meas]
  have hdisj : Disjoint Hneg Hpos :=
    Set.disjoint_left.mpr fun x (h1 : x.ofLp 0 < 0) (h2 : 0 < x.ofLp 0) ↦ lt_asymm h1 h2
  have hunion : diskMeasure.real (Hneg ∪ Hpos) = 2 * diskMeasure.real Hneg := by
    rw [measureReal_union hdisj hmeas_pos, heq_real]; ring
  have hle : diskMeasure.real (Hneg ∪ Hpos) ≤ Real.pi := by
    rw [← diskMeasure_real_univ]; exact measureReal_mono (Set.subset_univ _)
  linarith

theorem counterexample_lemma1_ray_exact_unrestricted :
    ∃ (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ) (q : Fin d.Nphi) (p : Fin d.Ns),
      radonFun (d.pixelFunc c) (d.phi q, d.detCenter p) ≠
        rayRadonFun d (d.pixelFunc c) (d.phi q, d.detCenter p) := by
  let d := counterexampleDiscretization
  let c : Fin d.Nx → Fin d.Nx → ℝ := fun _ _ ↦ 1
  let q₀ : Fin d.Nphi := ⟨0, by decide⟩
  let p₀ : Fin d.Ns := ⟨0, by decide⟩
  let i0 : Fin d.Nx := ⟨0, by decide⟩
  let i1 : Fin d.Nx := ⟨1, by decide⟩
  have hd_δx : d.δx = 1 := by simp [d, counterexampleDiscretization, Discretization.δx_def]
  have hd_δs : d.δs = 1 := by simp [d, counterexampleDiscretization, Discretization.δs_def]
  have hphi0 : d.phi q₀ = 0 := rfl
  have hdet0 : d.detCenter p₀ = -1 / 2 := by
    simp [Discretization.detCenter_def, p₀, hd_δs]; norm_num
  set r : ℝ := Real.sqrt (1 - (-1 / 2 : ℝ) ^ 2)
  have hr_sq : r ^ 2 = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : r < 1 := by nlinarith
  have hrad_val : radonFun (d.pixelFunc c) (d.phi q₀, d.detCenter p₀) = 2 * r := by
    rw [hphi0, hdet0, radonFun_eq_intervalIntegral (d.pixelFunc c) 0 (by constructor <;> norm_num)]
    change (∫ t in (-r)..r, d.pixelFunc c ((-1 / 2) • unitDir 0 + t • unitPerp 0)) = 2 * r
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ t ∂volume, t ∈ Ioc (-r) r →
        d.pixelFunc c ((-1 / 2 : ℝ) • unitDir 0 + t • unitPerp 0) = 1 := by
      have hnull : volume ({0} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
      refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun t ht hmem ↦ ?_
      have ht_ne : t ≠ 0 := by simpa using ht
      have hx0 : ((-1 / 2 : ℝ) • unitDir 0 + t • unitPerp 0).ofLp 0 = -1 / 2 := by simp
      have hx1 : ((-1 / 2 : ℝ) • unitDir 0 + t • unitPerp 0).ofLp 1 = t := by simp
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have hop : (-1 / 2 : ℝ) • unitDir 0 + t • unitPerp 0 ∈ d.pixelOpenSquare i0 i0 := by
          rw [d.mem_pixelOpenSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one,
            hx0, hx1, hd_δx]
          simp only [i0, CharP.cast_eq_zero, zero_add]
          constructor <;> rw [abs_lt] <;> constructor <;> linarith [hmem.1]
        exact pixelFunc_eq_on_pixelOpenSquare d c i0 i0 hop
      · have hop : (-1 / 2 : ℝ) • unitDir 0 + t • unitPerp 0 ∈ d.pixelOpenSquare i0 i1 := by
          rw [d.mem_pixelOpenSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one,
            hx0, hx1, hd_δx]
          simp only [i0, i1, CharP.cast_eq_zero, Nat.cast_one, zero_add]
          constructor <;> rw [abs_lt] <;> constructor <;> linarith [hmem.2]
        exact pixelFunc_eq_on_pixelOpenSquare d c i0 i1 hop
    refine (setIntegral_congr_ae measurableSet_Ioc hae).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hray_le : rayRadonFun d (d.pixelFunc c) (d.phi q₀, d.detCenter p₀) ≤ Real.pi / 2 := by
    rw [rayRadonFun_def, convRadonFun_at_grid_point, hphi0, hdet0]
    have hcenter0 : ∀ i j : Fin d.Nx, ⟪d.pixelCenter i j, unitDir 0⟫_ℝ = (i : ℝ) - 1 / 2 := by
      intro i j; rw [inner_eq_coord, d.pixelCenter_ofLp_zero, hd_δx]; simp; ring
    have hw0 : rayWeight d 0 (((0 : ℕ) : ℝ) - 1 / 2 - (-1 / 2)) = 1 := by
      rw [show ((0 : ℕ) : ℝ) - 1 / 2 - (-1 / 2) = 0 by norm_num, rayWeight_zero_eq, hd_δx]
      norm_num
    have hw1 : rayWeight d 0 (((1 : ℕ) : ℝ) - 1 / 2 - (-1 / 2)) = 0 := by
      refine rayWeight_eq_zero_of_sBar_lt d 0 ?_
      rw [sBar_def, hd_δx]; norm_num
    have hsum_Nx : ∀ g : Fin d.Nx → ℝ, (∑ i : Fin d.Nx, g i) = g i0 + g i1 :=
      fun g ↦ Fin.sum_univ_two g
    have hsum : (∑ i : Fin d.Nx, ∑ j : Fin d.Nx,
        rayWeight d 0 (⟪d.pixelCenter i j, unitDir 0⟫_ℝ - (-1 / 2)) *
          ∫ x in d.pixelSquare i j, d.pixelFunc c x ∂diskMeasure) =
        (∫ x in d.pixelSquare i0 i0, d.pixelFunc c x ∂diskMeasure) +
          (∫ x in d.pixelSquare i0 i1, d.pixelFunc c x ∂diskMeasure) := by
      rw [hsum_Nx, hsum_Nx, hsum_Nx]
      simp only [hcenter0, i0, i1, hw0, hw1, one_mul, zero_mul, add_zero]
    rw [hsum]
    have hint_open : ∀ j : Fin d.Nx,
        (∫ x in d.pixelSquare i0 j, d.pixelFunc c x ∂diskMeasure) =
          diskMeasure.real (d.pixelOpenSquare i0 j) := by
      intro j
      have hnull : diskMeasure (d.pixelSquare i0 j \ d.pixelOpenSquare i0 j) = 0 := by
        rw [diskMeasure_def]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans
          (volume_pixelSquare_diff_open d i0 j).le) zero_le
      have hae : ∀ᵐ x ∂diskMeasure, x ∈ d.pixelSquare i0 j →
          d.pixelFunc c x = (d.pixelOpenSquare i0 j).indicator (fun _ ↦ (1 : ℝ)) x := by
        refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun x hx hsq ↦ ?_
        have hop : x ∈ d.pixelOpenSquare i0 j := by
          by_contra hnot; exact hx ⟨hsq, hnot⟩
        rw [pixelFunc_eq_on_pixelOpenSquare d c i0 j hop, Set.indicator_of_mem hop]
      rw [setIntegral_congr_ae (measurableSet_pixelSquare d i0 j) hae,
        integral_indicator (measurableSet_pixelOpenSquare d i0 j),
        Measure.restrict_restrict (measurableSet_pixelOpenSquare d i0 j),
        Set.inter_eq_left.mpr (pixelOpenSquare_subset_pixelSquare d i0 j),
        setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_open i0, hint_open i1]
    have hdisj : Disjoint (d.pixelOpenSquare i0 i0) (d.pixelOpenSquare i0 i1) :=
      (pixelOpenSquare_disjoint d (show (i0, i0) ≠ (i0, i1) by decide)).mono_right
        (pixelOpenSquare_subset_pixelSquare d i0 i1)
    have hsub : d.pixelOpenSquare i0 i0 ∪ d.pixelOpenSquare i0 i1 ⊆
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 < 0} := by
      rintro x (hx | hx) <;>
        (rw [d.mem_pixelOpenSquare_iff, d.pixelCenter_ofLp_zero, hd_δx, abs_lt] at hx
         simp only [i0, CharP.cast_eq_zero, zero_add, mem_ofPred_eq] at hx ⊢
         linarith)
    rw [← measureReal_union hdisj (measurableSet_pixelOpenSquare d i0 i1)]
    exact (measureReal_mono hsub).trans diskMeasure_real_halfPlane_le
  refine ⟨d, c, q₀, p₀, fun heq ↦ ?_⟩
  rw [hrad_val] at heq
  have hle : 2 * r ≤ Real.pi / 2 := heq ▸ hray_le
  have hsq : (2 * r) ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
  have hpi := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  nlinarith

/-- Negation of unrestricted exactness of the ray-driven forward operator on $U_\delta$ without
the disk-support hypothesis $\mathrm{supp}(f) \subseteq \overline{B(0, 1)}$. -/
theorem not_forall_discreteImageSpace_radonFun_eq_rayRadonFun :
    ¬ (∀ (d : Discretization) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      f ∈ d.discreteImageSpace →
      ∀ (q : Fin d.Nphi) (p : Fin d.Ns),
        radonFun f (d.phi q, d.detCenter p) = rayRadonFun d f (d.phi q, d.detCenter p)) := by
  intro hall
  rcases counterexample_lemma1_ray_exact_unrestricted with ⟨d, c, q, p, hne⟩
  exact hne (hall d (d.pixelFunc c) (pixelFunc_mem_discreteImageSpace d c) q p)

/-- Joint non-vacuity witness for `lemma1_ray_exact_on_disk`: there exists a discretization and
a nonzero pixel coefficient array whose active pixel square lies inside $\overline{B(0, 1)}$. -/
theorem nonvacuity_lemma1_ray_exact_on_disk :
    ∃ (d : Discretization) (c : Fin d.Nx → Fin d.Nx → ℝ),
      (∃ i j, c i j ≠ 0) ∧
      (∀ i j, c i j ≠ 0 → d.pixelSquare i j ⊆ Metric.closedBall 0 1) := by
  let d : Discretization := {
    Nx := 4
    hNx := by decide
    Ns := 4
    hNs := by decide
    Nphi := 2
    hNphi := by decide
    phi := fun q ↦ (q : ℝ) * (Real.pi / 2)
    hphi_strictMono := fun a b hab ↦
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (by linarith [Real.pi_pos])
    hphi_nonneg := fun q ↦ mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.pi_pos])
    hphi_lt_pi := fun q ↦ by
      have hq : (q : ℝ) ≤ 1 := by exact_mod_cast (show q.1 ≤ 1 by omega)
      nlinarith [Real.pi_pos]
  }
  let c : Fin d.Nx → Fin d.Nx → ℝ := fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then 1 else 0
  have hd_δx : d.δx = 1 / 2 := by
    simp only [d, Discretization.δx_def]; norm_num
  refine ⟨d, c, ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by simp [c, d]⟩, fun i j hcij x hx ↦ ?_⟩
  have hij : i.1 = 1 ∧ j.1 = 1 := by
    by_contra hnot; exact hcij (by simp [c, hnot])
  rw [d.mem_pixelSquare_iff, d.pixelCenter_ofLp_zero, d.pixelCenter_ofLp_one, hd_δx,
    hij.1, hij.2, abs_le, abs_le] at hx
  simp only [Nat.cast_one] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

/-! ### Part 4: Lemma 1 Part 2 (`equ_lemma_pixel_sum_s`,
  tag `(\mathrm{intpol}^{\mathrm{pd}})`) and Linear Interpolation -/

private lemma detCenter_succ (d : Discretization) {p : Fin d.Ns} (hp : p.1 + 1 < d.Ns) :
    d.detCenter ⟨p.1 + 1, hp⟩ = d.detCenter p + d.δs := by
  simp only [Discretization.detCenter_def, Nat.cast_add, Nat.cast_one]; ring

private lemma pixelWeight_le_inv_δs (d : Discretization) (t : ℝ) :
    pixelWeight d t ≤ 1 / d.δs := by
  have hds := d.δs_pos
  rw [pixelWeight_def]
  have hmax : max (d.δs - |t|) 0 ≤ d.δs := max_le (by linarith [abs_nonneg t]) hds.le
  calc (1 / d.δs ^ 2) * max (d.δs - |t|) 0
      ≤ (1 / d.δs ^ 2) * d.δs := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 1 / d.δs := by field_simp [hds.ne']

theorem lemma1_pixel_nonzero_of_eq (d : Discretization) (pHat : Fin d.Ns) (p : Fin d.Ns) :
    pixelWeight d (d.detCenter pHat - d.detCenter p) ≠ 0 ↔ p = pHat := by
  have hds := d.δs_pos
  constructor
  · intro hne
    by_contra hne_p
    have habs_lt : |d.detCenter pHat - d.detCenter p| < d.δs := by
      by_contra hge; exact hne (pixelWeight_eq_zero_of_le_abs d (not_lt.mp hge))
    have hdiff : d.detCenter pHat - d.detCenter p = ((pHat : ℝ) - (p : ℝ)) * d.δs := by
      simp only [Discretization.detCenter_def]; ring
    rw [hdiff, abs_mul, abs_of_pos hds] at habs_lt
    have hlt1 : |(pHat : ℝ) - (p : ℝ)| < 1 :=
      lt_of_mul_lt_mul_right (by simpa [one_mul] using habs_lt) hds.le
    rw [abs_lt] at hlt1
    have h1 : pHat.1 < p.1 + 1 := by
      exact_mod_cast (show (pHat : ℝ) < (p : ℝ) + 1 by linarith)
    have h2 : p.1 < pHat.1 + 1 := by
      exact_mod_cast (show (p : ℝ) < (pHat : ℝ) + 1 by linarith)
    exact hne_p (Fin.ext (by omega))
  · rintro rfl
    rw [sub_self, pixelWeight_def, abs_zero, sub_zero, max_eq_left hds.le]; positivity

theorem lemma1_pixel_nonzero_of_mem_Ioo (d : Discretization) {pHat : Fin d.Ns}
    (hpHat : pHat.1 + 1 < d.Ns) {t : ℝ} (ht_lo : d.detCenter pHat < t)
    (ht_hi : t < d.detCenter ⟨pHat.1 + 1, hpHat⟩) (p : Fin d.Ns) :
    pixelWeight d (t - d.detCenter p) ≠ 0 ↔ p = pHat ∨ p = ⟨pHat.1 + 1, hpHat⟩ := by
  have hds := d.δs_pos
  have hsucc := detCenter_succ d hpHat
  constructor
  · intro hne
    have habs_lt : |t - d.detCenter p| < d.δs := by
      by_contra hge; exact hne (pixelWeight_eq_zero_of_le_abs d (not_lt.mp hge))
    rw [abs_lt] at habs_lt
    have h1 : (p : ℝ) * d.δs < ((pHat : ℝ) + 2) * d.δs := by
      have : d.detCenter p < d.detCenter pHat + 2 * d.δs := by linarith
      simp only [Discretization.detCenter_def] at this; linarith
    have h2 : (pHat : ℝ) * d.δs < ((p : ℝ) + 1) * d.δs := by
      have : d.detCenter pHat < d.detCenter p + d.δs := by linarith
      simp only [Discretization.detCenter_def] at this; linarith
    have h1' : p.1 < pHat.1 + 2 := Nat.cast_lt.mp
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using lt_of_mul_lt_mul_right h1 hds.le)
    have h2' : pHat.1 < p.1 + 1 := Nat.cast_lt.mp
      (by simpa only [Nat.cast_add, Nat.cast_one] using lt_of_mul_lt_mul_right h2 hds.le)
    rcases (by omega : p.1 = pHat.1 ∨ p.1 = pHat.1 + 1) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  · rintro (hp | hp)
    · rw [hp]
      have habs : |t - d.detCenter pHat| = t - d.detCenter pHat := abs_of_pos (by linarith)
      have hpos : 0 < d.δs - (t - d.detCenter pHat) := by linarith
      rw [pixelWeight_def, habs, max_eq_left hpos.le]
      exact (mul_pos (by positivity) hpos).ne'
    · rw [hp]
      have habs : |t - d.detCenter ⟨pHat.1 + 1, hpHat⟩| = d.detCenter pHat + d.δs - t := by
        rw [hsucc, abs_of_neg (by linarith)]; ring
      have hpos : 0 < d.δs - (d.detCenter pHat + d.δs - t) := by linarith
      rw [pixelWeight_def, habs, max_eq_left hpos.le]
      exact (mul_pos (by positivity) hpos).ne'

private lemma exists_detCenter_step (d : Discretization) {t : ℝ}
    (ht_lo : d.detCenter ⟨0, d.hNs⟩ ≤ t)
    (ht_hi : t ≤ d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩) :
    (∃ pHat : Fin d.Ns, t = d.detCenter pHat) ∨
      (∃ (pHat : Fin d.Ns) (hpHat : pHat.1 + 1 < d.Ns),
        d.detCenter pHat < t ∧ t < d.detCenter ⟨pHat.1 + 1, hpHat⟩) := by
  have hds := d.δs_pos
  have hNs := d.hNs
  let p₀ : Fin d.Ns := ⟨0, d.hNs⟩
  let pLast : Fin d.Ns := ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩
  have hcenter_eq : ∀ q : Fin d.Ns, d.detCenter q = d.detCenter p₀ + (q : ℝ) * d.δs := by
    intro q; simp only [Discretization.detCenter_def, p₀, CharP.cast_eq_zero]; ring
  let u : ℝ := (t - d.detCenter p₀) / d.δs
  have hu_nonneg : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht_lo) hds.le
  have hu_le : u ≤ (pLast : ℝ) := by rw [div_le_iff₀ hds]; linarith [hcenter_eq pLast]
  let k : ℕ := ⌊u⌋₊
  have hk_le_u : (k : ℝ) ≤ u := Nat.floor_le hu_nonneg
  have hu_lt_succ : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hk_le_last : k ≤ d.Ns - 1 := Nat.cast_le.mp (hk_le_u.trans hu_le)
  let pHat : Fin d.Ns := ⟨k, by omega⟩
  rcases eq_or_lt_of_le hk_le_u with heq | hlt
  · left; refine ⟨pHat, ?_⟩
    have hmul : (k : ℝ) * d.δs = t - d.detCenter p₀ := by
      have := congrArg (· * d.δs) heq
      simpa only [u, div_mul_cancel₀ _ hds.ne'] using this
    rw [hcenter_eq pHat]; dsimp [pHat]; linarith
  · right
    have hk_lt_last : k < d.Ns - 1 := by
      by_contra hge
      have hkeq : k = d.Ns - 1 := by omega
      have hcast : (k : ℝ) = (pLast : ℝ) := by simp [pLast, hkeq]
      linarith
    have hpHat : pHat.1 + 1 < d.Ns := by dsimp [pHat]; omega
    refine ⟨pHat, hpHat, ?_, ?_⟩
    · have hmul : (k : ℝ) * d.δs < t - d.detCenter p₀ := (lt_div_iff₀ hds).mp hlt
      rw [hcenter_eq pHat]; dsimp [pHat]; linarith
    · have hmul : t - d.detCenter p₀ < ((k : ℝ) + 1) * d.δs := (div_lt_iff₀ hds).mp hu_lt_succ
      rw [detCenter_succ d hpHat, hcenter_eq pHat]; dsimp [pHat]; linarith

theorem lemma1_pixel_sum_eq (d : Discretization) {t : ℝ}
    (ht_lo : d.detCenter ⟨0, d.hNs⟩ ≤ t)
    (ht_hi : t ≤ d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩) :
    ∑ p : Fin d.Ns, pixelWeight d (t - d.detCenter p) = 1 / d.δs := by
  have hds := d.δs_pos
  rcases exists_detCenter_step d ht_lo ht_hi with ⟨pHat, rfl⟩ | ⟨pHat, hpHat, ht_lo', ht_hi'⟩
  · rw [Finset.sum_eq_single pHat]
    · rw [sub_self, pixelWeight_def, abs_zero, sub_zero, max_eq_left hds.le]
      field_simp [hds.ne']
    · intro p _ hp
      by_contra hne; exact hp ((lemma1_pixel_nonzero_of_eq d pHat p).mp hne)
    · intro hp; exact absurd (Finset.mem_univ pHat) hp
  · let pNext : Fin d.Ns := ⟨pHat.1 + 1, hpHat⟩
    have hsucc : d.detCenter pNext = d.detCenter pHat + d.δs := detCenter_succ d hpHat
    have hp_ne : pHat ≠ pNext := fun h ↦ by
      have := congrArg Fin.val h; dsimp [pNext] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({pHat, pNext} : Finset (Fin d.Ns)))]
    · rw [Finset.sum_pair hp_ne]
      have hw1 : pixelWeight d (t - d.detCenter pHat) =
          (1 / d.δs ^ 2) * (d.δs - (t - d.detCenter pHat)) := by
        rw [pixelWeight_def, abs_of_pos (by linarith), max_eq_left (by linarith)]
      have hw2 : pixelWeight d (t - d.detCenter pNext) =
          (1 / d.δs ^ 2) * (t - d.detCenter pHat) := by
        have habs : |t - d.detCenter pNext| = d.detCenter pHat + d.δs - t := by
          rw [hsucc, abs_of_neg (by linarith)]; ring
        rw [pixelWeight_def, habs, max_eq_left (by linarith)]; ring
      rw [hw1, hw2]; field_simp [hds.ne']; ring
    · intro p _ hp
      by_contra hne
      rcases (lemma1_pixel_nonzero_of_mem_Ioo d hpHat ht_lo' ht_hi' p).mp hne with rfl | rfl <;>
        simp [pNext] at hp

theorem lemma1_pixel_sum_le (d : Discretization) (t : ℝ) :
    ∑ p : Fin d.Ns, pixelWeight d (t - d.detCenter p) ≤ 1 / d.δs := by
  have hds := d.δs_pos
  let p₀ : Fin d.Ns := ⟨0, d.hNs⟩
  let pLast : Fin d.Ns := ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩
  by_cases hlo : d.detCenter p₀ ≤ t
  · by_cases hhi : t ≤ d.detCenter pLast
    · exact (lemma1_pixel_sum_eq d hlo hhi).le
    · push Not at hhi
      rw [Finset.sum_eq_single pLast]
      · exact pixelWeight_le_inv_δs d _
      · intro p _ hp
        have hlt_val : p.1 < d.Ns - 1 := by
          have := p.2; have : p.1 ≠ d.Ns - 1 := fun h ↦ hp (Fin.ext h); omega
        have hle_c : d.detCenter p + d.δs ≤ d.detCenter pLast := by
          simp only [Discretization.detCenter_def, pLast]
          have : (p : ℝ) + 1 ≤ ((d.Ns - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : p.1 + 1 ≤ d.Ns - 1)
          nlinarith
        exact pixelWeight_eq_zero_of_le_abs d (le_abs_self _ |>.trans' (by linarith))
      · intro hp; exact absurd (Finset.mem_univ pLast) hp
  · push Not at hlo
    rw [Finset.sum_eq_single p₀]
    · exact pixelWeight_le_inv_δs d _
    · intro p _ hp
      have hpos_val : 1 ≤ p.1 := by
        have : p.1 ≠ 0 := fun h ↦ hp (Fin.ext h); omega
      have hle_c : d.detCenter p₀ + d.δs ≤ d.detCenter p := by
        simp only [Discretization.detCenter_def, p₀, CharP.cast_eq_zero]
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpos_val
        nlinarith
      exact pixelWeight_eq_zero_of_le_abs d ((neg_le_abs _).trans' (by linarith))
    · intro hp; exact absurd (Finset.mem_univ p₀) hp

theorem lemma1_pixel_linear_interp (d : Discretization) {t : ℝ}
    (ht_lo : d.detCenter ⟨0, d.hNs⟩ ≤ t)
    (ht_hi : t ≤ d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩) :
    ∑ p : Fin d.Ns, d.δs * pixelWeight d (t - d.detCenter p) * d.detCenter p = t := by
  have hds := d.δs_pos
  rcases exists_detCenter_step d ht_lo ht_hi with ⟨pHat, rfl⟩ | ⟨pHat, hpHat, ht_lo', ht_hi'⟩
  · rw [Finset.sum_eq_single pHat]
    · rw [sub_self, pixelWeight_def, abs_zero, sub_zero, max_eq_left hds.le]
      field_simp [hds.ne']
    · intro p _ hp
      have h0 : pixelWeight d (d.detCenter pHat - d.detCenter p) = 0 := by
        by_contra hne; exact hp ((lemma1_pixel_nonzero_of_eq d pHat p).mp hne)
      simp [h0]
    · intro hp; exact absurd (Finset.mem_univ pHat) hp
  · let pNext : Fin d.Ns := ⟨pHat.1 + 1, hpHat⟩
    have hsucc : d.detCenter pNext = d.detCenter pHat + d.δs := detCenter_succ d hpHat
    have hp_ne : pHat ≠ pNext := fun h ↦ by
      have := congrArg Fin.val h; dsimp [pNext] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({pHat, pNext} : Finset (Fin d.Ns)))]
    · rw [Finset.sum_pair hp_ne]
      have hw1 : pixelWeight d (t - d.detCenter pHat) =
          (1 / d.δs ^ 2) * (d.δs - (t - d.detCenter pHat)) := by
        rw [pixelWeight_def, abs_of_pos (by linarith), max_eq_left (by linarith)]
      have hw2 : pixelWeight d (t - d.detCenter pNext) =
          (1 / d.δs ^ 2) * (t - d.detCenter pHat) := by
        have habs : |t - d.detCenter pNext| = d.detCenter pHat + d.δs - t := by
          rw [hsucc, abs_of_neg (by linarith)]; ring
        rw [pixelWeight_def, habs, max_eq_left (by linarith)]; ring
      rw [hw1, hw2, hsucc]; field_simp [hds.ne']; ring
    · intro p _ hp
      have h0 : pixelWeight d (t - d.detCenter p) = 0 := by
        by_contra hne
        rcases (lemma1_pixel_nonzero_of_mem_Ioo d hpHat ht_lo' ht_hi' p).mp hne with rfl | rfl <;>
          simp [pNext] at hp
      simp [h0]

theorem lemma1_pixel_sum_eq_for_pixel (d : Discretization) (q : Fin d.Nphi) (i j : Fin d.Nx)
    (hlo : d.detCenter ⟨0, d.hNs⟩ ≤ ⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ)
    (hhi : ⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ ≤
      d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩) :
    ∑ p : Fin d.Ns, pixelWeight d (⟪d.pixelCenter i j, unitDir (d.phi q)⟫_ℝ - d.detCenter p) =
      1 / d.δs :=
  lemma1_pixel_sum_eq d hlo hhi

/-- Bundled statement of Lemma 1, Part 2: partition of unity and support of the pixel-driven
linear-interpolation weights $\omega_\delta^{\mathrm{pd}}(x_{\hat i \hat j} \cdot
\vartheta_{\phi_{\hat q}} - s_p)$. -/
theorem lemma1_pixel_interpolation (d : Discretization) (qHat : Fin d.Nphi)
    (iHat jHat : Fin d.Nx)
    (hlo : d.detCenter ⟨0, d.hNs⟩ ≤ ⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ)
    (hhi : ⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ ≤
      d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩) :
    (∑ p : Fin d.Ns,
        pixelWeight d (⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ - d.detCenter p) =
      1 / d.δs) ∧
    (∀ (pHat : Fin d.Ns) (hpHat : pHat.1 + 1 < d.Ns),
      d.detCenter pHat < ⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ →
      ⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ < d.detCenter ⟨pHat.1 + 1, hpHat⟩ →
      ∀ p : Fin d.Ns,
        pixelWeight d (⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ - d.detCenter p) ≠ 0 ↔
          p = pHat ∨ p = ⟨pHat.1 + 1, hpHat⟩) ∧
    (∀ pHat : Fin d.Ns,
      ⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ = d.detCenter pHat →
      ∀ p : Fin d.Ns,
        pixelWeight d (⟪d.pixelCenter iHat jHat, unitDir (d.phi qHat)⟫_ℝ - d.detCenter p) ≠ 0 ↔
          p = pHat) := by
  refine ⟨lemma1_pixel_sum_eq d hlo hhi, ?_, ?_⟩
  · intro pHat hpHat ht_lo ht_hi p
    exact lemma1_pixel_nonzero_of_mem_Ioo d hpHat ht_lo ht_hi p
  · intro pHat heq p
    rw [heq]
    exact lemma1_pixel_nonzero_of_eq d pHat p

end Papers.arxiv_2501_11451
