module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11367.ZeroSet

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sector Bounds, Uniform Gap Bounds, and Finite Complexity

Sector comparability bounds, uniform gap bounds from level-2 tiling, ordered enumeration of the
first-coordinate projection, and finite complexity for spectra of the two-segment probability
measure `twoSegmentMeasure t` from M. N. Kolountzakis and S. Wu,
*Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367`):

1. **Sector comparability bound (Lemma 4.1)**:
   `exists_one_lt_coord_ratio_bound_of_isSpectralPair` establishes that for any spectrum `Λ` of
   `twoSegmentMeasure t` containing `0`, there exists `K > 1` such that every `l ∈ Λ \ {0}`
   satisfies `K⁻¹ * |l 0| ≤ |l 1| ≤ K * |l 0|`.
2. **Uniform upper bound on gaps from level-2 tiling**:
   `nonempty_fst_inter_Icc_of_isSpectralPair` shows that every closed interval `[u - 1, u + 1]`
   of length `2` meets the first-coordinate projection `(fun l ↦ l 0) '' Λ`.
3. **Ordered enumeration of `Λ₁`**:
   `enumFst`, `enumFst_zero`, `enumFst_mem`, `strictMono_enumFst`, `enumFst_step_bounds`, and
   `range_enumFst` enumerate `(fun l ↦ l 0) '' Λ` strictly increasingly with `enumFst hΛ h0 0 = 0`
   and consecutive gaps in `(0, 3]`.
4. **Finite complexity (Lemma 4.3)**:
   `finite_consecutive_gaps_fst_of_isSpectralPair` proves that for `t ≠ -1 / 2`, the set of
   consecutive gaps `enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n` (`n : ℤ`) is finite.

## Main declarations

* `exists_one_lt_coord_ratio_bound_of_isSpectralPair`
* `nonempty_fst_inter_Icc_of_isSpectralPair`
* `enumFst`, `enumFst_zero`, `enumFst_mem`, `strictMono_enumFst`, `enumFst_step_bounds`,
  `range_enumFst`
* `finite_consecutive_gaps_fst_of_isSpectralPair`

## Source correspondence

* `sticks.tex`:
  * Section 4, Lemma 4.1 (`\label{l:bounds}`, `\eqref{K-bound}`, lines 529–554):
    `exists_one_lt_coord_ratio_bound_of_isSpectralPair`.
  * Section 4, Lemma 4.3 (`\label{l:finite-complexity}`, lines 583–626):
    `nonempty_fst_inter_Icc_of_isSpectralPair`, `enumFst`, `enumFst_zero`, `enumFst_mem`,
    `strictMono_enumFst`, `enumFst_step_bounds`, `range_enumFst`,
    `finite_consecutive_gaps_fst_of_isSpectralPair`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Sector comparability bound (Lemma 4.1) -/

section SectorBounds

private lemma norm_euclid2_le_abs_add_abs (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  exact le_of_sq_le_sq hsq (add_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma abs_unitSinc_le_one_sub_sq_div_two_of_le {c x : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcx : c ≤ |x|) :
    |unitSinc x| ≤ 1 - c ^ 2 / 2 := by
  by_cases hx1 : 1 ≤ |x|
  · have hx0 : x ≠ 0 := abs_pos.mp (by linarith)
    have hdec := abs_unitSinc_le_inv_pi_mul_abs hx0
    have hinv1 : (Real.pi * |x|)⁻¹ ≤ Real.pi⁻¹ :=
      inv_anti₀ Real.pi_pos (by nlinarith [Real.pi_pos])
    have hinv2 : Real.pi⁻¹ ≤ 1 / 2 :=
      (inv_le_comm₀ Real.pi_pos (by norm_num)).mpr (by simpa using Real.two_le_pi)
    have h12 : (1 / 2 : ℝ) ≤ 1 - c ^ 2 / 2 := by
      nlinarith [sq_nonneg c]
    linarith
  · have hx1' : |x| < 1 := lt_of_not_ge hx1
    have hsub : |unitSinc x| ≤ 1 - x ^ 2 / 2 := by
      suffices h : ∀ y : ℝ, 0 ≤ y → |y| < 1 → |unitSinc y| ≤ 1 - y ^ 2 / 2 by
        rcases le_total 0 x with hx0 | hx0
        · exact h x hx0 hx1'
        · simpa [unitSinc_neg] using h (-x) (neg_nonneg.mpr hx0) (by simpa using hx1')
      intro x hx0 hx1''
      rw [abs_of_nonneg hx0] at hx1''
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp
      · have hθ0 : 0 < Real.pi * x := mul_pos Real.pi_pos hx_pos
        have hθ_le : Real.pi * x ≤ Real.pi := by nlinarith [Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le hθ_le
        have hcos_nn : 0 ≤ Real.cos (Real.pi * x / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        have hdiv_le : Real.sin (Real.pi * x / 2) / (Real.pi * x / 2) ≤ 1 :=
          (div_le_one (by linarith)).mpr (Real.sin_le (by linarith))
        have hsin_double : Real.sin (Real.pi * x) =
            2 * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) := by
          simpa [two_mul, add_halves] using Real.sin_two_mul (Real.pi * x / 2)
        have hcos_double : Real.cos (Real.pi * x / 2) =
            1 - 2 * Real.sin (Real.pi * x / 4) ^ 2 := by
          have h := Real.cos_two_mul' (Real.pi * x / 4)
          rw [show 2 * (Real.pi * x / 4) = Real.pi * x / 2 by ring] at h
          linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 4)]
        have hsin_quarter : x / 2 ≤ Real.sin (Real.pi * x / 4) := by
          have h := Real.mul_le_sin (x := Real.pi * x / 4) (by linarith) (by linarith [Real.pi_pos])
          have heq : 2 / Real.pi * (Real.pi * x / 4) = x / 2 := by
            field_simp [Real.pi_ne_zero]; ring
          linarith
        have hsq_quarter : (x / 2) ^ 2 ≤ Real.sin (Real.pi * x / 4) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hsin_quarter 2
        rw [unitSinc_of_ne_zero hx_pos.ne', abs_div, abs_of_pos hθ0, abs_of_nonneg hsin_nn,
          hsin_double]
        have hrew : 2 * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) / (Real.pi * x) =
            (Real.sin (Real.pi * x / 2) / (Real.pi * x / 2)) * Real.cos (Real.pi * x / 2) := by
          field_simp [hθ0.ne']
        rw [hrew]
        calc (Real.sin (Real.pi * x / 2) / (Real.pi * x / 2)) * Real.cos (Real.pi * x / 2)
            ≤ 1 * Real.cos (Real.pi * x / 2) := mul_le_mul_of_nonneg_right hdiv_le hcos_nn
          _ = 1 - 2 * Real.sin (Real.pi * x / 4) ^ 2 := by rw [one_mul, hcos_double]
          _ ≤ 1 - 2 * (x / 2) ^ 2 := by linarith
          _ = 1 - x ^ 2 / 2 := by ring
    have hcsq : c ^ 2 ≤ x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hc0 hcx 2
    linarith

private lemma one_sub_pi_sq_div_six_le_abs_unitSinc (x : ℝ) :
    1 - (Real.pi * x) ^ 2 / 6 ≤ |unitSinc x| := by
  have h1 : 1 - (Real.pi * x) ^ 2 / 6 ≤ unitSinc x := by
    wlog hx : 0 ≤ x
    · simpa [unitSinc_neg] using this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hpi_x : 0 < Real.pi * x := mul_pos Real.pi_pos hx_pos
      have hcos : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht ↦ by
        let g : ℝ → ℝ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2)
        have hd : ∀ s : ℝ, HasDerivAt g (-Real.sin s + s) s := fun s ↦ by
          have h := ((Real.hasDerivAt_cos s).sub_const 1).add
            ((hasDerivAt_pow 2 s).div_const 2)
          have hg_eq : g = (fun u ↦ Real.cos u - 1) + fun u ↦ u ^ 2 / 2 := by
            ext u; simp [g]; ring
          rw [hg_eq]
          convert h using 1
          norm_num
        have hm : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
            (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
              rw [interior_Ici] at hs; rw [(hd s).deriv]
              linarith [Real.sin_le (Set.mem_Ioi.mp hs).le]
        have hle := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
        dsimp [g] at hle; simp at hle; linarith
      have hsin : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦ by
        let g : ℝ → ℝ := fun s ↦ Real.sin s - (s - s ^ 3 / 6)
        have hd : ∀ s : ℝ, HasDerivAt g (Real.cos s - (1 - s ^ 2 / 2)) s := fun s ↦ by
          have hc : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2) s := by
            convert (hasDerivAt_pow 3 s).div_const 6 using 1; ring
          exact (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub hc)
        have hm : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
            (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
              rw [interior_Ici] at hs; rw [(hd s).deriv]
              linarith [hcos s (Set.mem_Ioi.mp hs).le]
        have hle := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
        dsimp [g] at hle; simp at hle; linarith
      have hst := hsin (Real.pi * x) hpi_x.le
      rw [unitSinc_of_ne_zero hx_pos.ne', le_div_iff₀ hpi_x]
      nlinarith
  exact h1.trans (le_abs_self _)

private lemma exists_one_lt_snd_le_mul_fst_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ∃ K > 1, ∀ l ∈ Λ, l ≠ 0 → |l 1| ≤ K * |l 0| := by
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ ν ∈ Λ, ν ≠ 0 ∧ ((n : ℝ) + 2) * |ν 0| < |ν 1| := fun n ↦ by
    have h1 := not_exists.mp hnot ((n : ℝ) + 2)
    have h2 : ¬ ∀ l ∈ Λ, l ≠ 0 → |l 1| ≤ ((n : ℝ) + 2) * |l 0| := fun hall ↦
      h1 ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], hall⟩
    obtain ⟨ν, hν⟩ := not_forall.mp h2
    obtain ⟨hν_mem, hν'⟩ := not_imp.mp hν
    obtain ⟨hν_ne, hν_lt⟩ := not_imp.mp hν'
    exact ⟨ν, hν_mem, hν_ne, lt_of_not_ge hν_lt⟩
  choose ν hν_mem hν_ne hν_ratio using hseq
  obtain ⟨δ, hδ_pos, hsep⟩ := exists_pos_le_dist_of_isSpectralPair hΛ
  let c : ℝ := min (δ / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hδ_pos) zero_lt_one
  have hc_le_one : c ≤ 1 := min_le_right _ _
  have hc_le_half : c ≤ δ / 2 := min_le_left _ _
  have hν0_lower : ∀ n : ℕ, c / Real.pi ≤ |ν n 0| := fun n ↦ by
    have hdist : δ ≤ ‖ν n‖ := by
      simpa [dist_eq_norm] using hsep 0 h0 (ν n) (hν_mem n) (Ne.symm (hν_ne n))
    have h01 : |ν n 0| ≤ |ν n 1| := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have := hν_ratio n
      nlinarith [abs_nonneg (ν n 0)]
    have hc_le1 : c ≤ |ν n 1| := by
      linarith [norm_euclid2_le_abs_add_abs (ν n)]
    have hzero : fourierMeasure (twoSegmentMeasure t) (ν n - 0) = 0 :=
      (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal
        0 h0 (ν n) (hν_mem n) (Ne.symm (hν_ne n))
    rw [sub_zero] at hzero
    have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
    have hup := abs_unitSinc_le_one_sub_sq_div_two_of_le hc_pos.le hc_le_one hc_le1
    have hlow := one_sub_pi_sq_div_six_le_abs_unitSinc (ν n 0)
    have hsq : c ^ 2 ≤ (Real.pi * |ν n 0|) ^ 2 := by
      rw [← sq_abs (Real.pi * ν n 0), abs_mul, abs_of_pos Real.pi_pos] at hlow
      nlinarith [sq_pos_of_pos hc_pos]
    have hle_mul : c ≤ Real.pi * |ν n 0| :=
      le_of_sq_le_sq hsq (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hν1_grow : ∀ n : ℕ, ((n : ℝ) + 2) * (c / Real.pi) < |ν n 1| := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hν0_lower n) hn_pos.le) (hν_ratio n)
  have hsub : Λ ⊆ Set.range (zLatticeVec (d := 2)) := by
    intro l hl
    have hsin0 : Real.sin (Real.pi * l 0) = 0 := by
      by_contra hsne
      let ε : ℝ := |Real.sin (Real.pi * l 0)|
      have hε : 0 < ε := abs_pos.mpr hsne
      obtain ⟨N, hN⟩ := exists_nat_gt
        (max ((2 * |l 1| + 2) / (c / Real.pi)) (max (8 * |l 0| / (ε * (c / Real.pi))) (8 / ε)))
      have hN1 : 2 * |l 1| + 2 < ((N : ℝ) + 2) * (c / Real.pi) := by
        have h1 : (2 * |l 1| + 2) / (c / Real.pi) < (N : ℝ) + 2 :=
          lt_trans ((le_max_left _ _).trans_lt hN) (by linarith)
        exact (div_lt_iff₀ (div_pos hc_pos Real.pi_pos)).mp h1
      have hN2 : 8 * |l 0| / ε < ((N : ℝ) + 2) * (c / Real.pi) := by
        have h1 : 8 * |l 0| / (ε * (c / Real.pi)) < (N : ℝ) + 2 :=
          lt_trans (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN) (by linarith)
        have h2 := (div_lt_iff₀ (mul_pos hε (div_pos hc_pos Real.pi_pos))).mp h1
        rw [div_lt_iff₀ hε]
        linarith
      have hN3 : 8 / ε < (N : ℝ) + 2 :=
        lt_trans (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN) (by linarith)
      have hνN1 : 2 * |l 1| + 2 < |ν N 1| := hN1.trans (hν1_grow N)
      have hsin_bound : ∀ w ∈ Λ, |w 0| ≤ |l 0| → |w 1| ≤ |l 1| →
          |Real.sin (Real.pi * (ν N 0 - w 0))| < ε / 2 := fun w hw hw0 hw1 ↦ by
        have hw_ne : ν N ≠ w := fun heq ↦ by
          rw [heq] at hνN1
          linarith [abs_nonneg (w 1)]
        have hden : |ν N 1| / 2 ≤ |(ν N - w) 1| := by
          have htri : |ν N 1| - |w 1| ≤ |ν N 1 - w 1| := abs_sub_abs_le_abs_sub _ _
          simp only [PiLp.sub_apply]
          linarith [abs_nonneg (w 1)]
        have hden_pos : 0 < |(ν N - w) 1| := by linarith [abs_nonneg (l 1)]
        have hz : fourierMeasure (twoSegmentMeasure t) (ν N - w) = 0 :=
          (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal
            w hw (ν N) (hν_mem N) (Ne.symm hw_ne)
        have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hz
        have hsin_eq : |Real.sin (Real.pi * (ν N 0 - w 0))| =
            Real.pi * |(ν N - w) 0| * |unitSinc ((ν N - w) 0)| := by
          by_cases h0w : (ν N - w) 0 = 0
          · have h0w' : ν N 0 - w 0 = 0 := by simpa using h0w
            simp [h0w', h0w]
          · have h0w' : ν N 0 - w 0 ≠ 0 := by simpa using h0w
            rw [unitSinc_of_ne_zero h0w, abs_div, abs_mul, abs_of_pos Real.pi_pos]
            simp only [PiLp.sub_apply]
            field_simp [Real.pi_ne_zero, h0w']
        have hdec := abs_unitSinc_le_inv_pi_mul_abs
          (show (ν N - w) 1 ≠ 0 from abs_pos.mp hden_pos)
        have hratio : |Real.sin (Real.pi * (ν N 0 - w 0))| ≤
            |(ν N - w) 0| / |(ν N - w) 1| := by
          calc |Real.sin (Real.pi * (ν N 0 - w 0))|
              = Real.pi * |(ν N - w) 0| * |unitSinc ((ν N - w) 0)| := hsin_eq
            _ = Real.pi * |(ν N - w) 0| * |unitSinc ((ν N - w) 1)| := by rw [habs]
            _ ≤ Real.pi * |(ν N - w) 0| * (Real.pi * |(ν N - w) 1|)⁻¹ := by gcongr
            _ = |(ν N - w) 0| / |(ν N - w) 1| := by field_simp [Real.pi_ne_zero]
        have hnum : |(ν N - w) 0| ≤ |ν N 1| / ((N : ℝ) + 2) + |l 0| := by
          have htri : |ν N 0 - w 0| ≤ |ν N 0| + |w 0| := abs_sub _ _
          have h1 : |ν N 0| ≤ |ν N 1| / ((N : ℝ) + 2) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)).mpr
              (by linarith [hν_ratio N])
          simp only [PiLp.sub_apply]
          linarith
        have hstep1 : |(ν N - w) 0| / |(ν N - w) 1| ≤
            2 / ((N : ℝ) + 2) + 2 * |l 0| / |ν N 1| := by
          calc |(ν N - w) 0| / |(ν N - w) 1|
              ≤ (|ν N 1| / ((N : ℝ) + 2) + |l 0|) / (|ν N 1| / 2) :=
                div_le_div₀ (by positivity) hnum (by linarith [abs_nonneg (l 1)]) hden
            _ = 2 / ((N : ℝ) + 2) + 2 * |l 0| / |ν N 1| := by
                field_simp [show |ν N 1| ≠ 0 by linarith [abs_nonneg (l 1)]]
        have ht1 : 2 / ((N : ℝ) + 2) < ε / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have h3 := (div_lt_iff₀ hε).mp hN3
          linarith
        have ht2 : 2 * |l 0| / |ν N 1| < ε / 4 := by
          rw [div_lt_div_iff₀ (by linarith [abs_nonneg (l 1)]) (by norm_num)]
          have h2 := (div_lt_iff₀ hε).mp hN2
          nlinarith [hν1_grow N, abs_nonneg (l 0)]
        linarith
      have hterm1 : |Real.sin (Real.pi * ν N 0)| < ε / 2 := by
        simpa using hsin_bound 0 h0 (by simp) (by simp)
      have hterm2 : |Real.sin (Real.pi * (ν N 0 - l 0))| < ε / 2 :=
        hsin_bound l hl le_rfl le_rfl
      have hdiff_id : Real.sin (Real.pi * l 0) =
          Real.sin (Real.pi * ν N 0) * Real.cos (Real.pi * (ν N 0 - l 0)) -
            Real.cos (Real.pi * ν N 0) * Real.sin (Real.pi * (ν N 0 - l 0)) := by
        have h := Real.sin_sub (Real.pi * ν N 0) (Real.pi * (ν N 0 - l 0))
        convert h using 2
        ring
      have htri : |Real.sin (Real.pi * l 0)| ≤
          |Real.sin (Real.pi * ν N 0)| + |Real.sin (Real.pi * (ν N 0 - l 0))| := by
        rw [hdiff_id]
        calc |Real.sin (Real.pi * ν N 0) * Real.cos (Real.pi * (ν N 0 - l 0)) -
              Real.cos (Real.pi * ν N 0) * Real.sin (Real.pi * (ν N 0 - l 0))|
            ≤ |Real.sin (Real.pi * ν N 0) * Real.cos (Real.pi * (ν N 0 - l 0))| +
                |Real.cos (Real.pi * ν N 0) * Real.sin (Real.pi * (ν N 0 - l 0))| :=
              abs_sub _ _
          _ = |Real.sin (Real.pi * ν N 0)| * |Real.cos (Real.pi * (ν N 0 - l 0))| +
                |Real.cos (Real.pi * ν N 0)| * |Real.sin (Real.pi * (ν N 0 - l 0))| := by
              rw [abs_mul, abs_mul]
          _ ≤ |Real.sin (Real.pi * ν N 0)| * 1 + 1 * |Real.sin (Real.pi * (ν N 0 - l 0))| := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_cos_le_one _
          _ = |Real.sin (Real.pi * ν N 0)| + |Real.sin (Real.pi * (ν N 0 - l 0))| := by ring
      linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hl0 : l 0 = m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    by_cases hlz : l = 0
    · refine ⟨![0, 0], ?_⟩
      ext i; fin_cases i <;> simp [hlz]
    · have hl0_ne : l 0 ≠ 0 := fst_ne_zero_of_mem_of_zero_mem hΛ h0 hl hlz
      have hm_ne : m ≠ 0 := fun hmz ↦ hl0_ne (by simp [hl0, hmz])
      have hs0 : unitSinc (l 0) = 0 := unitSinc_eq_zero_iff.mpr ⟨m, hm_ne, hl0⟩
      have hzero : fourierMeasure (twoSegmentMeasure t) (l - 0) = 0 :=
        (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal
          0 h0 l hl (Ne.symm hlz)
      rw [sub_zero] at hzero
      have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
      rw [hs0, abs_zero] at habs
      obtain ⟨k, _, hk⟩ := unitSinc_eq_zero_iff.mp (abs_eq_zero.mp habs.symm)
      refine ⟨![m, k], ?_⟩
      ext i; fin_cases i <;> simp [hl0, hk]
  exact absurd hsub (not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure hΛ h0)

/-- **Sector comparability bound** (Lemma 4.1): for every spectrum `Λ` of `twoSegmentMeasure t`
containing `0`, there exists `K > 1` such that every nonzero `l ∈ Λ` satisfies
`K⁻¹ * |l 0| ≤ |l 1| ≤ K * |l 0|`. -/
theorem exists_one_lt_coord_ratio_bound_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    ∃ K > 1, ∀ l ∈ Λ, l ≠ 0 → K⁻¹ * |l 0| ≤ |l 1| ∧ |l 1| ≤ K * |l 0| := by
  obtain ⟨K₁, hK₁, hbound₁⟩ := exists_one_lt_snd_le_mul_fst_of_isSpectralPair hΛ h0
  have hswap_spec : IsSpectralPair (twoSegmentMeasure t) (swapEuclideanFinTwo '' Λ) :=
    (isSpectralPair_swap_iff t Λ).mpr hΛ
  have hswap0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ swapEuclideanFinTwo '' Λ :=
    ⟨0, h0, map_zero swapEuclideanFinTwo⟩
  obtain ⟨K₂, hK₂, hbound₂⟩ := exists_one_lt_snd_le_mul_fst_of_isSpectralPair hswap_spec hswap0
  let K : ℝ := max K₁ K₂
  have hK : 1 < K := lt_of_lt_of_le hK₁ (le_max_left _ _)
  refine ⟨K, hK, fun l hl hne ↦ ⟨?_, ?_⟩⟩
  · have hne' : swapEuclideanFinTwo l ≠ 0 := fun hz ↦
      hne (swapEuclideanFinTwo.injective (hz.trans (map_zero swapEuclideanFinTwo).symm))
    have hb2 := hbound₂ (swapEuclideanFinTwo l) ⟨l, hl, rfl⟩ hne'
    simp only [swapEuclideanFinTwo_apply_one, swapEuclideanFinTwo_apply_zero] at hb2
    have hK₂_le : K₂ ≤ K := le_max_right _ _
    have hmul : |l 0| ≤ K * |l 1| :=
      hb2.trans (mul_le_mul_of_nonneg_right hK₂_le (abs_nonneg _))
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  · exact (hbound₁ l hl hne).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

end SectorBounds

/-! ### 2. Uniform upper bound on gaps from level-2 tiling -/

section GapUpperBound

private lemma sum_range_one_div_succ_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have hbound : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp
      norm_num
    | succ m hm ih =>
      rw [Finset.sum_range_succ]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', one_mul, mul_one, add_sub_cancel_left]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm_pos hm1_pos) ?_
        nlinarith
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 := hbound N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith [one_div_nonneg.mpr hN_pos.le]

/-- Every closed interval `[u - 1, u + 1]` of length `2` meets the first-coordinate projection
`(fun l ↦ l 0) '' Λ` of any spectrum `Λ` of `twoSegmentMeasure t`. -/
theorem nonempty_fst_inter_Icc_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (u : ℝ) :
    ((fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∩ Set.Icc (u - 1) (u + 1)).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let Λ₁ : Set ℝ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  obtain ⟨_, htsum⟩ := two_eq_tsum_unitSinc_sq_fst hΛ u
  have hfin_le : ∀ F : Finset Λ₁,
      ∑ x ∈ F, unitSinc (u - x.1) ^ 2 ≤ 16 / Real.pi ^ 2 := fun F ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ x ∈ F, |x.1 - u|)
    let posF : ℕ → Finset Λ₁ := fun k ↦
      F.filter (fun x ↦ x.1 ∈ Set.Ico (u + (k : ℝ) + 1) (u + (k : ℝ) + 2))
    let negF : ℕ → Finset Λ₁ := fun k ↦
      F.filter (fun x ↦ x.1 ∈ Set.Ioc (u - (k : ℝ) - 2) (u - (k : ℝ) - 1))
    have hcover : F ⊆
        (Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF := by
      intro x hxF
      have hx_not : x.1 ∉ Set.Icc (u - 1) (u + 1) := fun hxI ↦ by
        have hmem : x.1 ∈ Λ₁ ∩ Set.Icc (u - 1) (u + 1) := ⟨x.2, hxI⟩
        rw [hemp] at hmem
        exact hmem
      have habs_le : |x.1 - u| ≤ N := by
        calc |x.1 - u| ≤ ∑ y ∈ F, |y.1 - u| :=
              Finset.single_le_sum (f := fun y : Λ₁ ↦ |y.1 - u|) (fun _ _ ↦ abs_nonneg _) hxF
          _ ≤ N := hN
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_not
      rcases hx_not with hlt | hgt
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        let k : ℕ := ⌊(u - 1) - x.1⌋₊
        have hk0 : 0 ≤ (u - 1) - x.1 := by linarith
        have hk_le_N : k < N + 1 := by
          have hk1 : (k : ℝ) ≤ (u - 1) - x.1 := Nat.floor_le hk0
          have hk2 : (k : ℝ) ≤ N := by linarith [(abs_le.mp habs_le).1]
          exact Nat.lt_succ_of_le (Nat.cast_le.mp hk2)
        refine ⟨k, Finset.mem_range.mpr hk_le_N, Finset.mem_filter.mpr ⟨hxF, ?_, ?_⟩⟩
        · linarith [Nat.lt_floor_add_one ((u - 1) - x.1)]
        · linarith [Nat.floor_le hk0]
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        let k : ℕ := ⌊x.1 - (u + 1)⌋₊
        have hk0 : 0 ≤ x.1 - (u + 1) := by linarith
        have hk_le_N : k < N + 1 := by
          have hk1 : (k : ℝ) ≤ x.1 - (u + 1) := Nat.floor_le hk0
          have hk2 : (k : ℝ) ≤ N := by linarith [(abs_le.mp habs_le).2]
          exact Nat.lt_succ_of_le (Nat.cast_le.mp hk2)
        refine ⟨k, Finset.mem_range.mpr hk_le_N, Finset.mem_filter.mpr ⟨hxF, ?_, ?_⟩⟩
        · linarith [Nat.floor_le hk0]
        · linarith [Nat.lt_floor_add_one (x.1 - (u + 1))]
    have hcard_le_four : ∀ (a : ℝ) (G : Finset Λ₁),
        (∀ x ∈ G, x.1 ∈ Set.Icc a (a + 1)) → G.card ≤ 4 := fun a G hG ↦ by
      have hsub : Subtype.val '' (G : Set Λ₁) ⊆ Λ₁ ∩ Set.Icc a (a + 1) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.2, hG x (Finset.mem_coe.mp hx)⟩
      have hncard := Set.ncard_le_ncard hsub
        ((finite_fst_inter_Icc_of_isSpectralPair hΛ a (a + 1)).subset fun _ hx ↦ hx)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hncard
      exact hncard.trans (ncard_fst_inter_Icc_le_four hΛ a)
    have hpos_sum : ∀ k : ℕ,
        ∑ x ∈ posF k, unitSinc (u - x.1) ^ 2 ≤ 4 / (Real.pi * ((k : ℝ) + 1)) ^ 2 := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hterm : ∀ x ∈ posF k,
          unitSinc (u - x.1) ^ 2 ≤ 1 / (Real.pi * ((k : ℝ) + 1)) ^ 2 := fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).2
        have hdist : (k : ℝ) + 1 ≤ |u - x.1| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hm.1])]
          linarith [hm.1]
        have hne : u - x.1 ≠ 0 := abs_pos.mp (by linarith)
        have hdec := abs_unitSinc_le_inv_pi_mul_abs hne
        have hinv : (Real.pi * |u - x.1|)⁻¹ ≤ (Real.pi * ((k : ℝ) + 1))⁻¹ :=
          inv_anti₀ (mul_pos Real.pi_pos hk1) (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le)
        have hsq : |unitSinc (u - x.1)| ^ 2 ≤ ((Real.pi * ((k : ℝ) + 1))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hdec.trans hinv) 2
        rw [sq_abs] at hsq
        exact hsq.trans_eq (by rw [one_div, inv_pow])
      have hcard : ((posF k).card : ℝ) ≤ 4 := by
        exact_mod_cast hcard_le_four (u + (k : ℝ) + 1) (posF k) fun x hx ↦ by
          have hm := (Finset.mem_filter.mp hx).2
          exact ⟨hm.1, by linarith [hm.2]⟩
      calc ∑ x ∈ posF k, unitSinc (u - x.1) ^ 2
          ≤ ∑ _x ∈ posF k, (1 / (Real.pi * ((k : ℝ) + 1)) ^ 2) := Finset.sum_le_sum hterm
        _ = (posF k).card * (1 / (Real.pi * ((k : ℝ) + 1)) ^ 2) := by simp
        _ ≤ 4 * (1 / (Real.pi * ((k : ℝ) + 1)) ^ 2) := by gcongr
        _ = 4 / (Real.pi * ((k : ℝ) + 1)) ^ 2 := by ring
    have hneg_sum : ∀ k : ℕ,
        ∑ x ∈ negF k, unitSinc (u - x.1) ^ 2 ≤ 4 / (Real.pi * ((k : ℝ) + 1)) ^ 2 := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hterm : ∀ x ∈ negF k,
          unitSinc (u - x.1) ^ 2 ≤ 1 / (Real.pi * ((k : ℝ) + 1)) ^ 2 := fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).2
        have hdist : (k : ℝ) + 1 ≤ |u - x.1| := by
          rw [abs_of_nonneg (by linarith [hm.2])]
          linarith [hm.2]
        have hne : u - x.1 ≠ 0 := abs_pos.mp (by linarith)
        have hdec := abs_unitSinc_le_inv_pi_mul_abs hne
        have hinv : (Real.pi * |u - x.1|)⁻¹ ≤ (Real.pi * ((k : ℝ) + 1))⁻¹ :=
          inv_anti₀ (mul_pos Real.pi_pos hk1) (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le)
        have hsq : |unitSinc (u - x.1)| ^ 2 ≤ ((Real.pi * ((k : ℝ) + 1))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hdec.trans hinv) 2
        rw [sq_abs] at hsq
        exact hsq.trans_eq (by rw [one_div, inv_pow])
      have hcard : ((negF k).card : ℝ) ≤ 4 := by
        exact_mod_cast hcard_le_four (u - (k : ℝ) - 2) (negF k) fun x hx ↦ by
          have hm := (Finset.mem_filter.mp hx).2
          exact ⟨hm.1.le, by linarith [hm.2]⟩
      calc ∑ x ∈ negF k, unitSinc (u - x.1) ^ 2
          ≤ ∑ _x ∈ negF k, (1 / (Real.pi * ((k : ℝ) + 1)) ^ 2) := Finset.sum_le_sum hterm
        _ = (negF k).card * (1 / (Real.pi * ((k : ℝ) + 1)) ^ 2) := by simp
        _ ≤ 4 * (1 / (Real.pi * ((k : ℝ) + 1)) ^ 2) := by gcongr
        _ = 4 / (Real.pi * ((k : ℝ) + 1)) ^ 2 := by ring
    have hdisj_pos : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) posF := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦ by
        have hi := (Finset.mem_filter.mp hxi).2
        have hj := (Finset.mem_filter.mp hxj).2
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hi.2, hj.1]
        · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hj.2, hi.1]
    have hdisj_neg : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) negF := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦ by
        have hi := (Finset.mem_filter.mp hxi).2
        have hj := (Finset.mem_filter.mp hxj).2
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hi.1, hj.2]
        · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hj.1, hi.2]
    have hunion_le : ∀ A B : Finset Λ₁,
        ∑ x ∈ A ∪ B, unitSinc (u - x.1) ^ 2 ≤
          (∑ x ∈ A, unitSinc (u - x.1) ^ 2) + (∑ x ∈ B, unitSinc (u - x.1) ^ 2) := fun A B ↦ by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun x : Λ₁ ↦ unitSinc (u - x.1) ^ 2)
      have hnonneg : 0 ≤ ∑ x ∈ A ∩ B, unitSinc (u - x.1) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    calc ∑ x ∈ F, unitSinc (u - x.1) ^ 2
        ≤ ∑ x ∈ (Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF,
            unitSinc (u - x.1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ sq_nonneg _
      _ ≤ (∑ x ∈ (Finset.range (N + 1)).biUnion posF, unitSinc (u - x.1) ^ 2) +
            (∑ x ∈ (Finset.range (N + 1)).biUnion negF, unitSinc (u - x.1) ^ 2) :=
          hunion_le _ _
      _ = (∑ k ∈ Finset.range (N + 1), ∑ x ∈ posF k, unitSinc (u - x.1) ^ 2) +
            (∑ k ∈ Finset.range (N + 1), ∑ x ∈ negF k, unitSinc (u - x.1) ^ 2) := by
          rw [Finset.sum_biUnion hdisj_pos, Finset.sum_biUnion hdisj_neg]
      _ ≤ (∑ k ∈ Finset.range (N + 1), 4 / (Real.pi * ((k : ℝ) + 1)) ^ 2) +
            (∑ k ∈ Finset.range (N + 1), 4 / (Real.pi * ((k : ℝ) + 1)) ^ 2) :=
          add_le_add (Finset.sum_le_sum fun k _ ↦ hpos_sum k)
            (Finset.sum_le_sum fun k _ ↦ hneg_sum k)
      _ = (8 / Real.pi ^ 2) * ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 1) ^ 2 := by
          rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [Real.pi_ne_zero]
          ring
      _ ≤ (8 / Real.pi ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_one_div_succ_sq_le_two (N + 1)) (by positivity)
      _ = 16 / Real.pi ^ 2 := by ring
  have htsum_le : (∑' x : Λ₁, unitSinc (u - x.1) ^ 2) ≤ 16 / Real.pi ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt2 : 16 / Real.pi ^ 2 < 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  linarith

end GapUpperBound

/-! ### 3. Ordered `ℤ`-enumeration of the first-coordinate projection -/

section EnumFst

private def posFst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (_h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sInf {x ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ | posFst hΛ _h0 n < x}

private def negFst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (_h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sSup {x ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ | x < negFst hΛ _h0 n}

private lemma posFst_step_props {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) (n : ℕ) :
    posFst hΛ h0 (n + 1) ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∧
      0 < posFst hΛ h0 (n + 1) - posFst hΛ h0 n ∧
      posFst hΛ h0 (n + 1) - posFst hΛ h0 n ≤ 3 ∧
      ∀ x ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ,
        posFst hΛ h0 n < x → posFst hΛ h0 (n + 1) ≤ x := by
  let Λ₁ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  let a := posFst hΛ h0 n
  let S := {x ∈ Λ₁ | a < x}
  let F := Λ₁ ∩ Set.Icc a (a + 3)
  obtain ⟨y, hyΛ, hya1, hya3⟩ := nonempty_fst_inter_Icc_of_isSpectralPair hΛ (a + 2)
  have hyS : y ∈ S := ⟨hyΛ, by linarith⟩
  have hyF : y ∈ F := ⟨hyΛ, by linarith, by linarith⟩
  have hSF_ne : (S ∩ F).Nonempty := ⟨y, hyS, hyF⟩
  have hSF_fin : Set.Finite (S ∩ F) :=
    (finite_fst_inter_Icc_of_isSpectralPair hΛ a (a + 3)).subset Set.inter_subset_right
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.2.le⟩
  have hsInf_eq : sInf S = sInf (S ∩ F) := by
    refine le_antisymm (csInf_le_csInf hS_bdd hSF_ne Set.inter_subset_left) ?_
    refine le_csInf ⟨y, hyS⟩ fun z hz ↦ ?_
    by_cases hzF : z ∈ F
    · exact csInf_le hSF_fin.bddBelow ⟨hz, hzF⟩
    · have hz_gt : a + 3 < z := by
        by_contra hle
        exact hzF ⟨hz.1, hz.2.le, le_of_not_gt hle⟩
      exact (csInf_le hSF_fin.bddBelow ⟨hyS, hyF⟩).trans (by linarith)
  have hmem_SF : posFst hΛ h0 (n + 1) ∈ S ∩ F := by
    change sInf S ∈ S ∩ F
    rw [hsInf_eq]
    exact IsCompact.sInf_mem hSF_fin.isCompact hSF_ne
  refine ⟨hmem_SF.1.1, sub_pos.mpr hmem_SF.1.2, by linarith [hmem_SF.2.2.2], fun x hx hax ↦ ?_⟩
  change sInf S ≤ x
  exact csInf_le hS_bdd ⟨hx, hax⟩

private lemma negFst_step_props {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) (n : ℕ) :
    negFst hΛ h0 (n + 1) ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ∧
      0 < negFst hΛ h0 n - negFst hΛ h0 (n + 1) ∧
      negFst hΛ h0 n - negFst hΛ h0 (n + 1) ≤ 3 ∧
      ∀ x ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ,
        x < negFst hΛ h0 n → x ≤ negFst hΛ h0 (n + 1) := by
  let Λ₁ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  let a := negFst hΛ h0 n
  let S := {x ∈ Λ₁ | x < a}
  let F := Λ₁ ∩ Set.Icc (a - 3) a
  obtain ⟨y, hyΛ, hya3, hya1⟩ := nonempty_fst_inter_Icc_of_isSpectralPair hΛ (a - 2)
  have hyS : y ∈ S := ⟨hyΛ, by linarith⟩
  have hyF : y ∈ F := ⟨hyΛ, by linarith, by linarith⟩
  have hSF_ne : (S ∩ F).Nonempty := ⟨y, hyS, hyF⟩
  have hSF_fin : Set.Finite (S ∩ F) :=
    (finite_fst_inter_Icc_of_isSpectralPair hΛ (a - 3) a).subset Set.inter_subset_right
  have hS_bdd : BddAbove S := ⟨a, fun _ hx ↦ hx.2.le⟩
  have hsSup_eq : sSup S = sSup (S ∩ F) := by
    refine le_antisymm ?_ (csSup_le_csSup hS_bdd hSF_ne Set.inter_subset_left)
    refine csSup_le ⟨y, hyS⟩ fun z hz ↦ ?_
    by_cases hzF : z ∈ F
    · exact le_csSup hSF_fin.bddAbove ⟨hz, hzF⟩
    · have hz_lt : z < a - 3 := by
        by_contra hge
        exact hzF ⟨hz.1, le_of_not_gt hge, hz.2.le⟩
      exact (by linarith : z ≤ y).trans (le_csSup hSF_fin.bddAbove ⟨hyS, hyF⟩)
  have hmem_SF : negFst hΛ h0 (n + 1) ∈ S ∩ F := by
    change sSup S ∈ S ∩ F
    rw [hsSup_eq]
    exact IsCompact.sSup_mem hSF_fin.isCompact hSF_ne
  refine ⟨hmem_SF.1.1, sub_pos.mpr hmem_SF.1.2, by linarith [hmem_SF.2.2.1], fun x hx hxa ↦ ?_⟩
  change x ≤ sSup S
  exact le_csSup hS_bdd ⟨hx, hxa⟩

/-- Strictly increasing `ℤ`-indexed enumeration of the first-coordinate projection
`(fun l ↦ l 0) '' Λ` of a spectrum `Λ` of `twoSegmentMeasure t` containing `0`, normalized by
`enumFst hΛ h0 0 = 0`. -/
def enumFst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) : ℤ → ℝ
  | (n : ℕ) => posFst hΛ h0 n
  | Int.negSucc n => negFst hΛ h0 (n + 1)

/-- Normalization `enumFst hΛ h0 0 = 0`. -/
@[simp]
theorem enumFst_zero {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    enumFst hΛ h0 0 = 0 := by
  simp [enumFst, posFst]

/-- Every value `enumFst hΛ h0 n` lies in the first-coordinate projection of `Λ`. -/
theorem enumFst_mem {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) (n : ℤ) :
    enumFst hΛ h0 n ∈ (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact ⟨0, h0, rfl⟩
    | succ k => exact (posFst_step_props hΛ h0 k).1
  | negSucc m =>
    exact (negFst_step_props hΛ h0 m).1

/-- Every consecutive gap `enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n` lies in `(0, 3]`. -/
theorem enumFst_step_bounds {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) (n : ℤ) :
    0 < enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n ∧
      enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n ≤ 3 := by
  cases n with
  | ofNat m =>
    have h := posFst_step_props hΛ h0 m
    exact ⟨h.2.1, h.2.2.1⟩
  | negSucc m =>
    cases m with
    | zero =>
      have h := negFst_step_props hΛ h0 0
      exact ⟨h.2.1, h.2.2.1⟩
    | succ k =>
      have h := negFst_step_props hΛ h0 (k + 1)
      exact ⟨h.2.1, h.2.2.1⟩

/-- `enumFst hΛ h0` is strictly increasing on `ℤ`. -/
theorem strictMono_enumFst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    StrictMono (enumFst hΛ h0) :=
  strictMono_int_of_lt_succ fun n ↦ sub_pos.mp (enumFst_step_bounds hΛ h0 n).1

/-- The range of `enumFst hΛ h0` is the entire first-coordinate projection of `Λ`. -/
theorem range_enumFst {t : ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    Set.range (enumFst hΛ h0) = (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨n, rfl⟩
    exact enumFst_mem hΛ h0 n
  · obtain ⟨δ₁, hδ₁_pos, hsep⟩ := exists_pos_le_abs_sub_fst_of_isSpectralPair hΛ
    have hpos_step : ∀ k : ℕ, δ₁ ≤ posFst hΛ h0 (k + 1) - posFst hΛ h0 k := fun k ↦ by
      obtain ⟨l₁, hl₁, hl₁0⟩ := enumFst_mem hΛ h0 k
      obtain ⟨l₂, hl₂, hl₂0⟩ := enumFst_mem hΛ h0 (k + 1)
      dsimp only at hl₁0 hl₂0
      have hlt : l₁ 0 < l₂ 0 := by
        rw [hl₁0, hl₂0]
        exact sub_pos.mp (posFst_step_props hΛ h0 k).2.1
      have hne : l₁ ≠ l₂ := fun heq ↦ hlt.ne (by rw [heq])
      have hd := hsep l₁ hl₁ l₂ hl₂ hne
      rw [abs_of_pos (sub_pos.mpr hlt), hl₁0, hl₂0] at hd
      exact hd
    have hneg_step : ∀ k : ℕ, δ₁ ≤ negFst hΛ h0 k - negFst hΛ h0 (k + 1) := fun k ↦ by
      obtain ⟨l₁, hl₁, hl₁0⟩ := enumFst_mem hΛ h0 (-(k + 1 : ℤ))
      obtain ⟨l₂, hl₂, hl₂0⟩ := enumFst_mem hΛ h0 (-(k : ℤ))
      dsimp only at hl₁0 hl₂0
      have hlt : negFst hΛ h0 (k + 1) < negFst hΛ h0 k :=
        sub_pos.mp (negFst_step_props hΛ h0 k).2.1
      have heq1 : l₁ 0 = negFst hΛ h0 (k + 1) := by
        have hidx : (-(k + 1 : ℤ)) = Int.negSucc k := by omega
        rw [hidx] at hl₁0
        exact hl₁0
      have heq2 : l₂ 0 = negFst hΛ h0 k := by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, neg_zero, enumFst_zero] at hl₂0
          simpa [negFst] using hl₂0
        | succ m =>
          have hidx : (-((m + 1 : ℕ) : ℤ)) = Int.negSucc m := by omega
          rw [hidx] at hl₂0
          exact hl₂0
      have hne : l₁ ≠ l₂ := fun heq ↦ hlt.ne (by rw [← heq1, ← heq2, heq])
      have hd := hsep l₁ hl₁ l₂ hl₂ hne
      rw [heq1, heq2, abs_of_pos (sub_pos.mpr hlt)] at hd
      exact hd
    have hpos_grow : ∀ n : ℕ, (n : ℝ) * δ₁ ≤ posFst hΛ h0 n := fun n ↦ by
      induction n with
      | zero => simp [posFst]
      | succ k ih =>
        push_cast
        linarith [hpos_step k]
    have hneg_grow : ∀ n : ℕ, negFst hΛ h0 n ≤ -((n : ℝ) * δ₁) := fun n ↦ by
      induction n with
      | zero => simp [negFst]
      | succ k ih =>
        push_cast
        linarith [hneg_step k]
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · obtain ⟨N, hN⟩ := exists_nat_gt ((-x) / δ₁)
      have hN_le : negFst hΛ h0 N ≤ x := by
        have h1 : -x < (N : ℝ) * δ₁ := (div_lt_iff₀ hδ₁_pos).mp hN
        linarith [hneg_grow N]
      let P : ℕ → Prop := fun n ↦ negFst hΛ h0 n ≤ x
      have hP_ex : ∃ n, P n := ⟨N, hN_le⟩
      classical
      let m := Nat.find hP_ex
      have hm_le : negFst hΛ h0 m ≤ x := Nat.find_spec hP_ex
      cases hm0 : m with
      | zero =>
        rw [hm0] at hm_le
        change (0 : ℝ) ≤ x at hm_le
        linarith
      | succ k =>
        have hk_not : ¬ negFst hΛ h0 k ≤ x := Nat.find_min hP_ex (by omega)
        have hk_gt : negFst hΛ h0 k > x := lt_of_not_ge hk_not
        rw [hm0] at hm_le
        have hge := (negFst_step_props hΛ h0 k).2.2.2 x hx hk_gt
        exact ⟨Int.negSucc k, le_antisymm hm_le hge⟩
    · exact ⟨0, enumFst_zero hΛ h0⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (x / δ₁)
      have hN_ge : x ≤ posFst hΛ h0 N := by
        have h1 : x < (N : ℝ) * δ₁ := (div_lt_iff₀ hδ₁_pos).mp hN
        linarith [hpos_grow N]
      let P : ℕ → Prop := fun n ↦ x ≤ posFst hΛ h0 n
      have hP_ex : ∃ n, P n := ⟨N, hN_ge⟩
      classical
      let m := Nat.find hP_ex
      have hm_ge : x ≤ posFst hΛ h0 m := Nat.find_spec hP_ex
      cases hm0 : m with
      | zero =>
        rw [hm0] at hm_ge
        change x ≤ (0 : ℝ) at hm_ge
        linarith
      | succ k =>
        have hk_not : ¬ x ≤ posFst hΛ h0 k := Nat.find_min hP_ex (by omega)
        have hk_lt : posFst hΛ h0 k < x := lt_of_not_ge hk_not
        rw [hm0] at hm_ge
        have hle := (posFst_step_props hΛ h0 k).2.2.2 x hx hk_lt
        exact ⟨(k + 1 : ℕ), le_antisymm hle hm_ge⟩

end EnumFst

/-! ### 4. Finite complexity (Lemma 4.3) -/

section FiniteComplexity

private lemma analyticOnNhd_unitSinc : AnalyticOnNhd ℝ unitSinc Set.univ := by
  have heq : unitSinc = fun x : ℝ ↦ (Complex.sinc (Real.pi * (x : ℂ))).re := by
    ext x
    simp
  rw [heq]
  intro x _
  have hofReal : AnalyticAt ℝ (fun y : ℝ ↦ (y : ℂ)) x := Complex.ofRealCLM.analyticAt x
  have hmul : AnalyticAt ℝ (fun y : ℝ ↦ (Real.pi : ℂ) * (y : ℂ)) x :=
    (analyticAt_const (v := (Real.pi : ℂ))).mul hofReal
  have hsinc : AnalyticAt ℝ Complex.sinc ((Real.pi : ℂ) * (x : ℂ)) :=
    AnalyticAt.restrictScalars (𝕜 := ℝ) (Complex.analyticAt_sinc _)
  exact (Complex.reCLM.analyticAt _).comp
    (hsinc.comp (f := fun y : ℝ ↦ (Real.pi : ℂ) * (y : ℂ)) hmul)

private lemma finite_Icc_unitSinc_sq_sub_eq_zero {c : ℝ} (hc : c ≠ 0) :
    {x ∈ Set.Icc (0 : ℝ) 3 | unitSinc x ^ 2 - unitSinc (x + c) ^ 2 = 0}.Finite := by
  let g : ℝ → ℝ := fun x ↦ unitSinc x ^ 2 - unitSinc (x + c) ^ 2
  have hg_an : AnalyticOnNhd ℝ g Set.univ := fun x _ ↦ by
    have h1 : AnalyticAt ℝ unitSinc x := analyticOnNhd_unitSinc x (Set.mem_univ x)
    have hadd : AnalyticAt ℝ (fun y : ℝ ↦ y + c) x :=
      (analyticAt_id (𝕜 := ℝ) (z := x)).add (analyticAt_const (v := c))
    have h2 : AnalyticAt ℝ (fun y : ℝ ↦ unitSinc (y + c)) x :=
      AnalyticAt.comp (g := unitSinc) (f := fun y : ℝ ↦ y + c)
        (analyticOnNhd_unitSinc (x + c) (Set.mem_univ _)) hadd
    exact (h1.pow 2).sub (h2.pow 2)
  have hg0 : g 0 ≠ 0 := by
    dsimp [g]
    rw [unitSinc_zero, zero_add, one_pow]
    have hlt : |unitSinc c| < 1 := abs_unitSinc_lt_one_of_ne_zero hc
    have hsq : unitSinc c ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (unitSinc c)]
    linarith
  by_contra hinf
  let S := {x ∈ Set.Icc (0 : ℝ) 3 | g x = 0}
  obtain ⟨z₀, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact
    (Set.not_finite.mp hinf) isCompact_Icc (fun _ hx ↦ hx.1)
  have hneBot : (𝓝[S \ {z₀}] z₀).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, g z = 0 := by
    intro hev
    obtain ⟨U, hU_open, hz₀U, hU_sub⟩ := mem_nhdsWithin.mp hev
    have hmem : S \ {z₀} ∈ 𝓝[S \ {z₀}] z₀ := self_mem_nhdsWithin
    have hU_mem : U ∈ 𝓝[S \ {z₀}] z₀ := nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)
    obtain ⟨w, hw⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU_mem hmem)
    exact hU_sub ⟨hw.1, hw.2.2⟩ hw.2.1.2
  have heq0 : Set.EqOn g 0 Set.univ :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ z₀) hfreq
  exact hg0 (heq0 (Set.mem_univ 0))

private lemma abs_sub_snd_mul_abs_sin_eq {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Λ) (hq : q ∈ Λ)
    (h0 : p 0 ≠ q 0) (h1 : p 1 ≠ q 1) :
    |p 1 - q 1| * |Real.sin (Real.pi * (p 0 - q 0))| =
      |p 0 - q 0| * |Real.sin (Real.pi * (p 1 - q 1))| := by
  have hpq : p ≠ q := fun heq ↦ h0 (by simp [heq])
  have h0ne : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr h0
  have h1ne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
  have hz : fourierMeasure (twoSegmentMeasure t) (p - q) = 0 :=
    (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal
      q hq p hp (Ne.symm hpq)
  have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hz
  simp only [PiLp.sub_apply] at habs
  rw [unitSinc_of_ne_zero h0ne, unitSinc_of_ne_zero h1ne,
    abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos] at habs
  have ha1 : Real.pi * |p 0 - q 0| ≠ 0 := mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr h0ne)
  have ha2 : Real.pi * |p 1 - q 1| ≠ 0 := mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr h1ne)
  rw [div_eq_div_iff ha1 ha2] at habs
  exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)

private lemma sum_range_one_div_add_ten_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 10) ^ 2 ≤ 1 / 9 := by
  have hbound : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, 1 / ((k : ℝ) + 10) ^ 2 ≤ 1 / 9 - 1 / ((M : ℝ) + 9) := by
    intro M
    induction M with
    | zero =>
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm9 : (0 : ℝ) < (m : ℝ) + 9 := by positivity
      have hm10 : (0 : ℝ) < (m : ℝ) + 10 := by positivity
      have hstep : 1 / ((m : ℝ) + 10) ^ 2 ≤ 1 / ((m : ℝ) + 9) - 1 / ((m : ℝ) + 10) := by
        rw [div_sub_div _ _ hm9.ne' hm10.ne', one_mul, mul_one,
          show (m : ℝ) + 10 - ((m : ℝ) + 9) = 1 by ring]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm9 hm10) ?_
        nlinarith
      rw [show ((m + 1 : ℕ) : ℝ) + 9 = (m : ℝ) + 10 by push_cast; ring]
      linarith
  have hm9 : (0 : ℝ) < (N : ℝ) + 9 := by positivity
  linarith [hbound N, one_div_nonneg.mpr hm9.le]

private lemma exists_snd_sub_bound_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a ∈ Λ, ∀ b ∈ Λ,
      0 < b 0 - a 0 → b 0 - a 0 ≤ 3 → |b 1 - a 1| ≤ M := by
  classical
  obtain ⟨δ₁, hδ₁, hsep₁⟩ := exists_pos_le_abs_sub_fst_of_isSpectralPair hΛ
  let M : ℝ := max 1 (400 / δ₁)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge : 400 / δ₁ ≤ M := le_max_right _ _
  refine ⟨M, hM_pos, fun a ha b hb hba_pos hba_le ↦ ?_⟩
  by_contra hgt
  have hba_big : M < |b 1 - a 1| := lt_of_not_ge hgt
  have hba0_ne : b 0 ≠ a 0 := ne_of_gt (sub_pos.mp hba_pos)
  have hba1_ne : b 1 ≠ a 1 := sub_ne_zero.mp (abs_pos.mp (lt_trans hM_pos hba_big))
  have hsin_ba : |Real.sin (Real.pi * (b 0 - a 0))| ≤ 3 / M := by
    have hcross := abs_sub_snd_mul_abs_sin_eq hΛ hb ha hba0_ne hba1_ne
    have h1 : |b 1 - a 1| * |Real.sin (Real.pi * (b 0 - a 0))| ≤ 3 := by
      calc |b 1 - a 1| * |Real.sin (Real.pi * (b 0 - a 0))|
          = |b 0 - a 0| * |Real.sin (Real.pi * (b 1 - a 1))| := hcross
        _ ≤ 3 * 1 := mul_le_mul (by rwa [abs_of_pos hba_pos]) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by norm_num)
        _ = 3 := mul_one 3
    rw [le_div_iff₀ hM_pos]
    nlinarith [abs_nonneg (Real.sin (Real.pi * (b 0 - a 0)))]
  have hsin_local : ∀ l ∈ Λ, l ≠ a → |l 0 - a 0| ≤ 10 →
      |Real.sin (Real.pi * (l 0 - a 0))| ≤ 29 / M := fun l hl hla hle10 ↦ by
    have hla0_ne : l 0 ≠ a 0 := sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le hδ₁
      (hsep₁ a ha l hl (Ne.symm hla))))
    have htri1 : M < |l 1 - a 1| + |l 1 - b 1| := by
      have hsub : b 1 - a 1 = (l 1 - a 1) - (l 1 - b 1) := by ring
      calc M < |b 1 - a 1| := hba_big
        _ = |(l 1 - a 1) - (l 1 - b 1)| := by rw [hsub]
        _ ≤ |l 1 - a 1| + |l 1 - b 1| := abs_sub _ _
    by_cases hhalf : M / 2 < |l 1 - a 1|
    · have hla1_ne : l 1 ≠ a 1 := sub_ne_zero.mp (abs_pos.mp (by linarith))
      have hcross := abs_sub_snd_mul_abs_sin_eq hΛ hl ha hla0_ne hla1_ne
      have h1 : (M / 2) * |Real.sin (Real.pi * (l 0 - a 0))| ≤ 10 := by
        calc (M / 2) * |Real.sin (Real.pi * (l 0 - a 0))|
            ≤ |l 1 - a 1| * |Real.sin (Real.pi * (l 0 - a 0))| :=
              mul_le_mul_of_nonneg_right hhalf.le (abs_nonneg _)
          _ = |l 0 - a 0| * |Real.sin (Real.pi * (l 1 - a 1))| := hcross
          _ ≤ 10 * 1 := mul_le_mul hle10 (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
          _ = 10 := mul_one 10
      have hle20 : |Real.sin (Real.pi * (l 0 - a 0))| ≤ 20 / M := by
        rw [le_div_iff₀ hM_pos]
        linarith
      exact hle20.trans (div_le_div_of_nonneg_right (by norm_num) hM_pos.le)
    · have hhalf_b : M / 2 < |l 1 - b 1| := by linarith
      have hlb : l ≠ b := fun heq ↦ by simp [heq] at hhalf_b; linarith
      have hlb0_ne : l 0 ≠ b 0 := sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le hδ₁
        (hsep₁ b hb l hl (Ne.symm hlb))))
      have hlb1_ne : l 1 ≠ b 1 := sub_ne_zero.mp (abs_pos.mp (by linarith))
      have hlb0_le : |l 0 - b 0| ≤ 13 := by
        have hsub : l 0 - b 0 = (l 0 - a 0) - (b 0 - a 0) := by ring
        calc |l 0 - b 0| = |(l 0 - a 0) - (b 0 - a 0)| := by rw [hsub]
          _ ≤ |l 0 - a 0| + |b 0 - a 0| := abs_sub _ _
          _ ≤ 10 + 3 := add_le_add hle10 (by rwa [abs_of_pos hba_pos])
          _ = 13 := by norm_num
      have hcross := abs_sub_snd_mul_abs_sin_eq hΛ hl hb hlb0_ne hlb1_ne
      have h1 : (M / 2) * |Real.sin (Real.pi * (l 0 - b 0))| ≤ 13 := by
        calc (M / 2) * |Real.sin (Real.pi * (l 0 - b 0))|
            ≤ |l 1 - b 1| * |Real.sin (Real.pi * (l 0 - b 0))| :=
              mul_le_mul_of_nonneg_right hhalf_b.le (abs_nonneg _)
          _ = |l 0 - b 0| * |Real.sin (Real.pi * (l 1 - b 1))| := hcross
          _ ≤ 13 * 1 := mul_le_mul hlb0_le (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
          _ = 13 := mul_one 13
      have hsin_lb : |Real.sin (Real.pi * (l 0 - b 0))| ≤ 26 / M := by
        rw [le_div_iff₀ hM_pos]
        linarith
      have hadd_id : Real.sin (Real.pi * (l 0 - a 0)) =
          Real.sin (Real.pi * (l 0 - b 0)) * Real.cos (Real.pi * (b 0 - a 0)) +
            Real.cos (Real.pi * (l 0 - b 0)) * Real.sin (Real.pi * (b 0 - a 0)) := by
        have h := Real.sin_add (Real.pi * (l 0 - b 0)) (Real.pi * (b 0 - a 0))
        convert h using 2
        ring
      have htri_sin : |Real.sin (Real.pi * (l 0 - a 0))| ≤
          |Real.sin (Real.pi * (l 0 - b 0))| + |Real.sin (Real.pi * (b 0 - a 0))| := by
        rw [hadd_id]
        have h1' := abs_add_le
          (Real.sin (Real.pi * (l 0 - b 0)) * Real.cos (Real.pi * (b 0 - a 0)))
          (Real.cos (Real.pi * (l 0 - b 0)) * Real.sin (Real.pi * (b 0 - a 0)))
        rw [abs_mul, abs_mul] at h1'
        nlinarith [Real.abs_cos_le_one (Real.pi * (b 0 - a 0)),
          Real.abs_cos_le_one (Real.pi * (l 0 - b 0)),
          abs_nonneg (Real.sin (Real.pi * (l 0 - b 0))),
          abs_nonneg (Real.sin (Real.pi * (b 0 - a 0)))]
      linarith [show (26 : ℝ) / M + 3 / M = 29 / M by ring]
  let Λ₁ : Set ℝ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  obtain ⟨_, htsum⟩ := two_eq_tsum_unitSinc_sq_fst hΛ (a 0)
  have hfin_le : ∀ F : Finset Λ₁,
      ∑ x ∈ F, unitSinc (a 0 - x.1) ^ 2 ≤ 13 / 10 := fun F ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ x ∈ F, |x.1 - a 0|)
    let centerF : Finset Λ₁ := F.filter (fun x ↦ x.1 = a 0)
    let midF : Finset Λ₁ :=
      F.filter (fun x ↦ x.1 ≠ a 0 ∧ x.1 ∈ Set.Icc (a 0 - 10) (a 0 + 10))
    let posF : ℕ → Finset Λ₁ := fun k ↦
      F.filter (fun x ↦ x.1 ∈ Set.Ico (a 0 + (k : ℝ) + 10) (a 0 + (k : ℝ) + 11))
    let negF : ℕ → Finset Λ₁ := fun k ↦
      F.filter (fun x ↦ x.1 ∈ Set.Ioc (a 0 - (k : ℝ) - 11) (a 0 - (k : ℝ) - 10))
    have hcover : F ⊆ centerF ∪ (midF ∪
        ((Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF)) := by
      intro x hxF
      by_cases hxeq : x.1 = a 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxF, hxeq⟩)
      · apply Finset.mem_union_right
        by_cases hxmid : x.1 ∈ Set.Icc (a 0 - 10) (a 0 + 10)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxF, hxeq, hxmid⟩)
        · apply Finset.mem_union_right
          have habs_le : |x.1 - a 0| ≤ N := by
            calc |x.1 - a 0| ≤ ∑ y ∈ F, |y.1 - a 0| :=
                  Finset.single_le_sum (f := fun y : Λ₁ ↦ |y.1 - a 0|)
                    (fun _ _ ↦ abs_nonneg _) hxF
              _ ≤ N := hN
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxmid
          rcases hxmid with hlt | hgt
          · apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            let k : ℕ := ⌊(a 0 - 10) - x.1⌋₊
            have hk0 : 0 ≤ (a 0 - 10) - x.1 := by linarith
            have hk_le_N : k < N + 1 := by
              have hk1 : (k : ℝ) ≤ (a 0 - 10) - x.1 := Nat.floor_le hk0
              have hk2 : (k : ℝ) ≤ N := by linarith [(abs_le.mp habs_le).1]
              exact Nat.lt_succ_of_le (Nat.cast_le.mp hk2)
            refine ⟨k, Finset.mem_range.mpr hk_le_N, Finset.mem_filter.mpr ⟨hxF, ?_, ?_⟩⟩
            · linarith [Nat.lt_floor_add_one ((a 0 - 10) - x.1)]
            · linarith [Nat.floor_le hk0]
          · apply Finset.mem_union_left
            rw [Finset.mem_biUnion]
            let k : ℕ := ⌊x.1 - (a 0 + 10)⌋₊
            have hk0 : 0 ≤ x.1 - (a 0 + 10) := by linarith
            have hk_le_N : k < N + 1 := by
              have hk1 : (k : ℝ) ≤ x.1 - (a 0 + 10) := Nat.floor_le hk0
              have hk2 : (k : ℝ) ≤ N := by linarith [(abs_le.mp habs_le).2]
              exact Nat.lt_succ_of_le (Nat.cast_le.mp hk2)
            refine ⟨k, Finset.mem_range.mpr hk_le_N, Finset.mem_filter.mpr ⟨hxF, ?_, ?_⟩⟩
            · linarith [Nat.floor_le hk0]
            · linarith [Nat.lt_floor_add_one (x.1 - (a 0 + 10))]
    have hcard_le_four : ∀ (u : ℝ) (G : Finset Λ₁),
        (∀ x ∈ G, x.1 ∈ Set.Icc u (u + 1)) → G.card ≤ 4 := fun u G hG ↦ by
      have hsub : Subtype.val '' (G : Set Λ₁) ⊆ Λ₁ ∩ Set.Icc u (u + 1) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.2, hG x (Finset.mem_coe.mp hx)⟩
      have hncard := Set.ncard_le_ncard hsub
        ((finite_fst_inter_Icc_of_isSpectralPair hΛ u (u + 1)).subset fun _ hx ↦ hx)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hncard
      exact hncard.trans (ncard_fst_inter_Icc_le_four hΛ u)
    have hcenter_sum : ∑ x ∈ centerF, unitSinc (a 0 - x.1) ^ 2 ≤ 1 := by
      have hcard1 : centerF.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
        apply Subtype.ext
        have hx0 := (Finset.mem_filter.mp hx).2
        have hy0 := (Finset.mem_filter.mp hy).2
        linarith
      have hterm : ∀ x ∈ centerF, unitSinc (a 0 - x.1) ^ 2 ≤ 1 := fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2, sub_self, unitSinc_zero, one_pow]
      calc ∑ x ∈ centerF, unitSinc (a 0 - x.1) ^ 2
          ≤ ∑ _x ∈ centerF, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (centerF.card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard1
    have hmid_card : midF.card ≤ 80 := by
      let J : Finset ℤ := Finset.Icc (-10 : ℤ) 9
      let box : ℤ → Finset Λ₁ := fun j ↦
        midF.filter (fun x ↦ x.1 ∈ Set.Icc (a 0 + (j : ℝ)) (a 0 + (j : ℝ) + 1))
      have hmid_cov : midF ⊆ J.biUnion box := by
        intro x hx
        have hm := (Finset.mem_filter.mp hx).2.2
        by_cases htop : x.1 = a 0 + 10
        · refine Finset.mem_biUnion.mpr ⟨9, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩ <;> norm_num <;> linarith
        · let j : ℤ := ⌊x.1 - a 0⌋
          have hj_lo : (-10 : ℤ) ≤ j := Int.le_floor.mpr (by push_cast; linarith [hm.1])
          have hj_hi : j ≤ 9 := by
            have hlt10 : x.1 - a 0 < ((10 : ℤ) : ℝ) := by
              norm_num
              exact lt_of_le_of_ne (by linarith [hm.2]) (by intro h; exact htop (by linarith))
            have hltj : j < 10 := Int.floor_lt.mpr hlt10
            omega
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩,
            Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
          · linarith [Int.floor_le (x.1 - a 0)]
          · linarith [Int.lt_floor_add_one (x.1 - a 0)]
      calc midF.card ≤ (J.biUnion box).card := Finset.card_le_card hmid_cov
        _ ≤ ∑ j ∈ J, (box j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, 4 := Finset.sum_le_sum fun j _ ↦
            hcard_le_four (a 0 + (j : ℝ)) (box j) fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ = J.card * 4 := by simp
        _ = 80 := by simp [J]
    have hmid_sum : ∑ x ∈ midF, unitSinc (a 0 - x.1) ^ 2 ≤ 1 / 5 := by
      have hterm : ∀ x ∈ midF, unitSinc (a 0 - x.1) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := fun x hx ↦ by
        obtain ⟨hxne, hxm⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨l, hl, hl0⟩ := x.2
        dsimp only at hl0
        have hla : l ≠ a := fun heq ↦ hxne (by simp [← hl0, heq])
        have hle10 : |l 0 - a 0| ≤ 10 := abs_le.mpr ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
        have hsin := hsin_local l hl hla hle10
        have hdist : δ₁ ≤ |l 0 - a 0| := hsep₁ a ha l hl (Ne.symm hla)
        have hne0 : l 0 - a 0 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ₁ hdist)
        have habs_sinc : |unitSinc (a 0 - x.1)| ≤ 1 / 20 := by
          rw [← hl0, ← neg_sub, unitSinc_neg, unitSinc_of_ne_zero hne0, abs_div, abs_mul,
            abs_of_pos Real.pi_pos]
          have hden : 580 ≤ Real.pi * |l 0 - a 0| * M := by
            have h1 : 3 * δ₁ ≤ Real.pi * |l 0 - a 0| :=
              mul_le_mul Real.pi_gt_three.le hdist hδ₁.le (by positivity)
            have h2 : 400 ≤ δ₁ * M := by
              have h := (div_le_iff₀ hδ₁).mp hM_ge
              linarith
            nlinarith
          have hnum : |Real.sin (Real.pi * (l 0 - a 0))| * M ≤ 29 :=
            (le_div_iff₀ hM_pos).mp hsin
          rw [div_le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hne0)) (by norm_num)]
          nlinarith [abs_nonneg (Real.sin (Real.pi * (l 0 - a 0)))]
        have hsq : |unitSinc (a 0 - x.1)| ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_sinc 2
        rwa [sq_abs] at hsq
      calc ∑ x ∈ midF, unitSinc (a 0 - x.1) ^ 2
          ≤ ∑ _x ∈ midF, (1 / 20 : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (midF.card : ℝ) * (1 / 20 : ℝ) ^ 2 := by simp
        _ ≤ 80 * (1 / 20 : ℝ) ^ 2 := by
            have hc : (midF.card : ℝ) ≤ 80 := by exact_mod_cast hmid_card
            nlinarith
        _ = 1 / 5 := by norm_num
    have hpos_sum : ∀ k : ℕ,
        ∑ x ∈ posF k, unitSinc (a 0 - x.1) ^ 2 ≤ 4 / (Real.pi * ((k : ℝ) + 10)) ^ 2 := fun k ↦ by
      have hk10 : (0 : ℝ) < (k : ℝ) + 10 := by positivity
      have hterm : ∀ x ∈ posF k,
          unitSinc (a 0 - x.1) ^ 2 ≤ 1 / (Real.pi * ((k : ℝ) + 10)) ^ 2 := fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).2
        have hdist : (k : ℝ) + 10 ≤ |a 0 - x.1| := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hm.1])]
          linarith [hm.1]
        have hne : a 0 - x.1 ≠ 0 := abs_pos.mp (by linarith)
        have hdec := abs_unitSinc_le_inv_pi_mul_abs hne
        have hinv : (Real.pi * |a 0 - x.1|)⁻¹ ≤ (Real.pi * ((k : ℝ) + 10))⁻¹ :=
          inv_anti₀ (mul_pos Real.pi_pos hk10) (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le)
        have hsq : |unitSinc (a 0 - x.1)| ^ 2 ≤ ((Real.pi * ((k : ℝ) + 10))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hdec.trans hinv) 2
        rw [sq_abs] at hsq
        exact hsq.trans_eq (by rw [one_div, inv_pow])
      have hcard : ((posF k).card : ℝ) ≤ 4 := by
        exact_mod_cast hcard_le_four (a 0 + (k : ℝ) + 10) (posF k) fun x hx ↦ by
          have hm := (Finset.mem_filter.mp hx).2
          exact ⟨hm.1, by linarith [hm.2]⟩
      calc ∑ x ∈ posF k, unitSinc (a 0 - x.1) ^ 2
          ≤ ∑ _x ∈ posF k, (1 / (Real.pi * ((k : ℝ) + 10)) ^ 2) := Finset.sum_le_sum hterm
        _ = (posF k).card * (1 / (Real.pi * ((k : ℝ) + 10)) ^ 2) := by simp
        _ ≤ 4 * (1 / (Real.pi * ((k : ℝ) + 10)) ^ 2) := by gcongr
        _ = 4 / (Real.pi * ((k : ℝ) + 10)) ^ 2 := by ring
    have hneg_sum : ∀ k : ℕ,
        ∑ x ∈ negF k, unitSinc (a 0 - x.1) ^ 2 ≤ 4 / (Real.pi * ((k : ℝ) + 10)) ^ 2 := fun k ↦ by
      have hk10 : (0 : ℝ) < (k : ℝ) + 10 := by positivity
      have hterm : ∀ x ∈ negF k,
          unitSinc (a 0 - x.1) ^ 2 ≤ 1 / (Real.pi * ((k : ℝ) + 10)) ^ 2 := fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).2
        have hdist : (k : ℝ) + 10 ≤ |a 0 - x.1| := by
          rw [abs_of_nonneg (by linarith [hm.2])]
          linarith [hm.2]
        have hne : a 0 - x.1 ≠ 0 := abs_pos.mp (by linarith)
        have hdec := abs_unitSinc_le_inv_pi_mul_abs hne
        have hinv : (Real.pi * |a 0 - x.1|)⁻¹ ≤ (Real.pi * ((k : ℝ) + 10))⁻¹ :=
          inv_anti₀ (mul_pos Real.pi_pos hk10) (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le)
        have hsq : |unitSinc (a 0 - x.1)| ^ 2 ≤ ((Real.pi * ((k : ℝ) + 10))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hdec.trans hinv) 2
        rw [sq_abs] at hsq
        exact hsq.trans_eq (by rw [one_div, inv_pow])
      have hcard : ((negF k).card : ℝ) ≤ 4 := by
        exact_mod_cast hcard_le_four (a 0 - (k : ℝ) - 11) (negF k) fun x hx ↦ by
          have hm := (Finset.mem_filter.mp hx).2
          exact ⟨hm.1.le, by linarith [hm.2]⟩
      calc ∑ x ∈ negF k, unitSinc (a 0 - x.1) ^ 2
          ≤ ∑ _x ∈ negF k, (1 / (Real.pi * ((k : ℝ) + 10)) ^ 2) := Finset.sum_le_sum hterm
        _ = (negF k).card * (1 / (Real.pi * ((k : ℝ) + 10)) ^ 2) := by simp
        _ ≤ 4 * (1 / (Real.pi * ((k : ℝ) + 10)) ^ 2) := by gcongr
        _ = 4 / (Real.pi * ((k : ℝ) + 10)) ^ 2 := by ring
    have hdisj_pos : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) posF := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦ by
        have hi := (Finset.mem_filter.mp hxi).2
        have hj := (Finset.mem_filter.mp hxj).2
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hi.2, hj.1]
        · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hj.2, hi.1]
    have hdisj_neg : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) negF := fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun x hxi hxj ↦ by
        have hi := (Finset.mem_filter.mp hxi).2
        have hj := (Finset.mem_filter.mp hxj).2
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hi.1, hj.2]
        · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hj.1, hi.2]
    have hunion_le : ∀ A B : Finset Λ₁,
        ∑ x ∈ A ∪ B, unitSinc (a 0 - x.1) ^ 2 ≤
          (∑ x ∈ A, unitSinc (a 0 - x.1) ^ 2) + (∑ x ∈ B, unitSinc (a 0 - x.1) ^ 2) := fun A B ↦ by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun x : Λ₁ ↦ unitSinc (a 0 - x.1) ^ 2)
      have hnonneg : 0 ≤ ∑ x ∈ A ∩ B, unitSinc (a 0 - x.1) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have htail_le :
        (∑ x ∈ (Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF,
          unitSinc (a 0 - x.1) ^ 2) ≤ 1 / 10 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h8_9 : (8 / Real.pi ^ 2) * (1 / 9 : ℝ) ≤ 1 / 10 := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc ∑ x ∈ (Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF,
              unitSinc (a 0 - x.1) ^ 2
          ≤ (∑ x ∈ (Finset.range (N + 1)).biUnion posF, unitSinc (a 0 - x.1) ^ 2) +
              (∑ x ∈ (Finset.range (N + 1)).biUnion negF, unitSinc (a 0 - x.1) ^ 2) :=
            hunion_le _ _
        _ = (∑ k ∈ Finset.range (N + 1), ∑ x ∈ posF k, unitSinc (a 0 - x.1) ^ 2) +
              (∑ k ∈ Finset.range (N + 1), ∑ x ∈ negF k, unitSinc (a 0 - x.1) ^ 2) := by
            rw [Finset.sum_biUnion hdisj_pos, Finset.sum_biUnion hdisj_neg]
        _ ≤ (∑ k ∈ Finset.range (N + 1), 4 / (Real.pi * ((k : ℝ) + 10)) ^ 2) +
              (∑ k ∈ Finset.range (N + 1), 4 / (Real.pi * ((k : ℝ) + 10)) ^ 2) :=
            add_le_add (Finset.sum_le_sum fun k _ ↦ hpos_sum k)
              (Finset.sum_le_sum fun k _ ↦ hneg_sum k)
        _ = (8 / Real.pi ^ 2) * ∑ k ∈ Finset.range (N + 1), 1 / ((k : ℝ) + 10) ^ 2 := by
            rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [Real.pi_ne_zero]
            ring
        _ ≤ (8 / Real.pi ^ 2) * (1 / 9) :=
            mul_le_mul_of_nonneg_left (sum_range_one_div_add_ten_sq_le (N + 1)) (by positivity)
        _ ≤ 1 / 10 := h8_9
    calc ∑ x ∈ F, unitSinc (a 0 - x.1) ^ 2
        ≤ ∑ x ∈ centerF ∪ (midF ∪
              ((Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF)),
            unitSinc (a 0 - x.1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ sq_nonneg _
      _ ≤ (∑ x ∈ centerF, unitSinc (a 0 - x.1) ^ 2) +
            ((∑ x ∈ midF, unitSinc (a 0 - x.1) ^ 2) +
              ∑ x ∈ (Finset.range (N + 1)).biUnion posF ∪ (Finset.range (N + 1)).biUnion negF,
                unitSinc (a 0 - x.1) ^ 2) :=
          (hunion_le _ _).trans (add_le_add_right (hunion_le midF _) _)
      _ ≤ 1 + (1 / 5 + 1 / 10) := add_le_add hcenter_sum (add_le_add hmid_sum htail_le)
      _ = 13 / 10 := by norm_num
  have htsum_le : (∑' x : Λ₁, unitSinc (a 0 - x.1) ^ 2) ≤ 13 / 10 :=
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  linarith

/-- **Finite complexity** (Lemma 4.3): for `t ≠ -1 / 2`, the set of consecutive gaps
`enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n` (`n : ℤ`) in the first-coordinate projection of any
spectrum `Λ` of `twoSegmentMeasure t` containing `0` is finite. -/
theorem finite_consecutive_gaps_fst_of_isSpectralPair {t : ℝ} (ht : t ≠ -1 / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ) :
    (Set.range fun n : ℤ ↦ enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n).Finite := by
  obtain ⟨M, hM, hbound⟩ := exists_snd_sub_bound_of_isSpectralPair hΛ
  have ht0 : 2 * t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  let B : ℕ := ⌈(M + 3) * |2 * t + 1|⌉₊ + 1
  let Kset : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (· ≠ 0)
  let S : Set ℝ := ({1, 2, 3} : Set ℝ) ∪
    ⋃ k ∈ Kset, {x ∈ Set.Icc (0 : ℝ) 3 |
      unitSinc x ^ 2 - unitSinc (x + (k : ℝ) / (2 * t + 1)) ^ 2 = 0}
  have hS_fin : S.Finite := by
    refine (Set.toFinite ({1, 2, 3} : Set ℝ)).union ?_
    refine Kset.finite_toSet.biUnion fun k hk ↦ ?_
    have hk_ne : k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hc_ne : (k : ℝ) / (2 * t + 1) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr hk_ne) ht0
    exact finite_Icc_unitSinc_sq_sub_eq_zero hc_ne
  refine hS_fin.subset ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨a, ha, ha0⟩ := enumFst_mem hΛ h0 n
  obtain ⟨b, hb, hb0⟩ := enumFst_mem hΛ h0 (n + 1)
  dsimp only at ha0 hb0 ⊢
  have hstep := enumFst_step_bounds hΛ h0 n
  rw [← ha0, ← hb0] at hstep ⊢
  set x : ℝ := b 0 - a 0
  have hx_pos : 0 < x := hstep.1
  have hx_le : x ≤ 3 := hstep.2
  have hab_ne : a ≠ b := fun heq ↦ hx_pos.ne (by simp [x, heq])
  have hy_bound : |b 1 - a 1| ≤ M := hbound a ha b hb hx_pos hx_le
  obtain ⟨ka, hka⟩ := sub_eq_div_of_isSpectralPair_twoSegmentMeasure ht hΛ h0 a ha
  obtain ⟨kb, hkb⟩ := sub_eq_div_of_isSpectralPair_twoSegmentMeasure ht hΛ h0 b hb
  let k : ℤ := kb - ka
  have hdiff_y : b 1 - a 1 = x + (k : ℝ) / (2 * t + 1) := by
    dsimp [x, k]
    push_cast
    rw [sub_div, ← hka, ← hkb]
    ring
  have hzero : fourierMeasure (twoSegmentMeasure t) (b - a) = 0 :=
    (orthonormal_expCharLp_iff (twoSegmentMeasure t) Λ).mp hΛ.orthonormal
      a ha b hb hab_ne
  have habs := abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero hzero
  simp only [PiLp.sub_apply] at habs
  change |unitSinc x| = |unitSinc (b 1 - a 1)| at habs
  rw [hdiff_y] at habs
  have hsq_eq : unitSinc x ^ 2 - unitSinc (x + (k : ℝ) / (2 * t + 1)) ^ 2 = 0 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) habs
    dsimp only at hsq
    rw [sq_abs, sq_abs] at hsq
    linarith
  by_cases hk0 : k = 0
  · apply Set.mem_union_left
    have hdiag : (b - a) 0 = (b - a) 1 := by
      simp only [PiLp.sub_apply]
      change x = b 1 - a 1
      rw [hdiff_y, hk0]
      simp
    obtain ⟨m, hm_ne, hm_eq⟩ :=
      (fourierMeasure_twoSegmentMeasure_eq_zero_iff_of_coord_eq hdiag).mp hzero
    simp only [PiLp.sub_apply] at hm_eq
    change x = (m : ℝ) at hm_eq
    have hm_pos : (0 : ℤ) < m := Int.cast_pos.mp (hm_eq ▸ hx_pos)
    have hm_le : m ≤ 3 := Int.cast_le.mp (hm_eq ▸ hx_le)
    rw [hm_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_cast
    omega
  · apply Set.mem_union_right
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, ⟨hx_pos.le, hx_le⟩, hsq_eq⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨?_, hk0⟩
    have hk_abs : |(k : ℝ)| ≤ (M + 3) * |2 * t + 1| := by
      have hk_eq : (k : ℝ) = ((b 1 - a 1) - x) * (2 * t + 1) := by
        rw [hdiff_y]
        field_simp [ht0]
        ring
      rw [hk_eq, abs_mul]
      have htri : |(b 1 - a 1) - x| ≤ M + 3 := by
        have := abs_sub (b 1 - a 1) x
        rw [abs_of_pos hx_pos] at this
        linarith
      exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
    have hk_lt_B : |(k : ℝ)| < (B : ℝ) := by
      have hceil : (M + 3) * |2 * t + 1| ≤ (⌈(M + 3) * |2 * t + 1|⌉₊ : ℝ) :=
        Nat.le_ceil _
      have : (B : ℝ) = (⌈(M + 3) * |2 * t + 1|⌉₊ : ℝ) + 1 := by simp [B]
      linarith
    have hk_int : |k| ≤ (B : ℤ) := by
      have : (|k| : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk_lt_B.le
      exact_mod_cast this
    exact abs_le.mp hk_int

end FiniteComplexity

end Papers.arxiv_2501_11367
