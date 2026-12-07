module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Aydın, Mehmet Küçükaslan,
   Mokhwetha Mabula, "Rough convergence on Riesz spaces", arXiv:2508.11320v1,
   https://arxiv.org/abs/2508.11320v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11320.PiecewisePoly

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Separating Piecewise-Polynomial Sequences in Section 2

This module formalizes the piecewise-polynomial sequence analysis from Section 2 ("Preliminaries")
of Abdullah Aydın, Mehmet Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz spaces*
(`arXiv:2508.11320v1`), proved under standard Lean axioms on the Riesz space `PiecewisePoly`
equipped with `pwC1SupNorm` and `pwC1Convergence`:

1. Explicit norm formula `pwC1SupNorm (piecewisePolyNet n - piecewisePolyElem) = 4 + 1 / (n + 1)`
   (`piecewisePoly_norm_diff`), non-convergence in `pwC1Convergence`
   (`piecewisePoly_not_converges`), and rough convergence for roughness `constPiecewisePoly 4`
   (`piecewisePoly_roughConverges`).
2. Source-discrepancy witness showing `(piecewisePolyNet n)` actually converges to
   `piecewisePolyElem` in `fullification pwC1Convergence` (`piecewisePoly_fullification`), together
   with the repaired alternating constant sequence `altPiecewisePolySeq` separating
   `RoughConverges` from `fullification` on `(PiecewisePoly, pwC1Convergence)`
   (`altPiecewisePoly_roughConverges_not_fullification`).

## Main declarations

- `Papers.arxiv_2508_11320.piecewisePolyLimit`, `Papers.arxiv_2508_11320.piecewisePolySeq`,
  `Papers.arxiv_2508_11320.piecewisePolyElem`, `Papers.arxiv_2508_11320.piecewisePolyNet`
- `Papers.arxiv_2508_11320.piecewisePoly_norm_diff`,
  `Papers.arxiv_2508_11320.piecewisePoly_not_converges`,
  `Papers.arxiv_2508_11320.piecewisePoly_fullification`,
  `Papers.arxiv_2508_11320.piecewisePoly_roughConverges`
- `Papers.arxiv_2508_11320.altPiecewisePolySeq`,
  `Papers.arxiv_2508_11320.altPiecewisePoly_roughConverges_not_fullification`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 2, Example 2.5 (lines 141–153): `piecewisePolyLimit`,
    `piecewisePolySeq`, `piecewisePolyElem`, `piecewisePolyNet`, `piecewisePoly_norm_diff`,
    `piecewisePoly_not_converges`, `piecewisePoly_roughConverges`, `piecewisePoly_fullification`,
    `altPiecewisePolySeq`, `altPiecewisePoly_roughConverges_not_fullification`

## Formalization Notes

See `README.md#formalization-notes` for Section 2, Example 2.5
(`AKM_Manuscript.tex`, lines 152–153): `piecewisePoly_fullification` and
`altPiecewisePoly_roughConverges_not_fullification`.
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology

/-- Limit function `f(t) = 0` for `t < 1/2` and `2t - 1` for `t ≥ 1/2`. -/
noncomputable def piecewisePolyLimit (t : ℝ) : ℝ :=
  if t < 1 / 2 then 0 else 2 * t - 1

/-- Approximating sequence `f_n(t) = |f(t) - 1 / (n + 1)|` on `ℝ`. -/
noncomputable def piecewisePolySeq (n : ℕ) (t : ℝ) : ℝ :=
  |piecewisePolyLimit t - 1 / ((n : ℝ) + 1)|

/-- Limit element `f` constructed inside the Riesz space `PiecewisePoly`. -/
noncomputable def piecewisePolyElem : PiecewisePoly :=
  0 ⊔ polyPiecewisePoly (Polynomial.C 2 * Polynomial.X - Polynomial.C 1)

@[simp]
lemma piecewisePolyElem_apply (t : Set.Icc (0 : ℝ) 1) :
    piecewisePolyElem t = piecewisePolyLimit t.1 := by
  unfold piecewisePolyElem piecewisePolyLimit
  simp only [PiecewisePoly.sup_apply, PiecewisePoly.zero_apply, polyPiecewisePoly_apply,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- Sequence `f_n = |f - 1 / (n + 1)|` inside the Riesz space `PiecewisePoly`. -/
noncomputable def piecewisePolyNet (n : ℕ) : PiecewisePoly :=
  |piecewisePolyElem - constPiecewisePoly (1 / ((n : ℝ) + 1))|

@[simp]
lemma piecewisePolyNet_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    piecewisePolyNet n t = piecewisePolySeq n t.1 := by
  simp [piecewisePolyNet, piecewisePolySeq]

private lemma pw_diff_left {n : ℕ} {t : ℝ} (ht : t ≤ 1 / 2) :
    piecewisePolySeq n t - piecewisePolyLimit t = 1 / ((n : ℝ) + 1) := by
  have hδ : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hf0 : piecewisePolyLimit t = 0 := by
    unfold piecewisePolyLimit
    split_ifs with h <;> linarith
  simp only [piecewisePolySeq, hf0, zero_sub, abs_neg, abs_of_nonneg hδ, sub_zero]

private lemma pw_diff_mid {n : ℕ} {t : ℝ} (ht1 : 1 / 2 ≤ t)
    (ht2 : t ≤ 1 / 2 + 1 / (2 * ((n : ℝ) + 1))) :
    piecewisePolySeq n t - piecewisePolyLimit t = 2 + 1 / ((n : ℝ) + 1) - 4 * t := by
  have hδpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 2 * t - 1 ≤ 1 / ((n : ℝ) + 1) := by
    have hmul : 2 * (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) = 1 + 1 / ((n : ℝ) + 1) := by field_simp
    linarith
  have hf1 : piecewisePolyLimit t = 2 * t - 1 := by
    unfold piecewisePolyLimit
    split_ifs with h
    · linarith
    · rfl
  simp only [piecewisePolySeq, hf1, abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

private lemma pw_diff_right {n : ℕ} {t : ℝ} (ht : 1 / 2 + 1 / (2 * ((n : ℝ) + 1)) ≤ t) :
    piecewisePolySeq n t - piecewisePolyLimit t = -(1 / ((n : ℝ) + 1)) := by
  have hδpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hge : 1 / ((n : ℝ) + 1) ≤ 2 * t - 1 := by
    have hmul : 2 * (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) = 1 + 1 / ((n : ℝ) + 1) := by field_simp
    linarith
  have ht1 : 1 / 2 ≤ t := by
    have : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  have hf1 : piecewisePolyLimit t = 2 * t - 1 := by
    unfold piecewisePolyLimit
    split_ifs with h
    · linarith
    · rfl
  simp only [piecewisePolySeq, hf1, abs_of_nonneg (sub_nonneg.mpr hge)]
  ring

private lemma hasDerivWithinAt_affine (c : ℝ) (s : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ c - 4 * t) (-4) s x := by
  simpa using ((hasDerivWithinAt_id x s).const_mul (4 : ℝ)).const_sub c

private lemma not_differentiableAt_of_left_right_deriv {h : ℝ → ℝ} {x₀ m₁ m₂ : ℝ}
    (hlen : m₁ ≠ m₂)
    (hleft : HasDerivWithinAt h m₁ (Set.Iio x₀) x₀)
    (hright : HasDerivWithinAt h m₂ (Set.Ioi x₀) x₀) :
    ¬ DifferentiableAt ℝ h x₀ := by
  intro hd
  have hd1 : deriv h x₀ = m₁ := by
    rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x₀),
      hleft.derivWithin (uniqueDiffWithinAt_Iio x₀)]
  have hd2 : deriv h x₀ = m₂ := by
    rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x₀),
      hright.derivWithin (uniqueDiffWithinAt_Ioi x₀)]
  exact hlen (hd1.symm.trans hd2)

private lemma pw_diff_extendIcc (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (piecewisePolyNet n - piecewisePolyElem).extendIcc s =
      piecewisePolySeq n s - piecewisePolyLimit s := by
  simp [hs]

private lemma pw_diff_deriv_le_four (n : ℕ) {t : ℝ}
    (ht : t ∈ {s ∈ Set.Icc (0 : ℝ) 1 |
      DifferentiableWithinAt ℝ (piecewisePolyNet n - piecewisePolyElem).extendIcc
        (Set.Icc (0 : ℝ) 1) s}) :
    |derivWithin (piecewisePolyNet n - piecewisePolyElem).extendIcc (Set.Icc (0 : ℝ) 1) t| ≤ 4 := by
  rcases ht with ⟨htIcc, hdiff⟩
  set d : PiecewisePoly := piecewisePolyNet n - piecewisePolyElem
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  set k : ℝ := 1 / 2 + 1 / (2 * ((n : ℝ) + 1))
  have h4k : 4 * k = 2 + 2 * δ := by simp only [k, δ]; field_simp; ring
  have hk_gt_half : 1 / 2 < k := by
    have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    dsimp only [k]; linarith
  have hk_le_one : k ≤ 1 := by
    have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [k]; linarith
  rcases lt_trichotomy t (1 / 2) with ht1 | rfl | ht1
  · have hev : d.extendIcc =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] t] fun _ ↦ δ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht1)] with s hsIcc hs
      rw [pw_diff_extendIcc n hsIcc, pw_diff_left hs.le]
    have hhd : HasDerivWithinAt d.extendIcc 0 (Set.Icc (0 : ℝ) 1) t :=
      (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) δ).congr_of_eventuallyEq hev
        (by rw [pw_diff_extendIcc n htIcc, pw_diff_left ht1.le])
    rw [hhd.derivWithin (uniqueDiffOn_Icc_zero_one t htIcc), abs_zero]; norm_num
  · exfalso
    refine not_differentiableAt_of_left_right_deriv (m₁ := 0) (m₂ := -4) (by norm_num) ?_ ?_
      (hdiff.differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num)))
    · refine (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Iio (1 / 2)) δ).congr_of_eventuallyEq ?_
        (by rw [pw_diff_extendIcc n htIcc, pw_diff_left le_rfl])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs1 hs0
      rw [pw_diff_extendIcc n ⟨hs0.le, by linarith [Set.mem_Iio.mp hs1]⟩,
        pw_diff_left (Set.mem_Iio.mp hs1).le]
    · refine (hasDerivWithinAt_affine (2 + δ) (Set.Ioi (1 / 2)) (1 / 2)).congr_of_eventuallyEq ?_
        (by rw [pw_diff_extendIcc n htIcc, pw_diff_left le_rfl]; ring)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hk_gt_half)]
        with s hs1 hs2
      rw [pw_diff_extendIcc n ⟨by linarith [Set.mem_Ioi.mp hs1],
        (Set.mem_Iio.mp hs2).le.trans hk_le_one⟩,
        pw_diff_mid (Set.mem_Ioi.mp hs1).le (Set.mem_Iio.mp hs2).le]
  · rcases lt_trichotomy t k with ht2 | rfl | ht2
    · have hev : d.extendIcc =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] t] fun s ↦ (2 + δ) - 4 * s := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds ht1 ht2)]
          with s hsIcc hs
        rw [pw_diff_extendIcc n hsIcc, pw_diff_mid hs.1.le hs.2.le]
      have hhd : HasDerivWithinAt d.extendIcc (-4) (Set.Icc (0 : ℝ) 1) t :=
        (hasDerivWithinAt_affine (2 + δ) (Set.Icc (0 : ℝ) 1) t).congr_of_eventuallyEq hev
          (by rw [pw_diff_extendIcc n htIcc, pw_diff_mid ht1.le ht2.le])
      rw [hhd.derivWithin (uniqueDiffOn_Icc_zero_one t htIcc)]; norm_num
    · rcases eq_or_lt_of_le hk_le_one with hk1 | hk1
      · have hev : d.extendIcc =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] k] fun s ↦ (2 + δ) - 4 * s := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hk_gt_half)]
            with s hsIcc hs
          have hsk : s ≤ k := hk1 ▸ hsIcc.2
          rw [pw_diff_extendIcc n hsIcc, pw_diff_mid hs.le hsk]
        have hhd : HasDerivWithinAt d.extendIcc (-4) (Set.Icc (0 : ℝ) 1) k :=
          (hasDerivWithinAt_affine (2 + δ) (Set.Icc (0 : ℝ) 1) k).congr_of_eventuallyEq hev
            (by rw [pw_diff_extendIcc n htIcc, pw_diff_mid hk_gt_half.le le_rfl])
        rw [hhd.derivWithin (uniqueDiffOn_Icc_zero_one k htIcc)]; norm_num
      · exfalso
        refine not_differentiableAt_of_left_right_deriv (m₁ := -4) (m₂ := 0) (by norm_num) ?_ ?_
          (hdiff.differentiableAt (Icc_mem_nhds (by linarith) hk1))
        · refine (hasDerivWithinAt_affine (2 + δ) (Set.Iio k) k).congr_of_eventuallyEq ?_
            (by rw [pw_diff_extendIcc n htIcc, pw_diff_right le_rfl]; linarith)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hk_gt_half)]
            with s hs2 hs1
          rw [pw_diff_extendIcc n ⟨by linarith [Set.mem_Ioi.mp hs1],
            (Set.mem_Iio.mp hs2).le.trans hk_le_one⟩,
            pw_diff_mid (Set.mem_Ioi.mp hs1).le (Set.mem_Iio.mp hs2).le]
        · refine (hasDerivWithinAt_const k (Set.Ioi k) (-δ)).congr_of_eventuallyEq ?_
            (by rw [pw_diff_extendIcc n htIcc, pw_diff_right le_rfl])
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hk1)]
            with s hs1 hs2
          rw [pw_diff_extendIcc n ⟨by linarith [Set.mem_Ioi.mp hs1], (Set.mem_Iio.mp hs2).le⟩,
            pw_diff_right (Set.mem_Ioi.mp hs1).le]
    · have hev : d.extendIcc =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] t] fun _ ↦ -δ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht2)]
          with s hsIcc hs
        rw [pw_diff_extendIcc n hsIcc, pw_diff_right hs.le]
      have hhd : HasDerivWithinAt d.extendIcc 0 (Set.Icc (0 : ℝ) 1) t :=
        (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (-δ)).congr_of_eventuallyEq hev
          (by rw [pw_diff_extendIcc n htIcc, pw_diff_right ht2.le])
      rw [hhd.derivWithin (uniqueDiffOn_Icc_zero_one t htIcc), abs_zero]; norm_num

/-- Explicit piecewise-`C^1` norm identity `‖f_n - f‖ = 4 + 1 / (n + 1)` on `PiecewisePoly`. -/
theorem piecewisePoly_norm_diff (n : ℕ) :
    pwC1SupNorm (piecewisePolyNet n - piecewisePolyElem) = 4 + 1 / ((n : ℝ) + 1) := by
  set d : PiecewisePoly := piecewisePolyNet n - piecewisePolyElem
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδpos : 0 < δ := by positivity
  set k : ℝ := 1 / 2 + 1 / (2 * ((n : ℝ) + 1))
  have h4k : 4 * k = 2 + 2 * δ := by simp only [k, δ]; field_simp; ring
  have hk_gt_half : 1 / 2 < k := by
    have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    dsimp only [k]; linarith
  have hk_le_one : k ≤ 1 := by
    have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [k]; linarith
  have hd_val : ∀ t : Set.Icc (0 : ℝ) 1, d t = piecewisePolySeq n t.1 - piecewisePolyLimit t.1 :=
    fun t ↦ by simp [d]
  have hd_bound : ∀ t : Set.Icc (0 : ℝ) 1, |d t| ≤ δ := by
    intro t; rw [hd_val t]
    rcases le_total t.1 (1 / 2) with ht1 | ht1
    · rw [pw_diff_left ht1, abs_of_pos hδpos]
    · rcases le_total t.1 k with ht2 | ht2
      · rw [pw_diff_mid ht1 ht2, abs_le]; exact ⟨by linarith, by linarith⟩
      · rw [pw_diff_right ht2, abs_neg, abs_of_pos hδpos]
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hsup1 : sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |d t|) '' Set.univ) = δ := by
    apply le_antisymm
    · refine csSup_le ⟨|d z₀|, z₀, Set.mem_univ z₀, rfl⟩ ?_
      rintro _ ⟨t, _, rfl⟩; exact hd_bound t
    · refine le_csSup ⟨δ, ?_⟩ ⟨z₀, Set.mem_univ z₀, ?_⟩
      · rintro _ ⟨t, _, rfl⟩; exact hd_bound t
      · dsimp only [z₀]; rw [hd_val, pw_diff_left (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hδpos]
  set m : ℝ := (1 / 2 + k) / 2
  have hm_gt : 1 / 2 < m := by dsimp only [m]; linarith
  have hm_lt : m < k := by dsimp only [m]; linarith
  have hmid_mem : m ∈
      {t ∈ Set.Icc (0 : ℝ) 1 |
        DifferentiableWithinAt ℝ d.extendIcc (Set.Icc (0 : ℝ) 1) t} ∧
      derivWithin d.extendIcc (Set.Icc (0 : ℝ) 1) m = -4 := by
    have hmIcc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hm_lt.le.trans hk_le_one⟩
    have hev : d.extendIcc =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] m] fun s ↦ (2 + δ) - 4 * s := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hm_gt hm_lt)] with s hs
      rw [pw_diff_extendIcc n ⟨by linarith [hs.1], hs.2.le.trans hk_le_one⟩,
        pw_diff_mid hs.1.le hs.2.le]
    have hhd : HasDerivWithinAt d.extendIcc (-4) (Set.Icc (0 : ℝ) 1) m :=
      (hasDerivWithinAt_affine (2 + δ) (Set.Icc (0 : ℝ) 1) m).congr_of_eventuallyEq hev
        (by rw [pw_diff_extendIcc n hmIcc, pw_diff_mid hm_gt.le hm_lt.le])
    exact ⟨⟨hmIcc, hhd.differentiableWithinAt⟩,
      hhd.derivWithin (uniqueDiffOn_Icc_zero_one m hmIcc)⟩
  have hsup2 :
      sSup ((fun t : ℝ ↦ |derivWithin d.extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
        {t ∈ Set.Icc (0 : ℝ) 1 |
          DifferentiableWithinAt ℝ d.extendIcc (Set.Icc (0 : ℝ) 1) t}) = 4 := by
    apply le_antisymm
    · refine csSup_le ⟨|derivWithin d.extendIcc (Set.Icc (0 : ℝ) 1) m|, m, hmid_mem.1, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; exact pw_diff_deriv_le_four n ht
    · refine le_csSup ⟨4, ?_⟩ ⟨m, hmid_mem.1, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩; exact pw_diff_deriv_le_four n ht
      · dsimp only; rw [hmid_mem.2]; norm_num
  rw [pwC1SupNorm_def, hsup1, hsup2]; ring

/-- The sequence `piecewisePolyNet` does not converge to `piecewisePolyElem` in
`pwC1Convergence`. -/
theorem piecewisePoly_not_converges :
    ¬ pwC1Convergence.Converges piecewisePolyNet piecewisePolyElem := by
  rw [pwC1Convergence_converges_iff]
  intro ht
  have hge : ∀ n : ℕ, (4 : ℝ) ≤ pwC1SupNorm (piecewisePolyNet n - piecewisePolyElem) := by
    intro n
    rw [piecewisePoly_norm_diff n]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (4 : ℝ))) ht
    (Filter.Eventually.of_forall hge)
  linarith

/-- Source-discrepancy witness: `piecewisePolyNet` is in fact `fullification`-convergent to
`piecewisePolyElem` under `pwC1Convergence` because the constant functions `y_n ≡ 1 / (n + 1)` lie
in `PiecewisePoly`, satisfy `|f_n - f| ≤ y_n`, and converge to `0` in `pwC1SupNorm`. -/
theorem piecewisePoly_fullification :
    fullification pwC1Convergence piecewisePolyNet piecewisePolyElem := by
  rw [fullification_iff]
  refine ⟨fun n : ℕ ↦ constPiecewisePoly (1 / ((n : ℝ) + 1)), ?_, ?_⟩
  · rw [pwC1Convergence_converges_iff]
    have hnorm : ∀ n : ℕ,
        pwC1SupNorm (constPiecewisePoly (1 / ((n : ℝ) + 1)) - 0) = 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [sub_zero, pwC1SupNorm_const, abs_of_nonneg hpos]
    simp_rw [hnorm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    refine PiecewisePoly.le_iff.mpr fun t ↦ ?_
    have hδpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hf_nonneg : 0 ≤ piecewisePolyLimit t.1 := by
      unfold piecewisePolyLimit
      split_ifs with h
      · exact le_rfl
      · linarith
    simp only [PiecewisePoly.abs_apply, PiecewisePoly.sub_apply, piecewisePolyNet_apply,
      piecewisePolyElem_apply, constPiecewisePoly_apply, piecewisePolySeq]
    calc |(|piecewisePolyLimit t.1 - 1 / ((n : ℝ) + 1)| - piecewisePolyLimit t.1)|
        = |(|piecewisePolyLimit t.1 - 1 / ((n : ℝ) + 1)| - |piecewisePolyLimit t.1|)| := by
          rw [abs_of_nonneg hf_nonneg]
      _ ≤ |(piecewisePolyLimit t.1 - 1 / ((n : ℝ) + 1)) - piecewisePolyLimit t.1| :=
          abs_abs_sub_abs_le _ _
      _ = 1 / ((n : ℝ) + 1) := by
          have hsub : (piecewisePolyLimit t.1 - 1 / ((n : ℝ) + 1)) - piecewisePolyLimit t.1 =
              -(1 / ((n : ℝ) + 1)) := by ring
          rw [hsub, abs_neg, abs_of_nonneg hδpos]

/-- The sequence `piecewisePolyNet` is rough `pwC1Convergence`-convergent to `piecewisePolyElem`
with constant roughness `constPiecewisePoly 4`. -/
theorem piecewisePoly_roughConverges :
    RoughConverges pwC1Convergence (constPiecewisePoly 4) piecewisePolyNet piecewisePolyElem := by
  refine RoughConverges.of_fullification ?_ piecewisePoly_fullification
  exact PiecewisePoly.le_iff.mpr fun t ↦ by simp

/-- Alternating constant sequence `g_n ≡ (-1)^n · 4` in `PiecewisePoly`, repairing the separation
between rough convergence and fullification on `(PiecewisePoly, pwC1Convergence)`. -/
noncomputable def altPiecewisePolySeq (n : ℕ) : PiecewisePoly :=
  constPiecewisePoly (if Even n then 4 else -4)

@[simp]
lemma altPiecewisePolySeq_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    altPiecewisePolySeq n t = if Even n then 4 else -4 := by
  simp [altPiecewisePolySeq]

/-- Repaired separation in `PiecewisePoly`: `altPiecewisePolySeq` is rough `pwC1Convergence`-
convergent to `0` for roughness `constPiecewisePoly 4`, yet is not `fullification`-convergent to
`0` under `pwC1Convergence`. -/
theorem altPiecewisePoly_roughConverges_not_fullification :
    RoughConverges pwC1Convergence (constPiecewisePoly 4) altPiecewisePolySeq 0 ∧
      ¬ fullification pwC1Convergence altPiecewisePolySeq 0 := by
  constructor
  · rw [roughConverges_iff]
    refine ⟨fun _ : ℕ ↦ 0, pwC1Convergence.converges_const 0, fun n ↦ ?_⟩
    refine PiecewisePoly.le_iff.mpr fun t ↦ ?_
    simp only [sub_zero, PiecewisePoly.abs_apply, altPiecewisePolySeq_apply, zero_add,
      constPiecewisePoly_apply]
    split_ifs <;> norm_num
  · rw [fullification_iff]
    rintro ⟨h, hh0, hbound⟩
    rw [pwC1Convergence_converges_iff] at hh0
    let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hge : ∀ n : ℕ, (4 : ℝ) ≤ pwC1SupNorm (h n - 0) := by
      intro n
      have hpt := PiecewisePoly.le_iff.mp (hbound n) z₀
      simp only [sub_zero, PiecewisePoly.abs_apply, altPiecewisePolySeq_apply] at hpt
      have h4 : (4 : ℝ) ≤ h n z₀ := by
        split_ifs at hpt <;> norm_num at hpt <;> exact hpt
      have habs : (4 : ℝ) ≤ |(h n - 0) z₀| := by
        rw [sub_zero]
        exact h4.trans (le_abs_self _)
      exact habs.trans (abs_apply_le_pwC1SupNorm (h n - 0) z₀)
    have hlim := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (4 : ℝ))) hh0
      (Filter.Eventually.of_forall hge)
    linarith

end Papers.arxiv_2508_11320
