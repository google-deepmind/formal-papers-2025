module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04392.RowMajorSeparation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Functions and Approximate Kolmogorov Superposition (Section 3.3)

Formalization of the sampled data flow (Eq. (3.38)), the piecewise-`S` outer functions
`g_q` (Eq. (3.39)), the approximate Kolmogorov superposition `f_N` (Definition 3.1
`Defn:Outer01`, Eq. (3.40)), global `C²`-smoothness of `g_q` and `f_N` (Remark 3.2
`S-g-remakr`), and the same-row piece lookup and oscillation bounds underlying Section 4 of
*Explicit Construction of Approximate Kolmogorov Superpositions with C2 Smoothness*
(`arXiv:2508.04392v2`) under standard Lean axioms.

## Main declarations

* `clampedShapeS`, `clampedShapeS_contDiff`: globally `C²`-smooth unit-clamped transition of
  `shapeS` on `ℝ`.
* `sampledVal`, `sampleSeq`: sampled function values `b_q^j = f(c_q^j) / N` and their row-major
  sequence `B_q` (Eq. (3.38)).
* `outerFun`, `outerFun_eq_on_piece`, `outerFun_unique_on_Icc`, `outerFun_contDiff`: outer function
  `g_q` (Eq. (3.39), Definition 3.1, Remark 3.2).
* `approxKST`, `approxKST_contDiff`: approximate Kolmogorov superposition `f_N` (Definition 3.1).
* `exists_abscissa_piece`, `abs_div_sub_outerFun_le_left`, `abs_div_sub_outerFun_le_right`,
  `exists_same_row_piece_of_mem_hypercube`: piece-lookup and oscillation lemmas for Section 4.

## Source correspondence

* Eq. (3.38), Definition 3.1 (`Defn:Outer01`, Eq. (3.39),
  Eq. (3.40)): `sampledVal`, `sampleSeq`, `outerFun`, `outerFun_eq_on_piece`,
  `approxKST`.
* Remark 3.2 (`S-g-remakr`): `outerFun_contDiff`, `outerFun_contDiffOn`, `approxKST_contDiff`,
  `approxKST_contDiffOn`.
* Proof of Theorem 4.1 (Eq. (4.5), Eq. (4.8)) and Algorithm 1 Lines 8–13:
  `exists_abscissa_piece`, `abs_div_sub_outerFun_le_left`, `abs_div_sub_outerFun_le_right`,
  `exists_same_row_piece_of_mem_hypercube`.

## Formalization Notes

In Remark 3.2 (`S-g-remakr`), `g_q` is actually globally `C²` on all of `[0, 1]` (not merely
piecewise `C²`), because `S'(0) = S'(1) = S''(0) = S''(1) = 0` makes the first and second
derivatives match and vanish at every interior node `τ_k`; we prove the stronger global
`ContDiff ℝ 2` statement `outerFun_contDiff` and `approxKST_contDiff`. For same-row piece lookup in
`exists_same_row_piece_of_mem_hypercube`, non-boundary row indices `0 ≤ j 0 ≤ N - 2` are required
because at `j 0 = -1` (with `t < a_q^j`) or `j 0 = N - 1` (with `t > a_q^j`) the adjacent piece in
`A_q` bridges consecutive rows `(N - 1, j_{>1})` and `(-1, j'_{>1})`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_04392

open Set
open scoped ContDiff

/-! ### Symmetry and `C²` unit clamping of `shapeS` -/

/-- Reflection symmetry `S(1 - z) = 1 - S(z)` of `shapeS`. -/
theorem shapeS_one_sub (z : ℝ) : shapeS (1 - z) = 1 - shapeS z := by
  have hmul : 2 * Real.pi * (1 - z) = -(2 * Real.pi * z) + (1 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [shapeS_apply, shapeS_apply, hmul, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  ring

/-- Unit-clamped trigonometric transition equal to `0` on `(-∞, 0]`, `shapeS` on `[0, 1]`, and `1`
on `[1, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def clampedShapeS (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if 1 ≤ z then 1 else shapeS z

theorem clampedShapeS_def :
    clampedShapeS = fun z ↦ if z ≤ 0 then 0 else if 1 ≤ z then 1 else shapeS z := by rfl

@[simp]
theorem clampedShapeS_apply (z : ℝ) :
    clampedShapeS z = if z ≤ 0 then 0 else if 1 ≤ z then 1 else shapeS z := by rfl

/-- On `(-∞, 0]`, `clampedShapeS z = 0`. -/
theorem clampedShapeS_of_le_zero {z : ℝ} (hz : z ≤ 0) : clampedShapeS z = 0 := by
  simp only [clampedShapeS_apply, hz, ↓reduceIte]

/-- On `[1, ∞)`, `clampedShapeS z = 1`. -/
theorem clampedShapeS_of_one_le {z : ℝ} (hz : 1 ≤ z) : clampedShapeS z = 1 := by
  have hnot : ¬ z ≤ 0 := by linarith
  simp only [clampedShapeS_apply, hnot, hz, ↓reduceIte]

/-- On `[0, 1]`, `clampedShapeS` agrees with `shapeS`. -/
theorem clampedShapeS_of_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) : clampedShapeS z = shapeS z := by
  rcases hz with ⟨hz0, hz1⟩
  rcases eq_or_lt_of_le hz0 with rfl | hz0_lt
  · simp [clampedShapeS_apply]
  rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
  · have hnot : ¬ (1 : ℝ) ≤ 0 := by norm_num
    simp [clampedShapeS_apply, hnot]
  · have hnot0 : ¬ z ≤ 0 := not_le.mpr hz0_lt
    have hnot1 : ¬ 1 ≤ z := not_le.mpr hz1_lt
    simp only [clampedShapeS_apply, hnot0, hnot1, ↓reduceIte]

/-- Global range `clampedShapeS z ∈ [0, 1]` for all `z : ℝ`. -/
theorem clampedShapeS_mem_Icc (z : ℝ) : clampedShapeS z ∈ Icc 0 1 := by
  by_cases hz0 : z ≤ 0
  · rw [clampedShapeS_of_le_zero hz0]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases hz1 : 1 ≤ z
    · rw [clampedShapeS_of_one_le hz1]; exact ⟨zero_le_one, le_rfl⟩
    · have hmem : z ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
      rw [clampedShapeS_of_mem_Icc hmem]
      exact shapeS_mem_Icc hmem

private noncomputable def clampedShapeSD1 (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if 1 ≤ z then 0 else 1 - Real.cos (2 * Real.pi * z)

private noncomputable def clampedShapeSD2 (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if 1 ≤ z then 0 else 2 * Real.pi * Real.sin (2 * Real.pi * z)

private lemma hasDerivAt_three_regions {F F' fMid fMid' : ℝ → ℝ}
    (h0 : ∀ z ≤ 0, F z = 0) (h0' : ∀ z ≤ 0, F' z = 0)
    (hMid : ∀ z ∈ Icc (0 : ℝ) 1, F z = fMid z) (hMid' : ∀ z ∈ Icc (0 : ℝ) 1, F' z = fMid' z)
    (h1 : ∃ c : ℝ, ∀ z ≥ 1, F z = c) (h1' : ∀ z ≥ 1, F' z = 0)
    (hdMid : ∀ z, HasDerivAt fMid (fMid' z) z) (z : ℝ) :
    HasDerivAt F (F' z) z := by
  rcases h1 with ⟨c, hc⟩
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · rw [h0' z hz_neg.le]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz_neg] with x hx
    exact h0 x hx.le
  · have hleft : HasDerivWithinAt F (F' 0) (Iic 0) 0 := by
      rw [h0' 0 le_rfl]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (h0 0 le_rfl)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact h0 x hx
    have hright : HasDerivWithinAt F (F' 0) (Ici 0) 0 := by
      have hm0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      rw [hMid' 0 hm0]
      refine (hdMid 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hMid 0 hm0)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with x hx1 hx2
      exact hMid x ⟨hx2, le_of_lt hx1⟩
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy z 1 with hz_lt1 | rfl | hz_gt1
    · rw [hMid' z ⟨hz_pos.le, hz_lt1.le⟩]
      refine (hdMid z).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz_pos hz_lt1] with x hx
      exact hMid x ⟨hx.1.le, hx.2.le⟩
    · have hleft : HasDerivWithinAt F (F' 1) (Iic 1) 1 := by
        have hm1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
        rw [hMid' 1 hm1]
        refine (hdMid 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hMid 1 hm1)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with x hx1 hx2
        exact hMid x ⟨le_of_lt hx1, hx2⟩
      have hright : HasDerivWithinAt F (F' 1) (Ici 1) 1 := by
        rw [h1' 1 le_rfl]
        refine (hasDerivAt_const (1 : ℝ) c).hasDerivWithinAt.congr_of_eventuallyEq ?_ (hc 1 le_rfl)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hc x hx
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [h1' z hz_gt1.le]
      refine (hasDerivAt_const z c).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hz_gt1] with x hx
      exact hc x hx.le

private lemma clampedShapeSD1_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    clampedShapeSD1 z = 1 - Real.cos (2 * Real.pi * z) := by
  rcases hz with ⟨hz0, hz1⟩
  rcases eq_or_lt_of_le hz0 with rfl | hz0_lt
  · simp [clampedShapeSD1]
  rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
  · simp [clampedShapeSD1]
  · simp [clampedShapeSD1, not_le.mpr hz0_lt, not_le.mpr hz1_lt]

private lemma clampedShapeSD2_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    clampedShapeSD2 z = 2 * Real.pi * Real.sin (2 * Real.pi * z) := by
  rcases hz with ⟨hz0, hz1⟩
  rcases eq_or_lt_of_le hz0 with rfl | hz0_lt
  · simp [clampedShapeSD2]
  rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
  · simp [clampedShapeSD2]
  · simp [clampedShapeSD2, not_le.mpr hz0_lt, not_le.mpr hz1_lt]

private lemma hasDerivAt_clampedShapeS (z : ℝ) :
    HasDerivAt clampedShapeS (clampedShapeSD1 z) z :=
  hasDerivAt_three_regions
    (fun _ hx ↦ clampedShapeS_of_le_zero hx)
    (fun x hx ↦ by simp only [clampedShapeSD1, hx, ↓reduceIte])
    (fun _ hx ↦ clampedShapeS_of_mem_Icc hx)
    (fun _ hx ↦ clampedShapeSD1_mem_Icc hx)
    ⟨1, fun _ hx ↦ clampedShapeS_of_one_le hx⟩
    (fun x hx ↦ by
      have hnot : ¬ x ≤ 0 := by linarith
      simp only [clampedShapeSD1, hnot, hx, ↓reduceIte])
    hasDerivAt_shapeS z

private lemma hasDerivAt_clampedShapeSD1 (z : ℝ) :
    HasDerivAt clampedShapeSD1 (clampedShapeSD2 z) z :=
  hasDerivAt_three_regions
    (fun x hx ↦ by simp only [clampedShapeSD1, hx, ↓reduceIte])
    (fun x hx ↦ by simp only [clampedShapeSD2, hx, ↓reduceIte])
    (fun x hx ↦ by rw [clampedShapeSD1_mem_Icc hx, ← deriv_shapeS])
    (fun _ hx ↦ clampedShapeSD2_mem_Icc hx)
    ⟨0, fun x hx ↦ by
      have hnot : ¬ x ≤ 0 := by linarith
      simp only [clampedShapeSD1, hnot, hx, ↓reduceIte]⟩
    (fun x hx ↦ by
      have hnot : ¬ x ≤ 0 := by linarith
      simp only [clampedShapeSD2, hnot, hx, ↓reduceIte])
    hasDerivAt_deriv_shapeS z

private lemma continuous_clampedShapeSD2 : Continuous clampedShapeSD2 := by
  let g : ℝ → ℝ := fun z ↦ 2 * Real.pi * Real.sin (2 * Real.pi * z)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmid : ∀ x ∈ Icc (0 : ℝ) 1, clampedShapeSD2 x = g x := fun _ hx ↦ clampedShapeSD2_mem_Icc hx
  have h0 : ∀ x ≤ (0 : ℝ), clampedShapeSD2 x = (fun _ : ℝ ↦ (0 : ℝ)) x := fun x hx ↦ by
    simp only [clampedShapeSD2, hx, ↓reduceIte]
  have h1 : ∀ x ≥ (1 : ℝ), clampedShapeSD2 x = (fun _ : ℝ ↦ (0 : ℝ)) x := fun x hx ↦ by
    have hnot : ¬ x ≤ 0 := by linarith
    simp only [clampedShapeSD2, hnot, hx, ↓reduceIte]
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) z).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz_neg] with x hx
    exact h0 x hx.le
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · refine (continuousAt_const :
        ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0).continuousWithinAt.congr_of_eventuallyEq ?_
        (h0 0 le_rfl)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact h0 x hx
    · have hm0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      refine hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hmid 0 hm0)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with x hx1 hx2
      exact hmid x ⟨hx2, le_of_lt hx1⟩
  · rcases lt_trichotomy z 1 with hz_lt1 | rfl | hz_gt1
    · refine hg.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz_pos hz_lt1] with x hx
      exact hmid x ⟨hx.1.le, hx.2.le⟩
    · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · have hm1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
        refine hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hmid 1 hm1)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with x hx1 hx2
        exact hmid x ⟨le_of_lt hx1, hx2⟩
      · refine (continuousAt_const :
          ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 1).continuousWithinAt.congr_of_eventuallyEq ?_
          (h1 1 le_rfl)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact h1 x hx
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) z).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hz_gt1] with x hx
      exact h1 x hx.le

/-- `clampedShapeS` is globally `C²`-smooth on `ℝ`. -/
theorem clampedShapeS_contDiff : ContDiff ℝ 2 clampedShapeS := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_clampedShapeS z).differentiableAt, by simp, ?_⟩
  have hfn1 : deriv clampedShapeS = clampedShapeSD1 :=
    funext fun z ↦ (hasDerivAt_clampedShapeS z).deriv
  rw [hfn1, contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_clampedShapeSD1 z).differentiableAt, ?_⟩
  have hfn2 : deriv clampedShapeSD1 = clampedShapeSD2 :=
    funext fun z ↦ (hasDerivAt_clampedShapeSD1 z).deriv
  rw [hfn2]
  exact continuous_clampedShapeSD2

/-! ### Sampled data `B_q`, outer functions `g_q`, and `approxKST` (Definition 3.1) -/

/-- Sampled value `b_q^j = f(c_q^j) / N` at the hypercube center `c_q^j` (Eq. (3.38)). -/
@[nolint defsWithUnderscore]
noncomputable def sampledVal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (N q : ℕ)
    (j : Fin d → ℤ) : ℝ :=
  f (hypercubeCenter N q j) / (N : ℝ)

theorem sampledVal_def {d : ℕ} :
    sampledVal (d := d) = fun (f : EuclideanSpace ℝ (Fin d) → ℝ) N q j ↦
      f (hypercubeCenter N q j) / (N : ℝ) := by rfl

@[simp]
theorem sampledVal_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (N q : ℕ)
    (j : Fin d → ℤ) :
    sampledVal f N q j = f (hypercubeCenter N q j) / (N : ℝ) := by rfl

/-- Row-major sampled-value sequence `B_q` on `Fin ((N + 1) ^ d)` (Eq. (3.38)). -/
@[nolint defsWithUnderscore]
noncomputable def sampleSeq (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ)
    (k : Fin ((N + 1) ^ d)) : ℝ :=
  sampledVal f N q (rowMajorTuple d N k)

theorem sampleSeq_def (d N : ℕ) :
    sampleSeq d N = fun f q k ↦ sampledVal f N q (rowMajorTuple d N k) := by rfl

@[simp]
theorem sampleSeq_apply (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ)
    (k : Fin ((N + 1) ^ d)) :
    sampleSeq d N f q k = sampledVal f N q (rowMajorTuple d N k) := by rfl

/-- Outer function `g_q : ℝ → ℝ` constructed by piecewise-`shapeS` interpolation of `(A_q, B_q)`
(Definition 3.1, Eq. (3.39)). -/
@[nolint defsWithUnderscore]
noncomputable def outerFun (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  sampleSeq d N f q ⟨0, pow_pos (Nat.succ_pos N) d⟩ +
    ∑ k : Fin ((N + 1) ^ d - 1),
      (sampleSeq d N f q ⟨k.1 + 1, by omega⟩ - sampleSeq d N f q ⟨k.1, by omega⟩) *
        clampedShapeS
          ((t - abscissaSeq d N ν lam q ⟨k.1, by omega⟩) /
            (abscissaSeq d N ν lam q ⟨k.1 + 1, by omega⟩ -
              abscissaSeq d N ν lam q ⟨k.1, by omega⟩))

theorem outerFun_def (d N : ℕ) :
    outerFun d N = fun ν lam f q t ↦
      sampleSeq d N f q ⟨0, pow_pos (Nat.succ_pos N) d⟩ +
        ∑ k : Fin ((N + 1) ^ d - 1),
          (sampleSeq d N f q ⟨k.1 + 1, by omega⟩ - sampleSeq d N f q ⟨k.1, by omega⟩) *
            clampedShapeS
              ((t - abscissaSeq d N ν lam q ⟨k.1, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k.1 + 1, by omega⟩ -
                  abscissaSeq d N ν lam q ⟨k.1, by omega⟩)) := by rfl

@[simp]
theorem outerFun_apply (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ) (t : ℝ) :
    outerFun d N ν lam f q t =
      sampleSeq d N f q ⟨0, pow_pos (Nat.succ_pos N) d⟩ +
        ∑ k : Fin ((N + 1) ^ d - 1),
          (sampleSeq d N f q ⟨k.1 + 1, by omega⟩ - sampleSeq d N f q ⟨k.1, by omega⟩) *
            clampedShapeS
              ((t - abscissaSeq d N ν lam q ⟨k.1, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k.1 + 1, by omega⟩ -
                  abscissaSeq d N ν lam q ⟨k.1, by omega⟩)) := by rfl

/-- **Remark 3.2 (`S-g-remakr`, global `C²` regularity)**: `outerFun d N ν lam f q` is `C²`-smooth
on `ℝ` (and hence on `[0, 1]`). -/
theorem outerFun_contDiff (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ) :
    ContDiff ℝ 2 (outerFun d N ν lam f q) := by
  have hfn : outerFun d N ν lam f q = fun t ↦
      sampleSeq d N f q ⟨0, pow_pos (Nat.succ_pos N) d⟩ +
        ∑ k : Fin ((N + 1) ^ d - 1),
          (sampleSeq d N f q ⟨k.1 + 1, by omega⟩ - sampleSeq d N f q ⟨k.1, by omega⟩) *
            clampedShapeS
              ((t - abscissaSeq d N ν lam q ⟨k.1, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨k.1 + 1, by omega⟩ -
                  abscissaSeq d N ν lam q ⟨k.1, by omega⟩)) :=
    funext (outerFun_apply d N ν lam f q)
  rw [hfn]
  refine contDiff_const.add (ContDiff.sum fun k _ ↦ contDiff_const.mul ?_)
  exact clampedShapeS_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- Restriction of `outerFun_contDiff` to `[0, 1]` (`Remark 3.2`). -/
theorem outerFun_contDiffOn (d N : ℕ) (ν : ℝ) (lam : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℕ) :
    ContDiffOn ℝ 2 (outerFun d N ν lam f q) (Icc 0 1) :=
  (outerFun_contDiff d N ν lam f q).contDiffOn

/-- Approximate Kolmogorov superposition `f_N(x) = ∑_{q=1}^N g_q(Ψ_q(x; λ*))` (Definition 3.1,
Eq. (3.40)). -/
@[nolint defsWithUnderscore]
noncomputable def approxKST (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N,
    outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
      (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x)

theorem approxKST_def (d N : ℕ) :
    approxKST d N = fun f x ↦
      ∑ q ∈ Finset.Icc 1 N,
        outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
          (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x) := by rfl

@[simp]
theorem approxKST_apply (d N : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    approxKST d N f x =
      ∑ q ∈ Finset.Icc 1 N,
        outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
          (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x) := by rfl

/-- `approxKST d N f` is `C²`-smooth on `EuclideanSpace ℝ (Fin d)` for `2 ≤ N`. -/
theorem approxKST_contDiff {d N : ℕ} (hN : 2 ≤ N) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ 2 (approxKST d N f) := by
  have hfn : approxKST d N f = fun x ↦
      ∑ q ∈ Finset.Icc 1 N,
        (outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q)
          (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x) :=
    funext (approxKST_apply d N f)
  rw [hfn]
  refine ContDiff.sum fun q _ ↦ ?_
  exact (outerFun_contDiff d N _ _ f q).comp (kolmogorovMap_contDiff hN _ q)

/-- `approxKST d N f` is `C²`-smooth on the unit cube `[0, 1]^d` for `2 ≤ N`. -/
theorem approxKST_contDiffOn {d N : ℕ} (hN : 2 ≤ N) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiffOn ℝ 2 (approxKST d N f) (unitCube d) :=
  (approxKST_contDiff hN f).contDiffOn

/-! ### Exact piece evaluation (Eq. (3.39)), uniqueness, and oscillation bounds -/

private lemma telescope_fin_lt {M : ℕ} (s : Fin (M + 1) → ℝ) (m : ℕ) (hm : m ≤ M) :
    s ⟨0, Nat.succ_pos M⟩ +
      (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < m),
        (s ⟨k.1 + 1, by omega⟩ - s ⟨k.1, by omega⟩)) =
      s ⟨m, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < M := by omega
    have hfilt : Finset.univ.filter (fun k : Fin M ↦ k.1 < m + 1) =
        insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun k : Fin M ↦ k.1 < m)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnmem : (⟨m, hm_lt⟩ : Fin M) ∉ Finset.univ.filter (fun k : Fin M ↦ k.1 < m) := by simp
    rw [hfilt, Finset.sum_insert hnmem]
    have hprev := ih (by omega)
    linarith

/-- **Definition 3.1 (Eq. (3.39))**: when `abscissaSeq` is strictly increasing, on every
piece `[τ_k, τ_{k + 1}]` the outer function `outerFun` equals
`s_k + (s_{k + 1} - s_k) * shapeS ((t - τ_k) / (τ_{k + 1} - τ_k))`. -/
theorem outerFun_eq_on_piece {d N q : ℕ} {ν : ℝ} {lam : Fin d → ℝ}
    (hmono : StrictMono (abscissaSeq d N ν lam q))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {k : ℕ} (hk : k + 1 < (N + 1) ^ d) {t : ℝ}
    (ht : t ∈ Icc (abscissaSeq d N ν lam q ⟨k, by omega⟩)
      (abscissaSeq d N ν lam q ⟨k + 1, hk⟩)) :
    outerFun d N ν lam f q t =
      sampleSeq d N f q ⟨k, by omega⟩ +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) *
          shapeS ((t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
            (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩)) := by
  let M : ℕ := (N + 1) ^ d - 1
  have hM : M + 1 = (N + 1) ^ d := by
    have := pow_pos (Nat.succ_pos N) d; omega
  have hkM : k < M := by omega
  let τ : Fin ((N + 1) ^ d) → ℝ := abscissaSeq d N ν lam q
  let s : Fin ((N + 1) ^ d) → ℝ := sampleSeq d N f q
  let g : Fin M → ℝ := fun r ↦
    (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
      clampedShapeS ((t - τ ⟨r.1, by omega⟩) / (τ ⟨r.1 + 1, by omega⟩ - τ ⟨r.1, by omega⟩))
  rw [outerFun_apply]
  change s ⟨0, pow_pos (Nat.succ_pos N) d⟩ + (∑ r : Fin M, g r) = _
  have hsplit : (∑ r : Fin M, g r) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ r.1 < k), g r) + g ⟨k, hkM⟩ +
        (∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ k < r.1), g r) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
      (fun r : Fin M ↦ r.1 < k) g
    have hnot : Finset.univ.filter (fun r : Fin M ↦ ¬ r.1 < k) =
        insert ⟨k, hkM⟩ (Finset.univ.filter (fun r : Fin M ↦ k < r.1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnmem : (⟨k, hkM⟩ : Fin M) ∉ Finset.univ.filter (fun r : Fin M ↦ k < r.1) := by simp
    rw [hnot, Finset.sum_insert hnmem] at h1
    linarith
  have hlow : (∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ r.1 < k), g r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ r.1 < k),
        (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    have hstep_pos : 0 < τ ⟨r.1 + 1, by omega⟩ - τ ⟨r.1, by omega⟩ :=
      sub_pos.mpr (hmono (show (⟨r.1, by omega⟩ : Fin ((N + 1) ^ d)) < ⟨r.1 + 1, by omega⟩ from
        Nat.lt_succ_self r.1))
    have hle_k : τ ⟨r.1 + 1, by omega⟩ ≤ τ ⟨k, by omega⟩ :=
      hmono.monotone (show (⟨r.1 + 1, by omega⟩ : Fin ((N + 1) ^ d)) ≤ ⟨k, by omega⟩ by
        change r.1 + 1 ≤ k; omega)
    have hge1 : 1 ≤ (t - τ ⟨r.1, by omega⟩) / (τ ⟨r.1 + 1, by omega⟩ - τ ⟨r.1, by omega⟩) :=
      (one_le_div hstep_pos).mpr (by linarith [ht.1])
    dsimp [g]
    rw [clampedShapeS_of_one_le hge1, mul_one]
  have hmid : g ⟨k, hkM⟩ =
      (s ⟨k + 1, hk⟩ - s ⟨k, by omega⟩) *
        shapeS ((t - τ ⟨k, by omega⟩) / (τ ⟨k + 1, hk⟩ - τ ⟨k, by omega⟩)) := by
    have hstep_pos : 0 < τ ⟨k + 1, hk⟩ - τ ⟨k, by omega⟩ :=
      sub_pos.mpr (hmono (show (⟨k, by omega⟩ : Fin ((N + 1) ^ d)) < ⟨k + 1, hk⟩ from
        Nat.lt_succ_self k))
    have hmem : (t - τ ⟨k, by omega⟩) / (τ ⟨k + 1, hk⟩ - τ ⟨k, by omega⟩) ∈ Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hstep_pos.le,
        (div_le_one hstep_pos).mpr (sub_le_sub_right ht.2 _)⟩
    dsimp [g]
    rw [clampedShapeS_of_mem_Icc hmem]
  have hhi : (∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ k < r.1), g r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    have hstep_pos : 0 < τ ⟨r.1 + 1, by omega⟩ - τ ⟨r.1, by omega⟩ :=
      sub_pos.mpr (hmono (show (⟨r.1, by omega⟩ : Fin ((N + 1) ^ d)) < ⟨r.1 + 1, by omega⟩ from
        Nat.lt_succ_self r.1))
    have hle_r : τ ⟨k + 1, hk⟩ ≤ τ ⟨r.1, by omega⟩ :=
      hmono.monotone (show (⟨k + 1, hk⟩ : Fin ((N + 1) ^ d)) ≤ ⟨r.1, by omega⟩ by
        change k + 1 ≤ r.1; omega)
    have hle0 : (t - τ ⟨r.1, by omega⟩) / (τ ⟨r.1 + 1, by omega⟩ - τ ⟨r.1, by omega⟩) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hstep_pos.le
    dsimp [g]
    rw [clampedShapeS_of_le_zero hle0, mul_zero]
  have htel := telescope_fin_lt (fun i : Fin (M + 1) ↦ s ⟨i.1, by omega⟩) k (by omega)
  rw [hsplit, hlow, hmid, hhi, add_zero]
  dsimp [s, τ] at htel ⊢
  linarith

/-- Interpolation property `g_q(τ_k) = s_k` at every abscissa `k : Fin ((N + 1) ^ d)`. -/
theorem outerFun_abscissaSeq {d N q : ℕ} {ν : ℝ} {lam : Fin d → ℝ}
    (hmono : StrictMono (abscissaSeq d N ν lam q))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin ((N + 1) ^ d)) :
    outerFun d N ν lam f q (abscissaSeq d N ν lam q k) = sampleSeq d N f q k := by
  by_cases hk : k.1 + 1 < (N + 1) ^ d
  · have hmem : abscissaSeq d N ν lam q k ∈
        Icc (abscissaSeq d N ν lam q ⟨k.1, k.isLt⟩)
          (abscissaSeq d N ν lam q ⟨k.1 + 1, hk⟩) :=
      ⟨le_rfl, (hmono (show k < ⟨k.1 + 1, hk⟩ from Nat.lt_succ_self k.1)).le⟩
    rw [outerFun_eq_on_piece hmono f hk hmem]
    simp
  · by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, pow_pos (Nat.succ_pos N) d⟩ := Fin.ext hk0
      have hlen : (N + 1) ^ d - 1 = 0 := by omega
      subst hk_eq
      rw [outerFun_apply]
      have hempty : (∑ r : Fin ((N + 1) ^ d - 1),
          (sampleSeq d N f q ⟨r.1 + 1, by omega⟩ - sampleSeq d N f q ⟨r.1, by omega⟩) *
            clampedShapeS
              ((abscissaSeq d N ν lam q ⟨0, pow_pos (Nat.succ_pos N) d⟩ -
                abscissaSeq d N ν lam q ⟨r.1, by omega⟩) /
                (abscissaSeq d N ν lam q ⟨r.1 + 1, by omega⟩ -
                  abscissaSeq d N ν lam q ⟨r.1, by omega⟩))) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ absurd r.isLt (by omega)
      rw [hempty, add_zero]
    · have hm : (k.1 - 1) + 1 < (N + 1) ^ d := by omega
      have hk_eq : k = ⟨(k.1 - 1) + 1, hm⟩ := Fin.ext (by dsimp; omega)
      have hlt : (⟨k.1 - 1, by omega⟩ : Fin ((N + 1) ^ d)) < ⟨(k.1 - 1) + 1, hm⟩ :=
        Nat.lt_succ_self (k.1 - 1)
      have hstep_ne : (abscissaSeq d N ν lam q ⟨(k.1 - 1) + 1, hm⟩ -
          abscissaSeq d N ν lam q ⟨k.1 - 1, by omega⟩) ≠ 0 :=
        (sub_pos.mpr (hmono hlt)).ne'
      have hmem : abscissaSeq d N ν lam q ⟨(k.1 - 1) + 1, hm⟩ ∈
          Icc (abscissaSeq d N ν lam q ⟨k.1 - 1, by omega⟩)
            (abscissaSeq d N ν lam q ⟨(k.1 - 1) + 1, hm⟩) :=
        ⟨(hmono hlt).le, le_rfl⟩
      rw [hk_eq, outerFun_eq_on_piece hmono f hm hmem, div_self hstep_ne, shapeS_one]
      ring

/-- Every `t ∈ [0, 1]` lies in at least one piece `[τ_k, τ_{k + 1}]` when `1 ≤ d`, `1 ≤ N`, and
`∑ p, lam p = 1`. -/
theorem exists_abscissa_piece {d N q : ℕ} {ν : ℝ} {lam : Fin d → ℝ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hsum : ∑ p : Fin d, lam p = 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ k : ℕ, ∃ hk : k + 1 < (N + 1) ^ d,
      t ∈ Icc (abscissaSeq d N ν lam q ⟨k, by omega⟩)
        (abscissaSeq d N ν lam q ⟨k + 1, hk⟩) := by
  have hpow2 : 2 ≤ (N + 1) ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ (N + 1) ^ 1 := Nat.pow_le_pow_left (by omega) 1
      _ ≤ (N + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
  have h0 : abscissaSeq d N ν lam q ⟨0, pow_pos (Nat.succ_pos N) d⟩ ≤ t := by
    rw [abscissaSeq_zero]; exact ht.1
  have hind : ∀ m : ℕ, ∀ hm : m < (N + 1) ^ d, 1 ≤ m →
      t ≤ abscissaSeq d N ν lam q ⟨m, hm⟩ →
      ∃ k : ℕ, ∃ hk : k + 1 < (N + 1) ^ d,
        t ∈ Icc (abscissaSeq d N ν lam q ⟨k, by omega⟩)
          (abscissaSeq d N ν lam q ⟨k + 1, hk⟩) := by
    intro m
    induction m with
    | zero => intro _ hm1 _; omega
    | succ m ih =>
      intro hm _ htm
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨0, hm, h0, htm⟩
      · by_cases hle : t ≤ abscissaSeq d N ν lam q ⟨m, by omega⟩
        · exact ih (by omega) (by omega) hle
        · exact ⟨m, hm, le_of_not_ge hle, htm⟩
  refine hind ((N + 1) ^ d - 1) (by omega) (by omega) ?_
  rw [abscissaSeq_last hN, hsum]
  exact ht.2

/-- Uniqueness of `outerFun` on `[0, 1]`: any function agreeing with Eq. (3.39) on every
piece `[τ_k, τ_{k + 1}]` coincides with `outerFun` on `[0, 1]`. -/
theorem outerFun_unique_on_Icc {d N q : ℕ} {ν : ℝ} {lam : Fin d → ℝ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hmono : StrictMono (abscissaSeq d N ν lam q))
    (hsum : ∑ p : Fin d, lam p = 1) (f : EuclideanSpace ℝ (Fin d) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ (k : ℕ) (hk : k + 1 < (N + 1) ^ d) {t : ℝ},
      t ∈ Icc (abscissaSeq d N ν lam q ⟨k, by omega⟩)
        (abscissaSeq d N ν lam q ⟨k + 1, hk⟩) →
      g t = sampleSeq d N f q ⟨k, by omega⟩ +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) *
          shapeS ((t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
            (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩))) :
    EqOn g (outerFun d N ν lam f q) (Icc 0 1) := by
  intro t ht
  rcases exists_abscissa_piece hd hN hsum ht with ⟨k, hk, hmem⟩
  rw [hg k hk hmem, outerFun_eq_on_piece hmono f hk hmem]

/-- Left-endpoint oscillation bound (Eq. (4.5) / Eq. (4.8)): for
`t ∈ [τ_k, τ_{k + 1}]`, `|f(x)/N - g_q(t)| ≤ |f(x) - f(c_q^{j^{(k)}})| / N + |s_{k+1} - s_k|`. -/
theorem abs_div_sub_outerFun_le_left {d N q : ℕ} {ν : ℝ} {lam : Fin d → ℝ}
    (hN : 1 ≤ N) (hmono : StrictMono (abscissaSeq d N ν lam q))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k + 1 < (N + 1) ^ d) {t : ℝ}
    (ht : t ∈ Icc (abscissaSeq d N ν lam q ⟨k, by omega⟩)
      (abscissaSeq d N ν lam q ⟨k + 1, hk⟩)) :
    |f x / (N : ℝ) - outerFun d N ν lam f q t| ≤
      |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))| / (N : ℝ) +
        |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hstep_pos : 0 < abscissaSeq d N ν lam q ⟨k + 1, hk⟩ -
      abscissaSeq d N ν lam q ⟨k, by omega⟩ :=
    sub_pos.mpr (hmono (show (⟨k, by omega⟩ : Fin ((N + 1) ^ d)) < ⟨k + 1, hk⟩ from
      Nat.lt_succ_self k))
  let z : ℝ := (t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
    (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩)
  have hz : shapeS z ∈ Icc 0 1 :=
    shapeS_mem_Icc ⟨div_nonneg (sub_nonneg.mpr ht.1) hstep_pos.le,
      (div_le_one hstep_pos).mpr (sub_le_sub_right ht.2 _)⟩
  rw [outerFun_eq_on_piece hmono f hk ht]
  have hsplit : f x / (N : ℝ) -
      (sampleSeq d N f q ⟨k, by omega⟩ +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * shapeS z) =
      (f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))) / (N : ℝ) -
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * shapeS z := by
    simp only [sampleSeq_apply, sampledVal_apply]
    ring
  rw [hsplit]
  calc |(f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))) / (N : ℝ) -
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * shapeS z|
      ≤ |(f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))) / (N : ℝ)| +
          |(sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * shapeS z| :=
        abs_sub _ _
    _ = |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))| / (N : ℝ) +
          |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| * |shapeS z| := by
        rw [abs_div, abs_of_pos hNpos, abs_mul]
    _ ≤ |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))| / (N : ℝ) +
          |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| * 1 := by
        gcongr
        rw [abs_of_nonneg hz.1]
        exact hz.2
    _ = |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))| / (N : ℝ) +
          |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| := by ring

/-- Right-endpoint oscillation bound: for `t ∈ [τ_k, τ_{k + 1}]`,
`|f(x)/N - g_q(t)| ≤ |f(x) - f(c_q^{j^{(k+1)}})| / N + |s_{k+1} - s_k|`. -/
theorem abs_div_sub_outerFun_le_right {d N q : ℕ} {ν : ℝ} {lam : Fin d → ℝ}
    (hN : 1 ≤ N) (hmono : StrictMono (abscissaSeq d N ν lam q))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k + 1 < (N + 1) ^ d) {t : ℝ}
    (ht : t ∈ Icc (abscissaSeq d N ν lam q ⟨k, by omega⟩)
      (abscissaSeq d N ν lam q ⟨k + 1, hk⟩)) :
    |f x / (N : ℝ) - outerFun d N ν lam f q t| ≤
      |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))| / (N : ℝ) +
        |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hstep_pos : 0 < abscissaSeq d N ν lam q ⟨k + 1, hk⟩ -
      abscissaSeq d N ν lam q ⟨k, by omega⟩ :=
    sub_pos.mpr (hmono (show (⟨k, by omega⟩ : Fin ((N + 1) ^ d)) < ⟨k + 1, hk⟩ from
      Nat.lt_succ_self k))
  let z : ℝ := (t - abscissaSeq d N ν lam q ⟨k, by omega⟩) /
    (abscissaSeq d N ν lam q ⟨k + 1, hk⟩ - abscissaSeq d N ν lam q ⟨k, by omega⟩)
  have hz : shapeS z ∈ Icc 0 1 :=
    shapeS_mem_Icc ⟨div_nonneg (sub_nonneg.mpr ht.1) hstep_pos.le,
      (div_le_one hstep_pos).mpr (sub_le_sub_right ht.2 _)⟩
  rw [outerFun_eq_on_piece hmono f hk ht]
  have hsplit : f x / (N : ℝ) -
      (sampleSeq d N f q ⟨k, by omega⟩ +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * shapeS z) =
      (f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))) / (N : ℝ) +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * (1 - shapeS z) := by
    simp only [sampleSeq_apply, sampledVal_apply]
    ring
  rw [hsplit]
  calc |(f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))) / (N : ℝ) +
        (sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * (1 - shapeS z)|
      ≤ |(f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))) / (N : ℝ)| +
          |(sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩) * (1 - shapeS z)| :=
        abs_add_le _ _
    _ = |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))| / (N : ℝ) +
          |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| * |1 - shapeS z| := by
        rw [abs_div, abs_of_pos hNpos, abs_mul]
    _ ≤ |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))| / (N : ℝ) +
          |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| * 1 := by
        gcongr
        rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
        linarith [hz.1]
    _ = |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩))| / (N : ℝ) +
          |sampleSeq d N f q ⟨k + 1, hk⟩ - sampleSeq d N f q ⟨k, by omega⟩| := by ring

/-- Same-row piece identification for non-boundary-row hypercubes (`0 ≤ j 0 ≤ N - 2`): if
`x ∈ hypercubeSet N q j`, then `t = Ψ_q(x)` falls either in `[τ_{k-1}, τ_k]` (when `t ≤ a_q^j`,
with `j^{(k-1)} = Function.update j 0 (j 0 - 1)`) or in `[τ_k, τ_{k+1}]` (when `a_q^j ≤ t`, with
`j^{(k+1)} = Function.update j 0 (j 0 + 1)`), where `k = rowMajorIndex d N j`. -/
theorem exists_same_row_piece_of_mem_hypercube {d N q : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hN : 2 ≤ N)
    (hν₀ : 0 < ν) (hνh : ν < gridStep N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {lam : Fin d → ℝ} (hsep : IsSepCondition d (gridStep N) ν lam)
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1))
    (hj0_lo : 0 ≤ j ⟨0, by omega⟩) (hj0_hi : j ⟨0, by omega⟩ ≤ (N : ℤ) - 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercubeSet N q j) :
    let k := rowMajorIndex d N j
    (kolmogorovMap N ν lam q x ≤ mappedCenter N ν lam q j ∧
      ∃ hk_pos : 0 < k,
        kolmogorovMap N ν lam q x ∈
          Icc (abscissaSeq d N ν lam q ⟨k - 1, by have := rowMajorIndex_lt hj; omega⟩)
            (abscissaSeq d N ν lam q ⟨k, rowMajorIndex_lt hj⟩) ∧
        rowMajorTuple d N ⟨k - 1, by have := rowMajorIndex_lt hj; omega⟩ =
          Function.update j ⟨0, by omega⟩ (j ⟨0, by omega⟩ - 1)) ∨
    (mappedCenter N ν lam q j ≤ kolmogorovMap N ν lam q x ∧
      ∃ hk_succ : k + 1 < (N + 1) ^ d,
        kolmogorovMap N ν lam q x ∈
          Icc (abscissaSeq d N ν lam q ⟨k, rowMajorIndex_lt hj⟩)
            (abscissaSeq d N ν lam q ⟨k + 1, hk_succ⟩) ∧
        rowMajorTuple d N ⟨k + 1, hk_succ⟩ =
          Function.update j ⟨0, by omega⟩ (j ⟨0, by omega⟩ + 1)) := by
  have hd0 : 0 < d := by omega
  have hlam_nn : ∀ p, 0 ≤ lam p := fun p ↦
    (((isSepCondition_iff d (gridStep N) ν lam).mp hsep).1 p).le
  have ht_corners := kolmogorovMap_mem_Icc_mappedCorners hN hν₀.le hνh.le hlam_nn hx
  have hk_tuple := rowMajorTuple_rowMajorIndex (N := N) hj
  by_cases hle : kolmogorovMap N ν lam q x ≤ mappedCenter N ν lam q j
  · left
    have hj_prev : ∀ p,
        Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ - 1) p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) := fun p ↦ by
      by_cases hp : p = ⟨0, hd0⟩
      · subst hp
        simp only [Function.update_self, mem_Icc]
        omega
      · simp only [Function.update_of_ne hp]
        exact hj p
    have hidx_prev := rowMajorIndex_update_zero_sub_one (N := N) hd0 hj0_lo
    have hk_pos : 0 < rowMajorIndex d N j := by omega
    have hk_sub_eq :
        rowMajorIndex d N (Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ - 1)) =
          rowMajorIndex d N j - 1 := by omega
    have htuple_prev :
        rowMajorTuple d N ⟨rowMajorIndex d N j - 1,
          by have := rowMajorIndex_lt hj; omega⟩ =
          Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ - 1) := by
      have hfin : (⟨rowMajorIndex d N j - 1, by have := rowMajorIndex_lt hj; omega⟩ :
          Fin ((N + 1) ^ d)) =
          ⟨rowMajorIndex d N (Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ - 1)),
            rowMajorIndex_lt hj_prev⟩ :=
        Fin.ext hk_sub_eq.symm
      rw [hfin, rowMajorTuple_rowMajorIndex hj_prev]
    have hsep_step := mappedUpperCorner_lt_mappedLowerCorner_succ (q := q) hN hν₀ hνh hq1 hqN hsep
      (k := rowMajorIndex d N j - 1) (by have := rowMajorIndex_lt hj; omega)
    have hfin_k : (⟨rowMajorIndex d N j - 1 + 1, by have := rowMajorIndex_lt hj; omega⟩ :
        Fin ((N + 1) ^ d)) = ⟨rowMajorIndex d N j, rowMajorIndex_lt hj⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin_k, hk_tuple, htuple_prev] at hsep_step
    have hbr_prev := mappedLowerCorner_le_mappedCenter_le_mappedUpperCorner hN hν₀.le hνh.le
      hq1 hqN hlam_nn hj_prev
    refine ⟨hle, hk_pos, ⟨?_, ?_⟩, htuple_prev⟩
    · rw [abscissaSeq_apply, htuple_prev]
      linarith [hbr_prev.2, ht_corners.1]
    · rw [abscissaSeq_apply, hk_tuple]
      exact hle
  · right
    have hge : mappedCenter N ν lam q j ≤ kolmogorovMap N ν lam q x := le_of_not_ge hle
    have hj_next : ∀ p,
        Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ + 1) p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) := fun p ↦ by
      by_cases hp : p = ⟨0, hd0⟩
      · subst hp
        simp only [Function.update_self, mem_Icc]
        omega
      · simp only [Function.update_of_ne hp]
        exact hj p
    have hidx_next := rowMajorIndex_update_zero_add_one (N := N) (j := j) hd0 (by omega)
    have hk_succ : rowMajorIndex d N j + 1 < (N + 1) ^ d := by
      rw [← hidx_next]
      exact rowMajorIndex_lt hj_next
    have htuple_next :
        rowMajorTuple d N ⟨rowMajorIndex d N j + 1, hk_succ⟩ =
          Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ + 1) := by
      have hfin : (⟨rowMajorIndex d N j + 1, hk_succ⟩ : Fin ((N + 1) ^ d)) =
          ⟨rowMajorIndex d N (Function.update j ⟨0, hd0⟩ (j ⟨0, hd0⟩ + 1)),
            rowMajorIndex_lt hj_next⟩ := Fin.ext hidx_next.symm
      rw [hfin, rowMajorTuple_rowMajorIndex hj_next]
    have hsep_step := mappedUpperCorner_lt_mappedLowerCorner_succ (q := q) hN hν₀ hνh hq1 hqN hsep
      (k := rowMajorIndex d N j) hk_succ
    have hfin_k : (⟨rowMajorIndex d N j, by omega⟩ : Fin ((N + 1) ^ d)) =
        ⟨rowMajorIndex d N j, rowMajorIndex_lt hj⟩ := rfl
    rw [hfin_k, hk_tuple, htuple_next] at hsep_step
    have hbr_next := mappedLowerCorner_le_mappedCenter_le_mappedUpperCorner hN hν₀.le hνh.le
      hq1 hqN hlam_nn hj_next
    refine ⟨hge, hk_succ, ⟨?_, ?_⟩, htuple_next⟩
    · rw [abscissaSeq_apply, hk_tuple]
      exact hge
    · rw [abscissaSeq_apply, htuple_next]
      linarith [hbr_next.1, ht_corners.2]

end Papers.arxiv_2508_04392

end
