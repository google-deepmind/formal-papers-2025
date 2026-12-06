module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Symmetric Toeplitz determinants of some classes of univalent functions",
   arXiv:2509.09385 (v1), https://arxiv.org/abs/2509.09385v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Symmetric Toeplitz Determinants, Class $\mathcal{U}$, and Lemma 1(a) (`arXiv:2509.09385v1`)

Specializations and characterizations on canonical `PaperLib` carriers for Section 1 of
M. Obradović and N. Tuneski (`MN_2025_3_v1.tex`):

- Hankel determinant expansions (`Complex.taylorHankelDet`) and the Section 1 Hankel index witness
  on `Complex.coeffHankelMatrix`.
- Toeplitz bridge (`PaperLib.Matrix.symmToeplitzSubmatrix` = `Matrix.toeplitz`) and specialized
  expansions and triangle bound on `PaperLib.Complex.taylorSymmToeplitzDet`.
- The holomorphic representation $\frac{z}{f(z)} = 1 - a_2 z - z\omega(z)$ from Lemma 1
  (`\label{lem-1}`, `\eqref{star}`) characterizing `PaperLib.Complex.IsAksentievClassU`.

## Main declarations

- `Papers.arxiv_2509_09385.taylorHankelDet_two_two`,
  `Papers.arxiv_2509_09385.taylorHankelDet_two_three`,
  `Papers.arxiv_2509_09385.coeffHankelMatrix_two_two_koebeFun_bottomRight_ne`.
- `Papers.arxiv_2509_09385.symmToeplitzSubmatrix_taylorCoeffZero_eq_toeplitz`,
  `Papers.arxiv_2509_09385.isToeplitz_symmToeplitzSubmatrix_taylorCoeffZero`,
  `Papers.arxiv_2509_09385.taylorSymmToeplitzDet_two_two`,
  `Papers.arxiv_2509_09385.taylorSymmToeplitzDet_two_three`,
  `Papers.arxiv_2509_09385.taylorSymmToeplitzDet_three_one`,
  `Papers.arxiv_2509_09385.taylorSymmToeplitzDet_three_two`,
  `Papers.arxiv_2509_09385.taylorSymmToeplitzDet_three_three`,
  `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_le`.
- `Papers.arxiv_2509_09385.isAksentievClassU_iff_exists_omega`,
  `Papers.arxiv_2509_09385.isAksentievClassU_iff_exists_omega_div`,
  `Papers.arxiv_2509_09385.norm_taylorCoeffZero_two_le_of_isAksentievClassU`.

## Source correspondence

- Section 1 (`H_{q,n}`, `\eqref{e10}`, `T_{q,n}`, `\eqref{e3}`):
  `taylorHankelDet_two_two`, `taylorHankelDet_two_three`,
  `coeffHankelMatrix_two_two_koebeFun_bottomRight_ne`,
  `symmToeplitzSubmatrix_taylorCoeffZero_eq_toeplitz`,
  `isToeplitz_symmToeplitzSubmatrix_taylorCoeffZero`, `taylorSymmToeplitzDet_two_two`,
  `taylorSymmToeplitzDet_two_three`, `taylorSymmToeplitzDet_three_one`,
  `taylorSymmToeplitzDet_three_two`, `taylorSymmToeplitzDet_three_three`,
  `norm_taylorSymmToeplitzDet_three_le`,
  `norm_taylorCoeffZero_two_le_of_isAksentievClassU` (reusing `PaperLib.Complex.IsAksentievClassU`,
  `PaperLib.Complex.IsAksentievClassU.isSchlicht`, `PaperLib.Matrix.symmToeplitzSubmatrix`, and
  `PaperLib.Complex.taylorSymmToeplitzDet`).
- Lemma 1 (`\label{lem-1}`, `\eqref{star}`): `isAksentievClassU_iff_exists_omega`,
  `isAksentievClassU_iff_exists_omega_div`.

## Formalization Notes

In `MN_2025_3_v1.tex` (`arXiv:2509.09385v1`), the displayed
$q \times q$ Hankel determinant in Section 1 prints the bottom-right entry as $a_{n+q-2}$ instead
of $a_{n+2q-2}$ (whereas `\eqref{e10}` uses $H_{2,2}(f) = a_2 a_4 - a_3^2$); witnessed on
`Complex.coeffHankelMatrix` by `coeffHankelMatrix_two_two_koebeFun_bottomRight_ne`.
-/

public section

namespace Papers.arxiv_2509_09385

open Complex Filter Metric Set Topology PaperLib.Complex PaperLib.Matrix

/-! ### Hankel and symmetric Toeplitz determinant expansions on canonical carriers -/

section Determinants

/-- Second-order Hankel determinant `H_{2,2}(f) = a_2 a_4 - a_3^2` via `Complex.taylorHankelDet`.
-/
theorem taylorHankelDet_two_two (f : ℂ → ℂ) :
    taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

/-- Second-order Hankel determinant `H_{2,3}(f) = a_3 a_5 - a_4^2` via `Complex.taylorHankelDet`.
-/
theorem taylorHankelDet_two_three (f : ℂ → ℂ) :
    taylorHankelDet f 2 3 =
      taylorCoeffZero f 3 * taylorCoeffZero f 5 - taylorCoeffZero f 4 ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

/-- Index witness on `Complex.koebeFun` for the Section 1 $H_{q,n}$ display: entry `(1, 1)` of
`coeffHankelMatrix (taylorCoeffZero koebeFun) 2 2` equals `a_4 = 4 ≠ 2 = a_{2 + 2 - 2}`. -/
theorem coeffHankelMatrix_two_two_koebeFun_bottomRight_ne :
    coeffHankelMatrix (taylorCoeffZero koebeFun) 2 2 1 1 ≠
      taylorCoeffZero koebeFun (2 + 2 - 2) := by
  simp only [coeffHankelMatrix_apply, Fin.val_one]
  rw [show 2 + 1 + 1 = 3 + 1 by decide, show 2 + 2 - 2 = 1 + 1 by decide,
    taylorCoeffZero_koebeFun_succ 3, taylorCoeffZero_koebeFun_succ 1]
  norm_num

/-- `PaperLib.Matrix.symmToeplitzSubmatrix (taylorCoeffZero f) q n` coincides with
`Matrix.toeplitz`. -/
theorem symmToeplitzSubmatrix_taylorCoeffZero_eq_toeplitz (q n : ℕ) (f : ℂ → ℂ) :
    PaperLib.Matrix.symmToeplitzSubmatrix (taylorCoeffZero f) q n =
      Matrix.toeplitz q (fun k : ℤ ↦ taylorCoeffZero f (n + k.natAbs)) := by
  ext i j
  rw [PaperLib.Matrix.symmToeplitzSubmatrix_apply, Matrix.toeplitz_apply]

/-- `PaperLib.Matrix.symmToeplitzSubmatrix (taylorCoeffZero f) q n` is Toeplitz
(`Matrix.IsToeplitz`). -/
theorem isToeplitz_symmToeplitzSubmatrix_taylorCoeffZero (q n : ℕ) (f : ℂ → ℂ) :
    (PaperLib.Matrix.symmToeplitzSubmatrix (taylorCoeffZero f) q n).IsToeplitz := by
  rw [symmToeplitzSubmatrix_taylorCoeffZero_eq_toeplitz]
  exact Matrix.isToeplitz_toeplitz q _

/-- Second-order symmetric Toeplitz determinant `T_{2,2}(f) = a_2^2 - a_3^2`. -/
theorem taylorSymmToeplitzDet_two_two (f : ℂ → ℂ) :
    taylorSymmToeplitzDet f 2 2 = taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2 := by
  simpa using taylorSymmToeplitzDet_two f 2

/-- Second-order symmetric Toeplitz determinant `T_{2,3}(f) = a_3^2 - a_4^2`. -/
theorem taylorSymmToeplitzDet_two_three (f : ℂ → ℂ) :
    taylorSymmToeplitzDet f 2 3 = taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 4 ^ 2 := by
  simpa using taylorSymmToeplitzDet_two f 3

/-- Third-order symmetric Toeplitz determinant `T_{3,1}(f) = 1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2`
for `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem taylorSymmToeplitzDet_three_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorSymmToeplitzDet f 3 1 = 1 - 2 * taylorCoeffZero f 2 ^ 2 +
      2 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 - taylorCoeffZero f 3 ^ 2 := by
  rw [PaperLib.Complex.IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one hf]; ring

/-- Third-order symmetric Toeplitz determinant `T_{3,2}(f)`. -/
theorem taylorSymmToeplitzDet_three_two (f : ℂ → ℂ) :
    taylorSymmToeplitzDet f 3 2 = (taylorCoeffZero f 2 - taylorCoeffZero f 4) *
      (taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
        taylorCoeffZero f 2 * taylorCoeffZero f 4) := by
  simpa using taylorSymmToeplitzDet_three f 2

/-- Third-order symmetric Toeplitz determinant `T_{3,3}(f)`. -/
theorem taylorSymmToeplitzDet_three_three (f : ℂ → ℂ) :
    taylorSymmToeplitzDet f 3 3 = (taylorCoeffZero f 3 - taylorCoeffZero f 5) *
      (taylorCoeffZero f 3 ^ 2 - 2 * taylorCoeffZero f 4 ^ 2 +
        taylorCoeffZero f 3 * taylorCoeffZero f 5) := by
  simpa using taylorSymmToeplitzDet_three f 3

/-- Triangle-inequality bound for `PaperLib.Complex.taylorSymmToeplitzDet f 3 n` via `|a_n|`,
`|a_{n+1}|`, `|a_{n+2}|`, and `‖taylorHankelDet f 2 n‖`. -/
theorem norm_taylorSymmToeplitzDet_three_le (n : ℕ) (f : ℂ → ℂ) :
    ‖taylorSymmToeplitzDet f 3 n‖ ≤
      (‖taylorCoeffZero f n‖ + ‖taylorCoeffZero f (n + 2)‖) *
        (‖taylorCoeffZero f n‖ ^ 2 + ‖taylorCoeffZero f (n + 1)‖ ^ 2 +
          ‖taylorHankelDet f 2 n‖) := by
  rw [show taylorSymmToeplitzDet f 3 n = (taylorCoeffZero f n - taylorCoeffZero f (n + 2)) *
      ((taylorCoeffZero f n ^ 2 - taylorCoeffZero f (n + 1) ^ 2) + taylorHankelDet f 2 n) by
    rw [taylorSymmToeplitzDet_three, taylorHankelDet_def, coeffHankelDet_two]; ring, norm_mul]
  refine mul_le_mul (norm_sub_le _ _) ?_ (norm_nonneg _) (by positivity)
  calc ‖(taylorCoeffZero f n ^ 2 - taylorCoeffZero f (n + 1) ^ 2) + taylorHankelDet f 2 n‖
      ≤ ‖taylorCoeffZero f n ^ 2 - taylorCoeffZero f (n + 1) ^ 2‖ +
          ‖taylorHankelDet f 2 n‖ := norm_add_le _ _
    _ ≤ ‖taylorCoeffZero f n‖ ^ 2 + ‖taylorCoeffZero f (n + 1)‖ ^ 2 +
          ‖taylorHankelDet f 2 n‖ := by
        have hsub := norm_sub_le (taylorCoeffZero f n ^ 2) (taylorCoeffZero f (n + 1) ^ 2)
        rw [norm_pow, norm_pow] at hsub; linarith

end Determinants

/-! ### Holomorphic Lemma 1 characterization of `PaperLib.Complex.IsAksentievClassU` -/

section ClassU

/-- Second iterated derivative at `0` in terms of `deriv (dslope g 0) 0` when `g 0 = 0`. -/
theorem iteratedDeriv_two_eq_two_mul_deriv_dslope {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0) :
    iteratedDeriv 2 g 0 = 2 * deriv (dslope g 0) 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hds := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hg
  have hd_ev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ dslope g 0 z + z * deriv (dslope g 0) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hmul := (hasDerivAt_id' z).fun_mul
      (hds.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [show (fun w ↦ w * dslope g 0 w) = g from funext fun w ↦ by
      have hs := sub_smul_dslope g 0 w; rwa [sub_zero, smul_eq_mul, hg0, sub_zero] at hs] at hmul
    simpa [one_mul] using hmul.deriv
  have h0_ds := (hds.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have h0_ds' := ((hds.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_ev.deriv_eq,
    (h0_ds.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul h0_ds')).deriv]; ring

/-- For `f ∈ Complex.IsNormalizedAnalytic`, `deriv (dslope f 0) 0 = taylorCoeffZero f 2`. -/
theorem deriv_dslope_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (dslope f 0) 0 = taylorCoeffZero f 2 := by
  rw [taylorCoeffZero_def,
    iteratedDeriv_two_eq_two_mul_deriv_dslope hf.differentiableOn hf.map_zero]
  norm_num

private lemma inv_eq_of_dslope_inv_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {w : ℂ} (hw0 : w ≠ 0) (hfw : f w ≠ 0)
    (hds : (dslope f 0 w)⁻¹ = 1 - taylorCoeffZero f 2 * w - w * ω w) :
    (f w)⁻¹ = w⁻¹ - taylorCoeffZero f 2 - ω w := by
  rw [hf.dslope_eq_div hw0, inv_div] at hds
  rw [show (f w)⁻¹ = w⁻¹ * (w / f w) by field_simp [hw0, hfw], hds]; field_simp [hw0]

/-- If `(dslope f 0 z)⁻¹ = 1 - a_2 z - z ω(z)` on `Metric.ball 0 1`, then `dslope f 0 z ≠ 0` and
`dslope f 0 z * (1 - a_2 z - z ω(z)) = 1` on `Metric.ball 0 1`. -/
theorem eq_ne_zero_and_mul_eq_one_of_dslope_inv {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z ≠ 0 ∧ dslope f 0 z * (1 - taylorCoeffZero f 2 * z - z * ω z) = 1 := by
  have hds := hf.differentiableOn_dslope
  have hq_cont : ContinuousOn (fun z : ℂ ↦ 1 - taylorCoeffZero f 2 * z - z * ω z)
      (Metric.ball 0 1) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_id.mul hω_diff.continuousOn))
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z₀ hz₀ h0 ↦ by
    have hnot : ¬ ∃ᶠ z in 𝓝[≠] z₀, dslope f 0 z = 0 := fun hfreq ↦ by
      have hzero := (hds.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hfreq (mem_ball_self one_pos)
      rw [hf.dslope_zero] at hzero; exact one_ne_zero hzero
    have hev : ∀ᶠ z in 𝓝[≠] z₀, dslope f 0 z * (1 - taylorCoeffZero f 2 * z - z * ω z) = 1 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz₀),
        Filter.not_frequently.mp hnot] with z hz hzne
      rw [← hrep z hz, mul_inv_cancel₀ hzne]
    have ht_lhs := (((hds.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)).mul
      (hq_cont.continuousAt (isOpen_ball.mem_nhds hz₀))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z₀}ᶜ)))
    have hlim := tendsto_nhds_unique ht_lhs (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    dsimp only [Pi.mul_apply] at hlim; rw [h0, zero_mul] at hlim; exact zero_ne_one hlim
  exact fun z hz ↦ ⟨hne z hz, by rw [← hrep z hz, mul_inv_cancel₀ (hne z hz)]⟩

private lemma deriv_div_dslope_sq_sub_one_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    deriv f z / (dslope f 0 z) ^ 2 - 1 = z ^ 2 * deriv ω z := by
  have hfz_ne : f z ≠ 0 := by rw [hf.eq_mul_dslope z]; exact mul_ne_zero hz0 (hne z hz)
  have hev : (fun w ↦ (f w)⁻¹) =ᶠ[𝓝 z] fun w ↦ w⁻¹ - taylorCoeffZero f 2 - ω w := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩] with w ⟨hw, hw0⟩
    exact inv_eq_of_dslope_inv_eq hf hw0
      (by rw [hf.eq_mul_dslope w]; exact mul_ne_zero hw0 (hne w hw)) (hrep w hw)
  have hf_at := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hω_at := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hR : HasDerivAt (fun w ↦ w⁻¹ - taylorCoeffZero f 2 - ω w) (-(z ^ 2)⁻¹ - deriv ω z) z :=
    (((hasDerivAt_inv hz0).sub_const (taylorCoeffZero f 2)).sub hω_at).congr_deriv (by ring)
  have heq := (hf_at.inv hfz_ne).deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
  rw [hf.dslope_eq_div hz0]
  have hmul := congrArg (fun x ↦ -(z ^ 2) * x) heq
  field_simp [hz0, hfz_ne] at hmul ⊢; linear_combination hmul

/-- Characterization of `PaperLib.Complex.IsAksentievClassU` via a holomorphic map `ω` on
`Metric.ball 0 1` with `ω 0 = 0`, `‖ω z‖ < 1`, `‖deriv ω z‖ ≤ 1`, and
`(dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z`. -/
theorem isAksentievClassU_iff_exists_omega {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsAksentievClassU f ↔
      ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z := by
  constructor
  · intro hfU
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hds := hf.differentiableOn_dslope
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ hfU.dslope_ne_zero hz
    let q : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hds.inv hne
    have hq_deriv0 : deriv q 0 = -taylorCoeffZero f 2 := by
      have hq_at := (hds.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.inv (hne 0 h0)
      rw [show q = (dslope f 0)⁻¹ from rfl, hq_at.deriv, hf.dslope_zero,
        deriv_dslope_zero_of_isNormalizedAnalytic hf]; ring
    let G : ℂ → ℂ := fun w ↦ 1 - taylorCoeffZero f 2 * w - q w
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
      ((differentiableOn_const 1).sub ((differentiableOn_const _).fun_mul differentiableOn_id)).sub
        hq_diff
    have hG0 : G 0 = 0 := by dsimp [G, q]; rw [hf.dslope_zero]; norm_num
    have hG_deriv0 : deriv G 0 = 0 := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - taylorCoeffZero f 2 * w) (-taylorCoeffZero f 2) 0 :=
        (((hasDerivAt_id (0 : ℂ)).const_mul (taylorCoeffZero f 2)).const_sub 1).congr_deriv
          (by ring)
      have hG_at := hd1.sub (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
      rw [show G = (fun w ↦ 1 - taylorCoeffZero f 2 * w) - q from rfl, hG_at.deriv, hq_deriv0]; ring
    let ω : ℂ → ℂ := dslope G 0
    have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hG_diff
    have hω0 : ω 0 = 0 := by simp [ω, dslope_same, hG_deriv0]
    have hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - z * ω z := fun z _ ↦ by
      have hsub := sub_smul_dslope G 0 z
      rw [sub_zero, smul_eq_mul, hG0, sub_zero] at hsub; linear_combination hsub
    have hω_deriv_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1 := fun z hz ↦ by
      have hbound : ∀ r ∈ Ioo ‖z‖ 1, ‖deriv ω z‖ ≤ 1 / r ^ 2 := fun r hr ↦ by
        have hr_pos : 0 < r := (norm_nonneg z).trans_lt hr.1
        refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
          (((hω_diff.deriv isOpen_ball).mono (closedBall_subset_ball hr.2)).diffContOnCl_ball
            subset_rfl) (fun w hw ↦ ?_) (subset_closure (mem_ball_zero_iff.mpr hr.1))
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
        have hwb : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hwn.symm ▸ hr.2)
        have hlt := hfU.norm_deriv_div_dslope_sq_sub_one_lt hwb
        rw [deriv_div_dslope_sq_sub_one_eq hf hω_diff hrep hne hwb
          (norm_pos_iff.mp (hwn.symm ▸ hr_pos)), norm_mul, norm_pow, hwn] at hlt
        exact (le_div_iff₀' (sq_pos_of_pos hr_pos)).mpr hlt.le
      have hlim : Tendsto (fun r : ℝ ↦ 1 / r ^ 2) (𝓝[<] 1) (𝓝 (1 / (1 : ℝ) ^ 2)) :=
        ((continuousAt_const.div ((continuous_pow 2).continuousAt) (by norm_num)).tendsto.mono_left
          nhdsWithin_le_nhds)
      simpa using ge_of_tendsto hlim (by
        filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r hr using hbound r hr)
    have hω_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1 := fun z hz ↦ by
      have hle := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ hω_diff.differentiableAt (isOpen_ball.mem_nhds hw)) hω_deriv_le h0 hz
      rw [hω0, sub_zero, sub_zero, one_mul] at hle; exact hle.trans_lt (mem_ball_zero_iff.mp hz)
    exact ⟨ω, hω_diff, hω0, hω_norm, hω_deriv_le, hrep⟩
  · rintro ⟨ω, hω_diff, _, _, hω_deriv_le, hrep⟩
    have hne := fun z hz ↦ (eq_ne_zero_and_mul_eq_one_of_dslope_inv hf hω_diff hrep z hz).1
    refine isAksentievClassU_iff.mpr ⟨hf, hne, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; rw [hf.dslope_zero, hf.deriv_zero]; norm_num
    · rw [deriv_div_dslope_sq_sub_one_eq hf hω_diff hrep hne hz hz0, norm_mul, norm_pow]
      have hsq : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
      exact (mul_le_of_le_one_right (sq_nonneg ‖z‖) (hω_deriv_le z hz)).trans_lt hsq

/-- Punctured-disc form of Lemma 1 `\eqref{star}` for `PaperLib.Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_iff_exists_omega_div {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsAksentievClassU f ↔
      ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          z / f z = 1 - taylorCoeffZero f 2 * z - z * ω z := by
  rw [isAksentievClassU_iff_exists_omega hf]
  constructor
  · rintro ⟨ω, hω_diff, hω0, hω_norm, hω_deriv, hrep⟩
    refine ⟨ω, hω_diff, hω0, hω_norm, hω_deriv, fun z hz hz0 ↦ ?_⟩
    have hds := hrep z hz; rwa [hf.dslope_eq_div hz0, inv_div] at hds
  · rintro ⟨ω, hω_diff, hω0, hω_norm, hω_deriv, hrep⟩
    have hf_an := hf.differentiableOn.analyticOnNhd isOpen_ball
    have hq_cont : ContinuousOn (fun z : ℂ ↦ 1 - taylorCoeffZero f 2 * z - z * ω z)
        (Metric.ball 0 1) :=
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
        (continuousOn_id.mul hω_diff.continuousOn))
    refine ⟨ω, hω_diff, hω0, hω_norm, hω_deriv, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; rw [hf.dslope_zero]; simp
    · have hfz : f z ≠ 0 := fun h0 ↦ by
        have hnot : ¬ ∃ᶠ w in 𝓝[≠] z, f w = 0 := fun hfreq ↦ by
          have hzero := hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected hz hfreq
          have hev_zero : f =ᶠ[𝓝 (0 : ℂ)] 0 :=
            hzero.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
          exact one_ne_zero (hf.deriv_zero.symm.trans (hev_zero.deriv_eq.trans (deriv_const 0 0)))
        have hev : ∀ᶠ w in 𝓝[≠] z, f w * (1 - taylorCoeffZero f 2 * w - w * ω w) = w := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0), Filter.not_frequently.mp hnot]
            with w hw hw0 hfw
          rw [← hrep w hw hw0, mul_div_cancel₀ _ hfw]
        have ht_lhs := (((hf.differentiableOn.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hz)).mul (hq_cont.continuousAt
          (isOpen_ball.mem_nhds hz))).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
        have hlim := tendsto_nhds_unique ht_lhs ((continuousAt_id.tendsto.mono_left
          nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))
        dsimp only [Pi.mul_apply] at hlim; rw [h0, zero_mul] at hlim; exact hz0 hlim.symm
      rw [hf.dslope_eq_div hz0, inv_div]; exact hrep z hz hz0

/-- Bieberbach second-coefficient bound for `PaperLib.Complex.IsAksentievClassU`:
`‖taylorCoeffZero f 2‖ ≤ 2`. -/
theorem norm_taylorCoeffZero_two_le_of_isAksentievClassU {f : ℂ → ℂ} (hf : IsAksentievClassU f) :
    ‖taylorCoeffZero f 2‖ ≤ 2 := by
  simpa [taylorCoeffZero_def, Nat.factorial] using
    norm_iteratedDeriv_two_zero_div_two_le_two hf.isSchlicht

end ClassU

end Papers.arxiv_2509_09385
