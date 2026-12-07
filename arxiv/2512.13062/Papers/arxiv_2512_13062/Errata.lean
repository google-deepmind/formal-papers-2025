module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Rehana Naz, "Conservation
   laws of nonlinear PDEs arising in elasticity and acoustics in Cartesian, cylindrical, and
   spherical geometries", arXiv:2512.13062, https://arxiv.org/abs/2512.13062v2, DOI:
   https://doi.org/10.46298/ocnmp.17124. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13062.CylindricalModels
public import Papers.arxiv_2512_13062.ScalingHomogeneity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Formal Counterexamples and Repairs for Verified Source Discrepancies

Formalizes compiling counterexamples under all standing assumptions and exact sharp repairs for
the four mathematical typos/errata verified in Section 3 of Hereman and Naz
(`arXiv:2512.13062`, `Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`):

1. **Line 637 (Subsection 3.1)**: prose immediately before `(\ref{kam-(2.18)-(2.17)-weightssimple})`
   prints `W(D_r) = 1, W(D_t) = n` instead of `W(σ) = 1, W(u) = n`.
2. **Lines 692 and 698 (Table 1, `\ref{kam-(2.18)-(2.17)-conslaw3-table-Tr-n1}`)**: Row 1 prints
   rank `1` for coefficient `1` (true rank `0`), and Row 3 prints rank `1` for quadratic terms
   `σ^2, σ u, u^2` (true rank `2`).
3. **Lines 801 and 804 (`\ref{euleru-on-P}`)**: `ℰ_u P` prints `c_1 / r` instead of `c_2 / r`,
   and `4 δ c_8 σ u_{tt}` instead of `4 δ r c_8 σ u_{tt}`.
4. **Line 942 (`\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n}`)**: prints an extra factor of `2` in
   `2 (n + 1) δ^2 (u_t^2 - 2 u u_{tt})`, failing `D_r T^r + D_t T^t = 0` on a genuine polynomial
   Kambapalli solution.

## Main declarations

* `Papers.arxiv_2512_13062.erratum_scaling_weights_line637`
* `Papers.arxiv_2512_13062.erratum_table1_ranks_lines692_698`
* `Papers.arxiv_2512_13062.erratum_euleru_lines801_804`
* `Papers.arxiv_2512_13062.paper942Tt`
* `Papers.arxiv_2512_13062.erratum_conslaw3_Tt_line942_general_defect`
* `Papers.arxiv_2512_13062.erratum_conslaw3_Tt_line942_counterexample`

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Section 3,
  lines 637, 692, 698, 801, 804, and 942.

## Formalization Notes

Every theorem in this module documents and formalizes a verified mathematical discrepancy in
`arXiv:2512.13062` together with its sharp repair.
-/

namespace Papers.arxiv_2512_13062

public section

/-! ### Erratum 1: Line 637 scaling weight selection before `(2.18)-(2.17)` weights -/

/-- Under `IsRankUniformKambapalliWeights` with `n = 2`, the line-637 prose assignment
`W(D_r) = 1, W(D_t) = n` forces `W(σ) = -1/2 < 0` (violating `W(σ) > 0` and failing to
produce `(\ref{kam-(2.18)-(2.17)-weightssimple})`), whereas the sharp choice `W(σ) = 1, W(u) = n`
yields `W(D_r) = n + 1, W(D_t) = 1, W(β) = 2` for every `n : ℕ`. -/
theorem erratum_scaling_weights_line637 :
    (∀ wSigma wU wBeta : ℝ,
      IsRankUniformKambapalliWeights 2 1 2 wSigma wU wBeta →
        wSigma = -(1 / 2) ∧ ¬(0 < wSigma)) ∧
    (∀ (n : ℕ) (wDr wDt wBeta : ℝ),
      IsRankUniformKambapalliWeights n wDr wDt 1 (n : ℝ) wBeta →
        wDr = (n : ℝ) + 1 ∧ wDt = 1 ∧ wBeta = 2) := by
  constructor
  · intro wSigma wU wBeta h
    rw [rankUniformKambapalliWeights_iff_general] at h
    rcases h with ⟨hDr, hDt, _⟩
    norm_num at hDr hDt
    have hw : wSigma = -(1 / 2) := by linarith
    exact ⟨hw, by linarith⟩
  · intro n wDr wDt wBeta h
    rw [rankUniformKambapalliWeights_iff_general] at h
    rcases h with ⟨hDr, hDt, hBeta⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Erratum 2: Lines 692 and 698 Table 1 monomial ranks (`n = 1`) -/

/-- In Table 1 (`n = 1`, `W(r) = -2`, `W(t) = -1`, `W(σ) = 1`, `W(u) = 1`):
(1) Row 1 (`line 692`) assigns rank `1` to coefficient `1 = r^0 t^0`, whose true rank is `0`;
(2) Row 3 (`line 698`) assigns rank `1` to quadratic differential terms `σ^2, σ u, u^2`, whose
true rank is `2` so that the product with `t` (rank `-1`) has rank `-1 + 2 = 1`. -/
theorem erratum_table1_ranks_lines692_698 :
    let Wr : ℤ := -2
    let Wt : ℤ := -1
    let Wsigma : ℤ := 1
    let Wu : ℤ := 1
    (0 * Wr + 0 * Wt = (0 : ℤ) ∧ (0 : ℤ) ≠ 1) ∧
      ((2 * Wsigma = (2 : ℤ) ∧ Wsigma + Wu = (2 : ℤ) ∧ 2 * Wu = (2 : ℤ)) ∧
        (2 : ℤ) ≠ 1 ∧ Wt + 2 * Wsigma = (1 : ℤ) ∧ Wt + (1 : ℤ) ≠ 1) := by
  dsimp only
  norm_num

/-! ### Erratum 3: Lines 801 and 804 `ℰ_u P` coefficients in `(\ref{euleru-on-P})` -/

/-- In `(\ref{euleru-on-P})`, line 801 prints `c_1 / r` instead of `c_2 / r`, and line 804 prints
`4 δ c_8 σ u_{tt}` instead of `4 δ r c_8 σ u_{tt}`:
(1) Choosing `c_1 = 1` (`c 0 = 1`) and all other `c_i = 0` at `r = 2` gives `ℰ_u P = 0 ≠ c_1 / r`,
whereas `c_2 = 1` (`c 1 = 1`) gives `ℰ_u P = 1 / 2 = c_2 / r`;
(2) Choosing `c_8 = 1` (`c 7 = 1`) and all other `c_i = 0` at `(r, δ, σ, u_{tt}) = (2, 1, 1, 1)`
with remaining jet coordinates zero gives `ℰ_u P = 4 * 1 * 2 * 1 * 1 * 1 - 2 = 6 ≠ 4 * 1 * 1 - 2`,
establishing the missing `r` factor in `4 δ r c_8 σ u_{tt}`. -/
theorem erratum_euleru_lines801_804 :
    let cOnly1 : Fin 12 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let cOnly2 : Fin 12 → ℝ := fun i ↦ if i = 1 then 1 else 0
    let cOnly8 : Fin 12 → ℝ := fun i ↦ if i = 7 then 1 else 0
    eulerUN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
        candidateDrTrOnSystemN1 cOnly1 1 1 r' t' s w s_t w_tt w_ttt)
      2 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 ∧
    (0 : ℝ) ≠ cOnly1 0 / 2 ∧
    eulerUN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
        candidateDrTrOnSystemN1 cOnly2 1 1 r' t' s w s_t w_tt w_ttt)
      2 0 0 0 0 0 0 0 0 0 0 0 0 0 = cOnly2 1 / 2 ∧
    cOnly2 1 / 2 ≠ 0 ∧
    eulerUN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
        candidateDrTrOnSystemN1 cOnly8 1 1 r' t' s w s_t w_tt w_ttt)
      2 0 1 0 0 0 0 0 0 1 0 0 0 0 = -2 * 1 ^ 2 + 4 * 1 * 2 * 1 * 1 * 1 ∧
    (-2 * 1 ^ 2 + 4 * 1 * 2 * 1 * 1 * 1 : ℝ) ≠ -2 * 1 ^ 2 + 4 * 1 * 1 * 1 * 1 := by
  dsimp only
  rw [eulerUN1_candidateDrTrOnSystemN1 _ (by norm_num) one_ne_zero,
    eulerUN1_candidateDrTrOnSystemN1 _ (by norm_num) one_ne_zero,
    eulerUN1_candidateDrTrOnSystemN1 _ (by norm_num) one_ne_zero]
  norm_num

/-! ### Erratum 4: Line 942 extra factor of `2` in `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})` -/

/-- Literal flux expression printed at line 942 in `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})`,
containing the spurious factor of `2` before `(n + 1) δ^2 (u_t^2 - 2 u u_{tt})`. -/
@[expose] noncomputable def paper942Tt (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  -(r / (2 * ((n : ℝ) + 1) * δ)) *
    ((β + σ r t ^ 2) ^ (n + 1) -
      2 * ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t ^ 2 - 2 * u r t * derivTT u r t))

theorem paper942Tt_apply (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    paper942Tt n δ β σ u r t =
      -(r / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r t ^ 2) ^ (n + 1) -
          2 * ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t ^ 2 - 2 * u r t * derivTT u r t)) :=
  rfl

/-- Exact general-`n` conservation-law defect of the literal line-942 flux `paper942Tt` on any
`C^3` solution `(σ, u)` of the Kambapalli system (`r ≠ 0`, `δ ≠ 0`):
`D_r (conslaw3Tr u σ) + D_t (paper942Tt n δ β σ u) = -r δ u u_{ttt}`. -/
theorem erratum_conslaw3_Tt_line942_general_defect (n : ℕ) {δ β r t : ℝ} {σ u : ℝ → ℝ → ℝ}
    (hr : r ≠ 0) (hδ : δ ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (heq1 : ∀ t', IsKambapalliEquation1 δ σ u r t')
    (heq2 : IsKambapalliEquation2 n δ β σ u r t) :
    derivR (conslaw3Tr u σ) r t + derivT (paper942Tt n δ β σ u) r t =
      -(r * δ) * u r t * derivTTT u r t := by
  have hdu : DifferentiableAt ℝ (fun t' ↦ u r t') t :=
    hu.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 3) r t
  have hu1 := hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hdut : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t :=
    hu1.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 2) r t
  have hu2 := hu1.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hdutt : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    hu2.differentiableAt_t le_rfl r t
  have hσ1 := hσ.of_le (by decide : (1 : ℕ∞) ≤ 3)
  have hcl := conslaw3_isConservationLawRT hr hδ hσ hu heq1 heq2
  rw [isConservationLawRT_iff] at hcl
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hdiff_eq : (fun t' ↦ paper942Tt n δ β σ u r t') =
      fun t' ↦ conslaw3Tt n δ β σ u r t' +
        (r * δ / 2) * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t') := by
    ext t'
    rw [paper942Tt_apply, conslaw3Tt_apply]
    field_simp [hδ, hn1]; ring
  have hd_true : DifferentiableAt ℝ (fun t' ↦ conslaw3Tt n δ β σ u r t') t := by
    have hdσ : DifferentiableAt ℝ (fun t' ↦ σ r t') t := hσ1.differentiableAt_t le_rfl r t
    have h1 := ((hdσ.hasDerivAt.pow 2).const_add β).pow (n + 1)
    have h2 := (hdut.hasDerivAt.pow 2).sub ((hdu.hasDerivAt.const_mul 2).mul hdutt.hasDerivAt)
    rw [show (fun t' ↦ conslaw3Tt n δ β σ u r t') = fun t' ↦
      -(r / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r t' ^ 2) ^ (n + 1) -
          ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t')) from
      funext fun t' ↦ conslaw3Tt_apply n δ β σ u r t']
    exact ((h1.sub (h2.const_mul (((n : ℝ) + 1) * δ ^ 2))).const_mul _).differentiableAt
  have hd_shift : HasDerivAt
      (fun t' ↦ (r * δ / 2) * (derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t'))
      ((r * δ / 2) * ((2 : ℕ) * derivT u r t ^ (2 - 1) * derivTT u r t -
        (2 * derivT u r t * derivTT u r t + 2 * u r t * derivTTT u r t))) t :=
    ((hdut.hasDerivAt.pow 2).sub ((hdu.hasDerivAt.const_mul 2).mul hdutt.hasDerivAt)).const_mul _
  have hdT : derivT (paper942Tt n δ β σ u) r t =
      derivT (conslaw3Tt n δ β σ u) r t - (r * δ) * u r t * derivTTT u r t := by
    rw [derivT_def, hdiff_eq, deriv_fun_add hd_true hd_shift.differentiableAt, hd_shift.deriv,
      ← derivT_def]
    ring
  rw [hdT]
  linarith

/-- Explicit compiling polynomial counterexample to `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})`
(line 942): `σ(r, t) = (3 / 2) r^2 t` and `u(r, t) = r t^3 + (3 / 4) r^3 t` form a smooth
solution of `IsKambapalliSolNat 1 1 0 σ u r t` for all `r ≠ 0`, satisfying the sharp
conservation law `conslaw3_isConservationLawRT` (`= 0`) while violating the literal line-942
formula at `(r, t) = (1, 1)` with divergence `-21 / 2 ≠ 0`. -/
theorem erratum_conslaw3_Tt_line942_counterexample :
    ∃ (σ u : ℝ → ℝ → ℝ),
      IsSmoothRT 3 σ ∧ IsSmoothRT 3 u ∧
      (∀ r t, r ≠ 0 → IsKambapalliSolNat 1 1 0 σ u r t) ∧
      IsConservationLawRT (conslaw3Tr u σ) (conslaw3Tt 0 1 1 σ u) 1 1 ∧
      derivR (conslaw3Tr u σ) 1 1 + derivT (paper942Tt 0 1 1 σ u) 1 1 = -(21 / 2) ∧
      ¬IsConservationLawRT (conslaw3Tr u σ) (paper942Tt 0 1 1 σ u) 1 1 := by
  let σ : ℝ → ℝ → ℝ := fun r t ↦ (3 / 2) * r ^ 2 * t
  let u : ℝ → ℝ → ℝ := fun r t ↦ r * t ^ 3 + (3 / 4) * r ^ 3 * t
  have hσ_sm : IsSmoothRT 3 σ := by
    rw [isSmoothRT_iff]
    exact (contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_snd
  have hu_sm : IsSmoothRT 3 u := by
    rw [isSmoothRT_iff]
    exact (contDiff_fst.mul (contDiff_snd.pow 3)).add
      ((contDiff_const.mul (contDiff_fst.pow 3)).mul contDiff_snd)
  have hσr : ∀ r t, derivR σ r t = 3 * r * t := fun r t ↦ by
    have hd := ((hasDerivAt_pow 2 r).const_mul (3 / 2 : ℝ)).mul_const t
    rw [derivR_def]
    change deriv (fun r' : ℝ ↦ (3 / 2) * r' ^ 2 * t) r = _
    rw [hd.deriv]; ring
  have hut : ∀ r t, derivT u r t = 3 * r * t ^ 2 + (3 / 4) * r ^ 3 := fun r t ↦ by
    have hd := ((hasDerivAt_pow 3 t).const_mul r).fun_add
      ((hasDerivAt_id' t).const_mul ((3 / 4) * r ^ 3))
    rw [derivT_def]
    change deriv (fun t' : ℝ ↦ r * t' ^ 3 + (3 / 4) * r ^ 3 * t') t = _
    rw [hd.deriv]; ring
  have hutt : ∀ r t, derivTT u r t = 6 * r * t := fun r t ↦ by
    have hfun : (fun t' ↦ derivT u r t') = fun t' ↦ 3 * r * t' ^ 2 + (3 / 4) * r ^ 3 :=
      funext (hut r)
    have hd := ((hasDerivAt_pow 2 t).const_mul (3 * r)).add_const ((3 / 4) * r ^ 3)
    rw [derivTT_def, derivT_def, hfun, hd.deriv]; ring
  have huttt : ∀ r t, derivTTT u r t = 6 * r := fun r t ↦ by
    have hfun : (fun t' ↦ derivTT u r t') = fun t' ↦ 6 * r * t' := funext (hutt r)
    have hd := (hasDerivAt_id' t).const_mul (6 * r)
    rw [derivTTT_def, derivT_def, hfun, hd.deriv]; ring
  have hur : ∀ r t, derivR u r t = t ^ 3 + (9 / 4) * r ^ 2 * t := fun r t ↦ by
    have hd := ((hasDerivAt_id' r).mul_const (t ^ 3)).fun_add
      (((hasDerivAt_pow 3 r).const_mul (3 / 4 : ℝ)).mul_const t)
    rw [derivR_def]
    change deriv (fun r' : ℝ ↦ r' * t ^ 3 + (3 / 4) * r' ^ 3 * t) r = _
    rw [hd.deriv]; ring
  have hsol : ∀ r t, r ≠ 0 → IsKambapalliSolNat 1 1 0 σ u r t := by
    intro r t hr
    rw [isKambapalliSolNat_iff, hσr, hutt, hur]
    constructor <;> [field_simp [hr]; field_simp [hr]] <;> ring
  have heq1 : ∀ t', IsKambapalliEquation1 1 σ u 1 t' := fun t' ↦ by
    rw [isKambapalliEquation1_iff]
    exact (isKambapalliSolNat_iff 1 1 0 σ u 1 t').mp (hsol 1 t' one_ne_zero) |>.1
  have heq2 : IsKambapalliEquation2 0 1 1 σ u 1 1 := by
    rw [isKambapalliEquation2_iff]
    exact (isKambapalliSolNat_iff 1 1 0 σ u 1 1).mp (hsol 1 1 one_ne_zero) |>.2
  have htrue : IsConservationLawRT (conslaw3Tr u σ) (conslaw3Tt 0 1 1 σ u) 1 1 :=
    conslaw3_isConservationLawRT one_ne_zero one_ne_zero hσ_sm hu_sm heq1 heq2
  have hdef := erratum_conslaw3_Tt_line942_general_defect 0 one_ne_zero one_ne_zero
    hσ_sm hu_sm heq1 heq2
  have hval : -(1 * 1) * u 1 1 * derivTTT u 1 1 = -(21 / 2) := by
    rw [huttt]; dsimp only [u]; norm_num
  rw [hval] at hdef
  refine ⟨σ, u, hσ_sm, hu_sm, hsol, htrue, hdef, ?_⟩
  rw [isConservationLawRT_iff, hdef]
  norm_num

end

end Papers.arxiv_2512_13062
