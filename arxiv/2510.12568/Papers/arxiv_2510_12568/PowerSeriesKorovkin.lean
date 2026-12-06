module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12568.FunctionSpaces
public import Papers.arxiv_2510_12568.PowerSeriesMethod

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Exponential Korovkin-Type Theorems via Power Series Convergence

This module formalizes the exponential Korovkin-type approximation theorems on `[0, ∞)` from
Section 3 of Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type theorems including exponential
test functions on infinite intervals through power series convergence"* (`arXiv:2510.12568`), in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.bConvEvalPLM`, `Papers.arxiv_2510_12568.bConvEvalCLM`: pointwise
  evaluation functionals on `BConv` as positive and continuous linear maps, together with infinite
  sum evaluation and monotonicity lemmas (`bConv_tsum_apply`, `bConv_tsum_le_tsum`).
* `Papers.arxiv_2510_12568.korovkin_apply_sub_abs_le`,
  `Papers.arxiv_2510_12568.korovkin_norm_sub_le`,
  `Papers.arxiv_2510_12568.korovkin_norm_apply_sub_le`: quantitative Korovkin oscillation bounds
  for any positive linear operator `CConv →ₚ[ℝ] BConv` on the exponential test set
  `{1, e^{-t}, e^{-2t}}`.
* `Papers.arxiv_2510_12568.tendsto_korovkin_exp_of_posLinearMap`: general filter-convergence
  exponential Korovkin theorem for families of positive linear operators `CConv →ₚ[ℝ] BConv`.
* `Papers.arxiv_2510_12568.tendsto_boyanov_veselinov`: classical Boyanov–Veselinov exponential
  Korovkin theorem for sequences of positive linear operators on `C_*[0, ∞)`.
* `Papers.arxiv_2510_12568.powerSeriesOpAvg`: the power-series averaged positive linear operator
  `(P.eval y)⁻¹ • ∑' m, (P.coeff m * y ^ m) • R m : CConv →ₚ[ℝ] BConv`.
* `Papers.arxiv_2510_12568.tendsto_powerSeries_korovkin`: Korovkin-type theorem via general power
  series convergence.
* `Papers.arxiv_2510_12568.tendsto_borel_korovkin`: specialization to the Borel summability
  method.
* `Papers.arxiv_2510_12568.oscBorelTestOp`,
  `Papers.arxiv_2510_12568.tendsto_borel_oscBorelTestOp`: concrete non-vacuity benchmark where
  classical convergence fails yet Borel Korovkin convergence holds for all `φ ∈ C_*[0, ∞)`.

## Source correspondence

* Section 3, Theorem 2 (`main.tex:241-256`): `tendsto_boyanov_veselinov` (and
  `tendsto_boyanov_veselinov_bConv`).
* Section 3, Theorem 3 (`main.tex:260-282`), Eqs. (3.1), (3.2), and (3.4) (`main.tex:269-305`):
  `korovkin_apply_sub_abs_le`, `powerSeriesOpAvg`, `tendsto_powerSeries_korovkin`.
* Section 3, Corollary 1 (`main.tex:369-391`), Eq. (3.6) (`main.tex:378`):
  `tendsto_borel_korovkin`.

## Formalization Notes

Minor typographical omission of the power-series weight `p_m` in the source displays of Theorem 3
(`main.tex:268-280`) and `1 / m!` in Corollary 1 (`main.tex:377`) is corrected to `P.coeff m` and
`(m !)⁻¹` (matching the proof of Theorem 3 at `main.tex:318-356` and Section 4).
-/

public section

noncomputable section

open Filter Metric Topology

open scoped ENNReal

namespace Papers.arxiv_2510_12568

/-! ### 1. Pointwise Evaluation and Infinite Sums in `BConv` -/

/-- Pointwise evaluation `f ↦ f(ξ)` on `BConv` as a positive linear map. -/
@[nolint defsWithUnderscore]
def bConvEvalPLM (ξ : HalfLine) : BConv →ₚ[ℝ] ℝ where
  toFun f := f.1 ξ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ h := h ξ

/-- Evaluation of `bConvEvalPLM`. -/
@[simp, grind =]
theorem bConvEvalPLM_apply (ξ : HalfLine) (f : BConv) : bConvEvalPLM ξ f = f.1 ξ := by rfl

/-- Pointwise evaluation `f ↦ f(ξ)` on `BConv` as a continuous linear map of norm at most `1`. -/
@[nolint defsWithUnderscore]
def bConvEvalCLM (ξ : HalfLine) : BConv →L[ℝ] ℝ :=
  (bConvEvalPLM ξ).toLinearMap.mkContinuous 1 fun f ↦ by
    change |f.1 ξ| ≤ 1 * ‖f‖
    rw [one_mul]
    exact bConv_abs_apply_le_norm f ξ

/-- Evaluation of `bConvEvalCLM`. -/
@[simp, grind =]
theorem bConvEvalCLM_apply (ξ : HalfLine) (f : BConv) : bConvEvalCLM ξ f = f.1 ξ := by rfl

/-- Pointwise evaluation commutes with infinite sums in `BConv`. -/
theorem bConv_tsum_apply {f : ℕ → BConv} (hf : Summable f) (ξ : HalfLine) :
    (∑' m : ℕ, f m).1 ξ = ∑' m : ℕ, (f m).1 ξ := by
  simpa only [bConvEvalCLM_apply] using (bConvEvalCLM ξ).map_tsum hf

/-- Pointwise summability of a summable sequence in `BConv`. -/
theorem bConv_summable_apply {f : ℕ → BConv} (hf : Summable f) (ξ : HalfLine) :
    Summable (fun m : ℕ ↦ (f m).1 ξ) := by
  simpa only [bConvEvalCLM_apply] using ((bConvEvalCLM ξ).hasSum hf.hasSum).summable

/-- An infinite sum of nonnegative elements in `BConv` is nonnegative. -/
theorem bConv_tsum_nonneg {f : ℕ → BConv} (hf : Summable f) (hnonneg : ∀ m : ℕ, 0 ≤ f m) :
    0 ≤ ∑' m : ℕ, f m := by
  rw [bConv_nonneg_iff]
  intro ξ
  rw [bConv_tsum_apply hf ξ]
  exact tsum_nonneg fun m ↦ (bConv_nonneg_iff.mp (hnonneg m)) ξ

/-- Termwise inequality between summable sequences in `BConv` is preserved by `tsum`. -/
theorem bConv_tsum_le_tsum {f g : ℕ → BConv} (hle : ∀ m : ℕ, f m ≤ g m)
    (hf : Summable f) (hg : Summable g) :
    ∑' m : ℕ, f m ≤ ∑' m : ℕ, g m := by
  rw [bConv_le_iff]
  intro ξ
  rw [bConv_tsum_apply hf ξ, bConv_tsum_apply hg ξ]
  exact Summable.tsum_le_tsum (fun m ↦ (bConv_le_iff.mp (hle m)) ξ)
    (bConv_summable_apply hf ξ) (bConv_summable_apply hg ξ)

private lemma expTestFunB_eq_cConvToBConv (ν : ℕ) :
    expTestFunB ν = cConvToBConv (expTestFun ν) := by
  ext t
  rw [expTestFunB_apply, cConvToBConv_apply, expTestFun_apply]

/-! ### 2. Core Positive Linear Operator Korovkin Estimate -/

/-- Exact identity expressing `L (korovkinQuadFun ξ) (ξ)` in terms of the exponential test errors.
-/
theorem korovkinQuadFun_posLinearMap_apply (L : CConv →ₚ[ℝ] BConv) (ξ : HalfLine) :
    (L (korovkinQuadFun ξ)).1 ξ =
      (L (expTestFun 2) - expTestFunB 2).1 ξ -
        2 * Real.exp (-(ξ : ℝ)) * (L (expTestFun 1) - expTestFunB 1).1 ξ +
        (Real.exp (-(ξ : ℝ))) ^ 2 * (L (expTestFun 0) - expTestFunB 0).1 ξ := by
  let e : ℝ := Real.exp (-(ξ : ℝ))
  have he2 : Real.exp (-(2 * (ξ : ℝ))) = e ^ 2 := by
    dsimp [e]
    rw [← Real.exp_nat_mul]
    ring_nf
  have hL :
      L (korovkinQuadFun ξ) =
        L (expTestFun 2) - (2 * e) • L (expTestFun 1) + e ^ 2 • L (expTestFun 0) := by
    have hq :
        korovkinQuadFun ξ =
          expTestFun 2 - (2 * e) • expTestFun 1 + e ^ 2 • expTestFun 0 := by
      ext t
      rw [korovkinQuadFun_apply]
      change (Real.exp (-(t : ℝ)) - e) ^ 2 =
        (expTestFun 2).1 t - (2 * e) * (expTestFun 1).1 t + e ^ 2 * (expTestFun 0).1 t
      rw [expTestFun_two_eq_sq_apply, expTestFun_one_apply, expTestFun_zero, cConv_one_apply,
        mul_one]
      ring
    rw [hq, map_add, map_sub, map_smul, map_smul]
  have hval :
      (L (korovkinQuadFun ξ)).1 ξ =
        (L (expTestFun 2)).1 ξ - 2 * e * (L (expTestFun 1)).1 ξ +
          e ^ 2 * (L (expTestFun 0)).1 ξ := by
    rw [hL]
    rfl
  have hexp0 : (expTestFunB 0).1 ξ = 1 := by
    rw [expTestFunB_zero, bConv_one_apply]
  have hexp1 : (expTestFunB 1).1 ξ = e := by
    rw [expTestFunB_apply, Nat.cast_one, one_mul]
  have hexp2 : (expTestFunB 2).1 ξ = e ^ 2 := by
    rw [expTestFunB_apply, Nat.cast_ofNat, he2]
  have hsub0 : (L (expTestFun 0) - expTestFunB 0).1 ξ = (L (expTestFun 0)).1 ξ - 1 := by
    rw [← hexp0]
    rfl
  have hsub1 : (L (expTestFun 1) - expTestFunB 1).1 ξ = (L (expTestFun 1)).1 ξ - e := by
    rw [← hexp1]
    rfl
  have hsub2 : (L (expTestFun 2) - expTestFunB 2).1 ξ = (L (expTestFun 2)).1 ξ - e ^ 2 := by
    rw [← hexp2]
    rfl
  rw [hval, hsub0, hsub1, hsub2]
  dsimp [e]
  ring

/-- Pointwise bound on `L (korovkinQuadFun ξ) (ξ)` by the three exponential test errors. -/
theorem korovkinQuadFun_posLinearMap_apply_le (L : CConv →ₚ[ℝ] BConv) (ξ : HalfLine) :
    (L (korovkinQuadFun ξ)).1 ξ ≤
      |(L (expTestFun 0) - expTestFunB 0).1 ξ| +
        2 * |(L (expTestFun 1) - expTestFunB 1).1 ξ| +
        |(L (expTestFun 2) - expTestFunB 2).1 ξ| := by
  have he_nonneg : 0 ≤ Real.exp (-(ξ : ℝ)) := (Real.exp_pos _).le
  have he_le_one : Real.exp (-(ξ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ξ.2)
  have he_sq_le_one : (Real.exp (-(ξ : ℝ))) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.exp (-(ξ : ℝ)))]
  rw [korovkinQuadFun_posLinearMap_apply L ξ]
  have h2 : (L (expTestFun 2) - expTestFunB 2).1 ξ ≤ |(L (expTestFun 2) - expTestFunB 2).1 ξ| :=
    le_abs_self _
  have h1 :
      -(2 * Real.exp (-(ξ : ℝ)) * (L (expTestFun 1) - expTestFunB 1).1 ξ) ≤
        2 * |(L (expTestFun 1) - expTestFunB 1).1 ξ| := by
    calc
      -(2 * Real.exp (-(ξ : ℝ)) * (L (expTestFun 1) - expTestFunB 1).1 ξ)
        ≤ 2 * Real.exp (-(ξ : ℝ)) * |(L (expTestFun 1) - expTestFunB 1).1 ξ| := by
          rw [neg_mul_eq_mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      _ ≤ 2 * 1 * |(L (expTestFun 1) - expTestFunB 1).1 ξ| := by
          gcongr
      _ = 2 * |(L (expTestFun 1) - expTestFunB 1).1 ξ| := by rw [mul_one]
  have h0 :
      (Real.exp (-(ξ : ℝ))) ^ 2 * (L (expTestFun 0) - expTestFunB 0).1 ξ ≤
        |(L (expTestFun 0) - expTestFunB 0).1 ξ| := by
    calc
      (Real.exp (-(ξ : ℝ))) ^ 2 * (L (expTestFun 0) - expTestFunB 0).1 ξ
        ≤ (Real.exp (-(ξ : ℝ))) ^ 2 * |(L (expTestFun 0) - expTestFunB 0).1 ξ| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ 1 * |(L (expTestFun 0) - expTestFunB 0).1 ξ| := by gcongr
      _ = |(L (expTestFun 0) - expTestFunB 0).1 ξ| := one_mul _
  linarith

/-- Pointwise quantitative Korovkin oscillation bound for any positive linear operator
`L : CConv →ₚ[ℝ] BConv` and any `φ : CConv` satisfying a quadratic `e^{-t}`-oscillation bound. -/
theorem korovkin_apply_sub_abs_le (L : CConv →ₚ[ℝ] BConv) (φ : CConv)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hosc : ∀ s t : HalfLine,
      |φ.1 t - φ.1 s| ≤
        ε + (2 * ‖φ‖ / η ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2)
    (ξ : HalfLine) :
    |(L φ - cConvToBConv φ).1 ξ| ≤
      ε + (ε + ‖φ‖ + 2 * ‖φ‖ / η ^ 2) * |(L (expTestFun 0) - expTestFunB 0).1 ξ| +
        (4 * ‖φ‖ / η ^ 2) * |(L (expTestFun 1) - expTestFunB 1).1 ξ| +
        (2 * ‖φ‖ / η ^ 2) * |(L (expTestFun 2) - expTestFunB 2).1 ξ| := by
  let a : ℝ := 2 * ‖φ‖ / η ^ 2
  have ha : 0 ≤ a := by positivity
  let ψ : CConv := φ - φ.1 ξ • (1 : CConv)
  let g : CConv := ε • expTestFun 0 + a • korovkinQuadFun ξ
  have h_le_g : ψ ≤ g := by
    rw [cConv_le_iff]
    intro t
    have hpt : φ.1 t - φ.1 ξ ≤ ε + a * (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 :=
      (le_abs_self _).trans (hosc ξ t)
    simpa only [ψ, g, a, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, cConv_one_apply, smul_eq_mul, mul_one, Submodule.coe_add,
      FunLike.coe_add, Pi.add_apply, expTestFun_zero, korovkinQuadFun_apply] using hpt
  have hneg_g_le : -g ≤ ψ := by
    rw [cConv_le_iff]
    intro t
    have hpt : -(φ.1 t - φ.1 ξ) ≤ ε + a * (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 :=
      (neg_le_abs _).trans (hosc ξ t)
    have hpt' : -(ε + a * (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2) ≤ φ.1 t - φ.1 ξ := by
      linarith
    simpa only [ψ, g, a, Submodule.coe_neg, Submodule.coe_add, Submodule.coe_smul,
      FunLike.coe_neg, FunLike.coe_add, FunLike.coe_smul, Pi.neg_apply, Pi.add_apply,
      Pi.smul_apply, expTestFun_zero, cConv_one_apply, smul_eq_mul, mul_one, korovkinQuadFun_apply,
      Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply] using hpt'
  have hL_le : L ψ ≤ L g := OrderHomClass.mono L h_le_g
  have hL_ge : -(L g) ≤ L ψ := by
    simpa only [map_neg] using OrderHomClass.mono L hneg_g_le
  have hLψ_abs : |(L ψ).1 ξ| ≤ (L g).1 ξ :=
    abs_le.mpr ⟨(bConv_le_iff.mp hL_ge) ξ, (bConv_le_iff.mp hL_le) ξ⟩
  have hdiff_eq :
      (L φ - cConvToBConv φ).1 ξ =
        (L ψ).1 ξ + φ.1 ξ * (L (expTestFun 0) - expTestFunB 0).1 ξ := by
    have hLψ_eq : (L ψ).1 ξ = (L φ).1 ξ - φ.1 ξ * (L (expTestFun 0)).1 ξ := by
      have hLψ : L ψ = L φ - φ.1 ξ • L (expTestFun 0) := by
        simp only [ψ, map_sub, map_smul, expTestFun_zero]
      rw [hLψ]
      rfl
    have hsub0 : (L (expTestFun 0) - expTestFunB 0).1 ξ = (L (expTestFun 0)).1 ξ - 1 := by
      have h1 : (expTestFunB 0).1 ξ = 1 := by rw [expTestFunB_zero, bConv_one_apply]
      rw [← h1]
      rfl
    have hlhs : (L φ - cConvToBConv φ).1 ξ = (L φ).1 ξ - φ.1 ξ := by
      have hφ : (cConvToBConv φ).1 ξ = φ.1 ξ := cConvToBConv_apply φ ξ
      rw [← hφ]
      rfl
    rw [hlhs, hLψ_eq, hsub0]
    ring
  have hsplit :
      |(L φ - cConvToBConv φ).1 ξ| ≤
        |(L ψ).1 ξ| + ‖φ‖ * |(L (expTestFun 0) - expTestFunB 0).1 ξ| := by
    rw [hdiff_eq]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (cConv_abs_apply_le_norm φ ξ) (abs_nonneg _)
  have hLg_eq :
      (L g).1 ξ = ε * (L (expTestFun 0)).1 ξ + a * (L (korovkinQuadFun ξ)).1 ξ := by
    have hLg : L g = ε • L (expTestFun 0) + a • L (korovkinQuadFun ξ) := by
      simp only [g, map_add, map_smul]
    rw [hLg]
    rfl
  have hL0_le : (L (expTestFun 0)).1 ξ ≤ 1 + |(L (expTestFun 0) - expTestFunB 0).1 ξ| := by
    have h1 : (expTestFunB 0).1 ξ = 1 := by rw [expTestFunB_zero, bConv_one_apply]
    have hsub0 : (L (expTestFun 0) - expTestFunB 0).1 ξ = (L (expTestFun 0)).1 ξ - 1 := by
      rw [← h1]
      rfl
    linarith [le_abs_self ((L (expTestFun 0) - expTestFunB 0).1 ξ)]
  have hquad := korovkinQuadFun_posLinearMap_apply_le L ξ
  have hbound :
      (L g).1 ξ ≤
        ε + (ε + a) * |(L (expTestFun 0) - expTestFunB 0).1 ξ| +
          (2 * a) * |(L (expTestFun 1) - expTestFunB 1).1 ξ| +
          a * |(L (expTestFun 2) - expTestFunB 2).1 ξ| := by
    rw [hLg_eq]
    nlinarith
  have ha2 : 2 * a = 4 * ‖φ‖ / η ^ 2 := by
    dsimp [a]
    ring
  calc
    |(L φ - cConvToBConv φ).1 ξ|
      ≤ |(L ψ).1 ξ| + ‖φ‖ * |(L (expTestFun 0) - expTestFunB 0).1 ξ| := hsplit
    _ ≤ (L g).1 ξ + ‖φ‖ * |(L (expTestFun 0) - expTestFunB 0).1 ξ| :=
        add_le_add hLψ_abs le_rfl
    _ ≤ ε + (ε + ‖φ‖ + a) * |(L (expTestFun 0) - expTestFunB 0).1 ξ| +
          (2 * a) * |(L (expTestFun 1) - expTestFunB 1).1 ξ| +
          a * |(L (expTestFun 2) - expTestFunB 2).1 ξ| := by linarith
    _ = ε + (ε + ‖φ‖ + 2 * ‖φ‖ / η ^ 2) * |(L (expTestFun 0) - expTestFunB 0).1 ξ| +
          (4 * ‖φ‖ / η ^ 2) * |(L (expTestFun 1) - expTestFunB 1).1 ξ| +
          (2 * ‖φ‖ / η ^ 2) * |(L (expTestFun 2) - expTestFunB 2).1 ξ| := by
        rw [ha2]

/-- Norm form of the quantitative Korovkin oscillation bound for a positive linear operator
`L : CConv →ₚ[ℝ] BConv` under a quadratic `e^{-t}`-oscillation hypothesis. -/
theorem korovkin_norm_sub_le (L : CConv →ₚ[ℝ] BConv) (φ : CConv)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hosc : ∀ s t : HalfLine,
      |φ.1 t - φ.1 s| ≤
        ε + (2 * ‖φ‖ / η ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2) :
    ‖L φ - cConvToBConv φ‖ ≤
      ε + (ε + ‖φ‖ + 2 * ‖φ‖ / η ^ 2) * ‖L (expTestFun 0) - expTestFunB 0‖ +
        (4 * ‖φ‖ / η ^ 2) * ‖L (expTestFun 1) - expTestFunB 1‖ +
        (2 * ‖φ‖ / η ^ 2) * ‖L (expTestFun 2) - expTestFunB 2‖ := by
  rw [bConv_norm_le_iff]
  intro ξ
  have hpt := korovkin_apply_sub_abs_le L φ hε hη hosc ξ
  have h0 := bConv_abs_apply_le_norm (L (expTestFun 0) - expTestFunB 0) ξ
  have h1 := bConv_abs_apply_le_norm (L (expTestFun 1) - expTestFunB 1) ξ
  have h2 := bConv_abs_apply_le_norm (L (expTestFun 2) - expTestFunB 2) ξ
  have hc0 : 0 ≤ ε + ‖φ‖ + 2 * ‖φ‖ / η ^ 2 := by positivity
  have hc1 : 0 ≤ 4 * ‖φ‖ / η ^ 2 := by positivity
  have hc2 : 0 ≤ 2 * ‖φ‖ / η ^ 2 := by positivity
  nlinarith

/-- Uniform quantitative Korovkin norm estimate over all positive linear operators
`L : CConv →ₚ[ℝ] BConv`, for any `φ : CConv` and `ε > 0`. -/
theorem korovkin_norm_apply_sub_le (φ : CConv) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ L : CConv →ₚ[ℝ] BConv,
      ‖L φ - cConvToBConv φ‖ ≤
        ε + (ε + ‖φ‖ + 2 * ‖φ‖ / η ^ 2) * ‖L (expTestFun 0) - expTestFunB 0‖ +
          (4 * ‖φ‖ / η ^ 2) * ‖L (expTestFun 1) - expTestFunB 1‖ +
          (2 * ‖φ‖ / η ^ 2) * ‖L (expTestFun 2) - expTestFunB 2‖ := by
  obtain ⟨η, hη, hosc⟩ := abs_sub_le_add_mul_exp_sub_sq φ hε
  exact ⟨η, hη, fun L ↦ korovkin_norm_sub_le L φ hε.le hη hosc⟩

/-- General filter-convergence exponential Korovkin theorem for families of positive linear
operators `CConv →ₚ[ℝ] BConv`. -/
theorem tendsto_korovkin_exp_of_posLinearMap {ι : Type*} (L : ι → CConv →ₚ[ℝ] BConv)
    (F : Filter ι)
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto (fun i : ι ↦ ‖L i (expTestFun ν) - expTestFunB ν‖) F (𝓝 0))
    (φ : CConv) :
    Tendsto (fun i : ι ↦ ‖L i φ - cConvToBConv φ‖) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hbound⟩ := korovkin_norm_apply_sub_le φ (ε := δ / 2) (by positivity)
  let c0 : ℝ := δ / 2 + ‖φ‖ + 2 * ‖φ‖ / η ^ 2
  let c1 : ℝ := 4 * ‖φ‖ / η ^ 2
  let c2 : ℝ := 2 * ‖φ‖ / η ^ 2
  have hc0 : 0 ≤ c0 := by positivity
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hsum_tend :
      Tendsto
        (fun i : ι ↦
          c0 * ‖L i (expTestFun 0) - expTestFunB 0‖ +
            c1 * ‖L i (expTestFun 1) - expTestFunB 1‖ +
            c2 * ‖L i (expTestFun 2) - expTestFunB 2‖)
        F (𝓝 0) := by
    have ht0 : Tendsto (fun i : ι ↦ c0 * ‖L i (expTestFun 0) - expTestFunB 0‖) F (𝓝 0) := by
      simpa only [mul_zero] using (htest 0 (by omega)).const_mul c0
    have ht1 : Tendsto (fun i : ι ↦ c1 * ‖L i (expTestFun 1) - expTestFunB 1‖) F (𝓝 0) := by
      simpa only [mul_zero] using (htest 1 (by omega)).const_mul c1
    have ht2 : Tendsto (fun i : ι ↦ c2 * ‖L i (expTestFun 2) - expTestFunB 2‖) F (𝓝 0) := by
      simpa only [mul_zero] using (htest 2 (by omega)).const_mul c2
    simpa only [add_zero] using (ht0.add ht1).add ht2
  filter_upwards [(Metric.tendsto_nhds.1 hsum_tend) (δ / 2) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hi' :
      c0 * ‖L i (expTestFun 0) - expTestFunB 0‖ +
          c1 * ‖L i (expTestFun 1) - expTestFunB 1‖ +
          c2 * ‖L i (expTestFun 2) - expTestFunB 2‖ < δ / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hi
    exact hi
  have hnorm_le :
      ‖L i φ - cConvToBConv φ‖ ≤
        δ / 2 + (c0 * ‖L i (expTestFun 0) - expTestFunB 0‖ +
          c1 * ‖L i (expTestFun 1) - expTestFunB 1‖ +
          c2 * ‖L i (expTestFun 2) - expTestFunB 2‖) := by
    simpa only [c0, c1, c2, add_assoc] using hbound (L i)
  linarith

/-! ### 3. Classical Boyanov–Veselinov Exponential Korovkin Theorem -/

/-- Boyanov–Veselinov exponential Korovkin theorem for sequences of positive linear operators
`C_*[0, ∞) → B_*[0, ∞)`. -/
theorem tendsto_boyanov_veselinov_bConv (R : ℕ → CConv →ₚ[ℝ] BConv)
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto (fun m : ℕ ↦ ‖R m (expTestFun ν) - expTestFunB ν‖) atTop (𝓝 0))
    (φ : CConv) :
    Tendsto (fun m : ℕ ↦ ‖R m φ - cConvToBConv φ‖) atTop (𝓝 0) :=
  tendsto_korovkin_exp_of_posLinearMap R atTop htest φ

/-- Classical Boyanov–Veselinov exponential Korovkin theorem for sequences of positive linear
operators from `C_*[0, ∞)` into itself. -/
theorem tendsto_boyanov_veselinov (R : ℕ → CConv →ₚ[ℝ] CConv)
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto (fun m : ℕ ↦ ‖R m (expTestFun ν) - expTestFun ν‖) atTop (𝓝 0))
    (φ : CConv) :
    Tendsto (fun m : ℕ ↦ ‖R m φ - φ‖) atTop (𝓝 0) := by
  let R' : ℕ → CConv →ₚ[ℝ] BConv := fun m ↦ cConvToBConv.comp (R m)
  have htest' :
      ∀ ν : ℕ, ν ≤ 2 →
        Tendsto (fun m : ℕ ↦ ‖R' m (expTestFun ν) - expTestFunB ν‖) atTop (𝓝 0) := by
    intro ν hν
    refine (htest ν hν).congr fun m ↦ ?_
    change ‖R m (expTestFun ν) - expTestFun ν‖ = ‖cConvToBConv (R m (expTestFun ν)) - expTestFunB ν‖
    rw [expTestFunB_eq_cConvToBConv, ← map_sub, norm_cConvToBConv]
  have hlim := tendsto_boyanov_veselinov_bConv R' htest' φ
  refine hlim.congr fun m ↦ ?_
  change ‖cConvToBConv (R m φ) - cConvToBConv φ‖ = ‖R m φ - φ‖
  rw [← map_sub, norm_cConvToBConv]

/-! ### 4. Power Series Averaged Operators and Korovkin Theorems -/

/-- Summability of `∑' m, (P.coeff m * y ^ m) • R m φ` in `BConv` from summability on `φ_0 = 1`.
-/
theorem summable_powerSeries_apply (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    {y : ℝ} (hy0 : 0 ≤ y)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    (φ : CConv) :
    Summable (fun m : ℕ ↦ (P.coeff m * y ^ m) • R m φ) := by
  refine Summable.of_norm_bounded (hsum.mul_left ‖φ‖) fun m ↦ ?_
  have hcoeff : 0 ≤ P.coeff m * y ^ m := mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy0 m)
  have hR : ‖R m φ‖ ≤ ‖R m (expTestFun 0)‖ * ‖φ‖ := by
    simpa only [expTestFun_zero] using positiveLinearMap_norm_apply_le (R m) φ
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
  calc
    (P.coeff m * y ^ m) * ‖R m φ‖
      ≤ (P.coeff m * y ^ m) * (‖R m (expTestFun 0)‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left hR hcoeff
    _ = ‖φ‖ * (‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) := by ring

/-- Norm estimate for the weighted series `∑' m, (P.coeff m * y ^ m) • R m φ` in `BConv`. -/
theorem norm_tsum_powerSeries_apply_le (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    {y : ℝ} (hy0 : 0 ≤ y)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    (φ : CConv) :
    ‖∑' m : ℕ, (P.coeff m * y ^ m) • R m φ‖ ≤
      (∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) * ‖φ‖ := by
  have hdom : Summable (fun m : ℕ ↦ ‖φ‖ * (‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) :=
    hsum.mul_left ‖φ‖
  have hle :
      ∀ m : ℕ,
        ‖(P.coeff m * y ^ m) • R m φ‖ ≤ ‖φ‖ * (‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) := by
    intro m
    have hcoeff : 0 ≤ P.coeff m * y ^ m := mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy0 m)
    have hR : ‖R m φ‖ ≤ ‖R m (expTestFun 0)‖ * ‖φ‖ := by
      simpa only [expTestFun_zero] using positiveLinearMap_norm_apply_le (R m) φ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    calc
      (P.coeff m * y ^ m) * ‖R m φ‖
        ≤ (P.coeff m * y ^ m) * (‖R m (expTestFun 0)‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_left hR hcoeff
      _ = ‖φ‖ * (‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) := by ring
  have hnorm : Summable (fun m : ℕ ↦ ‖(P.coeff m * y ^ m) • R m φ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
  calc
    ‖∑' m : ℕ, (P.coeff m * y ^ m) • R m φ‖
      ≤ ∑' m : ℕ, ‖(P.coeff m * y ^ m) • R m φ‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, ‖φ‖ * (‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) :=
        Summable.tsum_le_tsum hle hnorm hdom
    _ = (∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) * ‖φ‖ := by
        rw [tsum_mul_left, mul_comm]

/-- Summability of `∑' m, (P.coeff m * y ^ m) • (R m φ - cConvToBConv φ)` in `BConv`. -/
theorem summable_powerSeries_sub (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    {y : ℝ} (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    (φ : CConv) :
    Summable (fun m : ℕ ↦ (P.coeff m * y ^ m) • (R m φ - cConvToBConv φ)) := by
  have h1 := summable_powerSeries_apply P R hy0 hsum φ
  have h2 : Summable (fun m : ℕ ↦ (P.coeff m * y ^ m) • cConvToBConv φ) :=
    P.summable_smul_of_norm_le hy0 hyR (f := fun _ ↦ cConvToBConv φ) (fun _ ↦ le_rfl)
  simpa only [smul_sub] using h1.sub h2

/-- The power-series averaged positive linear operator `(P.eval y)⁻¹ • ∑' m, (P.coeff m * y ^ m)
• R m` from `C_*[0, ∞)` to `B_*[0, ∞)`. -/
@[nolint defsWithUnderscore]
def powerSeriesOpAvg (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (y : ℝ) (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) :
    CConv →ₚ[ℝ] BConv where
  toFun φ := (P.eval y)⁻¹ • ∑' m : ℕ, (P.coeff m * y ^ m) • R m φ
  map_add' φ ψ := by
    have hφ := summable_powerSeries_apply P R hy0 hsum φ
    have hψ := summable_powerSeries_apply P R hy0 hsum ψ
    have hadd :
        (∑' m : ℕ, (P.coeff m * y ^ m) • R m (φ + ψ)) =
          (∑' m : ℕ, (P.coeff m * y ^ m) • R m φ) +
            (∑' m : ℕ, (P.coeff m * y ^ m) • R m ψ) := by
      simpa only [map_add, smul_add] using hφ.tsum_add hψ
    rw [hadd, smul_add]
  map_smul' c φ := by
    have hφ := summable_powerSeries_apply P R hy0 hsum φ
    have hsmul :
        (∑' m : ℕ, (P.coeff m * y ^ m) • R m (c • φ)) =
          c • ∑' m : ℕ, (P.coeff m * y ^ m) • R m φ := by
      have hcongr :
          (fun m : ℕ ↦ (P.coeff m * y ^ m) • R m (c • φ)) =
            fun m : ℕ ↦ c • ((P.coeff m * y ^ m) • R m φ) := by
        ext m
        rw [map_smul, smul_comm]
      rw [hcongr, (hφ.hasSum.const_smul c).tsum_eq]
    rw [hsmul, smul_comm, RingHom.id_apply]
  monotone' φ ψ hφψ := by
    have hφ := summable_powerSeries_apply P R hy0 hsum φ
    have hψ := summable_powerSeries_apply P R hy0 hsum ψ
    refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.mpr (P.eval_pos hy0 hyR).le)
    refine bConv_tsum_le_tsum (fun m ↦ ?_) hφ hψ
    exact smul_le_smul_of_nonneg_left (OrderHomClass.mono (R m) hφψ)
      (mul_nonneg (P.coeff_nonneg m) (pow_nonneg hy0 m))

/-- Evaluation of `powerSeriesOpAvg` in `BConv`. -/
@[simp, grind =]
theorem powerSeriesOpAvg_apply (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (y : ℝ) (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) (φ : CConv) :
    powerSeriesOpAvg P R y hy0 hyR hsum φ =
      (P.eval y)⁻¹ • ∑' m : ℕ, (P.coeff m * y ^ m) • R m φ := by rfl

/-- Pointwise evaluation of `powerSeriesOpAvg` at `ξ : HalfLine`. -/
theorem powerSeriesOpAvg_eval_apply (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (y : ℝ) (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    (φ : CConv) (ξ : HalfLine) :
    (powerSeriesOpAvg P R y hy0 hyR hsum φ).1 ξ =
      (P.eval y)⁻¹ * ∑' m : ℕ, (P.coeff m * y ^ m) * (R m φ).1 ξ := by
  rw [powerSeriesOpAvg_apply]
  have hφ := summable_powerSeries_apply P R hy0 hsum φ
  have hsmul :
      ((P.eval y)⁻¹ • ∑' m : ℕ, (P.coeff m * y ^ m) • R m φ).1 ξ =
        (P.eval y)⁻¹ * (∑' m : ℕ, (P.coeff m * y ^ m) • R m φ).1 ξ := rfl
  rw [hsmul, bConv_tsum_apply hφ ξ]
  congr 1

/-- Operator-norm bound for `powerSeriesOpAvg`. -/
theorem norm_powerSeriesOpAvg_le (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (y : ℝ) (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) (φ : CConv) :
    ‖powerSeriesOpAvg P R y hy0 hyR hsum φ‖ ≤
      ((P.eval y)⁻¹ * ∑' m : ℕ, ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m) * ‖φ‖ := by
  rw [powerSeriesOpAvg_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (P.eval_pos hy0 hyR).le), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_tsum_powerSeries_apply_le P R hy0 hsum φ)
    (inv_nonneg.mpr (P.eval_pos hy0 hyR).le)

/-- Identity expressing `powerSeriesOpAvg ... φ - cConvToBConv φ` as the power-series average of
the differences `R m φ - cConvToBConv φ`. -/
theorem powerSeriesOpAvg_sub_eq (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (y : ℝ) (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) (φ : CConv) :
    powerSeriesOpAvg P R y hy0 hyR hsum φ - cConvToBConv φ =
      (P.eval y)⁻¹ • ∑' m : ℕ, (P.coeff m * y ^ m) • (R m φ - cConvToBConv φ) := by
  have h1 := summable_powerSeries_apply P R hy0 hsum φ
  have h2 : Summable (fun m : ℕ ↦ (P.coeff m * y ^ m) • cConvToBConv φ) :=
    P.summable_smul_of_norm_le hy0 hyR (f := fun _ ↦ cConvToBConv φ) (fun _ ↦ le_rfl)
  have hsplit :
      (∑' m : ℕ, (P.coeff m * y ^ m) • (R m φ - cConvToBConv φ)) =
        (∑' m : ℕ, (P.coeff m * y ^ m) • R m φ) -
          (∑' m : ℕ, (P.coeff m * y ^ m) • cConvToBConv φ) := by
    simpa only [smul_sub] using h1.tsum_sub h2
  have hconst :
      (∑' m : ℕ, (P.coeff m * y ^ m) • cConvToBConv φ) = P.eval y • cConvToBConv φ := by
    rw [P.eval_def]
    exact ((P.summable_on hy0 hyR).hasSum.smul_const (cConvToBConv φ)).tsum_eq
  rw [hsplit, hconst, smul_sub, smul_smul, inv_mul_cancel₀ (P.eval_ne_zero hy0 hyR), one_smul,
    powerSeriesOpAvg_apply]

/-- Norm identity `‖powerSeriesOpAvg ... φ - cConvToBConv φ‖ = (P.eval y)⁻¹ * ‖∑' m, ...‖`. -/
theorem norm_powerSeriesOpAvg_sub (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (y : ℝ) (hy0 : 0 ≤ y) (hyR : ENNReal.ofReal y < P.radius)
    (hsum : Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m)) (φ : CConv) :
    ‖powerSeriesOpAvg P R y hy0 hyR hsum φ - cConvToBConv φ‖ =
      (P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) • (R m φ - cConvToBConv φ)‖ := by
  rw [powerSeriesOpAvg_sub_eq P R y hy0 hyR hsum φ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (P.eval_pos hy0 hyR).le)]

/-- Exponential Korovkin-type theorem via general power series convergence on `[0, ∞)`. -/
theorem tendsto_powerSeries_korovkin (P : PowerSeriesMethod) (R : ℕ → CConv →ₚ[ℝ] BConv)
    (hsum : ∀ {y : ℝ}, 0 < y → ENNReal.ofReal y < P.radius →
      Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * P.coeff m * y ^ m))
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto
        (fun y : ℝ ↦
          (P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) • (R m (expTestFun ν) - expTestFunB ν)‖)
        P.leftFilter (𝓝 0))
    (φ : CConv) :
    Tendsto
      (fun y : ℝ ↦ (P.eval y)⁻¹ * ‖∑' m : ℕ, (P.coeff m * y ^ m) • (R m φ - cConvToBConv φ)‖)
      P.leftFilter (𝓝 0) := by
  classical
  let L : ℝ → CConv →ₚ[ℝ] BConv := fun y ↦
    if hy : 0 < y ∧ ENNReal.ofReal y < P.radius then
      powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2)
    else
      cConvToBConv
  have htest_L :
      ∀ ν : ℕ, ν ≤ 2 →
        Tendsto (fun y : ℝ ↦ ‖L y (expTestFun ν) - expTestFunB ν‖) P.leftFilter (𝓝 0) := by
    intro ν hν
    refine (htest ν hν).congr' ?_
    filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
    have hL : L y = powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2) := by
      dsimp [L]; split_ifs; rfl
    rw [hL, expTestFunB_eq_cConvToBConv, norm_powerSeriesOpAvg_sub P R y hy.1.le hy.2
      (hsum hy.1 hy.2) (expTestFun ν)]
  have hlim := tendsto_korovkin_exp_of_posLinearMap L P.leftFilter htest_L φ
  refine hlim.congr' ?_
  filter_upwards [P.eventually_mem_Ioo_leftFilter] with y hy
  have hL : L y = powerSeriesOpAvg P R y hy.1.le hy.2 (hsum hy.1 hy.2) := by
    dsimp [L]; split_ifs; rfl
  rw [hL, norm_powerSeriesOpAvg_sub P R y hy.1.le hy.2 (hsum hy.1 hy.2) φ]

/-- Exponential Korovkin-type theorem via the Borel summability method on `[0, ∞)`. -/
theorem tendsto_borel_korovkin (R : ℕ → CConv →ₚ[ℝ] BConv)
    (hsum : ∀ y : ℝ, 0 < y →
      Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * (Nat.factorial m : ℝ)⁻¹ * y ^ m))
    (htest : ∀ ν : ℕ, ν ≤ 2 →
      Tendsto
        (fun y : ℝ ↦
          Real.exp (-y) *
            ‖∑' m : ℕ,
              (y ^ m / (Nat.factorial m : ℝ)) • (R m (expTestFun ν) - expTestFunB ν)‖)
        atTop (𝓝 0))
    (φ : CConv) :
    Tendsto
      (fun y : ℝ ↦
        Real.exp (-y) *
          ‖∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) • (R m φ - cConvToBConv φ)‖)
      atTop (𝓝 0) := by
  have hsum' :
      ∀ {y : ℝ}, 0 < y → ENNReal.ofReal y < borelMethod.radius →
        Summable (fun m : ℕ ↦ ‖R m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m) := by
    intro y hy _
    simpa only [borelMethod_coeff] using hsum y hy
  have htest' :
      ∀ ν : ℕ, ν ≤ 2 →
        Tendsto
          (fun y : ℝ ↦
            (borelMethod.eval y)⁻¹ *
              ‖∑' m : ℕ,
                (borelMethod.coeff m * y ^ m) • (R m (expTestFun ν) - expTestFunB ν)‖)
          borelMethod.leftFilter (𝓝 0) := by
    intro ν hν
    rw [borelMethod_leftFilter]
    refine (htest ν hν).congr fun y ↦ ?_
    simp only [borelMethod_eval, ← Real.exp_neg, borelMethod_coeff, div_eq_inv_mul, mul_comm]
  have hres := tendsto_powerSeries_korovkin borelMethod R hsum' htest' φ
  rw [borelMethod_leftFilter] at hres
  refine hres.congr fun y ↦ ?_
  simp only [borelMethod_eval, ← Real.exp_neg, borelMethod_coeff, div_eq_inv_mul, mul_comm]

/-! ### 5. Non-Vacuity Benchmark: Oscillating Operator Sequence under Borel Convergence -/

/-- Oscillating positive linear operators `R_m = (1 + (-1)^m) • cConvToBConv` from `C_*[0, ∞)` to
`B_*[0, ∞)`. -/
@[nolint defsWithUnderscore]
def oscBorelTestOp (m : ℕ) : CConv →ₚ[ℝ] BConv where
  toFun φ := (1 + (-1 : ℝ) ^ m) • cConvToBConv φ
  map_add' φ ψ := by rw [map_add, smul_add]
  map_smul' c φ := by rw [map_smul, smul_comm, RingHom.id_apply]
  monotone' φ ψ hφψ := by
    have hcoeff : 0 ≤ (1 : ℝ) + (-1 : ℝ) ^ m := by
      rcases neg_one_pow_eq_or ℝ m with h | h <;> linarith
    exact smul_le_smul_of_nonneg_left (OrderHomClass.mono cConvToBConv hφψ) hcoeff

/-- Evaluation of `oscBorelTestOp`. -/
@[simp, grind =]
theorem oscBorelTestOp_apply (m : ℕ) (φ : CConv) :
    oscBorelTestOp m φ = (1 + (-1 : ℝ) ^ m) • cConvToBConv φ := by rfl

/-- The sequence `oscBorelTestOp` fails classical Boyanov–Veselinov convergence even at `φ_0 = 1`.
-/
theorem oscBorelTestOp_norm_sub_zero (m : ℕ) :
    ‖oscBorelTestOp m (expTestFun 0) - expTestFunB 0‖ = 1 := by
  have hsub : oscBorelTestOp m (expTestFun 0) - expTestFunB 0 = (-1 : ℝ) ^ m • expTestFunB 0 := by
    rw [oscBorelTestOp_apply, expTestFunB_eq_cConvToBConv, add_smul, one_smul, add_sub_cancel_left]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    norm_expTestFunB]

/-- Every `φ ∈ C_*[0, ∞)` is approximated by `oscBorelTestOp` in the Borel Korovkin sense,
confirming joint satisfiability and non-vacuity of `tendsto_borel_korovkin` and
`tendsto_powerSeries_korovkin`. -/
theorem tendsto_borel_oscBorelTestOp (φ : CConv) :
    Tendsto
      (fun y : ℝ ↦
        Real.exp (-y) *
          ‖∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) • (oscBorelTestOp m φ - cConvToBConv φ)‖)
      atTop (𝓝 0) := by
  refine tendsto_borel_korovkin oscBorelTestOp ?_ ?_ φ
  · intro y _
    have hle :
        ∀ m : ℕ,
          ‖oscBorelTestOp m (expTestFun 0)‖ * (Nat.factorial m : ℝ)⁻¹ * y ^ m ≤
            2 * (y ^ m / (Nat.factorial m : ℝ)) := by
      intro m
      have hnorm : ‖oscBorelTestOp m (expTestFun 0)‖ ≤ 2 := by
        rw [oscBorelTestOp_apply, norm_smul, expTestFun_zero, cConvToBConv_one, norm_one, mul_one,
          Real.norm_eq_abs]
        rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> norm_num
      have hfac : 0 ≤ (Nat.factorial m : ℝ)⁻¹ * y ^ m := by positivity
      calc
        ‖oscBorelTestOp m (expTestFun 0)‖ * (Nat.factorial m : ℝ)⁻¹ * y ^ m
          = ‖oscBorelTestOp m (expTestFun 0)‖ * ((Nat.factorial m : ℝ)⁻¹ * y ^ m) := by ring
        _ ≤ 2 * ((Nat.factorial m : ℝ)⁻¹ * y ^ m) := mul_le_mul_of_nonneg_right hnorm hfac
        _ = 2 * (y ^ m / (Nat.factorial m : ℝ)) := by rw [div_eq_inv_mul]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
      ((Real.summable_pow_div_factorial y).mul_left 2)
  · intro ν _
    have hsum_eq :
        ∀ y : ℝ,
          (∑' m : ℕ,
            (y ^ m / (Nat.factorial m : ℝ)) •
              (oscBorelTestOp m (expTestFun ν) - expTestFunB ν)) =
            Real.exp (-y) • expTestFunB ν := by
      intro y
      have hterm :
          ∀ m : ℕ,
            (y ^ m / (Nat.factorial m : ℝ)) • (oscBorelTestOp m (expTestFun ν) - expTestFunB ν) =
              ((-y) ^ m / (Nat.factorial m : ℝ)) • expTestFunB ν := by
        intro m
        rw [oscBorelTestOp_apply, expTestFunB_eq_cConvToBConv, add_smul, one_smul,
          add_sub_cancel_left, smul_smul]
        congr 1
        rw [neg_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring
      simp_rw [hterm]
      have hs : Summable (fun m : ℕ ↦ (-y) ^ m / (Nat.factorial m : ℝ)) :=
        Real.summable_pow_div_factorial (-y)
      rw [(hs.hasSum.smul_const (expTestFunB ν)).tsum_eq]
      congr 1
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hnorm_eq :
        ∀ y : ℝ,
          Real.exp (-y) *
              ‖∑' m : ℕ,
                (y ^ m / (Nat.factorial m : ℝ)) •
                  (oscBorelTestOp m (expTestFun ν) - expTestFunB ν)‖ =
            Real.exp (-2 * y) := by
      intro y
      rw [hsum_eq y, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_expTestFunB,
        mul_one, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hnorm_eq]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))

end Papers.arxiv_2510_12568

end
