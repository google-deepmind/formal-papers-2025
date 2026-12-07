module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21730.ProximalAlgorithmsDefs
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2506_21730.ProximalAlgorithmsPL
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Accelerated Proximal-Gradient Convergence Rates under Strong Convexity (§4.3)

Formalization of Section 4.3 (Theorem 4.5 and Remark 4.6)
of Zepeng Wang and Juan Peypouquet, *Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping* (`arXiv:2506.21730v2`,
`2025-07-17`), verified under standard Lean axioms.

For a real Hilbert space `H`, a `μ`-strongly convex `L`-smooth function `f : H → ℝ` (`0 < μ`,
`0 < L`), and a proper, convex, lower semicontinuous extended-real regularizer `g : H → EReal`,
this module establishes:

* The strong-convexity linear convergence rate parameter
  `apmStrongRate μ L s = μ * min (s / 2) (s (1 - s L) / (1 + μ L s^2))` and its simplification
  `μ / (4 * L + μ)` at `s = 1 / (2 * L)`;
* Global linear convergence `F(y_k) - F^* ≤ (F(x_1) - F^*) / (1 + ρ) ^ (k - 1)` for `(APM)`
  whenever `α > 0`, `0 < s < 1 / L`, and `x_1 = y_1` (`apm_suboptimality_le_of_strongConvexOn`);
* Specialization to stepsize `s = 1 / (2 * L)` giving both the exact non-asymptotic bound and
  the asymptotic `O(1 / (1 + ρ) ^ k)` rate with `ρ = μ / (4 * L + μ)`
  (`apm_suboptimality_le_at_half_inv_L`, `apm_suboptimality_isBigO_at_half_inv_L`);
* A genuinely nonsmooth two-dimensional composite witness on `EuclideanSpace ℝ (Fin 2)` jointly
  realizing the strong-convexity linear rate and subdifferential Polyak–Łojasiewicz `o(1 / k ^ 2)`
  rate (`exists_nonsmooth_apm_finTwo_witness`).

## Main declarations

* `Papers.arxiv_2506_21730.apmStrongRate`, `Papers.arxiv_2506_21730.apmStrongRate_def`,
  `Papers.arxiv_2506_21730.apmStrongRate_zero_mu`,
  `Papers.arxiv_2506_21730.apmStrongRate_zero_step`,
  `Papers.arxiv_2506_21730.apmStrongRate_pos`,
  `Papers.arxiv_2506_21730.apmStrongRate_toNNReal_one_div_two_mul`: linear rate parameter and
  basic properties.
* `Papers.arxiv_2506_21730.apm_suboptimality_le_of_strongConvexOn`: global linear convergence
  for `(APM)` under `μ`-strong convexity and `L`-smoothness of `f`.
* `Papers.arxiv_2506_21730.apm_suboptimality_le_at_half_inv_L`,
  `Papers.arxiv_2506_21730.apm_suboptimality_isBigO_at_half_inv_L`: exact and asymptotic
  `O(1 / (1 + μ / (4 * L + μ)) ^ k)` bounds at `s = 1 / (2 * L)`.
* `Papers.arxiv_2506_21730.exists_nonsmooth_apm_finTwo_witness`: genuinely nonsmooth
  two-dimensional composite witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, `2025-07-17`,
Section 4.3, lines 779–832):

* Theorem 4.5 (lines 784–826): `Papers.arxiv_2506_21730.apmStrongRate`,
  `Papers.arxiv_2506_21730.apm_suboptimality_le_of_strongConvexOn`.
* Remark 4.6 (lines 829–831): `Papers.arxiv_2506_21730.apmStrongRate_toNNReal_one_div_two_mul`,
  `Papers.arxiv_2506_21730.apm_suboptimality_le_at_half_inv_L`,
  `Papers.arxiv_2506_21730.apm_suboptimality_isBigO_at_half_inv_L`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter Set Topology
open scoped Asymptotics NNReal RealInnerProductSpace

/-! ### Global linear convergence under strong convexity, `s = 1 / (2 L)` remark, and 2D witness -/

section StrongConvexityRates

/-- Linear rate parameter `ρ = μ * min (s / 2) (s (1 - s L) / (1 + μ L s^2))` of `(APM)` when
`f` is `μ`-strongly convex and `L`-smooth. -/
def apmStrongRate (μ L : ℝ) (s : ℝ≥0) : ℝ :=
  μ * min ((s : ℝ) / 2) ((s : ℝ) * (1 - (s : ℝ) * L) / (1 + μ * L * (s : ℝ) ^ 2))

/-- Defining formula for `Papers.arxiv_2506_21730.apmStrongRate`. -/
theorem apmStrongRate_def (μ L : ℝ) (s : ℝ≥0) :
    apmStrongRate μ L s =
      μ * min ((s : ℝ) / 2) ((s : ℝ) * (1 - (s : ℝ) * L) / (1 + μ * L * (s : ℝ) ^ 2)) := by
  unfold apmStrongRate
  rfl

@[simp, grind =]
theorem apmStrongRate_zero_mu (L : ℝ) (s : ℝ≥0) : apmStrongRate 0 L s = 0 := by
  simp [apmStrongRate_def]

@[simp, grind =]
theorem apmStrongRate_zero_step (μ L : ℝ) : apmStrongRate μ L 0 = 0 := by
  simp [apmStrongRate_def]

/-- Strict positivity of `apmStrongRate μ L s` for `0 < μ`, `0 < L`, and `0 < s < 1 / L`. -/
theorem apmStrongRate_pos {μ L : ℝ} {s : ℝ≥0} (hμ : 0 < μ) (hL : 0 < L) (hs : 0 < (s : ℝ))
    (hsL : (s : ℝ) < 1 / L) : 0 < apmStrongRate μ L s := by
  have hsL_mul : (s : ℝ) * L < 1 := (lt_div_iff₀ hL).1 hsL
  rw [apmStrongRate_def]
  exact mul_pos hμ (lt_min (by positivity) (div_pos (mul_pos hs (sub_pos.2 hsL_mul))
    (by positivity)))

/-- At stepsize `s = Real.toNNReal (1 / (2 * L))` (`0 ≤ μ`, `0 < L`), the linear rate parameter
simplifies to `apmStrongRate μ L s = μ / (4 * L + μ)`. -/
theorem apmStrongRate_toNNReal_one_div_two_mul {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    apmStrongRate μ L (Real.toNNReal (1 / (2 * L))) = μ / (4 * L + μ) := by
  rw [apmStrongRate_def, Real.coe_toNNReal _ (by positivity)]
  have hL_ne : L ≠ 0 := hL.ne'
  have h4Lμ_ne : 4 * L + μ ≠ 0 := (by linarith : 0 < 4 * L + μ).ne'
  have hbranch2 : 1 / (2 * L) * (1 - 1 / (2 * L) * L) / (1 + μ * L * (1 / (2 * L)) ^ 2) =
      1 / (4 * L + μ) := by field_simp; ring
  rw [show (1 / (2 * L)) / 2 = 1 / (4 * L) by ring, hbranch2,
    min_eq_right (one_div_le_one_div_of_le (by positivity) (by linarith))]
  ring

section HilbertStrongRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Global linear convergence of `(APM)` when `f` is `μ`-strongly convex (`0 < μ`) and `L`-smooth
(`0 < L`), `g` is proper, convex, and lower semicontinuous, `0 < α`, `0 < s < 1 / L`, `x_1 = y_1`,
and `g (x_1) ≠ ⊤`: for all `k ≥ 1`,
`F(y_k) - FStar ≤ (F(x_1) - FStar) / (1 + apmStrongRate μ L s) ^ (k - 1)`. -/
theorem apm_suboptimality_le_of_strongConvexOn {α μ L FStar : ℝ} {s : ℝ≥0} {f : H → ℝ}
    {g : H → EReal} {x y : ℕ → H} {xStar : H} (hf_sc : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z)
    (hFStar : FStar = TauCeti.compositeObj f g xStar)
    (hα : 0 < α) (hs : 0 < (s : ℝ)) (hsL : (s : ℝ) < 1 / L) (hseq : IsAPMSeq α s f g x y)
    (hxy1 : x 1 = y 1) (hx1 : g (x 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (y k) - FStar ≤
      (TauCeti.compositeObj f g (x 1) - FStar) / (1 + apmStrongRate μ L s) ^ (k - 1) := by
  have hs_nn : 0 < s := NNReal.coe_pos.1 hs
  have hy1 : g (y 1) ≠ ⊤ := hxy1 ▸ hx1
  obtain ⟨z₀, hz₀⟩ := hg_prop.exists_ne_top
  have hxStar_top : g xStar ≠ ⊤ := fun htop ↦ hz₀ <| TauCeti.erealCompositeObj_eq_top_iff.1 <|
    top_le_iff.1 (TauCeti.erealCompositeObj_eq_top_iff.2 htop ▸ hmin z₀)
  set ρ := apmStrongRate μ L s
  have hρ_pos : 0 < ρ := apmStrongRate_pos hμ hL hs hsL
  have h1ρ : 0 < 1 + ρ := by linarith
  have hρ_le1 : ρ ≤ μ * (s : ℝ) / 2 := by
    rw [show ρ = apmStrongRate μ L s from rfl, apmStrongRate_def]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le).trans_eq (mul_div_assoc _ _ _).symm
  have hρ_le2 : ρ ≤ μ * ((s : ℝ) * (1 - (s : ℝ) * L) / (1 + μ * L * (s : ℝ) ^ 2)) := by
    rw [show ρ = apmStrongRate μ L s from rfl, apmStrongRate_def]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le
  have hone_step : ∀ j : ℕ, 1 ≤ j →
      (1 + ρ) * apmEnergy s FStar f g x y (j + 1) ≤ apmEnergy s FStar f g x y j := by
    intro j hj1
    have hj_pos : (0 : ℝ) < j :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj1))
    set G := TauCeti.gradMapping (gradient f) g s (x j)
    set φj := x j - y j
    have hratio_le : ((j : ℝ) / ((j : ℝ) + α)) ^ 2 ≤ 1 := by
      have hdiv_le : (j : ℝ) / ((j : ℝ) + α) ≤ 1 := (div_le_one (add_pos hj_pos hα)).2 (by linarith)
      have hdiv_nn : 0 ≤ (j : ℝ) / ((j : ℝ) + α) := by positivity
      nlinarith
    have hkin_ub : (1 / 2) * ‖x (j + 1) - y (j + 1)‖ ^ 2 ≤ ‖φj‖ ^ 2 + (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
      rw [apm_x_sub_y_succ hseq hj1, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) / ((j : ℝ) + α)), mul_pow]
      have hp := parallelogram_law_with_norm ℝ φj ((s : ℝ) • G)
      have hsG : ‖(s : ℝ) • G‖ ^ 2 = (s : ℝ) ^ 2 * ‖G‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
      rw [hsG] at hp
      linarith [mul_le_mul_of_nonneg_right hratio_le (sq_nonneg ‖φj - (s : ℝ) • G‖),
        sq_nonneg ‖φj + (s : ℝ) • G‖]
    have hstar_desc := compositeObj_sub_smul_gradMapping_le_of_strongConvexOn hf_sc hf_sm hg_prop
      hg_conv hg_lsc hs_nn (x j) hxStar_top
    rw [← hseq.y_succ hj1, ← hFStar] at hstar_desc
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hyoung : ⟪G, x j - xStar⟫ - μ / 2 * ‖x j - xStar‖ ^ 2 ≤ 1 / (2 * μ) * ‖G‖ ^ 2 := by
      have halg : 1 / (2 * μ) * ‖G‖ ^ 2 + μ / 2 * ‖x j - xStar‖ ^ 2 - ‖G‖ * ‖x j - xStar‖ =
          1 / (2 * μ) * (‖G‖ - μ * ‖x j - xStar‖) ^ 2 := by field_simp; ring
      linarith [real_inner_le_norm G (x j - xStar),
        mul_nonneg (by positivity : 0 ≤ 1 / (2 * μ)) (sq_nonneg (‖G‖ - μ * ‖x j - xStar‖))]
    have hEj1_ub : apmEnergy s FStar f g x y (j + 1) ≤
        ‖φj‖ ^ 2 + ((s : ℝ) / (2 * μ)) * (1 + μ * L * (s : ℝ) ^ 2) * ‖G‖ ^ 2 := by
      rw [apmEnergy_def]
      have hsF := mul_le_mul_of_nonneg_left (by linarith : TauCeti.compositeObj f g (y (j + 1)) -
        FStar ≤ (1 / (2 * μ) - (s : ℝ) * (2 - (s : ℝ) * L) / 2) * ‖G‖ ^ 2) hs.le
      have hcoeff : (s : ℝ) ^ 2 + (s : ℝ) * (1 / (2 * μ) - (s : ℝ) * (2 - (s : ℝ) * L) / 2) =
          ((s : ℝ) / (2 * μ)) * (1 + μ * L * (s : ℝ) ^ 2) := by field_simp; ring
      nlinarith
    have hyj_desc := compositeObj_sub_smul_gradMapping_le_of_strongConvexOn hf_sc hf_sm hg_prop
      hg_conv hg_lsc hs_nn (x j) (apply_apm_y_ne_top hseq hg_prop hg_conv hg_lsc hs_nn hy1 hj1)
    rw [← hseq.y_succ hj1] at hyj_desc
    have hs_yj := mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.2 (by linarith : TauCeti.compositeObj f g (y (j + 1)) ≤
        TauCeti.compositeObj f g (y j) +
          (⟪G, φj⟫ - (s : ℝ) * (2 - (s : ℝ) * L) / 2 * ‖G‖ ^ 2 - μ / 2 * ‖φj‖ ^ 2))) hs.le
    have hdrop_kin : 0 ≤ (α / (j : ℝ)) * (1 + α / (2 * (j : ℝ))) * ‖x (j + 1) - y (j + 1)‖ ^ 2 :=
      by positivity
    have hdiff_ub : apmEnergy s FStar f g x y (j + 1) - apmEnergy s FStar f g x y j ≤
        -(μ * (s : ℝ) / 2) * ‖φj‖ ^ 2 - ((s : ℝ) ^ 2 * (1 - (s : ℝ) * L) / 2) * ‖G‖ ^ 2 := by
      nlinarith [apmEnergy_succ_sub_eq (FStar := FStar) hα hseq hj1]
    have hρ_G : ρ * (((s : ℝ) / (2 * μ)) * (1 + μ * L * (s : ℝ) ^ 2)) ≤
        (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) / 2 := by
      have hm := mul_le_mul_of_nonneg_right hρ_le2
        (by positivity : 0 ≤ ((s : ℝ) / (2 * μ)) * (1 + μ * L * (s : ℝ) ^ 2))
      have hden_ne : 1 + μ * L * (s : ℝ) ^ 2 ≠ 0 := by positivity
      have hrhs : μ * ((s : ℝ) * (1 - (s : ℝ) * L) / (1 + μ * L * (s : ℝ) ^ 2)) *
          (((s : ℝ) / (2 * μ)) * (1 + μ * L * (s : ℝ) ^ 2)) =
          (s : ℝ) ^ 2 * (1 - (s : ℝ) * L) / 2 := by field_simp
      rwa [hrhs] at hm
    nlinarith [mul_le_mul_of_nonneg_right hρ_le1 (sq_nonneg ‖φj‖),
      mul_le_mul_of_nonneg_left hEj1_ub hρ_pos.le, sq_nonneg ‖G‖]
  have hEk_le : apmEnergy s FStar f g x y k ≤ apmEnergy s FStar f g x y 1 / (1 + ρ) ^ (k - 1) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ j hj1 ih =>
      exact ((le_div_iff₀ h1ρ).2 (by linarith [hone_step j hj1])).trans <|
        (div_le_div_of_nonneg_right ih h1ρ.le).trans_eq <| by
          rw [div_div, ← pow_succ, show j - 1 + 1 = j by omega]; rfl
  have hE1 : apmEnergy s FStar f g x y 1 = (s : ℝ) * (TauCeti.compositeObj f g (x 1) - FStar) := by
    rw [apmEnergy_of_eq s FStar f g hxy1, hxy1]
  have hlow : (s : ℝ) * (TauCeti.compositeObj f g (y k) - FStar) ≤ apmEnergy s FStar f g x y k := by
    rw [apmEnergy_def]; linarith [sq_nonneg ‖x k - y k‖]
  rw [hE1, mul_div_assoc] at hEk_le
  exact le_of_mul_le_mul_left (hlow.trans hEk_le) hs

/-- Specialization of strong-convexity linear convergence to stepsize
`s = Real.toNNReal (1 / (2 * L))` (`0 < L`): `apmStrongRate μ L s = μ / (4 * L + μ)` and
`F(y_k) - FStar ≤ (F(x_1) - FStar) / (1 + μ / (4 * L + μ)) ^ (k - 1)` for all `k ≥ 1`. -/
theorem apm_suboptimality_le_at_half_inv_L {α μ L FStar : ℝ} {f : H → ℝ} {g : H → EReal}
    {x y : ℕ → H} {xStar : H} (hf_sc : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z)
    (hFStar : FStar = TauCeti.compositeObj f g xStar) (hα : 0 < α)
    (hseq : IsAPMSeq α (Real.toNNReal (1 / (2 * L))) f g x y)
    (hxy1 : x 1 = y 1) (hx1 : g (x 1) ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    apmStrongRate μ L (Real.toNNReal (1 / (2 * L))) = μ / (4 * L + μ) ∧
      TauCeti.compositeObj f g (y k) - FStar ≤
        (TauCeti.compositeObj f g (x 1) - FStar) / (1 + μ / (4 * L + μ)) ^ (k - 1) := by
  set s := Real.toNNReal (1 / (2 * L))
  have hs_coe : (s : ℝ) = 1 / (2 * L) := Real.coe_toNNReal _ (by positivity)
  have hs_pos : 0 < (s : ℝ) := by rw [hs_coe]; positivity
  have hsL : (s : ℝ) < 1 / L := by rw [hs_coe, one_div_lt_one_div (by positivity) hL]; linarith
  have hrate := apmStrongRate_toNNReal_one_div_two_mul hμ.le hL
  exact ⟨hrate, hrate ▸ apm_suboptimality_le_of_strongConvexOn hf_sc hμ hf_sm hL hg_prop hg_conv
    hg_lsc hmin hFStar hα hs_pos hsL hseq hxy1 hx1 hk⟩

/-- Asymptotic `O(1 / (1 + ρ) ^ k)` linear convergence rate at stepsize `s = 1 / (2 * L)` with
`ρ = μ / (4 * L + μ)` for any `α > 0`. -/
theorem apm_suboptimality_isBigO_at_half_inv_L {α μ L FStar : ℝ} {f : H → ℝ} {g : H → EReal}
    {x y : ℕ → H} {xStar : H} (hf_sc : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hf_sm : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hmin : ∀ z : H, TauCeti.erealCompositeObj f g xStar ≤ TauCeti.erealCompositeObj f g z)
    (hFStar : FStar = TauCeti.compositeObj f g xStar) (hα : 0 < α)
    (hseq : IsAPMSeq α (Real.toNNReal (1 / (2 * L))) f g x y)
    (hxy1 : x 1 = y 1) (hx1 : g (x 1) ≠ ⊤) :
    (fun k : ℕ ↦ TauCeti.compositeObj f g (y k) - FStar) =O[Filter.atTop]
      (fun k : ℕ ↦ 1 / (1 + μ / (4 * L + μ)) ^ k) := by
  set s := Real.toNNReal (1 / (2 * L))
  have hs_coe : (s : ℝ) = 1 / (2 * L) := Real.coe_toNNReal _ (by positivity)
  have hs_nn : 0 < s := NNReal.coe_pos.1 (by rw [hs_coe]; positivity)
  obtain ⟨z₀, hz₀⟩ := hg_prop.exists_ne_top
  have hxStar_top : g xStar ≠ ⊤ := fun htop ↦ hz₀ <| TauCeti.erealCompositeObj_eq_top_iff.1 <|
    top_le_iff.1 (TauCeti.erealCompositeObj_eq_top_iff.2 htop ▸ hmin z₀)
  set ρ := μ / (4 * L + μ)
  have hρ_pos : 0 < ρ := by positivity
  have h1ρ : 0 < 1 + ρ := by linarith
  refine Asymptotics.IsBigO.of_bound ((1 + ρ) * (TauCeti.compositeObj f g (x 1) - FStar)) ?_
  refine Filter.eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
  have hyk_top : g (y k) ≠ ⊤ :=
    apply_apm_y_ne_top hseq hg_prop hg_conv hg_lsc hs_nn (hxy1 ▸ hx1) hk
  have hsub_nn : 0 ≤ TauCeti.compositeObj f g (y k) - FStar := by
    have hle := hmin (y k)
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot xStar) hxStar_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hg_prop.ne_bot (y k)) hyk_top,
      EReal.coe_le_coe_iff] at hle
    linarith
  have hub := (apm_suboptimality_le_at_half_inv_L hf_sc hμ hf_sm hL hg_prop hg_conv hg_lsc hmin
    hFStar hα hseq hxy1 hx1 hk).2
  rw [Real.norm_of_nonneg hsub_nn, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 + ρ) ^ k)]
  have hpow : (1 + ρ) ^ k = (1 + ρ) ^ (k - 1) * (1 + ρ) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hrhs : (TauCeti.compositeObj f g (x 1) - FStar) / (1 + ρ) ^ (k - 1) =
      ((1 + ρ) * (TauCeti.compositeObj f g (x 1) - FStar)) * (1 / (1 + ρ) ^ k) := by
    rw [hpow, mul_one_div, mul_comm (1 + ρ), mul_div_mul_right _ _ h1ρ.ne']
  exact hub.trans_eq hrhs

end HilbertStrongRates

/-! ### Genuinely nonsmooth two-dimensional composite witness on `EuclideanSpace ℝ (Fin 2)` -/

private lemma not_differentiableAt_norm_finTwo_zero :
    ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0 := by
  intro hd
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hpath : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
  have hf0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖)
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0) ((0 : ℝ) • e₀) := by
    simpa only [zero_smul] using hd.hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hfn : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) ∘ fun t : ℝ ↦ t • e₀) = abs := by
    ext t; simp [Function.comp_apply, norm_smul, Real.norm_eq_abs, he₀_norm]
  rw [hfn] at hcomp
  set L₀ := (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0) e₀
  have hneg_comp : HasDerivAt (abs : ℝ → ℝ) (L₀ * (-1)) 0 := by
    have hn : HasDerivAt (fun t : ℝ ↦ -t) (-1) (0 : ℝ) := hasDerivAt_neg (0 : ℝ)
    have hc0 : HasDerivAt (abs : ℝ → ℝ) L₀ (-(0 : ℝ)) := by simpa using hcomp
    have hcn := hc0.comp (0 : ℝ) hn
    have heven : ((abs : ℝ → ℝ) ∘ fun t : ℝ ↦ -t) = abs := by ext t; exact abs_neg t
    rwa [heven] at hcn
  have hL0 : L₀ = 0 := by linarith [hcomp.unique hneg_comp]
  have hpos_id : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun x (hx : 0 ≤ x) ↦ abs_of_nonneg hx) abs_zero
  have hL1 : L₀ = 1 :=
    (hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (hpos_id.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  linarith

private lemma anisotropic_finTwo_smooth_strong :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2) * (z 0) ^ 2 + (z 1) ^ 2
    StrongConvexOn Set.univ 1 f ∧ TauCeti.HasLipschitzGrad 2 f (gradient f) := by
  intro f
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hshift : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z - 1 / 2 * ‖z‖ ^ 2) =
        fun z ↦ (1 / 2) * (z 1) ^ 2 := by
      ext z; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp only [f]; ring
    rw [hshift]
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hident : a * (1 / 2 * (u 1) ^ 2) + b * (1 / 2 * (v 1) ^ 2) -
        1 / 2 * ((a • u + b • v) 1) ^ 2 = 1 / 2 * a * b * (u 1 - v 1) ^ 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]; ring
    linarith [show 0 ≤ 1 / 2 * a * b * (u 1 - v 1) ^ 2 by positivity]
  let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ !₂[z 0, 2 * z 1]
  have hf_sm_gf : TauCeti.HasLipschitzGrad 2 f gf := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun z ↦ ?_, fun u v ↦ ?_⟩
    · let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[1, 0])
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[0, 1])
      have hp0_val : ∀ w : EuclideanSpace ℝ (Fin 2), p0 w = w 0 := fun w ↦ by
        simp [p0, PiLp.inner_apply, Fin.sum_univ_two]
      have hp1_val : ∀ w : EuclideanSpace ℝ (Fin 2), p1 w = w 1 := fun w ↦ by
        simp [p1, PiLp.inner_apply, Fin.sum_univ_two]
      have hf_p : f = fun w ↦ (1 / 2) * (p0 w * p0 w) + p1 w * p1 w := by
        ext w; simp only [f, hp0_val, hp1_val]; ring
      rw [hf_p]
      have hd0 := ((p0.hasFDerivAt (x := z)).mul (p0.hasFDerivAt (x := z))).const_mul (1 / 2 : ℝ)
      have hd1 := (p1.hasFDerivAt (x := z)).mul (p1.hasFDerivAt (x := z))
      refine (hd0.add hd1).congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, hp0_val, hp1_val, smul_eq_mul, innerSL_apply_apply, gf,
        PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [gf, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  have hgf_eq : gradient f = gf := funext fun z ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((hf_sm_gf.hasFDerivAt z).congr_fderiv (by ext; simp))).gradient
  exact ⟨hf_sc, hgf_eq.symm ▸ hf_sm_gf⟩

/-- Nonsmooth composite witness on `EuclideanSpace ℝ (Fin 2)`: anisotropic smooth objective
`f(z) = (1 / 2) * (z 0) ^ 2 + (z 1) ^ 2` (`μ = 1`, `L = 2`) and Euclidean norm regularizer
`g(z) = (‖z‖ : EReal)` (non-differentiable at `0`, proper, convex epigraph, lower semicontinuous,
with unique composite minimizer `xStar = 0` and `FStar = 0`) jointly satisfy all hypotheses and
convergence guarantees of `(APM)` from `y₁ = !₂[1, 1] ≠ 0` at `α = 1`, `s = 1 / 4`. -/
theorem exists_nonsmooth_apm_finTwo_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2) * (z 0) ^ 2 + (z 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (‖z‖ : EReal)
    let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let s : ℝ≥0 := Real.toNNReal (1 / (2 * 2))
    let x := apmX 1 s f g y₁
    let y := apmY 1 s f g y₁
    y₁ ≠ 0 ∧
      ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0 ∧
      StrongConvexOn Set.univ 1 f ∧
      TauCeti.HasLipschitzGrad 2 f (gradient f) ∧
      TauCeti.IsProper g ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} ∧
      LowerSemicontinuous g ∧
      (∀ z, TauCeti.erealCompositeObj f g 0 ≤ TauCeti.erealCompositeObj f g z) ∧
      (∀ z, (∀ w, TauCeti.erealCompositeObj f g z ≤ TauCeti.erealCompositeObj f g w) → z = 0) ∧
      TauCeti.compositeObj f g 0 = 0 ∧
      IsSubdiffPolyakLojasiewicz 1 0 (TauCeti.erealCompositeObj f g) ∧
      IsAPMSeq 1 s f g x y ∧
      (∀ k ≥ 1, TauCeti.compositeObj f g (y k) ≤
        TauCeti.compositeObj f g y₁ / (1 + (1 : ℝ) / 9) ^ (k - 1)) ∧
      ((fun k : ℕ ↦ TauCeti.compositeObj f g (y (k + 1))) =o[Filter.atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 : ℝ))) := by
  intro f g y₁ s x y
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by
    have hc : y₁ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h0
    simp [y₁] at hc
  obtain ⟨hf_sc, hf_sm⟩ := anisotropic_finTwo_smooth_strong
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ p.2} :=
    fun p hp q hq a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, g, EReal.coe_le_coe_iff] at hp hq ⊢
      calc ‖a • p.1 + b • q.1‖
          ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
        _ = a * ‖p.1‖ + b * ‖q.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * p.2 + b * q.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hF0 : TauCeti.compositeObj f g 0 = 0 := by simp [f, g]
  have hmin0 : ∀ z, TauCeti.erealCompositeObj f g 0 ≤ TauCeti.erealCompositeObj f g z := fun z ↦ by
    simp only [g, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff, f, PiLp.zero_apply,
      norm_zero, mul_zero, zero_pow two_ne_zero, add_zero]
    positivity
  have huniq0 : ∀ z,
      (∀ w, TauCeti.erealCompositeObj f g z ≤ TauCeti.erealCompositeObj f g w) → z = 0 := by
    intro z hz
    have hz0 := hz 0
    simp only [g, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff, f, PiLp.zero_apply,
      norm_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hz0
    exact norm_le_zero_iff.1 (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
  have hPL : IsSubdiffPolyakLojasiewicz 1 0 (TauCeti.erealCompositeObj f g) :=
    isSubdiffPolyakLojasiewicz_erealCompositeObj_of_strongConvexOn hf_sc one_pos hg_prop hg_conv
      hmin0 hF0.symm
  have hseq : IsAPMSeq 1 s f g x y := isAPMSeq_apmX_apmY 1 s f g y₁
  have hx1_eq : x 1 = y₁ := apmX_one 1 s f g y₁
  have hxy1 : x 1 = y 1 := hx1_eq.trans (apmY_one 1 s f g y₁).symm
  have hs_coe : (s : ℝ) = 1 / 4 := by
    dsimp only [s]; rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
  have hs_pos : 0 < (s : ℝ) := by rw [hs_coe]; norm_num
  have hsL : (s : ℝ) < 1 / 2 := by rw [hs_coe]; norm_num
  refine ⟨hy₁_ne, not_differentiableAt_norm_finTwo_zero, hf_sc, hf_sm, hg_prop, hg_conv, hg_lsc,
    hmin0, huniq0, hF0, hPL, hseq, fun k hk ↦ ?_, ?_⟩
  · have hlin := (apm_suboptimality_le_at_half_inv_L hf_sc one_pos hf_sm two_pos hg_prop hg_conv
      hg_lsc hmin0 hF0.symm one_pos hseq hxy1 (EReal.coe_ne_top _) hk).2
    rw [sub_zero, sub_zero, hx1_eq, show (1 : ℝ) / (4 * 2 + 1) = 1 / 9 by norm_num] at hlin
    exact hlin
  · have hlo := apm_suboptimality_isLittleO_of_isSubdiffPL
      (strongConvexOn_zero.1 (hf_sc.mono zero_le_one)) hf_sm two_pos hg_prop hg_conv hg_lsc hPL
      one_pos hs_pos hsL hseq (EReal.coe_ne_top _)
    simpa only [sub_zero, mul_one] using hlo

end StrongConvexityRates

end Papers.arxiv_2506_21730

end
