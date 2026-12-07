module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2506_15274.Defs
public import Papers.arxiv_2506_15274.RandomZetaPartials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Random Euler Product Limit, Moment Lemma 2.1, and Second-Moment Identities

This module completes the formalization of Section 2 and the random-model identities (3.2)–(3.3)
of Section 3 of Bera–Malavika (*Metric Poissonian pair correlation and additive energy*,
`arXiv:2506.15274v2`), building on and publicly re-exporting
`Papers.arxiv_2506_15274.RandomZetaPartials`:

- **Random zeta limit $\zeta_X(\sigma)$**: `zetaX` as the $L^2(\mathbb{T}^{\infty})$ limit of
  `zetaXPartial σ M` (`tendsto_eLpNorm_zetaXPartial_zetaX`).
- **Moment Lemma 2.1 for $\zeta_X(\sigma)$**: `memLp_zetaX_rpow`, `integral_norm_zetaX_rpow_le`,
  `log_integral_norm_zetaX_rpow_le`, and `integral_norm_zetaX_pow_le` for `1/2 < σ < 3/4` and
  `l ≥ 4`.
- **Random-zeta GCD-sum identities (3.2)–(3.3)**: `integral_norm_sq_randomDirichlet_mul_zetaX`,
  `integral_norm_sq_randomDirichlet_mul_zetaX_le`, and
  `integral_norm_sq_randomDirichlet_mul_zetaX_bound`.

## Main declarations

- `Papers.arxiv_2506_15274.zetaX`, `Papers.arxiv_2506_15274.tendsto_eLpNorm_zetaXPartial_zetaX`.
- `Papers.arxiv_2506_15274.memLp_zetaX_rpow`,
  `Papers.arxiv_2506_15274.integral_norm_zetaX_rpow_le`,
  `Papers.arxiv_2506_15274.log_integral_norm_zetaX_rpow_le`,
  `Papers.arxiv_2506_15274.integral_norm_zetaX_pow_le`.
- `Papers.arxiv_2506_15274.integral_norm_sq_randomDirichlet_mul_zetaX`,
  `Papers.arxiv_2506_15274.integral_norm_sq_randomDirichlet_mul_zetaX_le`,
  `Papers.arxiv_2506_15274.integral_norm_sq_randomDirichlet_mul_zetaX_bound`.
- Re-exported via `public import` from `RandomZetaPartials`: `pointwise_exp_cos_ge_inv`,
  `integral_inv_one_add_sq_sub_two_cos_rpow_le`, `integral_inv_one_add_sq_sub_two_cos_pow_le`,
  `besselI_zero_le_exp`, `log_besselI_zero_le`, `log_inv_one_sub_two_rpow_le`,
  `riemannZeta_two_mul_le`, `randomDirichlet`, `integral_norm_sq_randomDirichlet`,
  `integral_norm_four_randomDirichlet`, `zetaXPartial`, `integral_norm_zetaXPartial_rpow_le`.

## Source correspondence

- Section 2 (`MPPC_and_additive_energy.tex`, lines 165–276):
  - Lemma 2.1 (lines 184–187): `memLp_zetaX_rpow`, `integral_norm_zetaX_rpow_le`,
    `log_integral_norm_zetaX_rpow_le`, `integral_norm_zetaX_pow_le`.
- Section 3 (`MPPC_and_additive_energy.tex`, lines 278–358):
  `integral_norm_sq_randomDirichlet_mul_zetaX`, `integral_norm_sq_randomDirichlet_mul_zetaX_le`,
  `integral_norm_sq_randomDirichlet_mul_zetaX_bound`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2506_15274

/-! ### 1. The $L^2$ Limit $\zeta_X(\sigma)$, Moment Lemma 2.1, and Identities (3.2)–(3.3) -/

private noncomputable def smoothProd (M : ℕ) (e : Fin M → ℕ) : ℕ :=
  ∏ j : Fin M, SteinhausMultiplicative.nthPrime j.1 ^ e j

private lemma smoothProd_pos (M : ℕ) (e : Fin M → ℕ) : 0 < smoothProd M e :=
  Finset.prod_pos fun j _ ↦ pow_pos (SteinhausMultiplicative.prime_nthPrime j.1).pos _

private lemma smoothProd_factorization (M : ℕ) (e : Fin M → ℕ) (k : ℕ) :
    (smoothProd M e).factorization (SteinhausMultiplicative.nthPrime k) =
      if hk : k < M then e ⟨k, hk⟩ else 0 := by
  rw [smoothProd, Nat.factorization_prod_apply fun j _ ↦
    pow_ne_zero _ (SteinhausMultiplicative.prime_nthPrime j.1).ne_zero]
  have hterm : ∀ j : Fin M,
      (SteinhausMultiplicative.nthPrime j.1 ^ e j).factorization
        (SteinhausMultiplicative.nthPrime k) = if j.1 = k then e j else 0 := fun j ↦ by
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (SteinhausMultiplicative.prime_nthPrime j.1).factorization, Finsupp.single_apply]
    by_cases hjk : j.1 = k
    · simp [hjk]
    · simp [hjk, SteinhausMultiplicative.nthPrime_strictMono.injective.ne hjk]
  simp_rw [hterm]
  by_cases hk : k < M
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; simp [Fin.val_ne_of_ne hj]
    · simp
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le j.2 (not_lt.mp hk))]

private lemma smoothProd_injective (M : ℕ) : Function.Injective (smoothProd M) := by
  intro e₁ e₂ h
  ext j
  have hf := congrArg (fun n : ℕ ↦ n.factorization (SteinhausMultiplicative.nthPrime j.1)) h
  simpa [smoothProd_factorization, j.2] using hf

private lemma smoothProd_add (M : ℕ) (e₁ e₂ : Fin M → ℕ) :
    smoothProd M (e₁ + e₂) = smoothProd M e₁ * smoothProd M e₂ := by
  simp only [smoothProd, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma smoothProd_steinhausChar_coe (M : ℕ) (e : Fin M → ℕ) (z : ℕ → Circle) :
    (SteinhausMultiplicative.steinhausChar (smoothProd M e) z : ℂ) =
      ∏ j : Fin M, (z j.1 : ℂ) ^ e j := by
  unfold smoothProd
  have hprod : ∀ s : Finset (Fin M),
      (SteinhausMultiplicative.steinhausChar
        (∏ j ∈ s, SteinhausMultiplicative.nthPrime j.1 ^ e j) z : ℂ) =
        ∏ j ∈ s, (z j.1 : ℂ) ^ e j := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [SteinhausMultiplicative.steinhausChar_one]
    | insert a s ha ih =>
      have ha_ne : SteinhausMultiplicative.nthPrime a.1 ^ e a ≠ 0 :=
        pow_ne_zero _ (SteinhausMultiplicative.prime_nthPrime a.1).ne_zero
      have hs_ne : (∏ j ∈ s, SteinhausMultiplicative.nthPrime j.1 ^ e j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦
          pow_ne_zero _ (SteinhausMultiplicative.prime_nthPrime j.1).ne_zero
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        SteinhausMultiplicative.steinhausChar_mul ha_ne hs_ne, PontryaginDual.mul_apply,
        Circle.coe_mul, ih, SteinhausMultiplicative.steinhausChar_pow, PontryaginDual.pow_apply,
        SteinhausMultiplicative.steinhausChar_nthPrime_apply, Circle.coe_pow]
  exact hprod Finset.univ

private lemma smoothProd_rpow (M : ℕ) (e : Fin M → ℕ) (r : ℝ) :
    (smoothProd M e : ℝ) ^ r =
      ∏ j : Fin M, (SteinhausMultiplicative.nthPrime j.1 : ℝ) ^ ((e j : ℝ) * r) := by
  rw [smoothProd, Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [finset_prod_rpow _ _ (fun j _ ↦ by positivity) _]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]

private lemma exists_smoothProd_of_prime_bound {M a : ℕ} (ha : 1 ≤ a)
    (hbound : ∀ k ≥ M, SteinhausMultiplicative.primeExpFinsupp a k = 0) :
    ∃ e : Fin M → ℕ, a = smoothProd M e := by
  let e : Fin M → ℕ := fun j ↦ a.factorization (SteinhausMultiplicative.nthPrime j.1)
  refine ⟨e, ?_⟩
  rw [← SteinhausMultiplicative.primeExpFinsupp_eq_iff ha (smoothProd_pos M e)]
  ext k
  rw [SteinhausMultiplicative.primeExpFinsupp_apply, SteinhausMultiplicative.primeExpFinsupp_apply,
    smoothProd_factorization]
  by_cases hk : k < M
  · simp [hk, e]
  · simp only [hk, ↓reduceDIte, Nat.cast_zero]
    rw [← SteinhausMultiplicative.primeExpFinsupp_apply, hbound k (not_lt.mp hk)]

private lemma gcd_smoothProd (M : ℕ) (e₁ e₂ : Fin M → ℕ) :
    Nat.gcd (smoothProd M e₁) (smoothProd M e₂) = smoothProd M (fun j ↦ min (e₁ j) (e₂ j)) := by
  have hg_pos : 1 ≤ Nat.gcd (smoothProd M e₁) (smoothProd M e₂) :=
    Nat.gcd_pos_of_pos_left _ (smoothProd_pos M e₁)
  rw [← SteinhausMultiplicative.primeExpFinsupp_eq_iff hg_pos (smoothProd_pos M _)]
  ext k
  simp only [SteinhausMultiplicative.primeExpFinsupp_apply]
  rw [Nat.factorization_gcd (smoothProd_pos M e₁).ne' (smoothProd_pos M e₂).ne',
    Finsupp.inf_apply, smoothProd_factorization, smoothProd_factorization, smoothProd_factorization]
  split_ifs <;> simp

private def polyBox (M E : ℕ) : Finset (Fin M → ℕ) :=
  Fintype.piFinset fun _ : Fin M ↦ Finset.range (E + 1)

private noncomputable def polyPartial (σ : ℝ) (M E : ℕ) (z : ℕ → Circle) : ℂ :=
  ∏ k ∈ Finset.range M, ∑ e ∈ Finset.range (E + 1),
    (z k : ℂ) ^ e / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ ((e : ℝ) * σ) : ℝ) : ℂ)

private lemma polyPartial_eq_sum (σ : ℝ) (M E : ℕ) (z : ℕ → Circle) :
    polyPartial σ M E z =
      ∑ e ∈ polyBox M E, (((smoothProd M e : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (SteinhausMultiplicative.steinhausChar (smoothProd M e) z : ℂ) := by
  rw [polyPartial, Finset.prod_range (fun k ↦ ∑ e ∈ Finset.range (E + 1),
      (z k : ℂ) ^ e / (((SteinhausMultiplicative.nthPrime k : ℝ) ^ ((e : ℝ) * σ) : ℝ) : ℂ)),
    ← Finset.sum_prod_piFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smoothProd_steinhausChar_coe, smoothProd_rpow]
  have hden : ((((∏ j : Fin M,
      (SteinhausMultiplicative.nthPrime j.1 : ℝ) ^ ((e j : ℝ) * (-σ))) : ℝ) : ℂ)) =
      ∏ j : Fin M, ((((SteinhausMultiplicative.nthPrime j.1 : ℝ) ^
        ((e j : ℝ) * σ) : ℝ) : ℂ))⁻¹ := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_neg, Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_inv]
  rw [hden, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm]

private lemma norm_polyPartial_le {σ : ℝ} (hσ : 0 < σ) (M E : ℕ) (z : ℕ → Circle) :
    ‖polyPartial σ M E z‖ ≤
      ∏ k ∈ Finset.range M, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ))⁻¹ := by
  rw [polyPartial, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  let r : ℝ := (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ)
  have hp2 : (2 : ℝ) ≤ SteinhausMultiplicative.nthPrime k := by
    exact_mod_cast SteinhausMultiplicative.two_le_nthPrime k
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    rw [show r = (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ) from rfl,
      Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by linarith) hσ)
  have hterm : ∀ e ∈ Finset.range (E + 1),
      ‖(z k : ℂ) ^ e /
          (((SteinhausMultiplicative.nthPrime k : ℝ) ^ ((e : ℝ) * σ) : ℝ) : ℂ)‖ =
        r ^ e := fun e _ ↦ by
    rw [norm_div, norm_pow, Circle.norm_coe, one_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), one_div, ← Real.rpow_natCast r e,
      ← Real.rpow_mul (by positivity), neg_mul, Real.rpow_neg (by positivity)]
    congr 1; ring_nf
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e he ↦ (hterm e he).le).trans ?_)
  rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  have h1 : 1 - r ^ (E + 1) ≤ 1 := by linarith [pow_nonneg hr_nonneg (E + 1)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hr_lt).le) h1

private lemma tendsto_polyPartial_zetaXPartial {σ : ℝ} (hσ : 0 < σ) (M : ℕ) (z : ℕ → Circle) :
    Tendsto (fun E ↦ polyPartial σ M E z) atTop (𝓝 (zetaXPartial σ M z)) := by
  rw [zetaXPartial_def]
  refine tendsto_finsetProd _ fun k _ ↦ ?_
  let u : ℂ := (z k : ℂ) / ((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ : ℝ)
  have hu_norm : ‖u‖ < 1 := by
    have hp2 : (2 : ℝ) ≤ SteinhausMultiplicative.nthPrime k := by
      exact_mod_cast SteinhausMultiplicative.two_le_nthPrime k
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.one_lt_rpow (by linarith) hσ
  have hgeom := ((hasSum_geometric_of_norm_lt_one hu_norm).tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  refine hgeom.congr fun E ↦ ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [Function.comp_apply, u]
  rw [div_pow, ← Complex.ofReal_pow,
    ← Real.rpow_natCast ((SteinhausMultiplicative.nthPrime k : ℝ) ^ σ) e,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm σ (e : ℝ)]

private lemma norm_zetaXPartial_le {σ : ℝ} (hσ : 0 < σ) (M : ℕ) (z : ℕ → Circle) :
    ‖zetaXPartial σ M z‖ ≤
      ∏ k ∈ Finset.range M, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ))⁻¹ :=
  le_of_tendsto ((tendsto_polyPartial_zetaXPartial hσ M z).norm)
    (Eventually.of_forall fun E ↦ norm_polyPartial_le hσ M E z)

private lemma memLp_continuous {F : (ℕ → Circle) → ℂ} (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p (TauCeti.haarProb (ℕ → Circle)) :=
  (isCompact_univ.exists_bound_of_continuousOn hF.continuousOn).elim fun C hC ↦
    MemLp.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun z ↦ hC z (Set.mem_univ z))

private def padZero {M₁ M₂ : ℕ} (e : Fin M₁ → ℕ) : Fin M₂ → ℕ :=
  fun j ↦ if hj : j.1 < M₁ then e ⟨j.1, hj⟩ else 0

private lemma padZero_injective {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    Function.Injective (padZero (M₁ := M₁) (M₂ := M₂)) := fun e₁ e₂ h ↦ by
  ext i; simpa [padZero, i.2] using congrFun h ⟨i.1, i.2.trans_le hM⟩

private lemma smoothProd_padZero {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (e : Fin M₁ → ℕ) :
    smoothProd M₂ (padZero e) = smoothProd M₁ e := by
  rw [← SteinhausMultiplicative.primeExpFinsupp_eq_iff (smoothProd_pos _ _) (smoothProd_pos _ _)]
  ext k
  simp only [SteinhausMultiplicative.primeExpFinsupp_apply, smoothProd_factorization, padZero]
  by_cases hk1 : k < M₁
  · have hk2 : k < M₂ := hk1.trans_le hM
    simp [hk1, hk2]
  · by_cases hk2 : k < M₂ <;> simp [hk1, hk2]

private lemma integral_norm_sq_zetaXPartial_sub_le {σ : ℝ} (hσ : 1 / 2 < σ) {M₁ M₂ : ℕ}
    (hM : M₁ ≤ M₂) :
    (∫ z : ℕ → Circle, ‖zetaXPartial σ M₂ z - zetaXPartial σ M₁ z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      ∑' n : ℕ, if SteinhausMultiplicative.nthPrime M₁ ≤ n then (n : ℝ) ^ (-(2 * σ)) else 0 := by
  have hσ0 : 0 < σ := by linarith
  let C₁ : ℝ := ∏ k ∈ Finset.range M₁, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ))⁻¹
  let C₂ : ℝ := ∏ k ∈ Finset.range M₂, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ))⁻¹
  have hint_E : ∀ E : ℕ,
      (∫ z : ℕ → Circle, ‖polyPartial σ M₂ E z - polyPartial σ M₁ E z‖ ^ 2
          ∂TauCeti.haarProb (ℕ → Circle)) ≤
        ∑' n : ℕ, if SteinhausMultiplicative.nthPrime M₁ ≤ n then (n : ℝ) ^ (-(2 * σ)) else 0 :=
    fun E ↦ by
      let Sdiff := polyBox M₂ E \ (polyBox M₁ E).image (padZero (M₂ := M₂))
      have himg_sub : (polyBox M₁ E).image (padZero (M₂ := M₂)) ⊆ polyBox M₂ E := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        simp only [polyBox, Fintype.mem_piFinset] at he' ⊢
        intro j; dsimp only [padZero]
        split_ifs
        · exact he' _
        · simp
      have hdiff_eq : ∀ z : ℕ → Circle,
          polyPartial σ M₂ E z - polyPartial σ M₁ E z =
            ∑ e ∈ Sdiff, (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (SteinhausMultiplicative.steinhausChar (smoothProd M₂ e) z : ℂ) := fun z ↦ by
        rw [polyPartial_eq_sum, polyPartial_eq_sum]
        have h1 : (∑ e ∈ polyBox M₁ E, (((smoothProd M₁ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (SteinhausMultiplicative.steinhausChar (smoothProd M₁ e) z : ℂ)) =
            ∑ e ∈ (polyBox M₁ E).image (padZero (M₂ := M₂)),
              (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
                (SteinhausMultiplicative.steinhausChar (smoothProd M₂ e) z : ℂ) := by
          rw [Finset.sum_image fun a _ b _ hab ↦ padZero_injective hM hab]
          refine Finset.sum_congr rfl fun e _ ↦ by rw [smoothProd_padZero hM e]
        rw [h1, ← Finset.sum_sdiff himg_sub, add_sub_cancel_right]
      have hL : (∫ z : ℕ → Circle, ‖polyPartial σ M₂ E z - polyPartial σ M₁ E z‖ ^ 2
            ∂TauCeti.haarProb (ℕ → Circle)) =
          (∑ e ∈ Sdiff, ∑ e' ∈ Sdiff,
            if smoothProd M₂ e = smoothProd M₂ e' then
              (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
                star (((smoothProd M₂ e' : ℝ) ^ (-σ) : ℝ) : ℂ)
            else 0).re := by
        simp_rw [hdiff_eq]
        exact integral_norm_sq_finset_sum_steinhaus Sdiff
          (fun e ↦ (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ)) (smoothProd M₂)
          fun e _ ↦ smoothProd_pos M₂ e
      have hsum_eq : (∑ e ∈ Sdiff, ∑ e' ∈ Sdiff,
            if smoothProd M₂ e = smoothProd M₂ e' then
              (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
                star (((smoothProd M₂ e' : ℝ) ^ (-σ) : ℝ) : ℂ)
            else 0).re =
          ∑ e ∈ Sdiff, (smoothProd M₂ e : ℝ) ^ (-(2 * σ)) := by
        have hc : (∑ e ∈ Sdiff, ∑ e' ∈ Sdiff,
              if smoothProd M₂ e = smoothProd M₂ e' then
                (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
                  star (((smoothProd M₂ e' : ℝ) ^ (-σ) : ℝ) : ℂ)
              else 0) =
            ((∑ e ∈ Sdiff, (smoothProd M₂ e : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have h1 : ∀ e' ∈ Sdiff,
              (if smoothProd M₂ e = smoothProd M₂ e' then
                (((smoothProd M₂ e : ℝ) ^ (-σ) : ℝ) : ℂ) *
                  star (((smoothProd M₂ e' : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) =
                if e' = e then (((smoothProd M₂ e : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) else 0 :=
            fun e' _ ↦ by
              by_cases hee : e' = e
              · subst hee
                have hmul : (smoothProd M₂ e' : ℝ) ^ (-σ) * (smoothProd M₂ e' : ℝ) ^ (-σ) =
                    (smoothProd M₂ e' : ℝ) ^ (-(2 * σ)) := by
                  rw [← Real.rpow_add (Nat.cast_pos.mpr (smoothProd_pos M₂ e'))]; congr 1; ring
                simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                  hmul]
              · have hne : smoothProd M₂ e ≠ smoothProd M₂ e' :=
                  fun h ↦ hee ((smoothProd_injective M₂ h).symm)
                simp [hne, hee]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
          simp [he]
        rw [hc, Complex.ofReal_re]
      have hge_pM : ∀ e ∈ Sdiff, SteinhausMultiplicative.nthPrime M₁ ≤ smoothProd M₂ e := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨he_box, he_nimg⟩
        have hex : ∃ j : Fin M₂, M₁ ≤ j.1 ∧ e j ≠ 0 := by
          by_contra hnone
          push Not at hnone
          refine he_nimg (Finset.mem_image.mpr ⟨fun i : Fin M₁ ↦ e ⟨i.1, i.2.trans_le hM⟩, ?_, ?_⟩)
          · simp only [polyBox, Fintype.mem_piFinset] at he_box ⊢
            intro i; exact he_box _
          · ext j; dsimp only [padZero]
            split_ifs with hj
            · rfl
            · exact (hnone j (not_lt.mp hj)).symm
        rcases hex with ⟨j, hjM, hje⟩
        have hdvd : SteinhausMultiplicative.nthPrime j.1 ∣ smoothProd M₂ e :=
          (dvd_pow_self _ hje).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        exact (SteinhausMultiplicative.nthPrime_strictMono.monotone hjM).trans
          (Nat.le_of_dvd (smoothProd_pos M₂ e) hdvd)
      let g : ℕ → ℝ := fun n ↦
        if SteinhausMultiplicative.nthPrime M₁ ≤ n then (n : ℝ) ^ (-(2 * σ)) else 0
      have hpow_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * σ))) :=
        ((Real.summable_nat_rpow_inv (p := 2 * σ)).mpr (by linarith)).congr fun n ↦ by
          rw [Real.rpow_neg (Nat.cast_nonneg n)]
      have hg_sum : Summable g :=
        hpow_sum.of_nonneg_of_le
          (fun n ↦ by dsimp only [g]; split_ifs <;> positivity)
          (fun n ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; positivity])
      have himg_sum : (∑ e ∈ Sdiff, (smoothProd M₂ e : ℝ) ^ (-(2 * σ))) =
          ∑ n ∈ Sdiff.image (smoothProd M₂), (n : ℝ) ^ (-(2 * σ)) :=
        (Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ) ^ (-(2 * σ))) (g := smoothProd M₂)
          fun a _ b _ hab ↦ smoothProd_injective M₂ hab).symm
      rw [hL, hsum_eq, himg_sum]
      have himg_eq : ∑ n ∈ Sdiff.image (smoothProd M₂), (n : ℝ) ^ (-(2 * σ)) =
          ∑ n ∈ Sdiff.image (smoothProd M₂), g n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rcases Finset.mem_image.mp hn with ⟨e, he, rfl⟩
        simp [g, hge_pM e he]
      rw [himg_eq]
      exact hg_sum.sum_le_tsum (Sdiff.image (smoothProd M₂)) fun n _ ↦ by
        dsimp only [g]; split_ifs <;> positivity
  have htend : Tendsto (fun E ↦ ∫ z : ℕ → Circle, ‖polyPartial σ M₂ E z - polyPartial σ M₁ E z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) atTop
      (𝓝 (∫ z : ℕ → Circle, ‖zetaXPartial σ M₂ z - zetaXPartial σ M₁ z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C₂ + C₁) ^ 2)
      (fun E ↦ ?_) (integrable_const _) (fun E ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · have hc : Continuous (fun z : ℕ → Circle ↦ polyPartial σ M₂ E z - polyPartial σ M₁ E z) :=
        (continuous_finsetProd _ fun k _ ↦ continuous_finsetSum _ fun e _ ↦
          ((continuous_subtype_val.comp (continuous_apply k)).pow e).div_const _).sub
          (continuous_finsetProd _ fun k _ ↦ continuous_finsetSum _ fun e _ ↦
            ((continuous_subtype_val.comp (continuous_apply k)).pow e).div_const _)
      exact (hc.norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_sub_le _ _).trans (add_le_add (norm_polyPartial_le hσ0 M₂ E z)
        (norm_polyPartial_le hσ0 M₁ E z))
    · exact ((tendsto_polyPartial_zetaXPartial hσ0 M₂ z).sub
        (tendsto_polyPartial_zetaXPartial hσ0 M₁ z)).norm.pow 2
  exact le_of_tendsto htend (Eventually.of_forall hint_E)

private lemma cauchySeq_zetaXPartial_Lp {σ : ℝ} (hσ : 1 / 2 < σ) :
    CauchySeq (fun M : ℕ ↦
      (memLp_continuous (continuous_zetaXPartial (by linarith) M) 2).toLp (zetaXPartial σ M)) := by
  let μ := TauCeti.haarProb (ℕ → Circle)
  let u : ℕ → Lp ℂ 2 μ := fun M ↦
    (memLp_continuous (continuous_zetaXPartial (by linarith) M) 2).toLp (zetaXPartial σ M)
  have hdist_sq : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ →
      dist (u M₁) (u M₂) ^ 2 ≤
        ∑' n : ℕ, if SteinhausMultiplicative.nthPrime M₁ ≤ n then (n : ℝ) ^ (-(2 * σ)) else 0 :=
    fun M₁ M₂ hM ↦ by
      dsimp only [u]
      rw [dist_comm, Lp.dist_def,
        eLpNorm_congr_ae
          ((memLp_continuous (continuous_zetaXPartial (by linarith) M₂) 2).coeFn_toLp.sub
            (memLp_continuous (continuous_zetaXPartial (by linarith) M₁) 2).coeFn_toLp),
        toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
          ((continuous_zetaXPartial (by linarith) M₂).sub
            (continuous_zetaXPartial (by linarith) M₁)).aestronglyMeasurable]
      simp_rw [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [sq, ← Real.rpow_add' (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
        show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, Real.rpow_one]
      exact integral_norm_sq_zetaXPartial_sub_le hσ hM
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 * σ))
  have hf_sum : Summable f :=
    ((Real.summable_nat_rpow_inv (p := 2 * σ)).mpr (by linarith)).congr fun n ↦ by
      dsimp only [f]; rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have htail_zero : Tendsto (fun K : ℕ ↦ ∑' n : ℕ, if K ≤ n then f n else 0) atTop (𝓝 0) := by
    have hEq : ∀ K : ℕ, (∑' n : ℕ, if K ≤ n then f n else 0) =
        ∑' n : ℕ, f n - ∑ n ∈ Finset.range K, f n := fun K ↦ by
      have hf_lt : Summable (fun n : ℕ ↦ if n < K then f n else 0) :=
        summable_of_ne_finset_zero (s := Finset.range K) fun n hn ↦ by
          rw [Finset.mem_range, not_lt] at hn; simp [not_lt_of_ge hn]
      have hf_ge : Summable (fun n : ℕ ↦ if K ≤ n then f n else 0) :=
        hf_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
      have hsum_add : (∑' n : ℕ, f n) =
          (∑' n : ℕ, if n < K then f n else 0) + (∑' n : ℕ, if K ≤ n then f n else 0) := by
        rw [← hf_lt.tsum_add hf_ge]
        exact tsum_congr fun n ↦ by
          by_cases hn : n < K <;> simp [hn, le_of_not_gt, not_le_of_gt]
      have hfin : (∑' n : ℕ, if n < K then f n else 0) = ∑ n ∈ Finset.range K, f n := by
        rw [tsum_eq_sum (s := Finset.range K)]
        · exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
        · intro n hn; rw [Finset.mem_range] at hn; simp [hn]
      linarith
    simp_rw [hEq]
    have hsub_lim : Tendsto (fun K : ℕ ↦ (∑' n : ℕ, f n) - ∑ n ∈ Finset.range K, f n) atTop
        (𝓝 ((∑' n : ℕ, f n) - ∑' n : ℕ, f n)) :=
      tendsto_const_nhds.sub hf_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using hsub_lim
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hcomp := htail_zero.comp SteinhausMultiplicative.nthPrime_strictMono.tendsto_atTop
  rw [Metric.tendsto_atTop] at hcomp
  obtain ⟨N, hN⟩ := hcomp (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · have h2 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by
      split_ifs <;> positivity)] at h2
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hdist_sq m n hmn).trans_lt h2)
  · have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by
      split_ifs <;> positivity)] at h2
    rw [dist_comm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hdist_sq n m hnm).trans_lt h2)

private noncomputable def zetaXLp {σ : ℝ} (hσ : 1 / 2 < σ) :
    Lp ℂ 2 (TauCeti.haarProb (ℕ → Circle)) :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_zetaXPartial_Lp hσ))

private lemma tendsto_zetaXPartial_zetaXLp {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun M : ℕ ↦
        (memLp_continuous (continuous_zetaXPartial (by linarith) M) 2).toLp (zetaXPartial σ M))
      atTop (𝓝 (zetaXLp hσ)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_zetaXPartial_Lp hσ))

/-- Random Euler product $\zeta_X(\sigma)$ on `ℕ → Circle`, defined as the $L^2$-limit of
`zetaXPartial σ M` for `1/2 < σ` (and `0` outside that half-plane). -/
noncomputable def zetaX (σ : ℝ) (z : ℕ → Circle) : ℂ :=
  if hσ : 1 / 2 < σ then zetaXLp hσ z else 0

private lemma zetaX_of_gt {σ : ℝ} (hσ : 1 / 2 < σ) :
    zetaX σ = (zetaXLp hσ : (ℕ → Circle) → ℂ) :=
  funext fun z ↦ by simp only [zetaX, hσ, ↓reduceDIte]

/-- $L^2$ convergence of the partial random Euler products `zetaXPartial σ M` to `zetaX σ`. -/
theorem tendsto_eLpNorm_zetaXPartial_zetaX {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun M : ℕ ↦
        eLpNorm (zetaXPartial σ M - zetaX σ) 2 (TauCeti.haarProb (ℕ → Circle)))
      atTop (𝓝 0) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (tendsto_zetaXPartial_zetaXLp hσ)
  refine h1.congr fun M ↦ ?_
  have hsub : (fun z : ℕ → Circle ↦
      ((memLp_continuous (continuous_zetaXPartial (by linarith) M) 2).toLp
        (zetaXPartial σ M) : (ℕ → Circle) → ℂ) z - (zetaXLp hσ : (ℕ → Circle) → ℂ) z) =ᵐ[
      TauCeti.haarProb (ℕ → Circle)] zetaXPartial σ M - zetaX σ := by
    rw [← zetaX_of_gt hσ]
    exact (memLp_continuous (continuous_zetaXPartial (by linarith) M) 2).coeFn_toLp.sub
      EventuallyEq.rfl
  exact eLpNorm_congr_ae hsub

private lemma tendstoInMeasure_zetaXPartial {σ : ℝ} (hσ : 1 / 2 < σ) :
    TendstoInMeasure (TauCeti.haarProb (ℕ → Circle)) (zetaXPartial σ) atTop (zetaX σ) :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (tendsto_eLpNorm_zetaXPartial_zetaX hσ)

private lemma eLpNorm_zetaX_rpow_le {σ l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4) (hl : 4 ≤ l) :
    eLpNorm (zetaX σ) (ENNReal.ofReal (2 * l)) (TauCeti.haarProb (ℕ → Circle)) ≤
      ENNReal.ofReal
        ((Real.exp ((l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹)) ^ (1 / (2 * l))) := by
  let μ := TauCeti.haarProb (ℕ → Circle)
  let p : ℝ≥0∞ := ENNReal.ofReal (2 * l)
  let C : ℝ := (Real.exp ((l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹)) ^ (1 / (2 * l))
  have hp0 : p ≠ 0 := by simp [p]; linarith
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : p.toReal = 2 * l := ENNReal.toReal_ofReal (by linarith)
  have hbound : ∀ M : ℕ, eLpNorm (zetaXPartial σ M) p μ ≤ ENNReal.ofReal C := fun M ↦ by
    rw [← ofReal_lpNorm (memLp_continuous (continuous_zetaXPartial (by linarith) M) p)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hpt
      (continuous_zetaXPartial (by linarith) M).aestronglyMeasurable, hp_real, ← one_div (2 * l)]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (integral_norm_zetaXPartial_rpow_le hσ0 hσ1 hl M) (by positivity)
  exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound)
    (tendstoInMeasure_zetaXPartial hσ0)
    fun M ↦ (continuous_zetaXPartial (by linarith) M).aestronglyMeasurable

/-- `zetaX σ` lies in $L^{2l}$ for `1/2 < σ < 3/4` and real `l ≥ 4`. -/
theorem memLp_zetaX_rpow {σ l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4) (hl : 4 ≤ l) :
    MemLp (zetaX σ) (ENNReal.ofReal (2 * l)) (TauCeti.haarProb (ℕ → Circle)) :=
  lt_of_le_of_lt (eLpNorm_zetaX_rpow_le hσ0 hσ1 hl) (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)

/-- Real-exponent moment bound for `zetaX`: for `1/2 < σ < 3/4` and real `l ≥ 4`,
`∫ z, ‖zetaX σ z‖ ^ (2 * l) ≤ (σ - 1/2)⁻¹ ^ (l² + β l)`. -/
theorem integral_norm_zetaX_rpow_le {σ l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    (hl : 4 ≤ l) :
    (∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      Real.exp ((l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹) := by
  let μ := TauCeti.haarProb (ℕ → Circle)
  let p : ℝ≥0∞ := ENNReal.ofReal (2 * l)
  let B : ℝ := Real.exp ((l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹)
  let C : ℝ := B ^ (1 / (2 * l))
  have hp0 : p ≠ 0 := by simp [p]; linarith
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : p.toReal = 2 * l := ENNReal.toReal_ofReal (by linarith)
  have hmem := memLp_zetaX_rpow hσ0 hσ1 hl
  have he : eLpNorm (zetaX σ) p μ ≤ ENNReal.ofReal C := eLpNorm_zetaX_rpow_le hσ0 hσ1 hl
  have hlp : (∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (2 * l) ∂μ) ^ (1 / (2 * l)) ≤ C := by
    rw [one_div (2 * l), ← hp_real,
      ← lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hmem.aestronglyMeasurable]
    rw [← ofReal_lpNorm hmem] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  have hpow := Real.rpow_le_rpow (by positivity) hlp (by linarith : 0 ≤ 2 * l)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (Real.exp_pos _).le, one_div_mul_cancel (by linarith), Real.rpow_one,
    Real.rpow_one] at hpow
  exact hpow

/-- Logarithmic real-exponent moment bound for `zetaX`: for `1/2 < σ < 3/4` and real `l ≥ 4`,
`log(∫ z, ‖zetaX σ z‖ ^ (2 * l)) ≤ (l² + β l) log((σ - 1/2)⁻¹)`. -/
theorem log_integral_norm_zetaX_rpow_le {σ l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    (hl : 4 ≤ l) :
    Real.log (∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      (l ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹ := by
  have hint_nn : 0 ≤ ∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle) :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hint_nn with h0 | hpos
  · rw [← h0, Real.log_zero]
    have hlog_pos : 0 ≤ Real.log (σ - 1 / 2)⁻¹ := by
      refine Real.log_nonneg ?_
      rw [one_le_inv₀ (by linarith)]
      linarith
    have hbeta_nonneg : 0 ≤ betaConst := by linarith [betaConst_bounds.1]
    positivity
  · exact (Real.log_le_iff_le_exp hpos).mpr (integral_norm_zetaX_rpow_le hσ0 hσ1 hl)

/-- Natural-exponent moment bound for `zetaX`: for `1/2 < σ < 3/4` and `l : ℕ` with `4 ≤ l`,
`∫ z, ‖zetaX σ z‖ ^ (2 * l) ≤ exp((l² + β l) log((σ - 1/2)⁻¹))`. -/
theorem integral_norm_zetaX_pow_le {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    {l : ℕ} (hl : 4 ≤ l) :
    (∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (2 * l) ∂TauCeti.haarProb (ℕ → Circle)) ≤
      Real.exp (((l : ℝ) ^ 2 + betaConst * l) * Real.log (σ - 1 / 2)⁻¹) := by
  have h := integral_norm_zetaX_rpow_le hσ0 hσ1 (by exact_mod_cast hl : (4 : ℝ) ≤ l)
  have hcast : ∀ z : ℕ → Circle, ‖zetaX σ z‖ ^ (2 * l) = ‖zetaX σ z‖ ^ ((2 : ℝ) * l) :=
    fun z ↦ by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  exact (integral_congr_ae (Eventually.of_forall hcast)).trans_le h

/-- Exact random-zeta second-moment identity:
`𝔼[|D_f(X) ζ_X(σ)|²] = ζ(2σ) S_f(σ)` for finitely supported `f : ℕ → ℝ` and `1/2 < σ`. -/
theorem integral_norm_sq_randomDirichlet_mul_zetaX {f : ℕ → ℝ}
    (hf : (Function.support f).Finite) {σ : ℝ} (hσ : 1 / 2 < σ) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z * zetaX σ z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) =
      (riemannZeta (2 * σ)).re * gcdSumReal f σ := by
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hsub : Function.support f ⊆ (S : Set ℕ) := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  let fc : ℕ → ℂ := fun n ↦ (f n : ℂ)
  have hsubc : Function.support fc ⊆ (S : Set ℕ) := fun n hn ↦ hsub (by simpa [fc] using hn)
  have hD_cont : Continuous (randomDirichlet fc) :=
    continuous_randomDirichlet (Set.Finite.subset S.finite_toSet hsubc)
  let Cf : ℝ := ∑ n ∈ S.erase 0, |f n|
  have hD_le : ∀ z : ℕ → Circle, ‖randomDirichlet fc z‖ ≤ Cf := norm_randomDirichlet_le hsub
  let μ := TauCeti.haarProb (ℕ → Circle)
  have hσ0 : 0 < σ := by linarith
  let N := S.sup id
  let M₀ := Nat.primeCounting N
  have hpartial : ∀ M ≥ M₀,
      (∫ z : ℕ → Circle, ‖randomDirichlet fc z * zetaXPartial σ M z‖ ^ 2 ∂μ) =
        (∏ k ∈ Finset.range M, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹) *
          gcdSumReal f σ := fun M hM ↦ by
    have hea : ∀ a ∈ S.erase 0, ∃ e : Fin M → ℕ, a = smoothProd M e := fun a ha ↦ by
      refine exists_smoothProd_of_prime_bound (Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
        fun k hk ↦ SteinhausMultiplicative.primeExpFinsupp_eq_zero_of_le
          (Finset.le_sup (f := id) (Finset.mem_erase.mp ha).2) (hM.trans hk)
    classical
    let ea : ℕ → Fin M → ℕ := fun a ↦
      if ha : a ∈ S.erase 0 then Classical.choose (hea a ha) else 0
    have hea_eq : ∀ a ∈ S.erase 0, a = smoothProd M (ea a) := fun a ha ↦ by
      simp only [ea, ha, ↓reduceDIte]; exact Classical.choose_spec (hea a ha)
    let E₀ : ℕ := (S.erase 0).sup fun a ↦ Finset.univ.sup (ea a)
    have hea_le : ∀ a ∈ S.erase 0, ∀ j : Fin M, ea a j ≤ E₀ := fun a ha j ↦
      (Finset.le_sup (f := ea a) (Finset.mem_univ j)).trans (Finset.le_sup (f := fun a ↦
        Finset.univ.sup (ea a)) ha)
    let PM : ℝ := ∏ k ∈ Finset.range M,
      (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹
    have hPM_lim : ∀ (shift : ℕ), Tendsto (fun E ↦
        ∑ k ∈ polyBox M (E - shift), (smoothProd M k : ℝ) ^ (-(2 * σ))) atTop (𝓝 PM) := by
      intro shift
      have hprod_eq : ∀ R : ℕ, (∑ k ∈ polyBox M R, (smoothProd M k : ℝ) ^ (-(2 * σ))) =
          ∏ j ∈ Finset.range M, ∑ e ∈ Finset.range (R + 1),
            ((SteinhausMultiplicative.nthPrime j : ℝ) ^ (-(2 * σ))) ^ e := fun R ↦ by
        simp_rw [polyBox, smoothProd_rpow]
        have hswap : (∑ k ∈ Fintype.piFinset fun _ : Fin M ↦ Finset.range (R + 1),
            ∏ j : Fin M,
              (SteinhausMultiplicative.nthPrime j.1 : ℝ) ^ ((k j : ℝ) * -(2 * σ))) =
            ∏ j : Fin M, ∑ e ∈ Finset.range (R + 1),
              (SteinhausMultiplicative.nthPrime j.1 : ℝ) ^ ((e : ℝ) * -(2 * σ)) :=
          Finset.sum_prod_piFinset (Finset.range (R + 1)) fun (j : Fin M) (e : ℕ) ↦
            (SteinhausMultiplicative.nthPrime j.1 : ℝ) ^ ((e : ℝ) * -(2 * σ))
        rw [hswap, ← Finset.prod_range fun j ↦ ∑ e ∈ Finset.range (R + 1),
          (SteinhausMultiplicative.nthPrime j : ℝ) ^ ((e : ℝ) * -(2 * σ))]
        refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Real.rpow_natCast ((SteinhausMultiplicative.nthPrime j : ℝ) ^ (-(2 * σ))) e,
          mul_comm (e : ℝ) (-(2 * σ)), Real.rpow_mul (Nat.cast_nonneg _)]
      simp_rw [hprod_eq]
      refine tendsto_finsetProd _ fun j _ ↦ ?_
      have hp2 : (2 : ℝ) ≤ SteinhausMultiplicative.nthPrime j := by
        exact_mod_cast SteinhausMultiplicative.two_le_nthPrime j
      have hnorm : ‖(SteinhausMultiplicative.nthPrime j : ℝ) ^ (-(2 * σ))‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), inv_lt_one_iff₀]
        exact Or.inr (Real.one_lt_rpow (by linarith) (by linarith))
      have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).tendsto_sum_nat
      exact hgeom.comp ((tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat shift))
    have hE_lim : ∀ E : ℕ, E₀ ≤ E →
        (∫ z : ℕ → Circle, ‖randomDirichlet fc z * polyPartial σ M E z‖ ^ 2 ∂μ) =
          ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, (f a * f b) *
            ∑ e₁ ∈ polyBox M E, ∑ e₂ ∈ polyBox M E,
              if ea a + e₁ = ea b + e₂ then
                (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ)
              else 0 := fun E _ ↦ by
      have hexp : ∀ z : ℕ → Circle,
          randomDirichlet fc z * polyPartial σ M E z =
            ∑ p ∈ S.erase 0 ×ˢ polyBox M E,
              (fc p.1 * (((smoothProd M p.2 : ℝ) ^ (-σ) : ℝ) : ℂ)) *
                (SteinhausMultiplicative.steinhausChar (smoothProd M (ea p.1 + p.2)) z : ℂ) :=
        fun z ↦ by
          rw [randomDirichlet_eq_sum fc hsubc z, polyPartial_eq_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          rw [smoothProd_add, ← hea_eq a ha,
            SteinhausMultiplicative.steinhausChar_mul
              (Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1).ne'
              (smoothProd_pos M e).ne', PontryaginDual.mul_apply, Circle.coe_mul]
          ring
      simp_rw [hexp]
      rw [integral_norm_sq_finset_sum_steinhaus (S.erase 0 ×ˢ polyBox M E)
        (fun p ↦ fc p.1 * (((smoothProd M p.2 : ℝ) ^ (-σ) : ℝ) : ℂ))
        (fun p ↦ smoothProd M (ea p.1 + p.2)) fun _ _ ↦ smoothProd_pos M _]
      have hre : (∑ p ∈ S.erase 0 ×ˢ polyBox M E, ∑ q ∈ S.erase 0 ×ˢ polyBox M E,
            if smoothProd M (ea p.1 + p.2) = smoothProd M (ea q.1 + q.2) then
              (fc p.1 * (((smoothProd M p.2 : ℝ) ^ (-σ) : ℝ) : ℂ)) *
                star (fc q.1 * (((smoothProd M q.2 : ℝ) ^ (-σ) : ℝ) : ℂ))
            else 0) =
          ((∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, (f a * f b) *
            ∑ e₁ ∈ polyBox M E, ∑ e₂ ∈ polyBox M E,
              if ea a + e₁ = ea b + e₂ then
                (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ)
              else 0 : ℝ) : ℂ) := by
        push_cast
        simp_rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        by_cases heq : ea a + e₁ = ea b + e₂
        · simp only [heq, ↓reduceIte, fc]
          simp; ring
        · have hne' : smoothProd M (ea a + e₁) ≠ smoothProd M (ea b + e₂) :=
            fun h ↦ heq (smoothProd_injective M h)
          simp [heq, hne']
      rw [hre, Complex.ofReal_re]
    have hinner_lim : ∀ a ∈ S.erase 0, ∀ b ∈ S.erase 0,
        Tendsto (fun E : ℕ ↦ ∑ e₁ ∈ polyBox M E, ∑ e₂ ∈ polyBox M E,
            if ea a + e₁ = ea b + e₂ then
              (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ)
            else 0)
          atTop (𝓝 (PM * ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ))) :=
      fun a ha b hb ↦ by
        let dab : Fin M → ℕ := fun j ↦ ea b j - min (ea a j) (ea b j)
        let dba : Fin M → ℕ := fun j ↦ ea a j - min (ea a j) (ea b j)
        have hd_coef : (smoothProd M dab : ℝ) ^ (-σ) * (smoothProd M dba : ℝ) ^ (-σ) =
            (Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ := by
          let g := smoothProd M (fun j ↦ min (ea a j) (ea b j))
          have hg_eq : Nat.gcd a b = g := by
            rw [hea_eq a ha, hea_eq b hb]; exact gcd_smoothProd M (ea a) (ea b)
          have hmul_eq : smoothProd M dab * smoothProd M dba * g ^ 2 = a * b := by
            have hadd_e : dab + dba + (fun j ↦ 2 * min (ea a j) (ea b j)) = ea a + ea b := by
              ext j; simp only [Pi.add_apply, dab, dba]; omega
            rw [sq, ← smoothProd_add, ← smoothProd_add,
              show (fun j ↦ min (ea a j) (ea b j)) + (fun j ↦ min (ea a j) (ea b j)) =
                fun j ↦ 2 * min (ea a j) (ea b j) by ext j; simp [two_mul],
              ← smoothProd_add, hadd_e, smoothProd_add, ← hea_eq a ha, ← hea_eq b hb]
          have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (smoothProd_pos M _)
          have hd1_pos : (0 : ℝ) < smoothProd M dab := Nat.cast_pos.mpr (smoothProd_pos M _)
          have hd2_pos : (0 : ℝ) < smoothProd M dba := Nat.cast_pos.mpr (smoothProd_pos M _)
          have hcast : (smoothProd M dab : ℝ) * (smoothProd M dba : ℝ) * (g : ℝ) ^ 2 =
              ((a * b : ℕ) : ℝ) := by exact_mod_cast hmul_eq
          rw [hg_eq, ← hcast, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hd1_pos.le hd2_pos.le, ← Real.rpow_natCast (g : ℝ) 2,
            ← Real.rpow_mul hg_pos.le, show ((2 : ℕ) : ℝ) * σ = 2 * σ by norm_num,
            Real.rpow_neg hd1_pos.le, Real.rpow_neg hd2_pos.le]
          field_simp [(Real.rpow_pos_of_pos hd1_pos _).ne',
            (Real.rpow_pos_of_pos hd2_pos _).ne', (Real.rpow_pos_of_pos hg_pos _).ne']
        have hsum_char : ∀ E : ℕ,
            (∑ e₁ ∈ polyBox M E, ∑ e₂ ∈ polyBox M E,
              if ea a + e₁ = ea b + e₂ then
                (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ) else 0) =
              ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ) *
                ∑ k ∈ (polyBox M E).filter
                  (fun k ↦ dab + k ∈ polyBox M E ∧ dba + k ∈ polyBox M E),
                  (smoothProd M k : ℝ) ^ (-(2 * σ)) := fun E ↦ by
          have hbij : ∀ e₁ ∈ polyBox M E,
              (∑ e₂ ∈ polyBox M E,
                if ea a + e₁ = ea b + e₂ then
                  (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ) else 0) =
                if ∃ k, e₁ = dab + k ∧ dba + k ∈ polyBox M E then
                  ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ) *
                    (smoothProd M (fun j ↦ e₁ j - dab j) : ℝ) ^ (-(2 * σ)) else 0 :=
            fun e₁ he₁ ↦ by
              by_cases hex : ∃ k, e₁ = dab + k ∧ dba + k ∈ polyBox M E
              · rcases hex with ⟨k, rfl, hk⟩
                have hk_eq : (fun j ↦ (dab + k) j - dab j) = k := by ext j; simp
                have hex' : ∃ k', dab + k = dab + k' ∧ dba + k' ∈ polyBox M E := ⟨k, rfl, hk⟩
                simp only [hex', ↓reduceIte, hk_eq]
                have heq_iff : ∀ e₂ : Fin M → ℕ, ea a + (dab + k) = ea b + e₂ ↔ e₂ = dba + k :=
                  fun e₂ ↦ ⟨fun h ↦ by ext j; have hj := congrFun h j; simp only [Pi.add_apply,
                      dab, dba] at hj ⊢; omega,
                    fun h ↦ by subst h; ext j; simp only [Pi.add_apply, dab, dba]; omega⟩
                have hsingle : ∀ e₂ ∈ polyBox M E,
                    (if ea a + (dab + k) = ea b + e₂ then
                      (smoothProd M (dab + k) : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ) else 0) =
                      if e₂ = dba + k then
                        ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ) *
                          (smoothProd M k : ℝ) ^ (-(2 * σ)) else 0 := fun e₂ _ ↦ by
                  by_cases he2 : e₂ = dba + k
                  · have heq' : ea a + (dab + k) = ea b + e₂ := (heq_iff e₂).mpr he2
                    simp only [heq', he2, ↓reduceIte]
                    rw [smoothProd_add, smoothProd_add, Nat.cast_mul, Nat.cast_mul,
                      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
                    have hk_pos : (0 : ℝ) < smoothProd M k := Nat.cast_pos.mpr (smoothProd_pos M k)
                    have hk_mul : (smoothProd M k : ℝ) ^ (-σ) * (smoothProd M k : ℝ) ^ (-σ) =
                        (smoothProd M k : ℝ) ^ (-(2 * σ)) := by
                      rw [← Real.rpow_add hk_pos]; congr 1; ring
                    rw [mul_mul_mul_comm, hk_mul, hd_coef]
                  · have hne' : ea a + (dab + k) ≠ ea b + e₂ := fun h ↦ he2 ((heq_iff e₂).mp h)
                    simp [hne', he2]
                rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
                simp [hk]
              · simp only [hex, ↓reduceIte]
                refine Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
                split_ifs with heq
                · exfalso; apply hex
                  let k : Fin M → ℕ := fun j ↦ e₁ j - dab j
                  have hge : ∀ j, dab j ≤ e₁ j := fun j ↦ by
                    have hj := congrFun heq j; simp only [Pi.add_apply, dab] at hj ⊢; omega
                  have hk_box : dba + k ∈ polyBox M E := by
                    simp only [polyBox, Fintype.mem_piFinset, Finset.mem_range] at he₂ ⊢
                    intro j
                    have hj := congrFun heq j
                    have hj2 := he₂ j
                    simp only [Pi.add_apply, dab, dba, k] at hj hj2 ⊢
                    omega
                  refine ⟨k, ?_, hk_box⟩
                  ext j; simp [k, Nat.add_sub_cancel' (hge j)]
                · rfl
          rw [Finset.sum_congr rfl hbij, ← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun e₁ _ ↦ fun j ↦ e₁ j - dab j) ?_ ?_ ?_ ?_
          · intro e₁ he₁
            rcases Finset.mem_filter.mp he₁ with ⟨he₁_box, k, rfl, hk⟩
            have hk' : (fun j ↦ (dab + k) j - dab j) = k := by ext j; simp
            rw [hk', Finset.mem_filter]
            refine ⟨?_, he₁_box, hk⟩
            simp only [polyBox, Fintype.mem_piFinset, Finset.mem_range] at he₁_box ⊢
            intro j; have := he₁_box j; simp only [Pi.add_apply] at this; omega
          · intro e₁ he₁ e₂ he₂ h
            rcases Finset.mem_filter.mp he₁ with ⟨_, k₁, rfl, _⟩
            rcases Finset.mem_filter.mp he₂ with ⟨_, k₂, rfl, _⟩
            have hk1 : (fun j ↦ (dab + k₁) j - dab j) = k₁ := by ext j; simp
            have hk2 : (fun j ↦ (dab + k₂) j - dab j) = k₂ := by ext j; simp
            rw [hk1, hk2] at h; rw [h]
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨_, hdab, hdba⟩
            exact ⟨dab + k, Finset.mem_filter.mpr ⟨hdab, k, rfl, hdba⟩, by ext j; simp⟩
          · intro e₁ _; rfl
        simp_rw [hsum_char]
        let coef : ℝ := (Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ
        have hcoef_nn : 0 ≤ coef := by positivity
        have hle_filter : ∀ E ≥ E₀,
            coef * ∑ k ∈ polyBox M (E - E₀), (smoothProd M k : ℝ) ^ (-(2 * σ)) ≤
              coef * ∑ k ∈ (polyBox M E).filter
                (fun k ↦ dab + k ∈ polyBox M E ∧ dba + k ∈ polyBox M E),
                (smoothProd M k : ℝ) ^ (-(2 * σ)) := fun E hE ↦ by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ ↦ by positivity) hcoef_nn
          intro k hk
          simp only [Finset.mem_filter, polyBox, Fintype.mem_piFinset, Finset.mem_range] at hk ⊢
          refine ⟨fun j ↦ by have := hk j; omega, fun j ↦ ?_, fun j ↦ ?_⟩
          · have h1 := hk j; have h2 := hea_le b hb j
            dsimp only [dab]; simp only [Pi.add_apply]; omega
          · have h1 := hk j; have h2 := hea_le a ha j
            dsimp only [dba]; simp only [Pi.add_apply]; omega
        have hge_filter : ∀ E : ℕ,
            coef * ∑ k ∈ (polyBox M E).filter
                (fun k ↦ dab + k ∈ polyBox M E ∧ dba + k ∈ polyBox M E),
                (smoothProd M k : ℝ) ^ (-(2 * σ)) ≤
              coef * ∑ k ∈ polyBox M E, (smoothProd M k : ℝ) ^ (-(2 * σ)) := fun E ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity) hcoef_nn
        have hlo := (hPM_lim E₀).const_mul coef
        have hhi := (hPM_lim 0).const_mul coef
        rw [mul_comm coef PM] at hlo hhi
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
          ((eventually_ge_atTop E₀).mono hle_filter) (Eventually.of_forall hge_filter)
    have htend_rhs : Tendsto (fun E ↦
          ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, (f a * f b) *
            ∑ e₁ ∈ polyBox M E, ∑ e₂ ∈ polyBox M E,
              if ea a + e₁ = ea b + e₂ then
                (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ) else 0)
        atTop (𝓝 (PM * gcdSumReal f σ)) := by
      have hlim_sum := tendsto_finsetSum (S.erase 0) fun a ha ↦
        tendsto_finsetSum (S.erase 0) fun b hb ↦ (hinner_lim a ha b hb).const_mul (f a * f b)
      have hrw : (∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0,
            f a * f b * (PM * ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ))) =
          PM * gcdSumReal f σ := by
        rw [gcdSumReal_eq_sum (fun n hn ↦ hsub hn) σ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rwa [hrw] at hlim_sum
    let CM := Cf * ∏ k ∈ Finset.range M, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-σ))⁻¹
    have htend_lhs : Tendsto (fun E ↦
          ∫ z : ℕ → Circle, ‖randomDirichlet fc z * polyPartial σ M E z‖ ^ 2 ∂μ)
        atTop (𝓝 (∫ z : ℕ → Circle, ‖randomDirichlet fc z * zetaXPartial σ M z‖ ^ 2 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ CM ^ 2)
        (fun E ↦ ?_) (integrable_const _) (fun E ↦ Eventually.of_forall fun z ↦ ?_)
        (Eventually.of_forall fun z ↦ ?_)
      · have hc : Continuous (fun z : ℕ → Circle ↦ randomDirichlet fc z * polyPartial σ M E z) :=
          hD_cont.mul (continuous_finsetProd _ fun k _ ↦ continuous_finsetSum _ fun e _ ↦
            ((continuous_subtype_val.comp (continuous_apply k)).pow e).div_const _)
        exact (hc.norm.pow 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [norm_mul]
        exact mul_le_mul (hD_le z) (norm_polyPartial_le hσ0 M E z) (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      · exact ((tendsto_const_nhds.mul (tendsto_polyPartial_zetaXPartial hσ0 M z)).norm.pow 2)
    have heq_E : (fun E ↦ ∫ z : ℕ → Circle, ‖randomDirichlet fc z * polyPartial σ M E z‖ ^ 2 ∂μ) =ᶠ[
        atTop]
        fun E ↦ ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, (f a * f b) *
          ∑ e₁ ∈ polyBox M E, ∑ e₂ ∈ polyBox M E,
            if ea a + e₁ = ea b + e₂ then
              (smoothProd M e₁ : ℝ) ^ (-σ) * (smoothProd M e₂ : ℝ) ^ (-σ) else 0 :=
      (eventually_ge_atTop E₀).mono hE_lim
    exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' heq_E.symm)
  have hrhs_lim : Tendsto (fun M : ℕ ↦
        (∏ k ∈ Finset.range M, (1 - (SteinhausMultiplicative.nthPrime k : ℝ) ^ (-(2 * σ)))⁻¹) *
          gcdSumReal f σ) atTop (𝓝 ((riemannZeta (2 * σ)).re * gcdSumReal f σ)) :=
    (tendsto_euler_partial_prod_zeta_re hσ).mul_const _
  have hlhs_lim : Tendsto (fun M : ℕ ↦
        ∫ z : ℕ → Circle, ‖randomDirichlet fc z * zetaXPartial σ M z‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ z : ℕ → Circle, ‖randomDirichlet fc z * zetaX σ z‖ ^ 2 ∂μ)) := by
    let gM : ℕ → (ℕ → Circle) → ℂ := fun M z ↦ randomDirichlet fc z * zetaXPartial σ M z
    let g : (ℕ → Circle) → ℂ := fun z ↦ randomDirichlet fc z * zetaX σ z
    have hzx_mem : MemLp (zetaX σ) 2 μ := by
      rw [zetaX_of_gt hσ]
      exact Lp.memLp (zetaXLp hσ)
    have hg_aesm : AEStronglyMeasurable g μ :=
      hD_cont.aestronglyMeasurable.mul hzx_mem.aestronglyMeasurable
    have hCf_nn : 0 ≤ Cf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hg_mem : MemLp g 2 μ :=
      (hzx_mem.const_smul Cf).mono hg_aesm (Eventually.of_forall fun z ↦ by
        simp only [Pi.smul_apply, g, norm_mul, norm_smul, Real.norm_of_nonneg hCf_nn]
        exact mul_le_mul_of_nonneg_right (hD_le z) (norm_nonneg _))
    have hdiff_tend : Tendsto (fun M ↦ lpNorm (gM M - g) 2 μ) atTop (𝓝 0) := by
      have hle : ∀ M, lpNorm (gM M - g) 2 μ ≤ Cf * lpNorm (zetaXPartial σ M - zetaX σ) 2 μ :=
        fun M ↦ by
          rw [← toReal_eLpNorm, ← toReal_eLpNorm]
          have hsub_aesm : AEStronglyMeasurable (gM M - g) μ :=
            (hD_cont.mul (continuous_zetaXPartial (by linarith) M)).aestronglyMeasurable.sub
              hg_aesm
          have hsub_le : eLpNorm (gM M - g) 2 μ ≤
              ENNReal.ofReal Cf * eLpNorm (zetaXPartial σ M - zetaX σ) 2 μ := by
            have h1 : eLpNorm (gM M - g) 2 μ ≤
                eLpNorm (fun z ↦ Cf • (zetaXPartial σ M z - zetaX σ z)) 2 μ :=
              eLpNorm_mono hsub_aesm fun z ↦ by
                simp only [Pi.sub_apply, gM, g, ← mul_sub, norm_mul, norm_smul,
                  Real.norm_of_nonneg hCf_nn]
                exact mul_le_mul_of_nonneg_right (hD_le z) (norm_nonneg _)
            refine h1.trans_eq ?_
            rw [show (fun z ↦ Cf • (zetaXPartial σ M z - zetaX σ z)) =
                Cf • (zetaXPartial σ M - zetaX σ) from rfl,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hCf_nn]
          have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ((memLp_continuous (continuous_zetaXPartial (by linarith) M) 2).sub
              hzx_mem).eLpNorm_ne_top) hsub_le
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf_nn] at h2
      have hzero : Tendsto (fun M ↦ Cf * lpNorm (zetaXPartial σ M - zetaX σ) 2 μ) atTop (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (tendsto_eLpNorm_zetaXPartial_zetaX hσ)
        simpa [toReal_eLpNorm] using ht.const_mul Cf
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ ↦ lpNorm_nonneg) hle
    have hnorm_tend : Tendsto (fun M ↦ lpNorm (gM M) 2 μ) atTop (𝓝 (lpNorm g 2 μ)) := by
      rw [Metric.tendsto_atTop] at hdiff_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hdiff_tend ε hε
      refine ⟨N, fun M hM ↦ ?_⟩
      have hM' := hN M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at hM'
      have h1 : lpNorm (gM M) 2 μ ≤ lpNorm g 2 μ + lpNorm (gM M - g) 2 μ :=
        lpNorm_le_lpNorm_add_lpNorm_sub' hg_mem (by norm_num)
      have h2 : lpNorm g 2 μ ≤ lpNorm (gM M) 2 μ + lpNorm (gM M - g) 2 μ :=
        lpNorm_le_lpNorm_add_lpNorm_sub
          (memLp_continuous (hD_cont.mul (continuous_zetaXPartial (by linarith) M)) 2) (by norm_num)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsq_tend := hnorm_tend.pow 2
    have hhalf2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
    have hlhs_eq : ∀ M, lpNorm (gM M) 2 μ ^ 2 = ∫ z : ℕ → Circle, ‖gM M z‖ ^ 2 ∂μ := fun M ↦ by
      have haesm : AEStronglyMeasurable (gM M) μ :=
        hD_cont.aestronglyMeasurable.mul
          (continuous_zetaXPartial (by linarith) M).aestronglyMeasurable
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) haesm]
      simp_rw [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [sq, ← Real.rpow_add' (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
        hhalf2, Real.rpow_one]
    have hrhs_eq : lpNorm g 2 μ ^ 2 = ∫ z : ℕ → Circle, ‖g z‖ ^ 2 ∂μ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg_aesm]
      simp_rw [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [sq, ← Real.rpow_add' (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
        hhalf2, Real.rpow_one]
    simpa only [hlhs_eq, hrhs_eq, gM, g] using hsq_tend
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' ((eventually_ge_atTop M₀).mono fun M hM ↦
    (hpartial M hM).symm))

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, u x ^ 2 ∂μ
  let B : ℝ := ∫ x, v x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · have hae : (fun x ↦ u x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2).mp hA0.symm
    have huv0 : (fun x ↦ u x * v x) =ᵐ[μ] 0 := hae.mono fun x hx ↦ by
      have : u x = 0 := sq_eq_zero_iff.mp hx
      simp [this]
    rw [integral_eq_zero_of_ae huv0]
    change 0 ≤ Real.sqrt A * Real.sqrt B
    rw [← hA0, Real.sqrt_zero, zero_mul]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · have hae : (fun x ↦ v x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2).mp hB0.symm
      have huv0 : (fun x ↦ u x * v x) =ᵐ[μ] 0 := hae.mono fun x hx ↦ by
        have : v x = 0 := sq_eq_zero_iff.mp hx
        simp [this]
      rw [integral_eq_zero_of_ae huv0]
      change 0 ≤ Real.sqrt A * Real.sqrt B
      rw [← hB0, Real.sqrt_zero, mul_zero]
    · let a : ℝ := Real.sqrt A
      let b : ℝ := Real.sqrt B
      have ha : 0 < a := Real.sqrt_pos.mpr hApos
      have hb : 0 < b := Real.sqrt_pos.mpr hBpos
      have hint_nn : 0 ≤ ∫ x, (u x / a - v x / b) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∀ x, (u x / a - v x / b) ^ 2 =
          a⁻¹ ^ 2 * u x ^ 2 - 2 * (a * b)⁻¹ * (u x * v x) + b⁻¹ ^ 2 * v x ^ 2 := fun x ↦ by
        ring
      simp_rw [hexp] at hint_nn
      have h1 : Integrable (fun x ↦ a⁻¹ ^ 2 * u x ^ 2 - 2 * (a * b)⁻¹ * (u x * v x)) μ :=
        (hu2.const_mul _).sub (huv.const_mul _)
      rw [integral_add h1 (hv2.const_mul _),
        integral_sub (hu2.const_mul _) (huv.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hint_nn
      have ha2 : a⁻¹ ^ 2 * A = 1 := by
        rw [inv_pow, Real.sq_sqrt hA_nn, inv_mul_cancel₀ hApos.ne']
      have hb2 : b⁻¹ ^ 2 * B = 1 := by
        rw [inv_pow, Real.sq_sqrt hB_nn, inv_mul_cancel₀ hBpos.ne']
      change 0 ≤ a⁻¹ ^ 2 * A - 2 * (a * b)⁻¹ * (∫ x, u x * v x ∂μ) + b⁻¹ ^ 2 * B at hint_nn
      rw [ha2, hb2] at hint_nn
      have hdiv : (∫ x, u x * v x ∂μ) / (a * b) ≤ 1 := by
        rw [div_eq_inv_mul]; linarith
      exact (div_le_one (mul_pos ha hb)).mp hdiv

/-- Cauchy–Schwarz truncation inequality for `D_f(X) ζ_X(σ)`: for finitely supported `f : ℕ → ℝ`,
`1/2 < σ < 3/4`, `V > 0`, and `1 ≤ l`,
`𝔼[|D_f(X) ζ_X(σ)|²] ≤ ‖f‖₂² V² + V^(-2l) (𝔼[|D_f(X)|⁴])^(1/2) (𝔼[|ζ_X(σ)|^(4 + 4l)])^(1/2)`. -/
theorem integral_norm_sq_randomDirichlet_mul_zetaX_le {f : ℕ → ℝ}
    (hf : (Function.support f).Finite) {σ V l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    (hV : 0 < V) (hl : 1 ≤ l) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z * zetaX σ z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      l2NormSq f * V ^ 2 +
        V ^ (-(2 * l)) *
          Real.sqrt (multEnergySum f) *
          Real.sqrt (∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (4 + 4 * l)
            ∂TauCeti.haarProb (ℕ → Circle)) := by
  let μ := TauCeti.haarProb (ℕ → Circle)
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hsub : Function.support f ⊆ (S : Set ℕ) := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  let fc : ℕ → ℂ := fun n ↦ (f n : ℂ)
  have hsubc : Function.support fc ⊆ (S : Set ℕ) := fun n hn ↦ hsub (by simpa [fc] using hn)
  have hD_cont : Continuous (randomDirichlet fc) :=
    continuous_randomDirichlet (Set.Finite.subset S.finite_toSet hsubc)
  let Cf : ℝ := ∑ n ∈ S.erase 0, |f n|
  have hD_le : ∀ z : ℕ → Circle, ‖randomDirichlet fc z‖ ≤ Cf := norm_randomDirichlet_le hsub
  have hmem_z : MemLp (zetaX σ) (ENNReal.ofReal (4 + 4 * l)) μ := by
    have h := memLp_zetaX_rpow hσ0 hσ1 (by linarith : 4 ≤ 2 * l + 2)
    rwa [show 2 * (2 * l + 2) = 4 + 4 * l by ring] at h
  have hv2_int : Integrable (fun z ↦ (‖zetaX σ z‖ ^ (2 + 2 * l)) ^ 2) μ := by
    have hi := hmem_z.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at hi
    refine hi.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← Real.rpow_natCast (‖zetaX σ z‖ ^ (2 + 2 * l)) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hu2_int : Integrable (fun z ↦ (‖randomDirichlet fc z‖ ^ 2) ^ 2) μ :=
    ((hD_cont.norm.pow 2).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hzx_meas : AEStronglyMeasurable (fun z ↦ ‖zetaX σ z‖ ^ (2 + 2 * l)) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ 2 + 2 * l))
      |>.comp_aestronglyMeasurable hmem_z.aestronglyMeasurable.norm
  have huv_int :
      Integrable (fun z ↦ ‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l)) μ := by
    have hbound : ∀ z, ‖‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l)‖ ≤
        ‖Cf ^ 2 * (1 + ‖zetaX σ z‖ ^ (4 + 4 * l))‖ := fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hD_le z) 2) ?_
        (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
      rcases le_or_gt ‖zetaX σ z‖ 1 with hx1 | hx1
      · exact (Real.rpow_le_one (norm_nonneg _) hx1 (by linarith)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      · exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hdom : Integrable (fun z ↦ Cf ^ 2 * (1 + ‖zetaX σ z‖ ^ (4 + 4 * l))) μ := by
      have hi := hmem_z.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by linarith)] at hi
      exact ((integrable_const _).add hi).const_mul _
    exact hdom.mono ((hD_cont.norm.pow 2).aestronglyMeasurable.mul hzx_meas)
      (Eventually.of_forall hbound)
  have hpt : ∀ z : ℕ → Circle,
      ‖randomDirichlet fc z * zetaX σ z‖ ^ 2 ≤
        V ^ 2 * ‖randomDirichlet fc z‖ ^ 2 +
          V ^ (-(2 * l)) * (‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l)) := fun z ↦ by
    rw [norm_mul, mul_pow]
    rcases le_or_gt ‖zetaX σ z‖ V with hx | hx
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hV.le _)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
      rw [mul_comm (V ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    · refine le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) |>.trans' ?_
      have h1 : 1 ≤ (‖zetaX σ z‖ / V) ^ (2 * l) :=
        Real.one_le_rpow ((one_le_div hV).mpr hx.le) (by linarith)
      have h2 : 1 ≤ V ^ (-(2 * l)) * ‖zetaX σ z‖ ^ (2 * l) := by
        rwa [Real.div_rpow (norm_nonneg _) hV.le, div_eq_mul_inv,
          ← Real.rpow_neg hV.le, mul_comm _ (V ^ (-(2 * l)))] at h1
      have hx_pos : 0 < ‖zetaX σ z‖ := hV.trans hx
      have hpow : ‖zetaX σ z‖ ^ (2 : ℕ) * (V ^ (-(2 * l)) * ‖zetaX σ z‖ ^ (2 * l)) =
          V ^ (-(2 * l)) * ‖zetaX σ z‖ ^ (2 + 2 * l) := by
        rw [← Real.rpow_natCast ‖zetaX σ z‖ 2, mul_left_comm, ← Real.rpow_add hx_pos]
        push_cast; rfl
      calc ‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ 2
          ≤ ‖randomDirichlet fc z‖ ^ 2 * (‖zetaX σ z‖ ^ 2 *
              (V ^ (-(2 * l)) * ‖zetaX σ z‖ ^ (2 * l))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) h2) (sq_nonneg _)
        _ = V ^ (-(2 * l)) * (‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l)) := by
            rw [hpow]; ring
  have hD2_int : Integrable (fun z ↦ ‖randomDirichlet fc z‖ ^ 2) μ :=
    (hD_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLHS_int : Integrable (fun z ↦ ‖randomDirichlet fc z * zetaX σ z‖ ^ 2) μ := by
    have h1 : Integrable (fun z ↦ V ^ 2 * ‖randomDirichlet fc z‖ ^ 2 +
        V ^ (-(2 * l)) * (‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l))) μ :=
      (hD2_int.const_mul _).add (huv_int.const_mul _)
    exact h1.mono (((hD_cont.aestronglyMeasurable.mul hmem_z.aestronglyMeasurable).norm.pow 2).congr
        EventuallyEq.rfl)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
        exact hpt z)
  have hint_le : (∫ z : ℕ → Circle, ‖randomDirichlet fc z * zetaX σ z‖ ^ 2 ∂μ) ≤
      V ^ 2 * (∫ z, ‖randomDirichlet fc z‖ ^ 2 ∂μ) +
        V ^ (-(2 * l)) * (∫ z, ‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l) ∂μ) := by
    have hmono := integral_mono hLHS_int
      ((hD2_int.const_mul (V ^ 2)).add (huv_int.const_mul (V ^ (-(2 * l))))) hpt
    have hsum_int := integral_add (hD2_int.const_mul (V ^ 2)) (huv_int.const_mul (V ^ (-(2 * l))))
    rw [integral_const_mul, integral_const_mul] at hsum_int
    exact hmono.trans_eq hsum_int
  have hcs := integral_mul_le_sqrt_mul_sqrt hu2_int hv2_int huv_int
  have hD4 : (∫ z, (‖randomDirichlet fc z‖ ^ 2) ^ 2 ∂μ) = multEnergySum f := by
    simpa [← pow_mul] using integral_norm_four_randomDirichlet hf
  have hZ4 : (∫ z, (‖zetaX σ z‖ ^ (2 + 2 * l)) ^ 2 ∂μ) =
      ∫ z, ‖zetaX σ z‖ ^ (4 + 4 * l) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only
      rw [← Real.rpow_natCast (‖zetaX σ z‖ ^ (2 + 2 * l)) 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring)
  rw [hD4, hZ4] at hcs
  have hterm1 : V ^ 2 * (∫ z, ‖randomDirichlet fc z‖ ^ 2 ∂μ) ≤ l2NormSq f * V ^ 2 := by
    rw [mul_comm (V ^ 2)]
    exact mul_le_mul_of_nonneg_right (integral_norm_sq_randomDirichlet_le hf) (sq_nonneg _)
  have hterm2 :
      V ^ (-(2 * l)) * (∫ z, ‖randomDirichlet fc z‖ ^ 2 * ‖zetaX σ z‖ ^ (2 + 2 * l) ∂μ) ≤
        V ^ (-(2 * l)) * Real.sqrt (multEnergySum f) *
          Real.sqrt (∫ z, ‖zetaX σ z‖ ^ (4 + 4 * l) ∂μ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hV.le _)
  exact hint_le.trans (add_le_add hterm1 hterm2)

/-- Combined random-zeta truncation and moment bound for finitely supported `f : ℕ → ℝ`,
`1/2 < σ < 3/4`, `V > 0`, and `1 ≤ l`:
`𝔼[|D_f(X) ζ_X(σ)|²] ≤ ‖f‖₂² V² + V^(-2l) (𝔼[|D_f(X)|⁴])^(1/2) ((σ - 1/2)⁻¹)^(2(l+1)² + β(l+1))`. -/
theorem integral_norm_sq_randomDirichlet_mul_zetaX_bound {f : ℕ → ℝ}
    (hf : (Function.support f).Finite) {σ V l : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 3 / 4)
    (hV : 0 < V) (hl : 1 ≤ l) :
    (∫ z : ℕ → Circle, ‖randomDirichlet (fun n ↦ (f n : ℂ)) z * zetaX σ z‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      l2NormSq f * V ^ 2 +
        V ^ (-(2 * l)) * Real.sqrt (multEnergySum f) *
          Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log (σ - 1 / 2)⁻¹) := by
  have hm := integral_norm_zetaX_rpow_le hσ0 hσ1 (by linarith : 4 ≤ 2 * l + 2)
  rw [show 2 * (2 * l + 2) = 4 + 4 * l by ring] at hm
  have hsq : Real.sqrt (∫ z : ℕ → Circle, ‖zetaX σ z‖ ^ (4 + 4 * l)
        ∂TauCeti.haarProb (ℕ → Circle)) ≤
      Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log (σ - 1 / 2)⁻¹) := by
    refine (Real.sqrt_le_sqrt hm).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  have hle := integral_norm_sq_randomDirichlet_mul_zetaX_le hf hσ0 hσ1 hV hl
  have hnonneg : 0 ≤ V ^ (-(2 * l)) * Real.sqrt (multEnergySum f) :=
    mul_nonneg (Real.rpow_nonneg hV.le _) (Real.sqrt_nonneg _)
  exact hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hnonneg))

end Papers.arxiv_2506_15274
