module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302v1,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02302.Defs

import Papers.arxiv_2505_02302.ExponentialTail
import Papers.arxiv_2505_02302.SeriesModels
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Specific Orlicz Generators and Series Model Approximation (Theorems 3, 4, 5, 7, 8)

Formalizes the Orlicz generator properties for `powerOrliczGen` and `piecewisePowerOrliczGen`
together with Theorems 3, 4, 5, 7, and 8 from:
Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the space $L_p(T)$ of
stochastic processes from $\mathrm{Sub}_\varphi(\Omega)$ decomposable in series with independent
elements* (`arXiv:2505.02302v1`, Sections 2–3, Theorems 3–5, 7–8).

All proofs are established under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_02302.isNOrliczFunction_powerOrliczGen`,
  `Papers.arxiv_2505_02302.hasOrliczDensity_powerOrliczGen`,
  `Papers.arxiv_2505_02302.youngFenchel_powerOrliczGen`,
  `Papers.arxiv_2505_02302.isConvOrder_powerOrliczGen_self`: analytic properties of
  `powerOrliczGen γ` for `1 < γ`.
* `Papers.arxiv_2505_02302.isNOrliczFunction_piecewisePowerOrliczGen`,
  `Papers.arxiv_2505_02302.hasOrliczDensity_piecewisePowerOrliczGen`,
  `Papers.arxiv_2505_02302.youngFenchel_piecewisePowerOrliczGen`,
  `Papers.arxiv_2505_02302.isConvOrder_piecewisePowerOrliczGen_two`: analytic properties of
  `piecewisePowerOrliczGen γ` for `2 < γ`.
* `Papers.arxiv_2505_02302.theorem_3_power_orlicz_approx`: **Theorem 3**.
* `Papers.arxiv_2505_02302.theorem_4_piecewise_orlicz_approx`: **Theorem 4**.
* `Papers.arxiv_2505_02302.theorem_5_series_general_approx`,
  `Papers.arxiv_2505_02302.theorem_5_series_signed_approx`: **Theorem 5**.
* `Papers.arxiv_2505_02302.theorem_7_series_piecewise_approx`: **Theorem 7**.
* `Papers.arxiv_2505_02302.theorem_8_series_power_approx`: **Theorem 8**.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

/-! ### Internal algebraic, calculus, and series-model helpers -/

section Helpers

private lemma abs_convex_combo_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| :=
  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma holderConjugate_of_inv_add_inv {β γ : ℝ} (hγ : 1 < γ)
    (hconj : 1 / β + 1 / γ = 1) : β.HolderConjugate γ := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hβ_ne : β ≠ 0 := by
    intro h0
    simp only [h0, div_zero, zero_add] at hconj
    have : 1 / γ < 1 := (div_lt_one hγ0).mpr hγ
    linarith
  have hmul : β * (γ - 1) = γ := by
    have h1 := hconj
    field_simp [hβ_ne, hγ0.ne'] at h1
    linarith
  have hβ_eq : β = γ / (γ - 1) := eq_div_of_mul_eq hγ1.ne' hmul
  have hβ_gt1 : 1 < β := by
    rw [hβ_eq, one_lt_div hγ1]
    linarith
  exact Real.holderConjugate_iff.mpr ⟨hβ_gt1, by simpa only [one_div] using hconj⟩

private lemma piecewisePowerOrliczGen_eq_sup {γ : ℝ} (hγ : 2 < γ) (t : ℝ) :
    piecewisePowerOrliczGen γ t = max (t ^ 2 / γ) (|t| ^ γ / γ) := by
  have hγ0 : 0 < γ := by linarith
  simp only [piecewisePowerOrliczGen_apply]
  split_ifs with hlt
  · symm
    refine max_eq_left (div_le_div_of_nonneg_right ?_ hγ0.le)
    rw [← sq_abs]
    rcases eq_or_lt_of_le (abs_nonneg t) with habs0 | habs_pos
    · rw [← habs0, Real.zero_rpow (by linarith : γ ≠ 0)]
      norm_num
    · have hpow := Real.rpow_le_rpow_of_exponent_ge habs_pos hlt.le hγ.le
      rwa [Real.rpow_two] at hpow
  · symm
    refine max_eq_right (div_le_div_of_nonneg_right ?_ hγ0.le)
    rw [← sq_abs]
    have hpow := Real.rpow_le_rpow_of_exponent_le (not_lt.mp hlt) hγ.le
    rwa [Real.rpow_two] at hpow

private lemma integral_rpow_sub_one_of_pos {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ v in a..b, v ^ (γ - 1) = b ^ γ / γ - a ^ γ / γ := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hcont_f : Continuous (fun v : ℝ ↦ v ^ (γ - 1)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le
  have hcont_F : ContinuousOn (fun v : ℝ ↦ v ^ γ / γ) (Set.Icc a b) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hγ0.le).div_const γ).continuousOn
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_F ?_
    (hcont_f.intervalIntegrable a b)
  intro x hx
  have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
  have hd := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hx0.ne')).div_const γ
  refine hd.congr_deriv ?_
  exact mul_div_cancel_left₀ _ hγ0.ne'

private lemma memSubPhi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (φ : ℝ → ℝ) : MemSubPhi φ (fun _ : Ω ↦ (0 : ℝ)) P := by
  refine ⟨by simp, ?_⟩
  have h0 : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
  rw [h0, subPhiENorm_zero]
  exact ENNReal.zero_lt_top

private lemma memSubPhi_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {ξ : Ω → ℝ} (hξ : MemSubPhi φ ξ P) (c : ℝ) :
    MemSubPhi φ (fun ω ↦ c * ξ ω) P := by
  refine ⟨by rw [integral_const_mul, hξ.1, mul_zero], ?_⟩
  rw [subPhiENorm_const_mul (fun x _ ↦ hφ.even x) c]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ.2

private lemma memSubPhi_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {ξ η : Ω → ℝ} (hξ : MemSubPhi φ ξ P) (hη : MemSubPhi φ η P) :
    MemSubPhi φ (fun ω ↦ ξ ω + η ω) P := by
  let τ₁ : ℝ≥0 := ⟨tauPhi φ ξ P, tauPhi_nonneg φ ξ P⟩
  let τ₂ : ℝ≥0 := ⟨tauPhi φ η P, tauPhi_nonneg φ η P⟩
  have hMGF₁ : HasSubPhiMGF φ ⊤ ξ τ₁ P := hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 hξ.2
  have hMGF₂ : HasSubPhiMGF φ ⊤ η τ₂ P := hasSubPhiMGF_tauPhi hφ.map_zero hφ.1 hη.2
  have hint_abs : ∀ (Z : Ω → ℝ) (τ : ℝ≥0), HasSubPhiMGF φ ⊤ Z τ P → Integrable Z P := by
    intro Z τ hZ
    obtain ⟨h1, _⟩ := hZ.integrable_and_mgf_le hφ.map_zero (lam := 1) ENNReal.ofReal_lt_top
    obtain ⟨h2, _⟩ := hZ.integrable_and_mgf_le hφ.map_zero (lam := -1) ENNReal.ofReal_lt_top
    have hae : AEMeasurable Z P := by
      simpa using aemeasurable_of_aemeasurable_exp h1.1.aemeasurable
    refine (h1.add h2).mono' hae.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    rcases le_total 0 (Z ω) with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [Real.add_one_le_exp (1 * Z ω), Real.exp_pos (-1 * Z ω)]
    · rw [abs_of_nonpos h0]
      linarith [Real.add_one_le_exp (-1 * Z ω), Real.exp_pos (1 * Z ω)]
  have hmean : P[fun ω ↦ ξ ω + η ω] = 0 := by
    rw [integral_add (hint_abs ξ τ₁ hMGF₁) (hint_abs η τ₂ hMGF₂), hξ.1, hη.1, add_zero]
  have hbound : subPhiENorm φ ⊤ (fun ω ↦ ξ ω + η ω) P ≤ ((τ₁ + τ₂ : ℝ≥0) : ℝ≥0∞) := by
    refine subPhiENorm_le_of_hasSubPhiMGF ?_
    by_cases hτ₁ : τ₁ = 0
    · rw [hτ₁, zero_add]
      have hMGF₁0 : HasSubPhiMGF φ ⊤ ξ 0 P := hτ₁ ▸ hMGF₁
      exact hMGF₂.congr (by
        filter_upwards [hMGF₁0.ae_eq_zero_of_zero] with ω hω
        simp [hω])
    by_cases hτ₂ : τ₂ = 0
    · rw [hτ₂, add_zero]
      have hMGF₂0 : HasSubPhiMGF φ ⊤ η 0 P := hτ₂ ▸ hMGF₂
      exact hMGF₁.congr (by
        filter_upwards [hMGF₂0.ae_eq_zero_of_zero] with ω hω
        simp [hω])
    have h1pos : 0 < τ₁ := pos_iff_ne_zero.mpr hτ₁
    have h2pos : 0 < τ₂ := pos_iff_ne_zero.mpr hτ₂
    refine ⟨fun h0 ↦ absurd h0 (add_pos h1pos h2pos).ne', fun _ lam _ ↦ ?_⟩
    set r : ℝ := ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₁ : ℝ)
    set q : ℝ := ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₂ : ℝ)
    have h1ne : (τ₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h1pos).ne'
    have h2ne : (τ₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h2pos).ne'
    have hr1 : 1 < r := (one_lt_div (NNReal.coe_pos.mpr h1pos)).mpr
      (by linarith [NNReal.coe_pos.mpr h2pos])
    have hr_ne : r ≠ 0 := (zero_lt_one.trans hr1).ne'
    have hq1 : 1 < q := (one_lt_div (NNReal.coe_pos.mpr h2pos)).mpr
      (by linarith [NNReal.coe_pos.mpr h1pos])
    have hq_ne : q ≠ 0 := (zero_lt_one.trans hq1).ne'
    have hrq_eq : 1 / r + 1 / q = 1 := by
      have hsum_ne : (τ₁ : ℝ) + (τ₂ : ℝ) ≠ 0 :=
        (add_pos (NNReal.coe_pos.mpr h1pos) (NNReal.coe_pos.mpr h2pos)).ne'
      dsimp [r, q]
      field_simp [h1ne, h2ne, hsum_ne]
    have hrq : r.HolderConjugate q :=
      Real.holderConjugate_iff.mpr ⟨hr1, by simpa only [one_div] using hrq_eq⟩
    obtain ⟨hint₁, hmgf₁⟩ := hMGF₁.2 h1pos (r * lam) ENNReal.ofReal_lt_top
    obtain ⟨hint₂, hmgf₂⟩ := hMGF₂.2 h2pos (q * lam) ENNReal.ofReal_lt_top
    have hae_ξ : AEMeasurable (fun ω ↦ lam * ξ ω) P := by
      have h1 := (aemeasurable_of_aemeasurable_exp hint₁.1.aemeasurable).const_mul r⁻¹
      refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      field_simp [hr_ne]
    have hae_η : AEMeasurable (fun ω ↦ lam * η ω) P := by
      have h2 := (aemeasurable_of_aemeasurable_exp hint₂.1.aemeasurable).const_mul q⁻¹
      refine h2.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      field_simp [hq_ne]
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P hrq
      (f := fun ω ↦ ENNReal.ofReal (Real.exp (lam * ξ ω)))
      (g := fun ω ↦ ENNReal.ofReal (Real.exp (lam * η ω)))
      (ENNReal.measurable_ofReal.comp_aemeasurable hae_ξ.exp)
      (ENNReal.measurable_ofReal.comp_aemeasurable hae_η.exp)
    have hpow : ∀ (s : ℝ) (Z : Ω → ℝ) (ω : Ω),
        (ENNReal.ofReal (Real.exp (lam * Z ω))) ^ s =
          ENNReal.ofReal (Real.exp (s * lam * Z ω)) := fun s Z ω ↦ by
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (lam * ξ ω)) *
        ENNReal.ofReal (Real.exp (lam * η ω)) =
        ENNReal.ofReal (Real.exp (lam * (ξ ω + η ω))) := fun ω ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
    simp_rw [Pi.mul_apply, hprod, hpow r ξ, hpow q η] at hHolder
    rw [← ofReal_integral_eq_lintegral_ofReal hint₁ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hint₂ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      at hHolder
    rw [show r * lam * (τ₁ : ℝ) = lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ) by
      simp only [r, NNReal.coe_add]; field_simp] at hmgf₁
    rw [show q * lam * (τ₂ : ℝ) = lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ) by
      simp only [q, NNReal.coe_add]; field_simp] at hmgf₂
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (ξ ω + η ω))) ∂P ≤
        ENNReal.ofReal (Real.exp (φ (lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ)))) :=
      hHolder.trans <| (mul_le_mul
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmgf₁) (by positivity))
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmgf₂) (by positivity))
        zero_le zero_le).trans_eq
        ((ENNReal.rpow_add_of_nonneg (1 / r) (1 / q) (by positivity) (by positivity)).symm.trans
          (by rw [hrq_eq, ENNReal.rpow_one]))
    have hae_sum : AEMeasurable (fun ω ↦ lam * (ξ ω + η ω)) P :=
      (hae_ξ.add hae_η).congr (Eventually.of_forall fun ω ↦ (mul_add lam (ξ ω) (η ω)).symm)
    have hint_sum : Integrable (fun ω ↦ Real.exp (lam * (ξ ω + η ω))) P :=
      ⟨hae_sum.exp.aestronglyMeasurable,
       by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
    exact ⟨hint_sum, by
      rwa [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, mgf,
        ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]⟩
  exact ⟨hmean, lt_of_le_of_lt hbound ENNReal.coe_lt_top⟩

private lemma memSubPhi_seriesModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    (aHat : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    MemSubPhi φ (seriesModel ξ aHat N t) P := by
  induction N with
  | zero =>
    have h0 : seriesModel ξ aHat 0 t = fun _ : Ω ↦ (0 : ℝ) := by
      ext ω
      simp [seriesModel_apply]
    rw [h0]
    exact memSubPhi_zero φ
  | succ N ih =>
    have hstep : seriesModel ξ aHat (N + 1) t =
        fun ω ↦ seriesModel ξ aHat N t ω + aHat N t * ξ N ω := by
      ext ω
      simp [seriesModel_apply, Finset.sum_range_succ, mul_comm]
    rw [hstep]
    exact memSubPhi_add hφ ih (memSubPhi_const_mul hφ (hξ N) (aHat N t))

private lemma aestronglyMeasurable_seriesModel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ}
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    {aHat : ℕ → ℝ → ℝ} (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) μ)
    (N : ℕ) :
    AEStronglyMeasurable (Function.uncurry (seriesModel ξ aHat N)) (μ.prod P) := by
  induction N with
  | zero =>
    have h0 : Function.uncurry (seriesModel ξ aHat 0) = fun _ : ℝ × Ω ↦ (0 : ℝ) := by
      ext ⟨t, ω⟩
      simp [Function.uncurry, seriesModel_apply]
    rw [h0]
    exact aestronglyMeasurable_const
  | succ N ih =>
    have hstep : Function.uncurry (seriesModel ξ aHat (N + 1)) =
        fun p : ℝ × Ω ↦ Function.uncurry (seriesModel ξ aHat N) p + ξ N p.2 * aHat N p.1 := by
      ext ⟨t, ω⟩
      simp [Function.uncurry, seriesModel_apply, Finset.sum_range_succ]
    rw [hstep]
    exact ih.add ((hξ_meas N).comp_snd.aestronglyMeasurable.mul (haHat_meas N).comp_fst)

end Helpers

/-! ### Analytic Properties of Specific Orlicz Generators -/

section GeneratorProperties

/-- **Power Orlicz generator is an $N$-Orlicz function** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
lines 167–169, 311–313): for `1 < γ`, `powerOrliczGen γ t = |t|^γ / γ` is an $N$-Orlicz
function. Established under standard Lean axioms. -/
theorem isNOrliczFunction_powerOrliczGen {γ : ℝ} (hγ : 1 < γ) :
    IsNOrliczFunction (powerOrliczGen γ) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_abs.rpow_const fun _ ↦ Or.inr hγ0.le).div_const γ
  · intro x
    simp [powerOrliczGen_apply, abs_neg]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, powerOrliczGen_apply]
    have h1 : |a * x + b * y| ^ γ ≤ (a * |x| + b * |y|) ^ γ :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_convex_combo_le ha hb) hγ0.le
    have h2 : (a * |x| + b * |y|) ^ γ ≤ a * |x| ^ γ + b * |y| ^ γ := by
      simpa only [smul_eq_mul] using
        (convexOn_rpow hγ.le).2 (Set.mem_Ici.mpr (abs_nonneg x))
          (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
    calc |a * x + b * y| ^ γ / γ ≤ (a * |x| + b * |y|) ^ γ / γ :=
          div_le_div_of_nonneg_right h1 hγ0.le
      _ ≤ (a * |x| ^ γ + b * |y| ^ γ) / γ := div_le_div_of_nonneg_right h2 hγ0.le
      _ = a * (|x| ^ γ / γ) + b * (|y| ^ γ / γ) := by ring
  · intro x hx y hy hxy
    simp only [powerOrliczGen_apply, abs_of_nonneg hx, abs_of_nonneg hy]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx hxy hγ0) hγ0
  · simp [powerOrliczGen_apply, Real.zero_rpow hγ0.ne']
  · have hlim0 : Tendsto (fun x : ℝ ↦ x ^ (γ - 1) / γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ x ^ (γ - 1) / γ) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le).div_const γ
      simpa [Real.zero_rpow hγ1.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [powerOrliczGen_apply, abs_of_pos hx, div_div, Real.rpow_sub hx, Real.rpow_one]
    field_simp [hx.ne', hγ0.ne']
  · have hlimTop : Tendsto (fun x : ℝ ↦ x ^ (γ - 1) / γ) atTop atTop :=
      (tendsto_rpow_atTop hγ1).atTop_div_const hγ0
    refine hlimTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [powerOrliczGen_apply, abs_of_pos hx, div_div, Real.rpow_sub hx, Real.rpow_one]
    field_simp [hx.ne', hγ0.ne']

/-- **Orlicz density of `powerOrliczGen`** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, line 184):
for `1 < γ`, `powerOrliczGen γ` admits the monotone right-continuous density
`f(t) = if 0 < t then t ^ (γ - 1) else 0` on `(0, ∞)`. Established under standard Lean axioms. -/
theorem hasOrliczDensity_powerOrliczGen {γ : ℝ} (hγ : 1 < γ) :
    HasOrliczDensity (powerOrliczGen γ) (fun t ↦ if 0 < t then t ^ (γ - 1) else 0) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy, ↓reduceIte]
    exact Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hxy hγ1.le
  · intro x hx
    have hcont : Continuous (fun t : ℝ ↦ t ^ (γ - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (γ - 1)) (𝓝[≥] x) (𝓝 (x ^ (γ - 1))) :=
      (hcont.tendsto x).mono_left nhdsWithin_le_nhds
    simp only [hx, ↓reduceIte]
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with t ht
    simp [Set.mem_Ioi.mp ht]
  · intro u hu
    have heq : Set.EqOn (fun t : ℝ ↦ if 0 < t then t ^ (γ - 1) else 0)
        (fun t : ℝ ↦ t ^ (γ - 1)) (Set.uIcc 0 u) := by
      intro t ht
      rw [Set.uIcc_of_le hu.le] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [Real.zero_rpow hγ1.ne']
      · simp [ht0]
    have hcont : Continuous (fun t : ℝ ↦ t ^ (γ - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le
    refine ⟨(hcont.intervalIntegrable 0 u).congr
      (fun t ht ↦ (heq (Set.uIoc_subset_uIcc ht)).symm), ?_⟩
    rw [intervalIntegral.integral_congr heq, integral_rpow_sub_one_of_pos hγ le_rfl hu.le]
    simp [powerOrliczGen_apply, abs_of_pos hu, Real.zero_rpow hγ0.ne']

/-- **Young–Fenchel transform of `powerOrliczGen`** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
line 180): for `1 < γ`, `1 / β + 1 / γ = 1`, and `0 ≤ u`,
`youngFenchel (powerOrliczGen γ) u = u ^ β / β`. Established under standard Lean axioms. -/
theorem youngFenchel_powerOrliczGen {γ β u : ℝ} (hγ : 1 < γ) (hconj : 1 / β + 1 / γ = 1)
    (hu : 0 ≤ u) :
    youngFenchel (powerOrliczGen γ) u = u ^ β / β := by
  have hγ0 : 0 < γ := by linarith
  have hconj' : β.HolderConjugate γ := holderConjugate_of_inv_add_inv hγ hconj
  have hβ0 : 0 < β := hconj'.pos
  have hrel : (β - 1) * γ = β := by
    have h1 := hconj
    field_simp [hβ0.ne', hγ0.ne'] at h1
    linarith
  have hmem : u ^ β / β ∈ Set.range (fun y : ℝ ↦ u * y - powerOrliczGen γ y) := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · refine ⟨0, ?_⟩
      simp [powerOrliczGen_apply, Real.zero_rpow hγ0.ne', Real.zero_rpow hβ0.ne']
    · refine ⟨u ^ (β - 1), ?_⟩
      have hy_pos : 0 < u ^ (β - 1) := Real.rpow_pos_of_pos hu_pos _
      simp only [powerOrliczGen_apply, abs_of_pos hy_pos]
      have hmul1 : u * u ^ (β - 1) = u ^ β := by
        calc u * u ^ (β - 1) = u ^ (1 : ℝ) * u ^ (β - 1) := by rw [Real.rpow_one]
          _ = u ^ (1 + (β - 1)) := (Real.rpow_add hu_pos _ _).symm
          _ = u ^ β := by ring_nf
      have hmul2 : (u ^ (β - 1)) ^ γ = u ^ β := by
        rw [← Real.rpow_mul hu_pos.le, hrel]
      rw [hmul1, hmul2]
      have hdiv_eq : u ^ β - u ^ β / γ = u ^ β * (1 - 1 / γ) := by ring
      rw [hdiv_eq, show (1 : ℝ) - 1 / γ = 1 / β by linarith]
      ring
  refine le_antisymm ?_ (le_csSup ⟨u ^ β / β, ?_⟩ hmem)
  · refine csSup_le ⟨u ^ β / β, hmem⟩ ?_
    rintro _ ⟨y, rfl⟩
    have hyoung := Real.young_inequality u y hconj'
    rw [abs_of_nonneg hu] at hyoung
    simp only [powerOrliczGen_apply]
    linarith
  · rintro _ ⟨y, rfl⟩
    have hyoung := Real.young_inequality u y hconj'
    rw [abs_of_nonneg hu] at hyoung
    simp only [powerOrliczGen_apply]
    linarith

/-- **$\mathrm{Conv}_\gamma$ property of `powerOrliczGen`**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 311–328): for `1 < γ`, `powerOrliczGen γ` belongs to
$\mathrm{Conv}_\gamma$ on `⊤`. Established under standard Lean axioms. -/
theorem isConvOrder_powerOrliczGen_self {γ : ℝ} (hγ : 1 < γ) :
    IsConvOrder (powerOrliczGen γ) ⊤ γ := by
  have hγ0 : 0 < γ := by linarith
  rw [isConvOrder_iff]
  have hdom : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / γ)) < ⊤} = Set.Ici 0 := by
    ext x
    simp
  rw [hdom]
  have hconv_inv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ γ⁻¹ * x) :=
    (convexOn_id (convex_Ici (0 : ℝ))).smul (inv_nonneg.mpr hγ0.le)
  refine hconv_inv.congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hrpow_nn : 0 ≤ x ^ (1 / γ) := Real.rpow_nonneg hx0 _
  simp only [powerOrliczGen_apply, abs_of_nonneg hrpow_nn]
  rw [← Real.rpow_mul hx0, one_div_mul_cancel hγ0.ne', Real.rpow_one, div_eq_inv_mul]

/-- **Piecewise quadratic-power generator is an $N$-Orlicz function**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 191–193, 287–289): for `2 < γ`,
`piecewisePowerOrliczGen γ` is an $N$-Orlicz function. Established under standard Lean axioms. -/
theorem isNOrliczFunction_piecewisePowerOrliczGen {γ : ℝ} (hγ : 2 < γ) :
    IsNOrliczFunction (piecewisePowerOrliczGen γ) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 1 < γ := by linarith
  have hpowN := isNOrliczFunction_powerOrliczGen hγ1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous (fun t : ℝ ↦ t ^ 2 / γ) := (continuous_pow 2).div_const γ
    have h2 : Continuous (fun t : ℝ ↦ |t| ^ γ / γ) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hγ0.le).div_const γ
    refine Continuous.if (fun t ht ↦ ?_) h1 h2
    have hcl : t ∈ closure {x : ℝ | |x| < 1} := ht.1
    have hnot : t ∉ interior {x : ℝ | |x| < 1} := ht.2
    rw [(isOpen_lt continuous_abs continuous_const).interior_eq] at hnot
    have hle : |t| ≤ 1 :=
      (closure_minimal (s := {x : ℝ | |x| < 1}) (t := {x : ℝ | |x| ≤ 1})
        (fun _ (hx : |_| < 1) ↦ hx.le) (isClosed_le continuous_abs continuous_const)) hcl
    have habs : |t| = 1 := le_antisymm hle (not_lt.mp hnot)
    rw [← sq_abs, habs, one_pow, Real.one_rpow]
  · intro x
    simp [piecewisePowerOrliczGen_apply, abs_neg]
  · have hconv1 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2 / γ) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hsq := (Even.convexOn_pow (by decide : Even 2)).2 (Set.mem_univ x) (Set.mem_univ y)
        ha hb hab
      simp only [smul_eq_mul] at hsq
      calc (a * x + b * y) ^ 2 / γ ≤ (a * x ^ 2 + b * y ^ 2) / γ :=
            div_le_div_of_nonneg_right hsq hγ0.le
        _ = a * (x ^ 2 / γ) + b * (y ^ 2 / γ) := by ring
    have hconv2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ γ / γ) := hpowN.2.2.1
    exact (hconv1.sup hconv2).congr fun t _ ↦ (piecewisePowerOrliczGen_eq_sup hγ t).symm
  · intro x hx y hy hxy
    rw [piecewisePowerOrliczGen_eq_sup hγ x, piecewisePowerOrliczGen_eq_sup hγ y]
    have h1 : x ^ 2 / γ < y ^ 2 / γ :=
      div_lt_div_of_pos_right
        (sq_lt_sq.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact hxy)) hγ0
    have h2 : |x| ^ γ / γ < |y| ^ γ / γ := hpowN.2.2.2.1 hx hy hxy
    exact max_lt_max h1 h2
  · simp [piecewisePowerOrliczGen_apply]
  · have hlim0 : Tendsto (fun x : ℝ ↦ x / γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_id.div_const γ).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim0.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    filter_upwards [hmem] with x hx
    simp only [piecewisePowerOrliczGen_apply, abs_of_pos hx.1, hx.2, ↓reduceIte]
    field_simp [hx.1.ne', hγ0.ne']
  · refine hpowN.2.2.2.2.2.2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hnot : ¬(|x| < 1) := not_lt.mpr (hx.le.trans (le_abs_self x))
    simp [piecewisePowerOrliczGen_apply, powerOrliczGen_apply, hnot]

/-- **Orlicz density of `piecewisePowerOrliczGen`** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
lines 206–224): for `2 < γ`, `piecewisePowerOrliczGen γ` admits the monotone right-continuous
density `f(t) = if t < 1 then (2 / γ) * t else t ^ (γ - 1)` on `(0, ∞)`. Established under
standard Lean axioms. -/
theorem hasOrliczDensity_piecewisePowerOrliczGen {γ : ℝ} (hγ : 2 < γ) :
    HasOrliczDensity (piecewisePowerOrliczGen γ)
      (fun t ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1)) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    dsimp only
    split_ifs with hx1 hy1 hy1
    · exact mul_le_mul_of_nonneg_left hxy (by positivity)
    · have h1 : (2 / γ) * x ≤ 1 := by
        have h2 : (2 / γ) * x ≤ 2 / γ := mul_le_of_le_one_right (by positivity) hx1.le
        have h3 : 2 / γ ≤ 1 := (div_le_one hγ0).mpr hγ.le
        linarith
      have h2 : 1 ≤ y ^ (γ - 1) := Real.one_le_rpow (not_lt.mp hy1) hγ1.le
      linarith
    · linarith
    · exact Real.rpow_le_rpow hx0.le hxy hγ1.le
  · intro x hx
    by_cases hx1 : x < 1
    · have hcont : Continuous (fun t : ℝ ↦ (2 / γ) * t) := continuous_const.mul continuous_id
      have hlim : Tendsto (fun t : ℝ ↦ (2 / γ) * t) (𝓝[≥] x) (𝓝 ((2 / γ) * x)) :=
        (hcont.tendsto x).mono_left nhdsWithin_le_nhds
      simp only [hx1, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx1)] with t ht
      simp [Set.mem_Iio.mp ht]
    · have hcont : Continuous (fun t : ℝ ↦ t ^ (γ - 1)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le
      have hlim : Tendsto (fun t : ℝ ↦ t ^ (γ - 1)) (𝓝[≥] x) (𝓝 (x ^ (γ - 1))) :=
        (hcont.tendsto x).mono_left nhdsWithin_le_nhds
      simp only [hx1, ↓reduceIte]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hnot : ¬(t < 1) := not_lt.mpr ((not_lt.mp hx1).trans (Set.mem_Ici.mp ht))
      simp [hnot]
  · have h_le_one : ∀ u : ℝ, 0 < u → u ≤ 1 →
        IntervalIntegrable (fun t : ℝ ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1)) volume 0 u ∧
          (∫ t in (0 : ℝ)..u, if t < 1 then (2 / γ) * t else t ^ (γ - 1)) = u ^ 2 / γ := by
      intro u hu hu1
      have hcont : Continuous (fun t : ℝ ↦ (2 / γ) * t) := continuous_const.mul continuous_id
      have hae_pt : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc 0 u →
          (2 / γ) * t = if t < 1 then (2 / γ) * t else t ^ (γ - 1) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with t ht htu
        rw [Set.uIoc_of_le hu.le] at htu
        have ht1 : t < 1 := lt_of_lt_of_le (lt_of_le_of_ne htu.2 ht) hu1
        simp [ht1]
      have hae : (fun t : ℝ ↦ (2 / γ) * t) =ᶠ[ae (volume.restrict (Set.uIoc 0 u))]
          fun t : ℝ ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1) :=
        (ae_restrict_iff' measurableSet_uIoc).mpr hae_pt
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1)) volume 0 u :=
        (hcont.intervalIntegrable 0 u).congr_ae hae
      have hval :
          (∫ t in (0 : ℝ)..u, if t < 1 then (2 / γ) * t else t ^ (γ - 1)) = u ^ 2 / γ := by
        rw [← intervalIntegral.integral_congr_ae hae_pt]
        have hcont_F : ContinuousOn (fun t : ℝ ↦ t ^ 2 / γ) (Set.Icc 0 u) :=
          ((continuous_pow 2).div_const γ).continuousOn
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le hcont_F
          (fun x _ ↦ by
            have hd := ((hasDerivAt_pow 2 x).div_const γ)
            refine hd.congr_deriv ?_
            simp only [Nat.cast_ofNat]
            ring) (hcont.intervalIntegrable 0 u)
        simpa using hftc
      exact ⟨hint, hval⟩
    intro u hu
    rcases le_or_gt u 1 with hu1 | hu1
    · obtain ⟨hint, hval⟩ := h_le_one u hu hu1
      refine ⟨hint, hval.trans ?_⟩
      simp only [piecewisePowerOrliczGen_apply, abs_of_pos hu]
      rcases lt_or_eq_of_le hu1 with hlt | rfl
      · simp [hlt]
      · simp
    · obtain ⟨hint1, hval1⟩ := h_le_one 1 zero_lt_one le_rfl
      have heq2 : Set.EqOn (fun t : ℝ ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1))
          (fun t : ℝ ↦ t ^ (γ - 1)) (Set.uIcc 1 u) := by
        intro t ht
        rw [Set.uIcc_of_le hu1.le] at ht
        simp [not_lt.mpr ht.1]
      have hcont2 : Continuous (fun t : ℝ ↦ t ^ (γ - 1)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hγ1.le
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1)) volume 1 u :=
        (hcont2.intervalIntegrable 1 u).congr
          (fun t ht ↦ (heq2 (Set.uIoc_subset_uIcc ht)).symm)
      have hval2 : (∫ t in (1 : ℝ)..u, if t < 1 then (2 / γ) * t else t ^ (γ - 1)) =
          u ^ γ / γ - 1 / γ := by
        rw [intervalIntegral.integral_congr heq2, integral_rpow_sub_one_of_pos (by linarith)
          zero_le_one hu1.le]
        simp
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2]
      have hnot : ¬(u < 1) := not_lt.mpr hu1.le
      simp only [piecewisePowerOrliczGen_apply, abs_of_pos hu, hnot, ↓reduceIte]
      ring

/-- **Young–Fenchel transform of `piecewisePowerOrliczGen` for `u ≥ 1`**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 208–212): for `2 < γ`, `1 / β + 1 / γ = 1`, and
`1 ≤ u`, `youngFenchel (piecewisePowerOrliczGen γ) u = u ^ β / β`. Established under standard
Lean axioms. -/
theorem youngFenchel_piecewisePowerOrliczGen {γ β u : ℝ} (hγ : 2 < γ) (hconj : 1 / β + 1 / γ = 1)
    (hu : 1 ≤ u) :
    youngFenchel (piecewisePowerOrliczGen γ) u = u ^ β / β := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 1 < γ := by linarith
  have hconj' : β.HolderConjugate γ := holderConjugate_of_inv_add_inv hγ1 hconj
  have hβ0 : 0 < β := hconj'.pos
  have hβ1 : 1 < β := hconj'.lt
  have hrel : (β - 1) * γ = β := by
    have h1 := hconj
    field_simp [hβ0.ne', hγ0.ne'] at h1
    linarith
  let y₀ : ℝ := u ^ (β - 1)
  have hy₀_ge1 : 1 ≤ y₀ := Real.one_le_rpow hu (by linarith)
  have hy₀_not_lt1 : ¬(|y₀| < 1) :=
    not_lt.mpr (hy₀_ge1.trans (le_abs_self y₀))
  have hpiece_eq : piecewisePowerOrliczGen γ y₀ = powerOrliczGen γ y₀ := by
    simp [piecewisePowerOrliczGen_apply, powerOrliczGen_apply, hy₀_not_lt1]
  have hmem : u * y₀ - piecewisePowerOrliczGen γ y₀ ∈
      Set.range (fun y : ℝ ↦ u * y - piecewisePowerOrliczGen γ y) := ⟨y₀, rfl⟩
  have heq_y₀ : u * y₀ - piecewisePowerOrliczGen γ y₀ = u ^ β / β := by
    rw [hpiece_eq]
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hy₀_pos : 0 < y₀ := zero_lt_one.trans_le hy₀_ge1
    simp only [y₀, powerOrliczGen_apply, abs_of_pos hy₀_pos]
    have hmul1 : u * u ^ (β - 1) = u ^ β := by
      calc u * u ^ (β - 1) = u ^ (1 : ℝ) * u ^ (β - 1) := by rw [Real.rpow_one]
        _ = u ^ (1 + (β - 1)) := (Real.rpow_add hu_pos _ _).symm
        _ = u ^ β := by ring_nf
    have hmul2 : (u ^ (β - 1)) ^ γ = u ^ β := by
      rw [← Real.rpow_mul hu_pos.le, hrel]
    rw [hmul1, hmul2]
    have hdiv_eq : u ^ β - u ^ β / γ = u ^ β * (1 - 1 / γ) := by ring
    rw [hdiv_eq, show (1 : ℝ) - 1 / γ = 1 / β by linarith]
    ring
  refine le_antisymm ?_ (heq_y₀ ▸ le_csSup ⟨u ^ β / β, ?_⟩ hmem)
  · refine csSup_le ⟨u * y₀ - piecewisePowerOrliczGen γ y₀, hmem⟩ ?_
    rintro _ ⟨y, rfl⟩
    have hge : powerOrliczGen γ y ≤ piecewisePowerOrliczGen γ y := by
      rw [piecewisePowerOrliczGen_eq_sup hγ y, powerOrliczGen_apply]
      exact le_max_right _ _
    have hyoung := Real.young_inequality u y hconj'
    rw [abs_of_nonneg (zero_le_one.trans hu)] at hyoung
    simp only [powerOrliczGen_apply] at hge
    linarith
  · rintro _ ⟨y, rfl⟩
    have hge : powerOrliczGen γ y ≤ piecewisePowerOrliczGen γ y := by
      rw [piecewisePowerOrliczGen_eq_sup hγ y, powerOrliczGen_apply]
      exact le_max_right _ _
    have hyoung := Real.young_inequality u y hconj'
    rw [abs_of_nonneg (zero_le_one.trans hu)] at hyoung
    simp only [powerOrliczGen_apply] at hge
    linarith

/-- **$\mathrm{Conv}_2$ property of `piecewisePowerOrliczGen`**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 299–307): for `2 < γ`, `piecewisePowerOrliczGen γ`
belongs to $\mathrm{Conv}_2$ on `⊤`. Established under standard Lean axioms. -/
theorem isConvOrder_piecewisePowerOrliczGen_two {γ : ℝ} (hγ : 2 < γ) :
    IsConvOrder (piecewisePowerOrliczGen γ) ⊤ 2 := by
  have hγ0 : 0 < γ := by linarith
  rw [isConvOrder_iff]
  have hdom : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < ⊤} = Set.Ici 0 := by
    ext x
    simp
  rw [hdom]
  have hconv1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ γ⁻¹ * x) :=
    (convexOn_id (convex_Ici 0)).smul (inv_nonneg.mpr hγ0.le)
  have hconv2 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ γ⁻¹ * x ^ (γ / 2)) :=
    (convexOn_rpow (by linarith : (1 : ℝ) ≤ γ / 2)).smul (inv_nonneg.mpr hγ0.le)
  refine (hconv1.sup hconv2).congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hrpow_nn : 0 ≤ x ^ (1 / (2 : ℝ)) := Real.rpow_nonneg hx0 _
  change max (γ⁻¹ * x) (γ⁻¹ * x ^ (γ / 2)) = piecewisePowerOrliczGen γ (x ^ (1 / (2 : ℝ)))
  have hsup := piecewisePowerOrliczGen_eq_sup hγ (x ^ (1 / (2 : ℝ)))
  rw [hsup, abs_of_nonneg hrpow_nn]
  have hsq : (x ^ (1 / (2 : ℝ))) ^ 2 = x := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx0]
    norm_num
  have hpow : (x ^ (1 / (2 : ℝ))) ^ γ = x ^ (γ / 2) := by
    rw [← Real.rpow_mul hx0]
    congr 1
    ring
  rw [hsq, hpow]
  congr 1
  · rw [div_eq_inv_mul]
  · rw [div_eq_inv_mul (x ^ (γ / 2)) γ]

end GeneratorProperties

/-! ### Theorems 3, 4, 5, 7, and 8 -/

section MainTheorems

/-- **Theorem 3** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 166–188):
for `φ(t) = |t|^γ / γ` with `1 < γ ≤ 2` and `1 / β + 1 / γ = 1`, if
`c_N ≤ δ / (β ln(2 / α))^{p / β}` and `c_N < δ / p^{p(1 - 1/γ)}`, then `X_N` approximates `X`
with reliability `1 - α` and accuracy `δ^{1/p}` in `L_p(0, T)`. Handles both `0 < c_N` and
`c_N = 0`. Established under standard Lean axioms. -/
theorem theorem_3_power_orlicz_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ cN : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {X XN : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hXN_meas : AEStronglyMeasurable (Function.uncurry XN)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi (powerOrliczGen γ) (X t) P)
    (hXN_sub : ∀ t : ℝ, MemSubPhi (powerOrliczGen γ) (XN t) P)
    (hcN_int : Integrable (fun t : ℝ ↦ (tauPhi (powerOrliczGen γ) (fun ω ↦ X t ω - XN t ω) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T, (tauPhi (powerOrliczGen γ) (fun ω ↦ X t ω - XN t ω) P) ^ p)
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X XN p α (δ ^ (1 / p)) P := by
  have hcN_nn : 0 ≤ cN := by
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le]
    exact integral_nonneg fun t ↦ Real.rpow_nonneg (tauPhi_nonneg _ _ _) p
  rcases eq_or_lt_of_le hcN_nn with hcN0 | hcN_pos
  · have hcN0' : ∫ t : ℝ, (tauPhi (powerOrliczGen γ) (fun ω ↦ X t ω - XN t ω) P) ^ p ∂
        (volume.restrict (Set.Ioc (0 : ℝ) T)) = 0 := by
      rw [← intervalIntegral.integral_of_le hT.le, ← hcN_eq, ← hcN0]
    have hres := theorem_2_general_lp_approx_zero hp hα1.le hδ
      (isNOrliczFunction_powerOrliczGen hγ1) hX_meas hXN_meas hX_sub hXN_sub hcN_int hcN0'
    rw [approxInLpMeasure_def] at hres
    rw [approxInLp_def]
    simpa only [intervalIntegral.integral_of_le hT.le] using hres
  · have hγ0 : 0 < γ := by linarith
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hβ2 : 2 ≤ β := by
      have hinv_le : 1 / 2 ≤ 1 / γ := one_div_le_one_div_of_le hγ0 hγ2
      have hβ_pos : 0 < β := by
        by_contra! hle
        have h1 : 1 / β ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
        have h2 : 1 / γ < 1 := (div_lt_one hγ0).mpr hγ1
        linarith
      exact (one_div_le_one_div hβ_pos zero_lt_two).mp (by linarith)
    have hβ0 : 0 < β := by linarith
    have hleg : Real.log (2 / α) ≤ youngFenchel (powerOrliczGen γ) ((δ / cN) ^ (1 / p)) := by
      have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα1).mpr hα2)
      set L : ℝ := β * Real.log (2 / α)
      have hL_pos : 0 < L := mul_pos hβ0 hlog_pos
      have hL_pow_pos : 0 < L ^ (p / β) := Real.rpow_pos_of_pos hL_pos _
      have h1 : L ^ (p / β) ≤ δ / cN := by
        rw [le_div_iff₀ hcN_pos]
        have h2 := (le_div_iff₀ hL_pow_pos).mp hcN_le1
        linarith
      have h2 := Real.rpow_le_rpow hL_pow_pos.le h1 (div_nonneg hβ0.le hp0.le)
      rw [← Real.rpow_mul hL_pos.le, div_mul_div_cancel₀ hβ0.ne', div_self hp0.ne',
        Real.rpow_one] at h2
      have h3 : ((δ / cN) ^ (1 / p)) ^ β = (δ / cN) ^ (β / p) := by
        rw [← Real.rpow_mul (div_nonneg hδ.le hcN_pos.le)]
        congr 1
        ring
      rw [youngFenchel_powerOrliczGen hγ1 hconj (Real.rpow_nonneg (div_nonneg hδ.le hcN_pos.le) _),
        h3, le_div_iff₀ hβ0]
      linarith [show Real.log (2 / α) * β = L by dsimp [L]; ring]
    have hcond : cN * ((fun t ↦ if 0 < t then t ^ (γ - 1) else 0)
        (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ := by
      set x : ℝ := cN ^ (1 / p) * p / δ ^ (1 / p)
      have hx_pos : 0 < x := by positivity
      simp only [hx_pos, ↓reduceIte]
      have hp_pow_pos : 0 < p ^ (p * (1 - 1 / γ)) := Real.rpow_pos_of_pos hp0 _
      have h1 : cN * p ^ (p * (1 - 1 / γ)) < δ := (lt_div_iff₀ hp_pow_pos).mp hcN_lt2
      have h2 : (cN * p ^ (p * (1 - 1 / γ))) ^ γ < δ ^ γ :=
        Real.rpow_lt_rpow (by positivity) h1 hγ0
      rw [Real.mul_rpow hcN_pos.le hp_pow_pos.le, ← Real.rpow_mul hp0.le] at h2
      have hexp_eq : p * (1 - 1 / γ) * γ = (γ - 1) * p := by
        field_simp [hγ0.ne']
      rw [hexp_eq] at h2
      have h3 : cN ^ γ * p ^ ((γ - 1) * p) / δ ^ (γ - 1) < δ := by
        rw [div_lt_iff₀ (Real.rpow_pos_of_pos hδ _)]
        have hδ_split : δ * δ ^ (γ - 1) = δ ^ γ := by
          calc δ * δ ^ (γ - 1) = δ ^ (1 : ℝ) * δ ^ (γ - 1) := by rw [Real.rpow_one]
            _ = δ ^ (1 + (γ - 1)) := (Real.rpow_add hδ _ _).symm
            _ = δ ^ γ := by rw [add_sub_cancel]
        linarith
      have hlhs : cN * (x ^ (γ - 1)) ^ p = cN ^ γ * p ^ ((γ - 1) * p) / δ ^ (γ - 1) := by
        have hx_eq : x = (cN / δ) ^ (1 / p) * p := by
          dsimp [x]
          rw [Real.div_rpow hcN_pos.le hδ.le, div_mul_eq_mul_div]
        rw [hx_eq, ← Real.rpow_mul (by positivity),
          Real.mul_rpow (Real.rpow_nonneg (div_nonneg hcN_pos.le hδ.le) _) hp0.le,
          ← Real.rpow_mul (div_nonneg hcN_pos.le hδ.le),
          show 1 / p * ((γ - 1) * p) = γ - 1 by field_simp [hp0.ne'],
          Real.div_rpow hcN_pos.le hδ.le]
        have hcN_split : cN * cN ^ (γ - 1) = cN ^ γ := by
          calc cN * cN ^ (γ - 1) = cN ^ (1 : ℝ) * cN ^ (γ - 1) := by rw [Real.rpow_one]
            _ = cN ^ (1 + (γ - 1)) := (Real.rpow_add hcN_pos _ _).symm
            _ = cN ^ γ := by ring_nf
        calc cN * (cN ^ (γ - 1) / δ ^ (γ - 1) * p ^ ((γ - 1) * p))
            = (cN * cN ^ (γ - 1)) * p ^ ((γ - 1) * p) / δ ^ (γ - 1) := by ring
          _ = cN ^ γ * p ^ ((γ - 1) * p) / δ ^ (γ - 1) := by rw [hcN_split]
      rwa [hlhs]
    exact theorem_2_general_lp_approx_interval hT hp hα1 hδ
      (isNOrliczFunction_powerOrliczGen hγ1) (hasOrliczDensity_powerOrliczGen hγ1)
      hX_meas hXN_meas hX_sub hXN_sub hcN_int hcN_eq hleg hcond

/-- **Theorem 4** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 190–229):
for the piecewise quadratic-power generator `piecewisePowerOrliczGen γ` (`γ > 2`),
`1 / β + 1 / γ = 1`, and `0 < α < 2`, if
`c_N ≤ δ / (β ln(2 / α))^{p / β}` and `c_N < δ / p^{p(1 - 1/γ)}`, then `X_N` approximates `X`
with reliability `1 - α` and accuracy `δ^{1/p}` in `L_p(0, T)`. Handles both `0 < c_N` and
`c_N = 0`. Established under standard Lean axioms. -/
theorem theorem_4_piecewise_orlicz_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ cN : ℝ} (hγ : 2 < γ) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {X XN : ℝ → Ω → ℝ}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hXN_meas : AEStronglyMeasurable (Function.uncurry XN)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi (piecewisePowerOrliczGen γ) (X t) P)
    (hXN_sub : ∀ t : ℝ, MemSubPhi (piecewisePowerOrliczGen γ) (XN t) P)
    (hcN_int : Integrable
      (fun t : ℝ ↦ (tauPhi (piecewisePowerOrliczGen γ) (fun ω ↦ X t ω - XN t ω) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN =
      ∫ t in (0 : ℝ)..T, (tauPhi (piecewisePowerOrliczGen γ) (fun ω ↦ X t ω - XN t ω) P) ^ p)
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X XN p α (δ ^ (1 / p)) P := by
  have hcN_nn : 0 ≤ cN := by
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le]
    exact integral_nonneg fun t ↦ Real.rpow_nonneg (tauPhi_nonneg _ _ _) p
  rcases eq_or_lt_of_le hcN_nn with hcN0 | hcN_pos
  · have hcN0' : ∫ t : ℝ,
        (tauPhi (piecewisePowerOrliczGen γ) (fun ω ↦ X t ω - XN t ω) P) ^ p ∂
          (volume.restrict (Set.Ioc (0 : ℝ) T)) = 0 := by
      rw [← intervalIntegral.integral_of_le hT.le, ← hcN_eq, ← hcN0]
    have hres := theorem_2_general_lp_approx_zero hp hα1.le hδ
      (isNOrliczFunction_piecewisePowerOrliczGen hγ) hX_meas hXN_meas hX_sub hXN_sub hcN_int hcN0'
    rw [approxInLpMeasure_def] at hres
    rw [approxInLp_def]
    simpa only [intervalIntegral.integral_of_le hT.le] using hres
  · have hγ0 : 0 < γ := by linarith
    have hγ1 : 1 < γ := by linarith
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hconj' : β.HolderConjugate γ := holderConjugate_of_inv_add_inv hγ1 hconj
    have hβ0 : 0 < β := hconj'.pos
    have hleg : Real.log (2 / α) ≤
        youngFenchel (piecewisePowerOrliczGen γ) ((δ / cN) ^ (1 / p)) := by
      have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα1).mpr hα2)
      set L : ℝ := β * Real.log (2 / α)
      have hL_pos : 0 < L := mul_pos hβ0 hlog_pos
      have hL_pow_pos : 0 < L ^ (p / β) := Real.rpow_pos_of_pos hL_pos _
      have h1 : L ^ (p / β) ≤ δ / cN := by
        rw [le_div_iff₀ hcN_pos]
        have h2 := (le_div_iff₀ hL_pow_pos).mp hcN_le1
        linarith
      have h2 := Real.rpow_le_rpow hL_pow_pos.le h1 (div_nonneg hβ0.le hp0.le)
      rw [← Real.rpow_mul hL_pos.le, div_mul_div_cancel₀ hβ0.ne', div_self hp0.ne',
        Real.rpow_one] at h2
      have h3 : ((δ / cN) ^ (1 / p)) ^ β = (δ / cN) ^ (β / p) := by
        rw [← Real.rpow_mul (div_nonneg hδ.le hcN_pos.le)]
        congr 1
        ring
      have hu_ge1 : 1 ≤ (δ / cN) ^ (1 / p) := by
        have hp_exp_ge1 : 1 ≤ p ^ (p * (1 - 1 / γ)) :=
          Real.one_le_rpow hp (mul_nonneg hp0.le (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ1.le)))
        have hcN_lt_δ : cN < δ := lt_of_lt_of_le hcN_lt2 (div_le_self hδ.le hp_exp_ge1)
        exact Real.one_le_rpow ((one_le_div hcN_pos).mpr hcN_lt_δ.le) (one_div_nonneg.mpr hp0.le)
      rw [youngFenchel_piecewisePowerOrliczGen hγ hconj hu_ge1, h3, le_div_iff₀ hβ0]
      linarith [show Real.log (2 / α) * β = L by dsimp [L]; ring]
    have hcond : cN * ((fun t ↦ if t < 1 then (2 / γ) * t else t ^ (γ - 1))
        (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ := by
      set x : ℝ := cN ^ (1 / p) * p / δ ^ (1 / p)
      have hx_pos : 0 < x := by positivity
      by_cases hx1 : x < 1
      · simp only [hx1, ↓reduceIte]
        have hx_pow : x ^ p = cN * p ^ p / δ := by
          dsimp [x]
          rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
            Real.mul_rpow (Real.rpow_nonneg hcN_pos.le _) hp0.le,
            ← Real.rpow_mul hcN_pos.le, ← Real.rpow_mul hδ.le,
            one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one]
        have hcN_pp_lt : cN * p ^ p < δ := by
          have hlt := Real.rpow_lt_rpow hx_pos.le hx1 hp0
          rw [hx_pow, Real.one_rpow, div_lt_one hδ] at hlt
          exact hlt
        have hratio_le1 : (2 / γ) ^ p ≤ 1 :=
          Real.rpow_le_one (by positivity) ((div_le_one hγ0).mpr hγ.le) hp0.le
        have hp_exp_ge1 : 1 ≤ p ^ (p * (1 - 1 / γ)) :=
          Real.one_le_rpow hp (mul_nonneg hp0.le (sub_nonneg.mpr ((div_le_one hγ0).mpr hγ1.le)))
        have hcN_lt_δ : cN < δ := by
          have hdiv_le : δ / p ^ (p * (1 - 1 / γ)) ≤ δ :=
            div_le_self hδ.le hp_exp_ge1
          linarith
        have hstep_lt : cN * (cN * p ^ p / δ) < cN * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one hδ).mpr hcN_pp_lt) hcN_pos
        calc cN * ((2 / γ) * x) ^ p
            = cN * (2 / γ) ^ p * x ^ p := by
              rw [Real.mul_rpow (by positivity) hx_pos.le]; ring
          _ = (cN * (2 / γ) ^ p) * (cN * p ^ p / δ) := by rw [hx_pow]
          _ ≤ (cN * 1) * (cN * p ^ p / δ) := by gcongr
          _ < cN * 1 := by simpa only [mul_one] using hstep_lt
          _ < δ := by linarith
      · simp only [hx1, ↓reduceIte]
        have hp_pow_pos : 0 < p ^ (p * (1 - 1 / γ)) := Real.rpow_pos_of_pos hp0 _
        have h1 : cN * p ^ (p * (1 - 1 / γ)) < δ := (lt_div_iff₀ hp_pow_pos).mp hcN_lt2
        have h2 : (cN * p ^ (p * (1 - 1 / γ))) ^ γ < δ ^ γ :=
          Real.rpow_lt_rpow (by positivity) h1 hγ0
        rw [Real.mul_rpow hcN_pos.le hp_pow_pos.le, ← Real.rpow_mul hp0.le] at h2
        have hexp_eq : p * (1 - 1 / γ) * γ = (γ - 1) * p := by
          field_simp [hγ0.ne']
        rw [hexp_eq] at h2
        have h3 : cN ^ γ * p ^ ((γ - 1) * p) / δ ^ (γ - 1) < δ := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos hδ _)]
          have hδ_split : δ * δ ^ (γ - 1) = δ ^ γ := by
            calc δ * δ ^ (γ - 1) = δ ^ (1 : ℝ) * δ ^ (γ - 1) := by rw [Real.rpow_one]
              _ = δ ^ (1 + (γ - 1)) := (Real.rpow_add hδ _ _).symm
              _ = δ ^ γ := by rw [add_sub_cancel]
          linarith
        have hlhs : cN * (x ^ (γ - 1)) ^ p = cN ^ γ * p ^ ((γ - 1) * p) / δ ^ (γ - 1) := by
          have hx_eq : x = (cN / δ) ^ (1 / p) * p := by
            dsimp [x]
            rw [Real.div_rpow hcN_pos.le hδ.le, div_mul_eq_mul_div]
          rw [hx_eq, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (Real.rpow_nonneg (div_nonneg hcN_pos.le hδ.le) _) hp0.le,
            ← Real.rpow_mul (div_nonneg hcN_pos.le hδ.le),
            show 1 / p * ((γ - 1) * p) = γ - 1 by field_simp [hp0.ne'],
            Real.div_rpow hcN_pos.le hδ.le]
          have hcN_split : cN * cN ^ (γ - 1) = cN ^ γ := by
            calc cN * cN ^ (γ - 1) = cN ^ (1 : ℝ) * cN ^ (γ - 1) := by rw [Real.rpow_one]
              _ = cN ^ (1 + (γ - 1)) := (Real.rpow_add hcN_pos _ _).symm
              _ = cN ^ γ := by ring_nf
          calc cN * (cN ^ (γ - 1) / δ ^ (γ - 1) * p ^ ((γ - 1) * p))
              = (cN * cN ^ (γ - 1)) * p ^ ((γ - 1) * p) / δ ^ (γ - 1) := by ring
            _ = cN ^ γ * p ^ ((γ - 1) * p) / δ ^ (γ - 1) := by rw [hcN_split]
        rwa [hlhs]
    exact theorem_2_general_lp_approx_interval hT hp hα1 hδ
      (isNOrliczFunction_piecewisePowerOrliczGen hγ) (hasOrliczDensity_piecewisePowerOrliczGen hγ)
      hX_meas hXN_meas hX_sub hXN_sub hcN_int hcN_eq hleg hcond

/-- **Theorem 5** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 263–274):
general $L_p(0, T)$ reliability and accuracy criterion specialized to the truncated series model
`seriesModel ξ aHat N`. Established under standard Lean axioms. -/
theorem theorem_5_series_general_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T p α δ cN : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ)
    {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {ξ : ℕ → Ω → ℝ} {aHat : ℕ → ℝ → ℝ} {N : ℕ} {X : ℝ → Ω → ℝ}
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hξ_sub : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi φ (X t) P)
    (hcN_int : Integrable
      (fun t : ℝ ↦ (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN =
      ∫ t in (0 : ℝ)..T, (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p)
    (hleg : Real.log (2 / α) ≤ youngFenchel φ ((δ / cN) ^ (1 / p)))
    (hcond : cN * (f (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    ApproxInLp T X (seriesModel ξ aHat N) p α (δ ^ (1 / p)) P :=
  theorem_2_general_lp_approx_interval hT hp hα hδ hφ hf hX_meas
    (aestronglyMeasurable_seriesModel hξ_meas haHat_meas N) hX_sub
    (memSubPhi_seriesModel hφ hξ_sub aHat N) hcN_int hcN_eq hleg hcond

/-- **Theorem 5 (inverse Young–Fenchel form, equation `(1)`)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 263–274):
when `0 < u_α` satisfies `φ^*(u_α) = ln(2 / α)`, the bound `c_N ≤ δ / u_α^p` together with
`c_N (f(c_N^{1/p} p / δ^{1/p}))^p < δ` implies `ApproxInLp T X (seriesModel ξ aHat N) p α
(δ^{1/p}) P`, including `c_N = 0`. Established under standard Lean axioms. -/
theorem theorem_5_series_general_approx_of_le_div_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T p α δ cN uα : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ)
    (huα : 0 < uα)
    {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {ξ : ℕ → Ω → ℝ} {aHat : ℕ → ℝ → ℝ} {N : ℕ} {X : ℝ → Ω → ℝ}
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hξ_sub : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi φ (X t) P)
    (hcN_int : Integrable
      (fun t : ℝ ↦ (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN =
      ∫ t in (0 : ℝ)..T, (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p)
    (huα_eq : youngFenchel φ uα = Real.log (2 / α))
    (hcN_le : cN ≤ δ / uα ^ p)
    (hcond : cN * (f (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    ApproxInLp T X (seriesModel ξ aHat N) p α (δ ^ (1 / p)) P := by
  have hcN_eq' : cN = ∫ t : ℝ, (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p ∂
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le]
  have hres := theorem_2_general_lp_approx_of_le_div_rpow hp hα hδ huα hφ hf hX_meas
    (aestronglyMeasurable_seriesModel hξ_meas haHat_meas N) hX_sub
    (memSubPhi_seriesModel hφ hξ_sub aHat N) hcN_int hcN_eq' huα_eq hcN_le hcond
  rw [approxInLpMeasure_def] at hres
  rw [approxInLp_def]
  simpa only [intervalIntegral.integral_of_le hT.le] using hres

/-- **Theorem 5 (signed-series form)** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 254–274):
for a series process `X(t) = ∑' k, ξ_k a_k(t)` approximated by `seriesModel ξ aHat N`, using the
repaired signed coefficient difference `a_k(t) - \hat{a}_k(t)` in place of `|a_k(t) - \hat{a}_k(t)|`
inside `τ_φ(∑_{k < N} ξ_k (a_k(t) - \hat{a}_k(t)) + ∑' k, ξ_{k + N} a_{k + N}(t))`, the general
Theorem 2 bounds imply `ApproxInLp T X (seriesModel ξ aHat N) p α (δ^{1/p}) P`. Established under
standard Lean axioms. -/
theorem theorem_5_series_signed_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T p α δ cN : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hα : 0 < α) (hδ : 0 < δ)
    {φ f : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (hf : HasOrliczDensity φ f)
    {ξ : ℕ → Ω → ℝ} {a aHat : ℕ → ℝ → ℝ} {N : ℕ} {X : ℝ → Ω → ℝ}
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hξ_sub : ∀ k : ℕ, MemSubPhi φ (ξ k) P)
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi φ (X t) P)
    (hX_series : ∀ t : ℝ, ∀ᵐ ω ∂P,
      Summable (fun k : ℕ ↦ ξ k ω * a k t) ∧ X t ω = ∑' k : ℕ, ξ k ω * a k t)
    (hcN_int : Integrable
      (fun t : ℝ ↦ (tauPhi φ
        (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω * (a k t - aHat k t) +
          ∑' k : ℕ, ξ (k + N) ω * a (k + N) t) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T, (tauPhi φ
      (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω * (a k t - aHat k t) +
        ∑' k : ℕ, ξ (k + N) ω * a (k + N) t) P) ^ p)
    (hleg : Real.log (2 / α) ≤ youngFenchel φ ((δ / cN) ^ (1 / p)))
    (hcond : cN * (f (cN ^ (1 / p) * p / δ ^ (1 / p))) ^ p < δ) :
    ApproxInLp T X (seriesModel ξ aHat N) p α (δ ^ (1 / p)) P := by
  have htau_eq : ∀ t : ℝ,
      tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P =
        tauPhi φ (fun ω ↦ ∑ k ∈ Finset.range N, ξ k ω * (a k t - aHat k t) +
          ∑' k : ℕ, ξ (k + N) ω * a (k + N) t) P := by
    intro t
    simp only [tauPhi_def]
    congr 1
    refine subPhiENorm_congr ?_
    filter_upwards [hX_series t] with ω ⟨hsum, hXeq⟩
    rw [hXeq, ← hsum.sum_add_tsum_nat_add N, seriesModel_apply]
    have hsub : ∑ k ∈ Finset.range N, ξ k ω * a k t -
        ∑ k ∈ Finset.range N, ξ k ω * aHat k t =
        ∑ k ∈ Finset.range N, ξ k ω * (a k t - aHat k t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hcN_int' : Integrable
      (fun t : ℝ ↦ (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p)
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    simpa only [htau_eq] using hcN_int
  have hcN_eq' : cN = ∫ t in (0 : ℝ)..T,
      (tauPhi φ (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P) ^ p := by
    simpa only [htau_eq] using hcN_eq
  exact theorem_5_series_general_approx hT hp hα hδ hφ hf hξ_meas haHat_meas hξ_sub hX_meas
    hX_sub hcN_int' hcN_eq' hleg hcond

/-- **Theorem 7** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 286–308):
for `φ = piecewisePowerOrliczGen γ` (`γ > 2`), `1 / β + 1 / γ = 1`, `0 < α < 2`, and an
independent series `X(t) = ∑' k, ξ_k a_k(t)` approximated by `seriesModel ξ aHat N`, if
`c_N ≤ δ / (β ln(2 / α))^{p / β}` and `c_N < δ / p^{p(1 - 1/γ)}`, then `X_N` approximates `X`
with reliability `1 - α` and accuracy `δ^{1/p}` in `L_p(0, T)`. Handles both `0 < c_N` and the
degenerate `c_N = 0` case. Established under standard Lean axioms. -/
theorem theorem_7_series_piecewise_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ cN : ℝ} (hγ : 2 < γ) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen γ) (ξ k) P)
    {a aHat : ℕ → ℝ → ℝ} {N : ℕ} {X : ℝ → Ω → ℝ}
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi (piecewisePowerOrliczGen γ) (X t) P)
    (ha_sum : ∀ t : ℝ,
      Summable (fun k : ℕ ↦ (tauPhi (piecewisePowerOrliczGen γ) (ξ k) P) ^ 2 * |a k t| ^ 2))
    (hX_series : ∀ t : ℝ,
      ∀ᵐ ω ∂P, Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ξ k ω * a k t) atTop (𝓝 (X t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (piecewisePowerOrliczGen γ)
        (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_int : Integrable
      (fun t : ℝ ↦ (∑ k ∈ Finset.range N,
        (tauPhi (piecewisePowerOrliczGen γ) (ξ k) P) ^ 2 * (a k t - aHat k t) ^ 2 +
          ∑' k : ℕ, (tauPhi (piecewisePowerOrliczGen γ) (ξ (k + N)) P) ^ 2 *
            (a (k + N) t) ^ 2) ^ (p / 2))
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T,
      (∑ k ∈ Finset.range N,
        (tauPhi (piecewisePowerOrliczGen γ) (ξ k) P) ^ 2 * (a k t - aHat k t) ^ 2 +
          ∑' k : ℕ, (tauPhi (piecewisePowerOrliczGen γ) (ξ (k + N)) P) ^ 2 *
            (a (k + N) t) ^ 2) ^ (p / 2))
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X (seriesModel ξ aHat N) p α (δ ^ (1 / p)) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hφ := isNOrliczFunction_piecewisePowerOrliczGen hγ
  have hconv := isConvOrder_piecewisePowerOrliczGen_two hγ
  let φ : ℝ → ℝ := piecewisePowerOrliczGen γ
  let XN : ℝ → Ω → ℝ := seriesModel ξ aHat N
  let errNorm : ℝ → ℝ := fun t ↦ (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p
  let seriesBound : ℝ → ℝ := fun t ↦
    (∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ 2 * (a k t - aHat k t) ^ 2 +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 * (a (k + N) t) ^ 2) ^ (p / 2)
  have hpt : ∀ t : ℝ, errNorm t ≤ seriesBound t := by
    intro t
    have ha_sum' : Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ (2 : ℝ) * |a k t| ^ (2 : ℝ)) := by
      simpa only [Real.rpow_two] using ha_sum t
    have hsplit := series_error_tauPhi_rpow_le (aHat := aHat) (N := N) hφ zero_lt_two hconv
      h_indep hξ_sub ha_sum' (hX_series t)
    simp only [Real.rpow_two, sq_abs] at hsplit
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hsplit (div_nonneg hp0.le zero_le_two)
    have hlhs : ((tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ 2) ^ (p / 2) = errNorm t := by
      dsimp [errNorm]
      rw [← Real.rpow_two, ← Real.rpow_mul (tauPhi_nonneg _ _ _)]
      congr 1
      ring
    rwa [hlhs] at hpow
  have herr_nn : ∀ t : ℝ, 0 ≤ errNorm t :=
    fun t ↦ Real.rpow_nonneg (tauPhi_nonneg _ _ _) p
  have herr_int : Integrable errNorm (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    refine hcN_int.mono' (h_err_meas.aemeasurable.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn t)]
    exact hpt t
  let cN_true : ℝ := ∫ t in (0 : ℝ)..T, errNorm t
  have hcN_true_le : cN_true ≤ cN := by
    dsimp [cN_true]
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_mono herr_int hcN_int hpt
  have hXN_meas := aestronglyMeasurable_seriesModel hξ_meas haHat_meas N
  have hXN_sub := memSubPhi_seriesModel hφ hξ_sub aHat N
  exact theorem_4_piecewise_orlicz_approx hγ hconj hT hp hα1 hα2 hδ
    hX_meas hXN_meas hX_sub hXN_sub herr_int rfl
    (hcN_true_le.trans hcN_le1) (lt_of_le_of_lt hcN_true_le hcN_lt2)

/-- **Theorem 8** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 310–330):
for `φ = powerOrliczGen γ` (`1 < γ < 2`), `1 / β + 1 / γ = 1`, and an independent series
`X(t) = ∑' k, ξ_k a_k(t)` approximated by `seriesModel ξ aHat N`, if
`c_N ≤ δ / (β ln(2 / α))^{p / β}` and `c_N < δ / p^{p(1 - 1/γ)}`, then `X_N` approximates `X`
with reliability `1 - α` and accuracy `δ^{1/p}` in `L_p(0, T)`. Handles both `0 < c_N` and the
degenerate `c_N = 0` case. Established under standard Lean axioms. -/
theorem theorem_8_series_power_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ cN : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (powerOrliczGen γ) (ξ k) P)
    {a aHat : ℕ → ℝ → ℝ} {N : ℕ} {X : ℝ → Ω → ℝ}
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi (powerOrliczGen γ) (X t) P)
    (ha_sum : ∀ t : ℝ,
      Summable (fun k : ℕ ↦ (tauPhi (powerOrliczGen γ) (ξ k) P) ^ γ * |a k t| ^ γ))
    (hX_series : ∀ t : ℝ,
      ∀ᵐ ω ∂P, Tendsto (fun M ↦ ∑ k ∈ Finset.range M, ξ k ω * a k t) atTop (𝓝 (X t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (powerOrliczGen γ) (fun ω ↦ X t ω - seriesModel ξ aHat N t ω) P)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_int : Integrable
      (fun t : ℝ ↦ (∑ k ∈ Finset.range N,
        (tauPhi (powerOrliczGen γ) (ξ k) P) ^ γ * |a k t - aHat k t| ^ γ +
          ∑' k : ℕ, (tauPhi (powerOrliczGen γ) (ξ (k + N)) P) ^ γ *
            |a (k + N) t| ^ γ) ^ (p / γ))
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T,
      (∑ k ∈ Finset.range N,
        (tauPhi (powerOrliczGen γ) (ξ k) P) ^ γ * |a k t - aHat k t| ^ γ +
          ∑' k : ℕ, (tauPhi (powerOrliczGen γ) (ξ (k + N)) P) ^ γ *
            |a (k + N) t| ^ γ) ^ (p / γ))
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X (seriesModel ξ aHat N) p α (δ ^ (1 / p)) P := by
  have hγ0 : 0 < γ := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hφ := isNOrliczFunction_powerOrliczGen hγ1
  have hconv := isConvOrder_powerOrliczGen_self hγ1
  let φ : ℝ → ℝ := powerOrliczGen γ
  let XN : ℝ → Ω → ℝ := seriesModel ξ aHat N
  let errNorm : ℝ → ℝ := fun t ↦ (tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ p
  let seriesBound : ℝ → ℝ := fun t ↦
    (∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ γ * |a k t - aHat k t| ^ γ +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ γ * |a (k + N) t| ^ γ) ^ (p / γ)
  have hpt : ∀ t : ℝ, errNorm t ≤ seriesBound t := by
    intro t
    have hsplit := series_error_tauPhi_rpow_le (aHat := aHat) (N := N) hφ hγ0 hconv
      h_indep hξ_sub (ha_sum t) (hX_series t)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (tauPhi_nonneg _ _ _) γ) hsplit
      (div_nonneg hp0.le hγ0.le)
    have hlhs : ((tauPhi φ (fun ω ↦ X t ω - XN t ω) P) ^ γ) ^ (p / γ) = errNorm t := by
      dsimp [errNorm]
      rw [← Real.rpow_mul (tauPhi_nonneg _ _ _), mul_div_cancel₀ _ hγ0.ne']
    rwa [hlhs] at hpow
  have herr_nn : ∀ t : ℝ, 0 ≤ errNorm t :=
    fun t ↦ Real.rpow_nonneg (tauPhi_nonneg _ _ _) p
  have herr_int : Integrable errNorm (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    refine hcN_int.mono' (h_err_meas.aemeasurable.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn t)]
    exact hpt t
  let cN_true : ℝ := ∫ t in (0 : ℝ)..T, errNorm t
  have hcN_true_nn : 0 ≤ cN_true := by
    dsimp [cN_true]
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_nonneg herr_nn
  have hcN_true_le : cN_true ≤ cN := by
    dsimp [cN_true]
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_mono herr_int hcN_int hpt
  have hXN_meas := aestronglyMeasurable_seriesModel hξ_meas haHat_meas N
  have hXN_sub := memSubPhi_seriesModel hφ hξ_sub aHat N
  exact theorem_3_power_orlicz_approx hγ1 hγ2.le hconj hT hp hα1 hα2 hδ
    hX_meas hXN_meas hX_sub hXN_sub herr_int rfl
    (hcN_true_le.trans hcN_le1) (lt_of_le_of_lt hcN_true_le hcN_lt2)

end MainTheorems

end Papers.arxiv_2505_02302
