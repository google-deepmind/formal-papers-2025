module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.OptionPricingTripleSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Particular Cases: KoBoL, CGMY, Joint Domain Witnesses, and Benchmark Parameters

Formalization of Sections 5.1–5.2 (`sections/6_particular_cases.tex`, lines 8–49) and the
admissibility check for the Section 7.1 benchmark parameters (`sections/7_numerical_results.tex`,
Eq. `(7.1)`, lines 29–41) of Agazzotti and Aguilar (`arXiv:2510.01211v2`) under standard Lean
axioms.

## Main declarations

- **Equal-index non-resonance & Diophantine witnesses**: `isNonResonantBetaPair_self_iff`,
  `isDiophantineBetaPair_sqrt_two_self`.
- **Section 5.1 (KoBoL, `\eqref{eur-series-KoBoL}`)**: `kobolOptionCoeff`, `kobolOptionEURCoeff`,
  `kobolEURPrice`, `kobolEURPrice_eq_tsum_iterated`, `kobolEURPrice_eq_tsum_triple` ($k < 0$),
  `kobolEURPrice_pos_moneyness_eq_tsum_iterated`, `kobolEURPrice_pos_moneyness_eq_tsum_triple`
  ($k > 0$), and sign-error disproof `kobolEURPrice_eq_tsum_ne_source_plus_sign`.
- **Section 5.2 (CGMY, `\eqref{eur-series-CGMY}`)**: `cgmyEURPrice`, `cgmy_scale_factor_eq`,
  `cgmyEURPrice_eq_tsum_iterated`, `cgmyEURPrice_eq_tsum_triple` ($k < 0$),
  `cgmyEURPrice_pos_moneyness_eq_tsum_iterated`, `cgmyEURPrice_pos_moneyness_eq_tsum_triple`
  ($k > 0$), and sign-error disproof `cgmyEURPrice_eq_tsum_ne_source_plus_sign`.
- **Non-vacuity & benchmark witnesses**: `ts_pricing_joint_domain_witness`,
  `numerical_benchmark_params_admissible`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Equal-index non-resonance and Diophantine witness -/

/-- For equal stability indices $\beta_+ = \beta_- = \beta$, `IsNonResonantBetaPair β β` holds if
and only if $\beta \in (0, 1)$ and $\beta$ is irrational. -/
theorem isNonResonantBetaPair_self_iff {β : ℝ} :
    IsNonResonantBetaPair β β ↔ β ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational β := by
  rw [isNonResonantBetaPair_iff]
  constructor
  · rintro ⟨hβ, _, hnr⟩
    refine ⟨hβ, ?_⟩
    rw [irrational_iff_ne_rational]
    intro p q hq hpq
    rcases lt_or_gt_of_ne hq with hq_neg | hq_pos
    · have hnat : 0 < (-q).toNat := by omega
      have hcast : (((-q).toNat : ℕ) : ℝ) = -(q : ℝ) := by
        have : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      exact hnr (-q).toNat 0 (by omega) (-p) (by
        simp only [Nat.cast_zero, zero_mul, add_zero, hcast, hpq]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
        push_cast; field_simp [hqR])
    · have hnat : 0 < q.toNat := by omega
      have hcast : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
        have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      exact hnr q.toNat 0 (by omega) p (by
        simp only [Nat.cast_zero, zero_mul, add_zero, hcast, hpq]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
        field_simp [hqR])
  · rintro ⟨hβ, hirr⟩
    refine ⟨hβ, hβ, fun n₂ n₃ hpos m hm ↦ ?_⟩
    have hN : (n₂ + n₃ : ℕ) ≠ 0 := by omega
    have hNR : (n₂ : ℝ) + (n₃ : ℝ) ≠ 0 := by exact_mod_cast hN
    have hrat : β = (((m : ℚ) / ((n₂ + n₃ : ℕ) : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hNR]
      linarith
    exact hirr ⟨(m : ℚ) / ((n₂ + n₃ : ℕ) : ℚ), hrat.symm⟩

/-- Concrete equal-index Diophantine pair `β = √2 - 1 ∈ (0, 1)` for KoBoL and CGMY triple-series
convergence. -/
theorem isDiophantineBetaPair_sqrt_two_self :
    IsDiophantineBetaPair (Real.sqrt 2 - 1) (Real.sqrt 2 - 1) := by
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsq2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  rw [isDiophantineBetaPair_iff]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, 1 / 5, by norm_num, 1,
    fun n₂ n₃ hpos m ↦ ?_⟩
  let N : ℕ := n₂ + n₃
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hpos
  let k : ℤ := m + (N : ℤ)
  have hdiff : (n₂ : ℝ) * (Real.sqrt 2 - 1) + (n₃ : ℝ) * (Real.sqrt 2 - 1) - (m : ℝ) =
      (N : ℝ) * Real.sqrt 2 - (k : ℝ) := by
    dsimp [N, k]; push_cast; ring
  rw [hdiff, pow_one, show (n₂ : ℝ) + (n₃ : ℝ) = (N : ℝ) by dsimp [N]; push_cast; rfl]
  by_cases hbig : 1 ≤ |(N : ℝ) * Real.sqrt 2 - (k : ℝ)|
  · have h5N : (1 : ℝ) ≤ 5 * (N : ℝ) := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hpos]
    calc 1 / 5 / (N : ℝ) = (5 * (N : ℝ))⁻¹ := by rw [div_div, one_div]
      _ ≤ 1 := inv_le_one_of_one_le₀ h5N
      _ ≤ |(N : ℝ) * Real.sqrt 2 - (k : ℝ)| := hbig
  · push Not at hbig
    have hk_le : |(k : ℝ)| ≤ 3 * (N : ℝ) := by
      have h1 : |(k : ℝ)| - |(N : ℝ) * Real.sqrt 2| ≤ |(k : ℝ) - (N : ℝ) * Real.sqrt 2| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at h1
      have h2 : |(N : ℝ) * Real.sqrt 2| ≤ 2 * (N : ℝ) := by
        rw [abs_of_pos (mul_pos hN_pos (by linarith))]; nlinarith
      linarith [show (1 : ℝ) ≤ N by exact_mod_cast hpos]
    have hsum_le : |(N : ℝ) * Real.sqrt 2 + (k : ℝ)| ≤ 5 * (N : ℝ) := by
      have h1 : |(N : ℝ) * Real.sqrt 2 + (k : ℝ)| ≤ |(N : ℝ) * Real.sqrt 2| + |(k : ℝ)| :=
        abs_add_le _ _
      have h2 : |(N : ℝ) * Real.sqrt 2| ≤ 2 * (N : ℝ) := by
        rw [abs_of_pos (mul_pos hN_pos (by linarith))]; nlinarith
      linarith
    have hnorm_ne : (2 * (N : ℤ) ^ 2 - k ^ 2 : ℤ) ≠ 0 := fun h0 ↦ by
      have hsq : (k : ℚ) ^ 2 = 2 * (N : ℚ) ^ 2 := by exact_mod_cast sub_eq_zero.mp h0 |>.symm
      have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq2 : ((|k| : ℚ) / (N : ℚ)) ^ 2 = 2 := by
        rw [div_pow, sq_abs, hsq]; field_simp [hN0]
      have hrat : Real.sqrt 2 = (((|k| : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((|k| : ℚ) / (N : ℚ) : ℚ) := by exact_mod_cast (by positivity :
          (0 : ℚ) ≤ (|k| : ℚ) / (N : ℚ))
        rw [← Real.sqrt_sq hnn]
        congr 1; exact_mod_cast hq2.symm
      exact irrational_sqrt_two ⟨(|k| : ℚ) / (N : ℚ), hrat.symm⟩
    have hnorm_ge1 : (1 : ℝ) ≤ |(2 * (N : ℝ) ^ 2 - (k : ℝ) ^ 2)| := by
      have h1 : (1 : ℤ) ≤ |2 * (N : ℤ) ^ 2 - k ^ 2| := Int.one_le_abs hnorm_ne
      exact_mod_cast h1
    have hfac : 2 * (N : ℝ) ^ 2 - (k : ℝ) ^ 2 =
        ((N : ℝ) * Real.sqrt 2 - (k : ℝ)) * ((N : ℝ) * Real.sqrt 2 + (k : ℝ)) := by
      linear_combination -(N : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hfac, abs_mul] at hnorm_ge1
    have hprod : 1 ≤ |(N : ℝ) * Real.sqrt 2 - (k : ℝ)| * (5 * (N : ℝ)) :=
      hnorm_ge1.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith

/-! ### Part 2: Section 5.1 — KoBoL European call pricing series (`\eqref{eur-series-KoBoL}`) -/

/-- KoBoL option-pricing coefficient $c_{\bm{n}}^{\mathrm{KoBoL}}(x_1; x_2)$ obtained by setting
$\beta_+ = \beta_- = \beta$ in `tsOptionCoeff` (`sections/6_particular_cases.tex`, line 12). -/
def kobolOptionCoeff (β ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  tsOptionCoeff β β ubarLam n₁ n₂ n₃ x₁ x₂

theorem kobolOptionCoeff_def (β ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (x₁ x₂ : ℝ) :
    kobolOptionCoeff β ubarLam n₁ n₂ n₃ x₁ x₂ =
      tsOptionCoeff β β ubarLam n₁ n₂ n₃ x₁ x₂ := by
  delta kobolOptionCoeff; rfl

/-- KoBoL European call series coefficient
$c_{\mathrm{EUR},\bm{n}}^{\mathrm{KoBoL}}(k; \lambda_+) =
e^k c_{\bm{n}}^{\mathrm{KoBoL}}(k; \lambda_+ - 1) - c_{\bm{n}}^{\mathrm{KoBoL}}(k; \lambda_+)$
(`sections/6_particular_cases.tex`, Section 5.1, lines 24–29, `\eqref{eur-series-KoBoL}`). -/
def kobolOptionEURCoeff (β ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (k lamPos : ℝ) : ℝ :=
  Real.exp k * kobolOptionCoeff β ubarLam n₁ n₂ n₃ k (lamPos - 1) -
    kobolOptionCoeff β ubarLam n₁ n₂ n₃ k lamPos

theorem kobolOptionEURCoeff_def (β ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (k lamPos : ℝ) :
    kobolOptionEURCoeff β ubarLam n₁ n₂ n₃ k lamPos =
      Real.exp k * kobolOptionCoeff β ubarLam n₁ n₂ n₃ k (lamPos - 1) -
        kobolOptionCoeff β ubarLam n₁ n₂ n₃ k lamPos := by
  delta kobolOptionEURCoeff; rfl

theorem kobolOptionEURCoeff_eq_tsOptionEURCoeff (β ubarLam : ℝ) (n₁ n₂ n₃ : ℕ) (k lamPos : ℝ) :
    kobolOptionEURCoeff β ubarLam n₁ n₂ n₃ k lamPos =
      tsOptionEURCoeff β β ubarLam n₁ n₂ n₃ k lamPos := by
  rw [kobolOptionEURCoeff_def, kobolOptionCoeff_def, kobolOptionCoeff_def, tsOptionEURCoeff_def]

/-- European call option price under a KoBoL process ($\beta_+ = \beta_- = \beta$) with
risk-neutral martingale compensator $\zeta$. -/
def kobolEURPrice (S₀ K r q αPos αNeg β lamPos lamNeg T : ℝ) : ℝ :=
  tsEURPrice S₀ K r q (tsCompensator αPos β lamPos αNeg β lamNeg) αPos β lamPos αNeg β lamNeg T

theorem kobolEURPrice_def (S₀ K r q αPos αNeg β lamPos lamNeg T : ℝ) :
    kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T =
      tsEURPrice S₀ K r q (tsCompensator αPos β lamPos αNeg β lamNeg)
        αPos β lamPos αNeg β lamNeg T := by
  delta kobolEURPrice; rfl

/-- **Section 5.1 (`\eqref{eur-series-KoBoL}`)**: KoBoL European call iterated series for $k < 0$,
$\beta \in (0, 1) \setminus \mathbb{Q}$, and $\lambda_+ > 1$ (with the corrected `- e^{\gamma T}`
sign and without the duplicate outer `(-1)^{n₁}/n₁!`). -/
theorem kobolEURPrice_eq_tsum_iterated {S₀ K r q αPos αNeg β lamPos lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hαNeg : 0 < αNeg)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβ_irr : Irrational β)
    (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos β lamPos αNeg β lamNeg) T < 0) :
    let ζ := tsCompensator αPos β lamPos αNeg β lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 -
        Real.exp (tsGammaParam αPos β lamPos αNeg β lamNeg * T) *
          ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
            ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
              (tsScalePos αPos β * T) ^ n₂ * (tsScaleNeg αNeg β * T) ^ n₃ *
              kobolOptionEURCoeff β (tsLamSum lamPos lamNeg) n₁ n₂ n₃ k lamPos) := by
  intro ζ k
  have hnr : IsNonResonantBetaPair β β :=
    isNonResonantBetaPair_self_iff.mpr ⟨⟨hβ0, hβ1⟩, hβ_irr⟩
  rw [kobolEURPrice_def]
  simpa only [kobolOptionEURCoeff_eq_tsOptionEURCoeff] using
    tsEURPrice_eq_tsum_iterated (S₀ := S₀) (K := K) (r := r) (q := q)
      hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk

/-- **Section 5.1 (`\eqref{eur-series-KoBoL}`)**: unconditional triple-series KoBoL European call
formula over $\mathbb{N}^3$ for $k < 0$ under `IsDiophantineBetaPair β β`. -/
theorem kobolEURPrice_eq_tsum_triple {S₀ K r q αPos αNeg β lamPos lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hαNeg : 0 < αNeg)
    (hdio : IsDiophantineBetaPair β β) (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator αPos β lamPos αNeg β lamNeg) T < 0) :
    let ζ := tsCompensator αPos β lamPos αNeg β lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 -
        Real.exp (tsGammaParam αPos β lamPos αNeg β lamNeg * T) *
          ∑' n : ℕ × ℕ × ℕ,
            ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
              (tsScalePos αPos β * T) ^ n.2.1 * (tsScaleNeg αNeg β * T) ^ n.2.2 *
              kobolOptionEURCoeff β (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 k lamPos) := by
  intro ζ k
  rw [kobolEURPrice_def]
  simpa only [kobolOptionEURCoeff_eq_tsOptionEURCoeff] using
    tsEURPrice_eq_tsum_triple (S₀ := S₀) (K := K) (r := r) (q := q)
      hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk

/-- **Section 5.1**: in-the-money ($k > 0$) KoBoL European call iterated series. -/
theorem kobolEURPrice_pos_moneyness_eq_tsum_iterated {S₀ K r q αPos αNeg β lamPos lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hαNeg : 0 < αNeg)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβ_irr : Irrational β)
    (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos β lamPos αNeg β lamNeg) T) :
    let ζ := tsCompensator αPos β lamPos αNeg β lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T =
      K * Real.exp ((tsGammaParam αPos β lamPos αNeg β lamNeg - r) * T) *
        ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
          ((-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial)) *
            (tsScaleNeg αNeg β * T) ^ n₂ * (tsScalePos αPos β * T) ^ n₃ *
            (Real.exp k * kobolOptionCoeff β (tsLamSum lamPos lamNeg) n₁ n₂ n₃ (-k) (lamNeg + 1) -
              kobolOptionCoeff β (tsLamSum lamPos lamNeg) n₁ n₂ n₃ (-k) lamNeg) := by
  intro ζ k
  have hnr : IsNonResonantBetaPair β β :=
    isNonResonantBetaPair_self_iff.mpr ⟨⟨hβ0, hβ1⟩, hβ_irr⟩
  rw [kobolEURPrice_def]
  simpa only [kobolOptionCoeff_def] using
    tsEURPrice_pos_moneyness_eq_tsum_iterated (S₀ := S₀) (K := K) (r := r) (q := q)
      hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hnr hk

/-- **Section 5.1**: in-the-money ($k > 0$) KoBoL European call unconditional triple series. -/
theorem kobolEURPrice_pos_moneyness_eq_tsum_triple {S₀ K r q αPos αNeg β lamPos lamNeg T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hαPos : 0 < αPos) (hαNeg : 0 < αNeg)
    (hdio : IsDiophantineBetaPair β β) (hlamPos : 1 < lamPos) (hlamNeg : 0 < lamNeg) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator αPos β lamPos αNeg β lamNeg) T) :
    let ζ := tsCompensator αPos β lamPos αNeg β lamNeg
    let k := logForwardMoneyness S₀ K r q ζ T
    kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T =
      K * Real.exp ((tsGammaParam αPos β lamPos αNeg β lamNeg - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
          (tsScaleNeg αNeg β * T) ^ n.2.1 * (tsScalePos αPos β * T) ^ n.2.2 *
          (Real.exp k *
              kobolOptionCoeff β (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 (-k) (lamNeg + 1) -
            kobolOptionCoeff β (tsLamSum lamPos lamNeg) n.1 n.2.1 n.2.2 (-k) lamNeg) := by
  intro ζ k
  rw [kobolEURPrice_def]
  simpa only [kobolOptionCoeff_def] using
    tsEURPrice_pos_moneyness_eq_tsum_triple (S₀ := S₀) (K := K) (r := r) (q := q)
      hS₀ hK hαPos hlamPos hαNeg hlamNeg hT hdio hk

/-- **Section 5.1 sign erratum** (`sections/6_particular_cases.tex`, `\eqref{eur-series-KoBoL}`,
line 16, `arXiv:2510.01211v2`): replacing `- e^{\gamma T}` by `+ e^{\gamma T}` fails on the
KoBoL model (inheriting the sign error from Eq. `(4.18)`). -/
theorem kobolEURPrice_eq_tsum_ne_source_plus_sign :
    let αPos : ℝ := 1; let αNeg : ℝ := 2; let β : ℝ := Real.sqrt 2 - 1
    let lamPos : ℝ := 2; let lamNeg : ℝ := 1
    let ζ : ℝ := tsCompensator αPos β lamPos αNeg β lamNeg
    let K : ℝ := 1; let r : ℝ := 0; let q : ℝ := 0; let T : ℝ := 1
    let S₀ : ℝ := Real.exp (-1 - |ζ|)
    let k : ℝ := logForwardMoneyness S₀ K r q ζ T
    let ubarLam : ℝ := tsLamSum lamPos lamNeg
    let γ : ℝ := tsGammaParam αPos β lamPos αNeg β lamNeg
    0 < S₀ ∧ 0 < K ∧ 0 < αPos ∧ 0 < αNeg ∧ 0 < β ∧ β < 1 ∧ Irrational β ∧
      1 < lamPos ∧ 0 < lamNeg ∧ 0 < T ∧ k < 0 ∧
      kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T ≠
        K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 + Real.exp (γ * T) *
          ∑' n : ℕ × ℕ × ℕ,
            ((-1 : ℝ) ^ (n.2.1 + n.2.2) / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
              (tsScalePos αPos β * T) ^ n.2.1 * (tsScaleNeg αNeg β * T) ^ n.2.2 *
              kobolOptionEURCoeff β ubarLam n.1 n.2.1 n.2.2 k lamPos) := by
  intro αPos αNeg β lamPos lamNeg ζ K r q T S₀ k ubarLam γ
  have hdio : IsDiophantineBetaPair β β := isDiophantineBetaPair_sqrt_two_self
  obtain ⟨⟨hβ0, hβ1⟩, hβ_irr⟩ := isNonResonantBetaPair_self_iff.mp hdio.isNonResonant
  have hk_eq : k = -1 - |ζ| + ζ := by
    dsimp [k, S₀, K, r, q, T]; rw [logForwardMoneyness_def, div_one, Real.log_exp]; ring
  have hk_neg : k < 0 := by linarith [le_abs_self ζ]
  refine ⟨Real.exp_pos _, one_pos, one_pos, by norm_num, hβ0, hβ1, hβ_irr, by norm_num,
    one_pos, one_pos, hk_neg, ?_⟩
  have htrue := kobolEURPrice_eq_tsum_triple (S₀ := S₀) (K := K) (r := r) (q := q)
    (Real.exp_pos _) one_pos one_pos (by norm_num) hdio (by norm_num) one_pos one_pos hk_neg
  have heur_nn : 0 ≤ kobolEURPrice S₀ K r q αPos αNeg β lamPos lamNeg T := by
    rw [kobolEURPrice_def, tsEURPrice_def]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x ↦ by
      rw [eurCallPayoff_eq_max]; exact le_max_right _ _)
  have hlhs_neg : K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) < 0 := by
    dsimp only [K, r, T]; simp only [neg_zero, Real.exp_zero, one_mul, mul_one]
    have hlt1 : Real.exp (k - ζ) < 1 := Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg ζ])
    linarith
  intro hfalse
  dsimp only [ζ, k, ubarLam, γ, αPos, αNeg, lamPos, lamNeg, K, r, q, T]
    at htrue hfalse hlhs_neg heur_nn
  simp only [neg_zero, Real.exp_zero, one_mul, mul_one] at htrue hfalse hlhs_neg
  linarith

/-! ### Part 3: Section 5.2 — CGMY European call pricing series (`\eqref{eur-series-CGMY}`) -/

/-- European call option price under a CGMY process ($\alpha_+ = \alpha_- = C$,
$\beta_+ = \beta_- = Y$, $\lambda_+ = M$, $\lambda_- = G$) with risk-neutral compensator $\zeta$. -/
def cgmyEURPrice (S₀ K r q C G M Y T : ℝ) : ℝ :=
  kobolEURPrice S₀ K r q C C Y M G T

theorem cgmyEURPrice_def (S₀ K r q C G M Y T : ℝ) :
    cgmyEURPrice S₀ K r q C G M Y T = kobolEURPrice S₀ K r q C C Y M G T := by
  delta cgmyEURPrice; rfl

/-- Scale-power collapse for CGMY (`sections/6_particular_cases.tex`, line 37): since
$a_+ = a_- = -C \Gamma(-Y)$, we have
$(-1)^{n_2 + n_3} (a_+ T)^{n_2} (a_- T)^{n_3} = (C \Gamma(-Y) T)^{n_2 + n_3}$. -/
theorem cgmy_scale_factor_eq (C Y T : ℝ) (n₂ n₃ : ℕ) :
    (-1 : ℝ) ^ (n₂ + n₃) * (tsScalePos C Y * T) ^ n₂ * (tsScaleNeg C Y * T) ^ n₃ =
      (C * Real.Gamma (-Y) * T) ^ (n₂ + n₃) := by
  rw [tsScalePos_def, tsScaleNeg_def, pow_add, pow_add,
    show -C * Real.Gamma (-Y) * T = (-1 : ℝ) * (C * Real.Gamma (-Y) * T) by ring,
    mul_pow (-1), mul_pow (-1)]
  have h1 : (-1 : ℝ) ^ n₂ * (-1 : ℝ) ^ n₂ = 1 := by rw [← mul_pow]; norm_num
  have h2 : (-1 : ℝ) ^ n₃ * (-1 : ℝ) ^ n₃ = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ n₂ * (-1 : ℝ) ^ n₃ * ((-1 : ℝ) ^ n₂ * (C * Real.Gamma (-Y) * T) ^ n₂) *
        ((-1 : ℝ) ^ n₃ * (C * Real.Gamma (-Y) * T) ^ n₃)
      = ((-1 : ℝ) ^ n₂ * (-1 : ℝ) ^ n₂) * ((-1 : ℝ) ^ n₃ * (-1 : ℝ) ^ n₃) *
          ((C * Real.Gamma (-Y) * T) ^ n₂ * (C * Real.Gamma (-Y) * T) ^ n₃) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- **Section 5.2 (`\eqref{eur-series-CGMY}`)**: CGMY European call iterated series for $k < 0$,
$Y \in (0, 1) \setminus \mathbb{Q}$, and $M > 1$ (with the corrected `- e^{\gamma T}` sign and
without the duplicate outer `(-1)^{n₁}/n₁!`). -/
theorem cgmyEURPrice_eq_tsum_iterated {S₀ K r q C G M Y T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hC : 0 < C) (hG : 0 < G) (hM : 1 < M)
    (hY0 : 0 < Y) (hY1 : Y < 1) (hY_irr : Irrational Y) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator C Y M C Y G) T < 0) :
    let ζ := tsCompensator C Y M C Y G
    let k := logForwardMoneyness S₀ K r q ζ T
    cgmyEURPrice S₀ K r q C G M Y T =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 -
        Real.exp (tsGammaParam C Y M C Y G * T) *
          ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
            (1 / ((n₂.factorial : ℝ) * n₃.factorial)) *
              (C * Real.Gamma (-Y) * T) ^ (n₂ + n₃) *
              kobolOptionEURCoeff Y (tsLamSum M G) n₁ n₂ n₃ k M) := by
  intro ζ k
  rw [cgmyEURPrice_def, kobolEURPrice_eq_tsum_iterated hS₀ hK hC hC hY0 hY1 hY_irr hM hG hT hk]
  congr 2; congr 1; congr 1; ext n₂; congr 1; ext n₃; congr 1; ext n₁
  have hc := cgmy_scale_factor_eq C Y T n₂ n₃
  calc (-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial) *
        (tsScalePos C Y * T) ^ n₂ * (tsScaleNeg C Y * T) ^ n₃ *
        kobolOptionEURCoeff Y (tsLamSum M G) n₁ n₂ n₃ k M
      = (1 / ((n₂.factorial : ℝ) * n₃.factorial)) *
          ((-1 : ℝ) ^ (n₂ + n₃) * (tsScalePos C Y * T) ^ n₂ * (tsScaleNeg C Y * T) ^ n₃) *
          kobolOptionEURCoeff Y (tsLamSum M G) n₁ n₂ n₃ k M := by ring
    _ = _ := by rw [hc]

/-- **Section 5.2 (`\eqref{eur-series-CGMY}`)**: unconditional triple-series CGMY European call
formula over $\mathbb{N}^3$ for $k < 0$ under `IsDiophantineBetaPair Y Y`. -/
theorem cgmyEURPrice_eq_tsum_triple {S₀ K r q C G M Y T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hC : 0 < C) (hG : 0 < G) (hM : 1 < M)
    (hdio : IsDiophantineBetaPair Y Y) (hT : 0 < T)
    (hk : logForwardMoneyness S₀ K r q (tsCompensator C Y M C Y G) T < 0) :
    let ζ := tsCompensator C Y M C Y G
    let k := logForwardMoneyness S₀ K r q ζ T
    cgmyEURPrice S₀ K r q C G M Y T =
      K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 -
        Real.exp (tsGammaParam C Y M C Y G * T) *
          ∑' n : ℕ × ℕ × ℕ,
            (1 / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
              (C * Real.Gamma (-Y) * T) ^ (n.2.1 + n.2.2) *
              kobolOptionEURCoeff Y (tsLamSum M G) n.1 n.2.1 n.2.2 k M) := by
  intro ζ k
  rw [cgmyEURPrice_def, kobolEURPrice_eq_tsum_triple hS₀ hK hC hC hdio hM hG hT hk]
  congr 2; congr 1; congr 1; ext ⟨n₁, n₂, n₃⟩
  have hc := cgmy_scale_factor_eq C Y T n₂ n₃
  calc (-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial) *
        (tsScalePos C Y * T) ^ n₂ * (tsScaleNeg C Y * T) ^ n₃ *
        kobolOptionEURCoeff Y (tsLamSum M G) n₁ n₂ n₃ k M
      = (1 / ((n₂.factorial : ℝ) * n₃.factorial)) *
          ((-1 : ℝ) ^ (n₂ + n₃) * (tsScalePos C Y * T) ^ n₂ * (tsScaleNeg C Y * T) ^ n₃) *
          kobolOptionEURCoeff Y (tsLamSum M G) n₁ n₂ n₃ k M := by ring
    _ = _ := by rw [hc]

/-- **Section 5.2**: in-the-money ($k > 0$) CGMY European call iterated series. -/
theorem cgmyEURPrice_pos_moneyness_eq_tsum_iterated {S₀ K r q C G M Y T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hC : 0 < C) (hG : 0 < G) (hM : 1 < M)
    (hY0 : 0 < Y) (hY1 : Y < 1) (hY_irr : Irrational Y) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator C Y M C Y G) T) :
    let ζ := tsCompensator C Y M C Y G
    let k := logForwardMoneyness S₀ K r q ζ T
    cgmyEURPrice S₀ K r q C G M Y T =
      K * Real.exp ((tsGammaParam C Y M C Y G - r) * T) * ∑' n₂ : ℕ, ∑' n₃ : ℕ, ∑' n₁ : ℕ,
        (1 / ((n₂.factorial : ℝ) * n₃.factorial)) *
          (C * Real.Gamma (-Y) * T) ^ (n₂ + n₃) *
          (Real.exp k * kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) (G + 1) -
            kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) G) := by
  intro ζ k
  rw [cgmyEURPrice_def,
    kobolEURPrice_pos_moneyness_eq_tsum_iterated hS₀ hK hC hC hY0 hY1 hY_irr hM hG hT hk]
  congr 1; congr 1; ext n₂; congr 1; ext n₃; congr 1; ext n₁
  have hsn : tsScaleNeg C Y = tsScalePos C Y := by rw [tsScaleNeg_def, tsScalePos_def]
  have hc := cgmy_scale_factor_eq C Y T n₂ n₃
  rw [hsn] at hc
  calc (-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial) *
        (tsScaleNeg C Y * T) ^ n₂ * (tsScalePos C Y * T) ^ n₃ *
        (Real.exp k * kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) (G + 1) -
          kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) G)
      = (1 / ((n₂.factorial : ℝ) * n₃.factorial)) *
          ((-1 : ℝ) ^ (n₂ + n₃) * (tsScalePos C Y * T) ^ n₂ * (tsScalePos C Y * T) ^ n₃) *
          (Real.exp k * kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) (G + 1) -
            kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) G) := by rw [hsn]; ring
    _ = _ := by rw [hc]

/-- **Section 5.2**: in-the-money ($k > 0$) CGMY European call unconditional triple series. -/
theorem cgmyEURPrice_pos_moneyness_eq_tsum_triple {S₀ K r q C G M Y T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hC : 0 < C) (hG : 0 < G) (hM : 1 < M)
    (hdio : IsDiophantineBetaPair Y Y) (hT : 0 < T)
    (hk : 0 < logForwardMoneyness S₀ K r q (tsCompensator C Y M C Y G) T) :
    let ζ := tsCompensator C Y M C Y G
    let k := logForwardMoneyness S₀ K r q ζ T
    cgmyEURPrice S₀ K r q C G M Y T =
      K * Real.exp ((tsGammaParam C Y M C Y G - r) * T) * ∑' n : ℕ × ℕ × ℕ,
        (1 / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
          (C * Real.Gamma (-Y) * T) ^ (n.2.1 + n.2.2) *
          (Real.exp k * kobolOptionCoeff Y (tsLamSum M G) n.1 n.2.1 n.2.2 (-k) (G + 1) -
            kobolOptionCoeff Y (tsLamSum M G) n.1 n.2.1 n.2.2 (-k) G) := by
  intro ζ k
  rw [cgmyEURPrice_def,
    kobolEURPrice_pos_moneyness_eq_tsum_triple hS₀ hK hC hC hdio hM hG hT hk]
  congr 1; congr 1; ext ⟨n₁, n₂, n₃⟩
  have hsn : tsScaleNeg C Y = tsScalePos C Y := by rw [tsScaleNeg_def, tsScalePos_def]
  have hc := cgmy_scale_factor_eq C Y T n₂ n₃
  rw [hsn] at hc
  calc (-1 : ℝ) ^ (n₂ + n₃) / ((n₂.factorial : ℝ) * n₃.factorial) *
        (tsScaleNeg C Y * T) ^ n₂ * (tsScalePos C Y * T) ^ n₃ *
        (Real.exp k * kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) (G + 1) -
          kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) G)
      = (1 / ((n₂.factorial : ℝ) * n₃.factorial)) *
          ((-1 : ℝ) ^ (n₂ + n₃) * (tsScalePos C Y * T) ^ n₂ * (tsScalePos C Y * T) ^ n₃) *
          (Real.exp k * kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) (G + 1) -
            kobolOptionCoeff Y (tsLamSum M G) n₁ n₂ n₃ (-k) G) := by rw [hsn]; ring
    _ = _ := by rw [hc]

/-- **Section 5.2 sign erratum** (`sections/6_particular_cases.tex`, `\eqref{eur-series-CGMY}`,
line 40, `arXiv:2510.01211v2`): replacing `- e^{\gamma T}` by `+ e^{\gamma T}` fails on the
CGMY model. -/
theorem cgmyEURPrice_eq_tsum_ne_source_plus_sign :
    let C : ℝ := 1; let G : ℝ := 1; let M : ℝ := 2; let Y : ℝ := Real.sqrt 2 - 1
    let ζ : ℝ := tsCompensator C Y M C Y G
    let K : ℝ := 1; let r : ℝ := 0; let q : ℝ := 0; let T : ℝ := 1
    let S₀ : ℝ := Real.exp (-1 - |ζ|)
    let k : ℝ := logForwardMoneyness S₀ K r q ζ T
    let ubarLam : ℝ := tsLamSum M G
    let γ : ℝ := tsGammaParam C Y M C Y G
    0 < S₀ ∧ 0 < K ∧ 0 < C ∧ 0 < G ∧ 1 < M ∧ 0 < Y ∧ Y < 1 ∧ Irrational Y ∧ 0 < T ∧ k < 0 ∧
      cgmyEURPrice S₀ K r q C G M Y T ≠
        K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1 + Real.exp (γ * T) *
          ∑' n : ℕ × ℕ × ℕ,
            (1 / ((n.2.1.factorial : ℝ) * n.2.2.factorial)) *
              (C * Real.Gamma (-Y) * T) ^ (n.2.1 + n.2.2) *
              kobolOptionEURCoeff Y ubarLam n.1 n.2.1 n.2.2 k M) := by
  intro C G M Y ζ K r q T S₀ k ubarLam γ
  have hdio : IsDiophantineBetaPair Y Y := isDiophantineBetaPair_sqrt_two_self
  obtain ⟨⟨hY0, hY1⟩, hY_irr⟩ := isNonResonantBetaPair_self_iff.mp hdio.isNonResonant
  have hk_eq : k = -1 - |ζ| + ζ := by
    dsimp [k, S₀, K, r, q, T]; rw [logForwardMoneyness_def, div_one, Real.log_exp]; ring
  have hk_neg : k < 0 := by linarith [le_abs_self ζ]
  refine ⟨Real.exp_pos _, one_pos, one_pos, one_pos, by norm_num, hY0, hY1, hY_irr, one_pos,
    hk_neg, ?_⟩
  have htrue := cgmyEURPrice_eq_tsum_triple (S₀ := S₀) (K := K) (r := r) (q := q)
    (Real.exp_pos _) one_pos one_pos one_pos (by norm_num) hdio one_pos hk_neg
  have heur_nn : 0 ≤ cgmyEURPrice S₀ K r q C G M Y T := by
    rw [cgmyEURPrice_def, kobolEURPrice_def, tsEURPrice_def]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x ↦ by
      rw [eurCallPayoff_eq_max]; exact le_max_right _ _)
  have hlhs_neg : K * Real.exp (-r * T) * (Real.exp (k - ζ * T) - 1) < 0 := by
    dsimp only [K, r, T]; simp only [neg_zero, Real.exp_zero, one_mul, mul_one]
    have hlt1 : Real.exp (k - ζ) < 1 := Real.exp_lt_one_iff.mpr (by linarith [abs_nonneg ζ])
    linarith
  intro hfalse
  dsimp only [ζ, k, ubarLam, γ, C, G, M, K, r, q, T] at htrue hfalse hlhs_neg heur_nn
  simp only [neg_zero, Real.exp_zero, one_mul, mul_one] at htrue hfalse hlhs_neg
  linarith

/-! ### Part 4: Joint intended-domain and Section 7.1 benchmark admissibility witnesses -/

/-- Joint intended-domain non-vacuity witness for the general double-sided tempered stable pricing
framework (Propositions 4.1–4.5 and Remarks 6–7, both $k < 0$ and $k > 0$), with genuinely distinct
asymmetric Diophantine stability indices $\beta_+ = \sqrt{2} - 1 \neq \beta_- = \sqrt{3} - 1$. -/
theorem ts_pricing_joint_domain_witness :
    ∃ (S₀_neg S₀_pos K r q αPos βPos lamPos αNeg βNeg lamNeg T : ℝ),
      0 < S₀_neg ∧ 0 < S₀_pos ∧ 0 < K ∧ 0 < αPos ∧ 0 < αNeg ∧
      0 < βPos ∧ βPos < 1 ∧ 0 < βNeg ∧ βNeg < 1 ∧ βPos ≠ βNeg ∧
      1 < lamPos ∧ 0 < lamNeg ∧ 0 < T ∧
      IsDiophantineBetaPair βPos βNeg ∧
      logForwardMoneyness S₀_neg K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T < 0 ∧
      0 < logForwardMoneyness S₀_pos K r q (tsCompensator αPos βPos lamPos αNeg βNeg lamNeg) T := by
  let βPos : ℝ := Real.sqrt 2 - 1; let βNeg : ℝ := Real.sqrt 3 - 1
  let ζ : ℝ := tsCompensator (1 / 2) βPos 2 (3 / 4) βNeg 1
  have hnr := isNonResonantBetaPair_iff.mp isDiophantineBetaPair_sqrt_two_sqrt_three.isNonResonant
  refine ⟨Real.exp (-1 - |ζ|), Real.exp (1 + |ζ|), 1, 1 / 50, 1 / 20, 1 / 2, βPos, 2, 3 / 4,
    βNeg, 1, 1, Real.exp_pos _, Real.exp_pos _, one_pos, by norm_num, by norm_num,
    hnr.1.1, hnr.1.2, hnr.2.1.1, hnr.2.1.2,
    ?_, by norm_num, one_pos, one_pos, isDiophantineBetaPair_sqrt_two_sqrt_three, ?_, ?_⟩
  · intro heq
    have hsq : Real.sqrt 2 = Real.sqrt 3 := by dsimp [βPos, βNeg] at heq; linarith
    have h23 : (2 : ℝ) = 3 := by
      have := congrArg (· ^ 2) hsq
      rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at this
    norm_num at h23
  · rw [logForwardMoneyness_def, div_one, Real.log_exp]
    change -1 - |ζ| + (1 / 50 - 1 / 20 + ζ) * 1 < 0
    linarith [le_abs_self ζ]
  · rw [logForwardMoneyness_def, div_one, Real.log_exp]
    change 0 < 1 + |ζ| + (1 / 50 - 1 / 20 + ζ) * 1
    linarith [neg_le_abs ζ]

/-- **Section 7.1 benchmark parameters** (`sections/7_numerical_results.tex`, Eq. `(7.1)`):
$\alpha_+ = 0.44$, $\beta_+ = 0.1 + e / 10$, $\lambda_+ = 1.4$, $\alpha_- = 0.35$,
$\beta_- = 0.5 - \pi / 100$, $\lambda_- = 0.4$, $r = 0.02$, $q = 0.05$ satisfy all standing
positivity, finite-variation stability, and Assumption 2 martingale admissibility bounds. -/
theorem numerical_benchmark_params_admissible :
    let αPos : ℝ := 44 / 100
    let βPos : ℝ := 1 / 10 + Real.exp 1 / 10
    let lamPos : ℝ := 14 / 10
    let αNeg : ℝ := 35 / 100
    let βNeg : ℝ := 1 / 2 - Real.pi / 100
    let lamNeg : ℝ := 4 / 10
    0 < αPos ∧ 0 < βPos ∧ βPos < 1 ∧ 1 < lamPos ∧
      0 < αNeg ∧ 0 < βNeg ∧ βNeg < 1 ∧ 0 < lamNeg ∧
      IsMartingaleAdmissibleLamPos lamPos := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < (4 : ℝ) := Real.pi_lt_four
  refine ⟨by norm_num, by linarith, by linarith, by norm_num, by norm_num, by linarith,
    by linarith, by norm_num, ?_⟩
  rw [isMartingaleAdmissibleLamPos_iff]; norm_num

end Papers.arxiv_2510_01211
