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

import Papers.arxiv_2505_02302.Mercer
import Papers.arxiv_2505_02302.SpecificGenerators

/-!
# Karhunen–Loève Expansion Modelling in $L_p(0, T)$ (Theorems 9, 10, 11)

Formalizes the Karhunen–Loève eigenvalue/eigenfunction perturbation bounds and Theorems 9, 10,
and 11 from: Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the space
$L_p(T)$ of stochastic processes from $\mathrm{Sub}_\varphi(\Omega)$ decomposable in series with
independent elements* (`arXiv:2505.02302v1`, Section 4, Theorems 9–11).

All proofs are established under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_02302.kl_coeff_diff_sq_le`,
  `Papers.arxiv_2505_02302.kl_coeff_diff_rpow_le`,
  `Papers.arxiv_2505_02302.mercer_diag_term_ge`: algebraic perturbation bounds for the
  Karhunen–Loève coefficients `a_k(t) / √λ_k` and diagonal Mercer terms `a_k(t)² / λ_k`.
* `Papers.arxiv_2505_02302.theorem_9_karhunen_loeve_piecewise`: **Theorem 9**.
* `Papers.arxiv_2505_02302.theorem_10_karhunen_loeve_mercer`: **Theorem 10**.
* `Papers.arxiv_2505_02302.theorem_11_karhunen_loeve_power`: **Theorem 11**.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

/-! ### Internal algebraic and measurability helpers -/

section Helpers

private lemma kl_perturbation_bounds {lam lamHat eta : ℝ}
    (heta : eta = |lam - lamHat|) (heta_lt : eta < lamHat) :
    0 ≤ eta ∧ 0 < lamHat - eta ∧ lamHat - eta ≤ lam ∧ lam ≤ lamHat + eta := by
  have h1 : lamHat - lam ≤ |lam - lamHat| := by rw [abs_sub_comm]; exact le_abs_self _
  have h2 : lam - lamHat ≤ |lam - lamHat| := le_abs_self _
  exact ⟨heta ▸ abs_nonneg _, by linarith, by linarith, by linarith⟩

private lemma inv_sqrt_sub_abs_le {lam lamHat eta : ℝ}
    (hlam : 0 < lam) (hlamHat : 0 < lamHat)
    (heta : eta = |lam - lamHat|) (heta_lt : eta < lamHat) :
    |1 / Real.sqrt lam - 1 / Real.sqrt lamHat| ≤
      (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) /
        (Real.sqrt (lamHat - eta) * Real.sqrt lamHat) := by
  obtain ⟨heta_nn, hdiff_pos, hlam_ge, _⟩ := kl_perturbation_bounds heta heta_lt
  have hsq_lam := Real.sqrt_pos.mpr hlam
  have hsq_lamHat := Real.sqrt_pos.mpr hlamHat
  have hsq_diff := Real.sqrt_pos.mpr hdiff_pos
  have hid : 1 / Real.sqrt lam - 1 / Real.sqrt lamHat =
      (Real.sqrt lamHat - Real.sqrt lam) / (Real.sqrt lam * Real.sqrt lamHat) := by
    field_simp [hsq_lam.ne', hsq_lamHat.ne']
  rw [hid, abs_div, abs_of_pos (mul_pos hsq_lam hsq_lamHat)]
  have hnum : |Real.sqrt lamHat - Real.sqrt lam| ≤
      Real.sqrt lamHat - Real.sqrt (lamHat - eta) := by
    rcases le_or_gt lam lamHat with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hle))]
      linarith [Real.sqrt_le_sqrt hlam_ge]
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hlamHat.le hgt))]
      have hprod1 : (Real.sqrt lam - Real.sqrt lamHat) * (Real.sqrt lam + Real.sqrt lamHat) =
          lam - lamHat := by nlinarith [Real.sq_sqrt hlam.le, Real.sq_sqrt hlamHat.le]
      have hprod2 : (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) *
          (Real.sqrt lamHat + Real.sqrt (lamHat - eta)) = eta := by
        nlinarith [Real.sq_sqrt hlamHat.le, Real.sq_sqrt hdiff_pos.le]
      have hsum1_pos : 0 < Real.sqrt lam + Real.sqrt lamHat := add_pos hsq_lam hsq_lamHat
      have hsum2_pos : 0 < Real.sqrt lamHat + Real.sqrt (lamHat - eta) :=
        add_pos hsq_lamHat hsq_diff
      have hlam_sub_le : lam - lamHat ≤ eta := by rw [heta, abs_of_pos (sub_pos.mpr hgt)]
      calc Real.sqrt lam - Real.sqrt lamHat
          = (lam - lamHat) / (Real.sqrt lam + Real.sqrt lamHat) :=
            eq_div_of_mul_eq hsum1_pos.ne' hprod1
        _ ≤ eta / (Real.sqrt lam + Real.sqrt lamHat) :=
            div_le_div_of_nonneg_right hlam_sub_le hsum1_pos.le
        _ ≤ eta / (Real.sqrt lamHat + Real.sqrt (lamHat - eta)) :=
            div_le_div_of_nonneg_left heta_nn hsum2_pos (by linarith [Real.sqrt_le_sqrt hlam_ge])
        _ = Real.sqrt lamHat - Real.sqrt (lamHat - eta) :=
            (eq_div_of_mul_eq hsum2_pos.ne' hprod2).symm
  exact div_le_div₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) hnum
    (mul_pos hsq_diff hsq_lamHat)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam_ge) hsq_lamHat.le)

private lemma abs_add_rpow_le {γ : ℝ} (hγ : 1 ≤ γ) (u v : ℝ) :
    |u + v| ^ γ ≤ 2 ^ (γ - 1) * (|u| ^ γ + |v| ^ γ) := by
  have h1 : |u + v| ^ γ ≤ (|u| + |v|) ^ γ :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le u v) (zero_le_one.trans hγ)
  have hconv := (convexOn_rpow hγ).2 (Set.mem_Ici.mpr (abs_nonneg u))
    (Set.mem_Ici.mpr (abs_nonneg v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2 : (|u| + |v|) ^ γ = 2 ^ γ * ((1 / 2) * |u| + (1 / 2) * |v|) ^ γ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]; congr 1; ring
  have h3 : 2 ^ γ * ((1 / 2) * |u| ^ γ + (1 / 2) * |v| ^ γ) =
      2 ^ (γ - 1) * (|u| ^ γ + |v| ^ γ) := by
    rw [Real.rpow_sub two_pos γ 1, Real.rpow_one]; ring
  exact h1.trans (h2.le.trans ((mul_le_mul_of_nonneg_left hconv (by positivity)).trans_eq h3))

private lemma karhunenLoeveModel_eq_seriesModel {Ω : Type*} (ξ : ℕ → Ω → ℝ)
    (aHat : ℕ → ℝ → ℝ) (lamHat : ℕ → ℝ) (N : ℕ) :
    karhunenLoeveModel ξ aHat lamHat N =
      seriesModel ξ (fun k t ↦ aHat k t / Real.sqrt (lamHat k)) N := by
  ext t ω; simp only [karhunenLoeveModel_apply, seriesModel_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma aestronglyMeasurable_div_const {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable (fun x : α ↦ f x / c) μ := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private lemma aestronglyMeasurable_sum_range {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf : ∀ k : ℕ, AEStronglyMeasurable (f k) μ) (M : ℕ) :
    AEStronglyMeasurable (fun x : α ↦ ∑ k ∈ Finset.range M, f k x) μ := by
  induction M with
  | zero => simp [aestronglyMeasurable_const]
  | succ m ih =>
    have hstep : (fun x : α ↦ ∑ k ∈ Finset.range (m + 1), f k x) =
        fun x : α ↦ (∑ k ∈ Finset.range m, f k x) + f m x :=
      funext fun x ↦ Finset.sum_range_succ _ m
    rw [hstep]; exact ih.add (hf m)

private lemma aestronglyMeasurable_tsum_of_summable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) μ)
    (hf_sum : ∀ᵐ x ∂μ, Summable (fun k : ℕ ↦ f k x)) :
    AEStronglyMeasurable (fun x : α ↦ ∑' k : ℕ, f k x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (aestronglyMeasurable_sum_range hf_meas) ?_
  filter_upwards [hf_sum] with x hx; exact hx.hasSum.tendsto_sum_nat

private lemma memSubPhi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {φ : ℝ → ℝ} (_hφ : IsNOrliczFunction φ) :
    MemSubPhi φ (fun _ : Ω ↦ (0 : ℝ)) P := by
  refine ⟨by simp, ?_⟩
  have h0 : HasSubPhiMGF φ ⊤ (fun _ : Ω ↦ (0 : ℝ)) 0 P :=
    ⟨fun _ _ ↦ ⟨integrable_const _, by simp⟩, fun h _ _ ↦ False.elim (lt_irrefl 0 h)⟩
  exact lt_of_le_of_lt (subPhiENorm_le_of_hasSubPhiMGF h0) ENNReal.coe_lt_top

private lemma approxInLp_congr_Icc {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 < T)
    {X X' XN XN' : ℝ → Ω → ℝ} {p α δ : ℝ} {P : Measure Ω}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω : Ω, X t ω = X' t ω)
    (hXN : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω : Ω, XN t ω = XN' t ω) :
    ApproxInLp T X' XN' p α δ P → ApproxInLp T X XN p α δ P := by
  intro h; refine le_trans (le_of_eq (congrArg P.real ?_)) h
  ext ω; simp only [Set.mem_ofPred_eq]
  have heq : (∫ t in (0 : ℝ)..T, |X t ω - XN t ω| ^ p) =
      ∫ t in (0 : ℝ)..T, |X' t ω - XN' t ω| ^ p :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht; rw [hX t ht ω, hXN t ht ω]
  rw [heq]

end Helpers

/-! ### Karhunen–Loève Perturbation Inequalities -/

section PerturbationBounds

/-- **Quadratic Karhunen–Loève coefficient perturbation bound**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 391–401): for `0 < λ`, `0 < \hat{λ}`,
`η = |λ - \hat{λ}| < \hat{λ}`, and `δ = |a - \hat{a}|`,
`(a / √λ - \hat{a} / √\hat{λ})² ≤ 2 (δ² / (\hat{λ} - η) + \hat{a}² (√\hat{λ} - √(\hat{λ} - η))² /
(\hat{λ} (\hat{λ} - η)))`. Established under standard Lean axioms. -/
theorem kl_coeff_diff_sq_le {a aHat lam lamHat eta delta : ℝ}
    (hlam : 0 < lam) (hlamHat : 0 < lamHat)
    (heta : eta = |lam - lamHat|) (heta_lt : eta < lamHat)
    (hdelta : delta = |a - aHat|) :
    (a / Real.sqrt lam - aHat / Real.sqrt lamHat) ^ 2 ≤
      2 * (delta ^ 2 / (lamHat - eta) +
        aHat ^ 2 * (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ 2 /
          (lamHat * (lamHat - eta))) := by
  obtain ⟨_, hdiff_pos, hlam_ge, _⟩ := kl_perturbation_bounds heta heta_lt
  have hsq_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_lamHat : 0 < Real.sqrt lamHat := Real.sqrt_pos.mpr hlamHat
  have hdecomp : a / Real.sqrt lam - aHat / Real.sqrt lamHat =
      (a - aHat) / Real.sqrt lam + aHat * (1 / Real.sqrt lam - 1 / Real.sqrt lamHat) := by
    field_simp [hsq_lam.ne', hsq_lamHat.ne']; ring
  have hsq_sum : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v ↦ by
    nlinarith [sq_nonneg (u - v)]
  have hterm1 : ((a - aHat) / Real.sqrt lam) ^ 2 ≤ delta ^ 2 / (lamHat - eta) := by
    rw [div_pow, Real.sq_sqrt hlam.le, hdelta, sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hdiff_pos hlam_ge
  have hinv := inv_sqrt_sub_abs_le hlam hlamHat heta heta_lt
  have hterm2 : (aHat * (1 / Real.sqrt lam - 1 / Real.sqrt lamHat)) ^ 2 ≤
      aHat ^ 2 * (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ 2 /
        (lamHat * (lamHat - eta)) := by
    rw [mul_pow, ← sq_abs (1 / Real.sqrt lam - 1 / Real.sqrt lamHat)]
    have hinv_sq : |1 / Real.sqrt lam - 1 / Real.sqrt lamHat| ^ 2 ≤
        (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ 2 / (lamHat * (lamHat - eta)) := by
      have hsq_diff : 0 < Real.sqrt (lamHat - eta) := Real.sqrt_pos.mpr hdiff_pos
      have hsq_diff_le : Real.sqrt (lamHat - eta) ≤ Real.sqrt lamHat :=
        Real.sqrt_le_sqrt (by linarith)
      have hnonneg : 0 ≤ (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) /
          (Real.sqrt (lamHat - eta) * Real.sqrt lamHat) :=
        div_nonneg (sub_nonneg.mpr hsq_diff_le) (mul_pos hsq_diff hsq_lamHat).le
      have h1 : |1 / Real.sqrt lam - 1 / Real.sqrt lamHat| ^ 2 ≤
          ((Real.sqrt lamHat - Real.sqrt (lamHat - eta)) /
            (Real.sqrt (lamHat - eta) * Real.sqrt lamHat)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnonneg]; exact hinv)
      refine h1.trans_eq ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hdiff_pos.le, Real.sq_sqrt hlamHat.le]; ring
    calc aHat ^ 2 * |1 / Real.sqrt lam - 1 / Real.sqrt lamHat| ^ 2
        ≤ aHat ^ 2 * ((Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ 2 /
            (lamHat * (lamHat - eta))) := mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _)
      _ = aHat ^ 2 * (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ 2 /
            (lamHat * (lamHat - eta)) := by ring
  rw [hdecomp]
  exact (hsq_sum _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num))

/-- **`γ`-power Karhunen–Loève coefficient perturbation bound**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 448–451): for `1 < γ`, `0 < λ`, `0 < \hat{λ}`,
`η = |λ - \hat{λ}| < \hat{λ}`, and `δ = |a - \hat{a}|`,
`|a / √λ - \hat{a} / √\hat{λ}|^γ ≤ 2^{γ - 1} (δ^γ / (\hat{λ} - η)^{γ / 2} +
|\hat{a}|^γ (√\hat{λ} - √(\hat{λ} - η))^γ / (\hat{λ} (\hat{λ} - η))^{γ / 2})`.
Established under standard Lean axioms. -/
theorem kl_coeff_diff_rpow_le {γ a aHat lam lamHat eta delta : ℝ}
    (hγ : 1 < γ) (hlam : 0 < lam) (hlamHat : 0 < lamHat)
    (heta : eta = |lam - lamHat|) (heta_lt : eta < lamHat)
    (hdelta : delta = |a - aHat|) :
    |a / Real.sqrt lam - aHat / Real.sqrt lamHat| ^ γ ≤
      2 ^ (γ - 1) * (delta ^ γ / (lamHat - eta) ^ (γ / 2) +
        |aHat| ^ γ * (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ γ /
          (lamHat * (lamHat - eta)) ^ (γ / 2)) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨_, hdiff_pos, hlam_ge, _⟩ := kl_perturbation_bounds heta heta_lt
  have hsq_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq_lamHat : 0 < Real.sqrt lamHat := Real.sqrt_pos.mpr hlamHat
  have hsq_diff : 0 < Real.sqrt (lamHat - eta) := Real.sqrt_pos.mpr hdiff_pos
  have hdecomp : a / Real.sqrt lam - aHat / Real.sqrt lamHat =
      (a - aHat) / Real.sqrt lam + aHat * (1 / Real.sqrt lam - 1 / Real.sqrt lamHat) := by
    field_simp [hsq_lam.ne', hsq_lamHat.ne']; ring
  have hterm1 : |(a - aHat) / Real.sqrt lam| ^ γ ≤ delta ^ γ / (lamHat - eta) ^ (γ / 2) := by
    rw [abs_div, abs_of_pos hsq_lam, ← hdelta, Real.div_rpow (hdelta ▸ abs_nonneg _) hsq_lam.le]
    have hsq_rpow : Real.sqrt lam ^ γ = lam ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; congr 1; ring
    rw [hsq_rpow]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (hdelta ▸ abs_nonneg _) γ)
      (Real.rpow_pos_of_pos hdiff_pos _) (Real.rpow_le_rpow hdiff_pos.le hlam_ge (by positivity))
  have hinv := inv_sqrt_sub_abs_le hlam hlamHat heta heta_lt
  have hterm2 : |aHat * (1 / Real.sqrt lam - 1 / Real.sqrt lamHat)| ^ γ ≤
      |aHat| ^ γ * (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ γ /
        (lamHat * (lamHat - eta)) ^ (γ / 2) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have hnum_nn : 0 ≤ Real.sqrt lamHat - Real.sqrt (lamHat - eta) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hinv_rpow : |1 / Real.sqrt lam - 1 / Real.sqrt lamHat| ^ γ ≤
        (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ γ /
          (lamHat * (lamHat - eta)) ^ (γ / 2) := by
      refine (Real.rpow_le_rpow (abs_nonneg _) hinv hγ0.le).trans_eq ?_
      rw [Real.div_rpow hnum_nn (by positivity)]
      congr 1
      have hprod_sqrt : Real.sqrt (lamHat - eta) * Real.sqrt lamHat =
          (lamHat * (lamHat - eta)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_mul hdiff_pos.le, mul_comm, Real.sqrt_eq_rpow]
      rw [hprod_sqrt, ← Real.rpow_mul (by positivity)]; congr 1; ring
    calc |aHat| ^ γ * |1 / Real.sqrt lam - 1 / Real.sqrt lamHat| ^ γ
        ≤ |aHat| ^ γ * ((Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ γ /
            (lamHat * (lamHat - eta)) ^ (γ / 2)) :=
          mul_le_mul_of_nonneg_left hinv_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      _ = |aHat| ^ γ * (Real.sqrt lamHat - Real.sqrt (lamHat - eta)) ^ γ /
            (lamHat * (lamHat - eta)) ^ (γ / 2) := by ring
  rw [hdecomp]
  exact (abs_add_rpow_le hγ.le _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity))

/-- **Mercer diagonal term lower bound** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 433–435):
for `0 < λ`, `0 < \hat{λ}`, `η = |λ - \hat{λ}|`, `δ = |a - \hat{a}|`, and `0 ≤ \hat{a}`,
`(\hat{a} - δ)² / (\hat{λ} + η) ≤ a² / λ`. Established under standard Lean axioms. -/
theorem mercer_diag_term_ge {a aHat lam lamHat eta delta : ℝ}
    (hlam : 0 < lam) (hlamHat : 0 < lamHat)
    (heta : eta = |lam - lamHat|) (hdelta : delta = |a - aHat|)
    (haHat_nonneg : 0 ≤ aHat) :
    (aHat - delta) ^ 2 / (lamHat + eta) ≤ a ^ 2 / lam := by
  have heta_nn : 0 ≤ eta := heta ▸ abs_nonneg _
  have hden_pos : 0 < lamHat + eta := by linarith
  have hlam_le : lam ≤ lamHat + eta := by
    have h1 : lam - lamHat ≤ |lam - lamHat| := le_abs_self _
    linarith
  have hnum_sq : (aHat - delta) ^ 2 ≤ a ^ 2 := by
    rw [hdelta]
    rcases le_total a aHat with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
  calc (aHat - delta) ^ 2 / (lamHat + eta)
      ≤ a ^ 2 / (lamHat + eta) := div_le_div_of_nonneg_right hnum_sq hden_pos.le
    _ ≤ a ^ 2 / lam := div_le_div_of_nonneg_left (sq_nonneg a) hlam hlam_le

end PerturbationBounds

/-! ### Theorems 9, 10, and 11: Karhunen–Loève Approximation in $L_p(0, T)$ -/

section KarhunenLoeveTheorems

/-- **Theorem 9** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 369–403):
for `φ = piecewisePowerOrliczGen γ` (`γ > 2`), `1 / β + 1 / γ = 1`, `0 < α < 2`, and a
Karhunen–Loève expansion `X(t) = ∑' k, (a_k(t) / √λ_k) ξ_k` of Fredholm eigenpairs `(a_k, λ_k)`
approximated by `karhunenLoeveModel ξ aHat lamHat N`, if `c_N ≤ δ / (β ln(2 / α))^{p / β}` and
`c_N < δ / p^{p(1 - 1/γ)}`, then `X_N` approximates `X` with reliability `1 - α` and accuracy
`δ^{1/p}` in `L_p(0, T)`. Established under standard Lean axioms. -/
theorem theorem_9_karhunen_loeve_piecewise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ cN : ℝ} (hγ : 2 < γ) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen γ) (ξ k) P)
    {B : ℝ → ℝ → ℝ} {a aHat : ℕ → ℝ → ℝ} {lam lamHat eta : ℕ → ℝ} {delta : ℕ → ℝ → ℝ}
    {N : ℕ} {X : ℝ → Ω → ℝ}
    (ha_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a k) (lam k))
    (hlamHat_pos : ∀ k : ℕ, k < N → 0 < lamHat k)
    (hdelta_eq : ∀ k : ℕ, ∀ t : ℝ, delta k t = |a k t - aHat k t|)
    (heta_eq : ∀ k : ℕ, eta k = |lam k - lamHat k|)
    (heta_lt : ∀ k : ℕ, k < N → eta k < lamHat k)
    (ha_meas : ∀ k : ℕ, AEStronglyMeasurable (a k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi (piecewisePowerOrliczGen γ) (X t) P)
    (ha_sum : ∀ t : ℝ, Summable
      (fun k : ℕ ↦ (tauPhi (piecewisePowerOrliczGen γ) (ξ k) P) ^ 2 * a k t ^ 2 / lam k))
    (hX_series : ∀ t : ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (a k t / Real.sqrt (lam k)) * ξ k ω)
        atTop (𝓝 (X t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (piecewisePowerOrliczGen γ)
        (fun ω ↦ X t ω - karhunenLoeveModel ξ aHat lamHat N t ω) P)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_int : Integrable
      (fun t : ℝ ↦ (2 * ∑ k ∈ Finset.range N,
        (tauPhi (piecewisePowerOrliczGen γ) (ξ k) P) ^ 2 *
          (delta k t ^ 2 / (lamHat k - eta k) +
            aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
              (lamHat k * (lamHat k - eta k))) +
        ∑' k : ℕ, (tauPhi (piecewisePowerOrliczGen γ) (ξ (k + N)) P) ^ 2 *
          a (k + N) t ^ 2 / lam (k + N)) ^ (p / 2))
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T,
      (2 * ∑ k ∈ Finset.range N,
        (tauPhi (piecewisePowerOrliczGen γ) (ξ k) P) ^ 2 *
          (delta k t ^ 2 / (lamHat k - eta k) +
            aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
              (lamHat k * (lamHat k - eta k))) +
        ∑' k : ℕ, (tauPhi (piecewisePowerOrliczGen γ) (ξ (k + N)) P) ^ 2 *
          a (k + N) t ^ 2 / lam (k + N)) ^ (p / 2))
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X (karhunenLoeveModel ξ aHat lamHat N) p α (δ ^ (1 / p)) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ (ha_eigen k).1
  let φ : ℝ → ℝ := piecewisePowerOrliczGen γ
  let b : ℕ → ℝ → ℝ := fun k t ↦ a k t / Real.sqrt (lam k)
  let bHat : ℕ → ℝ → ℝ := fun k t ↦ aHat k t / Real.sqrt (lamHat k)
  have hb_sq : ∀ k : ℕ, ∀ t : ℝ, |b k t| ^ 2 = a k t ^ 2 / lam k := fun k t ↦ by
    dsimp [b]; rw [sq_abs, div_pow, Real.sq_sqrt (hlam_pos k).le]
  have hb_sum : ∀ t : ℝ, Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ 2 * |b k t| ^ 2) :=
    fun t ↦ (ha_sum t).congr fun k ↦ by rw [hb_sq, mul_div_assoc]
  let S_series : ℝ → ℝ := fun t ↦
    (∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ 2 * (b k t - bHat k t) ^ 2 +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 * (b (k + N) t) ^ 2) ^ (p / 2)
  let S_kl : ℝ → ℝ := fun t ↦
    (2 * ∑ k ∈ Finset.range N,
      (tauPhi φ (ξ k) P) ^ 2 *
        (delta k t ^ 2 / (lamHat k - eta k) +
          aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
            (lamHat k * (lamHat k - eta k))) +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 *
        a (k + N) t ^ 2 / lam (k + N)) ^ (p / 2)
  have hS_nn : ∀ t : ℝ, 0 ≤ S_series t := fun t ↦
    Real.rpow_nonneg (add_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)
      (tsum_nonneg fun k ↦ by positivity)) _
  have hS_pt : ∀ t : ℝ, S_series t ≤ S_kl t := by
    intro t
    refine Real.rpow_le_rpow
      (add_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)
        (tsum_nonneg fun k ↦ by positivity)) (add_le_add ?_ ?_) (by positivity)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hkl := kl_coeff_diff_sq_le (hlam_pos k) (hlamHat_pos k hkN)
        (heta_eq k) (heta_lt k hkN) (hdelta_eq k t)
      calc (tauPhi φ (ξ k) P) ^ 2 * (b k t - bHat k t) ^ 2
          ≤ (tauPhi φ (ξ k) P) ^ 2 *
              (2 * (delta k t ^ 2 / (lamHat k - eta k) +
                aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                  (lamHat k * (lamHat k - eta k)))) :=
            mul_le_mul_of_nonneg_left hkl (sq_nonneg _)
        _ = 2 * ((tauPhi φ (ξ k) P) ^ 2 *
              (delta k t ^ 2 / (lamHat k - eta k) +
                aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                  (lamHat k * (lamHat k - eta k)))) := by ring
    · refine le_of_eq (tsum_congr fun k ↦ ?_)
      have hsq : (b (k + N) t) ^ 2 = a (k + N) t ^ 2 / lam (k + N) := by
        simpa only [sq_abs] using hb_sq (k + N) t
      rw [hsq, mul_div_assoc]
  have hS_meas : AEStronglyMeasurable S_series (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    have hhead := aestronglyMeasurable_sum_range
      (f := fun k t ↦ (tauPhi φ (ξ k) P) ^ 2 * (b k t - bHat k t) ^ 2)
      (fun k ↦ aestronglyMeasurable_const.mul
        (((aestronglyMeasurable_div_const (ha_meas k) _).sub
          (aestronglyMeasurable_div_const (haHat_meas k) _)).pow 2)) N
    have htail := aestronglyMeasurable_tsum_of_summable
      (f := fun k t ↦ (tauPhi φ (ξ (k + N)) P) ^ 2 * (b (k + N) t) ^ 2)
      (fun k ↦ aestronglyMeasurable_const.mul
        ((aestronglyMeasurable_div_const (ha_meas (k + N)) _).pow 2))
      (ae_of_all _ fun t ↦ ((summable_nat_add_iff N).mpr (hb_sum t)).congr fun k ↦ by
        simp only [sq_abs])
    exact ((hhead.add htail).aemeasurable.pow_const (p / 2)).aestronglyMeasurable
  have hS_int : Integrable S_series (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    refine hcN_int.mono' hS_meas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn t)]
    exact hS_pt t
  let cN_s : ℝ := ∫ t in (0 : ℝ)..T, S_series t
  have hcN_le : cN_s ≤ cN := by
    dsimp [cN_s]
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_mono hS_int hcN_int hS_pt
  rw [karhunenLoeveModel_eq_seriesModel]
  exact theorem_7_series_piecewise_approx hγ hconj hT hp hα1 hα2 hδ h_indep hξ_meas hξ_sub
    (fun k ↦ aestronglyMeasurable_div_const (haHat_meas k) _) hX_meas hX_sub hb_sum
    (fun t ↦ by filter_upwards [hX_series t] with ω hω; simpa only [b, mul_comm] using hω)
    (by simpa only [← karhunenLoeveModel_eq_seriesModel] using h_err_meas)
    hS_int rfl (hcN_le.trans hcN_le1) (lt_of_le_of_lt hcN_le hcN_lt2)

/-- **Theorem 10** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 405–440):
specialization of Theorem 9 deriving Mercer's diagonal identity `B(t, t) = ∑' k, a_k(t)² / λ_k`
and its summability directly from continuity, symmetry, and positive semidefiniteness of `B` and
orthonormality and completeness of the Fredholm eigenpairs `(a_k, λ_k)` (`mercer_diag_eq_tsum`),
when `τ_φ(ξ_k) = τ` for all `k` and `0 ≤ \hat{a}_k(t)` for `k < N`. Established under
standard Lean axioms. -/
theorem theorem_10_karhunen_loeve_mercer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ τ cN : ℝ} (hγ : 2 < γ) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (piecewisePowerOrliczGen γ) (ξ k) P)
    (hτ : ∀ k : ℕ, tauPhi (piecewisePowerOrliczGen γ) (ξ k) P = τ)
    {B : ℝ → ℝ → ℝ} {a aHat : ℕ → ℝ → ℝ} {lam lamHat eta : ℕ → ℝ} {delta : ℕ → ℝ → ℝ}
    {N : ℕ} {X : ℝ → Ω → ℝ}
    (hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T))
    (hB_symm : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, B t s = B s t)
    (hB_psd : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      0 ≤ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, B t s * f t * f s)
    (ha_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a k) (lam k))
    (ha_cont : ∀ k : ℕ, ContinuousOn (a k) (Set.Icc (0 : ℝ) T))
    (ha_ortho : ∀ k m : ℕ, ∫ t in (0 : ℝ)..T, a k t * a m t = if k = m then 1 else 0)
    (ha_complete : ∀ u : ℝ → ℝ, ContinuousOn u (Set.Icc (0 : ℝ) T) →
      (∀ k : ℕ, ∫ t in (0 : ℝ)..T, u t * a k t = 0) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..T, B t s * u s = 0)
    (hlamHat_pos : ∀ k : ℕ, k < N → 0 < lamHat k)
    (hdelta_eq : ∀ k : ℕ, ∀ t : ℝ, delta k t = |a k t - aHat k t|)
    (heta_eq : ∀ k : ℕ, eta k = |lam k - lamHat k|)
    (heta_lt : ∀ k : ℕ, k < N → eta k < lamHat k)
    (haHat_nonneg : ∀ k : ℕ, k < N → ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ aHat k t)
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t ∈ Set.Icc (0 : ℝ) T, MemSubPhi (piecewisePowerOrliczGen γ) (X t) P)
    (hX_series : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (a k t / Real.sqrt (lam k)) * ξ k ω)
        atTop (𝓝 (X t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (piecewisePowerOrliczGen γ)
        (fun ω ↦ X t ω - karhunenLoeveModel ξ aHat lamHat N t ω) P)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_int : Integrable
      (fun t : ℝ ↦ ((B t t - ∑ k ∈ Finset.range N,
        (aHat k t - delta k t) ^ 2 / (lamHat k + eta k)) +
        2 * ∑ k ∈ Finset.range N,
          (delta k t ^ 2 / (lamHat k - eta k) +
            aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
              (lamHat k * (lamHat k - eta k)))) ^ (p / 2))
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = τ ^ p * ∫ t in (0 : ℝ)..T,
      ((B t t - ∑ k ∈ Finset.range N,
        (aHat k t - delta k t) ^ 2 / (lamHat k + eta k)) +
        2 * ∑ k ∈ Finset.range N,
          (delta k t ^ 2 / (lamHat k - eta k) +
            aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
              (lamHat k * (lamHat k - eta k)))) ^ (p / 2))
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X (karhunenLoeveModel ξ aHat lamHat N) p α (δ ^ (1 / p)) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hhalf_nn : 0 ≤ p / 2 := div_nonneg hp0.le zero_le_two
  have hτ_nn : 0 ≤ τ := hτ 0 ▸ tauPhi_nonneg _ _ _
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ (ha_eigen k).1
  have ha_meas : ∀ k : ℕ, AEStronglyMeasurable (a k) (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    fun k ↦ ((ha_cont k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmercer : ∀ t ∈ Set.Icc (0 : ℝ) T, B t t = ∑' k : ℕ, a k t ^ 2 / lam k :=
    mercer_diag_eq_tsum hT hB_cont hB_symm hB_psd ha_eigen ha_cont ha_ortho ha_complete
  have ha_diag_sum : ∀ t ∈ Set.Icc (0 : ℝ) T, Summable (fun k : ℕ ↦ a k t ^ 2 / lam k) :=
    mercer_diag_summable hT hB_cont hB_symm hB_psd ha_eigen ha_cont ha_ortho
  let φ : ℝ → ℝ := piecewisePowerOrliczGen γ
  let X' : ℝ → Ω → ℝ := fun t ω ↦ if t ∈ Set.Icc (0 : ℝ) T then X t ω else 0
  let a' : ℕ → ℝ → ℝ := fun k t ↦ if t ∈ Set.Icc (0 : ℝ) T then a k t else 0
  let aHat' : ℕ → ℝ → ℝ := fun k t ↦ if t ∈ Set.Icc (0 : ℝ) T then aHat k t else 0
  let delta' : ℕ → ℝ → ℝ := fun k t ↦ |a' k t - aHat' k t|
  have ha'_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a' k) (lam k) := by
    intro k
    refine ⟨hlam_pos k, fun t ht ↦ ?_⟩
    simp only [a', ht, ↓reduceIte]
    rw [(ha_eigen k).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hT.le] at hs
    simp only [hs, ↓reduceIte]
  have ha'_meas : ∀ k : ℕ, AEStronglyMeasurable (a' k) (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    fun k ↦ (ha_meas k).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htIcc := Set.Ioc_subset_Icc_self ht; simp only [a', htIcc, ↓reduceIte])
  have haHat'_meas :
      ∀ k : ℕ, AEStronglyMeasurable (aHat' k) (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    fun k ↦ (haHat_meas k).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htIcc := Set.Ioc_subset_Icc_self ht; simp only [aHat', htIcc, ↓reduceIte])
  have hX'_meas : AEStronglyMeasurable (Function.uncurry X')
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P) := by
    refine hX_meas.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have htIcc := Set.Ioc_subset_Icc_self hp
    change X p.1 p.2 = X' p.1 p.2; simp only [X', htIcc, ↓reduceIte]
  have hX'_sub : ∀ t : ℝ, MemSubPhi φ (X' t) P := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) T
    · simpa only [X', ht, ↓reduceIte] using hX_sub t ht
    · simpa only [X', ht, ↓reduceIte] using
        memSubPhi_zero (isNOrliczFunction_piecewisePowerOrliczGen hγ)
  have ha'_sum : ∀ t : ℝ, Summable
      (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ 2 * a' k t ^ 2 / lam k) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) T
    · rw [show (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ 2 * a' k t ^ 2 / lam k) =
          fun k ↦ τ ^ 2 * (a k t ^ 2 / lam k) from funext fun k ↦ by
            simp only [a', ht, ↓reduceIte]; rw [hτ k, mul_div_assoc]]
      exact (ha_diag_sum t ht).mul_left (τ ^ 2)
    · simp only [a', ht, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, summable_zero]
  have hX'_series : ∀ t : ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (a' k t / Real.sqrt (lam k)) * ξ k ω)
        atTop (𝓝 (X' t ω)) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) T
    · filter_upwards [hX_series t ht] with ω hω; simpa only [X', a', ht, ↓reduceIte] using hω
    · exact ae_of_all P fun ω ↦ by
        simp only [X', a', ht, ↓reduceIte, zero_div, zero_mul, Finset.sum_const_zero]
        exact tendsto_const_nhds
  have h_err_meas' : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi φ (fun ω ↦ X' t ω - karhunenLoeveModel ξ aHat' lamHat N t ω) P)
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    refine h_err_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htIcc := Set.Ioc_subset_Icc_self ht
    rw [show (fun ω ↦ X t ω - karhunenLoeveModel ξ aHat lamHat N t ω) =
        fun ω ↦ X' t ω - karhunenLoeveModel ξ aHat' lamHat N t ω from
      funext fun ω ↦ by simp only [X', aHat', karhunenLoeveModel_apply, htIcc, ↓reduceIte]]
  let f9 : ℝ → ℝ := fun t ↦
    (2 * ∑ k ∈ Finset.range N,
      (tauPhi φ (ξ k) P) ^ 2 *
        (delta' k t ^ 2 / (lamHat k - eta k) +
          aHat' k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
            (lamHat k * (lamHat k - eta k))) +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 *
        a' (k + N) t ^ 2 / lam (k + N)) ^ (p / 2)
  let g10 : ℝ → ℝ := fun t ↦
    ((B t t - ∑ k ∈ Finset.range N,
      (aHat k t - delta k t) ^ 2 / (lamHat k + eta k)) +
      2 * ∑ k ∈ Finset.range N,
        (delta k t ^ 2 / (lamHat k - eta k) +
          aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
            (lamHat k * (lamHat k - eta k)))) ^ (p / 2)
  have hf9_nn : ∀ t : ℝ, 0 ≤ f9 t := fun t ↦ by
    refine Real.rpow_nonneg (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_))
      (tsum_nonneg fun k ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (hlam_pos (k + N)).le)) _
    have hkN := Finset.mem_range.mp hk
    have hdiff_pos : 0 < lamHat k - eta k := by linarith [heta_lt k hkN]
    have hlamHat_k : 0 < lamHat k := hlamHat_pos k hkN
    positivity
  suffices hres : ApproxInLp T X' (karhunenLoeveModel ξ aHat' lamHat N) p α (δ ^ (1 / p)) P by
    refine approxInLp_congr_Icc hT ?_ ?_ hres
    · intro t ht ω; simp only [X', ht, ↓reduceIte]
    · intro t ht ω; simp only [karhunenLoeveModel_apply, aHat', ht, ↓reduceIte]
  rcases eq_or_lt_of_le hτ_nn with rfl | hτ_pos
  · have hf9_zero : f9 = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      simp [f9, φ, hτ, Real.zero_rpow (div_pos hp0 zero_lt_two).ne']
    have hcN_zero : cN = 0 := by rw [hcN_eq, Real.zero_rpow hp0.ne', zero_mul]
    exact theorem_9_karhunen_loeve_piecewise hγ hconj hT hp hα1 hα2 hδ h_indep hξ_meas hξ_sub
      ha'_eigen hlamHat_pos (fun _ _ ↦ rfl) heta_eq heta_lt ha'_meas haHat'_meas hX'_meas hX'_sub
      ha'_sum hX'_series h_err_meas'
      (by change Integrable f9 _; rw [hf9_zero]; exact integrable_zero _ _ _)
      (by change (0 : ℝ) = ∫ t in (0 : ℝ)..T, f9 t; rw [hf9_zero]; simp)
      (hcN_zero ▸ hcN_le1) (hcN_zero ▸ hcN_lt2)
  · have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
    have hf9_le : ∀ t ∈ Set.Icc (0 : ℝ) T, f9 t ≤ τ ^ p * g10 t := by
      intro t ht
      have htail_eq : ∑' k : ℕ, a (k + N) t ^ 2 / lam (k + N) =
          B t t - ∑ k ∈ Finset.range N, a k t ^ 2 / lam k := by
        linarith [(ha_diag_sum t ht).sum_add_tsum_nat_add N, hmercer t ht]
      have hsum_le : ∑ k ∈ Finset.range N, (aHat k t - delta k t) ^ 2 / (lamHat k + eta k) ≤
          ∑ k ∈ Finset.range N, a k t ^ 2 / lam k :=
        Finset.sum_le_sum fun k hk ↦ mercer_diag_term_ge (hlam_pos k)
          (hlamHat_pos k (Finset.mem_range.mp hk)) (heta_eq k) (hdelta_eq k t)
          (haHat_nonneg k (Finset.mem_range.mp hk) t ht)
      have ha'_eq_t : ∀ k : ℕ, a' k t = a k t := fun k ↦ by simp only [a', ht, ↓reduceIte]
      have haHat'_eq_t : ∀ k : ℕ, aHat' k t = aHat k t := fun k ↦ by
        simp only [aHat', ht, ↓reduceIte]
      have hdelta'_eq_t : ∀ k : ℕ, delta' k t = delta k t := fun k ↦ by
        dsimp [delta']; rw [ha'_eq_t k, haHat'_eq_t k, hdelta_eq k t]
      have hhead_eq :
          ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ 2 *
            (delta' k t ^ 2 / (lamHat k - eta k) +
              aHat' k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                (lamHat k * (lamHat k - eta k))) =
          τ ^ 2 * ∑ k ∈ Finset.range N,
            (delta k t ^ 2 / (lamHat k - eta k) +
              aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                (lamHat k * (lamHat k - eta k))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hτ k, hdelta'_eq_t k, haHat'_eq_t k]
      have htail_tau :
          ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 * a' (k + N) t ^ 2 / lam (k + N) =
            τ ^ 2 * ∑' k : ℕ, a (k + N) t ^ 2 / lam (k + N) := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [hτ (k + N), ha'_eq_t, mul_div_assoc]
      have hinside_le :
          2 * ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ 2 *
            (delta' k t ^ 2 / (lamHat k - eta k) +
              aHat' k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                (lamHat k * (lamHat k - eta k))) +
          ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 * a' (k + N) t ^ 2 / lam (k + N) ≤
          τ ^ 2 * ((B t t - ∑ k ∈ Finset.range N,
            (aHat k t - delta k t) ^ 2 / (lamHat k + eta k)) +
            2 * ∑ k ∈ Finset.range N, (delta k t ^ 2 / (lamHat k - eta k) +
              aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                (lamHat k * (lamHat k - eta k)))) := by
        rw [hhead_eq, htail_tau, htail_eq]; nlinarith [hτ2_pos.le, hsum_le]
      have hinside_nn : 0 ≤
          2 * ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ 2 *
            (delta' k t ^ 2 / (lamHat k - eta k) +
              aHat' k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                (lamHat k * (lamHat k - eta k))) +
          ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ 2 * a' (k + N) t ^ 2 / lam (k + N) := by
        refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_))
          (tsum_nonneg fun k ↦ div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (hlam_pos (k + N)).le)
        have hkN := Finset.mem_range.mp hk
        have hdiff_pos : 0 < lamHat k - eta k := by linarith [heta_lt k hkN]
        have hlamHat_k : 0 < lamHat k := hlamHat_pos k hkN
        positivity
      refine (Real.rpow_le_rpow hinside_nn hinside_le hhalf_nn).trans_eq ?_
      have hbig_nn : 0 ≤ (B t t - ∑ k ∈ Finset.range N,
          (aHat k t - delta k t) ^ 2 / (lamHat k + eta k)) +
          2 * ∑ k ∈ Finset.range N, (delta k t ^ 2 / (lamHat k - eta k) +
            aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
              (lamHat k * (lamHat k - eta k))) := by nlinarith [hτ2_pos, hinside_nn, hinside_le]
      dsimp [g10]; rw [Real.mul_rpow (sq_nonneg τ) hbig_nn, ← Real.rpow_two, ← Real.rpow_mul hτ_nn]
      congr 2; ring
    have hf9_meas : AEStronglyMeasurable f9 (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      have hhead := aestronglyMeasurable_const (b := (2 : ℝ)).mul (aestronglyMeasurable_sum_range
        (f := fun k t ↦ (tauPhi φ (ξ k) P) ^ 2 * (delta' k t ^ 2 / (lamHat k - eta k) +
          aHat' k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
            (lamHat k * (lamHat k - eta k))))
        (fun k ↦ aestronglyMeasurable_const.mul
          ((aestronglyMeasurable_div_const (((ha'_meas k).sub (haHat'_meas k)).norm.pow 2) _).add
            (aestronglyMeasurable_div_const (((haHat'_meas k).pow 2).mul_const _) _))) N)
      have htail := aestronglyMeasurable_tsum_of_summable
        (f := fun k t ↦ (tauPhi φ (ξ (k + N)) P) ^ 2 * a' (k + N) t ^ 2 / lam (k + N))
        (fun k ↦ aestronglyMeasurable_div_const
          (aestronglyMeasurable_const.mul ((ha'_meas (k + N)).pow 2)) _)
        (ae_of_all _ fun t ↦ (summable_nat_add_iff N).mpr (ha'_sum t))
      exact ((hhead.add htail).aemeasurable.pow_const (p / 2)).aestronglyMeasurable
    have hf9_int : Integrable f9 (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      refine (hcN_int.const_mul (τ ^ p)).mono' hf9_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hf9_nn t)]
      exact hf9_le t (Set.Ioc_subset_Icc_self ht)
    have hcN9_le : ∫ t in (0 : ℝ)..T, f9 t ≤ cN := by
      rw [hcN_eq, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine integral_mono_ae hf9_int (hcN_int.const_mul (τ ^ p)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf9_le t (Set.Ioc_subset_Icc_self ht)
    exact theorem_9_karhunen_loeve_piecewise hγ hconj hT hp hα1 hα2 hδ h_indep hξ_meas hξ_sub
      ha'_eigen hlamHat_pos (fun _ _ ↦ rfl) heta_eq heta_lt ha'_meas haHat'_meas hX'_meas hX'_sub
      ha'_sum hX'_series h_err_meas' hf9_int rfl
      (hcN9_le.trans hcN_le1) (lt_of_le_of_lt hcN9_le hcN_lt2)

/-- **Theorem 11** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 443–463):
for `φ = powerOrliczGen γ` (`1 < γ < 2`), `1 / β + 1 / γ = 1`, and a Karhunen–Loève
expansion `X(t) = ∑' k, (a_k(t) / √λ_k) ξ_k` of Fredholm eigenpairs `(a_k, λ_k)` approximated by
`karhunenLoeveModel ξ aHat lamHat N`, if `c_N ≤ δ / (β ln(2 / α))^{p / β}` and
`c_N < δ / p^{p(1 - 1/γ)}`, then `X_N` approximates `X` with reliability `1 - α` and accuracy
`δ^{1/p}` in `L_p(0, T)`. Established under standard Lean axioms. -/
theorem theorem_11_karhunen_loeve_power {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ β T p α δ cN : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hconj : 1 / β + 1 / γ = 1)
    (hT : 0 < T) (hp : 1 ≤ p) (hα1 : 0 < α) (hα2 : α < 2) (hδ : 0 < δ)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (hξ_meas : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (hξ_sub : ∀ k : ℕ, MemSubPhi (powerOrliczGen γ) (ξ k) P)
    {B : ℝ → ℝ → ℝ} {a aHat : ℕ → ℝ → ℝ} {lam lamHat eta : ℕ → ℝ} {delta : ℕ → ℝ → ℝ}
    {N : ℕ} {X : ℝ → Ω → ℝ}
    (ha_eigen : ∀ k : ℕ, IsFredholmEigenpair T B (a k) (lam k))
    (hlamHat_pos : ∀ k : ℕ, k < N → 0 < lamHat k)
    (hdelta_eq : ∀ k : ℕ, ∀ t : ℝ, delta k t = |a k t - aHat k t|)
    (heta_eq : ∀ k : ℕ, eta k = |lam k - lamHat k|)
    (heta_lt : ∀ k : ℕ, k < N → eta k < lamHat k)
    (ha_meas : ∀ k : ℕ, AEStronglyMeasurable (a k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (haHat_meas : ∀ k : ℕ, AEStronglyMeasurable (aHat k) (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P))
    (hX_sub : ∀ t : ℝ, MemSubPhi (powerOrliczGen γ) (X t) P)
    (ha_sum : ∀ t : ℝ, Summable
      (fun k : ℕ ↦ (tauPhi (powerOrliczGen γ) (ξ k) P) ^ γ * |a k t| ^ γ / lam k ^ (γ / 2)))
    (hX_series : ∀ t : ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, (a k t / Real.sqrt (lam k)) * ξ k ω)
        atTop (𝓝 (X t ω)))
    (h_err_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ tauPhi (powerOrliczGen γ)
        (fun ω ↦ X t ω - karhunenLoeveModel ξ aHat lamHat N t ω) P)
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_int : Integrable
      (fun t : ℝ ↦ (2 ^ (γ - 1) * ∑ k ∈ Finset.range N,
        (tauPhi (powerOrliczGen γ) (ξ k) P) ^ γ *
          (delta k t ^ γ / (lamHat k - eta k) ^ (γ / 2) +
            |aHat k t| ^ γ * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ γ /
              (lamHat k * (lamHat k - eta k)) ^ (γ / 2)) +
        ∑' k : ℕ, (tauPhi (powerOrliczGen γ) (ξ (k + N)) P) ^ γ *
          |a (k + N) t| ^ γ / lam (k + N) ^ (γ / 2)) ^ (p / γ))
      (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hcN_eq : cN = ∫ t in (0 : ℝ)..T,
      (2 ^ (γ - 1) * ∑ k ∈ Finset.range N,
        (tauPhi (powerOrliczGen γ) (ξ k) P) ^ γ *
          (delta k t ^ γ / (lamHat k - eta k) ^ (γ / 2) +
            |aHat k t| ^ γ * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ γ /
              (lamHat k * (lamHat k - eta k)) ^ (γ / 2)) +
        ∑' k : ℕ, (tauPhi (powerOrliczGen γ) (ξ (k + N)) P) ^ γ *
          |a (k + N) t| ^ γ / lam (k + N) ^ (γ / 2)) ^ (p / γ))
    (hcN_le1 : cN ≤ δ / (β * Real.log (2 / α)) ^ (p / β))
    (hcN_lt2 : cN < δ / p ^ (p * (1 - 1 / γ))) :
    ApproxInLp T X (karhunenLoeveModel ξ aHat lamHat N) p α (δ ^ (1 / p)) P := by
  have hγ0 : 0 < γ := by linarith
  have hγ1_sub : 0 < γ - 1 := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpg_nn : 0 ≤ p / γ := div_nonneg hp0.le hγ0.le
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ (ha_eigen k).1
  let φ : ℝ → ℝ := powerOrliczGen γ
  let b : ℕ → ℝ → ℝ := fun k t ↦ a k t / Real.sqrt (lam k)
  let bHat : ℕ → ℝ → ℝ := fun k t ↦ aHat k t / Real.sqrt (lamHat k)
  have hb_rpow : ∀ k : ℕ, ∀ t : ℝ, |b k t| ^ γ = |a k t| ^ γ / lam k ^ (γ / 2) := fun k t ↦ by
    dsimp [b]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hlam_pos k)),
      Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (hlam_pos k).le]
    congr 2; ring
  have hb_sum : ∀ t : ℝ, Summable (fun k : ℕ ↦ (tauPhi φ (ξ k) P) ^ γ * |b k t| ^ γ) :=
    fun t ↦ (ha_sum t).congr fun k ↦ by rw [hb_rpow, mul_div_assoc]
  let S_series : ℝ → ℝ := fun t ↦
    (∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ γ * |b k t - bHat k t| ^ γ +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ γ * |b (k + N) t| ^ γ) ^ (p / γ)
  let S_kl : ℝ → ℝ := fun t ↦
    (2 ^ (γ - 1) * ∑ k ∈ Finset.range N,
      (tauPhi φ (ξ k) P) ^ γ *
        (delta k t ^ γ / (lamHat k - eta k) ^ (γ / 2) +
          |aHat k t| ^ γ * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ γ /
            (lamHat k * (lamHat k - eta k)) ^ (γ / 2)) +
      ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ γ *
        |a (k + N) t| ^ γ / lam (k + N) ^ (γ / 2)) ^ (p / γ)
  have htau_rpow_nn : ∀ k : ℕ, 0 ≤ (tauPhi φ (ξ k) P) ^ γ := fun k ↦
    Real.rpow_nonneg (tauPhi_nonneg _ _ _) γ
  have hsum_nn : ∀ t : ℝ, 0 ≤
      ∑ k ∈ Finset.range N, (tauPhi φ (ξ k) P) ^ γ * |b k t - bHat k t| ^ γ +
        ∑' k : ℕ, (tauPhi φ (ξ (k + N)) P) ^ γ * |b (k + N) t| ^ γ := fun t ↦
    add_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (htau_rpow_nn k) (Real.rpow_nonneg (abs_nonneg _) γ))
      (tsum_nonneg fun k ↦ mul_nonneg (htau_rpow_nn (k + N)) (Real.rpow_nonneg (abs_nonneg _) γ))
  have hS_nn : ∀ t : ℝ, 0 ≤ S_series t := fun t ↦ Real.rpow_nonneg (hsum_nn t) _
  have hS_pt : ∀ t : ℝ, S_series t ≤ S_kl t := by
    intro t
    refine Real.rpow_le_rpow (hsum_nn t) (add_le_add ?_ ?_) hpg_nn
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hkl := kl_coeff_diff_rpow_le hγ1 (hlam_pos k) (hlamHat_pos k hkN)
        (heta_eq k) (heta_lt k hkN) (hdelta_eq k t)
      calc (tauPhi φ (ξ k) P) ^ γ * |b k t - bHat k t| ^ γ
          ≤ (tauPhi φ (ξ k) P) ^ γ *
              (2 ^ (γ - 1) * (delta k t ^ γ / (lamHat k - eta k) ^ (γ / 2) +
                |aHat k t| ^ γ * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ γ /
                  (lamHat k * (lamHat k - eta k)) ^ (γ / 2))) :=
            mul_le_mul_of_nonneg_left hkl (Real.rpow_nonneg (tauPhi_nonneg _ _ _) _)
        _ = 2 ^ (γ - 1) * ((tauPhi φ (ξ k) P) ^ γ *
              (delta k t ^ γ / (lamHat k - eta k) ^ (γ / 2) +
                |aHat k t| ^ γ * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ γ /
                  (lamHat k * (lamHat k - eta k)) ^ (γ / 2))) := by ring
    · refine le_of_eq (tsum_congr fun k ↦ ?_)
      rw [hb_rpow (k + N) t, mul_div_assoc]
  have hS_meas : AEStronglyMeasurable S_series (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    have hhead := aestronglyMeasurable_sum_range
      (f := fun k t ↦ (tauPhi φ (ξ k) P) ^ γ * |b k t - bHat k t| ^ γ)
      (fun k ↦ aestronglyMeasurable_const.mul
        ((((aestronglyMeasurable_div_const (ha_meas k) _).sub
          (aestronglyMeasurable_div_const (haHat_meas k) _)).norm.aemeasurable.pow_const
          γ).aestronglyMeasurable)) N
    have htail := aestronglyMeasurable_tsum_of_summable
      (f := fun k t ↦ (tauPhi φ (ξ (k + N)) P) ^ γ * |b (k + N) t| ^ γ)
      (fun k ↦ aestronglyMeasurable_const.mul
        (((aestronglyMeasurable_div_const (ha_meas (k + N)) _).norm.aemeasurable.pow_const
          γ).aestronglyMeasurable))
      (ae_of_all _ fun t ↦ (summable_nat_add_iff N).mpr (hb_sum t))
    exact ((hhead.add htail).aemeasurable.pow_const (p / γ)).aestronglyMeasurable
  have hS_int : Integrable S_series (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    refine hcN_int.mono' hS_meas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn t)]
    exact hS_pt t
  let cN_s : ℝ := ∫ t in (0 : ℝ)..T, S_series t
  have hcN_le : cN_s ≤ cN := by
    dsimp [cN_s]
    rw [hcN_eq, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_mono hS_int hcN_int hS_pt
  rw [karhunenLoeveModel_eq_seriesModel]
  exact theorem_8_series_power_approx hγ1 hγ2 hconj hT hp hα1 hα2 hδ h_indep hξ_meas hξ_sub
    (fun k ↦ aestronglyMeasurable_div_const (haHat_meas k) _) hX_meas hX_sub hb_sum
    (fun t ↦ by filter_upwards [hX_series t] with ω hω; simpa only [b, mul_comm] using hω)
    (by simpa only [← karhunenLoeveModel_eq_seriesModel] using h_err_meas)
    hS_int rfl (hcN_le.trans hcN_le1) (lt_of_le_of_lt hcN_le hcN_lt2)

end KarhunenLoeveTheorems

end Papers.arxiv_2505_02302
