module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.ScatteringConditions
public import Papers.arxiv_2502_08604.LocalCondition
public import Papers.arxiv_2502_08604.SobolevBridges
public import Papers.arxiv_2502_08604.SobolevScattering
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global Forward Existence and Local Scattering Condition

Formalization under standard Lean axioms of the global forward Cauchy theory and local
scattering criterion from Section 1.2 and Section 2.3 of Gaspard Ohlmann, "Scattering of Rational
Solutions to the Half-Wave Maps Equation" (arXiv:2502.08604):
1. Cutoff ODE construction proving global forward existence and estimates $(\alpha)$–$(\delta)$
   (`proposition_scattering`, Section 2.3, Proposition `scattering`).
2. Local scattering corollary under the $\alpha_0 > 0$ threshold (`corollary_localAlpha`,
   `corollary_localAlpha_solution`).
3. Local scattering theorem with Sobolev and pole/spin asymptotics
   (`theorem_localCondition_ordered`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate NNReal Topology
open Finset Filter

variable {N : ℕ}

/-! ### 1. Globally Lipschitz Cutoff Field for the Spin/Pole ODE -/

private lemma lipschitzWith_pi_mpr {E ι : Type*} {α : ι → Type*} [PseudoEMetricSpace E]
    [Fintype ι] [∀ i, PseudoEMetricSpace (α i)] {K : ℝ≥0} {f : E → ∀ i, α i}
    (h : ∀ i, LipschitzWith K (fun u ↦ f u i)) : LipschitzWith K f :=
  fun u v ↦ (edist_pi_le_iff).mpr fun i ↦ h i u v

private lemma lipschitzWith_pi_mp {E ι : Type*} {α : ι → Type*} [PseudoEMetricSpace E]
    [Fintype ι] [∀ i, PseudoEMetricSpace (α i)] {K : ℝ≥0} {f : E → ∀ i, α i}
    (h : LipschitzWith K f) (i : ι) : LipschitzWith K (fun u ↦ f u i) :=
  fun u v ↦ (edist_le_pi_edist _ _ i).trans (h u v)

private lemma exists_lip_smul {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → ℂ} {g : E → F}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (hg : ∃ K : ℝ≥0, LipschitzWith K g)
    (hfb : ∃ M : ℝ, ∀ u, ‖f u‖ ≤ M) (hgb : ∃ M : ℝ, ∀ u, ‖g u‖ ≤ M) :
    (∃ K : ℝ≥0, LipschitzWith K (fun u ↦ f u • g u)) ∧ (∃ M : ℝ, ∀ u, ‖f u • g u‖ ≤ M) := by
  rcases hf with ⟨Kf, hKf⟩; rcases hg with ⟨Kg, hKg⟩
  rcases hfb with ⟨Mf₀, hMf⟩; rcases hgb with ⟨Mg₀, hMg⟩
  let Mf := max Mf₀ 0; let Mg := max Mg₀ 0
  let K₀ : ℝ≥0 := ⟨(Kf : ℝ) * Mg + Mf * (Kg : ℝ), by positivity⟩
  have hMf' : ∀ u, ‖f u‖ ≤ Mf := fun u ↦ (hMf u).trans (le_max_left _ _)
  have hMg' : ∀ u, ‖g u‖ ≤ Mg := fun u ↦ (hMg u).trans (le_max_left _ _)
  refine ⟨⟨K₀, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩,
    ⟨Mf * Mg, fun u ↦ (norm_smul (f u) (g u)).le.trans
      (mul_le_mul (hMf' u) (hMg' u) (norm_nonneg _) (le_max_right _ _))⟩⟩
  rw [dist_eq_norm]; change ‖f u • g u - f v • g v‖ ≤ ((Kf : ℝ) * Mg + Mf * (Kg : ℝ)) * dist u v
  have h1 := hKf.dist_le_mul u v; have h2 := hKg.dist_le_mul u v
  rw [dist_eq_norm] at h1 h2
  calc ‖f u • g u - f v • g v‖
      = ‖(f u - f v) • g u + f v • (g u - g v)‖ := by rw [sub_smul, smul_sub]; abel_nf
    _ ≤ ‖(f u - f v) • g u‖ + ‖f v • (g u - g v)‖ := norm_add_le _ _
    _ = ‖f u - f v‖ * ‖g u‖ + ‖f v‖ * ‖g u - g v‖ := by rw [norm_smul, norm_smul]
    _ ≤ ((Kf : ℝ) * dist u v) * Mg + Mf * ((Kg : ℝ) * dist u v) := add_le_add
          (mul_le_mul h1 (hMg' u) (norm_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg))
          (mul_le_mul (hMf' v) h2 (norm_nonneg _) (le_max_right _ _))
    _ = ((Kf : ℝ) * Mg + Mf * (Kg : ℝ)) * dist u v := by ring

private lemma exists_lip_mul {E : Type*} [PseudoMetricSpace E] {f g : E → ℂ}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (hg : ∃ K : ℝ≥0, LipschitzWith K g)
    (hfb : ∃ M : ℝ, ∀ u, ‖f u‖ ≤ M) (hgb : ∃ M : ℝ, ∀ u, ‖g u‖ ≤ M) :
    (∃ K : ℝ≥0, LipschitzWith K (fun u ↦ f u * g u)) ∧ (∃ M : ℝ, ∀ u, ‖f u * g u‖ ≤ M) :=
  exists_lip_smul hf hg hfb hgb

private lemma exists_lip_sum {E F ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun u ↦ ∑ i ∈ s, f i u) := by
  choose K hK using hf
  refine ⟨∑ i ∈ s, K i, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, ← sum_sub_distrib, NNReal.coe_sum, sum_mul]
  exact (norm_sum_le s _).trans (sum_le_sum fun i _ ↦ by
    simpa only [dist_eq_norm] using (hK i).dist_le_mul u v)

private def clampR (R t : ℝ) : ℝ := max (-R) (min R t)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampR R t| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {R t : ℝ} (ht : |t| ≤ R) : clampR R t = t := by
  have h := abs_le.mp ht; simp [clampR, min_eq_right h.2, max_eq_right h.1]

private lemma abs_clampR_sub_le (R x y : ℝ) : |clampR R x - clampR R y| ≤ |x - y| := by
  have hstep : ∀ a b : ℝ, clampR R a - clampR R b ≤ |a - b| := fun a b ↦ by
    have h1 : min R a ≤ clampR R b + |a - b| := by
      dsimp only [clampR]
      rcases max_cases (-R) (min R b) with ⟨hmax, hle⟩ | ⟨hmax, _⟩ <;>
        rcases min_cases R b with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmax]
      · linarith [min_le_left R a, abs_nonneg (a - b), hmin]
      · linarith [min_le_right R a, le_abs_self (a - b), hmin]
      · rw [hmin]; linarith [min_le_left R a, abs_nonneg (a - b)]
      · rw [hmin]; linarith [min_le_right R a, le_abs_self (a - b)]
    have hlb : -R ≤ clampR R b := le_max_left _ _
    have h2 : clampR R a ≤ clampR R b + |a - b| :=
      max_le (by linarith [hlb, abs_nonneg (a - b)]) h1
    linarith
  exact abs_sub_le_iff.mpr ⟨hstep x y, by simpa only [abs_sub_comm] using hstep y x⟩

private def clampC (R : ℝ) (z : ℂ) : ℂ := ⟨clampR R z.re, clampR R z.im⟩

private lemma norm_clampC_le {R : ℝ} (hR : 0 ≤ R) (z : ℂ) : ‖clampC R z‖ ≤ 2 * R :=
  (Complex.norm_le_abs_re_add_abs_im _).trans
    (by simp only [clampC]; linarith [abs_clampR_le hR z.re, abs_clampR_le hR z.im])

private lemma clampC_eq_self {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : clampC R z = z :=
  Complex.ext (clampR_eq_self ((Complex.abs_re_le_norm z).trans hz))
    (clampR_eq_self ((Complex.abs_im_le_norm z).trans hz))

private lemma lipschitzWith_clampC (R : ℝ) : LipschitzWith 2 (clampC R) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  calc ‖clampC R z - clampC R w‖
      ≤ |clampR R z.re - clampR R w.re| + |clampR R z.im - clampR R w.im| :=
        (Complex.norm_le_abs_re_add_abs_im _).trans_eq (by simp [clampC])
    _ ≤ |z.re - w.re| + |z.im - w.im| :=
        add_le_add (abs_clampR_sub_le R z.re w.re) (abs_clampR_sub_le R z.im w.im)
    _ ≤ ‖z - w‖ + ‖z - w‖ :=
        add_le_add (Complex.abs_re_le_norm (z - w)) (Complex.abs_im_le_norm (z - w))
    _ = 2 * ‖z - w‖ := by ring

private def clampVec (R : ℝ) (u : Fin 3 → ℂ) : Fin 3 → ℂ := fun i ↦ clampC R (u i)

private lemma norm_clampVec_le {R : ℝ} (hR : 0 ≤ R) (u : Fin 3 → ℂ) :
    ‖clampVec R u‖ ≤ 2 * R :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ norm_clampC_le hR (u i)

private lemma clampVec_eq_self {R : ℝ} {u : Fin 3 → ℂ} (hu : spinNorm u ≤ R) :
    clampVec R u = u :=
  funext fun i ↦ clampC_eq_self ((pi_norm_le_iff_of_nonneg ((spinNorm_nonneg u).trans hu)).mp
    ((norm_le_spinNorm u).trans hu) i)

private lemma lipschitzWith_clampVec (R : ℝ) : LipschitzWith 2 (clampVec R) :=
  lipschitzWith_pi_mpr fun i u v ↦
    ((lipschitzWith_clampC R) (u i) (v i)).trans (by gcongr; exact edist_le_pi_edist u v i)

private def bump (r t : ℝ) : ℝ := max 0 (min 1 (2 * t / r - 1))

private lemma bump_nonneg (r t : ℝ) : 0 ≤ bump r t := le_max_left _ _
private lemma bump_le_one (r t : ℝ) : bump r t ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma bump_eq_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2) : bump r t = 0 := by
  have h : 2 * t / r - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hr]; linarith
  simp [bump, min_eq_right (h.trans zero_le_one), h]

private lemma bump_eq_one {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : bump r t = 1 := by
  have h : 1 ≤ 2 * t / r - 1 := by
    rw [le_sub_iff_add_le, show (1 + 1 : ℝ) = 2 by norm_num, le_div_iff₀ hr]; nlinarith
  simp [bump, min_eq_left h]

private lemma abs_bump_sub_le {r : ℝ} (hr : 0 < r) (t₁ t₂ : ℝ) :
    |bump r t₁ - bump r t₂| ≤ (2 / r) * |t₁ - t₂| := by
  let h (t : ℝ) := 2 * t / r - 1
  have hab : ∀ a b, |h a - h b| = (2 / r) * |a - b| := fun a b ↦ by
    rw [show h a - h b = (2 / r) * (a - b) by simp only [h]; ring, abs_mul,
      abs_of_pos (div_pos two_pos hr)]
  have hstep : ∀ a b : ℝ, bump r a - bump r b ≤ (2 / r) * |a - b| := fun a b ↦ by
    rw [← hab a b]
    have h1 : min 1 (h a) ≤ bump r b + |h a - h b| := by
      dsimp only [bump]
      rcases max_cases (0 : ℝ) (min 1 (h b)) with ⟨hmax, hle⟩ | ⟨hmax, _⟩ <;>
        rcases min_cases (1 : ℝ) (h b) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmax]
      · linarith [min_le_left (1 : ℝ) (h a), abs_nonneg (h a - h b), hmin]
      · linarith [min_le_right (1 : ℝ) (h a), le_abs_self (h a - h b), hmin]
      · rw [hmin]; linarith [min_le_left (1 : ℝ) (h a), abs_nonneg (h a - h b)]
      · rw [hmin]; linarith [min_le_right (1 : ℝ) (h a), le_abs_self (h a - h b)]
    have h2 : bump r a ≤ bump r b + |h a - h b| :=
      max_le (by linarith [bump_nonneg r b, abs_nonneg (h a - h b)]) h1
    linarith
  exact abs_sub_le_iff.mpr ⟨hstep t₁ t₂, by simpa only [abs_sub_comm] using hstep t₂ t₁⟩

private def invBump (r : ℝ) (w : ℂ) : ℂ := ((bump r ‖w‖ : ℝ) : ℂ) * w⁻¹

private lemma invBump_eq_inv {r : ℝ} {w : ℂ} (hr : 0 < r) (hw : r ≤ ‖w‖) :
    invBump r w = w⁻¹ := by
  simp [invBump, bump_eq_one hr hw]

private lemma norm_invBump_le {r : ℝ} (hr : 0 < r) (w : ℂ) : ‖invBump r w‖ ≤ 2 / r := by
  by_cases hw : ‖w‖ ≤ r / 2
  · simp only [invBump, bump_eq_zero hr hw, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · push Not at hw; rw [invBump, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (bump_nonneg r ‖w‖), norm_inv]
    calc bump r ‖w‖ * ‖w‖⁻¹ ≤ 1 * (r / 2)⁻¹ :=
          mul_le_mul (bump_le_one r ‖w‖) (inv_anti₀ (half_pos hr) hw.le) (by positivity)
            zero_le_one
      _ = 2 / r := by ring

private lemma lipschitzWith_invBump {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨8 / r ^ 2, by positivity⟩ (invBump r) := by
  let K₀ : ℝ≥0 := ⟨8 / r ^ 2, by positivity⟩
  change LipschitzWith K₀ (invBump r)
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖invBump r w₁ - invBump r w₂‖ ≤ (8 / r ^ 2) * ‖w₁ - w₂‖
  have hcross : ∀ a b : ℂ, ‖a‖ ≤ r / 2 → r / 2 < ‖b‖ →
      ‖invBump r a - invBump r b‖ ≤ (8 / r ^ 2) * ‖a - b‖ := fun a b ha hb ↦ by
    rw [invBump, bump_eq_zero hr ha, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg,
      invBump, norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg r ‖b‖), norm_inv]
    have h1 : |bump r ‖b‖ - bump r (r / 2)| ≤ (2 / r) * |‖b‖ - r / 2| :=
      abs_bump_sub_le hr ‖b‖ (r / 2)
    rw [bump_eq_zero hr le_rfl, sub_zero,
      abs_of_nonneg (bump_nonneg r ‖b‖), abs_of_pos (sub_pos.mpr hb)] at h1
    have h2 : ‖b‖ - r / 2 ≤ ‖a - b‖ := by
      have := abs_norm_sub_norm_le a b; rw [abs_le] at this; linarith
    calc bump r ‖b‖ * ‖b‖⁻¹ ≤ ((2 / r) * ‖a - b‖) * (r / 2)⁻¹ :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (inv_anti₀ (half_pos hr) hb.le) (by positivity) (by positivity)
      _ = (4 / r ^ 2) * ‖a - b‖ := by ring
      _ ≤ (8 / r ^ 2) * ‖a - b‖ := by gcongr; norm_num
  by_cases h1 : ‖w₁‖ ≤ r / 2 <;> by_cases h2 : ‖w₂‖ ≤ r / 2
  · rw [invBump, invBump, bump_eq_zero hr h1, bump_eq_zero hr h2, Complex.ofReal_zero]
    simp only [zero_mul, sub_self, norm_zero]
    positivity
  · push Not at h2; exact hcross w₁ w₂ h1 h2
  · push Not at h1; simpa only [norm_sub_rev] using hcross w₂ w₁ h2 h1
  · push Not at h1 h2
    have hw1 : w₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hw2 : w₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hsplit : invBump r w₁ - invBump r w₂ =
        ((bump r ‖w₁‖ - bump r ‖w₂‖ : ℝ) : ℂ) * w₁⁻¹ +
        ((bump r ‖w₂‖ : ℝ) : ℂ) * ((w₂ - w₁) / (w₁ * w₂)) := by
      simp only [invBump, Complex.ofReal_sub]; field_simp [hw1, hw2]; ring
    rw [hsplit]
    have hA : ‖((bump r ‖w₁‖ - bump r ‖w₂‖ : ℝ) : ℂ) * w₁⁻¹‖ ≤ (4 / r ^ 2) * ‖w₁ - w₂‖ := by
      rw [norm_mul, Complex.norm_real, norm_inv]
      calc |bump r ‖w₁‖ - bump r ‖w₂‖| * ‖w₁‖⁻¹
          ≤ ((2 / r) * ‖w₁ - w₂‖) * (r / 2)⁻¹ :=
            mul_le_mul ((abs_bump_sub_le hr ‖w₁‖ ‖w₂‖).trans
              (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w₁ w₂) (by positivity)))
              (inv_anti₀ (half_pos hr) h1.le) (by positivity) (by positivity)
        _ = (4 / r ^ 2) * ‖w₁ - w₂‖ := by ring
    have hB : ‖((bump r ‖w₂‖ : ℝ) : ℂ) * ((w₂ - w₁) / (w₁ * w₂))‖ ≤ (4 / r ^ 2) * ‖w₁ - w₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg r ‖w₂‖), norm_div,
        norm_mul, norm_sub_rev]
      calc bump r ‖w₂‖ * (‖w₁ - w₂‖ / (‖w₁‖ * ‖w₂‖))
          ≤ 1 * (‖w₁ - w₂‖ / ((r / 2) * (r / 2))) :=
            mul_le_mul (bump_le_one r ‖w₂‖) (div_le_div_of_nonneg_left (norm_nonneg _)
              (by positivity) (mul_le_mul h1.le h2.le (by positivity) (by positivity)))
              (by positivity) zero_le_one
        _ = (4 / r ^ 2) * ‖w₁ - w₂‖ := by ring
    exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

private def invSpinNormSq (r : ℝ) (u : Fin 3 → ℂ) : ℝ := bump r (spinNorm u) / spinNormSq u

private lemma invSpinNormSq_eq {r : ℝ} {u : Fin 3 → ℂ} (hr : 0 < r) (hu : r ≤ spinNorm u) :
    invSpinNormSq r u = (spinNormSq u)⁻¹ := by
  simp [invSpinNormSq, bump_eq_one hr hu, div_eq_mul_inv]

private lemma abs_invSpinNormSq_le {r : ℝ} (hr : 0 < r) (u : Fin 3 → ℂ) :
    |invSpinNormSq r u| ≤ 4 / r ^ 2 := by
  by_cases hu : spinNorm u ≤ r / 2
  · simp only [invSpinNormSq, bump_eq_zero hr hu, zero_div, abs_zero]
    positivity
  · push Not at hu; rw [invSpinNormSq, abs_of_nonneg (div_nonneg (bump_nonneg _ _)
      (spinNormSq_nonneg _)), ← spinNorm_sq]
    calc bump r (spinNorm u) / spinNorm u ^ 2 ≤ 1 / (r / 2) ^ 2 :=
          div_le_div₀ zero_le_one (bump_le_one _ _) (by positivity)
            (pow_le_pow_left₀ (by positivity) hu.le 2)
      _ = 4 / r ^ 2 := by ring

private lemma spinNorm_le_two_mul_norm (u : Fin 3 → ℂ) : spinNorm u ≤ 2 * ‖u‖ := by
  rw [spinNorm_def, spinNormSq_def]
  have hsum : ∑ i : Fin 3, ‖u i‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    calc ∑ i : Fin 3, ‖u i‖ ^ 2 ≤ ∑ _i : Fin 3, ‖u‖ ^ 2 :=
          sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
      _ = 3 * ‖u‖ ^ 2 := by simp
      _ ≤ 4 * ‖u‖ ^ 2 := by linarith [sq_nonneg ‖u‖]
  calc Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) ≤ Real.sqrt (4 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * ‖u‖ := by
      rw [show (4 : ℝ) * ‖u‖ ^ 2 = (2 * ‖u‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private lemma abs_spinNorm_sub_le (u v : Fin 3 → ℂ) :
    |spinNorm u - spinNorm v| ≤ 2 * ‖u - v‖ := by
  rw [spinNorm_eq_euclideanNorm u, spinNorm_eq_euclideanNorm v]
  refine (abs_norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)).trans ?_
  rw [← WithLp.toLp_sub, ← spinNorm_eq_euclideanNorm (u - v)]
  exact spinNorm_le_two_mul_norm (u - v)

private lemma lipschitzWith_invSpinNormSq {r : ℝ} (hr : 0 < r) :
    LipschitzWith ⟨48 / r ^ 3, by positivity⟩
      (fun u : Fin 3 → ℂ ↦ (invSpinNormSq r u : ℂ)) := by
  let K₀ : ℝ≥0 := ⟨48 / r ^ 3, by positivity⟩
  change LipschitzWith K₀ _
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  change |invSpinNormSq r u₁ - invSpinNormSq r u₂| ≤ (48 / r ^ 3) * ‖u₁ - u₂‖
  suffices h : ∀ a b : Fin 3 → ℂ,
      |invSpinNormSq r a - invSpinNormSq r b| ≤ (24 / r ^ 3) * |spinNorm a - spinNorm b| by
    exact (h u₁ u₂).trans ((mul_le_mul_of_nonneg_left (abs_spinNorm_sub_le u₁ u₂)
      (by positivity)).trans_eq (by ring))
  intro a b
  have hcross : ∀ x y : Fin 3 → ℂ, spinNorm x ≤ r / 2 → r / 2 < spinNorm y →
      |invSpinNormSq r x - invSpinNormSq r y| ≤ (24 / r ^ 3) * |spinNorm x - spinNorm y| :=
    fun x y hx hy ↦ by
    rw [invSpinNormSq, bump_eq_zero hr hx, zero_div, zero_sub, abs_neg, invSpinNormSq,
      abs_of_nonneg (div_nonneg (bump_nonneg _ _) (spinNormSq_nonneg _)), ← spinNorm_sq]
    have h1 : |bump r (spinNorm y) - bump r (r / 2)| ≤ (2 / r) * |spinNorm y - r / 2| :=
      abs_bump_sub_le hr (spinNorm y) (r / 2)
    rw [bump_eq_zero hr le_rfl, sub_zero,
      abs_of_nonneg (bump_nonneg _ _), abs_of_pos (sub_pos.mpr hy)] at h1
    have h2 : spinNorm y - r / 2 ≤ |spinNorm x - spinNorm y| := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx.trans_lt hy))]; linarith
    calc bump r (spinNorm y) / spinNorm y ^ 2
        ≤ ((2 / r) * |spinNorm x - spinNorm y|) / (r / 2) ^ 2 :=
          div_le_div₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (by positivity) (pow_le_pow_left₀ (by positivity) hy.le 2)
      _ = (8 / r ^ 3) * |spinNorm x - spinNorm y| := by ring
      _ ≤ (24 / r ^ 3) * |spinNorm x - spinNorm y| := by gcongr; norm_num
  by_cases ha : spinNorm a ≤ r / 2 <;> by_cases hb : spinNorm b ≤ r / 2
  · rw [invSpinNormSq, invSpinNormSq, bump_eq_zero hr ha, bump_eq_zero hr hb]
    simp only [zero_div, sub_self, abs_zero]
    positivity
  · push Not at hb; exact hcross a b ha hb
  · push Not at ha; simpa only [abs_sub_comm] using hcross b a hb ha
  · push Not at ha hb
    have hta : 0 < spinNorm a := lt_trans (half_pos hr) ha
    have htb : 0 < spinNorm b := lt_trans (half_pos hr) hb
    have hsp : invSpinNormSq r a - invSpinNormSq r b =
        (bump r (spinNorm a) - bump r (spinNorm b)) / spinNorm a ^ 2 +
        bump r (spinNorm b) * (spinNorm b - spinNorm a) *
          (1 / (spinNorm a * spinNorm b ^ 2) + 1 / (spinNorm a ^ 2 * spinNorm b)) := by
      simp only [invSpinNormSq, ← spinNorm_sq]; field_simp [hta.ne', htb.ne']; ring
    rw [hsp]
    have hA : |(bump r (spinNorm a) - bump r (spinNorm b)) / spinNorm a ^ 2| ≤
        (8 / r ^ 3) * |spinNorm a - spinNorm b| := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hta)]
      calc |bump r (spinNorm a) - bump r (spinNorm b)| / spinNorm a ^ 2
          ≤ ((2 / r) * |spinNorm a - spinNorm b|) / (r / 2) ^ 2 :=
            div_le_div₀ (by positivity) (abs_bump_sub_le hr (spinNorm a) (spinNorm b))
              (by positivity) (pow_le_pow_left₀ (by positivity) ha.le 2)
        _ = (8 / r ^ 3) * |spinNorm a - spinNorm b| := by ring
    have hB : |bump r (spinNorm b) * (spinNorm b - spinNorm a) *
        (1 / (spinNorm a * spinNorm b ^ 2) + 1 / (spinNorm a ^ 2 * spinNorm b))| ≤
        (16 / r ^ 3) * |spinNorm a - spinNorm b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (bump_nonneg _ _), abs_sub_comm,
        abs_of_pos (add_pos (one_div_pos.mpr (mul_pos hta (sq_pos_of_pos htb)))
          (one_div_pos.mpr (mul_pos (sq_pos_of_pos hta) htb)))]
      have h1 : 1 / (spinNorm a * spinNorm b ^ 2) ≤ 8 / r ^ 3 :=
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul ha.le (pow_le_pow_left₀ (by positivity) hb.le 2)
            (by positivity) (by positivity))).trans_eq (by ring)
      have h2 : 1 / (spinNorm a ^ 2 * spinNorm b) ≤ 8 / r ^ 3 :=
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (pow_le_pow_left₀ (by positivity) ha.le 2) hb.le
            (by positivity) (by positivity))).trans_eq (by ring)
      calc bump r (spinNorm b) * |spinNorm a - spinNorm b| *
            (1 / (spinNorm a * spinNorm b ^ 2) + 1 / (spinNorm a ^ 2 * spinNorm b))
          ≤ 1 * |spinNorm a - spinNorm b| * (8 / r ^ 3 + 8 / r ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (bump_le_one _ _) (abs_nonneg _))
              (add_le_add h1 h2) (by positivity) (by positivity)
        _ = (16 / r ^ 3) * |spinNorm a - spinNorm b| := by ring
    exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

private lemma exists_lip_dotProduct {E : Type*} [PseudoMetricSpace E] {f g : E → Fin 3 → ℂ}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (hg : ∃ K : ℝ≥0, LipschitzWith K g)
    (hfb : ∃ M : ℝ, ∀ u, ‖f u‖ ≤ M) (hgb : ∃ M : ℝ, ∀ u, ‖g u‖ ≤ M) :
    ∃ K : ℝ≥0, LipschitzWith K (fun u ↦ dotProduct (f u) (g u)) := by
  have hsum : (fun u ↦ dotProduct (f u) (g u)) =
      fun u ↦ ∑ i : Fin 3, f u i * g u i := by ext u; rfl
  rw [hsum]
  refine exists_lip_sum (univ : Finset (Fin 3)) fun i ↦ ?_
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kg, hKg⟩ := hg
  obtain ⟨Mf, hMf⟩ := hfb; obtain ⟨Mg, hMg⟩ := hgb
  exact (exists_lip_mul ⟨Kf, lipschitzWith_pi_mp hKf i⟩ ⟨Kg, lipschitzWith_pi_mp hKg i⟩
    ⟨Mf, fun u ↦ (norm_le_pi_norm (f u) i).trans (hMf u)⟩
    ⟨Mg, fun u ↦ (norm_le_pi_norm (g u) i).trans (hMg u)⟩).1

private lemma exists_lip_crossProduct {E : Type*} [PseudoMetricSpace E] {f g : E → Fin 3 → ℂ}
    (hf : ∃ K : ℝ≥0, LipschitzWith K f) (hg : ∃ K : ℝ≥0, LipschitzWith K g)
    (hfb : ∃ M : ℝ, ∀ u, ‖f u‖ ≤ M) (hgb : ∃ M : ℝ, ∀ u, ‖g u‖ ≤ M) :
    (∃ K : ℝ≥0, LipschitzWith K (fun u ↦ crossProduct (f u) (g u))) ∧
      (∃ M : ℝ, ∀ u, ‖crossProduct (f u) (g u)‖ ≤ M) := by
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kg, hKg⟩ := hg
  obtain ⟨Mf₀, hMf⟩ := hfb; obtain ⟨Mg₀, hMg⟩ := hgb
  let Mf := max Mf₀ 0; let Mg := max Mg₀ 0
  have hcomp : ∀ a b : Fin 3, ∃ K : ℝ≥0, LipschitzWith K (fun u ↦ f u a * g u b) := fun a b ↦
    (exists_lip_mul ⟨Kf, lipschitzWith_pi_mp hKf a⟩ ⟨Kg, lipschitzWith_pi_mp hKg b⟩
      ⟨Mf, fun u ↦ (norm_le_pi_norm (f u) a).trans ((hMf u).trans (le_max_left _ _))⟩
      ⟨Mg, fun u ↦ (norm_le_pi_norm (g u) b).trans ((hMg u).trans (le_max_left _ _))⟩).1
  refine ⟨?_, ⟨2 * (Mf * Mg), fun u ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩⟩
  · choose K hK using fun a b ↦ hcomp a b
    have hcoord : ∀ i : Fin 3, ∃ K₀ : ℝ≥0,
        LipschitzWith K₀ (fun u ↦ crossProduct (f u) (g u) i) := by
      intro i; fin_cases i
      · exact ⟨_, (hK 1 2).sub (hK 2 1)⟩
      · exact ⟨_, (hK 2 0).sub (hK 0 2)⟩
      · exact ⟨_, (hK 0 1).sub (hK 1 0)⟩
    choose Kc hKc using hcoord
    exact ⟨Finset.univ.sup Kc, lipschitzWith_pi_mpr fun i ↦
      (hKc i).weaken (Finset.le_sup (Finset.mem_univ i))⟩
  · have hpair : ∀ a b c d : Fin 3, ‖f u a * g u b - f u c * g u d‖ ≤ 2 * (Mf * Mg) :=
      fun a b c d ↦ (norm_sub_le _ _).trans <| by
        have h1 : ‖f u a * g u b‖ ≤ Mf * Mg := (norm_mul _ _).le.trans <| mul_le_mul
          ((norm_le_pi_norm (f u) a).trans ((hMf u).trans (le_max_left _ _)))
          ((norm_le_pi_norm (g u) b).trans ((hMg u).trans (le_max_left _ _)))
          (norm_nonneg _) (le_max_right _ _)
        have h2 : ‖f u c * g u d‖ ≤ Mf * Mg := (norm_mul _ _).le.trans <| mul_le_mul
          ((norm_le_pi_norm (f u) c).trans ((hMf u).trans (le_max_left _ _)))
          ((norm_le_pi_norm (g u) d).trans ((hMg u).trans (le_max_left _ _)))
          (norm_nonneg _) (le_max_right _ _)
        linarith
    fin_cases i <;> simp only [cross_apply] <;> exact hpair _ _ _ _

private abbrev ODEState (N : ℕ) := (Fin N → Fin 3 → ℂ) × (Fin N → ℂ)

private def spinODERhsCut (R_s r_p : ℝ) (st : ODEState N) (j : Fin N) : Fin 3 → ℂ :=
  (-2 * Complex.I) • ∑ k ∈ univ.erase j,
    (invBump r_p (st.2 j - st.2 k) ^ 2) •
      crossProduct (clampVec R_s (st.1 j)) (clampVec R_s (st.1 k))

private def spinFieldAtCut (m₀ : Fin 3 → ℝ) (R_s r_p r_im : ℝ) (st : ODEState N) (j : Fin N) :
    Fin 3 → ℂ :=
  vecReal m₀ +
    ∑ k ∈ univ.erase j, (invBump r_p (st.2 j - st.2 k)) • clampVec R_s (st.1 k) +
    ∑ k : Fin N, (invBump (2 * r_im) (st.2 j - conj (st.2 k))) •
      vecConj (clampVec R_s (st.1 k))

private def poleVelocityCut (m₀ : Fin 3 → ℝ) (R_s r_s r_p r_im : ℝ) (st : ODEState N)
    (j : Fin N) : ℂ :=
  (-Complex.I * (invSpinNormSq r_s (st.1 j) : ℂ)) *
    dotProduct (crossProduct (clampVec R_s (st.1 j)) (vecConj (clampVec R_s (st.1 j))))
      (spinFieldAtCut m₀ R_s r_p r_im st j)

private def cutoffVectorField (m₀ : Fin 3 → ℝ) (R_s r_s r_p r_im : ℝ) (st : ODEState N) :
    ODEState N :=
  (spinODERhsCut R_s r_p st, poleVelocityCut m₀ R_s r_s r_p r_im st)

private lemma cutoffVectorField_eq {m₀ : Fin 3 → ℝ} {R_s r_s r_p r_im : ℝ}
    (_hRs : 0 ≤ R_s) (hrs : 0 < r_s) (hrp : 0 < r_p) (hrim : 0 < r_im)
    {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
    (h1 : ∀ j, spinNorm (s j) ≤ R_s) (h2 : ∀ j, r_s ≤ spinNorm (s j))
    (h3 : ∀ j k, j ≠ k → r_p ≤ ‖x j - x k‖) (h4 : ∀ j, r_im ≤ (x j).im) :
    cutoffVectorField m₀ R_s r_s r_p r_im (s, x) = (spinODERhs s x, poleVelocity m₀ s x) := by
  have hcl : ∀ j, clampVec R_s (s j) = s j := fun j ↦ clampVec_eq_self (h1 j)
  have him_conj : ∀ j k, 2 * r_im ≤ ‖x j - conj (x k)‖ := fun j k ↦ by
    have hre : 2 * r_im ≤ (x j - conj (x k)).im := by
      simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]; linarith [h4 j, h4 k]
    exact hre.trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp only [cutoffVectorField, spinODERhsCut, spinODERhs_def]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_
    rw [invBump_eq_inv hrp (h3 j k (ne_of_mem_erase hk).symm), hcl j, hcl k, inv_pow]
  · simp only [cutoffVectorField, poleVelocityCut, poleVelocity_def, invSpinNormSq_eq hrs (h2 j),
      hcl j]
    have hf : spinFieldAtCut m₀ R_s r_p r_im (s, x) j = spinFieldAt m₀ s x j := by
      simp only [spinFieldAtCut, spinFieldAt_def]; congr 1
      · congr 1; exact sum_congr rfl fun k hk ↦ by
          rw [invBump_eq_inv hrp (h3 j k (ne_of_mem_erase hk).symm), hcl k]
      · exact sum_congr rfl fun k _ ↦ by
          rw [invBump_eq_inv (by positivity) (him_conj j k), hcl k]
    rw [hf, Complex.ofReal_inv]; ring

private lemma exists_lipschitzWith_cutoffVectorField (m₀ : Fin 3 → ℝ) {R_s r_s r_p r_im : ℝ}
    (hRs : 0 ≤ R_s) (hrs : 0 < r_s) (hrp : 0 < r_p) (hrim : 0 < r_im) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffVectorField (N := N) m₀ R_s r_s r_p r_im) := by
  have hpi1 : LipschitzWith 1 (fun st : ODEState N ↦ st.1) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have hpi2 : LipschitzWith 1 (fun st : ODEState N ↦ st.2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have hcs : ∀ j : Fin N, (∃ K : ℝ≥0, LipschitzWith K (fun st : ODEState N ↦
      clampVec R_s (st.1 j))) ∧ (∃ M : ℝ, ∀ st : ODEState N, ‖clampVec R_s (st.1 j)‖ ≤ M) :=
    fun j ↦ ⟨⟨2, by simpa only [Function.comp_def, mul_one] using
        (lipschitzWith_clampVec R_s).comp (lipschitzWith_pi_mp hpi1 j)⟩,
      ⟨2 * R_s, fun st ↦ norm_clampVec_le hRs (st.1 j)⟩⟩
  have hconj_s : ∀ j : Fin N, (∃ K : ℝ≥0, LipschitzWith K (fun st : ODEState N ↦
      vecConj (clampVec R_s (st.1 j)))) ∧
      (∃ M : ℝ, ∀ st : ODEState N, ‖vecConj (clampVec R_s (st.1 j))‖ ≤ M) := fun j ↦ by
    obtain ⟨⟨K, hK⟩, ⟨M, hM⟩⟩ := hcs j
    have hconj1 : LipschitzWith 1 (vecConj : (Fin 3 → ℂ) → (Fin 3 → ℂ)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← vecConj_sub]
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        rw [vecConj_apply, Complex.norm_conj]; exact norm_le_pi_norm (a - b) i
    refine ⟨⟨K, by simpa only [Function.comp_def, one_mul] using hconj1.comp hK⟩,
      ⟨M, fun st ↦ (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hM st))).mpr fun i ↦ by
        rw [vecConj_apply, Complex.norm_conj]; exact (norm_le_pi_norm _ i).trans (hM st)⟩⟩
  have hinv_p : ∀ j k : Fin N,
      (∃ K : ℝ≥0, LipschitzWith K (fun st : ODEState N ↦ invBump r_p (st.2 j - st.2 k))) ∧
      (∃ M : ℝ, ∀ st : ODEState N, ‖invBump r_p (st.2 j - st.2 k)‖ ≤ M) := fun j k ↦
    ⟨⟨_, (lipschitzWith_invBump hrp).comp
      ((lipschitzWith_pi_mp hpi2 j).sub (lipschitzWith_pi_mp hpi2 k))⟩,
     ⟨2 / r_p, fun st ↦ norm_invBump_le hrp _⟩⟩
  have hinv_p2 : ∀ j k : Fin N,
      (∃ K : ℝ≥0, LipschitzWith K (fun st : ODEState N ↦ invBump r_p (st.2 j - st.2 k) ^ 2)) ∧
      (∃ M : ℝ, ∀ st : ODEState N, ‖invBump r_p (st.2 j - st.2 k) ^ 2‖ ≤ M) := fun j k ↦ by
    simp_rw [sq]; exact exists_lip_mul (hinv_p j k).1 (hinv_p j k).1 (hinv_p j k).2 (hinv_p j k).2
  have hinv_c : ∀ j k : Fin N,
      (∃ K : ℝ≥0, LipschitzWith K
        (fun st : ODEState N ↦ invBump (2 * r_im) (st.2 j - conj (st.2 k)))) ∧
      (∃ M : ℝ, ∀ st : ODEState N, ‖invBump (2 * r_im) (st.2 j - conj (st.2 k))‖ ≤ M) :=
    fun j k ↦
      ⟨⟨_, (lipschitzWith_invBump (by positivity : 0 < 2 * r_im)).comp
        ((lipschitzWith_pi_mp hpi2 j).sub
          ((LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
            simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub, Complex.norm_conj]
            exact le_rfl).comp (lipschitzWith_pi_mp hpi2 k)))⟩,
       ⟨2 / (2 * r_im), fun st ↦ norm_invBump_le (by positivity) _⟩⟩
  have hs_rhs : ∀ j : Fin N, ∃ K : ℝ≥0,
      LipschitzWith K (fun st : ODEState N ↦ spinODERhsCut R_s r_p st j) := fun j ↦ by
    have hsum := exists_lip_sum (univ.erase j) fun k ↦
      (exists_lip_smul (hinv_p2 j k).1 (exists_lip_crossProduct (hcs j).1 (hcs k).1
        (hcs j).2 (hcs k).2).1 (hinv_p2 j k).2
        (exists_lip_crossProduct (hcs j).1 (hcs k).1 (hcs j).2 (hcs k).2).2).1
    obtain ⟨K, hK⟩ := hsum
    let K₀ : ℝ≥0 := ⟨‖(-2 * Complex.I : ℂ)‖ * (K : ℝ), by positivity⟩
    refine ⟨K₀, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [dist_eq_norm]; change ‖spinODERhsCut R_s r_p u j - spinODERhsCut R_s r_p v j‖ ≤
      (‖(-2 * Complex.I : ℂ)‖ * (K : ℝ)) * dist u v
    simp only [spinODERhsCut, ← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hK.dist_le_mul u v)
      (norm_nonneg _)
  have hv_rhs : ∀ j : Fin N, ∃ K : ℝ≥0,
      LipschitzWith K (fun st : ODEState N ↦ poleVelocityCut m₀ R_s r_s r_p r_im st j) :=
    fun j ↦ by
      have hterm1 : (∃ K : ℝ≥0, LipschitzWith K (fun st : ODEState N ↦
          (-Complex.I * (invSpinNormSq r_s (st.1 j) : ℂ)))) ∧
          (∃ M : ℝ, ∀ st : ODEState N, ‖-Complex.I * (invSpinNormSq r_s (st.1 j) : ℂ)‖ ≤ M) := by
        let K₀ : ℝ≥0 := ⟨48 / r_s ^ 3, by positivity⟩
        have hinv : LipschitzWith (K₀ * 1)
            (fun st : ODEState N ↦ (invSpinNormSq r_s (st.1 j) : ℂ)) :=
          (lipschitzWith_invSpinNormSq hrs).comp (lipschitzWith_pi_mp hpi1 j)
        refine ⟨⟨K₀, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩,
          ⟨4 / r_s ^ 2, fun st ↦ by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
            exact abs_invSpinNormSq_le hrs _⟩⟩
        rw [dist_eq_norm, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
        simpa only [dist_eq_norm, mul_one] using hinv.dist_le_mul u v
      have hcross := exists_lip_crossProduct (hcs j).1 (hconj_s j).1 (hcs j).2 (hconj_s j).2
      have hsum1 := exists_lip_sum (univ.erase j) fun k ↦
        (exists_lip_smul (hinv_p j k).1 (hcs k).1 (hinv_p j k).2 (hcs k).2).1
      have hsum2 := exists_lip_sum (univ : Finset (Fin N)) fun k ↦
        (exists_lip_smul (hinv_c j k).1 (hconj_s k).1 (hinv_c j k).2 (hconj_s k).2).1
      obtain ⟨K1, hK1⟩ := hsum1; obtain ⟨K2, hK2⟩ := hsum2
      have hc0 : LipschitzWith (0 : ℝ≥0) (fun _ : ODEState N ↦ vecReal m₀) :=
        LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
      have hf_lip : ∃ K : ℝ≥0, LipschitzWith K (fun st : ODEState N ↦
          spinFieldAtCut m₀ R_s r_p r_im st j) :=
        ⟨0 + K1 + K2, by simpa only [spinFieldAtCut] using (hc0.add hK1).add hK2⟩
      have hf_bd : ∃ M : ℝ, ∀ st : ODEState N, ‖spinFieldAtCut m₀ R_s r_p r_im st j‖ ≤ M :=
        ⟨‖vecReal m₀‖ + (N : ℝ) * ((2 / r_p) * (2 * R_s)) +
          (N : ℝ) * ((2 / (2 * r_im)) * (2 * R_s)), fun st ↦ by
          refine (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
              ((sum_le_sum fun k _ ↦ (norm_smul _ _).le.trans (mul_le_mul
                (norm_invBump_le hrp _) (norm_clampVec_le hRs _) (norm_nonneg _)
                (by positivity))).trans (by
                  rw [sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast
                    (card_le_card (erase_subset _ _)).trans (by simp)) (by positivity))))))
            ((norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ (norm_smul _ _).le.trans
              (mul_le_mul (norm_invBump_le (by positivity) _)
                ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * R_s)).mpr fun i ↦ by
                  rw [vecConj_apply, Complex.norm_conj]
                  exact (norm_le_pi_norm _ i).trans (norm_clampVec_le hRs (st.1 k)))
                (norm_nonneg _) (by positivity))).trans_eq (by
                  rw [sum_const, card_fin, nsmul_eq_mul]))))⟩
      have hdot_lip := exists_lip_dotProduct hcross.1 hf_lip hcross.2 hf_bd
      have hdot_bd : ∃ M : ℝ, ∀ st : ODEState N,
          ‖dotProduct (crossProduct (clampVec R_s (st.1 j))
            (vecConj (clampVec R_s (st.1 j)))) (spinFieldAtCut m₀ R_s r_p r_im st j)‖ ≤ M := by
        obtain ⟨Mc, hMc⟩ := hcross.2; obtain ⟨Mf, hMf⟩ := hf_bd
        refine ⟨3 * (max Mc 0 * max Mf 0), fun st ↦ (norm_sum_le _ _).trans <| ?_⟩
        refine (sum_le_sum (g := fun _ : Fin 3 ↦ max Mc 0 * max Mf 0) fun i _ ↦
          (norm_mul _ _).le.trans <| mul_le_mul
            ((norm_le_pi_norm _ i).trans ((hMc st).trans (le_max_left Mc (0 : ℝ))))
            ((norm_le_pi_norm _ i).trans ((hMf st).trans (le_max_left Mf (0 : ℝ))))
            (norm_nonneg _) (le_max_right Mc (0 : ℝ))).trans_eq ?_
        rw [sum_const, card_fin, nsmul_eq_mul]; norm_num
      exact (exists_lip_mul hterm1.1 hdot_lip hterm1.2 hdot_bd).1
  choose Ks hKs using hs_rhs; choose Kv hKv using hv_rhs
  exact ⟨(univ.sup Ks) ⊔ (univ.sup Kv), (lipschitzWith_pi_mpr fun j ↦
    (hKs j).weaken (Finset.le_sup (Finset.mem_univ j))).prodMk
    (lipschitzWith_pi_mpr fun j ↦ (hKv j).weaken (Finset.le_sup (Finset.mem_univ j)))⟩

/-! ### 2. Global Forward Existence and `proposition_scattering` -/

private lemma sSup_eq_right_bootstrap {T : ℝ} (hT : 0 ≤ T) (P : ℝ → Prop)
    (hP0 : P 0) (hP_closed : ∀ t ∈ Set.Icc 0 T, (∀ τ ∈ Set.Ico 0 t, P τ) → P t)
    (hP_open : ∀ t ∈ Set.Ico 0 T, (∀ τ ∈ Set.Icc 0 t, P τ) →
      ∃ δ > 0, ∀ τ ∈ Set.Icc t (min T (t + δ)), P τ) : ∀ t ∈ Set.Icc 0 T, P t := by
  let A : Set ℝ := {t ∈ Set.Icc 0 T | ∀ τ ∈ Set.Icc 0 t, P τ}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun τ hτ ↦ (le_antisymm hτ.2 hτ.1).symm ▸ hP0⟩
  have hbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  set tstar := sSup A
  have ht0 : 0 ≤ tstar := le_csSup hbdd h0A
  have htT : tstar ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hIco : ∀ τ ∈ Set.Ico 0 tstar, P τ := fun τ hτ ↦ by
    obtain ⟨u, huA, hτu⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hτ.2
    exact huA.2 τ ⟨hτ.1, hτu.le⟩
  have hIcc : ∀ τ ∈ Set.Icc 0 tstar, P τ := fun τ hτ ↦
    (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ hP_closed tstar ⟨ht0, htT⟩ hIco)
      (fun h ↦ hIco τ ⟨hτ.1, h⟩)
  have hteq : tstar = T := by
    by_contra hne
    obtain ⟨δ, hδ, hstep⟩ := hP_open tstar ⟨ht0, lt_of_le_of_ne htT hne⟩ hIcc
    have ht'A : min T (tstar + δ) ∈ A := ⟨⟨ht0.trans (le_min htT (by linarith)), min_le_left _ _⟩,
      fun τ hτ ↦ (le_total τ tstar).elim (fun h ↦ hIcc τ ⟨hτ.1, h⟩) (fun h ↦ hstep τ ⟨h, hτ.2⟩)⟩
    have hlt : tstar < min T (tstar + δ) := lt_min (lt_of_le_of_ne htT hne) (by linarith)
    linarith [le_csSup hbdd ht'A]
  exact fun t ht ↦ hIcc t (hteq ▸ ht)

private lemma ge_of_continuousOn_Ico {f : ℝ → ℝ} {t c : ℝ} (ht : 0 < t)
    (hf : ContinuousOn f (Set.Icc 0 t)) (hge : ∀ τ ∈ Set.Ico 0 t, c ≤ f τ) : c ≤ f t := by
  have hne : (𝓝[Set.Ico 0 t] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.ne]; exact Set.right_mem_Icc.mpr ht.le
  exact ge_of_tendsto ((hf t (Set.right_mem_Icc.mpr ht.le)).mono_left
    (nhdsWithin_mono t Set.Ico_subset_Icc_self)) (eventually_nhdsWithin_of_forall hge)

/-- Proposition `scattering` (Section 2.3): under the local threshold hypotheses at $t = 0$, there
exists a global forward rational solution to the Half-Wave Maps equation on $[0, \infty)$ satisfying
estimates $(\alpha)$–$(\delta)$. -/
theorem proposition_scattering (hN : 2 ≤ N) {m₀ : Fin 3 → ℝ}
    {s₀ : Fin N → Fin 3 → ℂ} {x₀ : Fin N → ℂ} {κ S' η : ℝ}
    (hcons₀ : SatisfiesConstraints m₀ s₀ x₀) (hsne₀ : ∀ j, s₀ j ≠ 0)
    (hν : 0 < minReVelGap m₀ s₀ x₀) (hord : SameOrderAsSpeeds m₀ s₀ x₀)
    (hκ : 0 < κ) (hη : 0 < η)
    (h1 : 4 / κ + η ≤ minReVelGap m₀ s₀ x₀)
    (h2 : maxSpinNorm s₀ + 2 * (N : ℝ) * S' ^ 2 / (η * minRePoleGap x₀) < S')
    (h3 : 2 * (N : ℝ) * S' ^ 2 * κ / η ≤ minRePoleGap x₀ ^ 2) :
    ∃ (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ),
      s 0 = s₀ ∧ x 0 = x₀ ∧ IsRationalHWMSolutionNonneg N m₀ s x ∧
      (∀ t ≥ 0, ∀ j k, j ≠ k → minRePoleGap x₀ + η * t ≤ |(x t j).re - (x t k).re|) ∧
      (∀ t ≥ 0, ∀ j k, j ≠ k →
        ∃ d ≥ η, HasDerivWithinAt (fun τ ↦ |(x τ j).re - (x τ k).re|) d (Set.Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j,
        |(poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ s₀ x₀ j).re| ≤ 2 / κ) ∧
      (∀ t ≥ 0, ∀ j, spinNorm (s t j) ≤ S') ∧
      (∀ t ≥ 0, ∀ j,
        (spinNorm (s₀ j) / Real.sqrt 2) * Real.exp (-4 * (N : ℝ) * S' / (η * minRePoleGap x₀)) /
          (1 + (N : ℝ) * S' / minRePoleGap x₀) ≤ (x t j).im) := by
  set D := minRePoleGap x₀
  have hD : 0 < D := minRePoleGap_pos_of_sameOrderAsSpeeds hN hν hord
  have hS_lt : maxSpinNorm s₀ < S' := by
    have : 0 ≤ 2 * (N : ℝ) * S' ^ 2 / (η * D) := by positivity
    linarith
  have hS' : 0 < S' := (maxSpinNorm_nonneg s₀).trans_lt hS_lt
  let e_fac : ℝ := Real.exp (-4 * (N : ℝ) * S' / (η * D))
  have he_pos : 0 < e_fac := Real.exp_pos _
  have he_le : e_fac ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity))
  let sMin_fn (j : Fin N) : ℝ := spinNorm (s₀ j) * e_fac
  let imMin_fn (j : Fin N) : ℝ := (sMin_fn j / Real.sqrt 2) / (1 + (N : ℝ) * S' / D)
  have hneU : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  let sMin := univ.inf' hneU sMin_fn
  let imMin := univ.inf' hneU imMin_fn
  have hsMin_pos : 0 < sMin := (lt_inf'_iff hneU).mpr fun j _ ↦
    mul_pos ((spinNorm_pos_iff _).mpr (hsne₀ j)) he_pos
  have himMin_pos : 0 < imMin := (lt_inf'_iff hneU).mpr fun j _ ↦
    div_pos (div_pos (mul_pos ((spinNorm_pos_iff _).mpr (hsne₀ j)) he_pos) (by positivity))
      (by positivity)
  let r_s : ℝ := sMin / 2
  let r_im : ℝ := imMin / 2
  let r_p : ℝ := min (D / 2) (2 * r_im)
  have hrs : 0 < r_s := half_pos hsMin_pos
  have hrim : 0 < r_im := half_pos himMin_pos
  have hrp : 0 < r_p := lt_min (half_pos hD) (by positivity)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffVectorField (N := N) m₀ hS'.le hrs hrp hrim
  let γ : ℝ → ODEState N := ODE.globalSolution (cutoffVectorField m₀ S' r_s r_p r_im) hK (s₀, x₀)
  let s : ℝ → Fin N → Fin 3 → ℂ := fun t ↦ (γ t).1
  let x : ℝ → Fin N → ℂ := fun t ↦ (γ t).2
  have hs0 : s 0 = s₀ := congr_arg Prod.fst (ODE.globalSolution_zero _ hK (s₀, x₀))
  have hx0 : x 0 = x₀ := congr_arg Prod.snd (ODE.globalSolution_zero _ hK (s₀, x₀))
  let P (t : ℝ) : Prop :=
    (∀ j, spinNorm (s t j) ≤ S') ∧ (∀ j, r_s ≤ spinNorm (s t j)) ∧
      (∀ j k, j ≠ k → r_p ≤ ‖x t j - x t k‖) ∧ (∀ j, r_im ≤ (x t j).im)
  have hP0 : P 0 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
    · rw [hs0]; exact (spinNorm_le_maxSpinNorm s₀ j).trans hS_lt.le
    · rw [hs0]
      exact (show r_s ≤ sMin by dsimp only [r_s]; linarith).trans <|
        (inf'_le sMin_fn (mem_univ j)).trans <| mul_le_of_le_one_right (spinNorm_nonneg _) he_le
    · rw [hx0]
      exact (min_le_left _ _).trans <| (by linarith : D / 2 ≤ D).trans <|
        (minRePoleGap_le x₀ hjk).trans <| by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x₀ j - x₀ k)
    · rw [hx0]
      have him_lb := im_lower_bound_of_sphere_helper hcons₀ hD
        (fun k ↦ (spinNorm_le_maxSpinNorm s₀ k).trans hS_lt.le)
        (fun j' k' hjk ↦ minRePoleGap_le x₀ hjk) j
      have him_eq : imMin_fn j ≤ (spinNorm (s₀ j) / Real.sqrt 2) / (1 + (N : ℝ) * S' / D) := by
        dsimp only [imMin_fn, sMin_fn]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (spinNorm_nonneg _) he_le) (by positivity)) (by positivity)
      exact (by dsimp only [r_im]; linarith [inf'_le imMin_fn (mem_univ j)] :
        r_im ≤ imMin_fn j).trans (him_eq.trans him_lb)
  have hsol_on : ∀ t ≥ 0, (∀ τ ∈ Set.Icc 0 t, P τ) →
      IsRationalHWMSolutionOn N (Set.Icc 0 t) m₀ s x := fun t ht hPt ↦ by
    have hcons_init : SatisfiesConstraints m₀ (s 0) (x 0) := by simpa only [hs0, hx0] using hcons₀
    refine constraints_preserved_on_Icc ht hrp hcons_init
      (fun τ hτ j ↦ (spinNorm_pos_iff _).mp (lt_of_lt_of_le hrs ((hPt τ hτ).2.1 j)))
      (fun τ hτ j ↦ (hPt τ hτ).1 j) (fun τ hτ j k hjk ↦ (hPt τ hτ).2.2.1 j k hjk)
      (fun τ hτ j ↦ (min_le_right _ _ |>.trans (by rfl) : r_p ≤ 2 * r_im) |>
        fun h ↦ by linarith [(hPt τ hτ).2.2.2 j]) ?_ ?_
    · intro τ hτ j
      have hd := (hasDerivAt_pi.mp ((ODE.hasDerivAt_globalSolution _ hK (s₀, x₀) τ).fst)) j
      change HasDerivAt (fun τ ↦ s τ j)
        ((cutoffVectorField m₀ S' r_s r_p r_im (s τ, x τ)).1 j) τ at hd
      have heq : (cutoffVectorField m₀ S' r_s r_p r_im (s τ, x τ)).1 j = spinODERhs (s τ) (x τ) j :=
        congr_fun (congr_arg Prod.fst (cutoffVectorField_eq (m₀ := m₀) hS'.le hrs hrp hrim
          (hPt τ hτ).1 (hPt τ hτ).2.1 (hPt τ hτ).2.2.1 (hPt τ hτ).2.2.2)) j
      rw [heq] at hd; exact hd.hasDerivWithinAt
    · intro τ hτ j
      have hd := (hasDerivAt_pi.mp ((ODE.hasDerivAt_globalSolution _ hK (s₀, x₀) τ).snd)) j
      change HasDerivAt (fun τ ↦ x τ j)
        ((cutoffVectorField m₀ S' r_s r_p r_im (s τ, x τ)).2 j) τ at hd
      have heq : (cutoffVectorField m₀ S' r_s r_p r_im (s τ, x τ)).2 j =
          poleVelocity m₀ (s τ) (x τ) j :=
        congr_fun (congr_arg Prod.snd (cutoffVectorField_eq (m₀ := m₀) hS'.le hrs hrp hrim
          (hPt τ hτ).1 (hPt τ hτ).2.1 (hPt τ hτ).2.2.1 (hPt τ hτ).2.2.2)) j
      rw [heq] at hd; exact hd.hasDerivWithinAt
  have hs_cont : Continuous s := (ODE.continuous_globalSolution_apply _ hK (s₀, x₀)).fst
  have hx_cont : Continuous x := (ODE.continuous_globalSolution_apply _ hK (s₀, x₀)).snd
  have hP_all : ∀ T ≥ 0, ∀ t ∈ Set.Icc 0 T, P t := fun T hT ↦ by
    refine sSup_eq_right_bootstrap hT P hP0 ?_ ?_
    · intro t ht hIco
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact hP0
      · refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_, fun j ↦ ?_⟩
        · exact le_of_continuousOn_Ico_loc (t := t) htpos
            ((continuous_spinNorm.comp ((continuous_apply j).comp hs_cont)).continuousOn)
            (fun τ hτ ↦ (hIco τ hτ).1 j)
        · exact ge_of_continuousOn_Ico (t := t) htpos
            ((continuous_spinNorm.comp ((continuous_apply j).comp hs_cont)).continuousOn)
            (fun τ hτ ↦ (hIco τ hτ).2.1 j)
        · exact ge_of_continuousOn_Ico (t := t) htpos
            (((((continuous_apply j).comp hx_cont).sub
              ((continuous_apply k).comp hx_cont)).norm).continuousOn)
            (fun τ hτ ↦ (hIco τ hτ).2.2.1 j k hjk)
        · exact ge_of_continuousOn_Ico (t := t) htpos
            ((Complex.continuous_im.comp ((continuous_apply j).comp hx_cont)).continuousOn)
            (fun τ hτ ↦ (hIco τ hτ).2.2.2 j)
    · intro t ht hIcc
      have hsol_t := hsol_on t ht.1 hIcc
      obtain ⟨hsep_t, -, -, hs_t, hlb_t, him_t⟩ :=
        proposition_scattering_bootstrap_Icc hN ht.1 hsol_t hs0 hx0 hν hord hκ hη h1 h2 h3
      have htr : t ∈ Set.Icc 0 t := Set.right_mem_Icc.mpr ht.1
      have h1_strict : ∀ j, spinNorm (s t j) < S' := fun j ↦ (hs_t t htr j).trans_lt h2
      have h2_strict : ∀ j, r_s < spinNorm (s t j) := fun j ↦ by
        have hlt : r_s < sMin := by dsimp only [r_s]; linarith
        exact (hlt.trans_le (inf'_le sMin_fn (mem_univ j))).trans_le (hlb_t t htr j)
      have h3_strict : ∀ p : {p : Fin N × Fin N // p.1 ≠ p.2}, r_p < ‖x t p.1.1 - x t p.1.2‖ :=
        fun ⟨⟨j, k⟩, hjk⟩ ↦ by
          have hlt : r_p < D := (min_le_left (D / 2) (2 * r_im)).trans_lt (half_lt_self hD)
          exact (hlt.trans_le (show D ≤ |(x t j).re - (x t k).re| by
              linarith [hsep_t t htr j k hjk, mul_nonneg hη.le ht.1])).trans_le
            (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x t j - x t k))
      have h4_strict : ∀ j, r_im < (x t j).im := fun j ↦ by
        have hlt : r_im < imMin := by dsimp only [r_im]; linarith
        refine (hlt.trans_le (inf'_le imMin_fn (mem_univ j))).trans_le ?_
        convert him_t t htr j using 1; simp only [imMin_fn, sMin_fn, e_fac]; ring
      have hnhds : {τ | P τ} ∈ 𝓝 t := Filter.Eventually.mono
        ((eventually_all.mpr fun j ↦
          ((continuous_spinNorm.comp ((continuous_apply j).comp hs_cont)).continuousAt.eventually
            (gt_mem_nhds (h1_strict j)))).and <|
          (eventually_all.mpr fun j ↦
            ((continuous_spinNorm.comp ((continuous_apply j).comp hs_cont)).continuousAt.eventually
              (lt_mem_nhds (h2_strict j)))).and <|
          (eventually_all.mpr fun p ↦
            (((((continuous_apply p.1.1).comp hx_cont).sub
              ((continuous_apply p.1.2).comp hx_cont)).norm).continuousAt.eventually
              (lt_mem_nhds (h3_strict p)))).and
          (eventually_all.mpr fun j ↦
            ((Complex.continuous_im.comp
              ((continuous_apply j).comp hx_cont)).continuousAt.eventually
              (lt_mem_nhds (h4_strict j)))))
        fun τ ⟨ha, hb, hc, hd⟩ ↦ ⟨fun j ↦ (ha j).le, fun j ↦ (hb j).le,
          fun j k hjk ↦ (hc ⟨(j, k), hjk⟩).le, fun j ↦ (hd j).le⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δ / 2, half_pos hδ, fun τ hτ ↦ hball (Metric.mem_ball.mpr ?_)⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      linarith [hτ.2.trans (min_le_right T (t + δ / 2))]
  have hP_nonneg : ∀ t ≥ 0, P t := fun t ht ↦ hP_all t ht t (Set.right_mem_Icc.mpr ht)
  have hsol_glob : IsRationalHWMSolutionNonneg N m₀ s x := by
    have hcons : ∀ t ∈ Set.Ici 0, SatisfiesConstraints m₀ (s t) (x t) := fun t ht ↦
      (hsol_on t ht fun τ hτ ↦ hP_nonneg τ hτ.1).constraints t (Set.right_mem_Icc.mpr ht)
    have hsne : ∀ t ∈ Set.Ici 0, ∀ j, s t j ≠ 0 := fun t ht j ↦
      (spinNorm_pos_iff _).mp (lt_of_lt_of_le hrs ((hP_nonneg t ht).2.1 j))
    have hs_ode : ∀ t ∈ Set.Ici 0, ∀ j,
        HasDerivWithinAt (fun τ ↦ s τ j) (spinODERhs (s t) (x t) j) (Set.Ici 0) t := fun t ht j ↦ by
      have hd := (hasDerivAt_pi.mp ((ODE.hasDerivAt_globalSolution _ hK (s₀, x₀) t).fst)) j
      change HasDerivAt (fun τ ↦ s τ j)
        ((cutoffVectorField m₀ S' r_s r_p r_im (s t, x t)).1 j) t at hd
      have heq : (cutoffVectorField m₀ S' r_s r_p r_im (s t, x t)).1 j = spinODERhs (s t) (x t) j :=
        congr_fun (congr_arg Prod.fst (cutoffVectorField_eq (m₀ := m₀) hS'.le hrs hrp hrim
          (hP_nonneg t ht).1 (hP_nonneg t ht).2.1 (hP_nonneg t ht).2.2.1
          (hP_nonneg t ht).2.2.2)) j
      rw [heq] at hd; exact hd.hasDerivWithinAt
    have hx_ode : ∀ t ∈ Set.Ici 0, ∀ j,
        HasDerivWithinAt (fun τ ↦ x τ j) (poleVelocity m₀ (s t) (x t) j) (Set.Ici 0) t :=
      fun t ht j ↦ by
        have hd := (hasDerivAt_pi.mp ((ODE.hasDerivAt_globalSolution _ hK (s₀, x₀) t).snd)) j
        change HasDerivAt (fun τ ↦ x τ j)
          ((cutoffVectorField m₀ S' r_s r_p r_im (s t, x t)).2 j) t at hd
        have heq : (cutoffVectorField m₀ S' r_s r_p r_im (s t, x t)).2 j =
            poleVelocity m₀ (s t) (x t) j :=
          congr_fun (congr_arg Prod.snd (cutoffVectorField_eq (m₀ := m₀) hS'.le hrs hrp hrim
            (hP_nonneg t ht).1 (hP_nonneg t ht).2.1 (hP_nonneg t ht).2.2.1
            (hP_nonneg t ht).2.2.2)) j
        rw [heq] at hd; exact hd.hasDerivWithinAt
    exact (isRationalHWMSolutionOn_iff_ode (uniqueDiffOn_Ici 0) hcons hsne
      (fun t ht j ↦ (hs_ode t ht j).differentiableWithinAt)
      (fun t ht j ↦ (hx_ode t ht j).differentiableWithinAt)).mpr fun t ht j ↦
      ⟨hs_ode t ht j, hx_ode t ht j⟩
  obtain ⟨ha, hb, hc, hd, he⟩ :=
    proposition_scattering_aPriori hN hsol_glob hs0 hx0 hν hord hκ hη h1 h2 h3
  exact ⟨s, x, hs0, hx0, hsol_glob, ha, hb, hc, hd, he⟩
where
  le_of_continuousOn_Ico_loc {f : ℝ → ℝ} {t c : ℝ} (ht : 0 < t)
      (hf : ContinuousOn f (Set.Icc 0 t)) (hle : ∀ τ ∈ Set.Ico 0 t, f τ ≤ c) : f t ≤ c := by
    have hne : (𝓝[Set.Ico 0 t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.ne]; exact Set.right_mem_Icc.mpr ht.le
    exact le_of_tendsto ((hf t (Set.right_mem_Icc.mpr ht.le)).mono_left
      (nhdsWithin_mono t Set.Ico_subset_Icc_self)) (eventually_nhdsWithin_of_forall hle)
  im_lower_bound_of_sphere_helper {m₀ : Fin 3 → ℝ} {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ}
      {S' D : ℝ} (hcons : SatisfiesConstraints m₀ s x) (hD : 0 < D)
      (hs : ∀ k, spinNorm (s k) ≤ S') (hgap : ∀ j k, j ≠ k → D ≤ |(x j).re - (x k).re|)
      (j : Fin N) : (spinNorm (s j) / Real.sqrt 2) / (1 + (N : ℝ) * S' / D) ≤ (x j).im := by
    obtain ⟨hm₀, him, hinj, hss, hsb⟩ := hcons
    have hS' : 0 ≤ S' := (spinNorm_nonneg (s j)).trans (hs j); let u : ℝ := (x j).re
    have hmu_norm : spinNorm (ratSolSpin m₀ s x u) = 1 := by
      have h1 := (satisfiesConstraints_iff_sphere hm₀ him hinj).mp (fun k ↦ ⟨hss k, hsb k⟩) u
      rw [ratSolSpin_eq_vecReal, vecReal_dotProduct] at h1
      have hdot : dotProduct (ratSolSpinReal m₀ s x u) (ratSolSpinReal m₀ s x u) = 1 :=
        Complex.ofReal_injective (by simpa using h1)
      rw [ratSolSpin_eq_vecReal, spinNorm_def, spinNormSq_vecReal, hdot, Real.sqrt_one]
    have hm0_norm : spinNorm (vecReal m₀) = 1 := by
      rw [spinNorm_def, spinNormSq_vecReal, hm₀, Real.sqrt_one]
    let selfTerm := (((u : ℂ) - x j)⁻¹) • s j + (((u : ℂ) - conj (x j))⁻¹) • vecConj (s j)
    let restPos := ∑ k ∈ univ.erase j, (((u : ℂ) - x k)⁻¹) • s k
    let restNeg := ∑ k ∈ univ.erase j, (((u : ℂ) - conj (x k))⁻¹) • vecConj (s k)
    have hdecomp : selfTerm = ratSolSpin m₀ s x u - vecReal m₀ - restPos - restNeg := by
      have hsplit : ratSolSpin m₀ s x u = vecReal m₀ + (selfTerm + (restPos + restNeg)) := by
        simp only [ratSolSpin_def, ratSolNeg_def, selfTerm, restPos, restNeg]
        rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]; abel
      rw [hsplit]; abel
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hself_norm : spinNorm selfTerm = Real.sqrt 2 * spinNorm (s j) / (x j).im := by
      have hself_eq : selfTerm = (((-2 / (x j).im : ℝ) : ℂ)) • vecReal (vecIm (s j)) := by
        have hux : (u : ℂ) - x j = -(((x j).im : ℂ) * Complex.I) :=
          Complex.ext (by simp [u]) (by simp)
        have huxc : (u : ℂ) - conj (x j) = ((x j).im : ℂ) * Complex.I :=
          Complex.ext (by simp [u]) (by simp)
        ext r; simp only [selfTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecConj_apply,
          vecReal_apply, vecIm_apply, hux, huxc, inv_neg, neg_mul]
        have hdiff : s j r - conj (s j r) = (2 * ((s j r).im : ℂ)) * Complex.I :=
          Complex.ext (by simp) (by simp; ring)
        have hyC : ((x j).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (him j).ne'
        rw [show -((((x j).im : ℂ) * Complex.I)⁻¹ * s j r) +
            (((x j).im : ℂ) * Complex.I)⁻¹ * conj (s j r) =
            -(((x j).im : ℂ) * Complex.I)⁻¹ * (s j r - conj (s j r)) by ring, hdiff]
        push_cast; field_simp [hyC, Complex.I_ne_zero]
      rw [hself_eq, spinNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos two_pos, abs_of_pos (him j), (dotProduct_self_eq_zero_re_im (hss j)).2.2]
      field_simp [(show Real.sqrt 2 ≠ 0 by positivity), (him j).ne']; rw [hsq2]; ring
    have hpos_le : spinNorm restPos ≤ (N : ℝ) * S' / D :=
      spinNorm_inv_sum_le hS' hD j (fun k hk ↦ (hgap j k (ne_of_mem_erase hk).symm).trans <| by
        simpa [u] using Complex.abs_re_le_norm ((u : ℂ) - x k)) hs
    have hneg_le : spinNorm restNeg ≤ (N : ℝ) * S' / D :=
      spinNorm_inv_sum_le (x := fun k ↦ conj (x k)) (w := fun k ↦ vecConj (s k)) hS' hD j
        (fun k hk ↦ (hgap j k (ne_of_mem_erase hk).symm).trans <| by
          simpa [u] using Complex.abs_re_le_norm ((u : ℂ) - conj (x k)))
        (fun k ↦ by simpa only [spinNorm_conj] using hs k)
    have htri : Real.sqrt 2 * spinNorm (s j) / (x j).im ≤ 2 * (1 + (N : ℝ) * S' / D) := by
      rw [← hself_norm, hdecomp]
      linarith [spinNorm_sub_le (ratSolSpin m₀ s x u - vecReal m₀ - restPos) restNeg,
        spinNorm_sub_le (ratSolSpin m₀ s x u - vecReal m₀) restPos,
        spinNorm_sub_le (ratSolSpin m₀ s x u) (vecReal m₀)]
    rw [div_le_iff₀ (show 0 < 1 + (N : ℝ) * S' / D by positivity)]
    have hmul := (div_le_iff₀ (him j)).mp htri
    rw [show spinNorm (s j) / Real.sqrt 2 = Real.sqrt 2 * spinNorm (s j) / 2 by
      field_simp [(show Real.sqrt 2 ≠ 0 by positivity)]; rw [hsq2]]; linarith

/-! ### 3. Local $\alpha > 0$ Scattering Corollary and Local Condition Theorem -/

private lemma localAlpha_params {m₀ : Fin 3 → ℝ} {s₀ : Fin N → Fin 3 → ℂ} {x₀ : Fin N → ℂ}
    (hsne₀ : ∀ j, s₀ j ≠ 0) (hν : 0 < minReVelGap m₀ s₀ x₀) (hord : SameOrderAsSpeeds m₀ s₀ x₀)
    (hα : 0 < localAlpha m₀ s₀ x₀) :
    2 ≤ N ∧ 0 < 8 / minReVelGap m₀ s₀ x₀ ∧ 0 < minReVelGap m₀ s₀ x₀ / 2 ∧
      4 / (8 / minReVelGap m₀ s₀ x₀) + minReVelGap m₀ s₀ x₀ / 2 ≤ minReVelGap m₀ s₀ x₀ ∧
      maxSpinNorm s₀ + 2 * (N : ℝ) * (2 * maxSpinNorm s₀) ^ 2 /
          ((minReVelGap m₀ s₀ x₀ / 2) * minRePoleGap x₀) < 2 * maxSpinNorm s₀ ∧
      2 * (N : ℝ) * (2 * maxSpinNorm s₀) ^ 2 * (8 / minReVelGap m₀ s₀ x₀) /
          (minReVelGap m₀ s₀ x₀ / 2) ≤ minRePoleGap x₀ ^ 2 := by
  have hN : 2 ≤ N := by
    by_contra hlt; push Not at hlt
    have hempty : ¬ (univ : Finset (Fin N)).offDiag.Nonempty := by
      rintro ⟨⟨j, k⟩, hjk⟩; rw [mem_offDiag] at hjk; exact hjk.2.2 (by omega)
    simp [minReVelGap_def, hempty] at hν
  set S := maxSpinNorm s₀; set ν := minReVelGap m₀ s₀ x₀; set D := minRePoleGap x₀
  have hν_pos : 0 < ν := hν
  have hS : 0 < S := maxSpinNorm_pos (by omega) hsne₀
  have hD : 0 < D := minRePoleGap_pos_of_sameOrderAsSpeeds hN hν hord
  have hα' : 16 * (N : ℝ) * S / ν < D := by rw [localAlpha_def] at hα; linarith
  have hline1 : 4 / (8 / ν) + ν / 2 ≤ ν := by rw [div_div_eq_mul_div]; linarith
  have hline2 : S + 2 * (N : ℝ) * (2 * S) ^ 2 / ((ν / 2) * D) < 2 * S := by
    have hterm : 2 * (N : ℝ) * (2 * S) ^ 2 / ((ν / 2) * D) = S * ((16 * (N : ℝ) * S / ν) / D) := by
      field_simp [hν_pos.ne', hD.ne']; ring
    have hlt1 : (16 * (N : ℝ) * S / ν) / D < 1 := (div_lt_one hD).mpr hα'
    nlinarith
  have hline3 : 2 * (N : ℝ) * (2 * S) ^ 2 * (8 / ν) / (ν / 2) ≤ D ^ 2 := by
    have hLHS : 2 * (N : ℝ) * (2 * S) ^ 2 * (8 / ν) / (ν / 2) = 128 * (N : ℝ) * S ^ 2 / ν ^ 2 := by
      field_simp [hν_pos.ne']; ring
    have hsq : (16 * (N : ℝ) * S / ν) ^ 2 < D ^ 2 :=
      pow_lt_pow_left₀ hα' (by positivity) two_ne_zero
    have h128 : 128 * (N : ℝ) * S ^ 2 / ν ^ 2 ≤ (16 * (N : ℝ) * S / ν) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hν_pos) (sq_pos_of_pos hν_pos)]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hN1 : 128 * (N : ℝ) ≤ (16 * (N : ℝ)) ^ 2 := by nlinarith
      have hSν : 0 ≤ S ^ 2 * ν ^ 2 := by positivity
      calc 128 * (N : ℝ) * S ^ 2 * ν ^ 2 = (128 * (N : ℝ)) * (S ^ 2 * ν ^ 2) := by ring
        _ ≤ (16 * (N : ℝ)) ^ 2 * (S ^ 2 * ν ^ 2) := mul_le_mul_of_nonneg_right hN1 hSν
        _ = (16 * (N : ℝ) * S) ^ 2 * ν ^ 2 := by ring
    exact hLHS ▸ h128.trans hsq.le
  exact ⟨hN, div_pos (by norm_num) hν, half_pos hν, hline1, hline2, hline3⟩

/-- Corollary (Section 2.3): initial data with `0 < localAlpha` (with nonzero spins, positive
real-velocity gap, and `SameOrderAsSpeeds`) admits a global forward scattering rational solution
satisfying `proposition_scattering` and distinct-speed scattering condition $(C_3)$. -/
theorem corollary_localAlpha {m₀ : Fin 3 → ℝ} {s₀ : Fin N → Fin 3 → ℂ} {x₀ : Fin N → ℂ}
    (hcons₀ : SatisfiesConstraints m₀ s₀ x₀) (hsne₀ : ∀ j, s₀ j ≠ 0)
    (hν : 0 < minReVelGap m₀ s₀ x₀) (hord : SameOrderAsSpeeds m₀ s₀ x₀)
    (hα : 0 < localAlpha m₀ s₀ x₀) :
    ∃ (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ),
      s 0 = s₀ ∧ x 0 = x₀ ∧ IsRationalHWMSolutionNonneg N m₀ s x ∧
      (∀ t ≥ 0, ∀ j k, j ≠ k →
        minRePoleGap x₀ + (minReVelGap m₀ s₀ x₀ / 2) * t ≤ |(x t j).re - (x t k).re|) ∧
      (∀ t ≥ 0, ∀ j,
        |(poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ s₀ x₀ j).re| ≤
          minReVelGap m₀ s₀ x₀ / 4) ∧
      (∀ t ≥ 0, ∀ j, spinNorm (s t j) ≤ 2 * maxSpinNorm s₀) ∧
      ScatteringConditionC3Distinct m₀ s x := by
  obtain ⟨hN, hκ, hη, h1, h2, h3⟩ := localAlpha_params hsne₀ hν hord hα
  obtain ⟨s, x, hs0, hx0, hsol, ha, -, hc, hd, -⟩ :=
    proposition_scattering hN hcons₀ hsne₀ hν hord hκ hη h1 h2 h3
  have hC1 : ScatteringConditionC1 s x := scattering_conditionC1_of_Ici (t₀ := 0) hη
    (fun t ht j k hjk ↦ by
      rw [zero_add]
      exact (le_trans (by linarith [minRePoleGap_nonneg x₀]) (ha t ht j k hjk)).trans <|
        by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x t j - x t k))
    (fun t ht j ↦ by simpa only [zero_add] using hd t ht j)
  refine ⟨s, x, hs0, hx0, hsol, ha, fun t ht j ↦ (hc t ht j).trans_eq ?_, hd,
    scattering_conditionC1_imp_C3Distinct hsol hC1⟩
  field_simp [hν.ne']; norm_num

/-- Second part of Corollary (Section 2.3) and Theorem `thm:localCondition` (Section 1.2, ordered
case): if a global rational solution satisfies `0 < localAlpha` (and `0 < minReVelGap`,
`SameOrderAsSpeeds`) at some $t_0$, then it satisfies $(C_3)$ with distinct asymptotic speeds and
scatters in $H^r(\mathbb{R})$ and $\dot{H}^r(\mathbb{R})$ for all $r \ge 0$. -/
theorem theorem_localCondition_ordered {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (t₀ : ℝ)
    (hν : 0 < minReVelGap m₀ (s t₀) (x t₀)) (hord : SameOrderAsSpeeds m₀ (s t₀) (x t₀))
    (hα : 0 < localAlpha m₀ (s t₀) (x t₀)) :
    ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ),
      Function.Injective v ∧ (∀ j, 0 < (xInf j).im) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
      (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ))) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r) (hx : ∀ j, 0 < (xInf j).im),
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr sInf (fun j ↦ ((v j * t : ℝ) : ℂ) +
          xInf j) (fun j ↦ by simpa using hx j)‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp sInf
          (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j) (fun j ↦ by simpa using hx j)))
          atTop (𝓝 0)) := by
  have hsne₀ : ∀ j, s t₀ j ≠ 0 := hsol.spin_ne_zero t₀ (Set.mem_univ t₀)
  obtain ⟨hN, hκ, hη, h1, h2, h3⟩ := localAlpha_params hsne₀ hν hord hα
  have hshift := isRationalHWMSolutionOn_shift (hsol.on_Ici t₀)
  obtain ⟨ha, -, -, hd, -⟩ := proposition_scattering_aPriori hN hshift rfl rfl
    (by simpa only [add_zero] using hν) (by simpa only [add_zero] using hord)
    hκ hη (by simpa only [add_zero] using h1) (by simpa only [add_zero] using h2)
    (by simpa only [add_zero] using h3)
  have hC1 : ScatteringConditionC1 s x := scattering_conditionC1_of_Ici (t₀ := t₀) hη
    (fun t ht j k hjk ↦ (by
      have := ha t ht j k hjk
      linarith [minRePoleGap_nonneg (x (t₀ + 0))] :
        (minReVelGap m₀ (s t₀) (x t₀) / 2) * t ≤
          |(x (t₀ + t) j).re - (x (t₀ + t) k).re|).trans <|
      by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x (t₀ + t) j - x (t₀ + t) k))
    hd
  obtain ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim⟩ :=
    (scatteringConditionC3Distinct_def m₀ s x).mp
      (scattering_conditionC1_imp_C3Distinct (hsol.on_Ici 0) hC1)
  refine ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim, fun r hr _ ↦ ?_⟩
  have hsob := proposition_scattering_sobolev r hr v xInf hxInf_im sInf x
    (fun t j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) hx_lim s hs_lim
  exact ⟨hsob.2.2.1, hsob.2.2.2⟩

end Papers.arxiv_2502_08604
